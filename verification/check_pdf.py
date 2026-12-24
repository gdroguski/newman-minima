"""Offline PDF and reference checks. Requires Poppler, pypdf and pdfplumber."""
import hashlib
from pathlib import Path
import re
import subprocess
from urllib.parse import urlparse

import pdfplumber
import pypdf

paper = Path(__file__).resolve().parents[1] / "paper"
pdf = paper / "newman_minima.pdf"
tex = pdf.with_suffix(".tex")
source = tex.read_text()


def check(passed, context):
    if not passed:
        raise ValueError(context)


def digest(p):
    return hashlib.sha256(p.read_bytes()).hexdigest()


r = pypdf.PdfReader(pdf, strict=True)
check(r.metadata.author == "Grzegorz Roguski", "author")
check(r.metadata.title == "Newman polynomials with nearly maximal minimum modulus", "title")
check(not r.is_encrypted and len(r.pages) == 19, "edition")
dests = r.named_destinations
outline = [o for o in r.outline if hasattr(o, "title")]
check(len(outline) == 12, "bookmarks")
check(all(r.get_destination_page_number(o) in range(19) for o in outline), "outline destinations")
links, uris = 0, set()
for i, page in enumerate(r.pages):
    check(tuple(page.mediabox) == (0, 0, 612, 792), i)
    check(page.rotation == 0, i)
    for x in page['/Annots'] if '/Annots' in page else []:
        a = x.get_object()['/A']
        if a['/S'] == '/GoTo':
            check(a['/D'] in dests, a)
            check(r.get_destination_page_number(dests[a['/D']]) in range(19), a)
            links += 1
        else:
            check(a['/S'] == '/URI' and urlparse(a['/URI']).scheme == 'https', a)
            uris.add(a['/URI'])
check(len(uris) == 15 and links >= 90, "links")
check(len(set(re.findall(r'\\bibitem\{(.*?)\}', source))) == 14, "references")
fontdata = subprocess.check_output(['pdffonts', str(pdf)], text=True).splitlines()[2:]
check(fontdata and all('yes yes yes' in ' '.join(s.split()) for s in fontdata), "font embedding")
text = subprocess.check_output(['pdftotext', '-layout', str(pdf), '-'], text=True)
check(all(s not in text for s in ('??', '\ufffd', '(cid:', 'undefined reference')), 'text extraction')
check(all(s in text for s in ('Theorem 1.1.', 'Corollary 1.2.', 'Theorem 1.3.', 'Proposition 2.1.',
                             'Table 1.', 'five_witness', '[14]', 'Roguski'.upper())), 'content')
with pdfplumber.open(pdf) as doc:
    for i, p in enumerate(doc.pages, 1):
        check(len(p.chars) > 800, ('sparse text', i))
        check(all(72 <= c['x0'] <= c['x1'] <= 540 and
                  50 <= c['top'] <= c['bottom'] <= 735 for c in p.chars), ('margin', i))
        region = p.crop((0, 715, 612, 740) if i == 1 else (0, 50, 612, 74))
        check(str(i) in region.extract_text().split(), ('page number', i))
print(f'pypdf {pypdf.__version__}, pdfplumber {pdfplumber.__version__}')
print(f'{len(r.pages)} letter pages, all numbered, text within bounds, no unresolved markers')
print(f'{len(fontdata)} fonts embedded and subset with Unicode maps')
print(f'{len(outline)} top-level bookmarks, {links} internal links resolved')
print(f'14 bibliography entries, {len(uris)} distinct HTTPS targets (syntax only)')
print('TeX SHA256', digest(tex))
print('PDF SHA256', digest(pdf))
