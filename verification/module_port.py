"""Reversible visibility changes from v1.0.0 to the Lean module system."""
import re

helpers = [
    'clippedMagnitude', 'clippedMagnitude_nonneg', 'clippedMagnitude_le_four',
    'four_thirds_le_clippedMagnitude', 'abs_sub_clippedMagnitude_le',
    'clippedMain', 'clippedError', 'abs_clippedMain', 'abs_clippedError',
    'evenOdd_cover', 'evenC_disjoint_oddS', 'evenS_disjoint_oddS',
    'evenCosineCoefficient_isSign', 'evenSineCoefficient_isSign',
    'oddSineCoefficient_isSign',
]


def to_module(name, raw):
    if name == 'Solution':
        raw = raw.replace('import Challenge\n', 'import Statements\n')
    if name == 'FourTest':
        raw = raw.replace('\nlemma third_root ', '\nprivate lemma third_root ')
    if name == 'FlatSigns':
        for helper in helpers:
            raw = re.sub(r'^private (def|theorem|lemma) '+helper+r'\b', r'\1 '+helper, raw, flags=re.M)
    raw = re.sub('^import ', 'public import ', raw, flags=re.M)
    end = list(re.finditer(r'^public import [\w.]+.*$', raw, re.M))[-1].end()
    return 'module\n\n'+raw[:end]+'\n\n@[expose] public section'+raw[end:]


def release_source(name, source):
    """Call with the v1.0.0 module name. Its Challenge now lives in Statements."""
    raw = source.removeprefix('module\n\n').replace('\n\n@[expose] public section', '', 1)
    raw = re.sub('^public import ', 'import ', raw, flags=re.M)
    if name == 'Solution':
        raw = raw.replace('import Statements\n', 'import Challenge\n')
    if name == 'FourTest':
        raw = raw.replace('\nprivate lemma third_root ', '\nlemma third_root ')
    if name == 'FlatSigns':
        for helper in helpers:
            raw = re.sub(r'^(def|theorem|lemma) '+helper+r'\b', r'private \1 '+helper, raw, flags=re.M)
    if to_module(name, raw) != source:
        raise ValueError('Visibility transformation mismatch for '+name)
    return raw.encode('utf-8')
