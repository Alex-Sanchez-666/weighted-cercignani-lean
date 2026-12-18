#!/usr/bin/env python3
"""Check the base build and read its proof inventory."""
import argparse
import csv
import json
from pathlib import Path
import re
import subprocess
import sys

sys.dont_write_bytecode = True
import readback
from verify import ROOT, check_sources, environment, sha, require

EVIDENCE = ROOT / 'evidence'


def recorded(path):
    return json.loads(path.read_text(encoding='utf-8'))


def manifest(folder, name):
    result = {}
    for row in (folder / name).read_text().splitlines():
        h, rel = row.split('  ', 1)
        require(re.fullmatch('[0-9a-f]{64}', h) and rel not in result, row)
        p = Path(rel)
        require(not p.is_absolute() and '..' not in p.parts and str(p) == rel, row)
        result[rel] = h
    return result


def audit(path, modules, table):
    """Match Lean's actual output to the manuscript inventory and source files."""
    stamp, digest = (path / 'MODULES_VERIFIED').read_text().splitlines()
    require(stamp and sha(path / 'BUILD.sha256') == digest, 'build seal')
    by_name = manifest(path, 'BUILD.sha256')
    meta = recorded(path / 'result.json')
    require(meta['source'] == sha(ROOT / 'SOURCE.sha256'), 'different source version')
    require(meta['modules'] == len(modules), 'wrong module count')
    require(meta['mathlib_manifest'] == sha(ROOT / 'audit/mathlib-manifest.json'), 'lock')
    objects = {m + '.olean' for m in modules} | {'AuditPaper.olean'}
    require({x for x in by_name if x.endswith('.olean')} == objects, 'build objects')
    for item in ['result.json', 'modules.tsv', 'AuditPaper.log', 'KernelReplay.log',
                 'Readback.log', 'readback.json']:
        require(sha(path / item) == by_name[item], 'stale evidence ' + item)
    with (path / 'modules.tsv').open() as stream:
        rows = list(csv.DictReader(stream, delimiter='\t'))
    require(sorted(r['module'] for r in rows) == sorted(modules), 'incomplete schedule')
    require(sum(int(r['warnings']) for r in rows) == meta['linter_warnings'], 'linter count')
    raw = (path / 'AuditPaper.log').read_text().strip()
    require(meta['audit'] == raw and 'sorryAx' not in raw, 'axiom report mismatch')
    match = re.fullmatch(r'PAPER_CHECK modules=(\d+) constants=(\d+) theorem_constants=(\d+) '
                         r'axioms=\[([^\]]*)\]', raw)
    require(match and set(match.group(4).split(', ')) ==
            {'Quot.sound', 'propext', 'Classical.choice'}, 'axiom list')
    kernel = (path / 'KernelReplay.log').read_text().splitlines()
    replay = meta['kernel']
    scale = re.fullmatch(r'REPLAY_OK modules=(\d+) constants=(\d+) theorem_constants=(\d+) '
                         r'duplicates=(\d+) compiler=(\d+)', replay)
    require(scale and replay == kernel[-1], 'missing replay result')
    m, n, t, d, c = map(int, scale.groups())
    require(m == len(modules) and [m, n + d + c, t + d] ==
            list(map(int, match.groups()[:3])), 'replay count')
    require(sum(s.startswith('REPEATED ') for s in kernel) == d, 'repetitions')
    require(sum(s.startswith('COMPILER ') for s in kernel) == c, 'compiler helpers')
    rb = recorded(path / 'readback.json')
    report = path / 'Readback.log'
    require(rb == meta['readback'] and sha(report) == rb['readback_sha256'], 'readback seal')
    places, blocks = readback.decode(report.read_text(), table, ROOT / 'src')
    number = sum(not r.get('extra') for r in table)
    proofs = {readback.full(x) for r in table for x in r['proofs']}
    definitions = {readback.full(x) for r in table for x in r['definitions']}
    require(not proofs & definitions and set(places) == proofs | definitions, 'symbol inventory')
    require(all(places[x][-1] == 'definition' for x in definitions), 'definition expected')
    require((number, len(blocks)-number, len(places), len(proofs)) ==
            (rb['numbered'], rb['additional_groups'], rb['declarations'], rb['proofs']),
            'readback counts')
    return places, blocks
