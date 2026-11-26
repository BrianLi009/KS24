#!/usr/bin/env python3
"""Ensure every diagram node has existing proof/evidence and mapped release inputs."""
import json,re
from common import ROOT,require,manifest,verify_repository

def main():
    verify_repository()
    data=json.loads((ROOT/'manifests/blueprint.json').read_text())
    diagram=(ROOT/'docs/blueprint-figure.tex').read_text()
    ids=re.findall(r'\\node\[[^\]]+\]\s*\((\w+)\)',diagram)
    mapped=[n['id'] for n in data['nodes']]
    require(len(ids)==len(set(ids)) and len(mapped)==len(set(mapped)),'Duplicate blueprint node')
    require(set(ids)==set(mapped),f'Unmapped/missing blueprint nodes: {set(ids)^set(mapped)}')
    m=manifest();inputs={r['path'] for r in m['files']}
    assets={a['name'] for a in m['assets']}|{a['name'] for a in json.loads((ROOT/'manifests/supporting-assets.json').read_text())}
    used=set()
    for n in data['nodes']:
        require(n['proofs'] or n['evidence'] or n['inputs'] or n['assets'],'Unsupported blueprint node')
        for p in n['proofs']:
            text=(ROOT/p['path']).read_text()
            for symbol in p['symbols']:require(symbol in text,f'Missing theorem symbol {symbol}: {p["path"]}')
        for p in n['evidence']:require((ROOT/p).exists(),f'Missing evidence: {p}')
        require(set(n['inputs'])<=inputs,'Unmapped decoded input')
        require(set(n['assets'])<=assets,'Unmapped release asset')
        used.update(n['inputs'])
    # Final lists are redundant projections, whose identity checks support the runtime boundary.
    require(inputs-used=={p for p in inputs if '/final' in p},'Certificate input absent from blueprint')
    for p in data['runtime_boundary']['evidence']:require((ROOT/p).exists(),f'Missing runtime evidence: {p}')
    require('docs/blueprint.png' in (ROOT/'README.md').read_text(),'README does not embed the diagram')
    print(f'PASS: all {len(ids)} diagram nodes, runtime boundary and {len(inputs)} decoded inputs mapped.')
if __name__=='__main__':main()
