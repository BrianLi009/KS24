#!/usr/bin/env python3
"""Check a pinned supporting source archive before extracting it."""
import argparse,json
from common import ROOT,digest,require
from pathlib import Path
ap=argparse.ArgumentParser(description=__doc__);ap.add_argument('path',type=Path);a=ap.parse_args()
records=json.loads((ROOT/'manifests/supporting-assets.json').read_text())
row=next((r for r in records if r['name']==a.path.name),None)
require(row is not None,'Unknown supporting archive')
require(digest(a.path)==(row['sha256'],row['bytes']),'Supporting archive checksum mismatch')
print('Verified '+a.path.name)
