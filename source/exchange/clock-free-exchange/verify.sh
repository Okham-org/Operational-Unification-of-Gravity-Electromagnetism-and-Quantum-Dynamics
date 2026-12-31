#!/bin/bash
set -euo pipefail
cd "$(dirname "$0")"
export PYTHONDONTWRITEBYTECODE=1 PYTHONPATH="$PWD/.."
python3 -B audit.py
python3 -B - <<'PY'
from pathlib import Path
import tempfile,subprocess,sys
with tempfile.TemporaryDirectory() as d:
    p=Path(d)
    def repeat(name,script,*args):
        data=subprocess.check_output([sys.executable,'-B',script,*args])
        if Path(name).read_bytes()!=data:raise RuntimeError('output differs: '+name)
        (p/name.split('/')[-1]).write_bytes(data)
    repeat('systems.json','compute.py')
    repeat('summary.txt','compare.py',p/'systems.json',p/'comparison.csv')
    repeat('shared.txt','shared.py',p/'shared.json')
    repeat('limits.json','limits.py')
    repeat('mech/control.txt','mech/control.py')
    repeat('quanta/results.txt','quanta/quanta.py')
    for f in ['comparison.csv','shared.json']:
        if (p/f).read_bytes()!=Path(f).read_bytes():raise RuntimeError(f)
    print('All numerical outputs reproduced byte for byte.')
PY
if [[ "${1:-}" == "--lean" ]]; then
    bash ../verify.sh --lean
fi
