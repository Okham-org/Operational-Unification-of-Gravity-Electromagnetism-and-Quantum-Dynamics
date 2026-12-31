#!/bin/bash
set -euo pipefail
cd "$(dirname "$0")"
export PYTHONDONTWRITEBYTECODE=1 PYTHONPATH="$PWD/.."
python3 -B audit.py
python3 -B - <<'PY'
from pathlib import Path
import tempfile,subprocess,sys
def repeat(name,script,*args):
    data=subprocess.check_output([sys.executable,'-B',script,*args])
    if data!=Path(name).read_bytes():raise RuntimeError('output differs: '+name)
with tempfile.TemporaryDirectory() as d:
    repeat('results.txt','experiment.py',d)
    for f in ['systems.json','ranges.csv']:
        if (Path(d)/f).read_bytes()!=Path(f).read_bytes():raise RuntimeError(f)
    repeat('heat/resultados.txt','heat/heat.py')
    repeat('heat/systems.json','heat/heat.py','--json')
    print('Numerical tables and the two sets of equations reproduced byte for byte.')
PY
if [[ "${1:-}" == "--lean" ]]; then
    bash ../verify.sh --lean
fi
