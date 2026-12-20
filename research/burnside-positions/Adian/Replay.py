"""Reproduce the combinatorics and a second independent check of the table product."""
from pathlib import Path
import subprocess
import sys

here = Path(__file__).resolve().parent
repo = Path(sys.argv[1]).resolve()
for name in ['Arshon', 'thresholds', 'check_codes', 'Transfer', 'FiniteCheck']:
    print(name + '.py', flush=True)
    arg = [str(repo)] if name == 'FiniteCheck' else []
    subprocess.run([sys.executable, '-B', str(here/(name+'.py')), *arg], check=True)
