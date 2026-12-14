"""Replay in bounded batches. Leanchecker can match prefixes, so check exact output."""
import os
from pathlib import Path
import subprocess
import sys

modules = sorted(str(f.with_suffix('')).replace('/', '.') for f in Path('.').rglob('*.lean'))
if len(modules) != int(sys.argv[1]):
    sys.exit('Unexpected module count')
for i in range(0, len(modules), 6):
    batch = modules[i:i+6]
    result = subprocess.run(['leanchecker', '--verbose', *batch], text=True,
                            capture_output=True, env=dict(os.environ, LEAN_NUM_THREADS='1'))
    if (result.returncode or result.stderr or
            sorted(result.stdout.splitlines()) != ['replaying ' + m for m in batch]):
        sys.exit(f'Failed replay of {batch}\n{result.stdout}\n{result.stderr}')
    print(result.stdout, end='', flush=True)
print('COMPLETE', len(modules))
