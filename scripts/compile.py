"""Compile the project from source, emitting a record after each successful module."""

import concurrent.futures as cf
import os
from pathlib import Path
import re
import shutil
import subprocess
import time

src = Path(__file__).resolve().parent.parent / 'lean'
start = time.monotonic()
files = {p.stem: p for p in src.glob('*.lean')}
# The frozen project uses one bare module name per internal import line.
deps = {
    n: set(re.findall(r'^import (\w+)', p.read_text(), re.M)) & set(files)
    for n, p in files.items()
}


def note(*msg):
    print(int(time.monotonic() - start), *msg, flush=True)


def depth(n):
    """Schedule prerequisites with long chains of dependents first."""
    return 1 + max((depth(m) for m in deps if n in deps[m]), default=0)


def job(n):
    now = time.monotonic()
    shutil.copyfile(files[n], n + '.lean')
    with open(n + '.log', 'w') as stream:
        r = subprocess.run(
            ['lean', '-j2', '-DwarningAsError=true', '-o', n + '.olean', n + '.lean'],
            stdout=stream, stderr=subprocess.STDOUT,
        )
    if r.returncode:
        note('ERROR', n, r.returncode, Path(n + '.log').read_text()[:1000])
        raise SystemExit(1)
    note('compile', n, round(time.monotonic() - now, 1))


jobs = int(os.environ.get('JOBS', 2))
with cf.ThreadPoolExecutor(max_workers=jobs) as pool:
    todo = set(files)
    done = set()
    running = {}
    while todo or running:
        ready = sorted([n for n in todo if deps[n] <= done], key=lambda n: (-depth(n), n))
        for n in ready[:jobs - len(running)]:
            todo.remove(n)
            running[pool.submit(job, n)] = n
        if not running:
            raise SystemExit('Import cycle')
        for f in cf.wait(running, return_when=cf.FIRST_COMPLETED).done:
            f.result()
            done.add(running.pop(f))
note('COMPLETE', len(done))
