#!/usr/bin/env bash
# Offline only. All newly compiled sources and objects live in a new directory.
set -euo pipefail
export PYTHONDONTWRITEBYTECODE=1 PYTHONOPTIMIZE=0 LEAN_NUM_THREADS=2
unset LEAN_PATH
root="$(cd "$(dirname "$0")/.." && pwd)"
cd "$root"
: "${TAPROOT_DIR:?Set TAPROOT_DIR to the absolute path of a prepared pinned checkout}"
repo="$(cd "$TAPROOT_DIR" && pwd)"
work="$(mktemp -d "${TMPDIR:-/tmp}/schnorr.XXXXXXXX")"
work="$(cd "$work" && pwd)"
echo "Build directory retained at $work"
mkdir -p "$work/deps/Taproot" "$work/all" "$work/audit"
sha256sum --quiet -c evidence/sources.sha256
cp lean-toolchain "$work/"
lean --version | tee "$work/toolchain.log" | grep 'version 4.34.1,'
python3 scripts/inputs.py "$repo" | tee "$work/pins.log"
# Use exactly the Lake packages in the pinned manifest.
deps="$(python3 - "$repo" <<'PY'
from pathlib import Path
import json,sys
r=Path(sys.argv[1])
ps=json.loads((r/'lake-manifest.json').read_text())['packages']
ds=[r/'.lake/packages'/p['name']/'.lake/build/lib/lean' for p in ps]
print(':'.join(sorted(str(d) for d in ds if d.is_dir())))
PY
)"
test -n "$deps"
export LEAN_PATH="$work/deps:$deps"
cd "$work/deps"
for m in Curve BIP340 BIP340Props BIP340Security Pratt Primes Secp256k1; do
    src="$repo/Taproot/$m.lean"
    out="Taproot/$m.lean"
    if [[ "$m" == Curve || "$m" == Pratt ]]; then
        test "$(head -n 1 "$src")" = 'import Mathlib'
        { cat "$root/scripts/Imports.txt"; tail -n +2 "$src"; } >"$out"
    else
        cp "$src" "$out"
    fi
    echo "compile Taproot.$m"
    lean -j2 -Dpp.unicode.fun=true -DrelaxedAutoImplicit=false \
        -Dweak.linter.mathlibStandardSet=true -Dweak.linter.style.header=false \
        -DmaxSynthPendingDepth=3 -o "Taproot/$m.olean" "$out" 2>&1 | tee "$m.log"
done
python3 "$root/scripts/inputs.py" "$repo" "$work/deps" | tee "$work/inputs.log"
python3 "$root/scripts/replay.py" 7 | tee "$work/upstream.log"
cd "$work/all"
export LEAN_PATH="$work/all:$LEAN_PATH"
python3 "$root/scripts/compile.py" | tee "$work/compile.log"
python3 "$root/scripts/replay.py" 71 | tee "$work/replay.log"
python3 "$root/scripts/audit.py" "$root" "$work/audit" | tee "$work/axioms.log"
python3 "$root/scripts/claims.py" "$repo" "$work/claims" | tee "$work/claims.log"
echo "Verified 7 upstream modules, 71 local modules and the combined axiom audit."
