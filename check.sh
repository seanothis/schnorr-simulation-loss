#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
if [[ $# -ne 1 || ( $1 != --evidence && $1 != --offline ) ]]; then
    echo 'Usage: bash check.sh --evidence | --offline' >&2
    exit 2
fi
export LC_ALL=C.UTF-8 PYTHONDONTWRITEBYTECODE=1 PYTHONOPTIMIZE=0
sha256sum --quiet -c SHA256SUMS
python3 scripts/freeze.py
python3 scripts/evidence.py
python3 scripts/claims.py
python3 checks/run.py
if [[ $1 == --offline ]]; then
    bash scripts/verify.sh
fi
