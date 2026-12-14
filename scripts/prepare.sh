#!/usr/bin/env bash
# Explicit network opt-in. The destination must be new and outside this repository.
set -euo pipefail
unset LEAN_PATH
root="$(cd "$(dirname "$0")/.." && pwd)"
if [[ $# != 1 || $1 != /* || -e $1 || -L $1 ]]; then
    echo "Usage: bash scripts/prepare.sh /new/absolute/path/to/taproot-lean" >&2
    exit 2
fi
repo="$(realpath -m "$1")"
case "$repo/" in
    "$root/"*) echo 'Choose a destination outside the artifact' >&2; exit 2 ;;
esac
pin=f2c623b6143ec3c2c385357deefba819a251bbfe
cd "$root"
lean --version | grep 'version 4.34.1,'
mkdir -- "$repo"
cd "$repo"
git init -q
git remote add origin https://github.com/dni/taproot-lean.git
git fetch --depth 1 origin "$pin"
git checkout --detach FETCH_HEAD
test "$(git rev-parse HEAD)" = "$pin"
cmp lean-toolchain "$root/lean-toolchain"
# Preserve the checked-in lake-manifest.json. Do not run lake update.
lake exe cache get
lake build VCVio.CryptoFoundations.FiatShamir.Sigma.Security \
    VCVio.CryptoFoundations.FiatShamir.QueryBounds \
    VCVio.CryptoFoundations.FiatShamir.Sigma \
    VCVio.CryptoFoundations.FiatShamir.Sigma.Stateful.Chain.Reduction \
    VCVio.CryptoFoundations.SignatureAlg \
    VCVio.ProgramLogic.Tactics.Relational VCVio.EvalDist.Monad.Branch \
    VCVio.OracleComp.QueryTracking.CachingOracle VCVio.OracleComp.EvalDist.Measure \
    VCVio.EvalDist.ProbabilityBounds VCVio.OracleComp.Constructions.UniformFinMeasure \
    VCVio.OracleComp.Constructions.SampleableType.Measure
python3 "$root/scripts/inputs.py" "$repo"
echo "Prepared checkout at $repo"
