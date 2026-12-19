#!/usr/bin/env bash
# Run from the repository root on a trusted checkout.
set -euo pipefail
export PATH="$(lean --print-prefix)/bin:$PATH"
work=$(mktemp -d)
trap 'rm -rf -- "$work"' EXIT
lake build LastIterate.Lower.Simultaneous
lake env lean lower-bound/Audit.lean
targets=(
    LastIterate.Lower.sharp_wr
    LastIterate.Lower.sharp_wor
    LastIterate.Lower.sharp_interpolation
    LastIterate.Lower.no_power_saving
    LastIterate.Lower.fixed_radius
    LastIterate.Lower.gradient_lower
    LastIterate.Lower.simultaneous
)
printf 'Exporting %s\n' "${targets[@]}"
lake env leanexport LastIterate.Lower.Simultaneous -- \
    Quot Quot.mk Quot.lift Quot.ind "${targets[@]}" propext Classical.choice Quot.sound \
    Nat.add Nat.sub Nat.mul Nat.pow Nat.gcd Nat.div Nat.mod Nat.beq Nat.ble Nat.land Nat.lor \
    Nat.xor Nat.shiftLeft Nat.shiftRight String.ofList Char.ofNat List eagerReduce Nat \
    String.mk Char String > "$work/proofs.ndjson"
python3 - "$work" <<'PY'
import json
import pathlib
import sys

work = pathlib.Path(sys.argv[1])
config = {
    "export_file_path": str((work / "proofs.ndjson").resolve()),
    "use_stdin": False,
    "permitted_axioms": ["propext", "Classical.choice", "Quot.sound"],
    "unpermitted_axiom_hard_error": True,
    "num_threads": 2,
    "nat_extension": True,
    "string_extension": True,
}
(work / "nanoda.json").write_text(json.dumps(config))
PY
echo "Replaying the export with NanoDa"
nanoda_bin "$work/nanoda.json"
echo "Replaying the export with Lean"
leanchecker --from-export "$work/proofs.ndjson"
echo "Both kernel replays passed."
