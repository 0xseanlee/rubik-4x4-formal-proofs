#!/bin/sh
# Re-checks the compiled proof with programs other than the Lean elaborator.
# Run after `lake build`, from the repository root.  Needs about 8 GB of memory and
# six minutes on four cores.  The tools ship with the Lean 4.37.1 toolchain.
set -eu
out=${1:-.recheck}
mkdir -p "$out"
bin=$(lake env printenv LEAN_SYSROOT)/bin
mods=$(ls Rubik4x4/*.lean PhysicalCube/Statement.lean PhysicalCube/Proof.lean | sed 's/\.lean$//; s#/#.#g')

echo "== leanchecker: replays every project declaration through the Lean kernel"
# One module at a time: all of them together can need more than 12 GB.
for m in $mods; do
  lake env "$bin/leanchecker" "$m"
  echo "$m ok"
done

echo "== lean4export: both final theorems with everything they use, including the core library"
lake env "$bin/leanexport" PhysicalCube.Proof -- \
  PhysicalCube.lower_bound_38 Rubik4x4.lower_bound_SSQTM_38 > "$out/ssqtm38.ndjson"
wc -l < "$out/ssqtm38.ndjson"

echo "== nanoda: a separate type checker written in Rust; only the three standard axioms permitted"
cat > "$out/nanoda.json" <<JSON
{"export_file_path":"$out/ssqtm38.ndjson","use_stdin":false,"num_threads":4,
 "stack_size_bytes":1073741824,
 "permitted_axioms":["propext","Classical.choice","Quot.sound"],
 "unpermitted_axiom_hard_error":true,"nat_extension":true,"string_extension":true,
 "pp_declars":["PhysicalCube.lower_bound_38","PhysicalCube.Statement","Rubik4x4.lower_bound_SSQTM_38"],
 "pp_to_stdout":true,"print_success_message":true}
JSON
"$bin/nanoda_bin" "$out/nanoda.json"

echo "== con-leche: a checker written in Lean, in the mode covered by its soundness theorem"
"$bin/con-leche" --verified "$out/ssqtm38.ndjson"

echo "== nanoda must reject the export after one digit of the counted integer is changed"
sed 's/695226333184532642251446996985524031488000/695226333184532642251446996985524031488001/' \
  "$out/ssqtm38.ndjson" > "$out/tampered.ndjson"
cmp -s "$out/ssqtm38.ndjson" "$out/tampered.ndjson" && { echo "nothing was changed"; exit 1; }
sed "s#$out/ssqtm38.ndjson#$out/tampered.ndjson#" "$out/nanoda.json" > "$out/tampered.json"
if "$bin/nanoda_bin" "$out/tampered.json" > "$out/tampered.log" 2>&1; then
  echo "tampered export was accepted"; exit 1
fi
grep -q 'assertion failed' "$out/tampered.log" || { cat "$out/tampered.log"; exit 1; }
echo "rejected, as it should be"
