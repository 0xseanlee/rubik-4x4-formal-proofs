#!/bin/sh
# Checks that AxiomAudit.lean rejects bad input.  Run after `lake build`.
# Each control adds one declaration to a copy of PhysicalCube/Proof.lean, compiles it, and
# requires the audit to fail and to name the planted problem.
set -eu
out=${1:-.recheck/audit}
rm -rf "$out"
libs=.lake/build/lib/lean

control() { # name, expected text, declaration
  d=$out/$1; mkdir -p "$d/PhysicalCube"
  # modules other than PhysicalCube.Proof come from the real build
  ln -s "$PWD/$libs/Rubik4x4" "$d/Rubik4x4"
  ln -s "$PWD/$libs/PhysicalCube/Statement.olean" "$d/PhysicalCube/Statement.olean"
  { sed '/^end PhysicalCube/d' PhysicalCube/Proof.lean; echo "$3"; echo 'end PhysicalCube'; } > "$d/Proof.lean"
  lake env sh -c "LEAN_PATH='$d' lean -o '$d/PhysicalCube/Proof.olean' '$d/Proof.lean'" > "$d/compile.log" 2>&1
  if lake env sh -c "LEAN_PATH='$d' lean AxiomAudit.lean" > "$d/audit.log" 2>&1; then
    echo "$1: audit PASSED on bad input"; return 1
  fi
  tr '\n' ' ' < "$d/audit.log" | grep -q "axiom audit FAILED: \[.*$2" ||
    { echo "$1: audit failed for another reason"; tail -20 "$d/audit.log"; return 1; }
  echo "$1: rejected ($2)"
}

control axiom 'axiom PhysicalCube.cheat' 'axiom cheat : 1 = 2
theorem planted : 1 = 2 := cheat' & p1=$!
control sorry 'axiom in closure: sorryAx' 'theorem planted : 1 = 2 := by sorry' & p2=$!
control native_decide 'native_decide' 'theorem planted : 10 % 3 = 1 := by native_decide' & p3=$!
control implemented_by 'implemented_by PhysicalCube.planted' 'def other : Nat := 1
@[implemented_by other] def planted : Nat := 2' & p4=$!
status=0
for p in $p1 $p2 $p3 $p4; do wait "$p" || status=1; done
exit $status
