#!/usr/bin/env bash
# Run from the repository root using the pinned Linux toolchain.
set -euo pipefail

lake build
lake test
lake env lean -DwarningAsError=true Audit.lean
lake env leanchecker -v LeapSmear
lake env leanchecker-paranoid -v LeapSmear

# Exercise the actual command-line parser, including malformed fractions.
cli=.lake/build/bin/smear
check_result() {
  local expected="$1" actual
  shift
  actual=$("$cli" "$@")
  if [[ "$actual" != "$expected" ]]; then
    printf 'For %s, expected "%s" and got "%s"\n' "$*" "$expected" "$actual" >&2
    return 1
  fi
}
check_invalid() {
  local status=0
  "$cli" "$@" >/dev/null 2>&1 || status=$?
  if [[ "$status" -ne 2 ]]; then
    printf 'Expected exit 2 for %s, got %s\n' "$*" "$status" >&2
    return 1
  fi
}
check_result '43200' positive forward 43200.5
check_result '86401/2' positive inverse 43200
check_result '86399/2' negative inverse 43200
check_result '43200/86401' positive offset 43201
check_result '-43200/86399' negative offset 43199
check_result 'inserted second (23:59:60 UTC)' positive offset 43200
check_result '-1/2' positive forward -0.5
check_result '28800/86399' negative forward 1/3
check_result '27/27000312500' positive forward 0.000000001
check_result '1/3' negative inverse "$("$cli" negative forward 1/3)"
check_invalid positive inverse 1/0
check_invalid negative forward 1/2/3
check_invalid negative forward 1.2.3
check_invalid positive forward 1.
check_invalid negative inverse
check_invalid invalid forward 0
check_invalid positive unknown 0
echo 'CLI checks passed.'

# Export the named theorems and their transitive dependencies, without the CLI.
work=$(mktemp -d .lake/smear-check.XXXXXXXX)
trap 'rm -rf -- "$work"' EXIT
mapfile -t roots < <(awk '/^theorem / {print "LeapSmear." $2}' LeapSmear.lean)
test "${#roots[@]}" -gt 0
printf 'Checking %d theorems and their dependencies.\n' "${#roots[@]}"
lake env leanexport LeapSmear -- "${roots[@]}" > "$work/proofs.jsonl"
lake env con-ron --verified "$work/proofs.jsonl"
lake env con-leche --verified "$work/proofs.jsonl"
cat > "$work/nanoda.json" <<JSON
{
  "export_file_path": "$work/proofs.jsonl",
  "permitted_axioms": ["propext", "Classical.choice", "Quot.sound"],
  "unpermitted_axiom_hard_error": true,
  "nat_extension": true,
  "string_extension": true,
  "pp_to_stdout": true,
  "pp_declars": [],
  "print_success_message": true
}
JSON
lake env nanoda_bin "$work/nanoda.json"
