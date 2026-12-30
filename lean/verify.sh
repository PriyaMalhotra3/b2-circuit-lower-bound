#!/usr/bin/env bash
# Copyright 2026 Google LLC
#
# Licensed under the Apache License, Version 2.0 (the "License");
# you may not use this file except in compliance with the License.
# You may obtain a copy of the License at
#
#     http://www.apache.org/licenses/LICENSE-2.0
#
# Unless required by applicable law or agreed to in writing, software
# distributed under the License is distributed on an "AS IS" BASIS,
# WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
# See the License for the specific language governing permissions and
# limitations under the License.

# Verifies the Lean 4 formalization end to end. See usage() below.
set -euo pipefail

cd "$(dirname "${BASH_SOURCE[0]}")"

readonly PACKAGES=(
  "geometry_lean:Geometry"
  "walks_lean:Walks"
  "compression_lean:Compression"
  "model_transfer_lean:ModelTransfer"
  "superlinear_lean:Superlinear"
)

usage() {
  cat <<'EOF'
Usage: ./verify.sh [--hygiene-only] [--with-lean4checker] [--fresh]

Requires `lean` and `lake` in PATH (for example through elan) and python3 >= 3.11.

Steps:
  1. Source and configuration hygiene checks (no Lean needed).
  2. `lake build` of all five packages, including each Challenge library.
  3. Kernel-level comparison of every Challenge.lean theorem with the theorem
     of the same name in the proof library, plus an axiom audit.

Options:
  --hygiene-only       Run step 1 only.
  --with-lean4checker  Also replay every module of all five packages through
                       the kernel with `leanchecker` (the successor of
                       lean4checker, bundled with the Lean toolchain).
                       Memory hungry: the Superlinear replay peaked near
                       68 GiB with LEAN_NUM_THREADS=16.
  --fresh              Also replay Superlinear.FinalTheorem and everything it
                       imports, including Mathlib, into an empty environment.
                       Single threaded: about 48 minutes and 7 GiB.
  -h, --help           Show this message.
EOF
}

hygiene_only=0
with_checker=0
with_fresh=0
for arg in "$@"; do
  case "$arg" in
    --hygiene-only) hygiene_only=1 ;;
    --with-lean4checker) with_checker=1 ;;
    --fresh) with_fresh=1 ;;
    -h|--help) usage; exit 0 ;;
    *) echo "unknown option: $arg" >&2; usage >&2; exit 2 ;;
  esac
done

step() { printf '\n==> %s\n' "$*"; }

step "Hygiene checks"
python3 - <<'PY'
import hashlib
import json
import pathlib
import re
import sys
import tomllib

TOOLCHAIN = "leanprover/lean4:v4.33.1"
MATHLIB_URL = "https://github.com/leanprover-community/mathlib4.git"
MATHLIB_REV = "0df444a360eaa60ab8c11dca51a86af692955474"
PACKAGES = {
    "geometry_lean": "Geometry",
    "walks_lean": "Walks",
    "compression_lean": "Compression",
    "model_transfer_lean": "ModelTransfer",
    "superlinear_lean": "Superlinear",
}
# Digests of the whole file, and of the file without its license header.
CHALLENGE_SHA256 = {
    "compression_lean":
        "838e504de7d0f0fdf2a25ede787c8571ba5d5f8e35c5acf74516897eda6e2214",
    "geometry_lean":
        "87d39ed1b18089fb5e385e742b318b8d5ff418fe22c22645a2935651fb0bbf89",
    "model_transfer_lean":
        "e8df6e26c329c723a33f639445a3236ce520a0c03f11b755b766eea20e54b1b3",
    "superlinear_lean":
        "54f431204ba262c325697b56429fbccbd427e5635d8be010904c2d7171471940",
    "walks_lean":
        "fdaa2108a89104feac8597fe65bf63632575a049709b5ae8865a8ab24e872927",
}
CHALLENGE_BODY_SHA256 = {
    "compression_lean":
        "fe360829ceefb89d72005ed259ce6e89645231d4a1e98023bed78930a6796514",
    "geometry_lean":
        "dfc8afc7bd647f5a372bee3682b257957cd6cb57cc3cfeccae8fc08fe8ed7cad",
    "model_transfer_lean":
        "721d91d00670c821ed13281abcc8a831294357df54659b87ed2079131c4e85e4",
    "superlinear_lean":
        "7ad32b202a564c294f18cc6e2d304c7b1f0401935722f7f9887c28fe928fc001",
    "walks_lean":
        "1d3b390e8c178d8be601f7f34e9ca0876ec30df59db2a1ae2b6f85b97724d278",
}
FORBIDDEN = re.compile(
    r"\b(sorry|sorryAx|admit|axiom|native_decide|unsafe|partial"
    r"|implemented_by|extern|csimp|ofReduceBool|ofReduceNat|trustCompiler"
    r"|run_cmd|run_elab|elab|elab_rules|initialize|builtin_initialize"
    r"|addDeclWithoutChecking|skipKernelTC)\b"
    r"|\+native\b|\bwarn\.sorry\b|\bwarningAsError\b|\bdebug\.")

errors = []


def strip_comments_and_strings(src):
  """Blanks out comments and string literals, preserving line numbers."""
  out = []
  i, n, depth = 0, len(src), 0
  while i < n:
    two = src[i:i + 2]
    if depth:
      if two == "/-":
        depth += 1
        i += 2
      elif two == "-/":
        depth -= 1
        i += 2
      else:
        if src[i] == "\n":
          out.append("\n")
        i += 1
    elif two == "/-":
      depth = 1
      out.append(" ")
      i += 2
    elif two == "--":
      while i < n and src[i] != "\n":
        i += 1
    elif src.startswith("'\"'", i):
      out.append(" ")
      i += 3
    elif src[i] == '"':
      i += 1
      while i < n and src[i] != '"':
        if src[i] == "\n":
          out.append("\n")
        i += 2 if src[i] == "\\" else 1
      i += 1
      out.append(" ")
    else:
      out.append(src[i])
      i += 1
  if depth:
    raise ValueError("unterminated block comment")
  return "".join(out)


def check_sources():
  files = sorted(p for p in pathlib.Path(".").rglob("*.lean")
                 if ".lake" not in p.parts)
  lines = 0
  for path in files:
    src = path.read_text(encoding="utf-8")
    lines += src.count("\n")
    if not src.startswith("-- Copyright 2026 Google LLC\n"):
      errors.append(f"{path}: missing license header")
    is_challenge = path.name == "Challenge.lean"
    code = strip_comments_and_strings(src)
    for num, line in enumerate(code.splitlines(), 1):
      for match in FORBIDDEN.finditer(line):
        if is_challenge and match.group(0) == "sorry":
          continue
        errors.append(f"{path}:{num}: forbidden token `{match.group(0)}`")
  print(f"scanned {len(files)} .lean files ({lines} lines)")


def check_package(pkg, lib):
  root = pathlib.Path(pkg)
  data = (root / "Challenge.lean").read_bytes()
  body = data.partition(b"\n\n")[2]
  for part, content, pins in (("file", data, CHALLENGE_SHA256),
                              ("body", body, CHALLENGE_BODY_SHA256)):
    digest = hashlib.sha256(content).hexdigest()
    if digest != pins[pkg]:
      errors.append(
          f"{pkg}/Challenge.lean: {part} sha256 {digest} does not match pin")
  toolchain = (root / "lean-toolchain").read_text().strip()
  if toolchain != TOOLCHAIN:
    errors.append(f"{pkg}/lean-toolchain: {toolchain} != {TOOLCHAIN}")

  lake = tomllib.loads((root / "lakefile.toml").read_text())
  options = lake.get("leanOptions", {})
  if options.get("warningAsError") is not True:
    errors.append(f"{pkg}/lakefile.toml: warningAsError must be true")
  if "warn" in options:
    errors.append(f"{pkg}/lakefile.toml: package-level warn.* option")
  if set(lake.get("defaultTargets", [])) != {lib, "Challenge"}:
    errors.append(f"{pkg}/lakefile.toml: unexpected defaultTargets")
  for lean_lib in lake.get("lean_lib", []):
    expected = {"warn": {"sorry": False}} if (
        lean_lib["name"] == "Challenge") else {}
    if lean_lib.get("leanOptions", {}) != expected:
      errors.append(
          f"{pkg}/lakefile.toml: unexpected leanOptions for {lean_lib['name']}")
  for table in [lake, *lake.get("lean_lib", [])]:
    for key in ("moreLeanArgs", "weakLeanArgs", "moreServerOptions"):
      if key in table:
        errors.append(f"{pkg}/lakefile.toml: unexpected {key}")
  mathlib = [r for r in lake.get("require", []) if r["name"] == "mathlib"]
  if len(mathlib) != 1 or mathlib[0].get("git") != MATHLIB_URL or (
      mathlib[0].get("rev") != MATHLIB_REV):
    errors.append(f"{pkg}/lakefile.toml: mathlib is not pinned as expected")

  manifest = json.loads((root / "lake-manifest.json").read_text())
  for dep in manifest["packages"]:
    if dep["type"] == "git" and not re.fullmatch(r"[0-9a-f]{40}", dep["rev"]):
      errors.append(f"{pkg}/lake-manifest.json: {dep['name']} is not pinned")
  locked = [d for d in manifest["packages"] if d["name"] == "mathlib"]
  if len(locked) != 1 or locked[0].get("rev") != MATHLIB_REV or (
      locked[0].get("url") != MATHLIB_URL):
    errors.append(f"{pkg}/lake-manifest.json: unexpected mathlib revision")


check_sources()
for package, library in PACKAGES.items():
  check_package(package, library)
if errors:
  print("\n".join(errors), file=sys.stderr)
  sys.exit(1)
print("hygiene checks passed")
PY

if (( hygiene_only )); then
  exit 0
fi

tmp="$(mktemp -d)"
trap 'rm -rf "$tmp"' EXIT

for entry in "${PACKAGES[@]}"; do
  step "lake build: ${entry%%:*}"
  (cd "${entry%%:*}" && lake build)
done

# Compares the compiled Challenge module with the compiled proof library. Both
# modules declare the same names, so they are loaded into separate environments.
cat > "$tmp/Compare.lean" <<'EOF'
import Lean
open Lean

def allowedAxioms : List Name := [``propext, ``Classical.choice, ``Quot.sound]

def lookup (env : Environment) (n : Name) : Option ConstantInfo :=
  env.checked.get.find? n

def ctorNames : ConstantInfo → List Name
  | .inductInfo v => v.ctors
  | _ => []

/-- Everything reachable from `roots`; `proofs` also follows theorem proofs. -/
partial def reachable (env : Environment) (proofs : Bool) (roots : List Name) :
    IO (Std.HashMap Name ConstantInfo) := do
  let mut seen : Std.HashMap Name ConstantInfo := {}
  let mut todo := roots
  while true do
    let n :: rest := todo | break
    todo := rest
    if seen.contains n then continue
    let some ci := lookup env n | throw <| .userError s!"unknown constant {n}"
    seen := seen.insert n ci
    todo := ci.type.getUsedConstants.toList ++ ctorNames ci ++ todo
    if proofs || !(ci matches .thmInfo _) then
      if let some v := ci.value? (allowOpaque := true) then
        todo := v.getUsedConstants.toList ++ todo
  return seen

def sameDecl (a b : ConstantInfo) : Bool :=
  a.levelParams == b.levelParams && a.type == b.type && ctorNames a == ctorNames b &&
    match a, b with
    | .thmInfo _, .thmInfo _ => true
    | .defnInfo x, .defnInfo y => x.value == y.value && x.safety == y.safety
    | .opaqueInfo x, .opaqueInfo y => x.value == y.value
    | .axiomInfo _, .axiomInfo _ | .quotInfo _, .quotInfo _ => true
    | .inductInfo _, .inductInfo _ | .ctorInfo _, .ctorInfo _ | .recInfo _, .recInfo _ => true
    | _, _ => false

def main (args : List String) : IO UInt32 := do
  let [lib, expected] := args | throw <| .userError "usage: Compare LIB COUNT"
  initSearchPath (← findSysroot)
  let challenge ← importModules #[{ module := `Challenge }] {}
  let solution ← importModules #[{ module := lib.toName }] {}
  let some idx := challenge.getModuleIdx? `Challenge | throw <| .userError "no Challenge module"
  let mut targets := #[]
  for (n, ci) in challenge.constants.map₁.toList do
    if challenge.getModuleIdxFor? n == some idx && !n.isInternalDetail then
      unless ci matches .thmInfo _ do throw <| .userError s!"{n} is not a theorem"
      targets := targets.push (n, ci)
  unless targets.size == expected.toNat! do
    throw <| .userError s!"expected {expected} Challenge theorems, found {targets.size}"
  for (n, ci) in targets do
    let some sol := lookup solution n | throw <| .userError s!"{n} is missing from {lib}"
    unless sameDecl ci sol do throw <| .userError s!"{n}: statement differs from Challenge"
  -- The definitions that the statements refer to must agree as well.
  let roots := targets.toList.flatMap fun (_, ci) => ci.type.getUsedConstants.toList
  let statement ← reachable challenge false roots
  for (n, ci) in statement.toList do
    let some sol := lookup solution n | throw <| .userError s!"{n} is missing from {lib}"
    unless sameDecl ci sol do throw <| .userError s!"definition {n} differs from Challenge"
  let proofs ← reachable solution true (targets.toList.map (·.1))
  let axioms := (proofs.toList.filter (·.2 matches .axiomInfo _)).map (·.1)
  for ax in axioms do
    unless allowedAxioms.contains ax do throw <| .userError s!"disallowed axiom {ax}"
  IO.println s!"{lib}: {targets.size} theorem(s) match Challenge.lean, \
    {statement.size} constants under the statements agree, \
    {proofs.size} constants under the proofs use only axioms {axioms}"
  return 0
EOF

compare() {
  local pkg="$1" lib="$2" count
  count="$(grep -c '^theorem ' "$pkg/Challenge.lean")"
  (
    cd "$pkg"
    # Every package has a module named Challenge, so put this package first.
    LEAN_PATH="$PWD/.lake/build/lib/lean:$(lake env printenv LEAN_PATH)" \
      lean --run "$tmp/Compare.lean" "$lib" "$count"
  )
}

step "Challenge statements and transitive axioms"
for entry in "${PACKAGES[@]}"; do
  compare "${entry%%:*}" "${entry##*:}"
done

step "Headline theorem"
cat > "$tmp/Headline.lean" <<'EOF'
import Superlinear.FinalTheorem

open Superlinear in
example :
    ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
      ∀ C : ModelTransfer.B2Circuit N,
        (∀ x : Fin N → Bool, C.eval x = L_NP N x) →
        (1 / 10 : ℝ) * (N : ℝ) * Real.sqrt (Real.logb 2 (N : ℝ)) < (C.numGates : ℝ) :=
  Superlinear.np_superlinear_b2_lower_bound

#check @Superlinear.np_superlinear_b2_lower_bound
#print axioms Superlinear.np_superlinear_b2_lower_bound
EOF
headline="$(cd superlinear_lean && lake env lean "$tmp/Headline.lean")"
printf '%s\n' "$headline"
expected="'Superlinear.np_superlinear_b2_lower_bound' depends on axioms:"
expected+=" [propext, Classical.choice, Quot.sound]"
if [[ "$(tr -s '[:space:]' ' ' <<<"$headline")" != *"$expected"* ]]; then
  echo "unexpected axiom report for the headline theorem" >&2
  exit 1
fi

if (( with_checker )); then
  for entry in "${PACKAGES[@]}"; do
    step "leanchecker: ${entry##*:}"
    (cd "${entry%%:*}" && time lake env leanchecker "${entry##*:}")
  done
fi

if (( with_fresh )); then
  step "leanchecker --fresh Superlinear.FinalTheorem"
  (cd superlinear_lean && time lake env leanchecker --fresh Superlinear.FinalTheorem)
fi

step "All requested checks passed"
