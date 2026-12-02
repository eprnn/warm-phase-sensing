#!/usr/bin/env bash
set -euo pipefail

cd -- "$(dirname -- "$0")"
output=$(mktemp -d)
trap 'rm -rf -- "$output"' EXIT
sources=(OneSiteSLD.lean BumpRisk.lean CoveringRisk.lean AssistedBiasEntropy.lean BathSpectrum.lean Attain.lean
    MetrologyCore/FlaggedSLD.lean MetrologyCore/KernelTangent.lean
    MetrologyCore/SLDMeasurement.lean MetrologyCore/SLDExistence.lean
    MetrologyCore/SLDExistenceAttainment.lean
    ListRisk.lean FiniteFisher.lean ListRiskQFI.lean FiniteListRisk.lean ColdWindow.lean
    FixedPopulationGauge.lean OccupationTransfer.lean FlaggedPopulation.lean
    ThermalGaugeReduction.lean ThermalGaugeMinimum.lean)

python3 - "${sources[@]}" <<'PY'
import hashlib
import json
from pathlib import Path
import sys
import tomllib

pin = "f897ebcf72cd16f89ab4577d0c826cd14afaafc7"
project = tomllib.loads(Path("lakefile.toml").read_text())
locked = json.loads(Path("lake-manifest.json").read_text())
for packages in (project["require"], locked["packages"]):
    if [p["rev"] for p in packages if p["name"] == "mathlib"] != [pin]:
        raise SystemExit("Unexpected Mathlib revision")
print(f"Mathlib revision: {pin}")
for path in map(Path, sys.argv[1:]):
    print(f"{hashlib.sha256(path.read_bytes()).hexdigest()}  {path.as_posix()}")
PY

version=$(lake env lean --version)
printf '%s\n' "$version"
if [[ $version != *"version 4.24.0,"* || $version != *"797c613eb9b6d4ec95db23e3e00af9ac6657f24b"* ]]; then
    printf 'Unexpected Lean toolchain\n' >&2
    exit 1
fi

for source in "${sources[@]}"; do
    printf 'Command: lake env lean --trust=0 -DwarningAsError=true %s\n' "$source"
    lake env lean --trust=0 -DwarningAsError=true "$source" > "$output/${source##*/}.txt"
    cat "$output/${source##*/}.txt"
done

python3 - "$output" "${sources[@]}" <<'PY'
from pathlib import Path
import re
import sys

allowed = {"propext", "Classical.choice", "Quot.sound"}
out = Path(sys.argv[1])
for source in map(Path, sys.argv[2:]):
    expected = re.findall(r"^#print axioms ([\w.]+)$", source.read_text(), re.M)
    log = (out / f"{source.name}.txt").read_text()
    reports = re.findall(r"^'([^']+)' (?:depends on axioms: \[([^\]]*)\]|does not depend on any axioms)$", log, re.M)
    if (not expected and source.parent != Path("MetrologyCore")) or len(reports) != len(expected) or any(
        name != want and name.rpartition(".")[2] != want
        for (name, _), want in zip(reports, expected, strict=True)
    ):
        raise SystemExit(f"Unexpected axiom declarations in {source.name}: {reports}")
    if any(set(re.findall(r"[\w.]+", a)) - allowed for _, a in reports):
        raise SystemExit(f"Unexpected axiom dependency in {source.name}: {reports}")
print("Strict check passed. All reported dependencies are standard Lean axioms.")
PY
