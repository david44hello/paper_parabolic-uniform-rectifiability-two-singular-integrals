#!/usr/bin/env bash
# Copyright (C) Dave Goel 2026--now. See LICENSE.
set -euo pipefail
cd -- "$(dirname -- "$0")/.."
(cd .. && sha256sum -c lean/FROZEN_STATEMENTS_SHA256SUMS)
if [[ ${1:-} == --test ]]; then
    test "$(grep -c '^#print axioms ' PrintAxioms.lean)" = 28
    exit
fi
if [[ ! -s .lake/packages/mathlib/.lake/build/lib/lean/Mathlib.olean ]]; then
    lake exe cache get
fi
lake build Parabolic RegistryChallenge RegistrySolution
lake env lean PrintAxioms.lean
lake comparator
