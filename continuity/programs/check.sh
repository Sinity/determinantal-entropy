#!/usr/bin/env bash
# SPDX-License-Identifier: Apache-2.0
# Copyright 2026 Sinity
# Exact finite checks for "When is determinantal prediction continuous?". Python 3.9 or later, standard library.
set -euo pipefail
cd "$(dirname "$0")"
for p in exteriors.py masks.py odds/plane.py past_check.py; do echo "== $p"; python3 -IB "$p"; done
echo 'All exact checks passed'
