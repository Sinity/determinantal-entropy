#!/usr/bin/env bash
# SPDX-License-Identifier: Apache-2.0
# Copyright 2026 Sinity
# Finite checks for "How much memory does a one-dependent sequence need?". Python 3.9 or later, standard library.
set -euo pipefail
cd "$(dirname "$0")"
for p in enclose.py orders.py reads_check.py memory.py; do echo "== $p"; python3 -IB "$p"; done
echo 'All checks passed'
