#!/usr/bin/env bash
# SPDX-License-Identifier: Apache-2.0
# Copyright 2026 Sinity
# Exact finite checks for "One discrete draw for a continuous determinantal process". Python 3.9 or later, standard library.
set -euo pipefail
cd "$(dirname "$0")"
python3 -IB pool_check.py
