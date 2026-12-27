#!/bin/sh
# SPDX-License-Identifier: Apache-2.0
# builds slater2, slater2-check (the same with overflow and debug checks) and control
set -e
cd "$(dirname "$0")"
F="--edition 2021 -C opt-level=3 -C target-cpu=native"
rustc $F -o slater2 src/main.rs
rustc $F -C debug-assertions=on -C overflow-checks=on -o slater2-check src/main.rs
rustc $F -o control src/control.rs
