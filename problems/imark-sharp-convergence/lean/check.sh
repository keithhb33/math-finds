#!/bin/sh
# Compile the finite certificates in order to bound peak memory on a laptop.
set -eu
cd "$(dirname "$0")"
export LEAN_NUM_THREADS=1
for module in SmallData SmallBlock0 SmallBlock1 SmallBlock2 SmallBlock3 SmallBlock4 \
    SmallBlock5 SmallBlock6 SmallBlock7 SmallBlock8 Small Affine SharpCases1 \
    SharpCases2 SharpCases3 SharpCases4 SharpLarge Anchor Witness Optimal
do
    lake build "+$module:olean"
done
lake env lean Audit.lean
