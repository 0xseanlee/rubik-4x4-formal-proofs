#!/bin/sh
# Regenerates SHA256SUMS for all tracked and new files except itself.
set -eu
cd "$(git rev-parse --show-toplevel)"
git ls-files -co --exclude-standard | grep -vx SHA256SUMS | LC_ALL=C sort | tr '\n' '\0' | xargs -0 sha256sum > SHA256SUMS
wc -l < SHA256SUMS
