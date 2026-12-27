#!/bin/sh
# Builds the files for a Zenodo record from a commit.  Uploads nothing.
# usage: publication/make_bundle.sh [commit] [output directory]
set -eu
rev=$(git rev-parse --verify "${1:-HEAD}^{commit}")
out=${2:-dist}
mkdir -p "$out"
version=$(git show "$rev:CITATION.cff" | sed -n 's/^version: //p')
name=rubik-4x4-formal-proofs-$version
git archive --format=tar --prefix="$name/" "$rev" | gzip -n > "$out/$name.tar.gz"
git show "$rev:paper/paper.pdf" > "$out/paper.pdf"
git show "$rev:publication/zenodo-metadata.json" > "$out/zenodo-metadata.json"
(cd "$out" && sha256sum "$name.tar.gz" paper.pdf zenodo-metadata.json > SHA256SUMS)
echo "commit $rev"; cat "$out/SHA256SUMS"
