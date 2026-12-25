# Reproducing the verification

Needs Linux, about 9 GB of free memory, Python 3 with numpy, and
[elan](https://github.com/leanprover/elan) or the pinned toolchain.

```sh
git clone https://github.com/0xseanlee/rubik-4x4-formal-proofs
cd rubik-4x4-formal-proofs
git checkout v1.0.0                 # once released

sha256sum -c SHA256SUMS                                  # every file
sha256sum -c verification/original-sources.sha256        # library = archive received

lake build                                               # proof and axiom audit (39 jobs)
python3 -I verification/scan_sources.py Rubik4x4 PhysicalCube
verification/test_audit.sh                               # four planted faults are rejected
lake exe model_tests                                     # small-depth counts
python3 -I verification/independent_count.py             # both integers, without Lean
python3 -I verification/independent_bfs.py
verification/recheck_kernels.sh                          # leanchecker, nanoda, con-leche
```

The toolchain is Lean 4.37.1. The Linux archive used was `lean-4.37.1-linux.tar.zst`, SHA-256
`dd354d8f12414de3ca9c53290c70c38f4272bd6d6c9b659da24fd3438873bea1`.
[.github/workflows/lean.yml](.github/workflows/lean.yml) runs all of the above from a fresh
machine. On four cores the build took about three minutes and 7 GB, and the other checkers
about six minutes and 8 GB.

## Paper

```sh
cd paper && pdflatex paper.tex && pdflatex paper.tex
```

The PDF's metadata records the build time, so a rebuilt file has a different hash.

## Release archive

```sh
publication/make_bundle.sh v1.0.0      # writes dist/
```
