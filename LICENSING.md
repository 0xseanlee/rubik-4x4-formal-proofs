# Licensing

Copyright 2026 Chi-Hsuan Lee (also known as 0xseanlee), to the extent that copyright
subsists. Much of this material was produced with AI systems (see
[AI_DISCLOSURE.md](AI_DISCLOSURE.md)); the licences below cover whatever rights the author
holds in it.

| Files | Licence |
|---|---|
| `*.lean`, `lakefile.toml`, `lean-toolchain`, `lake-manifest.json`, `.github/`, `.gitignore`, `verification/*.py`, `verification/*.sh`, `verification/*.sha256`, `publication/*.sh` | Apache License 2.0 ([LICENSE](LICENSE)) |
| `paper/`, all `*.md` files, `CITATION.cff`, `publication/zenodo-metadata.json` | Creative Commons Attribution 4.0 International ([LICENSE-CC-BY-4.0](LICENSE-CC-BY-4.0)) |

`SHA256SUMS`, `verification/logs/` and the licence texts are records and legal texts, for
which no rights are claimed here.

## Third-party material

* No third-party source code is included. The Lean sources import only Lean's core library,
  which is Apache-2.0 and is downloaded with the toolchain, not redistributed here.
* The proof checkers and Python packages used for verification are not redistributed.
* `paper/paper.pdf` embeds fonts from the TeX distribution. They remain under their own
  licences, which permit embedding.
* Cited works remain under their authors' terms.
