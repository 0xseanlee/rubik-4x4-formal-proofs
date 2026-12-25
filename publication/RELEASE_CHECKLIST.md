# Release checklist

Nothing below has been published. Steps marked **owner** need Chi-Hsuan Lee (also known as
0xseanlee).

## Ready

- [x] Lean sources, byte-identical to the archive received, with hashes
- [x] Clean offline build, axiom audit, other proof checkers ([report](../verification/REPORT.md))
- [x] Review of the cube model and an independent statement of the theorem
- [x] Continuous integration (`.github/workflows/lean.yml`)
- [x] Paper, LaTeX and PDF, English
- [x] `CITATION.cff`, `AI_DISCLOSURE.md`, `SHA256SUMS`
- [x] Zenodo metadata and bundle script, no DOI
- [x] Dated evidence and announcement draft

## Before the release

- [ ] **owner** Read `PhysicalCube/Statement.lean` and the paper. Confirm that the description of
      your role and of each AI system in `AI_DISCLOSURE.md` and in the acknowledgements is true.
- [x] Stanwood's repository (https://github.com/jamf999/rubik-4x4-gods-number-lower-bounds, commit
      `b585593`) examined; cited in the paper, `README.md`, `CITATION.cff` and
      `PRIORITY_EVIDENCE.md`, with exact quotations.
- [ ] **owner** Check that the wording about Stanwood's work and his acknowledgment is fair and does
      not overstate what it shows.
- [x] Licences chosen by the owner on 25 December 2026: Apache-2.0 for source code, CC BY 4.0 for the
      paper and documentation. `LICENSE`, `LICENSE-CC-BY-4.0`, `NOTICE`, the table in `README.md`,
      `license:` in `CITATION.cff` and `license` in `zenodo-metadata.json` added. No third-party code
      is included.
- [ ] **owner** Confirm the file-to-licence table in `README.md`.
- [ ] **owner** Apply the patch under your own name (the chosen method), keeping pull request #1 and
      its history as they are.
- [ ] Check that continuous integration passes on `main`.

## Release

- [ ] Set the version to 1.0.0 and add `date-released` in `CITATION.cff`; remove "release
      candidate" from the paper's date line, rebuild the PDF, and regenerate `SHA256SUMS` with
      `publication/make_sums.sh`.
- [ ] **owner** Create a draft on Zenodo and reserve a DOI there. Only then add the DOI to the paper,
      `CITATION.cff` and `README.md`. The DOI `10.5281/zenodo.25519972` printed in the earlier
      preprint belongs to that work and must not be reused here. Whether that record was ever
      published was not checked.
- [ ] Tag `v1.0.0` and run `publication/make_bundle.sh v1.0.0`. Upload the bundle and the paper.
- [ ] **owner** Publish the record. This cannot be undone.
- [ ] **owner** Add the DOI to `SPEEDSOLVING_POST.md` and post it.

## Not part of this release

SSTM ≥ 33, BTM ≥ 30, OBTM ≥ 36, BTM ≥ 31 and all upper bounds.
