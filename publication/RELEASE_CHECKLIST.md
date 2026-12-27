# Release checklist, version 1.0.1

Version 1.0.0 was released on 25 December 2026
([GitHub](https://github.com/0xseanlee/rubik-4x4-formal-proofs/releases/tag/v1.0.0),
[Zenodo](https://doi.org/10.5281/zenodo.25620544)). Its tag and files stay as they are.
Version 1.0.1 corrects the account of related work. The steps are for Chi-Hsuan Lee (also known as
0xseanlee).

- [ ] Check that the wording about Stanwood's work is accurate and fair: the paper, section "Scope and
      related work", and `PRIORITY_EVIDENCE.md`, against `main.tex` at commit `b585593` of
      https://github.com/jamf999/rubik-4x4-gods-number-lower-bounds .
- [ ] Put this version on `main`, with the owner patch or by a merge commit. Do not squash; that may
      add an AI co-author trailer.
- [ ] Continuous integration passes on `main`.
- [ ] `publication/make_bundle.sh HEAD dist`, then a GitHub release `v1.0.1` with the files in `dist/`
      and the text of `RELEASE_NOTES_v1.0.1.md`.
- [ ] Zenodo: open the record of version 1.0.0, choose **New version**, replace the files with those in
      `dist/`, and update the fields from `zenodo-metadata.json`. Do not create a separate record.
      Publishing cannot be undone.
- [ ] Post `SPEEDSOLVING_POST.md`, with the DOI added.

Not part of this release: SSTM ≥ 33, BTM ≥ 30, OBTM ≥ 36, BTM ≥ 31 and all upper bounds.
