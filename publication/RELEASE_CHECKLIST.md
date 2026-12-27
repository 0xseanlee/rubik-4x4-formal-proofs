# Release checklist

Nothing has been published. Every step below is for Chi-Hsuan Lee (also known as 0xseanlee),
in this order.

## 1. Review and approve

- [ ] Read `PhysicalCube/Statement.lean` and `paper/paper.pdf`.
- [ ] Confirm that `AI_DISCLOSURE.md` and the paper's acknowledgements describe your role and
      that of each AI system truthfully.
- [ ] Approve the licences in `LICENSING.md` (Apache-2.0 for code, CC BY 4.0 for the paper and
      documentation).
- [x] https://github.com/jamf999/rubik-4x4-gods-number-lower-bounds was examined at commit `b585593`.
      It states an SSQTM bound (38, computed, not proved in Lean), so the paper, `README.md`,
      `CITATION.cff`, `zenodo-metadata.json` and `PRIORITY_EVIDENCE.md` now cite it precisely.
- [ ] Check that the wording about Stanwood's work and his acknowledgment is fair and does not
      overstate what it shows (paper, section "Scope and related work"; `PRIORITY_EVIDENCE.md`).
- [ ] If you release after 25 December 2026, change `date-released` in `CITATION.cff`, then run
      `publication/make_sums.sh`.

## 2. Put it on `main` (one of the two)

**A. Merge.** Merge the release pull request with **Create a merge commit**. Squashing may add an
AI co-author trailer. The history of pull request #1 is kept, and GitHub will show #1 as merged.

**B. Submit under your own name.** With `owner.patch` and `COMMIT_MESSAGE.txt` as supplied:

```sh
git clone https://github.com/0xseanlee/rubik-4x4-formal-proofs && cd rubik-4x4-formal-proofs
git switch -c owner/v1.0.0 origin/main
git apply --index --whitespace=nowarn /path/to/owner.patch
sha256sum --quiet -c SHA256SUMS
git commit -F /path/to/COMMIT_MESSAGE.txt      # your own git name and email
git push -u origin owner/v1.0.0                # then open a pull request and merge it
```

Then close the earlier pull requests with a link to yours. Do not delete their branches.

- [ ] Continuous integration passes on `main`.

## 3. Zenodo (reserve the DOI first)

- [ ] zenodo.org, **New upload**. Choose "Get a DOI now" to reserve a DOI. The DOI
      `10.5281/zenodo.25519972` in the earlier preprint belongs to that work; do not reuse it.
- [ ] Optional, to print the DOI in the release: add it to `paper/paper.tex`, `CITATION.cff`
      (`doi:`) and `README.md`, rebuild the PDF, run `publication/make_sums.sh`, commit and merge.
- [ ] On an up-to-date `main`: `publication/make_bundle.sh HEAD`. Upload the files in `dist/`.
- [ ] Fill the form from `publication/zenodo-metadata.json`. Licence: CC BY 4.0, and add
      Apache-2.0 for the code. Save as draft.

## 4. Publish (cannot be undone on Zenodo)

- [ ] On that same `main`, create the GitHub release as a draft, with the files from `dist/`:

```sh
gh release create v1.0.0 --draft --target "$(git rev-parse HEAD)" \
  --title "v1.0.0: G_SSQTM(4×4×4) ≥ 38" \
  --notes-file publication/RELEASE_NOTES_v1.0.0.md dist/*
```

      Or in the browser: **Releases**, **Draft a new release**, tag `v1.0.0`, target `main`,
      paste the notes, attach the files, **Save draft**.
- [ ] Check the draft, then **Publish release**.
- [ ] Zenodo: **Publish**.
- [ ] Add the DOI to `README.md`, `CITATION.cff` and `SPEEDSOLVING_POST.md`, then post.

Do not also switch on Zenodo's GitHub integration for this release; it would create a second record.

## Not part of this release

SSTM ≥ 33, BTM ≥ 30, OBTM ≥ 36, BTM ≥ 31 and all upper bounds.
