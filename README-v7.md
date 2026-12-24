# The Continuous Circle Identity — v7 adversarial verification

Ali Reza Motavalli, 21 December 2026.

The v6 source-only project was unpacked and its SHA256 manifest checked.
A fresh `lake update` failed because DNS resolution of github.com was
unavailable. A clean Lake build using pinned local dependency checkouts
and dependency caches (not cached project modules) then succeeded with
3356 jobs. The v7 supplemental checks built successfully with 3362 jobs.
The included manifest locks every dependency. Original v6 proof files
are unmodified; AdversarialChecks.lean adds direct results, including
unrestricted energy, actual pairwise W2, ordinary EGF harmonic evaluation,
and entire differentiability under a first moment.

## Reproduction

With Lean/Elan installed, from Lean/:

    lake update
    lake exe cache get
    lake build
    lake env lean CheckAll.lean
    lake env lean AllDeclarationsAudit.lean

The latter audit checks every imported project constant, not a selected
list. The recorded audit found 1209 constants, 1079 theorem constants and
130 definition constants; the transitive axiom union is propext, Quot.sound,
Classical.choice. No project axiom or sorryAx. Linter warnings are retained.
See Adversarial-Audit.md, OBLIGATIONS.md, and Verification/ for details.

The revised manuscript acknowledges exact previously published risk and
distributional formulas, and makes no verified historical-priority claim.
See Prior-Art.md for the detailed mathematical equivalences and search
limitations.
