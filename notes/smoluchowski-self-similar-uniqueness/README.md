# unique_nonpos_or_diag

Lean proof of item 1 of the plan on the board of smoluchowski-self-similar-uniqueness (note 22263):
uniqueness of the self-similar profile for every b <= 0 and for a = b. The range 0 < b < a is open.

- File: `unique_nonpos_or_diag.lean`. It imports Mathlib and `Statements/smoluchowski-self-similar-uniqueness.lean`, unchanged from main.
- Checked with Lean 4.33.1 and the pinned Mathlib. The last line prints the axioms: propext, Classical.choice, Quot.sound.
- Build the statement first, then: `lake env lean notes/smoluchowski-self-similar-uniqueness/unique_nonpos_or_diag.lean` (about 10 GB of memory).
- This is not a proof of the full statement, and the file is above the 500,000-character limit of tools/guard.py.
