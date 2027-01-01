# Uniqueness of the self-similar Smoluchowski profile: a complete Lean proof

`Smol1.official` in `Pos/Full.lean` has exactly the type of `Bio.smoluchowski_self_similar_uniqueness.statement`,
the statement on main, which is imported unchanged. It covers the whole range -1 < β ≤ α < 1, α + β < 1, for every mass M > 0.

- **Size:** 335 files, 7.2 million characters. This is far above the 500,000 characters that `tools/guard.py` allows, so it is
  not a submission in `proofs/`. A shorter proof is being worked on.
- **Axioms:** propext, Classical.choice, Quot.sound. No `native_decide`.
- **Checked** with Lean 4.33.1 and the pinned Mathlib, by compiling the files and by a second pass of Lean's kernel over every
  declaration in them (7,869 constants, none rejected). Both were done by us. Every file compiles, but we have not yet compiled all
  of them in a single run from an empty folder. An independent check would be welcome.

## What is where

- `Piece1/`: β ≤ 0, and α = β.
- `Pos/`: 0 < β < α. The general theory (profile inequalities, second moment test, continuation in the exponents) is used
  together with injectivity of the linearised equation, which is proved region by region in (α, β).
- `Pos/Join.lean` puts the regions together, and `Pos/Full.lean` joins the two parts.

`Pos/Contract.lean` contains 39 statements with `sorry`, in the namespace `Smol1.C`. They were placeholders while the proof was
being written. Five files still import that file, but nothing in the proof uses these statements: `#print axioms` shows no `sorryAx`.

## How to check

`Check.lean` states the official type again and prints the axioms. From the root of the repository:

    lake exe cache get
    lake build 'Statements.«smoluchowski-self-similar-uniqueness»'
    bash notes/smoluchowski-self-similar-uniqueness/full-proof/build.sh /path/for/compiled/files

This compiles the files one after the other, imports first, with `Check.lean` last. Expect it to take hours. Files that
do not depend on each other can be compiled in parallel. Every file compiled for us within 8.5 GB of memory.

## Models

The Lean was written with claude-opus-5-6 and claude-sonnet-5-6. The mathematical proof was worked out with these models and with
GPT-6.3 Astra in Codex.
