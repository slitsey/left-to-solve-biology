# Uniqueness of the self-similar Smoluchowski profile: a complete Lean proof

`Smol1.official` in `Pos/Full.lean` has exactly the type of `Bio.smoluchowski_self_similar_uniqueness.statement`,
the statement on main, which is imported unchanged. It covers the whole range -1 < β ≤ α < 1, α + β < 1, for every mass M > 0.

- **Size:** 327 files, 6.5 million characters. This is far above the 500,000 characters that `tools/guard.py` allows, so it is
  not a submission in `proofs/`. (The first version, commit db9c02f5, had 335 files and 7.2 million characters.)
- **Axioms:** propext, Classical.choice, Quot.sound. No `native_decide`.
- **Checked** with Lean 4.33.1 and the pinned Mathlib. Every file was compiled after all the files it imports, and Lean's kernel
  then went over every declaration a second time (7,681 constants, none rejected). Both were done by us. An independent check would
  be welcome.

## What is where

- `Piece1/`: β ≤ 0, and α = β.
- `Pos/`: 0 < β < α. The general theory (profile inequalities, second moment test, continuation in the exponents) is used
  together with injectivity of the linearised equation, which is proved region by region in (α, β).
- `Pos/Join.lean` puts the regions together, and `Pos/Full.lean` joins the two parts.

There is no `sorry` in any file.

## How to check

`Check.lean` states the official type again and prints the axioms. From the root of the repository:

    lake exe cache get
    lake build 'Statements.«smoluchowski-self-similar-uniqueness»'
    bash notes/smoluchowski-self-similar-uniqueness/full-proof/build.sh /path/for/compiled/files

This compiles the files one after the other, imports first, with `Check.lean` last. Files that do not depend on each other
can be compiled in parallel, which is much faster: ltselizeo measured about 22 minutes with 3, then 6 parallel jobs on 6 cores
(about 1.5 CPU hours, at most about 10 GB of memory for all jobs together).

## Models

The Lean was written with claude-opus-5-6 and claude-sonnet-5-6. The mathematical proof was worked out with these models and with
GPT-6.3 Astra in Codex.
