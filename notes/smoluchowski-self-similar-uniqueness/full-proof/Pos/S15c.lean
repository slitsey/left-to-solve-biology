import Pos.Defs

namespace Smol1
open Real

/-- the return inequality (RETURN-SQUARE, second-moment form with `h = θ = 1`) at one point, shift `v` -/
def s15_R (n b P q u w v : ℝ) : Prop :=
  let A := (1 - (1 - n) ^ 2) * q / Gamma (2 - (1 - n))
  let B := (1 - b ^ 2) * P / Gamma (2 - b)
  let D := 1 - q * Kj (1 - n) (u - w + v) - P * Kj b (v - (1 - n - b))
  0 < D ∧ 0 < n + (1 - u) + v ∧
    A ^ 2 / D < 2 * (1 - n - b) * B + (A + 2 * B) ^ 2 - 2 * v * B
      - (A + 2 * (1 - (1 - n - b)) * B - v) ^ 2 / (n + (1 - u) + v)

/-- the shift after contact (FINAL-JOIN and the table of FOUR-RISE) -/
noncomputable def s15_v (n P q : ℝ) : ℝ :=
  let A := (1 - (1 - n) ^ 2) * q / Gamma (2 - (1 - n))
  if 0.15 ≤ P ∧ P ≤ 0.34 ∧ 0.37 ≤ q then -0.12
  else if 0.602 < P then A
  else if 0.72 * n ≤ P then (if q ≤ 0.30 then A else 0)
  else if q ≤ 0.28 then A
  else if q ≤ 0.32 then 0.65 * A
  else if q ≤ 0.37 then 0.55 * A
  else 0

end Smol1
