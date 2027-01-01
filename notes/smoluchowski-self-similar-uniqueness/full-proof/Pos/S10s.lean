import Pos.Defs
/-! S10: the signed requirements at one point (PAPER.md 6308-6339). -/
open MeasureTheory Real Set
namespace Smol1
noncomputable section

/-- the two signed requirements at one point, for controls `h, v` and the extra square `th` -/
def s10_sign (a b q P u w h v : ℝ) (th : Prop) [Decidable th] : Prop :=
  let A := (1 - a ^ 2) * q / Real.Gamma (2 - a)
  let B := (1 - b ^ 2) * P / Real.Gamma (2 - b)
  let k := u - w
  let E := (2 - h) * A + 2 * B - v
  let D := 1 - q * Kj a (k + v) - P * Kj b (v - (a - b))
  0 < D ∧ h ^ 2 * A ^ 2 / D < 2 * ((a - b) * B + (h - 1) * k * A + v * (A + B) - v ^ 2 / 2)
    + (if th then E ^ 2 - (E - 2 * (a - b) * B) ^ 2 / (1 - a + (1 - u) + v) else 0)

end
end Smol1
