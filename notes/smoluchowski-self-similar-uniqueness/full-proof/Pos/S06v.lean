import Pos.S06a
/-! S06, part v: the cost `D_b` and the height function of FALL §2. -/
open Real
namespace Smol1
noncomputable section
def s06_D (b : ℝ) : ℝ := 0.31464 + (1 + 0.70 * b) * (0.614 - 2.20 * b - 0.30) + 0.425 * b
def s06_V (n q : ℝ) : ℝ :=
  0.357 * (0.06 / n) ^ 3 * exp ((log (0.982 / (1.045 - max q 0.063)) - 0.6371) / n) * min 1 (0.37 / q)
end
end Smol1
