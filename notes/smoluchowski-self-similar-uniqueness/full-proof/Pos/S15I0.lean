import Pos.Pass
/-! S15 profile estimates: the price functions of NEXT-PRICE and LOWER-PRICE. -/
open MeasureTheory Set Filter Topology Real Bio.smoluchowski_self_similar_uniqueness
namespace Smol1
noncomputable section

/-- `U` of NEXT-PRICE with the data `S, n₀, H` -/
def si_U (n S n0 H q : ℝ) : ℝ :=
  S * exp (ps_G (max 0.18 q) - (H + n0 * log (max 0.25 q / 0.40) + log (1 - q / (2.2:ℝ) ^ n)) / n)
def si_HA (n : ℝ) : ℝ := 0.5513 + n * log (0.664 / n) + 1.069 * n
def si_HB (n : ℝ) : ℝ := 0.589 + 0.13 * log (1.78 * 1.005 * 0.40 / 0.13) + 0.1392 - 0.77 * (0.15 - n)
def si_UA (n q : ℝ) : ℝ := si_U n 0.447 n (si_HA n) q
def si_UB (n q : ℝ) : ℝ := si_U n 0.463 0.13 (si_HB n) q
/-- `L` of LOWER-PRICE -/
def si_LA (n q : ℝ) : ℝ := 1.038 * 1.063 * si_UA n q * exp (0.045 + 0.0034 / n)
def si_LB (n q : ℝ) : ℝ := 1.038 * 1.063 * si_UB n q * exp ((0.00754 + 0.0055 + 0.04 * (n - 0.125)) / n)

lemma si_LA_pos (n q : ℝ) : 0 < si_LA n q := by unfold si_LA si_UA si_U; positivity
lemma si_LB_pos (n q : ℝ) : 0 < si_LB n q := by unfold si_LB si_UB si_U; positivity

end
end Smol1
