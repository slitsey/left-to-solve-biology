import Pos.S15I0
import Pos.S15Ib
import Pos.S15Id
import Pos.S15Ir
import Pos.S15Is
import Pos.S15It
/-! Interface of the profile estimates on `.85 ≤ a ≤ .90` (PAPER.md Part VI without the signs), writer pos-s15a.
Proofs are in S15Ia-S15It. Band A is `.10 ≤ n ≤ .125`, band B is `.125 ≤ n ≤ .15`, `n = 1 - a`. -/
open MeasureTheory Set Filter Topology Real Bio.smoluchowski_self_similar_uniqueness
namespace Smol1
noncomputable section

/-! ### ASCENT-LOWER: both passages and the peak -/

/-- `q ≤ Q` above `.40`, band A -/
theorem si_qA {a b : ℝ} {φ : ℝ → ℝ} (hb : 0 < b) (hab : b < a) (hs : a + b < 1) (p : Pr a b φ)
    (n0 : 0.10 ≤ 1 - a) (n1 : 1 - a ≤ 0.125) (bn : b < 1 - a) (t : ℝ) (hP : 0.40 ≤ Pp a b (dens φ) t) :
    Qp a b (dens φ) t ≤ 0.333 + 0.18 * (0.125 - b) - 0.58 * (0.125 - (1 - a)) := si_qA_pf hb hab hs p n0 n1 bn t hP
/-- `q ≤ Q` above `.40`, band B -/
theorem si_qB {a b : ℝ} {φ : ℝ → ℝ} (hb : 0 < b) (hab : b < a) (hs : a + b < 1) (p : Pr a b φ)
    (n0 : 0.125 ≤ 1 - a) (n1 : 1 - a ≤ 0.15) (bn : b < 1 - a) (b13 : b ≤ 0.13) (t : ℝ)
    (hP : 0.40 ≤ Pp a b (dens φ) t) :
    Qp a b (dens φ) t ≤ 0.354 + 0.17 * (0.13 - b) - 0.53 * (0.15 - (1 - a)) := si_qB_pf hb hab hs p n0 n1 bn b13 t hP
/-- the peak, band A -/
theorem si_peakA {a b : ℝ} {φ : ℝ → ℝ} (hb : 0 < b) (hab : b < a) (hs : a + b < 1) (p : Pr a b φ)
    (n0 : 0.10 ≤ 1 - a) (n1 : 1 - a ≤ 0.125) (bn : b < 1 - a) (t : ℝ) :
    Pp a b (dens φ) t < 0.490 + 1.73 * (0.125 - b) - 1.27 * (0.125 - (1 - a)) := si_peakA_pf hb hab hs p n0 n1 bn t
/-- the peak, band B -/
theorem si_peakB {a b : ℝ} {φ : ℝ → ℝ} (hb : 0 < b) (hab : b < a) (hs : a + b < 1) (p : Pr a b φ)
    (n0 : 0.125 ≤ 1 - a) (n1 : 1 - a ≤ 0.15) (bn : b < 1 - a) (b13 : b ≤ 0.13) (t : ℝ) :
    Pp a b (dens φ) t < 0.516 + 1.60 * (0.13 - b) - 0.65 * (0.15 - (1 - a)) := si_peakB_pf hb hab hs p n0 n1 bn b13 t
/-- `P ≤ .727` on the whole range (ONE-SWITCH, the extra part of the turn) -/
theorem si_peak727 {a b : ℝ} {φ : ℝ → ℝ} (hb : 0 < b) (hab : b < a) (hs : a + b < 1) (p : Pr a b φ)
    (n0 : 0.10 ≤ 1 - a) (n1 : 1 - a ≤ 0.15) (bn : b < 1 - a) (b13 : b ≤ 0.13) (t : ℝ) :
    Pp a b (dens φ) t ≤ 0.727 := by
  rcases le_total (1 - a) 0.125 with h | h
  · have := si_peakA hb hab hs p n0 h bn t
    linarith
  · have := si_peakB hb hab hs p h n1 bn b13 t
    linarith

/-! ### LOWER-PRICE on a visit below `p = .72 n` (ASCENT-LOWER-FALL, transfer, prices) -/

theorem si_priceA {a b t₁ t : ℝ} {φ : ℝ → ℝ} (hb : 0 < b) (hab : b < a) (hs : a + b < 1) (p : Pr a b φ)
    (n0 : 0.10 ≤ 1 - a) (n1 : 1 - a ≤ 0.125) (bn : b < 1 - a)
    (v : Visit a b φ (0.72 * (1 - a)) t₁ t) :
    si_LA (1 - a) (Qp a b (dens φ) t) ≤ ps_Z a b (dens φ) t := si_priceA_pf hb hab hs p n0 n1 bn v
theorem si_priceB {a b t₁ t : ℝ} {φ : ℝ → ℝ} (hb : 0 < b) (hab : b < a) (hs : a + b < 1) (p : Pr a b φ)
    (n0 : 0.125 ≤ 1 - a) (n1 : 1 - a ≤ 0.15) (bn : b < 1 - a) (b13 : b ≤ 0.13)
    (v : Visit a b φ (0.72 * (1 - a)) t₁ t) :
    si_LB (1 - a) (Qp a b (dens φ) t) ≤ ps_Z a b (dens φ) t := si_priceB_pf hb hab hs p n0 n1 bn b13 v

/-! ### NEXT-CEILING and LOWER-CEILING -/

/-- `q < .411` from the first contact on -/
theorem si_ceiling {a b t₁ t : ℝ} {φ : ℝ → ℝ} (hb : 0 < b) (hab : b < a) (hs : a + b < 1) (p : Pr a b φ)
    (n0 : 0.10 ≤ 1 - a) (n1 : 1 - a ≤ 0.15) (bn : b < 1 - a) (b13 : b ≤ 0.13)
    (hP : Pp a b (dens φ) t₁ = 0.72 * (1 - a)) (hq : Qp a b (dens φ) t₁ < 0.16) (h : t₁ ≤ t) :
    Qp a b (dens φ) t < 0.411 := si_ceiling_pf hb hab hs p n0 n1 bn b13 hP hq h

/-! ### The price as a function (LOWER-PRICE): shape and tables -/

/-- `n² / L` is log convex in `1/n`, band A -/
theorem si_convA {q : ℝ} (q0 : 0 ≤ q) (q1 : q ≤ 0.429) :
    ConvexOn ℝ (Icc (8:ℝ) 10) (fun y => log ((1 / y) ^ 2 / si_LA (1 / y) q)) := si_convA_pf q0 q1
theorem si_convB {q : ℝ} (q0 : 0 ≤ q) (q1 : q ≤ 0.429) :
    ConvexOn ℝ (Icc (20 / 3 : ℝ) 8) (fun y => log ((1 / y) ^ 2 / si_LB (1 / y) q)) := si_convB_pf q0 q1
/-- `L` increases with the height above `.28` -/
theorem si_monoA {n : ℝ} (n0 : 0.10 ≤ n) (n1 : n ≤ 0.125) : MonotoneOn (si_LA n) (Icc 0.28 0.429) := si_monoA_pf n0 n1
theorem si_monoB {n : ℝ} (n0 : 0.125 ≤ n) (n1 : n ≤ 0.15) : MonotoneOn (si_LB n) (Icc 0.28 0.429) := si_monoB_pf n0 n1

/-- `Y = e^{.013} n² q² / L`, band A -/
theorem si_tabYA {n : ℝ} (n0 : 0.10 ≤ n) (n1 : n ≤ 0.125) :
    exp 0.013 * n ^ 2 * 0.28 ^ 2 / si_LA n 0.28 ≤ 0.248 ∧ exp 0.013 * n ^ 2 * 0.30 ^ 2 / si_LA n 0.30 ≤ 0.236 ∧
    exp 0.013 * n ^ 2 * 0.32 ^ 2 / si_LA n 0.32 ≤ 0.221 ∧ exp 0.013 * n ^ 2 * 0.335 ^ 2 / si_LA n 0.335 ≤ 0.207 ∧
    exp 0.013 * n ^ 2 * 0.35 ^ 2 / si_LA n 0.35 ≤ 0.192 ∧ exp 0.013 * n ^ 2 * 0.36 ^ 2 / si_LA n 0.36 ≤ 0.181 ∧
    exp 0.013 * n ^ 2 * 0.37 ^ 2 / si_LA n 0.37 ≤ 0.176 := si_tabYA_pf n0 n1
/-- band B, with the sharper values at `.28, .32, .37` -/
theorem si_tabYB {n : ℝ} (n0 : 0.125 ≤ n) (n1 : n ≤ 0.15) :
    exp 0.013 * n ^ 2 * 0.28 ^ 2 / si_LB n 0.28 ≤ 0.245 ∧ exp 0.013 * n ^ 2 * 0.30 ^ 2 / si_LB n 0.30 ≤ 0.249 ∧
    exp 0.013 * n ^ 2 * 0.32 ^ 2 / si_LB n 0.32 ≤ 0.240 ∧ exp 0.013 * n ^ 2 * 0.335 ^ 2 / si_LB n 0.335 ≤ 0.238 ∧
    exp 0.013 * n ^ 2 * 0.35 ^ 2 / si_LB n 0.35 ≤ 0.231 ∧ exp 0.013 * n ^ 2 * 0.36 ^ 2 / si_LB n 0.36 ≤ 0.226 ∧
    exp 0.013 * n ^ 2 * 0.37 ^ 2 / si_LB n 0.37 ≤ 0.214 := si_tabYB_pf n0 n1
/-- lower bounds of `L/n²` from `.37`, band A (the row `A/.97`, and PAIR-HIGH at `.37, .395`) -/
theorem si_tabLA {n : ℝ} (n0 : 0.10 ≤ n) (n1 : n ≤ 0.125) :
    0.97 * 0.790 * n ^ 2 ≤ si_LA n 0.37 ∧ 0.97 * 0.864 * n ^ 2 ≤ si_LA n 0.38 ∧ 0.97 * 0.945 * n ^ 2 ≤ si_LA n 0.39 ∧
    0.97 * 1.047 * n ^ 2 ≤ si_LA n 0.40 ∧ 0.97 * 1.139 * n ^ 2 ≤ si_LA n 0.408 ∧ 0.97 * 1.208 * n ^ 2 ≤ si_LA n 0.414 ∧
    0.766 * n ^ 2 ≤ si_LA n 0.37 ∧ 0.950 * n ^ 2 ≤ si_LA n 0.395 := si_tabLA_pf n0 n1
theorem si_tabLB {n : ℝ} (n0 : 0.125 ≤ n) (n1 : n ≤ 0.15) :
    0.619 * n ^ 2 ≤ si_LB n 0.37 ∧ 0.677 * n ^ 2 ≤ si_LB n 0.38 ∧ 0.740 * n ^ 2 ≤ si_LB n 0.39 ∧
    0.820 * n ^ 2 ≤ si_LB n 0.40 ∧ 0.892 * n ^ 2 ≤ si_LB n 0.408 ∧ 0.937 * n ^ 2 ≤ si_LB n 0.413 ∧
    0.640 * n ^ 2 ≤ si_LB n 0.37 ∧ 0.795 * n ^ 2 ≤ si_LB n 0.395 := si_tabLB_pf n0 n1

end
end Smol1
