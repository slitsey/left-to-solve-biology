import Pos.R6b
import Pos.R9b
import Pos.R9c

/-! The two short-fraction bounds of `R6` in the form used by `inj9`, and the `w P` step. -/

open Real MeasureTheory

namespace Smol1

/-- short bound for the first system -/
theorem r6_SLa {a d : ℝ} {h : ℝ → ℝ} (ha : 0.6 ≤ a) (ha' : a ≤ 2 / 3) (d0 : 0.2 ≤ d) (d1 : d ≤ 0.4)
    (ch : Continuous h) (g0 : ∀ t, -0.25 ≤ d + h t / 2) (g1 : ∀ t, d + h t / 2 ≤ 0.255 + d / 2) :
    SL9 a d h (fun t => (1 - a ^ 2) - a * r6LA d (h t)) := by
  intro M Y Y' M0 dM dY i1 i2
  have a0 : (0:ℝ) < a := by linarith
  have mK : Continuous fun t => (1 - a ^ 2) - a * r6LA d (h t) := by unfold r6LA; fun_prop
  have bK : ∀ t, |(1 - a ^ 2) - a * r6LA d (h t)| ≤ 4 := by
    intro t
    have l := g0 t
    have u := g1 t
    have m0 : 0 ≤ max 0 (d - 1 / 3) := le_max_left _ _
    have m1 : max 0 (d - 1 / 3) ≤ 0.1 := max_le (by norm_num) (by linarith)
    have n1 : max (-(0.2 * h t)) (-(0.97 * h t)) ≤ 1.5 := max_le (by linarith) (by linarith)
    have n0 : -0.2 ≤ max (-(0.2 * h t)) (-(0.97 * h t)) := le_trans (by linarith) (le_max_left _ _)
    have L0 : 0 ≤ r6LA d (h t) := by unfold r6LA; linarith
    have L1 : r6LA d (h t) ≤ 3 := by unfold r6LA; linarith
    have p0 := mul_nonneg a0.le L0
    have p1 : a * r6LA d (h t) ≤ 1 * 3 := mul_le_mul (by linarith) L1 L0 zero_le_one
    have s0 : a ^ 2 ≤ 1 := pow_le_one₀ a0.le (by linarith)
    have s1 := sq_nonneg a
    rw [abs_le]
    constructor <;> linarith
  refine r9_short (δ := 0.5) (CK := 4) a0 (by linarith) (by linarith) (by linarith) (by norm_num) M0 dM dY
    (fun t => by have := g1 t; linarith) (fun t => by have := g0 t; linarith) i1 i2 mK.measurable bK
    5 r6fa (fun i => r6fa i * (i + 1 + d) - r6ta i) r6ta 0.38 (r6_ca ha ha') (fun t => ?_)
  have e : (1 - a ^ 2 - ((1 - a ^ 2) - a * r6LA d (h t))) / a = r6LA d (h t) := by
    rw [div_eq_iff a0.ne']; ring
  have Q := r6_La (a := a) (t := d) (γ := d + h t / 2) ha ha' d0 d1 (g0 t) (g1 t)
  rw [show 2 * (d + h t / 2 - d) = h t by ring, show d + h t / 2 - d = h t / 2 by ring] at Q
  unfold r6T r6H at Q
  rw [e]
  intro x y z
  have Q' := Q x y z
  simp only [zero_mul, sub_zero, Finset.sum_range_succ, Finset.sum_range_zero] at Q' ⊢
  refine Q'.trans (le_of_eq ?_)
  ring

/-- short bound for the second system -/
theorem r6_SLb {b : ℝ} {h : ℝ → ℝ} (hb : 0.2 ≤ b) (hb' : b ≤ 0.4)
    (ch : Continuous h) (g0 : ∀ t, -0.4 ≤ h t / 2) (g1 : ∀ t, h t / 2 ≤ 0.255) :
    SL9 b 0 h (fun t => (1 - b ^ 2) - b * r6LB (h t)) := by
  intro M Y Y' M0 dM dY i1 i2
  have b0 : (0:ℝ) < b := by linarith
  have mK : Continuous fun t => (1 - b ^ 2) - b * r6LB (h t) := by unfold r6LB; fun_prop
  have bK : ∀ t, |(1 - b ^ 2) - b * r6LB (h t)| ≤ 4 := by
    intro t
    have l := g0 t
    have u := g1 t
    have L0 : 0 ≤ r6LB (h t) := le_trans (by norm_num) (le_max_left _ _)
    have L1 : r6LB (h t) ≤ 3 := max_le (by norm_num) (max_le (by linarith) (by linarith))
    have p0 := mul_nonneg b0.le L0
    have p1 : b * r6LB (h t) ≤ 1 * 3 := mul_le_mul (by linarith) L1 L0 zero_le_one
    have s0 : b ^ 2 ≤ 1 := pow_le_one₀ b0.le (by linarith)
    have s1 := sq_nonneg b
    rw [abs_le]
    constructor <;> linarith
  refine r9_short (δ := 0.5) (CK := 4) b0 (by linarith) le_rfl zero_lt_one (by norm_num) M0 dM dY
    (fun t => by have := g1 t; linarith) (fun t => by have := g0 t; linarith) i1 i2 mK.measurable bK
    3 r6fb (fun i => r6fb i * (i + 1 + 0) - r6tb i) r6tb 0.36 (r6_cb hb hb') (fun t => ?_)
  have e : (1 - b ^ 2 - ((1 - b ^ 2) - b * r6LB (h t))) / b = r6LB (h t) := by
    rw [div_eq_iff b0.ne']; ring
  have Q := r6_Lb (b := b) (γ := h t / 2) hb hb' (g0 t) (g1 t)
  rw [show 2 * (h t / 2) = h t by ring] at Q
  unfold r6T r6H at Q
  rw [e, zero_add]
  intro x y z
  have Q' := Q x y z
  simp only [zero_mul, sub_zero, Finset.sum_range_succ, Finset.sum_range_zero] at Q' ⊢
  refine Q'.trans (le_of_eq ?_)
  ring

/-- `w ≤ P (u/q)^{1-z}` gives `q^{-z} w + (1-z)(1-u) P/q ≤ P/q` -/
lemma r6_wP {q P u w z : ℝ} (q0 : 0 < q) (P0 : 0 ≤ P) (u0 : 0 ≤ u) (u1 : u ≤ 1) (z0 : 0 ≤ z) (z1 : z ≤ 1)
    (h : w ≤ P * (u / q) ^ (1 - z)) : q ^ (-z) * w + (1 - z) * (1 - u) * (P / q) ≤ P / q := by
  have B := rpow_one_add_le_one_add_mul_self (s := u - 1) (p := 1 - z) (by linarith) (by linarith) (by linarith)
  rw [show 1 + (u - 1) = u by ring] at B
  have e : q ^ (-z) * (P * (u / q) ^ (1 - z)) = (P / q) * u ^ (1 - z) := by
    rw [div_rpow u0 q0.le]
    have : q ^ (-z) / q ^ (1 - z) = q⁻¹ := by
      rw [← rpow_sub q0, show -z - (1 - z) = -1 by ring, rpow_neg_one]
    rw [div_eq_mul_inv P q, ← this]
    ring
  have h1 := mul_le_mul_of_nonneg_left h (rpow_nonneg q0.le (-z))
  rw [e] at h1
  have h2 := mul_le_mul_of_nonneg_left B (div_nonneg P0 q0.le)
  nlinarith only [h1, h2]

end Smol1
