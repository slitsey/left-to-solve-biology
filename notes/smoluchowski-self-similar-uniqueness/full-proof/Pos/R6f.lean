import Pos.R6e
/-! R6 §8: the eighteen rows (generated). -/
open Real
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option linter.all false
namespace Smol1
noncomputable section

lemma r6_exp_up {x : ℝ} (x0 : 0 ≤ x) : exp (-x) ≤ 1 - x + x ^ 2 / 2 := by
  have h := sum_le_exp_of_nonneg x0 4
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial] at h
  norm_num at h
  have p : 0 < 1 - x + x ^ 2 / 2 := by nlinarith only [sq_nonneg (x - 1)]
  have m := mul_le_mul_of_nonneg_left h p.le
  have e : (1 - x + x ^ 2 / 2) * (1 + x + x ^ 2 / 2 + x ^ 3 / 6) = 1 + x ^ 3 / 6 + x ^ 4 / 12 + x ^ 5 / 12 := by ring
  have h1 : 1 ≤ (1 - x + x ^ 2 / 2) * exp x := by
    refine le_trans ?_ m
    rw [e]
    have := pow_nonneg x0 3
    have := pow_nonneg x0 4
    have := pow_nonneg x0 5
    linarith
  rw [exp_neg, inv_eq_one_div, div_le_iff₀ (exp_pos x)]
  exact h1
lemma r6_exp_lo {x : ℝ} (x0 : 0 ≤ x) (x1 : x ≤ 1) : 1 - x + x ^ 2 / 2 - x ^ 3 / 6 - x ^ 4 * (5 / 96) ≤ exp (-x) := by
  have h := Real.exp_bound (x := -x) (by rw [abs_neg, abs_of_nonneg x0]; exact x1) (n := 4) (by norm_num)
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial, abs_neg, abs_of_nonneg x0] at h
  norm_num at h
  have := (abs_le.1 h).1
  linear_combination this
lemma r6_A0 (θ s : ℝ) (t0 : 0 ≤ θ) (t1 : θ ≤ 1) (s0 : 0 ≤ s) (s1 : s ≤ 0.269) :
    (1 - θ) * 1.09 + θ * 1.03 * exp (-s) ≤ (1.11 - 0.06 * θ) * exp (-(θ * s)) := by
  have u0 : 0 ≤ θ * s := mul_nonneg t0 s0
  have u1 : θ * s ≤ 0.269 := (mul_le_mul t1 s1 s0 zero_le_one).trans (by norm_num)
  have hu := r6_exp_up s0
  have hl := r6_exp_lo u0 (u1.trans (by norm_num))
  have c0 : (0:ℝ) ≤ (1.11 - 0.06 * θ) := by linarith
  refine le_trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left hu (mul_nonneg t0 (by norm_num))))
    (le_trans ?_ (mul_le_mul_of_nonneg_left hl c0))
  rcases le_total θ (1 / 2) with hc | hc
  · obtain ⟨u, hu⟩ : ∃ u, u = 2 * θ := ⟨_, rfl⟩
    have u0 : 0 ≤ u := by rw [hu]; linarith
    have u1 : u ≤ 1 := by rw [hu]; linarith
    have eθ : θ = 0 + u / 2 := by rw [hu]; ring
    obtain ⟨v, hv⟩ : ∃ v, v = s / 0.269 := ⟨_, rfl⟩
    have v0 : 0 ≤ v := by rw [hv]; exact div_nonneg s0 (by norm_num)
    have v1 : 0 ≤ 1 - v := by rw [hv, sub_nonneg, div_le_one (by norm_num)]; exact s1
    have es : s = 0.269 * v := by rw [hv]; ring
    have t1' : 0 ≤ 1 - u := sub_nonneg.2 u1
    have p00 : 0 ≤ (1 / 50 : ℝ) * (u ^ 0 * (1 - u) ^ 5 * v ^ 0 * (1 - v) ^ 4) := mul_nonneg (by norm_num) (mul_nonneg (mul_nonneg (mul_nonneg (pow_nonneg u0 _) (pow_nonneg t1' _)) (pow_nonneg v0 _)) (pow_nonneg v1 _))
    have p01 : 0 ≤ (2 / 25 : ℝ) * (u ^ 0 * (1 - u) ^ 5 * v ^ 1 * (1 - v) ^ 3) := mul_nonneg (by norm_num) (mul_nonneg (mul_nonneg (mul_nonneg (pow_nonneg u0 _) (pow_nonneg t1' _)) (pow_nonneg v0 _)) (pow_nonneg v1 _))
    have p02 : 0 ≤ (3 / 25 : ℝ) * (u ^ 0 * (1 - u) ^ 5 * v ^ 2 * (1 - v) ^ 2) := mul_nonneg (by norm_num) (mul_nonneg (mul_nonneg (mul_nonneg (pow_nonneg u0 _) (pow_nonneg t1' _)) (pow_nonneg v0 _)) (pow_nonneg v1 _))
    have p03 : 0 ≤ (2 / 25 : ℝ) * (u ^ 0 * (1 - u) ^ 5 * v ^ 3 * (1 - v) ^ 1) := mul_nonneg (by norm_num) (mul_nonneg (mul_nonneg (mul_nonneg (pow_nonneg u0 _) (pow_nonneg t1' _)) (pow_nonneg v0 _)) (pow_nonneg v1 _))
    have p04 : 0 ≤ (1 / 50 : ℝ) * (u ^ 0 * (1 - u) ^ 5 * v ^ 4 * (1 - v) ^ 0) := mul_nonneg (by norm_num) (mul_nonneg (mul_nonneg (mul_nonneg (pow_nonneg u0 _) (pow_nonneg t1' _)) (pow_nonneg v0 _)) (pow_nonneg v1 _))
    have p10 : 0 ≤ (1 / 10 : ℝ) * (u ^ 1 * (1 - u) ^ 4 * v ^ 0 * (1 - v) ^ 4) := mul_nonneg (by norm_num) (mul_nonneg (mul_nonneg (mul_nonneg (pow_nonneg u0 _) (pow_nonneg t1' _)) (pow_nonneg v0 _)) (pow_nonneg v1 _))
    have p11 : 0 ≤ (9731 / 25000 : ℝ) * (u ^ 1 * (1 - u) ^ 4 * v ^ 1 * (1 - v) ^ 3) := mul_nonneg (by norm_num) (mul_nonneg (mul_nonneg (mul_nonneg (pow_nonneg u0 _) (pow_nonneg t1' _)) (pow_nonneg v0 _)) (pow_nonneg v1 _))
    have p12 : 0 ≤ (219634817 / 400000000 : ℝ) * (u ^ 1 * (1 - u) ^ 4 * v ^ 2 * (1 - v) ^ 2) := mul_nonneg (by norm_num) (mul_nonneg (mul_nonneg (mul_nonneg (pow_nonneg u0 _) (pow_nonneg t1' _)) (pow_nonneg v0 _)) (pow_nonneg v1 _))
    have p13 : 0 ≤ (66090817 / 200000000 : ℝ) * (u ^ 1 * (1 - u) ^ 4 * v ^ 3 * (1 - v) ^ 1) := mul_nonneg (by norm_num) (mul_nonneg (mul_nonneg (mul_nonneg (pow_nonneg u0 _) (pow_nonneg t1' _)) (pow_nonneg v0 _)) (pow_nonneg v1 _))
    have p14 : 0 ≤ (28242817 / 400000000 : ℝ) * (u ^ 1 * (1 - u) ^ 4 * v ^ 4 * (1 - v) ^ 0) := mul_nonneg (by norm_num) (mul_nonneg (mul_nonneg (mul_nonneg (pow_nonneg u0 _) (pow_nonneg t1' _)) (pow_nonneg v0 _)) (pow_nonneg v1 _))
    have p20 : 0 ≤ (1 / 5 : ℝ) * (u ^ 2 * (1 - u) ^ 3 * v ^ 0 * (1 - v) ^ 4) := mul_nonneg (by norm_num) (mul_nonneg (mul_nonneg (mul_nonneg (pow_nonneg u0 _) (pow_nonneg t1' _)) (pow_nonneg v0 _)) (pow_nonneg v1 _))
    have p21 : 0 ≤ (152199 / 200000 : ℝ) * (u ^ 2 * (1 - u) ^ 3 * v ^ 1 * (1 - v) ^ 3) := mul_nonneg (by norm_num) (mul_nonneg (mul_nonneg (mul_nonneg (pow_nonneg u0 _) (pow_nonneg t1' _)) (pow_nonneg v0 _)) (pow_nonneg v1 _))
    have p22 : 0 ≤ (814794607 / 800000000 : ℝ) * (u ^ 2 * (1 - u) ^ 3 * v ^ 2 * (1 - v) ^ 2) := mul_nonneg (by norm_num) (mul_nonneg (mul_nonneg (mul_nonneg (pow_nonneg u0 _) (pow_nonneg t1' _)) (pow_nonneg v0 _)) (pow_nonneg v1 _))
    have p23 : 0 ≤ (221600607 / 400000000 : ℝ) * (u ^ 2 * (1 - u) ^ 3 * v ^ 3 * (1 - v) ^ 1) := mul_nonneg (by norm_num) (mul_nonneg (mul_nonneg (mul_nonneg (pow_nonneg u0 _) (pow_nonneg t1' _)) (pow_nonneg v0 _)) (pow_nonneg v1 _))
    have p24 : 0 ≤ (77202607 / 800000000 : ℝ) * (u ^ 2 * (1 - u) ^ 3 * v ^ 4 * (1 - v) ^ 0) := mul_nonneg (by norm_num) (mul_nonneg (mul_nonneg (mul_nonneg (pow_nonneg u0 _) (pow_nonneg t1' _)) (pow_nonneg v0 _)) (pow_nonneg v1 _))
    have p30 : 0 ≤ (1 / 5 : ℝ) * (u ^ 3 * (1 - u) ^ 2 * v ^ 0 * (1 - v) ^ 4) := mul_nonneg (by norm_num) (mul_nonneg (mul_nonneg (mul_nonneg (pow_nonneg u0 _) (pow_nonneg t1' _)) (pow_nonneg v0 _)) (pow_nonneg v1 _))
    have p31 : 0 ≤ (149509 / 200000 : ℝ) * (u ^ 3 * (1 - u) ^ 2 * v ^ 1 * (1 - v) ^ 3) := mul_nonneg (by norm_num) (mul_nonneg (mul_nonneg (mul_nonneg (pow_nonneg u0 _) (pow_nonneg t1' _)) (pow_nonneg v0 _)) (pow_nonneg v1 _))
    have p32 : 0 ≤ (384274467 / 400000000 : ℝ) * (u ^ 3 * (1 - u) ^ 2 * v ^ 2 * (1 - v) ^ 2) := mul_nonneg (by norm_num) (mul_nonneg (mul_nonneg (mul_nonneg (pow_nonneg u0 _) (pow_nonneg t1' _)) (pow_nonneg v0 _)) (pow_nonneg v1 _))
    have p33 : 0 ≤ (765259526967 / 1600000000000 : ℝ) * (u ^ 3 * (1 - u) ^ 2 * v ^ 3 * (1 - v) ^ 1) := mul_nonneg (by norm_num) (mul_nonneg (mul_nonneg (mul_nonneg (pow_nonneg u0 _) (pow_nonneg t1' _)) (pow_nonneg v0 _)) (pow_nonneg v1 _))
    have p34 : 0 ≤ (104233658967 / 1600000000000 : ℝ) * (u ^ 3 * (1 - u) ^ 2 * v ^ 4 * (1 - v) ^ 0) := mul_nonneg (by norm_num) (mul_nonneg (mul_nonneg (mul_nonneg (pow_nonneg u0 _) (pow_nonneg t1' _)) (pow_nonneg v0 _)) (pow_nonneg v1 _))
    have p40 : 0 ≤ (1 / 10 : ℝ) * (u ^ 4 * (1 - u) ^ 1 * v ^ 0 * (1 - v) ^ 4) := mul_nonneg (by norm_num) (mul_nonneg (mul_nonneg (mul_nonneg (pow_nonneg u0 _) (pow_nonneg t1' _)) (pow_nonneg v0 _)) (pow_nonneg v1 _))
    have p41 : 0 ≤ (73813 / 200000 : ℝ) * (u ^ 4 * (1 - u) ^ 1 * v ^ 1 * (1 - v) ^ 3) := mul_nonneg (by norm_num) (mul_nonneg (mul_nonneg (mul_nonneg (pow_nonneg u0 _) (pow_nonneg t1' _)) (pow_nonneg v0 _)) (pow_nonneg v1 _))
    have p42 : 0 ≤ (369792583 / 800000000 : ℝ) * (u ^ 4 * (1 - u) ^ 1 * v ^ 2 * (1 - v) ^ 2) := mul_nonneg (by norm_num) (mul_nonneg (mul_nonneg (mul_nonneg (pow_nonneg u0 _) (pow_nonneg t1' _)) (pow_nonneg v0 _)) (pow_nonneg v1 _))
    have p43 : 0 ≤ (346237379043 / 1600000000000 : ℝ) * (u ^ 4 * (1 - u) ^ 1 * v ^ 3 * (1 - v) ^ 1) := mul_nonneg (by norm_num) (mul_nonneg (mul_nonneg (mul_nonneg (pow_nonneg u0 _) (pow_nonneg t1' _)) (pow_nonneg v0 _)) (pow_nonneg v1 _))
    have p44 : 0 ≤ (237606027245323 / 10240000000000000 : ℝ) * (u ^ 4 * (1 - u) ^ 1 * v ^ 4 * (1 - v) ^ 0) := mul_nonneg (by norm_num) (mul_nonneg (mul_nonneg (mul_nonneg (pow_nonneg u0 _) (pow_nonneg t1' _)) (pow_nonneg v0 _)) (pow_nonneg v1 _))
    have p50 : 0 ≤ (1 / 50 : ℝ) * (u ^ 5 * (1 - u) ^ 0 * v ^ 0 * (1 - v) ^ 4) := mul_nonneg (by norm_num) (mul_nonneg (mul_nonneg (mul_nonneg (pow_nonneg u0 _) (pow_nonneg t1' _)) (pow_nonneg v0 _)) (pow_nonneg v1 _))
    have p51 : 0 ≤ (2931 / 40000 : ℝ) * (u ^ 5 * (1 - u) ^ 0 * v ^ 1 * (1 - v) ^ 3) := mul_nonneg (by norm_num) (mul_nonneg (mul_nonneg (mul_nonneg (pow_nonneg u0 _) (pow_nonneg t1' _)) (pow_nonneg v0 _)) (pow_nonneg v1 _))
    have p52 : 0 ≤ (36384311 / 400000000 : ℝ) * (u ^ 5 * (1 - u) ^ 0 * v ^ 2 * (1 - v) ^ 2) := mul_nonneg (by norm_num) (mul_nonneg (mul_nonneg (mul_nonneg (pow_nonneg u0 _) (pow_nonneg t1' _)) (pow_nonneg v0 _)) (pow_nonneg v1 _))
    have p53 : 0 ≤ (16663436019 / 400000000000 : ℝ) * (u ^ 5 * (1 - u) ^ 0 * v ^ 3 * (1 - v) ^ 1) := mul_nonneg (by norm_num) (mul_nonneg (mul_nonneg (mul_nonneg (pow_nonneg u0 _) (pow_nonneg t1' _)) (pow_nonneg v0 _)) (pow_nonneg v1 _))
    have p54 : 0 ≤ (10123275092711 / 2560000000000000 : ℝ) * (u ^ 5 * (1 - u) ^ 0 * v ^ 4 * (1 - v) ^ 0) := mul_nonneg (by norm_num) (mul_nonneg (mul_nonneg (mul_nonneg (pow_nonneg u0 _) (pow_nonneg t1' _)) (pow_nonneg v0 _)) (pow_nonneg v1 _))
    rw [es, eθ]
    linear_combination p00 + p01 + p02 + p03 + p04 + p10 + p11 + p12 + p13 + p14 + p20 + p21 + p22 + p23 + p24 + p30 + p31 + p32 + p33 + p34 + p40 + p41 + p42 + p43 + p44 + p50 + p51 + p52 + p53 + p54
  · obtain ⟨u, hu⟩ : ∃ u, u = 2 * θ - 1 := ⟨_, rfl⟩
    have u0 : 0 ≤ u := by rw [hu]; linarith
    have u1 : u ≤ 1 := by rw [hu]; linarith
    have eθ : θ = 1 / 2 + u / 2 := by rw [hu]; ring
    obtain ⟨v, hv⟩ : ∃ v, v = s / 0.269 := ⟨_, rfl⟩
    have v0 : 0 ≤ v := by rw [hv]; exact div_nonneg s0 (by norm_num)
    have v1 : 0 ≤ 1 - v := by rw [hv, sub_nonneg, div_le_one (by norm_num)]; exact s1
    have es : s = 0.269 * v := by rw [hv]; ring
    have t1' : 0 ≤ 1 - u := sub_nonneg.2 u1
    have p00 : 0 ≤ (1 / 50 : ℝ) * (u ^ 0 * (1 - u) ^ 5 * v ^ 0 * (1 - v) ^ 4) := mul_nonneg (by norm_num) (mul_nonneg (mul_nonneg (mul_nonneg (pow_nonneg u0 _) (pow_nonneg t1' _)) (pow_nonneg v0 _)) (pow_nonneg v1 _))
    have p01 : 0 ≤ (2931 / 40000 : ℝ) * (u ^ 0 * (1 - u) ^ 5 * v ^ 1 * (1 - v) ^ 3) := mul_nonneg (by norm_num) (mul_nonneg (mul_nonneg (mul_nonneg (pow_nonneg u0 _) (pow_nonneg t1' _)) (pow_nonneg v0 _)) (pow_nonneg v1 _))
    have p02 : 0 ≤ (36384311 / 400000000 : ℝ) * (u ^ 0 * (1 - u) ^ 5 * v ^ 2 * (1 - v) ^ 2) := mul_nonneg (by norm_num) (mul_nonneg (mul_nonneg (mul_nonneg (pow_nonneg u0 _) (pow_nonneg t1' _)) (pow_nonneg v0 _)) (pow_nonneg v1 _))
    have p03 : 0 ≤ (16663436019 / 400000000000 : ℝ) * (u ^ 0 * (1 - u) ^ 5 * v ^ 3 * (1 - v) ^ 1) := mul_nonneg (by norm_num) (mul_nonneg (mul_nonneg (mul_nonneg (pow_nonneg u0 _) (pow_nonneg t1' _)) (pow_nonneg v0 _)) (pow_nonneg v1 _))
    have p04 : 0 ≤ (10123275092711 / 2560000000000000 : ℝ) * (u ^ 0 * (1 - u) ^ 5 * v ^ 4 * (1 - v) ^ 0) := mul_nonneg (by norm_num) (mul_nonneg (mul_nonneg (mul_nonneg (pow_nonneg u0 _) (pow_nonneg t1' _)) (pow_nonneg v0 _)) (pow_nonneg v1 _))
    have p10 : 0 ≤ (1 / 10 : ℝ) * (u ^ 1 * (1 - u) ^ 4 * v ^ 0 * (1 - v) ^ 4) := mul_nonneg (by norm_num) (mul_nonneg (mul_nonneg (mul_nonneg (pow_nonneg u0 _) (pow_nonneg t1' _)) (pow_nonneg v0 _)) (pow_nonneg v1 _))
    have p11 : 0 ≤ (72737 / 200000 : ℝ) * (u ^ 1 * (1 - u) ^ 4 * v ^ 1 * (1 - v) ^ 3) := mul_nonneg (by norm_num) (mul_nonneg (mul_nonneg (mul_nonneg (pow_nonneg u0 _) (pow_nonneg t1' _)) (pow_nonneg v0 _)) (pow_nonneg v1 _))
    have p12 : 0 ≤ (357893637 / 800000000 : ℝ) * (u ^ 1 * (1 - u) ^ 4 * v ^ 2 * (1 - v) ^ 2) := mul_nonneg (by norm_num) (mul_nonneg (mul_nonneg (mul_nonneg (pow_nonneg u0 _) (pow_nonneg t1' _)) (pow_nonneg v0 _)) (pow_nonneg v1 _))
    have p13 : 0 ≤ (320300061717 / 1600000000000 : ℝ) * (u ^ 1 * (1 - u) ^ 4 * v ^ 3 * (1 - v) ^ 1) := mul_nonneg (by norm_num) (mul_nonneg (mul_nonneg (mul_nonneg (pow_nonneg u0 _) (pow_nonneg t1' _)) (pow_nonneg v0 _)) (pow_nonneg v1 _))
    have p14 : 0 ≤ (167324976463117 / 10240000000000000 : ℝ) * (u ^ 1 * (1 - u) ^ 4 * v ^ 4 * (1 - v) ^ 0) := mul_nonneg (by norm_num) (mul_nonneg (mul_nonneg (mul_nonneg (pow_nonneg u0 _) (pow_nonneg t1' _)) (pow_nonneg v0 _)) (pow_nonneg v1 _))
    have p20 : 0 ≤ (1 / 5 : ℝ) * (u ^ 2 * (1 - u) ^ 3 * v ^ 0 * (1 - v) ^ 4) := mul_nonneg (by norm_num) (mul_nonneg (mul_nonneg (mul_nonneg (pow_nonneg u0 _) (pow_nonneg t1' _)) (pow_nonneg v0 _)) (pow_nonneg v1 _))
    have p21 : 0 ≤ (29041 / 40000 : ℝ) * (u ^ 2 * (1 - u) ^ 3 * v ^ 1 * (1 - v) ^ 3) := mul_nonneg (by norm_num) (mul_nonneg (mul_nonneg (mul_nonneg (pow_nonneg u0 _) (pow_nonneg t1' _)) (pow_nonneg v0 _)) (pow_nonneg v1 _))
    have p22 : 0 ≤ (14419063 / 16000000 : ℝ) * (u ^ 2 * (1 - u) ^ 3 * v ^ 2 * (1 - v) ^ 2) := mul_nonneg (by norm_num) (mul_nonneg (mul_nonneg (mul_nonneg (pow_nonneg u0 _) (pow_nonneg t1' _)) (pow_nonneg v0 _)) (pow_nonneg v1 _))
    have p23 : 0 ≤ (661510257663 / 1600000000000 : ℝ) * (u ^ 2 * (1 - u) ^ 3 * v ^ 3 * (1 - v) ^ 1) := mul_nonneg (by norm_num) (mul_nonneg (mul_nonneg (mul_nonneg (pow_nonneg u0 _) (pow_nonneg t1' _)) (pow_nonneg v0 _)) (pow_nonneg v1 _))
    have p24 : 0 ≤ (48246401782497 / 1280000000000000 : ℝ) * (u ^ 2 * (1 - u) ^ 3 * v ^ 4 * (1 - v) ^ 0) := mul_nonneg (by norm_num) (mul_nonneg (mul_nonneg (mul_nonneg (pow_nonneg u0 _) (pow_nonneg t1' _)) (pow_nonneg v0 _)) (pow_nonneg v1 _))
    have p30 : 0 ≤ (1 / 5 : ℝ) * (u ^ 3 * (1 - u) ^ 2 * v ^ 0 * (1 - v) ^ 4) := mul_nonneg (by norm_num) (mul_nonneg (mul_nonneg (mul_nonneg (pow_nonneg u0 _) (pow_nonneg t1' _)) (pow_nonneg v0 _)) (pow_nonneg v1 _))
    have p31 : 0 ≤ (145743 / 200000 : ℝ) * (u ^ 3 * (1 - u) ^ 2 * v ^ 1 * (1 - v) ^ 3) := mul_nonneg (by norm_num) (mul_nonneg (mul_nonneg (mul_nonneg (pow_nonneg u0 _) (pow_nonneg t1' _)) (pow_nonneg v0 _)) (pow_nonneg v1 _))
    have p32 : 0 ≤ (148593353 / 160000000 : ℝ) * (u ^ 3 * (1 - u) ^ 2 * v ^ 2 * (1 - v) ^ 2) := mul_nonneg (by norm_num) (mul_nonneg (mul_nonneg (mul_nonneg (pow_nonneg u0 _) (pow_nonneg t1' _)) (pow_nonneg v0 _)) (pow_nonneg v1 _))
    have p33 : 0 ≤ (14555143257 / 32000000000 : ℝ) * (u ^ 3 * (1 - u) ^ 2 * v ^ 3 * (1 - v) ^ 1) := mul_nonneg (by norm_num) (mul_nonneg (mul_nonneg (mul_nonneg (pow_nonneg u0 _) (pow_nonneg t1' _)) (pow_nonneg v0 _)) (pow_nonneg v1 _))
    have p34 : 0 ≤ (68910313814071 / 1280000000000000 : ℝ) * (u ^ 3 * (1 - u) ^ 2 * v ^ 4 * (1 - v) ^ 0) := mul_nonneg (by norm_num) (mul_nonneg (mul_nonneg (mul_nonneg (pow_nonneg u0 _) (pow_nonneg t1' _)) (pow_nonneg v0 _)) (pow_nonneg v1 _))
    have p40 : 0 ≤ (1 / 10 : ℝ) * (u ^ 4 * (1 - u) ^ 1 * v ^ 0 * (1 - v) ^ 4) := mul_nonneg (by norm_num) (mul_nonneg (mul_nonneg (mul_nonneg (pow_nonneg u0 _) (pow_nonneg t1' _)) (pow_nonneg v0 _)) (pow_nonneg v1 _))
    have p41 : 0 ≤ (9193 / 25000 : ℝ) * (u ^ 4 * (1 - u) ^ 1 * v ^ 1 * (1 - v) ^ 3) := mul_nonneg (by norm_num) (mul_nonneg (mul_nonneg (mul_nonneg (pow_nonneg u0 _) (pow_nonneg t1' _)) (pow_nonneg v0 _)) (pow_nonneg v1 _))
    have p42 : 0 ≤ (195402759 / 400000000 : ℝ) * (u ^ 4 * (1 - u) ^ 1 * v ^ 2 * (1 - v) ^ 2) := mul_nonneg (by norm_num) (mul_nonneg (mul_nonneg (mul_nonneg (pow_nonneg u0 _) (pow_nonneg t1' _)) (pow_nonneg v0 _)) (pow_nonneg v1 _))
    have p43 : 0 ≤ (104733636077 / 400000000000 : ℝ) * (u ^ 4 * (1 - u) ^ 1 * v ^ 3 * (1 - v) ^ 1) := mul_nonneg (by norm_num) (mul_nonneg (mul_nonneg (mul_nonneg (pow_nonneg u0 _) (pow_nonneg t1' _)) (pow_nonneg v0 _)) (pow_nonneg v1 _))
    have p44 : 0 ≤ (12857587602587 / 320000000000000 : ℝ) * (u ^ 4 * (1 - u) ^ 1 * v ^ 4 * (1 - v) ^ 0) := mul_nonneg (by norm_num) (mul_nonneg (mul_nonneg (mul_nonneg (pow_nonneg u0 _) (pow_nonneg t1' _)) (pow_nonneg v0 _)) (pow_nonneg v1 _))
    have p50 : 0 ≤ (1 / 50 : ℝ) * (u ^ 5 * (1 - u) ^ 0 * v ^ 0 * (1 - v) ^ 4) := mul_nonneg (by norm_num) (mul_nonneg (mul_nonneg (mul_nonneg (pow_nonneg u0 _) (pow_nonneg t1' _)) (pow_nonneg v0 _)) (pow_nonneg v1 _))
    have p51 : 0 ≤ (3731 / 50000 : ℝ) * (u ^ 5 * (1 - u) ^ 0 * v ^ 1 * (1 - v) ^ 3) := mul_nonneg (by norm_num) (mul_nonneg (mul_nonneg (mul_nonneg (pow_nonneg u0 _) (pow_nonneg t1' _)) (pow_nonneg v0 _)) (pow_nonneg v1 _))
    have p52 : 0 ≤ (10458361 / 100000000 : ℝ) * (u ^ 5 * (1 - u) ^ 0 * v ^ 2 * (1 - v) ^ 2) := mul_nonneg (by norm_num) (mul_nonneg (mul_nonneg (mul_nonneg (pow_nonneg u0 _) (pow_nonneg t1' _)) (pow_nonneg v0 _)) (pow_nonneg v1 _))
    have p53 : 0 ≤ (2476033037 / 40000000000 : ℝ) * (u ^ 5 * (1 - u) ^ 0 * v ^ 3 * (1 - v) ^ 1) := mul_nonneg (by norm_num) (mul_nonneg (mul_nonneg (mul_nonneg (pow_nonneg u0 _) (pow_nonneg t1' _)) (pow_nonneg v0 _)) (pow_nonneg v1 _))
    have p54 : 0 ≤ (1491310838153 / 128000000000000 : ℝ) * (u ^ 5 * (1 - u) ^ 0 * v ^ 4 * (1 - v) ^ 0) := mul_nonneg (by norm_num) (mul_nonneg (mul_nonneg (mul_nonneg (pow_nonneg u0 _) (pow_nonneg t1' _)) (pow_nonneg v0 _)) (pow_nonneg v1 _))
    rw [es, eθ]
    linear_combination p00 + p01 + p02 + p03 + p04 + p10 + p11 + p12 + p13 + p14 + p20 + p21 + p22 + p23 + p24 + p30 + p31 + p32 + p33 + p34 + p40 + p41 + p42 + p43 + p44 + p50 + p51 + p52 + p53 + p54
lemma r6_C0 (θ s : ℝ) (t0 : 0 ≤ θ) (t1 : θ ≤ 1) (s0 : 0 ≤ s) (s1 : s ≤ 0.269) :
    (1 - θ) * 0 + θ * 0 * exp (-s) ≤ 0 * (1 + θ / 3) * exp (-(θ * s)) := by simp
lemma r6_Bx0 (x : ℝ) (x0 : 0 ≤ x) (x1 : x ≤ 1 / 6) :
    (1.11 - 0.36 * x) * (1.5 + x) ≤ 0.97 * (2 + 2 * x - 0 * (0.5 + x) - (0.5 + x) * 0.37 * (1.5 + x)) := by
  nlinarith only [x0, x1, mul_nonneg x0 (sub_nonneg.2 x1)]
lemma r6_By0 (y : ℝ) (y0 : 0 ≤ y) (y1 : y ≤ 1 / 6) :
    (1.11 + 1.6 * y) * (1.5 + y) ≤ (0.97 - 0.2 * y) * (2 + 4 * y - 0 * (0.5 - y) - (0.5 - y) * 0.37 * (1.5 + y)) := by
  have a := mul_nonneg y0 (sub_nonneg.2 y1)
  nlinarith only [y0, y1, a, mul_nonneg a y0, mul_nonneg a (sub_nonneg.2 y1)]
lemma r6_A1 (θ s : ℝ) (t0 : 0 ≤ θ) (t1 : θ ≤ 1) (s0 : 0 ≤ s) (s1 : s ≤ 0.269) :
    (1 - θ) * 0.807 + θ * 0.747 * exp (-s) ≤ (0.82 - 0.06 * θ) * exp (-(θ * s)) := by
  have u0 : 0 ≤ θ * s := mul_nonneg t0 s0
  have u1 : θ * s ≤ 0.269 := (mul_le_mul t1 s1 s0 zero_le_one).trans (by norm_num)
  have hu := r6_exp_up s0
  have hl := r6_exp_lo u0 (u1.trans (by norm_num))
  have c0 : (0:ℝ) ≤ (0.82 - 0.06 * θ) := by linarith
  refine le_trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left hu (mul_nonneg t0 (by norm_num))))
    (le_trans ?_ (mul_le_mul_of_nonneg_left hl c0))
  rcases le_total θ (1 / 2) with hc | hc
  · obtain ⟨u, hu⟩ : ∃ u, u = 2 * θ := ⟨_, rfl⟩
    have u0 : 0 ≤ u := by rw [hu]; linarith
    have u1 : u ≤ 1 := by rw [hu]; linarith
    have eθ : θ = 0 + u / 2 := by rw [hu]; ring
    obtain ⟨v, hv⟩ : ∃ v, v = s / 0.269 := ⟨_, rfl⟩
    have v0 : 0 ≤ v := by rw [hv]; exact div_nonneg s0 (by norm_num)
    have v1 : 0 ≤ 1 - v := by rw [hv, sub_nonneg, div_le_one (by norm_num)]; exact s1
    have es : s = 0.269 * v := by rw [hv]; ring
    have t1' : 0 ≤ 1 - u := sub_nonneg.2 u1
    have p00 : 0 ≤ (13 / 1000 : ℝ) * (u ^ 0 * (1 - u) ^ 5 * v ^ 0 * (1 - v) ^ 4) := mul_nonneg (by norm_num) (mul_nonneg (mul_nonneg (mul_nonneg (pow_nonneg u0 _) (pow_nonneg t1' _)) (pow_nonneg v0 _)) (pow_nonneg v1 _))
    have p01 : 0 ≤ (13 / 250 : ℝ) * (u ^ 0 * (1 - u) ^ 5 * v ^ 1 * (1 - v) ^ 3) := mul_nonneg (by norm_num) (mul_nonneg (mul_nonneg (mul_nonneg (pow_nonneg u0 _) (pow_nonneg t1' _)) (pow_nonneg v0 _)) (pow_nonneg v1 _))
    have p02 : 0 ≤ (39 / 500 : ℝ) * (u ^ 0 * (1 - u) ^ 5 * v ^ 2 * (1 - v) ^ 2) := mul_nonneg (by norm_num) (mul_nonneg (mul_nonneg (mul_nonneg (pow_nonneg u0 _) (pow_nonneg t1' _)) (pow_nonneg v0 _)) (pow_nonneg v1 _))
    have p03 : 0 ≤ (13 / 250 : ℝ) * (u ^ 0 * (1 - u) ^ 5 * v ^ 3 * (1 - v) ^ 1) := mul_nonneg (by norm_num) (mul_nonneg (mul_nonneg (mul_nonneg (pow_nonneg u0 _) (pow_nonneg t1' _)) (pow_nonneg v0 _)) (pow_nonneg v1 _))
    have p04 : 0 ≤ (13 / 1000 : ℝ) * (u ^ 0 * (1 - u) ^ 5 * v ^ 4 * (1 - v) ^ 0) := mul_nonneg (by norm_num) (mul_nonneg (mul_nonneg (mul_nonneg (pow_nonneg u0 _) (pow_nonneg t1' _)) (pow_nonneg v0 _)) (pow_nonneg v1 _))
    have p10 : 0 ≤ (13 / 200 : ℝ) * (u ^ 1 * (1 - u) ^ 4 * v ^ 0 * (1 - v) ^ 4) := mul_nonneg (by norm_num) (mul_nonneg (mul_nonneg (mul_nonneg (pow_nonneg u0 _) (pow_nonneg t1' _)) (pow_nonneg v0 _)) (pow_nonneg v1 _))
    have p11 : 0 ≤ (500363 / 2000000 : ℝ) * (u ^ 1 * (1 - u) ^ 4 * v ^ 1 * (1 - v) ^ 3) := mul_nonneg (by norm_num) (mul_nonneg (mul_nonneg (mul_nonneg (pow_nonneg u0 _) (pow_nonneg t1' _)) (pow_nonneg v0 _)) (pow_nonneg v1 _))
    have p12 : 0 ≤ (1388124333 / 4000000000 : ℝ) * (u ^ 1 * (1 - u) ^ 4 * v ^ 2 * (1 - v) ^ 2) := mul_nonneg (by norm_num) (mul_nonneg (mul_nonneg (mul_nonneg (pow_nonneg u0 _) (pow_nonneg t1' _)) (pow_nonneg v0 _)) (pow_nonneg v1 _))
    have p13 : 0 ≤ (407035333 / 2000000000 : ℝ) * (u ^ 1 * (1 - u) ^ 4 * v ^ 3 * (1 - v) ^ 1) := mul_nonneg (by norm_num) (mul_nonneg (mul_nonneg (mul_nonneg (pow_nonneg u0 _) (pow_nonneg t1' _)) (pow_nonneg v0 _)) (pow_nonneg v1 _))
    have p14 : 0 ≤ (166672333 / 4000000000 : ℝ) * (u ^ 1 * (1 - u) ^ 4 * v ^ 4 * (1 - v) ^ 0) := mul_nonneg (by norm_num) (mul_nonneg (mul_nonneg (mul_nonneg (pow_nonneg u0 _) (pow_nonneg t1' _)) (pow_nonneg v0 _)) (pow_nonneg v1 _))
    have p20 : 0 ≤ (13 / 100 : ℝ) * (u ^ 2 * (1 - u) ^ 3 * v ^ 0 * (1 - v) ^ 4) := mul_nonneg (by norm_num) (mul_nonneg (mul_nonneg (mul_nonneg (pow_nonneg u0 _) (pow_nonneg t1' _)) (pow_nonneg v0 _)) (pow_nonneg v1 _))
    have p21 : 0 ≤ (484761 / 1000000 : ℝ) * (u ^ 2 * (1 - u) ^ 3 * v ^ 1 * (1 - v) ^ 3) := mul_nonneg (by norm_num) (mul_nonneg (mul_nonneg (mul_nonneg (pow_nonneg u0 _) (pow_nonneg t1' _)) (pow_nonneg v0 _)) (pow_nonneg v1 _))
    have p22 : 0 ≤ (1255292671 / 2000000000 : ℝ) * (u ^ 2 * (1 - u) ^ 3 * v ^ 2 * (1 - v) ^ 2) := mul_nonneg (by norm_num) (mul_nonneg (mul_nonneg (mul_nonneg (pow_nonneg u0 _) (pow_nonneg t1' _)) (pow_nonneg v0 _)) (pow_nonneg v1 _))
    have p23 : 0 ≤ (321009671 / 1000000000 : ℝ) * (u ^ 2 * (1 - u) ^ 3 * v ^ 3 * (1 - v) ^ 1) := mul_nonneg (by norm_num) (mul_nonneg (mul_nonneg (mul_nonneg (pow_nonneg u0 _) (pow_nonneg t1' _)) (pow_nonneg v0 _)) (pow_nonneg v1 _))
    have p24 : 0 ≤ (96248671 / 2000000000 : ℝ) * (u ^ 2 * (1 - u) ^ 3 * v ^ 4 * (1 - v) ^ 0) := mul_nonneg (by norm_num) (mul_nonneg (mul_nonneg (mul_nonneg (pow_nonneg u0 _) (pow_nonneg t1' _)) (pow_nonneg v0 _)) (pow_nonneg v1 _))
    have p30 : 0 ≤ (13 / 100 : ℝ) * (u ^ 3 * (1 - u) ^ 2 * v ^ 0 * (1 - v) ^ 4) := mul_nonneg (by norm_num) (mul_nonneg (mul_nonneg (mul_nonneg (pow_nonneg u0 _) (pow_nonneg t1' _)) (pow_nonneg v0 _)) (pow_nonneg v1 _))
    have p31 : 0 ≤ (236597 / 500000 : ℝ) * (u ^ 3 * (1 - u) ^ 2 * v ^ 1 * (1 - v) ^ 3) := mul_nonneg (by norm_num) (mul_nonneg (mul_nonneg (mul_nonneg (pow_nonneg u0 _) (pow_nonneg t1' _)) (pow_nonneg v0 _)) (pow_nonneg v1 _))
    have p32 : 0 ≤ (2321924613 / 4000000000 : ℝ) * (u ^ 3 * (1 - u) ^ 2 * v ^ 2 * (1 - v) ^ 2) := mul_nonneg (by norm_num) (mul_nonneg (mul_nonneg (mul_nonneg (pow_nonneg u0 _) (pow_nonneg t1' _)) (pow_nonneg v0 _)) (pow_nonneg v1 _))
    have p33 : 0 ≤ (626514666131 / 2400000000000 : ℝ) * (u ^ 3 * (1 - u) ^ 2 * v ^ 3 * (1 - v) ^ 1) := mul_nonneg (by norm_num) (mul_nonneg (mul_nonneg (mul_nonneg (pow_nonneg u0 _) (pow_nonneg t1' _)) (pow_nonneg v0 _)) (pow_nonneg v1 _))
    have p34 : 0 ≤ (57025498331 / 2400000000000 : ℝ) * (u ^ 3 * (1 - u) ^ 2 * v ^ 4 * (1 - v) ^ 0) := mul_nonneg (by norm_num) (mul_nonneg (mul_nonneg (mul_nonneg (pow_nonneg u0 _) (pow_nonneg t1' _)) (pow_nonneg v0 _)) (pow_nonneg v1 _))
    have p40 : 0 ≤ (13 / 200 : ℝ) * (u ^ 4 * (1 - u) ^ 1 * v ^ 0 * (1 - v) ^ 4) := mul_nonneg (by norm_num) (mul_nonneg (mul_nonneg (mul_nonneg (pow_nonneg u0 _) (pow_nonneg t1' _)) (pow_nonneg v0 _)) (pow_nonneg v1 _))
    have p41 : 0 ≤ (232831 / 1000000 : ℝ) * (u ^ 4 * (1 - u) ^ 1 * v ^ 1 * (1 - v) ^ 3) := mul_nonneg (by norm_num) (mul_nonneg (mul_nonneg (mul_nonneg (pow_nonneg u0 _) (pow_nonneg t1' _)) (pow_nonneg v0 _)) (pow_nonneg v1 _))
    have p42 : 0 ≤ (276147633 / 1000000000 : ℝ) * (u ^ 4 * (1 - u) ^ 1 * v ^ 2 * (1 - v) ^ 2) := mul_nonneg (by norm_num) (mul_nonneg (mul_nonneg (mul_nonneg (pow_nonneg u0 _) (pow_nonneg t1' _)) (pow_nonneg v0 _)) (pow_nonneg v1 _))
    have p43 : 0 ≤ (543116994251 / 4800000000000 : ℝ) * (u ^ 4 * (1 - u) ^ 1 * v ^ 3 * (1 - v) ^ 1) := mul_nonneg (by norm_num) (mul_nonneg (mul_nonneg (mul_nonneg (pow_nonneg u0 _) (pow_nonneg t1' _)) (pow_nonneg v0 _)) (pow_nonneg v1 _))
    have p44 : 0 ≤ (74016218036039 / 15360000000000000 : ℝ) * (u ^ 4 * (1 - u) ^ 1 * v ^ 4 * (1 - v) ^ 0) := mul_nonneg (by norm_num) (mul_nonneg (mul_nonneg (mul_nonneg (pow_nonneg u0 _) (pow_nonneg t1' _)) (pow_nonneg v0 _)) (pow_nonneg v1 _))
    have p50 : 0 ≤ (13 / 1000 : ℝ) * (u ^ 5 * (1 - u) ^ 0 * v ^ 0 * (1 - v) ^ 4) := mul_nonneg (by norm_num) (mul_nonneg (mul_nonneg (mul_nonneg (pow_nonneg u0 _) (pow_nonneg t1' _)) (pow_nonneg v0 _)) (pow_nonneg v1 _))
    have p51 : 0 ≤ (92433 / 2000000 : ℝ) * (u ^ 5 * (1 - u) ^ 0 * v ^ 1 * (1 - v) ^ 3) := mul_nonneg (by norm_num) (mul_nonneg (mul_nonneg (mul_nonneg (pow_nonneg u0 _) (pow_nonneg t1' _)) (pow_nonneg v0 _)) (pow_nonneg v1 _))
    have p52 : 0 ≤ (13570433 / 250000000 : ℝ) * (u ^ 5 * (1 - u) ^ 0 * v ^ 2 * (1 - v) ^ 2) := mul_nonneg (by norm_num) (mul_nonneg (mul_nonneg (mul_nonneg (pow_nonneg u0 _) (pow_nonneg t1' _)) (pow_nonneg v0 _)) (pow_nonneg v1 _))
    have p53 : 0 ≤ (103649283589 / 4800000000000 : ℝ) * (u ^ 5 * (1 - u) ^ 0 * v ^ 3 * (1 - v) ^ 1) := mul_nonneg (by norm_num) (mul_nonneg (mul_nonneg (mul_nonneg (pow_nonneg u0 _) (pow_nonneg t1' _)) (pow_nonneg v0 _)) (pow_nonneg v1 _))
    have p54 : 0 ≤ (5272611632747 / 10240000000000000 : ℝ) * (u ^ 5 * (1 - u) ^ 0 * v ^ 4 * (1 - v) ^ 0) := mul_nonneg (by norm_num) (mul_nonneg (mul_nonneg (mul_nonneg (pow_nonneg u0 _) (pow_nonneg t1' _)) (pow_nonneg v0 _)) (pow_nonneg v1 _))
    rw [es, eθ]
    linear_combination p00 + p01 + p02 + p03 + p04 + p10 + p11 + p12 + p13 + p14 + p20 + p21 + p22 + p23 + p24 + p30 + p31 + p32 + p33 + p34 + p40 + p41 + p42 + p43 + p44 + p50 + p51 + p52 + p53 + p54
  · obtain ⟨u, hu⟩ : ∃ u, u = 2 * θ - 1 := ⟨_, rfl⟩
    have u0 : 0 ≤ u := by rw [hu]; linarith
    have u1 : u ≤ 1 := by rw [hu]; linarith
    have eθ : θ = 1 / 2 + u / 2 := by rw [hu]; ring
    obtain ⟨v, hv⟩ : ∃ v, v = s / 0.269 := ⟨_, rfl⟩
    have v0 : 0 ≤ v := by rw [hv]; exact div_nonneg s0 (by norm_num)
    have v1 : 0 ≤ 1 - v := by rw [hv, sub_nonneg, div_le_one (by norm_num)]; exact s1
    have es : s = 0.269 * v := by rw [hv]; ring
    have t1' : 0 ≤ 1 - u := sub_nonneg.2 u1
    have p00 : 0 ≤ (13 / 1000 : ℝ) * (u ^ 0 * (1 - u) ^ 5 * v ^ 0 * (1 - v) ^ 4) := mul_nonneg (by norm_num) (mul_nonneg (mul_nonneg (mul_nonneg (pow_nonneg u0 _) (pow_nonneg t1' _)) (pow_nonneg v0 _)) (pow_nonneg v1 _))
    have p01 : 0 ≤ (92433 / 2000000 : ℝ) * (u ^ 0 * (1 - u) ^ 5 * v ^ 1 * (1 - v) ^ 3) := mul_nonneg (by norm_num) (mul_nonneg (mul_nonneg (mul_nonneg (pow_nonneg u0 _) (pow_nonneg t1' _)) (pow_nonneg v0 _)) (pow_nonneg v1 _))
    have p02 : 0 ≤ (13570433 / 250000000 : ℝ) * (u ^ 0 * (1 - u) ^ 5 * v ^ 2 * (1 - v) ^ 2) := mul_nonneg (by norm_num) (mul_nonneg (mul_nonneg (mul_nonneg (pow_nonneg u0 _) (pow_nonneg t1' _)) (pow_nonneg v0 _)) (pow_nonneg v1 _))
    have p03 : 0 ≤ (103649283589 / 4800000000000 : ℝ) * (u ^ 0 * (1 - u) ^ 5 * v ^ 3 * (1 - v) ^ 1) := mul_nonneg (by norm_num) (mul_nonneg (mul_nonneg (mul_nonneg (pow_nonneg u0 _) (pow_nonneg t1' _)) (pow_nonneg v0 _)) (pow_nonneg v1 _))
    have p04 : 0 ≤ (5272611632747 / 10240000000000000 : ℝ) * (u ^ 0 * (1 - u) ^ 5 * v ^ 4 * (1 - v) ^ 0) := mul_nonneg (by norm_num) (mul_nonneg (mul_nonneg (mul_nonneg (pow_nonneg u0 _) (pow_nonneg t1' _)) (pow_nonneg v0 _)) (pow_nonneg v1 _))
    have p10 : 0 ≤ (13 / 200 : ℝ) * (u ^ 1 * (1 - u) ^ 4 * v ^ 0 * (1 - v) ^ 4) := mul_nonneg (by norm_num) (mul_nonneg (mul_nonneg (mul_nonneg (pow_nonneg u0 _) (pow_nonneg t1' _)) (pow_nonneg v0 _)) (pow_nonneg v1 _))
    have p11 : 0 ≤ (114667 / 500000 : ℝ) * (u ^ 1 * (1 - u) ^ 4 * v ^ 1 * (1 - v) ^ 3) := mul_nonneg (by norm_num) (mul_nonneg (mul_nonneg (mul_nonneg (pow_nonneg u0 _) (pow_nonneg t1' _)) (pow_nonneg v0 _)) (pow_nonneg v1 _))
    have p12 : 0 ≤ (266669687 / 1000000000 : ℝ) * (u ^ 1 * (1 - u) ^ 4 * v ^ 2 * (1 - v) ^ 2) := mul_nonneg (by norm_num) (mul_nonneg (mul_nonneg (mul_nonneg (pow_nonneg u0 _) (pow_nonneg t1' _)) (pow_nonneg v0 _)) (pow_nonneg v1 _))
    have p13 : 0 ≤ (493375841639 / 4800000000000 : ℝ) * (u ^ 1 * (1 - u) ^ 4 * v ^ 3 * (1 - v) ^ 1) := mul_nonneg (by norm_num) (mul_nonneg (mul_nonneg (mul_nonneg (pow_nonneg u0 _) (pow_nonneg t1' _)) (pow_nonneg v0 _)) (pow_nonneg v1 _))
    have p14 : 0 ≤ (2536478227583 / 7680000000000000 : ℝ) * (u ^ 1 * (1 - u) ^ 4 * v ^ 4 * (1 - v) ^ 0) := mul_nonneg (by norm_num) (mul_nonneg (mul_nonneg (mul_nonneg (pow_nonneg u0 _) (pow_nonneg t1' _)) (pow_nonneg v0 _)) (pow_nonneg v1 _))
    have p20 : 0 ≤ (13 / 100 : ℝ) * (u ^ 2 * (1 - u) ^ 3 * v ^ 0 * (1 - v) ^ 4) := mul_nonneg (by norm_num) (mul_nonneg (mul_nonneg (mul_nonneg (pow_nonneg u0 _) (pow_nonneg t1' _)) (pow_nonneg v0 _)) (pow_nonneg v1 _))
    have p21 : 0 ≤ (229603 / 500000 : ℝ) * (u ^ 2 * (1 - u) ^ 3 * v ^ 1 * (1 - v) ^ 3) := mul_nonneg (by norm_num) (mul_nonneg (mul_nonneg (mul_nonneg (pow_nonneg u0 _) (pow_nonneg t1' _)) (pow_nonneg v0 _)) (pow_nonneg v1 _))
    have p22 : 0 ≤ (2170277477 / 4000000000 : ℝ) * (u ^ 2 * (1 - u) ^ 3 * v ^ 2 * (1 - v) ^ 2) := mul_nonneg (by norm_num) (mul_nonneg (mul_nonneg (mul_nonneg (pow_nonneg u0 _) (pow_nonneg t1' _)) (pow_nonneg v0 _)) (pow_nonneg v1 _))
    have p23 : 0 ≤ (527032360907 / 2400000000000 : ℝ) * (u ^ 2 * (1 - u) ^ 3 * v ^ 3 * (1 - v) ^ 1) := mul_nonneg (by norm_num) (mul_nonneg (mul_nonneg (mul_nonneg (pow_nonneg u0 _) (pow_nonneg t1' _)) (pow_nonneg v0 _)) (pow_nonneg v1 _))
    have p24 : 0 ≤ (22297535748727 / 3840000000000000 : ℝ) * (u ^ 2 * (1 - u) ^ 3 * v ^ 4 * (1 - v) ^ 0) := mul_nonneg (by norm_num) (mul_nonneg (mul_nonneg (mul_nonneg (pow_nonneg u0 _) (pow_nonneg t1' _)) (pow_nonneg v0 _)) (pow_nonneg v1 _))
    have p30 : 0 ≤ (13 / 100 : ℝ) * (u ^ 3 * (1 - u) ^ 2 * v ^ 0 * (1 - v) ^ 4) := mul_nonneg (by norm_num) (mul_nonneg (mul_nonneg (mul_nonneg (pow_nonneg u0 _) (pow_nonneg t1' _)) (pow_nonneg v0 _)) (pow_nonneg v1 _))
    have p31 : 0 ≤ (463779 / 1000000 : ℝ) * (u ^ 3 * (1 - u) ^ 2 * v ^ 1 * (1 - v) ^ 3) := mul_nonneg (by norm_num) (mul_nonneg (mul_nonneg (mul_nonneg (pow_nonneg u0 _) (pow_nonneg t1' _)) (pow_nonneg v0 _)) (pow_nonneg v1 _))
    have p32 : 0 ≤ (35639747 / 62500000 : ℝ) * (u ^ 3 * (1 - u) ^ 2 * v ^ 2 * (1 - v) ^ 2) := mul_nonneg (by norm_num) (mul_nonneg (mul_nonneg (mul_nonneg (pow_nonneg u0 _) (pow_nonneg t1' _)) (pow_nonneg v0 _)) (pow_nonneg v1 _))
    have p33 : 0 ≤ (308616099467 / 1200000000000 : ℝ) * (u ^ 3 * (1 - u) ^ 2 * v ^ 3 * (1 - v) ^ 1) := mul_nonneg (by norm_num) (mul_nonneg (mul_nonneg (mul_nonneg (pow_nonneg u0 _) (pow_nonneg t1' _)) (pow_nonneg v0 _)) (pow_nonneg v1 _))
    have p34 : 0 ≤ (799253921081 / 40000000000000 : ℝ) * (u ^ 3 * (1 - u) ^ 2 * v ^ 4 * (1 - v) ^ 0) := mul_nonneg (by norm_num) (mul_nonneg (mul_nonneg (mul_nonneg (pow_nonneg u0 _) (pow_nonneg t1' _)) (pow_nonneg v0 _)) (pow_nonneg v1 _))
    have p40 : 0 ≤ (13 / 200 : ℝ) * (u ^ 4 * (1 - u) ^ 1 * v ^ 0 * (1 - v) ^ 4) := mul_nonneg (by norm_num) (mul_nonneg (mul_nonneg (mul_nonneg (pow_nonneg u0 _) (pow_nonneg t1' _)) (pow_nonneg v0 _)) (pow_nonneg v1 _))
    have p41 : 0 ≤ (472387 / 2000000 : ℝ) * (u ^ 4 * (1 - u) ^ 1 * v ^ 1 * (1 - v) ^ 3) := mul_nonneg (by norm_num) (mul_nonneg (mul_nonneg (mul_nonneg (pow_nonneg u0 _) (pow_nonneg t1' _)) (pow_nonneg v0 _)) (pow_nonneg v1 _))
    have p42 : 0 ≤ (1232135537 / 4000000000 : ℝ) * (u ^ 4 * (1 - u) ^ 1 * v ^ 2 * (1 - v) ^ 2) := mul_nonneg (by norm_num) (mul_nonneg (mul_nonneg (mul_nonneg (pow_nonneg u0 _) (pow_nonneg t1' _)) (pow_nonneg v0 _)) (pow_nonneg v1 _))
    have p43 : 0 ≤ (95256246779 / 600000000000 : ℝ) * (u ^ 4 * (1 - u) ^ 1 * v ^ 3 * (1 - v) ^ 1) := mul_nonneg (by norm_num) (mul_nonneg (mul_nonneg (mul_nonneg (pow_nonneg u0 _) (pow_nonneg t1' _)) (pow_nonneg v0 _)) (pow_nonneg v1 _))
    have p44 : 0 ≤ (40876909524649 / 1920000000000000 : ℝ) * (u ^ 4 * (1 - u) ^ 1 * v ^ 4 * (1 - v) ^ 0) := mul_nonneg (by norm_num) (mul_nonneg (mul_nonneg (mul_nonneg (pow_nonneg u0 _) (pow_nonneg t1' _)) (pow_nonneg v0 _)) (pow_nonneg v1 _))
    have p50 : 0 ≤ (13 / 1000 : ℝ) * (u ^ 5 * (1 - u) ^ 0 * v ^ 0 * (1 - v) ^ 4) := mul_nonneg (by norm_num) (mul_nonneg (mul_nonneg (mul_nonneg (pow_nonneg u0 _) (pow_nonneg t1' _)) (pow_nonneg v0 _)) (pow_nonneg v1 _))
    have p51 : 0 ≤ (48503 / 1000000 : ℝ) * (u ^ 5 * (1 - u) ^ 0 * v ^ 1 * (1 - v) ^ 3) := mul_nonneg (by norm_num) (mul_nonneg (mul_nonneg (mul_nonneg (pow_nonneg u0 _) (pow_nonneg t1' _)) (pow_nonneg v0 _)) (pow_nonneg v1 _))
    have p52 : 0 ≤ (135958693 / 2000000000 : ℝ) * (u ^ 5 * (1 - u) ^ 0 * v ^ 2 * (1 - v) ^ 2) := mul_nonneg (by norm_num) (mul_nonneg (mul_nonneg (mul_nonneg (pow_nonneg u0 _) (pow_nonneg t1' _)) (pow_nonneg v0 _)) (pow_nonneg v1 _))
    have p53 : 0 ≤ (5997616879 / 150000000000 : ℝ) * (u ^ 5 * (1 - u) ^ 0 * v ^ 3 * (1 - v) ^ 1) := mul_nonneg (by norm_num) (mul_nonneg (mul_nonneg (mul_nonneg (pow_nonneg u0 _) (pow_nonneg t1' _)) (pow_nonneg v0 _)) (pow_nonneg v1 _))
    have p54 : 0 ≤ (3504241520701 / 480000000000000 : ℝ) * (u ^ 5 * (1 - u) ^ 0 * v ^ 4 * (1 - v) ^ 0) := mul_nonneg (by norm_num) (mul_nonneg (mul_nonneg (mul_nonneg (pow_nonneg u0 _) (pow_nonneg t1' _)) (pow_nonneg v0 _)) (pow_nonneg v1 _))
    rw [es, eθ]
    linear_combination p00 + p01 + p02 + p03 + p04 + p10 + p11 + p12 + p13 + p14 + p20 + p21 + p22 + p23 + p24 + p30 + p31 + p32 + p33 + p34 + p40 + p41 + p42 + p43 + p44 + p50 + p51 + p52 + p53 + p54
lemma r6_C1 (θ s : ℝ) (t0 : 0 ≤ θ) (t1 : θ ≤ 1) (s0 : 0 ≤ s) (s1 : s ≤ 0.269) :
    (1 - θ) * 0.435 + θ * 0.577 * exp (-s) ≤ (0.435 * (1 + θ / 3)) * exp (-(θ * s)) := by
  have u0 : 0 ≤ θ * s := mul_nonneg t0 s0
  have u1 : θ * s ≤ 0.269 := (mul_le_mul t1 s1 s0 zero_le_one).trans (by norm_num)
  have hu := r6_exp_up s0
  have hl := r6_exp_lo u0 (u1.trans (by norm_num))
  have c0 : (0:ℝ) ≤ (0.435 * (1 + θ / 3)) := by linarith
  refine le_trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left hu (mul_nonneg t0 (by norm_num))))
    (le_trans ?_ (mul_le_mul_of_nonneg_left hl c0))
  rcases le_total θ (1 / 2) with hc | hc
  · obtain ⟨u, hu⟩ : ∃ u, u = 2 * θ := ⟨_, rfl⟩
    have u0 : 0 ≤ u := by rw [hu]; linarith
    have u1 : u ≤ 1 := by rw [hu]; linarith
    have eθ : θ = 0 + u / 2 := by rw [hu]; ring
    obtain ⟨v, hv⟩ : ∃ v, v = s / 0.269 := ⟨_, rfl⟩
    have v0 : 0 ≤ v := by rw [hv]; exact div_nonneg s0 (by norm_num)
    have v1 : 0 ≤ 1 - v := by rw [hv, sub_nonneg, div_le_one (by norm_num)]; exact s1
    have es : s = 0.269 * v := by rw [hv]; ring
    have t1' : 0 ≤ 1 - u := sub_nonneg.2 u1
    have p10 : 0 ≤ (3 / 2000 : ℝ) * (u ^ 1 * (1 - u) ^ 4 * v ^ 0 * (1 - v) ^ 4) := mul_nonneg (by norm_num) (mul_nonneg (mul_nonneg (mul_nonneg (pow_nonneg u0 _) (pow_nonneg t1' _)) (pow_nonneg v0 _)) (pow_nonneg v1 _))
    have p11 : 0 ≤ (25099 / 1000000 : ℝ) * (u ^ 1 * (1 - u) ^ 4 * v ^ 1 * (1 - v) ^ 3) := mul_nonneg (by norm_num) (mul_nonneg (mul_nonneg (mul_nonneg (pow_nonneg u0 _) (pow_nonneg t1' _)) (pow_nonneg v0 _)) (pow_nonneg v1 _))
    have p12 : 0 ≤ (223435703 / 4000000000 : ℝ) * (u ^ 1 * (1 - u) ^ 4 * v ^ 2 * (1 - v) ^ 2) := mul_nonneg (by norm_num) (mul_nonneg (mul_nonneg (mul_nonneg (pow_nonneg u0 _) (pow_nonneg t1' _)) (pow_nonneg v0 _)) (pow_nonneg v1 _))
    have p13 : 0 ≤ (84841703 / 2000000000 : ℝ) * (u ^ 1 * (1 - u) ^ 4 * v ^ 3 * (1 - v) ^ 1) := mul_nonneg (by norm_num) (mul_nonneg (mul_nonneg (mul_nonneg (pow_nonneg u0 _) (pow_nonneg t1' _)) (pow_nonneg v0 _)) (pow_nonneg v1 _))
    have p14 : 0 ≤ (40643703 / 4000000000 : ℝ) * (u ^ 1 * (1 - u) ^ 4 * v ^ 4 * (1 - v) ^ 0) := mul_nonneg (by norm_num) (mul_nonneg (mul_nonneg (mul_nonneg (pow_nonneg u0 _) (pow_nonneg t1' _)) (pow_nonneg v0 _)) (pow_nonneg v1 _))
    have p20 : 0 ≤ (3 / 500 : ℝ) * (u ^ 2 * (1 - u) ^ 3 * v ^ 0 * (1 - v) ^ 4) := mul_nonneg (by norm_num) (mul_nonneg (mul_nonneg (mul_nonneg (pow_nonneg u0 _) (pow_nonneg t1' _)) (pow_nonneg v0 _)) (pow_nonneg v1 _))
    have p21 : 0 ≤ (362579 / 4000000 : ℝ) * (u ^ 2 * (1 - u) ^ 3 * v ^ 1 * (1 - v) ^ 3) := mul_nonneg (by norm_num) (mul_nonneg (mul_nonneg (mul_nonneg (pow_nonneg u0 _) (pow_nonneg t1' _)) (pow_nonneg v0 _)) (pow_nonneg v1 _))
    have p22 : 0 ≤ (1584932659 / 8000000000 : ℝ) * (u ^ 2 * (1 - u) ^ 3 * v ^ 2 * (1 - v) ^ 2) := mul_nonneg (by norm_num) (mul_nonneg (mul_nonneg (mul_nonneg (pow_nonneg u0 _) (pow_nonneg t1' _)) (pow_nonneg v0 _)) (pow_nonneg v1 _))
    have p23 : 0 ≤ (593195659 / 4000000000 : ℝ) * (u ^ 2 * (1 - u) ^ 3 * v ^ 3 * (1 - v) ^ 1) := mul_nonneg (by norm_num) (mul_nonneg (mul_nonneg (mul_nonneg (pow_nonneg u0 _) (pow_nonneg t1' _)) (pow_nonneg v0 _)) (pow_nonneg v1 _))
    have p24 : 0 ≤ (278616659 / 8000000000 : ℝ) * (u ^ 2 * (1 - u) ^ 3 * v ^ 4 * (1 - v) ^ 0) := mul_nonneg (by norm_num) (mul_nonneg (mul_nonneg (mul_nonneg (pow_nonneg u0 _) (pow_nonneg t1' _)) (pow_nonneg v0 _)) (pow_nonneg v1 _))
    have p30 : 0 ≤ (9 / 1000 : ℝ) * (u ^ 3 * (1 - u) ^ 2 * v ^ 0 * (1 - v) ^ 4) := mul_nonneg (by norm_num) (mul_nonneg (mul_nonneg (mul_nonneg (pow_nonneg u0 _) (pow_nonneg t1' _)) (pow_nonneg v0 _)) (pow_nonneg v1 _))
    have p31 : 0 ≤ (485361 / 4000000 : ℝ) * (u ^ 3 * (1 - u) ^ 2 * v ^ 1 * (1 - v) ^ 3) := mul_nonneg (by norm_num) (mul_nonneg (mul_nonneg (mul_nonneg (pow_nonneg u0 _) (pow_nonneg t1' _)) (pow_nonneg v0 _)) (pow_nonneg v1 _))
    have p32 : 0 ≤ (4157631427 / 16000000000 : ℝ) * (u ^ 3 * (1 - u) ^ 2 * v ^ 2 * (1 - v) ^ 2) := mul_nonneg (by norm_num) (mul_nonneg (mul_nonneg (mul_nonneg (pow_nonneg u0 _) (pow_nonneg t1' _)) (pow_nonneg v0 _)) (pow_nonneg v1 _))
    have p33 : 0 ≤ (612821682639 / 3200000000000 : ℝ) * (u ^ 3 * (1 - u) ^ 2 * v ^ 3 * (1 - v) ^ 1) := mul_nonneg (by norm_num) (mul_nonneg (mul_nonneg (mul_nonneg (pow_nonneg u0 _) (pow_nonneg t1' _)) (pow_nonneg v0 _)) (pow_nonneg v1 _))
    have p34 : 0 ≤ (140784197239 / 3200000000000 : ℝ) * (u ^ 3 * (1 - u) ^ 2 * v ^ 4 * (1 - v) ^ 0) := mul_nonneg (by norm_num) (mul_nonneg (mul_nonneg (mul_nonneg (pow_nonneg u0 _) (pow_nonneg t1' _)) (pow_nonneg v0 _)) (pow_nonneg v1 _))
    have p40 : 0 ≤ (3 / 500 : ℝ) * (u ^ 4 * (1 - u) ^ 1 * v ^ 0 * (1 - v) ^ 4) := mul_nonneg (by norm_num) (mul_nonneg (mul_nonneg (mul_nonneg (pow_nonneg u0 _) (pow_nonneg t1' _)) (pow_nonneg v0 _)) (pow_nonneg v1 _))
    have p41 : 0 ≤ (284569 / 4000000 : ℝ) * (u ^ 4 * (1 - u) ^ 1 * v ^ 1 * (1 - v) ^ 3) := mul_nonneg (by norm_num) (mul_nonneg (mul_nonneg (mul_nonneg (pow_nonneg u0 _) (pow_nonneg t1' _)) (pow_nonneg v0 _)) (pow_nonneg v1 _))
    have p42 : 0 ≤ (595159537 / 4000000000 : ℝ) * (u ^ 4 * (1 - u) ^ 1 * v ^ 2 * (1 - v) ^ 2) := mul_nonneg (by norm_num) (mul_nonneg (mul_nonneg (mul_nonneg (pow_nonneg u0 _) (pow_nonneg t1' _)) (pow_nonneg v0 _)) (pow_nonneg v1 _))
    have p43 : 0 ≤ (2069199609107 / 19200000000000 : ℝ) * (u ^ 4 * (1 - u) ^ 1 * v ^ 3 * (1 - v) ^ 1) := mul_nonneg (by norm_num) (mul_nonneg (mul_nonneg (mul_nonneg (pow_nonneg u0 _) (pow_nonneg t1' _)) (pow_nonneg v0 _)) (pow_nonneg v1 _))
    have p44 : 0 ≤ (1481672558876473 / 61440000000000000 : ℝ) * (u ^ 4 * (1 - u) ^ 1 * v ^ 4 * (1 - v) ^ 0) := mul_nonneg (by norm_num) (mul_nonneg (mul_nonneg (mul_nonneg (pow_nonneg u0 _) (pow_nonneg t1' _)) (pow_nonneg v0 _)) (pow_nonneg v1 _))
    have p50 : 0 ≤ (3 / 2000 : ℝ) * (u ^ 5 * (1 - u) ^ 0 * v ^ 0 * (1 - v) ^ 4) := mul_nonneg (by norm_num) (mul_nonneg (mul_nonneg (mul_nonneg (pow_nonneg u0 _) (pow_nonneg t1' _)) (pow_nonneg v0 _)) (pow_nonneg v1 _))
    have p51 : 0 ≤ (61391 / 4000000 : ℝ) * (u ^ 5 * (1 - u) ^ 0 * v ^ 1 * (1 - v) ^ 3) := mul_nonneg (by norm_num) (mul_nonneg (mul_nonneg (mul_nonneg (pow_nonneg u0 _) (pow_nonneg t1' _)) (pow_nonneg v0 _)) (pow_nonneg v1 _))
    have p52 : 0 ≤ (499129227 / 16000000000 : ℝ) * (u ^ 5 * (1 - u) ^ 0 * v ^ 2 * (1 - v) ^ 2) := mul_nonneg (by norm_num) (mul_nonneg (mul_nonneg (mul_nonneg (pow_nonneg u0 _) (pow_nonneg t1' _)) (pow_nonneg v0 _)) (pow_nonneg v1 _))
    have p53 : 0 ≤ (425128327673 / 19200000000000 : ℝ) * (u ^ 5 * (1 - u) ^ 0 * v ^ 3 * (1 - v) ^ 1) := mul_nonneg (by norm_num) (mul_nonneg (mul_nonneg (mul_nonneg (pow_nonneg u0 _) (pow_nonneg t1' _)) (pow_nonneg v0 _)) (pow_nonneg v1 _))
    have p54 : 0 ≤ (196019140846679 / 40960000000000000 : ℝ) * (u ^ 5 * (1 - u) ^ 0 * v ^ 4 * (1 - v) ^ 0) := mul_nonneg (by norm_num) (mul_nonneg (mul_nonneg (mul_nonneg (pow_nonneg u0 _) (pow_nonneg t1' _)) (pow_nonneg v0 _)) (pow_nonneg v1 _))
    rw [es, eθ]
    linear_combination p10 + p11 + p12 + p13 + p14 + p20 + p21 + p22 + p23 + p24 + p30 + p31 + p32 + p33 + p34 + p40 + p41 + p42 + p43 + p44 + p50 + p51 + p52 + p53 + p54
  · obtain ⟨u, hu⟩ : ∃ u, u = 2 * θ - 1 := ⟨_, rfl⟩
    have u0 : 0 ≤ u := by rw [hu]; linarith
    have u1 : u ≤ 1 := by rw [hu]; linarith
    have eθ : θ = 1 / 2 + u / 2 := by rw [hu]; ring
    obtain ⟨v, hv⟩ : ∃ v, v = s / 0.269 := ⟨_, rfl⟩
    have v0 : 0 ≤ v := by rw [hv]; exact div_nonneg s0 (by norm_num)
    have v1 : 0 ≤ 1 - v := by rw [hv, sub_nonneg, div_le_one (by norm_num)]; exact s1
    have es : s = 0.269 * v := by rw [hv]; ring
    have t1' : 0 ≤ 1 - u := sub_nonneg.2 u1
    have p00 : 0 ≤ (3 / 2000 : ℝ) * (u ^ 0 * (1 - u) ^ 5 * v ^ 0 * (1 - v) ^ 4) := mul_nonneg (by norm_num) (mul_nonneg (mul_nonneg (mul_nonneg (pow_nonneg u0 _) (pow_nonneg t1' _)) (pow_nonneg v0 _)) (pow_nonneg v1 _))
    have p01 : 0 ≤ (61391 / 4000000 : ℝ) * (u ^ 0 * (1 - u) ^ 5 * v ^ 1 * (1 - v) ^ 3) := mul_nonneg (by norm_num) (mul_nonneg (mul_nonneg (mul_nonneg (pow_nonneg u0 _) (pow_nonneg t1' _)) (pow_nonneg v0 _)) (pow_nonneg v1 _))
    have p02 : 0 ≤ (499129227 / 16000000000 : ℝ) * (u ^ 0 * (1 - u) ^ 5 * v ^ 2 * (1 - v) ^ 2) := mul_nonneg (by norm_num) (mul_nonneg (mul_nonneg (mul_nonneg (pow_nonneg u0 _) (pow_nonneg t1' _)) (pow_nonneg v0 _)) (pow_nonneg v1 _))
    have p03 : 0 ≤ (425128327673 / 19200000000000 : ℝ) * (u ^ 0 * (1 - u) ^ 5 * v ^ 3 * (1 - v) ^ 1) := mul_nonneg (by norm_num) (mul_nonneg (mul_nonneg (mul_nonneg (pow_nonneg u0 _) (pow_nonneg t1' _)) (pow_nonneg v0 _)) (pow_nonneg v1 _))
    have p04 : 0 ≤ (196019140846679 / 40960000000000000 : ℝ) * (u ^ 0 * (1 - u) ^ 5 * v ^ 4 * (1 - v) ^ 0) := mul_nonneg (by norm_num) (mul_nonneg (mul_nonneg (mul_nonneg (pow_nonneg u0 _) (pow_nonneg t1' _)) (pow_nonneg v0 _)) (pow_nonneg v1 _))
    have p10 : 0 ≤ (9 / 1000 : ℝ) * (u ^ 1 * (1 - u) ^ 4 * v ^ 0 * (1 - v) ^ 4) := mul_nonneg (by norm_num) (mul_nonneg (mul_nonneg (mul_nonneg (pow_nonneg u0 _) (pow_nonneg t1' _)) (pow_nonneg v0 _)) (pow_nonneg v1 _))
    have p11 : 0 ≤ (329341 / 4000000 : ℝ) * (u ^ 1 * (1 - u) ^ 4 * v ^ 1 * (1 - v) ^ 3) := mul_nonneg (by norm_num) (mul_nonneg (mul_nonneg (mul_nonneg (pow_nonneg u0 _) (pow_nonneg t1' _)) (pow_nonneg v0 _)) (pow_nonneg v1 _))
    have p12 : 0 ≤ (1305327061 / 8000000000 : ℝ) * (u ^ 1 * (1 - u) ^ 4 * v ^ 2 * (1 - v) ^ 2) := mul_nonneg (by norm_num) (mul_nonneg (mul_nonneg (mul_nonneg (pow_nonneg u0 _) (pow_nonneg t1' _)) (pow_nonneg v0 _)) (pow_nonneg v1 _))
    have p13 : 0 ≤ (727361222541 / 6400000000000 : ℝ) * (u ^ 1 * (1 - u) ^ 4 * v ^ 3 * (1 - v) ^ 1) := mul_nonneg (by norm_num) (mul_nonneg (mul_nonneg (mul_nonneg (pow_nonneg u0 _) (pow_nonneg t1' _)) (pow_nonneg v0 _)) (pow_nonneg v1 _))
    have p14 : 0 ≤ (45581704806991 / 1920000000000000 : ℝ) * (u ^ 1 * (1 - u) ^ 4 * v ^ 4 * (1 - v) ^ 0) := mul_nonneg (by norm_num) (mul_nonneg (mul_nonneg (mul_nonneg (pow_nonneg u0 _) (pow_nonneg t1' _)) (pow_nonneg v0 _)) (pow_nonneg v1 _))
    have p20 : 0 ≤ (21 / 1000 : ℝ) * (u ^ 2 * (1 - u) ^ 3 * v ^ 0 * (1 - v) ^ 4) := mul_nonneg (by norm_num) (mul_nonneg (mul_nonneg (mul_nonneg (pow_nonneg u0 _) (pow_nonneg t1' _)) (pow_nonneg v0 _)) (pow_nonneg v1 _))
    have p21 : 0 ≤ (664449 / 4000000 : ℝ) * (u ^ 2 * (1 - u) ^ 3 * v ^ 1 * (1 - v) ^ 3) := mul_nonneg (by norm_num) (mul_nonneg (mul_nonneg (mul_nonneg (pow_nonneg u0 _) (pow_nonneg t1' _)) (pow_nonneg v0 _)) (pow_nonneg v1 _))
    have p22 : 0 ≤ (5077695323 / 16000000000 : ℝ) * (u ^ 2 * (1 - u) ^ 3 * v ^ 2 * (1 - v) ^ 2) := mul_nonneg (by norm_num) (mul_nonneg (mul_nonneg (mul_nonneg (pow_nonneg u0 _) (pow_nonneg t1' _)) (pow_nonneg v0 _)) (pow_nonneg v1 _))
    have p23 : 0 ≤ (2064233164949 / 9600000000000 : ℝ) * (u ^ 2 * (1 - u) ^ 3 * v ^ 3 * (1 - v) ^ 1) := mul_nonneg (by norm_num) (mul_nonneg (mul_nonneg (mul_nonneg (pow_nonneg u0 _) (pow_nonneg t1' _)) (pow_nonneg v0 _)) (pow_nonneg v1 _))
    have p24 : 0 ≤ (652706141694439 / 15360000000000000 : ℝ) * (u ^ 2 * (1 - u) ^ 3 * v ^ 4 * (1 - v) ^ 0) := mul_nonneg (by norm_num) (mul_nonneg (mul_nonneg (mul_nonneg (pow_nonneg u0 _) (pow_nonneg t1' _)) (pow_nonneg v0 _)) (pow_nonneg v1 _))
    have p30 : 0 ≤ (3 / 125 : ℝ) * (u ^ 3 * (1 - u) ^ 2 * v ^ 0 * (1 - v) ^ 4) := mul_nonneg (by norm_num) (mul_nonneg (mul_nonneg (mul_nonneg (pow_nonneg u0 _) (pow_nonneg t1' _)) (pow_nonneg v0 _)) (pow_nonneg v1 _))
    have p31 : 0 ≤ (631211 / 4000000 : ℝ) * (u ^ 3 * (1 - u) ^ 2 * v ^ 1 * (1 - v) ^ 3) := mul_nonneg (by norm_num) (mul_nonneg (mul_nonneg (mul_nonneg (pow_nonneg u0 _) (pow_nonneg t1' _)) (pow_nonneg v0 _)) (pow_nonneg v1 _))
    have p32 : 0 ≤ (1142736463 / 4000000000 : ℝ) * (u ^ 3 * (1 - u) ^ 2 * v ^ 2 * (1 - v) ^ 2) := mul_nonneg (by norm_num) (mul_nonneg (mul_nonneg (mul_nonneg (pow_nonneg u0 _) (pow_nonneg t1' _)) (pow_nonneg v0 _)) (pow_nonneg v1 _))
    have p33 : 0 ≤ (890929251769 / 4800000000000 : ℝ) * (u ^ 3 * (1 - u) ^ 2 * v ^ 3 * (1 - v) ^ 1) := mul_nonneg (by norm_num) (mul_nonneg (mul_nonneg (mul_nonneg (pow_nonneg u0 _) (pow_nonneg t1' _)) (pow_nonneg v0 _)) (pow_nonneg v1 _))
    have p34 : 0 ≤ (42514980612061 / 1280000000000000 : ℝ) * (u ^ 3 * (1 - u) ^ 2 * v ^ 4 * (1 - v) ^ 0) := mul_nonneg (by norm_num) (mul_nonneg (mul_nonneg (mul_nonneg (pow_nonneg u0 _) (pow_nonneg t1' _)) (pow_nonneg v0 _)) (pow_nonneg v1 _))
    have p40 : 0 ≤ (27 / 2000 : ℝ) * (u ^ 4 * (1 - u) ^ 1 * v ^ 0 * (1 - v) ^ 4) := mul_nonneg (by norm_num) (mul_nonneg (mul_nonneg (mul_nonneg (pow_nonneg u0 _) (pow_nonneg t1' _)) (pow_nonneg v0 _)) (pow_nonneg v1 _))
    have p41 : 0 ≤ (69871 / 1000000 : ℝ) * (u ^ 4 * (1 - u) ^ 1 * v ^ 1 * (1 - v) ^ 3) := mul_nonneg (by norm_num) (mul_nonneg (mul_nonneg (mul_nonneg (pow_nonneg u0 _) (pow_nonneg t1' _)) (pow_nonneg v0 _)) (pow_nonneg v1 _))
    have p42 : 0 ≤ (231972011 / 2000000000 : ℝ) * (u ^ 4 * (1 - u) ^ 1 * v ^ 2 * (1 - v) ^ 2) := mul_nonneg (by norm_num) (mul_nonneg (mul_nonneg (mul_nonneg (pow_nonneg u0 _) (pow_nonneg t1' _)) (pow_nonneg v0 _)) (pow_nonneg v1 _))
    have p43 : 0 ≤ (56006815351 / 800000000000 : ℝ) * (u ^ 4 * (1 - u) ^ 1 * v ^ 3 * (1 - v) ^ 1) := mul_nonneg (by norm_num) (mul_nonneg (mul_nonneg (mul_nonneg (pow_nonneg u0 _) (pow_nonneg t1' _)) (pow_nonneg v0 _)) (pow_nonneg v1 _))
    have p44 : 0 ≤ (76329696877493 / 7680000000000000 : ℝ) * (u ^ 4 * (1 - u) ^ 1 * v ^ 4 * (1 - v) ^ 0) := mul_nonneg (by norm_num) (mul_nonneg (mul_nonneg (mul_nonneg (pow_nonneg u0 _) (pow_nonneg t1' _)) (pow_nonneg v0 _)) (pow_nonneg v1 _))
    have p50 : 0 ≤ (3 / 1000 : ℝ) * (u ^ 5 * (1 - u) ^ 0 * v ^ 0 * (1 - v) ^ 4) := mul_nonneg (by norm_num) (mul_nonneg (mul_nonneg (mul_nonneg (pow_nonneg u0 _) (pow_nonneg t1' _)) (pow_nonneg v0 _)) (pow_nonneg v1 _))
    have p51 : 0 ≤ (11193 / 1000000 : ℝ) * (u ^ 5 * (1 - u) ^ 0 * v ^ 1 * (1 - v) ^ 3) := mul_nonneg (by norm_num) (mul_nonneg (mul_nonneg (mul_nonneg (pow_nonneg u0 _) (pow_nonneg t1' _)) (pow_nonneg v0 _)) (pow_nonneg v1 _))
    have p52 : 0 ≤ (31375083 / 2000000000 : ℝ) * (u ^ 5 * (1 - u) ^ 0 * v ^ 2 * (1 - v) ^ 2) := mul_nonneg (by norm_num) (mul_nonneg (mul_nonneg (mul_nonneg (pow_nonneg u0 _) (pow_nonneg t1' _)) (pow_nonneg v0 _)) (pow_nonneg v1 _))
    have p53 : 0 ≤ (2374336739 / 300000000000 : ℝ) * (u ^ 5 * (1 - u) ^ 0 * v ^ 3 * (1 - v) ^ 1) := mul_nonneg (by norm_num) (mul_nonneg (mul_nonneg (mul_nonneg (pow_nonneg u0 _) (pow_nonneg t1' _)) (pow_nonneg v0 _)) (pow_nonneg v1 _))
    have p54 : 0 ≤ (251270409491 / 960000000000000 : ℝ) * (u ^ 5 * (1 - u) ^ 0 * v ^ 4 * (1 - v) ^ 0) := mul_nonneg (by norm_num) (mul_nonneg (mul_nonneg (mul_nonneg (pow_nonneg u0 _) (pow_nonneg t1' _)) (pow_nonneg v0 _)) (pow_nonneg v1 _))
    rw [es, eθ]
    linear_combination p00 + p01 + p02 + p03 + p04 + p10 + p11 + p12 + p13 + p14 + p20 + p21 + p22 + p23 + p24 + p30 + p31 + p32 + p33 + p34 + p40 + p41 + p42 + p43 + p44 + p50 + p51 + p52 + p53 + p54
lemma r6_Bx1 (x : ℝ) (x0 : 0 ≤ x) (x1 : x ≤ 1 / 6) :
    (0.82 - 0.36 * x) * (1.5 + x) ≤ 0.97 * (2 + 2 * x - 0.9 * (0.5 + x) - (0.5 + x) * 0.37 * (1.5 + x)) := by
  nlinarith only [x0, x1, mul_nonneg x0 (sub_nonneg.2 x1)]
lemma r6_By1 (y : ℝ) (y0 : 0 ≤ y) (y1 : y ≤ 1 / 6) :
    (0.82 + 2.2 * y) * (1.5 + y) ≤ (0.97 - 0.2 * y) * (2 + 4 * y - 0.9 * (0.5 - y) - (0.5 - y) * 0.37 * (1.5 + y)) := by
  have a := mul_nonneg y0 (sub_nonneg.2 y1)
  nlinarith only [y0, y1, a, mul_nonneg a y0, mul_nonneg a (sub_nonneg.2 y1)]
lemma r6_A2 (θ s : ℝ) (t0 : 0 ≤ θ) (t1 : θ ≤ 1) (s0 : 0 ≤ s) (s1 : s ≤ 0.269) :
    (1 - θ) * 0.728 + θ * 0.667 * exp (-s) ≤ (0.74 - 0.06 * θ) * exp (-(θ * s)) := by
  have u0 : 0 ≤ θ * s := mul_nonneg t0 s0
  have u1 : θ * s ≤ 0.269 := (mul_le_mul t1 s1 s0 zero_le_one).trans (by norm_num)
  have hu := r6_exp_up s0
  have hl := r6_exp_lo u0 (u1.trans (by norm_num))
  have c0 : (0:ℝ) ≤ (0.74 - 0.06 * θ) := by linarith
  refine le_trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left hu (mul_nonneg t0 (by norm_num))))
    (le_trans ?_ (mul_le_mul_of_nonneg_left hl c0))
  rcases le_total θ (1 / 2) with hc | hc
  · obtain ⟨u, hu⟩ : ∃ u, u = 2 * θ := ⟨_, rfl⟩
    have u0 : 0 ≤ u := by rw [hu]; linarith
    have u1 : u ≤ 1 := by rw [hu]; linarith
    have eθ : θ = 0 + u / 2 := by rw [hu]; ring
    obtain ⟨v, hv⟩ : ∃ v, v = s / 0.269 := ⟨_, rfl⟩
    have v0 : 0 ≤ v := by rw [hv]; exact div_nonneg s0 (by norm_num)
    have v1 : 0 ≤ 1 - v := by rw [hv, sub_nonneg, div_le_one (by norm_num)]; exact s1
    have es : s = 0.269 * v := by rw [hv]; ring
    have t1' : 0 ≤ 1 - u := sub_nonneg.2 u1
    have p00 : 0 ≤ (3 / 250 : ℝ) * (u ^ 0 * (1 - u) ^ 5 * v ^ 0 * (1 - v) ^ 4) := mul_nonneg (by norm_num) (mul_nonneg (mul_nonneg (mul_nonneg (pow_nonneg u0 _) (pow_nonneg t1' _)) (pow_nonneg v0 _)) (pow_nonneg v1 _))
    have p01 : 0 ≤ (6 / 125 : ℝ) * (u ^ 0 * (1 - u) ^ 5 * v ^ 1 * (1 - v) ^ 3) := mul_nonneg (by norm_num) (mul_nonneg (mul_nonneg (mul_nonneg (pow_nonneg u0 _) (pow_nonneg t1' _)) (pow_nonneg v0 _)) (pow_nonneg v1 _))
    have p02 : 0 ≤ (9 / 125 : ℝ) * (u ^ 0 * (1 - u) ^ 5 * v ^ 2 * (1 - v) ^ 2) := mul_nonneg (by norm_num) (mul_nonneg (mul_nonneg (mul_nonneg (pow_nonneg u0 _) (pow_nonneg t1' _)) (pow_nonneg v0 _)) (pow_nonneg v1 _))
    have p03 : 0 ≤ (6 / 125 : ℝ) * (u ^ 0 * (1 - u) ^ 5 * v ^ 3 * (1 - v) ^ 1) := mul_nonneg (by norm_num) (mul_nonneg (mul_nonneg (mul_nonneg (pow_nonneg u0 _) (pow_nonneg t1' _)) (pow_nonneg v0 _)) (pow_nonneg v1 _))
    have p04 : 0 ≤ (3 / 250 : ℝ) * (u ^ 0 * (1 - u) ^ 5 * v ^ 4 * (1 - v) ^ 0) := mul_nonneg (by norm_num) (mul_nonneg (mul_nonneg (mul_nonneg (pow_nonneg u0 _) (pow_nonneg t1' _)) (pow_nonneg v0 _)) (pow_nonneg v1 _))
    have p10 : 0 ≤ (121 / 2000 : ℝ) * (u ^ 1 * (1 - u) ^ 4 * v ^ 0 * (1 - v) ^ 4) := mul_nonneg (by norm_num) (mul_nonneg (mul_nonneg (mul_nonneg (pow_nonneg u0 _) (pow_nonneg t1' _)) (pow_nonneg v0 _)) (pow_nonneg v1 _))
    have p11 : 0 ≤ (464363 / 2000000 : ℝ) * (u ^ 1 * (1 - u) ^ 4 * v ^ 1 * (1 - v) ^ 3) := mul_nonneg (by norm_num) (mul_nonneg (mul_nonneg (mul_nonneg (pow_nonneg u0 _) (pow_nonneg t1' _)) (pow_nonneg v0 _)) (pow_nonneg v1 _))
    have p12 : 0 ≤ (1285913213 / 4000000000 : ℝ) * (u ^ 1 * (1 - u) ^ 4 * v ^ 2 * (1 - v) ^ 2) := mul_nonneg (by norm_num) (mul_nonneg (mul_nonneg (mul_nonneg (pow_nonneg u0 _) (pow_nonneg t1' _)) (pow_nonneg v0 _)) (pow_nonneg v1 _))
    have p13 : 0 ≤ (376824213 / 2000000000 : ℝ) * (u ^ 1 * (1 - u) ^ 4 * v ^ 3 * (1 - v) ^ 1) := mul_nonneg (by norm_num) (mul_nonneg (mul_nonneg (mul_nonneg (pow_nonneg u0 _) (pow_nonneg t1' _)) (pow_nonneg v0 _)) (pow_nonneg v1 _))
    have p14 : 0 ≤ (154461213 / 4000000000 : ℝ) * (u ^ 1 * (1 - u) ^ 4 * v ^ 4 * (1 - v) ^ 0) := mul_nonneg (by norm_num) (mul_nonneg (mul_nonneg (mul_nonneg (pow_nonneg u0 _) (pow_nonneg t1' _)) (pow_nonneg v0 _)) (pow_nonneg v1 _))
    have p20 : 0 ≤ (61 / 500 : ℝ) * (u ^ 2 * (1 - u) ^ 3 * v ^ 0 * (1 - v) ^ 4) := mul_nonneg (by norm_num) (mul_nonneg (mul_nonneg (mul_nonneg (pow_nonneg u0 _) (pow_nonneg t1' _)) (pow_nonneg v0 _)) (pow_nonneg v1 _))
    have p21 : 0 ≤ (452761 / 1000000 : ℝ) * (u ^ 2 * (1 - u) ^ 3 * v ^ 1 * (1 - v) ^ 3) := mul_nonneg (by norm_num) (mul_nonneg (mul_nonneg (mul_nonneg (pow_nonneg u0 _) (pow_nonneg t1' _)) (pow_nonneg v0 _)) (pow_nonneg v1 _))
    have p22 : 0 ≤ (1169423211 / 2000000000 : ℝ) * (u ^ 2 * (1 - u) ^ 3 * v ^ 2 * (1 - v) ^ 2) := mul_nonneg (by norm_num) (mul_nonneg (mul_nonneg (mul_nonneg (pow_nonneg u0 _) (pow_nonneg t1' _)) (pow_nonneg v0 _)) (pow_nonneg v1 _))
    have p23 : 0 ≤ (299140211 / 1000000000 : ℝ) * (u ^ 2 * (1 - u) ^ 3 * v ^ 3 * (1 - v) ^ 1) := mul_nonneg (by norm_num) (mul_nonneg (mul_nonneg (mul_nonneg (pow_nonneg u0 _) (pow_nonneg t1' _)) (pow_nonneg v0 _)) (pow_nonneg v1 _))
    have p24 : 0 ≤ (90379211 / 2000000000 : ℝ) * (u ^ 2 * (1 - u) ^ 3 * v ^ 4 * (1 - v) ^ 0) := mul_nonneg (by norm_num) (mul_nonneg (mul_nonneg (mul_nonneg (pow_nonneg u0 _) (pow_nonneg t1' _)) (pow_nonneg v0 _)) (pow_nonneg v1 _))
    have p30 : 0 ≤ (123 / 1000 : ℝ) * (u ^ 3 * (1 - u) ^ 2 * v ^ 0 * (1 - v) ^ 4) := mul_nonneg (by norm_num) (mul_nonneg (mul_nonneg (mul_nonneg (pow_nonneg u0 _) (pow_nonneg t1' _)) (pow_nonneg v0 _)) (pow_nonneg v1 _))
    have p31 : 0 ≤ (222597 / 500000 : ℝ) * (u ^ 3 * (1 - u) ^ 2 * v ^ 1 * (1 - v) ^ 3) := mul_nonneg (by norm_num) (mul_nonneg (mul_nonneg (mul_nonneg (pow_nonneg u0 _) (pow_nonneg t1' _)) (pow_nonneg v0 _)) (pow_nonneg v1 _))
    have p32 : 0 ≤ (2179974573 / 4000000000 : ℝ) * (u ^ 3 * (1 - u) ^ 2 * v ^ 2 * (1 - v) ^ 2) := mul_nonneg (by norm_num) (mul_nonneg (mul_nonneg (mul_nonneg (pow_nonneg u0 _) (pow_nonneg t1' _)) (pow_nonneg v0 _)) (pow_nonneg v1 _))
    have p33 : 0 ≤ (590652478567 / 2400000000000 : ℝ) * (u ^ 3 * (1 - u) ^ 2 * v ^ 3 * (1 - v) ^ 1) := mul_nonneg (by norm_num) (mul_nonneg (mul_nonneg (mul_nonneg (pow_nonneg u0 _) (pow_nonneg t1' _)) (pow_nonneg v0 _)) (pow_nonneg v1 _))
    have p34 : 0 ≤ (55933334767 / 2400000000000 : ℝ) * (u ^ 3 * (1 - u) ^ 2 * v ^ 4 * (1 - v) ^ 0) := mul_nonneg (by norm_num) (mul_nonneg (mul_nonneg (mul_nonneg (pow_nonneg u0 _) (pow_nonneg t1' _)) (pow_nonneg v0 _)) (pow_nonneg v1 _))
    have p40 : 0 ≤ (31 / 500 : ℝ) * (u ^ 4 * (1 - u) ^ 1 * v ^ 0 * (1 - v) ^ 4) := mul_nonneg (by norm_num) (mul_nonneg (mul_nonneg (mul_nonneg (pow_nonneg u0 _) (pow_nonneg t1' _)) (pow_nonneg v0 _)) (pow_nonneg v1 _))
    have p41 : 0 ≤ (220831 / 1000000 : ℝ) * (u ^ 4 * (1 - u) ^ 1 * v ^ 1 * (1 - v) ^ 3) := mul_nonneg (by norm_num) (mul_nonneg (mul_nonneg (mul_nonneg (pow_nonneg u0 _) (pow_nonneg t1' _)) (pow_nonneg v0 _)) (pow_nonneg v1 _))
    have p42 : 0 ≤ (261765683 / 1000000000 : ℝ) * (u ^ 4 * (1 - u) ^ 1 * v ^ 2 * (1 - v) ^ 2) := mul_nonneg (by norm_num) (mul_nonneg (mul_nonneg (mul_nonneg (pow_nonneg u0 _) (pow_nonneg t1' _)) (pow_nonneg v0 _)) (pow_nonneg v1 _))
    have p43 : 0 ≤ (104112343199 / 960000000000 : ℝ) * (u ^ 4 * (1 - u) ^ 1 * v ^ 3 * (1 - v) ^ 1) := mul_nonneg (by norm_num) (mul_nonneg (mul_nonneg (mul_nonneg (pow_nonneg u0 _) (pow_nonneg t1' _)) (pow_nonneg v0 _)) (pow_nonneg v1 _))
    have p44 : 0 ≤ (84527024074123 / 15360000000000000 : ℝ) * (u ^ 4 * (1 - u) ^ 1 * v ^ 4 * (1 - v) ^ 0) := mul_nonneg (by norm_num) (mul_nonneg (mul_nonneg (mul_nonneg (pow_nonneg u0 _) (pow_nonneg t1' _)) (pow_nonneg v0 _)) (pow_nonneg v1 _))
    have p50 : 0 ≤ (1 / 80 : ℝ) * (u ^ 5 * (1 - u) ^ 0 * v ^ 0 * (1 - v) ^ 4) := mul_nonneg (by norm_num) (mul_nonneg (mul_nonneg (mul_nonneg (pow_nonneg u0 _) (pow_nonneg t1' _)) (pow_nonneg v0 _)) (pow_nonneg v1 _))
    have p51 : 0 ≤ (88433 / 2000000 : ℝ) * (u ^ 5 * (1 - u) ^ 0 * v ^ 1 * (1 - v) ^ 3) := mul_nonneg (by norm_num) (mul_nonneg (mul_nonneg (mul_nonneg (pow_nonneg u0 _) (pow_nonneg t1' _)) (pow_nonneg v0 _)) (pow_nonneg v1 _))
    have p52 : 0 ≤ (26002671 / 500000000 : ℝ) * (u ^ 5 * (1 - u) ^ 0 * v ^ 2 * (1 - v) ^ 2) := mul_nonneg (by norm_num) (mul_nonneg (mul_nonneg (mul_nonneg (pow_nonneg u0 _) (pow_nonneg t1' _)) (pow_nonneg v0 _)) (pow_nonneg v1 _))
    have p53 : 0 ≤ (101151660461 / 4800000000000 : ℝ) * (u ^ 5 * (1 - u) ^ 0 * v ^ 3 * (1 - v) ^ 1) := mul_nonneg (by norm_num) (mul_nonneg (mul_nonneg (mul_nonneg (pow_nonneg u0 _) (pow_nonneg t1' _)) (pow_nonneg v0 _)) (pow_nonneg v1 _))
    have p54 : 0 ≤ (7908545531203 / 10240000000000000 : ℝ) * (u ^ 5 * (1 - u) ^ 0 * v ^ 4 * (1 - v) ^ 0) := mul_nonneg (by norm_num) (mul_nonneg (mul_nonneg (mul_nonneg (pow_nonneg u0 _) (pow_nonneg t1' _)) (pow_nonneg v0 _)) (pow_nonneg v1 _))
    rw [es, eθ]
    linear_combination p00 + p01 + p02 + p03 + p04 + p10 + p11 + p12 + p13 + p14 + p20 + p21 + p22 + p23 + p24 + p30 + p31 + p32 + p33 + p34 + p40 + p41 + p42 + p43 + p44 + p50 + p51 + p52 + p53 + p54
  · obtain ⟨u, hu⟩ : ∃ u, u = 2 * θ - 1 := ⟨_, rfl⟩
    have u0 : 0 ≤ u := by rw [hu]; linarith
    have u1 : u ≤ 1 := by rw [hu]; linarith
    have eθ : θ = 1 / 2 + u / 2 := by rw [hu]; ring
    obtain ⟨v, hv⟩ : ∃ v, v = s / 0.269 := ⟨_, rfl⟩
    have v0 : 0 ≤ v := by rw [hv]; exact div_nonneg s0 (by norm_num)
    have v1 : 0 ≤ 1 - v := by rw [hv, sub_nonneg, div_le_one (by norm_num)]; exact s1
    have es : s = 0.269 * v := by rw [hv]; ring
    have t1' : 0 ≤ 1 - u := sub_nonneg.2 u1
    have p00 : 0 ≤ (1 / 80 : ℝ) * (u ^ 0 * (1 - u) ^ 5 * v ^ 0 * (1 - v) ^ 4) := mul_nonneg (by norm_num) (mul_nonneg (mul_nonneg (mul_nonneg (pow_nonneg u0 _) (pow_nonneg t1' _)) (pow_nonneg v0 _)) (pow_nonneg v1 _))
    have p01 : 0 ≤ (88433 / 2000000 : ℝ) * (u ^ 0 * (1 - u) ^ 5 * v ^ 1 * (1 - v) ^ 3) := mul_nonneg (by norm_num) (mul_nonneg (mul_nonneg (mul_nonneg (pow_nonneg u0 _) (pow_nonneg t1' _)) (pow_nonneg v0 _)) (pow_nonneg v1 _))
    have p02 : 0 ≤ (26002671 / 500000000 : ℝ) * (u ^ 0 * (1 - u) ^ 5 * v ^ 2 * (1 - v) ^ 2) := mul_nonneg (by norm_num) (mul_nonneg (mul_nonneg (mul_nonneg (pow_nonneg u0 _) (pow_nonneg t1' _)) (pow_nonneg v0 _)) (pow_nonneg v1 _))
    have p03 : 0 ≤ (101151660461 / 4800000000000 : ℝ) * (u ^ 0 * (1 - u) ^ 5 * v ^ 3 * (1 - v) ^ 1) := mul_nonneg (by norm_num) (mul_nonneg (mul_nonneg (mul_nonneg (pow_nonneg u0 _) (pow_nonneg t1' _)) (pow_nonneg v0 _)) (pow_nonneg v1 _))
    have p04 : 0 ≤ (7908545531203 / 10240000000000000 : ℝ) * (u ^ 0 * (1 - u) ^ 5 * v ^ 4 * (1 - v) ^ 0) := mul_nonneg (by norm_num) (mul_nonneg (mul_nonneg (mul_nonneg (pow_nonneg u0 _) (pow_nonneg t1' _)) (pow_nonneg v0 _)) (pow_nonneg v1 _))
    have p10 : 0 ≤ (63 / 1000 : ℝ) * (u ^ 1 * (1 - u) ^ 4 * v ^ 0 * (1 - v) ^ 4) := mul_nonneg (by norm_num) (mul_nonneg (mul_nonneg (mul_nonneg (pow_nonneg u0 _) (pow_nonneg t1' _)) (pow_nonneg v0 _)) (pow_nonneg v1 _))
    have p11 : 0 ≤ (110667 / 500000 : ℝ) * (u ^ 1 * (1 - u) ^ 4 * v ^ 1 * (1 - v) ^ 3) := mul_nonneg (by norm_num) (mul_nonneg (mul_nonneg (mul_nonneg (pow_nonneg u0 _) (pow_nonneg t1' _)) (pow_nonneg v0 _)) (pow_nonneg v1 _))
    have p12 : 0 ≤ (258287737 / 1000000000 : ℝ) * (u ^ 1 * (1 - u) ^ 4 * v ^ 2 * (1 - v) ^ 2) := mul_nonneg (by norm_num) (mul_nonneg (mul_nonneg (mul_nonneg (pow_nonneg u0 _) (pow_nonneg t1' _)) (pow_nonneg v0 _)) (pow_nonneg v1 _))
    have p13 : 0 ≤ (98190977723 / 960000000000 : ℝ) * (u ^ 1 * (1 - u) ^ 4 * v ^ 3 * (1 - v) ^ 1) := mul_nonneg (by norm_num) (mul_nonneg (mul_nonneg (mul_nonneg (pow_nonneg u0 _) (pow_nonneg t1' _)) (pow_nonneg v0 _)) (pow_nonneg v1 _))
    have p14 : 0 ≤ (17050579446961 / 7680000000000000 : ℝ) * (u ^ 1 * (1 - u) ^ 4 * v ^ 4 * (1 - v) ^ 0) := mul_nonneg (by norm_num) (mul_nonneg (mul_nonneg (mul_nonneg (pow_nonneg u0 _) (pow_nonneg t1' _)) (pow_nonneg v0 _)) (pow_nonneg v1 _))
    have p20 : 0 ≤ (127 / 1000 : ℝ) * (u ^ 2 * (1 - u) ^ 3 * v ^ 0 * (1 - v) ^ 4) := mul_nonneg (by norm_num) (mul_nonneg (mul_nonneg (mul_nonneg (pow_nonneg u0 _) (pow_nonneg t1' _)) (pow_nonneg v0 _)) (pow_nonneg v1 _))
    have p21 : 0 ≤ (223603 / 500000 : ℝ) * (u ^ 2 * (1 - u) ^ 3 * v ^ 1 * (1 - v) ^ 3) := mul_nonneg (by norm_num) (mul_nonneg (mul_nonneg (mul_nonneg (pow_nonneg u0 _) (pow_nonneg t1' _)) (pow_nonneg v0 _)) (pow_nonneg v1 _))
    have p22 : 0 ≤ (2124327437 / 4000000000 : ℝ) * (u ^ 2 * (1 - u) ^ 3 * v ^ 2 * (1 - v) ^ 2) := mul_nonneg (by norm_num) (mul_nonneg (mul_nonneg (mul_nonneg (pow_nonneg u0 _) (pow_nonneg t1' _)) (pow_nonneg v0 _)) (pow_nonneg v1 _))
    have p23 : 0 ≤ (531438823807 / 2400000000000 : ℝ) * (u ^ 2 * (1 - u) ^ 3 * v ^ 3 * (1 - v) ^ 1) := mul_nonneg (by norm_num) (mul_nonneg (mul_nonneg (mul_nonneg (pow_nonneg u0 _) (pow_nonneg t1' _)) (pow_nonneg v0 _)) (pow_nonneg v1 _))
    have p24 : 0 ≤ (39067470446999 / 3840000000000000 : ℝ) * (u ^ 2 * (1 - u) ^ 3 * v ^ 4 * (1 - v) ^ 0) := mul_nonneg (by norm_num) (mul_nonneg (mul_nonneg (mul_nonneg (pow_nonneg u0 _) (pow_nonneg t1' _)) (pow_nonneg v0 _)) (pow_nonneg v1 _))
    have p30 : 0 ≤ (16 / 125 : ℝ) * (u ^ 3 * (1 - u) ^ 2 * v ^ 0 * (1 - v) ^ 4) := mul_nonneg (by norm_num) (mul_nonneg (mul_nonneg (mul_nonneg (pow_nonneg u0 _) (pow_nonneg t1' _)) (pow_nonneg v0 _)) (pow_nonneg v1 _))
    have p31 : 0 ≤ (455779 / 1000000 : ℝ) * (u ^ 3 * (1 - u) ^ 2 * v ^ 1 * (1 - v) ^ 3) := mul_nonneg (by norm_num) (mul_nonneg (mul_nonneg (mul_nonneg (pow_nonneg u0 _) (pow_nonneg t1' _)) (pow_nonneg v0 _)) (pow_nonneg v1 _))
    have p32 : 0 ≤ (281650611 / 500000000 : ℝ) * (u ^ 3 * (1 - u) ^ 2 * v ^ 2 * (1 - v) ^ 2) := mul_nonneg (by norm_num) (mul_nonneg (mul_nonneg (mul_nonneg (pow_nonneg u0 _) (pow_nonneg t1' _)) (pow_nonneg v0 _)) (pow_nonneg v1 _))
    have p33 : 0 ≤ (312652095751 / 1200000000000 : ℝ) * (u ^ 3 * (1 - u) ^ 2 * v ^ 3 * (1 - v) ^ 1) := mul_nonneg (by norm_num) (mul_nonneg (mul_nonneg (mul_nonneg (pow_nonneg u0 _) (pow_nonneg t1' _)) (pow_nonneg v0 _)) (pow_nonneg v1 _))
    have p34 : 0 ≤ (3896922922273 / 160000000000000 : ℝ) * (u ^ 3 * (1 - u) ^ 2 * v ^ 4 * (1 - v) ^ 0) := mul_nonneg (by norm_num) (mul_nonneg (mul_nonneg (mul_nonneg (pow_nonneg u0 _) (pow_nonneg t1' _)) (pow_nonneg v0 _)) (pow_nonneg v1 _))
    have p40 : 0 ≤ (129 / 2000 : ℝ) * (u ^ 4 * (1 - u) ^ 1 * v ^ 0 * (1 - v) ^ 4) := mul_nonneg (by norm_num) (mul_nonneg (mul_nonneg (mul_nonneg (pow_nonneg u0 _) (pow_nonneg t1' _)) (pow_nonneg v0 _)) (pow_nonneg v1 _))
    have p41 : 0 ≤ (468387 / 2000000 : ℝ) * (u ^ 4 * (1 - u) ^ 1 * v ^ 1 * (1 - v) ^ 3) := mul_nonneg (by norm_num) (mul_nonneg (mul_nonneg (mul_nonneg (pow_nonneg u0 _) (pow_nonneg t1' _)) (pow_nonneg v0 _)) (pow_nonneg v1 _))
    have p42 : 0 ≤ (1225924417 / 4000000000 : ℝ) * (u ^ 4 * (1 - u) ^ 1 * v ^ 2 * (1 - v) ^ 2) := mul_nonneg (by norm_num) (mul_nonneg (mul_nonneg (mul_nonneg (pow_nonneg u0 _) (pow_nonneg t1' _)) (pow_nonneg v0 _)) (pow_nonneg v1 _))
    have p43 : 0 ≤ (96337933831 / 600000000000 : ℝ) * (u ^ 4 * (1 - u) ^ 1 * v ^ 3 * (1 - v) ^ 1) := mul_nonneg (by norm_num) (mul_nonneg (mul_nonneg (mul_nonneg (pow_nonneg u0 _) (pow_nonneg t1' _)) (pow_nonneg v0 _)) (pow_nonneg v1 _))
    have p44 : 0 ≤ (44565312434753 / 1920000000000000 : ℝ) * (u ^ 4 * (1 - u) ^ 1 * v ^ 4 * (1 - v) ^ 0) := mul_nonneg (by norm_num) (mul_nonneg (mul_nonneg (mul_nonneg (pow_nonneg u0 _) (pow_nonneg t1' _)) (pow_nonneg v0 _)) (pow_nonneg v1 _))
    have p50 : 0 ≤ (13 / 1000 : ℝ) * (u ^ 5 * (1 - u) ^ 0 * v ^ 0 * (1 - v) ^ 4) := mul_nonneg (by norm_num) (mul_nonneg (mul_nonneg (mul_nonneg (pow_nonneg u0 _) (pow_nonneg t1' _)) (pow_nonneg v0 _)) (pow_nonneg v1 _))
    have p51 : 0 ≤ (48503 / 1000000 : ℝ) * (u ^ 5 * (1 - u) ^ 0 * v ^ 1 * (1 - v) ^ 3) := mul_nonneg (by norm_num) (mul_nonneg (mul_nonneg (mul_nonneg (pow_nonneg u0 _) (pow_nonneg t1' _)) (pow_nonneg v0 _)) (pow_nonneg v1 _))
    have p52 : 0 ≤ (135958693 / 2000000000 : ℝ) * (u ^ 5 * (1 - u) ^ 0 * v ^ 2 * (1 - v) ^ 2) := mul_nonneg (by norm_num) (mul_nonneg (mul_nonneg (mul_nonneg (pow_nonneg u0 _) (pow_nonneg t1' _)) (pow_nonneg v0 _)) (pow_nonneg v1 _))
    have p53 : 0 ≤ (6036547097 / 150000000000 : ℝ) * (u ^ 5 * (1 - u) ^ 0 * v ^ 3 * (1 - v) ^ 1) := mul_nonneg (by norm_num) (mul_nonneg (mul_nonneg (mul_nonneg (pow_nonneg u0 _) (pow_nonneg t1' _)) (pow_nonneg v0 _)) (pow_nonneg v1 _))
    have p54 : 0 ≤ (3639290446943 / 480000000000000 : ℝ) * (u ^ 5 * (1 - u) ^ 0 * v ^ 4 * (1 - v) ^ 0) := mul_nonneg (by norm_num) (mul_nonneg (mul_nonneg (mul_nonneg (pow_nonneg u0 _) (pow_nonneg t1' _)) (pow_nonneg v0 _)) (pow_nonneg v1 _))
    rw [es, eθ]
    linear_combination p00 + p01 + p02 + p03 + p04 + p10 + p11 + p12 + p13 + p14 + p20 + p21 + p22 + p23 + p24 + p30 + p31 + p32 + p33 + p34 + p40 + p41 + p42 + p43 + p44 + p50 + p51 + p52 + p53 + p54
lemma r6_C2 (θ s : ℝ) (t0 : 0 ≤ θ) (t1 : θ ≤ 1) (s0 : 0 ≤ s) (s1 : s ≤ 0.269) :
    (1 - θ) * 0.8 + θ * 1.06 * exp (-s) ≤ (0.8 * (1 + θ / 3)) * exp (-(θ * s)) := by
  have u0 : 0 ≤ θ * s := mul_nonneg t0 s0
  have u1 : θ * s ≤ 0.269 := (mul_le_mul t1 s1 s0 zero_le_one).trans (by norm_num)
  have hu := r6_exp_up s0
  have hl := r6_exp_lo u0 (u1.trans (by norm_num))
  have c0 : (0:ℝ) ≤ (0.8 * (1 + θ / 3)) := by linarith
  refine le_trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left hu (mul_nonneg t0 (by norm_num))))
    (le_trans ?_ (mul_le_mul_of_nonneg_left hl c0))
  rcases le_total θ (1 / 2) with hc | hc
  · obtain ⟨u, hu⟩ : ∃ u, u = 2 * θ := ⟨_, rfl⟩
    have u0 : 0 ≤ u := by rw [hu]; linarith
    have u1 : u ≤ 1 := by rw [hu]; linarith
    have eθ : θ = 0 + u / 2 := by rw [hu]; ring
    obtain ⟨v, hv⟩ : ∃ v, v = s / 0.269 := ⟨_, rfl⟩
    have v0 : 0 ≤ v := by rw [hv]; exact div_nonneg s0 (by norm_num)
    have v1 : 0 ≤ 1 - v := by rw [hv, sub_nonneg, div_le_one (by norm_num)]; exact s1
    have es : s = 0.269 * v := by rw [hv]; ring
    have t1' : 0 ≤ 1 - u := sub_nonneg.2 u1
    have p10 : 0 ≤ (1 / 300 : ℝ) * (u ^ 1 * (1 - u) ^ 4 * v ^ 0 * (1 - v) ^ 4) := mul_nonneg (by norm_num) (mul_nonneg (mul_nonneg (mul_nonneg (pow_nonneg u0 _) (pow_nonneg t1' _)) (pow_nonneg v0 _)) (pow_nonneg v1 _))
    have p11 : 0 ≤ (14491 / 300000 : ℝ) * (u ^ 1 * (1 - u) ^ 4 * v ^ 1 * (1 - v) ^ 3) := mul_nonneg (by norm_num) (mul_nonneg (mul_nonneg (mul_nonneg (pow_nonneg u0 _) (pow_nonneg t1' _)) (pow_nonneg v0 _)) (pow_nonneg v1 _))
    have p12 : 0 ≤ (21146867 / 200000000 : ℝ) * (u ^ 1 * (1 - u) ^ 4 * v ^ 2 * (1 - v) ^ 2) := mul_nonneg (by norm_num) (mul_nonneg (mul_nonneg (mul_nonneg (pow_nonneg u0 _) (pow_nonneg t1' _)) (pow_nonneg v0 _)) (pow_nonneg v1 _))
    have p13 : 0 ≤ (23967601 / 300000000 : ℝ) * (u ^ 1 * (1 - u) ^ 4 * v ^ 3 * (1 - v) ^ 1) := mul_nonneg (by norm_num) (mul_nonneg (mul_nonneg (mul_nonneg (pow_nonneg u0 _) (pow_nonneg t1' _)) (pow_nonneg v0 _)) (pow_nonneg v1 _))
    have p14 : 0 ≤ (11476601 / 600000000 : ℝ) * (u ^ 1 * (1 - u) ^ 4 * v ^ 4 * (1 - v) ^ 0) := mul_nonneg (by norm_num) (mul_nonneg (mul_nonneg (mul_nonneg (pow_nonneg u0 _) (pow_nonneg t1' _)) (pow_nonneg v0 _)) (pow_nonneg v1 _))
    have p20 : 0 ≤ (1 / 75 : ℝ) * (u ^ 2 * (1 - u) ^ 3 * v ^ 0 * (1 - v) ^ 4) := mul_nonneg (by norm_num) (mul_nonneg (mul_nonneg (mul_nonneg (pow_nonneg u0 _) (pow_nonneg t1' _)) (pow_nonneg v0 _)) (pow_nonneg v1 _))
    have p21 : 0 ≤ (2191 / 12500 : ℝ) * (u ^ 2 * (1 - u) ^ 3 * v ^ 1 * (1 - v) ^ 3) := mul_nonneg (by norm_num) (mul_nonneg (mul_nonneg (mul_nonneg (pow_nonneg u0 _) (pow_nonneg t1' _)) (pow_nonneg v0 _)) (pow_nonneg v1 _))
    have p22 : 0 ≤ (1176167 / 3125000 : ℝ) * (u ^ 2 * (1 - u) ^ 3 * v ^ 2 * (1 - v) ^ 2) := mul_nonneg (by norm_num) (mul_nonneg (mul_nonneg (mul_nonneg (pow_nonneg u0 _) (pow_nonneg t1' _)) (pow_nonneg v0 _)) (pow_nonneg v1 _))
    have p23 : 0 ≤ (656813 / 2343750 : ℝ) * (u ^ 2 * (1 - u) ^ 3 * v ^ 3 * (1 - v) ^ 1) := mul_nonneg (by norm_num) (mul_nonneg (mul_nonneg (mul_nonneg (pow_nonneg u0 _) (pow_nonneg t1' _)) (pow_nonneg v0 _)) (pow_nonneg v1 _))
    have p24 : 0 ≤ (205667 / 3125000 : ℝ) * (u ^ 2 * (1 - u) ^ 3 * v ^ 4 * (1 - v) ^ 0) := mul_nonneg (by norm_num) (mul_nonneg (mul_nonneg (mul_nonneg (pow_nonneg u0 _) (pow_nonneg t1' _)) (pow_nonneg v0 _)) (pow_nonneg v1 _))
    have p30 : 0 ≤ (1 / 50 : ℝ) * (u ^ 3 * (1 - u) ^ 2 * v ^ 0 * (1 - v) ^ 4) := mul_nonneg (by norm_num) (mul_nonneg (mul_nonneg (mul_nonneg (pow_nonneg u0 _) (pow_nonneg t1' _)) (pow_nonneg v0 _)) (pow_nonneg v1 _))
    have p31 : 0 ≤ (11801 / 50000 : ℝ) * (u ^ 3 * (1 - u) ^ 2 * v ^ 1 * (1 - v) ^ 3) := mul_nonneg (by norm_num) (mul_nonneg (mul_nonneg (mul_nonneg (pow_nonneg u0 _) (pow_nonneg t1' _)) (pow_nonneg v0 _)) (pow_nonneg v1 _))
    have p32 : 0 ≤ (74388049 / 150000000 : ℝ) * (u ^ 3 * (1 - u) ^ 2 * v ^ 2 * (1 - v) ^ 2) := mul_nonneg (by norm_num) (mul_nonneg (mul_nonneg (mul_nonneg (pow_nonneg u0 _) (pow_nonneg t1' _)) (pow_nonneg v0 _)) (pow_nonneg v1 _))
    have p33 : 0 ≤ (7269124697 / 20000000000 : ℝ) * (u ^ 3 * (1 - u) ^ 2 * v ^ 3 * (1 - v) ^ 1) := mul_nonneg (by norm_num) (mul_nonneg (mul_nonneg (mul_nonneg (pow_nonneg u0 _) (pow_nonneg t1' _)) (pow_nonneg v0 _)) (pow_nonneg v1 _))
    have p34 : 0 ≤ (5013354491 / 60000000000 : ℝ) * (u ^ 3 * (1 - u) ^ 2 * v ^ 4 * (1 - v) ^ 0) := mul_nonneg (by norm_num) (mul_nonneg (mul_nonneg (mul_nonneg (pow_nonneg u0 _) (pow_nonneg t1' _)) (pow_nonneg v0 _)) (pow_nonneg v1 _))
    have p40 : 0 ≤ (1 / 75 : ℝ) * (u ^ 4 * (1 - u) ^ 1 * v ^ 0 * (1 - v) ^ 4) := mul_nonneg (by norm_num) (mul_nonneg (mul_nonneg (mul_nonneg (pow_nonneg u0 _) (pow_nonneg t1' _)) (pow_nonneg v0 _)) (pow_nonneg v1 _))
    have p41 : 0 ≤ (1307 / 9375 : ℝ) * (u ^ 4 * (1 - u) ^ 1 * v ^ 1 * (1 - v) ^ 3) := mul_nonneg (by norm_num) (mul_nonneg (mul_nonneg (mul_nonneg (pow_nonneg u0 _) (pow_nonneg t1' _)) (pow_nonneg v0 _)) (pow_nonneg v1 _))
    have p42 : 0 ≤ (42848651 / 150000000 : ℝ) * (u ^ 4 * (1 - u) ^ 1 * v ^ 2 * (1 - v) ^ 2) := mul_nonneg (by norm_num) (mul_nonneg (mul_nonneg (mul_nonneg (pow_nonneg u0 _) (pow_nonneg t1' _)) (pow_nonneg v0 _)) (pow_nonneg v1 _))
    have p43 : 0 ≤ (74054078383 / 360000000000 : ℝ) * (u ^ 4 * (1 - u) ^ 1 * v ^ 3 * (1 - v) ^ 1) := mul_nonneg (by norm_num) (mul_nonneg (mul_nonneg (mul_nonneg (pow_nonneg u0 _) (pow_nonneg t1' _)) (pow_nonneg v0 _)) (pow_nonneg v1 _))
    have p44 : 0 ≤ (53123862802637 / 1152000000000000 : ℝ) * (u ^ 4 * (1 - u) ^ 1 * v ^ 4 * (1 - v) ^ 0) := mul_nonneg (by norm_num) (mul_nonneg (mul_nonneg (mul_nonneg (pow_nonneg u0 _) (pow_nonneg t1' _)) (pow_nonneg v0 _)) (pow_nonneg v1 _))
    have p50 : 0 ≤ (1 / 300 : ℝ) * (u ^ 5 * (1 - u) ^ 0 * v ^ 0 * (1 - v) ^ 4) := mul_nonneg (by norm_num) (mul_nonneg (mul_nonneg (mul_nonneg (pow_nonneg u0 _) (pow_nonneg t1' _)) (pow_nonneg v0 _)) (pow_nonneg v1 _))
    have p51 : 0 ≤ (3037 / 100000 : ℝ) * (u ^ 5 * (1 - u) ^ 0 * v ^ 1 * (1 - v) ^ 3) := mul_nonneg (by norm_num) (mul_nonneg (mul_nonneg (mul_nonneg (pow_nonneg u0 _) (pow_nonneg t1' _)) (pow_nonneg v0 _)) (pow_nonneg v1 _))
    have p52 : 0 ≤ (36225871 / 600000000 : ℝ) * (u ^ 5 * (1 - u) ^ 0 * v ^ 2 * (1 - v) ^ 2) := mul_nonneg (by norm_num) (mul_nonneg (mul_nonneg (mul_nonneg (pow_nonneg u0 _) (pow_nonneg t1' _)) (pow_nonneg v0 _)) (pow_nonneg v1 _))
    have p53 : 0 ≤ (15335189437 / 360000000000 : ℝ) * (u ^ 5 * (1 - u) ^ 0 * v ^ 3 * (1 - v) ^ 1) := mul_nonneg (by norm_num) (mul_nonneg (mul_nonneg (mul_nonneg (pow_nonneg u0 _) (pow_nonneg t1' _)) (pow_nonneg v0 _)) (pow_nonneg v1 _))
    have p54 : 0 ≤ (7097898318851 / 768000000000000 : ℝ) * (u ^ 5 * (1 - u) ^ 0 * v ^ 4 * (1 - v) ^ 0) := mul_nonneg (by norm_num) (mul_nonneg (mul_nonneg (mul_nonneg (pow_nonneg u0 _) (pow_nonneg t1' _)) (pow_nonneg v0 _)) (pow_nonneg v1 _))
    rw [es, eθ]
    linear_combination p10 + p11 + p12 + p13 + p14 + p20 + p21 + p22 + p23 + p24 + p30 + p31 + p32 + p33 + p34 + p40 + p41 + p42 + p43 + p44 + p50 + p51 + p52 + p53 + p54
  · obtain ⟨u, hu⟩ : ∃ u, u = 2 * θ - 1 := ⟨_, rfl⟩
    have u0 : 0 ≤ u := by rw [hu]; linarith
    have u1 : u ≤ 1 := by rw [hu]; linarith
    have eθ : θ = 1 / 2 + u / 2 := by rw [hu]; ring
    obtain ⟨v, hv⟩ : ∃ v, v = s / 0.269 := ⟨_, rfl⟩
    have v0 : 0 ≤ v := by rw [hv]; exact div_nonneg s0 (by norm_num)
    have v1 : 0 ≤ 1 - v := by rw [hv, sub_nonneg, div_le_one (by norm_num)]; exact s1
    have es : s = 0.269 * v := by rw [hv]; ring
    have t1' : 0 ≤ 1 - u := sub_nonneg.2 u1
    have p00 : 0 ≤ (1 / 300 : ℝ) * (u ^ 0 * (1 - u) ^ 5 * v ^ 0 * (1 - v) ^ 4) := mul_nonneg (by norm_num) (mul_nonneg (mul_nonneg (mul_nonneg (pow_nonneg u0 _) (pow_nonneg t1' _)) (pow_nonneg v0 _)) (pow_nonneg v1 _))
    have p01 : 0 ≤ (3037 / 100000 : ℝ) * (u ^ 0 * (1 - u) ^ 5 * v ^ 1 * (1 - v) ^ 3) := mul_nonneg (by norm_num) (mul_nonneg (mul_nonneg (mul_nonneg (pow_nonneg u0 _) (pow_nonneg t1' _)) (pow_nonneg v0 _)) (pow_nonneg v1 _))
    have p02 : 0 ≤ (36225871 / 600000000 : ℝ) * (u ^ 0 * (1 - u) ^ 5 * v ^ 2 * (1 - v) ^ 2) := mul_nonneg (by norm_num) (mul_nonneg (mul_nonneg (mul_nonneg (pow_nonneg u0 _) (pow_nonneg t1' _)) (pow_nonneg v0 _)) (pow_nonneg v1 _))
    have p03 : 0 ≤ (15335189437 / 360000000000 : ℝ) * (u ^ 0 * (1 - u) ^ 5 * v ^ 3 * (1 - v) ^ 1) := mul_nonneg (by norm_num) (mul_nonneg (mul_nonneg (mul_nonneg (pow_nonneg u0 _) (pow_nonneg t1' _)) (pow_nonneg v0 _)) (pow_nonneg v1 _))
    have p04 : 0 ≤ (7097898318851 / 768000000000000 : ℝ) * (u ^ 0 * (1 - u) ^ 5 * v ^ 4 * (1 - v) ^ 0) := mul_nonneg (by norm_num) (mul_nonneg (mul_nonneg (mul_nonneg (pow_nonneg u0 _) (pow_nonneg t1' _)) (pow_nonneg v0 _)) (pow_nonneg v1 _))
    have p10 : 0 ≤ (1 / 50 : ℝ) * (u ^ 1 * (1 - u) ^ 4 * v ^ 0 * (1 - v) ^ 4) := mul_nonneg (by norm_num) (mul_nonneg (mul_nonneg (mul_nonneg (pow_nonneg u0 _) (pow_nonneg t1' _)) (pow_nonneg v0 _)) (pow_nonneg v1 _))
    have p11 : 0 ≤ (24643 / 150000 : ℝ) * (u ^ 1 * (1 - u) ^ 4 * v ^ 1 * (1 - v) ^ 3) := mul_nonneg (by norm_num) (mul_nonneg (mul_nonneg (mul_nonneg (pow_nonneg u0 _) (pow_nonneg t1' _)) (pow_nonneg v0 _)) (pow_nonneg v1 _))
    have p12 : 0 ≤ (95432053 / 300000000 : ℝ) * (u ^ 1 * (1 - u) ^ 4 * v ^ 2 * (1 - v) ^ 2) := mul_nonneg (by norm_num) (mul_nonneg (mul_nonneg (mul_nonneg (pow_nonneg u0 _) (pow_nonneg t1' _)) (pow_nonneg v0 _)) (pow_nonneg v1 _))
    have p13 : 0 ≤ (8810868443 / 40000000000 : ℝ) * (u ^ 1 * (1 - u) ^ 4 * v ^ 3 * (1 - v) ^ 1) := mul_nonneg (by norm_num) (mul_nonneg (mul_nonneg (mul_nonneg (pow_nonneg u0 _) (pow_nonneg t1' _)) (pow_nonneg v0 _)) (pow_nonneg v1 _))
    have p14 : 0 ≤ (1667019124379 / 36000000000000 : ℝ) * (u ^ 1 * (1 - u) ^ 4 * v ^ 4 * (1 - v) ^ 0) := mul_nonneg (by norm_num) (mul_nonneg (mul_nonneg (mul_nonneg (pow_nonneg u0 _) (pow_nonneg t1' _)) (pow_nonneg v0 _)) (pow_nonneg v1 _))
    have p20 : 0 ≤ (7 / 150 : ℝ) * (u ^ 2 * (1 - u) ^ 3 * v ^ 0 * (1 - v) ^ 4) := mul_nonneg (by norm_num) (mul_nonneg (mul_nonneg (mul_nonneg (pow_nonneg u0 _) (pow_nonneg t1' _)) (pow_nonneg v0 _)) (pow_nonneg v1 _))
    have p21 : 0 ≤ (50327 / 150000 : ℝ) * (u ^ 2 * (1 - u) ^ 3 * v ^ 1 * (1 - v) ^ 3) := mul_nonneg (by norm_num) (mul_nonneg (mul_nonneg (mul_nonneg (pow_nonneg u0 _) (pow_nonneg t1' _)) (pow_nonneg v0 _)) (pow_nonneg v1 _))
    have p22 : 0 ≤ (93857551 / 150000000 : ℝ) * (u ^ 2 * (1 - u) ^ 3 * v ^ 2 * (1 - v) ^ 2) := mul_nonneg (by norm_num) (mul_nonneg (mul_nonneg (mul_nonneg (pow_nonneg u0 _) (pow_nonneg t1' _)) (pow_nonneg v0 _)) (pow_nonneg v1 _))
    have p23 : 0 ≤ (75909597481 / 180000000000 : ℝ) * (u ^ 2 * (1 - u) ^ 3 * v ^ 3 * (1 - v) ^ 1) := mul_nonneg (by norm_num) (mul_nonneg (mul_nonneg (mul_nonneg (pow_nonneg u0 _) (pow_nonneg t1' _)) (pow_nonneg v0 _)) (pow_nonneg v1 _))
    have p24 : 0 ≤ (24284850734291 / 288000000000000 : ℝ) * (u ^ 2 * (1 - u) ^ 3 * v ^ 4 * (1 - v) ^ 0) := mul_nonneg (by norm_num) (mul_nonneg (mul_nonneg (mul_nonneg (pow_nonneg u0 _) (pow_nonneg t1' _)) (pow_nonneg v0 _)) (pow_nonneg v1 _))
    have p30 : 0 ≤ (4 / 75 : ℝ) * (u ^ 3 * (1 - u) ^ 2 * v ^ 0 * (1 - v) ^ 4) := mul_nonneg (by norm_num) (mul_nonneg (mul_nonneg (mul_nonneg (pow_nonneg u0 _) (pow_nonneg t1' _)) (pow_nonneg v0 _)) (pow_nonneg v1 _))
    have p31 : 0 ≤ (8113 / 25000 : ℝ) * (u ^ 3 * (1 - u) ^ 2 * v ^ 1 * (1 - v) ^ 3) := mul_nonneg (by norm_num) (mul_nonneg (mul_nonneg (mul_nonneg (pow_nonneg u0 _) (pow_nonneg t1' _)) (pow_nonneg v0 _)) (pow_nonneg v1 _))
    have p32 : 0 ≤ (43011037 / 75000000 : ℝ) * (u ^ 3 * (1 - u) ^ 2 * v ^ 2 * (1 - v) ^ 2) := mul_nonneg (by norm_num) (mul_nonneg (mul_nonneg (mul_nonneg (pow_nonneg u0 _) (pow_nonneg t1' _)) (pow_nonneg v0 _)) (pow_nonneg v1 _))
    have p33 : 0 ≤ (33424066061 / 90000000000 : ℝ) * (u ^ 3 * (1 - u) ^ 2 * v ^ 3 * (1 - v) ^ 1) := mul_nonneg (by norm_num) (mul_nonneg (mul_nonneg (mul_nonneg (pow_nonneg u0 _) (pow_nonneg t1' _)) (pow_nonneg v0 _)) (pow_nonneg v1 _))
    have p34 : 0 ≤ (1635342614209 / 24000000000000 : ℝ) * (u ^ 3 * (1 - u) ^ 2 * v ^ 4 * (1 - v) ^ 0) := mul_nonneg (by norm_num) (mul_nonneg (mul_nonneg (mul_nonneg (pow_nonneg u0 _) (pow_nonneg t1' _)) (pow_nonneg v0 _)) (pow_nonneg v1 _))
    have p40 : 0 ≤ (3 / 100 : ℝ) * (u ^ 4 * (1 - u) ^ 1 * v ^ 0 * (1 - v) ^ 4) := mul_nonneg (by norm_num) (mul_nonneg (mul_nonneg (mul_nonneg (pow_nonneg u0 _) (pow_nonneg t1' _)) (pow_nonneg v0 _)) (pow_nonneg v1 _))
    have p41 : 0 ≤ (44339 / 300000 : ℝ) * (u ^ 4 * (1 - u) ^ 1 * v ^ 1 * (1 - v) ^ 3) := mul_nonneg (by norm_num) (mul_nonneg (mul_nonneg (mul_nonneg (pow_nonneg u0 _) (pow_nonneg t1' _)) (pow_nonneg v0 _)) (pow_nonneg v1 _))
    have p42 : 0 ≤ (144213049 / 600000000 : ℝ) * (u ^ 4 * (1 - u) ^ 1 * v ^ 2 * (1 - v) ^ 2) := mul_nonneg (by norm_num) (mul_nonneg (mul_nonneg (mul_nonneg (pow_nonneg u0 _) (pow_nonneg t1' _)) (pow_nonneg v0 _)) (pow_nonneg v1 _))
    have p43 : 0 ≤ (2184616469 / 15000000000 : ℝ) * (u ^ 4 * (1 - u) ^ 1 * v ^ 3 * (1 - v) ^ 1) := mul_nonneg (by norm_num) (mul_nonneg (mul_nonneg (mul_nonneg (pow_nonneg u0 _) (pow_nonneg t1' _)) (pow_nonneg v0 _)) (pow_nonneg v1 _))
    have p44 : 0 ≤ (3203475713017 / 144000000000000 : ℝ) * (u ^ 4 * (1 - u) ^ 1 * v ^ 4 * (1 - v) ^ 0) := mul_nonneg (by norm_num) (mul_nonneg (mul_nonneg (mul_nonneg (pow_nonneg u0 _) (pow_nonneg t1' _)) (pow_nonneg v0 _)) (pow_nonneg v1 _))
    have p50 : 0 ≤ (1 / 150 : ℝ) * (u ^ 5 * (1 - u) ^ 0 * v ^ 0 * (1 - v) ^ 4) := mul_nonneg (by norm_num) (mul_nonneg (mul_nonneg (mul_nonneg (pow_nonneg u0 _) (pow_nonneg t1' _)) (pow_nonneg v0 _)) (pow_nonneg v1 _))
    have p51 : 0 ≤ (3731 / 150000 : ℝ) * (u ^ 5 * (1 - u) ^ 0 * v ^ 1 * (1 - v) ^ 3) := mul_nonneg (by norm_num) (mul_nonneg (mul_nonneg (mul_nonneg (pow_nonneg u0 _) (pow_nonneg t1' _)) (pow_nonneg v0 _)) (pow_nonneg v1 _))
    have p52 : 0 ≤ (10458361 / 300000000 : ℝ) * (u ^ 5 * (1 - u) ^ 0 * v ^ 2 * (1 - v) ^ 2) := mul_nonneg (by norm_num) (mul_nonneg (mul_nonneg (mul_nonneg (pow_nonneg u0 _) (pow_nonneg t1' _)) (pow_nonneg v0 _)) (pow_nonneg v1 _))
    have p53 : 0 ≤ (205971857 / 11250000000 : ℝ) * (u ^ 5 * (1 - u) ^ 0 * v ^ 3 * (1 - v) ^ 1) := mul_nonneg (by norm_num) (mul_nonneg (mul_nonneg (mul_nonneg (pow_nonneg u0 _) (pow_nonneg t1' _)) (pow_nonneg v0 _)) (pow_nonneg v1 _))
    have p54 : 0 ≤ (24537196879 / 18000000000000 : ℝ) * (u ^ 5 * (1 - u) ^ 0 * v ^ 4 * (1 - v) ^ 0) := mul_nonneg (by norm_num) (mul_nonneg (mul_nonneg (mul_nonneg (pow_nonneg u0 _) (pow_nonneg t1' _)) (pow_nonneg v0 _)) (pow_nonneg v1 _))
    rw [es, eθ]
    linear_combination p00 + p01 + p02 + p03 + p04 + p10 + p11 + p12 + p13 + p14 + p20 + p21 + p22 + p23 + p24 + p30 + p31 + p32 + p33 + p34 + p40 + p41 + p42 + p43 + p44 + p50 + p51 + p52 + p53 + p54
lemma r6_Bx2 (x : ℝ) (x0 : 0 ≤ x) (x1 : x ≤ 1 / 6) :
    (0.74 - 0.36 * x) * (1.5 + x) ≤ 0.97 * (2 + 2 * x - 1.66 * (0.5 + x) - (0.5 + x) * 0.025 * (1.5 + x)) := by
  nlinarith only [x0, x1, mul_nonneg x0 (sub_nonneg.2 x1)]
lemma r6_By2 (y : ℝ) (y0 : 0 ≤ y) (y1 : y ≤ 1 / 6) :
    (0.74 + 2.55 * y) * (1.5 + y) ≤ (0.97 - 0.2 * y) * (2 + 4 * y - 1.66 * (0.5 - y) - (0.5 - y) * 0.025 * (1.5 + y)) := by
  have a := mul_nonneg y0 (sub_nonneg.2 y1)
  nlinarith only [y0, y1, a, mul_nonneg a y0, mul_nonneg a (sub_nonneg.2 y1)]
lemma r6_tanp {q t j c : ℝ} (q0 : 0 < q) (t0 : 0 < t) (j0 : 0 ≤ j) (hc : c ≤ t ^ (-j)) (h : 0 ≤ 1 + j - j * (q / t)) :
    c * (1 + j - j * (q / t)) ≤ q ^ (-j) := by
  have u0 : 0 < q / t := div_pos q0 t0
  have key : 1 + j - j * (q / t) ≤ (q / t) ^ (-j) := by
    rw [rpow_def_of_pos u0]
    refine le_trans ?_ (add_one_le_exp _)
    have := mul_le_mul_of_nonneg_left (log_le_sub_one_of_pos u0) j0
    linarith only [this]
  have e : t ^ (-j) * (q / t) ^ (-j) = q ^ (-j) := by
    rw [← mul_rpow t0.le u0.le, mul_div_cancel₀ q t0.ne']
  rw [← e]; exact mul_le_mul hc key h (rpow_nonneg t0.le _)
lemma r6_crd {q q0 q1 p h0 h1 : ℝ} (p0 : 0 ≤ p) (p1 : p ≤ 1) (a : 0 ≤ q0) (l : q0 < q1) (u : q0 ≤ q) (v : q ≤ q1)
    (H0 : h0 ≤ q0 ^ p) (H1 : h1 ≤ q1 ^ p) : h0 + (h1 - h0) * ((q - q0) / (q1 - q0)) ≤ q ^ p := by
  obtain ⟨s, hs⟩ : ∃ s, s = (q - q0) / (q1 - q0) := ⟨_, rfl⟩
  have d : 0 < q1 - q0 := by linarith
  have s0 : 0 ≤ s := by rw [hs]; exact div_nonneg (by linarith) d.le
  have s1 : s ≤ 1 := by rw [hs, div_le_one d]; linarith
  have eq : q = (1 - s) * q0 + s * q1 := by rw [hs]; field_simp; ring
  have c := (Real.concaveOn_rpow p0 p1).2 (x := q0) a (y := q1) (a.trans l.le) (sub_nonneg.2 s1) s0 (sub_add_cancel 1 s)
  simp only [smul_eq_mul] at c
  rw [← eq] at c
  rw [← hs]
  have m0 := mul_le_mul_of_nonneg_left H0 (sub_nonneg.2 s1)
  have m1 := mul_le_mul_of_nonneg_left H1 s0
  linarith only [c, m0, m1]
lemma r6_rp {x c p : ℝ} (x0 : 0 ≤ x) (c0 : 0 ≤ c) (k l : ℕ) (k0 : k ≠ 0) (hp : p * k = l) (h : c ^ k ≤ x ^ l) :
    c ≤ x ^ p := by
  refine le_of_pow_le_pow_left₀ k0 (rpow_nonneg x0 _) ?_
  rwa [← rpow_mul_natCast x0, hp, rpow_natCast]
lemma r6_rn {x c p : ℝ} (x0 : 0 < x) (c0 : 0 ≤ c) (k l : ℕ) (k0 : k ≠ 0) (hp : p * k = l) (h : c ^ k * x ^ l ≤ 1) :
    c ≤ x ^ (-p) := by
  rw [rpow_neg x0.le, inv_eq_one_div, le_div_iff₀ (rpow_pos_of_pos x0 _)]
  refine le_of_pow_le_pow_left₀ k0 zero_le_one ?_
  rwa [mul_pow, ← rpow_mul_natCast x0.le, hp, rpow_natCast, one_pow]
lemma r6_TH0 {q : ℝ} (h0 : 0 < q) (h1 : q ≤ 0.2) :
    (3.15 + (2.21 - 3.15) * ((q - 0) / (0.2 - 0))) ≤ max 1 (1.41 - 2.1 * q) * (0.2:ℝ) ^ (-(1/2) : ℝ) ∧
    (2.4 + (1.69 - 2.4) * ((q - 0) / (0.2 - 0))) ≤ max 1 (1.41 - 2.1 * q) * (0.2:ℝ) ^ (-(1/3) : ℝ) ∧
    (0 + (0.447 - 0) * ((q - 0) / (0.2 - 0))) ≤ q * (0.2:ℝ) ^ (-(1/2) : ℝ) ∧ (0 + (0.341 - 0) * ((q - 0) / (0.2 - 0))) ≤ q * (0.2:ℝ) ^ (-(1/3) : ℝ) := by
  have a : (2.236:ℝ) ≤ 0.2 ^ (-(1/2) : ℝ) := r6_rn (by norm_num) (by norm_num) 2 1 two_ne_zero (by norm_num) (by norm_num)
  have b : (1.709:ℝ) ≤ 0.2 ^ (-(1/3) : ℝ) := r6_rn (by norm_num) (by norm_num) 3 1 three_ne_zero (by norm_num) (by norm_num)
  have m := le_max_right 1 (1.41 - 2.1 * q)
  have m0 : (0:ℝ) ≤ max 1 (1.41 - 2.1 * q) := le_trans zero_le_one (le_max_left _ _)
  have p := (mul_le_mul_of_nonneg_right m (by norm_num : (0:ℝ) ≤ 2.236)).trans (mul_le_mul_of_nonneg_left a m0)
  have r := (mul_le_mul_of_nonneg_right m (by norm_num : (0:ℝ) ≤ 1.709)).trans (mul_le_mul_of_nonneg_left b m0)
  have s := mul_le_mul_of_nonneg_left a h0.le
  have t := mul_le_mul_of_nonneg_left b h0.le
  refine ⟨?_, ?_, ?_, ?_⟩
  · refine le_trans ?_ p; ring_nf; linarith only [h0, h1]
  · refine le_trans ?_ r; ring_nf; linarith only [h0, h1]
  · refine le_trans ?_ s; ring_nf; linarith only [h0, h1]
  · refine le_trans ?_ t; ring_nf; linarith only [h0, h1]
lemma r6_TH1 {q : ℝ} (h0 : 0.2 ≤ q) (h1 : q ≤ 0.32) :
    (2.2 + (1.72 - 2.2) * ((q - 0.2) / (0.32 - 0.2))) ≤ q ^ (-(1/2) : ℝ) ∧ (1.69 + (1.439 - 1.69) * ((q - 0.2) / (0.32 - 0.2))) ≤ q ^ (-(1/3) : ℝ) ∧
    (0.447 + (0.565 - 0.447) * ((q - 0.2) / (0.32 - 0.2))) ≤ q * q ^ (-(1/2) : ℝ) ∧ (0.341 + (0.467 - 0.341) * ((q - 0.2) / (0.32 - 0.2))) ≤ q * q ^ (-(1/3) : ℝ) := by
  have q0 : 0 < q := lt_of_lt_of_le (by norm_num) h0
  have c0 : (2:ℝ) ≤ (0.25:ℝ) ^ (-(1/2) : ℝ) := r6_rn (by norm_num) (by norm_num) 2 1 two_ne_zero (by norm_num) (by norm_num)
  have tg0 := r6_tanp (j := (1/2)) q0 (show (0:ℝ) < 0.25 by norm_num) (by norm_num) c0
    (by rw [sub_nonneg, mul_div_assoc', div_le_iff₀ (by norm_num)]; linarith only [h1])
  have c1 : (1.5872:ℝ) ≤ (0.25:ℝ) ^ (-(1/3) : ℝ) := r6_rn (by norm_num) (by norm_num) 3 1 three_ne_zero (by norm_num) (by norm_num)
  have tg1 := r6_tanp (j := (1/3)) q0 (show (0:ℝ) < 0.25 by norm_num) (by norm_num) c1
    (by rw [sub_nonneg, mul_div_assoc', div_le_iff₀ (by norm_num)]; linarith only [h1])
  have d0 := r6_crd (q := q) (q0 := 0.2) (q1 := 0.32) (p := (1/2)) (h0 := 0.447) (h1 := 0.565)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) h0 h1
    (r6_rp (by norm_num) (by norm_num) 2 1 two_ne_zero (by norm_num) (by norm_num))
    (r6_rp (by norm_num) (by norm_num) 2 1 two_ne_zero (by norm_num) (by norm_num))
  have d1 := r6_crd (q := q) (q0 := 0.2) (q1 := 0.32) (p := (2/3)) (h0 := 0.341) (h1 := 0.467)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) h0 h1
    (r6_rp (by norm_num) (by norm_num) 3 2 three_ne_zero (by norm_num) (by norm_num))
    (r6_rp (by norm_num) (by norm_num) 3 2 three_ne_zero (by norm_num) (by norm_num))
  have e0 : q * q ^ (-(1/2) : ℝ) = q ^ (1/2 : ℝ) := by
    conv_lhs => arg 1; rw [← rpow_one q]
    rw [← rpow_add q0]; norm_num
  have e1 : q * q ^ (-(1/3) : ℝ) = q ^ (2/3 : ℝ) := by
    conv_lhs => arg 1; rw [← rpow_one q]
    rw [← rpow_add q0]; norm_num
  rw [e0, e1]
  refine ⟨?_, ?_, d0, d1⟩
  · refine le_trans ?_ tg0; ring_nf; linarith only [h0, h1]
  · refine le_trans ?_ tg1; ring_nf; linarith only [h0, h1]
lemma r6_TH2 {q : ℝ} (h0 : 0.32 ≤ q) (h1 : q ≤ 0.46) :
    (1.762 + (1.418 - 1.762) * ((q - 0.32) / (0.46 - 0.32))) ≤ q ^ (-(1/2) : ℝ) ∧ (1.459 + (1.266 - 1.459) * ((q - 0.32) / (0.46 - 0.32))) ≤ q ^ (-(1/3) : ℝ) ∧
    (0.565 + (0.678 - 0.565) * ((q - 0.32) / (0.46 - 0.32))) ≤ q * q ^ (-(1/2) : ℝ) ∧ (0.467 + (0.595 - 0.467) * ((q - 0.32) / (0.46 - 0.32))) ≤ q * q ^ (-(1/3) : ℝ) := by
  have q0 : 0 < q := lt_of_lt_of_le (by norm_num) h0
  have c0 : (1.702:ℝ) ≤ (0.345:ℝ) ^ (-(1/2) : ℝ) := r6_rn (by norm_num) (by norm_num) 2 1 two_ne_zero (by norm_num) (by norm_num)
  have tg0 := r6_tanp (j := (1/2)) q0 (show (0:ℝ) < 0.345 by norm_num) (by norm_num) c0
    (by rw [sub_nonneg, mul_div_assoc', div_le_iff₀ (by norm_num)]; linarith only [h1])
  have c1 : (1.425:ℝ) ≤ (0.345:ℝ) ^ (-(1/3) : ℝ) := r6_rn (by norm_num) (by norm_num) 3 1 three_ne_zero (by norm_num) (by norm_num)
  have tg1 := r6_tanp (j := (1/3)) q0 (show (0:ℝ) < 0.345 by norm_num) (by norm_num) c1
    (by rw [sub_nonneg, mul_div_assoc', div_le_iff₀ (by norm_num)]; linarith only [h1])
  have d0 := r6_crd (q := q) (q0 := 0.32) (q1 := 0.46) (p := (1/2)) (h0 := 0.565) (h1 := 0.678)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) h0 h1
    (r6_rp (by norm_num) (by norm_num) 2 1 two_ne_zero (by norm_num) (by norm_num))
    (r6_rp (by norm_num) (by norm_num) 2 1 two_ne_zero (by norm_num) (by norm_num))
  have d1 := r6_crd (q := q) (q0 := 0.32) (q1 := 0.46) (p := (2/3)) (h0 := 0.467) (h1 := 0.595)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) h0 h1
    (r6_rp (by norm_num) (by norm_num) 3 2 three_ne_zero (by norm_num) (by norm_num))
    (r6_rp (by norm_num) (by norm_num) 3 2 three_ne_zero (by norm_num) (by norm_num))
  have e0 : q * q ^ (-(1/2) : ℝ) = q ^ (1/2 : ℝ) := by
    conv_lhs => arg 1; rw [← rpow_one q]
    rw [← rpow_add q0]; norm_num
  have e1 : q * q ^ (-(1/3) : ℝ) = q ^ (2/3 : ℝ) := by
    conv_lhs => arg 1; rw [← rpow_one q]
    rw [← rpow_add q0]; norm_num
  rw [e0, e1]
  refine ⟨?_, ?_, d0, d1⟩
  · refine le_trans ?_ tg0; ring_nf; linarith only [h0, h1]
  · refine le_trans ?_ tg1; ring_nf; linarith only [h0, h1]
lemma r6_fin000 {q w θ : ℝ} (h0 : 0 ≤ q) (h1 : q ≤ 0.2) (w0 : 0 ≤ w) (w1 : w ≤ 1) (t0 : 0 ≤ θ) (t1 : θ ≤ 1) :
    0 < -0.255 + 0.9 / 3 - 0.633 * q * 0.9 - 0.9 ^ 2 * q / (4 * 0.71)
      + θ / 6 * (0.3 + 1.2 * 0.2 - (0.8 + 0.604 * q) * 0.9 - 0.067 * max 0 (0.9 - 0.2))
      + ((1 - θ) * (0.763 * (3.15 + (2.21 - 3.15) * ((q - 0) / (0.2 - 0))) * w + 0 * (0 + (0.447 - 0) * ((q - 0) / (0.2 - 0))) * (0.2407 + 1.055 * w) * w + 0.378 * q + 0.441 * q * (1 - w) ^ 2)
        + θ * (0.721 * (2.4 + (1.69 - 2.4) * ((q - 0) / (0.2 - 0))) * w + 0 * (0 + (0.341 - 0) * ((q - 0) / (0.2 - 0))) * (0.2407 + 1.055 * w) * w + 0.477 * q + 0.784 * q * (1 - w) ^ 2))
      + 0.2 * (q * (0.2407 + 1.055 * w)) - (0.75 + 0.2) * w := by
  have c00 : 0 < -0.255 + 0.9 / 3 - 0.633 * 0 * 0.9 - 0.9 ^ 2 * 0 / (4 * 0.71) + (0.763 * 3.15 * w + 0 * 0 * (0.2407 + 1.055 * w) * w + 0.378 * 0 + 0.441 * 0 * (1 - w) ^ 2) + 0.2 * (0 * (0.2407 + 1.055 * w)) - (0.75 + 0.2) * w := by
    have h := r6_lin (I := ((-0.255 + 0.9 / 3 - 0.633 * 0 * 0.9 - 0.9 ^ 2 * 0 / (4 * 0.71)) + 0 * (0.2407 * 0.2 + 0.378 + 0.441))) (J := (0.763 * 3.15 + 0.2407 * 0 * 0 - (0.75 + 0.2) + 0 * (1.055 * 0.2 - 2 * 0.441))) (K := (1.055 * 0 * 0 + 0 * 0.441)) (w := w)
      (by norm_num) (by norm_num) (by norm_num) w0 w1
    refine lt_of_lt_of_le h (le_of_eq ?_)
    ring
  have c01 : 0 < -0.255 + 0.9 / 3 - 0.633 * 0.2 * 0.9 - 0.9 ^ 2 * 0.2 / (4 * 0.71) + (0.763 * 2.21 * w + 0 * 0.447 * (0.2407 + 1.055 * w) * w + 0.378 * 0.2 + 0.441 * 0.2 * (1 - w) ^ 2) + 0.2 * (0.2 * (0.2407 + 1.055 * w)) - (0.75 + 0.2) * w := by
    have h := r6_lin (I := ((-0.255 + 0.9 / 3 - 0.633 * 0.2 * 0.9 - 0.9 ^ 2 * 0.2 / (4 * 0.71)) + 0.2 * (0.2407 * 0.2 + 0.378 + 0.441))) (J := (0.763 * 2.21 + 0.2407 * 0 * 0.447 - (0.75 + 0.2) + 0.2 * (1.055 * 0.2 - 2 * 0.441))) (K := (1.055 * 0 * 0.447 + 0.2 * 0.441)) (w := w)
      (by norm_num) (by norm_num) (by norm_num) w0 w1
    refine lt_of_lt_of_le h (le_of_eq ?_)
    ring
  have c10 : 0 < -0.255 + 0.9 / 3 - 0.633 * 0 * 0.9 - 0.9 ^ 2 * 0 / (4 * 0.71) + 1 / 6 * (0.3 + 1.2 * 0.2 - (0.8 + 0.604 * 0) * 0.9 - 0.067 * max 0 (0.9 - 0.2)) + (0.721 * 2.4 * w + 0 * 0 * (0.2407 + 1.055 * w) * w + 0.477 * 0 + 0.784 * 0 * (1 - w) ^ 2) + 0.2 * (0 * (0.2407 + 1.055 * w)) - (0.75 + 0.2) * w := by
    rw [max_eq_right (show (0:ℝ) ≤ 0.9 - 0.2 by norm_num)]
    have h := r6_lin (I := ((-0.255 + 0.9 / 3 - 0.633 * 0 * 0.9 - 0.9 ^ 2 * 0 / (4 * 0.71) + 1 / 6 * (0.3 + 1.2 * 0.2 - (0.8 + 0.604 * 0) * 0.9 - 0.067 * (0.9 - 0.2))) + 0 * (0.2407 * 0.2 + 0.477 + 0.784))) (J := (0.721 * 2.4 + 0.2407 * 0 * 0 - (0.75 + 0.2) + 0 * (1.055 * 0.2 - 2 * 0.784))) (K := (1.055 * 0 * 0 + 0 * 0.784)) (w := w)
      (by norm_num) (by norm_num) (by norm_num) w0 w1
    refine lt_of_lt_of_le h (le_of_eq ?_)
    ring
  have c11 : 0 < -0.255 + 0.9 / 3 - 0.633 * 0.2 * 0.9 - 0.9 ^ 2 * 0.2 / (4 * 0.71) + 1 / 6 * (0.3 + 1.2 * 0.2 - (0.8 + 0.604 * 0.2) * 0.9 - 0.067 * max 0 (0.9 - 0.2)) + (0.721 * 1.69 * w + 0 * 0.341 * (0.2407 + 1.055 * w) * w + 0.477 * 0.2 + 0.784 * 0.2 * (1 - w) ^ 2) + 0.2 * (0.2 * (0.2407 + 1.055 * w)) - (0.75 + 0.2) * w := by
    rw [max_eq_right (show (0:ℝ) ≤ 0.9 - 0.2 by norm_num)]
    have h := r6_quad (I := ((-0.255 + 0.9 / 3 - 0.633 * 0.2 * 0.9 - 0.9 ^ 2 * 0.2 / (4 * 0.71) + 1 / 6 * (0.3 + 1.2 * 0.2 - (0.8 + 0.604 * 0.2) * 0.9 - 0.067 * (0.9 - 0.2))) + 0.2 * (0.2407 * 0.2 + 0.477 + 0.784))) (J := (0.721 * 1.69 + 0.2407 * 0 * 0.341 - (0.75 + 0.2) + 0.2 * (1.055 * 0.2 - 2 * 0.784))) (K := (1.055 * 0 * 0.341 + 0.2 * 0.784)) (w := w)
      (by norm_num) (by norm_num) (by norm_num)
    refine lt_of_lt_of_le h (le_of_eq ?_)
    ring
  obtain ⟨r, hr⟩ : ∃ r, r = (q - 0) / (0.2 - 0) := ⟨_, rfl⟩
  have r0 : 0 ≤ r := by rw [hr]; exact div_nonneg (by linarith) (by norm_num)
  have r1 : r ≤ 1 := by rw [hr, div_le_one (by norm_num)]; linarith
  have eq : q = 0 + (0.2 - 0) * r := by rw [hr]; ring
  have h := r6_mix t0 t1 (r6_mix r0 r1 c00 c01) (r6_mix r0 r1 c10 c11)
  refine lt_of_lt_of_le h (le_of_eq ?_)
  rw [← hr, max_eq_right (show (0:ℝ) ≤ 0.9 - 0.2 by norm_num), eq]
  ring
lemma r6_fin001 {q w θ : ℝ} (h0 : 0 ≤ q) (h1 : q ≤ 0.2) (w0 : 0 ≤ w) (w1 : w ≤ 1) (t0 : 0 ≤ θ) (t1 : θ ≤ 1) :
    0 < -0.255 + 0.9 / 3 - 0.633 * q * 0.9 - 0.9 ^ 2 * q / (4 * 0.59)
      + θ / 6 * (0.3 + 1.2 * 0.2 - (0.8 + 0.604 * q) * 0.9 - 0.067 * max 0 (0.9 - 0.2))
      + ((1 - θ) * (0.807 * (3.15 + (2.21 - 3.15) * ((q - 0) / (0.2 - 0))) * w + 0.435 * (0 + (0.447 - 0) * ((q - 0) / (0.2 - 0))) * (0.2407 + 1.055 * w) * w + 0 * q + 0.96 * q * (1 - w) ^ 2)
        + θ * (0.747 * (2.4 + (1.69 - 2.4) * ((q - 0) / (0.2 - 0))) * w + 0.577 * (0 + (0.341 - 0) * ((q - 0) / (0.2 - 0))) * (0.2407 + 1.055 * w) * w + 0 * q + 1.7 * q * (1 - w) ^ 2))
      + 0.2 * (q * (0.2407 + 1.055 * w)) - (0.75 + 0.2) * w := by
  have c00 : 0 < -0.255 + 0.9 / 3 - 0.633 * 0 * 0.9 - 0.9 ^ 2 * 0 / (4 * 0.59) + (0.807 * 3.15 * w + 0.435 * 0 * (0.2407 + 1.055 * w) * w + 0 * 0 + 0.96 * 0 * (1 - w) ^ 2) + 0.2 * (0 * (0.2407 + 1.055 * w)) - (0.75 + 0.2) * w := by
    have h := r6_lin (I := ((-0.255 + 0.9 / 3 - 0.633 * 0 * 0.9 - 0.9 ^ 2 * 0 / (4 * 0.59)) + 0 * (0.2407 * 0.2 + 0 + 0.96))) (J := (0.807 * 3.15 + 0.2407 * 0.435 * 0 - (0.75 + 0.2) + 0 * (1.055 * 0.2 - 2 * 0.96))) (K := (1.055 * 0.435 * 0 + 0 * 0.96)) (w := w)
      (by norm_num) (by norm_num) (by norm_num) w0 w1
    refine lt_of_lt_of_le h (le_of_eq ?_)
    ring
  have c01 : 0 < -0.255 + 0.9 / 3 - 0.633 * 0.2 * 0.9 - 0.9 ^ 2 * 0.2 / (4 * 0.59) + (0.807 * 2.21 * w + 0.435 * 0.447 * (0.2407 + 1.055 * w) * w + 0 * 0.2 + 0.96 * 0.2 * (1 - w) ^ 2) + 0.2 * (0.2 * (0.2407 + 1.055 * w)) - (0.75 + 0.2) * w := by
    have h := r6_lin (I := ((-0.255 + 0.9 / 3 - 0.633 * 0.2 * 0.9 - 0.9 ^ 2 * 0.2 / (4 * 0.59)) + 0.2 * (0.2407 * 0.2 + 0 + 0.96))) (J := (0.807 * 2.21 + 0.2407 * 0.435 * 0.447 - (0.75 + 0.2) + 0.2 * (1.055 * 0.2 - 2 * 0.96))) (K := (1.055 * 0.435 * 0.447 + 0.2 * 0.96)) (w := w)
      (by norm_num) (by norm_num) (by norm_num) w0 w1
    refine lt_of_lt_of_le h (le_of_eq ?_)
    ring
  have c10 : 0 < -0.255 + 0.9 / 3 - 0.633 * 0 * 0.9 - 0.9 ^ 2 * 0 / (4 * 0.59) + 1 / 6 * (0.3 + 1.2 * 0.2 - (0.8 + 0.604 * 0) * 0.9 - 0.067 * max 0 (0.9 - 0.2)) + (0.747 * 2.4 * w + 0.577 * 0 * (0.2407 + 1.055 * w) * w + 0 * 0 + 1.7 * 0 * (1 - w) ^ 2) + 0.2 * (0 * (0.2407 + 1.055 * w)) - (0.75 + 0.2) * w := by
    rw [max_eq_right (show (0:ℝ) ≤ 0.9 - 0.2 by norm_num)]
    have h := r6_lin (I := ((-0.255 + 0.9 / 3 - 0.633 * 0 * 0.9 - 0.9 ^ 2 * 0 / (4 * 0.59) + 1 / 6 * (0.3 + 1.2 * 0.2 - (0.8 + 0.604 * 0) * 0.9 - 0.067 * (0.9 - 0.2))) + 0 * (0.2407 * 0.2 + 0 + 1.7))) (J := (0.747 * 2.4 + 0.2407 * 0.577 * 0 - (0.75 + 0.2) + 0 * (1.055 * 0.2 - 2 * 1.7))) (K := (1.055 * 0.577 * 0 + 0 * 1.7)) (w := w)
      (by norm_num) (by norm_num) (by norm_num) w0 w1
    refine lt_of_lt_of_le h (le_of_eq ?_)
    ring
  have c11 : 0 < -0.255 + 0.9 / 3 - 0.633 * 0.2 * 0.9 - 0.9 ^ 2 * 0.2 / (4 * 0.59) + 1 / 6 * (0.3 + 1.2 * 0.2 - (0.8 + 0.604 * 0.2) * 0.9 - 0.067 * max 0 (0.9 - 0.2)) + (0.747 * 1.69 * w + 0.577 * 0.341 * (0.2407 + 1.055 * w) * w + 0 * 0.2 + 1.7 * 0.2 * (1 - w) ^ 2) + 0.2 * (0.2 * (0.2407 + 1.055 * w)) - (0.75 + 0.2) * w := by
    rw [max_eq_right (show (0:ℝ) ≤ 0.9 - 0.2 by norm_num)]
    have h := r6_quad (I := ((-0.255 + 0.9 / 3 - 0.633 * 0.2 * 0.9 - 0.9 ^ 2 * 0.2 / (4 * 0.59) + 1 / 6 * (0.3 + 1.2 * 0.2 - (0.8 + 0.604 * 0.2) * 0.9 - 0.067 * (0.9 - 0.2))) + 0.2 * (0.2407 * 0.2 + 0 + 1.7))) (J := (0.747 * 1.69 + 0.2407 * 0.577 * 0.341 - (0.75 + 0.2) + 0.2 * (1.055 * 0.2 - 2 * 1.7))) (K := (1.055 * 0.577 * 0.341 + 0.2 * 1.7)) (w := w)
      (by norm_num) (by norm_num) (by norm_num)
    refine lt_of_lt_of_le h (le_of_eq ?_)
    ring
  obtain ⟨r, hr⟩ : ∃ r, r = (q - 0) / (0.2 - 0) := ⟨_, rfl⟩
  have r0 : 0 ≤ r := by rw [hr]; exact div_nonneg (by linarith) (by norm_num)
  have r1 : r ≤ 1 := by rw [hr, div_le_one (by norm_num)]; linarith
  have eq : q = 0 + (0.2 - 0) * r := by rw [hr]; ring
  have h := r6_mix t0 t1 (r6_mix r0 r1 c00 c01) (r6_mix r0 r1 c10 c11)
  refine lt_of_lt_of_le h (le_of_eq ?_)
  rw [← hr, max_eq_right (show (0:ℝ) ≤ 0.9 - 0.2 by norm_num), eq]
  ring
lemma r6_fin002 {q w θ : ℝ} (h0 : 0 ≤ q) (h1 : q ≤ 0.2) (w0 : 0 ≤ w) (w1 : w ≤ 1) (t0 : 0 ≤ θ) (t1 : θ ≤ 1) :
    0 < -0.255 + 0.9 / 3 - 0.633 * q * 0.9 - 0.9 ^ 2 * q / (4 * 0.49)
      + θ / 6 * (0.3 + 1.2 * 0.2 - (0.8 + 0.604 * q) * 0.9 - 0.067 * max 0 (0.9 - 0.2))
      + ((1 - θ) * (0.728 * (3.15 + (2.21 - 3.15) * ((q - 0) / (0.2 - 0))) * w + 0.8 * (0 + (0.447 - 0) * ((q - 0) / (0.2 - 0))) * (0.2407 + 1.055 * w) * w + 0 * q + 1.33 * q * (1 - w) ^ 2)
        + θ * (0.667 * (2.4 + (1.69 - 2.4) * ((q - 0) / (0.2 - 0))) * w + 1.06 * (0 + (0.341 - 0) * ((q - 0) / (0.2 - 0))) * (0.2407 + 1.055 * w) * w + 0 * q + 2.4 * q * (1 - w) ^ 2))
      + 0.2 * (q * (0.2407 + 1.055 * w)) - (0.75 + 0.2) * w := by
  have c00 : 0 < -0.255 + 0.9 / 3 - 0.633 * 0 * 0.9 - 0.9 ^ 2 * 0 / (4 * 0.49) + (0.728 * 3.15 * w + 0.8 * 0 * (0.2407 + 1.055 * w) * w + 0 * 0 + 1.33 * 0 * (1 - w) ^ 2) + 0.2 * (0 * (0.2407 + 1.055 * w)) - (0.75 + 0.2) * w := by
    have h := r6_lin (I := ((-0.255 + 0.9 / 3 - 0.633 * 0 * 0.9 - 0.9 ^ 2 * 0 / (4 * 0.49)) + 0 * (0.2407 * 0.2 + 0 + 1.33))) (J := (0.728 * 3.15 + 0.2407 * 0.8 * 0 - (0.75 + 0.2) + 0 * (1.055 * 0.2 - 2 * 1.33))) (K := (1.055 * 0.8 * 0 + 0 * 1.33)) (w := w)
      (by norm_num) (by norm_num) (by norm_num) w0 w1
    refine lt_of_lt_of_le h (le_of_eq ?_)
    ring
  have c01 : 0 < -0.255 + 0.9 / 3 - 0.633 * 0.2 * 0.9 - 0.9 ^ 2 * 0.2 / (4 * 0.49) + (0.728 * 2.21 * w + 0.8 * 0.447 * (0.2407 + 1.055 * w) * w + 0 * 0.2 + 1.33 * 0.2 * (1 - w) ^ 2) + 0.2 * (0.2 * (0.2407 + 1.055 * w)) - (0.75 + 0.2) * w := by
    have h := r6_lin (I := ((-0.255 + 0.9 / 3 - 0.633 * 0.2 * 0.9 - 0.9 ^ 2 * 0.2 / (4 * 0.49)) + 0.2 * (0.2407 * 0.2 + 0 + 1.33))) (J := (0.728 * 2.21 + 0.2407 * 0.8 * 0.447 - (0.75 + 0.2) + 0.2 * (1.055 * 0.2 - 2 * 1.33))) (K := (1.055 * 0.8 * 0.447 + 0.2 * 1.33)) (w := w)
      (by norm_num) (by norm_num) (by norm_num) w0 w1
    refine lt_of_lt_of_le h (le_of_eq ?_)
    ring
  have c10 : 0 < -0.255 + 0.9 / 3 - 0.633 * 0 * 0.9 - 0.9 ^ 2 * 0 / (4 * 0.49) + 1 / 6 * (0.3 + 1.2 * 0.2 - (0.8 + 0.604 * 0) * 0.9 - 0.067 * max 0 (0.9 - 0.2)) + (0.667 * 2.4 * w + 1.06 * 0 * (0.2407 + 1.055 * w) * w + 0 * 0 + 2.4 * 0 * (1 - w) ^ 2) + 0.2 * (0 * (0.2407 + 1.055 * w)) - (0.75 + 0.2) * w := by
    rw [max_eq_right (show (0:ℝ) ≤ 0.9 - 0.2 by norm_num)]
    have h := r6_lin (I := ((-0.255 + 0.9 / 3 - 0.633 * 0 * 0.9 - 0.9 ^ 2 * 0 / (4 * 0.49) + 1 / 6 * (0.3 + 1.2 * 0.2 - (0.8 + 0.604 * 0) * 0.9 - 0.067 * (0.9 - 0.2))) + 0 * (0.2407 * 0.2 + 0 + 2.4))) (J := (0.667 * 2.4 + 0.2407 * 1.06 * 0 - (0.75 + 0.2) + 0 * (1.055 * 0.2 - 2 * 2.4))) (K := (1.055 * 1.06 * 0 + 0 * 2.4)) (w := w)
      (by norm_num) (by norm_num) (by norm_num) w0 w1
    refine lt_of_lt_of_le h (le_of_eq ?_)
    ring
  have c11 : 0 < -0.255 + 0.9 / 3 - 0.633 * 0.2 * 0.9 - 0.9 ^ 2 * 0.2 / (4 * 0.49) + 1 / 6 * (0.3 + 1.2 * 0.2 - (0.8 + 0.604 * 0.2) * 0.9 - 0.067 * max 0 (0.9 - 0.2)) + (0.667 * 1.69 * w + 1.06 * 0.341 * (0.2407 + 1.055 * w) * w + 0 * 0.2 + 2.4 * 0.2 * (1 - w) ^ 2) + 0.2 * (0.2 * (0.2407 + 1.055 * w)) - (0.75 + 0.2) * w := by
    rw [max_eq_right (show (0:ℝ) ≤ 0.9 - 0.2 by norm_num)]
    have h := r6_quad (I := ((-0.255 + 0.9 / 3 - 0.633 * 0.2 * 0.9 - 0.9 ^ 2 * 0.2 / (4 * 0.49) + 1 / 6 * (0.3 + 1.2 * 0.2 - (0.8 + 0.604 * 0.2) * 0.9 - 0.067 * (0.9 - 0.2))) + 0.2 * (0.2407 * 0.2 + 0 + 2.4))) (J := (0.667 * 1.69 + 0.2407 * 1.06 * 0.341 - (0.75 + 0.2) + 0.2 * (1.055 * 0.2 - 2 * 2.4))) (K := (1.055 * 1.06 * 0.341 + 0.2 * 2.4)) (w := w)
      (by norm_num) (by norm_num) (by norm_num)
    refine lt_of_lt_of_le h (le_of_eq ?_)
    ring
  obtain ⟨r, hr⟩ : ∃ r, r = (q - 0) / (0.2 - 0) := ⟨_, rfl⟩
  have r0 : 0 ≤ r := by rw [hr]; exact div_nonneg (by linarith) (by norm_num)
  have r1 : r ≤ 1 := by rw [hr, div_le_one (by norm_num)]; linarith
  have eq : q = 0 + (0.2 - 0) * r := by rw [hr]; ring
  have h := r6_mix t0 t1 (r6_mix r0 r1 c00 c01) (r6_mix r0 r1 c10 c11)
  refine lt_of_lt_of_le h (le_of_eq ?_)
  rw [← hr, max_eq_right (show (0:ℝ) ≤ 0.9 - 0.2 by norm_num), eq]
  ring
lemma r6_fin010 {q w θ : ℝ} (h0 : 0 ≤ q) (h1 : q ≤ 0.2) (w0 : 0 ≤ w) (w1 : w ≤ 1) (t0 : 0 ≤ θ) (t1 : θ ≤ 1) :
    0 < -0.255 + 0.78 / 3 - 0.633 * q * 0.78 - 0.78 ^ 2 * q / (4 * 0.63)
      + θ / 6 * (0.3 + 1.2 * 0.97 - (0.8 + 0.604 * q) * 0.78 - 0.067 * max 0 (0.78 - 0.97))
      + ((1 - θ) * (1.0246 * (3.15 + (2.21 - 3.15) * ((q - 0) / (0.2 - 0))) * w + 0 * (0 + (0.447 - 0) * ((q - 0) / (0.2 - 0))) * (0.2407 + 1.055 * w) * w + 0.0756 * q + 0.5922 * q * (1 - w) ^ 2)
        + θ * (0.9682 * (2.4 + (1.69 - 2.4) * ((q - 0) / (0.2 - 0))) * w + 0 * (0 + (0.341 - 0) * ((q - 0) / (0.2 - 0))) * (0.2407 + 1.055 * w) * w + 0.0954 * q + 1.0528 * q * (1 - w) ^ 2))
      + 0.97 * (q * (0.2407 + 1.055 * w)) - (0.75 + 0.97) * w := by
  have c00 : 0 < -0.255 + 0.78 / 3 - 0.633 * 0 * 0.78 - 0.78 ^ 2 * 0 / (4 * 0.63) + (1.0246 * 3.15 * w + 0 * 0 * (0.2407 + 1.055 * w) * w + 0.0756 * 0 + 0.5922 * 0 * (1 - w) ^ 2) + 0.97 * (0 * (0.2407 + 1.055 * w)) - (0.75 + 0.97) * w := by
    have h := r6_lin (I := ((-0.255 + 0.78 / 3 - 0.633 * 0 * 0.78 - 0.78 ^ 2 * 0 / (4 * 0.63)) + 0 * (0.2407 * 0.97 + 0.0756 + 0.5922))) (J := (1.0246 * 3.15 + 0.2407 * 0 * 0 - (0.75 + 0.97) + 0 * (1.055 * 0.97 - 2 * 0.5922))) (K := (1.055 * 0 * 0 + 0 * 0.5922)) (w := w)
      (by norm_num) (by norm_num) (by norm_num) w0 w1
    refine lt_of_lt_of_le h (le_of_eq ?_)
    ring
  have c01 : 0 < -0.255 + 0.78 / 3 - 0.633 * 0.2 * 0.78 - 0.78 ^ 2 * 0.2 / (4 * 0.63) + (1.0246 * 2.21 * w + 0 * 0.447 * (0.2407 + 1.055 * w) * w + 0.0756 * 0.2 + 0.5922 * 0.2 * (1 - w) ^ 2) + 0.97 * (0.2 * (0.2407 + 1.055 * w)) - (0.75 + 0.97) * w := by
    have h := r6_lin (I := ((-0.255 + 0.78 / 3 - 0.633 * 0.2 * 0.78 - 0.78 ^ 2 * 0.2 / (4 * 0.63)) + 0.2 * (0.2407 * 0.97 + 0.0756 + 0.5922))) (J := (1.0246 * 2.21 + 0.2407 * 0 * 0.447 - (0.75 + 0.97) + 0.2 * (1.055 * 0.97 - 2 * 0.5922))) (K := (1.055 * 0 * 0.447 + 0.2 * 0.5922)) (w := w)
      (by norm_num) (by norm_num) (by norm_num) w0 w1
    refine lt_of_lt_of_le h (le_of_eq ?_)
    ring
  have c10 : 0 < -0.255 + 0.78 / 3 - 0.633 * 0 * 0.78 - 0.78 ^ 2 * 0 / (4 * 0.63) + 1 / 6 * (0.3 + 1.2 * 0.97 - (0.8 + 0.604 * 0) * 0.78 - 0.067 * max 0 (0.78 - 0.97)) + (0.9682 * 2.4 * w + 0 * 0 * (0.2407 + 1.055 * w) * w + 0.0954 * 0 + 1.0528 * 0 * (1 - w) ^ 2) + 0.97 * (0 * (0.2407 + 1.055 * w)) - (0.75 + 0.97) * w := by
    rw [max_eq_left (show (0.78:ℝ) - 0.97 ≤ 0 by norm_num)]
    have h := r6_lin (I := ((-0.255 + 0.78 / 3 - 0.633 * 0 * 0.78 - 0.78 ^ 2 * 0 / (4 * 0.63) + 1 / 6 * (0.3 + 1.2 * 0.97 - (0.8 + 0.604 * 0) * 0.78 - 0.067 * 0)) + 0 * (0.2407 * 0.97 + 0.0954 + 1.0528))) (J := (0.9682 * 2.4 + 0.2407 * 0 * 0 - (0.75 + 0.97) + 0 * (1.055 * 0.97 - 2 * 1.0528))) (K := (1.055 * 0 * 0 + 0 * 1.0528)) (w := w)
      (by norm_num) (by norm_num) (by norm_num) w0 w1
    refine lt_of_lt_of_le h (le_of_eq ?_)
    ring
  have c11 : 0 < -0.255 + 0.78 / 3 - 0.633 * 0.2 * 0.78 - 0.78 ^ 2 * 0.2 / (4 * 0.63) + 1 / 6 * (0.3 + 1.2 * 0.97 - (0.8 + 0.604 * 0.2) * 0.78 - 0.067 * max 0 (0.78 - 0.97)) + (0.9682 * 1.69 * w + 0 * 0.341 * (0.2407 + 1.055 * w) * w + 0.0954 * 0.2 + 1.0528 * 0.2 * (1 - w) ^ 2) + 0.97 * (0.2 * (0.2407 + 1.055 * w)) - (0.75 + 0.97) * w := by
    rw [max_eq_left (show (0.78:ℝ) - 0.97 ≤ 0 by norm_num)]
    have h := r6_quad (I := ((-0.255 + 0.78 / 3 - 0.633 * 0.2 * 0.78 - 0.78 ^ 2 * 0.2 / (4 * 0.63) + 1 / 6 * (0.3 + 1.2 * 0.97 - (0.8 + 0.604 * 0.2) * 0.78 - 0.067 * 0)) + 0.2 * (0.2407 * 0.97 + 0.0954 + 1.0528))) (J := (0.9682 * 1.69 + 0.2407 * 0 * 0.341 - (0.75 + 0.97) + 0.2 * (1.055 * 0.97 - 2 * 1.0528))) (K := (1.055 * 0 * 0.341 + 0.2 * 1.0528)) (w := w)
      (by norm_num) (by norm_num) (by norm_num)
    refine lt_of_lt_of_le h (le_of_eq ?_)
    ring
  obtain ⟨r, hr⟩ : ∃ r, r = (q - 0) / (0.2 - 0) := ⟨_, rfl⟩
  have r0 : 0 ≤ r := by rw [hr]; exact div_nonneg (by linarith) (by norm_num)
  have r1 : r ≤ 1 := by rw [hr, div_le_one (by norm_num)]; linarith
  have eq : q = 0 + (0.2 - 0) * r := by rw [hr]; ring
  have h := r6_mix t0 t1 (r6_mix r0 r1 c00 c01) (r6_mix r0 r1 c10 c11)
  refine lt_of_lt_of_le h (le_of_eq ?_)
  rw [← hr, max_eq_left (show (0.78:ℝ) - 0.97 ≤ 0 by norm_num), eq]
  ring
lemma r6_fin011 {q w θ : ℝ} (h0 : 0 ≤ q) (h1 : q ≤ 0.2) (w0 : 0 ≤ w) (w1 : w ≤ 1) (t0 : 0 ≤ θ) (t1 : θ ≤ 1) :
    0 < -0.255 + 0.78 / 3 - 0.633 * q * 0.78 - 0.78 ^ 2 * q / (4 * 0.514)
      + θ / 6 * (0.3 + 1.2 * 0.97 - (0.8 + 0.604 * q) * 0.78 - 0.067 * max 0 (0.78 - 0.97))
      + ((1 - θ) * (0.807 * (3.15 + (2.21 - 3.15) * ((q - 0) / (0.2 - 0))) * w + 0.435 * (0 + (0.447 - 0) * ((q - 0) / (0.2 - 0))) * (0.2407 + 1.055 * w) * w + 0 * q + 0.96 * q * (1 - w) ^ 2)
        + θ * (0.747 * (2.4 + (1.69 - 2.4) * ((q - 0) / (0.2 - 0))) * w + 0.577 * (0 + (0.341 - 0) * ((q - 0) / (0.2 - 0))) * (0.2407 + 1.055 * w) * w + 0 * q + 1.7 * q * (1 - w) ^ 2))
      + 0.97 * (q * (0.2407 + 1.055 * w)) - (0.75 + 0.97) * w := by
  have c00 : 0 < -0.255 + 0.78 / 3 - 0.633 * 0 * 0.78 - 0.78 ^ 2 * 0 / (4 * 0.514) + (0.807 * 3.15 * w + 0.435 * 0 * (0.2407 + 1.055 * w) * w + 0 * 0 + 0.96 * 0 * (1 - w) ^ 2) + 0.97 * (0 * (0.2407 + 1.055 * w)) - (0.75 + 0.97) * w := by
    have h := r6_lin (I := ((-0.255 + 0.78 / 3 - 0.633 * 0 * 0.78 - 0.78 ^ 2 * 0 / (4 * 0.514)) + 0 * (0.2407 * 0.97 + 0 + 0.96))) (J := (0.807 * 3.15 + 0.2407 * 0.435 * 0 - (0.75 + 0.97) + 0 * (1.055 * 0.97 - 2 * 0.96))) (K := (1.055 * 0.435 * 0 + 0 * 0.96)) (w := w)
      (by norm_num) (by norm_num) (by norm_num) w0 w1
    refine lt_of_lt_of_le h (le_of_eq ?_)
    ring
  have c01 : 0 < -0.255 + 0.78 / 3 - 0.633 * 0.2 * 0.78 - 0.78 ^ 2 * 0.2 / (4 * 0.514) + (0.807 * 2.21 * w + 0.435 * 0.447 * (0.2407 + 1.055 * w) * w + 0 * 0.2 + 0.96 * 0.2 * (1 - w) ^ 2) + 0.97 * (0.2 * (0.2407 + 1.055 * w)) - (0.75 + 0.97) * w := by
    have h := r6_quad (I := ((-0.255 + 0.78 / 3 - 0.633 * 0.2 * 0.78 - 0.78 ^ 2 * 0.2 / (4 * 0.514)) + 0.2 * (0.2407 * 0.97 + 0 + 0.96))) (J := (0.807 * 2.21 + 0.2407 * 0.435 * 0.447 - (0.75 + 0.97) + 0.2 * (1.055 * 0.97 - 2 * 0.96))) (K := (1.055 * 0.435 * 0.447 + 0.2 * 0.96)) (w := w)
      (by norm_num) (by norm_num) (by norm_num)
    refine lt_of_lt_of_le h (le_of_eq ?_)
    ring
  have c10 : 0 < -0.255 + 0.78 / 3 - 0.633 * 0 * 0.78 - 0.78 ^ 2 * 0 / (4 * 0.514) + 1 / 6 * (0.3 + 1.2 * 0.97 - (0.8 + 0.604 * 0) * 0.78 - 0.067 * max 0 (0.78 - 0.97)) + (0.747 * 2.4 * w + 0.577 * 0 * (0.2407 + 1.055 * w) * w + 0 * 0 + 1.7 * 0 * (1 - w) ^ 2) + 0.97 * (0 * (0.2407 + 1.055 * w)) - (0.75 + 0.97) * w := by
    rw [max_eq_left (show (0.78:ℝ) - 0.97 ≤ 0 by norm_num)]
    have h := r6_lin (I := ((-0.255 + 0.78 / 3 - 0.633 * 0 * 0.78 - 0.78 ^ 2 * 0 / (4 * 0.514) + 1 / 6 * (0.3 + 1.2 * 0.97 - (0.8 + 0.604 * 0) * 0.78 - 0.067 * 0)) + 0 * (0.2407 * 0.97 + 0 + 1.7))) (J := (0.747 * 2.4 + 0.2407 * 0.577 * 0 - (0.75 + 0.97) + 0 * (1.055 * 0.97 - 2 * 1.7))) (K := (1.055 * 0.577 * 0 + 0 * 1.7)) (w := w)
      (by norm_num) (by norm_num) (by norm_num) w0 w1
    refine lt_of_lt_of_le h (le_of_eq ?_)
    ring
  have c11 : 0 < -0.255 + 0.78 / 3 - 0.633 * 0.2 * 0.78 - 0.78 ^ 2 * 0.2 / (4 * 0.514) + 1 / 6 * (0.3 + 1.2 * 0.97 - (0.8 + 0.604 * 0.2) * 0.78 - 0.067 * max 0 (0.78 - 0.97)) + (0.747 * 1.69 * w + 0.577 * 0.341 * (0.2407 + 1.055 * w) * w + 0 * 0.2 + 1.7 * 0.2 * (1 - w) ^ 2) + 0.97 * (0.2 * (0.2407 + 1.055 * w)) - (0.75 + 0.97) * w := by
    rw [max_eq_left (show (0.78:ℝ) - 0.97 ≤ 0 by norm_num)]
    have h := r6_quad (I := ((-0.255 + 0.78 / 3 - 0.633 * 0.2 * 0.78 - 0.78 ^ 2 * 0.2 / (4 * 0.514) + 1 / 6 * (0.3 + 1.2 * 0.97 - (0.8 + 0.604 * 0.2) * 0.78 - 0.067 * 0)) + 0.2 * (0.2407 * 0.97 + 0 + 1.7))) (J := (0.747 * 1.69 + 0.2407 * 0.577 * 0.341 - (0.75 + 0.97) + 0.2 * (1.055 * 0.97 - 2 * 1.7))) (K := (1.055 * 0.577 * 0.341 + 0.2 * 1.7)) (w := w)
      (by norm_num) (by norm_num) (by norm_num)
    refine lt_of_lt_of_le h (le_of_eq ?_)
    ring
  obtain ⟨r, hr⟩ : ∃ r, r = (q - 0) / (0.2 - 0) := ⟨_, rfl⟩
  have r0 : 0 ≤ r := by rw [hr]; exact div_nonneg (by linarith) (by norm_num)
  have r1 : r ≤ 1 := by rw [hr, div_le_one (by norm_num)]; linarith
  have eq : q = 0 + (0.2 - 0) * r := by rw [hr]; ring
  have h := r6_mix t0 t1 (r6_mix r0 r1 c00 c01) (r6_mix r0 r1 c10 c11)
  refine lt_of_lt_of_le h (le_of_eq ?_)
  rw [← hr, max_eq_left (show (0.78:ℝ) - 0.97 ≤ 0 by norm_num), eq]
  ring
lemma r6_fin012 {q w θ : ℝ} (h0 : 0 ≤ q) (h1 : q ≤ 0.2) (w0 : 0 ≤ w) (w1 : w ≤ 1) (t0 : 0 ≤ θ) (t1 : θ ≤ 1) :
    0 < -0.255 + 0.78 / 3 - 0.633 * q * 0.78 - 0.78 ^ 2 * q / (4 * 0.41)
      + θ / 6 * (0.3 + 1.2 * 0.97 - (0.8 + 0.604 * q) * 0.78 - 0.067 * max 0 (0.78 - 0.97))
      + ((1 - θ) * (0.728 * (3.15 + (2.21 - 3.15) * ((q - 0) / (0.2 - 0))) * w + 0.8 * (0 + (0.447 - 0) * ((q - 0) / (0.2 - 0))) * (0.2407 + 1.055 * w) * w + 0 * q + 1.33 * q * (1 - w) ^ 2)
        + θ * (0.667 * (2.4 + (1.69 - 2.4) * ((q - 0) / (0.2 - 0))) * w + 1.06 * (0 + (0.341 - 0) * ((q - 0) / (0.2 - 0))) * (0.2407 + 1.055 * w) * w + 0 * q + 2.4 * q * (1 - w) ^ 2))
      + 0.97 * (q * (0.2407 + 1.055 * w)) - (0.75 + 0.97) * w := by
  have c00 : 0 < -0.255 + 0.78 / 3 - 0.633 * 0 * 0.78 - 0.78 ^ 2 * 0 / (4 * 0.41) + (0.728 * 3.15 * w + 0.8 * 0 * (0.2407 + 1.055 * w) * w + 0 * 0 + 1.33 * 0 * (1 - w) ^ 2) + 0.97 * (0 * (0.2407 + 1.055 * w)) - (0.75 + 0.97) * w := by
    have h := r6_lin (I := ((-0.255 + 0.78 / 3 - 0.633 * 0 * 0.78 - 0.78 ^ 2 * 0 / (4 * 0.41)) + 0 * (0.2407 * 0.97 + 0 + 1.33))) (J := (0.728 * 3.15 + 0.2407 * 0.8 * 0 - (0.75 + 0.97) + 0 * (1.055 * 0.97 - 2 * 1.33))) (K := (1.055 * 0.8 * 0 + 0 * 1.33)) (w := w)
      (by norm_num) (by norm_num) (by norm_num) w0 w1
    refine lt_of_lt_of_le h (le_of_eq ?_)
    ring
  have c01 : 0 < -0.255 + 0.78 / 3 - 0.633 * 0.2 * 0.78 - 0.78 ^ 2 * 0.2 / (4 * 0.41) + (0.728 * 2.21 * w + 0.8 * 0.447 * (0.2407 + 1.055 * w) * w + 0 * 0.2 + 1.33 * 0.2 * (1 - w) ^ 2) + 0.97 * (0.2 * (0.2407 + 1.055 * w)) - (0.75 + 0.97) * w := by
    have h := r6_quad (I := ((-0.255 + 0.78 / 3 - 0.633 * 0.2 * 0.78 - 0.78 ^ 2 * 0.2 / (4 * 0.41)) + 0.2 * (0.2407 * 0.97 + 0 + 1.33))) (J := (0.728 * 2.21 + 0.2407 * 0.8 * 0.447 - (0.75 + 0.97) + 0.2 * (1.055 * 0.97 - 2 * 1.33))) (K := (1.055 * 0.8 * 0.447 + 0.2 * 1.33)) (w := w)
      (by norm_num) (by norm_num) (by norm_num)
    refine lt_of_lt_of_le h (le_of_eq ?_)
    ring
  have c10 : 0 < -0.255 + 0.78 / 3 - 0.633 * 0 * 0.78 - 0.78 ^ 2 * 0 / (4 * 0.41) + 1 / 6 * (0.3 + 1.2 * 0.97 - (0.8 + 0.604 * 0) * 0.78 - 0.067 * max 0 (0.78 - 0.97)) + (0.667 * 2.4 * w + 1.06 * 0 * (0.2407 + 1.055 * w) * w + 0 * 0 + 2.4 * 0 * (1 - w) ^ 2) + 0.97 * (0 * (0.2407 + 1.055 * w)) - (0.75 + 0.97) * w := by
    rw [max_eq_left (show (0.78:ℝ) - 0.97 ≤ 0 by norm_num)]
    have h := r6_lin (I := ((-0.255 + 0.78 / 3 - 0.633 * 0 * 0.78 - 0.78 ^ 2 * 0 / (4 * 0.41) + 1 / 6 * (0.3 + 1.2 * 0.97 - (0.8 + 0.604 * 0) * 0.78 - 0.067 * 0)) + 0 * (0.2407 * 0.97 + 0 + 2.4))) (J := (0.667 * 2.4 + 0.2407 * 1.06 * 0 - (0.75 + 0.97) + 0 * (1.055 * 0.97 - 2 * 2.4))) (K := (1.055 * 1.06 * 0 + 0 * 2.4)) (w := w)
      (by norm_num) (by norm_num) (by norm_num) w0 w1
    refine lt_of_lt_of_le h (le_of_eq ?_)
    ring
  have c11 : 0 < -0.255 + 0.78 / 3 - 0.633 * 0.2 * 0.78 - 0.78 ^ 2 * 0.2 / (4 * 0.41) + 1 / 6 * (0.3 + 1.2 * 0.97 - (0.8 + 0.604 * 0.2) * 0.78 - 0.067 * max 0 (0.78 - 0.97)) + (0.667 * 1.69 * w + 1.06 * 0.341 * (0.2407 + 1.055 * w) * w + 0 * 0.2 + 2.4 * 0.2 * (1 - w) ^ 2) + 0.97 * (0.2 * (0.2407 + 1.055 * w)) - (0.75 + 0.97) * w := by
    rw [max_eq_left (show (0.78:ℝ) - 0.97 ≤ 0 by norm_num)]
    have h := r6_quad (I := ((-0.255 + 0.78 / 3 - 0.633 * 0.2 * 0.78 - 0.78 ^ 2 * 0.2 / (4 * 0.41) + 1 / 6 * (0.3 + 1.2 * 0.97 - (0.8 + 0.604 * 0.2) * 0.78 - 0.067 * 0)) + 0.2 * (0.2407 * 0.97 + 0 + 2.4))) (J := (0.667 * 1.69 + 0.2407 * 1.06 * 0.341 - (0.75 + 0.97) + 0.2 * (1.055 * 0.97 - 2 * 2.4))) (K := (1.055 * 1.06 * 0.341 + 0.2 * 2.4)) (w := w)
      (by norm_num) (by norm_num) (by norm_num)
    refine lt_of_lt_of_le h (le_of_eq ?_)
    ring
  obtain ⟨r, hr⟩ : ∃ r, r = (q - 0) / (0.2 - 0) := ⟨_, rfl⟩
  have r0 : 0 ≤ r := by rw [hr]; exact div_nonneg (by linarith) (by norm_num)
  have r1 : r ≤ 1 := by rw [hr, div_le_one (by norm_num)]; linarith
  have eq : q = 0 + (0.2 - 0) * r := by rw [hr]; ring
  have h := r6_mix t0 t1 (r6_mix r0 r1 c00 c01) (r6_mix r0 r1 c10 c11)
  refine lt_of_lt_of_le h (le_of_eq ?_)
  rw [← hr, max_eq_left (show (0.78:ℝ) - 0.97 ≤ 0 by norm_num), eq]
  ring
lemma r6_fin100 {q w θ : ℝ} (h0 : 0.2 ≤ q) (h1 : q ≤ 0.32) (w0 : 0 ≤ w) (w1 : w ≤ 1) (t0 : 0 ≤ θ) (t1 : θ ≤ 1) :
    0 < -0.255 + 0.55 / 3 - 0.633 * q * 0.55 - 0.55 ^ 2 * q / (4 * 0.67)
      + θ / 6 * (0.3 + 1.2 * 0.2 - (0.8 + 0.604 * q) * 0.55 - 0.067 * max 0 (0.55 - 0.2))
      + ((1 - θ) * (0.763 * (2.2 + (1.72 - 2.2) * ((q - 0.2) / (0.32 - 0.2))) * w + 0 * (0.447 + (0.565 - 0.447) * ((q - 0.2) / (0.32 - 0.2))) * (0.2407 + 1.055 * w) * w + 0.378 * q + 0.441 * q * (1 - w) ^ 2)
        + θ * (0.721 * (1.69 + (1.439 - 1.69) * ((q - 0.2) / (0.32 - 0.2))) * w + 0 * (0.341 + (0.467 - 0.341) * ((q - 0.2) / (0.32 - 0.2))) * (0.2407 + 1.055 * w) * w + 0.477 * q + 0.784 * q * (1 - w) ^ 2))
      + 0.2 * (q * (0.2407 + 1.055 * w)) - (0.75 + 0.2) * w := by
  have c00 : 0 < -0.255 + 0.55 / 3 - 0.633 * 0.2 * 0.55 - 0.55 ^ 2 * 0.2 / (4 * 0.67) + (0.763 * 2.2 * w + 0 * 0.447 * (0.2407 + 1.055 * w) * w + 0.378 * 0.2 + 0.441 * 0.2 * (1 - w) ^ 2) + 0.2 * (0.2 * (0.2407 + 1.055 * w)) - (0.75 + 0.2) * w := by
    have h := r6_lin (I := ((-0.255 + 0.55 / 3 - 0.633 * 0.2 * 0.55 - 0.55 ^ 2 * 0.2 / (4 * 0.67)) + 0.2 * (0.2407 * 0.2 + 0.378 + 0.441))) (J := (0.763 * 2.2 + 0.2407 * 0 * 0.447 - (0.75 + 0.2) + 0.2 * (1.055 * 0.2 - 2 * 0.441))) (K := (1.055 * 0 * 0.447 + 0.2 * 0.441)) (w := w)
      (by norm_num) (by norm_num) (by norm_num) w0 w1
    refine lt_of_lt_of_le h (le_of_eq ?_)
    ring
  have c01 : 0 < -0.255 + 0.55 / 3 - 0.633 * 0.32 * 0.55 - 0.55 ^ 2 * 0.32 / (4 * 0.67) + (0.763 * 1.72 * w + 0 * 0.565 * (0.2407 + 1.055 * w) * w + 0.378 * 0.32 + 0.441 * 0.32 * (1 - w) ^ 2) + 0.2 * (0.32 * (0.2407 + 1.055 * w)) - (0.75 + 0.2) * w := by
    have h := r6_lin (I := ((-0.255 + 0.55 / 3 - 0.633 * 0.32 * 0.55 - 0.55 ^ 2 * 0.32 / (4 * 0.67)) + 0.32 * (0.2407 * 0.2 + 0.378 + 0.441))) (J := (0.763 * 1.72 + 0.2407 * 0 * 0.565 - (0.75 + 0.2) + 0.32 * (1.055 * 0.2 - 2 * 0.441))) (K := (1.055 * 0 * 0.565 + 0.32 * 0.441)) (w := w)
      (by norm_num) (by norm_num) (by norm_num) w0 w1
    refine lt_of_lt_of_le h (le_of_eq ?_)
    ring
  have c10 : 0 < -0.255 + 0.55 / 3 - 0.633 * 0.2 * 0.55 - 0.55 ^ 2 * 0.2 / (4 * 0.67) + 1 / 6 * (0.3 + 1.2 * 0.2 - (0.8 + 0.604 * 0.2) * 0.55 - 0.067 * max 0 (0.55 - 0.2)) + (0.721 * 1.69 * w + 0 * 0.341 * (0.2407 + 1.055 * w) * w + 0.477 * 0.2 + 0.784 * 0.2 * (1 - w) ^ 2) + 0.2 * (0.2 * (0.2407 + 1.055 * w)) - (0.75 + 0.2) * w := by
    rw [max_eq_right (show (0:ℝ) ≤ 0.55 - 0.2 by norm_num)]
    have h := r6_quad (I := ((-0.255 + 0.55 / 3 - 0.633 * 0.2 * 0.55 - 0.55 ^ 2 * 0.2 / (4 * 0.67) + 1 / 6 * (0.3 + 1.2 * 0.2 - (0.8 + 0.604 * 0.2) * 0.55 - 0.067 * (0.55 - 0.2))) + 0.2 * (0.2407 * 0.2 + 0.477 + 0.784))) (J := (0.721 * 1.69 + 0.2407 * 0 * 0.341 - (0.75 + 0.2) + 0.2 * (1.055 * 0.2 - 2 * 0.784))) (K := (1.055 * 0 * 0.341 + 0.2 * 0.784)) (w := w)
      (by norm_num) (by norm_num) (by norm_num)
    refine lt_of_lt_of_le h (le_of_eq ?_)
    ring
  have c11 : 0 < -0.255 + 0.55 / 3 - 0.633 * 0.32 * 0.55 - 0.55 ^ 2 * 0.32 / (4 * 0.67) + 1 / 6 * (0.3 + 1.2 * 0.2 - (0.8 + 0.604 * 0.32) * 0.55 - 0.067 * max 0 (0.55 - 0.2)) + (0.721 * 1.439 * w + 0 * 0.467 * (0.2407 + 1.055 * w) * w + 0.477 * 0.32 + 0.784 * 0.32 * (1 - w) ^ 2) + 0.2 * (0.32 * (0.2407 + 1.055 * w)) - (0.75 + 0.2) * w := by
    rw [max_eq_right (show (0:ℝ) ≤ 0.55 - 0.2 by norm_num)]
    have h := r6_quad (I := ((-0.255 + 0.55 / 3 - 0.633 * 0.32 * 0.55 - 0.55 ^ 2 * 0.32 / (4 * 0.67) + 1 / 6 * (0.3 + 1.2 * 0.2 - (0.8 + 0.604 * 0.32) * 0.55 - 0.067 * (0.55 - 0.2))) + 0.32 * (0.2407 * 0.2 + 0.477 + 0.784))) (J := (0.721 * 1.439 + 0.2407 * 0 * 0.467 - (0.75 + 0.2) + 0.32 * (1.055 * 0.2 - 2 * 0.784))) (K := (1.055 * 0 * 0.467 + 0.32 * 0.784)) (w := w)
      (by norm_num) (by norm_num) (by norm_num)
    refine lt_of_lt_of_le h (le_of_eq ?_)
    ring
  obtain ⟨r, hr⟩ : ∃ r, r = (q - 0.2) / (0.32 - 0.2) := ⟨_, rfl⟩
  have r0 : 0 ≤ r := by rw [hr]; exact div_nonneg (by linarith) (by norm_num)
  have r1 : r ≤ 1 := by rw [hr, div_le_one (by norm_num)]; linarith
  have eq : q = 0.2 + (0.32 - 0.2) * r := by rw [hr]; ring
  have h := r6_mix t0 t1 (r6_mix r0 r1 c00 c01) (r6_mix r0 r1 c10 c11)
  refine lt_of_lt_of_le h (le_of_eq ?_)
  rw [← hr, max_eq_right (show (0:ℝ) ≤ 0.55 - 0.2 by norm_num), eq]
  ring
lemma r6_fin101 {q w θ : ℝ} (h0 : 0.2 ≤ q) (h1 : q ≤ 0.32) (w0 : 0 ≤ w) (w1 : w ≤ 1) (t0 : 0 ≤ θ) (t1 : θ ≤ 1) :
    0 < -0.255 + 0.55 / 3 - 0.633 * q * 0.55 - 0.55 ^ 2 * q / (4 * 0.52)
      + θ / 6 * (0.3 + 1.2 * 0.2 - (0.8 + 0.604 * q) * 0.55 - 0.067 * max 0 (0.55 - 0.2))
      + ((1 - θ) * (0.807 * (2.2 + (1.72 - 2.2) * ((q - 0.2) / (0.32 - 0.2))) * w + 0.435 * (0.447 + (0.565 - 0.447) * ((q - 0.2) / (0.32 - 0.2))) * (0.2407 + 1.055 * w) * w + 0 * q + 0.96 * q * (1 - w) ^ 2)
        + θ * (0.747 * (1.69 + (1.439 - 1.69) * ((q - 0.2) / (0.32 - 0.2))) * w + 0.577 * (0.341 + (0.467 - 0.341) * ((q - 0.2) / (0.32 - 0.2))) * (0.2407 + 1.055 * w) * w + 0 * q + 1.7 * q * (1 - w) ^ 2))
      + 0.2 * (q * (0.2407 + 1.055 * w)) - (0.75 + 0.2) * w := by
  have c00 : 0 < -0.255 + 0.55 / 3 - 0.633 * 0.2 * 0.55 - 0.55 ^ 2 * 0.2 / (4 * 0.52) + (0.807 * 2.2 * w + 0.435 * 0.447 * (0.2407 + 1.055 * w) * w + 0 * 0.2 + 0.96 * 0.2 * (1 - w) ^ 2) + 0.2 * (0.2 * (0.2407 + 1.055 * w)) - (0.75 + 0.2) * w := by
    have h := r6_lin (I := ((-0.255 + 0.55 / 3 - 0.633 * 0.2 * 0.55 - 0.55 ^ 2 * 0.2 / (4 * 0.52)) + 0.2 * (0.2407 * 0.2 + 0 + 0.96))) (J := (0.807 * 2.2 + 0.2407 * 0.435 * 0.447 - (0.75 + 0.2) + 0.2 * (1.055 * 0.2 - 2 * 0.96))) (K := (1.055 * 0.435 * 0.447 + 0.2 * 0.96)) (w := w)
      (by norm_num) (by norm_num) (by norm_num) w0 w1
    refine lt_of_lt_of_le h (le_of_eq ?_)
    ring
  have c01 : 0 < -0.255 + 0.55 / 3 - 0.633 * 0.32 * 0.55 - 0.55 ^ 2 * 0.32 / (4 * 0.52) + (0.807 * 1.72 * w + 0.435 * 0.565 * (0.2407 + 1.055 * w) * w + 0 * 0.32 + 0.96 * 0.32 * (1 - w) ^ 2) + 0.2 * (0.32 * (0.2407 + 1.055 * w)) - (0.75 + 0.2) * w := by
    have h := r6_quad (I := ((-0.255 + 0.55 / 3 - 0.633 * 0.32 * 0.55 - 0.55 ^ 2 * 0.32 / (4 * 0.52)) + 0.32 * (0.2407 * 0.2 + 0 + 0.96))) (J := (0.807 * 1.72 + 0.2407 * 0.435 * 0.565 - (0.75 + 0.2) + 0.32 * (1.055 * 0.2 - 2 * 0.96))) (K := (1.055 * 0.435 * 0.565 + 0.32 * 0.96)) (w := w)
      (by norm_num) (by norm_num) (by norm_num)
    refine lt_of_lt_of_le h (le_of_eq ?_)
    ring
  have c10 : 0 < -0.255 + 0.55 / 3 - 0.633 * 0.2 * 0.55 - 0.55 ^ 2 * 0.2 / (4 * 0.52) + 1 / 6 * (0.3 + 1.2 * 0.2 - (0.8 + 0.604 * 0.2) * 0.55 - 0.067 * max 0 (0.55 - 0.2)) + (0.747 * 1.69 * w + 0.577 * 0.341 * (0.2407 + 1.055 * w) * w + 0 * 0.2 + 1.7 * 0.2 * (1 - w) ^ 2) + 0.2 * (0.2 * (0.2407 + 1.055 * w)) - (0.75 + 0.2) * w := by
    rw [max_eq_right (show (0:ℝ) ≤ 0.55 - 0.2 by norm_num)]
    have h := r6_quad (I := ((-0.255 + 0.55 / 3 - 0.633 * 0.2 * 0.55 - 0.55 ^ 2 * 0.2 / (4 * 0.52) + 1 / 6 * (0.3 + 1.2 * 0.2 - (0.8 + 0.604 * 0.2) * 0.55 - 0.067 * (0.55 - 0.2))) + 0.2 * (0.2407 * 0.2 + 0 + 1.7))) (J := (0.747 * 1.69 + 0.2407 * 0.577 * 0.341 - (0.75 + 0.2) + 0.2 * (1.055 * 0.2 - 2 * 1.7))) (K := (1.055 * 0.577 * 0.341 + 0.2 * 1.7)) (w := w)
      (by norm_num) (by norm_num) (by norm_num)
    refine lt_of_lt_of_le h (le_of_eq ?_)
    ring
  have c11 : 0 < -0.255 + 0.55 / 3 - 0.633 * 0.32 * 0.55 - 0.55 ^ 2 * 0.32 / (4 * 0.52) + 1 / 6 * (0.3 + 1.2 * 0.2 - (0.8 + 0.604 * 0.32) * 0.55 - 0.067 * max 0 (0.55 - 0.2)) + (0.747 * 1.439 * w + 0.577 * 0.467 * (0.2407 + 1.055 * w) * w + 0 * 0.32 + 1.7 * 0.32 * (1 - w) ^ 2) + 0.2 * (0.32 * (0.2407 + 1.055 * w)) - (0.75 + 0.2) * w := by
    rw [max_eq_right (show (0:ℝ) ≤ 0.55 - 0.2 by norm_num)]
    have h := r6_quad (I := ((-0.255 + 0.55 / 3 - 0.633 * 0.32 * 0.55 - 0.55 ^ 2 * 0.32 / (4 * 0.52) + 1 / 6 * (0.3 + 1.2 * 0.2 - (0.8 + 0.604 * 0.32) * 0.55 - 0.067 * (0.55 - 0.2))) + 0.32 * (0.2407 * 0.2 + 0 + 1.7))) (J := (0.747 * 1.439 + 0.2407 * 0.577 * 0.467 - (0.75 + 0.2) + 0.32 * (1.055 * 0.2 - 2 * 1.7))) (K := (1.055 * 0.577 * 0.467 + 0.32 * 1.7)) (w := w)
      (by norm_num) (by norm_num) (by norm_num)
    refine lt_of_lt_of_le h (le_of_eq ?_)
    ring
  obtain ⟨r, hr⟩ : ∃ r, r = (q - 0.2) / (0.32 - 0.2) := ⟨_, rfl⟩
  have r0 : 0 ≤ r := by rw [hr]; exact div_nonneg (by linarith) (by norm_num)
  have r1 : r ≤ 1 := by rw [hr, div_le_one (by norm_num)]; linarith
  have eq : q = 0.2 + (0.32 - 0.2) * r := by rw [hr]; ring
  have h := r6_mix t0 t1 (r6_mix r0 r1 c00 c01) (r6_mix r0 r1 c10 c11)
  refine lt_of_lt_of_le h (le_of_eq ?_)
  rw [← hr, max_eq_right (show (0:ℝ) ≤ 0.55 - 0.2 by norm_num), eq]
  ring
lemma r6_fin102 {q w θ : ℝ} (h0 : 0.2 ≤ q) (h1 : q ≤ 0.32) (w0 : 0 ≤ w) (w1 : w ≤ 1) (t0 : 0 ≤ θ) (t1 : θ ≤ 1) :
    0 < -0.255 + 0.55 / 3 - 0.633 * q * 0.55 - 0.55 ^ 2 * q / (4 * 0.38)
      + θ / 6 * (0.3 + 1.2 * 0.2 - (0.8 + 0.604 * q) * 0.55 - 0.067 * max 0 (0.55 - 0.2))
      + ((1 - θ) * (0.728 * (2.2 + (1.72 - 2.2) * ((q - 0.2) / (0.32 - 0.2))) * w + 0.8 * (0.447 + (0.565 - 0.447) * ((q - 0.2) / (0.32 - 0.2))) * (0.2407 + 1.055 * w) * w + 0 * q + 1.33 * q * (1 - w) ^ 2)
        + θ * (0.667 * (1.69 + (1.439 - 1.69) * ((q - 0.2) / (0.32 - 0.2))) * w + 1.06 * (0.341 + (0.467 - 0.341) * ((q - 0.2) / (0.32 - 0.2))) * (0.2407 + 1.055 * w) * w + 0 * q + 2.4 * q * (1 - w) ^ 2))
      + 0.2 * (q * (0.2407 + 1.055 * w)) - (0.75 + 0.2) * w := by
  have c00 : 0 < -0.255 + 0.55 / 3 - 0.633 * 0.2 * 0.55 - 0.55 ^ 2 * 0.2 / (4 * 0.38) + (0.728 * 2.2 * w + 0.8 * 0.447 * (0.2407 + 1.055 * w) * w + 0 * 0.2 + 1.33 * 0.2 * (1 - w) ^ 2) + 0.2 * (0.2 * (0.2407 + 1.055 * w)) - (0.75 + 0.2) * w := by
    have h := r6_lin (I := ((-0.255 + 0.55 / 3 - 0.633 * 0.2 * 0.55 - 0.55 ^ 2 * 0.2 / (4 * 0.38)) + 0.2 * (0.2407 * 0.2 + 0 + 1.33))) (J := (0.728 * 2.2 + 0.2407 * 0.8 * 0.447 - (0.75 + 0.2) + 0.2 * (1.055 * 0.2 - 2 * 1.33))) (K := (1.055 * 0.8 * 0.447 + 0.2 * 1.33)) (w := w)
      (by norm_num) (by norm_num) (by norm_num) w0 w1
    refine lt_of_lt_of_le h (le_of_eq ?_)
    ring
  have c01 : 0 < -0.255 + 0.55 / 3 - 0.633 * 0.32 * 0.55 - 0.55 ^ 2 * 0.32 / (4 * 0.38) + (0.728 * 1.72 * w + 0.8 * 0.565 * (0.2407 + 1.055 * w) * w + 0 * 0.32 + 1.33 * 0.32 * (1 - w) ^ 2) + 0.2 * (0.32 * (0.2407 + 1.055 * w)) - (0.75 + 0.2) * w := by
    have h := r6_quad (I := ((-0.255 + 0.55 / 3 - 0.633 * 0.32 * 0.55 - 0.55 ^ 2 * 0.32 / (4 * 0.38)) + 0.32 * (0.2407 * 0.2 + 0 + 1.33))) (J := (0.728 * 1.72 + 0.2407 * 0.8 * 0.565 - (0.75 + 0.2) + 0.32 * (1.055 * 0.2 - 2 * 1.33))) (K := (1.055 * 0.8 * 0.565 + 0.32 * 1.33)) (w := w)
      (by norm_num) (by norm_num) (by norm_num)
    refine lt_of_lt_of_le h (le_of_eq ?_)
    ring
  have c10 : 0 < -0.255 + 0.55 / 3 - 0.633 * 0.2 * 0.55 - 0.55 ^ 2 * 0.2 / (4 * 0.38) + 1 / 6 * (0.3 + 1.2 * 0.2 - (0.8 + 0.604 * 0.2) * 0.55 - 0.067 * max 0 (0.55 - 0.2)) + (0.667 * 1.69 * w + 1.06 * 0.341 * (0.2407 + 1.055 * w) * w + 0 * 0.2 + 2.4 * 0.2 * (1 - w) ^ 2) + 0.2 * (0.2 * (0.2407 + 1.055 * w)) - (0.75 + 0.2) * w := by
    rw [max_eq_right (show (0:ℝ) ≤ 0.55 - 0.2 by norm_num)]
    have h := r6_quad (I := ((-0.255 + 0.55 / 3 - 0.633 * 0.2 * 0.55 - 0.55 ^ 2 * 0.2 / (4 * 0.38) + 1 / 6 * (0.3 + 1.2 * 0.2 - (0.8 + 0.604 * 0.2) * 0.55 - 0.067 * (0.55 - 0.2))) + 0.2 * (0.2407 * 0.2 + 0 + 2.4))) (J := (0.667 * 1.69 + 0.2407 * 1.06 * 0.341 - (0.75 + 0.2) + 0.2 * (1.055 * 0.2 - 2 * 2.4))) (K := (1.055 * 1.06 * 0.341 + 0.2 * 2.4)) (w := w)
      (by norm_num) (by norm_num) (by norm_num)
    refine lt_of_lt_of_le h (le_of_eq ?_)
    ring
  have c11 : 0 < -0.255 + 0.55 / 3 - 0.633 * 0.32 * 0.55 - 0.55 ^ 2 * 0.32 / (4 * 0.38) + 1 / 6 * (0.3 + 1.2 * 0.2 - (0.8 + 0.604 * 0.32) * 0.55 - 0.067 * max 0 (0.55 - 0.2)) + (0.667 * 1.439 * w + 1.06 * 0.467 * (0.2407 + 1.055 * w) * w + 0 * 0.32 + 2.4 * 0.32 * (1 - w) ^ 2) + 0.2 * (0.32 * (0.2407 + 1.055 * w)) - (0.75 + 0.2) * w := by
    rw [max_eq_right (show (0:ℝ) ≤ 0.55 - 0.2 by norm_num)]
    have h := r6_quad (I := ((-0.255 + 0.55 / 3 - 0.633 * 0.32 * 0.55 - 0.55 ^ 2 * 0.32 / (4 * 0.38) + 1 / 6 * (0.3 + 1.2 * 0.2 - (0.8 + 0.604 * 0.32) * 0.55 - 0.067 * (0.55 - 0.2))) + 0.32 * (0.2407 * 0.2 + 0 + 2.4))) (J := (0.667 * 1.439 + 0.2407 * 1.06 * 0.467 - (0.75 + 0.2) + 0.32 * (1.055 * 0.2 - 2 * 2.4))) (K := (1.055 * 1.06 * 0.467 + 0.32 * 2.4)) (w := w)
      (by norm_num) (by norm_num) (by norm_num)
    refine lt_of_lt_of_le h (le_of_eq ?_)
    ring
  obtain ⟨r, hr⟩ : ∃ r, r = (q - 0.2) / (0.32 - 0.2) := ⟨_, rfl⟩
  have r0 : 0 ≤ r := by rw [hr]; exact div_nonneg (by linarith) (by norm_num)
  have r1 : r ≤ 1 := by rw [hr, div_le_one (by norm_num)]; linarith
  have eq : q = 0.2 + (0.32 - 0.2) * r := by rw [hr]; ring
  have h := r6_mix t0 t1 (r6_mix r0 r1 c00 c01) (r6_mix r0 r1 c10 c11)
  refine lt_of_lt_of_le h (le_of_eq ?_)
  rw [← hr, max_eq_right (show (0:ℝ) ≤ 0.55 - 0.2 by norm_num), eq]
  ring
lemma r6_fin110 {q w θ : ℝ} (h0 : 0.2 ≤ q) (h1 : q ≤ 0.32) (w0 : 0 ≤ w) (w1 : w ≤ 1) (t0 : 0 ≤ θ) (t1 : θ ≤ 1) :
    0 < -0.255 + 0.5 / 3 - 0.633 * q * 0.5 - 0.5 ^ 2 * q / (4 * 0.54)
      + θ / 6 * (0.3 + 1.2 * 0.97 - (0.8 + 0.604 * q) * 0.5 - 0.067 * max 0 (0.5 - 0.97))
      + ((1 - θ) * (1.0246 * (2.2 + (1.72 - 2.2) * ((q - 0.2) / (0.32 - 0.2))) * w + 0 * (0.447 + (0.565 - 0.447) * ((q - 0.2) / (0.32 - 0.2))) * (0.2407 + 1.055 * w) * w + 0.0756 * q + 0.5922 * q * (1 - w) ^ 2)
        + θ * (0.9682 * (1.69 + (1.439 - 1.69) * ((q - 0.2) / (0.32 - 0.2))) * w + 0 * (0.341 + (0.467 - 0.341) * ((q - 0.2) / (0.32 - 0.2))) * (0.2407 + 1.055 * w) * w + 0.0954 * q + 1.0528 * q * (1 - w) ^ 2))
      + 0.97 * (q * (0.2407 + 1.055 * w)) - (0.75 + 0.97) * w := by
  have c00 : 0 < -0.255 + 0.5 / 3 - 0.633 * 0.2 * 0.5 - 0.5 ^ 2 * 0.2 / (4 * 0.54) + (1.0246 * 2.2 * w + 0 * 0.447 * (0.2407 + 1.055 * w) * w + 0.0756 * 0.2 + 0.5922 * 0.2 * (1 - w) ^ 2) + 0.97 * (0.2 * (0.2407 + 1.055 * w)) - (0.75 + 0.97) * w := by
    have h := r6_lin (I := ((-0.255 + 0.5 / 3 - 0.633 * 0.2 * 0.5 - 0.5 ^ 2 * 0.2 / (4 * 0.54)) + 0.2 * (0.2407 * 0.97 + 0.0756 + 0.5922))) (J := (1.0246 * 2.2 + 0.2407 * 0 * 0.447 - (0.75 + 0.97) + 0.2 * (1.055 * 0.97 - 2 * 0.5922))) (K := (1.055 * 0 * 0.447 + 0.2 * 0.5922)) (w := w)
      (by norm_num) (by norm_num) (by norm_num) w0 w1
    refine lt_of_lt_of_le h (le_of_eq ?_)
    ring
  have c01 : 0 < -0.255 + 0.5 / 3 - 0.633 * 0.32 * 0.5 - 0.5 ^ 2 * 0.32 / (4 * 0.54) + (1.0246 * 1.72 * w + 0 * 0.565 * (0.2407 + 1.055 * w) * w + 0.0756 * 0.32 + 0.5922 * 0.32 * (1 - w) ^ 2) + 0.97 * (0.32 * (0.2407 + 1.055 * w)) - (0.75 + 0.97) * w := by
    have h := r6_quad (I := ((-0.255 + 0.5 / 3 - 0.633 * 0.32 * 0.5 - 0.5 ^ 2 * 0.32 / (4 * 0.54)) + 0.32 * (0.2407 * 0.97 + 0.0756 + 0.5922))) (J := (1.0246 * 1.72 + 0.2407 * 0 * 0.565 - (0.75 + 0.97) + 0.32 * (1.055 * 0.97 - 2 * 0.5922))) (K := (1.055 * 0 * 0.565 + 0.32 * 0.5922)) (w := w)
      (by norm_num) (by norm_num) (by norm_num)
    refine lt_of_lt_of_le h (le_of_eq ?_)
    ring
  have c10 : 0 < -0.255 + 0.5 / 3 - 0.633 * 0.2 * 0.5 - 0.5 ^ 2 * 0.2 / (4 * 0.54) + 1 / 6 * (0.3 + 1.2 * 0.97 - (0.8 + 0.604 * 0.2) * 0.5 - 0.067 * max 0 (0.5 - 0.97)) + (0.9682 * 1.69 * w + 0 * 0.341 * (0.2407 + 1.055 * w) * w + 0.0954 * 0.2 + 1.0528 * 0.2 * (1 - w) ^ 2) + 0.97 * (0.2 * (0.2407 + 1.055 * w)) - (0.75 + 0.97) * w := by
    rw [max_eq_left (show (0.5:ℝ) - 0.97 ≤ 0 by norm_num)]
    have h := r6_quad (I := ((-0.255 + 0.5 / 3 - 0.633 * 0.2 * 0.5 - 0.5 ^ 2 * 0.2 / (4 * 0.54) + 1 / 6 * (0.3 + 1.2 * 0.97 - (0.8 + 0.604 * 0.2) * 0.5 - 0.067 * 0)) + 0.2 * (0.2407 * 0.97 + 0.0954 + 1.0528))) (J := (0.9682 * 1.69 + 0.2407 * 0 * 0.341 - (0.75 + 0.97) + 0.2 * (1.055 * 0.97 - 2 * 1.0528))) (K := (1.055 * 0 * 0.341 + 0.2 * 1.0528)) (w := w)
      (by norm_num) (by norm_num) (by norm_num)
    refine lt_of_lt_of_le h (le_of_eq ?_)
    ring
  have c11 : 0 < -0.255 + 0.5 / 3 - 0.633 * 0.32 * 0.5 - 0.5 ^ 2 * 0.32 / (4 * 0.54) + 1 / 6 * (0.3 + 1.2 * 0.97 - (0.8 + 0.604 * 0.32) * 0.5 - 0.067 * max 0 (0.5 - 0.97)) + (0.9682 * 1.439 * w + 0 * 0.467 * (0.2407 + 1.055 * w) * w + 0.0954 * 0.32 + 1.0528 * 0.32 * (1 - w) ^ 2) + 0.97 * (0.32 * (0.2407 + 1.055 * w)) - (0.75 + 0.97) * w := by
    rw [max_eq_left (show (0.5:ℝ) - 0.97 ≤ 0 by norm_num)]
    have h := r6_quad (I := ((-0.255 + 0.5 / 3 - 0.633 * 0.32 * 0.5 - 0.5 ^ 2 * 0.32 / (4 * 0.54) + 1 / 6 * (0.3 + 1.2 * 0.97 - (0.8 + 0.604 * 0.32) * 0.5 - 0.067 * 0)) + 0.32 * (0.2407 * 0.97 + 0.0954 + 1.0528))) (J := (0.9682 * 1.439 + 0.2407 * 0 * 0.467 - (0.75 + 0.97) + 0.32 * (1.055 * 0.97 - 2 * 1.0528))) (K := (1.055 * 0 * 0.467 + 0.32 * 1.0528)) (w := w)
      (by norm_num) (by norm_num) (by norm_num)
    refine lt_of_lt_of_le h (le_of_eq ?_)
    ring
  obtain ⟨r, hr⟩ : ∃ r, r = (q - 0.2) / (0.32 - 0.2) := ⟨_, rfl⟩
  have r0 : 0 ≤ r := by rw [hr]; exact div_nonneg (by linarith) (by norm_num)
  have r1 : r ≤ 1 := by rw [hr, div_le_one (by norm_num)]; linarith
  have eq : q = 0.2 + (0.32 - 0.2) * r := by rw [hr]; ring
  have h := r6_mix t0 t1 (r6_mix r0 r1 c00 c01) (r6_mix r0 r1 c10 c11)
  refine lt_of_lt_of_le h (le_of_eq ?_)
  rw [← hr, max_eq_left (show (0.5:ℝ) - 0.97 ≤ 0 by norm_num), eq]
  ring
lemma r6_fin111 {q w θ : ℝ} (h0 : 0.2 ≤ q) (h1 : q ≤ 0.32) (w0 : 0 ≤ w) (w1 : w ≤ 1) (t0 : 0 ≤ θ) (t1 : θ ≤ 1) :
    0 < -0.255 + 0.24 / 3 - 0.633 * q * 0.24 - 0.24 ^ 2 * q / (4 * 0.38)
      + θ / 6 * (0.3 + 1.2 * 0.97 - (0.8 + 0.604 * q) * 0.24 - 0.067 * max 0 (0.24 - 0.97))
      + ((1 - θ) * (0.807 * (2.2 + (1.72 - 2.2) * ((q - 0.2) / (0.32 - 0.2))) * w + 0.435 * (0.447 + (0.565 - 0.447) * ((q - 0.2) / (0.32 - 0.2))) * (0.2407 + 1.055 * w) * w + 0 * q + 0.96 * q * (1 - w) ^ 2)
        + θ * (0.747 * (1.69 + (1.439 - 1.69) * ((q - 0.2) / (0.32 - 0.2))) * w + 0.577 * (0.341 + (0.467 - 0.341) * ((q - 0.2) / (0.32 - 0.2))) * (0.2407 + 1.055 * w) * w + 0 * q + 1.7 * q * (1 - w) ^ 2))
      + 0.97 * (q * (0.2407 + 1.055 * w)) - (0.75 + 0.97) * w := by
  have c00 : 0 < -0.255 + 0.24 / 3 - 0.633 * 0.2 * 0.24 - 0.24 ^ 2 * 0.2 / (4 * 0.38) + (0.807 * 2.2 * w + 0.435 * 0.447 * (0.2407 + 1.055 * w) * w + 0 * 0.2 + 0.96 * 0.2 * (1 - w) ^ 2) + 0.97 * (0.2 * (0.2407 + 1.055 * w)) - (0.75 + 0.97) * w := by
    have h := r6_quad (I := ((-0.255 + 0.24 / 3 - 0.633 * 0.2 * 0.24 - 0.24 ^ 2 * 0.2 / (4 * 0.38)) + 0.2 * (0.2407 * 0.97 + 0 + 0.96))) (J := (0.807 * 2.2 + 0.2407 * 0.435 * 0.447 - (0.75 + 0.97) + 0.2 * (1.055 * 0.97 - 2 * 0.96))) (K := (1.055 * 0.435 * 0.447 + 0.2 * 0.96)) (w := w)
      (by norm_num) (by norm_num) (by norm_num)
    refine lt_of_lt_of_le h (le_of_eq ?_)
    ring
  have c01 : 0 < -0.255 + 0.24 / 3 - 0.633 * 0.32 * 0.24 - 0.24 ^ 2 * 0.32 / (4 * 0.38) + (0.807 * 1.72 * w + 0.435 * 0.565 * (0.2407 + 1.055 * w) * w + 0 * 0.32 + 0.96 * 0.32 * (1 - w) ^ 2) + 0.97 * (0.32 * (0.2407 + 1.055 * w)) - (0.75 + 0.97) * w := by
    have h := r6_quad (I := ((-0.255 + 0.24 / 3 - 0.633 * 0.32 * 0.24 - 0.24 ^ 2 * 0.32 / (4 * 0.38)) + 0.32 * (0.2407 * 0.97 + 0 + 0.96))) (J := (0.807 * 1.72 + 0.2407 * 0.435 * 0.565 - (0.75 + 0.97) + 0.32 * (1.055 * 0.97 - 2 * 0.96))) (K := (1.055 * 0.435 * 0.565 + 0.32 * 0.96)) (w := w)
      (by norm_num) (by norm_num) (by norm_num)
    refine lt_of_lt_of_le h (le_of_eq ?_)
    ring
  have c10 : 0 < -0.255 + 0.24 / 3 - 0.633 * 0.2 * 0.24 - 0.24 ^ 2 * 0.2 / (4 * 0.38) + 1 / 6 * (0.3 + 1.2 * 0.97 - (0.8 + 0.604 * 0.2) * 0.24 - 0.067 * max 0 (0.24 - 0.97)) + (0.747 * 1.69 * w + 0.577 * 0.341 * (0.2407 + 1.055 * w) * w + 0 * 0.2 + 1.7 * 0.2 * (1 - w) ^ 2) + 0.97 * (0.2 * (0.2407 + 1.055 * w)) - (0.75 + 0.97) * w := by
    rw [max_eq_left (show (0.24:ℝ) - 0.97 ≤ 0 by norm_num)]
    have h := r6_quad (I := ((-0.255 + 0.24 / 3 - 0.633 * 0.2 * 0.24 - 0.24 ^ 2 * 0.2 / (4 * 0.38) + 1 / 6 * (0.3 + 1.2 * 0.97 - (0.8 + 0.604 * 0.2) * 0.24 - 0.067 * 0)) + 0.2 * (0.2407 * 0.97 + 0 + 1.7))) (J := (0.747 * 1.69 + 0.2407 * 0.577 * 0.341 - (0.75 + 0.97) + 0.2 * (1.055 * 0.97 - 2 * 1.7))) (K := (1.055 * 0.577 * 0.341 + 0.2 * 1.7)) (w := w)
      (by norm_num) (by norm_num) (by norm_num)
    refine lt_of_lt_of_le h (le_of_eq ?_)
    ring
  have c11 : 0 < -0.255 + 0.24 / 3 - 0.633 * 0.32 * 0.24 - 0.24 ^ 2 * 0.32 / (4 * 0.38) + 1 / 6 * (0.3 + 1.2 * 0.97 - (0.8 + 0.604 * 0.32) * 0.24 - 0.067 * max 0 (0.24 - 0.97)) + (0.747 * 1.439 * w + 0.577 * 0.467 * (0.2407 + 1.055 * w) * w + 0 * 0.32 + 1.7 * 0.32 * (1 - w) ^ 2) + 0.97 * (0.32 * (0.2407 + 1.055 * w)) - (0.75 + 0.97) * w := by
    rw [max_eq_left (show (0.24:ℝ) - 0.97 ≤ 0 by norm_num)]
    have h := r6_quad (I := ((-0.255 + 0.24 / 3 - 0.633 * 0.32 * 0.24 - 0.24 ^ 2 * 0.32 / (4 * 0.38) + 1 / 6 * (0.3 + 1.2 * 0.97 - (0.8 + 0.604 * 0.32) * 0.24 - 0.067 * 0)) + 0.32 * (0.2407 * 0.97 + 0 + 1.7))) (J := (0.747 * 1.439 + 0.2407 * 0.577 * 0.467 - (0.75 + 0.97) + 0.32 * (1.055 * 0.97 - 2 * 1.7))) (K := (1.055 * 0.577 * 0.467 + 0.32 * 1.7)) (w := w)
      (by norm_num) (by norm_num) (by norm_num)
    refine lt_of_lt_of_le h (le_of_eq ?_)
    ring
  obtain ⟨r, hr⟩ : ∃ r, r = (q - 0.2) / (0.32 - 0.2) := ⟨_, rfl⟩
  have r0 : 0 ≤ r := by rw [hr]; exact div_nonneg (by linarith) (by norm_num)
  have r1 : r ≤ 1 := by rw [hr, div_le_one (by norm_num)]; linarith
  have eq : q = 0.2 + (0.32 - 0.2) * r := by rw [hr]; ring
  have h := r6_mix t0 t1 (r6_mix r0 r1 c00 c01) (r6_mix r0 r1 c10 c11)
  refine lt_of_lt_of_le h (le_of_eq ?_)
  rw [← hr, max_eq_left (show (0.24:ℝ) - 0.97 ≤ 0 by norm_num), eq]
  ring
lemma r6_fin112 {q w θ : ℝ} (h0 : 0.2 ≤ q) (h1 : q ≤ 0.32) (w0 : 0 ≤ w) (w1 : w ≤ 1) (t0 : 0 ≤ θ) (t1 : θ ≤ 1) :
    0 < -0.255 + 0.1 / 3 - 0.633 * q * 0.1 - 0.1 ^ 2 * q / (4 * 0.25)
      + θ / 6 * (0.3 + 1.2 * 0.97 - (0.8 + 0.604 * q) * 0.1 - 0.067 * max 0 (0.1 - 0.97))
      + ((1 - θ) * (0.728 * (2.2 + (1.72 - 2.2) * ((q - 0.2) / (0.32 - 0.2))) * w + 0.8 * (0.447 + (0.565 - 0.447) * ((q - 0.2) / (0.32 - 0.2))) * (0.2407 + 1.055 * w) * w + 0 * q + 1.33 * q * (1 - w) ^ 2)
        + θ * (0.667 * (1.69 + (1.439 - 1.69) * ((q - 0.2) / (0.32 - 0.2))) * w + 1.06 * (0.341 + (0.467 - 0.341) * ((q - 0.2) / (0.32 - 0.2))) * (0.2407 + 1.055 * w) * w + 0 * q + 2.4 * q * (1 - w) ^ 2))
      + 0.97 * (q * (0.2407 + 1.055 * w)) - (0.75 + 0.97) * w := by
  have c00 : 0 < -0.255 + 0.1 / 3 - 0.633 * 0.2 * 0.1 - 0.1 ^ 2 * 0.2 / (4 * 0.25) + (0.728 * 2.2 * w + 0.8 * 0.447 * (0.2407 + 1.055 * w) * w + 0 * 0.2 + 1.33 * 0.2 * (1 - w) ^ 2) + 0.97 * (0.2 * (0.2407 + 1.055 * w)) - (0.75 + 0.97) * w := by
    have h := r6_quad (I := ((-0.255 + 0.1 / 3 - 0.633 * 0.2 * 0.1 - 0.1 ^ 2 * 0.2 / (4 * 0.25)) + 0.2 * (0.2407 * 0.97 + 0 + 1.33))) (J := (0.728 * 2.2 + 0.2407 * 0.8 * 0.447 - (0.75 + 0.97) + 0.2 * (1.055 * 0.97 - 2 * 1.33))) (K := (1.055 * 0.8 * 0.447 + 0.2 * 1.33)) (w := w)
      (by norm_num) (by norm_num) (by norm_num)
    refine lt_of_lt_of_le h (le_of_eq ?_)
    ring
  have c01 : 0 < -0.255 + 0.1 / 3 - 0.633 * 0.32 * 0.1 - 0.1 ^ 2 * 0.32 / (4 * 0.25) + (0.728 * 1.72 * w + 0.8 * 0.565 * (0.2407 + 1.055 * w) * w + 0 * 0.32 + 1.33 * 0.32 * (1 - w) ^ 2) + 0.97 * (0.32 * (0.2407 + 1.055 * w)) - (0.75 + 0.97) * w := by
    have h := r6_quad (I := ((-0.255 + 0.1 / 3 - 0.633 * 0.32 * 0.1 - 0.1 ^ 2 * 0.32 / (4 * 0.25)) + 0.32 * (0.2407 * 0.97 + 0 + 1.33))) (J := (0.728 * 1.72 + 0.2407 * 0.8 * 0.565 - (0.75 + 0.97) + 0.32 * (1.055 * 0.97 - 2 * 1.33))) (K := (1.055 * 0.8 * 0.565 + 0.32 * 1.33)) (w := w)
      (by norm_num) (by norm_num) (by norm_num)
    refine lt_of_lt_of_le h (le_of_eq ?_)
    ring
  have c10 : 0 < -0.255 + 0.1 / 3 - 0.633 * 0.2 * 0.1 - 0.1 ^ 2 * 0.2 / (4 * 0.25) + 1 / 6 * (0.3 + 1.2 * 0.97 - (0.8 + 0.604 * 0.2) * 0.1 - 0.067 * max 0 (0.1 - 0.97)) + (0.667 * 1.69 * w + 1.06 * 0.341 * (0.2407 + 1.055 * w) * w + 0 * 0.2 + 2.4 * 0.2 * (1 - w) ^ 2) + 0.97 * (0.2 * (0.2407 + 1.055 * w)) - (0.75 + 0.97) * w := by
    rw [max_eq_left (show (0.1:ℝ) - 0.97 ≤ 0 by norm_num)]
    have h := r6_quad (I := ((-0.255 + 0.1 / 3 - 0.633 * 0.2 * 0.1 - 0.1 ^ 2 * 0.2 / (4 * 0.25) + 1 / 6 * (0.3 + 1.2 * 0.97 - (0.8 + 0.604 * 0.2) * 0.1 - 0.067 * 0)) + 0.2 * (0.2407 * 0.97 + 0 + 2.4))) (J := (0.667 * 1.69 + 0.2407 * 1.06 * 0.341 - (0.75 + 0.97) + 0.2 * (1.055 * 0.97 - 2 * 2.4))) (K := (1.055 * 1.06 * 0.341 + 0.2 * 2.4)) (w := w)
      (by norm_num) (by norm_num) (by norm_num)
    refine lt_of_lt_of_le h (le_of_eq ?_)
    ring
  have c11 : 0 < -0.255 + 0.1 / 3 - 0.633 * 0.32 * 0.1 - 0.1 ^ 2 * 0.32 / (4 * 0.25) + 1 / 6 * (0.3 + 1.2 * 0.97 - (0.8 + 0.604 * 0.32) * 0.1 - 0.067 * max 0 (0.1 - 0.97)) + (0.667 * 1.439 * w + 1.06 * 0.467 * (0.2407 + 1.055 * w) * w + 0 * 0.32 + 2.4 * 0.32 * (1 - w) ^ 2) + 0.97 * (0.32 * (0.2407 + 1.055 * w)) - (0.75 + 0.97) * w := by
    rw [max_eq_left (show (0.1:ℝ) - 0.97 ≤ 0 by norm_num)]
    have h := r6_quad (I := ((-0.255 + 0.1 / 3 - 0.633 * 0.32 * 0.1 - 0.1 ^ 2 * 0.32 / (4 * 0.25) + 1 / 6 * (0.3 + 1.2 * 0.97 - (0.8 + 0.604 * 0.32) * 0.1 - 0.067 * 0)) + 0.32 * (0.2407 * 0.97 + 0 + 2.4))) (J := (0.667 * 1.439 + 0.2407 * 1.06 * 0.467 - (0.75 + 0.97) + 0.32 * (1.055 * 0.97 - 2 * 2.4))) (K := (1.055 * 1.06 * 0.467 + 0.32 * 2.4)) (w := w)
      (by norm_num) (by norm_num) (by norm_num)
    refine lt_of_lt_of_le h (le_of_eq ?_)
    ring
  obtain ⟨r, hr⟩ : ∃ r, r = (q - 0.2) / (0.32 - 0.2) := ⟨_, rfl⟩
  have r0 : 0 ≤ r := by rw [hr]; exact div_nonneg (by linarith) (by norm_num)
  have r1 : r ≤ 1 := by rw [hr, div_le_one (by norm_num)]; linarith
  have eq : q = 0.2 + (0.32 - 0.2) * r := by rw [hr]; ring
  have h := r6_mix t0 t1 (r6_mix r0 r1 c00 c01) (r6_mix r0 r1 c10 c11)
  refine lt_of_lt_of_le h (le_of_eq ?_)
  rw [← hr, max_eq_left (show (0.1:ℝ) - 0.97 ≤ 0 by norm_num), eq]
  ring
lemma r6_fin200 {q w θ : ℝ} (h0 : 0.32 ≤ q) (h1 : q ≤ 0.46) (w0 : 0 ≤ w) (w1 : w ≤ 1) (t0 : 0 ≤ θ) (t1 : θ ≤ 1) :
    0 < -0.255 + 0 / 3 - 0.633 * q * 0 - 0 ^ 2 * q / (4 * 1)
      + θ / 6 * (0.3 + 1.2 * 0.2 - (0.8 + 0.604 * q) * 0 - 0.067 * max 0 (0 - 0.2))
      + ((1 - θ) * (0.6976 * (1.762 + (1.418 - 1.762) * ((q - 0.32) / (0.46 - 0.32))) * w + 0 * (0.565 + (0.678 - 0.565) * ((q - 0.32) / (0.46 - 0.32))) * (0.2407 + 1.055 * w) * w + 0.4536 * q + 0.4032 * q * (1 - w) ^ 2)
        + θ * (0.6592 * (1.459 + (1.266 - 1.459) * ((q - 0.32) / (0.46 - 0.32))) * w + 0 * (0.467 + (0.595 - 0.467) * ((q - 0.32) / (0.46 - 0.32))) * (0.2407 + 1.055 * w) * w + 0.5724 * q + 0.65152 * q * (1 - w) ^ 2))
      + 0.2 * (q * (0.2407 + 1.055 * w)) - (0.75 + 0.2) * w := by
  have c00 : 0 < -0.255 + 0 / 3 - 0.633 * 0.32 * 0 - 0 ^ 2 * 0.32 / (4 * 1) + (0.6976 * 1.762 * w + 0 * 0.565 * (0.2407 + 1.055 * w) * w + 0.4536 * 0.32 + 0.4032 * 0.32 * (1 - w) ^ 2) + 0.2 * (0.32 * (0.2407 + 1.055 * w)) - (0.75 + 0.2) * w := by
    have h := r6_lin (I := ((-0.255 + 0 / 3 - 0.633 * 0.32 * 0 - 0 ^ 2 * 0.32 / (4 * 1)) + 0.32 * (0.2407 * 0.2 + 0.4536 + 0.4032))) (J := (0.6976 * 1.762 + 0.2407 * 0 * 0.565 - (0.75 + 0.2) + 0.32 * (1.055 * 0.2 - 2 * 0.4032))) (K := (1.055 * 0 * 0.565 + 0.32 * 0.4032)) (w := w)
      (by norm_num) (by norm_num) (by norm_num) w0 w1
    refine lt_of_lt_of_le h (le_of_eq ?_)
    ring
  have c01 : 0 < -0.255 + 0 / 3 - 0.633 * 0.46 * 0 - 0 ^ 2 * 0.46 / (4 * 1) + (0.6976 * 1.418 * w + 0 * 0.678 * (0.2407 + 1.055 * w) * w + 0.4536 * 0.46 + 0.4032 * 0.46 * (1 - w) ^ 2) + 0.2 * (0.46 * (0.2407 + 1.055 * w)) - (0.75 + 0.2) * w := by
    have h := r6_quad (I := ((-0.255 + 0 / 3 - 0.633 * 0.46 * 0 - 0 ^ 2 * 0.46 / (4 * 1)) + 0.46 * (0.2407 * 0.2 + 0.4536 + 0.4032))) (J := (0.6976 * 1.418 + 0.2407 * 0 * 0.678 - (0.75 + 0.2) + 0.46 * (1.055 * 0.2 - 2 * 0.4032))) (K := (1.055 * 0 * 0.678 + 0.46 * 0.4032)) (w := w)
      (by norm_num) (by norm_num) (by norm_num)
    refine lt_of_lt_of_le h (le_of_eq ?_)
    ring
  have c10 : 0 < -0.255 + 0 / 3 - 0.633 * 0.32 * 0 - 0 ^ 2 * 0.32 / (4 * 1) + 1 / 6 * (0.3 + 1.2 * 0.2 - (0.8 + 0.604 * 0.32) * 0 - 0.067 * max 0 (0 - 0.2)) + (0.6592 * 1.459 * w + 0 * 0.467 * (0.2407 + 1.055 * w) * w + 0.5724 * 0.32 + 0.65152 * 0.32 * (1 - w) ^ 2) + 0.2 * (0.32 * (0.2407 + 1.055 * w)) - (0.75 + 0.2) * w := by
    rw [max_eq_left (show (0:ℝ) - 0.2 ≤ 0 by norm_num)]
    have h := r6_quad (I := ((-0.255 + 0 / 3 - 0.633 * 0.32 * 0 - 0 ^ 2 * 0.32 / (4 * 1) + 1 / 6 * (0.3 + 1.2 * 0.2 - (0.8 + 0.604 * 0.32) * 0 - 0.067 * 0)) + 0.32 * (0.2407 * 0.2 + 0.5724 + 0.65152))) (J := (0.6592 * 1.459 + 0.2407 * 0 * 0.467 - (0.75 + 0.2) + 0.32 * (1.055 * 0.2 - 2 * 0.65152))) (K := (1.055 * 0 * 0.467 + 0.32 * 0.65152)) (w := w)
      (by norm_num) (by norm_num) (by norm_num)
    refine lt_of_lt_of_le h (le_of_eq ?_)
    ring
  have c11 : 0 < -0.255 + 0 / 3 - 0.633 * 0.46 * 0 - 0 ^ 2 * 0.46 / (4 * 1) + 1 / 6 * (0.3 + 1.2 * 0.2 - (0.8 + 0.604 * 0.46) * 0 - 0.067 * max 0 (0 - 0.2)) + (0.6592 * 1.266 * w + 0 * 0.595 * (0.2407 + 1.055 * w) * w + 0.5724 * 0.46 + 0.65152 * 0.46 * (1 - w) ^ 2) + 0.2 * (0.46 * (0.2407 + 1.055 * w)) - (0.75 + 0.2) * w := by
    rw [max_eq_left (show (0:ℝ) - 0.2 ≤ 0 by norm_num)]
    have h := r6_quad (I := ((-0.255 + 0 / 3 - 0.633 * 0.46 * 0 - 0 ^ 2 * 0.46 / (4 * 1) + 1 / 6 * (0.3 + 1.2 * 0.2 - (0.8 + 0.604 * 0.46) * 0 - 0.067 * 0)) + 0.46 * (0.2407 * 0.2 + 0.5724 + 0.65152))) (J := (0.6592 * 1.266 + 0.2407 * 0 * 0.595 - (0.75 + 0.2) + 0.46 * (1.055 * 0.2 - 2 * 0.65152))) (K := (1.055 * 0 * 0.595 + 0.46 * 0.65152)) (w := w)
      (by norm_num) (by norm_num) (by norm_num)
    refine lt_of_lt_of_le h (le_of_eq ?_)
    ring
  obtain ⟨r, hr⟩ : ∃ r, r = (q - 0.32) / (0.46 - 0.32) := ⟨_, rfl⟩
  have r0 : 0 ≤ r := by rw [hr]; exact div_nonneg (by linarith) (by norm_num)
  have r1 : r ≤ 1 := by rw [hr, div_le_one (by norm_num)]; linarith
  have eq : q = 0.32 + (0.46 - 0.32) * r := by rw [hr]; ring
  have h := r6_mix t0 t1 (r6_mix r0 r1 c00 c01) (r6_mix r0 r1 c10 c11)
  refine lt_of_lt_of_le h (le_of_eq ?_)
  rw [← hr, max_eq_left (show (0:ℝ) - 0.2 ≤ 0 by norm_num), eq]
  ring
lemma r6_fin201 {q w θ : ℝ} (h0 : 0.32 ≤ q) (h1 : q ≤ 0.46) (w0 : 0 ≤ w) (w1 : w ≤ 1) (t0 : 0 ≤ θ) (t1 : θ ≤ 1) :
    0 < -0.255 + 0 / 3 - 0.633 * q * 0 - 0 ^ 2 * q / (4 * 1)
      + θ / 6 * (0.3 + 1.2 * 0.2 - (0.8 + 0.604 * q) * 0 - 0.067 * max 0 (0 - 0.2))
      + ((1 - θ) * (0.807 * (1.762 + (1.418 - 1.762) * ((q - 0.32) / (0.46 - 0.32))) * w + 0.435 * (0.565 + (0.678 - 0.565) * ((q - 0.32) / (0.46 - 0.32))) * (0.2407 + 1.055 * w) * w + 0 * q + 0.96 * q * (1 - w) ^ 2)
        + θ * (0.747 * (1.459 + (1.266 - 1.459) * ((q - 0.32) / (0.46 - 0.32))) * w + 0.577 * (0.467 + (0.595 - 0.467) * ((q - 0.32) / (0.46 - 0.32))) * (0.2407 + 1.055 * w) * w + 0 * q + 1.56 * q * (1 - w) ^ 2))
      + 0.2 * (q * (0.2407 + 1.055 * w)) - (0.75 + 0.2) * w := by
  have c00 : 0 < -0.255 + 0 / 3 - 0.633 * 0.32 * 0 - 0 ^ 2 * 0.32 / (4 * 1) + (0.807 * 1.762 * w + 0.435 * 0.565 * (0.2407 + 1.055 * w) * w + 0 * 0.32 + 0.96 * 0.32 * (1 - w) ^ 2) + 0.2 * (0.32 * (0.2407 + 1.055 * w)) - (0.75 + 0.2) * w := by
    have h := r6_quad (I := ((-0.255 + 0 / 3 - 0.633 * 0.32 * 0 - 0 ^ 2 * 0.32 / (4 * 1)) + 0.32 * (0.2407 * 0.2 + 0 + 0.96))) (J := (0.807 * 1.762 + 0.2407 * 0.435 * 0.565 - (0.75 + 0.2) + 0.32 * (1.055 * 0.2 - 2 * 0.96))) (K := (1.055 * 0.435 * 0.565 + 0.32 * 0.96)) (w := w)
      (by norm_num) (by norm_num) (by norm_num)
    refine lt_of_lt_of_le h (le_of_eq ?_)
    ring
  have c01 : 0 < -0.255 + 0 / 3 - 0.633 * 0.46 * 0 - 0 ^ 2 * 0.46 / (4 * 1) + (0.807 * 1.418 * w + 0.435 * 0.678 * (0.2407 + 1.055 * w) * w + 0 * 0.46 + 0.96 * 0.46 * (1 - w) ^ 2) + 0.2 * (0.46 * (0.2407 + 1.055 * w)) - (0.75 + 0.2) * w := by
    have h := r6_quad (I := ((-0.255 + 0 / 3 - 0.633 * 0.46 * 0 - 0 ^ 2 * 0.46 / (4 * 1)) + 0.46 * (0.2407 * 0.2 + 0 + 0.96))) (J := (0.807 * 1.418 + 0.2407 * 0.435 * 0.678 - (0.75 + 0.2) + 0.46 * (1.055 * 0.2 - 2 * 0.96))) (K := (1.055 * 0.435 * 0.678 + 0.46 * 0.96)) (w := w)
      (by norm_num) (by norm_num) (by norm_num)
    refine lt_of_lt_of_le h (le_of_eq ?_)
    ring
  have c10 : 0 < -0.255 + 0 / 3 - 0.633 * 0.32 * 0 - 0 ^ 2 * 0.32 / (4 * 1) + 1 / 6 * (0.3 + 1.2 * 0.2 - (0.8 + 0.604 * 0.32) * 0 - 0.067 * max 0 (0 - 0.2)) + (0.747 * 1.459 * w + 0.577 * 0.467 * (0.2407 + 1.055 * w) * w + 0 * 0.32 + 1.56 * 0.32 * (1 - w) ^ 2) + 0.2 * (0.32 * (0.2407 + 1.055 * w)) - (0.75 + 0.2) * w := by
    rw [max_eq_left (show (0:ℝ) - 0.2 ≤ 0 by norm_num)]
    have h := r6_quad (I := ((-0.255 + 0 / 3 - 0.633 * 0.32 * 0 - 0 ^ 2 * 0.32 / (4 * 1) + 1 / 6 * (0.3 + 1.2 * 0.2 - (0.8 + 0.604 * 0.32) * 0 - 0.067 * 0)) + 0.32 * (0.2407 * 0.2 + 0 + 1.56))) (J := (0.747 * 1.459 + 0.2407 * 0.577 * 0.467 - (0.75 + 0.2) + 0.32 * (1.055 * 0.2 - 2 * 1.56))) (K := (1.055 * 0.577 * 0.467 + 0.32 * 1.56)) (w := w)
      (by norm_num) (by norm_num) (by norm_num)
    refine lt_of_lt_of_le h (le_of_eq ?_)
    ring
  have c11 : 0 < -0.255 + 0 / 3 - 0.633 * 0.46 * 0 - 0 ^ 2 * 0.46 / (4 * 1) + 1 / 6 * (0.3 + 1.2 * 0.2 - (0.8 + 0.604 * 0.46) * 0 - 0.067 * max 0 (0 - 0.2)) + (0.747 * 1.266 * w + 0.577 * 0.595 * (0.2407 + 1.055 * w) * w + 0 * 0.46 + 1.56 * 0.46 * (1 - w) ^ 2) + 0.2 * (0.46 * (0.2407 + 1.055 * w)) - (0.75 + 0.2) * w := by
    rw [max_eq_left (show (0:ℝ) - 0.2 ≤ 0 by norm_num)]
    have h := r6_quad (I := ((-0.255 + 0 / 3 - 0.633 * 0.46 * 0 - 0 ^ 2 * 0.46 / (4 * 1) + 1 / 6 * (0.3 + 1.2 * 0.2 - (0.8 + 0.604 * 0.46) * 0 - 0.067 * 0)) + 0.46 * (0.2407 * 0.2 + 0 + 1.56))) (J := (0.747 * 1.266 + 0.2407 * 0.577 * 0.595 - (0.75 + 0.2) + 0.46 * (1.055 * 0.2 - 2 * 1.56))) (K := (1.055 * 0.577 * 0.595 + 0.46 * 1.56)) (w := w)
      (by norm_num) (by norm_num) (by norm_num)
    refine lt_of_lt_of_le h (le_of_eq ?_)
    ring
  obtain ⟨r, hr⟩ : ∃ r, r = (q - 0.32) / (0.46 - 0.32) := ⟨_, rfl⟩
  have r0 : 0 ≤ r := by rw [hr]; exact div_nonneg (by linarith) (by norm_num)
  have r1 : r ≤ 1 := by rw [hr, div_le_one (by norm_num)]; linarith
  have eq : q = 0.32 + (0.46 - 0.32) * r := by rw [hr]; ring
  have h := r6_mix t0 t1 (r6_mix r0 r1 c00 c01) (r6_mix r0 r1 c10 c11)
  refine lt_of_lt_of_le h (le_of_eq ?_)
  rw [← hr, max_eq_left (show (0:ℝ) - 0.2 ≤ 0 by norm_num), eq]
  ring
lemma r6_fin202 {q w θ : ℝ} (h0 : 0.32 ≤ q) (h1 : q ≤ 0.46) (w0 : 0 ≤ w) (w1 : w ≤ 1) (t0 : 0 ≤ θ) (t1 : θ ≤ 1) :
    0 < -0.255 + 0 / 3 - 0.633 * q * 0 - 0 ^ 2 * q / (4 * 1)
      + θ / 6 * (0.3 + 1.2 * 0.2 - (0.8 + 0.604 * q) * 0 - 0.067 * max 0 (0 - 0.2))
      + ((1 - θ) * (0.728 * (1.762 + (1.418 - 1.762) * ((q - 0.32) / (0.46 - 0.32))) * w + 0.8 * (0.565 + (0.678 - 0.565) * ((q - 0.32) / (0.46 - 0.32))) * (0.2407 + 1.055 * w) * w + 0 * q + 1.33 * q * (1 - w) ^ 2)
        + θ * (0.667 * (1.459 + (1.266 - 1.459) * ((q - 0.32) / (0.46 - 0.32))) * w + 1.06 * (0.467 + (0.595 - 0.467) * ((q - 0.32) / (0.46 - 0.32))) * (0.2407 + 1.055 * w) * w + 0 * q + 2.18 * q * (1 - w) ^ 2))
      + 0.2 * (q * (0.2407 + 1.055 * w)) - (0.75 + 0.2) * w := by
  have c00 : 0 < -0.255 + 0 / 3 - 0.633 * 0.32 * 0 - 0 ^ 2 * 0.32 / (4 * 1) + (0.728 * 1.762 * w + 0.8 * 0.565 * (0.2407 + 1.055 * w) * w + 0 * 0.32 + 1.33 * 0.32 * (1 - w) ^ 2) + 0.2 * (0.32 * (0.2407 + 1.055 * w)) - (0.75 + 0.2) * w := by
    have h := r6_quad (I := ((-0.255 + 0 / 3 - 0.633 * 0.32 * 0 - 0 ^ 2 * 0.32 / (4 * 1)) + 0.32 * (0.2407 * 0.2 + 0 + 1.33))) (J := (0.728 * 1.762 + 0.2407 * 0.8 * 0.565 - (0.75 + 0.2) + 0.32 * (1.055 * 0.2 - 2 * 1.33))) (K := (1.055 * 0.8 * 0.565 + 0.32 * 1.33)) (w := w)
      (by norm_num) (by norm_num) (by norm_num)
    refine lt_of_lt_of_le h (le_of_eq ?_)
    ring
  have c01 : 0 < -0.255 + 0 / 3 - 0.633 * 0.46 * 0 - 0 ^ 2 * 0.46 / (4 * 1) + (0.728 * 1.418 * w + 0.8 * 0.678 * (0.2407 + 1.055 * w) * w + 0 * 0.46 + 1.33 * 0.46 * (1 - w) ^ 2) + 0.2 * (0.46 * (0.2407 + 1.055 * w)) - (0.75 + 0.2) * w := by
    have h := r6_quad (I := ((-0.255 + 0 / 3 - 0.633 * 0.46 * 0 - 0 ^ 2 * 0.46 / (4 * 1)) + 0.46 * (0.2407 * 0.2 + 0 + 1.33))) (J := (0.728 * 1.418 + 0.2407 * 0.8 * 0.678 - (0.75 + 0.2) + 0.46 * (1.055 * 0.2 - 2 * 1.33))) (K := (1.055 * 0.8 * 0.678 + 0.46 * 1.33)) (w := w)
      (by norm_num) (by norm_num) (by norm_num)
    refine lt_of_lt_of_le h (le_of_eq ?_)
    ring
  have c10 : 0 < -0.255 + 0 / 3 - 0.633 * 0.32 * 0 - 0 ^ 2 * 0.32 / (4 * 1) + 1 / 6 * (0.3 + 1.2 * 0.2 - (0.8 + 0.604 * 0.32) * 0 - 0.067 * max 0 (0 - 0.2)) + (0.667 * 1.459 * w + 1.06 * 0.467 * (0.2407 + 1.055 * w) * w + 0 * 0.32 + 2.18 * 0.32 * (1 - w) ^ 2) + 0.2 * (0.32 * (0.2407 + 1.055 * w)) - (0.75 + 0.2) * w := by
    rw [max_eq_left (show (0:ℝ) - 0.2 ≤ 0 by norm_num)]
    have h := r6_quad (I := ((-0.255 + 0 / 3 - 0.633 * 0.32 * 0 - 0 ^ 2 * 0.32 / (4 * 1) + 1 / 6 * (0.3 + 1.2 * 0.2 - (0.8 + 0.604 * 0.32) * 0 - 0.067 * 0)) + 0.32 * (0.2407 * 0.2 + 0 + 2.18))) (J := (0.667 * 1.459 + 0.2407 * 1.06 * 0.467 - (0.75 + 0.2) + 0.32 * (1.055 * 0.2 - 2 * 2.18))) (K := (1.055 * 1.06 * 0.467 + 0.32 * 2.18)) (w := w)
      (by norm_num) (by norm_num) (by norm_num)
    refine lt_of_lt_of_le h (le_of_eq ?_)
    ring
  have c11 : 0 < -0.255 + 0 / 3 - 0.633 * 0.46 * 0 - 0 ^ 2 * 0.46 / (4 * 1) + 1 / 6 * (0.3 + 1.2 * 0.2 - (0.8 + 0.604 * 0.46) * 0 - 0.067 * max 0 (0 - 0.2)) + (0.667 * 1.266 * w + 1.06 * 0.595 * (0.2407 + 1.055 * w) * w + 0 * 0.46 + 2.18 * 0.46 * (1 - w) ^ 2) + 0.2 * (0.46 * (0.2407 + 1.055 * w)) - (0.75 + 0.2) * w := by
    rw [max_eq_left (show (0:ℝ) - 0.2 ≤ 0 by norm_num)]
    have h := r6_quad (I := ((-0.255 + 0 / 3 - 0.633 * 0.46 * 0 - 0 ^ 2 * 0.46 / (4 * 1) + 1 / 6 * (0.3 + 1.2 * 0.2 - (0.8 + 0.604 * 0.46) * 0 - 0.067 * 0)) + 0.46 * (0.2407 * 0.2 + 0 + 2.18))) (J := (0.667 * 1.266 + 0.2407 * 1.06 * 0.595 - (0.75 + 0.2) + 0.46 * (1.055 * 0.2 - 2 * 2.18))) (K := (1.055 * 1.06 * 0.595 + 0.46 * 2.18)) (w := w)
      (by norm_num) (by norm_num) (by norm_num)
    refine lt_of_lt_of_le h (le_of_eq ?_)
    ring
  obtain ⟨r, hr⟩ : ∃ r, r = (q - 0.32) / (0.46 - 0.32) := ⟨_, rfl⟩
  have r0 : 0 ≤ r := by rw [hr]; exact div_nonneg (by linarith) (by norm_num)
  have r1 : r ≤ 1 := by rw [hr, div_le_one (by norm_num)]; linarith
  have eq : q = 0.32 + (0.46 - 0.32) * r := by rw [hr]; ring
  have h := r6_mix t0 t1 (r6_mix r0 r1 c00 c01) (r6_mix r0 r1 c10 c11)
  refine lt_of_lt_of_le h (le_of_eq ?_)
  rw [← hr, max_eq_left (show (0:ℝ) - 0.2 ≤ 0 by norm_num), eq]
  ring
lemma r6_fin210 {q w θ : ℝ} (h0 : 0.32 ≤ q) (h1 : q ≤ 0.46) (w0 : 0 ≤ w) (w1 : w ≤ 1) (t0 : 0 ≤ θ) (t1 : θ ≤ 1) :
    0 < -0.255 + 0 / 3 - 0.633 * q * 0 - 0 ^ 2 * q / (4 * 1)
      + θ / 6 * (0.3 + 1.2 * 0.97 - (0.8 + 0.604 * q) * 0 - 0.067 * max 0 (0 - 0.97))
      + ((1 - θ) * (0.981 * (1.762 + (1.418 - 1.762) * ((q - 0.32) / (0.46 - 0.32))) * w + 0 * (0.565 + (0.678 - 0.565) * ((q - 0.32) / (0.46 - 0.32))) * (0.2407 + 1.055 * w) * w + 0.126 * q + 0.567 * q * (1 - w) ^ 2)
        + θ * (0.927 * (1.459 + (1.266 - 1.459) * ((q - 0.32) / (0.46 - 0.32))) * w + 0 * (0.467 + (0.595 - 0.467) * ((q - 0.32) / (0.46 - 0.32))) * (0.2407 + 1.055 * w) * w + 0.159 * q + 0.9162 * q * (1 - w) ^ 2))
      + 0.97 * (q * (0.2407 + 1.055 * w)) - (0.75 + 0.97) * w := by
  have c00 : 0 < -0.255 + 0 / 3 - 0.633 * 0.32 * 0 - 0 ^ 2 * 0.32 / (4 * 1) + (0.981 * 1.762 * w + 0 * 0.565 * (0.2407 + 1.055 * w) * w + 0.126 * 0.32 + 0.567 * 0.32 * (1 - w) ^ 2) + 0.97 * (0.32 * (0.2407 + 1.055 * w)) - (0.75 + 0.97) * w := by
    have h := r6_quad (I := ((-0.255 + 0 / 3 - 0.633 * 0.32 * 0 - 0 ^ 2 * 0.32 / (4 * 1)) + 0.32 * (0.2407 * 0.97 + 0.126 + 0.567))) (J := (0.981 * 1.762 + 0.2407 * 0 * 0.565 - (0.75 + 0.97) + 0.32 * (1.055 * 0.97 - 2 * 0.567))) (K := (1.055 * 0 * 0.565 + 0.32 * 0.567)) (w := w)
      (by norm_num) (by norm_num) (by norm_num)
    refine lt_of_lt_of_le h (le_of_eq ?_)
    ring
  have c01 : 0 < -0.255 + 0 / 3 - 0.633 * 0.46 * 0 - 0 ^ 2 * 0.46 / (4 * 1) + (0.981 * 1.418 * w + 0 * 0.678 * (0.2407 + 1.055 * w) * w + 0.126 * 0.46 + 0.567 * 0.46 * (1 - w) ^ 2) + 0.97 * (0.46 * (0.2407 + 1.055 * w)) - (0.75 + 0.97) * w := by
    have h := r6_quad (I := ((-0.255 + 0 / 3 - 0.633 * 0.46 * 0 - 0 ^ 2 * 0.46 / (4 * 1)) + 0.46 * (0.2407 * 0.97 + 0.126 + 0.567))) (J := (0.981 * 1.418 + 0.2407 * 0 * 0.678 - (0.75 + 0.97) + 0.46 * (1.055 * 0.97 - 2 * 0.567))) (K := (1.055 * 0 * 0.678 + 0.46 * 0.567)) (w := w)
      (by norm_num) (by norm_num) (by norm_num)
    refine lt_of_lt_of_le h (le_of_eq ?_)
    ring
  have c10 : 0 < -0.255 + 0 / 3 - 0.633 * 0.32 * 0 - 0 ^ 2 * 0.32 / (4 * 1) + 1 / 6 * (0.3 + 1.2 * 0.97 - (0.8 + 0.604 * 0.32) * 0 - 0.067 * max 0 (0 - 0.97)) + (0.927 * 1.459 * w + 0 * 0.467 * (0.2407 + 1.055 * w) * w + 0.159 * 0.32 + 0.9162 * 0.32 * (1 - w) ^ 2) + 0.97 * (0.32 * (0.2407 + 1.055 * w)) - (0.75 + 0.97) * w := by
    rw [max_eq_left (show (0:ℝ) - 0.97 ≤ 0 by norm_num)]
    have h := r6_quad (I := ((-0.255 + 0 / 3 - 0.633 * 0.32 * 0 - 0 ^ 2 * 0.32 / (4 * 1) + 1 / 6 * (0.3 + 1.2 * 0.97 - (0.8 + 0.604 * 0.32) * 0 - 0.067 * 0)) + 0.32 * (0.2407 * 0.97 + 0.159 + 0.9162))) (J := (0.927 * 1.459 + 0.2407 * 0 * 0.467 - (0.75 + 0.97) + 0.32 * (1.055 * 0.97 - 2 * 0.9162))) (K := (1.055 * 0 * 0.467 + 0.32 * 0.9162)) (w := w)
      (by norm_num) (by norm_num) (by norm_num)
    refine lt_of_lt_of_le h (le_of_eq ?_)
    ring
  have c11 : 0 < -0.255 + 0 / 3 - 0.633 * 0.46 * 0 - 0 ^ 2 * 0.46 / (4 * 1) + 1 / 6 * (0.3 + 1.2 * 0.97 - (0.8 + 0.604 * 0.46) * 0 - 0.067 * max 0 (0 - 0.97)) + (0.927 * 1.266 * w + 0 * 0.595 * (0.2407 + 1.055 * w) * w + 0.159 * 0.46 + 0.9162 * 0.46 * (1 - w) ^ 2) + 0.97 * (0.46 * (0.2407 + 1.055 * w)) - (0.75 + 0.97) * w := by
    rw [max_eq_left (show (0:ℝ) - 0.97 ≤ 0 by norm_num)]
    have h := r6_quad (I := ((-0.255 + 0 / 3 - 0.633 * 0.46 * 0 - 0 ^ 2 * 0.46 / (4 * 1) + 1 / 6 * (0.3 + 1.2 * 0.97 - (0.8 + 0.604 * 0.46) * 0 - 0.067 * 0)) + 0.46 * (0.2407 * 0.97 + 0.159 + 0.9162))) (J := (0.927 * 1.266 + 0.2407 * 0 * 0.595 - (0.75 + 0.97) + 0.46 * (1.055 * 0.97 - 2 * 0.9162))) (K := (1.055 * 0 * 0.595 + 0.46 * 0.9162)) (w := w)
      (by norm_num) (by norm_num) (by norm_num)
    refine lt_of_lt_of_le h (le_of_eq ?_)
    ring
  obtain ⟨r, hr⟩ : ∃ r, r = (q - 0.32) / (0.46 - 0.32) := ⟨_, rfl⟩
  have r0 : 0 ≤ r := by rw [hr]; exact div_nonneg (by linarith) (by norm_num)
  have r1 : r ≤ 1 := by rw [hr, div_le_one (by norm_num)]; linarith
  have eq : q = 0.32 + (0.46 - 0.32) * r := by rw [hr]; ring
  have h := r6_mix t0 t1 (r6_mix r0 r1 c00 c01) (r6_mix r0 r1 c10 c11)
  refine lt_of_lt_of_le h (le_of_eq ?_)
  rw [← hr, max_eq_left (show (0:ℝ) - 0.97 ≤ 0 by norm_num), eq]
  ring
lemma r6_fin211 {q w θ : ℝ} (h0 : 0.32 ≤ q) (h1 : q ≤ 0.46) (w0 : 0 ≤ w) (w1 : w ≤ 1) (t0 : 0 ≤ θ) (t1 : θ ≤ 1) :
    0 < -0.255 + 0 / 3 - 0.633 * q * 0 - 0 ^ 2 * q / (4 * 1)
      + θ / 6 * (0.3 + 1.2 * 0.97 - (0.8 + 0.604 * q) * 0 - 0.067 * max 0 (0 - 0.97))
      + ((1 - θ) * (0.807 * (1.762 + (1.418 - 1.762) * ((q - 0.32) / (0.46 - 0.32))) * w + 0.435 * (0.565 + (0.678 - 0.565) * ((q - 0.32) / (0.46 - 0.32))) * (0.2407 + 1.055 * w) * w + 0 * q + 0.96 * q * (1 - w) ^ 2)
        + θ * (0.747 * (1.459 + (1.266 - 1.459) * ((q - 0.32) / (0.46 - 0.32))) * w + 0.577 * (0.467 + (0.595 - 0.467) * ((q - 0.32) / (0.46 - 0.32))) * (0.2407 + 1.055 * w) * w + 0 * q + 1.56 * q * (1 - w) ^ 2))
      + 0.97 * (q * (0.2407 + 1.055 * w)) - (0.75 + 0.97) * w := by
  have c00 : 0 < -0.255 + 0 / 3 - 0.633 * 0.32 * 0 - 0 ^ 2 * 0.32 / (4 * 1) + (0.807 * 1.762 * w + 0.435 * 0.565 * (0.2407 + 1.055 * w) * w + 0 * 0.32 + 0.96 * 0.32 * (1 - w) ^ 2) + 0.97 * (0.32 * (0.2407 + 1.055 * w)) - (0.75 + 0.97) * w := by
    have h := r6_quad (I := ((-0.255 + 0 / 3 - 0.633 * 0.32 * 0 - 0 ^ 2 * 0.32 / (4 * 1)) + 0.32 * (0.2407 * 0.97 + 0 + 0.96))) (J := (0.807 * 1.762 + 0.2407 * 0.435 * 0.565 - (0.75 + 0.97) + 0.32 * (1.055 * 0.97 - 2 * 0.96))) (K := (1.055 * 0.435 * 0.565 + 0.32 * 0.96)) (w := w)
      (by norm_num) (by norm_num) (by norm_num)
    refine lt_of_lt_of_le h (le_of_eq ?_)
    ring
  have c01 : 0 < -0.255 + 0 / 3 - 0.633 * 0.46 * 0 - 0 ^ 2 * 0.46 / (4 * 1) + (0.807 * 1.418 * w + 0.435 * 0.678 * (0.2407 + 1.055 * w) * w + 0 * 0.46 + 0.96 * 0.46 * (1 - w) ^ 2) + 0.97 * (0.46 * (0.2407 + 1.055 * w)) - (0.75 + 0.97) * w := by
    have h := r6_quad (I := ((-0.255 + 0 / 3 - 0.633 * 0.46 * 0 - 0 ^ 2 * 0.46 / (4 * 1)) + 0.46 * (0.2407 * 0.97 + 0 + 0.96))) (J := (0.807 * 1.418 + 0.2407 * 0.435 * 0.678 - (0.75 + 0.97) + 0.46 * (1.055 * 0.97 - 2 * 0.96))) (K := (1.055 * 0.435 * 0.678 + 0.46 * 0.96)) (w := w)
      (by norm_num) (by norm_num) (by norm_num)
    refine lt_of_lt_of_le h (le_of_eq ?_)
    ring
  have c10 : 0 < -0.255 + 0 / 3 - 0.633 * 0.32 * 0 - 0 ^ 2 * 0.32 / (4 * 1) + 1 / 6 * (0.3 + 1.2 * 0.97 - (0.8 + 0.604 * 0.32) * 0 - 0.067 * max 0 (0 - 0.97)) + (0.747 * 1.459 * w + 0.577 * 0.467 * (0.2407 + 1.055 * w) * w + 0 * 0.32 + 1.56 * 0.32 * (1 - w) ^ 2) + 0.97 * (0.32 * (0.2407 + 1.055 * w)) - (0.75 + 0.97) * w := by
    rw [max_eq_left (show (0:ℝ) - 0.97 ≤ 0 by norm_num)]
    have h := r6_quad (I := ((-0.255 + 0 / 3 - 0.633 * 0.32 * 0 - 0 ^ 2 * 0.32 / (4 * 1) + 1 / 6 * (0.3 + 1.2 * 0.97 - (0.8 + 0.604 * 0.32) * 0 - 0.067 * 0)) + 0.32 * (0.2407 * 0.97 + 0 + 1.56))) (J := (0.747 * 1.459 + 0.2407 * 0.577 * 0.467 - (0.75 + 0.97) + 0.32 * (1.055 * 0.97 - 2 * 1.56))) (K := (1.055 * 0.577 * 0.467 + 0.32 * 1.56)) (w := w)
      (by norm_num) (by norm_num) (by norm_num)
    refine lt_of_lt_of_le h (le_of_eq ?_)
    ring
  have c11 : 0 < -0.255 + 0 / 3 - 0.633 * 0.46 * 0 - 0 ^ 2 * 0.46 / (4 * 1) + 1 / 6 * (0.3 + 1.2 * 0.97 - (0.8 + 0.604 * 0.46) * 0 - 0.067 * max 0 (0 - 0.97)) + (0.747 * 1.266 * w + 0.577 * 0.595 * (0.2407 + 1.055 * w) * w + 0 * 0.46 + 1.56 * 0.46 * (1 - w) ^ 2) + 0.97 * (0.46 * (0.2407 + 1.055 * w)) - (0.75 + 0.97) * w := by
    rw [max_eq_left (show (0:ℝ) - 0.97 ≤ 0 by norm_num)]
    have h := r6_quad (I := ((-0.255 + 0 / 3 - 0.633 * 0.46 * 0 - 0 ^ 2 * 0.46 / (4 * 1) + 1 / 6 * (0.3 + 1.2 * 0.97 - (0.8 + 0.604 * 0.46) * 0 - 0.067 * 0)) + 0.46 * (0.2407 * 0.97 + 0 + 1.56))) (J := (0.747 * 1.266 + 0.2407 * 0.577 * 0.595 - (0.75 + 0.97) + 0.46 * (1.055 * 0.97 - 2 * 1.56))) (K := (1.055 * 0.577 * 0.595 + 0.46 * 1.56)) (w := w)
      (by norm_num) (by norm_num) (by norm_num)
    refine lt_of_lt_of_le h (le_of_eq ?_)
    ring
  obtain ⟨r, hr⟩ : ∃ r, r = (q - 0.32) / (0.46 - 0.32) := ⟨_, rfl⟩
  have r0 : 0 ≤ r := by rw [hr]; exact div_nonneg (by linarith) (by norm_num)
  have r1 : r ≤ 1 := by rw [hr, div_le_one (by norm_num)]; linarith
  have eq : q = 0.32 + (0.46 - 0.32) * r := by rw [hr]; ring
  have h := r6_mix t0 t1 (r6_mix r0 r1 c00 c01) (r6_mix r0 r1 c10 c11)
  refine lt_of_lt_of_le h (le_of_eq ?_)
  rw [← hr, max_eq_left (show (0:ℝ) - 0.97 ≤ 0 by norm_num), eq]
  ring
lemma r6_fin212 {q w θ : ℝ} (h0 : 0.32 ≤ q) (h1 : q ≤ 0.46) (w0 : 0 ≤ w) (w1 : w ≤ 1) (t0 : 0 ≤ θ) (t1 : θ ≤ 1) :
    0 < -0.255 + 0 / 3 - 0.633 * q * 0 - 0 ^ 2 * q / (4 * 1)
      + θ / 6 * (0.3 + 1.2 * 0.97 - (0.8 + 0.604 * q) * 0 - 0.067 * max 0 (0 - 0.97))
      + ((1 - θ) * (0.728 * (1.762 + (1.418 - 1.762) * ((q - 0.32) / (0.46 - 0.32))) * w + 0.8 * (0.565 + (0.678 - 0.565) * ((q - 0.32) / (0.46 - 0.32))) * (0.2407 + 1.055 * w) * w + 0 * q + 1.33 * q * (1 - w) ^ 2)
        + θ * (0.667 * (1.459 + (1.266 - 1.459) * ((q - 0.32) / (0.46 - 0.32))) * w + 1.06 * (0.467 + (0.595 - 0.467) * ((q - 0.32) / (0.46 - 0.32))) * (0.2407 + 1.055 * w) * w + 0 * q + 2.18 * q * (1 - w) ^ 2))
      + 0.97 * (q * (0.2407 + 1.055 * w)) - (0.75 + 0.97) * w := by
  have c00 : 0 < -0.255 + 0 / 3 - 0.633 * 0.32 * 0 - 0 ^ 2 * 0.32 / (4 * 1) + (0.728 * 1.762 * w + 0.8 * 0.565 * (0.2407 + 1.055 * w) * w + 0 * 0.32 + 1.33 * 0.32 * (1 - w) ^ 2) + 0.97 * (0.32 * (0.2407 + 1.055 * w)) - (0.75 + 0.97) * w := by
    have h := r6_quad (I := ((-0.255 + 0 / 3 - 0.633 * 0.32 * 0 - 0 ^ 2 * 0.32 / (4 * 1)) + 0.32 * (0.2407 * 0.97 + 0 + 1.33))) (J := (0.728 * 1.762 + 0.2407 * 0.8 * 0.565 - (0.75 + 0.97) + 0.32 * (1.055 * 0.97 - 2 * 1.33))) (K := (1.055 * 0.8 * 0.565 + 0.32 * 1.33)) (w := w)
      (by norm_num) (by norm_num) (by norm_num)
    refine lt_of_lt_of_le h (le_of_eq ?_)
    ring
  have c01 : 0 < -0.255 + 0 / 3 - 0.633 * 0.46 * 0 - 0 ^ 2 * 0.46 / (4 * 1) + (0.728 * 1.418 * w + 0.8 * 0.678 * (0.2407 + 1.055 * w) * w + 0 * 0.46 + 1.33 * 0.46 * (1 - w) ^ 2) + 0.97 * (0.46 * (0.2407 + 1.055 * w)) - (0.75 + 0.97) * w := by
    have h := r6_quad (I := ((-0.255 + 0 / 3 - 0.633 * 0.46 * 0 - 0 ^ 2 * 0.46 / (4 * 1)) + 0.46 * (0.2407 * 0.97 + 0 + 1.33))) (J := (0.728 * 1.418 + 0.2407 * 0.8 * 0.678 - (0.75 + 0.97) + 0.46 * (1.055 * 0.97 - 2 * 1.33))) (K := (1.055 * 0.8 * 0.678 + 0.46 * 1.33)) (w := w)
      (by norm_num) (by norm_num) (by norm_num)
    refine lt_of_lt_of_le h (le_of_eq ?_)
    ring
  have c10 : 0 < -0.255 + 0 / 3 - 0.633 * 0.32 * 0 - 0 ^ 2 * 0.32 / (4 * 1) + 1 / 6 * (0.3 + 1.2 * 0.97 - (0.8 + 0.604 * 0.32) * 0 - 0.067 * max 0 (0 - 0.97)) + (0.667 * 1.459 * w + 1.06 * 0.467 * (0.2407 + 1.055 * w) * w + 0 * 0.32 + 2.18 * 0.32 * (1 - w) ^ 2) + 0.97 * (0.32 * (0.2407 + 1.055 * w)) - (0.75 + 0.97) * w := by
    rw [max_eq_left (show (0:ℝ) - 0.97 ≤ 0 by norm_num)]
    have h := r6_quad (I := ((-0.255 + 0 / 3 - 0.633 * 0.32 * 0 - 0 ^ 2 * 0.32 / (4 * 1) + 1 / 6 * (0.3 + 1.2 * 0.97 - (0.8 + 0.604 * 0.32) * 0 - 0.067 * 0)) + 0.32 * (0.2407 * 0.97 + 0 + 2.18))) (J := (0.667 * 1.459 + 0.2407 * 1.06 * 0.467 - (0.75 + 0.97) + 0.32 * (1.055 * 0.97 - 2 * 2.18))) (K := (1.055 * 1.06 * 0.467 + 0.32 * 2.18)) (w := w)
      (by norm_num) (by norm_num) (by norm_num)
    refine lt_of_lt_of_le h (le_of_eq ?_)
    ring
  have c11 : 0 < -0.255 + 0 / 3 - 0.633 * 0.46 * 0 - 0 ^ 2 * 0.46 / (4 * 1) + 1 / 6 * (0.3 + 1.2 * 0.97 - (0.8 + 0.604 * 0.46) * 0 - 0.067 * max 0 (0 - 0.97)) + (0.667 * 1.266 * w + 1.06 * 0.595 * (0.2407 + 1.055 * w) * w + 0 * 0.46 + 2.18 * 0.46 * (1 - w) ^ 2) + 0.97 * (0.46 * (0.2407 + 1.055 * w)) - (0.75 + 0.97) * w := by
    rw [max_eq_left (show (0:ℝ) - 0.97 ≤ 0 by norm_num)]
    have h := r6_quad (I := ((-0.255 + 0 / 3 - 0.633 * 0.46 * 0 - 0 ^ 2 * 0.46 / (4 * 1) + 1 / 6 * (0.3 + 1.2 * 0.97 - (0.8 + 0.604 * 0.46) * 0 - 0.067 * 0)) + 0.46 * (0.2407 * 0.97 + 0 + 2.18))) (J := (0.667 * 1.266 + 0.2407 * 1.06 * 0.595 - (0.75 + 0.97) + 0.46 * (1.055 * 0.97 - 2 * 2.18))) (K := (1.055 * 1.06 * 0.595 + 0.46 * 2.18)) (w := w)
      (by norm_num) (by norm_num) (by norm_num)
    refine lt_of_lt_of_le h (le_of_eq ?_)
    ring
  obtain ⟨r, hr⟩ : ∃ r, r = (q - 0.32) / (0.46 - 0.32) := ⟨_, rfl⟩
  have r0 : 0 ≤ r := by rw [hr]; exact div_nonneg (by linarith) (by norm_num)
  have r1 : r ≤ 1 := by rw [hr, div_le_one (by norm_num)]; linarith
  have eq : q = 0.32 + (0.46 - 0.32) * r := by rw [hr]; ring
  have h := r6_mix t0 t1 (r6_mix r0 r1 c00 c01) (r6_mix r0 r1 c10 c11)
  refine lt_of_lt_of_le h (le_of_eq ?_)
  rw [← hr, max_eq_left (show (0:ℝ) - 0.97 ≤ 0 by norm_num), eq]
  ring

end
end Smol1
