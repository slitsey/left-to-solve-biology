import Pos.S15Ic
/-! S15 profile estimates, part d: the two peaks of ASCENT-LOWER (the vertex checks of the table). -/
open MeasureTheory Set Filter Topology Real Bio.smoluchowski_self_similar_uniqueness
namespace Smol1
noncomputable section

/-- one vertex: `H < L` from four logarithm bounds -/
lemma si_vert {T α μ Q n M u1 u2 v3 v4 : ℝ} (T0 : 0 < T) (α0 : 0 < α) (μ0 : 0 < μ) (Q0 : 0 < Q)
    (TQ : 0 < T - α * Q) (M0 : 0 < M) (M1 : M < 1) (n0 : 0 ≤ n) (n1 : n ≤ 1)
    (h1 : log (T / ((1 + α * μ) * (T - α * Q))) ≤ u1) (h2 : u2 ≤ log (Q * (1 + α * μ) / (μ * T)))
    (h3 : v3 ≤ log (0.6 / (1 - M))) (h4 : log (M / 0.4) ≤ v4)
    (num : u1 / α - μ * u2 < (1 - n) * v3 - n * v4 - 0.002) :
    si_H T α μ Q - si_Lp n M < 0 := by
  rw [← si_H_eq T0 α0 μ0 Q0 TQ]
  rw [log_div (by norm_num) (by linarith)] at h3
  rw [log_div M0.ne' (by norm_num)] at h4
  have a := mul_le_mul_of_nonneg_left h1 (show 0 ≤ 1 / α by positivity)
  have b := mul_le_mul_of_nonneg_left h2 μ0.le
  have c := mul_le_mul_of_nonneg_left h3 (show 0 ≤ 1 - n by linarith)
  have d := mul_le_mul_of_nonneg_left h4 n0
  have e : 1 / α * u1 = u1 / α := by ring
  unfold si_Lp
  linarith
/-- a vertex at `b = 0` -/
lemma si_vert0 {T α Q n M u1 v3 v4 : ℝ} (T0 : 0 < T) (α0 : 0 < α) (TQ : 0 < T - α * Q) (M0 : 0 < M) (M1 : M < 1)
    (n0 : 0 ≤ n) (n1 : n ≤ 1) (h1 : log (T / (T - α * Q)) ≤ u1)
    (h3 : v3 ≤ log (0.6 / (1 - M))) (h4 : log (M / 0.4) ≤ v4) (num : u1 / α < (1 - n) * v3 - n * v4 - 0.002) :
    si_H T α 0 Q - si_Lp n M < 0 := by
  have e : si_H T α 0 Q = 1 / α * log (T / (T - α * Q)) := by
    rw [log_div T0.ne' TQ.ne']; simp [si_H]
  rw [e]
  rw [log_div (by norm_num) (by linarith)] at h3
  rw [log_div M0.ne' (by norm_num)] at h4
  have a := mul_le_mul_of_nonneg_left h1 (show 0 ≤ 1 / α by positivity)
  have c := mul_le_mul_of_nonneg_left h3 (show 0 ≤ 1 - n by linarith)
  have d := mul_le_mul_of_nonneg_left h4 n0
  have e' : 1 / α * u1 = u1 / α := by ring
  unfold si_Lp
  linarith

/-- `log y = log 2 + log (y/2)` for the larger ratios -/
lemma si_lub2 {y c : ℝ} (y2 : 2 ≤ y) (h : log (y / 2) ≤ c - 0.6931471808) : log y ≤ c := by
  have e : log y = log 2 + log (y / 2) := by
    rw [← log_mul two_ne_zero (by linarith : y / 2 ≠ 0)]; congr 1; ring
  have := log_two_lt_d9
  linarith
lemma si_llb2 {y c : ℝ} (y2 : 2 ≤ y) (h : c - 0.6931471803 ≤ log (y / 2)) : c ≤ log y := by
  have e : log y = log 2 + log (y / 2) := by
    rw [← log_mul two_ne_zero (by linarith : y / 2 ≠ 0)]; congr 1; ring
  have := log_two_gt_d9
  linarith

/-! ### the vertices -/
lemma si_vA1 : si_H 0.877 0.858 (1.64 * 0.125) 0.333 - si_Lp 0.125 0.490 < 0 := by
  refine si_vert (u1 := log (0.877 / ((1 + 0.858 * (1.64 * 0.125)) * (0.877 - 0.858 * 0.333))))
    (u2 := log (0.333 * (1 + 0.858 * (1.64 * 0.125)) / (1.64 * 0.125 * 0.877)))
    (v3 := log (0.6 / (1 - 0.490))) (v4 := log (0.490 / 0.4))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) le_rfl le_rfl le_rfl le_rfl ?_
  have h1 : log (0.877 / ((1 + 0.858 * (1.64 * 0.125)) * (0.877 - 0.858 * 0.333)) : ℝ) ≤ 0.23219 :=
    si_lub (by norm_num) (by norm_num)
  have h2 : (0.77715:ℝ) ≤ log (0.333 * (1 + 0.858 * (1.64 * 0.125)) / (1.64 * 0.125 * 0.877)) :=
    si_llb (by norm_num) (by norm_num)
  have h3 : (0.16251:ℝ) ≤ log (0.6 / (1 - 0.490)) := si_llb (by norm_num) (by norm_num)
  have h4 : log (0.490 / 0.4 : ℝ) ≤ 0.20295 := si_lub (by norm_num) (by norm_num)
  norm_num at h1 h2 h3 h4 ⊢
  linarith
lemma si_vA2 : si_H 0.877 0.858 (1.64 * 0.1) 0.323 - si_Lp 0.1 0.5015 < 0 := by
  refine si_vert (u1 := log (0.877 / ((1 + 0.858 * (1.64 * 0.1)) * (0.877 - 0.858 * 0.323))))
    (u2 := log (0.323 * (1 + 0.858 * (1.64 * 0.1)) / (1.64 * 0.1 * 0.877)))
    (v3 := log (0.6 / (1 - 0.5015))) (v4 := log (0.5015 / 0.4))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) le_rfl le_rfl le_rfl le_rfl ?_
  have h1 : log (0.877 / ((1 + 0.858 * (1.64 * 0.1)) * (0.877 - 0.858 * 0.323)) : ℝ) ≤ 0.24815 :=
    si_lub (by norm_num) (by norm_num)
  have h2 : (0.93840:ℝ) ≤ log (0.323 * (1 + 0.858 * (1.64 * 0.1)) / (1.64 * 0.1 * 0.877)) :=
    si_llb2 (by norm_num) (si_llb (by norm_num) (by norm_num))
  have h3 : (0.18531:ℝ) ≤ log (0.6 / (1 - 0.5015)) := si_llb (by norm_num) (by norm_num)
  have h4 : log (0.5015 / 0.4 : ℝ) ≤ 0.22615 := si_lub (by norm_num) (by norm_num)
  norm_num at h1 h2 h3 h4 ⊢
  linarith
lemma si_vA3 : si_H 0.877 0.858 0 0.341 - si_Lp 0.1 0.6745 < 0 := by
  have h1 : log (0.877 / (0.877 - 0.858 * 0.341) : ℝ) ≤ 0.40630 := si_lub (by norm_num) (by norm_num)
  have h3 : (0.61150:ℝ) ≤ log (0.6 / (1 - 0.6745)) := si_llb (by norm_num) (by norm_num)
  have h4 : log (0.6745 / 0.4 : ℝ) ≤ 0.52251 := si_lub (by norm_num) (by norm_num)
  exact si_vert0 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    h1 h3 h4 (by norm_num)
lemma si_vB1 : si_H 0.853 0.828 (1.64 * 0.13) 0.354 - si_Lp 0.15 0.516 < 0 := by
  refine si_vert (u1 := log (0.853 / ((1 + 0.828 * (1.64 * 0.13)) * (0.853 - 0.828 * 0.354))))
    (u2 := log (0.354 * (1 + 0.828 * (1.64 * 0.13)) / (1.64 * 0.13 * 0.853)))
    (v3 := log (0.6 / (1 - 0.516))) (v4 := log (0.516 / 0.4))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) le_rfl le_rfl le_rfl le_rfl ?_
  have h1 : log (0.853 / ((1 + 0.828 * (1.64 * 0.13)) * (0.853 - 0.828 * 0.354)) : ℝ) ≤ 0.25846 :=
    si_lub (by norm_num) (by norm_num)
  have h2 : (0.82800:ℝ) ≤ log (0.354 * (1 + 0.828 * (1.64 * 0.13)) / (1.64 * 0.13 * 0.853)) :=
    si_llb2 (by norm_num) (si_llb (by norm_num) (by norm_num))
  have h3 : (0.21480:ℝ) ≤ log (0.6 / (1 - 0.516)) := si_llb (by norm_num) (by norm_num)
  have h4 : log (0.516 / 0.4 : ℝ) ≤ 0.25465 := si_lub (by norm_num) (by norm_num)
  norm_num at h1 h2 h3 h4 ⊢
  linarith
lemma si_vB2 : si_H 0.853 0.828 (1.64 * 0.13) 0.34075 - si_Lp 0.125 0.49975 < 0 := by
  refine si_vert (u1 := log (0.853 / ((1 + 0.828 * (1.64 * 0.13)) * (0.853 - 0.828 * 0.34075))))
    (u2 := log (0.34075 * (1 + 0.828 * (1.64 * 0.13)) / (1.64 * 0.13 * 0.853)))
    (v3 := log (0.6 / (1 - 0.49975))) (v4 := log (0.49975 / 0.4))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) le_rfl le_rfl le_rfl le_rfl ?_
  have h1 : log (0.853 / ((1 + 0.828 * (1.64 * 0.13)) * (0.853 - 0.828 * 0.34075)) : ℝ) ≤ 0.23906 :=
    si_lub (by norm_num) (by norm_num)
  have h2 : (0.78980:ℝ) ≤ log (0.34075 * (1 + 0.828 * (1.64 * 0.13)) / (1.64 * 0.13 * 0.853)) :=
    si_llb2 (by norm_num) (si_llb (by norm_num) (by norm_num))
  have h3 : (0.18181:ℝ) ≤ log (0.6 / (1 - 0.49975)) := si_llb (by norm_num) (by norm_num)
  have h4 : log (0.49975 / 0.4 : ℝ) ≤ 0.22266 := si_lub (by norm_num) (by norm_num)
  norm_num at h1 h2 h3 h4 ⊢
  linarith
lemma si_vB3 : si_H 0.853 0.828 0 0.3761 - si_Lp 0.15 0.724 < 0 := by
  have h1 : log (0.853 / (0.853 - 0.828 * 0.3761) : ℝ) ≤ 0.45440 := si_lub (by norm_num) (by norm_num)
  have h3 : (0.77650:ℝ) ≤ log (0.6 / (1 - 0.724)) := si_llb2 (by norm_num) (si_llb (by norm_num) (by norm_num))
  have h4 : log (0.724 / 0.4 : ℝ) ≤ 0.59340 := si_lub (by norm_num) (by norm_num)
  exact si_vert0 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    h1 h3 h4 (by norm_num)
lemma si_vB4 : si_H 0.853 0.828 0 0.36285 - si_Lp 0.125 0.70775 < 0 := by
  have h1 : log (0.853 / (0.853 - 0.828 * 0.36285) : ℝ) ≤ 0.43450 := si_lub (by norm_num) (by norm_num)
  have h3 : (0.71900:ℝ) ≤ log (0.6 / (1 - 0.70775)) := si_llb2 (by norm_num) (si_llb (by norm_num) (by norm_num))
  have h4 : log (0.70775 / 0.4 : ℝ) ≤ 0.57063 := si_lub (by norm_num) (by norm_num)
  exact si_vert0 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    h1 h3 h4 (by norm_num)

/-! ### convexity along the three kinds of line -/
/-- the convexity inequality at fixed `t`, band A -/
lemma si_cAineq {b : ℝ} (b0 : 0 < b) (b1 : b ≤ 0.125) :
    1.73 ^ 2 * (0.9 / (0.29375 + 1.73 * b) ^ 2 + 0.125 / 0.49 ^ 2)
      ≤ 1.64 / (b * (1 + 1.64 * 0.858 * b)) + 2 * 1.64 * 0.18 / 0.3555 := by
  have d : 0 < b * (1 + 1.64 * 0.858 * b) := by positivity
  have e : 0 < (0.29375 + 1.73 * b) ^ 2 := by positivity
  have key : 1.73 ^ 2 * 0.9 / (0.29375 + 1.73 * b) ^ 2 + (-0.10) ≤ 1.64 / (b * (1 + 1.64 * 0.858 * b)) := by
    have h : 1.73 ^ 2 * 0.9 / (0.29375 + 1.73 * b) ^ 2 ≤ 1.64 / (b * (1 + 1.64 * 0.858 * b)) := by
      rw [div_le_div_iff₀ e d]
      nlinarith only [b0, b1, mul_nonneg b0.le (sub_nonneg.2 b1), pow_pos b0 2]
    linarith
  have c : 1.73 ^ 2 * (0.125 / 0.49 ^ 2) ≤ (2 * 1.64 * 0.18 / 0.3555 : ℝ) + 0.10 := by norm_num
  have f : (1.73:ℝ) ^ 2 * (0.9 / (0.29375 + 1.73 * b) ^ 2) = 1.73 ^ 2 * 0.9 / (0.29375 + 1.73 * b) ^ 2 := by ring
  rw [mul_add, f]; linarith
lemma si_cBineq {b : ℝ} (b0 : 0 < b) (b1 : b ≤ 0.13) :
    1.6 ^ 2 * (0.875 / (0.276 + 1.6 * b) ^ 2 + 0.15 / 0.499 ^ 2)
      ≤ 1.64 / (b * (1 + 1.64 * 0.828 * b)) + 2 * 1.64 * 0.17 / 0.3761 := by
  have d : 0 < b * (1 + 1.64 * 0.828 * b) := by positivity
  have e : 0 < (0.276 + 1.6 * b) ^ 2 := by positivity
  have h : 1.6 ^ 2 * 0.875 / (0.276 + 1.6 * b) ^ 2 ≤ 1.64 / (b * (1 + 1.64 * 0.828 * b)) := by
    rw [div_le_div_iff₀ e d]
    nlinarith only [b0, b1, mul_nonneg b0.le (sub_nonneg.2 b1), pow_pos b0 2]
  have c : 1.6 ^ 2 * (0.15 / 0.499 ^ 2) ≤ (2 * 1.64 * 0.17 / 0.3761 : ℝ) + 0.10 := by norm_num
  have h' : 1.6 ^ 2 * 0.875 / (0.276 + 1.6 * b) ^ 2 ≤ 1.64 / (b * (1 + 1.64 * 0.828 * b)) - 0.10 := by
    rw [le_sub_iff_add_le, div_add' _ _ _ e.ne', div_le_div_iff₀ e d]
    nlinarith only [b0, b1, mul_nonneg b0.le (sub_nonneg.2 b1), pow_pos b0 2,
      mul_nonneg (pow_pos b0 2).le (sub_nonneg.2 b1)]
  have f : (1.6:ℝ) ^ 2 * (0.875 / (0.276 + 1.6 * b) ^ 2) = 1.6 ^ 2 * 0.875 / (0.276 + 1.6 * b) ^ 2 := by ring
  rw [mul_add, f]; linarith

/-- edge `x = t` of band A -/
lemma si_eA {x : ℝ} (x0 : 0 ≤ x) (x1 : x ≤ 0.025) :
    si_H 0.877 0.858 (1.64 * (0.125 - x)) (0.333 - 0.40 * x) - si_Lp (0.125 - x) (0.490 + 0.46 * x) < 0 := by
  have h := si_HLconv (T := 0.877) (α := 0.858) (m0 := 1.64 * 0.125) (m1 := -1.64) (q0 := 0.333) (q1 := -0.40)
    (M0 := 0.490) (M1 := 0.46) (n0 := 0.125) (n1 := -1) (lo := 0) (hi := 0.025) (y := x) (by norm_num)
    (fun s hs => by linarith [hs.2]) (fun s hs => Or.inl (by linarith [hs.2]))
    (fun s hs => by linarith [hs.2]) (fun s hs => by linarith [hs.1]) (fun s hs => by
      constructor <;> linarith [hs.1, hs.2]) (fun s hs => ?_) x0 x1 ?_ ?_
  · have e1 : 1.64 * 0.125 + -1.64 * x = 1.64 * (0.125 - x) := by ring
    have e2 : 0.333 + -0.40 * x = 0.333 - 0.40 * x := by ring
    have e3 : 0.125 + -1 * x = 0.125 - x := by ring
    rwa [e1, e2, e3] at h
  · have s0 : 0 < s := hs.1
    have s1 : s < 0.025 := hs.2
    set M := 0.490 + 0.46 * s with hM
    set μ := 1.64 * 0.125 + -1.64 * s with hμ
    set Q := 0.333 + -0.40 * s with hQ
    have Ml : 0.49 ≤ M := by linarith
    have Mu : M ≤ 0.5015 := by linarith
    have μ0 : 0 < μ := by linarith
    have μ1 : μ ≤ 0.205 := by linarith
    have Q0 : 0.323 ≤ Q := by linarith
    have b1 : (1 - (0.125 + -1 * s)) / (1 - M) ^ 2 ≤ 0.9 / 0.4985 ^ 2 :=
      div_le_div₀ (by norm_num) (by linarith) (by norm_num) (pow_le_pow_left₀ (by norm_num) (by linarith) 2)
    have b2 : (0.125 + -1 * s) / M ^ 2 ≤ 0.125 / 0.49 ^ 2 :=
      div_le_div₀ (by norm_num) (by linarith) (by norm_num) (pow_le_pow_left₀ (by norm_num) Ml 2)
    have b3 : 1 / (1 - M) ≤ 1 / 0.4985 := one_div_le_one_div_of_le (by norm_num) (by linarith)
    have b4 : 1 / M ≤ 1 / 0.49 := one_div_le_one_div_of_le (by norm_num) Ml
    have l : (0.46:ℝ) ^ 2 * ((1 - (0.125 + -1 * s)) / (1 - M) ^ 2 + (0.125 + -1 * s) / M ^ 2)
        - 2 * -1 * 0.46 * (1 / (1 - M) + 1 / M) ≤ 5 := by
      have h1 := mul_le_mul_of_nonneg_left (add_le_add b1 b2) (show (0:ℝ) ≤ 0.46 ^ 2 by norm_num)
      have h2 := mul_le_mul_of_nonneg_left (add_le_add b3 b4) (show (0:ℝ) ≤ 2 * 0.46 by norm_num)
      have n : (0.46:ℝ) ^ 2 * (0.9 / 0.4985 ^ 2 + 0.125 / 0.49 ^ 2) + 2 * 0.46 * (1 / 0.4985 + 1 / 0.49) ≤ 5 := by
        norm_num
      linarith
    have d : 0 < μ * (1 + 0.858 * μ) := by positivity
    have r1 : 11 ≤ (-1.64:ℝ) ^ 2 / (μ * (1 + 0.858 * μ)) := by
      rw [le_div_iff₀ d]
      have : μ * (1 + 0.858 * μ) ≤ 0.205 * (1 + 0.858 * 0.205) :=
        mul_le_mul μ1 (by linarith) (by positivity) (by norm_num)
      norm_num at this ⊢; linarith
    have r2 : 2 * -1.64 * -0.40 / Q ≤ 4.1 := by
      rw [div_le_iff₀ (by linarith)]; linarith
    have r3 : 0 ≤ 0.858 * (-0.40) ^ 2 / (0.877 - 0.858 * Q) ^ 2 := by positivity
    have r4 : 0 ≤ μ * (-0.40) ^ 2 / Q ^ 2 := by positivity
    linarith
  · have e1 : 1.64 * 0.125 + -1.64 * (0:ℝ) = 1.64 * 0.125 := by ring
    have e2 : 0.333 + -0.40 * (0:ℝ) = 0.333 := by ring
    have e3 : 0.125 + -1 * (0:ℝ) = 0.125 := by ring
    have e4 : 0.490 + 0.46 * (0:ℝ) = 0.490 := by ring
    rw [e1, e2, e3, e4]; exact si_vA1
  · have e1 : 1.64 * 0.125 + -1.64 * (0.025:ℝ) = 1.64 * 0.1 := by norm_num
    have e2 : 0.333 + -0.40 * (0.025:ℝ) = 0.323 := by norm_num
    have e3 : 0.125 + -1 * (0.025:ℝ) = 0.1 := by norm_num
    have e4 : 0.490 + 0.46 * (0.025:ℝ) = 0.5015 := by norm_num
    rw [e1, e2, e3, e4]; exact si_vA2

/-- edge `x = B` of band A: `H - L` increases with `t` -/
lemma si_fA {t : ℝ} (t0 : 0 ≤ t) (t1 : t ≤ 0.025) :
    si_H 0.877 0.858 0 (0.3555 - 0.58 * t) - si_Lp (0.125 - t) (0.70625 - 1.27 * t) < 0 := by
  set F : ℝ → ℝ := fun s => 1 / 0.858 * (log 0.877 - log (0.877 - 0.858 * (0.3555 - 0.58 * s)))
    - si_Lp (0.125 - s) (0.70625 - 1.27 * s) with hF
  have e : ∀ s, si_H 0.877 0.858 0 (0.3555 - 0.58 * s) - si_Lp (0.125 - s) (0.70625 - 1.27 * s) = F s := by
    intro s; simp [si_H, hF]
  have d : ∀ s ∈ Icc (0:ℝ) 0.025, HasDerivAt F (-0.58 / (0.877 - 0.858 * (0.3555 - 0.58 * s))
      - (log (0.6 / (1 - (0.70625 - 1.27 * s))) + log ((0.70625 - 1.27 * s) / 0.4)
        - 1.27 * ((1 - (0.125 - s)) / (1 - (0.70625 - 1.27 * s)) - (0.125 - s) / (0.70625 - 1.27 * s)))) s := by
    intro s hs
    have A : 0 < 0.877 - 0.858 * (0.3555 - 0.58 * s) := by linarith [hs.1]
    have M0 : 0 < 0.70625 - 1.27 * s := by linarith [hs.2]
    have M1 : 0 < 1 - (0.70625 - 1.27 * s) := by linarith [hs.1]
    have dq : HasDerivAt (fun x : ℝ => 0.877 - 0.858 * (0.3555 - 0.58 * x)) (0.858 * 0.58) s := by
      have := ((((hasDerivAt_id s).const_mul 0.58).const_sub 0.3555).const_mul 0.858).const_sub 0.877
      refine this.congr_deriv ?_
      ring
    have dn : HasDerivAt (fun x : ℝ => 0.125 - x) (-1) s := (hasDerivAt_id s).const_sub 0.125
    have dM : HasDerivAt (fun x : ℝ => 0.70625 - 1.27 * x) (-1.27) s := by
      simpa using ((hasDerivAt_id s).const_mul 1.27).const_sub 0.70625
    have h := ((dq.log A.ne').const_sub (log 0.877)).const_mul (1 / 0.858)
    have LL := (((dn.const_sub 1).mul (((dM.const_sub 1).log M1.ne').const_sub (log 0.6))).sub
      (dn.mul ((dM.log M0.ne').sub_const (log 0.4)))).sub_const 0.002
    refine (h.sub LL).congr_deriv ?_
    have A' := A.ne'
    have M0' := M0.ne'
    have M1' := M1.ne'
    rw [log_div (by norm_num) M1', log_div M0' (by norm_num)]
    field_simp
    ring
  have mono : MonotoneOn F (Icc 0 0.025) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc _ _)
      (fun s hs => (d s hs).continuousAt.continuousWithinAt)
      (fun s hs => (d s (interior_subset hs)).hasDerivWithinAt) (fun s hs => ?_)
    have hs' := interior_subset hs
    have s0 : 0 ≤ s := hs'.1
    have s1 : s ≤ 0.025 := hs'.2
    set M := 0.70625 - 1.27 * s with hM
    have Ml : 0.6745 ≤ M := by linarith
    have Mu : M ≤ 0.70625 := by linarith
    have q : -1.1 ≤ -0.58 / (0.877 - 0.858 * (0.3555 - 0.58 * s)) := by
      have A : 0 < 0.877 - 0.858 * (0.3555 - 0.58 * s) := by linarith
      rw [le_div_iff₀ A]; linarith
    have l1 : log (0.6 / (1 - M)) ≤ log (0.6 / (1 - 0.70625)) :=
      log_le_log (div_pos (by norm_num) (by linarith))
        (div_le_div_of_nonneg_left (by norm_num) (by norm_num) (by linarith))
    have l2 : log (M / 0.4) ≤ log (0.70625 / 0.4) :=
      log_le_log (div_pos (by linarith) (by norm_num)) (by gcongr)
    have n1 : log (0.6 / (1 - 0.70625) : ℝ) ≤ 0.715 := si_lub2 (by norm_num) (si_lub (by norm_num) (by norm_num))
    have n2 : log (0.70625 / 0.4 : ℝ) ≤ 0.569 := si_lub (by norm_num) (by norm_num)
    have r1 : 0.875 / 0.3255 ≤ (1 - (0.125 - s)) / (1 - M) :=
      div_le_div₀ (by linarith) (by linarith) (by linarith) (by linarith)
    have r2 : (0.125 - s) / M ≤ 0.125 / 0.6745 :=
      div_le_div₀ (by norm_num) (by linarith) (by norm_num) Ml
    have n3 : (1.1:ℝ) + 0.715 + 0.569 ≤ 1.27 * (0.875 / 0.3255 - 0.125 / 0.6745) := by norm_num
    linarith
  have h := mono ⟨t0, t1⟩ (right_mem_Icc.2 (by norm_num)) t1
  rw [e]
  refine h.trans_lt ?_
  rw [← e]
  have e1 : 0.3555 - 0.58 * (0.025:ℝ) = 0.341 := by norm_num
  have e2 : 0.125 - (0.025:ℝ) = 0.1 := by norm_num
  have e3 : 0.70625 - 1.27 * (0.025:ℝ) = 0.6745 := by norm_num
  rw [e1, e2, e3]; exact si_vA3

/-- the peak, band A -/
theorem si_peakA_pf {a b : ℝ} {φ : ℝ → ℝ} (hb : 0 < b) (hab : b < a) (hs : a + b < 1) (p : Pr a b φ)
    (n0 : 0.10 ≤ 1 - a) (n1 : 1 - a ≤ 0.125) (bn : b < 1 - a) (t : ℝ) :
    Pp a b (dens φ) t < 0.490 + 1.73 * (0.125 - b) - 1.27 * (0.125 - (1 - a)) := by
  have m0 : 0 < 1 - b := by linarith
  set τ := 0.125 - (1 - a) with hτ
  set x := 0.125 - b with hx
  have τ0 : 0 ≤ τ := by linarith
  have τ1 : τ ≤ 0.025 := by linarith
  have τx : τ ≤ x := by linarith
  have x1 : x < 0.125 := by linarith
  have H : si_H 0.877 0.858 (1.64 * b) (0.333 + 0.18 * x - 0.58 * τ) - si_Lp (1 - a) (0.490 + 1.73 * x - 1.27 * τ) < 0 := by
    have h := si_HLconv (T := 0.877) (α := 0.858) (m0 := 1.64 * 0.125) (m1 := -1.64) (q0 := 0.333 - 0.58 * τ)
      (q1 := 0.18) (M0 := 0.490 - 1.27 * τ) (M1 := 1.73) (n0 := 0.125 - τ) (n1 := 0) (lo := τ) (hi := 0.125) (y := x)
      (by norm_num) (fun s hs => by linarith [hs.2]) (fun s hs => Or.inl (by linarith [hs.2]))
      (fun s hs => by linarith [hs.1]) (fun s hs => by linarith [hs.2]) (fun s hs => by
        constructor <;> linarith [hs.1, hs.2]) (fun s hs => ?_) τx x1.le ?_ ?_
    · have e1 : 1.64 * 0.125 + -1.64 * x = 1.64 * b := by rw [hx]; ring
      have e2 : 0.333 - 0.58 * τ + 0.18 * x = 0.333 + 0.18 * x - 0.58 * τ := by ring
      have e3 : 0.125 - τ + 0 * x = 1 - a := by rw [hτ]; ring
      have e4 : 0.490 - 1.27 * τ + 1.73 * x = 0.490 + 1.73 * x - 1.27 * τ := by ring
      rwa [e1, e2, e3, e4] at h
    · have s0 : τ < s := hs.1
      have s1 : s < 0.125 := hs.2
      set c := 0.125 - s with hc
      have c0 : 0 < c := by linarith
      have c1 : c ≤ 0.125 := by linarith
      have e1 : 1.64 * 0.125 + -1.64 * s = 1.64 * c := by rw [hc]; ring
      rw [e1]
      set M := 0.490 - 1.27 * τ + 1.73 * s with hM
      set Q := 0.333 - 0.58 * τ + 0.18 * s with hQ
      have Ml : 0.49 ≤ M := by linarith
      have Mm : 0.29375 + 1.73 * c ≤ 1 - M := by linarith
      have Q0 : 0 < Q := by linarith
      have Q1 : Q ≤ 0.3555 := by linarith
      have b1 : (1 - (0.125 - τ + 0 * s)) / (1 - M) ^ 2 ≤ 0.9 / (0.29375 + 1.73 * c) ^ 2 :=
        div_le_div₀ (by norm_num) (by linarith) (by positivity) (pow_le_pow_left₀ (by positivity) Mm 2)
      have b2 : (0.125 - τ + 0 * s) / M ^ 2 ≤ 0.125 / 0.49 ^ 2 :=
        div_le_div₀ (by norm_num) (by linarith) (by norm_num) (pow_le_pow_left₀ (by norm_num) Ml 2)
      have h1 := mul_le_mul_of_nonneg_left (add_le_add b1 b2) (show (0:ℝ) ≤ 1.73 ^ 2 by norm_num)
      have k := si_cAineq c0 c1
      have r1 : (-1.64:ℝ) ^ 2 / (1.64 * c * (1 + 0.858 * (1.64 * c))) = 1.64 / (c * (1 + 1.64 * 0.858 * c)) := by
        have : c ≠ 0 := c0.ne'
        have : 1 + 1.64 * 0.858 * c ≠ 0 := by positivity
        have : 1 + 0.858 * (1.64 * c) ≠ 0 := by positivity
        field_simp
      have r2 : 2 * 1.64 * 0.18 / 0.3555 ≤ -(2 * -1.64 * 0.18 / Q) := by
        have e : -(2 * -1.64 * 0.18 / Q) = 2 * 1.64 * 0.18 / Q := by ring
        rw [e]
        exact div_le_div_of_nonneg_left (by norm_num) Q0 Q1
      have r3 : 0 ≤ 0.858 * (0.18:ℝ) ^ 2 / (0.877 - 0.858 * Q) ^ 2 := by positivity
      have r4 : 0 ≤ 1.64 * c * (0.18:ℝ) ^ 2 / Q ^ 2 := by positivity
      have z : 2 * 0 * 1.73 * (1 / (1 - M) + 1 / M) = 0 := by ring
      rw [r1, z, sub_zero]
      linarith
    · have e1 : 1.64 * 0.125 + -1.64 * τ = 1.64 * (0.125 - τ) := by ring
      have e2 : 0.333 - 0.58 * τ + 0.18 * τ = 0.333 - 0.40 * τ := by ring
      have e3 : 0.125 - τ + 0 * τ = 0.125 - τ := by ring
      have e4 : 0.490 - 1.27 * τ + 1.73 * τ = 0.490 + 0.46 * τ := by ring
      rw [e1, e2, e3, e4]; exact si_eA τ0 τ1
    · have e1 : 1.64 * 0.125 + -1.64 * (0.125:ℝ) = 0 := by norm_num
      have e2 : 0.333 - 0.58 * τ + 0.18 * 0.125 = 0.3555 - 0.58 * τ := by ring
      have e3 : 0.125 - τ + 0 * 0.125 = 0.125 - τ := by ring
      have e4 : 0.490 - 1.27 * τ + 1.73 * 0.125 = 0.70625 - 1.27 * τ := by ring
      rw [e1, e2, e3, e4]; exact si_fA τ0 τ1
  refine si_pk (T := 0.877) (α := 0.858) (r0 := 1/7) (Q := 0.333 + 0.18 * x - 0.58 * τ) hb hab hs p n0
    (by linarith) (by linarith) ?_ (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) ?_
    (by linarith) (by linarith) (by linarith) (by linarith) (by linarith) (fun t ht => ?_) H t
  · rw [div_le_iff₀ m0]; linarith
  · refine (pow_le_pow_iff_left₀ (by norm_num) (rpow_nonneg (by norm_num) _) (by norm_num : (7:ℕ) ≠ 0)).1 ?_
    have e : ((0.4:ℝ) ^ (1/7 : ℝ)) ^ 7 = 0.4 := by
      rw [← rpow_natCast, ← rpow_mul (by norm_num)]; norm_num
    rw [e]; norm_num
  · have := si_qA_pf hb hab hs p n0 n1 bn t ht
    linarith


/-- edges `x = 0, B` of band B: `H - L` is convex in `t` -/
lemma si_eB {m Q0 M0 t : ℝ} (m0 : 0 ≤ m) (t0 : 0 ≤ t) (t1 : t ≤ 0.025) (Ql : 0.34 ≤ Q0) (Qu : Q0 ≤ 0.3762)
    (Ml : 0.516 ≤ M0) (Mu : M0 ≤ 0.725) (v0 : si_H 0.853 0.828 m Q0 - si_Lp 0.15 M0 < 0)
    (v1 : si_H 0.853 0.828 m (Q0 - 0.53 * 0.025) - si_Lp 0.125 (M0 - 0.65 * 0.025) < 0) :
    si_H 0.853 0.828 m (Q0 - 0.53 * t) - si_Lp (0.15 - t) (M0 - 0.65 * t) < 0 := by
  have h := si_HLconv (T := 0.853) (α := 0.828) (m0 := m) (m1 := 0) (q0 := Q0) (q1 := -0.53)
    (M0 := M0) (M1 := -0.65) (n0 := 0.15) (n1 := -1) (lo := 0) (hi := 0.025) (y := t) (by norm_num)
    (fun s _ => by linarith) (fun s _ => Or.inr rfl)
    (fun s hs => by linarith [hs.2]) (fun s hs => by linarith [hs.1]) (fun s hs => by
      constructor <;> linarith [hs.1, hs.2]) (fun s hs => ?_) t0 t1 ?_ ?_
  · have e1 : m + 0 * t = m := by ring
    have e2 : Q0 + -0.53 * t = Q0 - 0.53 * t := by ring
    have e3 : 0.15 + -1 * t = 0.15 - t := by ring
    have e4 : M0 + -0.65 * t = M0 - 0.65 * t := by ring
    rwa [e1, e2, e3, e4] at h
  · have s0 : 0 < s := hs.1
    have s1 : s < 0.025 := hs.2
    set M := M0 + -0.65 * s with hM
    set Q := Q0 + -0.53 * s with hQ
    have M1 : 0.499 ≤ M := by linarith
    have M2 : M ≤ 0.725 := by linarith
    have u0 : 0 < 1 - M := by linarith
    have m' : m + 0 * s = m := by ring
    rw [m']
    have b1 : (1 - (0.15 + -1 * s)) / (1 - M) ^ 2 ≤ 0.875 / 0.275 ^ 2 :=
      div_le_div₀ (by norm_num) (by linarith) (by norm_num) (pow_le_pow_left₀ (by norm_num) (by linarith) 2)
    have b2 : (0.15 + -1 * s) / M ^ 2 ≤ 0.15 / 0.499 ^ 2 :=
      div_le_div₀ (by norm_num) (by linarith) (by norm_num) (pow_le_pow_left₀ (by norm_num) M1 2)
    have b3 : 4 ≤ 1 / (1 - M) + 1 / M := by
      have e : 1 / (1 - M) + 1 / M = 1 / (M * (1 - M)) := by
        have : M ≠ 0 := by linarith
        have : 1 - M ≠ 0 := u0.ne'
        field_simp; ring
      rw [e, le_div_iff₀ (mul_pos (by linarith) u0)]
      nlinarith only [sq_nonneg (2 * M - 1)]
    have h1 := mul_le_mul_of_nonneg_left (add_le_add b1 b2) (show (0:ℝ) ≤ (-0.65) ^ 2 by norm_num)
    have n : (-0.65:ℝ) ^ 2 * (0.875 / 0.275 ^ 2 + 0.15 / 0.499 ^ 2) ≤ 2 * 1 * 0.65 * 4 := by norm_num
    have r3 : 0 ≤ 0.828 * (-0.53:ℝ) ^ 2 / (0.853 - 0.828 * Q) ^ 2 := by positivity
    have r4 : 0 ≤ m * (-0.53:ℝ) ^ 2 / Q ^ 2 := by positivity
    have z1 : (0:ℝ) ^ 2 / (m * (1 + 0.828 * m)) = 0 := by simp
    have z2 : 2 * 0 * -0.53 / Q = 0 := by simp
    rw [z1, z2]
    linarith
  · have e1 : m + 0 * (0:ℝ) = m := by ring
    have e2 : Q0 + -0.53 * (0:ℝ) = Q0 := by ring
    have e3 : 0.15 + -1 * (0:ℝ) = 0.15 := by ring
    have e4 : M0 + -0.65 * (0:ℝ) = M0 := by ring
    rw [e1, e2, e3, e4]; exact v0
  · have e1 : m + 0 * (0.025:ℝ) = m := by ring
    have e2 : Q0 + -0.53 * (0.025:ℝ) = Q0 - 0.53 * 0.025 := by ring
    have e3 : 0.15 + -1 * (0.025:ℝ) = 0.125 := by norm_num
    have e4 : M0 + -0.65 * (0.025:ℝ) = M0 - 0.65 * 0.025 := by ring
    rw [e1, e2, e3, e4]; exact v1

/-- the peak, band B -/
theorem si_peakB_pf {a b : ℝ} {φ : ℝ → ℝ} (hb : 0 < b) (hab : b < a) (hs : a + b < 1) (p : Pr a b φ)
    (n0 : 0.125 ≤ 1 - a) (n1 : 1 - a ≤ 0.15) (bn : b < 1 - a) (b13 : b ≤ 0.13) (t : ℝ) :
    Pp a b (dens φ) t < 0.516 + 1.60 * (0.13 - b) - 0.65 * (0.15 - (1 - a)) := by
  have m0 : 0 < 1 - b := by linarith
  set τ := 0.15 - (1 - a) with hτ
  set x := 0.13 - b with hx
  have τ0 : 0 ≤ τ := by linarith
  have τ1 : τ ≤ 0.025 := by linarith
  have x0 : 0 ≤ x := by linarith
  have x1 : x < 0.13 := by linarith
  have H : si_H 0.853 0.828 (1.64 * b) (0.354 + 0.17 * x - 0.53 * τ) - si_Lp (1 - a) (0.516 + 1.60 * x - 0.65 * τ) < 0 := by
    have h := si_HLconv (T := 0.853) (α := 0.828) (m0 := 1.64 * 0.13) (m1 := -1.64) (q0 := 0.354 - 0.53 * τ)
      (q1 := 0.17) (M0 := 0.516 - 0.65 * τ) (M1 := 1.60) (n0 := 0.15 - τ) (n1 := 0) (lo := 0) (hi := 0.13) (y := x)
      (by norm_num) (fun s hs => by linarith [hs.2]) (fun s hs => Or.inl (by linarith [hs.2]))
      (fun s hs => by linarith [hs.1]) (fun s hs => by linarith [hs.2]) (fun s hs => by
        constructor <;> linarith [hs.1, hs.2]) (fun s hs => ?_) x0 x1.le ?_ ?_
    · have e1 : 1.64 * 0.13 + -1.64 * x = 1.64 * b := by rw [hx]; ring
      have e2 : 0.354 - 0.53 * τ + 0.17 * x = 0.354 + 0.17 * x - 0.53 * τ := by ring
      have e3 : 0.15 - τ + 0 * x = 1 - a := by rw [hτ]; ring
      have e4 : 0.516 - 0.65 * τ + 1.60 * x = 0.516 + 1.60 * x - 0.65 * τ := by ring
      rwa [e1, e2, e3, e4] at h
    · have s0 : 0 < s := hs.1
      have s1 : s < 0.13 := hs.2
      set c := 0.13 - s with hc
      have c0 : 0 < c := by linarith
      have c1 : c ≤ 0.13 := by linarith
      have e1 : 1.64 * 0.13 + -1.64 * s = 1.64 * c := by rw [hc]; ring
      rw [e1]
      set M := 0.516 - 0.65 * τ + 1.60 * s with hM
      set Q := 0.354 - 0.53 * τ + 0.17 * s with hQ
      have Ml : 0.499 ≤ M := by linarith
      have Mm : 0.276 + 1.6 * c ≤ 1 - M := by linarith
      have Q0 : 0 < Q := by linarith
      have Q1 : Q ≤ 0.3761 := by linarith
      have b1 : (1 - (0.15 - τ + 0 * s)) / (1 - M) ^ 2 ≤ 0.875 / (0.276 + 1.6 * c) ^ 2 :=
        div_le_div₀ (by norm_num) (by linarith) (by positivity) (pow_le_pow_left₀ (by positivity) Mm 2)
      have b2 : (0.15 - τ + 0 * s) / M ^ 2 ≤ 0.15 / 0.499 ^ 2 :=
        div_le_div₀ (by norm_num) (by linarith) (by norm_num) (pow_le_pow_left₀ (by norm_num) Ml 2)
      have h1 := mul_le_mul_of_nonneg_left (add_le_add b1 b2) (show (0:ℝ) ≤ 1.60 ^ 2 by norm_num)
      have k := si_cBineq c0 c1
      have r1 : (-1.64:ℝ) ^ 2 / (1.64 * c * (1 + 0.828 * (1.64 * c))) = 1.64 / (c * (1 + 1.64 * 0.828 * c)) := by
        have : c ≠ 0 := c0.ne'
        have : 1 + 1.64 * 0.828 * c ≠ 0 := by positivity
        have : 1 + 0.828 * (1.64 * c) ≠ 0 := by positivity
        field_simp
      have r2 : 2 * 1.64 * 0.17 / 0.3761 ≤ -(2 * -1.64 * 0.17 / Q) := by
        have e : -(2 * -1.64 * 0.17 / Q) = 2 * 1.64 * 0.17 / Q := by ring
        rw [e]
        exact div_le_div_of_nonneg_left (by norm_num) Q0 Q1
      have r3 : 0 ≤ 0.828 * (0.17:ℝ) ^ 2 / (0.853 - 0.828 * Q) ^ 2 := by positivity
      have r4 : 0 ≤ 1.64 * c * (0.17:ℝ) ^ 2 / Q ^ 2 := by positivity
      have z : 2 * 0 * 1.60 * (1 / (1 - M) + 1 / M) = 0 := by ring
      have e16 : (1.6:ℝ) = 1.60 := by norm_num
      rw [e16] at k
      rw [r1, z, sub_zero]
      linarith
    · have e1 : 1.64 * 0.13 + -1.64 * (0:ℝ) = 1.64 * 0.13 := by ring
      have e2 : 0.354 - 0.53 * τ + 0.17 * 0 = 0.354 - 0.53 * τ := by ring
      have e3 : 0.15 - τ + 0 * 0 = 0.15 - τ := by ring
      have e4 : 0.516 - 0.65 * τ + 1.60 * 0 = 0.516 - 0.65 * τ := by ring
      rw [e1, e2, e3, e4]
      refine si_eB (m := 1.64 * 0.13) (Q0 := 0.354) (M0 := 0.516) (by norm_num) τ0 τ1 (by norm_num) (by norm_num)
        (by norm_num) (by norm_num) si_vB1 ?_
      have f1 : 0.354 - 0.53 * (0.025:ℝ) = 0.34075 := by norm_num
      have f2 : 0.516 - 0.65 * (0.025:ℝ) = 0.49975 := by norm_num
      rw [f1, f2]; exact si_vB2
    · have e1 : 1.64 * 0.13 + -1.64 * (0.13:ℝ) = 0 := by norm_num
      have e2 : 0.354 - 0.53 * τ + 0.17 * 0.13 = 0.3761 - 0.53 * τ := by ring
      have e3 : 0.15 - τ + 0 * 0.13 = 0.15 - τ := by ring
      have e4 : 0.516 - 0.65 * τ + 1.60 * 0.13 = 0.724 - 0.65 * τ := by ring
      rw [e1, e2, e3, e4]
      refine si_eB (m := 0) (Q0 := 0.3761) (M0 := 0.724) le_rfl τ0 τ1 (by norm_num) (by norm_num)
        (by norm_num) (by norm_num) si_vB3 ?_
      have f1 : 0.3761 - 0.53 * (0.025:ℝ) = 0.36285 := by norm_num
      have f2 : 0.724 - 0.65 * (0.025:ℝ) = 0.70775 := by norm_num
      rw [f1, f2]; exact si_vB4
  refine si_pk (T := 0.853) (α := 0.828) (r0 := 15/87) (Q := 0.354 + 0.17 * x - 0.53 * τ) hb hab hs p (by linarith)
    n1 b13 ?_ (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) ?_
    (by linarith) (by linarith) (by linarith) (by linarith) (by linarith) (fun t ht => ?_) H t
  · rw [div_le_iff₀ m0]; linarith
  · refine (pow_le_pow_iff_left₀ (by norm_num) (rpow_nonneg (by norm_num) _) (by norm_num : (87:ℕ) ≠ 0)).1 ?_
    have e : ((0.4:ℝ) ^ (15/87 : ℝ)) ^ 87 = 0.4 ^ 15 := by
      rw [← rpow_natCast, ← rpow_mul (by norm_num), ← rpow_natCast]; norm_num
    rw [e]; norm_num
  · have := si_qB_pf hb hab hs p n0 n1 bn b13 t ht
    linarith

end
end Smol1
