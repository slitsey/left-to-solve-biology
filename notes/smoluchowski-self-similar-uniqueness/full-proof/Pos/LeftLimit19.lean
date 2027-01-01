import Pos.LeftLimit5
/-! Elementary facts on `e`, `d`, `k`, `N`. -/
open MeasureTheory Set Filter Topology Real Bio.smoluchowski_self_similar_uniqueness
namespace Smol1
noncomputable section

lemma Le_nn {x : ℝ} (x0 : 0 < x) : 0 ≤ Le x := by
  have h := mul_le_mul_of_nonneg_left (log_le_sub_one_of_pos (inv_pos.2 x0)) x0.le
  rw [log_inv, mul_sub, mul_inv_cancel₀ x0.ne'] at h
  unfold Le; linarith

lemma Le_zero {x : ℝ} (x0 : 0 < x) (h : Le x = 0) : x = 1 := by
  by_contra hx
  have h1 := mul_lt_mul_of_pos_left (log_lt_sub_one_of_pos (inv_pos.2 x0) (inv_eq_one.not.2 hx)) x0
  rw [log_inv, mul_sub, mul_inv_cancel₀ x0.ne'] at h1
  unfold Le at h; linarith

lemma Le_le {x : ℝ} (x0 : 0 < x) : Le x ≤ (x - 1) ^ 2 := by
  have := mul_le_mul_of_nonneg_left (log_le_sub_one_of_pos x0) x0.le
  unfold Le; nlinarith

lemma Ld_le {x : ℝ} (x0 : 0 < x) : Ld x ≤ (x - 1) ^ 2 / x := by
  have := log_le_sub_one_of_pos (inv_pos.2 x0)
  rw [log_inv] at this
  have e : (x - 1) ^ 2 / x = x - 2 + x⁻¹ := by field_simp; ring
  unfold Ld; linarith

lemma Ld_nn {x : ℝ} (x0 : 0 < x) : 0 ≤ Ld x := by
  have := log_le_sub_one_of_pos x0; unfold Ld; linarith

/-- elementary facts on the weights on `(0,1/2)` -/
lemma Lk_facts {q : ℝ × ℝ} (h : 0 < q.2 ∧ q.2 < q.1 ∧ q.1 + q.2 < 1) {u : ℝ} (u0 : 0 < u) (u1 : u < 1/2) :
    0 < Lk q u ∧ 0 < Lk q u - LN q u ∧ Lk q u - LN q u ≤ 16 * u ^ (-q.1) ∧ Lk q u ≤ 8 * u ^ (-1 - q.1) ∧
      Lk q u * Lq q (1 - u) ≤ Lk q u := by
  obtain ⟨b0, ba, s⟩ := h
  have a0 : 0 < q.1 := b0.trans ba
  have r0 : 0 < 1 - u := by linarith
  have P1 := rpow_pos_of_pos u0 (-1 - q.1)
  have P2 := rpow_pos_of_pos u0 (-1 - q.2)
  have P12 : u ^ (-1 - q.2) ≤ u ^ (-1 - q.1) := rpow_le_rpow_of_exponent_ge u0 (by linarith) (by linarith)
  have Q : ∀ j : ℝ, 0 < j → j < 1 → (1 + u) ^ (q.1 + q.2) < (1 - u) ^ (-1 - j) ∧
      (1 - u) ^ (-1 - j) ≤ (1 - u) ^ (-2 : ℝ) := by
    intro j j0 j1
    refine ⟨?_, rpow_le_rpow_of_exponent_ge r0 (by linarith) (by linarith)⟩
    have A : (1 + u) ^ (q.1 + q.2) ≤ 1 + u := by
      have := rpow_le_rpow_of_exponent_le (show 1 ≤ 1 + u by linarith) s.le
      rwa [rpow_one] at this
    have B : (1 - u) ^ (-1 : ℝ) ≤ (1 - u) ^ (-1 - j) :=
      rpow_le_rpow_of_exponent_ge r0 (by linarith) (by linarith)
    rw [rpow_neg_one] at B
    have C : 1 + u < (1 - u)⁻¹ := by
      rw [inv_eq_one_div, lt_div_iff₀ r0]; nlinarith
    linarith
  have two : (1 - u) ^ (-2 : ℝ) = ((1 - u) ^ 2)⁻¹ := by
    rw [rpow_neg r0.le]; norm_num
  have le4 : (1 - u) ^ (-2 : ℝ) ≤ 4 := by
    rw [two, inv_le_comm₀ (by positivity) (by norm_num)]; nlinarith
  have d8 : (1 - u) ^ (-2 : ℝ) - 1 ≤ 8 * u := by
    rw [two, sub_le_iff_le_add, inv_le_iff_one_le_mul₀ (by positivity)]
    nlinarith [mul_nonneg u0.le (show 0 ≤ 6 - 15 * u + 8 * u ^ 2 by nlinarith)]
  have Qa := Q q.1 a0 (by linarith)
  have Qb := Q q.2 b0 (by linarith)
  have one : 1 ≤ (1 + u) ^ (q.1 + q.2) := one_le_rpow (by linarith) (by linarith)
  have kp : 0 < Lk q u := by
    unfold Lk
    have := rpow_pos_of_pos r0 (-1 - q.2)
    have := rpow_pos_of_pos r0 (-1 - q.1)
    positivity
  have e : Lk q u - LN q u = u ^ (-1 - q.1) * ((1 - u) ^ (-1 - q.2) - (1 + u) ^ (q.1 + q.2))
      + u ^ (-1 - q.2) * ((1 - u) ^ (-1 - q.1) - (1 + u) ^ (q.1 + q.2)) := by
    unfold Lk LN; ring
  refine ⟨kp, ?_, ?_, ?_, ?_⟩
  · rw [e]
    exact add_pos (mul_pos P1 (sub_pos.2 Qb.1)) (mul_pos P2 (sub_pos.2 Qa.1))
  · rw [e]
    have x1 : (1 - u) ^ (-1 - q.2) - (1 + u) ^ (q.1 + q.2) ≤ 8 * u := by linarith [Qb.2]
    have x2 : (1 - u) ^ (-1 - q.1) - (1 + u) ^ (q.1 + q.2) ≤ 8 * u := by linarith [Qa.2]
    have y : u ^ (-1 - q.1) * u = u ^ (-q.1) := by
      conv_lhs => arg 2; rw [← rpow_one u]
      rw [← rpow_add u0]; ring_nf
    have z1 := mul_le_mul_of_nonneg_left x1 P1.le
    have z2 := mul_le_mul P12 x2 (sub_pos.2 Qa.1).le P1.le
    nlinarith [y]
  · unfold Lk
    have z1 := mul_le_mul_of_nonneg_left (Qb.2.trans le4) P1.le
    have z2 := mul_le_mul P12 (Qa.2.trans le4) (rpow_nonneg r0.le _) P1.le
    linarith
  · refine mul_le_of_le_one_right kp.le ?_
    unfold Lq
    have r1 : 1 - u < 1 := by linarith
    have s1 : 1 - (1 - u) = u := by ring
    have A : (1 + (1 - u)) ^ (q.1 + q.2) ≤ u ^ (-1 : ℝ) := by
      have h1 : (1 + (1 - u)) ^ (q.1 + q.2) ≤ 1 + (1 - u) := by
        have := rpow_le_rpow_of_exponent_le (show 1 ≤ 1 + (1 - u) by linarith) s.le
        rwa [rpow_one] at this
      have h2 : 1 + (1 - u) ≤ u ^ (-1 : ℝ) := by
        rw [rpow_neg_one, inv_eq_one_div, le_div_iff₀ u0]; nlinarith
      linarith
    have B : ∀ j : ℝ, 0 < j → (1 + (1 - u)) ^ (q.1 + q.2) ≤ u ^ (-1 - j) := fun j j0 =>
      A.trans (rpow_le_rpow_of_exponent_ge u0 (by linarith) (by linarith))
    have R1 := rpow_pos_of_pos r0 (-1 - q.1)
    have R2 := rpow_pos_of_pos r0 (-1 - q.2)
    have le : LN q (1 - u) ≤ Lk q (1 - u) := by
      unfold LN Lk
      rw [s1]
      have z1 := mul_le_mul_of_nonneg_left (B q.2 b0) R1.le
      have z2 := mul_le_mul_of_nonneg_left (B q.1 a0) R2.le
      nlinarith
    have pos : 0 < Lk q (1 - u) := by
      unfold Lk; rw [s1]; positivity
    exact (div_le_one pos).2 le

lemma Lq_nn {q : ℝ × ℝ} {u : ℝ} (u0 : 0 ≤ u) (u1 : u ≤ 1) : 0 ≤ Lq q u := by
  have : 0 ≤ 1 - u := by linarith
  unfold Lq LN Lk
  have := rpow_nonneg u0 (-1 - q.1)
  have := rpow_nonneg u0 (-1 - q.2)
  have := rpow_nonneg ‹0 ≤ 1 - u› (-1 - q.1)
  have := rpow_nonneg ‹0 ≤ 1 - u› (-1 - q.2)
  have := rpow_nonneg (show 0 ≤ 1 + u by linarith) (q.1 + q.2)
  positivity

end
end Smol1
