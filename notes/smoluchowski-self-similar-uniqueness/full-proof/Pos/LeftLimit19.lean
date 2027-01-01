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

lemma rpow_drop {u : ℝ} (u0 : 0 < u) (i : ℝ) : u ^ (-1 - i) * u = u ^ (-i) := by
  rw [← rpow_add_one u0.ne']; ring_nf

lemma qb {j u : ℝ} (j0 : 0 < j) (j1 : j < 1) (u0 : 0 < u) (u1 : u ≤ 1/2) :
    1 + u < (1 - u) ^ (-1 - j) ∧ (1 - u) ^ (-1 - j) ≤ 1 + 8 * u ∧ (1 - u) ^ (-1 - j) ≤ 4 ∧ |log (1 - u)| ≤ 2 * u := by
  have r0 : 0 < 1 - u := by linarith only [u1]
  have r1 : 1 - u ≤ 1 := by linarith only [u0]
  have h1 : (1 - u)⁻¹ ≤ (1 - u) ^ (-1 - j) := by
    rw [← rpow_neg_one]; exact rpow_le_rpow_of_exponent_ge r0 r1 (by linarith only [j0])
  have h2 : (1 - u) ^ (-1 - j) ≤ ((1 - u) ^ 2)⁻¹ := by
    have := rpow_le_rpow_of_exponent_ge r0 r1 (show -2 ≤ -1 - j by linarith only [j1])
    rwa [rpow_neg r0.le, rpow_two] at this
  refine ⟨lt_of_lt_of_le ?_ h1, h2.trans ?_, h2.trans ?_, ?_⟩
  · rw [inv_eq_one_div, lt_div_iff₀ r0]; nlinarith only [u0]
  · rw [inv_le_iff_one_le_mul₀ (by positivity)]
    nlinarith only [sq_nonneg u, mul_nonneg u0.le (mul_nonneg (show 0 ≤ 1 - 2 * u by linarith only [u1])
      (show 0 ≤ 6 - 4 * u by linarith only [u1]))]
  · rw [inv_le_comm₀ (by positivity) (by norm_num)]; nlinarith only [u1, r0]
  · rw [abs_of_nonpos (log_nonpos r0.le r1)]
    have h := one_sub_inv_le_log_of_pos r0
    have : (1 - u)⁻¹ ≤ 1 + 2 * u := by rw [inv_le_iff_one_le_mul₀ r0]; nlinarith only [u0, u1]
    linarith only [h, this]

def Lka (q : ℝ × ℝ) (u : ℝ) : ℝ := u ^ (-1 - q.1) + u ^ (-1 - q.2)

/-- elementary facts on the weights on `(0,1/2)` -/
lemma Lk_facts {q : ℝ × ℝ} (h : 0 < q.2 ∧ q.2 ≤ q.1 ∧ q.1 + q.2 < 1) {u : ℝ} (u0 : 0 < u) (u1 : u < 1/2) :
    0 < Lk q u ∧ 0 < Lk q u - LN q u ∧ Lk q u - LN q u ≤ 16 * u ^ (-q.1) ∧ Lk q u ≤ 8 * u ^ (-1 - q.1) ∧
      Lk q u * Lq q (1 - u) ≤ Lk q u ∧ |Lka q u - Lk q u| ≤ 16 * u ^ (-q.1) := by
  obtain ⟨b0, ba, s⟩ := h
  have a0 : 0 < q.1 := b0.trans_le ba
  have r0 : 0 < 1 - u := by linarith
  have P1 := rpow_pos_of_pos u0 (-1 - q.1)
  have P2 := rpow_pos_of_pos u0 (-1 - q.2)
  have P12 : u ^ (-1 - q.2) ≤ u ^ (-1 - q.1) := rpow_le_rpow_of_exponent_ge u0 (by linarith) (by linarith)
  obtain ⟨a1, a2, a3, -⟩ := qb a0 (by linarith) u0 u1.le
  obtain ⟨b1, b2, b3, -⟩ := qb b0 (by linarith) u0 u1.le
  have one : 1 ≤ (1 + u) ^ (q.1 + q.2) := one_le_rpow (by linarith) (by linarith)
  have up : ∀ x : ℝ, 0 < x → (1 + x) ^ (q.1 + q.2) ≤ 1 + x := fun x x0 => by
    simpa using rpow_le_rpow_of_exponent_le (show 1 ≤ 1 + x by linarith) s.le
  have upu := up u u0
  have R1 := rpow_pos_of_pos r0 (-1 - q.1)
  have R2 := rpow_pos_of_pos r0 (-1 - q.2)
  have kp : 0 < Lk q u := by unfold Lk; positivity
  -- a combination of the two powers with coefficients at most `8 u`
  have two : ∀ x y : ℝ, x ≤ 8 * u → 0 ≤ y → y ≤ 8 * u → u ^ (-1 - q.1) * x + u ^ (-1 - q.2) * y ≤ 16 * u ^ (-q.1) :=
    fun x y hx hy0 hy => by
      rw [← rpow_drop u0 q.1]
      linarith only [mul_le_mul_of_nonneg_left hx P1.le, mul_le_mul P12 hy hy0 P1.le]
  have e : Lk q u - LN q u = u ^ (-1 - q.1) * ((1 - u) ^ (-1 - q.2) - (1 + u) ^ (q.1 + q.2))
      + u ^ (-1 - q.2) * ((1 - u) ^ (-1 - q.1) - (1 + u) ^ (q.1 + q.2)) := by
    unfold Lk LN; ring
  refine ⟨kp, ?_, ?_, ?_, mul_le_of_le_one_right kp.le ?_, ?_⟩
  · rw [e]; exact add_pos (mul_pos P1 (by linarith)) (mul_pos P2 (by linarith))
  · rw [e]; exact two _ _ (by linarith) (by linarith) (by linarith)
  · unfold Lk
    linarith only [mul_le_mul_of_nonneg_left b3 P1.le, mul_le_mul P12 a3 R1.le P1.le]
  · have B : ∀ j : ℝ, 0 < j → (1 + (1 - u)) ^ (q.1 + q.2) ≤ u ^ (-1 - j) := fun j j0 => by
      refine ((up _ r0).trans ?_).trans (rpow_le_rpow_of_exponent_ge u0 (by linarith) (show -1 - j ≤ -1 by linarith))
      rw [rpow_neg_one, inv_eq_one_div, le_div_iff₀ u0]; nlinarith only [sq_nonneg (u - 1)]
    have pos : 0 < Lk q (1 - u) := by unfold Lk; rw [sub_sub_cancel]; positivity
    refine (div_le_one pos).2 ?_
    unfold LN Lk
    rw [sub_sub_cancel]
    linarith only [mul_le_mul_of_nonneg_left (B q.2 b0) R1.le, mul_le_mul_of_nonneg_left (B q.1 a0) R2.le]
  · have e2 : Lk q u - Lka q u = u ^ (-1 - q.1) * ((1 - u) ^ (-1 - q.2) - 1)
        + u ^ (-1 - q.2) * ((1 - u) ^ (-1 - q.1) - 1) := by unfold Lk Lka; ring
    rw [abs_sub_comm, e2, abs_of_nonneg (add_nonneg (mul_nonneg P1.le (by linarith)) (mul_nonneg P2.le (by linarith)))]
    exact two _ _ (by linarith) (by linarith) (by linarith)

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
