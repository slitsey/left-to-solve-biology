import Pos.Pass2
import Pos.Adm
/-! S10: `P → 0` on the left, so the shift `v` vanishes there. -/
open MeasureTheory Set Filter Topology Real Bio.smoluchowski_self_similar_uniqueness
namespace Smol1
noncomputable section

/-- `v` vanishes at the far left -/
theorem s10_left {a b : ℝ} {φ : ℝ → ℝ} (hb : 0 < b) (hab : b < a) (hs : a + b < 1) (p : Pr a b φ) :
    ∃ t₁, ∀ t ≤ t₁, Pp a b (dens φ) t < 0.13 := by
  have P := p.wp
  have a0 : 0 < a := hb.trans hab
  have a1 : a < 1 := by linarith
  set ν := dens φ with hν
  have i : HasMom ν (1+a) := ad_mom hb hab hs P (by linarith) (by linarith)
  obtain ⟨M, hM⟩ : ∃ M, M = ∫ x, x ^ (1+a) ∂ν := ⟨_, rfl⟩
  have M0 : 0 ≤ M := by
    rw [hM]; refine integral_nonneg_of_ae ?_
    filter_upwards [P.pos] with x hx; exact (rpow_pos_of_pos hx _).le
  have key : ∀ t, Pp a b ν t ≤ M * exp ((1-b)*t) := by
    intro t
    have s0 := exp_pos t
    have h1 : Tr ν a (exp t) ≤ exp t * M := by
      have e : exp t * M = ∫ x, exp t * x ^ (1+a) ∂ν := by rw [integral_const_mul, hM]
      rw [e]
      refine integral_mono_of_nonneg ?_ (Integrable.const_mul i _) ?_
      · filter_upwards [P.pos] with x hx
        have : exp (-(exp t * x)) ≤ 1 := exp_le_one_iff.2 (by have := mul_pos s0 hx; linarith)
        exact mul_nonneg (by linarith) (rpow_pos_of_pos hx _).le
      · filter_upwards [P.pos] with x hx
        have h2 := one_sub_le_exp_neg (exp t * x)
        have h3 := mul_le_mul_of_nonneg_right (show 1 - exp (-(exp t * x)) ≤ exp t * x by linarith)
          (rpow_pos_of_pos hx a).le
        have e2 : x ^ (1+a) = x * x ^ a := by rw [rpow_add hx, rpow_one]
        simp only [e2]; linarith only [h3]
    have h4 := mul_le_mul_of_nonneg_left h1 (exp_pos (-(b*t))).le
    have e3 : exp (-(b*t)) * (exp t * M) = M * exp ((1-b)*t) := by
      rw [← mul_assoc, ← exp_add, mul_comm]; ring_nf
    unfold Pp; linarith only [h4, e3]
  have c : 0 < 1 - b := by linarith
  refine ⟨log (0.12/(M+1))/(1-b), fun t ht => lt_of_le_of_lt (key t) ?_⟩
  have M1 : 0 < M + 1 := by linarith
  have h5 : exp ((1-b)*t) ≤ 0.12/(M+1) := by
    have h6 : (1-b)*t ≤ log (0.12/(M+1)) := by
      rw [le_div_iff₀ c] at ht; linarith only [ht]
    have := exp_le_exp.2 h6
    rwa [exp_log (div_pos (by norm_num) M1)] at this
  have h7 := mul_le_mul_of_nonneg_left h5 M0
  have h8 : M * (0.12/(M+1)) < 0.13 := by
    rw [mul_div_assoc', div_lt_iff₀ M1]; linarith only [M0]
  exact lt_of_le_of_lt h7 h8

end
end Smol1
