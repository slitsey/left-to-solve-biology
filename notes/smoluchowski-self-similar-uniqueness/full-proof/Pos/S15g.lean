import Pos.S15c
import Pos.S15I
import Pos.S15a
import Pos.Pass

namespace Smol1
open Real MeasureTheory Set

/-! Post-contact sign ranges (one lemma per line of FINAL-JOIN / FOUR-RISE). -/

/-- Joining: `q < .16` at the contact -/
theorem s15_joining {a b : ℝ} {φ : ℝ → ℝ} (hb : 0 < b) (hab : b < a) (hs : a + b < 1) (p : Pr a b φ)
    (n0 : 0.10 ≤ 1 - a) (n1 : 1 - a ≤ 0.15) (bn : b < 1 - a) (b1 : b ≤ 0.13)
    {t₀ : ℝ} (hP : Pp a b (dens φ) t₀ = 0.72 * (1 - a)) (hg : 1 - sl a (dens φ) t₀ ≤ b) :
    Qp a b (dens φ) t₀ < 0.16 := by
  by_contra c
  push Not at c
  have H := adm hb hab hs p t₀
  have a0 : 0.85 ≤ a := by linarith
  have h1 := ps_M1_le hb hab hs p t₀
  have h2 := ps_Mb_le hb hab hs p t₀
  simp only at h1 h2
  set P := Pp a b (dens φ) t₀ with hPd
  set q := Qp a b (dens φ) t₀ with hqd
  set u := sl a (dens φ) t₀ with hud
  set w := sl b (dens φ) t₀ with hwd
  set M := Mt (dens φ) 1 t₀ with hMd
  have u1 := H.u1
  have wu := H.wu
  have w0 := H.w0
  have M0 := H.M0
  have q0 : 0 < q := H.Q0
  have g0 : 0 < 1 - u := by linarith
  have l0 : 0 < 1 - w := by linarith
  have h0 : 0 < 2 - u - w := by linarith
  have w144 : w ≤ 0.144 := by
    have ba : b / a ≤ (2:ℕ) / (13:ℕ) := by
      rw [div_le_div_iff₀ (by linarith) (by norm_num)]; push_cast; linarith
    have x0 : 0 ≤ u / q := div_nonneg (by linarith) q0.le
    have x1 : u / q ≤ 6.25 := by rw [div_le_iff₀ q0]; linarith
    have e : (u / q) ^ (b / a) ≤ 1.327 := by
      refine (rpow_le_rpow x0 x1 (div_nonneg hb.le (by linarith))).trans ?_
      refine (rpow_le_rpow_of_exponent_le (by norm_num) ba).trans ?_
      exact s15_rp_le (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have := H.wP.trans (mul_le_mul_of_nonneg_left e H.P0.le)
    linarith
  have R0 : 0 ≤ (1 - u) / (1 - w) := div_nonneg g0.le l0.le
  have M144 : M ≤ 1.144 := by
    have m := mul_le_mul_of_nonneg_right (show P * Mt (dens φ) b t₀ + 2 * w - 1 ≤ 0 by linarith) R0
    rw [zero_mul] at m
    linarith
  have Mn : M ^ (1 - a) ≤ 1.0208 := by
    refine (rpow_le_rpow M0.le M144 (by linarith)).trans ?_
    refine (rpow_le_rpow_of_exponent_le (by norm_num) (show 1 - a ≤ (3:ℕ) / (20:ℕ) by push_cast; linarith)).trans ?_
    exact s15_rp_le (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have I := H.I1.trans (mul_le_mul_of_nonneg_right Mn g0.le)
  have I' : 0.16 * (2 - u - w) ≤ 1.0208 * (1 - u) := (mul_le_mul_of_nonneg_right c h0.le).trans I
  linarith

end Smol1
