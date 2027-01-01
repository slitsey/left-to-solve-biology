import Pos.S15c
import Pos.S15I
import Pos.S15f
import Pos.S15g
import Pos.S15k
import Pos.S15q
import Pos.S15r
import Pos.S15v
import Pos.S15z6

namespace Smol1
open Real MeasureTheory Set

/-! Post-contact sign ranges (one lemma per line of FINAL-JOIN / FOUR-RISE). -/

theorem s15_large2 {a b : ℝ} {φ : ℝ → ℝ} (hb : 0 < b) (hab : b < a) (hs : a + b < 1) (p : Pr a b φ)
    (n0 : 0.10 ≤ 1 - a) (n1 : 1 - a ≤ 0.15) (bn : b < 1 - a) (b1 : b ≤ 0.13) (b2 : 0.13 < 1 - a → b ≤ 0.118)
    {t₀ t : ℝ} (hP : Pp a b (dens φ) t₀ = 0.72 * (1 - a)) (hg : 1 - sl a (dens φ) t₀ ≤ b) (tt : t₀ ≤ t)
    (h1 : 0.15 ≤ Pp a b (dens φ) t) (h2 : Pp a b (dens φ) t ≤ 0.602) (h3 : 0.30 < Qp a b (dens φ) t)
    (h4 : Pp a b (dens φ) t ≤ 0.34 → ¬ 0.37 ≤ Qp a b (dens φ) t) :
    s15_R (1 - a) b (Pp a b (dens φ) t) (Qp a b (dens φ) t) (sl a (dens φ) t) (sl b (dens φ) t)
      0 := by
  rcases le_or_gt (Pp a b (dens φ) t) 0.34 with c | c
  swap
  · exact s15_large2_hi hb hab hs p n0 n1 bn b1 b2 hP hg tt c h2 h3
  have H := adm hb hab hs p t
  have H' : Adm (1 - (1 - a)) b (Pp a b (dens φ) t) (Qp a b (dens φ) t) (sl a (dens φ) t) (sl b (dens φ) t)
      (Mt (dens φ) 1 t) := by rwa [show 1 - (1 - a) = a by ring]
  have w28 : Pp a b (dens φ) t - 0.028 ≤ sl b (dens φ) t := s15_w28 hb hab hs p (by linarith) t
  have hM : Mt (dens φ) 1 t ≤ 1 + sl b (dens φ) t
      + (3 * sl b (dens φ) t - 1) * ((1 - sl a (dens φ) t) / (1 - sl b (dens φ) t)) := by
    have m1 := ps_M1_le hb hab hs p t
    have m2 := ps_Mb_le hb hab hs p t
    simp only at m1
    have R0 : 0 ≤ (1 - sl a (dens φ) t) / (1 - sl b (dens φ) t) :=
      div_nonneg (by linarith [H.u1]) (by linarith [H.u1, H.wu])
    have m := mul_le_mul_of_nonneg_right (show Pp a b (dens φ) t * Mt (dens φ) b t + 2 * sl b (dens φ) t - 1
      ≤ 3 * sl b (dens φ) t - 1 by linarith) R0
    linarith
  exact s15_large2_lo (by linarith) n1 hb bn b1 b2 H' h1 c h3 (not_le.1 (h4 c)) w28 hM

theorem s15_low {a b : ℝ} {φ : ℝ → ℝ} (hb : 0 < b) (hab : b < a) (hs : a + b < 1) (p : Pr a b φ)
    (n0 : 0.10 ≤ 1 - a) (n1 : 1 - a ≤ 0.15) (bn : b < 1 - a) (b1 : b ≤ 0.13) (b2 : 0.13 < 1 - a → b ≤ 0.118)
    {t₀ t : ℝ} (hP : Pp a b (dens φ) t₀ = 0.72 * (1 - a)) (hg : 1 - sl a (dens φ) t₀ ≤ b) (tt : t₀ ≤ t)
    (h1 : Pp a b (dens φ) t < 0.72 * (1 - a)) (h2 : Qp a b (dens φ) t ≤ 0.28) :
    s15_R (1 - a) b (Pp a b (dens φ) t) (Qp a b (dens φ) t) (sl a (dens φ) t) (sl b (dens φ) t)
      ((1 - (1 - (1 - a)) ^ 2) * Qp a b (dens φ) t / Gamma (2 - (1 - (1 - a)))) := by
  exact s15_low_proof hb hab hs p n0 n1 bn b1 b2 hP tt h1 h2

theorem s15_rise1 {a b : ℝ} {φ : ℝ → ℝ} (hb : 0 < b) (hab : b < a) (hs : a + b < 1) (p : Pr a b φ)
    (n0 : 0.10 ≤ 1 - a) (n1 : 1 - a ≤ 0.15) (bn : b < 1 - a) (b1 : b ≤ 0.13) (b2 : 0.13 < 1 - a → b ≤ 0.118)
    {t₀ t : ℝ} (hP : Pp a b (dens φ) t₀ = 0.72 * (1 - a)) (hg : 1 - sl a (dens φ) t₀ ≤ b) (tt : t₀ ≤ t)
    (h1 : Pp a b (dens φ) t < 0.72 * (1 - a)) (h2 : 0.28 < Qp a b (dens φ) t) (h3 : Qp a b (dens φ) t ≤ 0.32) :
    s15_R (1 - a) b (Pp a b (dens φ) t) (Qp a b (dens φ) t) (sl a (dens φ) t) (sl b (dens φ) t)
      (0.65 * ((1 - (1 - (1 - a)) ^ 2) * Qp a b (dens φ) t / Gamma (2 - (1 - (1 - a))))) :=
  s15_frow0 hb hab hs p n0 n1 bn b1 b2 hP tt h1 h2.le h3

theorem s15_rise2 {a b : ℝ} {φ : ℝ → ℝ} (hb : 0 < b) (hab : b < a) (hs : a + b < 1) (p : Pr a b φ)
    (n0 : 0.10 ≤ 1 - a) (n1 : 1 - a ≤ 0.15) (bn : b < 1 - a) (b1 : b ≤ 0.13) (b2 : 0.13 < 1 - a → b ≤ 0.118)
    {t₀ t : ℝ} (hP : Pp a b (dens φ) t₀ = 0.72 * (1 - a)) (hg : 1 - sl a (dens φ) t₀ ≤ b) (tt : t₀ ≤ t)
    (h1 : Pp a b (dens φ) t < 0.72 * (1 - a)) (h2 : 0.32 < Qp a b (dens φ) t) (h3 : Qp a b (dens φ) t ≤ 0.37) :
    s15_R (1 - a) b (Pp a b (dens φ) t) (Qp a b (dens φ) t) (sl a (dens φ) t) (sl b (dens φ) t)
      (0.55 * ((1 - (1 - (1 - a)) ^ 2) * Qp a b (dens φ) t / Gamma (2 - (1 - (1 - a))))) :=
  s15_frow1 hb hab hs p n0 n1 bn b1 b2 hP tt h1 h2.le h3

theorem s15_rise3 {a b : ℝ} {φ : ℝ → ℝ} (hb : 0 < b) (hab : b < a) (hs : a + b < 1) (p : Pr a b φ)
    (n0 : 0.10 ≤ 1 - a) (n1 : 1 - a ≤ 0.15) (bn : b < 1 - a) (b1 : b ≤ 0.13) (b2 : 0.13 < 1 - a → b ≤ 0.118)
    {t₀ t : ℝ} (hP : Pp a b (dens φ) t₀ = 0.72 * (1 - a)) (hg : 1 - sl a (dens φ) t₀ ≤ b) (tt : t₀ ≤ t)
    (h1 : Pp a b (dens φ) t < 0.72 * (1 - a)) (h2 : 0.37 < Qp a b (dens φ) t) (h3 : Qp a b (dens φ) t < 0.411) :
    s15_R (1 - a) b (Pp a b (dens φ) t) (Qp a b (dens φ) t) (sl a (dens φ) t) (sl b (dens φ) t)
      0 := by
  have z : (0:ℝ) * ((1 - (1 - (1 - a)) ^ 2) * Qp a b (dens φ) t / Gamma (2 - (1 - (1 - a)))) = 0 := by norm_num
  rw [← z]
  rcases le_total (Qp a b (dens φ) t) 0.395 with c | c
  · exact s15_frow2 hb hab hs p n0 n1 bn b1 b2 hP tt h1 h2.le c
  · exact s15_frow3 hb hab hs p n0 n1 bn b1 b2 hP tt h1 c h3.le

end Smol1
