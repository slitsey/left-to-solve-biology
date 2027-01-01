import Pos.S15c1
import Pos.S15g

namespace Smol1
open Real MeasureTheory Set

/-- NEXT-CONTACT after the downward contact, `p ≤ P ≤ .15`, `q > .30` -/
theorem s15_contact2 {a b : ℝ} {φ : ℝ → ℝ} (hb : 0 < b) (hab : b < a) (hs : a + b < 1) (p : Pr a b φ)
    (n0 : 0.10 ≤ 1 - a) (n1 : 1 - a ≤ 0.15) (bn : b < 1 - a) (b1 : b ≤ 0.13) (b2 : 0.13 < 1 - a → b ≤ 0.118)
    {t₀ t : ℝ} (hP : Pp a b (dens φ) t₀ = 0.72 * (1 - a)) (hg : 1 - sl a (dens φ) t₀ ≤ b) (tt : t₀ ≤ t)
    (h1 : 0.72 * (1 - a) ≤ Pp a b (dens φ) t) (h2 : Pp a b (dens φ) t ≤ 0.15) (h3 : 0.30 < Qp a b (dens φ) t) :
    s15_R (1 - a) b (Pp a b (dens φ) t) (Qp a b (dens φ) t) (sl a (dens φ) t) (sl b (dens φ) t)
      0 := by
  have hq : Qp a b (dens φ) t < 0.411 := si_ceiling hb hab hs p n0 n1 bn b1 hP
    (s15_joining hb hab hs p n0 n1 bn b1 hP hg) tt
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
  exact s15_contact n0 n1 hb bn b1 b2 H' h1 h2 w28 h3 hq hM

end Smol1
