import Pos.S15c
import Pos.S15I
import Pos.S15e
import Pos.S15f
import Pos.S15j

namespace Smol1
open Real MeasureTheory Set

/-- everything after the first downward contact with `p = .72 n` (FINAL-JOIN) -/
theorem s15_post {a b : ℝ} {φ : ℝ → ℝ} (hb : 0 < b) (hab : b < a) (hs : a + b < 1) (p : Pr a b φ)
    (n0 : 0.10 ≤ 1 - a) (n1 : 1 - a ≤ 0.15) (bn : b < 1 - a) (b1 : b ≤ 0.13) (b2 : 0.13 < 1 - a → b ≤ 0.118)
    {t₀ t : ℝ} (hP : Pp a b (dens φ) t₀ = 0.72 * (1 - a)) (hg : 1 - sl a (dens φ) t₀ ≤ b) (tt : t₀ ≤ t) :
    s15_R (1 - a) b (Pp a b (dens φ) t) (Qp a b (dens φ) t) (sl a (dens φ) t) (sl b (dens φ) t)
      (s15_v (1 - a) (Pp a b (dens φ) t) (Qp a b (dens φ) t)) := by
  have hq0 : Qp a b (dens φ) t₀ < 0.16 := s15_joining hb hab hs p n0 n1 bn b1 hP hg
  have hq : Qp a b (dens φ) t < 0.411 := si_ceiling hb hab hs p n0 n1 bn b1 hP hq0 tt
  have h727 := si_peak727 hb hab hs p n0 n1 bn b1 t
  unfold s15_v
  simp only
  by_cases c1 : 0.15 ≤ Pp a b (dens φ) t ∧ Pp a b (dens φ) t ≤ 0.34 ∧ 0.37 ≤ Qp a b (dens φ) t
  · rw [if_pos c1]; exact s15_turn hb hab hs p n0 n1 bn b1 b2 hP hg tt c1.1 c1.2.1 c1.2.2
  rw [if_neg c1]
  by_cases c2 : 0.602 < Pp a b (dens φ) t
  · rw [if_pos c2]; exact s15_top hb hab hs p n0 n1 bn b1 b2 hP hg tt c2
  rw [if_neg c2]
  by_cases c3 : 0.72 * (1 - a) ≤ Pp a b (dens φ) t
  · rw [if_pos c3]
    by_cases c4 : Qp a b (dens φ) t ≤ 0.30
    · rw [if_pos c4]
      rcases le_total 0.15 (Pp a b (dens φ) t) with d | d
      · exact s15_large1 hb hab hs p n0 n1 bn b1 b2 hP hg tt d (not_lt.1 c2) c4
      · exact s15_contact1 hb hab hs p n0 n1 bn b1 b2 hP hg tt c3 d c4
    · rw [if_neg c4]
      rcases le_total 0.15 (Pp a b (dens φ) t) with d | d
      · exact s15_large2 hb hab hs p n0 n1 bn b1 b2 hP hg tt d (not_lt.1 c2) (not_le.1 c4)
          (fun e f => c1 ⟨d, e, f⟩)
      · exact s15_contact2 hb hab hs p n0 n1 bn b1 b2 hP hg tt c3 d (not_le.1 c4)
  rw [if_neg c3]
  have c3' := not_le.1 c3
  by_cases c5 : Qp a b (dens φ) t ≤ 0.28
  · rw [if_pos c5]; exact s15_low hb hab hs p n0 n1 bn b1 b2 hP hg tt c3' c5
  rw [if_neg c5]
  by_cases c6 : Qp a b (dens φ) t ≤ 0.32
  · rw [if_pos c6]; exact s15_rise1 hb hab hs p n0 n1 bn b1 b2 hP hg tt c3' (not_le.1 c5) c6
  rw [if_neg c6]
  by_cases c7 : Qp a b (dens φ) t ≤ 0.37
  · rw [if_pos c7]; exact s15_rise2 hb hab hs p n0 n1 bn b1 b2 hP hg tt c3' (not_le.1 c6) c7
  rw [if_neg c7]
  exact s15_rise3 hb hab hs p n0 n1 bn b1 b2 hP hg tt c3' (not_le.1 c7) hq

end Smol1
