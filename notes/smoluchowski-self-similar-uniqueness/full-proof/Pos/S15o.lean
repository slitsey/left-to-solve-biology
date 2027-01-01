import Pos.S15m

namespace Smol1
open Real MeasureTheory Set

/-! NEXT-TURN s1: the affine ceilings, from the tangents of COMMON-TURN (3). -/

/-- `c^(k/100) ≤ d` from `c^k ≤ d^100` -/
lemma s15_rp100 {c d e : ℝ} (k : ℕ) (c0 : 0 ≤ c) (d0 : 0 ≤ d) (he : e = (k:ℝ) / (100:ℕ)) (h : c ^ k ≤ d ^ 100) :
    c ^ e ≤ d := by
  rw [he]; exact s15_rp_le c0 d0 (by norm_num) h

/-- one row: tangent at `x`, line `Q` -/
lemma s15_Qrow {a b r x v c0 Q : ℝ} {φ : ℝ → ℝ} (hb : 0 < b) (hab : b < a) (hs : a + b < 1) (p : Pr a b φ)
    (n0 : 0.10 ≤ 1 - a) (n1 : 1 - a ≤ 0.15) (bn : b < 1 - a) (b1 : b ≤ 0.13) {t₀ t : ℝ}
    (hP : Pp a b (dens φ) t₀ = 0.72 * (1 - a)) (hq0 : Qp a b (dens φ) t₀ < 0.16) (tt : t₀ ≤ t)
    (q16 : 0.16 ≤ Qp a b (dens φ) t) (nr : 1 - a ≤ r) (rx : r ≤ x) (x1 : x < 1)
    (rw' : r ≤ sl b (dens φ) t) (vw : v ≤ sl b (dens φ) t)
    (h0 : 0.411 * ((x / r) ^ r * ((1 - x) / (1 - r)) ^ (1 - r)) ≤ c0)
    (h1 : 0 < 1 + (x - r) / (x * (1 - x)) * (v - x))
    (h2 : c0 ≤ Q * (1 + (x - r) / (x * (1 - x)) * (v - x))) : Qp a b (dens φ) t ≤ Q :=
  le_of_mul_le_mul_right
    ((s15_tan hb hab hs p n0 n1 bn b1 hP hq0 tt q16 nr rx x1 rw' vw h0).trans h2) h1

/-- the six tangent rows of NEXT-TURN -/
lemma s15_turnQ {a b : ℝ} {φ : ℝ → ℝ} (hb : 0 < b) (hab : b < a) (hs : a + b < 1) (p : Pr a b φ)
    (n0 : 0.10 ≤ 1 - a) (n1 : 1 - a ≤ 0.15) (bn : b < 1 - a) (b1 : b ≤ 0.13) {t₀ t : ℝ}
    (hP : Pp a b (dens φ) t₀ = 0.72 * (1 - a)) (hq0 : Qp a b (dens φ) t₀ < 0.16) (tt : t₀ ≤ t)
    (q16 : 0.16 ≤ Qp a b (dens φ) t) (P15 : 0.15 ≤ Pp a b (dens φ) t) (P34 : Pp a b (dens φ) t ≤ 0.34) :
    (1 - a ≤ 0.13 → Pp a b (dens φ) t - 0.028 ≤ sl b (dens φ) t →
      (0.18 ≤ Pp a b (dens φ) t → Pp a b (dens φ) t ≤ 0.23 →
        Qp a b (dens φ) t ≤ 0.410 - 0.140 * (Pp a b (dens φ) t - 0.21)) ∧
      (0.23 ≤ Pp a b (dens φ) t → Pp a b (dens φ) t ≤ 0.30 →
        Qp a b (dens φ) t ≤ 0.400 - 0.246 * (Pp a b (dens φ) t - 0.26)) ∧
      (0.30 ≤ Pp a b (dens φ) t →
        Qp a b (dens φ) t ≤ 0.380 - 0.344 * (Pp a b (dens φ) t - 0.33))) ∧
    (Pp a b (dens φ) t - 0.025 ≤ sl b (dens φ) t →
      (137 / 700 ≤ Pp a b (dens φ) t → Pp a b (dens φ) t ≤ 0.23 →
        Qp a b (dens φ) t ≤ 0.4115 - 0.105 * (Pp a b (dens φ) t - 0.21)) ∧
      (0.23 ≤ Pp a b (dens φ) t → Pp a b (dens φ) t ≤ 0.30 →
        Qp a b (dens φ) t ≤ 0.404 - 0.204 * (Pp a b (dens φ) t - 0.26)) ∧
      (0.30 ≤ Pp a b (dens φ) t →
        Qp a b (dens φ) t ≤ 0.387 - 0.312 * (Pp a b (dens φ) t - 0.33))) := by
  constructor
  · intro nA wW
    refine ⟨fun l u => ?_, fun l u => ?_, fun l => ?_⟩
    · refine s15_Qrow (r := 0.13) (x := 0.182) (v := Pp a b (dens φ) t - 0.028) (c0 := 0.4071) hb hab hs p n0 n1 bn b1
        hP hq0 tt q16 nA (by norm_num) (by norm_num) (by linarith) wW ?_ ?_ ?_
      · have A := s15_rp100 (c := 0.182 / 0.13) (d := 1.04472) (e := 0.13) 13 (by norm_num) (by norm_num) (by norm_num)
          (by norm_num)
        have B := s15_rp100 (c := (1 - 0.182) / (1 - 0.13)) (d := 0.9479) (e := 1 - 0.13) 87 (by norm_num)
          (by norm_num) (by norm_num) (by norm_num)
        have := mul_le_mul A B (rpow_nonneg (by norm_num) _) (by norm_num)
        linarith
      all_goals
        have e : Pp a b (dens φ) t - 0.028 - 0.182 = Pp a b (dens φ) t - 0.21 := by ring
        rw [e]
        generalize Pp a b (dens φ) t = P at l u ⊢
        norm_num
      · linarith
      · nlinarith only [mul_nonneg (sub_nonneg.2 l) (sub_nonneg.2 u), l, u]
    · refine s15_Qrow (r := 0.13) (x := 0.232) (v := Pp a b (dens φ) t - 0.028) (c0 := 0.3977) hb hab hs p n0 n1 bn b1
        hP hq0 tt q16 nA (by norm_num) (by norm_num) (by linarith) wW ?_ ?_ ?_
      · have A := s15_rp100 (c := 0.232 / 0.13) (d := 1.0783) (e := 0.13) 13 (by norm_num) (by norm_num) (by norm_num)
          (by norm_num)
        have B := s15_rp100 (c := (1 - 0.232) / (1 - 0.13)) (d := 0.89719) (e := 1 - 0.13) 87 (by norm_num)
          (by norm_num) (by norm_num) (by norm_num)
        have := mul_le_mul A B (rpow_nonneg (by norm_num) _) (by norm_num)
        linarith
      all_goals
        have e : Pp a b (dens φ) t - 0.028 - 0.232 = Pp a b (dens φ) t - 0.26 := by ring
        rw [e]
        generalize Pp a b (dens φ) t = P at l u ⊢
        norm_num
      · linarith
      · nlinarith only [mul_nonneg (sub_nonneg.2 l) (sub_nonneg.2 u), l, u]
    · refine s15_Qrow (r := 0.13) (x := 0.302) (v := Pp a b (dens φ) t - 0.028) (c0 := 0.3787) hb hab hs p n0 n1 bn b1
        hP hq0 tt q16 nA (by norm_num) (by norm_num) (by linarith) wW ?_ ?_ ?_
      · have A := s15_rp100 (c := 0.302 / 0.13) (d := 1.1159) (e := 0.13) 13 (by norm_num) (by norm_num) (by norm_num)
          (by norm_num)
        have B := s15_rp100 (c := (1 - 0.302) / (1 - 0.13)) (d := 0.82562) (e := 1 - 0.13) 87 (by norm_num)
          (by norm_num) (by norm_num) (by norm_num)
        have := mul_le_mul A B (rpow_nonneg (by norm_num) _) (by norm_num)
        linarith
      all_goals
        have u := P34
        have e : Pp a b (dens φ) t - 0.028 - 0.302 = Pp a b (dens φ) t - 0.33 := by ring
        rw [e]
        generalize Pp a b (dens φ) t = P at l u ⊢
        norm_num
      · linarith
      · nlinarith only [mul_nonneg (sub_nonneg.2 l) (sub_nonneg.2 u), l, u]
  · intro wW
    refine ⟨fun l u => ?_, fun l u => ?_, fun l => ?_⟩
    · refine s15_Qrow (r := 0.15) (x := 0.185) (v := Pp a b (dens φ) t - 0.025) (c0 := 0.4093) hb hab hs p n0 n1 bn b1
        hP hq0 tt q16 n1 (by norm_num) (by norm_num) (by linarith) wW ?_ ?_ ?_
      · have A := s15_rp100 (c := 0.185 / 0.15) (d := 1.03197) (e := 0.15) 15 (by norm_num) (by norm_num) (by norm_num)
          (by norm_num)
        have B := s15_rp100 (c := (1 - 0.185) / (1 - 0.15)) (d := 0.96490) (e := 1 - 0.15) 85 (by norm_num)
          (by norm_num) (by norm_num) (by norm_num)
        have := mul_le_mul A B (rpow_nonneg (by norm_num) _) (by norm_num)
        linarith
      all_goals
        have e : Pp a b (dens φ) t - 0.025 - 0.185 = Pp a b (dens φ) t - 0.21 := by ring
        rw [e]
        generalize Pp a b (dens φ) t = P at l u ⊢
        norm_num
      · linarith
      · nlinarith only [mul_nonneg (sub_nonneg.2 l) (sub_nonneg.2 u), l, u]
    · refine s15_Qrow (r := 0.15) (x := 0.235) (v := Pp a b (dens φ) t - 0.025) (c0 := 0.402) hb hab hs p n0 n1 bn b1
        hP hq0 tt q16 n1 (by norm_num) (by norm_num) (by linarith) wW ?_ ?_ ?_
      · have A := s15_rp100 (c := 0.235 / 0.15) (d := 1.06967) (e := 0.15) 15 (by norm_num) (by norm_num) (by norm_num)
          (by norm_num)
        have B := s15_rp100 (c := (1 - 0.235) / (1 - 0.15)) (d := 0.91434) (e := 1 - 0.15) 85 (by norm_num)
          (by norm_num) (by norm_num) (by norm_num)
        have := mul_le_mul A B (rpow_nonneg (by norm_num) _) (by norm_num)
        linarith
      all_goals
        have e : Pp a b (dens φ) t - 0.025 - 0.235 = Pp a b (dens φ) t - 0.26 := by ring
        rw [e]
        generalize Pp a b (dens φ) t = P at l u ⊢
        norm_num
      · linarith
      · nlinarith only [mul_nonneg (sub_nonneg.2 l) (sub_nonneg.2 u), l, u]
    · refine s15_Qrow (r := 0.15) (x := 0.305) (v := Pp a b (dens φ) t - 0.025) (c0 := 0.3853) hb hab hs p n0 n1 bn b1
        hP hq0 tt q16 n1 (by norm_num) (by norm_num) (by linarith) wW ?_ ?_ ?_
      · have A := s15_rp100 (c := 0.305 / 0.15) (d := 1.11233) (e := 0.15) 15 (by norm_num) (by norm_num) (by norm_num)
          (by norm_num)
        have B := s15_rp100 (c := (1 - 0.305) / (1 - 0.15)) (d := 0.84273) (e := 1 - 0.15) 85 (by norm_num)
          (by norm_num) (by norm_num) (by norm_num)
        have := mul_le_mul A B (rpow_nonneg (by norm_num) _) (by norm_num)
        linarith
      all_goals
        have u := P34
        have e : Pp a b (dens φ) t - 0.025 - 0.305 = Pp a b (dens φ) t - 0.33 := by ring
        rw [e]
        generalize Pp a b (dens φ) t = P at l u ⊢
        norm_num
      · linarith
      · nlinarith only [mul_nonneg (sub_nonneg.2 l) (sub_nonneg.2 u), l, u]

end Smol1
