import Pos.S15Ij
/-! S15 profile estimates, part k: rows 1 and 2 of band two. -/
open MeasureTheory Set Filter Topology Real Bio.smoluchowski_self_similar_uniqueness
namespace Smol1
noncomputable section

/-- the coefficient `1 + λ b` on band two -/
def si_cB (b : ℝ) : ℝ → ℝ :=
  si_c 0.16 0.24 0.32 0.40 0.48 (1 + 0.50 * b) (1 + 0.50 * b) (1 + 0.56 * b) (1 + 0.74 * b) (1 + 0.96 * b) (1 + 1.45 * b)
/-- the peak of band two -/
def si_MB (a b : ℝ) : ℝ := 0.516 + 1.60 * (0.13 - b) - 0.65 * (0.15 - (1 - a))

lemma si_cB12 {b : ℝ} (b0 : 0 < b) (b13 : b ≤ 0.13) :
    ∀ c ∈ [1 + 0.50 * b, 1 + 0.50 * b, 1 + 0.56 * b, 1 + 0.74 * b, 1 + 0.96 * b, 1 + 1.45 * b], 1 ≤ c ∧ c ≤ 2 := by
  intro c hc; simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with h | h | h | h | h | h <;> subst h <;> constructor <;> linarith

set_option maxHeartbeats 400000 in
lemma si_B12 {a b : ℝ} {φ : ℝ → ℝ} (hb : 0 < b) (hab : b < a) (hs : a + b < 1) (p : Pr a b φ)
    (n0 : 0.125 ≤ 1 - a) (n1 : 1 - a ≤ 0.15) (bn : b < 1 - a) (b13 : b ≤ 0.13) (t : ℝ)
    (hp0 : 0.72 * (1 - a) ≤ Pp a b (dens φ) t) (Pv : Pp a b (dens φ) t ≤ 0.24)
    (hF : Qp a b (dens φ) t * (1 - sl b (dens φ) t) < b / 1.78) (M0M : 0.503 ≤ si_MB a b) :
    let F := Qp a b (dens φ) t * (1 - sl b (dens φ) t)
    let P := Pp a b (dens φ) t
    let S := si_S (1 - a) (0.72 * (1 - a)) (si_cB b)
    1 - sl a (dens φ) t < b ∧ (S (si_MB a b) + b * (1 + log (1.78 / b)) < S P - b * log F + 1.78 * F →
      (max (1 - a) (si_cB b P * P) - (1 - a)) * ((1 - sl a (dens φ) t) - 1.78 * F) + (b - 1.78 * F) *
        (P * Mt (dens φ) b t * (1 + (1 - sl a (dens φ) t) / (1 - sl b (dens φ) t)) - max (1 - a) (si_cB b P * P)) ≤ 0) := by
  intro F P S
  have H := adm hb hab hs p t
  have q0 : 0 < Qp a b (dens φ) t := H.Q0
  have w1 : sl b (dens φ) t < 1 := H.wu.trans_lt H.u1
  have u1 : sl a (dens φ) t < 1 := H.u1
  have u0 : 0 ≤ sl a (dens φ) t := H.w0.le.trans H.wu
  have P0 : 0 < Pp a b (dens φ) t := H.P0
  have F0 : 0 < F := mul_pos q0 (sub_pos.2 w1)
  have a85 : (0.85:ℝ) ≤ a := by linarith
  have m0 : 0 < 1 - b := by linarith
  have r0 : 0 ≤ (1 - a) / (1 - b) := div_nonneg (by linarith) m0.le
  have rk : (1 - a) / (1 - b) ≤ (1 - a) * (100 / 87) := by
    rw [div_le_iff₀ m0]
    have := mul_le_mul_of_nonneg_left (show 87 / 100 ≤ 1 - b by linarith) (show 0 ≤ 1 - a by linarith)
    linarith
  have r1 : (1 - a) / (1 - b) ≤ 5 / 29 := by linarith
  have tan45 := si_t45B hb a85 b13 P0.le q0 u0 u1.le H.wP
  have tan12 := si_t12B hb a85 b13 P0.le q0 u0 u1.le H.wP
  have Mb12 : Mt (dens φ) b t ≤ 1.2 := (si_Mb4 hb hab hs p t).trans (si_4b hb.le b13)
  have Mb0 := (ps_Mj_pos hb hab hs p t (j := b) (by linarith) (by linarith)).le
  have y0 : 0 ≤ (1 - sl a (dens φ) t) / (1 - sl b (dens φ) t) / Qp a b (dens φ) t :=
    div_nonneg (div_nonneg (by linarith) (by linarith)) q0.le
  have c1 : ∀ z, 1 ≤ si_cB b z ∧ |si_cB b z| ≤ 2 := fun z => si_c_ge (si_cB12 hb b13)
  have mc : Measurable (si_cB b) := si_c_meas _ _ _ _ _ _ _ _ _ _ _
  have p00 : 0 < 0.72 * (1 - a) := by linarith
  have gap : ∀ v, P ≤ v → v ≤ si_MB a b →
      si_MB a b - v - (1 - a) * log (si_MB a b / v) ≤ S (si_MB a b) - S P := fun v h1 h2 =>
    si_S_gap mc (fun z => (c1 z).2) p00 (fun z => (c1 z).1) hp0 h1 h2
  have l2 := log_two_gt_d9
  have l2' := log_two_lt_d9
  rcases le_or_gt P 0.16 with v1 | v1
  · have hX : (0.681:ℝ) ≤ P ^ ((1 - a) / (1 - b)) :=
      si_Xr1 (n := 1 - a) (N := 0.15) (k := 100 / 87) (r1 := 5 / 29) (by linarith) n1 (by norm_num) hp0 r0 rk
        (by norm_num) (by norm_num)
        (si_root (p := 5) (q := 29) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num))
    obtain ⟨f0, f1, eF, qb, yb⟩ := si_row (U := 0.678) (D := 0.083) (L := 1.78) (j := 0.018) (s := 0.721) (v := 0.16)
      (lr := 0.681) (B := 0.13) (n0 := 0.125) (α := 0.086) (β := 1.37) hb hab hs p t b13 n0 (by norm_num) tan45 v1 hX hF
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    set f := 1.78 * (Qp a b (dens φ) t * (1 - sl b (dens φ) t)) / b with hf
    obtain ⟨gy, -⟩ := si_gJ (g := 1 - sl a (dens φ) t) (P := P) (Mb := Mt (dens φ) b t) q0 w1
    refine ⟨si_small (L := 1.78) (U := 0.678) (D := 0.083) hb (by norm_num) f0 f1 eF gy (by norm_num) (by norm_num) yb,
      fun h => ?_⟩
    have th := si_th hb (by norm_num) F0 f0 eF h
    have lg : log (0.503 / 0.16) = log 2 + log (503 / 320) := by
      rw [si_lg2 (y := 503 / 320) 1 (by norm_num) (by norm_num)]; norm_num
    have lf : log (0.12:ℝ) = -(3 * log 2 + log (25 / 24)) := by
      rw [show (0.12:ℝ) = (25 / 3 : ℝ)⁻¹ by norm_num, log_inv, si_lg2 (x := 25 / 3) (y := 25 / 24) 3 (by norm_num) (by norm_num)]
      norm_num
    have e1 : log (503 / 320 : ℝ) ≤ 0.45230 := si_lub (by norm_num) (by norm_num)
    have e2 : log (25 / 24 : ℝ) ≤ 0.04083 := si_lub (by norm_num) (by norm_num)
    have fb : f < 0.12 := by
      refine si_thr (B := 0.13) (g := 0.12) (G := 0.503 - 0.16 - 0.15 * log (0.503 / 0.16)) hb b13 f1.le
        (by norm_num) (by norm_num) th f0
        ((si_gapM (n := 1 - a) (by linarith) n1 (by norm_num) (by norm_num) (by norm_num) M0M).trans
          (gap 0.16 v1 (by linarith))) ?_
      rw [lg, lf]; linarith
    have q12 : Qp a b (dens φ) t ≤ 0.100 * b := by
      have h1 := si_qb (v := 0.16) (j := 0.0062) (s := 0.769) (L := 1.78) (Bc := 1.68) (Ac := 0.028) hb.le q0.le f0.le
        v1 (by norm_num) (by norm_num) tan12 eF (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      refine h1.trans ?_
      have := mul_le_mul_of_nonneg_left (show 0.0062 + 0.769 * f ≤ 0.100 by linarith) hb.le
      linarith
    have yc := si_yc (c := 1.54) (n0 := 0.125) (Q := 0.013) (lr := 0.681) hb hab hs p t (by norm_num) n0 (by norm_num)
      (by linarith) hX (by norm_num)
    have hm := si_M1a (μ := 1.2) (Q := 0.013) (v := 0.16) hb hab hs p t v1 Mb12 (by linarith) (by norm_num) (by norm_num)
    have hMb := si_Mb_chord (B := 0.13) (ν := 0.22) hb hab hs p t b13 hm (by norm_num)
      (si_pow (p := 13) (q := 100) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num))
    have ec : si_cB b P = 1 + 0.50 * b := by simp only [si_cB, si_c, if_pos v1]
    rw [ec]
    exact si_direct (B := 0.13) (ν := 0.22) (lam := 0.50) (qc := 0.100) (yc := 1.54) (f := f) hb b13 q0 w1 rfl f1.le
      eF F0 Mb0 q12 yc y0 (by norm_num) hMb (by norm_num) (by norm_num) (by norm_num) P0
  · have hX : (0.729:ℝ) ≤ P ^ ((1 - a) / (1 - b)) :=
      si_Xr (l := 0.16) (by norm_num) (by norm_num) v1.le r0 r1
        (si_root (p := 5) (q := 29) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num))
    obtain ⟨f0, f1, eF, qb, yb⟩ := si_row (U := 0.724) (D := 0.096) (L := 1.78) (j := 0.031) (s := 0.839) (v := 0.24)
      (lr := 0.729) (B := 0.13) (n0 := 0.125) (α := 0.086) (β := 1.37) hb hab hs p t b13 n0 (by norm_num) tan45 Pv hX hF
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    set f := 1.78 * (Qp a b (dens φ) t * (1 - sl b (dens φ) t)) / b with hf
    obtain ⟨gy, -⟩ := si_gJ (g := 1 - sl a (dens φ) t) (P := P) (Mb := Mt (dens φ) b t) q0 w1
    refine ⟨si_small (L := 1.78) (U := 0.724) (D := 0.096) hb (by norm_num) f0 f1 eF gy (by norm_num) (by norm_num) yb,
      fun h => ?_⟩
    have th := si_th hb (by norm_num) F0 f0 eF h
    have lg : log (0.503 / 0.24) = log 2 + log (503 / 480) := by
      rw [si_lg2 (y := 503 / 480) 1 (by norm_num) (by norm_num)]; norm_num
    have lf : log (0.14:ℝ) = -(2 * log 2 + log (25 / 14)) := by
      rw [show (0.14:ℝ) = (50 / 7 : ℝ)⁻¹ by norm_num, log_inv, si_lg2 (x := 50 / 7) (y := 25 / 14) 2 (by norm_num) (by norm_num)]
      norm_num
    have e1 : log (503 / 480 : ℝ) ≤ 0.04683 := si_lub (by norm_num) (by norm_num)
    have e2 : log (25 / 14 : ℝ) ≤ 0.57984 := si_lub (by norm_num) (by norm_num)
    have fb : f < 0.14 := by
      refine si_thr (B := 0.13) (g := 0.14) (G := 0.503 - 0.24 - 0.15 * log (0.503 / 0.24)) hb b13 f1.le
        (by norm_num) (by norm_num) th f0
        ((si_gapM (n := 1 - a) (by linarith) n1 (by norm_num) (by norm_num) (by norm_num) M0M).trans
          (gap 0.24 Pv (by linarith))) ?_
      rw [lg, lf]; linarith
    have q12 : Qp a b (dens φ) t ≤ 0.144 * b := by
      have h1 := si_qb (v := 0.24) (j := 0.0113) (s := 0.942) (L := 1.78) (Bc := 1.68) (Ac := 0.028) hb.le q0.le f0.le
        Pv (by norm_num) (by norm_num) tan12 eF (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      refine h1.trans ?_
      have := mul_le_mul_of_nonneg_left (show 0.0113 + 0.942 * f ≤ 0.144 by linarith) hb.le
      linarith
    have yc := si_yc (c := 1.42) (n0 := 0.125) (Q := 0.0188) (lr := 0.729) hb hab hs p t (by norm_num) n0 (by norm_num)
      (by linarith) hX (by norm_num)
    have hm := si_M1a (μ := 1.2) (Q := 0.0188) (v := 0.24) hb hab hs p t Pv Mb12 (by linarith) (by norm_num) (by norm_num)
    have hMb := si_Mb_chord (B := 0.13) (ν := 0.28) hb hab hs p t b13 hm (by norm_num)
      (si_pow (p := 13) (q := 100) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num))
    have ec : si_cB b P = 1 + 0.50 * b := by simp only [si_cB, si_c, if_neg (not_le.2 v1), if_pos (show P ≤ _ from Pv)]
    rw [ec]
    exact si_direct (B := 0.13) (ν := 0.28) (lam := 0.50) (qc := 0.144) (yc := 1.42) (f := f) hb b13 q0 w1 rfl f1.le
      eF F0 Mb0 q12 yc y0 (by norm_num) hMb (by norm_num) (by norm_num) (by norm_num) P0

end
end Smol1
