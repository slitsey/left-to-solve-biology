import Pos.S15Il
/-! S15 profile estimates, part m: rows 5 and 6 of band two and the comparison from `P = .72 n`. -/
open MeasureTheory Set Filter Topology Real Bio.smoluchowski_self_similar_uniqueness
namespace Smol1
noncomputable section

set_option maxHeartbeats 400000 in
/-- row 5, with the sharper tilted inequality -/
lemma si_B5 {a b : ℝ} {φ : ℝ → ℝ} (hb : 0 < b) (hab : b < a) (hs : a + b < 1) (p : Pr a b φ)
    (n0 : 0.125 ≤ 1 - a) (n1 : 1 - a ≤ 0.15) (bn : b < 1 - a) (b13 : b ≤ 0.13) (t : ℝ)
    (v0 : 0.40 < Pp a b (dens φ) t) (Pv : Pp a b (dens φ) t ≤ 0.48)
    (hF : Qp a b (dens φ) t * (1 - sl b (dens φ) t) < b / 1.78) :
    let F := Qp a b (dens φ) t * (1 - sl b (dens φ) t)
    let P := Pp a b (dens φ) t
    1 - sl a (dens φ) t < b ∧
      (max (1 - a) (si_cB b P * P) - (1 - a)) * ((1 - sl a (dens φ) t) - 1.78 * F) + (b - 1.78 * F) *
        (P * Mt (dens φ) b t * (1 + (1 - sl a (dens φ) t) / (1 - sl b (dens φ) t)) - max (1 - a) (si_cB b P * P)) ≤ 0 := by
  intro F P
  have H := adm hb hab hs p t
  have q0 : 0 < Qp a b (dens φ) t := H.Q0
  have w1 : sl b (dens φ) t < 1 := H.wu.trans_lt H.u1
  have u1 : sl a (dens φ) t < 1 := H.u1
  have u0 : 0 ≤ sl a (dens φ) t := H.w0.le.trans H.wu
  have P0 : 0 < Pp a b (dens φ) t := H.P0
  have a85 : (0.85:ℝ) ≤ a := by linarith
  have m0 : 0 < 1 - b := by linarith
  have r0 : 0 ≤ (1 - a) / (1 - b) := div_nonneg (by linarith) m0.le
  have r1 : (1 - a) / (1 - b) ≤ 5 / 29 := by rw [div_le_iff₀ m0]; linarith
  have tan45 := si_t45B hb a85 b13 P0.le q0 u0 u1.le H.wP
  have Mb12 : Mt (dens φ) b t ≤ 1.2 := (si_Mb4 hb hab hs p t).trans (si_4b hb.le b13)
  have Mb0 := (ps_Mj_pos hb hab hs p t (j := b) (by linarith) (by linarith)).le
  have y0 : 0 ≤ (1 - sl a (dens φ) t) / (1 - sl b (dens φ) t) / Qp a b (dens φ) t :=
    div_nonneg (div_nonneg (by linarith) (by linarith)) q0.le
  have v16 : ¬ P ≤ 0.16 := not_le.2 (by simp only [P]; linarith)
  have v24 : ¬ P ≤ 0.24 := not_le.2 (by simp only [P]; linarith)
  have v32 : ¬ P ≤ 0.32 := not_le.2 (by simp only [P]; linarith)
  have v40 : ¬ P ≤ 0.40 := not_le.2 v0
  have hX : (0.8535:ℝ) ≤ P ^ ((1 - a) / (1 - b)) :=
    si_Xr (l := 0.40) (by norm_num) (by norm_num) v0.le r0 r1
      (si_root (p := 5) (q := 29) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num))
  obtain ⟨f0, f1, eF, qb, yb⟩ := si_row (U := 0.839) (D := 0.188) (L := 1.78) (j := 0.121) (s := 1.650) (v := 0.48)
    (lr := 0.8535) (B := 0.13) (n0 := 0.125) (α := 0.086) (β := 1.37) hb hab hs p t b13 n0 (by norm_num) tan45 Pv hX hF
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  set f := 1.78 * (Qp a b (dens φ) t * (1 - sl b (dens φ) t)) / b with hf
  obtain ⟨gy, -⟩ := si_gJ (g := 1 - sl a (dens φ) t) (P := P) (Mb := Mt (dens φ) b t) q0 w1
  refine ⟨si_small (L := 1.78) (U := 0.839) (D := 0.188) hb (by norm_num) f0 f1 eF gy (by norm_num) (by norm_num) yb, ?_⟩
  have yb' : (1 - sl a (dens φ) t) / (1 - sl b (dens φ) t) / Qp a b (dens φ) t * 0.651 ≤ 1 :=
    le_trans (mul_le_mul_of_nonneg_left (by linarith) y0) yb
  have k1 : 1.576 * Qp a b (dens φ) t - 2 * (Qp a b (dens φ) t * (1 - sl b (dens φ) t)) ≤ 0.2168 := by
    have e : 2 * (Qp a b (dens φ) t * (1 - sl b (dens φ) t)) = 2 * b / 1.78 * f := by
      have h : Qp a b (dens φ) t * (1 - sl b (dens φ) t) = b * f / 1.78 := by
        change F = b * f / 1.78
        rw [eq_div_iff (by norm_num), mul_comm]; exact eF
      rw [h]; ring
    rw [e]
    have h1 := mul_le_mul_of_nonneg_left qb (show (0:ℝ) ≤ 1.576 by norm_num)
    have h2 : 0 ≤ b * (1.576 * 1.650 - 2 / 1.78) * (1 - f) :=
      mul_nonneg (mul_nonneg hb.le (by norm_num)) (by linarith)
    have h3 : b * (1.576 * (0.121 + 1.650) - 2 / 1.78) ≤ 0.2168 :=
      (mul_le_mul_of_nonneg_right b13 (by norm_num)).trans (by norm_num)
    linear_combination h1 + h2 + h3
  have hm : Mt (dens φ) 1 t ≤ 1.910 :=
    (si_M1t (A0 := 1.576) (X := 0.2168) (Y := 0.651) (v := 0.48) hb hab hs p t Pv Mb12 (by norm_num) (by norm_num) yb' k1
      (by norm_num)).trans (by norm_num)
  have hMb := si_Mb_chord (B := 0.13) (ν := 0.68) hb hab hs p t b13 hm (by norm_num)
    (si_pow (p := 13) (q := 100) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num))
  have ec : si_cB b P = 1 + 0.96 * b := by
    simp only [si_cB, si_c, if_neg v16, if_neg v24, if_neg v32, if_neg v40, if_pos (show P ≤ _ from Pv)]
  rw [ec]
  refine si_qrow (B := 0.13) (N := 0.15) (l := 0.40) (j := 0.121) (s := 1.650) (U := 0.839) (D := 0.188) (ν := 0.68)
    (lam := 0.96) (z := 0.96 + (1 - 0.15 / 0.40) / 0.13) (f := f) hb b13 q0 w1 rfl f0 f1 eF (by norm_num) y0 yb qb
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) Mb0 hMb (by norm_num) v0.le (by norm_num)
    (by linarith) n1 (by norm_num) (by norm_num) le_rfl ?_
  refine si_quadE (by norm_num) (by norm_num) f0.le f1.le ?_
  first
    | (refine Or.inl ?_; norm_num; done)
    | (refine Or.inr ?_; norm_num; done)
    | (refine Or.inr ?_; norm_num)

set_option maxHeartbeats 400000 in
lemma si_B6 {a b : ℝ} {φ : ℝ → ℝ} (hb : 0 < b) (hab : b < a) (hs : a + b < 1) (p : Pr a b φ)
    (n0 : 0.125 ≤ 1 - a) (n1 : 1 - a ≤ 0.15) (bn : b < 1 - a) (b13 : b ≤ 0.13) (t : ℝ)
    (v0 : 0.48 < Pp a b (dens φ) t) (Pv : Pp a b (dens φ) t ≤ 0.724 - 1.60 * b)
    (hF : Qp a b (dens φ) t * (1 - sl b (dens φ) t) < b / 1.78) :
    let F := Qp a b (dens φ) t * (1 - sl b (dens φ) t)
    let P := Pp a b (dens φ) t
    1 - sl a (dens φ) t < b ∧
      (max (1 - a) (si_cB b P * P) - (1 - a)) * ((1 - sl a (dens φ) t) - 1.78 * F) + (b - 1.78 * F) *
        (P * Mt (dens φ) b t * (1 + (1 - sl a (dens φ) t) / (1 - sl b (dens φ) t)) - max (1 - a) (si_cB b P * P)) ≤ 0 := by
  intro F P
  have H := adm hb hab hs p t
  have q0 : 0 < Qp a b (dens φ) t := H.Q0
  have w1 : sl b (dens φ) t < 1 := H.wu.trans_lt H.u1
  have u1 : sl a (dens φ) t < 1 := H.u1
  have u0 : 0 ≤ sl a (dens φ) t := H.w0.le.trans H.wu
  have P0 : 0 < Pp a b (dens φ) t := H.P0
  have F0 : 0 < F := mul_pos q0 (sub_pos.2 w1)
  have a85 : (0.85:ℝ) ≤ a := by linarith
  have a1 : a < 1 := by linarith
  have m0 : 0 < 1 - b := by linarith
  have Mb0 := (ps_Mj_pos hb hab hs p t (j := b) (by linarith) (by linarith)).le
  have y0 : 0 ≤ (1 - sl a (dens φ) t) / (1 - sl b (dens φ) t) / Qp a b (dens φ) t :=
    div_nonneg (div_nonneg (by linarith) (by linarith)) q0.le
  have v16 : ¬ P ≤ 0.16 := not_le.2 (by simp only [P]; linarith)
  have v24 : ¬ P ≤ 0.24 := not_le.2 (by simp only [P]; linarith)
  have v32 : ¬ P ≤ 0.32 := not_le.2 (by simp only [P]; linarith)
  have v40 : ¬ P ≤ 0.40 := not_le.2 (by simp only [P]; linarith)
  have v48 : ¬ P ≤ 0.48 := not_le.2 v0
  set f := 1.78 * (Qp a b (dens φ) t * (1 - sl b (dens φ) t)) / b with hf
  have f0 : 0 < f := div_pos (mul_pos (by norm_num) F0) hb
  have f1 : f < 1 := by
    rw [hf, div_lt_one hb]
    have := (lt_div_iff₀ (by norm_num : (0:ℝ) < 1.78)).1 hF
    linarith
  have eF : 1.78 * F = b * f := by rw [hf]; simp only [F]; field_simp
  -- the tangent at .10 and the peak
  set M0 := 0.724 - 1.60 * b with hM0
  have M00 : 0 ≤ M0 := P0.le.trans Pv
  have bM : (1 + 1.60 * b) * M0 ≤ 0.724 := by
    rw [hM0]; nlinarith only [hb, b13, sq_nonneg b]
  have M07 : M0 ≤ 0.724 := by rw [hM0]; linarith
  set Dn := 1 - (1 + 1.60 * b) * M0 with hDn
  have D0 : 0.276 ≤ Dn := by rw [hDn]; linarith
  have qD : Qp a b (dens φ) t * Dn ≤ b * (0.17 * M0) + b * f / 1.78 := by
    have tan := si_t10 hb a85 b13 P0.le q0 u0 u1.le H.wP
    have h1 := mul_le_mul_of_nonneg_left Pv (mul_nonneg q0.le (show 0 ≤ 1 + 1.60 * b by linarith))
    have h2 := mul_le_mul_of_nonneg_left Pv (show 0 ≤ 0.17 * b by linarith)
    have e : b * f / 1.78 = F := by rw [← eF]; ring
    rw [e, hDn]; simp only [F]
    linear_combination tan + h1 + h2
  have qb : Qp a b (dens φ) t ≤ b * (0.447 + 2.04 * f) := by
    refine le_of_mul_le_mul_right (qD.trans ?_) (by linarith : 0 < Dn)
    have h1 : 0.17 * M0 ≤ 0.447 * Dn := by linarith
    have h2 : f / 1.78 ≤ 2.04 * f * Dn := by
      have := mul_le_mul_of_nonneg_left (show 1 / 1.78 ≤ 2.04 * Dn by
        have : (1:ℝ) / 1.78 ≤ 0.562 := by norm_num
        linarith) f0.le
      linear_combination this
    have h3 := mul_le_mul_of_nonneg_left (add_le_add h1 h2) hb.le
    linear_combination h3
  have qs : Qp a b (dens φ) t ≤ 0.031 + 0.195 * f := by
    refine le_of_mul_le_mul_right (qD.trans ?_) (by linarith : 0 < Dn)
    have h1 : b * (0.17 * M0) ≤ 0.031 * Dn := by
      rw [hDn, hM0]; nlinarith only [hb, b13, mul_nonneg hb.le (show 0 ≤ 0.13 - b by linarith), sq_nonneg b]
    have h2 : b / 1.78 ≤ 0.195 * Dn := by
      have e : b / 1.78 ≤ b * 0.561798 := by
        rw [div_le_iff₀ (by norm_num)]; linarith
      refine e.trans ?_
      rw [hDn, hM0]; nlinarith only [hb, b13, mul_nonneg hb.le (show 0 ≤ 0.13 - b by linarith), sq_nonneg (b - 0.13)]
    have h3 := mul_le_mul_of_nonneg_left h2 f0.le
    linear_combination h1 + h3
  have qm : Qp a b (dens φ) t ≤ 0.226 := by linarith
  -- y
  have r0 : 0 ≤ (1 - a) / (1 - b) := div_nonneg (by linarith) m0.le
  have r1 : (1 - a) / (1 - b) ≤ 5 / 29 := by rw [div_le_iff₀ m0]; linarith
  have X : (0.881:ℝ) ≤ (0.48:ℝ) ^ ((5:ℝ) / 29) :=
    si_root (p := 5) (q := 29) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have lg : (0.733:ℝ) ≤ -log 0.48 := by
    have e : -log 0.48 = log 2 + log (25 / 24) := by
      rw [← log_inv, si_lg2 (x := (0.48:ℝ)⁻¹) (y := 25 / 24) 1 (by norm_num) (by norm_num)]; norm_num
    have e1 : (0.0408:ℝ) ≤ log (25 / 24) := si_llb (by norm_num) (by norm_num)
    have := log_two_gt_d9
    rw [e]; linarith
  have Y : 0.855 - 0.162 * f ≤ Pp a b (dens φ) t ^ ((1 - a) / (1 - b))
      - (1 - (1 - a) / (1 - b)) * Qp a b (dens φ) t := by
    have mono : (0.48:ℝ) ^ ((1 - a) / (1 - b)) ≤ Pp a b (dens φ) t ^ ((1 - a) / (1 - b)) :=
      rpow_le_rpow (by norm_num) v0.le r0
    have d := si_den2 (P := 0.48) (r := (1 - a) / (1 - b)) (r1 := 5 / 29) (q := Qp a b (dens φ) t) (by norm_num) r1
      (by
        have := mul_le_mul X lg (by norm_num) (rpow_nonneg (by norm_num) _)
        linarith)
    have e : (24:ℝ) / 29 * Qp a b (dens φ) t ≤ 24 / 29 * (0.031 + 0.195 * f) := by linarith
    norm_num only [show (1:ℝ) - 5 / 29 = 24 / 29 by norm_num] at d
    linarith
  have Y0 : 0 < 0.855 - 0.162 * f := by linarith
  have yb := si_y hb hab hs p t Y0 Y
  obtain ⟨gy, -⟩ := si_gJ (g := 1 - sl a (dens φ) t) (P := P) (Mb := Mt (dens φ) b t) q0 w1
  refine ⟨si_small (L := 1.78) (U := 0.855) (D := 0.162) hb (by norm_num) f0 f1 eF gy (by norm_num) (by norm_num) yb, ?_⟩
  -- the moment
  set A0 := 1.724 - 0.59 * b with hA0
  have A1 : 1 + Pp a b (dens φ) t * Mt (dens φ) b t ≤ A0 := by
    have h1 := mul_le_mul Pv (si_Mb4 hb hab hs p t) Mb0 M00
    have h2 := si_4 (b := b) (M := 0.724) (k := 1.60) (m := 0.59) hb.le (by norm_num) (by linarith)
      (by norm_num) (by norm_num)
    rw [← hM0, mul_comm] at h2
    rw [hA0]; linarith
  have A00 : 1.64 ≤ A0 := by rw [hA0]; linarith
  set X' := min (b * (A0 * 2.487 - 2 / 1.78)) (A0 * 0.226 - 2 * b / 1.78) with hX'
  have k1 : A0 * Qp a b (dens φ) t - 2 * (Qp a b (dens φ) t * (1 - sl b (dens φ) t)) ≤ X' := by
    have e : 2 * (Qp a b (dens φ) t * (1 - sl b (dens φ) t)) = 2 * b / 1.78 * f := by
      have h : Qp a b (dens φ) t * (1 - sl b (dens φ) t) = b * f / 1.78 := by
        change F = b * f / 1.78
        rw [← eF]; ring
      rw [h]; ring
    rw [e]
    refine le_min ?_ ?_
    · have h1 := mul_le_mul_of_nonneg_left qb (show 0 ≤ A0 by linarith)
      have h2 : 0 ≤ b * (A0 * 2.04 - 2 / 1.78) * (1 - f) := by
        have : (2:ℝ) / 1.78 ≤ 1.13 := by norm_num
        exact mul_nonneg (mul_nonneg hb.le (by linarith)) (by linarith)
      linear_combination h1 + h2
    · have h1 := mul_le_mul_of_nonneg_left qs (show 0 ≤ A0 by linarith)
      have h2 : 0 ≤ (A0 * 0.195 - 2 * b / 1.78) * (1 - f) := by
        have : 2 * b / 1.78 ≤ 0.147 := by rw [div_le_iff₀ (by norm_num)]; linarith
        exact mul_nonneg (by linarith) (by linarith)
      linear_combination h1 + h2
  have X0 : 0 ≤ X' := by
    have : (2:ℝ) / 1.78 ≤ 1.13 := by norm_num
    refine le_min (mul_nonneg hb.le (by linarith)) ?_
    have : 2 * b / 1.78 ≤ 0.147 := by rw [div_le_iff₀ (by norm_num)]; linarith
    linarith
  have hm : Mt (dens φ) 1 t ≤ 2.08 := by
    have h := si_M1s hb hab hs p t
    dsimp only at h
    have yY : (1 - sl a (dens φ) t) / (1 - sl b (dens φ) t) / Qp a b (dens φ) t ≤ 1 / 0.693 := by
      rw [le_div_iff₀ (by norm_num)]
      exact le_trans (mul_le_mul_of_nonneg_left (by linarith) y0) yb
    have k2 : (1 + Pp a b (dens φ) t * Mt (dens φ) b t) * Qp a b (dens φ) t
        - 2 * (Qp a b (dens φ) t * (1 - sl b (dens φ) t)) ≤ X' := by
      have := mul_le_mul_of_nonneg_right A1 q0.le
      linarith
    have h2 := (mul_le_mul_of_nonneg_left k2 y0).trans (mul_le_mul_of_nonneg_right yY X0)
    have h3 : A0 + 1 / 0.693 * X' ≤ 2.08 := by
      have e : 1 / 0.693 * X' = X' / 0.693 := by ring
      rw [e, ← le_sub_iff_add_le', div_le_iff₀ (by norm_num)]
      have e2 : (2:ℝ) / 1.78 = 100 / 89 := by norm_num
      have e3 : 2 * b / 1.78 = b * (100 / 89) := by ring
      rcases le_total b (0.226 / 2.487) with c | c
      · refine (min_le_left _ _).trans ?_
        rw [hA0, e2]
        have c' : b ≤ 0.090873 := c.trans (by norm_num)
        nlinarith only [hb, c', mul_nonneg hb.le (show 0 ≤ 0.090873 - b by linarith)]
      · refine (min_le_right _ _).trans ?_
        rw [hA0, e3]
        have c' : (0.090872:ℝ) ≤ b := le_trans (by norm_num) c
        linarith
    linarith
  have hMb := si_Mb_chord (B := 0.13) (ν := 0.78) hb hab hs p t b13 hm (by norm_num)
    (si_pow (p := 13) (q := 100) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num))
  have ec : si_cB b P = 1 + 1.45 * b := by
    simp only [si_cB, si_c, if_neg v16, if_neg v24, if_neg v32, if_neg v40, if_neg v48]
  rw [ec]
  refine si_qrow (B := 0.13) (N := 0.15) (l := 0.48) (j := 0.447) (s := 2.04) (U := 0.855) (D := 0.162) (ν := 0.78)
    (lam := 1.45) (z := 6.73) (f := f) hb b13 q0 w1 rfl f0 f1 eF (by norm_num) y0 yb qb
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) Mb0 hMb (by norm_num) v0.le (by norm_num)
    (by linarith) n1 (by norm_num) (by norm_num) (by norm_num) ?_
  refine si_quadE (by norm_num) (by norm_num) f0.le f1.le ?_
  first
    | (refine Or.inl ?_; norm_num; done)
    | (refine Or.inr ?_; norm_num; done)
    | (refine Or.inr ?_; norm_num)

/-- **the comparison of band two** -/
theorem si_compB {a b : ℝ} {φ : ℝ → ℝ} (hb : 0 < b) (hab : b < a) (hs : a + b < 1) (p : Pr a b φ)
    (n0 : 0.125 ≤ 1 - a) (n1 : 1 - a ≤ 0.15) (bn : b < 1 - a) (b13 : b ≤ 0.13)
    (top : ∀ t, Pp a b (dens φ) t ≤ si_MB a b) {t1 : ℝ} (hP : Pp a b (dens φ) t1 = 0.72 * (1 - a))
    (hF : Qp a b (dens φ) t1 * (1 - sl b (dens φ) t1) < b / 1.78) :
    - b * log (Qp a b (dens φ) t1 * (1 - sl b (dens φ) t1)) + 1.78 * (Qp a b (dens φ) t1 * (1 - sl b (dens φ) t1))
      ≤ si_S (1 - a) (0.72 * (1 - a)) (si_cB b) (si_MB a b) + b * (1 + log (1.78 / b)) := by
  have M0M : 0.503 ≤ si_MB a b := by unfold si_MB; linarith
  have M1 : si_MB a b ≤ 0.724 - 1.60 * b := by unfold si_MB; linarith
  have p00 : 0 < 0.72 * (1 - a) := by linarith
  have c12 := si_cB12 hb b13
  have mc : Measurable (si_cB b) := si_c_meas _ _ _ _ _ _ _ _ _ _ _
  have per : ∀ t, 0.72 * (1 - a) ≤ Pp a b (dens φ) t → Qp a b (dens φ) t * (1 - sl b (dens φ) t) < b / 1.78 →
      let F := Qp a b (dens φ) t * (1 - sl b (dens φ) t)
      let P := Pp a b (dens φ) t
      let S := si_S (1 - a) (0.72 * (1 - a)) (si_cB b)
      1 - sl a (dens φ) t < b ∧ (S (si_MB a b) + b * (1 + log (1.78 / b)) < S P - b * log F + 1.78 * F →
        (max (1 - a) (si_cB b P * P) - (1 - a)) * ((1 - sl a (dens φ) t) - 1.78 * F) + (b - 1.78 * F) *
          (P * Mt (dens φ) b t * (1 + (1 - sl a (dens φ) t) / (1 - sl b (dens φ) t)) - max (1 - a) (si_cB b P * P))
            ≤ 0) := by
    intro t h0 h1 F P S
    rcases le_or_gt (Pp a b (dens φ) t) 0.24 with c1 | c1
    · exact si_B12 hb hab hs p n0 n1 bn b13 t h0 c1 h1 M0M
    rcases le_or_gt (Pp a b (dens φ) t) 0.40 with c2 | c2
    · exact si_B34 hb hab hs p n0 n1 bn b13 t h0 c1 c2 h1 M0M
    rcases le_or_gt (Pp a b (dens φ) t) 0.48 with c3 | c3
    · have h := si_B5 hb hab hs p n0 n1 bn b13 t c2 c3 h1
      exact ⟨h.1, fun _ => h.2⟩
    · have h := si_B6 hb hab hs p n0 n1 bn b13 t c3 ((top t).trans M1) h1
      exact ⟨h.1, fun _ => h.2⟩
  have dS := si_dS (n := 1 - a) (p0 := 0.72 * (1 - a)) (M := si_MB a b) (v1 := 0.16) (v2 := 0.24) (v3 := 0.32)
    (v4 := 0.40) (v5 := 0.48) p00 c12 (by linarith) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h := ps_transfer hb hab hs p (S := si_S (1 - a) (0.72 * (1 - a)) (si_cB b))
    (Z := fun x => max (1 - a) (si_cB b x * x)) (p0 := 0.72 * (1 - a)) (M := si_MB a b) (L := 1.78) (t1 := t1)
    p00 (by norm_num) (si_S_cont mc (fun z => (si_c_ge c12).2) p00 (by linarith)) dS (fun x _ => le_max_left _ _) top hP
    (fun t h0 h1 => (per t h0 h1).1) (fun t => by
      intro w g P F J h0 h1 h2
      exact (per t h0 h1).2 h2) hF
  have z : si_S (1 - a) (0.72 * (1 - a)) (si_cB b) (0.72 * (1 - a)) = 0 := intervalIntegral.integral_same
  rw [z] at h
  linarith

end
end Smol1
