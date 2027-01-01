import Pos.S15Ii
/-! S15 profile estimates, part j: the last interval of band one (ASCENT-LOWER-FALL §1) and the comparison
from `P = .72 n` to the contact. -/
open MeasureTheory Set Filter Topology Real Bio.smoluchowski_self_similar_uniqueness
namespace Smol1
noncomputable section

set_option maxHeartbeats 400000 in
lemma si_A6 {a b : ℝ} {φ : ℝ → ℝ} (hb : 0 < b) (hab : b < a) (hs : a + b < 1) (p : Pr a b φ)
    (n0 : 0.10 ≤ 1 - a) (n1 : 1 - a ≤ 0.125) (bn : b < 1 - a) (t : ℝ)
    (v0 : 0.46 < Pp a b (dens φ) t) (Pv : Pp a b (dens φ) t ≤ 0.70625 - 1.73 * b)
    (hF : Qp a b (dens φ) t * (1 - sl b (dens φ) t) < b / 1.66) :
    let F := Qp a b (dens φ) t * (1 - sl b (dens φ) t)
    let P := Pp a b (dens φ) t
    1 - sl a (dens φ) t < b ∧
      (max (1 - a) (si_cA b P * P) - (1 - a)) * ((1 - sl a (dens φ) t) - 1.66 * F) + (b - 1.66 * F) *
        (P * Mt (dens φ) b t * (1 + (1 - sl a (dens φ) t) / (1 - sl b (dens φ) t)) - max (1 - a) (si_cA b P * P)) ≤ 0 := by
  intro F P
  have H := adm hb hab hs p t
  have q0 : 0 < Qp a b (dens φ) t := H.Q0
  have w1 : sl b (dens φ) t < 1 := H.wu.trans_lt H.u1
  have u1 : sl a (dens φ) t < 1 := H.u1
  have u0 : 0 ≤ sl a (dens φ) t := H.w0.le.trans H.wu
  have P0 : 0 < Pp a b (dens φ) t := H.P0
  have F0 : 0 < F := mul_pos q0 (sub_pos.2 w1)
  have b125 : b ≤ 0.125 := by linarith
  have a875 : (0.875:ℝ) ≤ a := by linarith
  have a1 : a < 1 := by linarith
  have m0 : 0 < 1 - b := by linarith
  have Mb0 := (ps_Mj_pos hb hab hs p t (j := b) (by linarith) (by linarith)).le
  have y0 : 0 ≤ (1 - sl a (dens φ) t) / (1 - sl b (dens φ) t) / Qp a b (dens φ) t :=
    div_nonneg (div_nonneg (by linarith) (by linarith)) q0.le
  have v15 : ¬ P ≤ 0.15 := not_le.2 (by simp only [P]; linarith)
  have v22 : ¬ P ≤ 0.22 := not_le.2 (by simp only [P]; linarith)
  have v30 : ¬ P ≤ 0.30 := not_le.2 (by simp only [P]; linarith)
  have v40 : ¬ P ≤ 0.40 := not_le.2 (by simp only [P]; linarith)
  have v46 : ¬ P ≤ 0.46 := not_le.2 v0
  set f := 1.66 * (Qp a b (dens φ) t * (1 - sl b (dens φ) t)) / b with hf
  have f0 : 0 < f := div_pos (mul_pos (by norm_num) F0) hb
  have f1 : f < 1 := by
    rw [hf, div_lt_one hb]
    have := (lt_div_iff₀ (by norm_num : (0:ℝ) < 1.66)).1 hF
    linarith
  have eF : 1.66 * F = b * f := by rw [hf]; simp only [F]; field_simp
  -- the tangent at .06 and the peak
  set M0 := 0.70625 - 1.73 * b with hM0
  have M00 : 0 ≤ M0 := P0.le.trans Pv
  have bM : (1 + 2.27 * b) * M0 ≤ 0.70625 := by
    rw [hM0]; nlinarith only [hb, b125, sq_nonneg b]
  have M07 : M0 ≤ 0.70625 := by rw [hM0]; linarith
  set Dn := 1 - (1 + 2.27 * b) * M0 with hDn
  have D0 : 0.29375 ≤ Dn := by rw [hDn]; linarith
  have qD : Qp a b (dens φ) t * Dn ≤ b * (0.103 * M0) + b * f / 1.66 := by
    have tan := si_t60 hb a875 b125 P0.le q0 u0 u1.le H.wP
    have h1 := mul_le_mul_of_nonneg_left Pv (mul_nonneg q0.le (show 0 ≤ 1 + 2.27 * b by linarith))
    have h2 := mul_le_mul_of_nonneg_left Pv (show 0 ≤ 0.103 * b by linarith)
    have e : b * f / 1.66 = F := by rw [← eF]; ring
    rw [e, hDn]; simp only [F]
    linear_combination tan + h1 + h2
  have qb : Qp a b (dens φ) t ≤ b * (0.250 + 2.06 * f) := by
    refine le_of_mul_le_mul_right (qD.trans ?_) (by linarith : 0 < Dn)
    have h1 : 0.103 * M0 ≤ 0.250 * Dn := by linarith
    have h2 : f / 1.66 ≤ 2.06 * f * Dn := by
      have := mul_le_mul_of_nonneg_left (show 1 / 1.66 ≤ 2.06 * Dn by
        have : (1:ℝ) / 1.66 ≤ 0.605 := by norm_num
        linarith) f0.le
      linear_combination this
    have h3 := mul_le_mul_of_nonneg_left (add_le_add h1 h2) hb.le
    linear_combination h3
  have qs : Qp a b (dens φ) t ≤ 0.018 + 0.205 * f := by
    refine le_of_mul_le_mul_right (qD.trans ?_) (by linarith : 0 < Dn)
    have h1 : b * (0.103 * M0) ≤ 0.018 * Dn := by
      rw [hDn, hM0]; nlinarith only [hb, b125, mul_nonneg hb.le (show 0 ≤ 0.125 - b by linarith), sq_nonneg b]
    have h2 : b / 1.66 ≤ 0.205 * Dn := by
      have e : b / 1.66 ≤ b * 0.60241 := by
        rw [div_le_iff₀ (by norm_num)]; linarith
      refine e.trans ?_
      rw [hDn, hM0]; nlinarith only [hb, b125, sq_nonneg (b - 0.1)]
    have h3 := mul_le_mul_of_nonneg_left h2 f0.le
    linear_combination h1 + h3
  have qm : Qp a b (dens φ) t ≤ 0.223 := by linarith
  -- y
  have r0 : 0 ≤ (1 - a) / (1 - b) := div_nonneg (by linarith) m0.le
  have r1 : (1 - a) / (1 - b) ≤ 1 / 7 := by rw [div_le_iff₀ m0]; linarith
  have hr1 : (1:ℝ) - (1 - a) / (1 - b) ≤ 1 := by linarith
  have X : (0.8949:ℝ) ≤ (0.46:ℝ) ^ ((1:ℝ) / 7) :=
    si_root (p := 1) (q := 7) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have lg : (0.776:ℝ) ≤ -log 0.46 := by
    have e : -log 0.46 = log 2 + log (50 / 46) := by
      rw [← log_inv, si_lg2 (x := (0.46:ℝ)⁻¹) (y := 50 / 46) 1 (by norm_num) (by norm_num)]; norm_num
    have e1 : (0.083:ℝ) ≤ log (50 / 46) := si_llb (by norm_num) (by norm_num)
    have := log_two_gt_d9
    rw [e]; linarith
  have Y : 0.878 - 0.176 * f ≤ Pp a b (dens φ) t ^ ((1 - a) / (1 - b))
      - (1 - (1 - a) / (1 - b)) * Qp a b (dens φ) t := by
    have mono : (0.46:ℝ) ^ ((1 - a) / (1 - b)) ≤ Pp a b (dens φ) t ^ ((1 - a) / (1 - b)) :=
      rpow_le_rpow (by norm_num) v0.le r0
    have d := si_den2 (P := 0.46) (r := (1 - a) / (1 - b)) (r1 := 1 / 7) (q := Qp a b (dens φ) t) (by norm_num) r1
      (by
        have := mul_le_mul X lg (by norm_num) (rpow_nonneg (by norm_num) _)
        linarith)
    have e : (6:ℝ) / 7 * Qp a b (dens φ) t ≤ 6 / 7 * (0.018 + 0.205 * f) := by linarith
    norm_num only [show (1:ℝ) - 1 / 7 = 6 / 7 by norm_num] at d
    linarith
  have Y0 : 0 < 0.878 - 0.176 * f := by linarith
  have yb := si_y hb hab hs p t Y0 Y
  obtain ⟨gy, -⟩ := si_gJ (g := 1 - sl a (dens φ) t) (P := P) (Mb := Mt (dens φ) b t) q0 w1
  refine ⟨si_small (L := 1.66) (U := 0.878) (D := 0.176) hb (by norm_num) f0 f1 eF gy (by norm_num) (by norm_num) yb, ?_⟩
  -- the moment
  set A0 := 1.707 - 0.75 * b with hA0
  have A1 : 1 + Pp a b (dens φ) t * Mt (dens φ) b t ≤ A0 := by
    have h1 := mul_le_mul Pv (si_Mb4 hb hab hs p t) Mb0 M00
    have h2 := si_4 (b := b) (M := 0.70625) (k := 1.73) (m := 0.75) hb.le (by norm_num) (by linarith)
      (by norm_num) (by norm_num)
    rw [← hM0, mul_comm] at h2
    rw [hA0]; linarith
  have A00 : 1.6 ≤ A0 := by rw [hA0]; linarith
  set X' := min (b * (A0 * 2.31 - 2 / 1.66)) (A0 * 0.223 - 2 * b / 1.66) with hX'
  have k1 : A0 * Qp a b (dens φ) t - 2 * (Qp a b (dens φ) t * (1 - sl b (dens φ) t)) ≤ X' := by
    have e : 2 * (Qp a b (dens φ) t * (1 - sl b (dens φ) t)) = 2 * b / 1.66 * f := by
      have h : Qp a b (dens φ) t * (1 - sl b (dens φ) t) = b * f / 1.66 := by
        change F = b * f / 1.66
        rw [← eF]; ring
      rw [h]; ring
    rw [e]
    refine le_min ?_ ?_
    · have h1 := mul_le_mul_of_nonneg_left qb (show 0 ≤ A0 by linarith)
      have h2 : 0 ≤ b * (A0 * 2.06 - 2 / 1.66) * (1 - f) := by
        have : (2:ℝ) / 1.66 ≤ 1.21 := by norm_num
        exact mul_nonneg (mul_nonneg hb.le (by linarith)) (by linarith)
      linear_combination h1 + h2
    · have h1 := mul_le_mul_of_nonneg_left qs (show 0 ≤ A0 by linarith)
      have h2 : 0 ≤ (A0 * 0.205 - 2 * b / 1.66) * (1 - f) := by
        have : 2 * b / 1.66 ≤ 0.151 := by rw [div_le_iff₀ (by norm_num)]; linarith
        exact mul_nonneg (by linarith) (by linarith)
      linear_combination h1 + h2
  have X0 : 0 ≤ X' := by
    have : (2:ℝ) / 1.66 ≤ 1.21 := by norm_num
    refine le_min (mul_nonneg hb.le (by linarith)) ?_
    have : 2 * b / 1.66 ≤ 0.151 := by rw [div_le_iff₀ (by norm_num)]; linarith
    linarith
  have hm : Mt (dens φ) 1 t ≤ 2 := by
    have h := si_M1s hb hab hs p t
    dsimp only at h
    have yY : (1 - sl a (dens φ) t) / (1 - sl b (dens φ) t) / Qp a b (dens φ) t ≤ 1 / 0.702 := by
      rw [le_div_iff₀ (by norm_num)]
      exact le_trans (mul_le_mul_of_nonneg_left (by linarith) y0) yb
    have k2 : (1 + Pp a b (dens φ) t * Mt (dens φ) b t) * Qp a b (dens φ) t
        - 2 * (Qp a b (dens φ) t * (1 - sl b (dens φ) t)) ≤ X' := by
      have := mul_le_mul_of_nonneg_right A1 q0.le
      linarith
    have h2 := (mul_le_mul_of_nonneg_left k2 y0).trans (mul_le_mul_of_nonneg_right yY X0)
    have h3 : A0 + 1 / 0.702 * X' ≤ 2 := by
      have e : 1 / 0.702 * X' = X' / 0.702 := by ring
      rw [e, ← le_sub_iff_add_le', div_le_iff₀ (by norm_num)]
      rcases le_total b (0.223 / 2.31) with c | c
      · refine (min_le_left _ _).trans ?_
        rw [hA0]
        have : (2:ℝ) / 1.66 = 100 / 83 := by norm_num
        rw [this]
        have c' : b ≤ 0.09654 := c.trans (by norm_num)
        nlinarith only [hb, c', mul_nonneg hb.le (show 0 ≤ 0.09654 - b by linarith)]
      · refine (min_le_right _ _).trans ?_
        rw [hA0]
        have c' : (0.09653:ℝ) ≤ b := le_trans (by norm_num) c
        have e2 : 2 * b / 1.66 = b * (100 / 83) := by ring
        rw [e2]; linarith
    linarith
  have hMb := si_Mb_chord (B := 0.125) (ν := 0.74) hb hab hs p t b125 hm (by norm_num)
    (si_pow (p := 1) (q := 8) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num))
  have ec : si_cA b P = 1 + 1.17 * b := by
    simp only [si_cA, si_c, if_neg v15, if_neg v22, if_neg v30, if_neg v40, if_neg v46]
  rw [ec]
  refine si_qrow (B := 0.125) (N := 0.125) (l := 0.46) (j := 0.250) (s := 2.06) (U := 0.878) (D := 0.176) (ν := 0.74)
    (lam := 1.17) (z := 6.99) (f := f) hb b125 q0 w1 rfl f0 f1 eF (by norm_num) y0 yb qb
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) Mb0 hMb (by norm_num) v0.le (by norm_num)
    (by linarith) n1 (by norm_num) (by norm_num) (by norm_num) ?_
  refine si_quadE (by norm_num) (by norm_num) f0.le f1.le ?_
  first
    | (refine Or.inl ?_; norm_num; done)
    | (refine Or.inr ?_; norm_num; done)
    | (refine Or.inr ?_; norm_num)

/-- **the comparison of band one**: `S(p) - b log F + L F ≤ S(M) + b(1 + log(L/b))` at a contact with `p = .72 n` -/
theorem si_compA {a b : ℝ} {φ : ℝ → ℝ} (hb : 0 < b) (hab : b < a) (hs : a + b < 1) (p : Pr a b φ)
    (n0 : 0.10 ≤ 1 - a) (n1 : 1 - a ≤ 0.125) (bn : b < 1 - a) (top : ∀ t, Pp a b (dens φ) t ≤ si_MA a b) {t1 : ℝ}
    (hP : Pp a b (dens φ) t1 = 0.72 * (1 - a))
    (hF : Qp a b (dens φ) t1 * (1 - sl b (dens φ) t1) < b / 1.66) :
    - b * log (Qp a b (dens φ) t1 * (1 - sl b (dens φ) t1)) + 1.66 * (Qp a b (dens φ) t1 * (1 - sl b (dens φ) t1))
      ≤ si_S (1 - a) (0.72 * (1 - a)) (si_cA b) (si_MA a b) + b * (1 + log (1.66 / b)) := by
  have M0M : 0.490 ≤ si_MA a b := by unfold si_MA; linarith
  have M1 : si_MA a b ≤ 0.70625 - 1.73 * b := by unfold si_MA; linarith
  have p00 : 0 < 0.72 * (1 - a) := by linarith
  have c12 : ∀ c ∈ [1 + 0.50 * b, 1 + 0.50 * b, 1 + 0.56 * b, 1 + 0.71 * b, 1 + 0.85 * b, 1 + 1.17 * b],
      1 ≤ c ∧ c ≤ 2 := by
    intro c hc; simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with h | h | h | h | h | h <;> subst h <;> constructor <;> linarith
  have mc : Measurable (si_cA b) := si_c_meas _ _ _ _ _ _ _ _ _ _ _
  have per : ∀ t, 0.72 * (1 - a) ≤ Pp a b (dens φ) t → Qp a b (dens φ) t * (1 - sl b (dens φ) t) < b / 1.66 →
      let F := Qp a b (dens φ) t * (1 - sl b (dens φ) t)
      let P := Pp a b (dens φ) t
      let S := si_S (1 - a) (0.72 * (1 - a)) (si_cA b)
      1 - sl a (dens φ) t < b ∧ (S (si_MA a b) + b * (1 + log (1.66 / b)) < S P - b * log F + 1.66 * F →
        (max (1 - a) (si_cA b P * P) - (1 - a)) * ((1 - sl a (dens φ) t) - 1.66 * F) + (b - 1.66 * F) *
          (P * Mt (dens φ) b t * (1 + (1 - sl a (dens φ) t) / (1 - sl b (dens φ) t)) - max (1 - a) (si_cA b P * P))
            ≤ 0) := by
    intro t h0 h1 F P S
    rcases le_or_gt (Pp a b (dens φ) t) 0.22 with c1 | c1
    · exact si_A12 hb hab hs p n0 n1 bn t h0 c1 h1 M0M
    rcases le_or_gt (Pp a b (dens φ) t) 0.40 with c2 | c2
    · exact si_A34 hb hab hs p n0 n1 bn t h0 c1 c2 h1 M0M
    rcases le_or_gt (Pp a b (dens φ) t) 0.46 with c3 | c3
    · have h := si_A5 hb hab hs p n0 n1 bn t c2 c3 h1
      exact ⟨h.1, fun _ => h.2⟩
    · have h := si_A6 hb hab hs p n0 n1 bn t c3 ((top t).trans M1) h1
      exact ⟨h.1, fun _ => h.2⟩
  have dS := si_dS (n := 1 - a) (p0 := 0.72 * (1 - a)) (M := si_MA a b) (v1 := 0.15) (v2 := 0.22) (v3 := 0.30)
    (v4 := 0.40) (v5 := 0.46) p00 c12 (by linarith) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h := ps_transfer hb hab hs p (S := si_S (1 - a) (0.72 * (1 - a)) (si_cA b))
    (Z := fun x => max (1 - a) (si_cA b x * x)) (p0 := 0.72 * (1 - a)) (M := si_MA a b) (L := 1.66) (t1 := t1)
    p00 (by norm_num) (si_S_cont mc (fun z => (si_c_ge c12).2) p00 (by linarith)) dS (fun x _ => le_max_left _ _) top hP
    (fun t h0 h1 => (per t h0 h1).1) (fun t => by
      intro w g P F J h0 h1 h2
      exact (per t h0 h1).2 h2) hF
  have z : si_S (1 - a) (0.72 * (1 - a)) (si_cA b) (0.72 * (1 - a)) = 0 := intervalIntegral.integral_same
  rw [z] at h
  linarith

end
end Smol1
