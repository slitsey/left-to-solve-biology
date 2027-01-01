import Pos.S15Ik
/-! S15 profile estimates, part l: rows 3 and 4 of band two. -/
open MeasureTheory Set Filter Topology Real Bio.smoluchowski_self_similar_uniqueness
namespace Smol1
noncomputable section

set_option maxHeartbeats 400000 in
lemma si_B34 {a b : ℝ} {φ : ℝ → ℝ} (hb : 0 < b) (hab : b < a) (hs : a + b < 1) (p : Pr a b φ)
    (n0 : 0.125 ≤ 1 - a) (n1 : 1 - a ≤ 0.15) (bn : b < 1 - a) (b13 : b ≤ 0.13) (t : ℝ)
    (hp0 : 0.72 * (1 - a) ≤ Pp a b (dens φ) t) (v0 : 0.24 < Pp a b (dens φ) t) (Pv : Pp a b (dens φ) t ≤ 0.40)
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
  have r1 : (1 - a) / (1 - b) ≤ 5 / 29 := by rw [div_le_iff₀ m0]; linarith
  have tan45 := si_t45B hb a85 b13 P0.le q0 u0 u1.le H.wP
  have Mb12 : Mt (dens φ) b t ≤ 1.2 := (si_Mb4 hb hab hs p t).trans (si_4b hb.le b13)
  have Mb0 := (ps_Mj_pos hb hab hs p t (j := b) (by linarith) (by linarith)).le
  have y0 : 0 ≤ (1 - sl a (dens φ) t) / (1 - sl b (dens φ) t) / Qp a b (dens φ) t :=
    div_nonneg (div_nonneg (by linarith) (by linarith)) q0.le
  have c1 : ∀ z, 1 ≤ si_cB b z ∧ |si_cB b z| ≤ 2 := fun z => si_c_ge (si_cB12 hb b13)
  have mc : Measurable (si_cB b) := si_c_meas _ _ _ _ _ _ _ _ _ _ _
  have p00 : 0 < 0.72 * (1 - a) := by linarith
  have l2 := log_two_gt_d9
  have l2' := log_two_lt_d9
  have v16 : ¬ P ≤ 0.16 := not_le.2 (by simp only [P]; linarith)
  have v24 : ¬ P ≤ 0.24 := not_le.2 v0
  rcases le_or_gt P 0.32 with v1 | v1
  · have hX : (0.7818:ℝ) ≤ P ^ ((1 - a) / (1 - b)) :=
      si_Xr (l := 0.24) (by norm_num) (by norm_num) v0.le r0 r1
        (si_root (p := 5) (q := 29) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num))
    obtain ⟨f0, f1, eF, qb, yb⟩ := si_row (U := 0.776) (D := 0.115) (L := 1.78) (j := 0.050) (s := 1.003) (v := 0.32)
      (lr := 0.7818) (B := 0.13) (n0 := 0.125) (α := 0.086) (β := 1.37) hb hab hs p t b13 n0 (by norm_num) tan45 v1 hX hF
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    set f := 1.78 * (Qp a b (dens φ) t * (1 - sl b (dens φ) t)) / b with hf
    obtain ⟨gy, -⟩ := si_gJ (g := 1 - sl a (dens φ) t) (P := P) (Mb := Mt (dens φ) b t) q0 w1
    refine ⟨si_small (L := 1.78) (U := 0.776) (D := 0.115) hb (by norm_num) f0 f1 eF gy (by norm_num) (by norm_num) yb,
      fun h => ?_⟩
    have th := si_th hb (by norm_num) F0 f0 eF h
    have lg : log (0.503 / 0.32) = log (503 / 320) := by norm_num
    have lf : log (0.20:ℝ) = -(2 * log 2 + log 1.25) := by
      rw [show (0.20:ℝ) = (5:ℝ)⁻¹ by norm_num, log_inv, si_lg2 (x := 5) (y := 1.25) 2 (by norm_num) (by norm_num)]
      norm_num
    have e1 : log (503 / 320 : ℝ) ≤ 0.45230 := si_lub (by norm_num) (by norm_num)
    have e2 : log (1.25 : ℝ) ≤ 0.22315 := si_lub (by norm_num) (by norm_num)
    have gap := si_S_gap (n := 1 - a) (P := P) (v := 0.32) (M := si_MB a b) mc (fun z => (c1 z).2) p00
      (fun z => (c1 z).1) hp0 v1 (by linarith)
    have fb : f < 0.20 := by
      refine si_thr (B := 0.13) (g := 0.20) (G := 0.503 - 0.32 - 0.15 * log (0.503 / 0.32)) hb b13 f1.le
        (by norm_num) (by norm_num) th f0
        ((si_gapM (n := 1 - a) (by linarith) n1 (by norm_num) (by norm_num) (by norm_num) M0M).trans gap) ?_
      rw [lg, lf]; linarith
    have hm := si_M1a (μ := 1.2) (Q := 0.0326) (v := 0.32) hb hab hs p t v1 Mb12
      (qb.trans ((mul_le_mul b13 (show 0.050 + 1.003 * f ≤ 0.2506 by linarith) (by linarith) (by norm_num)).trans (by norm_num)))
      (by norm_num) (by norm_num)
    have hMb := si_Mb_chord (B := 0.13) (ν := 0.38) hb hab hs p t b13 hm (by norm_num)
      (si_pow (p := 13) (q := 100) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num))
    have ec : si_cB b P = 1 + 0.56 * b := by simp only [si_cB, si_c, if_neg v16, if_neg v24, if_pos v1]
    rw [ec]
    refine si_qrow (B := 0.13) (N := 0.15) (l := 0.24) (j := 0.050) (s := 1.003) (U := 0.776) (D := 0.115) (ν := 0.38)
      (lam := 0.56) (z := 0.56 + (1 - 0.15 / 0.24) / 0.13) (f := f) hb b13 q0 w1 rfl f0 f1 eF (by norm_num) y0 yb qb
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) Mb0 hMb (by norm_num) v0.le (by norm_num)
      (by linarith) n1 (by norm_num) (by norm_num) le_rfl ?_
    have e4 : (3.44:ℝ) ≤ 0.56 + (1 - 0.15 / 0.24) / 0.13 := by norm_num
    have e8 : (1:ℝ) / 1.78 ≤ 0.562 := by norm_num
    have e5 : (0:ℝ) ≤ f * (0.776 - 0.115 * f - 1 / 1.78) := mul_nonneg f0.le (by linarith)
    have e6 := mul_le_mul_of_nonneg_right e4 e5
    have e7 : (1 - f) * ((((0.56 - 0.38) * 0.115 + (1 + 0.38 * 0.13) * 1.003)) * f
        - ((0.56 - 0.38) * 0.776 - (1 + 0.38 * 0.13) * 0.050)) ≤ 3.44 * (f * (0.776 - 0.115 * f - 1 / 1.78)) := by
      have h1 := mul_le_mul_of_nonneg_left e8 f0.le
      nlinarith only [f0, fb, h1, mul_nonneg f0.le (show 0 ≤ 0.20 - f by linarith)]
    exact (e7.trans e6).trans_eq (by ring)
  · have hX : (0.8215:ℝ) ≤ P ^ ((1 - a) / (1 - b)) :=
      si_Xr (l := 0.32) (by norm_num) (by norm_num) v1.le r0 r1
        (si_root (p := 5) (q := 29) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num))
    obtain ⟨f0, f1, eF, qb, yb⟩ := si_row (U := 0.812) (D := 0.142) (L := 1.78) (j := 0.077) (s := 1.244) (v := 0.40)
      (lr := 0.8215) (B := 0.13) (n0 := 0.125) (α := 0.086) (β := 1.37) hb hab hs p t b13 n0 (by norm_num) tan45 Pv hX hF
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    set f := 1.78 * (Qp a b (dens φ) t * (1 - sl b (dens φ) t)) / b with hf
    obtain ⟨gy, -⟩ := si_gJ (g := 1 - sl a (dens φ) t) (P := P) (Mb := Mt (dens φ) b t) q0 w1
    refine ⟨si_small (L := 1.78) (U := 0.812) (D := 0.142) hb (by norm_num) f0 f1 eF gy (by norm_num) (by norm_num) yb,
      fun _ => ?_⟩
    have hQ : Qp a b (dens φ) t ≤ 0.1718 :=
      qb.trans ((mul_le_mul b13 (show 0.077 + 1.244 * f ≤ 1.321 by linarith) (by linarith) (by norm_num)).trans (by norm_num))
    have hm1 := si_M1a (μ := 1.2) (Q := 0.1718) (v := 0.40) hb hab hs p t Pv Mb12 hQ (by norm_num) (by norm_num)
    have hMb1 := si_Mbm (B := 0.13) (μ := 1.079) hb hab hs p t b13 hm1 (by norm_num)
      (si_pow (p := 13) (q := 100) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num))
    have hm := si_M1a (μ := 1.079) (Q := 0.1718) (v := 0.40) hb hab hs p t Pv hMb1 hQ (by norm_num) (by norm_num)
    have hMb := si_Mb_chord (B := 0.13) (ν := 0.58) hb hab hs p t b13 hm (by norm_num)
      (si_pow (p := 13) (q := 100) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num))
    have v32 : ¬ P ≤ 0.32 := not_le.2 v1
    have ec : si_cB b P = 1 + 0.74 * b := by simp only [si_cB, si_c, if_neg v16, if_neg v24, if_neg v32, if_pos (show P ≤ _ from Pv)]
    rw [ec]
    refine si_qrow (B := 0.13) (N := 0.15) (l := 0.32) (j := 0.077) (s := 1.244) (U := 0.812) (D := 0.142) (ν := 0.58)
      (lam := 0.74) (z := 0.74 + (1 - 0.15 / 0.32) / 0.13) (f := f) hb b13 q0 w1 rfl f0 f1 eF (by norm_num) y0 yb qb
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) Mb0 hMb (by norm_num) v1.le (by norm_num)
      (by linarith) n1 (by norm_num) (by norm_num) le_rfl ?_
    refine si_quadE (by norm_num) (by norm_num) f0.le f1.le ?_
    first
      | (refine Or.inl ?_; norm_num; done)
      | (refine Or.inr ?_; norm_num; done)
      | (refine Or.inr ?_; norm_num)

end
end Smol1
