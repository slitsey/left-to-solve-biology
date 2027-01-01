import Pos.S15Ig
/-! S15 profile estimates, part h: the comparison from `P = .72 n` on band one
(NEXT-ENTRY, NEXT-FALL, ASCENT-LOWER-FALL §1). -/
open MeasureTheory Set Filter Topology Real Bio.smoluchowski_self_similar_uniqueness
namespace Smol1
noncomputable section

/-- the coefficient `1 + λ b` on band one -/
def si_cA (b : ℝ) : ℝ → ℝ :=
  si_c 0.15 0.22 0.30 0.40 0.46 (1 + 0.50 * b) (1 + 0.50 * b) (1 + 0.56 * b) (1 + 0.71 * b) (1 + 0.85 * b) (1 + 1.17 * b)
/-- the peak of band one -/
def si_MA (a b : ℝ) : ℝ := 0.490 + 1.73 * (0.125 - b) - 1.27 * (0.125 - (1 - a))

/-- the threshold inequality in terms of `f = L F / b` -/
lemma si_th {b L F f SM SP : ℝ} (b0 : 0 < b) (L0 : 0 < L) (F0 : 0 < F) (f0 : 0 < f) (eF : L * F = b * f)
    (h : SM + b * (1 + log (L / b)) < SP - b * log F + L * F) : SM - SP < b * (f - 1 - log f) := by
  have e : F = b * f / L := by rw [eq_div_iff L0.ne']; linarith
  have e1 : log F = log f - log (L / b) := by
    rw [e, log_div (mul_pos b0 f0).ne' L0.ne', log_mul b0.ne' f0.ne', log_div L0.ne' b0.ne']; ring
  rw [e1, eF] at h
  nlinarith only [h]

lemma si_4b {b : ℝ} (b0 : 0 ≤ b) (b1 : b ≤ 0.13) : (4:ℝ) ^ b ≤ 1.2 :=
  (rpow_le_rpow_of_exponent_le (by norm_num) b1).trans
    (si_pow (p := 13) (q := 100) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num))

/-- `M_b ≤ μ` from `M_1 ≤ m` -/
lemma si_Mbm {a b B m μ : ℝ} {φ : ℝ → ℝ} (hb : 0 < b) (hab : b < a) (hs : a + b < 1) (p : Pr a b φ) (t : ℝ)
    (bB : b ≤ B) (hm : Mt (dens φ) 1 t ≤ m) (m1 : 1 ≤ m) (h : m ^ B ≤ μ) : Mt (dens φ) b t ≤ μ := by
  have M0 := (adm hb hab hs p t).M0
  exact (si_Mbpow hb hab hs p t).trans <| (rpow_le_rpow M0.le hm hb.le).trans <|
    (rpow_le_rpow_of_exponent_le m1 bB).trans h

/-- the tilted inequality with `A ≤ A0` and `A q - 2 F ≤ X` -/
lemma si_M1t {a b A0 X Y v : ℝ} {φ : ℝ → ℝ} (hb : 0 < b) (hab : b < a) (hs : a + b < 1) (p : Pr a b φ) (t : ℝ)
    (Pv : Pp a b (dens φ) t ≤ v) (Mb : Mt (dens φ) b t ≤ 1.2) (hA : 1 + v * 1.2 ≤ A0) (Y0 : 0 < Y)
    (hy : (1 - sl a (dens φ) t) / (1 - sl b (dens φ) t) / Qp a b (dens φ) t * Y ≤ 1)
    (hX : A0 * Qp a b (dens φ) t - 2 * (Qp a b (dens φ) t * (1 - sl b (dens φ) t)) ≤ X) (X0 : 0 ≤ X) :
    Mt (dens φ) 1 t ≤ A0 + X / Y := by
  have H := adm hb hab hs p t
  have h2 := si_M1s hb hab hs p t
  dsimp only at h2
  have Mbp := ps_Mj_pos hb hab hs p t (j := b) (by have := H.u1; linarith) (by linarith)
  have q0 : 0 < Qp a b (dens φ) t := H.Q0
  have w1 : sl b (dens φ) t < 1 := H.wu.trans_lt H.u1
  have u1 : sl a (dens φ) t < 1 := H.u1
  have y0 : 0 ≤ (1 - sl a (dens φ) t) / (1 - sl b (dens φ) t) / Qp a b (dens φ) t :=
    div_nonneg (div_nonneg (by linarith) (by linarith)) q0.le
  have A1 : 1 + Pp a b (dens φ) t * Mt (dens φ) b t ≤ A0 := by
    have := mul_le_mul Pv Mb Mbp.le (H.P0.le.trans Pv)
    linarith
  refine h2.trans (add_le_add A1 ?_)
  have e : (1 - sl a (dens φ) t) / (1 - sl b (dens φ) t) / Qp a b (dens φ) t ≤ 1 / Y := by
    rw [le_div_iff₀ Y0]; exact hy
  have k : (1 + Pp a b (dens φ) t * Mt (dens φ) b t) * Qp a b (dens φ) t
      - 2 * (Qp a b (dens φ) t * (1 - sl b (dens φ) t)) ≤ X := by
    have := mul_le_mul_of_nonneg_right A1 q0.le
    linarith
  refine (mul_le_mul_of_nonneg_left k y0).trans ?_
  have := mul_le_mul_of_nonneg_right e X0
  refine this.trans (le_of_eq (by ring))

set_option maxHeartbeats 400000 in
/-- rows 1 and 2: the initial rows -/
lemma si_A12 {a b : ℝ} {φ : ℝ → ℝ} (hb : 0 < b) (hab : b < a) (hs : a + b < 1) (p : Pr a b φ)
    (n0 : 0.10 ≤ 1 - a) (n1 : 1 - a ≤ 0.125) (bn : b < 1 - a) (t : ℝ)
    (hp0 : 0.72 * (1 - a) ≤ Pp a b (dens φ) t) (Pv : Pp a b (dens φ) t ≤ 0.22)
    (hF : Qp a b (dens φ) t * (1 - sl b (dens φ) t) < b / 1.66) (M0M : 0.490 ≤ si_MA a b) :
    let F := Qp a b (dens φ) t * (1 - sl b (dens φ) t)
    let P := Pp a b (dens φ) t
    let S := si_S (1 - a) (0.72 * (1 - a)) (si_cA b)
    1 - sl a (dens φ) t < b ∧ (S (si_MA a b) + b * (1 + log (1.66 / b)) < S P - b * log F + 1.66 * F →
      (max (1 - a) (si_cA b P * P) - (1 - a)) * ((1 - sl a (dens φ) t) - 1.66 * F) + (b - 1.66 * F) *
        (P * Mt (dens φ) b t * (1 + (1 - sl a (dens φ) t) / (1 - sl b (dens φ) t)) - max (1 - a) (si_cA b P * P)) ≤ 0) := by
  intro F P S
  have H := adm hb hab hs p t
  have q0 : 0 < Qp a b (dens φ) t := H.Q0
  have w1 : sl b (dens φ) t < 1 := H.wu.trans_lt H.u1
  have u1 : sl a (dens φ) t < 1 := H.u1
  have u0 : 0 ≤ sl a (dens φ) t := H.w0.le.trans H.wu
  have P0 : 0 < Pp a b (dens φ) t := H.P0
  have F0 : 0 < F := mul_pos q0 (sub_pos.2 w1)
  have b125 : b ≤ 0.125 := by linarith
  have a875 : (0.875:ℝ) ≤ a := by linarith
  have m0 : 0 < 1 - b := by linarith
  have r0 : 0 ≤ (1 - a) / (1 - b) := div_nonneg (by linarith) m0.le
  have rk : (1 - a) / (1 - b) ≤ (1 - a) * (8 / 7) := by
    rw [div_le_iff₀ m0]
    have := mul_le_mul_of_nonneg_left (show 7 / 8 ≤ 1 - b by linarith) (show 0 ≤ 1 - a by linarith)
    linarith
  have r1 : (1 - a) / (1 - b) ≤ 1 / 7 := by linarith
  have tan45 := si_t45A hb a875 b125 P0.le q0 u0 u1.le H.wP
  have tan12 := si_t12A hb a875 b125 P0.le q0 u0 u1.le H.wP
  have Mb12 : Mt (dens φ) b t ≤ 1.2 := (si_Mb4 hb hab hs p t).trans (si_4b hb.le (by linarith))
  have Mb0 := (ps_Mj_pos hb hab hs p t (j := b) (by linarith) (by linarith)).le
  have y0 : 0 ≤ (1 - sl a (dens φ) t) / (1 - sl b (dens φ) t) / Qp a b (dens φ) t :=
    div_nonneg (div_nonneg (by linarith) (by linarith)) q0.le
  have c1 : ∀ z, 1 ≤ si_cA b z ∧ |si_cA b z| ≤ 2 := fun z => si_c_ge (by
    intro c hc; simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with h | h | h | h | h | h <;> subst h <;> constructor <;> linarith)
  have mc : Measurable (si_cA b) := si_c_meas _ _ _ _ _ _ _ _ _ _ _
  have p00 : 0 < 0.72 * (1 - a) := by linarith
  have gap : ∀ v, P ≤ v → v ≤ si_MA a b →
      si_MA a b - v - (1 - a) * log (si_MA a b / v) ≤ S (si_MA a b) - S P := fun v h1 h2 =>
    si_S_gap mc (fun z => (c1 z).2) p00 (fun z => (c1 z).1) hp0 h1 h2
  have l2 := log_two_gt_d9
  have l2' := log_two_lt_d9
  rcases le_or_gt P 0.15 with v1 | v1
  · have hX : (0.7089:ℝ) ≤ P ^ ((1 - a) / (1 - b)) :=
      si_Xr1 (n := 1 - a) (N := 0.125) (k := 8 / 7) (r1 := 1 / 7) (by linarith) n1 (by norm_num) hp0 r0 rk
        (by norm_num) (by norm_num)
        (si_root (p := 1) (q := 7) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num))
    obtain ⟨f0, f1, eF, qb, yb⟩ := si_row (U := 0.707) (D := 0.086) (L := 1.66) (j := 0.016) (s := 0.755) (v := 0.15)
      (lr := 0.7089) (B := 0.125) (n0 := 0.10) (α := 0.082) (β := 1.34) hb hab hs p t b125 n0 (by norm_num) tan45 v1 hX hF
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    set f := 1.66 * (Qp a b (dens φ) t * (1 - sl b (dens φ) t)) / b with hf
    obtain ⟨gy, -⟩ := si_gJ (g := 1 - sl a (dens φ) t) (P := P) (Mb := Mt (dens φ) b t) q0 w1
    refine ⟨si_small (L := 1.66) (U := 0.707) (D := 0.086) hb (by norm_num) f0 f1 eF gy (by norm_num) (by norm_num) yb,
      fun h => ?_⟩
    have th := si_th hb (by norm_num) F0 f0 eF h
    have lg : log (0.490 / 0.15) = log 2 + log (49 / 30) := by
      rw [si_lg2 (y := 49 / 30) 1 (by norm_num) (by norm_num)]; norm_num
    have lf : log (0.10:ℝ) = -(3 * log 2 + log 1.25) := by
      rw [show (0.10:ℝ) = (10:ℝ)⁻¹ by norm_num, log_inv, si_lg2 (x := 10) (y := 1.25) 3 (by norm_num) (by norm_num)]
      norm_num
    have e1 : log (49 / 30 : ℝ) ≤ 0.4907 := si_lub (by norm_num) (by norm_num)
    have e2 : log (1.25 : ℝ) ≤ 0.22315 := si_lub (by norm_num) (by norm_num)
    have fb : f < 0.10 := by
      refine si_thr (B := 0.125) (g := 0.10) (G := 0.490 - 0.15 - 0.125 * log (0.490 / 0.15)) hb b125 f1.le
        (by norm_num) (by norm_num) th f0
        ((si_gapM (n := 1 - a) (by linarith) n1 (by norm_num) (by norm_num) (by norm_num) M0M).trans
          (gap 0.15 v1 (by linarith))) ?_
      rw [lg, lf]; linarith
    have q12 : Qp a b (dens φ) t ≤ 0.100 * b := by
      have h1 := si_qb (v := 0.15) (j := 0.0057) (s := 0.806) (L := 1.66) (Bc := 1.68) (Ac := 0.028) hb.le q0.le f0.le
        v1 (by norm_num) (by norm_num) tan12 eF (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      refine h1.trans ?_
      have := mul_le_mul_of_nonneg_left (show 0.0057 + 0.806 * f ≤ 0.100 by linarith) hb.le
      linarith
    have yc := si_yc (c := 1.54) (n0 := 0.10) (Q := 0.0125) (lr := 0.7089) hb hab hs p t (by norm_num) n0 (by norm_num)
      (by linarith) hX (by norm_num)
    have hm := si_M1a (μ := 1.2) (Q := 0.0125) (v := 0.15) hb hab hs p t v1 Mb12 (by linarith) (by norm_num) (by norm_num)
    have hMb := si_Mb_chord (B := 0.125) (ν := 0.20) hb hab hs p t b125 hm (by norm_num)
      (si_pow (p := 1) (q := 8) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num))
    have ec : si_cA b P = 1 + 0.50 * b := by simp only [si_cA, si_c, if_pos v1]
    rw [ec]
    exact si_direct (B := 0.125) (ν := 0.20) (lam := 0.50) (qc := 0.100) (yc := 1.54) (f := f) hb b125 q0 w1 rfl f1.le
      eF F0 Mb0 q12 yc y0 (by norm_num) hMb (by norm_num) (by norm_num) (by norm_num) P0
  · have hX : (0.7625:ℝ) ≤ P ^ ((1 - a) / (1 - b)) :=
      si_Xr (l := 0.15) (by norm_num) (by norm_num) v1.le r0 r1
        (si_root (p := 1) (q := 7) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num))
    obtain ⟨f0, f1, eF, qb, yb⟩ := si_row (U := 0.759) (D := 0.097) (L := 1.66) (j := 0.026) (s := 0.856) (v := 0.22)
      (lr := 0.7625) (B := 0.125) (n0 := 0.10) (α := 0.082) (β := 1.34) hb hab hs p t b125 n0 (by norm_num) tan45 Pv hX hF
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    set f := 1.66 * (Qp a b (dens φ) t * (1 - sl b (dens φ) t)) / b with hf
    obtain ⟨gy, -⟩ := si_gJ (g := 1 - sl a (dens φ) t) (P := P) (Mb := Mt (dens φ) b t) q0 w1
    refine ⟨si_small (L := 1.66) (U := 0.759) (D := 0.097) hb (by norm_num) f0 f1 eF gy (by norm_num) (by norm_num) yb,
      fun h => ?_⟩
    have th := si_th hb (by norm_num) F0 f0 eF h
    have lg : log (0.490 / 0.22) = log 2 + log (49 / 44) := by
      rw [si_lg2 (y := 49 / 44) 1 (by norm_num) (by norm_num)]; norm_num
    have lf : log (0.12:ℝ) = -(3 * log 2 + log (25 / 24)) := by
      rw [show (0.12:ℝ) = (25 / 3 : ℝ)⁻¹ by norm_num, log_inv, si_lg2 (x := 25 / 3) (y := 25 / 24) 3 (by norm_num) (by norm_num)]
      norm_num
    have e1 : log (49 / 44 : ℝ) ≤ 0.10764 := si_lub (by norm_num) (by norm_num)
    have e2 : log (25 / 24 : ℝ) ≤ 0.04083 := si_lub (by norm_num) (by norm_num)
    have fb : f < 0.12 := by
      refine si_thr (B := 0.125) (g := 0.12) (G := 0.490 - 0.22 - 0.125 * log (0.490 / 0.22)) hb b125 f1.le
        (by norm_num) (by norm_num) th f0
        ((si_gapM (n := 1 - a) (by linarith) n1 (by norm_num) (by norm_num) (by norm_num) M0M).trans
          (gap 0.22 Pv (by linarith))) ?_
      rw [lg, lf]; linarith
    have q12 : Qp a b (dens φ) t ≤ 0.144 * b := by
      have h1 := si_qb (v := 0.22) (j := 0.0098) (s := 0.956) (L := 1.66) (Bc := 1.68) (Ac := 0.028) hb.le q0.le f0.le
        Pv (by norm_num) (by norm_num) tan12 eF (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      refine h1.trans ?_
      have := mul_le_mul_of_nonneg_left (show 0.0098 + 0.956 * f ≤ 0.144 by linarith) hb.le
      linarith
    have yc := si_yc (c := 1.42) (n0 := 0.10) (Q := 0.018) (lr := 0.7625) hb hab hs p t (by norm_num) n0 (by norm_num)
      (by linarith) hX (by norm_num)
    have hm := si_M1a (μ := 1.2) (Q := 0.018) (v := 0.22) hb hab hs p t Pv Mb12 (by linarith) (by norm_num) (by norm_num)
    have hMb := si_Mb_chord (B := 0.125) (ν := 0.28) hb hab hs p t b125 hm (by norm_num)
      (si_pow (p := 1) (q := 8) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num))
    have ec : si_cA b P = 1 + 0.50 * b := by
      simp only [si_cA, si_c, if_neg (not_le.2 v1), if_pos (show P ≤ 0.22 from Pv)]
    rw [ec]
    exact si_direct (B := 0.125) (ν := 0.28) (lam := 0.50) (qc := 0.144) (yc := 1.42) (f := f) hb b125 q0 w1 rfl f1.le
      eF F0 Mb0 q12 yc y0 (by norm_num) hMb (by norm_num) (by norm_num) (by norm_num) P0

end
end Smol1
