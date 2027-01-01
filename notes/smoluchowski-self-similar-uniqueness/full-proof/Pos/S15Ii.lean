import Pos.S15Ih
/-! S15 profile estimates, part i: rows 3 to 6 of band one and the comparison from `P = .72 n`. -/
open MeasureTheory Set Filter Topology Real Bio.smoluchowski_self_similar_uniqueness
namespace Smol1
noncomputable section

/-- a later row: the sign from the quadratic of NEXT-ENTRY, `Z₊ = (1+λ b) P` -/
lemma si_qrow {n b B N l L f q F g w P Mb U D j s ν lam z : ℝ} (b0 : 0 < b) (bB : b ≤ B) (q0 : 0 < q) (w1 : w < 1)
    (hFq : F = q * (1 - w)) (f0 : 0 < f) (f1 : f < 1) (eF : L * F = b * f) (L0 : 0 < L)
    (y0 : 0 ≤ g / (1 - w) / q) (yb : g / (1 - w) / q * (U - D * f) ≤ 1) (qb : q ≤ b * (j + s * f)) (UD : 1 / L < U - D)
    (D0 : 0 ≤ D) (j0 : 0 ≤ j) (s0 : 0 ≤ s) (ν0 : 0 ≤ ν) (Mb0 : 0 ≤ Mb) (hMb : Mb ≤ 1 + ν * b) (l0 : 0 < l) (lP : l ≤ P)
    (Nl : N ≤ l) (n0 : 0 ≤ n) (nN : n ≤ N) (lν : ν ≤ lam) (z0 : 0 ≤ z) (hz : z ≤ lam + (1 - N / l) / B)
    (quad : (1 - f) * ((((lam - ν) * D + (1 + ν * B) * s)) * f - ((lam - ν) * U - (1 + ν * B) * j))
      ≤ z * f * (U - D * f - 1 / L)) :
    (max n ((1 + lam * b) * P) - n) * (g - L * F) + (b - L * F) * (P * Mb * (1 + g / (1 - w)) - max n ((1 + lam * b) * P))
      ≤ 0 := by
  have P0 : 0 < P := l0.trans_le lP
  have lam0 : 0 ≤ lam := ν0.trans lν
  have nZ : n ≤ (1 + lam * b) * P := by
    have h1 := le_mul_of_one_le_left P0.le (show 1 ≤ 1 + lam * b by have := mul_nonneg lam0 b0.le; linarith)
    exact (nN.trans (Nl.trans lP)).trans h1
  rw [max_eq_right nZ]
  obtain ⟨gy, Je⟩ := si_gJ (g := g) (P := P) (Mb := Mb) q0 w1
  rw [← hFq] at gy
  have hz' : z * (P * b) ≤ (1 + lam * b) * P - n :=
    (mul_le_mul_of_nonneg_right hz (mul_nonneg P0.le b0.le)).trans (si_z0 b0 bB l0 lP Nl n0 nN)
  exact si_sign_quad (y := g / (1 - w) / q) (z := z) (q := q) b0 bB P0 L0 f0 f1 q0.le eF gy y0 UD D0 yb j0 s0 ν0 qb Mb0
    hMb Je rfl nZ z0 hz' lν quad

set_option maxHeartbeats 400000 in
/-- rows 3 and 4 -/
lemma si_A34 {a b : ℝ} {φ : ℝ → ℝ} (hb : 0 < b) (hab : b < a) (hs : a + b < 1) (p : Pr a b φ)
    (n0 : 0.10 ≤ 1 - a) (n1 : 1 - a ≤ 0.125) (bn : b < 1 - a) (t : ℝ)
    (hp0 : 0.72 * (1 - a) ≤ Pp a b (dens φ) t) (v0 : 0.22 < Pp a b (dens φ) t) (Pv : Pp a b (dens φ) t ≤ 0.40)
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
  have r1 : (1 - a) / (1 - b) ≤ 1 / 7 := by rw [div_le_iff₀ m0]; linarith
  have tan45 := si_t45A hb a875 b125 P0.le q0 u0 u1.le H.wP
  have Mb12 : Mt (dens φ) b t ≤ 1.2 := (si_Mb4 hb hab hs p t).trans (si_4b hb.le (by linarith))
  have Mb0 := (ps_Mj_pos hb hab hs p t (j := b) (by linarith) (by linarith)).le
  have y0 : 0 ≤ (1 - sl a (dens φ) t) / (1 - sl b (dens φ) t) / Qp a b (dens φ) t :=
    div_nonneg (div_nonneg (by linarith) (by linarith)) q0.le
  have c1 : ∀ z, 1 ≤ si_cA b z ∧ |si_cA b z| ≤ 2 := fun z => si_c_ge (by
    intro c hc; simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with h | h | h | h | h | h <;> subst h <;> constructor <;> linarith)
  have mc : Measurable (si_cA b) := si_c_meas _ _ _ _ _ _ _ _ _ _ _
  have p00 : 0 < 0.72 * (1 - a) := by linarith
  have l2 := log_two_gt_d9
  have l2' := log_two_lt_d9
  have v15 : ¬ P ≤ 0.15 := not_le.2 (by simp only [P]; linarith)
  have v22 : ¬ P ≤ 0.22 := not_le.2 v0
  rcases le_or_gt P 0.30 with v1 | v1
  · have hX : (0.805:ℝ) ≤ P ^ ((1 - a) / (1 - b)) :=
      si_Xr (l := 0.22) (by norm_num) (by norm_num) v0.le r0 r1
        (si_root (p := 1) (q := 7) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num))
    obtain ⟨f0, f1, eF, qb, yb⟩ := si_row (U := 0.800) (D := 0.114) (L := 1.66) (j := 0.042) (s := 1.009) (v := 0.30)
      (lr := 0.805) (B := 0.125) (n0 := 0.10) (α := 0.082) (β := 1.34) hb hab hs p t b125 n0 (by norm_num) tan45 v1 hX hF
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    set f := 1.66 * (Qp a b (dens φ) t * (1 - sl b (dens φ) t)) / b with hf
    obtain ⟨gy, -⟩ := si_gJ (g := 1 - sl a (dens φ) t) (P := P) (Mb := Mt (dens φ) b t) q0 w1
    refine ⟨si_small (L := 1.66) (U := 0.800) (D := 0.114) hb (by norm_num) f0 f1 eF gy (by norm_num) (by norm_num) yb,
      fun h => ?_⟩
    have th := si_th hb (by norm_num) F0 f0 eF h
    have lg : log (0.490 / 0.30) = log (49 / 30) := by norm_num
    have lf : log (0.19:ℝ) = -(2 * log 2 + log (25 / 19)) := by
      rw [show (0.19:ℝ) = (100 / 19 : ℝ)⁻¹ by norm_num, log_inv, si_lg2 (x := 100 / 19) (y := 25 / 19) 2 (by norm_num) (by norm_num)]
      norm_num
    have e1 : log (49 / 30 : ℝ) ≤ 0.4907 := si_lub (by norm_num) (by norm_num)
    have e2 : log (25 / 19 : ℝ) ≤ 0.27444 := si_lub (by norm_num) (by norm_num)
    have gap := si_S_gap (n := 1 - a) (P := P) (v := 0.30) (M := si_MA a b) mc (fun z => (c1 z).2) p00
      (fun z => (c1 z).1) hp0 v1 (by linarith)
    have fb : f < 0.19 := by
      refine si_thr (B := 0.125) (g := 0.19) (G := 0.490 - 0.30 - 0.125 * log (0.490 / 0.30)) hb b125 f1.le
        (by norm_num) (by norm_num) th f0
        ((si_gapM (n := 1 - a) (by linarith) n1 (by norm_num) (by norm_num) (by norm_num) M0M).trans gap) ?_
      rw [lg, lf]; linarith
    have hm := si_M1a (μ := 1.2) (Q := 0.0295) (v := 0.30) hb hab hs p t v1 Mb12
      (qb.trans ((mul_le_mul b125 (show 0.042 + 1.009 * f ≤ 0.236 by linarith) (by linarith) (by norm_num)).trans (by norm_num)))
      (by norm_num) (by norm_num)
    have hMb := si_Mb_chord (B := 0.125) (ν := 0.38) hb hab hs p t b125 hm (by norm_num)
      (si_pow (p := 1) (q := 8) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num))
    have ec : si_cA b P = 1 + 0.56 * b := by simp only [si_cA, si_c, if_neg v15, if_neg v22, if_pos v1]
    rw [ec]
    refine si_qrow (B := 0.125) (N := 0.125) (l := 0.22) (j := 0.042) (s := 1.009) (U := 0.800) (D := 0.114) (ν := 0.38)
      (lam := 0.56) (z := 0.56 + (1 - 0.125 / 0.22) / 0.125) (f := f) hb b125 q0 w1 rfl f0 f1 eF (by norm_num) y0 yb qb
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) Mb0 hMb (by norm_num) v0.le (by norm_num)
      (by linarith) n1 (by norm_num) (by norm_num) le_rfl ?_
    have e4 : (4.01:ℝ) ≤ 0.56 + (1 - 0.125 / 0.22) / 0.125 := by norm_num
    have e5 : (0:ℝ) ≤ f * (0.800 - 0.114 * f - 1 / 1.66) := mul_nonneg f0.le (by
      have : (1:ℝ) / 1.66 ≤ 0.603 := by norm_num
      linarith)
    have e6 := mul_le_mul_of_nonneg_right e4 e5
    have e7 : (1 - f) * ((((0.56 - 0.38) * 0.114 + (1 + 0.38 * 0.125) * 1.009)) * f
        - ((0.56 - 0.38) * 0.800 - (1 + 0.38 * 0.125) * 0.042)) ≤ 4.01 * (f * (0.800 - 0.114 * f - 1 / 1.66)) := by
      have : (1:ℝ) / 1.66 ≤ 0.603 := by norm_num
      have h1 := mul_le_mul_of_nonneg_left this f0.le
      nlinarith only [f0, fb, h1, mul_nonneg f0.le (show 0 ≤ 0.19 - f by linarith)]
    exact (e7.trans e6).trans_eq (by ring)
  · have hX : (0.8418:ℝ) ≤ P ^ ((1 - a) / (1 - b)) :=
      si_Xr (l := 0.30) (by norm_num) (by norm_num) v1.le r0 r1
        (si_root (p := 1) (q := 7) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num))
    obtain ⟨f0, f1, eF, qb, yb⟩ := si_row (U := 0.833) (D := 0.147) (L := 1.66) (j := 0.071) (s := 1.300) (v := 0.40)
      (lr := 0.8418) (B := 0.125) (n0 := 0.10) (α := 0.082) (β := 1.34) hb hab hs p t b125 n0 (by norm_num) tan45 Pv hX hF
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    set f := 1.66 * (Qp a b (dens φ) t * (1 - sl b (dens φ) t)) / b with hf
    obtain ⟨gy, -⟩ := si_gJ (g := 1 - sl a (dens φ) t) (P := P) (Mb := Mt (dens φ) b t) q0 w1
    refine ⟨si_small (L := 1.66) (U := 0.833) (D := 0.147) hb (by norm_num) f0 f1 eF gy (by norm_num) (by norm_num) yb,
      fun _ => ?_⟩
    have hQ : Qp a b (dens φ) t ≤ 0.1715 :=
      qb.trans ((mul_le_mul b125 (show 0.071 + 1.300 * f ≤ 1.371 by linarith) (by linarith) (by norm_num)).trans (by norm_num))
    have hm1 := si_M1a (μ := 1.2) (Q := 0.1715) (v := 0.40) hb hab hs p t Pv Mb12 hQ (by norm_num) (by norm_num)
    have hMb1 := si_Mbm (B := 0.125) (μ := 1.076) hb hab hs p t b125 hm1 (by norm_num)
      (si_pow (p := 1) (q := 8) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num))
    have hm := si_M1a (μ := 1.076) (Q := 0.1715) (v := 0.40) hb hab hs p t Pv hMb1 hQ (by norm_num) (by norm_num)
    have hMb := si_Mb_chord (B := 0.125) (ν := 0.57) hb hab hs p t b125 hm (by norm_num)
      (si_pow (p := 1) (q := 8) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num))
    have v30 : ¬ P ≤ 0.30 := not_le.2 v1
    have ec : si_cA b P = 1 + 0.71 * b := by simp only [si_cA, si_c, if_neg v15, if_neg v22, if_neg v30, if_pos (show P ≤ 0.40 from Pv)]
    rw [ec]
    refine si_qrow (B := 0.125) (N := 0.125) (l := 0.30) (j := 0.071) (s := 1.300) (U := 0.833) (D := 0.147) (ν := 0.57)
      (lam := 0.71) (z := 0.71 + (1 - 0.125 / 0.30) / 0.125) (f := f) hb b125 q0 w1 rfl f0 f1 eF (by norm_num) y0 yb qb
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) Mb0 hMb (by norm_num) v1.le (by norm_num)
      (by linarith) n1 (by norm_num) (by norm_num) le_rfl ?_
    refine si_quadE (by norm_num) (by norm_num) f0.le f1.le ?_
    first
      | (refine Or.inl ?_; norm_num; done)
      | (refine Or.inr ?_; norm_num; done)
      | (refine Or.inr ?_; norm_num)

set_option maxHeartbeats 400000 in
/-- row 5, with `q < .20` -/
lemma si_A5 {a b : ℝ} {φ : ℝ → ℝ} (hb : 0 < b) (hab : b < a) (hs : a + b < 1) (p : Pr a b φ)
    (n0 : 0.10 ≤ 1 - a) (n1 : 1 - a ≤ 0.125) (bn : b < 1 - a) (t : ℝ)
    (v0 : 0.40 < Pp a b (dens φ) t) (Pv : Pp a b (dens φ) t ≤ 0.46)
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
  have b125 : b ≤ 0.125 := by linarith
  have a875 : (0.875:ℝ) ≤ a := by linarith
  have a0 : 0 < a := by linarith
  have m0 : 0 < 1 - b := by linarith
  have r0 : 0 ≤ (1 - a) / (1 - b) := div_nonneg (by linarith) m0.le
  have r1 : (1 - a) / (1 - b) ≤ 1 / 7 := by rw [div_le_iff₀ m0]; linarith
  have tan45 := si_t45A hb a875 b125 P0.le q0 u0 u1.le H.wP
  have Mb12 : Mt (dens φ) b t ≤ 1.2 := (si_Mb4 hb hab hs p t).trans (si_4b hb.le (by linarith))
  have Mb0 := (ps_Mj_pos hb hab hs p t (j := b) (by linarith) (by linarith)).le
  have y0 : 0 ≤ (1 - sl a (dens φ) t) / (1 - sl b (dens φ) t) / Qp a b (dens φ) t :=
    div_nonneg (div_nonneg (by linarith) (by linarith)) q0.le
  have v15 : ¬ P ≤ 0.15 := not_le.2 (by simp only [P]; linarith)
  have v22 : ¬ P ≤ 0.22 := not_le.2 (by simp only [P]; linarith)
  have v30 : ¬ P ≤ 0.30 := not_le.2 (by simp only [P]; linarith)
  have v40 : ¬ P ≤ 0.40 := not_le.2 v0
  have hX : (0.8773:ℝ) ≤ P ^ ((1 - a) / (1 - b)) :=
    si_Xr (l := 0.40) (by norm_num) (by norm_num) v0.le r0 r1
      (si_root (p := 1) (q := 7) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num))
  obtain ⟨f0, f1, eF, qb, yb⟩ := si_row (U := 0.866) (D := 0.177) (L := 1.66) (j := 0.099) (s := 1.572) (v := 0.46)
    (lr := 0.8773) (B := 0.125) (n0 := 0.10) (α := 0.082) (β := 1.34) hb hab hs p t b125 n0 (by norm_num) tan45 Pv hX hF
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  set f := 1.66 * (Qp a b (dens φ) t * (1 - sl b (dens φ) t)) / b with hf
  obtain ⟨gy, -⟩ := si_gJ (g := 1 - sl a (dens φ) t) (P := P) (Mb := Mt (dens φ) b t) q0 w1
  refine ⟨si_small (L := 1.66) (U := 0.866) (D := 0.177) hb (by norm_num) f0 f1 eF gy (by norm_num) (by norm_num) yb, ?_⟩
  have hQ : Qp a b (dens φ) t ≤ 0.20 := by
    by_contra c
    push Not at c
    have ba : b / a ≤ 1 / 7 := by rw [div_le_iff₀ a0]; linarith
    have ba0 : 0 ≤ b / a := div_nonneg hb.le a0.le
    have h1 : sl a (dens φ) t / Qp a b (dens φ) t ≤ 5 := by rw [div_le_iff₀ q0]; linarith
    have h2 : (sl a (dens φ) t / Qp a b (dens φ) t) ^ (b / a) ≤ 1.2585 :=
      (rpow_le_rpow (div_nonneg u0 q0.le) h1 ba0).trans <| (rpow_le_rpow_of_exponent_le (by norm_num) ba).trans
        (si_pow (p := 1) (q := 7) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num))
    have h3 : sl b (dens φ) t ≤ 0.46 * 1.2585 :=
      H.wP.trans (mul_le_mul Pv h2 (rpow_nonneg (div_nonneg u0 q0.le) _) (by norm_num))
    have h4 := mul_le_mul c.le (show 0.421 ≤ 1 - sl b (dens φ) t by linarith) (by norm_num) q0.le
    have h5 : b / 1.66 ≤ 0.0754 := by rw [div_le_iff₀ (by norm_num)]; linarith
    linarith
  have hm1 := si_M1a (μ := 1.2) (Q := 0.20) (v := 0.46) hb hab hs p t Pv Mb12 hQ (by norm_num) (by norm_num)
  have hMb1 := si_Mbm (B := 0.125) (μ := 1.087) hb hab hs p t b125 hm1 (by norm_num)
    (si_pow (p := 1) (q := 8) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num))
  have hm := si_M1a (μ := 1.087) (Q := 0.20) (v := 0.46) hb hab hs p t Pv hMb1 hQ (by norm_num) (by norm_num)
  have hMb := si_Mb_chord (B := 0.125) (ν := 0.66) hb hab hs p t b125 hm (by norm_num)
    (si_pow (p := 1) (q := 8) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num))
  have ec : si_cA b P = 1 + 0.85 * b := by
    simp only [si_cA, si_c, if_neg v15, if_neg v22, if_neg v30, if_neg v40, if_pos (show P ≤ 0.46 from Pv)]
  rw [ec]
  refine si_qrow (B := 0.125) (N := 0.125) (l := 0.40) (j := 0.099) (s := 1.572) (U := 0.866) (D := 0.177) (ν := 0.66)
    (lam := 0.85) (z := 0.85 + (1 - 0.125 / 0.40) / 0.125) (f := f) hb b125 q0 w1 rfl f0 f1 eF (by norm_num) y0 yb qb
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) Mb0 hMb (by norm_num) v0.le (by norm_num)
    (by linarith) n1 (by norm_num) (by norm_num) le_rfl ?_
  refine si_quadE (by norm_num) (by norm_num) f0.le f1.le ?_
  first
    | (refine Or.inl ?_; norm_num; done)
    | (refine Or.inr ?_; norm_num; done)
    | (refine Or.inr ?_; norm_num)

end
end Smol1
