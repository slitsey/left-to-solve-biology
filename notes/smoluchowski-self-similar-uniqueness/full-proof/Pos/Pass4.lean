import Pos.Pass3
/-! Passage lemmas, part 4: FALL-TO-ENTRY inequalities, WEIGHTED-CROSSING, the left end. -/
open MeasureTheory Set Filter Topology Real Bio.smoluchowski_self_similar_uniqueness
namespace Smol1
noncomputable section

/-- `M₁ ≤ 1 + P M_b + (P M_b + 2w - 1) R` -/
theorem ps_M1_le {a b : ℝ} {φ : ℝ → ℝ} (hb : 0 < b) (hab : b < a) (hs : a + b < 1) (p : Pr a b φ) (t : ℝ) :
    let u := sl a (dens φ) t; let w := sl b (dens φ) t; let P := Pp a b (dens φ) t
    Mt (dens φ) 1 t ≤ 1 + P * Mt (dens φ) b t + (P * Mt (dens φ) b t + 2 * w - 1) * ((1 - u) / (1 - w)) := by
  intro u w P
  obtain ⟨e1, eg, h0⟩ := ps_M1 hb hab hs p t
  have H := adm hb hab hs p t
  have l0 : 0 < 1 - w := by have h1 := H.u1; have h2 := H.wu; show 0 < 1 - sl b _ t; linarith
  have g0 : 0 ≤ 1 - u := by have h1 := H.u1; show 0 ≤ 1 - sl a _ t; linarith
  have q0 : 0 ≤ Qp a b (dens φ) t := H.Q0.le
  have key := mul_le_mul_of_nonneg_left (ps_Ma_le hb hab hs p t) q0
  change 0 < 2 - u - w at h0
  change Qp a b (dens φ) t * (2 - u - w) * Mt (dens φ) (-(1 - a)) t = 1 - u at eg
  change Mt (dens φ) 1 t = 1 - 2 * (1 - u) * (1 - w) / (2 - u - w) + P * Mt (dens φ) b t + Qp a b (dens φ) t * Mt (dens φ) a t at e1
  set M := Mt (dens φ) 1 t
  set Mb := Mt (dens φ) b t
  have e2 : Qp a b (dens φ) t * (M * Mt (dens φ) (-(1 - a)) t) = M * ((1 - u) / (2 - u - w)) := by
    rw [← eg]; field_simp
  have le : M ≤ 1 - 2 * (1 - u) * (1 - w) / (2 - u - w) + P * Mb + M * ((1 - u) / (2 - u - w)) := by
    nth_rewrite 1 [e1]; linarith
  have le' : M * ((1 - w) / (2 - u - w)) ≤ 1 - 2 * (1 - u) * (1 - w) / (2 - u - w) + P * Mb := by
    have : M * ((1 - w) / (2 - u - w)) = M - M * ((1 - u) / (2 - u - w)) := by field_simp; ring
    linarith
  have := mul_le_mul_of_nonneg_right le' (div_nonneg h0.le l0.le)
  have e3 : M * ((1 - w) / (2 - u - w)) * ((2 - u - w) / (1 - w)) = M := by field_simp
  have e4 : (1 - 2 * (1 - u) * (1 - w) / (2 - u - w) + P * Mb) * ((2 - u - w) / (1 - w))
      = 1 + P * Mb + (P * Mb + 2 * w - 1) * ((1 - u) / (1 - w)) := by field_simp; ring
  rwa [e3, e4] at this

/-- `J = P M_b (1+R) ≤ 2w`, hence `w' ≤ w (1-w)` -/
theorem ps_J {a b : ℝ} {φ : ℝ → ℝ} (hb : 0 < b) (hab : b < a) (hs : a + b < 1) (p : Pr a b φ) (t : ℝ) :
    let u := sl a (dens φ) t; let w := sl b (dens φ) t; let P := Pp a b (dens φ) t
    P * Mt (dens φ) b t * (1 + (1 - u) / (1 - w)) ≤ 2 * w ∧
    P * Mt (dens φ) b t * (2 - u - w) - (1 - w) * w ≤ w * (1 - w) := by
  intro u w P
  have H := adm hb hab hs p t
  have l0 : 0 < 1 - w := by have h1 := H.u1; have h2 := H.wu; show 0 < 1 - sl b _ t; linarith
  have g0 : 0 ≤ 1 - u := by have h1 := H.u1; show 0 ≤ 1 - sl a _ t; linarith
  have gl : 1 - u ≤ 1 - w := by have h2 := H.wu; show 1 - sl a _ t ≤ 1 - sl b _ t; linarith
  have w0 : 0 < w := H.w0
  have J0 : 0 ≤ P * Mt (dens φ) b t := mul_nonneg H.P0.le (ps_Mj_pos hb hab hs p t (by linarith) (by linarith)).le
  have le : P * Mt (dens φ) b t ≤ w := ps_Mb_le hb hab hs p t
  constructor
  · have : (1 - u) / (1 - w) ≤ 1 := (div_le_one l0).2 gl
    nlinarith [mul_le_mul_of_nonneg_left this J0]
  · have h2 : 0 ≤ 2 - u - w := by linarith
    nlinarith [mul_le_mul_of_nonneg_right le h2, mul_le_mul_of_nonneg_left gl w0.le, mul_nonneg w0.le (sub_nonneg.2 gl)]

/-- `R ≤ q / (P^r - (1-r) q)` with `R = g/ℓ`, `r = n/(1-b)` -/
theorem ps_R {a b : ℝ} {φ : ℝ → ℝ} (hb : 0 < b) (hab : b < a) (hs : a + b < 1) (p : Pr a b φ) (t : ℝ) :
    let u := sl a (dens φ) t; let w := sl b (dens φ) t; let P := Pp a b (dens φ) t; let q := Qp a b (dens φ) t
    let r := (1 - a) / (1 - b); let R := (1 - u) / (1 - w)
    0 ≤ R ∧ R ≤ 1 ∧ R * P ^ r ≤ q * (1 + (1 - r) * R) := by
  intro u w P q r R
  have H := adm hb hab hs p t
  have l0 : 0 < 1 - w := by have h1 := H.u1; have h2 := H.wu; show 0 < 1 - sl b _ t; linarith
  have g0 : 0 < 1 - u := by have h1 := H.u1; show 0 < 1 - sl a _ t; linarith
  have gl : 1 - u ≤ 1 - w := by have h2 := H.wu; show 1 - sl a _ t ≤ 1 - sl b _ t; linarith
  have P0 : 0 < P := H.P0
  have q0 : 0 < q := H.Q0
  have R0 : 0 < R := div_pos g0 l0
  have r0 : 0 ≤ r := div_nonneg (by linarith) (by linarith)
  have r1 : r ≤ 1 := (div_le_one (by linarith)).2 (by linarith)
  refine ⟨R0.le, (div_le_one l0).2 gl, ?_⟩
  have I : (1 - u) / (2 - u - w) ≤ q * ((1 - w) / (2 - u - w) / P) ^ r := H.I2
  have h0 : 0 < 2 - u - w := by linarith
  have R1 : 0 < 1 + R := by linarith
  have e1 : (1 - u) / (2 - u - w) = R / (1 + R) := by
    have : 1 + R = (2 - u - w) / (1 - w) := by simp only [R]; field_simp; ring
    rw [this]; simp only [R]; field_simp
  have e2 : (1 - w) / (2 - u - w) / P = ((1 + R) * P)⁻¹ := by
    have : 1 + R = (2 - u - w) / (1 - w) := by simp only [R]; field_simp; ring
    rw [this]; field_simp
  rw [e1, e2, inv_rpow (mul_pos R1 P0).le, mul_rpow R1.le P0.le, ← div_eq_mul_inv, le_div_iff₀
    (mul_pos (rpow_pos_of_pos R1 _) (rpow_pos_of_pos P0 _)), div_mul_eq_mul_div, div_le_iff₀ R1] at I
  have t1 : (1 + R) ^ (1 - r) ≤ 1 + (1 - r) * R :=
    rpow_one_add_le_one_add_mul_self (by linarith) (by linarith) (by linarith)
  have e3 : (1 + R) ^ (1 - r) * (1 + R) ^ r = 1 + R := by
    rw [← rpow_add R1, sub_add_cancel, rpow_one]
  have : R * P ^ r ≤ q * (1 + R) ^ (1 - r) := by
    have h := rpow_pos_of_pos R1 r
    refine le_of_mul_le_mul_right ?_ h
    calc R * P ^ r * (1 + R) ^ r = R * ((1 + R) ^ r * P ^ r) := by ring
      _ ≤ q * (1 + R) := I
      _ = q * (1 + R) ^ (1 - r) * (1 + R) ^ r := by rw [mul_assoc, e3]
  exact this.trans (mul_le_mul_of_nonneg_left t1 q0.le)

/-- WEIGHTED-CROSSING: `w/P ≥ (2P/(1-w/3))^{b/m}` -/
theorem ps_cross {a b : ℝ} {φ : ℝ → ℝ} (hb : 0 < b) (hab : b < a) (hs : a + b < 1) (p : Pr a b φ) (t : ℝ) :
    let w := sl b (dens φ) t; let P := Pp a b (dens φ) t
    P * (2 * P / (1 - w / 3)) ^ (b / (1 - b)) ≤ w := by
  intro w P
  obtain ⟨A0, B0, T0, eP, eq, eu, ew, eh⟩ := ps_base hb hab hs p t
  have H := adm hb hab hs p t
  have a0 : 0 < a := hb.trans hab
  have s0 := exp_pos t
  have W := p.wp
  have m : ∀ q, 1 ≤ q → q ≤ 3 → HasMom (dens φ) q := fun q => ad_mom hb hab hs W
  have ib := m (1 + b) (by linarith) (by linarith)
  have P0 : 0 < P := H.P0
  have w0 : 0 < w := H.w0
  have w1 : w < 1 := lt_of_le_of_lt H.wu H.u1
  have m0 : 0 < 1 - b := by linarith
  set s := exp t with hsdef
  set A := Tr (dens φ) a s with hA
  set B := Tr (dens φ) b s with hB
  have i0 := ps_ed_int hb hab hs W s0 (p := 0) (by linarith) hb.le
  simp only [rpow_zero, mul_one] at i0
  have ibb := ps_ed_int hb hab hs W s0 (p := b) (by linarith) le_rfl
  have imm := ps_ed_int hb hab hs W s0 (p := b - 1) le_rfl (by linarith)
  have Sb := rpow_pos_of_pos s0 b
  have E0 : ∫ x, ed (s * x) ∂(dens φ) = A * B := transform_eq W (m (1 + a) (by linarith) (by linarith)) ib s0
  have Eb : ∫ x, ed (s * x) * x ^ b ∂(dens φ) = w * B := by
    have h := (Ej_int W.pos s0 (p := b) ib).2
    change ∫ x, ed (s * x) * x ^ b ∂(dens φ) = B - s * Tm (dens φ) (1 + b) s at h
    rw [h]; change s * _ = (1 - w) * B at ew; rw [ew]; ring
  set ρ : ℝ → ℝ := fun x => ed (s * x) with hρ
  have fb : (fun x => ρ x * (s * x) ^ b) =ᵐ[dens φ] fun x => s ^ b * (ed (s * x) * x ^ b) :=
    W.pos.mono fun x hx => by simp only [hρ, mul_rpow s0.le hx.le]; ring
  have eb : s ^ (b - 1) * s = s ^ b := by rw [rpow_sub s0, rpow_one]; field_simp
  have fm : (fun x => ρ x * ((s * x) ^ b) ^ (-((1 - b) / b))) =ᵐ[dens φ] fun x => s ^ (b - 1) * (ed (s * x) * x ^ (b - 1)) :=
    W.pos.mono fun x hx => by
      have : ((s * x) ^ b) ^ (-((1 - b) / b)) = (s * x) ^ (b - 1) := by
        rw [← rpow_mul (mul_pos s0 hx).le]; congr 1; field_simp; ring
      simp only [hρ]; rw [this, mul_rpow s0.le hx.le]; ring
  have i1 : Integrable (fun x => ρ x * (s * x) ^ b) (dens φ) := (ibb.const_mul (s ^ b)).congr fb.symm
  have im : Integrable (fun x => ρ x * ((s * x) ^ b) ^ (-((1 - b) / b))) (dens φ) := (imm.const_mul _).congr fm.symm
  set V := s ^ b * w / A with hV
  have V0 : 0 < V := div_pos (mul_pos Sb w0) A0
  have mean : ∫ x, ρ x * (s * x) ^ b ∂(dens φ) = V * ∫ x, ρ x ∂(dens φ) := by
    rw [integral_congr_ae fb, integral_const_mul, Eb, E0, hV]; field_simp
  have jen := ad_jen_ge W.pos (ρ := ρ) (f := fun x => (s * x) ^ b) (r := -((1 - b) / b)) i0 i1 im
    (fun x hx => ⟨(ed_pos (mul_pos s0 hx)).le, rpow_pos_of_pos (mul_pos s0 hx) _⟩) V0 mean
    (neg_nonpos.2 (div_nonneg m0.le hb.le))
  rw [integral_congr_ae fm, integral_const_mul, E0] at jen
  -- the pointwise bound `v (1-e^{-v}) ≥ (2 + v/3) ed v`
  have ik : Integrable (fun x => k0 (s * x) * x ^ b) (dens φ) := Tr_int W.pos s0 ib
  have ineq : 2 * (s ^ (b - 1) * ∫ x, ed (s * x) * x ^ (b - 1) ∂(dens φ))
      + (s ^ b * ∫ x, ed (s * x) * x ^ b ∂(dens φ)) / 3 ≤ s ^ b * B := by
    change _ ≤ s ^ b * ∫ x, k0 (s * x) * x ^ b ∂(dens φ)
    rw [← integral_const_mul, ← integral_const_mul, ← integral_const_mul, ← integral_const_mul, ← integral_div,
      ← integral_add ((imm.const_mul _).const_mul 2) ((ibb.const_mul _).div_const _)]
    refine integral_mono_ae (((imm.const_mul _).const_mul 2).add ((ibb.const_mul _).div_const _)) (ik.const_mul _)
      (W.pos.mono fun x hx => ?_)
    have v0 := mul_pos s0 hx
    have t3 := mul_le_mul_of_nonneg_left (ad_third v0) (mul_pos (rpow_pos_of_pos s0 (b - 1)) (rpow_pos_of_pos hx (b - 1))).le
    have ex : x ^ b = x ^ (b - 1) * x := by
      conv_rhs => rhs; rw [← rpow_one x]
      rw [← rpow_add hx]; ring_nf
    dsimp only
    rw [ex, ← eb]
    linear_combination t3
  rw [Eb] at ineq
  have eP' : P = A / s ^ b := eP
  have key : 2 * V ^ (-((1 - b) / b)) + V / 3 ≤ 1 / P := by
    have h1 : V ^ (-((1 - b) / b)) * (A * B) / B ≤ s ^ (b - 1) * (∫ x, ed (s * x) * x ^ (b - 1) ∂(dens φ)) / B :=
      div_le_div_of_nonneg_right jen B0.le
    have h2 := div_le_div_of_nonneg_right ineq B0.le
    have e1 : V ^ (-((1 - b) / b)) * (A * B) / B = V ^ (-((1 - b) / b)) * A := by field_simp
    have e2 : (2 * (s ^ (b - 1) * ∫ x, ed (s * x) * x ^ (b - 1) ∂(dens φ)) + s ^ b * (w * B) / 3) / B
        = 2 * (s ^ (b - 1) * (∫ x, ed (s * x) * x ^ (b - 1) ∂(dens φ)) / B) + V * A / 3 := by
      rw [hV]; field_simp
    have e3 : s ^ b * B / B = s ^ b := by field_simp
    rw [e1] at h1
    rw [e2, e3] at h2
    have h3 : (2 * V ^ (-((1 - b) / b)) + V / 3) * A ≤ s ^ b := by linear_combination 2 * h1 + h2
    have h4 : 2 * V ^ (-((1 - b) / b)) + V / 3 ≤ s ^ b / A := (le_div_iff₀ A0).2 h3
    exact h4.trans_eq (by rw [eP', one_div_div])
  have e4 : w = V * P := by rw [hV, eP']; field_simp
  have base : 2 * P / (1 - w / 3) ≤ V ^ ((1 - b) / b) := by
    have l : 0 < 1 - w / 3 := by linarith
    have Vp := rpow_pos_of_pos V0 ((1 - b) / b)
    rw [rpow_neg V0.le] at key
    have h := mul_le_mul_of_nonneg_left key (mul_pos P0 Vp).le
    have e5 : P * V ^ ((1 - b) / b) * (2 * (V ^ ((1 - b) / b))⁻¹ + V / 3) = 2 * P + V ^ ((1 - b) / b) * (V * P) / 3 := by
      field_simp
    have e6 : P * V ^ ((1 - b) / b) * (1 / P) = V ^ ((1 - b) / b) := by field_simp
    rw [e5, e6, ← e4] at h
    rw [div_le_iff₀ l]; linear_combination h
  have := rpow_le_rpow (div_nonneg (by linarith) (by linarith)) base (div_nonneg hb.le m0.le)
  rw [← rpow_mul V0.le, show (1 - b) / b * (b / (1 - b)) = 1 by field_simp, rpow_one] at this
  exact (mul_le_mul_of_nonneg_left this P0.le).trans_eq (by rw [e4, mul_comm])

/-- `P` is continuous and tends to zero on the left -/
theorem ps_left {a b : ℝ} {φ : ℝ → ℝ} (hb : 0 < b) (hab : b < a) (hs : a + b < 1) (p : Pr a b φ) :
    Continuous (Pp a b (dens φ)) ∧ ∀ c, 0 < c → ∀ t, ∃ s ≤ t, Pp a b (dens φ) s ≤ c := by
  refine ⟨continuous_iff_continuousAt.2 fun t => (PQ_deriv hb hab hs p t).1.continuousAt, fun c c0 t => ?_⟩
  have W := p.wp
  have a0 : 0 < a := hb.trans hab
  have m : ∀ q, 1 ≤ q → q ≤ 3 → HasMom (dens φ) q := fun q => ad_mom hb hab hs W
  have ia := m (1 + a) (by linarith) (by linarith)
  set N := ∫ x, x ^ (1 + a) ∂(dens φ) with hN
  have le : ∀ r, Pp a b (dens φ) r ≤ exp ((1 - b) * r) * N := by
    intro r
    have s0 := exp_pos r
    have : Tr (dens φ) a (exp r) ≤ exp r * N := by
      rw [hN, ← integral_const_mul]
      refine integral_mono_ae (Tr_int W.pos s0 ia) (ia.const_mul _) (W.pos.mono fun x hx => ?_)
      have h : k0 (exp r * x) ≤ exp r * x := by unfold k0; linarith [add_one_le_exp (-(exp r * x))]
      refine (mul_le_mul_of_nonneg_right h (rpow_nonneg hx.le _)).trans_eq ?_
      dsimp only
      rw [rpow_add hx, rpow_one]; ring
    have e : exp ((1 - b) * r) = exp (-(b * r)) * exp r := by rw [← exp_add]; ring_nf
    rw [e, mul_assoc]
    exact mul_le_mul_of_nonneg_left this (exp_pos _).le
  have lim : Tendsto (fun r => exp ((1 - b) * r) * N) atBot (𝓝 (0 * N)) :=
    (tendsto_exp_atBot.comp (tendsto_id.const_mul_atBot (by linarith))).mul_const N
  rw [zero_mul] at lim
  obtain ⟨s, h1, h2⟩ := ((lim.eventually (gt_mem_nhds c0)).and (eventually_le_atBot t)).exists
  exact ⟨s, h2, (le s).trans h1.le⟩
end
end Smol1
