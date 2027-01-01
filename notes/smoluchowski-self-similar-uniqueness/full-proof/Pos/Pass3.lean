import Pos.Pass2
/-! Passage lemmas, part 3: derivatives along a profile and the FALL-TO-ENTRY inequalities. -/
open MeasureTheory Set Filter Topology Real Bio.smoluchowski_self_similar_uniqueness
namespace Smol1
noncomputable section

/-- `u' = q M_a h - g u` and `w' = P M_b h - ℓ w` -/
theorem ps_du {a b : ℝ} {φ : ℝ → ℝ} (hb : 0 < b) (hab : b < a) (hs : a + b < 1) (p : Pr a b φ) (t : ℝ) :
    let u := sl a (dens φ) t; let w := sl b (dens φ) t; let P := Pp a b (dens φ) t; let q := Qp a b (dens φ) t
    HasDerivAt (sl a (dens φ)) (q * Mt (dens φ) a t * (2 - u - w) - (1 - u) * u) t ∧
    HasDerivAt (sl b (dens φ)) (P * Mt (dens φ) b t * (2 - u - w) - (1 - w) * w) t := by
  intro u w P q
  obtain ⟨A0, B0, T0, eP, eq, eu, ew, eh⟩ := ps_base hb hab hs p t
  have a0 : 0 < a := hb.trans hab
  have s0 := exp_pos t
  have W := p.wp
  have m : ∀ q, 1 ≤ q → q ≤ 3 → HasMom (dens φ) q := fun q => ad_mom hb hab hs W
  have i1 := m 1 le_rfl (by norm_num)
  have key : ∀ j : ℝ, 0 ≤ j → j ≤ 1 → HasDerivAt (sl j (dens φ))
      (exp t * (exp t * Tm (dens φ) (2 + j) (exp t)) / Tr (dens φ) j (exp t)
        - (exp t * Tm (dens φ) (1 + j) (exp t) / Tr (dens φ) j (exp t)) *
          (1 - exp t * Tm (dens φ) (1 + j) (exp t) / Tr (dens φ) j (exp t))) t := by
    intro j j0 j1
    have ij := m (1 + j) (by linarith) (by linarith)
    have C0 : 0 < Tr (dens φ) j (exp t) := ra_tr_pos W s0 ij
    have dT := (ps_T_deriv W.pos i1 (p := 1 + j) (by linarith) s0).comp t (hasDerivAt_exp t)
    have dC := (tr_deriv W.pos s0 ij).comp t (hasDerivAt_exp t)
    have h := (((hasDerivAt_exp t).mul dT).div dC C0.ne').const_sub 1
    have e2 : (1:ℝ) + j + 1 = 2 + j := by ring
    rw [show sl j (dens φ) = fun y => 1 - exp y * Tm (dens φ) (1 + j) (exp y) / Tr (dens φ) j (exp y) from rfl]
    refine h.congr_deriv ?_
    simp only [Function.comp_apply, Pi.mul_apply, e2]
    rw [show Td (dens φ) j (exp t) = Tm (dens φ) (1 + j) (exp t) from rfl]
    field_simp
    ring
  have main : ∀ (j A B x y : ℝ), 0 ≤ j → j ≤ 1 → A = Tr (dens φ) j (exp t) → 0 < A →
      x = sl j (dens φ) t → exp t * Tm (dens φ) (1 + j) (exp t) = (1 - x) * A →
      y = B / exp t ^ j → exp t ^ 2 * Tm (dens φ) 2 (exp t) = (2 - u - w) * (A * B) →
      HasDerivAt (sl j (dens φ)) (y * Mt (dens φ) j t * (2 - u - w) - (1 - x) * x) t := by
    intro j A B x y j0 j1 eA A0 ex e1 ey e2
    refine (key j j0 j1).congr_deriv ?_
    have x1 : exp t * Tm (dens φ) (1 + j) (exp t) / A = 1 - x := by rw [e1]; field_simp
    rw [← eA, x1, ps_Mj hb hab hs p t (j := j) (by linarith) j1, ey]
    have Sj := rpow_pos_of_pos s0 j
    have : B / exp t ^ j * (exp t ^ j * Tm (dens φ) (2 + j) (exp t) / Tm (dens φ) 2 (exp t)) * (2 - u - w)
        = exp t * (exp t * Tm (dens φ) (2 + j) (exp t)) / A := by
      have e3 : (2 - u - w) * B = exp t ^ 2 * Tm (dens φ) 2 (exp t) / A := by rw [e2]; field_simp
      calc _ = ((2 - u - w) * B) * (Tm (dens φ) (2 + j) (exp t) / Tm (dens φ) 2 (exp t)) := by field_simp
        _ = _ := by rw [e3]; field_simp
    rw [this]; ring
  refine ⟨main a _ _ u q a0.le (by linarith) rfl A0 rfl eu eq eh,
    main b _ _ w P hb.le (by linarith) rfl B0 rfl ew eP ?_⟩
  rw [eh, mul_comm (Tr (dens φ) a (exp t))]

/-- `M_a ≤ M₁ M_{-n}` (opposite monotonicity) -/
theorem ps_Ma_le {a b : ℝ} {φ : ℝ → ℝ} (hb : 0 < b) (hab : b < a) (hs : a + b < 1) (p : Pr a b φ) (t : ℝ) :
    Mt (dens φ) a t ≤ Mt (dens φ) 1 t * Mt (dens φ) (-(1 - a)) t := by
  have a0 : 0 < a := hb.trans hab
  have s0 := exp_pos t
  have W := p.wp
  have m : ∀ q, 1 ≤ q → q ≤ 3 → HasMom (dens φ) q := fun q => ad_mom hb hab hs W
  set s := exp t with hsdef
  set ρ : ℝ → ℝ := fun x => x ^ 2 * exp (-(s * x)) with hρ
  have T0 : 0 < Tm (dens φ) 2 s := Tm_pos W s0.le (m 2 (by norm_num) (by norm_num))
  have j0 : Integrable ρ (dens φ) := ad_mt0i W.pos s0.le (m 2 (by norm_num) (by norm_num))
  have mm : ∀ j : ℝ, -1 ≤ j → j ≤ 1 → Integrable (fun x => ρ x * (s * x) ^ j) (dens φ) ∧
      ∫ x, ρ x * (s * x) ^ j ∂(dens φ) = Mt (dens φ) j t * ∫ x, ρ x ∂(dens φ) := by
    intro j h1 h2
    obtain ⟨i, e⟩ := ad_mt W.pos (j := j) s0 (m (2 + j) (by linarith) (by linarith))
    refine ⟨i, ?_⟩
    rw [e, hρ, ad_mt0, ps_Mj hb hab hs p t h1 h2, ← hsdef]
    field_simp
  obtain ⟨i1, e1⟩ := mm 1 (by norm_num) le_rfl
  obtain ⟨ia, ea⟩ := mm a (by linarith) (by linarith)
  obtain ⟨im, em⟩ := mm (-(1 - a)) (by linarith) (by linarith)
  simp only [rpow_one] at i1 e1
  set M := Mt (dens φ) 1 t with hM
  have M0 : 0 < M := ps_Mj_pos hb hab hs p t (by norm_num) le_rfl
  have pw : ∀ x, 0 < x → ρ x * (((s * x) - M) * ((s * x) ^ (-(1 - a)) - M ^ (-(1 - a)))) ≤ 0 := by
    intro x hx
    have v0 := mul_pos s0 hx
    refine mul_nonpos_of_nonneg_of_nonpos (mul_nonneg (sq_nonneg _) (exp_pos _).le) ?_
    rcases le_total (s * x) M with h | h
    · exact mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.2 h) (sub_nonneg.2 (rpow_le_rpow_of_nonpos v0 h (by linarith)))
    · exact mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.2 h) (sub_nonpos.2 (rpow_le_rpow_of_nonpos M0 h (by linarith)))
  have eq : (fun x => ρ x * (((s * x) - M) * ((s * x) ^ (-(1 - a)) - M ^ (-(1 - a))))) =ᵐ[dens φ] fun x =>
      (ρ x * (s * x) ^ a - M * (ρ x * (s * x) ^ (-(1 - a)))) - M ^ (-(1 - a)) * (ρ x * (s * x) - M * ρ x) :=
    W.pos.mono fun x hx => by
      have : (s * x) ^ a = (s * x) * (s * x) ^ (-(1 - a)) := by
        conv_rhs => lhs; rw [← rpow_one (s * x)]
        rw [← rpow_add (mul_pos s0 hx)]; ring_nf
      simp only [this]; ring
  have h := integral_nonpos_of_ae (μ := dens φ) (W.pos.mono fun x hx => pw x hx)
  rw [integral_congr_ae eq] at h
  have k1 : Integrable (fun x => ρ x * (s * x) ^ a - M * (ρ x * (s * x) ^ (-(1 - a)))) (dens φ) := ia.sub (im.const_mul M)
  have k2 : Integrable (fun x => ρ x * (s * x) - M * ρ x) (dens φ) := i1.sub (j0.const_mul M)
  rw [integral_sub k1 (k2.const_mul _), integral_sub ia (im.const_mul M), integral_const_mul, integral_const_mul,
    integral_sub i1 (j0.const_mul M), integral_const_mul, ea, em, e1] at h
  have R0 : 0 < ∫ x, ρ x ∂(dens φ) := by rw [hρ, ad_mt0]; exact T0
  have : (Mt (dens φ) a t - M * Mt (dens φ) (-(1 - a)) t) * ∫ x, ρ x ∂(dens φ) ≤ 0 := by linear_combination h
  have := nonpos_of_mul_nonpos_left this R0
  linarith

/-- the size-bias bound for the next tilted mean `V = M₂/M₁` -/
theorem ps_V {a b : ℝ} {φ : ℝ → ℝ} (hb : 0 < b) (hab : b < a) (hs : a + b < 1) (p : Pr a b φ) (t : ℝ) :
    let u := sl a (dens φ) t; let w := sl b (dens φ) t; let P := Pp a b (dens φ) t; let q := Qp a b (dens φ) t
    ∃ V, 0 < V ∧ V = exp t * Tm (dens φ) 4 (exp t) / Tm (dens φ) 3 (exp t) ∧
      V ≤ 2 + q * (V ^ a - 3 * (1 - w) * (Mt (dens φ) a t / Mt (dens φ) 1 t)) +
        P * (V ^ b - 3 * (1 - u) * (Mt (dens φ) b t / Mt (dens φ) 1 t)) ∧
      V ^ (-(1 - a)) ≤ Mt (dens φ) a t / Mt (dens φ) 1 t ∧ V ^ (-(1 - b)) ≤ Mt (dens φ) b t / Mt (dens φ) 1 t := by
  intro u w P q
  obtain ⟨A0, B0, T0, eP, eq, eu, ew, eh⟩ := ps_base hb hab hs p t
  have a0 : 0 < a := hb.trans hab
  have s0 := exp_pos t
  have W := p.wp
  have m : ∀ q, 1 ≤ q → q ≤ 3 → HasMom (dens φ) q := fun q => ad_mom hb hab hs W
  have i1 := m 1 le_rfl (by norm_num)
  set s := exp t with hsdef
  have ti : ∀ r : ℝ, 1 ≤ r → Integrable (fun x => x ^ r * exp (-(s * x))) (dens φ) := fun r h => ps_T_int W.pos i1 h s0
  have tp : ∀ r : ℝ, 1 ≤ r → 0 < Tm (dens φ) r s := fun r h => by
    refine ra_int_pos W (ti r h) fun x hx => mul_pos (rpow_pos_of_pos hx _) (exp_pos _)
  set T3 := Tm (dens φ) 3 s with hT3
  have T30 : 0 < T3 := tp 3 (by norm_num)
  have T40 : 0 < Tm (dens φ) 4 s := tp 4 (by norm_num)
  set V := s * Tm (dens φ) 4 s / T3 with hV
  have V0 : 0 < V := div_pos (mul_pos s0 T40) T30
  set ρ : ℝ → ℝ := fun x => x ^ (3:ℝ) * exp (-(s * x)) with hρ
  have ρ0 : Integrable ρ (dens φ) := ti 3 (by norm_num)
  have eρ : ∫ x, ρ x ∂(dens φ) = T3 := rfl
  have mm : ∀ j : ℝ, -2 ≤ j → Integrable (fun x => ρ x * (s * x) ^ j) (dens φ) ∧
      ∫ x, ρ x * (s * x) ^ j ∂(dens φ) = s ^ j * Tm (dens φ) (3 + j) s := by
    intro j h
    have e : (fun x => s ^ j * (x ^ (3 + j) * exp (-(s * x)))) =ᵐ[dens φ] fun x => ρ x * (s * x) ^ j :=
      W.pos.mono fun x hx => by simp only [hρ, mul_rpow s0.le hx.le, rpow_add hx]; ring
    refine ⟨((ti (3 + j) (by linarith)).const_mul _).congr e, ?_⟩
    rw [← integral_congr_ae e, integral_const_mul]; rfl
  obtain ⟨j1, e1⟩ := mm 1 (by norm_num)
  simp only [rpow_one] at j1 e1
  rw [show (3:ℝ) + 1 = 4 by norm_num] at e1
  have mean : ∫ x, ρ x * (s * x) ∂(dens φ) = V * ∫ x, ρ x ∂(dens φ) := by
    rw [e1, eρ, hV]; field_simp
  have pw : ∀ x, 0 < x → 0 ≤ ρ x ∧ 0 < s * x := fun x hx =>
    ⟨mul_nonneg (rpow_nonneg hx.le _) (exp_pos _).le, mul_pos s0 hx⟩
  have up : ∀ r : ℝ, 0 ≤ r → r ≤ 1 → s ^ r * Tm (dens φ) (3 + r) s ≤ V ^ r * T3 := by
    intro r r0 r1
    obtain ⟨jr, er⟩ := mm r (by linarith)
    have := ad_jen_le W.pos (ρ := ρ) (f := fun x => s * x) (r := r) ρ0 j1 jr pw V0 mean r0 r1
    rwa [er, eρ] at this
  have dn : ∀ r : ℝ, -2 ≤ r → r ≤ 0 → V ^ r * T3 ≤ s ^ r * Tm (dens φ) (3 + r) s := by
    intro r r2 r0
    obtain ⟨jr, er⟩ := mm r r2
    have := ad_jen_ge W.pos (ρ := ρ) (f := fun x => s * x) (r := r) ρ0 j1 jr pw V0 mean r0
    rwa [er, eρ] at this
  have M1e : Mt (dens φ) 1 t = s * T3 / Tm (dens φ) 2 s := by
    rw [ps_Mj hb hab hs p t (j := 1) (by norm_num) le_rfl, rpow_one, show (2:ℝ) + 1 = 3 by norm_num]
  have Mr : ∀ j : ℝ, -1 ≤ j → j ≤ 1 → Mt (dens φ) j t / Mt (dens φ) 1 t = s ^ (j - 1) * Tm (dens φ) (2 + j) s / T3 := by
    intro j h1 h2
    rw [M1e, ps_Mj hb hab hs p t h1 h2, rpow_sub s0, rpow_one]
    rw [← hsdef]; field_simp
  have low : ∀ j : ℝ, -1 ≤ j → j ≤ 1 → V ^ (j - 1) ≤ Mt (dens φ) j t / Mt (dens φ) 1 t := by
    intro j h1 h2
    rw [Mr j h1 h2, le_div_iff₀ T30, show 2 + j = 3 + (j - 1) by ring]
    exact dn (j - 1) (by linarith) (by linarith)
  refine ⟨V, V0, rfl, ?_, ?_, ?_⟩
  · have e3 := ps_prod3 hb hab hs W s0
    have ua := up a a0.le (by linarith)
    have ub := up b hb.le (by linarith)
    have Sa := rpow_pos_of_pos s0 a
    have Sb := rpow_pos_of_pos s0 b
    have eq' : q = Tr (dens φ) b s / s ^ a := eq
    have eP' : P = Tr (dens φ) a s / s ^ b := eP
    have ew' : s * Tm (dens φ) (1 + b) s = (1 - w) * Tr (dens φ) b s := ew
    have eu' : s * Tm (dens φ) (1 + a) s = (1 - u) * Tr (dens φ) a s := eu
    have main : V = 2 + q * (s ^ a * Tm (dens φ) (3 + a) s / T3 - 3 * (1 - w) * (s ^ (a - 1) * Tm (dens φ) (2 + a) s / T3))
        + P * (s ^ b * Tm (dens φ) (3 + b) s / T3 - 3 * (1 - u) * (s ^ (b - 1) * Tm (dens φ) (2 + b) s / T3)) := by
      have tb : Tm (dens φ) (1 + b) s = (1 - w) * Tr (dens φ) b s / s := by rw [← ew']; field_simp
      have ta : Tm (dens φ) (1 + a) s = (1 - u) * Tr (dens φ) a s / s := by rw [← eu']; field_simp
      rw [eq', eP', hV, rpow_sub s0, rpow_sub s0, rpow_one, e3, ← hT3, ta, tb]
      field_simp
      ring
    have ra : s ^ a * Tm (dens φ) (3 + a) s / T3 ≤ V ^ a := (div_le_iff₀ T30).2 ua
    have rb : s ^ b * Tm (dens φ) (3 + b) s / T3 ≤ V ^ b := (div_le_iff₀ T30).2 ub
    have q0 : 0 ≤ q := (adm hb hab hs p t).Q0.le
    have P0 : 0 ≤ P := (adm hb hab hs p t).P0.le
    rw [Mr a (by linarith) (by linarith), Mr b (by linarith) (by linarith)]
    refine main.trans_le (add_le_add (add_le_add le_rfl ?_) ?_) <;>
      exact mul_le_mul_of_nonneg_left (sub_le_sub_right (by assumption) _) (by assumption)
  · have := low a (by linarith) (by linarith)
    rwa [show a - 1 = -(1 - a) by ring] at this
  · have := low b (by linarith) (by linarith)
    rwa [show b - 1 = -(1 - b) by ring] at this
end
end Smol1
