import Pos.Region
import Pos.Input
import Pos.Prim
/-! PRIMITIVE-LEMMA for a pair of profiles, and the pair form of the future-only test. -/
open MeasureTheory Set Filter Topology Real Bio.smoluchowski_self_similar_uniqueness
open scoped ENNReal
namespace Smol1
noncomputable section

/-! ### dilation of a density -/
lemma pair_sub {κ : ℝ} (κ0 : 0 < κ) {F : ℝ → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ x in Ioi (0:ℝ), F x = ENNReal.ofReal κ * ∫⁻ y in Ioi (0:ℝ), F (κ * y) := by
  rw [← lintegral_indicator measurableSet_Ioi, ← lintegral_indicator measurableSet_Ioi]
  have e : (Ioi (0:ℝ)).indicator (fun y => F (κ * y)) = fun y => (Ioi (0:ℝ)).indicator F (κ * y) := by
    funext y
    by_cases h : 0 < y
    · rw [indicator_of_mem (s := Ioi (0:ℝ)) h, indicator_of_mem (s := Ioi (0:ℝ)) (mul_pos κ0 h)]
    · rw [indicator_of_notMem (s := Ioi (0:ℝ)) h, indicator_of_notMem]
      exact fun h' => h (pos_of_mul_pos_right h' κ0.le)
  rw [e, ← lintegral_map (hF.indicator measurableSet_Ioi) (measurable_const_mul κ), Real.map_volume_mul_left κ0.ne',
    lintegral_smul_measure, smul_eq_mul, abs_of_pos (inv_pos.2 κ0), ← mul_assoc, ← ENNReal.ofReal_mul κ0.le,
    mul_inv_cancel₀ κ0.ne', ENNReal.ofReal_one, one_mul]

lemma pair_dil_dens {a b κ : ℝ} (κ0 : 0 < κ) {φ : ℝ → ℝ} (m : Measurable φ) :
    dil a b κ (dens φ) = dens (fun x => κ ^ (a + b + 1) * φ (κ * x)) := by
  refine Measure.ext fun s hs => ?_
  have md : Measurable fun x : ℝ => x / κ := measurable_id.div_const κ
  unfold dil dens
  rw [Measure.smul_apply, Measure.map_apply md hs, withDensity_apply _ (md hs), withDensity_apply _ hs, smul_eq_mul,
    ← lintegral_indicator (md hs), ← lintegral_indicator hs, pair_sub κ0 (m.ennreal_ofReal.indicator (md hs)),
    ← mul_assoc, ← ENNReal.ofReal_mul (rpow_nonneg κ0.le _), ← rpow_add_one κ0.ne',
    ← lintegral_const_mul]
  · refine lintegral_congr fun y => ?_
    by_cases h : y ∈ s
    · have h' : κ * y ∈ (fun x => x / κ) ⁻¹' s := by
        change κ * y / κ ∈ s
        rwa [mul_div_cancel_left₀ _ κ0.ne']
      rw [indicator_of_mem h', indicator_of_mem h, ← ENNReal.ofReal_mul (rpow_nonneg κ0.le _)]
    · have h' : κ * y ∉ (fun x => x / κ) ⁻¹' s := fun hh => by
        change κ * y / κ ∈ s at hh
        rw [mul_div_cancel_left₀ _ κ0.ne'] at hh
        exact h hh
      rw [indicator_of_notMem h', indicator_of_notMem h, mul_zero]
  · exact ((m.ennreal_ofReal.indicator (md hs)).comp (measurable_const_mul κ))

lemma pair_emb {κ : ℝ} (κ0 : 0 < κ) : MeasurableEmbedding (fun x : ℝ => x / κ) := by
  simp only [div_eq_mul_inv]
  exact (Homeomorph.mulRight₀ κ⁻¹ (inv_ne_zero κ0.ne')).measurableEmbedding

lemma pair_Tr_dil {a b κ j s : ℝ} (κ0 : 0 < κ) {ν : Measure ℝ} (pos : ∀ᵐ x ∂ν, 0 < x) :
    Tr (dil a b κ ν) j s = κ ^ (a + b - j) * Tr ν j (s / κ) := by
  unfold Tr dil
  rw [integral_smul_measure, (pair_emb κ0).integral_map,
    ENNReal.toReal_ofReal (rpow_pos_of_pos κ0 _).le, smul_eq_mul, rpow_sub κ0, div_eq_mul_inv, mul_assoc,
    ← integral_const_mul (κ ^ j)⁻¹]
  congr 1
  refine integral_congr_ae (pos.mono fun x hx => ?_)
  simp only [div_rpow hx.le κ0.le]
  rw [show s * (x / κ) = s / κ * x by ring]; ring

lemma pair_Td_dil {a b κ j s : ℝ} (κ0 : 0 < κ) {ν : Measure ℝ} (pos : ∀ᵐ x ∂ν, 0 < x) :
    Td (dil a b κ ν) j s = κ ^ (a + b - j) / κ * Td ν j (s / κ) := by
  unfold Td dil
  rw [integral_smul_measure, (pair_emb κ0).integral_map,
    ENNReal.toReal_ofReal (rpow_pos_of_pos κ0 _).le, smul_eq_mul, rpow_sub κ0, div_div, div_eq_mul_inv, mul_assoc,
    ← integral_const_mul (κ ^ j * κ)⁻¹]
  congr 1
  refine integral_congr_ae (pos.mono fun x hx => ?_)
  have e : κ ^ (1 + j) = κ ^ j * κ := by rw [add_comm, rpow_add_one κ0.ne']
  simp only [div_rpow hx.le κ0.le, e]
  rw [show s * (x / κ) = s / κ * x by ring]; ring

/-- every density profile is a translate, in log time, of a unit-mass one -/
lemma pair_to_pr {a b : ℝ} (hs : a + b < 1) {φ : ℝ → ℝ} (m : Measurable φ) (nn : ∀ x, 0 ≤ φ x) (P : WP a b (dens φ)) :
    ∃ (ψ : ℝ → ℝ) (c : ℝ), Pr a b ψ ∧ ∀ t, Pp a b (dens φ) t = Pp a b (dens ψ) (t + c) ∧
      Qp a b (dens φ) t = Qp a b (dens ψ) (t + c) ∧ sl a (dens φ) t = sl a (dens ψ) (t + c) ∧
      sl b (dens φ) t = sl b (dens ψ) (t + c) := by
  have i1 : Integrable (fun x => x) (dens φ) := by simpa only [HasMom, rpow_one] using P.i1
  have M0 : 0 < Mom (dens φ) 1 := by
    unfold Mom
    simp only [rpow_one]
    rw [integral_pos_iff_support_of_nonneg_ae (P.pos.mono fun x hx => hx.le) i1]
    refine pos_iff_ne_zero.2 fun h => P.ne (Measure.measure_univ_eq_zero.1 ?_)
    refine measure_mono_null (fun x _ => ?_) (measure_union_null h (ae_iff.1 P.pos))
    by_cases hx : 0 < x
    · exact Or.inl hx.ne'
    · exact Or.inr hx
  set κ := Mom (dens φ) 1 ^ (1 - a - b)⁻¹ with hκ
  have κ0 : 0 < κ := rpow_pos_of_pos M0 _
  set c := log κ with hc
  set ψ : ℝ → ℝ := fun x => κ ^ (a + b + 1) * φ (κ * x) with hψ
  have e : dil a b κ (dens φ) = dens ψ := pair_dil_dens κ0 m
  have mass : Mom (dens ψ) 1 = 1 := by
    rw [← e, dil_mom κ0 P, show a + b - 1 = -(1 - a - b) by ring, rpow_neg κ0.le, hκ,
      rpow_inv_rpow M0.le (by linarith), inv_mul_cancel₀ M0.ne']
  refine ⟨ψ, c, ⟨by fun_prop, fun x => mul_nonneg (rpow_nonneg κ0.le _) (nn _), e ▸ dil_wp κ0 P, mass⟩, fun t => ?_⟩
  have ex : exp (t + c) / κ = exp t := by rw [exp_add, hc, exp_log κ0, mul_div_cancel_right₀ _ κ0.ne']
  have k : ∀ i j : ℝ, i + j = a + b → exp (-(i * (t + c))) * κ ^ (a + b - j) = exp (-(i * t)) := fun i j h => by
    rw [rpow_def_of_pos κ0, ← hc, ← exp_add, ← h]; congr 1; ring
  have P1 : Pp a b (dens φ) t = Pp a b (dens ψ) (t + c) := by
    unfold Pp; rw [← e, pair_Tr_dil κ0 P.pos, ex, ← mul_assoc, k b a (by ring)]
  have Q1 : Qp a b (dens φ) t = Qp a b (dens ψ) (t + c) := by
    unfold Qp; rw [← e, pair_Tr_dil κ0 P.pos, ex, ← mul_assoc, k a b rfl]
  have S : ∀ j, sl j (dens φ) t = sl j (dens ψ) (t + c) := fun j => by
    unfold sl
    rw [← e, pair_Tr_dil κ0 P.pos, pair_Td_dil κ0 P.pos, ex]
    have h : exp (t + c) = exp t * κ := by rw [exp_add, hc, exp_log κ0]
    have := (rpow_pos_of_pos κ0 (a + b - j)).ne'
    have := κ0.ne'
    rw [h]
    congr 1
    field_simp
  exact ⟨P1, Q1, S a, S b⟩

/-! ### what the scalar part knows about one profile -/
structure Fc (a b P Q u w : ℝ) : Prop where
  P0 : 0 < P
  P1 : P ≤ 1
  Q0 : 0 < Q
  Q4 : Q ≤ ((4:ℝ) ^ a)⁻¹
  w0 : 0 < w
  wu : w ≤ u
  u1 : u < 1
  Pw : P * 2 ^ b ≤ w ^ (1 - b)
  Qw : Q * w ≤ ((4:ℝ) ^ (a - b))⁻¹ * P
  ch : (1 - a) / ((1 - b) * Real.Gamma (2 - (a - b))) * (1 + (a - b)) * (2 - a) ^ (-((a - b) / (1 - a))) *
      (4 ^ a * Q) ^ ((a - b) / (1 - a)) * Q ≤ P

lemma pair_Fc_pr {a b : ℝ} (hb : 0 < b) (hab : b < a) (ha : a ≤ 1 / 2) (hs : a + b < 1) {φ : ℝ → ℝ} (p : Pr a b φ)
    (t : ℝ) : Fc a b (Pp a b (dens φ) t) (Qp a b (dens φ) t) (sl a (dens φ) t) (sl b (dens φ) t) := by
  have a0 : 0 < a := hb.trans hab
  have m0 : 0 < 1 - b := by linarith
  have h4 : (0:ℝ) < 4 ^ a := by positivity
  have Q4 : ∀ s, Qp a b (dens φ) s ≤ 1 / (4:ℝ) ^ a := fun s => by
    have h : (4:ℝ) ^ a ≤ 2 := by
      refine (rpow_le_rpow_of_exponent_le (show (1:ℝ) ≤ 4 by norm_num) ha).trans_eq ?_
      rw [← sqrt_eq_rpow, show (4:ℝ) = 2 ^ 2 by norm_num, sqrt_sq (by norm_num : (0:ℝ) ≤ 2)]
    have := (adm hb hab hs p s).Q2
    rwa [min_eq_left h] at this
  have A := adm hb hab hs p t
  have ch := (chord hb hab hs p h4 Q4 t).1
  set P := Pp a b (dens φ) t
  set Q := Qp a b (dens φ) t
  set u := sl a (dens φ) t
  set w := sl b (dens φ) t
  have P1 : P ≤ 1 := by
    by_contra h
    have h' := not_le.1 h
    have : (1:ℝ) ≤ (2 * P) ^ (b / (1 - b)) := Real.one_le_rpow (by linarith) (div_nonneg hb.le m0.le)
    have := (le_mul_of_one_le_right A.P0.le this).trans A.Pw
    linarith [A.wu, A.u1]
  have Q4' : Q ≤ ((4:ℝ) ^ a)⁻¹ := by rw [inv_eq_one_div]; exact Q4 t
  refine ⟨A.P0, P1, A.Q0, Q4', A.w0, A.wu, A.u1, ?_, ?_, (le_div_iff₀ A.Q0).1 ch⟩
  · have h := rpow_le_rpow (mul_nonneg A.P0.le (rpow_nonneg (by linarith [A.P0]) _)) A.Pw m0.le
    refine le_trans (le_of_eq ?_) h
    rw [mul_rpow A.P0.le (rpow_nonneg (by linarith [A.P0]) _), ← rpow_mul (by linarith [A.P0]),
      div_mul_cancel₀ _ m0.ne', mul_rpow zero_le_two A.P0.le, mul_left_comm, ← rpow_add A.P0, sub_add_cancel,
      rpow_one, mul_comm]
  · have u0 : 0 ≤ u := A.w0.le.trans A.wu
    have h1 : w ≤ P * (Q ^ (b / a))⁻¹ := by
      refine A.wP.trans (mul_le_mul_of_nonneg_left ?_ A.P0.le)
      rw [div_rpow u0 A.Q0.le, div_eq_mul_inv]
      exact mul_le_of_le_one_left (inv_nonneg.2 (rpow_nonneg A.Q0.le _))
        (rpow_le_one u0 A.u1.le (div_nonneg hb.le a0.le))
    have e : Q * (Q ^ (b / a))⁻¹ = Q ^ ((a - b) / a) := by
      rw [← rpow_neg A.Q0.le, mul_comm, ← rpow_add_one A.Q0.ne']; congr 1; field_simp; ring
    have h2 : Q ^ ((a - b) / a) ≤ ((4:ℝ) ^ (a - b))⁻¹ := by
      refine (rpow_le_rpow A.Q0.le Q4' (div_nonneg (by linarith) a0.le)).trans_eq ?_
      rw [inv_rpow h4.le, ← rpow_mul (by norm_num), mul_div_cancel₀ _ a0.ne']
    refine (mul_le_mul_of_nonneg_left h1 A.Q0.le).trans ?_
    rw [mul_left_comm, e, mul_comm]
    exact mul_le_mul_of_nonneg_right h2 A.P0.le

lemma pair_Fc {a b : ℝ} (hb : 0 < b) (hab : b < a) (ha : a ≤ 1 / 2) (hs : a + b < 1) {φ : ℝ → ℝ} (m : Measurable φ)
    (nn : ∀ x, 0 ≤ φ x) (W : WP a b (dens φ)) (t : ℝ) :
    Fc a b (Pp a b (dens φ) t) (Qp a b (dens φ) t) (sl a (dens φ) t) (sl b (dens φ) t) ∧
    HasDerivAt (Pp a b (dens φ)) (Pp a b (dens φ) t * (1 - sl a (dens φ) t - b)) t ∧
    HasDerivAt (Qp a b (dens φ)) (Qp a b (dens φ) t * (1 - a - sl b (dens φ) t)) t := by
  obtain ⟨ψ, c, p, h⟩ := pair_to_pr hs m nn W
  obtain ⟨e1, e2, e3, e4⟩ := h t
  have d := PQ_deriv hb hab hs p (t + c)
  refine ⟨?_, ?_, ?_⟩
  · rw [e1, e2, e3, e4]; exact pair_Fc_pr hb hab ha hs p _
  · rw [e1, e3, show Pp a b (dens φ) = fun s => Pp a b (dens ψ) (s + c) from funext fun s => (h s).1]
    exact d.1.comp_add_const t c
  · rw [e2, e4, show Qp a b (dens φ) = fun s => Qp a b (dens ψ) (s + c) from funext fun s => (h s).2.1]
    exact d.2.1.comp_add_const t c

/-- `w̄ ≤ ū` for the mean of two profiles -/
lemma pair_slope {a b : ℝ} (hb : 0 < b) (hab : b < a) (hs : a + b < 1) {φ ψ : ℝ → ℝ} (W1 : WP a b (dens φ))
    (W2 : WP a b (dens ψ)) (t : ℝ) :
    (Qp a b (dens φ) t * sl b (dens φ) t + Qp a b (dens ψ) t * sl b (dens ψ) t) / (Qp a b (dens φ) t + Qp a b (dens ψ) t)
    ≤ (Pp a b (dens φ) t * sl a (dens φ) t + Pp a b (dens ψ) t * sl a (dens ψ) t) / (Pp a b (dens φ) t + Pp a b (dens ψ) t) := by
  have := W1.sfin; have := W2.sfin
  have s0 := exp_pos t
  have mom : ∀ j, j = a ∨ j = b → ∀ ν, WP a b ν → HasMom ν (1 + j) := fun j h ν P => by
    rcases h with h | h <;> subst h <;> exact moments_pos hb hab.le hs P (by linarith) (by linarith)
  have key : ∀ ν, WP a b ν → ∀ j, j = a ∨ j = b → sl j ν t * Tr ν j (exp t) = Ej ν j (exp t) ∧ 0 < Tr ν j (exp t) := by
    intro ν P j h
    have tp : 0 < Tr ν j (exp t) := ra_tr_pos P s0 (mom j h ν P)
    refine ⟨?_, tp⟩
    rw [(Ej_int P.pos s0 (mom j h ν P)).2, ad_sl]
    field_simp
  obtain ⟨k1a, t1a⟩ := key _ W1 a (Or.inl rfl)
  obtain ⟨k1b, t1b⟩ := key _ W1 b (Or.inr rfl)
  obtain ⟨k2a, t2a⟩ := key _ W2 a (Or.inl rfl)
  obtain ⟨k2b, t2b⟩ := key _ W2 b (Or.inr rfl)
  have main : (Ej (dens φ) b (exp t) + Ej (dens ψ) b (exp t)) * (Tr (dens φ) a (exp t) + Tr (dens ψ) a (exp t))
      ≤ (Ej (dens φ) a (exp t) + Ej (dens ψ) a (exp t)) * (Tr (dens φ) b (exp t) + Tr (dens ψ) b (exp t)) := by
    set ν := dens φ + dens ψ with hν
    have pos : ∀ᵐ x ∂ν, 0 < x := ae_add_measure_iff.2 ⟨W1.pos, W2.pos⟩
    have hm : ∀ j, j = a ∨ j = b → HasMom ν (1 + j) := fun j h =>
      integrable_add_measure.2 ⟨mom j h _ W1, mom j h _ W2⟩
    have T : ∀ j, j = a ∨ j = b → Tr ν j (exp t) = Tr (dens φ) j (exp t) + Tr (dens ψ) j (exp t) := fun j h =>
      integral_add_measure (Tr_int W1.pos s0 (mom j h _ W1)) (Tr_int W2.pos s0 (mom j h _ W2))
    have E : ∀ j, j = a ∨ j = b → Ej ν j (exp t) = Ej (dens φ) j (exp t) + Ej (dens ψ) j (exp t) := fun j h =>
      integral_add_measure (Ej_int W1.pos s0 (mom j h _ W1)).1 (Ej_int W2.pos s0 (mom j h _ W2)).1
    have i := hm b (Or.inr rfl)
    have j := hm a (Or.inl rfl)
    have h := cheb (ν := ν) pos (f := fun x => -(ed (exp t * x) * x ^ a))
      (w := fun x => k0 (exp t * x) * x ^ b) (a := fun x => k0 (exp t * x) * x ^ a)
      (b := fun x => -(ed (exp t * x) * x ^ b)) (u := fun x => x ^ (a - b)) (v := fun x => -(ed (exp t * x) / k0 (exp t * x)))
      (Ej_int pos s0 j).1.neg (Tr_int pos s0 i) (Tr_int pos s0 j) (Ej_int pos s0 i).1.neg
      (fun x hx => by
        have k := ad_k0_pos (mul_pos s0 hx)
        have e1 : x ^ a = x ^ b * x ^ (a - b) := by rw [← rpow_add hx]; ring_nf
        refine ⟨by positivity, by rw [e1]; ring, by field_simp, by rw [e1]; field_simp⟩)
      (fun x y hx hxy => by
        refine ⟨rpow_le_rpow hx.le hxy (by linarith), neg_le_neg ?_⟩
        have m := mul_le_mul_of_nonneg_left hxy s0.le
        rw [div_le_div_iff₀ (ad_k0_pos (mul_pos s0 hx)) (ad_k0_pos (mul_pos s0 (hx.trans_le hxy)))]
        exact ad_kap (mul_pos s0 hx) m)
    rw [integral_neg, integral_neg] at h
    change -Ej ν a (exp t) * Tr ν b (exp t) ≤ Tr ν a (exp t) * -Ej ν b (exp t) at h
    rw [E a (Or.inl rfl), E b (Or.inr rfl), T a (Or.inl rfl), T b (Or.inr rfl)] at h
    linarith
  have nb : ∀ ν : Measure ℝ, Qp a b ν t = exp (-(a * t)) * Tr ν b (exp t) := fun _ => rfl
  have na : ∀ ν : Measure ℝ, Pp a b ν t = exp (-(b * t)) * Tr ν a (exp t) := fun _ => rfl
  simp only [na, nb]
  rw [show exp (-(a * t)) * Tr (dens φ) b (exp t) * sl b (dens φ) t + exp (-(a * t)) * Tr (dens ψ) b (exp t) * sl b (dens ψ) t
      = exp (-(a * t)) * (Ej (dens φ) b (exp t) + Ej (dens ψ) b (exp t)) by rw [← k1b, ← k2b]; ring,
    show exp (-(b * t)) * Tr (dens φ) a (exp t) * sl a (dens φ) t + exp (-(b * t)) * Tr (dens ψ) a (exp t) * sl a (dens ψ) t
      = exp (-(b * t)) * (Ej (dens φ) a (exp t) + Ej (dens ψ) a (exp t)) by rw [← k1a, ← k2a]; ring,
    ← mul_add, ← mul_add, mul_div_mul_left _ _ (exp_pos _).ne', mul_div_mul_left _ _ (exp_pos _).ne',
    div_le_div_iff₀ (add_pos t1b t2b) (add_pos t1a t2a)]
  exact main

/-! ### PRIMITIVE-LEMMA 1 for a pair -/
lemma pair_side {a b : ℝ} (hb : 0 < b) (hab : b < a) (ha : a ≤ 1 / 2) (hs : a + b < 1) {φ : ℝ → ℝ} (m : Measurable φ)
    (nn : ∀ x, 0 ≤ φ x) (W : WP a b (dens φ)) :
    (∀ q : ℝ, 1 ≤ q → q ≤ 3 → IntegrableOn (fun x => x ^ q * φ x) (Ioi 0)) ∧
    (∀ j t, Ex 0 j φ t = exp (-t) * Tr (dens φ) j (exp t)) ∧
    (∀ t, Tx (1 - b) φ t = exp ((1 - b) * t) * ((exp (-t) * Tr (dens φ) a (exp t)) * (exp (-t) * Tr (dens φ) b (exp t)))) ∧
    ∃ C, Gd (1 - b) (1 - a) C (Tx (1 - b) φ) := by
  have a0 : 0 < a := hb.trans hab
  set ν := dens φ with hν
  have nnae : ∀ᵐ x ∂(volume.restrict (Ioi (0:ℝ))), 0 ≤ φ x := .of_forall nn
  have dv : ∀ f : ℝ → ℝ, ∫ x, f x ∂ν = ∫ x in Ioi 0, φ x * f x := fun f => (int_wd m nnae f).1
  have hm : ∀ q : ℝ, 1 ≤ q → q ≤ 3 → HasMom ν q := fun q h1 h2 => moments_pos hb hab.le hs W h1 h2
  have iφ : ∀ q : ℝ, 1 ≤ q → q ≤ 3 → IntegrableOn (fun x => x ^ q * φ x) (Ioi 0) := fun q h1 h2 =>
    ((int_wd m nnae _).2.1 (hm q h1 h2)).congr (.of_forall fun x => mul_comm _ _)
  have qT : ∀ j t, Ex 0 j φ t = exp (-t) * Tr ν j (exp t) := fun j t => by
    simp only [Ex, Tr]
    rw [zero_mul, exp_zero, one_mul, dv, ← integral_const_mul]
    refine integral_congr_ae (.of_forall fun x => ?_)
    simp only [exp_neg]; ring
  have Txφ : ∀ t, Tx (1 - b) φ t = exp ((1 - b) * t) * ((exp (-t) * Tr ν a (exp t)) * (exp (-t) * Tr ν b (exp t))) := fun t => by
    have h := transform_eq W (hm (1 + a) (by linarith) (by linarith)) (hm (1 + b) (by linarith) (by linarith)) (exp_pos t)
    have E : Ef ν (exp t) = ∫ x in Ioi 0, (1 - (1 + exp t * x) * exp (-(exp t * x))) * φ x := by
      rw [Ef, dv]; simp only [mul_comm]
    unfold Tx
    rw [← E, h]
    have k : exp ((1 - b - 2) * t) = exp ((1 - b) * t) * (exp (-t) * exp (-t)) := by rw [← exp_add, ← exp_add]; congr 1; ring
    rw [k]; ring
  refine ⟨iφ, qT, Txφ, max (∫ x in Ioi 0, |x ^ (2:ℝ) * φ x|) 1, ?_⟩
  have h2b : IntegrableOn (fun x => x ^ (2:ℝ) * φ x) (Ioi 0) := iφ 2 (by norm_num) (by norm_num)
  have c : Continuous (Tx (1 - b) φ) := by
    rw [Tx_Sm]
    exact Sm_cont (C := 1) (iφ _ (by linarith) (by linarith)) (Uf_cont _) fun z => Uf_gd.bdd (by linarith) (by linarith) z
  refine Gd.ofle c (fun t => Tx_left h2b t) fun t => ?_
  have F := (pair_Fc hb hab ha hs m nn W t).1
  have k : Tx (1 - b) φ t = Pp a b ν t * Qp a b ν t * exp (-((1 - a) * t)) := by
    have e1 : exp ((1 - b) * t) * (exp (-t) * exp (-t)) = exp (-(b * t)) * exp (-(a * t)) * exp (-((1 - a) * t)) := by
      simp only [← exp_add]; congr 1; ring
    rw [Txφ]; simp only [Pp, Qp]
    linear_combination (Tr ν a (exp t) * Tr ν b (exp t)) * e1
  have h4 : ((4:ℝ) ^ a)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_rpow (by norm_num) a0.le)
  rw [abs_of_nonneg (by rw [k]; exact mul_nonneg (mul_nonneg F.P0.le F.Q0.le) (exp_pos _).le), k]
  refine mul_le_mul_of_nonneg_right ?_ (exp_pos _).le
  have h := mul_le_mul F.P1 (F.Q4.trans h4) F.Q0.le zero_le_one
  rw [one_mul] at h
  exact h

theorem prim_pair {a b : ℝ} {φ ψ : ℝ → ℝ} (hb : 0 < b) (hab : b < a) (ha : a ≤ 1 / 2) (hs : a + b < 1)
    (m1' : Measurable φ) (nn1 : ∀ x, 0 ≤ φ x) (W1 : WP a b (dens φ))
    (m2' : Measurable ψ) (nn2 : ∀ x, 0 ≤ ψ x) (W2 : WP a b (dens ψ))
    (mat : Mom (dens φ) (1 + b) = Mom (dens ψ) (1 + b)) (P Q : ℝ → ℝ)
    (hP : ∀ t, P t = (Pp a b (dens φ) t + Pp a b (dens ψ) t) / 2)
    (hQ : ∀ t, Q t = (Qp a b (dens φ) t + Qp a b (dens ψ) t) / 2) : ∃ (Y : ℝ → ℝ) (C : ℝ),
    (∀ t, |Y t| ≤ C * min (exp ((1 - b) * t)) (exp (-((1 - a) * t)))) ∧
    (∀ t, |PrimRHS a b P Q Y t| ≤ C * min (exp ((1 - b) * t)) (exp (-((1 - a) * t)))) ∧
    (∀ t, HasDerivAt Y (PrimRHS a b P Q Y t) t) ∧
    (Y = 0 → dens φ = dens ψ) := by
  have a0 : 0 < a := hb.trans hab
  have a1 : a < 1 := by linarith
  have b1 : b < 1 := by linarith
  have m1 : 0 < 1 - b := by linarith
  have n1 : 0 < 1 - a := by linarith
  obtain ⟨iφ, qφ, Bφ, C1, g1⟩ := pair_side hb hab ha hs m1' nn1 W1
  obtain ⟨iψ, qψ, Bψ, C2, g2⟩ := pair_side hb hab ha hs m2' nn2 W2
  set ξ : ℝ → ℝ := fun x => φ x - ψ x with hξ
  have mξ : Measurable ξ := m1'.sub m2'
  have iξ : ∀ q : ℝ, 1 ≤ q → q ≤ 3 → IntegrableOn (fun x => x ^ q * ξ x) (Ioi 0) := fun q h1 h2 =>
    ((iφ q h1 h2).sub (iψ q h1 h2)).congr (.of_forall fun x => by simp only [hξ, Pi.sub_apply]; ring)
  set T : ℝ → ℝ := fun t => Tx (1 - b) φ t - Tx (1 - b) ψ t with hT
  have cT : Continuous T := g1.c.sub g2.c
  have gT : Gd (1 - b) (1 - a) (C1 + C2) T := by
    rw [← max_self (C1 + C2)]
    refine Gd.ofle cT (fun t => ?_) fun t => ?_
    · rw [add_mul]; exact (abs_sub _ _).trans (add_le_add (g1.l t) (g2.l t))
    · rw [add_mul]; exact (abs_sub _ _).trans (add_le_add (g1.r t) (g2.r t))
  have iT := gT.int m1 n1
  have TV : T = Tx (1 - b) ξ := by
    funext t
    have i : ∀ f : ℝ → ℝ, Measurable f → IntegrableOn (fun x => x ^ (2:ℝ) * f x) (Ioi 0) →
        IntegrableOn (fun x => (1 - (1 + exp t * x) * exp (-(exp t * x))) * f x) (Ioi 0) := fun f mf i => by
      refine (i.norm.const_mul (exp t ^ 2)).mono' (Measurable.aestronglyMeasurable (by fun_prop))
        (ae_restrict_of_forall_mem measurableSet_Ioi fun x (hx : 0 < x) => ?_)
      have h := Jf_le (mul_pos (exp_pos t) hx).le
      have h0 := Jf_nn (mul_pos (exp_pos t) hx).le
      unfold Jf at h h0
      rw [norm_mul, norm_mul, norm_of_nonneg h0, rpow_two, norm_of_nonneg (sq_nonneg x), ← mul_assoc, ← mul_pow]
      exact mul_le_mul_of_nonneg_right h.2 (norm_nonneg _)
    simp only [hT, Tx]
    rw [← mul_sub, ← integral_sub (i φ m1' (iφ 2 (by norm_num) (by norm_num))) (i ψ m2' (iψ 2 (by norm_num) (by norm_num)))]
    congr 2
    funext x
    simp only [hξ]; ring
  have T0 : ∫ t, T t = 0 := by
    have U1 : Gd (1 - b) (2 - (1 - b)) 1 (Uf (1 - b)) := Uf_gd
    have iU := U1.int m1 (by linarith)
    have mz : ∫ x in Ioi 0, x ^ (1 + b) * ξ x = 0 := by
      have e : ∀ f : ℝ → ℝ, Measurable f → (∀ x, 0 ≤ f x) → Mom (dens f) (1 + b) = ∫ x in Ioi 0, x ^ (1 + b) * f x := by
        intro f mf f0
        refine ((int_wd mf (.of_forall f0) fun x => x ^ (1 + b)).1).trans ?_
        simp only [mul_comm]
      have h := mat
      rw [e φ m1' nn1, e ψ m2' nn2] at h
      have : ∫ x in Ioi 0, x ^ (1 + b) * ξ x = (∫ x in Ioi 0, x ^ (1 + b) * φ x) - ∫ x in Ioi 0, x ^ (1 + b) * ψ x := by
        rw [← integral_sub (iφ _ (by linarith) (by linarith)) (iψ _ (by linarith) (by linarith))]
        congr 1; funext x; simp only [hξ]; ring
      rw [this, h, sub_self]
    have i1 := iξ (1 + b) (by linarith) (by linarith)
    have e : Tx (1 - b) ξ = Sm (fun x => x ^ (1 + b) * ξ x) (Uf (1 - b)) := by
      rw [Tx_Sm, show (2:ℝ) - (1 - b) = 1 + b by ring]
    rw [TV, e, (Sm_line (by fun_prop) i1 (Uf_cont _) iU (Uf_nn _)).2, mz, mul_zero]
  set Y : ℝ → ℝ := Rf 0 T with hY
  have Ye : ∀ t, Y t = ∫ y in Ioi t, T y := fun t => by
    simp only [hY, Rf, zero_mul, neg_zero, exp_zero, one_mul]; exact int_shift T t
  have dY : ∀ t, HasDerivAt Y (-(T t)) t := fun t => by
    have e : Y = fun t => (∫ y in Ioi 0, T y) - ∫ y in (0:ℝ)..t, T y := by
      funext s
      rw [Ye, ← intervalIntegral.integral_interval_add_Ioi (a := 0) (b := s) iT.integrableOn iT.integrableOn]
      ring
    rw [e]
    exact (intervalIntegral.integral_hasDerivAt_right (cT.intervalIntegrable _ _)
      cT.aestronglyMeasurable.stronglyMeasurableAtFilter cT.continuousAt).const_sub _
  have CT0 := gT.C0
  set CT := C1 + C2 with hCT
  set CC := CT / (1 - b) + CT / (1 - a) + CT with hCC
  have c1 : 0 ≤ CT / (1 - b) := div_nonneg CT0 m1.le
  have c2 : 0 ≤ CT / (1 - a) := div_nonneg CT0 n1.le
  have CC0 : 0 ≤ CC := by linarith
  have both : ∀ x t : ℝ, x ≤ CC * exp ((1 - b) * t) → x ≤ CC * exp (-((1 - a) * t)) →
      x ≤ CC * min (exp ((1 - b) * t)) (exp (-((1 - a) * t))) := fun x t h1 h2 => by
    rw [mul_min_of_nonneg _ _ CC0]; exact le_min h1 h2
  have Yb : ∀ t, |Y t| ≤ CC * min (exp ((1 - b) * t)) (exp (-((1 - a) * t))) := fun t => by
    refine both _ t ?_ ?_
    · have s := intervalIntegral.integral_Iic_add_Ioi (b := t) iT.integrableOn iT.integrableOn
      rw [T0, ← Ye] at s
      rw [show Y t = -∫ y in Iic t, T y by linarith, abs_neg, ← Real.norm_eq_abs]
      refine (norm_integral_le_of_norm_le ((integrableOn_exp_mul_Iic m1 t).const_mul CT) (.of_forall fun y => gT.l y)).trans ?_
      rw [integral_const_mul, integral_exp_mul_Iic m1, ← mul_div_assoc, mul_div_right_comm]
      exact mul_le_mul_of_nonneg_right (by linarith) (exp_pos _).le
    · have n2 : -(1 - a) < 0 := by linarith
      rw [Ye, ← Real.norm_eq_abs]
      refine (norm_integral_le_of_norm_le ((integrableOn_exp_mul_Ioi n2 t).const_mul CT)
        (.of_forall fun y => by rw [neg_mul]; exact gT.r y)).trans ?_
      rw [integral_const_mul, integral_exp_mul_Ioi n2, neg_div_neg_eq, neg_mul, ← mul_div_assoc, mul_div_right_comm]
      exact mul_le_mul_of_nonneg_right (by linarith) (exp_pos _).le
  have Tb : ∀ t, |T t| ≤ CC * min (exp ((1 - b) * t)) (exp (-((1 - a) * t))) := fun t =>
    both _ t ((gT.l t).trans (mul_le_mul_of_nonneg_right (by linarith) (exp_pos _).le))
      ((gT.r t).trans (mul_le_mul_of_nonneg_right (by linarith) (exp_pos _).le))
  set E : ℝ → ℝ → ℝ := fun j t => Ex 0 j ξ t with hE
  have mom : ∀ j, j = a ∨ j = b → 0 < j ∧ j < 1 ∧ b ≤ j ∧ j ≤ a := fun j h => by
    rcases h with h | h <;> subst j
    · exact ⟨a0, a1, hab.le, le_rfl⟩
    · exact ⟨hb, b1, le_rfl, hab.le⟩
  have hrec : ∀ j, j = a ∨ j = b → ∀ t,
      Summable (fun k : ℕ => hc j (k + 1) * Rf (k + 1) (fun s => exp (-((j - b) * s)) * T s) t) ∧
      Real.Gamma (2 - j) * E j t = Cv j (fun s => exp (-((j - b) * s)) * T s) t := by
    intro j h t
    obtain ⟨j0, j1, bj, ja⟩ := mom j h
    have Vje : Tx (1 - j) ξ = fun s => exp (-((j - b) * s)) * T s := by
      funext s
      simp only [TV, Tx]
      rw [← mul_assoc, ← exp_add]; congr 2; ring
    have h := recovery j0 j1 mξ (iξ (1 + j) (by linarith) (by linarith)) t
    rw [Vje] at h
    exact ⟨h.1, h.2⟩
  have bT : ∀ t, |T t| ≤ CT := fun t => gT.bdd m1 n1 t
  have bY : ∀ t, |Y t| ≤ CC := fun t => by
    refine (Yb t).trans (mul_le_of_le_one_right CC0 ?_)
    rcases le_total t 0 with h | h
    · exact (min_le_left _ _).trans (exp_le_one_iff.2 (mul_nonpos_of_nonneg_of_nonpos m1.le h))
    · exact (min_le_right _ _).trans (exp_le_one_iff.2 (neg_nonpos.2 (mul_nonneg n1.le h)))
  have pR : ∀ r, 0 < r → ∀ t, Rf r T t = Y t - r * Rf r Y t := fun r r0 t => by
    have h := parts (σ := 1) cT bT bY dY r0 t
    simpa only [one_mul, Rf] using h
  have pL : ∀ r, 0 < r → ∀ t, Lf r T t = r * Lf r Y t - Y t := fun r r0 t => by
    have h := parts (σ := -1) cT bT bY dY r0 t
    simp only [neg_one_mul, ← sub_eq_add_neg] at h
    unfold Lf; linarith
  have br : ∀ j, j = a ∨ j = b → ∀ t,
      (1 - j ^ 2 - j) * Y t + j * (1 - (j - b)) * Lf (1 - (j - b)) Y t - (1 - j ^ 2) * (j - b) * Rf (j - b) Y t
        + ∑' i : ℕ, hc j (i + 1) * (Y t - (i + 1 + (j - b)) * Rf (i + 1 + (j - b)) Y t)
      = exp ((j - b) * t) * (Real.Gamma (2 - j) * E j t) := by
    intro j h t
    obtain ⟨j0, j1, bj, ja⟩ := mom j h
    set τ := j - b with hτ
    have τ0 : 0 ≤ τ := by rw [hτ]; linarith
    have r0 : 0 < 1 - τ := by rw [hτ]; linarith
    have eL : exp (τ * t) * Lf 1 (fun s => exp (-(τ * s)) * T s) t = Lf (1 - τ) T t := by
      unfold Lf
      rw [← integral_const_mul]
      refine integral_congr_ae (.of_forall fun y => ?_)
      have k : exp (τ * t) * (exp (-(1 * y)) * exp (-(τ * (t - y)))) = exp (-((1 - τ) * y)) := by
        rw [← exp_add, ← exp_add]; congr 1; ring
      simp only; rw [← k]; ring
    have eR : ∀ r, exp (τ * t) * Rf r (fun s => exp (-(τ * s)) * T s) t = Rf (r + τ) T t := fun r => by
      unfold Rf
      rw [← integral_const_mul]
      refine integral_congr_ae (.of_forall fun y => ?_)
      have k : exp (τ * t) * (exp (-(r * y)) * exp (-(τ * (t + y)))) = exp (-((r + τ) * y)) := by
        rw [← exp_add, ← exp_add]; congr 1; ring
      simp only; rw [← k]; ring
    have R0 : Rf τ T t = Y t - τ * Rf τ Y t := by
      rcases τ0.lt_or_eq with h0 | h0
      · exact pR τ h0 t
      · rw [← h0, zero_mul, sub_zero, hY]
    have ser : ∑' i : ℕ, hc j (i + 1) * (Y t - (i + 1 + τ) * Rf (i + 1 + τ) Y t)
        = exp (τ * t) * ∑' i : ℕ, hc j (i + 1) * Rf (i + 1) (fun s => exp (-(τ * s)) * T s) t := by
      rw [← tsum_mul_left]
      refine tsum_congr fun i => ?_
      rw [← pR _ (by positivity) t, ← eR]; ring
    have R00 := eR 0
    rw [zero_add, R0] at R00
    have L0 := eL.trans (pL _ r0 t)
    rw [ser, (hrec j h t).2]
    unfold Cv
    linear_combination (-j) * L0 - (1 - j ^ 2) * R00
  have Ee : ∀ j, j = a ∨ j = b → ∀ t,
      E j t = exp (-t) * Tr (dens φ) j (exp t) - exp (-t) * Tr (dens ψ) j (exp t) := by
    intro j h t
    obtain ⟨j0, j1, bj, ja⟩ := mom j h
    have i : ∀ f : ℝ → ℝ, Measurable f → IntegrableOn (fun x => x ^ (1 + j) * f x) (Ioi 0) →
        IntegrableOn (fun x => (1 - exp (-(exp t * x))) / exp t * x ^ j * f x) (Ioi 0) := fun f mf i => by
      refine i.norm.mono' (Measurable.aestronglyMeasurable (by fun_prop))
        (ae_restrict_of_forall_mem measurableSet_Ioi fun x (hx : 0 < x) => ?_)
      have s0 := exp_pos t
      have k0' : 0 ≤ 1 - exp (-(exp t * x)) := sub_nonneg.2 (exp_le_one_iff.2 (neg_nonpos.2 (mul_pos s0 hx).le))
      have k1' : (1 - exp (-(exp t * x))) / exp t ≤ x := by
        rw [div_le_iff₀ s0]; linarith [add_one_le_exp (-(exp t * x))]
      rw [norm_mul, norm_mul, norm_mul, norm_of_nonneg (div_nonneg k0' s0.le), norm_of_nonneg (rpow_nonneg hx.le _),
        norm_of_nonneg (rpow_nonneg hx.le _), add_comm 1 j, rpow_add_one hx.ne', mul_comm (x ^ j) x]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right k1' (rpow_nonneg hx.le _)) (norm_nonneg _)
    rw [← qφ, ← qψ]
    simp only [hE, Ex]
    rw [← mul_sub, ← integral_sub (i φ m1' (iφ _ (by linarith) (by linarith))) (i ψ m2' (iψ _ (by linarith) (by linarith)))]
    congr 2
    funext x
    simp only [hξ]; ring
  have prod : ∀ t, Q t * (exp ((a - b) * t) * E a t) + P t * E b t = T t := fun t => by
    have e1 : exp (-(a * t)) * exp ((a - b) * t) = exp ((1 - b) * t) * exp (-t) := by
      simp only [← exp_add]; congr 1; ring
    have e2 : exp (-(b * t)) = exp ((1 - b) * t) * exp (-t) := by
      rw [← exp_add]; congr 1; ring
    simp only [hT, Bφ, Bψ, hP, hQ, Pp, Qp, Ee a (Or.inl rfl), Ee b (Or.inr rfl), e2]
    linear_combination ((Tr (dens φ) b (exp t) + Tr (dens ψ) b (exp t)) / 2 *
      (exp (-t) * Tr (dens φ) a (exp t) - exp (-t) * Tr (dens ψ) a (exp t))) * e1
  have G : ∀ j, j = a ∨ j = b → Real.Gamma (2 - j) ≠ 0 := fun j h =>
    (Real.Gamma_pos_of_pos (by linarith [(mom j h).2.1])).ne'
  have prim : ∀ t, PrimRHS a b P Q Y t = -(T t) := fun t => by
    have ha := br a (Or.inl rfl) t
    have hb' := br b (Or.inr rfl) t
    simp only [sub_self, sub_zero, add_zero, mul_one, mul_zero, zero_mul] at hb'
    unfold PrimRHS
    rw [ha, hb', ← prod t]
    have i1 : (Real.Gamma (2 - a))⁻¹ * Real.Gamma (2 - a) = 1 := inv_mul_cancel₀ (G a (Or.inl rfl))
    have i2 : (Real.Gamma (2 - b))⁻¹ * Real.Gamma (2 - b) = 1 := inv_mul_cancel₀ (G b (Or.inr rfl))
    try rw [exp_zero]
    linear_combination (-(Q t * exp ((a - b) * t) * E a t)) * i1 + (-(P t * E b t)) * i2
  refine ⟨Y, CC, Yb, fun t => ?_, fun t => ?_, fun Y0 => ?_⟩
  · rw [prim, abs_neg]; exact Tb t
  · rw [prim]; exact dY t
  have Exb : ∀ t, E b t = 0 := fun t => by
    have h := br b (Or.inr rfl) t
    have Y1 : ∀ r, Rf r Y t = 0 ∧ Lf r Y t = 0 := fun r => by simp [Rf, Lf, Y0]
    have Y2 : Y t = 0 := by rw [Y0]; rfl
    simp only [Y1, Y2, mul_zero, sub_self, tsum_zero, add_zero, zero_mul, exp_zero, one_mul] at h
    exact (mul_eq_zero.1 h.symm).resolve_left (G b (Or.inr rfl))
  have := W1.sfin
  have := W2.sfin
  refine tr_injective (q := b) W1.pos W2.pos (moments_pos hb hab.le hs W1 (by linarith) (by linarith))
    (moments_pos hb hab.le hs W2 (by linarith) (by linarith)) fun s s0 => ?_
  have h := Exb (log s)
  rw [Ee b (Or.inr rfl), exp_log s0, ← mul_sub] at h
  exact sub_eq_zero.1 ((mul_eq_zero.1 h).resolve_left (exp_pos _).ne')

lemma pair_KC_short {j τ δ : ℝ} (j0 : 0 < j) (j1 : j < 1) (τ0 : 0 ≤ τ) (τ1 : τ < 1) (δ0 : 0 < δ) {M H Y Y' K : ℝ → ℝ}
    (M0 : ∀ t, 0 < M t) (dM : ∀ t, HasDerivAt M (M t * H t) t) (dY : ∀ t, HasDerivAt Y (Y' t) t)
    (g : ∀ t, |τ + H t / 2| ≤ 1 - δ) (i1 : Integrable fun t => M t * Y t ^ 2) (i2 : Integrable fun t => M t * Y' t ^ 2)
    (k : KC j τ H K) : ShortLB j τ M K Y ∧
      Integrable fun t => M t * Y t * ∑' i : ℕ, hc j (i + 1) * (Y t - (i + 1 + τ) * Rf (i + 1 + τ) Y t) := by
  have g1 : ∀ t, δ ≤ 1 - τ - H t / 2 := fun t => by linarith [(abs_le.1 (g t)).2]
  have g2 : ∀ t, δ ≤ 1 + τ + H t / 2 := fun t => by linarith [(abs_le.1 (g t)).1]
  refine ⟨?_, short_int j0 j1 τ0 τ1 δ0 M0 dM dY g1 g2 i1 i2⟩
  rcases k with k | ⟨ξ, η, θ, d, ξ0, η0, d0, det, k⟩
  · rw [show K = _ from funext k]
    exact short_basic j0 j1 τ0 τ1 δ0 M0 dM dY g1 g2 i1 i2
  · rw [show K = _ from funext k]
    exact short_paired j0 j1 τ0 τ1 ξ0 η0 (lt_min δ0 d0) M0 dM dY
      (fun t => (min_le_left _ _).trans (g1 t)) (fun t => (min_le_left _ _).trans (g2 t))
      (fun t => (min_le_right _ _).trans (det t)) i1 i2

/-- the future-only test kills the primitive (body of `inj_future`) -/
theorem pair_future {a b : ℝ} (hb : 0 < b) (hab : b < a) (hs : a + b < 1) {P Q u w Y : ℝ → ℝ} {CY : ℝ}
    (Ppos : ∀ t, 0 < P t) (Qpos : ∀ t, 0 < Q t) (P1 : ∀ t, P t ≤ 1) (Q1 : ∀ t, Q t ≤ 1)
    (dP : ∀ t, HasDerivAt P (P t * (1 - u t - b)) t) (dQ : ∀ t, HasDerivAt Q (Q t * (1 - a - w t)) t)
    (bY : ∀ t, |Y t| ≤ CY * min (exp ((1 - b) * t)) (exp (-((1 - a) * t))))
    (bY' : ∀ t, |PrimRHS a b P Q Y t| ≤ CY * min (exp ((1 - b) * t)) (exp (-((1 - a) * t))))
    (dY : ∀ t, HasDerivAt Y (PrimRHS a b P Q Y t) t) (D : Mult a b P Q u w) : Y = 0 := by
  have d0 : 0 < a - b := by linarith
  have a0 : 0 < a := by linarith
  have a1 : a < 1 := by linarith
  have b1 : b < 1 := by linarith
  have m0 : 0 < 1 - b := by linarith
  have n0 : 0 < 1 - a := by linarith
  have cP : Continuous P := continuous_iff_continuousAt.2 fun t => (dP t).continuousAt
  have cQ : Continuous Q := continuous_iff_continuousAt.2 fun t => (dQ t).continuousAt
  have cY : Continuous Y := continuous_iff_continuousAt.2 fun t => (dY t).continuousAt
  have CY0 : 0 ≤ CY := by
    have := (abs_nonneg _).trans (bY 0); simpa using this
  -- the weight
  set W : ℝ → ℝ := fun t => exp (∫ s in (0:ℝ)..t, D.W' s) with hW
  have W0 : ∀ t, 0 < W t := fun t => exp_pos _
  have dW : ∀ t, HasDerivAt W (W t * D.W' t) t := fun t =>
    (D.cW.integral_hasStrictDerivAt 0 t).hasDerivAt.exp
  have cWW : Continuous W := continuous_iff_continuousAt.2 fun t => (dW t).continuousAt
  have WL : ∀ t ≤ 0, W t ≤ exp ((D.ε - 2 * (1 - b)) * t) := fun t ht => by
    refine exp_le_exp.2 ?_
    have := intervalIntegral.integral_mono_on (μ := volume) ht (_root_.intervalIntegrable_const (c := D.ε - 2 * (1 - b)))
      (D.cW.intervalIntegrable _ _) fun x _ => D.Wlo x
    rw [intervalIntegral.integral_symm]
    simp only [intervalIntegral.integral_const, smul_eq_mul] at this
    linarith
  have WR : ∀ t, 0 ≤ t → W t ≤ exp ((2 * (1 - a) - D.ε) * t) := fun t ht => by
    refine exp_le_exp.2 ?_
    have := intervalIntegral.integral_mono_on (μ := volume) ht (D.cW.intervalIntegrable _ _)
      (_root_.intervalIntegrable_const (c := 2 * (1 - a) - D.ε)) fun x _ => D.Whi x
    simp only [intervalIntegral.integral_const, smul_eq_mul] at this
    linarith
  have EL : ∀ t : ℝ, t ≤ 0 → min (exp ((1 - b) * t)) (exp (-((1 - a) * t))) ≤ exp ((1 - b) * t) := fun t _ => min_le_left _ _
  -- square integrability against the two weights
  have sq : ∀ (R F : ℝ → ℝ), Continuous R → (∀ t, 0 < R t) → (∀ t, R t ≤ 1) → AEStronglyMeasurable F volume →
      (∀ t, |F t| ≤ CY * min (exp ((1 - b) * t)) (exp (-((1 - a) * t)))) → Integrable fun t => W t * R t * F t ^ 2 := by
    intro R F cR R0 R1 mF bF
    refine int_exp2 (((cWW.mul cR).aestronglyMeasurable).mul (mF.pow 2)) (K := CY^2) D.ε0 ?_ ?_
    all_goals
      intro t ht
      rw [abs_of_nonneg (mul_nonneg (mul_nonneg (W0 t).le (R0 t).le) (sq_nonneg _))]
    · have h1 : F t ^ 2 ≤ (CY * exp ((1 - b) * t)) ^ 2 := by
        rw [← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) ((bF t).trans (mul_le_mul_of_nonneg_left (min_le_left _ _) CY0)) 2
      have h2 : W t * R t ≤ exp ((D.ε - 2 * (1 - b)) * t) :=
        (mul_le_of_le_one_right (W0 t).le (R1 t)).trans (WL t ht)
      refine (mul_le_mul h2 h1 (sq_nonneg _) (exp_pos _).le).trans_eq ?_
      rw [mul_pow, ← exp_nat_mul, mul_left_comm, ← exp_add]; push_cast; ring_nf
    · have h1 : F t ^ 2 ≤ (CY * exp (-((1 - a) * t))) ^ 2 := by
        rw [← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) ((bF t).trans (mul_le_mul_of_nonneg_left (min_le_right _ _) CY0)) 2
      have h2 : W t * R t ≤ exp ((2 * (1 - a) - D.ε) * t) :=
        (mul_le_of_le_one_right (W0 t).le (R1 t)).trans (WR t ht)
      refine (mul_le_mul h2 h1 (sq_nonneg _) (exp_pos _).le).trans_eq ?_
      rw [mul_pow, ← exp_nat_mul, mul_left_comm, ← exp_add]; push_cast; ring_nf
  have mY' : AEStronglyMeasurable (PrimRHS a b P Q Y) volume := by
    rw [show PrimRHS a b P Q Y = deriv Y from funext fun t => ((dY t).deriv).symm]
    exact (measurable_deriv Y).aestronglyMeasurable
  -- the two short channels
  have dMa : ∀ t, HasDerivAt (fun t => W t * Q t) (W t * Q t * (D.W' t + (1 - a - w t))) t := fun t =>
    ((dW t).mul (dQ t)).congr_deriv (by ring)
  have dMb : ∀ t, HasDerivAt (fun t => W t * P t) (W t * P t * (D.W' t + (1 - b - u t))) t := fun t =>
    ((dW t).mul (dP t)).congr_deriv (by
      ring)
  have ga : ∀ t, |(a - b) + (D.W' t + (1 - a - w t)) / 2| ≤ 1 - D.δ := D.ga
  have gb : ∀ t, |0 + (D.W' t + (1 - b - u t)) / 2| ≤ 1 - D.δ := fun t => by rw [zero_add]; exact D.gb t
  have ca := pair_KC_short (j := a) (τ := a - b) a0 a1 d0.le (by linarith) D.δ0 (fun t => mul_pos (W0 t) (Qpos t)) dMa dY ga
    (sq Q Y cQ Qpos Q1 cY.aestronglyMeasurable bY) (sq Q _ cQ Qpos Q1 mY' bY') D.Ha
  have cb := pair_KC_short (j := b) (τ := 0) hb b1 le_rfl one_pos D.δ0 (fun t => mul_pos (W0 t) (Ppos t)) dMb dY gb
    (sq P Y cP Ppos P1 cY.aestronglyMeasurable bY) (sq P _ cP Ppos P1 mY' bY') D.Hb
  obtain ⟨Ca, hCa⟩ := KC_bd a0 a1 d0.le (by linarith) D.δ0 ga D.Ha
  obtain ⟨Cb, hCb⟩ := KC_bd hb b1 le_rfl one_pos D.δ0 gb D.Hb
  have mu : Measurable u := by
    have e : u = fun t => 1 - b - deriv P t / P t := funext fun t => by
      rw [(dP t).deriv, mul_div_cancel_left₀ _ (Ppos t).ne']; ring
    rw [e]; exact ((measurable_deriv P).div cP.measurable).const_sub _
  have mw : Measurable w := by
    have e : w = fun t => 1 - a - deriv Q t / Q t := funext fun t => by
      rw [(dQ t).deriv, mul_div_cancel_left₀ _ (Qpos t).ne']; ring
    rw [e]; exact ((measurable_deriv Q).div cQ.measurable).const_sub _
  have mKa := KC_meas a0 a1 d0.le (by linarith) D.δ0 (h := fun t => D.W' t + (1 - a - w t))
    (D.cW.measurable.add (mw.const_sub _)) ga D.Ha
  have mKb := KC_meas hb b1 le_rfl one_pos D.δ0 (h := fun t => D.W' t + (1 - b - u t))
    (D.cW.measurable.add (mu.const_sub _)) gb D.Hb
  -- boundary terms
  set F : ℝ → ℝ := fun t => W t * D.r t ^ 2 * Rf (a - b) Y t ^ 2 with hF
  have bY2 : ∀ t, |Y t| ≤ CY * exp (-((1 - a) * t)) := fun t =>
    (bY t).trans (mul_le_mul_of_nonneg_left (min_le_right _ _) CY0)
  have bY1 : ∀ t, |Y t| ≤ CY * exp ((1 - b) * t) := fun t =>
    (bY t).trans (mul_le_mul_of_nonneg_left (min_le_left _ _) CY0)
  set f : ℝ → ℝ := fun x => exp (-((a - b) * x)) * Y x with hf
  have If : Integrable f := by
    refine int_exp2 (by fun_prop) (K := CY) (ε := 1 - a) n0 (fun t ht => ?_) (fun t ht => ?_)
    all_goals rw [hf]; simp only; rw [abs_mul, abs_of_pos (exp_pos _)]
    · refine (mul_le_mul_of_nonneg_left (bY1 t) (exp_pos _).le).trans_eq ?_
      rw [mul_left_comm, ← exp_add]; ring_nf
    · refine (mul_le_mul_of_nonneg_left (bY2 t) (exp_pos _).le).trans ?_
      rw [mul_left_comm, ← exp_add]
      refine mul_le_mul_of_nonneg_left (exp_le_exp.2 ?_) CY0
      nlinarith [mul_nonneg d0.le ht]
  have eR : ∀ t, Rf (a - b) Y t = exp ((a - b) * t) * ∫ x in Ioi t, f x := fun t => by
    have h := (measurePreserving_add_right volume t).setIntegral_preimage_emb (measurableEmbedding_addRight t) f (Ioi t)
    rw [show (fun x => x + t) ⁻¹' Ioi t = Ioi 0 by ext x; simp] at h
    rw [← h, Rf, ← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun y => ?_)
    simp only [hf]
    rw [← mul_assoc, ← exp_add]; ring_nf
  have tI : Tendsto (fun t => ∫ x in Ioi t, f x) atBot (𝓝 (∫ x, f x)) := by
    have h := intervalIntegral_tendsto_integral_Ioi (μ := volume) (f := f) 0 If.integrableOn tendsto_id
    have h2 : Tendsto (fun t => (∫ x in (t:ℝ)..0, f x) + ∫ x in Ioi 0, f x) atBot
        (𝓝 ((∫ x in Iic 0, f x) + ∫ x in Ioi 0, f x)) :=
      (intervalIntegral_tendsto_integral_Iic (μ := volume) (f := f) 0 If.integrableOn tendsto_id).add_const _
    rw [intervalIntegral.integral_Iic_add_Ioi If.integrableOn If.integrableOn] at h2
    refine h2.congr fun t => ?_
    exact intervalIntegral.integral_interval_add_Ioi If.integrableOn If.integrableOn
  have lim : ∃ l, Tendsto F atBot (𝓝 l) := by
    set G : ℝ → ℝ := fun t => W t * D.r t ^ 2 * exp (2 * (a - b) * t) with hG
    have dG : ∀ t, HasDerivAt G (G t * (2 * (a - b) + D.W' t + 2 * D.r' t)) t := fun t => by
      have := ((dW t).mul ((D.dr t).pow 2)).mul (((hasDerivAt_id t).const_mul (2 * (a - b))).exp)
      refine this.congr_deriv ?_
      simp only [hG, id, Pi.mul_apply, Pi.pow_apply]; push_cast; ring
    have G0 : ∀ t, 0 ≤ G t := fun t => by
      have := (W0 t).le; simp only [hG]; positivity
    have mono : Monotone G := monotone_of_deriv_nonneg (fun t => (dG t).differentiableAt) fun t => by
      rw [(dG t).deriv]; exact mul_nonneg (G0 t) (D.J0 t).le
    have hb' : BddBelow (range G) := ⟨0, by rintro _ ⟨t, rfl⟩; exact G0 t⟩
    refine ⟨_, ((tendsto_atBot_ciInf mono hb').mul (tI.pow 2)).congr fun t => ?_⟩
    simp only [hF, hG, eR]
    have : exp (2 * (a - b) * t) = exp ((a - b) * t) ^ 2 := by
      rw [← exp_nat_mul]; push_cast; ring_nf
    rw [this]; ring
  have limR : Tendsto F atTop (𝓝 0) := by
    have c0 : 0 ≤ D.C := (D.r0 0).1.le.trans (D.r0 0).2
    have hn : 0 < 1 - a + (a - b) := by linarith
    have bR : ∀ t, 0 ≤ t → |Rf (a - b) Y t| ≤ CY * exp (-((1 - a) * t)) / (1 - a + (a - b)) := fun t _ => by
      have I : IntegrableOn (fun y => CY * exp (-((1 - a) * t)) * exp (-(1 - a + (a - b)) * y)) (Ioi 0) :=
        (integrableOn_exp_mul_Ioi (neg_lt_zero.2 hn) 0).const_mul _
      have := norm_integral_le_of_norm_le I (f := fun y => exp (-((a - b) * y)) * Y (t + y)) (ae_of_all _ fun y => by
        rw [Real.norm_eq_abs, abs_mul, abs_of_pos (exp_pos _)]
        refine (mul_le_mul_of_nonneg_left (bY2 _) (exp_pos _).le).trans_eq ?_
        rw [mul_left_comm, mul_assoc, ← exp_add, ← exp_add]; ring_nf)
      rw [integral_const_mul, integral_exp_mul_Ioi (neg_lt_zero.2 hn) 0] at this
      rw [Real.norm_eq_abs] at this
      refine this.trans_eq ?_
      rw [mul_zero, exp_zero, neg_div_neg_eq, mul_one_div]
    have key : ∀ t, 0 ≤ t → F t ≤ D.C ^ 2 * (CY / (1 - a + (a - b))) ^ 2 * exp (-(D.ε * t)) := fun t ht => by
      have h1 : Rf (a - b) Y t ^ 2 ≤ (CY / (1 - a + (a - b)) * exp (-((1 - a) * t))) ^ 2 := by
        rw [← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) ((bR t ht).trans_eq (by ring)) 2
      have h2 : D.r t ^ 2 ≤ D.C ^ 2 := pow_le_pow_left₀ (D.r0 t).1.le (D.r0 t).2 2
      refine (mul_le_mul (mul_le_mul (WR t ht) h2 (sq_nonneg _) (exp_pos _).le) h1 (sq_nonneg _)
        (mul_nonneg (exp_pos _).le (sq_nonneg _))).trans_eq ?_
      have : exp (-(D.ε * t)) = exp ((2 * (1 - a) - D.ε) * t) * exp (-((1 - a) * t)) ^ 2 := by
        rw [← exp_nat_mul, ← exp_add]; push_cast; ring_nf
      rw [this]; ring
    refine squeeze_zero' (Eventually.of_forall fun t => ?_) ((eventually_ge_atTop 0).mono key) ?_
    · have := (W0 t).le; simp only [hF]; positivity
    have := (tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_id.const_mul_atTop D.ε0)).const_mul
      (D.C ^ 2 * (CY / (1 - a + (a - b))) ^ 2)
    simpa using this
  -- assemble
  set K := max (max (max D.C CY) (max Ca Cb)) (max (max 1 (4 : ℝ)) (2 * (1 - b) + 2 * (1 - a))) with hK
  have k1 : D.C ≤ K := le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_max_left _ _))
  have k2 : CY ≤ K := le_trans (le_max_right _ _) (le_trans (le_max_left _ _) (le_max_left _ _))
  have k3 : Ca ≤ K := le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_left _ _))
  have k4 : Cb ≤ K := le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_left _ _))
  have k5 : 1 ≤ K := le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_max_right _ _))
  have k6 : 2 * (1 - b) + 2 * (1 - a) ≤ K := le_trans (le_max_right _ _) (le_max_right _ _)
  have K0 : 0 ≤ K := zero_le_one.trans k5
  refine prim_future hb hab hs (W := W) (W' := D.W') (r := D.r) (r' := D.r') (Ka := D.Ka) (Kb := D.Kb) (C := K)
    (ε := D.ε) D.ε0 (fun t => ⟨Ppos t, (P1 t).trans k5, Qpos t, (Q1 t).trans k5⟩) cP cQ dY
    (fun t => (bY t).trans (mul_le_mul_of_nonneg_right k2 (le_min (exp_pos _).le (exp_pos _).le)))
    W0 dW (fun t => ?_) (fun t ht => (WL t ht).trans (le_mul_of_one_le_left (exp_pos _).le k5))
    (fun t ht => (WR t ht).trans (le_mul_of_one_le_left (exp_pos _).le k5))
    (fun t => ⟨(D.r0 t).1, (D.r0 t).2.trans k1⟩) D.dr (fun t => (D.br t).trans k1) lim limR ca.1 cb.1 ca.2
    (by simpa only [add_zero] using cb.2) (fun t => ⟨(hCa t).trans k3, (hCb t).trans k4⟩) mKa mKb D.J0 D.sign
  have := D.Wlo t; have := D.Whi t; have := D.ε0
  rw [abs_le]; constructor <;> linarith
end
end Smol1
