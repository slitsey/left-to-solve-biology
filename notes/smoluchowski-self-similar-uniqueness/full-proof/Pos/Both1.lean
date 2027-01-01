import Pos.Prim
/-! `pr_short`, `pr_I`, `prim_both` for weights differentiable off a countable set
(generated from Prim.lean / Prim2.lean by agents/pos-both/gen.py). -/
open MeasureTheory Set Filter Topology Real Bio.smoluchowski_self_similar_uniqueness
namespace Smol1

lemma line_zero {f f' : ℝ → ℝ} {S : Set ℝ} (cS : S.Countable) (cf : Continuous f) (df : ∀ t, t ∉ S → HasDerivAt f (f' t) t)
    (if' : Integrable f') (iff : Integrable f) : ∫ t, f' t = 0 := by
  have e : ∀ a b : ℝ, a ≤ b → ∫ t in a..b, f' t = f b - f a := fun a b h =>
    MeasureTheory.integral_eq_of_hasDerivAt_off_countable_of_le f f' h cS cf.continuousOn
      (fun x hx => df x hx.2) if'.intervalIntegrable
  have T : Tendsto f atTop (𝓝 (f 0 + ∫ t in Ioi 0, f' t)) := by
    refine ((intervalIntegral_tendsto_integral_Ioi 0 if'.integrableOn tendsto_id).const_add (f 0)).congr' ?_
    filter_upwards [eventually_ge_atTop 0] with x hx
    rw [id, e 0 x hx]; ring
  have B : Tendsto f atBot (𝓝 (f 0 - ∫ t in Iic 0, f' t)) := by
    refine ((intervalIntegral_tendsto_integral_Iic 0 if'.integrableOn tendsto_id).const_sub (f 0)).congr' ?_
    filter_upwards [eventually_le_atBot 0] with x hx
    rw [id, e x 0 hx]; ring
  have t0 := (iff.integrableAtFilter atTop).eq_zero_of_tendsto (fun s hs => by
    obtain ⟨b, hb⟩ := mem_atTop_sets.1 hs
    exact top_le_iff.1 (le_trans (by simp) (measure_mono (show Ici b ⊆ s from hb)))) T
  have b0 := (iff.integrableAtFilter atBot).eq_zero_of_tendsto (fun s hs => by
    obtain ⟨b, hb⟩ := mem_atBot_sets.1 hs
    exact top_le_iff.1 (le_trans (by simp) (measure_mono (show Iic b ⊆ s from hb)))) B
  rw [← intervalIntegral.integral_Iic_add_Ioi (b := 0) if'.integrableOn if'.integrableOn]
  linarith

lemma mono_off {f g h : ℝ → ℝ} {S : Set ℝ} {C : ℝ} (cS : S.Countable) (cf : Continuous f)
    (df : ∀ t, t ∉ S → HasDerivAt f (g t * h t) t) (cg : Continuous g) (mh : Measurable h) (bh : ∀ t, |h t| ≤ C)
    (p : ∀ t, 0 ≤ g t * h t) : Monotone f := by
  intro a b hab
  have i : IntervalIntegrable (fun t => g t * h t) volume a b := by
    refine (intervalIntegrable_iff' (f := fun t => g t * h t) enorm_ne_top).2 (((cg.integrableOn_uIcc (μ := volume) (a := a) (b := b)).bdd_mul mh.aestronglyMeasurable
      (.of_forall fun t => (Real.norm_eq_abs _).le.trans (bh t))).congr (.of_forall fun t => mul_comm _ _))
  have e := MeasureTheory.integral_eq_of_hasDerivAt_off_countable_of_le f _ hab cS cf.continuousOn
    (fun x hx => df x hx.2) i
  have := intervalIntegral.integral_nonneg (μ := volume) hab (fun t _ => p t)
  linarith

/-- everything about the two short averages -/
lemma pr_shortO {j τ : ℝ} (j0 : 0 < j) (j1 : j < 1) (τ0 : 0 ≤ τ) (τ1 : τ < 1) {M M' Y Y' : ℝ → ℝ} {δ : ℝ} (δ0 : 0 < δ)
    (M0 : ∀ t, 0 < M t) {S : Set ℝ} (cS : S.Countable) (cM : Continuous M) (mM'0 : Measurable M')
    (dM : ∀ t, t ∉ S → HasDerivAt M (M t * M' t) t) (dY : ∀ t, HasDerivAt Y (Y' t) t)
    (g1 : ∀ t, δ ≤ 1 - τ - M' t / 2) (g2 : ∀ t, δ ≤ 1 + τ + M' t / 2)
    (i1 : Integrable fun t => M t * Y t ^ 2) (i2 : Integrable fun t => M t * Y' t ^ 2) :
    Measurable M' ∧
    (let A := Lf (1 - τ) Y
     Integrable (fun t => M t * A t ^ 2) ∧ Integrable (fun t => M t * Y t * A t) ∧
     (∀ t, HasDerivAt A (Y t - (1 - τ) * A t) t) ∧ ∫ t, M t * Y t * A t = ∫ t, M t * (1 - τ - M' t / 2) * A t ^ 2) ∧
    (let B := Rf (1 + τ) Y
     Integrable (fun t => M t * B t ^ 2) ∧ Integrable (fun t => M t * Y t * B t) ∧
     (∀ t, HasDerivAt B ((1 + τ) * B t - Y t) t) ∧ ∫ t, M t * Y t * B t = ∫ t, M t * (1 + τ + M' t / 2) * B t ^ 2) ∧
    Integrable (fun t => M t * Y t * ∑' i : ℕ, hc j (i + 1) * (Y t - (i + 1 + τ) * Rf (i + 1 + τ) Y t)) ∧
    Integrable (fun t => M t * Y t ^ 2 * ∑' i : ℕ, hc j (i + 1) * (M' t / 2) / (i + 1 + τ + M' t / 2)) ∧
    Integrable (fun t => M t * Y t ^ 2 * ∑' i : ℕ, hc j (i + 2) * (M' t / 2) / (i + 2 + τ + M' t / 2)) ∧
    hc j 1 * (∫ t, M t * Y t * (Y t - (1 + τ) * Rf (1 + τ) Y t))
      + (∫ t, M t * Y t ^ 2 * ∑' i : ℕ, hc j (i + 2) * (M' t / 2) / (i + 2 + τ + M' t / 2))
      ≤ ∫ t, M t * Y t * ∑' i : ℕ, hc j (i + 1) * (Y t - (i + 1 + τ) * Rf (i + 1 + τ) Y t) ∧
    ∫ t, M t * Y t ^ 2 * ∑' i : ℕ, hc j (i + 1) * (M' t / 2) / (i + 1 + τ + M' t / 2)
      ≤ ∫ t, M t * Y t * ∑' i : ℕ, hc j (i + 1) * (Y t - (i + 1 + τ) * Rf (i + 1 + τ) Y t) ∧
    (∀ i : ℕ, Integrable (fun t => M t * Rf (i + 1 + τ) Y t ^ 2) ∧ Integrable (fun t => M t * Y t * Rf (i + 1 + τ) Y t) ∧
      (∀ t, HasDerivAt (Rf (i + 1 + τ) Y) ((i + 1 + τ) * Rf (i + 1 + τ) Y t - Y t) t) ∧
      ∫ t, M t * Y t * Rf (i + 1 + τ) Y t = ∫ t, M t * (i + 1 + τ + M' t / 2) * Rf (i + 1 + τ) Y t ^ 2) ∧
    (∀ i : ℕ, ∫ t, M t * Y t ^ 2 * (hc j (i + 1) * (M' t / 2) / (i + 1 + τ + M' t / 2))
      ≤ ∫ t, hc j (i + 1) * (M t * Y t * (Y t - (i + 1 + τ) * Rf (i + 1 + τ) Y t))) ∧
    HasSum (fun i : ℕ => ∫ t, M t * Y t ^ 2 * (hc j (i + 1) * (M' t / 2) / (i + 1 + τ + M' t / 2)))
      (∫ t, M t * Y t ^ 2 * ∑' i : ℕ, hc j (i + 1) * (M' t / 2) / (i + 1 + τ + M' t / 2)) ∧
    HasSum (fun i : ℕ => ∫ t, hc j (i + 1) * (M t * Y t * (Y t - (i + 1 + τ) * Rf (i + 1 + τ) Y t)))
      (∫ t, M t * Y t * ∑' i : ℕ, hc j (i + 1) * (Y t - (i + 1 + τ) * Rf (i + 1 + τ) Y t)) := by
  have cY : Continuous Y := continuous_iff_continuousAt.2 fun t => (dY t).continuousAt
  have mM := cM.measurable
  have mY := cY.measurable
  have mM' := mM'0
  have mY' : Measurable Y' := by
    have : Y' = deriv Y := funext fun t => (dY t).deriv.symm
    rw [this]; exact measurable_deriv Y
  have hb : ∀ t, |M' t / 2| ≤ 2 := fun t => abs_le.2 ⟨by linarith [g2 t], by linarith [g1 t]⟩
  have mono : ∀ (c : ℝ), (∀ t, -c ≤ M' t / 2) → ∀ t y, 0 < y → M t ≤ M (t + y) * exp (2 * c * y) := by
    intro c hc t y hy
    have d : ∀ s, s ∉ S → HasDerivAt (fun s => M s * exp (2 * c * s)) (M s * exp (2 * c * s) * (M' s + 2 * c)) s := fun s hs => by
      have d1 : HasDerivAt (fun x => exp (2 * c * x)) (exp (2 * c * s) * (2 * c)) s := by
        simpa using ((hasDerivAt_id s).const_mul (2 * c)).exp
      exact ((dM s hs).mul d1).congr_deriv (by ring)
    have b4 : ∀ t, |M' t| ≤ 4 := fun t => by
      have := abs_le.1 (hb t); exact abs_le.2 ⟨by linarith, by linarith⟩
    have mon := mono_off (C := 4 + |2 * c|) cS (by fun_prop) d (by fun_prop) (by fun_prop)
      (fun s => (abs_add_le _ _).trans (add_le_add (b4 s) le_rfl))
      (fun s => mul_nonneg (mul_nonneg (M0 s).le (exp_pos _).le) (by linarith [hc s]))
    have h := mon (show t ≤ t + y by linarith)
    simp only at h
    rw [show 2 * c * (t + y) = 2 * c * t + 2 * c * y by ring, exp_add] at h
    refine le_of_mul_le_mul_right (h.trans_eq ?_) (exp_pos (2 * c * t))
    ring
  have mono' : ∀ (c : ℝ), (∀ t, M' t / 2 ≤ c) → ∀ t y, 0 < y → M t ≤ M (t - y) * exp (2 * c * y) := by
    intro c hc t y hy
    have d : ∀ s, s ∉ S → HasDerivAt (fun s => M s * exp (-(2 * c * s))) (M s * exp (-(2 * c * s)) * (M' s - 2 * c)) s := fun s hs => by
      have d1 : HasDerivAt (fun x => exp (-(2 * c * x))) (exp (-(2 * c * s)) * -(2 * c)) s := by
        simpa using (((hasDerivAt_id s).const_mul (2 * c)).neg).exp
      exact ((dM s hs).mul d1).congr_deriv (by ring)
    have b4 : ∀ t, |M' t| ≤ 4 := fun t => by
      have := abs_le.1 (hb t); exact abs_le.2 ⟨by linarith, by linarith⟩
    have mon : Antitone fun s => M s * exp (-(2 * c * s)) := by
      have m := mono_off (f := fun s => -(M s * exp (-(2 * c * s)))) (g := fun s => M s * exp (-(2 * c * s)))
        (h := fun s => 2 * c - M' s) (C := |2 * c| + 4) cS (by fun_prop)
        (fun s hs => (d s hs).neg.congr_deriv (by ring)) (by fun_prop) (by fun_prop)
        (fun s => (abs_sub _ _).trans (add_le_add le_rfl (b4 s)))
        (fun s => mul_nonneg (mul_nonneg (M0 s).le (exp_pos _).le) (by linarith [hc s]))
      exact fun x y hxy => neg_le_neg_iff.1 (m hxy)
    have h := mon (show t - y ≤ t by linarith)
    simp only at h
    rw [show -(2 * c * (t - y)) = -(2 * c * t) + 2 * c * y by ring, exp_add] at h
    refine le_of_mul_le_mul_right (h.trans_eq ?_) (exp_pos (-(2 * c * t)))
    ring
  have F : ∀ (i : ℕ) (f : ℝ → ℝ), Measurable f → (Integrable fun t => M t * f t ^ 2) → _ := fun i f mf iff =>
    pr_w (ρ := i + 1 + τ) (c := i + δ) (by positivity) mM M0
      (fun t y hy => (mono (1 + τ - δ) (fun s => by linarith [g2 s]) t y hy).trans_eq (by
        congr 2; ring)) mf iff
  -- past
  have P := pr_w (ρ := 1 - τ) (c := δ) δ0 (M := fun t => M (-t)) (f := fun t => Y (-t)) (mM.comp measurable_neg)
    (fun t => M0 _) (fun t y hy => by
      have := mono' (1 - τ - δ) (fun s => by linarith [g1 s]) (-t) y hy
      rw [show -(t + y) = -t - y by ring]
      exact this.trans_eq (by congr 2)) (mY.comp measurable_neg) (by exact i1.comp_neg)
  have eA : Lf (1 - τ) Y = fun t => Rf (1 - τ) (fun s => Y (-s)) (-t) := funext fun t => pr_Lf_eq _ _ _
  have iA : Integrable (fun t => M t * Lf (1 - τ) Y t ^ 2) := by
    have := P.2.1.comp_neg
    simp only [neg_neg] at this
    simpa only [eA] using this
  have dA : ∀ t, HasDerivAt (Lf (1 - τ) Y) (Y t - (1 - τ) * Lf (1 - τ) Y t) t := pr_Lf_deriv cY P.1
  have mA : Measurable (Lf (1 - τ) Y) :=
    (continuous_iff_continuousAt.2 fun t => (dA t).continuousAt).measurable
  have iYA := (pr_pair one_pos mM M0 mY mA i1 iA).1
  -- generic boundary identity
  have bdry : ∀ (u : ℝ → ℝ) (κ σ : ℝ), Measurable u → (Integrable fun t => M t * u t ^ 2) →
      (Integrable fun t => M t * Y t * u t) → (∀ t, HasDerivAt u (κ * u t + σ * Y t) t) →
      σ * (∫ t, M t * Y t * u t) = -∫ t, M t * (κ + M' t / 2) * u t ^ 2 := by
    intro u κ σ mu iu iyu du
    have ik : Integrable fun t => M t * (κ + M' t / 2) * u t ^ 2 := by
      refine (iu.bdd_mul (c := |κ| + 2) (f := fun t => κ + M' t / 2) (by fun_prop) (.of_forall fun t => ?_)).congr
        (.of_forall fun t => by ring)
      exact (norm_add_le _ _).trans (by rw [norm_eq_abs, norm_eq_abs]; linarith [hb t])
    have d : ∀ t, t ∉ S → HasDerivAt (fun t => M t * u t ^ 2 / 2)
        (M t * (κ + M' t / 2) * u t ^ 2 + σ * (M t * Y t * u t)) t := fun t ht =>
      (((dM t ht).mul ((du t).pow 2)).div_const 2).congr_deriv (by simp only [Pi.pow_apply]; ring)
    have cu : Continuous u := continuous_iff_continuousAt.2 fun t => (du t).continuousAt
    have h := line_zero cS (by fun_prop) d (ik.add (iyu.const_mul σ)) (iu.div_const 2)
    rw [integral_add ik (iyu.const_mul σ), integral_const_mul] at h
    linarith
  have eqA : ∫ t, M t * Y t * Lf (1 - τ) Y t = ∫ t, M t * (1 - τ - M' t / 2) * Lf (1 - τ) Y t ^ 2 := by
    have h := bdry _ (-(1 - τ)) 1 mA iA iYA fun t => (dA t).congr_deriv (by ring)
    rw [one_mul, ← integral_neg] at h
    rw [h]; congr 1; funext t; ring
  -- futures
  set B : ℕ → ℝ → ℝ := fun i => Rf (i + 1 + τ) Y with hB
  have FY := fun i : ℕ => F i Y mY i1
  have iB : ∀ i : ℕ, Integrable fun t => M t * B i t ^ 2 := fun i => (FY i).2.1
  have mB : ∀ i, Measurable (B i) := fun i => pr_Rf_meas _ mY
  have dB : ∀ (i : ℕ) t, HasDerivAt (B i) ((i + 1 + τ) * B i t - Y t) t := fun i t => pr_Rf_deriv cY (FY i).1 t
  have iYB : ∀ i, Integrable fun t => M t * Y t * B i t := fun i => (pr_pair one_pos mM M0 mY (mB i) i1 (iB i)).1
  have eqB : ∀ i : ℕ, ∫ t, M t * Y t * B i t = ∫ t, M t * (i + 1 + τ + M' t / 2) * B i t ^ 2 := fun i => by
    have h := bdry _ (i + 1 + τ) (-1) (mB i) (iB i) (iYB i) fun t => (dB i t).congr_deriv (by ring)
    linarith
  obtain ⟨hc0, hcs⟩ := pr_hc j0 j1 δ0
  -- the series
  have gam : ∀ (i : ℕ) t, (i:ℝ) + δ ≤ i + 1 + τ + M' t / 2 := fun i t => by linarith [g2 t]
  have gp : ∀ (i : ℕ) t, 0 < (i:ℝ) + 1 + τ + M' t / 2 := fun i t =>
    lt_of_lt_of_le (by positivity) (gam i t)
  set G : ℕ → ℝ → ℝ := fun i t => hc j (i + 1) * (M t * Y t * (Y t - (i + 1 + τ) * B i t)) with hG
  set H : ℕ → ℝ → ℝ := fun i t => M t * Y t ^ 2 * (hc j (i + 1) * (M' t / 2) / (i + 1 + τ + M' t / 2)) with hH
  have iG : ∀ i, Integrable (G i) := fun i => by
    refine ((i1.sub ((iYB i).const_mul (i + 1 + τ))).const_mul (hc j (i + 1))).congr (.of_forall fun t => ?_)
    simp only [hG, Pi.sub_apply]; ring
  set I1 := ∫ t, M t * Y t ^ 2
  set I2 := ∫ t, M t * Y' t ^ 2
  have I10 : 0 ≤ I1 := integral_nonneg fun t => mul_nonneg (M0 t).le (sq_nonneg _)
  have I20 : 0 ≤ I2 := integral_nonneg fun t => mul_nonneg (M0 t).le (sq_nonneg _)
  have bG : ∀ i : ℕ, ∫ t, ‖G i t‖ ≤ hc j (i + 1) / (i + δ) * ((I1 + I2) / 2) := fun i => by
    have c0 : (0:ℝ) < i + δ := by positivity
    have FY' := F i Y' mY' i2
    have mR : Measurable (Rf (i + 1 + τ) Y') := pr_Rf_meas _ mY'
    have e : ∀ t, ‖G i t‖ = hc j (i + 1) * ‖M t * Y t * Rf (i + 1 + τ) Y' t‖ := fun t => by
      have h : Y t - (i + 1 + τ) * B i t = -Rf (i + 1 + τ) Y' t := pr_Rf_ibp dY ((FY i).1 t) (FY'.1 t)
      simp only [hG]
      rw [h, norm_mul, norm_of_nonneg (hc0 i), mul_neg, norm_neg]
    simp only [e]
    rw [integral_const_mul, div_mul_eq_mul_div, mul_div_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (hc0 i)
    refine (pr_pair c0 mM M0 mY mR i1 FY'.2.1).2.trans ?_
    have h : (i + δ) * ∫ t, M t * Rf (i + 1 + τ) Y' t ^ 2 ≤ I2 / (i + δ) := by
      refine (mul_le_mul_of_nonneg_left FY'.2.2 c0.le).trans_eq ?_
      field_simp
      rfl
    refine (div_le_div_of_nonneg_right (add_le_add le_rfl h) zero_le_two).trans_eq ?_
    change (I1 / (i + δ) + I2 / (i + δ)) / 2 = _
    ring
  have bH : ∀ (i : ℕ) t, ‖H i t‖ ≤ hc j (i + 1) / (i + δ) * (2 * (M t * Y t ^ 2)) := fun i t => by
    have m0 : 0 ≤ M t * Y t ^ 2 := mul_nonneg (M0 t).le (sq_nonneg _)
    have q : ‖hc j (i + 1) * (M' t / 2) / (i + 1 + τ + M' t / 2)‖ ≤ hc j (i + 1) / (i + δ) * 2 := by
      rw [norm_div, norm_mul, norm_of_nonneg (hc0 i), norm_of_nonneg (gp i t).le, div_mul_eq_mul_div]
      exact div_le_div₀ (mul_nonneg (hc0 i) zero_le_two) (mul_le_mul_of_nonneg_left (hb t) (hc0 i))
        (by positivity) (gam i t)
    simp only [hH]
    rw [norm_mul, norm_of_nonneg m0]
    exact (mul_le_mul_of_nonneg_left q m0).trans_eq (by ring)
  have iH : ∀ i, Integrable (H i) := fun i =>
    ((i1.const_mul 2).const_mul (hc j (i + 1) / (i + δ))).mono' (Measurable.aestronglyMeasurable (by simp only [hH]; fun_prop))
      (.of_forall (bH i))
  have bH' : ∀ i : ℕ, ∫ t, ‖H i t‖ ≤ hc j (i + 1) / (i + δ) * (2 * I1) := fun i => by
    refine (integral_mono (iH i).norm ((i1.const_mul 2).const_mul _) (bH i)).trans_eq ?_
    rw [integral_const_mul, integral_const_mul]
  have le : ∀ i, ∫ t, H i t ≤ ∫ t, G i t := fun i => by
    have iy : Integrable fun t => M t * Y t ^ 2 / (i + 1 + τ + M' t / 2) := by
      refine (i1.bdd_mul (c := 1 / (i + δ)) (f := fun t => 1 / ((i:ℝ) + 1 + τ + M' t / 2))
        (Measurable.aestronglyMeasurable (by fun_prop)) (.of_forall fun t => ?_)).congr (.of_forall fun t => by ring)
      rw [norm_of_nonneg (div_nonneg zero_le_one (gp i t).le)]
      exact one_div_le_one_div_of_le (by positivity) (gam i t)
    have ib : Integrable fun t => M t * (i + 1 + τ + M' t / 2) * B i t ^ 2 := by
      refine ((iB i).bdd_mul (c := i + 1 + τ + 2) (f := fun t => (i:ℝ) + 1 + τ + M' t / 2)
        (Measurable.aestronglyMeasurable (by fun_prop)) (.of_forall fun t => ?_)).congr (.of_forall fun t => by ring)
      rw [norm_of_nonneg (gp i t).le]
      linarith [(abs_le.1 (hb t)).2]
    have sq : 0 ≤ (∫ t, M t * (i + 1 + τ + M' t / 2) * B i t ^ 2) - 2 * (∫ t, M t * Y t * B i t)
        + ∫ t, M t * Y t ^ 2 / (i + 1 + τ + M' t / 2) := by
      have a := ib.sub ((iYB i).const_mul 2)
      rw [← integral_const_mul, ← integral_sub ib ((iYB i).const_mul 2)]
      erw [← integral_add a iy]
      refine integral_nonneg fun t => ?_
      have g := gp i t
      have e : M t * (i + 1 + τ + M' t / 2) * B i t ^ 2 - 2 * (M t * Y t * B i t) + M t * Y t ^ 2 / (i + 1 + τ + M' t / 2)
          = M t * ((i + 1 + τ + M' t / 2) * B i t - Y t) ^ 2 / (i + 1 + τ + M' t / 2) := by
        have h := g.ne'
        generalize (i:ℝ) + 1 + τ + M' t / 2 = w at h ⊢
        field_simp; ring
      simp only [Pi.zero_apply, Pi.sub_apply]
      rw [e]
      exact div_nonneg (mul_nonneg (M0 t).le (sq_nonneg _)) g.le
    rw [← eqB i] at sq
    have eG : ∫ t, G i t = hc j (i + 1) * (I1 - (i + 1 + τ) * ∫ t, M t * Y t * B i t) := by
      simp only [I1]
      rw [← integral_const_mul, ← integral_sub i1 ((iYB i).const_mul _), ← integral_const_mul]
      congr 1; funext t; simp only [hG]; ring
    have eH : ∫ t, H i t = hc j (i + 1) * (I1 - (i + 1 + τ) * ∫ t, M t * Y t ^ 2 / (i + 1 + τ + M' t / 2)) := by
      simp only [I1]
      rw [← integral_const_mul (i + 1 + τ : ℝ), ← integral_sub i1 (iy.const_mul _), ← integral_const_mul]
      congr 1; funext t
      have h := (gp i t).ne'
      have e : M' t / 2 = (i + 1 + τ + M' t / 2) - (i + 1 + τ) := by ring
      simp only [hH]
      conv_lhs => enter [2, 1, 2]; rw [e]
      generalize (i:ℝ) + 1 + τ + M' t / 2 = w at h ⊢
      field_simp
    rw [eG, eH]
    refine mul_le_mul_of_nonneg_left (sub_le_sub_left (mul_le_mul_of_nonneg_left (by linarith) (by positivity)) _) (hc0 i)
  have sG := pr_tsum iG _ (hcs.mul_right _) bG
  have sH := pr_tsum iH _ (hcs.mul_right _) bH'
  have sH1 := pr_tsum (F := fun i => H (i + 1)) (fun i => iH _) _
    ((summable_nat_add_iff 1).2 (hcs.mul_right (2 * I1))) (fun i => bH' (i + 1))
  have eS : (fun t => ∑' i, G i t) = fun t => M t * Y t * ∑' i : ℕ, hc j (i + 1) * (Y t - (i + 1 + τ) * Rf (i + 1 + τ) Y t) := by
    funext t; rw [← tsum_mul_left]; congr 1; funext i; simp only [hG, hB]; ring
  have eT : (fun t => ∑' i, H i t) = fun t => M t * Y t ^ 2 * ∑' i : ℕ, hc j (i + 1) * (M' t / 2) / (i + 1 + τ + M' t / 2) := by
    funext t; rw [← tsum_mul_left]
  have eT1 : (fun t => ∑' i, H (i + 1) t) = fun t => M t * Y t ^ 2 * ∑' i : ℕ, hc j (i + 2) * (M' t / 2) / (i + 2 + τ + M' t / 2) := by
    funext t; rw [← tsum_mul_left]; congr 1; funext i
    simp only [hH]; push_cast; ring_nf
  have G0 : ∫ t, G 0 t = hc j 1 * ∫ t, M t * Y t * (Y t - (1 + τ) * Rf (1 + τ) Y t) := by
    rw [← integral_const_mul]; congr 1; funext t; simp only [hG, hB, Nat.cast_zero, zero_add]
  have eB0 : B 0 = Rf (1 + τ) Y := by simp only [hB, Nat.cast_zero, zero_add]
  rw [eS] at sG; rw [eT] at sH; rw [eT1] at sH1
  refine ⟨mM', ⟨iA, iYA, dA, eqA⟩, ?_, sG.1, sH.1, sH1.1, ?_, hasSum_le le sH.2 sG.2,
    fun i => ⟨iB i, iYB i, dB i, eqB i⟩, le, sH.2, sG.2⟩
  · have h0 := iB 0; have h1 := iYB 0; have h2 := dB 0; have h3 := eqB 0
    simp only [eB0, Nat.cast_zero, zero_add] at h0 h1 h2 h3
    exact ⟨h0, h1, h2, h3⟩
  · have a := (hasSum_nat_add_iff' 1).2 sG.2
    rw [Finset.sum_range_one, G0] at a
    have := hasSum_le (fun i => le (i + 1)) sH1.2 a
    linarith

lemma pr_IO {a b C : ℝ} (hb : 0 < b) (hab : b < a) (hs : a + b < 1) {P Q Y W W' Ka Kb V : ℝ → ℝ}
    (PQ : ∀ t, 0 < P t ∧ P t ≤ C ∧ 0 < Q t ∧ Q t ≤ C) (cP : Continuous P) (cQ : Continuous Q)
    (dY : ∀ t, HasDerivAt Y (PrimRHS a b P Q Y t) t) (cY : Continuous Y)
    {S : Set ℝ} (cS : S.Countable) (cW : Continuous W) (dW : ∀ t, t ∉ S → HasDerivAt W (W t * W' t) t) {B : ℝ} (bW : ∀ t, |W' t| ≤ B) (mW' : Measurable W')
    (mKa : Measurable Ka) (mKb : Measurable Kb) (bK : ∀ t, |Ka t| ≤ C ∧ |Kb t| ≤ C)
    (i1 : Integrable fun t => W t * Y t ^ 2)
    (iV : Integrable fun t => W t * Q t * Y t * V t)
    (iU : Integrable fun t => W t * Q t * Y t * Lf (1 - (a - b)) Y t)
    (iL : Integrable fun t => W t * P t * Y t * Lf 1 Y t)
    (iZ : Integrable fun t => W t * Q t * Y t * Rf (a - b) Y t)
    (ia : Integrable fun t => W t * Q t * Y t * ∑' i : ℕ, hc a (i + 1) * (Y t - (i + 1 + (a - b)) * Rf (i + 1 + (a - b)) Y t))
    (ib : Integrable fun t => W t * P t * Y t * ∑' i : ℕ, hc b (i + 1) * (Y t - (i + 1) * Rf (i + 1) Y t))
    (sa : ∫ t, W t * Q t * Ka t * Y t ^ 2 ≤ ∫ t, W t * Q t * Y t * ((1 - a ^ 2 - a) * Y t + V t
        + ∑' i : ℕ, hc a (i + 1) * (Y t - (i + 1 + (a - b)) * Rf (i + 1 + (a - b)) Y t)))
    (sb : ∫ t, W t * P t * Kb t * Y t ^ 2 ≤ ∫ t, W t * P t * Y t * ((1 - b ^ 2 - b) * Y t + b * Lf 1 Y t
        + ∑' i : ℕ, hc b (i + 1) * (Y t - (i + 1) * Rf (i + 1) Y t))) :
    let I := fun t => W t * (Ka t * Q t / Gamma (2 - a) + Kb t * P t / Gamma (2 - b) - W' t / 2) * Y t ^ 2
      + (Gamma (2 - a))⁻¹ * (W t * Q t * Y t * (a * (1 - (a - b)) * Lf (1 - (a - b)) Y t - V t))
      - (Gamma (2 - a))⁻¹ * ((1 - a ^ 2) * (a - b)) * (W t * Q t * Y t * Rf (a - b) Y t)
    Integrable I ∧ ∫ t, I t ≤ 0 := by
  intro I
  have C0 : 0 ≤ C := (abs_nonneg _).trans (bK 0).1
  have bd : ∀ (g h : ℝ → ℝ) (c : ℝ), Measurable g → (∀ t, |g t| ≤ c) → Integrable h → Integrable fun t => g t * h t :=
    fun g h c mg bg ih => ih.bdd_mul mg.aestronglyMeasurable (.of_forall bg)
  have aP : ∀ t, |P t| ≤ C := fun t => by rw [abs_of_pos (PQ t).1]; exact (PQ t).2.1
  have aQ : ∀ t, |Q t| ≤ C := fun t => by rw [abs_of_pos (PQ t).2.2.1]; exact (PQ t).2.2.2
  have jQ : Integrable fun t => W t * Q t * Y t ^ 2 :=
    (bd Q _ C cQ.measurable aQ i1).congr (.of_forall fun t => by ring)
  have jP : Integrable fun t => W t * P t * Y t ^ 2 :=
    (bd P _ C cP.measurable aP i1).congr (.of_forall fun t => by ring)
  have kQ : Integrable fun t => W t * Q t * Ka t * Y t ^ 2 :=
    (bd Ka _ C mKa (fun t => (bK t).1) jQ).congr (.of_forall fun t => by ring)
  have kP : Integrable fun t => W t * P t * Kb t * Y t ^ 2 :=
    (bd Kb _ C mKb (fun t => (bK t).2) jP).congr (.of_forall fun t => by ring)
  have iw : Integrable fun t => W t * W' t * Y t ^ 2 :=
    (bd W' _ B mW' bW i1).congr (.of_forall fun t => by ring)
  -- boundary identity
  set SA := fun t => ∑' i : ℕ, hc a (i + 1) * (Y t - (i + 1 + (a - b)) * Rf (i + 1 + (a - b)) Y t) with hSA
  set SB := fun t => ∑' i : ℕ, hc b (i + 1) * (Y t - (i + 1) * Rf (i + 1) Y t) with hSB
  set ga := (Gamma (2 - a))⁻¹ with hga
  set gb := (Gamma (2 - b))⁻¹ with hgb
  have ga0 : 0 ≤ ga := inv_nonneg.2 (Gamma_pos_of_pos (by linarith)).le
  have gb0 : 0 ≤ gb := inv_nonneg.2 (Gamma_pos_of_pos (by linarith)).le
  have iA : Integrable fun t => W t * Q t * Y t * ((1 - a ^ 2 - a) * Y t + V t + SA t) := by
    refine (((jQ.const_mul (1 - a ^ 2 - a)).add iV).add ia).congr (.of_forall fun t => ?_)
    simp only [Pi.add_apply]; ring
  have iB : Integrable fun t => W t * P t * Y t * ((1 - b ^ 2 - b) * Y t + b * Lf 1 Y t + SB t) := by
    refine (((jP.const_mul (1 - b ^ 2 - b)).add (iL.const_mul b)).add ib).congr (.of_forall fun t => ?_)
    simp only [Pi.add_apply]; ring
  have iVU : Integrable fun t => W t * Q t * Y t * (a * (1 - (a - b)) * Lf (1 - (a - b)) Y t - V t) := by
    refine ((iU.const_mul (a * (1 - (a - b)))).sub iV).congr (.of_forall fun t => ?_)
    simp only [Pi.sub_apply]; ring
  have d : ∀ t, t ∉ S → HasDerivAt (fun t => W t * Y t ^ 2 / 2)
      (W t * W' t * Y t ^ 2 / 2 + W t * Y t * PrimRHS a b P Q Y t) t := fun t ht =>
    (((dW t ht).mul ((dY t).pow 2)).div_const 2).congr_deriv (by simp only [Pi.pow_apply]; ring)
  have eY : ∀ t, W t * Y t * PrimRHS a b P Q Y t =
      -(ga * (W t * Q t * Y t * ((1 - a ^ 2 - a) * Y t + V t + SA t)))
      - gb * (W t * P t * Y t * ((1 - b ^ 2 - b) * Y t + b * Lf 1 Y t + SB t))
      - ga * (W t * Q t * Y t * (a * (1 - (a - b)) * Lf (1 - (a - b)) Y t - V t))
      + ga * ((1 - a ^ 2) * (a - b)) * (W t * Q t * Y t * Rf (a - b) Y t) := fun t => by
    simp only [PrimRHS, hSA, hSB, ← hga, ← hgb]; ring
  have i1' := (iA.const_mul ga).neg
  have i2' := iB.const_mul gb
  have i3' := iVU.const_mul ga
  have i4' := iZ.const_mul (ga * ((1 - a ^ 2) * (a - b)))
  have i12 := i1'.sub i2'
  have i123 := i12.sub i3'
  have iR : Integrable fun t => W t * Y t * PrimRHS a b P Q Y t := by
    refine (i123.add i4').congr (.of_forall fun t => ?_)
    exact (eY t).symm
  have z := line_zero cS (by fun_prop) d ((iw.div_const 2).add iR) (i1.div_const 2)
  rw [integral_add (iw.div_const 2) iR, integral_div] at z
  have eR : ∫ t, W t * Y t * PrimRHS a b P Q Y t =
      -(ga * ∫ t, W t * Q t * Y t * ((1 - a ^ 2 - a) * Y t + V t + SA t))
      - gb * (∫ t, W t * P t * Y t * ((1 - b ^ 2 - b) * Y t + b * Lf 1 Y t + SB t))
      - ga * (∫ t, W t * Q t * Y t * (a * (1 - (a - b)) * Lf (1 - (a - b)) Y t - V t))
      + ga * ((1 - a ^ 2) * (a - b)) * ∫ t, W t * Q t * Y t * Rf (a - b) Y t := by
    simp only [← integral_const_mul, ← integral_neg]
    erw [← integral_sub i1' i2', ← integral_sub i12 i3', ← integral_add i123 i4']
    congr 1; funext t; rw [eY]; rfl
  -- assemble
  have j1 := (kQ.const_mul ga).add (kP.const_mul gb)
  have j2 := j1.sub (iw.div_const 2)
  have eI : I = fun t => ga * (W t * Q t * Ka t * Y t ^ 2) + gb * (W t * P t * Kb t * Y t ^ 2) - W t * W' t * Y t ^ 2 / 2
      + ga * (W t * Q t * Y t * (a * (1 - (a - b)) * Lf (1 - (a - b)) Y t - V t))
      - ga * ((1 - a ^ 2) * (a - b)) * (W t * Q t * Y t * Rf (a - b) Y t) := by
    funext t
    simp only [I, div_eq_mul_inv, ← hga, ← hgb]; ring
  have j3 := j2.add i3'
  rw [eI]
  refine ⟨j3.sub i4', ?_⟩
  erw [integral_sub j3 i4', integral_add j2 i3', integral_sub j1 (iw.div_const 2),
    integral_add (kQ.const_mul ga) (kP.const_mul gb)]
  simp only [integral_const_mul, integral_div]
  have h1 := mul_le_mul_of_nonneg_left sa ga0
  have h2 := mul_le_mul_of_nonneg_left sb gb0
  linarith

theorem prim_bothO {a b : ℝ} (hb : 0 < b) (hab : b < a) (hs : a + b < 1) {P Q Y q q' Ka Kb Cst : ℝ → ℝ} {σ v s₀ l C δ : ℝ}
    (σ0 : 0 < σ) (σ1 : σ < a - b) (PQ : ∀ t, 0 < P t ∧ P t ≤ C ∧ 0 < Q t ∧ Q t ≤ C) (cP : Continuous P) (cQ : Continuous Q)
    (dY : ∀ t, HasDerivAt Y (PrimRHS a b P Q Y t) t)
    (bY : ∀ t, |Y t| ≤ C * min (exp ((1 - b) * t)) (exp (-((1 - a) * t))))
    (δ0 : 0 < δ) (bq : ∀ t, δ ≤ q t ∧ q t ≤ C) {S : Set ℝ} (cS : S.Countable) (cq : Continuous q) (mq' : Measurable q')
    (dq : ∀ t, t ∉ S → HasDerivAt q (q t * q' t) t) (bq' : ∀ t, |q' t| ≤ C)
    (ia : Integrable fun t => exp (-(2 * (a - b - σ) * t)) / q t * Q t * Y t *
      ∑' i : ℕ, hc a (i + 1) * (Y t - (i + 1 + (a - b)) * Rf (i + 1 + (a - b)) Y t))
    (ib : Integrable fun t => exp (-(2 * (a - b - σ) * t)) / q t * P t * Y t * ∑' i : ℕ, hc b (i + 1) * (Y t - (i + 1) * Rf (i + 1) Y t))
    (bK : ∀ t, |Ka t| ≤ C ∧ |Kb t| ≤ C) (mKa : Measurable Ka) (mKb : Measurable Kb)
    (sa : ∫ t, exp (-(2 * (a - b - σ) * t)) / q t * Q t * Ka t * Y t ^ 2 ≤
      ∫ t, exp (-(2 * (a - b - σ) * t)) / q t * Q t * Y t * ((1 - a ^ 2 - a) * Y t
        + ∑' i : ℕ, hc a (i + 1) * (Y t - (i + 1 + (a - b)) * Rf (i + 1 + (a - b)) Y t)))
    (sb : ShortLB b 0 (fun t => exp (-(2 * (a - b - σ) * t)) / q t * P t) Kb Y)
    (quad : ∀ t y U Z, let k := 1 - (a - b); let z := (a - b) * (1 - a ^ 2) / a; let ρ := Q t / q t
      0 ≤ Cst t * y ^ 2 + v * (1 - σ) * U ^ 2 + s₀ * (2 * σ - 1) * U * Z + l * σ * Z ^ 2
        + y * ((ρ * k - v - s₀) * U + (s₀ - l - ρ * z) * Z))
    (sign : ∀ t, q t * Cst t < Real.Gamma (2 - a) / a * (Ka t * Q t / Real.Gamma (2 - a) + Kb t * P t / Real.Gamma (2 - b)
      + (2 * (a - b - σ) + q' t) / 2)) : Y = 0 := by
  have cY : Continuous Y := continuous_iff_continuousAt.2 fun t => (dY t).continuousAt
  have q0 : ∀ t, 0 < q t := fun t => δ0.trans_le (bq t).1
  have a0 : 0 < a := hb.trans hab
  have d0 : 0 < a - b := sub_pos.2 hab
  obtain ⟨C0, yB, uB, lB, ⟨KZ, zB⟩, dU, dZ⟩ := pr_Y hb hab hs cY bY
  have cU : Continuous (Lf (1 - (a - b)) Y) := continuous_iff_continuousAt.2 fun t => (dU t).continuousAt
  have cZ : Continuous (Rf (a - b) Y) := continuous_iff_continuousAt.2 fun t => (dZ t).continuousAt
  have mL : Measurable (Lf 1 Y) := by
    rw [show Lf 1 Y = _ from funext fun t => pr_Lf_eq _ _ t]
    exact (pr_Rf_meas _ (cY.measurable.comp measurable_neg)).comp measurable_neg
  set d := a - b with hd
  set U := Lf (1 - d) Y with hU
  set Z := Rf d Y with hZ
  set W := fun t => exp (-(2 * (d - σ) * t)) / q t with hW
  set W' := fun t => -(2 * (d - σ)) - q' t with hW'
  have cW : Continuous W := Continuous.div (by fun_prop) cq fun t => (q0 t).ne'
  have W0 : ∀ t, 0 < W t := fun t => div_pos (exp_pos _) (q0 t)
  have dW : ∀ t, t ∉ S → HasDerivAt W (W t * W' t) t := fun t ht => by
    have d1 : HasDerivAt (fun x => exp (-(2 * (d - σ) * x))) (exp (-(2 * (d - σ) * t)) * -(2 * (d - σ))) t := by
      simpa using (((hasDerivAt_id t).const_mul (2 * (d - σ))).neg).exp
    refine (d1.div (dq t ht) (q0 t).ne').congr_deriv ?_
    have := (q0 t).ne'
    simp only [hW, hW']; field_simp
  have mW' : Measurable W' := measurable_const.sub mq'
  have bW : ∀ t, |W' t| ≤ 2 * (d - σ) + C := fun t => by
    have h := abs_le.1 (bq' t)
    simp only [hW']
    exact abs_le.2 ⟨by linarith [h.2], by linarith [h.1]⟩
  -- `Y`, `U`, `Z` below a common two-sided bound
  have up : ∀ (f : ℝ → ℝ) (K α : ℝ), PrB f K α (1 - a) → d ≤ α → PrB f K d (1 - a) := by
    intro f K α h hα
    have K0 : 0 ≤ K := by
      have := (abs_nonneg _).trans (h.1 0 le_rfl); rwa [mul_zero, exp_zero, mul_one] at this
    exact ⟨fun t ht => (h.1 t ht).trans (mul_le_mul_of_nonneg_left (exp_le_exp.2
      (mul_le_mul_of_nonpos_right hα ht)) K0), h.2⟩
  have yB' := up _ _ _ yB (by linarith)
  have uB' := up _ _ _ uB (by linarith)
  set ε := min (2 * σ) (1 - a) with hε
  have ε0 : 0 < ε := lt_min (by linarith) (by linarith)
  have e1 : ε ≤ 2 * σ := min_le_left _ _
  have e2 : ε ≤ 1 - a := min_le_right _ _
  have eB : PrB (fun t => exp (-(2 * (d - σ) * t))) 1 (-(2 * (d - σ))) (2 * (d - σ)) :=
    pr_of (fun t => by rw [abs_of_pos (exp_pos _), one_mul, neg_mul])
      (fun t => by rw [abs_of_pos (exp_pos _), one_mul])
  have WfB : ∀ (f g : ℝ → ℝ) (K L : ℝ), PrB f K d (1 - a) → PrB g L d (1 - a) →
      PrB (fun t => exp (-(2 * (d - σ) * t)) * f t * g t) (1 * K * L) ε ε := fun f g K L hf hg =>
    pr_prod (pr_prod (κ := -(2 * (d - σ)) + d) (ε := 2 * (d - σ) + (1 - a)) eB hf le_rfl le_rfl) hg
      (by linarith) (by linarith)
  have iW : ∀ (f g : ℝ → ℝ) (K L : ℝ), Measurable f → Measurable g → PrB f K d (1 - a) → PrB g L d (1 - a) →
      Integrable fun t => W t * f t * g t := by
    intro f g K L mf mg hf hg
    have i := (pr_exp ε0 (((by fun_prop : Measurable fun t => exp (-(2 * (d - σ) * t))).mul mf).mul mg)
      (WfB f g K L hf hg)).1
    refine (i.bdd_mul (c := 1 / δ) (f := fun t => 1 / q t) (measurable_const.div cq.measurable).aestronglyMeasurable
      (.of_forall fun t => ?_)).congr (.of_forall fun t => by simp only [hW, Pi.mul_apply]; ring)
    rw [norm_of_nonneg (div_nonneg zero_le_one (q0 t).le)]
    exact one_div_le_one_div_of_le δ0 (bq t).1
  have i1 : Integrable fun t => W t * Y t ^ 2 :=
    (iW Y Y _ _ cY.measurable cY.measurable yB' yB').congr (.of_forall fun t => by ring)
  have aP : ∀ t, |P t| ≤ C := fun t => by rw [abs_of_pos (PQ t).1]; exact (PQ t).2.1
  have aQ : ∀ t, |Q t| ≤ C := fun t => by rw [abs_of_pos (PQ t).2.2.1]; exact (PQ t).2.2.2
  have iU : Integrable fun t => W t * Q t * Y t * U t :=
    ((iW Y U _ _ cY.measurable cU.measurable yB' uB').bdd_mul cQ.aestronglyMeasurable (.of_forall aQ)).congr
      (.of_forall fun t => by ring)
  have iZ : Integrable fun t => W t * Q t * Y t * Z t :=
    ((iW Y Z _ _ cY.measurable cZ.measurable yB' zB).bdd_mul cQ.aestronglyMeasurable (.of_forall aQ)).congr
      (.of_forall fun t => by ring)
  have iL : Integrable fun t => W t * P t * Y t * Lf 1 Y t :=
    ((iW Y _ _ _ cY.measurable mL yB' (up _ _ _ lB (by linarith))).bdd_mul cP.aestronglyMeasurable
      (.of_forall aP)).congr (.of_forall fun t => by ring)
  obtain ⟨iI, hI⟩ := pr_IO hb hab hs (W := W) (V := fun _ => 0) PQ cP cQ dY cY cS cW dW bW mW' mKa mKb bK i1
    (by simp) iU iL iZ ia ib (by simpa only [add_zero] using sa) (by
      unfold ShortLB at sb
      simpa only [sub_zero, mul_one, add_zero] using sb)
  have Ga := Gamma_pos_of_pos (show (0:ℝ) < 2 - a by linarith)
  set A := Gamma (2 - a) / a with hA
  have A0 : 0 < A := div_pos Ga a0
  set m := fun t => exp (-(2 * (d - σ) * t)) / A with hm
  set F := fun t => m t * (-v * U t ^ 2 / 2 + s₀ * U t * Z t + l * Z t ^ 2 / 2) with hF
  set F' := fun t => m t * (-(2 * (d - σ)) * (-v * U t ^ 2 / 2 + s₀ * U t * Z t + l * Z t ^ 2 / 2)
      - v * U t * (Y t - (1 - d) * U t) + s₀ * ((Y t - (1 - d) * U t) * Z t + U t * (d * Z t - Y t))
      + l * Z t * (d * Z t - Y t)) with hF'
  have dF : ∀ t, HasDerivAt F (F' t) t := fun t => by
    have d1 : HasDerivAt m (m t * -(2 * (d - σ))) t := by
      have d0' : HasDerivAt (fun x => exp (-(2 * (d - σ) * x))) (exp (-(2 * (d - σ) * t)) * -(2 * (d - σ))) t := by
        simpa using (((hasDerivAt_id t).const_mul (2 * (d - σ))).neg).exp
      exact (d0'.div_const A).congr_deriv (by simp only [hm]; ring)
    have h := d1.mul ((((((dU t).pow 2).const_mul (-v)).div_const 2).add (((dU t).const_mul s₀).mul (dZ t))).add
      ((((dZ t).pow 2).const_mul l).div_const 2))
    refine h.congr_deriv ?_
    simp only [hF', Pi.add_apply, Pi.pow_apply, Pi.mul_apply]; ring
  have cF : Continuous F' := by
    have cm : Continuous m := by simp only [hm]; fun_prop
    simp only [hF']; fun_prop
  have lim : Tendsto F atTop (𝓝 0) ∧ Tendsto F atBot (𝓝 0) := by
    have T : ∀ (f g : ℝ → ℝ) (K L : ℝ), Continuous f → Continuous g → PrB f K d (1 - a) → PrB g L d (1 - a) →
        Tendsto (fun t => exp (-(2 * (d - σ) * t)) * f t * g t) atTop (𝓝 0) ∧
        Tendsto (fun t => exp (-(2 * (d - σ) * t)) * f t * g t) atBot (𝓝 0) := fun f g K L cf cg hf hg =>
      (pr_exp ε0 (((by fun_prop : Measurable fun t => exp (-(2 * (d - σ) * t))).mul cf.measurable).mul cg.measurable)
        (WfB f g K L hf hg)).2
    have uu := T U U _ _ cU cU uB' uB'
    have uz := T U Z _ _ cU cZ uB' zB
    have zz := T Z Z _ _ cZ cZ zB zB
    have e : F = fun t => -v / 2 / A * (exp (-(2 * (d - σ) * t)) * U t * U t)
        + s₀ / A * (exp (-(2 * (d - σ) * t)) * U t * Z t) + l / 2 / A * (exp (-(2 * (d - σ) * t)) * Z t * Z t) := by
      funext t; simp only [hF, hm]; ring
    rw [e]
    constructor
    · simpa only [mul_zero, add_zero] using
        ((uu.1.const_mul (-v / 2 / A)).add (uz.1.const_mul (s₀ / A))).add (zz.1.const_mul (l / 2 / A))
    · simpa only [mul_zero, add_zero] using
        ((uu.2.const_mul (-v / 2 / A)).add (uz.2.const_mul (s₀ / A))).add (zz.2.const_mul (l / 2 / A))
  refine pr_energy (c := fun t => m t * (A * (Ka t * Q t / Gamma (2 - a) + Kb t * P t / Gamma (2 - b)
      + (2 * (d - σ) + q' t) / 2) / q t - Cst t))
    iI hI dF cF.locallyIntegrable lim.1 lim.2 le_rfl (fun t => ?_) (fun t => ?_) cY
  · refine mul_pos (div_pos (exp_pos _) A0) (sub_pos.2 ?_)
    rw [lt_div_iff₀ (q0 t), mul_comm]
    exact sign t
  have h := quad t (Y t) (U t) (Z t)
  simp only at h
  have m0 : 0 ≤ m t := (div_pos (exp_pos _) A0).le
  have key := mul_nonneg m0 h
  have eW : W t = m t * A / q t := by
    have := A0.ne'
    simp only [hW, hm]; field_simp
  have eG : (Gamma (2 - a))⁻¹ = (A * a)⁻¹ := by rw [hA, div_mul_cancel₀ _ a0.ne']
  have e : W t * (Ka t * Q t / Gamma (2 - a) + Kb t * P t / Gamma (2 - b) - W' t / 2) * Y t ^ 2
        + (Gamma (2 - a))⁻¹ * (W t * Q t * Y t * (a * (1 - d) * U t - 0))
        - (Gamma (2 - a))⁻¹ * ((1 - a ^ 2) * d) * (W t * Q t * Y t * Z t) + F' t
      = m t * (A * (Ka t * Q t / Gamma (2 - a) + Kb t * P t / Gamma (2 - b) + (2 * (d - σ) + q' t) / 2) / q t - Cst t)
          * Y t ^ 2
        + m t * (Cst t * Y t ^ 2 + v * (1 - σ) * U t ^ 2 + s₀ * (2 * σ - 1) * U t * Z t + l * σ * Z t ^ 2
          + Y t * ((Q t / q t * (1 - d) - v - s₀) * U t + (s₀ - l - Q t / q t * (d * (1 - a ^ 2) / a)) * Z t)) := by
    have eW' : -W' t / 2 = (2 * (d - σ) + q' t) / 2 := by simp only [hW']; ring
    have eK : ∀ K : ℝ, K - W' t / 2 = K + (2 * (d - σ) + q' t) / 2 := fun K => by rw [← eW']; ring
    rw [eK, eG, eW]
    simp only [hF']
    have := (q0 t).ne'
    have := A0.ne'
    have := a0.ne'
    field_simp
    ring
  rw [e]
  exact le_add_of_nonneg_right key
end Smol1
