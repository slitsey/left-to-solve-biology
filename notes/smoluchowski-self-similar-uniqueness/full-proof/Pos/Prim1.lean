import Pos.Defs
/-! Filters, their weighted L² bounds, the coefficient sum and the energy argument. -/
open MeasureTheory Set Filter Topology Real Bio.smoluchowski_self_similar_uniqueness
namespace Smol1

lemma pr_eint {c : ℝ} (hc : 0 < c) :
    IntegrableOn (fun u => exp (-(c * u))) (Ioi 0) ∧ ∫ u in Ioi 0, exp (-(c * u)) = 1 / c := exp_int_Ioi hc

lemma pr_Rf_eq (ρ : ℝ) (f : ℝ → ℝ) (t : ℝ) : Rf ρ f t = exp (ρ * t) * ∫ s in Ioi t, exp (-(ρ * s)) * f s := by
  have h : ∫ y in Ioi 0, exp (-(ρ * (t + y))) * f (t + y) = ∫ s in Ioi t, exp (-(ρ * s)) * f s := by
    have := (measurePreserving_add_left volume t).setIntegral_preimage_emb (measurableEmbedding_addLeft t)
      (fun s => exp (-(ρ * s)) * f s) (Ioi t)
    simpa [preimage_const_add_Ioi] using this
  rw [← h, ← integral_const_mul]
  unfold Rf
  refine setIntegral_congr_fun measurableSet_Ioi fun y _ => ?_
  rw [← mul_assoc, ← exp_add]; congr 2; ring

lemma pr_Rf_int {ρ t : ℝ} {f : ℝ → ℝ} (i : IntegrableOn (fun s => exp (-(ρ * s)) * f s) (Ioi t)) :
    IntegrableOn (fun y => exp (-(ρ * y)) * f (t + y)) (Ioi 0) := by
  have h : IntegrableOn (fun y => exp (-(ρ * (t + y))) * f (t + y)) (Ioi 0) := by
    have := ((measurePreserving_add_left volume t).integrableOn_comp_preimage
      (measurableEmbedding_addLeft t) (f := fun s => exp (-(ρ * s)) * f s) (s := Ioi t)).2 i
    simpa [Function.comp_def, preimage_const_add_Ioi] using this
  refine IntegrableOn.congr_fun (h.const_mul (exp (ρ * t))) (fun y _ => ?_) measurableSet_Ioi
  rw [← mul_assoc, ← exp_add]; congr 2; ring

lemma pr_Rf_deriv {ρ : ℝ} {f : ℝ → ℝ} (cf : Continuous f)
    (i : ∀ t, IntegrableOn (fun s => exp (-(ρ * s)) * f s) (Ioi t)) (t : ℝ) :
    HasDerivAt (Rf ρ f) (ρ * Rf ρ f t - f t) t := by
  have cg : Continuous fun s => exp (-(ρ * s)) * f s := by fun_prop
  have e : Rf ρ f = fun x => exp (ρ * x) * ((∫ s in Ioi 0, exp (-(ρ * s)) * f s) - ∫ s in (0:ℝ)..x, exp (-(ρ * s)) * f s) := by
    funext x
    rw [pr_Rf_eq, ← intervalIntegral.integral_interval_add_Ioi (i 0) (i x)]; ring
  have d1 : HasDerivAt (fun x => exp (ρ * x)) (exp (ρ * t) * ρ) t := by
    simpa using ((hasDerivAt_id t).const_mul ρ).exp
  have d2 := (cg.integral_hasStrictDerivAt 0 t).hasDerivAt.const_sub (∫ s in Ioi 0, exp (-(ρ * s)) * f s)
  have d := d1.mul d2
  have v : exp (ρ * t) * ρ * ((∫ s in Ioi 0, exp (-(ρ * s)) * f s) - ∫ s in (0:ℝ)..t, exp (-(ρ * s)) * f s)
      + exp (ρ * t) * -(exp (-(ρ * t)) * f t) = ρ * Rf ρ f t - f t := by
    have h1 : exp (ρ * t) * exp (-(ρ * t)) = 1 := by rw [← exp_add, add_neg_cancel, exp_zero]
    have h2 := congrFun e t
    rw [h2]; linear_combination (-(f t)) * h1
  rw [v] at d
  rw [e] at d ⊢
  exact d

lemma pr_Lf_eq (ρ : ℝ) (f : ℝ → ℝ) (t : ℝ) : Lf ρ f t = Rf ρ (fun s => f (-s)) (-t) := by
  unfold Lf Rf
  refine setIntegral_congr_fun measurableSet_Ioi fun y _ => ?_
  simp only
  congr 2; ring

lemma pr_Lf_deriv {ρ : ℝ} {f : ℝ → ℝ} (cf : Continuous f)
    (i : ∀ t, IntegrableOn (fun s => exp (-(ρ * s)) * f (-s)) (Ioi t)) (t : ℝ) :
    HasDerivAt (Lf ρ f) (f t - ρ * Lf ρ f t) t := by
  have d := (pr_Rf_deriv (f := fun s => f (-s)) (by fun_prop) i (-t)).comp t (hasDerivAt_neg t)
  have e : Lf ρ f = Rf ρ (fun s => f (-s)) ∘ Neg.neg := funext fun x => pr_Lf_eq ρ f x
  rw [e]
  refine d.congr_deriv ?_
  simp only [Function.comp, neg_neg]; ring

/-- `Y - ρ R Y = -R Y'` -/
lemma pr_Rf_ibp {ρ t : ℝ} {Y Y' : ℝ → ℝ} (dY : ∀ s, HasDerivAt Y (Y' s) s)
    (i : IntegrableOn (fun s => exp (-(ρ * s)) * Y s) (Ioi t))
    (i' : IntegrableOn (fun s => exp (-(ρ * s)) * Y' s) (Ioi t)) :
    Y t - ρ * Rf ρ Y t = -Rf ρ Y' t := by
  have d : ∀ s, HasDerivAt (fun s => exp (-(ρ * s)) * Y s) (exp (-(ρ * s)) * Y' s - ρ * (exp (-(ρ * s)) * Y s)) s := by
    intro s
    have d1 : HasDerivAt (fun x => exp (-(ρ * x))) (exp (-(ρ * s)) * -ρ) s := by
      simpa using (((hasDerivAt_id s).const_mul ρ).neg).exp
    exact (d1.mul (dY s)).congr_deriv (by ring)
  have id : IntegrableOn (fun s => exp (-(ρ * s)) * Y' s - ρ * (exp (-(ρ * s)) * Y s)) (Ioi t) :=
    i'.sub (i.const_mul ρ)
  have l := tendsto_zero_of_hasDerivAt_of_integrableOn_Ioi (a := t) (fun s _ => d s) id i
  have h := integral_Ioi_of_hasDerivAt_of_tendsto' (a := t) (fun s _ => d s) id l
  rw [integral_sub i' (i.const_mul ρ), integral_const_mul] at h
  have h1 : exp (ρ * t) * exp (-(ρ * t)) = 1 := by rw [← exp_add, add_neg_cancel, exp_zero]
  rw [pr_Rf_eq, pr_Rf_eq]
  linear_combination (exp (ρ * t)) * h - (Y t) * h1

lemma pr_Rf_meas (ρ : ℝ) {f : ℝ → ℝ} (mf : Measurable f) : Measurable (Rf ρ f) := by
  have : StronglyMeasurable (Function.uncurry fun t y : ℝ => exp (-(ρ * y)) * f (t + y)) := by
    apply Measurable.stronglyMeasurable
    unfold Function.uncurry; fun_prop
  exact (this.integral_prod_right (ν := volume.restrict (Ioi 0))).measurable

/-- `∫ e^{-cy} g(t+y)` is bounded on `L²` by `1/c` -/
lemma pr_fut {c : ℝ} (hc : 0 < c) {g : ℝ → ℝ} (mg : Measurable g) (g0 : ∀ t, 0 ≤ g t) (i2 : Integrable fun t => g t ^ 2) :
    (∀ t, IntegrableOn (fun y => exp (-(c * y)) * g (t + y)) (Ioi 0)) ∧
    ∃ G : ℝ → ℝ, Integrable G ∧ (∀ t, (∫ y in Ioi 0, exp (-(c * y)) * g (t + y)) ^ 2 ≤ G t) ∧
      ∫ t, G t = (∫ t, g t ^ 2) / c ^ 2 := by
  have E := pr_eint hc
  have s2 : ∀ t, IntegrableOn (fun y => exp (-(c * y)) * g (t + y) ^ 2) (Ioi 0) := fun t => by
    refine ((i2.comp_add_left t).integrableOn (s := Ioi 0)).mono' (Measurable.aestronglyMeasurable (by fun_prop))
      ((ae_restrict_iff' measurableSet_Ioi).2 (.of_forall fun y (hy : 0 < y) => ?_))
    rw [norm_of_nonneg (mul_nonneg (exp_pos _).le (sq_nonneg _))]
    exact mul_le_of_le_one_left (sq_nonneg _) (exp_le_one_iff.2 (by nlinarith))
  have s1 : ∀ t, IntegrableOn (fun y => exp (-(c * y)) * g (t + y)) (Ioi 0) := fun t => by
    refine (E.1.add (s2 t)).mono' (Measurable.aestronglyMeasurable (by fun_prop)) (.of_forall fun y => ?_)
    rw [norm_of_nonneg (mul_nonneg (exp_pos _).le (g0 _))]
    simp only [Pi.add_apply]
    nlinarith [mul_nonneg (exp_pos (-(c * y))).le (sq_nonneg (g (t + y) - 1)),
      mul_nonneg (exp_pos (-(c * y))).le (g0 (t + y))]
  refine ⟨s1, fun t => (∫ y in Ioi 0, exp (-(c * y)) * g (t + y) ^ 2) / c, ?_⟩
  have H : Integrable (Function.uncurry fun y t : ℝ => exp (-(c * y)) * g (t + y) ^ 2)
      ((volume.restrict (Ioi 0)).prod volume) := by
    refine (integrable_prod_iff (Measurable.aestronglyMeasurable (by unfold Function.uncurry; fun_prop))).2
      ⟨.of_forall fun y => by exact (i2.comp_add_right y).const_mul (exp (-(c * y))), ?_⟩
    refine (E.1.mul_const (∫ t, g t ^ 2)).congr (.of_forall fun y => ?_)
    simp only [Function.uncurry, norm_mul, norm_of_nonneg (exp_pos _).le, norm_pow, norm_of_nonneg (g0 _),
      integral_const_mul]
    rw [integral_add_right_eq_self (fun t => g t ^ 2) y]
  refine ⟨?_, fun t => ?_, ?_⟩
  · exact (H.integral_prod_right).div_const c
  · have k : ∀ l : ℝ, 0 ≤ (∫ y in Ioi 0, exp (-(c * y)) * g (t + y) ^ 2)
        - 2 * l * (∫ y in Ioi 0, exp (-(c * y)) * g (t + y)) + l ^ 2 * (1 / c) := fun l => by
      have h0 : 0 ≤ ∫ y in Ioi 0, (exp (-(c * y)) * g (t + y) ^ 2 - 2 * l * (exp (-(c * y)) * g (t + y))
          + l ^ 2 * exp (-(c * y))) := integral_nonneg fun y => by
        have := mul_nonneg (exp_pos (-(c * y))).le (sq_nonneg (g (t + y) - l))
        simp only [Pi.zero_apply]; nlinarith
      have a1 : IntegrableOn (fun y => exp (-(c * y)) * g (t + y) ^ 2 - 2 * l * (exp (-(c * y)) * g (t + y))) (Ioi 0) :=
        (s2 t).sub ((s1 t).const_mul _)
      rw [integral_add a1 (E.1.const_mul _), integral_sub (s2 t) ((s1 t).const_mul _), integral_const_mul,
        integral_const_mul, E.2] at h0
      exact h0
    have := k (c * ∫ y in Ioi 0, exp (-(c * y)) * g (t + y))
    rw [le_div_iff₀ hc]
    have e : ∀ F : ℝ, (c * F) ^ 2 * (1 / c) = c * F ^ 2 := fun F => by field_simp
    rw [e] at this
    nlinarith
  · have sw := integral_integral_swap H
    rw [integral_div, ← sw]
    have : ∀ y : ℝ, ∫ t, exp (-(c * y)) * g (t + y) ^ 2 = exp (-(c * y)) * ∫ t, g t ^ 2 := fun y => by
      rw [integral_const_mul, integral_add_right_eq_self (fun t => g t ^ 2) y]
    rw [integral_congr_ae (.of_forall this), integral_mul_const, E.2]
    field_simp

/-- `Σ h_i(j)/(i+δ) < ∞` -/
lemma pr_hc {j δ : ℝ} (j0 : 0 < j) (j1 : j < 1) (δ0 : 0 < δ) :
    (∀ i : ℕ, 0 ≤ hc j (i + 1)) ∧ Summable (fun i : ℕ => hc j (i + 1) / (i + δ)) := by
  have h0 : ∀ i : ℕ, 0 ≤ hc j (i + 1) := fun i => (hc_sign (by linarith) j1 i).1 j0.le
  refine ⟨h0, ?_⟩
  set p : ℕ → ℝ := fun n => ∏ i ∈ Finset.range n, ((i:ℝ) + j) / (i + 1) with hp
  have p0 : ∀ n, 0 ≤ p n := fun n => Finset.prod_nonneg fun i _ => div_nonneg (by positivity) (by positivity)
  have ps : ∀ n, p (n + 1) = p n * ((n + j) / (n + 1)) := fun n => Finset.prod_range_succ _ _
  have tel : ∀ n : ℕ, p n - p (n + 1) = (1 - j) * (p n / (n + 1)) := fun n => by
    rw [ps]; have : (n:ℝ) + 1 ≠ 0 := by positivity
    field_simp; ring
  have S : Summable (fun n : ℕ => p n / (n + 1)) := by
    refine summable_of_sum_range_le (c := 1 / (1 - j)) (fun n => div_nonneg (p0 n) (by positivity)) fun n => ?_
    rw [le_div_iff₀ (by linarith), mul_comm, Finset.mul_sum]
    simp only [← tel]
    rw [Finset.sum_range_sub']
    have : p 0 = 1 := Finset.prod_range_zero _
    linarith [p0 n]
  set d := min δ 1 with hd
  have d0 : 0 < d := lt_min δ0 one_pos
  refine (S.mul_left (2 / d)).of_nonneg_of_le (fun i => div_nonneg (h0 i) (by positivity)) fun i => ?_
  have i0 : (0:ℝ) ≤ i := i.cast_nonneg
  have a1 : hc j (i + 1) ≤ 2 * p i := by
    have e : hc j (i + 1) = (1 - j) * (1 + j / (((i + 1 : ℕ) : ℝ) + 1)) * p (i + 1) := rfl
    have q : j / (((i + 1 : ℕ) : ℝ) + 1) ≤ 1 := by
      rw [div_le_one (by positivity)]; push_cast; linarith
    have q0 : 0 ≤ j / (((i + 1 : ℕ) : ℝ) + 1) := div_nonneg j0.le (by positivity)
    have r : p (i + 1) ≤ p i := by
      rw [ps]; exact mul_le_of_le_one_right (p0 i) ((div_le_one (by positivity)).2 (by linarith))
    rw [e]
    exact mul_le_mul (by nlinarith) r (p0 _) (by norm_num)
  have a2 : d * ((i:ℝ) + 1) ≤ i + δ := by
    have := min_le_left δ 1; have := min_le_right δ 1
    nlinarith
  calc hc j (i + 1) / (i + δ) ≤ 2 * p i / (d * (i + 1)) :=
        div_le_div₀ (mul_nonneg two_pos.le (p0 i)) a1 (by positivity) a2
    _ = 2 / d * (p i / (i + 1)) := by rw [div_mul_div_comm]

/-- `N = I + F' ≥ c Y²`, `∫ I ≤ 0` and `F` has the right limits: then `Y = 0` -/
lemma pr_energy {I F F' c Y : ℝ → ℝ} {L : ℝ} (iI : Integrable I) (hI : ∫ t, I t ≤ 0)
    (dF : ∀ t, HasDerivAt F (F' t) t) (iF : LocallyIntegrable F') (top : Tendsto F atTop (𝓝 0))
    (bot : Tendsto F atBot (𝓝 L)) (L0 : 0 ≤ L) (c0 : ∀ t, 0 < c t) (N : ∀ t, c t * Y t ^ 2 ≤ I t + F' t)
    (cY : Continuous Y) : Y = 0 := by
  have n0 : ∀ t, 0 ≤ I t + F' t := fun t => (mul_nonneg (c0 t).le (sq_nonneg _)).trans (N t)
  have li : ∀ a b : ℝ, IntervalIntegrable (fun t => I t + F' t) volume a b := fun a b =>
    iI.intervalIntegrable.add (iF.integrableOn_isCompact isCompact_uIcc).intervalIntegrable
  have e : ∀ T : ℝ, ∫ t in (-T)..T, (I t + F' t) = (∫ t in (-T)..T, I t) + (F T - F (-T)) := fun T => by
    have f := (iF.integrableOn_isCompact (isCompact_uIcc (a := -T) (b := T))).intervalIntegrable
    rw [intervalIntegral.integral_add iI.intervalIntegrable f,
      intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => dF t) f]
  have lim : Tendsto (fun T : ℝ => ∫ t in (-T)..T, (I t + F' t)) atTop (𝓝 ((∫ t, I t) + (0 - L))) := by
    simp only [e]
    exact (intervalIntegral_tendsto_integral iI tendsto_neg_atTop_atBot tendsto_id).add
      (top.sub (bot.comp tendsto_neg_atTop_atBot))
  have z : ∀ T : ℝ, 0 ≤ T → ∫ t in (-T)..T, (I t + F' t) = 0 := fun T T0 => by
    refine le_antisymm ?_ (intervalIntegral.integral_nonneg (by linarith) fun t _ => n0 t)
    have : ∫ t in (-T)..T, (I t + F' t) ≤ (∫ t, I t) + (0 - L) := by
      refine ge_of_tendsto lim ((eventually_ge_atTop T).mono fun S hS => ?_)
      exact intervalIntegral.integral_mono_interval (by linarith) (by linarith) hS (.of_forall n0) (li _ _)
    linarith
  have ae : ∀ k : ℕ, ∀ᵐ t, t ∈ Ioc (-(k:ℝ)) k → Y t = 0 := fun k => by
    have k0 : (0:ℝ) ≤ k := k.cast_nonneg
    have h := (intervalIntegral.integral_eq_zero_iff_of_le_of_nonneg_ae (by linarith) (.of_forall n0) (li _ _)).1 (z k k0)
    have h' := (ae_restrict_iff' measurableSet_Ioc).1 h
    filter_upwards [h'] with t ht m
    have := (N t).trans (ht m).le
    have : Y t ^ 2 ≤ 0 := by
      by_contra hh
      exact absurd this (not_le.2 (mul_pos (c0 t) (not_le.1 hh)))
    exact pow_eq_zero_iff two_ne_zero |>.1 (le_antisymm this (sq_nonneg _))
  refine (Continuous.ae_eq_iff_eq volume cY continuous_const).1 ?_
  filter_upwards [ae_all_iff.2 ae] with t ht
  obtain ⟨k, hk⟩ := exists_nat_gt |t|
  have := abs_lt.1 hk
  exact ht k ⟨this.1, this.2.le⟩
end Smol1
