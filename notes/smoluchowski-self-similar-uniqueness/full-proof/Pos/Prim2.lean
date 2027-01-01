import Pos.Prim1
/-! The short averages (R0) and the two primitive tests. -/
open MeasureTheory Set Filter Topology Real Bio.smoluchowski_self_similar_uniqueness
namespace Smol1

lemma pr_w {ρ c : ℝ} (hc : 0 < c) {M f : ℝ → ℝ} (mM : Measurable M) (M0 : ∀ t, 0 < M t)
    (hw : ∀ t y, 0 < y → M t ≤ M (t + y) * exp (2 * (ρ - c) * y)) (mf : Measurable f)
    (i2 : Integrable fun t => M t * f t ^ 2) :
    (∀ t, IntegrableOn (fun s => exp (-(ρ * s)) * f s) (Ioi t)) ∧
    Integrable (fun t => M t * Rf ρ f t ^ 2) ∧ ∫ t, M t * Rf ρ f t ^ 2 ≤ (∫ t, M t * f t ^ 2) / c ^ 2 := by
  have e2 : ∀ t, (sqrt (M t) * |f t|) ^ 2 = M t * f t ^ 2 := fun t => by
    rw [mul_pow, sq_sqrt (M0 t).le, sq_abs]
  have g2 : (fun t => (sqrt (M t) * |f t|) ^ 2) = fun t => M t * f t ^ 2 := funext e2
  obtain ⟨s1, G, iG, bG, eG⟩ := pr_fut hc (g := fun t => sqrt (M t) * |f t|) (mM.sqrt.mul (by simpa using mf.abs))
    (fun t => mul_nonneg (sqrt_nonneg _) (abs_nonneg _)) (g2 ▸ i2)
  rw [g2] at eG
  have pt : ∀ t y, 0 < y → sqrt (M t) * |exp (-(ρ * y)) * f (t + y)|
      ≤ exp (-(c * y)) * (sqrt (M (t + y)) * |f (t + y)|) := fun t y hy => by
    have h1 : sqrt (M t) ≤ sqrt (M (t + y)) * exp ((ρ - c) * y) := by
      refine (sqrt_le_sqrt (hw t y hy)).trans_eq ?_
      rw [sqrt_mul (M0 _).le, show exp (2 * (ρ - c) * y) = exp ((ρ - c) * y) ^ 2 by
        rw [← exp_nat_mul]; congr 1; push_cast; ring, sqrt_sq (exp_pos _).le]
    rw [abs_mul, abs_of_pos (exp_pos _)]
    refine (mul_le_mul_of_nonneg_right h1 (mul_nonneg (exp_pos _).le (abs_nonneg _))).trans_eq ?_
    have : exp ((ρ - c) * y) * exp (-(ρ * y)) = exp (-(c * y)) := by rw [← exp_add]; congr 1; ring
    rw [← this]; ring
  have s : ∀ t, IntegrableOn (fun y => exp (-(ρ * y)) * f (t + y)) (Ioi 0) := fun t => by
    have m0 := sqrt_pos.2 (M0 t)
    refine ((s1 t).div_const (sqrt (M t))).mono' (Measurable.aestronglyMeasurable (by fun_prop))
      ((ae_restrict_iff' measurableSet_Ioi).2 (.of_forall fun y hy => ?_))
    rw [le_div_iff₀ m0, mul_comm, norm_eq_abs]
    exact pt t y hy
  have b : ∀ t, M t * Rf ρ f t ^ 2 ≤ G t := fun t => by
    refine le_trans ?_ (bG t)
    have h : sqrt (M t) * |Rf ρ f t| ≤ ∫ y in Ioi 0, exp (-(c * y)) * (sqrt (M (t + y)) * |f (t + y)|) := by
      refine (mul_le_mul_of_nonneg_left (abs_integral_le_integral_abs) (sqrt_nonneg _)).trans ?_
      rw [← integral_const_mul]
      exact setIntegral_mono_on ((s t).abs.const_mul _) (s1 t) measurableSet_Ioi fun y hy => pt t y hy
    have := pow_le_pow_left₀ (mul_nonneg (sqrt_nonneg _) (abs_nonneg _)) h 2
    rwa [mul_pow, sq_sqrt (M0 t).le, sq_abs] at this
  have iR : Integrable (fun t => M t * Rf ρ f t ^ 2) :=
    iG.mono' (mM.mul ((pr_Rf_meas ρ mf).pow_const 2)).aestronglyMeasurable (.of_forall fun t => by
      rw [norm_of_nonneg (mul_nonneg (M0 t).le (sq_nonneg _))]; exact b t)
  refine ⟨fun t => ?_, iR, (integral_mono iR iG b).trans_eq eG⟩
  have h : IntegrableOn (fun y => exp (-(ρ * (t + y))) * f (t + y)) (Ioi 0) := by
    refine IntegrableOn.congr_fun ((s t).const_mul (exp (-(ρ * t)))) (fun y _ => ?_) measurableSet_Ioi
    rw [← mul_assoc, ← exp_add]; congr 2; ring
  have := (measurePreserving_add_left volume t).integrableOn_comp_preimage
    (measurableEmbedding_addLeft t) (f := fun s => exp (-(ρ * s)) * f s) (s := Ioi t)
  refine this.1 ?_
  simpa [Function.comp_def, preimage_const_add_Ioi] using h

lemma pr_pair {M u v : ℝ → ℝ} {c : ℝ} (c0 : 0 < c) (mM : Measurable M) (M0 : ∀ t, 0 < M t) (mu : Measurable u)
    (mv : Measurable v) (iu : Integrable fun t => M t * u t ^ 2) (iv : Integrable fun t => M t * v t ^ 2) :
    Integrable (fun t => M t * u t * v t) ∧
      ∫ t, ‖M t * u t * v t‖ ≤ ((∫ t, M t * u t ^ 2) / c + c * ∫ t, M t * v t ^ 2) / 2 := by
  have b : ∀ t, ‖M t * u t * v t‖ ≤ (M t * u t ^ 2 / c + c * (M t * v t ^ 2)) / 2 := fun t => by
    have h : |u t * v t| ≤ (u t ^ 2 / c + c * v t ^ 2) / 2 := by
      have e : (u t ^ 2 / c + c * v t ^ 2) / 2 = (|u t| - c * |v t|) ^ 2 / (2 * c) + |u t| * |v t| := by
        rw [← sq_abs (u t), ← sq_abs (v t)]; field_simp; ring
      rw [abs_mul, e]
      have : 0 ≤ (|u t| - c * |v t|) ^ 2 / (2 * c) := by positivity
      linarith
    rw [norm_eq_abs, mul_assoc, abs_mul, abs_of_pos (M0 t)]
    refine (mul_le_mul_of_nonneg_left h (M0 t).le).trans_eq ?_
    ring
  have ib : Integrable fun t => (M t * u t ^ 2 / c + c * (M t * v t ^ 2)) / 2 :=
    ((iu.div_const c).add (iv.const_mul c)).div_const 2
  have i := ib.mono' ((mM.mul mu).mul mv).aestronglyMeasurable (.of_forall b)
  refine ⟨i, (integral_mono i.norm ib b).trans_eq ?_⟩
  rw [integral_div, integral_add (iu.div_const c) (iv.const_mul c), integral_div, integral_const_mul]

lemma pr_tsum {F : ℕ → ℝ → ℝ} (i : ∀ n, Integrable (F n)) (b : ℕ → ℝ) (sb : Summable b) (h : ∀ n, ∫ t, ‖F n t‖ ≤ b n) :
    Integrable (fun t => ∑' n, F n t) ∧ HasSum (fun n => ∫ t, F n t) (∫ t, ∑' n, F n t) := by
  have s : Summable fun n => ∫ t, ‖F n t‖ := sb.of_nonneg_of_le (fun n => integral_nonneg fun t => norm_nonneg _) h
  refine ⟨?_, hasSum_integral_of_summable_integral_norm i s⟩
  have m : AEStronglyMeasurable (fun t => ∑' n, F n t) volume :=
    (AEMeasurable.tsum fun n => (i n).aemeasurable).aestronglyMeasurable
  refine ⟨m, ?_⟩
  refine lt_of_le_of_lt (lintegral_mono fun t => enorm_tsum_le_tsum_enorm) ?_
  rw [lintegral_tsum fun n => (i n).aestronglyMeasurable.enorm]
  have e : ∀ n, ∫⁻ t, ‖F n t‖ₑ = ENNReal.ofReal (∫ t, ‖F n t‖) := fun n =>
    (ofReal_integral_norm_eq_lintegral_enorm (i n)).symm
  simp only [e]
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun n => integral_nonneg fun t => norm_nonneg _) s]
  exact ENNReal.ofReal_lt_top

/-- everything about the two short averages -/
lemma pr_short {j τ : ℝ} (j0 : 0 < j) (j1 : j < 1) (τ0 : 0 ≤ τ) (τ1 : τ < 1) {M M' Y Y' : ℝ → ℝ} {δ : ℝ} (δ0 : 0 < δ)
    (M0 : ∀ t, 0 < M t) (dM : ∀ t, HasDerivAt M (M t * M' t) t) (dY : ∀ t, HasDerivAt Y (Y' t) t)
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
      ≤ ∫ t, M t * Y t * ∑' i : ℕ, hc j (i + 1) * (Y t - (i + 1 + τ) * Rf (i + 1 + τ) Y t) := by
  have cM : Continuous M := continuous_iff_continuousAt.2 fun t => (dM t).continuousAt
  have cY : Continuous Y := continuous_iff_continuousAt.2 fun t => (dY t).continuousAt
  have mM := cM.measurable
  have mY := cY.measurable
  have mM' : Measurable M' := by
    have : M' = fun t => deriv M t / M t := funext fun t => by
      rw [(dM t).deriv, mul_div_cancel_left₀ _ (M0 t).ne']
    rw [this]; exact (measurable_deriv M).div mM
  have mY' : Measurable Y' := by
    have : Y' = deriv Y := funext fun t => (dY t).deriv.symm
    rw [this]; exact measurable_deriv Y
  have hb : ∀ t, |M' t / 2| ≤ 2 := fun t => abs_le.2 ⟨by linarith [g2 t], by linarith [g1 t]⟩
  have mono : ∀ (c : ℝ), (∀ t, -c ≤ M' t / 2) → ∀ t y, 0 < y → M t ≤ M (t + y) * exp (2 * c * y) := by
    intro c hc t y hy
    have d : ∀ s, HasDerivAt (fun s => M s * exp (2 * c * s)) (M s * exp (2 * c * s) * (M' s + 2 * c)) s := fun s => by
      have d1 : HasDerivAt (fun x => exp (2 * c * x)) (exp (2 * c * s) * (2 * c)) s := by
        simpa using ((hasDerivAt_id s).const_mul (2 * c)).exp
      exact ((dM s).mul d1).congr_deriv (by ring)
    have mon := monotone_of_hasDerivAt_nonneg d fun s =>
      mul_nonneg (mul_nonneg (M0 s).le (exp_pos _).le) (by linarith [hc s])
    have h := mon (show t ≤ t + y by linarith)
    simp only at h
    rw [show 2 * c * (t + y) = 2 * c * t + 2 * c * y by ring, exp_add] at h
    refine le_of_mul_le_mul_right (h.trans_eq ?_) (exp_pos (2 * c * t))
    ring
  have mono' : ∀ (c : ℝ), (∀ t, M' t / 2 ≤ c) → ∀ t y, 0 < y → M t ≤ M (t - y) * exp (2 * c * y) := by
    intro c hc t y hy
    have d : ∀ s, HasDerivAt (fun s => M s * exp (-(2 * c * s))) (M s * exp (-(2 * c * s)) * (M' s - 2 * c)) s := fun s => by
      have d1 : HasDerivAt (fun x => exp (-(2 * c * x))) (exp (-(2 * c * s)) * -(2 * c)) s := by
        simpa using (((hasDerivAt_id s).const_mul (2 * c)).neg).exp
      exact ((dM s).mul d1).congr_deriv (by ring)
    have mon := antitone_of_hasDerivAt_nonpos d fun s =>
      mul_nonpos_of_nonneg_of_nonpos (mul_nonneg (M0 s).le (exp_pos _).le) (by linarith [hc s])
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
    have d : ∀ t, HasDerivAt (fun t => M t * u t ^ 2 / 2)
        (M t * (κ + M' t / 2) * u t ^ 2 + σ * (M t * Y t * u t)) t := fun t =>
      (((dM t).mul ((du t).pow 2)).div_const 2).congr_deriv (by simp only [Pi.pow_apply]; ring)
    have h := integral_eq_zero_of_hasDerivAt_of_integrable d (ik.add (iyu.const_mul σ)) (iu.div_const 2)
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
  refine ⟨mM', ⟨iA, iYA, dA, eqA⟩, ?_, sG.1, sH.1, sH1.1, ?_, hasSum_le le sH.2 sG.2⟩
  · have h0 := iB 0; have h1 := iYB 0; have h2 := dB 0; have h3 := eqB 0
    simp only [eB0, Nat.cast_zero, zero_add] at h0 h1 h2 h3
    exact ⟨h0, h1, h2, h3⟩
  · have a := (hasSum_nat_add_iff' 1).2 sG.2
    rw [Finset.sum_range_one, G0] at a
    have := hasSum_le (fun i => le (i + 1)) sH1.2 a
    linarith

/-- short averages: the general lower coefficient (R0) -/
theorem short_basic {j τ : ℝ} (j0 : 0 < j) (j1 : j < 1) (τ0 : 0 ≤ τ) (τ1 : τ < 1) {M M' Y Y' : ℝ → ℝ} {δ : ℝ} (δ0 : 0 < δ)
    (M0 : ∀ t, 0 < M t) (dM : ∀ t, HasDerivAt M (M t * M' t) t) (dY : ∀ t, HasDerivAt Y (Y' t) t)
    (g1 : ∀ t, δ ≤ 1 - τ - M' t / 2) (g2 : ∀ t, δ ≤ 1 + τ + M' t / 2)
    (i1 : Integrable fun t => M t * Y t ^ 2) (i2 : Integrable fun t => M t * Y' t ^ 2) :
    ShortLB j τ M (fun t => 1 - j ^ 2 - j + ∑' i : ℕ, hc j (i + 1) * (M' t / 2) / (i + 1 + τ + M' t / 2)) Y := by
  obtain ⟨_, ⟨iA, iYA, _, eqA⟩, _, iS, iT, _, _, le⟩ := pr_short j0 j1 τ0 τ1 δ0 M0 dM dY g1 g2 i1 i2
  have A0 : 0 ≤ ∫ t, M t * Y t * Lf (1 - τ) Y t := by
    rw [eqA]
    exact integral_nonneg fun t => mul_nonneg (mul_nonneg (M0 t).le (δ0.le.trans (g1 t))) (sq_nonneg _)
  unfold ShortLB
  have a := i1.const_mul (1 - j ^ 2 - j)
  have b := iYA.const_mul (j * (1 - τ))
  have l : ∫ t, M t * (1 - j ^ 2 - j + ∑' i : ℕ, hc j (i + 1) * (M' t / 2) / (i + 1 + τ + M' t / 2)) * Y t ^ 2
      = (1 - j ^ 2 - j) * (∫ t, M t * Y t ^ 2)
        + ∫ t, M t * Y t ^ 2 * ∑' i : ℕ, hc j (i + 1) * (M' t / 2) / (i + 1 + τ + M' t / 2) := by
    rw [← integral_const_mul, ← integral_add a iT]; congr 1; funext t; ring
  have r : ∫ t, M t * Y t * ((1 - j ^ 2 - j) * Y t + j * (1 - τ) * Lf (1 - τ) Y t
        + ∑' i : ℕ, hc j (i + 1) * (Y t - (i + 1 + τ) * Rf (i + 1 + τ) Y t))
      = (1 - j ^ 2 - j) * (∫ t, M t * Y t ^ 2) + j * (1 - τ) * (∫ t, M t * Y t * Lf (1 - τ) Y t)
        + ∫ t, M t * Y t * ∑' i : ℕ, hc j (i + 1) * (Y t - (i + 1 + τ) * Rf (i + 1 + τ) Y t) := by
    rw [← integral_const_mul, ← integral_const_mul]
    have ab := a.add b
    erw [← integral_add a b, ← integral_add ab iS]
    congr 1; funext t; simp only [Pi.add_apply]; ring
  rw [l, r]
  have := mul_nonneg (mul_nonneg j0.le (sub_pos.2 τ1).le) A0
  linarith

/-- the short sum pairs integrably with `M Y` (R0, PRIMITIVE-LEMMA 2) -/
theorem short_int {j τ : ℝ} (j0 : 0 < j) (j1 : j < 1) (τ0 : 0 ≤ τ) (τ1 : τ < 1) {M M' Y Y' : ℝ → ℝ} {δ : ℝ} (δ0 : 0 < δ)
    (M0 : ∀ t, 0 < M t) (dM : ∀ t, HasDerivAt M (M t * M' t) t) (dY : ∀ t, HasDerivAt Y (Y' t) t)
    (g1 : ∀ t, δ ≤ 1 - τ - M' t / 2) (g2 : ∀ t, δ ≤ 1 + τ + M' t / 2)
    (i1 : Integrable fun t => M t * Y t ^ 2) (i2 : Integrable fun t => M t * Y' t ^ 2) :
    Integrable fun t => M t * Y t * ∑' i : ℕ, hc j (i + 1) * (Y t - (i + 1 + τ) * Rf (i + 1 + τ) Y t) :=
  (pr_short j0 j1 τ0 τ1 δ0 M0 dM dY g1 g2 i1 i2).2.2.2.1

theorem short_paired {j τ ξ η θ : ℝ} (j0 : 0 < j) (j1 : j < 1) (τ0 : 0 ≤ τ) (τ1 : τ < 1) (ξ0 : 0 < ξ) (η0 : 0 < η)
    {M M' Y Y' : ℝ → ℝ} {δ : ℝ} (δ0 : 0 < δ) (M0 : ∀ t, 0 < M t) (dM : ∀ t, HasDerivAt M (M t * M' t) t)
    (dY : ∀ t, HasDerivAt Y (Y' t) t) (g1 : ∀ t, δ ≤ 1 - τ - M' t / 2) (g2 : ∀ t, δ ≤ 1 + τ + M' t / 2)
    (det : ∀ t, δ ≤ ξ * (1 - (τ + M' t / 2)) * (η * (1 + (τ + M' t / 2))) - (θ * (τ + M' t / 2)) ^ 2)
    (i1 : Integrable fun t => M t * Y t ^ 2) (i2 : Integrable fun t => M t * Y' t ^ 2) :
    ShortLB j τ M (fun t => 1 - j ^ 2 - j * (1 - hc j 1 / j + loss j τ (τ + M' t / 2) ξ η θ)
      + ∑' i : ℕ, hc j (i + 2) * (M' t / 2) / (i + 2 + τ + M' t / 2)) Y := by
  obtain ⟨mM', ⟨iA, iYA, dA, eqA⟩, ⟨iB, iYB, dB, eqB⟩, iS, _, iT, le, _⟩ :=
    pr_short j0 j1 τ0 τ1 δ0 M0 dM dY g1 g2 i1 i2
  have cM : Continuous M := continuous_iff_continuousAt.2 fun t => (dM t).continuousAt
  have cY : Continuous Y := continuous_iff_continuousAt.2 fun t => (dY t).continuousAt
  have mA : Measurable (Lf (1 - τ) Y) := (continuous_iff_continuousAt.2 fun t => (dA t).continuousAt).measurable
  have mB : Measurable (Rf (1 + τ) Y) := (continuous_iff_continuousAt.2 fun t => (dB t).continuousAt).measurable
  have mM := cM.measurable
  set A := Lf (1 - τ) Y with hA
  set B := Rf (1 + τ) Y with hB
  set J := hc j 1 / j with hJ
  have hJ1 : hc j 1 = j * J := by rw [hJ, mul_div_cancel₀ _ j0.ne']
  have gb : ∀ t, |τ + M' t / 2| ≤ 1 := fun t => abs_le.2 ⟨by linarith [g2 t], by linarith [g1 t]⟩
  set l : ℝ → ℝ := fun t => loss j τ (τ + M' t / 2) ξ η θ with hl
  set U := (1 - τ - ξ - θ) / 2 with hU
  set V := (-(J * (1 + τ)) - η + θ) / 2 with hV
  have el : ∀ t, l t = (η * (1 + (τ + M' t / 2)) * U ^ 2 + ξ * (1 - (τ + M' t / 2)) * V ^ 2
      - 2 * (θ * (τ + M' t / 2)) * U * V)
      / (ξ * (1 - (τ + M' t / 2)) * (η * (1 + (τ + M' t / 2))) - (θ * (τ + M' t / 2)) ^ 2) := fun t => rfl
  have ml : Measurable l := by
    rw [show l = _ from funext el]; fun_prop
  have bl : ∀ t, ‖l t‖ ≤ (2 * η * U ^ 2 + 2 * ξ * V ^ 2 + 2 * |θ| * |U| * |V|) / δ := fun t => by
    have g := abs_le.1 (gb t)
    rw [el, norm_div, norm_of_nonneg (δ0.le.trans (det t))]
    refine div_le_div₀ (by positivity) ?_ δ0 (det t)
    refine (norm_sub_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add ?_ ?_)) ?_)
    · rw [norm_of_nonneg (mul_nonneg (mul_nonneg η0.le (by linarith)) (sq_nonneg _))]
      exact mul_le_mul_of_nonneg_right (by nlinarith) (sq_nonneg _)
    · rw [norm_of_nonneg (mul_nonneg (mul_nonneg ξ0.le (by linarith)) (sq_nonneg _))]
      exact mul_le_mul_of_nonneg_right (by nlinarith) (sq_nonneg _)
    · simp only [norm_mul, norm_eq_abs, abs_two]
      have : |θ| * |τ + M' t / 2| ≤ |θ| := mul_le_of_le_one_right (abs_nonneg _) (gb t)
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left this zero_le_two)
        (abs_nonneg _)) (abs_nonneg _)
  have iL : Integrable fun t => M t * Y t ^ 2 * l t :=
    (i1.bdd_mul ml.aestronglyMeasurable (.of_forall bl)).congr (.of_forall fun t => by ring)
  -- the quadratic identity
  have iAB : Integrable fun t => M t * A t * B t := (pr_pair one_pos mM M0 mA mB iA iB).1
  set f : ℝ → ℝ := fun t => M t * (-ξ * A t ^ 2 / 2 + η * B t ^ 2 / 2 + θ * A t * B t) with hf
  set f' : ℝ → ℝ := fun t => M t * (ξ * (1 - (τ + M' t / 2)) * A t ^ 2 + η * (1 + (τ + M' t / 2)) * B t ^ 2
      + 2 * (θ * (τ + M' t / 2)) * A t * B t) + (-ξ - θ) * (M t * Y t * A t) + (θ - η) * (M t * Y t * B t) with hf'
  have df : ∀ t, HasDerivAt f (f' t) t := fun t => by
    have h := (dM t).mul ((((((dA t).pow 2).const_mul (-ξ)).div_const 2).add ((((dB t).pow 2).const_mul η).div_const 2)).add
      (((dA t).const_mul θ).mul (dB t)))
    refine h.congr_deriv ?_
    simp only [hf', Pi.add_apply, Pi.pow_apply, Pi.mul_apply]; ring
  have bm : ∀ (g u : ℝ → ℝ) (C : ℝ), Measurable g → (∀ t, |g t| ≤ C) → Integrable u → Integrable fun t => g t * u t :=
    fun g u C mg bg iu => iu.bdd_mul mg.aestronglyMeasurable (.of_forall bg)
  have if0 : Integrable f := by
    refine (((iA.const_mul (-ξ / 2)).add (iB.const_mul (η / 2))).add (iAB.const_mul θ)).congr (.of_forall fun t => ?_)
    simp only [hf, Pi.add_apply]; ring
  have cf1 : Integrable fun t => M t * A t ^ 2 * (ξ * (1 - (τ + M' t / 2))) := by
    refine (bm (fun t => ξ * (1 - (τ + M' t / 2))) _ (ξ * 2) (by fun_prop) (fun t => ?_) iA).congr (.of_forall fun t => by ring)
    have g := abs_le.1 (gb t)
    rw [abs_of_nonneg (mul_nonneg ξ0.le (by linarith))]; exact mul_le_mul_of_nonneg_left (by linarith) ξ0.le
  have cf2 : Integrable fun t => M t * B t ^ 2 * (η * (1 + (τ + M' t / 2))) := by
    refine (bm (fun t => η * (1 + (τ + M' t / 2))) _ (η * 2) (by fun_prop) (fun t => ?_) iB).congr (.of_forall fun t => by ring)
    have g := abs_le.1 (gb t)
    rw [abs_of_nonneg (mul_nonneg η0.le (by linarith))]; exact mul_le_mul_of_nonneg_left (by linarith) η0.le
  have cf3 : Integrable fun t => M t * A t * B t * (2 * (θ * (τ + M' t / 2))) := by
    refine (bm (fun t => 2 * (θ * (τ + M' t / 2))) _ (2 * |θ|) (by fun_prop) (fun t => ?_) iAB).congr (.of_forall fun t => by ring)
    rw [abs_mul, abs_two, abs_mul]
    exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_right (abs_nonneg _) (gb t)) zero_le_two
  have if' : Integrable f' := by
    refine ((((cf1.add cf2).add cf3).add (iYA.const_mul (-ξ - θ))).add (iYB.const_mul (θ - η))).congr (.of_forall fun t => ?_)
    simp only [hf', Pi.add_apply]; ring
  have z := integral_eq_zero_of_hasDerivAt_of_integrable df if' if0
  have a1 := iYA.const_mul (1 - τ)
  have a2 := iYB.const_mul (-(J * (1 + τ)))
  have pos : 0 ≤ (1 - τ) * (∫ t, M t * Y t * A t) + -(J * (1 + τ)) * (∫ t, M t * Y t * B t)
      + (∫ t, M t * Y t ^ 2 * l t) := by
    have a12 := a1.add a2
    have a123 := a12.add iL
    have h : 0 ≤ ∫ t, ((1 - τ) * (M t * Y t * A t) + -(J * (1 + τ)) * (M t * Y t * B t) + M t * Y t ^ 2 * l t + f' t) := by
      refine integral_nonneg fun t => ?_
      have g := abs_le.1 (gb t)
      set γ := τ + M' t / 2 with hγ
      set A0 := ξ * (1 - γ) with hA0
      set B0 := η * (1 + γ) with hB0
      set C0 := θ * γ with hC0
      have D0 : 0 < A0 * B0 - C0 ^ 2 := lt_of_lt_of_le δ0 (det t)
      have A00 : 0 < A0 := mul_pos ξ0 (by rw [hγ]; linarith [g1 t])
      have key : 0 ≤ A0 * A t ^ 2 + B0 * B t ^ 2 + 2 * C0 * A t * B t + 2 * Y t * (U * A t + V * B t)
          + (B0 * U ^ 2 + A0 * V ^ 2 - 2 * C0 * U * V) / (A0 * B0 - C0 ^ 2) * Y t ^ 2 := by
        have e : A0 * A t ^ 2 + B0 * B t ^ 2 + 2 * C0 * A t * B t + 2 * Y t * (U * A t + V * B t)
              + (B0 * U ^ 2 + A0 * V ^ 2 - 2 * C0 * U * V) / (A0 * B0 - C0 ^ 2) * Y t ^ 2
            = ((A0 * B0 - C0 ^ 2) * (A0 * A t + C0 * B t + U * Y t) ^ 2
              + ((A0 * B0 - C0 ^ 2) * B t + (A0 * V - C0 * U) * Y t) ^ 2) / (A0 * (A0 * B0 - C0 ^ 2)) := by
          have := D0.ne'
          have := A00.ne'
          field_simp; ring
        rw [e]
        exact div_nonneg (add_nonneg (mul_nonneg D0.le (sq_nonneg _)) (sq_nonneg _)) (mul_pos A00 D0).le
      have el' : l t = (B0 * U ^ 2 + A0 * V ^ 2 - 2 * C0 * U * V) / (A0 * B0 - C0 ^ 2) := el t
      have m := mul_nonneg (M0 t).le key
      simp only [Pi.zero_apply, hf']
      rw [el', ← hγ, ← hA0, ← hB0, ← hC0]
      refine m.trans_eq ?_
      rw [hU, hV]; ring
    have a1234 := a123.add if'
    erw [integral_add a123 if', integral_add a12 iL, integral_add a1 a2, integral_const_mul, integral_const_mul, z, add_zero] at h
    exact h
  unfold ShortLB
  have q1 := i1.const_mul (1 - j ^ 2 - j * (1 - J))
  have q2 := iL.const_mul (-j)
  have q12 := q1.add q2
  have lhs : ∫ t, M t * (1 - j ^ 2 - j * (1 - J + l t)
        + ∑' i : ℕ, hc j (i + 2) * (M' t / 2) / (i + 2 + τ + M' t / 2)) * Y t ^ 2
      = (1 - j ^ 2 - j * (1 - J)) * (∫ t, M t * Y t ^ 2) + -j * (∫ t, M t * Y t ^ 2 * l t)
        + ∫ t, M t * Y t ^ 2 * ∑' i : ℕ, hc j (i + 2) * (M' t / 2) / (i + 2 + τ + M' t / 2) := by
    rw [← integral_const_mul, ← integral_const_mul]
    erw [← integral_add q1 q2, ← integral_add q12 iT]
    congr 1; funext t; simp only [Pi.add_apply]; ring
  have r1 := i1.const_mul (1 - j ^ 2 - j)
  have r2 := iYA.const_mul (j * (1 - τ))
  have r12 := r1.add r2
  have rhs : ∫ t, M t * Y t * ((1 - j ^ 2 - j) * Y t + j * (1 - τ) * A t
        + ∑' i : ℕ, hc j (i + 1) * (Y t - (i + 1 + τ) * Rf (i + 1 + τ) Y t))
      = (1 - j ^ 2 - j) * (∫ t, M t * Y t ^ 2) + j * (1 - τ) * (∫ t, M t * Y t * A t)
        + ∫ t, M t * Y t * ∑' i : ℕ, hc j (i + 1) * (Y t - (i + 1 + τ) * Rf (i + 1 + τ) Y t) := by
    rw [← integral_const_mul, ← integral_const_mul]
    erw [← integral_add r1 r2, ← integral_add r12 iS]
    congr 1; funext t; simp only [Pi.add_apply]; ring
  have e1 : ∫ t, M t * Y t * (Y t - (1 + τ) * B t)
      = (∫ t, M t * Y t ^ 2) - (1 + τ) * ∫ t, M t * Y t * B t := by
    rw [← integral_const_mul, ← integral_sub i1 (iYB.const_mul _)]
    congr 1; funext t; ring
  rw [e1, hJ1] at le
  rw [lhs, rhs]
  have := mul_nonneg j0.le pos
  linarith
end Smol1
