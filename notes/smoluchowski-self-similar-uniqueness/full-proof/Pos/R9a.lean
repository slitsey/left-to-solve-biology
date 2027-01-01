import Pos.Prim2
/-! `pr_short` with every future fraction exported, and the pairing of the past with `N` futures. -/
open MeasureTheory Set Filter Topology Real Bio.smoluchowski_self_similar_uniqueness
namespace Smol1

lemma r9_pr_short {j τ : ℝ} (j0 : 0 < j) (j1 : j < 1) (τ0 : 0 ≤ τ) (τ1 : τ < 1) {M M' Y Y' : ℝ → ℝ} {δ : ℝ} (δ0 : 0 < δ)
    (M0 : ∀ t, 0 < M t) (dM : ∀ t, HasDerivAt M (M t * M' t) t) (dY : ∀ t, HasDerivAt Y (Y' t) t)
    (g1 : ∀ t, δ ≤ 1 - τ - M' t / 2) (g2 : ∀ t, δ ≤ 1 + τ + M' t / 2)
    (i1 : Integrable fun t => M t * Y t ^ 2) (i2 : Integrable fun t => M t * Y' t ^ 2) :
    Measurable M' ∧
    (let A := Lf (1 - τ) Y
     Integrable (fun t => M t * A t ^ 2) ∧ Integrable (fun t => M t * Y t * A t) ∧
     (∀ t, HasDerivAt A (Y t - (1 - τ) * A t) t) ∧ ∫ t, M t * Y t * A t = ∫ t, M t * (1 - τ - M' t / 2) * A t ^ 2) ∧
    (∀ i : ℕ, Integrable (fun t => M t * Rf (i + 1 + τ) Y t ^ 2) ∧ Integrable (fun t => M t * Y t * Rf (i + 1 + τ) Y t) ∧
     (∀ t, HasDerivAt (Rf (i + 1 + τ) Y) ((i + 1 + τ) * Rf (i + 1 + τ) Y t - Y t) t) ∧
     ∫ t, M t * Y t ^ 2 * (hc j (i + 1) * (M' t / 2) / (i + 1 + τ + M' t / 2))
       ≤ ∫ t, hc j (i + 1) * (M t * Y t * (Y t - (i + 1 + τ) * Rf (i + 1 + τ) Y t))) ∧
    Integrable (fun t => M t * Y t * ∑' i : ℕ, hc j (i + 1) * (Y t - (i + 1 + τ) * Rf (i + 1 + τ) Y t)) ∧
    ∀ N : ℕ, Integrable (fun t => M t * Y t ^ 2 * ∑' i : ℕ, hc j (i + N + 1) * (M' t / 2) / (((i + N : ℕ) : ℝ) + 1 + τ + M' t / 2)) ∧
    (∑ i ∈ Finset.range N, ∫ t, hc j (i + 1) * (M t * Y t * (Y t - (i + 1 + τ) * Rf (i + 1 + τ) Y t)))
      + (∫ t, M t * Y t ^ 2 * ∑' i : ℕ, hc j (i + N + 1) * (M' t / 2) / (((i + N : ℕ) : ℝ) + 1 + τ + M' t / 2))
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
  have eS : (fun t => ∑' i, G i t) = fun t => M t * Y t * ∑' i : ℕ, hc j (i + 1) * (Y t - (i + 1 + τ) * Rf (i + 1 + τ) Y t) := by
    funext t; rw [← tsum_mul_left]; congr 1; funext i; simp only [hG, hB]; ring
  rw [eS] at sG
  refine ⟨mM', ⟨iA, iYA, dA, eqA⟩, fun i => ⟨iB i, iYB i, dB i, le i⟩, sG.1, fun N => ?_⟩
  have sHN := pr_tsum (F := fun i => H (i + N)) (fun i => iH _) _
    ((summable_nat_add_iff N).2 (hcs.mul_right (2 * I1))) (fun i => bH' (i + N))
  have eT : (fun t => ∑' i, H (i + N) t) = fun t => M t * Y t ^ 2 * ∑' i : ℕ, hc j (i + N + 1) * (M' t / 2) / (((i + N : ℕ) : ℝ) + 1 + τ + M' t / 2) := by
    funext t; rw [← tsum_mul_left]
  rw [eT] at sHN
  refine ⟨sHN.1, ?_⟩
  have a := (hasSum_nat_add_iff' N).2 sG.2
  have := hasSum_le (fun i => le (i + N)) sHN.2 a
  simp only [hG, hB] at this ⊢
  linarith

end Smol1
