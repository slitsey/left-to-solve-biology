import Pos.Prim1
/-! Integrals with known value, and one theorem for all short averages: the past and `N` futures against a quadratic form. -/
open MeasureTheory Set Filter Topology Real Bio.smoluchowski_self_similar_uniqueness
namespace Smol1

/-- `f` is integrable with integral `c` -/
def HasInt (f : ℝ → ℝ) (c : ℝ) : Prop := Integrable f ∧ ∫ t, f t = c
lemma HasInt.of {f : ℝ → ℝ} (h : Integrable f) : HasInt f (∫ t, f t) := ⟨h, rfl⟩
lemma HasInt.add {f g : ℝ → ℝ} {c d : ℝ} (hf : HasInt f c) (hg : HasInt g d) : HasInt (fun t => f t + g t) (c + d) :=
  ⟨hf.1.add hg.1, by rw [integral_add hf.1 hg.1, hf.2, hg.2]⟩
lemma HasInt.sub {f g : ℝ → ℝ} {c d : ℝ} (hf : HasInt f c) (hg : HasInt g d) : HasInt (fun t => f t - g t) (c - d) :=
  ⟨hf.1.sub hg.1, by rw [integral_sub hf.1 hg.1, hf.2, hg.2]⟩
lemma HasInt.mul {f : ℝ → ℝ} {c : ℝ} (hf : HasInt f c) (r : ℝ) : HasInt (fun t => r * f t) (r * c) :=
  ⟨hf.1.const_mul r, by rw [integral_const_mul, hf.2]⟩
lemma HasInt.sum {f : ℕ → ℝ → ℝ} {c : ℕ → ℝ} (N : ℕ) (h : ∀ i, HasInt (f i) (c i)) :
    HasInt (fun t => ∑ i ∈ Finset.range N, f i t) (∑ i ∈ Finset.range N, c i) :=
  ⟨integrable_finsetSum _ fun i _ => (h i).1, by
    rw [integral_finsetSum _ fun i _ => (h i).1]; exact Finset.sum_congr rfl fun i _ => (h i).2⟩
lemma HasInt.eq {f g : ℝ → ℝ} {c : ℝ} (hf : HasInt f c) (e : ∀ t, f t = g t) : HasInt g c := funext e ▸ hf
lemma HasInt.nonneg {f : ℝ → ℝ} {c : ℝ} (hf : HasInt f c) (h : ∀ t, 0 ≤ f t) : 0 ≤ c := hf.2 ▸ integral_nonneg h

/-- FTC with an a.e. derivative -/
lemma ftc_ae {F F' : ℝ → ℝ} {l r : ℝ} (ac : AbsolutelyContinuousOnInterval F l r)
    (d : ∀ᵐ t, HasDerivAt F (F' t) t) : ∫ t in l..r, F' t = F r - F l := by
  rw [← ac.integral_deriv_eq_sub]
  exact intervalIntegral.integral_congr_ae (d.mono fun t h _ => h.deriv.symm)

lemma ac_bd {f f' : ℝ → ℝ} {l r K : ℝ} (d : ∀ t, HasDerivAt f (f' t) t) (b : ∀ t ∈ uIcc l r, |f' t| ≤ K) :
    AbsolutelyContinuousOnInterval f l r := by
  have K0 : 0 ≤ K := (abs_nonneg _).trans (b l left_mem_uIcc)
  refine (Convex.lipschitzOnWith_of_nnnorm_hasDerivWithin_le (C := K.toNNReal) (convex_uIcc l r)
    (fun t _ => (d t).hasDerivWithinAt) fun t ht => ?_).absolutelyContinuousOnInterval
  rw [← NNReal.coe_le_coe, coe_nnnorm, Real.coe_toNNReal _ K0]; exact b t ht

lemma ac_C1 {f f' : ℝ → ℝ} (d : ∀ t, HasDerivAt f (f' t) t) (c : Continuous f') (l r : ℝ) :
    AbsolutelyContinuousOnInterval f l r :=
  let ⟨_, h⟩ := (isCompact_uIcc (a := l) (b := r)).exists_bound_of_continuousOn c.continuousOn
  ac_bd d h

/-- a positive weight with logarithmic derivative `h` almost everywhere -/
structure Wgt (M h : ℝ → ℝ) : Prop where
  c : Continuous M
  m : Measurable h
  pos : ∀ t, 0 < M t
  ac : ∀ l r, AbsolutelyContinuousOnInterval M l r
  d : ∀ᵐ t, HasDerivAt M (M t * h t) t

lemma Wgt.off {M h : ℝ → ℝ} {S : Set ℝ} {C : ℝ} (cS : S.Countable) (cM : Continuous M) (mh : Measurable h)
    (bh : ∀ t, |h t| ≤ C) (M0 : ∀ t, 0 < M t) (dM : ∀ t, t ∉ S → HasDerivAt M (M t * h t) t) : Wgt M h := by
  refine ⟨cM, mh, M0, fun l r => ?_, (cS.ae_notMem volume).mono dM⟩
  obtain ⟨K, hK⟩ := (isCompact_uIcc (a := l) (b := r)).exists_bound_of_continuousOn cM.continuousOn
  have K0 : 0 ≤ K := (norm_nonneg _).trans (hK l left_mem_uIcc)
  have C0 : 0 ≤ C := (abs_nonneg _).trans (bh 0)
  refine (LipschitzOnWith.of_dist_le_mul (K := (K * C).toNNReal) fun x hx y hy => ?_).absolutelyContinuousOnInterval
  have e := MeasureTheory.integral_eq_of_hasDerivAt_off_countable M (fun t => M t * h t) (a := y) (b := x) cS cM.continuousOn
    (fun t ht => dM t ht.2) ((intervalIntegrable_iff' enorm_ne_top).2 (((cM.integrableOn_uIcc).bdd_mul
      mh.aestronglyMeasurable (.of_forall bh)).congr (.of_forall fun t => mul_comm _ _)))
  rw [Real.dist_eq, Real.dist_eq, ← e, Real.coe_toNNReal _ (mul_nonneg K0 C0)]
  refine intervalIntegral.norm_integral_le_of_norm_le_const (C := K * C) (f := fun t => M t * h t) fun t ht => ?_
  rw [norm_mul]
  exact mul_le_mul (hK t (uIcc_subset_uIcc hy hx (uIoc_subset_uIcc ht))) (bh t) (norm_nonneg _) K0

lemma lder {f f' : ℝ → ℝ} (f0 : ∀ t, 0 < f t) (d : ∀ t, HasDerivAt f (f t * f' t) t) : Measurable f' := by
  have c : Continuous f := continuous_iff_continuousAt.2 fun t => (d t).continuousAt
  rw [show f' = fun t => deriv f t / f t from funext fun t => by rw [(d t).deriv, mul_div_cancel_left₀ _ (f0 t).ne']]
  exact (measurable_deriv f).div c.measurable

lemma Wgt.of {M h : ℝ → ℝ} {C : ℝ} (bh : ∀ t, |h t| ≤ C) (M0 : ∀ t, 0 < M t) (dM : ∀ t, HasDerivAt M (M t * h t) t) : Wgt M h :=
  .off countable_empty (continuous_iff_continuousAt.2 fun t => (dM t).continuousAt) (lder M0 dM) bh M0 fun t _ => dM t

lemma Wgt.int {h : ℝ → ℝ} {C : ℝ} (mh : Measurable h) (bh : ∀ t, |h t| ≤ C) (p : ℝ) : Wgt (fun t => exp (∫ s in p..t, h s)) h := by
  have C0 : 0 ≤ C := (abs_nonneg _).trans (bh 0)
  have ih : LocallyIntegrable h := (locallyIntegrable_const C).mono mh.aestronglyMeasurable (.of_forall fun t => by
    rw [norm_of_nonneg C0]; exact bh t)
  have ii : ∀ x y, IntervalIntegrable h volume x y := fun x y => (ih.integrableOn_isCompact isCompact_uIcc).intervalIntegrable
  have L : LipschitzWith C.toNNReal fun t => ∫ s in p..t, h s := .of_dist_le_mul fun x y => by
    rw [Real.dist_eq, Real.dist_eq, intervalIntegral.integral_interval_sub_left (ii _ _) (ii _ _), Real.coe_toNNReal _ C0]
    exact intervalIntegral.norm_integral_le_of_norm_le_const (C := C) (f := h) fun t _ => bh t
  refine ⟨L.continuous.rexp, mh, fun t => exp_pos _, fun l r => ?_, (LocallyIntegrable.ae_hasDerivAt_integral ih).mono fun t ht => (ht p).exp⟩
  obtain ⟨K, hK⟩ := ((Real.contDiff_exp (n := 1)).locallyLipschitz.comp L.locallyLipschitz).locallyLipschitzOn
    |>.exists_lipschitzOnWith_of_compact (isCompact_uIcc (a := l) (b := r))
  exact hK.absolutelyContinuousOnInterval

lemma Wgt.smul {M h : ℝ → ℝ} {k : ℝ} (w : Wgt M h) (k0 : 0 < k) : Wgt (fun t => k * M t) h :=
  ⟨continuous_const.mul w.c, w.m, fun t => mul_pos k0 (w.pos t), fun l r => (w.ac l r).const_mul k,
    w.d.mono fun t h => (h.const_mul k).congr_deriv (by ring)⟩

lemma Wgt.mul {M N h k : ℝ → ℝ} (w : Wgt M h) (v : Wgt N k) : Wgt (fun t => M t * N t) (fun t => h t + k t) :=
  ⟨w.c.mul v.c, w.m.add v.m, fun t => mul_pos (w.pos t) (v.pos t), fun l r => (w.ac l r).mul (v.ac l r), by
    filter_upwards [w.d, v.d] with t h1 h2
    exact (h1.fun_mul h2).congr_deriv (by ring)⟩

lemma Wgt.tilt {M h : ℝ → ℝ} (w : Wgt M h) (k : ℝ) : Wgt (fun t => M t * exp (k * t)) (fun t => h t + k) :=
  w.mul (.of (h := fun _ => k) (C := |k|) (fun _ => le_rfl) (fun _ => exp_pos _) fun t => by
    simpa using ((hasDerivAt_id t).const_mul k).exp)

lemma Wgt.up {M h : ℝ → ℝ} (w : Wgt M h) {k : ℝ} (hk : ∀ t, k ≤ h t) {t y : ℝ} (hy : 0 ≤ y) :
    M t ≤ M (t + y) * exp (-(k * y)) := by
  have v := w.tilt (-k)
  have e := ftc_ae (v.ac t (t + y)) v.d
  have p := intervalIntegral.integral_nonneg (μ := volume) (by linarith : t ≤ t + y) (fun s _ =>
    mul_nonneg (v.pos s).le (by linarith [hk s] : 0 ≤ h s + -k))
  rw [e, show -k * (t + y) = -k * t + -(k * y) by ring, exp_add] at p
  refine le_of_mul_le_mul_right ?_ (exp_pos (-k * t))
  linarith

lemma Wgt.dn {M h : ℝ → ℝ} (w : Wgt M h) {k : ℝ} (hk : ∀ t, h t ≤ k) {t y : ℝ} (hy : 0 ≤ y) :
    M t ≤ M (t - y) * exp (k * y) := by
  have v := w.tilt (-k)
  have e := ftc_ae (v.ac (t - y) t) v.d
  have p := intervalIntegral.integral_nonneg (μ := volume) (by linarith : t - y ≤ t) (fun s _ =>
    mul_nonneg (v.pos s).le (by linarith [hk s] : 0 ≤ k - h s))
  have n : ∫ s in (t - y)..t, M s * exp (-k * s) * (k - h s) = -∫ s in (t - y)..t, M s * exp (-k * s) * (h s + -k) := by
    rw [← intervalIntegral.integral_neg]; congr 1; funext s; ring
  rw [n, e, show -k * (t - y) = -k * t + k * y by ring, exp_add] at p
  refine le_of_mul_le_mul_right ?_ (exp_pos (-k * t))
  linarith

lemma line_zero {f f' : ℝ → ℝ} (ac : ∀ l r, AbsolutelyContinuousOnInterval f l r) (df : ∀ᵐ t, HasDerivAt f (f' t) t)
    (if' : Integrable f') (iff : Integrable f) : ∫ t, f' t = 0 := by
  have e : ∀ a b : ℝ, ∫ t in a..b, f' t = f b - f a := fun a b => ftc_ae (ac a b) df
  have T : Tendsto f atTop (𝓝 (f 0 + ∫ t in Ioi 0, f' t)) :=
    ((intervalIntegral_tendsto_integral_Ioi 0 if'.integrableOn tendsto_id).const_add (f 0)).congr fun x => by
      rw [id, e]; ring
  have B : Tendsto f atBot (𝓝 (f 0 - ∫ t in Iic 0, f' t)) :=
    ((intervalIntegral_tendsto_integral_Iic 0 if'.integrableOn tendsto_id).const_sub (f 0)).congr fun x => by
      rw [id, e]; ring
  have t0 := (iff.integrableAtFilter atTop).eq_zero_of_tendsto (fun s hs => by
    obtain ⟨b, hb⟩ := mem_atTop_sets.1 hs
    exact top_le_iff.1 (le_trans (by simp) (measure_mono (show Ici b ⊆ s from hb)))) T
  have b0 := (iff.integrableAtFilter atBot).eq_zero_of_tendsto (fun s hs => by
    obtain ⟨b, hb⟩ := mem_atBot_sets.1 hs
    exact top_le_iff.1 (le_trans (by simp) (measure_mono (show Iic b ⊆ s from hb)))) B
  rw [← intervalIntegral.integral_Iic_add_Ioi (b := 0) if'.integrableOn if'.integrableOn]
  linarith

/-- a weighted square-integrable function keeps this under `R_ρ` -/
lemma pr_w {ρ c : ℝ} (hc : 0 < c) {M f : ℝ → ℝ} (mM : Measurable M) (M0 : ∀ t, 0 < M t)
    (hw : ∀ t y, 0 < y → M t ≤ M (t + y) * exp (2 * (ρ - c) * y)) (mf : Measurable f)
    (i2 : Integrable fun t => M t * f t ^ 2) :
    (∀ t, IntegrableOn (fun s => exp (-(ρ * s)) * f s) (Ioi t)) ∧
    Integrable (fun t => M t * Rf ρ f t ^ 2) ∧ ∫ t, M t * Rf ρ f t ^ 2 ≤ (∫ t, M t * f t ^ 2) / c ^ 2 := by
  have g2 : (fun t => (sqrt (M t) * |f t|) ^ 2) = fun t => M t * f t ^ 2 := funext fun t => by
    rw [mul_pow, sq_sqrt (M0 t).le, sq_abs]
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
    refine ((s1 t).div_const (sqrt (M t))).mono' (Measurable.aestronglyMeasurable (by fun_prop))
      ((ae_restrict_iff' measurableSet_Ioi).2 (.of_forall fun y hy => ?_))
    rw [le_div_iff₀ (sqrt_pos.2 (M0 t)), mul_comm, norm_eq_abs]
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
  refine ((measurePreserving_add_left volume t).integrableOn_comp_preimage
    (measurableEmbedding_addLeft t) (f := fun s => exp (-(ρ * s)) * f s) (s := Ioi t)).1 ?_
  simpa [Function.comp_def, preimage_const_add_Ioi] using h

lemma pr_pair {M u v : ℝ → ℝ} {c : ℝ} (c0 : 0 < c) (mM : Measurable M) (M0 : ∀ t, 0 < M t) (mu : Measurable u)
    (mv : Measurable v) (iu : Integrable fun t => M t * u t ^ 2) (iv : Integrable fun t => M t * v t ^ 2) :
    Integrable (fun t => M t * u t * v t) ∧
      ∫ t, ‖M t * u t * v t‖ ≤ ((∫ t, M t * u t ^ 2) / c + c * ∫ t, M t * v t ^ 2) / 2 := by
  have b : ∀ t, ‖M t * u t * v t‖ ≤ (M t * u t ^ 2 / c + c * (M t * v t ^ 2)) / 2 := fun t => by
    have e : (M t * u t ^ 2 / c + c * (M t * v t ^ 2)) / 2
        = M t * ((|u t| - c * |v t|) ^ 2 / (2 * c)) + ‖M t * u t * v t‖ := by
      rw [norm_eq_abs, abs_mul, abs_mul, abs_of_pos (M0 t), ← sq_abs (u t), ← sq_abs (v t)]; field_simp; ring
    rw [e]
    exact le_add_of_nonneg_left (mul_nonneg (M0 t).le (by positivity))
  have ib : Integrable fun t => (M t * u t ^ 2 / c + c * (M t * v t ^ 2)) / 2 :=
    ((iu.div_const c).add (iv.const_mul c)).div_const 2
  have i := ib.mono' ((mM.mul mu).mul mv).aestronglyMeasurable (.of_forall b)
  refine ⟨i, (integral_mono i.norm ib b).trans_eq ?_⟩
  rw [integral_div, integral_add (iu.div_const c) (iv.const_mul c), integral_div, integral_const_mul]

lemma pr_tsum {F : ℕ → ℝ → ℝ} (i : ∀ n, Integrable (F n)) (b : ℕ → ℝ) (sb : Summable b) (h : ∀ n, ∫ t, ‖F n t‖ ≤ b n) :
    Integrable (fun t => ∑' n, F n t) ∧ HasSum (fun n => ∫ t, F n t) (∫ t, ∑' n, F n t) := by
  have s : Summable fun n => ∫ t, ‖F n t‖ := sb.of_nonneg_of_le (fun n => integral_nonneg fun t => norm_nonneg _) h
  refine ⟨⟨(AEMeasurable.tsum fun n => (i n).aemeasurable).aestronglyMeasurable,
    lt_of_le_of_lt (lintegral_mono fun t => enorm_tsum_le_tsum_enorm) ?_⟩, hasSum_integral_of_summable_integral_norm i s⟩
  rw [lintegral_tsum fun n => (i n).aestronglyMeasurable.enorm]
  simp only [fun n => (ofReal_integral_norm_eq_lintegral_enorm (i n)).symm]
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun n => integral_nonneg fun t => norm_nonneg _) s]
  exact ENNReal.ofReal_lt_top

/-- the exact derivative of `M u v`, for `u' = κ u + σ Y` and `v' = μ v + ρ Y` -/
lemma bil {M h Y u v : ℝ → ℝ} {C κ σ μ ρ : ℝ} (w : Wgt M h) (bh : ∀ t, |h t| ≤ C) (cY : Continuous Y)
    (iY : Integrable fun t => M t * Y t ^ 2) (iu : Integrable fun t => M t * u t ^ 2) (iv : Integrable fun t => M t * v t ^ 2)
    (du : ∀ t, HasDerivAt u (κ * u t + σ * Y t) t) (dv : ∀ t, HasDerivAt v (μ * v t + ρ * Y t) t) :
    HasInt (fun t => M t * ((κ + μ + h t) * (u t * v t) + Y t * (σ * v t + ρ * u t))) 0 := by
  have cu : Continuous u := continuous_iff_continuousAt.2 fun t => (du t).continuousAt
  have cv : Continuous v := continuous_iff_continuousAt.2 fun t => (dv t).continuousAt
  have uv := (pr_pair one_pos w.c.measurable w.pos cu.measurable cv.measurable iu iv).1
  have Yv := (pr_pair one_pos w.c.measurable w.pos cY.measurable cv.measurable iY iv).1
  have Yu := (pr_pair one_pos w.c.measurable w.pos cY.measurable cu.measurable iY iu).1
  have i := (((uv.const_mul (κ + μ)).add (uv.bdd_mul w.m.aestronglyMeasurable (.of_forall bh))).add
    ((Yv.const_mul σ).add (Yu.const_mul ρ))).congr (g := fun t => M t * ((κ + μ + h t) * (u t * v t)
      + Y t * (σ * v t + ρ * u t))) (.of_forall fun t => by simp only [Pi.add_apply]; ring)
  refine ⟨i, line_zero (f := fun t => M t * u t * v t) (fun l r => ((w.ac l r).mul (ac_C1 du (by fun_prop) l r)).mul
    (ac_C1 dv (by fun_prop) l r)) (w.d.mono fun t ht => ?_) i uv⟩
  refine ((ht.fun_mul (du t)).fun_mul (dv t)).congr_deriv ?_
  ring

/-- the averages of one list, for a weight on the admissible range -/
lemma list_av {τ δ : ℝ} (δ0 : 0 < δ) {M h : ℝ → ℝ} (w : Wgt M h) (g : ∀ t, |τ + h t / 2| ≤ 1 - δ) :
    (∀ (i : ℕ) (f : ℝ → ℝ), Measurable f → (Integrable fun t => M t * f t ^ 2) →
      (∀ t, IntegrableOn (fun s => exp (-((i + 1 + τ) * s)) * f s) (Ioi t)) ∧
      Integrable (fun t => M t * Rf (i + 1 + τ) f t ^ 2) ∧
        ∫ t, M t * Rf (i + 1 + τ) f t ^ 2 ≤ (∫ t, M t * f t ^ 2) / (i + δ) ^ 2) ∧
    ∀ f : ℝ → ℝ, Continuous f → (Integrable fun t => M t * f t ^ 2) → Integrable (fun t => M t * Lf (1 - τ) f t ^ 2) ∧
      ∀ t, HasDerivAt (Lf (1 - τ) f) (-(1 - τ) * Lf (1 - τ) f t + 1 * f t) t := by
  refine ⟨fun i f mf iff => pr_w (by positivity) w.c.measurable w.pos (fun t y hy => (w.up
    (k := -(2 * (1 + τ - δ))) (fun s => by linarith [(abs_le.1 (g s)).1]) hy.le).trans_eq (by congr 2; ring)) mf iff,
    fun f cf iff => ?_⟩
  have P := pr_w (ρ := 1 - τ) (c := δ) δ0 (M := fun t => M (-t)) (f := fun t => f (-t)) (w.c.measurable.comp measurable_neg)
    (fun t => w.pos _) (fun t y hy => (w.dn (k := 2 * (1 - τ - δ)) (fun s => by linarith [(abs_le.1 (g s)).2])
      (t := -t) hy.le).trans_eq (by rw [show -t - y = -(t + y) by ring])) (cf.measurable.comp measurable_neg) iff.comp_neg
  refine ⟨?_, fun t => (pr_Lf_deriv cf P.1 t).congr_deriv (by ring)⟩
  have := P.2.1.comp_neg
  simp only [neg_neg] at this
  exact this.congr (.of_forall fun t => by simp only [pr_Lf_eq])

/-- The short averages of one channel. `p` is the coefficient of the past, `v, η, θ` are free; the hypothesis is a
quadratic inequality in `a = L_{1-τ}Y`, `y = Y`, `b i = R_{i+1+τ}Y`, in which the exact derivative of
`M (-v a²/2 + ∑ (η b²/2 + θ a b))` has been added. -/
theorem short_gen {j τ δ : ℝ} (p : ℝ) (j0 : 0 < j) (j1 : j < 1) (τ0 : 0 ≤ τ) (δ0 : 0 < δ) {M h Y Y' : ℝ → ℝ} (w : Wgt M h)
    (dY : ∀ t, HasDerivAt Y (Y' t) t) (τ1 : τ < 1)
    (g : ∀ t, |τ + h t / 2| ≤ 1 - δ) (i1 : Integrable fun t => M t * Y t ^ 2) (i2 : Integrable fun t => M t * Y' t ^ 2) :
    (Integrable fun t => M t * Y t * ((1 - j ^ 2 - j) * Y t + p * Lf (1 - τ) Y t
      + ∑' i : ℕ, hc j (i + 1) * (Y t - (i + 1 + τ) * Rf (i + 1 + τ) Y t))) ∧
    (Integrable fun t => M t * Y t ^ 2 * ∑' i : ℕ, hc j (i + 1) * (h t / 2) / (i + 1 + τ + h t / 2)) ∧
    ∀ (K : ℝ → ℝ) (N : ℕ) (η θ : ℕ → ℝ) (v : ℝ), (Integrable fun t => M t * K t * Y t ^ 2) → (∀ (t a y : ℝ) (b : ℕ → ℝ), 0 ≤ (1 - j ^ 2 - j - K t
        + ∑' i : ℕ, hc j (i + 1) * (h t / 2) / (i + 1 + τ + h t / 2)) * y ^ 2 + p * a * y
      + v * ((1 - τ - h t / 2) * a ^ 2 - a * y)
      + ∑ i ∈ Finset.range N, (hc j (i + 1) * (y ^ 2 - (i + 1 + τ) * y * b i - h t / 2 / (i + 1 + τ + h t / 2) * y ^ 2)
        + η i * ((i + 1 + τ + h t / 2) * b i ^ 2 - y * b i)
        + θ i * ((i + 2 * τ + h t) * a * b i + y * b i - a * y))) →
    ∫ t, M t * K t * Y t ^ 2 ≤ ∫ t, M t * Y t * ((1 - j ^ 2 - j) * Y t + p * Lf (1 - τ) Y t
      + ∑' i : ℕ, hc j (i + 1) * (Y t - (i + 1 + τ) * Rf (i + 1 + τ) Y t)) := by
  have cY : Continuous Y := continuous_iff_continuousAt.2 fun t => (dY t).continuousAt
  have mM := w.c.measurable
  have M0 := w.pos
  have mh := w.m
  have mY := cY.measurable
  have mY' : Measurable Y' := by
    rw [show Y' = deriv Y from funext fun t => (dY t).deriv.symm]; exact measurable_deriv Y
  have g1 : ∀ t, δ ≤ 1 - τ - h t / 2 := fun t => by linarith [(abs_le.1 (g t)).2]
  have g2 : ∀ t, δ ≤ 1 + τ + h t / 2 := fun t => by linarith [(abs_le.1 (g t)).1]
  have bh : ∀ t, |h t| ≤ 4 := fun t => abs_le.2 ⟨by linarith [g2 t], by linarith [g1 t]⟩
  obtain ⟨hc0, hcs⟩ := pr_hc j0 j1 δ0
  -- the averages
  obtain ⟨F, P⟩ := list_av δ0 w g
  obtain ⟨iA, dA⟩ := P Y cY i1
  set A := Lf (1 - τ) Y with hA
  have mA : Measurable A := (continuous_iff_continuousAt.2 fun t => (dA t).continuousAt).measurable
  have iYA := (pr_pair one_pos mM M0 mY mA i1 iA).1
  set B : ℕ → ℝ → ℝ := fun i => Rf (i + 1 + τ) Y with hB
  have iB : ∀ i : ℕ, Integrable fun t => M t * B i t ^ 2 := fun i => (F i Y mY i1).2.1
  have dB : ∀ (i : ℕ) t, HasDerivAt (B i) ((i + 1 + τ) * B i t + -1 * Y t) t := fun i t =>
    (pr_Rf_deriv cY (F i Y mY i1).1 t).congr_deriv (by ring)
  have iYB : ∀ i, Integrable fun t => M t * Y t * B i t := fun i =>
    (pr_pair one_pos mM M0 mY (pr_Rf_meas _ mY) i1 (iB i)).1
  have bBB := fun i => bil w bh cY i1 (iB i) (iB i) (dB i) (dB i)
  -- the two series
  have gam : ∀ (i : ℕ) t, (i:ℝ) + δ ≤ i + 1 + τ + h t / 2 := fun i t => by linarith [g2 t]
  have gp : ∀ (i : ℕ) t, 0 < (i:ℝ) + 1 + τ + h t / 2 := fun i t => lt_of_lt_of_le (by positivity) (gam i t)
  set G : ℕ → ℝ → ℝ := fun i t => hc j (i + 1) * (M t * Y t * (Y t - (i + 1 + τ) * B i t)) with hG
  set H : ℕ → ℝ → ℝ := fun i t => M t * Y t ^ 2 * (hc j (i + 1) * (h t / 2) / (i + 1 + τ + h t / 2)) with hH
  have iG : ∀ i, Integrable (G i) := fun i =>
    (((HasInt.of i1).sub ((HasInt.of (iYB i)).mul (i + 1 + τ))).mul (hc j (i + 1))).1.congr
      (.of_forall fun t => by simp only [hG]; ring)
  have bG : ∀ i : ℕ, ∫ t, ‖G i t‖ ≤ hc j (i + 1) / (i + δ) * (((∫ t, M t * Y t ^ 2) + ∫ t, M t * Y' t ^ 2) / 2) := fun i => by
    have c0 : (0:ℝ) < i + δ := by positivity
    have FY' := F i Y' mY' i2
    have e : ∀ t, ‖G i t‖ = hc j (i + 1) * ‖M t * Y t * Rf (i + 1 + τ) Y' t‖ := fun t => by
      simp only [hG]
      rw [show Y t - (i + 1 + τ) * B i t = _ from pr_Rf_ibp dY ((F i Y mY i1).1 t) (FY'.1 t), norm_mul,
        norm_of_nonneg (hc0 i), mul_neg, norm_neg]
    simp only [e]
    rw [integral_const_mul, div_mul_eq_mul_div, mul_div_assoc]
    refine mul_le_mul_of_nonneg_left ((pr_pair c0 mM M0 mY (pr_Rf_meas _ mY') i1 FY'.2.1).2.trans ?_) (hc0 i)
    have := mul_le_mul_of_nonneg_left FY'.2.2 c0.le
    have e : (i + δ) * ((∫ t, M t * Y' t ^ 2) / (i + δ) ^ 2) = (∫ t, M t * Y' t ^ 2) / (i + δ) := by field_simp
    rw [e] at this
    exact (div_le_div_of_nonneg_right (add_le_add le_rfl this) zero_le_two).trans_eq (by ring)
  have bH : ∀ (i : ℕ) t, ‖H i t‖ ≤ hc j (i + 1) / (i + δ) * (2 * (M t * Y t ^ 2)) := fun i t => by
    have m0 : 0 ≤ M t * Y t ^ 2 := mul_nonneg (M0 t).le (sq_nonneg _)
    have q : ‖hc j (i + 1) * (h t / 2) / (i + 1 + τ + h t / 2)‖ ≤ hc j (i + 1) * 2 / (i + δ) := by
      rw [norm_div, norm_mul, norm_of_nonneg (hc0 i), norm_of_nonneg (gp i t).le]
      refine div_le_div₀ (mul_nonneg (hc0 i) zero_le_two) (mul_le_mul_of_nonneg_left ?_ (hc0 i)) (by positivity) (gam i t)
      rw [norm_div, norm_two, norm_eq_abs]; linarith [bh t]
    simp only [hH]
    rw [norm_mul, norm_of_nonneg m0]
    exact (mul_le_mul_of_nonneg_left q m0).trans_eq (by ring)
  have iH : ∀ i, Integrable (H i) := fun i => ((i1.const_mul 2).const_mul (hc j (i + 1) / (i + δ))).mono'
    (Measurable.aestronglyMeasurable (by simp only [hH]; fun_prop)) (.of_forall (bH i))
  have bH' : ∀ i : ℕ, ∫ t, ‖H i t‖ ≤ hc j (i + 1) / (i + δ) * (2 * ∫ t, M t * Y t ^ 2) := fun i => by
    refine (integral_mono (iH i).norm ((i1.const_mul 2).const_mul _) (bH i)).trans_eq ?_
    rw [integral_const_mul, integral_const_mul]
  have le : ∀ i, 0 ≤ (∫ t, G i t) - ∫ t, H i t := fun i => by
    have h := (((HasInt.of (iG i)).sub (.of (iH i))).add ((bBB i).mul (hc j (i + 1) * (i + 1 + τ) / 2))).eq
      (g := fun t => hc j (i + 1) * (i + 1 + τ) * (M t * (((i + 1 + τ + h t / 2) * B i t - Y t) ^ 2
        / (i + 1 + τ + h t / 2)))) (fun t => by
          have q := (gp i t).ne'
          have e : h t / 2 = (i + 1 + τ + h t / 2) - (i + 1 + τ) := by ring
          have e' : h t = 2 * (i + 1 + τ + h t / 2) - 2 * (i + 1 + τ) := by ring
          simp only [hG, hH]
          generalize (i:ℝ) + 1 + τ + h t / 2 = w at q e e' ⊢
          rw [e, e']
          field_simp; ring)
    have := h.nonneg fun t => mul_nonneg (mul_nonneg (hc0 i) (by positivity)) (mul_nonneg (M0 t).le
      (div_nonneg (sq_nonneg _) (gp i t).le))
    linarith
  have sG := pr_tsum iG _ (hcs.mul_right _) bG
  have sH := pr_tsum iH _ (hcs.mul_right _) bH'
  have br := (((HasInt.of i1).mul (1 - j ^ 2 - j)).add ((HasInt.of iYA).mul p)).add (.of sG.1) |>.eq
    (g := fun t => M t * Y t * ((1 - j ^ 2 - j) * Y t + p * A t
      + ∑' i : ℕ, hc j (i + 1) * (Y t - (i + 1 + τ) * Rf (i + 1 + τ) Y t))) fun t => by
      rw [show ∑' i, G i t = M t * Y t * ∑' i : ℕ, hc j (i + 1) * (Y t - (i + 1 + τ) * Rf (i + 1 + τ) Y t) by
        rw [← tsum_mul_left]; congr 1; funext i; simp only [hG, hB]; ring]
      ring
  have eH : ∀ t, ∑' i, H i t = M t * Y t ^ 2 * ∑' i : ℕ, hc j (i + 1) * (h t / 2) / (i + 1 + τ + h t / 2) := fun t => tsum_mul_left
  refine ⟨br.1, sH.1.congr (.of_forall eH), fun K N η θ v iK pt => ?_⟩
  have tot := (((((HasInt.of i1).mul (1 - j ^ 2 - j)).sub (.of iK)).add (.of sH.1)).add ((HasInt.of iYA).mul p)).add
    ((bil w bh cY i1 iA iA dA dA).mul (-(v / 2))) |>.add
    (HasInt.sum N fun i => ((HasInt.of (iG i)).sub (.of (iH i))).add (((bBB i).mul (η i / 2)).add
      ((bil w bh cY i1 iA (iB i) dA (dB i)).mul (θ i))))
  have T := sum_le_hasSum (Finset.range N) (fun i _ => le i) (sG.2.sub sH.2)
  have := tot.nonneg fun t => (mul_nonneg (M0 t).le (pt t (A t) (Y t) fun i => B i t)).trans_eq (by
    rw [eH, mul_add, Finset.mul_sum]
    congr 1
    · ring
    · exact Finset.sum_congr rfl fun i _ => by simp only [hG, hH]; ring)
  simp only [mul_zero, add_zero] at this
  rw [br.2]; linarith
end Smol1
