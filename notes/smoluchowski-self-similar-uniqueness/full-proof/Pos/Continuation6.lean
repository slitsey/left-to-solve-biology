import Pos.Continuation5
/-! The kernel in log coordinates and the bilinear operators on bounded continuous functions. -/
open MeasureTheory Set Filter Topology Real
open scoped BoundedContinuousFunction ENNReal
namespace Smol1
noncomputable section

def Adq (q : ℝ × ℝ) : Prop := 0 < q.2 ∧ q.2 < q.1 ∧ q.1 + q.2 < 1
def cw (v : ℝ) : ℝ := (1 + exp v) ^ 3
def cW (v : ℝ) (y : ℝ × ℝ) : ℝ := cw v / (cw (v + y.1) * cw (v + y.2))
def cex (y : ℝ × ℝ) : ℝ × ℝ := (exp y.1, exp y.2)
def ckap (q y : ℝ × ℝ) : ℝ := LS.indicator (Lwt q) (cex y) * (exp y.1 * exp y.2)

lemma cw_pos (v : ℝ) : 0 < cw v := by unfold cw; positivity
lemma cw_ge (v : ℝ) : 1 ≤ cw v := one_le_pow₀ (by linarith [exp_pos v])
lemma cW_pos (v : ℝ) (y : ℝ × ℝ) : 0 < cW v y := div_pos (cw_pos _) (mul_pos (cw_pos _) (cw_pos _))
lemma cW_cont (y : ℝ × ℝ) : Continuous (fun v => cW v y) := by
  unfold cW
  refine Continuous.div (by unfold cw; fun_prop) (by unfold cw; fun_prop) fun v => ?_
  exact (mul_pos (cw_pos _) (cw_pos _)).ne'
lemma cW_meas (v : ℝ) : Measurable (cW v) := by unfold cW cw; fun_prop
lemma cex_meas : Measurable cex := by unfold cex; fun_prop
lemma ckap_meas (q : ℝ × ℝ) : Measurable (ckap q) := by
  unfold ckap
  refine Measurable.mul (Measurable.comp (Measurable.indicator (by unfold Lwt; fun_prop) LS_meas) cex_meas) (by fun_prop)
lemma ckap_nn (q y : ℝ × ℝ) : 0 ≤ ckap q y := by
  unfold ckap
  refine mul_nonneg (indicator_nonneg (fun p hp => Lwt_nn hp) _) (mul_pos (exp_pos _) (exp_pos _)).le
lemma ckap_supp {q y : ℝ × ℝ} (h : ckap q y ≠ 0) : cex y ∈ LS := by
  by_contra c
  exact h (by unfold ckap; rw [indicator_of_notMem c, zero_mul])

lemma cW_le {v : ℝ} {y : ℝ × ℝ} (h : cex y ∈ LS) : cW v y ≤ 1 := by
  have s : 1 < exp y.1 + exp y.2 := by
    have := h.2.2
    simp only [cex] at this
    linarith
  unfold cW
  rw [div_le_one (mul_pos (cw_pos _) (cw_pos _))]
  unfold cw
  rw [← mul_pow, exp_add, exp_add]
  refine pow_le_pow_left₀ (by positivity) ?_ 3
  nlinarith [mul_pos (mul_pos (exp_pos v) (exp_pos v)) (mul_pos (exp_pos y.1) (exp_pos y.2)),
    mul_lt_mul_of_pos_left s (exp_pos v)]

/-- change of variables `p = exp y` -/
lemma cn_cov (f : ℝ × ℝ → ℝ) : ∫ y : ℝ × ℝ, f (cex y) * (exp y.1 * exp y.2)
    = ∫ p in Ioi (0:ℝ) ×ˢ Ioi (0:ℝ), f p := by
  set D : ℝ × ℝ → (ℝ × ℝ →L[ℝ] ℝ × ℝ) := fun y =>
    (exp y.1 • ContinuousLinearMap.id ℝ ℝ).prodMap (exp y.2 • ContinuousLinearMap.id ℝ ℝ) with hD
  have d : ∀ y ∈ (univ : Set (ℝ × ℝ)), HasFDerivWithinAt cex (D y) univ y := by
    intro y _
    refine HasFDerivAt.hasFDerivWithinAt ?_
    have one : ∀ x : ℝ, HasFDerivAt exp (exp x • ContinuousLinearMap.id ℝ ℝ) x := fun x => by
      refine (hasDerivAt_exp x).hasFDerivAt.congr_fderiv ?_
      ext; simp
    exact HasFDerivAt.prodMap y (one y.1) (one y.2)
  have inj : InjOn cex univ := fun x _ y _ e => by
    have := Prod.ext_iff.1 e
    exact Prod.ext (exp_injective this.1) (exp_injective this.2)
  have img : cex '' univ = Ioi (0:ℝ) ×ˢ Ioi (0:ℝ) := by
    ext p
    constructor
    · rintro ⟨y, _, rfl⟩; exact ⟨exp_pos _, exp_pos _⟩
    · rintro ⟨p1, p2⟩
      exact ⟨(log p.1, log p.2), mem_univ _, Prod.ext (exp_log p1) (exp_log p2)⟩
  have det : ∀ y, (D y).det = exp y.1 * exp y.2 := fun y => by
    have : ((D y : ℝ × ℝ →L[ℝ] ℝ × ℝ) : ℝ × ℝ →ₗ[ℝ] ℝ × ℝ)
        = (exp y.1 • LinearMap.id : ℝ →ₗ[ℝ] ℝ).prodMap (exp y.2 • LinearMap.id) := rfl
    rw [ContinuousLinearMap.det, this, LinearMap.det_prodMap, LinearMap.det_smul, LinearMap.det_smul,
      LinearMap.det_id, Module.finrank_self, pow_one, pow_one, mul_one, mul_one]
  have := integral_image_eq_integral_abs_det_fderiv_smul (volume : Measure (ℝ × ℝ)) MeasurableSet.univ d inj f
  rw [img, setIntegral_univ] at this
  rw [this]
  refine integral_congr_ae (Eventually.of_forall fun y => ?_)
  simp only [det, smul_eq_mul]
  rw [abs_of_pos (mul_pos (exp_pos _) (exp_pos _)), mul_comm]

lemma cn_LS_quad : LS ⊆ Ioi (0:ℝ) ×ˢ Ioi (0:ℝ) := fun p hp =>
  ⟨hp.1, lt_trans (by have := hp.2.1; linarith : (0:ℝ) < 1 - p.1) hp.2.2⟩

lemma cn_kap_int (q : ℝ × ℝ) (F : ℝ × ℝ → ℝ) :
    ∫ y, ckap q y * F y = ∫ p, F (log p.1, log p.2) ∂cmeas q := by
  have := cn_cov (LS.indicator fun p => Lwt q p * F (log p.1, log p.2))
  rw [setIntegral_indicator LS_meas, inter_eq_right.2 cn_LS_quad] at this
  rw [cn_int_cmeas]
  simp only [smul_eq_mul]
  rw [← this]
  refine integral_congr_ae (Eventually.of_forall fun y => ?_)
  by_cases c : cex y ∈ LS
  · simp only [ckap, indicator_of_mem c]
    have e : (log (cex y).1, log (cex y).2) = y := Prod.ext (log_exp _) (log_exp _)
    rw [e]; ring
  · simp only [ckap, indicator_of_notMem c, zero_mul]

lemma cn_kap_integrable {q : ℝ × ℝ} (h : Adq q) : Integrable (ckap q) := by
  have e : ∫ y, ckap q y = cc0 q := by
    have := cn_kap_int q (fun _ => 1)
    simpa [cc0] using this
  exact Integrable.of_integral_ne_zero (by rw [e]; exact (cn_c0 h.1 h.2.1 h.2.2).2.ne')

lemma cn_kap_total {q : ℝ × ℝ} : ∫ y, ckap q y = cc0 q := by
  have := cn_kap_int q (fun _ => 1)
  simpa [cc0] using this

/-! ### bilinear integrals with a weight `0 ≤ W ≤ 1` on the support -/
structure Cwt (W : ℝ → ℝ × ℝ → ℝ) : Prop where
  meas : ∀ v, Measurable (W v)
  cont : ∀ y, Continuous (fun v => W v y)
  nn : ∀ v y, 0 ≤ W v y
  le : ∀ v y, cex y ∈ LS → W v y ≤ 1

lemma cwt_W : Cwt cW := ⟨cW_meas, cW_cont, fun v y => (cW_pos v y).le, fun _ _ h => cW_le h⟩
lemma cwt_one : Cwt (fun _ _ => 1) := ⟨fun _ => measurable_const, fun _ => continuous_const, fun _ _ => zero_le_one,
  fun _ _ _ => le_rfl⟩

def cI (q : ℝ × ℝ) (W : ℝ → ℝ × ℝ → ℝ) (F L : ℝ → ℝ) (v : ℝ) : ℝ := ∫ y, ckap q y * W v y * (F (v + y.1) * L (v + y.2))

lemma cI_bound {q : ℝ × ℝ} {W : ℝ → ℝ × ℝ → ℝ} (w : Cwt W) (F L : ℝ →ᵇ ℝ) (v : ℝ) (y : ℝ × ℝ) :
    ‖ckap q y * W v y * (F (v + y.1) * L (v + y.2))‖ ≤ ckap q y * (‖F‖ * ‖L‖) := by
  rw [norm_mul, Real.norm_of_nonneg (mul_nonneg (ckap_nn _ _) (w.nn _ _))]
  have b : ‖F (v + y.1) * L (v + y.2)‖ ≤ ‖F‖ * ‖L‖ := by
    rw [norm_mul]; exact mul_le_mul (F.norm_coe_le_norm _) (L.norm_coe_le_norm _) (norm_nonneg _) (norm_nonneg _)
  refine mul_le_mul ?_ b (norm_nonneg _) (ckap_nn _ _)
  rcases eq_or_ne (ckap q y) 0 with e | e
  · rw [e, zero_mul]
  exact mul_le_of_le_one_right (ckap_nn _ _) (w.le _ _ (ckap_supp e))

lemma cI_meas {q : ℝ × ℝ} {W : ℝ → ℝ × ℝ → ℝ} (w : Cwt W) (F L : ℝ →ᵇ ℝ) (v : ℝ) :
    AEStronglyMeasurable (fun y : ℝ × ℝ => ckap q y * W v y * (F (v + y.1) * L (v + y.2))) volume := by
  have := F.continuous.measurable
  have := L.continuous.measurable
  exact (((ckap_meas q).mul (w.meas v)).mul (by fun_prop : Measurable fun y : ℝ × ℝ => F (v + y.1) * L (v + y.2))).aestronglyMeasurable

lemma cI_int {q : ℝ × ℝ} (h : Adq q) {W : ℝ → ℝ × ℝ → ℝ} (w : Cwt W) (F L : ℝ →ᵇ ℝ) (v : ℝ) :
    Integrable (fun y : ℝ × ℝ => ckap q y * W v y * (F (v + y.1) * L (v + y.2))) :=
  ((cn_kap_integrable h).mul_const _).mono' (cI_meas w F L v) (Eventually.of_forall fun y => cI_bound w F L v y)

lemma cI_cont {q : ℝ × ℝ} (h : Adq q) {W : ℝ → ℝ × ℝ → ℝ} (w : Cwt W) (F L : ℝ →ᵇ ℝ) : Continuous (cI q W F L) := by
  refine continuous_of_dominated (fun v => cI_meas w F L v) (fun v => Eventually.of_forall fun y => cI_bound w F L v y)
    ((cn_kap_integrable h).mul_const _) (Eventually.of_forall fun y => ?_)
  exact (continuous_const.mul (w.cont y)).mul ((F.continuous.comp (by fun_prop)).mul (L.continuous.comp (by fun_prop)))

lemma cI_norm {q : ℝ × ℝ} (h : Adq q) {W : ℝ → ℝ × ℝ → ℝ} (w : Cwt W) (F L : ℝ →ᵇ ℝ) (v : ℝ) :
    ‖cI q W F L v‖ ≤ cc0 q * ‖F‖ * ‖L‖ := by
  refine (norm_integral_le_of_norm_le ((cn_kap_integrable h).mul_const _)
    (Eventually.of_forall fun y => cI_bound w F L v y)).trans_eq ?_
  rw [integral_mul_const, cn_kap_total, mul_assoc]

/-- the bilinear operator on bounded continuous functions -/
def cOp (q : ℝ × ℝ) (h : Adq q) (W : ℝ → ℝ × ℝ → ℝ) (w : Cwt W) : (ℝ →ᵇ ℝ) →L[ℝ] (ℝ →ᵇ ℝ) →L[ℝ] (ℝ →ᵇ ℝ) :=
  LinearMap.mkContinuous₂
    (LinearMap.mk₂ ℝ (fun F L => BoundedContinuousFunction.ofNormedAddCommGroup (cI q W F L) (cI_cont h w F L)
        (cc0 q * ‖F‖ * ‖L‖) (cI_norm h w F L))
      (fun F F' L => by
        ext v
        show cI q W ⇑(F + F') L v = cI q W F L v + cI q W F' L v
        unfold cI
        rw [← integral_add (cI_int h w F L v) (cI_int h w F' L v)]
        congr 1; funext y; simp only [BoundedContinuousFunction.coe_add, Pi.add_apply]; ring)
      (fun c F L => by
        ext v
        show cI q W ⇑(c • F) L v = c * cI q W F L v
        unfold cI
        rw [← integral_const_mul]
        congr 1; funext y; simp only [BoundedContinuousFunction.coe_smul, smul_eq_mul]; ring)
      (fun F L L' => by
        ext v
        show cI q W F ⇑(L + L') v = cI q W F L v + cI q W F L' v
        unfold cI
        rw [← integral_add (cI_int h w F L v) (cI_int h w F L' v)]
        congr 1; funext y; simp only [BoundedContinuousFunction.coe_add, Pi.add_apply]; ring)
      (fun c F L => by
        ext v
        show cI q W F ⇑(c • L) v = c * cI q W F L v
        unfold cI
        rw [← integral_const_mul]
        congr 1; funext y; simp only [BoundedContinuousFunction.coe_smul, smul_eq_mul]; ring))
    (cc0 q) (fun F L => by
      have c0 : 0 ≤ cc0 q := measureReal_nonneg
      exact (BoundedContinuousFunction.norm_le (mul_nonneg (mul_nonneg c0 (norm_nonneg _)) (norm_nonneg _))).2
        (cI_norm h w F L))

lemma cOp_apply (q : ℝ × ℝ) (h : Adq q) (W : ℝ → ℝ × ℝ → ℝ) (w : Cwt W) (F L : ℝ →ᵇ ℝ) (v : ℝ) :
    cOp q h W w F L v = cI q W F L v := rfl

/-- continuity of the operator in the exponents, in `L¹` of the kernels -/
lemma cOp_dist {q q' : ℝ × ℝ} (h : Adq q) (h' : Adq q') {W : ℝ → ℝ × ℝ → ℝ} (w : Cwt W)
    (hW : ∀ v y, W v y ≤ 1 ∨ ckap q y = 0 ∧ ckap q' y = 0)
    (F L : ℝ →ᵇ ℝ) (v : ℝ) : ‖cI q W F L v - cI q' W F L v‖ ≤ (∫ y, |ckap q y - ckap q' y|) * ‖F‖ * ‖L‖ := by
  unfold cI
  rw [← integral_sub (cI_int h w F L v) (cI_int h' w F L v), mul_assoc, ← integral_mul_const]
  refine norm_integral_le_of_norm_le (((cn_kap_integrable h).sub (cn_kap_integrable h')).abs.mul_const _)
    (Eventually.of_forall fun y => ?_)
  rw [← sub_mul, ← sub_mul, norm_mul, norm_mul, norm_mul, Real.norm_eq_abs, Real.norm_of_nonneg (w.nn _ _)]
  have b : ‖F (v + y.1)‖ * ‖L (v + y.2)‖ ≤ ‖F‖ * ‖L‖ :=
    mul_le_mul (F.norm_coe_le_norm _) (L.norm_coe_le_norm _) (norm_nonneg _) (norm_nonneg _)
  refine mul_le_mul ?_ b (mul_nonneg (norm_nonneg _) (norm_nonneg _)) (abs_nonneg _)
  rcases hW v y with c | ⟨c1, c2⟩
  · exact mul_le_of_le_one_right (abs_nonneg _) c
  · rw [c1, c2, sub_self, abs_zero, zero_mul]

lemma cW_or (q q' : ℝ × ℝ) (v : ℝ) (y : ℝ × ℝ) : cW v y ≤ 1 ∨ ckap q y = 0 ∧ ckap q' y = 0 := by
  by_cases c : cex y ∈ LS
  · exact .inl (cW_le c)
  · exact .inr ⟨by unfold ckap; rw [indicator_of_notMem c, zero_mul],
      by unfold ckap; rw [indicator_of_notMem c, zero_mul]⟩

/-- the kernels depend continuously on the exponents in `L¹` -/
lemma cn_kap_tendsto {qs : ℕ → ℝ × ℝ} {q : ℝ × ℝ} (h : Adq q) (hs : ∀ n, Adq (qs n)) (lim : Tendsto qs atTop (𝓝 q)) :
    Tendsto (fun n => ∫ y, |ckap (qs n) y - ckap q y|) atTop (𝓝 0) := by
  obtain ⟨b0, ab, s⟩ := h
  set l := q.2 / 2 with hl
  set u := (q.1 + (1 - q.2)) / 2 with hu
  have l0 : 0 < l := by positivity
  have lu : l ≤ u := by simp only [hl, hu]; linarith
  have u1 : u < 1 := by simp only [hu]; linarith
  have near : ∀ᶠ n in atTop, (l ≤ (qs n).1 ∧ (qs n).1 ≤ u) ∧ (l ≤ (qs n).2 ∧ (qs n).2 ≤ u) := by
    have a1 := (continuous_fst.tendsto q).comp lim
    have a2 := (continuous_snd.tendsto q).comp lim
    have e1 := a1.eventually (Icc_mem_nhds (show l < q.1 by simp only [hl]; linarith) (show q.1 < u by simp only [hu]; linarith))
    have e2 := a2.eventually (Icc_mem_nhds (show l < q.2 by simp only [hl]; linarith) (show q.2 < u by simp only [hu]; linarith))
    exact e1.and e2
  have qq : (l ≤ q.1 ∧ q.1 ≤ u) ∧ (l ≤ q.2 ∧ q.2 ≤ u) := by
    simp only [hl, hu]; exact ⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩
  set maj : ℝ × ℝ → ℝ := fun y => LS.indicator (Lmaj l u) (cex y) * (exp y.1 * exp y.2) with hmaj
  have majI : Integrable maj := by
    have nn : ∀ y, 0 ≤ maj y := fun y => by
      refine mul_nonneg (indicator_nonneg (fun p hp => ?_) _) (mul_pos (exp_pos _) (exp_pos _)).le
      exact (Lwt_nn (q := (l, l)) hp).trans (Lwt_le le_rfl lu le_rfl lu hp)
    refine Integrable.of_integral_ne_zero (ne_of_gt ?_)
    have e : ∫ y, maj y = ∫ p in LS, Lmaj l u p := by
      have := cn_cov (LS.indicator (Lmaj l u))
      rw [setIntegral_indicator LS_meas, inter_eq_right.2 cn_LS_quad] at this
      exact this
    rw [e]
    have c := (cn_c0 (q := (u, l)) l0 (show l < u by simp only [hl, hu]; linarith)
      (show u + l < 1 by simp only [hl, hu]; linarith)).2
    have t : cc0 (u, l) ≤ ∫ p in LS, Lmaj l u p := by
      have e2 : cc0 (u, l) = ∫ p in LS, Lwt (u, l) p := by
        have := cn_int_cmeas (u, l) (fun _ => (1:ℝ))
        simpa [cc0] using this
      rw [e2]
      refine integral_mono_of_nonneg ((ae_restrict_mem LS_meas).mono fun p hp => Lwt_nn hp) (Lmaj_int l0 lu u1)
        ((ae_restrict_mem LS_meas).mono fun p hp => Lwt_le lu le_rfl le_rfl lu hp)
    linarith
  have bnd : ∀ r : ℝ × ℝ, (l ≤ r.1 ∧ r.1 ≤ u) ∧ (l ≤ r.2 ∧ r.2 ≤ u) → ∀ y, ckap r y ≤ maj y := by
    intro r hr y
    refine mul_le_mul_of_nonneg_right ?_ (mul_pos (exp_pos _) (exp_pos _)).le
    by_cases c : cex y ∈ LS
    · rw [indicator_of_mem c, indicator_of_mem c]; exact Lwt_le hr.1.1 hr.1.2 hr.2.1 hr.2.2 c
    · rw [indicator_of_notMem c, indicator_of_notMem c]
  have := tendsto_integral_filter_of_dominated_convergence (μ := (volume : Measure (ℝ × ℝ))) (l := atTop)
    (F := fun n y => |ckap (qs n) y - ckap q y|) (f := fun _ => 0) (fun y => 2 * maj y)
    (Eventually.of_forall fun n => (((ckap_meas _).sub (ckap_meas _)).norm).aestronglyMeasurable)
    (near.mono fun n hn => Eventually.of_forall fun y => by
      rw [Real.norm_eq_abs, abs_abs]
      have a := bnd _ hn y
      have b := bnd _ qq y
      have c := ckap_nn (qs n) y
      have d := ckap_nn q y
      rw [abs_le]; constructor <;> linarith)
    (majI.const_mul 2) (Eventually.of_forall fun y => by
      have c : Tendsto (fun n => ckap (qs n) y) atTop (𝓝 (ckap q y)) := by
        unfold ckap
        refine Tendsto.mul_const _ ?_
        by_cases c : cex y ∈ LS
        · simp only [indicator_of_mem c]
          have p1 : (cex y).1 ≠ 0 := (exp_pos _).ne'
          have p2 : (cex y).2 ≠ 0 := (exp_pos _).ne'
          have : Continuous (fun r : ℝ × ℝ => Lwt r (cex y)) := by
            unfold Lwt
            exact ((continuous_const.rpow (by fun_prop) fun _ => Or.inl p1).mul
              (continuous_const.rpow (by fun_prop) fun _ => Or.inl p2)).add
              ((continuous_const.rpow (by fun_prop) fun _ => Or.inl p1).mul
              (continuous_const.rpow (by fun_prop) fun _ => Or.inl p2))
          exact (this.tendsto q).comp lim
        · simp only [indicator_of_notMem c]; exact tendsto_const_nhds
      have := (c.sub_const (ckap q y)).abs
      rwa [sub_self, abs_zero] at this)
  simpa using this

/-! ### translation modulus -/
def cmod (q : ℝ × ℝ) (t : ℝ) : ℝ :=
  exp (3 * |t|) * (∫ y, |ckap q (y - (t, t)) - ckap q y|) + (exp (3 * |t|) - 1) * cc0 q

lemma cn_shift_L1 {q : ℝ × ℝ} (h : Adq q) : Tendsto (fun t : ℝ => ∫ y, |ckap q (y - (t, t)) - ckap q y|) (𝓝 0) (𝓝 0) := by
  set k := (cn_kap_integrable h).toL1 (ckap q) with hk
  have mp : ∀ t : ℝ, MeasurePreserving (fun y : ℝ × ℝ => y - (t, t)) volume volume := fun t =>
    measurePreserving_sub_right volume (t, t)
  set g : ℝ → C(ℝ × ℝ, ℝ × ℝ) := fun t => ⟨fun y => y - (t, t), by fun_prop⟩ with hg
  have cg : Continuous g := ContinuousMap.continuous_of_continuous_uncurry _ (by
    unfold Function.uncurry; simp only [hg, ContinuousMap.coe_mk]; fun_prop)
  have T : Tendsto (fun t => Lp.compMeasurePreserving (g t) (mp t) k) (𝓝 0)
      (𝓝 (Lp.compMeasurePreserving (g 0) (mp 0) k)) :=
    Tendsto.compMeasurePreservingLp tendsto_const_nhds (cg.tendsto 0) mp (mp 0) ENNReal.one_ne_top
  have d := tendsto_iff_norm_sub_tendsto_zero.1 T
  refine d.congr fun t => ?_
  rw [L1.norm_eq_integral_norm]
  refine integral_congr_ae ?_
  have ke : k =ᵐ[volume] ckap q := (cn_kap_integrable h).coeFn_toL1
  have e1 : ∀ s : ℝ, Lp.compMeasurePreserving (g s) (mp s) k =ᵐ[volume] fun y => ckap q (y - (s, s)) := fun s =>
    (Lp.coeFn_compMeasurePreserving k (mp s)).trans ((mp s).quasiMeasurePreserving.ae_eq_comp ke)
  filter_upwards [Lp.coeFn_sub (Lp.compMeasurePreserving (g t) (mp t) k) (Lp.compMeasurePreserving (g 0) (mp 0) k),
    e1 t, e1 0] with y a b c
  rw [a, Pi.sub_apply, b, c, Real.norm_eq_abs]
  simp [Prod.mk_zero_zero]

lemma cn_mod_zero {q : ℝ × ℝ} (h : Adq q) : Tendsto (cmod q) (𝓝 0) (𝓝 0) := by
  have e : Tendsto (fun t : ℝ => exp (3 * |t|)) (𝓝 0) (𝓝 1) := by
    have : Continuous (fun t : ℝ => exp (3 * |t|)) := by fun_prop
    exact this.tendsto' 0 1 (by simp)
  have := (e.mul (cn_shift_L1 h)).add ((e.sub_const 1).mul_const (cc0 q))
  rw [mul_zero, sub_self, zero_mul, add_zero] at this
  exact this

lemma cw_ratio (v t : ℝ) : cw (v + t) ≤ exp (3 * |t|) * cw v := by
  have e : exp (3 * |t|) = exp |t| ^ 3 := by rw [← exp_nat_mul]; norm_num
  unfold cw
  rw [e, ← mul_pow]
  refine pow_le_pow_left₀ (by positivity) ?_ 3
  have a : exp (v + t) ≤ exp |t| * exp v := by
    rw [← exp_add]; exact exp_le_exp.2 (by linarith [le_abs_self t])
  nlinarith [one_le_exp (abs_nonneg t)]

/-- the weights allowed in the modulus estimate -/
structure Cwm (W : ℝ → ℝ × ℝ → ℝ) : Prop extends Cwt W where
  shift : ∀ q v t y, |ckap q (y - (t, t)) * W (v + t) (y - (t, t)) - ckap q y * W v y|
    ≤ exp (3 * |t|) * |ckap q (y - (t, t)) - ckap q y| + (exp (3 * |t|) - 1) * ckap q y

lemma cwm_one : Cwm (fun _ _ => 1) := by
  refine ⟨cwt_one, fun q v t y => ?_⟩
  have a : (1:ℝ) ≤ exp (3 * |t|) := one_le_exp (by positivity)
  rw [mul_one, mul_one]
  have := le_mul_of_one_le_left (abs_nonneg (ckap q (y - (t, t)) - ckap q y)) a
  have := mul_nonneg (sub_nonneg.2 a) (ckap_nn q y)
  linarith

lemma cwm_W : Cwm cW := by
  refine ⟨cwt_W, fun q v t y => ?_⟩
  set E := exp (3 * |t|) with hE
  have a : (1:ℝ) ≤ E := one_le_exp (by positivity)
  set ρ := cw (v + t) / cw v with hρ
  have e : cW (v + t) (y - (t, t)) = cW v y * ρ := by
    have n := (cw_pos v).ne'
    simp only [cW, Prod.fst_sub, Prod.snd_sub, hρ]
    rw [show v + t + (y.1 - t) = v + y.1 by ring, show v + t + (y.2 - t) = v + y.2 by ring]
    field_simp
  have r1 : ρ ≤ E := by
    rw [hρ, div_le_iff₀ (cw_pos _)]; exact cw_ratio v t
  have r2 : 1 ≤ E * ρ := by
    have := cw_ratio (v + t) (-t)
    rw [add_neg_cancel_right, abs_neg] at this
    rw [hρ, ← mul_div_assoc, le_div_iff₀ (cw_pos _), one_mul]; exact this
  have ρ0 : 0 < ρ := div_pos (cw_pos _) (cw_pos _)
  have r3 : |ρ - 1| ≤ E - 1 := by
    rw [abs_le]; refine ⟨?_, by linarith⟩
    nlinarith [sq_nonneg (E - 1)]
  have W0 := (cW_pos v y).le
  set k := ckap q y with hk
  set k' := ckap q (y - (t, t)) with hk'
  have k0 : 0 ≤ k := ckap_nn _ _
  rw [e]
  have split : k' * (cW v y * ρ) - k * cW v y = (k' - k) * (cW v y * ρ) + k * cW v y * (ρ - 1) := by ring
  rw [split]
  refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [abs_mul, abs_of_nonneg (mul_nonneg W0 ρ0.le), mul_comm E]
    by_cases c' : cex (y - (t, t)) ∈ LS
    · have := cW_le (v := v + t) c'
      rw [e] at this
      exact mul_le_mul_of_nonneg_left (this.trans a) (abs_nonneg _)
    have z : k' = 0 := by simp only [hk', ckap, indicator_of_notMem c', zero_mul]
    by_cases c : cex y ∈ LS
    · refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
      exact (mul_le_mul (cW_le c) r1 ρ0.le zero_le_one).trans_eq (one_mul _)
    have z' : k = 0 := by simp only [hk, ckap, indicator_of_notMem c, zero_mul]
    rw [z, z', sub_self, abs_zero, zero_mul, zero_mul]
  · rw [abs_mul, abs_of_nonneg (mul_nonneg k0 W0), mul_comm (E - 1)]
    refine mul_le_mul ?_ r3 (abs_nonneg _) k0
    by_cases c : cex y ∈ LS
    · exact mul_le_of_le_one_right k0 (cW_le c)
    have z' : k = 0 := by simp only [hk, ckap, indicator_of_notMem c, zero_mul]
    rw [z', zero_mul]

lemma cI_mod {q : ℝ × ℝ} (h : Adq q) {W : ℝ → ℝ × ℝ → ℝ} (w : Cwm W) (F L : ℝ →ᵇ ℝ) (v t : ℝ) :
    |cI q W F L (v + t) - cI q W F L v| ≤ ‖F‖ * ‖L‖ * cmod q t := by
  have i1 := cI_int h w.toCwt F L (v + t)
  have i0 := cI_int h w.toCwt F L v
  have ki := cn_kap_integrable h
  have mp := measurePreserving_sub_right (volume : Measure (ℝ × ℝ)) (t, t)
  have ks : Integrable (fun y => ckap q (y - (t, t))) := ki.comp_sub_right (t, t)
  have e : cI q W F L (v + t) = ∫ y, ckap q (y - (t, t)) * W (v + t) (y - (t, t)) * (F (v + y.1) * L (v + y.2)) := by
    unfold cI
    rw [← integral_sub_right_eq_self (fun y => ckap q y * W (v + t) y * (F (v + t + y.1) * L (v + t + y.2))) (t, t)]
    congr 1; funext y
    simp only [Prod.fst_sub, Prod.snd_sub]
    rw [show v + t + (y.1 - t) = v + y.1 by ring, show v + t + (y.2 - t) = v + y.2 by ring]
  have i1' : Integrable (fun y => ckap q (y - (t, t)) * W (v + t) (y - (t, t)) * (F (v + y.1) * L (v + y.2))) := by
    refine (i1.comp_sub_right (t, t)).congr (Eventually.of_forall fun y => ?_)
    simp only [Prod.fst_sub, Prod.snd_sub]
    rw [show v + t + (y.1 - t) = v + y.1 by ring, show v + t + (y.2 - t) = v + y.2 by ring]
  rw [e]
  unfold cI
  rw [← integral_sub i1' i0, ← Real.norm_eq_abs]
  have j1 := ((ks.sub ki).abs.const_mul (exp (3 * |t|)))
  have j2 := ki.const_mul (exp (3 * |t|) - 1)
  have J : Integrable (fun y => (exp (3 * |t|) * |ckap q (y - (t, t)) - ckap q y| + (exp (3 * |t|) - 1) * ckap q y)
      * (‖F‖ * ‖L‖)) := (j1.add j2).mul_const _
  refine (norm_integral_le_of_norm_le J (Eventually.of_forall fun y => ?_)).trans_eq ?_
  · rw [← sub_mul, norm_mul, Real.norm_eq_abs]
    have b : ‖F (v + y.1) * L (v + y.2)‖ ≤ ‖F‖ * ‖L‖ := by
      rw [norm_mul]; exact mul_le_mul (F.norm_coe_le_norm _) (L.norm_coe_le_norm _) (norm_nonneg _) (norm_nonneg _)
    exact mul_le_mul (w.shift q v t y) b (norm_nonneg _) ((abs_nonneg _).trans (w.shift q v t y))
  · have a1 : Integrable (fun y => exp (3 * |t|) * |ckap q (y - (t, t)) - ckap q y|) := j1
    rw [integral_mul_const, integral_add a1 j2, integral_const_mul, integral_const_mul, cn_kap_total]
    unfold cmod; ring

/-- the weighted kernel is small at large sizes -/
lemma cn_right {q : ℝ × ℝ} (h : Adq q) : Tendsto (fun v => ∫ y, ckap q y * cW v y) atTop (𝓝 0) := by
  have := tendsto_integral_filter_of_dominated_convergence (μ := (volume : Measure (ℝ × ℝ))) (l := atTop)
    (F := fun v y => ckap q y * cW v y) (f := fun _ => 0) (ckap q)
    (Eventually.of_forall fun v => ((ckap_meas q).mul (cW_meas v)).aestronglyMeasurable)
    (Eventually.of_forall fun v => Eventually.of_forall fun y => by
      rw [Real.norm_of_nonneg (mul_nonneg (ckap_nn _ _) (cW_pos _ _).le)]
      rcases eq_or_ne (ckap q y) 0 with e | e
      · rw [e, zero_mul]
      exact mul_le_of_le_one_right (ckap_nn _ _) (cW_le (ckap_supp e)))
    (cn_kap_integrable h) (Eventually.of_forall fun y => by
      have this : Tendsto (fun v => cW v y) atTop (𝓝 0) := by
        set s := exp y.1 with hs
        set r := exp y.2 with hr
        have s0 : 0 < s := exp_pos _
        have r0 : 0 < r := exp_pos _
        have le : ∀ v, cW v y ≤ (((exp v)⁻¹ * (exp v)⁻¹ + (exp v)⁻¹) / (s * r)) ^ 3 := by
          intro v
          have x0 := exp_pos v
          unfold cW cw
          rw [exp_add, exp_add, ← hs, ← hr, ← mul_pow, ← div_pow]
          refine pow_le_pow_left₀ (by positivity) ?_ 3
          have e : ((exp v)⁻¹ * (exp v)⁻¹ + (exp v)⁻¹) / (s * r) = (1 + exp v) / (exp v * s * (exp v * r)) := by
            field_simp
          rw [e]
          refine div_le_div_of_nonneg_left (by positivity) (by positivity) ?_
          exact mul_le_mul (by linarith) (by linarith) (by positivity) (by positivity)
        refine squeeze_zero (fun v => (cW_pos _ _).le) le ?_
        have i : Tendsto (fun v => (exp v)⁻¹) atTop (𝓝 0) := Tendsto.inv_tendsto_atTop tendsto_exp_atTop
        have := (((i.mul i).add i).div_const (s * r)).pow 3
        simpa using this
      have := this.const_mul (ckap q y)
      rwa [mul_zero] at this)
  simpa using this

end
end Smol1
