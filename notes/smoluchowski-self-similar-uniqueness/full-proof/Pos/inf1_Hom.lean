import Pos.inf1_Dic
import Pos.LeftLimit
import Pos.inf1_Rig
import Pos.Cont
import Pos.Prim1
/-! The derivative at a solution is an isomorphism: one segment of operators from `H ↦ 2hθ Y H` to the derivative,
with a lower bound on a subspace of finite codimension. -/
open MeasureTheory Set Filter Topology Real Bio.smoluchowski_self_similar_uniqueness
open scoped BoundedContinuousFunction
namespace Smol1
noncomputable section

/-! ### compactness -/
/-- a uniformly equicontinuous sequence with values in a compact set has a continuously convergent subsequence -/
lemma arz_seq {E : Type*} [MetricSpace E] {S : Set E} (hS : IsCompact S) {g : ℕ → ℝ → E} (bg : ∀ n x, g n x ∈ S)
    (ue : ∀ ε > 0, ∃ d > 0, ∀ n x y, dist x y < d → dist (g n x) (g n y) < ε) :
    ∃ (σ : ℕ → ℕ) (F : ℝ → E), StrictMono σ ∧ Continuous F ∧
      ∀ (x : ℕ → ℝ) (x0 : ℝ), Tendsto x atTop (𝓝 x0) → Tendsto (fun n => g (σ n) (x n)) atTop (𝓝 (F x0)) := by
  obtain ⟨G, _, σ, σm, tσ⟩ := (isCompact_univ_pi (X := fun _ : ℚ => E) fun _ => hS).tendsto_subseq
    (x := fun n (r : ℚ) => g n r) fun n r _ => bg n r
  have cau : ∀ x : ℝ, ∃ y, Tendsto (fun n => g (σ n) x) atTop (𝓝 y) := fun x => by
    have : CauchySeq fun n => g (σ n) x := by
      refine Metric.cauchySeq_iff.2 fun e e0 => ?_
      obtain ⟨d, d0, hd⟩ := ue (e / 4) (by positivity)
      obtain ⟨r, r1, r2⟩ := exists_rat_btwn (show x < x + d by linarith only [d0])
      obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.1 (((continuous_apply r).tendsto _).comp tσ).cauchySeq (e / 2) (by positivity)
      have near : ∀ n, dist (g n x) (g n r) < e / 4 := fun n => hd n x r (by
        rw [Real.dist_eq, abs_sub_comm, abs_of_pos (by linarith only [r1])]; linarith only [r2])
      refine ⟨N, fun m hm n hn => ?_⟩
      have H : dist (g (σ m) r) (g (σ n) r) < e / 2 := hN m hm n hn
      linarith only [dist_triangle4_right (g (σ m) x) (g (σ n) x) (g (σ m) r) (g (σ n) r), H, near (σ m), near (σ n)]
    obtain ⟨y, _, hy⟩ := cauchySeq_tendsto_of_isComplete hS.isComplete (fun n => bg _ _) this
    exact ⟨y, hy⟩
  choose F tF using cau
  refine ⟨σ, F, σm, Metric.continuous_iff.2 fun x e e0 => ?_, fun x x0 hx => Metric.tendsto_nhds.2 fun e e0 => ?_⟩
  · obtain ⟨d, d0, hd⟩ := ue (e / 2) (by positivity)
    exact ⟨d, d0, fun y hy => (le_of_tendsto' ((tF y).dist (tF x)) fun n => (hd (σ n) y x hy).le).trans_lt (half_lt_self e0)⟩
  · obtain ⟨d, d0, hd⟩ := ue (e / 2) (by positivity)
    filter_upwards [Metric.tendsto_nhds.1 (tF x0) (e / 2) (by positivity), Metric.tendsto_nhds.1 hx d d0] with n h1 h2
    linarith only [dist_triangle (g (σ n) (x n)) (g (σ n) x0) (F x0), h1, hd (σ n) _ _ h2]

/-- where a sequence of functions is large -/
lemma esc {H : ℕ → ℝ →ᵇ ℝ} {ε : ℝ} (ε0 : 0 ≤ ε) (h : ∀ n, ε < ‖H n‖) : ∃ (σ : ℕ → ℕ) (V : ℕ → ℝ), StrictMono σ ∧
    (∀ n, ε < |H (σ n) (V n)|) ∧ (Tendsto V atTop atBot ∨ Tendsto V atTop atTop ∨ ∃ v, Tendsto V atTop (𝓝 v)) := by
  have ex : ∀ n, ∃ v, ε < |H n v| := fun n => by
    by_contra c
    push Not at c
    exact (h n).not_ge ((BoundedContinuousFunction.norm_le ε0).2 c)
  choose V hV using ex
  obtain ⟨e, σ, σm, t⟩ := CompactSpace.tendsto_subseq fun n => (V n : EReal)
  refine ⟨σ, V ∘ σ, σm, fun n => hV _, ?_⟩
  induction e using EReal.rec with
  | bot => exact .inl ((EReal.tendsto_coe_nhds_bot_iff (f := V ∘ σ)).1 t)
  | coe v => exact .inr (.inr ⟨v, (EReal.tendsto_coe (m := V ∘ σ)).1 t⟩)
  | top => exact .inr (.inl ((EReal.tendsto_coe_nhds_top_iff (f := V ∘ σ)).1 t))

lemma cw_bot : Tendsto cw atBot (𝓝 1) := by
  have := (tendsto_exp_atBot.const_add (1:ℝ)).pow 3
  rwa [add_zero, one_pow] at this

/-- limits of the operator along sequences of functions and points -/
lemma cJ_lim {k : ℝ × ℝ → ℝ} (hk : IntegrableOn k LS) {F L : ℕ → ℝ →ᵇ ℝ} {A B : ℝ} (bF : ∀ n, ‖F n‖ ≤ A) (bL : ∀ n, ‖L n‖ ≤ B)
    {w : ℕ → ℝ} (tw : Tendsto w atTop atBot) {f l : ℝ × ℝ → ℝ} (tF : ∀ p, Tendsto (fun n => F n (w n + log p.1)) atTop (𝓝 (f p)))
    (tL : ∀ p, Tendsto (fun n => L n (w n + log p.2)) atTop (𝓝 (l p))) :
    Tendsto (fun n => cJ k (F n) (L n) (w n)) atTop (𝓝 (∫ p in LS, k p * (f p * l p))) := by
  refine tendsto_integral_of_dominated_convergence (fun p => |k p| * (A * B)) (fun n => cJ_meas hk _ _ _) (hk.abs.mul_const _)
    (fun n => ae_restrict_of_forall_mem LS_meas fun p hp => (cJ_bd k _ _ _ p).trans ?_) (ae_of_all _ fun p => ?_)
  · exact mul_le_mul (mul_le_of_le_one_right (abs_nonneg _) (cW_le _ hp)) (mul_le_mul (bF n) (bL n) (norm_nonneg _)
      ((norm_nonneg _).trans (bF n))) (by positivity) (abs_nonneg _)
  · have c : ∀ y, Tendsto (fun n => cw (w n + y)) atTop (𝓝 1) := fun y => cw_bot.comp (tendsto_atBot_add_const_right _ _ tw)
    have := (((cw_bot.comp tw).div ((c (log p.1)).mul (c (log p.2))) (by norm_num)).mul ((tF p).mul (tL p))).const_mul (k p)
    simpa only [mul_one, div_one, one_mul, Pi.div_apply, Function.comp, cW] using this

lemma cJ_LB2 (q : ℝ × ℝ) (F L : ℝ → ℝ) (v : ℝ) :
    cJ (Lwt q) F L v / cw v = LB2 q (fun u => F u / cw u) (fun u => L u / cw u) v := by
  rw [cJ, LB2, ← integral_div]
  congr 1; funext p
  have := (cw_pos v).ne'
  have := (cw_pos (v + log p.1)).ne'
  have := (cw_pos (v + log p.2)).ne'
  rw [cW]; field_simp

/-- the operator is uniformly equicontinuous on bounded sets -/
lemma cJ_mod {q : ℝ × ℝ} (h : Adq q) {M ε : ℝ} (M0 : 0 ≤ M) (ε0 : 0 < ε) : ∃ d > 0, ∀ F L : ℝ →ᵇ ℝ, ‖F‖ ≤ M → ‖L‖ ≤ M → ∀ x y,
    dist x y < d → |cJ (Lwt q) F L x / cw x - cJ (Lwt q) F L y / cw y| < ε := by
  obtain ⟨d, d0, H⟩ := LB2_mod (lt_min h.1 (sub_pos.2 h.2.2)) (show 0 < ε / (M * M + 1) by positivity)
  refine ⟨d, d0, fun F L hF hL x y D => ?_⟩
  have b : ∀ E : ℝ →ᵇ ℝ, ‖E‖ ≤ M → Measurable (fun u => E u / cw u) ∧ ∀ u, |E u / cw u| ≤ M := fun E hE =>
    ⟨E.continuous.measurable.div cw_cont.measurable, fun u => by
      rw [abs_div, abs_of_pos (cw_pos u)]
      exact (div_le_self (abs_nonneg _) (cw_ge u)).trans ((E.norm_coe_le_norm u).trans hE)⟩
  have := H q (min_le_left _ _) h.2.1 (by linarith [min_le_right q.2 (1 - (q.1 + q.2))]) _ _ (b F hF).1 (b L hL).1 M M
    (b F hF).2 (b L hL).2 y (x - y) (by rw [← Real.dist_eq]; exact D.le)
  rw [add_sub_cancel] at this
  rw [cJ_LB2, cJ_LB2]
  refine this.trans_lt ?_
  rw [mul_div_assoc', div_lt_iff₀ (by positivity)]; linarith

/-! ### the starting operator -/
def cth (k v : ℝ) : ℝ := (1 + exp (2 * (k * v)))⁻¹
lemma cth_cont (k : ℝ) : Continuous (cth k) := Continuous.inv₀ (by fun_prop) fun v => by positivity
lemma cth_pos (k v : ℝ) : 0 < cth k v := by unfold cth; positivity
lemma cth_le (k v : ℝ) : cth k v ≤ 1 := inv_le_one_of_one_le₀ (by linarith [exp_pos (2 * (k * v))])
lemma cth_cosh (k v : ℝ) : (2 * cth k v - 1) * cosh (k * v) = -sinh (k * v) := by
  rw [cth, cosh_eq, sinh_eq, exp_neg, show 2 * (k * v) = k * v + k * v by ring, exp_add]
  have := exp_pos (k * v)
  field_simp; ring

lemma Lf_int {k : ℝ} (k0 : 0 < k) {H : ℝ → ℝ} (cH : Continuous H) {M : ℝ} (bH : ∀ v, |H v| ≤ M) {g : ℝ → ℝ} (cg : Continuous g) (t : ℝ) :
    IntegrableOn (fun r => exp (-(k * r)) * H (g r)) (Ioi t) := by
  have := exp_neg_integrableOn_Ioi t k0
  simp only [neg_mul] at this
  exact this.mul_bdd (cH.comp cg).aestronglyMeasurable (ae_of_all _ fun r => bH _)

lemma Lf_bd {k : ℝ} (k0 : 0 < k) (H : ℝ →ᵇ ℝ) (v : ℝ) : |2 * k * Lf k H v| ≤ 2 * ‖H‖ := by
  have i := exp_neg_integrableOn_Ioi 0 k0
  have : |Lf k H v| ≤ k⁻¹ * ‖H‖ := by
    unfold Lf
    rw [← Real.norm_eq_abs]
    refine (norm_integral_le_of_norm_le (i.mul_const ‖H‖) (ae_of_all _ fun r => ?_)).trans_eq ?_
    · rw [norm_mul, Real.norm_of_nonneg (exp_pos _).le, neg_mul]
      exact mul_le_mul_of_nonneg_left (H.norm_coe_le_norm _) (exp_pos _).le
    · rw [integral_mul_const, integral_exp_mul_Ioi (by linarith), mul_zero, exp_zero, neg_div_neg_eq, one_div]
  rw [abs_mul, abs_of_pos (by positivity)]
  refine (mul_le_mul_of_nonneg_left this (by positivity)).trans_eq ?_
  field_simp

lemma Lf_deriv {k : ℝ} (k0 : 0 < k) (H : ℝ →ᵇ ℝ) (v : ℝ) : HasDerivAt (Lf k H) (H v - k * Lf k H v) v :=
  pr_Lf_deriv H.continuous (fun t => Lf_int k0 H.continuous H.norm_coe_le_norm continuous_neg t) v

lemma Lf_cont {k : ℝ} (k0 : 0 < k) (H : ℝ →ᵇ ℝ) : Continuous (Lf k H) :=
  continuous_iff_continuousAt.2 fun v => (Lf_deriv k0 H v).continuousAt

/-- the filter is the only bounded solution of `Y' = H - k Y` -/
lemma Lf_unique {k : ℝ} (k0 : 0 < k) (H : ℝ →ᵇ ℝ) {Y : ℝ → ℝ} {M : ℝ} (bY : ∀ v, |Y v| ≤ M) (dY : ∀ v, HasDerivAt Y (H v - k * Y v) v) (v : ℝ) :
    Lf k H v = Y v := by
  have d : ∀ v, HasDerivAt (fun v => exp (k * v) * (Lf k H v - Y v)) 0 v := fun v => by
    have e : HasDerivAt (fun v => exp (k * v)) (exp (k * v) * k) v := by simpa using ((hasDerivAt_id v).const_mul k).exp
    refine (e.mul ((Lf_deriv k0 H v).sub (dY v))).congr_deriv ?_
    simp only [Pi.sub_apply]; ring
  have c := fun u => is_const_of_deriv_eq_zero (fun x => (d x).differentiableAt) (fun x => (d x).deriv) v u
  have t : Tendsto (fun u => exp (k * u) * (Lf k H u - Y u)) atBot (𝓝 0) := by
    refine squeeze_zero_norm (a := fun u => exp (k * u) * (‖H‖ / k + M)) (fun u => ?_) ?_
    · rw [norm_mul, Real.norm_of_nonneg (exp_pos _).le]
      have b := Lf_bd k0 H u
      rw [abs_mul, abs_of_pos (by positivity), mul_assoc, mul_le_mul_iff_right₀ two_pos, mul_comm, ← le_div_iff₀ k0] at b
      exact mul_le_mul_of_nonneg_left ((norm_sub_le _ _).trans (add_le_add b (bY u))) (exp_pos _).le
    · simpa using (tendsto_exp_atBot.comp (tendsto_id.const_mul_atBot k0)).mul_const (‖H‖ / k + M)
  have := tendsto_nhds_unique (tendsto_const_nhds.congr c) t
  exact sub_eq_zero.1 ((mul_eq_zero.1 this).resolve_left (exp_pos _).ne')

/-- `H ↦ 2kθ ∫ e^{-kr} H(v-r)` -/
def cD (k : ℝ) (k0 : 0 < k) : (ℝ →ᵇ ℝ) →L[ℝ] (ℝ →ᵇ ℝ) :=
  have bd : ∀ (H : ℝ →ᵇ ℝ) v, ‖cth k v * (2 * k * Lf k H v)‖ ≤ 2 * ‖H‖ := fun H v => by
    rw [norm_mul, Real.norm_of_nonneg (cth_pos k v).le]
    exact (mul_le_of_le_one_left (norm_nonneg _) (cth_le k v)).trans (Lf_bd k0 H v)
  LinearMap.mkContinuous
    { toFun := fun H => .ofNormedAddCommGroup (fun v => cth k v * (2 * k * Lf k H v))
        ((cth_cont k).mul (continuous_const.mul (Lf_cont k0 H))) (2 * ‖H‖) (bd H)
      map_add' := fun F G => by
        ext v
        have := integral_add (Lf_int k0 F.continuous F.norm_coe_le_norm (g := fun r => v - r) (by fun_prop) 0)
          (Lf_int k0 G.continuous G.norm_coe_le_norm (g := fun r => v - r) (by fun_prop) 0)
        show cth k v * (2 * k * Lf k ⇑(F + G) v) = cth k v * (2 * k * Lf k F v) + cth k v * (2 * k * Lf k G v)
        rw [← mul_add, ← mul_add, Lf, Lf, Lf, ← this]
        simp only [BoundedContinuousFunction.coe_add, Pi.add_apply, mul_add, id]
      map_smul' := fun c F => by
        ext v
        show cth k v * (2 * k * Lf k ⇑(c • F) v) = c * (cth k v * (2 * k * Lf k F v))
        have : Lf k ⇑(c • F) v = c * Lf k F v := by
          unfold Lf
          rw [← integral_const_mul]
          congr 1; funext r; simp only [BoundedContinuousFunction.coe_smul, smul_eq_mul]; ring
        rw [this]; ring }
    2 fun H => (BoundedContinuousFunction.norm_le (by positivity)).2 (bd H)

lemma adq_pos {q : ℝ × ℝ} (h : Adq q) : 0 < 1 - (q.1 + q.2) := sub_pos.2 h.2.2

/-- the starting operator is an isomorphism: `Y cosh` has derivative `L cosh` when `H - D H = L` -/
lemma cn_T0 {q : ℝ × ℝ} (h : Adq q) :
    Function.Bijective ((ContinuousLinearMap.id ℝ (ℝ →ᵇ ℝ) - cD _ (adq_pos h)).prod (cell q h)) := by
  have k0 := adq_pos h
  set k := 1 - (q.1 + q.2)
  have ch0 : ∀ v, 0 < cosh (k * v) := fun v => cosh_pos _
  have dc : ∀ v, HasDerivAt (fun v => cosh (k * v)) (sinh (k * v) * k) v := fun v => by
    simpa using ((hasDerivAt_id v).const_mul k).cosh
  have ds : ∀ v, HasDerivAt (fun v => sinh (k * v)) (cosh (k * v) * k) v := fun v => by
    simpa using ((hasDerivAt_id v).const_mul k).sinh
  have build : ∀ (L : ℝ →ᵇ ℝ) (c : ℝ), ∃ H : ℝ →ᵇ ℝ, H - cD k k0 H = L ∧
      ∀ v, H v = L v + cth k v * (2 * k * ((c + ∫ w in (0:ℝ)..v, cosh (k * w) * L w) / cosh (k * v))) := by
    intro L c
    have cc : Continuous fun w => cosh (k * w) * L w := (show Continuous fun w => cosh (k * w) by fun_prop).mul L.continuous
    set I : ℝ → ℝ := fun v => ∫ w in (0:ℝ)..v, cosh (k * w) * L w with hI
    have dI : ∀ v, HasDerivAt I (cosh (k * v) * L v) v := fun v =>
      intervalIntegral.integral_hasDerivAt_right (cc.intervalIntegrable _ _) (cc.stronglyMeasurableAtFilter _ _) cc.continuousAt
    have bI : ∀ v, |I v| ≤ ‖L‖ / k * cosh (k * v) := fun v => by
      have cs : Continuous fun w => cosh (k * w) * ‖L‖ := by fun_prop
      rw [← Real.norm_eq_abs]
      simp only [hI]
      refine (intervalIntegral.norm_integral_le_abs_of_norm_le (g := fun w => cosh (k * w) * ‖L‖) (ae_of_all _ fun w => ?_)
        (cs.intervalIntegrable _ _)).trans ?_
      · rw [norm_mul, Real.norm_of_nonneg (ch0 w).le]; exact mul_le_mul_of_nonneg_left (L.norm_coe_le_norm w) (ch0 w).le
      · rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun w => sinh (k * w) * (‖L‖ / k))
          (fun w _ => ((ds w).mul_const _).congr_deriv (by field_simp)) (cs.intervalIntegrable _ _), mul_zero, sinh_zero, zero_mul, sub_zero,
          abs_mul, abs_of_nonneg (by positivity : 0 ≤ ‖L‖ / k), mul_comm]
        refine mul_le_mul_of_nonneg_left (abs_le.2 ⟨?_, (sinh_lt_cosh _).le⟩) (by positivity)
        have := sinh_lt_cosh (-(k * v))
        rw [sinh_neg, cosh_neg] at this; linarith
    set Y : ℝ → ℝ := fun v => (c + I v) / cosh (k * v) with hY
    have bY : ∀ v, |Y v| ≤ |c| + ‖L‖ / k := fun v => by
      rw [hY, abs_div, abs_of_pos (ch0 v), div_le_iff₀ (ch0 v), add_mul]
      exact (abs_add_le _ _).trans (add_le_add (le_mul_of_one_le_right (abs_nonneg _) (one_le_cosh _)) (bI v))
    have cY : Continuous Y := (continuous_const.add (continuous_iff_continuousAt.2 fun v => (dI v).continuousAt)).div
      (by fun_prop) fun v => (ch0 v).ne'
    set H : ℝ →ᵇ ℝ := .ofNormedAddCommGroup (fun v => L v + cth k v * (2 * k * Y v))
      (L.continuous.add ((cth_cont k).mul (continuous_const.mul cY))) (‖L‖ + 2 * k * (|c| + ‖L‖ / k)) (fun v => by
        refine (norm_add_le _ _).trans (add_le_add (L.norm_coe_le_norm v) ?_)
        rw [norm_mul, Real.norm_of_nonneg (cth_pos k v).le]
        refine (mul_le_of_le_one_left (norm_nonneg _) (cth_le k v)).trans ?_
        rw [Real.norm_eq_abs, abs_mul, abs_of_pos (by positivity : 0 < 2 * k)]
        exact mul_le_mul_of_nonneg_left (bY v) (by positivity)) with hH
    have Hv : ∀ v, H v = L v + cth k v * (2 * k * Y v) := fun _ => rfl
    have U := Lf_unique k0 H bY fun v => ((((dI v).const_add c).div (dc v) (ch0 v).ne')).congr_deriv (by
      rw [Hv]
      have e := cth_cosh k v
      have n := (ch0 v).ne'
      have y : c + I v = Y v * cosh (k * v) := (div_mul_cancel₀ _ n).symm
      rw [y, div_eq_iff (pow_ne_zero 2 n)]
      linear_combination (-(k * Y v * cosh (k * v))) * e)
    refine ⟨H, ?_, Hv⟩
    ext v
    show H v - cth k v * (2 * k * Lf k H v) = L v
    rw [U, Hv]; ring
  obtain ⟨E, hE, Ev⟩ := build 0 1
  have Ev' : ∀ v, E v = cth k v * (2 * k * (1 / cosh (k * v))) := fun v => by rw [Ev]; simp
  have Ep : ∀ v, 0 < E v := fun v => by
    rw [Ev']; exact mul_pos (cth_pos k v) (mul_pos (by positivity) (div_pos one_pos (ch0 v)))
  have lE : cell q h E ≠ 0 := fun z => by
    have n : ∀ᵐ x ∂volume.restrict (Ioi (0:ℝ)), 0 ≤ cm (q.1 + q.2) x * E (log x) :=
      ae_restrict_of_forall_mem measurableSet_Ioi fun x x0 => mul_nonneg (cm_nn x0) (Ep _).le
    have a := (integral_eq_zero_iff_of_nonneg_ae n (cell_int h E)).1 z
    have : (ae (volume.restrict (Ioi (0:ℝ)))).NeBot := ae_restrict_neBot.2 (by simp)
    obtain ⟨x, hx, x0 : 0 < x⟩ := (a.and (ae_restrict_mem measurableSet_Ioi)).exists
    exact (mul_pos (show 0 < cm (q.1 + q.2) x by unfold cm; positivity) (Ep _)).ne' hx
  constructor
  · refine (injective_iff_map_eq_zero _).2 fun H z => ?_
    obtain ⟨z1, z2⟩ := Prod.ext_iff.1 z
    have Hv : ∀ v, H v = cth k v * (2 * k * Lf k H v) := fun v => DFunLike.congr_fun (sub_eq_zero.1 z1) v
    have d : ∀ v, HasDerivAt (fun v => Lf k H v * cosh (k * v)) 0 v := fun v =>
      ((Lf_deriv k0 H v).mul (dc v)).congr_deriv (by
        have e := cth_cosh k v
        have := Hv v
        linear_combination cosh (k * v) * this + (k * Lf k H v) * e)
    have c := fun v => is_const_of_deriv_eq_zero (fun x => (d x).differentiableAt) (fun x => (d x).deriv) v 0
    have e : H = Lf k H 0 • E := by
      ext v
      show H v = Lf k H 0 * E v
      have := c v
      simp only [mul_zero, cosh_zero, mul_one] at this
      have n := (ch0 v).ne'
      rw [Hv, Ev', ← this]; field_simp
    have z2 : cell q h H = 0 := z2
    rw [e, map_smul, smul_eq_mul] at z2
    rw [e, (mul_eq_zero.1 z2).resolve_right lE, zero_smul]
  · rintro ⟨L, m⟩
    obtain ⟨H, hH, _⟩ := build L 0
    refine ⟨H + ((m - cell q h H) / cell q h E) • E, Prod.ext ?_ ?_⟩
    · show (H + _ • E) - cD k k0 (H + _ • E) = L
      ext v
      have a := DFunLike.congr_fun hE v
      have b := DFunLike.congr_fun hH v
      rw [map_add, map_smul]
      simp only [BoundedContinuousFunction.coe_sub, BoundedContinuousFunction.coe_add, BoundedContinuousFunction.coe_smul,
        BoundedContinuousFunction.coe_zero, ContinuousLinearMap.sub_apply, ContinuousLinearMap.id_apply, Pi.sub_apply,
        Pi.add_apply, Pi.zero_apply, smul_eq_mul] at a b ⊢
      linear_combination b + ((m - cell q h H) / cell q h E) * a
    · show cell q h (H + _ • E) = m
      rw [map_add, map_smul, smul_eq_mul, div_mul_cancel₀ _ lE]; ring

/-! ### the segment of operators -/
def cHs (q : ℝ × ℝ) (h : Adq q) (G : ℝ →ᵇ ℝ) (s : ℝ) : (ℝ →ᵇ ℝ) →L[ℝ] (ℝ →ᵇ ℝ) :=
  (1 - s) • cD _ (adq_pos h) + s • (cBl q h G + (cBl q h).flip G)

lemma cHs_apply (q : ℝ × ℝ) (h : Adq q) (G : ℝ →ᵇ ℝ) (s : ℝ) (H : ℝ →ᵇ ℝ) (v : ℝ) :
    cHs q h G s H v = (1 - s) * (cth (1 - (q.1 + q.2)) v * (2 * (1 - (q.1 + q.2)) * Lf (1 - (q.1 + q.2)) H v)) +
      s * (cJ (Lwt q) G H v + cJ (Lwt q) H G v) := rfl

/-- limits of almost fixed points, in coordinates in which the two weights converge -/
lemma cn_core {q : ℝ × ℝ} (h : Adq q) (G : ℝ →ᵇ ℝ) {H : ℕ → ℝ →ᵇ ℝ} (bH : ∀ n, ‖H n‖ ≤ 1) {S : ℕ → ℝ} {s0 : ℝ} (tS : Tendsto S atTop (𝓝 s0))
    {e : ℕ → ℝ} (te : Tendsto e atTop (𝓝 0)) (eq : ∀ n v, |H n v - cHs q h G (S n) (H n) v| ≤ e n) {V : ℕ → ℝ} {Θ Ω : ℝ → ℝ}
    (cΘ : Continuous Θ) (cΩ : Continuous Ω) (tΘ : ∀ (x : ℕ → ℝ) (x0 : ℝ) (τ : ℕ → ℕ), StrictMono τ → Tendsto x atTop (𝓝 x0) →
      Tendsto (fun n => cth (1 - (q.1 + q.2)) (V (τ n) + x n)) atTop (𝓝 (Θ x0)) ∧ Tendsto (fun n => cw (V (τ n) + x n)) atTop (𝓝 (Ω x0))) :
    ∃ (τ : ℕ → ℕ) (F : ℝ → ℝ), StrictMono τ ∧ Continuous F ∧ ∀ (x : ℕ → ℝ) (x0 : ℝ), Tendsto x atTop (𝓝 x0) →
      Tendsto (fun n => H (τ n) (V (τ n) + x n)) atTop (𝓝 (F x0)) := by
  have k0 := adq_pos h
  set k := 1 - (q.1 + q.2)
  set A := ∫ p in LS, |Lwt q p| with hA
  have A0 : 0 ≤ A := integral_nonneg fun _ => abs_nonneg _
  have bJ : ∀ F L : ℝ →ᵇ ℝ, ‖F‖ ≤ 1 + ‖G‖ → ‖L‖ ≤ 1 + ‖G‖ → ∀ v, |cJ (Lwt q) F L v / cw v| ≤ A * (1 + ‖G‖) * (1 + ‖G‖) := fun F L hF hL v => by
    rw [abs_div, abs_of_pos (cw_pos v)]
    refine (div_le_self (abs_nonneg _) (cw_ge v)).trans ((cJ_le' (Lwt_int h) F L v).trans ?_)
    gcongr
  have g1 : ‖G‖ ≤ 1 + ‖G‖ := by linarith
  have h1 : ∀ n, ‖H n‖ ≤ 1 + ‖G‖ := fun n => (bH n).trans (by linarith [norm_nonneg G])
  set g : ℕ → ℝ → (ℝ × ℝ) × ℝ := fun n x => ((cJ (Lwt q) G (H n) (V n + x) / cw (V n + x), cJ (Lwt q) (H n) G (V n + x) / cw (V n + x)),
    2 * k * Lf k (H n) (V n + x)) with hg
  set B := A * (1 + ‖G‖) * (1 + ‖G‖) with hB
  obtain ⟨τ, F, τm, cF, tF⟩ := arz_seq (g := g) (S := (Icc (-B) B ×ˢ Icc (-B) B) ×ˢ Icc (-(2 * 1 : ℝ)) (2 * 1))
    ((isCompact_Icc.prod isCompact_Icc).prod isCompact_Icc)
    (fun n x => ⟨⟨abs_le.1 (bJ _ _ g1 (h1 n) _), abs_le.1 (bJ _ _ (h1 n) g1 _)⟩,
      abs_le.1 ((Lf_bd k0 (H n) _).trans (mul_le_mul_of_nonneg_left (bH n) zero_le_two))⟩) (fun ε ε0 => by
      obtain ⟨d, d0, hd⟩ := cJ_mod h (M := 1 + ‖G‖) (by positivity) ε0
      refine ⟨min d (ε / (4 * k)), lt_min d0 (by positivity), fun n x y D => ?_⟩
      have D' : dist (V n + x) (V n + y) < min d (ε / (4 * k)) := by rwa [dist_add_left]
      refine max_lt (max_lt (hd _ _ g1 (h1 n) _ _ (D'.trans_le (min_le_left _ _))) (hd _ _ (h1 n) g1 _ _ (D'.trans_le (min_le_left _ _)))) ?_
      have L := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (s := univ) (C := 2) (fun x _ => (Lf_deriv k0 (H n) x).hasDerivWithinAt)
        (fun x _ => by
          have a := (BoundedContinuousFunction.norm_coe_le_norm (H n) x).trans (bH n)
          have b := (Lf_bd k0 (H n) x).trans (mul_le_mul_of_nonneg_left (bH n) zero_le_two)
          rw [Real.norm_eq_abs, abs_le] at *
          constructor <;> linarith [a.1, a.2, b.1, b.2]) convex_univ (mem_univ (V n + y)) (mem_univ (V n + x))
      have D2 := D'.trans_le (min_le_right _ _)
      rw [lt_div_iff₀ (by positivity), Real.dist_eq] at D2
      rw [Real.norm_eq_abs, Real.norm_eq_abs] at L
      show dist (2 * k * _) (2 * k * _) < ε
      rw [Real.dist_eq, ← mul_sub, abs_mul, abs_of_pos (by positivity)]
      nlinarith)
  refine ⟨τ, fun x => (1 - s0) * (Θ x * (F x).2) + s0 * (Ω x * ((F x).1.1 + (F x).1.2)), τm, by fun_prop, fun x x0 tx => ?_⟩
  obtain ⟨a, b⟩ := tΘ x x0 τ τm tx
  have f := tF x x0 tx
  have f1 := (continuous_fst.tendsto _).comp f
  have f11 := (continuous_fst.tendsto _).comp f1
  have f12 := (continuous_snd.tendsto _).comp f1
  have f2 := (continuous_snd.tendsto _).comp f
  have t := tS.comp τm.tendsto_atTop
  have main := ((t.const_sub 1).mul (a.mul f2)).add (t.mul (b.mul (f11.add f12)))
  have small : Tendsto (fun n => H (τ n) (V (τ n) + x n) - cHs q h G (S (τ n)) (H (τ n)) (V (τ n) + x n)) atTop (𝓝 0) :=
    squeeze_zero_norm (fun n => eq _ _) (te.comp τm.tendsto_atTop)
  have := small.add main
  rw [zero_add] at this
  refine this.congr fun n => ?_
  have c := (cw_pos (V (τ n) + x n)).ne'
  simp only [Function.comp, hg, cHs_apply]
  field_simp
  ring

/-- `G → Lc` at small sizes -/
lemma Csol.lim {q : ℝ × ℝ} {h : Adq q} {G : ℝ →ᵇ ℝ} (s : Csol q h G) : Tendsto G atBot (𝓝 (Lc q)) := by
  have hA : ∀ r ∈ ({q} : Set (ℝ × ℝ)), Adq r := fun r hr => mem_singleton_iff.1 hr ▸ h
  obtain ⟨C, δ, V, M, δ0, R⟩ := cn_reps isCompact_singleton hA
  obtain ⟨f, r⟩ := R q rfl h G s
  have t : Tendsto (fun v => Lc q * f v) atBot (𝓝 (Lc q)) := Metric.tendsto_nhds.2 fun ε ε0 => by
    obtain ⟨T, hT⟩ := left_key isCompact_singleton hA (V := V) (C := C) δ0 ε0
    exact (eventually_le_atBot T).mono fun v hv => hT q rfl f r.lip r.bd r.low r.eq v hv
  have := cw_bot.mul t
  rw [one_mul] at this
  exact this.congr fun v => (r.rep v).symm

def cTs (q : ℝ × ℝ) (h : Adq q) (G : ℝ →ᵇ ℝ) (s : unitInterval) : (ℝ →ᵇ ℝ) →L[ℝ] (ℝ →ᵇ ℝ) × ℝ :=
  (ContinuousLinearMap.id ℝ (ℝ →ᵇ ℝ) - cHs q h G s).prod (cell q h)

/-- almost fixed points vanishing at more and more rationals do not exist -/
lemma cn_none {q : ℝ × ℝ} {h : Adq q} {G : ℝ →ᵇ ℝ} (s : Csol q h G) {H : ℕ → ℝ →ᵇ ℝ} (nH : ∀ n, ‖H n‖ = 1)
    (zs : ∀ r : ℚ, ∀ᶠ n in atTop, H n r = 0) {S : ℕ → ℝ} (S1 : ∀ n, S n ∈ Icc (0:ℝ) 1) {s0 : ℝ} (tS : Tendsto S atTop (𝓝 s0))
    {e : ℕ → ℝ} (te : Tendsto e atTop (𝓝 0)) (eq : ∀ n v, |H n v - cHs q h G (S n) (H n) v| ≤ e n) {V : ℕ → ℝ}
    (hV : ∀ n, 1 / 2 < |H n (V n)|) : ¬ (Tendsto V atTop atBot ∨ Tendsto V atTop atTop ∨ ∃ v, Tendsto V atTop (𝓝 v)) := by
  have k0 := adq_pos h
  have bd : ∀ n v, |H n v| ≤ 1 := fun n v => ((H n).norm_coe_le_norm v).trans_eq (nH n)
  have half : ∀ {τ : ℕ → ℕ} {F : ℝ → ℝ}, (∀ (x : ℕ → ℝ) (x0 : ℝ), Tendsto x atTop (𝓝 x0) →
      Tendsto (fun n => H (τ n) (V (τ n) + x n)) atTop (𝓝 (F x0))) → F 0 ≠ 0 := fun {τ F} tF z => by
    have := ge_of_tendsto' (tF (fun _ => 0) 0 tendsto_const_nhds).abs fun n => by rw [add_zero]; exact (hV (τ n)).le
    rw [z, abs_zero] at this; norm_num at this
  rintro (t | t | ⟨v, t⟩)
  · have w : ∀ (x : ℕ → ℝ) (x0 : ℝ) (τ : ℕ → ℕ), StrictMono τ → Tendsto x atTop (𝓝 x0) → Tendsto (fun n => V (τ n) + x n) atTop atBot :=
      fun x x0 τ τm tx => (t.comp τm.tendsto_atTop).atBot_add tx
    have th : Tendsto (cth (1 - (q.1 + q.2))) atBot (𝓝 1) := by
      have := ((tendsto_exp_atBot.comp ((tendsto_id.const_mul_atBot k0).const_mul_atBot two_pos)).const_add 1).inv₀ (by norm_num)
      rwa [add_zero, inv_one] at this
    obtain ⟨τ, F, τm, cF, tF⟩ := cn_core h G (fun n => (nH n).le) tS te eq (Θ := fun _ => 1) (Ω := fun _ => 1) continuous_const continuous_const
      fun x x0 τ τm tx => ⟨th.comp (w x x0 τ τm tx), cw_bot.comp (w x x0 τ τm tx)⟩
    have p := fun x => tF (fun _ => x) x tendsto_const_nhds
    have bF : ∀ x, |F x| ≤ 1 := fun x => le_of_tendsto' (p x).abs fun n => bd _ _
    have s01 : s0 ∈ Icc (0:ℝ) 1 := isClosed_Icc.mem_of_tendsto tS (Eventually.of_forall S1)
    refine half tF (rigid h s01.1 s01.2 cF bF (fun x => ?_) 0)
    have tw := w (fun _ => x) x τ τm tendsto_const_nhds
    have l1 : Tendsto (fun n => Lf (1 - (q.1 + q.2)) (H (τ n)) (V (τ n) + x)) atTop (𝓝 (Lf (1 - (q.1 + q.2)) F x)) := by
      have ib := exp_neg_integrableOn_Ioi 0 k0
      simp only [neg_mul] at ib
      refine tendsto_integral_of_dominated_convergence _ (fun n => (Lf_int k0 (H (τ n)).continuous (bd _)
        (g := fun r => V (τ n) + x - r) (by fun_prop) 0).aestronglyMeasurable) ib (fun n => ae_of_all _ fun r => ?_) (ae_of_all _ fun r => ?_)
      · rw [norm_mul, Real.norm_of_nonneg (exp_pos _).le]; exact mul_le_of_le_one_right (exp_pos _).le (bd _ _)
      · simpa only [add_sub_assoc] using (p (x - r)).const_mul _
    have gl : ∀ y, Tendsto (fun n => G (V (τ n) + x + y)) atTop (𝓝 (Lc q)) := fun y => s.lim.comp (tendsto_atBot_add_const_right _ _ tw)
    have hl : ∀ y, Tendsto (fun n => H (τ n) (V (τ n) + x + y)) atTop (𝓝 (F (x + y))) := fun y => by simpa only [add_assoc] using p (x + y)
    have a := cJ_lim (Lwt_int h) (F := fun _ => G) (fun _ => le_rfl) (fun n => (nH (τ n)).le) tw (fun p => gl _) fun p => hl (log p.2)
    have b := cJ_lim (Lwt_int h) (L := fun _ => G) (fun n => (nH (τ n)).le) (fun _ => le_rfl) tw (fun p => hl (log p.1)) fun p => gl _
    have t' := tS.comp τm.tendsto_atTop
    have main := ((t'.const_sub 1).mul ((th.comp tw).mul (l1.const_mul (2 * (1 - (q.1 + q.2)))))).add (t'.mul (a.add b))
    have small : Tendsto (fun n => H (τ n) (V (τ n) + x) - cHs q h G (S (τ n)) (H (τ n)) (V (τ n) + x)) atTop (𝓝 0) :=
      squeeze_zero_norm (fun n => eq _ _) (te.comp τm.tendsto_atTop)
    rw [one_mul] at main
    exact tendsto_nhds_unique (p x) (by simpa only [zero_add] using (small.add main).congr fun n => sub_add_cancel _ _)
  · obtain ⟨R, hR⟩ := cJ_far isCompact_singleton (fun r hr => mem_singleton_iff.1 hr ▸ h) (show 0 < 1 / (16 * (‖G‖ + 1)) by positivity)
    have th : Tendsto (fun n => cth (1 - (q.1 + q.2)) (V n)) atTop (𝓝 0) :=
      (tendsto_atTop_add_const_left _ _ (tendsto_exp_atTop.comp ((t.const_mul_atTop k0).const_mul_atTop two_pos))).inv_tendsto_atTop
    obtain ⟨n, ⟨h1, h2⟩, h3⟩ := ((te.eventually (Iio_mem_nhds (show (0:ℝ) < 1 / 8 by norm_num))).and
      (th.eventually (Iio_mem_nhds (show (0:ℝ) < 1 / 16 by norm_num)))).and (t.eventually_ge_atTop R) |>.exists
    have a := hR q rfl _ h3 G (H n)
    have b := hR q rfl _ h3 (H n) G
    rw [nH] at a b
    have c : 1 / (16 * (‖G‖ + 1)) * ‖G‖ ≤ 1 / 16 := by
      rw [one_div_mul_eq_div, div_le_iff₀ (by positivity)]; linarith
    have u : |cJ (Lwt q) G (H n) (V n) + cJ (Lwt q) (H n) G (V n)| ≤ 1 / 8 := (abs_add_le _ _).trans (by linarith)
    have d : |cth (1 - (q.1 + q.2)) (V n) * (2 * (1 - (q.1 + q.2)) * Lf (1 - (q.1 + q.2)) (H n) (V n))| ≤ 1 / 8 := by
      have := Lf_bd k0 (H n) (V n)
      rw [nH] at this
      rw [abs_mul, abs_of_pos (cth_pos _ _)]
      exact (mul_le_mul (le_of_lt h2) this (abs_nonneg _) (by norm_num)).trans_eq (by norm_num)
    have E := eq n (V n)
    have := hV n
    rw [cHs_apply] at E
    obtain ⟨S0, S1⟩ := S1 n
    have m : |(1 - S n) * (cth (1 - (q.1 + q.2)) (V n) * (2 * (1 - (q.1 + q.2)) * Lf (1 - (q.1 + q.2)) (H n) (V n))) +
        S n * (cJ (Lwt q) G (H n) (V n) + cJ (Lwt q) (H n) G (V n))| ≤ 1 / 8 := by
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul (1 - S n), abs_mul (S n), abs_of_nonneg S0, abs_of_nonneg (sub_nonneg.2 S1)]
      have := mul_le_mul_of_nonneg_left d (sub_nonneg.2 S1)
      have := mul_le_mul_of_nonneg_left u S0
      linarith
    have := abs_sub_abs_le_abs_sub (H n (V n)) ((1 - S n) * (cth (1 - (q.1 + q.2)) (V n) * (2 * (1 - (q.1 + q.2)) *
      Lf (1 - (q.1 + q.2)) (H n) (V n))) + S n * (cJ (Lwt q) G (H n) (V n) + cJ (Lwt q) (H n) G (V n)))
    have h1 : e n < 1 / 8 := h1
    linarith
  · have w : ∀ (x : ℕ → ℝ) (x0 : ℝ) (τ : ℕ → ℕ), StrictMono τ → Tendsto x atTop (𝓝 x0) → Tendsto (fun n => V (τ n) + x n) atTop (𝓝 (v + x0)) :=
      fun x x0 τ τm tx => (t.comp τm.tendsto_atTop).add tx
    have sh : Continuous fun x : ℝ => v + x := continuous_const.add continuous_id
    obtain ⟨τ, F, τm, cF, tF⟩ := cn_core h G (fun n => (nH n).le) tS te eq ((cth_cont _).comp sh) (cw_cont.comp sh)
      fun x x0 τ τm tx => ⟨((cth_cont _).tendsto _).comp (w x x0 τ τm tx), (cw_cont.tendsto _).comp (w x x0 τ τm tx)⟩
    have rat : ∀ r : ℚ, F (r - v) = 0 := fun r => by
      have a := tF (fun n => r - V (τ n)) (r - v) ((t.comp τm.tendsto_atTop).const_sub _)
      refine tendsto_nhds_unique a (tendsto_const_nhds.congr' ?_)
      filter_upwards [τm.tendsto_atTop.eventually (zs r)] with n hn
      rw [add_sub_cancel, hn]
    have := Continuous.ext_on Rat.denseRange_cast (cF.comp (continuous_id.sub continuous_const)) (continuous_const (y := (0:ℝ)))
      (f := F ∘ fun x => x - v) (by rintro _ ⟨r, rfl⟩; exact rat r)
    have z := congrFun this v
    rw [Function.comp, sub_self] at z
    exact half tF z

/-- the segment is bounded below on a subspace of finite codimension -/
lemma cn_lower {q : ℝ × ℝ} {h : Adq q} {G : ℝ →ᵇ ℝ} (s : Csol q h G) : ∃ (N : ℕ) (δ : ℝ), 0 < δ ∧ ∀ (t : unitInterval) (H : ℝ →ᵇ ℝ),
    (∀ i < N, H (Denumerable.ofNat ℚ i : ℚ) = 0) → δ * ‖H‖ ≤ ‖cTs q h G t H‖ := by
  by_contra c
  push Not at c
  have pick : ∀ n : ℕ, ∃ (t : unitInterval) (H : ℝ →ᵇ ℝ), (∀ i < n, H (Denumerable.ofNat ℚ i : ℚ) = 0) ∧ ‖H‖ = 1 ∧
      ‖cTs q h G t H‖ < 1 / ((n:ℝ) + 1) := fun n => by
    obtain ⟨t, H, z, lt⟩ := c n (1 / ((n:ℝ) + 1)) (by positivity)
    have H0 : 0 < ‖H‖ := (norm_nonneg H).lt_of_ne fun e => by
      rw [← e, mul_zero] at lt; exact absurd lt (norm_nonneg _).not_gt
    refine ⟨t, ‖H‖⁻¹ • H, fun i hi => ?_, ?_, ?_⟩
    · show ‖H‖⁻¹ * H _ = 0
      rw [z i hi, mul_zero]
    · rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ H0.ne']
    · rw [map_smul, norm_smul, norm_inv, norm_norm, inv_mul_lt_iff₀ H0, mul_comm]; exact lt
  choose T H zs n1 small using pick
  obtain ⟨t0, ρ, ρm, tt⟩ := CompactSpace.tendsto_subseq T
  obtain ⟨σ, V, σm, hV, alt⟩ := esc (H := fun n => H (ρ n)) (ε := 1 / 2) (by norm_num) fun n => by rw [n1]; norm_num
  have m := (ρm.comp σm).tendsto_atTop
  refine cn_none s (H := fun n => H (ρ (σ n))) (fun n => n1 _) (fun r => ?_) (S := fun n => (T (ρ (σ n)) : ℝ)) (fun n => (T _).2)
    ((continuous_subtype_val.tendsto _).comp (tt.comp σm.tendsto_atTop)) (e := fun n => 1 / ((ρ (σ n) : ℝ) + 1))
    ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp m) (fun n v => ?_) hV alt
  · filter_upwards [m.eventually_gt_atTop (@Encodable.encode ℚ Denumerable.toEncodable r)] with n hn
    have := zs _ _ hn
    rwa [Denumerable.ofNat_encode] at this
  · exact (BoundedContinuousFunction.norm_coe_le_norm (H (ρ (σ n)) - cHs q h G _ (H (ρ (σ n)))) v).trans
      ((norm_fst_le (cTs q h G _ (H (ρ (σ n))))).trans (small _).le)

/-- the derivative at every solution is an isomorphism -/
lemma cn_bij {q : ℝ × ℝ} {h : Adq q} (inj : InjAt q.1 q.2) {G : ℝ →ᵇ ℝ} (s : Csol q h G) :
    Function.Bijective (cT (cBl q h) (cell q h) G) := by
  obtain ⟨N, δ, δ0, low⟩ := cn_lower s
  set ev : (ℝ →ᵇ ℝ) →L[ℝ] (Fin N → ℝ) := ContinuousLinearMap.pi fun i =>
    BoundedContinuousFunction.evalCLM ℝ ((Denumerable.ofNat ℚ i : ℚ) : ℝ)
  have : Module.Finite ℝ ((ℝ →ᵇ ℝ) ⧸ LinearMap.ker ev.toLinearMap) := Module.Finite.equiv ev.toLinearMap.quotKerEquivRange.symm
  have T0 : cTs q h G 0 = (ContinuousLinearMap.id ℝ (ℝ →ᵇ ℝ) - cD _ (adq_pos h)).prod (cell q h) := by simp [cTs, cHs]
  have T1 : cTs q h G 1 = cT (cBl q h) (cell q h) G := by simp [cTs, cHs, cT]
  have e : ∀ (t : unitInterval) (H : ℝ →ᵇ ℝ), cTs q h G t H = cTs q h G 0 H + (t:ℝ) • (cTs q h G 1 H - cTs q h G 0 H) := by
    intro t H
    refine Prod.ext ?_ ?_
    · simp only [cTs, cHs, ContinuousLinearMap.prod_apply, ContinuousLinearMap.sub_apply, ContinuousLinearMap.add_apply,
        ContinuousLinearMap.smul_apply, ContinuousLinearMap.id_apply, Prod.fst_add, Prod.smul_fst, Prod.fst_sub,
        Set.Icc.coe_zero, Set.Icc.coe_one]
      module
    · simp [cTs]
  have c : Continuous (cTs q h G) := by
    have L : LipschitzWith ‖cTs q h G 1 - cTs q h G 0‖₊ (cTs q h G) := LipschitzWith.of_dist_le_mul fun t t' => by
      have d : cTs q h G t - cTs q h G t' = ((t:ℝ) - t') • (cTs q h G 1 - cTs q h G 0) :=
        ContinuousLinearMap.ext fun H => by
          simp only [ContinuousLinearMap.sub_apply, ContinuousLinearMap.smul_apply]
          rw [e t H, e t' H]
          module
      rw [dist_eq_norm, d]
      refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun H => ?_
      rw [ContinuousLinearMap.smul_apply, norm_smul, coe_nnnorm, Subtype.dist_eq, Real.dist_eq, Real.norm_eq_abs,
        mul_comm ‖cTs q h G 1 - cTs q h G 0‖, mul_assoc]
      exact mul_le_mul_of_nonneg_left (ContinuousLinearMap.le_opNorm _ _) (abs_nonneg _)
    exact L.continuous
  rw [← T1]
  refine cont_method c (ContinuousLinearMap.isClosed_ker ev) δ0 (fun t H hH => low t H fun i hi => ?_) (by rw [T0]; exact cn_T0 h)
    (by rw [T1]; exact cn_inj inj s)
  exact congrFun (LinearMap.mem_ker.1 hH) ⟨i, hi⟩

end
end Smol1
