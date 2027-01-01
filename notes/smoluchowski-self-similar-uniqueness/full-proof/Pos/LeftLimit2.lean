import Pos.LeftLimit4
import Pos.inf1_Cpt
import Pos.Input2
import Pos.EnvBound
/-! CONTINUATION-SHORT 1: the continuous representative of a profile in log size and its uniform bounds. -/
open MeasureTheory Set Filter Topology Real Bio.smoluchowski_self_similar_uniqueness
open scoped ENNReal
namespace Smol1
noncomputable section

/-- the bilinear form of `B` -/
def LB2 (q : ℝ × ℝ) (f k : ℝ → ℝ) (v : ℝ) : ℝ :=
  ∫ p in LS, Lwt q p * (f (v + log p.1) * k (v + log p.2))

theorem ll_int {δ : ℝ} {q : ℝ × ℝ} (δ0 : 0 < δ) (h1 : δ ≤ q.2) (h2 : q.2 ≤ q.1) (h3 : q.1 + q.2 ≤ 1 - δ) :
    IntegrableOn (Lwt q) LS := by
  refine Integrable.mono' (Lmaj_int (l := δ) (u := 1 - δ) δ0 (by linarith) (by linarith))
    (by unfold Lwt; fun_prop : Measurable (Lwt q)).aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem LS_meas] with p hp
  rw [Real.norm_of_nonneg (Lwt_nn hp)]
  exact Lwt_le (by linarith) (by linarith) h1 (by linarith) hp

theorem ll_int2 {q : ℝ × ℝ} (W : IntegrableOn (Lwt q) LS) {f k : ℝ → ℝ} (mf : Measurable f) (mk : Measurable k)
    {A B : ℝ} (bf : ∀ x, |f x| ≤ A) (bk : ∀ x, |k x| ≤ B) (v : ℝ) :
    IntegrableOn (fun p => Lwt q p * (f (v + log p.1) * k (v + log p.2))) LS := by
  have A0 : 0 ≤ A := (abs_nonneg _).trans (bf 0)
  have m : Measurable fun p : ℝ × ℝ => f (v + log p.1) * k (v + log p.2) :=
    (mf.comp ((measurable_log.comp measurable_fst).const_add v)).mul
      (mk.comp ((measurable_log.comp measurable_snd).const_add v))
  refine Integrable.mul_bdd (c := A * B) W m.aestronglyMeasurable (ae_of_all _ fun p => ?_)
  rw [Real.norm_eq_abs, abs_mul]
  exact mul_le_mul (bf _) (bk _) (abs_nonneg _) A0

/-- the translated support -/
def LD (μ : ℝ) : Set (ℝ × ℝ) := {p | 0 < p.1 ∧ p.1 < μ ∧ μ - p.1 < p.2}

theorem ll_LD_meas (μ : ℝ) : MeasurableSet (LD μ) :=
  (measurableSet_lt measurable_const measurable_fst).inter
    ((measurableSet_lt measurable_fst measurable_const).inter
      (measurableSet_lt (measurable_const.sub measurable_fst) measurable_snd))

theorem ll_mem {μ : ℝ} (μ0 : 0 < μ) (p : ℝ × ℝ) : μ • p ∈ LD μ ↔ p ∈ LS := by
  have e : μ - μ * p.1 = μ * (1 - p.1) := by ring
  simp only [LD, LS, mem_ofPred_eq, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
  rw [mul_pos_iff_of_pos_left μ0, mul_lt_iff_lt_one_right μ0, e, mul_lt_mul_iff_right₀ μ0]

theorem ll_hom {q p : ℝ × ℝ} {μ : ℝ} (μ0 : 0 < μ) (p1 : 0 < p.1) (p2 : 0 < p.2) :
    Lwt q (μ • p) = μ ^ (-1 - q.1 - q.2) * Lwt q p := by
  simp only [Lwt, Prod.smul_fst, Prod.smul_snd, smul_eq_mul, mul_rpow μ0.le p1.le, mul_rpow μ0.le p2.le]
  have e1 : μ ^ (-q.1) * μ ^ (-1 - q.2) = μ ^ (-1 - q.1 - q.2) := by rw [← rpow_add μ0]; ring_nf
  have e2 : μ ^ (-q.2) * μ ^ (-1 - q.1) = μ ^ (-1 - q.1 - q.2) := by rw [← rpow_add μ0]; ring_nf
  linear_combination (p.1 ^ (-q.1) * p.2 ^ (-1 - q.2)) * e1 + (p.1 ^ (-q.2) * p.2 ^ (-1 - q.1)) * e2

theorem ll_scale (q : ℝ × ℝ) {μ : ℝ} (μ0 : 0 < μ) (F : ℝ × ℝ → ℝ) :
    ∫ p in LS, Lwt q p * F (μ • p) = μ ^ (q.1 + q.2 - 1) * ∫ p in LD μ, Lwt q p * F p := by
  set Φ : ℝ × ℝ → ℝ := (LD μ).indicator fun p => μ ^ (1 + q.1 + q.2) * (Lwt q p * F p) with hΦ
  have e : (fun p => Φ (μ • p)) = LS.indicator fun p => Lwt q p * F (μ • p) := by
    funext p
    by_cases hp : p ∈ LS
    · have p1 : 0 < p.1 := hp.1
      have p2 : 0 < p.2 := by linarith [hp.2.1, hp.2.2]
      rw [indicator_of_mem hp, hΦ, indicator_of_mem ((ll_mem μ0 p).2 hp), ll_hom μ0 p1 p2]
      have : μ ^ (1 + q.1 + q.2) * μ ^ (-1 - q.1 - q.2) = 1 := by
        rw [← rpow_add μ0, show 1 + q.1 + q.2 + (-1 - q.1 - q.2) = 0 by ring, rpow_zero]
      linear_combination (Lwt q p * F (μ • p)) * this
    · rw [indicator_of_notMem hp, hΦ, indicator_of_notMem (mt (ll_mem μ0 p).1 hp)]
  have h := Measure.integral_comp_smul (volume : Measure (ℝ × ℝ)) Φ μ
  rw [e, integral_indicator LS_meas] at h
  have fr : Module.finrank ℝ (ℝ × ℝ) = 2 := by simp
  rw [h, fr, hΦ, integral_indicator (ll_LD_meas μ), integral_const_mul, smul_eq_mul,
    abs_of_pos (inv_pos.2 (pow_pos μ0 2)), ← mul_assoc]
  congr 1
  rw [← rpow_natCast μ 2, ← rpow_neg μ0.le, ← rpow_add μ0]
  push_cast; ring_nf

theorem ll_intD {q : ℝ × ℝ} (W : IntegrableOn (Lwt q) LS) {μ : ℝ} (μ0 : 0 < μ) : IntegrableOn (Lwt q) (LD μ) := by
  have h := Integrable.comp_smul (W.integrable_indicator LS_meas) (inv_ne_zero μ0.ne')
  have e : (fun p => LS.indicator (Lwt q) (μ⁻¹ • p)) = (LD μ).indicator fun p => μ ^ (1 + q.1 + q.2) * Lwt q p := by
    funext p
    have back : μ • (μ⁻¹ • p) = p := by rw [smul_smul, mul_inv_cancel₀ μ0.ne', one_smul]
    have iff : μ⁻¹ • p ∈ LS ↔ p ∈ LD μ := by rw [← ll_mem μ0, back]
    by_cases hp : p ∈ LD μ
    · have p1 : 0 < p.1 := hp.1
      have p2 : 0 < p.2 := by linarith [hp.2.1, hp.2.2]
      rw [indicator_of_mem (iff.2 hp), indicator_of_mem hp,
        ll_hom (q := q) (p := p) (inv_pos.2 μ0) p1 p2, inv_rpow μ0.le, ← rpow_neg μ0.le]
      ring_nf
    · rw [indicator_of_notMem (mt iff.1 hp), indicator_of_notMem hp]
  rw [e, integrable_indicator_iff (ll_LD_meas μ)] at h
  have c : μ ^ (1 + q.1 + q.2) ≠ 0 := (rpow_pos_of_pos μ0 _).ne'
  refine (h.const_mul (μ ^ (1 + q.1 + q.2))⁻¹).congr (ae_of_all _ fun p => ?_)
  dsimp only
  rw [← mul_assoc, inv_mul_cancel₀ c, one_mul]

lemma Lmaj_nn {l u : ℝ} {p : ℝ × ℝ} (hp : p ∈ LS) : 0 ≤ Lmaj l u p := by
  have h := LS_pos hp
  have := h.1
  have := h.2
  unfold Lmaj Lm; positivity

/-! ### modulus of continuity: the kernel of a shifted `B` has the same mass, so only its loss on `LS` counts -/
/-- bound for what the kernel loses at a point of `LS` under a shift by `u` -/
def Lgap (δ u : ℝ) (p : ℝ × ℝ) : ℝ := Lmaj δ (1 - δ) p * ((LD (exp u))ᶜ.indicator (fun _ => 1) p + (1 - exp (-|u|)))

lemma Lgap_bd (δ u : ℝ) {p : ℝ × ℝ} (hp : p ∈ LS) : 0 ≤ Lgap δ u p ∧ Lgap δ u p ≤ Lmaj δ (1 - δ) p * 2 := by
  have M := Lmaj_nn (l := δ) (u := 1 - δ) hp
  have e0 := exp_pos (-|u|)
  have e1 : exp (-|u|) ≤ 1 := exp_le_one_iff.2 (neg_nonpos.2 (abs_nonneg u))
  have i : 0 ≤ (LD (exp u))ᶜ.indicator (fun _ => (1:ℝ)) p ∧ (LD (exp u))ᶜ.indicator (fun _ => (1:ℝ)) p ≤ 1 := by
    by_cases h : p ∈ LD (exp u) <;> simp [indicator, h]
  exact ⟨mul_nonneg M (by linarith [i.1]), mul_le_mul_of_nonneg_left (by linarith [i.2]) M⟩

lemma Lgap_meas (δ u : ℝ) : Measurable (Lgap δ u) := by
  have : Measurable ((LD (exp u))ᶜ.indicator fun _ => (1:ℝ)) := measurable_const.indicator (ll_LD_meas _).compl
  unfold Lgap Lmaj Lm; fun_prop

lemma Lgap_lim {δ : ℝ} (δ0 : 0 < δ) (δ1 : δ ≤ 1 - δ) : Tendsto (fun u => ∫ p in LS, Lgap δ u p) (𝓝 0) (𝓝 0) := by
  have key : Tendsto (fun u => ∫ p in LS, Lgap δ u p) (𝓝 0) (𝓝 (∫ _ in LS, (0:ℝ))) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun p => Lmaj δ (1 - δ) p * 2)
      (Eventually.of_forall fun u => (Lgap_meas δ u).aestronglyMeasurable)
      (Eventually.of_forall fun u => ae_restrict_of_forall_mem LS_meas fun p hp => ?_)
      ((Lmaj_int δ0 δ1 (by linarith)).mul_const 2) (ae_restrict_of_forall_mem LS_meas fun p hp => ?_)
    · rw [norm_of_nonneg (Lgap_bd δ u hp).1]; exact (Lgap_bd δ u hp).2
    · have e : Tendsto exp (𝓝 0) (𝓝 1) := by simpa using continuous_exp.tendsto 0
      have a : Tendsto (fun u : ℝ => Lmaj δ (1 - δ) p * (0 + (1 - exp (-|u|)))) (𝓝 0) (𝓝 0) := by
        have c : Continuous fun u : ℝ => Lmaj δ (1 - δ) p * (0 + (1 - exp (-|u|))) := by fun_prop
        simpa using c.tendsto 0
      refine a.congr' ?_
      filter_upwards [e.eventually_const_lt hp.2.1, e.eventually_lt_const (show 1 < p.1 + p.2 by linarith [hp.2.2])] with u h1 h2
      rw [Lgap, indicator_of_notMem (notMem_compl_iff.2 (show p ∈ LD (exp u) from ⟨hp.1, h1, by linarith⟩))]
  rwa [integral_zero] at key

lemma LB2_gap {δ : ℝ} {q : ℝ × ℝ} (δ0 : 0 < δ) (h1 : δ ≤ q.2) (h2 : q.2 ≤ q.1) (h3 : q.1 + q.2 ≤ 1 - δ) {f k : ℝ → ℝ}
    (mf : Measurable f) (mk : Measurable k) {A B : ℝ} (bf : ∀ x, |f x| ≤ A) (bk : ∀ x, |k x| ≤ B) (v u : ℝ) :
    |LB2 q f k (v + u) - LB2 q f k v| ≤ A * B * (2 * ∫ p in LS, Lgap δ u p) := by
  have A0 : 0 ≤ A := (abs_nonneg _).trans (bf 0)
  have W := ll_int δ0 h1 h2 h3
  set μ := exp u with hμ
  have μ0 : 0 < μ := exp_pos u
  set G : ℝ × ℝ → ℝ := LS.indicator (Lwt q) with hG
  set G' : ℝ × ℝ → ℝ := fun p => μ ^ (q.1 + q.2 - 1) * (LD μ).indicator (Lwt q) p with hG'
  set F : ℝ × ℝ → ℝ := fun p => f (v + log p.1) * k (v + log p.2) with hF
  have mF : Measurable F := by fun_prop
  have bF : ∀ p, ‖F p‖ ≤ A * B := fun p => by
    rw [Real.norm_eq_abs, abs_mul]; exact mul_le_mul (bf _) (bk _) (abs_nonneg _) A0
  have iG : Integrable G := W.integrable_indicator LS_meas
  have iG' : Integrable G' := ((ll_intD W μ0).integrable_indicator (ll_LD_meas μ)).const_mul _
  have val : ∀ H : ℝ × ℝ → ℝ, (∫ p in LS, Lwt q p * H p = ∫ p, G p * H p) ∧
      ∫ p in LS, Lwt q p * H (μ • p) = ∫ p, G' p * H p := fun H => by
    constructor
    · rw [← integral_indicator LS_meas]
      exact integral_congr_ae (ae_of_all _ fun p => by by_cases h : p ∈ LS <;> simp [hG, h])
    · rw [ll_scale q μ0 H, ← integral_indicator (ll_LD_meas μ), ← integral_const_mul]
      exact integral_congr_ae (ae_of_all _ fun p => by by_cases h : p ∈ LD μ <;> simp [hG', h, mul_assoc])
  have e1 : LB2 q f k (v + u) = ∫ p, G' p * F p := by
    rw [← (val F).2, LB2]
    refine setIntegral_congr_fun LS_meas fun p hp => ?_
    have s : ∀ x : ℝ, 0 < x → v + u + log x = v + log (μ * x) := fun x x0 => by
      rw [log_mul μ0.ne' x0.ne', hμ, log_exp, add_assoc]
    simp only [hF, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
    rw [s _ (LS_pos hp).1, s _ (LS_pos hp).2]
  have tot : ∫ p, G' p = ∫ p, G p := by
    have a := (val fun _ => 1).1
    have b := (val fun _ => 1).2
    simp only [mul_one] at a b
    rw [← a, ← b]
  have iL : IntegrableOn (Lgap δ u) LS := by
    rcases le_total δ (1 - δ) with c | c
    · refine ((Lmaj_int δ0 c (by linarith)).mul_const 2).mono' (Lgap_meas δ u).aestronglyMeasurable
        (ae_restrict_of_forall_mem LS_meas fun p hp => ?_)
      rw [norm_of_nonneg (Lgap_bd δ u hp).1]; exact (Lgap_bd δ u hp).2
    · linarith
  have pt : ∀ p, |G' p - G p| ≤ 2 * LS.indicator (Lgap δ u) p + (G' p - G p) := by
    intro p
    have nD : 0 ≤ (LD μ).indicator (Lwt q) p := indicator_nonneg (fun p hp => by
      have p1 : 0 < p.1 := hp.1
      have p2 : 0 < p.2 := by linarith [hp.2.1, hp.2.2]
      unfold Lwt; positivity) p
    have x0 : 0 < μ ^ (q.1 + q.2 - 1) := rpow_pos_of_pos μ0 _
    suffices 0 ≤ LS.indicator (Lgap δ u) p ∧ G p - G' p ≤ LS.indicator (Lgap δ u) p from
      abs_le.2 ⟨by linarith [this.1, this.2], by linarith [this.1]⟩
    by_cases hp : p ∈ LS
    · rw [hG, hG', indicator_of_mem hp, indicator_of_mem hp]
      refine ⟨(Lgap_bd δ u hp).1, ?_⟩
      have w0 := Lwt_nn (q := q) hp
      have w1 := Lwt_le (l := δ) (u := 1 - δ) (by linarith) (by linarith) h1 (by linarith) hp
      have M := Lmaj_nn (l := δ) (u := 1 - δ) hp
      have e1 : exp (-|u|) ≤ 1 := exp_le_one_iff.2 (neg_nonpos.2 (abs_nonneg u))
      by_cases hD : p ∈ LD μ
      · have x1 : exp (-|u|) ≤ μ ^ (q.1 + q.2 - 1) := by
          rw [hμ, ← exp_mul, exp_le_exp]
          refine le_trans (neg_le_neg ?_) (neg_abs_le _)
          rw [abs_mul]
          exact mul_le_of_le_one_right (abs_nonneg u) (abs_le.2 ⟨by linarith, by linarith⟩)
        have a := mul_le_mul_of_nonneg_right x1 w0
        have b := mul_le_mul_of_nonneg_right w1 (sub_nonneg.2 e1)
        simp only [Lgap, ← hμ, indicator_of_mem hD, indicator_of_notMem (notMem_compl_iff.2 hD)]
        linarith
      · have b := mul_nonneg M (sub_nonneg.2 e1)
        simp only [Lgap, ← hμ, indicator_of_notMem hD, indicator_of_mem (mem_compl hD)]
        linarith
    · rw [hG, hG', indicator_of_notMem hp, indicator_of_notMem hp]
      exact ⟨le_rfl, by linarith [mul_nonneg x0.le nD]⟩
  rw [e1, show LB2 q f k v = ∫ p, G p * F p from (val F).1,
    ← integral_sub (iG'.mul_bdd mF.aestronglyMeasurable (ae_of_all _ bF)) (iG.mul_bdd mF.aestronglyMeasurable (ae_of_all _ bF)),
    ← integral_indicator LS_meas, ← integral_const_mul, ← Real.norm_eq_abs]
  have iI := (iL.integrable_indicator LS_meas).const_mul 2
  have iS : Integrable fun p => G' p - G p := iG'.sub iG
  refine (norm_integral_le_of_norm_le ((iI.add iS).const_mul (A * B)) (ae_of_all _ fun p => ?_)).trans_eq ?_
  · rw [← sub_mul, norm_mul, mul_comm (A * B)]
    exact mul_le_mul (pt p) (bF p) (norm_nonneg _) ((abs_nonneg _).trans (pt p))
  · rw [integral_const_mul]
    simp only [Pi.add_apply]
    rw [integral_add iI iS, integral_sub iG' iG, tot, sub_self, add_zero]

/-- `B(f,k)` is equicontinuous, with a modulus linear in the two sup norms and uniform in the exponents -/
theorem LB2_mod {δ e : ℝ} (δ0 : 0 < δ) (e0 : 0 < e) : ∃ d > 0, ∀ q : ℝ × ℝ, δ ≤ q.2 → q.2 ≤ q.1 → q.1 + q.2 ≤ 1 - δ →
    ∀ f k : ℝ → ℝ, Measurable f → Measurable k → ∀ A B : ℝ, (∀ x, |f x| ≤ A) → (∀ x, |k x| ≤ B) →
      ∀ v u, |u| ≤ d → |LB2 q f k (v + u) - LB2 q f k v| ≤ A * B * e := by
  by_cases δ1 : δ ≤ 1 - δ
  · obtain ⟨d, d0, hd⟩ := Metric.tendsto_nhds_nhds.1 (Lgap_lim δ0 δ1) (e / 2) (by positivity)
    refine ⟨d / 2, by positivity, fun q h1 h2 h3 f k mf mk A B bf bk v u hu => ?_⟩
    refine (LB2_gap δ0 h1 h2 h3 mf mk bf bk v u).trans (mul_le_mul_of_nonneg_left ?_
      (mul_nonneg ((abs_nonneg _).trans (bf 0)) ((abs_nonneg _).trans (bk 0))))
    have := hd (x := u) (by rw [dist_zero_right, Real.norm_eq_abs]; linarith)
    rw [dist_zero_right, Real.norm_eq_abs] at this
    linarith [le_abs_self (∫ p in LS, Lgap δ u p)]
  · exact ⟨1, one_pos, fun q h1 h2 h3 => absurd (show δ ≤ 1 - δ by linarith) δ1⟩

/-! ### bounded solutions are Lipschitz: the difference quotient absorbs itself -/
theorem ll_lip {K : Set (ℝ × ℝ)} (hK : IsCompact K) (h : ∀ q ∈ K, 0 < q.2 ∧ q.2 ≤ q.1 ∧ q.1 + q.2 < 1) {C : ℝ} (C0 : 0 < C) :
    ∃ L, 0 ≤ L ∧ ∀ q ∈ K, ∀ f : ℝ → ℝ, Measurable f → (∀ v, |f v| ≤ C) → (∀ v, f v = Lc q * LB q f v) →
      ∀ v τ, 0 ≤ τ → |f (v + τ) - f v| ≤ L * τ := by
  rcases K.eq_empty_or_nonempty with rfl | ne
  · exact ⟨0, le_rfl, fun q hq => absurd hq (notMem_empty q)⟩
  obtain ⟨δ, δ0, hδ⟩ := env_delta hK h
  obtain ⟨m, _, m0, hm⟩ := LB_one_bounds hK ne h
  obtain ⟨d, d0, hd⟩ := LB2_mod δ0 (show 0 < m / (4 * C) by positivity)
  refine ⟨8 * C / d, by positivity, fun q hq f mf bf ef v τ τ0 => ?_⟩
  rcases τ0.eq_or_lt with rfl | τ0
  · simp
  obtain ⟨h1, h2, h3⟩ := hδ q hq
  set D : ℝ → ℝ := fun x => f (x + τ) - f x with hD
  have bD : ∀ x, |D x| ≤ 2 * C := fun x => (abs_sub _ _).trans (by linarith [bf (x + τ), bf x])
  rcases lt_or_ge d τ with c | c
  · refine (bD v).trans ?_
    rw [div_mul_eq_mul_div, le_div_iff₀ d0]
    linarith [mul_lt_mul_of_pos_left c C0, mul_pos C0 τ0]
  set f' : ℝ → ℝ := fun y => f (y + τ) with hf'
  have mf' : Measurable f' := by fun_prop
  have mD : Measurable D := by fun_prop
  have W := ll_int δ0 h1 h2 h3
  set M := ⨆ x, |D x| with hM
  have le : ∀ x, |D x| ≤ M := fun x => le_ciSup ⟨2 * C, fun _ ⟨x, e⟩ => e ▸ bD x⟩ x
  have M0 : 0 ≤ M := (abs_nonneg _).trans (le 0)
  have c0 := Lc_pos (h q hq)
  have c1 : Lc q * m ≤ 1 := by
    rw [Lc, inv_mul_le_one₀ (m0.trans_le (hm q hq).1)]; exact (hm q hq).1
  have dec : ∀ x, D x = Lc q * (LB2 q D f' x + LB2 q f D x) := fun x => by
    have e : LB q f (x + τ) = LB2 q f' f' x := by simp only [LB, LB2, hf', add_right_comm x τ]
    have i := fun g k mg mk bg bk => ll_int2 (q := q) W (f := g) (k := k) mg mk (A := C) (B := C) bg bk x
    have b' : ∀ y, |f' y| ≤ C := fun y => bf _
    have s : LB2 q D f' x + LB2 q f D x = LB2 q f' f' x - LB2 q f f x := by
      unfold LB2
      rw [← integral_add (ll_int2 W mD mf' bD b' x) (ll_int2 W mf mD bf bD x), ← integral_sub (i _ _ mf' mf' b' b') (i _ _ mf mf bf bf)]
      refine integral_congr_ae (ae_of_all _ fun p => ?_)
      simp only [hD, hf']; ring
    rw [s, ← e, hD]; dsimp only
    rw [ef (x + τ), ef x]; exact (mul_sub _ _ _).symm
  have half : ∀ x u, |u| ≤ d → |D (x + u) - D x| ≤ M / 2 := fun x u hu => by
    have a := hd q h1 h2 h3 D f' mD mf' M C le (fun y => bf _) x u hu
    have b := hd q h1 h2 h3 f D mf mD C M bf le x u hu
    rw [dec (x + u), dec x, ← mul_sub, abs_mul, abs_of_pos c0, add_sub_add_comm]
    refine (mul_le_mul_of_nonneg_left ((abs_add_le _ _).trans (add_le_add a b)) c0.le).trans ?_
    have e : Lc q * (M * C * (m / (4 * C)) + C * M * (m / (4 * C))) = (Lc q * m) * (M / 2) := by field_simp; ring
    rw [e]; exact mul_le_of_le_one_left (by positivity) c1
  set n := ⌊d / τ⌋₊ with hn
  have n1 : 1 ≤ n := Nat.le_floor (by rw [Nat.cast_one]; exact (one_le_div τ0).2 c)
  have n1' : (1:ℝ) ≤ n := by exact_mod_cast n1
  have nd : (n:ℝ) * τ ≤ d := (le_div_iff₀ τ0).1 (Nat.floor_le (by positivity))
  have n2 : d ≤ 2 * n * τ := by
    have := (div_lt_iff₀ τ0).1 (Nat.lt_floor_add_one (d / τ))
    rw [← hn] at this; linarith [mul_le_mul_of_nonneg_right n1' τ0.le]
  have one : ∀ x, |D x| ≤ 2 * C / n + M / 2 := fun x => by
    have tel := Finset.sum_range_sub (fun j : ℕ => f (x + j * τ)) n
    have tel' : ∑ j ∈ Finset.range n, D (x + j * τ) = f (x + n * τ) - f x := by
      simp only [Nat.cast_zero, zero_mul, add_zero] at tel
      rw [← tel]
      refine Finset.sum_congr rfl fun j _ => ?_
      simp only [hD]; push_cast; ring_nf
    have s : (n:ℝ) * D x = (f (x + n * τ) - f x) - ∑ j ∈ Finset.range n, (D (x + j * τ) - D x) := by
      rw [Finset.sum_sub_distrib, tel', Finset.sum_const, Finset.card_range, nsmul_eq_mul]; ring
    have r : |∑ j ∈ Finset.range n, (D (x + j * τ) - D x)| ≤ n * (M / 2) := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_card_nsmul _ _ (M / 2) fun j hj => half x _ ?_).trans_eq ?_)
      · rw [abs_of_nonneg (by positivity)]
        exact (mul_le_mul_of_nonneg_right (Nat.cast_le.2 (Finset.mem_range.1 hj).le) τ0.le).trans nd
      · rw [Finset.card_range, nsmul_eq_mul]
    have a : (n:ℝ) * |D x| ≤ 2 * C + n * (M / 2) := by
      rw [← abs_of_nonneg (by linarith : (0:ℝ) ≤ n), ← abs_mul, abs_of_nonneg (by linarith : (0:ℝ) ≤ n), s]
      exact (abs_sub _ _).trans (add_le_add ((abs_sub _ _).trans (by linarith [bf (x + n * τ), bf x])) r)
    have n0 : (0:ℝ) < n := by linarith
    rw [div_add' _ _ _ n0.ne', le_div_iff₀ n0]; linarith
  have Mle : M ≤ 2 * C / n + M / 2 := ciSup_le one
  refine (le v).trans ?_
  have n0 : (0:ℝ) < n := by linarith
  have e : 4 * C / n ≤ 8 * C / d * τ := by
    rw [div_mul_eq_mul_div, div_le_div_iff₀ n0 d0]
    linarith [mul_le_mul_of_nonneg_left n2 (by positivity : 0 ≤ 4 * C)]
  have : 4 * C / n = 2 * (2 * C / n) := by ring
  linarith

/-! ### bounded solutions in log size, with exponents in a compact set -/
structure BSol (q : ℝ × ℝ) (C : NNReal) (F : ℝ → ℝ) : Prop where
  lip : LipschitzWith C F
  bd : ∀ v, 0 ≤ F v ∧ F v ≤ C
  eq : ∀ v, F v = Lc q * LB q F v

/-- shifted solutions have subsequential limits, which are solutions (`sol_limit`) -/
lemma BSol.limit {K : Set (ℝ × ℝ)} (hK : IsCompact K) (h : ∀ q ∈ K, 0 < q.2 ∧ q.2 ≤ q.1 ∧ q.1 + q.2 < 1) {C : NNReal}
    {q : ℕ → ℝ × ℝ} (hq : ∀ n, q n ∈ K) {g : ℕ → ℝ → ℝ} (s : ∀ n, BSol (q n) C (g n)) (w : ℕ → ℝ) :
    ∃ Q ∈ K, ∃ (σ : ℕ → ℕ) (F : ℝ → ℝ), StrictMono σ ∧ BSol Q C F ∧
      ∀ x, Tendsto (fun n => g (σ n) (w (σ n) + x)) atTop (𝓝 (F x)) := by
  obtain ⟨Q, QK, σ, F, σm, -, lF, tF, eF⟩ := sol_limit hK (fun q hq => ⟨(h q hq).1, (h q hq).2.1, (h q hq).2.2⟩) (k := Lc)
    (fun p Q => Lc_lim hK h p Q) hq (g := fun n x => g n (w n + x)) (B := (C:ℝ))
    (fun n => LipschitzWith.of_dist_le_mul fun x y => by
      simpa using (s n).lip.dist_le_mul (w n + x) (w n + y))
    (fun n x => (s n).bd _) fun n x => by rw [LB_shift]; exact (s n).eq _
  exact ⟨Q, QK, σ, F, σm, ⟨lF, fun v => ⟨ge_of_tendsto' (tF v) fun n => ((s _).bd _).1,
    le_of_tendsto' (tF v) fun n => ((s _).bd _).2⟩, eF⟩, tF⟩

lemma BSol.nn {q : ℝ × ℝ} {C : NNReal} {F : ℝ → ℝ} (s : BSol q C F) (v : ℝ) {p : ℝ × ℝ} (hp : p ∈ LS) :
    0 ≤ Lwt q p * (F (v + log p.1) * F (v + log p.2)) :=
  mul_nonneg (Lwt_nn hp) (mul_nonneg (s.bd _).1 (s.bd _).1)

lemma BSol.int {q : ℝ × ℝ} (h : 0 < q.2 ∧ q.2 ≤ q.1 ∧ q.1 + q.2 < 1) {C : NNReal} {F : ℝ → ℝ} (s : BSol q C F) (v : ℝ) :
    IntegrableOn (fun p => Lwt q p * (F (v + log p.1) * F (v + log p.2))) LS :=
  LB_int h s.lip.continuous.measurable (fun x => (abs_of_nonneg (s.bd x).1).le.trans (s.bd x).2) v

/-- a solution that is small enough on a half line vanishes there -/
lemma BSol.absorb {K : Set (ℝ × ℝ)} (hK : IsCompact K) (h : ∀ q ∈ K, 0 < q.2 ∧ q.2 ≤ q.1 ∧ q.1 + q.2 < 1) (C : NNReal) :
    ∃ η > 0, ∀ q ∈ K, ∀ F, BSol q C F → ∀ V, ((∀ v ≤ V - η, F v = 0) ∨ ∀ v ≤ V + 1 / η, F v ≤ 1 / 4) → ∀ v ≤ V, F v = 0 := by
  rcases K.eq_empty_or_nonempty with rfl | ne
  · exact ⟨1, one_pos, fun q hq => absurd hq (notMem_empty q)⟩
  obtain ⟨l, u, l0, lu, u1, box⟩ := Kbox hK ne h
  obtain ⟨m, _, m0, hm⟩ := LB_one_bounds hK ne h
  set S : ℕ → Set (ℝ × ℝ) := fun n => LS ∩ {p | -(1 / ((n:ℝ) + 1)) < log p.1 ∨ (n:ℝ) + 1 < log p.2} with hS
  have mS : ∀ n, MeasurableSet (S n) := fun n => LS_meas.inter
    ((measurableSet_lt (measurable_const (a := -(1 / ((n:ℝ) + 1)))) (Real.measurable_log.comp measurable_fst)).union
      (measurableSet_lt (measurable_const (a := (n:ℝ) + 1)) (Real.measurable_log.comp measurable_snd)))
  have anti : Antitone S := fun i j ij p hp => by
    have c : (i:ℝ) + 1 ≤ j + 1 := add_le_add (Nat.cast_le.2 ij) le_rfl
    exact ⟨hp.1, hp.2.imp (fun a => lt_of_le_of_lt (neg_le_neg (one_div_le_one_div_of_le (by positivity) c)) a) fun a => c.trans_lt a⟩
  have lim := tendsto_setIntegral_of_antitone (μ := volume) (f := Lmaj l u) mS anti ⟨0, (Lmaj_int l0 lu u1).mono_set inter_subset_left⟩
  have emp : ⋂ n, S n = ∅ := by
    refine eq_empty_of_forall_notMem fun p hp => ?_
    have hp := mem_iInter.1 hp
    have p1 := log_neg (hp 0).1.1 (hp 0).1.2.1
    obtain ⟨n, hn⟩ := exists_nat_gt (max (log p.2) (1 / -log p.1))
    obtain ⟨n1, n2⟩ := max_lt_iff.1 hn
    rcases (hp n).2 with a | a
    · have b : 1 / ((n:ℝ) + 1) < -log p.1 := by
        rw [one_div_lt (by positivity) (by linarith)]; linarith
      linarith
    · linarith
  rw [emp, setIntegral_empty] at lim
  obtain ⟨n, hn⟩ := (((tendsto_const_nhds (x := m⁻¹ * (C:ℝ))).mul lim).eventually_lt_const (show m⁻¹ * C * 0 < 1 / 4 by norm_num)).exists
  refine ⟨1 / (n + 1), by positivity, fun q hq F s V H => ?_⟩
  have hq' := h q hq
  have Wm : ∀ p ∈ LS, Lwt q p ≤ Lmaj l u p := fun p hp => by
    obtain ⟨a, b, c, d⟩ := box q hq; exact Lwt_le a b c d hp
  have iS : IntegrableOn (Lwt q) (S n) := (Lwt_int hq').mono_set inter_subset_left
  have c0 := Lc_pos hq'
  have cT : Lc q * ∫ p in LS, Lwt q p = 1 := by
    have : LB q (fun _ => 1) 0 = ∫ p in LS, Lwt q p := by simp [LB]
    rw [← this, Lc, inv_mul_cancel₀ (LB_one_pos hq').ne']
  have tail : Lc q * C * ∫ p in S n, Lwt q p ≤ 1 / 4 := by
    refine le_trans (mul_le_mul ?_ (setIntegral_mono_on iS ((Lmaj_int l0 lu u1).mono_set inter_subset_left) (mS n) fun p hp => Wm p hp.1)
      (setIntegral_nonneg (mS n) fun p hp => Lwt_nn hp.1) (by positivity)) hn.le
    exact mul_le_mul_of_nonneg_right (inv_anti₀ m0 (hm q hq).1) C.2
  set Z : ℝ := ⨆ v : Iic V, F v with hZ
  have bZ : BddAbove (range fun v : Iic V => F v) := ⟨C, fun _ ⟨v, e⟩ => e ▸ (s.bd _).2⟩
  have le : ∀ v ≤ V, F v ≤ Z := fun v hv => le_ciSup bZ (⟨v, hv⟩ : Iic V)
  have Z0 : 0 ≤ Z := (s.bd V).1.trans (le V le_rfl)
  have half : ∀ v ≤ V, F v ≤ Z / 2 := by
    intro v hv
    have pt : ∀ p ∈ LS, Lwt q p * (F (v + log p.1) * F (v + log p.2)) ≤ Z / 4 * Lwt q p + Z * C * (S n).indicator (Lwt q) p := by
      intro p hp
      have W0 := Lwt_nn (q := q) hp
      have z := le (v + log p.1) (by linarith [log_neg hp.1 hp.2.1])
      have f1 := s.bd (v + log p.1)
      have f2 := s.bd (v + log p.2)
      by_cases e : p ∈ S n
      · rw [indicator_of_mem e]
        have a := mul_le_mul_of_nonneg_left (mul_le_mul z f2.2 f2.1 Z0) W0
        have b := mul_nonneg Z0 W0
        linarith
      · rw [indicator_of_notMem e, mul_zero, add_zero, mul_comm (Z / 4)]
        refine mul_le_mul_of_nonneg_left ?_ W0
        have e' := not_or.1 fun o => e ⟨hp, o⟩
        have e1 := not_lt.1 e'.1
        have e2 := not_lt.1 e'.2
        rcases H with H | H
        · rw [H _ (by linarith), zero_mul]; linarith
        · refine (mul_le_mul z (H _ ?_) f2.1 Z0).trans_eq (by ring)
          rw [one_div_one_div]; linarith
    have iR : IntegrableOn (fun p => Z / 4 * Lwt q p + Z * C * (S n).indicator (Lwt q) p) LS :=
      ((Lwt_int hq').const_mul _).add ((Integrable.indicator (Lwt_int hq') (mS n)).const_mul _)
    have I : LB q F v ≤ Z / 4 * (∫ p in LS, Lwt q p) + Z * C * ∫ p in S n, Lwt q p := by
      refine (setIntegral_mono_on (s.int hq' v) iR LS_meas pt).trans_eq ?_
      rw [integral_add ((Lwt_int hq').const_mul _) ((Integrable.indicator (Lwt_int hq') (mS n)).const_mul _), integral_const_mul,
        integral_const_mul, setIntegral_indicator (mS n), inter_eq_right.2 (inter_subset_left : S n ⊆ LS)]
    rw [s.eq v]
    have a := mul_le_mul_of_nonneg_left I c0.le
    have b := mul_le_mul_of_nonneg_left tail Z0
    have c : Z / 4 * (Lc q * ∫ p in LS, Lwt q p) = Z / 4 := by rw [cT, mul_one]
    linarith [show Lc q * (Z / 4 * (∫ p in LS, Lwt q p) + Z * C * ∫ p in S n, Lwt q p)
      = Z / 4 * (Lc q * ∫ p in LS, Lwt q p) + Z * (Lc q * C * ∫ p in S n, Lwt q p) by ring]
  have : Nonempty (Iic V) := ⟨⟨V, mem_Iic.2 le_rfl⟩⟩
  have Z1 : Z ≤ Z / 2 := ciSup_le fun v => half v v.2
  exact fun v hv => le_antisymm ((half v hv).trans (by linarith)) (s.bd v).1

/-- a solution with one zero vanishes identically -/
lemma BSol.zero {q : ℝ × ℝ} (h : 0 < q.2 ∧ q.2 ≤ q.1 ∧ q.1 + q.2 < 1) {C : NNReal} {F : ℝ → ℝ} (s : BSol q C F) {v₀ : ℝ}
    (z : F v₀ = 0) (v : ℝ) : F v = 0 := by
  have cF := s.lip.continuous
  have step : ∀ w, F w = 0 → ∀ v, w - 1 / 2 ≤ v → v ≤ w → F v = 0 := by
    intro w hw v h1 h2
    rcases h2.eq_or_lt with rfl | h2
    · exact hw
    have I : ∫ p in LS, Lwt q p * (F (w + log p.1) * F (w + log p.2)) = 0 :=
      (mul_eq_zero.1 ((s.eq w).symm.trans hw)).resolve_left (Lc_pos h).ne'
    have ae : (fun p : ℝ × ℝ => Lwt q p * (F (w + log p.1) * F (w + log p.2))) =ᵐ[volume.restrict LS] fun _ => 0 := (setIntegral_eq_zero_iff_of_nonneg_ae (ae_restrict_of_forall_mem LS_meas fun p hp => s.nn w hp) (s.int h w)).1 I
    have oS : IsOpen LS := (isOpen_lt continuous_const continuous_fst).inter
      ((isOpen_lt continuous_fst continuous_const).inter (isOpen_lt (continuous_const.sub continuous_fst) continuous_snd))
    have cn : ContinuousOn (fun p : ℝ × ℝ => Lwt q p * (F (w + log p.1) * F (w + log p.2))) LS := by
      intro p hp
      have p1 := (LS_pos hp).1.ne'
      have p2 := (LS_pos hp).2.ne'
      refine ContinuousAt.continuousWithinAt ?_
      have l1 : ContinuousAt (fun p : ℝ × ℝ => log p.1) p := continuousAt_fst.log p1
      have l2 : ContinuousAt (fun p : ℝ × ℝ => log p.2) p := continuousAt_snd.log p2
      unfold Lwt
      exact (((continuousAt_fst.rpow_const (Or.inl p1)).mul (continuousAt_snd.rpow_const (Or.inl p2))).add
        ((continuousAt_fst.rpow_const (Or.inl p1)).mul (continuousAt_snd.rpow_const (Or.inl p2)))).mul
        ((cF.continuousAt.comp (continuousAt_const.add l1)).mul (cF.continuousAt.comp (continuousAt_const.add l2)))
    have e := Measure.eqOn_open_of_ae_eq ae oS cn continuousOn_const
    set x := exp (v - w) with hx
    have x0 : 0 < x := exp_pos _
    have hp : ((x, x) : ℝ × ℝ) ∈ LS := ⟨x0, (exp_lt_exp.2 (by linarith : v - w < 0)).trans_eq exp_zero, by
      have := add_one_lt_exp (sub_ne_zero.2 h2.ne)
      rw [← hx] at this
      show 1 - x < x
      linarith⟩
    have lx : w + log x = v := by rw [hx, log_exp]; ring
    have k : Lwt q (x, x) * (F (w + log x) * F (w + log x)) = 0 := e hp
    rw [lx] at k
    have W : 0 < Lwt q (x, x) := by unfold Lwt; positivity
    exact mul_self_eq_zero.1 ((mul_eq_zero.1 k).resolve_left W.ne')
  have left : ∀ n : ℕ, ∀ v, v₀ - n * (1 / 2) ≤ v → v ≤ v₀ → F v = 0 := by
    intro n
    induction n with
    | zero => intro v a b; rw [le_antisymm b (by simpa using a), z]
    | succ n ih =>
      intro v a b
      push_cast at a
      rcases le_total (v₀ - n * (1 / 2)) v with c | c
      · exact ih v c b
      · exact step _ (ih _ le_rfl (by linarith [(Nat.cast_nonneg n : (0:ℝ) ≤ n)])) v (by linarith) c
  obtain ⟨η, η0, hη⟩ := BSol.absorb (isCompact_singleton (x := q)) (fun p hp => (mem_singleton_iff.1 hp) ▸ h) C
  have right : ∀ n : ℕ, ∀ v ≤ v₀ + n * η, F v = 0 := by
    intro n
    induction n with
    | zero =>
      intro v hv
      obtain ⟨n, hn⟩ := exists_nat_ge ((v₀ - v) * 2)
      exact left n v (by linarith) (by simpa using hv)
    | succ n ih => exact hη q rfl F s _ (Or.inl fun v hv => ih v (by push_cast at hv; linarith))
  obtain ⟨n, hn⟩ := exists_nat_ge ((v - v₀) / η)
  exact right n v (by rw [div_le_iff₀ η0] at hn; linarith)

/-! ### the representative of a profile -/
lemma ae_exp {Q : ℝ → Prop} (h : ∀ᵐ x ∂volume.restrict (Ioi 0), Q x) : ∀ᵐ v, Q (exp v) := by
  rw [ae_restrict_iff' measurableSet_Ioi, ae_iff] at h
  refine ae_iff.2 (measure_mono_null (t := log '' {x | ¬(x ∈ Ioi (0:ℝ) → Q x)}) (fun v hv => ⟨exp v, ?_, log_exp v⟩)
    (addHaar_image_eq_zero_of_differentiableOn_of_addHaar_eq_zero volume (f := log) (fun x hx => ?_) h))
  · exact fun k => hv (k (exp_pos v))
  · exact (differentiableAt_log (ne_of_gt (Classical.not_imp.1 hx).1)).differentiableWithinAt

lemma lint_LD {t : ℝ} {Ψ : ℝ × ℝ → ℝ≥0∞} (m : Measurable Ψ) :
    ∫⁻ y in Ioi 0, ∫⁻ z in Ioi 0, (LD t).indicator Ψ (y, z) = ∫⁻ q in LD t, Ψ q := by
  have s : LD t ⊆ Ioi (0:ℝ) ×ˢ Ioi (0:ℝ) := fun q hq => ⟨hq.1, show 0 < q.2 by linarith [hq.2.1, hq.2.2]⟩
  refine (lintegral_prod ((LD t).indicator Ψ) (m.indicator (ll_LD_meas t)).aemeasurable).symm.trans ?_
  rw [Measure.prod_restrict, ← Measure.volume_eq_prod, setLIntegral_indicator (ll_LD_meas t), inter_eq_left.2 s]

/-- the flux equation as `g = B(g,g)` for `g = x^(1+a+b) φ` in log size -/
lemma rep_eq {a b C : ℝ} {φ g : ℝ → ℝ} (p : Pr a b φ) (W : IntegrableOn (Lwt (a, b)) LS) (C0 : 0 ≤ C)
    (hC : ∀ᵐ t ∂volume.restrict (Ioi 0), t ^ (1 + (a + b)) * φ t ≤ C)
    (hg : g = fun v => min (exp v ^ (1 + (a + b)) * φ (exp v)) C) : ∀ᵐ t ∂volume.restrict (Ioi 0),
      φ t = g (log t) * t ^ (-(1 + (a + b))) ∧ g (log t) = LB (a, b) g (log t) := by
  have mφ := p.meas
  have mg : Measurable g := by rw [hg]; fun_prop
  have g0 : ∀ v, 0 ≤ g v := fun v => by rw [hg]; exact le_min (mul_nonneg (rpow_nonneg (exp_pos v).le _) (p.nn _)) C0
  have gC : ∀ v, g v ≤ C := fun v => by rw [hg]; exact min_le_right _ _
  have fg : ∀ᵐ t ∂volume.restrict (Ioi 0), φ t = g (log t) * t ^ (-(1 + (a + b))) := by
    filter_upwards [hC, ae_restrict_mem measurableSet_Ioi] with t ht (t0 : 0 < t)
    rw [hg]; dsimp only
    rw [exp_log t0, min_eq_left ht, rpow_neg t0.le]
    field_simp
  filter_upwards [en_flux p, fg, ae_restrict_mem measurableSet_Ioi] with t e f (t0 : 0 < t)
  refine ⟨f, ?_⟩
  set H : ℝ × ℝ → ℝ := fun q => Lwt (a, b) q * (g (log q.1) * g (log q.2)) with hH
  have mH : Measurable H := by rw [hH]; unfold Lwt; fun_prop
  have E : ENNReal.ofReal (t ^ 2) * ENNReal.ofReal (φ t) = ∫⁻ q in LD t, ENNReal.ofReal (H q) := by
    rw [e, ← lint_LD mH.ennreal_ofReal]
    have mI : Measurable fun q : ℝ × ℝ => if q.1 < t ∧ t < q.1 + q.2 then ENNReal.ofReal (q.1 * kernel a b q.1 q.2) else 0 :=
      en_ite (by fun_prop) (by fun_prop) (by fun_prop) (by unfold kernel; fun_prop)
    have := p.wp.sfin
    refine (env_dens_lint mφ mI.lintegral_prod_right').trans (lintegral_congr_ae ?_)
    filter_upwards [fg, ae_restrict_mem measurableSet_Ioi] with y fy (y0 : 0 < y)
    refine (congrArg _ (env_dens_lint mφ (mI.comp measurable_prodMk_left))).trans
      ((lintegral_const_mul' _ _ ENNReal.ofReal_ne_top).symm.trans (lintegral_congr_ae ?_))
    filter_upwards [fg, ae_restrict_mem measurableSet_Ioi] with z fz (z0 : 0 < z)
    show ENNReal.ofReal (φ y) * (ENNReal.ofReal (φ z) * if y < t ∧ t < y + z then ENNReal.ofReal (y * kernel a b y z) else 0) = _
    by_cases h : y < t ∧ t < y + z
    · rw [if_pos h, indicator_of_mem (show (y, z) ∈ LD t from ⟨y0, h.1, show t - y < z by linarith [h.2]⟩),
        ← ENNReal.ofReal_mul (p.nn z), ← ENNReal.ofReal_mul (p.nn y)]
      refine congrArg _ ?_
      have q1 : ∀ i j, i + j = a + b → y ^ (-j) = y ^ (-(1 + (a + b))) * y * y ^ i := fun i j e => by
        nth_rewrite 3 [← rpow_one y]
        rw [← rpow_add y0, ← rpow_add y0]; congr 1; linarith
      have q2 : ∀ i j, i + j = a + b → z ^ (-1 - j) = z ^ (-(1 + (a + b))) * z ^ i := fun i j e => by
        rw [← rpow_add z0]; congr 1; linarith
      show φ y * (φ z * (y * kernel a b y z)) = (y ^ (-a) * z ^ (-1 - b) + y ^ (-b) * z ^ (-1 - a)) * (g (log y) * g (log z))
      rw [fy, fz, kernel, q1 b a (add_comm b a), q1 a b rfl, q2 a b rfl, q2 b a (add_comm b a)]; ring
    · rw [if_neg h, indicator_of_notMem fun m => h ⟨m.2.1, by linarith [show t - y < z from m.2.2]⟩, mul_zero, mul_zero]
  have n : ∀ q ∈ LD t, 0 ≤ H q := fun q hq => by
    have p1 : 0 < q.1 := hq.1
    have p2 : 0 < q.2 := by linarith [hq.2.1, hq.2.2]
    exact mul_nonneg (by unfold Lwt; positivity) (mul_nonneg (g0 _) (g0 _))
  have i : IntegrableOn H (LD t) := (ll_intD W t0).mul_bdd (c := C * C) (Measurable.aestronglyMeasurable (by fun_prop))
    (ae_of_all _ fun q => by
      rw [Real.norm_of_nonneg (mul_nonneg (g0 _) (g0 _))]; exact mul_le_mul (gC _) (gC _) (g0 _) C0)
  have E2 : t ^ 2 * φ t = ∫ q in LD t, H q := by
    rw [← ENNReal.ofReal_mul (sq_nonneg t), ← ofReal_integral_eq_lintegral_ofReal i
      (ae_restrict_of_forall_mem (ll_LD_meas t) n)] at E
    exact (ENNReal.ofReal_eq_ofReal_iff (mul_nonneg (sq_nonneg t) (p.nn t)) (setIntegral_nonneg (ll_LD_meas t) n)).1 E
  have l : LB (a, b) g (log t) = ∫ q in LS, Lwt (a, b) q * (fun q : ℝ × ℝ => g (log q.1) * g (log q.2)) (t • q) :=
    setIntegral_congr_fun LS_meas fun q hq => by
      simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
      rw [log_mul t0.ne' (LS_pos hq).1.ne', log_mul t0.ne' (LS_pos hq).2.ne']
  rw [l, ll_scale (a, b) t0 (fun q : ℝ × ℝ => g (log q.1) * g (log q.2))]
  have o : t ^ (a + b - 1) * t ^ 2 * t ^ (-(1 + (a + b))) = 1 := by
    rw [← rpow_two, ← rpow_add t0, ← rpow_add t0, show a + b - 1 + 2 + -(1 + (a + b)) = 0 by ring, rpow_zero]
  show _ = t ^ (a + b - 1) * ∫ q in LD t, H q
  rw [← E2, f]
  linear_combination (-g (log t)) * o

lemma LB_bd {q : ℝ × ℝ} (h : 0 < q.2 ∧ q.2 ≤ q.1 ∧ q.1 + q.2 < 1) {g : ℝ → ℝ} (mg : Measurable g) {A : ℝ}
    (g0 : ∀ v, 0 ≤ g v) (gA : ∀ v, g v ≤ A) (v : ℝ) : 0 ≤ LB q g v ∧ LB q g v ≤ A * A * LB q (fun _ => 1) 0 := by
  have A0 := (g0 0).trans (gA 0)
  refine ⟨setIntegral_nonneg LS_meas fun p hp => mul_nonneg (Lwt_nn hp) (mul_nonneg (g0 _) (g0 _)), ?_⟩
  unfold LB
  rw [← integral_const_mul]
  refine setIntegral_mono_on (LB_int h mg (fun x => (abs_of_nonneg (g0 x)).le.trans (gA x)) v)
    ((LB_int h (f := fun _ => 1) measurable_const (C := 1) (by simp) 0).const_mul _) LS_meas fun p hp => ?_
  refine (mul_le_mul_of_nonneg_left (mul_le_mul (gA _) (gA _) (g0 _) A0) (Lwt_nn hp)).trans_eq (by ring)

lemma prof_rep {K : Set (ℝ × ℝ)} (hK : IsCompact K) (h : ∀ q ∈ K, 0 < q.2 ∧ q.2 ≤ q.1 ∧ q.1 + q.2 < 1) :
    ∃ C : NNReal, ∀ q ∈ K, ∀ φ, Pr q.1 q.2 φ → ∃ f : ℝ → ℝ, BSol q C f ∧
      ∀ᵐ x ∂volume.restrict (Ioi 0), φ x = Lc q * f (log x) * x ^ (-1 - q.1 - q.2) := by
  rcases K.eq_empty_or_nonempty with rfl | ne
  · exact ⟨0, fun q hq => absurd hq (notMem_empty q)⟩
  obtain ⟨δ, δ0, hδ⟩ := env_delta hK h
  obtain ⟨A₀, A₀0, hA⟩ := env_uni δ0
  set A := A₀ + 1 with hAd
  have A0 : 0 < A := by linarith
  obtain ⟨m, M, m0, hm⟩ := LB_one_bounds hK ne h
  have M0 : 0 < M := by obtain ⟨q, hq⟩ := ne; linarith [(hm q hq).1, (hm q hq).2]
  obtain ⟨L, L0, hL⟩ := ll_lip hK h (C := M * (A * A * M)) (by positivity)
  refine ⟨⟨max L (M * (A * A * M)), L0.trans (le_max_left _ _)⟩, fun q hq φ p => ?_⟩
  obtain ⟨h1, h2, h3⟩ := hδ q hq
  have hq' := h q hq
  have mφ := p.meas
  set g : ℝ → ℝ := fun v => min (exp v ^ (1 + (q.1 + q.2)) * φ (exp v)) A with hg
  have mg : Measurable g := by fun_prop
  have g0 : ∀ v, 0 ≤ g v := fun v => le_min (mul_nonneg (rpow_nonneg (exp_pos v).le _) (p.nn _)) A0.le
  have E : ∀ᵐ t ∂volume.restrict (Ioi 0), φ t = g (log t) * t ^ (-(1 + (q.1 + q.2))) ∧ g (log t) = LB q g (log t) :=
      rep_eq p (Lwt_int hq') A0.le (by
    filter_upwards [hA q.1 q.2 h1 h2 h3 φ p, ae_restrict_mem measurableSet_Ioi] with t ht (t0 : 0 < t)
    have a := mul_nonneg (rpow_nonneg t0.le (1 + (q.1 + q.2))) (p.nn t)
    have b := mul_le_mul_of_nonneg_left (one_le_pow₀ (by linarith : 1 ≤ 1 + t) : 1 ≤ (1 + t) ^ 3) a
    linarith) hg
  set T := LB q (fun _ => 1) 0 with hT
  have T0 : 0 < T := LB_one_pos hq'
  obtain ⟨-, TM⟩ := hm q hq
  have bG := LB_bd hq' mg g0 fun v => min_le_right _ _
  have mB : Measurable (LB q g) := by
    refine (StronglyMeasurable.integral_prod_right (f := fun v p => Lwt q p * (g (v + log p.1) * g (v + log p.2)))
      (Measurable.stronglyMeasurable ?_)).measurable
    unfold Function.uncurry Lwt; fun_prop
  set f : ℝ → ℝ := fun v => T * LB q g v with hf
  have fg : f =ᵐ[volume] fun v => T * g v := (ae_exp E).mono fun v hv => by
    have := hv.2
    rw [log_exp] at this
    show T * LB q g v = T * g v
    rw [this]
  have ef : ∀ v, f v = Lc q * LB q f v := fun v => by
    have : LB q (fun v => T * g v) v = T * T * LB q g v := by
      unfold LB; rw [← integral_const_mul]; exact integral_congr_ae (ae_of_all _ fun p => by ring)
    rw [LB_congr fg, this, Lc, ← hT, hf]; field_simp
  have bf : ∀ v, 0 ≤ f v ∧ f v ≤ M * (A * A * M) := fun v => ⟨mul_nonneg T0.le (bG v).1,
    mul_le_mul TM ((bG v).2.trans (mul_le_mul_of_nonneg_left TM (by positivity))) (bG v).1 M0.le⟩
  have lf := hL q hq f (mB.const_mul T) (fun v => (abs_of_nonneg (bf v).1).le.trans (bf v).2) ef
  have lf' : ∀ x y, x ≤ y → |f y - f x| ≤ max L (M * (A * A * M)) * (y - x) := fun x y xy => by
    have := lf x (y - x) (sub_nonneg.2 xy)
    rw [add_sub_cancel] at this
    exact this.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (sub_nonneg.2 xy))
  refine ⟨f, ⟨LipschitzWith.of_dist_le_mul fun x y => ?_, fun v => ⟨(bf v).1, (bf v).2.trans (le_max_right _ _)⟩, ef⟩, ?_⟩
  · rw [Real.dist_eq, Real.dist_eq]
    rcases le_total x y with c | c
    · rw [abs_sub_comm, abs_sub_comm x y, abs_of_nonneg (sub_nonneg.2 c)]; exact lf' x y c
    · rw [abs_of_nonneg (sub_nonneg.2 c)]; exact lf' y x c
  · filter_upwards [E] with x hx
    rw [show -1 - q.1 - q.2 = -(1 + (q.1 + q.2)) by ring, hf, Lc, ← hT]
    show φ x = T⁻¹ * (T * LB q g (log x)) * x ^ (-(1 + (q.1 + q.2)))
    rw [← hx.2, inv_mul_cancel_left₀ T0.ne']
    exact hx.1

/-! ### no profile is small on a long window -/
lemma prof_mass {a b : ℝ} {φ : ℝ → ℝ} (p : Pr a b φ) : ∫ x in Ioi 0, x * φ x = 1 := by
  have e := p.mass
  have mφ := p.meas
  rw [Mom, dens, integral_withDensity_eq_integral_toReal_smul (by fun_prop) (ae_of_all _ fun x => ENNReal.ofReal_lt_top)] at e
  rw [← e]
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  simp only [rpow_one, smul_eq_mul, ENNReal.toReal_ofReal (p.nn x)]; ring

lemma rpow_two_le {δ l x : ℝ} (x0 : 0 < x) (h1 : δ ≤ l) (h2 : l ≤ 1 - δ) :
    x ^ (-1 - l) ≤ x ^ (-1 - 0 - δ) + x ^ (-1 - 0 - (1 - δ)) := by
  have a := rpow_nonneg x0.le (-1 - 0 - δ)
  have b := rpow_nonneg x0.le (-1 - 0 - (1 - δ))
  rcases le_total x 1 with c | c
  · linarith [rpow_le_rpow_of_exponent_ge x0 c (show -1 - 0 - (1 - δ) ≤ -1 - l by linarith)]
  · linarith [rpow_le_rpow_of_exponent_le c (show -1 - l ≤ -1 - 0 - δ by linarith)]

lemma prof_large {K : Set (ℝ × ℝ)} (hK : IsCompact K) (h : ∀ q ∈ K, 0 < q.2 ∧ q.2 ≤ q.1 ∧ q.1 + q.2 < 1) (C : NNReal) :
    ∃ R : ℝ, ∀ q ∈ K, ∀ φ f, Pr q.1 q.2 φ → BSol q C f →
      (∀ᵐ x ∂volume.restrict (Ioi 0), φ x = Lc q * f (log x) * x ^ (-1 - q.1 - q.2)) → ∃ t, |t| ≤ R ∧ 1 / 4 ≤ f t := by
  by_contra hc
  push Not at hc
  choose q hq φ f p s r small using fun n : ℕ => hc n
  obtain ⟨Q, QK, σ, F, σm, sF, tF⟩ := BSol.limit hK h hq s fun _ => 0
  simp only [zero_add] at tF
  have F4 : ∀ x, F x ≤ 1 / 4 := fun x => by
    refine le_of_tendsto (tF x) ?_
    filter_upwards [eventually_ge_atTop ⌈|x|⌉₊] with n hn
    refine (small (σ n) _ ?_).le
    exact (Nat.ceil_le.1 hn).trans (Nat.cast_le.2 σm.le_apply)
  obtain ⟨η, _, hη⟩ := BSol.absorb hK h C
  have F0 := sF.zero (h Q QK) (hη Q QK F sF 0 (Or.inr fun v _ => F4 v) 0 le_rfl)
  obtain ⟨δ, δ0, hδ⟩ := env_delta hK h
  obtain ⟨B, hB⟩ := env_bound hK h
  obtain ⟨m, _, m0, hm⟩ := LB_one_bounds hK ⟨Q, QK⟩ h
  have δ1 : δ < 1 := by obtain ⟨a, b, c⟩ := hδ Q QK; linarith
  have ex : ∀ n, ∀ x : ℝ, 0 < x → x ^ (-1 - (q n).1 - (q n).2) ≤ x ^ (-1 - 0 - δ) + x ^ (-1 - 0 - (1 - δ)) := fun n x x0 => by
    obtain ⟨a, b, c⟩ := hδ _ (hq n)
    rw [show -1 - (q n).1 - (q n).2 = -1 - ((q n).1 + (q n).2) by ring]
    exact rpow_two_le x0 (by linarith) c
  have i : ∀ s : ℝ, 0 < s → s < 1 → IntegrableOn (fun x : ℝ => x ^ (1:ℝ) * (1 * x ^ (-1 - 0 - s) * (1 + x) ^ (-3 : ℝ))) (Ioi 0) :=
    fun s s0 s1 => env_int (a := 0) (b := s) (C := 1) (ξ := fun x => 1 * x ^ (-1 - 0 - s) * (1 + x) ^ (-3 : ℝ)) (by fun_prop) (fun x x0 => (abs_of_nonneg (by positivity)).le)
      zero_le_one (by linarith) (by linarith) (by norm_num)
  have lim : Tendsto (fun n => ∫ x in Ioi 0, x * φ (σ n) x) atTop (𝓝 (∫ x in Ioi (0:ℝ), (0:ℝ))) := by
    refine tendsto_integral_of_dominated_convergence (fun x => |B| * (x ^ (1:ℝ) * (1 * x ^ (-1 - 0 - δ) * (1 + x) ^ (-3 : ℝ))
      + x ^ (1:ℝ) * (1 * x ^ (-1 - 0 - (1 - δ)) * (1 + x) ^ (-3 : ℝ))))
      (fun n => (measurable_id.mul (p _).meas).aestronglyMeasurable)
      (((i δ δ0 δ1).add (i (1 - δ) (by linarith) (by linarith))).const_mul _) (fun n => ?_) ?_
    · filter_upwards [hB _ (hq (σ n)) _ (p (σ n)), ae_restrict_mem measurableSet_Ioi] with x hx (x0 : 0 < x)
      rw [norm_of_nonneg (mul_nonneg x0.le ((p _).nn x)), rpow_one]
      have w : (0:ℝ) < (1 + x) ^ (-3 : ℝ) := rpow_pos_of_pos (by linarith) _
      have a := mul_le_mul_of_nonneg_right (mul_le_mul (le_abs_self B) (ex (σ n) x x0) (rpow_nonneg x0.le _) (abs_nonneg B)) w.le
      exact (mul_le_mul_of_nonneg_left (hx.trans a) x0.le).trans_eq (by ring)
    · filter_upwards [ae_all_iff.2 r, ae_restrict_mem measurableSet_Ioi] with x hx (x0 : 0 < x)
      have t := ((tF (log x)).const_mul (x * m⁻¹)).mul_const (x ^ (-1 - 0 - δ) + x ^ (-1 - 0 - (1 - δ)))
      rw [F0, mul_zero, zero_mul] at t
      refine squeeze_zero (fun n => mul_nonneg x0.le ((p _).nn x)) (fun n => ?_) t
      have f0 := ((s (σ n)).bd (log x)).1
      have c0 := (Lc_pos (h _ (hq (σ n)))).le
      have c1 : Lc (q (σ n)) ≤ m⁻¹ := inv_anti₀ m0 (hm _ (hq _)).1
      rw [hx (σ n)]
      refine (mul_le_mul_of_nonneg_left (mul_le_mul (mul_le_mul_of_nonneg_right c1 f0) (ex (σ n) x x0) (rpow_nonneg x0.le _)
        (mul_nonneg (inv_nonneg.2 m0.le) f0)) x0.le).trans_eq (by ring)
  simp only [fun n => prof_mass (p (σ n)), integral_zero] at lim
  exact one_ne_zero (tendsto_nhds_unique tendsto_const_nhds lim)

/-- going left, a solution returns to the level `1/4` within a fixed distance -/
lemma BSol.back {K : Set (ℝ × ℝ)} (hK : IsCompact K) (h : ∀ q ∈ K, 0 < q.2 ∧ q.2 ≤ q.1 ∧ q.1 + q.2 < 1) (C : NNReal) :
    ∃ R : ℝ, ∀ q ∈ K, ∀ F, BSol q C F → ∀ t, 1 / 4 ≤ F t → ∃ u, t - R ≤ u ∧ u < t ∧ 1 / 4 ≤ F u := by
  by_contra hc
  push Not at hc
  choose q hq g s t large small using fun n : ℕ => hc n
  obtain ⟨Q, QK, σ, F, σm, sF, tF⟩ := BSol.limit hK h hq s t
  have F4 : ∀ x < 0, F x ≤ 1 / 4 := fun x hx => by
    refine le_of_tendsto (tF x) ?_
    filter_upwards [eventually_ge_atTop ⌈-x⌉₊] with n hn
    have : -x ≤ σ n := (Nat.ceil_le.1 hn).trans (Nat.cast_le.2 σm.le_apply)
    exact (small (σ n) _ (by linarith) (by linarith)).le
  obtain ⟨η, η0, hη⟩ := BSol.absorb hK h C
  have e := one_div_pos.2 η0
  have F0 := sF.zero (h Q QK) (hη Q QK F sF (-(1 / η) - 1) (Or.inr fun v hv => F4 v (by linarith)) _ le_rfl) 0
  have : 1 / 4 ≤ F 0 := ge_of_tendsto' (tF 0) fun n => by rw [add_zero]; exact large _
  linarith

/-- a value at least `1/4` within distance `R` gives a lower bound -/
lemma BSol.harnack {K : Set (ℝ × ℝ)} (hK : IsCompact K) (h : ∀ q ∈ K, 0 < q.2 ∧ q.2 ≤ q.1 ∧ q.1 + q.2 < 1) (C : NNReal) (R : ℝ) :
    ∃ κ > 0, ∀ q ∈ K, ∀ F, BSol q C F → ∀ v x, |x| ≤ R → 1 / 4 ≤ F (v + x) → κ ≤ F v := by
  by_contra hc
  push Not at hc
  choose q hq g s v x hx large small using fun n : ℕ => hc (1 / ((n:ℝ) + 1)) (by positivity)
  obtain ⟨Q, QK, σ, F, σm, sF, tF⟩ := BSol.limit hK h hq s v
  have F0 := sF.zero (h Q QK) (v₀ := 0) (le_antisymm (le_of_tendsto_of_tendsto' (tF 0)
    (tendsto_one_div_add_atTop_nhds_zero_nat.comp σm.tendsto_atTop) fun n => by rw [add_zero]; exact (small _).le) (sF.bd 0).1)
  obtain ⟨y, _, ρ, ρm, ty⟩ := isCompact_Icc.tendsto_subseq fun n => (abs_le.1 (hx (σ n)) : x (σ n) ∈ Icc (-R) R)
  have t := ((tF y).comp ρm.tendsto_atTop).add ((((ty.sub_const y).abs).const_mul (C:ℝ)))
  rw [F0, sub_self, abs_zero, mul_zero, add_zero] at t
  have : (1:ℝ) / 4 ≤ 0 := ge_of_tendsto' t fun n => by
    have d := (s (σ (ρ n))).lip.dist_le_mul (v (σ (ρ n)) + x (σ (ρ n))) (v (σ (ρ n)) + y)
    rw [Real.dist_eq, Real.dist_eq, add_sub_add_left_eq_sub] at d
    have := large (σ (ρ n))
    simp only [Function.comp_apply]
    linarith [(abs_le.1 d).2]
  norm_num at this

/-- uniform regular representative `f = x^(1+a+b) φ / c` in log size, bounded below on the left -/
lemma left_rep {K : Set (ℝ × ℝ)} (hK : IsCompact K) (h : ∀ q ∈ K, 0 < q.2 ∧ q.2 ≤ q.1 ∧ q.1 + q.2 < 1) :
    ∃ C : NNReal, ∃ δ > (0:ℝ), ∃ V : ℝ, ∀ q ∈ K, ∀ φ, Pr q.1 q.2 φ → ∃ f : ℝ → ℝ,
      LipschitzWith C f ∧ (∀ v, 0 ≤ f v ∧ f v ≤ C) ∧ (∀ v ≤ V, δ ≤ f v) ∧
      (∀ v, f v = Lc q * LB q f v) ∧
      (∀ᵐ x ∂volume.restrict (Ioi 0), φ x = Lc q * f (log x) * x ^ (-1 - q.1 - q.2)) := by
  obtain ⟨C, hC⟩ := prof_rep hK h
  obtain ⟨R, hR⟩ := prof_large hK h C
  obtain ⟨S, hS⟩ := BSol.back hK h C
  obtain ⟨κ, κ0, hκ⟩ := BSol.harnack hK h C S
  refine ⟨C, κ, κ0, -R, fun q hq φ p => ?_⟩
  obtain ⟨f, s, r⟩ := hC q hq φ p
  refine ⟨f, s.lip, s.bd, fun v hv => ?_, s.eq, r⟩
  obtain ⟨t₀, h₀, l₀⟩ := hR q hq φ f p s r
  have cl : IsCompact (Icc v t₀ ∩ {u | 1 / 4 ≤ f u}) := isCompact_Icc.inter_right (isClosed_le continuous_const s.lip.continuous)
  obtain ⟨t, ⟨⟨t1, t2⟩, t3⟩, tm⟩ := cl.exists_isLeast ⟨t₀, ⟨by linarith [(abs_le.1 h₀).1], le_rfl⟩, l₀⟩
  obtain ⟨u, u1, u2, u3⟩ := hS q hq f s t t3
  have uv : u < v := by
    by_contra c
    exact absurd (tm ⟨⟨not_lt.1 c, u2.le.trans t2⟩, u3⟩) (not_le.2 u2)
  exact hκ q hq f s v (t - v) (by rw [abs_of_nonneg (by linarith)]; linarith) (by rw [add_sub_cancel]; exact t3)

/-- every profile is positive almost everywhere -/
theorem env_positive {a b : ℝ} {φ : ℝ → ℝ} (b0 : 0 < b) (hab : b ≤ a) (hs : a + b < 1) (p : Pr a b φ) :
    ∀ᵐ x ∂volume.restrict (Ioi 0), 0 < φ x := by
  have h : ∀ q ∈ ({(a, b)} : Set (ℝ × ℝ)), 0 < q.2 ∧ q.2 ≤ q.1 ∧ q.1 + q.2 < 1 := fun q hq => by
    rw [mem_singleton_iff.1 hq]; exact ⟨b0, hab, hs⟩
  obtain ⟨C, hC⟩ := prof_rep isCompact_singleton h
  obtain ⟨f, s, r⟩ := hC _ rfl φ p
  have c := Lc_pos (h _ rfl)
  have f0 : ∀ v, 0 < f v := fun v => (s.bd v).1.lt_of_ne' fun z => by
    have e : ∫ x in Ioi 0, x * φ x = 0 := integral_eq_zero_of_ae (r.mono fun x hx => by
      show x * φ x = 0
      rw [hx, s.zero (h _ rfl) z]; simp)
    exact zero_ne_one (e.symm.trans (prof_mass p))
  filter_upwards [r, ae_restrict_mem measurableSet_Ioi] with x hx (x0 : 0 < x)
  rw [hx]; exact mul_pos (mul_pos c (f0 _)) (rpow_pos_of_pos x0 _)

end
end Smol1
