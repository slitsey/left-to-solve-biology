import Pos.LeftLimit1
/-! CONTINUATION-SHORT 1: equicontinuity of `B`, and the equation for a profile in log size. -/
open MeasureTheory Set Filter Topology Real Bio.smoluchowski_self_similar_uniqueness
open scoped ENNReal
namespace Smol1
noncomputable section

lemma Lwt_int {q : ℝ × ℝ} (h : 0 < q.2 ∧ q.2 < q.1 ∧ q.1 + q.2 < 1) : IntegrableOn (Lwt q) LS := by
  obtain ⟨b0, ba, s⟩ := h
  have a0 : 0 < q.1 := b0.trans ba
  exact (Lm_int a0.le (by linarith) b0 (by linarith)).add (Lm_int b0.le (by linarith) a0 (by linarith))

/-- exponents in a compact set lie in a box -/
lemma Kbox {K : Set (ℝ × ℝ)} (hK : IsCompact K) (ne : K.Nonempty)
    (h : ∀ q ∈ K, 0 < q.2 ∧ q.2 < q.1 ∧ q.1 + q.2 < 1) :
    ∃ l u : ℝ, 0 < l ∧ l ≤ u ∧ u < 1 ∧ ∀ q ∈ K, l ≤ q.1 ∧ q.1 ≤ u ∧ l ≤ q.2 ∧ q.2 ≤ u := by
  obtain ⟨ql, qlK, hl⟩ := hK.exists_isMinOn ne continuous_snd.continuousOn
  obtain ⟨qu, quK, hu⟩ := hK.exists_isMaxOn ne continuous_fst.continuousOn
  have box : ∀ p ∈ K, ql.2 ≤ p.1 ∧ p.1 ≤ qu.1 ∧ ql.2 ≤ p.2 ∧ p.2 ≤ qu.1 := fun p hp => by
    have a : ql.2 ≤ p.2 := hl hp
    have b : p.1 ≤ qu.1 := hu hp
    have c := (h p hp).2.1
    exact ⟨by linarith, b, a, by linarith⟩
  exact ⟨ql.2, qu.1, (h ql qlK).1, (box _ qlK).2.2.1.trans (box _ qlK).2.2.2,
    by linarith [(h qu quK).1, (h qu quK).2.2], box⟩

/-- `B(1,1)` is bounded above and below on compact sets of exponents -/
lemma LB_one_bounds {K : Set (ℝ × ℝ)} (hK : IsCompact K) (ne : K.Nonempty)
    (h : ∀ q ∈ K, 0 < q.2 ∧ q.2 < q.1 ∧ q.1 + q.2 < 1) :
    ∃ m M : ℝ, 0 < m ∧ ∀ q ∈ K, m ≤ LB q (fun _ => 1) 0 ∧ LB q (fun _ => 1) 0 ≤ M := by
  obtain ⟨l, u, l0, lu, u1, box⟩ := Kbox hK ne h
  have c : ContinuousOn (fun q => LB q (fun _ => (1:ℝ)) 0) K := by
    intro Q hQ
    refine tendsto_iff_seq_tendsto.2 fun x hx => ?_
    obtain ⟨hx1, hx2⟩ := tendsto_nhdsWithin_iff.1 hx
    obtain ⟨N, hN⟩ := eventually_atTop.1 hx2
    refine (tendsto_add_atTop_iff_nat N).1 ?_
    exact LB_tendsto (C := 1) l0 lu u1 (q := fun n => x (n + N)) (fun n => box _ (hN _ (by omega)))
      (hx1.comp (tendsto_add_atTop_nat N)) (f := fun _ _ => (1:ℝ))
      (fun _ => continuous_const) (fun _ _ => by simp) (fun _ => tendsto_const_nhds) 0
  obtain ⟨p, pK, hp⟩ := hK.exists_isMinOn ne c
  obtain ⟨r, rK, hr⟩ := hK.exists_isMaxOn ne c
  exact ⟨_, _, LB_one_pos (h p pK), fun q hq => ⟨hp hq, hr hq⟩⟩

lemma log_null {N : Set ℝ} (hN : volume N = 0) (v : ℝ) :
    volume {u : ℝ | 0 < u ∧ v + log u ∈ N} = 0 := by
  have d : DifferentiableOn ℝ (fun x => exp (x - v)) N := by fun_prop
  refine measure_mono_null ?_ (addHaar_image_eq_zero_of_differentiableOn_of_addHaar_eq_zero volume d hN)
  rintro u ⟨u0, hu⟩
  exact ⟨_, hu, by simp [exp_log u0]⟩

lemma ae_log {f g : ℝ → ℝ} (h : f =ᵐ[volume] g) (v : ℝ) :
    ∀ᵐ u : ℝ, 0 < u → f (v + log u) = g (v + log u) := by
  rw [ae_iff]
  refine measure_mono_null (fun u hu => ?_) (log_null (ae_iff.1 h) v)
  exact ⟨(Classical.not_imp.1 hu).1, (Classical.not_imp.1 hu).2⟩

lemma LS_pos {p : ℝ × ℝ} (hp : p ∈ LS) : 0 < p.1 ∧ 0 < p.2 :=
  ⟨hp.1, lt_trans (by linarith [hp.2.1]) hp.2.2⟩

lemma ae_LS {f g : ℝ → ℝ} (h : f =ᵐ[volume] g) (v : ℝ) :
    ∀ᵐ p ∂volume.restrict LS, f (v + log p.1) = g (v + log p.1) ∧ f (v + log p.2) = g (v + log p.2) := by
  have a := ae_log h v
  have p1 : ∀ᵐ p : ℝ × ℝ, 0 < p.1 → f (v + log p.1) = g (v + log p.1) :=
    Measure.quasiMeasurePreserving_fst.ae a
  have p2 : ∀ᵐ p : ℝ × ℝ, 0 < p.2 → f (v + log p.2) = g (v + log p.2) :=
    Measure.quasiMeasurePreserving_snd.ae a
  rw [ae_restrict_iff' LS_meas]
  filter_upwards [p1, p2] with p a b hp
  exact ⟨a (LS_pos hp).1, b (LS_pos hp).2⟩

lemma LB_congr {f g : ℝ → ℝ} (h : f =ᵐ[volume] g) (q : ℝ × ℝ) (v : ℝ) : LB q f v = LB q g v := by
  refine integral_congr_ae ?_
  filter_upwards [ae_LS h v] with p hp
  rw [hp.1, hp.2]

lemma LB_int {q : ℝ × ℝ} (h : 0 < q.2 ∧ q.2 < q.1 ∧ q.1 + q.2 < 1) {f : ℝ → ℝ} (m : Measurable f) {C : ℝ}
    (bf : ∀ x, |f x| ≤ C) (v : ℝ) :
    IntegrableOn (fun p => Lwt q p * (f (v + log p.1) * f (v + log p.2))) LS := by
  have C0 : 0 ≤ C := (abs_nonneg _).trans (bf 0)
  refine Integrable.mul_bdd (c := C * C) (Lwt_int h)
    (Measurable.aestronglyMeasurable (by fun_prop)) (ae_of_all _ fun p => ?_)
  rw [norm_mul]
  exact mul_le_mul (bf _) (bf _) (norm_nonneg _) C0

/-- the kernel on the whole plane -/
def Lker (q p : ℝ × ℝ) : ℝ := LS.indicator (Lwt q) p
/-- the kernel dilated by `m` -/
def Ldil (q : ℝ × ℝ) (m : ℝ) (p : ℝ × ℝ) : ℝ := (m ^ 2)⁻¹ * Lker q (m⁻¹ • p)

lemma Lker_nn (q p : ℝ × ℝ) : 0 ≤ Lker q p := indicator_nonneg (fun _ => Lwt_nn) _
lemma Ldil_nn (q : ℝ × ℝ) (m : ℝ) (p : ℝ × ℝ) : 0 ≤ Ldil q m p :=
  mul_nonneg (inv_nonneg.2 (sq_nonneg _)) (Lker_nn _ _)
lemma Lker_int {q : ℝ × ℝ} (h : 0 < q.2 ∧ q.2 < q.1 ∧ q.1 + q.2 < 1) : Integrable (Lker q) :=
  (integrable_indicator_iff LS_meas).2 (Lwt_int h)
lemma Lker_tot (q : ℝ × ℝ) : ∫ p, Lker q p = LB q (fun _ => 1) 0 := by
  unfold Lker LB
  rw [integral_indicator LS_meas]
  simp
lemma Ldil_int {q : ℝ × ℝ} (h : 0 < q.2 ∧ q.2 < q.1 ∧ q.1 + q.2 < 1) {m : ℝ} (m0 : 0 < m) :
    Integrable (Ldil q m) :=
  ((Lker_int h).comp_smul (inv_ne_zero m0.ne')).const_mul _
lemma dil_int (F : ℝ × ℝ → ℝ) {m : ℝ} (m0 : 0 < m) : ∫ p, (m ^ 2)⁻¹ * F (m⁻¹ • p) = ∫ p, F p := by
  have d : Module.finrank ℝ (ℝ × ℝ) = 2 := by simp
  rw [integral_const_mul, Measure.integral_comp_inv_smul_of_nonneg volume F m0.le, d, smul_eq_mul,
    inv_mul_cancel_left₀ (pow_ne_zero 2 m0.ne')]

lemma LB_dil (q : ℝ × ℝ) (g : ℝ → ℝ) (τ : ℝ) :
    LB q g τ = ∫ p, Ldil q (exp τ) p * (g (log p.1) * g (log p.2)) := by
  set m := exp τ with hm
  have m0 : 0 < m := exp_pos _
  unfold LB
  rw [← integral_indicator LS_meas]
  show _ = ∫ p, (m ^ 2)⁻¹ * Lker q (m⁻¹ • p) * (g (log p.1) * g (log p.2))
  have e1 : ∫ p, LS.indicator (fun p => Lwt q p * (g (τ + log p.1) * g (τ + log p.2))) p
      = ∫ p, Lker q p * (g (τ + log p.1) * g (τ + log p.2)) := by
    refine integral_congr_ae (ae_of_all _ fun p => ?_)
    exact indicator_mul_left _ _ _
  rw [e1, ← dil_int (fun p => Lker q p * (g (τ + log p.1) * g (τ + log p.2))) m0]
  refine integral_congr_ae (ae_of_all _ fun p => ?_)
  show (m ^ 2)⁻¹ * (Lker q (m⁻¹ • p) * (g (τ + log (m⁻¹ • p).1) * g (τ + log (m⁻¹ • p).2)))
    = (m ^ 2)⁻¹ * Lker q (m⁻¹ • p) * (g (log p.1) * g (log p.2))
  by_cases hp : m⁻¹ • p ∈ LS
  · have a := LS_pos hp
    have mi : 0 < m⁻¹ := inv_pos.2 m0
    have p1 : 0 < p.1 := pos_of_mul_pos_right a.1 mi.le
    have p2 : 0 < p.2 := pos_of_mul_pos_right a.2 mi.le
    have L : ∀ x : ℝ, 0 < x → τ + log (m⁻¹ * x) = log x := fun x x0 => by
      rw [log_mul mi.ne' x0.ne', log_inv, hm, log_exp]; ring
    simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul, L _ p1, L _ p2]
    ring
  · have z : Lker q (m⁻¹ • p) = 0 := indicator_of_notMem hp _
    simp [z]

/-- uniform equicontinuity of `B(g,g)` for bounded `g` -/
lemma LB_equi {K : Set (ℝ × ℝ)} (hK : IsCompact K) (h : ∀ q ∈ K, 0 < q.2 ∧ q.2 < q.1 ∧ q.1 + q.2 < 1)
    (C : ℝ) {e : ℝ} (e0 : 0 < e) : ∃ d > 0, ∀ q ∈ K, ∀ g : ℝ → ℝ, Measurable g → (∀ x, |g x| ≤ C) →
      ∀ τ, |τ| < d → |LB q g τ - LB q g 0| ≤ e := by
  by_contra hc
  push Not at hc
  have H : ∀ n : ℕ, ∃ q ∈ K, ∃ g : ℝ → ℝ, Measurable g ∧ (∀ x, |g x| ≤ C) ∧
      ∃ τ, |τ| < 1 / ((n:ℝ) + 1) ∧ e < |LB q g τ - LB q g 0| := by
    intro n
    obtain ⟨q, hq, g, a, b, τ, c, d⟩ := hc (1 / ((n:ℝ)+1)) (by positivity)
    exact ⟨q, hq, g, a, b, τ, c, d⟩
  choose q hq g mg bg τ hτ far using H
  have C0 : 0 ≤ C := (abs_nonneg _).trans (bg 0 0)
  obtain ⟨l, u, l0, lu, u1, box⟩ := Kbox hK ⟨_, hq 0⟩ h
  obtain ⟨Q, QK, σ, σm, tq⟩ := hK.tendsto_subseq hq
  have tτ : Tendsto (fun n => τ (σ n)) atTop (𝓝 0) := by
    refine squeeze_zero_norm (fun n => (hτ (σ n)).le) ?_
    exact tendsto_one_div_add_atTop_nhds_zero_nat.comp σm.tendsto_atTop
  have tm : Tendsto (fun n => exp (τ (σ n))) atTop (𝓝 1) := by
    have := (continuous_exp.tendsto 0).comp tτ
    rwa [exp_zero] at this
  -- convergence of the totals
  have tot : Tendsto (fun n => LB (q (σ n)) (fun _ => 1) 0) atTop (𝓝 (LB Q (fun _ => 1) 0)) :=
    LB_tendsto (C := 1) l0 lu u1 (fun n => box _ (hq _)) tq (f := fun _ _ => (1:ℝ))
      (fun _ => continuous_const) (fun _ _ => by simp) (fun _ => tendsto_const_nhds) 0
  -- Scheffé
  have sch : ∀ m : ℕ → ℝ, (∀ n, 0 < m n) → Tendsto m atTop (𝓝 1) →
      Tendsto (fun n => ∫ p, ‖Ldil (q (σ n)) (m n) p - Lker Q p‖) atTop (𝓝 0) := by
    intro m m0 m1
    have hQ := h Q QK
    have ptw : ∀ᵐ p : ℝ × ℝ, Tendsto (fun n => Ldil (q (σ n)) (m n) p) atTop (𝓝 (Lker Q p)) := by
      have n1 : ∀ᵐ p : ℝ × ℝ, p.1 ≠ 0 ∧ p.1 ≠ 1 ∧ p.2 ≠ 0 := by
        have a : ∀ᵐ x : ℝ, x ≠ 0 ∧ x ≠ 1 := by
          filter_upwards [Measure.ae_ne volume (0:ℝ), Measure.ae_ne volume (1:ℝ)] with x a b using ⟨a, b⟩
        have b : ∀ᵐ x : ℝ, x ≠ 0 := Measure.ae_ne volume (0:ℝ)
        have a' : ∀ᵐ p : ℝ × ℝ, p.1 ≠ 0 ∧ p.1 ≠ 1 := Measure.quasiMeasurePreserving_fst.ae a
        have b' : ∀ᵐ p : ℝ × ℝ, p.2 ≠ 0 := Measure.quasiMeasurePreserving_snd.ae b
        filter_upwards [a', b'] with p x y using ⟨x.1, x.2, y⟩
      have n2 : ∀ᵐ p : ℝ × ℝ, p.2 ≠ 1 - p.1 := by
        have mm : MeasurableSet {p : ℝ × ℝ | p.2 ≠ 1 - p.1} :=
          (measurableSet_eq_fun measurable_snd (measurable_const.sub measurable_fst)).compl
        rw [Measure.volume_eq_prod]
        exact (Measure.ae_prod_iff_ae_ae mm).2 (ae_of_all _ fun x => Measure.ae_ne volume (1 - x))
      filter_upwards [n1, n2] with p hp h2
      obtain ⟨z1, z2, z3⟩ := hp
      have tp : Tendsto (fun n => (m n)⁻¹ • p) atTop (𝓝 p) := by
        have := (m1.inv₀ one_ne_zero).smul (tendsto_const_nhds (x := p))
        simpa using this
      have t1 : Tendsto (fun n => ((m n)⁻¹ • p).1) atTop (𝓝 p.1) := (continuous_fst.tendsto p).comp tp
      have t2 : Tendsto (fun n => ((m n)⁻¹ • p).2) atTop (𝓝 p.2) := (continuous_snd.tendsto p).comp tp
      have tm2 : Tendsto (fun n => (m n ^ 2)⁻¹) atTop (𝓝 1) := by
        simpa using (m1.pow 2).inv₀ (by norm_num)
      suffices Tendsto (fun n => Lker (q (σ n)) ((m n)⁻¹ • p)) atTop (𝓝 (Lker Q p)) by
        have := tm2.mul this
        rwa [one_mul] at this
      by_cases hL : p ∈ LS
      · have ev : ∀ᶠ n in atTop, (m n)⁻¹ • p ∈ LS := by
          have s := t1.add t2
          filter_upwards [t1.eventually_const_lt hL.1, t1.eventually_lt_const hL.2.1,
            s.eventually_const_lt (show 1 < p.1 + p.2 by linarith [hL.2.2])] with n a b c
          exact ⟨a, b, by linarith⟩
        rw [show Lker Q p = Lwt Q p from indicator_of_mem hL _]
        have w : Tendsto (fun n => Lwt (q (σ n)) ((m n)⁻¹ • p)) atTop (𝓝 (Lwt Q p)) := by
          have e1 : Tendsto (fun n => (q (σ n)).1) atTop (𝓝 Q.1) := (continuous_fst.tendsto Q).comp tq
          have e2 : Tendsto (fun n => (q (σ n)).2) atTop (𝓝 Q.2) := (continuous_snd.tendsto Q).comp tq
          have x1 := (LS_pos hL).1.ne'
          have x2 := (LS_pos hL).2.ne'
          unfold Lwt
          exact ((t1.rpow e1.neg (Or.inl x1)).mul (t2.rpow (tendsto_const_nhds.sub e2) (Or.inl x2))).add
            ((t1.rpow e2.neg (Or.inl x1)).mul (t2.rpow (tendsto_const_nhds.sub e1) (Or.inl x2)))
        refine w.congr' (ev.mono fun n hn => ?_)
        exact (indicator_of_mem hn _).symm
      · have ev : ∀ᶠ n in atTop, (m n)⁻¹ • p ∉ LS := by
          rcases lt_or_gt_of_ne z1 with c | c
          · filter_upwards [t1.eventually_lt_const c] with n a hn
            exact lt_asymm a hn.1
          rcases lt_or_gt_of_ne z2 with d | d
          swap
          · filter_upwards [t1.eventually_const_lt d] with n a hn
            exact lt_asymm a hn.2.1
          have f2 : p.2 < 1 - p.1 := by
            refine lt_of_le_of_ne (not_lt.1 fun f => hL ⟨c, d, f⟩) h2
          filter_upwards [(t1.add t2).eventually_lt_const (show p.1 + p.2 < 1 by linarith)] with n a hn
          have := hn.2.2
          linarith
        rw [show Lker Q p = 0 from indicator_of_notMem hL _]
        exact tendsto_const_nhds.congr' (ev.mono fun n hn => (indicator_of_notMem hn _).symm)
    have iQ := Lker_int hQ
    have iD : ∀ n, Integrable (Ldil (q (σ n)) (m n)) := fun n => Ldil_int (h _ (hq _)) (m0 n)
    have pos : Tendsto (fun n => ∫ p, max (Lker Q p - Ldil (q (σ n)) (m n) p) 0) atTop (𝓝 0) := by
      have z0 : ∫ _ : ℝ × ℝ, (0:ℝ) = 0 := integral_zero _ _
      rw [show 𝓝 (0:ℝ) = 𝓝 (∫ _ : ℝ × ℝ, (0:ℝ)) by rw [z0]]
      refine tendsto_integral_of_dominated_convergence (Lker Q)
        (fun n => ((iQ.sub (iD n)).pos_part).aestronglyMeasurable) iQ (fun n => ae_of_all _ fun p => ?_) ?_
      · rw [Real.norm_of_nonneg (le_max_right _ _)]
        exact max_le (by linarith [Ldil_nn (q (σ n)) (m n) p]) (Lker_nn _ _)
      · filter_upwards [ptw] with p hp
        have := ((tendsto_const_nhds (x := Lker Q p)).sub hp).max (tendsto_const_nhds (x := (0:ℝ)))
        simpa using this
    have eq : ∀ n, ∫ p, ‖Ldil (q (σ n)) (m n) p - Lker Q p‖ =
        2 * (∫ p, max (Lker Q p - Ldil (q (σ n)) (m n) p) 0) +
          (LB (q (σ n)) (fun _ => 1) 0 - LB Q (fun _ => 1) 0) := by
      intro n
      have i1 : Integrable (fun p => max (Lker Q p - Ldil (q (σ n)) (m n) p) 0) := (iQ.sub (iD n)).pos_part
      have pt : ∀ p, ‖Ldil (q (σ n)) (m n) p - Lker Q p‖ =
          2 * max (Lker Q p - Ldil (q (σ n)) (m n) p) 0 + (Ldil (q (σ n)) (m n) p - Lker Q p) := by
        intro p
        rw [Real.norm_eq_abs]
        rcases le_total (Lker Q p) (Ldil (q (σ n)) (m n) p) with c | c
        · rw [abs_of_nonneg (by linarith), max_eq_right (by linarith)]; ring
        · rw [abs_of_nonpos (by linarith), max_eq_left (by linarith)]; ring
      simp only [pt]
      have i3 : Integrable (fun p => Ldil (q (σ n)) (m n) p - Lker Q p) := (iD n).sub iQ
      rw [integral_add (i1.const_mul 2) i3, integral_const_mul, integral_sub (iD n) iQ, ← Lker_tot Q,
        ← Lker_tot (q (σ n))]
      congr 2
      exact dil_int (Lker (q (σ n))) (m0 n)
    simp only [eq]
    have := (pos.const_mul 2).add (tot.sub_const (LB Q (fun _ => 1) 0))
    simpa using this
  have s1 := sch (fun n => exp (τ (σ n))) (fun _ => exp_pos _) tm
  have s2 := sch (fun _ => 1) (fun _ => one_pos) tendsto_const_nhds
  have bound : ∀ n, e ≤ C * C * ((∫ p, ‖Ldil (q (σ n)) (exp (τ (σ n))) p - Lker Q p‖)
      + ∫ p, ‖Ldil (q (σ n)) 1 p - Lker Q p‖) := by
    intro n
    have hq' := h _ (hq (σ n))
    have mG : Measurable (fun p : ℝ × ℝ => g (σ n) (log p.1) * g (σ n) (log p.2)) := by
      have := mg (σ n)
      fun_prop
    have bG : ∀ p : ℝ × ℝ, ‖g (σ n) (log p.1) * g (σ n) (log p.2)‖ ≤ C * C := fun p => by
      rw [norm_mul]; exact mul_le_mul (bg _ _) (bg _ _) (norm_nonneg _) C0
    have iG : ∀ m : ℝ, 0 < m → Integrable (fun p => Ldil (q (σ n)) m p *
        (g (σ n) (log p.1) * g (σ n) (log p.2))) := fun m m0 =>
      (Ldil_int hq' m0).mul_bdd (c := C * C) mG.aestronglyMeasurable (ae_of_all _ bG)
    have iQ := Lker_int (h Q QK)
    have i1 : Integrable (fun p => ‖Ldil (q (σ n)) (exp (τ (σ n))) p - Lker Q p‖) :=
      ((Ldil_int hq' (exp_pos _)).sub iQ).norm
    have i2 : Integrable (fun p => ‖Ldil (q (σ n)) 1 p - Lker Q p‖) := ((Ldil_int hq' one_pos).sub iQ).norm
    refine (far (σ n)).le.trans ?_
    rw [LB_dil, LB_dil (τ := 0), exp_zero, ← integral_sub (iG _ (exp_pos _)) (iG _ one_pos),
      ← integral_add i1 i2, ← integral_const_mul, ← Real.norm_eq_abs]
    refine norm_integral_le_of_norm_le ((i1.add i2).const_mul _) (ae_of_all _ fun p => ?_)
    rw [← sub_mul, norm_mul, mul_comm (C * C)]
    refine mul_le_mul ?_ (bG p) (norm_nonneg _) (by positivity)
    have := norm_sub_le (Ldil (q (σ n)) (exp (τ (σ n))) p - Lker Q p) (Ldil (q (σ n)) 1 p - Lker Q p)
    rwa [sub_sub_sub_cancel_right] at this
  have lim := (s1.add s2).const_mul (C * C)
  rw [add_zero, mul_zero] at lim
  have := ge_of_tendsto lim (Eventually.of_forall bound)
  linarith

end
end Smol1
