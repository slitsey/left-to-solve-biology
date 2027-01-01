import Pos.inf1_Flux
/-! CONTINUATION-SHORT 2, inequality from (2): `∫ (f-1) ≤` end errors. -/
open MeasureTheory Set Filter Topology Real Bio.smoluchowski_self_similar_uniqueness
namespace Smol1
noncomputable section

/-- an end error: bounded in `N`, and vanishing when `f → 1` at both ends -/
def GoodL (f G : ℝ → ℝ) : Prop := (∃ M : ℝ, ∀ N : ℝ, 0 ≤ N → |G N| ≤ M) ∧
  (Tendsto f atTop (𝓝 1) → Tendsto f atBot (𝓝 1) → Tendsto G atTop (𝓝 0))

lemma GoodL.add {f G H : ℝ → ℝ} (g : GoodL f G) (h : GoodL f H) : GoodL f (fun N => G N + H N) := by
  obtain ⟨⟨M, hM⟩, g2⟩ := g
  obtain ⟨⟨K, hK⟩, h2⟩ := h
  exact ⟨⟨M + K, fun N n => (abs_add_le _ _).trans (add_le_add (hM N n) (hK N n))⟩,
    fun a b => by simpa using (g2 a b).add (h2 a b)⟩

lemma GoodL.mul {f G : ℝ → ℝ} (g : GoodL f G) (c : ℝ) : GoodL f (fun N => c * G N) := by
  obtain ⟨⟨M, hM⟩, g2⟩ := g
  exact ⟨⟨|c| * M, fun N n => by
    rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hM N n) (abs_nonneg _)⟩,
    fun a b => by simpa using (g2 a b).const_mul c⟩

lemma shift_bound {g : ℝ → ℝ} (cg : Continuous g) {M : ℝ} (bg : ∀ x, |g x| ≤ M) (N l : ℝ) :
    (∫ v in (-N)..N, (g (v + l) - g v)) = (∫ v in N..(N + l), g v) - (∫ v in (-N)..(-N + l), g v) ∧
    |∫ v in (-N)..N, (g (v + l) - g v)| ≤ 2 * M * |l| := by
  have i : ∀ a b : ℝ, IntervalIntegrable g volume a b := fun a b => cg.intervalIntegrable a b
  have e : (∫ v in (-N)..N, (g (v + l) - g v))
      = (∫ v in N..(N + l), g v) - (∫ v in (-N)..(-N + l), g v) := by
    rw [intervalIntegral.integral_sub (f := fun v => g (v + l))
      ((cg.comp (continuous_add_const l)).intervalIntegrable _ _) (i _ _),
      intervalIntegral.integral_comp_add_right]
    exact intervalIntegral.integral_interval_sub_interval_comm' (i _ _) (i _ _) (i _ _)
  refine ⟨e, ?_⟩
  have B : ∀ a : ℝ, |∫ v in a..(a + l), g v| ≤ M * |l| := fun a => by
    have := intervalIntegral.norm_integral_le_of_norm_le_const (a := a) (b := a + l) (C := M) (f := g)
      (fun x _ => bg x)
    rwa [add_sub_cancel_left, Real.norm_eq_abs] at this
  rw [e]
  refine (abs_sub _ _).trans ?_
  linarith only [B N, B (-N)]

/-- translation differences averaged over a family of shifts are end errors -/
lemma GoodL.swap {f : ℝ → ℝ} {S : Set ℝ} (mS : MeasurableSet S) {w l L : ℝ → ℝ} {g : ℝ → ℝ → ℝ} {M : ℝ}
    (mw : Measurable w) (ml : Measurable l) (mg : Measurable fun p : ℝ × ℝ => g p.1 p.2)
    (lip : ∀ u ∈ S, ∀ x t, |g u (x + t) - g u x| ≤ M * |t|) (bg : ∀ u ∈ S, ∀ x, |g u x| ≤ M)
    (wl : IntegrableOn (fun u => w u * l u) S)
    (lim : Tendsto f atTop (𝓝 1) → Tendsto f atBot (𝓝 1) →
      ∀ u ∈ S, Tendsto (g u) atTop (𝓝 (L u)) ∧ Tendsto (g u) atBot (𝓝 (L u))) :
    Continuous (fun v => ∫ u in S, w u * (g u (v + l u) - g u v)) ∧
    GoodL f (fun N => ∫ v in (-N)..N, ∫ u in S, w u * (g u (v + l u) - g u v)) := by
  have cg : ∀ u ∈ S, Continuous (g u) := fun u hu => by
    refine continuous_iff_continuousAt.2 fun x => tendsto_iff_norm_sub_tendsto_zero.2 ?_
    refine squeeze_zero (fun _ => norm_nonneg _) (fun y => ?_) (show Tendsto (fun y => M * |y - x|) (𝓝 x) (𝓝 0) from
      (by fun_prop : Continuous fun y => M * |y - x|).tendsto' x 0 (by simp))
    simpa using lip u hu x (y - x)
  have bd : ∀ v, ∀ u ∈ S, ‖w u * (g u (v + l u) - g u v)‖ ≤ M * ‖w u * l u‖ := fun v u hu => by
    rw [norm_mul, norm_mul]
    exact (mul_le_mul_of_nonneg_left (lip u hu v (l u)) (norm_nonneg _)).trans_eq (by simp only [Real.norm_eq_abs]; ring)
  have m2 : Measurable (Function.uncurry fun v u => w u * (g u (v + l u) - g u v)) := by
    have h1 := mg.comp (measurable_snd.prodMk (measurable_fst.add (ml.comp measurable_snd)) : Measurable
      fun p : ℝ × ℝ => (p.2, p.1 + l p.2))
    have h2 := mg.comp (measurable_snd.prodMk measurable_fst : Measurable fun p : ℝ × ℝ => (p.2, p.1))
    exact (mw.comp measurable_snd).mul (h1.sub h2)
  refine ⟨continuous_of_dominated (fun v => (m2.comp measurable_prodMk_left).aestronglyMeasurable)
    (fun v => ae_restrict_of_forall_mem mS (bd v)) (wl.norm.const_mul _) (ae_restrict_of_forall_mem mS fun u hu => by
      have := cg u hu; fun_prop), ?_⟩
  have I : ∀ N : ℝ, Integrable (Function.uncurry fun v u => w u * (g u (v + l u) - g u v))
      ((volume.restrict (uIoc (-N) N)).prod (volume.restrict S)) := fun N => by
    have : IsFiniteMeasure (volume.restrict (uIoc (-N) N)) := by unfold uIoc; infer_instance
    refine ((wl.norm.const_mul M).comp_snd (volume.restrict (uIoc (-N) N))).mono' m2.aestronglyMeasurable ?_
    rw [Measure.ae_prod_iff_ae_ae (measurableSet_le m2.norm (by fun_prop))]
    exact ae_of_all _ fun v => ae_restrict_of_forall_mem mS (bd v)
  set J : ℝ → ℝ → ℝ := fun N u => ∫ v in (-N)..N, w u * (g u (v + l u) - g u v) with hJ
  have sw : ∀ N, ∫ v in (-N)..N, ∫ u in S, w u * (g u (v + l u) - g u v) = ∫ u in S, J N u := fun N =>
    intervalIntegral_integral_swap (I N)
  have bJ : ∀ N, ∀ᵐ u ∂volume.restrict S, ‖J N u‖ ≤ 2 * M * ‖w u * l u‖ := fun N =>
    ae_restrict_of_forall_mem mS fun u hu => by
      simp only [hJ, intervalIntegral.integral_const_mul, norm_mul, Real.norm_eq_abs]
      exact (mul_le_mul_of_nonneg_left (shift_bound (cg u hu) (bg u hu) N (l u)).2 (abs_nonneg _)).trans_eq (by ring)
  have mJ : ∀ N, 0 ≤ N → AEStronglyMeasurable (J N) (volume.restrict S) := fun N n => by
    have := (I N).integral_prod_right.aestronglyMeasurable
    rw [uIoc_of_le (by linarith)] at this
    simpa only [hJ, Function.uncurry_apply_pair, intervalIntegral.integral_of_le (show -N ≤ N by linarith)] using this
  have imaj : IntegrableOn (fun u => 2 * M * ‖w u * l u‖) S := wl.norm.const_mul _
  simp only [sw]
  refine ⟨⟨∫ u in S, 2 * M * ‖w u * l u‖, fun N _ => norm_integral_le_of_norm_le imaj (bJ N)⟩, fun a b => ?_⟩
  rw [← integral_zero ℝ ℝ (μ := volume.restrict S)]
  refine tendsto_integral_filter_of_dominated_convergence _ ((eventually_ge_atTop 0).mono mJ)
    (.of_forall bJ) imaj (ae_restrict_of_forall_mem mS fun u hu => ?_)
  obtain ⟨top, bot⟩ := lim a b u hu
  have mov : ∀ {a : ℝ → ℝ} {F : Filter ℝ}, (∀ t, Tendsto (fun v => v + t) F F) → Tendsto (g u) F (𝓝 (L u)) →
      Tendsto a atTop F → Tendsto (fun N => ∫ v in (a N)..(a N + l u), g u v) atTop (𝓝 (l u * L u)) := by
    intro a F tr hg ha
    have e : ∀ N, (∫ v in (a N)..(a N + l u), g u v) = ∫ t in (0:ℝ)..(l u), g u (a N + t) := fun N => by
      rw [intervalIntegral.integral_comp_add_left, add_zero]
    rw [show l u * L u = ∫ _ in (0:ℝ)..(l u), L u by simp]
    simp only [e]
    exact intervalIntegral.tendsto_integral_filter_of_dominated_convergence (fun _ => M)
      (.of_forall fun N => ((cg u hu).comp (continuous_const_add _)).aestronglyMeasurable)
      (.of_forall fun N => ae_of_all _ fun t _ => bg u hu _) intervalIntegrable_const
      (ae_of_all _ fun t _ => hg.comp ((tr t).comp ha))
  have T := ((mov (fun t => tendsto_atTop_add_const_right _ t tendsto_id) top tendsto_id).sub
    (mov (fun t => tendsto_atBot_add_const_right _ t tendsto_id) bot tendsto_neg_atTop_atBot)).const_mul (w u)
  rw [sub_self, mul_zero] at T
  refine T.congr fun N => ?_
  simp only [hJ, intervalIntegral.integral_const_mul, (shift_bound (cg u hu) (bg u hu) N (l u)).1, id]

/-- normalised average of translates -/
def Av (K g : ℝ → ℝ) (v : ℝ) : ℝ := (∫ u, K u * g (v + u)) / ∫ u, K u

structure Ker (K : ℝ → ℝ) : Prop where
  m : Measurable K
  nn : ∀ u, 0 ≤ K u
  i : Integrable K
  iu : Integrable fun u => K u * |u|
  pos : 0 < ∫ u, K u

lemma exp_abs_int {p : ℝ} (p0 : 0 < p) : Integrable (fun u : ℝ => exp (-(p * |u|))) ∧
    Integrable (fun u : ℝ => exp (-(p * |u|)) * |u|) := by
  have half : ∀ q : ℝ, 0 < q → Integrable (fun u : ℝ => exp (-(q * |u|))) := fun q q0 => by
    have A : IntegrableOn (fun u : ℝ => exp (-(q * |u|))) (Ioi 0) := by
      refine (exp_neg_integrableOn_Ioi 0 q0).congr_fun (fun u hu => ?_) measurableSet_Ioi
      simp only [abs_of_pos (show (0:ℝ) < u from hu)]; ring_nf
    have B : IntegrableOn (fun u : ℝ => exp (-(q * |u|))) (Iic 0) := by
      refine (integrableOn_exp_mul_Iic q0 0).congr_fun (fun u hu => ?_) measurableSet_Iic
      simp only [abs_of_nonpos (show u ≤ (0:ℝ) from hu)]; ring_nf
    have := B.union A
    rwa [Iic_union_Ioi, integrableOn_univ] at this
  refine ⟨half p p0, ((half (p/2) (by positivity)).const_mul (2/p)).mono'
    (Continuous.aestronglyMeasurable (by fun_prop)) (ae_of_all _ fun u => ?_)⟩
  rw [Real.norm_of_nonneg (by positivity)]
  have k : |u| ≤ 2 / p * exp (p/2 * |u|) := by
    rw [div_mul_eq_mul_div, le_div_iff₀ p0]; linarith only [add_one_le_exp (p / 2 * |u|), abs_nonneg u]
  refine (mul_le_mul_of_nonneg_left k (exp_pos (-(p * |u|))).le).trans_eq ?_
  have e : exp (-(p * |u|)) * exp (p/2 * |u|) = exp (-(p/2 * |u|)) := by rw [← exp_add]; ring_nf
  rw [← e]; ring

lemma Ker.of {p : ℝ} {K : ℝ → ℝ} (p0 : 0 < p) (m : Measurable K) (nn : ∀ u, 0 ≤ K u)
    (le : ∀ u, K u ≤ exp (-(p * |u|))) (pos : 0 < ∫ u, K u) : Ker K := by
  refine ⟨m, nn, (exp_abs_int p0).1.mono' m.aestronglyMeasurable (ae_of_all _ fun u => ?_),
    (exp_abs_int p0).2.mono' (m.mul measurable_id.abs).aestronglyMeasurable (ae_of_all _ fun u => ?_), pos⟩
  · rw [Real.norm_of_nonneg (nn u)]; exact le u
  · rw [Real.norm_of_nonneg (mul_nonneg (nn u) (abs_nonneg _))]
    exact mul_le_mul_of_nonneg_right (le u) (abs_nonneg _)

lemma Av_int {K g : ℝ → ℝ} (k : Ker K) (cg : Continuous g) {M : ℝ} (bg : ∀ x, |g x| ≤ M)
    (v : ℝ) : Integrable (fun u => K u * g (v + u)) :=
  k.i.mul_bdd (c := M) (cg.comp (continuous_const_add v)).aestronglyMeasurable (ae_of_all _ fun _ => bg _)

lemma Av_bounds {K g : ℝ → ℝ} (k : Ker K) (cg : Continuous g) {l u : ℝ} (l0 : 0 ≤ l)
    (bg : ∀ x, l ≤ g x ∧ g x ≤ u) : Continuous (Av K g) ∧ ∀ v, l ≤ Av K g v ∧ Av K g v ≤ u := by
  have ab : ∀ x, |g x| ≤ u := fun x => by rw [abs_of_nonneg (l0.trans (bg x).1)]; exact (bg x).2
  refine ⟨(continuous_of_dominated (bound := fun x => K x * u)
      (fun v => (Av_int k cg ab v).aestronglyMeasurable) (fun v => ae_of_all _ fun x => ?_)
      (k.i.mul_const _) (ae_of_all _ fun x => by fun_prop)).div_const _, fun v => ?_⟩
  · rw [norm_mul, Real.norm_of_nonneg (k.nn x)]; exact mul_le_mul_of_nonneg_left (ab _) (k.nn x)
  · unfold Av
    rw [le_div_iff₀ k.pos, div_le_iff₀ k.pos, ← integral_const_mul, ← integral_const_mul]
    refine ⟨integral_mono (k.i.const_mul _) (Av_int k cg ab v) fun x => ?_,
      integral_mono (Av_int k cg ab v) (k.i.const_mul _) fun x => ?_⟩
    · show l * K x ≤ K x * g (v + x)
      rw [mul_comm]; exact mul_le_mul_of_nonneg_left (bg _).1 (k.nn x)
    · show K x * g (v + x) ≤ u * K x
      rw [mul_comm u]; exact mul_le_mul_of_nonneg_left (bg _).2 (k.nn x)

/-- averages keep the limit `1` along a filter preserved by translation -/
lemma Av_lim {K g : ℝ → ℝ} (k : Ker K) (cg : Continuous g) {M : ℝ} (bg : ∀ x, |g x| ≤ M) {F : Filter ℝ}
    [F.IsCountablyGenerated] (t : ∀ c : ℝ, Tendsto (fun v => g (v + c)) F (𝓝 1)) (c : ℝ) :
    Tendsto (fun v => Av K g (v + c)) F (𝓝 1) := by
  have h : Tendsto (fun v => ∫ u, K u * g (v + c + u)) F (𝓝 (∫ u, K u * 1)) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun u => K u * M)
      (.of_forall fun v => (Av_int k cg bg _).aestronglyMeasurable)
      (.of_forall fun v => ae_of_all _ fun u => ?_) (k.i.mul_const M)
      (ae_of_all _ fun u => by simpa only [add_assoc] using (t (c + u)).const_mul (K u))
    rw [norm_mul, Real.norm_of_nonneg (k.nn u)]; exact mul_le_mul_of_nonneg_left (bg _) (k.nn u)
  simp only [mul_one] at h
  simpa only [Av, div_self k.pos.ne'] using h.div_const (∫ u, K u)

/-- `∫ (Av K f - f)` over `[-N,N]` is an end error -/
lemma GoodL.av {f : ℝ → ℝ} {K : ℝ → ℝ} (k : Ker K) {C : NNReal} (lf : LipschitzWith C f)
    (bf : ∀ x, |f x| ≤ C) : GoodL f (fun N => ∫ v in (-N)..N, (Av K f v - f v)) := by
  have G := (GoodL.swap (f := f) (S := univ) .univ (L := fun _ => 1) (g := fun _ => f) (M := C) k.m measurable_id
    (lf.continuous.measurable.comp measurable_snd) (fun _ _ x t => by
      simpa [Real.dist_eq] using lf.dist_le_mul (x + t) x) (fun _ _ => bf) (k.iu.mono'
      (k.m.mul measurable_id).aestronglyMeasurable (ae_of_all _ fun u => by
        change ‖K u * u‖ ≤ _; rw [norm_mul, Real.norm_of_nonneg (k.nn u)]; exact le_rfl)).integrableOn
    (fun a b _ _ => ⟨a, b⟩)).2.mul (∫ u, K u)⁻¹
  convert G using 2 with N
  rw [← intervalIntegral.integral_const_mul]
  congr 1; funext v
  rw [setIntegral_univ]
  simp only [mul_sub, id]
  rw [integral_sub (Av_int k lf.continuous bf v) (k.i.mul_const _), integral_mul_const, mul_sub, ← mul_assoc,
    inv_mul_cancel₀ k.pos.ne', one_mul, inv_mul_eq_div]
  rfl

end
end Smol1
