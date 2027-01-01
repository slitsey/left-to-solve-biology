import Pos.LeftLimit13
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

/-- translation errors, averaged over a family of shifts, are end errors -/
lemma GoodL.shift {f : ℝ → ℝ} {S : Set ℝ} (mS : MeasurableSet S) {w l L : ℝ → ℝ} {g : ℝ → ℝ → ℝ}
    (cg : ∀ u ∈ S, Continuous (g u)) {M : ℝ} (bg : ∀ u ∈ S, ∀ x, |g u x| ≤ M)
    (wl : IntegrableOn (fun u => w u * l u) S)
    (meas : ∀ N, AEStronglyMeasurable (fun u => w u * ∫ v in (-N)..N, (g u (v + l u) - g u v)) (volume.restrict S))
    (lim : Tendsto f atTop (𝓝 1) → Tendsto f atBot (𝓝 1) →
      ∀ u ∈ S, Tendsto (g u) atTop (𝓝 (L u)) ∧ Tendsto (g u) atBot (𝓝 (L u))) :
    GoodL f (fun N => ∫ u in S, w u * ∫ v in (-N)..N, (g u (v + l u) - g u v)) := by
  have bd : ∀ N : ℝ, ∀ᵐ u ∂volume.restrict S,
      ‖w u * ∫ v in (-N)..N, (g u (v + l u) - g u v)‖ ≤ 2 * M * ‖w u * l u‖ := fun N =>
    (ae_restrict_iff' mS).2 (ae_of_all _ fun u hu => by
      rw [norm_mul, norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, Real.norm_eq_abs]
      refine (mul_le_mul_of_nonneg_left (shift_bound (cg u hu) (bg u hu) N (l u)).2 (abs_nonneg _)).trans_eq ?_
      ring)
  have imaj : IntegrableOn (fun u => 2 * M * ‖w u * l u‖) S := wl.norm.const_mul _
  refine ⟨⟨∫ u in S, 2 * M * ‖w u * l u‖, fun N _ => ?_⟩, fun a b => ?_⟩
  · rw [← Real.norm_eq_abs]; exact norm_integral_le_of_norm_le imaj (bd N)
  have z0 : ∫ _ in S, (0:ℝ) = 0 := integral_zero _ _
  rw [← z0]
  refine tendsto_integral_filter_of_dominated_convergence _ (Eventually.of_forall meas)
    (Eventually.of_forall bd) imaj ((ae_restrict_iff' mS).2 (ae_of_all _ fun u hu => ?_))
  obtain ⟨top, bot⟩ := lim a b u hu
  have mov : ∀ (a : ℝ → ℝ) (fl : Filter ℝ), fl = atTop ∨ fl = atBot → Tendsto (g u) fl (𝓝 (L u)) →
      Tendsto a atTop fl → Tendsto (fun N => ∫ v in (a N)..(a N + l u), g u v) atTop (𝓝 (l u * L u)) := by
    intro a fl hfl hg ha
    have e : ∀ N, (∫ v in (a N)..(a N + l u), g u v) = ∫ t in (0:ℝ)..(l u), g u (a N + t) := fun N => by
      rw [intervalIntegral.integral_comp_add_left, add_zero]
    simp only [e]
    have : (l u * L u) = ∫ _ in (0:ℝ)..(l u), L u := by simp
    rw [this]
    refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence (fun _ => M)
      (Eventually.of_forall fun N => ((cg u hu).comp (continuous_const_add _)).aestronglyMeasurable)
      (Eventually.of_forall fun N => ae_of_all _ fun t _ => bg u hu _) intervalIntegrable_const
      (ae_of_all _ fun t _ => ?_)
    refine hg.comp ?_
    rcases hfl with c | c <;> subst c
    · exact tendsto_atTop_add_const_right _ t ha
    · exact tendsto_atBot_add_const_right _ t ha
  have T := (mov (fun N => N) atTop (Or.inl rfl) top tendsto_id).sub
    (mov (fun N => -N) atBot (Or.inr rfl) bot tendsto_neg_atTop_atBot)
  rw [sub_self] at T
  have := T.const_mul (w u)
  rw [mul_zero] at this
  refine this.congr fun N => ?_
  rw [(shift_bound (cg u hu) (bg u hu) N (l u)).1]

/-- normalised average of translates -/
def Av (K g : ℝ → ℝ) (v : ℝ) : ℝ := (∫ u, K u * g (v + u)) / ∫ u, K u

structure Ker (p : ℝ) (K : ℝ → ℝ) : Prop where
  cont : Continuous K
  pos : ∀ u, 0 < K u
  le : ∀ u, K u ≤ exp (-(p * |u|))

lemma exp_abs_int {p : ℝ} (p0 : 0 < p) : Integrable (fun u : ℝ => exp (-(p * |u|))) ∧
    Integrable (fun u : ℝ => exp (-(p * |u|)) * |u|) := by
  have half : ∀ q : ℝ, 0 < q → Integrable (fun u : ℝ => exp (-(q * |u|))) := by
    intro q q0
    have A : IntegrableOn (fun u : ℝ => exp (-(q * |u|))) (Ioi 0) := by
      refine (exp_neg_integrableOn_Ioi 0 q0).congr_fun (fun u hu => ?_) measurableSet_Ioi
      simp only [abs_of_pos (show (0:ℝ) < u from hu)]; ring_nf
    have B : IntegrableOn (fun u : ℝ => exp (-(q * |u|))) (Iic 0) := by
      have h := integrableOn_exp_mul_Iic q0 0
      refine h.congr_fun (fun u hu => ?_) measurableSet_Iic
      simp only [abs_of_nonpos (show u ≤ (0:ℝ) from hu)]; ring_nf
    have := B.union A
    rwa [Iic_union_Ioi, integrableOn_univ] at this
  refine ⟨half p p0, ((half (p/2) (by positivity)).const_mul (2/p)).mono'
    (Continuous.aestronglyMeasurable (by fun_prop)) (ae_of_all _ fun u => ?_)⟩
  rw [Real.norm_of_nonneg (by positivity)]
  have h := add_one_le_exp (p / 2 * |u|)
  have u0 := abs_nonneg u
  have k : |u| ≤ 2 / p * exp (p/2 * |u|) := by
    rw [div_mul_eq_mul_div, le_div_iff₀ p0]; linarith only [h]
  have := mul_le_mul_of_nonneg_left k (exp_pos (-(p * |u|))).le
  refine this.trans_eq ?_
  have e : exp (-(p * |u|)) * exp (p/2 * |u|) = exp (-(p/2 * |u|)) := by rw [← exp_add]; ring_nf
  rw [← e]; ring

lemma Ker.int {p : ℝ} {K : ℝ → ℝ} (k : Ker p K) (p0 : 0 < p) : Integrable K ∧ Integrable (fun u => K u * |u|) ∧
    0 < ∫ u, K u := by
  have i : Integrable K := (exp_abs_int p0).1.mono' k.cont.aestronglyMeasurable
    (ae_of_all _ fun u => by rw [Real.norm_of_nonneg (k.pos u).le]; exact k.le u)
  refine ⟨i, (exp_abs_int p0).2.mono' (k.cont.mul continuous_abs).aestronglyMeasurable
    (ae_of_all _ fun u => ?_), ?_⟩
  · rw [Real.norm_of_nonneg (mul_nonneg (k.pos u).le (abs_nonneg _))]
    exact mul_le_mul_of_nonneg_right (k.le u) (abs_nonneg _)
  · rw [integral_pos_iff_support_of_nonneg (fun u => (k.pos u).le) i]
    have : Function.support K = univ := eq_univ_of_forall fun u => (k.pos u).ne'
    rw [this]; simp

lemma Av_int {p : ℝ} {K g : ℝ → ℝ} (k : Ker p K) (p0 : 0 < p) (cg : Continuous g) {M : ℝ} (bg : ∀ x, |g x| ≤ M)
    (v : ℝ) : Integrable (fun u => K u * g (v + u)) :=
  (k.int p0).1.mul_bdd (c := M) (cg.comp (continuous_const_add v)).aestronglyMeasurable
    (ae_of_all _ fun _ => bg _)

lemma Av_bounds {p : ℝ} {K g : ℝ → ℝ} (k : Ker p K) (p0 : 0 < p) (cg : Continuous g) {l u : ℝ} (l0 : 0 ≤ l)
    (bg : ∀ x, l ≤ g x ∧ g x ≤ u) : Continuous (Av K g) ∧ ∀ v, l ≤ Av K g v ∧ Av K g v ≤ u := by
  have ab : ∀ x, |g x| ≤ u := fun x => by
    rw [abs_of_nonneg (l0.trans (bg x).1)]; exact (bg x).2
  obtain ⟨iK, _, K0⟩ := k.int p0
  refine ⟨?_, fun v => ?_⟩
  · refine Continuous.div_const ?_ _
    refine continuous_of_dominated (bound := fun x => K x * u)
      (fun v => (Av_int k p0 cg ab v).aestronglyMeasurable) (fun v => ae_of_all _ fun x => ?_)
      (iK.mul_const _) (ae_of_all _ fun x => ?_)
    · rw [norm_mul, Real.norm_of_nonneg (k.pos x).le]
      exact mul_le_mul_of_nonneg_left (ab _) (k.pos x).le
    · exact continuous_const.mul (cg.comp (continuous_id.add continuous_const))
  · unfold Av
    rw [le_div_iff₀ K0, div_le_iff₀ K0, ← integral_const_mul, ← integral_const_mul]
    refine ⟨integral_mono (iK.const_mul _) (Av_int k p0 cg ab v) fun x => ?_,
      integral_mono (Av_int k p0 cg ab v) (iK.const_mul _) fun x => ?_⟩
    · show l * K x ≤ K x * g (v + x)
      rw [mul_comm]; exact mul_le_mul_of_nonneg_left (bg _).1 (k.pos x).le
    · show K x * g (v + x) ≤ u * K x
      rw [mul_comm u]; exact mul_le_mul_of_nonneg_left (bg _).2 (k.pos x).le

/-- `∫ (K g(·+u)/∫K - g)` over `[-N,N]` is an end error -/
lemma GoodL.av {f : ℝ → ℝ} {p : ℝ} {K : ℝ → ℝ} (k : Ker p K) (p0 : 0 < p) (cf : Continuous f) {M : ℝ}
    (bf : ∀ x, |f x| ≤ M) : GoodL f (fun N => ∫ v in (-N)..N, (Av K f v - f v)) := by
  obtain ⟨iK, iKu, K0⟩ := k.int p0
  have G := GoodL.shift (f := f) (S := univ) MeasurableSet.univ (w := fun u => K u / ∫ u, K u) (l := fun u => u)
    (L := fun _ => 1) (g := fun _ => f) (fun _ _ => cf) (M := M) (fun _ _ => bf)
    (by
      rw [integrableOn_univ]
      refine (iKu.div_const (∫ u, K u)).mono' (Continuous.aestronglyMeasurable
        ((k.cont.div_const _).mul continuous_id)) (ae_of_all _ fun u => ?_)
      rw [norm_mul, Real.norm_of_nonneg (div_nonneg (k.pos u).le K0.le), Real.norm_eq_abs, div_mul_eq_mul_div])
    (fun N => by
      refine ((k.cont.div_const _).mul ?_).aestronglyMeasurable
      refine intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
        (f := fun u v => f (v + u) - f v) ?_ _ _
      exact (cf.comp (continuous_snd.add continuous_fst)).sub (cf.comp continuous_snd))
    (fun a b _ _ => ⟨a, b⟩)
  have E : (fun N => ∫ v in (-N)..N, (Av K f v - f v))
      = fun N => ∫ u in univ, (K u / ∫ u, K u) * ∫ v in (-N)..N, (f (v + u) - f v) := by
    funext N
    rw [setIntegral_univ]
    have pt : ∀ v, Av K f v - f v = ∫ u, (K u / ∫ u, K u) * (f (v + u) - f v) := by
      intro v
      have e : ∀ u, (K u / ∫ u, K u) * (f (v + u) - f v)
          = (K u * f (v + u)) / (∫ u, K u) - (K u / ∫ u, K u) * f v := fun u => by ring
      simp only [e]
      rw [integral_sub ((Av_int k p0 cf bf v).div_const _) ((iK.div_const _).mul_const _), integral_div,
        integral_mul_const, integral_div, div_self K0.ne', one_mul]
      rfl
    simp only [pt]
    simp only [← intervalIntegral.integral_const_mul]
    refine MeasureTheory.intervalIntegral_integral_swap ?_
    refine Integrable.mono' (g := fun z : ℝ × ℝ => (K z.2 / ∫ u, K u) * (2 * M)) ?_
      (Continuous.aestronglyMeasurable (by
        have := k.cont
        exact ((this.comp continuous_snd).div_const _).mul
          ((cf.comp (continuous_fst.add continuous_snd)).sub (cf.comp continuous_fst))))
      (ae_of_all _ fun z => ?_)
    · have i1 : Integrable (fun _ : ℝ => (1:ℝ)) (volume.restrict (uIoc (-N) N)) := by
        refine integrableOn_const (μ := volume) (C := (1:ℝ)) ?_
        rw [uIoc]; exact measure_Ioc_lt_top.ne
      have := i1.mul_prod ((iK.div_const (∫ u, K u)).mul_const (2 * M))
      simpa only [one_mul] using this
    · show ‖(K z.2 / ∫ u, K u) * (f (z.1 + z.2) - f z.1)‖ ≤ _
      rw [norm_mul, Real.norm_of_nonneg (div_nonneg (k.pos _).le K0.le), Real.norm_eq_abs]
      refine mul_le_mul_of_nonneg_left ?_ (div_nonneg (k.pos _).le K0.le)
      have := abs_sub (f (z.1 + z.2)) (f z.1)
      linarith only [this, bf (z.1 + z.2), bf z.1]
  rw [E]; exact G

end
end Smol1
