import Pos.LeftLimit5
/-! UNCOMPILED DRAFT. `C¹` regularity of solutions, compactness of translates, reduction of the slope bound. -/
open MeasureTheory Set Filter Topology Real Bio.smoluchowski_self_similar_uniqueness
namespace Smol1
noncomputable section

/-- a subsequence of a bounded equi-Lipschitz sequence converges everywhere -/
lemma lip_sub {C : NNReal} {δ : ℝ} (g : ℕ → ℝ → ℝ) (lg : ∀ n, LipschitzWith C (g n))
    (bg : ∀ n x, δ ≤ g n x ∧ g n x ≤ C) : ∃ (σ : ℕ → ℕ) (F : ℝ → ℝ), StrictMono σ ∧ LipschitzWith C F ∧
      (∀ x, δ ≤ F x ∧ F x ≤ C) ∧ ∀ x, Tendsto (fun n => g (σ n) x) atTop (𝓝 (F x)) := by
  have cpt : IsCompact (univ.pi fun _ : ℚ => Icc δ (C:ℝ)) := isCompact_univ_pi fun _ => isCompact_Icc
  obtain ⟨G, _, σ, σm, tσ⟩ := cpt.tendsto_subseq (x := fun n => fun r : ℚ => g n r)
    (fun n r _ => bg n r)
  have tr : ∀ r : ℚ, Tendsto (fun n => g (σ n) r) atTop (𝓝 (G r)) := fun r =>
    ((continuous_apply r).tendsto _).comp tσ
  have cau : ∀ x : ℝ, CauchySeq (fun n => g (σ n) x) := by
    intro x
    refine Metric.cauchySeq_iff.2 fun e e0 => ?_
    have C1 : (0:ℝ) < C + 1 := by positivity
    obtain ⟨r, r1, r2⟩ := exists_rat_btwn (show x < x + e / (4 * (C + 1)) by
      have : 0 < e / (4 * ((C:ℝ) + 1)) := by positivity
      linarith)
    obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.1 (tr r).cauchySeq (e / 2) (by positivity)
    have near : ∀ n, dist (g n x) (g n r) ≤ e / 4 := fun n => by
      refine ((lg n).dist_le_mul _ _).trans ?_
      have d : dist x (r:ℝ) ≤ e / (4 * (C + 1)) := by
        rw [Real.dist_eq, abs_sub_comm, abs_of_nonneg (by linarith)]; linarith
      refine (mul_le_mul (show (C:ℝ) ≤ C + 1 by linarith) d dist_nonneg C1.le).trans_eq ?_
      field_simp
    refine ⟨N, fun m hm n hn => ?_⟩
    have t := dist_triangle4_right (g (σ m) x) (g (σ n) x) (g (σ m) r) (g (σ n) r)
    linarith [hN m hm n hn, near (σ m), near (σ n)]
  choose F tF using fun x => cauchySeq_tendsto_of_complete (cau x)
  refine ⟨σ, F, σm, LipschitzWith.of_dist_le_mul fun x y =>
    le_of_tendsto ((tF x).dist (tF y)) (Eventually.of_forall fun n => (lg _).dist_le_mul x y), fun x =>
    ⟨ge_of_tendsto (tF x) (Eventually.of_forall fun n => (bg _ _).1),
      le_of_tendsto (tF x) (Eventually.of_forall fun n => (bg _ _).2)⟩, tF⟩

/-- a solution is differentiable, with uniformly continuous bounded derivative -/
lemma sol_C1 {q : ℝ × ℝ} (h : 0 < q.2 ∧ q.2 < q.1 ∧ q.1 + q.2 < 1) {C : NNReal}
    {f : ℝ → ℝ} (lf : LipschitzWith C f) (bf : ∀ v, |f v| ≤ C) (eq : ∀ v, f v = Lc q * LB q f v) :
    (∀ v, HasDerivAt f (deriv f v) v) ∧ (∀ v, |deriv f v| ≤ C) ∧ UniformContinuous (deriv f) := by
  have mf := lf.continuous.measurable
  have md : Measurable (deriv f) := measurable_deriv f
  have C0 : (0:ℝ) ≤ C := C.2
  have bd : ∀ v, |deriv f v| ≤ C := fun v => by
    rw [← Real.norm_eq_abs]; exact norm_deriv_le_of_lipschitz lf
  -- differentiate under the integral
  have key : ∀ v, HasDerivAt (LB q f) (∫ p in LS, Lwt q p * (deriv f (v + log p.1) * f (v + log p.2)
      + f (v + log p.1) * deriv f (v + log p.2))) v := by
    intro v
    have nd : volume {x : ℝ | ¬ DifferentiableAt ℝ f x} = 0 := ae_iff.1 lf.ae_differentiableAt_real
    have good : ∀ᵐ p ∂volume.restrict LS,
        DifferentiableAt ℝ f (v + log p.1) ∧ DifferentiableAt ℝ f (v + log p.2) := by
      have a : ∀ᵐ u : ℝ, 0 < u → DifferentiableAt ℝ f (v + log u) := by
        rw [ae_iff]
        refine measure_mono_null (fun u hu => ?_) (log_null nd v)
        exact ⟨(Classical.not_imp.1 hu).1, (Classical.not_imp.1 hu).2⟩
      have p1 : ∀ᵐ p : ℝ × ℝ, 0 < p.1 → DifferentiableAt ℝ f (v + log p.1) :=
        Measure.quasiMeasurePreserving_fst.ae a
      have p2 : ∀ᵐ p : ℝ × ℝ, 0 < p.2 → DifferentiableAt ℝ f (v + log p.2) :=
        Measure.quasiMeasurePreserving_snd.ae a
      rw [ae_restrict_iff' LS_meas]
      filter_upwards [p1, p2] with p a b hp
      exact ⟨a (LS_pos hp).1, b (LS_pos hp).2⟩
    refine (hasDerivAt_integral_of_dominated_loc_of_lip (μ := volume.restrict LS)
      (F := fun x p => Lwt q p * (f (x + log p.1) * f (x + log p.2)))
      (bound := fun p => Lwt q p * (2 * C * C)) (x₀ := v) (s := univ) univ_mem
      (Eventually.of_forall fun x => (LB_int h mf bf x).aestronglyMeasurable) (LB_int h mf bf v)
      ?_ ?_ ((Lwt_int h).mul_const _) ?_).2
    · unfold Lwt
      exact Measurable.aestronglyMeasurable (by fun_prop)
    · refine (ae_restrict_iff' LS_meas).2 (ae_of_all _ fun p hp => ?_)
      refine LipschitzOnWith.of_dist_le_mul fun x _ y _ => ?_
      have w := Lwt_nn (q := q) hp
      have L : ∀ a : ℝ, |f (x + a) - f (y + a)| ≤ C * |x - y| := fun a => by
        have := lf.dist_le_mul (x + a) (y + a)
        rwa [Real.dist_eq, Real.dist_eq, add_sub_add_right_eq_sub] at this
      rw [Real.coe_nnabs, abs_of_nonneg (show 0 ≤ Lwt q p * (2 * C * C) by positivity),
        Real.dist_eq, Real.dist_eq, ← mul_sub, abs_mul, abs_of_nonneg w, mul_assoc]
      refine mul_le_mul_of_nonneg_left ?_ w
      set A := f (x + log p.1)
      set B := f (x + log p.2)
      set A' := f (y + log p.1) with hA'
      set B' := f (y + log p.2) with hB'
      have e : A * B - A' * B' = (A - A') * B + A' * (B - B') := by ring
      rw [e]
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul, abs_mul]
      have h1 := mul_le_mul (L (log p.1)) (bf (x + log p.2)) (abs_nonneg _) (by positivity)
      have h2 := mul_le_mul (bf (y + log p.1)) (L (log p.2)) (abs_nonneg _) C0
      exact (add_le_add h1 h2).trans_eq (by ring)
    · filter_upwards [good] with p hp
      have a := hp.1.hasDerivAt.comp_add_const v (log p.1)
      have b := hp.2.hasDerivAt.comp_add_const v (log p.2)
      exact (a.mul b).const_mul _
  have df : ∀ v, HasDerivAt f (Lc q * ∫ p in LS, Lwt q p * (deriv f (v + log p.1) * f (v + log p.2)
      + f (v + log p.1) * deriv f (v + log p.2))) v := fun v =>
    ((key v).const_mul (Lc q)).congr_of_eventuallyEq (Eventually.of_forall eq)
  have d1 : ∀ v, HasDerivAt f (deriv f v) v := fun v => (df v).differentiableAt.hasDerivAt
  refine ⟨d1, bd, ?_⟩
  -- polarisation
  set g : ℝ → ℝ := fun x => f x + deriv f x with hg
  have mg : Measurable g := mf.add md
  have bg : ∀ x, |g x| ≤ 2 * C := fun x =>
    (abs_add_le _ _).trans (by linarith [bf x, bd x])
  have pol : ∀ v, deriv f v = Lc q * (LB q g v - LB q f v - LB q (deriv f) v) := by
    intro v
    rw [(df v).deriv]
    congr 1
    have i1 := LB_int h mg bg v
    have i2 := LB_int h mf bf v
    have i3 := LB_int h md bd v
    have i12 : IntegrableOn (fun p => Lwt q p * (g (v + log p.1) * g (v + log p.2))
        - Lwt q p * (f (v + log p.1) * f (v + log p.2))) LS := i1.sub i2
    unfold LB
    rw [← integral_sub i1 i2, ← integral_sub i12 i3]
    congr 1; funext p
    simp only [hg]; ring
  have sh : ∀ (k : ℝ → ℝ) (v τ : ℝ), LB q k (v + τ) = LB q (fun x => k (x + v)) τ := by
    intro k v τ
    unfold LB
    congr 1; funext p
    ring_nf
  have sh0 : ∀ (k : ℝ → ℝ) (v : ℝ), LB q k v = LB q (fun x => k (x + v)) 0 := fun k v => by
    rw [← sh, add_zero]
  refine Metric.uniformContinuous_iff.2 fun e e0 => ?_
  have c0 := Lc_pos h
  have K : ∀ q' ∈ ({q} : Set (ℝ × ℝ)), 0 < q'.2 ∧ q'.2 < q'.1 ∧ q'.1 + q'.2 < 1 := fun q' hq' => by
    rw [mem_singleton_iff.1 hq']; exact h
  set e' := e / (4 * Lc q) with he'
  have e'0 : 0 < e' := by positivity
  obtain ⟨d, d0, hd⟩ := LB_equi isCompact_singleton K (2 * C) e'0
  refine ⟨d, d0, fun x y hxy => ?_⟩
  have E : ∀ k : ℝ → ℝ, Measurable k → (∀ z, |k z| ≤ 2 * C) → |LB q k x - LB q k y| ≤ e' := by
    intro k mk bk
    have := hd q rfl (fun z => k (z + y)) (mk.comp (measurable_add_const _)) (fun z => bk _) (x - y)
      (by rwa [Real.dist_eq] at hxy)
    rwa [← sh, ← sh0, show y + (x - y) = x by ring] at this
  have E1 := E g mg bg
  have E2 := E f mf (fun z => (bf z).trans (by linarith))
  have E3 := E (deriv f) md (fun z => (bd z).trans (by linarith))
  have tri : |(LB q g x - LB q f x - LB q (deriv f) x) - (LB q g y - LB q f y - LB q (deriv f) y)| ≤ 3 * e' := by
    rw [abs_le] at E1 E2 E3 ⊢
    constructor <;> linarith [E1.1, E1.2, E2.1, E2.2, E3.1, E3.2]
  rw [Real.dist_eq, pol x, pol y, ← mul_sub, abs_mul, abs_of_pos c0]
  refine lt_of_le_of_lt (mul_le_mul_of_nonneg_left tri c0.le) ?_
  have : Lc q * (3 * e') = 3 / 4 * e := by rw [he']; field_simp
  rw [this]; linarith

/-- from the derivative bound to the integrated form -/
lemma slope_int {f : ℝ → ℝ} {s : ℝ} (d : ∀ v, HasDerivAt f (deriv f v) v) (h : ∀ v, deriv f v ≤ s * f v)
    (v t : ℝ) (t0 : 0 ≤ t) : f (v + t) ≤ f v * exp (s * t) := by
  have D : ∀ x, HasDerivAt (fun x => f x * exp (-(s * x))) ((deriv f x - s * f x) * exp (-(s * x))) x := by
    intro x
    have e := (((hasDerivAt_id x).const_mul s).neg).exp
    refine ((d x).mul e).congr_deriv ?_
    simp only [Pi.neg_apply, id_eq]; ring
  have A : Antitone (fun x => f x * exp (-(s * x))) := by
    refine antitone_of_hasDerivAt_nonpos D fun x => ?_
    exact mul_nonpos_of_nonpos_of_nonneg (by linarith [h x]) (exp_pos _).le
  have := A (show v ≤ v + t by linarith)
  simp only at this
  have e : exp (-(s * (v + t))) = exp (-(s * v)) * (exp (s * t))⁻¹ := by
    rw [← exp_neg, ← exp_add]; ring_nf
  rw [e] at this
  have p := exp_pos (-(s * v))
  have p' := exp_pos (s * t)
  have : f (v + t) * (exp (s * t))⁻¹ ≤ f v :=
    le_of_mul_le_mul_right (by linarith) p
  rwa [← div_eq_mul_inv, div_le_iff₀ p'] at this

/-- the slope bound, given that a solution with an extremal slope above `1 + (a+b)/4` is impossible -/
lemma slope_of_power {q : ℝ × ℝ} (h : 0 < q.2 ∧ q.2 < q.1 ∧ q.1 + q.2 < 1) {C : NNReal} {δ : ℝ} (δ0 : 0 < δ)
    (power : ∀ (F : ℝ → ℝ) (s : ℝ), LipschitzWith C F → (∀ v, δ ≤ F v ∧ F v ≤ C) →
      (∀ v, F v = Lc q * LB q F v) → 1 + (q.1 + q.2) / 4 < s →
      (∀ v t : ℝ, 0 ≤ t → F (v + t) ≤ F v * exp (s * t)) → HasDerivAt F (s * F 0) 0 → False)
    {f : ℝ → ℝ} (lf : LipschitzWith C f) (bf : ∀ v, δ ≤ f v ∧ f v ≤ C)
    (eq : ∀ v, f v = Lc q * LB q f v) (v t : ℝ) (t0 : 0 ≤ t) :
    f (v + t) ≤ f v * exp ((1 + (q.1 + q.2) / 4) * t) := by
  have a1 : q.1 < 1 := by linarith [h.1, h.2.2]
  have C0 : (0:ℝ) ≤ C := C.2
  have fp : ∀ x, 0 < f x := fun x => δ0.trans_le (bf x).1
  have ab : ∀ x, |f x| ≤ C := fun x => by rw [abs_of_pos (fp x)]; exact (bf x).2
  obtain ⟨d, bd, uc⟩ := sol_C1 h lf ab eq
  refine slope_int d (fun v => ?_) v t t0
  set R := range (fun x => deriv f x / f x) with hR
  have bR : BddAbove R := ⟨C / δ, by
    rintro _ ⟨x, rfl⟩
    exact div_le_div₀ C0 ((le_abs_self _).trans (bd x)) δ0 (bf x).1⟩
  have neR : R.Nonempty := range_nonempty _
  set s := sSup R with hs
  have les : ∀ x, deriv f x ≤ s * f x := fun x => by
    have := le_csSup bR (show deriv f x / f x ∈ R from ⟨x, rfl⟩)
    rwa [div_le_iff₀ (fp x)] at this
  refine (les v).trans (mul_le_mul_of_nonneg_right ?_ (fp v).le)
  by_contra big
  push Not at big
  have H : ∀ n : ℕ, ∃ x, s - 1 / ((n:ℝ) + 1) < deriv f x / f x := by
    intro n
    have p : (0:ℝ) < 1 / ((n:ℝ) + 1) := by positivity
    obtain ⟨_, ⟨x, rfl⟩, hx⟩ := exists_lt_of_lt_csSup neR (show s - 1 / ((n:ℝ) + 1) < sSup R by
      rw [← hs]; linarith)
    exact ⟨x, hx⟩
  choose w hw using H
  set g : ℕ → ℝ → ℝ := fun n x => f (x + w n) with hg
  have lg : ∀ n, LipschitzWith C (g n) := fun n => LipschitzWith.of_dist_le_mul fun x y => by
    simpa [hg, dist_add_right] using lf.dist_le_mul (x + w n) (y + w n)
  obtain ⟨σ, F, σm, lF, bF, tF⟩ := lip_sub g lg (fun n x => bf _)
  have geq : ∀ n x, g n x = Lc q * LB q (g n) x := by
    intro n x
    simp only [hg]
    rw [eq (x + w n)]
    unfold LB
    simp only [add_right_comm]
  have eF : ∀ x, F x = Lc q * LB q F x := by
    intro x
    have : Tendsto (fun n => LB q (g (σ n)) x) atTop (𝓝 (LB q F x)) :=
      LB_tendsto (C := C) (l := q.2) (u := q.1) h.1 h.2.1.le a1 (q := fun _ => q)
        (fun _ => ⟨h.2.1.le, le_rfl, le_rfl, h.2.1.le⟩) tendsto_const_nhds (fun n => (lg _).continuous)
        (fun n y => by
          rw [abs_of_nonneg (show 0 ≤ g (σ n) y from δ0.le.trans (bf _).1)]; exact (bf _).2) tF x
    exact tendsto_nhds_unique (tF x) ((this.const_mul _).congr fun n => (geq _ x).symm)
  have cmp : ∀ x τ : ℝ, 0 ≤ τ → F (x + τ) ≤ F x * exp (s * τ) := fun x τ τ0 =>
    le_of_tendsto_of_tendsto' (tF (x + τ)) ((tF x).mul_const _) fun n => by
      simpa only [hg, add_right_comm] using slope_int d les (x + w (σ n)) τ τ0
  have tsl : Tendsto (fun n => deriv f (w (σ n)) / f (w (σ n))) atTop (𝓝 s) := by
    have low : Tendsto (fun n : ℕ => s - 1 / ((n:ℝ) + 1)) atTop (𝓝 s) := by
      simpa using (tendsto_const_nhds (x := s)).sub tendsto_one_div_add_atTop_nhds_zero_nat
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le (low.comp σm.tendsto_atTop) tendsto_const_nhds
      (fun n => (hw (σ n)).le) (fun n => ?_)
    exact le_csSup bR ⟨w (σ n), rfl⟩
  have t0' : Tendsto (fun n => f (w (σ n))) atTop (𝓝 (F 0)) := by simpa [hg] using tF 0
  have td : Tendsto (fun n => deriv f (w (σ n))) atTop (𝓝 (s * F 0)) :=
    (tsl.mul t0').congr fun n => div_mul_cancel₀ _ (fp _).ne'
  have dF : HasDerivAt F (s * F 0) 0 := by
    rw [hasDerivAt_iff_isLittleO_nhds_zero]
    refine Asymptotics.isLittleO_iff.2 fun e e0 => ?_
    obtain ⟨r, r0, hr⟩ := Metric.uniformContinuous_iff.1 uc e e0
    refine Metric.eventually_nhds_iff.2 ⟨r, r0, fun τ hτ => ?_⟩
    rw [Real.dist_eq, sub_zero] at hτ
    have bound : ∀ n, |f (τ + w (σ n)) - f (w (σ n)) - τ * deriv f (w (σ n))| ≤ e * |τ| := by
      intro n
      set x0 := w (σ n) with hx0
      have D : ∀ x, HasDerivAt (fun x => f (x + x0) - x * deriv f x0) (deriv f (x + x0) - deriv f x0) x := by
        intro x
        have a := (d (x + x0)).comp_add_const x x0
        have b := (hasDerivAt_id x).mul_const (deriv f x0)
        rw [one_mul] at b
        exact a.sub b
      have := (convex_uIcc (0:ℝ) τ).norm_image_sub_le_of_norm_hasDerivWithin_le (C := e)
        (fun x _ => (D x).hasDerivWithinAt) (fun x hx => ?_) left_mem_uIcc right_mem_uIcc
      · simp only [Real.norm_eq_abs, zero_add, zero_mul, sub_zero] at this
        convert this using 2; ring
      · have hx' : |x| ≤ |τ| := by
          have := abs_sub_left_of_mem_uIcc hx
          simpa using this
        have : dist (x + x0) x0 < r := by
          rw [Real.dist_eq, add_sub_cancel_right]; exact lt_of_le_of_lt hx' hτ
        have := hr this
        rw [Real.dist_eq] at this
        rw [Real.norm_eq_abs]; exact this.le
    have lim : Tendsto (fun n => |f (τ + w (σ n)) - f (w (σ n)) - τ * deriv f (w (σ n))|) atTop
        (𝓝 |F τ - F 0 - τ * (s * F 0)|) :=
      (((tF τ).sub t0').sub (td.const_mul τ)).abs
    have := le_of_tendsto lim (Eventually.of_forall bound)
    simpa only [zero_add, smul_eq_mul, Real.norm_eq_abs] using this
  exact power F s lF bF eF big cmp dF

end
end Smol1
