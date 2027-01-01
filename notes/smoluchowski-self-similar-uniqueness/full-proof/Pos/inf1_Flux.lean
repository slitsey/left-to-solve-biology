import Pos.LeftLimit2
import Pos.LeftLimit19
/-! The differentiated flux equation: both parents are cut at a common lower size, the flux is differentiated
by Fubini and one shear, and the cut is removed by domination. -/
open MeasureTheory Set Filter Topology Real Bio.smoluchowski_self_similar_uniqueness
namespace Smol1
noncomputable section

/-! ### solutions -/
/-- a solution, with its bounds -/
structure LSol (q : ℝ × ℝ) (f : ℝ → ℝ) (δ : ℝ) (C : NNReal) : Prop where
  h : 0 < q.2 ∧ q.2 ≤ q.1 ∧ q.1 + q.2 < 1
  lf : LipschitzWith C f
  d0 : 0 < δ
  b : ∀ v, δ ≤ f v ∧ f v ≤ C
  eq : ∀ v, f v = Lc q * LB q f v

lemma LSol.cont {q : ℝ × ℝ} {f : ℝ → ℝ} {δ : ℝ} {C : NNReal} (s : LSol q f δ C) : Continuous f := s.lf.continuous
lemma LSol.pos {q : ℝ × ℝ} {f : ℝ → ℝ} {δ : ℝ} {C : NNReal} (s : LSol q f δ C) (v : ℝ) : 0 < f v :=
  s.d0.trans_le (s.b v).1
lemma LSol.abs {q : ℝ × ℝ} {f : ℝ → ℝ} {δ : ℝ} {C : NNReal} (s : LSol q f δ C) (v : ℝ) : |f v| ≤ C := by
  rw [abs_of_pos (s.pos v)]; exact (s.b v).2

lemma LSol.one {q : ℝ × ℝ} {f : ℝ → ℝ} {δ : ℝ} {C : NNReal} (s : LSol q f δ C) : LSol q (fun _ => 1) 1 1 :=
  ⟨s.h, (LipschitzWith.const 1).weaken zero_le_one, one_pos, fun _ => ⟨le_rfl, le_rfl⟩, fun _ =>
    (inv_mul_cancel₀ (LB_one_pos s.h).ne').symm⟩

lemma LB_scale (q : ℝ × ℝ) (f : ℝ → ℝ) {x : ℝ} (x0 : 0 < x) :
    LB q f (log x) = x ^ (q.1 + q.2 - 1) * ∫ p in LD x, Lwt q p * (f (log p.1) * f (log p.2)) := by
  rw [← ll_scale q x0 (fun p => f (log p.1) * f (log p.2))]
  refine setIntegral_congr_fun LS_meas fun p hp => ?_
  have p2 : 0 < p.2 := by linarith only [hp.2.1, hp.2.2]
  simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul, log_mul x0.ne' hp.1.ne', log_mul x0.ne' p2.ne']

lemma LSol.scale {q : ℝ × ℝ} {f : ℝ → ℝ} {δ : ℝ} {C : NNReal} (s : LSol q f δ C) {x : ℝ} (x0 : 0 < x) :
    f (log x) = Lc q * (x ^ (q.1 + q.2 - 1) * ∫ p in LD x, Lwt q p * (f (log p.1) * f (log p.2))) := by
  rw [s.eq, LB_scale q f x0]

lemma lip_add {C : NNReal} {f : ℝ → ℝ} (lf : LipschitzWith C f) (v : ℝ) : LipschitzWith C (fun x => f (v + x)) :=
  .of_dist_le_mul fun x y => by simpa only [dist_add_left] using lf.dist_le_mul (v + x) (v + y)

/-! ### Fubini and one shear -/
lemma cut_flux {F : ℝ × ℝ → ℝ} (i : Integrable F) (p : ∀ z, F z ≠ 0 → 0 < z.1 ∧ 0 < z.2) :
    Integrable (fun t => (∫ z, F (t, z)) - ∫ y, F (y, t - y)) ∧
    ∀ x, ∫ z in LD x, F z = ∫ t in Iic x, ((∫ z, F (t, z)) - ∫ y, F (y, t - y)) := by
  have i' : Integrable F (volume.prod volume) := i
  have sh := measurePreserving_prod_sub_swap (volume : Measure ℝ) (volume : Measure ℝ)
  have iG : Integrable (fun z : ℝ × ℝ => F (z.2, z.1 - z.2)) (volume.prod volume) := sh.integrable_comp_of_integrable i'
  have i1 := i'.integral_prod_left
  have i2 := iG.integral_prod_left
  refine ⟨i1.sub i2, fun x => ?_⟩
  have A : ∫ z in Iio x ×ˢ univ, F z = ∫ t in Iic x, ∫ z, F (t, z) := by
    rw [integral_Iic_eq_integral_Iio]
    exact (setIntegral_prod F (s := Iio x) (t := univ) i'.integrableOn).trans (by simp only [Measure.restrict_univ])
  have mS : MeasurableSet {z : ℝ × ℝ | z.1 + z.2 ≤ x} := measurableSet_le (by fun_prop) measurable_const
  have B : ∫ z in {z : ℝ × ℝ | z.1 + z.2 ≤ x}, F z = ∫ t in Iic x, ∫ y, F (y, t - y) := by
    have m := setIntegral_map (g := fun z : ℝ × ℝ => (z.2, z.1 - z.2)) (f := F) (μ := volume.prod volume) mS
      (by rw [sh.map_eq]; exact i'.1) sh.measurable.aemeasurable
    rw [sh.map_eq] at m
    have e : (fun z : ℝ × ℝ => (z.2, z.1 - z.2)) ⁻¹' {z : ℝ × ℝ | z.1 + z.2 ≤ x} = Iic x ×ˢ univ := by
      ext z; simp
    rw [e] at m
    refine m.trans ?_
    simpa only [Measure.restrict_univ] using
      setIntegral_prod (fun z : ℝ × ℝ => F (z.2, z.1 - z.2)) (s := Iic x) (t := univ) iG.integrableOn
  have mU : MeasurableSet (Iio x ×ˢ (univ : Set ℝ)) := measurableSet_Iio.prod .univ
  rw [integral_sub i1.integrableOn i2.integrableOn, ← A, ← B, ← integral_indicator (ll_LD_meas x),
    ← integral_indicator mU, ← integral_indicator mS, ← integral_sub (i.indicator mU) (i.indicator mS)]
  refine integral_congr_ae (ae_of_all _ fun z => ?_)
  classical
  by_cases h : F z = 0
  · simp only [indicator_apply, h, ite_self, sub_zero]
  obtain ⟨y0, z0⟩ := p z h
  have e1 : z ∈ LD x ↔ z.1 < x ∧ x < z.1 + z.2 := ⟨fun h => ⟨h.2.1, by linarith only [h.2.2]⟩, fun h => ⟨y0, h.1, by
    linarith only [h.2]⟩⟩
  have e2 : z ∈ Iio x ×ˢ (univ : Set ℝ) ↔ z.1 < x := ⟨fun h => h.1, fun h => ⟨h, trivial⟩⟩
  have e3 : z ∈ {z : ℝ × ℝ | z.1 + z.2 ≤ x} ↔ z.1 + z.2 ≤ x := Iff.rfl
  simp only [indicator_apply, e1, e2, e3]
  rcases le_or_gt (z.1 + z.2) x with c | c
  · rw [if_neg (fun h => not_lt.2 c h.2), if_pos (by linarith only [c, z0]), if_pos c, sub_self]
  · rw [if_neg (not_le.2 c), sub_zero]
    simp only [c, and_true]

/-! ### the differentiated kernel -/
/-- the outgoing part minus the incoming part, the latter symmetrised to parents below `1/2` -/
def RTk (q : ℝ × ℝ) (f : ℝ → ℝ) (u : ℝ) : ℝ :=
  Lka q u * (f 0 * f (log u)) - (Ioo 0 (1/2)).indicator (fun u => Lk q u * (f (log (1 - u)) * f (log u))) u
def RT (q : ℝ × ℝ) (f : ℝ → ℝ) : ℝ := ∫ u in Ioi 0, RTk q f u

lemma Lka_int {q : ℝ × ℝ} (h : 0 < q.2 ∧ q.2 ≤ q.1 ∧ q.1 + q.2 < 1) {d : ℝ} (d0 : 0 < d) :
    IntegrableOn (Lka q) (Ioi d) :=
  (integrableOn_Ioi_rpow_of_lt (by linarith only [h.1, h.2.1]) d0).add
    (integrableOn_Ioi_rpow_of_lt (by linarith only [h.1]) d0)

lemma RTk_meas (q : ℝ × ℝ) {f : ℝ → ℝ} (mf : Measurable f) : Measurable (RTk q f) := by
  unfold RTk Lka Lk
  exact Measurable.sub (by fun_prop) (Measurable.indicator (by fun_prop) measurableSet_Ioo)

/-- one majorant for all Lipschitz functions with given bounds -/
lemma RTk_dom {q : ℝ × ℝ} (h : 0 < q.2 ∧ q.2 ≤ q.1 ∧ q.1 + q.2 < 1) (C : NNReal) :
    ∃ M : ℝ → ℝ, IntegrableOn M (Ioi 0) ∧ (∀ u ∈ Ioi (0:ℝ), 0 ≤ M u) ∧
      ∀ f : ℝ → ℝ, LipschitzWith C f → (∀ x, |f x| ≤ C) → ∀ u ∈ Ioi (0:ℝ), ‖RTk q f u‖ ≤ M u := by
  have C0 : (0:ℝ) ≤ C := C.2
  obtain ⟨b0, ba, hl⟩ := h
  have h : 0 < q.2 ∧ q.2 ≤ q.1 ∧ q.1 + q.2 < 1 := ⟨b0, ba, hl⟩
  set M : ℝ → ℝ := fun u => (Ioo 0 (1/2)).indicator (fun u => 32 * (C:ℝ) ^ 2 * u ^ (-q.1)) u
    + (Ici (1/2)).indicator (fun u => (C:ℝ) ^ 2 * Lka q u) u with hM
  have key : ∀ f : ℝ → ℝ, LipschitzWith C f → (∀ x, |f x| ≤ C) → ∀ u ∈ Ioi (0:ℝ), ‖RTk q f u‖ ≤ M u := by
    intro f lf bf u u0
    have u0 : 0 < u := u0
    have BB := mul_le_mul (bf 0) (bf (log u)) (abs_nonneg _) C0
    rw [Real.norm_eq_abs]
    rcases lt_or_ge u (1/2) with u1 | u1
    · obtain ⟨k0, -, -, k8, -, kk⟩ := Lk_facts h u0 u1
      have l : |f 0 - f (log (1 - u))| ≤ C * (2 * u) := by
        have := lf.dist_le_mul 0 (log (1 - u))
        rw [Real.dist_eq, Real.dist_eq, zero_sub, abs_neg] at this
        exact this.trans (mul_le_mul_of_nonneg_left (qb b0 (by linarith) u0 u1.le).2.2.2 C0)
      have m : u ∈ Ioo (0:ℝ) (1/2) := ⟨u0, u1⟩
      simp only [RTk, hM, indicator_of_mem m, indicator_of_notMem (show u ∉ Ici (1/2:ℝ) from not_le.2 u1), add_zero]
      have e : Lka q u * (f 0 * f (log u)) - Lk q u * (f (log (1 - u)) * f (log u))
          = (Lka q u - Lk q u) * (f 0 * f (log u)) + Lk q u * (f (log u) * (f 0 - f (log (1 - u)))) := by ring
      rw [e]
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul, abs_mul, abs_mul, abs_mul, abs_of_pos k0]
      have P := rpow_nonneg u0.le (-q.1)
      have P' := rpow_nonneg u0.le (-1 - q.1)
      have h1 := mul_le_mul kk BB (by positivity) (by positivity)
      have h2 := mul_le_mul k8 (mul_le_mul (bf (log u)) l (abs_nonneg _) C0) (by positivity) (by positivity)
      have D := rpow_drop u0 q.1
      linear_combination h1 + h2 + 16 * (C:ℝ) ^ 2 * D
    · simp only [RTk, hM, indicator_of_notMem (show u ∉ Ioo (0:ℝ) (1/2) from fun h => not_lt.2 u1 h.2),
        indicator_of_mem (show u ∈ Ici (1/2:ℝ) from u1), sub_zero, zero_add]
      have k : 0 ≤ Lka q u := by unfold Lka; positivity
      rw [abs_mul, abs_mul, abs_of_nonneg k]
      exact (mul_le_mul_of_nonneg_left BB k).trans_eq (by ring)
  refine ⟨M, Integrable.add ?_ ?_, fun u hu => (norm_nonneg _).trans (key (fun _ => 0)
    ((LipschitzWith.const 0).weaken zero_le) (fun _ => by rw [abs_zero]; exact C0) u hu), key⟩
  · exact (IntegrableOn.integrable_indicator (f := fun u => 32 * (C:ℝ) ^ 2 * u ^ (-q.1))
      (((intervalIntegral.integrableOn_Ioo_rpow_iff (by norm_num)).2 (by linarith)).const_mul _) measurableSet_Ioo).integrableOn
  · exact (IntegrableOn.integrable_indicator (f := fun u => (C:ℝ) ^ 2 * Lka q u) (((Lka_int h (show (0:ℝ) < 1/4 by
      norm_num)).mono_set (Ici_subset_Ioi.2 (by norm_num))).const_mul _) measurableSet_Ici).integrableOn

lemma RTk_int {q : ℝ × ℝ} (h : 0 < q.2 ∧ q.2 ≤ q.1 ∧ q.1 + q.2 < 1) {C : NNReal} {f : ℝ → ℝ} (lf : LipschitzWith C f)
    (bf : ∀ x, |f x| ≤ C) : IntegrableOn (RTk q f) (Ioi 0) := by
  obtain ⟨M, iM, -, hM⟩ := RTk_dom h C
  exact iM.mono' (RTk_meas q lf.continuous.measurable).aestronglyMeasurable
    (ae_restrict_of_forall_mem measurableSet_Ioi (hM f lf bf))

/-- pointwise limits pass through the differentiated kernel -/
lemma RT_lim {q : ℝ × ℝ} (h : 0 < q.2 ∧ q.2 ≤ q.1 ∧ q.1 + q.2 < 1) {C : NNReal} {ι : Type} {l : Filter ι}
    [l.IsCountablyGenerated] {g : ι → ℝ → ℝ} {G : ℝ → ℝ} (lg : ∀ i, LipschitzWith C (g i)) (bg : ∀ i x, |g i x| ≤ C)
    (t : ∀ x, Tendsto (fun i => g i x) l (𝓝 (G x))) : Tendsto (fun i => RT q (g i)) l (𝓝 (RT q G)) := by
  obtain ⟨M, iM, -, hM⟩ := RTk_dom h C
  refine tendsto_integral_filter_of_dominated_convergence M
    (.of_forall fun i => (RTk_meas q (lg i).continuous.measurable).aestronglyMeasurable)
    (.of_forall fun i => ae_restrict_of_forall_mem measurableSet_Ioi (hM _ (lg i) (bg i))) iM (ae_of_all _ fun u => ?_)
  unfold RTk
  refine (((t 0).mul (t _)).const_mul _).sub ?_
  by_cases hu : u ∈ Ioo (0:ℝ) (1/2)
  · simp only [indicator_of_mem hu]; exact ((t _).mul (t _)).const_mul _
  · simp only [indicator_of_notMem hu]; exact tendsto_const_nhds

/-- removing the cut -/
lemma RTk_cut {q : ℝ × ℝ} (h : 0 < q.2 ∧ q.2 ≤ q.1 ∧ q.1 + q.2 < 1) {C : NNReal} {f : ℝ → ℝ} (lf : LipschitzWith C f)
    (bf : ∀ x, |f x| ≤ C) : Tendsto (fun d => ∫ u in Ioi d, RTk q f u) (𝓝[>] 0) (𝓝 (RT q f)) := by
  have i := RTk_int h lf bf
  have e : ∀ᶠ d in 𝓝[>] (0:ℝ), ∫ u in Ioi 0, (Ioi d).indicator (RTk q f) u = ∫ u in Ioi d, RTk q f u := by
    filter_upwards [self_mem_nhdsWithin] with d hd
    rw [setIntegral_indicator measurableSet_Ioi, inter_eq_right.2 (Ioi_subset_Ioi (le_of_lt hd))]
  refine Tendsto.congr' e (tendsto_integral_filter_of_dominated_convergence (fun u => ‖RTk q f u‖)
    (.of_forall fun d => i.1.indicator measurableSet_Ioi)
    (.of_forall fun d => ae_of_all _ fun u => norm_indicator_le_norm_self _ _) i.norm
    (ae_restrict_of_forall_mem measurableSet_Ioi fun u hu => tendsto_const_nhds.congr' ?_))
  filter_upwards [Ioo_mem_nhdsGT (show (0:ℝ) < u from hu)] with d hd
  exact (indicator_of_mem (show u ∈ Ioi d from hd.2) _).symm

/-- the cut kernel before symmetrising the incoming part -/
lemma RTk_half {q : ℝ × ℝ} (h : 0 < q.2 ∧ q.2 ≤ q.1 ∧ q.1 + q.2 < 1) {C : NNReal} {f : ℝ → ℝ} (lf : LipschitzWith C f)
    (bf : ∀ x, |f x| ≤ C) {d : ℝ} (d0 : 0 < d) (d1 : d < 1/2) :
    ∫ u in Ioi d, RTk q f u = (∫ u in Ioi d, Lka q u * (f 0 * f (log u)))
      - ∫ u in Ioo d (1 - d), u * (Lk q u * (f (log (1 - u)) * f (log u))) := by
  have cf := lf.continuous
  have mf := cf.measurable
  have i1 : IntegrableOn (fun u => Lka q u * (f 0 * f (log u))) (Ioi d) :=
    (Lka_int h d0).mul_bdd (c := C * C) (Measurable.aestronglyMeasurable (by fun_prop)) (ae_of_all _ fun u => by
      rw [norm_mul]; exact mul_le_mul (bf _) (bf _) (norm_nonneg _) C.2)
  have iT := (RTk_int h lf bf).mono_set (Ioi_subset_Ioi d0.le)
  set S : ℝ → ℝ := fun u => Lk q u * (f (log (1 - u)) * f (log u)) with hS
  have iS : ∀ x y, d ≤ x → x ≤ y → y ≤ 1 - d → IntervalIntegrable S volume x y := fun x y dx xy yd =>
    ContinuousOn.intervalIntegrable_of_Icc xy fun u hu => ContinuousAt.continuousWithinAt (by
      have u0 : u ≠ 0 := (d0.trans_le (dx.trans hu.1)).ne'
      have u1 : 1 - u ≠ 0 := by have := hu.2.trans yd; exact (by linarith : 0 < 1 - u).ne'
      have a1 : ContinuousAt (fun u : ℝ => 1 - u) u := by fun_prop
      have r : ∀ {g : ℝ → ℝ} (c : ℝ), ContinuousAt g u → g u ≠ 0 → ContinuousAt (fun x => g x ^ c) u :=
        fun c h n => h.rpow_const (Or.inl n)
      exact (((r _ continuousAt_id u0).mul (r _ a1 u1)).add ((r _ continuousAt_id u0).mul (r _ a1 u1))).mul
        ((ContinuousAt.comp (g := f) cf.continuousAt (a1.log u1)).mul
          (ContinuousAt.comp (g := f) cf.continuousAt (continuousAt_log u0))))
  have sS : ∀ u, S (1 - u) = S u := fun u => by simp only [hS, Lk, sub_sub_cancel]; ring
  have j1 := iS d (1/2) le_rfl d1.le (by linarith)
  have j2 := iS (1/2) (1 - d) d1.le (by linarith) le_rfl
  have k1 : IntervalIntegrable (fun u => u * S u) volume d (1/2) := j1.continuousOn_mul (by fun_prop)
  have k2 : IntervalIntegrable (fun u => u * S u) volume (1/2) (1 - d) := j2.continuousOn_mul (by fun_prop)
  have k3 : IntervalIntegrable (fun u => (1 - u) * S u) volume d (1/2) := j1.continuousOn_mul (by fun_prop)
  have sym : ∫ u in Ioo d (1 - d), u * S u = ∫ u in Ioo d (1/2), S u := by
    have r := intervalIntegral.integral_comp_sub_left (fun u => u * S u) (a := d) (b := 1/2) 1
    rw [show (1:ℝ) - 1/2 = 1/2 by norm_num] at r
    simp only [sS] at r
    rw [← integral_Ioc_eq_integral_Ioo, ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le (by linarith),
      ← intervalIntegral.integral_of_le d1.le, ← intervalIntegral.integral_add_adjacent_intervals k1 k2, ← r,
      ← intervalIntegral.integral_add k1 k3]
    congr 1; funext u; ring
  have e : ∫ u in Ioi d, (Lka q u * (f 0 * f (log u)) - RTk q f u) = ∫ u in Ioo d (1/2), S u := by
    simp only [RTk, sub_sub_cancel]
    rw [setIntegral_indicator measurableSet_Ioo]
    congr 2
    ext u; simp only [mem_inter_iff, mem_Ioi, mem_Ioo]
    exact ⟨fun h => ⟨h.1, h.2.2⟩, fun h => ⟨h.1, d0.trans h.1, h.2⟩⟩
  rw [integral_sub i1 iT] at e
  rw [sym]; linarith only [e]

/-! ### the cut flux -/
/-- the flux density with both parents above `ε` and the first below `X` -/
def RFc (q : ℝ × ℝ) (f : ℝ → ℝ) (ε X : ℝ) : ℝ × ℝ → ℝ :=
  (Ioc ε X ×ˢ Ioi ε).indicator fun p => Lwt q p * (f (log p.1) * f (log p.2))

lemma RFc_int {q : ℝ × ℝ} (h : 0 < q.2 ∧ q.2 ≤ q.1 ∧ q.1 + q.2 < 1) {f : ℝ → ℝ} (mf : Measurable f) {C : ℝ}
    (bf : ∀ x, |f x| ≤ C) {ε : ℝ} (ε0 : 0 < ε) (X : ℝ) : Integrable (RFc q f ε X) := by
  have C0 : 0 ≤ C := (abs_nonneg _).trans (bf 0)
  have g : ∀ i j, 0 < j → IntegrableOn (Lm i j) (Ioc ε X ×ˢ Ioi ε) := fun i j j0 => by
    have A : IntegrableOn (fun y : ℝ => y ^ (-i)) (Ioc ε X) :=
      ((continuousOn_id.rpow_const fun y hy => Or.inl (ε0.trans_le hy.1).ne').integrableOn_Icc).mono_set Ioc_subset_Icc_self
    have := Integrable.mul_prod A (integrableOn_Ioi_rpow_of_lt (show -1 - j < -1 by linarith only [j0]) ε0)
    rwa [Measure.prod_restrict] at this
  have W : IntegrableOn (Lwt q) (Ioc ε X ×ˢ Ioi ε) := (g q.1 q.2 h.1).add (g q.2 q.1 (h.1.trans_le h.2.1))
  refine (integrable_indicator_iff (measurableSet_Ioc.prod measurableSet_Ioi)).2
    (W.mul_bdd (c := C * C) (Measurable.aestronglyMeasurable (by fun_prop)) (ae_of_all _ fun p => ?_))
  rw [norm_mul]; exact mul_le_mul (bf _) (bf _) (norm_nonneg _) C0

/-- the derivative of the cut flux at `t`, in the scale of `t` -/
lemma RFc_row {q : ℝ × ℝ} (h : 0 < q.2 ∧ q.2 ≤ q.1 ∧ q.1 + q.2 < 1) {C : NNReal} {f : ℝ → ℝ} (lf : LipschitzWith C f)
    (bf : ∀ x, |f x| ≤ C) {t ε X : ℝ} (ε0 : 0 < ε) (εt : 2 * ε < t) (tX : t ≤ X) :
    (∫ z, RFc q f ε X (t, z)) - ∫ y, RFc q f ε X (y, t - y)
      = t ^ (-(q.1 + q.2)) * ∫ u in Ioi (ε / t), RTk q (fun x => f (log t + x)) u := by
  have t0 : 0 < t := by linarith
  have d0 : 0 < ε / t := div_pos ε0 t0
  have d1 : ε / t < 1/2 := by rw [div_lt_iff₀ t0]; linarith
  have td : t * (ε / t) = ε := mul_div_cancel₀ _ t0.ne'
  generalize ε / t = d at d0 d1 td ⊢
  have sc : ∀ g : ℝ → ℝ, ∫ z, g z = ∫ u, t * g (t * u) := fun g => by
    rw [integral_const_mul, Measure.integral_comp_mul_left, abs_of_pos (inv_pos.2 t0), smul_eq_mul,
      mul_inv_cancel_left₀ t0.ne']
  have lg : ∀ u, 0 < u → log (t * u) = log t + log u := fun u u0 => log_mul t0.ne' u0.ne'
  have T : ∀ i j, i + j = q.1 + q.2 → t ^ (-i) * t ^ (-1 - j) * t = t ^ (-(q.1 + q.2)) := fun i j e => by
    rw [← rpow_add t0, ← rpow_add_one t0.ne', ← e]; ring_nf
  have T1 := T q.1 q.2 rfl
  have T2 := T q.2 q.1 (add_comm _ _)
  have A : ∫ z, RFc q f ε X (t, z)
      = t ^ (-(q.1 + q.2)) * ∫ u in Ioi d, Lka q u * (f (log t + 0) * f (log t + log u)) := by
    rw [sc, ← integral_const_mul, ← integral_indicator measurableSet_Ioi]
    refine integral_congr_ae (ae_of_all _ fun u => ?_)
    have m : (t, t * u) ∈ Ioc ε X ×ˢ Ioi ε ↔ u ∈ Ioi d :=
      ⟨fun h => lt_of_mul_lt_mul_left (td.trans_lt h.2) t0.le, fun h => ⟨⟨by linarith, tX⟩,
        td.symm.trans_lt (mul_lt_mul_of_pos_left h t0)⟩⟩
    by_cases hu : u ∈ Ioi d
    · have u0 : 0 < u := d0.trans hu
      simp only [RFc, indicator_of_mem (m.2 hu), indicator_of_mem hu, lg u u0, Lwt, Lka, mul_rpow t0.le u0.le, add_zero]
      linear_combination (f (log t) * f (log t + log u)) * (u ^ (-1 - q.2) * T1 + u ^ (-1 - q.1) * T2)
    · simp only [RFc, indicator_of_notMem (mt m.1 hu), indicator_of_notMem hu, mul_zero]
  have B : ∫ y, RFc q f ε X (y, t - y) = t ^ (-(q.1 + q.2)) *
      ∫ u in Ioo d (1 - d), u * (Lk q u * (f (log t + log (1 - u)) * f (log t + log u))) := by
    rw [sc, ← integral_const_mul, ← integral_indicator measurableSet_Ioo]
    refine integral_congr_ae (ae_of_all _ fun u => ?_)
    have e : t - t * u = t * (1 - u) := by ring
    have m : (t * u, t - t * u) ∈ Ioc ε X ×ˢ Ioi ε ↔ u ∈ Ioo d (1 - d) := by
      refine ⟨fun h => ⟨lt_of_mul_lt_mul_left (td.trans_lt h.1.1) t0.le, ?_⟩, fun h => ⟨⟨td.symm.trans_lt
        (mul_lt_mul_of_pos_left h.1 t0), ?_⟩, ?_⟩⟩
      · have := h.2
        rw [e] at this
        linarith only [lt_of_mul_lt_mul_left (td.trans_lt this) t0.le]
      · exact (mul_le_of_le_one_right t0.le (by linarith only [h.2, d0])).trans tX
      · show ε < t - t * u
        rw [e, ← td]; exact mul_lt_mul_of_pos_left (by linarith only [h.2]) t0
    by_cases hu : u ∈ Ioo d (1 - d)
    · have u0 : 0 < u := d0.trans hu.1
      have u1 : 0 < 1 - u := by linarith only [hu.2, d0]
      simp only [RFc, indicator_of_mem (m.2 hu), indicator_of_mem hu]
      simp only [e, lg u u0, lg _ u1, Lwt, Lk, mul_rpow t0.le u0.le, mul_rpow t0.le u1.le]
      rw [← rpow_drop u0 q.1, ← rpow_drop u0 q.2]
      linear_combination (u * (f (log t + log (1 - u)) * f (log t + log u))) *
        (u ^ (-1 - q.1) * (1 - u) ^ (-1 - q.2) * T1 + u ^ (-1 - q.2) * (1 - u) ^ (-1 - q.1) * T2)
    · simp only [RFc, indicator_of_notMem (mt m.1 hu), indicator_of_notMem hu, mul_zero]
  rw [(RTk_half h (lip_add lf (log t)) (fun _ => bf _) d0 d1), A, B, ← mul_sub]

/-- the increments of the flux -/
lemma flux_diff {q : ℝ × ℝ} (h : 0 < q.2 ∧ q.2 ≤ q.1 ∧ q.1 + q.2 < 1) {C : NNReal} {f : ℝ → ℝ} (lf : LipschitzWith C f)
    (bf : ∀ x, |f x| ≤ C) {X Y : ℝ} (X0 : 0 < X) (XY : X ≤ Y) :
    (∫ p in LD Y, Lwt q p * (f (log p.1) * f (log p.2))) - (∫ p in LD X, Lwt q p * (f (log p.1) * f (log p.2)))
      = ∫ t in X..Y, t ^ (-(q.1 + q.2)) * RT q (fun x => f (log t + x)) := by
  obtain ⟨M, iM, M0, hM⟩ := RTk_dom h C
  have mf := lf.continuous.measurable
  have mG : Measurable fun p : ℝ × ℝ => Lwt q p * (f (log p.1) * f (log p.2)) := by unfold Lwt; fun_prop
  have W : IntegrableOn (Lwt q) LS := by
    obtain ⟨b0, ba, hl⟩ := h
    exact (Lm_int (by linarith) (by linarith) b0 (by linarith)).add (Lm_int b0.le (by linarith) (by linarith) (by linarith))
  have J : ∀ x, 0 < x → x ≤ Y → Tendsto (fun ε => ∫ p in LD x, RFc q f ε Y p) (𝓝[>] 0)
      (𝓝 (∫ p in LD x, Lwt q p * (f (log p.1) * f (log p.2)))) := fun x x0 xY => by
    have pos : ∀ p ∈ LD x, 0 < p.2 := fun p hp => by linarith only [hp.2.1, hp.2.2]
    refine tendsto_integral_filter_of_dominated_convergence (fun p => Lwt q p * (C * C))
      (.of_forall fun ε => (mG.indicator (measurableSet_Ioc.prod measurableSet_Ioi)).aestronglyMeasurable)
      (.of_forall fun ε => ae_restrict_of_forall_mem (ll_LD_meas x) fun p hp => ?_) ((ll_intD W x0).mul_const _)
      (ae_restrict_of_forall_mem (ll_LD_meas x) fun p hp => tendsto_const_nhds.congr' ?_)
    · have p1 : 0 < p.1 := hp.1
      have p2 := pos p hp
      have w : 0 ≤ Lwt q p := by unfold Lwt; positivity
      refine (norm_indicator_le_norm_self _ _).trans ?_
      rw [norm_mul, Real.norm_of_nonneg w, norm_mul]
      exact mul_le_mul_of_nonneg_left (mul_le_mul (bf _) (bf _) (norm_nonneg _) C.2) w
    · have p0 : 0 < min p.1 p.2 := lt_min hp.1 (pos p hp)
      filter_upwards [Ioo_mem_nhdsGT p0] with ε hε
      exact (indicator_of_mem (show p ∈ Ioc ε Y ×ˢ Ioi ε from ⟨⟨hε.2.trans_le (min_le_left _ _), hp.2.1.le.trans xY⟩,
        hε.2.trans_le (min_le_right _ _)⟩) fun p : ℝ × ℝ => Lwt q p * (f (log p.1) * f (log p.2))).symm
  have cut : ∀ ε : ℝ, 0 < ε → _ := fun ε ε0 => cut_flux (RFc_int h mf bf ε0 Y) fun z hz => by
    have := mem_of_indicator_ne_zero hz
    exact ⟨ε0.trans this.1.1, ε0.trans this.2⟩
  have L : Tendsto (fun ε => ∫ t in X..Y, ((∫ z, RFc q f ε Y (t, z)) - ∫ y, RFc q f ε Y (y, t - y))) (𝓝[>] 0)
      (𝓝 (∫ t in X..Y, t ^ (-(q.1 + q.2)) * RT q (fun x => f (log t + x)))) := by
    refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence
      (fun _ => X ^ (-(q.1 + q.2)) * ∫ u in Ioi 0, M u) ?_ ?_ intervalIntegrable_const (ae_of_all _ fun t ht => ?_)
    · filter_upwards [self_mem_nhdsWithin] with ε ε0
      exact (cut ε ε0).1.aestronglyMeasurable.restrict
    · filter_upwards [Ioo_mem_nhdsGT (half_pos X0)] with ε hε
      refine ae_of_all _ fun t ht => ?_
      rw [uIoc_of_le XY] at ht
      have t0 : 0 < t := X0.trans ht.1
      have sub : Ioi (ε / t) ⊆ Ioi (0:ℝ) := Ioi_subset_Ioi (div_pos hε.1 t0).le
      rw [RFc_row h lf bf hε.1 (by linarith only [hε.2, ht.1]) ht.2, norm_mul, Real.norm_of_nonneg (by positivity)]
      refine mul_le_mul (rpow_le_rpow_of_nonpos X0 ht.1.le (by linarith only [h.1, h.2.1])) ?_ (norm_nonneg _) (by positivity)
      exact (norm_integral_le_of_norm_le (iM.mono_set sub) (ae_restrict_of_forall_mem measurableSet_Ioi fun u hu =>
        hM _ (lip_add lf _) (fun _ => bf _) u (sub hu))).trans
        (setIntegral_mono_set iM (ae_restrict_of_forall_mem measurableSet_Ioi M0) sub.eventuallyLE)
    · rw [uIoc_of_le XY] at ht
      have t0 : 0 < t := X0.trans ht.1
      have d : Tendsto (fun ε => ε / t) (𝓝[>] 0) (𝓝[>] 0) :=
        tendsto_nhdsWithin_iff.2 ⟨((continuous_id.div_const t).tendsto' 0 0 (zero_div t)).mono_left nhdsWithin_le_nhds,
          eventually_mem_nhdsWithin.mono fun ε ε0 => div_pos ε0 t0⟩
      refine (((RTk_cut h (lip_add lf (log t)) (fun _ => bf _)).comp d).const_mul (t ^ (-(q.1 + q.2)))).congr' ?_
      filter_upwards [Ioo_mem_nhdsGT (half_pos t0)] with ε hε
      exact (RFc_row h lf bf hε.1 (by linarith only [hε.2]) ht.2).symm
  refine tendsto_nhds_unique (((J Y (X0.trans_le XY) le_rfl).sub (J X X0 XY)).congr' ?_) L
  filter_upwards [self_mem_nhdsWithin] with ε ε0
  rw [(cut ε ε0).2, (cut ε ε0).2, intervalIntegral.integral_Iic_sub_Iic (cut ε ε0).1.integrableOn (cut ε ε0).1.integrableOn]

/-- the differentiated flux; no derivative of `f` enters the right side -/
lemma LB_deriv {q : ℝ × ℝ} (h : 0 < q.2 ∧ q.2 ≤ q.1 ∧ q.1 + q.2 < 1) {C : NNReal} {f : ℝ → ℝ} (lf : LipschitzWith C f)
    (bf : ∀ x, |f x| ≤ C) : Continuous (fun v => RT q (fun x => f (v + x))) ∧
    ∀ v, HasDerivAt (LB q f) (RT q (fun x => f (v + x)) - (1 - (q.1 + q.2)) * LB q f v) v := by
  have cR : Continuous (fun v => RT q (fun x => f (v + x))) := continuous_iff_continuousAt.2 fun v =>
    RT_lim h (fun w => lip_add lf w) (fun w x => bf _) fun x => (lf.continuous.comp (continuous_add_const x)).tendsto v
  refine ⟨cR, fun v => ?_⟩
  set J : ℝ → ℝ := fun x => ∫ p in LD x, Lwt q p * (f (log p.1) * f (log p.2)) with hJ
  set r : ℝ → ℝ := fun t => t ^ (-(q.1 + q.2)) * RT q (fun x => f (log t + x)) with hr
  have x0 := exp_pos v
  have cr : ContinuousOn r (Ioi 0) := fun t ht => ContinuousAt.continuousWithinAt
    ((continuousAt_id.rpow_const (Or.inl (ne_of_gt ht))).mul
      (ContinuousAt.comp (g := fun v => RT q (fun x => f (v + x))) cR.continuousAt (continuousAt_log (ne_of_gt ht))))
  have dJ : HasDerivAt J (r (exp v)) (exp v) := by
    have X0 : 0 < exp v / 2 := by positivity
    have sub : uIcc (exp v / 2) (exp v) ⊆ Ioi 0 := by
      rw [uIcc_of_le (by linarith)]; exact fun t ht => X0.trans_le ht.1
    have := (intervalIntegral.integral_hasDerivAt_right (cr.mono sub).intervalIntegrable
      (cr.stronglyMeasurableAtFilter isOpen_Ioi _ x0) (cr.continuousAt (Ioi_mem_nhds x0))).const_add (J (exp v / 2))
    refine this.congr_of_eventuallyEq ?_
    filter_upwards [Ioi_mem_nhds (show exp v / 2 < exp v by linarith)] with y hy
    rw [← flux_diff h lf bf X0 (le_of_lt hy)]; ring
  have e : LB q f = fun w => exp ((q.1 + q.2 - 1) * w) * J (exp w) := by
    funext w
    have := LB_scale q f (exp_pos w)
    rwa [log_exp, ← exp_mul, mul_comm w] at this
  have d := (((hasDerivAt_id' v).const_mul (q.1 + q.2 - 1)).exp).mul (dJ.comp v (hasDerivAt_exp v))
  rw [e]
  refine d.congr_deriv ?_
  have E : exp ((q.1 + q.2 - 1) * v) * (exp v ^ (-(q.1 + q.2)) * exp v) = 1 := by
    rw [← exp_mul, ← exp_add, ← exp_add, exp_eq_one_iff]; ring
  simp only [hr, log_exp, Function.comp_apply]
  linear_combination RT q (fun x => f (v + x)) * E

lemma LSol.deriv {q : ℝ × ℝ} {f : ℝ → ℝ} {δ : ℝ} {C : NNReal} (s : LSol q f δ C) :
    Continuous (fun v => RT q (fun x => f (v + x))) ∧
    ∀ v, HasDerivAt f (Lc q * RT q (fun x => f (v + x)) - (1 - (q.1 + q.2)) * f v) v := by
  obtain ⟨c, d⟩ := LB_deriv s.h s.lf s.abs
  have e : f = fun w => Lc q * LB q f w := funext s.eq
  refine ⟨c, fun v => ?_⟩
  have := (d v).const_mul (Lc q)
  rw [← e] at this
  refine this.congr_deriv ?_
  rw [s.eq v]; ring

end
end Smol1
