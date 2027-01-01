import Pos.Contract
/-! The log-scale flux kernel `B` of CONTINUATION-SHORT 1. -/
open MeasureTheory Set Filter Topology Real Bio.smoluchowski_self_similar_uniqueness
namespace Smol1
noncomputable section

/-- support of the two log offsets -/
def LS : Set (ℝ × ℝ) := {p | 0 < p.1 ∧ p.1 < 1 ∧ 1 - p.1 < p.2}
def Lwt (q p : ℝ × ℝ) : ℝ :=
  p.1 ^ (-q.1) * p.2 ^ (-1 - q.2) + p.1 ^ (-q.2) * p.2 ^ (-1 - q.1)
/-- `B(f,f)(v)` -/
def LB (q : ℝ × ℝ) (f : ℝ → ℝ) (v : ℝ) : ℝ :=
  ∫ p in LS, Lwt q p * (f (v + log p.1) * f (v + log p.2))
/-- `c = 1 / B(1,1)` -/
def Lc (q : ℝ × ℝ) : ℝ := (LB q (fun _ => 1) 0)⁻¹

lemma LS_meas : MeasurableSet LS := by
  unfold LS
  exact (measurableSet_lt measurable_const measurable_fst).inter
    ((measurableSet_lt measurable_fst measurable_const).inter
      (measurableSet_lt (measurable_const.sub measurable_fst) measurable_snd))

/-- one term of the majorant -/
def Lm (i j : ℝ) (p : ℝ × ℝ) : ℝ := p.1 ^ (-i) * p.2 ^ (-1 - j)

lemma Lm_int {i j : ℝ} (i0 : 0 ≤ i) (i1 : i < 1) (j0 : 0 < j) (j1 : j < 1) :
    IntegrableOn (Lm i j) LS := by
  set S : ℝ → Set ℝ := fun y => Ioi (1 - y) with hS
  have ind : LS.indicator (Lm i j) = fun p : ℝ × ℝ =>
      (Ioo (0:ℝ) 1).indicator (fun y => y ^ (-i) * (S y).indicator (fun z => z ^ (-1 - j)) p.2) p.1 := by
    funext p
    by_cases h1 : p.1 ∈ Ioo (0:ℝ) 1
    · by_cases h2 : p.2 ∈ S p.1
      · have m : p ∈ LS := ⟨h1.1, h1.2, h2⟩
        rw [indicator_of_mem m, indicator_of_mem h1, indicator_of_mem h2]; rfl
      · have m : p ∉ LS := fun h => h2 h.2.2
        rw [indicator_of_notMem m, indicator_of_mem h1, indicator_of_notMem h2, mul_zero]
    · have m : p ∉ LS := fun h => h1 ⟨h.1, h.2.1⟩
      rw [indicator_of_notMem m, indicator_of_notMem h1]
  rw [← integrable_indicator_iff LS_meas]
  have meas : AEStronglyMeasurable (LS.indicator (Lm i j)) (volume.prod volume) := by
    have : Measurable (Lm i j) := by unfold Lm; fun_prop
    exact (this.indicator LS_meas).aestronglyMeasurable
  rw [Measure.volume_eq_prod, integrable_prod_iff meas, ind]
  have inner : ∀ y ∈ Ioo (0:ℝ) 1, IntegrableOn (fun z : ℝ => z ^ (-1 - j)) (S y) := fun y hy =>
    integrableOn_Ioi_rpow_of_lt (by linarith) (by linarith [hy.2])
  refine ⟨ae_of_all _ fun y => ?_, ?_⟩
  · by_cases hy : y ∈ Ioo (0:ℝ) 1
    · simp only [indicator_of_mem hy]
      exact (((inner y hy).integrable_indicator measurableSet_Ioi).const_mul _)
    · simp only [indicator_of_notMem hy]; exact integrable_zero _ _ _
  have val : (fun y => ∫ z, ‖(Ioo (0:ℝ) 1).indicator (fun y => y ^ (-i) *
      (S y).indicator (fun z => z ^ (-1 - j)) z) y‖) =
      (Ioo (0:ℝ) 1).indicator (fun y => y ^ (-i) * ((1 - y) ^ (-j) / j)) := by
    funext y
    by_cases hy : y ∈ Ioo (0:ℝ) 1
    · simp only [indicator_of_mem hy]
      have n : ∀ z, ‖y ^ (-i) * (S y).indicator (fun z => z ^ (-1 - j)) z‖
          = y ^ (-i) * (S y).indicator (fun z => z ^ (-1 - j)) z := fun z => by
        refine Real.norm_of_nonneg (mul_nonneg (rpow_nonneg hy.1.le _) (indicator_nonneg (fun w hw => ?_) _))
        have : 1 - y < w := hw
        exact rpow_nonneg (by linarith [hy.2]) _
      simp only [n]
      rw [integral_const_mul, integral_indicator measurableSet_Ioi,
        integral_Ioi_rpow_of_lt (by linarith) (by linarith [hy.2])]
      rw [show -1 - j + 1 = -j by ring, neg_div_neg_eq]
    · simp only [indicator_of_notMem hy, norm_zero, integral_zero]
  rw [val, integrable_indicator_iff measurableSet_Ioo]
  have A : IntegrableOn (fun y : ℝ => y ^ (-i)) (Ioo 0 1) :=
    (intervalIntegral.integrableOn_Ioo_rpow_iff one_pos).2 (by linarith)
  have B : IntegrableOn (fun y : ℝ => (1 - y) ^ (-j)) (Ioo 0 1) := by
    have h := (intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := 1) (r := -j) (by linarith)).comp_sub_left 1
    simp only [sub_zero, sub_self] at h
    exact ((intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).1 h.symm)
  refine Integrable.mono' (((A.const_mul (2 ^ j)).add (B.const_mul (2 ^ i))).div_const j)
    (Measurable.aestronglyMeasurable (by fun_prop)) ?_
  refine (ae_restrict_iff' measurableSet_Ioo).2 (ae_of_all _ fun y hy => ?_)
  have y0 : 0 < y := hy.1
  have y1 : 0 < 1 - y := by linarith [hy.2]
  have P := rpow_pos_of_pos y0 (-i)
  have Q := rpow_pos_of_pos y1 (-j)
  rw [Real.norm_of_nonneg (by positivity), mul_div_assoc']
  refine div_le_div_of_nonneg_right ?_ j0.le
  have half : ∀ t e : ℝ, 1/2 ≤ t → 0 ≤ e → t ^ (-e) ≤ 2 ^ e := fun t e ht he => by
    have h := rpow_le_rpow_of_nonpos (by norm_num : (0:ℝ) < 1/2) ht (neg_nonpos.2 he)
    rwa [one_div, inv_rpow zero_le_two, rpow_neg zero_le_two, inv_inv] at h
  simp only [Pi.add_apply]
  rcases le_total y (1/2) with h | h
  · have := mul_le_mul_of_nonneg_left (half (1 - y) j (by linarith) j0.le) P.le
    have := mul_nonneg (rpow_nonneg (zero_le_two : (0:ℝ) ≤ 2) i) Q.le
    linarith
  · have := mul_le_mul_of_nonneg_right (half y i h i0) Q.le
    have := mul_nonneg (rpow_nonneg (zero_le_two : (0:ℝ) ≤ 2) j) P.le
    linarith

/-- majorant for exponents in `[l, u]` -/
def Lmaj (l u : ℝ) (p : ℝ × ℝ) : ℝ := 2 * (Lm u l p + Lm u u p)

lemma Lmaj_int {l u : ℝ} (l0 : 0 < l) (lu : l ≤ u) (u1 : u < 1) : IntegrableOn (Lmaj l u) LS :=
  ((Lm_int (l0.le.trans lu) u1 l0 (lu.trans_lt u1)).add
    (Lm_int (l0.le.trans lu) u1 (l0.trans_le lu) u1)).const_mul 2

lemma Lm_le {l u i j : ℝ} (hi : i ≤ u) (hj : l ≤ j) (hj' : j ≤ u) {p : ℝ × ℝ} (hp : p ∈ LS) :
    Lm i j p ≤ Lm u l p + Lm u u p := by
  obtain ⟨a0, a1, b0⟩ := hp
  have p2 : 0 < p.2 := lt_trans (by linarith) b0
  have h1 : p.1 ^ (-i) ≤ p.1 ^ (-u) := rpow_le_rpow_of_exponent_ge a0 a1.le (by linarith)
  have h2 : p.2 ^ (-1 - j) ≤ p.2 ^ (-1 - l) + p.2 ^ (-1 - u) := by
    rcases le_total p.2 1 with h | h
    · have := rpow_le_rpow_of_exponent_ge p2 h (show -1 - u ≤ -1 - j by linarith)
      have := rpow_nonneg p2.le (-1 - l)
      linarith
    · have := rpow_le_rpow_of_exponent_le h (show -1 - j ≤ -1 - l by linarith)
      have := rpow_nonneg p2.le (-1 - u)
      linarith
  unfold Lm
  rw [← mul_add]
  exact mul_le_mul h1 h2 (rpow_nonneg p2.le _) (rpow_nonneg a0.le _)

lemma Lwt_nn {q p : ℝ × ℝ} (hp : p ∈ LS) : 0 ≤ Lwt q p := by
  obtain ⟨a0, a1, b0⟩ := hp
  have p2 : 0 < p.2 := lt_trans (by linarith) b0
  unfold Lwt
  have := rpow_nonneg a0.le (-q.1)
  have := rpow_nonneg a0.le (-q.2)
  have := rpow_nonneg p2.le (-1 - q.1)
  have := rpow_nonneg p2.le (-1 - q.2)
  positivity

lemma Lwt_le {l u : ℝ} {q p : ℝ × ℝ} (h1 : l ≤ q.1) (h1' : q.1 ≤ u) (h2 : l ≤ q.2) (h2' : q.2 ≤ u)
    (hp : p ∈ LS) : Lwt q p ≤ Lmaj l u p := by
  have A := Lm_le h1' h2 h2' hp
  have B := Lm_le h2' h1 h1' hp
  unfold Lmaj
  show Lm q.1 q.2 p + Lm q.2 q.1 p ≤ _
  linarith

/-- dominated convergence for `B` with moving exponents, function and base point -/
lemma LB_tendsto {l u C : ℝ} (l0 : 0 < l) (lu : l ≤ u) (u1 : u < 1) {q : ℕ → ℝ × ℝ} {Q : ℝ × ℝ}
    (hq : ∀ n, l ≤ (q n).1 ∧ (q n).1 ≤ u ∧ l ≤ (q n).2 ∧ (q n).2 ≤ u) (tq : Tendsto q atTop (𝓝 Q))
    {f : ℕ → ℝ → ℝ} {F : ℝ → ℝ} (cf : ∀ n, Continuous (f n)) (bf : ∀ n x, |f n x| ≤ C)
    (tf : ∀ x, Tendsto (fun n => f n x) atTop (𝓝 (F x))) (v : ℝ) :
    Tendsto (fun n => LB (q n) (f n) v) atTop (𝓝 (LB Q F v)) := by
  have C0 : 0 ≤ C := (abs_nonneg _).trans (bf 0 0)
  unfold LB
  refine tendsto_integral_of_dominated_convergence (fun p => Lmaj l u p * C ^ 2) (fun n => ?_)
    ((Lmaj_int l0 lu u1).mul_const _) (fun n => ?_) ?_
  · have m := (cf n).measurable
    unfold Lwt
    exact Measurable.aestronglyMeasurable (by fun_prop)
  · refine (ae_restrict_iff' LS_meas).2 (ae_of_all _ fun p hp => ?_)
    obtain ⟨a, b, c, d⟩ := hq n
    have w := Lwt_nn (q := q n) hp
    have le := Lwt_le a b c d hp
    rw [norm_mul, Real.norm_of_nonneg w, sq, norm_mul]
    exact mul_le_mul le (mul_le_mul (bf n _) (bf n _) (norm_nonneg _) C0)
      (mul_nonneg (norm_nonneg _) (norm_nonneg _)) (w.trans le)
  · refine (ae_restrict_iff' LS_meas).2 (ae_of_all _ fun p hp => ?_)
    have p1 : 0 < p.1 := hp.1
    have p2 : 0 < p.2 := lt_trans (by linarith [hp.2.1]) hp.2.2
    refine Tendsto.mul ?_ ((tf _).mul (tf _))
    have e1 : Tendsto (fun n => (q n).1) atTop (𝓝 Q.1) := (continuous_fst.tendsto Q).comp tq
    have e2 : Tendsto (fun n => (q n).2) atTop (𝓝 Q.2) := (continuous_snd.tendsto Q).comp tq
    unfold Lwt
    exact ((tendsto_const_nhds.rpow e1.neg (Or.inl p1.ne')).mul
      (tendsto_const_nhds.rpow (tendsto_const_nhds.sub e2) (Or.inl p2.ne'))).add
      ((tendsto_const_nhds.rpow e2.neg (Or.inl p1.ne')).mul
      (tendsto_const_nhds.rpow (tendsto_const_nhds.sub e1) (Or.inl p2.ne')))

lemma LB_one_pos {q : ℝ × ℝ} (h : 0 < q.2 ∧ q.2 < q.1 ∧ q.1 + q.2 < 1) : 0 < LB q (fun _ => 1) 0 := by
  obtain ⟨b0, ba, s⟩ := h
  have a0 : 0 < q.1 := b0.trans ba
  have a1 : q.1 < 1 := by linarith
  have b1 : q.2 < 1 := by linarith
  have i : IntegrableOn (Lwt q) LS :=
    (Lm_int a0.le a1 b0 b1).add (Lm_int b0.le b1 a0 a1)
  unfold LB
  simp only [mul_one]
  have pos : ∀ p ∈ LS, 0 < Lwt q p := by
    rintro p ⟨p0, p1, p2'⟩
    have p2 : 0 < p.2 := lt_trans (by linarith) p2'
    unfold Lwt; positivity
  rw [setIntegral_pos_iff_support_of_nonneg_ae
    ((ae_restrict_iff' LS_meas).2 (ae_of_all _ fun p hp => (pos p hp).le)) i]
  have sub : Ioo (0:ℝ) 1 ×ˢ Ioi (1:ℝ) ⊆ Function.support (Lwt q) ∩ LS := by
    rintro p ⟨⟨p0, p1⟩, p2⟩
    have m : p ∈ LS := ⟨p0, p1, lt_trans (by linarith) p2⟩
    exact ⟨(pos p m).ne', m⟩
  refine lt_of_lt_of_le ?_ (measure_mono sub)
  rw [Measure.volume_eq_prod, Measure.prod_prod]
  simp

lemma Lc_pos {q : ℝ × ℝ} (h : 0 < q.2 ∧ q.2 < q.1 ∧ q.1 + q.2 < 1) : 0 < Lc q :=
  inv_pos.2 (LB_one_pos h)

end
end Smol1
