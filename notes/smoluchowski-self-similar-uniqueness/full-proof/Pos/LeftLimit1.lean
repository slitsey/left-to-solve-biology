import Pos.Defs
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

lemma beta_int {i j : ℝ} (i1 : i < 1) (j1 : j < 1) : IntegrableOn (fun x : ℝ => x ^ (-i) * (1 - x) ^ (-j)) (Ioo 0 1) := by
  have := ((Complex.betaIntegral_convergent (u := ((1 - i : ℝ):ℂ)) (v := ((1 - j : ℝ):ℂ)) (by simp; linarith) (by simp; linarith)).1.mono_set
    Ioo_subset_Ioc_self).norm
  refine IntegrableOn.congr_fun this (fun x hx => ?_) measurableSet_Ioo
  have y : 0 < 1 - x := sub_pos.2 hx.2
  rw [show (1:ℂ) - x = ((1 - x : ℝ):ℂ) by push_cast; ring, norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hx.1,
    Complex.norm_cpow_eq_rpow_re_of_pos y]
  congr 1 <;> congr 1 <;> simp

/-- the Beta integral over `LS` -/
lemma LS_beta {z w : ℂ} (z1 : z.re < 1) (w0 : 0 < w.re) (w1 : w.re < 1) :
    IntegrableOn (fun p : ℝ × ℝ => (p.1:ℂ) ^ (-z) * (p.2:ℂ) ^ (-1 - w)) LS ∧
    ∫ p in LS, (p.1:ℂ) ^ (-z) * (p.2:ℂ) ^ (-1 - w) = Complex.betaIntegral (1 - z) (1 - w) / w := by
  set F : ℝ × ℝ → ℂ := fun p => (p.1:ℂ) ^ (-z) * (p.2:ℂ) ^ (-1 - w) with hF
  have mF : Measurable F := by simp only [hF]; fun_prop
  have sec : ∀ x ∈ Ioo (0:ℝ) 1, (fun y => LS.indicator F (x, y)) = (Ioi (1 - x)).indicator fun y => F (x, y) := fun x hx => by
    funext y
    have : (x, y) ∈ LS ↔ y ∈ Ioi (1 - x) := ⟨fun c => c.2.2, fun c => ⟨hx.1, hx.2, c⟩⟩
    by_cases hy : y ∈ Ioi (1 - x)
    · rw [indicator_of_mem (this.2 hy), indicator_of_mem hy]
    · rw [indicator_of_notMem (mt this.1 hy), indicator_of_notMem hy]
  have out : ∀ x ∉ Ioo (0:ℝ) 1, (fun y => LS.indicator F (x, y)) = fun _ => 0 := fun x hx =>
    funext fun y => indicator_of_notMem (fun c => hx ⟨c.1, c.2.1⟩) _
  have re : (-1 - w).re < -1 := by simp [w0]
  have in1 : ∀ x ∈ Ioo (0:ℝ) 1, IntegrableOn (fun y : ℝ => F (x, y)) (Ioi (1 - x)) := fun x hx => by
    simp only [hF]; exact (integrableOn_Ioi_cpow_of_lt re (sub_pos.2 hx.2)).const_mul _
  have nrm : ∀ x ∈ Ioo (0:ℝ) 1, ∫ y, ‖LS.indicator F (x, y)‖ = x ^ (-z.re) * (1 - x) ^ (-w.re) / w.re := fun x hx => by
    have v0 := sub_pos.2 hx.2
    have e : ∀ y ∈ Ioi (1 - x), ‖F (x, y)‖ = x ^ (-z.re) * y ^ (-1 - w.re) := fun y hy => by
      simp only [hF]
      rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hx.1, Complex.norm_cpow_eq_rpow_re_of_pos (v0.trans hy)]; simp
    have s := fun y => congrFun (sec x hx) y
    simp only [s, norm_indicator_eq_indicator_norm]
    rw [integral_indicator measurableSet_Ioi, setIntegral_congr_fun measurableSet_Ioi e, integral_const_mul,
      integral_Ioi_rpow_of_lt (by linarith) v0, show -1 - w.re + 1 = -w.re by ring, neg_div_neg_eq, mul_div_assoc]
  have I : Integrable (LS.indicator F) (volume.prod volume) := by
    refine (integrable_prod_iff (mF.indicator LS_meas).aestronglyMeasurable).2 ⟨ae_of_all _ fun x => ?_, ?_⟩
    · by_cases hx : x ∈ Ioo (0:ℝ) 1
      · rw [sec x hx]; exact (in1 x hx).integrable_indicator measurableSet_Ioi
      · rw [out x hx]; exact integrable_zero _ _ _
    · refine (IntegrableOn.integrable_indicator ((beta_int z1 w1).div_const w.re) measurableSet_Ioo).congr (ae_of_all _ fun x => ?_)
      by_cases hx : x ∈ Ioo (0:ℝ) 1
      · rw [indicator_of_mem hx]; exact (nrm x hx).symm
      · have o := fun y => congrFun (out x hx) y
        simp only [indicator_of_notMem hx, o, norm_zero, integral_zero]
  refine ⟨(integrable_indicator_iff LS_meas).1 I, ?_⟩
  have inner : (fun x => ∫ y, LS.indicator F (x, y)) = (Ioo (0:ℝ) 1).indicator
      fun x => (x:ℂ) ^ (-z) * ((1 - x : ℝ):ℂ) ^ (-w) / w := by
    funext x
    by_cases hx : x ∈ Ioo (0:ℝ) 1
    · rw [indicator_of_mem hx, sec x hx, integral_indicator measurableSet_Ioi]
      simp only [hF]
      rw [integral_const_mul, integral_Ioi_cpow_of_lt re (sub_pos.2 hx.2), show -1 - w + 1 = -w by ring, neg_div_neg_eq, mul_div_assoc]
    · rw [indicator_of_notMem hx, out x hx, integral_zero]
  rw [← integral_indicator LS_meas, Measure.volume_eq_prod, integral_prod _ I, inner, integral_indicator measurableSet_Ioo, integral_div]
  unfold Complex.betaIntegral
  rw [intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo]
  congr 1
  refine setIntegral_congr_fun measurableSet_Ioo fun x _ => ?_
  simp only [sub_sub_cancel_left, Complex.ofReal_sub, Complex.ofReal_one]

/-- one term of the majorant -/
def Lm (i j : ℝ) (p : ℝ × ℝ) : ℝ := p.1 ^ (-i) * p.2 ^ (-1 - j)

lemma LS_pos {p : ℝ × ℝ} (hp : p ∈ LS) : 0 < p.1 ∧ 0 < p.2 := ⟨hp.1, lt_trans (sub_pos.2 hp.2.1) hp.2.2⟩

lemma Lm_int {i j : ℝ} (_ : 0 ≤ i) (i1 : i < 1) (j0 : 0 < j) (j1 : j < 1) : IntegrableOn (Lm i j) LS :=
  IntegrableOn.congr_fun (LS_beta (z := (i:ℂ)) (w := (j:ℂ)) i1 j0 j1).1.norm (fun p hp => by
    simp only [Lm]
    rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos (LS_pos hp).1, Complex.norm_cpow_eq_rpow_re_of_pos (LS_pos hp).2]; simp) LS_meas

/-- majorant for exponents in `[l, u]` -/
def Lmaj (l u : ℝ) (p : ℝ × ℝ) : ℝ := 2 * (Lm u l p + Lm u u p)

lemma Lmaj_int {l u : ℝ} (l0 : 0 < l) (lu : l ≤ u) (u1 : u < 1) : IntegrableOn (Lmaj l u) LS :=
  ((Lm_int (l0.le.trans lu) u1 l0 (lu.trans_lt u1)).add
    (Lm_int (l0.le.trans lu) u1 (l0.trans_le lu) u1)).const_mul 2

lemma Lm_le {l u i j : ℝ} (hi : i ≤ u) (hj : l ≤ j) (hj' : j ≤ u) {p : ℝ × ℝ} (hp : p ∈ LS) :
    Lm i j p ≤ Lm u l p + Lm u u p := by
  obtain ⟨a0, p2⟩ := LS_pos hp
  have a1 := hp.2.1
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
  obtain ⟨p1, p2⟩ := LS_pos hp
  unfold Lwt; positivity

lemma Lwt_le {l u : ℝ} {q p : ℝ × ℝ} (h1 : l ≤ q.1) (h1' : q.1 ≤ u) (h2 : l ≤ q.2) (h2' : q.2 ≤ u)
    (hp : p ∈ LS) : Lwt q p ≤ Lmaj l u p := by
  have A := Lm_le h1' h2 h2' hp
  have B := Lm_le h2' h1 h1' hp
  unfold Lmaj
  show Lm q.1 q.2 p + Lm q.2 q.1 p ≤ _
  linarith

lemma Lwt_int {q : ℝ × ℝ} (h : 0 < q.2 ∧ q.2 ≤ q.1 ∧ q.1 + q.2 < 1) : IntegrableOn (Lwt q) LS := by
  obtain ⟨b0, ba, s⟩ := h
  exact (Lm_int (by linarith) (by linarith) b0 (by linarith)).add (Lm_int b0.le (by linarith) (by linarith) (by linarith))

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
    obtain ⟨p1, p2⟩ := LS_pos hp
    refine Tendsto.mul ?_ ((tf _).mul (tf _))
    have e1 : Tendsto (fun n => (q n).1) atTop (𝓝 Q.1) := (continuous_fst.tendsto Q).comp tq
    have e2 : Tendsto (fun n => (q n).2) atTop (𝓝 Q.2) := (continuous_snd.tendsto Q).comp tq
    unfold Lwt
    exact ((tendsto_const_nhds.rpow e1.neg (Or.inl p1.ne')).mul
      (tendsto_const_nhds.rpow (tendsto_const_nhds.sub e2) (Or.inl p2.ne'))).add
      ((tendsto_const_nhds.rpow e2.neg (Or.inl p1.ne')).mul
      (tendsto_const_nhds.rpow (tendsto_const_nhds.sub e1) (Or.inl p2.ne')))

lemma LB_one_pos {q : ℝ × ℝ} (h : 0 < q.2 ∧ q.2 ≤ q.1 ∧ q.1 + q.2 < 1) : 0 < LB q (fun _ => 1) 0 := by
  simp only [LB, mul_one]
  have pos : ∀ p ∈ LS, 0 < Lwt q p := fun p hp => by
    obtain ⟨p1, p2⟩ := LS_pos hp
    unfold Lwt; positivity
  rw [setIntegral_pos_iff_support_of_nonneg_ae (ae_restrict_of_forall_mem LS_meas fun p hp => (pos p hp).le) (Lwt_int h)]
  have sub : Ioo (0:ℝ) 1 ×ˢ Ioi (1:ℝ) ⊆ Function.support (Lwt q) ∩ LS := fun p hp => by
    have m : p ∈ LS := ⟨hp.1.1, hp.1.2, (sub_lt_self 1 hp.1.1).trans hp.2⟩
    exact ⟨(pos p m).ne', m⟩
  refine lt_of_lt_of_le ?_ (measure_mono sub)
  rw [Measure.volume_eq_prod, Measure.prod_prod]
  simp

lemma Lc_pos {q : ℝ × ℝ} (h : 0 < q.2 ∧ q.2 ≤ q.1 ∧ q.1 + q.2 < 1) : 0 < Lc q :=
  inv_pos.2 (LB_one_pos h)

end
end Smol1
