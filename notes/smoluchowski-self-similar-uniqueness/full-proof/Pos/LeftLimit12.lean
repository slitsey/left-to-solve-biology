import Pos.LeftLimit9
import Pos.LeftLimit10
/-! Flux channels for the slope bound. -/
open MeasureTheory Set Filter Topology Real Bio.smoluchowski_self_similar_uniqueness
namespace Smol1
noncomputable section

/-- `∫_w^∞ τ` -/
def Ltail (τ : ℝ → ℝ) (w : ℝ) : ℝ := ∫ z in Ioi w, τ z

lemma Ltail_anti {τ : ℝ → ℝ} (t0 : ∀ z, 0 < z → 0 ≤ τ z) (ti : ∀ w, 0 < w → IntegrableOn τ (Ioi w))
    {w w' : ℝ} (w0 : 0 < w) (h : w ≤ w') : Ltail τ w' ≤ Ltail τ w :=
  setIntegral_mono_set (ti w w0) ((ae_restrict_iff' measurableSet_Ioi).2
    (ae_of_all _ fun z hz => t0 z (w0.trans hz))) (Ioi_subset_Ioi h).eventuallyLE

lemma Ltail_meas {τ : ℝ → ℝ} (mτ : Measurable τ) : Measurable (Ltail τ) := by
  have m : StronglyMeasurable (fun p : ℝ × ℝ => (Ioi p.1).indicator τ p.2) := by
    have : (fun p : ℝ × ℝ => (Ioi p.1).indicator τ p.2)
        = {p : ℝ × ℝ | p.1 < p.2}.indicator (fun p => τ p.2) := by
      funext p
      by_cases h : p.1 < p.2
      · rw [indicator_of_mem (show p.2 ∈ Ioi p.1 from h),
          indicator_of_mem (show p ∈ {p : ℝ × ℝ | p.1 < p.2} from h)]
      · rw [indicator_of_notMem (show p.2 ∉ Ioi p.1 from h),
          indicator_of_notMem (show p ∉ {p : ℝ × ℝ | p.1 < p.2} from h)]
    rw [this]
    exact ((mτ.comp measurable_snd).indicator (measurableSet_lt measurable_fst measurable_snd)).stronglyMeasurable
  have h := m.integral_prod_right' (ν := volume)
  have e : Ltail τ = fun w => ∫ z, (Ioi w).indicator τ z := by
    funext w; unfold Ltail; rw [integral_indicator measurableSet_Ioi]
  rw [e]; exact h.measurable

/-- one channel of the flux of `φ(x) = c F(log x) x^(-1-i-j)` across `x` -/
lemma Lterm {i j c C : ℝ} (i0 : 0 < i) (i1 : i < 1) (j0 : 0 < j) (j1 : j < 1) {F : ℝ → ℝ} (mF : Measurable F)
    (bF : ∀ v, |F v| ≤ C) {x : ℝ} (x0 : 0 < x) :
    ∫ y in Ioo 0 x, c * F (log y) * y ^ (-j) * Ltail (fun z => c * F (log z) * z ^ (-1 - i)) (x - y)
      = c ^ 2 * x ^ (1 - i - j) * ∫ p in LS, Lm j i p * (F (log x + log p.1) * F (log x + log p.2)) := by
  have C0 : 0 ≤ C := (abs_nonneg _).trans (bF 0)
  set G : ℝ × ℝ → ℝ := fun p => Lm j i p * (F (log x + log p.1) * F (log x + log p.2)) with hG
  have iG : IntegrableOn G LS := by
    refine Integrable.mul_bdd (c := C * C) (Lm_int j0.le j1 i0 i1)
      (Measurable.aestronglyMeasurable (by fun_prop)) (ae_of_all _ fun p => ?_)
    rw [norm_mul]; exact mul_le_mul (bF _) (bF _) (norm_nonneg _) C0
  have iter : ∫ p in LS, G p = ∫ u in Ioo (0:ℝ) 1, ∫ w in Ioi (1 - u), G (u, w) := by
    have ii : Integrable (LS.indicator G) (volume.prod volume) := by
      rw [← Measure.volume_eq_prod]; exact (integrable_indicator_iff LS_meas).2 iG
    rw [← integral_indicator LS_meas, Measure.volume_eq_prod, integral_prod _ ii,
      ← integral_indicator measurableSet_Ioo]
    refine integral_congr_ae (ae_of_all _ fun u => ?_)
    by_cases hu : u ∈ Ioo (0:ℝ) 1
    · rw [indicator_of_mem hu, ← integral_indicator measurableSet_Ioi]
      refine integral_congr_ae (ae_of_all _ fun w => ?_)
      by_cases hw : w ∈ Ioi (1 - u)
      · have m : (u, w) ∈ LS := ⟨hu.1, hu.2, hw⟩
        simp only [indicator_of_mem m, indicator_of_mem hw]
      · have m : (u, w) ∉ LS := fun h => hw h.2.2
        simp only [indicator_of_notMem m, indicator_of_notMem hw]
    · have z : ∀ w, LS.indicator G (u, w) = 0 := fun w =>
        indicator_of_notMem (fun h => hu ⟨h.1, h.2.1⟩) _
      simp only [z, integral_zero, indicator_of_notMem hu]
  -- scaling
  have sc : ∀ g : ℝ → ℝ, ∀ l r : ℝ, l ≤ r → ∫ y in Ioo (x * l) (x * r), g y = x * ∫ u in Ioo l r, g (x * u) := by
    intro g l r lr
    rw [← integral_Ioc_eq_integral_Ioo, ← integral_Ioc_eq_integral_Ioo,
      ← intervalIntegral.integral_of_le (mul_le_mul_of_nonneg_left lr x0.le),
      ← intervalIntegral.integral_of_le lr, intervalIntegral.integral_comp_mul_left _ x0.ne', smul_eq_mul,
      mul_inv_cancel_left₀ x0.ne']
  have sci : ∀ g : ℝ → ℝ, ∀ l : ℝ, ∫ z in Ioi (x * l), g z = x * ∫ w in Ioi l, g (x * w) := by
    intro g l
    rw [integral_comp_mul_left_Ioi g l x0, smul_eq_mul, mul_inv_cancel_left₀ x0.ne']
  have h1 := sc (fun y => c * F (log y) * y ^ (-j) * Ltail (fun z => c * F (log z) * z ^ (-1 - i)) (x - y)) 0 1
    zero_le_one
  rw [mul_zero, mul_one] at h1
  rw [h1, iter, ← integral_const_mul, ← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioo fun u hu => ?_
  have u0 : 0 < u := hu.1
  unfold Ltail
  rw [show x - x * u = x * (1 - u) by ring, sci]
  have e : ∫ w in Ioi (1 - u), c * F (log (x * w)) * (x * w) ^ (-1 - i)
      = c * x ^ (-1 - i) * ∫ w in Ioi (1 - u), w ^ (-1 - i) * F (log x + log w) := by
    rw [← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun w hw => ?_
    have w0 : 0 < w := lt_trans (by linarith only [hu.2]) hw
    show c * F (log (x * w)) * (x * w) ^ (-1 - i) = _
    rw [log_mul x0.ne' w0.ne', mul_rpow x0.le w0.le]; ring
  have e2 : ∫ w in Ioi (1 - u), G (u, w)
      = u ^ (-j) * F (log x + log u) * ∫ w in Ioi (1 - u), w ^ (-1 - i) * F (log x + log w) := by
    rw [← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun w _ => ?_
    simp only [hG, Lm]; ring
  have pw : x * (x ^ (-j) * (x * x ^ (-1 - i))) = x ^ (1 - i - j) := by
    have a1 : x * x ^ (-1 - i) = x ^ (-i) := by
      conv_lhs => arg 1; rw [← rpow_one x]
      rw [← rpow_add x0]; ring_nf
    have a2 : x ^ (-j) * x ^ (-i) = x ^ (-i - j) := by rw [← rpow_add x0]; ring_nf
    have a3 : x * x ^ (-i - j) = x ^ (1 - i - j) := by
      conv_lhs => arg 1; rw [← rpow_one x]
      rw [← rpow_add x0]; ring_nf
    rw [a1, a2, a3]
  simp only [e, e2, log_mul x0.ne' u0.ne', mul_rpow x0.le u0.le, ← pw]
  ring

/-- integrability of the channel -/
lemma Lterm_int {i C x : ℝ} {η τ : ℝ → ℝ} {j : ℝ} (i0 : 0 < i) (i1 : i < 1) (j0 : 0 < j) (j1 : j < 1)
    (x0 : 0 < x) (mη : Measurable η) (mτ : Measurable τ) (bη : ∀ y, 0 < y → |η y| ≤ C * y ^ (-j))
    (bτ : ∀ z, 0 < z → |τ z| ≤ C * z ^ (-1 - i)) :
    IntegrableOn (fun y => η y * Ltail τ (x - y)) (Ioo 0 x) ∧ ∀ w, 0 < w → IntegrableOn τ (Ioi w) := by
  have C0 : 0 ≤ C := by
    have := (abs_nonneg _).trans (bη 1 one_pos); rwa [one_rpow, mul_one] at this
  have ti : ∀ w, 0 < w → IntegrableOn τ (Ioi w) := fun w w0 =>
    Integrable.mono' ((integrableOn_Ioi_rpow_of_lt (by linarith only [i0]) w0).const_mul C)
      mτ.aestronglyMeasurable ((ae_restrict_iff' measurableSet_Ioi).2
        (ae_of_all _ fun z hz => bτ z (w0.trans hz)))
  refine ⟨?_, ti⟩
  have bT : ∀ w, 0 < w → |Ltail τ w| ≤ C / i * w ^ (-i) := by
    intro w w0
    have h := norm_integral_le_of_norm_le (μ := volume.restrict (Ioi w)) (f := τ)
      ((integrableOn_Ioi_rpow_of_lt (show -1 - i < -1 by linarith only [i0]) w0).const_mul C)
      ((ae_restrict_iff' measurableSet_Ioi).2 (ae_of_all _ fun z hz => bτ z (w0.trans hz)))
    rw [integral_const_mul, integral_Ioi_rpow_of_lt (by linarith only [i0]) w0,
      show -1 - i + 1 = -i by ring, neg_div_neg_eq] at h
    exact h.trans_eq (by ring)
  have A : IntegrableOn (fun y : ℝ => y ^ (-j)) (Ioo 0 x) :=
    (intervalIntegral.integrableOn_Ioo_rpow_iff x0).2 (by linarith only [j1])
  have B : IntegrableOn (fun y : ℝ => (x - y) ^ (-i)) (Ioo 0 x) := by
    have h := (intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := x) (r := -i)
      (by linarith only [i1])).comp_sub_left x
    simp only [sub_zero, sub_self] at h
    exact (intervalIntegrable_iff_integrableOn_Ioo_of_le x0.le).1 h.symm
  have h2 : 0 < x / 2 := by positivity
  refine Integrable.mono' (((A.const_mul ((x/2) ^ (-i))).add (B.const_mul ((x/2) ^ (-j)))).const_mul (C * (C / i)))
    ((mη.mul ((Ltail_meas mτ).comp (measurable_const.sub measurable_id))).aestronglyMeasurable)
    ((ae_restrict_iff' measurableSet_Ioo).2 (ae_of_all _ fun y hy => ?_))
  have y0 : 0 < y := hy.1
  have w0 : 0 < x - y := by linarith only [hy.2]
  have P := rpow_pos_of_pos y0 (-j)
  have Q := rpow_pos_of_pos w0 (-i)
  have key : y ^ (-j) * (x - y) ^ (-i) ≤ (x/2) ^ (-i) * y ^ (-j) + (x/2) ^ (-j) * (x - y) ^ (-i) := by
    have R1 := rpow_nonneg h2.le (-i)
    have R2 := rpow_nonneg h2.le (-j)
    rcases le_total y (x/2) with c | c
    · have := rpow_le_rpow_of_nonpos h2 (show x/2 ≤ x - y by linarith only [c]) (show -i ≤ 0 by linarith only [i0])
      have := mul_le_mul_of_nonneg_left this P.le
      have := mul_nonneg R2 Q.le
      linarith
    · have := rpow_le_rpow_of_nonpos h2 c (show -j ≤ 0 by linarith only [j0])
      have := mul_le_mul_of_nonneg_right this Q.le
      have := mul_nonneg R1 P.le
      linarith
  rw [norm_mul]
  refine (mul_le_mul (bη y y0) (bT _ w0) (abs_nonneg _) (by positivity)).trans ?_
  refine le_trans (le_of_eq (show C * y ^ (-j) * (C / i * (x - y) ^ (-i))
    = C * (C / i) * (y ^ (-j) * (x - y) ^ (-i)) by ring)) ?_
  exact mul_le_mul_of_nonneg_left key (by positivity)

/-- replacing the first factor by the power bounds the increment of the flux -/
lemma Lincr {D0 e h : ℝ} (h0 : 0 < h) (e0 : 0 < e) (D00 : 0 ≤ D0) {η τ : ℝ → ℝ}
    (t0 : ∀ z, 0 < z → 0 ≤ τ z) (ti : ∀ w, 0 < w → IntegrableOn τ (Ioi w))
    (i1 : IntegrableOn (fun y => η y * Ltail τ (1 - y)) (Ioo 0 1))
    (ih : IntegrableOn (fun y => η y * Ltail τ (1 + h - y)) (Ioo 0 (1 + h)))
    (j1 : IntegrableOn (fun y => y ^ e * Ltail τ (1 - y)) (Ioo 0 1))
    (jh : IntegrableOn (fun y => y ^ e * Ltail τ (1 + h - y)) (Ioo 0 (1 + h)))
    (low : ∀ y ∈ Ioo (0:ℝ) 1, D0 * y ^ e ≤ η y) (high : ∀ y, 1 < y → η y ≤ D0 * y ^ e) :
    (∫ y in Ioo 0 (1 + h), η y * Ltail τ (1 + h - y)) - (∫ y in Ioo 0 1, η y * Ltail τ (1 - y))
      ≤ D0 * ((∫ y in Ioo 0 (1 + h), y ^ e * Ltail τ (1 + h - y)) - ∫ y in Ioo 0 1, y ^ e * Ltail τ (1 - y)) := by
  have split : ∀ g : ℝ → ℝ, IntegrableOn g (Ioo 0 (1 + h)) →
      ∫ y in Ioo 0 (1 + h), g y = (∫ y in Ioo 0 1, g y) + ∫ y in Ico 1 (1 + h), g y := by
    intro g gi
    have u : Ioo (0:ℝ) 1 ∪ Ico 1 (1 + h) = Ioo 0 (1 + h) := Ioo_union_Ico_eq_Ioo one_pos (by linarith only [h0])
    have d : Disjoint (Ioo (0:ℝ) 1) (Ico 1 (1 + h)) :=
      Set.disjoint_left.2 fun y a b => absurd a.2 (not_lt.2 b.1)
    rw [← u, setIntegral_union d measurableSet_Ico (gi.mono_set (u ▸ subset_union_left))
      (gi.mono_set (u ▸ subset_union_right))]
  have sub1 : Ioo (0:ℝ) 1 ⊆ Ioo 0 (1 + h) := Ioo_subset_Ioo_right (by linarith only [h0])
  have sub2 : Ico (1:ℝ) (1 + h) ⊆ Ioo 0 (1 + h) := fun y hy => ⟨lt_of_lt_of_le one_pos hy.1, hy.2⟩
  have A : ∫ y in Ioo (0:ℝ) 1, (η y * Ltail τ (1 + h - y) - η y * Ltail τ (1 - y))
      ≤ ∫ y in Ioo (0:ℝ) 1, D0 * (y ^ e * Ltail τ (1 + h - y) - y ^ e * Ltail τ (1 - y)) := by
    refine setIntegral_mono_on ((ih.mono_set sub1).sub i1) (((jh.mono_set sub1).sub j1).const_mul _)
      measurableSet_Ioo fun y hy => ?_
    have w0 : 0 < 1 - y := by linarith only [hy.2]
    have m := Ltail_anti t0 ti w0 (show 1 - y ≤ 1 + h - y by linarith only [h0])
    have := mul_nonneg (sub_nonneg.2 (low y hy)) (sub_nonneg.2 m)
    nlinarith only [this]
  have B : ∫ y in Ico (1:ℝ) (1 + h), η y * Ltail τ (1 + h - y)
      ≤ ∫ y in Ico (1:ℝ) (1 + h), D0 * (y ^ e * Ltail τ (1 + h - y)) := by
    refine integral_mono_ae (ih.mono_set sub2) ((jh.mono_set sub2).const_mul _) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ico, ae_restrict_of_ae (Measure.ae_ne volume (1:ℝ))] with y hy n
    have y1 : 1 < y := lt_of_le_of_ne hy.1 (Ne.symm n)
    have w0 : 0 < 1 + h - y := by linarith only [hy.2]
    have T0 : 0 ≤ Ltail τ (1 + h - y) :=
      setIntegral_nonneg measurableSet_Ioi fun z hz => t0 z (w0.trans hz)
    have := mul_le_mul_of_nonneg_right (high y y1) T0
    linarith
  rw [integral_sub (ih.mono_set sub1) i1, integral_const_mul, integral_sub (jh.mono_set sub1) j1] at A
  rw [integral_const_mul] at B
  rw [split _ ih, split _ jh]
  linear_combination A + B

/-- the power convolution after Fubini -/
def LG (e x z : ℝ) : ℝ := (x ^ (e + 1) - (max (x - z) 0) ^ (e + 1)) / (e + 1)

lemma LW_eq {e x : ℝ} (e0 : 0 < e) (x0 : 0 < x) {τ : ℝ → ℝ} (mτ : Measurable τ) (t0 : ∀ z, 0 < z → 0 ≤ τ z)
    (ti : ∀ w, 0 < w → IntegrableOn τ (Ioi w))
    (iG : IntegrableOn (fun z => τ z * LG e x z) (Ioi 0))
    (iW : IntegrableOn (fun y => y ^ e * Ltail τ (x - y)) (Ioo 0 x)) :
    ∫ y in Ioo 0 x, y ^ e * Ltail τ (x - y) = ∫ z in Ioi 0, τ z * LG e x z := by
  -- reflect
  have refl : ∫ y in Ioo 0 x, y ^ e * Ltail τ (x - y) = ∫ w in Ioo 0 x, (x - w) ^ e * Ltail τ w := by
    rw [← integral_Ioc_eq_integral_Ioo, ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le x0.le,
      ← intervalIntegral.integral_of_le x0.le]
    have h := intervalIntegral.integral_comp_sub_left (a := 0) (b := x) (fun y => y ^ e * Ltail τ (x - y)) x
    simp only [sub_self, sub_zero, sub_sub_cancel] at h
    exact h.symm
  have inner : ∀ z, 0 < z → ∫ w in Ioo 0 x, (Iio z).indicator (fun w => (x - w) ^ e) w = LG e x z := by
    intro z z0
    have m0 : 0 ≤ min x z := le_min x0.le z0.le
    rw [setIntegral_indicator measurableSet_Iio, Ioo_inter_Iio, ← integral_Ioc_eq_integral_Ioo,
      ← intervalIntegral.integral_of_le m0, intervalIntegral.integral_comp_sub_left (fun w => w ^ e) x,
      sub_zero, integral_rpow (Or.inl (by linarith only [e0]))]
    have : x - min x z = max (x - z) 0 := by
      rcases le_total x z with c | c
      · rw [min_eq_left c, max_eq_right (by linarith only [c]), sub_self]
      · rw [min_eq_right c, max_eq_left (by linarith only [c])]
    rw [this]; rfl
  set H : ℝ × ℝ → ℝ := fun p => (Iio p.2).indicator (fun w => (x - w) ^ e) p.1 * τ p.2 with hH
  have mH : Measurable H := by
    have : H = fun p => {p : ℝ × ℝ | p.1 < p.2}.indicator (fun p => (x - p.1) ^ e) p * τ p.2 := by
      funext p
      simp only [hH]
      congr 1
    rw [this]
    exact ((Measurable.indicator (by fun_prop) (measurableSet_lt measurable_fst measurable_snd))).mul
      (mτ.comp measurable_snd)
  have iH : Integrable H ((volume.restrict (Ioo 0 x)).prod (volume.restrict (Ioi 0))) := by
    refine (integrable_prod_iff' mH.aestronglyMeasurable).2 ⟨?_, ?_⟩
    · refine (ae_restrict_iff' measurableSet_Ioi).2 (ae_of_all _ fun z _ => ?_)
      have c : IntegrableOn (fun w => (x - w) ^ e) (Ioo 0 x) :=
        ((continuousOn_const.sub continuousOn_id).rpow_const fun _ _ => Or.inr e0.le).integrableOn_Icc.mono_set
          Ioo_subset_Icc_self
      have := (c.indicator (measurableSet_Iio (a := z))).mul_const (τ z)
      exact this
    · refine iG.congr ((ae_restrict_iff' measurableSet_Ioi).2 (ae_of_all _ fun z hz => ?_))
      have e1 : ∫ w in Ioo 0 x, ‖H (w, z)‖ = ∫ w in Ioo 0 x, H (w, z) := by
        refine setIntegral_congr_fun measurableSet_Ioo fun w hw => Real.norm_of_nonneg ?_
        exact mul_nonneg (indicator_apply_nonneg fun _ => rpow_nonneg (by linarith only [hw.2]) _) (t0 z hz)
      show τ z * LG e x z = ∫ w in Ioo 0 x, ‖H (w, z)‖
      rw [e1]
      simp only [hH]
      rw [integral_mul_const, inner z hz, mul_comm]
  rw [refl]
  have sw := integral_integral_swap (f := fun w z => H (w, z)) iH
  have L : ∫ w in Ioo 0 x, (x - w) ^ e * Ltail τ w = ∫ w in Ioo 0 x, ∫ z in Ioi 0, H (w, z) := by
    refine setIntegral_congr_fun measurableSet_Ioo fun w hw => ?_
    have e1 : ∫ z in Ioi 0, H (w, z) = ∫ z in Ioi 0, (Ioi w).indicator (fun z => (x - w) ^ e * τ z) z := by
      refine setIntegral_congr_fun measurableSet_Ioi fun z _ => ?_
      by_cases c : w < z
      · simp only [hH, indicator_of_mem (show w ∈ Iio z from c), indicator_of_mem (show z ∈ Ioi w from c)]
      · simp only [hH, indicator_of_notMem (show w ∉ Iio z from c), indicator_of_notMem (show z ∉ Ioi w from c),
          zero_mul]
    rw [e1, setIntegral_indicator measurableSet_Ioi,
      inter_eq_right.2 (Ioi_subset_Ioi hw.1.le), integral_const_mul]
    rfl
  rw [L, sw]
  refine setIntegral_congr_fun measurableSet_Ioi fun z hz => ?_
  simp only [hH]
  rw [integral_mul_const, inner z hz, mul_comm]

end
end Smol1
