import Pos.LeftLimit12
/-! The slope bound `f' / f ≤ 1 + (a+b)/4` (CONTINUATION-SHORT 3), in integrated form. -/
open MeasureTheory Set Filter Topology Real Bio.smoluchowski_self_similar_uniqueness
namespace Smol1
noncomputable section

lemma Lpow_int {φ : ℝ → ℝ} (mφ : Measurable φ) {K l e : ℝ} (b : ∀ x, 0 < x → 0 ≤ φ x ∧ φ x ≤ K * x ^ (-1 - l))
    {s : Set ℝ} (ms : MeasurableSet s) (sp : s ⊆ Ioi 0) (i : IntegrableOn (fun x : ℝ => x ^ (e - 1 - l)) s) :
    IntegrableOn (fun x => x ^ e * φ x) s := by
  refine (i.const_mul K).mono' (Measurable.aestronglyMeasurable (by fun_prop))
    ((ae_restrict_iff' ms).2 (ae_of_all _ fun x hx => ?_))
  have x0 : 0 < x := sp hx
  obtain ⟨b0, b1⟩ := b x x0
  have P := rpow_nonneg x0.le e
  rw [Real.norm_of_nonneg (mul_nonneg P b0)]
  refine (mul_le_mul_of_nonneg_left b1 P).trans_eq ?_
  rw [show e - 1 - l = e + (-1 - l) by ring, rpow_add x0]; ring

lemma Lmin_int {τ : ℝ → ℝ} (mτ : Measurable τ) {i K : ℝ} (i0 : 0 < i) (i1 : i < 1)
    (b : ∀ z, 0 < z → 0 ≤ τ z ∧ τ z ≤ K * z ^ (-1 - i)) : IntegrableOn (fun z => τ z * min 1 z) (Ioi 0) := by
  have u : Ioc (0:ℝ) 1 ∪ Ioi 1 = Ioi 0 := Ioc_union_Ioi_eq_Ioi zero_le_one
  have m : Measurable (fun z => τ z * min 1 z) := mτ.mul (measurable_const.min measurable_id)
  rw [← u]
  refine IntegrableOn.union ?_ ?_
  · have A : IntegrableOn (fun z : ℝ => z ^ (-i)) (Ioc 0 1) :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).1
        (intervalIntegral.intervalIntegrable_rpow' (by linarith only [i1]))
    refine (A.const_mul K).mono' m.aestronglyMeasurable
      ((ae_restrict_iff' measurableSet_Ioc).2 (ae_of_all _ fun z hz => ?_))
    obtain ⟨b0, b1⟩ := b z hz.1
    rw [min_eq_right hz.2, Real.norm_of_nonneg (mul_nonneg b0 hz.1.le)]
    refine (mul_le_mul_of_nonneg_right b1 hz.1.le).trans_eq ?_
    have : z ^ (-i) = z ^ (-1 - i) * z := by
      conv_rhs => arg 2; rw [← rpow_one z]
      rw [← rpow_add hz.1]; ring_nf
    rw [this]; ring
  · refine ((integrableOn_Ioi_rpow_of_lt (show -1 - i < -1 by linarith only [i0]) one_pos).const_mul K).mono'
      m.aestronglyMeasurable ((ae_restrict_iff' measurableSet_Ioi).2 (ae_of_all _ fun z hz => ?_))
    have z1 : (1:ℝ) < z := hz
    obtain ⟨b0, b1⟩ := b z (by linarith only [z1])
    rw [min_eq_left z1.le, mul_one, Real.norm_of_nonneg b0]
    exact b1

/-- increments of the kernel `LG` near `1` -/
lemma LG_incr {e z h : ℝ} (e0 : 0 < e) (z0 : 0 < z) (h0 : 0 < h) (h1 : h ≤ 1) :
    |LG e (1 + h) z - LG e 1 z| ≤ 2 ^ (e + 2) * max 1 e * min 1 z * h := by
  have p0 : 0 < e + 1 := by linarith only [e0]
  have E2 : (0:ℝ) < 2 ^ e := rpow_pos_of_pos two_pos _
  have e4 : (2:ℝ) ^ (e + 2) = 4 * 2 ^ e := by rw [rpow_add two_pos, rpow_two]; ring
  have M1 : (1:ℝ) ≤ max 1 e := le_max_left _ _
  have D : ∀ x : ℝ, HasDerivAt (fun x : ℝ => x ^ (e + 1)) ((e + 1) * x ^ e) x := fun x => by
    have := hasDerivAt_rpow_const (x := x) (p := e + 1) (Or.inr (by linarith only [e0]))
    rwa [add_sub_cancel_right] at this
  have mv : ∀ a b : ℝ, 0 ≤ a → a ≤ 2 → 0 ≤ b → b ≤ 2 →
      |b ^ (e + 1) - a ^ (e + 1)| ≤ (e + 1) * 2 ^ e * |b - a| := by
    intro a b a0 a2 b0 b2
    have := (convex_Icc (0:ℝ) 2).norm_image_sub_le_of_norm_hasDerivWithin_le (C := (e + 1) * 2 ^ e)
      (fun x _ => (D x).hasDerivWithinAt) (fun x hx => by
        rw [Real.norm_of_nonneg (mul_nonneg p0.le (rpow_nonneg hx.1 _))]
        exact mul_le_mul_of_nonneg_left (rpow_le_rpow hx.1 hx.2 e0.le) p0.le) ⟨a0, a2⟩ ⟨b0, b2⟩
    simpa only [Real.norm_eq_abs] using this
  unfold LG
  rw [← sub_div, abs_div, abs_of_pos p0, div_le_iff₀ p0]
  rcases le_total (1/2) z with c | c
  · have A := mv 1 (1 + h) zero_le_one one_le_two (by linarith only [h0]) (by linarith only [h1])
    have B := mv (max (1 - z) 0) (max (1 + h - z) 0) (le_max_right _ _)
      (max_le (by linarith only [z0]) two_pos.le) (le_max_right _ _)
      (max_le (by linarith only [z0, h1]) two_pos.le)
    have mm : |max (1 + h - z) 0 - max (1 - z) 0| ≤ h := by
      refine (abs_max_sub_max_le_abs _ _ _).trans_eq ?_
      rw [show 1 + h - z - (1 - z) = h by ring, abs_of_pos h0]
    rw [show 1 + h - 1 = h by ring, abs_of_pos h0] at A
    have B' := B.trans (mul_le_mul_of_nonneg_left mm (by positivity))
    have T : |(1 + h) ^ (e + 1) - max (1 + h - z) 0 ^ (e + 1) - (1 ^ (e + 1) - max (1 - z) 0 ^ (e + 1))|
        ≤ 2 * ((e + 1) * 2 ^ e * h) := by
      rw [show (1 + h) ^ (e + 1) - max (1 + h - z) 0 ^ (e + 1) - (1 ^ (e + 1) - max (1 - z) 0 ^ (e + 1))
        = ((1 + h) ^ (e + 1) - 1 ^ (e + 1)) - (max (1 + h - z) 0 ^ (e + 1) - max (1 - z) 0 ^ (e + 1)) by ring]
      refine (abs_sub _ _).trans ?_
      linarith only [A, B']
    refine T.trans ?_
    have m2 : 1/2 ≤ min 1 z := le_min (by norm_num) c
    have : 2 * 1 * (1/2) ≤ max 1 e * min 1 z * 2 := by
      have := mul_le_mul M1 m2 (by norm_num) (by positivity)
      linarith only [this]
    rw [e4]
    have P : 0 ≤ (e + 1) * 2 ^ e * h := by positivity
    have := mul_le_mul_of_nonneg_left (show 2 ≤ 4 * (max 1 e * min 1 z) by linarith only [this]) P
    linear_combination this
  · have mz : min 1 z = z := min_eq_right (by linarith only [c])
    have E : ∀ x : ℝ, 1 ≤ x → max (x - z) 0 = x - z := fun x hx => max_eq_left (by linarith only [hx, c])
    rw [E 1 le_rfl, E (1 + h) (by linarith only [h0]), mz]
    have D2 : ∀ x : ℝ, HasDerivAt (fun x : ℝ => x ^ (e + 1) - (x - z) ^ (e + 1))
        ((e + 1) * x ^ e - (e + 1) * (x - z) ^ e) x := fun x => (D x).sub ((D (x - z)).comp_sub_const x z)
    have bd : ∀ x ∈ Icc (1:ℝ) (1 + h), ‖(e + 1) * x ^ e - (e + 1) * (x - z) ^ e‖ ≤ (e + 1) * (2 ^ e * max 1 e * z) := by
      intro x hx
      have x1 : 1 ≤ x := hx.1
      have x0 : 0 < x := by linarith only [x1]
      have xz : 0 ≤ x - z := by linarith only [x1, c]
      have mono := rpow_le_rpow xz (show x - z ≤ x by linarith only [z0]) e0.le
      rw [← mul_sub, Real.norm_of_nonneg (mul_nonneg p0.le (sub_nonneg.2 mono))]
      refine mul_le_mul_of_nonneg_left ?_ p0.le
      set t := z / x with ht
      have t0 : 0 ≤ t := div_nonneg z0.le x0.le
      have tz : t ≤ z := div_le_self z0.le x1
      have t1 : t ≤ 1 := by linarith only [tz, c]
      have fac : x - z = x * (1 - t) := by rw [ht]; field_simp
      have B : 1 - max 1 e * t ≤ (1 - t) ^ e := by
        rcases le_total 1 e with k | k
        · have := one_add_mul_self_le_rpow_one_add (show -1 ≤ -t by linarith only [t1]) k
          rw [← sub_eq_add_neg] at this
          rw [max_eq_right k]; linarith only [this]
        · have := rpow_le_rpow_of_exponent_ge' (show 0 ≤ 1 - t by linarith only [t1])
            (show 1 - t ≤ 1 by linarith only [t0]) e0.le k
          rw [rpow_one] at this
          rw [max_eq_left k]; linarith only [this]
      have xe : x ^ e ≤ 2 ^ e := rpow_le_rpow x0.le (by linarith only [hx.2, h1]) e0.le
      have k1 : x ^ e - (x - z) ^ e = x ^ e * (1 - (1 - t) ^ e) := by
        rw [fac, mul_rpow x0.le (by linarith only [t1])]; ring
      rw [k1]
      have k2 : 1 - (1 - t) ^ e ≤ max 1 e * z := by
        have := mul_le_mul_of_nonneg_left tz (show (0:ℝ) ≤ max 1 e by linarith only [M1])
        linarith only [B, this]
      have k3 : 0 ≤ 1 - (1 - t) ^ e := sub_nonneg.2 (rpow_le_one (by linarith only [t1]) (by linarith only [t0]) e0.le)
      exact (mul_le_mul xe k2 k3 E2.le).trans_eq (by ring)
    have := (convex_Icc (1:ℝ) (1 + h)).norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun x _ => (D2 x).hasDerivWithinAt) bd (left_mem_Icc.2 (by linarith only [h0]))
      (right_mem_Icc.2 (by linarith only [h0]))
    rw [Real.norm_eq_abs, Real.norm_eq_abs, show 1 + h - 1 = h by ring, abs_of_pos h0] at this
    refine this.trans ?_
    rw [e4]
    have P : 0 ≤ (e + 1) * (2 ^ e * max 1 e * z) * h := by positivity
    linarith only [P]

/-- the right derivative of `W` at `1` -/
lemma LW_lim {e : ℝ} (e0 : 0 < e) {τ : ℝ → ℝ} (mτ : Measurable τ) (t0 : ∀ z, 0 < z → 0 ≤ τ z)
    (im : IntegrableOn (fun z => τ z * min 1 z) (Ioi 0)) :
    (∀ x, 1 ≤ x → x ≤ 2 → IntegrableOn (fun z => τ z * LG e x z) (Ioi 0)) ∧
    Tendsto (fun h => h⁻¹ * ((∫ z in Ioi 0, τ z * LG e (1 + h) z) - ∫ z in Ioi 0, τ z * LG e 1 z)) (𝓝[>] 0)
      (𝓝 (∫ z in Ioi 0, τ z * (1 - (max (1 - z) 0) ^ e))) := by
  have p0 : 0 < e + 1 := by linarith only [e0]
  have mG : ∀ x, Measurable (fun z => LG e x z) := fun x => by unfold LG; fun_prop
  have iG : ∀ x, 1 ≤ x → x ≤ 2 → IntegrableOn (fun z => τ z * LG e x z) (Ioi 0) := by
    intro x x1 x2
    refine (im.const_mul (2 ^ (e + 1))).mono' ((mτ.mul (mG x)).aestronglyMeasurable)
      ((ae_restrict_iff' measurableSet_Ioi).2 (ae_of_all _ fun z hz => ?_))
    have z0 : 0 < z := hz
    have x0 : 0 < x := by linarith only [x1]
    have G0 : 0 ≤ LG e x z := by
      refine div_nonneg (sub_nonneg.2 (rpow_le_rpow (le_max_right _ _) (max_le (by linarith only [z0]) x0.le) p0.le)) p0.le
    have G1 : LG e x z ≤ x ^ e * min x z := by
      unfold LG
      rw [div_le_iff₀ p0]
      have xp : x ^ (e + 1) = x ^ e * x := by rw [rpow_add x0, rpow_one]
      rcases le_total x z with c | c
      · rw [max_eq_right (by linarith only [c]), min_eq_left c, zero_rpow p0.ne', sub_zero, xp]
        exact le_mul_of_one_le_right (mul_nonneg (rpow_nonneg x0.le _) x0.le) (by linarith only [e0])
      · rw [max_eq_left (by linarith only [c]), min_eq_right c]
        have t1 : z / x ≤ 1 := (div_le_one x0).2 c
        have B := one_add_mul_self_le_rpow_one_add (show -1 ≤ -(z / x) by linarith only [t1])
          (show 1 ≤ e + 1 by linarith only [e0])
        rw [← sub_eq_add_neg] at B
        have fac : x - z = x * (1 - z / x) := by field_simp
        rw [fac, mul_rpow x0.le (by linarith only [t1]), xp]
        have := mul_le_mul_of_nonneg_left B (mul_nonneg (rpow_nonneg x0.le e) x0.le)
        have k : x ^ e * x * (1 + (e + 1) * -(z / x)) = x ^ e * x - x ^ e * z * (e + 1) := by
          field_simp; ring
        have k' : x ^ e * x * (1 + (e + 1) * -(z / x)) ≤ x ^ e * x * (1 - z / x) ^ (e + 1) := this
        linear_combination k' - k
    have G2 : x ^ e * min x z ≤ 2 ^ (e + 1) * min 1 z := by
      have a : x ^ e ≤ 2 ^ e := rpow_le_rpow x0.le x2 e0.le
      have b : min x z ≤ 2 * min 1 z := by
        rcases le_total z 1 with c | c
        · rw [min_eq_right c]; exact (min_le_right _ _).trans (by linarith only [z0])
        · rw [min_eq_left c]; exact (min_le_left _ _).trans (by linarith only [x2])
      refine (mul_le_mul a b (le_min x0.le z0.le) (rpow_nonneg zero_le_two _)).trans_eq ?_
      rw [rpow_add two_pos, rpow_one]; ring
    rw [norm_mul, Real.norm_of_nonneg (t0 z z0), Real.norm_of_nonneg G0]
    exact (mul_le_mul_of_nonneg_left (G1.trans G2) (t0 z z0)).trans_eq (by ring)
  refine ⟨iG, ?_⟩
  have ev : ∀ᶠ h in 𝓝[>] (0:ℝ), 0 < h ∧ h ≤ 1 := by
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Iio_mem_nhds one_pos)] with h a b
    exact ⟨a, le_of_lt b⟩
  have T : Tendsto (fun h => ∫ z in Ioi 0, τ z * (h⁻¹ * (LG e (1 + h) z - LG e 1 z))) (𝓝[>] 0)
      (𝓝 (∫ z in Ioi 0, τ z * (1 - (max (1 - z) 0) ^ e))) := by
    refine tendsto_integral_filter_of_dominated_convergence
      (fun z => 2 ^ (e + 2) * max 1 e * (τ z * min 1 z))
      (Eventually.of_forall fun h => (mτ.mul (((mG _).sub (mG _)).const_mul _)).aestronglyMeasurable)
      (ev.mono fun h hh => (ae_restrict_iff' measurableSet_Ioi).2 (ae_of_all _ fun z hz => ?_))
      (im.const_mul _) ?_
    · have z0 : 0 < z := hz
      rw [norm_mul, norm_mul, Real.norm_of_nonneg (t0 z z0), Real.norm_of_nonneg (inv_nonneg.2 hh.1.le),
        Real.norm_eq_abs]
      have := mul_le_mul_of_nonneg_left (LG_incr e0 z0 hh.1 hh.2) (inv_nonneg.2 hh.1.le)
      refine (mul_le_mul_of_nonneg_left this (t0 z z0)).trans_eq ?_
      have := hh.1.ne'
      field_simp
    · filter_upwards [ae_restrict_mem measurableSet_Ioi, ae_restrict_of_ae (Measure.ae_ne volume (1:ℝ))]
        with z hz n
      have z0 : 0 < z := hz
      refine Tendsto.const_mul _ ?_
      have D : HasDerivAt (fun x => LG e x z) (1 - (max (1 - z) 0) ^ e) 1 := by
        have P : ∀ x : ℝ, HasDerivAt (fun x : ℝ => x ^ (e + 1)) ((e + 1) * x ^ e) x := fun x => by
          have := hasDerivAt_rpow_const (x := x) (p := e + 1) (Or.inr (by linarith only [e0]))
          rwa [add_sub_cancel_right] at this
        rcases lt_or_gt_of_ne n with c | c
        · have h := ((P 1).sub ((P (1 - z)).comp_sub_const 1 z)).div_const (e + 1)
          have ee : (fun x => LG e x z) =ᶠ[𝓝 1] fun x => (x ^ (e + 1) - (x - z) ^ (e + 1)) / (e + 1) := by
            filter_upwards [Ioi_mem_nhds c] with x hx
            have : z < x := hx
            unfold LG; rw [max_eq_left (by linarith only [this])]
          refine (h.congr_of_eventuallyEq ee).congr_deriv ?_
          rw [max_eq_left (by linarith only [c]), one_rpow]
          field_simp
        · have h := ((P 1).sub_const ((0:ℝ) ^ (e + 1))).div_const (e + 1)
          have ee : (fun x => LG e x z) =ᶠ[𝓝 1] fun x => (x ^ (e + 1) - (0:ℝ) ^ (e + 1)) / (e + 1) := by
            filter_upwards [Iio_mem_nhds c] with x hx
            have : x < z := hx
            unfold LG; rw [max_eq_right (by linarith only [this])]
          refine (h.congr_of_eventuallyEq ee).congr_deriv ?_
          rw [max_eq_right (by linarith only [c]), zero_rpow e0.ne', one_rpow]
          field_simp
          ring
      have := hasDerivAt_iff_tendsto_slope_zero.1 D
      simpa only [smul_eq_mul] using this.mono_left (nhdsWithin_mono _ fun x (hx : x ∈ Ioi (0:ℝ)) => ne_of_gt hx)
  refine T.congr' (ev.mono fun h hh => ?_)
  have i1 := iG (1 + h) (by linarith only [hh.1]) (by linarith only [hh.2])
  have i2 := iG 1 le_rfl one_le_two
  have i3 : IntegrableOn (fun z => τ z * LG e (1 + h) z - τ z * LG e 1 z) (Ioi 0) := i1.sub i2
  dsimp only
  rw [← integral_sub i1 i2, ← integral_const_mul]
  congr 1; funext z; ring

/-- `∫_1^∞ x^(-2) 1{y < x < y+z} dx` -/
lemma Lkx {y z : ℝ} (z0 : 0 < z) :
    ∫ x in Ioi (1:ℝ), (Ioo y (y + z)).indicator (fun x => (x ^ 2)⁻¹) x = (max 1 y)⁻¹ - (max 1 (y + z))⁻¹ := by
  have e : Ioi (1:ℝ) ∩ Ioo y (y + z) = Ioo (max 1 y) (y + z) := by
    ext x; simp only [mem_inter_iff, mem_Ioi, mem_Ioo, max_lt_iff, and_assoc]
  rw [setIntegral_indicator measurableSet_Ioo, e]
  rcases le_total (y + z) 1 with c | c
  · have m1 : max 1 (y + z) = 1 := max_eq_left c
    have m2 : max 1 y = 1 := max_eq_left (by linarith only [c, z0])
    rw [m1, m2, Ioo_eq_empty (not_lt.2 c), Measure.restrict_empty, integral_zero_measure, sub_self]
  · have m1 : max 1 (y + z) = y + z := max_eq_right c
    have le : max 1 y ≤ y + z := max_le c (by linarith only [z0])
    have p : (0:ℝ) < max 1 y := lt_of_lt_of_le one_pos (le_max_left _ _)
    rw [m1, ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le le]
    have D : ∀ x ∈ uIcc (max 1 y) (y + z), HasDerivAt (fun x : ℝ => -x⁻¹) ((x ^ 2)⁻¹) x := by
      intro x hx
      rw [uIcc_of_le le] at hx
      have := (hasDerivAt_inv (lt_of_lt_of_le p hx.1).ne').neg
      rwa [neg_neg] at this
    have c2 : ContinuousOn (fun x : ℝ => (x ^ 2)⁻¹) (uIcc (max 1 y) (y + z)) := by
      refine (continuousOn_pow 2).inv₀ fun x hx => ?_
      rw [uIcc_of_le le] at hx
      exact pow_ne_zero 2 (lt_of_lt_of_le p hx.1).ne'
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt D c2.intervalIntegrable]
    ring

set_option maxHeartbeats 400000 in
/-- the mass of one channel outside `(0,1)` -/
lemma Lmass {η τ g : ℝ → ℝ} (mη : Measurable η) (mτ : Measurable τ) (mg : Measurable g)
    (η0 : ∀ y, 0 < y → 0 ≤ η y) (t0 : ∀ z, 0 < z → 0 ≤ τ z) (gη : ∀ y, 0 < y → η y = y * g y)
    (ig : IntegrableOn (fun y => g y * min 1 y) (Ioi 0)) (it : IntegrableOn (fun z => τ z * min 1 z) (Ioi 0))
    (ti : ∀ w, 0 < w → IntegrableOn τ (Ioi w))
    (ite : ∀ x, 1 < x → IntegrableOn (fun y => η y * Ltail τ (x - y)) (Ioo 0 x)) :
    IntegrableOn (fun p : ℝ × ℝ => η p.1 * τ p.2 * ((max 1 p.1)⁻¹ - (max 1 (p.1 + p.2))⁻¹)) (Ioi 0 ×ˢ Ioi 0) ∧
    ∫ x in Ioi (1:ℝ), (x ^ 2)⁻¹ * ∫ y in Ioo 0 x, η y * Ltail τ (x - y)
      = ∫ p in Ioi (0:ℝ) ×ˢ Ioi (0:ℝ), η p.1 * τ p.2 * ((max 1 p.1)⁻¹ - (max 1 (p.1 + p.2))⁻¹) := by
  set Q : Set (ℝ × ℝ) := Ioi 0 ×ˢ Ioi 0 with hQ
  have mQ : MeasurableSet Q := measurableSet_Ioi.prod measurableSet_Ioi
  have g0 : ∀ y, 0 < y → 0 ≤ g y := fun y y0 =>
    nonneg_of_mul_nonneg_right (by rw [← gη y y0]; exact η0 y y0) y0
  set k : ℝ × ℝ → ℝ := fun p => (max 1 p.1)⁻¹ - (max 1 (p.1 + p.2))⁻¹ with hk
  have kb : ∀ y z : ℝ, 0 < y → 0 < z → 0 ≤ k (y, z) ∧ y * k (y, z) ≤ min 1 y * min 1 z := by
    intro y z y0 z0
    have m0 : 0 < max 1 y := lt_of_lt_of_le one_pos (le_max_left _ _)
    have mm : max 1 y ≤ max 1 (y + z) := max_le_max le_rfl (by linarith only [z0])
    refine ⟨sub_nonneg.2 (inv_anti₀ m0 mm), ?_⟩
    simp only [hk]
    rcases le_total 1 y with c | c
    · rw [max_eq_right c, max_eq_right (show 1 ≤ y + z by linarith only [c, z0]), min_eq_left c, one_mul]
      have yz : 0 < y + z := by linarith only [y0, z0]
      have e : y * (y⁻¹ - (y + z)⁻¹) = z / (y + z) := by field_simp; ring
      rw [e, div_le_iff₀ yz]
      rcases le_total z 1 with d | d
      · rw [min_eq_right d]; nlinarith only [c, d, z0]
      · rw [min_eq_left d]; linarith only [y0]
    · rw [max_eq_left c, min_eq_right c, inv_one]
      refine mul_le_mul_of_nonneg_left (le_min ?_ ?_) y0.le
      · have := inv_nonneg.2 (le_trans zero_le_one (le_max_left 1 (y + z)))
        linarith only [this]
      · rcases le_total (y + z) 1 with d | d
        · rw [max_eq_left d, inv_one]; linarith only [z0]
        · rw [max_eq_right d]
          have yz : 0 < y + z := by linarith only [y0, z0]
          have e : 1 - (y + z)⁻¹ = (y + z - 1) / (y + z) := by field_simp
          rw [e, div_le_iff₀ yz]; nlinarith only [c, d, z0, y0]
  have mk : Measurable k := by fun_prop
  have iF : IntegrableOn (fun p : ℝ × ℝ => η p.1 * τ p.2 * k p) Q := by
    have maj : IntegrableOn (fun p : ℝ × ℝ => (g p.1 * min 1 p.1) * (τ p.2 * min 1 p.2)) Q := by
      rw [IntegrableOn, hQ, Measure.volume_eq_prod, ← Measure.prod_restrict]
      exact ig.mul_prod it
    refine maj.mono' (Measurable.aestronglyMeasurable (by fun_prop))
      ((ae_restrict_iff' mQ).2 (ae_of_all _ fun p hp => ?_))
    have y0 : 0 < p.1 := hp.1
    have z0 : 0 < p.2 := hp.2
    obtain ⟨k0, k1⟩ := kb p.1 p.2 y0 z0
    have G := g0 _ y0
    have T := t0 _ z0
    have := η0 _ y0
    rw [Real.norm_of_nonneg (by positivity)]
    have := mul_le_mul_of_nonneg_left k1 (mul_nonneg G T)
    rw [gη _ y0]
    linear_combination this
  refine ⟨iF, ?_⟩
  set H : ℝ × (ℝ × ℝ) → ℝ := fun w => (Ioo w.2.1 (w.2.1 + w.2.2)).indicator (fun x => (x ^ 2)⁻¹) w.1
      * (η w.2.1 * τ w.2.2) with hH
  have mH : Measurable H := by
    have : H = fun w => {w : ℝ × (ℝ × ℝ) | w.2.1 < w.1 ∧ w.1 < w.2.1 + w.2.2}.indicator (fun w => (w.1 ^ 2)⁻¹) w
        * (η w.2.1 * τ w.2.2) := by
      funext w
      simp only [hH]
      congr 1
    rw [this]
    refine (Measurable.indicator (by fun_prop) ?_).mul (by fun_prop)
    exact (measurableSet_lt (by fun_prop) measurable_fst).inter (measurableSet_lt measurable_fst (by fun_prop))
  have val : ∀ p ∈ Q, ∫ x in Ioi (1:ℝ), H (x, p) = η p.1 * τ p.2 * k p := by
    intro p hp
    simp only [hH]
    rw [integral_mul_const, Lkx hp.2]
    ring
  have iH : Integrable H ((volume.restrict (Ioi (1:ℝ))).prod (volume.restrict Q)) := by
    refine (integrable_prod_iff' mH.aestronglyMeasurable).2 ⟨?_, ?_⟩
    · refine (ae_restrict_iff' mQ).2 (ae_of_all _ fun p _ => ?_)
      have i2 : IntegrableOn (fun x : ℝ => (x ^ 2)⁻¹) (Ioi 1) := by
        refine (integrableOn_Ioi_rpow_of_lt (show (-2:ℝ) < -1 by norm_num) one_pos).congr_fun
          (fun x hx => ?_) measurableSet_Ioi
        have x0 : (0:ℝ) < x := lt_trans one_pos hx
        show x ^ (-2:ℝ) = (x ^ 2)⁻¹
        rw [rpow_neg x0.le, rpow_two]
      have := (i2.indicator (measurableSet_Ioo (a := p.1) (b := p.1 + p.2))).mul_const (η p.1 * τ p.2)
      exact this
    · refine iF.congr ((ae_restrict_iff' mQ).2 (ae_of_all _ fun p hp => ?_))
      show η p.1 * τ p.2 * k p = ∫ x in Ioi (1:ℝ), ‖H (x, p)‖
      rw [← val p hp]
      refine setIntegral_congr_fun measurableSet_Ioi fun x _ => (Real.norm_of_nonneg ?_).symm
      exact mul_nonneg (indicator_nonneg (fun _ _ => inv_nonneg.2 (sq_nonneg _)) _)
        (mul_nonneg (η0 _ hp.1) (t0 _ hp.2))
  have term : ∀ x : ℝ, 1 < x → (x ^ 2)⁻¹ * (∫ y in Ioo 0 x, η y * Ltail τ (x - y)) = ∫ p in Q, H (x, p) := by
    intro x x1
    have inner : ∀ y ∈ Ioi (0:ℝ), ∫ z in Ioi 0, H (x, (y, z))
        = (Ioo 0 x).indicator (fun y => (x ^ 2)⁻¹ * (η y * Ltail τ (x - y))) y := by
      intro y hy
      have y0 : (0:ℝ) < y := hy
      by_cases c : y < x
      · have w0 : 0 < x - y := by linarith only [c]
        rw [indicator_of_mem (show y ∈ Ioo 0 x from ⟨y0, c⟩)]
        have e : ∀ z ∈ Ioi (0:ℝ), H (x, (y, z)) = (Ioi (x - y)).indicator (fun z => (x ^ 2)⁻¹ * (η y * τ z)) z := by
          intro z _
          by_cases d : x - y < z
          · have m : x ∈ Ioo y (y + z) := ⟨c, by linarith only [d]⟩
            simp only [hH, indicator_of_mem m, indicator_of_mem (show z ∈ Ioi (x - y) from d)]
          · have m : x ∉ Ioo y (y + z) := fun m => d (by linarith only [m.2])
            simp only [hH, indicator_of_notMem m, indicator_of_notMem (show z ∉ Ioi (x - y) from d), zero_mul]
        rw [setIntegral_congr_fun measurableSet_Ioi e, setIntegral_indicator measurableSet_Ioi,
          inter_eq_right.2 (Ioi_subset_Ioi w0.le), integral_const_mul, integral_const_mul]
        rfl
      · rw [indicator_of_notMem (show y ∉ Ioo 0 x from fun m => c m.2)]
        have e : ∀ z, H (x, (y, z)) = 0 := fun z => by
          have m : x ∉ Ioo y (y + z) := fun m => c m.1
          simp only [hH, indicator_of_notMem m, zero_mul]
        simp only [e, integral_zero]
    have iHx : IntegrableOn (fun p : ℝ × ℝ => H (x, p)) Q := by
      rw [IntegrableOn, hQ, Measure.volume_eq_prod, ← Measure.prod_restrict]
      refine (integrable_prod_iff (f := fun p : ℝ × ℝ => H (x, p))
        (mH.comp measurable_prodMk_left).aestronglyMeasurable).2 ⟨?_, ?_⟩
      · refine (ae_restrict_iff' measurableSet_Ioi).2 (ae_of_all _ fun y hy => ?_)
        have y0 : (0:ℝ) < y := hy
        by_cases c : y < x
        · have w0 : 0 < x - y := by linarith only [c]
          have i1 : IntegrableOn (fun z => (Ioi (x - y)).indicator (fun z => (x ^ 2)⁻¹ * (η y * τ z)) z) (Ioi 0) :=
            (IntegrableOn.integrable_indicator (f := fun z => (x ^ 2)⁻¹ * (η y * τ z))
              (((ti _ w0).const_mul (η y)).const_mul ((x ^ 2)⁻¹)) measurableSet_Ioi).integrableOn
          refine i1.congr (ae_of_all _ fun z => ?_)
          by_cases d : x - y < z
          · have m : x ∈ Ioo y (y + z) := ⟨c, by linarith only [d]⟩
            simp only [hH, indicator_of_mem m, indicator_of_mem (show z ∈ Ioi (x - y) from d)]
          · have m : x ∉ Ioo y (y + z) := fun m => d (by linarith only [m.2])
            simp only [hH, indicator_of_notMem m, indicator_of_notMem (show z ∉ Ioi (x - y) from d), zero_mul]
        · refine (integrable_zero _ _ _).congr (ae_of_all _ fun z => ?_)
          have m : x ∉ Ioo y (y + z) := fun m => c m.1
          simp only [hH, indicator_of_notMem m, zero_mul, Pi.zero_apply]
      · have i1 : IntegrableOn (fun y => (Ioo 0 x).indicator (fun y => (x ^ 2)⁻¹ * (η y * Ltail τ (x - y))) y)
            (Ioi 0) :=
          (IntegrableOn.integrable_indicator (f := fun y => (x ^ 2)⁻¹ * (η y * Ltail τ (x - y)))
            ((ite x x1).const_mul ((x ^ 2)⁻¹)) measurableSet_Ioo).integrableOn
        refine i1.congr ((ae_restrict_iff' measurableSet_Ioi).2 (ae_of_all _ fun y hy => ?_))
        show (Ioo 0 x).indicator (fun y => (x ^ 2)⁻¹ * (η y * Ltail τ (x - y))) y = ∫ z in Ioi 0, ‖H (x, (y, z))‖
        rw [← inner y hy]
        refine integral_congr_ae ((ae_restrict_iff' measurableSet_Ioi).2 (ae_of_all _ fun z hz => ?_))
        exact (Real.norm_of_nonneg (mul_nonneg (indicator_nonneg (fun _ _ => inv_nonneg.2 (sq_nonneg _)) _)
          (mul_nonneg (η0 _ hy) (t0 _ hz)))).symm
    have it2 : ∫ p in Q, H (x, p) = ∫ y in Ioi 0, ∫ z in Ioi 0, H (x, (y, z)) := by
      rw [hQ, Measure.volume_eq_prod, setIntegral_prod _ (by rw [← Measure.volume_eq_prod, ← hQ]; exact iHx)]
    rw [it2, setIntegral_congr_fun measurableSet_Ioi inner, setIntegral_indicator measurableSet_Ioo,
      inter_eq_right.2 Ioo_subset_Ioi_self, integral_const_mul]
  rw [setIntegral_congr_fun measurableSet_Ioi term, integral_integral_swap (f := fun x p => H (x, p)) iH]
  exact setIntegral_congr_fun mQ val

end
end Smol1
