import Pos.S15Ia
/-! S15 profile estimates, part e: the upper comparison (NEXT-ENTRY, NEXT-FALL, ASCENT-LOWER-FALL §1):
the primitive `S`, the two sign lemmas and the facts at one time that the table rows use. -/
open MeasureTheory Set Filter Topology Real Bio.smoluchowski_self_similar_uniqueness
namespace Smol1
noncomputable section

/-! ### the primitive `S` with `P S' = Z₊ - n` -/
/-- the coefficient `1 + λ b` on the six intervals -/
def si_c (v1 v2 v3 v4 v5 c1 c2 c3 c4 c5 c6 x : ℝ) : ℝ :=
  if x ≤ v1 then c1 else if x ≤ v2 then c2 else if x ≤ v3 then c3 else if x ≤ v4 then c4
    else if x ≤ v5 then c5 else c6
def si_intg (n : ℝ) (c : ℝ → ℝ) (x : ℝ) : ℝ := (max n (c x * x) - n) / x
def si_S (n p0 : ℝ) (c : ℝ → ℝ) (x : ℝ) : ℝ := ∫ v in p0..x, si_intg n c v

lemma si_c_meas (v1 v2 v3 v4 v5 c1 c2 c3 c4 c5 c6 : ℝ) : Measurable (si_c v1 v2 v3 v4 v5 c1 c2 c3 c4 c5 c6) := by
  unfold si_c
  exact Measurable.ite measurableSet_Iic measurable_const <| Measurable.ite measurableSet_Iic measurable_const <|
    Measurable.ite measurableSet_Iic measurable_const <| Measurable.ite measurableSet_Iic measurable_const <|
    Measurable.ite measurableSet_Iic measurable_const measurable_const

lemma si_intg_ii {n p0 C x y : ℝ} {c : ℝ → ℝ} (mc : Measurable c) (hC : ∀ z, |c z| ≤ C) (p00 : 0 < p0)
    (hx : p0 ≤ x) (hy : p0 ≤ y) : IntervalIntegrable (si_intg n c) volume x y := by
  have m : Measurable (si_intg n c) := by unfold si_intg; exact
    ((measurable_const.max (mc.mul measurable_id)).sub measurable_const).div measurable_id
  rw [intervalIntegrable_iff]
  refine Measure.integrableOn_of_bounded (M := (|n| + C * max x y + |n|) / p0)
    (by rw [uIoc, Real.volume_Ioc]; exact ENNReal.ofReal_ne_top) m.aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_uIoc] with z hz
  have z0 : p0 ≤ z := (le_min hx hy).trans hz.1.le
  have zu : z ≤ max x y := hz.2
  have zp : 0 < z := p00.trans_le z0
  rw [si_intg, Real.norm_eq_abs, abs_div, abs_of_pos zp]
  have C0 : 0 ≤ C := (abs_nonneg _).trans (hC 0)
  refine div_le_div₀ (by have := mul_nonneg C0 (le_trans zp.le zu); positivity) ?_ p00 z0
  refine (abs_sub _ _).trans (add_le_add ?_ le_rfl)
  refine (abs_max_le_max_abs_abs).trans (max_le (le_add_of_nonneg_right (mul_nonneg C0 (zp.le.trans zu))) ?_)
  rw [abs_mul, abs_of_pos zp]
  exact (mul_le_mul (hC z) zu zp.le C0).trans (le_add_of_nonneg_left (abs_nonneg _))

lemma si_inv {x y : ℝ} (h : (0:ℝ) ∉ uIcc x y) : IntervalIntegrable (fun z : ℝ => z⁻¹) volume x y :=
  intervalIntegral.intervalIntegrable_inv (fun _ hx e => h (e ▸ hx)) continuousOn_id

/-- one piece with `c l ≥ n` -/
lemma si_I {n c l v : ℝ} (n0 : 0 < n) (l0 : 0 < l) (lv : l ≤ v) (h : n ≤ c * l) (c0 : 0 ≤ c) :
    ∫ x in l..v, (max n (c * x) - n) / x = c * (v - l) - n * (log v - log l) := by
  have e : EqOn (fun x => (max n (c * x) - n) / x) (fun x => c - n * x⁻¹) (uIcc l v) := by
    intro x hx
    rw [uIcc_of_le lv] at hx
    have x0 : 0 < x := l0.trans_le hx.1
    have : n ≤ c * x := h.trans (mul_le_mul_of_nonneg_left hx.1 c0)
    simp only [max_eq_right this]; field_simp
  have z : (0:ℝ) ∉ uIcc l v := by rw [uIcc_of_le lv]; exact fun h => absurd h.1 (not_le.2 l0)
  rw [intervalIntegral.integral_congr e, intervalIntegral.integral_sub intervalIntegrable_const
    ((si_inv z).const_mul n),
    intervalIntegral.integral_const, intervalIntegral.integral_const_mul, integral_inv z,
    log_div (l0.trans_le lv).ne' l0.ne', smul_eq_mul]
  ring
/-- the first piece, which starts below `n/c` -/
lemma si_I1 {n c l v : ℝ} (n0 : 0 < n) (l0 : 0 < l) (c0 : 0 < c) (h : c * l ≤ n) (h' : n ≤ c * v) :
    ∫ x in l..v, (max n (c * x) - n) / x = c * v - n - n * log (c * v / n) := by
  set m := n / c with hm
  have m0 : 0 < m := div_pos n0 c0
  have cm : c * m = n := by rw [hm]; field_simp
  have lm : l ≤ m := by rw [hm, le_div_iff₀ c0]; linarith
  have mv : m ≤ v := by rw [hm, div_le_iff₀ c0]; linarith
  have ii : ∀ x y : ℝ, 0 < x → 0 < y → IntervalIntegrable (fun z => (max n (c * z) - n) / z) volume x y := by
    intro x y x0 y0
    refine ContinuousOn.intervalIntegrable (ContinuousOn.div (by fun_prop) continuousOn_id fun z hz h => ?_)
    have : min x y ≤ z := hz.1
    have := lt_min x0 y0
    have h' : z = 0 := h
    linarith
  rw [← intervalIntegral.integral_add_adjacent_intervals (ii l m l0 m0) (ii m v m0 (m0.trans_le mv))]
  have z : ∫ x in l..m, (max n (c * x) - n) / x = 0 := by
    rw [intervalIntegral.integral_congr (g := fun _ => (0:ℝ)) (fun x hx => ?_), intervalIntegral.integral_zero]
    rw [uIcc_of_le lm] at hx
    have : c * x ≤ n := cm ▸ mul_le_mul_of_nonneg_left hx.2 c0.le
    simp [max_eq_left this]
  rw [z, zero_add, si_I n0 m0 mv cm.ge c0.le, mul_sub, cm,
    log_div (mul_pos c0 (m0.trans_le mv)).ne' n0.ne', log_mul c0.ne' (m0.trans_le mv).ne', hm,
    log_div n0.ne' c0.ne']
  ring

/-- the left derivative of `S` on an interval where `c` is constant on `(l, x]` -/
lemma si_S_deriv {n p0 C l x k : ℝ} {c : ℝ → ℝ} (mc : Measurable c) (hC : ∀ z, |c z| ≤ C) (p00 : 0 < p0)
    (pl : p0 ≤ l) (lx : l < x) (hk : ∀ z ∈ Ioc l x, c z = k) :
    HasDerivWithinAt (si_S n p0 c) ((max n (k * x) - n) / x) (Iic x) x := by
  have x0 : 0 < x := p00.trans_le (pl.trans lx.le)
  set g : ℝ → ℝ := fun z => (max n (k * z) - n) / z with hg
  have cg : ContinuousOn g (Ioi 0) :=
    ContinuousOn.div (by fun_prop) continuousOn_id fun z hz => ne_of_gt hz
  have ig : IntervalIntegrable g volume l x := by
    refine (cg.mono fun z hz => ?_).intervalIntegrable
    rw [uIcc_of_le lx.le] at hz
    exact p00.trans_le (pl.trans hz.1)
  have d : HasDerivAt (fun y => ∫ z in l..y, g z) (g x) x :=
    intervalIntegral.integral_hasDerivAt_right ig (cg.stronglyMeasurableAtFilter isOpen_Ioi x x0)
      (cg.continuousAt (isOpen_Ioi.mem_nhds x0))
  have e : ∀ y ∈ Ioc l x, si_S n p0 c y = si_S n p0 c l + ∫ z in l..y, g z := by
    intro y hy
    unfold si_S
    rw [← intervalIntegral.integral_add_adjacent_intervals (si_intg_ii mc hC p00 le_rfl pl)
      (si_intg_ii mc hC p00 pl (pl.trans hy.1.le))]
    congr 1
    refine intervalIntegral.integral_congr_ae (.of_forall fun z hz => ?_)
    rw [uIoc_of_le hy.1.le] at hz
    rw [si_intg, hk z ⟨hz.1, hz.2.trans hy.2⟩]
  refine (d.hasDerivWithinAt.const_add (si_S n p0 c l)).congr_of_eventuallyEq ?_ (e x ⟨lx, le_rfl⟩)
  filter_upwards [Ioc_mem_nhdsLE lx] with y hy using e y hy

lemma si_S_cont {n p0 C M : ℝ} {c : ℝ → ℝ} (mc : Measurable c) (hC : ∀ z, |c z| ≤ C) (p00 : 0 < p0) (pM : p0 ≤ M) :
    ContinuousOn (si_S n p0 c) (Icc p0 M) := by
  have := intervalIntegral.continuousOn_primitive_interval' (si_intg_ii (n := n) mc hC p00 le_rfl pM)
    (left_mem_uIcc (a := p0) (b := M))
  rwa [uIcc_of_le pM] at this

/-- `S M - S P ≥ M - v - n log (M/v)` for `P ≤ v ≤ M` -/
lemma si_S_gap {n p0 C P v M : ℝ} {c : ℝ → ℝ} (mc : Measurable c) (hC : ∀ z, |c z| ≤ C) (p00 : 0 < p0)
    (c1 : ∀ z, 1 ≤ c z) (pP : p0 ≤ P) (Pv : P ≤ v) (vM : v ≤ M) :
    M - v - n * log (M / v) ≤ si_S n p0 c M - si_S n p0 c P := by
  have v0 : 0 < v := p00.trans_le (pP.trans Pv)
  have M0 : 0 < M := v0.trans_le vM
  have i1 := si_intg_ii (n := n) mc hC p00 le_rfl pP
  have i2 := si_intg_ii (n := n) mc hC p00 pP (pP.trans Pv)
  have i3 := si_intg_ii (n := n) mc hC p00 (pP.trans Pv) (pP.trans (Pv.trans vM))
  have e : si_S n p0 c M - si_S n p0 c P = (∫ z in P..v, si_intg n c z) + ∫ z in v..M, si_intg n c z := by
    unfold si_S
    rw [intervalIntegral.integral_add_adjacent_intervals i2 i3, ← intervalIntegral.integral_add_adjacent_intervals i1
      (i2.trans i3)]
    ring
  have z1 : 0 ≤ ∫ z in P..v, si_intg n c z := by
    refine intervalIntegral.integral_nonneg Pv fun z hz => ?_
    have z0 : 0 < z := p00.trans_le (pP.trans hz.1)
    exact div_nonneg (sub_nonneg.2 (le_max_left _ _)) z0.le
  have z0v : (0:ℝ) ∉ uIcc v M := by rw [uIcc_of_le vM]; exact fun h => absurd h.1 (not_le.2 v0)
  have ii : IntervalIntegrable (fun z : ℝ => 1 - n * z⁻¹) volume v M :=
    intervalIntegrable_const.sub ((si_inv z0v).const_mul n)
  have z2 : ∫ z in v..M, (1 - n * z⁻¹) ≤ ∫ z in v..M, si_intg n c z := by
    refine intervalIntegral.integral_mono_on vM ii i3 fun z hz => ?_
    have z0 : 0 < z := v0.trans_le hz.1
    rw [si_intg, le_div_iff₀ z0, sub_mul, one_mul, mul_assoc, inv_mul_cancel₀ z0.ne', mul_one]
    have h1 : z ≤ c z * z := le_mul_of_one_le_left z0.le (c1 z)
    have h2 : c z * z ≤ max n (c z * z) := le_max_right _ _
    linarith
  rw [intervalIntegral.integral_sub intervalIntegrable_const
    ((si_inv z0v).const_mul n),
    intervalIntegral.integral_const, intervalIntegral.integral_const_mul, integral_inv z0v, smul_eq_mul, mul_one] at z2
  rw [e]; linarith

/-! ### the two signs -/
/-- the quadratic of NEXT-ENTRY: `e (1-f) + za f - k f (1-f) ≥ 0` -/
lemma si_quad {e za k f : ℝ} (e0 : 0 ≤ e) (z0 : 0 ≤ za) (f0 : 0 ≤ f) (f1 : f ≤ 1)
    (h : k - e - za ≤ 0 ∨ (k - e - za) ^ 2 ≤ 4 * e * za) : k * f * (1 - f) ≤ e * (1 - f) + za * f := by
  have g0 : 0 ≤ 1 - f := by linarith
  rcases le_or_gt (k - e - za) 0 with c | c
  · have h1 : k * f * (1 - f) ≤ (e + za) * f * (1 - f) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith) f0) g0
    have h2 : 0 ≤ e * (1 - f) * (1 - f) := mul_nonneg (mul_nonneg e0 g0) g0
    have h3 : 0 ≤ za * f * f := mul_nonneg (mul_nonneg z0 f0) f0
    nlinarith only [h1, h2, h3]
  · have d : (k - e - za) ^ 2 ≤ 4 * e * za := h.resolve_left (not_le.2 c)
    have k0 : 0 < k := by linarith
    have s : 0 ≤ 4 * k * (e * (1 - f) + za * f - k * f * (1 - f)) := by
      have := sq_nonneg (2 * k * f + (za - e - k))
      nlinarith only [this, d]
    have := (mul_nonneg_iff_of_pos_left (show 0 < 4 * k by linarith)).1 s
    linarith

/-- the sign from `J ≤ Z` and `y < L` (the initial rows) -/
lemma si_sign_direct {n b L f y F g J Z : ℝ} (F0 : 0 < F) (gy : g = y * F) (yL : y ≤ L) (hf : L * F = b * f)
    (b0 : 0 < b) (f1 : f ≤ 1) (nZ : n ≤ Z) (JZ : J ≤ Z) :
    (Z - n) * (g - L * F) + (b - L * F) * (J - Z) ≤ 0 := by
  have h1 : g - L * F ≤ 0 := by
    have := mul_le_mul_of_nonneg_right yL F0.le
    linarith
  have h2 : 0 ≤ b - L * F := by
    have := mul_le_mul_of_nonneg_left f1 b0.le
    linarith
  exact add_nonpos (mul_nonpos_of_nonneg_of_nonpos (by linarith) h1)
    (mul_nonpos_of_nonneg_of_nonpos h2 (by linarith))

/-- the sign from the quadratic of NEXT-ENTRY (the later rows) -/
lemma si_sign_quad {n b B L f y q F g P J Z Mb U D j s ν lam z : ℝ} (b0 : 0 < b) (bB : b ≤ B) (P0 : 0 < P)
    (L0 : 0 < L) (f0 : 0 < f) (f1 : f < 1) (q0 : 0 ≤ q) (hF : L * F = b * f) (gy : g = y * F)
    (y0 : 0 ≤ y) (UD : 1 / L < U - D) (D0 : 0 ≤ D) (hy : y * (U - D * f) ≤ 1) (j0 : 0 ≤ j) (s0 : 0 ≤ s) (ν0 : 0 ≤ ν)
    (hq : q ≤ b * (j + s * f)) (Mb0 : 0 ≤ Mb) (hMb : Mb ≤ 1 + ν * b) (hJ : J = P * Mb * (1 + y * q))
    (hZ : Z = (1 + lam * b) * P) (nZ : n ≤ Z) (z0 : 0 ≤ z) (hz : z * (P * b) ≤ Z - n) (lν : ν ≤ lam)
    (quad : (1 - f) * ((((lam - ν) * D + (1 + ν * B) * s)) * f - ((lam - ν) * U - (1 + ν * B) * j))
      ≤ z * f * (U - D * f - 1 / L)) :
    (Z - n) * (g - L * F) + (b - L * F) * (J - Z) ≤ 0 := by
  have F0 : 0 < F := by
    have := mul_pos b0 f0
    rw [← hF] at this
    exact (mul_pos_iff_of_pos_left L0).1 this
  set Y := U - D * f with hY
  have DY : U - D ≤ Y := by
    have := mul_le_mul_of_nonneg_left f1.le D0
    linarith
  have Y0 : 0 < Y := by
    have : 0 < 1 / L := by positivity
    linarith
  have LY : 1 < L * Y := by
    have h : 1 / L < Y := UD.trans_le DY
    rw [div_lt_iff₀ L0] at h; linarith
  have eF : F = b * f / L := by rw [eq_div_iff L0.ne']; linarith
  -- the first term
  have t1 : (Z - n) * (g - L * F) ≤ -(z * (P * b) * (F * (L - 1 / Y))) := by
    have yY : y ≤ 1 / Y := by rw [le_div_iff₀ Y0]; exact hy
    have c : 0 ≤ F * (L - 1 / Y) := by
      refine mul_nonneg F0.le (sub_nonneg.2 ?_)
      rw [div_le_iff₀ Y0]; linarith
    have e : g - L * F ≤ -(F * (L - 1 / Y)) := by
      have := mul_le_mul_of_nonneg_right yY F0.le
      rw [gy]; nlinarith only [this]
    have h1 := mul_le_mul_of_nonneg_left e (show 0 ≤ Z - n by linarith)
    have h2 := mul_le_mul_of_nonneg_right hz c
    nlinarith only [h1, h2]
  -- the second term
  have yY : y ≤ 1 / Y := by rw [le_div_iff₀ Y0]; exact hy
  have JZ : J - Z ≤ P * b * ((ν - lam) + (1 + ν * B) * (j + s * f) / Y) := by
    have yq : y * q ≤ b * ((j + s * f) / Y) := by
      have h := mul_le_mul yY hq q0 (by positivity)
      have e : 1 / Y * (b * (j + s * f)) = b * ((j + s * f) / Y) := by ring
      linarith
    have jf : 0 ≤ (j + s * f) / Y := div_nonneg (add_nonneg j0 (mul_nonneg s0 f0.le)) Y0.le
    have h1 : Mb * (1 + y * q) ≤ (1 + ν * b) * (1 + b * ((j + s * f) / Y)) :=
      mul_le_mul hMb (by linarith) (add_nonneg zero_le_one (mul_nonneg y0 q0)) (add_nonneg zero_le_one (mul_nonneg ν0 b0.le))
    have h2 : (1 + ν * b) * (1 + b * ((j + s * f) / Y)) ≤ 1 + ν * b + b * ((1 + ν * B) * ((j + s * f) / Y)) := by
      have := mul_le_mul_of_nonneg_left bB (mul_nonneg (mul_nonneg ν0 b0.le) jf)
      nlinarith only [this]
    have h3 := mul_le_mul_of_nonneg_left (h1.trans h2) P0.le
    rw [hJ, hZ]
    have e : P * b * ((ν - lam) + (1 + ν * B) * (j + s * f) / Y)
        = P * (1 + ν * b + b * ((1 + ν * B) * ((j + s * f) / Y))) - (1 + lam * b) * P := by ring
    rw [e, mul_assoc]; linarith
  have e2 : (ν - lam) + (1 + ν * B) * (j + s * f) / Y
      = ((((lam - ν) * D + (1 + ν * B) * s)) * f - ((lam - ν) * U - (1 + ν * B) * j)) / Y := by
    have := Y0.ne'
    rw [eq_div_iff Y0.ne', add_mul, div_mul_cancel₀ _ Y0.ne', hY]; ring
  have bLF : b - L * F = b * (1 - f) := by rw [hF]; ring
  have t2 : (b - L * F) * (J - Z) ≤ b * (1 - f) * (P * b * ((ν - lam) + (1 + ν * B) * (j + s * f) / Y)) := by
    rw [bLF]
    exact mul_le_mul_of_nonneg_left JZ (mul_nonneg b0.le (by linarith))
  have key : b * (1 - f) * (P * b * ((ν - lam) + (1 + ν * B) * (j + s * f) / Y)) ≤ z * (P * b) * (F * (L - 1 / Y)) := by
    have c : 0 ≤ P * b ^ 2 / Y := by positivity
    have h := mul_le_mul_of_nonneg_left quad c
    have e3 : F * (L - 1 / Y) = b * f / L * (L - 1 / Y) := by rw [← eF]
    have el : b * (1 - f) * (P * b * ((ν - lam) + (1 + ν * B) * (j + s * f) / Y))
        = P * b ^ 2 / Y * ((1 - f) * ((((lam - ν) * D + (1 + ν * B) * s)) * f - ((lam - ν) * U - (1 + ν * B) * j))) := by
      rw [e2]; ring
    have er : z * (P * b) * (F * (L - 1 / Y)) = P * b ^ 2 / Y * (z * f * (Y - 1 / L)) := by
      rw [e3]; field_simp
    rw [el, er]; exact h
  linarith

/-- `g < b` on a row: `U - D > 1/L` -/
lemma si_small {b L f y F g U D : ℝ} (b0 : 0 < b) (L0 : 0 < L) (f0 : 0 < f) (f1 : f < 1) (hF : L * F = b * f)
    (gy : g = y * F) (UD : 1 / L < U - D) (D0 : 0 ≤ D) (hy : y * (U - D * f) ≤ 1) : g < b := by
  have F0 : 0 < F := by
    have := mul_pos b0 f0
    rw [← hF] at this
    exact (mul_pos_iff_of_pos_left L0).1 this
  have DY : U - D ≤ U - D * f := by
    have := mul_le_mul_of_nonneg_left f1.le D0
    linarith
  have LY : 1 < L * (U - D * f) := by
    have h : 1 / L < U - D * f := UD.trans_le DY
    rw [div_lt_iff₀ L0] at h; linarith
  have Y0 : 0 < U - D * f := lt_trans (by positivity) (UD.trans_le DY)
  have h1 : g * (U - D * f) ≤ F := by
    have := mul_le_mul_of_nonneg_right hy F0.le
    rw [gy]; linarith
  have h2 : F < b * (U - D * f) := by
    have h3 : L * F < b * (L * (U - D * f)) := by
      rw [hF]
      exact mul_lt_mul_of_pos_left (f1.trans LY) b0
    have e : b * (L * (U - D * f)) = L * (b * (U - D * f)) := by ring
    rw [e] at h3
    exact lt_of_mul_lt_mul_left h3 L0.le
  exact lt_of_mul_lt_mul_right (h1.trans_lt h2) Y0.le

/-! ### facts at one time -/
/-- `(1-β) e^{cβ}` increases while `c (1 - β) ≥ 1` -/
lemma si_mono_e {β β0 c : ℝ} (h : β ≤ β0) (hc : 1 ≤ c * (1 - β0)) (b1 : β0 ≤ 1) (c0 : 0 ≤ c) :
    (1 - β) * exp (c * β) ≤ (1 - β0) * exp (c * β0) := by
  have e : exp (c * β0) = exp (c * β) * exp (c * (β0 - β)) := by rw [← exp_add]; ring_nf
  have h1 := add_one_le_exp (c * (β0 - β))
  have h2 : 1 - β ≤ (1 - β0) * (c * (β0 - β) + 1) := by
    have := mul_le_mul_of_nonneg_right hc (show 0 ≤ β0 - β by linarith)
    nlinarith only [this]
  have h3 := mul_le_mul_of_nonneg_left h1 (show 0 ≤ 1 - β0 by linarith)
  have h4 := mul_le_mul_of_nonneg_left (h2.trans h3) (exp_pos (c * β)).le
  rw [e]; linarith

/-- the tangent to `q^{1-β}` at `x0`: `F = q(1-w) ≥ q(1 - Bc P) - Ac b P` -/
lemma si_qtan {a b P q u w x0 β0 X Bc Ac : ℝ} (b0 : 0 < b) (a0 : 0 < a) (P0 : 0 ≤ P) (q0 : 0 < q) (u0 : 0 ≤ u)
    (u1 : u ≤ 1) (wP : w ≤ P * (u / q) ^ (b / a)) (x00 : 0 < x0) (x01 : x0 ≤ 1) (hβ : b / a ≤ β0) (β01 : β0 ≤ 1)
    (hc : 1 ≤ -log x0 * (1 - β0)) (hX : exp (-log x0 * β0) ≤ X) (hB : (1 - β0) * X ≤ Bc) (hA : x0 * X ≤ Ac * a) :
    q * (1 - Bc * P) - Ac * b * P ≤ q * (1 - w) := by
  set β := b / a with hβd
  have β00 : 0 ≤ β := div_nonneg b0.le a0.le
  have β1 : β ≤ 1 := hβ.trans β01
  set c := -log x0 with hcd
  have c0 : 0 ≤ c := by have := log_nonpos x00.le x01; linarith
  have eX : x0 ^ (-β) = exp (c * β) := by
    rw [rpow_def_of_pos x00]; congr 1; rw [hcd]; ring
  have X1 : exp (c * β) ≤ X := le_trans (exp_le_exp.2 (mul_le_mul_of_nonneg_left hβ c0)) hX
  have w1 : w ≤ P * q ^ (-β) := by
    refine wP.trans (mul_le_mul_of_nonneg_left ?_ P0)
    rw [rpow_neg q0.le, ← inv_rpow q0.le]
    refine rpow_le_rpow (div_nonneg u0 q0.le) ?_ β00
    rw [div_eq_mul_inv]
    exact mul_le_of_le_one_left (inv_nonneg.2 q0.le) u1
  have tan : q ^ (1 - β) ≤ (1 - β) * x0 ^ (-β) * q + β * x0 * x0 ^ (-β) := by
    have g := geom_mean_le_arith_mean2_weighted (show 0 ≤ 1 - β by linarith) β00 q0.le x00.le (by ring)
    have k := mul_le_mul_of_nonneg_right g (rpow_nonneg x00.le (-β))
    have e : q ^ (1 - β) * x0 ^ β * x0 ^ (-β) = q ^ (1 - β) := by
      rw [mul_assoc, ← rpow_add x00, add_neg_cancel, rpow_zero, mul_one]
    rw [e] at k
    linear_combination k
  have m1 : (1 - β) * x0 ^ (-β) ≤ Bc := by
    rw [eX]
    refine (si_mono_e hβ hc β01 c0).trans (le_trans ?_ hB)
    exact mul_le_mul_of_nonneg_left hX (by linarith)
  have m2 : β * x0 * x0 ^ (-β) ≤ Ac * b := by
    rw [eX]
    have h1 : β * x0 * exp (c * β) ≤ β * x0 * X := mul_le_mul_of_nonneg_left X1 (mul_nonneg β00 x00.le)
    have h2 := mul_le_mul_of_nonneg_left hA β00
    have e : β * (Ac * a) = Ac * b := by rw [hβd]; field_simp
    linarith
  have e : q * q ^ (-β) = q ^ (1 - β) := by
    conv_lhs => rw [show q * q ^ (-β) = q ^ (1:ℝ) * q ^ (-β) by rw [rpow_one]]
    rw [← rpow_add q0]; ring_nf
  have h1 : q * w ≤ P * q ^ (1 - β) := by
    have := mul_le_mul_of_nonneg_left w1 q0.le
    rw [← e]; linear_combination this
  have h2 := mul_le_mul_of_nonneg_left tan P0
  have h3 := mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul_of_nonneg_right m1 q0.le) m2) P0
  nlinarith only [h1, h2, h3]

/-- `q ≤ b (j + s f)` on a row -/
lemma si_qb {b P q F L f v Bc Ac j s : ℝ} (b0 : 0 ≤ b) (q0 : 0 ≤ q) (f0 : 0 ≤ f) (Pv : P ≤ v) (B0 : 0 ≤ Bc)
    (A0 : 0 ≤ Ac) (h : q * (1 - Bc * P) - Ac * b * P ≤ F) (hF : L * F = b * f) (L0 : 0 < L) (Bv : Bc * v < 1)
    (hj : Ac * v ≤ j * (1 - Bc * v)) (hs : 1 ≤ s * (L * (1 - Bc * v))) : q ≤ b * (j + s * f) := by
  have d : 0 < 1 - Bc * v := by linarith
  have e : F = b * f / L := by rw [eq_div_iff L0.ne']; linarith
  have h1 : q * (1 - Bc * v) ≤ b * f / L + Ac * b * v := by
    have m1 := mul_le_mul_of_nonneg_left (show 1 - Bc * v ≤ 1 - Bc * P by
      have := mul_le_mul_of_nonneg_left Pv B0; linarith) q0
    have m2 := mul_le_mul_of_nonneg_left Pv (mul_nonneg A0 b0)
    linarith
  have h2 : b * f / L ≤ b * (s * f) * (1 - Bc * v) := by
    rw [div_le_iff₀ L0]
    have := mul_le_mul_of_nonneg_left hs (mul_nonneg b0 f0)
    linear_combination this
  have h3 : Ac * b * v ≤ b * j * (1 - Bc * v) := by
    have := mul_le_mul_of_nonneg_left hj b0
    linear_combination this
  have h4 : q * (1 - Bc * v) ≤ b * (j + s * f) * (1 - Bc * v) := by linear_combination h1 + h2 + h3
  exact le_of_mul_le_mul_right h4 d

/-- `P^r - (1-r) q` from `P ≥ l` and `r ≤ r1` -/
lemma si_den {P l r r0 r1 q Q X : ℝ} (l0 : 0 < l) (l1 : l ≤ 1) (lP : l ≤ P) (r00 : 0 ≤ r) (rr : r ≤ r1)
    (r0r : r0 ≤ r) (r1' : r ≤ 1) (q0 : 0 ≤ q) (qQ : q ≤ Q) (hX : X ≤ l ^ r1) :
    X - (1 - r0) * Q ≤ P ^ r - (1 - r) * q := by
  have h1 : l ^ r1 ≤ P ^ r :=
    (rpow_le_rpow_of_exponent_ge l0 l1 rr).trans (rpow_le_rpow l0.le lP r00)
  have h2 : (1 - r) * q ≤ (1 - r0) * Q := mul_le_mul (by linarith) qQ q0 (by linarith)
  linarith

lemma si_y {a b U : ℝ} {φ : ℝ → ℝ} (hb : 0 < b) (hab : b < a) (hs : a + b < 1) (p : Pr a b φ) (t : ℝ) (U0 : 0 < U)
    (h : U ≤ Pp a b (dens φ) t ^ ((1 - a) / (1 - b)) - (1 - (1 - a) / (1 - b)) * Qp a b (dens φ) t) :
    (1 - sl a (dens φ) t) / (1 - sl b (dens φ) t) / Qp a b (dens φ) t * U ≤ 1 := by
  have g := ps_gF hb hab hs p t
  dsimp only at g
  have g' := g (U0.trans_le h)
  have := g'.trans (one_div_le_one_div_of_le U0 h)
  exact (le_div_iff₀ U0).1 this

/-- `M_b ≤ M_1^b` -/
lemma si_Mbpow {a b : ℝ} {φ : ℝ → ℝ} (hb : 0 < b) (hab : b < a) (hs : a + b < 1) (p : Pr a b φ) (t : ℝ) :
    Mt (dens φ) b t ≤ Mt (dens φ) 1 t ^ b := (ad_L3 hb hab hs p t).2.2.2

/-- `M_b ≤ 1 + ν b` from a bound `m` on `M_1` -/
lemma si_Mb_chord {a b B m ν : ℝ} {φ : ℝ → ℝ} (hb : 0 < b) (hab : b < a) (hs : a + b < 1) (p : Pr a b φ) (t : ℝ)
    (bB : b ≤ B) (hm : Mt (dens φ) 1 t ≤ m) (m1 : 1 ≤ m) (h : m ^ B ≤ 1 + ν * B) :
    Mt (dens φ) b t ≤ 1 + ν * b := by
  have B0 : 0 < B := hb.trans_le bB
  have M0 := (adm hb hab hs p t).M0
  have m0 : 0 < m := by linarith
  refine (si_Mbpow hb hab hs p t).trans ((rpow_le_rpow M0.le hm hb.le).trans ?_)
  have k1 : 0 ≤ 1 - b / B := sub_nonneg.2 ((div_le_one B0).2 bB)
  have c := convexOn_exp.2 (mem_univ (0:ℝ)) (mem_univ (log m * B)) k1 (div_nonneg hb.le B0.le) (by ring)
  simp only [smul_eq_mul, mul_zero, zero_add, exp_zero, mul_one] at c
  have e : b / B * (log m * B) = log m * b := by field_simp
  rw [e, ← rpow_def_of_pos m0, ← rpow_def_of_pos m0] at c
  have k := mul_le_mul_of_nonneg_left h (div_nonneg hb.le B0.le)
  have e2 : b / B * (1 + ν * B) = b / B + ν * b := by field_simp
  linarith

/-- `M_1 ≤ (1 + P M_b)/(1 - q)` -/
lemma si_M1a {a b μ Q v : ℝ} {φ : ℝ → ℝ} (hb : 0 < b) (hab : b < a) (hs : a + b < 1) (p : Pr a b φ) (t : ℝ)
    (hv : Pp a b (dens φ) t ≤ v) (hμ : Mt (dens φ) b t ≤ μ) (hQ : Qp a b (dens φ) t ≤ Q) (Q1 : Q < 1)
    (h1 : 1 ≤ (1 + v * μ) / (1 - Q)) : Mt (dens φ) 1 t ≤ (1 + v * μ) / (1 - Q) := by
  have A := adm hb hab hs p t
  have a0 : 0 < a := hb.trans hab
  have a1 : a < 1 := by linarith
  have Ma := (ad_L3 hb hab hs p t).2.2.1
  have e := (ps_M1 hb hab hs p t).1
  have Mbp := ps_Mj_pos hb hab hs p t (j := b) (by linarith) (by linarith)
  set M := Mt (dens φ) 1 t with hM
  rcases le_or_gt M 1 with c | c
  · exact c.trans h1
  have Ma' : Mt (dens φ) a t ≤ M := by
    refine Ma.trans ?_
    have := rpow_le_rpow_of_exponent_le c.le a1.le
    rwa [rpow_one] at this
  have g : 0 ≤ 2 * (1 - sl a (dens φ) t) * (1 - sl b (dens φ) t) / (2 - sl a (dens φ) t - sl b (dens φ) t) := by
    have h1 := A.u1
    have h2 := A.wu
    exact div_nonneg (mul_nonneg (mul_nonneg two_pos.le (by linarith)) (by linarith)) (by linarith)
  have k1 : Pp a b (dens φ) t * Mt (dens φ) b t ≤ v * μ := mul_le_mul hv hμ Mbp.le (A.P0.le.trans hv)
  have k2 : Qp a b (dens φ) t * Mt (dens φ) a t ≤ Q * M := mul_le_mul hQ Ma'
    (ps_Mj_pos hb hab hs p t (j := a) (by linarith) (by linarith)).le (A.Q0.le.trans hQ)
  rw [le_div_iff₀ (by linarith)]
  nlinarith only [e, g, k1, k2]

/-- the sharper tilted inequality `M_1 ≤ A + y (A q - 2 F)` with `A = 1 + P M_b` -/
lemma si_M1s {a b : ℝ} {φ : ℝ → ℝ} (hb : 0 < b) (hab : b < a) (hs : a + b < 1) (p : Pr a b φ) (t : ℝ) :
    let u := sl a (dens φ) t; let w := sl b (dens φ) t; let P := Pp a b (dens φ) t; let q := Qp a b (dens φ) t
    let A := 1 + P * Mt (dens φ) b t; let R := (1 - u) / (1 - w)
    Mt (dens φ) 1 t ≤ A + R / q * (A * q - 2 * (q * (1 - w))) := by
  intro u w P q A R
  have H := adm hb hab hs p t
  have e := ps_M1 hb hab hs p t
  have Ma := ps_Ma_le hb hab hs p t
  dsimp only at e
  obtain ⟨e1, e2, e3⟩ := e
  set M := Mt (dens φ) 1 t with hM
  set Mn := Mt (dens φ) (-(1 - a)) t with hMn
  have q0 : 0 < q := H.Q0
  have u1 : u < 1 := H.u1
  have wu : w ≤ u := H.wu
  have l0 : 0 < 1 - w := by linarith
  have g0 : 0 < 1 - u := by linarith
  have d : 0 < 2 - u - w := e3
  have M0 : 0 < M := H.M0
  have k : q * Mt (dens φ) a t * (2 - u - w) ≤ M * (1 - u) := by
    have h := mul_le_mul_of_nonneg_left Ma (mul_nonneg q0.le d.le)
    have : q * (2 - u - w) * (M * Mn) = M * (1 - u) := by
      rw [show 1 - u = q * (2 - u - w) * Mn from e2.symm]; ring
    linarith
  have k' : M * (2 - u - w) ≤ A * (2 - u - w) - 2 * (1 - u) * (1 - w) + M * (1 - u) := by
    have h := congrArg (fun z => z * (2 - u - w)) e1
    rw [add_mul, add_mul, sub_mul, div_mul_cancel₀ _ d.ne'] at h
    change M * (2 - u - w) = 1 * (2 - u - w) - 2 * (1 - u) * (1 - w) + P * Mt (dens φ) b t * (2 - u - w)
      + q * Mt (dens φ) a t * (2 - u - w) at h
    simp only [A]; linarith
  have k'' : M * (1 - w) ≤ A * (2 - u - w) - 2 * (1 - u) * (1 - w) := by linear_combination k'
  have e4 : A + R / q * (A * q - 2 * (q * (1 - w))) = (A * (2 - u - w) - 2 * (1 - u) * (1 - w)) / (1 - w) := by
    have := q0.ne'
    have := l0.ne'
    simp only [R]
    field_simp
    ring
  rw [e4, le_div_iff₀ l0]; exact k''

end
end Smol1
