import Mathlib
/-! The Beta identity and the logarithmic lower bound of CONTINUATION-SHORT 3. -/
open MeasureTheory Set Filter Topology Real
namespace Smol1
noncomputable section

/-- `x^c (1-x)^d` is integrable on `(0,1)` for `c > -1`, `d ≥ 0` -/
lemma bi_int {c d : ℝ} (c1 : -1 < c) (d0 : 0 ≤ d) :
    IntervalIntegrable (fun x : ℝ => x ^ c * (1 - x) ^ d) volume 0 1 :=
  (intervalIntegral.intervalIntegrable_rpow' c1).mul_continuousOn
    ((continuousOn_const.sub continuousOn_id).rpow_const fun _ _ => Or.inr d0)

lemma ii_rpow {c : ℝ} (c1 : -1 < c) : ∫ x in (0:ℝ)..1, x ^ c = 1 / (c + 1) := by
  rw [integral_rpow (Or.inl c1), one_rpow, zero_rpow (by linarith), sub_zero]

lemma Dst_inner {p q x : ℝ} (q0 : 0 < q) (x0 : 0 < x) (x1 : x < 1) :
    ∫ y in Ioo (0:ℝ) 1, x ^ (p - 1) * y ^ (q - 1) * max (x + y - 1) 0
      = x ^ (p - 1) * ((x - 1) * (1 - (1 - x) ^ q) / q + (1 - (1 - x) ^ (q + 1)) / (q + 1)) := by
  have r0 : 0 ≤ 1 - x := by linarith
  have r1 : 1 - x ≤ 1 := by linarith
  have e : ∫ y in Ioo (0:ℝ) 1, x ^ (p - 1) * y ^ (q - 1) * max (x + y - 1) 0
      = ∫ y in Ioo (1 - x) 1, x ^ (p - 1) * ((x - 1) * y ^ (q - 1) + y ^ q) := by
    rw [← integral_indicator measurableSet_Ioo, ← integral_indicator measurableSet_Ioo]
    refine integral_congr_ae (ae_of_all _ fun y => ?_)
    by_cases h : y ∈ Ioo (1 - x) 1
    · have y0 : 0 < y := lt_of_le_of_lt r0 h.1
      have h' : y ∈ Ioo (0:ℝ) 1 := ⟨y0, h.2⟩
      simp only [indicator_of_mem h, indicator_of_mem h']
      have e1 : y ^ q = y ^ (q - 1) * y := by
        conv_rhs => arg 2; rw [← rpow_one y]
        rw [← rpow_add y0]; ring_nf
      rw [max_eq_left (by linarith [h.1]), e1]; ring
    · simp only [indicator_of_notMem h]
      by_cases h' : y ∈ Ioo (0:ℝ) 1
      · have : y ≤ 1 - x := by
          by_contra c
          exact h ⟨not_le.1 c, h'.2⟩
        rw [indicator_of_mem h', max_eq_right (by linarith), mul_zero]
      · rw [indicator_of_notMem h']
  rw [e, integral_const_mul, ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le r1]
  congr 1
  have i1 : IntervalIntegrable (fun y : ℝ => y ^ (q - 1)) volume (1 - x) 1 :=
    intervalIntegral.intervalIntegrable_rpow' (by linarith)
  have i2 : IntervalIntegrable (fun y : ℝ => y ^ q) volume (1 - x) 1 :=
    intervalIntegral.intervalIntegrable_rpow' (by linarith)
  rw [intervalIntegral.integral_add (i1.const_mul _) i2, intervalIntegral.integral_const_mul,
    integral_rpow (Or.inl (by linarith)), integral_rpow (Or.inl (by linarith)), one_rpow, one_rpow,
    sub_add_cancel]
  ring

lemma pw_int {p q : ℝ} (p0 : 0 < p) (q0 : 0 < q) :
    IntegrableOn (fun z : ℝ × ℝ => z.1 ^ (p - 1) * z.2 ^ (q - 1) * max (z.1 + z.2 - 1) 0)
      (Ioo (0:ℝ) 1 ×ˢ Ioo (0:ℝ) 1) := by
  have I01 : ∀ c : ℝ, -1 < c → IntegrableOn (fun x : ℝ => x ^ c) (Ioo 0 1) := fun c hc =>
    (intervalIntegral.integrableOn_Ioo_rpow_iff one_pos).2 hc
  have i2 : IntegrableOn (fun z : ℝ × ℝ => z.1 ^ (p - 1) * z.2 ^ (q - 1)) (Ioo (0:ℝ) 1 ×ˢ Ioo (0:ℝ) 1) := by
    rw [IntegrableOn, Measure.volume_eq_prod, ← Measure.prod_restrict]
    exact (I01 (p - 1) (by linarith)).mul_prod (I01 (q - 1) (by linarith))
  refine i2.mono' (Measurable.aestronglyMeasurable (by fun_prop))
    ((ae_restrict_iff' (measurableSet_Ioo.prod measurableSet_Ioo)).2 (ae_of_all _ fun z hz => ?_))
  have := rpow_nonneg hz.1.1.le (p - 1)
  have := rpow_nonneg hz.2.1.le (q - 1)
  rw [Real.norm_of_nonneg (by positivity)]
  exact mul_le_of_le_one_right (by positivity) (max_le (by linarith [hz.1.2, hz.2.2]) zero_le_one)

/-- the constant of `V` below one -/
lemma pw_beta {p q : ℝ} (p0 : 0 < p) (q0 : 0 < q) :
    (∫ x in Ioo (0:ℝ) 1, x ^ (q - 1) * (1 - (1 - x) ^ p)) + (∫ x in Ioo (0:ℝ) 1, x ^ (p - 1) * (1 - (1 - x) ^ q))
      = (p + q) * (1 / (1 + p) + 1 / (1 + q) - (p + q + 1) *
          ∫ z in Ioo (0:ℝ) 1 ×ˢ Ioo (0:ℝ) 1, z.1 ^ (p - 1) * z.2 ^ (q - 1) * max (z.1 + z.2 - 1) 0) := by
  have toI : ∀ g : ℝ → ℝ, ∫ x in Ioo (0:ℝ) 1, g x = ∫ x in (0:ℝ)..1, g x := fun g => by
    rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le zero_le_one]
  set B1 := ∫ x in (0:ℝ)..1, x ^ (p - 1) * (1 - x) ^ q with hB1
  set B2 := ∫ x in (0:ℝ)..1, x ^ p * (1 - x) ^ (q - 1) with hB2
  set B3 := ∫ x in (0:ℝ)..1, x ^ p * (1 - x) ^ q with hB3
  set J := ∫ x in (0:ℝ)..1, x ^ (p - 1) * (1 - x) ^ (q + 1) with hJ
  set B4 := ∫ x in (0:ℝ)..1, x ^ (q - 1) * (1 - x) ^ p with hB4
  have iB1 := bi_int (c := p - 1) (d := q) (by linarith) q0.le
  have iB3 := bi_int (c := p) (d := q) (by linarith) q0.le
  have iJ := bi_int (c := p - 1) (d := q + 1) (by linarith) (by linarith)
  have iB4 := bi_int (c := q - 1) (d := p) (by linarith) p0.le
  have iB2 : IntervalIntegrable (fun x : ℝ => x ^ p * (1 - x) ^ (q - 1)) volume 0 1 := by
    have h := (bi_int (c := q - 1) (d := p) (by linarith) p0.le).comp_sub_left 1
    simp only [sub_zero, sub_self, sub_sub_cancel] at h
    exact h.symm.congr (fun x _ => mul_comm _ _)
  have B42 : B4 = B2 := by
    have h := intervalIntegral.integral_comp_sub_left (a := 0) (b := 1)
      (fun x : ℝ => x ^ (q - 1) * (1 - x) ^ p) 1
    simp only [sub_zero, sub_self, sub_sub_cancel] at h
    rw [hB4, ← h, hB2]
    exact intervalIntegral.integral_congr fun x _ => mul_comm _ _
  have parts : ∀ c d : ℝ, 0 < c → 0 < d → IntervalIntegrable (fun x : ℝ => x ^ (c - 1) * (1 - x) ^ d) volume 0 1 →
      IntervalIntegrable (fun x : ℝ => x ^ c * (1 - x) ^ (d - 1)) volume 0 1 →
      c * (∫ x in (0:ℝ)..1, x ^ (c - 1) * (1 - x) ^ d) = d * ∫ x in (0:ℝ)..1, x ^ c * (1 - x) ^ (d - 1) := by
    intro c d c0 d0 i1 i2
    have D : ∀ x ∈ Ioo (0:ℝ) 1, HasDerivAt (fun x : ℝ => x ^ c * (1 - x) ^ d)
        (c * (x ^ (c - 1) * (1 - x) ^ d) - d * (x ^ c * (1 - x) ^ (d - 1))) x := by
      intro x hx
      have a := (hasDerivAt_id x).rpow_const (p := c) (Or.inl hx.1.ne')
      have b := ((hasDerivAt_id x).const_sub 1).rpow_const (p := d) (Or.inl (by
        simp only [id_eq]; linarith [hx.2]))
      refine (a.mul b).congr_deriv ?_
      simp only [id_eq]; ring
    have cont : ContinuousOn (fun x : ℝ => x ^ c * (1 - x) ^ d) (Icc 0 1) :=
      (continuousOn_id.rpow_const fun _ _ => Or.inr c0.le).mul
        ((continuousOn_const.sub continuousOn_id).rpow_const fun _ _ => Or.inr d0.le)
    have F := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le zero_le_one cont D
      ((i1.const_mul c).sub (i2.const_mul d))
    rw [intervalIntegral.integral_sub (i1.const_mul c) (i2.const_mul d), intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul] at F
    simp only [sub_self, zero_rpow c0.ne', zero_rpow d0.ne', one_rpow, mul_zero, zero_mul] at F
    linarith
  have P1 : p * B1 = q * B2 := parts p q p0 q0 iB1 iB2
  have P2 : p * J = (q + 1) * B3 := by
    have := parts p (q + 1) p0 (by linarith) iJ (by rwa [add_sub_cancel_right])
    rwa [add_sub_cancel_right] at this
  have JB : J = B1 - B3 := by
    rw [hJ, hB1, hB3, ← intervalIntegral.integral_sub iB1 iB3]
    refine intervalIntegral.integral_congr_ae (ae_of_all _ fun x hx => ?_)
    rw [uIoc_of_le zero_le_one] at hx
    have r : 0 ≤ 1 - x := by linarith [hx.2]
    have x0 : 0 < x := hx.1
    have e1 : (1 - x) ^ (q + 1) = (1 - x) ^ q * (1 - x) := by
      rw [rpow_add_of_nonneg r q0.le zero_le_one, rpow_one]
    have e2 : x ^ p = x ^ (p - 1) * x := by
      conv_rhs => arg 2; rw [← rpow_one x]
      rw [← rpow_add x0]; ring_nf
    rw [e1, e2]; ring
  have V1 : ∀ c d : ℝ, 0 < c → 0 < d → ∫ x in Ioo (0:ℝ) 1, x ^ (c - 1) * (1 - (1 - x) ^ d)
      = 1 / c - ∫ x in (0:ℝ)..1, x ^ (c - 1) * (1 - x) ^ d := by
    intro c d c0 d0
    have i1 : IntervalIntegrable (fun x : ℝ => x ^ (c - 1)) volume 0 1 :=
      intervalIntegral.intervalIntegrable_rpow' (by linarith)
    rw [toI]
    simp only [mul_sub, mul_one]
    rw [intervalIntegral.integral_sub i1 (bi_int (by linarith) d0.le), ii_rpow (by linarith), sub_add_cancel]
  -- the double integral
  have Dv : ∫ z in Ioo (0:ℝ) 1 ×ˢ Ioo (0:ℝ) 1, z.1 ^ (p - 1) * z.2 ^ (q - 1) * max (z.1 + z.2 - 1) 0
      = (1 / (p + 1) - 1 / p) / q + J / q + (1 / p) / (q + 1) - J / (q + 1) := by
    have i := pw_int p0 q0
    rw [Measure.volume_eq_prod] at i ⊢
    rw [setIntegral_prod _ i,
      setIntegral_congr_fun measurableSet_Ioo (fun x hx => Dst_inner (p := p) q0 hx.1 hx.2), toI]
    have j1 : IntervalIntegrable (fun x : ℝ => x ^ p) volume 0 1 :=
      intervalIntegral.intervalIntegrable_rpow' (by linarith)
    have j2 : IntervalIntegrable (fun x : ℝ => x ^ (p - 1)) volume 0 1 :=
      intervalIntegral.intervalIntegrable_rpow' (by linarith)
    have e : ∫ x in (0:ℝ)..1, x ^ (p - 1) * ((x - 1) * (1 - (1 - x) ^ q) / q + (1 - (1 - x) ^ (q + 1)) / (q + 1))
        = ∫ x in (0:ℝ)..1, ((x ^ p - x ^ (p - 1)) / q + (x ^ (p - 1) * (1 - x) ^ (q + 1)) / q
          + x ^ (p - 1) / (q + 1) - (x ^ (p - 1) * (1 - x) ^ (q + 1)) / (q + 1)) := by
      refine intervalIntegral.integral_congr_ae (ae_of_all _ fun x hx => ?_)
      rw [uIoc_of_le zero_le_one] at hx
      have r : 0 ≤ 1 - x := by linarith [hx.2]
      have x0 : 0 < x := hx.1
      have e1 : (1 - x) ^ (q + 1) = (1 - x) ^ q * (1 - x) := by
        rw [rpow_add_of_nonneg r q0.le zero_le_one, rpow_one]
      have e2 : x ^ p = x ^ (p - 1) * x := by
        conv_rhs => arg 2; rw [← rpow_one x]
        rw [← rpow_add x0]; ring_nf
      rw [e1, e2]; ring
    have k1 : IntervalIntegrable (fun x : ℝ => (x ^ p - x ^ (p - 1)) / q) volume 0 1 := (j1.sub j2).div_const q
    have k2 : IntervalIntegrable (fun x : ℝ => (x ^ (p - 1) * (1 - x) ^ (q + 1)) / q) volume 0 1 := iJ.div_const q
    have k3 : IntervalIntegrable (fun x : ℝ => x ^ (p - 1) / (q + 1)) volume 0 1 := j2.div_const _
    have k4 : IntervalIntegrable (fun x : ℝ => (x ^ (p - 1) * (1 - x) ^ (q + 1)) / (q + 1)) volume 0 1 :=
      iJ.div_const _
    have k12 : IntervalIntegrable (fun x : ℝ => (x ^ p - x ^ (p - 1)) / q + (x ^ (p - 1) * (1 - x) ^ (q + 1)) / q)
        volume 0 1 := k1.add k2
    have k123 : IntervalIntegrable (fun x : ℝ => (x ^ p - x ^ (p - 1)) / q + (x ^ (p - 1) * (1 - x) ^ (q + 1)) / q
        + x ^ (p - 1) / (q + 1)) volume 0 1 := k12.add k3
    rw [e, intervalIntegral.integral_sub k123 k4, intervalIntegral.integral_add k12 k3,
      intervalIntegral.integral_add k1 k2, intervalIntegral.integral_div, intervalIntegral.integral_div,
      intervalIntegral.integral_div, intervalIntegral.integral_div, intervalIntegral.integral_sub j1 j2,
      ii_rpow (by linarith), ii_rpow (by linarith), sub_add_cancel]
  rw [V1 q p q0 p0, V1 p q p0 q0, ← hB4, ← hB1, B42, Dv]
  have e2 : B2 = p * B1 / q := by rw [P1]; field_simp
  have e3 : B3 = p * B1 / (p + q + 1) := by
    have : p + q + 1 ≠ 0 := by linarith
    rw [eq_div_iff this]
    rw [JB] at P2
    linear_combination -P2
  rw [JB, e2, e3]
  have : p + q + 1 ≠ 0 := by linarith
  have : p + 1 ≠ 0 := by linarith
  have : q + 1 ≠ 0 := by linarith
  have : (1:ℝ) + p ≠ 0 := by linarith
  have : (1:ℝ) + q ≠ 0 := by linarith
  have := p0.ne'
  have := q0.ne'
  field_simp
  ring

/-- `∫∫ x^(p-1) y^(q-1) (x+y-1)_+ ≥ (5-p-q)/18` -/
lemma pw_dlow {p q : ℝ} (p0 : 0 < p) (q0 : 0 < q) (p1 : p ≤ 2) (q1 : q ≤ 2) :
    (5 - (p + q)) / 18 ≤
      ∫ z in Ioo (0:ℝ) 1 ×ˢ Ioo (0:ℝ) 1, z.1 ^ (p - 1) * z.2 ^ (q - 1) * max (z.1 + z.2 - 1) 0 := by
  set S : Set (ℝ × ℝ) := Ioo (0:ℝ) 1 ×ˢ Ioo (0:ℝ) 1 with hS
  have mS : MeasurableSet S := measurableSet_Ioo.prod measurableSet_Ioo
  have vol : volume S < ⊤ := by
    rw [hS, Measure.volume_eq_prod, Measure.prod_prod]; simp
  set m : ℝ × ℝ → ℝ := fun z => max (z.1 + z.2 - 1) 0 with hm
  have cm : Continuous m := by fun_prop
  -- one-variable integrals
  have inner : ∀ x ∈ Ioo (0:ℝ) 1, ∫ y in Ioo (0:ℝ) 1, max (x + y - 1) 0 = x ^ 2 / 2 := by
    intro x hx
    have h := Dst_inner (p := 1) (q := 1) (x := x) one_pos hx.1 hx.2
    simp only [sub_self, rpow_zero, one_mul, rpow_one] at h
    rw [h, show (1:ℝ) + 1 = 2 by norm_num, rpow_two]
    ring
  have toI : ∀ g : ℝ → ℝ, ∫ x in Ioo (0:ℝ) 1, g x = ∫ x in (0:ℝ)..1, g x := fun g => by
    rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le zero_le_one]
  have xlog : Continuous (fun x : ℝ => x ^ 2 * (x * log x)) := (continuous_pow 2).mul continuous_mul_log
  have L2 : ∫ x in (0:ℝ)..1, x ^ 2 * log x / 2 = -(1/18) := by
    have c : Continuous (fun x : ℝ => x ^ 2 * (x * log x) / 6 - x ^ 3 / 18) := by
      exact (xlog.div_const 6).sub ((continuous_pow 3).div_const 18)
    have D : ∀ x ∈ Ioo (0:ℝ) 1, HasDerivAt (fun x : ℝ => x ^ 2 * (x * log x) / 6 - x ^ 3 / 18)
        (x ^ 2 * log x / 2) x := by
      intro x hx
      have a := (((hasDerivAt_pow 2 x).mul ((hasDerivAt_id x).mul (hasDerivAt_log hx.1.ne'))).div_const 6).sub
        ((hasDerivAt_pow 3 x).div_const 18)
      refine a.congr_deriv ?_
      have := hx.1.ne'
      simp only [id_eq, Pi.mul_apply]; push_cast; field_simp; ring
    have ci : Continuous (fun x : ℝ => x * (x * log x) / 2) := (continuous_id.mul continuous_mul_log).div_const 2
    have i : IntervalIntegrable (fun x : ℝ => x ^ 2 * log x / 2) volume 0 1 :=
      (ci.intervalIntegrable 0 1).congr (fun x _ => by ring)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le zero_le_one c.continuousOn D i]
    norm_num
  have bnd : ∀ z ∈ S, ‖m z‖ ≤ 1 := fun z hz => by
    rw [Real.norm_of_nonneg (le_max_right _ _)]
    exact max_le (by linarith [hz.1.2, hz.2.2]) zero_le_one
  have im : IntegrableOn m S :=
    IntegrableOn.of_bound vol cm.aestronglyMeasurable 1 ((ae_restrict_iff' mS).2 (ae_of_all _ bnd))
  have lm : ∀ z ∈ S, 0 ≤ -(log z.1 * m z) ∧ -(log z.1 * m z) ≤ 1 := by
    intro z hz
    have z1 : 0 < z.1 := hz.1.1
    have mz0 : 0 ≤ m z := le_max_right _ _
    have mz : m z ≤ z.1 := max_le (by linarith [hz.2.2]) z1.le
    have lz : log z.1 ≤ 0 := log_nonpos z1.le hz.1.2.le
    have l := log_le_sub_one_of_pos (inv_pos.2 z1)
    rw [log_inv] at l
    refine ⟨neg_nonneg.2 (mul_nonpos_of_nonpos_of_nonneg lz mz0), ?_⟩
    have h := mul_le_mul l mz mz0 (by linarith)
    have e : (z.1⁻¹ - 1) * z.1 = 1 - z.1 := by field_simp
    linarith
  have il : IntegrableOn (fun z => log z.1 * m z) S := by
    refine IntegrableOn.of_bound vol (Measurable.aestronglyMeasurable (by fun_prop)) 1
      ((ae_restrict_iff' mS).2 (ae_of_all _ fun z hz => ?_))
    rw [Real.norm_eq_abs, ← abs_neg, abs_of_nonneg (lm z hz).1]; exact (lm z hz).2
  have il' : IntegrableOn (fun z => log z.2 * m z) S := by
    have h := il
    rw [IntegrableOn, hS, Measure.volume_eq_prod, ← Measure.prod_restrict] at h ⊢
    refine h.swap.congr (ae_of_all _ fun z => ?_)
    simp only [Function.comp, Prod.fst_swap, hm, Prod.snd_swap]
    rw [add_comm z.2]
  have sw : ∫ z in S, log z.2 * m z = ∫ z in S, log z.1 * m z := by
    rw [hS, Measure.volume_eq_prod, ← Measure.prod_restrict,
      ← integral_prod_swap (fun z : ℝ × ℝ => log z.1 * m z)]
    refine integral_congr_ae (ae_of_all _ fun z => ?_)
    simp only [hm, Prod.fst_swap, Prod.snd_swap]
    rw [add_comm z.2]
  have v0 : ∫ z in S, m z = 1/6 := by
    have h := im
    rw [hS, Measure.volume_eq_prod] at h ⊢
    rw [setIntegral_prod _ h, setIntegral_congr_fun measurableSet_Ioo inner, toI,
      intervalIntegral.integral_div, integral_pow]
    norm_num
  have v1 : ∫ z in S, log z.1 * m z = -(1/18) := by
    have h := il
    rw [hS, Measure.volume_eq_prod] at h ⊢
    have e : ∀ x ∈ Ioo (0:ℝ) 1, ∫ y in Ioo (0:ℝ) 1, log x * m (x, y) = x ^ 2 * log x / 2 := fun x hx => by
      simp only [hm]
      rw [integral_const_mul, inner x hx]; ring
    rw [setIntegral_prod _ h, setIntegral_congr_fun measurableSet_Ioo e, toI, L2]
  have i1 : IntegrableOn (fun z => (p - 1) * (log z.1 * m z)) S := il.const_mul _
  have i2 : IntegrableOn (fun z => (q - 1) * (log z.2 * m z)) S := il'.const_mul _
  have i01 : IntegrableOn (fun z => m z + (p - 1) * (log z.1 * m z)) S := im.add i1
  have low : IntegrableOn (fun z => m z + (p - 1) * (log z.1 * m z) + (q - 1) * (log z.2 * m z)) S := i01.add i2
  have M := setIntegral_mono_on low (pw_int p0 q0) mS (fun z hz => ?_)
  · rw [integral_add i01 i2, integral_add im i1, integral_const_mul, integral_const_mul, sw, v0, v1] at M
    refine le_trans (le_of_eq ?_) M
    ring
  · have z1 : 0 < z.1 := hz.1.1
    have z2 : 0 < z.2 := hz.2.1
    have t : 1 + (p - 1) * log z.1 + (q - 1) * log z.2 ≤ z.1 ^ (p - 1) * z.2 ^ (q - 1) := by
      rw [rpow_def_of_pos z1, rpow_def_of_pos z2, ← exp_add]
      have := add_one_le_exp (log z.1 * (p - 1) + log z.2 * (q - 1))
      linarith
    have := mul_le_mul_of_nonneg_right t (show 0 ≤ m z from le_max_right _ _)
    refine le_trans (le_of_eq ?_) this
    ring

end
end Smol1
