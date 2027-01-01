import Pos.Defs
/-! Pointwise inequalities, Jensen and Chebyshev for the profile bounds. -/
open MeasureTheory Set Filter Topology Real Bio.smoluchowski_self_similar_uniqueness
namespace Smol1
noncomputable section

lemma ad_tan_le {y c r : ℝ} (y0 : 0 < y) (c0 : 0 < c) (r0 : 0 ≤ r) (r1 : r ≤ 1) :
    y ^ r ≤ c ^ r * (1 + r * (y / c - 1)) := by
  have h := rpow_one_add_le_one_add_mul_self (s := y / c - 1) (by have := div_pos y0 c0; linarith) r0 r1
  rw [add_sub_cancel, div_rpow y0.le c0.le, div_le_iff₀ (rpow_pos_of_pos c0 r)] at h
  linarith

lemma ad_tan_ge {y c r : ℝ} (y0 : 0 < y) (c0 : 0 < c) (r0 : r ≤ 0) :
    c ^ r * (1 + r * (y / c - 1)) ≤ y ^ r := by
  have d := div_pos y0 c0
  have e : y ^ r = c ^ r * (y / c) ^ r := by rw [← mul_rpow c0.le d.le, mul_div_cancel₀ _ c0.ne']
  rw [e, rpow_def_of_pos d]
  refine mul_le_mul_of_nonneg_left ?_ (rpow_pos_of_pos c0 r).le
  have h := mul_le_mul_of_nonpos_left (log_le_sub_one_of_pos d) r0
  linarith [add_one_le_exp (log (y / c) * r)]

/-- integral of a tangent line at the weighted mean -/
lemma ad_line {ν : Measure ℝ} {ρ f : ℝ → ℝ} (i0 : Integrable ρ ν) (i1 : Integrable (fun x => ρ x * f x) ν)
    {c K r : ℝ} (c0 : c ≠ 0) (h : (∫ x, ρ x * f x ∂ν) = c * ∫ x, ρ x ∂ν) :
    Integrable (fun x => ρ x * (K * (1 + r * (f x / c - 1)))) ν ∧
      ∫ x, ρ x * (K * (1 + r * (f x / c - 1))) ∂ν = K * ∫ x, ρ x ∂ν := by
  have e : (fun x => ρ x * (K * (1 + r * (f x / c - 1)))) =
      fun x => K * (1 - r) * ρ x + K * r / c * (ρ x * f x) := by
    funext x; ring
  rw [e]
  refine ⟨(i0.const_mul _).add (i1.const_mul _), ?_⟩
  rw [integral_add (i0.const_mul _) (i1.const_mul _), integral_const_mul, integral_const_mul, h]
  field_simp
  ring

lemma ad_jen_le {ν : Measure ℝ} (pos : ∀ᵐ x ∂ν, 0 < x) {ρ f : ℝ → ℝ} {r c : ℝ} (i0 : Integrable ρ ν)
    (i1 : Integrable (fun x => ρ x * f x) ν) (ir : Integrable (fun x => ρ x * f x ^ r) ν)
    (h : ∀ x, 0 < x → 0 ≤ ρ x ∧ 0 < f x) (c0 : 0 < c) (hc : (∫ x, ρ x * f x ∂ν) = c * ∫ x, ρ x ∂ν)
    (r0 : 0 ≤ r) (r1 : r ≤ 1) : ∫ x, ρ x * f x ^ r ∂ν ≤ c ^ r * ∫ x, ρ x ∂ν := by
  obtain ⟨j, e⟩ := ad_line (K := c ^ r) (r := r) i0 i1 c0.ne' hc
  rw [← e]
  exact integral_mono_ae ir j (pos.mono fun x hx =>
    mul_le_mul_of_nonneg_left (ad_tan_le (h x hx).2 c0 r0 r1) (h x hx).1)

lemma ad_jen_ge {ν : Measure ℝ} (pos : ∀ᵐ x ∂ν, 0 < x) {ρ f : ℝ → ℝ} {r c : ℝ} (i0 : Integrable ρ ν)
    (i1 : Integrable (fun x => ρ x * f x) ν) (ir : Integrable (fun x => ρ x * f x ^ r) ν)
    (h : ∀ x, 0 < x → 0 ≤ ρ x ∧ 0 < f x) (c0 : 0 < c) (hc : (∫ x, ρ x * f x ∂ν) = c * ∫ x, ρ x ∂ν)
    (r0 : r ≤ 0) : c ^ r * ∫ x, ρ x ∂ν ≤ ∫ x, ρ x * f x ^ r ∂ν := by
  obtain ⟨j, e⟩ := ad_line (K := c ^ r) (r := r) i0 i1 c0.ne' hc
  rw [← e]
  exact integral_mono_ae j ir (pos.mono fun x hx =>
    mul_le_mul_of_nonneg_left (ad_tan_ge (h x hx).2 c0 r0) (h x hx).1)

/-! ### pointwise facts -/
lemma ad_sec {x y : ℝ} (x0 : x ≠ 0) (y0 : y ≠ 0) (h : x ≤ y) : (exp x - 1) / x ≤ (exp y - 1) / y := by
  have := convexOn_exp.secant_mono (a := 0) (x := x) (y := y) (mem_univ _) (mem_univ _) (mem_univ _) x0 y0 h
  simpa using this

/-- `(1-e^{-v})/v` decreases -/
lemma ad_chi {v w : ℝ} (v0 : 0 < v) (h : v ≤ w) : k0 w / w ≤ k0 v / v := by
  have w0 := v0.trans_le h
  have := ad_sec (neg_ne_zero.2 w0.ne') (neg_ne_zero.2 v0.ne') (neg_le_neg h)
  have e : ∀ z : ℝ, (exp (-z) - 1) / -z = k0 z / z := fun z => by
    unfold k0; rw [div_neg, ← neg_div, neg_sub]
  rwa [e, e] at this

lemma ad_k0_pos {v : ℝ} (v0 : 0 < v) : 0 < k0 v := k0_pos v0

/-- `κ = ed/k0` increases -/
lemma ad_kap {v w : ℝ} (v0 : 0 < v) (h : v ≤ w) : ed v * k0 w ≤ ed w * k0 v := by
  have w0 := v0.trans_le h
  have m := ad_sec v0.ne' w0.ne' h
  rw [div_le_div_iff₀ v0 w0] at m
  have k : ∀ z : ℝ, z * exp (-z) * (exp z - 1) = z * k0 z := fun z => by
    have : exp (-z) * exp z = 1 := by rw [← exp_add, neg_add_cancel, exp_zero]
    unfold k0; linear_combination z * this
  have e : ∀ z : ℝ, ed z = k0 z - z * exp (-z) := fun z => by unfold ed k0; ring
  have kw : k0 w = exp (-w) * (exp w - 1) := by
    have : exp (-w) * exp w = 1 := by rw [← exp_add, neg_add_cancel, exp_zero]
    unfold k0; linear_combination -this
  have kv : k0 v = exp (-v) * (exp v - 1) := by
    have : exp (-v) * exp v = 1 := by rw [← exp_add, neg_add_cancel, exp_zero]
    unfold k0; linear_combination -this
  have p := mul_le_mul_of_nonneg_left m (mul_pos (exp_pos (-v)) (exp_pos (-w))).le
  rw [e v, e w]
  have q : w * exp (-w) * k0 v ≤ v * exp (-v) * k0 w := by
    rw [kv, kw]; linarith
  linarith

/-- `(v-1+e^{-v})/v²` decreases -/
lemma ad_k1 {v w : ℝ} (v0 : 0 < v) (h : v ≤ w) : k1 w / w ^ 2 ≤ k1 v / v ^ 2 := by
  have A : AntitoneOn (fun z => k1 z / z ^ 2) (Ioi 0) := by
    have d : ∀ z : ℝ, 0 < z → HasDerivAt (fun z => k1 z / z ^ 2)
        (((1 - exp (-z)) * z ^ 2 - k1 z * (2 * z)) / (z ^ 2) ^ 2) z := fun z hz => by
      have a : HasDerivAt k1 (1 - exp (-z)) z := by
        unfold k1
        exact (((hasDerivAt_id z).neg.exp.sub_const 1).add (hasDerivAt_id z)).congr_deriv (by simp; ring)
      exact (a.div (hasDerivAt_pow 2 z) (pow_ne_zero 2 hz.ne')).congr_deriv (by norm_num)
    refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ioi 0)
      (fun z hz => (d z hz).continuousAt.continuousWithinAt)
      (fun z hz => (d z (interior_subset hz)).hasDerivWithinAt) fun z hz => ?_
    have z0 : 0 < z := interior_subset hz
    have key : ∀ z : ℝ, 0 ≤ z → (2 - z) * exp z ≤ z + 2 := fun z hz => by
      have m : MonotoneOn (fun z => z + 2 - (2 - z) * exp z) (Ici 0) := by
        have d : ∀ z : ℝ, HasDerivAt (fun z => z + 2 - (2 - z) * exp z) (1 - (1 - z) * exp z) z := fun z =>
          (((hasDerivAt_id z).add_const 2).sub (((hasDerivAt_id z).const_sub 2).mul (hasDerivAt_exp z))).congr_deriv
            (by simp; ring)
        refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici 0)
          (fun z _ => (d z).continuousAt.continuousWithinAt) (fun z _ => (d z).hasDerivWithinAt) fun z _ => ?_
        have := mul_le_mul_of_nonneg_right (one_sub_le_exp_neg z) (exp_pos z).le
        rw [← exp_add, neg_add_cancel, exp_zero] at this
        linarith
      have := m self_mem_Ici hz hz
      simp at this
      linarith
    refine div_nonpos_of_nonpos_of_nonneg ?_ (sq_nonneg _)
    have i : exp (-z) * exp z = 1 := by rw [← exp_add, neg_add_cancel, exp_zero]
    have q := mul_le_mul_of_nonneg_left (key z z0.le) (exp_pos (-z)).le
    have e : (1 - exp (-z)) * z ^ 2 - k1 z * (2 * z) = z * (z - 2 * z + 2 - exp (-z) * (z + 2)) := by
      unfold k1; ring
    rw [e]
    refine mul_nonpos_of_nonneg_of_nonpos z0.le ?_
    have : exp (-z) * ((2 - z) * exp z) = 2 - z := by linear_combination (2 - z) * i
    linarith
  exact A v0 (v0.trans_le h) h

/-! ### ceilings for `κ` -/
lemma ad_co {v : ℝ} (v0 : 0 < v) : coD v * k0 v = ed v := by
  have h := (coD_bd v0).2.2.2
  have i : exp (-v) * exp v = 1 := by rw [← exp_add, neg_add_cancel, exp_zero]
  unfold coD k0 ed
  field_simp
  linear_combination v * i

lemma ad_third {v : ℝ} (v0 : 0 < v) : (2 + v / 3) * ed v ≤ v * k0 v := by
  have h := co_env v0 (t := 0) le_rfl (by norm_num)
  have := mul_le_mul_of_nonneg_right h (ad_k0_pos v0).le
  rw [mul_assoc, ad_co v0] at this
  linarith

lemma ad_co_half {v : ℝ} (v0 : 0 < v) : coD v ≤ v / 2 := by
  have h := ad_third v0
  rw [← ad_co v0] at h
  have k := ad_k0_pos v0
  have c := (coD_bd v0).1
  have : (2 + v / 3) * coD v ≤ v := le_of_mul_le_mul_right (by linarith) k
  nlinarith

lemma ad_co_sqrt {v : ℝ} (v0 : 0 < v) : coD v ≤ √v / 2 := sqrt_bound v0

lemma ad_sq_pow {v j : ℝ} (v0 : 0 < v) : (√v / 2) ^ (2 * j) = v ^ j / 4 ^ j := by
  rw [div_rpow (sqrt_nonneg v) (by norm_num), rpow_mul (sqrt_nonneg v), rpow_mul (by norm_num : (0:ℝ) ≤ 2),
    rpow_two, rpow_two, sq_sqrt v0.le]
  norm_num

lemma ad_ceil_small {v j : ℝ} (v0 : 0 < v) (j0 : 0 < j) (j1 : j ≤ 1 / 2) : ed v ≤ 1 / 4 ^ j * v ^ j * k0 v := by
  have c := coD_bd v0
  have h : coD v ≤ v ^ j / 4 ^ j := by
    rcases c.1.eq_or_lt with z | z
    · rw [← z]; positivity
    rw [← ad_sq_pow v0]
    calc coD v ≤ coD v ^ (2 * j) := by
          conv_lhs => rw [← rpow_one (coD v)]
          exact rpow_le_rpow_of_exponent_ge z c.2.1 (by linarith)
      _ ≤ _ := rpow_le_rpow z.le (ad_co_sqrt v0) (by linarith)
  rw [← ad_co v0, one_div_mul_eq_div]
  exact mul_le_mul_of_nonneg_right h (ad_k0_pos v0).le

lemma ad_ceil_big {v j : ℝ} (v0 : 0 < v) (j0 : 1 / 2 ≤ j) (j1 : j < 1) : ed v ≤ 1 / 2 * v ^ j * k0 v := by
  have c := coD_bd v0
  have h : coD v ≤ 1 / 2 * v ^ j := by
    rcases c.1.eq_or_lt with z | z
    · rw [← z]; positivity
    have e : coD v = coD v ^ (2 * (1 - j)) * coD v ^ (2 * j - 1) := by
      rw [← rpow_add z]; ring_nf; rw [rpow_one]
    have f : 1 / 2 * v ^ j = (√v / 2) ^ (2 * (1 - j)) * (v / 2) ^ (2 * j - 1) := by
      rw [ad_sq_pow v0, div_rpow v0.le (by norm_num), div_mul_div_comm, ← rpow_add v0]
      have : (4:ℝ) ^ (1 - j) * 2 ^ (2 * j - 1) = 2 := by
        rw [show (4:ℝ) = 2 ^ (2:ℝ) by norm_num, ← rpow_mul (by norm_num), ← rpow_add (by norm_num)]
        ring_nf; rw [rpow_one]
      rw [this, show 1 - j + (2 * j - 1) = j by ring]; ring
    rw [f]
    conv_lhs => rw [e]
    exact mul_le_mul (rpow_le_rpow z.le (ad_co_sqrt v0) (by linarith))
      (rpow_le_rpow z.le (ad_co_half v0) (by linarith)) (by positivity) (by positivity)
  rw [← ad_co v0]
  exact mul_le_mul_of_nonneg_right h (ad_k0_pos v0).le

lemma ad_ceil_K {v a : ℝ} (v0 : 0 < v) (a0 : 0 < a) (a1 : a < 1) :
    ed v ≤ (6 * (1 - a)) ^ (1 - a) * a ^ a / 2 * v ^ a * k0 v := by
  set n := 1 - a with hn
  have n0 : 0 < n := by linarith
  have am := geom_mean_le_arith_mean2_weighted n0.le a0.le (div_pos v0 n0).le (div_pos (by norm_num : (0:ℝ) < 6) a0).le
    (by linarith)
  have am' : (v / n) ^ n * (6 / a) ^ a ≤ v + 6 := am.trans_eq (by field_simp)
  have key : 3 * v ^ n ≤ (6 * n) ^ n * a ^ a / 2 * (v + 6) := by
    refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left am' (by positivity))
    have six : (6:ℝ) ^ n * 6 ^ a = 6 := by
      rw [← rpow_add (by norm_num), show n + a = 1 by linarith, rpow_one]
    rw [div_rpow v0.le n0.le, div_rpow (by norm_num) a0.le, mul_rpow (by norm_num) n0.le]
    have := (rpow_pos_of_pos n0 n).ne'
    have := (rpow_pos_of_pos a0 a).ne'
    field_simp
    linear_combination (-1 : ℝ) * six
  have va : v ^ n * v ^ a = v := by rw [← rpow_add v0, show n + a = 1 by linarith, rpow_one]
  have h := ad_third v0
  have k := ad_k0_pos v0
  have p := mul_le_mul_of_nonneg_right key (mul_nonneg (rpow_pos_of_pos v0 a).le k.le)
  have e : 3 * v ^ n * (v ^ a * k0 v) = 3 * (v * k0 v) := by
    linear_combination (3 * k0 v) * va
  refine le_of_mul_le_mul_left ?_ (show 0 < v + 6 by linarith)
  rw [e] at p
  linarith

end
end Smol1
