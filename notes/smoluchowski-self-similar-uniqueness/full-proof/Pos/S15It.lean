import Pos.S15Is
import Pos.S15Ir
/-! S15 profile estimates, part t: NEXT-CEILING and LOWER-CEILING at `Q = .411`. -/
open MeasureTheory Set Filter Topology Real Bio.smoluchowski_self_similar_uniqueness
namespace Smol1
noncomputable section

set_option maxHeartbeats 400000 in
/-- second derivative of the perspective term `y log (1 - u)`, `u = .411 e^{-c/y} / (1 - .875/y)` -/
lemma si_persp {y : ℝ} (y6 : 6.6 ≤ y) (y1 : y ≤ 10.1) :
    ∃ f' f'' : ℝ → ℝ, (∀ᶠ z in 𝓝 y, HasDerivAt
        (fun z => z * log (1 - 0.411 * exp (-(log 17.6 / z)) / (1 - 0.875 / z))) (f' z) z) ∧
      HasDerivAt f' (f'' y) y ∧ -5.125 / y ^ 3 ≤ f'' y := by
  have c0 : 2.86 ≤ log 17.6 ∧ log 17.6 ≤ 2.87 := by
    have e : log (17.6:ℝ) = 4 * log 2 + log (11 / 10) := by
      rw [show (4:ℝ) * log 2 = log (2 ^ 4) by rw [log_pow]; norm_num, ← log_mul (by norm_num) (by norm_num)]; norm_num
    have h1 : 0.0953 ≤ log (11 / 10 : ℝ) := si_llb (by norm_num) (by norm_num)
    have h2 : log (11 / 10 : ℝ) ≤ 0.0954 := si_lub (by norm_num) (by norm_num)
    have := log_two_gt_d9
    have := log_two_lt_d9
    constructor <;> linarith
  set c := log 17.6 with hc
  set u : ℝ → ℝ := fun z => 0.411 * exp (-(c / z)) / (1 - 0.875 / z) with hu
  set v : ℝ → ℝ := fun z => c - 0.875 * z / (z - 0.875) with hv
  have facts : ∀ z, 6.5 < z → z < 10.2 → 0 < z ∧ 0 < z - 0.875 ∧ 0 ≤ u z ∧ u z ≤ 0.39 ∧ 1.8 ≤ v z ∧ v z ≤ 2
      ∧ 0.875 * z / (z - 0.875) ≤ 1.012 ∧ 0 ≤ 0.875 * z / (z - 0.875) := by
    intro z z0 z1
    have zp : 0 < z := by linarith
    have za : 0 < z - 0.875 := by linarith
    have r1 : 0.875 * z / (z - 0.875) ≤ 1.012 := by rw [div_le_iff₀ za]; linarith
    have r2 : 0.95 ≤ 0.875 * z / (z - 0.875) := by rw [le_div_iff₀ za]; linarith
    have den : 0 < 1 - 0.875 / z := by rw [sub_pos, div_lt_one zp]; linarith
    have e1 : exp (-(c / z)) ≤ 0.76 := by
      have h2 : 0.28 ≤ c / z := by rw [le_div_iff₀ zp]; linarith [c0.1]
      refine (exp_le_exp.2 (neg_le_neg h2)).trans ?_
      rw [exp_neg]
      have h4 := quadratic_le_exp_of_nonneg (show (0:ℝ) ≤ 0.28 by norm_num)
      refine (inv_anti₀ (by norm_num) (show (1.319:ℝ) ≤ exp 0.28 from le_trans (by norm_num) h4)).trans (by norm_num)
    have u4 : u z ≤ 0.39 := by
      simp only [hu]
      rw [div_le_iff₀ den]
      have : 0.875 / z ≤ 0.135 := by rw [div_le_iff₀ zp]; linarith
      linarith
    refine ⟨zp, za, div_nonneg (mul_nonneg (by norm_num) (exp_pos _).le) den.le, u4, ?_, ?_, r1, by linarith⟩
    · simp only [hv]; linarith [c0.1]
    · simp only [hv]; linarith [c0.2]
  have du : ∀ z, 6.5 < z → z < 10.2 → HasDerivAt u (u z * v z / z ^ 2) z := by
    intro z z0 z1
    obtain ⟨zp, za, _⟩ := facts z z0 z1
    have den : 1 - 0.875 / z ≠ 0 := by
      have : 0.875 / z < 1 := by rw [div_lt_one zp]; linarith
      linarith
    have h := ((((hasDerivAt_inv zp.ne').const_mul c).neg).exp).const_mul 0.411
    have h2 := ((hasDerivAt_inv zp.ne').const_mul 0.875).const_sub 1
    have e : u = fun z => 0.411 * exp (-(c * z⁻¹)) / (1 - 0.875 * z⁻¹) := by
      funext w; simp only [hu, div_eq_mul_inv]
    rw [e]
    have den' : 1 - 0.875 * z⁻¹ ≠ 0 := by rwa [← div_eq_mul_inv]
    refine (h.div h2 den').congr_deriv ?_
    simp only [hv, Pi.neg_apply]
    have := zp.ne'
    have := za.ne'
    field_simp
    try ring
  have dv : ∀ z, 6.5 < z → z < 10.2 → HasDerivAt v (0.875 * 0.875 / (z - 0.875) ^ 2) z := by
    intro z z0 z1
    obtain ⟨zp, za, _⟩ := facts z z0 z1
    have h := (((hasDerivAt_id z).const_mul 0.875).div ((hasDerivAt_id z).sub_const 0.875) za.ne').const_sub c
    refine h.congr_deriv ?_
    simp only [id_eq]
    have := za.ne'
    field_simp
    try ring
  set f' : ℝ → ℝ := fun z => log (1 - u z) - u z * v z / (z * (1 - u z)) with hf'
  set f'' : ℝ → ℝ := fun z => -(u z * (0.875 * z / (z - 0.875)) ^ 2 / (1 - u z) + u z * v z ^ 2 / (1 - u z) ^ 2) / z ^ 3
    with hf''
  refine ⟨f', f'', ?_, ?_, ?_⟩
  · have o : ∀ᶠ z in 𝓝 y, z ∈ Ioo 6.5 10.2 := Ioo_mem_nhds (by linarith) (by linarith)
    refine o.mono fun z hz => ?_
    obtain ⟨zp, za, _, u4, _⟩ := facts z hz.1 hz.2
    have m : 1 - u z ≠ 0 := by linarith
    have h := (hasDerivAt_id z).mul (((du z hz.1 hz.2).const_sub 1).log m)
    refine h.congr_deriv ?_
    simp only [hf', id_eq]
    have := zp.ne'
    field_simp
    try ring
  · have y0 : 6.5 < y := by linarith
    have y2 : y < 10.2 := by linarith
    obtain ⟨zp, za, _, u4, _⟩ := facts y y0 y2
    have m : 1 - u y ≠ 0 := by linarith
    have U := du y y0 y2
    have h1 := (U.const_sub 1).log m
    have h2 := (U.mul (dv y y0 y2)).div ((hasDerivAt_id y).mul (U.const_sub 1)) (mul_ne_zero zp.ne' m)
    refine (h1.sub h2).congr_deriv ?_
    simp only [hf'', id_eq, Pi.mul_apply]
    have := zp.ne'
    have := za.ne'
    have e : v y = c - 0.875 * y / (y - 0.875) := rfl
    field_simp
    try ring
  · obtain ⟨zp, za, u0, u4, v1, v2, r1, r0⟩ := facts y (by linarith) (by linarith)
    simp only [hf'']
    refine div_le_div_of_nonneg_right (neg_le_neg ?_) (pow_nonneg zp.le 3)
    have a1 : u y * (0.875 * y / (y - 0.875)) ^ 2 / (1 - u y) ≤ 0.39 * 1.025 / 0.61 := by
      have := mul_le_mul u4 (show (0.875 * y / (y - 0.875)) ^ 2 ≤ 1.025 from
        (pow_le_pow_left₀ r0 r1 2).trans (by norm_num)) (sq_nonneg _) (by norm_num : (0:ℝ) ≤ 0.39)
      exact div_le_div₀ (by norm_num) this (by norm_num) (by linarith)
    have a2 : u y * v y ^ 2 / (1 - u y) ^ 2 ≤ 0.39 * 4 / 0.3721 := by
      have := mul_le_mul u4 (show v y ^ 2 ≤ 4 from (pow_le_pow_left₀ (by linarith) v2 2).trans (by norm_num))
        (sq_nonneg _) (by norm_num : (0:ℝ) ≤ 0.39)
      refine div_le_div₀ (by norm_num) this (by norm_num) ?_
      have := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 0.61) (show 0.61 ≤ 1 - u y by linarith) 2
      exact le_trans (by norm_num) this
    refine (add_le_add a1 a2).trans (by norm_num)

set_option maxHeartbeats 400000 in
/-- a function with second derivative `≥ -2 k` on `[l, r]` lies below its ends plus `k (y - l)(r - y)` -/
lemma si_chord2 {f : ℝ → ℝ} {l r k M : ℝ} (lr : l ≤ r) (H : ∀ y ∈ Icc l r, ∃ f' f'' : ℝ → ℝ,
      (∀ᶠ z in 𝓝 y, HasDerivAt f (f' z) z) ∧ HasDerivAt f' (f'' y) y ∧ -(2 * k) ≤ f'' y)
    (hl : f l ≤ M) (hr : f r ≤ M) : ∀ y ∈ Icc l r, f y ≤ M + k * (y - l) * (r - y) := by
  set g : ℝ → ℝ := fun y => f y + k * (y - l) * (y - r) with hg
  have dq : ∀ z, HasDerivAt (fun y => k * (y - l) * (y - r)) (k * (2 * z - l - r)) z := by
    intro z
    have := (((hasDerivAt_id z).sub_const l).const_mul k).mul ((hasDerivAt_id z).sub_const r)
    refine this.congr_deriv ?_
    simp only [id_eq]; ring
  have dq2 : ∀ z, HasDerivAt (fun y => k * (2 * y - l - r)) (2 * k) z := by
    intro z
    have := ((((hasDerivAt_id z).const_mul 2).sub_const l).sub_const r).const_mul k
    refine this.congr_deriv ?_
    ring
  have d1 : ∀ y ∈ Icc l r, HasDerivAt f (deriv f y) y := fun y hy => by
    obtain ⟨f', _, h, _⟩ := H y hy
    have := h.self_of_nhds
    exact this.differentiableAt.hasDerivAt
  have cv : ConvexOn ℝ (Icc l r) g := by
    have gd : ∀ y ∈ Icc l r, HasDerivAt g (deriv f y + k * (2 * y - l - r)) y := fun y hy => (d1 y hy).add (dq y)
    have m : MonotoneOn (fun y => deriv f y + k * (2 * y - l - r)) (Icc l r) := by
      have d : ∀ y ∈ Icc l r, ∃ d, HasDerivAt (fun y => deriv f y + k * (2 * y - l - r)) d y ∧ 0 ≤ d := by
        intro y hy
        obtain ⟨f', f'', h1, h2, h3⟩ := H y hy
        have e : deriv f =ᶠ[𝓝 y] f' := h1.mono fun z hz => hz.deriv
        exact ⟨_, (h2.congr_of_eventuallyEq e).add (dq2 y), by linarith⟩
      choose! d hd d0 using d
      exact monotoneOn_of_hasDerivWithinAt_nonneg (f' := d) (convex_Icc _ _)
        (fun y hy => (hd y hy).continuousAt.continuousWithinAt)
        (fun y hy => (hd y (interior_subset hy)).hasDerivWithinAt) (fun y hy => d0 y (interior_subset hy))
    have e : EqOn (fun y => deriv f y + k * (2 * y - l - r)) (deriv g) (interior (Icc l r)) :=
      fun y hy => (gd y (interior_subset hy)).deriv.symm
    exact MonotoneOn.convexOn_of_deriv (convex_Icc _ _)
      (fun y hy => (gd y hy).continuousAt.continuousWithinAt)
      (fun y hy => (gd y (interior_subset hy)).differentiableAt.differentiableWithinAt)
      ((m.mono interior_subset).congr e)
  intro y hy
  have h := cv.le_max_of_mem_Icc (left_mem_Icc.2 lr) (right_mem_Icc.2 lr) hy
  have e1 : g l = f l := by simp only [hg]; ring
  have e2 : g r = f r := by simp only [hg]; ring
  rw [e1, e2] at h
  have := h.trans (max_le hl hr)
  simp only [hg] at this
  linarith

/-- `log` of right over left of the first-hit inequality, in `y = 1/n`, band A -/
def si_cPA (y : ℝ) : ℝ := log (1 - 2.320 * 0.411) - log (0.9 * (1.038 * 1.063 * 0.447) * 1.025) + 1.024 + log 1.66
  + log 0.411 + 0.5479 * y + log (4 * y) * y⁻¹ - log 8 * y⁻¹ - log (1 - 0.875 * y⁻¹)
  + y * log (1 - 0.411 * exp (-(log 17.6 / y)) / (1 - 0.875 / y))
/-- band B -/
def si_cPB (y : ℝ) : ℝ := log (1 - 2.343 * 0.411) - log (0.9 * (1.038 * 1.063 * 0.463) * 1.025) + 0.73
  + (0.60466 + 0.13 * (log (1.78 * 1.005 * 0.40 / 0.13) + log (0.411 / 0.40))) * y - log y + log (4 * y) * y⁻¹
  - 0.13 * log 8 - 0.13 * (y * log (1 - 0.875 * y⁻¹))
  + y * log (1 - 0.411 * exp (-(log 17.6 / y)) / (1 - 0.875 / y))

set_option maxHeartbeats 400000 in
lemma si_cvA {y : ℝ} (hy : y ∈ Icc (8:ℝ) 10) : ∃ f' f'' : ℝ → ℝ, (∀ᶠ z in 𝓝 y, HasDerivAt si_cPA (f' z) z) ∧
    HasDerivAt f' (f'' y) y ∧ -(2 * 0.004) ≤ f'' y := by
  obtain ⟨p', p'', P1, P2, P3⟩ := si_persp (y := y) (by linarith [hy.1]) (by linarith [hy.2])
  set f' : ℝ → ℝ := fun z => 0.5479 + (1 - log (4 * z)) / z ^ 2 + log 8 / z ^ 2 - 0.875 / (z * (z - 0.875)) + p' z with hf'
  set f'' : ℝ → ℝ := fun z => (2 * log (4 * z) - 3) / z ^ 3 - 2 * log 8 / z ^ 3
    + 0.875 * (2 * z - 0.875) / (z ^ 2 * (z - 0.875) ^ 2) + p'' z with hf''
  have y0 : 0 < y := by linarith [hy.1]
  have ya : 0 < y - 0.875 := by linarith [hy.1]
  refine ⟨f', f'', ?_, ?_, ?_⟩
  · have o : ∀ᶠ z in 𝓝 y, (1:ℝ) < z := Ioi_mem_nhds (by linarith [hy.1])
    refine (P1.and o).mono fun z hz => ?_
    obtain ⟨hp, z1⟩ := hz
    have z0 : 0 < z := by linarith
    have za : 0 < z - 0.875 := by linarith
    have m : 1 - 0.875 * z⁻¹ ≠ 0 := by
      have : 0.875 * z⁻¹ < 1 := by rw [← div_eq_mul_inv, div_lt_one z0]; linarith
      linarith
    have l4 : HasDerivAt (fun z => log (4 * z)) z⁻¹ z := by
      have := ((hasDerivAt_id z).const_mul 4).log (mul_ne_zero (by norm_num) z0.ne')
      refine this.congr_deriv ?_
      simp only [id_eq]; have := z0.ne'; field_simp; try ring
    have iv := hasDerivAt_inv z0.ne'
    have h := ((((((hasDerivAt_id z).const_mul 0.5479).const_add (log (1 - 2.320 * 0.411)
      - log (0.9 * (1.038 * 1.063 * 0.447) * 1.025) + 1.024 + log 1.66 + log 0.411)).add (l4.mul iv)).sub
      (iv.const_mul (log 8))).sub (((iv.const_mul 0.875).const_sub 1).log m)).add hp
    refine h.congr_deriv ?_
    simp only [hf']
    have := z0.ne'
    have e1 : 1 - 0.875 * z⁻¹ = (z - 0.875) / z := by field_simp; try ring
    rw [e1]
    have := z0.ne'
    have := za.ne'
    field_simp
    try ring
  · have l4 : HasDerivAt (fun z => log (4 * z)) y⁻¹ y := by
      have := ((hasDerivAt_id y).const_mul 4).log (mul_ne_zero (by norm_num) y0.ne')
      refine this.congr_deriv ?_
      simp only [id_eq]; have := y0.ne'; field_simp; try ring
    have sq := (hasDerivAt_id y).pow 2
    have h1 := (l4.const_sub 1).div sq (pow_ne_zero 2 y0.ne')
    have h2 := (hasDerivAt_const y (log 8)).div sq (pow_ne_zero 2 y0.ne')
    have h3 := (hasDerivAt_const y (0.875:ℝ)).div ((hasDerivAt_id y).mul ((hasDerivAt_id y).sub_const 0.875))
      (mul_ne_zero y0.ne' ya.ne')
    refine ((((h1.const_add 0.5479).add h2).sub h3).add P2).congr_deriv ?_
    simp only [hf'', id_eq, Pi.pow_apply, Pi.mul_apply]
    have := y0.ne'
    have := ya.ne'
    field_simp
    try ring
  · have l32 : 3.46 ≤ log (4 * y) := by
      have e : log (32:ℝ) = 5 * log 2 := by
        rw [show (32:ℝ) = 2 ^ 5 by norm_num, log_pow]; norm_num
      have := log_le_log (by norm_num : (0:ℝ) < 32) (show (32:ℝ) ≤ 4 * y by linarith [hy.1])
      have := log_two_gt_d9
      linarith
    have l8 : log 8 ≤ 2.08 := by
      have e : log (8:ℝ) = 3 * log 2 := by rw [show (8:ℝ) = 2 ^ 3 by norm_num, log_pow]; norm_num
      have := log_two_lt_d9
      linarith
    have y3 : 0 < y ^ 3 := pow_pos y0 3
    have h1 : 1.75 / y ^ 3 ≤ 0.875 * (2 * y - 0.875) / (y ^ 2 * (y - 0.875) ^ 2) := by
      rw [div_le_div_iff₀ y3 (mul_pos (pow_pos y0 2) (pow_pos ya 2))]
      have k : 2 * (y - 0.875) ^ 2 ≤ (2 * y - 0.875) * y := by nlinarith only [y0, ya]
      have := mul_le_mul_of_nonneg_left k (show 0 ≤ 0.875 * y ^ 2 by positivity)
      linear_combination this
    have h2 : (1.5 - 1.75) / y ^ 3 ≤ (2 * log (4 * y) - 3) / y ^ 3 - 2 * log 8 / y ^ 3 := by
      rw [← sub_div]; exact div_le_div_of_nonneg_right (by linarith) y3.le
    have h3 : -(2 * 0.004) ≤ (1.5 - 5.125) / y ^ 3 := by
      rw [le_div_iff₀ y3]
      have : (8:ℝ) ^ 3 ≤ y ^ 3 := pow_le_pow_left₀ (by norm_num) hy.1 3
      linarith
    have h4 : (1.5 - 5.125) / y ^ 3 = (1.5 - 1.75) / y ^ 3 + 1.75 / y ^ 3 + -5.125 / y ^ 3 := by ring
    simp only [hf'']
    linarith

set_option maxHeartbeats 400000 in
lemma si_cvB {y : ℝ} (hy : y ∈ Icc (20 / 3 : ℝ) 8) : ∃ f' f'' : ℝ → ℝ, (∀ᶠ z in 𝓝 y, HasDerivAt si_cPB (f' z) z) ∧
    HasDerivAt f' (f'' y) y ∧ -(2 * 0) ≤ f'' y := by
  obtain ⟨p', p'', P1, P2, P3⟩ := si_persp (y := y) (by linarith [hy.1]) (by linarith [hy.2])
  set β : ℝ := 0.60466 + 0.13 * (log (1.78 * 1.005 * 0.40 / 0.13) + log (0.411 / 0.40)) with hβ
  set f' : ℝ → ℝ := fun z => β - z⁻¹ + (1 - log (4 * z)) / z ^ 2
    - 0.13 * (log (1 - 0.875 * z⁻¹) + 0.875 / (z - 0.875)) + p' z with hf'
  set f'' : ℝ → ℝ := fun z => 1 / z ^ 2 + (2 * log (4 * z) - 3) / z ^ 3
    + 0.13 * (0.875 ^ 2 / (z * (z - 0.875) ^ 2)) + p'' z with hf''
  have y0 : 0 < y := by linarith [hy.1]
  have ya : 0 < y - 0.875 := by linarith [hy.1]
  have mm : ∀ z : ℝ, 1 < z → 1 - 0.875 * z⁻¹ ≠ 0 := by
    intro z z1
    have : 0.875 * z⁻¹ < 1 := by rw [← div_eq_mul_inv, div_lt_one (by linarith)]; linarith
    linarith
  refine ⟨f', f'', ?_, ?_, ?_⟩
  · have o : ∀ᶠ z in 𝓝 y, (1:ℝ) < z := Ioi_mem_nhds (by linarith [hy.1])
    refine (P1.and o).mono fun z hz => ?_
    obtain ⟨hp, z1⟩ := hz
    have z0 : 0 < z := by linarith
    have za : 0 < z - 0.875 := by linarith
    have l4 : HasDerivAt (fun z => log (4 * z)) z⁻¹ z := by
      have := ((hasDerivAt_id z).const_mul 4).log (mul_ne_zero (by norm_num) z0.ne')
      refine this.congr_deriv ?_
      simp only [id_eq]; have := z0.ne'; field_simp; try ring
    have iv := hasDerivAt_inv z0.ne'
    have l9 := ((iv.const_mul 0.875).const_sub 1).log (mm z z1)
    have h := (((((((hasDerivAt_id z).const_mul β).const_add (log (1 - 2.343 * 0.411)
      - log (0.9 * (1.038 * 1.063 * 0.463) * 1.025) + 0.73)).sub (hasDerivAt_log z0.ne')).add (l4.mul iv)).sub_const
      (0.13 * log 8)).sub (((hasDerivAt_id z).mul l9).const_mul 0.13)).add hp
    refine h.congr_deriv ?_
    simp only [hf', id_eq]
    have := z0.ne'
    have e1 : 1 - 0.875 * z⁻¹ = (z - 0.875) / z := by field_simp; try ring
    rw [e1]
    have := z0.ne'
    have := za.ne'
    field_simp
    try ring
  · have l4 : HasDerivAt (fun z => log (4 * z)) y⁻¹ y := by
      have := ((hasDerivAt_id y).const_mul 4).log (mul_ne_zero (by norm_num) y0.ne')
      refine this.congr_deriv ?_
      simp only [id_eq]; have := y0.ne'; field_simp; try ring
    have sq := (hasDerivAt_id y).pow 2
    have h1 := (l4.const_sub 1).div sq (pow_ne_zero 2 y0.ne')
    have iv := hasDerivAt_inv y0.ne'
    have l9 := ((iv.const_mul 0.875).const_sub 1).log (mm y (by linarith [hy.1]))
    have h3 := (hasDerivAt_const y (0.875:ℝ)).div ((hasDerivAt_id y).sub_const 0.875) ya.ne'
    refine ((((iv.const_sub β).add h1).sub ((l9.add h3).const_mul 0.13)).add P2).congr_deriv ?_
    simp only [hf'', id_eq, Pi.pow_apply]
    have := y0.ne'
    have e1 : 1 - 0.875 * y⁻¹ = (y - 0.875) / y := by field_simp; try ring
    rw [e1]
    have := y0.ne'
    have := ya.ne'
    field_simp
    try ring
  · have l32 : 3.2 ≤ log (4 * y) := by
      have e : log (26:ℝ) = 4 * log 2 + log (13 / 8) := by
        rw [show (4:ℝ) * log 2 = log (2 ^ 4) by rw [log_pow]; norm_num, ← log_mul (by norm_num) (by norm_num)]; norm_num
      have : 0.48 ≤ log (13 / 8 : ℝ) := si_llb (by norm_num) (by norm_num)
      have := log_le_log (by norm_num : (0:ℝ) < 26) (show (26:ℝ) ≤ 4 * y by linarith [hy.1])
      have := log_two_gt_d9
      linarith
    have y3 : 0 < y ^ 3 := pow_pos y0 3
    have h1 : 0 ≤ (2 * log (4 * y) - 3) / y ^ 3 := div_nonneg (by linarith) y3.le
    have h2 : 0 ≤ 0.13 * (0.875 ^ 2 / (y * (y - 0.875) ^ 2)) :=
      mul_nonneg (by norm_num) (div_nonneg (by norm_num) (mul_nonneg y0.le (sq_nonneg _)))
    have h3 : 0 ≤ 1 / y ^ 2 + -5.125 / y ^ 3 := by
      have e : 1 / y ^ 2 + -5.125 / y ^ 3 = (y - 5.125) / y ^ 3 := by have := y0.ne'; field_simp; try ring
      rw [e]; exact div_nonneg (by linarith [hy.1]) y3.le
    simp only [hf'']
    linarith

/-- `q_L`'s log and the perspective term, from `8^{-n}` and `C = 2.2^n` -/
lemma si_l {y : ℝ} (y6 : 6.6 ≤ y) (y1 : y ≤ 10) :
    let n := 1 / y
    let l := 0.411 * exp (-(n * log 8)) / (1 - 0.875 * n)
    0 < l ∧ l ≤ 0.37 ∧ 1 - 0.411 * exp (-(log 17.6 / y)) / (1 - 0.875 / y) = 1 - l / (2.2:ℝ) ^ n ∧
      0 < 1 - l / (2.2:ℝ) ^ n := by
  intro n l
  have y0 : 0 < y := by linarith
  have nn : 0 < n := div_pos one_pos y0
  have n9 : n ≤ 0.152 := by simp only [n]; rw [div_le_iff₀ y0]; linarith
  have n1 : 0.1 ≤ n := by simp only [n]; rw [le_div_iff₀ y0]; linarith
  have den : 0 < 1 - 0.875 * n := by linarith
  have lp : 0 < l := div_pos (mul_pos (by norm_num) (exp_pos _)) den
  have l8 : 2.079 ≤ log 8 := by
    have e : log (8:ℝ) = 3 * log 2 := by rw [show (8:ℝ) = 2 ^ 3 by norm_num, log_pow]; norm_num
    have := log_two_gt_d9
    linarith
  have l37 : l ≤ 0.37 := by
    have h1 : exp (-(n * log 8)) ≤ 0.9 * (1 - 0.875 * n) := by
      have e1 : exp (-(n * log 8)) ≤ exp (-(2.079 * n)) :=
        exp_le_exp.2 (neg_le_neg (by have := mul_le_mul_of_nonneg_left l8 nn.le; linarith))
      have h2 : 0 ≤ 2.079 * n := by linarith
      have h3 := quadratic_le_exp_of_nonneg h2
      rw [exp_neg (2.079 * n)] at e1
      have h4 : 0 < 1 + 2.079 * n + (2.079 * n) ^ 2 / 2 := by positivity
      have h5 := e1.trans (inv_anti₀ h4 h3)
      refine h5.trans ?_
      rw [inv_eq_one_div, div_le_iff₀ h4]
      nlinarith only [n1, n9, nn, sq_nonneg n, mul_nonneg (mul_nonneg nn.le (sub_nonneg.2 n9))
        (add_nonneg (by norm_num : (0:ℝ) ≤ 0.152) nn.le)]
    simp only [l]
    rw [div_le_iff₀ den]
    linarith
  have C1 : 1 ≤ (2.2:ℝ) ^ n := one_le_rpow (by norm_num) nn.le
  have Cp : 0 < (2.2:ℝ) ^ n := by linarith
  have e : exp (-(log 17.6 / y)) = exp (-(n * log 8)) / (2.2:ℝ) ^ n := by
    rw [rpow_def_of_pos (by norm_num), ← exp_sub]
    congr 1
    rw [show (17.6:ℝ) = 8 * 2.2 by norm_num, log_mul (by norm_num) (by norm_num)]
    simp only [n]; ring
  refine ⟨lp, l37, ?_, ?_⟩
  · have e2 : 0.875 / y = 0.875 * n := by simp only [n]; ring
    rw [e, e2]; simp only [l]
    have := den.ne'
    have := Cp.ne'
    field_simp
    try ring
  · rw [sub_pos, div_lt_one Cp]; linarith

set_option maxHeartbeats 400000 in
/-- rate of `P` when `P ≤ .18` and `q1 ≤ q ≤ .411` -/
lemma si_rate {a b q1 : ℝ} {φ : ℝ → ℝ} (hb : 0 < b) (hab : b < a) (hs : a + b < 1) (p : Pr a b φ)
    (n0 : 0.10 ≤ 1 - a) (n1 : 1 - a ≤ 0.15) (b13 : b ≤ 0.13) (x : ℝ) (P18 : Pp a b (dens φ) x ≤ 0.18)
    (q3 : 0.3008 ≤ q1) (qq : q1 ≤ Qp a b (dens φ) x) (q4 : Qp a b (dens φ) x ≤ 0.411) :
    0.783 * q1 / (1.016 - q1) ≤ 1 - sl a (dens φ) x := by
  have H := adm hb hab hs p x
  have M1 := ps_M1_le hb hab hs p x
  have Mb := ps_Mb_le hb hab hs p x
  dsimp only at M1
  set u := sl a (dens φ) x with hu
  set w := sl b (dens φ) x with hw
  set P := Pp a b (dens φ) x with hP
  set q := Qp a b (dens φ) x with hq
  set M := Mt (dens φ) 1 x with hM
  have a0 : 0 < a := hb.trans hab
  have a85 : 0.85 ≤ a := by linarith
  have u1 : u < 1 := H.u1
  have wu : w ≤ u := H.wu
  have w0 : 0 < w := H.w0
  have u0 : 0 < u := w0.trans_le wu
  have P0 : 0 < P := H.P0
  have q0 : 0 < q := by linarith
  have w12 : w ≤ 1.202 * P := by
    refine H.wP.trans ?_
    rw [mul_comm 1.202]
    refine mul_le_mul_of_nonneg_left ?_ P0.le
    have r : 0 < u / q := div_pos u0 q0
    have ba : b / a ≤ 0.153 := by rw [div_le_iff₀ a0]; linarith
    have ba0 : 0 ≤ b / a := (div_pos hb a0).le
    have l1 : log (u / q) ≤ 1.2014 := by
      refine (log_le_log r (show u / q ≤ 3.3246 by rw [div_le_iff₀ q0]; linarith)).trans ?_
      have e : log (3.3246:ℝ) = log 2 + log (1.6623:ℝ) := by
        rw [← log_mul (by norm_num) (by norm_num)]; norm_num
      have : log (1.6623:ℝ) ≤ 0.50822 := si_lub (by norm_num) (by norm_num)
      have := log_two_lt_d9
      linarith
    have l2 : (0.1839:ℝ) ≤ log 1.202 := si_llb (by norm_num) (by norm_num)
    rw [rpow_def_of_pos r, ← exp_log (show (0:ℝ) < 1.202 by norm_num)]
    refine exp_le_exp.2 ?_
    have h1 := mul_le_mul_of_nonneg_right l1 ba0
    linarith
  have w2 : w ≤ 0.2164 := by linarith
  have l0 : 0 < 1 - w := by linarith
  have R0 : 0 ≤ (1 - u) / (1 - w) := div_nonneg (by linarith) l0.le
  set R := (1 - u) / (1 - w) with hR
  have f1 : P * Mt (dens φ) b x + 2 * w - 1 ≤ 3 * w - 1 := by linarith
  have M2 : M ≤ 1 + w + (3 * w - 1) * R := by
    refine M1.trans ?_
    have := mul_le_mul_of_nonneg_right f1 R0
    linarith
  have n9 : 0 < 1 - a := by linarith
  have key : ∀ T : ℝ, M ^ (1 - a) ≤ T → q1 / (T - q1) ≤ R ∧ 0 < T - q1 := by
    intro T hT
    have I := H.I1
    have M0 : 0 < M := H.M0
    have d : 0 < 2 - u - w := by linarith
    have Mn : 0 < M ^ (1 - a) := rpow_pos_of_pos M0 _
    have h1 : q * (2 - u - w) ≤ T * (1 - u) :=
      I.trans (mul_le_mul_of_nonneg_right hT (by linarith))
    have h2 : q1 * (2 - u - w) ≤ T * (1 - u) := (mul_le_mul_of_nonneg_right qq d.le).trans h1
    have e2 : 2 - u - w = (1 - u) + (1 - w) := by ring
    rw [e2] at h2
    have u9 : 0 < 1 - u := by linarith
    have Tq : 0 < T - q1 := by
      by_contra c
      have := mul_nonpos_of_nonpos_of_nonneg (not_lt.1 c) u9.le
      have := mul_pos (show 0 < q1 by linarith) l0
      linarith
    refine ⟨?_, Tq⟩
    rw [hR, div_le_div_iff₀ Tq l0]
    linear_combination h2
  have M3 : M ≤ 1.2164 := by
    have := mul_nonpos_of_nonpos_of_nonneg (show 3 * w - 1 ≤ 0 by linarith) R0
    linarith
  have M0 : 0 < M := H.M0
  have t1 : M ^ (1 - a) ≤ 1.232 := by
    have h1 : M ^ (1 - a) ≤ (1.2164:ℝ) ^ (1 - a) := rpow_le_rpow M0.le M3 n9.le
    have h2 : (1.2164:ℝ) ^ (1 - a) ≤ (1.2164:ℝ) ^ (1:ℝ) := rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
    rw [rpow_one] at h2
    linarith
  obtain ⟨k1, k2⟩ := key _ t1
  have k3 : 0.3229 ≤ R := by
    refine le_trans ?_ k1
    rw [le_div_iff₀ k2]; linarith
  have M4 : M ≤ 1.11 := by
    have h1 := mul_le_mul_of_nonpos_left k3 (show 3 * w - 1 ≤ 0 by linarith)
    linarith
  have t2 : M ^ (1 - a) ≤ 1.016 := by
    have h1 : M ^ (1 - a) ≤ (1.11:ℝ) ^ (1 - a) := rpow_le_rpow M0.le M4 n9.le
    have h2 : (1.11:ℝ) ^ (1 - a) ≤ (1.11:ℝ) ^ (0.15:ℝ) := rpow_le_rpow_of_exponent_le (by norm_num) n1
    have h3 : (1.11:ℝ) ^ (0.15:ℝ) ≤ 1.016 := by
      have l1 : log (1.11:ℝ) ≤ 0.1044 := si_lub (by norm_num) (by norm_num)
      have l2 : (0.01587:ℝ) ≤ log 1.016 := si_llb (by norm_num) (by norm_num)
      rw [rpow_def_of_pos (by norm_num), ← exp_log (show (0:ℝ) < 1.016 by norm_num)]
      exact exp_le_exp.2 (by linarith)
    linarith
  obtain ⟨k4, k5⟩ := key _ t2
  have e : 1 - u = R * (1 - w) := by rw [hR, div_mul_cancel₀ _ l0.ne']
  rw [e]
  have h1 := mul_le_mul k4 (show 0.783 ≤ 1 - w by linarith) (by norm_num) R0
  refine le_trans (le_of_eq ?_) h1
  ring

/-- `P` stays below `P(s)` on `[x, s]`, growing at rate `r` -/
lemma si_back {a b r x s : ℝ} {φ : ℝ → ℝ} (hb : 0 < b) (hab : b < a) (hs : a + b < 1) (p : Pr a b φ)
    (xs : x ≤ s) (r0 : 0 ≤ r) (Ps : Pp a b (dens φ) s < 0.18)
    (H : ∀ y ∈ Icc x s, Pp a b (dens φ) y ≤ 0.18 → r ≤ 1 - sl a (dens φ) y - b) :
    log (Pp a b (dens φ) x) ≤ log (Pp a b (dens φ) s) - r * (s - x) := by
  set P := Pp a b (dens φ) with hP
  have cP : Continuous P := continuous_iff_continuousAt.2 fun y => (PQ_deriv hb hab hs p y).1.continuousAt
  have mono : ∀ x1, x ≤ x1 → x1 ≤ s → (∀ y ∈ Icc x1 s, P y ≤ 0.18) →
      log (P x1) - r * x1 ≤ log (P s) - r * s := by
    intro x1 h1 h2 h3
    have d : ∀ y, HasDerivAt (fun y => log (P y) - r * y) (1 - sl a (dens φ) y - b - r) y := by
      intro y
      have Py : 0 < P y := (adm hb hab hs p y).P0
      have h := ((PQ_deriv hb hab hs p y).1.log Py.ne').sub ((hasDerivAt_id y).const_mul r)
      refine h.congr_deriv ?_
      rw [mul_div_cancel_left₀ _ Py.ne']; ring
    have m : MonotoneOn (fun y => log (P y) - r * y) (Icc x1 s) :=
      monotoneOn_of_hasDerivWithinAt_nonneg (f' := fun y => 1 - sl a (dens φ) y - b - r) (convex_Icc _ _)
        (fun y _ => (d y).continuousAt.continuousWithinAt) (fun y _ => (d y).hasDerivWithinAt)
        (fun y hy => by
          have hy' := interior_subset hy
          have := H y ⟨h1.trans hy'.1, hy'.2⟩ (h3 y hy')
          linarith)
    exact m (left_mem_Icc.2 h2) (right_mem_Icc.2 h2) h2
  have below : ∀ y ∈ Icc x s, P y ≤ 0.18 := by
    intro y hy
    by_contra c
    push Not at c
    obtain ⟨t0, t0s, e, above⟩ := ps_last (f := fun y => -P y) cP.neg (t := s) (c := -0.18) (by linarith)
      ⟨y, hy.2, by linarith⟩
    have e' : P t0 = 0.18 := neg_inj.1 e
    have le : ∀ z ∈ Icc t0 s, P z ≤ 0.18 := fun z hz => neg_le_neg_iff.1 (above z hz)
    have ty : y < t0 := by
      by_contra c2
      have := le y ⟨not_lt.1 c2, hy.2⟩
      linarith
    have h := mono t0 (hy.1.trans ty.le) t0s le
    rw [e'] at h
    have h2 : log (P s) < log 0.18 := log_lt_log (adm hb hab hs p s).P0 Ps
    have h3 := mul_le_mul_of_nonneg_left t0s r0
    linarith
  have h := mono x le_rfl xs below
  linarith

set_option maxHeartbeats 400000 in
/-- the price decreases against `W^{1-b}` -/
lemma si_ratio {n n0 b c C H W : ℝ} (n1 : 0.10 ≤ n) (n2 : n ≤ 0.15) (b0 : 0 ≤ b) (b13 : b ≤ 0.13) (n00 : 0 ≤ n0)
    (C1 : 1.082 ≤ C) (W0 : 0 < W) (Wn : W ≤ n) (c0 : 0.3 ≤ c) (cl : c / (1 - 0.875 * n) ≤ 0.37) :
    -(H + n0 * log (c / (1 - 0.875 * n) / 0.40) + log (1 - c / (1 - 0.875 * n) / C)) / n - (1 - b) * log n
      ≤ -(H + n0 * log (c / (1 - 0.875 * W) / 0.40) + log (1 - c / (1 - 0.875 * W) / C)) / n - (1 - b) * log W := by
  have np : 0 < n := by linarith
  set h : ℝ → ℝ := fun x => -(H + n0 * log (c / (1 - 0.875 * x) / 0.40) + log (1 - c / (1 - 0.875 * x) / C)) / n
    - (1 - b) * log x with hh
  have facts : ∀ x ∈ Icc W n, 0 < x ∧ 0 < 1 - 0.875 * x ∧ 0 < c / (1 - 0.875 * x) ∧ c / (1 - 0.875 * x) ≤ 0.37 := by
    intro x hx
    have x0 : 0 < x := W0.trans_le hx.1
    have d : 0 < 1 - 0.875 * x := by linarith [hx.2]
    have dn : 0 < 1 - 0.875 * n := by linarith
    refine ⟨x0, d, div_pos (by linarith) d, le_trans ?_ cl⟩
    exact div_le_div_of_nonneg_left (by linarith) dn (by linarith [hx.2])
  have der : ∀ x ∈ Icc W n, ∃ d, HasDerivAt h d x ∧ d ≤ 0 := by
    intro x hx
    obtain ⟨x0, d0, q0, q7⟩ := facts x hx
    set q := c / (1 - 0.875 * x) with hq
    have Cp : 0 < C := by linarith
    have Cq : 0 < C - q := by linarith
    have m : 0 < 1 - q / C := by rw [sub_pos, div_lt_one Cp]; linarith
    have den := ((hasDerivAt_id x).const_mul 0.875).const_sub 1
    have dq : HasDerivAt (fun x => c / (1 - 0.875 * x)) (q * (0.875 / (1 - 0.875 * x))) x := by
      refine ((hasDerivAt_const x c).div den d0.ne').congr_deriv ?_
      simp only [hq, id_eq]
      have := d0.ne'
      field_simp
      try ring
    have l1 := (dq.div_const 0.40).log (div_pos q0 (by norm_num)).ne'
    have l2 := ((dq.div_const C).const_sub 1).log m.ne'
    have D := ((((l1.const_mul n0).const_add H).add l2).neg.div_const n).sub
      ((hasDerivAt_log x0.ne').const_mul (1 - b))
    refine ⟨_, D, ?_⟩
    try rw [← hq]
    have e : -(n0 * (q * (0.875 / (1 - 0.875 * x)) / 0.40 / (q / 0.40))
        + -(q * (0.875 / (1 - 0.875 * x)) / C) / (1 - q / C)) / n - (1 - b) * x⁻¹
        = (q / (C - q) - n0) * (0.875 / (1 - 0.875 * x)) / n - (1 - b) / x := by
      have := q0.ne'
      have := Cp.ne'
      have := Cq.ne'
      have := d0.ne'
      have := x0.ne'
      have := np.ne'
      have e2 : 1 - q / C = (C - q) / C := by field_simp
      rw [e2]
      field_simp
      try ring
    rw [e, sub_nonpos, div_le_div_iff₀ np x0]
    have k1 : q / (C - q) ≤ 0.52 := by rw [div_le_iff₀ Cq]; linarith
    have k2 : 0.875 / (1 - 0.875 * x) ≤ 1.01 := by rw [div_le_iff₀ d0]; linarith [hx.2]
    have k3 : 0 ≤ 0.875 / (1 - 0.875 * x) := div_nonneg (by norm_num) d0.le
    have k4 : (q / (C - q) - n0) * (0.875 / (1 - 0.875 * x)) ≤ 0.52 * 1.01 :=
      (mul_le_mul_of_nonneg_right (by linarith : q / (C - q) - n0 ≤ 0.52) k3).trans
        (mul_le_mul_of_nonneg_left k2 (by norm_num))
    refine (mul_le_mul_of_nonneg_right k4 x0.le).trans ?_
    exact mul_le_mul (by linarith) hx.2 x0.le (by linarith)
  choose! d hd d0 using der
  have m : AntitoneOn h (Icc W n) :=
    antitoneOn_of_hasDerivWithinAt_nonpos (f' := d) (convex_Icc _ _)
      (fun x hx => (hd x hx).continuousAt.continuousWithinAt)
      (fun x hx => (hd x (interior_subset hx)).hasDerivWithinAt) (fun x hx => d0 x (interior_subset hx))
  exact m (left_mem_Icc.2 Wn) (right_mem_Icc.2 Wn) Wn

/-- the price increases with `q` -/
lemma si_qinc {n n0 C H x y : ℝ} (n1 : 0.10 ≤ n) (n00 : 0 ≤ n0) (n01 : n0 ≤ 0.13) (C1 : 1.082 ≤ C)
    (C2 : C ≤ 1.13) (x0 : 0.3 ≤ x) (xy : x ≤ y) (y1 : y ≤ 0.43) :
    -(H + n0 * log (x / 0.40) + log (1 - x / C)) / n ≤ -(H + n0 * log (y / 0.40) + log (1 - y / C)) / n := by
  refine div_le_div_of_nonneg_right (neg_le_neg ?_) (by linarith)
  have Cp : 0 < C := by linarith
  have xp : 0 < x := by linarith
  have yp : 0 < y := by linarith
  have mx : 0 < 1 - x / C := by rw [sub_pos, div_lt_one Cp]; linarith
  have my : 0 < 1 - y / C := by rw [sub_pos, div_lt_one Cp]; linarith
  have := xp.ne'
  have := yp.ne'
  have := Cp.ne'
  have l1 : log (y / 0.40) - log (x / 0.40) = log (y / x) := by
    rw [← log_div (div_pos yp (by norm_num)).ne' (div_pos xp (by norm_num)).ne']; congr 1
    field_simp
    try ring
  have l2 : log (1 - x / C) - log (1 - y / C) = log ((C - x) / (C - y)) := by
    have := mx.ne'
    have := my.ne'
    rw [← log_div mx.ne' my.ne']; congr 1
    field_simp
    try ring
  have Cy : 0 < C - y := by linarith
  have h1 : log (y / x) ≤ y / x - 1 := log_le_sub_one_of_pos (div_pos yp xp)
  have h2 : 1 - ((C - x) / (C - y))⁻¹ ≤ log ((C - x) / (C - y)) :=
    one_sub_inv_le_log_of_pos (div_pos (by linarith) Cy)
  have e1 : y / x - 1 = (y - x) / x := by field_simp
  have e2 : 1 - ((C - x) / (C - y))⁻¹ = (y - x) / (C - x) := by
    have : C - x ≠ 0 := by have : 0 < C - x := by linarith
                           exact this.ne'
    rw [inv_div]; have : C - y ≠ 0 := Cy.ne'; field_simp; try ring
  have h3 : n0 * ((y - x) / x) ≤ (y - x) / (C - x) := by
    rw [← mul_div_assoc, div_le_div_iff₀ xp (by linarith)]
    have k : n0 * (C - x) ≤ x :=
      (mul_le_mul n01 (show C - x ≤ 1.13 - x by linarith) (by linarith) (by norm_num)).trans (by linarith)
    have := mul_le_mul_of_nonneg_right k (sub_nonneg.2 xy)
    linear_combination this
  have h4 := mul_le_mul_of_nonneg_left h1 n00
  rw [e1] at h4
  rw [e2] at h2
  have e3 : n0 * log (y / 0.40) - n0 * log (x / 0.40) = n0 * log (y / x) := by rw [← mul_sub, l1]
  linarith

/-- `log (1 - u) ≤ -m` from the third-order bound for `e^{-x}` -/
lemma si_um {x u0 m d : ℝ} (x0 : 0 ≤ x) (x1 : x ≤ 0.44) (d0 : 0 < d) (u4 : 0.411 * exp (-x) / d ≤ 0.4)
    (h : u0 * d ≤ 0.411 * (1 - x + x ^ 2 / 2 - x ^ 3 / 6 - x ^ 4 * 5 / 96))
    (hm : m ≤ log (1 - u0)⁻¹) : log (1 - 0.411 * exp (-x) / d) ≤ -m := by
  have e := Real.exp_bound (x := -x) (by rw [abs_neg, abs_of_nonneg x0]; linarith) (n := 4) (by norm_num)
  have s : ∑ i ∈ Finset.range 4, (-x) ^ i / (i.factorial : ℝ) = 1 - x + x ^ 2 / 2 - x ^ 3 / 6 := by
    simp [Finset.sum_range_succ, Nat.factorial]; try ring
  have t : |-x| ^ 4 * ((Nat.succ 4 : ℝ) / ((Nat.factorial 4 : ℝ) * (4:ℕ))) = x ^ 4 * 5 / 96 := by
    rw [abs_neg, abs_of_nonneg x0]; norm_num [Nat.factorial]; try ring
  rw [s, t] at e
  have e1 := (abs_le.1 e).1
  have u1 : u0 ≤ 0.411 * exp (-x) / d := by
    rw [le_div_iff₀ d0]; linarith
  rw [log_inv] at hm
  have := log_le_log (show 0 < 1 - 0.411 * exp (-x) / d by linarith) (sub_le_sub_left u1 1)
  linarith

lemma si_17 : 2.8678 ≤ log 17.6 ∧ log 17.6 ≤ 2.868 := by
  have e : log (17.6:ℝ) = 4 * log 2 + log (1.1 : ℝ) := by
    rw [show (4:ℝ) * log 2 = log (2 ^ 4) by rw [log_pow]; norm_num, ← log_mul (by norm_num) (by norm_num)]; norm_num
  have h1 : 0.095310 ≤ log (1.1 : ℝ) := si_llb (by norm_num) (by norm_num)
  have h2 : log (1.1 : ℝ) ≤ 0.095311 := si_lub (by norm_num) (by norm_num)
  have := log_two_gt_d9
  have := log_two_lt_d9
  constructor <;> linarith

/-- the last term of `si_cPA`, `si_cPB` at an end -/
lemma si_end_u {y u0 m x0 x1 : ℝ} (y6 : 6.6 ≤ y) (y1 : y ≤ 10) (h0 : x0 ≤ 2.8678 / y) (h1 : 2.868 / y ≤ x1)
    (x00 : 0 ≤ x0) (x14 : x1 ≤ 0.44)
    (h : u0 * (1 - 0.875 / y) ≤ 0.411 * (1 - x1 + x1 ^ 2 / 2 - x1 ^ 3 / 6 - x1 ^ 4 * 5 / 96))
    (hm : m ≤ log (1 - u0)⁻¹) : y * log (1 - 0.411 * exp (-(log 17.6 / y)) / (1 - 0.875 / y)) ≤ -(y * m) := by
  have y0 : 0 < y := by linarith
  have c := si_17
  set x := log 17.6 / y with hx
  have a0 : x0 ≤ x := h0.trans (div_le_div_of_nonneg_right c.1 y0.le)
  have a1 : x ≤ x1 := (div_le_div_of_nonneg_right c.2 y0.le).trans h1
  have xx : 0 ≤ x := x00.trans a0
  have d0 : 0 < 1 - 0.875 / y := by rw [sub_pos, div_lt_one y0]; linarith
  have u4 : 0.411 * exp (-x) / (1 - 0.875 / y) ≤ 0.4 := by
    obtain ⟨_, l7, e, _⟩ := si_l y6 y1
    have e' : 0.411 * exp (-x) / (1 - 0.875 / y)
        = 0.411 * exp (-(1 / y * log 8)) / (1 - 0.875 * (1 / y)) / (2.2:ℝ) ^ (1 / y) := by
      rw [hx]; linarith
    rw [e']
    have C1 : 1 ≤ (2.2:ℝ) ^ (1 / y) := one_le_rpow (by norm_num) (div_pos one_pos y0).le
    rw [div_le_iff₀ (by linarith)]
    linarith
  have hx1 : x ≤ 0.44 := a1.trans x14
  have k : 0.411 * (1 - x1 + x1 ^ 2 / 2 - x1 ^ 3 / 6 - x1 ^ 4 * 5 / 96)
      ≤ 0.411 * (1 - x + x ^ 2 / 2 - x ^ 3 / 6 - x ^ 4 * 5 / 96) := by
    refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
    have x10 : 0 ≤ x1 := xx.trans a1
    have s1 : x ^ 2 ≤ x1 ^ 2 := pow_le_pow_left₀ xx a1 2
    have c3 : x1 ^ 3 - x ^ 3 = (x1 - x) * (x1 ^ 2 + x1 * x + x ^ 2) := by ring
    have c4 : x1 ^ 4 - x ^ 4 = (x1 - x) * ((x1 + x) * (x1 ^ 2 + x ^ 2)) := by ring
    have c2 : x1 ^ 2 - x ^ 2 = (x1 - x) * (x1 + x) := by ring
    have m3 : 0 ≤ (x1 - x) * (x1 ^ 2 + x1 * x + x ^ 2) :=
      mul_nonneg (by linarith) (by have := mul_nonneg x10 xx; positivity)
    have m4 : 0 ≤ (x1 - x) * ((x1 + x) * (x1 ^ 2 + x ^ 2)) :=
      mul_nonneg (by linarith) (mul_nonneg (by linarith) (by positivity))
    have n2 := mul_le_mul_of_nonneg_left (show x1 + x ≤ 0.88 by linarith) (show 0 ≤ x1 - x by linarith)
    linarith
  have := si_um xx hx1 d0 u4 (h.trans k) hm
  have := mul_le_mul_of_nonneg_left this y0.le
  linarith

lemma si_kk : log (1 - 2.320 * 0.411) ≤ -3.06873 ∧ log (1 - 2.343 * 0.411) ≤ -3.29610 ∧
    -log (0.9 * (1.038 * 1.063 * 0.447) * 1.025) ≤ 0.78749 ∧ -log (0.9 * (1.038 * 1.063 * 0.463) * 1.025) ≤ 0.75232 ∧
    log 1.66 ≤ 0.50682 ∧ log 0.411 ≤ -0.88916 := by
  have h2 := log_two_gt_d9
  have h2' := log_two_lt_d9
  have s : ∀ (x y : ℝ) (k : ℕ), 0 < y → x = y⁻¹ / 2 ^ k → log x = -log y - k * log 2 := by
    intro x y k y0 e
    rw [e, log_div (inv_ne_zero y0.ne') (pow_ne_zero k two_ne_zero), log_inv, log_pow]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [s (1 - 2.320 * 0.411) (1 / (16 * (1 - 2.320 * 0.411))) 4 (by norm_num) (by norm_num)]
    have : 0.296143 ≤ log (1 / (16 * (1 - 2.320 * 0.411)) : ℝ) := si_llb (by norm_num) (by norm_num)
    push_cast; linarith
  · rw [s (1 - 2.343 * 0.411) (1 / (16 * (1 - 2.343 * 0.411))) 4 (by norm_num) (by norm_num)]
    have : 0.523517 ≤ log (1 / (16 * (1 - 2.343 * 0.411)) : ℝ) := si_llb (by norm_num) (by norm_num)
    push_cast; linarith
  · rw [s (0.9 * (1.038 * 1.063 * 0.447) * 1.025) (1 / (2 * (0.9 * (1.038 * 1.063 * 0.447) * 1.025))) 1
      (by norm_num) (by norm_num)]
    have : log (1 / (2 * (0.9 * (1.038 * 1.063 * 0.447) * 1.025)) : ℝ) ≤ 0.09434 :=
      si_lub (by norm_num) (by norm_num)
    push_cast; linarith
  · rw [s (0.9 * (1.038 * 1.063 * 0.463) * 1.025) (1 / (2 * (0.9 * (1.038 * 1.063 * 0.463) * 1.025))) 1
      (by norm_num) (by norm_num)]
    have : log (1 / (2 * (0.9 * (1.038 * 1.063 * 0.463) * 1.025)) : ℝ) ≤ 0.05917 :=
      si_lub (by norm_num) (by norm_num)
    push_cast; linarith
  · exact si_lub (by norm_num) (by norm_num)
  · rw [s 0.411 (1 / (2 * 0.411)) 1 (by norm_num) (by norm_num)]
    have : 0.196013 ≤ log (1 / (2 * 0.411) : ℝ) := si_llb (by norm_num) (by norm_num)
    push_cast; linarith

lemma si_logs : log 8 = 3 * log 2 ∧ log 32 = 5 * log 2 ∧ log 40 = 5 * log 2 + log 1.25 ∧
    log (80 / 3) = 4 * log 2 + log (5 / 3) ∧ log (20 / 3) = 2 * log 2 + log (5 / 3) := by
  have k : ∀ (x : ℝ) (k : ℕ) (y : ℝ), 0 < y → x = 2 ^ k * y → log x = k * log 2 + log y := by
    intro x k y y0 e
    rw [e, log_mul (pow_ne_zero k two_ne_zero) y0.ne', log_pow]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [k 8 3 1 one_pos (by norm_num), log_one]; norm_num
  · rw [k 32 5 1 one_pos (by norm_num), log_one]; norm_num
  · rw [k 40 5 1.25 (by norm_num) (by norm_num)]; norm_num
  · rw [k (80 / 3) 4 (5 / 3) (by norm_num) (by norm_num)]; norm_num
  · rw [k (20 / 3) 2 (5 / 3) (by norm_num) (by norm_num)]; norm_num

/-- the endpoint comparisons, band A -/
lemma si_endA : si_cPA 8 ≤ -0.02 ∧ si_cPA 10 ≤ -0.02 := by
  obtain ⟨k1, _, k3, _, k5, k6⟩ := si_kk
  obtain ⟨l8, l32, l40, _, _⟩ := si_logs
  have h2 := log_two_gt_d9
  have h2' := log_two_lt_d9
  constructor
  · have u := si_end_u (y := 8) (u0 := 0.3217) (m := 0.3881) (x0 := 0.358) (x1 := 0.3585) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (si_llb (by norm_num) (by norm_num))
    have i : -log (1 - 0.875 * (8:ℝ)⁻¹) ≤ 0.11584 := by
      rw [← log_inv]; exact si_lub (by norm_num) (by norm_num)
    unfold si_cPA
    rw [show (4:ℝ) * 8 = 32 by norm_num, l32, l8]
    linarith
  · have u := si_end_u (y := 10) (u0 := 0.3377) (m := 0.4120) (x0 := 0.286) (x1 := 0.2869) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (si_llb (by norm_num) (by norm_num))
    have i : -log (1 - 0.875 * (10:ℝ)⁻¹) ≤ 0.09158 := by
      rw [← log_inv]; exact si_lub (by norm_num) (by norm_num)
    have l125 : log (1.25:ℝ) ≤ 0.22315 := si_lub (by norm_num) (by norm_num)
    unfold si_cPA
    rw [show (4:ℝ) * 10 = 40 by norm_num, l40, l8]
    linarith

/-- the endpoint comparisons, band B -/
lemma si_endB : si_cPB (20 / 3) ≤ -0.02 ∧ si_cPB 8 ≤ -0.02 := by
  obtain ⟨_, k2, _, k4, _, _⟩ := si_kk
  obtain ⟨l8, l32, _, l80, l203⟩ := si_logs
  have h2 := log_two_gt_d9
  have h2' := log_two_lt_d9
  have L1 : log (1.78 * 1.005 * 0.40 / 0.13) ≤ 1.705540 := si_numB.2.1
  have L2 : log (0.411 / 0.40 : ℝ) ≤ 0.02714 := si_lub (by norm_num) (by norm_num)
  have l53 : log (5 / 3 : ℝ) ≤ 0.51083 := si_lub (by norm_num) (by norm_num)
  have l53' : 0.51082 ≤ log (5 / 3 : ℝ) := si_llb (by norm_num) (by norm_num)
  constructor
  · have u := si_end_u (y := 20 / 3) (u0 := 0.306) (m := 0.3652) (x0 := 0.43) (x1 := 0.4303) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (si_llb (by norm_num) (by norm_num))
    have i : -log (1 - 0.875 * (20 / 3 : ℝ)⁻¹) ≤ 0.14071 := by
      rw [← log_inv]; exact si_lub (by norm_num) (by norm_num)
    unfold si_cPB
    rw [show (4:ℝ) * (20 / 3) = 80 / 3 by norm_num, l80, l203, l8]
    linarith
  · have u := si_end_u (y := 8) (u0 := 0.3217) (m := 0.3881) (x0 := 0.358) (x1 := 0.3585) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (si_llb (by norm_num) (by norm_num))
    have i : -log (1 - 0.875 * (8:ℝ)⁻¹) ≤ 0.11584 := by
      rw [← log_inv]; exact si_lub (by norm_num) (by norm_num)
    unfold si_cPB
    rw [show (4:ℝ) * 8 = 32 by norm_num, l32, show log (8:ℝ) = 3 * log 2 from l8]
    linarith

lemma si_chordA {y : ℝ} (h : y ∈ Icc (8:ℝ) 10) : si_cPA y < 0 := by
  have c := si_chord2 (f := si_cPA) (l := 8) (r := 10) (k := 0.004) (M := -0.02) (by norm_num)
    (fun y hy => si_cvA hy) si_endA.1 si_endA.2 y h
  have : (y - 8) * (10 - y) ≤ 1 := by nlinarith only [sq_nonneg (y - 9)]
  linarith
lemma si_chordB {y : ℝ} (h : y ∈ Icc (20 / 3 : ℝ) 8) : si_cPB y < 0 := by
  have c := si_chord2 (f := si_cPB) (l := 20 / 3) (r := 8) (k := 0) (M := -0.02) (by norm_num)
    (fun y hy => si_cvB hy) si_endB.1 si_endB.2 y h
  linarith

/-- NEXT-CEILING (1) fails -/
lemma si_fail {n K c H n0 L : ℝ} (n1 : 0.10 ≤ n) (n2 : n ≤ 0.15) (hL : L * 0.411 < 1)
    (h : log n + n * log (4 / n) + log (1 - L * 0.411) - log 0.9
      - (K + c - (H + n0 * log (0.411 * exp (-(n * log 8)) / (1 - 0.875 * n) / 0.40)
          + log (1 - 0.411 * exp (-(n * log 8)) / (1 - 0.875 * n) / (2.2:ℝ) ^ n)) / n) < 0) :
    log 0.9 + (K + c - (H + n0 * log (0.411 * exp (-(n * log 8)) / (1 - 0.875 * n) / 0.40)
          + log (1 - 0.411 * exp (-(n * log 8)) / (1 - 0.875 * n) / (2.2:ℝ) ^ n)) / n)
      > log n + n * log (4 / n) + log (1 - L * 0.411) := by linarith

/-- `8^{-.15}` -/
lemma si_E8 : 0.732 ≤ exp (-(0.15 * log 8)) := by
  have l81 : log 8 ≤ 2.0795 := by
    have := si_logs.1
    have := log_two_lt_d9
    linarith
  have h1 : log (0.732:ℝ) ≤ -0.31194 := by
    refine si_lub' (by norm_num) ?_
    rw [show -(-0.31194 : ℝ) = 0.31194 by norm_num]
    exact si_llb (by norm_num) (by norm_num)
  rw [← exp_log (show (0:ℝ) < 0.732 by norm_num)]
  exact exp_le_exp.2 (by linarith)

/-- `P` at the first hit, from `W ≤ n` -/
lemma si_PsB {b n Ps W : ℝ} (b0 : 0 < b) (b13 : b ≤ 0.13) (bn : b < n) (n1 : 0.10 ≤ n) (n2 : n ≤ 0.15)
    (Ps0 : 0 < Ps) (W0 : 0 < W) (Pw : Ps * (2 * Ps) ^ (b / (1 - b)) ≤ W) (ws : W ≤ n) :
    log Ps ≤ (1 - b) * log W - b * log 2 ∧ Ps ≤ 1.199 * n := by
  have np : 0 < n := by linarith
  have m0 : 0 < 1 - b := by linarith
  have PW : log Ps ≤ (1 - b) * log W - b * log 2 := by
    have h := log_le_log (mul_pos Ps0 (rpow_pos_of_pos (by linarith) _)) Pw
    rw [log_mul Ps0.ne' (rpow_pos_of_pos (by linarith) _).ne', log_rpow (by linarith),
      log_mul two_ne_zero Ps0.ne'] at h
    have h2 := mul_le_mul_of_nonneg_left h m0.le
    have e1 : (1 - b) * (b / (1 - b)) = b := by rw [mul_div_cancel₀ _ m0.ne']
    have e2 : (1 - b) * (log Ps + b / (1 - b) * (log 2 + log Ps)) = log Ps + b * log 2 := by
      have : (1 - b) * (log Ps + b / (1 - b) * (log 2 + log Ps))
          = (1 - b) * log Ps + ((1 - b) * (b / (1 - b))) * (log 2 + log Ps) := by ring
      rw [this, e1]; ring
    linarith
  refine ⟨PW, ?_⟩
  have h1 : log Ps ≤ log n - b * log (2 * n) := by
    have := mul_le_mul_of_nonneg_left (log_le_log W0 ws) m0.le
    rw [log_mul two_ne_zero np.ne']
    linarith
  have n2p : 0 < 2 * n := by linarith
  have lg : 0 ≤ -log (2 * n) := neg_nonneg.2 (log_nonpos n2p.le (by linarith))
  have t : -log (2 * n) ≤ 1.3472 + 0.13 / n - 1 := by
    have h := log_le_sub_one_of_pos (show 0 < 0.13 / n from div_pos (by norm_num) np)
    have e1 : -log (2 * n) = -log 0.26 + log (0.13 / n) := by
      rw [log_div (by norm_num) np.ne', log_mul two_ne_zero np.ne',
        show (0.26:ℝ) = 2 * 0.13 by norm_num, log_mul two_ne_zero (by norm_num)]; ring
    have h3 : -log (0.26:ℝ) ≤ 1.3472 := by
      have e2 : log (0.26:ℝ) = log 1.04 - 2 * log 2 := by
        rw [show (2:ℝ) * log 2 = log (2 ^ 2) by rw [log_pow]; norm_num,
          ← log_div (by norm_num) (by norm_num)]; norm_num
      have : 0.0392 ≤ log (1.04:ℝ) := si_llb (by norm_num) (by norm_num)
      have := log_two_lt_d9
      linarith
    linarith
  have h2 : b * -log (2 * n) ≤ 0.1752 := by
    rcases le_or_gt n 0.13 with c1 | c1
    · refine (mul_le_mul_of_nonneg_right bn.le lg).trans ((mul_le_mul_of_nonneg_left t np.le).trans ?_)
      have : n * (1.3472 + 0.13 / n - 1) = 0.3472 * n + 0.13 := by
        have := np.ne'
        field_simp
        try ring
      linarith
    · have t' : -log (2 * n) ≤ 1.3472 := by
        have : 0.13 / n ≤ 1 := by rw [div_le_one np]; linarith
        linarith
      have := mul_le_mul b13 t' lg (by norm_num : (0:ℝ) ≤ 0.13)
      linarith
  have h3 : log Ps ≤ log (1.199 * n) := by
    rw [log_mul (by norm_num) np.ne']
    have : 0.1753 ≤ log (1.199:ℝ) := si_llb (by norm_num) (by norm_num)
    linarith
  exact (log_le_log_iff Ps0 (mul_pos (by norm_num) np)).1 h3

/-- `w ≥ .858 n` when `P > 1.08 n` -/
lemma si_Wl {b n Ps W : ℝ} (b0 : 0 < b) (b13 : b ≤ 0.13) (n1 : 0.10 ≤ n) (n2 : n ≤ 0.15) (Ps0 : 0 < Ps)
    (Ps18 : Ps < 0.18) (c1 : 1.08 * n < Ps) (Pw : Ps * (2 * Ps) ^ (b / (1 - b)) ≤ W) : 0.858 * n ≤ W := by
  have m0 : 0 < 1 - b := by linarith
  have e0 : 0 ≤ b / (1 - b) := div_nonneg b0.le m0.le
  have e1 : b / (1 - b) ≤ 0.1495 := by rw [div_le_iff₀ m0]; linarith
  have n216 : 0 < 2.16 * n := by linarith
  have h2 : (2.16 * n) ^ (0.1495:ℝ) ≤ (2 * Ps) ^ (b / (1 - b)) := by
    refine (rpow_le_rpow_of_exponent_ge n216 (by linarith) e1).trans ?_
    exact rpow_le_rpow n216.le (by linarith) e0
  have h3 : 0.79445 ≤ (2.16 * n) ^ (0.1495:ℝ) := by
    refine le_trans ?_ (rpow_le_rpow (by norm_num) (show 0.216 ≤ 2.16 * n by linarith) (by norm_num))
    rw [rpow_def_of_pos (by norm_num), ← exp_log (show (0:ℝ) < 0.79445 by norm_num)]
    refine exp_le_exp.2 ?_
    have l1 : log (0.79445:ℝ) ≤ -0.23010 := by
      refine si_lub' (by norm_num) ?_
      rw [show -(-0.23010 : ℝ) = 0.23010 by norm_num]
      exact si_llb (by norm_num) (by norm_num)
    have l2 : -1.53248 ≤ log (0.216:ℝ) := by
      have e2 : log (0.216:ℝ) = log 1.728 - 3 * log 2 := by
        rw [show (3:ℝ) * log 2 = log (2 ^ 3) by rw [log_pow]; norm_num,
          ← log_div (by norm_num) (by norm_num)]; norm_num
      have : 0.546964 ≤ log (1.728:ℝ) := si_llb (by norm_num) (by norm_num)
      have := log_two_lt_d9
      linarith
    linarith
  have h4 := mul_le_mul c1.le (h3.trans h2) (by norm_num) Ps0.le
  linarith

/-- the convexity step on `y = e^{-(s-x)}` at `w = .858 n` -/
lemma si_q337 {n y : ℝ} (n1 : 0.10 ≤ n) (n2 : n ≤ 0.15) (y8 : 1 / 8 ≤ y) (y1 : y ≤ 1) :
    0.337 * (1 - (1 - y) * (0.858 * n)) ≤ 0.411 * exp (n * log y) := by
  set w0 := 0.858 * n with hw0
  have w00 : 0 ≤ w0 := by rw [hw0]; linarith
  have yp : 0 < y := lt_of_lt_of_le (by norm_num) y8
  have den : ∀ z, 0 < z → 0 < 1 - (1 - z) * w0 := by
    intro z z0
    have : (1 - z) * w0 ≤ 1 * w0 := mul_le_mul_of_nonneg_right (by linarith) w00
    linarith
  set g : ℝ → ℝ := fun z => n * log z - log (1 - (1 - z) * w0) with hg
  have dg : ∀ z, 0 < z → HasDerivAt g (n * z⁻¹ - w0 / (1 - (1 - z) * w0)) z := by
    intro z z0
    have h1 := (((hasDerivAt_id z).const_sub 1).mul_const w0).const_sub 1
    refine (((hasDerivAt_log z0.ne').const_mul n).sub (h1.log (den z z0).ne')).congr_deriv ?_
    simp only [id_eq]; ring
  have mg : MonotoneOn g (Icc (1 / 8) 1) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (f' := fun z => n * z⁻¹ - w0 / (1 - (1 - z) * w0))
      (convex_Icc _ _) (fun z hz => (dg z (by linarith [hz.1])).continuousAt.continuousWithinAt)
      (fun z hz => (dg z (by have := (interior_subset hz).1; linarith)).hasDerivWithinAt) (fun z hz => ?_)
    have hz' := interior_subset hz
    have z0 : 0 < z := by linarith [hz'.1]
    have d := den z z0
    rw [sub_nonneg, ← div_eq_mul_inv, div_le_div_iff₀ d z0]
    have h1 : w0 * z ≤ w0 * 1 := mul_le_mul_of_nonneg_left hz'.2 w00
    have h2 : w0 ≤ n := by rw [hw0]; linarith
    have h3 : w0 * z * (1 - n) ≤ w0 * (1 - n) := mul_le_mul_of_nonneg_right (by linarith) (by linarith)
    nlinarith only [h2, h3]
  have gm := mg (left_mem_Icc.2 (by norm_num)) ⟨y8, y1⟩ y8
  have g8 : g (1 / 8) = -(n * log 8) - log (1 - 0.875 * w0) := by
    simp only [hg]
    rw [one_div, log_inv]
    congr 1
    · ring
    · congr 1; ring
  have l80 : 2.0794 ≤ log 8 := by
    have := si_logs.1
    have := log_two_gt_d9
    linarith
  have base : 0.337 * (1 - 0.875 * w0) ≤ 0.411 * exp (-(n * log 8)) := by
    have h1 : exp (-(0.15 * log 8)) * (1 + (0.15 - n) * log 8) ≤ exp (-(n * log 8)) := by
      have e2 : -(n * log 8) = -(0.15 * log 8) + (0.15 - n) * log 8 := by ring
      rw [e2, exp_add]
      refine mul_le_mul_of_nonneg_left ?_ (exp_pos _).le
      rw [add_comm]; exact add_one_le_exp _
    have h2 : (0.15 - n) * 2.0794 ≤ (0.15 - n) * log 8 := mul_le_mul_of_nonneg_left l80 (by linarith)
    have h3 := mul_le_mul si_E8 (show 1 + (0.15 - n) * 2.0794 ≤ 1 + (0.15 - n) * log 8 by linarith)
      (by linarith) (exp_pos _).le
    rw [hw0]; linarith
  have dw : 0 < 1 - 0.875 * w0 := by rw [hw0]; linarith
  have h1 : exp (g (1 / 8)) ≤ exp (g y) := exp_le_exp.2 gm
  have e3 : exp (g (1 / 8)) = exp (-(n * log 8)) / (1 - 0.875 * w0) := by rw [g8, exp_sub, exp_log dw]
  have e4 : exp (g y) = exp (n * log y) / (1 - (1 - y) * w0) := by
    simp only [hg]; rw [exp_sub, exp_log (den y yp)]
  rw [e3, e4, div_le_div_iff₀ dw (den y yp)] at h1
  have h2 := mul_le_mul_of_nonneg_right base (den y yp).le
  have h3 : 0.337 * (1 - (1 - y) * w0) * (1 - 0.875 * w0)
      ≤ 0.411 * exp (n * log y) * (1 - 0.875 * w0) := by linarith
  exact le_of_mul_le_mul_right h3 dw

set_option maxHeartbeats 400000 in
/-- the first-hit inequality, for either band -/
lemma si_hit {a b t₁ s L K c H n0 : ℝ} {φ : ℝ → ℝ} (hb : 0 < b) (hab : b < a) (hs : a + b < 1) (p : Pr a b φ)
    (n1 : 0.10 ≤ 1 - a) (n2 : 1 - a ≤ 0.15) (bn : b < 1 - a) (b13 : b ≤ 0.13)
    (hP : Pp a b (dens φ) t₁ = 0.72 * (1 - a)) (hq : Qp a b (dens φ) t₁ < 0.16) (ts : t₁ ≤ s)
    (qs : Qp a b (dens φ) s = 0.411) (qr : ∀ r ∈ Icc t₁ s, Qp a b (dens φ) r ≤ 0.411)
    (ws : sl b (dens φ) s ≤ 1 - a) (hL : ps_Lc (1 - a) L) (L1 : L * 0.411 < 1)
    (n00 : 0 ≤ n0) (n01 : n0 ≤ 0.13)
    (price : ∀ t₁' x, Visit a b φ (0.72 * (1 - a)) t₁' x → 0.3 ≤ Qp a b (dens φ) x → Qp a b (dens φ) x ≤ 0.411 →
      K + c - (H + n0 * log (Qp a b (dens φ) x / 0.40) + log (1 - Qp a b (dens φ) x / (2.2:ℝ) ^ (1 - a))) / (1 - a)
        ≤ log (ps_Z a b (dens φ) x) ∧ 0 < ps_Z a b (dens φ) x)
    (fail : log 0.9 + (K + c - (H + n0 * log (0.411 * exp (-((1 - a) * log 8)) / (1 - 0.875 * (1 - a)) / 0.40)
          + log (1 - 0.411 * exp (-((1 - a) * log 8)) / (1 - 0.875 * (1 - a)) / (2.2:ℝ) ^ (1 - a))) / (1 - a))
      > log (1 - a) + (1 - a) * log (4 / (1 - a)) + log (1 - L * 0.411)) : False := by
  set n := 1 - a with hn
  have np : 0 < n := by linarith
  have a0 : 0 < a := hb.trans hab
  have Hs := adm hb hab hs p s
  set Ps := Pp a b (dens φ) s with hPs
  set W := sl b (dens φ) s with hW
  have Ps0 : 0 < Ps := Hs.P0
  have W0 : 0 < W := Hs.w0
  obtain ⟨PW, PsN⟩ := si_PsB (n := n) (Ps := Ps) (W := W) hb b13 bn n1 n2 Ps0 W0 Hs.Pw ws
  have Ps18 : Ps < 0.18 := by linarith
  -- the preceding log interval of length log 8
  have L8 : log 8 = 3 * log 2 := si_logs.1
  have l80 : 2.0794 ≤ log 8 := by have := log_two_gt_d9; linarith
  have e8 : exp (-log 8) = 1 / 8 := by rw [exp_neg, exp_log (by norm_num), one_div]
  set x8 := s - log 8 with hx8
  have x8s : x8 ≤ s := by rw [hx8]; linarith
  have En : 0.732 ≤ exp (-(n * log 8)) := si_E8.trans (exp_le_exp.2 (neg_le_neg
    (mul_le_mul_of_nonneg_right n2 (by linarith))))
  have back : ∀ x ∈ Icc x8 s, ∀ w0, 0 ≤ w0 → w0 ≤ W →
      0.411 * exp (-(n * (s - x))) / (1 - (1 - exp (-(s - x))) * w0) ≤ Qp a b (dens φ) x := by
    intro x hx w0 w00 w0W
    have h := ps_qback hb hab hs p s (L := s - x) (W := w0) (by linarith [hx.2]) w00 w0W
    rw [qs, sub_sub_cancel] at h
    exact h
  have q3 : ∀ x ∈ Icc x8 s, 0.3008 ≤ Qp a b (dens φ) x := by
    intro x hx
    have h := back x hx 0 le_rfl W0.le
    rw [mul_zero, sub_zero, div_one] at h
    refine le_trans ?_ h
    have h1 : exp (-(n * log 8)) ≤ exp (-(n * (s - x))) := exp_le_exp.2 (neg_le_neg
      (mul_le_mul_of_nonneg_left (by rw [hx8] at hx; linarith [hx.1]) np.le))
    linarith
  have t8 : t₁ ≤ x8 := by
    by_contra c1
    have := q3 t₁ ⟨(not_le.1 c1).le, ts⟩
    linarith
  have q4 : ∀ x ∈ Icc x8 s, Qp a b (dens φ) x ≤ 0.411 := fun x hx => qr x ⟨t8.trans hx.1, hx.2⟩
  -- P(s/8) < p
  have P8 : Pp a b (dens φ) x8 < 0.72 * n := by
    have P80 : 0 < Pp a b (dens φ) x8 := (adm hb hab hs p x8).P0
    have go : ∀ q1 r, 0.3008 ≤ q1 → (∀ x ∈ Icc x8 s, q1 ≤ Qp a b (dens φ) x) → 0 ≤ r →
        r ≤ 0.783 * q1 / (1.016 - q1) - b → log (Pp a b (dens φ) x8) ≤ log Ps - r * log 8 := by
      intro q1 r hq1 hx r0 hr
      have h := si_back hb hab hs p x8s r0 Ps18 (fun y hy P18 => by
        have := si_rate hb hab hs p n1 n2 b13 y P18 hq1 (hx y hy) (q4 y hy)
        linarith)
      rw [show s - x8 = log 8 by rw [hx8]; ring] at h
      exact h
    have fin : ∀ A r : ℝ, 0 < A → Ps ≤ A * n → log A - r * log 8 < log 0.72 →
        log (Pp a b (dens φ) x8) ≤ log Ps - r * log 8 → Pp a b (dens φ) x8 < 0.72 * n := by
      intro A r A0 h1 h2 h3
      have h4 := log_le_log Ps0 h1
      rw [log_mul A0.ne' np.ne'] at h4
      refine (log_lt_log_iff P80 (mul_pos (by norm_num) np)).1 ?_
      rw [log_mul (by norm_num) np.ne']
      linarith
    rcases le_or_gt Ps (1.08 * n) with c1 | c1
    · refine fin 1.08 0.199 (by norm_num) c1 ?_ (go 0.3008 0.199 le_rfl q3 (by norm_num) ?_)
      · have h1 : log (1.08:ℝ) ≤ 0.07697 := si_lub (by norm_num) (by norm_num)
        have h2 : -0.32851 ≤ log (0.72:ℝ) := by
          refine si_llb' (by norm_num) ?_
          rw [show -(-0.32851 : ℝ) = 0.32851 by norm_num]
          exact si_lub (by norm_num) (by norm_num)
        linarith
      · have : 0.329 ≤ 0.783 * 0.3008 / (1.016 - 0.3008 : ℝ) := by norm_num
        linarith
    · have Wl : 0.858 * n ≤ W := si_Wl hb b13 n1 n2 Ps0 Ps18 c1 Hs.Pw
      have q337 : ∀ x ∈ Icc x8 s, 0.337 ≤ Qp a b (dens φ) x := by
        intro x hx
        have w00 : 0 ≤ 0.858 * n := by linarith
        refine le_trans ?_ (back x hx (0.858 * n) w00 Wl)
        have y8 : 1 / 8 ≤ exp (-(s - x)) := by
          rw [← e8]
          exact exp_le_exp.2 (by rw [hx8] at hx; linarith [hx.1])
        have y1 : exp (-(s - x)) ≤ 1 := by rw [exp_le_one_iff]; linarith [hx.2]
        have h := si_q337 n1 n2 y8 y1
        rw [log_exp] at h
        have yn : exp (-(n * (s - x))) = exp (n * -(s - x)) := by congr 1; ring
        have dd : 0 < 1 - (1 - exp (-(s - x))) * (0.858 * n) := by
          have : (1 - exp (-(s - x))) * (0.858 * n) ≤ 1 * (0.858 * n) :=
            mul_le_mul_of_nonneg_right (by linarith [exp_pos (-(s - x))]) w00
          linarith
        rw [le_div_iff₀ dd, yn]
        exact h
      refine fin 1.199 0.258 (by norm_num) PsN ?_ (go 0.337 0.258 (by norm_num) q337 (by norm_num) ?_)
      · have h1 : log (1.199:ℝ) ≤ 0.18150 := si_lub (by norm_num) (by norm_num)
        have h2 : -0.32851 ≤ log (0.72:ℝ) := by
          refine si_llb' (by norm_num) ?_
          rw [show -(-0.32851 : ℝ) = 0.32851 by norm_num]
          exact si_lub (by norm_num) (by norm_num)
        linarith
      · have : 0.3882 ≤ 0.783 * 0.337 / (1.016 - 0.337 : ℝ) := by norm_num
        linarith
  -- the price on the visit containing s/8, then EARLIER-SCALE
  obtain ⟨t₁', _, v⟩ := ps_visit (L := 0.72 * n) hb hab hs p t8 (le_of_eq hP.symm) P8
  have q8u := q4 x8 ⟨le_rfl, x8s⟩
  have q8l := q3 x8 ⟨le_rfl, x8s⟩
  obtain ⟨pr, Z0⟩ := price t₁' x8 v (by linarith) q8u
  have H8 := adm hb hab hs p x8
  have early := ps_earlier hb hab hs p hL s
  rw [← hx8, qs, ← hPs] at early
  have Zle : ps_Z a b (dens φ) x8 ≤ Pp a b (dens φ) x8 * sl a (dens φ) x8 := by
    have q6 : Qp a b (dens φ) x8 ≤ 0.43 := by linarith
    have C1 : 1.082 ≤ (2.2:ℝ) ^ (1 - a) := by
      refine le_trans ?_ (rpow_le_rpow_of_exponent_le (x := 2.2) (by norm_num) n1)
      exact si_root (p := 1) (q := 10) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have T0 : 0 ≤ ps_Tq a (Qp a b (dens φ) x8) := div_nonneg H8.Q0.le (by linarith)
    unfold ps_Z
    refine mul_le_mul_of_nonneg_left ?_ H8.P0.le
    have := mul_nonneg (mul_nonneg (show 0 ≤ 1.35 + 0.60 * ps_Tq a (Qp a b (dens φ) x8) by linarith) T0)
      (H8.w0.le)
    linarith
  -- numbers
  have Cp : 1.082 ≤ (2.2:ℝ) ^ n := by
    refine le_trans ?_ (rpow_le_rpow_of_exponent_le (x := 2.2) (by norm_num) n1)
    exact si_root (p := 1) (q := 10) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have Cu : (2.2:ℝ) ^ n ≤ 1.13 := by
    refine (rpow_le_rpow_of_exponent_le (x := 2.2) (by norm_num) n2).trans ?_
    have l1 : log (2.2:ℝ) ≤ 0.78846 := by
      have e1 : log (2.2:ℝ) = log 2 + log 1.1 := by
        rw [← log_mul (by norm_num) (by norm_num)]; norm_num
      have : log (1.1:ℝ) ≤ 0.095311 := si_lub (by norm_num) (by norm_num)
      have := log_two_lt_d9
      linarith
    have l2 : (0.1222:ℝ) ≤ log 1.13 := si_llb (by norm_num) (by norm_num)
    rw [rpow_def_of_pos (by norm_num), ← exp_log (show (0:ℝ) < 1.13 by norm_num)]
    exact exp_le_exp.2 (by linarith)
  set E := exp (-(n * log 8)) with hE
  have E1 : E ≤ 0.8123 := by
    have h1 : E ≤ exp (-(0.10 * log 8)) := exp_le_exp.2 (neg_le_neg (mul_le_mul_of_nonneg_right n1 (by linarith)))
    refine h1.trans ?_
    rw [← exp_log (show (0:ℝ) < 0.8123 by norm_num)]
    refine exp_le_exp.2 ?_
    have l1 : -0.20792 ≤ log (0.8123:ℝ) := by
      refine si_llb' (by norm_num) ?_
      rw [show -(-0.20792 : ℝ) = 0.20792 by norm_num]
      exact si_lub (by norm_num) (by norm_num)
    linarith
  set c0 := 0.411 * E with hc0
  have c03 : 0.3 ≤ c0 := by rw [hc0]; linarith
  have cl : c0 / (1 - 0.875 * n) ≤ 0.37 := by
    have y6 : 6.6 ≤ 1 / n := by rw [le_div_iff₀ np]; linarith
    have y1 : 1 / n ≤ 10 := by rw [div_le_iff₀ np]; linarith
    have h := (si_l y6 y1).2.1
    rwa [one_div_one_div] at h
  have qW : c0 / (1 - 0.875 * W) ≤ Qp a b (dens φ) x8 := by
    have h := back x8 ⟨le_rfl, x8s⟩ W W0.le le_rfl
    rw [show s - x8 = log 8 by rw [hx8]; ring, e8] at h
    rw [hc0, hE]
    refine le_trans (le_of_eq ?_) h
    congr 1; ring
  have dW : 0 < 1 - 0.875 * W := by linarith
  have dn : 0 < 1 - 0.875 * n := by linarith
  have qW3 : 0.3 ≤ c0 / (1 - 0.875 * W) := by
    rw [le_div_iff₀ dW]; linarith
  have qWn : c0 / (1 - 0.875 * W) ≤ c0 / (1 - 0.875 * n) :=
    div_le_div_of_nonneg_left (by linarith) dn (by linarith)
  have inc := si_qinc (H := H) n1 n00 n01 Cp Cu qW3 qW (show Qp a b (dens φ) x8 ≤ 0.43 by linarith)
  have rat := si_ratio (H := H) (C := (2.2:ℝ) ^ n) n1 n2 hb.le b13 n00 Cp W0 ws c03 cl
  have PZ : log (ps_Z a b (dens φ) x8) ≤ log (Pp a b (dens φ) x8 * sl a (dens φ) x8) := log_le_log Z0 Zle
  have Pu0 : 0 < Pp a b (dens φ) x8 * sl a (dens φ) x8 := Z0.trans_le Zle
  have lL : 0 < 1 - L * 0.411 := by linarith
  have E2 := log_le_log (mul_pos (mul_pos (by norm_num) (exp_pos _)) Pu0) early
  rw [log_mul (mul_pos (by norm_num : (0:ℝ) < 0.9) (exp_pos _)).ne' Pu0.ne', log_mul (by norm_num) (exp_pos _).ne',
    log_exp, log_mul Ps0.ne' lL.ne'] at E2
  have fin : b * log (4 / n) ≤ n * log (4 / n) :=
    mul_le_mul_of_nonneg_right bn.le (log_nonneg (by rw [le_div_iff₀ np]; linarith))
  have e4 : log (4 / n) = 2 * log 2 - log n := by
    rw [log_div (by norm_num) np.ne', show (4:ℝ) = 2 ^ 2 by norm_num, log_pow]; norm_num
  have e5 : b * log (4 / n) = b * log 8 - b * log 2 - b * log n := by rw [e4, L8]; ring
  try rw [← hc0] at fail
  exact absurd fail (not_lt.2 (by linear_combination rat + inc + pr + PZ + E2 + PW + fin - e5))

set_option maxHeartbeats 400000 in
theorem si_ceiling_pf {a b t₁ t : ℝ} {φ : ℝ → ℝ} (hb : 0 < b) (hab : b < a) (hs : a + b < 1) (p : Pr a b φ)
    (n0 : 0.10 ≤ 1 - a) (n1 : 1 - a ≤ 0.15) (bn : b < 1 - a) (b13 : b ≤ 0.13)
    (hP : Pp a b (dens φ) t₁ = 0.72 * (1 - a)) (hq : Qp a b (dens φ) t₁ < 0.16) (h : t₁ ≤ t) :
    Qp a b (dens φ) t < 0.411 := by
  by_contra c
  push Not at c
  have cq : Continuous (Qp a b (dens φ)) :=
    continuous_iff_continuousAt.2 fun y => (PQ_deriv hb hab hs p y).2.1.continuousAt
  obtain ⟨s, hs1, qs, qr⟩ := ps_first cq h (M := 0.411) (by linarith) c
  have ts : t₁ < s := lt_of_le_of_ne hs1.1 (fun e => by rw [e, qs] at hq; norm_num at hq)
  have Hs := adm hb hab hs p s
  -- at the first hit q increases
  have ws : sl b (dens φ) s ≤ 1 - a := by
    have d := (PQ_deriv hb hab hs p s).2.1
    have d0 : 0 ≤ Qp a b (dens φ) s * (1 - a - sl b (dens φ) s) := by
      have lim := (hasDerivAt_iff_tendsto_slope.1 d).mono_left
        (nhdsWithin_mono s (show Set.Iio s ⊆ {s}ᶜ from fun x hx => ne_of_lt hx))
      refine ge_of_tendsto lim ?_
      filter_upwards [Ioo_mem_nhdsLT ts] with x hx
      rw [slope_def_field]
      have := qr x ⟨hx.1.le, hx.2.le⟩
      exact div_nonneg_of_nonpos (by linarith) (by linarith [hx.2])
    rw [qs] at d0
    linarith
  have np : 0 < 1 - a := by linarith
  set n := 1 - a with hn
  have y6 : 6.6 ≤ 1 / n := by rw [le_div_iff₀ np]; linarith
  have y1 : 1 / n ≤ 10 := by rw [div_le_iff₀ np]; linarith
  have yl := si_l y6 y1
  rw [one_div_one_div] at yl
  obtain ⟨lp, l37, eu, mu⟩ := yl
  have C1 : 1.082 ≤ (2.2:ℝ) ^ n := by
    refine le_trans ?_ (rpow_le_rpow_of_exponent_le (x := 2.2) (by norm_num) n0)
    exact si_root (p := 1) (q := 10) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have G : ∀ q, 0.3008 ≤ q → q ≤ 0.411 → log 1.025 ≤ ps_G (max 0.18 q) := by
    intro q h1 h2
    rw [max_eq_right (by linarith)]
    refine le_trans ?_ (si_G1 (q := q) (by linarith) (by linarith))
    have : log (1.025:ℝ) ≤ 0.0247 := si_lub (by norm_num) (by norm_num)
    linarith
  set E := exp (-(n * log 8)) with hE
  have den : 0 < 1 - 0.875 * n := by linarith
  have eq0 : log (0.411 * E / (1 - 0.875 * n) / 0.40)
      = log 0.411 - log 0.40 - n * log 8 - log (1 - 0.875 * n) := by
    rw [log_div (div_pos (mul_pos (by norm_num) (exp_pos _)) den).ne' (by norm_num),
      log_div (mul_pos (by norm_num) (exp_pos _)).ne' den.ne', log_mul (by norm_num) (exp_pos _).ne', log_exp]
    ring
  have eq1 : log (1.66:ℝ) = log 0.664 - log 0.40 := by
    rw [← log_div (by norm_num) (by norm_num)]; norm_num
  have yy : (1 / n)⁻¹ = n := by rw [one_div, inv_inv]
  have e4y : 4 * (1 / n) = 4 / n := by ring
  have ry : 0.875 * (1 / n)⁻¹ = 0.875 * n := by rw [yy]
  have K9 : ∀ S : ℝ, 0 < S → log (0.9 * S * 1.025) = log 0.9 + log S + log 1.025 := by
    intro S S0
    rw [log_mul (mul_pos (by norm_num) S0).ne' (by norm_num), log_mul (by norm_num) S0.ne']
  rcases le_or_gt n 0.125 with band | band
  · have hf := si_chordA (y := 1 / n) ⟨by rw [le_div_iff₀ np]; linarith, by rw [div_le_iff₀ np]; linarith⟩
    unfold si_cPA at hf
    rw [eu, e4y, yy, K9 _ (by norm_num)] at hf
    refine si_hit (L := 2.320) (K := log (1.038 * 1.063 * 0.447) + log 1.025) (c := 0.045 + 0.0034 / n)
      (H := si_HA n) (n0 := n) hb hab hs p n0 n1 bn b13 hP hq ts.le qs qr ws (Or.inr (Or.inl ⟨by linarith, n1, by norm_num, by norm_num⟩))
      (by norm_num) np.le (by linarith) (fun t₁' x v q3 q4 => ?_) ?_
    · rw [← hn]
      have pr : si_LA n (Qp a b (dens φ) x) ≤ ps_Z a b (dens φ) x := si_priceA_pf hb hab hs p n0 band bn v
      have L0 := si_LA_pos n (Qp a b (dens φ) x)
      refine ⟨?_, L0.trans_le pr⟩
      refine le_trans ?_ (log_le_log L0 pr)
      rw [si_logLA np (by linarith), max_eq_right (show (0.25:ℝ) ≤ Qp a b (dens φ) x by linarith), si_HA]
      have Gx : log 1.025 ≤ ps_G (max 0.18 (Qp a b (dens φ) x)) := by
        rcases le_or_gt 0.3008 (Qp a b (dens φ) x) with c1 | c1
        · exact G _ c1 q4
        · rw [max_eq_right (by linarith)]
          refine le_trans ?_ (si_G1 (q := Qp a b (dens φ) x) (by linarith) (by linarith))
          have : log (1.025:ℝ) ≤ 0.0247 := si_lub (by norm_num) (by norm_num)
          linarith
      refine le_trans (le_of_eq (show _ = log (1.038 * 1.063 * 0.447) + log 1.025
        - (0.5479 + log (1 - Qp a b (dens φ) x / (2.2:ℝ) ^ n)) / n - 1.024 - log (0.664 / n)
        - log (Qp a b (dens φ) x / 0.40) from ?_)) (by linarith)
      have := np.ne'
      field_simp
      try ring
    · rw [← hn, ← hE, eq0, si_HA, log_div (by norm_num : (0.664:ℝ) ≠ 0) np.ne']
      refine lt_of_sub_neg ?_
      refine lt_of_le_of_lt (le_of_eq ?_) hf
      rw [eq1]
      have := np.ne'
      field_simp
      try ring
  · have hf := si_chordB (y := 1 / n) ⟨by rw [le_div_iff₀ np]; linarith, by rw [div_le_iff₀ np]; linarith⟩
    unfold si_cPB at hf
    rw [eu, e4y, yy, K9 _ (by norm_num), log_div (by norm_num : (0.411:ℝ) ≠ 0) (by norm_num),
      log_div (one_ne_zero) np.ne', log_one] at hf
    refine si_hit (L := 2.343) (K := log (1.038 * 1.063 * 0.463) + log 1.025)
      (c := (0.00754 + 0.0055 + 0.04 * (n - 0.125)) / n) (H := si_HB n) (n0 := 0.13) hb hab hs p n0 n1 bn b13 hP hq
      ts.le qs qr ws (Or.inr (Or.inr ⟨band.le, n1, by norm_num, by norm_num⟩)) (by norm_num) (by norm_num) le_rfl
      (fun t₁' x v q3 q4 => ?_) ?_
    · rw [← hn]
      have pr : si_LB n (Qp a b (dens φ) x) ≤ ps_Z a b (dens φ) x := si_priceB_pf hb hab hs p band.le n1 bn b13 v
      have L0 := si_LB_pos n (Qp a b (dens φ) x)
      refine ⟨?_, L0.trans_le pr⟩
      refine le_trans ?_ (log_le_log L0 pr)
      rw [si_logLB np (by linarith), max_eq_right (show (0.25:ℝ) ≤ Qp a b (dens φ) x by linarith), si_HB]
      have Gx : log 1.025 ≤ ps_G (max 0.18 (Qp a b (dens φ) x)) := by
        rcases le_or_gt 0.3008 (Qp a b (dens φ) x) with c1 | c1
        · exact G _ c1 q4
        · rw [max_eq_right (by linarith)]
          refine le_trans ?_ (si_G1 (q := Qp a b (dens φ) x) (by linarith) (by linarith))
          have : log (1.025:ℝ) ≤ 0.0247 := si_lub (by norm_num) (by norm_num)
          linarith
      refine le_trans (le_of_eq (show _ = log (1.038 * 1.063 * 0.463) + log 1.025
        - (0.6127 - 0.00804 + 0.13 * log (1.78 * 1.005 * 0.40 / 0.13) + 0.13 * log (Qp a b (dens φ) x / 0.40)
          + log (1 - Qp a b (dens φ) x / (2.2:ℝ) ^ n)) / n - 0.73 from ?_)) (by linarith)
      have := np.ne'
      field_simp
      try ring
    · rw [← hn, ← hE, eq0, si_HB]
      refine lt_of_sub_neg ?_
      refine lt_of_le_of_lt (le_of_eq ?_) hf
      have := np.ne'
      field_simp
      try ring

end
end Smol1
