import Pos.S10d3
import Pos.Pass10
import Pos.Pass13
/-! S10, the height bound of EXCURSION-TURN (PAPER.md 6951-7005). Owner: pos-s10t.
`τ` is the time shift of SECOND-MOMENT-START; the paper's `s = .44` is `τ + log .44`. -/
open MeasureTheory Set Filter Topology Real Bio.smoluchowski_self_similar_uniqueness
namespace Smol1
noncomputable section

/-- a function that stays below its value at `s` on `[x, s]` has a nonnegative derivative there -/
lemma s10t_dleft {f : ℝ → ℝ} {d x s : ℝ} (hf : HasDerivAt f d s) (xs : x < s) (h : ∀ r ∈ Icc x s, f r ≤ f s) : 0 ≤ d := by
  have t := (hasDerivAt_iff_tendsto_slope.1 hf).mono_left
    (nhdsWithin_mono s (show Iio s ⊆ {s}ᶜ from fun y hy => ne_of_lt hy))
  refine ge_of_tendsto t ?_
  filter_upwards [Ioo_mem_nhdsLT xs] with r hr
  rw [slope_def_field]
  exact div_nonneg_of_nonpos (by linarith [h r ⟨hr.1.le, hr.2.le⟩]) (by linarith [hr.2])

/-- the height `q_L` of the earlier observation at `n` -/
def s10t_l (n : ℝ) : ℝ := 0.418 * exp (-(n * log 8)) / (1 - 0.875 * n)

lemma s10t_l_bd {n : ℝ} (n0 : 0.07 ≤ n) (n1 : n ≤ 0.10) : 0.36 ≤ s10t_l n ∧ s10t_l n ≤ 0.39 := by
  have e8 : log 8 = 3 * log 2 := by rw [show (8:ℝ) = 2^3 by norm_num, log_pow]; norm_num
  have l2 := log_two_gt_d9
  have u2 := log_two_lt_d9
  have L : 2.0794 ≤ log 8 ∧ log 8 ≤ 2.0795 := by rw [e8]; constructor <;> linarith
  set x := n * log 8 with hx
  have x0 : 0.1455 ≤ x := by
    have := mul_le_mul n0 L.1 (by norm_num) (by linarith)
    rw [hx]; linarith
  have x1 : x ≤ 0.20795 := by
    have := mul_le_mul n1 L.2 (by linarith [L.1]) (by norm_num : (0:ℝ) ≤ 0.10)
    rw [hx]; linarith
  have d : 0 < 1 - 0.875 * n := by linarith
  have lo : 1 - x ≤ exp (-x) := by linarith [add_one_le_exp (-x)]
  have hi : exp (-x) ≤ 1 - x + x^2/2 := by
    have h := quadratic_le_exp_of_nonneg (show 0 ≤ x by linarith)
    rw [exp_neg, inv_le_iff_one_le_mul₀ (exp_pos x)]
    have p0 : 0 ≤ 1 - x + x^2/2 := by nlinarith only [x1]
    have := mul_le_mul_of_nonneg_left h p0
    have q : 1 ≤ (1 - x + x^2/2) * (1 + x + x^2/2) := by
      have e : (1 - x + x^2/2) * (1 + x + x^2/2) = 1 + x^4/4 := by ring
      have : 0 ≤ x^4 := by positivity
      linarith
    linarith
  unfold s10t_l
  rw [← hx, le_div_iff₀ d, div_le_iff₀ d]
  constructor
  · have h1 : n * log 8 ≤ n * 2.0795 := mul_le_mul_of_nonneg_left L.2 (by linarith)
    rw [← hx] at h1
    linarith
  · have h1 : n * 2.0794 ≤ x := by rw [hx]; exact mul_le_mul_of_nonneg_left L.1 (by linarith)
    have h2 : 1 - x + x^2/2 ≤ 1 - n*2.0794 + (n*2.0794)^2/2 := by
      have m : 0 ≤ (x - n*2.0794) * (1 - (x + n*2.0794)/2) :=
        mul_nonneg (by linarith) (by linarith)
      have e : (x - n*2.0794) * (1 - (x + n*2.0794)/2)
          = (1 - n*2.0794 + (n*2.0794)^2/2) - (1 - x + x^2/2) := by ring
      linarith
    have h3 : 0.418 * (1 - n*2.0794 + (n*2.0794)^2/2) ≤ 0.39 * (1 - 0.875 * n) := by
      nlinarith only [mul_nonneg (sub_nonneg.2 n0) (sub_nonneg.2 n1), n0, n1]
    linarith [mul_le_mul_of_nonneg_left (hi.trans h2) (show (0:ℝ) ≤ 0.418 by norm_num)]

/-- `log` of right over left in (1) of the height bound, as a function of `y = 1/n` -/
def s10t_H (y : ℝ) : ℝ :=
  -log y + (log 4 - log 8) * y⁻¹ + y⁻¹ * log y - log (1 - 0.875 * y⁻¹) + (0.784 - 1.66*0.085) * y
    + y * log (1 - 0.418 * exp (-(log (2.2 * 8) * y⁻¹)) / (1 - 0.875 * y⁻¹))

lemma s10t_H_convex : ConvexOn ℝ (Icc (10:ℝ) (100/7)) s10t_H := by
  have e8 : log 8 = 3 * log 2 := by rw [show (8:ℝ) = 2^3 by norm_num, log_pow]; norm_num
  have l2 := log_two_gt_d9
  have u2 := log_two_lt_d9
  set M := log (2.2 * 8) with hM
  have Mb : 2.867 ≤ M ∧ M ≤ 2.869 := by
    rw [hM, log_mul (by norm_num) (by norm_num), e8]
    have := s10t_L
    constructor <;> linarith
  set D : ℝ → ℝ := fun y => 0.875 / (1 - 0.875 * y⁻¹) with hD
  set z : ℝ → ℝ := fun y => 0.418 * exp (-(M * y⁻¹)) / (1 - 0.875 * y⁻¹) with hz
  set c : ℝ := log 4 - log 8 with hc
  set G' : ℝ → ℝ := fun y => -y⁻¹ + c * (-(y^2)⁻¹) + (-(y^2)⁻¹ * log y + y⁻¹ * y⁻¹) - D y * (-(y^2)⁻¹) * (-1)
      + (0.784 - 1.66*0.085) + (log (1 - z y) - y⁻¹ * (z y * (M - D y) / (1 - z y))) with hG'
  set G'' : ℝ → ℝ := fun y => (y^2)⁻¹ + (y^3)⁻¹ * (2 * c - 3 + 2 * log y + D y ^ 2 * y⁻¹ + 2 * D y
      - z y * D y ^ 2/(1 - z y) - z y * (M - D y)^2/(1 - z y)^2) with hG''
  have base : ∀ y ∈ Icc (10:ℝ) (100/7), 0 < y ∧ 0 < 1 - 0.875 * y⁻¹ ∧ 0.93 ≤ D y ∧ D y ≤ 0.96 ∧ 0 ≤ z y ∧ z y ≤ 0.37 := by
    intro y hy
    have y0 : 0 < y := by linarith only [hy.1]
    have i1 : y⁻¹ ≤ 0.10 := by
      rw [inv_le_iff_one_le_mul₀ y0]; linarith [hy.1]
    have i0 : 0.07 ≤ y⁻¹ := by
      rw [show (y⁻¹ : ℝ) = 1/y from (one_div y).symm, le_div_iff₀ y0]; linarith [hy.2]
    have d : 0 < 1 - 0.875 * y⁻¹ := by linarith
    have D0 : 0.93 ≤ D y := by simp only [hD]; rw [le_div_iff₀ d]; linarith
    have D1 : D y ≤ 0.96 := by simp only [hD]; rw [div_le_iff₀ d]; linarith
    have z0 : 0 ≤ z y := by
      simp only [hz]; exact div_nonneg (mul_nonneg (by norm_num) (exp_pos _).le) d.le
    have zl : z y ≤ 0.39 := by
      have h := (s10t_l_bd i0 i1).2
      have e : z y ≤ s10t_l (y⁻¹) := by
        simp only [hz]; unfold s10t_l
        refine div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (exp_le_exp.2 ?_) (by norm_num)) d.le
        have : log 8 ≤ M := by
          rw [hM]; exact log_le_log (by norm_num) (by norm_num)
        have := mul_le_mul_of_nonneg_left this (show 0 ≤ y⁻¹ by linarith)
        linarith
      linarith
    have z1 : z y ≤ 0.37 := by
      have h := (s10t_l_bd i0 i1).2
      have C := (s10t_C i0 i1).1
      have Cp : (0:ℝ) < (2.2:ℝ)^(y⁻¹) := by linarith
      have e : z y = s10t_l (y⁻¹) / (2.2:ℝ)^(y⁻¹) := by
        have em : exp (-(M * y⁻¹)) = exp (-(y⁻¹ * log 8)) / (2.2:ℝ)^(y⁻¹) := by
          rw [rpow_def_of_pos (by norm_num), ← exp_sub, hM, log_mul (by norm_num) (by norm_num)]
          congr 1; ring
        simp only [hz]; unfold s10t_l; rw [em]; ring
      rw [e, div_le_iff₀ Cp]; linarith
    exact ⟨y0, d, D0, D1, z0, z1⟩
  have d1 : ∀ y ∈ Icc (10:ℝ) (100/7), HasDerivAt s10t_H (G' y) y ∧ HasDerivAt G' (G'' y) y := by
    intro y hy
    obtain ⟨y0, d, D0, D1, z0, z1⟩ := base y hy
    have y0' := y0.ne'
    have d0 := d.ne'
    have w : 1 - z y ≠ 0 := by intro h; linarith
    have hi : HasDerivAt (fun y : ℝ => y⁻¹) (-(y^2)⁻¹) y := hasDerivAt_inv y0'
    have hden : HasDerivAt (fun y : ℝ => 1 - 0.875 * y⁻¹) (-(0.875 * (-(y^2)⁻¹))) y := (hi.const_mul 0.875).const_sub 1
    have hz1 : HasDerivAt z (z y * (M - D y) * (y^2)⁻¹) y := by
      have h := (((hi.const_mul M).neg).exp.const_mul 0.418).div hden d0
      refine h.congr_deriv ?_
      simp only [hz, hD, Pi.neg_apply, ← inv_pow]
      generalize y⁻¹ = u at d0 ⊢
      generalize 1 - 0.875 * u = v at d0 ⊢
      generalize exp (-(M * u)) = E
      field_simp <;> ring
    have hD1 : HasDerivAt D (-(D y ^ 2) * (y^2)⁻¹) y := by
      have h := (hasDerivAt_const y (0.875:ℝ)).div hden d0
      refine h.congr_deriv ?_
      simp only [hD, ← inv_pow]
      generalize y⁻¹ = u at d0 ⊢
      generalize 1 - 0.875 * u = v at d0 ⊢
      field_simp <;> ring
    have hl := hasDerivAt_log y0'
    have hw := ((hz1.const_sub 1).log w)
    constructor
    · have A := hl.neg
      have B := hi.const_mul c
      have C := hi.mul hl
      have E := hden.log d0
      have F := (hasDerivAt_id y).const_mul (0.784 - 1.66*0.085)
      have G := (hasDerivAt_id y).mul hw
      have h := ((((A.add B).add C).sub E).add F).add G
      refine h.congr_deriv ?_
      have eD : D y = 0.875 / (1 - 0.875 * y⁻¹) := rfl
      have e1 : -(0.875 * -(y^2)⁻¹) / (1 - 0.875 * y⁻¹) = D y * (-(y^2)⁻¹) * (-1) := by rw [eD]; ring
      rw [e1]
      simp only [hG', id_eq]
      generalize z y = Z at w ⊢
      generalize D y = Dv
      field_simp
      ring
    · have hi2 : HasDerivAt (fun y : ℝ => -(y^2)⁻¹) (2 * (y^3)⁻¹) y := by
        have h := ((hasDerivAt_pow 2 y).inv (pow_ne_zero 2 y0')).neg
        refine h.congr_deriv ?_
        push_cast
        field_simp
      have A := hi.neg
      have B := hi2.const_mul c
      have C := (hi2.mul hl).add (hi.mul hi)
      have E := (hD1.mul hi2).mul_const (-1)
      have W := hw.sub (hi.mul ((hz1.mul (hD1.const_sub M)).div (hz1.const_sub 1) w))
      have h := (((A.add B).add C).sub E).add_const (0.784 - 1.66*0.085) |>.add W
      refine h.congr_deriv ?_
      simp only [hG'', Pi.mul_apply, Pi.div_apply]
      generalize z y = Z at w ⊢
      generalize D y = Dv
      generalize log y = ly
      field_simp
      ring
  refine convexOn_of_hasDerivWithinAt2_nonneg (f' := G') (f'' := G'') (convex_Icc _ _)
    (fun y hy => (d1 y hy).1.continuousAt.continuousWithinAt)
    (fun y hy => (d1 y (interior_subset hy)).1.hasDerivWithinAt)
    (fun y hy => (d1 y (interior_subset hy)).2.hasDerivWithinAt) (fun y hy => ?_)
  have hy' := interior_subset hy
  obtain ⟨y0, d, D0, D1, z0, z1⟩ := base y hy'
  have w : 0 < 1 - z y := by linarith
  have ly : log 10 ≤ log y := log_le_log (by norm_num) hy'.1
  have l10 : 2.3 ≤ log 10 := by
    have e : log 10 = log 8 + log 1.25 := by rw [← log_mul (by norm_num) (by norm_num)]; norm_num
    have : (0.2231:ℝ) ≤ log 1.25 := s10t_le_log (by rw [abs_of_nonneg (by norm_num)]; norm_num)
      (by rw [abs_of_nonneg (by norm_num : (0:ℝ) ≤ 0.2231)]; norm_num)
    rw [e, e8]; linarith
  have ec : c = -log 2 := by
    rw [hc, e8, show (4:ℝ) = 2^2 by norm_num, log_pow]; push_cast; ring
  have t1 : z y * D y ^ 2/(1 - z y) ≤ 0.55 := by
    rw [div_le_iff₀ w]
    have h1 := mul_le_mul z1 (pow_le_pow_left₀ (by linarith) D1 2) (sq_nonneg _) (by norm_num : (0:ℝ) ≤ 0.37)
    norm_num at h1 ⊢; linarith
  have t2 : z y * (M - D y)^2/(1 - z y)^2 ≤ 3.6 := by
    rw [div_le_iff₀ (pow_pos w 2)]
    have h1 : (M - D y)^2 ≤ (1.94:ℝ)^2 := pow_le_pow_left₀ (by linarith [Mb.1]) (by linarith [Mb.2]) 2
    have h2 := mul_le_mul z1 h1 (sq_nonneg _) (by norm_num : (0:ℝ) ≤ 0.37)
    have h3 : (0.63:ℝ)^2 ≤ (1 - z y)^2 := pow_le_pow_left₀ (by norm_num) (by linarith) 2
    norm_num at h2 h3 ⊢; linarith
  have t3 : 0 ≤ D y ^ 2 * y⁻¹ := mul_nonneg (sq_nonneg _) (inv_nonneg.2 y0.le)
  have br : -4.5 ≤ 2 * c - 3 + 2 * log y + D y ^ 2 * y⁻¹ + 2 * D y
      - z y * D y ^ 2/(1 - z y) - z y * (M - D y)^2/(1 - z y)^2 := by
    rw [ec]; linarith
  have i3 : 0 ≤ (y^3)⁻¹ := inv_nonneg.2 (pow_nonneg y0.le 3)
  have h := mul_le_mul_of_nonneg_left br i3
  have i2 : (y^3)⁻¹ * 4.5 ≤ (y^2)⁻¹ := by
    have e : (y^2)⁻¹ = (y^3)⁻¹ * y := by have := y0.ne'; field_simp
    rw [e]; exact mul_le_mul_of_nonneg_left (by linarith [hy'.1]) i3
  simp only [hG'']
  linarith

/-- the right side of (1), minus the left, at `y = 1/n` -/
lemma s10t_H_ends : s10t_H 10 < log (0.9 * 0.429 * 0.430) - log 0.418 - 1.66 - log 0.05114 ∧
    s10t_H (100/7) < log (0.9 * 0.429 * 0.430) - log 0.418 - 1.66 - log 0.05114 := by
  have e8 : log 8 = 3 * log 2 := by rw [show (8:ℝ) = 2^3 by norm_num, log_pow]; norm_num
  have e4 : log 4 = 2 * log 2 := by rw [show (4:ℝ) = 2^2 by norm_num, log_pow]; norm_num
  have l2 := log_two_gt_d9
  have u2 := log_two_lt_d9
  have M : 2.867 ≤ log (2.2 * 8) := by
    rw [log_mul (by norm_num) (by norm_num), e8]
    have := s10t_L
    linarith
  have M' : log (2.2 * 8) ≤ 2.869 := by
    rw [log_mul (by norm_num) (by norm_num), e8]
    have := s10t_L
    linarith
  have Mx : 2.8677 ≤ log (2.2 * 8) := by
    have e : log (2.2 * 8) = log 1.1 + 4 * log 2 := by
      have : (2.2 * 8 : ℝ) = 1.1 * 2^4 := by norm_num
      rw [this, log_mul (by norm_num) (by norm_num), log_pow]; norm_num
    have a : (0.0953:ℝ) ≤ log 1.1 := s10t_le_log (by rw [abs_of_nonneg (by norm_num)]; norm_num)
      (by rw [abs_of_nonneg (by norm_num : (0:ℝ) ≤ 0.0953)]; norm_num)
    rw [e]; linarith
  -- the constant
  have k1 : (-1.7964:ℝ) ≤ log (0.9 * 0.429 * 0.430) := by
    have e : log (0.9 * 0.429 * 0.430) = log (0.9 * 0.429 * 0.430 * 4) - 2 * log 2 := by
      rw [log_mul (x := 0.9 * 0.429 * 0.430) (by norm_num) (by norm_num), e4]; ring
    have : (-0.4100:ℝ) ≤ log (0.9 * 0.429 * 0.430 * 4) := s10t_le_log (by rw [abs_neg, abs_of_nonneg (by norm_num)]; norm_num)
      (by rw [abs_neg, abs_of_nonneg (by norm_num : (0:ℝ) ≤ 0.4100)]; norm_num)
    rw [e]; linarith
  have k2 : log 0.418 ≤ (-0.872:ℝ) := s10t_log_le (by rw [abs_neg, abs_of_nonneg (by norm_num)]; norm_num) (by norm_num)
    (by rw [abs_neg, abs_of_nonneg (by norm_num : (0:ℝ) ≤ 0.872)]; norm_num)
  have k3 : log 0.05114 ≤ (-2.9730:ℝ) := by
    have e : log 0.05114 = log (0.05114 * 16) - 4 * log 2 := by
      have e16 : log 16 = 4 * log 2 := by rw [show (16:ℝ) = 2^4 by norm_num, log_pow]; norm_num
      rw [log_mul (x := 0.05114) (y := 16) (by norm_num) (by norm_num), e16]; ring
    have : log (0.05114 * 16) ≤ (-0.2005:ℝ) := s10t_log_le (by rw [abs_neg, abs_of_nonneg (by norm_num)]; norm_num)
      (by norm_num) (by rw [abs_neg, abs_of_nonneg (by norm_num : (0:ℝ) ≤ 0.2005)]; norm_num)
    rw [e]; linarith
  have K : (0.376:ℝ) ≤ log (0.9 * 0.429 * 0.430) - log 0.418 - 1.66 - log 0.05114 := by linarith
  refine ⟨lt_of_lt_of_le ?_ K, lt_of_lt_of_le ?_ K⟩
  · -- n = .10
    have z1 : 0.343 ≤ 0.418 * exp (-(log (2.2 * 8) * (10:ℝ)⁻¹)) / (1 - 0.875 * (10:ℝ)⁻¹) := by
      rw [le_div_iff₀ (by norm_num)]
      have h : (0.7504:ℝ) ≤ exp (-(log (2.2 * 8) * (10:ℝ)⁻¹)) := by
        refine le_trans ?_ (exp_le_exp.2 (show (-0.2869:ℝ) ≤ -(log (2.2 * 8) * (10:ℝ)⁻¹) by
          rw [← div_eq_mul_inv]; linarith))
        have h := (abs_le.1 (s10t_exp_sum (a := -0.2869) (by rw [abs_neg, abs_of_nonneg (by norm_num)]; norm_num))).1
        rw [abs_neg, abs_of_nonneg (by norm_num : (0:ℝ) ≤ 0.2869)] at h
        norm_num at h ⊢
        linarith
      norm_num at h ⊢; linarith
    have lw : log (1 - 0.418 * exp (-(log (2.2 * 8) * (10:ℝ)⁻¹)) / (1 - 0.875 * (10:ℝ)⁻¹)) ≤ (-0.42:ℝ) := by
      have p : (0:ℝ) < 1 - 0.418 * exp (-(log (2.2 * 8) * (10:ℝ)⁻¹)) / (1 - 0.875 * (10:ℝ)⁻¹) := by
        have := (s10t_l_bd (n := 0.10) (by norm_num) le_rfl).2
        have e : 0.418 * exp (-(log (2.2 * 8) * (10:ℝ)⁻¹)) / (1 - 0.875 * (10:ℝ)⁻¹) ≤ s10t_l 0.10 := by
          unfold s10t_l
          rw [show (1 - 0.875 * (10:ℝ)⁻¹) = 1 - 0.875 * 0.10 by norm_num]
          refine div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (exp_le_exp.2 ?_) (by norm_num)) (by norm_num)
          have : log 8 ≤ log (2.2 * 8) := log_le_log (by norm_num) (by norm_num)
          norm_num at this ⊢; linarith
        linarith
      refine (log_le_log p (show _ ≤ (0.657:ℝ) by linarith)).trans ?_
      exact s10t_log_le (by rw [abs_neg, abs_of_nonneg (by norm_num)]; norm_num) (by norm_num)
        (by rw [abs_neg, abs_of_nonneg (by norm_num : (0:ℝ) ≤ 0.42)]; norm_num)
    have l10 : log 10 ≤ (2.3026:ℝ) ∧ (2.3025:ℝ) ≤ log 10 := by
      have e : log 10 = 3 * log 2 + log 1.25 := by
        rw [← e8, ← log_mul (by norm_num) (by norm_num)]; norm_num
      have a : log 1.25 ≤ (0.22315:ℝ) := s10t_log_le (by rw [abs_of_nonneg (by norm_num)]; norm_num) (by norm_num)
        (by rw [abs_of_nonneg (by norm_num : (0:ℝ) ≤ 0.22315)]; norm_num)
      have b : (0.22314:ℝ) ≤ log 1.25 := s10t_le_log (by rw [abs_of_nonneg (by norm_num)]; norm_num)
        (by rw [abs_of_nonneg (by norm_num : (0:ℝ) ≤ 0.22314)]; norm_num)
      rw [e]; constructor <;> linarith
    have ld : (-0.0916:ℝ) ≤ log (1 - 0.875 * (10:ℝ)⁻¹) := by
      rw [show (1 - 0.875 * (10:ℝ)⁻¹) = 0.9125 by norm_num]
      exact s10t_le_log (by rw [abs_neg, abs_of_nonneg (by norm_num)]; norm_num)
        (by rw [abs_neg, abs_of_nonneg (by norm_num : (0:ℝ) ≤ 0.0916)]; norm_num)
    unfold s10t_H
    rw [e4, e8]
    norm_num at lw ld ⊢
    linarith [l10.1, l10.2]
  · -- n = .07
    have i7 : ((100/7 : ℝ))⁻¹ = 0.07 := by norm_num
    have z1 : 0.364 ≤ 0.418 * exp (-(log (2.2 * 8) * 0.07)) / (1 - 0.875 * 0.07) := by
      rw [le_div_iff₀ (by norm_num)]
      have h : (0.8179:ℝ) ≤ exp (-(log (2.2 * 8) * 0.07)) := by
        refine le_trans ?_ (exp_le_exp.2 (show (-0.2009:ℝ) ≤ -(log (2.2 * 8) * 0.07) by linarith))
        have h := (abs_le.1 (s10t_exp_sum (a := -0.2009) (by rw [abs_neg, abs_of_nonneg (by norm_num)]; norm_num))).1
        rw [abs_neg, abs_of_nonneg (by norm_num : (0:ℝ) ≤ 0.2009)] at h
        norm_num at h ⊢
        linarith
      norm_num at h ⊢; linarith
    have lw : log (1 - 0.418 * exp (-(log (2.2 * 8) * 0.07)) / (1 - 0.875 * 0.07)) ≤ (-0.452:ℝ) := by
      have p : (0:ℝ) < 1 - 0.418 * exp (-(log (2.2 * 8) * 0.07)) / (1 - 0.875 * 0.07) := by
        have := (s10t_l_bd (n := 0.07) le_rfl (by norm_num)).2
        have e : 0.418 * exp (-(log (2.2 * 8) * 0.07)) / (1 - 0.875 * 0.07) ≤ s10t_l 0.07 := by
          unfold s10t_l
          refine div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (exp_le_exp.2 ?_) (by norm_num)) (by norm_num)
          have : log 8 ≤ log (2.2 * 8) := log_le_log (by norm_num) (by norm_num)
          linarith
        linarith
      refine (log_le_log p (show _ ≤ (0.636:ℝ) by linarith)).trans ?_
      exact s10t_log_le (by rw [abs_neg, abs_of_nonneg (by norm_num)]; norm_num) (by norm_num)
        (by rw [abs_neg, abs_of_nonneg (by norm_num : (0:ℝ) ≤ 0.452)]; norm_num)
    have ly : log (100/7) ≤ (2.6593:ℝ) ∧ (2.6592:ℝ) ≤ log (100/7) := by
      have e : log (100/7) = 4 * log 2 - log 1.12 := by
        have e16 : log 16 = 4 * log 2 := by rw [show (16:ℝ) = 2^4 by norm_num, log_pow]; norm_num
        rw [← e16, ← log_div (by norm_num) (by norm_num)]; norm_num
      have a : log 1.12 ≤ (0.11333:ℝ) := s10t_log_le (by rw [abs_of_nonneg (by norm_num)]; norm_num) (by norm_num)
        (by rw [abs_of_nonneg (by norm_num : (0:ℝ) ≤ 0.11333)]; norm_num)
      have b : (0.11332:ℝ) ≤ log 1.12 := s10t_le_log (by rw [abs_of_nonneg (by norm_num)]; norm_num)
        (by rw [abs_of_nonneg (by norm_num : (0:ℝ) ≤ 0.11332)]; norm_num)
      rw [e]; constructor <;> linarith
    have ld : (-0.0633:ℝ) ≤ log (1 - 0.875 * 0.07) := by
      rw [show (1 - 0.875 * (0.07:ℝ)) = 0.93875 by norm_num]
      exact s10t_le_log (by rw [abs_neg, abs_of_nonneg (by norm_num)]; norm_num)
        (by rw [abs_neg, abs_of_nonneg (by norm_num : (0:ℝ) ≤ 0.0633)]; norm_num)
    unfold s10t_H
    rw [i7, e4, e8]
    norm_num at lw ld ⊢
    linarith [ly.1, ly.2]

/-- (1) of the height bound fails -/
lemma s10t_height_price {n : ℝ} (n0 : 0.07 ≤ n) (n1 : n ≤ 0.10) :
    n * exp (n * log (4/n)) * 0.05114 < 0.9 * (0.429 * (0.430 / s10t_l n) * exp (- s10t_Phi n (s10t_l n))) := by
  have np : 0 < n := by linarith
  set y := n⁻¹ with hy
  have yn : y⁻¹ = n := by rw [hy, inv_inv]
  have y0 : 0 < y := inv_pos.2 np
  have yI : y ∈ Icc (10:ℝ) (100/7) := by
    constructor
    · rw [hy, show (n⁻¹:ℝ) = 1/n from (one_div n).symm, le_div_iff₀ np]; linarith
    · rw [hy, inv_le_iff_one_le_mul₀ np]; linarith
  have lb := s10t_l_bd n0 n1
  have lp : 0 < s10t_l n := by linarith [lb.1]
  have d : 0 < 1 - 0.875 * n := by linarith
  have C := s10t_C n0 n1
  have Cp : (0:ℝ) < (2.2:ℝ)^n := by linarith [C.1]
  have el : s10t_l n / (2.2:ℝ)^n = 0.418 * exp (-(log (2.2 * 8) * n)) / (1 - 0.875 * n) := by
    have em : exp (-(log (2.2 * 8) * n)) = exp (-(n * log 8)) / (2.2:ℝ)^n := by
      rw [rpow_def_of_pos (by norm_num), ← exp_sub, log_mul (by norm_num) (by norm_num)]
      congr 1; ring
    unfold s10t_l; rw [em]; ring
  have w : 0 < 1 - s10t_l n / (2.2:ℝ)^n := by
    have : s10t_l n / (2.2:ℝ)^n < 1 := by rw [div_lt_one Cp]; linarith [lb.2, C.1]
    linarith
  have lH : s10t_H y < log (0.9 * 0.429 * 0.430) - log 0.418 - 1.66 - log 0.05114 := by
    have E := s10t_H_ends
    have m := s10t_H_convex.le_max_of_mem_Icc (x := 10) (y := 100/7) (z := y)
      (by constructor <;> norm_num) (by constructor <;> norm_num) yI
    exact lt_of_le_of_lt m (max_lt E.1 E.2)
  have eL : log (s10t_l n) = log 0.418 - n * log 8 - log (1 - 0.875 * n) := by
    unfold s10t_l
    rw [log_div (mul_ne_zero (by norm_num) (exp_pos _).ne') d.ne', log_mul (by norm_num) (exp_pos _).ne', log_exp]
    ring
  have key : log (n * exp (n * log (4/n)) * 0.05114)
      < log (0.9 * (0.429 * (0.430 / s10t_l n) * exp (- s10t_Phi n (s10t_l n)))) := by
    have lhs : log (n * exp (n * log (4/n)) * 0.05114) = log n + n * (log 4 - log n) + log 0.05114 := by
      rw [log_mul (mul_ne_zero np.ne' (exp_pos _).ne') (by norm_num), log_mul np.ne' (exp_pos _).ne', log_exp,
        log_div (by norm_num) np.ne']
    have rhs : log (0.9 * (0.429 * (0.430 / s10t_l n) * exp (- s10t_Phi n (s10t_l n))))
        = log (0.9 * 0.429 * 0.430) - log (s10t_l n) - s10t_Phi n (s10t_l n) := by
      have e : 0.9 * (0.429 * (0.430 / s10t_l n) * exp (- s10t_Phi n (s10t_l n)))
          = (0.9 * 0.429 * 0.430) / s10t_l n * exp (- s10t_Phi n (s10t_l n)) := by ring
      rw [e, log_mul (div_ne_zero (by norm_num) lp.ne') (exp_pos _).ne', log_div (by norm_num) lp.ne', log_exp]
      ring
    have ePhi : s10t_Phi n (s10t_l n) = (0.784 - 1.66*0.085) * y + 1.66
        + y * log (1 - 0.418 * exp (-(log (2.2 * 8) * n)) / (1 - 0.875 * n)) := by
      unfold s10t_Phi
      rw [el, hy]
      field_simp
      ring
    have eH : s10t_H y = log n + (log 4 - log 8) * n - n * log n - log (1 - 0.875 * n) + (0.784 - 1.66*0.085) * y
        + y * log (1 - 0.418 * exp (-(log (2.2 * 8) * n)) / (1 - 0.875 * n)) := by
      unfold s10t_H
      have ly : log y = -log n := by rw [hy, log_inv]
      rw [yn, ly]; ring
    rw [lhs, rhs, eL, ePhi]
    rw [eH] at lH
    linarith
  exact (log_lt_log_iff (mul_pos (mul_pos np (exp_pos _)) (by norm_num))
    (mul_pos (by norm_num) (mul_pos (mul_pos (by norm_num) (div_pos (by norm_num) lp)) (exp_pos _)))).1 key

/-- `U(n, q)/P` along `q = q_L(P)` decreases up to `p_c` -/
lemma s10t_ratio {n b P pc : ℝ} (n0 : 0.07 ≤ n) (n1 : n ≤ 0.10) (b0 : 0 < b) (bn : b < n) (P0 : 0 < P) (Pc : P ≤ pc)
    (hpc : pc * (2 * pc) ^ (b / (1 - b)) = n) :
    let W := fun x : ℝ => x * (2 * x) ^ (b / (1 - b))
    let Q := fun x : ℝ => 0.418 * exp (-(n * log 8)) / (1 - 0.875 * W x)
    let U := fun x : ℝ => 0.429 * (0.430 / Q x) * exp (- s10t_Phi n (Q x))
    U pc / pc ≤ U P / P := by
  intro W Q U
  have b1 : 0 < 1 - b := by linarith
  have np : 0 < n := by linarith
  have d : 0 < 1 - 0.875 * n := by linarith
  have C := s10t_C n0 n1
  have pc0 : 0 < pc := lt_of_lt_of_le P0 Pc
  have Wd : ∀ x, 0 < x → HasDerivAt W (W x / ((1-b) * x)) x := by
    intro x x0
    have h2 : (2:ℝ) * x ≠ 0 := by linarith
    have h := (hasDerivAt_id x).mul (((hasDerivAt_id x).const_mul 2).rpow_const (p := b/(1-b)) (Or.inl h2))
    refine h.congr_deriv ?_
    simp only [W, id_eq]
    rw [rpow_sub (by linarith : (0:ℝ) < 2*x), rpow_one]
    have := b1.ne'
    have := x0.ne'
    field_simp
    ring
  have Wm : ∀ x, 0 < x → x ≤ pc → 0 ≤ W x ∧ W x ≤ n := by
    intro x x0 xc
    refine ⟨mul_nonneg x0.le (rpow_nonneg (by linarith) _), ?_⟩
    rw [← hpc]
    exact mul_le_mul xc (rpow_le_rpow (by linarith) (by linarith) (div_nonneg b0.le b1.le))
      (rpow_nonneg (by linarith) _) pc0.le
  set c := 0.418 * exp (-(n * log 8)) with hc
  have c0 : 0 < c := mul_pos (by norm_num) (exp_pos _)
  have Qb : ∀ x, 0 < x → x ≤ pc → 0.33 ≤ Q x ∧ Q x ≤ 0.39 := by
    intro x x0 xc
    have W1 := Wm x x0 xc
    have dx : 0 < 1 - 0.875 * W x := by linarith
    have lb := s10t_l_bd n0 n1
    have up : Q x ≤ s10t_l n := by
      unfold s10t_l
      simp only [Q]
      exact div_le_div_of_nonneg_left c0.le d (by linarith)
    refine ⟨?_, up.trans lb.2⟩
    have lo : c ≤ Q x := by
      simp only [Q]; rw [le_div_iff₀ dx]
      have := mul_nonneg c0.le W1.1
      linarith
    have : 0.33 ≤ c := by
      have e8 : log 8 = 3 * log 2 := by rw [show (8:ℝ) = 2^3 by norm_num, log_pow]; norm_num
      have u2 := log_two_lt_d9
      have h : 0.81 ≤ exp (-(n * log 8)) := by
        have h1 : n * log 8 ≤ 0.20795 := by
          have := mul_le_mul n1 (show log 8 ≤ 2.0795 by rw [e8]; linarith) (log_nonneg (by norm_num)) (by norm_num : (0:ℝ) ≤ 0.10)
          linarith
        refine le_trans ?_ (exp_le_exp.2 (neg_le_neg h1))
        have h2 := (abs_le.1 (s10t_exp_sum (a := -0.20795) (by rw [abs_neg, abs_of_nonneg (by norm_num)]; norm_num))).1
        rw [abs_neg, abs_of_nonneg (by norm_num : (0:ℝ) ≤ 0.20795)] at h2
        norm_num at h2 ⊢
        linarith
      rw [hc]; linarith
    linarith
  set F := fun x => log (U x) - log x with hF
  have lU : ∀ x, 0 < x → x ≤ pc → F x = log (0.429 * 0.430) - log (Q x) - s10t_Phi n (Q x) - log x := by
    intro x x0 xc
    have Q0 : 0 < Q x := by linarith [(Qb x x0 xc).1]
    have e : U x = (0.429 * 0.430) / Q x * exp (- s10t_Phi n (Q x)) := by simp only [U]; ring
    simp only [hF]
    rw [e, log_mul (div_ne_zero (by norm_num) Q0.ne') (exp_pos _).ne', log_div (by norm_num) Q0.ne', log_exp]
    ring
  set F' := fun x => (Q x / (n * ((2.2:ℝ)^n - Q x)) - 1) * (0.875 * W x / ((1-b) * x * (1 - 0.875 * W x))) - 1/x with hF'
  have Fd : ∀ x, 0 < x → x ≤ pc → HasDerivAt (fun x => log (0.429 * 0.430) - log (Q x) - s10t_Phi n (Q x) - log x) (F' x) x := by
    intro x x0 xc
    have W1 := Wm x x0 xc
    have dx : 0 < 1 - 0.875 * W x := by linarith
    have Q1 := Qb x x0 xc
    have Q0 : 0 < Q x := by linarith
    have Cq : 0 < (2.2:ℝ)^n - Q x := by linarith [C.1]
    have Cp : (0:ℝ) < (2.2:ℝ)^n := by linarith [C.1]
    have qd : HasDerivAt Q (Q x * (0.875 * W x / ((1-b) * x * (1 - 0.875 * W x)))) x := by
      have h := (hasDerivAt_const x c).div (((Wd x x0).const_mul 0.875).const_sub 1) dx.ne'
      refine h.congr_deriv ?_
      have eQ : Q x = c / (1 - 0.875 * W x) := rfl
      rw [eQ]
      have := b1.ne'
      have := x0.ne'
      have := dx.ne'
      field_simp
      ring
    have w : 1 - Q x/(2.2:ℝ)^n ≠ 0 := by
      have : Q x / (2.2:ℝ)^n < 1 := by rw [div_lt_one Cp]; linarith
      linarith
    have Pd := ((((qd.div_const ((2.2:ℝ)^n)).const_sub 1).log w).const_add (0.784 + 1.66*(n-0.085))).div_const n
    have h := (((qd.log Q0.ne').const_sub (log (0.429 * 0.430))).sub Pd).sub (hasDerivAt_log x0.ne')
    refine h.congr_deriv ?_
    simp only [hF']
    have e1 : 1 - Q x/(2.2:ℝ)^n = ((2.2:ℝ)^n - Q x)/(2.2:ℝ)^n := by rw [sub_div, div_self Cp.ne']
    rw [e1]
    generalize W x / ((1-b) * x * (1 - 0.875 * W x)) = z at *
    have := Cp.ne'
    have := Cq.ne'
    have := Q0.ne'
    have := np.ne'
    have := x0.ne'
    rw [mul_div_assoc]
    generalize 0.875 * (W x / ((1 - b) * x * (1 - 0.875 * W x))) = y
    field_simp
    ring
  have neg : ∀ x, 0 < x → x ≤ pc → F' x ≤ 0 := by
    intro x x0 xc
    have W1 := Wm x x0 xc
    have dx : 0 < 1 - 0.875 * W x := by linarith
    have Q1 := Qb x x0 xc
    have Cq : 0 < (2.2:ℝ)^n - Q x := by linarith [C.1]
    have h1 : Q x / (n * ((2.2:ℝ)^n - Q x)) - 1 ≤ 0.59 / n := by
      have : Q x / ((2.2:ℝ)^n - Q x) ≤ 0.59 := by rw [div_le_iff₀ Cq]; linarith [C.1]
      have e : Q x / (n * ((2.2:ℝ)^n - Q x)) = (Q x / ((2.2:ℝ)^n - Q x)) / n := by
        have := np.ne'; have := Cq.ne'; field_simp
      rw [e]
      have := div_le_div_of_nonneg_right this np.le
      linarith
    have h2 : 0.875 * W x / ((1-b) * x * (1 - 0.875 * W x)) ≤ 0.875 * n / (0.9 * x * 0.9125) := by
      have e2 : 0.9 * x * 0.9125 ≤ (1-b) * x * (1 - 0.875 * W x) :=
        mul_le_mul (mul_le_mul_of_nonneg_right (by linarith) x0.le) (by linarith) (by norm_num)
          (mul_nonneg b1.le x0.le)
      exact div_le_div₀ (mul_nonneg (by norm_num) np.le) (mul_le_mul_of_nonneg_left W1.2 (by norm_num))
        (mul_pos (mul_pos (by norm_num) x0) (by norm_num)) e2
    have h3 : 0 ≤ 0.875 * W x / ((1-b) * x * (1 - 0.875 * W x)) :=
      div_nonneg (mul_nonneg (by norm_num) W1.1) (mul_nonneg (mul_nonneg b1.le x0.le) dx.le)
    have h4 := mul_le_mul h1 h2 h3 (div_nonneg (by norm_num) np.le)
    have e : 0.59 / n * (0.875 * n / (0.9 * x * 0.9125)) = (0.59 * 0.875 / (0.9 * 0.9125)) * (1/x) := by
      have := np.ne'
      have := x0.ne'
      field_simp
    have h5 : (0.59 * 0.875 / (0.9 * 0.9125) : ℝ) ≤ 1 := by norm_num
    have h6 := mul_le_mul_of_nonneg_right h5 (one_div_pos.2 x0).le
    simp only [hF']
    linarith
  have anti : AntitoneOn (fun x => log (0.429 * 0.430) - log (Q x) - s10t_Phi n (Q x) - log x) (Icc P pc) := by
    refine antitoneOn_of_hasDerivWithinAt_nonpos (f' := F') (convex_Icc _ _) (fun x hx => ?_) (fun x hx => ?_) (fun x hx => ?_)
    · exact (Fd x (lt_of_lt_of_le P0 hx.1) hx.2).continuousAt.continuousWithinAt
    · have h := interior_subset hx
      exact (Fd x (lt_of_lt_of_le P0 h.1) h.2).hasDerivWithinAt
    · have h := interior_subset hx
      exact neg x (lt_of_lt_of_le P0 h.1) h.2
  have m := anti ⟨le_rfl, Pc⟩ ⟨Pc, le_rfl⟩ Pc
  simp only [] at m
  rw [← lU pc pc0 le_rfl, ← lU P P0 Pc] at m
  have U0 : ∀ x, 0 < x → x ≤ pc → 0 < U x := fun x x0 xc =>
    mul_pos (mul_pos (by norm_num) (div_pos (by norm_num) (by linarith [(Qb x x0 xc).1]))) (exp_pos _)
  simp only [hF] at m
  rw [← log_div (U0 pc pc0 le_rfl).ne' pc0.ne', ← log_div (U0 P P0 Pc).ne' P0.ne'] at m
  exact (log_le_log_iff (div_pos (U0 pc pc0 le_rfl) pc0) (div_pos (U0 P P0 Pc) P0)).1 m

/-- `U(n, q)` without its gain increases in `q` -/
lemma s10t_Umono {n q q' : ℝ} (n0 : 0.07 ≤ n) (n1 : n ≤ 0.10) (h0 : 0.33 ≤ q) (h : q ≤ q') (h1 : q' ≤ 0.418) :
    0.429 * (0.430 / q) * exp (- s10t_Phi n q) ≤ 0.429 * (0.430 / q') * exp (- s10t_Phi n q') := by
  have np : 0 < n := by linarith
  have C := s10t_C n0 n1
  have Cp : (0:ℝ) < (2.2:ℝ)^n := by linarith [C.1]
  have mono : MonotoneOn (fun x => -log x - s10t_Phi n x) (Icc 0.33 0.418) := by
    have dd : ∀ x ∈ Icc (0.33:ℝ) 0.418, HasDerivAt (fun x => -log x - s10t_Phi n x)
        (1/(n * ((2.2:ℝ)^n - x)) - 1/x) x := by
      intro x hx
      have x0 : 0 < x := by linarith [hx.1]
      have Cq : 0 < (2.2:ℝ)^n - x := by linarith [C.1, hx.2]
      have w : 1 - x/(2.2:ℝ)^n ≠ 0 := by
        have : x / (2.2:ℝ)^n < 1 := by rw [div_lt_one Cp]; linarith
        linarith
      have Pd := (((((hasDerivAt_id x).div_const ((2.2:ℝ)^n)).const_sub 1).log w).const_add (0.784 + 1.66*(n-0.085))).div_const n
      have h := ((hasDerivAt_log x0.ne').neg).sub Pd
      refine h.congr_deriv ?_
      have e1 : 1 - id x/(2.2:ℝ)^n = ((2.2:ℝ)^n - x)/(2.2:ℝ)^n := by simp only [id_eq]; rw [sub_div, div_self Cp.ne']
      rw [e1]
      have := Cp.ne'
      have := Cq.ne'
      have := x0.ne'
      have := np.ne'
      field_simp
      ring
    refine monotoneOn_of_hasDerivWithinAt_nonneg (f' := fun x => 1/(n * ((2.2:ℝ)^n - x)) - 1/x) (convex_Icc _ _)
      (fun x hx => (dd x hx).continuousAt.continuousWithinAt) (fun x hx => (dd x (interior_subset hx)).hasDerivWithinAt)
      (fun x hx => ?_)
    have h := interior_subset hx
    have x0 : 0 < x := by linarith [h.1]
    have Cq : 0 < (2.2:ℝ)^n - x := by linarith [C.1, h.2]
    have le : n * ((2.2:ℝ)^n - x) ≤ x := by
      have := mul_le_mul n1 (show (2.2:ℝ)^n - x ≤ 0.753 by linarith [C.2, h.1]) Cq.le (by norm_num : (0:ℝ) ≤ 0.10)
      linarith [h.1]
    have := one_div_le_one_div_of_le (mul_pos np Cq) le
    linarith
  have m := mono ⟨h0, h.trans h1⟩ ⟨h0.trans h, h1⟩ h
  simp only [] at m
  have q0 : 0 < q := by linarith
  have q0' : 0 < q' := by linarith
  have e : ∀ x : ℝ, 0 < x → 0.429 * (0.430 / x) * exp (- s10t_Phi n x)
      = (0.429 * 0.430) * exp (-log x - s10t_Phi n x) := by
    intro x x0
    rw [sub_eq_add_neg (-log x), exp_add, exp_neg (log x), exp_log x0]; ring
  rw [e q q0, e q' q0']
  exact mul_le_mul_of_nonneg_left (exp_le_exp.2 m) (by norm_num)

set_option maxHeartbeats 400000 in
/-- after a downward arrival at `p` past `s = .44`, `q < .418` -/
theorem s10t_height {a b : ℝ} {φ : ℝ → ℝ} (hb : 0 < b) (hab : b < a) (hs : a + b < 1) (p : Pr a b φ)
    (ha : 0.90 ≤ a) (ha' : a ≤ 0.93) {τ t₀ t : ℝ} (hτ : 0.13 < Pp a b (dens φ) (τ + log 0.44))
    (h0 : τ + log 0.44 ≤ t₀) (hP : Pp a b (dens φ) t₀ ≤ (1-a)/1.30) (ht : t₀ ≤ t) :
    Qp a b (dens φ) t < 0.418 := by
  set P := Pp a b (dens φ) with hPd
  set q := Qp a b (dens φ) with hqd
  set n := 1 - a with hn
  have n0 : 0.07 ≤ n := by linarith
  have n1 : n ≤ 0.10 := by linarith
  have bn : b < n := by linarith
  have np : 0 < n := by linarith
  have b1 : b ≤ 0.10 := by linarith
  set pp := n/1.30 with hpp
  have pp1 : pp ≤ 0.07693 := by rw [hpp, div_le_iff₀ (by norm_num)]; linarith
  have cP : Continuous P := continuous_iff_continuousAt.2 fun x => (PQ_deriv hb hab hs p x).1.continuousAt
  have cq : Continuous q := continuous_iff_continuousAt.2 fun x => (PQ_deriv hb hab hs p x).2.1.continuousAt
  have A := fun x => adm hb hab hs p x
  have P0 : ∀ x, 0 < P x := fun x => (A x).P0
  have q0 : ∀ x, 0 < q x := fun x => (A x).Q0
  have M4 : ∀ x, (Mt (dens φ) 1 x) ^ n ≤ 1.15 := fun x => by
    refine (rpow_le_rpow (A x).M0.le (A x).M4 np.le).trans ?_
    refine (rpow_le_rpow_of_exponent_le (by norm_num) n1).trans ?_
    refine s10t_pow_le (by norm_num) (by norm_num) ?_
    have e : log 4 = 2 * log 2 := by rw [show (4:ℝ) = 2^2 by norm_num, log_pow]; norm_num
    have h2 := log_two_lt_d9
    have l : (0.1390:ℝ) ≤ log 1.15 := s10t_le_log (by rw [abs_of_nonneg (by norm_num)]; norm_num)
      (by rw [abs_of_nonneg (by norm_num : (0:ℝ) ≤ 0.1390)]; norm_num)
    rw [e]; linarith
  -- the first arrival
  set s₀ := τ + log 0.44 with hs₀
  have ppt : pp < P s₀ := by linarith
  obtain ⟨ta, taI, Pta, Pab⟩ := ps_first (f := fun x => -P x) cP.neg (x := s₀) (y := t₀) (M := -pp) h0
    (by linarith) (by linarith)
  have Pta' : P ta = pp := by linarith
  have gta : 1 - sl a (dens φ) ta ≤ b := by
    have d := (PQ_deriv hb hab hs p ta).1
    have lt : s₀ < ta := by
      rcases lt_or_eq_of_le taI.1 with h | h
      · exact h
      · rw [← h] at Pta'; linarith
    have h := s10t_dleft (f := fun x => -P x) d.neg lt (fun r hr => by
      have := Pab r hr; linarith)
    have e : 0 ≤ -(P ta * (1 - sl a (dens φ) ta - b)) := h
    rw [Pta'] at e
    have pp0 : 0 < pp := div_pos np (by norm_num)
    by_contra c
    have := mul_pos pp0 (show 0 < 1 - sl a (dens φ) ta - b by linarith [not_le.1 c])
    linarith
  have Wle : ∀ x, q x ≥ 0.339 → q x ≤ 0.5 → P x ≤ 0.1175 → sl b (dens φ) x ≤ 0.134 := by
    intro x c c' Px
    have u0 : 0 < sl a (dens φ) x := lt_of_lt_of_le (A x).w0 (A x).wu
    have h := s10t_wP ha hb b1 (P0 x) (q0 x) (by linarith) u0 (A x).u1.le (A x).wP
    have r := s10t_rp (q0 x) (by norm_num : (0:ℝ) < 1.128) (le_trans (by norm_num : (1:ℝ) ≤ 0.339 * 1.128^9)
      (mul_le_mul_of_nonneg_right c (by norm_num)))
    have := mul_le_mul Px r (rpow_nonneg (q0 x).le _) (by norm_num : (0:ℝ) ≤ 0.1175)
    exact h.trans (this.trans (by norm_num))
  have q5 : ∀ x, q x ≤ 0.5 := fun x => by
    have c2 := (A x).Q2
    have e : min ((4:ℝ)^a) 2 = 2 := by
      refine min_eq_right ?_
      have h1 : (4:ℝ)^((1:ℝ)/2) ≤ (4:ℝ)^a := rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
      have h2 : (4:ℝ)^((1:ℝ)/2) = 2 := by
        rw [show (4:ℝ) = 2^(2:ℕ) by norm_num, one_div]; exact pow_rpow_inv_natCast (by norm_num) (by norm_num)
      linarith
    rw [e] at c2
    exact c2.trans (by norm_num)
  have qta : q ta < 0.339 := by
    by_contra c
    have c' := not_lt.1 c
    have w := Wle ta c' (q5 ta) (by rw [Pta']; linarith)
    have I := (A ta).I1
    have u1 := (A ta).u1
    have g0 : 0 ≤ 1 - sl a (dens φ) ta := by linarith
    have h1 := mul_le_mul_of_nonneg_right (M4 ta) g0
    have h2 := mul_le_mul c' (show 0.866 ≤ 2 - sl a (dens φ) ta - sl b (dens φ) ta by linarith) (by norm_num) (q0 ta).le
    linarith
  by_contra con
  have con' := not_lt.1 con
  obtain ⟨s, sI, qs, qle⟩ := ps_first (f := q) cq (x := ta) (y := t) (M := 0.418) (taI.2.trans ht) (by linarith) con'
  have tas : ta < s := by
    rcases lt_or_eq_of_le sI.1 with h | h
    · exact h
    · rw [← h] at qs; linarith
  have ws : sl b (dens φ) s ≤ n := by
    have d := (PQ_deriv hb hab hs p s).2.1
    have h := s10t_dleft (f := q) d tas (fun r hr => by rw [qs]; exact qle r hr)
    rw [← hqd, qs] at h
    by_contra c
    have := mul_neg_of_pos_of_neg (show (0:ℝ) < 0.418 by norm_num) (show 1 - a - sl b (dens φ) s < 0 by linarith [not_le.1 c])
    linarith
  set pc := n * (2*n) ^ (-b) with hpc
  have n2 : (0:ℝ) < 2*n := by linarith
  have pc0 : 0 < pc := mul_pos np (rpow_pos_of_pos n2 _)
  have Wpc : pc * (2 * pc) ^ (b / (1 - b)) = n := by
    have b1' : 1 - b ≠ 0 := by linarith
    have e1 : 2 * pc = (2*n) ^ (1 - b) := by
      rw [show (1:ℝ) - b = 1 + -b by ring, rpow_add n2, rpow_one, hpc]; ring
    have e2 : (2 * pc) ^ (b / (1 - b)) = (2*n) ^ b := by
      rw [e1, ← rpow_mul n2.le]; congr 1; field_simp
    rw [e2, hpc, mul_assoc, ← rpow_add n2, neg_add_cancel, rpow_zero, mul_one]
  have pc1 : pc ≤ 1.175 * n := by
    have h1 : (2*n) ^ (-b) ≤ 1.175 := by
      have h2 : (2*n) ^ (-b) ≤ (2*n) ^ (-n) := rpow_le_rpow_of_exponent_ge n2 (by linarith) (by linarith)
      refine h2.trans (s10t_pow_le n2 (by norm_num) ?_)
      have e : log (2*n) = log (10*n) - log 5 := by
        rw [← log_div (by linarith) (by norm_num)]; congr 1; ring
      have l1 : 1 - (10*n)⁻¹ ≤ log (10*n) := one_sub_inv_le_log_of_pos (by linarith)
      have l5 : log 5 ≤ (1.6095:ℝ) := by
        have e5 : log 5 = 2 * log 2 + log 1.25 := by
          have e4 : log 4 = 2 * log 2 := by rw [show (4:ℝ) = 2^2 by norm_num, log_pow]; norm_num
          rw [← e4, ← log_mul (by norm_num) (by norm_num)]; norm_num
        have a' : log 1.25 ≤ (0.22315:ℝ) := s10t_log_le (by rw [abs_of_nonneg (by norm_num)]; norm_num) (by norm_num)
          (by rw [abs_of_nonneg (by norm_num : (0:ℝ) ≤ 0.22315)]; norm_num)
        have := log_two_lt_d9
        rw [e5]; linarith
      have la : (0.161:ℝ) ≤ log 1.175 := s10t_le_log (by rw [abs_of_nonneg (by norm_num)]; norm_num)
        (by rw [abs_of_nonneg (by norm_num : (0:ℝ) ≤ 0.161)]; norm_num)
      have h3 := mul_le_mul_of_nonneg_left l1 np.le
      have h4 : n * (1 - (10*n)⁻¹) = n - 0.1 := by have := np.ne'; field_simp; ring
      have h5 := mul_le_mul_of_nonneg_left l5 np.le
      rw [e]; linarith
    have := mul_le_mul_of_nonneg_left h1 np.le
    rw [hpc]; linarith
  have pc2 : pc ≤ 0.1175 := by linarith
  have Ps : P s ≤ pc := by
    by_contra c
    have c' := not_le.1 c
    have h1 := (A s).Pw
    have h2 : pc * (2 * pc) ^ (b / (1 - b)) < P s * (2 * P s) ^ (b / (1 - b)) :=
      mul_lt_mul c' (rpow_le_rpow (by linarith) (by linarith) (div_nonneg hb.le (by linarith)))
        (rpow_pos_of_pos (by linarith) _) (P0 s).le
    rw [Wpc] at h2
    linarith
  set L := log 8 with hL
  have e8 : log 8 = 3 * log 2 := by rw [show (8:ℝ) = 2^3 by norm_num, log_pow]; norm_num
  have L0 : 0 ≤ L := log_nonneg (by norm_num)
  have Lb : 2.0794 ≤ L ∧ L ≤ 2.0795 := by
    have := log_two_gt_d9
    have := log_two_lt_d9
    rw [hL, e8]; constructor <;> linarith
  -- the height before `s`
  have anti : Antitone fun x => log (q x) - (1 - a) * x := by
    refine antitone_of_hasDerivAt_nonpos (f' := fun x => -sl b (dens φ) x) (fun x => ps_dlogq hb hab hs p x) (fun x => ?_)
    have := (A x).w0
    simp only [Pi.zero_apply]; linarith
  have qlow : ∀ r, s - L ≤ r → r ≤ s → 0.339 ≤ q r := by
    intro r r1 r2
    have h := anti r2
    simp only [] at h
    rw [qs, ← hn] at h
    have h2 : n * (s - r) ≤ 0.20795 := by
      have := mul_le_mul n1 (show s - r ≤ 2.0795 by linarith [Lb.2]) (by linarith) (by norm_num : (0:ℝ) ≤ 0.10)
      linarith
    have l1 : log 0.339 ≤ log 0.418 - 0.20795 := by
      have a' : log (0.339/0.418) ≤ (-0.2090:ℝ) := s10t_log_le (by rw [abs_neg, abs_of_nonneg (by norm_num)]; norm_num)
        (by norm_num) (by rw [abs_neg, abs_of_nonneg (by norm_num : (0:ℝ) ≤ 0.2090)]; norm_num)
      rw [log_div (by norm_num) (by norm_num)] at a'
      linarith
    have e : n * (s - r) = n * s - n * r := by ring
    exact (log_le_log_iff (by norm_num) (q0 r)).1 (by linarith)
  have tas8 : ta < s - L := by
    by_contra c
    have := qlow ta (not_lt.1 c) sI.1
    linarith
  have qup : ∀ r, ta ≤ r → r ≤ s → q r ≤ 0.418 := fun r h1 h2 => qle r ⟨h1, h2⟩
  have gro : ∀ r, s - L ≤ r → r ≤ s → P r ≤ pc → 0.26 ≤ 1 - sl a (dens φ) r - b := by
    intro r r1 r2 Pr'
    have qr := qlow r r1 r2
    have qr' := qup r (by linarith) r2
    have w := Wle r qr (by linarith) (Pr'.trans pc2)
    have I := (A r).I1
    have u1 := (A r).u1
    have g0 : 0 ≤ 1 - sl a (dens φ) r := by linarith
    have h1 := mul_le_mul_of_nonneg_right (M4 r) g0
    have h2 := mul_le_mul_of_nonneg_left (show 0.866 + (1 - sl a (dens φ) r) ≤ 2 - sl a (dens φ) r - sl b (dens φ) r by linarith)
      (q0 r).le
    have h3 := mul_le_mul_of_nonneg_right qr (show 0 ≤ 0.866 + (1 - sl a (dens φ) r) by linarith)
    linarith
  have Pback : ∀ r, s - L ≤ r → r ≤ s → P r ≤ pc := by
    intro r r1 r2
    by_contra c
    have c' := not_le.1 c
    obtain ⟨r', r'I, Pr', Pab'⟩ := ps_first (f := fun x => -P x) cP.neg (x := r) (y := s) (M := -pc) r2
      (by linarith) (by linarith)
    have Pr'' : P r' = pc := by linarith
    have lt : r < r' := by
      rcases lt_or_eq_of_le r'I.1 with h | h
      · exact h
      · rw [← h] at Pr''; linarith
    have d := (PQ_deriv hb hab hs p r').1
    have h := s10t_dleft (f := fun x => -P x) d.neg lt (fun x hx => by
      have := Pab' x hx; linarith)
    have e : 0 ≤ -(P r' * (1 - sl a (dens φ) r' - b)) := h
    have g := gro r' (by linarith) r'I.2 Pr''.le
    rw [Pr''] at e
    have := mul_pos pc0 (show 0 < 1 - sl a (dens φ) r' - b by linarith)
    linarith
  have P8 : P (s - L) < pp := by
    have mono : MonotoneOn (fun x => log (P x) - 0.26 * x) (Icc (s - L) s) := by
      have dd : ∀ x, HasDerivAt (fun x => log (P x) - 0.26 * x) (1 - sl a (dens φ) x - b - 0.26) x := by
        intro x
        have h := ((PQ_deriv hb hab hs p x).1.log (P0 x).ne').sub ((hasDerivAt_id x).const_mul 0.26)
        refine h.congr_deriv ?_
        rw [← hPd, mul_div_cancel_left₀ _ (P0 x).ne']; ring
      refine monotoneOn_of_hasDerivWithinAt_nonneg (f' := fun x => 1 - sl a (dens φ) x - b - 0.26) (convex_Icc _ _)
        (fun x _ => (dd x).continuousAt.continuousWithinAt) (fun x _ => (dd x).hasDerivWithinAt) (fun x hx => ?_)
      have h := interior_subset hx
      have := gro x h.1 h.2 (Pback x h.1 h.2)
      linarith
    have m := mono ⟨le_rfl, by linarith⟩ ⟨by linarith, le_rfl⟩ (by linarith)
    simp only [] at m
    have lp : log (P s) ≤ log pc := log_le_log (P0 s) Ps
    have lpc : log pc ≤ log 1.175 + log n := by
      rw [← log_mul (by norm_num) np.ne']; exact log_le_log pc0 pc1
    have l1 : log 1.175 + log 1.30 < 0.26 * L := by
      have a' : log (1.175 * 1.30) ≤ (0.4237:ℝ) := s10t_log_le (by rw [abs_of_nonneg (by norm_num)]; norm_num)
        (by norm_num) (by rw [abs_of_nonneg (by norm_num : (0:ℝ) ≤ 0.4237)]; norm_num)
      rw [log_mul (by norm_num) (by norm_num)] at a'
      linarith [Lb.1]
    have epp : log pp = log n - log 1.30 := by rw [hpp, log_div np.ne' (by norm_num)]
    have e : 0.26 * s - 0.26 * (s - L) = 0.26 * L := by ring
    have pp0 : 0 < pp := div_pos np (by norm_num)
    exact (log_lt_log_iff (P0 _) pp0).1 (by linarith)
  obtain ⟨t₁, -, V⟩ := ps_visit hb hab hs p (L := pp) (t := s - L) (s := ta) tas8.le (by rw [← hPd, Pta']) (by rw [← hPd]; exact P8)
  have q8 : q (s - L) ≤ 0.418 := qup _ tas8.le (by linarith)
  have E := s10_entry hb hab hs p ha ha' (t₁ := t₁) (t := s - L) V (by rw [← hqd]; linarith)
  rw [← hqd, ← hn] at E
  have q8l := qlow (s - L) le_rfl (by linarith)
  have w8 := (A (s - L)).w0
  have PU : s10_U n (q (s - L)) ≤ P (s - L) * sl a (dens φ) (s - L) := by
    refine E.trans ?_
    unfold ps_Z
    rw [← hPd, ← hqd]
    refine mul_le_mul_of_nonneg_left ?_ (P0 _).le
    have C := s10t_C n0 n1
    have T0 : 0 ≤ ps_Tq a (q (s - L)) := by
      unfold ps_Tq; rw [← hn]
      exact div_nonneg (q0 _).le (by linarith [C.1])
    have D0 : 0 ≤ (1.35 + 0.60 * ps_Tq a (q (s - L))) * ps_Tq a (q (s - L)) :=
      mul_nonneg (by linarith) T0
    have := mul_nonneg D0 w8.le
    linarith
  have Ear := ps_earlier hb hab hs p (L := 2.270) (Or.inl ⟨n0, by linarith, by norm_num, by norm_num⟩) s
  rw [← hPd, ← hqd, ← hL, qs] at Ear
  -- the lower bound for the earlier height
  set W := P s * (2 * P s) ^ (b / (1 - b)) with hW
  have W0 : 0 ≤ W := mul_nonneg (P0 s).le (rpow_nonneg (by linarith [P0 s]) _)
  have back := ps_qback hb hab hs p s (L := L) (W := W) L0 W0 (A s).Pw
  have eL : exp (-L) = 1/8 := by rw [exp_neg, hL, exp_log (by norm_num), one_div]
  rw [← hqd, qs, eL, ← hn, show (1:ℝ) - 1/8 = 0.875 by norm_num] at back
  have back' : 0.418 * exp (-(n * L)) / (1 - 0.875 * W) ≤ q (s - L) := back
  have rat := s10t_ratio n0 n1 hb bn (P0 s) Ps Wpc
  simp only [] at rat
  rw [← hW, Wpc, ← hL] at rat
  have eql : 0.418 * exp (-(n * L)) / (1 - 0.875 * n) = s10t_l n := rfl
  rw [eql] at rat
  have Wn : W ≤ n := (A s).Pw.trans ws
  have dW : 0 < 1 - 0.875 * W := by linarith
  set QL := 0.418 * exp (-(n * L)) / (1 - 0.875 * W) with hQL
  have QL0 : 0.33 ≤ QL := by
    have h : 0.81 ≤ exp (-(n * L)) := by
      have h1 : n * L ≤ 0.20795 := by
        have := mul_le_mul n1 Lb.2 L0 (by norm_num : (0:ℝ) ≤ 0.10); linarith
      refine le_trans ?_ (exp_le_exp.2 (neg_le_neg h1))
      have := add_one_le_exp (-0.20795:ℝ)
      have h2 := (abs_le.1 (s10t_exp_sum (a := -0.20795) (by rw [abs_neg, abs_of_nonneg (by norm_num)]; norm_num))).1
      rw [abs_neg, abs_of_nonneg (by norm_num : (0:ℝ) ≤ 0.20795)] at h2
      norm_num at h2 ⊢
      linarith
    have m := mul_le_mul_of_nonneg_left h (show (0:ℝ) ≤ 0.418 by norm_num)
    rw [hQL, le_div_iff₀ dW]
    linarith
  have U1 := s10t_Umono n0 n1 QL0 back' q8
  have U2 : 0.429 * (0.430 / q (s - L)) * exp (- s10t_Phi n (q (s - L))) ≤ s10_U n (q (s - L)) := by
    rw [s10t_U_eq np (by linarith), max_eq_right (by linarith : (0.24:ℝ) ≤ q (s - L))]
    have g : 0 ≤ s10t_gex (q (s - L)) := by
      unfold s10t_gex
      exact add_nonneg (mul_nonneg (by norm_num) (by linarith)) (mul_nonneg (by norm_num) (sq_nonneg _))
    exact mul_le_mul_of_nonneg_left (exp_le_exp.2 (by linarith))
      (mul_nonneg (by norm_num) (div_nonneg (by norm_num) (q0 _).le))
  have U3 := U1.trans (U2.trans PU)
  have price := s10t_height_price n0 n1
  set Ul := 0.429 * (0.430 / s10t_l n) * exp (- s10t_Phi n (s10t_l n)) with hUl
  set Uq := 0.429 * (0.430 / QL) * exp (- s10t_Phi n QL) with hUq
  have e8b : exp (-(b * L)) * exp (b * L) = 1 := by rw [← exp_add, neg_add_cancel, exp_zero]
  -- `p_c 8^b ≤ n (4/n)^n`
  have pcb : pc * exp (b * L) ≤ n * exp (n * log (4/n)) := by
    have e : pc * exp (b * L) = n * exp (b * log (4/n)) := by
      have h1 : (2*n) ^ (-b) = exp (-(b * log (2*n))) := by rw [rpow_def_of_pos n2]; congr 1; ring
      have h2 : log (4/n) = L - log (2*n) := by
        rw [hL, ← log_div (by norm_num) n2.ne']; congr 1; field_simp; ring
      rw [hpc, h1, h2, mul_assoc, ← exp_add]; congr 2; ring
    rw [e]
    refine mul_le_mul_of_nonneg_left (exp_le_exp.2 (mul_le_mul_of_nonneg_right bn.le (log_nonneg ?_))) np.le
    rw [le_div_iff₀ np]; linarith
  have e1 : (1 : ℝ) - 2.270 * 0.418 = 0.05114 := by norm_num
  rw [e1] at Ear
  have h1 : 0.9 * exp (-(b * L)) * Uq ≤ P s * 0.05114 :=
    le_trans (mul_le_mul_of_nonneg_left U3 (mul_nonneg (by norm_num) (exp_pos _).le)) Ear
  have h2 : 0.9 * Uq ≤ exp (b * L) * (P s * 0.05114) := by
    have := mul_le_mul_of_nonneg_left h1 (exp_pos (b * L)).le
    have e : exp (b * L) * (0.9 * exp (-(b * L)) * Uq) = 0.9 * Uq * (exp (-(b * L)) * exp (b * L)) := by ring
    rw [e, e8b, mul_one] at this
    exact this
  rw [div_le_div_iff₀ pc0 (P0 s)] at rat
  have h3 := mul_le_mul_of_nonneg_left h2 pc0.le
  have h4 := mul_le_mul_of_nonneg_left rat (show (0:ℝ) ≤ 0.9 by norm_num)
  have h5 : 0.9 * Ul * P s ≤ pc * exp (b * L) * 0.05114 * P s := by linarith
  have h6 := le_of_mul_le_mul_right h5 (P0 s)
  have h7 := mul_le_mul_of_nonneg_right pcb (show (0:ℝ) ≤ 0.05114 by norm_num)
  linarith

end
end Smol1
