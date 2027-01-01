import Pos.S06b
import Pos.S06c
import Pos.Pass1
/-! S06, part d: ASCENT-END, the second passage and the past bound. -/
open MeasureTheory Set Filter Topology Real Bio.smoluchowski_self_similar_uniqueness
namespace Smol1
noncomputable section

lemma s06_wlim {a b c : ℝ} {φ : ℝ → ℝ} (hb : 0 < b) (hab : b < a) (hs : a + b < 1) (p : Pr a b φ) (c0 : 0 < c) :
    ∀ᶠ t in atBot, sl b (dens φ) t ≤ c := by
  have P := p.wp
  have := P.sfin
  have ib := ad_mom (p := 1 + b) hb hab hs P (by linarith) (by linarith)
  set ν := dens φ with hν
  set I : ℝ := Tm ν (1 + b) 0 with hI
  have I0 : 0 < I := Tm_pos P le_rfl ib
  have Ie : I = ∫ x, x ^ (1 + b) ∂ν := by simp [hI, Tm]
  have lim : Tendsto (fun t : ℝ => Tm ν (1 + b) (exp t)) atBot (𝓝 I) := by
    rw [Ie]
    refine tendsto_integral_filter_of_dominated_convergence (fun x => x ^ (1 + b))
      (.of_forall fun t => ?_) (.of_forall fun t => ?_) ib (.of_forall fun x => ?_)
    · exact (exp_int P.pos (exp_pos t).le ib).aestronglyMeasurable
    · filter_upwards [P.pos] with x hx
      have h0 : 0 ≤ x ^ (1 + b) := rpow_nonneg hx.le _
      rw [norm_of_nonneg (mul_nonneg h0 (exp_pos _).le)]
      exact mul_le_of_le_one_right h0 (exp_le_one_iff.2 (neg_nonpos.2 (mul_pos (exp_pos t) hx).le))
    · have h : Tendsto (fun t : ℝ => exp (-(exp t * x))) atBot (𝓝 1) := by
        have := ((tendsto_exp_atBot.mul_const x).neg).rexp
        simpa using this
      simpa using h.const_mul (x ^ (1 + b))
  have ev : ∀ᶠ t in atBot, (1 - c) * I < Tm ν (1 + b) (exp t) :=
    lim.eventually (eventually_gt_nhds (by nlinarith))
  filter_upwards [ev] with t ht
  have s0 := exp_pos t
  have B0 := ra_tr_pos P s0 ib
  have Tm0 := Tm_pos P s0.le ib
  have le : Tr ν b (exp t) ≤ exp t * I := by
    rw [Ie, ← integral_const_mul]
    refine integral_mono_ae (ra_tr_int P.pos s0.le ib) (ib.const_mul _) ?_
    filter_upwards [P.pos] with x (hx : 0 < x)
    have h : k0 (exp t * x) ≤ exp t * x := by
      have := add_one_le_exp (-(exp t * x))
      unfold k0; linarith
    refine (mul_le_mul_of_nonneg_right h (rpow_nonneg hx.le _)).trans_eq ?_
    rw [rpow_add hx, rpow_one]; ring
  have e : sl b ν t = 1 - exp t * Tm ν (1 + b) (exp t) / Tr ν b (exp t) := rfl
  rw [e]
  have : (1 - c) ≤ exp t * Tm ν (1 + b) (exp t) / Tr ν b (exp t) := by
    rw [le_div_iff₀ B0]
    rcases le_or_gt c 1 with h | h
    · have h1 := mul_le_mul_of_nonneg_left le (sub_nonneg.2 h)
      have h2 := mul_le_mul_of_nonneg_left ht.le s0.le
      linarith
    · have : (1 - c) * Tr ν b (exp t) ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (by linarith) B0.le
      linarith [mul_pos s0 Tm0]
  linarith

set_option maxHeartbeats 400000 in
/-- `H - L` at the row's ends and its convexity (ASCENT-END §2, row two) -/
lemma s06_HL {b : ℝ} (b0 : 0 < b) (b1 : b ≤ 0.06) :
    1 / 0.937 * log (0.943 / ((1 + 0.937 * (1.65 * b)) * (0.943 - 0.937 * (0.270 + 0.32 * (0.06 - b)))))
      - 1.65 * b * log ((0.270 + 0.32 * (0.06 - b)) * (1 + 0.937 * (1.65 * b)) / (1.65 * b * 0.943))
    < 0.94 * log ((1 - 0.4) / (1 - (0.614 - 2.20 * b))) - 0.06 * log ((0.614 - 2.20 * b) / 0.4) - 0.0015 := by
  set F : ℝ → ℝ := fun b => 1 / 0.937 * (log 0.943 - log (1 + 1.54605 * b) - log (0.6720196 + 0.29984 * b))
      - 1.65 * b * (log (0.2892 - 0.32 * b) + log (1 + 1.54605 * b) - log 0.943)
      + (1.65 * log 1.65 * b + 1.65 * (b * log b))
      - (0.94 * (log 0.6 - log (0.386 + 2.2 * b)) - 0.06 * (log (0.614 - 2.2 * b) - log 0.4) - 0.0015) with hF
  have cont : ContinuousOn F (Icc 0 0.06) := by
    have c1 : ContinuousOn (fun b : ℝ => log (1 + 1.54605 * b)) (Icc 0 0.06) :=
      ContinuousOn.log (by fun_prop) (fun x hx => by have := hx.1; linarith : ∀ x ∈ Icc (0:ℝ) 0.06, 1 + 1.54605 * x ≠ 0)
    have c2 : ContinuousOn (fun b : ℝ => log (0.6720196 + 0.29984 * b)) (Icc 0 0.06) :=
      ContinuousOn.log (by fun_prop) (fun x hx => by have := hx.1; linarith : ∀ x ∈ Icc (0:ℝ) 0.06, 0.6720196 + 0.29984 * x ≠ 0)
    have c3 : ContinuousOn (fun b : ℝ => log (0.2892 - 0.32 * b)) (Icc 0 0.06) :=
      ContinuousOn.log (by fun_prop) (fun x hx => by have := hx.2; linarith : ∀ x ∈ Icc (0:ℝ) 0.06, 0.2892 - 0.32 * x ≠ 0)
    have c4 : ContinuousOn (fun b : ℝ => log (0.386 + 2.2 * b)) (Icc 0 0.06) :=
      ContinuousOn.log (by fun_prop) (fun x hx => by have := hx.1; linarith : ∀ x ∈ Icc (0:ℝ) 0.06, 0.386 + 2.2 * x ≠ 0)
    have c5 : ContinuousOn (fun b : ℝ => log (0.614 - 2.2 * b)) (Icc 0 0.06) :=
      ContinuousOn.log (by fun_prop) (fun x hx => by have := hx.2; linarith : ∀ x ∈ Icc (0:ℝ) 0.06, 0.614 - 2.2 * x ≠ 0)
    have c6 : ContinuousOn (fun b : ℝ => b * log b) (Icc 0 0.06) := Real.continuous_mul_log.continuousOn
    rw [hF]
    exact (((continuousOn_const.mul ((continuousOn_const.sub c1).sub c2)).sub
        ((continuousOn_const.mul continuousOn_id).mul ((c3.add c1).sub continuousOn_const))).add
        ((continuousOn_const.mul continuousOn_id).add (continuousOn_const.mul c6))).sub
        (((continuousOn_const.mul (continuousOn_const.sub c4)).sub
          (continuousOn_const.mul (c5.sub continuousOn_const))).sub continuousOn_const)
  set F1 : ℝ → ℝ := fun b => -0.32 / (0.6720196 + 0.29984 * b)
      - 1.65 * (log (0.2892 - 0.32 * b) + log (1 + 1.54605 * b) - log 0.943)
      + 0.528 * b / (0.2892 - 0.32 * b) + 1.65 * log 1.65 + 1.65 * log b
      + 2.068 / (0.386 + 2.2 * b) - 0.132 / (0.614 - 2.2 * b) with hF1
  set F2 : ℝ → ℝ := fun b => 0.32 * 0.29984 / (0.6720196 + 0.29984 * b) ^ 2
      + 1.056 / (0.2892 - 0.32 * b) + 0.528 * 0.32 * b / (0.2892 - 0.32 * b) ^ 2
      + 1.65 / (b * (1 + 1.54605 * b))
      - 4.5496 / (0.386 + 2.2 * b) ^ 2 - 0.2904 / (0.614 - 2.2 * b) ^ 2 with hF2
  have d1 : ∀ x ∈ Ioo (0:ℝ) 0.06, HasDerivAt F (F1 x) x := by
    intro x hx
    have x0 := hx.1
    have n1 : 1 + 1.54605 * x ≠ 0 := by linarith
    have n2 : 0.6720196 + 0.29984 * x ≠ 0 := by linarith
    have n3 : 0.2892 - 0.32 * x ≠ 0 := by linarith [hx.2]
    have n4 : 0.386 + 2.2 * x ≠ 0 := by linarith
    have n5 : 0.614 - 2.2 * x ≠ 0 := by linarith [hx.2]
    have i := hasDerivAt_id x
    have l1 := ((i.const_mul 1.54605).const_add 1).log n1
    have l2 := ((i.const_mul 0.29984).const_add 0.6720196).log n2
    have l3 := ((i.const_mul 0.32).const_sub 0.2892).log n3
    have l4 := ((i.const_mul 2.2).const_add 0.386).log n4
    have l5 := ((i.const_mul 2.2).const_sub 0.614).log n5
    have h := (((((l1.const_sub (log 0.943)).sub l2).const_mul (1 / 0.937)).sub
        ((i.const_mul 1.65).mul ((l3.add l1).sub_const (log 0.943)))).add
        ((i.const_mul (1.65 * log 1.65)).add ((hasDerivAt_mul_log x0.ne').const_mul 1.65))).sub
        ((((l4.const_sub (log 0.6)).const_mul 0.94).sub
          ((l5.sub_const (log 0.4)).const_mul 0.06)).sub_const 0.0015)
    refine h.congr_deriv ?_
    rw [hF1]; simp only [id, Pi.add_apply]
    have e : 1 / 0.937 * (-(1.54605 * 1 / (1 + 1.54605 * x)) - 0.29984 * 1 / (0.6720196 + 0.29984 * x))
        = -1.65 / (1 + 1.54605 * x) - 0.32 / (0.6720196 + 0.29984 * x) := by ring
    have e2 : 1.65 * x * (-(0.32 * 1) / (0.2892 - 0.32 * x) + 1.54605 * 1 / (1 + 1.54605 * x))
        = -(0.528 * x / (0.2892 - 0.32 * x)) + 1.65 - 1.65 / (1 + 1.54605 * x) := by
      field_simp; ring
    rw [e, e2]; ring
  have d2 : ∀ x ∈ Ioo (0:ℝ) 0.06, HasDerivAt F1 (F2 x) x := by
    intro x hx
    have x0 := hx.1
    have n1 : 1 + 1.54605 * x ≠ 0 := by linarith
    have n2 : 0.6720196 + 0.29984 * x ≠ 0 := by linarith
    have n3 : 0.2892 - 0.32 * x ≠ 0 := by linarith [hx.2]
    have n4 : 0.386 + 2.2 * x ≠ 0 := by linarith
    have n5 : 0.614 - 2.2 * x ≠ 0 := by linarith [hx.2]
    have i := hasDerivAt_id x
    have a1 := (i.const_mul 1.54605).const_add 1
    have a2 := (i.const_mul 0.29984).const_add 0.6720196
    have a3 := (i.const_mul 0.32).const_sub 0.2892
    have a4 := (i.const_mul 2.2).const_add 0.386
    have a5 := (i.const_mul 2.2).const_sub 0.614
    have h := ((((((((hasDerivAt_const x (-0.32:ℝ)).div a2 n2).sub
        ((((a3.log n3).add (a1.log n1)).sub_const (log 0.943)).const_mul 1.65)).add
        ((i.const_mul 0.528).div a3 n3)).add_const (1.65 * log 1.65)).add
        ((hasDerivAt_log x0.ne').const_mul 1.65)).add
        ((hasDerivAt_const x (2.068:ℝ)).div a4 n4)).sub ((hasDerivAt_const x (0.132:ℝ)).div a5 n5))
    refine h.congr_deriv ?_
    rw [hF2]; simp only [id]
    have e : 1.65 / (x * (1 + 1.54605 * x)) = 1.65 * x⁻¹ - 1.65 * (1.54605 * 1 / (1 + 1.54605 * x)) := by
      have := x0.ne'
      field_simp; ring
    rw [e]
    have := x0.ne'
    generalize 1 + 1.54605 * x = A1 at n1 ⊢
    generalize 0.6720196 + 0.29984 * x = A2 at n2 ⊢
    have e3 : (0.528 * 1 * (0.2892 - 0.32 * x) - 0.528 * x * -(0.32 * 1)) / (0.2892 - 0.32 * x) ^ 2
        = 0.528 / (0.2892 - 0.32 * x) + 0.528 * 0.32 * x / (0.2892 - 0.32 * x) ^ 2 := by
      generalize hA : 0.2892 - 0.32 * x = A at n3 ⊢
      field_simp; ring
    try rw [e3]
    generalize 0.2892 - 0.32 * x = A3 at n3 ⊢
    generalize 0.386 + 2.2 * x = A4 at n4 ⊢
    generalize 0.614 - 2.2 * x = A5 at n5 ⊢
    field_simp
    ring
  have F20 : ∀ x ∈ Ioo (0:ℝ) 0.06, 0 ≤ F2 x := by
    intro x hx
    have x0 := hx.1
    have x1 := hx.2
    have t1 : 4.5496 / (0.386 + 2.2 * x) ^ 2 + 0.2904 / (0.614 - 2.2 * x) ^ 2 ≤ 1.65 / (x * (1 + 1.54605 * x)) := by
      have p : 0 < x * (1 + 1.54605 * x) := mul_pos x0 (by linarith)
      have u : x * (1 + 1.54605 * x) ≤ 0.06 * 1.092763 :=
        mul_le_mul x1.le (by linarith) (by linarith) (by norm_num)
      have A : 4.5496 / (0.386 + 2.2 * x) ^ 2 * (x * (1 + 1.54605 * x)) ≤ 1.2 := by
        rw [div_mul_eq_mul_div, div_le_iff₀ (pow_pos (by linarith) _)]
        have h : x * (1 + 1.54605 * x) ≤ x * 1.092763 := mul_le_mul_of_nonneg_left (by linarith) x0.le
        nlinarith only [h, x0, x1, sq_nonneg (x - 0.06)]
      have B : 0.2904 / (0.614 - 2.2 * x) ^ 2 * (x * (1 + 1.54605 * x)) ≤ 0.1 := by
        have h : 0.2904 / (0.614 - 2.2 * x) ^ 2 ≤ 0.2904 / 0.482 ^ 2 :=
          div_le_div_of_nonneg_left (by norm_num) (by norm_num) (pow_le_pow_left₀ (by norm_num) (by linarith) 2)
        exact (mul_le_mul h u p.le (by norm_num)).trans (by norm_num)
      rw [le_div_iff₀ p]
      linarith only [A, B]
    have t2 : 0 ≤ 0.32 * 0.29984 / (0.6720196 + 0.29984 * x) ^ 2 := div_nonneg (by norm_num) (sq_nonneg _)
    have t3 : 0 ≤ 1.056 / (0.2892 - 0.32 * x) := div_nonneg (by norm_num) (by linarith)
    have t4 : 0 ≤ 0.528 * 0.32 * x / (0.2892 - 0.32 * x) ^ 2 := div_nonneg (by linarith) (sq_nonneg _)
    rw [hF2]; simp only
    linarith only [t1, t2, t3, t4]
  have cv : ConvexOn ℝ (Icc 0 0.06) F := by
    refine convexOn_of_hasDerivWithinAt2_nonneg (f' := F1) (f'' := F2) (convex_Icc _ _) cont
      (fun x hx => ?_) (fun x hx => ?_) (fun x hx => ?_)
    · rw [interior_Icc] at hx; exact (d1 x hx).hasDerivWithinAt
    · rw [interior_Icc] at hx; exact (d2 x hx).hasDerivWithinAt
    · rw [interior_Icc] at hx; exact F20 x hx
  have F00 : F 0 < 0 := by
    have e : F 0 = 1 / 0.937 * log (0.943 / 0.6720196) - 0.94 * log (0.6 / 0.386) + 0.06 * log (0.614 / 0.4) + 0.0015 := by
      rw [hF, log_div (by norm_num : (0.943:ℝ) ≠ 0) (by norm_num),
        log_div (by norm_num : (0.6:ℝ) ≠ 0) (by norm_num), log_div (by norm_num : (0.614:ℝ) ≠ 0) (by norm_num)]
      simp only [mul_zero, add_zero, zero_mul, sub_zero, log_one]
      ring
    have a1 := s06_lg (y := 0.943 / 0.6720196) (by norm_num)
    have a2 := s06_lg (y := 0.6 / 0.386) (by norm_num)
    have a3 := s06_lg (y := 0.614 / 0.4) (by norm_num)
    norm_num only at a1 a2 a3
    rw [e]
    norm_num only
    linarith only [a1.2, a2.1, a3.2]
  have F06 : F 0.06 < 0 := by
    have e : F 0.06 = 1 / 0.937 * log (0.943 / (1.092763 * 0.6900100))
        - 0.099 * log (0.27 * 1.092763 / (0.099 * 0.943))
        - 0.94 * log (0.6 / 0.518) + 0.06 * log (0.482 / 0.4) + 0.0015 := by
      have n1 : (1 + 1.54605 * 0.06 : ℝ) = 1.092763 := by norm_num
      have n2 : (0.6720196 + 0.29984 * 0.06 : ℝ) = 0.6900100 := by norm_num
      have n3 : (0.2892 - 0.32 * 0.06 : ℝ) = 0.27 := by norm_num
      have n4 : (0.386 + 2.2 * 0.06 : ℝ) = 0.518 := by norm_num
      have n5 : (0.614 - 2.2 * 0.06 : ℝ) = 0.482 := by norm_num
      have n6 : (0.099:ℝ) = 1.65 * 0.06 := by norm_num
      rw [hF]; simp only [n1, n2, n3, n4, n5]
      rw [log_div (by norm_num : (0.943:ℝ) ≠ 0) (by norm_num), log_mul (by norm_num : (1.092763:ℝ) ≠ 0) (by norm_num),
        log_div (by norm_num : (0.27 * 1.092763:ℝ) ≠ 0) (by norm_num), log_mul (by norm_num : (0.27:ℝ) ≠ 0) (by norm_num),
        log_mul (by norm_num : (0.099:ℝ) ≠ 0) (by norm_num), log_div (by norm_num : (0.6:ℝ) ≠ 0) (by norm_num),
        log_div (by norm_num : (0.482:ℝ) ≠ 0) (by norm_num), n6, log_mul (by norm_num : (1.65:ℝ) ≠ 0) (by norm_num)]
      ring
    have a1 := s06_lg (y := 0.943 / (1.092763 * 0.6900100)) (by norm_num)
    have a2 := s06_lg (y := 0.27 * 1.092763 / (0.099 * 0.943) / 2) (by norm_num)
    have a3 := s06_lg (y := 0.6 / 0.518) (by norm_num)
    have a4 := s06_lg (y := 0.482 / 0.4) (by norm_num)
    have e2 : log (0.27 * 1.092763 / (0.099 * 0.943)) = log 2 + log (0.27 * 1.092763 / (0.099 * 0.943) / 2) := by
      rw [← log_mul two_ne_zero (by norm_num)]; congr 1; ring
    have l2 := Real.log_two_gt_d9
    norm_num only at a1 a2 a3 a4 e2
    rw [e]
    norm_num only
    rw [e2]
    linarith only [a1.2, a2.1, a3.1, a4.2, l2]
  have Fb : F b < 0 := by
    have t0 : 0 ≤ (0.06 - b) / 0.06 := div_nonneg (by linarith) (by norm_num)
    have t1 : 0 ≤ b / 0.06 := div_nonneg b0.le (by norm_num)
    have h := cv.2 (x := 0) (y := 0.06) (left_mem_Icc.2 (by norm_num)) (right_mem_Icc.2 (by norm_num)) t0 t1 (by ring)
    have e : (0.06 - b) / 0.06 * 0 + b / 0.06 * 0.06 = b := by ring
    simp only [smul_eq_mul, e] at h
    have m1 := mul_le_mul_of_nonneg_left F00.le t0
    have m2 : b / 0.06 * F 0.06 < 0 := mul_neg_of_pos_of_neg (div_pos b0 (by norm_num)) F06
    linarith
  have n1 : 1 + 0.937 * (1.65 * b) = 1 + 1.54605 * b := by ring
  have n2 : 0.943 - 0.937 * (0.270 + 0.32 * (0.06 - b)) = 0.6720196 + 0.29984 * b := by ring
  have n3 : 0.270 + 0.32 * (0.06 - b) = 0.2892 - 0.32 * b := by ring
  have n4 : 1 - (0.614 - 2.20 * b) = 0.386 + 2.2 * b := by ring
  have n5 : (1:ℝ) - 0.4 = 0.6 := by norm_num
  have p1 : (1 + 1.54605 * b) ≠ 0 := by linarith
  have p2 : (0.6720196 + 0.29984 * b) ≠ 0 := by linarith
  have p3 : (0.2892 - 0.32 * b) ≠ 0 := by linarith
  have p4 : (0.386 + 2.2 * b) ≠ 0 := by linarith
  have p5 : (0.614 - 2.2 * b) ≠ 0 := by linarith
  have e5 : (0.614 - 2.20 * b) = 0.614 - 2.2 * b := by ring
  rw [n1, n2, n3, n4, n5, e5, log_div (by norm_num : (0.943:ℝ) ≠ 0) (mul_ne_zero p1 p2), log_mul p1 p2,
    log_div (mul_ne_zero p3 p1) (mul_ne_zero (mul_ne_zero (by norm_num) b0.ne') (by norm_num)), log_mul p3 p1,
    log_mul (mul_ne_zero (by norm_num) b0.ne') (by norm_num), log_mul (by norm_num) b0.ne',
    log_div (by norm_num) p4, log_div p5 (by norm_num)]
  simp only [hF] at Fb
  linarith only [Fb]

/-- ASCENT-END §2, second row: `P < M` everywhere -/
lemma s06_peak {a b : ℝ} {φ : ℝ → ℝ} (hb : 0 < b) (hab : b < a) (hs : a + b < 1) (p : Pr a b φ)
    (ha : 0.94 ≤ a) (ha' : a ≤ 0.95) (t : ℝ) : Pp a b (dens φ) t < 0.614 - 2.20 * b := by
  have n0 : 0.05 ≤ 1 - a := by linarith
  have n1 : 1 - a ≤ 0.06 := by linarith
  have bn : b < 1 - a := by linarith
  have b1 : b ≤ 0.06 := by linarith
  have m : 0 < 1 - b := by linarith
  have Wb := s06_W40 hb.le b1
  set Q : ℝ := 0.270 + 0.32 * (0.06 - b) with hQ
  have Q0 : 0 < Q := by rw [hQ]; linarith
  have Qu : Q ≤ 0.2892 := by rw [hQ]; linarith
  set M : ℝ := 0.614 - 2.20 * b with hM
  have M0 : 0.482 ≤ M := by rw [hM]; linarith
  have M1 : M < 1 := by rw [hM]; linarith
  have main := ps_peak hb hab hs p (v := 0.4) (M := M) (P1 := 0.435) (P2 := 0.44) (ρ := 0.0045)
    (μ := 1.65 * b) (T := 0.943) (α := 0.937) (Q := Q) (w1 := 0.3943) (e1 := 1/9) (loss := 0.0015)
  refine main (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by linarith) M1 Q0 (by norm_num)
    (by linarith) (by norm_num) Wb.1 (by norm_num) ?_ ?_ (by linarith) ?_ (by norm_num) (by norm_num) (by linarith)
    ?_ ?_ (by norm_num) (fun t ht => ?_) ?_ t
  · rw [div_le_iff₀ m]; linarith
  · have h : (0.99:ℝ) ≤ (2 * 0.4 / (1 - 0.3943 / 3)) ^ (1 / 9 : ℝ) := by
      have e : (0.99:ℝ) = ((0.99:ℝ) ^ 9) ^ (1 / 9 : ℝ) := by
        rw [← rpow_natCast, ← rpow_mul (by norm_num)]; norm_num
      rw [e]
      exact rpow_le_rpow (by norm_num) (by norm_num) (by norm_num)
    linarith
  · rw [le_div_iff₀ (by norm_num)]; linarith
  · rw [div_le_iff₀ (by positivity), hQ]
    nlinarith only [hb, b1]
  · intro x hx
    set r : ℝ := (1 - a) / (1 - b) with hr
    have r0 : 0.05 ≤ r := by rw [hr, le_div_iff₀ m]; linarith
    have r1 : r ≤ 0.06 / 0.94 := by
      rw [hr, div_le_div_iff₀ m (by norm_num)]; linarith
    have x0 := hx.1
    have x1 : x ≤ 0.2892 := hx.2.trans Qu
    have lv : log (0.4:ℝ) = -(log 2 + log 1.25) := by
      have e : (0.4:ℝ) = (2 * 1.25)⁻¹ := by norm_num
      rw [e, log_inv, log_mul (by norm_num) (by norm_num)]
    have a1 := s06_lg (y := 1.25) (by norm_num)
    norm_num only at a1
    have l2a := Real.log_two_gt_d9
    have l2b := Real.log_two_lt_d9
    have lb : -0.9163 ≤ log (0.4:ℝ) ∧ log (0.4:ℝ) ≤ -0.9162 := by
      have e : log (1.25:ℝ) = log (5/4) := by norm_num
      rw [lv, e]; constructor <;> linarith [a1.1, a1.2]
    -- value at `N / (1 - N)`
    have vN : 0.943 ≤ (0.4:ℝ) ^ ((0.06:ℝ) / 0.94) := by
      rw [rpow_def_of_pos (by norm_num), ← exp_log (show (0:ℝ) < 0.943 by norm_num)]
      refine exp_le_exp.2 ?_
      have e : log (0.943:ℝ) = -log (1000/943) := by rw [← log_inv]; norm_num
      have a := s06_lg (y := 1000/943) (by norm_num)
      norm_num only at a
      rw [e]
      have : (0.06:ℝ) / 0.94 = 3/47 := by norm_num
      rw [this]
      linarith [a.1, lb.1]
    set δ : ℝ := 0.06 / 0.94 - r with hδ
    have δ0 : 0 ≤ δ := by rw [hδ]; linarith
    have er : (0.4:ℝ) ^ r = (0.4:ℝ) ^ ((0.06:ℝ) / 0.94) * exp (-(δ * log 0.4)) := by
      rw [rpow_def_of_pos (by norm_num : (0:ℝ) < 0.4), rpow_def_of_pos (by norm_num : (0:ℝ) < 0.4), ← exp_add, hδ]
      ring_nf
    have e1 := add_one_le_exp (-(δ * log 0.4))
    have h1 : 0.9162 * δ ≤ -(δ * log 0.4) := by
      have := mul_le_mul_of_nonneg_left lb.2 δ0
      linarith
    have h2 : (0.4:ℝ) ^ ((0.06:ℝ) / 0.94) + 0.943 * (0.9162 * δ) ≤ (0.4:ℝ) ^ r := by
      rw [er]
      have g : 1 + 0.9162 * δ ≤ exp (-(δ * log 0.4)) := by linarith
      have := mul_le_mul_of_nonneg_left g (le_trans (by norm_num) vN)
      have h3 := mul_le_mul_of_nonneg_right vN (show 0 ≤ 0.9162 * δ by linarith)
      linarith
    have h4 : δ * x ≤ 0.943 * (0.9162 * δ) := by
      have := mul_le_mul_of_nonneg_left x1 δ0
      linarith
    have h5 : (1 - 0.06 / 0.94) * x ≤ 0.937 * x := mul_le_mul_of_nonneg_right (by norm_num) x0
    have h6 : (1 - r) * x = (1 - 0.06 / 0.94) * x + δ * x := by rw [hδ]; ring
    linarith
  · have h := s06_height hb hab hs p ha ha' t ht
    rw [hQ]; linarith
  · have h := s06_HL hb b1
    rw [← hQ, ← hM] at h
    have e : 0.943 / ((1 + 0.937 * (1.65 * b)) * (0.943 - 0.937 * Q)) = 0.943 / ((1 + 0.937 * (1.65 * b)) * (0.943 - 0.937 * Q)) := rfl
    refine h.trans_le ?_
    have l1 : 0 ≤ log (M / 0.4) + log ((1 - 0.4) / (1 - M)) := by
      have x1 : 0 ≤ log (M / 0.4) := log_nonneg (by rw [le_div_iff₀ (by norm_num)]; linarith)
      have x2 : 0 ≤ log ((1 - 0.4) / (1 - M)) := by
        refine log_nonneg ?_
        rw [le_div_iff₀ (by linarith)]; linarith
      linarith
    have x2 : 0 ≤ log ((1 - 0.4) / (1 - M)) := by
      refine log_nonneg ?_
      rw [le_div_iff₀ (by linarith)]; linarith
    have x1 : 0 ≤ log (M / 0.4) := log_nonneg (by rw [le_div_iff₀ (by norm_num)]; linarith)
    have h1 := mul_le_mul_of_nonneg_right (show 0.94 ≤ 1 - (1 - a) by linarith) x2
    have h2 := mul_le_mul_of_nonneg_right n1 x1
    linarith

/-- ASCENT-END §3: `w ≤ 1.25 P` -/
lemma s06_past {a b : ℝ} {φ : ℝ → ℝ} (hb : 0 < b) (hab : b < a) (hs : a + b < 1) (p : Pr a b φ)
    (ha : 0.94 ≤ a) (ha' : a ≤ 0.95) (t : ℝ) : sl b (dens φ) t ≤ 1.25 * Pp a b (dens φ) t := by
  have b1 : b ≤ 0.06 := by linarith
  set c : ℝ := 1.25 * (0.614 - 2.20 * b) with hc
  have c1 : c < 1 - b := by rw [hc]; linarith
  have c0 : 0 < c := by rw [hc]; linarith
  have G0 : 0 < Gamma (2 - b) := Gamma_pos_of_pos (by linarith)
  have G1 : 1 - b / 2 ≤ Gamma (2 - b) := by
    have h := (ps_Gb (b := b) hb.le (by linarith)).2
    have e : exp (lG (2 - b)) = Gamma (2 - b) := exp_log G0
    have h1 := add_one_le_exp (lG (2 - b))
    rw [e] at h1
    linarith
  have key : 1 - c ≤ 1.25 * (1 - c - b) * Gamma (2 - b) := by
    have h1 : 1 - c ≤ 1.25 * (1 - c - b) * (1 - b / 2) := by
      rw [hc]; nlinarith only [hb, b1]
    exact h1.trans (mul_le_mul_of_nonneg_left G1 (by linarith))
  have lt : ∀ t, sl b (dens φ) t < c := by
    intro t
    by_contra h
    push Not at h
    obtain ⟨x, hx⟩ := eventually_atBot.1 (s06_wlim (c := c) hb hab hs p c0)
    have cw : Continuous (sl b (dens φ)) :=
      continuous_iff_continuousAt.2 fun t => (PQ_deriv hb hab hs p t).2.2.continuousAt
    have xt : min x t ≤ t := min_le_right _ _
    obtain ⟨τ, hτ, e, le⟩ := ps_first cw xt (hx _ (min_le_left _ _)) h
    have all : ∀ s ≤ τ, sl b (dens φ) s ≤ c := by
      intro s hs'
      rcases le_total s (min x t) with k | k
      · exact hx s (k.trans (min_le_left _ _))
      · exact le s ⟨k, hs'⟩
    have main := s06_wP hb hab hs p τ c1 all
    rw [e] at main
    have pk := s06_peak hb hab hs p ha ha' τ
    have h1 : (1 - c) * Pp a b (dens φ) τ < (1 - c) * (0.614 - 2.20 * b) :=
      mul_lt_mul_of_pos_left pk (by linarith)
    have h2 := mul_le_mul_of_nonneg_left key (show 0 ≤ 0.614 - 2.20 * b by linarith)
    have e' : (0.614 - 2.20 * b) * (1.25 * (1 - c - b) * Gamma (2 - b)) = c * (1 - c - b) * Gamma (2 - b) := by
      rw [hc]; ring
    linarith
  have main := s06_wP hb hab hs p t c1 (fun s _ => (lt s).le)
  have bc : 0 < 1 - c - b := by linarith
  have P0 := (adm hb hab hs p t).P0
  have h1 : (1 - c) * Pp a b (dens φ) t ≤ 1.25 * (1 - c - b) * Gamma (2 - b) * Pp a b (dens φ) t :=
    mul_le_mul_of_nonneg_right key P0.le
  have h2 : sl b (dens φ) t * ((1 - c - b) * Gamma (2 - b)) ≤ 1.25 * Pp a b (dens φ) t * ((1 - c - b) * Gamma (2 - b)) := by
    linarith
  exact le_of_mul_le_mul_right h2 (mul_pos bc G0)
end
end Smol1
