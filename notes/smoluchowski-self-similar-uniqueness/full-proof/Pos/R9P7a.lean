import Pos.R9P6
/-! R9.6: the shift cost, the bound on `τ`, the last polynomial and small helpers, for `q ≤ .30`. -/
open Set Real
namespace Smol1
noncomputable section
set_option linter.unusedVariables false

/-- the shift cost up to `.25` -/
lemma r9p_cost25 {a b q w τ γ J X : ℝ} (q0 : 0 < q) (q25 : q ≤ 0.25) (q30 : q ≤ 0.30) (w0 : 0 < w) (w1 : w ≤ 1)
    (τ0 : 0 < τ) (X0 : 0 ≤ X) (X1 : X ≤ 1) (X177 : 1.77 * q ≤ X) (ha' : a ≤ 2 / 3)
    (dn19 : 1 / 3 ≤ sqrt ((a - b) * (1 - a))) (J606 : sqrt ((a - b) * (1 - a)) * (0.606 + X) ≤ J)
    (two : 2 * γ = J + (1 - X) * ((1 - a) - w)) (τw : w ≤ sqrt q * τ) :
    2 * max (0.06 - γ) 0 ≤ 0.16 * w * τ := by
  have rhs0 : 0 ≤ 0.16 * w * τ := mul_nonneg (mul_nonneg (by norm_num) w0.le) τ0.le
  have c1 : 0.12 - 2 * γ ≤ (1 - X) * w - 0.41 := by
    have h1 := mul_le_mul_of_nonneg_right dn19 (show 0 ≤ 0.606 + X by linarith)
    have h2 := mul_le_mul_of_nonneg_left (show 1/3 ≤ 1 - a by linarith) (show 0 ≤ 1 - X by linarith)
    rw [two]
    linarith only [h1, h2, J606]
  have c2 : (1 - X) * w - 0.41 ≤ (1 - X) ^ 2 * w ^ 2 / (4 * 0.41) := by
    rw [le_div_iff₀ (by norm_num)]
    nlinarith only [sq_nonneg ((1 - X) * w - 0.82)]
  have c3 : (1 - X) ^ 2 * w ^ 2 / (4 * 0.41) ≤ 0.16 * w * τ := by
    obtain ⟨t, ht⟩ : ∃ t, t = sqrt q := ⟨_, rfl⟩
    have t0 : 0 < t := by rw [ht]; exact sqrt_pos.2 q0
    have eq : q = t ^ 2 := by rw [ht, sq_sqrt q0.le]
    have t5 : t ≤ 0.5 := by rw [ht, sqrt_le_left (by norm_num)]; norm_num; linarith
    rw [← ht] at τw
    have tX : t * (1 - X) ^ 2 ≤ 0.22 := by
      have h1 : (1 - X) ^ 2 ≤ (1 - 1.77 * t ^ 2) ^ 2 :=
        pow_le_pow_left₀ (by linarith) (by rw [← eq]; linarith) 2
      refine (mul_le_mul_of_nonneg_left h1 t0.le).trans ?_
      have hq : 0 ≤ -3.1329 * t ^ 3 - 2.1053088 * t ^ 2 + 2.4789243648 * t + 1.9035181154304 := by
        have h2 : t ^ 2 ≤ 0.25 := by nlinarith only [t0, t5]
        have h3 : t ^ 3 ≤ 0.125 := by
          have := mul_le_mul_of_nonneg_right h2 t0.le
          linarith only [this, t5]
        linarith only [h2, h3, t0]
      have p := mul_nonneg (sq_nonneg (t - 0.336)) hq
      linarith only [p, t5]
    rw [div_le_iff₀ (by norm_num)]
    have h1 := mul_le_mul_of_nonneg_left τw (mul_nonneg (by norm_num : (0:ℝ) ≤ 0.16 * 1.64) w0.le)
    have h2 := mul_le_mul_of_nonneg_right tX (sq_nonneg w)
    have h3 : t * ((1 - X) ^ 2 * w ^ 2) ≤ t * (0.16 * w * τ * (4 * 0.41)) := by
      have := sq_nonneg w
      linarith only [h1, h2, this]
    exact le_of_mul_le_mul_left h3 t0
  rcases le_total (0.06 - γ) 0 with c | c
  · rw [max_eq_right c, mul_zero]; exact rhs0
  · rw [max_eq_left c]; linarith

set_option maxHeartbeats 400000 in
/-- the shift cost from `.25` to `.30` -/
lemma r9p_cost30 {a b q w τ γ J X x e : ℝ} (s1 : sqrt q ≤ 0.5478) (τw : w ≤ sqrt q * τ)
    (two : 2 * γ = J + (1 - X) * ((1 - a) - w)) (ha' : a ≤ 2 / 3) (a0 : 0 < a) (w0 : 0 < w) (w1 : w ≤ 1)
    (τ0 : 0 < τ) (x0 : 0 ≤ x) (x1 : x ≤ 1) (X0 : 0 ≤ X) (X1 : X ≤ 1) (X44 : 0.4425 ≤ X)
    (d3 : 3 * (a - b) = (1 + x) * (1 - 1.5 * e)) (n3 : 3 * (1 - a) = 1 + 3 * e) (e0 : 0 ≤ e) (e1 : e ≤ 1 / 15)
    (Jsam : 2 * (sqrt ((a - b) * (1 - a)) * sqrt X) ≤ J) :
    2 * max (0.06 - γ) 0 ≤ 0.035 * (1 - x) * w * τ := by
  have y0 : 0 ≤ 1 - x := by linarith
  have rhs0 : 0 ≤ 0.035 * (1 - x) * w * τ :=
    mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) y0) w0.le) τ0.le
  have dx : sqrt ((1 + x) * X) ≤ 3 * (sqrt ((a - b) * (1 - a)) * sqrt X) := by
    have h1 : sqrt (1 + x) ≤ 3 * sqrt ((a - b) * (1 - a)) := by
      rw [show (3:ℝ) * sqrt ((a - b) * (1 - a)) = sqrt (3 ^ 2 * ((a - b) * (1 - a))) by
        rw [sqrt_mul (by norm_num : (0:ℝ) ≤ 3 ^ 2), sqrt_sq (by norm_num : (0:ℝ) ≤ 3)]]
      refine sqrt_le_sqrt ?_
      have e9 : 3 ^ 2 * ((a - b) * (1 - a)) = (3 * (a - b)) * (3 * (1 - a)) := by ring
      rw [e9, d3, n3]
      have h2 := mul_le_mul_of_nonneg_left (show 1 ≤ (1 - 1.5 * e) * (1 + 3 * e) by
        have := mul_nonneg e0 (show 0 ≤ 1.5 - 4.5 * e by linarith)
        linarith only [this]) (show 0 ≤ 1 + x by linarith)
      linarith only [h2]
    rw [sqrt_mul (by linarith)]
    have := mul_le_mul_of_nonneg_right h1 (sqrt_nonneg X)
    linarith
  have two' : (2/3) * sqrt ((1 + x) * X) + (1 - X) * ((1 - a) - w) ≤ 2 * γ := by
    rw [two]; linarith
  rcases le_total (0.06 - γ) 0 with c | c
  · rw [max_eq_right c, mul_zero]; exact rhs0
  rw [max_eq_left c]
  rcases le_or_gt 0.25 x with x25 | x25
  · exfalso
    have s1 : 0.743 ≤ sqrt ((1 + x) * X) := by
      refine le_sqrt_of_sq_le ?_
      have := mul_le_mul (show 1.25 ≤ 1 + x by linarith) X44 (by norm_num) (by linarith)
      norm_num at this ⊢; linarith
    have h1 : -((1 - X) * a) ≤ (1 - X) * ((1 - a) - w) := by
      rw [← mul_neg]
      exact mul_le_mul_of_nonneg_left (by linarith) (by linarith)
    have h2 := mul_le_mul (show 1 - X ≤ 0.5575 by linarith) ha' a0.le (by norm_num)
    linarith
  · have A1' : 0.12 - 2 * γ ≤ 0.12 - (2/3) * sqrt ((1 + x) * X) + (1 - X) * (w - 1/3) := by
      have h1 := mul_le_mul_of_nonneg_left (show 1/3 ≤ 1 - a by linarith) (show 0 ≤ 1 - X by linarith)
      linarith
    have sm : sqrt ((1 + x) * 0.4425) ≤ sqrt ((1 + x) * X) :=
      sqrt_le_sqrt (mul_le_mul_of_nonneg_left X44 (by linarith))
    have sm2 : 0.665 * (1 + 0.47 * x) ≤ sqrt ((1 + x) * 0.4425) := by
      refine le_sqrt_of_sq_le ?_
      have := mul_nonneg x0 (show 0 ≤ 0.25 - x by linarith)
      nlinarith only [this, x0, x25]
    have at9 : 0.12 - (2/3) * sqrt ((1 + x) * X) + (1 - X) * (0.90 - 1/3) ≤ 0 := by
      linarith [mul_nonneg (show (0:ℝ) ≤ 0.665 by norm_num) x0]
    have at1 : 0.12 - (2/3) * sqrt ((1 + x) * X) + (1 - X) * (1 - 1/3) ≤ 0.049 - 0.19 * x := by
      linarith
    have w9 : 0.90 < w := by
      by_contra h
      have h' := not_lt.1 h
      have := mul_le_mul_of_nonneg_left (show w - 1/3 ≤ 0.90 - 1/3 by linarith) (show 0 ≤ 1 - X by linarith)
      have z : 0.06 - γ ≤ 0 := by linarith
      have : 0.06 - γ = 0 := le_antisymm z c
      have g0 : 0.12 - 2 * γ = 0 := by linarith
      have strict : 0.12 - (2/3) * sqrt ((1 + x) * X) + (1 - X) * (0.90 - 1/3) < 0 := by
        linarith [mul_nonneg (show (0:ℝ) ≤ 0.665 by norm_num) x0]
      linarith
    have aff : 0.12 - 2 * γ ≤ (0.049 - 0.19 * x) * w := by
      refine A1'.trans ?_
      have m0 : 0 ≤ 0.049 - 0.19 * x := by linarith
      set c9 := 0.12 - (2/3) * sqrt ((1 + x) * X) + (1 - X) * (0.90 - 1/3) with hc9
      clear_value c9
      set c10 := 0.12 - (2/3) * sqrt ((1 + x) * X) + (1 - X) * (1 - 1/3) with hc10
      clear_value c10
      have e : 0.12 - (2/3) * sqrt ((1 + x) * X) + (1 - X) * (w - 1/3)
          = (10 * (1 - w)) * c9 + (10 * w - 9) * c10 := by rw [hc9, hc10]; ring
      rw [e]
      have h1 := mul_nonpos_of_nonneg_of_nonpos (show 0 ≤ 10 * (1 - w) by linarith) at9
      have h2 := mul_le_mul_of_nonneg_left at1 (show 0 ≤ 10 * w - 9 by linarith)
      have h3 := mul_le_mul_of_nonneg_right (show 10 * w - 9 ≤ w by linarith) m0
      linarith only [h1, h2, h3]
    have τ9 : 1.64 ≤ τ := by
      have h1 : sqrt q ≤ 0.5478 := s1
      have h2 := mul_le_mul_of_nonneg_right h1 τ0.le
      linarith
    have fin : (0.049 - 0.19 * x) * w ≤ 0.035 * (1 - x) * w * τ := by
      have h1 : 0.049 - 0.19 * x ≤ 0.035 * (1 - x) * τ := by
        have := mul_le_mul_of_nonneg_left τ9 (show 0 ≤ 0.035 * (1 - x) by linarith)
        linarith
      have := mul_le_mul_of_nonneg_right h1 w0.le
      linarith only [this]
    linarith

set_option maxHeartbeats 400000 in
/-- `τ` from `.25` to `.30` -/
lemma r9p_tlow {q x : ℝ} (q0 : 0 < q) (q30 : q ≤ 0.30) (x0 : 0 ≤ x) (x1 : x ≤ 1) :
    (0.35 - 0.30 * x) * (q / 0.30) ^ 2 ≤ r9Tx q x := by
  have q46 : q ≤ 0.46 := by linarith
  have q44 : q / 0.44 = (q / 0.30) * (0.30 / 0.44) := by field_simp
  have r0 : 0 < q / 0.30 := div_pos q0 (by norm_num)
  have r1 : q / 0.30 ≤ 1 := by rw [div_le_one (by norm_num)]; exact q30
  have T0l : (1 - 0.04 * x) / (0.925 * (2 + x)) * (q / 0.44) ^ (1 + x) ≤ r9Tx q x := by
    unfold r9Tx
    refine le_mul_of_one_le_right (mul_nonneg (div_nonneg (by linarith) (by linarith))
      (rpow_nonneg (div_nonneg q0.le (by norm_num)) _)) ?_
    have c := r9p_cube q0.le q46
    have k0 : 0 ≤ (q / 0.44) ^ 3 := pow_nonneg (div_nonneg q0.le (by norm_num)) 3
    have p1 : 0 ≤ (0.25 + 0.06 * x) * (q / 0.44) ^ 3 := mul_nonneg (by linarith) k0
    have p2 : (0.25 + 0.06 * x) * (q / 0.44) ^ 3 ≤ 0.31 * 1.1427 :=
      mul_le_mul (by linarith) c k0 (by norm_num)
    exact one_le_rpow_of_pos_of_le_one_of_nonpos (by linarith) (by linarith) (by linarith)
  refine le_trans ?_ T0l
  have pw : (q / 0.30) ^ 2 * (0.30 / 0.44) ^ (1 + x) ≤ (q / 0.44) ^ (1 + x) := by
    rw [q44, mul_rpow r0.le (by norm_num)]
    refine mul_le_mul_of_nonneg_right ?_ (rpow_nonneg (by norm_num) _)
    rw [← rpow_natCast]
    exact rpow_le_rpow_of_exponent_ge r0 r1 (by push_cast; linarith)
  refine le_trans ?_ (mul_le_mul_of_nonneg_left pw (div_nonneg (by linarith) (by linarith)))
  have main30 : 0.35 - 0.30 * x ≤ (1 - 0.04 * x) / (0.925 * (2 + x)) * (0.30 / 0.44) ^ (1 + x) := by
    have p44 : (0:ℝ) < 0.30 / 0.44 := by norm_num
    have l : -0.384 ≤ log (0.30 / 0.44) := by
      rw [le_log_iff_exp_le p44, show (-0.384:ℝ) = -(0.384) by norm_num, exp_neg,
        inv_le_comm₀ (exp_pos _) p44]
      have := sum_le_exp_of_nonneg (show (0:ℝ) ≤ 0.384 by norm_num) 6
      refine le_trans ?_ this
      norm_num [Finset.sum_range_succ, Nat.factorial]
    have pow : 0.30 / 0.44 * exp (-(0.384 * x)) ≤ (0.30 / 0.44) ^ (1 + x) := by
      rw [rpow_add p44, rpow_one]
      refine mul_le_mul_of_nonneg_left ?_ p44.le
      rw [rpow_def_of_pos p44, exp_le_exp]
      have := mul_le_mul_of_nonneg_right l x0
      linarith
    have half : exp (-(x / 2)) * (1 + x / 2) ≤ 1 := by
      have h := mul_le_mul_of_nonneg_left (add_one_le_exp (x / 2)) (exp_pos (-(x / 2))).le
      rw [← exp_add, neg_add_cancel, exp_zero] at h
      linarith
    have taylor : 1 - 0.884 * x + 0.26 * x ^ 2 ≤ exp (-(0.884 * x)) := by
      have b := (abs_le.1 (exp_bound (x := -(0.884 * x)) (by
        rw [abs_neg, abs_of_nonneg (by linarith)]; linarith) (n := 5) (by norm_num))).1
      rw [abs_neg, abs_of_nonneg (by linarith : (0:ℝ) ≤ 0.884 * x)] at b
      norm_num [Finset.sum_range_succ, Nat.factorial] at b
      have x4n := pow_nonneg x0 4
      have x54 : x ^ 5 ≤ x ^ 4 := pow_le_pow_of_le_one x0 x1 (by norm_num)
      have x32 : x ^ 3 ≤ x ^ 2 := pow_le_pow_of_le_one x0 x1 (by norm_num)
      linarith only [b, x4n, x54, x32, sq_nonneg x]
    have split : exp (-(0.884 * x)) = exp (-(x / 2)) * exp (-(0.384 * x)) := by
      rw [← exp_add]; congr 1; ring
    have low : (1 - 0.884 * x + 0.26 * x ^ 2) * (1 + x / 2) ≤ exp (-(0.384 * x)) := by
      have h1 := mul_le_mul_of_nonneg_right taylor (show 0 ≤ 1 + x / 2 by linarith)
      rw [split] at h1
      have h2 := mul_le_mul_of_nonneg_right half (exp_pos (-(0.384 * x))).le
      linarith only [h1, h2]
    have x2 : 0 < 0.925 * (2 + x) := by linarith
    refine le_trans ?_ (mul_le_mul_of_nonneg_left pow (div_nonneg (by linarith) x2.le))
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left low p44.le)
      (div_nonneg (by linarith) x2.le))
    have e : (1 - 0.04 * x) / (0.925 * (2 + x)) * (0.30 / 0.44 * ((1 - 0.884 * x + 0.26 * x ^ 2) * (1 + x / 2)))
        = (1 - 0.04 * x) * (1 - 0.884 * x + 0.26 * x ^ 2) * (0.30 / 0.44 / (0.925 * 2)) := by
      have : 2 + x ≠ 0 := by linarith
      field_simp
    rw [e]
    have t0 : 0 ≤ 1 - 0.884 * x + 0.26 * x ^ 2 := by
      nlinarith only [sq_nonneg (x - 1), x0, x1]
    have c1 : 0.353 * (1 - 0.884 * x + 0.26 * x ^ 2)
        ≤ (1 - 0.04 * x) * (1 - 0.884 * x + 0.26 * x ^ 2) * (0.30 / 0.44 / (0.925 * 2)) := by
      have h1 : 0.353 ≤ (1 - 0.04 * x) * (0.30 / 0.44 / (0.925 * 2)) := by norm_num; linarith
      have := mul_le_mul_of_nonneg_right h1 t0
      linarith only [this]
    refine le_trans ?_ c1
    nlinarith only [sq_nonneg (x - 0.065), x0]
  have := mul_le_mul_of_nonneg_right main30 (sq_nonneg (q / 0.30))
  linarith only [this]

set_option maxHeartbeats 400000 in
/-- the final polynomial from `.25` to `.30` -/
lemma r9p_final {q x : ℝ} (q25 : 0.25 ≤ q) (q30 : q ≤ 0.30) (x0 : 0 ≤ x) (x1 : x ≤ 1) :
    0 < (0.60 + 0.65 * x) * (0.5 - 0.943 * q + 0.474 * x - 0.06 * x ^ 2)
      - 0.68 * q * (0.60 + 0.65 * x) ^ 2 + 5/12 - min (0.505 + 0.25 * x) (0.54 + 0.14 * x)
      - 0.74 * x / 3 + 0.09 * q * x + (0.125 + 0.725 * x) * ((0.35 - 0.30 * x) * (q / 0.30) ^ 2) := by
  have q0 : 0 < q := by linarith
  have l1 : min (0.505 + 0.25 * x) (0.54 + 0.14 * x) ≤ 0.505 + 0.25 * x := min_le_left _ _
  have l2 : min (0.505 + 0.25 * x) (0.54 + 0.14 * x) ≤ 0.54 + 0.14 * x := min_le_right _ _
  have at30 : 0 < 0.10057 + 0.509645 * x - 0.03159 * x ^ 2 - 0.039 * x ^ 3 + 5/12
      - min (0.505 + 0.25 * x) (0.54 + 0.14 * x) - 0.74 * x / 3 := by
    have p := mul_nonneg x0 (show 0 ≤ 1 - x by linarith)
    have p2 := mul_nonneg p x0
    rcases le_or_gt x 0.32 with c | c
    · have := mul_nonneg x0 (show 0 ≤ 0.32 - x by linarith)
      nlinarith only [l1, this, p, p2, x0, c]
    · have := mul_nonneg (show 0 ≤ x - 0.32 by linarith) (show 0 ≤ 1 - x by linarith)
      nlinarith only [l2, this, p, p2, c, x1]
  have W : (0.125 + 0.725 * x) * (0.35 - 0.30 * x) ≤ 0.099 := by
    nlinarith only [sq_nonneg (x - 0.5), x0, x1]
  have slope : 0 ≤ (0.943 * (0.60 + 0.65 * x) + 0.68 * (0.60 + 0.65 * x) ^ 2 - 0.09 * x)
      - (0.125 + 0.725 * x) * (0.35 - 0.30 * x) * (q + 0.30) / 0.09 := by
    have h1 : (0.125 + 0.725 * x) * (0.35 - 0.30 * x) * (q + 0.30) ≤ 0.099 * 0.6 :=
      mul_le_mul W (by linarith) (by linarith) (by norm_num)
    have h2 : (0.125 + 0.725 * x) * (0.35 - 0.30 * x) * (q + 0.30) / 0.09 ≤ 0.66 := by
      rw [div_le_iff₀ (by norm_num)]; linarith only [h1]
    have h3 := sq_nonneg x
    nlinarith only [h2, h3, x0]
  have m := mul_nonneg (show 0 ≤ 0.30 - q by linarith) slope
  have e : (0.60 + 0.65 * x) * (0.5 - 0.943 * q + 0.474 * x - 0.06 * x ^ 2)
        - 0.68 * q * (0.60 + 0.65 * x) ^ 2 + 5/12 - min (0.505 + 0.25 * x) (0.54 + 0.14 * x)
        - 0.74 * x / 3 + 0.09 * q * x + (0.125 + 0.725 * x) * ((0.35 - 0.30 * x) * (q / 0.30) ^ 2)
      = (0.10057 + 0.509645 * x - 0.03159 * x ^ 2 - 0.039 * x ^ 3 + 5/12
          - min (0.505 + 0.25 * x) (0.54 + 0.14 * x) - 0.74 * x / 3)
        + (0.30 - q) * ((0.943 * (0.60 + 0.65 * x) + 0.68 * (0.60 + 0.65 * x) ^ 2 - 0.09 * x)
          - (0.125 + 0.725 * x) * (0.35 - 0.30 * x) * (q + 0.30) / 0.09)
        + (0.000000001 * 0) + ((0.60 + 0.65 * x) * (0.5 - 0.943 * 0.30 + 0.474 * x - 0.06 * x ^ 2)
          - 0.68 * 0.30 * (0.60 + 0.65 * x) ^ 2 + 0.09 * 0.30 * x
          + (0.125 + 0.725 * x) * (0.35 - 0.30 * x)
          - (0.10057 + 0.509645 * x - 0.03159 * x ^ 2 - 0.039 * x ^ 3)) := by ring
  have resid : 0 ≤ (0.60 + 0.65 * x) * (0.5 - 0.943 * 0.30 + 0.474 * x - 0.06 * x ^ 2)
          - 0.68 * 0.30 * (0.60 + 0.65 * x) ^ 2 + 0.09 * 0.30 * x
          + (0.125 + 0.725 * x) * (0.35 - 0.30 * x)
          - (0.10057 + 0.509645 * x - 0.03159 * x ^ 2 - 0.039 * x ^ 3) := by
    have := sq_nonneg x
    nlinarith only [x0, x1, this]
  rw [e]; linarith only [at30, m, resid]

/-- `d - n ≤ .7072 √(dn)` -/
lemma r9p_Dn {a b : ℝ} (d0 : 0 < a - b) (n0 : 0 < 1 - a) (dn0 : 0 ≤ (a - b) - (1 - a))
    (d2 : a - b ≤ 2 * (1 - a)) : (a - b) - (1 - a) ≤ 0.7072 * sqrt ((a - b) * (1 - a)) := by
  have hd := sq_sqrt d0.le
  have hn := sq_sqrt n0.le
  rw [sqrt_mul d0.le]
  have s2 : sqrt (a - b) ≤ 1.41422 * sqrt (1 - a) := by
    rw [show (1.41422:ℝ) * sqrt (1 - a) = sqrt (1.41422 ^ 2 * (1 - a)) by
      rw [sqrt_mul (by norm_num), sqrt_sq (by norm_num)]]
    exact sqrt_le_sqrt (by linarith only [d2, n0])
  have p := mul_nonneg (show 0 ≤ 1.41422 * sqrt (1 - a) - sqrt (a - b) by linarith only [s2])
    (show 0 ≤ sqrt (a - b) + 0.70711 * sqrt (1 - a) by positivity)
  have := mul_nonneg (sqrt_nonneg (a - b)) (sqrt_nonneg (1 - a))
  have nn := mul_le_mul_of_nonneg_right (sqrt_le_sqrt (show 1 - a ≤ a - b by linarith only [dn0])) (sqrt_nonneg (1 - a))
  nlinarith only [p, this, hd, hn, nn]

/-- the weight gain for `q ≤ .30` -/
lemma r9p_gainof {a b q J D A : ℝ} (q0 : 0 < q) (dn0 : 0 ≤ (a - b) - (1 - a)) (A1 : A ≤ 1.5) (Jp : 0 < J)
    (eD : D = 0.6 * q * (a - b - (1 - a))) (c m : ℝ) (c0 : 0 ≤ c) (h1 : (a - b) - (1 - a) ≤ c * J)
    (h2 : 0.27 * c ≤ 0.444 - m) : m * q * ((a - b) - (1 - a)) ≤ 0.74 * D - A * D ^ 2 / (2 * q * J) := by
  have t4 : A * D ^ 2 / (2 * q * J) ≤ 0.27 * c * q * ((a - b) - (1 - a)) := by
    rw [div_le_iff₀ (mul_pos (mul_pos two_pos q0) Jp), eD]
    have h3 := mul_le_mul A1 h1 dn0 (by norm_num)
    have h4 := mul_le_mul_of_nonneg_left h3 (show 0 ≤ 0.36 * q ^ 2 * ((a - b) - (1 - a)) from
      mul_nonneg (by positivity) dn0)
    linarith only [h4]
  have e74 : 0.74 * D = 0.444 * q * ((a - b) - (1 - a)) := by rw [eD]; ring
  have := mul_le_mul_of_nonneg_right h2 (mul_nonneg q0.le dn0)
  linarith only [this, t4, e74]

/-- the tangent to (3) -/
lemma r9p_sqM' {a b q x e M A X : ℝ} (q0 : 0 < q) (q46 : q ≤ 0.46) (x0 : 0 ≤ x) (x1 : x ≤ 1) (e0 : 0 ≤ e)
    (e1 : e ≤ 1 / 15) (X0 : 0 ≤ X) (Xu : X ≤ 1.886 * q - 1.13 * q * e) (A0 : 1.326 ≤ A)
    (d3 : 3 * (a - b) = (1 + x) * (1 - 1.5 * e)) (n3 : 3 * (1 - a) = 1 + 3 * e)
    (M3 : (sqrt (a - b) - sqrt (1 - a) * (1 + X) / 2) ^ 2 ≤ M) (s : ℝ) (s0 : 0 ≤ s) :
    s * (0.5 - 0.943 * q + 0.474 * x - 0.06 * x ^ 2 - 2.53 * e)
      - s ^ 2 * (3 * q / (4 * (1.326 - 0.74 * q))) ≤ (A / q - 0.74) * M := by
  have h := r9p_sqM (a := a) (q := q) (x := x) (z := 0) (e := e) (M := M) (A := A) (X := X)
    (s := s) q0 q46 x0 x1 e0 e1 s0 X0 Xu A0 d3 n3 M3
  have c3 : 3 * s ^ 2 * q / (4 * (1.326 - 0.74 * q)) = s ^ 2 * (3 * q / (4 * (1.326 - 0.74 * q))) := by ring
  rwa [c3] at h

end
end Smol1
