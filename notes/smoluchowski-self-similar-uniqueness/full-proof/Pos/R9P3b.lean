import Pos.R9P3
/-! R9.4, "comparison of the coefficients": the `F` facts, (9), (10) and (6). -/
open Set Real
namespace Smol1
noncomputable section

lemma r9p_sqrt_bds {q : ℝ} (q1 : 0.30 ≤ q) (q2 : q ≤ 0.46) : 0.5477 ≤ sqrt q ∧ sqrt q ≤ 0.67824 ∧ sqrt q ^ 2 = q := by
  refine ⟨le_sqrt_of_sq_le (by nlinarith only [q1]), ?_, sq_sqrt (by linarith)⟩
  rw [sqrt_le_left (by norm_num)]; nlinarith only [q2]

/-- `F0 ≤ .925` -/
lemma r9p_F0 {q : ℝ} (q0 : 0 ≤ q) (q2 : q ≤ 0.46) : (1.99 - 1.365 * q) * sqrt q ≤ 0.925 := by
  have t2 : sqrt q ^ 2 = q := sq_sqrt q0
  have t0 : 0 ≤ sqrt q := sqrt_nonneg _
  have t1 : sqrt q ≤ 0.67824 := by rw [sqrt_le_left (by norm_num)]; nlinarith only [q2]
  generalize sqrt q = t at t0 t1 t2
  rw [← t2]
  have h := mul_nonneg (show 0 ≤ 0.67824 - t by linarith)
    (show 0 ≤ 1.99 - 1.365 * (t ^ 2 + 0.67824 * t + 0.67824 ^ 2) by nlinarith only [t0, t1])
  nlinarith only [h]

/-- `F ≤ F0 y + F1 x - .046 x y` -/
lemma r9p_Fchord {q x : ℝ} (q1 : 0.30 ≤ q) (q2 : q ≤ 0.46) (x0 : 0 ≤ x) (x1 : x ≤ 1) :
    (1.99 - 1.365 * q) * q ^ ((1 + x) / 2)
      ≤ (1.99 - 1.365 * q) * sqrt q * (1 - x) + (1.99 - 1.365 * q) * q * x - 0.046 * x * (1 - x) := by
  have q0 : 0 < q := by linarith
  set D := 1.99 - 1.365 * q with hD
  have D0 : 1.362 ≤ D := by rw [hD]; linarith
  set l := log q with hl
  have l46 : log (0.46:ℝ) ≤ -0.7765 := by
    rw [log_le_iff_le_exp (by norm_num), show (-0.7765:ℝ) = -(0.7765) by norm_num, exp_neg,
      le_inv_comm₀ (by norm_num) (exp_pos _)]
    have := exp_bound' (x := 0.7765) (by norm_num) (by norm_num) (n := 8) (by norm_num)
    refine this.trans ?_
    norm_num [Finset.sum_range_succ, Nat.factorial]
  have lq : l ≤ -(1.7765 - q / 0.46) := by
    have h := log_le_sub_one_of_pos (show 0 < q / 0.46 by positivity)
    rw [log_div q0.ne' (by norm_num), ← hl] at h
    linarith
  have key : 0.368 ≤ D * q * l ^ 2 := by
    have m0 : 0 ≤ 1.7765 - q / 0.46 := by
      have : q / 0.46 ≤ 1 := (div_le_one (by norm_num)).2 q2
      linarith
    have s : (1.7765 - q / 0.46) ^ 2 ≤ l ^ 2 := by
      have := pow_le_pow_left₀ m0 (show 1.7765 - q / 0.46 ≤ -l by linarith) 2
      rwa [neg_sq] at this
    have p : 0.277 ≤ q * (1.7765 - q / 0.46) ^ 2 := by
      have e : q / 0.46 = q * (50/23) := by ring
      rw [e]
      have p1 := mul_nonneg (show 0 ≤ q - 0.30 by linarith) (show 0 ≤ 0.46 - q by linarith)
      nlinarith only [p1, mul_nonneg p1 (show 0 ≤ q by linarith), mul_nonneg p1 (show 0 ≤ 0.46 - q by linarith),
        q1, q2]
    have p2 : 0.277 ≤ q * l ^ 2 := p.trans (mul_le_mul_of_nonneg_left s q0.le)
    have := mul_le_mul D0 p2 (by norm_num) (by linarith)
    linarith
  set h : ℝ → ℝ := fun t => D * exp ((1 + t) / 2 * l) - 0.046 * t ^ 2 with hh
  have conv : ConvexOn ℝ (Icc 0 1) h := by
    have d1 : ∀ t : ℝ, HasDerivAt h (D * exp ((1 + t) / 2 * l) * (l / 2) - 0.092 * t) t := by
      intro t
      have a1 : HasDerivAt (fun t : ℝ => (1 + t) / 2 * l) (l / 2) t := by
        refine ((((hasDerivAt_id t).const_add (1:ℝ)).div_const 2).mul_const l).congr_deriv (by ring)
      refine ((a1.exp.const_mul D).sub ((hasDerivAt_pow 2 t).const_mul 0.046)).congr_deriv ?_
      push_cast; ring
    have d2 : ∀ t : ℝ, HasDerivAt (fun t => D * exp ((1 + t) / 2 * l) * (l / 2) - 0.092 * t)
        (D * exp ((1 + t) / 2 * l) * (l / 2) * (l / 2) - 0.092) t := by
      intro t
      have a1 : HasDerivAt (fun t : ℝ => (1 + t) / 2 * l) (l / 2) t := by
        refine ((((hasDerivAt_id t).const_add (1:ℝ)).div_const 2).mul_const l).congr_deriv (by ring)
      refine (((a1.exp.const_mul D).mul_const (l / 2)).sub ((hasDerivAt_id t).const_mul (0.092:ℝ))).congr_deriv ?_
      ring
    refine convexOn_of_hasDerivWithinAt2_nonneg (convex_Icc 0 1)
      (fun t _ => (d1 t).continuousAt.continuousWithinAt) (fun t _ => (d1 t).hasDerivWithinAt)
      (fun t _ => (d2 t).hasDerivWithinAt) fun t ht => ?_
    have t1 := (interior_subset (s := Icc (0:ℝ) 1) ht).2
    have ex : q ≤ exp ((1 + t) / 2 * l) := by
      conv_lhs => rw [← exp_log q0, ← hl]
      rw [exp_le_exp]
      have l0 : l ≤ 0 := by rw [hl]; exact log_nonpos q0.le (by linarith)
      have := mul_le_mul_of_nonpos_right (show (1 + t) / 2 ≤ 1 by linarith) l0
      linarith
    have := mul_le_mul_of_nonneg_right ex (mul_nonneg (show 0 ≤ D by linarith) (sq_nonneg l))
    linarith only [this, key]
  have c := conv.2 (show (0:ℝ) ∈ Icc (0:ℝ) 1 by norm_num) (show (1:ℝ) ∈ Icc (0:ℝ) 1 by norm_num)
    (show 0 ≤ 1 - x by linarith) x0 (by ring)
  simp only [smul_eq_mul, mul_zero, zero_add, mul_one] at c
  have e0 : exp ((1 + (0:ℝ)) / 2 * l) = sqrt q := by
    rw [sqrt_eq_rpow, rpow_def_of_pos q0, ← hl]; ring_nf
  have e1 : exp ((1 + (1:ℝ)) / 2 * l) = q := by
    rw [show (1 + (1:ℝ)) / 2 * l = l by ring, hl, exp_log q0]
  have ex : exp ((1 + x) / 2 * l) = q ^ ((1 + x) / 2) := by
    rw [rpow_def_of_pos q0, ← hl, mul_comm]
  simp only [hh, e0, e1, ex] at c
  linarith only [c]

/-- `F0 - F1 ≤ .40` -/
lemma r9p_F01 {q : ℝ} (q1 : 0.30 ≤ q) (q2 : q ≤ 0.46) :
    (1.99 - 1.365 * q) * sqrt q - (1.99 - 1.365 * q) * q ≤ 0.40 := by
  obtain ⟨t0, t1, t2⟩ := r9p_sqrt_bds q1 q2
  generalize sqrt q = t at t0 t1 t2
  have h1 : t - q ≤ 1/4 := by rw [← t2]; nlinarith only [sq_nonneg (t - 1/2)]
  have h0 : 0 ≤ t - q := by
    rw [← t2]
    nlinarith only [mul_nonneg (show 0 ≤ t by linarith) (show 0 ≤ 1 - t by linarith)]
  have := mul_le_mul (show 1.99 - 1.365 * q ≤ 1.5805 by linarith) h1 h0 (by norm_num)
  nlinarith only [this]

/-- `(F0 - F1) g0 / 2 ≤ .074` -/
lemma r9p_F01g {q : ℝ} (q1 : 0.30 ≤ q) (q2 : q ≤ 0.46) :
    ((1.99 - 1.365 * q) * sqrt q - (1.99 - 1.365 * q) * q) * (q / (1.49 - q)) / 2 ≤ 0.074 := by
  obtain ⟨t0, t1, t2⟩ := r9p_sqrt_bds q1 q2
  generalize sqrt q = t at t0 t1 t2
  have d : 0 < 1.49 - q := by linarith
  have main : ((1.99 - 1.365 * q) * t - (1.99 - 1.365 * q) * q) * q ≤ 0.148 * (1.49 - q) := by
    rw [← t2]
    have p : 0 ≤ (t - 0.5477) * (0.67824 - t) := mul_nonneg (by linarith) (by linarith)
    have u : 0 ≤ 0.67824 - t := by linarith
    nlinarith only [p, u, t0, t1, mul_nonneg p (show 0 ≤ t by linarith),
      mul_nonneg p (mul_nonneg (show 0 ≤ t by linarith) (show 0 ≤ t by linarith)),
      mul_nonneg p (pow_nonneg (show 0 ≤ t by linarith) 3), mul_nonneg p (pow_nonneg (show 0 ≤ t by linarith) 4),
      mul_nonneg u (pow_nonneg (show 0 ≤ t by linarith) 3), mul_nonneg u (pow_nonneg (show 0 ≤ t by linarith) 4)]
  have e : ((1.99 - 1.365 * q) * t - (1.99 - 1.365 * q) * q) * (q / (1.49 - q)) / 2
      = ((1.99 - 1.365 * q) * t - (1.99 - 1.365 * q) * q) * q / (1.49 - q) / 2 := by ring
  rw [e]
  have : ((1.99 - 1.365 * q) * t - (1.99 - 1.365 * q) * q) * q / (1.49 - q) ≤ 0.148 := by
    rw [div_le_iff₀ d]; exact main
  linarith

/-- the tangents to `F0` at `.34` and `.46` -/
lemma r9p_F0t {q : ℝ} (q1 : 0.30 ≤ q) (q2 : q ≤ 0.46) :
    (1.99 - 1.365 * q) * sqrt q ≤ 0.890 + 0.513 * (q - 0.34) ∧
      (0.36 ≤ q → (1.99 - 1.365 * q) * sqrt q ≤ 0.925 + 0.08 * (q - 0.46)) := by
  obtain ⟨t0, t1, t2⟩ := r9p_sqrt_bds q1 q2
  generalize sqrt q = t at t0 t1 t2
  rw [← t2]
  constructor
  · have p : 0 ≤ (t - 0.5831) ^ 2 * (1.365 * t + 2.1) := mul_nonneg (sq_nonneg _) (by linarith)
    nlinarith only [p, sq_nonneg (t - 0.5831), t0, t1]
  · intro q3
    have t6 : 0.6 ≤ t := by
      have : 0.36 ≤ t ^ 2 := q3
      nlinarith only [this, t0]
    have p : 0 ≤ (0.67824 - t) * (t - 0.6) := mul_nonneg (by linarith) (by linarith)
    nlinarith only [p, mul_nonneg p (show 0 ≤ t by linarith), t6, t1]

/-- (10): the branch which pays the shift loss -/
lemma r9p_ten {q : ℝ} (q1 : 0.30 ≤ q) (q2 : q ≤ 0.46) :
    0.70 * q - 0.07 ≤ 1.108 - 0.461 * (2/3 + (sqrt (1/3) - sqrt (0.617 * q)) ^ 2) - (1.99 - 1.365 * q) * sqrt q
      + min ((0.461 + (1.99 - 1.365 * q) * sqrt q / 2) * (q / (1.49 - q))) (0.852 * q) := by
  obtain ⟨_, hM⟩ := r9p_M0 q1 q2
  obtain ⟨h34, h46⟩ := r9p_F0t q1 q2
  generalize (sqrt (1/3) - sqrt (0.617 * q)) ^ 2 = M at hM ⊢
  generalize (1.99 - 1.365 * q) * sqrt q = F at h34 h46 ⊢
  have d : 0 < 1.49 - q := by linarith
  have A : 0.70 * q - 0.07 - (1.108 - 0.461 * (2/3 + M) - F)
      ≤ (0.461 + F / 2) * (q / (1.49 - q)) := by
    rw [mul_div_assoc', le_div_iff₀ d]
    have m1 := mul_le_mul_of_nonneg_right hM d.le
    have m2 := mul_le_mul_of_nonneg_right h34 (show 0 ≤ 1.49 - 1.5 * q by linarith)
    nlinarith only [m1, m2, sq_nonneg (q - 0.367), q1, q2]
  have B : 0.70 * q - 0.07 - (1.108 - 0.461 * (2/3 + M) - F) ≤ 0.852 * q := by
    rcases le_or_gt q 0.40 with c | c
    · linarith
    · have := h46 (by linarith)
      linarith
  have := le_min A B
  linarith

/-- the branch with no shift loss -/
lemma r9p_ten0 {q : ℝ} (q1 : 0.30 ≤ q) (q2 : q ≤ 0.46) :
    0.70 * q - 0.07 ≤ 1.108 - (1.99 - 1.365 * q) * sqrt q
      + 0.175 * ((1.99 - 1.365 * q) * sqrt q) * (q / (1.49 - q)) := by
  obtain ⟨h34, h46⟩ := r9p_F0t q1 q2
  generalize (1.99 - 1.365 * q) * sqrt q = F at h34 h46 ⊢
  have d : 0 < 1.49 - q := by linarith
  have e : 0.175 * F * (q / (1.49 - q)) = 0.175 * F * q / (1.49 - q) := by ring
  rw [e]
  have : 0.70 * q - 0.07 - 1.108 + F ≤ 0.175 * F * q / (1.49 - q) := by
    rw [le_div_iff₀ d]
    have c : 0 ≤ 1.49 - 1.175 * q := by linarith
    rcases le_or_gt q 0.36 with h | h
    · have m := mul_le_mul_of_nonneg_right h34 c
      nlinarith only [m, q1, h]
    · have m := mul_le_mul_of_nonneg_right (h46 h.le) c
      nlinarith only [m, h, q2, mul_nonneg (show 0 ≤ 0.46 - q by linarith) (show 0 ≤ q - 0.36 by linarith)]
  linarith
/-- the comparison of the coefficients -/
lemma r9p_comp {q x y w G0 D qz N H Φ c0 : ℝ} (q1 : 0.30 ≤ q) (q2 : q ≤ 0.46) (x0 : 0 ≤ x) (x1 : x ≤ 1)
  (w0 : 0 ≤ w) (w1 : w ≤ 1) (y0 : 0 ≤ y) (hy : y = 1 - x) (G00 : 0.25 ≤ G0) (G01 : G0 ≤ 0.4467)
  (hG0 : G0 = q / (1.49 - q)) (hD : D = 1.99 - 1.365 * q) (D0 : 1.362 ≤ D) (N1 : N ≤ 0.069)
  (Fc : D * qz ≤ D * sqrt q * (1 - x) + D * q * x - 0.046 * x * (1 - x))
  (Np : max (H + N * x) 0 ≤ max H 0 + max N 0 * x)
  (hΦ : Φ = 1.108 * y + 1.326 * x + 0.177 * x * y - D * qz * (1 - y * (G0 * (1 - w)) / 2)
    - 0.461 * y * max (H + N * x) 0)
  (hc0 : c0 = 1.108 - D * sqrt q + D * sqrt q * (G0 * (1 - w)) / 2 - 0.461 * max H 0) :
  c0 * y + (1.326 - D * q) * x + 0.10 * x * y ≤ Φ := by
  obtain ⟨s0, s1, s2⟩ := r9p_sqrt_bds q1 q2
  have q0 : 0 < q := by linarith only [q1]
  obtain ⟨G, hG⟩ : ∃ z : ℝ, z = G0 * (1 - w) := ⟨_, rfl⟩
  try rw [← hG]
  have Gn : 0 ≤ G := by rw [hG]; exact mul_nonneg (by linarith) (by linarith)
  have Gl : G ≤ G0 := by rw [hG]; exact mul_le_of_le_one_right (by linarith) (by linarith)
  have br : 0 ≤ 1 - y * G / 2 := by
    have := mul_le_mul (show y ≤ 1 by linarith) (Gl.trans G01) Gn (by norm_num)
    linarith
  have m1 := mul_le_mul_of_nonneg_right Fc br
  have yG : y * G ≤ G0 := by
    have := mul_le_mul (show y ≤ 1 by linarith) Gl Gn (by norm_num)
    linarith
  have F01 := r9p_F01 q1 q2
  have F01g := r9p_F01g q1 q2
  rw [← hD, ← hG0] at F01g
  rw [← hD] at F01
  have FG : (D * sqrt q - D * q) * G / 2 ≤ 0.074 := by
    have h0 : 0 ≤ D * sqrt q - D * q := by
      have : q ≤ sqrt q := by nlinarith only [s0, s1, s2]
      have := mul_le_mul_of_nonneg_left this (show 0 ≤ D by linarith)
      linarith
    have := mul_le_mul_of_nonneg_left Gl h0
    linarith
  have xy0 := mul_nonneg x0 y0
  have t1 := mul_le_mul_of_nonneg_left FG xy0
  have t2 : 0.046 * x * y * (G0 / 2) ≥ 0.046 * x * y * (y * G / 2) :=
    mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  have t3 : 0.461 * y * max (H + N * x) 0 ≤ 0.461 * y * (max H 0 + max N 0 * x) :=
    mul_le_mul_of_nonneg_left Np (by linarith)
  have Nm : max N 0 ≤ 0.069 := max_le N1 (by norm_num)
  have t4 := mul_le_mul_of_nonneg_left (show 0.10 ≤ 0.177 + 0.046 * (1 - G0 / 2) - 0.074 - 0.461 * max N 0 by
    linarith) xy0
  have ex : x = 1 - y := by rw [hy]; ring
  rw [hΦ, hc0, ← hG]
  have t5 : D * sqrt q * (1 - x) + D * q * x = D * sqrt q * y + D * q * x := by rw [hy]
  rw [t5, ← hy] at m1
  have idm : (D * sqrt q * y + D * q * x - 0.046 * x * y) * (1 - y * G / 2)
      = D * sqrt q * y + D * q * x - D * sqrt q * y * G / 2 + x * y * ((D * sqrt q - D * q) * G / 2)
        - 0.046 * x * y + 0.046 * x * y * (y * G / 2) := by
    rw [ex]; ring
  linarith only [m1, idm, t1, t2, t3, t4]

/-- (10) and (6): the coefficient of `y` -/
lemma r9p_cy {q y w g τ T G0 D qz M0 H c0 : ℝ} (q1 : 0.30 ≤ q) (q2 : q ≤ 0.46)
    (w0 : 0 ≤ w) (w1 : w ≤ 1) (y0 : 0 ≤ y) (y1 : y ≤ 1) (g1 : 0 ≤ g) (τ0 : 0 < τ) (T0 : 0 ≤ T) (Tτ : T ≤ τ)
    (T65 : T ≤ 0.65) (qz0 : 0 < qz) (qz679 : qz ≤ 0.679) (hw : w ≤ qz * (τ - y / 2 * (g * τ)))
    (G00 : 0.25 ≤ G0) (hG0 : G0 = q / (1.49 - q)) (hD : D = 1.99 - 1.365 * q) (D0 : 1.362 ≤ D)
    (hM0 : M0 = (sqrt (1/3) - sqrt (0.617 * q)) ^ 2) (hH : H = 2/3 + M0 - G0 * (1 - w) - 1.85 * q * w)
    (F0 : D * sqrt q ≤ 0.925)
    (hc0 : c0 = 1.108 - D * sqrt q + D * sqrt q * (G0 * (1 - w)) / 2 - 0.461 * max H 0) :
    (0.70 * q - 0.07) * T ≤ c0 * τ := by
  have q0 : 0 < q := by linarith only [q1]
  have L0 : 0 ≤ 0.70 * q - 0.07 := by linarith only [q1]
  rcases lt_or_ge 0 H with Hp | Hn
  · have t := r9p_ten q1 q2
    rw [← hM0, ← hD, ← hG0] at t
    have c : 0.70 * q - 0.07 ≤ c0 := by
      have hmin : min ((0.461 + D * sqrt q / 2) * G0) (0.852 * q)
          ≤ (D * sqrt q / 2) * (G0 * (1 - w)) + 0.461 * (G0 * (1 - w) + 1.85 * q * w) := by
        have a1 := mul_le_mul_of_nonneg_right (min_le_left ((0.461 + D * sqrt q / 2) * G0) (0.852 * q))
          (show 0 ≤ 1 - w by linarith)
        have a2 := mul_le_mul_of_nonneg_right (min_le_right ((0.461 + D * sqrt q / 2) * G0) (0.852 * q)) w0
        have a3 : 0.852 * q * w ≤ 0.461 * 1.85 * q * w := by
          have := mul_nonneg q0.le w0
          linarith only [this]
        nlinarith only [a1, a2, a3]
      rw [hc0, max_eq_left Hp.le, hH]
      linarith only [t, hmin]
    exact (mul_le_mul_of_nonneg_left Tτ L0).trans (mul_le_mul_of_nonneg_right c τ0.le)
  · have ec : c0 = 1.108 - D * sqrt q + D * sqrt q * (G0 * (1 - w)) / 2 := by
      rw [hc0, max_eq_right Hn]; ring
    have DS : 0 ≤ D * sqrt q := mul_nonneg (by linarith) (sqrt_nonneg _)
    rcases le_or_gt w 0.65 with w6 | w6
    · have t := r9p_ten0 q1 q2
      rw [← hD, ← hG0] at t
      have c : 0.70 * q - 0.07 ≤ c0 := by
        have := mul_le_mul_of_nonneg_left (show 0.175 * 2 * G0 ≤ G0 * (1 - w) by
          have := mul_le_mul_of_nonneg_left (show 0.35 ≤ 1 - w by linarith) (show 0 ≤ G0 by linarith)
          linarith only [this]) DS
        rw [ec]; linarith only [this, t]
      exact (mul_le_mul_of_nonneg_left Tτ L0).trans (mul_le_mul_of_nonneg_right c τ0.le)
    · have c : 0.183 ≤ c0 := by
        have := mul_nonneg DS (mul_nonneg (show 0 ≤ G0 by linarith) (show 0 ≤ 1 - w by linarith))
        rw [ec]; linarith only [this, F0]
      have τl : 0.95 ≤ τ := by
        have h1 : w ≤ qz * τ := by
          refine hw.trans (mul_le_mul_of_nonneg_left ?_ qz0.le)
          have := mul_nonneg (show 0 ≤ y / 2 by linarith) (mul_nonneg g1 τ0.le)
          linarith
        have h2 := mul_le_mul_of_nonneg_right qz679 τ0.le
        linarith
      have L1 : 0.70 * q - 0.07 ≤ 0.252 := by linarith
      have h1 := mul_le_mul L1 T65 T0 (by norm_num)
      have h2 := mul_le_mul c τl (by norm_num) (by linarith)
      linarith


set_option maxHeartbeats 400000 in
/-- (9), (10) and (6) in the variables of the paper -/
lemma r9p_nine {q x e τ g w B P k T : ℝ} (q1 : 0.30 ≤ q) (q2 : q ≤ 0.46) (x0 : 0 ≤ x) (x1 : x ≤ 1)
    (e0 : 0 ≤ e) (τ0 : 0 < τ) (T0 : 0 ≤ T) (Tτ : T ≤ τ) (T65 : T ≤ 0.65) (w0 : 0 ≤ w) (w1 : w ≤ 1)
    (g0 : (q / (1.49 - q) - 0.68 * e) * (1 - w) ≤ g) (g1 : 0 ≤ g) (g2 : g ≤ 1)
    (hw : w ≤ q ^ ((1 + x) / 2) * (τ - (1 - x) / 2 * (g * τ)))
    (k0 : 0 ≤ k) (hk : k ≤ 1.99 - 1.365 * q + 1.64 * e)
    (P1 : P ≤ max (2/3 + (sqrt (1/3) - sqrt (0.617 * q)) ^ 2 + (0.334 - 0.375 * sqrt q - 0.20 * q) * x
        - q / (1.49 - q) * (1 - w) - 1.85 * q * w) 0 + 0.24 * e)
    (hB : (1 + 1.5 * e) * (1.108 * (1 - x) + 1.326 * x + 0.177 * x * (1 - x)) - 0.461 * (1 - x) * P ≤ B) :
    ((0.70 * q - 0.07) * (1 - x) + (1.326 - (1.99 - 1.365 * q) * q) * x + 0.10 * x * (1 - x)) * T
      ≤ B * τ - k * w := by
  have q0 : 0 < q := by linarith
  have d : 0 < 1.49 - q := by linarith
  obtain ⟨G0, hG0⟩ : ∃ z : ℝ, z = q / (1.49 - q) := ⟨_, rfl⟩
  try rw [← hG0] at g0
  try rw [← hG0] at P1
  try rw [← hG0]
  have G00 : 0.25 ≤ G0 := by rw [hG0, le_div_iff₀ d]; linarith
  have G01 : G0 ≤ 0.4467 := by rw [hG0, div_le_iff₀ d]; linarith
  obtain ⟨D, hD⟩ : ∃ z : ℝ, z = 1.99 - 1.365 * q := ⟨_, rfl⟩
  try rw [← hD] at hk
  try rw [← hD]
  have D0 : 1.362 ≤ D := by rw [hD]; linarith
  obtain ⟨M0, hM0⟩ : ∃ z : ℝ, z = (sqrt (1/3) - sqrt (0.617 * q)) ^ 2 := ⟨_, rfl⟩
  try rw [← hM0] at P1
  try rw [← hM0]
  obtain ⟨N, hN⟩ : ∃ z : ℝ, z = 0.334 - 0.375 * sqrt q - 0.20 * q := ⟨_, rfl⟩
  try rw [← hN] at P1
  try rw [← hN]
  obtain ⟨qz, hqz⟩ : ∃ z : ℝ, z = q ^ ((1 + x) / 2) := ⟨_, rfl⟩
  try rw [← hqz] at hw
  try rw [← hqz]
  have qz0 : 0 < qz := by rw [hqz]; exact rpow_pos_of_pos q0 _
  have qzs : qz ≤ sqrt q := by
    rw [hqz, sqrt_eq_rpow]
    exact rpow_le_rpow_of_exponent_ge q0 (by linarith) (by linarith)
  obtain ⟨s0, s1, s2⟩ := r9p_sqrt_bds q1 q2
  have qz679 : qz ≤ 0.679 := qzs.trans (by linarith)
  have F0 := r9p_F0 q0.le q2
  rw [← hD] at F0
  have Fs : D * qz ≤ D * sqrt q := mul_le_mul_of_nonneg_left qzs (by linarith)
  have Fc := r9p_Fchord q1 q2 x0 x1
  rw [← hD, ← hqz] at Fc
  have y0 : 0 ≤ 1 - x := by linarith
  obtain ⟨y, hy⟩ : ∃ z : ℝ, z = 1 - x := ⟨_, rfl⟩
  try rw [← hy] at hB
  try rw [← hy] at hw
  rw [← hy] at y0
  try rw [← hy]
  -- divide by `τ`
  have yg : 0 ≤ 1 - y / 2 * g := by
    have := mul_le_mul (show y / 2 ≤ 1/2 by linarith) g2 g1 (by norm_num)
    linarith
  have kw : k * w ≤ (D + 1.64 * e) * qz * (1 - y / 2 * g) * τ := by
    have h1 : w ≤ qz * (1 - y / 2 * g) * τ := hw.trans_eq (by ring)
    have := mul_le_mul hk h1 w0 (by linarith)
    linarith only [this]
  obtain ⟨H, hH⟩ : ∃ z : ℝ, z = 2/3 + M0 - G0 * (1 - w) - 1.85 * q * w := ⟨_, rfl⟩
  try rw [← hH]
  have H1 : 2/3 + M0 + N * x - G0 * (1 - w) - 1.85 * q * w = H + N * x := by rw [hH]; ring
  rw [H1] at P1
  have N1 : N ≤ 0.069 := by rw [hN]; linarith
  have Np : max (H + N * x) 0 ≤ max H 0 + max N 0 * x := by
    refine max_le ?_ (add_nonneg (le_max_right _ _) (mul_nonneg (le_max_right _ _) x0))
    exact add_le_add (le_max_left _ _) (mul_le_mul_of_nonneg_right (le_max_left _ _) x0)
  -- (9)
  obtain ⟨Φ, hΦ⟩ : ∃ z : ℝ, z = (1.108 * y + 1.326 * x + 0.177 * x * y) - D * qz * (1 - y * (G0 * (1 - w)) / 2)
    - 0.461 * y * max (H + N * x) 0 := ⟨_, rfl⟩
  have nine : Φ ≤ B - (D + 1.64 * e) * qz * (1 - y / 2 * g) := by
    have h1 : D * qz * (1 - y / 2 * g) ≤ D * qz * (1 - y * (G0 * (1 - w)) / 2) + 0.34 * 0.925 * y * e := by
      have h2 : y / 2 * ((G0 - 0.68 * e) * (1 - w)) ≤ y / 2 * g := mul_le_mul_of_nonneg_left g0 (by linarith)
      have h3 := mul_le_mul_of_nonneg_left (show 1 - y / 2 * g ≤ 1 - y * (G0 * (1 - w)) / 2 + 0.34 * y * e * (1 - w)
        by nlinarith only [h2]) (show 0 ≤ D * qz from mul_nonneg (by linarith) qz0.le)
      have h4 : D * qz * (1 - w) ≤ 0.925 := by
        have := mul_le_mul (Fs.trans F0) (show 1 - w ≤ 1 by linarith) (by linarith) (by norm_num)
        linarith only [this]
      have h5 := mul_le_mul_of_nonneg_left h4 (show 0 ≤ 0.34 * y * e by positivity)
      nlinarith only [h3, h5]
    have h6 : 1.64 * e * qz * (1 - y / 2 * g) ≤ 1.64 * e * 0.679 := by
      have h7 : qz * (1 - y / 2 * g) ≤ 0.679 * 1 :=
        mul_le_mul qz679 (by have := mul_nonneg (show 0 ≤ y / 2 by linarith) g1; linarith) yg (by norm_num)
      have := mul_le_mul_of_nonneg_left h7 (show 0 ≤ 1.64 * e by linarith)
      linarith only [this]
    have h8 : 0.461 * y * P ≤ 0.461 * y * max (H + N * x) 0 + 0.461 * 0.24 * e := by
      have h9 := mul_le_mul_of_nonneg_left P1 (show 0 ≤ 0.461 * y by linarith)
      have : y * e ≤ 1 * e := mul_le_mul_of_nonneg_right (by linarith) e0
      linarith only [h9, this]
    have h10 : 1.108 ≤ 1.108 * y + 1.326 * x + 0.177 * x * y := by
      have := mul_nonneg x0 y0
      rw [hy] at this ⊢; linarith only [this, x0]
    have h11 := mul_le_mul_of_nonneg_left h10 (show 0 ≤ 1.5 * e by linarith)
    have ye : y * e ≤ 1 * e := mul_le_mul_of_nonneg_right (by linarith) e0
    rw [hΦ]
    linarith only [h1, h6, h8, h11, hB, ye, e0]
  -- the comparison of the coefficients
  obtain ⟨c0, hc0⟩ : ∃ z : ℝ, z = 1.108 - D * sqrt q + D * sqrt q * (G0 * (1 - w)) / 2 - 0.461 * max H 0 := ⟨_, rfl⟩
  try rw [← hc0]
  have comp : c0 * y + (1.326 - D * q) * x + 0.10 * x * y ≤ Φ :=
    r9p_comp q1 q2 x0 x1 w0 w1 y0 hy G00 G01 hG0 hD D0 N1 Fc Np hΦ hc0
  -- the coefficient of `y`
  have L0 : 0 ≤ 0.70 * q - 0.07 := by linarith
  have F1 : D * q ≤ 1.0 := by
    have := mul_le_mul (show D ≤ 1.5805 by rw [hD]; linarith) q2 q0.le (by norm_num)
    linarith
  have x2 : 0 ≤ (1.326 - D * q) * x + 0.10 * x * y := by
    have := mul_nonneg (show 0 ≤ 1.326 - D * q by linarith) x0
    have := mul_nonneg x0 y0
    linarith
  have cy : (0.70 * q - 0.07) * T ≤ c0 * τ :=
    r9p_cy q1 q2 w0 w1 y0 (by rw [hy]; linarith only [x0]) g1 τ0 T0 Tτ T65 qz0 qz679 hw G00 hG0 hD D0 hM0 hH F0 hc0
  -- assembly
  have t1 := mul_le_mul_of_nonneg_left cy y0
  have t2 := mul_le_mul_of_nonneg_left Tτ x2
  have t3 := mul_le_mul_of_nonneg_right (comp.trans nine) τ0.le
  linarith only [t1, t2, t3, kw]

end
end Smol1
