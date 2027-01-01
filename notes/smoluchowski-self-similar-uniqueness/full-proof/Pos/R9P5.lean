import Pos.R9P3b
/-! R9.6: the second channel for `q ≤ .30`, (15) and the comparisons behind (14). -/
open Set Real
namespace Smol1
noncomputable section

/-- (15) -/
lemma r9p_fifteen {q x e τ g w B P k : ℝ} (q0 : 0 < q) (q2 : q ≤ 0.30) (x0 : 0 ≤ x) (x1 : x ≤ 1)
    (e0 : 0 ≤ e) (τ0 : 0 < τ) (w0 : 0 ≤ w) (w1 : w ≤ 1)
    (g0 : (q / (1.49 - q) - 0.34 * e) * (1 - w) ≤ g) (g1 : 0 ≤ g) (g2 : g ≤ 1)
    (hw : w ≤ q ^ ((1 + x) / 2) * (τ - (1 - x) / 2 * (g * τ)))
    (k0 : 0 ≤ k) (hk : k ≤ 1.99 - 1.365 * q + 1.64 * e) {H : ℝ} (P1 : P ≤ H)
    (hB : (1 + 1.5 * e) * (1.108 * (1 - x) + 1.326 * x + 0.177 * x * (1 - x)) - 0.461 * (1 - x) * P
        - 0.776 * (1 - x) * max (P - 0.54) 0 ≤ B) :
    (1.108 * (1 - x) + 1.326 * x + 0.177 * x * (1 - x)
        - (1.99 - 1.365 * q) * q ^ ((1 + x) / 2) * (1 - (1 - x) * (q / (1.49 - q) * (1 - w)) / 2)
        - 0.461 * (1 - x) * H - 0.776 * (1 - x) * max (H - 0.54) 0) * τ ≤ B * τ - k * w := by
  have d : 0 < 1.49 - q := by linarith
  set G0 : ℝ := q / (1.49 - q) with hG0
  have G00 : 0 ≤ G0 := div_nonneg q0.le d.le
  set D : ℝ := 1.99 - 1.365 * q with hD
  have D0 : 1.58 ≤ D := by rw [hD]; linarith
  set qz : ℝ := q ^ ((1 + x) / 2) with hqz
  have qz0 : 0 < qz := rpow_pos_of_pos q0 _
  have qzs : qz ≤ sqrt q := by
    rw [hqz, sqrt_eq_rpow]
    exact rpow_le_rpow_of_exponent_ge q0 (by linarith) (by linarith)
  have s1 : sqrt q ≤ 0.5478 := by rw [sqrt_le_left (by norm_num)]; norm_num; linarith
  have qz679 : qz ≤ 0.679 := qzs.trans (by linarith)
  have F0 := r9p_F0 q0.le (show q ≤ 0.46 by linarith)
  rw [← hD] at F0
  have Fs : D * qz ≤ D * sqrt q := mul_le_mul_of_nonneg_left qzs (by linarith)
  have y0 : 0 ≤ 1 - x := by linarith
  set y : ℝ := 1 - x with hy
  have yg : 0 ≤ 1 - y / 2 * g := by
    have := mul_le_mul (show y / 2 ≤ 1/2 by linarith) g2 g1 (by norm_num)
    linarith
  have kw : k * w ≤ (D + 1.64 * e) * qz * (1 - y / 2 * g) * τ := by
    have h1 : w ≤ qz * (1 - y / 2 * g) * τ := hw.trans_eq (by ring)
    have := mul_le_mul hk h1 w0 (by linarith)
    linarith only [this]
  have main : (1.108 * y + 1.326 * x + 0.177 * x * y) - D * qz * (1 - y * (G0 * (1 - w)) / 2)
      - 0.461 * y * H - 0.776 * y * max (H - 0.54) 0 ≤ B - (D + 1.64 * e) * qz * (1 - y / 2 * g) := by
    have h1 : D * qz * (1 - y / 2 * g) ≤ D * qz * (1 - y * (G0 * (1 - w)) / 2) + 0.34 * 0.925 * y * e := by
      have h2 : y / 2 * ((G0 - 0.34 * e) * (1 - w)) ≤ y / 2 * g := mul_le_mul_of_nonneg_left g0 (by linarith)
      have e4 : 0 ≤ y * e * (1 - w) := mul_nonneg (mul_nonneg y0 e0) (by linarith)
      have h3 := mul_le_mul_of_nonneg_left (show 1 - y / 2 * g ≤ 1 - y * (G0 * (1 - w)) / 2 + 0.34 * y * e * (1 - w)
        by linarith only [h2, e4]) (show 0 ≤ D * qz from mul_nonneg (by linarith) qz0.le)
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
    have h8 : 0.461 * y * P + 0.776 * y * max (P - 0.54) 0 ≤ 0.461 * y * H + 0.776 * y * max (H - 0.54) 0 :=
      add_le_add (mul_le_mul_of_nonneg_left P1 (by linarith))
        (mul_le_mul_of_nonneg_left (max_le_max (by linarith) le_rfl) (by linarith))
    have h10 : 1.108 ≤ 1.108 * y + 1.326 * x + 0.177 * x * y := by
      have := mul_nonneg x0 y0
      rw [hy] at this ⊢; linarith only [this, x0]
    have h11 := mul_le_mul_of_nonneg_left h10 (show 0 ≤ 1.5 * e by linarith)
    have ye : y * e ≤ 1 * e := mul_le_mul_of_nonneg_right (by linarith) e0
    linarith only [h1, h6, h8, h11, hB, ye, e0]
  have t3 := mul_le_mul_of_nonneg_right main τ0.le
  linarith only [t3, kw]

/-- `F(1 - y G/2)` is convex in `x` -/
lemma r9p_conv {q x G : ℝ} (q0 : 0 < q) (q2 : q ≤ 0.30) (x0 : 0 ≤ x) (x1 : x ≤ 1) (G0 : 0 ≤ G) (G1 : G ≤ 0.253) :
    (1.99 - 1.365 * q) * q ^ ((1 + x) / 2) * (1 - (1 - x) * G / 2)
      ≤ (1 - x) * ((1.99 - 1.365 * q) * sqrt q * (1 - G / 2)) + x * ((1.99 - 1.365 * q) * q) := by
  set D := 1.99 - 1.365 * q with hD
  have D0 : 0 ≤ D := by rw [hD]; linarith
  set l := log q with hl
  have l3 : log (0.30:ℝ) ≤ -1.2 := by
    rw [log_le_iff_le_exp (by norm_num), show (-1.2:ℝ) = -(1.2) by norm_num, exp_neg,
      le_inv_comm₀ (by norm_num) (exp_pos _)]
    have := exp_bound' (x := 0.2) (by norm_num) (by norm_num) (n := 5) (by norm_num)
    have e : exp (1.2) = exp 1 * exp 0.2 := by rw [← exp_add]; norm_num
    rw [e]
    have h := mul_le_mul exp_one_lt_d9.le this (exp_pos _).le (by norm_num)
    refine h.trans ?_
    norm_num [Finset.sum_range_succ, Nat.factorial]
  have l12 : l ≤ -1.2 := (log_le_log q0 q2).trans l3
  set h : ℝ → ℝ := fun t => D * exp ((1 + t) / 2 * l) * (1 - (1 - t) * G / 2) with hh
  have conv : ConvexOn ℝ (Icc 0 1) h := by
    have a1 : ∀ t : ℝ, HasDerivAt (fun t : ℝ => D * exp ((1 + t) / 2 * l)) (D * exp ((1 + t) / 2 * l) * (l / 2)) t := by
      intro t
      have a : HasDerivAt (fun t : ℝ => (1 + t) / 2 * l) (l / 2) t := by
        refine ((((hasDerivAt_id t).const_add (1:ℝ)).div_const 2).mul_const l).congr_deriv (by ring)
      exact (a.exp.const_mul D).congr_deriv (by ring)
    have a2 : ∀ t : ℝ, HasDerivAt (fun t : ℝ => 1 - (1 - t) * G / 2) (G / 2) t := by
      intro t
      refine (((((hasDerivAt_id t).const_sub 1).mul_const G).div_const 2).const_sub 1).congr_deriv (by ring)
    have d1 : ∀ t : ℝ, HasDerivAt h (D * exp ((1 + t) / 2 * l) * (l / 2) * (1 - (1 - t) * G / 2)
        + D * exp ((1 + t) / 2 * l) * (G / 2)) t := fun t => (a1 t).mul (a2 t)
    have d2 : ∀ t : ℝ, HasDerivAt (fun t => D * exp ((1 + t) / 2 * l) * (l / 2) * (1 - (1 - t) * G / 2)
        + D * exp ((1 + t) / 2 * l) * (G / 2))
        (D * exp ((1 + t) / 2 * l) * (l / 2) * ((l / 2) * (1 - (1 - t) * G / 2) + G)) t := by
      intro t
      refine ((((a1 t).mul_const (l / 2)).mul (a2 t)).add ((a1 t).mul_const (G / 2))).congr_deriv ?_
      ring
    refine convexOn_of_hasDerivWithinAt2_nonneg (convex_Icc 0 1)
      (fun t _ => (d1 t).continuousAt.continuousWithinAt) (fun t _ => (d1 t).hasDerivWithinAt)
      (fun t _ => (d2 t).hasDerivWithinAt) fun t ht => ?_
    have t0 := (interior_subset (s := Icc (0:ℝ) 1) ht).1
    have br : 1 - G / 2 ≤ 1 - (1 - t) * G / 2 := by
      have := mul_nonneg t0 G0
      linarith
    have k : (l / 2) * (1 - (1 - t) * G / 2) + G ≤ 0 := by
      have h1 := mul_le_mul_of_nonpos_left br (show l / 2 ≤ 0 by linarith)
      have h2 := mul_le_mul_of_nonneg_right (show l / 2 ≤ -0.6 by linarith) (show 0 ≤ 1 - G / 2 by linarith)
      linarith
    exact mul_nonneg_of_nonpos_of_nonpos (mul_nonpos_of_nonneg_of_nonpos (mul_nonneg D0 (exp_pos _).le)
      (by linarith)) k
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
  refine c.trans_eq ?_
  ring

/-- `C(w)` -/
def r9C (q w : ℝ) : ℝ := 0.8006 - (1.99 - 1.365 * q) * sqrt q * (1 - q / (1.49 - q) * (1 - w) / 2)
  - 0.461 * (sqrt (1/3) - sqrt (0.617 * q)) ^ 2 + 0.461 * (q / (1.49 - q) * (1 - w) + 1.85 * q * w)
  - 0.776 * max (0.127 + (sqrt (1/3) - sqrt (0.617 * q)) ^ 2 - (q / (1.49 - q) * (1 - w) + 1.85 * q * w)) 0

/-- `C` is concave in `w` -/
lemma r9p_Cconc {q w : ℝ} (w0 : 0 ≤ w) (w1 : w ≤ 1) : (1 - w) * r9C q 0 + w * r9C q 1 ≤ r9C q w := by
  unfold r9C
  simp only [sub_zero, mul_one, mul_zero, add_zero, sub_self, zero_add, zero_div, zero_mul]
  generalize (1.99 - 1.365 * q) * sqrt q = F
  generalize (sqrt (1/3) - sqrt (0.617 * q)) ^ 2 = M
  generalize q / (1.49 - q) = g
  have v1 : 0 ≤ 1 - w := by linarith
  have h : max (0.127 + M - (g * (1 - w) + 1.85 * q * w)) 0
      ≤ (1 - w) * max (0.127 + M - g) 0 + w * max (0.127 + M - 1.85 * q) 0 := by
    refine max_le ?_ (add_nonneg (mul_nonneg v1 (le_max_right _ _)) (mul_nonneg w0 (le_max_right _ _)))
    have a := mul_le_mul_of_nonneg_left (le_max_left (0.127 + M - g) 0) v1
    have b := mul_le_mul_of_nonneg_left (le_max_left (0.127 + M - 1.85 * q) 0) w0
    linarith only [a, b]
  linarith only [h]

/-- (15) is at least `y C(w) + x (1.326 - F1) + x y (.177 - 1.237 N)` -/
lemma r9p_low {q x w : ℝ} (q0 : 0 < q) (q2 : q ≤ 0.30) (x0 : 0 ≤ x) (x1 : x ≤ 1) (w0 : 0 ≤ w) (w1 : w ≤ 1) :
    let N := 0.334 - 0.375 * sqrt q - 0.20 * q
    let H := 2/3 + (sqrt (1/3) - sqrt (0.617 * q)) ^ 2 + N * x - q / (1.49 - q) * (1 - w) - 1.85 * q * w
    (1 - x) * r9C q w + x * (1.326 - (1.99 - 1.365 * q) * q) + x * (1 - x) * (0.177 - 1.237 * N)
      ≤ 1.108 * (1 - x) + 1.326 * x + 0.177 * x * (1 - x)
        - (1.99 - 1.365 * q) * q ^ ((1 + x) / 2) * (1 - (1 - x) * (q / (1.49 - q) * (1 - w)) / 2)
        - 0.461 * (1 - x) * H - 0.776 * (1 - x) * max (H - 0.54) 0 := by
  intro N H
  have d : 0 < 1.49 - q := by linarith
  have s1 : sqrt q ≤ 0.5478 := by rw [sqrt_le_left (by norm_num)]; norm_num; linarith
  have N0 : 0 ≤ N := by simp only [N]; linarith
  have G00 : 0 ≤ q / (1.49 - q) := div_nonneg q0.le d.le
  have G01 : q / (1.49 - q) ≤ 0.253 := by rw [div_le_iff₀ d]; linarith
  have Gn : 0 ≤ q / (1.49 - q) * (1 - w) := mul_nonneg G00 (by linarith)
  have Gl : q / (1.49 - q) * (1 - w) ≤ 0.253 := (mul_le_of_le_one_right G00 (by linarith)).trans G01
  have c := r9p_conv q0 q2 x0 x1 Gn Gl
  have y0 : 0 ≤ 1 - x := by linarith
  set M0 := (sqrt (1/3) - sqrt (0.617 * q)) ^ 2 with hM0
  set V := q / (1.49 - q) * (1 - w) + 1.85 * q * w with hV
  have eH : H = 2/3 + M0 - V + N * x := by simp only [H]; rw [hV]; ring
  have hinge : max (H - 0.54) 0 ≤ max (0.127 + M0 - V) 0 + N * x := by
    have Nx := mul_nonneg N0 x0
    refine max_le ?_ (add_nonneg (le_max_right _ _) Nx)
    rw [eH]
    have := le_max_left (0.127 + M0 - V) 0
    linarith
  have h1 := mul_le_mul_of_nonneg_left hinge (show 0 ≤ 0.776 * (1 - x) by linarith)
  have eC : r9C q w = 0.8006 - (1.99 - 1.365 * q) * sqrt q * (1 - q / (1.49 - q) * (1 - w) / 2)
      - 0.461 * M0 + 0.461 * V - 0.776 * max (0.127 + M0 - V) 0 := by unfold r9C; rw [← hM0, ← hV]
  rw [eC, eH]
  rw [eH] at h1
  linarith only [c, h1, y0]

/-- the four polynomials up to `.25` -/
lemma r9p_c25 {q : ℝ} (q0 : 0 < q) (q2 : q ≤ 0.25) : 0 ≤ r9C q 0 ∧ 0.16 ≤ r9C q 1 := by
  obtain ⟨t, ht⟩ : ∃ t, t = sqrt q := ⟨_, rfl⟩
  have t0 : 0 ≤ t := by rw [ht]; exact sqrt_nonneg _
  have eq : q = t ^ 2 := by rw [ht, sq_sqrt q0.le]
  have t5 : t ≤ 0.5 := by rw [ht, sqrt_le_left (by norm_num)]; norm_num; linarith
  have d : 0 < 1.49 - q := by linarith
  set M0 := (sqrt (1/3) - sqrt (0.617 * q)) ^ 2 with hM0
  have M0n : 0 ≤ M0 := sq_nonneg _
  have M0u : M0 ≤ 1/3 - 0.906 * t + 0.617 * t ^ 2 := by
    have l1 := sq_sqrt (show (0:ℝ) ≤ 1/3 by norm_num)
    have l2 := sq_sqrt (show (0:ℝ) ≤ 0.617 by norm_num)
    have l3 : 0.57735 ≤ sqrt (1/3) := le_sqrt_of_sq_le (by norm_num)
    have l4 : 0.7853 ≤ sqrt 0.617 := le_sqrt_of_sq_le (by norm_num)
    have es : sqrt (0.617 * q) = sqrt 0.617 * t := by rw [ht]; exact sqrt_mul (by norm_num) _
    have e : M0 = 1/3 - 2 * (sqrt (1/3) * sqrt 0.617) * t + 0.617 * t ^ 2 := by
      rw [hM0, es]; linear_combination l1 + t ^ 2 * l2
    have p := mul_le_mul l3 l4 (by norm_num) (sqrt_nonneg _)
    have p2 := mul_le_mul_of_nonneg_right (show 0.453 ≤ sqrt (1/3) * sqrt 0.617 by linarith) t0
    rw [e]; linarith only [p2]
  have g67 : 0.67 * t ^ 2 ≤ q / (1.49 - q) := by
    rw [le_div_iff₀ d, ← eq]
    have := mul_nonneg q0.le q0.le
    nlinarith only [this, q0]
  have g00 : 0 ≤ q / (1.49 - q) := div_nonneg q0.le d.le
  have F0 : (1.99 - 1.365 * q) * sqrt q = 1.99 * t - 1.365 * t ^ 3 := by rw [← ht, eq]; ring
  have cub : 0 ≤ (t - 0.45) ^ 2 * (t + 0.9) := mul_nonneg (sq_nonneg _) (by linarith)
  have t3 : 0 ≤ t ^ 3 := pow_nonneg t0 3
  unfold r9C
  rw [← hM0, F0]
  simp only [sub_zero, mul_one, mul_zero, add_zero, sub_self, zero_add, zero_div, zero_mul]
  have Fg : 0 ≤ (1.99 * t - 1.365 * t ^ 3) * (q / (1.49 - q) / 2) := by
    refine mul_nonneg ?_ (by positivity)
    have := mul_le_mul_of_nonneg_left (show t ^ 2 ≤ 0.25 by nlinarith only [t0, t5]) t0
    nlinarith only [this, t0]
  generalize q / (1.49 - q) = g at g67 g00 Fg ⊢
  constructor
  · rcases le_total (0.127 + M0 - g) 0 with h | h
    · rw [max_eq_right h]
      have p : 0 < 0.646 - 1.573 * t + 0.024 * t ^ 2 + 1.365 * t ^ 3 := by
        nlinarith only [cub, t0, t5, mul_nonneg t0 (show 0 ≤ 0.5 - t by linarith)]
      linarith only [p, Fg, M0u, g67, t0, sq_nonneg t]
    · rw [max_eq_left h]
      have p : 0 < 0.289 - 0.870 * t + 0.064 * t ^ 2 + 1.365 * t ^ 3 := by
        nlinarith only [cub, t0, t5, mul_nonneg t0 (show 0 ≤ 0.5 - t by linarith), sq_nonneg (t - 0.45)]
      linarith only [p, Fg, M0u, g67, t0, sq_nonneg t]
  · have q' : 1.85 * q = 1.85 * t ^ 2 := by rw [eq]
    rw [q']
    rcases le_total (0.127 + M0 - 1.85 * t ^ 2) 0 with h | h
    · rw [max_eq_right h]
      have p : 0.16 ≤ 0.646 - 1.573 * t + 0.568 * t ^ 2 + 1.365 * t ^ 3 := by
        nlinarith only [cub, t0, t5, mul_nonneg (show 0 ≤ 0.5 - t by linarith) (show 0 ≤ 0.6 - t by linarith)]
      linarith only [p, M0u, t0, sq_nonneg t]
    · rw [max_eq_left h]
      have p : 0.16 ≤ 0.289 - 0.870 * t + 1.52 * t ^ 2 := by
        nlinarith only [sq_nonneg (t - 0.286)]
      have := pow_nonneg t0 3
      linarith only [p, M0u, t0, this, sq_nonneg t]

/-- from `.25` to `.30` -/
lemma r9p_c30 {q : ℝ} (q1 : 0.25 ≤ q) (q2 : q ≤ 0.30) : 0.125 ≤ r9C q 0 ∧ 0.16 ≤ r9C q 1 := by
  have q0 : 0 < q := by linarith
  obtain ⟨t, ht⟩ : ∃ t, t = sqrt q := ⟨_, rfl⟩
  have t0 : 0.5 ≤ t := by rw [ht]; exact le_sqrt_of_sq_le (by norm_num; linarith)
  have eq : q = t ^ 2 := by rw [ht, sq_sqrt q0.le]
  have t5 : t ≤ 0.5478 := by rw [ht, sqrt_le_left (by norm_num)]; norm_num; linarith
  have d : 0 < 1.49 - q := by linarith
  set M0 := (sqrt (1/3) - sqrt (0.617 * q)) ^ 2 with hM0
  have M0n : 0 ≤ M0 := sq_nonneg _
  have M0u : M0 ≤ 0.035 := by
    have l1 : sqrt (1/3) ≤ 0.57736 := by rw [sqrt_le_left (by norm_num)]; norm_num
    have l3 : 0.57735 ≤ sqrt (1/3) := le_sqrt_of_sq_le (by norm_num)
    have l4 : 0.7853 ≤ sqrt 0.617 := le_sqrt_of_sq_le (by norm_num)
    have l5 : sqrt 0.617 ≤ 0.7855 := by rw [sqrt_le_left (by norm_num)]; norm_num
    have es : sqrt (0.617 * q) = sqrt 0.617 * t := by rw [ht]; exact sqrt_mul (by norm_num) _
    have p1 := mul_le_mul l4 t0 (by norm_num) (sqrt_nonneg _)
    have p2 := mul_le_mul l5 t5 (by linarith) (by norm_num)
    have h1 : 0 ≤ sqrt (1/3) - sqrt (0.617 * q) := by rw [es]; linarith
    have h2 : sqrt (1/3) - sqrt (0.617 * q) ≤ 0.1849 := by rw [es]; linarith
    exact (pow_le_pow_left₀ h1 h2 2).trans (by norm_num)
  set F := (1.99 - 1.365 * q) * sqrt q with hF
  have eF : F = 1.99 * t - 1.365 * t ^ 3 := by rw [hF, ← ht, eq]; ring
  have Fu : F ≤ 0.8244 + 0.967 * (q - 0.25) := by
    rw [eF, eq]
    have p : 0 ≤ (t - 0.5) ^ 2 * (1.365 * t + 1.9) := mul_nonneg (sq_nonneg _) (by linarith)
    nlinarith only [p, sq_nonneg (t - 0.5), t0, t5]
  have Fl : 0.824 ≤ F := by
    rw [eF]
    have u : 0 ≤ t - 0.5 := by linarith
    have v : 0 ≤ 1.99 - 1.365 * (t ^ 2 + 0.5 * t + 0.25) := by nlinarith only [t0, t5]
    have := mul_nonneg u v
    nlinarith only [this]
  have gl : 0.2016 + 0.96 * (q - 0.25) ≤ q / (1.49 - q) := by
    rw [le_div_iff₀ d]
    nlinarith only [sq_nonneg (q - 0.25), q1, q2]
  unfold r9C
  rw [← hM0, ← hF]
  simp only [sub_zero, mul_one, mul_zero, add_zero, sub_self, zero_add, zero_div, zero_mul]
  generalize q / (1.49 - q) = g at gl ⊢
  have g2 : 0.2016 ≤ g := by linarith
  constructor
  · rw [max_eq_right (by linarith)]
    have m := mul_le_mul_of_nonneg_right Fl (show 0 ≤ g / 2 by linarith)
    linarith only [m, Fu, gl, M0u, q1, q2]
  · rw [max_eq_right (by linarith)]
    linarith only [Fu, M0u, q1, q2]

end
end Smol1
