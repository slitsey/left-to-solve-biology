import Pos.S15I
import Pos.S15Ia
import Pos.S15y
import Pos.S15w
import Pos.S15x

namespace Smol1
open Real MeasureTheory Set

/-! FOUR-RISE tools: `E`, the growth of the price, the mean comparison, the `K_a` bound with `2.064`. -/

lemma s15_E_lb {x : ℝ} (x0 : 0.28 ≤ x) (x1 : x ≤ 0.411) : 0.42 ≤ ps_E x := by
  have d : 0 < 2 - 2.67 * x := by linarith
  have a1 : 1.318 ≤ 2.2 * (1 - 0.89 * x) / (2 - 2.67 * x) := by
    rw [le_div_iff₀ d]; linarith
  have a2 : 0.276 ≤ log 1.318 := si_llb (by norm_num) (by norm_num)
  have a3 : 0.006 / (2 - 2.67 * x) ≤ 0.0067 := by rw [div_le_iff₀ d]; linarith
  have l : 0.269 ≤ log (2.2 * (1 - 0.89 * x) / (2 - 2.67 * x)) - 0.006 / (2 - 2.67 * x) := by
    have := log_le_log (by norm_num) a1
    linarith
  have f : 1.573 ≤ 1.126 / (1.126 - x) ^ 2 := by
    have p : 0 < (1.126 - x) ^ 2 := pow_pos (by linarith) 2
    rw [le_div_iff₀ p]
    have := pow_le_pow_left₀ (show 0 ≤ 1.126 - x by linarith) (show 1.126 - x ≤ 0.846 by linarith) 2
    linarith
  unfold ps_E
  exact le_trans (by norm_num) (mul_le_mul f l (by norm_num) (le_trans (by norm_num) f))

lemma s15_E_ub {x : ℝ} (x0 : 0.31 ≤ x) (x1 : x ≤ 0.32) : ps_E x ≤ 0.55 := by
  have d : 0 < 2 - 2.67 * x := by linarith
  have a1 : 2.2 * (1 - 0.89 * x) / (2 - 2.67 * x) ≤ 1.38 := by
    rw [div_le_iff₀ d]; linarith
  have a2 : log 1.38 ≤ 0.3222 := si_lub (by norm_num) (by norm_num)
  have a3 : 0.005 ≤ 0.006 / (2 - 2.67 * x) := by rw [le_div_iff₀ d]; linarith
  have a4 : 0 < 2.2 * (1 - 0.89 * x) / (2 - 2.67 * x) := div_pos (by linarith) d
  have l : log (2.2 * (1 - 0.89 * x) / (2 - 2.67 * x)) - 0.006 / (2 - 2.67 * x) ≤ 0.3172 := by
    have := log_le_log a4 a1
    linarith
  have f : 1.126 / (1.126 - x) ^ 2 ≤ 1.7334 := by
    have p : 0 < (1.126 - x) ^ 2 := pow_pos (by linarith) 2
    rw [div_le_iff₀ p]
    have := pow_le_pow_left₀ (show (0:ℝ) ≤ 0.806 by norm_num) (show 0.806 ≤ 1.126 - x by linarith) 2
    linarith
  have f0 : 0 ≤ 1.126 / (1.126 - x) ^ 2 := div_nonneg (by norm_num) (sq_nonneg _)
  unfold ps_E
  refine (mul_le_mul_of_nonneg_left l f0).trans ?_
  exact (mul_le_mul_of_nonneg_right f (by norm_num)).trans (by norm_num)

/-- `F = K + G - (n₀ log q + log (1 - q/C))/n` has the derivative `E + (1/(C-q) - n₀/q)/n` -/
lemma s15_Fd {n n0 K x : ℝ} (n00 : 0.10 ≤ n) (n1 : n ≤ 0.15) (x0 : 0.28 ≤ x) (x1 : x ≤ 0.429) :
    HasDerivAt (fun q => K + ps_G q - (n0 * log q + log (1 - q / (2.2:ℝ) ^ n)) / n)
      (ps_E x + (1 / ((2.2:ℝ) ^ n - x) - n0 / x) / n) x := by
  have C1 : 1 ≤ (2.2:ℝ) ^ n := one_le_rpow (by norm_num) (by linarith)
  set C := (2.2:ℝ) ^ n with hC
  have q0 : 0 < x := by linarith
  have qC : 0 < 1 - x / C := by rw [sub_pos, div_lt_one (by linarith)]; linarith
  have Cq : 0 < C - x := by linarith
  have h1 := (ps_G_deriv q0 (by linarith)).const_add K
  have h2 := (hasDerivAt_log q0.ne').const_mul n0
  have h3 := (((hasDerivAt_id x).div_const C).const_sub 1).log qC.ne'
  refine (h1.sub ((h2.add h3).div_const n)).congr_deriv ?_
  have e1 : -(1 / C) / (1 - x / C) = -(1 / (C - x)) := by
    have := Cq.ne'
    have : C ≠ 0 := by linarith
    field_simp
  simp only [id_eq]
  rw [e1]
  ring

lemma s15_grow {n n0 K q1 q2 lam : ℝ} (n00 : 0.10 ≤ n) (n1 : n ≤ 0.15) (a : 0.28 ≤ q1) (b : q1 ≤ q2) (c : q2 ≤ 0.429)
    (h : ∀ x ∈ Icc q1 q2, lam ≤ ps_E x + (1 / ((2.2:ℝ) ^ n - x) - n0 / x) / n) :
    lam * (q2 - q1) ≤ (K + ps_G q2 - (n0 * log q2 + log (1 - q2 / (2.2:ℝ) ^ n)) / n)
      - (K + ps_G q1 - (n0 * log q1 + log (1 - q1 / (2.2:ℝ) ^ n)) / n) := by
  set F : ℝ → ℝ := fun q => K + ps_G q - (n0 * log q + log (1 - q / (2.2:ℝ) ^ n)) / n with hF
  have d : ∀ x ∈ Icc q1 q2, HasDerivAt F (ps_E x + (1 / ((2.2:ℝ) ^ n - x) - n0 / x) / n) x := fun x hx =>
    s15_Fd n00 n1 (a.trans hx.1) (hx.2.trans c)
  exact (convex_Icc q1 q2).mul_sub_le_image_sub_of_le_deriv
    (fun x hx => (d x hx).continuousAt.continuousWithinAt)
    (fun x hx => (d x (interior_subset hx)).differentiableAt.differentiableWithinAt)
    (fun x hx => by rw [(d x (interior_subset hx)).deriv]; exact h x (interior_subset hx))
    q1 ⟨le_rfl, b⟩ q2 ⟨b, le_rfl⟩ b

lemma s15_grow_le {n n0 K q1 q2 mu : ℝ} (n00 : 0.10 ≤ n) (n1 : n ≤ 0.15) (a : 0.28 ≤ q1) (b : q1 ≤ q2) (c : q2 ≤ 0.429)
    (h : ∀ x ∈ Icc q1 q2, ps_E x + (1 / ((2.2:ℝ) ^ n - x) - n0 / x) / n ≤ mu) :
    (K + ps_G q2 - (n0 * log q2 + log (1 - q2 / (2.2:ℝ) ^ n)) / n)
      - (K + ps_G q1 - (n0 * log q1 + log (1 - q1 / (2.2:ℝ) ^ n)) / n) ≤ mu * (q2 - q1) := by
  set F : ℝ → ℝ := fun q => K + ps_G q - (n0 * log q + log (1 - q / (2.2:ℝ) ^ n)) / n with hF
  have d : ∀ x ∈ Icc q1 q2, HasDerivAt F (ps_E x + (1 / ((2.2:ℝ) ^ n - x) - n0 / x) / n) x := fun x hx =>
    s15_Fd n00 n1 (a.trans hx.1) (hx.2.trans c)
  exact (convex_Icc q1 q2).image_sub_le_mul_sub_of_deriv_le
    (fun x hx => (d x hx).continuousAt.continuousWithinAt)
    (fun x hx => (d x (interior_subset hx)).differentiableAt.differentiableWithinAt)
    (fun x hx => by rw [(d x (interior_subset hx)).deriv]; exact h x (interior_subset hx))
    q1 ⟨le_rfl, b⟩ q2 ⟨b, le_rfl⟩ b

/-- the logarithms of the two prices in the form used by `s15_grow` -/
lemma s15_logA {n : ℝ} (n0 : 0 < n) : ∃ K : ℝ, ∀ q : ℝ, 0.28 ≤ q → q ≤ 0.429 →
    log (si_LA n q) = K + ps_G q - (n * log q + log (1 - q / (2.2:ℝ) ^ n)) / n := by
  refine ⟨log (1.038 * 1.063 * 0.447) - 0.5479 / n - 1.024 - log (0.664 / n) + log 0.40, fun q q0 q1 => ?_⟩
  have qp : 0 < q := by linarith
  rw [si_logLA n0 q1, max_eq_right (show 0.18 ≤ q by linarith), max_eq_right (show 0.25 ≤ q by linarith),
    log_div qp.ne' (by norm_num)]
  have := n0.ne'
  field_simp
  ring

lemma s15_logB {n : ℝ} (n0 : 0 < n) : ∃ K : ℝ, ∀ q : ℝ, 0.28 ≤ q → q ≤ 0.429 →
    log (si_LB n q) = K + ps_G q - (0.13 * log q + log (1 - q / (2.2:ℝ) ^ n)) / n := by
  refine ⟨log (1.038 * 1.063 * 0.463) - (0.6127 - 0.00804
      + 0.13 * log (1.78 * 1.005 * 0.40 / 0.13) - 0.13 * log 0.40) / n - 0.73, fun q q0 q1 => ?_⟩
  have qp : 0 < q := by linarith
  rw [si_logLB n0 q1, max_eq_right (show 0.18 ≤ q by linarith), max_eq_right (show 0.25 ≤ q by linarith),
    log_div qp.ne' (by norm_num)]
  have := n0.ne'
  field_simp
  ring

lemma s15_of_log {L1 L lam h : ℝ} (p1 : 0 < L1) (p : 0 < L) (x : lam * h ≤ log L - log L1) :
    L1 * (1 + lam * h) ≤ L := by
  have e : exp (log L - log L1) = L / L1 := by rw [exp_sub, exp_log p, exp_log p1]
  have := (add_one_le_exp (lam * h)).trans (exp_le_exp.2 x)
  rw [e, le_div_iff₀ p1] at this
  linarith

/-- the growth of the price in the height, band A -/
lemma s15_upA {n q1 q lam : ℝ} (n0 : 0.10 ≤ n) (n1 : n ≤ 0.125) (a : 0.28 ≤ q1) (b : q1 ≤ q) (c : q ≤ 0.411)
    (h : lam ≤ 0.42 + 8 / (1.1036 - q1) - 1 / q1) : si_LA n q1 * (1 + lam * (q - q1)) ≤ si_LA n q := by
  have np : 0 < n := by linarith
  obtain ⟨K, hK⟩ := s15_logA np
  refine s15_of_log (si_LA_pos _ _) (si_LA_pos _ _) ?_
  rw [hK q (a.trans b) (by linarith), hK q1 a (by linarith)]
  refine s15_grow n0 (by linarith) a b (by linarith) fun x hx => ?_
  have x0 : 0.28 ≤ x := a.trans hx.1
  have x1 : x ≤ 0.411 := hx.2.trans c
  have E := s15_E_lb x0 x1
  have C1 : 1 ≤ (2.2:ℝ) ^ n := one_le_rpow (by norm_num) (by linarith)
  have C2 : (2.2:ℝ) ^ n ≤ 1.1036 := (rpow_le_rpow_of_exponent_le (by norm_num) n1).trans s15_w_C2.2
  have Cx : 0 < (2.2:ℝ) ^ n - x := by linarith
  have e : (1 / ((2.2:ℝ) ^ n - x) - n / x) / n = 1 / n * (1 / ((2.2:ℝ) ^ n - x)) - 1 / x := by
    rw [sub_div, div_right_comm n x n, div_self np.ne', one_div_mul_eq_div]
  have i8 : 8 ≤ 1 / n := by rw [le_div_iff₀ np]; linarith
  have iC : 1 / (1.1036 - q1) ≤ 1 / ((2.2:ℝ) ^ n - x) :=
    one_div_le_one_div_of_le Cx (by linarith [hx.1])
  have iq : 1 / x ≤ 1 / q1 := one_div_le_one_div_of_le (by linarith) hx.1
  have m := mul_le_mul i8 iC (one_div_nonneg.2 (by linarith)) (one_div_nonneg.2 np.le)
  rw [show (8:ℝ) / (1.1036 - q1) = 8 * (1 / (1.1036 - q1)) by ring] at h
  rw [e]
  linarith

/-- band B -/
lemma s15_upB {n q1 q lam : ℝ} (n0 : 0.125 ≤ n) (n1 : n ≤ 0.15) (a : 0.28 ≤ q1) (b : q1 ≤ q) (c : q ≤ 0.411)
    (h : lam ≤ 0.42 + (1 / (1.1257 - q1) - 0.13 / q1) / 0.15) : si_LB n q1 * (1 + lam * (q - q1)) ≤ si_LB n q := by
  have np : 0 < n := by linarith
  obtain ⟨K, hK⟩ := s15_logB np
  refine s15_of_log (si_LB_pos _ _) (si_LB_pos _ _) ?_
  rw [hK q (a.trans b) (by linarith), hK q1 a (by linarith)]
  refine s15_grow (by linarith) n1 a b (by linarith) fun x hx => ?_
  have x0 : 0.28 ≤ x := a.trans hx.1
  have x1 : x ≤ 0.411 := hx.2.trans c
  have E := s15_E_lb x0 x1
  have C1 : 1 ≤ (2.2:ℝ) ^ n := one_le_rpow (by norm_num) (by linarith)
  have C2 : (2.2:ℝ) ^ n ≤ 1.1257 := (rpow_le_rpow_of_exponent_le (by norm_num) n1).trans s15_w_C3.2
  have Cx : 0 < (2.2:ℝ) ^ n - x := by linarith
  have iC : 1 / (1.1257 - q1) ≤ 1 / ((2.2:ℝ) ^ n - x) :=
    one_div_le_one_div_of_le Cx (by linarith [hx.1])
  have iq : 0.13 / x ≤ 0.13 / q1 := div_le_div_of_nonneg_left (by norm_num) (by linarith) hx.1
  have pos : 0 ≤ 1 / (1.1257 - q1) - 0.13 / q1 := by
    have x2 : q1 ≤ 0.411 := b.trans c
    have d1 : 1 ≤ 1 / (1.1257 - q1) := by rw [le_div_iff₀ (by linarith)]; linarith
    have d2 : 0.13 / q1 ≤ 1 := by rw [div_le_one (by linarith)]; linarith
    linarith
  have m : (1 / (1.1257 - q1) - 0.13 / q1) / 0.15 ≤ (1 / ((2.2:ℝ) ^ n - x) - 0.13 / x) / n :=
    div_le_div₀ (by linarith) (by linarith) np n1
  linarith

/-- band B, from the right end `.32` -/
lemma s15_downB {n q : ℝ} (n0 : 0.125 ≤ n) (n1 : n ≤ 0.15) (a : 0.31 ≤ q) (b : q ≤ 0.32) :
    si_LB n 0.32 ≤ si_LB n q * (1 + 7.55 * (0.32 - q) + (7.55 * (0.32 - q)) ^ 2) := by
  have np : 0 < n := by linarith
  obtain ⟨K, hK⟩ := s15_logB np
  have C2 : 1.1035 ≤ (2.2:ℝ) ^ n := by
    refine le_trans ?_ (rpow_le_rpow_of_exponent_le (by norm_num) n0)
    rw [show (0.125:ℝ) = ((1:ℕ):ℝ) / ((8:ℕ):ℝ) by norm_num]
    exact s15_le_rp (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have g : log (si_LB n 0.32) - log (si_LB n q) ≤ 7.55 * (0.32 - q) := by
    rw [hK 0.32 (by norm_num) (by norm_num), hK q (by linarith) (by linarith)]
    refine s15_grow_le (by linarith) n1 (by linarith) b (by norm_num) fun x hx => ?_
    have x0 : 0.31 ≤ x := a.trans hx.1
    have E := s15_E_ub x0 hx.2
    have Cx : 0 < (2.2:ℝ) ^ n - x := by linarith [hx.2]
    have iC : 1 / ((2.2:ℝ) ^ n - x) ≤ 1.2764 := by
      rw [div_le_iff₀ Cx]; linarith [hx.2]
    have iq : 0.406 ≤ 0.13 / x := by rw [le_div_iff₀ (by linarith)]; linarith [hx.2]
    have m : (1 / ((2.2:ℝ) ^ n - x) - 0.13 / x) / n ≤ 6.97 := by
      rw [div_le_iff₀ np]; linarith
    linarith
  have h0 : 0 ≤ 7.55 * (0.32 - q) := by linarith
  have h1 : 7.55 * (0.32 - q) ≤ 1 := by linarith
  have e := abs_exp_sub_one_sub_id_le (x := 7.55 * (0.32 - q)) (by rw [abs_of_nonneg h0]; exact h1)
  have e' := (abs_le.1 e).2
  have p := si_LB_pos n 0.32
  have p' := si_LB_pos n q
  have x : exp (log (si_LB n 0.32) - log (si_LB n q)) = si_LB n 0.32 / si_LB n q := by
    rw [exp_sub, exp_log p, exp_log p']
  have y := exp_le_exp.2 g
  rw [x, div_le_iff₀ p'] at y
  refine y.trans ?_
  rw [mul_comm]
  exact mul_le_mul_of_nonneg_left (by linarith) p'.le

/-- LOWER-MEAN: the derivative gap extends the comparison at `N` to every `μ ≥ N` -/
lemma s15_mean {e N μ x c p : ℝ} (e0 : 6.6 ≤ e) (e1 : e ≤ 10) (N0 : 0.9 ≤ N) (Nμ : N ≤ μ) (x0 : 0 ≤ x)
    (x1 : x ≤ 0.411) (c0 : 0 ≤ c) (c1 : c ≤ 1) (h : μ ^ e ≤ 1 + p - c * (x / (μ - x)))
    (num : 1 + p < N ^ e + c * (x / (N - x))) : False := by
  have N00 : 0 < N := by linarith
  have Nx : 0 < N - x := by linarith
  have μx : 0 < μ - x := by linarith
  have d0 : 0 ≤ (μ - N) / N := div_nonneg (by linarith) N00.le
  have B := one_add_mul_self_le_rpow_one_add (s := (μ - N) / N) (by linarith) (p := e) (by linarith)
  have eq1 : 1 + (μ - N) / N = μ / N := by
    rw [sub_div, div_self N00.ne']
    ring
  have Ne : 0 < N ^ e := rpow_pos_of_pos N00 e
  rw [eq1, div_rpow (by linarith) N00.le, le_div_iff₀ Ne] at B
  have Nlb : 0.34 ≤ N ^ e := by
    rcases le_total N 1 with d | d
    · refine le_trans ?_ (rpow_le_rpow_of_exponent_ge N00 d e1)
      refine le_trans ?_ (rpow_le_rpow (by norm_num) N0 (by norm_num))
      rw [show (10:ℝ) = ((10:ℕ):ℝ) by norm_num, rpow_natCast]
      norm_num
    · exact le_trans (by norm_num) (one_le_rpow d (by linarith))
  have gap : 2.2 * (μ - N) ≤ μ ^ e - N ^ e := by
    have a : (μ - N) ≤ (μ - N) / N * N := by rw [div_mul_cancel₀ _ N00.ne']
    rcases le_total N 1 with d | d
    · have b : (μ - N) ≤ (μ - N) / N := by
        rw [le_div_iff₀ N00]
        have := mul_le_mul_of_nonneg_left d (show 0 ≤ μ - N by linarith)
        linarith
      have m := mul_le_mul (mul_le_mul e0 b (by linarith) (by linarith)) Nlb (by norm_num)
        (mul_nonneg (by linarith) d0)
      nlinarith only [B, m, Nμ]
    · have N1 : 1 ≤ N ^ e := one_le_rpow d (by linarith)
      have m : (μ - N) / N * N ^ e * e ≥ (μ - N) * e := by
        have q : N ≤ N ^ e := by
          have := rpow_le_rpow_of_exponent_le d (show (1:ℝ) ≤ e by linarith)
          rwa [rpow_one] at this
        have := mul_le_mul_of_nonneg_left q d0
        rw [div_mul_cancel₀ _ N00.ne'] at this
        exact mul_le_mul_of_nonneg_right this (by linarith)
      have m2 := mul_le_mul_of_nonneg_left e0 (show 0 ≤ μ - N by linarith)
      nlinarith only [B, m, m2, Nμ]
  have fr : x / (N - x) - x / (μ - x) ≤ 1.75 * (μ - N) := by
    rw [div_sub_div _ _ Nx.ne' μx.ne', div_le_iff₀ (mul_pos Nx μx)]
    have m : 0.489 * 0.489 ≤ (N - x) * (μ - x) := mul_le_mul (by linarith) (by linarith) (by norm_num) Nx.le
    have m2 := mul_le_mul_of_nonneg_left m (show 0 ≤ 1.75 * (μ - N) by linarith)
    have m3 := mul_le_mul_of_nonneg_right x1 (show 0 ≤ μ - N by linarith)
    nlinarith only [m2, m3, Nμ]
  have fr0 : 0 ≤ x / (N - x) - x / (μ - x) :=
    sub_nonneg.2 (div_le_div_of_nonneg_left x0 Nx (by linarith))
  have cf := mul_le_mul_of_nonneg_right c1 fr0
  linarith

/-- `n ↦ (c + d n²)^n` takes its maximum over an interval at an end -/
lemma s15_mmax {c d n l r L : ℝ} (c0 : 0 < c) (d0 : 0 ≤ d) (l0 : 0 < l) (ln : l ≤ n) (nr : n ≤ r) (L0 : 0 < L)
    (hl : (c + d * l ^ 2) ^ l ≤ L) (hr : (c + d * r ^ 2) ^ r ≤ L) : (c + d * n ^ 2) ^ n ≤ L := by
  have pos : ∀ x : ℝ, 0 < c + d * x ^ 2 := fun x => by
    have := mul_nonneg d0 (sq_nonneg x)
    linarith
  set f : ℝ → ℝ := fun x => x * log (c + d * x ^ 2) with hf
  have der : ∀ x : ℝ, HasDerivAt f (log (c + d * x ^ 2) + x * (d * (2 * x) / (c + d * x ^ 2))) x := by
    intro x
    have h0 := hasDerivAt_pow 2 x
    norm_num at h0
    have h1 := ((h0.const_mul d).const_add c).log (pos x).ne'
    refine ((hasDerivAt_id x).mul h1).congr_deriv ?_
    simp only [id_eq]
    ring
  have cv : ConvexOn ℝ (Icc l r) f := by
    refine MonotoneOn.convexOn_of_deriv (convex_Icc _ _)
      (fun x _ => (der x).continuousAt.continuousWithinAt)
      (fun x _ => (der x).differentiableAt.differentiableWithinAt) ?_
    intro x hx y hy xy
    have x0 : 0 ≤ x := l0.le.trans (interior_subset hx).1
    rw [(der x).deriv, (der y).deriv]
    have sq : x ^ 2 ≤ y ^ 2 := pow_le_pow_left₀ x0 xy 2
    have m := mul_le_mul_of_nonneg_left sq d0
    refine add_le_add (log_le_log (pos x) (by linarith)) ?_
    have e : ∀ z : ℝ, z * (d * (2 * z) / (c + d * z ^ 2)) = 2 - 2 * c / (c + d * z ^ 2) := by
      intro z
      have := (pos z).ne'
      field_simp
      ring
    rw [e, e]
    have := div_le_div_of_nonneg_left (show 0 ≤ 2 * c by linarith) (pos x) (show c + d * x ^ 2 ≤ c + d * y ^ 2 by linarith)
    linarith
  have lr : l ≤ r := ln.trans nr
  have M := cv.le_max_of_mem_Icc (left_mem_Icc.2 lr) (right_mem_Icc.2 lr) ⟨ln, nr⟩
  have e : ∀ x : ℝ, (c + d * x ^ 2) ^ x = exp (f x) := fun x => by
    show _ = exp (x * log (c + d * x ^ 2))
    rw [rpow_def_of_pos (pos x), mul_comm]
  rw [e] at hl hr ⊢
  have a := (le_log_iff_exp_le L0).2 hl
  have b := (le_log_iff_exp_le L0).2 hr
  exact (le_log_iff_exp_le L0).1 (M.trans (max_le a b))

/-- `K_a(0) ≤ 2.064` on band B -/
lemma s15_K0B {n : ℝ} (n0 : 0.125 ≤ n) (n1 : n ≤ 0.15) : (1 - n + ps_T (1 - n) 0) / Gamma (1 + n) ≤ 2.064 := by
  have e := (ps_GK0 (by linarith : 0.06 ≤ n) n1).1
  have G := (ps_Ga (by linarith : 0 ≤ n) n1).2
  have G0 : 0 < Gamma (1 + n) := Gamma_pos_of_pos (by linarith)
  have S := ps_Sl_ge (by linarith : 0 < n) (by linarith)
  have le : 1 - n + ps_T (1 - n) 0 ≤ 2 - n ^ 2 * (1 + (2 - n) * (1.64 - 1.23 * n)) := by
    rw [e]
    have := mul_le_mul_of_nonneg_left (show 1.64 - 1.23 * n ≤ Sl (1 - n) by linarith)
      (mul_nonneg (sq_nonneg n) (by linarith : 0 ≤ 2 - n))
    linarith
  have pos : 0 ≤ 2 - n ^ 2 * (1 + (2 - n) * (1.64 - 1.23 * n)) := by
    have a : (2 - n) * (1.64 - 1.23 * n) ≤ 2 * 1.64 :=
      mul_le_mul (by linarith) (by linarith) (by linarith) (by norm_num)
    have b : n ^ 2 ≤ 0.15 ^ 2 := pow_le_pow_left₀ (by linarith) n1 2
    have c := mul_le_mul b (show 1 + (2 - n) * (1.64 - 1.23 * n) ≤ 5 by linarith)
      (add_nonneg zero_le_one (mul_nonneg (by linarith) (by linarith))) (by norm_num)
    linarith
  rw [div_eq_mul_one_div]
  refine (mul_le_mul le G (one_div_nonneg.2 G0.le) pos).trans ?_
  obtain ⟨t, t0, t1, rfl⟩ : ∃ t, 0 ≤ t ∧ t ≤ 0.025 ∧ n = 0.125 + t :=
    ⟨n - 0.125, by linarith, by linarith, by ring⟩
  have t2 := mul_le_mul_of_nonneg_left t1 t0
  have t3 := mul_le_mul_of_nonneg_left t2 t0
  have t4 := mul_le_mul_of_nonneg_left t3 t0
  nlinarith only [t0, t1, t2, t3, t4, pow_nonneg t0 2, pow_nonneg t0 3, pow_nonneg t0 4, pow_nonneg t0 5]

lemma s15_Ka_tenH {n k E H₀ : ℝ} (hK0 : (1 - n + ps_T (1 - n) 0) / Gamma (1 + n) ≤ H₀) (n0 : 0.1 ≤ n) (n1 : n ≤ 0.15) (k0 : 0 ≤ k) (k1 : k < 2)
    (hE : E ≤ 0.42 + 1.04 * n + 1.048 * ((2 - k) * s15_c10 k)) :
    Kj (1 - n) k ≤ H₀ + (1 - E * n) * (k / (2 - k)) := by
  have l0 : 0 < 1 - n := by linarith
  have l1 : 1 - n < 1 := by linarith
  have G := (ps_Ga (by linarith : 0 ≤ n) n1).2
  have Glo := (ps_Ga (by linarith : 0 ≤ n) n1).1
  have G0 : 0 < Gamma (1 + n) := Gamma_pos_of_pos (by linarith)
  have G1 : Gamma (1 + n) ≤ 1 := Gamma_le_one (by linarith) (by linarith)
  have s0 := ps_Tsum l0 l1 (x := 0) (by norm_num)
  have sk := ps_Tsum l0 l1 (x := k) (by linarith)
  set z := k / (2 - k) with hz
  have z0 : 0 ≤ z := div_nonneg k0 (by linarith)
  have d := s0.sub sk
  have dterm : ∀ i : ℕ, hc (1 - n) (i + 1) / (i + 1 + 0 / 2) - hc (1 - n) (i + 1) / (i + 1 + k / 2)
      = z * ((2 - k) * (hc (1 - n) (i + 1) / (((i:ℝ) + 1) * (2 * ((i:ℝ) + 1) + k)))) := by
    intro i
    have i1 : (0:ℝ) < (i:ℝ) + 1 := by positivity
    rw [hz]
    generalize (i:ℝ) + 1 = m at i1 ⊢
    have a : 2 * m + k ≠ 0 := by linarith
    have b : m + k / 2 ≠ 0 := by linarith
    have c : 2 - k ≠ 0 := by linarith
    have := i1.ne'
    rw [zero_div, add_zero]; field_simp; ring
  have ten := d.sum_le_tsum (Finset.range 10) (fun i _ => by
    rw [dterm]
    have i0 := Nat.cast_nonneg (α := ℝ) i
    refine mul_nonneg z0 (mul_nonneg (by linarith) (div_nonneg (hc_nonneg l0 l1.le _) (mul_nonneg (by linarith) (by linarith))))
    )
  rw [s0.tsum_sub sk] at ten
  simp only [dterm, Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.cast_zero, Nat.cast_one,
    Nat.cast_ofNat] at ten
  change _ ≤ ps_T (1 - n) 0 - ps_T (1 - n) k at ten
  have H : ∀ i : ℕ, ∀ c : ℝ, c ≤ (1 + 0.85 / ((i:ℝ) + 1)) * pf 0.85 i → c * n ≤ hc (1 - n) i :=
    fun i c h => s15_hc_lb n0 n1 i c h
  have c10 : n * s15_c10 k ≤ hc (1 - n) 1 / (1 * (2 * 1 + k)) + hc (1 - n) 2 / ((1 + 1) * (2 * (1 + 1) + k))
      + hc (1 - n) 3 / ((2 + 1) * (2 * (2 + 1) + k)) + hc (1 - n) 4 / ((3 + 1) * (2 * (3 + 1) + k))
      + hc (1 - n) 5 / ((4 + 1) * (2 * (4 + 1) + k)) + hc (1 - n) 6 / ((5 + 1) * (2 * (5 + 1) + k))
      + hc (1 - n) 7 / ((6 + 1) * (2 * (6 + 1) + k)) + hc (1 - n) 8 / ((7 + 1) * (2 * (7 + 1) + k))
      + hc (1 - n) 9 / ((8 + 1) * (2 * (8 + 1) + k)) + hc (1 - n) 10 / ((9 + 1) * (2 * (9 + 1) + k)) := by
    have T : ∀ (i : ℕ) (c m : ℝ), c ≤ (1 + 0.85 / ((i:ℝ) + 1)) * pf 0.85 i → 0 < m →
        n * (c / m) ≤ hc (1 - n) i / m := by
      intro i c m h m0
      rw [mul_div_assoc', mul_comm]
      exact div_le_div_of_nonneg_right (H i c h) m0.le
    refine (le_of_eq (show n * s15_c10 k = n * (1.2109 / (1 * (2 * 1 + k))) + n * (1.002 / (2 * (2 * 2 + k))) + n * (0.897 / (3 * (2 * 3 + k))) + n * (0.677 / (4 * (2 * 4 + k))) + n * (0.677 / (5 * (2 * 5 + k))) + n * (0.677 / (6 * (2 * 6 + k))) + n * (0.677 / (7 * (2 * 7 + k))) + n * (0.677 / (8 * (2 * 8 + k))) + n * (0.677 / (9 * (2 * 9 + k))) + n * (0.677 / (10 * (2 * 10 + k)))
        by unfold s15_c10; ring)).trans ?_
    refine add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add
      (add_le_add ?_ ?_) ?_) ?_) ?_) ?_) ?_) ?_) ?_) ?_
    · have h := T 1 1.2109 (1 * (2 * 1 + k)) (by norm_num [pf, Finset.prod_range_succ]) (mul_pos (by norm_num) (by linarith))
      refine h.trans_eq ?_
      ring
    · have h := T 2 1.002 (2 * (2 * 2 + k)) (by norm_num [pf, Finset.prod_range_succ]) (mul_pos (by norm_num) (by linarith))
      refine h.trans_eq ?_
      ring
    · have h := T 3 0.897 (3 * (2 * 3 + k)) (by norm_num [pf, Finset.prod_range_succ]) (mul_pos (by norm_num) (by linarith))
      refine h.trans_eq ?_
      ring
    · have h := T 4 0.677 (4 * (2 * 4 + k)) (by norm_num [pf, Finset.prod_range_succ]) (mul_pos (by norm_num) (by linarith))
      refine h.trans_eq ?_
      ring
    · have h := T 5 0.677 (5 * (2 * 5 + k)) (by norm_num [pf, Finset.prod_range_succ]) (mul_pos (by norm_num) (by linarith))
      refine h.trans_eq ?_
      ring
    · have h := T 6 0.677 (6 * (2 * 6 + k)) (by norm_num [pf, Finset.prod_range_succ]) (mul_pos (by norm_num) (by linarith))
      refine h.trans_eq ?_
      ring
    · have h := T 7 0.677 (7 * (2 * 7 + k)) (by norm_num [pf, Finset.prod_range_succ]) (mul_pos (by norm_num) (by linarith))
      refine h.trans_eq ?_
      ring
    · have h := T 8 0.677 (8 * (2 * 8 + k)) (by norm_num [pf, Finset.prod_range_succ]) (mul_pos (by norm_num) (by linarith))
      refine h.trans_eq ?_
      ring
    · have h := T 9 0.677 (9 * (2 * 9 + k)) (by norm_num [pf, Finset.prod_range_succ]) (mul_pos (by norm_num) (by linarith))
      refine h.trans_eq ?_
      ring
    · have h := T 10 0.677 (10 * (2 * 10 + k)) (by norm_num [pf, Finset.prod_range_succ]) (mul_pos (by norm_num) (by linarith))
      refine h.trans_eq ?_
      ring
  have main : ps_T (1 - n) k ≤ ps_T (1 - n) 0 - z * ((2 - k) * (n * s15_c10 k)) := by
    have := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left c10 (by linarith : (0:ℝ) ≤ 2 - k)) z0
    linarith
  have ez : (1 - n) / (1 - k / 2) = (1 - n) + (1 - n) * z := by
    have : 2 - k ≠ 0 := by linarith
    have : 1 - k / 2 ≠ 0 := by linarith
    rw [hz]; field_simp; ring
  have aG : (1 - n) / Gamma (1 + n) ≤ 1 - 0.42 * n - 1.04 * n ^ 2 := by
    rw [div_eq_mul_one_div]
    refine (mul_le_mul_of_nonneg_left G l0.le).trans ?_
    nlinarith only [n0, n1, mul_nonneg (sq_nonneg n) (sub_nonneg.2 n1)]
  have G48 : 1.048 ≤ 1 / Gamma (1 + n) := by
    refine le_trans ?_ Glo
    have := mul_nonneg (sub_nonneg.2 n0) (sub_nonneg.2 n1)
    nlinarith only [this, n0, n1]
  set C := (2 - k) * s15_c10 k with hC
  have C0 : 0 ≤ C := by
    refine mul_nonneg (by linarith) ?_
    unfold s15_c10
    have p : ∀ a m : ℝ, 0 ≤ a → 0 ≤ m → 0 ≤ a / (m * (2 * m + k)) := fun a m a0 m0 =>
      div_nonneg a0 (mul_nonneg m0 (by linarith))
    repeat' apply add_nonneg
    all_goals exact p _ _ (by norm_num) (by norm_num)
  have nC : 1.048 * (n * C) ≤ n * C / Gamma (1 + n) := by
    have := mul_le_mul_of_nonneg_left G48 (mul_nonneg (show 0 ≤ n by linarith) C0)
    rw [mul_one_div] at this
    linarith
  have eK : Kj (1 - n) k = ((1 - n) / (1 - k / 2) + ps_T (1 - n) k) / Gamma (1 + n) := by
    rw [Kj, show 2 - (1 - n) = 1 + n by ring]; rfl
  have le : Kj (1 - n) k ≤ (1 - n + ps_T (1 - n) 0) / Gamma (1 + n)
      + z * ((1 - n) / Gamma (1 + n) - n * C / Gamma (1 + n)) := by
    rw [eK, ez]
    have e : (1 - n + ps_T (1 - n) 0) / Gamma (1 + n) + z * ((1 - n) / Gamma (1 + n) - n * C / Gamma (1 + n))
        = (1 - n + ps_T (1 - n) 0 + z * (1 - n - n * C)) / Gamma (1 + n) := by ring
    rw [e]
    refine div_le_div_of_nonneg_right ?_ G0.le
    have : z * ((2 - k) * (n * s15_c10 k)) = z * (n * C) := by rw [hC]; ring
    linarith
  refine le.trans (add_le_add hK0 ?_)
  rw [mul_comm (1 - E * n)]
  refine mul_le_mul_of_nonneg_left ?_ z0
  have := mul_le_mul_of_nonneg_left hE (by linarith : 0 ≤ n)
  linarith

/-- BLOCK-SERIES with the band constant: `2.066` on A, `2.064` on B -/
lemma s15_Ka_H {n k H₀ D K : ℝ} (hK0 : (1 - n + ps_T (1 - n) 0) / Gamma (1 + n) ≤ H₀) (n0 : 0.1 ≤ n) (n1 : n ≤ 0.15)
    (k0 : 0 ≤ k) (kK : k ≤ K) (K2 : K < 2) (hD : D ≤ 0.524 + 1.048 * ((2 - K) * s15_c10 K)) :
    Kj (1 - n) k ≤ H₀ + (1 - D * n) * (k / (2 - k)) := by
  have t' : ∀ a m : ℝ, 0 ≤ a → 1 ≤ m → a / (m * (2 * m + K)) ≤ a / (m * (2 * m + k)) := fun a m a0 m1 =>
    div_le_div_of_nonneg_left a0 (mul_pos (by linarith) (by linarith))
      (mul_le_mul_of_nonneg_left (by linarith) (by linarith))
  have p : ∀ a m : ℝ, 0 ≤ a → 1 ≤ m → 0 ≤ a / (m * (2 * m + K)) := fun a m a0 m1 =>
    div_nonneg a0 (mul_nonneg (by linarith) (by linarith))
  have c : s15_c10 K ≤ s15_c10 k := by
    unfold s15_c10
    repeat' apply add_le_add
    all_goals exact t' _ _ (by norm_num) (by norm_num)
  have c0 : 0 ≤ s15_c10 K := by
    unfold s15_c10
    repeat' apply add_nonneg
    all_goals exact p _ _ (by norm_num) (by norm_num)
  have m : (2 - K) * s15_c10 K ≤ (2 - k) * s15_c10 k := mul_le_mul (by linarith) c c0 (by linarith)
  exact s15_Ka_tenH (E := D) hK0 n0 n1 k0 (by linarith) (by linarith)

end Smol1
