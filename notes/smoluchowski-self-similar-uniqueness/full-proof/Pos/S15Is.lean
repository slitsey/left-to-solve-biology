import Pos.S15I0
import Pos.S15Ic
import Pos.S15Ig
/-! S15 profile estimates, part s: LOWER-PRICE, convexity in 1/n, monotonicity and the tables. -/
open MeasureTheory Set Filter Topology Real Bio.smoluchowski_self_similar_uniqueness
namespace Smol1
noncomputable section

/-- the shape `α + β y - γ log y + y log(1 - q e^{-c/y})` of `log (n² / L)` in `y = 1/n` -/
lemma si_phiconv {α β γ q c l r : ℝ} (g1 : 1 ≤ γ) (q0 : 0 ≤ q) (q1 : q ≤ 0.429) (c0 : 0.7884 ≤ c) (c1 : c ≤ 0.789)
    (l6 : 6 ≤ l) (r11 : r ≤ 11) :
    ConvexOn ℝ (Icc l r) (fun y => α + β * y - γ * log y + y * log (1 - q * exp (-(c / y)))) := by
  have facts : ∀ y ∈ Icc l r, 0 < y ∧ 0 < 1 - q * exp (-(c / y)) ∧ q * exp (-(c / y)) ≤ 0.4 := by
    intro y hy
    have y0 : 0 < y := by linarith [hy.1]
    have h1 : exp (-(c / y)) ≤ 0.9318 := by
      have h2 : 0.0716 ≤ c / y := by rw [le_div_iff₀ y0]; linarith [hy.2]
      have h3 := add_one_le_exp (0.0716 : ℝ)
      refine (exp_le_exp.2 (neg_le_neg h2)).trans ?_
      rw [exp_neg]
      refine (inv_anti₀ (by norm_num) (show (1.07322:ℝ) ≤ exp 0.0716 from ?_)).trans (by norm_num)
      have h4 := quadratic_le_exp_of_nonneg (show (0:ℝ) ≤ 0.0716 by norm_num)
      refine le_trans (by norm_num) h4
    have := mul_le_mul q1 h1 (exp_pos _).le (by norm_num)
    exact ⟨y0, by linarith, by linarith⟩
  set f' : ℝ → ℝ := fun y => β - γ * y⁻¹ + log (1 - q * exp (-(c / y)))
    - c * (q * exp (-(c / y))) / (y * (1 - q * exp (-(c / y)))) with hf'
  set f'' : ℝ → ℝ := fun y => γ / y ^ 2 - c ^ 2 * (q * exp (-(c / y))) / (y ^ 3 * (1 - q * exp (-(c / y))) ^ 2) with hf''
  have du : ∀ y, y ≠ 0 → HasDerivAt (fun y => q * exp (-(c / y))) (q * exp (-(c / y)) * (c / y ^ 2)) y := by
    intro y y0
    have h := ((((hasDerivAt_inv y0).const_mul c).neg).exp).const_mul q
    have e : (fun y => q * exp (-(c / y))) = fun y => q * exp (-(c * y⁻¹)) := by
      funext z; rw [div_eq_mul_inv]
    rw [e]
    refine h.congr_deriv ?_
    simp only [Pi.neg_apply]
    rw [div_eq_mul_inv c y]; ring
  have d1 : ∀ y ∈ Icc l r, HasDerivAt (fun y => α + β * y - γ * log y + y * log (1 - q * exp (-(c / y)))) (f' y) y := by
    intro y hy
    obtain ⟨y0, u0, _⟩ := facts y hy
    have h1 := ((hasDerivAt_id y).const_mul β).const_add α
    have h2 := (hasDerivAt_log y0.ne').const_mul γ
    have h3 := (hasDerivAt_id y).mul (((du y y0.ne').const_sub 1).log u0.ne')
    refine ((h1.sub h2).add h3).congr_deriv ?_
    simp only [hf', id_eq]
    have := u0.ne'
    have := y0.ne'
    field_simp
    ring
  have d2 : ∀ y ∈ Icc l r, HasDerivAt f' (f'' y) y := by
    intro y hy
    obtain ⟨y0, u0, _⟩ := facts y hy
    have U := du y y0.ne'
    have h1 := ((hasDerivAt_inv y0.ne').const_mul γ).const_sub β
    have h2 := (U.const_sub 1).log u0.ne'
    have h3 := (U.const_mul c).div ((hasDerivAt_id y).mul (U.const_sub 1)) (mul_ne_zero y0.ne' u0.ne')
    refine ((h1.add h2).sub h3).congr_deriv ?_
    simp only [hf'', id_eq, Pi.mul_apply]
    have := u0.ne'
    have := y0.ne'
    field_simp
    ring
  have m : MonotoneOn f' (Icc l r) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (f' := f'') (convex_Icc _ _)
      (fun y hy => (d2 y hy).continuousAt.continuousWithinAt)
      (fun y hy => (d2 y (interior_subset hy)).hasDerivWithinAt) fun y hy => ?_
    have hy' := interior_subset hy
    obtain ⟨y0, u0, u4⟩ := facts y hy'
    have y6 : 6 ≤ y := l6.trans hy'.1
    set u := q * exp (-(c / y)) with hu
    have uu : 0 ≤ u := mul_nonneg q0 (exp_pos _).le
    simp only [hf'', ← hu]
    rw [sub_nonneg, div_le_div_iff₀ (mul_pos (pow_pos y0 3) (pow_pos u0 2)) (pow_pos y0 2)]
    have h1 : c ^ 2 * u ≤ 0.25 := by
      have := mul_le_mul (pow_le_pow_left₀ (by linarith) c1 2) u4 uu (by positivity)
      exact this.trans (by norm_num)
    have h2 : 0.36 ≤ (1 - u) ^ 2 := by
      have := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 0.6) (show 0.6 ≤ 1 - u by linarith) 2
      exact le_trans (by norm_num) this
    have h3 : c ^ 2 * u ≤ γ * y * (1 - u) ^ 2 := by
      have := mul_le_mul (mul_le_mul g1 y6 (by norm_num) (by linarith)) h2 (by norm_num)
        (mul_nonneg (by linarith) y0.le)
      linarith
    have h4 := mul_le_mul_of_nonneg_right h3 (pow_nonneg y0.le 2)
    linear_combination h4
  have e : EqOn f' (deriv (fun y => α + β * y - γ * log y + y * log (1 - q * exp (-(c / y))))) (interior (Icc l r)) :=
    fun y hy => (d1 y (interior_subset hy)).deriv.symm
  exact MonotoneOn.convexOn_of_deriv (convex_Icc _ _)
    (fun y hy => (d1 y hy).continuousAt.continuousWithinAt)
    (fun y hy => (d1 y (interior_subset hy)).differentiableAt.differentiableWithinAt)
    ((m.mono interior_subset).congr e)

lemma si_c22 : 0.7884 ≤ log 2.2 ∧ log 2.2 ≤ 0.789 := by
  have e : log (2.2:ℝ) = log 2 + log (11 / 10) := by rw [← log_mul two_ne_zero (by norm_num)]; norm_num
  have h1 : 0.0953 ≤ log (11 / 10 : ℝ) := si_llb (by norm_num) (by norm_num)
  have h2 : log (11 / 10 : ℝ) ≤ 0.0954 := si_lub (by norm_num) (by norm_num)
  have := log_two_gt_d9
  have := log_two_lt_d9
  constructor <;> linarith

lemma si_u {q y : ℝ} : q / (2.2:ℝ) ^ (1 / y) = q * exp (-(log 2.2 / y)) := by
  rw [rpow_def_of_pos (by norm_num), exp_neg, div_eq_mul_inv, mul_one_div]

lemma si_qC {n q : ℝ} (n0 : 0 ≤ n) (q1 : q ≤ 0.429) : 0 < 1 - q / (2.2:ℝ) ^ n := by
  have C1 : (1:ℝ) ≤ 2.2 ^ n := one_le_rpow (by norm_num) n0
  rw [sub_pos, div_lt_one (by linarith)]; linarith

lemma si_logLA {n q : ℝ} (n0 : 0 < n) (q1 : q ≤ 0.429) :
    log (si_LA n q) = log (1.038 * 1.063 * 0.447) + ps_G (max 0.18 q)
      - (0.5479 + log (1 - q / (2.2:ℝ) ^ n)) / n - 1.024 - log (0.664 / n) - log (max 0.25 q / 0.40) := by
  have e : si_LA n q = (1.038 * 1.063 * 0.447) * exp (ps_G (max 0.18 q) - (si_HA n
      + n * log (max 0.25 q / 0.40) + log (1 - q / (2.2:ℝ) ^ n)) / n + (0.045 + 0.0034 / n)) := by
    rw [exp_add]; unfold si_LA si_UA si_U; ring
  rw [e, log_mul (by norm_num) (exp_pos _).ne', log_exp, si_HA]
  have := n0.ne'
  field_simp
  ring

lemma si_logLB {n q : ℝ} (n0 : 0 < n) (q1 : q ≤ 0.429) :
    log (si_LB n q) = log (1.038 * 1.063 * 0.463) + ps_G (max 0.18 q)
      - (0.6127 - 0.00804 + 0.13 * log (1.78 * 1.005 * 0.40 / 0.13) + 0.13 * log (max 0.25 q / 0.40)
          + log (1 - q / (2.2:ℝ) ^ n)) / n - 0.73 := by
  have e : si_LB n q = (1.038 * 1.063 * 0.463) * exp (ps_G (max 0.18 q) - (si_HB n
      + 0.13 * log (max 0.25 q / 0.40) + log (1 - q / (2.2:ℝ) ^ n)) / n
      + (0.00754 + 0.0055 + 0.04 * (n - 0.125)) / n) := by
    rw [exp_add]; unfold si_LB si_UB si_U; ring
  rw [e, log_mul (by norm_num) (exp_pos _).ne', log_exp, si_HB]
  have := n0.ne'
  field_simp
  ring

theorem si_convA_pf {q : ℝ} (q0 : 0 ≤ q) (q1 : q ≤ 0.429) :
    ConvexOn ℝ (Icc (8:ℝ) 10) (fun y => log ((1 / y) ^ 2 / si_LA (1 / y) q)) := by
  have h := si_phiconv (α := log 0.664 - log (1.038 * 1.063 * 0.447) - ps_G (max 0.18 q) + log (max 0.25 q / 0.40)
      + 1.024) (β := 0.5479) (γ := 1) (q := q) (c := log 2.2) (l := 8) (r := 10) le_rfl q0 q1 si_c22.1 si_c22.2
    (by norm_num) (by norm_num)
  refine h.congr fun y hy => ?_
  have y0 : 0 < y := by linarith [hy.1]
  have n0 : 0 < 1 / y := by positivity
  rw [log_div (pow_ne_zero 2 n0.ne') (si_LA_pos _ _).ne', log_pow, si_logLA n0 q1, si_u, one_div, log_inv,
    show (0.664 : ℝ) / y⁻¹ = 0.664 * y by rw [div_inv_eq_mul], log_mul (by norm_num) y0.ne']
  push_cast
  field_simp
  ring

theorem si_convB_pf {q : ℝ} (q0 : 0 ≤ q) (q1 : q ≤ 0.429) :
    ConvexOn ℝ (Icc (20 / 3 : ℝ) 8) (fun y => log ((1 / y) ^ 2 / si_LB (1 / y) q)) := by
  have h := si_phiconv (α := - log (1.038 * 1.063 * 0.463) - ps_G (max 0.18 q) + 0.73)
    (β := 0.6127 - 0.00804 + 0.13 * log (1.78 * 1.005 * 0.40 / 0.13) + 0.13 * log (max 0.25 q / 0.40))
    (γ := 2) (q := q) (c := log 2.2) (l := 20 / 3) (r := 8) (by norm_num) q0 q1 si_c22.1 si_c22.2
    (by norm_num) (by norm_num)
  refine h.congr fun y hy => ?_
  have y0 : 0 < y := by linarith [hy.1]
  have n0 : 0 < 1 / y := by positivity
  rw [log_div (pow_ne_zero 2 n0.ne') (si_LB_pos _ _).ne', log_pow, si_logLB n0 q1, si_u, one_div, log_inv]
  push_cast
  field_simp
  ring

/-- `q / (C - q) > n₀` and `E ≥ 0`: the price increases with the height -/
lemma si_monoG {n n0 K : ℝ} {F : ℝ → ℝ} (np : 0.10 ≤ n) (n1 : n ≤ 0.15) (k0 : 0 ≤ n0) (k1 : n0 ≤ 0.13)
    (e : ∀ q ∈ Icc (0.28:ℝ) 0.429, F q = K + ps_G q - (n0 * log q + log (1 - q / (2.2:ℝ) ^ n)) / n) :
    MonotoneOn F (Icc 0.28 0.429) := by
  have np0 : 0 < n := by linarith
  have C1 : 1 ≤ (2.2:ℝ) ^ n := one_le_rpow (by norm_num) (by linarith)
  have C2 : (2.2:ℝ) ^ n ≤ 1.126 := by
    have h := (ps_C (a := 1 - n) (by linarith) (by linarith)).2
    rwa [show 1 - (1 - n) = n by ring] at h
  set C := (2.2:ℝ) ^ n with hC
  set G : ℝ → ℝ := fun q => K + ps_G q - (n0 * log q + log (1 - q / C)) / n with hG
  have m : MonotoneOn G (Icc 0.28 0.429) := by
    have d : ∀ q ∈ Icc (0.28:ℝ) 0.429, ∃ d, HasDerivAt G d q ∧ 0 ≤ d := by
      intro q hq
      have q0 : 0 < q := by linarith [hq.1]
      have qC : 0 < 1 - q / C := by rw [sub_pos, div_lt_one (by linarith)]; linarith [hq.2]
      have Cq : 0 < C - q := by linarith [hq.2]
      have h1 := (ps_G_deriv q0 (by linarith [hq.2])).const_add K
      have h2 := (hasDerivAt_log q0.ne').const_mul n0
      have h3 := (((hasDerivAt_id q).div_const C).const_sub 1).log qC.ne'
      refine ⟨_, h1.sub ((h2.add h3).div_const n), ?_⟩
      have E0 : 0 ≤ ps_E q := by
        have d' : 0 < 2 - 2.67 * q := by linarith [hq.2]
        unfold ps_E
        refine mul_nonneg (div_nonneg (by norm_num) (sq_nonneg _)) (sub_nonneg.2 ?_)
        have a1 : 1.2 ≤ 2.2 * (1 - 0.89 * q) / (2 - 2.67 * q) := by
          rw [le_div_iff₀ d']; linarith [hq.1]
        have a2 : 0.18 ≤ log 1.2 := si_llb (by norm_num) (by norm_num)
        have a3 : 0.006 / (2 - 2.67 * q) ≤ 0.01 := by rw [div_le_iff₀ d']; linarith [hq.2]
        have := log_le_log (by norm_num) a1
        linarith
      have key : n0 * q⁻¹ + -(1 / C) / (1 - q / C) ≤ 0 := by
        have e1 : -(1 / C) / (1 - q / C) = -(1 / (C - q)) := by
          have := Cq.ne'
          have : C ≠ 0 := by linarith
          field_simp
        rw [e1, ← sub_eq_add_neg, sub_nonpos, ← div_eq_mul_inv, div_le_div_iff₀ q0 Cq, one_mul]
        have := mul_le_mul k1 (show C - q ≤ 1.126 - q by linarith) Cq.le (by norm_num)
        linarith [hq.1]
      have := div_nonpos_of_nonpos_of_nonneg key np0.le
      simp only [id_eq]
      linarith
    choose! d hd d0 using d
    exact monotoneOn_of_hasDerivWithinAt_nonneg (f' := d) (convex_Icc _ _)
      (fun q hq => (hd q hq).continuousAt.continuousWithinAt)
      (fun q hq => (hd q (interior_subset hq)).hasDerivWithinAt) (fun q hq => d0 q (interior_subset hq))
  intro x hx y hy xy
  rw [e x hx, e y hy]
  exact m hx hy xy

theorem si_monoA_pf {n : ℝ} (n0 : 0.10 ≤ n) (n1 : n ≤ 0.125) : MonotoneOn (si_LA n) (Icc 0.28 0.429) := by
  have np : 0 < n := by linarith
  have m : MonotoneOn (fun q => log (si_LA n q)) (Icc 0.28 0.429) := by
    refine si_monoG (n := n) (n0 := n) (K := log (1.038 * 1.063 * 0.447) - 0.5479 / n - 1.024 - log (0.664 / n)
      + log 0.40) n0 (by linarith) np.le (by linarith) fun q hq => ?_
    have q0 : 0 < q := by linarith [hq.1]
    have e1 : max 0.18 q = q := max_eq_right (by linarith [hq.1])
    have e2 : max 0.25 q = q := max_eq_right (by linarith [hq.1])
    rw [si_logLA np hq.2, e1, e2, log_div q0.ne' (by norm_num)]
    have := np.ne'
    field_simp
    ring
  intro x hx y hy xy
  exact (log_le_log_iff (si_LA_pos _ _) (si_LA_pos _ _)).1 (m hx hy xy)

theorem si_monoB_pf {n : ℝ} (n0 : 0.125 ≤ n) (n1 : n ≤ 0.15) : MonotoneOn (si_LB n) (Icc 0.28 0.429) := by
  have np : 0 < n := by linarith
  have m : MonotoneOn (fun q => log (si_LB n q)) (Icc 0.28 0.429) := by
    refine si_monoG (n := n) (n0 := 0.13) (K := log (1.038 * 1.063 * 0.463) - (0.6127 - 0.00804
      + 0.13 * log (1.78 * 1.005 * 0.40 / 0.13) - 0.13 * log 0.40) / n - 0.73) (by linarith) n1 (by norm_num) le_rfl
      fun q hq => ?_
    have q0 : 0 < q := by linarith [hq.1]
    have e1 : max 0.18 q = q := max_eq_right (by linarith [hq.1])
    have e2 : max 0.25 q = q := max_eq_right (by linarith [hq.1])
    rw [si_logLB np hq.2, e1, e2, log_div q0.ne' (by norm_num)]
    have := np.ne'
    field_simp
    ring
  intro x hx y hy xy
  exact (log_le_log_iff (si_LB_pos _ _) (si_LB_pos _ _)).1 (m hx hy xy)

/-! #### direct endpoint substitution -/

lemma si_lo {x y c s : ℝ} (k : ℤ) (e : x = 2 ^ k * y) (y0 : 0 < y) (hs : s ≤ log y)
    (h1 : c ≤ s + k * 0.6931471803) (h2 : c ≤ s + k * 0.6931471808) : c ≤ log x := by
  rw [e, log_mul (zpow_ne_zero _ two_ne_zero) y0.ne', log_zpow]
  have a := log_two_gt_d9
  have b := log_two_lt_d9
  rcases le_total (0:ℝ) k with h | h
  · have := mul_le_mul_of_nonneg_left a.le h
    linarith
  · have := mul_le_mul_of_nonpos_left b.le h
    linarith
lemma si_hi {x y c s : ℝ} (k : ℤ) (e : x = 2 ^ k * y) (y0 : 0 < y) (hs : log y ≤ s)
    (h1 : s + k * 0.6931471803 ≤ c) (h2 : s + k * 0.6931471808 ≤ c) : log x ≤ c := by
  rw [e, log_mul (zpow_ne_zero _ two_ne_zero) y0.ne', log_zpow]
  have a := log_two_gt_d9
  have b := log_two_lt_d9
  rcases le_total (0:ℝ) k with h | h
  · have := mul_le_mul_of_nonneg_left b.le h
    linarith
  · have := mul_le_mul_of_nonpos_left a.le h
    linarith

/-- NEXT-GROWTH: `E ≥ g` from the midpoint `x₀` on, and the midpoint rule for `G` -/
lemma si_Gmid {q x0 g l : ℝ} (hq : 2 * x0 - 0.18 ≤ q) (q1 : q ≤ 0.419) (x1 : 0.18 ≤ x0) (x2 : x0 ≤ 0.3)
    (h : l ≤ log (2.2 * (1 - 0.89 * x0) / (2 - 2.67 * x0))) (l0 : 0.005 ≤ l)
    (hg : g ≤ 1.126 / (1.126 - x0) ^ 2 * (l - 0.005)) : (q - 0.18) * g ≤ ps_G q := by
  have m1 := ps_G_mid (x := 0.18) (y := q) le_rfl (by linarith) (by linarith)
  have z : ps_G 0.18 = 0 := intervalIntegral.integral_same
  rw [z, sub_zero] at m1
  refine le_trans (mul_le_mul_of_nonneg_left ?_ (by linarith)) m1
  set x := (0.18 + q) / 2 with hx
  have xx : x0 ≤ x := by rw [hx]; linarith
  have x3 : x ≤ 0.2995 := by rw [hx]; linarith
  have d : 0 < 2 - 2.67 * x := by linarith
  have d0 : 0 < 2 - 2.67 * x0 := by linarith
  unfold ps_E
  refine hg.trans (mul_le_mul ?_ ?_ (by linarith) (div_nonneg (by norm_num) (sq_nonneg _)))
  · exact div_le_div_of_nonneg_left (by norm_num) (pow_pos (by linarith) 2)
      (pow_le_pow_left₀ (by linarith) (by linarith) 2)
  · have r : 2.2 * (1 - 0.89 * x0) / (2 - 2.67 * x0) ≤ 2.2 * (1 - 0.89 * x) / (2 - 2.67 * x) := by
      rw [div_le_div_iff₀ d0 d]; linarith
    have := log_le_log (div_pos (by linarith) d0) r
    have : 0.006 / (2 - 2.67 * x) ≤ 0.005 := by rw [div_le_iff₀ d]; linarith
    linarith

lemma si_G1 {q : ℝ} (hq : 0.28 ≤ q) (q1 : q ≤ 0.419) : (q - 0.18) * 0.31 ≤ ps_G q :=
  si_Gmid (x0 := 0.23) (l := 0.2329) (by linarith) q1 (by norm_num) (by norm_num) (si_llb (by norm_num) (by norm_num))
    (by norm_num) (by norm_num)
lemma si_G2 {q : ℝ} (hq : 0.32 ≤ q) (q1 : q ≤ 0.419) : (q - 0.18) * 0.35 ≤ ps_G q :=
  si_Gmid (x0 := 0.25) (l := 0.2496) (by linarith) q1 (by norm_num) (by norm_num) (si_llb (by norm_num) (by norm_num))
    (by norm_num) (by norm_num)
lemma si_G3 {q : ℝ} (hq : 0.37 ≤ q) (q1 : q ≤ 0.419) : (q - 0.18) * 0.41 ≤ ps_G q :=
  si_Gmid (x0 := 0.275) (l := 0.2719) (by linarith) q1 (by norm_num) (by norm_num) (si_llb (by norm_num) (by norm_num))
    (by norm_num) (by norm_num)

/-- a convex function of `1/n` is bounded by its ends: lower bounds of `log (L/n²)` -/
lemma si_ends {L : ℝ → ℝ} {l r n c : ℝ} (cv : ConvexOn ℝ (Icc l r) (fun y => log ((1 / y) ^ 2 / L (1 / y))))
    (l0 : 0 < l) (h1 : l ≤ 1 / n) (h2 : 1 / n ≤ r) (Lp : ∀ m, 0 < L m) (n0 : 0 < n)
    (e1 : c ≤ log (L (1 / l)) - 2 * log (1 / l)) (e2 : c ≤ log (L (1 / r)) - 2 * log (1 / r)) :
    c ≤ log (L n) - 2 * log n := by
  have lr : l ≤ r := h1.trans h2
  have k := cv.le_max_of_mem_Icc (left_mem_Icc.2 lr) (right_mem_Icc.2 lr) ⟨h1, h2⟩
  have E : ∀ y, 0 < y → log ((1 / y) ^ 2 / L (1 / y)) = -(log (L (1 / y)) - 2 * log (1 / y)) := by
    intro y y0
    rw [log_div (pow_ne_zero 2 (ne_of_gt (one_div_pos.2 y0))) (Lp _).ne', log_pow]; push_cast; ring
  rw [E l l0, E r (l0.trans_le lr), E (1 / n) (one_div_pos.2 n0), one_div_one_div] at k
  have := max_le (neg_le_neg e1) (neg_le_neg e2)
  linarith

lemma si_entY {L n q v w c : ℝ} (Lp : 0 < L) (n0 : 0 < n) (q0 : 0 < q) (v0 : 0 < v) (h : c ≤ log L - 2 * log n)
    (hw : w ≤ log (v / q ^ 2)) (num : 0.013 - w ≤ c) : exp 0.013 * n ^ 2 * q ^ 2 / L ≤ v := by
  have q2 : 0 < q ^ 2 := pow_pos q0 2
  have n2 : 0 < n ^ 2 := pow_pos n0 2
  have a : 0 < exp 0.013 * n ^ 2 := mul_pos (exp_pos _) n2
  rw [log_div v0.ne' q2.ne', log_pow] at hw
  rw [← log_le_log_iff (div_pos (mul_pos a q2) Lp) v0, log_div (mul_pos a q2).ne' Lp.ne', log_mul a.ne' q2.ne',
    log_mul (exp_pos _).ne' n2.ne', log_exp, log_pow, log_pow]
  push_cast at hw ⊢
  linarith

lemma si_entL {L n k lk c : ℝ} (Lp : 0 < L) (n0 : 0 < n) (k0 : 0 < k) (h : c ≤ log L - 2 * log n)
    (hk : log k ≤ lk) (num : lk ≤ c) : k * n ^ 2 ≤ L := by
  rw [← log_le_log_iff (mul_pos k0 (pow_pos n0 2)) Lp, log_mul k0.ne' (pow_pos n0 2).ne', log_pow]
  push_cast
  linarith

lemma si_lqn {x y l : ℝ} (e : x = y⁻¹) (h : -l ≤ log y) : log x ≤ l := by
  rw [e, log_inv]; linarith

lemma si_numA : (-0.706815:ℝ) ≤ log (1.038 * 1.063 * 0.447) ∧ log (0.664 / 0.10 : ℝ) ≤ 1.893113 ∧
    log (0.664 / 0.125 : ℝ) ≤ 1.669970 ∧ log (0.10:ℝ) ≤ -2.302584 ∧ log (0.125:ℝ) ≤ -2.079440 := by
  have h2 := log_two_lt_d9
  have h2' := log_two_gt_d9
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · have e : log (1.038 * 1.063 * 0.447 : ℝ) = -log (1 / (1.038 * 1.063 * 0.447)) := by
      rw [← log_inv, one_div, inv_inv]
    have e2 : log (1 / (1.038 * 1.063 * 0.447) : ℝ) = log 2 + log (1 / (1.038 * 1.063 * 0.447) / 2) := by
      rw [← log_mul two_ne_zero (by norm_num)]; congr 1; ring
    have : log (1 / (1.038 * 1.063 * 0.447) / 2 : ℝ) ≤ 0.013665 := si_lub (by norm_num) (by norm_num)
    linarith
  · have e : log (0.664 / 0.10 : ℝ) = 3 * log 2 + log (0.83 : ℝ)⁻¹⁻¹ - 0 := by
      rw [inv_inv, sub_zero, show (3:ℝ) * log 2 = log (2 ^ 3) by rw [log_pow]; norm_num,
        ← log_mul (by norm_num) (by norm_num)]; norm_num
    have : log (0.83 : ℝ)⁻¹⁻¹ ≤ -0.186329 := by
      rw [log_inv]
      have : 0.186329 ≤ log (0.83 : ℝ)⁻¹ := si_llb (by norm_num) (by norm_num)
      linarith
    linarith
  · have e : log (0.664 / 0.125 : ℝ) = 2 * log 2 + log (1.328 : ℝ) := by
      rw [show (2:ℝ) * log 2 = log (2 ^ 2) by rw [log_pow]; norm_num, ← log_mul (by norm_num) (by norm_num)]; norm_num
    have : log (1.328 : ℝ) ≤ 0.283675 := si_lub (by norm_num) (by norm_num)
    linarith
  · have e : log (0.10:ℝ) = -(3 * log 2 + log 1.25) := by
      rw [show (3:ℝ) * log 2 = log (2 ^ 3) by rw [log_pow]; norm_num, ← log_mul (by norm_num) (by norm_num),
        ← log_inv]; norm_num
    have : 0.223143 ≤ log (1.25:ℝ) := si_llb (by norm_num) (by norm_num)
    linarith
  · have e : log (0.125:ℝ) = -(3 * log 2) := by
      rw [show (3:ℝ) * log 2 = log (2 ^ 3) by rw [log_pow]; norm_num, ← log_inv]; norm_num
    linarith

lemma si_numB : (-0.671645:ℝ) ≤ log (1.038 * 1.063 * 0.463) ∧ log (1.78 * 1.005 * 0.40 / 0.13 : ℝ) ≤ 1.705540 ∧
    log (0.15:ℝ) ≤ -1.897119 ∧ log (0.125:ℝ) ≤ -2.079440 := by
  have h2 := log_two_lt_d9
  have h2' := log_two_gt_d9
  refine ⟨?_, ?_, ?_, si_numA.2.2.2.2⟩
  · have e : log (1.038 * 1.063 * 0.463 : ℝ) = -log (1 / (1.038 * 1.063 * 0.463)) := by
      rw [← log_inv, one_div, inv_inv]
    have : log (1 / (1.038 * 1.063 * 0.463) : ℝ) ≤ 0.671645 := by
      have e3 : log (1 / (1.038 * 1.063 * 0.463) : ℝ) = log 2 - log (2 * (1.038 * 1.063 * 0.463)) := by
        rw [one_div, log_inv, log_mul two_ne_zero (by norm_num)]; ring
      have : 0.021505 ≤ log (2 * (1.038 * 1.063 * 0.463) : ℝ) := si_llb (by norm_num) (by norm_num)
      linarith
    linarith
  · have e : log (1.78 * 1.005 * 0.40 / 0.13 : ℝ) = 2 * log 2 + log (1.78 * 1.005 * 0.40 / 0.13 / 4) := by
      rw [show (2:ℝ) * log 2 = log (2 ^ 2) by rw [log_pow]; norm_num, ← log_mul (by norm_num) (by norm_num)]
      congr 1; ring
    have : log (1.78 * 1.005 * 0.40 / 0.13 / 4 : ℝ) ≤ 0.319237 := si_lub (by norm_num) (by norm_num)
    linarith
  · have e : log (0.15:ℝ) = -(3 * log 2 - log 1.2) := by
      rw [show (3:ℝ) * log 2 = log (2 ^ 3) by rw [log_pow]; norm_num, ← log_div (by norm_num) (by norm_num),
        ← log_inv]; norm_num
    have : log (1.2:ℝ) ≤ 0.182322 := si_lub (by norm_num) (by norm_num)
    linarith

lemma si_Cu {q n C m : ℝ} (q0 : 0 ≤ q) (q1 : q ≤ 0.429) (n0 : 0 ≤ n) (hC : (2.2:ℝ) ^ n ≤ C) (C1 : 1 ≤ C)
    (h : m ≤ log (1 / (1 - q / C))) : log (1 - q / (2.2:ℝ) ^ n) ≤ -m := by
  rw [one_div, log_inv] at h
  have p : (0:ℝ) < 2.2 ^ n := rpow_pos_of_pos (by norm_num) _
  have := log_le_log (si_qC n0 q1) (sub_le_sub_left (div_le_div_of_nonneg_left q0 p hC) 1)
  linarith

lemma si_rootU {x l r : ℝ} {p q : ℕ} (x0 : 0 ≤ x) (l0 : 0 ≤ l) (q0 : q ≠ 0) (h : l ^ p ≤ x ^ q)
    (e : r = (p:ℝ) / q) : l ^ r ≤ x := by
  have h1 : (l ^ p) ^ ((q:ℝ)⁻¹) ≤ (x ^ q) ^ ((q:ℝ)⁻¹) :=
    rpow_le_rpow (pow_nonneg l0 _) h (by positivity)
  rw [pow_rpow_inv_natCast x0 q0, ← rpow_natCast l p, ← rpow_mul l0] at h1
  rwa [e, div_eq_mul_inv]

/-- the endpoint substitution of LOWER-PRICE, band A -/
lemma si_phiA {q g c lq m1 m2 n : ℝ} (q2 : 0.28 ≤ q) (q4 : q ≤ 0.414) (hG : (q - 0.18) * g ≤ ps_G q)
    (hq : log (q / 0.40) ≤ lq) (h1 : m1 ≤ log (1 / (1 - q / 1.0821))) (h2 : m2 ≤ log (1 / (1 - q / 1.1036)))
    (num1 : c ≤ -0.706815 + (q - 0.18) * g - lq - (0.5479 - m1) * 10 - 1.024 - 1.893113 + 2 * 2.302584)
    (num2 : c ≤ -0.706815 + (q - 0.18) * g - lq - (0.5479 - m2) * 8 - 1.024 - 1.669970 + 2 * 2.079440)
    (n0 : 0.10 ≤ n) (n1 : n ≤ 0.125) : c ≤ log (si_LA n q) - 2 * log n := by
  obtain ⟨kP, k10, k125, l10, l125⟩ := si_numA
  have np : 0 < n := by linarith
  have q0 : 0 ≤ q := by linarith
  have q9 : q ≤ 0.429 := by linarith
  have e : ∀ m : ℝ, 0 < m → log (si_LA m q) - 2 * log m = log (1.038 * 1.063 * 0.447) + ps_G q
      - (0.5479 + log (1 - q / (2.2:ℝ) ^ m)) / m - 1.024 - log (0.664 / m) - log (q / 0.40) - 2 * log m := by
    intro m m0
    rw [si_logLA m0 q9, show max (0.18:ℝ) q = q from max_eq_right (by linarith),
      show max (0.25:ℝ) q = q from max_eq_right (by linarith)]
  refine si_ends (L := fun m => si_LA m q) (l := 8) (r := 10) (si_convA_pf q0 q9)
    (by norm_num) (by rw [le_div_iff₀ np]; linarith) (by rw [div_le_iff₀ np]; linarith)
    (fun _ => si_LA_pos _ _) np ?_ ?_
  · rw [show (1 / 8 : ℝ) = 0.125 by norm_num, e _ (by norm_num)]
    have u := si_Cu (n := 0.125) q0 q9 (by norm_num) (C := 1.1036)
      (si_rootU (p := 1) (q := 8) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)) (by norm_num) h2
    have d : (0.5479 + log (1 - q / (2.2:ℝ) ^ (0.125:ℝ))) / 0.125 ≤ (0.5479 - m2) * 8 := by
      rw [div_le_iff₀ (by norm_num)]; linarith
    linarith
  · rw [show (1 / 10 : ℝ) = 0.10 by norm_num, e _ (by norm_num)]
    have u := si_Cu (n := 0.10) q0 q9 (by norm_num) (C := 1.0821)
      (si_rootU (p := 1) (q := 10) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)) (by norm_num) h1
    have d : (0.5479 + log (1 - q / (2.2:ℝ) ^ (0.10:ℝ))) / 0.10 ≤ (0.5479 - m1) * 10 := by
      rw [div_le_iff₀ (by norm_num)]; linarith
    linarith

/-- band B -/
lemma si_phiB {q g c lq m1 m2 n : ℝ} (q2 : 0.28 ≤ q) (q4 : q ≤ 0.414) (hG : (q - 0.18) * g ≤ ps_G q)
    (hq : log (q / 0.40) ≤ lq) (h1 : m1 ≤ log (1 / (1 - q / 1.1036))) (h2 : m2 ≤ log (1 / (1 - q / 1.1257)))
    (num1 : c ≤ -0.671645 + (q - 0.18) * g - (0.6127 - 0.00804 + 0.13 * 1.705540 + 0.13 * lq - m1) * 8 - 0.73
      + 2 * 2.079440)
    (num2 : c ≤ -0.671645 + (q - 0.18) * g - (0.6127 - 0.00804 + 0.13 * 1.705540 + 0.13 * lq - m2) * (20 / 3) - 0.73
      + 2 * 1.897119)
    (n0 : 0.125 ≤ n) (n1 : n ≤ 0.15) : c ≤ log (si_LB n q) - 2 * log n := by
  obtain ⟨kP, k1, l15, l125⟩ := si_numB
  have np : 0 < n := by linarith
  have q0 : 0 ≤ q := by linarith
  have q9 : q ≤ 0.429 := by linarith
  have e : ∀ m : ℝ, 0 < m → log (si_LB m q) - 2 * log m = log (1.038 * 1.063 * 0.463) + ps_G q
      - (0.6127 - 0.00804 + 0.13 * log (1.78 * 1.005 * 0.40 / 0.13) + 0.13 * log (q / 0.40)
          + log (1 - q / (2.2:ℝ) ^ m)) / m - 0.73 - 2 * log m := by
    intro m m0
    rw [si_logLB m0 q9, show max (0.18:ℝ) q = q from max_eq_right (by linarith),
      show max (0.25:ℝ) q = q from max_eq_right (by linarith)]
  refine si_ends (L := fun m => si_LB m q) (l := 20 / 3) (r := 8) (si_convB_pf q0 q9)
    (by norm_num) (by rw [le_div_iff₀ np]; linarith) (by rw [div_le_iff₀ np]; linarith)
    (fun _ => si_LB_pos _ _) np ?_ ?_
  · rw [show (1 / (20 / 3) : ℝ) = 0.15 by norm_num, e _ (by norm_num)]
    have u := si_Cu (n := 0.15) q0 q9 (by norm_num) (C := 1.1257)
      (si_rootU (p := 3) (q := 20) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)) (by norm_num) h2
    have d : (0.6127 - 0.00804 + 0.13 * log (1.78 * 1.005 * 0.40 / 0.13) + 0.13 * log (q / 0.40)
        + log (1 - q / (2.2:ℝ) ^ (0.15:ℝ))) / 0.15
        ≤ (0.6127 - 0.00804 + 0.13 * 1.705540 + 0.13 * lq - m2) * (20 / 3) := by
      rw [div_le_iff₀ (by norm_num)]; linarith
    linarith
  · rw [show (1 / 8 : ℝ) = 0.125 by norm_num, e _ (by norm_num)]
    have u := si_Cu (n := 0.125) q0 q9 (by norm_num) (C := 1.1036)
      (si_rootU (p := 1) (q := 8) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)) (by norm_num) h1
    have d : (0.6127 - 0.00804 + 0.13 * log (1.78 * 1.005 * 0.40 / 0.13) + 0.13 * log (q / 0.40)
        + log (1 - q / (2.2:ℝ) ^ (0.125:ℝ))) / 0.125
        ≤ (0.6127 - 0.00804 + 0.13 * 1.705540 + 0.13 * lq - m1) * 8 := by
      rw [div_le_iff₀ (by norm_num)]; linarith
    linarith

/-! #### the heights of the tables, band A -/
lemma si_A280 {n : ℝ} (n0 : 0.10 ≤ n) (n1 : n ≤ 0.125) : (-1.1161:ℝ) ≤ log (si_LA n 0.28) - 2 * log n :=
  si_phiA (g := 0.31) (lq := -0.35667) (m1 := 0.29942) (m2 := 0.29264) (by norm_num) (by norm_num)
    (si_G1 (by norm_num) (by norm_num)) (si_lqn (y := 0.40 / 0.28) (by norm_num) (si_llb (by norm_num) (by norm_num)))
    (si_llb (by norm_num) (by norm_num)) (si_llb (by norm_num) (by norm_num)) (by norm_num) (by norm_num) n0 n1
lemma si_A300 {n : ℝ} (n0 : 0.10 ≤ n) (n1 : n ≤ 0.125) : (-0.9263:ℝ) ≤ log (si_LA n 0.30) - 2 * log n :=
  si_phiA (g := 0.31) (lq := -0.28768) (m1 := 0.32467) (m2 := 0.31723) (by norm_num) (by norm_num)
    (si_G1 (by norm_num) (by norm_num)) (si_lqn (y := 0.40 / 0.30) (by norm_num) (si_llb (by norm_num) (by norm_num)))
    (si_llb (by norm_num) (by norm_num)) (si_llb (by norm_num) (by norm_num)) (by norm_num) (by norm_num) n0 n1
lemma si_A320 {n : ℝ} (n0 : 0.10 ≤ n) (n1 : n ≤ 0.125) : (-0.7200:ℝ) ≤ log (si_LA n 0.32) - 2 * log n :=
  si_phiA (g := 0.35) (lq := -0.22314) (m1 := 0.35058) (m2 := 0.34243) (by norm_num) (by norm_num)
    (si_G2 (by norm_num) (by norm_num)) (si_lqn (y := 0.40 / 0.32) (by norm_num) (si_llb (by norm_num) (by norm_num)))
    (si_llb (by norm_num) (by norm_num)) (si_llb (by norm_num) (by norm_num)) (by norm_num) (by norm_num) n0 n1
lemma si_A335 {n : ℝ} (n0 : 0.10 ≤ n) (n1 : n ≤ 0.125) : (-0.5618:ℝ) ≤ log (si_LA n 0.335) - 2 * log n :=
  si_phiA (g := 0.35) (lq := -0.17732) (m1 := 0.37045) (m2 := 0.36176) (by norm_num) (by norm_num)
    (si_G2 (by norm_num) (by norm_num)) (si_lqn (y := 0.40 / 0.335) (by norm_num) (si_llb (by norm_num) (by norm_num)))
    (si_llb (by norm_num) (by norm_num)) (si_llb (by norm_num) (by norm_num)) (by norm_num) (by norm_num) n0 n1
lemma si_A350 {n : ℝ} (n0 : 0.10 ≤ n) (n1 : n ≤ 0.125) : (-0.3975:ℝ) ≤ log (si_LA n 0.35) - 2 * log n :=
  si_phiA (g := 0.35) (lq := -0.13352) (m1 := 0.39073) (m2 := 0.38147) (by norm_num) (by norm_num)
    (si_G2 (by norm_num) (by norm_num)) (si_lqn (y := 0.40 / 0.35) (by norm_num) (si_llb (by norm_num) (by norm_num)))
    (si_llb (by norm_num) (by norm_num)) (si_llb (by norm_num) (by norm_num)) (by norm_num) (by norm_num) n0 n1
lemma si_A360 {n : ℝ} (n0 : 0.10 ≤ n) (n1 : n ≤ 0.125) : (-0.2983:ℝ) ≤ log (si_LA n 0.36) - 2 * log n :=
  si_phiA (g := 0.35) (lq := -0.10535) (m1 := 0.40448) (m2 := 0.39482) (by norm_num) (by norm_num)
    (si_G2 (by norm_num) (by norm_num)) (si_lqn (y := 0.40 / 0.36) (by norm_num) (si_llb (by norm_num) (by norm_num)))
    (si_llb (by norm_num) (by norm_num)) (si_llb (by norm_num) (by norm_num)) (by norm_num) (by norm_num) n0 n1
lemma si_A370 {n : ℝ} (n0 : 0.10 ≤ n) (n1 : n ≤ 0.125) : (-0.2025:ℝ) ≤ log (si_LA n 0.37) - 2 * log n :=
  si_phiA (g := 0.41) (lq := -0.07795) (m1 := 0.41843) (m2 := 0.40836) (by norm_num) (by norm_num)
    (si_G3 (by norm_num) (by norm_num)) (si_lqn (y := 0.40 / 0.37) (by norm_num) (si_llb (by norm_num) (by norm_num)))
    (si_llb (by norm_num) (by norm_num)) (si_llb (by norm_num) (by norm_num)) (by norm_num) (by norm_num) n0 n1
lemma si_A380 {n : ℝ} (n0 : 0.10 ≤ n) (n1 : n ≤ 0.125) : (-0.1153:ℝ) ≤ log (si_LA n 0.38) - 2 * log n :=
  si_phiA (g := 0.41) (lq := -0.05129) (m1 := 0.43257) (m2 := 0.42209) (by norm_num) (by norm_num)
    (si_G3 (by norm_num) (by norm_num)) (si_lqn (y := 0.40 / 0.38) (by norm_num) (si_llb (by norm_num) (by norm_num)))
    (si_llb (by norm_num) (by norm_num)) (si_llb (by norm_num) (by norm_num)) (by norm_num) (by norm_num) n0 n1
lemma si_A390 {n : ℝ} (n0 : 0.10 ≤ n) (n1 : n ≤ 0.125) : (-0.0258:ℝ) ≤ log (si_LA n 0.39) - 2 * log n :=
  si_phiA (g := 0.41) (lq := -0.02531) (m1 := 0.44692) (m2 := 0.43600) (by norm_num) (by norm_num)
    (si_G3 (by norm_num) (by norm_num)) (si_lqn (y := 0.40 / 0.39) (by norm_num) (si_llb (by norm_num) (by norm_num)))
    (si_llb (by norm_num) (by norm_num)) (si_llb (by norm_num) (by norm_num)) (by norm_num) (by norm_num) n0 n1
lemma si_A395 {n : ℝ} (n0 : 0.10 ≤ n) (n1 : n ≤ 0.125) : (0.0197:ℝ) ≤ log (si_LA n 0.395) - 2 * log n :=
  si_phiA (g := 0.41) (lq := -0.01257) (m1 := 0.45417) (m2 := 0.44304) (by norm_num) (by norm_num)
    (si_G3 (by norm_num) (by norm_num)) (si_lqn (y := 0.40 / 0.395) (by norm_num) (si_llb (by norm_num) (by norm_num)))
    (si_llb (by norm_num) (by norm_num)) (si_llb (by norm_num) (by norm_num)) (by norm_num) (by norm_num) n0 n1
lemma si_A400 {n : ℝ} (n0 : 0.10 ≤ n) (n1 : n ≤ 0.125) : (0.0658:ℝ) ≤ log (si_LA n 0.40) - 2 * log n :=
  si_phiA (g := 0.41) (lq := 0) (m1 := 0.46148) (m2 := 0.45012) (by norm_num) (by norm_num)
    (si_G3 (by norm_num) (by norm_num)) (by norm_num)
    (si_llb (by norm_num) (by norm_num)) (si_llb (by norm_num) (by norm_num)) (by norm_num) (by norm_num) n0 n1
lemma si_A408 {n : ℝ} (n0 : 0.10 ≤ n) (n1 : n ≤ 0.125) : (0.1408:ℝ) ≤ log (si_LA n 0.408) - 2 * log n :=
  si_phiA (g := 0.41) (lq := 0.01981) (m1 := 0.47327) (m2 := 0.46155) (by norm_num) (by norm_num)
    (si_G3 (by norm_num) (by norm_num)) (si_lub (by norm_num) (by norm_num))
    (si_llb (by norm_num) (by norm_num)) (si_llb (by norm_num) (by norm_num)) (by norm_num) (by norm_num) n0 n1
lemma si_A414 {n : ℝ} (n0 : 0.10 ≤ n) (n1 : n ≤ 0.125) : (0.1980:ℝ) ≤ log (si_LA n 0.414) - 2 * log n :=
  si_phiA (g := 0.41) (lq := 0.03441) (m1 := 0.48221) (m2 := 0.47021) (by norm_num) (by norm_num)
    (si_G3 (by norm_num) (by norm_num)) (si_lub (by norm_num) (by norm_num))
    (si_llb (by norm_num) (by norm_num)) (si_llb (by norm_num) (by norm_num)) (by norm_num) (by norm_num) n0 n1

/-! #### band B -/
lemma si_B280 {n : ℝ} (n0 : 0.125 ≤ n) (n1 : n ≤ 0.15) : (-1.1109:ℝ) ≤ log (si_LB n 0.28) - 2 * log n :=
  si_phiB (g := 0.31) (lq := -0.35667) (m1 := 0.29264) (m2 := 0.28599) (by norm_num) (by norm_num)
    (si_G1 (by norm_num) (by norm_num)) (si_lqn (y := 0.40 / 0.28) (by norm_num) (si_llb (by norm_num) (by norm_num)))
    (si_llb (by norm_num) (by norm_num)) (si_llb (by norm_num) (by norm_num)) (by norm_num) (by norm_num) n0 n1
lemma si_B300 {n : ℝ} (n0 : 0.125 ≤ n) (n1 : n ≤ 0.15) : (-0.9798:ℝ) ≤ log (si_LB n 0.30) - 2 * log n :=
  si_phiB (g := 0.31) (lq := -0.28768) (m1 := 0.31723) (m2 := 0.30992) (by norm_num) (by norm_num)
    (si_G1 (by norm_num) (by norm_num)) (si_lqn (y := 0.40 / 0.30) (by norm_num) (si_llb (by norm_num) (by norm_num)))
    (si_llb (by norm_num) (by norm_num)) (si_llb (by norm_num) (by norm_num)) (by norm_num) (by norm_num) n0 n1
lemma si_B320 {n : ℝ} (n0 : 0.125 ≤ n) (n1 : n ≤ 0.15) : (-0.8335:ℝ) ≤ log (si_LB n 0.32) - 2 * log n :=
  si_phiB (g := 0.35) (lq := -0.22314) (m1 := 0.34243) (m2 := 0.33444) (by norm_num) (by norm_num)
    (si_G2 (by norm_num) (by norm_num)) (si_lqn (y := 0.40 / 0.32) (by norm_num) (si_llb (by norm_num) (by norm_num)))
    (si_llb (by norm_num) (by norm_num)) (si_llb (by norm_num) (by norm_num)) (by norm_num) (by norm_num) n0 n1
lemma si_B335 {n : ℝ} (n0 : 0.125 ≤ n) (n1 : n ≤ 0.15) : (-0.7212:ℝ) ≤ log (si_LB n 0.335) - 2 * log n :=
  si_phiB (g := 0.35) (lq := -0.17732) (m1 := 0.36176) (m2 := 0.35324) (by norm_num) (by norm_num)
    (si_G2 (by norm_num) (by norm_num)) (si_lqn (y := 0.40 / 0.335) (by norm_num) (si_llb (by norm_num) (by norm_num)))
    (si_llb (by norm_num) (by norm_num)) (si_llb (by norm_num) (by norm_num)) (by norm_num) (by norm_num) n0 n1
lemma si_B350 {n : ℝ} (n0 : 0.125 ≤ n) (n1 : n ≤ 0.15) : (-0.6039:ℝ) ≤ log (si_LB n 0.35) - 2 * log n :=
  si_phiB (g := 0.35) (lq := -0.13352) (m1 := 0.38147) (m2 := 0.37239) (by norm_num) (by norm_num)
    (si_G2 (by norm_num) (by norm_num)) (si_lqn (y := 0.40 / 0.35) (by norm_num) (si_llb (by norm_num) (by norm_num)))
    (si_llb (by norm_num) (by norm_num)) (si_llb (by norm_num) (by norm_num)) (by norm_num) (by norm_num) n0 n1
lemma si_B360 {n : ℝ} (n0 : 0.125 ≤ n) (n1 : n ≤ 0.15) : (-0.5228:ℝ) ≤ log (si_LB n 0.36) - 2 * log n :=
  si_phiB (g := 0.35) (lq := -0.10535) (m1 := 0.39482) (m2 := 0.38536) (by norm_num) (by norm_num)
    (si_G2 (by norm_num) (by norm_num)) (si_lqn (y := 0.40 / 0.36) (by norm_num) (si_llb (by norm_num) (by norm_num)))
    (si_llb (by norm_num) (by norm_num)) (si_llb (by norm_num) (by norm_num)) (by norm_num) (by norm_num) n0 n1
lemma si_B370 {n : ℝ} (n0 : 0.125 ≤ n) (n1 : n ≤ 0.15) : (-0.4281:ℝ) ≤ log (si_LB n 0.37) - 2 * log n :=
  si_phiB (g := 0.41) (lq := -0.07795) (m1 := 0.40836) (m2 := 0.39850) (by norm_num) (by norm_num)
    (si_G3 (by norm_num) (by norm_num)) (si_lqn (y := 0.40 / 0.37) (by norm_num) (si_llb (by norm_num) (by norm_num)))
    (si_llb (by norm_num) (by norm_num)) (si_llb (by norm_num) (by norm_num)) (by norm_num) (by norm_num) n0 n1
lemma si_B380 {n : ℝ} (n0 : 0.125 ≤ n) (n1 : n ≤ 0.15) : (-0.3419:ℝ) ≤ log (si_LB n 0.38) - 2 * log n :=
  si_phiB (g := 0.41) (lq := -0.05129) (m1 := 0.42209) (m2 := 0.41183) (by norm_num) (by norm_num)
    (si_G3 (by norm_num) (by norm_num)) (si_lqn (y := 0.40 / 0.38) (by norm_num) (si_llb (by norm_num) (by norm_num)))
    (si_llb (by norm_num) (by norm_num)) (si_llb (by norm_num) (by norm_num)) (by norm_num) (by norm_num) n0 n1
lemma si_B390 {n : ℝ} (n0 : 0.125 ≤ n) (n1 : n ≤ 0.15) : (-0.2535:ℝ) ≤ log (si_LB n 0.39) - 2 * log n :=
  si_phiB (g := 0.41) (lq := -0.02531) (m1 := 0.43600) (m2 := 0.42533) (by norm_num) (by norm_num)
    (si_G3 (by norm_num) (by norm_num)) (si_lqn (y := 0.40 / 0.39) (by norm_num) (si_llb (by norm_num) (by norm_num)))
    (si_llb (by norm_num) (by norm_num)) (si_llb (by norm_num) (by norm_num)) (by norm_num) (by norm_num) n0 n1
lemma si_B395 {n : ℝ} (n0 : 0.125 ≤ n) (n1 : n ≤ 0.15) : (-0.2085:ℝ) ≤ log (si_LB n 0.395) - 2 * log n :=
  si_phiB (g := 0.41) (lq := -0.01257) (m1 := 0.44304) (m2 := 0.43215) (by norm_num) (by norm_num)
    (si_G3 (by norm_num) (by norm_num)) (si_lqn (y := 0.40 / 0.395) (by norm_num) (si_llb (by norm_num) (by norm_num)))
    (si_llb (by norm_num) (by norm_num)) (si_llb (by norm_num) (by norm_num)) (by norm_num) (by norm_num) n0 n1
lemma si_B400 {n : ℝ} (n0 : 0.125 ≤ n) (n1 : n ≤ 0.15) : (-0.1628:ℝ) ≤ log (si_LB n 0.40) - 2 * log n :=
  si_phiB (g := 0.41) (lq := 0) (m1 := 0.45012) (m2 := 0.43901) (by norm_num) (by norm_num)
    (si_G3 (by norm_num) (by norm_num)) (by norm_num)
    (si_llb (by norm_num) (by norm_num)) (si_llb (by norm_num) (by norm_num)) (by norm_num) (by norm_num) n0 n1
lemma si_B408 {n : ℝ} (n0 : 0.125 ≤ n) (n1 : n ≤ 0.15) : (-0.0887:ℝ) ≤ log (si_LB n 0.408) - 2 * log n :=
  si_phiB (g := 0.41) (lq := 0.01981) (m1 := 0.46155) (m2 := 0.45010) (by norm_num) (by norm_num)
    (si_G3 (by norm_num) (by norm_num)) (si_lub (by norm_num) (by norm_num))
    (si_llb (by norm_num) (by norm_num)) (si_llb (by norm_num) (by norm_num)) (by norm_num) (by norm_num) n0 n1
lemma si_B413 {n : ℝ} (n0 : 0.125 ≤ n) (n1 : n ≤ 0.15) : (-0.0416:ℝ) ≤ log (si_LB n 0.413) - 2 * log n :=
  si_phiB (g := 0.41) (lq := 0.03199) (m1 := 0.46876) (m2 := 0.45709) (by norm_num) (by norm_num)
    (si_G3 (by norm_num) (by norm_num)) (si_lub (by norm_num) (by norm_num))
    (si_llb (by norm_num) (by norm_num)) (si_llb (by norm_num) (by norm_num)) (by norm_num) (by norm_num) n0 n1

/-! #### the tables -/
theorem si_tabYA_pf {n : ℝ} (n0 : 0.10 ≤ n) (n1 : n ≤ 0.125) :
    exp 0.013 * n ^ 2 * 0.28 ^ 2 / si_LA n 0.28 ≤ 0.248 ∧ exp 0.013 * n ^ 2 * 0.30 ^ 2 / si_LA n 0.30 ≤ 0.236 ∧
    exp 0.013 * n ^ 2 * 0.32 ^ 2 / si_LA n 0.32 ≤ 0.221 ∧ exp 0.013 * n ^ 2 * 0.335 ^ 2 / si_LA n 0.335 ≤ 0.207 ∧
    exp 0.013 * n ^ 2 * 0.35 ^ 2 / si_LA n 0.35 ≤ 0.192 ∧ exp 0.013 * n ^ 2 * 0.36 ^ 2 / si_LA n 0.36 ≤ 0.181 ∧
    exp 0.013 * n ^ 2 * 0.37 ^ 2 / si_LA n 0.37 ≤ 0.176 := by
  have np : 0 < n := by linarith
  exact ⟨si_entY (si_LA_pos _ _) np (by norm_num) (by norm_num) (si_A280 n0 n1) (w := 1.1513) (si_llb (by norm_num) (by norm_num)) (by norm_num),
    si_entY (si_LA_pos _ _) np (by norm_num) (by norm_num) (si_A300 n0 n1) (w := 0.9637) (si_llb (by norm_num) (by norm_num)) (by norm_num),
    si_entY (si_LA_pos _ _) np (by norm_num) (by norm_num) (si_A320 n0 n1) (w := 0.7690) (si_llb (by norm_num) (by norm_num)) (by norm_num),
    si_entY (si_LA_pos _ _) np (by norm_num) (by norm_num) (si_A335 n0 n1) (w := 0.6119) (si_llb (by norm_num) (by norm_num)) (by norm_num),
    si_entY (si_LA_pos _ _) np (by norm_num) (by norm_num) (si_A350 n0 n1) (w := 0.4491) (si_llb (by norm_num) (by norm_num)) (by norm_num),
    si_entY (si_LA_pos _ _) np (by norm_num) (by norm_num) (si_A360 n0 n1) (w := 0.3338) (si_llb (by norm_num) (by norm_num)) (by norm_num),
    si_entY (si_LA_pos _ _) np (by norm_num) (by norm_num) (si_A370 n0 n1) (w := 0.2510) (si_llb (by norm_num) (by norm_num)) (by norm_num)⟩

theorem si_tabYB_pf {n : ℝ} (n0 : 0.125 ≤ n) (n1 : n ≤ 0.15) :
    exp 0.013 * n ^ 2 * 0.28 ^ 2 / si_LB n 0.28 ≤ 0.245 ∧ exp 0.013 * n ^ 2 * 0.30 ^ 2 / si_LB n 0.30 ≤ 0.249 ∧
    exp 0.013 * n ^ 2 * 0.32 ^ 2 / si_LB n 0.32 ≤ 0.240 ∧ exp 0.013 * n ^ 2 * 0.335 ^ 2 / si_LB n 0.335 ≤ 0.238 ∧
    exp 0.013 * n ^ 2 * 0.35 ^ 2 / si_LB n 0.35 ≤ 0.231 ∧ exp 0.013 * n ^ 2 * 0.36 ^ 2 / si_LB n 0.36 ≤ 0.226 ∧
    exp 0.013 * n ^ 2 * 0.37 ^ 2 / si_LB n 0.37 ≤ 0.214 := by
  have np : 0 < n := by linarith
  exact ⟨si_entY (si_LB_pos _ _) np (by norm_num) (by norm_num) (si_B280 n0 n1) (w := 1.1391) (si_llb (by norm_num) (by norm_num)) (by norm_num),
    si_entY (si_LB_pos _ _) np (by norm_num) (by norm_num) (si_B300 n0 n1) (w := 1.0173) (si_llb (by norm_num) (by norm_num)) (by norm_num),
    si_entY (si_LB_pos _ _) np (by norm_num) (by norm_num) (si_B320 n0 n1) (w := 0.8515) (si_llb (by norm_num) (by norm_num)) (by norm_num),
    si_entY (si_LB_pos _ _) np (by norm_num) (by norm_num) (si_B335 n0 n1) (w := 0.7515) (si_llb (by norm_num) (by norm_num)) (by norm_num),
    si_entY (si_LB_pos _ _) np (by norm_num) (by norm_num) (si_B350 n0 n1) (w := 0.6341) (si_llb (by norm_num) (by norm_num)) (by norm_num),
    si_entY (si_LB_pos _ _) np (by norm_num) (by norm_num) (si_B360 n0 n1) (w := 0.5559) (si_llb (by norm_num) (by norm_num)) (by norm_num),
    si_entY (si_LB_pos _ _) np (by norm_num) (by norm_num) (si_B370 n0 n1) (w := 0.4465) (si_llb (by norm_num) (by norm_num)) (by norm_num)⟩

theorem si_tabLA_pf {n : ℝ} (n0 : 0.10 ≤ n) (n1 : n ≤ 0.125) :
    0.97 * 0.790 * n ^ 2 ≤ si_LA n 0.37 ∧ 0.97 * 0.864 * n ^ 2 ≤ si_LA n 0.38 ∧ 0.97 * 0.945 * n ^ 2 ≤ si_LA n 0.39 ∧
    0.97 * 1.047 * n ^ 2 ≤ si_LA n 0.40 ∧ 0.97 * 1.139 * n ^ 2 ≤ si_LA n 0.408 ∧ 0.97 * 1.208 * n ^ 2 ≤ si_LA n 0.414 ∧
    0.766 * n ^ 2 ≤ si_LA n 0.37 ∧ 0.950 * n ^ 2 ≤ si_LA n 0.395 := by
  have np : 0 < n := by linarith
  exact ⟨si_entL (si_LA_pos _ _) np (by norm_num) (si_A370 n0 n1) (lk := -0.2660)
      (si_lqn (y := 1 / (0.97 * 0.790)) (by norm_num) (si_llb (by norm_num) (by norm_num))) (by norm_num),
    si_entL (si_LA_pos _ _) np (by norm_num) (si_A380 n0 n1) (lk := -0.1764)
      (si_lqn (y := 1 / (0.97 * 0.864)) (by norm_num) (si_llb (by norm_num) (by norm_num))) (by norm_num),
    si_entL (si_LA_pos _ _) np (by norm_num) (si_A390 n0 n1) (lk := -0.0868)
      (si_lqn (y := 1 / (0.97 * 0.945)) (by norm_num) (si_llb (by norm_num) (by norm_num))) (by norm_num),
    si_entL (si_LA_pos _ _) np (by norm_num) (si_A400 n0 n1) (lk := 0.0156)
      (si_lub (by norm_num) (by norm_num)) (by norm_num),
    si_entL (si_LA_pos _ _) np (by norm_num) (si_A408 n0 n1) (lk := 0.0998)
      (si_lub (by norm_num) (by norm_num)) (by norm_num),
    si_entL (si_LA_pos _ _) np (by norm_num) (si_A414 n0 n1) (lk := 0.1587)
      (si_lub (by norm_num) (by norm_num)) (by norm_num),
    si_entL (si_LA_pos _ _) np (by norm_num) (si_A370 n0 n1) (lk := -0.2664)
      (si_lqn (y := 1 / 0.766) (by norm_num) (si_llb (by norm_num) (by norm_num))) (by norm_num),
    si_entL (si_LA_pos _ _) np (by norm_num) (si_A395 n0 n1) (lk := -0.0511)
      (si_lqn (y := 1 / 0.950) (by norm_num) (si_llb (by norm_num) (by norm_num))) (by norm_num)⟩

theorem si_tabLB_pf {n : ℝ} (n0 : 0.125 ≤ n) (n1 : n ≤ 0.15) :
    0.619 * n ^ 2 ≤ si_LB n 0.37 ∧ 0.677 * n ^ 2 ≤ si_LB n 0.38 ∧ 0.740 * n ^ 2 ≤ si_LB n 0.39 ∧
    0.820 * n ^ 2 ≤ si_LB n 0.40 ∧ 0.892 * n ^ 2 ≤ si_LB n 0.408 ∧ 0.937 * n ^ 2 ≤ si_LB n 0.413 ∧
    0.640 * n ^ 2 ≤ si_LB n 0.37 ∧ 0.795 * n ^ 2 ≤ si_LB n 0.395 := by
  have np : 0 < n := by linarith
  exact ⟨si_entL (si_LB_pos _ _) np (by norm_num) (si_B370 n0 n1) (lk := -0.4795)
      (si_lqn (y := 1 / 0.619) (by norm_num) (si_llb (by norm_num) (by norm_num))) (by norm_num),
    si_entL (si_LB_pos _ _) np (by norm_num) (si_B380 n0 n1) (lk := -0.3899)
      (si_lqn (y := 1 / 0.677) (by norm_num) (si_llb (by norm_num) (by norm_num))) (by norm_num),
    si_entL (si_LB_pos _ _) np (by norm_num) (si_B390 n0 n1) (lk := -0.3010)
      (si_lqn (y := 1 / 0.740) (by norm_num) (si_llb (by norm_num) (by norm_num))) (by norm_num),
    si_entL (si_LB_pos _ _) np (by norm_num) (si_B400 n0 n1) (lk := -0.1983)
      (si_lqn (y := 1 / 0.820) (by norm_num) (si_llb (by norm_num) (by norm_num))) (by norm_num),
    si_entL (si_LB_pos _ _) np (by norm_num) (si_B408 n0 n1) (lk := -0.1142)
      (si_lqn (y := 1 / 0.892) (by norm_num) (si_llb (by norm_num) (by norm_num))) (by norm_num),
    si_entL (si_LB_pos _ _) np (by norm_num) (si_B413 n0 n1) (lk := -0.0650)
      (si_lqn (y := 1 / 0.937) (by norm_num) (si_llb (by norm_num) (by norm_num))) (by norm_num),
    si_entL (si_LB_pos _ _) np (by norm_num) (si_B370 n0 n1) (lk := -0.4462)
      (si_lqn (y := 1 / 0.640) (by norm_num) (si_llb (by norm_num) (by norm_num))) (by norm_num),
    si_entL (si_LB_pos _ _) np (by norm_num) (si_B395 n0 n1) (lk := -0.2293)
      (si_lqn (y := 1 / 0.795) (by norm_num) (si_llb (by norm_num) (by norm_num))) (by norm_num)⟩

end
end Smol1
