import Pos.R8
/-! R8: the point facts and the region theorem. -/
open MeasureTheory Set Filter Topology Real Bio.smoluchowski_self_similar_uniqueness
namespace Smol1
noncomputable section

lemma r8_exp_chord {x x0 x1 e0 e1 : ℝ} (h01 : x0 < x1) (l : x0 ≤ x) (r : x ≤ x1) (h0 : exp x0 ≤ e0) (h1 : exp x1 ≤ e1) :
    exp x ≤ e0 + (e1 - e0) * ((x - x0) / (x1 - x0)) := by
  obtain ⟨s, hs⟩ : ∃ s, s = (x - x0) / (x1 - x0) := ⟨_, rfl⟩
  have d : 0 < x1 - x0 := by linarith
  have s0 : 0 ≤ s := by rw [hs]; exact div_nonneg (by linarith) d.le
  have s1 : s ≤ 1 := by rw [hs]; exact (div_le_one d).2 (by linarith)
  have e : x = (1 - s) * x0 + s * x1 := by rw [hs]; field_simp; ring
  have h := convexOn_exp.2 (x := x0) (mem_univ _) (y := x1) (mem_univ _) (show (0:ℝ) ≤ 1 - s by linarith) s0 (by ring)
  simp only [smul_eq_mul] at h
  rw [← e] at h
  rw [← hs]
  nlinarith only [h, mul_le_mul_of_nonneg_left h0 (show (0:ℝ) ≤ 1 - s by linarith), mul_le_mul_of_nonneg_left h1 s0]

/-- the chord constant -/
lemma r8_Tc {d : ℝ} (d0 : 0.4 ≤ d) (d1 : d ≤ 0.6) :
    (0.775 - 0.575 * d) * (0.4 + d) * Gamma (2 - d) * exp (0.8412 * d) ≤ 0.4 * (1 + d) := by
  have E4 : exp (0.8412 * 0.4) ≤ 1.40002 := by
    refine (exp_bound' (x := 0.8412 * 0.4) (by norm_num) (by norm_num) (n := 8) (by norm_num)).trans ?_
    norm_num [Finset.sum_range_succ, Nat.factorial]
  have E5 : exp (0.8412 * 0.5) ≤ 1.52288 := by
    refine (exp_bound' (x := 0.8412 * 0.5) (by norm_num) (by norm_num) (n := 8) (by norm_num)).trans ?_
    norm_num [Finset.sum_range_succ, Nat.factorial]
  have E6 : exp (0.8412 * 0.6) ≤ 1.65653 := by
    refine (exp_bound' (x := 0.8412 * 0.6) (by norm_num) (by norm_num) (n := 8) (by norm_num)).trans ?_
    norm_num [Finset.sum_range_succ, Nat.factorial]
  have G5 : Gamma 1.5 ≤ 0.8863 := by
    rw [show (1.5:ℝ) = 3/2 by norm_num]; exact Gamma32.2
  have c0 : 0 ≤ (0.775 - 0.575 * d) * (0.4 + d) := mul_nonneg (by linarith) (by linarith)
  have G0 : 0 ≤ Gamma (2 - d) := (Gamma_pos_of_pos (by linarith)).le
  have fin : ∀ g e : ℝ, Gamma (2 - d) ≤ g → exp (0.8412 * d) ≤ e →
      (0.775 - 0.575 * d) * (0.4 + d) * g * e ≤ 0.4 * (1 + d) →
      (0.775 - 0.575 * d) * (0.4 + d) * Gamma (2 - d) * exp (0.8412 * d) ≤ 0.4 * (1 + d) := by
    intro g e hg he h
    refine le_trans (mul_le_mul (mul_le_mul_of_nonneg_left hg c0) he (exp_pos _).le ?_) h
    exact mul_nonneg c0 (G0.trans hg)
  obtain ⟨s, hs⟩ : ∃ s, s = 10 * d - 4 := ⟨_, rfl⟩
  have ed : d = 0.4 + 0.1 * s := by rw [hs]; ring
  rcases le_total d 0.5 with h | h
  · have s0 : 0 ≤ s := by linarith
    have s1 : s ≤ 1 := by linarith
    have g := r8_Gcv (x := 2 - d) (p := 1.5) (q := 1.6) (by norm_num) (by norm_num) (by linarith) (by linarith) G5 r8_G16
    have e := r8_exp_chord (x := 0.8412 * d) (x0 := 0.8412 * 0.4) (x1 := 0.8412 * 0.5) (by norm_num) (by linarith)
      (by linarith) E4 E5
    have eg : (2 - d - 1.5) / (1.6 - 1.5) = 1 - s := by rw [ed]; ring
    have ee : (0.8412 * d - 0.8412 * 0.4) / (0.8412 * 0.5 - 0.8412 * 0.4) = s := by rw [ed]; ring
    rw [eg] at g; rw [ee] at e
    refine fin _ _ g e ?_
    rw [ed]
    have p1 := mul_nonneg s0 (show 0 ≤ 1 - s by linarith)
    nlinarith only [s0, s1, p1, mul_nonneg p1 s0, mul_nonneg p1 (show 0 ≤ 1 - s by linarith), mul_nonneg (mul_nonneg p1 s0) s0,
      mul_nonneg (mul_nonneg p1 p1) s0, mul_nonneg p1 p1]
  · obtain ⟨y, hy⟩ : ∃ y, y = s - 1 := ⟨_, rfl⟩
    have ed' : d = 0.5 + 0.1 * y := by rw [hy, hs]; ring
    have s0 : 0 ≤ y := by linarith
    have s1 : y ≤ 1 := by linarith
    have g := r8_Gcv (x := 2 - d) (p := 1.4) (q := 1.5) (by norm_num) (by norm_num) (by linarith) (by linarith) r8_G14 G5
    have e := r8_exp_chord (x := 0.8412 * d) (x0 := 0.8412 * 0.5) (x1 := 0.8412 * 0.6) (by norm_num) (by linarith)
      (by linarith) E5 E6
    have eg : (2 - d - 1.4) / (1.5 - 1.4) = 1 - y := by rw [ed']; ring
    have ee : (0.8412 * d - 0.8412 * 0.5) / (0.8412 * 0.6 - 0.8412 * 0.5) = y := by rw [ed']; ring
    rw [eg] at g; rw [ee] at e
    refine fin _ _ g e ?_
    rw [ed']
    have p1 := mul_nonneg s0 (show 0 ≤ 1 - y by linarith)
    nlinarith only [s0, s1, p1, mul_nonneg p1 s0, mul_nonneg p1 (show 0 ≤ 1 - y by linarith), mul_nonneg (mul_nonneg p1 s0) s0,
      mul_nonneg (mul_nonneg p1 p1) s0, mul_nonneg p1 p1]

lemma r8_T {a b d Q t : ℝ} (ha : 0.55 ≤ a) (ha' : a ≤ 0.6) (ed : d = a - b) (d0 : 0.4 ≤ d) (d1 : d ≤ 0.6)
    (dn : 1 - a ≤ d) (Q0 : 0 < Q) (Q5 : Q ≤ 1/2) (t0 : 0 ≤ t) (t6 : t ^ 6 = 2 * Q) :
    (0.545 - 0.115 * (5 * (d - 0.4))) * t ^ 9 ≤ (1 - a) / ((1 - b) * Gamma (2 - (a - b))) * (1 + (a - b))
      * (2 - a) ^ (-((a - b) / (1 - a))) * (2 * Q) ^ ((a - b) / (1 - a)) := by
  rw [← ed]
  obtain ⟨n, hn⟩ : ∃ n, n = 1 - a := ⟨_, rfl⟩
  have eb : 1 - b = n + d := by rw [hn, ed]; ring
  have e2 : 2 - a = 1 + n := by rw [hn]; ring
  rw [← hn, eb, e2]
  have n0 : 0.4 ≤ n := by linarith
  have np : 0 < n := by linarith
  have lam : d / n ≤ 3/2 := by rw [div_le_iff₀ np]; linarith
  have Qp : t ^ 9 ≤ (2 * Q) ^ (d / n) := by
    have h := rpow_le_rpow_of_exponent_ge (show (0:ℝ) < 2 * Q by linarith) (show 2 * Q ≤ 1 by linarith) lam
    have e : t ^ 9 = (2 * Q) ^ ((3:ℝ)/2) := by
      rw [← t6, ← rpow_natCast t 6, ← rpow_mul t0, ← rpow_natCast t 9]; norm_num
    rw [e]; exact h
  have L : log 1.4 ≤ 0.33648 := r8_lg' (r := 0.33648) (by norm_num) 0 (by norm_num) (by norm_num)
    (by norm_num [Finset.sum_range_succ, Nat.factorial])
  have pw : (1 + n) ^ (d / n) ≤ exp (0.8412 * d) := by
    have b1 := one_add_mul_self_le_rpow_one_add (s := 0.4) (by norm_num) (p := n / 0.4)
      (by rw [le_div_iff₀ (by norm_num)]; linarith)
    have b2 : 1 + n ≤ (1.4:ℝ) ^ (n / 0.4) := by
      have e : n / 0.4 * 0.4 = n := by ring
      rw [e, show (1:ℝ) + 0.4 = 1.4 by norm_num] at b1
      exact b1
    refine (rpow_le_rpow (by linarith) b2 (div_nonneg (by linarith) np.le)).trans ?_
    rw [← rpow_mul (by norm_num), show n / 0.4 * (d / n) = d / 0.4 by field_simp,
      rpow_def_of_pos (by norm_num)]
    refine exp_le_exp.2 ?_
    have m := mul_le_mul_of_nonneg_right L (show 0 ≤ d / 0.4 from div_nonneg (by linarith only [d0]) (by norm_num))
    have e : (0.33648:ℝ) * (d / 0.4) = 0.8412 * d := by ring
    linarith only [m, e, mul_comm (log 1.4) (d / 0.4)]
  have G0 : 0 < Gamma (2 - d) := Gamma_pos_of_pos (by linarith)
  have pw0 : 0 < (1 + n) ^ (d / n) := rpow_pos_of_pos (by linarith) _
  have c : 0.775 - 0.575 * d ≤ n / ((n + d) * Gamma (2 - d)) * (1 + d) * (1 + n) ^ (-(d / n)) := by
    rw [rpow_neg (by linarith), div_mul_eq_mul_div, ← div_eq_mul_inv, div_div, le_div_iff₀ (by positivity)]
    have T := r8_Tc d0 d1
    have k0 : 0 ≤ 0.775 - 0.575 * d := by linarith
    have h1 : (0.775 - 0.575 * d) * (0.4 + d) * Gamma (2 - d) * (1 + n) ^ (d / n) ≤ 0.4 * (1 + d) :=
      (mul_le_mul_of_nonneg_left pw (mul_nonneg (mul_nonneg k0 (by linarith)) G0.le)).trans T
    have h2 : (n + d) * 0.4 ≤ n * (0.4 + d) := by
      nlinarith only [mul_nonneg (show 0 ≤ d by linarith) (show 0 ≤ n - 0.4 by linarith)]
    have h3 := mul_le_mul_of_nonneg_left h1 (show 0 ≤ n + d by linarith)
    have h4 := mul_le_mul_of_nonneg_right h2 (show 0 ≤ 1 + d by linarith)
    have h5 : (0.4 + d) * ((0.775 - 0.575 * d) * ((n + d) * Gamma (2 - d) * (1 + n) ^ (d / n)))
        ≤ (0.4 + d) * (n * (1 + d)) := by nlinarith only [h3, h4]
    exact le_of_mul_le_mul_left h5 (by linarith)
  have e : 0.545 - 0.115 * (5 * (d - 0.4)) = 0.775 - 0.575 * d := by ring
  rw [e]
  exact mul_le_mul c Qp (pow_nonneg t0 9) (le_trans (by linarith) c)

/-- the bounds on `M = d + S - d r - S / r` -/
lemma r8_M {a d S : ℝ} (ha : 0.55 ≤ a) (ha' : a ≤ 0.6) (d0 : 0.4 ≤ d) (d1 : d ≤ a) (S0 : 0 < S)
    (S1 : S ≤ (1 - a ^ 2) / 1.768) (S2 : S ≤ 0.4) :
    let r := exp ((S - d) / (2 * (1 - a)))
    r ≤ 1 ∧ 0.47 ≤ r ∧ exp (-(d / 0.8)) ≤ r ∧ 0.48 * (d - S) ^ 2 ≤ d + S - (d * r + S / r) ∧
      d + S - (d * r + S / r) ≤ 0.32 := by
  intro r
  obtain ⟨n, hn⟩ : ∃ n, n = 1 - a := ⟨_, rfl⟩
  have n0 : 0.4 ≤ n := by linarith
  have n1 : n ≤ 0.45 := by linarith
  have np : 0 < n := by linarith
  obtain ⟨x, hx⟩ : ∃ x, x = (d - S) / (2 * n) := ⟨_, rfl⟩
  have z0 : 0 ≤ d - S := by linarith
  have x0 : 0 ≤ x := by rw [hx]; exact div_nonneg z0 (by linarith)
  have xz : d - S = 2 * n * x := by rw [hx]; field_simp
  have x1 : x ≤ d / 0.8 := by
    rw [hx]; exact div_le_div₀ (by linarith) (by linarith) (by norm_num) (by linarith)
  have x75 : x ≤ 0.75 := x1.trans (by rw [div_le_iff₀ (by norm_num)]; linarith only [d1, ha'])
  have er : r = exp (-x) := by
    show exp ((S - d) / (2 * (1 - a))) = exp (-x)
    rw [← hn, hx]; congr 1; ring
  have r47 : 0.47 ≤ exp (-x) := by
    have h : exp 0.75 ≤ 1 / 0.47 := by
      refine (exp_bound' (x := 0.75) (by norm_num) (by norm_num) (n := 8) (by norm_num)).trans ?_
      norm_num [Finset.sum_range_succ, Nat.factorial]
    have h' := (exp_le_exp.2 x75).trans h
    rw [exp_neg, le_inv_comm₀ (by norm_num) (exp_pos _), inv_eq_one_div]
    exact h'
  have r1 : exp (-x) ≤ 1 := by rw [← exp_zero]; exact exp_le_exp.2 (by linarith)
  have up : exp x ≤ 1 + x + x ^ 2 / 2 + x ^ 3 / 6 + x ^ 4 * (5 / 96) := by
    refine (exp_bound' x0 (by linarith) (n := 4) (by norm_num)).trans (le_of_eq ?_)
    norm_num [Finset.sum_range_succ, Nat.factorial]
    ring
  have dn : exp (-x) ≤ 1 - x + x ^ 2 / 2 - x ^ 3 / 6 + x ^ 4 * (5 / 96) := by
    have h := exp_bound (x := -x) (by rw [abs_neg, abs_of_nonneg x0]; linarith) (n := 4) (by norm_num)
    rw [abs_neg, abs_of_nonneg x0] at h
    have h' := (abs_le.1 h).2
    norm_num [Finset.sum_range_succ, Nat.factorial] at h'
    nlinarith only [h']
  have ev : d + S - (d * r + S / r) = d * (1 - exp (-x)) - S * (exp x - 1) := by
    rw [er, div_eq_mul_inv, exp_neg, inv_inv]; ring
  rw [ev]
  refine ⟨er ▸ r1, er ▸ r47, ?_, ?_, ?_⟩
  · rw [er]; exact exp_le_exp.2 (by linarith)
  · have m1 := mul_le_mul_of_nonneg_left (show x - x ^ 2 / 2 + x ^ 3 / 6 - x ^ 4 * (5 / 96) ≤ 1 - exp (-x) by linarith)
      (show 0 ≤ d by linarith)
    have m2 := mul_le_mul_of_nonneg_left (show exp x - 1 ≤ x + x ^ 2 / 2 + x ^ 3 / 6 + x ^ 4 * (5 / 96) by linarith) S0.le
    have key : 3.84 * n ^ 2 + (d + S) ≤ 4 * n := by
      have e : a = 1 - n := by linarith
      have h1 : S ≤ (n * (2 - n)) / 1.768 := by
        refine S1.trans (le_of_eq ?_); rw [e]; ring
      have h2 : d ≤ 1 - n := by linarith
      have h1' : S * 1.768 ≤ n * (2 - n) := (le_div_iff₀ (by norm_num)).1 h1
      nlinarith only [h1', h2, mul_nonneg (show 0 ≤ n - 0.4 by linarith) (show 0 ≤ 0.45 - n by linarith), n0, n1]
    have k1 : 0.48 * (2 * n * x) ^ 2 ≤ (2 * n * x) * x - (d + S) * x ^ 2 / 2 := by
      have := mul_le_mul_of_nonneg_right key (sq_nonneg x)
      nlinarith only [this]
    have k2 : 0 ≤ x ^ 3 * ((d - S) / 6 - x * (d + S) * (5 / 96)) := by
      refine mul_nonneg (pow_nonneg x0 3) ?_
      have h1 := mul_le_mul_of_nonneg_left (show d + S ≤ 1 by linarith) x0
      have h2 := mul_le_mul_of_nonneg_right n0 x0
      linarith only [h1, h2, xz, x0]
    rw [← xz] at k1
    have e : d * (x - x ^ 2 / 2 + x ^ 3 / 6 - x ^ 4 * (5 / 96)) - S * (x + x ^ 2 / 2 + x ^ 3 / 6 + x ^ 4 * (5 / 96))
        = ((d - S) * x - (d + S) * x ^ 2 / 2) + x ^ 3 * ((d - S) / 6 - x * (d + S) * (5 / 96)) := by ring
    linarith only [m1, m2, k1, k2, e]
  · have h1 : 0 ≤ S * (exp x - 1) := mul_nonneg S0.le (by have := add_one_le_exp x; linarith)
    have h2 := mul_le_mul (show d ≤ 0.6 by linarith) (show 1 - exp (-x) ≤ 0.53 by linarith)
      (by linarith) (by norm_num)
    linarith

set_option maxHeartbeats 400000 in
lemma r8_point {a b P Q u w M0 : ℝ} (hb : 0 < b) (hab : b < a) (h1 : 0.55 ≤ a) (h2 : a ≤ 0.6)
    (h3 : b ≤ 2 * a - 1) (A : Adm a b P Q u w M0)
    (ch : (1 - a) / ((1 - b) * Gamma (2 - (a - b))) * (1 + (a - b)) * (2 - a) ^ (-((a - b) / (1 - a))) *
      (2 * Q) ^ ((a - b) / (1 - a)) ≤ P / Q) :
    ∃ r X J W ha hB : ℝ, r = exp (((1 - a ^ 2) * Q / Gamma (2 - a) - (a - b)) / (2 * (1 - a))) ∧
      X = (1 + a) * Q / Gamma (2 - a) ∧
      J = (a - b) * r + (1 - a ^ 2) * Q / Gamma (2 - a) / r ∧
      W = J - 2 * (a - b) - X * (1 - a - w) ∧ ha = W + (1 - a - w) ∧ hB = W + (1 - b - u) ∧
      0 < r ∧ r ≤ 1 ∧ |X * (1 - a - w) / 2| ≤ 1 ∧ -0.95 ≤ W ∧ W ≤ 0.6 ∧ 0 < J ∧
      |(a - b) + ha / 2| ≤ 1 - 0.01 ∧ |hB / 2| ≤ 1 - 0.01 ∧
      0.01 ≤ 0.298 * (1 - ((a - b) + ha / 2)) * (0.403 * (1 + ((a - b) + ha / 2))) - (0.53 * ((a - b) + ha / 2)) ^ 2 ∧
      0.01 ≤ 0.71 * (1 - (0 + hB / 2)) * (0.766 * (1 + (0 + hB / 2))) - (0.632 * (0 + hB / 2)) ^ 2 ∧
      0 < Kpar a (a - b) 0.298 0.403 0.53 ha * Q / Gamma (2 - a) + Kpar b 0 0.71 0.766 0.632 hB * P / Gamma (2 - b)
        + (a - b) - J + X * (1 - a - w) / 2 := by
  obtain ⟨d, ed⟩ : ∃ d, d = a - b := ⟨_, rfl⟩
  have a0 : 0 < a := by linarith
  have d0 : 0.4 ≤ d := by linarith
  have d1 : d ≤ 0.6 := by linarith
  have da : d ≤ a := by linarith
  have dn : 1 - a ≤ d := by linarith
  have b2 : b ≤ 0.2 := by linarith
  obtain ⟨n, hn⟩ : ∃ n, n = 1 - a := ⟨_, rfl⟩
  have n0 : 0.4 ≤ n := by linarith
  have n1 : n ≤ 0.45 := by linarith
  have Q0 := A.Q0
  have P0 := A.P0
  have w0 := A.w0
  have wu := A.wu
  have u1 := A.u1
  have w1 : w ≤ 1 := by linarith
  have Q5 : Q ≤ 1/2 := by
    have h4 : (2:ℝ) ≤ 4 ^ a := by
      have h := rpow_le_rpow_of_exponent_le (show (1:ℝ) ≤ 4 by norm_num) (show (1:ℝ)/2 ≤ a by linarith)
      rw [← sqrt_eq_rpow, show (4:ℝ) = 2 ^ 2 by norm_num, sqrt_sq (by norm_num)] at h
      rw [show (4:ℝ) = 2 ^ 2 by norm_num]; exact h
    have h := A.Q2
    rwa [min_eq_right h4] at h
  have G := r8_Ga h1 h2
  obtain ⟨Ga, hGa⟩ : ∃ g, g = Gamma (2 - a) := ⟨_, rfl⟩
  rw [← hGa] at G
  have Ga0 : 0 < Ga := by linarith [G.1]
  have H1 : 0.87 ≤ Gamma (2 - b) := r1_G_lo hb.le (by linarith)
  have H2 : Gamma (2 - b) ≤ exp (-(0.24 * b)) := r1_G_hi hb.le (by linarith)
  obtain ⟨Gb, hGb⟩ : ∃ g, g = Gamma (2 - b) := ⟨_, rfl⟩
  rw [← hGb] at H1 H2
  have Gb0 : 0 < Gb := by linarith
  have cap : 0 < 1 - a ^ 2 := by
    have := pow_le_pow_left₀ a0.le h2 2; linarith
  obtain ⟨S, hS⟩ : ∃ s, s = (1 - a ^ 2) * Q / Ga := ⟨_, rfl⟩
  have S0 : 0 < S := by rw [hS]; exact div_pos (mul_pos cap Q0) Ga0
  have Ss : S ≤ (1 - a ^ 2) / 0.884 * Q := by
    rw [hS, div_mul_eq_mul_div]
    exact div_le_div_of_nonneg_left (mul_pos cap Q0).le (by norm_num) G.1
  have s79 : (1 - a ^ 2) / 0.884 ≤ 0.79 := by
    rw [div_le_iff₀ (by norm_num)]
    have := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 0.55) h1 2; linarith
  have sQ : (1 - a ^ 2) / 0.884 * Q ≤ 0.395 := by
    have := mul_le_mul s79 Q5 Q0.le (by norm_num)
    linarith
  have S4 : S ≤ 0.4 := by linarith
  have S1 : S ≤ (1 - a ^ 2) / 1.768 := by
    refine Ss.trans ?_
    have := mul_le_mul_of_nonneg_left Q5 (show 0 ≤ (1 - a ^ 2) / 0.884 from div_nonneg cap.le (by norm_num))
    refine this.trans (le_of_eq (by ring))
  have R := r8_M h1 h2 d0 da S0 S1 S4
  obtain ⟨r, hr⟩ : ∃ r, r = exp ((S - d) / (2 * (1 - a))) := ⟨_, rfl⟩
  simp only [← hr] at R
  obtain ⟨rl1, r47, re, MW, M1⟩ := R
  have r0 : 0 < r := by rw [hr]; exact exp_pos _
  obtain ⟨J, hJ⟩ : ∃ j, j = d * r + S / r := ⟨_, rfl⟩
  obtain ⟨M, hM⟩ : ∃ m, m = d + S - J := ⟨_, rfl⟩
  rw [← hJ, ← hM] at MW M1
  have M00 : 0 ≤ M := le_trans (mul_nonneg (by norm_num) (sq_nonneg _)) MW
  have J0 : 0 < J := by
    rw [hJ]; exact add_pos (mul_pos (by linarith) r0) (div_pos S0 r0)
  have Jd : d * exp (-(d / 0.8)) ≤ J := by
    have h := mul_le_mul_of_nonneg_left re (show 0 ≤ d by linarith)
    have : 0 ≤ S / r := (div_pos S0 r0).le
    rw [hJ]; linarith
  have J24 : 0.24 ≤ J := by
    refine le_trans ?_ Jd
    have h5 : 0.606 ≤ exp (-0.5) := by
      have h : exp 0.5 ≤ 1 / 0.606 := by
        refine (exp_bound' (x := 0.5) (by norm_num) (by norm_num) (n := 8) (by norm_num)).trans ?_
        norm_num [Finset.sum_range_succ, Nat.factorial]
      rw [exp_neg, le_inv_comm₀ (by norm_num) (exp_pos _), inv_eq_one_div]; exact h
    have e : exp (-(d / 0.8)) = exp (-0.5) * exp (-((d - 0.4) / 0.8)) := by
      rw [← exp_add]; congr 1; ring
    have l : 1 - (d - 0.4) / 0.8 ≤ exp (-((d - 0.4) / 0.8)) := by
      have := add_one_le_exp (-((d - 0.4) / 0.8)); linarith
    have m := mul_le_mul h5 l (by rw [sub_nonneg, div_le_one (by norm_num)]; linarith only [d1]) (exp_pos _).le
    rw [e]
    have m' := mul_le_mul_of_nonneg_left m (show 0 ≤ d by linarith)
    refine le_trans ?_ m'
    ring_nf
    nlinarith only [mul_nonneg (show 0 ≤ d - 0.4 by linarith) (show 0 ≤ 0.6 - d by linarith), d0, d1]
  obtain ⟨X, hX⟩ : ∃ x, x = (1 + a) * Q / Ga := ⟨_, rfl⟩
  have X0 : 0 ≤ X := by rw [hX]; exact div_nonneg (mul_nonneg (by linarith) Q0.le) Ga0.le
  have X1 : X ≤ 1 := by
    rw [hX, div_le_one Ga0]
    have := mul_le_mul (show 1 + a ≤ 1.6 by linarith) Q5 Q0.le (by norm_num)
    linarith [G.1]
  have Xn : X * (1 - a) = S := by rw [hX, hS]; ring
  obtain ⟨W, hW⟩ : ∃ z, z = J - 2 * d - X * (1 - a - w) := ⟨_, rfl⟩
  obtain ⟨ha, hha⟩ : ∃ z, z = W + (1 - a - w) := ⟨_, rfl⟩
  obtain ⟨hB, hhB⟩ : ∃ z, z = W + (1 - b - u) := ⟨_, rfl⟩
  have eW : W = -d - M + X * w := by
    rw [hW, hM]; linear_combination -Xn
  have Xw0 : 0 ≤ X * w := mul_nonneg X0 w0.le
  have Xw1 : X * w ≤ w := mul_le_of_le_one_left w0.le X1
  have eha : ha = -d - M + (1 - a) - w * (1 - X) := by rw [hha, eW]; ring
  have ehB : hB = -M + (1 - a) + X * w - u := by
    rw [hhB, eW]; linear_combination -ed
  have ha0 : ha ≤ 0 := by rw [eha]; linarith only [M00, dn, Xw1]
  have g2 : d + ha / 2 ≤ 0.5 := by linarith only [eha, M00, Xw1, ed, hb, h2]
  have g0 : -0.18 ≤ d + ha / 2 := by
    have e : 2 * d + ha = J + (1 - X) * (1 - a - w) := by
      rw [eha, hM]; linear_combination Xn
    have h4 : (1 - X) * (-a) ≤ (1 - X) * (1 - a - w) :=
      mul_le_mul_of_nonneg_left (by linarith) (by linarith)
    have h5 : (1 - X) * a ≤ a := mul_le_of_le_one_left a0.le (by linarith)
    linarith only [e, h4, h5, J24, h2]
  have gB1 : hB / 2 ≤ 0.25 := by linarith only [ehB, M00, Xw1, wu, h1]
  have gB0 : -hB ≤ 0.6 + M := by linarith only [ehB, Xw0, u1, h1, h2]
  have CA := r8_chanA (a := a) (d := d) (h := ha) h1 h2 d0 d1 g0 ha0 g2
  have CB := r8_chanB (b := b) (h := hB) (M := M) hb b2 M00 M1 gB0 gB1
  have qa : (1 - a) / ((1 - b) * Gamma (2 - (a - b))) * (1 + (a - b)) * (2 - a) ^ (-((a - b) / (1 - a))) *
      (2 * Q) ^ ((a - b) / (1 - a)) ≤ P / Q := ch
  have tau : ∀ t : ℝ, 0 ≤ t → t ^ 6 = 2 * Q → (0.545 - 0.115 * (5 * (d - 0.4))) * t ^ 9 ≤ P / Q :=
    fun t t0 t6 => (r8_T h1 h2 ed d0 d1 dn Q0 Q5 t0 t6).trans qa
  have wq : w ≤ P / Q * Q ^ (d / a) := by
    have h4 : (u / Q) ^ (b / a) ≤ (1 / Q) ^ (b / a) :=
      rpow_le_rpow (div_nonneg (by linarith) Q0.le) (div_le_div_of_nonneg_right u1.le Q0.le) (div_nonneg hb.le a0.le)
    have h5 := A.wP.trans (mul_le_mul_of_nonneg_left h4 P0.le)
    have e : P * (1 / Q) ^ (b / a) = P / Q * Q ^ (d / a) := by
      have : d / a = 1 - b / a := by rw [ed]; field_simp
      rw [this, rpow_sub Q0, rpow_one, one_div, inv_rpow Q0.le]
      field_simp
    linarith
  have MW' : 0.48 * (d - (1 - a ^ 2) / 0.884 * Q) ^ 2 ≤ M := by
    refine le_trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by linarith) (by linarith) 2) (by norm_num)) MW
  have F := r8_scalar (a := a) (b := b) (d := d) (q := Q) (M := M) (w := w) (τ := P / Q) (Ga := Ga) (Gb := Gb)
    h1 h2 hb h3 ed d0 Q0 Q5 w0.le G.1 G.2 H1 H2 M00 M1 MW' (by linarith) tau wq
  rw [← hX, ← eha] at F
  refine ⟨r, X, J, W, ha, hB, ?_, ?_, ?_, ?_, hha, hhB, r0, rl1, ?_, ?_, ?_, J0, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hr, hS, hGa, ed]
  · rw [hX, hGa]
  · rw [hJ, hS, hGa, ed]
  · rw [hW, ed]
  · have e : |1 - a - w| ≤ 1 := abs_le.2 ⟨by linarith, by linarith⟩
    rw [abs_div, abs_mul, abs_of_nonneg X0, abs_two]
    have := mul_le_mul X1 e (abs_nonneg _) zero_le_one
    linarith
  · rw [eW]; linarith only [Xw0, M1, d1]
  · rw [eW]; linarith only [Xw1, M00, d0, w1]
  · rw [← ed]; exact abs_le.2 ⟨by linarith, by linarith⟩
  · exact abs_le.2 ⟨by linarith only [gB0, M1], by linarith only [gB1]⟩
  · rw [← ed]; exact CA.1
  · exact CB.1
  · rw [← ed, ← hGa, ← hGb]
    obtain ⟨Ka, hKa⟩ : ∃ k, k = Kpar a d 0.298 0.403 0.53 ha := ⟨_, rfl⟩
    obtain ⟨Kb, hKb⟩ : ∃ k, k = Kpar b 0 0.71 0.766 0.632 hB := ⟨_, rfl⟩
    rw [← hKa, ← hKb]
    have A1 := CA.2
    have B1 := CB.2
    rw [← hKa] at A1; rw [← hKb] at B1
    have m1 := mul_le_mul_of_nonneg_right (show 1 - a ^ 2 - a * (0.486 + 0.395 * d - 0.87 * ha) ≤ Ka by linarith only [A1])
      (div_pos Q0 Ga0).le
    have m2 := mul_le_mul_of_nonneg_right (show 1 - b ^ 2 - b * (1.08 + 1.75 * M) ≤ Kb by linarith only [B1])
      (div_pos P0 Gb0).le
    have e : a * Q / Ga * (M * Ga / (a * Q) + (1 + a) / (2 * a) * (1 - a - w) - (0.486 + 0.395 * d - 0.87 * ha)
          + (1 - b ^ 2 - b * (1.08 + 1.75 * M)) * Ga / (Gb * a) * (P / Q))
        = (1 - a ^ 2 - a * (0.486 + 0.395 * d - 0.87 * ha)) * (Q / Ga)
          + (1 - b ^ 2 - b * (1.08 + 1.75 * M)) * (P / Gb) + (M - S) + X * (1 - a - w) / 2 := by
      rw [hS, hX]; field_simp; ring
    have pos := mul_pos (div_pos (mul_pos a0 Q0) Ga0) F
    rw [e] at pos
    have e1 : Ka * Q / Ga = Ka * (Q / Ga) := by ring
    have e2 : Kb * P / Gb = Kb * (P / Gb) := by ring
    rw [e1, e2]
    linarith only [pos, m1, m2, hM]

theorem R8 {a b : ℝ} (hb : 0 < b) (hab : b < a) (hs : a + b < 1) (h : 0.55 ≤ a) (h' : a ≤ 0.60)
    (h2 : b ≤ 2 * a - 1) : InjAt a b := by
  have h6 : a ≤ 0.6 := by linarith
  refine inj_future hb hab hs fun φ p => ⟨?_⟩
  have A := fun t => Smol1.adm hb hab hs p t
  have Q2 : ∀ t, Qp a b (dens φ) t ≤ 1 / 2 := fun t => by
    have h4 : (2:ℝ) ≤ 4 ^ a := by
      have h5 := rpow_le_rpow_of_exponent_le (show (1:ℝ) ≤ 4 by norm_num) (show (1:ℝ)/2 ≤ a by linarith)
      rw [← sqrt_eq_rpow, show (4:ℝ) = 2 ^ 2 by norm_num, sqrt_sq (by norm_num)] at h5
      rw [show (4:ℝ) = 2 ^ 2 by norm_num]; exact h5
    have h3 := (A t).Q2
    rwa [min_eq_right h4] at h3
  have pt := fun t => r8_point hb hab h h6 h2 (A t) (Smol1.chord hb hab hs p (L := 2) two_pos Q2 t).1
  choose r X J W ha hB er eX eJ eW eha ehB r0 r1 br Wl Wu J0 ga gb da db sg using pt
  have PQ := fun t => Smol1.PQ_deriv hb hab hs p t
  have cQ : Continuous (Qp a b (dens φ)) := continuous_iff_continuousAt.2 fun t => (PQ t).2.1.continuousAt
  have cw : Continuous (sl b (dens φ)) := continuous_iff_continuousAt.2 fun t => (PQ t).2.2.continuousAt
  have a0 : 0 < a := by linarith
  have n0 : (1:ℝ) - a ≠ 0 := by
    have : 0 < 1 - a := by linarith
    exact this.ne'
  have fr : r = fun t => exp (((1 - a ^ 2) * Qp a b (dens φ) t / Gamma (2 - a) - (a - b)) / (2 * (1 - a))) := funext er
  have fX : X = fun t => (1 + a) * Qp a b (dens φ) t / Gamma (2 - a) := funext eX
  have fJ : J = fun t => (a - b) * r t + (1 - a ^ 2) * Qp a b (dens φ) t / Gamma (2 - a) / r t := funext eJ
  have fW : W = fun t => J t - 2 * (a - b) - X t * (1 - a - sl b (dens φ) t) := funext eW
  have cr : Continuous r := by rw [fr]; fun_prop
  have cX : Continuous X := by rw [fX]; fun_prop
  have cJ : Continuous J := by
    rw [fJ]
    exact (continuous_const.mul cr).add (((continuous_const.mul cQ).div_const _).div₀ cr fun t => (r0 t).ne')
  have cW : Continuous W := by
    rw [fW]; exact (cJ.sub continuous_const).sub (cX.mul (continuous_const.sub cw))
  have J2 : ∀ t, 2 * (a - b) + W t + 2 * (X t * (1 - a - sl b (dens φ) t) / 2) = J t := fun t => by
    rw [eW t]; ring
  refine
    { r := r, r' := fun t => X t * (1 - a - sl b (dens φ) t) / 2, W' := W,
      Ka := fun t => Kpar a (a - b) 0.298 0.403 0.53 (W t + (1 - a - sl b (dens φ) t)),
      Kb := fun t => Kpar b 0 0.71 0.766 0.632 (W t + (1 - b - sl a (dens φ) t)),
      C := 1, ε := 0.1, δ := 0.01, ε0 := by norm_num, δ0 := by norm_num,
      cW := cW,
      r0 := fun t => ⟨r0 t, r1 t⟩,
      dr := fun t => ?_,
      br := br,
      Wlo := fun t => by linarith [Wl t], Whi := fun t => by linarith [Wu t],
      J0 := fun t => by rw [J2 t]; exact J0 t,
      ga := fun t => by rw [← eha t]; exact ga t,
      gb := fun t => by rw [← ehB t]; exact gb t,
      Ha := Or.inr ⟨0.298, 0.403, 0.53, 0.01, by norm_num, by norm_num, by norm_num,
        fun t => by simp only [← eha t]; exact da t, fun _ => rfl⟩,
      Hb := Or.inr ⟨0.71, 0.766, 0.632, 0.01, by norm_num, by norm_num, by norm_num,
        fun t => by simp only [← ehB t]; exact db t, fun _ => rfl⟩,
      sign := fun t => ?_ }
  · have h3 := ((((PQ t).2.1.const_mul (1 - a ^ 2)).div_const (Gamma (2 - a))).sub_const (a - b)).div_const (2 * (1 - a))
    have h4 := h3.exp
    rw [fr]
    refine h4.congr_deriv ?_
    simp only [fX]
    have e : (1:ℝ) - a ^ 2 = (1 + a) * (1 - a) := by ring
    rw [e]; field_simp
  · intro S Js
    have e1 : Js = J t := (eJ t).symm
    rw [J2 t, e1, sub_self, zero_pow two_ne_zero, zero_div, sub_zero, ← eha t, ← ehB t]
    exact sg t
end
end Smol1
