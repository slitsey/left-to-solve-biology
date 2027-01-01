import Pos.R9h
/-! R9: the elementary bounds (Gamma, the ceiling `r6Z`, the lower bound `T0`). -/
open Set Real
namespace Smol1
noncomputable section

def r9T0 (a b q : ℝ) : ℝ := (1.04 - 0.12 * (a - b)) / (0.925 * (1 + 3 * (a - b))) * (q / 0.44) ^ (3 * (a - b))

/-- upper bound for `lG x` by a finite product -/
lemma r9_lG_up {x d : ℝ} (x0 : 0 < x) (d0 : 0 ≤ d) (d1 : d ≤ 1) (n : ℕ) (h1 : 1 < x + n) (e : x + d = 2) :
    lG x ≤ log (∏ i ∈ Finset.range n, (1 + d / (x + i))) - d * log (x + n + d - 1) := by
  have h2 : lG (x + d) = 0 := by rw [e, lG, Gamma_two, log_one]
  have s := lG_shift x0 d0 n
  have p0 : 0 < x + n + d - 1 := by linarith
  have c := lG_conv.2 (show x + n + d - 1 ∈ Ioi (0:ℝ) from p0) (show x + n + d ∈ Ioi (0:ℝ) by
    show 0 < x + n + d; linarith) d0 (show 0 ≤ 1 - d by linarith) (by ring)
  simp only [smul_eq_mul] at c
  rw [show d * (x + n + d - 1) + (1 - d) * (x + n + d) = x + n by ring] at c
  have r : lG (x + n + d) = lG (x + n + d - 1) + log (x + n + d - 1) := by
    conv_lhs => rw [show x + n + d = (x + n + d - 1) + 1 by ring]
    exact lG_succ p0
  have c2 : d * log (x + n + d - 1) ≤ lG (x + n + d) - lG (x + n) := by
    rw [r] at c ⊢
    linear_combination c
  rw [s, h2] at c2
  have lp : log (∏ i ∈ Finset.range n, (1 + d / (x + i))) = ∑ i ∈ Finset.range n, log (1 + d / (x + i)) :=
    log_prod fun i _ => (show (0:ℝ) < 1 + d / (x + i) by
      have : 0 ≤ d / (x + i) := div_nonneg d0 (by positivity)
      linarith).ne'
  rw [lp]
  linarith

lemma r9_G53 : lG (5/3) ≤ -(0.29/3) := by
  have h := r9_lG_up (x := 5/3) (d := 1/3) (by norm_num) (by norm_num) (by norm_num) 40 (by norm_num) (by norm_num)
  rw [show (5/3 : ℝ) + ((40:ℕ):ℝ) + 1/3 - 1 = 41 by norm_num] at h
  set P : ℝ := ∏ i ∈ Finset.range 40, (1 + (1/3) / (5/3 + (i:ℝ))) with hP
  have P0 : 0 < P := by
    rw [hP]; exact Finset.prod_pos fun i _ => by positivity
  have e : exp 0.29 ≤ 1.33643 := by
    have := exp_bound' (x := 0.29) (by norm_num) (by norm_num) (n := 6) (by norm_num)
    refine this.trans ?_
    norm_num [Finset.sum_range_succ, Nat.factorial]
  have num : P ^ 3 * 1.33643 ≤ 41 := by
    rw [hP]; norm_num [Finset.prod_range_succ]
  have m : log (P ^ 3 * exp 0.29) ≤ log 41 :=
    log_le_log (mul_pos (pow_pos P0 3) (exp_pos _)) ((mul_le_mul_of_nonneg_left e (pow_nonneg P0.le 3)).trans num)
  rw [log_mul (pow_pos P0 3).ne' (exp_pos _).ne', log_pow, log_exp] at m
  push_cast at m
  linarith only [h, m]

lemma r9_G43 : lG (4/3) ≤ log 0.896 := by
  have h := r9_lG_up (x := 4/3) (d := 2/3) (by norm_num) (by norm_num) (by norm_num) 40 (by norm_num) (by norm_num)
  rw [show (4/3 : ℝ) + ((40:ℕ):ℝ) + 2/3 - 1 = 41 by norm_num] at h
  set P : ℝ := ∏ i ∈ Finset.range 40, (1 + (2/3) / (4/3 + (i:ℝ))) with hP
  have P0 : 0 < P := by
    rw [hP]; exact Finset.prod_pos fun i _ => by positivity
  have num : P ^ 3 ≤ 41 ^ 2 * 0.896 ^ 3 := by
    rw [hP]; norm_num [Finset.prod_range_succ]
  have m := log_le_log (pow_pos P0 3) num
  rw [log_mul (by norm_num) (by norm_num), log_pow, log_pow, log_pow] at m
  push_cast at m
  linarith only [h, m]

/-- `Γ(2-b) (1 + .29 b) ≤ 1` -/
lemma r9_Gb {b : ℝ} (b0 : 0 ≤ b) (b1 : b ≤ 1/3) : Gamma (2 - b) * (1 + 0.29 * b) ≤ 1 := by
  have G0 : 0 < Gamma (2 - b) := Gamma_pos_of_pos (by linarith)
  have c := lG_conv.2 (show (5/3:ℝ) ∈ Ioi (0:ℝ) by norm_num) (show (2:ℝ) ∈ Ioi (0:ℝ) by norm_num)
    (show 0 ≤ 3 * b by linarith) (show 0 ≤ 1 - 3 * b by linarith) (by ring)
  simp only [smul_eq_mul] at c
  rw [show 3 * b * (5/3) + (1 - 3 * b) * 2 = 2 - b by ring,
    show lG 2 = 0 by rw [lG, Gamma_two, log_one]] at c
  have l : lG (2 - b) ≤ -(0.29 * b) := by
    have := mul_le_mul_of_nonneg_left r9_G53 (show 0 ≤ 3 * b by linarith)
    linarith only [c, this]
  have g : Gamma (2 - b) ≤ exp (-(0.29 * b)) := by
    rw [← exp_log G0]; exact exp_le_exp.2 l
  have := mul_le_mul g (show 1 + 0.29 * b ≤ exp (0.29 * b) by linarith only [add_one_le_exp (0.29 * b)])
    (by linarith) (exp_pos _).le
  rwa [← exp_add, neg_add_cancel, exp_zero] at this

/-- the chord for `Γ(2-d)` -/
lemma r9_Gch {d : ℝ} (d0 : 1/3 ≤ d) (d1 : d ≤ 2/3) : Gamma (2 - d) ≤ 0.92 - 0.036 * d := by
  have h53 : Gamma (5/3) ≤ 0.908 := by
    rw [← exp_log (Gamma_pos_of_pos (by norm_num : (0:ℝ) < 5/3))]
    have e : exp (-(0.29/3)) ≤ 0.908 := by
      rw [exp_neg, inv_le_comm₀ (exp_pos _) (by norm_num)]
      have := sum_le_exp_of_nonneg (show (0:ℝ) ≤ 0.29/3 by norm_num) 4
      refine le_trans ?_ this
      norm_num [Finset.sum_range_succ, Nat.factorial]
    exact (exp_le_exp.2 r9_G53).trans e
  have h43 : Gamma (4/3) ≤ 0.896 := by
    rw [← exp_log (Gamma_pos_of_pos (by norm_num : (0:ℝ) < 4/3))]
    exact (exp_le_exp.2 r9_G43).trans_eq (exp_log (by norm_num))
  have c := convexOn_Gamma.2 (show (5/3:ℝ) ∈ Ioi (0:ℝ) by norm_num) (show (4/3:ℝ) ∈ Ioi (0:ℝ) by norm_num)
    (show 0 ≤ 2 - 3 * d by linarith) (show 0 ≤ 3 * d - 1 by linarith) (by ring)
  simp only [smul_eq_mul] at c
  rw [show (2 - 3 * d) * (5/3) + (3 * d - 1) * (4/3) = 2 - d by ring] at c
  have m1 := mul_le_mul_of_nonneg_left h53 (show 0 ≤ 2 - 3 * d by linarith)
  have m2 := mul_le_mul_of_nonneg_left h43 (show 0 ≤ 3 * d - 1 by linarith)
  linarith only [c, m1, m2]

/-- the chord ceiling for `r6Z` -/
lemma r9_Zl {a : ℝ} (h : 0.6 ≤ a) (h' : a ≤ 2/3) : r6Z a ≤ 0.4575 - 0.27 * (a - 0.6) := by
  set f : ℝ → ℝ := fun x => x * log (x / 16) + (1 - x) * log ((1 - x) / 5) with hf
  have eZ : ∀ x : ℝ, 0 < x → x < 1 → r6Z x = 9 * exp (f x) := by
    intro x x0 x1
    unfold r6Z
    rw [rpow_def_of_pos (show 0 < x / 16 by linarith),
      rpow_def_of_pos (show 0 < (1 - x) / 5 by linarith), mul_assoc, ← exp_add, hf]
    congr 2; ring
  have fe : ∀ x : ℝ, 0 < x → x < 1 → f x = x * log x + (1 - x) * log (1 - x) - x * log 16 - (1 - x) * log 5 := by
    intro x x0 x1
    rw [hf]; dsimp only
    rw [log_div x0.ne' (by norm_num), log_div (by linarith : (1:ℝ) - x ≠ 0) (by norm_num)]; ring
  set s := 15 * (a - 0.6) with hs
  have s0 : 0 ≤ s := by rw [hs]; linarith
  have s1 : 0 ≤ 1 - s := by rw [hs]; norm_num; linarith
  have ea : (1 - s) * 0.6 + s * (2/3) = a := by rw [hs]; ring
  have eb : (1 - s) * (1 - 0.6) + s * (1 - 2/3) = 1 - a := by rw [hs]; ring
  have c1 := convexOn_mul_log.2 (show (0.6:ℝ) ∈ Ici (0:ℝ) by norm_num) (show (2/3:ℝ) ∈ Ici (0:ℝ) by norm_num)
    s1 s0 (by ring)
  have c2 := convexOn_mul_log.2 (show (1 - 0.6:ℝ) ∈ Ici (0:ℝ) by norm_num) (show (1 - 2/3:ℝ) ∈ Ici (0:ℝ) by norm_num)
    s1 s0 (by ring)
  simp only [smul_eq_mul] at c1 c2
  rw [ea] at c1; rw [eb] at c2
  have fc : f a ≤ (1 - s) * f 0.6 + s * f (2/3) := by
    rw [fe a (by linarith) (by linarith), fe 0.6 (by norm_num) (by norm_num), fe (2/3) (by norm_num) (by norm_num),
      ← ea]
    rw [← ea] at c1 c2
    rw [show 1 - ((1 - s) * 0.6 + s * (2/3)) = (1 - s) * (1 - 0.6) + s * (1 - 2/3) by ring] at *
    linear_combination c1 + c2
  have ec := convexOn_exp.2 (mem_univ (f 0.6)) (mem_univ (f (2/3))) s1 s0 (by ring)
  simp only [smul_eq_mul] at ec
  have z6 : r6Z 0.6 ≤ 0.4575 := by
    have e : r6Z 0.6 ^ 5 = 9 ^ 5 * (0.6/16) ^ 3 * ((1 - 0.6)/5) ^ 2 := by
      unfold r6Z
      rw [mul_pow, mul_pow, ← rpow_mul_natCast (by norm_num), ← rpow_mul_natCast (by norm_num),
        show (0.6:ℝ) * ((5:ℕ):ℝ) = ((3:ℕ):ℝ) by norm_num,
        show (1 - 0.6:ℝ) * ((5:ℕ):ℝ) = ((2:ℕ):ℝ) by norm_num, rpow_natCast, rpow_natCast]
    refine le_of_pow_le_pow_left₀ (n := 5) (by norm_num) (by norm_num) ?_
    rw [e]; norm_num
  have z7 : r6Z (2/3) ≤ 0.4395 := by
    have e : r6Z (2/3) ^ 3 = 9 ^ 3 * ((2/3)/16) ^ 2 * ((1 - 2/3)/5) ^ 1 := by
      unfold r6Z
      rw [mul_pow, mul_pow, ← rpow_mul_natCast (by norm_num), ← rpow_mul_natCast (by norm_num),
        show (2/3:ℝ) * ((3:ℕ):ℝ) = ((2:ℕ):ℝ) by norm_num,
        show (1 - 2/3:ℝ) * ((3:ℕ):ℝ) = ((1:ℕ):ℝ) by norm_num, rpow_natCast, rpow_natCast]
    refine le_of_pow_le_pow_left₀ (n := 3) (by norm_num) (by norm_num) ?_
    rw [e]; norm_num
  rw [eZ 0.6 (by norm_num) (by norm_num)] at z6
  rw [eZ (2/3) (by norm_num) (by norm_num)] at z7
  rw [eZ a (by linarith) (by linarith)]
  have m := (exp_le_exp.2 fc).trans ec
  have m1 := mul_le_mul_of_nonneg_left z6 s1
  have m2 := mul_le_mul_of_nonneg_left z7 s0
  have e : 0.4575 - 0.27 * (a - 0.6) = (1 - s) * 0.4575 + s * 0.4395 := by rw [hs]; ring
  rw [e]
  linear_combination 9 * m + m1 + m2

/-- the one variable inequality behind `T0` -/
lemma r9_T1 {d : ℝ} (d0 : 1/3 ≤ d) (d1 : d ≤ 2/3) :
    (1.04 - 0.12 * d) * Gamma (2 - d) ≤ 0.925 * (1 + d) * exp (-(d * 0.8597)) := by
  have G := r9_Gch d0 d1
  have c5 : 0.6505 ≤ exp (-0.42985) := by
    rw [exp_neg, le_inv_comm₀ (by norm_num) (exp_pos _)]
    have := exp_bound' (x := 0.42985) (by norm_num) (by norm_num) (n := 7) (by norm_num)
    refine this.trans ?_
    norm_num [Finset.sum_range_succ, Nat.factorial]
  set y := -((d - 0.5) * 0.8597) with hy
  have y4 : 0 ≤ 1 + y / 4 := by rw [hy]; linarith
  have q4 : (1 + y / 4) ^ 4 ≤ exp y := by
    have e : exp y = exp (y / 4) ^ 4 := by
      rw [← exp_nat_mul]; congr 1; push_cast; ring
    rw [e]
    exact pow_le_pow_left₀ y4 (by linarith only [add_one_le_exp (y / 4)]) 4
  have ee : exp (-(d * 0.8597)) = exp (-0.42985) * exp y := by
    rw [← exp_add, hy]; congr 1; ring
  have low : 0.6505 * (1 + y / 4) ^ 4 ≤ exp (-(d * 0.8597)) := by
    rw [ee]; exact mul_le_mul c5 q4 (pow_nonneg y4 4) (exp_pos _).le
  have poly : (1.04 - 0.12 * d) * (0.92 - 0.036 * d) ≤ 0.925 * (1 + d) * (0.6505 * (1 + y / 4) ^ 4) := by
    obtain ⟨t, rfl⟩ : ∃ t, d = 0.5 + t := ⟨d - 0.5, by ring⟩
    have t0 : -(1/6) ≤ t := by linarith
    have t1 : t ≤ 1/6 := by linarith
    have p : 0 ≤ (t + 1/6) * (1/6 - t) := mul_nonneg (by linarith) (by linarith)
    have lin : 1 - 0.8597 * t ≤ (1 + y / 4) ^ 4 - 0 := by
      have := one_add_mul_le_pow (a := y / 4) (by rw [hy]; linarith) 4
      push_cast at this
      rw [hy] at this ⊢; linarith only [this]
    have quad : 1 - 0.8597 * t + 0.27 * t ^ 2 ≤ (1 + y / 4) ^ 4 := by
      have e : y = -(t * 0.8597) := by rw [hy]; ring
      rw [e]
      have h2 : 0 ≤ t ^ 2 * (t + 1/6) := mul_nonneg (sq_nonneg _) (by linarith)
      have h3 : 0 ≤ t ^ 2 * (1/6 - t) := mul_nonneg (sq_nonneg _) (by linarith)
      nlinarith only [h2, h3, sq_nonneg (t ^ 2), sq_nonneg t]
    have m := mul_le_mul_of_nonneg_left quad (show 0 ≤ 0.925 * (1 + (0.5 + t)) * 0.6505 by linarith)
    have h2 : 0 ≤ t ^ 2 * (t + 1/6) := mul_nonneg (sq_nonneg _) (by linarith)
    refine le_trans ?_ (le_trans m (le_of_eq (by ring)))
    nlinarith only [h2, p, t0, t1, sq_nonneg t]
  have m1 := mul_le_mul_of_nonneg_left G (show 0 ≤ 1.04 - 0.12 * d by linarith)
  have m2 := mul_le_mul_of_nonneg_left low (show 0 ≤ 0.925 * (1 + d) by linarith)
  linarith only [m1, m2, poly]

lemma r9_T0le {a b q : ℝ} (ha : 0.6 ≤ a) (ha' : a ≤ 2/3) (b0 : 0 < b) (hb : b ≤ 2 * a - 1) (q0 : 0 < q)
    (qZ : q ≤ r6Z a) : r9T0 a b q ≤ r9T a b q := by
  obtain ⟨n, hn⟩ : ∃ n, n = 1 - a := ⟨_, rfl⟩
  obtain ⟨d, hd⟩ : ∃ d, d = a - b := ⟨_, rfl⟩
  have n0 : 1/3 ≤ n := by linarith
  have n1 : n ≤ 0.4 := by norm_num at ha ⊢; linarith
  have d0 : 1/3 ≤ d := by linarith
  have d1 : d ≤ 2/3 := by linarith
  have np : 0 < n := by linarith
  have eb : 1 - b = n + d := by rw [hn, hd]; ring
  have ea : 2 - a = 1 + n := by rw [hn]; ring
  have G0 : 0 < Gamma (2 - d) := Gamma_pos_of_pos (by linarith)
  have Z0 : 0 < r6Z a := q0.trans_le qZ
  set Zl := 0.4575 - 0.27 * (a - 0.6) with hZl
  have eZl : Zl = 0.4395 + 0.27 * (n - 1/3) := by rw [hZl, hn]; ring
  have Zl0 : 0 < Zl := by rw [eZl]; linarith
  have Zle : r6Z a ≤ Zl := r9_Zl ha ha'
  -- the exponent of `q`
  have dn : d / n ≤ 3 * d := by
    rw [div_le_iff₀ np]
    have := mul_le_mul_of_nonneg_left n0 (show 0 ≤ 3 * d by linarith)
    linarith only [this]
  have p1 : (q / 0.44) ^ (3 * d) * (0.44 / Zl) ^ (3 * d) ≤ (q / r6Z a) ^ (d / n) := by
    rw [← mul_rpow (by positivity) (div_nonneg (by norm_num) Zl0.le),
      show q / 0.44 * (0.44 / Zl) = q / Zl by field_simp]
    have h1 : (q / Zl) ^ (3 * d) ≤ (q / r6Z a) ^ (3 * d) :=
      rpow_le_rpow (div_nonneg q0.le Zl0.le) (div_le_div_of_nonneg_left q0.le Z0 Zle) (by linarith)
    refine h1.trans (rpow_le_rpow_of_exponent_ge (div_pos q0 Z0) ?_ dn)
    rw [div_le_one Z0]; exact qZ
  -- the exponential factor
  set E := log (1 + n) / n + 3 * log (Zl / 0.44) with hE
  have p2 : exp (-(d * E)) = (1 + n) ^ (-(d / n)) * (0.44 / Zl) ^ (3 * d) := by
    rw [rpow_def_of_pos (by linarith), rpow_def_of_pos (div_pos (by norm_num) Zl0), ← exp_add,
      show (0.44:ℝ) / Zl = (Zl / 0.44)⁻¹ by rw [inv_div], log_inv, hE]
    congr 1; ring
  have l43 : log (4/3) ≤ 0.287683 := by
    rw [log_le_iff_le_exp (by norm_num)]
    have := sum_le_exp_of_nonneg (show (0:ℝ) ≤ 0.287683 by norm_num) 8
    refine le_trans ?_ this
    norm_num [Finset.sum_range_succ, Nat.factorial]
  have l1 : log (1 + n) / n ≤ 3 * log (4/3) := by
    have c := strictConcaveOn_log_Ioi.concaveOn.2 (show (1:ℝ) ∈ Ioi (0:ℝ) by norm_num)
      (show 1 + n ∈ Ioi (0:ℝ) by show 0 < 1 + n; linarith)
      (show 0 ≤ 1 - 1 / (3 * n) by
        rw [sub_nonneg, div_le_one (by linarith)]; linarith)
      (show 0 ≤ 1 / (3 * n) by positivity) (by ring)
    simp only [smul_eq_mul, log_one, mul_zero, zero_add, mul_one] at c
    rw [show 1 - 1 / (3 * n) + 1 / (3 * n) * (1 + n) = 4/3 by field_simp; ring] at c
    have e : log (1 + n) / n = 3 * (1 / (3 * n) * log (1 + n)) := by field_simp
    rw [e]; linarith only [c]
  have l2 : log (Zl / 0.44) ≤ -0.001137 + 0.62 * (n - 1/3) := by
    have h1 : log (Zl / 0.44) = log (Zl / 0.4395) + log (0.4395 / 0.44) := by
      rw [← log_mul (div_pos Zl0 (by norm_num)).ne' (by norm_num)]; congr 1; field_simp
    have h2 := log_le_sub_one_of_pos (div_pos Zl0 (show (0:ℝ) < 0.4395 by norm_num))
    have h3 := log_le_sub_one_of_pos (show (0:ℝ) < 0.4395 / 0.44 by norm_num)
    have h4 : Zl / 0.4395 - 1 ≤ 0.62 * (n - 1/3) := by
      rw [eZl, sub_le_iff_le_add, div_le_iff₀ (by norm_num)]; linarith
    have h5 : (0.4395:ℝ) / 0.44 - 1 ≤ -0.001136 := by norm_num
    have h6 : log (0.4395 / 0.44) ≤ -0.001137 := by
      rw [log_le_iff_le_exp (by norm_num), show (-0.001137:ℝ) = -(0.001137) by norm_num, exp_neg,
        le_inv_comm₀ (by norm_num) (exp_pos _)]
      have := exp_bound' (x := 0.001137) (by norm_num) (by norm_num) (n := 3) (by norm_num)
      refine this.trans ?_
      norm_num [Finset.sum_range_succ, Nat.factorial]
    linarith only [h1, h2, h4, h6]
  have Ele : E ≤ 0.8597 + 2.5 * (n - 1/3) := by
    rw [hE]; linarith only [l1, l2, l43, n0]
  have p3 : exp (-(d * 0.8597)) / (1 + 3 * d) ≤ n / (n + d) * exp (-(d * E)) := by
    set R := n * (1 + 3 * d) / (n + d) with hR
    have R0 : 0 < R := div_pos (mul_pos np (by linarith)) (by linarith)
    have low : exp (d * (2.5 * (n - 1/3))) ≤ R := by
      have h1 := log_le_sub_one_of_pos (inv_pos.2 R0)
      rw [log_inv] at h1
      have h2 : d * (2.5 * (n - 1/3)) ≤ 1 - R⁻¹ := by
        have e : 1 - R⁻¹ = d * (3 * n - 1) / (n * (1 + 3 * d)) := by
          rw [hR, inv_div]
          have : n * (1 + 3 * d) ≠ 0 := (mul_pos np (by linarith : (0:ℝ) < 1 + 3 * d)).ne'
          have := np.ne'
          have : 1 + 3 * d ≠ 0 := by linarith
          field_simp; ring
        rw [e, le_div_iff₀ (mul_pos np (by linarith))]
        have m : n * (1 + 3 * d) ≤ 1.2 := by
          have := mul_le_mul n1 (show 1 + 3 * d ≤ 3 by linarith) (by linarith) (by norm_num)
          linarith only [this]
        have := mul_le_mul_of_nonneg_left m (show 0 ≤ d * (2.5 * (n - 1/3)) from
          mul_nonneg (by linarith) (by linarith))
        linear_combination this
      rw [← exp_log R0]; exact exp_le_exp.2 (by linarith only [h1, h2])
    have e : n / (n + d) = R / (1 + 3 * d) := by
      rw [hR]
      have : n + d ≠ 0 := by linarith
      have : 1 + 3 * d ≠ 0 := by linarith
      field_simp
    rw [e, div_mul_eq_mul_div]
    refine div_le_div_of_nonneg_right ?_ (by linarith)
    have m := mul_le_mul_of_nonneg_left Ele (show 0 ≤ d by linarith)
    refine le_trans ?_ (mul_le_mul_of_nonneg_right low (exp_pos _).le)
    rw [← exp_add]
    exact exp_le_exp.2 (by linarith only [m])
  have T1 := r9_T1 d0 d1
  unfold r9T0 r9T
  rw [← hd, ← hn, eb, ea]
  have qp : 0 ≤ (q / 0.44) ^ (3 * d) := rpow_nonneg (by positivity) _
  calc (1.04 - 0.12 * d) / (0.925 * (1 + 3 * d)) * (q / 0.44) ^ (3 * d)
      ≤ ((1 + d) / Gamma (2 - d) * (exp (-(d * 0.8597)) / (1 + 3 * d))) * (q / 0.44) ^ (3 * d) := by
        refine mul_le_mul_of_nonneg_right ?_ qp
        have h3 : (0:ℝ) < 1 + 3 * d := by linarith
        rw [div_mul_div_comm, div_le_div_iff₀ (mul_pos (by norm_num) h3) (mul_pos G0 h3)]
        have := mul_le_mul_of_nonneg_right T1 h3.le
        linear_combination this
    _ ≤ ((1 + d) / Gamma (2 - d) * (n / (n + d) * exp (-(d * E)))) * (q / 0.44) ^ (3 * d) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left p3 (div_nonneg (by linarith) G0.le)) qp
    _ = n / ((n + d) * Gamma (2 - d)) * (1 + d) * (1 + n) ^ (-(d / n)) *
          ((q / 0.44) ^ (3 * d) * (0.44 / Zl) ^ (3 * d)) := by
        rw [p2]
        have : n + d ≠ 0 := by linarith
        have := G0.ne'
        field_simp
    _ ≤ n / ((n + d) * Gamma (2 - d)) * (1 + d) * (1 + n) ^ (-(d / n)) * (q / r6Z a) ^ (d / n) := by
        refine mul_le_mul_of_nonneg_left p1 (mul_nonneg (mul_nonneg (div_nonneg np.le ?_) (by linarith))
          (rpow_nonneg (by linarith) _))
        exact mul_nonneg (by linarith) G0.le

end
end Smol1
