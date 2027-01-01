import Pos.S15Ie
/-! S15 profile estimates, part f: NEXT-ENTRY, NEXT-FALL and ASCENT-LOWER-FALL §1,
the upper comparison above `P = .72 n` from the single peak of each band. -/
open MeasureTheory Set Filter Topology Real Bio.smoluchowski_self_similar_uniqueness
namespace Smol1
noncomputable section

/-! ### the tangents to `q^{1-b/a}` -/
lemma si_qcore {a b P q u w x0 Bc Ac : ℝ} (b0 : 0 < b) (a0 : 0 < a) (ba : b ≤ a) (P0 : 0 ≤ P) (q0 : 0 < q)
    (u0 : 0 ≤ u) (u1 : u ≤ 1) (wP : w ≤ P * (u / q) ^ (b / a)) (x00 : 0 < x0)
    (m1 : (1 - b / a) * x0 ^ (-(b / a)) ≤ Bc) (m2 : b / a * x0 * x0 ^ (-(b / a)) ≤ Ac * b) :
    q * (1 - Bc * P) - Ac * b * P ≤ q * (1 - w) := by
  set β := b / a with hβd
  have β00 : 0 ≤ β := div_nonneg b0.le a0.le
  have β1 : β ≤ 1 := (div_le_one a0).2 ba
  have w1 : w ≤ P * q ^ (-β) := by
    refine wP.trans (mul_le_mul_of_nonneg_left ?_ P0)
    rw [rpow_neg q0.le, ← inv_rpow q0.le]
    refine rpow_le_rpow (div_nonneg u0 q0.le) ?_ β00
    rw [div_eq_mul_inv]
    exact mul_le_of_le_one_left (inv_nonneg.2 q0.le) u1
  have tan : q ^ (1 - β) ≤ (1 - β) * x0 ^ (-β) * q + β * x0 * x0 ^ (-β) := by
    have g := geom_mean_le_arith_mean2_weighted (show 0 ≤ 1 - β by linarith) β00 q0.le x00.le (by ring)
    have k := mul_le_mul_of_nonneg_right g (rpow_nonneg x00.le (-β))
    have e : q ^ (1 - β) * x0 ^ β * x0 ^ (-β) = q ^ (1 - β) := by
      rw [mul_assoc, ← rpow_add x00, add_neg_cancel, rpow_zero, mul_one]
    rw [e] at k
    linear_combination k
  have e : q * q ^ (-β) = q ^ (1 - β) := by
    conv_lhs => rw [show q * q ^ (-β) = q ^ (1:ℝ) * q ^ (-β) by rw [rpow_one]]
    rw [← rpow_add q0]; ring_nf
  have h1 : q * w ≤ P * q ^ (1 - β) := by
    have := mul_le_mul_of_nonneg_left w1 q0.le
    rw [← e]; linear_combination this
  have h2 := mul_le_mul_of_nonneg_left tan P0
  have h3 := mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul_of_nonneg_right m1 q0.le) m2) P0
  nlinarith only [h1, h2, h3]

lemma si_expX {x0 X : ℝ} {p q : ℕ} (x00 : 0 < x0) (X0 : 0 < X) (q0 : 0 < q) (h : 1 ≤ x0 ^ p * X ^ q) :
    x0 ^ (-((p:ℝ) / q)) ≤ X := by
  have hq : (0:ℝ) < q := by exact_mod_cast q0
  have l := log_nonneg h
  rw [log_mul (pow_ne_zero _ x00.ne') (pow_ne_zero _ X0.ne'), log_pow, log_pow] at l
  rw [rpow_def_of_pos x00]
  conv_rhs => rw [← exp_log X0]
  refine exp_le_exp.2 ?_
  have e : log x0 * -((p:ℝ) / q) = (-(p * log x0)) / q := by ring
  rw [e, div_le_iff₀ hq]; linarith

/-- the tangent at `x0` with `b/a ≤ p/q`, constants `(Ac,Bc)` -/
lemma si_qt {a b φP q u w x0 X Bc Ac n : ℝ} {p q' : ℕ} (b0 : 0 < b) (a0 : 0 < a) (an : n ≤ a)
    (hba : b / a ≤ (p:ℝ) / q') (pq : (p:ℝ) / q' ≤ 1 / 2) (q0' : 0 < q') (P0 : 0 ≤ φP) (q0 : 0 < q)
    (u0 : 0 ≤ u) (u1 : u ≤ 1) (wP : w ≤ φP * (u / q) ^ (b / a)) (x00 : 0 < x0) (x8 : x0 ≤ 1 / 8) (X0 : 0 < X)
    (hX : 1 ≤ x0 ^ p * X ^ q') (hB : (1 - (p:ℝ) / q') * X ≤ Bc) (hA : x0 * X ≤ Ac * n) (Ac0 : 0 ≤ Ac) :
    q * (1 - Bc * φP) - Ac * b * φP ≤ q * (1 - w) := by
  set β0 := (p:ℝ) / q' with hβ0
  set β := b / a with hβd
  have β00 : 0 ≤ β := div_nonneg b0.le a0.le
  have x01 : x0 ≤ 1 := by linarith
  have ba : b ≤ a := (div_le_one a0).1 (hba.trans (pq.trans (by norm_num)))
  have c2 : 2 ≤ -log x0 := by
    have h1 : log x0 ≤ log (1 / 8) := log_le_log x00 x8
    have h2 : log (1 / 8) = -(3 * log 2) := by
      rw [one_div, log_inv, show (8:ℝ) = 2 ^ 3 by norm_num, log_pow]; push_cast; ring
    have := log_two_gt_d9
    linarith
  have X1 : x0 ^ (-β0) ≤ X := si_expX x00 X0 q0' hX
  have X2 : x0 ^ (-β) ≤ X := (rpow_le_rpow_of_exponent_ge x00 x01 (by linarith)).trans X1
  have eX : ∀ y : ℝ, x0 ^ (-y) = exp (-log x0 * y) := fun y => by rw [rpow_def_of_pos x00]; ring_nf
  refine si_qcore b0 a0 ba P0 q0 u0 u1 (by rw [← hβd]; exact wP) x00 ?_ ?_
  · have hc : 1 ≤ -log x0 * (1 - β0) := by
      have := mul_le_mul c2 (show 1 / 2 ≤ 1 - β0 by linarith) (by norm_num) (by linarith)
      linarith
    rw [← hβd, eX]
    refine (si_mono_e hba hc (pq.trans (by norm_num)) (by linarith)).trans (le_trans ?_ hB)
    rw [← eX]; exact mul_le_mul_of_nonneg_left X1 (by linarith)
  · rw [← hβd]
    have h1 : β * x0 * x0 ^ (-β) ≤ β * x0 * X := mul_le_mul_of_nonneg_left X2 (mul_nonneg β00 x00.le)
    have h2 := mul_le_mul_of_nonneg_left (hA.trans (mul_le_mul_of_nonneg_left an Ac0)) β00
    have e : β * (Ac * a) = Ac * b := by rw [hβd]; field_simp
    linarith

/-- the four tangents of NEXT-ENTRY, NEXT-FALL, `(α,β) = (.082,1.34), (.086,1.37), (.028,1.68)` -/
lemma si_t45A {a b P q u w : ℝ} (b0 : 0 < b) (a0 : 0.875 ≤ a) (bB : b ≤ 0.125) (P0 : 0 ≤ P) (q0 : 0 < q)
    (u0 : 0 ≤ u) (u1 : u ≤ 1) (wP : w ≤ P * (u / q) ^ (b / a)) :
    q * (1 - 1.34 * P) - 0.082 * b * P ≤ q * (1 - w) := by
  refine si_qt (x0 := 0.045) (X := 1.558) (p := 1) (q' := 7) (n := 0.875) b0 (by linarith) a0 ?_ (by norm_num)
    (by norm_num) P0 q0 u0 u1 wP (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [div_le_iff₀ (by linarith)]; norm_num; linarith
lemma si_t45B {a b P q u w : ℝ} (b0 : 0 < b) (a0 : 0.85 ≤ a) (bB : b ≤ 0.13) (P0 : 0 ≤ P) (q0 : 0 < q)
    (u0 : 0 ≤ u) (u1 : u ≤ 1) (wP : w ≤ P * (u / q) ^ (b / a)) :
    q * (1 - 1.37 * P) - 0.086 * b * P ≤ q * (1 - w) := by
  refine si_qt (x0 := 0.045) (X := 1.608) (p := 13) (q' := 85) (n := 0.85) b0 (by linarith) a0 ?_ (by norm_num)
    (by norm_num) P0 q0 u0 u1 wP (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [div_le_iff₀ (by linarith)]; norm_num; linarith
lemma si_t12A {a b P q u w : ℝ} (b0 : 0 < b) (a0 : 0.875 ≤ a) (bB : b ≤ 0.125) (P0 : 0 ≤ P) (q0 : 0 < q)
    (u0 : 0 ≤ u) (u1 : u ≤ 1) (wP : w ≤ P * (u / q) ^ (b / a)) :
    q * (1 - 1.68 * P) - 0.028 * b * P ≤ q * (1 - w) := by
  refine si_qt (x0 := 0.012) (X := 1.882) (p := 1) (q' := 7) (n := 0.875) b0 (by linarith) a0 ?_ (by norm_num)
    (by norm_num) P0 q0 u0 u1 wP (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [div_le_iff₀ (by linarith)]; norm_num; linarith
lemma si_t12B {a b P q u w : ℝ} (b0 : 0 < b) (a0 : 0.85 ≤ a) (bB : b ≤ 0.13) (P0 : 0 ≤ P) (q0 : 0 < q)
    (u0 : 0 ≤ u) (u1 : u ≤ 1) (wP : w ≤ P * (u / q) ^ (b / a)) :
    q * (1 - 1.68 * P) - 0.028 * b * P ≤ q * (1 - w) := by
  refine si_qt (x0 := 0.012) (X := 1.968) (p := 13) (q' := 85) (n := 0.85) b0 (by linarith) a0 ?_ (by norm_num)
    (by norm_num) P0 q0 u0 u1 wP (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [div_le_iff₀ (by linarith)]; norm_num; linarith

/-! ### the tangents for the last interval: chord (band one) and derivative (band two) -/
lemma si_exp_g {c γ : ℝ} : HasDerivAt (fun γ => (1 - γ) * exp (c * γ)) (exp (c * γ) * (c * (1 - γ) - 1)) γ := by
  have h := (((hasDerivAt_const γ (1:ℝ)).sub (hasDerivAt_id' γ)).mul (((hasDerivAt_id' γ).const_mul c).exp))
  exact h.congr_deriv (by simp only [Pi.sub_apply]; ring)

lemma si_g_chordA {c γ : ℝ} (c0 : 2.8 ≤ c) (X : exp (c * (1 / 7)) ≤ 1.495) (g0 : 0 ≤ γ) (g1 : γ ≤ 1 / 7) :
    (1 - γ) * exp (c * γ) ≤ 1 + 1.9706 * γ := by
  have d : ∀ x : ℝ, HasDerivAt (fun x => exp (c * x) * (c * (1 - x) - 1)) (exp (c * x) * (c * (c * (1 - x) - 2))) x := by
    intro x
    have h := (((hasDerivAt_id' x).const_mul c).exp).mul ((((hasDerivAt_const x (1:ℝ)).sub (hasDerivAt_id' x)).const_mul c).sub_const 1)
    exact h.congr_deriv (by simp only [Pi.sub_apply]; ring)
  have cv : ConvexOn ℝ (Icc 0 (1 / 7)) (fun γ => (1 - γ) * exp (c * γ)) := by
    refine convexOn_of_hasDerivWithinAt2_nonneg (convex_Icc _ _)
      (fun x _ => (si_exp_g (c := c)).continuousAt.continuousWithinAt)
      (fun x _ => (si_exp_g (c := c)).hasDerivWithinAt) (fun x _ => (d x).hasDerivWithinAt) fun x hx => ?_
    rw [interior_Icc] at hx
    refine mul_nonneg (exp_pos _).le (mul_nonneg (by linarith) ?_)
    have := mul_le_mul c0 (show 6 / 7 ≤ 1 - x by linarith [hx.2]) (by norm_num) (by linarith)
    linarith
  have h := si_chord cv (x1 := 0) (x2 := 1 / 7) (x := γ) (y1 := 1) (y2 := 6 / 7 * 1.495)
    ⟨le_rfl, by norm_num⟩ ⟨by norm_num, le_rfl⟩ g0 g1 (by norm_num) (by simp) (by
      have := mul_le_mul_of_nonneg_left X (show (0:ℝ) ≤ 6 / 7 by norm_num)
      refine le_trans (le_of_eq ?_) this
      norm_num)
  refine h.trans ?_
  rw [div_le_iff₀ (by norm_num)]
  linarith

lemma si_g_derB {c γ : ℝ} (c0 : 2 ≤ c) (X : exp (c - 2) ≤ 1.36) (g0 : 0 ≤ γ) :
    (1 - γ) * exp (c * γ) ≤ 1 + 1.36 * γ := by
  have d : ∀ x : ℝ, HasDerivAt (fun x => (1 - x) * exp (c * x) - 1.36 * x) (exp (c * x) * (c * (1 - x) - 1) - 1.36) x :=
    fun x => by
      have h := (si_exp_g (c := c) (γ := x)).sub ((hasDerivAt_id' x).const_mul (1.36:ℝ))
      exact h.congr_deriv (by ring)
  have m : Antitone (fun x => (1 - x) * exp (c * x) - 1.36 * x) := by
    refine antitone_of_hasDerivAt_nonpos d fun x => ?_
    set m := c * (1 - x) - 1 with hm
    have e : c * x = (c - 2) - (m - 1) := by rw [hm]; ring
    have h1 : m ≤ exp (m - 1) := by have := add_one_le_exp (m - 1); linarith
    have h2 := mul_le_mul_of_nonneg_left h1 (exp_pos (c * x)).le
    rw [← exp_add, e] at h2
    have e2 : c - 2 - (m - 1) + (m - 1) = c - 2 := by ring
    rw [e2, ← e] at h2
    simp only [Pi.zero_apply]; linarith
  have := m g0
  simp only [sub_zero, mul_zero, exp_zero, mul_one] at this
  linarith

lemma si_t60 {a b P q u w : ℝ} (b0 : 0 < b) (a0 : 0.875 ≤ a) (bB : b ≤ 0.125) (P0 : 0 ≤ P) (q0 : 0 < q)
    (u0 : 0 ≤ u) (u1 : u ≤ 1) (wP : w ≤ P * (u / q) ^ (b / a)) :
    q * (1 - (1 + 2.27 * b) * P) - 0.103 * b * P ≤ q * (1 - w) := by
  have ap : 0 < a := by linarith
  have g1 : b / a ≤ 1 / 7 := by rw [div_le_iff₀ ap]; linarith
  have g0 : 0 ≤ b / a := div_nonneg b0.le ap.le
  have X : (0.06:ℝ) ^ (-(((1:ℕ):ℝ) / ((7:ℕ):ℝ))) ≤ 1.495 :=
    si_expX (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [rpow_def_of_pos (by norm_num)] at X
  have c0 : 2.8 ≤ -log 0.06 := by
    have h : (2.8:ℝ) ≤ log (50 / 3) := by
      rw [show (50:ℝ) / 3 = 2 ^ 4 * (25 / 24) by norm_num, log_mul (by norm_num) (by norm_num), log_pow]
      have := log_two_gt_d9
      have := si_llb (y := 25 / 24) (c := 0.04) (by norm_num) (by norm_num)
      push_cast; linarith
    rw [show (0.06:ℝ) = (50 / 3)⁻¹ by norm_num, log_inv]; linarith
  have eX : ∀ y : ℝ, (0.06:ℝ) ^ (-y) = exp (-log 0.06 * y) := fun y => by
    rw [rpow_def_of_pos (by norm_num)]; ring_nf
  have X' : exp (-log 0.06 * (1 / 7)) ≤ 1.495 := by
    refine le_trans (le_of_eq (congrArg exp ?_)) X
    push_cast; ring
  refine si_qcore (x0 := 0.06) b0 ap (by linarith) P0 q0 u0 u1 wP (by norm_num) ?_ ?_
  · rw [eX]
    refine (si_g_chordA c0 X' g0 g1).trans ?_
    have h : b / a ≤ b / 0.875 := div_le_div_of_nonneg_left b0.le (by norm_num) a0
    have e : b / (0.875:ℝ) = b * (8 / 7) := by ring
    rw [e] at h
    linarith
  · rw [eX]
    have h1 : exp (-log 0.06 * (b / a)) ≤ 1.495 :=
      (exp_le_exp.2 (mul_le_mul_of_nonneg_left g1 (by linarith))).trans X'
    have h2 := mul_le_mul_of_nonneg_left h1 (mul_nonneg g0 (show (0:ℝ) ≤ 0.06 by norm_num))
    refine h2.trans ?_
    have e : b / a * 0.06 * 1.495 = 0.0897 * b / a := by ring
    rw [e, div_le_iff₀ ap]
    have := mul_le_mul_of_nonneg_left a0 (show 0 ≤ 0.103 * b by linarith)
    linarith

lemma si_t10 {a b P q u w : ℝ} (b0 : 0 < b) (a0 : 0.85 ≤ a) (bB : b ≤ 0.13) (P0 : 0 ≤ P) (q0 : 0 < q)
    (u0 : 0 ≤ u) (u1 : u ≤ 1) (wP : w ≤ P * (u / q) ^ (b / a)) :
    q * (1 - (1 + 1.60 * b) * P) - 0.17 * b * P ≤ q * (1 - w) := by
  have ap : 0 < a := by linarith
  have g1 : b / a ≤ 13 / 85 := by rw [div_le_iff₀ ap]; linarith
  have g0 : 0 ≤ b / a := div_nonneg b0.le ap.le
  have X : (0.1:ℝ) ^ (-(((13:ℕ):ℝ) / ((85:ℕ):ℝ))) ≤ 1.4224 :=
    si_expX (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [rpow_def_of_pos (by norm_num)] at X
  have e10 : -log 0.1 = log 10 := by
    rw [show (0.1:ℝ) = (10:ℝ)⁻¹ by norm_num, log_inv, neg_neg]
  have c1 : log 10 = 3 * log 2 + log (5 / 4) := by
    rw [show (10:ℝ) = 2 ^ 3 * (5 / 4) by norm_num, log_mul (by norm_num) (by norm_num), log_pow]; push_cast; ring
  have l1 : log (5 / 4) ≤ 0.22315 := si_lub (by norm_num) (by norm_num)
  have l2 : 0.2231 ≤ log (5 / 4) := si_llb (by norm_num) (by norm_num)
  have c0 : 2 ≤ -log 0.1 := by rw [e10, c1]; have := log_two_gt_d9; linarith
  have ec : exp (-log 0.1 - 2) ≤ 1.36 := by
    have h : exp (-log 0.1 - 2) = 10 / exp 1 ^ 2 := by
      rw [exp_sub, e10, exp_log (by norm_num), ← exp_nat_mul]; norm_num
    rw [h, div_le_iff₀ (by positivity)]
    have := exp_one_gt_d9
    have : (2.7182818283:ℝ) ^ 2 ≤ exp 1 ^ 2 := pow_le_pow_left₀ (by norm_num) this.le 2
    linarith
  have eX : ∀ y : ℝ, (0.1:ℝ) ^ (-y) = exp (-log 0.1 * y) := fun y => by
    rw [rpow_def_of_pos (by norm_num)]; ring_nf
  have X' : exp (-log 0.1 * (13 / 85)) ≤ 1.4224 := by
    refine le_trans (le_of_eq (congrArg exp ?_)) X
    push_cast; ring
  refine si_qcore (x0 := 0.1) b0 ap (by linarith) P0 q0 u0 u1 wP (by norm_num) ?_ ?_
  · rw [eX]
    refine (si_g_derB c0 ec g0).trans ?_
    have h : b / a ≤ b / 0.85 := div_le_div_of_nonneg_left b0.le (by norm_num) a0
    have e : b / (0.85:ℝ) = b * (20 / 17) := by ring
    rw [e] at h
    linarith
  · rw [eX]
    have h1 : exp (-log 0.1 * (b / a)) ≤ 1.4224 :=
      (exp_le_exp.2 (mul_le_mul_of_nonneg_left g1 (by linarith))).trans X'
    have h2 := mul_le_mul_of_nonneg_left h1 (mul_nonneg g0 (show (0:ℝ) ≤ 0.1 by norm_num))
    refine h2.trans ?_
    have e : b / a * 0.1 * 1.4224 = 0.14224 * b / a := by ring
    rw [e, div_le_iff₀ ap]
    have := mul_le_mul_of_nonneg_left a0 (show 0 ≤ 0.17 * b by linarith)
    linarith

end
end Smol1
