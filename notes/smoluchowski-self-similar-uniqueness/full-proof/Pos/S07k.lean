import Pos.S07j

/-! UPPER-EDGE-93, section 2: the rows (1)-(3) (PAPER.md 7422-7500). -/
namespace Smol1
open Real Set MeasureTheory

noncomputable section

/-- `(1-x) 2^k` form of the price: `-log Z` at `q >= .3` -/
lemma s07_Zlow {n q Z : ℝ} (n0 : 0 < n) (Z0 : 0 < Z) (q3 : 0.3 ≤ q)
    (pr : n * log 0.416 - 0.744 + (0.07 - n) - n * log (max q 0.3 / 0.43) - log (1 - q / (2.2:ℝ) ^ n)
      ≤ n * log Z) :
    0.416 ≤ Z * exp (s07_Lg q n) := by
  rw [max_eq_left q3] at pr
  have e : n * log 0.416 - 0.744 + (0.07 - n) - n * log (q / 0.43) - log (1 - q / (2.2:ℝ) ^ n)
      = n * (log 0.416 - s07_Lg q n) := by
    unfold s07_Lg; have := n0.ne'; field_simp <;> ring
  rw [e] at pr
  have h := le_of_mul_le_mul_left pr n0
  have := exp_le_exp.2 (show log 0.416 ≤ log Z + s07_Lg q n by linarith)
  rwa [exp_add, exp_log Z0, exp_log (by norm_num)] at this

/-- the cubic: the ratio `5.88 (nq)^3/(U F^2)` increases -/
lemma s07_Gd {n C c f x e : ℝ} (n0 : 0.06 ≤ n) (C0 : 1.048 ≤ C) (c0 : 1.87 ≤ c) (c1 : c ≤ 1.964)
    (f0 : 0.986 ≤ f) (f1 : f ≤ 0.992) (x0 : 0 < x) (x1 : x ≤ 0.37) (e0 : 0 ≤ e) :
    0 < f - 3.007 * x + c * x ^ 2 ∧
    0 ≤ (3 + e) / x - 1 / (n * (C - x)) - 2 * ((-3.007 + 2 * c * x) / (f - 3.007 * x + c * x ^ 2)) := by
  have x2 : 0 ≤ x ^ 2 := sq_nonneg x
  have F0 : 0 < f - 3.007 * x + c * x ^ 2 := by
    have := mul_le_mul_of_nonneg_right c0 x2
    have := mul_nonneg (sub_nonneg.2 x1) (show 0 ≤ 3.007 - 1.87 * (x + 0.37) by linarith)
    linarith
  have F1 : 0 < f - 3.007 * x + 1.964 * x ^ 2 := by
    have := mul_le_mul_of_nonneg_right c1 x2
    linarith
  refine ⟨F0, ?_⟩
  have Cx : 0 < 1.048 - x := by linarith
  have a1 : 3 / x ≤ (3 + e) / x := div_le_div_of_nonneg_right (by linarith) x0.le
  have a2 : 1 / (n * (C - x)) ≤ 50 / (3 * (1.048 - x)) := by
    have d := mul_le_mul n0 (show 1.048 - x ≤ C - x by linarith) Cx.le (by linarith)
    rw [div_le_div_iff₀ (mul_pos (by linarith) (by linarith)) (mul_pos (by norm_num) Cx)]
    linarith
  have a3 : (3.007 - 2 * 1.964 * x) / (f - 3.007 * x + 1.964 * x ^ 2)
      ≤ (3.007 - 2 * c * x) / (f - 3.007 * x + c * x ^ 2) := by
    have := mul_le_mul_of_nonneg_right c1 x0.le
    refine div_le_div₀ ?_ (by linarith) F0 ?_
    · have := mul_le_mul_of_nonneg_right c1 x0.le
      linarith
    · have := mul_le_mul_of_nonneg_right c1 x2
      linarith
  have key : 0 ≤ 3 / x - 50 / (3 * (1.048 - x))
      + 2 * ((3.007 - 2 * 1.964 * x) / (f - 3.007 * x + 1.964 * x ^ 2)) := by
    have e : 3 / x - 50 / (3 * (1.048 - x))
          + 2 * ((3.007 - 2 * 1.964 * x) / (f - 3.007 * x + 1.964 * x ^ 2))
        = (9 * (1.048 - x) * (f - 3.007 * x + 1.964 * x ^ 2) - 50 * x * (f - 3.007 * x + 1.964 * x ^ 2)
            + 6 * (3.007 - 2 * 1.964 * x) * x * (1.048 - x))
          / (3 * x * (1.048 - x) * (f - 3.007 * x + 1.964 * x ^ 2)) := by
      have := x0.ne'; have := Cx.ne'; have := F1.ne'
      generalize f - 3.007 * x + 1.964 * x ^ 2 = D at this ⊢
      field_simp
      ring
    rw [e]
    refine div_nonneg ?_ (mul_nonneg (mul_nonneg (by linarith) Cx.le) F1.le)
    rcases le_total (59 * x) 9.432 with hx | hx
    · have h := mul_nonneg (sub_nonneg.2 f0) (show 0 ≤ 9.432 - 59 * x by linarith)
      have p : 0 ≤ (9 * (1.048 - x) * (0.986 - 3.007 * x + 1.964 * x ^ 2) - 50 * x * (0.986 - 3.007 * x + 1.964 * x ^ 2)
          + 6 * (3.007 - 2 * 1.964 * x) * x * (1.048 - x)) := by
        nlinarith only [x0, x1, mul_nonneg (sub_nonneg.2 x1) (sq_nonneg (x - 0.3)), sq_nonneg (x - 0.305)]
      linarith
    · have h := mul_nonneg (sub_nonneg.2 f1) (show 0 ≤ 59 * x - 9.432 by linarith)
      have p : 0 ≤ (9 * (1.048 - x) * (0.992 - 3.007 * x + 1.964 * x ^ 2) - 50 * x * (0.992 - 3.007 * x + 1.964 * x ^ 2)
          + 6 * (3.007 - 2 * 1.964 * x) * x * (1.048 - x)) := by
        nlinarith only [x0, x1, mul_nonneg (sub_nonneg.2 x1) (sq_nonneg (x - 0.3)), sq_nonneg (x - 0.30775)]
      linarith
  have e2 : (-3.007 + 2 * c * x) / (f - 3.007 * x + c * x ^ 2)
      = -((3.007 - 2 * c * x) / (f - 3.007 * x + c * x ^ 2)) := by
    rw [← neg_div]; ring_nf
  rw [e2]
  linarith

/-- rows one and three below `.37`: `5.88 (nq)^3 < Z F^2` -/
lemma s07_G {n c f q r Z Fr : ℝ} (n0 : 0.06 ≤ n) (n1 : n ≤ 0.07) (c0 : 1.87 ≤ c) (c1 : c ≤ 1.964)
    (f0 : 0.986 ≤ f) (f1 : f ≤ 0.992) (q0 : 0 < q) (qr : q ≤ r) (r0 : 0.35 ≤ r) (r1 : r ≤ 0.37) (Z0 : 0 < Z)
    (pr : n * log 0.416 - 0.744 + (0.07 - n) - n * log (max q 0.3 / 0.43) - log (1 - q / (2.2:ℝ) ^ n)
      ≤ n * log Z)
    (F0 : 0 < Fr) (Fle : Fr ≤ f - 3.007 * r + c * r ^ 2)
    (tab : 5.88 * (n ^ 3 * exp (s07_Lg r n)) * r ^ 3 < 0.416 * Fr ^ 2) :
    5.88 * (n * q) ^ 3 < Z * (f - 3.007 * q + c * q ^ 2) ^ 2 := by
  have n' : 0 < n := by linarith
  set C := (2.2:ℝ) ^ n with hC
  have C0 : 1.048 ≤ C := by
    have h6 := s07_C6.1
    have := rpow_le_rpow_of_exponent_le (show (1:ℝ) ≤ 2.2 by norm_num) n0
    rw [hC]; linarith
  set F : ℝ → ℝ := fun x => f - 3.007 * x + c * x ^ 2 with hF
  have Fp : ∀ x, 0 < x → x ≤ 0.37 → 0 < F x := fun x x0 x1 =>
    (s07_Gd (e := 0) n0 C0 c0 c1 f0 f1 x0 x1 le_rfl).1
  have Cx : ∀ x : ℝ, x ≤ 0.37 → 0 < 1 - x / C := fun x x1 => by
    rw [sub_pos, div_lt_one (by linarith)]; linarith
  set g : ℝ → ℝ → ℝ := fun e x => (3 + e) * log x + log (1 - x / C) / n - 2 * log (F x) with hg
  have mono : ∀ e l u : ℝ, 0 ≤ e → 0 < l → l ≤ u → u ≤ 0.37 → g e l ≤ g e u := by
    intro e l u e0 l0 lu u1
    have d : ∀ x ∈ Icc l u, HasDerivAt (g e)
        ((3 + e) / x - 1 / (n * (C - x)) - 2 * ((-3.007 + 2 * c * x) / F x)) x := by
      intro x hx
      have x0 : 0 < x := lt_of_lt_of_le l0 hx.1
      have x1 : x ≤ 0.37 := hx.2.trans u1
      have Cp : 0 < C - x := by linarith
      have C' : C ≠ 0 := (show 0 < C by linarith).ne'
      have t1 := (hasDerivAt_log x0.ne').const_mul (3 + e)
      have t2 := ((((hasDerivAt_id x).div_const C).const_sub 1).log (Cx x x1).ne').div_const n
      have dF : HasDerivAt F (-3.007 + 2 * c * x) x := by
        have a := ((hasDerivAt_id x).const_mul 3.007).const_sub f
        have b := (hasDerivAt_pow 2 x).const_mul c
        refine (a.add b).congr_deriv ?_
        push_cast; ring
      have t3 := (dF.log (Fp x x0 x1).ne').const_mul 2
      refine ((t1.add t2).sub t3).congr_deriv ?_
      have e1 : 1 - x / C = (C - x) / C := by field_simp <;> ring
      have := x0.ne'; have := n'.ne'; have := Cp.ne'; have := (Fp x x0 x1).ne'
      simp only [id, e1]
      field_simp <;> ring
    have m : MonotoneOn (g e) (Icc l u) := by
      refine monotoneOn_of_deriv_nonneg (convex_Icc _ _) (fun x hx => (d x hx).continuousAt.continuousWithinAt)
        (fun x hx => (d x (interior_subset hx)).differentiableAt.differentiableWithinAt) fun x hx => ?_
      have hx' := interior_subset hx
      rw [(d x hx').deriv]
      exact (s07_Gd n0 C0 c0 c1 f0 f1 (lt_of_lt_of_le l0 hx'.1) (hx'.2.trans u1) e0).2
    exact m ⟨le_rfl, lu⟩ ⟨lu, le_rfl⟩ lu
  -- `Phi(q) <= Phi(r)`
  have r0' : 0 < r := by linarith
  have Fr0 : 0 < F r := Fp r r0' r1
  have q1 : q ≤ 0.37 := qr.trans r1
  set Lq := (0.744 - (0.07 - n) + log (1 - q / C)) / n + log (max q 0.3 / 0.43) with hLq
  have phi : 3 * log q + Lq - 2 * log (F q) ≤ 3 * log r + s07_Lg r n - 2 * log (F r) := by
    have er : s07_Lg r n = (0.744 - (0.07 - n)) / n + log (1 - r / C) / n + log (r / 0.43) := by
      unfold s07_Lg; rw [← hC]; ring
    have eq' : Lq = (0.744 - (0.07 - n)) / n + log (1 - q / C) / n + log (max q 0.3 / 0.43) := by
      rw [hLq]; ring
    have m1 := mono 1 0.3 r (by norm_num) (by norm_num) (by linarith) r1
    have lr : log (r / 0.43) = log r - log 0.43 := log_div r0'.ne' (by norm_num)
    rcases le_or_gt q 0.3 with c3 | c3
    · have m0 := mono 0 q 0.3 le_rfl q0 c3 (by norm_num)
      have m3 : log (max q 0.3 / 0.43) = log 0.3 - log 0.43 := by
        rw [max_eq_right c3, log_div (by norm_num) (by norm_num)]
      simp only [hg] at m0 m1
      rw [er, eq', m3, lr]
      linarith
    · have m2 := mono 1 q r (by norm_num) q0 qr r1
      have m3 : log (max q 0.3 / 0.43) = log q - log 0.43 := by
        rw [max_eq_left c3.le, log_div q0.ne' (by norm_num)]
      simp only [hg] at m2
      rw [er, eq', m3, lr]
      linarith
  have Zl : log 0.416 - Lq ≤ log Z := by
    have e : n * log 0.416 - 0.744 + (0.07 - n) - n * log (max q 0.3 / 0.43) - log (1 - q / C)
        = n * (log 0.416 - Lq) := by
      rw [hLq]; have := n'.ne'; field_simp <;> ring
    rw [e] at pr
    exact le_of_mul_le_mul_left pr n'
  have Fq0 : 0 < F q := Fp q q0 q1
  have tab' := log_lt_log (mul_pos (mul_pos (by norm_num) (mul_pos (pow_pos n' 3) (exp_pos _))) (pow_pos r0' 3)) tab
  rw [log_mul (mul_pos (by norm_num) (mul_pos (pow_pos n' 3) (exp_pos _))).ne' (pow_pos r0' 3).ne',
    log_mul (by norm_num) (mul_pos (pow_pos n' 3) (exp_pos _)).ne', log_mul (pow_pos n' 3).ne' (exp_pos _).ne',
    log_exp, log_mul (by norm_num) (pow_pos F0 2).ne'] at tab'
  have FrF : log Fr ≤ log (F r) := log_le_log F0 Fle
  simp only [log_pow] at tab'
  push_cast at tab'
  have goal : log (5.88 * (n * q) ^ 3) < log (Z * F q ^ 2) := by
    rw [log_mul (by norm_num) (pow_pos (mul_pos n' q0) 3).ne', log_pow, log_mul n'.ne' q0.ne',
      log_mul Z0.ne' (pow_pos Fq0 2).ne', log_pow]
    push_cast
    linarith
  exact (log_lt_log_iff (mul_pos (by norm_num) (pow_pos (mul_pos n' q0) 3)) (mul_pos Z0 (pow_pos Fq0 2))).1 goal

set_option maxHeartbeats 400000 in
/-- rows (3) at an end point -/
lemma s07_end {n c N f C x T6 T7 : ℝ} (n0 : 0.06 ≤ n) (n1 : n ≤ 0.07) (N0 : 0.96 ≤ N) (c0 : 0 ≤ c) (c1 : c ≤ 0.021)
    (cf : 0 < 1 - c / n) (hC : C = (2.2:ℝ) ^ n) (x0 : 0.37 ≤ x) (x1 : x ≤ 0.43)
    (Fx : 0 < f - 3.007 * x + 1.898 / N * x ^ 2) (h6 : exp (s07_Lg x 0.06) ≤ T6) (h7 : exp (s07_Lg x 0.07) ≤ T7)
    (k : 3.65 * x ^ 2 * ((N - 2 * x) / (N - x)) * max (0.06 ^ 2 * (1 - c / 0.06) * T6) (0.07 ^ 2 * (1 - c / 0.07) * T7)
      ≤ 0.415 * (f - 3.007 * x + 1.898 / N * x ^ 2)) :
    3 * log x + log (1 - x / C) / n + log (N - 2 * x) - log (N - x) - log (f - 3.007 * x + 1.898 / N * x ^ 2)
      ≤ log (0.415 / 3.65) - log (n ^ 2 * (1 - c / n)) - (0.744 - (0.07 - n)) / n + log 0.43 := by
  have n' : 0 < n := by linarith
  have x0' : 0 < x := by linarith
  have c6 : 0 < 1 - c / 0.06 := by
    have : c / 0.06 < 1 := by rw [div_lt_one (by norm_num)]; linarith
    linarith
  have c7 : 0 < 1 - c / 0.07 := by
    have : c / 0.07 < 1 := by rw [div_lt_one (by norm_num)]; linarith
    linarith
  have H := s07_hconv (j := 2) (q := x) (c := c) (by norm_num) x0' x1 c0 c1 (fun _ => le_rfl) n0 n1
    (M := max (0.06 ^ 2 * (1 - c / 0.06) * T6) (0.07 ^ 2 * (1 - c / 0.07) * T7))
    (le_trans (mul_le_mul_of_nonneg_left h6 (mul_nonneg (by norm_num) c6.le)) (le_max_left _ _))
    (le_trans (mul_le_mul_of_nonneg_left h7 (mul_nonneg (by norm_num) c7.le)) (le_max_right _ _))
  have N2 : 0 < N - 2 * x := by linarith
  have N1' : 0 < N - x := by linarith
  have Kx : 0 < (N - 2 * x) / (N - x) := div_pos N2 N1'
  have eK : log ((N - 2 * x) / (N - x)) = log (N - 2 * x) - log (N - x) := log_div N2.ne' N1'.ne'
  have eL : s07_Lg x n = (0.744 - (0.07 - n)) / n + log (1 - x / C) / n + log x - log 0.43 := by
    unfold s07_Lg; rw [← hC, log_div x0'.ne' (by norm_num)]; ring
  generalize f - 3.007 * x + 1.898 / N * x ^ 2 = F at Fx k ⊢
  generalize (N - 2 * x) / (N - x) = K at Kx eK k
  have p : 3.65 * x ^ 2 * K * (n ^ 2 * (1 - c / n) * exp (s07_Lg x n)) ≤ 0.415 * F :=
    (mul_le_mul_of_nonneg_left H (mul_nonneg (mul_nonneg (by norm_num) (sq_nonneg x)) Kx.le)).trans k
  have nc : 0 < n ^ 2 * (1 - c / n) := mul_pos (pow_pos n' 2) cf
  have x2 : 0 < x ^ 2 := pow_pos x0' 2
  have l := log_le_log (mul_pos (mul_pos (mul_pos (by norm_num) x2) Kx) (mul_pos nc (exp_pos _))) p
  rw [log_mul (mul_pos (mul_pos (by norm_num) x2) Kx).ne' (mul_pos nc (exp_pos _)).ne',
    log_mul (mul_pos (by norm_num) x2).ne' Kx.ne', log_mul (by norm_num) x2.ne', log_mul nc.ne' (exp_pos _).ne',
    log_exp, log_mul (by norm_num) Fx.ne', log_pow] at l
  rw [eK, eL] at l
  rw [log_div (by norm_num) (by norm_num)]
  push_cast at l
  linarith

set_option maxHeartbeats 400000 in
/-- the rows (3) -/
lemma s07_row34 {n q Z N f l r c F T6 T7 : ℝ} (n0 : 0.06 ≤ n) (n1 : n ≤ 0.07) (N0 : 0.96 ≤ N) (N1 : N ≤ 0.97)
    (f0 : 0.986 ≤ f) (f1 : f ≤ 0.992) (l0 : 0.37 ≤ l) (r1 : r ≤ 0.43) (lr : l < r) (wr : r - l ≤ 0.015)
    (Fr : 0 < f - 3.007 * r + 1.898 / N * r ^ 2) (ql : l ≤ q) (qr : q ≤ r) (c0 : 0 ≤ c) (c1 : c ≤ 0.021)
    (cr : c * r ≤ 0.155 * ((N - 2 * r) / (N - r)) * (f - 3.007 * r + 1.898 / N * r ^ 2))
    (hF : F = f - 3.007 * q + 1.898 / N * q ^ 2)
    {T6' T7' : ℝ} (l6 : exp (s07_Lg l 0.06) ≤ T6) (l7 : exp (s07_Lg l 0.07) ≤ T7)
    (r6 : exp (s07_Lg r 0.06) ≤ T6' ) (r7 : exp (s07_Lg r 0.07) ≤ T7')
    (kl : 3.65 * l ^ 2 * ((N - 2 * l) / (N - l)) * max (0.06 ^ 2 * (1 - c / 0.06) * T6) (0.07 ^ 2 * (1 - c / 0.07) * T7)
      ≤ 0.415 * (f - 3.007 * l + 1.898 / N * l ^ 2))
    (kr : 3.65 * r ^ 2 * ((N - 2 * r) / (N - r)) * max (0.06 ^ 2 * (1 - c / 0.06) * T6') (0.07 ^ 2 * (1 - c / 0.07) * T7')
      ≤ 0.415 * (f - 3.007 * r + 1.898 / N * r ^ 2))
    (Z0 : 0 < Z) (Zl : 0.416 ≤ Z * exp (s07_Lg q n))  (fN : f ≤ 1.029 * N):
    0.48 * ((N - 2 * q) / (N - q)) * F ≤ 1.546 * (n * q) ∧
    3.65 * (n * q) ^ 2 * (((N - 2 * q) / (N - q)) / F) * (1 - 0.155 * ((N - 2 * q) / (N - q)) * F / (n * q)) < Z := by
  have n' : 0 < n := by linarith
  have N' : 0 < N := by linarith
  have q0 : 0 < q := by linarith
  have q4 : q ≤ 0.43 := qr.trans r1
  set C := (2.2:ℝ) ^ n with hC
  have C0 : 1.048 ≤ C := by
    have h6 := s07_C6.1
    have := rpow_le_rpow_of_exponent_le (show (1:ℝ) ≤ 2.2 by norm_num) n0
    rw [hC]; linarith
  set Fn : ℝ → ℝ := fun x => f - 3.007 * x + 1.898 / N * x ^ 2 with hFn
  set K : ℝ → ℝ := fun x => (N - 2 * x) / (N - x) with hK
  clear_value C Fn K
  have a1 : 1.956 ≤ 1.898 / N := by rw [le_div_iff₀ N']; linarith
  have a2 : 1.898 / N ≤ 1.978 := by rw [div_le_iff₀ N']; linarith
  have Fm : ∀ x y : ℝ, 0.37 ≤ x → x ≤ y → y ≤ 0.43 → Fn y ≤ Fn x := by
    intro x y x0 xy y1
    have e : Fn x - Fn y = (y - x) * (3.007 - 1.898 / N * (x + y)) := by simp only [hFn]; ring
    have := mul_le_mul a2 (show x + y ≤ 0.86 by linarith) (by linarith) (by norm_num)
    have := mul_nonneg (show 0 ≤ y - x by linarith) (show 0 ≤ 3.007 - 1.898 / N * (x + y) by linarith)
    linarith
  have Kpos : ∀ x : ℝ, x ≤ 0.43 → 0 < K x := fun x x1 => by
    simp only [hK]; exact div_pos (by linarith) (by linarith)
  have Frn : 0 < Fn r := by simp only [hFn]; exact Fr
  have eK0 : K q = (N - 2 * q) / (N - q) := by simp only [hK]
  have Km : ∀ x y : ℝ, x ≤ y → y ≤ 0.43 → K y ≤ K x := by
    intro x y xy y1
    simp only [hK]
    rw [div_le_div_iff₀ (by linarith) (by linarith)]
    have := mul_le_mul_of_nonneg_left xy N'.le
    linarith
  have Fq : Fn r ≤ Fn q := Fm q r (l0.trans ql) qr r1
  have Fq0 : 0 < Fn q := lt_of_lt_of_le Frn Fq
  have Fl0 : 0 < Fn l := lt_of_lt_of_le Frn (Fm l r l0 lr.le r1)
  have eF : F = Fn q := by simp only [hFn]; exact hF
  have Kq := Kpos q q4
  constructor
  · rw [eF]
    have F7 : Fn q ≤ Fn 0.37 := Fm 0.37 q le_rfl (l0.trans ql) q4
    have K7 : K q ≤ K 0.37 := Km 0.37 q (l0.trans ql) q4
    have F37 : Fn 0.37 ≤ 0.151 := by
      have := mul_le_mul_of_nonneg_right a2 (show (0:ℝ) ≤ 0.37 ^ 2 by norm_num)
      simp only [hFn]; linarith
    have K37 : K 0.37 ≤ 0.384 := by
      simp only [hK]
      rw [div_le_iff₀ (by linarith)]; linarith
    have p := mul_le_mul (K7.trans K37) (F7.trans F37) Fq0.le (by norm_num)
    have nq := mul_le_mul n0 (l0.trans ql) (by norm_num) n'.le
    rw [← eK0]
    linarith
  -- endpoint values
  have cf : 0 < 1 - c / n := by
    have : c / n < 1 := by rw [div_lt_one n']; linarith
    linarith
  have hl := s07_end (x := l) (T6 := T6) (T7 := T7) n0 n1 N0 c0 c1 cf hC l0 (lr.le.trans r1)
    (by have h := Fl0; simp only [hFn] at h; exact h) l6 l7 kl
  have hr := s07_end (x := r) (T6 := T6') (T7 := T7') n0 n1 N0 c0 c1 cf hC (l0.trans lr.le) r1 Fr r6 r7 kr
  have ph := s07_phi (C := C) n0 n1 C0 N0 N1 f0 f1 l0 r1 lr wr Fr ql qr fN hl hr
  -- the factor
  have cq : c * q ≤ 0.155 * K q * Fn q := by
    have h1 : c * q ≤ c * r := mul_le_mul_of_nonneg_left qr c0
    have h2 : 0.155 * K r * Fn r ≤ 0.155 * K q * Fn q := by
      have := mul_le_mul (Km q r qr r1) Fq Frn.le Kq.le
      linarith
    have crn : c * r ≤ 0.155 * K r * Fn r := by simp only [hK, hFn]; exact cr
    exact h1.trans (crn.trans h2)
  have fac : 1 - 0.155 * K q * Fn q / (n * q) ≤ 1 - c / n := by
    have : c / n ≤ 0.155 * K q * Fn q / (n * q) := by
      rw [div_le_div_iff₀ n' (mul_pos n' q0)]
      have := mul_le_mul_of_nonneg_left cq n'.le
      linarith
    linarith
  rw [eF, ← eK0]
  have x2 : 0 < q ^ 2 := pow_pos q0 2
  have nc : 0 < n ^ 2 * (1 - c / n) := mul_pos (pow_pos n' 2) cf
  have eK : log (K q) = log (N - 2 * q) - log (N - q) := by
    rw [eK0]
    exact log_div (show 0 < N - 2 * q by linarith).ne' (show 0 < N - q by linarith).ne'
  have eL : s07_Lg q n = (0.744 - (0.07 - n)) / n + log (1 - q / C) / n + log q - log 0.43 := by
    unfold s07_Lg; rw [← hC, log_div q0.ne' (by norm_num)]; ring
  have key : 3.65 * q ^ 2 * K q / Fn q * (n ^ 2 * (1 - c / n)) * exp (s07_Lg q n) < 0.416 := by
    have pos : 0 < 3.65 * q ^ 2 * K q / Fn q * (n ^ 2 * (1 - c / n)) * exp (s07_Lg q n) :=
      mul_pos (mul_pos (div_pos (mul_pos (mul_pos (by norm_num) x2) Kq) Fq0) nc) (exp_pos _)
    have l : log (3.65 * q ^ 2 * K q / Fn q * (n ^ 2 * (1 - c / n)) * exp (s07_Lg q n)) < log 0.416 := by
      rw [log_mul (mul_pos (div_pos (mul_pos (mul_pos (by norm_num) x2) Kq) Fq0) nc).ne' (exp_pos _).ne',
        log_mul (div_pos (mul_pos (mul_pos (by norm_num) x2) Kq) Fq0).ne' nc.ne', log_exp,
        log_div (mul_pos (mul_pos (by norm_num) x2) Kq).ne' Fq0.ne',
        log_mul (mul_pos (by norm_num) x2).ne' Kq.ne', log_mul (by norm_num) x2.ne', log_pow, eK, eL]
      have gap : log 0.415 + 0.002 < log 0.416 := by
        have h := one_sub_inv_le_log_of_pos (show (0:ℝ) < 0.416 / 0.415 by norm_num)
        rw [log_div (by norm_num) (by norm_num)] at h
        norm_num at h ⊢; linarith
      rw [log_div (by norm_num) (by norm_num)] at ph
      have eFq : Fn q = f - 3.007 * q + 1.898 / N * q ^ 2 := by simp only [hFn]
      rw [eFq]
      push_cast
      linarith
    exact (log_lt_log_iff pos (by norm_num)).1 l
  have le : 3.65 * (n * q) ^ 2 * (K q / Fn q) * (1 - 0.155 * K q * Fn q / (n * q))
      ≤ 3.65 * q ^ 2 * K q / Fn q * (n ^ 2 * (1 - c / n)) := by
    have e : 3.65 * q ^ 2 * K q / Fn q * (n ^ 2 * (1 - c / n)) = 3.65 * (n * q) ^ 2 * (K q / Fn q) * (1 - c / n) := by
      ring
    rw [e]
    exact mul_le_mul_of_nonneg_left fac
      (mul_nonneg (mul_nonneg (by norm_num) (sq_nonneg _)) (div_nonneg Kq.le Fq0.le))
  refine lt_of_le_of_lt le ?_
  have h2 := lt_of_lt_of_le key Zl
  exact lt_of_mul_lt_mul_right h2 (exp_pos _).le

/-- the sign from the test (2) -/
lemma s07_final {n q P F x k D A B d : ℝ} (n0 : 0.06 ≤ n) (n1 : n ≤ 0.07) (q0 : 0 < q) (q4 : q ≤ 0.43) (P0 : 0 < P)
    (F0 : 0 < F) (FD : F ≤ D) (A0 : 0 < A) (A1 : A ≤ 2.01 * n * q) (dB : 0.87204 * P ≤ d * B)
    (kx : x - 1.29 * P ≤ k) (test : 1.546 * (n * q) / F < 0.424 * P / (n * q) + 0.24 * x) :
    1.24 ^ 2 * A ^ 2 / D < 2 * (d * B + (1.24 - 1) * k * A) := by
  have nq : 0 < n * q := mul_pos (by linarith) q0
  have nq1 : n * q ≤ 0.0301 := (mul_le_mul n1 q4 q0.le (by norm_num)).trans (by norm_num)
  have D0 : 0 < D := F0.trans_le FD
  have t : 1.546 * (n * q) < F * (0.424 * P / (n * q) + 0.24 * x) := by
    rw [div_lt_iff₀ F0] at test; linarith
  have dA : (0.424 * P / (n * q) + 0.24 * x) * A ≤ d * B + 0.24 * k * A := by
    have e1 : (0.424 * P / (n * q) + 0.3096 * P) * A ≤ d * B := by
      refine le_trans ?_ dB
      have a : 0.424 * P / (n * q) + 0.3096 * P ≤ 0.87204 * P / (2.01 * n * q) := by
        rw [div_add' _ _ _ nq.ne', div_le_div_iff₀ nq (by positivity)]
        have := mul_le_mul_of_nonneg_left nq1 (mul_nonneg P0.le nq.le)
        have := mul_pos P0 nq
        linarith
      have := mul_le_mul a A1 A0.le (div_nonneg (by linarith) (by positivity))
      refine this.trans_eq ?_
      have : n ≠ 0 := (show 0 < n by linarith).ne'
      have := q0.ne'
      field_simp <;> ring
    have := mul_le_mul_of_nonneg_right kx (show 0 ≤ 0.24 * A by linarith)
    linarith
  rw [div_lt_iff₀ D0]
  have s0 : 0 ≤ 0.424 * P / (n * q) + 0.24 * x := by
    by_contra c
    push Not at c
    have := mul_neg_of_pos_of_neg F0 c
    linarith
  have m1 : 1.546 * (n * q) * A < F * (d * B + 0.24 * k * A) := by
    have a := mul_lt_mul_of_pos_right t A0
    have b := mul_le_mul_of_nonneg_left dA F0.le
    linarith
  have m2 : 1.24 ^ 2 * A ^ 2 < 2 * (1.546 * (n * q) * A) := by
    have := mul_le_mul_of_nonneg_left A1 A0.le
    have := mul_pos nq A0
    linarith
  have pos : 0 < d * B + 0.24 * k * A := by
    have : 0 < F * (d * B + 0.24 * k * A) := lt_trans (mul_pos (mul_pos (by norm_num) nq) A0) m1
    exact pos_of_mul_pos_right this F0.le
  have m3 := mul_le_mul_of_nonneg_right FD pos.le
  linarith

/-- (3) implies the test (2) -/
lemma s07_use {n q P Z F K : ℝ} {C : Prop} (n0 : 0.06 ≤ n) (n1 : n ≤ 0.07) (q0 : 0 < q) (q4 : q ≤ 0.43) (P0 : 0 < P)
    (Z0 : 0 < Z) (K0 : True)
    (Row : 0.48 * K * F ≤ 1.546 * (n * q) ∧ 3.65 * (n * q) ^ 2 * (K / F) * (1 - 0.155 * K * F / (n * q)) < Z)
    (F0 : 0 < F) (ZK : Z / P ≤ K)
    (fin : 0 < F → 1.546 * (n * q) / F < 0.424 * P / (n * q) + 0.24 * (Z / P) → C) : C := by
  refine fin F0 ?_
  obtain ⟨R1, R2⟩ := Row
  by_contra c
  push Not at c
  have n' : 0 < n := by linarith
  have nq : 0 < n * q := mul_pos n' q0
  set x := Z / P with hx
  have x0 : 0 < x := div_pos Z0 P0
  have K' : 0 < K := x0.trans_le ZK
  have PZ : P = Z / x := by rw [hx]; have := P0.ne'; have := Z0.ne'; field_simp <;> ring
  set G := 1.546 * (n * q) / F with hG
  have GF : K * 0.48 ≤ G := by rw [hG, le_div_iff₀ F0]; linarith
  have h1 : 0.424 * Z / (n * q) ≤ x * (G - 0.24 * x) := by
    have := mul_le_mul_of_nonneg_left (show 0.424 * P / (n * q) ≤ G - 0.24 * x by linarith) x0.le
    have e : x * (0.424 * P / (n * q)) = 0.424 * Z / (n * q) := by
      rw [PZ]; have := x0.ne'; field_simp <;> ring
    linarith
  have h2 : x * (G - 0.24 * x) ≤ K * (G - 0.24 * K) := by
    have := mul_nonneg (show 0 ≤ K - x by linarith) (show 0 ≤ G - 0.24 * (K + x) by linarith)
    linarith
  have h3 := h1.trans h2
  rw [div_le_iff₀ nq] at h3
  have KF : 0 ≤ K * F / (n * q) := div_nonneg (mul_nonneg K'.le F0.le) nq.le
  have KF1 : K * F / (n * q) ≤ 3.23 := by rw [div_le_iff₀ nq]; linarith
  have h4 : Z ≤ 3.65 * (n * q) ^ 2 * (K / F) * (1 - 0.155 * K * F / (n * q)) := by
    have e : K * (G - 0.24 * K) * (n * q)
        = 1.546 * (n * q) ^ 2 * (K / F) * (1 - 0.24 / 1.546 * (K * F / (n * q))) := by
      rw [hG]; have := F0.ne'; have := nq.ne'; field_simp <;> ring
    rw [e] at h3
    have c0 : 0 ≤ (n * q) ^ 2 * (K / F) := mul_nonneg (sq_nonneg _) (div_nonneg K'.le F0.le)
    have e1 : 0.155 * K * F / (n * q) = 0.155 * (K * F / (n * q)) := by ring
    rw [e1]
    have a : 1.546 * (1 - 0.24 / 1.546 * (K * F / (n * q)))
        ≤ 0.424 * (3.65 * (1 - 0.155 * (K * F / (n * q)))) := by linarith
    have := mul_le_mul_of_nonneg_left a c0
    linarith
  linarith

/-- the AM-GM step: `5.88 (nq)^3 < Z F^2` gives the test (2) -/
lemma s07_am {n q P Z F : ℝ} (nq : 0 < n * q) (P0 : 0 < P) (Z0 : 0 < Z) (F0 : 0 < F)
    (G : 5.88 * (n * q) ^ 3 < Z * F ^ 2) :
    1.546 * (n * q) / F < 0.424 * P / (n * q) + 0.24 * (Z / P) := by
  set al := 0.424 * P / (n * q) with hal
  set be := 0.24 * (Z / P) with hbe
  have al0 : 0 ≤ al := div_nonneg (by linarith) nq.le
  have be0 : 0 ≤ be := mul_nonneg (by norm_num) (div_nonneg Z0.le P0.le)
  have prod : al * be = 0.10176 * Z / (n * q) := by
    rw [hal, hbe]
    have e : 0.424 * P / (n * q) * (0.24 * (Z / P)) = 0.10176 * Z / (n * q) * (P / P) := by ring
    rw [e, div_self P0.ne', mul_one]
  have sq : (1.546 * (n * q) / F) ^ 2 < 4 * (al * be) := by
    rw [prod, div_pow, mul_div_assoc', div_lt_div_iff₀ (pow_pos F0 2) nq]
    have := pow_pos nq 3
    linarith
  have am : 4 * (al * be) ≤ (al + be) ^ 2 := by have := sq_nonneg (al - be); linarith
  exact lt_of_pow_lt_pow_left₀ 2 (by linarith) (sq.trans_le am)

/-- the heights `n^3 / U` -/
lemma s07_hj {n : ℝ} (n0 : 0.06 ≤ n) (n1 : n ≤ 0.07) (r T6 T7 M3 : ℝ) (r0 : 0 < r) (r1 : r ≤ 0.43)
    (h6 : exp (s07_Lg r 0.06) ≤ T6) (h7 : exp (s07_Lg r 0.07) ≤ T7) (k6 : 0.06 ^ 3 * T6 ≤ M3)
    (k7 : 0.07 ^ 3 * T7 ≤ M3) : n ^ 3 * exp (s07_Lg r n) ≤ M3 := by
  have H := s07_hconv (j := 3) (q := r) (c := 0) (by norm_num) r0 r1 le_rfl (by norm_num) (fun _ => by norm_num)
    n0 n1 (M := M3)
    (by rw [zero_div, sub_zero, mul_one]; exact (mul_le_mul_of_nonneg_left h6 (by norm_num)).trans k6)
    (by rw [zero_div, sub_zero, mul_one]; exact (mul_le_mul_of_nonneg_left h7 (by norm_num)).trans k7)
  rwa [zero_div, sub_zero, mul_one] at H

set_option maxHeartbeats 400000 in
/-- UPPER-EDGE-93 §2: the four rows, below `p` -/
lemma s07_rows4 {n q P Z w R m D : ℝ} {Cn : Prop} (n0 : 0.06 ≤ n) (n1 : n ≤ 0.07) (q0 : 0 < q) (q4 : q < 0.43)
    (P0 : 0 < P) (Z0 : 0 < Z) (Pu : P ≤ 0.057)
    (price : n * log 0.416 - 0.744 + (0.07 - n) - n * log (max q 0.3 / 0.43) - log (1 - q / (2.2:ℝ) ^ n)
      ≤ n * log Z)
    (w0 : 0 < w) (ws : w ≤ 0.074) (W2 : 0.35 ≤ q → w ≤ 1.083 * P) (R0 : 0 ≤ R) (m0 : 0 < m)
    (M2 : ∀ c : ℝ, w ≤ c → c ≤ 0.33 → m ≤ 1 + c - (1 - 3 * c) * R)
    (RN : ∀ N : ℝ, 0.956 ≤ N → m ^ n ≤ N → q / (N - q) ≤ R) (MN101 : m ^ n ≤ 1.01)
    (row : ∀ N f : ℝ, 0.956 ≤ N → N ≤ 1.02 → m ^ n ≤ N → 0.245 * P ≤ 1 - f →
      f - 3.007 * q + 1.898 / N * q ^ 2 ≤ D ∧ Z / P ≤ (N - 2 * q) / (N - q))
    (fin : ∀ F : ℝ, 0 < F → F ≤ D → 1.546 * (n * q) / F < 0.424 * P / (n * q) + 0.24 * (Z / P) → Cn) : Cn := by
  have n' : 0 < n := by linarith
  rcases le_or_gt q 0.35 with c1 | c1
  · -- row one
    obtain ⟨FD, _⟩ := row 1.01 0.986 (by norm_num) (by norm_num) MN101 (by linarith)
    have T := s07_hj n0 n1 0.35 193 108 0.041688 (by norm_num) (by norm_num) s07_e35_6 s07_e35_7 (by norm_num) (by norm_num)
    have G := s07_G (n := n) (c := 1.898 / 1.01) (f := 0.986) (q := q) (r := 0.35) (Z := Z) (Fr := 0.163) n0 n1
      (by norm_num) (by norm_num) le_rfl (by norm_num) q0 c1 le_rfl (by norm_num) Z0 price (by norm_num) (by norm_num)
      (by linarith)
    have F0 : 0 < 0.986 - 3.007 * q + 1.898 / 1.01 * q ^ 2 := by
      have := mul_nonneg (show 0 ≤ 0.35 - q by linarith)
        (show 0 ≤ 3.007 - 1.898 / 1.01 * (q + 0.35) by norm_num; linarith)
      linarith
    exact fin _ F0 FD (s07_am (mul_pos n' q0) P0 Z0 F0 G)
  have q35 : 0.35 ≤ q := c1.le
  have w2 := W2 q35
  have R53 : 0.53 ≤ R := by
    refine le_trans ?_ (RN 1.01 (by norm_num) MN101)
    rw [le_div_iff₀ (by linarith)]; linarith
  have MN1 : m ^ n ≤ 1 := by
    have a1 := M2 w le_rfl (by linarith)
    have a2 := mul_le_mul_of_nonneg_left R53 (show 0 ≤ 1 - 3 * w by linarith)
    have a3 : m ≤ 1 := by linarith
    exact rpow_le_one m0.le a3 n'.le
  rcases le_or_gt q 0.39 with c2 | c2
  · rcases le_or_gt 0.03 P with c3 | c3
    · -- row two
      obtain ⟨FD, _⟩ := row 1 0.986 (by norm_num) (by norm_num) MN1 (by linarith)
      have Fq : 0.1019 < 0.986 - 3.007 * q + 1.898 / 1 * q ^ 2 := by
        have := mul_nonneg (show 0 ≤ 0.39 - q by linarith) (show 0 ≤ 3.007 - 1.898 * (q + 0.39) by linarith)
        linarith
      have F0 : 0 < 0.986 - 3.007 * q + 1.898 / 1 * q ^ 2 := by linarith
      refine fin _ F0 FD ?_
      have nq : 0 < n * q := mul_pos n' q0
      have be0 : 0 ≤ 0.24 * (Z / P) := mul_nonneg (by norm_num) (div_nonneg Z0.le P0.le)
      have : 1.546 * (n * q) / (0.986 - 3.007 * q + 1.898 / 1 * q ^ 2) < 0.424 * P / (n * q) := by
        rw [div_lt_div_iff₀ F0 nq]
        have nq1 : n * q ≤ 0.0273 := (mul_le_mul n1 c2 q0.le (by norm_num)).trans (by norm_num)
        have s := pow_le_pow_left₀ nq.le nq1 2
        have a1 := mul_le_mul c3 Fq.le (by norm_num) P0.le
        linarith
      linarith
    have R538 : 0.538 ≤ R := by
      refine le_trans ?_ (RN 1 (by norm_num) MN1)
      rw [le_div_iff₀ (by linarith)]; linarith
    have m55 : m ≤ 0.55 ^ 1 ∨ m ≤ 0.564 := by
      right
      have a1 := M2 0.0325 (by linarith) (by norm_num)
      linarith
    have m564 : m ≤ 0.564 := by
      rcases m55 with h0 | h0
      · exact h0.trans (by norm_num)
      · exact h0
    have N1 : m ^ n ≤ 0.968 := by
      exact s07_pow m0.le (m564.trans (by norm_num)) (by norm_num) (by norm_num) n0
    have R56 : 0.566 ≤ R := by
      refine le_trans ?_ (RN 0.968 (by norm_num) N1)
      rw [le_div_iff₀ (by linarith)]; linarith
    have m54 : m ≤ 0.539 := by
      have a1 := M2 0.0325 (by linarith) (by norm_num)
      linarith
    have MN967 : m ^ n ≤ 0.967 := by
      exact s07_pow m0.le (m54.trans (by norm_num)) (by norm_num) (by norm_num) n0
    obtain ⟨FD, ZK⟩ := row 0.967 0.992 (by norm_num) (by norm_num) MN967 (by linarith)
    rcases le_or_gt q 0.37 with c4 | c4
    · -- row three below `.37`
      have T := s07_hj n0 n1 0.37 127 76 0.027433 (by norm_num) (by norm_num) s07_e37_6 s07_e37_7 (by norm_num) (by norm_num)
      have G := s07_G (n := n) (c := 1.898 / 0.967) (f := 0.992) (q := q) (r := 0.37) (Z := Z) (Fr := 0.148) n0 n1
        (by norm_num) (by norm_num) (by norm_num) le_rfl q0 c4 (by norm_num) le_rfl Z0 price (by norm_num)
        (by norm_num) (by linarith)
      have F0 : 0 < 0.992 - 3.007 * q + 1.898 / 0.967 * q ^ 2 := by
        have := mul_nonneg (show 0 ≤ 0.37 - q by linarith) (show 0 ≤ 3.007 - 1.898 / 0.967 * (q + 0.37) by
          norm_num; linarith)
        have : (0:ℝ) < 0.992 - 3.007 * 0.37 + 1.898 / 0.967 * 0.37 ^ 2 := by norm_num
        nlinarith only [this, ‹0 ≤ (0.37 - q) * (3.007 - 1.898 / 0.967 * (q + 0.37))›]
      exact fin _ F0 FD (s07_am (mul_pos n' q0) P0 Z0 F0 G)
    · -- row three above `.37`
      have Zl := s07_Zlow n' Z0 (by linarith : 0.3 ≤ q) price
      have tail : ∀ l r c T6 T7 T6' T7' : ℝ, 0.37 ≤ l → r ≤ 0.43 → l < r → r - l ≤ 0.015 →
          0 < 0.992 - 3.007 * r + 1.898 / 0.967 * r ^ 2 → l ≤ q → q ≤ r → 0 ≤ c → c ≤ 0.021 →
          c * r ≤ 0.155 * ((0.967 - 2 * r) / (0.967 - r)) * (0.992 - 3.007 * r + 1.898 / 0.967 * r ^ 2) →
          exp (s07_Lg l 0.06) ≤ T6 → exp (s07_Lg l 0.07) ≤ T7 → exp (s07_Lg r 0.06) ≤ T6' →
          exp (s07_Lg r 0.07) ≤ T7' →
          3.65 * l ^ 2 * ((0.967 - 2 * l) / (0.967 - l)) * max (0.06 ^ 2 * (1 - c / 0.06) * T6)
            (0.07 ^ 2 * (1 - c / 0.07) * T7) ≤ 0.415 * (0.992 - 3.007 * l + 1.898 / 0.967 * l ^ 2) →
          3.65 * r ^ 2 * ((0.967 - 2 * r) / (0.967 - r)) * max (0.06 ^ 2 * (1 - c / 0.06) * T6')
            (0.07 ^ 2 * (1 - c / 0.07) * T7') ≤ 0.415 * (0.992 - 3.007 * r + 1.898 / 0.967 * r ^ 2) →
          Cn := by
        intro l r c T6 T7 T6' T7' l0 r1 lr wr Fr ql qr c0 c1 cr l6 l7 r6 r7 kl kr
        have Row := s07_row34 (n := n) (q := q) (Z := Z) (N := 0.967) (f := 0.992) (l := l) (r := r) (c := c)
          (F := 0.992 - 3.007 * q + 1.898 / 0.967 * q ^ 2) n0 n1 (by norm_num) (by norm_num) (by norm_num) le_rfl
          l0 r1 lr wr Fr ql qr c0 c1 cr rfl l6 l7 r6 r7 kl kr Z0 Zl (by norm_num)
        exact s07_use n0 n1 q0 q4.le P0 Z0 trivial Row (show 0 < _ from lt_of_lt_of_le Fr (by
          have := mul_nonneg (show 0 ≤ r - q by linarith)
            (show 0 ≤ 3.007 - 1.898 / 0.967 * (q + r) by norm_num; linarith)
          nlinarith only [this])) ZK (fun F0 test => fin _ F0 FD test)
      rcases le_or_gt q 0.38 with d | d
      · exact tail 0.37 0.38 0.01908 127 76 101 64 le_rfl (by norm_num) (by norm_num) (by norm_num) (by norm_num) c4.le d
          (by norm_num) (by norm_num) (by norm_num) s07_e37_6 s07_e37_7 s07_e38_6 s07_e38_7
          (by rw [max_def]; split_ifs <;> norm_num) (by rw [max_def]; split_ifs <;> norm_num)
      · exact tail 0.38 0.39 0.01516 101 64 81 53 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
          d.le c2 (by norm_num) (by norm_num) (by norm_num) s07_e38_6 s07_e38_7 s07_e39_6 s07_e39_7
          (by rw [max_def]; split_ifs <;> norm_num) (by rw [max_def]; split_ifs <;> norm_num)
  · -- row four
    have w3 : w ≤ 0.0618 := by linarith
    have R639 : 0.639 ≤ R := by
      refine le_trans ?_ (RN 1 (by norm_num) MN1)
      rw [le_div_iff₀ (by linarith)]; linarith
    have m55 : m ≤ 0.542 := by
      have a1 := M2 0.0618 w3 (by norm_num)
      linarith
    have N1 : m ^ n ≤ 0.97 := by
      exact s07_pow m0.le (m55.trans (by norm_num)) (by norm_num) (by norm_num) n0
    have R67 : 0.672 ≤ R := by
      refine le_trans ?_ (RN 0.97 (by norm_num) N1)
      rw [le_div_iff₀ (by linarith)]; linarith
    have m52 : m ≤ 0.515 := by
      have a1 := M2 0.0618 w3 (by norm_num)
      linarith
    have MN964 : m ^ n ≤ 0.964 := by
      exact s07_pow m0.le (m52.trans (by norm_num)) (by norm_num) (by norm_num) n0
    obtain ⟨FD, ZK⟩ := row 0.964 0.986 (by norm_num) (by norm_num) MN964 (by linarith)
    have Zl := s07_Zlow n' Z0 (by linarith : 0.3 ≤ q) price
    have tail : ∀ l r c T6 T7 T6' T7' : ℝ, 0.37 ≤ l → r ≤ 0.43 → l < r → r - l ≤ 0.015 →
        0 < 0.986 - 3.007 * r + 1.898 / 0.964 * r ^ 2 → l ≤ q → q ≤ r → 0 ≤ c → c ≤ 0.021 →
        c * r ≤ 0.155 * ((0.964 - 2 * r) / (0.964 - r)) * (0.986 - 3.007 * r + 1.898 / 0.964 * r ^ 2) →
        exp (s07_Lg l 0.06) ≤ T6 → exp (s07_Lg l 0.07) ≤ T7 → exp (s07_Lg r 0.06) ≤ T6' →
        exp (s07_Lg r 0.07) ≤ T7' →
        3.65 * l ^ 2 * ((0.964 - 2 * l) / (0.964 - l)) * max (0.06 ^ 2 * (1 - c / 0.06) * T6)
          (0.07 ^ 2 * (1 - c / 0.07) * T7) ≤ 0.415 * (0.986 - 3.007 * l + 1.898 / 0.964 * l ^ 2) →
        3.65 * r ^ 2 * ((0.964 - 2 * r) / (0.964 - r)) * max (0.06 ^ 2 * (1 - c / 0.06) * T6')
          (0.07 ^ 2 * (1 - c / 0.07) * T7') ≤ 0.415 * (0.986 - 3.007 * r + 1.898 / 0.964 * r ^ 2) →
        Cn := by
      intro l r c T6 T7 T6' T7' l0 r1 lr wr Fr ql qr c0 c1 cr l6 l7 r6 r7 kl kr
      have Row := s07_row34 (n := n) (q := q) (Z := Z) (N := 0.964) (f := 0.986) (l := l) (r := r) (c := c)
        (F := 0.986 - 3.007 * q + 1.898 / 0.964 * q ^ 2) n0 n1 (by norm_num) (by norm_num) le_rfl (by norm_num)
        l0 r1 lr wr Fr ql qr c0 c1 cr rfl l6 l7 r6 r7 kl kr Z0 Zl (by norm_num)
      exact s07_use n0 n1 q0 q4.le P0 Z0 trivial Row (show 0 < _ from lt_of_lt_of_le Fr (by
        have := mul_nonneg (show 0 ≤ r - q by linarith)
          (show 0 ≤ 3.007 - 1.898 / 0.964 * (q + r) by norm_num; linarith)
        nlinarith only [this])) ZK (fun F0 test => fin _ F0 FD test)
    rcases le_or_gt q 0.40 with d | d
    · exact tail 0.39 0.40 0.01105 81 53 65 44 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        c2.le d (by norm_num) (by norm_num) (by norm_num) s07_e39_6 s07_e39_7 s07_e40_6 s07_e40_7
        (by rw [max_def]; split_ifs <;> norm_num) (by rw [max_def]; split_ifs <;> norm_num)
    rcases le_or_gt q 0.415 with e | e
    · exact tail 0.40 0.415 0.00702 65 44 45 33 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        d.le e (by norm_num) (by norm_num) (by norm_num) s07_e40_6 s07_e40_7 s07_e415_6 s07_e415_7
        (by rw [max_def]; split_ifs <;> norm_num) (by rw [max_def]; split_ifs <;> norm_num)
    · exact tail 0.415 0.43 0.00399 45 33 31.2 24 (by norm_num) le_rfl (by norm_num) (by norm_num) (by norm_num)
        e.le q4.le (by norm_num) (by norm_num) (by norm_num) s07_e415_6 s07_e415_7 s07_e43_6 s07_e43_7
        (by rw [max_def]; split_ifs <;> norm_num) (by rw [max_def]; split_ifs <;> norm_num)

set_option maxHeartbeats 400000 in
/-- UPPER-EDGE-93 §2: the sign on a visit below `p` after contact -/
theorem s07_small {a b : ℝ} {φ : ℝ → ℝ} (hb : 0 < b) (hab : b < a) (hs : a + b < 1) (h : 0.93 ≤ a) (h' : a ≤ 0.94)
    (p : Pr a b φ) (t1 t : ℝ) (v : Visit a b φ ((1 - a) / 1.23) t1 t) :
    let q := Qp a b (dens φ) t; let P := Pp a b (dens φ) t; let k := sl a (dens φ) t - sl b (dens φ) t
    let A := (1 - a ^ 2) * q / Gamma (2 - a); let B := (1 - b ^ 2) * P / Gamma (2 - b)
    let D := 1 - q * Kj a k - P * Kj b (-(a - b))
    0 < D ∧ 1.24 ^ 2 * A ^ 2 / D < 2 * ((a - b) * B + (1.24 - 1) * k * A) := by
  intro q P k A B D
  have V := v
  obtain ⟨tt, Pt1, gt1, Pv⟩ := v
  set n := 1 - a with hn
  have n0 : 0.06 ≤ n := by rw [hn]; linarith
  have n1 : n ≤ 0.07 := by rw [hn]; linarith
  have bn : b < n := by rw [hn]; linarith
  have b7 : b < 0.07 := by linarith
  have n' : 0 < n := by linarith
  have ea : a = 1 - n := by rw [hn]; ring
  have q4 : q < 0.43 := s07_q43 hb hab hs h h' p t1 t tt Pt1 gt1
  have Ad := adm hb hab hs p t
  have q0 : 0 < q := Ad.Q0
  have P0 : 0 < P := Ad.P0
  have Pp' : P ≤ n / 1.23 := Pv t ⟨tt, le_rfl⟩
  have Pu : P ≤ 0.057 := by
    refine Pp'.trans ?_
    rw [div_le_iff₀ (by norm_num)]; linarith
  have W : sl b (dens φ) t ≤ 1.29 * P := s07_w129 hb hab hs h h' p t
  set w := sl b (dens φ) t with hw
  set u := sl a (dens φ) t with hu
  have ek : k = u - w := rfl
  have w0 : 0 < w := Ad.w0
  have wu : w ≤ u := Ad.wu
  have u1 : u < 1 := Ad.u1
  have ws : w ≤ 0.074 := by linarith
  -- `w <= 1.083 P` for `q >= .35`
  have W2 : 0.35 ≤ q → w ≤ 1.083 * P := by
    intro q35
    have wP : w ≤ P * (u / q) ^ (b / a) := Ad.wP
    have ba : 0 ≤ b / a := div_nonneg hb.le (by linarith)
    have uq : u / q ≤ (0.35:ℝ)⁻¹ := by
      rw [div_le_iff₀ q0, inv_mul_eq_div, le_div_iff₀ (by norm_num)]
      linarith
    have pw : (u / q) ^ (b / a) ≤ 1.083 := by
      refine (rpow_le_rpow (div_nonneg (by linarith) q0.le) uq ba).trans ?_
      have ba7 : b / a ≤ 0.07528 := by rw [div_le_iff₀ (by linarith)]; linarith
      refine (rpow_le_rpow_of_exponent_le (by norm_num) ba7).trans ?_
      have l : log ((0.35:ℝ)⁻¹) ≤ 1.0499 := by
        refine s07_ug (x := -(3 / 7)) (k := 1) (N := 14) (by norm_num [abs_of_nonpos]) (by norm_num) ?_
        norm_num [Finset.sum_range_succ, abs_of_nonpos]
      rw [rpow_def_of_pos (by norm_num)]
      have : log ((0.35:ℝ)⁻¹) * 0.07528 ≤ 0.07904 := by linarith
      refine (exp_le_exp.2 this).trans ?_
      have := exp_bound' (x := 0.07904) (by norm_num) (by norm_num) (n := 3) (by norm_num)
      norm_num [Finset.sum_range_succ, Nat.factorial] at this ⊢; linarith
    have := mul_le_mul_of_nonneg_left pw P0.le
    linarith
  -- bounds for `M_1`
  have M := ps_M1_le hb hab hs p t
  have Mb := ps_Mb_le hb hab hs p t
  simp only at M
  rw [← hu, ← hw] at M
  rw [← hw] at Mb
  have l0 : 0 < 1 - w := by linarith
  have g0 : 0 < 1 - u := by linarith
  set R := (1 - u) / (1 - w) with hR
  have R0 : 0 ≤ R := div_nonneg g0.le l0.le
  have R1 : R ≤ 1 := by rw [hR, div_le_one l0]; linarith
  have gR : 1 - u = R * (1 - w) := by rw [hR, div_mul_cancel₀ _ l0.ne']
  set m := Mt (dens φ) 1 t with hm
  have m0 : 0 < m := Ad.M0
  have M2 : ∀ w0x : ℝ, w ≤ w0x → w0x ≤ 0.33 → m ≤ 1 + w0x - (1 - 3 * w0x) * R := by
    intro c hc c3
    have a1 : (P * Mt (dens φ) b t + 2 * w - 1) * R ≤ (3 * c - 1) * R :=
      mul_le_mul_of_nonneg_right (by linarith) R0
    linarith
  have RN : ∀ N : ℝ, 0.956 ≤ N → m ^ (1 - a) ≤ N → q / (N - q) ≤ R := by
    intro N N0 hN
    have Nq : 0 < N - q := by linarith
    rw [div_le_iff₀ Nq]
    have I1 : q * (2 - u - w) ≤ m ^ (1 - a) * (1 - u) := Ad.I1
    have a1 := I1.trans (mul_le_mul_of_nonneg_right hN g0.le)
    have a2 : q * (R + 1) * (1 - w) ≤ N * R * (1 - w) := by
      have e1 : q * (2 - u - w) = q * (R + 1) * (1 - w) := by
        rw [show 2 - u - w = (1 - u) + (1 - w) by ring, gR]; ring
      have e2 : N * (1 - u) = N * R * (1 - w) := by rw [gR]; ring
      linarith
    have := le_of_mul_le_mul_right a2 l0
    linarith
  have MN101 : m ^ (1 - a) ≤ 1.01 := by
    have a1 := M2 w le_rfl (by linarith)
    have a2 : m ≤ 1.074 := by
      have := mul_nonneg (show 0 ≤ 1 - 3 * w by linarith) R0
      linarith
    rw [← hn]
    refine (rpow_le_rpow m0.le a2 n'.le).trans ?_
    refine (rpow_le_rpow_of_exponent_le (by norm_num) n1).trans ?_
    rw [rpow_def_of_pos (by norm_num)]
    have l : log 1.074 ≤ 0.074 := by
      have := log_le_sub_one_of_pos (show (0:ℝ) < 1.074 by norm_num)
      linarith
    refine (exp_le_exp.2 (show log 1.074 * 0.07 ≤ 0.00518 by linarith)).trans ?_
    have := (abs_le.1 (abs_exp_sub_one_sub_id_le (x := 0.00518) (by norm_num [abs_of_nonneg]))).2
    norm_num at this ⊢; linarith
  -- the price
  have Pr := s07_price hb hab hs h h' p t1 t V q4.le
  obtain ⟨Z0, Zp⟩ := Pr
  rw [← hn] at Zp
  set Z := ps_Z a b (dens φ) t with hZ
  have kx : Z / P - 1.29 * P ≤ k := by
    have Ze : Z = P * (u - (1.35 + 0.60 * ps_Tq a q) * ps_Tq a q * w) := rfl
    have C1 := (s07_C (a := a) (by linarith) (by linarith)).1
    have T0 : 0 ≤ ps_Tq a q := div_nonneg q0.le (by linarith)
    have : Z ≤ P * u := by
      rw [Ze]
      refine mul_le_mul_of_nonneg_left ?_ P0.le
      have := mul_nonneg (mul_nonneg (show 0 ≤ 1.35 + 0.60 * ps_Tq a q by linarith) T0) w0.le
      linarith
    have : Z / P ≤ u := by rw [div_le_iff₀ P0]; linarith
    linarith
  have Ab := ps_AB (n := n) (b := b) (q := q) (P := P) n0 (by linarith) hb bn q0.le P0.le
  simp only at Ab
  rw [← ea] at Ab
  obtain ⟨Al, Au, _, _, Bl, _⟩ := Ab
  change 1.97 * n * q ≤ A at Al
  change A ≤ 2.01 * n * q at Au
  change (1 + 0.2 * b) * P ≤ B at Bl
  have A0 : 0 < A := lt_of_lt_of_le (mul_pos (mul_pos (by norm_num) n') q0) Al
  have dB : 0.87204 * P ≤ (a - b) * B := by
    have a1 : 0.86 + (n - b) ≤ a - b + 0 := by linarith
    have a2 : 0.87204 ≤ (a - b) * (1 + 0.2 * b) := by
      have e : (a - b) * (1 + 0.2 * b) - 0.87204
          = (0.07 - n) * (1.828 + 0.4 * n) + (n - b) * (0.8 + 0.6 * n - 0.2 * (n - b)) := by rw [ea]; ring
      have := mul_nonneg (show 0 ≤ 0.07 - n by linarith) (show 0 ≤ 1.828 + 0.4 * n by linarith)
      have := mul_nonneg (show 0 ≤ n - b by linarith) (show 0 ≤ 0.8 + 0.6 * n - 0.2 * (n - b) by linarith)
      linarith
    have := mul_le_mul_of_nonneg_left Bl (show 0 ≤ a - b by linarith)
    have := mul_le_mul_of_nonneg_right a2 P0.le
    linarith
  -- `Theta_0 <= q (2.058 + .949 z) + .245 P`
  have k0 : 0 ≤ k := by rw [ek]; linarith
  have k1 : k ≤ 1 := by rw [ek]; linarith
  have Kb : Kj b (-(a - b)) ≤ 0.245 := by
    have := ps_Kb_common (n := n) (b := b) hb bn (by linarith)
    rw [← ea] at this
    refine this.trans ?_
    have a1 := mul_nonneg (show 0 ≤ 0.07 - n by linarith) (show 0 ≤ 3.6 - 1.6 * (n + 0.07) by linarith)
    linarith
  have Ka : Kj a k ≤ 2.058 + 0.949 * (k / (2 - k)) := by
    have E := s07_Ka (n := n) (k := k) (E := 0.85) n0 n1 k0 (by linarith) (by
      have c := ps_Cmono k0 k1 (by norm_num : (1:ℝ) < 2)
      have e : (2 - 1) * ps_c 1 = 1.21 / 3 + 1 / 10 + 0.87 / 21 := by unfold ps_c; norm_num
      rw [e] at c
      linarith)
    rw [← ea] at E
    refine E.trans ?_
    have z0 : 0 ≤ k / (2 - k) := div_nonneg k0 (by linarith)
    have := mul_le_mul_of_nonneg_right (show 1 - 0.85 * n ≤ 0.949 by linarith) z0
    linarith
  -- the common step of the four rows
  have row : ∀ N f : ℝ, 0.956 ≤ N → N ≤ 1.02 → m ^ (1 - a) ≤ N → 0.245 * P ≤ 1 - f →
      f - 3.007 * q + 1.898 / N * q ^ 2 ≤ D ∧ Z / P ≤ (N - 2 * q) / (N - q) := by
    intro N f N0 N1 MN fP
    have U := s07_Zup hb hab hs h h' p t N q4.le N0 N1 MN
    obtain ⟨_, _, Zle, _, _, zle⟩ := U
    have Nq : 0 < N - q := by linarith
    have N' : 0 < N := by linarith
    constructor
    · have a1 : Kj a k ≤ 2.058 + 0.949 * (1 - 2 * q / N) := by
        have := mul_le_mul_of_nonneg_left (show k / (2 - k) ≤ 1 - 2 * q / N from zle) (show (0:ℝ) ≤ 0.949 by norm_num)
        linarith
      have a2 := mul_le_mul_of_nonneg_left a1 q0.le
      have a3 := mul_le_mul_of_nonneg_left Kb P0.le
      have e : q * (2.058 + 0.949 * (1 - 2 * q / N)) = 3.007 * q - 1.898 / N * q ^ 2 := by
        have := N'.ne'; field_simp <;> ring
      change _ ≤ 1 - q * Kj a k - P * Kj b (-(a - b))
      linarith
    · have e : (N - 2 * q) / (N - q) = 1 - q / (N - q) := by have := Nq.ne'; field_simp <;> ring
      rw [e, div_le_iff₀ P0, mul_comm]
      exact Zle
  have fin : ∀ F : ℝ, 0 < F → F ≤ D → 1.546 * (n * q) / F < 0.424 * P / (n * q) + 0.24 * (Z / P) →
      0 < D ∧ 1.24 ^ 2 * A ^ 2 / D < 2 * ((a - b) * B + (1.24 - 1) * k * A) := by
    intro F F0 FD test
    exact ⟨F0.trans_le FD, s07_final n0 n1 q0 q4.le P0 F0 FD A0 Au dB kx test⟩
  have price : n * log 0.416 - 0.744 + (0.07 - n) - n * log (max q 0.3 / 0.43) - log (1 - q / (2.2:ℝ) ^ n)
      ≤ n * log Z := Zp
  exact s07_rows4 n0 n1 q0 q4 P0 Z0 Pu price w0 ws W2 R0 m0 M2 RN MN101 row fin

end
end Smol1
