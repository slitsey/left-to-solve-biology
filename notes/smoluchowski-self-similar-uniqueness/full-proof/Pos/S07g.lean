import Pos.S07f

/-! UPPER-EDGE-93-ENTRY, section 3: the price on a visit (PAPER.md 7334-7349). -/
namespace Smol1
open Real Set MeasureTheory

noncomputable section

lemma s07_price_end {n : ℝ} (n0 : 0.06 ≤ n) (n1 : n ≤ 0.07) :
    (1 + 0.72 * n) * (0.487 + 1.47 * (0.07 - n)) + 0.0722 * n + n * log (0.6278 / n) - log (1 - n) + (0.07 - n)
      ≤ 0.744 := by
  set f : ℝ → ℝ := fun x => (1 + 0.72 * x) * (0.487 + 1.47 * (0.07 - x)) + 0.0722 * x + x * (log 0.6278 - log x)
    - log (1 - x) + (0.07 - x) with hf
  have e : ∀ x : ℝ, 0 < x → (1 + 0.72 * x) * (0.487 + 1.47 * (0.07 - x)) + 0.0722 * x + x * log (0.6278 / x)
      - log (1 - x) + (0.07 - x) = f x := fun x x0 => by
    simp only [hf]; rw [log_div (by norm_num) x0.ne']
  rw [e n (by linarith)]
  have df : ∀ x : ℝ, 0 < x → x < 1 → HasDerivAt f
      (0.72 * (0.487 + 1.47 * (0.07 - x)) - 1.47 * (1 + 0.72 * x) + 0.0722 + (log 0.6278 - log x) - 1
        + 1 / (1 - x) - 1) x := by
    intro x x0 x1
    have h1 : HasDerivAt (fun x : ℝ => 1 + 0.72 * x) 0.72 x := by
      simpa using ((hasDerivAt_id x).const_mul 0.72).const_add 1
    have h2 : HasDerivAt (fun x : ℝ => 0.487 + 1.47 * (0.07 - x)) (-1.47) x := by
      simpa using (((hasDerivAt_id x).const_sub 0.07).const_mul 1.47).const_add 0.487
    have h3 : HasDerivAt (fun x : ℝ => 0.0722 * x) 0.0722 x := by
      simpa using (hasDerivAt_id x).const_mul 0.0722
    have h4 := (hasDerivAt_id x).mul ((hasDerivAt_log x0.ne').const_sub (log 0.6278))
    have h5 := ((hasDerivAt_id x).const_sub 1).log (show (1:ℝ) - x ≠ 0 by linarith)
    have h6 : HasDerivAt (fun x : ℝ => 0.07 - x) (-1) x := by simpa using (hasDerivAt_id x).const_sub 0.07
    have := ((((h1.mul h2).add h3).add h4).sub h5).add h6
    refine this.congr_deriv ?_
    have := x0.ne'
    have : (1:ℝ) - x ≠ 0 := by linarith
    simp only [id, Pi.sub_apply, Pi.mul_apply, Pi.add_apply]
    field_simp <;> ring
  have l6 : -0.47 ≤ log 0.6278 := by
    have e : (0.6278:ℝ) = (1 - (-0.2556)) * (1 / 2) := by norm_num
    rw [e, log_mul (by norm_num) (by norm_num), one_div, log_inv]
    have := (s07_log (x := -0.2556) (by norm_num [abs_of_nonpos]) 7).1
    have := log_two_lt_d9
    norm_num [Finset.sum_range_succ, abs_of_nonpos] at this ⊢; linarith
  have l6' : log 0.6278 ≤ -0.465 := by
    have e : (0.6278:ℝ) = (1 - (-0.2556)) * (1 / 2) := by norm_num
    rw [e, log_mul (by norm_num) (by norm_num), one_div, log_inv]
    have := (s07_log (x := -0.2556) (by norm_num [abs_of_nonpos]) 7).2
    have := log_two_gt_d9
    norm_num [Finset.sum_range_succ, abs_of_nonpos] at this ⊢; linarith
  have L := s07_logs
  have mono : MonotoneOn f (Icc n 0.07) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc _ _)
      (fun x hx => (df x (by linarith [hx.1]) (by linarith [hx.2])).continuousAt.continuousWithinAt)
      (fun x hx => by
        rw [interior_Icc] at hx
        exact (df x (by linarith [hx.1]) (by linarith [hx.2])).differentiableAt.differentiableWithinAt) fun x hx => ?_
    rw [interior_Icc] at hx
    have x0 : 0 < x := by linarith [hx.1]
    have x1 : x < 1 := by linarith [hx.2]
    rw [(df x x0 x1).deriv]
    have lx : log x ≤ log 0.07 := log_le_log x0 hx.2.le
    have : 1 ≤ 1 / (1 - x) := by rw [le_div_iff₀ (by linarith)]; linarith
    linarith [L.2.1, hx.1, hx.2]
  refine (mono ⟨le_rfl, n1⟩ ⟨n1, le_rfl⟩ n1).trans ?_
  simp only [hf]
  have e93 : (1:ℝ) - 0.07 = 0.93 := by norm_num
  rw [e93]
  have l93 : -0.072571 ≤ log 0.93 := by
    have e : (0.93:ℝ) = 1 - 0.07 := by norm_num
    rw [e]
    have := (s07_log (x := 0.07) (by norm_num [abs_of_nonneg]) 5).1
    norm_num [Finset.sum_range_succ, abs_of_nonneg] at this ⊢; linarith
  linarith [L.1]

/-- the bound of ENTRY (1) with its factor -/
def s07_Bd (a b q : ℝ) : ℝ :=
  (1 - a) * s07_lB a b - b * log (max q (s07_q0 a b) / s07_q0 a b)
    + log (((2.2:ℝ) ^ (1 - a) - s07_q0 a b) / ((2.2:ℝ) ^ (1 - a) - max q (s07_q0 a b)))

set_option maxHeartbeats 400000 in
/-- the price from the bound (1) -/
lemma s07_price_of {a b : ℝ} {φ : ℝ → ℝ} (hb : 0 < b) (hab : b < a) (hs : a + b < 1) (h : 0.93 ≤ a) (h' : a ≤ 0.94)
    (p : Pr a b φ) (t : ℝ) (q43 : Qp a b (dens φ) t ≤ 0.43) :
    (1 - a) * log 0.416 - 0.744 + (0.07 - (1 - a)) - (1 - a) * log (max (Qp a b (dens φ) t) 0.3 / 0.43)
        - log (1 - Qp a b (dens φ) t / (2.2:ℝ) ^ (1 - a))
      ≤ s07_Bd a b (Qp a b (dens φ) t) := by
  unfold s07_Bd
  set n := 1 - a with hn
  set C := (2.2:ℝ) ^ (1 - a) with hC
  set q := Qp a b (dens φ) t with hq
  set q0 := s07_q0 a b with hq0
  have n0 : 0.06 ≤ n := by rw [hn]; linarith
  have n1 : n ≤ 0.07 := by rw [hn]; linarith
  have bn : b < n := by rw [hn]; linarith
  have b7 : b < 0.07 := by linarith
  have n' : 0 < n := by linarith
  have C1 := (s07_C (a := a) n0 n1).1
  have C2 := (s07_C (a := a) n0 n1).2
  rw [← hC] at C1 C2
  have C0 : 0 < C := by linarith
  have ab : 0 < a + b := by linarith
  have a0 : 0 < a := hb.trans hab
  have Q0 : 0 < q := (adm hb hab hs p t).Q0
  have q00 : 0 < q0 := div_pos (mul_pos hb C0) ab
  have q0u : q0 ≤ 0.074 := by
    have q0n : q0 ≤ n * C := by
      rw [hq0, s07_q0, ← hC, div_le_iff₀ ab]
      have : b ≤ n * (a + b) := by
        have e : n * (a + b) - b = (1 - a - b) * a := by rw [hn]; ring
        have := mul_nonneg (show 0 ≤ 1 - a - b by linarith) a0.le
        linarith
      have := mul_le_mul_of_nonneg_right this C0.le
      linarith
    have := mul_le_mul n1 C2 C0.le (by norm_num)
    linarith
  set q' := max q 0.3 with hq'
  have q'3 : 0.3 ≤ q' := le_max_right _ _
  have q'0 : 0 < q' := by linarith
  set m := max q q0 with hm
  have mq' : m ≤ q' := max_le (le_max_left _ _) (by linarith)
  have m0 : 0 < m := lt_of_lt_of_le q00 (le_max_right _ _)
  have mu : m ≤ 0.43 := max_le q43 (by linarith)
  have Cm : 0 < C - m := by linarith
  have Cq : 0 < C - q := by linarith
  have Cq0 : 0 < C - q0 := by linarith
  -- the logarithms of the compensating factor
  have E : log (C - m) - log (C - q0) - log (1 - q / C) ≤ log (1 + b / a) := by
    have e1 : log (1 - q / C) = log (C - q) - log C := by
      rw [← log_div Cq.ne' C0.ne']; congr 1; field_simp <;> ring
    have e2 : log (1 + b / a) = log C - log (C - q0) := by
      rw [← log_div C0.ne' Cq0.ne']; congr 1
      have e : C - q0 = C * (a / (a + b)) := by
        rw [hq0, s07_q0, ← hC]; have := ab.ne'; field_simp <;> ring
      rw [e]; have := C0.ne'; have := a0.ne'; have := ab.ne'; field_simp <;> ring
    have qm : q ≤ m := le_max_left _ _
    have : log (C - m) ≤ log (C - q) := log_le_log Cm (by linarith)
    linarith
  -- increase in `b`, then `b = n`
  have main : s07_X a b + b * log (1.46 * q' * (a + b) / b) + log (1 + b / a) + (0.07 - n)
      ≤ 0.744 + n * log (q' / 0.43) := by
    set f : ℝ → ℝ := fun x => (1 + 0.72 * x) * (0.487 + 1.96 * (0.07 - x) - 0.49 * (0.07 - n)) + 0.0722 * x
      + x * (log (1.46 * q') + log (a + x) - log x) + (log (a + x) - log a) with hf
    have ef : ∀ x : ℝ, 0 < x → (1 + 0.72 * x) * (0.487 + 1.96 * (0.07 - x) - 0.49 * (0.07 - n)) + 0.0722 * x
        + x * log (1.46 * q' * (a + x) / x) + log (1 + x / a) = f x := by
      intro x x0
      have ax : 0 < a + x := by linarith
      have c0 : (0:ℝ) < 1.46 * q' := mul_pos (by norm_num) q'0
      have e1 : 1 + x / a = (a + x) / a := by have := a0.ne'; field_simp <;> ring
      simp only [hf]
      rw [log_div (mul_pos c0 ax).ne' x0.ne', log_mul c0.ne' ax.ne', e1, log_div ax.ne' a0.ne']
    have eX : s07_X a b + b * log (1.46 * q' * (a + b) / b) + log (1 + b / a) = f b := by
      rw [← ef b hb, s07_X, s07_M, ← hn]
    rw [eX]
    have df : ∀ x : ℝ, 0 < x → HasDerivAt f
        (0.72 * (0.487 + 1.96 * (0.07 - x) - 0.49 * (0.07 - n)) - 1.96 * (1 + 0.72 * x) + 0.0722
          + (log (1.46 * q') + log (a + x) - log x) + x * (1 / (a + x) - 1 / x) + 1 / (a + x)) x := by
      intro x x0
      have ax : 0 < a + x := by linarith
      have h1 : HasDerivAt (fun x : ℝ => 1 + 0.72 * x) 0.72 x := by
        simpa using ((hasDerivAt_id x).const_mul 0.72).const_add 1
      have h2 : HasDerivAt (fun x : ℝ => 0.487 + 1.96 * (0.07 - x) - 0.49 * (0.07 - n)) (-1.96) x := by
        simpa using ((((hasDerivAt_id x).const_sub 0.07).const_mul 1.96).const_add 0.487).sub_const (0.49 * (0.07 - n))
      have h3 : HasDerivAt (fun x : ℝ => 0.0722 * x) 0.0722 x := by
        simpa using (hasDerivAt_id x).const_mul 0.0722
      have h4 := ((hasDerivAt_id x).const_add a).log ax.ne'
      have h5 := (hasDerivAt_id x).mul ((h4.const_add (log (1.46 * q'))).sub (hasDerivAt_log x0.ne'))
      have := (((h1.mul h2).add h3).add h5).add (h4.sub_const (log a))
      refine this.congr_deriv ?_
      have := x0.ne'
      have := ax.ne'
      simp only [id, Pi.sub_apply, Pi.mul_apply, Pi.add_apply]
      field_simp <;> ring
    have mono : MonotoneOn f (Icc b n) := by
      refine monotoneOn_of_deriv_nonneg (convex_Icc _ _)
        (fun x hx => (df x (hb.trans_le hx.1)).continuousAt.continuousWithinAt)
        (fun x hx => by
          rw [interior_Icc] at hx
          exact (df x (hb.trans hx.1)).differentiableAt.differentiableWithinAt) fun x hx => ?_
      rw [interior_Icc] at hx
      have x0 : 0 < x := hb.trans hx.1
      have ax : 0 < a + x := by linarith
      rw [(df x x0).deriv]
      have l : 1.8 ≤ log (1.46 * q') + log (a + x) - log x := by
        have c0 : (0:ℝ) < 1.46 * q' := mul_pos (by norm_num) q'0
        rw [← log_mul c0.ne' ax.ne', ← log_div (mul_pos c0 ax).ne' x0.ne']
        have e : (1.8:ℝ) ≤ log 6.25 := by
          have e : (6.25:ℝ) = (1 - (-0.5625)) * 2 ^ 2 := by norm_num
          rw [e, log_mul (by norm_num) (by norm_num), log_pow]
          have := (s07_log (x := -0.5625) (by norm_num [abs_of_nonpos]) 14).1
          have := log_two_gt_d9
          norm_num [Finset.sum_range_succ, abs_of_nonpos] at this ⊢; linarith
        refine e.trans (log_le_log (by norm_num) ?_)
        rw [le_div_iff₀ x0]
        have x7 : x ≤ 0.07 := hx.2.le.trans n1
        have a1 : 14.28 * x ≤ a + x := by linarith
        have := mul_le_mul (show 0.438 ≤ 1.46 * q' by linarith) a1 (by linarith) c0.le
        linarith
      have e : x * (1 / (a + x) - 1 / x) + 1 / (a + x) = (x + 1) / (a + x) - 1 := by
        have := x0.ne'; have := ax.ne'; field_simp; ring
      have e1 : 1 ≤ (x + 1) / (a + x) := by rw [le_div_iff₀ ax]; linarith
      have x7 : x ≤ 0.07 := hx.2.le.trans n1
      linarith [hx.2]
    have fn := mono ⟨le_rfl, bn.le⟩ ⟨bn.le, le_rfl⟩ bn.le
    have an : a + n = 1 := by rw [hn]; ring
    have end' : f n + (0.07 - n) ≤ 0.744 + n * log (q' / 0.43) := by
      have E := s07_price_end n0 n1
      have c0 : (0:ℝ) < 1.46 * q' := mul_pos (by norm_num) q'0
      have ea : a = 1 - n := by linarith
      have e1 : n * (log (1.46 * q') - log n) = n * log (0.6278 / n) + n * log (q' / 0.43) := by
        rw [← mul_add, ← log_div c0.ne' n'.ne', ← log_mul (div_pos (by norm_num) n').ne' (div_pos q'0 (by norm_num)).ne']
        congr 2
        have := n'.ne'
        field_simp <;> ring
      simp only [hf]
      rw [an, log_one, add_zero, zero_sub, e1, ea]
      have e2 : 0.487 + 1.96 * (0.07 - n) - 0.49 * (0.07 - n) = 0.487 + 1.47 * (0.07 - n) := by ring
      rw [e2]
      linarith
    linarith
  -- assemble
  have Y : log 0.416 + log 1.28 + 0.003 ≤ log (s07_Y a b) := by
    have Yl : 0.5357 ≤ s07_Y a b := by
      have e : s07_Y a b = (1 + 1.43 * b) * (0.487 + 1.96 * (0.07 - b) - 0.49 * (0.07 - n)) := rfl
      have Mn : 0.487 ≤ 0.487 + 1.47 * (0.07 - n) := by linarith
      have Mu : 0.487 + 1.47 * (0.07 - n) ≤ 0.502 := by linarith
      have d : (1 + 1.43 * n) * (0.487 + 1.47 * (0.07 - n)) ≤ s07_Y a b := by
        have e2 : s07_Y a b - (1 + 1.43 * n) * (0.487 + 1.47 * (0.07 - n))
            = (n - b) * (1.96 * (1 + 1.43 * b) - 1.43 * (0.487 + 1.47 * (0.07 - n))) := by rw [e]; ring
        have := mul_nonneg (show 0 ≤ n - b by linarith)
          (show 0 ≤ 1.96 * (1 + 1.43 * b) - 1.43 * (0.487 + 1.47 * (0.07 - n)) by linarith)
        linarith
      refine le_trans ?_ d
      have := mul_nonneg (show 0 ≤ 0.07 - n by linarith) n'.le
      linarith
    have e3 : log (0.416 * 1.28 * exp 0.003) = log 0.416 + log 1.28 + 0.003 := by
      rw [log_mul (by norm_num) (exp_pos _).ne', log_mul (by norm_num) (by norm_num), log_exp]
    rw [← e3]
    refine log_le_log (mul_pos (by norm_num) (exp_pos _)) (le_trans ?_ Yl)
    have h3 := (abs_le.1 (abs_exp_sub_one_sub_id_le (x := 0.003) (by norm_num [abs_of_nonneg]))).2
    norm_num at h3 ⊢; linarith
  have Lb : b * log (1.46 * C) + b * log (m / q0) ≤ b * log (1.46 * q' * (a + b) / b) := by
    rw [← mul_add]
    refine mul_le_mul_of_nonneg_left ?_ hb.le
    have c1 : (0:ℝ) < 1.46 * C := mul_pos (by norm_num) C0
    rw [← log_mul c1.ne' (div_pos m0 q00).ne']
    refine log_le_log (mul_pos c1 (div_pos m0 q00)) ?_
    have e : 1.46 * C * (m / q0) = 1.46 * m * (a + b) / b := by
      rw [hq0, s07_q0, ← hC]
      have := C0.ne'; have := hb.ne'; have := ab.ne'
      field_simp <;> ring
    rw [e]
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith) ab.le) hb.le
  have elB : n * s07_lB a b = n * log (s07_Y a b) - n * log 1.28 - 0.003 * n - (s07_X a b + b * log (1.46 * C)) := by
    rw [s07_lB, ← hn, ← hC]
    have := n'.ne'
    field_simp <;> ring
  rw [log_div Cq0.ne' Cm.ne', elB]
  have := mul_le_mul_of_nonneg_left Y n'.le
  linarith

/-- UPPER-EDGE-93-ENTRY (3) -/
theorem s07_price {a b : ℝ} {φ : ℝ → ℝ} (hb : 0 < b) (hab : b < a) (hs : a + b < 1) (h : 0.93 ≤ a) (h' : a ≤ 0.94)
    (p : Pr a b φ) (t1 t : ℝ) (v : Visit a b φ ((1 - a) / 1.23) t1 t) (q43 : Qp a b (dens φ) t ≤ 0.43) :
    0 < ps_Z a b (dens φ) t ∧
    (1 - a) * log 0.416 - 0.744 + (0.07 - (1 - a)) - (1 - a) * log (max (Qp a b (dens φ) t) 0.3 / 0.43)
        - log (1 - Qp a b (dens φ) t / (2.2:ℝ) ^ (1 - a))
      ≤ (1 - a) * log (ps_Z a b (dens φ) t) := by
  obtain ⟨Z0, T⟩ := s07_transfer hb hab hs h h' p t1 t v
  exact ⟨Z0, (s07_price_of hb hab hs h h' p t q43).trans T⟩

end
end Smol1
