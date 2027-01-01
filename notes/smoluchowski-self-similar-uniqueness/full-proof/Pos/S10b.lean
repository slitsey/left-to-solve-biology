import Pos.S10b3
import Pos.S10b4
import Pos.S10b5
import Pos.S10e
/-! S10, EXCURSION-ENTRY (PAPER.md 6791-6990). The height bound of EXCURSION-TURN is in S10c.lean. -/
open MeasureTheory Set Filter Topology Real Bio.smoluchowski_self_similar_uniqueness
namespace Smol1
noncomputable section

/-- `U(n,q)` of EXCURSION-ENTRY (1), with the gain (5) from `.18` on -/
def s10_U (n q : ℝ) : ℝ :=
  0.429 * exp (-((0.784 + 1.66*(n-0.085) + n * log (max 0.24 q / 0.430) + log (1 - q/(2.2:ℝ)^n)) / n)) *
    (if 0.18 ≤ q then exp (0.23*(q-0.18) + 0.60*(q-0.18)^2) else 1)

/-- `E` of NEXT-GROWTH exceeds `.23` at `.18`, with derivative above `1.20` -/
lemma s10_E {x : ℝ} (x0 : 0.18 ≤ x) (x1 : x ≤ 0.5) : 0.23 + 1.2*(x-0.18) ≤ ps_E x := by
  obtain ⟨e, he⟩ : ∃ e : ℝ, e = 0.18 := ⟨_, rfl⟩
  have i := hasDerivAt_id e
  have p1 : (1 - 0.89*e) ≠ 0 := by rw [he]; norm_num
  have p2 : (2 - 2.67*e) ≠ 0 := by rw [he]; norm_num
  have p3 : (1.126 - e)^2 ≠ 0 := by rw [he]; norm_num
  have p4 : 2.2 * (1 - 0.89*e) / (2 - 2.67*e) ≠ 0 := by rw [he]; norm_num
  have den := (i.const_mul 2.67).const_sub 2
  have A := (((i.const_mul 0.89).const_sub 1).const_mul 2.2).div den p2
  have G := (hasDerivAt_const e (1.126:ℝ)).div ((i.const_sub 1.126).pow 2) p3
  have Hh := (A.log p4).sub ((hasDerivAt_const e (0.006:ℝ)).div den p2)
  have D := G.mul Hh
  have D' : ∃ d, HasDerivAt ps_E d e ∧ 1.2 ≤ d := by
    refine ⟨_, D, ?_⟩
    simp only [id_eq, Pi.div_apply, Pi.sub_apply, Pi.pow_apply]
    have h1 := (s10_log (y := 2.2 * (1 - 0.89*0.18) / (2 - 2.67*0.18)) (by norm_num)).1
    rw [he]
    norm_num at h1 ⊢
    linarith only [h1]
  have E0 : 0.23 ≤ ps_E e := by
    have h1 := (s10_log (y := 2.2 * (1 - 0.89*0.18) / (2 - 2.67*0.18)) (by norm_num)).1
    rw [he]
    unfold ps_E
    norm_num at h1 ⊢
    linarith only [h1]
  obtain ⟨d, hd, d12⟩ := D'
  rcases eq_or_lt_of_le x0 with h | h
  · rw [← h, ← he]; linarith only [E0]
  have s := ps_E_convex.le_slope_of_hasDerivAt (x := e) (y := x) (by rw [he]; constructor <;> norm_num) ⟨x0, x1⟩
    (by rw [he]; exact h) hd
  rw [slope_def_field, le_div_iff₀ (by rw [he]; linarith)] at s
  have := mul_le_mul_of_nonneg_right d12 (show 0 ≤ x - e by rw [he]; linarith)
  rw [he] at s this E0
  linarith only [s, this, E0]

/-- the tangent estimate behind the gain (5) -/
lemma s10_G {q : ℝ} (q0 : 0.18 ≤ q) (q1 : q ≤ 0.44) : 0.23*(q-0.18) + 0.60*(q-0.18)^2 ≤ ps_G q := by
  have sub : uIcc (0.18:ℝ) q ⊆ Ioo 0 0.6 := by
    rw [uIcc_of_le q0]
    intro x hx
    exact ⟨by linarith only [hx.1], by linarith only [hx.2, q1]⟩
  have iE : IntervalIntegrable ps_E volume 0.18 q := (ps_E_cont.mono sub).intervalIntegrable
  have iL : IntervalIntegrable (fun x : ℝ => 0.23 + 1.2*(x-0.18)) volume 0.18 q :=
    Continuous.intervalIntegrable (by fun_prop) _ _
  have m := intervalIntegral.integral_mono_on q0 iL iE fun x hx => s10_E hx.1 (by linarith only [hx.2, q1])
  have e : ∫ x in (0.18:ℝ)..q, (0.23 + 1.2*(x-0.18)) = 0.23*(q-0.18) + 0.60*(q-0.18)^2 := by
    have d : ∀ x ∈ uIcc (0.18:ℝ) q, HasDerivAt (fun y : ℝ => 0.23*(y-0.18) + 0.60*(y-0.18)^2) (0.23 + 1.2*(x-0.18)) x := by
      intro x _
      have i := (hasDerivAt_id x).sub_const 0.18
      refine ((i.const_mul 0.23).add ((i.pow 2).const_mul 0.60)).congr_deriv ?_
      simp only [id_eq]; push_cast; ring
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt d iL]
    ring
  rw [e] at m
  exact m

/-- the final comparison: (3) with the extra factor dominates `U` without the gain, by (4) -/
lemma s10_final_cmp {a b q : ℝ} (hb : 0 < b) (hab : b < a) (hs : a + b < 1) (ha : 0.90 ≤ a) (ha' : a ≤ 0.93)
    (q0 : 0 < q) (q4 : q ≤ 0.44) :
    let n := 1 - a
    let C := (2.2:ℝ)^(1-a)
    let c := b * C / (a+b)
    0.429 * exp (-((0.784 + 1.66*(n-0.085) + n * log (max 0.24 q / 0.430) + log (1 - q/C)) / n))
      ≤ s10_Z3 n b * exp (-(b * log (max c q / c) + log ((1 - max c q / C) / (1 - c / C))) / n) := by
  intro n C c
  have n0 : 0.07 ≤ n := by simp only [n]; linarith
  have n1 : n ≤ 0.10 := by simp only [n]; linarith
  have bn : b < n := by simp only [n]; linarith
  have n00 : 0 < n := by linarith
  have a0 : 0 < a := by linarith
  have ab : 0 < a + b := by linarith
  obtain ⟨C1, C2⟩ := s10_C2 n0 n1
  have eC : (2.2:ℝ)^n = C := rfl
  rw [eC] at C1 C2
  have C0 : 0 < C := by linarith
  obtain ⟨bc, c9, _⟩ := s10_q0 hb hs ha ha'
  have ec : b * (2.2:ℝ)^(1-a) / (a+b) = c := rfl
  rw [ec] at bc c9
  have c0 : 0 < c := by linarith
  obtain ⟨q', hq'⟩ : ∃ q', q' = max 0.24 q := ⟨_, rfl⟩
  obtain ⟨qp, hqp⟩ : ∃ qp, qp = max c q := ⟨_, rfl⟩
  rw [← hq', ← hqp]
  have q'0 : 0.24 ≤ q' := by rw [hq']; exact le_max_left _ _
  have q'4 : q' ≤ 0.44 := by rw [hq']; exact max_le (by norm_num) q4
  have qp0 : 0 < qp := by rw [hqp]; exact lt_max_of_lt_left c0
  have qq : q ≤ qp := by rw [hqp]; exact le_max_right _ _
  have qpq : qp ≤ q' := by
    rw [hqp, hq']
    exact max_le (c9.trans (le_trans (by norm_num) (le_max_left _ _))) (le_max_right _ _)
  have cC : c / C = b/(a+b) := by simp only [c]; rw [div_right_comm, mul_div_cancel_right₀ _ C0.ne']
  have e1 : 1 - c/C = a/(a+b) := by
    rw [cC, eq_div_iff ab.ne', sub_mul, one_mul, div_mul_cancel₀ _ ab.ne']; ring
  have l1 : 0 < 1 - qp/C := by
    rw [sub_pos, div_lt_one C0]; linarith
  have l2 : 0 < 1 - q/C := by
    have := div_le_div_of_nonneg_right qq C0.le
    linarith
  have four := s10_four (q := q) n0 n1 hb bn q4
  simp only at four
  have eM : 0.479 + 1.89*(0.10-b) - 1.14*(0.10-n) = s10_M n b := rfl
  rw [eM, ← hq'] at four
  have eab : (1-n)+b = a+b := by simp only [n]; ring
  have en : (1:ℝ)-n = a := by simp only [n]; ring
  rw [eab, en] at four
  have eX : (1+b) * s10_M n b - 0.17*b = s10_X n b := rfl
  have eY : (1+0.36*b) * s10_M n b = s10_Y n b := rfl
  rw [eX, eY] at four
  have Y0 := (s10_XY n0 n1 hb bn).2.2.2
  have l3 : log (1 - c/C) = -log (1 + b/a) := by
    rw [e1, ← log_inv]; congr 1; rw [one_add_div a0.ne', inv_div]
  have l4 : log ((1 - qp/C)/(1 - c/C)) = log (1 - qp/C) + log (1 + b/a) := by
    rw [log_div l1.ne' (by rw [e1]; exact (div_pos a0 ab).ne'), l3]; ring
  have l5 : log (1 - qp/C) ≤ log (1 - q/C) := by
    refine log_le_log l1 ?_
    have := div_le_div_of_nonneg_right qq C0.le
    linarith
  have l6 : log (1.56 * C) + log (qp/c) ≤ log (1.56*(a+b)*q'/b) := by
    rw [← log_mul (mul_pos (by norm_num) C0).ne' (div_pos qp0 c0).ne']
    refine log_le_log (mul_pos (mul_pos (by norm_num) C0) (div_pos qp0 c0)) ?_
    have e : 1.56 * C * (qp/c) = 1.56*(a+b)*qp/b := by
      have := C0.ne'; have := hb.ne'; have := ab.ne'
      simp only [c]; field_simp <;> ring
    rw [e]
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left qpq (by linarith only [ab])) hb.le
  have l7 : log 0.429 + 0.012 ≤ log 0.496 - log 1.14 := by
    have h := one_sub_inv_le_log_of_pos (show (0:ℝ) < 0.496/1.14/0.429 by norm_num)
    rw [log_div (show (0.496/1.14:ℝ) ≠ 0 by norm_num) (show (0.429:ℝ) ≠ 0 by norm_num),
      log_div (show (0.496:ℝ) ≠ 0 by norm_num) (show (1.14:ℝ) ≠ 0 by norm_num)] at h
    norm_num at h ⊢
    linarith only [h]
  have l8 : log (s10_Y n b / 0.496) = log (s10_Y n b) - log 0.496 := log_div Y0.ne' (by norm_num)
  have eZ : s10_Z3 n b = exp (log (s10_Y n b) - log 1.14 + (-0.012 - (s10_X n b + b * log (1.56 * C)) / n)) := by
    unfold s10_Z3
    rw [exp_add (log (s10_Y n b) - log 1.14), exp_sub (log (s10_Y n b)), exp_log Y0, exp_log (by norm_num : (0:ℝ) < 1.14), eC]
  have e9 : (0.429:ℝ) = exp (log 0.429) := (exp_log (by norm_num)).symm
  rw [eZ]
  conv_lhs => lhs; rw [e9]
  rw [← exp_add, ← exp_add, exp_le_exp, l4]
  rw [l8] at four
  refine le_of_mul_le_mul_left ?_ n00
  have e2 : n * (log 0.429 + -((0.784 + 1.66*(n-0.085) + n * log (q' / 0.430) + log (1 - q/C)) / n))
      = n * log 0.429 - (0.784 + 1.66*(n-0.085) + n * log (q' / 0.430) + log (1 - q/C)) := by
    have := n00.ne'; field_simp <;> ring
  have e3 : n * (log (s10_Y n b) - log 1.14 + (-0.012 - (s10_X n b + b * log (1.56 * C)) / n)
        + -(b * log (qp / c) + (log (1 - qp/C) + log (1 + b/a))) / n)
      = n * (log (s10_Y n b) - log 1.14 - 0.012) - (s10_X n b + b * log (1.56 * C))
        - (b * log (qp / c) + (log (1 - qp/C) + log (1 + b/a))) := by
    have := n00.ne'; field_simp <;> ring
  rw [e2, e3]
  have m1 := mul_le_mul_of_nonneg_left l6 hb.le
  have m2 := mul_le_mul_of_nonneg_left l7 n00.le
  linarith only [four, l5, m1, m2]

set_option maxHeartbeats 400000 in
/-- EXCURSION-ENTRY (1) and (5) -/
theorem s10_entry {a b : ℝ} {φ : ℝ → ℝ} (hb : 0 < b) (hab : b < a) (hs : a + b < 1) (p : Pr a b φ)
    (ha : 0.90 ≤ a) (ha' : a ≤ 0.93) {t₁ t : ℝ} (V : Visit a b φ ((1-a)/1.30) t₁ t) (q44 : Qp a b (dens φ) t ≤ 0.44) :
    s10_U (1-a) (Qp a b (dens φ) t) ≤ ps_Z a b (dens φ) t := by
  have n0 : 0.07 ≤ 1-a := by linarith
  have n1 : 1-a ≤ 0.10 := by linarith
  have bn : b < 1-a := by linarith
  have n00 : 0 < 1-a := by linarith
  obtain ⟨C1, C2⟩ := s10_C2 n0 n1
  obtain ⟨bc, c9, _⟩ := s10_q0 hb hs ha ha'
  have bar := s10_bar hb hab hs p ha ha' V (s10_fall hb hab hs p ha ha' t₁ V.2.1)
  simp only at bar
  obtain ⟨q1, Zp, bound⟩ := bar
  obtain ⟨t1t, _, _, hP⟩ := V
  obtain ⟨c, hc⟩ : ∃ c, c = b * (2.2:ℝ)^(1-a) / (a+b) := ⟨_, rfl⟩
  rw [← hc] at q1 bound bc c9
  have c0 : 0 < c := by linarith
  have tI : t ∈ Icc t₁ t := right_mem_Icc.2 t1t
  have q0t : 0 < Qp a b (dens φ) t := (adm hb hab hs p t).Q0
  have Z3 : 0 < s10_Z3 (1-a) b := by
    have Y0 := (s10_XY n0 n1 hb bn).2.2.2
    exact mul_pos (div_pos Y0 (by norm_num)) (exp_pos _)
  have cmp := s10_final_cmp (q := Qp a b (dens φ) t) hb hab hs ha ha' q0t q44
  simp only at cmp
  rw [← hc] at cmp
  unfold s10_U
  split_ifs with h
  swap
  · rw [mul_one]
    exact cmp.trans (bound t tI)
  -- the rise from `.18`
  have cq : Continuous (Qp a b (dens φ)) := continuous_iff_continuousAt.2 fun x => (PQ_deriv hb hab hs p x).2.1.continuousAt
  obtain ⟨τ, τI, τq, _⟩ := ps_first (f := Qp a b (dens φ)) (M := 0.18) cq t1t (by linarith) h
  have τt : τ ≤ t := τI.2
  have mono := s10_up hb hab hs p ha ha' hP τI.1 (show b * (2.2:ℝ)^(1-a) / (a+b) ≤ Qp a b (dens φ) τ by
    rw [← hc, τq]; linarith)
  have q18 : ∀ x ∈ Icc τ t, 0.18 ≤ Qp a b (dens φ) x := fun x hx => by
    rw [← τq]; exact mono (left_mem_Icc.2 τt) hx hx.1
  have sub : ∀ x ∈ Icc τ t, x ∈ Icc t₁ t := fun x hx => ⟨τI.1.trans hx.1, hx.2⟩
  have D := fun x (hx : x ∈ Icc τ t) => (s10_growth hb hab hs p x ha ha' (hP x (sub x hx)) (q18 x hx) (Zp x (sub x hx))).2
  have m : MonotoneOn (fun y => (1-a) * log (ps_Z a b (dens φ) y) + b * log (Qp a b (dens φ) y)
      + log (1 - Qp a b (dens φ) y / (2.2:ℝ)^(1-a)) - (1-a) * ps_G (Qp a b (dens φ) y)) (Icc τ t) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc _ _) ?_ ?_ ?_
    · intro x hx
      obtain ⟨d, hd, _⟩ := D x hx
      exact hd.continuousAt.continuousWithinAt
    · intro x hx
      obtain ⟨d, hd, _⟩ := D x (interior_subset hx)
      exact hd.differentiableAt.differentiableWithinAt
    · intro x hx
      obtain ⟨d, hd, d0⟩ := D x (interior_subset hx)
      rw [hd.deriv]; exact d0
  have k := m (left_mem_Icc.2 τt) (right_mem_Icc.2 τt) τt
  simp only [τq] at k
  have G0 : ps_G 0.18 = 0 := intervalIntegral.integral_same
  rw [G0, mul_zero, sub_zero] at k
  have G := s10_G h q44
  have bτ := bound τ (sub τ (left_mem_Icc.2 τt))
  rw [τq, max_eq_right (show c ≤ 0.18 by linarith)] at bτ
  have C0 : (0:ℝ) < (2.2:ℝ)^(1-a) := by linarith
  have qC : ∀ x : ℝ, x ≤ 0.5 → 0 < 1 - x / (2.2:ℝ)^(1-a) := fun x hx => by
    have : x / (2.2:ℝ)^(1-a) < 1 := by rw [div_lt_one C0]; linarith
    linarith
  have c1C := qC c (by linarith)
  have q1C := qC (Qp a b (dens φ) t) (by linarith)
  have q2C := qC 0.18 (by norm_num)
  have cq' : c ≤ Qp a b (dens φ) t := by linarith
  rw [max_eq_right cq'] at cmp
  have Zt := Zp t tI
  have Zτ := Zp τ (sub τ (left_mem_Icc.2 τt))
  have lτ := log_le_log (mul_pos Z3 (exp_pos _)) bτ
  rw [log_mul Z3.ne' (exp_pos _).ne', log_exp, log_div (show (0.18:ℝ) ≠ 0 by norm_num) c0.ne',
    log_div q2C.ne' c1C.ne'] at lτ
  have m1 := mul_le_mul_of_nonneg_left lτ n00.le
  have e : ∀ x y : ℝ, (1-a) * (x + -y/(1-a)) = (1-a)*x - y := fun x y => by
    have := n00.ne'; field_simp <;> ring
  rw [e] at m1
  have fin : s10_Z3 (1-a) b * exp (-(b * log (Qp a b (dens φ) t / c)
      + log ((1 - Qp a b (dens φ) t / (2.2:ℝ)^(1-a)) / (1 - c / (2.2:ℝ)^(1-a)))) / (1-a))
      * exp (ps_G (Qp a b (dens φ) t)) ≤ ps_Z a b (dens φ) t := by
    rw [← log_le_log_iff (mul_pos (mul_pos Z3 (exp_pos _)) (exp_pos _)) Zt,
      log_mul (mul_pos Z3 (exp_pos _)).ne' (exp_pos _).ne', log_mul Z3.ne' (exp_pos _).ne', log_exp, log_exp,
      log_div q0t.ne' c0.ne', log_div q1C.ne' c1C.ne']
    refine le_of_mul_le_mul_left ?_ n00
    rw [mul_add, e]
    linarith only [k, m1]
  refine le_trans (mul_le_mul cmp (exp_le_exp.2 G) (exp_pos _).le (mul_pos Z3 (exp_pos _)).le) fin

end
end Smol1
