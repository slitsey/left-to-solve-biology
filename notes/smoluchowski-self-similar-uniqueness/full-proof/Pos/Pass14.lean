import Pos.Pass12
import Pos.Pass10

namespace Smol1
open Real MeasureTheory Set

/-- FE (1): `F' = F (n - J)` with `F = q(1-w)`, `J = P M_b (1+R)`. -/
theorem ps_dF {a b : ℝ} {φ : ℝ → ℝ} (hb : 0 < b) (hab : b < a) (hs : a + b < 1) (p : Pr a b φ) (t : ℝ) :
    HasDerivAt (fun x => Qp a b (dens φ) x * (1 - sl b (dens φ) x))
      (Qp a b (dens φ) t * (1 - sl b (dens φ) t) * (1 - a - Pp a b (dens φ) t * Mt (dens φ) b t
        * (1 + (1 - sl a (dens φ) t) / (1 - sl b (dens φ) t)))) t := by
  have H := adm hb hab hs p t
  have l0 : (1 - sl b (dens φ) t) ≠ 0 := (sub_pos.2 (lt_of_le_of_lt H.wu H.u1)).ne'
  obtain ⟨_, dq, dw⟩ := PQ_deriv hb hab hs p t
  refine (dq.mul (dw.const_sub 1)).congr_deriv ?_
  generalize sl b (dens φ) t = w at l0 ⊢
  field_simp; ring

/-- FE: `w ≥ P - b/(2 e m)`, `m = 1-b`. -/
theorem ps_wlow {a b : ℝ} {φ : ℝ → ℝ} (hb : 0 < b) (hab : b < a) (hs : a + b < 1) (p : Pr a b φ) (t : ℝ) :
    Pp a b (dens φ) t - b / (2 * exp 1 * (1 - b)) ≤ sl b (dens φ) t := by
  have P := p.wp
  have m : ∀ q, 1 ≤ q → q ≤ 3 → HasMom (dens φ) q := fun q => ad_mom hb hab hs P
  have a0 : 0 < a := hb.trans hab
  have b1 : b < 1 := by linarith
  have s0 := exp_pos t
  obtain ⟨A0, B0, _, eP, _, _, ew, _⟩ := ps_base hb hab hs p t
  set s := exp t with hs'
  set ν := dens φ with hν
  have i0 : HasMom ν (1 + 0) := m _ (by norm_num) (by norm_num)
  have ib := m (1 + b) (by linarith) (by linarith)
  have E0 := Ej_int P.pos s0 i0
  have Eb := Ej_int P.pos s0 ib
  have T := Tr_int P.pos s0 ib
  have eEb : Ej ν b s = sl b ν t * Tr ν b s := by
    rw [Eb.2, ew, sl, ← hs']; field_simp; ring
  set c := b / (2 * exp 1 * (1 - b)) with hc
  have c0 : 0 ≤ c := div_nonneg hb.le (mul_nonneg (by positivity) (by linarith))
  have pt : ∀ v : ℝ, 0 < v → ed v * (1 - v ^ b) ≤ c * (k0 v * v ^ b) := by
    intro v v0
    have vb : 0 < v ^ b := rpow_pos_of_pos v0 _
    have k00 : 0 < k0 v := k0_pos v0
    have rhs : 0 ≤ c * (k0 v * v ^ b) := mul_nonneg c0 (mul_nonneg k00.le vb.le)
    rcases le_total 1 v with h | h
    · refine le_trans (mul_nonpos_of_nonneg_of_nonpos (ed_pos v0).le ?_) rhs
      have := one_le_rpow h hb.le; linarith
    have lv : 0 ≤ -log v := neg_nonneg.2 (log_nonpos v0.le h)
    have h1 : 1 - v ^ b ≤ b * (-log v) := by
      have := add_one_le_exp (log v * b)
      rw [← rpow_def_of_pos v0] at this; linarith
    have h2 : ed v ≤ v * k0 v / 2 := by
      have := ad_third v0
      have := mul_nonneg (show 0 ≤ v / 3 by positivity) (ed_pos v0).le
      linarith
    have h3 : (1 - b) * (-log v) * v ^ (1 - b) ≤ 1 / exp 1 := by
      have y0 : 0 < v ^ (-(1 - b)) := rpow_pos_of_pos v0 _
      have h := log_le_sub_one_of_pos (div_pos y0 (exp_pos 1))
      rw [log_div y0.ne' (exp_pos 1).ne', log_exp, log_rpow v0] at h
      have h' := mul_le_mul_of_nonneg_right (show (1 - b) * (-log v) ≤ v ^ (-(1 - b)) / exp 1 by linarith)
        (rpow_nonneg v0.le (1 - b))
      refine h'.trans_eq ?_
      rw [div_mul_eq_mul_div, ← rpow_add v0, neg_add_cancel, rpow_zero]
    have ev : v = v ^ (1 - b) * v ^ b := by rw [← rpow_add v0, sub_add_cancel, rpow_one]
    have m1 : 0 < 1 - b := by linarith
    have h4 : -log v * v ^ (1 - b) ≤ 1 / (exp 1 * (1 - b)) := by
      rw [le_div_iff₀ (mul_pos (exp_pos 1) m1)]
      have := mul_le_mul_of_nonneg_right h3 (exp_pos 1).le
      rw [one_div_mul_cancel (exp_pos 1).ne'] at this
      linarith
    calc ed v * (1 - v ^ b) ≤ v * k0 v / 2 * (b * (-log v)) := by
          refine mul_le_mul h2 h1 ?_ (by positivity)
          have := rpow_le_one v0.le h hb.le; linarith
      _ = (b / 2) * k0 v * v ^ b * (-log v * v ^ (1 - b)) := by
          conv_lhs => rw [show v * k0 v / 2 * (b * -log v) = (b / 2) * k0 v * v * (-log v) by ring]
          conv_lhs => arg 1; arg 2; rw [ev]
          ring
      _ ≤ (b / 2) * k0 v * v ^ b * (1 / (exp 1 * (1 - b))) :=
          mul_le_mul_of_nonneg_left h4 (mul_nonneg (mul_nonneg (by linarith) k00.le) vb.le)
      _ = c * (k0 v * v ^ b) := by rw [hc, mul_assoc 2]; generalize exp 1 * (1 - b) = D; ring
  have int : ∫ x, (ed (s * x) * x ^ (0:ℝ) - s ^ b * (ed (s * x) * x ^ b)) ∂ν
      ≤ ∫ x, c * s ^ b * (k0 (s * x) * x ^ b) ∂ν := by
    refine integral_mono_ae (E0.1.sub (Eb.1.const_mul _)) (T.const_mul _) (P.pos.mono fun x hx => ?_)
    have h := pt (s * x) (mul_pos s0 hx)
    rw [mul_rpow s0.le hx.le] at h
    simp only [rpow_zero, mul_one]
    exact le_trans (le_of_eq (by ring)) (h.trans_eq (by ring))
  rw [integral_sub E0.1 (Eb.1.const_mul _), integral_const_mul, integral_const_mul] at int
  change Ej ν 0 s - s ^ b * Ej ν b s ≤ c * s ^ b * Tr ν b s at int
  rw [ps_Ej0 hb hab hs P s0, eEb] at int
  have sb : 0 < s ^ b := rpow_pos_of_pos s0 _
  have h : Tr ν a s ≤ (c + sl b ν t) * s ^ b := by
    refine le_of_mul_le_mul_right ?_ B0
    linarith
  rw [eP, sub_le_iff_le_add', div_le_iff₀ sb]; exact h

/-- the height `q` does not increase where `P ≥ z = n (2n)^{-b}`. -/
theorem ps_qdec {a b : ℝ} {φ : ℝ → ℝ} (hb : 0 < b) (hab : b < a) (hs : a + b < 1) (p : Pr a b φ) (t : ℝ)
    (h : 1 - a ≤ sl b (dens φ) t) : ∃ d, HasDerivAt (Qp a b (dens φ)) d t ∧ d ≤ 0 := by
  have H := adm hb hab hs p t
  exact ⟨_, (PQ_deriv hb hab hs p t).2.1, mul_nonpos_of_nonneg_of_nonpos H.Q0.le (by linarith)⟩

end Smol1
