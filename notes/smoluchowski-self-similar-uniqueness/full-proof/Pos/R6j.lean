import Pos.R6i
import Pos.r15_Num
import Pos.Adm

/-! The lower bounds for `τ = P/Q` and `(1-u)τ` of `R6`, from the chord estimate. -/

open Real

namespace Smol1

/-- the chord constant dominates `1.14 (1+2x) κ q` -/
lemma r6_T0 {a b q x κ : ℝ} (ha : 0.6 ≤ a) (ha' : a ≤ 2 / 3) (h2 : 2 * a - 1 ≤ b) (hab : b < a) (hs : a + b < 1)
    (q0 : 0 < q) (q1 : q ≤ 0.46) (hx : x = max (0.5 - (a - b) / a) 0)
    (hκ : κ = 1 ∨ (q ≤ 0.32 ∧ κ = 1 + 1.08 * x)) :
    1.14 * (1 + 2 * x) * κ * q ≤ (1 - a) / ((1 - b) * Gamma (2 - (a - b))) * (1 + (a - b)) *
      (2 - a) ^ (-((a - b) / (1 - a))) * (1 / 0.46 * q) ^ ((a - b) / (1 - a)) := by
  obtain ⟨hb, hb', d0, d1, dn, x1, _, xε⟩ := r6_geo ha ha' h2 hab hs
  rw [← hx] at x1 xε
  have x0 : 0 ≤ x := by rw [hx]; exact le_max_right _ _
  have a0 : (0:ℝ) < a := by linarith
  have n0 : 0 < 1 - a := by linarith
  have m0 : 0 < 1 - b := by linarith
  obtain ⟨e, he⟩ : ∃ e, e = (a - b) / (1 - a) := ⟨_, rfl⟩
  rw [← he]
  have e0 : 0 ≤ e := by rw [he]; exact div_nonneg (by linarith) n0.le
  have e1 : e ≤ 1 := by rw [he, div_le_one n0]; exact dn
  have G0 : 0 < Gamma (2 - (a - b)) := Gamma_pos_of_pos (by linarith)
  have G : 1.049 ≤ (Gamma (2 - (a - b)))⁻¹ := by
    have h := r1_G_hi (a := a - b) (by linarith) (by linarith)
    have h' := inv_anti₀ G0 h
    rw [exp_neg, inv_inv] at h'
    refine le_trans ?_ h'
    have := quadratic_le_exp_of_nonneg (x := 0.24 * (a - b)) (by linarith)
    have s : (0.048:ℝ) ^ 2 ≤ (0.24 * (a - b)) ^ 2 := pow_le_pow_left₀ (by norm_num) (by linarith) 2
    linarith
  have B : 1 ≤ (1 + (a - b)) * (2 - a) ^ (-e) := by
    have h := rpow_one_add_le_one_add_mul_self (s := 1 - a) (p := e) (by linarith) e0 e1
    rw [show 1 + (1 - a) = 2 - a by ring, show e * (1 - a) = a - b by rw [he, div_mul_cancel₀ _ n0.ne']] at h
    have p : 0 < (2 - a) ^ e := rpow_pos_of_pos (by linarith) _
    rw [rpow_neg (by linarith), ← div_eq_mul_inv, le_div_iff₀ p, one_mul]
    exact h
  have N : (1 + 2 * x) / 2 ≤ (1 - a) / (1 - b) := by
    rw [le_div_iff₀ m0]
    have z : (a - b) / a * a = a - b := div_mul_cancel₀ _ a0.ne'
    rcases le_total (0.5 - (a - b) / a) 0 with h | h
    · rw [hx, max_eq_right h]; linarith
    · rw [hx, max_eq_left h]
      have : 0 ≤ (a - b) / a * (1 - b - a) := mul_nonneg (div_nonneg (by linarith) a0.le) (by linarith)
      nlinarith only [this, z]
  have y0 : 0 < 1 / 0.46 * q := mul_pos (by norm_num) q0
  have y1 : 1 / 0.46 * q ≤ 1 := by linarith
  have Y : κ * (1 / 0.46 * q) ≤ (1 / 0.46 * q) ^ e := by
    have s : (1 / 0.46 * q) ^ e = (1 / 0.46 * q) * (1 / 0.46 * q) ^ (-(1 - e)) := by
      conv_rhs => arg 1; rw [← rpow_one (1 / 0.46 * q)]
      rw [← rpow_add y0]; congr 1; ring
    rw [s, mul_comm κ]
    refine mul_le_mul_of_nonneg_left ?_ y0.le
    rcases hκ with h | ⟨q2, h⟩
    · rw [h]; exact one_le_rpow_of_pos_of_le_one_of_nonpos y0 y1 (by linarith)
    have e3 : 3 * x ≤ 1 - e := by
      rcases le_total (0.5 - (a - b) / a) 0 with hh | hh
      · rw [hx, max_eq_right hh]; linarith
      have xe : x = 0.5 - (a - b) / a := by rw [hx, max_eq_left hh]
      have d : a - b = (0.5 - x) * a := by rw [xe]; field_simp; ring
      have : e ≤ 1 - 3 * x := by
        rw [he, div_le_iff₀ n0, d]
        have m1 : (0.5 - x) * a ≤ (0.5 - x) * (2 / 3 - 0.4 * x) :=
          mul_le_mul_of_nonneg_left (by linarith) (by linarith)
        have m2 : (1 - 3 * x) * (1 / 3 + 0.4 * x) ≤ (1 - 3 * x) * (1 - a) :=
          mul_le_mul_of_nonneg_left (by linarith) (by linarith)
        nlinarith only [m1, m2, mul_nonneg x0 (sub_nonneg.2 x1)]
      linarith
    have y2 : 1 / 0.46 * q ≤ exp (-0.36) := by
      have E := exp_bound' (x := 0.36) (by norm_num) (by norm_num) (n := 5) (by norm_num)
      have E' : exp 0.36 ≤ 1.4375 := E.trans (by norm_num [Finset.sum_range_succ, Nat.factorial])
      have : (1.4375:ℝ)⁻¹ ≤ exp (-0.36) := by rw [exp_neg]; exact inv_anti₀ (exp_pos _) E'
      refine le_trans ?_ this
      linarith
    have := rpow_le_rpow_of_nonpos y0 y2 (show -(1 - e) ≤ 0 by linarith)
    refine le_trans ?_ this
    rw [← exp_mul, h]
    refine le_trans ?_ (add_one_le_exp _)
    nlinarith only [e3]
  have κ0 : 0 ≤ κ := by rcases hκ with h | ⟨_, h⟩ <;> rw [h] <;> linarith
  have e2 : (1 - a) / ((1 - b) * Gamma (2 - (a - b))) * (1 + (a - b)) * (2 - a) ^ (-e) * (1 / 0.46 * q) ^ e
      = (1 - a) / (1 - b) * (Gamma (2 - (a - b)))⁻¹ * ((1 + (a - b)) * (2 - a) ^ (-e)) * (1 / 0.46 * q) ^ e := by
    rw [div_mul_eq_div_div, div_eq_mul_inv _ (Gamma _)]; ring
  rw [e2]
  have x2 : 0 ≤ (1 + 2 * x) / 2 := by linarith
  have P1 := mul_le_mul N G (by norm_num) (div_nonneg n0.le m0.le)
  have P2 := mul_le_mul P1 B zero_le_one (mul_nonneg (div_nonneg n0.le m0.le) (inv_nonneg.2 G0.le))
  have P3 := mul_le_mul P2 Y (mul_nonneg κ0 y0.le)
    (mul_nonneg (mul_nonneg (div_nonneg n0.le m0.le) (inv_nonneg.2 G0.le)) (zero_le_one.trans B))
  refine le_trans ?_ P3
  have : 0 ≤ (1 + 2 * x) * κ * q := mul_nonneg (mul_nonneg (by linarith) κ0) q0.le
  nlinarith only [this]

/-- the two `τ` bounds at a point of a profile -/
lemma r6_tau {a b x κ : ℝ} {φ : ℝ → ℝ} (ha : 0.6 ≤ a) (ha' : a ≤ 2 / 3) (h2 : 2 * a - 1 ≤ b) (hb : 0 < b)
    (hab : b < a) (hs : a + b < 1) (p : Pr a b φ) (t : ℝ) (hx : x = max (0.5 - (a - b) / a) 0)
    (hκ : κ = 1 ∨ (Qp a b (dens φ) t ≤ 0.32 ∧ κ = 1 + 1.08 * x)) :
    1.14 * (1 + 2 * x) * κ * Qp a b (dens φ) t ≤ Pp a b (dens φ) t / Qp a b (dens φ) t ∧
    1.14 * (1 + 2 * x) * κ * Qp a b (dens φ) t * (1 - sl b (dens φ) t) ^ 2
      ≤ (1 - sl a (dens φ) t) * (Pp a b (dens φ) t / Qp a b (dens φ) t) := by
  have A := adm hb hab hs p t
  have Q46 : ∀ s, Qp a b (dens φ) s ≤ 1 / (1 / 0.46) := fun s =>
    (r6_Q46 hb hab hs p s ha ha').trans (by norm_num)
  have C := chord (L := 1 / 0.46) hb hab hs p (by norm_num) Q46 t
  have T := r6_T0 ha ha' h2 hab hs A.Q0 (r6_Q46 hb hab hs p t ha ha') hx hκ
  refine ⟨T.trans C.1, le_trans ?_ C.2⟩
  obtain ⟨_, _, _, _, dn, _⟩ := r6_geo ha ha' h2 hab hs
  have w0 := A.w0
  have w1 : sl b (dens φ) t < 1 := lt_of_le_of_lt A.wu A.u1
  have n0 : 0 < 1 - a := by linarith
  have k : (1 - b) / (1 - a) ≤ 2 := by rw [div_le_iff₀ n0]; linarith
  have m := rpow_le_rpow_of_exponent_ge (sub_pos.2 w1) (by linarith : 1 - sl b (dens φ) t ≤ 1) k
  rw [rpow_two] at m
  have x0 : 0 ≤ x := by rw [hx]; exact le_max_right _ _
  have κ0 : 0 ≤ κ := by rcases hκ with h | ⟨_, h⟩ <;> rw [h] <;> linarith
  have z : 0 ≤ 1.14 * (1 + 2 * x) * κ * Qp a b (dens φ) t :=
    mul_nonneg (mul_nonneg (by linarith) κ0) A.Q0.le
  exact mul_le_mul T m (sq_nonneg _) (z.trans T)

end Smol1
