import Pos.S15z2

namespace Smol1
open Real

/-! FOUR-RISE: the rows. -/

/-- `ω P ≤ w` from the lower mass bound -/
lemma s15_wW {P w b c ω : ℝ} (P0 : 0 < P) (b0 : 0 < b) (b1 : b ≤ 0.13) (Pw : P * (2 * P) ^ (b / (1 - b)) ≤ w)
    (c0 : 0 < c) (cP : c ≤ 2 * P) (c1 : c ≤ 1) (om : ω ≤ c ^ (((3:ℕ):ℝ) / (20:ℕ))) : ω * P ≤ w := by
  have e : b / (1 - b) ≤ ((3:ℕ):ℝ) / (20:ℕ) := by
    push_cast
    rw [div_le_iff₀ (by linarith)]
    linarith
  have e0 : 0 ≤ b / (1 - b) := div_nonneg b0.le (by linarith)
  have h : ω ≤ (2 * P) ^ (b / (1 - b)) :=
    om.trans ((rpow_le_rpow_of_exponent_ge c0 c1 e).trans (rpow_le_rpow c0.le cP e0))
  rw [mul_comm]
  exact (mul_le_mul_of_nonneg_left h P0.le).trans Pw

/-- the tangent to `m ^ l` at `m₀` -/
lemma s15_tanL {m m0 l u : ℝ} (m00 : 0 < m0) (m0' : 0 ≤ m) (l0 : 0 ≤ l) (l1 : l ≤ 1) (h : m0 ^ l ≤ u) :
    m ^ l ≤ u * (1 + l * (m / m0 - 1)) := by
  have x0 : 0 ≤ m / m0 := div_nonneg m0' m00.le
  have B := rpow_one_add_le_one_add_mul_self (s := m / m0 - 1) (by linarith) (p := l) l0 l1
  rw [add_sub_cancel] at B
  have e : m ^ l = m0 ^ l * (m / m0) ^ l := by
    rw [← mul_rpow m00.le x0, mul_div_cancel₀ _ m00.ne']
  rw [e]
  exact mul_le_mul h B (rpow_nonneg x0 _) ((rpow_nonneg m00.le _).trans h)

/-- the correction with `z = a/N`, cleared of denominators -/
lemma s15_gF {a N V C R : ℝ} (N0 : 0 < N) (d : 0 < N - (N + a) / 2 * V)
    (h : C * (a + (N + a) / 2 * V) ≤ R * (N - (N + a) / 2 * V)) : C * s15_g (a / N) V ≤ R := by
  have e : s15_g (a / N) V = (a + (N + a) / 2 * V) / (N - (N + a) / 2 * V) := by
    unfold s15_g
    have e1 : (1 + a / N) / 2 * V = (N + a) / 2 * V / N := by
      have := N0.ne'
      field_simp
      try ring
    rw [e1, ← add_div, one_sub_div N0.ne', div_div_div_cancel_right₀ N0.ne']
  rw [e, mul_div_assoc', div_le_iff₀ d]
  exact h

/-- `g(z, v) ≤ z + y² v / (2 - y V)` for `1 + z ≤ y` -/
lemma s15_glin {z v y V B w : ℝ} (z0 : 0 ≤ z) (zy : 1 + z ≤ y) (v0 : 0 ≤ v) (vV : v ≤ V) (d : y * V < 2)
    (vw : v ≤ w) (hB : y ^ 2 ≤ B * (2 - y * V)) (B0 : 0 ≤ B) : s15_g z v ≤ z + B * w := by
  have y0 : 0 ≤ y := by linarith
  have m : (1 + z) * v ≤ y * V := mul_le_mul zy vV v0 y0
  have dp : 0 < 1 - (1 + z) / 2 * v := by linarith
  unfold s15_g
  rw [div_le_iff₀ dp]
  have s2 : (1 + z) ^ 2 ≤ y ^ 2 := pow_le_pow_left₀ (by linarith) zy 2
  have t : (1 + z) ^ 2 ≤ B * (2 - (1 + z) * v) :=
    (s2.trans hB).trans (mul_le_mul_of_nonneg_left (by linarith) B0)
  have t1 := mul_le_mul_of_nonneg_right t v0
  have t2 := mul_le_mul_of_nonneg_left vw (mul_nonneg B0 (show 0 ≤ 1 - (1 + z) / 2 * v by linarith))
  linarith

/-- the condition on `α`, with the `α` of BLOCK-SERIES -/
lemma s15_alpha {n b P q α c1 c2 : ℝ} (n0 : 0.10 ≤ n) (n1 : n ≤ 0.15) (b0 : 0 < b) (bn : b < n) (b1 : b ≤ 0.13)
    (b2 : 0.13 < n → b ≤ 0.118) (hα : (n ≤ 0.125 ∧ α = 0.385) ∨ (0.125 ≤ n ∧ α = 0.375))
    (c10 : 0 ≤ c1) (c20 : 0 ≤ c2) (q0 : 0 ≤ q) (P0 : 0 ≤ P) :
    (α + c1 * (n * q) + c2 * P) * P
      ≤ 2 * (1 - n - b) * ((1 + 0.22 * b) * P) / 4
        + c1 * (2 * (1 + 0.22 * b) * P * (n * q)) / 2
        + c2 * (4 * ((1 + 0.22 * b) * P) ^ 2) / 4 := by
  have nq0 : 0 ≤ n * q := mul_nonneg (by linarith) q0
  have slack : α ≤ 2 * (1 - n - b) * (1 + 0.22 * b) / 4 := by
    rcases hα with ⟨c, rfl⟩ | ⟨c, rfl⟩
    · have m := mul_le_mul_of_nonneg_right (show 0.875 - b ≤ 1 - n - b by linarith)
        (show 0 ≤ 1 + 0.22 * b by linarith)
      have bb : b ≤ 0.125 := by linarith
      have p := mul_nonneg b0.le (sub_nonneg.2 bb)
      linarith
    · rcases le_or_gt n 0.13 with d | d
      · have m := mul_le_mul_of_nonneg_right (show 0.87 - b ≤ 1 - n - b by linarith)
          (show 0 ≤ 1 + 0.22 * b by linarith)
        have p := mul_nonneg b0.le (sub_nonneg.2 b1)
        linarith
      · have m := mul_le_mul_of_nonneg_right (show 0.85 - b ≤ 1 - n - b by linarith)
          (show 0 ≤ 1 + 0.22 * b by linarith)
        have bb := b2 d
        have p := mul_nonneg b0.le (sub_nonneg.2 bb)
        linarith
  have t1 := mul_nonneg c10 nq0
  have t2 := mul_nonneg c20 P0
  have u1 := mul_le_mul_of_nonneg_left (show (1:ℝ) ≤ 1 + 0.22 * b by linarith) t1
  have u2 := mul_le_mul_of_nonneg_left (show (1:ℝ) ≤ (1 + 0.22 * b) ^ 2 by
    have := pow_le_pow_left₀ zero_le_one (show (1:ℝ) ≤ 1 + 0.22 * b by linarith) 2
    linarith) t2
  have main : α + c1 * (n * q) + c2 * P ≤ 2 * (1 - n - b) * (1 + 0.22 * b) / 4
      + c1 * (n * q) * (1 + 0.22 * b) + c2 * P * (1 + 0.22 * b) ^ 2 := by linarith
  refine (mul_le_mul_of_nonneg_right main P0).trans (le_of_eq ?_)
  ring

end Smol1
