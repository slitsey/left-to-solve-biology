import Pos.BothScalar
import Pos.C4a
import Pos.C80a
import Pos.C80b
/-! Inputs of PAPER.md 3921-3957, used in C6 and C7: `.82 ≤ a ≤ .85`, `0 < b ≤ .13`. -/
open MeasureTheory Set Filter Topology Real Bio.smoluchowski_self_similar_uniqueness
namespace Smol1
noncomputable section

/-- `q ≤ .4204` and the slope estimate (W) with it -/
theorem c67_q {a b P q u w M : ℝ} (pt : Pt a b P q u w M) (al : 0.82 ≤ a) (au : a ≤ 0.85) :
    q ≤ 0.4204 ∧ q ≤ 0.4204 * (w / (1 - a)) ^ (1 - a) * exp (1 - a - w) := by
  exact (q_table pt).2.2.2.2 al au

/-- (1), the ceilings for `M` -/
theorem c67_M {a b P q u w M : ℝ} (pt : Pt a b P q u w M) (al : 0.82 ≤ a) (au : a ≤ 0.85) (b0 : 0 < b)
    (bu : b ≤ 0.13) : M ≤ 3.4 ∧ M ^ (1 - a) ≤ 1.28 ∧ M ^ b < 1.32 ∧ max 1 M ^ b < 1.32 := by
  have q4 := (c67_q pt al au).1
  have h := M_34 pt.adm b0 (by linarith only [au, bu]) (by linarith only [al]) au (by linarith only [q4])
  have m1 : max 1 M ^ b < 1.32 := by
    have h1 : max 1 M ^ b ≤ 3.4 ^ b :=
      rpow_le_rpow (le_trans zero_le_one (le_max_left _ _)) (max_le (by norm_num) h.1) b0.le
    have h2 : (3.4:ℝ) ^ b ≤ 3.4 ^ (0.13 : ℝ) := rpow_le_rpow_of_exponent_le (by norm_num) bu
    have h3 : (3.4:ℝ) ^ (0.13 : ℝ) ≤ 1.3 :=
      c80_rpow_ub 13 100 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    exact lt_of_le_of_lt (h1.trans (h2.trans h3)) (by norm_num)
  exact ⟨h.1, h.2.1, lt_of_le_of_lt (rpow_le_rpow pt.adm.M0.le (le_max_right _ _) b0.le) m1, m1⟩

/-- (1), the two inequalities from the moment identities (`R = (1-u)/(1-w)`) -/
theorem c67_T {a b P q u w M : ℝ} (pt : Pt a b P q u w M) (al : 0.82 ≤ a) (au : a ≤ 0.85) (b0 : 0 < b)
    (bu : b ≤ 0.13) :
    M ≤ 1 + P * max 1 M ^ b + (1 - u) / (1 - w) * (1 + P * max 1 M ^ b - 2 * (1 - w)) ∧
    (1 - u) / (1 - w) ≤ 1 ∧ 0 < M ^ (1 - a) - q ∧ q / (M ^ (1 - a) - q) ≤ (1 - u) / (1 - w) := by
  have A := pt.adm
  have w1 : 0 < 1 - w := by linarith only [A.wu, A.u1]
  have g0 : 0 < 1 - u := by linarith only [A.u1]
  have g := R_ge A
  have pos : 0 < M ^ (1 - a) - q := pos_of_mul_pos_left (lt_of_lt_of_le (mul_pos A.Q0 w1) g) g0.le
  refine ⟨A.M3.trans_eq (by ring), ?_, pos, ?_⟩
  · rw [div_le_one w1]; linarith only [A.wu]
  · rw [div_le_div_iff₀ pos w1]; linarith only [g]

/-- (1), the ratio `P/w` -/
theorem c67_Pw {a b P q u w M : ℝ} (pt : Pt a b P q u w M) (al : 0.82 ≤ a) (au : a ≤ 0.85) (b0 : 0 < b)
    (bu : b ≤ 0.13) : (q / u) ^ (b / a) ≤ P / w ∧ P / w ≤ (2 * w) ^ (-b) := by
  have A := pt.adm
  have a0 : 0 < a := by linarith only [al]
  have b1 : 0 < 1 - b := by linarith only [bu]
  have w0 := A.w0
  have u0 : 0 < u := w0.trans_le A.wu
  have q0 := A.Q0
  have P0 := A.P0
  constructor
  · rw [le_div_iff₀ w0]
    have x : (q / u) ^ (b / a) * (u / q) ^ (b / a) = 1 := by
      rw [← mul_rpow (div_nonneg q0.le u0.le) (div_nonneg u0.le q0.le),
        show q / u * (u / q) = 1 by field_simp, one_rpow]
    have := mul_le_mul_of_nonneg_left A.wP (rpow_nonneg (div_nonneg q0.le u0.le) (b / a))
    exact this.trans_eq (by rw [mul_left_comm, x, mul_one])
  · have h : (2 * P) ^ (1 / (1 - b)) ≤ 2 * w := by
      have e : 1 / (1 - b) = 1 + b / (1 - b) := by field_simp; ring
      rw [e, rpow_add (by linarith only [P0]), rpow_one]
      linarith only [A.Pw]
    have h2 : 2 * P ≤ (2 * w) ^ (1 - b) := by
      have := rpow_le_rpow (rpow_nonneg (by linarith only [P0]) _) h b1.le
      rwa [← rpow_mul (by linarith only [P0]), one_div_mul_cancel b1.ne', rpow_one] at this
    rw [div_le_iff₀ w0, rpow_neg (by linarith only [w0]), ← div_eq_inv_mul, le_div_iff₀ (rpow_pos_of_pos (by linarith only [w0]) _)]
    have e : (2 * w) ^ (1 - b) * (2 * w) ^ b = 2 * w := by
      rw [← rpow_add (by linarith only [w0]), sub_add_cancel, rpow_one]
    have := mul_le_mul_of_nonneg_right h2 (rpow_nonneg (show 0 ≤ 2 * w by linarith only [w0]) b)
    linarith only [this, e]

/-- (2) -/
theorem c67_a {a : ℝ} (al : 0.82 ≤ a) (au : a ≤ 0.85) :
    1.096 + 0.80 * (0.85 - a) ≤ Aa a ∧ 1 - (1 / a - a) ≤ 0.674 - 2.38 * (0.85 - a) ∧
    Hs a 0 / a ≤ 1.262 + 1.50 * (0.85 - a) ∧ Hs a 0.50 / a ≤ 1.154 + 1.50 * (0.85 - a) := by
  have a0 : 0 < a := by linarith only [al]
  refine ⟨Aa_line (by linarith only [al]) au, ?_, (Ha0_table (by linarith only [al]) au).2.2.2.2 (by linarith only [al]),
    (Ha_half (by linarith only [al])).2 al au⟩
  have i : (0.674 - 2.38 * (0.85 - a)) - (1 - (1 / a - a)) = (a * (2.38 * a - 2.349 - a - 0) + 1) / a := by
    field_simp; ring
  have : 0 ≤ (a * (2.38 * a - 2.349 - a - 0) + 1) / a := by
    refine div_nonneg ?_ a0.le
    nlinarith only [al, au, mul_nonneg (sub_nonneg.2 al) (sub_nonneg.2 au)]
  linarith only [i, this]

/-- (W) lowered to `.15` -/
theorem c67_q15 {a b P q u w M : ℝ} (pt : Pt a b P q u w M) (al : 0.82 ≤ a) (au : a ≤ 0.85) (hw : w ≤ 0.15) :
    q ≤ 0.4204 * (w / 0.15) ^ (0.15 : ℝ) * exp (0.15 - w) := by
  have w0 := pt.adm.w0
  have h := (c67_q pt al au).2
  have W := W_mono (w := w) (m := 0.15) (n := 1 - a) w0 hw (by linarith only [au])
  have := mul_le_mul_of_nonneg_left W (show (0:ℝ) ≤ 0.4204 by norm_num)
  rw [← mul_assoc, ← mul_assoc] at this
  exact h.trans this

/-- a line above the height bound `q ≤ .4204 (w/.15)^.15 e^{.15-w}` -/
lemma c67_line {q w w0 c ex V : ℝ} (w00 : 0 < w0) (w01 : w0 ≤ 0.15) (hw : 0 < w) (hq : q ≤ 0.4204)
    (hW : w ≤ 0.15 → q ≤ 0.4204 * (w / 0.15) ^ (0.15 : ℝ) * exp (0.15 - w))
    (hc : (w0 / 0.15) ^ (0.15 : ℝ) ≤ c) (hex : exp (0.15 - w0) ≤ ex) (hV : 0.4204 * c * ex ≤ V) (V0 : 0 ≤ V)
    (top : 0.4204 ≤ V * (1 + (0.15 / w0 - 1) * (0.15 - w0))) : q ≤ V * (1 + (0.15 / w0 - 1) * (w - w0)) := by
  rcases le_or_gt w 0.15 with h | h
  · have T := c4_tang (α := 0.15) w00 w01 (by norm_num) hw
    refine (hW h).trans ?_
    have a0 : 0 ≤ (w0 / 0.15) ^ (0.15 : ℝ) := rpow_nonneg (div_nonneg w00.le (by norm_num)) _
    have a1 : 0 ≤ (w / w0) ^ (0.15 : ℝ) := rpow_nonneg (div_pos hw w00).le _
    have e : 0.4204 * (w / 0.15) ^ (0.15 : ℝ) * exp (0.15 - w)
        = (0.4204 * (w0 / 0.15) ^ (0.15 : ℝ) * exp (0.15 - w0)) * ((w / w0) ^ (0.15 : ℝ) * exp (w0 - w)) := by
      have m : (w / 0.15) ^ (0.15 : ℝ) = (w0 / 0.15) ^ (0.15 : ℝ) * (w / w0) ^ (0.15 : ℝ) := by
        rw [← mul_rpow (div_nonneg w00.le (by norm_num)) (div_pos hw w00).le]
        congr 1; field_simp
      have n : exp (0.15 - w) = exp (0.15 - w0) * exp (w0 - w) := by rw [← exp_add]; congr 1; ring
      rw [m, n]; ring
    rw [e]
    have k : 0.4204 * (w0 / 0.15) ^ (0.15 : ℝ) * exp (0.15 - w0) ≤ V := by
      refine le_trans ?_ hV
      exact mul_le_mul (mul_le_mul_of_nonneg_left hc (by norm_num)) hex (exp_pos _).le
        (mul_nonneg (by norm_num) (a0.trans hc))
    exact mul_le_mul k T (mul_nonneg a1 (exp_pos _).le) V0
  · refine hq.trans (top.trans (mul_le_mul_of_nonneg_left ?_ V0))
    have s : 0 ≤ 0.15 / w0 - 1 := by
      rw [sub_nonneg, le_div_iff₀ w00]; linarith only [w01]
    have := mul_le_mul_of_nonneg_left (show 0.15 - w0 ≤ w - w0 by linarith only [h]) s
    linarith only [this]

/-- (3) -/
theorem c67_three {a b P q u w M : ℝ} (pt : Pt a b P q u w M) (al : 0.82 ≤ a) (au : a ≤ 0.85) :
    q ≤ 0.390 * (0.895 + 7 * w / 3) ∧ q ≤ 0.404 * (0.915 + 17 * w / 13) ∧ q ≤ 0.411 * (0.93 + 0.875 * w) := by
  have w0 := pt.adm.w0
  have qu := (c67_q pt al au).1
  have hW := c67_q15 pt al au
  have l1 := c67_line (w0 := 0.045) (c := 0.83478) (ex := 1.11072) (V := 0.390) (by norm_num) (by norm_num) w0 qu hW
    (c80_rpow_ub 3 20 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num))
    (c4_exp (by norm_num) (by norm_num) (by norm_num [Finset.sum_range_succ, Nat.factorial]))
    (by norm_num) (by norm_num) (by norm_num)
  have l2 := c67_line (w0 := 0.065) (c := 0.88213) (ex := 1.08872) (V := 0.404) (by norm_num) (by norm_num) w0 qu hW
    (c80_rpow_ub 3 20 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num))
    (c4_exp (by norm_num) (by norm_num) (by norm_num [Finset.sum_range_succ, Nat.factorial]))
    (by norm_num) (by norm_num) (by norm_num)
  have l3 := c67_line (w0 := 0.08) (c := 0.91002) (ex := 1.07251) (V := 0.411) (by norm_num) (by norm_num) w0 qu hW
    (c80_rpow_ub 3 20 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num))
    (c4_exp (by norm_num) (by norm_num) (by norm_num [Finset.sum_range_succ, Nat.factorial]))
    (by norm_num) (by norm_num) (by norm_num)
  norm_num at l1 l2 l3
  refine ⟨?_, ?_, ?_⟩
  · norm_num; linarith only [l1]
  · norm_num; linarith only [l2]
  · norm_num; linarith only [l3]

end
end Smol1
