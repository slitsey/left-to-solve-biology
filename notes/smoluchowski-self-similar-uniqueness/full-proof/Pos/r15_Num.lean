import Pos.Gam
/-! Bounds for `exp`, `log`, rational powers and `Gamma (2 - a)`. -/
open Set Real
namespace Smol1
noncomputable section

lemma r1_exp_lo {c r : ℝ} (n : ℕ) (hc : c = n + r) (r0 : 0 ≤ r) :
    2.7182818283 ^ n * (∑ i ∈ Finset.range 8, r ^ i / (Nat.factorial i)) ≤ exp c := by
  rw [hc, exp_add, ← mul_one (n:ℝ), exp_nat_mul]
  exact mul_le_mul (pow_le_pow_left₀ (by norm_num) exp_one_gt_d9.le n) (sum_le_exp_of_nonneg r0 8)
    (Finset.sum_nonneg fun i _ => by positivity) (by positivity)
lemma r1_exp_hi {c r : ℝ} (n : ℕ) (hc : c = n + r) (r0 : 0 ≤ r) (r1 : r ≤ 1) :
    exp c ≤ 2.7182818286 ^ n * (∑ i ∈ Finset.range 8, r ^ i / (Nat.factorial i) + r ^ 8 * 9 / (40320 * 8)) := by
  rw [hc, exp_add, ← mul_one (n:ℝ), exp_nat_mul]
  refine mul_le_mul (pow_le_pow_left₀ (exp_pos _).le exp_one_lt_d9.le n) ?_ (exp_pos _).le (by positivity)
  refine (exp_bound' r0 r1 (n := 8) (by norm_num)).trans_eq ?_
  norm_num [Nat.factorial]
/-- `-c ≤ log y` -/
lemma r1_log_ge {y c r : ℝ} (y0 : 0 < y) (n : ℕ) (hc : c = n + r) (r0 : 0 ≤ r)
    (h : 1 ≤ y * (2.7182818283 ^ n * (∑ i ∈ Finset.range 8, r ^ i / (Nat.factorial i)))) : -c ≤ log y := by
  rw [le_log_iff_exp_le y0, exp_neg, inv_le_iff_one_le_mul₀ (exp_pos _)]
  exact h.trans (mul_le_mul_of_nonneg_left (r1_exp_lo n hc r0) y0.le)
/-- `log y ≤ -c` -/
lemma r1_log_le {y c r : ℝ} (y0 : 0 < y) (n : ℕ) (hc : c = n + r) (r0 : 0 ≤ r) (r1 : r ≤ 1)
    (h : y * (2.7182818286 ^ n * (∑ i ∈ Finset.range 8, r ^ i / (Nat.factorial i) + r ^ 8 * 9 / (40320 * 8))) ≤ 1) :
    log y ≤ -c := by
  rw [log_le_iff_le_exp y0, exp_neg, ← one_div, le_div_iff₀ (exp_pos _)]
  exact (mul_le_mul_of_nonneg_left (r1_exp_hi n hc r0 r1) y0.le).trans h

lemma r15_Gamma_ge {x : ℝ} (h : 3/2 ≤ x) : 0.886 ≤ Gamma x := by
  have k := le_lG_diff (x := 3/2) (d := x - 3/2) (by norm_num) (by linarith) 20 (by norm_num)
  rw [add_sub_cancel, show (3/2:ℝ) + ((20:ℕ):ℝ) - 1 = 20.5 by norm_num] at k
  have l : (3.015:ℝ) ≤ log 20.5 := by
    rw [le_log_iff_exp_le (by norm_num), show (3.015:ℝ) = (3:ℕ) * 1 + 0.015 by norm_num, exp_add, exp_nat_mul]
    have b : exp 0.015 ≤ 1.01512 := by
      refine (exp_bound' (x := 0.015) (by norm_num) (by norm_num) (n := 3) (by norm_num)).trans ?_
      norm_num [Finset.sum_range_succ, Nat.factorial]
    exact (mul_le_mul (pow_le_pow_left₀ (exp_pos 1).le exp_one_lt_d9.le 3) b (exp_pos _).le (by norm_num)).trans (by norm_num)
  have s : ∑ i ∈ Finset.range 20, (x - 3/2) / (3/2 + (i:ℝ)) ≤ (x - 3/2) * 3.0085 := by
    rw [show ∑ i ∈ Finset.range 20, (x - 3/2) / (3/2 + (i:ℝ)) = (x - 3/2) * ∑ i ∈ Finset.range 20, 1 / (3/2 + (i:ℝ)) by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by ring]
    refine mul_le_mul_of_nonneg_left ?_ (by linarith)
    norm_num [Finset.sum_range_succ]
  have m : log (Gamma (3/2)) ≤ log (Gamma x) := by
    change lG (3/2) ≤ lG x
    linarith [mul_le_mul_of_nonneg_left l (show (0:ℝ) ≤ x - 3/2 by linarith)]
  have := (log_le_log_iff (Gamma_pos_of_pos (by norm_num)) (Gamma_pos_of_pos (by linarith))).1 m
  linarith [Gamma32.1]

lemma r1_G_hi {a : ℝ} (a0 : 0 ≤ a) (a1 : a ≤ 1 / 2) : Gamma (2 - a) ≤ exp (-(0.24 * a)) := by
  have g : 0 < Gamma (2 - a) := Gamma_pos_of_pos (by linarith)
  have h := lG_conv.2 (show (2:ℝ) ∈ Ioi 0 by norm_num) (show (3/2:ℝ) ∈ Ioi 0 by norm_num)
    (show 0 ≤ 1 - 2 * a by linarith) (show 0 ≤ 2 * a by linarith) (by ring)
  simp only [smul_eq_mul] at h
  rw [show (1 - 2 * a) * 2 + 2 * a * (3/2) = 2 - a by ring] at h
  have h2 : lG 2 = 0 := by simp [lG]
  have h3 : lG (3/2) ≤ -0.12 := by
    refine (log_le_log (Gamma_pos_of_pos (by norm_num)) Gamma32.2).trans ?_
    refine r1_log_le (y := 0.8863) (c := 0.12) (r := 0.12) (by norm_num) 0 (by norm_num) (by norm_num) (by norm_num) ?_
    norm_num [Finset.sum_range_succ, Nat.factorial]
  rw [h2, mul_zero, zero_add] at h
  refine (log_le_iff_le_exp g).1 (h.trans ?_)
  nlinarith [mul_le_mul_of_nonneg_left h3 (show 0 ≤ 2 * a by linarith)]
lemma r1_G_lo {a : ℝ} (_ : 0 ≤ a) (a1 : a ≤ 0.45) : 0.87 ≤ Gamma (2 - a) :=
  le_trans (by norm_num) (r15_Gamma_ge (by linarith))

lemma r1_root {x v p : ℝ} (x0 : 0 ≤ x) (v0 : 0 ≤ v) (k l : ℕ) (k0 : k ≠ 0) (hp : p = l / k) (h : x ^ l ≤ v ^ k) :
    x ^ p ≤ v := by
  refine le_of_pow_le_pow_left₀ k0 v0 (le_trans (le_of_eq ?_) h)
  rw [hp, ← rpow_natCast (x ^ _), ← rpow_mul x0, div_mul_cancel₀ _ (Nat.cast_ne_zero.2 k0), rpow_natCast]
end
end Smol1
