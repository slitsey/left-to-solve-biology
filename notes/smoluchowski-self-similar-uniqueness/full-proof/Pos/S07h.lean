import Pos.S07b

/-! UPPER-EDGE-93, section 1: the heights (PAPER.md 7357-7390). -/
namespace Smol1
open Real Set MeasureTheory

noncomputable section

/-- `log (.416/U)` at `q >= .3` -/
def s07_Lg (q n : ℝ) : ℝ := (0.744 - (0.07 - n) + log (1 - q / (2.2:ℝ) ^ n)) / n + log (q / 0.43)

/-- a lower bound for `log E` with `E = (1-x) 2^k` -/
lemma s07_lg {E x : ℝ} {k N : ℕ} {l : ℝ} (hx : |x| < 1) (e : E = (1 - x) * 2 ^ k)
    (h : l ≤ -(∑ i ∈ Finset.range N, x ^ (i + 1) / (i + 1)) - |x| ^ (N + 1) / (1 - |x|) + k * 0.6931471803) :
    l ≤ log E := by
  have x1 : 0 < 1 - x := by linarith [(abs_lt.1 hx).2]
  rw [e, log_mul x1.ne' (by positivity), log_pow]
  have := (s07_log hx N).1
  have := mul_le_mul_of_nonneg_left log_two_gt_d9.le (Nat.cast_nonneg (α := ℝ) k)
  linarith

lemma s07_ug {E x : ℝ} {k N : ℕ} {u : ℝ} (hx : |x| < 1) (e : E = (1 - x) * 2 ^ k)
    (h : -(∑ i ∈ Finset.range N, x ^ (i + 1) / (i + 1)) + |x| ^ (N + 1) / (1 - |x|) + k * 0.6931471808 ≤ u) :
    log E ≤ u := by
  have x1 : 0 < 1 - x := by linarith [(abs_lt.1 hx).2]
  rw [e, log_mul x1.ne' (by positivity), log_pow]
  have := (s07_log hx N).2
  have := mul_le_mul_of_nonneg_left log_two_lt_d9.le (Nat.cast_nonneg (α := ℝ) k)
  linarith

lemma s07_C6 : (1.0484:ℝ) ≤ (2.2:ℝ) ^ (0.06:ℝ) ∧ (2.2:ℝ) ^ (0.06:ℝ) ≤ 1.0485 ∧ (2.2:ℝ) ^ (0.07:ℝ) ≤ 1.0568 := by
  have l : (0.788457:ℝ) ≤ log 2.2 := by
    refine s07_lg (x := -0.1) (k := 1) (N := 7) (by norm_num [abs_of_nonpos]) (by norm_num) ?_
    norm_num [Finset.sum_range_succ, abs_of_nonpos]
  have u : log 2.2 ≤ 0.788458 := by
    refine s07_ug (x := -0.1) (k := 1) (N := 7) (by norm_num [abs_of_nonpos]) (by norm_num) ?_
    norm_num [Finset.sum_range_succ, abs_of_nonpos]
  have h22 : (0:ℝ) < 2.2 := by norm_num
  have ex : ∀ y : ℝ, |y| ≤ 1 → y ≤ 0.1 → 1 + y + y ^ 2 / 2 - |y| ^ 3 * (2 / 9) ≤ exp y ∧
      exp y ≤ 1 + y + y ^ 2 / 2 + |y| ^ 3 * (2 / 9) := by
    intro y y1 _
    have := abs_le.1 (exp_bound (x := y) y1 (n := 3) (by norm_num))
    norm_num [Finset.sum_range_succ, Nat.factorial] at this
    constructor <;> linarith [this.1, this.2]
  rw [rpow_def_of_pos h22, rpow_def_of_pos h22]
  refine ⟨?_, ?_, ?_⟩
  · have a : (0.0473074:ℝ) ≤ log 2.2 * 0.06 := by linarith
    refine le_trans ?_ (exp_le_exp.2 a)
    refine le_trans ?_ (ex _ (by norm_num [abs_of_nonneg]) (by norm_num)).1
    norm_num [abs_of_nonneg]
  · have a : log 2.2 * 0.06 ≤ 0.0473075 := by linarith
    refine (exp_le_exp.2 a).trans ((ex _ (by norm_num [abs_of_nonneg]) (by norm_num)).2.trans ?_)
    norm_num [abs_of_nonneg]
  · have a : log 2.2 * 0.07 ≤ 0.055193 := by linarith
    refine (exp_le_exp.2 a).trans ((ex _ (by norm_num [abs_of_nonneg]) (by norm_num)).2.trans ?_)
    norm_num [abs_of_nonneg]

/-- the entry of the table at `n = .06` -/
lemma s07_t6 {q E l1 l2 lE : ℝ} (q0 : 0 < q) (q1 : q ≤ 0.43) (h1 : log (1 - q / 1.0485) ≤ l1)
    (h2 : log (q / 0.43) ≤ l2) (h3 : lE ≤ log E) (E0 : 0 < E) (k : (0.734 + l1) / 0.06 + l2 ≤ lE) :
    exp (s07_Lg q 0.06) ≤ E := by
  have C := s07_C6
  have a : log (1 - q / (2.2:ℝ) ^ (0.06:ℝ)) ≤ l1 := by
    have d : q / (2.2:ℝ) ^ (0.06:ℝ) ≤ q / 1.0484 := div_le_div_of_nonneg_left q0.le (by norm_num) C.1
    have d2 : q / 1.0485 ≤ q / (2.2:ℝ) ^ (0.06:ℝ) :=
      div_le_div_of_nonneg_left q0.le (lt_of_lt_of_le (by norm_num) C.1) C.2.1
    have p : 0 < 1 - q / (2.2:ℝ) ^ (0.06:ℝ) := by
      have : q / 1.0484 < 1 := by rw [div_lt_one (by norm_num)]; linarith
      linarith
    exact (log_le_log p (by linarith)).trans h1
  have : s07_Lg q 0.06 ≤ log E := by
    unfold s07_Lg
    have e : (0.744 - (0.07 - 0.06) + log (1 - q / (2.2:ℝ) ^ (0.06:ℝ))) / 0.06 ≤ (0.734 + l1) / 0.06 :=
      div_le_div_of_nonneg_right (by linarith) (by norm_num)
    linarith
  have := exp_le_exp.2 this
  rwa [exp_log E0] at this

lemma s07_t7 {q E l1 l2 lE : ℝ} (q0 : 0 < q) (q1 : q ≤ 0.43) (h1 : log (1 - q / 1.0568) ≤ l1)
    (h2 : log (q / 0.43) ≤ l2) (h3 : lE ≤ log E) (E0 : 0 < E) (k : (0.744 + l1) / 0.07 + l2 ≤ lE) :
    exp (s07_Lg q 0.07) ≤ E := by
  have C := s07_C6
  have C1 : 1 ≤ (2.2:ℝ) ^ (0.07:ℝ) := one_le_rpow (by norm_num) (by norm_num)
  have a : log (1 - q / (2.2:ℝ) ^ (0.07:ℝ)) ≤ l1 := by
    have d2 : q / 1.0568 ≤ q / (2.2:ℝ) ^ (0.07:ℝ) :=
      div_le_div_of_nonneg_left q0.le (by linarith) C.2.2
    have p : 0 < 1 - q / (2.2:ℝ) ^ (0.07:ℝ) := by
      have : q / (2.2:ℝ) ^ (0.07:ℝ) ≤ q := div_le_self q0.le C1
      linarith
    exact (log_le_log p (by linarith)).trans h1
  have : s07_Lg q 0.07 ≤ log E := by
    unfold s07_Lg
    have e : (0.744 - (0.07 - 0.07) + log (1 - q / (2.2:ℝ) ^ (0.07:ℝ))) / 0.07 ≤ (0.744 + l1) / 0.07 :=
      div_le_div_of_nonneg_right (by linarith) (by norm_num)
    linarith
  have := exp_le_exp.2 this
  rwa [exp_log E0] at this

lemma s07_e35_6 : exp (s07_Lg 0.35 0.06) ≤ 193 := by
  have a : log (1 - 0.35 / 1.0485) ≤ -0.40616 := by
    refine s07_ug (x := 0.35 / 1.0485) (k := 0) (N := 14) (by norm_num [abs_of_nonneg]) (by norm_num) ?_
    norm_num [Finset.sum_range_succ, abs_of_nonneg]
  have b : log (0.35 / 0.43) ≤ -0.20583 := by
    refine s07_ug (x := 1 - 0.35 / 0.43) (k := 0) (N := 10) (by norm_num [abs_of_nonneg]) (by norm_num) ?_
    norm_num [Finset.sum_range_succ, abs_of_nonneg]
  have c : (5.26267:ℝ) ≤ log 193 := by
    refine s07_lg (x := 1 - 193 / 2 ^ 8) (k := 8) (N := 14) (by norm_num [abs_le, abs_lt]) (by norm_num) ?_
    norm_num [Finset.sum_range_succ, abs_of_nonneg]
  exact s07_t6 (by norm_num) (by norm_num) a b c (by norm_num) (by norm_num)

lemma s07_e35_7 : exp (s07_Lg 0.35 0.07) ≤ 108 := by
  have a : log (1 - 0.35 / 1.0568) ≤ -0.40223 := by
    refine s07_ug (x := 0.35 / 1.0568) (k := 0) (N := 14) (by norm_num [abs_of_nonneg]) (by norm_num) ?_
    norm_num [Finset.sum_range_succ, abs_of_nonneg]
  have b : log (0.35 / 0.43) ≤ -0.20583 := by
    refine s07_ug (x := 1 - 0.35 / 0.43) (k := 0) (N := 10) (by norm_num [abs_of_nonneg]) (by norm_num) ?_
    norm_num [Finset.sum_range_succ, abs_of_nonneg]
  have c : (4.68211:ℝ) ≤ log 108 := by
    refine s07_lg (x := 1 - 108 / 2 ^ 7) (k := 7) (N := 14) (by norm_num [abs_le, abs_lt]) (by norm_num) ?_
    norm_num [Finset.sum_range_succ, abs_of_nonneg]
  exact s07_t7 (by norm_num) (by norm_num) a b c (by norm_num) (by norm_num)

lemma s07_e37_6 : exp (s07_Lg 0.37 0.06) ≤ 127 := by
  have a : log (1 - 0.37 / 1.0485) ≤ -0.43521 := by
    refine s07_ug (x := 0.37 / 1.0485) (k := 0) (N := 14) (by norm_num [abs_of_nonneg]) (by norm_num) ?_
    norm_num [Finset.sum_range_succ, abs_of_nonneg]
  have b : log (0.37 / 0.43) ≤ -0.15026 := by
    refine s07_ug (x := 1 - 0.37 / 0.43) (k := 0) (N := 10) (by norm_num [abs_of_nonneg]) (by norm_num) ?_
    norm_num [Finset.sum_range_succ, abs_of_nonneg]
  have c : (4.84416:ℝ) ≤ log 127 := by
    refine s07_lg (x := 1 - 127 / 2 ^ 7) (k := 7) (N := 14) (by norm_num [abs_le, abs_lt]) (by norm_num) ?_
    norm_num [Finset.sum_range_succ, abs_of_nonneg]
  exact s07_t6 (by norm_num) (by norm_num) a b c (by norm_num) (by norm_num)

lemma s07_e37_7 : exp (s07_Lg 0.37 0.07) ≤ 76 := by
  have a : log (1 - 0.37 / 1.0568) ≤ -0.43093 := by
    refine s07_ug (x := 0.37 / 1.0568) (k := 0) (N := 14) (by norm_num [abs_of_nonneg]) (by norm_num) ?_
    norm_num [Finset.sum_range_succ, abs_of_nonneg]
  have b : log (0.37 / 0.43) ≤ -0.15026 := by
    refine s07_ug (x := 1 - 0.37 / 0.43) (k := 0) (N := 10) (by norm_num [abs_of_nonneg]) (by norm_num) ?_
    norm_num [Finset.sum_range_succ, abs_of_nonneg]
  have c : (4.33071:ℝ) ≤ log 76 := by
    refine s07_lg (x := 1 - 76 / 2 ^ 6) (k := 6) (N := 14) (by norm_num [abs_le, abs_lt]) (by norm_num) ?_
    norm_num [Finset.sum_range_succ, abs_of_nonpos]
  exact s07_t7 (by norm_num) (by norm_num) a b c (by norm_num) (by norm_num)

lemma s07_e38_6 : exp (s07_Lg 0.38 0.06) ≤ 101 := by
  have a : log (1 - 0.38 / 1.0485) ≤ -0.45005 := by
    refine s07_ug (x := 0.38 / 1.0485) (k := 0) (N := 14) (by norm_num [abs_of_nonneg]) (by norm_num) ?_
    norm_num [Finset.sum_range_succ, abs_of_nonneg]
  have b : log (0.38 / 0.43) ≤ -0.12359 := by
    refine s07_ug (x := 1 - 0.38 / 0.43) (k := 0) (N := 10) (by norm_num [abs_of_nonneg]) (by norm_num) ?_
    norm_num [Finset.sum_range_succ, abs_of_nonneg]
  have c : (4.61510:ℝ) ≤ log 101 := by
    refine s07_lg (x := 1 - 101 / 2 ^ 7) (k := 7) (N := 14) (by norm_num [abs_le, abs_lt]) (by norm_num) ?_
    norm_num [Finset.sum_range_succ, abs_of_nonneg]
  exact s07_t6 (by norm_num) (by norm_num) a b c (by norm_num) (by norm_num)

lemma s07_e38_7 : exp (s07_Lg 0.38 0.07) ≤ 64 := by
  have a : log (1 - 0.38 / 1.0568) ≤ -0.44560 := by
    refine s07_ug (x := 0.38 / 1.0568) (k := 0) (N := 14) (by norm_num [abs_of_nonneg]) (by norm_num) ?_
    norm_num [Finset.sum_range_succ, abs_of_nonneg]
  have b : log (0.38 / 0.43) ≤ -0.12359 := by
    refine s07_ug (x := 1 - 0.38 / 0.43) (k := 0) (N := 10) (by norm_num [abs_of_nonneg]) (by norm_num) ?_
    norm_num [Finset.sum_range_succ, abs_of_nonneg]
  have c : (4.15886:ℝ) ≤ log 64 := by
    refine s07_lg (x := 1 - 64 / 2 ^ 6) (k := 6) (N := 14) (by norm_num [abs_le, abs_lt]) (by norm_num) ?_
    norm_num [Finset.sum_range_succ, abs_of_nonneg]
  exact s07_t7 (by norm_num) (by norm_num) a b c (by norm_num) (by norm_num)

lemma s07_e39_6 : exp (s07_Lg 0.39 0.06) ≤ 81 := by
  have a : log (1 - 0.39 / 1.0485) ≤ -0.46513 := by
    refine s07_ug (x := 0.39 / 1.0485) (k := 0) (N := 14) (by norm_num [abs_of_nonneg]) (by norm_num) ?_
    norm_num [Finset.sum_range_succ, abs_of_nonneg]
  have b : log (0.39 / 0.43) ≤ -0.09761 := by
    refine s07_ug (x := 1 - 0.39 / 0.43) (k := 0) (N := 10) (by norm_num [abs_of_nonneg]) (by norm_num) ?_
    norm_num [Finset.sum_range_succ, abs_of_nonneg]
  have c : (4.39442:ℝ) ≤ log 81 := by
    refine s07_lg (x := 1 - 81 / 2 ^ 6) (k := 6) (N := 14) (by norm_num [abs_le, abs_lt]) (by norm_num) ?_
    norm_num [Finset.sum_range_succ, abs_of_nonpos]
  exact s07_t6 (by norm_num) (by norm_num) a b c (by norm_num) (by norm_num)

lemma s07_e39_7 : exp (s07_Lg 0.39 0.07) ≤ 53 := by
  have a : log (1 - 0.39 / 1.0568) ≤ -0.46049 := by
    refine s07_ug (x := 0.39 / 1.0568) (k := 0) (N := 14) (by norm_num [abs_of_nonneg]) (by norm_num) ?_
    norm_num [Finset.sum_range_succ, abs_of_nonneg]
  have b : log (0.39 / 0.43) ≤ -0.09761 := by
    refine s07_ug (x := 1 - 0.39 / 0.43) (k := 0) (N := 10) (by norm_num [abs_of_nonneg]) (by norm_num) ?_
    norm_num [Finset.sum_range_succ, abs_of_nonneg]
  have c : (3.97027:ℝ) ≤ log 53 := by
    refine s07_lg (x := 1 - 53 / 2 ^ 6) (k := 6) (N := 14) (by norm_num [abs_le, abs_lt]) (by norm_num) ?_
    norm_num [Finset.sum_range_succ, abs_of_nonneg]
  exact s07_t7 (by norm_num) (by norm_num) a b c (by norm_num) (by norm_num)

lemma s07_e40_6 : exp (s07_Lg 0.40 0.06) ≤ 65 := by
  have a : log (1 - 0.40 / 1.0485) ≤ -0.48043 := by
    refine s07_ug (x := 0.40 / 1.0485) (k := 0) (N := 14) (by norm_num [abs_of_nonneg]) (by norm_num) ?_
    norm_num [Finset.sum_range_succ, abs_of_nonneg]
  have b : log (0.40 / 0.43) ≤ -0.07230 := by
    refine s07_ug (x := 1 - 0.40 / 0.43) (k := 0) (N := 10) (by norm_num [abs_of_nonneg]) (by norm_num) ?_
    norm_num [Finset.sum_range_succ, abs_of_nonneg]
  have c : (4.17436:ℝ) ≤ log 65 := by
    refine s07_lg (x := 1 - 65 / 2 ^ 6) (k := 6) (N := 14) (by norm_num [abs_le, abs_lt]) (by norm_num) ?_
    norm_num [Finset.sum_range_succ, abs_of_nonpos]
  exact s07_t6 (by norm_num) (by norm_num) a b c (by norm_num) (by norm_num)

lemma s07_e40_7 : exp (s07_Lg 0.40 0.07) ≤ 44 := by
  have a : log (1 - 0.40 / 1.0568) ≤ -0.47560 := by
    refine s07_ug (x := 0.40 / 1.0568) (k := 0) (N := 14) (by norm_num [abs_of_nonneg]) (by norm_num) ?_
    norm_num [Finset.sum_range_succ, abs_of_nonneg]
  have b : log (0.40 / 0.43) ≤ -0.07230 := by
    refine s07_ug (x := 1 - 0.40 / 0.43) (k := 0) (N := 10) (by norm_num [abs_of_nonneg]) (by norm_num) ?_
    norm_num [Finset.sum_range_succ, abs_of_nonneg]
  have c : (3.78416:ℝ) ≤ log 44 := by
    refine s07_lg (x := 1 - 44 / 2 ^ 5) (k := 5) (N := 14) (by norm_num [abs_le, abs_lt]) (by norm_num) ?_
    norm_num [Finset.sum_range_succ, abs_of_nonpos]
  exact s07_t7 (by norm_num) (by norm_num) a b c (by norm_num) (by norm_num)

lemma s07_e415_6 : exp (s07_Lg 0.415 0.06) ≤ 45 := by
  have a : log (1 - 0.415 / 1.0485) ≤ -0.50383 := by
    refine s07_ug (x := 0.415 / 1.0485) (k := 0) (N := 14) (by norm_num [abs_of_nonneg]) (by norm_num) ?_
    norm_num [Finset.sum_range_succ, abs_of_nonneg]
  have b : log (0.415 / 0.43) ≤ -0.03548 := by
    refine s07_ug (x := 1 - 0.415 / 0.43) (k := 0) (N := 10) (by norm_num [abs_of_nonneg]) (by norm_num) ?_
    norm_num [Finset.sum_range_succ, abs_of_nonneg]
  have c : (3.80664:ℝ) ≤ log 45 := by
    refine s07_lg (x := 1 - 45 / 2 ^ 5) (k := 5) (N := 14) (by norm_num [abs_le, abs_lt]) (by norm_num) ?_
    norm_num [Finset.sum_range_succ, abs_of_nonpos]
  exact s07_t6 (by norm_num) (by norm_num) a b c (by norm_num) (by norm_num)

lemma s07_e415_7 : exp (s07_Lg 0.415 0.07) ≤ 33 := by
  have a : log (1 - 0.415 / 1.0568) ≤ -0.49870 := by
    refine s07_ug (x := 0.415 / 1.0568) (k := 0) (N := 14) (by norm_num [abs_of_nonneg]) (by norm_num) ?_
    norm_num [Finset.sum_range_succ, abs_of_nonneg]
  have b : log (0.415 / 0.43) ≤ -0.03548 := by
    refine s07_ug (x := 1 - 0.415 / 0.43) (k := 0) (N := 10) (by norm_num [abs_of_nonneg]) (by norm_num) ?_
    norm_num [Finset.sum_range_succ, abs_of_nonneg]
  have c : (3.49648:ℝ) ≤ log 33 := by
    refine s07_lg (x := 1 - 33 / 2 ^ 5) (k := 5) (N := 14) (by norm_num [abs_le, abs_lt]) (by norm_num) ?_
    norm_num [Finset.sum_range_succ, abs_of_nonpos]
  exact s07_t7 (by norm_num) (by norm_num) a b c (by norm_num) (by norm_num)

lemma s07_e43_6 : exp (s07_Lg 0.43 0.06) ≤ 31.2 := by
  have a : log (1 - 0.43 / 1.0485) ≤ -0.52779 := by
    refine s07_ug (x := 0.43 / 1.0485) (k := 0) (N := 14) (by norm_num [abs_of_nonneg]) (by norm_num) ?_
    norm_num [Finset.sum_range_succ, abs_of_nonneg]
  have b : log (0.43 / 0.43) ≤ 0.00000 := by
    rw [show (0.43:ℝ) / 0.43 = 1 by norm_num, log_one]; norm_num
  have c : (3.44039:ℝ) ≤ log 31.2 := by
    refine s07_lg (x := 1 - 31.2 / 2 ^ 5) (k := 5) (N := 14) (by norm_num [abs_le, abs_lt]) (by norm_num) ?_
    norm_num [Finset.sum_range_succ, abs_of_nonneg]
  exact s07_t6 (by norm_num) (by norm_num) a b c (by norm_num) (by norm_num)

lemma s07_e43_7 : exp (s07_Lg 0.43 0.07) ≤ 24 := by
  have a : log (1 - 0.43 / 1.0568) ≤ -0.52235 := by
    refine s07_ug (x := 0.43 / 1.0568) (k := 0) (N := 14) (by norm_num [abs_of_nonneg]) (by norm_num) ?_
    norm_num [Finset.sum_range_succ, abs_of_nonneg]
  have b : log (0.43 / 0.43) ≤ 0.00000 := by
    rw [show (0.43:ℝ) / 0.43 = 1 by norm_num, log_one]; norm_num
  have c : (3.17803:ℝ) ≤ log 24 := by
    refine s07_lg (x := 1 - 24 / 2 ^ 5) (k := 5) (N := 14) (by norm_num [abs_le, abs_lt]) (by norm_num) ?_
    norm_num [Finset.sum_range_succ, abs_of_nonneg]
  exact s07_t7 (by norm_num) (by norm_num) a b c (by norm_num) (by norm_num)

/-- log convexity of `n^j (1 - c/n) / U` in `1/n` -/
lemma s07_hconv {j : ℕ} {q c : ℝ} (j2 : 1 ≤ j) (q0 : 0 < q) (q1 : q ≤ 0.43) (c0 : 0 ≤ c) (c1 : c ≤ 0.021)
    (jc : c ≠ 0 → 2 ≤ j) {n : ℝ} (n0 : 0.06 ≤ n) (n1 : n ≤ 0.07)
    {M : ℝ} (M6 : (0.06:ℝ) ^ j * (1 - c / 0.06) * exp (s07_Lg q 0.06) ≤ M)
    (M7 : (0.07:ℝ) ^ j * (1 - c / 0.07) * exp (s07_Lg q 0.07) ≤ M) :
    n ^ j * (1 - c / n) * exp (s07_Lg q n) ≤ M := by
  have cf : ∀ m : ℝ, 0.06 ≤ m → 0 < 1 - c / m := by
    intro m m0
    have : c / m < 1 := by rw [div_lt_one (by linarith)]; linarith
    linarith
  have cy : ∀ y : ℝ, 0 < y → y ≤ 50 / 3 → 0.65 ≤ 1 - c * y := by
    intro y _ y1
    have := mul_le_mul c1 y1 (by linarith) (by norm_num)
    linarith
  set al := log 2.2 with hal
  have al0 : 0 ≤ al := log_nonneg (by norm_num)
  have al1 : al ≤ 0.789 := by
    rw [hal]
    refine s07_ug (x := -0.1) (k := 1) (N := 7) (by norm_num [abs_of_nonpos]) (by norm_num) ?_
    norm_num [Finset.sum_range_succ, abs_of_nonpos]
  set g : ℝ → ℝ := fun y => -(j:ℝ) * log y + 0.674 * y + y * log (1 - q * exp (-al / y)) + log (1 - c * y) with hg
  have eg : ∀ m : ℝ, 0.06 ≤ m → log (m ^ j * (1 - c / m) * exp (s07_Lg q m)) = g (1 / m) + 1 + log (q / 0.43) := by
    intro m m6
    have m0 : 0 < m := by linarith
    have ec : 1 - c * (1 / m) = 1 - c / m := by ring
    have e : q / (2.2:ℝ) ^ m = q * exp (-al / (1 / m)) := by
      rw [rpow_def_of_pos (by norm_num), ← hal, div_eq_mul_inv, ← exp_neg]
      congr 2
      have := m0.ne'
      field_simp
    rw [log_mul (mul_pos (pow_pos m0 _) (cf m m6)).ne' (exp_pos _).ne', log_mul (pow_pos m0 _).ne' (cf m m6).ne',
      log_pow, log_exp]
    simp only [hg, s07_Lg, e, ec]
    simp only [one_div, log_inv]
    have := m0.ne'
    field_simp
    ring
  have x1 : ∀ y : ℝ, 0 < y → 0 < q * exp (-al / y) ∧ q * exp (-al / y) ≤ 0.43 := by
    intro y y0
    have : exp (-al / y) ≤ 1 := exp_le_one_iff.2 (div_nonpos_of_nonpos_of_nonneg (by linarith) y0.le)
    exact ⟨mul_pos q0 (exp_pos _), (mul_le_of_le_one_right q0.le this).trans q1⟩
  have dx : ∀ y : ℝ, 0 < y → HasDerivAt (fun y => q * exp (-al / y)) (q * exp (-al / y) * (al / y ^ 2)) y := by
    intro y y0
    have h := ((hasDerivAt_const y (-al)).div (hasDerivAt_id y) y0.ne').exp.const_mul q
    refine h.congr_deriv ?_
    simp only [id, Pi.div_apply]
    ring
  have d1 : ∀ y : ℝ, 0 < y → y ≤ 50 / 3 → HasDerivAt g
      (-(j:ℝ) / y + 0.674 + log (1 - q * exp (-al / y))
        - al / y * (q * exp (-al / y) / (1 - q * exp (-al / y))) - c / (1 - c * y)) y := by
    intro y y0 y1
    have pc : (1:ℝ) - c * y ≠ 0 := by have := cy y y0 y1; linarith
    have X := x1 y y0
    have p : (1:ℝ) - q * exp (-al / y) ≠ 0 := by linarith
    have a := (hasDerivAt_log y0.ne').const_mul (-(j:ℝ))
    have b := (hasDerivAt_id y).const_mul 0.674
    have d := (hasDerivAt_id y).mul (((dx y y0).const_sub 1).log p)
    have e := (((hasDerivAt_id y).const_mul c).const_sub 1).log pc
    refine (((a.add b).add d).add e).congr_deriv ?_
    have := y0.ne'
    simp only [id]
    field_simp
    ring
  have d2 : ∀ y : ℝ, 0 < y → y ≤ 50 / 3 → HasDerivAt (fun y => -(j:ℝ) / y + 0.674 + log (1 - q * exp (-al / y))
        - al / y * (q * exp (-al / y) / (1 - q * exp (-al / y))) - c / (1 - c * y))
      ((j:ℝ) / y ^ 2 - al ^ 2 * (q * exp (-al / y)) / (y ^ 3 * (1 - q * exp (-al / y)) ^ 2)
        - c ^ 2 / (1 - c * y) ^ 2) y := by
    intro y y0 y1
    have pc : (1:ℝ) - c * y ≠ 0 := by have := cy y y0 y1; linarith
    have X := x1 y y0
    have p : (1:ℝ) - q * exp (-al / y) ≠ 0 := by linarith
    have a := ((hasDerivAt_const y (-(j:ℝ))).div (hasDerivAt_id y) y0.ne').add_const 0.674
    have b := ((dx y y0).const_sub 1).log p
    have d := ((hasDerivAt_const y al).div (hasDerivAt_id y) y0.ne').mul
      ((dx y y0).div ((dx y y0).const_sub 1) p)
    have e := (hasDerivAt_const y c).div (((hasDerivAt_id y).const_mul c).const_sub 1) pc
    refine (((a.add b).sub d).sub e).congr_deriv ?_
    have := y0.ne'
    simp only [id, Pi.div_apply]
    generalize q * exp (-al / y) = x at p ⊢
    field_simp
    ring
  have conv : ConvexOn ℝ (Icc (100 / 7) (50 / 3)) g := by
    have pos : ∀ y ∈ Icc (100 / 7 : ℝ) (50 / 3), 0 < y := fun y hy => lt_of_lt_of_le (by norm_num) hy.1
    refine convexOn_of_hasDerivWithinAt2_nonneg (convex_Icc _ _)
      (fun y hy => (d1 y (pos y hy) hy.2).continuousAt.continuousWithinAt)
      (fun y hy => (d1 y (pos y (interior_subset hy)) (interior_subset hy).2).hasDerivWithinAt)
      (fun y hy => (d2 y (pos y (interior_subset hy)) (interior_subset hy).2).hasDerivWithinAt) fun y hy => ?_
    have y0 := pos y (interior_subset hy)
    have y14 : 100 / 7 ≤ y := (interior_subset hy).1
    have X := x1 y y0
    generalize q * exp (-al / y) = x at X ⊢
    have p : 0 < 1 - x := by linarith
    have p2 : 0.3249 ≤ (1 - x) ^ 2 := by
      have := pow_le_pow_left₀ (by norm_num) (show (0.57:ℝ) ≤ 1 - x by linarith) 2
      linarith
    have key : al ^ 2 * x / (y * (1 - x) ^ 2) + c ^ 2 * y ^ 2 / (1 - c * y) ^ 2 ≤ (j:ℝ) := by
      have a2 : al ^ 2 ≤ 0.623 := by
        have := pow_le_pow_left₀ al0 al1 2
        linarith
      have t1 : al ^ 2 * x / (y * (1 - x) ^ 2) ≤ 0.06 := by
        rw [div_le_iff₀ (mul_pos y0 (pow_pos p 2))]
        have n : al ^ 2 * x ≤ 0.623 * 0.43 := mul_le_mul a2 X.2 X.1.le (by norm_num)
        have d := mul_le_mul y14 p2 (by norm_num) y0.le
        linarith
      rcases eq_or_ne c 0 with h0 | h0
      · have jj : (1:ℝ) ≤ j := by exact_mod_cast j2
        rw [h0]
        norm_num
        linarith
      · have jj : (2:ℝ) ≤ j := by exact_mod_cast jc h0
        have y50 := (interior_subset hy).2
        have q := cy y y0 y50
        have u : c * y ≤ 0.35 := by linarith
        have t2 : c ^ 2 * y ^ 2 / (1 - c * y) ^ 2 ≤ 0.3 := by
          rw [div_le_iff₀ (pow_pos (by linarith) 2), ← mul_pow]
          have a := pow_le_pow_left₀ (mul_nonneg c0 y0.le) u 2
          have b := pow_le_pow_left₀ (by norm_num) q 2
          linarith
        linarith
    have pc : (1:ℝ) - c * y ≠ 0 := by have := cy y y0 (interior_subset hy).2; linarith
    have e : (j:ℝ) / y ^ 2 - al ^ 2 * x / (y ^ 3 * (1 - x) ^ 2) - c ^ 2 / (1 - c * y) ^ 2
        = ((j:ℝ) - (al ^ 2 * x / (y * (1 - x) ^ 2) + c ^ 2 * y ^ 2 / (1 - c * y) ^ 2)) / y ^ 2 := by
      have := y0.ne'; have := p.ne'; field_simp; ring
    rw [e]
    exact div_nonneg (by linarith) (sq_nonneg _)
  have n0' : 0 < n := by linarith
  have mem : 1 / n ∈ segment ℝ (100 / 7 : ℝ) (50 / 3) := by
    rw [segment_eq_Icc (by norm_num)]
    constructor
    · rw [le_div_iff₀ n0']; linarith
    · rw [div_le_iff₀ n0']; linarith
  have le := conv.le_on_segment (x := 100 / 7) (y := 50 / 3) (by constructor <;> norm_num)
    (by constructor <;> norm_num) mem
  have pos : ∀ m : ℝ, 0.06 ≤ m → 0 < m ^ j * (1 - c / m) * exp (s07_Lg q m) := fun m m0 =>
    mul_pos (mul_pos (pow_pos (by linarith) _) (cf m m0)) (exp_pos _)
  have M0 : 0 < M := lt_of_lt_of_le (pos 0.06 le_rfl) M6
  have end' : ∀ m : ℝ, 0.06 ≤ m → m ^ j * (1 - c / m) * exp (s07_Lg q m) ≤ M → g (1 / m) ≤ log M - 1 - log (q / 0.43) := by
    intro m m0 h
    have := log_le_log (pos m m0) h
    rw [eg m m0] at this
    linarith
  have e6 := end' 0.06 le_rfl M6
  have e7 := end' 0.07 (by norm_num) M7
  rw [show (1:ℝ) / 0.06 = 50 / 3 by norm_num] at e6
  rw [show (1:ℝ) / 0.07 = 100 / 7 by norm_num] at e7
  have : g (1 / n) ≤ log M - 1 - log (q / 0.43) := le.trans (max_le e7 e6)
  have : log (n ^ j * (1 - c / n) * exp (s07_Lg q n)) ≤ log M := by rw [eg n n0]; linarith
  exact (log_le_log_iff (pos n n0) M0).1 this

end
end Smol1
