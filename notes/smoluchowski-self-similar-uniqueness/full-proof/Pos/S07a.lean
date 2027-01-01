import Pos.Pass6
import Pos.Pass7
import Pos.Shared7
import Pos.Adm

/-! R-range .93 ≤ a ≤ .94: numerics and ASCENT-94 (PAPER.md 6638-6690). -/
namespace Smol1
open Real Set MeasureTheory intervalIntegral

noncomputable section

/-- `log (1-x)` between two partial sums -/
lemma s07_log {x : ℝ} (h : |x| < 1) (N : ℕ) :
    -(∑ i ∈ Finset.range N, x ^ (i + 1) / (i + 1)) - |x| ^ (N + 1) / (1 - |x|) ≤ log (1 - x) ∧
    log (1 - x) ≤ -(∑ i ∈ Finset.range N, x ^ (i + 1) / (i + 1)) + |x| ^ (N + 1) / (1 - |x|) := by
  have := abs_le.1 (abs_log_sub_add_sum_range_le h N)
  constructor <;> linarith [this.1, this.2]

/-- the height of ASCENT-94 -/
def s07_Q (a b : ℝ) : ℝ := 0.282 + 0.35 * (0.07 - b) - 0.45 * (0.07 - (1 - a))
/-- the peak of ASCENT-94 -/
def s07_M (a b : ℝ) : ℝ := 0.487 + 1.96 * (0.07 - b) - 0.49 * (0.07 - (1 - a))

lemma s07_Kceil {n : ℝ} (n0 : 0.06 ≤ n) (n1 : n ≤ 0.07) :
    (6 * n) ^ n * (1 - n) ^ (1 - n) / 2 ≤ 0.440 + 0.40 * (0.07 - n) := by
  have hn0 : 0 < n := by linarith
  have hn1 : 0 < 1 - n := by linarith
  set f : ℝ → ℝ := fun x => x * log 6 + x * log x + (1 - x) * log (1 - x) with hf
  have cf : ConvexOn ℝ (Icc 0.06 0.07) f := by
    have h1 : ConvexOn ℝ (Icc (0.06:ℝ) 0.07) (fun x : ℝ => x * log x) :=
      convexOn_mul_log.subset (fun x hx => le_trans (by norm_num) hx.1) (convex_Icc _ _)
    have h2 : ConvexOn ℝ (Icc (0.06:ℝ) 0.07) (fun x : ℝ => (1 - x) * log (1 - x)) := by
      refine ⟨convex_Icc _ _, fun x hx y hy s t s0 t0 st => ?_⟩
      have := convexOn_mul_log.2 (show 1 - x ∈ Ici (0:ℝ) by simp only [mem_Ici]; linarith [hx.2])
        (show 1 - y ∈ Ici (0:ℝ) by simp only [mem_Ici]; linarith [hy.2]) s0 t0 st
      simp only [smul_eq_mul] at this ⊢
      have e : 1 - (s * x + t * y) = s * (1 - x) + t * (1 - y) := by linear_combination -st
      rwa [e]
    have h0 : ConvexOn ℝ (Icc (0.06:ℝ) 0.07) (fun x : ℝ => x * log 6) :=
      (LinearMap.mulRight ℝ (log 6)).convexOn (convex_Icc _ _)
    exact (h0.add h1).add h2
  have le := cf.2 (show (0.06:ℝ) ∈ Icc (0.06:ℝ) 0.07 by norm_num) (show (0.07:ℝ) ∈ Icc (0.06:ℝ) 0.07 by norm_num)
    (show 0 ≤ (0.07 - n) / 0.01 from div_nonneg (by linarith) (by norm_num))
    (show 0 ≤ (n - 0.06) / 0.01 from div_nonneg (by linarith) (by norm_num)) (by ring)
  simp only [smul_eq_mul] at le
  have e : (0.07 - n) / 0.01 * 0.06 + (n - 0.06) / 0.01 * 0.07 = n := by ring
  rw [e] at le
  have f6 : f 0.06 ≤ log 0.444 + log 2 := by
    have e1 : f 0.06 = 0.06 * log (1 - 0.64) + 0.94 * log (1 - 0.06) := by
      simp only [hf]
      rw [show (1:ℝ) - 0.64 = 6 * 0.06 by norm_num, log_mul (x := 6) (y := 0.06) (by norm_num) (by norm_num),
        show (1:ℝ) - 0.06 = 0.94 by norm_num]
      ring
    have e2 : log 0.444 + log 2 = log (1 - 0.112) := by
      rw [← log_mul (by norm_num) (by norm_num)]; norm_num
    rw [e1, e2]
    have a1 := (s07_log (x := 0.64) (by norm_num [abs_of_nonneg]) 20).2
    have a2 := (s07_log (x := 0.06) (by norm_num [abs_of_nonneg]) 5).2
    have a3 := (s07_log (x := 0.112) (by norm_num [abs_of_nonneg]) 6).1
    norm_num [Finset.sum_range_succ, abs_of_nonneg] at a1 a2 a3 ⊢
    linarith
  have f7 : f 0.07 ≤ log 0.440 + log 2 := by
    have e1 : f 0.07 = 0.07 * log (1 - 0.58) + 0.93 * log (1 - 0.07) := by
      simp only [hf]
      rw [show (1:ℝ) - 0.58 = 6 * 0.07 by norm_num, log_mul (x := 6) (y := 0.07) (by norm_num) (by norm_num),
        show (1:ℝ) - 0.07 = 0.93 by norm_num]
      ring
    have e2 : log 0.440 + log 2 = log (1 - 0.12) := by
      rw [← log_mul (by norm_num) (by norm_num)]; norm_num
    rw [e1, e2]
    have a1 := (s07_log (x := 0.58) (by norm_num [abs_of_nonneg]) 20).2
    have a2 := (s07_log (x := 0.07) (by norm_num [abs_of_nonneg]) 5).2
    have a3 := (s07_log (x := 0.12) (by norm_num [abs_of_nonneg]) 6).1
    norm_num [Finset.sum_range_succ, abs_of_nonneg] at a1 a2 a3 ⊢
    linarith
  -- concavity of the logarithm for the right side
  have cl := strictConcaveOn_log_Ioi.concaveOn.2 (show (0.444:ℝ) ∈ Ioi (0:ℝ) by norm_num) (show (0.440:ℝ) ∈ Ioi (0:ℝ) by norm_num)
    (show 0 ≤ (0.07 - n) / 0.01 from div_nonneg (by linarith) (by norm_num))
    (show 0 ≤ (n - 0.06) / 0.01 from div_nonneg (by linarith) (by norm_num)) (by ring)
  simp only [smul_eq_mul] at cl
  have e3 : (0.07 - n) / 0.01 * 0.444 + (n - 0.06) / 0.01 * 0.440 = 0.440 + 0.40 * (0.07 - n) := by ring
  rw [e3] at cl
  have main : f n ≤ log (0.440 + 0.40 * (0.07 - n)) + log 2 := by
    have c1 : 0 ≤ (0.07 - n) / 0.01 := div_nonneg (by linarith) (by norm_num)
    have c2 : 0 ≤ (n - 0.06) / 0.01 := div_nonneg (by linarith) (by norm_num)
    have := add_le_add (mul_le_mul_of_nonneg_left f6 c1) (mul_le_mul_of_nonneg_left f7 c2)
    have s : (0.07 - n) / 0.01 + (n - 0.06) / 0.01 = 1 := by ring
    have s2 : (0.07 - n) / 0.01 * log 2 + (n - 0.06) / 0.01 * log 2 = log 2 := by rw [← add_mul, s, one_mul]
    linarith
  have pos : (0:ℝ) < 0.440 + 0.40 * (0.07 - n) := by linarith
  have hpos : 0 < (6 * n) ^ n * (1 - n) ^ (1 - n) / 2 :=
    div_pos (mul_pos (rpow_pos_of_pos (by linarith) _) (rpow_pos_of_pos hn1 _)) two_pos
  rw [← log_le_log_iff hpos pos,
    log_div (mul_pos (rpow_pos_of_pos (by linarith) _) (rpow_pos_of_pos hn1 _)).ne' two_ne_zero,
    log_mul (rpow_pos_of_pos (by linarith) _).ne' (rpow_pos_of_pos hn1 _).ne',
    log_rpow (by linarith), log_rpow hn1, log_mul (by norm_num) hn0.ne']
  have : f n = n * (log 6 + log n) + (1 - n) * log (1 - n) := by simp only [hf]; ring
  linarith

/-- the global ceiling `q <= K` -/
lemma s07_qK {a b : ℝ} {φ : ℝ → ℝ} (hb : 0 < b) (hab : b < a) (hs : a + b < 1) (h : 0.93 ≤ a) (h' : a ≤ 0.94)
    (p : Pr a b φ) (t : ℝ) : Qp a b (dens φ) t ≤ 0.440 + 0.40 * (0.07 - (1 - a)) := by
  refine (adm hb hab hs p t).Q1.trans ?_
  have := s07_Kceil (n := 1 - a) (by linarith) (by linarith)
  rwa [show 1 - (1 - a) = a by ring] at this

/-- `W(.40) >= .3933` -/
lemma s07_W4 {b : ℝ} (b0 : 0 < b) (b7 : b < 0.07) : 0.3933 ≤ ps_Wf b 0.4 ∧ ps_Wf b 0.4 < 0.4 := by
  have m : 0 < 1 - b := by linarith
  have e0 : 0 < b / (1 - b) := div_pos b0 m
  have e1 : b / (1 - b) ≤ 7 / 93 := by rw [div_le_iff₀ m]; linarith
  have l : -(0.2232:ℝ) ≤ log 0.8 := by
    have := (s07_log (x := 0.2) (by norm_num [abs_of_nonneg]) 7).1
    norm_num [Finset.sum_range_succ, abs_of_nonneg] at this ⊢; linarith
  have l1 : log 0.8 < 0 := log_neg (by norm_num) (by norm_num)
  have w : ps_Wf b 0.4 = 0.4 * exp (log 0.8 * (b / (1 - b))) := by
    rw [ps_Wf, show (2:ℝ) * 0.4 = 0.8 by norm_num, rpow_def_of_pos (by norm_num)]
  have p1 : -(0.0168:ℝ) ≤ log 0.8 * (b / (1 - b)) := by
    have := mul_le_mul_of_nonneg_left e1 (show (0:ℝ) ≤ -log 0.8 by linarith)
    linarith
  have p2 : log 0.8 * (b / (1 - b)) < 0 := mul_neg_of_neg_of_pos l1 e0
  have q1 : (0.98333:ℝ) ≤ exp (log 0.8 * (b / (1 - b))) := by
    refine le_trans ?_ (exp_le_exp.2 p1)
    have := (abs_le.1 (exp_bound (x := -(0.0168:ℝ)) (by norm_num [abs_of_nonpos]) (n := 3) (by norm_num))).1
    norm_num [Finset.sum_range_succ, Nat.factorial, abs_of_nonpos] at this ⊢; linarith
  have q2 : exp (log 0.8 * (b / (1 - b))) < 1 := exp_lt_one_iff.2 p2
  rw [w]; constructor <;> linarith


lemma s07_tan {x c : ℝ} (x0 : 0 < x) (c0 : 0 < c) : x * log c + x - c ≤ x * log x := by
  have h := one_sub_inv_le_log_of_pos (div_pos x0 c0)
  rw [log_div x0.ne' c0.ne', inv_div] at h
  have := mul_le_mul_of_nonneg_left h x0.le
  have e : x * (1 - c / x) = x - c := by field_simp
  rw [e] at this; linarith

lemma s07_logs : -(2.65927:ℝ) ≤ log 0.07 ∧ log 0.07 ≤ -2.65925 ∧ -(0.07258:ℝ) ≤ log 0.93 ∧ log 0.93 ≤ -0.07257 ∧
    -(0.93321:ℝ) ≤ log 0.3933 ∧ log 0.3933 ≤ -0.93318 ∧ -(0.49974:ℝ) ≤ log 0.6067 ∧ log 0.6067 ≤ -0.49972 ∧
    -(2.81342:ℝ) ≤ log 0.06 ∧ log 0.06 ≤ -2.81340 ∧ -(0.06188:ℝ) ≤ log 0.94 ∧ log 0.94 ≤ -0.06187 ∧
    -(0.51083:ℝ) ≤ log 0.6 ∧ log 0.6 ≤ -0.51082 ∧ -(0.91630:ℝ) ≤ log 0.4 ∧ log 0.4 ≤ -0.91628 ∧
    -(1.96612:ℝ) ≤ log 0.14 ∧ log 0.14 ≤ -1.96611 := by
  have l2 := log_two_lt_d9
  have l2' := log_two_gt_d9
  have key : ∀ (y x : ℝ) (k : ℕ), y * 2 ^ k = 1 - x → 0 < y → log y = log (1 - x) - k * log 2 := by
    intro y x k e y0
    rw [← e, log_mul y0.ne' (by positivity), log_pow]; ring
  have e7 := key 0.07 (-0.12) 4 (by norm_num) (by norm_num)
  have e93 := key 0.93 0.07 0 (by norm_num) (by norm_num)
  have e39 := key 0.3933 0.2134 1 (by norm_num) (by norm_num)
  have e60 := key 0.6067 (-0.2134) 1 (by norm_num) (by norm_num)
  have e6 := key 0.06 0.04 4 (by norm_num) (by norm_num)
  have e94 := key 0.94 0.06 0 (by norm_num) (by norm_num)
  have e6' := key 0.6 (-0.2) 1 (by norm_num) (by norm_num)
  have e4 := key 0.4 0.2 1 (by norm_num) (by norm_num)
  have e14 := key 0.14 (-0.12) 3 (by norm_num) (by norm_num)
  have a := s07_log (x := -0.12) (by norm_num [abs_of_nonpos]) 6
  have b := s07_log (x := 0.07) (by norm_num [abs_of_nonneg]) 5
  have c := s07_log (x := 0.2134) (by norm_num [abs_of_nonneg]) 9
  have d := s07_log (x := -0.2134) (by norm_num [abs_of_nonpos]) 9
  have f := s07_log (x := 0.04) (by norm_num [abs_of_nonneg]) 5
  have g := s07_log (x := 0.06) (by norm_num [abs_of_nonneg]) 5
  have h := s07_log (x := -0.2) (by norm_num [abs_of_nonpos]) 9
  have i := s07_log (x := 0.2) (by norm_num [abs_of_nonneg]) 9
  norm_num [Finset.sum_range_succ, abs_of_nonneg, abs_of_nonpos] at a b c d f g h i e7 e93 e39 e60 e6 e94 e6' e4 e14
  norm_num
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    linarith [a.1, a.2, b.1, b.2, c.1, c.2, d.1, d.2, f.1, f.2, g.1, g.2, h.1, h.2, i.1, i.2]

lemma s07_dlow {n b : ℝ} (n0 : 0.06 ≤ n) (n1 : n ≤ 0.07) (b0 : 0 < b) (b7 : b < 0.07) :
    0.258 + 1.60 * (0.07 - n) + 0.16 * (0.07 - b) ≤ ps_D n b 0.4 := by
  have L := s07_logs
  have W := s07_W4 b0 b7
  have hn : 0 < n := by linarith
  have hn1 : 0 < 1 - n := by linarith
  set w := ps_Wf b 0.4 with hw
  have w0 : 0 < w := by linarith [W.1]
  have w1 : 0 < 1 - w := by linarith [W.2]
  set t := 0.07 - n with ht
  set x := 0.07 - b with hx
  have t0 : 0 ≤ t := by linarith
  have t1 : t ≤ 0.01 := by linarith
  have x0 : 0 ≤ x := by linarith
  have x7 : x ≤ 0.07 := by linarith
  have lw : log 0.3933 ≤ log w := log_le_log (by norm_num) W.1
  have lw1 : log (1 - w) ≤ log 0.6067 := log_le_log w1 (by linarith [W.1])
  have Ψ : 0.2764 + 2.15 * t ≤ n * log (n / w) + (1 - n) * log ((1 - n) / (1 - w)) := by
    have a := s07_tan hn (show (0:ℝ) < 0.07 by norm_num)
    have b' := s07_tan hn1 (show (0:ℝ) < 0.93 by norm_num)
    rw [log_div hn.ne' w0.ne', log_div hn1.ne' w1.ne']
    have c1 : log w ≤ log 0.3933 + (w - 0.3933) / 0.3933 := by
      have := log_le_sub_one_of_pos (div_pos w0 (show (0:ℝ) < 0.3933 by norm_num))
      rw [log_div w0.ne' (by norm_num)] at this
      have e : w / 0.3933 - 1 = (w - 0.3933) / 0.3933 := by ring
      linarith
    have c2 : log (1 - w) ≤ log 0.6067 - (w - 0.3933) / 0.6067 := by
      have := log_le_sub_one_of_pos (div_pos w1 (show (0:ℝ) < 0.6067 by norm_num))
      rw [log_div w1.ne' (by norm_num)] at this
      have e : (1 - w) / 0.6067 - 1 = -((w - 0.3933) / 0.6067) := by ring
      linarith
    have d1 := mul_le_mul_of_nonneg_left c1 hn.le
    have d2 := mul_le_mul_of_nonneg_left c2 hn1.le
    have key : n * ((w - 0.3933) / 0.3933) ≤ (1 - n) * ((w - 0.3933) / 0.6067) := by
      have h : 0 ≤ w - 0.3933 := by linarith [W.1]
      have : n / 0.3933 ≤ (1 - n) / 0.6067 := by
        rw [div_le_div_iff₀ (by norm_num) (by norm_num)]; linarith
      have := mul_le_mul_of_nonneg_left this h
      calc _ = (w - 0.3933) * (n / 0.3933) := by ring
        _ ≤ (w - 0.3933) * ((1 - n) / 0.6067) := this
        _ = _ := by ring
    have e1 := mul_le_mul_of_nonneg_left (show (-2.65927:ℝ) ≤ log 0.07 by linarith [L.1]) hn.le
    have e2 := mul_le_mul_of_nonneg_left (show (-0.07258:ℝ) ≤ log 0.93 by linarith [L.2.2.1]) hn1.le
    have e3 := mul_le_mul_of_nonneg_left (show log 0.3933 ≤ -0.93318 by linarith [L.2.2.2.2.2.1]) hn.le
    have e4 := mul_le_mul_of_nonneg_left (show log 0.6067 ≤ -0.49972 by linarith [L.2.2.2.2.2.2.2.1]) hn1.le
    linarith
  have m0 : 0 ≤ 1 - b := by linarith
  have D0 : 0.257 + 0.22 * x + 1.9 * t ≤ (1 - b) * (n * log (n / w) + (1 - n) * log ((1 - n) / (1 - w))) := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left Ψ m0)
    rw [show 1 - b = 0.93 + x by rw [hx]; ring]
    nlinarith only [t0, x0, mul_nonneg t0 x0]
  have D00 : 0 ≤ (1 - b) * (n * log (n / w) + (1 - n) * log ((1 - n) / (1 - w))) := by linarith
  have F : 1.00702 - 0.102 * t - 0.109 * x ≤ (1 - b + 4 * b * n / 3) / (1 - b) := by
    rw [le_div_iff₀ (by linarith), show b = 0.07 - x by rw [hx]; ring, show n = 0.07 - t by rw [ht]; ring]
    nlinarith only [t0, x0, t1, x7, mul_nonneg t0 x0, mul_nonneg x0 x0, mul_nonneg (mul_nonneg x0 x0) t0,
      mul_nonneg x0 (sub_nonneg.2 x7), mul_nonneg t0 (sub_nonneg.2 t1)]
  have F0 : 0 ≤ 1.00702 - 0.102 * t - 0.109 * x := by linarith
  have e : ps_D n b 0.4 = (1 - b + 4 * b * n / 3) / (1 - b) *
      ((1 - b) * (n * log (n / w) + (1 - n) * log ((1 - n) / (1 - w)))) := by
    rw [ps_D, ← hw]
    have : 1 - b ≠ 0 := by linarith
    field_simp
  rw [e]
  refine le_trans ?_ (mul_le_mul F D0 (by linarith) (F0.trans F))
  nlinarith only [t0, x0, t1, x7, mul_nonneg t0 x0, mul_nonneg x0 (sub_nonneg.2 x7), mul_nonneg t0 (sub_nonneg.2 t1)]

lemma s07_dup {n b : ℝ} (n0 : 0.06 ≤ n) (n1 : n ≤ 0.07) (b0 : 0 < b) (b7 : b < 0.07) :
    ps_D n b 0.4 ≤ 0.31 := by
  have L := s07_logs
  have W := s07_W4 b0 b7
  have hn : 0 < n := by linarith
  have hn1 : 0 < 1 - n := by linarith
  set w := ps_Wf b 0.4 with hw
  have w0 : 0 < w := by linarith [W.1]
  have w1 : 0 < 1 - w := by linarith [W.2]
  have lw : log 0.3933 ≤ log w := log_le_log (by norm_num) W.1
  have lw1 : log 0.6 ≤ log (1 - w) := log_le_log (by norm_num) (by linarith [W.2])
  have Ψ : n * log (n / w) + (1 - n) * log ((1 - n) / (1 - w)) ≤ 0.31 := by
    rw [log_div hn.ne' w0.ne', log_div hn1.ne' w1.ne']
    have c1 : log n ≤ log 0.06 + (n - 0.06) / 0.06 := by
      have := log_le_sub_one_of_pos (div_pos hn (show (0:ℝ) < 0.06 by norm_num))
      rw [log_div hn.ne' (by norm_num)] at this
      have e : n / 0.06 - 1 = (n - 0.06) / 0.06 := by ring
      linarith
    have c2 : log (1 - n) ≤ log 0.94 - (n - 0.06) / 0.94 := by
      have := log_le_sub_one_of_pos (div_pos hn1 (show (0:ℝ) < 0.94 by norm_num))
      rw [log_div hn1.ne' (by norm_num)] at this
      have e : (1 - n) / 0.94 - 1 = -((n - 0.06) / 0.94) := by ring
      linarith
    have d1 := mul_le_mul_of_nonneg_left c1 hn.le
    have d2 := mul_le_mul_of_nonneg_left c2 hn1.le
    have e1 := mul_le_mul_of_nonneg_left (show log 0.06 ≤ -2.81340 by linarith [L.2.2.2.2.2.2.2.2.2.1]) hn.le
    have e2 := mul_le_mul_of_nonneg_left (show log 0.94 ≤ -0.06187 by linarith [L.2.2.2.2.2.2.2.2.2.2.2.1]) hn1.le
    have e3 := mul_le_mul_of_nonneg_left (show -(0.93321:ℝ) ≤ log w by linarith [L.2.2.2.2.1]) hn.le
    have e4 := mul_le_mul_of_nonneg_left (show -(0.51083:ℝ) ≤ log (1 - w) by linarith [L.2.2.2.2.2.2.2.2.2.2.2.2.1]) hn1.le
    have q : n * ((n - 0.06) / 0.06) - (1 - n) * ((n - 0.06) / 0.94) = (n - 0.06) + (n - 0.06) ^ 2 * (1 / 0.06 + 1 / 0.94) - (n - 0.06) := by
      ring
    nlinarith only [d1, d2, e1, e2, e3, e4, q, mul_nonneg (sub_nonneg.2 n0) (sub_nonneg.2 n1), n0, n1]
  have Ψ0 : 0 ≤ n * log (n / w) + (1 - n) * log ((1 - n) / (1 - w)) := by
    have a := mul_le_mul_of_nonneg_left (one_sub_inv_le_log_of_pos (div_pos hn w0)) hn.le
    have b' := mul_le_mul_of_nonneg_left (one_sub_inv_le_log_of_pos (div_pos hn1 w1)) hn1.le
    have e1 : n * (1 - (n / w)⁻¹) = n - w := by rw [inv_div]; field_simp
    have e2 : (1 - n) * (1 - ((1 - n) / (1 - w))⁻¹) = w - n := by
      rw [inv_div]; have := hn1.ne'; field_simp; ring
    linarith
  have f1 : 1 - b + 4 * b * n / 3 ≤ 1 := by nlinarith only [b0, n1]
  have f0 : 0 ≤ 1 - b + 4 * b * n / 3 := by nlinarith only [b0, b7, n0]
  rw [ps_D, ← hw]
  have := mul_le_mul f1 Ψ Ψ0 zero_le_one
  linarith

lemma s07_Astar {n b : ℝ} (n0 : 0.06 ≤ n) (n1 : n ≤ 0.07) (b0 : 0 < b) (b7 : b < 0.07) :
    0.892 ≤ exp (n / (1 - b) * (0.635 * log 0.4 + (1 - 0.635) * log (n * (2 * n) ^ (-b)))) := by
  have L := s07_logs
  have hn : 0 < n := by linarith
  have h2 : 0 < 2 * n := by linarith
  have m : 0 < 1 - b := by linarith
  have lz : log (n * (2 * n) ^ (-b)) = log n - b * log (2 * n) := by
    rw [log_mul hn.ne' (rpow_pos_of_pos h2 _).ne', log_rpow h2]; ring
  rw [lz]
  set c0 := -(0.635 * log 0.4) - 0.365 * log n with hc0
  set c1 := -(0.365 * log (2 * n)) with hc1
  have eq : 0.635 * log 0.4 + (1 - 0.635) * (log n - b * log (2 * n)) = -(c0 - b * c1) := by
    rw [hc0, hc1]; ring
  rw [eq]
  have l2 : log (2 * n) ≤ log 0.14 := log_le_log h2 (by linarith)
  have l2' : log 0.12 ≤ log (2 * n) := log_le_log (by norm_num) (by linarith)
  have ln : log n ≤ log 0.07 := log_le_log hn n1
  have ln' : log 0.06 ≤ log n := log_le_log (by norm_num) n0
  have e2 : log (2 * n) = log 2 + log n := log_mul two_ne_zero hn.ne'
  have c1p : 0 ≤ c1 := by rw [hc1]; linarith [L.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2]
  have cd : c1 ≤ c0 := by rw [hc0, hc1]; linarith [L.2.1, L.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, log_two_gt_d9]
  -- increase `b` to `.07`
  have s1 : n / (1 - b) * (c0 - b * c1) ≤ n / 0.93 * (c0 - 0.07 * c1) := by
    rw [div_mul_eq_mul_div, div_mul_eq_mul_div, div_le_div_iff₀ m (by norm_num)]
    have := mul_le_mul_of_nonneg_left cd (show 0 ≤ 0.07 - b by linarith)
    have := mul_le_mul_of_nonneg_left this hn.le
    linarith
  -- and `n` to `.07`
  have s2 : n * (c0 - 0.07 * c1) ≤ 0.11310 * 0.93 := by
    have t := s07_tan hn (show (0:ℝ) < 0.07 by norm_num)
    have e : n * (c0 - 0.07 * c1) = n * (-(0.635 * log 0.4) + 0.07 * 0.365 * log 2) - 0.33945 * (n * log n) := by
      rw [hc0, hc1, e2]; ring
    rw [e]
    have q1 := mul_le_mul_of_nonneg_left (show -log 0.4 ≤ 0.91630 by linarith [L.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1]) hn.le
    have q2 := mul_le_mul_of_nonneg_left log_two_lt_d9.le hn.le
    have q3 := mul_le_mul_of_nonneg_left (show (-2.65927:ℝ) ≤ log 0.07 by linarith [L.1]) hn.le
    linarith
  have s3 : n / (1 - b) * (c0 - b * c1) ≤ 0.11310 := by
    refine s1.trans ?_
    rw [div_mul_eq_mul_div, div_le_iff₀ (by norm_num)]; exact s2
  have e892 : log 0.892 ≤ -0.11428 := by
    have := (s07_log (x := 0.108) (by norm_num [abs_of_nonneg]) 5).2
    norm_num [Finset.sum_range_succ, abs_of_nonneg] at this ⊢; linarith
  calc (0.892:ℝ) = exp (log 0.892) := (exp_log (by norm_num)).symm
    _ ≤ _ := exp_le_exp.2 (by rw [mul_neg]; linarith)
/-- `n <= z = n (2n)^{-b} <= .0813` -/
lemma s07_z {n b : ℝ} (n0 : 0.06 ≤ n) (n1 : n ≤ 0.07) (b0 : 0 < b) (b7 : b < 0.07) :
    n ≤ n * (2 * n) ^ (-b) ∧ n * (2 * n) ^ (-b) ≤ 0.0813 := by
  have hn : 0 < n := by linarith
  have h2 : 0 < 2 * n := by linarith
  refine ⟨le_mul_of_one_le_right hn.le (one_le_rpow_of_pos_of_le_one_of_nonpos h2 (by linarith) (by linarith)), ?_⟩
  have l : -(2.1203:ℝ) ≤ log 0.12 := by
    have e : log 0.12 = log (1 - 0.04) - 3 * log 2 := by
      have : (1:ℝ) - 0.04 = 0.12 * 2 ^ 3 := by norm_num
      rw [this, log_mul (by norm_num) (by norm_num), log_pow]; push_cast; ring
    have := (s07_log (x := 0.04) (by norm_num [abs_of_nonneg]) 4).1
    have := log_two_lt_d9
    norm_num [Finset.sum_range_succ, abs_of_nonneg] at *; linarith
  have l2 : log 0.12 ≤ log (2 * n) := log_le_log (by norm_num) (by linarith)
  have l3 : log (2 * n) ≤ 0 := log_nonpos h2.le (by linarith)
  have p : log (2 * n) * -b ≤ 0.14843 := by
    have := mul_le_mul (show -log (2 * n) ≤ 2.1203 by linarith) b7.le b0.le (by norm_num)
    linarith
  have q : exp (0.14843:ℝ) ≤ 1.161 := by
    have := exp_bound' (x := 0.14843) (by norm_num) (by norm_num) (n := 4) (by norm_num)
    norm_num [Finset.sum_range_succ, Nat.factorial] at this ⊢; linarith
  have : (2 * n) ^ (-b) ≤ 1.161 := by
    rw [rpow_def_of_pos h2]; exact (exp_le_exp.2 p).trans q
  have := mul_le_mul n1 this (rpow_pos_of_pos h2 _).le (by norm_num : (0:ℝ) ≤ 0.07)
  linarith

lemma s07_l65 : 1.87180 ≤ log 6.5 ∧ log 6.5 ≤ 1.87181 := by
  have e : log 6.5 = log (1 - 0.1875) + 3 * log 2 := by
    have : (6.5:ℝ) = (1 - 0.1875) * 2 ^ 3 := by norm_num
    rw [this, log_mul (by norm_num) (by norm_num), log_pow]; push_cast; ring
  have h := s07_log (x := 0.1875) (by norm_num [abs_of_nonneg]) 8
  have := log_two_lt_d9
  have := log_two_gt_d9
  norm_num [Finset.sum_range_succ, abs_of_nonneg] at h
  constructor <;> linarith [h.1, h.2]

lemma s07_l196 : 1.152679 ≤ log (19 / 6) ∧ log (19 / 6) ≤ 1.152681 := by
  have e : log (19 / 6) = log (1 - 0.2083333333333333333333) + 2 * log 2 + log (1 - 0) ∨ True := Or.inr trivial
  have e : log (19 / 6) = log (1 - 5 / 24) + 2 * log 2 := by
    have : (19 / 6:ℝ) = (1 - 5 / 24) * 2 ^ 2 := by norm_num
    rw [this, log_mul (by norm_num) (by norm_num), log_pow]; push_cast; ring
  have h := s07_log (x := 5 / 24) (by norm_num [abs_of_nonneg]) 10
  have := log_two_lt_d9
  have := log_two_gt_d9
  norm_num [Finset.sum_range_succ, abs_of_nonneg] at h
  constructor <;> linarith [h.1, h.2]

/-- the two integrals of ASCENT-94 (3): `I_p < .023`, `I_1 > .037` -/
lemma s07_ints :
    let l := log (0.39 / 0.06); let lω := log (0.19 / 0.06)
    let Ip := (0.19 * lω ^ 2 - 2 * (0.19 * (lω - 1) + 0.06)) / l ^ 2
    let I1 := 2 * 0.06 * (exp l * (l - 1) + 1) / l ^ 2 - 0.19
    0 ≤ Ip ∧ Ip ≤ 0.023 ∧ 0.037 ≤ I1 := by
  intro l lω Ip I1
  have el : l = log 6.5 := by simp only [l]; norm_num
  have eω : lω = log (19 / 6) := by simp only [lω]; norm_num
  have e65 : exp l = 6.5 := by rw [el, exp_log (by norm_num)]
  have a := s07_l65
  have c := s07_l196
  rw [← el] at a
  rw [← eω] at c
  have l2 : 0 < l ^ 2 := by nlinarith only [a.1]
  have lu : l ^ 2 ≤ 3.50368 := by nlinarith only [a.1, a.2]
  have ll : 3.50363 ≤ l ^ 2 := by nlinarith only [a.1, a.2]
  have sq1 : 1.32866 ≤ lω ^ 2 := by nlinarith only [c.1, c.2]
  have sq2 : lω ^ 2 ≤ 1.32868 := by nlinarith only [c.1, c.2]
  have nl : 0.0743 ≤ 0.19 * lω ^ 2 - 2 * (0.19 * (lω - 1) + 0.06) := by linarith only [c.2, sq1]
  have nu : 0.19 * lω ^ 2 - 2 * (0.19 * (lω - 1) + 0.06) ≤ 0.0745 := by linarith only [c.1, sq2]
  refine ⟨div_nonneg (by linarith) l2.le, ?_, ?_⟩
  · simp only [Ip]; rw [div_le_iff₀ l2]; linarith only [nu, ll]
  · simp only [I1]
    rw [e65, le_sub_iff_add_le, le_div_iff₀ l2]
    linarith only [a.1, lu]

lemma s07_G1 {b r z K : ℝ} (hb : 0 < b) (b7 : b < 0.07) (r0 : 0.06 ≤ r) (r1 : r ≤ 0.07 / 0.93)
    (z6 : 0.06 ≤ z) (z8 : z ≤ 0.0813) (K1 : K ≤ 0.444) (K0 : 0 ≤ K) : (1 - r + 2.25 * b) * K < z ^ r := by
  have zr : 0.75 ≤ z ^ r := by
    have z0 : 0 < z := by linarith
    have l : -(2.82:ℝ) ≤ log z := by
      have e : log 0.06 = log (1 - 0.04) - 4 * log 2 := by
        have : (1:ℝ) - 0.04 = 0.06 * 2 ^ 4 := by norm_num
        rw [this, log_mul (by norm_num) (by norm_num), log_pow]; push_cast; ring
      have := (s07_log (x := 0.04) (by norm_num [abs_of_nonneg]) 4).1
      have := log_two_lt_d9
      have l06 : -(2.82:ℝ) ≤ log 0.06 := by norm_num [Finset.sum_range_succ, abs_of_nonneg] at *; linarith
      exact l06.trans (log_le_log (by norm_num) z6)
    have lz : log z ≤ 0 := log_nonpos z0.le (by linarith)
    have rr : 0 ≤ r := le_trans (by norm_num) r0
    have := mul_le_mul (show -log z ≤ 2.82 by linarith) r1 rr (by norm_num)
    rw [rpow_def_of_pos z0]
    have := add_one_le_exp (log z * r)
    norm_num at *; linarith
  have le1 : 1 - r + 2.25 * b ≤ 1.1 := by linarith
  have p1 : (1 - r + 2.25 * b) * K ≤ 1.1 * 0.444 := mul_le_mul le1 K1 K0 (by norm_num)
  have n75 : (1.1:ℝ) * 0.444 < 0.75 := by norm_num
  exact lt_of_le_of_lt p1 (lt_of_lt_of_le n75 zr)

lemma s07_G2 {K Q h Ip I1 : ℝ} (hh : h ≤ 0.44) (Q0 : 0.2775 ≤ Q) (K1 : K ≤ 0.444) (i0 : 0 ≤ Ip) (i1 : Ip ≤ 0.023)
    (i2 : 0.037 ≤ I1) : K * Ip ≤ Q * exp (-h) * (Ip + I1) := by
  have e44 : exp (0.44:ℝ) ≤ 1.5528 := by
    have := exp_bound' (x := 0.44) (by norm_num) (by norm_num) (n := 6) (by norm_num)
    norm_num [Finset.sum_range_succ, Nat.factorial] at this ⊢; linarith
  have e1 : exp (-(0.44:ℝ)) ≤ exp (-h) := exp_le_exp.2 (by linarith)
  have e2 : K ≤ 2.5 * Q * exp (-(0.44:ℝ)) := by
    rw [exp_neg, ← div_eq_mul_inv, le_div_iff₀ (exp_pos _)]
    have := mul_le_mul K1 e44 (exp_pos _).le (by norm_num : (0:ℝ) ≤ 0.444)
    linarith
  have Q1 : 0 ≤ Q := by linarith
  have e3 : K ≤ 2.5 * Q * exp (-h) := e2.trans (mul_le_mul_of_nonneg_left e1 (by linarith))
  have e4 := mul_le_mul_of_nonneg_right e3 i0
  have e5 : 2.5 * Ip ≤ Ip + I1 := by linarith
  have e6 := mul_le_mul_of_nonneg_left e5 (mul_nonneg Q1 (exp_pos (-h)).le)
  linarith

lemma s07_G3 {n b d c C Q K A : ℝ} (hn1 : n ≤ 0.07) (hn : 0.06 ≤ n) (hb : 0 < b) (x0 : 0.07 - n ≤ 0.07 - b)
    (hQ : Q = 0.282 + 0.35 * (0.07 - b) - 0.45 * (0.07 - n)) (hK : K = 0.440 + 0.40 * (0.07 - n))
    (c1 : 0 < c) (c0 : 0.801 ≤ c) (cu : c ≤ 0.801025 + 2.8425 * (0.07 - b))
    (Cu : C ≤ 1.053 + 1.08 * (0.07 - n) - 1.74 * (0.07 - b)) (Cu' : C ≤ 1.053) (C0 : 0 ≤ C)
    (dl : 0.258 + 1.60 * (0.07 - n) + 0.16 * (0.07 - b) ≤ d) (du : d ≤ 0.31) (d0 : 0 ≤ d) (As : 0.892 ≤ A) :
    (K - Q) * (c + C ^ 2 * d ^ 2 / (12 * c)) < d * (A - C * (K + Q) / 2) := by
  have t0 : 0 ≤ 0.07 - n := by linarith
  have t1 : 0.07 - n ≤ 0.01 := by linarith
  have Aval : (0.07 - n) ≤ 0.07 - b := x0
  have x1 : 0 ≤ 0.07 - b := by linarith
  set t := 0.07 - n with ht
  set x := 0.07 - b with hx
  have KQ : K - Q = 0.158 + 0.85 * t - 0.35 * x := by
    rw [hK, hQ, ht, hx]; ring
  have KQs : (K + Q) / 2 = 0.361 + 0.175 * x - 0.025 * t := by
    rw [hK, hQ, ht, hx]; ring
  have LHS : c + C ^ 2 * d ^ 2 / (12 * c) ≤ 0.813 + 2.85 * x := by
    have a1 : C ^ 2 * d ^ 2 ≤ 1.053 ^ 2 * 0.31 ^ 2 :=
      mul_le_mul (pow_le_pow_left₀ C0 Cu' 2) (pow_le_pow_left₀ d0 du 2) (sq_nonneg _) (by norm_num)
    have a2 : C ^ 2 * d ^ 2 / (12 * c) ≤ 0.011092 := by
      rw [div_le_iff₀ (by linarith)]; linarith
    linarith
  have RHS : 0.510 + 0.44 * x - 0.37 * t
      ≤ A - C * (K + Q) / 2 := by
    have k0 : 0 ≤ 0.361 + 0.175 * x - 0.025 * t := by linarith
    have := mul_le_mul_of_nonneg_right Cu k0
    have q2 : C * (K + Q) / 2 = C * (0.361 + 0.175 * x - 0.025 * t) := by
      rw [← KQs]; ring
    rw [q2]
    nlinarith only [this, As, t0, x1, Aval, t1, mul_nonneg x1 (sub_nonneg.2 Aval), sq_nonneg t]
  rw [KQ]
  have KQ0 : 0 ≤ 0.158 + 0.85 * t - 0.35 * x := by linarith
  have R0 : 0 ≤ 0.510 + 0.44 * x - 0.37 * t := by linarith
  refine lt_of_le_of_lt (mul_le_mul_of_nonneg_left LHS KQ0) (lt_of_lt_of_le ?_ (mul_le_mul dl RHS R0 d0))
  have x7 : x ≤ 0.07 := by linarith
  nlinarith only [t0, x1, Aval, t1, x7, mul_nonneg x1 (sub_nonneg.2 x7), mul_nonneg t0 (sub_nonneg.2 t1),
    mul_nonneg x1 (sub_nonneg.2 t1)]

lemma s07_num {n b r z d c C Q K : ℝ} (hn : 0.06 ≤ n) (hn1 : n ≤ 0.07) (hb : 0 < b) (b7 : b < 0.07) (x0 : n ≥ b)
    (hr : r = n / (1 - b)) (hz : z = n * (2 * n) ^ (-b)) (hd : d = ps_D n b 0.4) (hc : c = (1 - 1.5 * b) ^ 2)
    (hC : C = 1 - r + 2.25 * b * (1 - 0.19)) (hQ : Q = 0.282 + 0.35 * (0.07 - b) - 0.45 * (0.07 - n))
    (hK : K = 0.440 + 0.40 * (0.07 - n)) :
    (1 - r + 2.25 * b) * K < z ^ r ∧ K * ((0.19 * log (0.19 / 0.06) ^ 2 - 2 * (0.19 * (log (0.19 / 0.06) - 1) + 0.06)) / log (0.39 / 0.06) ^ 2) ≤ Q * exp (-(C * d / c)) * (((0.19 * log (0.19 / 0.06) ^ 2 - 2 * (0.19 * (log (0.19 / 0.06) - 1) + 0.06)) / log (0.39 / 0.06) ^ 2) + (2 * 0.06 * (exp (log (0.39 / 0.06)) * (log (0.39 / 0.06) - 1) + 1) / log (0.39 / 0.06) ^ 2 - 0.19)) ∧ C * d / c ≤ 0.44 ∧
    (K - Q) * (c + C ^ 2 * d ^ 2 / (12 * c)) < d * (exp (r * (0.635 * log 0.4 + (1 - 0.635) * log z)) - C * (K + Q) / 2) := by
  have m : 0 < 1 - b := by linarith
  have W := s07_W4 hb b7
  have Z := s07_z hn hn1 hb b7
  rw [← hz] at Z
  have t0 : 0 ≤ 0.07 - n := by linarith
  have x0 : 0.07 - n ≤ 0.07 - b := by linarith
  have Q0 : 0.2775 ≤ Q := by rw [hQ]; linarith
  have r0 : 0.06 / 1 ≤ r := hr ▸ div_le_div₀ (by linarith) hn m (by linarith)
  have r1 : r ≤ 0.07 / 0.93 := hr ▸ div_le_div₀ (by norm_num) hn1 (by norm_num) (by linarith)
  have rl : 0.07 / 0.93 - (0.07 - n) / 0.93 - 0.07 * (0.07 - b) / 0.93 ^ 2 ≤ r := by
    rw [hr, le_div_iff₀ m]
    have e : n - (0.07 / 0.93 - (0.07 - n) / 0.93 - 0.07 * (0.07 - b) / 0.93 ^ 2) * (1 - b)
        = (0.07 - n) * (0.07 - b) / 0.93 + 0.07 * (0.07 - b) ^ 2 / 0.93 ^ 2 := by ring
    have p1 : 0 ≤ (0.07 - n) * (0.07 - b) / 0.93 :=
      div_nonneg (mul_nonneg t0 (by linarith)) (by norm_num)
    have p2 : 0 ≤ 0.07 * (0.07 - b) ^ 2 / 0.93 ^ 2 :=
      div_nonneg (mul_nonneg (by norm_num) (sq_nonneg _)) (by norm_num)
    linarith only [e, p1, p2]
  have c0 : 0.801 ≤ c := by rw [hc]; nlinarith only [b7, hb]
  have cu : c ≤ 0.801025 + 2.8425 * (0.07 - b) := by
    rw [hc]; nlinarith only [mul_nonneg (show (0:ℝ) ≤ 0.07 - b by linarith) hb.le]
  have Cu : C ≤ 1.053 + 1.08 * (0.07 - n) - 1.74 * (0.07 - b) := by
    have x1 : 0 ≤ 0.07 - b := by linarith
    have e : (0.07:ℝ) / 0.93 - (0.07 - n) / 0.93 - 0.07 * (0.07 - b) / 0.93 ^ 2
        = 0.07 / 0.93 - (1 / 0.93) * (0.07 - n) - (0.07 / 0.93 ^ 2) * (0.07 - b) := by ring
    rw [e] at rl
    norm_num at rl t0 x1 ⊢
    rw [hC]; linarith
  have Cu' : C ≤ 1.053 := by linarith
  have C0 : 0 ≤ C := by rw [hC]; norm_num at r1; linarith
  have Wv : ps_Wf b 0.4 < 1 := by linarith
  -- `d`
  have dfac : 0 ≤ 1 - b + 4 * b * n / 3 := by nlinarith only [hb, b7, hn]
  have dfac1 : 1 - b + 4 * b * n / 3 ≤ 1 := by nlinarith only [hb, hn1]
  have dl : 0.258 + 1.60 * (0.07 - n) + 0.16 * (0.07 - b) ≤ d := hd ▸ s07_dlow hn hn1 hb (by linarith)
  have du : d ≤ 0.31 := hd ▸ s07_dup hn hn1 hb (by linarith)
  have d0 : 0 ≤ d := by linarith
  have c1 : 0 < c := by linarith
  have hh : C * d / c ≤ 0.44 := by
    rw [div_le_iff₀ c1]
    have := mul_le_mul Cu' du d0 (by norm_num : (0:ℝ) ≤ 1.053)
    linarith
  have hh0 : 0 ≤ C * d / c := div_nonneg (mul_nonneg C0 d0) c1.le
  -- `A_*`
  have As : 0.892 ≤ exp (r * (0.635 * log 0.4 + (1 - 0.635) * log z)) := hz ▸ hr ▸ s07_Astar hn hn1 hb (by linarith)
  have K1 : K ≤ 0.444 := by rw [hK]; linarith
  have K0 : 0 ≤ K := by rw [hK]; linarith only [hn1]
  have hw1 : (0.39:ℝ) ≤ ps_Wf b 0.4 := by linarith [W.1]
  have i := s07_ints
  simp only at i
  obtain ⟨i0, i1, i2⟩ := i
  have r0' : (0.06:ℝ) ≤ r := by rw [div_one] at r0; exact r0
  refine ⟨s07_G1 hb b7 r0' r1 (hn.trans Z.1) Z.2 K1 K0, s07_G2 hh Q0 K1 i0 i1 i2, hh, ?_⟩
  exact s07_G3 hn1 hn hb x0 hQ hK c1 c0 cu Cu Cu' C0 dl du d0 As

/-- ASCENT-94 (1), height -/
theorem s07_height {a b : ℝ} {φ : ℝ → ℝ} (hb : 0 < b) (hab : b < a) (hs : a + b < 1) (h : 0.93 ≤ a) (h' : a ≤ 0.94)
    (p : Pr a b φ) : ∀ t, 0.4 ≤ Pp a b (dens φ) t → Qp a b (dens φ) t ≤ s07_Q a b := by
  have hn : 0.06 ≤ 1 - a := by linarith
  have hn1 : 1 - a ≤ 0.07 := by linarith
  have b7 : b < 0.07 := by linarith
  have bn : 1 - a ≥ b := by linarith
  have W := s07_W4 hb b7
  have Z := s07_z hn hn1 hb b7
  have N := s07_num (Q := s07_Q a b) hn hn1 hb b7 bn rfl rfl rfl rfl rfl (by rw [s07_Q]) rfl
  obtain ⟨N1, N2, N3, N4⟩ := N
  have Pz := ps_ascent_frozen hb hab hs p (v := 0.4) (Q := s07_Q a b) (K := 0.440 + 0.40 * (0.07 - (1 - a)))
    (μ := 0.635) (ω := 0.19) (ω0 := 0.06) (w1 := 0.39)
  simp only at Pz
  intro t ht
  refine Pz (by linarith) (by linarith [Z.2]) (by norm_num) (by linarith [W.2]) (by rw [s07_Q]; linarith)
    (by rw [s07_Q]; linarith) (by linarith) (by norm_num) hn (by norm_num) (by norm_num) (by norm_num)
    (by linarith [W.1]) (by norm_num) (s07_qK hb hab hs h h' p) N1 N2 (ps_mean44 N3) N4 t ht

end
end Smol1
