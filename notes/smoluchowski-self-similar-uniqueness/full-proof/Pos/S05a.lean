import Pos.Second
import Pos.Pass
/-! S05, ASCENT-END row one (PAPER.md 6691-6791). `n = 1-a ≤ .05`, `x = .05-b`, `t = .05-n`. -/
open MeasureTheory Set Filter Topology Real Bio.smoluchowski_self_similar_uniqueness
namespace Smol1
noncomputable section

/-! ## logarithm estimate -/
lemma s05_lg {x : ℝ} (x0 : 0 ≤ x) (x1 : x < 1) (n : ℕ) :
    -(∑ i ∈ Finset.range n, x ^ (i + 1) / (i + 1)) - x ^ (n + 1) / (1 - x) ≤ log (1 - x) ∧
    log (1 - x) ≤ -(∑ i ∈ Finset.range n, x ^ (i + 1) / (i + 1)) + x ^ (n + 1) / (1 - x) := by
  have h := abs_log_sub_add_sum_range_le (x := x) (by rw [abs_of_nonneg x0]; exact x1) n
  rw [abs_of_nonneg x0, abs_le] at h
  constructor <;> linarith [h.1, h.2]

lemma s05_l2 : 0.6931471 < log 2 ∧ log 2 < 0.6931472 :=
  ⟨lt_trans (by norm_num) log_two_gt_d9, lt_trans log_two_lt_d9 (by norm_num)⟩

lemma s05_l08 : -0.2231436 ≤ log 0.8 ∧ log 0.8 ≤ -0.2231435 := by
  have h := s05_lg (x := 0.2) (by norm_num) (by norm_num) 10
  norm_num [Finset.sum_range_succ] at h
  rw [show (0.8:ℝ) = 4/5 by norm_num]
  constructor <;> linarith [h.1, h.2]

lemma s05_l04 : -0.9162908 ≤ log 0.4 ∧ log 0.4 ≤ -0.9162905 := by
  have e : log 0.4 = log 0.8 - log 2 := by
    rw [← log_div (by norm_num) (by norm_num)]; norm_num
  obtain ⟨a, b⟩ := s05_l08; obtain ⟨c, d⟩ := s05_l2
  constructor <;> linarith

lemma s05_l005 : -2.9957324 ≤ log 0.05 ∧ log 0.05 ≤ -2.9957318 := by
  have e : log 0.05 = log 0.8 - 4 * log 2 := by
    have : log 0.05 = log (0.8 / 2 ^ 4) := by norm_num
    rw [this, log_div (by norm_num) (by norm_num), log_pow]; norm_num
  obtain ⟨a, b⟩ := s05_l08; obtain ⟨c, d⟩ := s05_l2
  constructor <;> linarith

/-- `x log (y/x) ≤ y - x` -/
lemma s05_xlog {x y : ℝ} (x0 : 0 < x) (y0 : 0 < y) : x * (log y - log x) ≤ y - x := by
  have h := log_le_sub_one_of_pos (div_pos y0 x0)
  rw [log_div y0.ne' x0.ne'] at h
  have := mul_le_mul_of_nonneg_left h x0.le
  have e : x * (y / x - 1) = y - x := by field_simp
  linarith

/-! ## the kernel ceiling `K(n) = (6n)^n (1-n)^{1-n} / 2` -/
def s05_g (n : ℝ) : ℝ := n * log 6 + n * log n + (1 - n) * log (1 - n)

lemma s05_Kexp {n : ℝ} (n0 : 0 < n) (n1 : n < 1) : (6 * n) ^ n * (1 - n) ^ (1 - n) = exp (s05_g n) := by
  rw [rpow_def_of_pos (by linarith), rpow_def_of_pos (by linarith), ← exp_add,
    log_mul (by norm_num) n0.ne']
  congr 1; unfold s05_g; ring

lemma s05_g_convex : ConvexOn ℝ (Icc (0:ℝ) 0.05) s05_g := by
  have h1 : ConvexOn ℝ (Icc (0:ℝ) 0.05) fun n : ℝ => n * log n :=
    Real.convexOn_mul_log.subset (fun x hx => hx.1) (convex_Icc _ _)
  have h2 : ConvexOn ℝ (Icc (0:ℝ) 0.05) fun n : ℝ => (1 - n) * log (1 - n) := by
    refine ⟨convex_Icc _ _, fun x hx y hy α β α0 β0 αβ => ?_⟩
    have := Real.convexOn_mul_log.2 (x := 1 - x) (y := 1 - y) (by simp; linarith [hx.2]) (by simp; linarith [hy.2]) α0 β0 αβ
    have e : α • (1 - x) + β • (1 - y) = 1 - (α • x + β • y) := by
      simp only [smul_eq_mul]; linear_combination αβ
    rwa [e] at this
  have h3 : ConvexOn ℝ (Icc (0:ℝ) 0.05) fun n : ℝ => n * log 6 :=
    ⟨convex_Icc _ _, fun x _ y _ α β _ _ _ => le_of_eq (by simp only [smul_eq_mul]; ring)⟩
  exact (h3.add h1).add h2

/-- `K(.05) ≤ .4485` -/
lemma s05_g05 : exp (s05_g 0.05) ≤ 0.897 := by
  rw [← le_log_iff_exp_le (by norm_num)]
  have e1 : s05_g 0.05 = 0.05 * log 0.3 + 0.95 * log 0.95 := by
    unfold s05_g
    rw [show (0.3:ℝ) = 6 * 0.05 by norm_num, log_mul (by norm_num : (6:ℝ) ≠ 0) (by norm_num : (0.05:ℝ) ≠ 0)]
    norm_num; ring
  have h3 : log 0.3 ≤ -1.2039 := by
    have e : log 0.3 = log (1 - 0.4) - log 2 := by
      rw [← log_div (by norm_num) (by norm_num)]; norm_num
    have h := (s05_lg (x := 0.4) (by norm_num) (by norm_num) 14).2
    norm_num [Finset.sum_range_succ] at h e
    linarith [s05_l2.1]
  have h4 : log 0.95 ≤ -0.05129 := by
    have h := (s05_lg (x := 0.05) (by norm_num) (by norm_num) 5).2
    norm_num [Finset.sum_range_succ] at h ⊢; linarith
  have h5 : -0.10871 ≤ log 0.897 := by
    have h := (s05_lg (x := 0.103) (by norm_num) (by norm_num) 6).1
    norm_num [Finset.sum_range_succ] at h ⊢; linarith
  rw [e1]; linarith

lemma s05_g05' : 0.896 ≤ exp (s05_g 0.05) := by
  rw [← log_le_iff_le_exp (by norm_num)]
  have e1 : s05_g 0.05 = 0.05 * log 0.3 + 0.95 * log 0.95 := by
    unfold s05_g
    rw [show (0.3:ℝ) = 6 * 0.05 by norm_num, log_mul (by norm_num : (6:ℝ) ≠ 0) (by norm_num : (0.05:ℝ) ≠ 0)]
    norm_num; ring
  have h3 : -1.20398 ≤ log 0.3 := by
    have e : log 0.3 = log (1 - 0.4) - log 2 := by
      rw [← log_div (by norm_num) (by norm_num)]; norm_num
    have h := (s05_lg (x := 0.4) (by norm_num) (by norm_num) 14).1
    norm_num [Finset.sum_range_succ] at h e
    linarith [s05_l2.2]
  have h4 : -0.051294 ≤ log 0.95 := by
    have h := (s05_lg (x := 0.05) (by norm_num) (by norm_num) 5).1
    norm_num [Finset.sum_range_succ] at h ⊢; linarith
  have h5 : log 0.896 ≤ -0.10981 := by
    have h := (s05_lg (x := 0.104) (by norm_num) (by norm_num) 6).2
    norm_num [Finset.sum_range_succ] at h ⊢; linarith
  rw [e1]; linarith

/-- `K(n) ≤ 1/2`, `0 ≤ K(n) - K(.05) ≤ 1.04 (.05 - n)` -/
lemma s05_Kn {n : ℝ} (n0 : 0 < n) (n1 : n ≤ 0.05) :
    exp (s05_g n) ≤ 1 ∧ exp (s05_g 0.05) ≤ exp (s05_g n) ∧
    exp (s05_g n) / 2 - exp (s05_g 0.05) / 2 ≤ 1.04 * (0.05 - n) := by
  have l6 : log 0.3 ≤ -1.2 := by
    have e : log 0.3 = log (1 - 0.4) - log 2 := by
      rw [← log_div (by norm_num) (by norm_num)]; norm_num
    have h := (s05_lg (x := 0.4) (by norm_num) (by norm_num) 14).2
    norm_num [Finset.sum_range_succ] at h e
    linarith [s05_l2.1]
  have hg : s05_g n ≤ 0 := by
    unfold s05_g
    have h1 : log (6 * n) ≤ 0 := log_nonpos (by linarith) (by linarith)
    rw [log_mul (by norm_num) n0.ne'] at h1
    have h2 : log (1 - n) ≤ 0 := log_nonpos (by linarith) (by linarith)
    nlinarith [mul_nonpos_of_nonneg_of_nonpos n0.le h1,
      mul_nonpos_of_nonneg_of_nonpos (show (0:ℝ) ≤ 1 - n by linarith) h2]
  have dec : s05_g 0.05 ≤ s05_g n := by
    have h1 := s05_xlog (x := n) (y := 0.05) n0 (by norm_num)
    have h2 := s05_xlog (x := 1 - n) (y := 0.95) (by linarith) (by norm_num)
    have e1 : log (0.05:ℝ) + log 6 - log 0.95 ≤ 0 := by
      have : log (0.05:ℝ) + log 6 = log 0.3 := by
        rw [← log_mul (by norm_num) (by norm_num)]; norm_num
      have h95 : -0.06 ≤ log 0.95 := by
        have h := (s05_lg (x := 0.05) (by norm_num) (by norm_num) 5).1
        norm_num [Finset.sum_range_succ] at h ⊢; linarith
      linarith
    have m := mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.2 n1) e1
    unfold s05_g
    rw [show (1:ℝ) - 0.05 = 0.95 by norm_num]
    nlinarith
  refine ⟨exp_le_one_iff.2 hg, exp_le_exp.2 dec, ?_⟩
  have w1 : 0 ≤ 1 - n / 0.05 := by rw [sub_nonneg, div_le_one (by norm_num)]; exact n1
  have w2 : 0 ≤ n / 0.05 := div_nonneg n0.le (by norm_num)
  have w3 : 1 - n / 0.05 + n / 0.05 = 1 := by ring
  have cv := s05_g_convex.2 (show (0:ℝ) ∈ Icc (0:ℝ) 0.05 from ⟨le_rfl, by norm_num⟩)
    (show (0.05:ℝ) ∈ Icc (0:ℝ) 0.05 from ⟨by norm_num, le_rfl⟩) w1 w2 w3
  have e : (1 - n / 0.05) • (0:ℝ) + (n / 0.05) • (0.05:ℝ) = n := by simp only [smul_eq_mul]; ring
  have g0 : s05_g 0 = 0 := by simp [s05_g]
  rw [e, g0] at cv
  simp only [smul_eq_mul, mul_zero, zero_add] at cv
  have cv2 := convexOn_exp.2 (mem_univ (0:ℝ)) (mem_univ (s05_g 0.05)) w1 w2 w3
  simp only [smul_eq_mul, mul_zero, zero_add, exp_zero, mul_one] at cv2
  have h := (exp_le_exp.2 cv).trans cv2
  have l := s05_g05'
  have t0 : 0 ≤ 0.05 - n := by linarith
  have key : exp (s05_g n) - exp (s05_g 0.05) ≤ (1 - n / 0.05) * (1 - exp (s05_g 0.05)) := by linarith
  have e2 : 1 - n / 0.05 = 20 * (0.05 - n) := by ring
  rw [e2] at key
  nlinarith [mul_le_mul_of_nonneg_left (show 1 - exp (s05_g 0.05) ≤ 0.104 by linarith)
    (show 0 ≤ 20 * (0.05 - n) by linarith)]

/-! ## section 1: the tables -/
/-- `W(.4) = .4 · .8^{b/m}` lies in `[.3953, .4]` -/
lemma s05_W4 {b : ℝ} (b0 : 0 ≤ b) (b1 : b ≤ 0.05) : 0.3953 ≤ ps_Wf b 0.4 ∧ ps_Wf b 0.4 ≤ 0.4 := by
  have e : ps_Wf b 0.4 = 0.4 * exp (log 0.8 * (b / (1 - b))) := by
    unfold ps_Wf; rw [rpow_def_of_pos (by norm_num)]; norm_num
  have c0 : 0 ≤ b / (1 - b) := div_nonneg b0 (by linarith)
  have c1 : b / (1 - b) ≤ 1 / 19 := by rw [div_le_iff₀ (by linarith)]; linarith
  obtain ⟨l1, l2⟩ := s05_l08
  have h : -(0.2231436 * (1/19)) ≤ log 0.8 * (b / (1 - b)) := by nlinarith [mul_le_mul_of_nonneg_left c1 (show (0:ℝ) ≤ 0.2231436 by norm_num), mul_le_mul_of_nonneg_right l1 c0]
  have h' := add_one_le_exp (log 0.8 * (b / (1 - b)))
  have h'' : exp (log 0.8 * (b / (1 - b))) ≤ 1 :=
    exp_le_one_iff.2 (mul_nonpos_of_nonpos_of_nonneg (by linarith) c0)
  rw [e]; constructor <;> linarith

/-- `D_0(N,N) ≥ .3094` and the `x`-derivative -/
lemma s05_D0x {b : ℝ} (b0 : 0 ≤ b) (b1 : b ≤ 0.05) :
    0.3093 + 0.22 * (0.05 - b) ≤
      (1 - b) * (0.05 * log (0.05 / ps_Wf b 0.4) + 0.95 * log (0.95 / (1 - ps_Wf b 0.4))) := by
  obtain ⟨w0, w1⟩ := s05_W4 b0 b1
  obtain ⟨z0, z1⟩ := s05_W4 (b := 0.05) (by norm_num) le_rfl
  obtain ⟨W, hW⟩ : ∃ y, y = ps_Wf b 0.4 := ⟨_, rfl⟩
  obtain ⟨Z, hZ⟩ : ∃ y, y = ps_Wf (0.05:ℝ) 0.4 := ⟨_, rfl⟩
  rw [← hW] at w0 w1 ⊢
  rw [← hZ] at z0 z1
  have m0 : 0 < 1 - b := by linarith
  -- `(1-b) log W_b = (1-b) log .4 + b log .8`
  have lW : ∀ c : ℝ, 0 ≤ c → c ≤ 0.05 → (1 - c) * log (ps_Wf c 0.4) = (1 - c) * log 0.4 + c * log 0.8 := by
    intro c c0 c1
    have c2 : (1 - c) ≠ 0 := by linarith
    unfold ps_Wf
    rw [log_mul (by norm_num) (rpow_pos_of_pos (by norm_num) _).ne', log_rpow (by norm_num),
      show (2:ℝ) * 0.4 = 0.8 by norm_num]
    field_simp
  have Wp : 0 < W := by linarith
  have Zp : 0 < Z := by linarith
  have WZ : Z ≤ W := by
    have c : b / (1 - b) ≤ 0.05 / (1 - 0.05) := by
      rw [div_le_div_iff₀ m0 (by norm_num)]; linarith
    rw [hZ, hW]; unfold ps_Wf
    exact mul_le_mul_of_nonneg_left (rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num) c) (by norm_num)
  -- the value at `b = .05`
  have lz : -0.92820 ≤ log Z := by
    have := lW 0.05 (by norm_num) le_rfl
    rw [← hZ] at this
    linarith [s05_l04.1, s05_l08.1]
  have l95 : -0.051294 ≤ log 0.95 := by
    have h := (s05_lg (x := 0.05) (by norm_num) (by norm_num) 5).1
    norm_num [Finset.sum_range_succ] at h ⊢; linarith
  have l60 : log (1 - Z) ≤ -0.50290 := by
    have h : log (1 - Z) ≤ log (1 - 0.3953) := log_le_log (by linarith) (by linarith)
    have h2 := (s05_lg (x := 0.3953) (by norm_num) (by norm_num) 14).2
    norm_num [Finset.sum_range_succ] at h h2 ⊢; linarith
  have lzu : log Z ≤ -0.91629 := by
    have := log_le_log Zp z1
    linarith [s05_l04.2]
  have l95u : log 0.95 ≤ -0.05129 := by
    have h := (s05_lg (x := 0.05) (by norm_num) (by norm_num) 5).2
    norm_num [Finset.sum_range_succ] at h ⊢; linarith
  have eN : ∀ V : ℝ, 0 < V → V < 1 → 0.05 * log (0.05 / V) + 0.95 * log (0.95 / (1 - V))
      = 0.05 * log 0.05 + 0.95 * log 0.95 - 0.05 * log V - 0.95 * log (1 - V) := by
    intro V V0 V1
    rw [log_div (by norm_num) V0.ne', log_div (by norm_num) (sub_pos.2 V1).ne']; ring
  rw [eN W Wp (by linarith)]
  have eW := lW b b0 b1
  have eZ := lW 0.05 (by norm_num) le_rfl
  rw [← hW] at eW
  rw [← hZ] at eZ
  have lWZ : log (1 - W) ≤ log (1 - Z) := log_le_log (by linarith) (by linarith)
  -- value at `N`
  have vN : 0.3093 ≤ 0.95 * (0.05 * log 0.05 + 0.95 * log 0.95 - 0.05 * log Z - 0.95 * log (1 - Z)) := by
    have : log (1 - Z) ≤ -0.50290 := l60
    have lz' : log Z ≤ -0.928034 := by
      have e := eZ
      rw [show (1:ℝ) - 0.05 = 0.95 by norm_num] at e
      linarith [s05_l04.2, s05_l08.2]
    linarith [s05_l005.1]
  -- the increment in `x`
  have inc : 0.22 ≤ 0.05 * log 0.05 + 0.95 * log 0.95 - 0.95 * log (1 - Z) - 0.05 * log 0.4 + 0.05 * log 0.8
      - 0.05 * log 0.4 * 0 := by
    linarith [s05_l005.1, s05_l04.2, s05_l08.1]
  have x0 : 0 ≤ 0.05 - b := by linarith
  have m1 := mul_le_mul_of_nonneg_left inc x0
  have m2 := mul_le_mul_of_nonneg_left lWZ (mul_nonneg (by norm_num : (0:ℝ) ≤ 0.95) m0.le)
  have e1 : (1 - b) * log W = (1 - b) * log 0.4 + b * log 0.8 := eW
  have e2 : (0.95:ℝ) * log Z = 0.95 * log 0.4 + 0.05 * log 0.8 := by
    have := eZ
    rwa [show (1:ℝ) - 0.05 = 0.95 by norm_num] at this
  linear_combination vN + m1 + m2 + 0.05 * e1 - 0.05 * e2

set_option maxHeartbeats 400000 in
/-- `d ≥ d_* = .309 + 1.90 e + 1.24 t + .18 x`, and `0 < d ≤ .511` -/
lemma s05_dbound {n b : ℝ} (n0 : 0 < n) (n1 : n ≤ 0.05) (b0 : 0 < b) (bn : b < n) :
    0.309 + 1.90 * (exp (s05_g n) / 2 - exp (s05_g 0.05) / 2) + 1.24 * (0.05 - n) + 0.18 * (0.05 - b) ≤ ps_D n b 0.4 ∧
    ps_D n b 0.4 ≤ 0.511 := by
  have b1 : b ≤ 0.05 := by linarith
  obtain ⟨w0, w1⟩ := s05_W4 b0.le b1
  obtain ⟨K1, K2, K3⟩ := s05_Kn n0 n1
  obtain ⟨W, hW⟩ : ∃ y, y = ps_Wf b 0.4 := ⟨_, rfl⟩
  rw [← hW] at w0 w1
  have Wp : 0 < W := by linarith
  have m0 : 0 < 1 - b := by linarith
  have t0 : 0 ≤ 0.05 - n := by linarith
  have x0 : 0 ≤ 0.05 - b := by linarith
  have e0 : 0 ≤ exp (s05_g n) / 2 - exp (s05_g 0.05) / 2 := by linarith
  obtain ⟨Ψ, hΨ⟩ : ∃ y, y = n * log (n / W) + (1 - n) * log ((1 - n) / (1 - W)) := ⟨_, rfl⟩
  have eD : ps_D n b 0.4 = (1 - b + 4 * b * n / 3) * Ψ := by rw [hΨ, hW]; rfl
  -- increase from lowering `n`
  have iden : ∀ m : ℝ, 0 < m → m < 1 → m * log (m / W) + (1 - m) * log ((1 - m) / (1 - W))
      = s05_g m - m * log 6 - m * log W - (1 - m) * log (1 - W) := by
    intro m m0 m1
    unfold s05_g
    rw [log_div m0.ne' Wp.ne', log_div (sub_pos.2 m1).ne' (by linarith : (1:ℝ) - W ≠ 0)]; ring
  have i1 := iden n n0 (by linarith)
  have i2 := iden 0.05 (by norm_num) (by norm_num)
  rw [← hΨ] at i1
  rw [show (1:ℝ) - 0.05 = 0.95 by norm_num] at i2
  have l6 : 1.366 ≤ log 6 + log W - log (1 - W) := by
    have h : log 6 + log W - log (1 - W) = log (6 * W / (1 - W)) := by
      rw [log_div (by positivity) (by linarith : (1:ℝ) - W ≠ 0), log_mul (by norm_num) Wp.ne']
    have h2 : (3.92:ℝ) ≤ 6 * W / (1 - W) := by rw [le_div_iff₀ (by linarith)]; linarith
    have h3 : log 3.92 = 2 * log 2 + log 0.98 := by
      rw [show (3.92:ℝ) = 2 ^ 2 * 0.98 by norm_num, log_mul (by norm_num) (by norm_num), log_pow]; norm_num
    have h4 : -0.020205 ≤ log 0.98 := by
      have h := (s05_lg (x := 0.02) (by norm_num) (by norm_num) 4).1
      norm_num [Finset.sum_range_succ] at h ⊢; linarith
    rw [h]
    refine le_trans ?_ (log_le_log (by norm_num) h2)
    linarith [s05_l2.1]
  have dg : 2 * (exp (s05_g n) / 2 - exp (s05_g 0.05) / 2) * 2 / 2 ≤ s05_g n - s05_g 0.05 := by
    have h := add_one_le_exp (s05_g 0.05 - s05_g n)
    have h2 := mul_le_mul_of_nonneg_left h (exp_pos (s05_g n)).le
    rw [← exp_add, add_sub_cancel] at h2
    have d0 : 0 ≤ s05_g n - s05_g 0.05 := sub_nonneg.2 (exp_le_exp.1 K2)
    have := mul_le_mul_of_nonneg_right K1 d0
    linarith
  have D0x := s05_D0x b0.le b1
  rw [← hW, i2] at D0x
  have D0 : 0.3093 + 0.22 * (0.05 - b) + 1.90 * (exp (s05_g n) / 2 - exp (s05_g 0.05) / 2) + 1.28 * (0.05 - n)
      ≤ (1 - b) * Ψ := by
    have a1 := mul_le_mul_of_nonneg_left l6 t0
    have a2 := add_le_add dg a1
    have e : Ψ = (s05_g 0.05 - 0.05 * log 6 - 0.05 * log W - 0.95 * log (1 - W))
        + ((s05_g n - s05_g 0.05) + (0.05 - n) * (log 6 + log W - log (1 - W))) := by
      rw [i1]; ring
    rw [e, mul_add]
    have m1 : (0.95:ℝ) ≤ 1 - b := by linarith
    have := mul_le_mul m1 a2 (by nlinarith) m0.le
    nlinarith
  have D0p : 0.3084 ≤ (1 - b) * Ψ := by linarith
  have Ψp : 0 < Ψ := by
    rcases lt_or_ge 0 Ψ with h | h
    · exact h
    · have := mul_nonpos_of_nonneg_of_nonpos m0.le h
      linarith
  constructor
  · rw [eD]
    have bnlow : 0.0025 - 0.05 * ((0.05 - n) + (0.05 - b)) ≤ b * n := by
      nlinarith [mul_nonneg t0 x0]
    have e : (1 - b + 4 * b * n / 3) * Ψ = (1 - b) * Ψ + 4 / 3 * (b * n) * Ψ := by ring
    have h1 : 0.3084 ≤ Ψ := by
      have := mul_le_of_le_one_left Ψp.le (show 1 - b ≤ 1 by linarith)
      linarith
    have h2 : 4 / 3 * (b * n) * 0.3084 ≤ 4 / 3 * (b * n) * Ψ :=
      mul_le_mul_of_nonneg_left h1 (by have := mul_pos b0 n0; positivity)
    rw [e]; linarith
  · rw [eD]
    have a1 : n * log (n / W) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos n0.le (log_nonpos (div_nonneg n0.le Wp.le)
        ((div_le_one Wp).2 (by linarith)))
    have a2 : log ((1 - n) / (1 - W)) ≤ -log 0.6 := by
      rw [← log_inv]
      refine log_le_log (div_pos (by linarith) (by linarith)) ?_
      rw [div_le_iff₀ (by linarith)]; norm_num; linarith
    have l60 : -0.511 ≤ log 0.6 := by
      have h := (s05_lg (x := 0.4) (by norm_num) (by norm_num) 14).1
      norm_num [Finset.sum_range_succ] at h ⊢; linarith
    have a3 : Ψ ≤ 0.511 := by
      have h1 : (1 - n) * log ((1 - n) / (1 - W)) ≤ (1 - n) * 0.511 :=
        mul_le_mul_of_nonneg_left (by linarith) (by linarith)
      rw [hΨ]; linarith
    have m1 : 1 - b + 4 * b * n / 3 ≤ 1 := by nlinarith
    have := mul_le_mul m1 a3 Ψp.le (by norm_num : (0:ℝ) ≤ 1)
    linarith

/-- `A_* ≥ .915 + 1.10 t` -/
lemma s05_Astar {n b : ℝ} (n0 : 0 < n) (n1 : n ≤ 0.05) (b0 : 0 < b) (bn : b < n) :
    0.915 + 1.10 * (0.05 - n) ≤ exp (n / (1 - b) * (0.62 * log 0.4 + (1 - 0.62) * log (n * (2 * n) ^ (-b)))) := by
  have b1 : b ≤ 0.05 := by linarith
  have m0 : 0 < 1 - b := by linarith
  have t0 : 0 ≤ 0.05 - n := by linarith
  have x0 : 0 ≤ 0.05 - b := by linarith
  have lz : log (n * (2 * n) ^ (-b)) = log n - b * (log 2 + log n) := by
    rw [log_mul n0.ne' (rpow_pos_of_pos (by linarith) _).ne', log_rpow (by linarith),
      log_mul (by norm_num) n0.ne']; ring
  have l01 : log (0.1:ℝ) = log 2 + log 0.05 := by
    rw [← log_mul (by norm_num) (by norm_num)]; norm_num
  obtain ⟨L0, hL0⟩ : ∃ y, y = 0.05 / 0.95 * (0.62 * log 0.4 + 0.38 * (log 0.05 - 0.05 * log 0.1)) := ⟨_, rfl⟩
  have tn := s05_xlog (x := n) (y := 0.05) n0 (by norm_num)
  have h2 := s05_l2
  have h4 := s05_l04
  have h5 := s05_l005
  -- in `x` at `n = N`
  have Lx : 0.05 * (0.62 * log 0.4 + 0.38 * (log 0.05 - 0.05 * log 0.1)) / 0.95
      ≤ 0.05 * (0.62 * log 0.4 + 0.38 * (log 0.05 - b * log 0.1)) / (1 - b) := by
    rw [div_le_div_iff₀ (by norm_num) m0]
    have : 0.62 * log 0.4 + 0.38 * (log 0.05 - log 0.1) ≤ 0 := by rw [l01]; linarith
    have := mul_nonpos_of_nonneg_of_nonpos x0 this
    linear_combination 0.05 * this
  -- in `t` at fixed `b`
  have Lt : 0.05 * (0.62 * log 0.4 + 0.38 * (log 0.05 - b * log 0.1)) / (1 - b) + 1.27 * (0.05 - n)
      ≤ n / (1 - b) * (0.62 * log 0.4 + (1 - 0.62) * log (n * (2 * n) ^ (-b))) := by
    obtain ⟨E, hE⟩ : ∃ y, y = 0.62 * log 0.4 - 0.38 * b * log 2 := ⟨_, rfl⟩
    have e1 : 0.05 * (0.62 * log 0.4 + 0.38 * (log 0.05 - b * log 0.1)) / (1 - b)
        = 0.05 * E / (1 - b) + 0.38 * (0.05 * log 0.05) := by
      rw [l01, hE]; field_simp; ring
    have e2 : n / (1 - b) * (0.62 * log 0.4 + (1 - 0.62) * log (n * (2 * n) ^ (-b)))
        = n * E / (1 - b) + 0.38 * (n * log n) := by
      rw [lz, hE]; field_simp; ring
    rw [e1, e2]
    have Eneg : E ≤ -0.568 := by
      have := mul_nonneg b0.le (show 0 ≤ log 2 by linarith)
      rw [hE]; linarith
    have E1 : E / (1 - b) ≤ -0.568 := by
      rw [div_le_iff₀ m0]; linarith
    have tE := mul_le_mul_of_nonneg_left E1 t0
    have nl : 0.05 * log 0.05 + (-(0.05 - n)) * (log 0.05 + 1) ≤ n * log n := by linarith
    have hl : (log 0.05 + 1) ≤ -1.9957 := by linarith
    have th := mul_le_mul_of_nonneg_left hl t0
    have e3 : 0.05 * E / (1 - b) = n * E / (1 - b) + (0.05 - n) * (E / (1 - b)) := by ring
    linarith
  have L00 : log 0.916 ≤ L0 := by
    have h := (s05_lg (x := 0.084) (by norm_num) (by norm_num) 5).2
    norm_num [Finset.sum_range_succ] at h
    have : log (0.916:ℝ) ≤ -0.0877 := by rw [show (0.916:ℝ) = 229/250 by norm_num]; linarith
    rw [hL0, l01]; linarith
  have hL : L0 + 1.27 * (0.05 - n) ≤ n / (1 - b) * (0.62 * log 0.4 + (1 - 0.62) * log (n * (2 * n) ^ (-b))) := by
    have : L0 = 0.05 * (0.62 * log 0.4 + 0.38 * (log 0.05 - 0.05 * log 0.1)) / 0.95 := by rw [hL0]; ring
    linarith
  have e0 : 0.916 ≤ exp L0 := (log_le_iff_le_exp (by norm_num)).1 L00
  have := exp_le_exp.2 hL
  rw [exp_add] at this
  have a1 := add_one_le_exp (1.27 * (0.05 - n))
  have := mul_le_mul e0 a1 (by linarith) (exp_pos _).le
  linarith

set_option maxHeartbeats 400000 in
/-- the final polynomial comparison of ASCENT-END §1, row one -/
lemma s05_row1_num {x t e d C c K Q A : ℝ} (x0 : 0 ≤ x) (x1 : x ≤ 0.05) (t0 : 0 ≤ t) (tx : t ≤ x) (e0 : 0 ≤ e)
    (e1 : e ≤ 1.04 * t) (d0 : 0.309 + 1.90 * e + 1.24 * t + 0.18 * x ≤ d) (d1 : d ≤ 0.511)
    (C0 : 0 < C) (C1 : C ≤ 1.060 + 1.06 * t - 2.19 * x) (c0 : 0.855625 ≤ c) (cx : c = (0.925 + 1.5 * x) ^ 2)
    (hK : K = 0.4485 + e) (hQ : Q = 0.258 + 0.37 * x - 0.45 * t) (hA : 0.915 + 1.10 * t ≤ A) :
    (K - Q) * (c + C ^ 2 * d ^ 2 / (12 * c)) < d * (A - C * (K + Q) / 2) := by
  have t1 : t ≤ 0.05 := tx.trans x1
  have e2 : e ≤ 0.052 := by linarith
  obtain ⟨ds, hds⟩ : ∃ y, y = 0.309 + 1.90 * e + 1.24 * t + 0.18 * x := ⟨_, rfl⟩
  obtain ⟨Cb, hCb⟩ : ∃ y, y = 1.060 + 1.06 * t - 2.19 * x := ⟨_, rfl⟩
  rw [← hds] at d0
  rw [← hCb] at C1
  have cp : 0 < c := by linarith
  have ds0 : 0.309 ≤ ds := by linarith
  have ds1 : ds ≤ 0.48 := by linarith
  have Cb1 : Cb ≤ 1.060 := by linarith
  have Cb0 : 0 < Cb := by linarith
  have KQ : 0 ≤ K - Q := by rw [hK, hQ]; linarith
  have KQ1 : K - Q ≤ 0.31 := by rw [hK, hQ]; linarith
  have hX : 0.540 + 0.56 * x + 0.94 * t - 0.53 * e ≤ A - C * (K + Q) / 2 := by
    have h1 : C * (K + Q) / 2 ≤ Cb * (K + Q) / 2 := by
      have : 0 ≤ K + Q := by rw [hK, hQ]; linarith
      exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right C1 this) two_pos.le
    have h2 : 0.540 + 0.56 * x + 0.94 * t - 0.53 * e ≤ 0.915 + 1.10 * t - Cb * (K + Q) / 2 := by
      have e3 : (K + Q) / 2 = 0.35325 + 0.185 * x - 0.225 * t + 0.5 * e := by rw [hK, hQ]; ring
      rw [mul_div_assoc, e3, hCb]
      nlinarith [mul_nonneg t0 t0, mul_nonneg t0 (sub_nonneg.2 tx), mul_nonneg x0 (sub_nonneg.2 tx),
        mul_nonneg e0 t0, mul_nonneg e0 (sub_nonneg.2 tx), mul_nonneg x0 e0]
    linarith
  -- decrease `d` to `d_*`
  have X48 : 0.48 ≤ A - C * (K + Q) / 2 := by linarith
  have step : ds * (A - C * (K + Q) / 2) - (K - Q) * (c + C ^ 2 * ds ^ 2 / (12 * c))
      ≤ d * (A - C * (K + Q) / 2) - (K - Q) * (c + C ^ 2 * d ^ 2 / (12 * c)) := by
    have e3 : (K - Q) * (c + C ^ 2 * d ^ 2 / (12 * c)) - (K - Q) * (c + C ^ 2 * ds ^ 2 / (12 * c))
        = (d - ds) * ((K - Q) * C ^ 2 * (d + ds) / (12 * c)) := by field_simp; ring
    have h : (K - Q) * C ^ 2 * (d + ds) / (12 * c) ≤ 0.48 := by
      rw [div_le_iff₀ (by linarith)]
      have C2 : C ^ 2 ≤ 1.060 ^ 2 := pow_le_pow_left₀ C0.le (by linarith) 2
      have a1 := mul_le_mul KQ1 C2 (sq_nonneg _) (by norm_num : (0:ℝ) ≤ 0.31)
      have a2 := mul_le_mul a1 (show d + ds ≤ 1.022 by linarith) (by linarith) (by norm_num)
      linarith
    have := mul_le_mul_of_nonneg_left (h.trans X48) (sub_nonneg.2 d0)
    linarith
  -- the bracket on the right
  have hR : c + C ^ 2 * ds ^ 2 / (12 * c) ≤ 0.8665 + 2.91 * x + 0.12 * t + 0.17 * e := by
    have C2 : C ^ 2 ≤ Cb ^ 2 := pow_le_pow_left₀ C0.le C1 2
    have chord : ds ^ 2 ≤ 0.095481 + 0.789 * (ds - 0.309) := by
      nlinarith [mul_nonneg (sub_nonneg.2 ds0) (sub_nonneg.2 ds1)]
    have h1 : C ^ 2 * ds ^ 2 / (12 * c) ≤ Cb ^ 2 * (0.095481 + 0.789 * (ds - 0.309)) / (12 * 0.855625) :=
      div_le_div₀ (mul_nonneg (sq_nonneg _) (by linarith)) (mul_le_mul C2 chord (sq_nonneg _) (sq_nonneg _))
        (by norm_num) (by linarith)
    have h2 : c ≤ 0.855625 + 2.8875 * x := by
      rw [cx]; nlinarith [mul_le_mul_of_nonneg_left x1 x0]
    have h3 : Cb ^ 2 * (0.095481 + 0.789 * (ds - 0.309)) / (12 * 0.855625)
        ≤ 0.010865 + 0.02 * x + 0.12 * t + 0.17 * e := by
      rw [div_le_iff₀ (by norm_num)]
      have sq : Cb ^ 2 ≤ 1.1236 + 1.1236 * t - 2.3214 * x := by
        have := mul_le_mul_of_nonneg_right Cb1 Cb0.le
        rw [sq]; linarith
      obtain ⟨V, hV⟩ : ∃ y, y = 0.095481 + 0.789 * (ds - 0.309) := ⟨_, rfl⟩
      rw [← hV]
      have V0 : 0 ≤ V := by rw [hV]; linarith
      refine (mul_le_mul_of_nonneg_right sq V0).trans ?_
      have eV : V = 0.095481 + 1.4991 * e + 0.97836 * t + 0.14202 * x := by rw [hV, hds]; ring
      rw [eV]
      have tx' := sub_nonneg.2 tx
      linarith [mul_nonneg t0 tx', mul_nonneg e0 tx', mul_nonneg x0 x0, mul_nonneg x0 e0, mul_nonneg x0 t0,
        mul_nonneg t0 t0, mul_nonneg t0 e0]
    linarith
  have pos : (K - Q) * (0.8665 + 2.91 * x + 0.12 * t + 0.17 * e)
      < ds * (0.540 + 0.56 * x + 0.94 * t - 0.53 * e) := by
    have e3 : K - Q = 0.1905 + e - 0.37 * x + 0.45 * t := by rw [hK, hQ]; ring
    rw [e3, hds]
    nlinarith [mul_le_mul_of_nonneg_left x1 x0, mul_le_mul_of_nonneg_left x1 t0, mul_le_mul_of_nonneg_left x1 e0,
      mul_le_mul_of_nonneg_left e1 e0, mul_le_mul_of_nonneg_left e1 t0, mul_nonneg x0 x0, mul_nonneg x0 e0,
      mul_nonneg t0 t0, mul_nonneg x0 t0]
  have a1 := mul_le_mul_of_nonneg_left hR KQ
  have a2 := mul_le_mul_of_nonneg_left hX (show 0 ≤ ds by linarith)
  linarith

set_option maxHeartbeats 400000 in
/-- ASCENT-END §1, row one: the first passage -/
theorem s05_first {a b : ℝ} {φ : ℝ → ℝ} (hb : 0 < b) (hab : b < a) (hs : a + b < 1) (ha : 0.95 ≤ a) (p : Pr a b φ) :
    ∀ t, 0.4 ≤ Pp a b (dens φ) t → Qp a b (dens φ) t ≤ 0.258 + 0.37 * (0.05 - b) - 0.45 * (0.05 - (1 - a)) := by
  obtain ⟨n, hn⟩ : ∃ y, y = 1 - a := ⟨_, rfl⟩
  have n0 : 0 < n := by linarith
  have n1 : n ≤ 0.05 := by linarith
  have bn : b < n := by linarith
  have b1 : b ≤ 0.05 := by linarith
  have m0 : 0 < 1 - b := by linarith
  obtain ⟨K1, K2, K3⟩ := s05_Kn n0 n1
  have Kl := s05_g05'
  have Ku := s05_g05
  obtain ⟨e, he⟩ : ∃ y, y = exp (s05_g n) / 2 - exp (s05_g 0.05) / 2 := ⟨_, rfl⟩
  have e0 : 0 ≤ e := by linarith
  have x0 : 0 ≤ 0.05 - b := by linarith
  have t0 : 0 ≤ 0.05 - n := by linarith
  have W4 := s05_W4 hb.le b1
  obtain ⟨d0, d1⟩ := s05_dbound n0 n1 hb bn
  rw [← he] at d0 K3
  have z0 : 0 < n * (2 * n) ^ (-b) := mul_pos n0 (rpow_pos_of_pos (by linarith) _)
  have zlow : n ≤ n * (2 * n) ^ (-b) :=
    le_mul_of_one_le_right n0.le (one_le_rpow_of_pos_of_le_one_of_nonpos (by linarith) (by linarith) (by linarith))
  have zup : n * (2 * n) ^ (-b) < 0.4 := by
    have h : (2 * n) ^ (-b) ≤ (2 * n) ^ (-1 : ℝ) :=
      rpow_le_rpow_of_exponent_ge (by linarith) (by linarith) (by linarith)
    rw [rpow_neg_one] at h
    have := mul_le_mul_of_nonneg_left h n0.le
    have e2 : n * (2 * n)⁻¹ = 1 / 2 - 0.5 + 0.5 := by field_simp; ring
    have h3 : (2 * n) ^ (-b) ≤ (2 * n) ^ (-(1/2) : ℝ) :=
      rpow_le_rpow_of_exponent_ge (by linarith) (by linarith) (by linarith)
    have h4 : n * (2 * n) ^ (-(1/2) : ℝ) ≤ 0.2 := by
      rw [rpow_neg (by linarith), ← sqrt_eq_rpow, ← div_eq_mul_inv, div_le_iff₀ (sqrt_pos.2 (by linarith))]
      have h5 : 5 * n ≤ √(2 * n) := by
        rw [le_sqrt (by linarith) (by linarith)]; nlinarith
      linarith
    linarith [mul_le_mul_of_nonneg_left h3 n0.le]
  have C0 : 0 < 1 - n / (1 - b) + 2.25 * b := by
    have : n / (1 - b) < 1 := (div_lt_one m0).2 (by linarith)
    linarith
  have C1 : 1 - n / (1 - b) + 2.25 * b ≤ 1.060 + 1.06 * (0.05 - n) - 2.19 * (0.05 - b) := by
    have r : 1 / 19 - 1.05264 * (0.05 - n) - 0.05541 * (0.05 - b) ≤ n / (1 - b) := by
      rw [le_div_iff₀ m0]
      nlinarith [mul_nonneg x0 t0, mul_le_mul_of_nonneg_left (show 0.05 - b ≤ 0.05 by linarith) x0]
    linarith
  have Cu : 1 - n / (1 - b) + 2.25 * b ≤ 1.072 := by linarith
  have cl : 0.855625 ≤ (1 - 1.5 * b) ^ 2 := by nlinarith
  have hh : (1 - n / (1 - b) + 2.25 * b) * ps_D n b 0.4 / (1 - 1.5 * b) ^ 2 ≤ 0.634 := by
    have dp : 0 ≤ ps_D n b 0.4 := by linarith
    rw [div_le_iff₀ (by linarith)]
    have := mul_le_mul (show 1 - n / (1 - b) + 2.25 * b ≤ 1.060 by linarith) d1 dp (by norm_num : (0:ℝ) ≤ 1.060)
    linarith
  have hQK : ∀ t, Qp a b (dens φ) t ≤ 0.4485 + e := by
    intro t
    have h := (adm hb hab hs p t).Q1
    have a0 : 0 < a := hb.trans hab
    rw [← hn] at h
    have e2 : (6 * n) ^ (1 - a) * a ^ a = exp (s05_g n) := by
      rw [← hn, show a = 1 - n by linarith, s05_Kexp n0 (by linarith)]
    rw [show (6 * n) ^ n * a ^ a = (6 * n) ^ (1 - a) * a ^ a by rw [← hn], e2] at h
    rw [he]; linarith
  have hz : (1 - n / (1 - b) + 2.25 * b) * (0.4485 + e) < (n * (2 * n) ^ (-b)) ^ (n / (1 - b)) := by
    have rr : n / (1 - b) ≤ n / 0.95 := div_le_div_of_nonneg_left n0.le (by norm_num) (by linarith)
    have r0 : 0 ≤ n / (1 - b) := div_nonneg n0.le m0.le
    have h1 : n ^ (n / 0.95) ≤ n ^ (n / (1 - b)) := rpow_le_rpow_of_exponent_ge n0 (by linarith) rr
    have h2 : n ^ (n / (1 - b)) ≤ (n * (2 * n) ^ (-b)) ^ (n / (1 - b)) := rpow_le_rpow n0.le zlow r0
    have h3 : 0.8 ≤ n ^ (n / 0.95) := by
      rw [rpow_def_of_pos n0]
      have l : 0.05 * log 0.05 ≤ n * log n := by
        have h := s05_xlog (x := 0.05) (y := n) (by norm_num) n0
        have hl : log n ≤ log 0.05 := log_le_log n0 n1
        have hl2 : log (0.05:ℝ) + 1 ≤ 0 := by linarith [s05_l005.2]
        have t1 := s05_xlog (x := n) (y := 0.05) n0 (by norm_num)
        have := mul_nonpos_of_nonneg_of_nonpos t0 hl2
        linarith
      have : -0.2 ≤ log n * (n / 0.95) := by
        have e3 : log n * (n / 0.95) = n * log n / 0.95 := by ring
        rw [e3, le_div_iff₀ (by norm_num)]; linarith [s05_l005.1]
      linarith [add_one_le_exp (log n * (n / 0.95))]
    have h4 : (1 - n / (1 - b) + 2.25 * b) * (0.4485 + e) ≤ 1.072 * 0.5005 :=
      mul_le_mul Cu (by linarith) (by linarith) (by norm_num)
    linarith
  have main := ps_ascent_zero hb hab hs p (v := 0.4) (Q := 0.258 + 0.37 * (0.05 - b) - 0.45 * (0.05 - n))
    (K := 0.4485 + e) (μ := 0.62)
  simp only [] at main
  rw [← hn] at main ⊢
  refine main (by linarith) zup (by norm_num) (by linarith) (by linarith) (by linarith) (by linarith) hQK hz
    (ps_mean634 hh) ?_
  exact s05_row1_num x0 (by linarith) t0 (by linarith) e0 (by linarith) d0 d1 C0 C1 cl
    (by ring) rfl rfl (s05_Astar n0 n1 hb bn)
end
end Smol1
