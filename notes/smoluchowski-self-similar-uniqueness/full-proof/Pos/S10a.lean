import Pos.Pass6
import Pos.Pass7
import Pos.Adm
import Pos.Shared7
/-! S10, ASCENT (PAPER.md 6435-6560) with the printed constants; ceiling from `ps_K90`. -/
open MeasureTheory Set Filter Topology Real Bio.smoluchowski_self_similar_uniqueness
namespace Smol1
noncomputable section

/-- two sided series bound for `log` -/
lemma s10_log {y : ℝ} (hy : 1 ≤ y) :
    2 * ((y-1)/(y+1) + ((y-1)/(y+1))^3/3 + ((y-1)/(y+1))^5/5 + ((y-1)/(y+1))^7/7) ≤ log y ∧
    log y ≤ 2 * ((y-1)/(y+1) + ((y-1)/(y+1))^3/3 + ((y-1)/(y+1))^5/5 + ((y-1)/(y+1))^7/7
      + ((y-1)/(y+1))^9/(1-((y-1)/(y+1))^2)) := by
  set z := (y-1)/(y+1) with hz
  have z0 : 0 ≤ z := div_nonneg (by linarith) (by linarith)
  have z1 : z < 1 := (div_lt_one (by linarith)).2 (by linarith)
  have e : (1+z)/(1-z) = y := by
    have h1 : y + 1 ≠ 0 := by linarith
    have h2 : 1 - z = 2/(y+1) := by rw [hz]; field_simp; ring
    have h3 : 1 + z = 2*y/(y+1) := by rw [hz]; field_simp; ring
    rw [h2, h3]; field_simp
  have A := Real.sum_range_le_log_div z0 z1 4
  have B := Real.log_div_le_sum_range_add z0 z1 4
  rw [e] at A B
  norm_num [Finset.sum_range_succ] at A B
  constructor
  · linarith only [A]
  · linarith only [B]

lemma s10_exp_le {x y : ℝ} (y0 : 0 < y) (h : x ≤ log y) : exp x ≤ y := by
  have := exp_le_exp.2 h; rwa [exp_log y0] at this

lemma s10_le_exp {x y : ℝ} (y0 : 0 < y) (h : log y ≤ x) : y ≤ exp x := by
  have := exp_le_exp.2 h; rwa [exp_log y0] at this

/-- `.975 ≤ .8^{b/(1-b)}`-type lower bound for `W(.40)` -/
lemma s10_W {b : ℝ} (b0 : 0 < b) (b1 : b ≤ 0.10) : 0.3901 ≤ ps_Wf b 0.40 ∧ ps_Wf b 0.40 ≤ 0.40 := by
  have e1 : b/(1-b) ≤ 1/9 := by rw [div_le_iff₀ (by linarith)]; linarith
  have e0 : 0 ≤ b/(1-b) := div_nonneg b0.le (by linarith)
  have h9 : (0.97525:ℝ) ≤ (0.8:ℝ)^((1:ℝ)/9) := by
    rw [rpow_def_of_pos (by norm_num)]
    refine s10_le_exp (by norm_num) ?_
    have a1 := (s10_log (y := 1/0.8) (by norm_num)).2
    have a2 := (s10_log (y := 1/0.97525) (by norm_num)).1
    rw [one_div, log_inv] at a1 a2
    norm_num at a1 a2 ⊢
    linarith only [a1, a2]
  have h2 : (0.8:ℝ)^((1:ℝ)/9) ≤ (0.8:ℝ)^(b/(1-b)) := rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num) e1
  have h3 : (0.8:ℝ)^(b/(1-b)) ≤ 1 := rpow_le_one (by norm_num) (by norm_num) e0
  have e : ps_Wf b 0.40 = 0.40 * (0.8:ℝ)^(b/(1-b)) := by
    unfold ps_Wf; norm_num
  rw [e]
  constructor
  · linarith only [h9, h2]
  · linarith only [h3]

/-- logs of `.4, .1, .2` -/
lemma s10_logs : (-0.91630 ≤ log 0.4 ∧ log 0.4 ≤ -0.91628) ∧ (-2.30260 ≤ log 0.1 ∧ log 0.1 ≤ -2.30257) ∧
    (-1.60945 ≤ log 0.2 ∧ log 0.2 ≤ -1.60942) := by
  have l2 := log_two_gt_d9
  have l2' := log_two_lt_d9
  have a := s10_log (y := 1.6) (by norm_num)
  norm_num at a
  obtain ⟨a1, a2⟩ := a
  have e : ∀ k : ℕ, log (1.6/2^k) = log 1.6 - k * log 2 := fun k => by
    rw [log_div (by norm_num) (by positivity), log_pow]
  have e4 := e 2
  have e1 := e 4
  have e2 := e 3
  norm_num at e4 e1 e2
  norm_num
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_, ?_⟩ <;> linarith only [a1, a2, e4, e1, e2, l2, l2']

set_option maxHeartbeats 400000 in
/-- the value at `n = .10` -/
lemma s10_psi1 {s W : ℝ} (s0 : 0 ≤ s) (s9 : s ≤ 1/9) (eW : W = 0.40 * (0.8:ℝ)^s) (W1 : 0.3901 ≤ W) (W4 : W ≤ 0.40) :
    0.22628 - 0.11158*s + 0.0234*s^2 ≤ 0.1 * (log 0.1 - log W) + 0.9 * (log 0.9 - log (1-W)) := by
  have W0 : 0 < W := by linarith
  have W1' : 0 < 1 - W := by linarith
  have ⟨⟨L4, L4'⟩, ⟨L1, L1'⟩, ⟨L2, L2'⟩⟩ := s10_logs
  have L9 : -0.105361 ≤ log 0.9 ∧ log 0.9 ≤ -0.105360 := by
    have a1 := s10_log (y := 1/0.9) (by norm_num)
    rw [one_div, log_inv] at a1
    norm_num at a1 ⊢
    constructor <;> linarith only [a1.1, a1.2]
  have L8 : -0.223145 ≤ log 0.8 ∧ log 0.8 ≤ -0.223143 := by
    have a1 := s10_log (y := 1.25) (by norm_num)
    norm_num at a1
    have e : log 0.8 = - log (5/4) := by rw [← log_inv]; norm_num
    constructor <;> linarith only [a1.1, a1.2, e]
  have logW : log W = log 0.4 + s * log 0.8 := by
    rw [eW, log_mul (by norm_num) (rpow_pos_of_pos (by norm_num) _).ne', log_rpow (by norm_num)]
    norm_num
  have Wlow : 0.4 * (1 - 0.223145*s) ≤ W := by
    have h1 : 1 - 0.223145*s ≤ (0.8:ℝ)^s := by
      rw [rpow_def_of_pos (by norm_num)]
      have := add_one_le_exp (log 0.8 * s)
      have h2 : -0.223145*s ≤ log 0.8 * s := mul_le_mul_of_nonneg_right L8.1 s0
      linarith only [this, h2]
    rw [eW]; norm_num
    norm_num at h1
    linarith only [h1]
  have h1 : log (1-W) ≤ log 0.6 + log (1 + 0.148764*s) := by
    rw [← log_mul (by norm_num) (by positivity)]
    refine log_le_log W1' ?_
    nlinarith only [Wlow, s0]
  have h2 := log_cub (x := 0.148764*s) (by linarith)
  have L6 : log 0.6 ≤ -0.510823 := by
    have a1 := s10_log (y := 1/0.6) (by norm_num)
    rw [one_div, log_inv] at a1
    norm_num at a1 ⊢
    linarith only [a1.1]
  have p2 : 0.148764*s - (0.148764*s)^2/2 + (0.148764*s)^3/3 ≤ 0.148764*s - 0.01083*s^2 := by
    nlinarith only [mul_nonneg (sq_nonneg s) (show 0 ≤ 1/9 - s by linarith), s0]
  -- second order in `s` for `W`
  have Wup : log W = log 0.4 + s * log 0.8 := logW
  have Wlow2 : log (1-W) ≤ log 0.6 + 0.148764*s - 0.01083*s^2 := by linarith only [h1, h2, p2]
  have Wlow3 : log (1-W) ≤ log 0.6 + 0.148764*s - 0.0261*s^2 := by
    have e : W = 0.40 * (0.8:ℝ)^s := eW
    have q1 : 1 - 0.223145*s + 0.0248*s^2 - 0.0019*s^3 ≤ (0.8:ℝ)^s := by
      rw [rpow_def_of_pos (by norm_num)]
      have q2 : -0.223145*s ≤ log 0.8 * s := mul_le_mul_of_nonneg_right L8.1 s0
      refine le_trans ?_ (exp_le_exp.2 q2)
      have q3 := (ps_exp_taylor (x := 0.223145*s) (by positivity)).1
      have e' : exp (-0.223145*s) = exp (-(0.223145*s)) := by congr 1; ring
      rw [e']
      refine le_trans ?_ q3
      nlinarith only [s0, sq_nonneg s, mul_nonneg (mul_nonneg s0 s0) s0]
    have q4 : 1-W ≤ 0.6 * (1 + (0.148764*s - 0.01653*s^2 + 0.00127*s^3)) := by
      rw [e]; norm_num; norm_num at q1; nlinarith only [q1, s0, sq_nonneg s, mul_nonneg (mul_nonneg s0 s0) s0]
    have q5 : 0 ≤ 1 + (0.148764*s - 0.01653*s^2 + 0.00127*s^3) := by
      nlinarith only [s0, s9, sq_nonneg s, mul_nonneg (mul_nonneg s0 s0) s0]
    set u := 0.148764*s - 0.01653*s^2 + 0.00127*s^3 with hu
    have u0 : 0 ≤ u := by rw [hu]; nlinarith only [s0, s9, mul_nonneg (mul_nonneg s0 s0) s0]
    have q6 : log (1-W) ≤ log 0.6 + log (1+u) := by
      rw [← log_mul (by norm_num) (by linarith)]
      exact log_le_log W1' q4
    have q7 := log_cub (x := u) (by linarith)
    have q8 : u - u^2/2 + u^3/3 ≤ 0.148764*s - 0.0261*s^2 := by
      have u1 : u ≤ 0.148764*s := by rw [hu]; nlinarith only [mul_nonneg (sq_nonneg s) (show 0 ≤ 1/9 - s by linarith), s0, sq_nonneg s]
      have u2 : 0.14692*s ≤ u := by rw [hu]; nlinarith only [mul_nonneg s0 (show 0 ≤ 1/9 - s by linarith), s0, mul_nonneg (mul_nonneg s0 s0) s0]
      have u3 : (0.14692*s)^2 ≤ u^2 := pow_le_pow_left₀ (by positivity) u2 2
      have u4 : u^3 ≤ (0.148764*s)^3 := pow_le_pow_left₀ u0 u1 3
      have s3 : s^3 ≤ s^2/9 := by nlinarith only [mul_nonneg (sq_nonneg s) (show 0 ≤ 1/9 - s by linarith)]
      have e3 : u = 0.148764*s - 0.01653*s^2 + 0.00127*s^3 := hu
      nlinarith only [u3, u4, s3, e3, sq_nonneg s]
    linarith only [q6, q7, q8]
  linarith only [Wlow3, Wup, L8.1, L8.2, mul_le_mul_of_nonneg_right L8.1 s0, mul_le_mul_of_nonneg_right L8.2 s0,
      L4, L4', L1, L1', L9.1, L6, s0, s9, sq_nonneg s, mul_nonneg s0 (show 0 ≤ 1/9 - s by linarith)]

set_option maxHeartbeats 400000 in
/-- `Ψ_n(W) ≤ .2857` -/
lemma s10_psiUp {n W : ℝ} (n0 : 0.07 ≤ n) (n1 : n ≤ 0.10) (W1 : 0.3901 ≤ W) (W4 : W ≤ 0.40) :
    n * (log n - log W) + (1-n) * (log (1-n) - log (1-W)) ≤ 0.2857 := by
  have np : 0 < n := by linarith
  have W0 : 0 < W := by linarith
  have W1' : 0 < 1 - W := by linarith
  have h1 : n * (log n - log W) + (1-n) * (log (1-n) - log (1-W)) ≤ n * (log n - log 0.4) + (1-n) * (log (1-n) - log 0.6) := by
    -- increasing in `W`
    have g1 : log (0.4/W) ≤ 0.4/W - 1 := log_le_sub_one_of_pos (by positivity)
    have g2 : log ((1-W)/0.6) ≥ 1 - ((1-W)/0.6)⁻¹ := one_sub_inv_le_log_of_pos (by positivity)
    rw [log_div (by norm_num) W0.ne'] at g1
    rw [log_div W1'.ne' (by norm_num), inv_div] at g2
    have k : n * (0.4/W - 1) ≤ (1-n) * (1 - 0.6/(1-W)) := by
      have e1 : 0.4/W - 1 = (0.4 - W)/W := by field_simp
      have e2 : 1 - 0.6/(1-W) = (0.4 - W)/(1-W) := by field_simp; ring
      rw [e1, e2, mul_div_assoc', mul_div_assoc', div_le_div_iff₀ W0 W1']
      have : n * (1-W) ≤ (1-n) * W := by nlinarith only [n1, W1]
      nlinarith only [mul_le_mul_of_nonneg_left this (show 0 ≤ 0.4 - W by linarith)]
    have g3 := mul_le_mul_of_nonneg_left g1 np.le
    have g4 := mul_le_mul_of_nonneg_left g2 (show 0 ≤ 1-n by linarith)
    nlinarith only [g3, g4, k]
  have h2 : n * (log n - log 0.4) + (1-n) * (log (1-n) - log 0.6)
      ≤ 0.07 * (log 0.07 - log 0.4) + 0.93 * (log 0.93 - log 0.6) := by
    have g1 := one_sub_inv_le_log_of_pos (x := 0.07/n) (by positivity)
    have g2 := one_sub_inv_le_log_of_pos (x := 0.93/(1-n)) (div_pos (by norm_num) (by linarith))
    rw [log_div (by norm_num) np.ne', inv_div] at g1
    rw [log_div (by norm_num) (by linarith), inv_div] at g2
    have g3 := mul_le_mul_of_nonneg_left g1 (show (0:ℝ) ≤ 0.07 by norm_num)
    have g4 := mul_le_mul_of_nonneg_left g2 (show (0:ℝ) ≤ 0.93 by norm_num)
    have slope : log n - log 0.4 - (log (1-n) - log 0.6) ≤ 0 := by
      have : log (n * 0.6) ≤ log ((1-n) * 0.4) := log_le_log (by positivity) (by linarith)
      rw [log_mul np.ne' (by norm_num), log_mul (by linarith) (by norm_num)] at this
      linarith only [this]
    have g5 := mul_nonpos_of_nonneg_of_nonpos (show 0 ≤ n - 0.07 by linarith) slope
    have e1 : 0.07 * (1 - n/0.07) = 0.07 - n := by ring
    have e2 : 0.93 * (1 - (1-n)/0.93) = n - 0.07 := by ring
    nlinarith only [g3, g4, g5, e1, e2]
  have a1 := (s10_log (y := 1.55) (by norm_num)).2
  norm_num at a1
  have e1 : log (31/20) = log 0.93 - log 0.6 := by
    rw [← log_div (by norm_num) (by norm_num)]; norm_num
  have a2 := (s10_log (y := 1/0.175) (by norm_num))
  have e2 : log 0.07 - log 0.4 = log 0.7 - log 4 := by
    rw [← log_div (by norm_num) (by norm_num), ← log_div (by norm_num) (by norm_num)]; norm_num
  have a3 := (s10_log (y := 1/0.7) (by norm_num)).1
  rw [one_div, log_inv] at a3
  norm_num at a3
  have e3 : log 4 = 2 * log 2 := by
    rw [show (4:ℝ) = 2^2 by norm_num, log_pow]; norm_num
  have e4 : log (7/10) = log 0.7 := by norm_num
  have l2 := log_two_gt_d9
  linarith only [h1, h2, a1, e1, e2, a3, e3, e4, l2]

set_option maxHeartbeats 400000 in
/-- ASCENT (5), first bound, and `d ≤ .29` -/
lemma s10_d {n b : ℝ} (hb : 0 < b) (n0 : 0.07 ≤ n) (n1 : n ≤ 0.10) (b1 : b ≤ 0.10) (t' x : ℝ) (ht' : t' = 0.10 - n)
    (hx : x = 0.10 - b) (t0 : 0 ≤ t') (t1 : t' ≤ 0.03) (tx : t' ≤ x) (x1 : x ≤ 0.10) :
    0.1954 + 1.53*t' + 0.18*x ≤ ps_D n b 0.40 ∧ ps_D n b 0.40 ≤ 0.29 := by
  have x0 : 0 ≤ x := by linarith
  have np : 0 < n := by linarith
  have m0 : 0 < 1 - b := by linarith
  have ⟨⟨L4, L4'⟩, ⟨L1, L1'⟩, ⟨L2, L2'⟩⟩ := s10_logs
  obtain ⟨W1, W4⟩ := s10_W hb b1
  -- `d`, `c`, `C`
  obtain ⟨W, hW⟩ : ∃ W, W = ps_Wf b 0.40 := ⟨_, rfl⟩
  rw [← hW] at W1 W4
  obtain ⟨d, hd⟩ : ∃ d, d = ps_D n b 0.40 := ⟨_, rfl⟩
  rw [← hd]
  obtain ⟨Ψ, hΨ⟩ : ∃ Ψ, Ψ = n * log (n / W) + (1 - n) * log ((1 - n) / (1 - W)) := ⟨_, rfl⟩
  have dΨ : d = (1 - b + 4*b*n/3) * Ψ := by rw [hd, hΨ, hW]; rfl
  have W0 : 0 < W := by linarith
  have W1' : 0 < 1 - W := by linarith
  have eΨ : Ψ = n * (log n - log W) + (1-n) * (log (1-n) - log (1-W)) := by
    rw [hΨ, log_div np.ne' W0.ne', log_div (by linarith) W1'.ne']
  -- logarithms at `.1, .9`
  have L9 : -0.105361 ≤ log 0.9 ∧ log 0.9 ≤ -0.105360 := by
    have a1 := s10_log (y := 1/0.9) (by norm_num)
    rw [one_div, log_inv] at a1
    norm_num at a1 ⊢
    constructor <;> linarith only [a1.1, a1.2]
  -- upper bound of `W`
  obtain ⟨s, hs'⟩ : ∃ s, s = b/(1-b) := ⟨_, rfl⟩
  have s0 : 0 ≤ s := by rw [hs']; exact div_nonneg hb.le m0.le
  have s9 : s ≤ 1/9 := by rw [hs', div_le_iff₀ m0]; linarith only [b1]
  have L8 : -0.223145 ≤ log 0.8 ∧ log 0.8 ≤ -0.223143 := by
    have a1 := s10_log (y := 1.25) (by norm_num)
    norm_num at a1
    have e : log 0.8 = - log (5/4) := by rw [← log_inv]; norm_num
    constructor <;> linarith only [a1.1, a1.2, e]
  have logW : log W = log 0.4 + s * log 0.8 := by
    have e : W = 0.40 * (0.8:ℝ)^s := by rw [hW, hs']; unfold ps_Wf; norm_num
    rw [e, log_mul (by norm_num) (rpow_pos_of_pos (by norm_num) _).ne', log_rpow (by norm_num)]
    norm_num
  have Wlow : 0.4 * (1 - 0.223145*s) ≤ W := by
    have e : W = 0.40 * (0.8:ℝ)^s := by rw [hW, hs']; unfold ps_Wf; norm_num
    have h1 : 1 - 0.223145*s ≤ (0.8:ℝ)^s := by
      rw [rpow_def_of_pos (by norm_num)]
      have := add_one_le_exp (log 0.8 * s)
      have h2 : -0.223145*s ≤ log 0.8 * s := mul_le_mul_of_nonneg_right L8.1 s0
      linarith only [this, h2]
    rw [e]; norm_num
    norm_num at h1
    linarith only [h1]
  -- the convexity tangent in `n`
  have gibbs : n * (log n - log 0.1) + (1-n) * (log (1-n) - log 0.9) ≥ 0 := by
    have h1 := one_sub_inv_le_log_of_pos (x := n/0.1) (by positivity)
    have h2 := one_sub_inv_le_log_of_pos (x := (1-n)/0.9) (div_pos (by linarith) (by norm_num))
    rw [log_div np.ne' (by norm_num), inv_div] at h1
    rw [log_div (by linarith) (by norm_num), inv_div] at h2
    have h3 := mul_le_mul_of_nonneg_left h1 np.le
    have h4 := mul_le_mul_of_nonneg_left h2 (show 0 ≤ 1-n by linarith)
    have e1 : n * (1 - 0.1/n) = n - 0.1 := by field_simp
    have e2 : (1-n) * (1 - 0.9/(1-n)) = 1 - n - 0.9 := by
      have : (1-n) ≠ 0 := by linarith
      field_simp
    linarith only [h3, h4, e1, e2]
  -- value at `n = .1`
  obtain ⟨Ψ1, hΨ1⟩ : ∃ Ψ1, Ψ1 = 0.1 * (log 0.1 - log W) + 0.9 * (log 0.9 - log (1-W)) := ⟨_, rfl⟩
  have tang : Ψ1 + t' * ((log 0.9 - log 0.1) + (log W - log (1-W))) ≤ Ψ := by
    have en : n = 0.1 - t' := by linarith
    have e : Ψ - (Ψ1 + t' * ((log 0.9 - log 0.1) + (log W - log (1-W))))
        = n * (log n - log 0.1) + (1-n) * (log (1-n) - log 0.9) := by
      rw [eΨ, hΨ1, en]; ring
    linarith only [e, gibbs]
  have Ψ1low : 0.22628 - 0.11158*s + 0.0234*s^2 ≤ Ψ1 :=
    hΨ1 ▸ s10_psi1 s0 s9 (by rw [hW, hs']; unfold ps_Wf; norm_num) W1 W4
  have D0 : 0.1926 + 1.57*t' + 0.22*x ≤ (1-b)*Ψ := by
    have es : (1-b) * (1+s) = 1 := by rw [hs']; field_simp; ring
    have eb : b = 0.1 - x := by linarith
    have A : 0.1926 + 0.22*x ≤ (1-b)*Ψ1 := by
      have h1 : (1-b) * (0.22628 - 0.11158*s + 0.0234*s^2) ≤ (1-b)*Ψ1 := mul_le_mul_of_nonneg_left Ψ1low m0.le
      have e2 : (1-b) * s = b := by rw [hs']; field_simp
      have e3 : (1-b) * (0.22628 - 0.11158*s + 0.0234*s^2) = 0.22628*(1-b) - 0.11158*b + 0.0234*(b*s) := by
        linear_combination (-0.11158 + 0.0234*s) * e2
      have e4 : b^2 ≤ b*s := by
        have : b ≤ s := by rw [hs', le_div_iff₀ m0]; nlinarith only [hb]
        have := mul_le_mul_of_nonneg_left this hb.le
        nlinarith only [this]
      have e5 : b^2 = 0.01 - 0.2*x + x^2 := by rw [eb]; ring
      nlinarith only [h1, e3, e4, e5, eb, x0, sq_nonneg x]
    have B : 1.57 ≤ (1-b) * ((log 0.9 - log 0.1) + (log W - log (1-W))) := by
      have h1 : log 0.6 ≤ log 0.61 := log_le_log (by norm_num) (by norm_num)
      have h2 : log (1-W) ≤ log 0.6099 := log_le_log W1' (by linarith only [W1])
      have h3 : log 0.3901 ≤ log W := log_le_log (by norm_num) W1
      have a1 := (s10_log (y := 0.6099/0.3901) (by norm_num)).2
      rw [log_div (by norm_num) (by norm_num)] at a1
      norm_num at a1
      have e1 : log 0.6099 = log (6099/10000) := by norm_num
      have e2 : log 0.3901 = log (3901/10000) := by norm_num
      have K : 1.7500 ≤ (log 0.9 - log 0.1) + (log W - log (1-W)) := by
        linarith only [h2, h3, a1, e1, e2, L9.1, L1']
      have := mul_le_mul (show (0.9:ℝ) ≤ 1-b by linarith) K (by norm_num) m0.le
      linarith only [this]
    have C := mul_le_mul_of_nonneg_left tang m0.le
    have E := mul_le_mul_of_nonneg_left B t0
    nlinarith only [A, C, E]
  have dlow : 0.1954 + 1.53*t' + 0.18*x ≤ d := by
    have e1 : d = (1-b)*Ψ + 4*b*n/(3*(1-b)) * ((1-b)*Ψ) := by rw [dΨ]; field_simp
    have e2 : 0.01481 - 0.149*t' - 0.165*x ≤ 4*b*n/(3*(1-b)) := by
      rw [le_div_iff₀ (by linarith)]
      have eb : b = 0.1 - x := by linarith
      have en : n = 0.1 - t' := by linarith
      rw [eb, en]; nlinarith only [t0, x0, mul_nonneg x0 t0, sq_nonneg x]
    have e3 : 0 ≤ 4*b*n/(3*(1-b)) := div_nonneg (by positivity) (by linarith)
    have e4 := mul_le_mul_of_nonneg_left D0 e3
    have e5 := mul_le_mul_of_nonneg_right e2 (show 0 ≤ 0.1926 + 1.57*t' + 0.22*x by positivity)
    rw [e1]
    nlinarith only [D0, e4, e5, t0, x0, t1, x1, mul_nonneg t0 t0, mul_nonneg x0 x0, mul_nonneg x0 t0,
      mul_nonneg t0 (show 0 ≤ 0.03 - t' by linarith), mul_nonneg x0 (show 0 ≤ 0.1 - x by linarith),
      mul_nonneg t0 (show 0 ≤ 0.1 - x by linarith)]
  have dup : d ≤ 0.29 := by
    have Ψ0 : Ψ ≤ 0.2857 := by rw [eΨ]; exact s10_psiUp n0 n1 W1 W4
    have f1 : 1 - b + 4*b*n/3 ≤ 1 := by nlinarith only [hb, n1]
    have f0 : 0 ≤ 1 - b + 4*b*n/3 := by nlinarith only [hb, b1, np, mul_pos hb np]
    have Ψp : 0 ≤ (1-b)*Ψ := le_trans (by positivity) D0
    have Ψp' : 0 ≤ Ψ := nonneg_of_mul_nonneg_right Ψp m0
    rw [dΨ]
    have := mul_le_mul_of_nonneg_right f1 Ψp'
    linarith only [this, Ψ0]
  exact ⟨dlow, dup⟩

set_option maxHeartbeats 400000 in
/-- ASCENT (3): the error integral -/
lemma s10_err {h Q K : ℝ} (h44 : h ≤ 0.44) (Qlow : 0.286 ≤ Q) (K1 : K ≤ 0.4416) :
    K * ((0.20 * log (0.20/0.07)^2 - 2 * (0.20 * (log (0.20/0.07) - 1) + 0.07)) / log (0.39/0.07)^2)
      ≤ Q * exp (-h) * ((0.20 * log (0.20/0.07)^2 - 2 * (0.20 * (log (0.20/0.07) - 1) + 0.07)) / log (0.39/0.07)^2
        + (2 * 0.07 * (exp (log (0.39/0.07)) * (log (0.39/0.07) - 1) + 1) / log (0.39/0.07)^2 - 0.20)) := by
  -- the error integral, (3)
  set l := log (0.39/0.07) with hl
  set lω := log (0.20/0.07) with hlω
  have lb : 1.7176 ≤ l ∧ l ≤ 1.7178 := by
    have a1 := (s10_log (y := 0.39/0.28) (by norm_num))
    norm_num at a1
    have e : l = log (39/28) + 2 * log 2 := by
      rw [hl, show (0.39:ℝ)/0.07 = (39/28) * 2^2 by norm_num, log_mul (by norm_num) (by norm_num), log_pow]; norm_num
    have l2 := log_two_gt_d9
    have l2' := log_two_lt_d9
    constructor <;> linarith only [e, a1.1, a1.2, l2, l2']
  have lωb : 1.0498 ≤ lω ∧ lω ≤ 1.0499 := by
    have a1 := (s10_log (y := 0.20/0.14) (by norm_num))
    norm_num at a1
    have e : lω = log (10/7) + log 2 := by
      rw [hlω, show (0.20:ℝ)/0.07 = (10/7) * 2 by norm_num, log_mul (by norm_num) (by norm_num)]
    have l2 := log_two_gt_d9
    have l2' := log_two_lt_d9
    constructor <;> linarith only [e, a1.1, a1.2, l2, l2']
  set Ip := (0.20 * lω^2 - 2 * (0.20 * (lω - 1) + 0.07)) / l^2 with hIp
  set I1 := 2 * 0.07 * (exp l * (l - 1) + 1) / l^2 - 0.20 with hI1
  have el : exp l = 39/7 := by rw [hl, exp_log (by norm_num)]; norm_num
  have l2p : 0 < l^2 := by nlinarith only [lb.1]
  have Ipb : 0 ≤ Ip ∧ Ip ≤ 0.0206 := by
    have e : 0.20 * lω^2 - 2 * (0.20 * (lω - 1) + 0.07) = 0.2*(lω - 2)*lω + 0.26 := by ring
    have n1' : 0.0603 ≤ 0.20 * lω^2 - 2 * (0.20 * (lω - 1) + 0.07) ∧ 0.20 * lω^2 - 2 * (0.20 * (lω - 1) + 0.07) ≤ 0.0605 := by
      rw [e]; constructor <;> nlinarith only [lωb.1, lωb.2]
    have d1 : 2.950 ≤ l^2 ∧ l^2 ≤ 2.951 := by
      constructor <;> nlinarith only [lb.1, lb.2]
    rw [hIp]
    refine ⟨div_nonneg (by linarith only [n1'.1]) l2p.le, ?_⟩
    rw [div_le_iff₀ l2p]; linarith only [n1'.2, d1.1]
  have I1b : 0.0370 ≤ I1 := by
    rw [hI1, el]
    have d1 : l^2 ≤ 2.9509 := by nlinarith only [lb.1, lb.2]
    have n1' : 0.6995 ≤ 2 * 0.07 * (39/7 * (l - 1) + 1) := by linarith only [lb.1]
    have : 0.237 ≤ 2 * 0.07 * (39/7 * (l - 1) + 1) / l^2 := by
      rw [le_div_iff₀ l2p]; linarith only [n1', d1]
    linarith only [this]
  have err : K * Ip ≤ Q * exp (-h) * (Ip + I1) := by
    have e1 : 0.643 ≤ exp (-h) := by
      have h1 : exp (-0.44) ≤ exp (-h) := exp_le_exp.2 (by linarith)
      have h2 : (0.643:ℝ) ≤ exp (-0.44) := by
        refine s10_le_exp (by norm_num) ?_
        have a1 := (s10_log (y := 1/0.643) (by norm_num)).1
        rw [one_div, log_inv] at a1
        norm_num at a1 ⊢
        linarith only [a1]
      linarith only [h1, h2]
    have e2 : 0.183 ≤ Q * exp (-h) := by
      have := mul_le_mul Qlow e1 (by norm_num) (by linarith)
      linarith only [this]
    have e3 : Ip + 0.0370 ≤ Ip + I1 := by linarith only [I1b]
    have e4 := mul_le_mul e2 e3 (by linarith only [Ipb.1]) (le_trans (by norm_num) e2)
    have e5 := mul_le_mul_of_nonneg_right K1 Ipb.1
    linarith only [e4, e5, Ipb.2]
  exact err

set_option maxHeartbeats 400000 in
/-- ASCENT (4)-(5): the polynomial contradiction -/
lemma s10_final {b n t' x z r d c C Q K : ℝ} (hb : 0 < b) (ht' : t' = 0.10 - n) (hx : x = 0.10 - b)
    (t0 : 0 ≤ t') (t1 : t' ≤ 0.03) (tx : t' ≤ x) (x0 : 0 ≤ x) (x1 : x ≤ 0.10) (n0 : 0.07 ≤ n) (n1 : n ≤ 0.10)
    (logz : log z = log n - b * log (2*n)) (l2n : log (2*n) ≤ log 0.2) (hr : r = n/(1-b)) (r0 : n ≤ r)
    (dlow : 0.1954 + 1.53*t' + 0.18*x ≤ d) (dup : d ≤ 0.29) (clow : 0.7225 ≤ c) (cup : c ≤ 0.7225 + 2.775*x)
    (C0 : 0 < C) (Cup : C ≤ 1.069 + 1.112*t' - 1.676*x) (Cup' : C ≤ 1.069)
    (Qe : Q = 0.304 + 0.30*x - 0.60*t') (hK : K = 0.429 + 0.42*t') (K0 : 0 < K) (K1 : K ≤ 0.4416)
    (Qlow : 0.286 ≤ Q) (QK : Q ≤ K) :
    (K - Q) * (c + C^2 * d^2 / (12*c)) < d * (exp (r * (0.635 * log 0.40 + (1 - 0.635) * log z)) - C * (K + Q)/2) := by
  have np : 0 < n := by linarith
  have m0 : 0 < 1 - b := by linarith
  have d0 : 0 < d := by linarith
  have cpos : 0 < c := by linarith
  have ⟨⟨L4, L4'⟩, ⟨L1, L1'⟩, ⟨L2, L2'⟩⟩ := s10_logs
  -- the contradiction (4)-(5)
  have final : (K - Q) * (c + C^2 * d^2 / (12*c)) < d * (exp (r * (0.635 * log 0.40 + (1 - 0.635) * log z)) - C * (K + Q)/2) := by
    set ds := 0.1954 + 1.53*t' + 0.18*x with hds
    set A := exp (r * (0.635 * log 0.40 + (1 - 0.635) * log z)) with hA
    have Alow : 0.859 + 0.85*t' + 0.049*x ≤ A := by
      refine s10_le_exp (by positivity) ?_
      have h1 : log (0.859 + 0.85*t' + 0.049*x) ≤ log 0.859 + (0.85*t' + 0.049*x)/0.859 := by
        have e : 0.859 + 0.85*t' + 0.049*x = 0.859 * (1 + (0.85*t' + 0.049*x)/0.859) := by ring
        have p1 : 0 < 1 + (0.85*t' + 0.049*x)/0.859 := by positivity
        rw [e, log_mul (by norm_num) p1.ne']
        have := log_le_sub_one_of_pos p1
        linarith only [this]
      have L859 : log 0.859 ≤ -0.151986 := by
        have a1 := (s10_log (y := 1/0.859) (by norm_num)).1
        rw [one_div, log_inv] at a1
        norm_num at a1 ⊢
        linarith only [a1]
      have ln : log 0.1 - t'/n ≤ log n := by
        have g := one_sub_inv_le_log_of_pos (x := n/0.1) (by positivity)
        rw [log_div np.ne' (by norm_num), inv_div] at g
        have e : 1 - 0.1/n = -(t'/n) := by rw [ht']; field_simp; ring
        linarith only [g, e]
      have e40 : log 0.40 = log 0.4 := by norm_num
      -- `-E ≤ 1.42229 + .365 t/n - .58744 b`
      have E : -(0.635 * log 0.40 + (1 - 0.635) * log z) ≤ 1.42230 + 0.365 * (t'/n) - 0.58743 * b := by
        rw [e40, logz]
        have b2 : b * log (2*n) ≤ b * (-1.60942) := mul_le_mul_of_nonneg_left (l2n.trans L2') hb.le
        linarith only [L4, L1, ln, b2, hb]
      have rE : r * (1.42230 + 0.365 * (t'/n) - 0.58743 * b) ≤ 0.151986 - (0.85*t' + 0.049*x)/0.859 := by
        have e : r * (1.42230 + 0.365 * (t'/n) - 0.58743 * b) = (n * (1.42230 - 0.58743*b) + 0.365*t')/(1-b) := by
          rw [hr]; field_simp; ring
        rw [e, div_le_iff₀ m0]
        have eb : b = 0.1 - x := by linarith
        have en : n = 0.1 - t' := by linarith
        have q1 : (0.85*t' + 0.049*x)/0.859 ≤ 0.98953*t' + 0.05705*x := by
          rw [div_le_iff₀ (by norm_num)]; linarith only [t0, x0]
        have q2 := mul_le_mul_of_nonneg_right (show 0.151986 - (0.98953*t' + 0.05705*x) ≤
            0.151986 - (0.85*t' + 0.049*x)/0.859 by linarith only [q1]) m0.le
        refine le_trans ?_ q2
        rw [eb, en]
        nlinarith only [t0, x0, x1, t1, mul_nonneg x0 t0, mul_nonneg x0 (show 0 ≤ 0.1 - x by linarith),
          mul_nonneg t0 (show 0 ≤ 0.1 - x by linarith), mul_nonneg t0 (show 0 ≤ 0.03 - t' by linarith)]
      have r0' : 0 ≤ r := le_trans np.le r0
      have F := (mul_le_mul_of_nonneg_left E r0').trans rE
      rw [mul_neg] at F
      linarith only [F, h1, L859]
    have dds : ds ≤ d := dlow
    have ds0 : 0 < ds := by positivity
    have dsup : ds ≤ 0.260 := by linarith only [hds, t1, x1]
    have Q0 : 0 ≤ Q := by linarith only [Qlow]
    have KQ0 : 0 ≤ K - Q := by linarith only [QK]
    have hs0 : 0 ≤ (K+Q)/2 := by linarith only [Q0, K0]
    have eKQ : (K+Q)/2 = 0.3665 + 0.15*x - 0.09*t' := by rw [hK, Qe]; ring
    have AC : 0.467 + 0.50*x + 0.53*t' ≤ A - C*(K+Q)/2 := by
      have h1 : C*(K+Q)/2 ≤ (1.069 + 1.112*t' - 1.676*x) * (0.3665 + 0.15*x - 0.09*t') := by
        rw [mul_div_assoc, eKQ]
        exact mul_le_mul_of_nonneg_right Cup (by linarith only [x0, t1])
      nlinarith only [h1, Alow, t0, x0, x1, t1, tx, mul_nonneg x0 (show 0 ≤ 0.03 - t' by linarith),
        mul_nonneg t0 t0, mul_nonneg x0 x0, mul_nonneg x0 (show 0 ≤ 0.1 - x by linarith)]
    have mono : ds * (A - C*(K+Q)/2) - (K-Q) * (c + C^2 * ds^2/(12*c)) ≤
        d * (A - C*(K+Q)/2) - (K-Q) * (c + C^2 * d^2/(12*c)) := by
      have e : d * (A - C*(K+Q)/2) - (K-Q) * (c + C^2 * d^2/(12*c)) - (ds * (A - C*(K+Q)/2) - (K-Q) * (c + C^2 * ds^2/(12*c)))
          = (d - ds) * (A - C*(K+Q)/2 - (K-Q) * (C^2 * (d + ds)/(12*c))) := by
        field_simp; ring
      have g1 : (K-Q) * (C^2 * (d + ds)/(12*c)) ≤ 0.2 := by
        have C2 : C^2 ≤ 1.143 := by nlinarith only [C0, Cup']
        have g2 : C^2 * (d + ds)/(12*c) ≤ 1 := by
          rw [div_le_one (by positivity)]
          have := mul_le_mul C2 (show d + ds ≤ 0.58 by linarith only [dup, dds]) (by positivity) (by norm_num)
          linarith only [this, clow]
        have g3 : K - Q ≤ 0.16 := by linarith only [K1, Qlow]
        have := mul_le_mul g3 g2 (div_nonneg (mul_nonneg (sq_nonneg _) (by linarith)) (by positivity)) (by norm_num)
        linarith only [this]
      have g4 : 0 ≤ (d - ds) * (A - C*(K+Q)/2 - (K-Q) * (C^2 * (d + ds)/(12*c))) :=
        mul_nonneg (by linarith only [dds]) (by linarith only [g1, AC, x0, t0])
      linarith only [e, g4]
    have B : c + C^2 * ds^2/(12*c) ≤ 0.728 + 2.79*x + 0.10*t' := by
      have C2 : C^2 ≤ 1.142761 := by nlinarith only [C0, Cup']
      have g2 : C^2 * ds^2/(12*c) ≤ 0.13181 * ds^2 := by
        rw [div_le_iff₀ (by positivity)]
        have h1 := mul_le_mul_of_nonneg_right C2 (sq_nonneg ds)
        have h2 := mul_le_mul_of_nonneg_left clow (show 0 ≤ 12 * 0.13181 * ds^2 by positivity)
        nlinarith only [h1, h2, sq_nonneg ds]
      have g3 : 0.13181 * ds^2 ≤ 0.0055 + 0.095*t' + 0.012*x := by
        rw [hds]
        nlinarith only [t0, x0, x1, t1, mul_nonneg x0 (show 0 ≤ 0.1 - x by linarith),
          mul_nonneg t0 (show 0 ≤ 0.03 - t' by linarith), mul_nonneg t0 (show 0 ≤ 0.1 - x by linarith),
          mul_nonneg x0 (show 0 ≤ 0.03 - t' by linarith)]
      linarith only [cup, g2, g3, t0, x0]
    have Cpos : 0 ≤ c + C^2 * ds^2/(12*c) := by positivity
    have main : (K-Q) * (0.728 + 2.79*x + 0.10*t') < ds * (0.467 + 0.50*x + 0.53*t') := by
      have e : K - Q = 0.125 - 0.30*x + 1.02*t' := by rw [hK, Qe]; ring
      rw [e, hds]
      nlinarith only [t0, x0, x1, t1, tx, mul_nonneg x0 t0, sq_nonneg (x - t'), mul_nonneg x0 x0, mul_nonneg t0 t0]
    have F1 := mul_le_mul_of_nonneg_left B KQ0
    have F2 := mul_le_mul_of_nonneg_left AC ds0.le
    linarith only [mono, F1, F2, main]
  exact final

set_option maxHeartbeats 400000 in
/-- ASCENT (1): `q ≤ Q` while `P ≥ .40` -/
theorem s10_ascent {a b : ℝ} {φ : ℝ → ℝ} (hb : 0 < b) (hab : b < a) (hs : a + b < 1) (p : Pr a b φ)
    (ha : 0.90 ≤ a) (ha' : a ≤ 0.93) (t : ℝ) (hP : 0.40 ≤ Pp a b (dens φ) t) :
    Qp a b (dens φ) t ≤ 0.304 + 0.30*(0.10-b) - 0.60*(0.10-(1-a)) := by
  obtain ⟨n, hn⟩ : ∃ n, n = 1 - a := ⟨_, rfl⟩
  have ea : a = 1 - n := by linarith
  obtain ⟨t', ht'⟩ : ∃ t', t' = 0.10 - n := ⟨_, rfl⟩
  obtain ⟨x, hx⟩ : ∃ x, x = 0.10 - b := ⟨_, rfl⟩
  have t0 : 0 ≤ t' := by linarith
  have t1 : t' ≤ 0.03 := by linarith
  have tx : t' ≤ x := by linarith
  have x1 : x ≤ 0.10 := by linarith
  have x0 : 0 ≤ x := by linarith
  have n0 : 0.07 ≤ n := by linarith
  have n1 : n ≤ 0.10 := by linarith
  have bn : b < n := by linarith
  have b1 : b ≤ 0.10 := by linarith
  have np : 0 < n := by linarith
  have m0 : 0 < 1 - b := by linarith
  have ⟨⟨L4, L4'⟩, ⟨L1, L1'⟩, ⟨L2, L2'⟩⟩ := s10_logs
  -- `z`
  obtain ⟨z, hz⟩ : ∃ z, z = n * (2*n)^(-b) := ⟨_, rfl⟩
  have z0 : 0 < z := hz ▸ mul_pos np (rpow_pos_of_pos (by linarith) _)
  have logz : log z = log n - b * log (2*n) := by
    rw [hz, log_mul np.ne' (rpow_pos_of_pos (by linarith) _).ne', log_rpow (by linarith)]; ring
  have l2n : log (2*n) ≤ log 0.2 := log_le_log (by linarith) (by linarith)
  have l2n' : -1.97 ≤ log (2*n) := by
    have h1 : log 0.14 ≤ log (2*n) := log_le_log (by norm_num) (by linarith)
    have a1 := (s10_log (y := 1/0.875) (by norm_num)).2
    rw [one_div, log_inv] at a1
    norm_num at a1
    have e : log 0.14 = log 0.875 + log 0.1 + log 1.6 := by
      rw [← log_mul (by norm_num) (by norm_num), ← log_mul (by norm_num) (by norm_num)]; norm_num
    have a2 := (s10_log (y := 1.6) (by norm_num)).1
    norm_num at a2
    have e' : log (7/8) = log 0.875 := by norm_num
    have e'' : log (8/5) = log 1.6 := by norm_num
    linarith only [h1, a1, a2, e, e', e'', L1]
  have zlt : z < 0.40 := by
    have h1 : log z ≤ log n + 0.197 := by
      rw [logz]
      have h2 : b * (-1.97) ≤ b * log (2*n) := mul_le_mul_of_nonneg_left l2n' hb.le
      linarith only [h2, b1]
    have h3 : log n ≤ log 0.1 := log_le_log np (show n ≤ 0.1 by linarith)
    have : log z < log 0.40 := by rw [show (0.40:ℝ) = 0.4 by norm_num]; linarith only [h1, h3, L1', L4]
    exact (log_lt_log_iff z0 (by norm_num)).1 this
  have zn : n ≤ z := by
    have h1 : log n ≤ log z := by
      rw [logz]
      have : b * log (2*n) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hb.le (by linarith only [l2n, L2'])
      linarith only [this]
    exact (log_le_log_iff np z0).1 h1
  obtain ⟨W1, W4⟩ := s10_W hb b1
  -- the exponent `r`
  obtain ⟨r, hr⟩ : ∃ r, r = n/(1-b) := ⟨_, rfl⟩
  have r0 : n ≤ r := by rw [hr, le_div_iff₀ m0]; nlinarith only [np, hb]
  have r9 : r ≤ 1/9 := by rw [hr, div_le_iff₀ m0]; linarith only [n1, b1]
  have rlow : 1/9 - (10/9)*t' - (10/81)*x ≤ r := by
    rw [hr, le_div_iff₀ m0]
    have eb : b = 0.10 - x := by linarith
    have en : n = 0.10 - t' := by linarith
    rw [eb, en]; nlinarith only [mul_nonneg t0 x0, sq_nonneg x]
  obtain ⟨d, hd⟩ : ∃ d, d = ps_D n b 0.40 := ⟨_, rfl⟩
  have ⟨dlow, dup⟩ := s10_d hb n0 n1 b1 t' x ht' hx t0 t1 tx x1
  rw [← hd] at dlow dup
  have d0 : 0 < d := by linarith
  obtain ⟨c, hc⟩ : ∃ c, c = (1-1.5*b)^2 := ⟨_, rfl⟩
  have clow : 0.7225 ≤ c := by rw [hc]; nlinarith only [b1]
  have cup : c ≤ 0.7225 + 2.775*x := by
    have eb : b = 0.1 - x := by linarith
    rw [hc, eb]; nlinarith only [mul_nonneg x0 (show 0 ≤ 0.1 - x by linarith)]
  obtain ⟨C, hC⟩ : ∃ C, C = 1 - r + 2.25*b*(1-0.20) := ⟨_, rfl⟩
  have Cup : C ≤ 1.069 + 1.112*t' - 1.676*x := by
    have eb : b = 0.1 - x := by linarith
    rw [hC]; linarith only [rlow, eb, t0, x0]
  have Cup' : C ≤ 1.069 := by linarith only [Cup, tx, x0, t0]
  have C0 : 0 < C := by rw [hC]; linarith only [r9, hb]
  obtain ⟨h, hh⟩ : ∃ h, h = C * d / c := ⟨_, rfl⟩
  have cpos : 0 < c := by linarith
  have h0 : 0 ≤ h := hh ▸ div_nonneg (mul_nonneg C0.le d0.le) cpos.le
  have h44 : h ≤ 0.44 := by
    rw [hh, div_le_iff₀ cpos]
    have := mul_le_mul Cup' dup d0.le (by norm_num)
    linarith only [this, clow]
  obtain ⟨Q, hQ⟩ : ∃ Q, Q = 0.304 + 0.30*(0.10-b) - 0.60*(0.10-(1-a)) := ⟨_, rfl⟩
  rw [← hQ]
  have Qe : Q = 0.304 + 0.30*x - 0.60*t' := by rw [hQ, hx, ht', hn]
  obtain ⟨K, hK⟩ : ∃ K, K = 0.429 + 0.42*t' := ⟨_, rfl⟩
  have Qlow : 0.286 ≤ Q := by linarith only [Qe, t1, x0]
  have QK : Q ≤ K := by linarith only [Qe, hK, x1, t0]
  -- the ceiling
  have ceil : ∀ s, Qp a b (dens φ) s ≤ K := fun s => by
    rw [hK, ht', hn]
    exact ps_K90 hb hab hs p (by linarith) (by linarith) s
  have K1 : K ≤ 0.4416 := by linarith only [hK, t1]
  have K0 : 0 < K := by linarith only [hK, t0]
  -- `(1-r+2.25b)K < z^r`
  have zr : (1 - r + 2.25*b) * K < z^r := by
    have h1 : (1 - r + 2.25*b) * K ≤ 0.52 := by
      have h2 : 1 - r + 2.25*b ≤ 1.155 := by linarith only [r0, n0, b1]
      have := mul_le_mul h2 K1 K0.le (by norm_num)
      linarith only [this]
    have h3 : (0.07:ℝ)^((1:ℝ)/9) ≤ z^r := by
      have h4 : (0.07:ℝ)^((1:ℝ)/9) ≤ (0.07:ℝ)^r := rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num) r9
      exact h4.trans (rpow_le_rpow (by norm_num) (by linarith only [zn, n0]) (le_trans np.le r0))
    have h5 : (0.6:ℝ) ≤ (0.07:ℝ)^((1:ℝ)/9) := by
      have h6 : ((0.6:ℝ)^(9:ℕ))^((1:ℝ)/9) = 0.6 := by
        rw [one_div]; exact pow_rpow_inv_natCast (by norm_num) (by norm_num)
      rw [← h6]
      exact rpow_le_rpow (by positivity) (by norm_num) (by norm_num)
    linarith only [h1, h3, h5]
  have err := s10_err h44 Qlow K1
  have final := s10_final hb ht' hx t0 t1 tx x0 x1 n0 n1 logz l2n hr r0 dlow dup clow cup
    C0 Cup Cup' Qe hK K0 K1 Qlow QK
  have E := ps_ascent_frozen hb hab hs p (v := 0.40) (Q := Q) (K := K) (μ := 0.635) (ω := 0.20) (ω0 := 0.07) (w1 := 0.39)
  simp only [← hn, ← hz, ← hr, ← hd, ← hc, ← hC, ← hh] at E
  refine E (by linarith) zlt (by norm_num) (by linarith only [W4]) (by linarith only [Qlow]) QK (by linarith)
    (by norm_num) (by linarith) (by norm_num) (by norm_num) (by norm_num) (by linarith only [W1]) (by norm_num) ceil zr ?_ ?_ final t hP
  · exact err
  · exact ps_mean44 h44

end
end Smol1
