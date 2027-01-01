import Pos.S15b
import Pos.S15c
import Pos.S15f

namespace Smol1
open Real MeasureTheory Set

/-! NEXT-LOW: the reduction (1) and the direct comparisons (`P ≥ .012`). -/

/-- (1) of NEXT-LOW: with `F ≤ 1 - Θ` it suffices that `(1/F - 1)(nq)² < (α + nq) P` -/
lemma s15_lowR {n b P q u w M F α : ℝ} (n0 : 0.10 ≤ n) (n1 : n ≤ 0.15) (b0 : 0 < b) (bn : b < n) (b1 : b ≤ 0.13)
    (b2 : 0.13 < n → b ≤ 0.118) (H : Adm (1 - n) b P q u w M) (F0 : 0 < F)
    (FD : F ≤ 1 - q * Kj (1 - n) (u - w + (1 - (1 - n) ^ 2) * q / Gamma (2 - (1 - n)))
      - P * Kj b ((1 - (1 - n) ^ 2) * q / Gamma (2 - (1 - n)) - (1 - n - b)))
    (hα : 4.0401 * (α + n * q) ≤ (1 + 0.22 * b) * (2 * (1 - n - b) + 4.02 * (n * q)))
    (h1 : (1 - F) * (n * q) ^ 2 < (α + n * q) * P * F) :
    s15_R n b P q u w ((1 - (1 - n) ^ 2) * q / Gamma (2 - (1 - n))) := by
  have P0 := H.P0
  have q0 := H.Q0
  have wu := H.wu
  have u1 := H.u1
  obtain ⟨A0', A1, _, _, _, hB⟩ := ps_AB (n := n) (b := b) (q := q) (P := P) (by linarith) n1 b0 bn q0.le P0.le
  unfold s15_R
  set A := (1 - (1 - n) ^ 2) * q / Gamma (2 - (1 - n)) with hA
  set B := (1 - b ^ 2) * P / Gamma (2 - b) with hBd
  simp only
  have nq0 : 0 < n * q := mul_pos (by linarith) q0
  have A0 : 0 < A := lt_of_lt_of_le (by linarith) A0'
  have BP : (1 + 0.22 * b) * P ≤ B := (hB b1).1
  have d0 : 0 < 1 - n - b := by linarith
  have J0 : 0 < n + (1 - u) + A := by linarith
  set D := 1 - q * Kj (1 - n) (u - w + A) - P * Kj b (A - (1 - n - b)) with hD
  have D0 : 0 < D := lt_of_lt_of_le F0 FD
  refine ⟨D0, J0, ?_⟩
  have B0 : 0 ≤ B := le_trans (by have := P0; positivity) BP
  have sq : (n + b) ^ 2 ≤ n := by
    rcases le_or_gt n 0.13 with h | h
    · have := pow_le_pow_left₀ (show 0 ≤ n + b by linarith) (show n + b ≤ 2 * n by linarith) 2
      have m := mul_le_mul_of_nonneg_left h (show (0:ℝ) ≤ n by linarith)
      nlinarith only [this, m, n0]
    · have := pow_le_pow_left₀ (show 0 ≤ n + b by linarith) (show n + b ≤ n + 0.118 by linarith [b2 h]) 2
      nlinarith only [this, h, n1]
  have e : A + 2 * (1 - (1 - n - b)) * B - A = 2 * (n + b) * B := by ring
  rw [e]
  have fr : (2 * (n + b) * B) ^ 2 / (n + (1 - u) + A) ≤ 4 * B ^ 2 := by
    rw [div_le_iff₀ J0]
    have h2 := mul_le_mul_of_nonneg_left (show (n + b) ^ 2 ≤ n + (1 - u) + A by linarith)
      (show 0 ≤ 4 * B ^ 2 by positivity)
    nlinarith only [h2]
  -- `A² (1/D - 1) < 2 (d + A) B`
  have key : A ^ 2 / D < A ^ 2 + 2 * (1 - n - b) * B + 2 * A * B := by
    have h3 : (1 - F) * A ^ 2 < F * (2 * (1 - n - b) * B + 2 * A * B) := by
      rcases le_or_gt 1 F with c | c
      · have m1 : (1 - F) * A ^ 2 ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (by linarith) (sq_nonneg A)
        have m2 : 0 < F * (2 * (1 - n - b) * B + 2 * A * B) := by
          have B1 : 0 < B := lt_of_lt_of_le (by have := P0; positivity) BP
          have := mul_pos d0 B1
          have := mul_pos A0 B1
          exact mul_pos F0 (by linarith)
        linarith
      set s := 2.01 * (n * q) with hs
      have s0 : 0 < s := by positivity
      have As : A ≤ s := by rw [hs]; linarith
      -- at `A = s`
      have h4 : (1 - F) * s ^ 2 < F * (2 * (1 - n - b) * B + 2 * s * B) := by
        have c0 : 0 ≤ 2 * (1 - n - b) + 4.02 * (n * q) := by linarith
        have m1 := mul_le_mul_of_nonneg_left BP c0
        have m2 := mul_le_mul_of_nonneg_right hα P0.le
        have m3 : 4.0401 * (α + n * q) * P ≤ 2 * (1 - n - b) * B + 2 * s * B := by
          rw [hs]
          nlinarith only [m1, m2]
        have m4 := mul_le_mul_of_nonneg_left m3 F0.le
        rw [hs] at m4 ⊢
        nlinarith only [m4, h1]
      -- the quotient decreases in `A`
      have As2 : A ^ 2 ≤ s ^ 2 := pow_le_pow_left₀ A0.le As 2
      have t1 : (1 - F) * A ^ 2 * s ^ 2 < F * (2 * (1 - n - b) * B * A ^ 2 + 2 * s * B * A ^ 2) := by
        have := mul_lt_mul_of_pos_left h4 (pow_pos A0 2)
        nlinarith only [this]
      have t2 : F * (2 * (1 - n - b) * B * A ^ 2 + 2 * s * B * A ^ 2)
          ≤ F * (2 * (1 - n - b) * B + 2 * A * B) * s ^ 2 := by
        have u1' := mul_le_mul_of_nonneg_left As2 (show 0 ≤ 2 * (1 - n - b) * B by positivity)
        have u2 : s * B * A ^ 2 ≤ A * B * s ^ 2 := by
          have := mul_le_mul_of_nonneg_left As (show 0 ≤ s * B * A by positivity)
          nlinarith only [this]
        have := mul_le_mul_of_nonneg_left (show 2 * (1 - n - b) * B * A ^ 2 + 2 * s * B * A ^ 2
          ≤ (2 * (1 - n - b) * B + 2 * A * B) * s ^ 2 by nlinarith only [u1', u2]) F0.le
        nlinarith only [this]
      exact lt_of_mul_lt_mul_right (lt_of_lt_of_le t1 t2) (sq_nonneg s)
    have h5 : A ^ 2 / F < A ^ 2 + 2 * (1 - n - b) * B + 2 * A * B := by
      rw [div_lt_iff₀ F0]
      nlinarith only [h3]
    exact lt_of_le_of_lt (div_le_div_of_nonneg_left (sq_nonneg A) F0 FD) h5
  nlinarith only [key, fr]

/-- the coefficient condition of `s15_lowR` with `α = .371` -/
lemma s15_low_α {n b q : ℝ} (n0 : 0.10 ≤ n) (n1 : n ≤ 0.15) (b0 : 0 < b) (bn : b < n) (b1 : b ≤ 0.13)
    (b2 : 0.13 < n → b ≤ 0.118) (q0 : 0 < q) (q1 : q ≤ 0.28) :
    4.0401 * (0.371 + n * q) ≤ (1 + 0.22 * b) * (2 * (1 - n - b) + 4.02 * (n * q)) := by
  have nq0 : 0 ≤ n * q := mul_nonneg (by linarith) q0.le
  have nq1 : n * q ≤ 0.15 * 0.28 := mul_le_mul n1 q1 q0.le (by norm_num)
  have main : 0.75 ≤ (1 + 0.22 * b) * (1 - n - b) := by
    rcases le_or_gt n 0.13 with h | h
    · have := mul_le_mul (show (1:ℝ) + 0.22 * b ≤ 1 + 0.22 * b from le_rfl) (show 0.87 - b ≤ 1 - n - b by linarith)
        (show (0:ℝ) ≤ 0.87 - b by linarith) (show (0:ℝ) ≤ 1 + 0.22 * b by linarith)
      have := mul_nonneg b0.le (show 0 ≤ 0.13 - b by linarith)
      nlinarith
    · have hb' := b2 h
      have := mul_le_mul (show (1:ℝ) + 0.22 * b ≤ 1 + 0.22 * b from le_rfl) (show 0.85 - b ≤ 1 - n - b by linarith)
        (show (0:ℝ) ≤ 0.85 - b by linarith) (show (0:ℝ) ≤ 1 + 0.22 * b by linarith)
      have := mul_nonneg b0.le (show 0 ≤ 0.118 - b by linarith)
      nlinarith
  have m : 0 ≤ 4.02 * 0.22 * b * (n * q) := mul_nonneg (by positivity) nq0
  nlinarith only [main, m, nq1]

/-- `M₁ ≤ 1` at heights `≥ .20` below the level `p` -/
lemma s15_low_M1 {n q u w M : ℝ} (n0 : 0 ≤ n) (n1 : n ≤ 0.15) (q2 : 0.20 ≤ q) (wu : w ≤ u) (u1 : u < 1)
    (w0 : 0 < w) (w1 : w ≤ 0.1383) (M0 : 0 < M) (M4 : M ≤ 4) (I1 : q * (2 - u - w) ≤ M ^ n * (1 - u))
    (hM : M ≤ 1 + w + (3 * w - 1) * ((1 - u) / (1 - w))) : M ≤ 1 := by
  have l0 : 0 < 1 - w := by linarith
  have g0 : 0 < 1 - u := by linarith
  have q0 : 0 < q := by linarith
  have R : ∀ c : ℝ, M ^ n ≤ c → c ≤ 1.232 → q < c → M ≤ 1 + w - (1 - 3 * w) * (0.20 / (c - 0.20)) := by
    intro c hc c1 qc
    have c0 : 0 < c - 0.20 := by linarith
    have h1 : 0.20 / (c - 0.20) ≤ (1 - u) / (1 - w) := by
      rw [div_le_div_iff₀ c0 l0]
      have h2 := I1.trans (mul_le_mul_of_nonneg_right hc g0.le)
      have h3 : 0.20 * (2 - u - w) ≤ q * (2 - u - w) := mul_le_mul_of_nonneg_right q2 (by linarith)
      nlinarith only [h2, h3]
    have h4 := mul_le_mul_of_nonneg_left h1 (show 0 ≤ 1 - 3 * w by linarith)
    linarith
  have Mn : M ^ n ≤ 1.232 := by
    refine (rpow_le_rpow M0.le M4 n0).trans ?_
    refine (rpow_le_rpow_of_exponent_le (by norm_num) (show n ≤ (3:ℕ) / (20:ℕ) by push_cast; linarith)).trans ?_
    exact s15_rp_le (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have qc : q < 1.232 := by
    by_contra c
    push Not at c
    have h3 := mul_le_mul_of_nonneg_right c (show 0 ≤ 2 - u - w by linarith)
    have h4 := I1.trans (mul_le_mul_of_nonneg_right Mn g0.le)
    linarith
  have first := R 1.232 Mn le_rfl qc
  have M25 : M ≤ 1.026 := by
    have e : (0.1937:ℝ) ≤ 0.20 / (1.232 - 0.20) := by norm_num
    have := mul_le_mul_of_nonneg_left e (show 0 ≤ 1 - 3 * w by linarith)
    linarith
  have Mn2 : M ^ n ≤ 1.026 := by
    rcases le_total M 1 with c | c
    · exact (rpow_le_one M0.le c n0).trans (by norm_num)
    · refine (rpow_le_rpow_of_exponent_le c (show n ≤ 1 by linarith)).trans ?_
      rw [rpow_one]; exact M25
  have qc2 : q < 1.026 := by
    by_contra c
    push Not at c
    have h3 := mul_le_mul_of_nonneg_right c (show 0 ≤ 2 - u - w by linarith)
    have h4 := I1.trans (mul_le_mul_of_nonneg_right Mn2 g0.le)
    linarith
  have second := R 1.026 Mn2 (by norm_num) qc2
  have e : (0.242:ℝ) ≤ 0.20 / (1.026 - 0.20) := by norm_num
  have := mul_le_mul_of_nonneg_left e (show 0 ≤ 1 - 3 * w by linarith)
  linarith

/-- the numeric test of (1): convex in `P`, so it is enough at `.012` and `.108` -/
lemma s15_low_test {Q1 Qm P g : ℝ} (Q0 : 0 ≤ Q1) (QQ : Q1 ≤ Qm)
    (P0 : 0.012 ≤ P) (P1 : P ≤ 0.108) (g1 : g ≤ 1)
    (e1 : (1 - (g - 0.422 * 0.012)) * Qm ^ 2 < (0.371 + Qm) * 0.012 * (g - 0.422 * 0.012))
    (e2 : (1 - (g - 0.422 * 0.108)) * Qm ^ 2 < (0.371 + Qm) * 0.108 * (g - 0.422 * 0.108))
    (F0 : 0 < g - 0.422 * P) :
    (1 - (g - 0.422 * P)) * Q1 ^ 2 < (0.371 + Q1) * P * (g - 0.422 * P) := by
  have Qm0 : 0 ≤ Qm := Q0.trans QQ
  -- at `Qm`
  have h : (1 - (g - 0.422 * P)) * Qm ^ 2 < (0.371 + Qm) * P * (g - 0.422 * P) := by
    set t := (P - 0.012) / 0.096 with ht
    have t0 : 0 ≤ t := div_nonneg (by linarith) (by norm_num)
    have t1 : t ≤ 1 := by rw [ht, div_le_one (by norm_num)]; linarith
    have eP : P = 0.012 + 0.096 * t := by rw [ht]; ring
    clear_value t
    have m1 := mul_le_mul_of_nonneg_left e1.le (sub_nonneg.2 t1)
    have m2 := mul_le_mul_of_nonneg_left e2.le t0
    have cv : 0 ≤ (0.371 + Qm) * 0.422 * 0.096 ^ 2 * (t * (1 - t)) :=
      mul_nonneg (by positivity) (mul_nonneg t0 (by linarith))
    rcases eq_or_lt_of_le t0 with c | c
    · rw [eP, ← c]; simpa using e1
    have m3 := mul_lt_mul_of_pos_left e2 c
    rw [eP]
    nlinarith only [m1, m3, cv]
  have hF1 : 0 ≤ 1 - (g - 0.422 * P) := by linarith
  have P00 : 0 ≤ P := by linarith
  -- the quotient `Q²/(α+Q)` increases
  have h2 : Q1 ^ 2 * (0.371 + Qm) ≤ Qm ^ 2 * (0.371 + Q1) := by
    have : 0 ≤ (Qm - Q1) * (0.371 * (Qm + Q1) + Qm * Q1) :=
      mul_nonneg (by linarith) (add_nonneg (by linarith) (mul_nonneg Qm0 Q0))
    nlinarith only [this]
  have a1 : 0 < 0.371 + Qm := by linarith
  have a2 : 0 < 0.371 + Q1 := by linarith
  have m1 := mul_le_mul_of_nonneg_left h2 hF1
  have m2 := mul_lt_mul_of_pos_left h a2
  refine lt_of_mul_lt_mul_right ?_ a1.le
  nlinarith only [m1, m2]

/-- `q (2.066 + .92 z_v) ≤ .556` with `z = 1 - 1.8 q`, `q ≤ .20` -/
lemma s15_low_f1 {q : ℝ} (q0 : 0 < q) (q3 : q ≤ 0.20) :
    q * (2.066 + 0.92 * (((1 - 1.8 * q) + (1 + (1 - 1.8 * q)) * 0.0455)
      / (1 - (1 + (1 - 1.8 * q)) * 0.0455))) ≤ 0.556 := by
  have d : 0 < 1 - (1 + (1 - 1.8 * q)) * 0.0455 := by linarith
  have h : ((1 - 1.8 * q) + (1 + (1 - 1.8 * q)) * 0.0455) / (1 - (1 + (1 - 1.8 * q)) * 0.0455)
      ≤ (0.556 / q - 2.066) / 0.92 := by
    rw [div_le_div_iff₀ d (by norm_num), ← sub_nonneg]
    have e : (0.556 / q - 2.066) * (1 - (1 + (1 - 1.8 * q)) * 0.0455)
        - ((1 - 1.8 * q) + (1 + (1 - 1.8 * q)) * 0.0455) * 0.92
        = ((0.556 - 2.066 * q) * (1 - (1 + (1 - 1.8 * q)) * 0.0455)
          - q * ((1 - 1.8 * q) + (1 + (1 - 1.8 * q)) * 0.0455) * 0.92) / q := by
      field_simp
    rw [e]
    refine div_nonneg ?_ q0.le
    nlinarith only [q3, q0, mul_nonneg (sub_nonneg.2 q3) (show (0:ℝ) ≤ 1 by norm_num),
      mul_nonneg (sub_nonneg.2 q3) q0.le]
  have h2 := mul_le_mul_of_nonneg_left h (show (0:ℝ) ≤ 0.92 by norm_num)
  rw [mul_div_cancel₀ _ (by norm_num : (0.92:ℝ) ≠ 0)] at h2
  have h3 := mul_le_mul_of_nonneg_left (show 2.066 + 0.92 * (((1 - 1.8 * q) + (1 + (1 - 1.8 * q)) * 0.0455)
    / (1 - (1 + (1 - 1.8 * q)) * 0.0455)) ≤ 0.556 / q by linarith) q0.le
  rwa [mul_div_cancel₀ _ q0.ne'] at h3

/-- `q (2.066 + .92 z_v) ≤ .719` with `z = 1 - 2 q`, `q ≤ .28` -/
lemma s15_low_f2 {q : ℝ} (q0 : 0 < q) (q3 : q ≤ 0.28) :
    q * (2.066 + 0.92 * (((1 - 2 * q) + (1 + (1 - 2 * q)) * 0.0455)
      / (1 - (1 + (1 - 2 * q)) * 0.0455))) ≤ 0.719 := by
  have d : 0 < 1 - (1 + (1 - 2 * q)) * 0.0455 := by linarith
  have h : ((1 - 2 * q) + (1 + (1 - 2 * q)) * 0.0455) / (1 - (1 + (1 - 2 * q)) * 0.0455)
      ≤ (0.719 / q - 2.066) / 0.92 := by
    rw [div_le_div_iff₀ d (by norm_num), ← sub_nonneg]
    have e : (0.719 / q - 2.066) * (1 - (1 + (1 - 2 * q)) * 0.0455)
        - ((1 - 2 * q) + (1 + (1 - 2 * q)) * 0.0455) * 0.92
        = ((0.719 - 2.066 * q) * (1 - (1 + (1 - 2 * q)) * 0.0455)
          - q * ((1 - 2 * q) + (1 + (1 - 2 * q)) * 0.0455) * 0.92) / q := by
      field_simp
    rw [e]
    refine div_nonneg ?_ q0.le
    nlinarith only [q3, q0, mul_nonneg (sub_nonneg.2 q3) (show (0:ℝ) ≤ 1 by norm_num),
      mul_nonneg (sub_nonneg.2 q3) q0.le]
  have h2 := mul_le_mul_of_nonneg_left h (show (0:ℝ) ≤ 0.92 by norm_num)
  rw [mul_div_cancel₀ _ (by norm_num : (0.92:ℝ) ≠ 0)] at h2
  have h3 := mul_le_mul_of_nonneg_left (show 2.066 + 0.92 * (((1 - 2 * q) + (1 + (1 - 2 * q)) * 0.0455)
    / (1 - (1 + (1 - 2 * q)) * 0.0455)) ≤ 0.719 / q by linarith) q0.le
  rwa [mul_div_cancel₀ _ q0.ne'] at h3

/-- NEXT-LOW, direct comparisons: `P ≥ .012` -/
lemma s15_low_direct {n b P q u w M : ℝ} (n0 : 0.10 ≤ n) (n1 : n ≤ 0.15) (b0 : 0 < b) (bn : b < n) (b1 : b ≤ 0.13)
    (b2 : 0.13 < n → b ≤ 0.118) (H : Adm (1 - n) b P q u w M) (q3 : q ≤ 0.28) (P0 : 0.012 ≤ P) (P1 : P ≤ 0.108)
    (hM : M ≤ 1 + w + (3 * w - 1) * ((1 - u) / (1 - w))) :
    s15_R n b P q u w ((1 - (1 - n) ^ 2) * q / Gamma (2 - (1 - n))) := by
  have q0 := H.Q0
  have w0 := H.w0
  have wu := H.wu
  have u1 := H.u1
  have M0 := H.M0
  have M4 := H.M4
  have I1 : q * (2 - u - w) ≤ M ^ n * (1 - u) := by
    have := H.I1; rwa [show 1 - (1 - n) = n by ring] at this
  have k0 : 0 ≤ u - w := by linarith
  have k1 : u - w < 1 := by linarith
  -- the direct bound at one pair `(z, g)`
  have main : ∀ z g Qm : ℝ, z ≤ 1 - 1.8 * q → (u - w) / (2 - (u - w)) ≤ z → 0.281 ≤ g → g ≤ 1 → n * q ≤ Qm →
      q * (2.066 + 0.92 * ((z + (1 + z) * 0.0455) / (1 - (1 + z) * 0.0455))) ≤ 1 - g →
      (1 - (g - 0.422 * 0.012)) * Qm ^ 2 < (0.371 + Qm) * 0.012 * (g - 0.422 * 0.012) →
      (1 - (g - 0.422 * 0.108)) * Qm ^ 2 < (0.371 + Qm) * 0.108 * (g - 0.422 * 0.108) →
      s15_R n b P q u w ((1 - (1 - n) ^ 2) * q / Gamma (2 - (1 - n))) := by
    intro z g Qm zq hz g0 g1 nq hf e1 e2
    have z1 : z ≤ 1 := by linarith
    obtain ⟨A0', A1, _⟩ := ps_AB (n := n) (b := b) (q := q) (P := P) (by linarith) n1 b0 bn q0.le H.P0.le
    have F0 : 0 < g - 0.422 * P := by linarith
    have FD : g - 0.422 * P ≤ 1 - q * Kj (1 - n) (u - w + (1 - (1 - n) ^ 2) * q / Gamma (2 - (1 - n)))
        - P * Kj b ((1 - (1 - n) ^ 2) * q / Gamma (2 - (1 - n)) - (1 - n - b)) := by
      set A := (1 - (1 - n) ^ 2) * q / Gamma (2 - (1 - n)) with hA
      have nq2 : n * q ≤ 0.15 * 0.28 := mul_le_mul n1 q3 q0.le (by norm_num)
      have A91 : A ≤ 0.091 := by
        refine A1.trans ?_; linarith
      have A0 : 0 ≤ A := le_trans (by have := mul_pos (show (0:ℝ) < n by linarith) q0; linarith) A0'
      have zv := s15_zv A0 A91 k0 k1 z1 hz
      have z0 : 0 ≤ z := le_trans (div_nonneg k0 (by linarith)) hz
      have kA : u - w + A ≤ 1.05 := by
        have kz := (div_le_iff₀ (show 0 < 2 - (u - w) by linarith)).1 hz
        have kh : u - w ≤ (1 + z) / 2 := by
          by_contra c
          have m := mul_lt_mul_of_pos_right (not_le.1 c) (show 0 < 1 + z by linarith)
          nlinarith only [m, kz, sq_nonneg (1 - z)]
        have A3 : A ≤ 0.31 * q := by
          refine A1.trans ?_
          have := mul_le_mul_of_nonneg_right n1 q0.le
          linarith
        linarith
      have Z0 : 0 ≤ (z + (1 + z) * 0.0455) / (1 - (1 + z) * 0.0455) :=
        div_nonneg (by linarith) (by linarith)
      have hKa := (s15_Ka (n := n) (x := u - w + A) (by linarith) n1 (by linarith) Z0 zv).1 kA
      have hKb : Kj b (A - (1 - n - b)) ≤ 0.422 :=
        (ps_Kb_next (v := A) (B := 0.13) (r0 := 0.422) (r1 := 0.442) b0 bn (by linarith) n1
          (Or.inr (Or.inr ⟨rfl, rfl, rfl⟩)) b1 (by linarith)).1 A0
      have m1 := (mul_le_mul_of_nonneg_left hKa q0.le).trans hf
      have m2 := mul_le_mul_of_nonneg_left hKb H.P0.le
      linarith
    have T := s15_low_test (Q1 := n * q) (Qm := Qm) (P := P) (g := g) (mul_nonneg (by linarith) q0.le) nq P0 P1 g1
      e1 e2 F0
    exact s15_lowR n0 n1 b0 bn b1 b2 H F0 FD (s15_low_α n0 n1 b0 bn b1 b2 q0 q3) T
  rcases le_or_gt 0.20 q with c | c
  · have w13 : w ≤ 0.1383 := by
      have uq : u / q ≤ 5 := by rw [div_le_iff₀ q0]; linarith
      have u0 : 0 ≤ u / q := div_nonneg (by linarith) q0.le
      have e : b / (1 - n) ≤ (13:ℕ) / (85:ℕ) := by
        rw [div_le_iff₀ (by linarith)]
        push_cast
        rcases le_or_gt n 0.13 with h | h
        · linarith
        · linarith [b2 h]
      have h5 : (u / q) ^ (b / (1 - n)) ≤ 1.28 := by
        refine (rpow_le_rpow u0 uq (div_nonneg b0.le (by linarith))).trans ?_
        refine (rpow_le_rpow_of_exponent_le (by norm_num) e).trans ?_
        exact s15_rp_le (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have := H.wP.trans (mul_le_mul_of_nonneg_left h5 H.P0.le)
      linarith
    have M1 : M ≤ 1 := s15_low_M1 (by linarith) n1 c wu u1 w0 w13 M0 M4 I1 hM
    have Mn : M ^ n ≤ 1 := rpow_le_one M0.le M1 (by linarith)
    have I2 : q * (2 - u - w) ≤ 1 * (1 - u) := I1.trans (mul_le_mul_of_nonneg_right Mn (by linarith))
    have hk := s15_k (N := 1) wu u1 one_pos (by linarith) I2
    rw [div_one] at hk
    have hz : (u - w) / (2 - (u - w)) ≤ 1 - 2 * q := by
      have j0 : 0 ≤ 1 - 2 * q := by linarith
      rw [le_div_iff₀ (by linarith)] at hk
      rw [div_le_iff₀ (by linarith)]
      have := mul_nonneg w0.le j0
      linarith
    have nq : n * q ≤ 0.042 := by
      have := mul_le_mul n1 q3 q0.le (by norm_num : (0:ℝ) ≤ 0.15)
      linarith
    exact main (1 - 2 * q) 0.281 0.042 (by linarith) hz le_rfl (by norm_num) nq
      ((s15_low_f2 q0 q3).trans (by norm_num)) (by norm_num) (by norm_num)
  · have hz := s15_z (n := n) (q := q) (u := u) (w := w) (M := M) (by linarith) n1 q0 (by linarith) wu w0 u1 M0 H.M1 I1
    have nq : n * q ≤ 0.03 := by
      have := mul_le_mul n1 c.le q0.le (by norm_num : (0:ℝ) ≤ 0.15)
      linarith
    exact main (1 - 1.8 * q) 0.444 0.03 (by linarith) hz (by norm_num) (by norm_num) nq
      ((s15_low_f1 q0 c.le).trans (by norm_num)) (by norm_num) (by norm_num)

end Smol1
