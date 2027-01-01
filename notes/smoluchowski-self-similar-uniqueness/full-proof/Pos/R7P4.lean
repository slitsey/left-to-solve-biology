import Pos.R7P3
import Pos.R6d
/-! R7, paper section 3: finishing for `z ≥ .40`. One lemma per printed row of the table. -/
open Real Set
namespace Smol1
noncomputable section

/-- `I + J w + K w²` of the paper -/
def r7P (Ys ds δ ξ s φ A C0 D E q T H t w : ℝ) : ℝ :=
  (-Ys + s * ds - δ + q * (0.336 * ξ - 0.79 * s - s ^ 2 / (4 * φ)) + (D + E) * t)
  + (A * T + 0.336 * C0 * H - 0.7 - ξ + 0.9 * ξ * q - 2 * E * t) * w
  + (0.9 * C0 * H + E * t) * w ^ 2

/-- one endpoint with its printed triple -/
lemma r7_row {I J K p u v w : ℝ} (hI : p ≤ I) (hJ : -J ≤ u) (hK : v ≤ K) (p0 : 0 < p) (v0 : 0 < v)
    (d : u ^ 2 < 4 * p * v) (w0 : 0 ≤ w) : 0 < I + J * w + K * w ^ 2 := by
  have h := r6_quad (I := p) (J := -u) (K := v) (w := w) p0 v0 (by rw [neg_sq]; exact d)
  have h1 := mul_le_mul_of_nonneg_right (show -u ≤ J by linarith) w0
  have h2 := mul_le_mul_of_nonneg_right hK (sq_nonneg w)
  linarith only [h, h1, h2, hI]

/-- affine in `(q, T, H, t)` -/
lemma r7_pmix {Ys ds δ ξ s φ A C0 D E q0 q1 T0 T1 H0 H1 t0 t1 q T H t w σ : ℝ} (σ0 : 0 ≤ σ) (σ1 : σ ≤ 1)
    (h0 : 0 < r7P Ys ds δ ξ s φ A C0 D E q0 T0 H0 t0 w) (h1 : 0 < r7P Ys ds δ ξ s φ A C0 D E q1 T1 H1 t1 w)
    (eq : q = (1 - σ) * q0 + σ * q1) (eT : T = (1 - σ) * T0 + σ * T1) (eH : H = (1 - σ) * H0 + σ * H1)
    (et : t = (1 - σ) * t0 + σ * t1) : 0 < r7P Ys ds δ ξ s φ A C0 D E q T H t w := by
  have := r6_mix σ0 σ1 h0 h1
  refine lt_of_lt_of_eq this ?_
  unfold r7P
  rw [eq, eT, eH, et]
  ring

/-! ## zero ends (paper's table at `q = 0`) -/
lemma r7_z1 {w : ℝ} (w0 : 0 ≤ w) : 0 < r7P (0.258 - 0.1 * 0.2) 0.22 0 0.2 1.1 0.52 0.75 0 0.4 0.375 0 2.66 0 0 w ∧
    0 < r7P (0.258 - 0.1 * 0.2) 0.22 0 0.2 1.1 0.52 0.75 0.55 0 1 0 2.66 0 0 w := by
  unfold r7P
  constructor <;> norm_num <;> linarith
lemma r7_z2 {w : ℝ} (w0 : 0 ≤ w) : 0 < r7P (0.258 - 0.1 * 0.99) 0.22 (-0.08 * 0.75) 0.99 0.75 0.44 0.94 0 0.21 0.47 0 2.66 0 0 w ∧
    0 < r7P (0.258 - 0.1 * 0.99) 0.22 (-0.08 * 0.75) 0.99 0.75 0.44 0.75 0.55 0 1 0 2.66 0 0 w := by
  unfold r7P
  constructor <;> norm_num <;> linarith
lemma r7_z3 {w : ℝ} (w0 : 0 ≤ w) : 0 < r7P 0.294 0.4 (0.125 * (0.85 - 0.36 - 0.2)) 0.2 0.85 0.52 0.72 0 0.5 0.36 0 3.35 0 0 w ∧
    0 < r7P 0.294 0.4 (0.125 * (0.85 - 0.36 - 0.2)) 0.2 0.85 0.52 0.89 0.4 0 0.82 0 3.35 0 0 w := by
  unfold r7P
  constructor <;> norm_num <;> linarith
lemma r7_z4 {w : ℝ} (w0 : 0 ≤ w) : 0 < r7P 0.294 0.4 0 0.99 0.78 0.44 0.93 0 0.29 0.465 0 3.35 0 0 w ∧
    0 < r7P 0.294 0.4 0 0.99 0.78 0.44 0.89 0.4 0 0.82 0 3.35 0 0 w := by
  unfold r7P
  constructor <;> norm_num <;> linarith

/-! ## the 22 printed rows -/
lemma r7_r1 {w : ℝ} (w0 : 0 ≤ w) : 0 < r7P (0.258 - 0.1 * 0.2) 0.22 (0) 0.2 1.1 0.52 0.75 0 0.4 0.375 0.1 2.28 0.19 0.183 w ∧
    0 < r7P (0.258 - 0.1 * 0.2) 0.22 (0) 0.2 1.1 0.52 0.75 0.55 0 1 0.1 2.28 0.19 0.183 w := by
  unfold r7P
  exact ⟨r7_row (p := 0.007) (u := 0) (v := 0.068) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) w0,
    r7_row (p := 0.048) (u := 0) (v := 0.277) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) w0⟩
lemma r7_r2 {w : ℝ} (w0 : 0 ≤ w) : 0 < r7P (0.258 - 0.1 * 0.2) 0.22 (-0.0448) 0.2 0.85 0.52 0.75 0 0.4 0.375 0.1 2.28 0.19 0.183 w ∧
    0 < r7P (0.258 - 0.1 * 0.2) 0.22 (-0.0448) 0.2 0.85 0.52 0.75 0.55 0 1 0.1 2.28 0.19 0.183 w := by
  unfold r7P
  exact ⟨r7_row (p := 0.040) (u := 0) (v := 0.068) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) w0,
    r7_row (p := 0.081) (u := 0) (v := 0.277) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) w0⟩
lemma r7_r3 {w : ℝ} (w0 : 0 ≤ w) : 0 < r7P (0.258 - 0.1 * 0.2) 0.22 (-0.0448) 0.2 0.85 0.52 0.75 0 0.4 0.375 0.2 1.9 0.38 0.308 w ∧
    0 < r7P (0.258 - 0.1 * 0.2) 0.22 (-0.0448) 0.2 0.85 0.52 0.75 0.55 0 1 0.2 1.9 0.38 0.308 w := by
  unfold r7P
  exact ⟨r7_row (p := 0.042) (u := 0) (v := 0.115) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) w0,
    r7_row (p := 0.111) (u := 0) (v := 0.496) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) w0⟩
lemma r7_r4 {w : ℝ} (w0 : 0 ≤ w) : 0 < r7P (0.258 - 0.1 * 0.2) 0.22 (0) 0.2 0.32 0.45 0.75 0 0.4 0.375 0.2 1.88 0.38 0.308 w ∧
    0 < r7P (0.258 - 0.1 * 0.2) 0.22 (0) 0.2 0.32 0.45 0.75 0.55 0 1 0.2 1.88 0.38 0.308 w := by
  unfold r7P
  exact ⟨r7_row (p := 0.022) (u := 0) (v := 0.115) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) w0,
    r7_row (p := 0.091) (u := 0) (v := 0.496) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) w0⟩
lemma r7_r5 {w : ℝ} (w0 : 0 ≤ w) : 0 < r7P (0.258 - 0.1 * 0.2) 0.22 (0) 0.2 0.32 0.45 0.75 0 0.4 0.375 0.32 1.545 0.504 0.438 w ∧
    0 < r7P (0.258 - 0.1 * 0.2) 0.22 (0) 0.2 0.32 0.45 0.75 0.55 0 1 0.32 1.545 0.504 0.438 w := by
  unfold r7P
  exact ⟨r7_row (p := 0.094) (u := 0.013) (v := 0.164) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) w0,
    r7_row (p := 0.192) (u := 0.467) (v := 0.687) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) w0⟩
lemma r7_r6 {w : ℝ} (w0 : 0 ≤ w) : 0 < r7P (0.258 - 0.1 * 0.2) 0.22 (0) 0.2 0 0.1 0.75 0 0.4 0.375 0.32 1.57 0.504 0.3968 w ∧
    0 < r7P (0.258 - 0.1 * 0.2) 0.22 (0) 0.2 0 0.1 0.75 0.55 0 1 0.32 1.57 0.504 0.3968 w := by
  unfold r7P
  exact ⟨r7_row (p := 0.091) (u := 0) (v := 0.148) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) w0,
    r7_row (p := 0.180) (u := 0.366) (v := 0.646) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) w0⟩
lemma r7_r7 {w : ℝ} (w0 : 0 ≤ w) : 0 < r7P (0.258 - 0.1 * 0.2) 0.22 (0) 0.2 0 0.1 0.75 0 0.4 0.375 0.48 1.3 0.643 0.5952 w ∧
    0 < r7P (0.258 - 0.1 * 0.2) 0.22 (0) 0.2 0 0.1 0.75 0.55 0 1 0.48 1.3 0.643 0.5952 w := by
  unfold r7P
  exact ⟨r7_row (p := 0.255) (u := 0.285) (v := 0.223) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) w0,
    r7_row (p := 0.389) (u := 0.911) (v := 0.913) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) w0⟩
lemma r7_r8 {w : ℝ} (w0 : 0 ≤ w) : 0 < r7P (0.258 - 0.1 * 0.99) 0.22 (-0.08 * 0.75) 0.99 0.75 0.44 0.94 0 0.21 0.47 0.2 1.9 0.38 0.308 w ∧
    0 < r7P (0.258 - 0.1 * 0.99) 0.22 (-0.08 * 0.75) 0.99 0.75 0.44 0.75 0.55 0 1 0.2 1.9 0.38 0.308 w := by
  unfold r7P
  exact ⟨r7_row (p := 0.159) (u := 0.016) (v := 0.144) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) w0,
    r7_row (p := 0.258) (u := 0.633) (v := 0.496) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) w0⟩
lemma r7_r9 {w : ℝ} (w0 : 0 ≤ w) : 0 < r7P (0.258 - 0.1 * 0.99) 0.22 (-0.08 * 0.15) 0.99 0.15 0.34 0.94 0 0.21 0.47 0.2 1.88 0.38 0.308 w ∧
    0 < r7P (0.258 - 0.1 * 0.99) 0.22 (-0.08 * 0.15) 0.99 0.15 0.34 0.75 0.55 0 1 0.2 1.88 0.38 0.308 w := by
  unfold r7P
  exact ⟨r7_row (p := 0.134) (u := 0.035) (v := 0.144) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) w0,
    r7_row (p := 0.233) (u := 0.648) (v := 0.496) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) w0⟩
lemma r7_r10 {w : ℝ} (w0 : 0 ≤ w) : 0 < r7P (0.258 - 0.1 * 0.99) 0.22 (-0.08 * 0.15) 0.99 0.15 0.34 0.94 0 0.21 0.47 0.32 1.545 0.504 0.438 w ∧
    0 < r7P (0.258 - 0.1 * 0.99) 0.22 (-0.08 * 0.15) 0.99 0.15 0.34 0.75 0.55 0 1 0.32 1.545 0.504 0.438 w := by
  unfold r7P
  exact ⟨r7_row (p := 0.247) (u := 0.365) (v := 0.205) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) w0,
    r7_row (p := 0.387) (u := 1.029) (v := 0.687) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) w0⟩
lemma r7_r11 {w : ℝ} (w0 : 0 ≤ w) : 0 < r7P (0.258 - 0.1 * 0.99) 0.22 (0) 0.99 0 0.1 0.94 0 0.21 0.47 0.32 1.57 0.504 0.3968 w ∧
    0 < r7P (0.258 - 0.1 * 0.99) 0.22 (0) 0.99 0 0.1 0.75 0.55 0 1 0.32 1.57 0.504 0.3968 w := by
  unfold r7P
  exact ⟨r7_row (p := 0.217) (u := 0.303) (v := 0.186) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) w0,
    r7_row (p := 0.344) (u := 0.928) (v := 0.646) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) w0⟩
lemma r7_r12 {w : ℝ} (w0 : 0 ≤ w) : 0 < r7P (0.258 - 0.1 * 0.99) 0.22 (0) 0.99 0 0.1 0.94 0 0.21 0.47 0.48 1.3 0.643 0.5952 w ∧
    0 < r7P (0.258 - 0.1 * 0.99) 0.22 (0) 0.99 0 0.1 0.75 0.55 0 1 0.48 1.3 0.643 0.5952 w := by
  unfold r7P
  exact ⟨r7_row (p := 0.405) (u := 0.600) (v := 0.279) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) w0,
    r7_row (p := 0.595) (u := 1.359) (v := 0.913) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) w0⟩
lemma r7_r13 {w : ℝ} (w0 : 0 ≤ w) : 0 < r7P (0.294) 0.4 (0.125 * (0.85 - 0.36 - 0.2)) 0.2 0.85 0.52 0.72 0 0.5 0.36 0.2 2.23 0.447 0.222 w ∧
    0 < r7P (0.294) 0.4 (0.125 * (0.85 - 0.36 - 0.2)) 0.2 0.85 0.52 0.89 0.4 0 0.82 0.2 2.23 0.447 0.222 w := by
  unfold r7P
  exact ⟨r7_row (p := 0.010) (u := 0) (v := 0.079) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) w0,
    r7_row (p := 0.001) (u := 0) (v := 0.342) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) w0⟩
lemma r7_r14 {w : ℝ} (w0 : 0 ≤ w) : 0 < r7P (0.294) 0.4 (0) 0.2 0.56 0.45 0.72 0 0.5 0.36 0.2 2.2 0.447 0.222 w ∧
    0 < r7P (0.294) 0.4 (0) 0.2 0.56 0.45 0.89 0.4 0 0.82 0.2 2.2 0.447 0.222 w := by
  unfold r7P
  exact ⟨r7_row (p := 0.011) (u := 0) (v := 0.079) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) w0,
    r7_row (p := 0.002) (u := 0) (v := 0.342) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) w0⟩
lemma r7_r15 {w : ℝ} (w0 : 0 ≤ w) : 0 < r7P (0.294) 0.4 (0) 0.2 0.56 0.45 0.72 0 0.5 0.36 0.32 1.72 0.565 0.3552 w ∧
    0 < r7P (0.294) 0.4 (0) 0.2 0.56 0.45 0.89 0.4 0 0.82 0.32 1.72 0.565 0.3552 w := by
  unfold r7P
  exact ⟨r7_row (p := 0.059) (u := 0) (v := 0.127) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) w0,
    r7_row (p := 0.045) (u := 0) (v := 0.494) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) w0⟩
lemma r7_r16 {w : ℝ} (w0 : 0 ≤ w) : 0 < r7P (0.294) 0.4 (0) 0.2 0 0.1 0.72 0 0.5 0.36 0.32 1.75 0.565 0.3552 w ∧
    0 < r7P (0.294) 0.4 (0) 0.2 0 0.1 0.89 0.4 0 0.82 0.32 1.75 0.565 0.3552 w := by
  unfold r7P
  exact ⟨r7_row (p := 0.032) (u := 0) (v := 0.127) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) w0,
    r7_row (p := 0.018) (u := 0) (v := 0.494) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) w0⟩
lemma r7_r17 {w : ℝ} (w0 : 0 ≤ w) : 0 < r7P (0.294) 0.4 (0) 0.2 0 0.1 0.72 0 0.5 0.36 0.48 1.388 0.692 0.5328 w ∧
    0 < r7P (0.294) 0.4 (0) 0.2 0 0.1 0.89 0.4 0 0.82 0.48 1.388 0.692 0.5328 w := by
  unfold r7P
  exact ⟨r7_row (p := 0.196) (u := 0.198) (v := 0.191) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) w0,
    r7_row (p := 0.175) (u := 0.360) (v := 0.686) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) w0⟩
lemma r7_r18 {w : ℝ} (w0 : 0 ≤ w) : 0 < r7P (0.294) 0.4 (0) 0.99 0.78 0.44 0.93 0 0.29 0.465 0.2 2.23 0.447 0.222 w ∧
    0 < r7P (0.294) 0.4 (0) 0.99 0.78 0.44 0.89 0.4 0 0.82 0.2 2.23 0.447 0.222 w := by
  unfold r7P
  exact ⟨r7_row (p := 0.059) (u := 0) (v := 0.103) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) w0,
    r7_row (p := 0.074) (u := 0) (v := 0.342) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) w0⟩
lemma r7_r19 {w : ℝ} (w0 : 0 ≤ w) : 0 < r7P (0.294) 0.4 (0) 0.99 0.38 0.34 0.93 0 0.29 0.465 0.2 2.2 0.447 0.222 w ∧
    0 < r7P (0.294) 0.4 (0) 0.99 0.38 0.34 0.89 0.4 0 0.82 0.2 2.2 0.447 0.222 w := by
  unfold r7P
  exact ⟨r7_row (p := 0.010) (u := 0) (v := 0.103) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) w0,
    r7_row (p := 0.025) (u := 0) (v := 0.342) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) w0⟩
lemma r7_r20 {w : ℝ} (w0 : 0 ≤ w) : 0 < r7P (0.294) 0.4 (0) 0.99 0.38 0.34 0.93 0 0.29 0.465 0.32 1.72 0.565 0.3552 w ∧
    0 < r7P (0.294) 0.4 (0) 0.99 0.38 0.34 0.89 0.4 0 0.82 0.32 1.72 0.565 0.3552 w := by
  unfold r7P
  exact ⟨r7_row (p := 0.102) (u := 0.136) (v := 0.165) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) w0,
    r7_row (p := 0.125) (u := 0.381) (v := 0.494) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) w0⟩
lemma r7_r21 {w : ℝ} (w0 : 0 ≤ w) : 0 < r7P (0.294) 0.4 (0) 0.99 0 0.1 0.93 0 0.29 0.465 0.32 1.75 0.565 0.3552 w ∧
    0 < r7P (0.294) 0.4 (0) 0.99 0 0.1 0.89 0.4 0 0.82 0.32 1.75 0.565 0.3552 w := by
  unfold r7P
  exact ⟨r7_row (p := 0.080) (u := 0.108) (v := 0.165) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) w0,
    r7_row (p := 0.103) (u := 0.354) (v := 0.494) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) w0⟩
lemma r7_r22 {w : ℝ} (w0 : 0 ≤ w) : 0 < r7P (0.294) 0.4 (0) 0.99 0 0.1 0.93 0 0.29 0.465 0.48 1.388 0.692 0.5328 w ∧
    0 < r7P (0.294) 0.4 (0) 0.99 0 0.1 0.89 0.4 0 0.82 0.48 1.388 0.692 0.5328 w := by
  unfold r7P
  exact ⟨r7_row (p := 0.267) (u := 0.467) (v := 0.247) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) w0,
    r7_row (p := 0.302) (u := 0.808) (v := 0.686) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) w0⟩

end
end Smol1
