import Pos.r15_Facts
/-! Injectivity for `0 < b < a ≤ 1/2` from polynomial inequalities: constant multiplier `1 - (a-b)/2`, two paired futures
in each channel, a loss affine in the shift for `a` and a constant loss for `b`. -/
open Set Real Bio.smoluchowski_self_similar_uniqueness
namespace Smol1
noncomputable section

/-! ### The quadratic form with two futures, for filters affine in a parameter -/
/-- coefficients of the two paired futures, of the past, and the exponent `τ` -/
structure Fil where
  (e0 e1 t0 t1 v τ : ℝ)

/-- the criterion for the form polarised between two filters with shifts `g`, `h` -/
def FilOK (f0 f1 : ℝ) (p q : Fil) (g h D : ℝ) : Prop :=
  let B0 := (p.e0 * (1 + h) + q.e0 * (1 + g)) / 2
  let B1 := (p.e1 * (2 + h) + q.e1 * (2 + g)) / 2
  let C0 := (p.t0 * h + q.t0 * g) / 2
  let C1 := (p.t1 * (1/2 + h) + q.t1 * (1/2 + g)) / 2
  let V0 := (-(f0 * (1 + (p.τ + q.τ) / 2)) - (p.e0 + q.e0) / 2 + (p.t0 + q.t0) / 2) / 2
  let V1 := (-(f1 * (2 + (p.τ + q.τ) / 2)) - (p.e1 + q.e1) / 2 + (p.t1 + q.t1) / 2) / 2
  let U := (1 - (p.τ + q.τ) / 2 - (p.v + q.v) / 2 - (p.t0 + q.t0) / 2 - (p.t1 + q.t1) / 2) / 2
  let E := (p.v * (1 - h) + q.v * (1 - g)) / 2 - C0 ^ 2 / B0 - C1 ^ 2 / B1
  0 < B0 ∧ 0 < B1 ∧ 0 < E ∧ (U - C0 * V0 / B0 - C1 * V1 / B1) ^ 2 ≤ E * (f0 + f1 + D - 1 - V0 ^ 2 / B0 - V1 ^ 2 / B1)

lemma r15_psd {A B0 B1 C0 C1 U V0 V1 G : ℝ} (b0 : 0 < B0) (b1 : 0 < B1) (E0 : 0 < A - C0 ^ 2 / B0 - C1 ^ 2 / B1)
    (det : (U - C0 * V0 / B0 - C1 * V1 / B1) ^ 2 ≤ (A - C0 ^ 2 / B0 - C1 ^ 2 / B1) * (G - V0 ^ 2 / B0 - V1 ^ 2 / B1))
    (a y x z : ℝ) :
    0 ≤ A * a ^ 2 + B0 * x ^ 2 + B1 * z ^ 2 + 2 * C0 * a * x + 2 * C1 * a * z + 2 * U * a * y + 2 * V0 * x * y + 2 * V1 * z * y
      + G * y ^ 2 := by
  obtain ⟨E, hE⟩ : ∃ E, E = A - C0 ^ 2 / B0 - C1 ^ 2 / B1 := ⟨_, rfl⟩
  obtain ⟨F, hF⟩ : ∃ F, F = U - C0 * V0 / B0 - C1 * V1 / B1 := ⟨_, rfl⟩
  obtain ⟨H, hH⟩ : ∃ H, H = G - V0 ^ 2 / B0 - V1 ^ 2 / B1 := ⟨_, rfl⟩
  rw [← hE, ← hF, ← hH] at det
  rw [← hE] at E0
  have e : A * a ^ 2 + B0 * x ^ 2 + B1 * z ^ 2 + 2 * C0 * a * x + 2 * C1 * a * z + 2 * U * a * y + 2 * V0 * x * y + 2 * V1 * z * y
      + G * y ^ 2 = B0 * (x + (C0 * a + V0 * y) / B0) ^ 2 + B1 * (z + (C1 * a + V1 * y) / B1) ^ 2
        + ((E * a + F * y) ^ 2 + (E * H - F ^ 2) * y ^ 2) / E := by
    rw [show A = E + C0 ^ 2 / B0 + C1 ^ 2 / B1 by linarith, show U = F + C0 * V0 / B0 + C1 * V1 / B1 by linarith,
      show G = H + V0 ^ 2 / B0 + V1 ^ 2 / B1 by linarith]
    field_simp; ring
  rw [e]
  have := sub_nonneg.2 det
  positivity

def two (x y : ℝ) : ℕ → ℝ
  | 0 => x
  | _ + 1 => y

/-- the form is a Bernstein polynomial of degree two in `s` -/
lemma r15_bern {f0 f1 D0 D1 D2 s g h : ℝ} {p q : Fil} (s0 : 0 ≤ s) (s1 : s ≤ 1) (h0 : FilOK f0 f1 p p g g D0)
    (h1 : FilOK f0 f1 p q g h D1) (h2 : FilOK f0 f1 q q h h D2) :
    r9Q 2 (two f0 f1) (two (p.e0 + s * (q.e0 - p.e0)) (p.e1 + s * (q.e1 - p.e1)))
      (two (p.t0 + s * (q.t0 - p.t0)) (p.t1 + s * (q.t1 - p.t1))) (p.v + s * (q.v - p.v)) (p.τ + s * (q.τ - p.τ))
      (g + s * (h - g)) ((1 - s) ^ 2 * D0 + 2 * s * (1 - s) * D1 + s ^ 2 * D2) := by
  intro a y b
  have k0 := mul_nonneg (sq_nonneg (1 - s)) (r15_psd h0.1 h0.2.1 h0.2.2.1 h0.2.2.2 a y (b 0) (b 1))
  have k1 := mul_nonneg (mul_nonneg (mul_nonneg zero_le_two s0) (sub_nonneg.2 s1)) (r15_psd h1.1 h1.2.1 h1.2.2.1 h1.2.2.2 a y (b 0) (b 1))
  have k2 := mul_nonneg (sq_nonneg s) (r15_psd h2.1 h2.2.1 h2.2.2.1 h2.2.2.2 a y (b 0) (b 1))
  refine (add_nonneg (add_nonneg k0 k1) k2).trans_eq ?_
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, two]
  push_cast
  ring

/-! ### The unpaired futures -/
def J1 (j : ℝ) : ℝ := 1 - (j + j ^ 2) / 2
def J2 (j : ℝ) : ℝ := (1 - j ^ 2) * (1 + j / 3) / 2

lemma r15_H {j γ : ℝ} (j0 : 0 < j) (j1 : j < 1) (g : -1 < γ) : ∃ t, r9H j γ = J1 j / (1 + γ) + J2 j / (2 + γ) + t ∧
    (γ ≤ 0 → t ≤ (S2 j / j - J2 j / 2) / (1 + γ / 3)) ∧ (0 ≤ γ → (S2 j / j - J2 j / 2) / (1 + γ / 3) ≤ t) := by
  have e2 : hc j (0 + 1 + 1) / j = J2 j := by change hc j 2 / j = _; rw [hc_two, J2]; field_simp <;> ring
  have sp : ∀ γ : ℝ, -1 < γ → Summable (fun i : ℕ => hc j (i + 3) / j / (i + 3 + γ)) ∧
      r9H j γ = J1 j / (1 + γ) + J2 j / (2 + γ) + ∑' i : ℕ, hc j (i + 3) / j / (i + 3 + γ) := fun γ g => by
    obtain ⟨e, s⟩ := r9H_split j0 j1 g
    have c : ∀ i : ℕ, hc j (i + 1 + 1 + 1) / j / (((i + 1 + 1 : ℕ) : ℝ) + 1 + γ) = hc j (i + 3) / j / (i + 3 + γ) := fun i => by
      rw [show i + 1 + 1 + 1 = i + 3 from rfl]; push_cast; ring
    have s' := (summable_nat_add_iff 1).2 s
    refine ⟨s'.congr c, ?_⟩
    rw [e, s.tsum_eq_zero_add, e2, tsum_congr c, J1]
    push_cast; ring
  obtain ⟨s, e⟩ := sp γ g
  obtain ⟨s0, e0⟩ := sp 0 (by norm_num)
  have h0 : S2 j / j - J2 j / 2 = ∑' i : ℕ, hc j (i + 3) / j / (i + 3 + 0) := by
    have h := r9H0 j0 j1
    rw [e0, J1] at h; simp only [add_zero, div_one] at h ⊢; linarith
  have g3 : 0 < 1 + γ / 3 := by linarith
  have c0 : ∀ i : ℕ, 0 ≤ hc j (i + 3) / j := fun i => div_nonneg (hc_nonneg j0 j1.le _) j0.le
  have i0 : ∀ i : ℕ, (0:ℝ) ≤ i := fun i => i.cast_nonneg
  refine ⟨_, e, fun h => ?_, fun h => ?_⟩ <;> rw [h0, ← tsum_div_const]
  · refine s.tsum_le_tsum (fun i => ?_) (s0.div_const _)
    rw [div_div (hc j (i + 3) / j)]
    exact div_le_div_of_nonneg_left (c0 i) (mul_pos (by linarith [i0 i]) g3) (by nlinarith [mul_nonneg (i0 i) (neg_nonneg.2 h)])
  · refine (s0.div_const _).tsum_le_tsum (fun i => ?_) s
    rw [div_div (hc j (i + 3) / j)]
    exact div_le_div_of_nonneg_left (c0 i) (by linarith [i0 i]) (by nlinarith [mul_nonneg (i0 i) h])

lemma r15_S2 {j : ℝ} (j0 : 0 < j) (j1 : j ≤ 1/2) :
    S2 j / j - J2 j / 2 ≤ 5/12 + 0.68 * j ∧ 1/2 + 3/4 * j - J2 j / 2 ≤ S2 j / j - J2 j / 2 := by
  obtain ⟨l, u⟩ := S2_bounds j0 (by linarith)
  have p : 0 ≤ 25 * j ^ 3 + 150 * j ^ 2 - 154 * j + 37 := by
    nlinarith [mul_nonneg j0.le (sq_nonneg (j - 0.46)), sq_nonneg (j - 0.46)]
  constructor
  · have h : 1 + j - j ^ 2 - (1 - j) * (1 + j / 2) * j - (5/12 + 0.68 * j + J2 j / 2) * j ≤ (1 + j) * (1 - j) ^ 2 / (1 - j / 3) := by
      rw [le_div_iff₀ (by linarith), J2]
      linarith [mul_nonneg (sq_nonneg j) p]
    rw [sub_le_iff_le_add, div_le_iff₀ j0]
    linarith
  · have h : (1 + j) * (1 - j) ^ 2 / (1 - j / 2) ≤ 1 + j - j ^ 2 - (1 - j) * (1 + j / 2) * j - (1/2 + 3/4 * j) * j := by
      rw [div_le_iff₀ (by linarith)]
      linarith [mul_nonneg (pow_nonneg j0.le 3) (show 0 ≤ 1 - 2 * j by linarith)]
    refine sub_le_sub_right ?_ _
    rw [le_div_iff₀ j0]
    linarith

lemma r15_le {c x D : ℝ} (c0 : 0 ≤ c) (D0 : 0 < D) (h : 1 ≤ x * D) : c / D ≤ c * x := by
  rw [div_le_iff₀ D0]; linarith [mul_le_mul_of_nonneg_left h c0]

lemma r15_ge {c x D : ℝ} (c0 : 0 ≤ c) (D0 : 0 < D) (h : x * D ≤ 1) : c * x ≤ c / D := by
  rw [le_div_iff₀ D0]; linarith [mul_le_mul_of_nonneg_left h c0]

/-- a row from the three numerical checks at each end `l`, `r` of the shift interval -/
lemma r15_row {j τ ℓ ξ s f0 f1 l r l0 l1 r0 r1 D0 D1 D2 H0 H1 H2 : ℝ} {p q : Fil} (j0 : 0 < j) (j1 : j ≤ 1/2) (s0 : 0 ≤ s) (s1 : s ≤ 1)
    (hf0 : f0 ≤ J1 j) (hf1 : f1 ≤ J2 j) (τe : τ = p.τ + s * (q.τ - p.τ)) (τ0 : 0 ≤ τ) (el : l = l0 + s * (l1 - l0))
    (er : r = r0 + s * (r1 - r0)) (h1 : -1 < l) (h2 : l ≤ 0) (h3 : τ ≤ r) (h4 : l < r) (h5 : r < 1)
    (L0 : FilOK f0 f1 p p l0 l0 D0) (L1 : FilOK f0 f1 p q l0 l1 D1) (L2 : FilOK f0 f1 q q l1 l1 D2)
    (R0 : FilOK f0 f1 p p r0 r0 H0) (R1 : FilOK f0 f1 p q r0 r1 H1) (R2 : FilOK f0 f1 q q r1 r1 H2)
    (low : ∃ x y z, 1 ≤ x * (1 + l) ∧ 1 ≤ y * (2 + l) ∧ 1 ≤ z * (1 + l / 3) ∧ (1 - s) ^ 2 * D0 + 2 * s * (1 - s) * D1 + s ^ 2 * D2
      + (τ - l) * ((J1 j - f0) * x + (J2 j - f1) * y + (5/12 + 0.68 * j) * z) ≤ ℓ + 2 * ξ * (τ - l))
    (upp : ∃ x y z, x * (1 + r) ≤ 1 ∧ y * (2 + r) ≤ 1 ∧ z * (1 + r / 3) ≤ 1 ∧ (1 - s) ^ 2 * H0 + 2 * s * (1 - s) * H1 + s ^ 2 * H2
      - (r - τ) * ((J1 j - f0) * x + (J2 j - f1) * y + (1/2 + 3/4 * j - J2 j / 2) * z) ≤ ℓ - 2 * ξ * (r - τ)) :
    Row j τ l r fun h => ℓ - ξ * h := by
  obtain ⟨S, T⟩ := r15_S2 j0 j1
  have B := r15_bern s0 s1 L0 L1 L2
  have C := r15_bern s0 s1 R0 R1 R2
  rw [← τe, ← el] at B
  rw [← τe, ← er] at C
  have sf : ∀ x, ∑ i ∈ Finset.range 2, two f0 f1 i / (i + 1 + x) = f0 / (1 + x) + f1 / (2 + x) := fun x => by
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, two]; push_cast; ring_nf
  have j1' : j < 1 := by linarith
  have T0 : 0 ≤ 1/2 + 3/4 * j - J2 j / 2 := by rw [J2]; nlinarith [mul_nonneg (sq_nonneg j) j0.le]
  refine Row_line j0 j1' τ0 (h3.trans_lt h5) h1 h4 h5 (N := 2) (f := two f0 f1) (fun i hi => ?_) (r9Q_mono B ?_) (r9Q_mono C ?_)
  · have := Finset.mem_range.1 hi
    interval_cases i
    · rw [zero_add, hc_one j0.ne']; exact hf0
    · rw [show hc j (1 + 1) / j = J2 j by change hc j 2 / j = _; rw [hc_two, J2]; field_simp <;> ring]; exact hf1
  · obtain ⟨x, y, z, hx, hy, hz, low⟩ := low
    obtain ⟨t, et, k, -⟩ := r15_H j0 j1' h1
    rw [rD, sf, et]
    have z0 : 0 < 1 + l / 3 := by linarith
    have k1 := r15_le (sub_nonneg.2 hf0) (by linarith) hx
    have k2 := r15_le (sub_nonneg.2 hf1) (by linarith) hy
    have k3 := ((k h2).trans (div_le_div_of_nonneg_right S z0.le)).trans (r15_le (by linarith) z0 hz)
    rw [sub_div] at k1 k2
    linarith [mul_le_mul_of_nonneg_left (add_le_add (add_le_add k1 k2) k3) (show 0 ≤ τ - l by linarith)]
  · obtain ⟨x, y, z, hx, hy, hz, upp⟩ := upp
    obtain ⟨t, et, -, k⟩ := r15_H (γ := r) j0 j1' (by linarith)
    rw [rD, sf, et]
    have z0 : 0 < 1 + r / 3 := by linarith
    have k1 := r15_ge (sub_nonneg.2 hf0) (by linarith) hx
    have k2 := r15_ge (sub_nonneg.2 hf1) (by linarith) hy
    have k3 := ((r15_ge T0 z0 hz).trans (div_le_div_of_nonneg_right T z0.le)).trans (k (τ0.trans h3))
    rw [sub_div] at k1 k2
    linarith [mul_le_mul_of_nonneg_left (add_le_add (add_le_add k1 k2) k3) (show 0 ≤ r - τ by linarith)]

/-! ### The sign -/
lemma r15_Lup {a : ℝ} (a0 : 0 ≤ a) (a1 : a ≤ 1/2) : (4:ℝ) ^ a ≤ 1 + 2 * a := by
  have h := rpow_one_add_le_one_add_mul_self (s := 1) (p := 2 * a) (by norm_num) (by linarith) (by linarith)
  rw [rpow_mul (by norm_num), show ((1:ℝ) + 1) ^ (2:ℝ) = 4 by norm_num] at h
  linarith

/-- the scalar inequality: `z = d²/X` -/
lemma r15_scalar {a b d ℓ ξ N φ κ U L P Q u w G Gb β : ℝ} (hb : 0 < b) (hd : d = a - b) (d0 : 0 ≤ d) (ha : a ≤ 1/2) (ξ0 : 0 ≤ ξ)
    (F : R15 a b P Q u w) (G1 : 0.886 ≤ G) (G2 : G ≤ 1) (Gb0 : 0 < Gb) (Gb1 : Gb ≤ 1 - 0.2274 * b) (N0 : 0 ≤ N)
    (hN : N ≤ 0.886 * (1 - b ^ 2 - b * β) * (1 + 0.2274 * b + 0.05 * b ^ 2) - a * ξ * (1 - d)) (φ0 : 0 ≤ φ)
    (hφ : φ * (1 + 2 * a) ≤ 1 - a ^ 2) (hL : L ≤ 4 ^ a)
    (hU : U * (1 + 2 * d - 2 * κ * d ^ 2 / (4 ^ a * Q)) ≤ (1 + 2 * d) * (P / Q))
    (slack : 2 * κ * N * U + a * ξ * φ * (1 + d / 2) * κ ^ 2 * (1 + 2 * d) ≤ 0.443 * L * (1 + 2 * d))
    (main : 0 < N * U + 2 * (a * ξ * φ * (1 + d / 2)) * κ * d + a * ξ * (1 - a - d - d ^ 2 / 2)
      - (1 - a ^ 2) * (d * (1/2 + d / 4 + d ^ 2 / 6)) - a * ℓ) :
    0 < (d ^ 2 / 2 * (G / Q) - (1 - a ^ 2) * (1 / (1 - d / 2) - 1)) - a * ℓ
      + a * ξ * ((1 - a ^ 2) * Q / G / (1 - d / 2) - d - d ^ 2 / 2 + (1 - a - w)) + (1 - b ^ 2 - b * β) * (G / Gb) * (P / Q) := by
  have a0 : 0 < a := by linarith
  have L0 : (0:ℝ) < 4 ^ a := by positivity
  have Q0 := F.Q0
  have R0 : 0 < P / Q := div_pos F.P0 Q0
  have k0 : 0 < 1 - d / 2 := by linarith
  have G0 : 0 < G := by linarith
  obtain ⟨X, hX⟩ : ∃ X, X = 4 ^ a * Q := ⟨_, rfl⟩
  have X0 : 0 < X := by rw [hX]; exact mul_pos L0 Q0
  rw [← hX] at hU
  have c0 : 0 < 1 - a ^ 2 := by nlinarith only [a0, ha]
  have aξ : 0 ≤ a * ξ := mul_nonneg a0.le ξ0
  have i1 : 0.443 * L * (d ^ 2 / X) ≤ d ^ 2 / 2 * (G / Q) := by
    have e : G / Q = G * 4 ^ a / X := by rw [hX, mul_comm (4 ^ a) Q, mul_div_mul_right _ _ L0.ne']
    rw [e, mul_div_assoc', mul_div_assoc']
    refine div_le_div_of_nonneg_right ?_ X0.le
    have : 0.886 * L ≤ G * 4 ^ a := (mul_le_mul_of_nonneg_left hL (by norm_num)).trans (mul_le_mul_of_nonneg_right G1 L0.le)
    linarith only [mul_le_mul_of_nonneg_left this (sq_nonneg d)]
  have i2 : (1 - a ^ 2) * (1 / (1 - d / 2) - 1) ≤ (1 - a ^ 2) * (d * (1/2 + d / 4 + d ^ 2 / 6)) := by
    refine mul_le_mul_of_nonneg_left ?_ c0.le
    rw [sub_le_iff_le_add, div_le_iff₀ k0]
    linarith only [mul_nonneg (pow_nonneg d0 3) (show 0 ≤ 1 - 2 * d by linarith)]
  have i3 : φ * (1 + d / 2) * X ≤ (1 - a ^ 2) * Q / G / (1 - d / 2) := by
    rw [le_div_iff₀ k0, le_div_iff₀ G0]
    have h1 : φ * X ≤ (1 - a ^ 2) * Q := by
      rw [hX]
      have := mul_le_mul_of_nonneg_right ((mul_le_mul_of_nonneg_left (r15_Lup a0.le ha) φ0).trans hφ) Q0.le
      linarith only [this]
    have h2 : (1 + d / 2) * (1 - d / 2) * G ≤ 1 := by linarith only [mul_nonneg (sq_nonneg d) G0.le, G2]
    have h3 := mul_le_mul_of_nonneg_left h2 (mul_nonneg φ0 X0.le)
    linarith only [h1, h3]
  have Kb : 0 ≤ 1 - b ^ 2 - b * β := by
    by_contra h
    have h1 : 0 < 1 + 0.2274 * b + 0.05 * b ^ 2 := by positivity
    have h2 := mul_neg_of_neg_of_pos (not_le.1 h) h1
    have h3 := mul_nonneg aξ (show 0 ≤ 1 - d by linarith)
    linarith only [h2, h3, hN, N0]
  have i4 : 0.886 * (1 - b ^ 2 - b * β) * (1 + 0.2274 * b + 0.05 * b ^ 2) ≤ (1 - b ^ 2 - b * β) * (G / Gb) := by
    have h : 0.886 * (1 + 0.2274 * b + 0.05 * b ^ 2) ≤ G / Gb := by
      rw [le_div_iff₀ Gb0]
      have h1 : (1 + 0.2274 * b + 0.05 * b ^ 2) * Gb ≤ 1 :=
        (mul_le_mul_of_nonneg_left Gb1 (by positivity)).trans (by linarith only [sq_nonneg b, pow_pos hb 3])
      linarith only [h1, G1]
    linarith only [mul_le_mul_of_nonneg_left h Kb]
  have i5 := mul_le_mul_of_nonneg_left F.wP aξ
  rw [← hd] at i5
  have i6 := mul_le_mul_of_nonneg_right (hN.trans (sub_le_sub_right i4 _)) R0.le
  have i7 := mul_le_mul_of_nonneg_left i3 aξ
  have i8 : 2 * κ * d - κ ^ 2 * (d ^ 2 / X) ≤ X := by
    have : X - (2 * κ * d - κ ^ 2 * (d ^ 2 / X)) = (X - κ * d) ^ 2 / X := by field_simp; ring
    linarith only [this, div_nonneg (sq_nonneg (X - κ * d)) X0.le]
  have Fp : 0 ≤ a * ξ * φ * (1 + d / 2) := by positivity
  have i9 := mul_le_mul_of_nonneg_left i8 Fp
  have z0 : 0 ≤ d ^ 2 / X := by positivity
  have D0 : 0 < 1 + 2 * d := by linarith
  have j1 : N * U - 2 * κ * N * U * (d ^ 2 / X) / (1 + 2 * d) ≤ N * (P / Q) := by
    have h := mul_le_mul_of_nonneg_left hU N0
    rw [show N * U - 2 * κ * N * U * (d ^ 2 / X) / (1 + 2 * d) = N * (U * (1 + 2 * d - 2 * κ * d ^ 2 / X)) / (1 + 2 * d) by
      field_simp, div_le_iff₀ D0]
    linarith only [h]
  have j2 : 2 * κ * N * U * (d ^ 2 / X) / (1 + 2 * d) + a * ξ * φ * (1 + d / 2) * κ ^ 2 * (d ^ 2 / X) ≤ 0.443 * L * (d ^ 2 / X) := by
    rw [← le_sub_iff_add_le, div_le_iff₀ D0]
    linarith only [mul_le_mul_of_nonneg_right slack z0]
  linarith only [main, i1, i2, i5, i6, i7, i9, j1, j2]

lemma r15_sup {a b d P Q u w : ℝ} (d0 : 0 ≤ d) (hd : d ≤ 1/2) (a0 : 0 < a) (ha : a ≤ 1/2) (F : R15 a b P Q u w) :
    (1 - a ^ 2) * Q / Gamma (2 - a) / (1 - d / 2) ≤ 2 * (1 - a) - 0.1 := by
  have k0 : 0 < 1 - d / 2 := by linarith
  have hG := r15_Gamma_ge (x := 2 - a) (by linarith)
  have G0 : 0 < Gamma (2 - a) := by linarith
  have Q0 := F.Q0
  have q : (1 + a) * Q ≤ 1 := by
    have h4 : 1 + a ≤ (4:ℝ) ^ a := by
      have := add_one_le_exp (a * log 4)
      rw [mul_comm, ← rpow_def_of_pos (show (0:ℝ) < 4 by norm_num)] at this
      have l4 : 1 ≤ log 4 := by rw [le_log_iff_exp_le (by norm_num)]; linarith [exp_one_lt_d9]
      linarith [mul_le_mul_of_nonneg_left l4 a0.le]
    exact (mul_le_mul_of_nonneg_right h4 Q0.le).trans F.X1
  rw [div_le_iff₀ k0, div_le_iff₀ G0]
  have h1 : (1 - a ^ 2) * Q ≤ 1 - a := by linarith [mul_le_mul_of_nonneg_left q (show 0 ≤ 1 - a by linarith)]
  have h2 : 0.66 ≤ (1 - d / 2) * Gamma (2 - a) := by
    linarith only [hG, hd, mul_nonneg (show 0 ≤ 1 - d / 2 - 0.75 by linarith) (sub_nonneg.2 hG)]
  linarith only [h1, ha, mul_le_mul_of_nonneg_left h2 (show 0 ≤ 2 * (1 - a) - 0.1 by linarith)]

/-- what a pair `(a, b)` has to satisfy; `σ` bounds `S/r - w` -/
theorem r15_core {a b d ℓ ξ β σ la ra lb rb N φ L : ℝ} (hb : 0 < b) (hab : b ≤ a) (ha : a ≤ 1/2) (hs : a + b < 1) (hd : d = a - b) (ξ0 : 0 ≤ ξ)
    (Ra : Row a d la ra fun h => ℓ - ξ * h) (Rb : Row b 0 lb rb fun h => β - 0 * h)
    (top : ∀ P Q u w, R15 a b P Q u w → (1 - a ^ 2) * Q / Gamma (2 - a) / (1 - d / 2) - w ≤ σ)
    (hla : la ≤ (d - d ^ 2 / 2 - a) / 2) (hra : (d - d ^ 2 / 2 + σ + 1 - a) / 2 ≤ ra)
    (hlb : lb ≤ (-d - d ^ 2 / 2 - b) / 2) (hrb : (σ + 1 - b - d - d ^ 2 / 2) / 2 ≤ rb) (N0 : 0 ≤ N)
    (hN : N ≤ 0.886 * (1 - b ^ 2 - b * β) * (1 + 0.2274 * b + 0.05 * b ^ 2) - a * ξ * (1 - d)) (φ0 : 0 ≤ φ)
    (hφ : φ * (1 + 2 * a) ≤ 1 - a ^ 2) (hL : L ≤ 4 ^ a)
    (piece : ∃ κ U, 0 < κ ∧ (∀ P Q u w, R15 a b P Q u w →
        U * (1 + 2 * d - 2 * κ * d ^ 2 / (4 ^ a * Q)) ≤ (1 + 2 * d) * (P / Q)) ∧
      2 * κ * N * U + a * ξ * φ * (1 + d / 2) * κ ^ 2 * (1 + 2 * d) ≤ 0.443 * L * (1 + 2 * d) ∧
      0 < N * U + 2 * (a * ξ * φ * (1 + d / 2)) * κ * d + a * ξ * (1 - a - d - d ^ 2 / 2)
        - (1 - a ^ 2) * (d * (1/2 + d / 4 + d ^ 2 / 6)) - a * ℓ) : InjAt a b := by
  have a0 : 0 < a := hb.trans_le hab
  have d0 : 0 ≤ d := by linarith
  have k0 : 0 < 1 - d / 2 := by linarith
  have c0 : 0 < 1 - a ^ 2 := by nlinarith only [a0, ha]
  have hG := r15_Gamma_ge (x := 2 - a) (by linarith)
  have G0 : 0 < Gamma (2 - a) := by linarith
  have Gb0 : 0 < Gamma (2 - b) := Gamma_pos_of_pos (by linarith)
  refine inj_mult (C := 2) (ε := 0.1) (g := fun _ => log (1 - d / 2)) (g' := fun _ => 0) (Δ := fun _ => 0) hb hab hs
    (by norm_num) (fun x _ => hasDerivAt_const x _) continuousOn_const continuousOn_const (hd ▸ Ra) Rb ?_
  intro P Q u w S J R W V hS hJ hR hW
  have F := r15_val hb hab ha hs V
  have Q0 := F.Q0
  have t := top P Q u w F
  rw [exp_log k0] at hJ ⊢
  rw [← hS] at t
  have S0 : 0 < S := by rw [hS]; exact div_pos (mul_pos c0 Q0) G0
  have sk : 0 < S / (1 - d / 2) := div_pos S0 k0
  have w1 : w < 1 := F.wu.trans_lt F.u1
  have R1 : R = 0 := by rw [hR]; ring
  rw [R1, ← hd] at hW
  rw [← hd] at hJ
  have W1 : W = S / (1 - d / 2) - d - d ^ 2 / 2 := by rw [hW, hJ]; ring
  have Sup := r15_sup d0 (by linarith) a0 ha F
  rw [← hS] at Sup
  obtain ⟨κ, U, κ0, hU, sl, mn⟩ := piece
  have key := r15_scalar (G := Gamma (2 - a)) (Gb := Gamma (2 - b)) hb hd d0 ha ξ0 F hG (Gamma_le_one (by linarith) (by linarith))
    Gb0 (r15_Gamma_le hb.le (by linarith)) N0 hN φ0 hφ hL (hU P Q u w F) sl mn
  rw [← hS] at key
  have wu := F.wu
  have dd : d ^ 2 ≤ d / 2 := by nlinarith only [d0, show d ≤ 1/2 by linarith]
  have u1 := F.u1
  refine ⟨by linarith, by rw [R1]; norm_num, by rw [W1]; linarith only [sk, dd, hab, ha, hd, hb], by rw [W1]; linarith only [Sup, d0, sq_nonneg d], ?_, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_⟩
  · rw [hJ]; linarith only [mul_nonneg d0 k0.le, sk]
  · rw [W1, ← hd]; linarith only [hla, sk, w1]
  · rw [W1, ← hd]; linarith only [hra, t]
  · rw [W1]; linarith only [hlb, sk, u1, hd]
  · rw [W1]; linarith only [hrb, t, wu, hd]
  · rw [← hd]
    refine lt_of_lt_of_eq (div_pos key a0) ?_
    have GQ : S * (Gamma (2 - a) / Q) = 1 - a ^ 2 := by rw [hS]; field_simp
    have e1 : d + S - J = d ^ 2 / 2 - S * (1 / (1 - d / 2) - 1) := by rw [hJ]; ring
    have e2 : (d + S - J - 0 ^ 2 / (2 * (J + 0))) * Gamma (2 - a) / (a * Q)
        = (d ^ 2 / 2 * (Gamma (2 - a) / Q) - (1 - a ^ 2) * (1 / (1 - d / 2) - 1)) / a := by
      rw [← GQ, show (0:ℝ) ^ 2 / (2 * (J + 0)) = 0 by simp, sub_zero, e1]
      generalize 1 / (1 - d / 2) - 1 = c
      field_simp
    rw [e2, W1]
    generalize 1 / (1 - d / 2) - 1 = c
    generalize S / (1 - d / 2) = y
    field_simp
    ring

/-- the top of the shift: linear in `X`, so two end checks -/
lemma r15_top {a b d P Q u w E G L σ : ℝ} (hb : 0 < b) (hab : b ≤ a) (ha : a ≤ 1/2) (hd : d = a - b) (F : R15 a b P Q u w)
    (G0 : 0 < G) (hG : G ≤ Gamma (2 - a)) (E0 : 0 ≤ E) (hE : E ≤ exp (-(3/2 * b))) (L0 : 0 < L) (hL : L ≤ 4 ^ a)
    (h0 : 2 * E * (1 + 0.2274 * d) * d ≤ (2 * (1 - b) * σ - b * 0.2232) * (1 - b) * L)
    (h1 : 2 * (1 - b) ^ 2 * (1 - a ^ 2) * (1 + d / 2 + d ^ 2 / 4 + d ^ 3 / 6)
      ≤ ((2 * (1 - b) * σ - b * 0.2232) * (1 - b) * L + 2 * E * (1 + 0.2274 * d) * (1 - a)) * G) :
    (1 - a ^ 2) * Q / Gamma (2 - a) / (1 - d / 2) - w ≤ σ := by
  have d0 : 0 ≤ d := by linarith
  have m0 : 0 < 1 - b := by linarith
  have k0 : 0 < 1 - d / 2 := by linarith
  have c0 : 0 < 1 - a ^ 2 := by nlinarith
  have m1 := m0.ne'
  have W := r15_w hb hab ha F E0 hE
  have X1 := F.X1
  have Q0 := F.Q0
  have e0 := mul_pos c0 Q0
  rw [← hd] at W
  obtain ⟨Λ, hΛ⟩ : ∃ Λ, Λ = (4:ℝ) ^ a := ⟨_, rfl⟩
  rw [← hΛ] at W X1 hL
  have Λ0 : 0 < Λ := L0.trans_le hL
  obtain ⟨K, hK⟩ : ∃ K, K = 1 + d / 2 + d ^ 2 / 4 + d ^ 3 / 6 := ⟨_, rfl⟩
  obtain ⟨B, hB⟩ : ∃ B, B = 2 * E * (1 + 0.2274 * d) := ⟨_, rfl⟩
  obtain ⟨T, hT⟩ : ∃ T, T = (2 * (1 - b) * σ - b * 0.2232) * (1 - b) := ⟨_, rfl⟩
  have K0 : 0 < K := by rw [hK]; positivity
  have B0 : 0 ≤ B := by rw [hB]; positivity
  rw [← hT, ← hB] at h0 h1
  rw [← hK] at h1
  have T0 : 0 ≤ T := nonneg_of_mul_nonneg_left ((mul_nonneg B0 d0).trans h0) L0
  have y1 : (1 - a ^ 2) * Q / Gamma (2 - a) / (1 - d / 2) ≤ (1 - a ^ 2) * Q / G * K := by
    rw [div_eq_mul_one_div _ (1 - d / 2)]
    refine mul_le_mul (div_le_div_of_nonneg_left e0.le G0 hG) ?_ (one_div_nonneg.2 k0.le) (div_pos e0 G0).le
    rw [div_le_iff₀ k0, hK]
    nlinarith [mul_nonneg (pow_nonneg d0 3) (show 0 ≤ 1 - 2 * d by linarith)]
  have y2 : (1 - a ^ 2) * Q / G * K ≤ (T + B * (Q * (1 - b)) - B * d / Λ) / (2 * (1 - b) ^ 2) := by
    rw [le_div_iff₀ (mul_pos two_pos (pow_pos m0 2)), show (1 - a ^ 2) * Q / G * K * (2 * (1 - b) ^ 2)
      = 2 * (1 - b) ^ 2 * (1 - a ^ 2) * K * Q / G by ring, div_le_iff₀ G0]
    refine (mul_le_mul_of_nonneg_right h1 Q0.le).trans ?_
    have e : T + B * (Q * (1 - b)) - B * d / Λ - (T * L + B * (1 - a)) * Q = (T * (Λ - L) * (Λ * Q) + (T * Λ - B * d) * (1 - Λ * Q)) / Λ := by
      rw [show a = b + d by linarith]; field_simp; ring
    have h : 0 ≤ (T * (Λ - L) * (Λ * Q) + (T * Λ - B * d) * (1 - Λ * Q)) / Λ := by
      have h2 := mul_nonneg T0 (sub_nonneg.2 hL)
      refine div_nonneg (add_nonneg (mul_nonneg h2 (by positivity)) (mul_nonneg (by linarith) (by linarith))) Λ0.le
    rw [← e] at h
    linarith [mul_nonneg h G0.le]
  have y3 : (T + B * (Q * (1 - b)) - B * d / Λ) / (2 * (1 - b) ^ 2)
      = σ + (E * (1 + 0.2274 * d) * (Λ * Q - d / (1 - b)) / (Λ * (1 - b)) - b * 0.2232 / (2 * (1 - b))) := by
    rw [hT, hB]; field_simp; ring
  linarith

lemma r15_mon {x y z w v : ℝ} (x0 : 0 ≤ x) (y0 : 0 ≤ y) (z0 : 0 ≤ z) (w0 : 0 ≤ w) (v0 : 0 ≤ v) (i j k l m : ℕ) :
    0 ≤ x ^ i * y ^ j * z ^ k * w ^ l * v ^ m := by positivity

lemma r15_eu {q ε : ℝ} (q0 : 0 ≤ q) (ε0 : 0 ≤ ε) (n : ℕ) (h : 1 ≤ ε * ∑ i ∈ Finset.range n, q ^ i / i.factorial) : exp (-q) ≤ ε := by
  rw [exp_neg, ← one_div, div_le_iff₀ (exp_pos q)]
  exact h.trans (mul_le_mul_of_nonneg_left (sum_le_exp_of_nonneg q0 n) ε0)

/-- one tangent, as `r15_core` needs it -/
lemma r15_piece {a b d κ q r ε ρ N F L A B c : ℝ} (hb : 0 < b) (hab : b ≤ a) (ha : a ≤ 1/2) (hd : d = a - b) (κ0 : 0 < κ)
    (hε : exp (-q) ≤ ε) (ρ0 : 0 ≤ ρ) (hρ : ρ ≤ exp (-r)) (V0 : 0 ≤ 1 + r - 2 * ε / κ + 2 * (1 - q) * d)
    (sl : 2 * κ * N * ((1 + 0.2274 * d) * (ρ * (1 + r - 2 * ε / κ + 2 * (1 - q) * d))) + F * κ ^ 2 * (1 + 2 * d) ≤ 0.443 * L * (1 + 2 * d))
    (mn : 0 < N * ((1 + 0.2274 * d) * (ρ * (1 + r - 2 * ε / κ + 2 * (1 - q) * d))) + 2 * F * κ * d + A - B - c) :
    ∃ κ U, 0 < κ ∧ (∀ P Q u w, R15 a b P Q u w → U * (1 + 2 * d - 2 * κ * d ^ 2 / (4 ^ a * Q)) ≤ (1 + 2 * d) * (P / Q)) ∧
      2 * κ * N * U + F * κ ^ 2 * (1 + 2 * d) ≤ 0.443 * L * (1 + 2 * d) ∧ 0 < N * U + 2 * F * κ * d + A - B - c := by
  refine ⟨κ, _, κ0, fun P Q u w R => ?_, sl, mn⟩
  rw [hd] at V0 ⊢
  exact r15_tau hb hab ha R κ0 hε ρ0 hρ V0

/-- tangent of `4^a` at `t` -/
lemma r15_L {a t c : ℝ} (h : (4:ℝ) ^ t = c) : c * (1 + log 4 * (a - t)) ≤ 4 ^ a := by
  rw [← h, rpow_def_of_pos (show (0:ℝ) < 4 by norm_num), rpow_def_of_pos (show (0:ℝ) < 4 by norm_num),
    show log 4 * a = log 4 * t + log 4 * (a - t) by ring, exp_add]
  exact mul_le_mul_of_nonneg_left (by linarith [add_one_le_exp (log 4 * (a - t))]) (exp_pos _).le

lemma r15_log4 : 1.38629 ≤ log 4 ∧ log 4 ≤ 1.3863 := by
  rw [show (4:ℝ) = 2 ^ 2 by norm_num, log_pow]
  have := log_two_gt_d9
  have := log_two_lt_d9
  constructor <;> push_cast <;> linarith

lemma r15_LB {a : ℝ} (h : a ≤ 1/2) : 0.6137 + 2.7726 * a ≤ (4:ℝ) ^ a := by
  refine le_trans ?_ (r15_L (t := 1/2) (c := 2) ?_)
  · linarith [mul_le_mul_of_nonneg_right r15_log4.2 (sub_nonneg.2 h)]
  · rw [show (4:ℝ) = 2 ^ (2:ℝ) by norm_num, ← rpow_mul (by norm_num)]; norm_num

lemma r15_LA {a : ℝ} (h : 0 ≤ a) : 0.9239 + 1.96 * a ≤ (4:ℝ) ^ a := by
  have c2 : √2 * √2 = 2 := mul_self_sqrt (by norm_num)
  have c0 := sqrt_nonneg (2:ℝ)
  have l1 : 1.4142 ≤ √2 := (le_sqrt' (by norm_num)).2 (by norm_num)
  have l2 : √2 ≤ 1.41422 := sqrt_le_iff.2 ⟨by norm_num, by norm_num⟩
  obtain ⟨g1, g2⟩ := r15_log4
  refine le_trans ?_ (r15_L (t := 1/4) (c := √2) ?_)
  · have k1 : 1.96 ≤ √2 * log 4 := le_trans (by norm_num) (mul_le_mul l1 g1 (by norm_num) c0)
    have k2 : √2 * log 4 ≤ √2 * 1.3863 := mul_le_mul_of_nonneg_left g2 c0
    linarith [mul_le_mul_of_nonneg_right k1 h]
  · have h4 : (4:ℝ) ^ (1/4:ℝ) = ((2:ℝ) ^ (2:ℝ)) ^ (1/4:ℝ) := by norm_num
    rw [h4, ← rpow_mul (by norm_num), sqrt_eq_rpow]; norm_num
end
end Smol1
