import Pos.R7P5
/-! R7, paper sections 2-3 assembled: the sign for `z ≥ .40`. -/
open Real Set
namespace Smol1
noncomputable section

lemma r7_sig {q q0 q1 : ℝ} (h : q0 < q1) (l : q0 ≤ q) (r : q ≤ q1) :
    ∃ σ : ℝ, 0 ≤ σ ∧ σ ≤ 1 ∧ q = (1 - σ) * q0 + σ * q1 := by
  have d : 0 < q1 - q0 := by linarith
  refine ⟨(q - q0) / (q1 - q0), div_nonneg (by linarith) d.le, (div_le_one d).2 (by linarith), ?_⟩
  field_simp
  ring

/-- a chord of endpoint values below a tangent of `q^{-j}` -/
lemma r7_Tpc {q q0 q1 σ T0 T1 K j tp : ℝ} (qp : 0 < q) (tp0 : 0 < tp) (j0 : 0 ≤ j) (hK : K ≤ tp ^ (-j))
    (p : 0 ≤ 1 - j * (q - tp) / tp) (s0 : 0 ≤ σ) (s1 : σ ≤ 1) (e : q = (1 - σ) * q0 + σ * q1)
    (h0 : T0 ≤ K * (1 - j * (q0 - tp) / tp)) (h1 : T1 ≤ K * (1 - j * (q1 - tp) / tp)) :
    (1 - σ) * T0 + σ * T1 ≤ q ^ (-j) := by
  refine le_trans ?_ (r7_tan qp tp0 j0 hK p)
  refine (add_le_add (mul_le_mul_of_nonneg_left h0 (by linarith)) (mul_le_mul_of_nonneg_left h1 s0)).trans (le_of_eq ?_)
  rw [e]; ring

lemma r7_H4 {q h : ℝ} (q0 : 0 ≤ q) (h0 : 0 ≤ h) (k : h ^ 5 ≤ q ^ 3) : h ≤ q ^ (1 - 0.4 : ℝ) := by
  refine le_of_pow_le_pow_left₀ (n := 5) (by norm_num) (rpow_nonneg q0 _) (k.trans (le_of_eq ?_))
  rw [← rpow_natCast (q ^ (1 - 0.4 : ℝ)), ← rpow_mul q0, show (1 - 0.4 : ℝ) * ((5:ℕ):ℝ) = ((3:ℕ):ℝ) by norm_num,
    rpow_natCast]
lemma r7_H5 {q h : ℝ} (q0 : 0 ≤ q) (h0 : 0 ≤ h) (k : h ^ 2 ≤ q) : h ≤ q ^ (1 - 0.5 : ℝ) := by
  refine le_of_pow_le_pow_left₀ (n := 2) (by norm_num) (rpow_nonneg q0 _) (k.trans (le_of_eq ?_))
  rw [← rpow_natCast (q ^ (1 - 0.5 : ℝ)), ← rpow_mul q0, show (1 - 0.5 : ℝ) * ((2:ℕ):ℝ) = 1 by norm_num, rpow_one]

lemma r7_K {tp j K : ℝ} (tp0 : 0 < tp) (K0 : 0 ≤ K) (n m : ℕ) (n0 : n ≠ 0) (e : j * n = m) (k : K ^ n * tp ^ m ≤ 1) :
    K ≤ tp ^ (-j) := by
  refine le_of_pow_le_pow_left₀ n0 (rpow_nonneg tp0.le _) ?_
  have : (tp ^ (-j)) ^ n = (tp ^ m)⁻¹ := by
    rw [← rpow_natCast (tp ^ (-j)), ← rpow_mul tp0.le, neg_mul, e, rpow_neg tp0.le, rpow_natCast]
  rw [this, ← one_div, le_div_iff₀ (pow_pos tp0 m)]
  exact k

/-- the chords of `K q^{3/4}` -/
lemma r7_t34 {q q0 q1 σ t0 t1 : ℝ} (x0 : 0 ≤ q0) (x1 : 0 ≤ q1) (s0 : 0 ≤ σ) (s1 : σ ≤ 1)
    (e : q = (1 - σ) * q0 + σ * q1) (a0 : 0 ≤ t0) (a1 : 0 ≤ t1) (h0 : t0 ^ 4 ≤ 1.24 ^ 4 * 0.48 * q0 ^ 3)
    (h1 : t1 ^ 4 ≤ 1.24 ^ 4 * 0.48 * q1 ^ 3) : ((1 - σ) * t0 + σ * t1) ^ 4 ≤ 1.24 ^ 4 * 0.48 * q ^ 3 := by
  obtain ⟨K, hK⟩ : ∃ K : ℝ, K = 1.24 * (0.48:ℝ) ^ (0.25:ℝ) := ⟨_, rfl⟩
  have K0 : 0 ≤ K := by rw [hK]; exact mul_nonneg (by norm_num) (rpow_nonneg (by norm_num) _)
  have key : ∀ x : ℝ, 0 ≤ x → (K * x ^ (0.75:ℝ)) ^ 4 = 1.24 ^ 4 * 0.48 * x ^ 3 := by
    intro x x0'
    have e1 : ((0.48:ℝ) ^ (0.25:ℝ)) ^ 4 = 0.48 := by
      rw [← rpow_natCast ((0.48:ℝ) ^ (0.25:ℝ)), ← rpow_mul (by norm_num),
        show (0.25:ℝ) * ((4:ℕ):ℝ) = 1 by norm_num, rpow_one]
    have e2 : (x ^ (0.75:ℝ)) ^ 4 = x ^ 3 := by
      rw [← rpow_natCast (x ^ (0.75:ℝ)), ← rpow_mul x0',
        show (0.75:ℝ) * ((4:ℕ):ℝ) = ((3:ℕ):ℝ) by norm_num, rpow_natCast]
    rw [hK, mul_pow, mul_pow, e1, e2]
  have up : ∀ x y : ℝ, 0 ≤ x → 0 ≤ y → y ^ 4 ≤ 1.24 ^ 4 * 0.48 * x ^ 3 → y / K ≤ x ^ (0.75:ℝ) := by
    intro x y x0' y0 k
    have Kp : 0 < K := by rw [hK]; exact mul_pos (by norm_num) (rpow_pos_of_pos (by norm_num) _)
    rw [div_le_iff₀ Kp, mul_comm]
    refine le_of_pow_le_pow_left₀ (n := 4) (by norm_num) (mul_nonneg K0 (rpow_nonneg x0' _)) ?_
    rw [key x x0']; exact k
  have Kp : 0 < K := by rw [hK]; exact mul_pos (by norm_num) (rpow_pos_of_pos (by norm_num) _)
  have c := r7_chordH (p := 0.75) (by norm_num) (by norm_num) x0 x1 s0 s1 e (up q0 t0 x0 a0 h0) (up q1 t1 x1 a1 h1)
  have q00 : 0 ≤ q := by
    rw [e]; exact add_nonneg (mul_nonneg (by linarith) x0) (mul_nonneg s0 x1)
  have c' : (1 - σ) * t0 + σ * t1 ≤ K * q ^ (0.75:ℝ) := by
    have := mul_le_mul_of_nonneg_left c K0
    refine le_trans (le_of_eq ?_) this
    field_simp
  rw [← key q q00]
  exact pow_le_pow_left₀ (add_nonneg (mul_nonneg (by linarith) a0) (mul_nonneg s0 a1)) c' 4

/-- both slopes, `.40 ≤ z ≤ .50` -/
lemma r7_lo {a d q S M G r w g τ ξ qm φ s δ T H t A D E N : ℝ} (h : r7F a d q S M G r w g τ)
    (hM : M = d + S - (d * exp (0.7 * a / (1 - a ^ 2) * (S - d)) + S / exp (0.7 * a / (1 - a ^ 2) * (S - d))))
    (z0 : 0.4 ≤ d / a) (z1 : d / a ≤ 0.5) (ξ0 : 0 ≤ ξ) (ξ1 : ξ ≤ 0.99)
    (qq : q ≤ qm) (qm1 : qm ≤ 0.48) (hN : ∀ s : ℝ, 0 ≤ s → s ≤ 0.6 → s * q ^ s ≤ N) (N0 : 0 ≤ N) (N1 : N ≤ 0.39)
    (φ0 : 0 < φ) (hφ : φ ≤ 0.55 * (1 - 0.275 * (0.45 + 0.79 * qm)) * (1.473 - ξ * qm - 1.008 * 1.19 * N))
    (s0 : 0 ≤ s) (hY1 : 0.43 + 0.36 * 0.22 - 0.28 - ξ * (0.4 - 0.22) - s * 0.22 ≤ 0.258 - 0.1 * ξ - s * 0.22 + δ)
    (hY2 : 0.43 + 0.36 * 0.3 - 0.28 - ξ * (0.4 - 0.3) - s * 0.3 ≤ 0.258 - 0.1 * ξ - s * 0.22 + δ)
    (t0 : 0 ≤ t) (t1 : t ≤ 1) (tT : t ≤ r7T a d q) (hT : T ≤ q ^ (-0.4 : ℝ)) (hH : H ≤ q ^ (1 - 0.4 : ℝ))
    (A0 : 0 ≤ A) (sec : r7S 1.15 0 A 0 D E (d / a) q w (q ^ (-(d / a))) (q ^ (-0.4 : ℝ)) t)
    (P0 : 0 < r7P (0.258 - 0.1 * ξ) 0.22 δ ξ s φ A 0 D E q T H t w)
    (P1 : 0 < r7P (0.258 - 0.1 * ξ) 0.22 δ ξ s φ 0.75 0.55 0 1 q T H t w) :
    ∀ η : ℝ, η = 0 ∨ η = 1.19 → 0 < r7E 0.7 a d q S M G r w g τ ξ η := by
  have q0 := h.q0
  have a0 : 0 < a := by linarith [h.a0]
  have q1 : q ≤ 1 := by linarith [h.q1]
  have d2 : 0.22 ≤ d := by rw [le_div_iff₀ a0] at z0; linarith [h.a0]
  have d3 : d ≤ 0.3 := by rw [div_le_iff₀ a0] at z1; linarith [h.a1]
  have n4 : 0.4 ≤ 1 - a := by linarith [h.a1]
  have rr : 0.96 ≤ r := by
    refine le_trans ?_ h.rlo
    have := mul_le_mul d3 (show 0.275 * (d / a) - 0.01 ≤ 0.1275 by linarith) (by linarith) (by norm_num)
    linarith
  have hY : 0.43 + 0.36 * d - 0.7 * (1 - a) - ξ * (1 - a - d) - s * d ≤ (0.258 - 0.1 * ξ) - s * 0.22 + δ := by
    have m := mul_le_mul_of_nonneg_left n4 (show 0 ≤ 0.7 + ξ by linarith)
    obtain ⟨l, hl⟩ : ∃ l, l = (d - 0.22) / 0.08 := ⟨_, rfl⟩
    have l0 : 0 ≤ l := by rw [hl]; exact div_nonneg (by linarith) (by norm_num)
    have l1 : 0 ≤ 1 - l := by
      have : l ≤ 1 := by rw [hl, div_le_one (by norm_num)]; linarith
      linarith
    have ed : d = 0.22 + 0.08 * l := by rw [hl]; ring
    have k1 := mul_le_mul_of_nonneg_left hY1 l1
    have k2 := mul_le_mul_of_nonneg_left hY2 l0
    rw [ed]
    linear_combination k1 + k2 + m
  have hNz : (1 - d / a) * q ^ (1 - d / a) ≤ N := hN _ (by linarith) (by linarith)
  have hχ : q ^ (-0.4 : ℝ) ≤ q ^ (-(d / a)) := rpow_le_rpow_of_exponent_ge q0 q1 (by linarith)
  have X0 : 0 ≤ q ^ (-0.4 : ℝ) := rpow_nonneg q0.le _
  have qX : q * q ^ (-0.4 : ℝ) = q ^ (1 - 0.4 : ℝ) := by
    conv_lhs => arg 1; rw [← rpow_one q]
    rw [← rpow_add q0]; congr 1
  rw [← qX] at hH
  intro η hη
  rcases hη with rfl | rfl
  · refine r7_concl (Ys := 0.258 - 0.1 * ξ) (ds := 0.22) (δ := δ) (s := s) (φ := φ) (qm := qm) (N := N)
      (Bh := 1.15) (Ch := 0) (Xj := q ^ (-0.4 : ℝ)) (T := T) (H := H) (t := t) (A := A) (C0 := 0) (D := D) (E := E)
      h rfl hM ξ0 ξ1 le_rfl (by norm_num) qq qm1 z0 hNz N0 N1 φ0 ?_ s0 hY (by norm_num) le_rfl
      (r7_B1 a0 h.a1 z0 z1 rr) (by rw [mul_zero]) t0 t1 tT sec A0 le_rfl hT hH P0
    refine hφ.trans (mul_le_mul_of_nonneg_left ?_ ?_)
    · have := mul_nonneg (show (0:ℝ) ≤ 1.008 * 1.19 by norm_num) N0
      linarith
    · linarith
  · have B := r7_B2 a0 h.a1 z0 z1 rr
    exact r7_concl (Ys := 0.258 - 0.1 * ξ) (ds := 0.22) (δ := δ) (s := s) (φ := φ) (qm := qm) (N := N)
      (Bh := 0.75 + 1.4 * (d / a - 0.4)) (Ch := 1.14 * (1 - d / a)) (Xj := q ^ (-0.4 : ℝ)) (T := T) (H := H) (t := t)
      (A := 0.75) (C0 := 0.55) (D := 0) (E := 1)
      h rfl hM ξ0 ξ1 (by norm_num) le_rfl qq qm1 z0 hNz N0 N1 φ0 hφ s0 hY (by linarith) (by linarith)
      B.1 B.2 t0 t1 tT (r7_s2_3 z0 z1 q0.le h.w0 t0 X0 hχ) (by norm_num) (by norm_num) hT hH P1

/-- both slopes, `z ≥ .50` -/
lemma r7_hi {a d q S M G r w g τ ξ qm φ s T H t A D E N : ℝ} (h : r7F a d q S M G r w g τ)
    (hM : M = d + S - (d * exp (0.7 * a / (1 - a ^ 2) * (S - d)) + S / exp (0.7 * a / (1 - a ^ 2) * (S - d))))
    (z0 : 0.5 ≤ d / a) (ξ0 : 0 ≤ ξ) (ξ1 : ξ ≤ 0.99)
    (qq : q ≤ qm) (qm1 : qm ≤ 0.48) (hN : ∀ s : ℝ, 0 ≤ s → s ≤ 0.6 → s * q ^ s ≤ N) (N0 : 0 ≤ N) (N1 : N ≤ 0.39)
    (φ0 : 0 < φ) (hφ : φ ≤ 0.55 * (1 - 0.275 * (0.45 + 0.79 * qm)) * (1.473 - ξ * qm - 1.008 * 1.19 * N))
    (s0 : 0 ≤ s)
    (t0 : 0 ≤ t) (t1 : t ≤ 1) (tT : t ≤ r7T a d q) (hT : T ≤ q ^ (-0.5 : ℝ)) (hH : H ≤ q ^ (1 - 0.5 : ℝ))
    (A0 : 0 ≤ A) (sec : ∀ y : ℝ, d / a = 0.5 + y → 0 ≤ y → y ≤ 0.32 → q ^ (-0.5 : ℝ) ≤ q ^ (-(d / a)) * (1 - 0.63 * y)
      → r7S (1.22 + 0.65 * y) 0 A 0 D E (d / a) q w (q ^ (-(d / a))) (q ^ (-0.5 : ℝ)) t)
    (P0 : 0 < r7P 0.294 0.4 (0.125 * max (s - 0.36 - ξ) 0) ξ s φ A 0 D E q T H t w)
    (P1 : 0 < r7P 0.294 0.4 (0.125 * max (s - 0.36 - ξ) 0) ξ s φ 0.89 0.4 0 0.82 q T H t w) :
    ∀ η : ℝ, η = 0 ∨ η = 1.19 → 0 < r7E 0.7 a d q S M G r w g τ ξ η := by
  have q0 := h.q0
  have a0 : 0 < a := by linarith [h.a0]
  have q1 : q ≤ 1 := by linarith [h.q1]
  have d2 : 0.275 ≤ d := by rw [le_div_iff₀ a0] at z0; linarith [h.a0]
  obtain ⟨y, hy⟩ : ∃ y, y = d / a - 0.5 := ⟨_, rfl⟩
  have ez : d / a = 0.5 + y := by rw [hy]; ring
  have y0 : 0 ≤ y := by linarith
  have za : d / a ≤ 9 / 11 := by
    rw [div_le_iff₀ a0]; linarith [h.dn, h.a0]
  have y1 : y ≤ 0.32 := by rw [hy]; linarith
  have dz : d ≤ 0.6 * (d / a) := by
    have e : d / a * a = d := div_mul_cancel₀ _ a0.ne'
    have := mul_le_mul_of_nonneg_left h.a1 (show 0 ≤ d / a by linarith)
    linarith
  have rr : 0.95 - 0.16 * y ≤ r := by
    refine le_trans ?_ h.rlo
    have k0 : 0 ≤ 0.275 * (d / a) - 0.01 := by linarith
    rcases le_total y 0.25 with c | c
    · have h1 := mul_le_mul_of_nonneg_right dz k0
      have h2 : 0.6 * (d / a) * (0.275 * (d / a) - 0.01) ≤ 0.05 + 0.16 * y := by
        rw [ez]
        nlinarith only [y0, c, mul_nonneg y0 (sub_nonneg.2 c)]
      linarith only [h1, h2]
    · have h1 := mul_le_mul_of_nonneg_right h.d1 k0
      have h2 : 0.45 * (0.275 * (d / a) - 0.01) ≤ 0.05 + 0.16 * y := by
        rw [ez]; linarith only [c]
      linarith only [h1, h2]
  have hY : 0.43 + 0.36 * d - 0.7 * (1 - a) - ξ * (1 - a - d) - s * d ≤ 0.294 - s * 0.4 + 0.125 * max (s - 0.36 - ξ) 0 := by
    have m0 : 0 ≤ max (s - 0.36 - ξ) 0 := le_max_right _ _
    have m1 : s - 0.36 - ξ ≤ max (s - 0.36 - ξ) 0 := le_max_left _ _
    have dn := h.dn
    rcases le_total d 0.4 with c | c
    · have n4 : 0.4 ≤ 1 - a := by linarith [h.a1]
      have m := mul_le_mul_of_nonneg_left n4 (show 0 ≤ 0.7 + ξ by linarith)
      have u : (s - 0.36 - ξ) * (0.4 - d) ≤ 0.125 * max (s - 0.36 - ξ) 0 := by
        have := mul_le_mul m1 (show 0.4 - d ≤ 0.125 by linarith) (by linarith) m0
        linarith only [this]
      linarith only [m, u]
    · have m := mul_le_mul_of_nonneg_left dn (show 0 ≤ ξ by linarith)
      have u := mul_le_mul_of_nonneg_left c s0
      linarith only [m, u, dn, c, m0]
  have hNz : (1 - d / a) * q ^ (1 - d / a) ≤ N := hN _ (by linarith) (by linarith)
  have X0 : 0 ≤ q ^ (-0.5 : ℝ) := rpow_nonneg q0.le _
  have χ0 : 0 ≤ q ^ (-(d / a)) := rpow_nonneg q0.le _
  have hχ : q ^ (-0.5 : ℝ) ≤ q ^ (-(d / a)) * (1 - 0.63 * y) := by
    have e : q ^ (-0.5 : ℝ) = q ^ (-(d / a)) * q ^ y := by
      rw [← rpow_add q0]; congr 1; rw [ez]; ring
    rw [e]
    exact mul_le_mul_of_nonneg_left (r7_qy q0 h.q1 y0 y1) χ0
  have qX : q * q ^ (-0.5 : ℝ) = q ^ (1 - 0.5 : ℝ) := by
    conv_lhs => arg 1; rw [← rpow_one q]
    rw [← rpow_add q0]; congr 1
  rw [← qX] at hH
  have z4 : 0.4 ≤ d / a := by linarith
  intro η hη
  rcases hη with rfl | rfl
  · refine r7_concl (Ys := 0.294) (ds := 0.4) (δ := 0.125 * max (s - 0.36 - ξ) 0) (s := s) (φ := φ) (qm := qm) (N := N)
      (Bh := 1.22 + 0.65 * y) (Ch := 0) (Xj := q ^ (-0.5 : ℝ)) (T := T) (H := H) (t := t) (A := A) (C0 := 0) (D := D) (E := E)
      h rfl hM ξ0 ξ1 le_rfl (by norm_num) qq qm1 z4 hNz N0 N1 φ0 ?_ s0 hY (by linarith) le_rfl
      (r7_B3 a0 h.a1 ?_ ez y0 y1 rr) (by rw [mul_zero]) t0 t1 tT (sec y ez y0 y1 hχ) A0 le_rfl hT hH P0
    · refine hφ.trans (mul_le_mul_of_nonneg_left ?_ ?_)
      · have := mul_nonneg (show (0:ℝ) ≤ 1.008 * 1.19 by norm_num) N0
        linarith
      · linarith
    · rw [le_div_iff₀ (by linarith)]
      have e : a * (d / a) = d := mul_div_cancel₀ _ a0.ne'
      linarith [h.dn]
  · have B := r7_B4 a0 h.a1 ez y0 y1 rr
    exact r7_concl (Ys := 0.294) (ds := 0.4) (δ := 0.125 * max (s - 0.36 - ξ) 0) (s := s) (φ := φ) (qm := qm) (N := N)
      (Bh := 0.91 + 1.2 * y) (Ch := 0.55 - 1.15 * y) (Xj := q ^ (-0.5 : ℝ)) (T := T) (H := H) (t := t)
      (A := 0.89) (C0 := 0.4) (D := 0) (E := 0.82)
      h rfl hM ξ0 ξ1 (by norm_num) le_rfl qq qm1 z4 hNz N0 N1 φ0 hφ s0 hY (by linarith) (by linarith)
      B.1 B.2 t0 t1 tT (r7_s2_6 ez y0 y1 q0.le h.q1 h.w0 h.w1 t0 X0 hχ) (by norm_num) (by norm_num) hT hH P1

end
end Smol1
