import Pos.R7P9
import Pos.R7P10
/-! R7, paper sections 4-6: the sign in R6 (5) for `z ≤ .40`. -/
open Real Set
namespace Smol1
noncomputable section

/-- the remainder of R6 (8) for the smaller values of `ρ` -/
lemma r7_R2 {a d q S M G r w g τ ρ ρ0 ξ C χ Cq qm φ : ℝ} (h : r7F a d q S M G r w g τ) (d24 : d ≤ 0.24)
    (r00 : 0 < ρ0) (r0 : ρ0 ≤ ρ) (r1 : ρ ≤ 0.33)
    (hM : M = d + S - (d * exp (ρ * (S - d)) + S / exp (ρ * (S - d))))
    (ξ0 : 0 ≤ ξ) (qq : q ≤ qm) (hC : C * χ * q ≤ Cq)
    (φ0 : 0 ≤ φ) (hφ : φ ≤ ρ0 * (1 - ρ0 * (0.24 + 0.79 * qm) / 2) * (1.473 - ξ * qm - Cq))
    (pos : 0 ≤ 1 - ρ0 * (0.24 + 0.79 * qm) / 2) (pos' : 0 ≤ 1.473 - ξ * qm - Cq) :
    φ * (d - S) ^ 2 / q ≤ M * (G / (a * q) - ξ - C * χ) ∧ 0 ≤ M * (G / (a * q) - ξ - C * χ)
      ∧ 0 ≤ M ∧ M ≤ 0.33 * (d - S) ^ 2 := by
  have q0 := h.q0
  have a0 : 0 < a := by linarith [h.a0]
  have d0 : 0 ≤ d := by linarith [h.d0]
  have ρp : 0 < ρ := r00.trans_le r0
  have Sm : S ≤ 0.79 * qm := h.S1.trans (by linarith)
  have Sm' : S ≤ 0.38 := h.S1.trans (by linarith [h.q1])
  have Sd0 : 0 ≤ S + d := by linarith [h.S0]
  have Sd1 : S + d ≤ 0.62 := by linarith
  have k1 : ρ * (S + d) ≤ 1 := (mul_le_mul r1 Sd1 Sd0 (by norm_num)).trans (by norm_num)
  have m := r6_M d0 h.S0 ρp k1
  rw [← hM] at m
  have low : ρ0 * (1 - ρ0 * (0.24 + 0.79 * qm) / 2) ≤ ρ * (1 - ρ * (S + d) / 2) := by
    have x1 : S + d ≤ 0.24 + 0.79 * qm := by linarith
    have e : ρ * (1 - ρ * (S + d) / 2) - ρ0 * (1 - ρ0 * (S + d) / 2)
        = (ρ - ρ0) * (1 - (ρ + ρ0) * (S + d) / 2) := by ring
    have v : (ρ + ρ0) * (S + d) ≤ 0.66 * 0.62 := mul_le_mul (by linarith) Sd1 Sd0 (by norm_num)
    have n1 := mul_nonneg (sub_nonneg.2 r0) (show 0 ≤ 1 - (ρ + ρ0) * (S + d) / 2 by linarith only [v])
    have n2 : ρ0 * (ρ0 * (S + d) / 2) ≤ ρ0 * (ρ0 * (0.24 + 0.79 * qm) / 2) :=
      mul_le_mul_of_nonneg_left (by have := mul_le_mul_of_nonneg_left x1 r00.le; linarith) r00.le
    linarith only [e, n1, n2]
  have M1 : ρ0 * (1 - ρ0 * (0.24 + 0.79 * qm) / 2) * (d - S) ^ 2 ≤ M :=
    le_trans (mul_le_mul_of_nonneg_right low (sq_nonneg _)) m.1
  have M0 : 0 ≤ M := le_trans (mul_nonneg (mul_nonneg r00.le pos) (sq_nonneg _)) M1
  have main : φ * (d - S) ^ 2 / q ≤ M * (G / (a * q) - ξ - C * χ) := by
    have Ga : 1.473 ≤ G / a := by rw [le_div_iff₀ a0]; linarith [h.G0, h.a1]
    have qm' : ξ * q ≤ ξ * qm := mul_le_mul_of_nonneg_left qq ξ0
    have e : M * (G / (a * q) - ξ - C * χ) = M * (G / a - ξ * q - C * χ * q) / q := by
      have := q0.ne'; have := a0.ne'; field_simp
    rw [e]
    refine div_le_div_of_nonneg_right ?_ q0.le
    have k2 : 1.473 - ξ * qm - Cq ≤ G / a - ξ * q - C * χ * q := by linarith only [Ga, qm', hC]
    have := mul_le_mul M1 k2 pos' M0
    refine le_trans ?_ this
    have := mul_le_mul_of_nonneg_right hφ (sq_nonneg (d - S))
    exact this.trans (le_of_eq (by ring))
  exact ⟨main, le_trans (div_nonneg (mul_nonneg φ0 (sq_nonneg _)) q0.le) main, M0,
    m.2.trans (mul_le_mul_of_nonneg_right r1 (sq_nonneg _))⟩

/-- the positive part of `(d - S)²` -/
lemma r7_pp {d q S φ R : ℝ} (S1 : S ≤ 0.79 * q) (q0 : 0 < q) (φ0 : 0 ≤ φ) (h : φ * (d - S) ^ 2 / q ≤ R)
    (c : 0.79 * q ≤ d) : φ * (d - 0.79 * q) ^ 2 / q ≤ R := by
  refine le_trans (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ φ0) q0.le) h
  exact pow_le_pow_left₀ (by linarith) (by linarith) 2

/-- `C q^{1-z}` for `q ≤ .16`: `(1-z) q^{1-z} ≤ 1/(e log (1/q))` -/
lemma r7_Cq16 {q s : ℝ} (q0 : 0 < q) (q1 : q ≤ 0.16) (s0 : 0 ≤ s) : s * q ^ s ≤ 0.206 := by
  have L : 1.786 ≤ -log q := by
    have h1 : log q ≤ log 0.16 := log_le_log q0 q1
    have h2 : log (0.16:ℝ) = -log 6.25 := by rw [← log_inv]; norm_num
    have h3 : log (6.25:ℝ) = 2 * log 2 + 2 * log (5 / 4) := by
      rw [show (6.25:ℝ) = 2 ^ 2 * (5 / 4) ^ 2 by norm_num, log_mul (by norm_num) (by norm_num), log_pow, log_pow]
      norm_num
    have h4 := one_sub_inv_le_log_of_pos (show (0:ℝ) < 5 / 4 by norm_num)
    have h5 := log_two_gt_d9
    norm_num at h4
    linarith
  have x : s * -log q ≤ exp (s * -log q - 1) := by
    have := add_one_le_exp (s * -log q - 1); linarith
  have e : q ^ s = exp (-(s * -log q)) := by rw [rpow_def_of_pos q0]; congr 1; ring
  have e1 : exp (s * -log q - 1) * exp (-(s * -log q)) = exp (-1) := by rw [← exp_add]; congr 1; ring
  have k := mul_le_mul_of_nonneg_right x (exp_pos (-(s * -log q))).le
  rw [e1] at k
  have m := mul_le_mul_of_nonneg_left L (mul_nonneg s0 (exp_pos (-(s * -log q))).le)
  have E := exp_neg_one_lt_d9
  rw [e]
  linarith only [k, m, E]

lemma r7F.tau {a d q S M G r w g τ : ℝ} (h : r7F a d q S M G r w g τ) :
    r7T a d q ≤ τ ∧ q ^ (-(d / a)) * w + (1 - d / a) * (r7T a d q * (1 - w) ^ ((1 - a + d) / (1 - a))) ≤ τ
      ∧ q ^ (-(d / a)) * w + (1 - d / a) * (r7T a d q * (1 - w) ^ ((1 - a + d) / (1 - a))) ≤ q ^ (-(d / a))
      ∧ 0 ≤ r7T a d q ∧ 1 ≤ q ^ (-(d / a)) ∧ r7T a d q ≤ 1 := by
  have q0 := h.q0
  have a0 : 0 < a := by linarith [h.a0]
  have n0 : 0 < 1 - a := by linarith [h.a1]
  have d0 : 0 ≤ d := by linarith [h.d0]
  have za : d / a ≤ 1 := by rw [div_le_one a0]; linarith [h.dn, h.a0]
  have zz : 0 ≤ 1 - d / a := by linarith
  have u : 0 < q / 0.48 := div_pos q0 (by norm_num)
  have u1 : q / 0.48 ≤ 1 := by rw [div_le_one (by norm_num)]; exact h.q1
  have T0 : 0 ≤ r7T a d q :=
    mul_nonneg (mul_nonneg (div_nonneg n0.le (by linarith)) (exp_pos _).le) (rpow_nonneg u.le _)
  have χ1 : 1 ≤ q ^ (-(d / a)) :=
    one_le_rpow_of_pos_of_le_one_of_nonpos q0 (by linarith [h.q1]) (neg_nonpos.2 (div_nonneg d0 a0.le))
  have T1 : r7T a d q ≤ 1 := by
    have e1 : (1 - a) / (1 - a + d) * exp (0.24 * d) ≤ 1 := by
      rw [div_mul_eq_mul_div, div_le_one (by linarith)]
      have x : exp (0.24 * d) ≤ 1 + 0.24 * d + (0.24 * d) ^ 2 := by
        have := abs_exp_sub_one_sub_id_le (x := 0.24 * d) (by rw [abs_of_nonneg (by linarith)]; linarith [h.d1])
        have := le_abs_self (exp (0.24 * d) - 1 - 0.24 * d)
        linarith
      have m := mul_le_mul_of_nonneg_left x n0.le
      have c : (1 - a) * (0.24 + 0.0576 * d) ≤ 1 := by
        have := mul_le_mul (show 1 - a ≤ 0.45 by linarith [h.a0]) (show 0.24 + 0.0576 * d ≤ 0.3 by linarith [h.d1])
          (by linarith) (by norm_num)
        linarith
      have := mul_le_mul_of_nonneg_left c d0
      linarith only [m, this]
    have e2 : (q / 0.48) ^ (d / (1 - a)) ≤ 1 := rpow_le_one u.le u1 (div_nonneg d0 n0.le)
    exact (mul_le_mul e1 e2 (rpow_nonneg u.le _) zero_le_one).trans (by norm_num)
  have p1 : 1 ≤ (1 - a + d) / (1 - a) := by rw [le_div_iff₀ n0]; linarith
  have w1 : 0 ≤ 1 - w := by linarith [h.w1]
  have pw : (1 - w) ^ ((1 - a + d) / (1 - a)) ≤ 1 - w := by
    have := rpow_le_rpow_of_exponent_ge' w1 (by linarith [h.w0]) zero_le_one p1
    rwa [rpow_one] at this
  have P0 : 0 ≤ (1 - w) ^ ((1 - a + d) / (1 - a)) := rpow_nonneg w1 _
  refine ⟨h.Tτ, ?_, ?_, T0, χ1, T1⟩
  · have := mul_le_mul_of_nonneg_left h.gτ zz
    linarith only [this, h.χτ]
  · have k : (1 - d / a) * (r7T a d q * (1 - w) ^ ((1 - a + d) / (1 - a))) ≤ 1 - w := by
      have k1 := mul_le_mul T1 pw P0 zero_le_one
      have k2 := mul_le_mul (show 1 - d / a ≤ 1 by linarith [div_nonneg d0 a0.le]) k1 (mul_nonneg T0 P0) zero_le_one
      linarith only [k2]
    have := mul_le_mul_of_nonneg_right χ1 w1
    linarith only [k, this]

/-- `R - Y + ξ L q - K w` and the `τ` terms, `η = 0` -/
lemma r7_red0 {a d q S M G r w g τ ξ k f : ℝ} (h : r7F a d q S M G r w g τ) (f0 : 0 ≤ f) (fB : f ≤ r7b0 a d r) :
    M * (G / (a * q) - ξ - 0) - (0.43 + 0.36 * d - k * (1 - a) - ξ * (1 - a - d)) - (k + ξ) * w
      + ξ * (q * (((1 - a) * (1 + a - 2 * k * a) + 2 * k * a * w) / G))
      + f * (q ^ (-(d / a)) * w + (1 - d / a) * (r7T a d q * (1 - w) ^ ((1 - a + d) / (1 - a))))
      + (r7b0 a d r - f) * r7T a d q
      ≤ r7E k a d q S M G r w g τ ξ 0 := by
  obtain ⟨T, χU, _, _, _, _⟩ := h.tau
  have h1 := mul_le_mul_of_nonneg_left χU f0
  have h2 := mul_le_mul_of_nonneg_left T (sub_nonneg.2 fB)
  have e : r7E k a d q S M G r w g τ ξ 0 = M * (G / (a * q) - ξ - 0)
      - (0.43 + 0.36 * d - k * (1 - a) - ξ * (1 - a - d)) - (k + ξ) * w
      + ξ * (q * (((1 - a) * (1 + a - 2 * k * a) + 2 * k * a * w) / G)) + r7b0 a d r * τ := by
    unfold r7E r7b0; ring
  rw [e]
  linarith only [h1, h2]

/-- the two sufficient tests (4) conclude -/
lemma r7_fin {R Pq ET Ms K Y w p : ℝ} (w0 : 0 ≤ w) (w1 : w ≤ 1) (p1 : 1 ≤ p) (p6 : p ≤ 1.6) (R0 : 0 ≤ R)
    (P0 : 0 ≤ Pq) (E0 : 0 ≤ ET)
    (H : (1.25 * max Y 0 < R + Pq + ET ∧ K + 1.25 * max Y 0 < Ms) ∨ (max Y 0 < R + Pq + ET ∧ K + p * max Y 0 < Ms)) :
    0 < R + Pq * (1 - w) + (Ms - K) * w + ET * (1 - w) ^ p - Y := by
  have hA : 0 ≤ R + Pq := add_nonneg R0 P0
  have key : Y < (R + Pq) * (1 - w) + (Ms - K) * w + ET * (1 - w) ^ p := by
    rcases H with ⟨Z, Mt⟩ | ⟨Z, Mt⟩
    · exact r7_test89 w0 w1 p1 p6 hA (le_max_right _ _) (le_max_left _ _) Z (by linarith)
    · exact r7_test20 w0 w1 p1 hA E0 (le_max_right _ _) (le_max_left _ _) Z (by linarith)
  have := mul_nonneg R0 w0
  linarith only [key, this]

/-- `η = 0`, tests (4) -/
lemma r7_pos0 {a d q S M G r w g τ ξ k f l0 l1 Et : ℝ} (h : r7F a d q S M G r w g τ) (ξ0 : 0 ≤ ξ)
    (z0 : 0 ≤ d / a) (R0 : 0 ≤ M * (G / (a * q) - ξ - 0))
    (f0 : 0 ≤ f) (fB : f ≤ r7b0 a d r) (E0 : 0 ≤ Et) (EE : Et ≤ r7b0 a d r - f * (d / a))
    (l00 : 0 ≤ l0) (h0 : l0 ≤ (1 - a) * (1 + a - 2 * k * a) / G)
    (h1 : l1 ≤ ((1 - a) * (1 + a - 2 * k * a) + 2 * k * a) / G) (d24 : (1 - a + d) / (1 - a) ≤ 1.6)
    (H : (1.25 * max (0.43 + 0.36 * d - k * (1 - a) - ξ * (1 - a - d)) 0
              < M * (G / (a * q) - ξ - 0) + ξ * l0 * q + Et * r7T a d q
            ∧ k + ξ + 1.25 * max (0.43 + 0.36 * d - k * (1 - a) - ξ * (1 - a - d)) 0
              < f * q ^ (-(d / a)) + ξ * l1 * q)
        ∨ (max (0.43 + 0.36 * d - k * (1 - a) - ξ * (1 - a - d)) 0
              < M * (G / (a * q) - ξ - 0) + ξ * l0 * q + Et * r7T a d q
            ∧ k + ξ + (1 - a + d) / (1 - a) * max (0.43 + 0.36 * d - k * (1 - a) - ξ * (1 - a - d)) 0
              < f * q ^ (-(d / a)) + ξ * l1 * q)) :
    0 < r7E k a d q S M G r w g τ ξ 0 := by
  have red := r7_red0 (ξ := ξ) (k := k) h f0 fB
  obtain ⟨_, _, _, T0, _, _⟩ := h.tau
  have q0 := h.q0
  have n0 : 0 < 1 - a := by linarith [h.a1]
  have p1 : 1 ≤ (1 - a + d) / (1 - a) := by rw [le_div_iff₀ n0]; linarith [h.d0]
  have P : 0 ≤ ξ * l0 * q := mul_nonneg (mul_nonneg ξ0 l00) q0.le
  have fin := r7_fin h.w0 h.w1 p1 d24 R0 P (mul_nonneg E0 T0) H
  refine lt_of_lt_of_le fin (le_trans ?_ red)
  have eL : ((1 - a) * (1 + a - 2 * k * a) + 2 * k * a * w) / G
      = (1 - w) * ((1 - a) * (1 + a - 2 * k * a) / G) + w * (((1 - a) * (1 + a - 2 * k * a) + 2 * k * a) / G) := by ring
  rw [eL]
  obtain ⟨L0, hL0⟩ : ∃ L0, L0 = (1 - a) * (1 + a - 2 * k * a) / G := ⟨_, rfl⟩
  obtain ⟨L1, hL1⟩ : ∃ L1, L1 = ((1 - a) * (1 + a - 2 * k * a) + 2 * k * a) / G := ⟨_, rfl⟩
  rw [← hL0, ← hL1]
  rw [← hL0] at h0
  rw [← hL1] at h1
  have w1 : 0 ≤ 1 - w := by linarith [h.w1]
  have m0 := mul_le_mul_of_nonneg_left h0 (mul_nonneg (mul_nonneg ξ0 q0.le) w1)
  have m1 := mul_le_mul_of_nonneg_left h1 (mul_nonneg (mul_nonneg ξ0 q0.le) h.w0)
  have P0 : 0 ≤ (1 - w) ^ ((1 - a + d) / (1 - a)) := rpow_nonneg w1 _
  have P1 : (1 - w) ^ ((1 - a + d) / (1 - a)) ≤ 1 :=
    rpow_le_one w1 (by linarith [h.w0]) (by linarith)
  have u1 := mul_le_mul_of_nonneg_right EE (mul_nonneg T0 P0)
  have u2 := mul_le_mul_of_nonneg_left P1 (mul_nonneg (sub_nonneg.2 fB) T0)
  linarith only [m0, m1, u1, u2]

/-- `η = 0`, test (5) in place of the second test -/
lemma r7_pos5 {a d q S M G r w g τ ξ k f l0 Δ Et : ℝ} (h : r7F a d q S M G r w g τ) (ξ0 : 0 ≤ ξ)
    (R0 : 0 ≤ M * (G / (a * q) - ξ - 0))
    (f0 : 0 ≤ f) (fB : f ≤ r7b0 a d r) (EE : Et ≤ r7b0 a d r - f * (d / a))
    (h0 : l0 ≤ (1 - a) * (1 + a - 2 * k * a) / G) (eΔ : Δ = 2 * k * a / G)
    (Z : 0.43 + 0.36 * d - k * (1 - a) - ξ * (1 - a - d)
        < M * (G / (a * q) - ξ - 0) + ξ * l0 * q + Et * r7T a d q)
    (T5 : k + ξ ≤ f * (q ^ (-(d / a)) - (1 - d / a) * (exp (0.24 * d) * (q / 0.48) ^ (d / (1 - a)))) + ξ * Δ * q)
    (za : d / a ≤ 1) :
    0 < r7E k a d q S M G r w g τ ξ 0 := by
  have red := r7_red0 (ξ := ξ) (k := k) h f0 fB
  obtain ⟨_, _, _, T0, _, _⟩ := h.tau
  have q0 := h.q0
  have n0 : 0 < 1 - a := by linarith [h.a1]
  have p1 : 1 ≤ (1 - a + d) / (1 - a) := by rw [le_div_iff₀ n0]; linarith [h.d0]
  have w1 : 0 ≤ 1 - w := by linarith [h.w1]
  have tan := one_add_mul_self_le_rpow_one_add (s := -w) (p := (1 - a + d) / (1 - a)) (by linarith [h.w1]) p1
  rw [show 1 + -w = 1 - w by ring] at tan
  have pT : (1 - a + d) / (1 - a) * r7T a d q = exp (0.24 * d) * (q / 0.48) ^ (d / (1 - a)) := by
    unfold r7T
    have := n0.ne'
    have : 1 - a + d ≠ 0 := by linarith [h.d0]
    field_simp
  have eL : ((1 - a) * (1 + a - 2 * k * a) + 2 * k * a * w) / G
      = (1 - a) * (1 + a - 2 * k * a) / G + Δ * w := by rw [eΔ]; ring
  rw [eL] at red
  have m0 := mul_le_mul_of_nonneg_left h0 (mul_nonneg ξ0 q0.le)
  have m1 := mul_le_mul_of_nonneg_left tan (mul_nonneg (mul_nonneg f0 (sub_nonneg.2 za)) T0)
  have m2 := mul_le_mul_of_nonneg_right EE T0
  have m3 := mul_nonneg (sub_nonneg.2 T5) h.w0
  have e : f * (1 - d / a) * r7T a d q * (1 + (1 - a + d) / (1 - a) * -w)
      = f * (1 - d / a) * r7T a d q - f * (1 - d / a) * ((1 - a + d) / (1 - a) * r7T a d q) * w := by ring
  rw [e, pT] at m1
  linarith only [red, m0, m1, m2, m3, Z]

/-- `η = 1`, tests (4) -/
lemma r7_pos1 {a d q S M G r w g τ ξ k b1 c ls l0 l1 P : ℝ} (h : r7F a d q S M G r w g τ) (ξ0 : 0 ≤ ξ)
    (z0 : 0 ≤ d / a) (M0 : 0 ≤ M) (r0 : 0 ≤ r)
    (R0 : 0 ≤ M * (G / (a * q) - ξ - r * (1 - d / a) * 1 * q ^ (-(d / a))))
    (BCM : 0 ≤ r7b1 a d r - r * (1 - d / a) * 1 * M)
    (b10 : 0 ≤ b1) (bB : b1 ≤ r7b1 a d r) (c0 : 0 ≤ c) (cC : c ≤ r * (1 - d / a) * 1 * q ^ (-(d / a)))
    (E1 : 1.03 ≤ (1 - d / a) * r7b1 a d r + (1 - d / a) * r * 1) (d24 : (1 - a + d) / (1 - a) ≤ 1.6)
    (P00 : 0 ≤ P) (k0 : 0 ≤ k) (k1 : k ≤ 0.5) (G0 : 0 < G)
    (Lw : ∀ w : ℝ, 0 ≤ w → w ≤ 1 →
      q * (P * (1 - w) + (ξ * l1 + c * ls) * w)
        ≤ (ξ + c * w) * (q * (((1 - a) * (1 + a - 2 * k * a) + 2 * k * a * w) / G)))
    (H : (1.25 * max (0.43 + 0.36 * d - k * (1 - a) - ξ * (1 - a - d)) 0
              < M * (G / (a * q) - ξ - r * (1 - d / a) * 1 * q ^ (-(d / a))) + P * q + 1.03 * r7T a d q
            ∧ k + ξ + 1.25 * max (0.43 + 0.36 * d - k * (1 - a) - ξ * (1 - a - d)) 0
              < b1 * q ^ (-(d / a)) + (ξ * l1 + c * ls) * q)
        ∨ (max (0.43 + 0.36 * d - k * (1 - a) - ξ * (1 - a - d)) 0
              < M * (G / (a * q) - ξ - r * (1 - d / a) * 1 * q ^ (-(d / a))) + P * q + 1.03 * r7T a d q
            ∧ k + ξ + (1 - a + d) / (1 - a) * max (0.43 + 0.36 * d - k * (1 - a) - ξ * (1 - a - d)) 0
              < b1 * q ^ (-(d / a)) + (ξ * l1 + c * ls) * q)) :
    0 < r7E k a d q S M G r w g τ ξ 1 := by
  obtain ⟨T, χU, Uχ, T0, χ1, _⟩ := h.tau
  have q0 := h.q0
  have a0 : 0 < a := by linarith [h.a0]
  have n0 : 0 < 1 - a := by linarith [h.a1]
  have za : d / a ≤ 1 := by rw [div_le_one a0]; linarith [h.dn, h.a0]
  have zz : 0 ≤ 1 - d / a := by linarith
  have p1 : 1 ≤ (1 - a + d) / (1 - a) := by rw [le_div_iff₀ n0]; linarith [h.d0]
  have w1 : 0 ≤ 1 - w := by linarith [h.w1]
  have P0 : 0 ≤ (1 - w) ^ ((1 - a + d) / (1 - a)) := rpow_nonneg w1 _
  have C0 : 0 ≤ r * (1 - d / a) * 1 := mul_nonneg (mul_nonneg r0 zz) zero_le_one
  have qL0 : 0 ≤ q * (((1 - a) * (1 + a - 2 * k * a) + 2 * k * a * w) / G) := by
    have v : 0 ≤ 1 + a - 2 * k * a := by
      have := mul_le_mul_of_nonneg_right k1 a0.le
      linarith
    have ka : 0 ≤ 2 * k * a * w := mul_nonneg (mul_nonneg (by linarith) a0.le) h.w0
    exact mul_nonneg q0.le (div_nonneg (add_nonneg (mul_nonneg n0.le v) ka) G0.le)
  have le2 : r * (1 - d / a) * 1 * M * (q ^ (-(d / a)) * w + (1 - d / a) * (r7T a d q * (1 - w) ^ ((1 - a + d) / (1 - a))))
      ≤ r * (1 - d / a) * 1 * M * q ^ (-(d / a)) := mul_le_mul_of_nonneg_left Uχ (mul_nonneg C0 M0)
  have low := r7_low (ξ := ξ) (η := 1) (k := k)
    (τ' := q ^ (-(d / a)) * w + (1 - d / a) * (r7T a d q * (1 - w) ^ ((1 - a + d) / (1 - a))))
    h M0 zero_le_one BCM r0 zz qL0 χU le2
  have eb : r * (1 / a - a * (1 - d / a) ^ 2 - (1 - d / a) * (0.39 + 1 * a)) = r7b1 a d r := rfl
  rw [eb] at low
  have fin := r7_fin h.w0 h.w1 p1 d24 R0 (mul_nonneg P00 q0.le) (mul_nonneg (by norm_num : (0:ℝ) ≤ 1.03) T0) H
  refine lt_of_lt_of_le fin (le_trans ?_ low)
  have L := Lw w h.w0 h.w1
  obtain ⟨qL, hqL⟩ : ∃ qL, qL = q * (((1 - a) * (1 + a - 2 * k * a) + 2 * k * a * w) / G) := ⟨_, rfl⟩
  rw [← hqL] at L qL0 ⊢
  obtain ⟨U, hU⟩ : ∃ U, U = r7T a d q * (1 - w) ^ ((1 - a + d) / (1 - a)) := ⟨_, rfl⟩
  rw [← hU]
  have U0 : 0 ≤ U := hU ▸ mul_nonneg T0 P0
  have u1 : 1.03 * U ≤ ((1 - d / a) * r7b1 a d r + (1 - d / a) * r * 1) * U := mul_le_mul_of_nonneg_right E1 U0
  have u2 : b1 * (q ^ (-(d / a)) * w) ≤ r7b1 a d r * (q ^ (-(d / a)) * w) :=
    mul_le_mul_of_nonneg_right bB (mul_nonneg (by linarith) h.w0)
  have u3 := mul_le_mul_of_nonneg_right cC (mul_nonneg qL0 h.w0)
  have u4 := mul_nonneg (mul_nonneg C0 qL0) (mul_nonneg zz U0)
  have eU : 1.03 * r7T a d q * (1 - w) ^ ((1 - a + d) / (1 - a)) = 1.03 * U := by rw [hU]; ring
  rw [eU]
  linarith only [L, u1, u2, u3, u4]

end
end Smol1
