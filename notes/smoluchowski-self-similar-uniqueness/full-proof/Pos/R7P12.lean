import Pos.R7P11
/-! R7, paper sections 4-6: the two ranges I (`k = .20`) and II (`k = .35`). -/
open Real Set
namespace Smol1
noncomputable section

/-- one point of the smaller-gap region, with its `M` -/
structure r7P2 (k a d q S M G r w g τ : ℝ) : Prop where
  h : r7F a d q S M G r w g τ
  z0 : 2 / 11 ≤ d / a
  z1 : d / a ≤ 0.4
  az : a * (2 - d / a) ≤ 1
  hM : M = d + S - (d * exp (k * a / (1 - a ^ 2) * (S - d)) + S / exp (k * a / (1 - a ^ 2) * (S - d)))

lemma r7P2.basic {k a d q S M G r w g τ : ℝ} (P : r7P2 k a d q S M G r w g τ) :
    0 < a ∧ 0 < 1 - a ∧ 0 < q ∧ 0 < G ∧ 0.1 ≤ d ∧ d = d / a * a ∧ d ≤ 0.24 ∧ 0.4 ≤ 1 - a
      ∧ (1 - a + d) / (1 - a) ≤ 1.6 ∧ r7Sm a d r ∧ 0 ≤ r ∧ d / a ≤ 1 := by
  have h := P.h
  have a0 : 0 < a := by linarith [h.a0]
  have n0 : 0 < 1 - a := by linarith [h.a1]
  have e : d = d / a * a := (div_mul_cancel₀ _ a0.ne').symm
  have d6 : d ≤ 0.4 * a := by have := P.z1; rwa [div_le_iff₀ a0] at this
  have d24 : d ≤ 0.24 := by linarith [h.a1]
  have z0 : 0 ≤ d / a := by linarith [P.z0]
  have rr : 1 - 0.6 * (d / a) * (0.275 * (d / a) - 0.01) ≤ r := by
    refine le_trans ?_ h.rlo
    have d7 : d ≤ 0.6 * (d / a) := by
      have := mul_le_mul_of_nonneg_left h.a1 z0
      rwa [← e, mul_comm] at this
    have := mul_le_mul_of_nonneg_right d7 (show 0 ≤ 0.275 * (d / a) - 0.01 by linarith [P.z0])
    linarith
  have sm : r7Sm a d r := ⟨h.a0, h.a1, P.az, P.z0, P.z1, rr⟩
  refine ⟨a0, n0, h.q0, by linarith [h.G0], h.d0, e, d24, by linarith [h.a1], ?_, sm,
    by linarith [sm.r97], by linarith [P.z1]⟩
  rw [div_le_iff₀ n0]; linarith [h.a1]

/-- the remainder, `η = 0` -/
lemma r7P2.R0 {k a d q S M G r w g τ ρ0 ξ qm φ : ℝ} (P : r7P2 k a d q S M G r w g τ) (r00 : 0 < ρ0)
    (r0 : ρ0 ≤ k * a / (1 - a ^ 2)) (r1 : k * a / (1 - a ^ 2) ≤ 0.33) (ξ0 : 0 ≤ ξ) (qq : q ≤ qm) (φ0 : 0 ≤ φ)
    (hφ : φ ≤ ρ0 * (1 - ρ0 * (0.24 + 0.79 * qm) / 2) * (1.473 - ξ * qm - 0))
    (pos : 0 ≤ 1 - ρ0 * (0.24 + 0.79 * qm) / 2) (pos' : 0 ≤ 1.473 - ξ * qm - 0) :
    0 ≤ M * (G / (a * q) - ξ - 0) ∧ 0 ≤ M
      ∧ (0.79 * q ≤ d → φ * (d - 0.79 * q) ^ 2 / q ≤ M * (G / (a * q) - ξ - 0)) := by
  obtain ⟨_, _, q0, _, _, _, d24, _, _, _, _, _⟩ := P.basic
  have k := r7_R2 (C := 0) (χ := 0) (Cq := 0) (φ := φ) P.h d24 r00 r0 r1 P.hM ξ0 qq (by simp) φ0 hφ pos pos'
  rw [mul_zero] at k
  exact ⟨k.2.1, k.2.2.1, r7_pp P.h.S1 q0 φ0 k.1⟩

/-- the remainder, `η = 1`, and `B - C M ≥ 0` -/
lemma r7P2.R1 {k a d q S M G r w g τ ρ0 ξ qm Cq φ : ℝ} (P : r7P2 k a d q S M G r w g τ) (r00 : 0 < ρ0)
    (r0 : ρ0 ≤ k * a / (1 - a ^ 2)) (r1 : k * a / (1 - a ^ 2) ≤ 0.33) (ξ0 : 0 ≤ ξ) (qq : q ≤ qm) (φ0 : 0 ≤ φ)
    (hC : 1.008 * ((1 - d / a) * q ^ (1 - d / a)) ≤ Cq)
    (hφ : φ ≤ ρ0 * (1 - ρ0 * (0.24 + 0.79 * qm) / 2) * (1.473 - ξ * qm - Cq))
    (pos : 0 ≤ 1 - ρ0 * (0.24 + 0.79 * qm) / 2) (pos' : 0 ≤ 1.473 - ξ * qm - Cq) :
    0 ≤ M * (G / (a * q) - ξ - r * (1 - d / a) * 1 * q ^ (-(d / a))) ∧ 0 ≤ M
      ∧ (0.79 * q ≤ d → φ * (d - 0.79 * q) ^ 2 / q ≤ M * (G / (a * q) - ξ - r * (1 - d / a) * 1 * q ^ (-(d / a))))
      ∧ 0 ≤ r7b1 a d r - r * (1 - d / a) * 1 * M := by
  obtain ⟨_, _, q0, _, d1, _, d24, _, _, sm, r0', za⟩ := P.basic
  have zz : 0 ≤ 1 - d / a := by linarith
  have Cq' : r * (1 - d / a) * 1 * q ^ (-(d / a)) * q ≤ Cq := by
    have e : q ^ (-(d / a)) * q = q ^ (1 - d / a) := by
      conv_lhs => arg 2; rw [← rpow_one q]
      rw [← rpow_add q0]; congr 1; ring
    have e2 : r * (1 - d / a) * 1 * q ^ (-(d / a)) * q = r * ((1 - d / a) * q ^ (1 - d / a)) := by rw [← e]; ring
    rw [e2]
    exact (mul_le_mul_of_nonneg_right P.h.r1 (mul_nonneg zz (rpow_nonneg q0.le _))).trans hC
  have k := r7_R2 (C := r * (1 - d / a) * 1) (χ := q ^ (-(d / a))) (Cq := Cq) (φ := φ) P.h d24 r00 r0 r1 P.hM ξ0 qq
    Cq' φ0 hφ pos pos'
  refine ⟨k.2.1, k.2.2.1, r7_pp P.h.S1 q0 φ0 k.1, ?_⟩
  have b := sm.B1I
  have dS : (d - S) ^ 2 ≤ 0.38 ^ 2 := by
    have := P.h.S1; have := P.h.q1; have := P.h.S0
    exact sq_le_sq' (by linarith) (by linarith)
  have m2 : M ≤ 0.05 := k.2.2.2.trans (by linarith only [dS])
  have c2 : r * (1 - d / a) * 1 ≤ 0.9 := by
    have := mul_le_mul P.h.r1 (show 1 - d / a ≤ 0.82 by linarith [P.z0]) zz (by norm_num : (0:ℝ) ≤ 1.008)
    linarith
  have := mul_le_mul c2 m2 k.2.2.1 (by norm_num)
  linarith

/-- `C q^{1-z} ≤ .54` everywhere -/
lemma r7_Cq48 {q z : ℝ} (q0 : 0 < q) (q1 : q ≤ 0.48) (z0 : 2 / 11 ≤ z) (z1 : z ≤ 0.4) :
    1.008 * ((1 - z) * q ^ (1 - z)) ≤ 0.6 := by
  have h1 : q ^ (1 - z) ≤ q ^ (0.6:ℝ) := rpow_le_rpow_of_exponent_ge q0 (by linarith) (by linarith)
  have h2 : q ^ (0.6:ℝ) ≤ (0.48:ℝ) ^ (0.6:ℝ) := rpow_le_rpow q0.le q1 (by norm_num)
  have h3 : (0.48:ℝ) ^ (0.6:ℝ) ≤ 0.65 := by
    refine le_of_pow_le_pow_left₀ (n := 5) (by norm_num) (by norm_num) ?_
    rw [← rpow_natCast ((0.48:ℝ) ^ (0.6:ℝ)), ← rpow_mul (by norm_num),
      show (0.6:ℝ) * ((5:ℕ):ℝ) = ((3:ℕ):ℝ) by norm_num, rpow_natCast]
    norm_num
  have := mul_le_mul (show 1 - z ≤ 0.82 by linarith) (h1.trans (h2.trans h3)) (rpow_nonneg q0.le _) (by norm_num)
  linarith

lemma r7_Cq16' {q z : ℝ} (q0 : 0 < q) (q1 : q ≤ 0.16) (z1 : z ≤ 0.4) : 1.008 * ((1 - z) * q ^ (1 - z)) ≤ 0.208 := by
  have := r7_Cq16 (s := 1 - z) q0 q1 (by linarith)
  linarith

/-- the `.97`-lines: `c ≤ C q^{-z}` -/
lemma r7_cC {a d r q z1 V c : ℝ} (sm : r7Sm a d r) (q0 : 0 < q) (q1 : q ≤ 0.48) (zz : d / a ≤ z1) (z11 : z1 < 1)
    (V0 : 0 ≤ V) (hV : V ≤ (1 - z1) * (0.48:ℝ) ^ (-z1)) (hc : c ≤ 0.976 * V) :
    c ≤ r * (1 - d / a) * 1 * q ^ (-(d / a)) := by
  have z0 : 0 ≤ d / a := by linarith [sm.z0]
  have k := r7_Cq q0 q1 z0 zz z11 V0 hV
  have := mul_le_mul sm.r97 k V0 (by linarith [sm.r97])
  refine hc.trans (this.trans (le_of_eq (by ring)))

/-! ## `Y` and the two comparisons at `ξ = .89` -/
/-- (second test) `K + 1.25 Y < F` -/
lemma r7_M89 {Y F K L : ℝ} (hY : K + 1.25 * Y < L) (hK : K < L) (hF : L ≤ F) : K + 1.25 * max Y 0 < F := by
  rcases le_total 0 Y with c | c
  · rw [max_eq_left c]; linarith
  · rw [max_eq_right c]; linarith

lemma r7_Mp {K p P Y Y1 F : ℝ} (p0 : 0 ≤ p) (pP : p ≤ P) (Y1' : max Y 0 ≤ Y1) (h : K + P * Y1 < F) :
    K + p * max Y 0 < F := by
  have := mul_le_mul pP Y1' (le_max_right _ _) (p0.trans pP)
  linarith

end
end Smol1
