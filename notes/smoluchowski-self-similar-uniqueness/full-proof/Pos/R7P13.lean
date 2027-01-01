import Pos.R7P12
/-! R7, paper sections 4-6: the eight cases (range, `ξ`, `η`) and the sign for `z ≤ .40`. -/
open Real Set
namespace Smol1
noncomputable section

lemma r7_LwA {ξ c w L0 Δ l0 l1 P q : ℝ} (q0 : 0 ≤ q) (ξ0 : 0 ≤ ξ) (c0 : 0 ≤ c) (w0 : 0 ≤ w) (w1 : w ≤ 1)
    (h0 : l0 ≤ L0) (h1 : l1 ≤ L0 + Δ) (Δ0 : 0 ≤ Δ) (hP : P ≤ ξ * l0) :
    q * (P * (1 - w) + (ξ * l1 + c * l0) * w) ≤ (ξ + c * w) * (q * (L0 + Δ * w)) := by
  have key : P * (1 - w) + (ξ * l1 + c * l0) * w ≤ (ξ + c * w) * (L0 + Δ * w) := by
    have a1 := mul_le_mul_of_nonneg_right (hP.trans (mul_le_mul_of_nonneg_left h0 ξ0)) (sub_nonneg.2 w1)
    have a2 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h1 ξ0) w0
    have a3 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h0 c0) w0
    have a4 := mul_nonneg (mul_nonneg c0 Δ0) (sq_nonneg w)
    linarith only [a1, a2, a3, a4]
  have := mul_le_mul_of_nonneg_left key q0
  linarith only [this]

lemma r7_LwB {ξ c w L0 Δ l0 l1 dm P q : ℝ} (q0 : 0 ≤ q) (ξ0 : 0 ≤ ξ) (c0 : 0 ≤ c) (w0 : 0 ≤ w) (w1 : w ≤ 1)
    (h0 : l0 ≤ L0) (h1 : l1 ≤ L0 + Δ) (Δ0 : 0 ≤ Δ) (Δ1 : Δ ≤ dm) (hP : P ≤ ξ * l0 - c * dm) :
    q * (P * (1 - w) + (ξ * l1 + c * l1) * w) ≤ (ξ + c * w) * (q * (L0 + Δ * w)) := by
  have key : P * (1 - w) + (ξ * l1 + c * l1) * w ≤ (ξ + c * w) * (L0 + Δ * w) := by
    have dd : c * Δ * w ≤ c * dm :=
      (mul_le_mul_of_nonneg_left w1 (mul_nonneg c0 Δ0)).trans (by rw [mul_one]; exact mul_le_mul_of_nonneg_left Δ1 c0)
    have a0 : P ≤ ξ * L0 - c * Δ * w := by
      have := mul_le_mul_of_nonneg_left h0 ξ0; linarith only [this, dd, hP]
    have a1 := mul_le_mul_of_nonneg_right a0 (sub_nonneg.2 w1)
    have a2 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h1 (add_nonneg ξ0 c0)) w0
    have e : (ξ + c * w) * (L0 + Δ * w) = (ξ * L0 - c * Δ * w) * (1 - w) + (ξ + c) * (L0 + Δ) * w := by ring
    linarith only [a1, a2, e]
  have := mul_le_mul_of_nonneg_left key q0
  linarith only [this]

/-- the data of range I -/
lemma r7P2.I {a d q S M G r w g τ : ℝ} (P : r7P2 0.2 a d q S M G r w g τ) (z : d / a ≤ 0.25) :
    d ≤ 1 / 7 ∧ 3 / 7 ≤ 1 - a ∧ 1 - a ≤ 0.45
      ∧ 0.157 ≤ 0.2 * a / (1 - a ^ 2) ∧ 0.2 * a / (1 - a ^ 2) ≤ 0.33
      ∧ 0.61 ≤ (1 - a) * (1 + a - 2 * 0.2 * a) / G
      ∧ 0.89 ≤ (1 - a) * (1 + a - 2 * 0.2 * a) / G + 2 * 0.2 * a / G
      ∧ 0.24 ≤ 2 * 0.2 * a / G ∧ 2 * 0.2 * a / G ≤ 0.26 := by
  obtain ⟨a0, n0, q0, G0, d1, ed, _, _, _, _, _, _⟩ := P.basic
  have lo := P.h.a0
  have az := P.az
  have a7 : a ≤ 4 / 7 := by
    have := mul_le_mul_of_nonneg_left (show 1.75 ≤ 2 - d / a by linarith) a0.le
    linarith
  have d7 : d ≤ 1 / 7 := by
    have := mul_le_mul z a7 a0.le (by norm_num : (0:ℝ) ≤ 0.25)
    rw [← ed] at this; linarith
  have s0 : 0 < 1 - a ^ 2 := by nlinarith only [lo, a7]
  have G1 := P.h.G1
  have G2 := P.h.G0
  have N0 : 0.61 * 0.891 ≤ (1 - a) * (1 + a - 2 * 0.2 * a) := by
    nlinarith only [lo, a7, mul_nonneg (sub_nonneg.2 lo) (sub_nonneg.2 a7)]
  have N1 : 0.89 * 0.891 ≤ (1 - a) * (1 + a - 2 * 0.2 * a) + 2 * 0.2 * a := by
    nlinarith only [lo, a7, mul_nonneg (sub_nonneg.2 lo) (sub_nonneg.2 a7)]
  refine ⟨d7, by linarith, by linarith, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [le_div_iff₀ s0]; nlinarith only [lo, a7]
  · rw [div_le_iff₀ s0]; nlinarith only [lo, a7]
  · rw [le_div_iff₀ G0]; linarith only [N0, G1]
  · rw [← add_div, le_div_iff₀ G0]; linarith only [N1, G1]
  · rw [le_div_iff₀ G0]; linarith only [lo, G1]
  · rw [div_le_iff₀ G0]; linarith only [a7, G2]

/-- the data of range II -/
lemma r7P2.II {a d q S M G r w g τ : ℝ} (P : r7P2 0.35 a d q S M G r w g τ) (z : 0.25 ≤ d / a) :
    0.1375 ≤ d ∧ 0.4 ≤ 1 - a ∧ 1 - a ≤ 0.45
      ∧ 0.275 ≤ 0.35 * a / (1 - a ^ 2) ∧ 0.35 * a / (1 - a ^ 2) ≤ 0.33
      ∧ 0.52 ≤ (1 - a) * (1 + a - 2 * 0.35 * a) / G
      ∧ 0.99 ≤ (1 - a) * (1 + a - 2 * 0.35 * a) / G + 2 * 0.35 * a / G
      ∧ 0.42 ≤ 2 * 0.35 * a / G ∧ 2 * 0.35 * a / G ≤ 0.476 := by
  obtain ⟨a0, n0, q0, G0, _, ed, _, _, _, _, _, _⟩ := P.basic
  have lo := P.h.a0
  have hi := P.h.a1
  have d7 : 0.1375 ≤ d := by
    have := mul_le_mul z lo (by norm_num : (0:ℝ) ≤ 0.55) (z.trans' (by norm_num))
    rw [← ed] at this; linarith
  have s0 : 0 < 1 - a ^ 2 := by nlinarith only [lo, hi]
  have G1 := P.h.G1
  have G2 := P.h.G0
  have N0 : 0.52 * 0.891 ≤ (1 - a) * (1 + a - 2 * 0.35 * a) := by
    nlinarith only [lo, hi, mul_nonneg (sub_nonneg.2 lo) (sub_nonneg.2 hi)]
  have N1 : 0.99 * 0.891 ≤ (1 - a) * (1 + a - 2 * 0.35 * a) + 2 * 0.35 * a := by
    nlinarith only [lo, hi, mul_nonneg (sub_nonneg.2 lo) (sub_nonneg.2 hi)]
  refine ⟨d7, by linarith, by linarith, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [le_div_iff₀ s0]; nlinarith only [lo, hi]
  · rw [div_le_iff₀ s0]; nlinarith only [lo, hi]
  · rw [le_div_iff₀ G0]; linarith only [N0, G1]
  · rw [← add_div, le_div_iff₀ G0]; linarith only [N1, G1]
  · rw [le_div_iff₀ G0]; linarith only [lo, G1]
  · rw [div_le_iff₀ G0]; linarith only [hi, G2]

lemma r7_qL (a k w G : ℝ) : ((1 - a) * (1 + a - 2 * k * a) + 2 * k * a * w) / G
    = (1 - a) * (1 + a - 2 * k * a) / G + 2 * k * a / G * w := by ring

/-! ## range I -/
theorem r7_I20_0 {a d q S M G r w g τ : ℝ} (P : r7P2 0.2 a d q S M G r w g τ) (z : d / a ≤ 0.25) :
    0 < r7E 0.2 a d q S M G r w g τ 0.2 0 := by
  obtain ⟨a0, n0, q0, G0, d1, ed, d24, n4, p6, sm, r0, za⟩ := P.basic
  obtain ⟨d7, n3, n45, ρ0, ρ1, l0, l1, Δ0, Δ1⟩ := P.I z
  have z0 := P.z0
  have q1 := P.h.q1
  obtain ⟨_, _, _, T0, _, _⟩ := P.h.tau
  have eT : r7T a d q = r7Tn d (1 - a) q := rfl
  have dp : 0 < d := by linarith
  have Y1 : 0.43 + 0.36 * d - 0.2 * (1 - a) - 0.2 * (1 - a - d) ≤ 0.339 := by linarith
  have Y2 := le_max_left (0.43 + 0.36 * d - 0.2 * (1 - a) - 0.2 * (1 - a - d)) 0
  have Y3 : max (0.43 + 0.36 * d - 0.2 * (1 - a) - 0.2 * (1 - a - d)) 0 ≤ 0.339 := max_le Y1 (by norm_num)
  have high : 0.16 ≤ q → 0.519 ≤ r7T a d q := fun c => by rw [eT]; exact r7_TI (by linarith) d7 n3 c q1
  have low : q ≤ 0.16 → ∀ R : ℝ, 0 ≤ R → (0.79 * q ≤ d → 0.17 * (d - 0.79 * q) ^ 2 / q ≤ R) →
      max (0.43 + 0.36 * d - 0.2 * (1 - a) - 0.2 * (1 - a - d)) 0 < R + 0.2 * 0.61 * q + 0.93 * r7T a d q := by
    intro _ R R0 hR
    rw [eT]
    exact r7_Zrow (P0 := 0.122) (E0 := 0.93) (U := 0.15) (V := 0.14) (D := 0.359) dp (by norm_num) n3 q0 q1 R0 hR
      (by norm_num) le_rfl (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by linarith) (r7_row1 d1 d7)
  have Rq : ∀ φ qm : ℝ, q ≤ qm → 0 ≤ φ → φ ≤ 0.157 * (1 - 0.157 * (0.24 + 0.79 * qm) / 2) * (1.473 - 0.2 * qm - 0) →
      0 ≤ 1 - 0.157 * (0.24 + 0.79 * qm) / 2 → 0 ≤ 1.473 - 0.2 * qm - 0 →
      0 ≤ M * (G / (a * q) - 0.2 - 0) ∧ 0 ≤ M
        ∧ (0.79 * q ≤ d → φ * (d - 0.79 * q) ^ 2 / q ≤ M * (G / (a * q) - 0.2 - 0)) :=
    fun φ qm a1 a2 a3 a4 a5 => P.R0 (by norm_num) ρ0 ρ1 (by norm_num) a1 a2 a3 a4 a5
  have B0b := sm.B0b
  have B0c := sm.B0c
  have B0a := sm.B0a
  rcases lt_or_ge q 0.25 with c | c
  · rcases le_or_gt q 0.16 with c1 | c1
    · obtain ⟨R0, _, hR⟩ := Rq 0.17 0.16 c1 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have T5 := r7_test5I (d := d) (n := 1 - a) (Δ := 2 * 0.2 * a / G) (f := 0.56) q0 c z0 z d1 n0 n45 Δ0
        (Or.inl ⟨c1, rfl⟩)
      exact r7_pos5 (f := 0.56) (l0 := 0.61) (Δ := 2 * 0.2 * a / G) (Et := 0.93) P.h (by norm_num) R0 (by norm_num)
        (by linarith) (by linarith) l0 rfl (lt_of_le_of_lt Y2 (low c1 _ R0 hR)) (by linarith only [T5]) za
    · obtain ⟨R0, _, _⟩ := Rq 0 0.48 q1 le_rfl (by norm_num) (by norm_num) (by norm_num)
      have T5 := r7_test5I (d := d) (n := 1 - a) (Δ := 2 * 0.2 * a / G) (f := 0.75) q0 c z0 z d1 n0 n45 Δ0
        (Or.inr ⟨c1, rfl⟩)
      have T := high c1.le
      exact r7_pos5 (f := 0.75) (l0 := 0.61) (Δ := 2 * 0.2 * a / G) (Et := 0.77) P.h (by norm_num) R0 (by norm_num)
        (by linarith) (by linarith) l0 rfl (by linarith) (by linarith only [T5]) za
  · obtain ⟨R0, _, _⟩ := Rq 0 0.48 q1 le_rfl (by norm_num) (by norm_num) (by norm_num)
    have T := high (by linarith)
    have χ : 1.11 ≤ q ^ (-(d / a)) :=
      r7_M93 (z0 := 2 / 11) q0 q1 (by norm_num) z0 (by norm_num) 2 11 (by norm_num) (by norm_num) (by norm_num)
    exact r7_pos0 (f := 0.93) (l0 := 0.61) (l1 := 0.89) (Et := 0.77) P.h (by norm_num) (by linarith) R0 (by norm_num)
      (by linarith) (by norm_num) (by linarith) (by norm_num) l0 (by rw [add_div]; exact l1) p6
      (Or.inr ⟨by linarith, r7_Mp (P := 4 / 3) (Y1 := 0.339) (div_nonneg (by linarith) n0.le)
        (by rw [div_le_iff₀ n0]; linarith) Y3 (by linarith)⟩)

theorem r7_I89_0 {a d q S M G r w g τ : ℝ} (P : r7P2 0.2 a d q S M G r w g τ) (z : d / a ≤ 0.25) :
    0 < r7E 0.2 a d q S M G r w g τ 0.89 0 := by
  obtain ⟨a0, n0, q0, G0, d1, ed, d24, n4, p6, sm, r0, za⟩ := P.basic
  obtain ⟨d7, n3, n45, ρ0, ρ1, l0, l1, Δ0, Δ1⟩ := P.I z
  have z0 := P.z0
  have q1 := P.h.q1
  obtain ⟨_, _, _, T0, _, _⟩ := P.h.tau
  have eT : r7T a d q = r7Tn d (1 - a) q := rfl
  have dp : 0 < d := by linarith
  have Y1 : 0.43 + 0.36 * d - 0.2 * (1 - a) - 0.89 * (1 - a - d) ≤ 0.1415 := by linarith
  have Y3 : max (0.43 + 0.36 * d - 0.2 * (1 - a) - 0.89 * (1 - a - d)) 0 ≤ 0.1415 := max_le Y1 (by norm_num)
  have B0a := sm.B0a
  have eY : 0.43 + 0.36 * d - 0.2 * (1 - a) - 0.89 * (1 - a - d) = 0.43 + 1.25 * a * (d / a) - 1.09 * (1 - a) := by
    have : 1.25 * a * (d / a) = 1.25 * d := by rw [mul_assoc, mul_comm a, ← ed]
    linarith
  have M89 : 0.2 + 0.89 + 1.25 * max (0.43 + 0.36 * d - 0.2 * (1 - a) - 0.89 * (1 - a - d)) 0
      < 0.93 * q ^ (-(d / a)) + 0.89 * 0.89 * q := by
    refine r7_M89 (L := 1.177 + 0.12 * ((44 * (d / a) - 8) / 3)) ?_ (by linarith) ?_
    · rw [eY]; have := r7_KYI P.h.a1 P.az z0 z; linarith only [this]
    · refine (r7_FI0 z0 z).trans ((r7_Fle (by norm_num) (by norm_num) q0 (by linarith)).trans (le_of_eq ?_))
      norm_num
  have Z : 1.25 * max (0.43 + 0.36 * d - 0.2 * (1 - a) - 0.89 * (1 - a - d)) 0
        < M * (G / (a * q) - 0.89 - 0) + 0.89 * 0.61 * q + 0.77 * r7T a d q
      ∧ 0 ≤ M * (G / (a * q) - 0.89 - 0) := by
    rcases le_or_gt q 0.16 with c1 | c1
    · obtain ⟨R0, _, hR⟩ := P.R0 (ρ0 := 0.157) (ξ := 0.89) (qm := 0.16) (φ := 0.17) (by norm_num) ρ0 ρ1 (by norm_num) c1
        (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      refine ⟨?_, R0⟩
      rw [eT]
      exact r7_Zrow (P0 := 0.122) (E0 := 0.77) (U := 0.15) (V := 0.14) (D := 0.2) dp (by norm_num) n3 q0 q1 R0 hR
        (by norm_num) le_rfl (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num) (by linarith) (r7_row2 d1 d7)
    · obtain ⟨R0, _, _⟩ := P.R0 (ρ0 := 0.157) (ξ := 0.89) (qm := 0.48) (φ := 0) (by norm_num) ρ0 ρ1 (by norm_num) q1
        le_rfl (by norm_num) (by norm_num) (by norm_num)
      refine ⟨?_, R0⟩
      have T : 0.519 ≤ r7T a d q := by rw [eT]; exact r7_TI (by linarith) d7 n3 c1.le q1
      linarith
  exact r7_pos0 (f := 0.93) (l0 := 0.61) (l1 := 0.89) (Et := 0.77) P.h (by norm_num) (by linarith) Z.2 (by norm_num)
    (by linarith) (by norm_num) (by linarith) (by norm_num) l0 (by rw [add_div]; exact l1) p6 (Or.inl ⟨Z.1, M89⟩)

theorem r7_I20_1 {a d q S M G r w g τ : ℝ} (P : r7P2 0.2 a d q S M G r w g τ) (z : d / a ≤ 0.25) :
    0 < r7E 0.2 a d q S M G r w g τ 0.2 1 := by
  obtain ⟨a0, n0, q0, G0, d1, ed, d24, n4, p6, sm, r0, za⟩ := P.basic
  obtain ⟨d7, n3, n45, ρ0, ρ1, l0, l1, Δ0, Δ1⟩ := P.I z
  have z0 := P.z0
  have q1 := P.h.q1
  obtain ⟨_, _, _, T0, _, _⟩ := P.h.tau
  have eT : r7T a d q = r7Tn d (1 - a) q := rfl
  have dp : 0 < d := by linarith
  have Y1 : 0.43 + 0.36 * d - 0.2 * (1 - a) - 0.2 * (1 - a - d) ≤ 0.339 := by linarith
  have Y3 : max (0.43 + 0.36 * d - 0.2 * (1 - a) - 0.2 * (1 - a - d)) 0 ≤ 0.339 := max_le Y1 (by norm_num)
  have Z : max (0.43 + 0.36 * d - 0.2 * (1 - a) - 0.2 * (1 - a - d)) 0
        < M * (G / (a * q) - 0.2 - r * (1 - d / a) * 1 * q ^ (-(d / a))) + 0.122 * q + 1.03 * r7T a d q
      ∧ 0 ≤ M * (G / (a * q) - 0.2 - r * (1 - d / a) * 1 * q ^ (-(d / a))) ∧ 0 ≤ M
      ∧ 0 ≤ r7b1 a d r - r * (1 - d / a) * 1 * M := by
    rcases le_or_gt q 0.16 with c1 | c1
    · obtain ⟨R0, M0, hR, BCM⟩ := P.R1 (ρ0 := 0.157) (ξ := 0.2) (qm := 0.16) (Cq := 0.208) (φ := 0.17) (by norm_num) ρ0
        ρ1 (by norm_num) c1 (by norm_num) (r7_Cq16' q0 c1 P.z1) (by norm_num) (by norm_num) (by norm_num)
      refine ⟨?_, R0, M0, BCM⟩
      rw [eT]
      exact r7_Zrow (P0 := 0.122) (E0 := 0.93) (U := 0.15) (V := 0.14) (D := 0.359) dp (by norm_num) n3 q0 q1 R0 hR
        (by norm_num) (by norm_num) le_rfl (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num) (by linarith) (r7_row1 d1 d7)
    · obtain ⟨R0, M0, _, BCM⟩ := P.R1 (ρ0 := 0.157) (ξ := 0.2) (qm := 0.48) (Cq := 0.6) (φ := 0) (by norm_num) ρ0
        ρ1 (by norm_num) q1 le_rfl (r7_Cq48 q0 q1 z0 P.z1) (by norm_num) (by norm_num) (by norm_num)
      refine ⟨?_, R0, M0, BCM⟩
      have T : 0.519 ≤ r7T a d q := by rw [eT]; exact r7_TI (by linarith) d7 n3 c1.le q1
      linarith
  have cC : 0.87 ≤ r * (1 - d / a) * 1 * q ^ (-(d / a)) :=
    r7_cC (z1 := 0.25) (V := 0.9) sm q0 q1 z (by norm_num) (by norm_num)
      (by
        have := r7_rl (Q := 0.48) (V := 1.2) (z0 := 0.25) 1 4 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        linarith) (by norm_num)
  have Mt : 0.2 + 0.2 + (1 - a + d) / (1 - a) * max (0.43 + 0.36 * d - 0.2 * (1 - a) - 0.2 * (1 - a - d)) 0
      < 0.675 * q ^ (-(d / a)) + (0.2 * 0.89 + 0.87 * 0.61) * q := by
    refine r7_Mp (P := 4 / 3) (Y1 := 0.339) (div_nonneg (by linarith) n0.le) (by rw [div_le_iff₀ n0]; linarith) Y3 ?_
    have := r7_M20I q0 z0 z
    have e : ((0.2:ℝ) * 0.89 + 0.87 * 0.61) = 0.7087 := by norm_num
    rw [e]; linarith
  exact r7_pos1 (k := 0.2) (b1 := 0.675) (c := 0.87) (ls := 0.61) (l0 := 0.61) (l1 := 0.89) (P := 0.122) P.h
    (by norm_num) (by linarith) Z.2.2.1 r0 Z.2.1 Z.2.2.2 (by norm_num) sm.B1I (by norm_num) cC sm.E1 p6 (by norm_num)
    (by norm_num) (by norm_num) G0
    (fun w w0 w1 => by
      rw [r7_qL]
      exact r7_LwA q0.le (by norm_num) (by norm_num) w0 w1 l0 l1 (by linarith) (by norm_num))
    (Or.inr ⟨Z.1, Mt⟩)

theorem r7_I89_1 {a d q S M G r w g τ : ℝ} (P : r7P2 0.2 a d q S M G r w g τ) (z : d / a ≤ 0.25) :
    0 < r7E 0.2 a d q S M G r w g τ 0.89 1 := by
  obtain ⟨a0, n0, q0, G0, d1, ed, d24, n4, p6, sm, r0, za⟩ := P.basic
  obtain ⟨d7, n3, n45, ρ0, ρ1, l0, l1, Δ0, Δ1⟩ := P.I z
  have z0 := P.z0
  have q1 := P.h.q1
  obtain ⟨_, _, _, T0, _, _⟩ := P.h.tau
  have eT : r7T a d q = r7Tn d (1 - a) q := rfl
  have dp : 0 < d := by linarith
  have Y1 : 0.43 + 0.36 * d - 0.2 * (1 - a) - 0.89 * (1 - a - d) ≤ 0.1415 := by linarith
  have Y3 : max (0.43 + 0.36 * d - 0.2 * (1 - a) - 0.89 * (1 - a - d)) 0 ≤ 0.1415 := max_le Y1 (by norm_num)
  have eY : 0.43 + 0.36 * d - 0.2 * (1 - a) - 0.89 * (1 - a - d) = 0.43 + 1.25 * a * (d / a) - 1.09 * (1 - a) := by
    have : 1.25 * a * (d / a) = 1.25 * d := by rw [mul_assoc, mul_comm a, ← ed]
    linarith
  have Z : 1.25 * max (0.43 + 0.36 * d - 0.2 * (1 - a) - 0.89 * (1 - a - d)) 0
        < M * (G / (a * q) - 0.89 - r * (1 - d / a) * 1 * q ^ (-(d / a))) + 0.29 * q + 1.03 * r7T a d q
      ∧ 0 ≤ M * (G / (a * q) - 0.89 - r * (1 - d / a) * 1 * q ^ (-(d / a))) ∧ 0 ≤ M
      ∧ 0 ≤ r7b1 a d r - r * (1 - d / a) * 1 * M := by
    rcases le_or_gt q 0.16 with c1 | c1
    · obtain ⟨R0, M0, hR, BCM⟩ := P.R1 (ρ0 := 0.157) (ξ := 0.89) (qm := 0.16) (Cq := 0.208) (φ := 0.17) (by norm_num) ρ0
        ρ1 (by norm_num) c1 (by norm_num) (r7_Cq16' q0 c1 P.z1) (by norm_num) (by norm_num) (by norm_num)
      refine ⟨?_, R0, M0, BCM⟩
      rw [eT]
      exact r7_Zrow (P0 := 0.122) (E0 := 0.77) (U := 0.15) (V := 0.14) (D := 0.2) dp (by norm_num) n3 q0 q1 R0 hR
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num) (by linarith) (r7_row2 d1 d7)
    · obtain ⟨R0, M0, _, BCM⟩ := P.R1 (ρ0 := 0.157) (ξ := 0.89) (qm := 0.48) (Cq := 0.6) (φ := 0) (by norm_num) ρ0
        ρ1 (by norm_num) q1 le_rfl (r7_Cq48 q0 q1 z0 P.z1) (by norm_num) (by norm_num) (by norm_num)
      refine ⟨?_, R0, M0, BCM⟩
      have T : 0.519 ≤ r7T a d q := by rw [eT]; exact r7_TI (by linarith) d7 n3 c1.le q1
      linarith
  have cC : 0.87 ≤ r * (1 - d / a) * 1 * q ^ (-(d / a)) :=
    r7_cC (z1 := 0.25) (V := 0.9) sm q0 q1 z (by norm_num) (by norm_num)
      (by
        have := r7_rl (Q := 0.48) (V := 1.2) (z0 := 0.25) 1 4 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        linarith) (by norm_num)
  have Mt : 0.2 + 0.89 + 1.25 * max (0.43 + 0.36 * d - 0.2 * (1 - a) - 0.89 * (1 - a - d)) 0
      < 0.675 * q ^ (-(d / a)) + (0.89 * 0.89 + 0.87 * 0.89) * q := by
    refine r7_M89 (L := 1.177 + 0.12 * ((44 * (d / a) - 8) / 3)) ?_ (by linarith) ?_
    · rw [eY]; have := r7_KYI P.h.a1 P.az z0 z; linarith only [this]
    · refine (r7_FI1 z0 z).trans ((r7_Fle (by norm_num) (by norm_num) q0 (by linarith)).trans (le_of_eq ?_))
      norm_num
  exact r7_pos1 (k := 0.2) (b1 := 0.675) (c := 0.87) (ls := 0.89) (l0 := 0.61) (l1 := 0.89) (P := 0.29) P.h
    (by norm_num) (by linarith) Z.2.2.1 r0 Z.2.1 Z.2.2.2 (by norm_num) sm.B1I (by norm_num) cC sm.E1 p6 (by norm_num)
    (by norm_num) (by norm_num) G0
    (fun w w0 w1 => by
      rw [r7_qL]
      exact r7_LwB q0.le (by norm_num) (by norm_num) w0 w1 l0 l1 (by linarith) Δ1 (by norm_num))
    (Or.inl ⟨Z.1, Mt⟩)
end
end Smol1
