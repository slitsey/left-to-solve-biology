import Pos.R7P13
/-! R7, paper sections 4-6: range II, and the sign for `z ≤ .40`. -/
open Real Set
namespace Smol1
noncomputable section

theorem r7_II20_0 {a d q S M G r w g τ : ℝ} (P : r7P2 0.35 a d q S M G r w g τ) (z : 0.25 ≤ d / a) :
    0 < r7E 0.35 a d q S M G r w g τ 0.2 0 := by
  obtain ⟨a0, n0, q0, G0, _, ed, d24, n4, p6, sm, r0, za⟩ := P.basic
  obtain ⟨d1, _, n45, ρ0, ρ1, l0, l1, Δ0, Δ1⟩ := P.II z
  have z1 := P.z1
  have q1 := P.h.q1
  obtain ⟨_, _, _, T0, _, _⟩ := P.h.tau
  have eT : r7T a d q = r7Tn d (1 - a) q := rfl
  have dp : 0 < d := by linarith
  have Y1 : 0.43 + 0.36 * d - 0.35 * (1 - a) - 0.2 * (1 - a - d) ≤ 0.21 + 0.56 * d := by linarith
  have Y3 : max (0.43 + 0.36 * d - 0.35 * (1 - a) - 0.2 * (1 - a - d)) 0 ≤ 0.21 + 0.56 * d := max_le Y1 (by linarith)
  have Y4 : max (0.43 + 0.36 * d - 0.35 * (1 - a) - 0.2 * (1 - a - d)) 0 ≤ 0.3444 := Y3.trans (by linarith)
  have Y2 := le_max_left (0.43 + 0.36 * d - 0.35 * (1 - a) - 0.2 * (1 - a - d)) 0
  have Rq : ∀ φ qm : ℝ, q ≤ qm → 0 ≤ φ → φ ≤ 0.275 * (1 - 0.275 * (0.24 + 0.79 * qm) / 2) * (1.473 - 0.2 * qm - 0) →
      0 ≤ 1 - 0.275 * (0.24 + 0.79 * qm) / 2 → 0 ≤ 1.473 - 0.2 * qm - 0 →
      0 ≤ M * (G / (a * q) - 0.2 - 0) ∧ 0 ≤ M
        ∧ (0.79 * q ≤ d → φ * (d - 0.79 * q) ^ 2 / q ≤ M * (G / (a * q) - 0.2 - 0)) :=
    fun φ qm a1 a2 a3 a4 a5 => P.R0 (by norm_num) ρ0 ρ1 (by norm_num) a1 a2 a3 a4 a5
  have B0a := sm.B0a
  have B0b := sm.B0b
  have B0c := sm.B0c
  rcases lt_or_ge q 0.25 with c | c
  · rcases le_or_gt q 0.16 with c1 | c1
    · obtain ⟨R0, _, hR⟩ := Rq 0.37 0.16 c1 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have T5 := r7_test5II (d := d) (n := 1 - a) (Δ := 2 * 0.35 * a / G) (f := 0.53) q0 c z z1 d1 n0 n45 Δ0
        (Or.inl ⟨c1, rfl⟩)
      have Z : max (0.43 + 0.36 * d - 0.35 * (1 - a) - 0.2 * (1 - a - d)) 0
          < M * (G / (a * q) - 0.2 - 0) + 0.2 * 0.52 * q + 0.94 * r7T a d q := by
        rw [eT]
        exact r7_Zrow (P0 := 0.104) (E0 := 0.94) (U := 0.3) (V := 0.28) (D := 0.412) dp (by norm_num) n4 q0 q1 R0 hR
          (by norm_num) le_rfl (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
          (by norm_num) (by norm_num) (by linarith) (r7_row3 d1 d24)
      exact r7_pos5 (f := 0.53) (l0 := 0.52) (Δ := 2 * 0.35 * a / G) (Et := 0.94) P.h (by norm_num) R0 (by norm_num)
        (by linarith) (by linarith) l0 rfl (lt_of_le_of_lt Y2 Z) (by linarith only [T5]) za
    · rcases le_or_gt q 0.2 with c2 | c2
      · obtain ⟨R0, _, hR⟩ := Rq 0.35 0.2 c2 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        have T5 := r7_test5II (d := d) (n := 1 - a) (Δ := 2 * 0.35 * a / G) (f := 0.66) q0 c z z1 d1 n0 n45 Δ0
          (Or.inr (Or.inl ⟨c1, c2, rfl⟩))
        have Z := r7_Zmid d1 d24 n4 c1.le c2 R0 hR
        rw [← eT] at Z
        exact r7_pos5 (f := 0.66) (l0 := 0.52) (Δ := 2 * 0.35 * a / G) (Et := 0.895) P.h (by norm_num) R0 (by norm_num)
          (by linarith) (by linarith) l0 rfl (by linarith) (by linarith only [T5]) za
      · obtain ⟨R0, _, _⟩ := Rq 0 0.48 q1 le_rfl (by norm_num) (by norm_num) (by norm_num)
        have T5 := r7_test5II (d := d) (n := 1 - a) (Δ := 2 * 0.35 * a / G) (f := 0.74) q0 c z z1 d1 n0 n45 Δ0
          (Or.inr (Or.inr ⟨c2, rfl⟩))
        have T : 0.391 ≤ r7T a d q := by rw [eT]; exact r7_T20 (by linarith) d24 n4 c2.le q1
        exact r7_pos5 (f := 0.74) (l0 := 0.52) (Δ := 2 * 0.35 * a / G) (Et := 0.863) P.h (by norm_num) R0 (by norm_num)
          (by linarith) (by linarith) l0 rfl (by linarith) (by linarith only [T5]) za
  · obtain ⟨R0, _, _⟩ := Rq 0 0.48 q1 le_rfl (by norm_num) (by norm_num) (by norm_num)
    have T : 0.447 ≤ r7T a d q := by rw [eT]; exact r7_T25 (by linarith) d24 n4 c q1
    have χ : 1.2 ≤ q ^ (-(d / a)) :=
      r7_M93 (z0 := 0.25) q0 q1 (by norm_num) z (by norm_num) 1 4 (by norm_num) (by norm_num) (by norm_num)
    exact r7_pos0 (f := 0.93) (l0 := 0.52) (l1 := 0.99) (Et := 0.77) P.h (by norm_num) (by linarith) R0 (by norm_num)
      (by linarith) (by norm_num) (by linarith) (by norm_num) l0 (by rw [add_div]; exact l1) p6
      (Or.inr ⟨by linarith, r7_Mp (P := 1.6) (Y1 := 0.3444) (div_nonneg (by linarith) n0.le) p6 Y4 (by linarith)⟩)

theorem r7_II89_0 {a d q S M G r w g τ : ℝ} (P : r7P2 0.35 a d q S M G r w g τ) (z : 0.25 ≤ d / a) :
    0 < r7E 0.35 a d q S M G r w g τ 0.89 0 := by
  obtain ⟨a0, n0, q0, G0, _, ed, d24, n4, p6, sm, r0, za⟩ := P.basic
  obtain ⟨d1, _, n45, ρ0, ρ1, l0, l1, Δ0, Δ1⟩ := P.II z
  have z1 := P.z1
  have q1 := P.h.q1
  obtain ⟨_, _, _, T0, _, _⟩ := P.h.tau
  have eT : r7T a d q = r7Tn d (1 - a) q := rfl
  have dp : 0 < d := by linarith
  have Y1 : 0.43 + 0.36 * d - 0.35 * (1 - a) - 0.89 * (1 - a - d) ≤ 0.234 := by linarith
  have Y3 : max (0.43 + 0.36 * d - 0.35 * (1 - a) - 0.89 * (1 - a - d)) 0 ≤ 0.234 := max_le Y1 (by norm_num)
  have B0a := sm.B0a
  have eY : 0.43 + 0.36 * d - 0.35 * (1 - a) - 0.89 * (1 - a - d) = 0.43 + 1.25 * a * (d / a) - 1.24 * (1 - a) := by
    have : 1.25 * a * (d / a) = 1.25 * d := by rw [mul_assoc, mul_comm a, ← ed]
    linarith
  have M89 : 0.35 + 0.89 + 1.25 * max (0.43 + 0.36 * d - 0.35 * (1 - a) - 0.89 * (1 - a - d)) 0
      < 0.93 * q ^ (-(d / a)) + 0.89 * 0.99 * q := by
    refine r7_M89 (L := 1.368 + 0.22 * ((20 * (d / a) - 5) / 3)) ?_ (by linarith) ?_
    · rw [eY]; have := r7_KYII P.h.a1 P.az z z1; linarith only [this]
    · refine (r7_FII0 z z1).trans ((r7_Fle (by norm_num) (by norm_num) q0 (by linarith)).trans (le_of_eq ?_))
      norm_num
  have Z : 1.25 * max (0.43 + 0.36 * d - 0.35 * (1 - a) - 0.89 * (1 - a - d)) 0
        < M * (G / (a * q) - 0.89 - 0) + 0.89 * 0.52 * q + 0.77 * r7T a d q
      ∧ 0 ≤ M * (G / (a * q) - 0.89 - 0) := by
    rcases le_or_gt q 0.16 with c1 | c1
    · obtain ⟨R0, _, hR⟩ := P.R0 (ρ0 := 0.275) (ξ := 0.89) (qm := 0.16) (φ := 0.28) (by norm_num) ρ0 ρ1 (by norm_num) c1
        (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      refine ⟨?_, R0⟩
      rw [eT]
      exact r7_Zrow (P0 := 0.4628) (E0 := 0.77) (U := 0.2) (V := 0) (D := 0.293) dp (by norm_num) n4 q0 q1 R0 hR
        (by norm_num) le_rfl (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num) (by linarith) (r7_row5 d1 d24)
    · obtain ⟨R0, _, _⟩ := P.R0 (ρ0 := 0.275) (ξ := 0.89) (qm := 0.48) (φ := 0) (by norm_num) ρ0 ρ1 (by norm_num) q1
        le_rfl (by norm_num) (by norm_num) (by norm_num)
      refine ⟨?_, R0⟩
      have T : 0.341 ≤ r7T a d q := by rw [eT]; exact r7_T16 (by linarith) d24 n4 c1.le q1
      linarith
  exact r7_pos0 (f := 0.93) (l0 := 0.52) (l1 := 0.99) (Et := 0.77) P.h (by norm_num) (by linarith) Z.2 (by norm_num)
    (by linarith) (by norm_num) (by linarith) (by norm_num) l0 (by rw [add_div]; exact l1) p6 (Or.inl ⟨Z.1, M89⟩)

theorem r7_II20_1 {a d q S M G r w g τ : ℝ} (P : r7P2 0.35 a d q S M G r w g τ) (z : 0.25 ≤ d / a) :
    0 < r7E 0.35 a d q S M G r w g τ 0.2 1 := by
  obtain ⟨a0, n0, q0, G0, _, ed, d24, n4, p6, sm, r0, za⟩ := P.basic
  obtain ⟨d1, _, n45, ρ0, ρ1, l0, l1, Δ0, Δ1⟩ := P.II z
  have z0 := P.z0
  have z1 := P.z1
  have q1 := P.h.q1
  obtain ⟨_, _, _, T0, _, _⟩ := P.h.tau
  have eT : r7T a d q = r7Tn d (1 - a) q := rfl
  have dp : 0 < d := by linarith
  have Y1 : 0.43 + 0.36 * d - 0.35 * (1 - a) - 0.2 * (1 - a - d) ≤ 0.21 + 0.56 * d := by linarith
  have Y3 : max (0.43 + 0.36 * d - 0.35 * (1 - a) - 0.2 * (1 - a - d)) 0 ≤ 0.21 + 0.56 * d := max_le Y1 (by linarith)
  have Y4 : max (0.43 + 0.36 * d - 0.35 * (1 - a) - 0.2 * (1 - a - d)) 0 ≤ 0.3444 := Y3.trans (by linarith)
  have Z : max (0.43 + 0.36 * d - 0.35 * (1 - a) - 0.2 * (1 - a - d)) 0
        < M * (G / (a * q) - 0.2 - r * (1 - d / a) * 1 * q ^ (-(d / a))) + 0.104 * q + 1.03 * r7T a d q
      ∧ 0 ≤ M * (G / (a * q) - 0.2 - r * (1 - d / a) * 1 * q ^ (-(d / a))) ∧ 0 ≤ M
      ∧ 0 ≤ r7b1 a d r - r * (1 - d / a) * 1 * M := by
    rcases le_or_gt q 0.16 with c1 | c1
    · obtain ⟨R0, M0, hR, BCM⟩ := P.R1 (ρ0 := 0.275) (ξ := 0.2) (qm := 0.16) (Cq := 0.208) (φ := 0.32) (by norm_num) ρ0
        ρ1 (by norm_num) c1 (by norm_num) (r7_Cq16' q0 c1 P.z1) (by norm_num) (by norm_num) (by norm_num)
      refine ⟨?_, R0, M0, BCM⟩
      rw [eT]
      exact r7_Zrow (P0 := 0.104) (E0 := 1.03) (U := 0.28) (V := 0.29) (D := 0.414) dp (by norm_num) n4 q0 q1 R0 hR
        (by norm_num) le_rfl le_rfl (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num) (by linarith) (r7_row4 d1 d24)
    · obtain ⟨R0, M0, _, BCM⟩ := P.R1 (ρ0 := 0.275) (ξ := 0.2) (qm := 0.48) (Cq := 0.6) (φ := 0) (by norm_num) ρ0
        ρ1 (by norm_num) q1 le_rfl (r7_Cq48 q0 q1 z0 P.z1) (by norm_num) (by norm_num) (by norm_num)
      refine ⟨?_, R0, M0, BCM⟩
      have T : 0.341 ≤ r7T a d q := by rw [eT]; exact r7_T16 (by linarith) d24 n4 c1.le q1
      linarith
  have cC : 0.77 ≤ r * (1 - d / a) * 1 * q ^ (-(d / a)) :=
    r7_cC (z1 := 0.4) (V := 0.8) sm q0 q1 z1 (by norm_num) (by norm_num)
      (by
        have := r7_rl (Q := 0.48) (V := 1.3334) (z0 := 0.4) 2 5 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        linarith) (by norm_num)
  have Mt : 0.35 + 0.2 + (1 - a + d) / (1 - a) * max (0.43 + 0.36 * d - 0.35 * (1 - a) - 0.2 * (1 - a - d)) 0
      < 0.7 * q ^ (-(d / a)) + (0.2 * 0.99 + 0.77 * 0.52) * q := by
    refine r7_Mp (P := 1.6) (Y1 := 0.3444) (div_nonneg (by linarith) n0.le) p6 Y4 ?_
    have := r7_M20II q0 z z1
    have e : ((0.2:ℝ) * 0.99 + 0.77 * 0.52) = 0.5984 := by norm_num
    rw [e]; linarith
  exact r7_pos1 (k := 0.35) (b1 := 0.7) (c := 0.77) (ls := 0.52) (l0 := 0.52) (l1 := 0.99) (P := 0.104) P.h
    (by norm_num) (by linarith) Z.2.2.1 r0 Z.2.1 Z.2.2.2 (by norm_num) (sm.B1II z) (by norm_num) cC sm.E1 p6
    (by norm_num) (by norm_num) (by norm_num) G0
    (fun w w0 w1 => by
      rw [r7_qL]
      exact r7_LwA q0.le (by norm_num) (by norm_num) w0 w1 l0 l1 (by linarith) (by norm_num))
    (Or.inr ⟨Z.1, Mt⟩)

theorem r7_II89_1 {a d q S M G r w g τ : ℝ} (P : r7P2 0.35 a d q S M G r w g τ) (z : 0.25 ≤ d / a) :
    0 < r7E 0.35 a d q S M G r w g τ 0.89 1 := by
  obtain ⟨a0, n0, q0, G0, _, ed, d24, n4, p6, sm, r0, za⟩ := P.basic
  obtain ⟨d1, _, n45, ρ0, ρ1, l0, l1, Δ0, Δ1⟩ := P.II z
  have z0 := P.z0
  have z1 := P.z1
  have q1 := P.h.q1
  obtain ⟨_, _, _, T0, _, _⟩ := P.h.tau
  have eT : r7T a d q = r7Tn d (1 - a) q := rfl
  have dp : 0 < d := by linarith
  have Y1 : 0.43 + 0.36 * d - 0.35 * (1 - a) - 0.89 * (1 - a - d) ≤ 0.234 := by linarith
  have Y3 : max (0.43 + 0.36 * d - 0.35 * (1 - a) - 0.89 * (1 - a - d)) 0 ≤ 0.234 := max_le Y1 (by norm_num)
  have eY : 0.43 + 0.36 * d - 0.35 * (1 - a) - 0.89 * (1 - a - d) = 0.43 + 1.25 * a * (d / a) - 1.24 * (1 - a) := by
    have : 1.25 * a * (d / a) = 1.25 * d := by rw [mul_assoc, mul_comm a, ← ed]
    linarith
  have Z : 1.25 * max (0.43 + 0.36 * d - 0.35 * (1 - a) - 0.89 * (1 - a - d)) 0
        < M * (G / (a * q) - 0.89 - r * (1 - d / a) * 1 * q ^ (-(d / a))) + 0.09 * q + 1.03 * r7T a d q
      ∧ 0 ≤ M * (G / (a * q) - 0.89 - r * (1 - d / a) * 1 * q ^ (-(d / a))) ∧ 0 ≤ M
      ∧ 0 ≤ r7b1 a d r - r * (1 - d / a) * 1 * M := by
    rcases le_or_gt q 0.16 with c1 | c1
    · obtain ⟨R0, M0, hR, BCM⟩ := P.R1 (ρ0 := 0.275) (ξ := 0.89) (qm := 0.16) (Cq := 0.208) (φ := 0.28) (by norm_num) ρ0
        ρ1 (by norm_num) c1 (by norm_num) (r7_Cq16' q0 c1 P.z1) (by norm_num) (by norm_num) (by norm_num)
      refine ⟨?_, R0, M0, BCM⟩
      rw [eT]
      exact r7_Zrow (P0 := 0.09) (E0 := 1.03) (U := 0.24) (V := 0.24) (D := 0.351) dp (by norm_num) n4 q0 q1 R0 hR
        (by norm_num) le_rfl le_rfl (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num) (by linarith) (r7_row6 d1 d24)
    · obtain ⟨R0, M0, _, BCM⟩ := P.R1 (ρ0 := 0.275) (ξ := 0.89) (qm := 0.48) (Cq := 0.6) (φ := 0) (by norm_num) ρ0
        ρ1 (by norm_num) q1 le_rfl (r7_Cq48 q0 q1 z0 P.z1) (by norm_num) (by norm_num) (by norm_num)
      refine ⟨?_, R0, M0, BCM⟩
      have T : 0.341 ≤ r7T a d q := by rw [eT]; exact r7_T16 (by linarith) d24 n4 c1.le q1
      linarith
  have cC : 0.77 ≤ r * (1 - d / a) * 1 * q ^ (-(d / a)) :=
    r7_cC (z1 := 0.4) (V := 0.8) sm q0 q1 z1 (by norm_num) (by norm_num)
      (by
        have := r7_rl (Q := 0.48) (V := 1.3334) (z0 := 0.4) 2 5 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        linarith) (by norm_num)
  have Mt : 0.35 + 0.89 + 1.25 * max (0.43 + 0.36 * d - 0.35 * (1 - a) - 0.89 * (1 - a - d)) 0
      < 0.7 * q ^ (-(d / a)) + (0.89 * 0.99 + 0.77 * 0.99) * q := by
    refine r7_M89 (L := 1.368 + 0.22 * ((20 * (d / a) - 5) / 3)) ?_ (by linarith) ?_
    · rw [eY]; have := r7_KYII P.h.a1 P.az z z1; linarith only [this]
    · refine (r7_FII1 z z1).trans ((r7_Fle (by norm_num) (by norm_num) q0 (by linarith)).trans (le_of_eq ?_))
      norm_num
  exact r7_pos1 (k := 0.35) (b1 := 0.7) (c := 0.77) (ls := 0.99) (l0 := 0.52) (l1 := 0.99) (P := 0.09) P.h
    (by norm_num) (by linarith) Z.2.2.1 r0 Z.2.1 Z.2.2.2 (by norm_num) (sm.B1II z) (by norm_num) cC sm.E1 p6
    (by norm_num) (by norm_num) (by norm_num) G0
    (fun w w0 w1 => by
      rw [r7_qL]
      exact r7_LwB q0.le (by norm_num) (by norm_num) w0 w1 l0 l1 (by linarith) Δ1 (by norm_num))
    (Or.inl ⟨Z.1, Mt⟩)

/-- paper sections 4-6 -/
theorem r7_sign_small {k a d q S M G r w g τ ξ η : ℝ} (P : r7P2 k a d q S M G r w g τ)
    (hk : (k = 0.2 ∧ d / a ≤ 0.25) ∨ (k = 0.35 ∧ 0.25 ≤ d / a)) (hξ : ξ = 0.2 ∨ ξ = 0.89) (hη : η = 0 ∨ η = 1) :
    0 < r7E k a d q S M G r w g τ ξ η := by
  rcases hk with ⟨rfl, z⟩ | ⟨rfl, z⟩
  · rcases hξ with rfl | rfl <;> rcases hη with rfl | rfl
    · exact r7_I20_0 P z
    · exact r7_I20_1 P z
    · exact r7_I89_0 P z
    · exact r7_I89_1 P z
  · rcases hξ with rfl | rfl <;> rcases hη with rfl | rfl
    · exact r7_II20_0 P z
    · exact r7_II20_1 P z
    · exact r7_II89_0 P z
    · exact r7_II89_1 P z

end
end Smol1
