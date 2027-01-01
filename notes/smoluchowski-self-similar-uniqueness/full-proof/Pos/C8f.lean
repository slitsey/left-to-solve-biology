import Pos.C8e
/-! C8: (4) on all of `q ≥ .34`, by the rows of PAPER.md 4512-4665. -/
open MeasureTheory Set Filter Topology Real Bio.smoluchowski_self_similar_uniqueness
namespace Smol1
noncomputable section

/-- the tangent row: `.9783 q ≤ A_v + B_v w` -/
lemma c8_tanrow {q w c P v U A B : ℝ} (hq : q ≤ U / (1 - v) * (0.87 + (0.13 - v) / v * w)) (wc : w ≤ c * P)
    (hA : 0.9783 * (U / (1 - v)) * 0.87 ≤ A) (hB : 0.9783 * (U / (1 - v)) * ((0.13 - v) / v) ≤ B)
    (w0 : 0 ≤ w) (B0 : 0 ≤ B) : 0.9783 * q ≤ A + B * (c * P) := by
  have m1 := mul_le_mul_of_nonneg_right hB w0
  have m2 := mul_le_mul_of_nonneg_left wc B0
  have m3 := mul_le_mul_of_nonneg_left hq (show (0:ℝ) ≤ 0.9783 by norm_num)
  have e : 0.9783 * (U / (1 - v) * (0.87 + (0.13 - v) / v * w))
      = 0.9783 * (U / (1 - v)) * 0.87 + 0.9783 * (U / (1 - v)) * ((0.13 - v) / v) * w := by ring
  linarith

/-- one row of the slope table, with the two comparisons -/
lemma c8_case {b q u w Λ δ P r rr Rl c s gm : ℝ} (row : w ≤ c * P ∧ Rl * (1 - w) ≤ 1 - u ∧ gm ≤ 1 - u)
    (hb : 0.118 ≤ b) (b1 : b ≤ 0.15) (P0 : 0 ≤ P) (u1 : u ≤ 1) (w0 : 0 ≤ w) (wu : w ≤ u) (L0 : 0.70 ≤ Λ)
    (L1 : Λ ≤ 0.856) (δ0 : 0 ≤ δ) (hr : c8_r (log P) = r) (hδ : 2 * δ ≤ c8_r (log P) * (1 - u))
    (rr0 : r ≤ rr) (rr1 : rr ≤ 1) (Rl0 : 0 ≤ Rl) (Rl1 : Rl ≤ 1) (m0 : 0.316 ≤ (1 - rr) * Rl)
    (m1 : (1 - rr) * Rl ≤ 0.856) (hs : s ≤ 0.835771408 + 0.153357 * ((1 - rr) * Rl) - c / 2)
    (h1 : 0.7733 * q - 0.2975 < s * P)
    (h2 : 0.9783 * q + 0.575 * c8_L (log P) ^ 2 < s * P + (0.358 + 0.245 * r * (gm - 0.15))) :
    0.7733 * q - 0.2975 < c8_S b P u w Λ δ ∧
    0.9783 * q - 0.358 + 0.575 * c8_L (log P) ^ 2
      < c8_S b P u w Λ δ + 0.245 * c8_r (log P) * (1 - u - b) := by
  have r0 : 0 ≤ r := hr ▸ (c8_r_bd _).1
  have hS := c8_S5 (r := r) (rr := rr) (Rl := Rl) (c := c) (s := s) hb b1 P0 u1 w0 wu L0 L1 δ0 (hr ▸ hδ) r0 rr0 rr1
    row.2.1 Rl0 Rl1 m0 m1 row.1 hs
  rw [hr]
  exact c8_two hS r0 b1 row.2.2 h1 h2

set_option maxHeartbeats 400000 in
lemma c8_P18 {a b q u w Λ δ P M : ℝ} (h : Adm a b P q u w M) (ha : 0.85 ≤ a) (ha' : a ≤ 0.87) (hb : 0.118 ≤ b)
    (b1 : b ≤ 0.15) (hq34 : 0.34 ≤ q) (qZ : q ≤ 0.423) (hQ : w ≤ 0.13 → q ≤ c8_Q w) (L0 : 0.70 ≤ Λ) (L1 : Λ ≤ 0.856)
    (δ0 : 0 ≤ δ) (hδ : 2 * δ ≤ c8_r (log P) * (1 - u))
    (Pl : 0.01 < P) (Pu : P ≤ 0.018) :
    0.7733 * q - 0.2975 < c8_S b P u w Λ δ ∧
    0.9783 * q - 0.358 + 0.575 * c8_L (log P) ^ 2
      < c8_S b P u w Λ δ + 0.245 * c8_r (log P) * (1 - u - b) := by
  have P0 := h.P0.le
  have u1 := h.u1.le
  have w0 := h.w0.le
  have w1 : w ≤ 1 := le_trans h.wu h.u1.le
  have hr : c8_r (log P) = 0.095 := (c8_r_of h.P0).2.1 (by linarith) (by linarith)
  obtain ⟨n1, n2, n3, n4, n5, n6, n7, n8, n9, _⟩ := c8_nodes
  have chord := c8_ch1 (Pl := 0.010) (Pr := 0.018) (P := P) (by norm_num) (by linarith) (by linarith) (by norm_num) (by norm_num) n1 n2
  have tl := c8_q_tan (v := 0.014) w0 w1 (by norm_num) (by norm_num) qZ hQ c8_Q014
  rcases lt_or_ge q 0.37 with d0 | d0
  · have row := c8_row36_34 h ha ha' hb b1 hq34 (by linarith)
    have wc := row.1
    refine c8_case (r := 0.095) (rr := 0.095) (Rl := 0.58) (c := 1.051) (s := 0.385) (gm := 0.554) (row)
      hb b1 P0 u1 w0 h.wu L0 L1 δ0 hr hδ (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) ?_ ?_
    · exact c8_first (c8_q_tan (v := 0.065) w0 w1 (by norm_num) (by norm_num) qZ hQ c8_Q065) wc (by norm_num) (by norm_num) P0
    · have wc := row.1
      have line := c8_tanrow (A := 0.30475) (B := 2.903) tl wc (by norm_num) (by norm_num) w0 (by norm_num)
      norm_num at chord ⊢
      linarith
  rcases lt_or_ge q 0.38 with d1 | d1
  · have row := c8_row36_37 h ha ha' hb b1 d0 (by linarith)
    have wc := row.1
    refine c8_case (r := 0.095) (rr := 0.095) (Rl := 0.69) (c := 1) (s := 0.429) (gm := 0.659) (row)
      hb b1 P0 u1 w0 h.wu L0 L1 δ0 hr hδ (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) ?_ ?_
    · exact c8_first (c8_q_tan (v := 0.065) w0 w1 (by norm_num) (by norm_num) qZ hQ c8_Q065) wc (by norm_num) (by norm_num) P0
    · have wc := row.1
      have line := c8_tanrow (A := 0.30475) (B := 2.903) tl wc (by norm_num) (by norm_num) w0 (by norm_num)
      norm_num at chord ⊢
      linarith
  · have row := c8_row36_38 h ha ha' hb b1 d1 (by linarith)
    have wc := row.1
    refine c8_case (r := 0.095) (rr := 0.095) (Rl := 0.72) (c := 0.977) (s := 0.447) (gm := 0.688) (row)
      hb b1 P0 u1 w0 h.wu L0 L1 δ0 hr hδ (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) ?_ ?_
    · exact c8_first (c8_q_tan (v := 0.065) w0 w1 (by norm_num) (by norm_num) qZ hQ c8_Q065) wc (by norm_num) (by norm_num) P0
    · have wc := row.1
      have line := c8_tanrow (A := 0.30475) (B := 2.903) tl wc (by norm_num) (by norm_num) w0 (by norm_num)
      norm_num at chord ⊢
      linarith

set_option maxHeartbeats 400000 in
lemma c8_P26 {a b q u w Λ δ P M : ℝ} (h : Adm a b P q u w M) (ha : 0.85 ≤ a) (ha' : a ≤ 0.87) (hb : 0.118 ≤ b)
    (b1 : b ≤ 0.15) (hq34 : 0.34 ≤ q) (qZ : q ≤ 0.423) (hQ : w ≤ 0.13 → q ≤ c8_Q w) (L0 : 0.70 ≤ Λ) (L1 : Λ ≤ 0.856)
    (δ0 : 0 ≤ δ) (hδ : 2 * δ ≤ c8_r (log P) * (1 - u))
    (Pl : 0.018 < P) (Pu : P ≤ 0.026) :
    0.7733 * q - 0.2975 < c8_S b P u w Λ δ ∧
    0.9783 * q - 0.358 + 0.575 * c8_L (log P) ^ 2
      < c8_S b P u w Λ δ + 0.245 * c8_r (log P) * (1 - u - b) := by
  have P0 := h.P0.le
  have u1 := h.u1.le
  have w0 := h.w0.le
  have w1 : w ≤ 1 := le_trans h.wu h.u1.le
  have hr : c8_r (log P) = 0.095 := (c8_r_of h.P0).2.1 (by linarith) (by linarith)
  obtain ⟨n1, n2, n3, n4, n5, n6, n7, n8, n9, _⟩ := c8_nodes
  have chord := c8_ch1 (Pl := 0.018) (Pr := 0.026) (P := P) (by norm_num) (by linarith) (by linarith) (by norm_num) (by norm_num) n2 n3
  have tl := c8_q_tan (v := 0.022) w0 w1 (by norm_num) (by norm_num) qZ hQ c8_Q022
  rcases lt_or_ge q 0.37 with d0 | d0
  · have row := c8_row36_34 h ha ha' hb b1 hq34 (by linarith)
    have wc := row.1
    refine c8_case (r := 0.095) (rr := 0.095) (Rl := 0.58) (c := 1.051) (s := 0.385) (gm := 0.554) (row)
      hb b1 P0 u1 w0 h.wu L0 L1 δ0 hr hδ (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) ?_ ?_
    · exact c8_first (c8_q_tan (v := 0.065) w0 w1 (by norm_num) (by norm_num) qZ hQ c8_Q065) wc (by norm_num) (by norm_num) P0
    · have wc := row.1
      have cap : q ≤ 0.37 := d0.le
      norm_num at chord ⊢
      linarith
  rcases lt_or_ge q 0.38 with d1 | d1
  · have row := c8_row36_37 h ha ha' hb b1 d0 (by linarith)
    have wc := row.1
    refine c8_case (r := 0.095) (rr := 0.095) (Rl := 0.69) (c := 1) (s := 0.429) (gm := 0.659) (row)
      hb b1 P0 u1 w0 h.wu L0 L1 δ0 hr hδ (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) ?_ ?_
    · exact c8_first (c8_q_tan (v := 0.065) w0 w1 (by norm_num) (by norm_num) qZ hQ c8_Q065) wc (by norm_num) (by norm_num) P0
    · have wc := row.1
      have line := c8_tanrow (A := 0.32354) (B := 1.826) tl wc (by norm_num) (by norm_num) w0 (by norm_num)
      norm_num at chord ⊢
      linarith
  · have row := c8_row36_38 h ha ha' hb b1 d1 (by linarith)
    have wc := row.1
    refine c8_case (r := 0.095) (rr := 0.095) (Rl := 0.72) (c := 0.977) (s := 0.447) (gm := 0.688) (row)
      hb b1 P0 u1 w0 h.wu L0 L1 δ0 hr hδ (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) ?_ ?_
    · exact c8_first (c8_q_tan (v := 0.065) w0 w1 (by norm_num) (by norm_num) qZ hQ c8_Q065) wc (by norm_num) (by norm_num) P0
    · have wc := row.1
      have line := c8_tanrow (A := 0.32354) (B := 1.826) tl wc (by norm_num) (by norm_num) w0 (by norm_num)
      norm_num at chord ⊢
      linarith

set_option maxHeartbeats 400000 in
lemma c8_P36 {a b q u w Λ δ P M : ℝ} (h : Adm a b P q u w M) (ha : 0.85 ≤ a) (ha' : a ≤ 0.87) (hb : 0.118 ≤ b)
    (b1 : b ≤ 0.15) (hq34 : 0.34 ≤ q) (qZ : q ≤ 0.423) (hQ : w ≤ 0.13 → q ≤ c8_Q w) (L0 : 0.70 ≤ Λ) (L1 : Λ ≤ 0.856)
    (δ0 : 0 ≤ δ) (hδ : 2 * δ ≤ c8_r (log P) * (1 - u))
    (Pl : 0.026 < P) (Pu : P ≤ 0.036) :
    0.7733 * q - 0.2975 < c8_S b P u w Λ δ ∧
    0.9783 * q - 0.358 + 0.575 * c8_L (log P) ^ 2
      < c8_S b P u w Λ δ + 0.245 * c8_r (log P) * (1 - u - b) := by
  have P0 := h.P0.le
  have u1 := h.u1.le
  have w0 := h.w0.le
  have w1 : w ≤ 1 := le_trans h.wu h.u1.le
  have hr : c8_r (log P) = 0.095 := (c8_r_of h.P0).2.1 (by linarith) (by linarith)
  obtain ⟨n1, n2, n3, n4, n5, n6, n7, n8, n9, _⟩ := c8_nodes
  have chord := c8_ch1 (Pl := 0.026) (Pr := 0.036) (P := P) (Br := 0.00353) (by norm_num) (by linarith) (by linarith) (by norm_num) (by norm_num) n3 (by rw [sub_self, mul_zero, zero_add]; exact n4)
  have tl := c8_q_tan (v := 0.031) w0 w1 (by norm_num) (by norm_num) qZ hQ c8_Q031
  rcases lt_or_ge q 0.37 with d0 | d0
  · have row := c8_row36_34 h ha ha' hb b1 hq34 (by linarith)
    have wc := row.1
    refine c8_case (r := 0.095) (rr := 0.095) (Rl := 0.58) (c := 1.051) (s := 0.385) (gm := 0.554) (row)
      hb b1 P0 u1 w0 h.wu L0 L1 δ0 hr hδ (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) ?_ ?_
    · exact c8_first (c8_q_tan (v := 0.065) w0 w1 (by norm_num) (by norm_num) qZ hQ c8_Q065) wc (by norm_num) (by norm_num) P0
    · have wc := row.1
      have cap : q ≤ 0.37 := d0.le
      norm_num at chord ⊢
      linarith
  rcases lt_or_ge q 0.38 with d1 | d1
  · have row := c8_row36_37 h ha ha' hb b1 d0 (by linarith)
    have wc := row.1
    refine c8_case (r := 0.095) (rr := 0.095) (Rl := 0.69) (c := 1) (s := 0.429) (gm := 0.659) (row)
      hb b1 P0 u1 w0 h.wu L0 L1 δ0 hr hδ (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) ?_ ?_
    · exact c8_first (c8_q_tan (v := 0.065) w0 w1 (by norm_num) (by norm_num) qZ hQ c8_Q065) wc (by norm_num) (by norm_num) P0
    · have wc := row.1
      have cap : q ≤ 0.38 := d1.le
      norm_num at chord ⊢
      linarith
  · have row := c8_row36_38 h ha ha' hb b1 d1 (by linarith)
    have wc := row.1
    refine c8_case (r := 0.095) (rr := 0.095) (Rl := 0.72) (c := 0.977) (s := 0.447) (gm := 0.688) (row)
      hb b1 P0 u1 w0 h.wu L0 L1 δ0 hr hδ (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) ?_ ?_
    · exact c8_first (c8_q_tan (v := 0.065) w0 w1 (by norm_num) (by norm_num) qZ hQ c8_Q065) wc (by norm_num) (by norm_num) P0
    · have wc := row.1
      have line := c8_tanrow (A := 0.3387) (B := 1.244) tl wc (by norm_num) (by norm_num) w0 (by norm_num)
      norm_num at chord ⊢
      linarith

set_option maxHeartbeats 400000 in
lemma c8_P50 {a b q u w Λ δ P M : ℝ} (h : Adm a b P q u w M) (ha : 0.85 ≤ a) (ha' : a ≤ 0.87) (hb : 0.118 ≤ b)
    (b1 : b ≤ 0.15) (hq34 : 0.34 ≤ q) (qZ : q ≤ 0.423) (hQ : w ≤ 0.13 → q ≤ c8_Q w) (L0 : 0.70 ≤ Λ) (L1 : Λ ≤ 0.856)
    (δ0 : 0 ≤ δ) (hδ : 2 * δ ≤ c8_r (log P) * (1 - u))
    (Pl : 0.036 < P) (Pu : P ≤ 0.05) :
    0.7733 * q - 0.2975 < c8_S b P u w Λ δ ∧
    0.9783 * q - 0.358 + 0.575 * c8_L (log P) ^ 2
      < c8_S b P u w Λ δ + 0.245 * c8_r (log P) * (1 - u - b) := by
  have P0 := h.P0.le
  have u1 := h.u1.le
  have w0 := h.w0.le
  have w1 : w ≤ 1 := le_trans h.wu h.u1.le
  have hr : c8_r (log P) = 0.14 := (c8_r_of h.P0).2.2.1 (by linarith) (by linarith)
  obtain ⟨n1, n2, n3, n4, n5, n6, n7, n8, n9, _⟩ := c8_nodes
  have chord := c8_ch2 (Pl := 0.036) (Pr := 0.050) (P := P) (by norm_num) (by linarith) (by linarith) (by norm_num) (by norm_num) n4 n5
  have tl := c8_q_tan (v := 0.043) w0 w1 (by norm_num) (by norm_num) qZ hQ c8_Q043
  rcases lt_or_ge q 0.38 with d0 | d0
  · have row := c8_row75_34 h ha ha' hb b1 hq34 (by linarith)
    have wc := row.1
    refine c8_case (r := 0.14) (rr := 0.14) (Rl := 0.556) (c := 1.07) (s := 0.368) (gm := 0.505) (row)
      hb b1 P0 u1 w0 h.wu L0 L1 δ0 hr hδ (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) ?_ ?_
    · have := mul_nonneg (show (0:ℝ) ≤ 0.368 by norm_num) P0
      linarith
    · have wc := row.1
      have cap : q ≤ 0.38 := d0.le
      norm_num at chord ⊢
      linarith
  rcases lt_or_ge q 0.39 with d1 | d1
  · have row := c8_row75_38 h ha ha' hb b1 d0 (by linarith)
    have wc := row.1
    refine c8_case (r := 0.14) (rr := 0.14) (Rl := 0.683) (c := 1) (s := 0.42) (gm := 0.62) (row)
      hb b1 P0 u1 w0 h.wu L0 L1 δ0 hr hδ (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) ?_ ?_
    · exact c8_first (c8_q_tan (v := 0.065) w0 w1 (by norm_num) (by norm_num) qZ hQ c8_Q065) wc (by norm_num) (by norm_num) P0
    · have wc := row.1
      have cap : q ≤ 0.39 := d1.le
      norm_num at chord ⊢
      linarith
  · have row := c8_row75_39 h ha ha' hb b1 d1 (by linarith)
    have wc := row.1
    refine c8_case (r := 0.14) (rr := 0.14) (Rl := 0.726) (c := 0.983) (s := 0.435) (gm := 0.66) (row)
      hb b1 P0 u1 w0 h.wu L0 L1 δ0 hr hδ (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) ?_ ?_
    · exact c8_first (c8_q_tan (v := 0.065) w0 w1 (by norm_num) (by norm_num) qZ hQ c8_Q065) wc (by norm_num) (by norm_num) P0
    · have wc := row.1
      have line := c8_tanrow (A := 0.35399) (B := 0.824) tl wc (by norm_num) (by norm_num) w0 (by norm_num)
      norm_num at chord ⊢
      linarith

end
end Smol1
