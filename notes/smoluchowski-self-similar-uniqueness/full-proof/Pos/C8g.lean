import Pos.C8f
/-! C8: (4) on all of `q ≥ .34`, by the rows of PAPER.md 4512-4665. -/
open MeasureTheory Set Filter Topology Real Bio.smoluchowski_self_similar_uniqueness
namespace Smol1
noncomputable section


set_option maxHeartbeats 400000 in
lemma c8_P65 {a b q u w Λ δ P M : ℝ} (h : Adm a b P q u w M) (ha : 0.85 ≤ a) (ha' : a ≤ 0.87) (hb : 0.118 ≤ b)
    (b1 : b ≤ 0.15) (hq34 : 0.34 ≤ q) (qZ : q ≤ 0.423) (hQ : w ≤ 0.13 → q ≤ c8_Q w) (L0 : 0.70 ≤ Λ) (L1 : Λ ≤ 0.856)
    (δ0 : 0 ≤ δ) (hδ : 2 * δ ≤ c8_r (log P) * (1 - u))
    (Pl : 0.05 < P) (Pu : P ≤ 0.065) :
    0.7733 * q - 0.2975 < c8_S b P u w Λ δ ∧
    0.9783 * q - 0.358 + 0.575 * c8_L (log P) ^ 2
      < c8_S b P u w Λ δ + 0.245 * c8_r (log P) * (1 - u - b) := by
  have P0 := h.P0.le
  have u1 := h.u1.le
  have w0 := h.w0.le
  have w1 : w ≤ 1 := le_trans h.wu h.u1.le
  have hr : c8_r (log P) = 0.14 := (c8_r_of h.P0).2.2.1 (by linarith) (by linarith)
  obtain ⟨n1, n2, n3, n4, n5, n6, n7, n8, n9, _⟩ := c8_nodes
  have chord := c8_ch2 (Pl := 0.050) (Pr := 0.065) (P := P) (by norm_num) (by linarith) (by linarith) (by norm_num) (by norm_num) n5 n6
  have tl := c8_q_tan (v := 0.056) w0 w1 (by norm_num) (by norm_num) qZ hQ c8_Q056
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
      have line := c8_tanrow (A := 0.36701) (B := 0.558) tl wc (by norm_num) (by norm_num) w0 (by norm_num)
      norm_num at chord ⊢
      linarith

set_option maxHeartbeats 400000 in
lemma c8_P75 {a b q u w Λ δ P M : ℝ} (h : Adm a b P q u w M) (ha : 0.85 ≤ a) (ha' : a ≤ 0.87) (hb : 0.118 ≤ b)
    (b1 : b ≤ 0.15) (hq34 : 0.34 ≤ q) (qZ : q ≤ 0.423) (hQ : w ≤ 0.13 → q ≤ c8_Q w) (L0 : 0.70 ≤ Λ) (L1 : Λ ≤ 0.856)
    (δ0 : 0 ≤ δ) (hδ : 2 * δ ≤ c8_r (log P) * (1 - u))
    (Pl : 0.065 < P) (Pu : P ≤ 0.075) :
    0.7733 * q - 0.2975 < c8_S b P u w Λ δ ∧
    0.9783 * q - 0.358 + 0.575 * c8_L (log P) ^ 2
      < c8_S b P u w Λ δ + 0.245 * c8_r (log P) * (1 - u - b) := by
  have P0 := h.P0.le
  have u1 := h.u1.le
  have w0 := h.w0.le
  have w1 : w ≤ 1 := le_trans h.wu h.u1.le
  have hr : c8_r (log P) = 0.14 := (c8_r_of h.P0).2.2.1 (by linarith) (by linarith)
  obtain ⟨n1, n2, n3, n4, n5, n6, n7, n8, n9, _⟩ := c8_nodes
  have chord := c8_ch2 (Pl := 0.065) (Pr := 0.075) (P := P) (by norm_num) (by linarith) (by linarith) (by norm_num) (by norm_num) n6 n7
  have tl := c8_q_tan (v := 0.068) w0 w1 (by norm_num) (by norm_num) qZ hQ c8_Q068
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
      have line := c8_tanrow (A := 0.37702) (B := 0.396) tl wc (by norm_num) (by norm_num) w0 (by norm_num)
      norm_num at chord ⊢
      linarith

set_option maxHeartbeats 400000 in
lemma c8_P90 {a b q u w Λ δ P M : ℝ} (h : Adm a b P q u w M) (ha : 0.85 ≤ a) (ha' : a ≤ 0.87) (hb : 0.118 ≤ b)
    (b1 : b ≤ 0.15) (hq34 : 0.34 ≤ q) (qZ : q ≤ 0.423) (hQ : w ≤ 0.13 → q ≤ c8_Q w) (L0 : 0.70 ≤ Λ) (L1 : Λ ≤ 0.856)
    (δ0 : 0 ≤ δ) (hδ : 2 * δ ≤ c8_r (log P) * (1 - u))
    (Pl : 0.075 < P) (Pu : P ≤ 0.09) :
    0.7733 * q - 0.2975 < c8_S b P u w Λ δ ∧
    0.9783 * q - 0.358 + 0.575 * c8_L (log P) ^ 2
      < c8_S b P u w Λ δ + 0.245 * c8_r (log P) * (1 - u - b) := by
  have P0 := h.P0.le
  have u1 := h.u1.le
  have w0 := h.w0.le
  have w1 : w ≤ 1 := le_trans h.wu h.u1.le
  have hr : c8_r (log P) = 0.14 := (c8_r_of h.P0).2.2.1 (by linarith) (by linarith)
  obtain ⟨n1, n2, n3, n4, n5, n6, n7, n8, n9, _⟩ := c8_nodes
  have chord := c8_ch2 (Pl := 0.075) (Pr := 0.090) (P := P) (by norm_num) (by linarith) (by linarith) (by norm_num) (by norm_num) n7 n8
  have tl := c8_q_tan (v := 0.081) w0 w1 (by norm_num) (by norm_num) qZ hQ c8_Q081
  rcases lt_or_ge q 0.39 with d0 | d0
  · have row := c8_row110_34 h ha ha' hb b1 hq34 (by linarith)
    have wc := row.1
    refine c8_case (r := 0.14) (rr := 0.14) (Rl := 0.534) (c := 1.09) (s := 0.35) (gm := 0.46) (row)
      hb b1 P0 u1 w0 h.wu L0 L1 δ0 hr hδ (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) ?_ ?_
    · linarith
    · have wc := row.1
      have cap : q ≤ 0.39 := d0.le
      norm_num at chord ⊢
      linarith
  rcases lt_or_ge q 0.4 with d1 | d1
  · have row := c8_row110_39 h ha ha' hb b1 d0 (by linarith)
    have wc := row.1
    refine c8_case (r := 0.14) (rr := 0.14) (Rl := 0.695) (c := 1.005) (s := 0.417) (gm := 0.602) (row)
      hb b1 P0 u1 w0 h.wu L0 L1 δ0 hr hδ (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) ?_ ?_
    · exact c8_first (c8_q_tan (v := 0.065) w0 w1 (by norm_num) (by norm_num) qZ hQ c8_Q065) wc (by norm_num) (by norm_num) P0
    · have wc := row.1
      have cap : q ≤ 0.4 := d1.le
      norm_num at chord ⊢
      linarith
  · have row := c8_row110_40 h ha ha' hb b1 d1 (by linarith)
    have wc := row.1
    refine c8_case (r := 0.14) (rr := 0.14) (Rl := 0.73) (c := 0.986) (s := 0.433) (gm := 0.644) (row)
      hb b1 P0 u1 w0 h.wu L0 L1 δ0 hr hδ (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) ?_ ?_
    · exact c8_first (c8_q_tan (v := 0.065) w0 w1 (by norm_num) (by norm_num) qZ hQ c8_Q065) wc (by norm_num) (by norm_num) P0
    · have wc := row.1
      have line := c8_tanrow (A := 0.3864) (B := 0.269) tl wc (by norm_num) (by norm_num) w0 (by norm_num)
      norm_num at chord ⊢
      linarith

set_option maxHeartbeats 400000 in
lemma c8_P110 {a b q u w Λ δ P M : ℝ} (h : Adm a b P q u w M) (ha : 0.85 ≤ a) (ha' : a ≤ 0.87) (hb : 0.118 ≤ b)
    (b1 : b ≤ 0.15) (hq34 : 0.34 ≤ q) (qZ : q ≤ 0.423) (hQ : w ≤ 0.13 → q ≤ c8_Q w) (L0 : 0.70 ≤ Λ) (L1 : Λ ≤ 0.856)
    (δ0 : 0 ≤ δ) (hδ : 2 * δ ≤ c8_r (log P) * (1 - u))
    (Pl : 0.09 < P) (Pu : P ≤ 0.11) :
    0.7733 * q - 0.2975 < c8_S b P u w Λ δ ∧
    0.9783 * q - 0.358 + 0.575 * c8_L (log P) ^ 2
      < c8_S b P u w Λ δ + 0.245 * c8_r (log P) * (1 - u - b) := by
  have P0 := h.P0.le
  have u1 := h.u1.le
  have w0 := h.w0.le
  have w1 : w ≤ 1 := le_trans h.wu h.u1.le
  have hr : c8_r (log P) = 0.14 := (c8_r_of h.P0).2.2.1 (by linarith) (by linarith)
  obtain ⟨n1, n2, n3, n4, n5, n6, n7, n8, n9, _⟩ := c8_nodes
  have chord := c8_ch2 (Pl := 0.090) (Pr := 0.110) (P := P) (by norm_num) (by linarith) (by linarith) (by norm_num) (by norm_num) n8 n9
  have tl := c8_q_tan (v := 0.096) w0 w1 (by norm_num) (by norm_num) qZ hQ c8_Q096
  rcases lt_or_ge q 0.39 with d0 | d0
  · have row := c8_row110_34 h ha ha' hb b1 hq34 (by linarith)
    have wc := row.1
    refine c8_case (r := 0.14) (rr := 0.14) (Rl := 0.534) (c := 1.09) (s := 0.35) (gm := 0.46) (row)
      hb b1 P0 u1 w0 h.wu L0 L1 δ0 hr hδ (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) ?_ ?_
    · linarith
    · have wc := row.1
      have cap : q ≤ 0.39 := d0.le
      norm_num at chord ⊢
      linarith
  rcases lt_or_ge q 0.4 with d1 | d1
  · have row := c8_row110_39 h ha ha' hb b1 d0 (by linarith)
    have wc := row.1
    refine c8_case (r := 0.14) (rr := 0.14) (Rl := 0.695) (c := 1.005) (s := 0.417) (gm := 0.602) (row)
      hb b1 P0 u1 w0 h.wu L0 L1 δ0 hr hδ (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) ?_ ?_
    · exact c8_first (c8_q_tan (v := 0.065) w0 w1 (by norm_num) (by norm_num) qZ hQ c8_Q065) wc (by norm_num) (by norm_num) P0
    · have wc := row.1
      have cap : q ≤ 0.4 := d1.le
      norm_num at chord ⊢
      linarith
  · have row := c8_row110_40 h ha ha' hb b1 d1 (by linarith)
    have wc := row.1
    refine c8_case (r := 0.14) (rr := 0.14) (Rl := 0.73) (c := 0.986) (s := 0.433) (gm := 0.644) (row)
      hb b1 P0 u1 w0 h.wu L0 L1 δ0 hr hδ (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) ?_ ?_
    · exact c8_first (c8_q_tan (v := 0.065) w0 w1 (by norm_num) (by norm_num) qZ hQ c8_Q065) wc (by norm_num) (by norm_num) P0
    · have wc := row.1
      have line := c8_tanrow (A := 0.39587) (B := 0.162) tl wc (by norm_num) (by norm_num) w0 (by norm_num)
      norm_num at chord ⊢
      linarith

end
end Smol1
