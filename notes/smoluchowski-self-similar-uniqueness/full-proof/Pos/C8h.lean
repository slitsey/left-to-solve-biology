import Pos.C8g
/-! C8: (4) on all of `q ≥ .34`, by the rows of PAPER.md 4512-4665. -/
open MeasureTheory Set Filter Topology Real Bio.smoluchowski_self_similar_uniqueness
namespace Smol1
noncomputable section


set_option maxHeartbeats 400000 in
lemma c8_P150 {a b q u w Λ δ P M : ℝ} (h : Adm a b P q u w M) (ha : 0.85 ≤ a) (ha' : a ≤ 0.87) (hb : 0.118 ≤ b)
    (b1 : b ≤ 0.15) (hq34 : 0.34 ≤ q) (qZ : q ≤ 0.423) (hQ : w ≤ 0.13 → q ≤ c8_Q w) (L0 : 0.70 ≤ Λ) (L1 : Λ ≤ 0.856)
    (δ0 : 0 ≤ δ) (hδ : 2 * δ ≤ c8_r (log P) * (1 - u))
    (Pl : 0.11 < P) (Pu : P ≤ 0.15) :
    0.7733 * q - 0.2975 < c8_S b P u w Λ δ ∧
    0.9783 * q - 0.358 + 0.575 * c8_L (log P) ^ 2
      < c8_S b P u w Λ δ + 0.245 * c8_r (log P) * (1 - u - b) := by
  have P0 := h.P0.le
  have u1 := h.u1.le
  have w0 := h.w0.le
  have w1 : w ≤ 1 := le_trans h.wu h.u1.le
  have hr : c8_r (log P) = 0.14 := (c8_r_of h.P0).2.2.1 (by linarith) Pu
  have eL : c8_L (log P) = 0.14 * (log 0.110 - log 0.063) + 0.14 * (log P - log 0.110) := by
    rw [c8_L2 (log_le_log (by norm_num) (by linarith)) (log_le_log h.P0 Pu)]; ring
  obtain ⟨_, _, _, _, _, _, _, _, n9, n10⟩ := c8_nodes
  have dec : 0.575 * c8_L (log P) ^ 2 ≤ 0.003503 + 0.34 * (P - 0.110) := by
    have hi := (c8_L_bd (log P)).2
    rw [eL] at hi ⊢
    refine c8_dec (r := 0.14) (P0 := 0.110) (by norm_num) (by norm_num) (by norm_num) (by linarith) ?_ hi n9
    linarith [log_le_log (by norm_num : (0:ℝ) < 0.063) (show (0.063:ℝ) ≤ 0.110 by norm_num)]
  rcases lt_or_ge q 0.39 with d0 | d0
  · have row := c8_row150_34 h ha ha' hb b1 hq34 (by linarith)
    refine c8_case (r := 0.14) (rr := 0.14) (Rl := 0.515) (c := 1.1) (s := 0.34) (gm := 0.42) (row)
      hb b1 P0 u1 w0 h.wu L0 L1 δ0 hr hδ (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) ?_ ?_
    · linarith
    · have cap : q ≤ 0.39 := d0.le
      linarith
  rcases lt_or_ge q 0.41 with d1 | d1
  · have row := c8_row150_39 h ha ha' hb b1 d0 (by linarith)
    refine c8_case (r := 0.14) (rr := 0.14) (Rl := 0.66) (c := 1.03) (s := 0.4) (gm := 0.54) (row)
      hb b1 P0 u1 w0 h.wu L0 L1 δ0 hr hδ (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) ?_ ?_
    · linarith
    · have cap : q ≤ 0.41 := d1.le
      linarith
  · have row := c8_row150_41 h ha ha' hb b1 d1 (by linarith)
    refine c8_case (r := 0.14) (rr := 0.14) (Rl := 0.729) (c := 1) (s := 0.423) (gm := 0.615) (row)
      hb b1 P0 u1 w0 h.wu L0 L1 δ0 hr hδ (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) ?_ ?_
    · linarith
    · have cap : q ≤ 0.423 := qZ
      linarith

set_option maxHeartbeats 400000 in
lemma c8_P200 {a b q u w Λ δ P M : ℝ} (h : Adm a b P q u w M) (ha : 0.85 ≤ a) (ha' : a ≤ 0.87) (hb : 0.118 ≤ b)
    (b1 : b ≤ 0.15) (hq34 : 0.34 ≤ q) (qZ : q ≤ 0.423) (hQ : w ≤ 0.13 → q ≤ c8_Q w) (L0 : 0.70 ≤ Λ) (L1 : Λ ≤ 0.856)
    (δ0 : 0 ≤ δ) (hδ : 2 * δ ≤ c8_r (log P) * (1 - u))
    (Pl : 0.15 < P) (Pu : P < 0.20) :
    0.7733 * q - 0.2975 < c8_S b P u w Λ δ ∧
    0.9783 * q - 0.358 + 0.575 * c8_L (log P) ^ 2
      < c8_S b P u w Λ δ + 0.245 * c8_r (log P) * (1 - u - b) := by
  have P0 := h.P0.le
  have u1 := h.u1.le
  have w0 := h.w0.le
  have w1 : w ≤ 1 := le_trans h.wu h.u1.le
  have hr : c8_r (log P) = 0.085 := (c8_r_of h.P0).2.2.2.1 Pl Pu
  have eL : c8_L (log P) = 0.14 * (log 0.15 - log 0.063) + 0.085 * (log P - log 0.15) := by
    rw [c8_L3 (log_le_log (by norm_num) (by linarith)) (log_le_log h.P0 Pu.le)]
  obtain ⟨_, _, _, _, _, _, _, _, n9, n10⟩ := c8_nodes
  have dec : 0.575 * c8_L (log P) ^ 2 ≤ 0.00849 + 0.34 * (P - 0.15) := by
    have hi := (c8_L_bd (log P)).2
    rw [eL] at hi ⊢
    refine c8_dec (r := 0.085) (P0 := 0.15) (by norm_num) (by norm_num) (by norm_num) (by linarith) ?_ hi n10
    linarith [log_le_log (by norm_num : (0:ℝ) < 0.063) (show (0.063:ℝ) ≤ 0.15 by norm_num)]
  rcases lt_or_ge q 0.39 with d0 | d0
  · have row := (c8_row200 h ha ha' hb b1 hq34 (by linarith)).1
    refine c8_case (r := 0.085) (rr := 0.085) (Rl := 0.512) (c := 1.11) (s := 0.34) (gm := 0.398) (row)
      hb b1 P0 u1 w0 h.wu L0 L1 δ0 hr hδ (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) ?_ ?_
    · linarith
    · have cap : q ≤ 0.39 := d0.le
      linarith
  · have row := (c8_row200 h ha ha' hb b1 hq34 (by linarith)).2 d0
    refine c8_case (r := 0.085) (rr := 0.085) (Rl := 0.639) (c := 1.05) (s := 0.39) (gm := 0.500) (row)
      hb b1 P0 u1 w0 h.wu L0 L1 δ0 hr hδ (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) ?_ ?_
    · linarith
    · have cap : q ≤ 0.423 := qZ
      linarith

set_option maxHeartbeats 400000 in
lemma c8_P10 {a b q u w Λ δ P M : ℝ} (h : Adm a b P q u w M) (ha : 0.85 ≤ a) (ha' : a ≤ 0.87) (hb : 0.118 ≤ b)
    (b1 : b ≤ 0.15) (hq34 : 0.34 ≤ q) (qZ : q ≤ 0.423) (hQ : w ≤ 0.13 → q ≤ c8_Q w) (L0 : 0.70 ≤ Λ) (L1 : Λ ≤ 0.856)
    (δ0 : 0 ≤ δ) (hδ : 2 * δ ≤ c8_r (log P) * (1 - u))
    (Pu : P ≤ 0.010) :
    0.7733 * q - 0.2975 < c8_S b P u w Λ δ ∧
    0.9783 * q - 0.358 + 0.575 * c8_L (log P) ^ 2
      < c8_S b P u w Λ δ + 0.245 * c8_r (log P) * (1 - u - b) := by
  have P0 := h.P0.le
  have u1 := h.u1.le
  have w0 := h.w0.le
  have w1 : w ≤ 1 := le_trans h.wu h.u1.le
  have hr : c8_r (log P) = 0 := (c8_r_of h.P0).1 Pu
  have L2 : c8_L (log P) ^ 2 ≤ 0.040401 := by
    have hi := c8_L_mono (log_le_log h.P0 (show P ≤ 0.010 from Pu))
    rw [c8_L0 (log_le_log h.P0 Pu), c8_L0 le_rfl] at *
    have lo := c8_L_ends.1
    have neg : 0.095 * (log 0.010 - log 0.036) + 0.14 * (log 0.036 - log 0.063) ≤ 0 := by
      linarith [log_le_log (by norm_num : (0:ℝ) < 0.010) (show (0.010:ℝ) ≤ 0.036 by norm_num),
        log_le_log (by norm_num : (0:ℝ) < 0.036) (show (0.036:ℝ) ≤ 0.063 by norm_num)]
    have := pow_le_pow_left₀ (neg_nonneg.2 neg) (neg_le_neg lo) 2
    rw [neg_sq, neg_sq] at this; linarith
  have tl := c8_q_tan (v := 0.01051) w0 w1 (by norm_num) (by norm_num) qZ hQ c8_Q01051
  rcases lt_or_ge q 0.37 with d0 | d0
  · have row := c8_row36_34 h ha ha' hb b1 hq34 (le_trans Pu (by norm_num))
    have wc := row.1
    refine c8_case (r := 0) (rr := 0.095) (Rl := 0.58) (c := 1.051) (s := 0.385) (gm := 0.554) (row)
      hb b1 P0 u1 w0 h.wu L0 L1 δ0 hr hδ (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) ?_ ?_
    · exact c8_first (c8_q_tan (v := 0.065) w0 w1 (by norm_num) (by norm_num) qZ hQ c8_Q065) wc (by norm_num) (by norm_num) P0
    · have wc' : w ≤ 1.051 * P := by linarith
      norm_num at tl ⊢
      linarith
  rcases lt_or_ge q 0.38 with d1 | d1
  · have row := c8_row36_37 h ha ha' hb b1 d0 (le_trans Pu (by norm_num))
    have wc := row.1
    refine c8_case (r := 0) (rr := 0.095) (Rl := 0.69) (c := 1) (s := 0.429) (gm := 0.659) (row)
      hb b1 P0 u1 w0 h.wu L0 L1 δ0 hr hδ (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) ?_ ?_
    · exact c8_first (c8_q_tan (v := 0.065) w0 w1 (by norm_num) (by norm_num) qZ hQ c8_Q065) wc (by norm_num) (by norm_num) P0
    · have wc' : w ≤ 1.051 * P := by linarith
      norm_num at tl ⊢
      linarith
  · have row := c8_row36_38 h ha ha' hb b1 d1 (le_trans Pu (by norm_num))
    have wc := row.1
    refine c8_case (r := 0) (rr := 0.095) (Rl := 0.72) (c := 0.977) (s := 0.447) (gm := 0.688) (row)
      hb b1 P0 u1 w0 h.wu L0 L1 δ0 hr hδ (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) ?_ ?_
    · exact c8_first (c8_q_tan (v := 0.065) w0 w1 (by norm_num) (by norm_num) qZ hQ c8_Q065) wc (by norm_num) (by norm_num) P0
    · have wc' : w ≤ 1.051 * P := by linarith
      norm_num at tl ⊢
      linarith

set_option maxHeartbeats 400000 in
/-- (4), all slopes (`P < .20`) -/
lemma c8_small {a b q u w Λ δ P M : ℝ} (h : Adm a b P q u w M) (ha : 0.85 ≤ a) (ha' : a ≤ 0.87) (hb : 0.118 ≤ b)
    (b1 : b ≤ 0.15) (hq34 : 0.34 ≤ q) (qZ : q ≤ 0.423) (hQ : w ≤ 0.13 → q ≤ c8_Q w) (L0 : 0.70 ≤ Λ) (L1 : Λ ≤ 0.856)
    (δ0 : 0 ≤ δ) (hδ : 2 * δ ≤ c8_r (log P) * (1 - u)) (P20 : P < 0.20) :
    0.7733 * q - 0.2975 < c8_S b P u w Λ δ ∧
    0.9783 * q - 0.358 + 0.575 * c8_L (log P) ^ 2
      < c8_S b P u w Λ δ + 0.245 * c8_r (log P) * (1 - u - b) := by
  rcases le_or_gt P 0.010 with c1 | c1
  · exact c8_P10 h ha ha' hb b1 hq34 qZ hQ L0 L1 δ0 hδ (by linarith)
  rcases le_or_gt P 0.018 with c2 | c2
  · exact c8_P18 h ha ha' hb b1 hq34 qZ hQ L0 L1 δ0 hδ (by linarith) (by linarith)
  rcases le_or_gt P 0.026 with c3 | c3
  · exact c8_P26 h ha ha' hb b1 hq34 qZ hQ L0 L1 δ0 hδ (by linarith) (by linarith)
  rcases le_or_gt P 0.036 with c4 | c4
  · exact c8_P36 h ha ha' hb b1 hq34 qZ hQ L0 L1 δ0 hδ (by linarith) (by linarith)
  rcases le_or_gt P 0.05 with c5 | c5
  · exact c8_P50 h ha ha' hb b1 hq34 qZ hQ L0 L1 δ0 hδ (by linarith) (by linarith)
  rcases le_or_gt P 0.065 with c6 | c6
  · exact c8_P65 h ha ha' hb b1 hq34 qZ hQ L0 L1 δ0 hδ (by linarith) (by linarith)
  rcases le_or_gt P 0.075 with c7 | c7
  · exact c8_P75 h ha ha' hb b1 hq34 qZ hQ L0 L1 δ0 hδ (by linarith) (by linarith)
  rcases le_or_gt P 0.09 with c8 | c8
  · exact c8_P90 h ha ha' hb b1 hq34 qZ hQ L0 L1 δ0 hδ (by linarith) (by linarith)
  rcases le_or_gt P 0.11 with c9 | c9
  · exact c8_P110 h ha ha' hb b1 hq34 qZ hQ L0 L1 δ0 hδ (by linarith) (by linarith)
  rcases le_or_gt P 0.15 with c10 | c10
  · exact c8_P150 h ha ha' hb b1 hq34 qZ hQ L0 L1 δ0 hδ (by linarith) (by linarith)
  exact c8_P200 h ha ha' hb b1 hq34 qZ hQ L0 L1 δ0 hδ (by linarith) P20

end
end Smol1
