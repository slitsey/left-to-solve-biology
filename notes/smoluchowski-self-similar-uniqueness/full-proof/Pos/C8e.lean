import Pos.C8d
import Pos.C8L
import Pos.C8c
/-! C8, part e: the two signs (4) (PAPER.md 4476-4479, 4569-4665). -/
open MeasureTheory Set Filter Topology Real Bio.smoluchowski_self_similar_uniqueness
namespace Smol1
noncomputable section

/-! ## values of `r` -/
lemma c8_r_of {P : ℝ} (P0 : 0 < P) :
    (P ≤ 0.010 → c8_r (log P) = 0) ∧ (0.010 < P → P ≤ 0.036 → c8_r (log P) = 0.095) ∧
    (0.036 < P → P ≤ 0.15 → c8_r (log P) = 0.14) ∧ (0.15 < P → P < 0.20 → c8_r (log P) = 0.085) ∧
    (0.20 ≤ P → c8_r (log P) = 0) := by
  have le : ∀ c : ℝ, 0 < c → P ≤ c → log P ≤ log c := fun c _ h => log_le_log P0 h
  have nle : ∀ c : ℝ, 0 < c → c < P → ¬ log P ≤ log c := fun c c0 h => not_le.2 (log_lt_log c0 h)
  unfold c8_r
  refine ⟨fun h => ?_, fun h h' => ?_, fun h h' => ?_, fun h h' => ?_, fun h => ?_⟩
  · rw [if_pos (le _ (by norm_num) h)]
  · rw [if_neg (nle _ (by norm_num) h), if_pos (le _ (by norm_num) h')]
  · rw [if_neg (nle _ (by norm_num) (by linarith)), if_neg (nle _ (by norm_num) h), if_pos (le _ (by norm_num) h')]
  · rw [if_neg (nle _ (by norm_num) (by linarith)), if_neg (nle _ (by norm_num) (by linarith)),
      if_neg (nle _ (by norm_num) h), if_pos (log_lt_log P0 h')]
  · rw [if_neg (nle _ (by norm_num) (by linarith)), if_neg (nle _ (by norm_num) (by linarith)),
      if_neg (nle _ (by norm_num) (by linarith)), if_neg (not_lt.2 (log_le_log (by norm_num) h))]

/-! ## the chords of `.575 L²` -/
lemma c8_chord {r κ Pl Pr Bl Br P : ℝ} (Pl0 : 0 < Pl) (l : Pl ≤ P) (u : P ≤ Pr) (lr : Pl < Pr) (r0 : 0 ≤ r)
    (hL : r * log Pr + κ ≤ r) (hl : 0.575 * (r * log Pl + κ) ^ 2 ≤ Bl) (hr : 0.575 * (r * log Pr + κ) ^ 2 ≤ Br) :
    0.575 * (r * log P + κ) ^ 2 ≤ Bl + (Br - Bl) * (P - Pl) / (Pr - Pl) := by
  have cv : ConvexOn ℝ (Icc Pl Pr) (fun x => (r * log x + κ) ^ 2) := by
    have pos : ∀ x ∈ Icc Pl Pr, 0 < x := fun x hx => Pl0.trans_le hx.1
    have d1 : ∀ x : ℝ, 0 < x → HasDerivAt (fun x => (r * log x + κ) ^ 2) (2 * r * (r * log x + κ) / x) x := by
      intro x x0
      refine ((((hasDerivAt_log x0.ne').const_mul r).add_const κ).pow 2).congr_deriv ?_
      push_cast; ring
    have d2 : ∀ x : ℝ, 0 < x → HasDerivAt (fun x => 2 * r * (r * log x + κ) / x)
        (2 * r * (r - (r * log x + κ)) / x ^ 2) x := by
      intro x x0
      refine (((((hasDerivAt_log x0.ne').const_mul r).add_const κ).const_mul (2 * r)).div (hasDerivAt_id x)
        x0.ne').congr_deriv ?_
      simp only [id]; field_simp <;> ring
    refine convexOn_of_hasDerivWithinAt2_nonneg (f' := fun x => 2 * r * (r * log x + κ) / x)
      (f'' := fun x => 2 * r * (r - (r * log x + κ)) / x ^ 2) (convex_Icc _ _)
      (fun x hx => (d1 x (pos x hx)).continuousAt.continuousWithinAt)
      (fun x hx => (d1 x (pos x (interior_subset hx))).hasDerivWithinAt)
      (fun x hx => (d2 x (pos x (interior_subset hx))).hasDerivWithinAt) (fun x hx => ?_)
    have x0 := pos x (interior_subset hx)
    have := (interior_subset hx : x ∈ Icc Pl Pr).2
    have m := mul_le_mul_of_nonneg_left (log_le_log x0 this) r0
    exact div_nonneg (mul_nonneg (by linarith) (by linarith)) (sq_nonneg _)
  have w : 0 < Pr - Pl := by linarith
  set s := (P - Pl) / (Pr - Pl) with hs
  have s0 : 0 ≤ s := div_nonneg (by linarith) w.le
  have s1 : s ≤ 1 := (div_le_one w).2 (by linarith)
  have h := cv.2 (left_mem_Icc.2 lr.le) (right_mem_Icc.2 lr.le) (show 0 ≤ 1 - s by linarith) s0 (by ring)
  have e : (1 - s) • Pl + s • Pr = P := by
    simp only [smul_eq_mul, hs]; field_simp; ring
  rw [e] at h
  simp only [smul_eq_mul] at h
  rw [mul_div_assoc, ← hs]
  have a := mul_le_mul_of_nonneg_left hl (show 0 ≤ 1 - s by linarith)
  have b := mul_le_mul_of_nonneg_left hr s0
  linarith

/-! ## `L` at the nodes -/
lemma c8_node {L lo hi B : ℝ} (l : lo ≤ L) (u : L ≤ hi) (hlo : 0.575 * lo ^ 2 ≤ B) (hhi : 0.575 * hi ^ 2 ≤ B) :
    0.575 * L ^ 2 ≤ B := by
  rcases le_total 0 L with h | h
  · exact le_trans (by have := pow_le_pow_left₀ h u 2; linarith) hhi
  · have := pow_le_pow_left₀ (show 0 ≤ -L by linarith) (show -L ≤ -lo by linarith) 2
    rw [neg_sq, neg_sq] at this
    exact le_trans (by linarith) hlo

lemma c8_ser {y lo hi : ℝ} (h0 : 0 ≤ y) (h1 : y < 1)
    (l : lo ≤ (∑ i ∈ Finset.range 12, y ^ (i + 1) / (i + 1)) - y ^ 13 / (1 - y))
    (u : (∑ i ∈ Finset.range 12, y ^ (i + 1) / (i + 1)) + y ^ 13 / (1 - y) ≤ hi) :
    lo ≤ -log (1 - y) ∧ -log (1 - y) ≤ hi := by
  have h := abs_log_sub_add_sum_range_le (x := y) (by rw [abs_of_nonneg h0]; exact h1) 12
  rw [abs_of_nonneg h0, abs_le] at h
  constructor <;> linarith [h.1, h.2]

lemma c8_ser' {y lo hi : ℝ} (h0 : 0 ≤ y) (h1 : y < 1)
    (H : lo ≤ y + y ^ 2 / 2 + y ^ 3 / 3 + y ^ 4 / 4 + y ^ 5 / 5 + y ^ 6 / 6 + y ^ 7 / 7 + y ^ 8 / 8 + y ^ 9 / 9
        + y ^ 10 / 10 + y ^ 11 / 11 + y ^ 12 / 12 - y ^ 13 / (1 - y) ∧
      y + y ^ 2 / 2 + y ^ 3 / 3 + y ^ 4 / 4 + y ^ 5 / 5 + y ^ 6 / 6 + y ^ 7 / 7 + y ^ 8 / 8 + y ^ 9 / 9
        + y ^ 10 / 10 + y ^ 11 / 11 + y ^ 12 / 12 + y ^ 13 / (1 - y) ≤ hi) :
    lo ≤ -log (1 - y) ∧ -log (1 - y) ≤ hi := by
  have e : ∑ i ∈ Finset.range 12, y ^ (i + 1) / (i + 1)
      = y + y ^ 2 / 2 + y ^ 3 / 3 + y ^ 4 / 4 + y ^ 5 / 5 + y ^ 6 / 6 + y ^ 7 / 7 + y ^ 8 / 8 + y ^ 9 / 9
        + y ^ 10 / 10 + y ^ 11 / 11 + y ^ 12 / 12 := by
    simp only [Finset.sum_range_succ, Finset.sum_range_zero]; norm_num
  exact c8_ser h0 h1 (H.1.trans_eq (by rw [e])) (le_of_eq_of_le (by rw [e]) H.2)

/-- the logarithms used at the nodes -/
lemma c8_logs :
    (-0.8266786 ≤ log 0.036 - log 0.063 - 0 ∨ True) ∧
    (log 0.036 - log 0.063 = -log 2 + -log (1 - 0.125)) ∧
    (log 0.018 - log 0.036 = -log 2) ∧
    (log 0.010 - log 0.036 = -(2 * log 2) + -log (1 - 0.1)) ∧
    (log 0.026 - log 0.036 = log (1 - 5/18)) ∧
    (log 0.050 - log 0.063 = log (1 - 13/63)) ∧
    (log 0.065 - log 0.063 = -log (1 - 2/65)) ∧
    (log 0.075 - log 0.063 = -log (1 - 4/25)) ∧
    (log 0.090 - log 0.063 = -log (1 - 3/10)) ∧
    (log 0.110 - log 0.063 = log 2 + log (1 - 8/63)) ∧
    (log 0.15 - log 0.063 = log 2 + -log (1 - 0.16)) ∧
    (log 0.20 - log 0.15 = -log (1 - 0.25)) := by
  have k : ∀ x y z : ℝ, 0 < x → 0 < y → x / y = z → log x - log y = log z := fun x y z x0 y0 e => by
    rw [← e, log_div x0.ne' y0.ne']
  have inv : ∀ x y z : ℝ, 0 < x → 0 < y → x / y = z⁻¹ → log x - log y = -log z := fun x y z x0 y0 e => by
    rw [← log_div x0.ne' y0.ne', e, log_inv]
  refine ⟨Or.inr trivial, ?_, ?_, ?_, k _ _ _ (by norm_num) (by norm_num) (by norm_num),
    k _ _ _ (by norm_num) (by norm_num) (by norm_num), inv _ _ _ (by norm_num) (by norm_num) (by norm_num),
    inv _ _ _ (by norm_num) (by norm_num) (by norm_num), inv _ _ _ (by norm_num) (by norm_num) (by norm_num), ?_, ?_,
    inv _ _ _ (by norm_num) (by norm_num) (by norm_num)⟩
  · rw [← log_div (by norm_num) (by norm_num), show (0.036:ℝ) / 0.063 = 2⁻¹ * (1 - 0.125)⁻¹ by norm_num,
      log_mul (by norm_num) (by norm_num), log_inv, log_inv]
  · exact inv _ _ _ (by norm_num) (by norm_num) (by norm_num)
  · rw [← log_div (by norm_num) (by norm_num), show (0.010:ℝ) / 0.036 = (2 ^ 2)⁻¹ * (1 - 0.1)⁻¹ by norm_num,
      log_mul (by norm_num) (by norm_num), log_inv, log_inv, log_pow]
    push_cast; ring
  · rw [← log_mul two_ne_zero (by norm_num)]
    exact k _ _ _ (by norm_num) (by norm_num) (by norm_num)
  · rw [← log_div (by norm_num) (by norm_num), show (0.15:ℝ) / 0.063 = 2 * (1 - 0.16)⁻¹ by norm_num,
      log_mul (by norm_num) (by norm_num), log_inv]

/-- `.575 L²` at the nodes of the chords, and at `.15` -/
lemma c8_nodes :
    0.575 * (0.095 * (log 0.010 - log 0.036) + 0.14 * (log 0.036 - log 0.063)) ^ 2 ≤ 0.02301 ∧
    0.575 * (0.095 * (log 0.018 - log 0.036) + 0.14 * (log 0.036 - log 0.063)) ^ 2 ≤ 0.01196 ∧
    0.575 * (0.095 * (log 0.026 - log 0.036) + 0.14 * (log 0.036 - log 0.063)) ^ 2 ≤ 0.00687 ∧
    0.575 * (0.14 * (log 0.036 - log 0.063)) ^ 2 ≤ 0.00353 ∧
    0.575 * (0.14 * (log 0.050 - log 0.063)) ^ 2 ≤ 0.00061 ∧
    0.575 * (0.14 * (log 0.065 - log 0.063)) ^ 2 ≤ 0.000012 ∧
    0.575 * (0.14 * (log 0.075 - log 0.063)) ^ 2 ≤ 0.000344 ∧
    0.575 * (0.14 * (log 0.090 - log 0.063)) ^ 2 ≤ 0.001435 ∧
    0.575 * (0.14 * (log 0.110 - log 0.063)) ^ 2 ≤ 0.003503 ∧
    0.575 * (0.14 * (log 0.15 - log 0.063)) ^ 2 ≤ 0.00849 := by
  obtain ⟨_, e36, e18, e10, e26, e50, e65, e75, e90, e110, e150, _⟩ := c8_logs
  have t : 0.6931471 ≤ log 2 ∧ log 2 ≤ 0.6931473 :=
    ⟨by linarith [Real.log_two_gt_d9], by linarith [Real.log_two_lt_d9]⟩
  have s125 := c8_ser' (y := 0.125) (lo := 0.1335313) (hi := 0.1335315) (by norm_num) (by norm_num) (by norm_num)
  have s10 := c8_ser' (y := 0.1) (lo := 0.1053604) (hi := 0.1053606) (by norm_num) (by norm_num) (by norm_num)
  have s26 := c8_ser' (y := 5/18) (lo := 0.3254223) (hi := 0.3254226) (by norm_num) (by norm_num) (by norm_num)
  have s50 := c8_ser' (y := 13/63) (lo := 0.2311116) (hi := 0.2311119) (by norm_num) (by norm_num) (by norm_num)
  have s65 := c8_ser' (y := 2/65) (lo := 0.0312524) (hi := 0.0312526) (by norm_num) (by norm_num) (by norm_num)
  have s75 := c8_ser' (y := 4/25) (lo := 0.1743533) (hi := 0.1743535) (by norm_num) (by norm_num) (by norm_num)
  have s90 := c8_ser' (y := 3/10) (lo := 0.3566746) (hi := 0.3566753) (by norm_num) (by norm_num) (by norm_num)
  have s110 := c8_ser' (y := 8/63) (lo := 0.1358015) (hi := 0.1358017) (by norm_num) (by norm_num) (by norm_num)
  have s150 := c8_ser' (y := 0.16) (lo := 0.1743533) (hi := 0.1743535) (by norm_num) (by norm_num) (by norm_num)
  rw [e36, e18, e10, e26, e50, e65, e75, e90, e110, e150]
  have k26 : log (1 - 5/18) = -(-log (1 - 5/18)) := by ring
  have k50 : log (1 - 13/63) = -(-log (1 - 13/63)) := by ring
  have k110 : log (1 - 8/63) = -(-log (1 - 8/63)) := by ring
  rw [k26, k50, k110]
  generalize -log (1 - 0.125) = a at *
  generalize -log (1 - 0.1) = b at *
  generalize -log (1 - 5/18) = c at *
  generalize -log (1 - 13/63) = d at *
  generalize -log (1 - 2/65) = e at *
  generalize -log (1 - 4/25) = f at *
  generalize -log (1 - 3/10) = g at *
  generalize -log (1 - 8/63) = h at *
  generalize -log (1 - 0.16) = i at *
  generalize log 2 = l at *
  obtain ⟨t1, t2⟩ := t
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · refine c8_node (lo := -0.2000352) (hi := -0.2000347) ?_ ?_ (by norm_num) (by norm_num) <;> linarith [s125.1, s125.2, s10.1, s10.2]
  · refine c8_node (lo := -0.1441960) (hi := -0.1441945) ?_ ?_ (by norm_num) (by norm_num) <;> linarith [s125.1, s125.2]
  · refine c8_node (lo := -0.1092620) (hi := -0.1092605) ?_ ?_ (by norm_num) (by norm_num) <;> linarith [s125.1, s125.2, s26.1, s26.2]
  · refine c8_node (lo := -0.0783500) (hi := -0.0783460) ?_ ?_ (by norm_num) (by norm_num) <;> linarith [s125.1, s125.2]
  · refine c8_node (lo := -0.0323560) (hi := -0.0323550) ?_ ?_ (by norm_num) (by norm_num) <;> linarith [s50.1, s50.2]
  · refine c8_node (lo := 0.0043750) (hi := 0.0043760) ?_ ?_ (by norm_num) (by norm_num) <;> linarith [s65.1, s65.2]
  · refine c8_node (lo := 0.0244090) (hi := 0.0244100) ?_ ?_ (by norm_num) (by norm_num) <;> linarith [s75.1, s75.2]
  · refine c8_node (lo := 0.0499340) (hi := 0.0499350) ?_ ?_ (by norm_num) (by norm_num) <;> linarith [s90.1, s90.2]
  · refine c8_node (lo := 0.0780270) (hi := 0.0780290) ?_ ?_ (by norm_num) (by norm_num) <;> linarith [s110.1, s110.2]
  · refine c8_node (lo := 0.1214500) (hi := 0.1214510) ?_ ?_ (by norm_num) (by norm_num) <;> linarith [s150.1, s150.2]

/-! ## the chords on `(.010, .110]` -/
lemma c8_ch1 {Pl Pr Bl Br P : ℝ} (Pl0 : 0.010 ≤ Pl) (l : Pl ≤ P) (u : P ≤ Pr) (lr : Pl < Pr) (Pr1 : Pr ≤ 0.036)
    (hl : 0.575 * (0.095 * (log Pl - log 0.036) + 0.14 * (log 0.036 - log 0.063)) ^ 2 ≤ Bl)
    (hr : 0.575 * (0.095 * (log Pr - log 0.036) + 0.14 * (log 0.036 - log 0.063)) ^ 2 ≤ Br) :
    0.575 * c8_L (log P) ^ 2 ≤ Bl + (Br - Bl) * (P - Pl) / (Pr - Pl) := by
  have P0 : 0 < P := by linarith
  have e : ∀ x : ℝ, 0.095 * (log x - log 0.036) + 0.14 * (log 0.036 - log 0.063)
      = 0.095 * log x + (0.14 * (log 0.036 - log 0.063) - 0.095 * log 0.036) := fun x => by ring
  rw [c8_L1 (log_le_log (by norm_num) (by linarith)) (log_le_log P0 (by linarith)), e]
  rw [e] at hl hr
  refine c8_chord (by linarith) l u lr (by norm_num) ?_ hl hr
  rw [← e]
  have h1 : log Pr ≤ log 0.036 := log_le_log (by linarith) Pr1
  have h2 : log 0.036 ≤ log 0.063 := log_le_log (by norm_num) (by norm_num)
  linarith

lemma c8_ch2 {Pl Pr Bl Br P : ℝ} (Pl0 : 0.036 ≤ Pl) (l : Pl ≤ P) (u : P ≤ Pr) (lr : Pl < Pr) (Pr1 : Pr ≤ 0.15)
    (hl : 0.575 * (0.14 * (log Pl - log 0.063)) ^ 2 ≤ Bl) (hr : 0.575 * (0.14 * (log Pr - log 0.063)) ^ 2 ≤ Br) :
    0.575 * c8_L (log P) ^ 2 ≤ Bl + (Br - Bl) * (P - Pl) / (Pr - Pl) := by
  have P0 : 0 < P := by linarith
  have e : ∀ x : ℝ, 0.14 * (log x - log 0.063) = 0.14 * log x + (-(0.14 * log 0.063)) := fun x => by ring
  rw [c8_L2 (log_le_log (by norm_num) (by linarith)) (log_le_log P0 (by linarith)), e]
  rw [e] at hl hr
  refine c8_chord (by linarith) l u lr (by norm_num) ?_ hl hr
  rw [← e]
  have h1 : log Pr - log 0.063 ≤ 1 := by
    have h := log_le_sub_one_of_pos (show 0 < Pr / 0.063 by apply div_pos (by linarith); norm_num)
    rw [log_div (by linarith) (by norm_num)] at h
    have : Pr / 0.063 ≤ 2.4 := by rw [div_le_iff₀ (by norm_num)]; linarith
    have : log Pr - log 0.063 ≤ log 2.4 := by
      rw [← log_div (by linarith) (by norm_num)]
      exact log_le_log (by apply div_pos (by linarith); norm_num) this
    have : log (2.4:ℝ) ≤ 1 := by
      rw [log_le_iff_le_exp (by norm_num)]; linarith [Real.exp_one_gt_d9]
    linarith
  linarith

/-- `.575 L²` on `[.110, .20)`: slope below `.34` -/
lemma c8_dec {r P0 P B L0 : ℝ} (r0 : 0 ≤ r) (r1 : r ≤ 0.14) (P00 : 0.110 ≤ P0) (l : P0 ≤ P)
    (hL0 : 0 ≤ L0) (hL : L0 + r * (log P - log P0) ≤ 0.147) (hB : 0.575 * L0 ^ 2 ≤ B) :
    0.575 * (L0 + r * (log P - log P0)) ^ 2 ≤ B + 0.34 * (P - P0) := by
  have p0 : 0 < P0 := by linarith
  have P0' : 0 < P := by linarith
  have d0 : 0 ≤ log P - log P0 := by linarith [log_le_log p0 l]
  have d1 : log P - log P0 ≤ (P - P0) / 0.110 := by
    have h := log_le_sub_one_of_pos (div_pos P0' p0)
    rw [log_div P0'.ne' p0.ne', div_sub_one p0.ne'] at h
    exact h.trans (div_le_div_of_nonneg_left (by linarith) (by norm_num) P00)
  set D := r * (log P - log P0) with hD
  have D0 : 0 ≤ D := mul_nonneg r0 d0
  have D1 : D ≤ 0.14 * ((P - P0) / 0.110) := mul_le_mul r1 d1 d0 (by norm_num)
  have m := mul_le_mul_of_nonneg_left (show 2 * L0 + D ≤ 0.294 by linarith) D0
  have e : (L0 + D) ^ 2 = L0 ^ 2 + D * (2 * L0 + D) := by ring
  rw [e]
  have e2 : 0.14 * ((P - P0) / 0.110) = (14/11) * (P - P0) := by ring
  nlinarith only [m, D1, e2, hB, l]

/-! ## the two signs from a slope bound -/
/-- `S ≥ sP` and the two scalar comparisons give (4) -/
lemma c8_two {b u q P S L r s gl : ℝ} (hS : s * P ≤ S) (r0 : 0 ≤ r) (b1 : b ≤ 0.15) (g : gl ≤ 1 - u)
    (h1 : 0.7733 * q - 0.2975 < s * P)
    (h2 : 0.9783 * q + 0.575 * L ^ 2 < s * P + (0.358 + 0.245 * r * (gl - 0.15))) :
    0.7733 * q - 0.2975 < S ∧ 0.9783 * q - 0.358 + 0.575 * L ^ 2 < S + 0.245 * r * (1 - u - b) := by
  have := mul_le_mul_of_nonneg_left (show gl - 0.15 ≤ 1 - u - b by linarith) (show 0 ≤ 0.245 * r by linarith)
  constructor
  · linarith
  · linarith

/-- the first comparison through the tangent at `.065` -/
lemma c8_first {q w c P s : ℝ} (hq : q ≤ 0.4117 / (1 - 0.065) * (0.87 + (0.13 - 0.065) / 0.065 * w))
    (wc : w ≤ c * P) (hs : 0.345 * c ≤ s) (c0 : 0 ≤ c) (P0 : 0 ≤ P) : 0.7733 * q - 0.2975 < s * P := by
  have := mul_le_mul_of_nonneg_right hs P0
  have := mul_nonneg c0 P0
  norm_num at hq
  linarith

/-! ## `P ≥ .20` -/
lemma c8_big {a b P q u w M Λ δ : ℝ} (h : Adm a b P q u w M) (ha : 0.85 ≤ a) (ha' : a ≤ 0.87) (hb : 0.118 ≤ b)
    (b1 : b ≤ 0.15) (hq : 0.34 ≤ q) (qZ : q ≤ 0.423) (hP : 0.20 ≤ P) (L0 : 0.70 ≤ Λ) (L1 : Λ ≤ 0.856) (δ0 : 0 ≤ δ)
    (hδ : 2 * δ ≤ 0 * (1 - u)) :
    0.7733 * q - 0.2975 < c8_S b P u w Λ δ ∧
    0.9783 * q - 0.358 + 0.575 * c8_L (log P) ^ 2 < c8_S b P u w Λ δ := by
  have P0 := h.P0
  have u1 := h.u1.le
  have w0 := h.w0.le
  have w121 := c8_w121 h ha ha' hb b1 hq
  have b0 : 0 ≤ b := by linarith
  have w1 : 0 < 1 - w := by linarith [h.wu, h.u1]
  have g0 : 0 ≤ 1 - u := by linarith
  have n0 : 0 ≤ 1 - a := by linarith
  have LB : 0.575 * c8_L (log P) ^ 2 ≤ 0.012426 := by
    have hi := (c8_L_bd (log P)).2
    have lo : 0 ≤ c8_L (log P) := by
      have m := c8_L_mono (log_le_log (by norm_num : (0:ℝ) < 0.15) (show 0.15 ≤ P by linarith))
      have a := c8_L3 (y := log 0.15) le_rfl c8_l34
      have c : 0 ≤ log 0.15 - log 0.063 := by
        linarith [log_le_log (by norm_num : (0:ℝ) < 0.063) (show (0.063:ℝ) ≤ 0.15 by norm_num)]
      linarith
    have := pow_le_pow_left₀ lo hi 2
    linarith
  -- it suffices to bound `S` from below by `.069`
  have fin : 0.069 < c8_S b P u w Λ δ → 0.7733 * q - 0.2975 < c8_S b P u w Λ δ ∧
      0.9783 * q - 0.358 + 0.575 * c8_L (log P) ^ 2 < c8_S b P u w Λ δ := fun h => by
    constructor <;> linarith
  rcases le_total 0.30 P with c | c
  · refine fin ?_
    have Mn : M ^ (1 - a) ≤ 1.232 := by
      refine (rpow_le_rpow h.M0.le (le_max_right 1 M) n0).trans ?_
      exact c8_pow3 n0 (by linarith) h.M4 (by norm_num) (by norm_num) (by norm_num)
    have R : 0.38 * (1 - w) ≤ 1 - u := c8_Rstep (ql := 0.34) h (by norm_num) hq Mn (by norm_num)
    have k := c8_S5 (b := b) (P := P) (u := u) (w := w) (Λ := Λ) (δ := δ) (r := 0) (rr := 0) (Rl := 0.38) (c := 1.21)
      (s := 0.285) hb b1 P0.le u1 w0 h.wu L0 L1 δ0 hδ le_rfl le_rfl zero_le_one R (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) w121 (by norm_num)
    linarith
  have Mb : max 1 M ^ b ≤ 1.232 := c8_M4 h b0 b1
  have M147 : M ≤ 1.47 := by
    have M3 := h.M3
    have m1 : P * max 1 M ^ b ≤ 1.232 * P := by
      rw [mul_comm 1.232]; exact mul_le_mul_of_nonneg_left Mb P0.le
    set R := (1 - u) / (1 - w) with hR
    have R0 : 0 ≤ R := div_nonneg g0 w1.le
    have R1 : R ≤ 1 := by rw [hR, div_le_one w1]; linarith [h.wu]
    have m3 : (1 + P * max 1 M ^ b - 2 * (1 - w)) * R ≤ max (3.652 * P - 1) 0 * R :=
      mul_le_mul_of_nonneg_right (le_trans (by linarith) (le_max_left _ _)) R0
    have m4 : max (3.652 * P - 1) 0 * R ≤ max (3.652 * P - 1) 0 * 1 :=
      mul_le_mul_of_nonneg_left R1 (le_max_right _ _)
    have m5 : max (3.652 * P - 1) 0 ≤ 0.0956 := max_le (by linarith) (by norm_num)
    linarith
  have Mn : M ^ (1 - a) ≤ 1.06 := by
    refine (rpow_le_rpow h.M0.le (le_max_right 1 M) n0).trans ?_
    exact c8_pow3 n0 (by linarith) M147 (by norm_num) (by norm_num) (by norm_num)
  have w30 : w ≤ 0.363 := by linarith
  have R : 0.47 * (1 - w) ≤ 1 - u := c8_Rstep (ql := 0.34) h (by norm_num) hq Mn (by norm_num)
  have g299 : 0.299 ≤ 1 - u := by linarith
  rcases le_total q 0.39 with d | d
  · have wc : w ≤ 1.14 * P := c8_w (gs := 0.299) (ql := 0.34) h ha ha' hb b1 (by norm_num) hq g299 (by norm_num)
      (by norm_num) (Or.inl ⟨by norm_num, by norm_num⟩)
    have k := c8_S5 (b := b) (P := P) (u := u) (w := w) (Λ := Λ) (δ := δ) (r := 0) (rr := 0) (Rl := 0.47) (c := 1.14)
      (s := 0.33) hb b1 P0.le u1 w0 h.wu L0 L1 δ0 hδ le_rfl le_rfl zero_le_one R (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) wc (by norm_num)
    constructor <;> linarith
  · refine fin ?_
    have R' : 0.58 * (1 - w) ≤ 1 - u := c8_Rstep (ql := 0.39) h (by norm_num) d Mn (by norm_num)
    have g36 : 0.36 ≤ 1 - u := by linarith
    have wc : w ≤ 1.10 * P := c8_w (gs := 0.36) (ql := 0.39) h ha ha' hb b1 (by norm_num) d g36 (by norm_num)
      (by norm_num) (Or.inl ⟨by norm_num, by norm_num⟩)
    have k := c8_S5 (b := b) (P := P) (u := u) (w := w) (Λ := Λ) (δ := δ) (r := 0) (rr := 0) (Rl := 0.58) (c := 1.10)
      (s := 0.37) hb b1 P0.le u1 w0 h.wu L0 L1 δ0 hδ le_rfl le_rfl zero_le_one R' (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) wc (by norm_num)
    linarith

end
end Smol1
