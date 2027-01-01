import Pos.BothScalar
/-! C8: the correction `B(P) = λ L(P)` (PAPER.md 4353-4357). -/
open MeasureTheory Set Filter Topology Real Bio.smoluchowski_self_similar_uniqueness
namespace Smol1
noncomputable section

/-- `L` as a function of `y = log P`: slopes `.095`, `.14`, `.085`, constant outside -/
def c8_L (y : ℝ) : ℝ :=
  0.095 * max (log 0.010) (min (log 0.036) y) + 0.14 * max (log 0.036) (min (log 0.15) y)
    + 0.085 * max (log 0.15) (min (log 0.20) y) - (0.14 * log 0.063 + 0.095 * log 0.036 + 0.085 * log 0.15)

/-- the slope of `L`; at a corner the slope of the piece ending there -/
def c8_r (y : ℝ) : ℝ :=
  if y ≤ log 0.010 then 0 else if y ≤ log 0.036 then 0.095 else if y ≤ log 0.15 then 0.14
    else if y < log 0.20 then 0.085 else 0

def c8_const (k : ℝ) : Corr where
  B := fun _ => k
  β := fun _ => 0
  K := ∅
  Bb := |k|
  cK := countable_empty
  bB := fun _ => le_rfl
  lip := fun x y => by rw [sub_self, abs_zero]; exact mul_nonneg (abs_nonneg _) (abs_nonneg _)
  mβ := measurable_const
  bβ := fun _ => by rw [abs_zero]; exact abs_nonneg _
  dB := fun y _ => hasDerivAt_const y k

lemma c8_l12 : log 0.010 ≤ log 0.036 := log_le_log (by norm_num) (by norm_num)
lemma c8_l23 : log 0.036 ≤ log 0.15 := log_le_log (by norm_num) (by norm_num)
lemma c8_l34 : log 0.15 ≤ log 0.20 := log_le_log (by norm_num) (by norm_num)

def c8_base (l : ℝ) : Corr :=
  Corr.add (Corr.add (Corr.ramp (l * 0.095) (log 0.010) (log 0.036) c8_l12)
      (Corr.ramp (l * 0.14) (log 0.036) (log 0.15) c8_l23))
    (Corr.add (Corr.ramp (l * 0.085) (log 0.15) (log 0.20) c8_l34)
      (c8_const (-(l * (0.14 * log 0.063 + 0.095 * log 0.036 + 0.085 * log 0.15)))))

lemma c8_base_B (l y : ℝ) : (c8_base l).B y = l * c8_L y := by
  show l * 0.095 * max (log 0.010) (min (log 0.036) y) + l * 0.14 * max (log 0.036) (min (log 0.15) y)
    + (l * 0.085 * max (log 0.15) (min (log 0.20) y) + -(l * _)) = _
  unfold c8_L; ring

lemma c8_base_beta {l y : ℝ} (h : y ∉ (c8_base l).K) : (c8_base l).β y = l * c8_r y := by
  change y ∉ ((({log 0.010, log 0.036} : Set ℝ) ∪ {log 0.036, log 0.15}) ∪ ({log 0.15, log 0.20} ∪ ∅)) at h
  simp only [mem_union, mem_insert_iff, mem_singleton_iff, mem_empty_iff_false, or_false, not_or] at h
  obtain ⟨⟨⟨h1, h2⟩, -, h3⟩, -, h4⟩ := h
  show (if log 0.010 < y ∧ y < log 0.036 then l * 0.095 else 0) + (if log 0.036 < y ∧ y < log 0.15 then l * 0.14 else 0)
    + ((if log 0.15 < y ∧ y < log 0.20 then l * 0.085 else 0) + 0) = _
  have a := c8_l12
  have b := c8_l23
  have c := c8_l34
  unfold c8_r
  rcases lt_or_gt_of_ne h1 with p1 | p1
  · rw [if_neg fun h => absurd h.1 (by linarith), if_neg fun h => absurd h.1 (by linarith),
      if_neg fun h => absurd h.1 (by linarith), if_pos p1.le]; ring
  rcases lt_or_gt_of_ne h2 with p2 | p2
  · rw [if_pos ⟨p1, p2⟩, if_neg fun h => absurd h.1 (by linarith), if_neg fun h => absurd h.1 (by linarith),
      if_neg (not_le.2 p1), if_pos p2.le]; ring
  rcases lt_or_gt_of_ne h3 with p3 | p3
  · rw [if_neg fun h => absurd h.2 (by linarith), if_pos ⟨p2, p3⟩, if_neg fun h => absurd h.1 (by linarith),
      if_neg (not_le.2 p1), if_neg (not_le.2 p2), if_pos p3.le]; ring
  rcases lt_or_gt_of_ne h4 with p4 | p4
  · rw [if_neg fun h => absurd h.2 (by linarith), if_neg fun h => absurd h.2 (by linarith), if_pos ⟨p3, p4⟩,
      if_neg (not_le.2 p1), if_neg (not_le.2 p2), if_neg (not_le.2 p3), if_pos p4]; ring
  · rw [if_neg fun h => absurd h.2 (by linarith), if_neg fun h => absurd h.2 (by linarith),
      if_neg fun h => absurd h.2 (by linarith), if_neg (not_le.2 p1), if_neg (not_le.2 p2), if_neg (not_le.2 p3),
      if_neg (not_lt.2 p4.le)]; ring

lemma c8_r_bd (y : ℝ) : 0 ≤ c8_r y ∧ c8_r y ≤ 0.14 := by
  unfold c8_r; split_ifs <;> norm_num

lemma c8_r_meas : Measurable c8_r := by
  unfold c8_r
  exact Measurable.ite measurableSet_Iic measurable_const (Measurable.ite measurableSet_Iic measurable_const
    (Measurable.ite measurableSet_Iic measurable_const (Measurable.ite measurableSet_Iio measurable_const
      measurable_const)))

/-- `B = λ L`, for `0 ≤ λ ≤ 1` -/
def c8_corr (l : ℝ) : Corr where
  B := (c8_base l).B
  β := fun y => l * c8_r y
  K := (c8_base l).K
  Bb := max (c8_base l).Bb (|l| * 0.14)
  cK := (c8_base l).cK
  bB := fun y => ((c8_base l).bB y).trans (le_max_left _ _)
  lip := fun x y => ((c8_base l).lip x y).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (abs_nonneg _))
  mβ := c8_r_meas.const_mul l
  bβ := fun y => by
    refine le_trans ?_ (le_max_right _ _)
    rw [abs_mul, abs_of_nonneg (c8_r_bd y).1]
    exact mul_le_mul_of_nonneg_left (c8_r_bd y).2 (abs_nonneg _)
  dB := fun y hy => by
    have h := (c8_base l).dB y hy
    rwa [c8_base_beta hy] at h

lemma c8_corr_B (l y : ℝ) : (c8_corr l).B y = l * c8_L y := c8_base_B l y
lemma c8_corr_beta (l y : ℝ) : (c8_corr l).β y = l * c8_r y := rfl

/-! ## the pieces of `L` -/
lemma c8_L0 {y : ℝ} (h : y ≤ log 0.010) : c8_L y = 0.095 * (log 0.010 - log 0.036) + 0.14 * (log 0.036 - log 0.063) := by
  have a := c8_l12
  have b := c8_l23
  have c := c8_l34
  unfold c8_L
  rw [min_eq_right (show y ≤ log 0.036 by linarith), max_eq_left h,
    min_eq_right (show y ≤ log 0.15 by linarith), max_eq_left (show y ≤ log 0.036 by linarith),
    min_eq_right (show y ≤ log 0.20 by linarith), max_eq_left (show y ≤ log 0.15 by linarith)]
  ring

lemma c8_L1 {y : ℝ} (h0 : log 0.010 ≤ y) (h : y ≤ log 0.036) :
    c8_L y = 0.095 * (y - log 0.036) + 0.14 * (log 0.036 - log 0.063) := by
  have b := c8_l23
  have c := c8_l34
  unfold c8_L
  rw [min_eq_right h, max_eq_right h0,
    min_eq_right (show y ≤ log 0.15 by linarith), max_eq_left h,
    min_eq_right (show y ≤ log 0.20 by linarith), max_eq_left (show y ≤ log 0.15 by linarith)]
  ring

lemma c8_L2 {y : ℝ} (h0 : log 0.036 ≤ y) (h : y ≤ log 0.15) : c8_L y = 0.14 * (y - log 0.063) := by
  have a := c8_l12
  have c := c8_l34
  unfold c8_L
  rw [min_eq_left h0, max_eq_right a, min_eq_right h, max_eq_right h0,
    min_eq_right (show y ≤ log 0.20 by linarith), max_eq_left h]
  ring

lemma c8_L3 {y : ℝ} (h0 : log 0.15 ≤ y) (h : y ≤ log 0.20) :
    c8_L y = 0.14 * (log 0.15 - log 0.063) + 0.085 * (y - log 0.15) := by
  have a := c8_l12
  have b := c8_l23
  unfold c8_L
  rw [min_eq_left (show log 0.036 ≤ y by linarith), max_eq_right a, min_eq_left h0,
    max_eq_right b, min_eq_right h, max_eq_right h0]
  ring

lemma c8_L4 {y : ℝ} (h : log 0.20 ≤ y) :
    c8_L y = 0.14 * (log 0.15 - log 0.063) + 0.085 * (log 0.20 - log 0.15) := by
  have a := c8_l12
  have b := c8_l23
  have c := c8_l34
  unfold c8_L
  rw [min_eq_left (show log 0.036 ≤ y by linarith), max_eq_right a,
    min_eq_left (show log 0.15 ≤ y by linarith), max_eq_right b, min_eq_left h, max_eq_right c]
  ring

/-! ## logarithms -/
lemma c8_series {y lo hi : ℝ} (h0 : 0 ≤ y) (h1 : y < 1)
    (l : lo ≤ (∑ i ∈ Finset.range 8, y ^ (i + 1) / (i + 1)) - y ^ 9 / (1 - y))
    (u : (∑ i ∈ Finset.range 8, y ^ (i + 1) / (i + 1)) + y ^ 9 / (1 - y) ≤ hi) :
    lo ≤ -log (1 - y) ∧ -log (1 - y) ≤ hi := by
  have h := abs_log_sub_add_sum_range_le (x := y) (by rw [abs_of_nonneg h0]; exact h1) 8
  rw [abs_of_nonneg h0, abs_le] at h
  constructor <;> linarith [h.1, h.2]

lemma c8_lg2 : 0.6931471 ≤ log 2 ∧ log 2 ≤ 0.6931473 :=
  ⟨by linarith [Real.log_two_gt_d9], by linarith [Real.log_two_lt_d9]⟩

/-- `-.201 < L < .147` -/
lemma c8_L_ends :
    -0.201 ≤ 0.095 * (log 0.010 - log 0.036) + 0.14 * (log 0.036 - log 0.063) ∧
    0.14 * (log 0.15 - log 0.063) + 0.085 * (log 0.20 - log 0.15) ≤ 0.147 := by
  have t := c8_lg2
  have a : log 0.010 - log 0.036 = -(2 * log 2) + -log (1 - 0.1) := by
    rw [← log_div (by norm_num) (by norm_num), show (0.010:ℝ) / 0.036 = (2 ^ 2)⁻¹ * (1 - 0.1)⁻¹ by norm_num,
      log_mul (by norm_num) (by norm_num), log_inv, log_inv, log_pow]
    push_cast; ring
  have b : log 0.036 - log 0.063 = -log 2 + -log (1 - 0.125) := by
    rw [← log_div (by norm_num) (by norm_num), show (0.036:ℝ) / 0.063 = 2⁻¹ * (1 - 0.125)⁻¹ by norm_num,
      log_mul (by norm_num) (by norm_num), log_inv, log_inv]
  have c : log 0.15 - log 0.063 = log 2 + -log (1 - 0.16) := by
    rw [← log_div (by norm_num) (by norm_num), show (0.15:ℝ) / 0.063 = 2 * (1 - 0.16)⁻¹ by norm_num,
      log_mul (by norm_num) (by norm_num), log_inv]
  have d : log 0.20 - log 0.15 = -log (1 - 0.25) := by
    rw [← log_div (by norm_num) (by norm_num), show (0.20:ℝ) / 0.15 = (1 - 0.25)⁻¹ by norm_num, log_inv]
  have s1 := c8_series (y := 0.1) (lo := 0.10536) (hi := 0.10537) (by norm_num) (by norm_num)
    (by simp only [Finset.sum_range_succ, Finset.sum_range_zero]; norm_num)
    (by simp only [Finset.sum_range_succ, Finset.sum_range_zero]; norm_num)
  have s2 := c8_series (y := 0.125) (lo := 0.13353) (hi := 0.13354) (by norm_num) (by norm_num)
    (by simp only [Finset.sum_range_succ, Finset.sum_range_zero]; norm_num)
    (by simp only [Finset.sum_range_succ, Finset.sum_range_zero]; norm_num)
  have s3 := c8_series (y := 0.16) (lo := 0.17435) (hi := 0.17436) (by norm_num) (by norm_num)
    (by simp only [Finset.sum_range_succ, Finset.sum_range_zero]; norm_num)
    (by simp only [Finset.sum_range_succ, Finset.sum_range_zero]; norm_num)
  have s4 := c8_series (y := 0.25) (lo := 0.28767) (hi := 0.28769) (by norm_num) (by norm_num)
    (by simp only [Finset.sum_range_succ, Finset.sum_range_zero]; norm_num)
    (by simp only [Finset.sum_range_succ, Finset.sum_range_zero]; norm_num)
  rw [a, b, c, d]
  constructor <;> linarith [t.1, t.2, s1.1, s1.2, s2.1, s2.2, s3.1, s3.2, s4.1, s4.2]

lemma c8_L_mono {x y : ℝ} (h : x ≤ y) : c8_L x ≤ c8_L y := by
  have m : ∀ u v : ℝ, max u (min v x) ≤ max u (min v y) := fun u v => max_le_max le_rfl (min_le_min le_rfl h)
  have a := m (log 0.010) (log 0.036)
  have b := m (log 0.036) (log 0.15)
  have c := m (log 0.15) (log 0.20)
  unfold c8_L; linarith

lemma c8_L_bd (y : ℝ) : -0.201 ≤ c8_L y ∧ c8_L y ≤ 0.147 := by
  have e := c8_L_ends
  have a := c8_l12
  have b := c8_l23
  have c := c8_l34
  constructor
  · rcases le_total y (log 0.010) with h | h
    · rw [c8_L0 h]; exact e.1
    · refine e.1.trans ?_
      rw [← c8_L0 le_rfl]; exact c8_L_mono h
  · rcases le_total (log 0.20) y with h | h
    · rw [c8_L4 h]; exact e.2
    · refine le_trans ?_ e.2
      rw [← c8_L4 le_rfl]; exact c8_L_mono h

end
end Smol1
