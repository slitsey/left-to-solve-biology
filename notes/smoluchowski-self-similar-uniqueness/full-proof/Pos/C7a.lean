import Pos.C67
/-! C7: the correction `B = k L(log P)` of "One function for the entire line" (PAPER.md 4078-4088, 4215-4226). -/
open MeasureTheory Set Filter Topology Real Bio.smoluchowski_self_similar_uniqueness
namespace Smol1
noncomputable section

/-- `L` in the variable `y = log P` -/
def c7_Lf (y : ℝ) : ℝ :=
  0.24 * (max (log 0.031) (min (log 0.285) y) - log 0.072)
    + 0.20 * (max (log 0.013) (min (log 0.031) y) - log 0.031)
    + 0.125 * (max (log 0.006) (min (log 0.013) y) - log 0.013)
/-- `r`, with an adjoining value at the joins -/
def c7_rf (y : ℝ) : ℝ :=
  if y < log 0.006 then 0 else if y < log 0.013 then 0.125 else if y < log 0.031 then 0.20
    else if y ≤ log 0.285 then 0.24 else 0

def c7_L (P : ℝ) : ℝ := c7_Lf (log P)
def c7_r (P : ℝ) : ℝ := c7_rf (log P)

lemma c7_l12 : log 0.006 < log 0.013 := log_lt_log (by norm_num) (by norm_num)
lemma c7_l23 : log 0.013 < log 0.031 := log_lt_log (by norm_num) (by norm_num)
lemma c7_l34 : log 0.031 < log 0.285 := log_lt_log (by norm_num) (by norm_num)

def c7_sum (k : ℝ) : Corr :=
  Corr.add (Corr.add (Corr.ramp (k * 0.24) (log 0.031) (log 0.285) c7_l34.le)
      (Corr.ramp (k * 0.20) (log 0.013) (log 0.031) c7_l23.le))
    (Corr.add (Corr.ramp (k * 0.125) (log 0.006) (log 0.013) c7_l12.le)
      (Corr.ramp (-(k * (0.24 * log 0.072 + 0.20 * log 0.031 + 0.125 * log 0.013))) 1 1 le_rfl))

lemma c7_sum_B (k y : ℝ) : (c7_sum k).B y = k * c7_Lf y := by
  have e : max (1:ℝ) (min 1 y) = 1 := max_eq_left (min_le_left _ _)
  show (k * 0.24 * max (log 0.031) (min (log 0.285) y) + k * 0.20 * max (log 0.013) (min (log 0.031) y))
    + (k * 0.125 * max (log 0.006) (min (log 0.013) y)
      + -(k * (0.24 * log 0.072 + 0.20 * log 0.031 + 0.125 * log 0.013)) * max (1:ℝ) (min 1 y)) = _
  rw [e]; unfold c7_Lf; ring

lemma c7_sum_beta (k : ℝ) {y : ℝ} (hy : y ∉ (c7_sum k).K) : (c7_sum k).β y = k * c7_rf y := by
  have h : y ≠ log 0.006 ∧ y ≠ log 0.013 ∧ y ≠ log 0.031 ∧ y ≠ log 0.285 := by
    refine ⟨?_, ?_, ?_, ?_⟩ <;> rintro rfl <;> apply hy <;> simp [c7_sum, Corr.add, Corr.ramp]
  obtain ⟨h1, h2, h3, h4⟩ := h
  have a := c7_l12
  have b := c7_l23
  have c := c7_l34
  have z : ¬ ((1:ℝ) < y ∧ y < 1) := fun h => lt_irrefl _ (h.1.trans h.2)
  show ((if log 0.031 < y ∧ y < log 0.285 then k * 0.24 else 0) + (if log 0.013 < y ∧ y < log 0.031 then k * 0.20 else 0))
    + ((if log 0.006 < y ∧ y < log 0.013 then k * 0.125 else 0)
      + (if (1:ℝ) < y ∧ y < 1 then -(k * (0.24 * log 0.072 + 0.20 * log 0.031 + 0.125 * log 0.013)) else 0)) = _
  rw [if_neg z]
  unfold c7_rf
  rcases lt_or_gt_of_ne h1 with d1 | d1
  · rw [if_neg (fun h => by linarith only [h.1, d1, a, b]), if_neg (fun h => by linarith only [h.1, d1, a]),
      if_neg (fun h => by linarith only [h.1, d1]), if_pos d1]; ring
  rcases lt_or_gt_of_ne h2 with d2 | d2
  · rw [if_neg (fun h => by linarith only [h.1, d2, b]), if_neg (fun h => by linarith only [h.1, d2]),
      if_pos ⟨d1, d2⟩, if_neg (not_lt.2 d1.le), if_pos d2]; ring
  rcases lt_or_gt_of_ne h3 with d3 | d3
  · rw [if_neg (fun h => by linarith only [h.1, d3]), if_pos ⟨d2, d3⟩, if_neg (fun h => by linarith only [h.2, d2]),
      if_neg (not_lt.2 d1.le), if_neg (not_lt.2 d2.le), if_pos d3]; ring
  rcases lt_or_gt_of_ne h4 with d4 | d4
  · rw [if_pos ⟨d3, d4⟩, if_neg (fun h => by linarith only [h.2, d3]), if_neg (fun h => by linarith only [h.2, d3, b]),
      if_neg (not_lt.2 d1.le), if_neg (not_lt.2 d2.le), if_neg (not_lt.2 d3.le), if_pos d4.le]; ring
  · rw [if_neg (fun h => by linarith only [h.2, d4]), if_neg (fun h => by linarith only [h.2, d4, c]),
      if_neg (fun h => by linarith only [h.2, d4, b, c]), if_neg (not_lt.2 d1.le), if_neg (not_lt.2 d2.le),
      if_neg (not_lt.2 d3.le), if_neg (not_le.2 d4)]; ring

lemma c7_rf_bd (y : ℝ) : 0 ≤ c7_rf y ∧ c7_rf y ≤ 0.24 := by
  unfold c7_rf; split_ifs <;> norm_num

lemma c7_rf_meas : Measurable c7_rf := by
  unfold c7_rf
  exact Measurable.ite measurableSet_Iio measurable_const (Measurable.ite measurableSet_Iio measurable_const
    (Measurable.ite measurableSet_Iio measurable_const
      (Measurable.ite measurableSet_Iic measurable_const measurable_const)))

lemma c7_Bb (k : ℝ) : |k| * 0.24 ≤ (c7_sum k).Bb := by
  show |k| * 0.24 ≤ (|k * 0.24| * (|log 0.031| + |log 0.285| + 1) + |k * 0.20| * (|log 0.013| + |log 0.031| + 1))
    + (|k * 0.125| * (|log 0.006| + |log 0.013| + 1)
      + |-(k * (0.24 * log 0.072 + 0.20 * log 0.031 + 0.125 * log 0.013))| * (|(1:ℝ)| + |(1:ℝ)| + 1))
  have h1 : |k * 0.24| ≤ |k * 0.24| * (|log 0.031| + |log 0.285| + 1) :=
    le_mul_of_one_le_right (abs_nonneg _) (by linarith [abs_nonneg (log 0.031), abs_nonneg (log 0.285)])
  have e : |k * 0.24| = |k| * 0.24 := by rw [abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 0.24)]
  have h2 : 0 ≤ |k * 0.20| * (|log 0.013| + |log 0.031| + 1) := by positivity
  have h3 : 0 ≤ |k * 0.125| * (|log 0.006| + |log 0.013| + 1) := by positivity
  have h4 : 0 ≤ |-(k * (0.24 * log 0.072 + 0.20 * log 0.031 + 0.125 * log 0.013))| * (|(1:ℝ)| + |(1:ℝ)| + 1) := by
    positivity
  linarith only [h1, e, h2, h3, h4]

def c7_corr (k : ℝ) : Corr where
  B := fun y => k * c7_Lf y
  β := fun y => k * c7_rf y
  K := (c7_sum k).K
  Bb := (c7_sum k).Bb
  cK := (c7_sum k).cK
  bB := fun y => by rw [← c7_sum_B]; exact (c7_sum k).bB y
  lip := fun x y => by rw [← c7_sum_B, ← c7_sum_B]; exact (c7_sum k).lip x y
  mβ := c7_rf_meas.const_mul k
  bβ := fun y => by
    refine le_trans ?_ (c7_Bb k)
    rw [abs_mul]
    refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
    rw [abs_of_nonneg (c7_rf_bd y).1]; exact (c7_rf_bd y).2
  dB := fun y hy => by
    have h := (c7_sum k).dB y hy
    rw [c7_sum_beta k hy] at h
    have e : (c7_sum k).B = fun y => k * c7_Lf y := funext (c7_sum_B k)
    rwa [e] at h

lemma c7_Qtl (a b F k P q : ℝ) : Qtl a b F (c7_corr k) P q = Qst a b F q * exp (k * c7_L P) := rfl
lemma c7_dlt (b k P u : ℝ) : dlt b (c7_corr k) P u = k * c7_r P * (1 - u - b) / 2 := rfl

/-! ## values of `L` and `r` -/
lemma c7_L_top {P : ℝ} (h1 : 0.031 ≤ P) (h2 : P ≤ 0.285) : c7_L P = 0.24 * log (P / 0.072) := by
  have P0 : 0 < P := lt_of_lt_of_le (by norm_num) h1
  have l1 : log 0.031 ≤ log P := log_le_log (by norm_num) h1
  have l2 : log P ≤ log 0.285 := log_le_log P0 h2
  unfold c7_L c7_Lf
  rw [min_eq_right l2, max_eq_right l1, min_eq_left l1, max_eq_right c7_l23.le,
    min_eq_left (c7_l23.le.trans l1), max_eq_right c7_l12.le, log_div P0.ne' (by norm_num)]
  ring
lemma c7_L_mid {P : ℝ} (h1 : 0.013 ≤ P) (h2 : P ≤ 0.031) :
    c7_L P = 0.24 * log (0.031 / 0.072) + 0.20 * log (P / 0.031) := by
  have P0 : 0 < P := lt_of_lt_of_le (by norm_num) h1
  have l1 : log 0.013 ≤ log P := log_le_log (by norm_num) h1
  have l2 : log P ≤ log 0.031 := log_le_log P0 h2
  unfold c7_L c7_Lf
  rw [min_eq_right (l2.trans c7_l34.le), max_eq_left l2, min_eq_right l2, max_eq_right l1,
    min_eq_left l1, max_eq_right c7_l12.le, log_div (by norm_num) (by norm_num),
    log_div P0.ne' (by norm_num)]
  ring
lemma c7_L_low {P : ℝ} (h1 : 0.006 ≤ P) (h2 : P ≤ 0.013) :
    c7_L P = 0.24 * log (0.031 / 0.072) + 0.20 * log (0.013 / 0.031) + 0.125 * log (P / 0.013) := by
  have P0 : 0 < P := lt_of_lt_of_le (by norm_num) h1
  have l1 : log 0.006 ≤ log P := log_le_log (by norm_num) h1
  have l2 : log P ≤ log 0.013 := log_le_log P0 h2
  unfold c7_L c7_Lf
  rw [min_eq_right (l2.trans (c7_l23.le.trans c7_l34.le)), max_eq_left (l2.trans c7_l23.le),
    min_eq_right (l2.trans c7_l23.le), max_eq_left l2, min_eq_right l2, max_eq_right l1,
    log_div (by norm_num) (by norm_num), log_div (by norm_num) (by norm_num), log_div P0.ne' (by norm_num)]


lemma c7_Lf_mono : Monotone c7_Lf := fun x y h => by
  have m : ∀ u v : ℝ, max u (min v x) ≤ max u (min v y) := fun u v => max_le_max le_rfl (min_le_min le_rfl h)
  unfold c7_Lf
  linarith only [m (log 0.031) (log 0.285), m (log 0.013) (log 0.031), m (log 0.006) (log 0.013)]
lemma c7_L_mono {P P' : ℝ} (P0 : 0 < P) (h : P ≤ P') : c7_L P ≤ c7_L P' := c7_Lf_mono (log_le_log P0 h)

/-- `-c ≤ log x` and `log x ≤ c`, from the exponential series -/
lemma c7_log_ge {x c S : ℝ} (x0 : 0 < x) (c0 : 0 ≤ c) (hS : S ≤ ∑ i ∈ Finset.range 9, c ^ i / i.factorial)
    (h : 1 ≤ x * S) : -c ≤ log x := by
  have e := c80_exp_le c0 hS
  have h1 : 1 ≤ x * exp c := h.trans (mul_le_mul_of_nonneg_left e x0.le)
  have := log_le_log one_pos h1
  rw [log_one, log_mul x0.ne' (exp_pos _).ne', log_exp] at this
  linarith only [this]
lemma c7_log_le {x c : ℝ} (x0 : 0 < x) (c0 : 0 ≤ c) (h : x ≤ ∑ i ∈ Finset.range 9, c ^ i / i.factorial) :
    log x ≤ c := by
  have := log_le_log x0 (c80_exp_le c0 h)
  rwa [log_exp] at this

lemma c7_L031 : -0.203 ≤ c7_L 0.031 := by
  rw [c7_L_top le_rfl (by norm_num)]
  have := c7_log_ge (x := 0.031 / 0.072) (c := 0.203 / 0.24) (S := 2.3226) (by norm_num) (by norm_num)
    (by norm_num [Finset.sum_range_succ, Nat.factorial]) (by norm_num)
  linarith only [this]
lemma c7_L013 : -0.377 ≤ c7_L 0.013 := by
  rw [c7_L_mid le_rfl (by norm_num)]
  have h1 := c7_log_ge (x := 0.031 / 0.072) (c := 0.8432) (S := 2.3226) (by norm_num) (by norm_num)
    (by norm_num [Finset.sum_range_succ, Nat.factorial]) (by norm_num)
  have h2 := c7_log_ge (x := 0.013 / 0.031) (c := 0.8691) (S := 2.3847) (by norm_num) (by norm_num)
    (by norm_num [Finset.sum_range_succ, Nat.factorial]) (by norm_num)
  linarith only [h1, h2]
lemma c7_L006 : -0.474 < c7_L 0.006 := by
  rw [c7_L_low le_rfl (by norm_num)]
  have h1 := c7_log_ge (x := 0.031 / 0.072) (c := 0.8432) (S := 2.3226) (by norm_num) (by norm_num)
    (by norm_num [Finset.sum_range_succ, Nat.factorial]) (by norm_num)
  have h2 := c7_log_ge (x := 0.013 / 0.031) (c := 0.8691) (S := 2.3847) (by norm_num) (by norm_num)
    (by norm_num [Finset.sum_range_succ, Nat.factorial]) (by norm_num)
  have h3 := c7_log_ge (x := 0.006 / 0.013) (c := 0.7735) (S := 2.1667) (by norm_num) (by norm_num)
    (by norm_num [Finset.sum_range_succ, Nat.factorial]) (by norm_num)
  linarith only [h1, h2, h3]
lemma c7_L285 : c7_L 0.285 ≤ 0.331 := by
  rw [c7_L_top (by norm_num) le_rfl]
  have := c7_log_le (x := 0.285 / 0.072) (c := 1.379) (by norm_num) (by norm_num)
    (by norm_num [Finset.sum_range_succ, Nat.factorial])
  linarith only [this]

lemma c7_Lf_clip (y : ℝ) : c7_Lf y = c7_Lf (max (log 0.006) (min (log 0.285) y)) := by
  have a := c7_l12
  have b := c7_l23
  have c := c7_l34
  have m : ∀ u v : ℝ, log 0.006 ≤ u → u ≤ v → v ≤ log 0.285 →
      max u (min v (max (log 0.006) (min (log 0.285) y))) = max u (min v y) := by
    intro u v h1 h2 h3
    rcases le_total y (log 0.006) with h | h
    · rw [min_eq_right (h.trans (h1.trans (h2.trans h3))), max_eq_left h, min_eq_right (h1.trans h2),
        min_eq_right (h.trans (h1.trans h2)), max_eq_left h1, max_eq_left (h.trans h1)]
    rcases le_total y (log 0.285) with h' | h'
    · rw [min_eq_right h', max_eq_right h]
    · rw [min_eq_left h', max_eq_right (h1.trans (h2.trans h3)), min_eq_left h3, min_eq_left (h3.trans h')]
  unfold c7_Lf
  rw [m _ _ (a.trans b).le c.le le_rfl, m _ _ a.le b.le c.le, m _ _ le_rfl a.le (b.trans c).le]

lemma c7_L_range (P : ℝ) : -0.474 < c7_L P ∧ c7_L P ≤ 0.331 := by
  have a : log 0.006 ≤ log 0.285 := (c7_l12.trans (c7_l23.trans c7_l34)).le
  have e : c7_L P = c7_Lf (max (log 0.006) (min (log 0.285) (log P))) := c7_Lf_clip _
  refine ⟨?_, ?_⟩
  · rw [e]
    exact c7_L006.trans_le (c7_Lf_mono (le_max_left _ _))
  · rw [e]
    exact (c7_Lf_mono (max_le a (min_le_left _ _))).trans c7_L285
lemma c7_L_abs (P : ℝ) : |c7_L P| ≤ 0.48 := by
  obtain ⟨h1, h2⟩ := c7_L_range P
  rw [abs_le]; constructor <;> linarith only [h1, h2]

lemma c7_r_bd (P : ℝ) : 0 ≤ c7_r P ∧ c7_r P ≤ 0.24 := c7_rf_bd _

lemma c7_r_supp {P : ℝ} (P0 : 0 < P) (h : c7_r P ≠ 0) : 0.006 ≤ P ∧ P ≤ 0.285 := by
  unfold c7_r c7_rf at h
  refine ⟨?_, ?_⟩
  · by_contra c
    exact h (if_pos (log_lt_log P0 (not_le.1 c)))
  · by_contra c
    have l := log_lt_log (by norm_num) (not_le.1 c)
    have a := c7_l12
    have b := c7_l23
    have d := c7_l34
    apply h
    rw [if_neg (by linarith only [l, a, b, d]), if_neg (by linarith only [l, b, d]), if_neg (by linarith only [l, d]),
      if_neg (not_le.2 l)]
lemma c7_r125 {P : ℝ} (h1 : 0.006 ≤ P) (h2 : P ≤ 0.285) : 0.125 ≤ c7_r P := by
  have P0 : 0 < P := lt_of_lt_of_le (by norm_num) h1
  have l1 : log 0.006 ≤ log P := log_le_log (by norm_num) h1
  have l2 : log P ≤ log 0.285 := log_le_log P0 h2
  unfold c7_r c7_rf
  rw [if_neg (not_lt.2 l1), if_pos l2]
  split_ifs <;> norm_num
lemma c7_r20 {P : ℝ} (h1 : 0.013 ≤ P) (h2 : P ≤ 0.285) : 0.20 ≤ c7_r P := by
  have P0 : 0 < P := lt_of_lt_of_le (by norm_num) h1
  have l1 : log 0.013 ≤ log P := log_le_log (by norm_num) h1
  have l2 : log P ≤ log 0.285 := log_le_log P0 h2
  have a := c7_l12
  unfold c7_r c7_rf
  rw [if_neg (by linarith only [l1, a]), if_neg (not_lt.2 l1), if_pos l2]
  split_ifs <;> norm_num
lemma c7_r24 {P : ℝ} (h1 : 0.031 ≤ P) (h2 : P ≤ 0.285) : 0.24 ≤ c7_r P := by
  have P0 : 0 < P := lt_of_lt_of_le (by norm_num) h1
  have l1 : log 0.031 ≤ log P := log_le_log (by norm_num) h1
  have l2 : log P ≤ log 0.285 := log_le_log P0 h2
  have a := c7_l12
  have b := c7_l23
  unfold c7_r c7_rf
  rw [if_neg (by linarith only [l1, a, b]), if_neg (by linarith only [l1, b]), if_neg (not_lt.2 l1), if_pos l2]

end
end Smol1
