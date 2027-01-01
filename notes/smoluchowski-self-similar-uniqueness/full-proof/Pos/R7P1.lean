import Pos.R9d
import Pos.R6a
/-! R7, paper section 1: the fixed quadratic corrections and the bounds (1). -/
open MeasureTheory Set Filter Topology Real Bio.smoluchowski_self_similar_uniqueness
namespace Smol1
noncomputable section

def r7fa : ℕ → ℝ
  | 0 => 0.52
  | 1 => 0.384
  | 2 => 0.318
  | 3 => 0.279
  | 4 => 0.25
  | _ => 0
def r7ta : ℕ → ℝ
  | 0 => 0.35
  | 1 => 0.26
  | 2 => 0.2
  | 3 => 0.14
  | 4 => 0.1
  | _ => 0
/-- `η_j = f_j (j + t₀) - θ_j` with `t₀ = .36` -/
def r7ea (i : ℕ) : ℝ := r7fa i * (i + 1 + 0.36) - r7ta i
def r7fb : ℕ → ℝ
  | 0 => 0.673
  | 1 => 0.458
  | 2 => 0.35
  | _ => 0
def r7tb : ℕ → ℝ
  | 0 => 0.33
  | 1 => 0.42
  | 2 => 0.28
  | _ => 0
def r7eb (i : ℕ) : ℝ := r7fb i * (i + 1) - r7tb i
def r7Sa (γ : ℝ) : ℝ := ∑ i ∈ Finset.range 5, r7fa i / (i + 1 + γ)
def r7Sb (γ : ℝ) : ℝ := ∑ i ∈ Finset.range 3, r7fb i / (i + 1 + γ)

/-! ## `f_j ≤ J_j` -/
lemma r7_ca {a : ℝ} (h : 0.55 ≤ a) (h' : a ≤ 0.6) : ∀ i ∈ Finset.range 5, r7fa i ≤ hc a (i + 1) / a := by
  intro i hi
  have a0 : a ≠ 0 := by intro h0; rw [h0] at h; norm_num at h
  have t := mul_nonneg (sub_nonneg.2 h) (sub_nonneg.2 h')
  have t2 := mul_nonneg t (sub_nonneg.2 h)
  have t3 := mul_nonneg t (sub_nonneg.2 h')
  have t4 := mul_nonneg t t
  have i5 := Finset.mem_range.1 hi
  interval_cases i <;> simp only [r7fa, hc_eq, pf_succ, pf_zero] <;> rw [le_div_iff₀ (by linarith)] <;> push_cast
  · nlinarith
  · nlinarith
  · nlinarith [mul_nonneg t2 (sub_nonneg.2 h), mul_nonneg t3 (sub_nonneg.2 h')]
  · nlinarith [mul_nonneg t2 (sub_nonneg.2 h), mul_nonneg t3 (sub_nonneg.2 h'), mul_nonneg t4 (sub_nonneg.2 h), mul_nonneg t4 (sub_nonneg.2 h')]
  · nlinarith [mul_nonneg t2 (sub_nonneg.2 h), mul_nonneg t3 (sub_nonneg.2 h'), mul_nonneg t4 (sub_nonneg.2 h), mul_nonneg t4 (sub_nonneg.2 h'), mul_nonneg t4 t]

lemma r7_cb {b : ℝ} (h : 0.1 ≤ b) (h' : b ≤ 0.45) : ∀ i ∈ Finset.range 3, r7fb i ≤ hc b (i + 1) / b := by
  intro i hi
  have b0 : b ≠ 0 := by intro h0; rw [h0] at h; norm_num at h
  have t := mul_nonneg (sub_nonneg.2 h) (sub_nonneg.2 h')
  have t2 := mul_nonneg t (sub_nonneg.2 h)
  have t3 := mul_nonneg t (sub_nonneg.2 h')
  have i3 := Finset.mem_range.1 hi
  interval_cases i <;> simp only [r7fb, hc_eq, pf_succ, pf_zero] <;> rw [le_div_iff₀ (by linarith)] <;> push_cast
  · nlinarith
  · nlinarith
  · nlinarith [mul_nonneg t2 (sub_nonneg.2 h), mul_nonneg t3 (sub_nonneg.2 h')]

/-! ## the sums `H` -/
lemma r7_Ha_hi {a : ℝ} (h : 0.55 ≤ a) (h' : a ≤ 0.6) : r9H a (-0.25) ≤ 1.91 := by
  refine r6_Hhi (j := a) (g := 0.25) (by linarith) (by linarith) (by norm_num) (by norm_num) (by norm_num) ?_
  have p : 0 < 1 - a / 3 := by linarith
  rw [hc_two]
  norm_num1
  generalize hy : (1 + a) * (1 - a) ^ 2 / (1 - a / 3) = y
  have hy' : y * (1 - a / 3) = (1 + a) * (1 - a) ^ 2 := by rw [← hy]; exact div_mul_cancel₀ _ p.ne'
  refine le_of_mul_le_mul_right ?_ p
  ring_nf
  ring_nf at hy'
  nlinarith only [hy', h, h', mul_nonneg (sub_nonneg.2 h) (sub_nonneg.2 h'), mul_nonneg (mul_nonneg (sub_nonneg.2 h) (sub_nonneg.2 h')) (show (0:ℝ) ≤ a by linarith)]

lemma r7_Ha_lo {a γ : ℝ} (h : 0.55 ≤ a) (h' : a ≤ 0.6) (g : γ ≤ 0.51) (g' : -(1/2) ≤ γ) : 1.06 ≤ r9H a γ := by
  refine r6_Hlo (j := a) (g := 0.51) (by linarith) (by linarith) (by norm_num) g g' ?_
  norm_num1
  have p : 0 < 1 - a / 2 := by linarith
  generalize hy : (1 + a) * (1 - a) ^ 2 / (1 - a / 2) = y
  have hy' : y * (1 - a / 2) = (1 + a) * (1 - a) ^ 2 := by rw [← hy]; exact div_mul_cancel₀ _ p.ne'
  refine le_of_mul_le_mul_right ?_ p
  ring_nf
  ring_nf at hy'
  nlinarith only [hy', h, h', mul_nonneg (sub_nonneg.2 h) (sub_nonneg.2 h'), mul_nonneg (mul_nonneg (sub_nonneg.2 h) (sub_nonneg.2 h')) (show (0:ℝ) ≤ a by linarith)]

lemma r7_Hb_hi {b g U : ℝ} (h : 0.1 ≤ b) (h' : b ≤ 0.45) (g0 : 0 ≤ g) (g1 : g ≤ 1 / 2)
    (H : (1 - (b + b ^ 2) / 2) * b / (1 - g) * (1 - b / 3) + ((1 - b) * (1 + b / 3) * (b * (1 + b) / 2) / 2 / (1 - g / 2)
        - (1 - b) * (1 + b / 3) * (b * (1 + b) / 2) / 2 / (1 - g / 3)) * (1 - b / 3)
      + ((1 + b - b ^ 2 - (1 - b) * (1 + b / 2) * b) * (1 - b / 3) - (1 + b) * (1 - b) ^ 2) / (1 - g / 3)
      ≤ U * b * (1 - b / 3)) : r9H b (-g) ≤ U := by
  have p : 0 < 1 - b / 3 := by linarith
  refine r6_Hhi (j := b) (g := g) (by linarith) (by linarith) g0 g1 rfl ?_
  rw [hc_two]
  refine le_of_mul_le_mul_right ?_ p
  refine le_trans (le_of_eq ?_) H
  have p' : (3:ℝ) - b ≠ 0 := by linarith
  field_simp
  ring

lemma r7_Hb38 {b : ℝ} (h : 0.1 ≤ b) (h' : b ≤ 0.45) : r9H b (-0.38) ≤ 2.45 := by
  refine r7_Hb_hi h h' (by norm_num) (by norm_num) ?_
  norm_num1
  nlinarith only [h, h', mul_nonneg (sub_nonneg.2 h) (sub_nonneg.2 h'), mul_nonneg (mul_nonneg (sub_nonneg.2 h) (sub_nonneg.2 h')) (show (0:ℝ) ≤ b by linarith), mul_nonneg (mul_nonneg (sub_nonneg.2 h) (sub_nonneg.2 h')) (mul_nonneg (show (0:ℝ) ≤ b by linarith) (show (0:ℝ) ≤ b by linarith))]
lemma r7_Hb32 {b : ℝ} (h : 0.1 ≤ b) (h' : b ≤ 0.45) : r9H b (-0.32) ≤ 2.28 := by
  refine r7_Hb_hi h h' (by norm_num) (by norm_num) ?_
  norm_num1
  nlinarith only [h, h', mul_nonneg (sub_nonneg.2 h) (sub_nonneg.2 h'), mul_nonneg (mul_nonneg (sub_nonneg.2 h) (sub_nonneg.2 h')) (show (0:ℝ) ≤ b by linarith), mul_nonneg (mul_nonneg (sub_nonneg.2 h) (sub_nonneg.2 h')) (mul_nonneg (show (0:ℝ) ≤ b by linarith) (show (0:ℝ) ≤ b by linarith))]
lemma r7_Hb32' {b : ℝ} (h : 0.33 ≤ b) (h' : b ≤ 0.45) : r9H b (-0.32) ≤ 2.22 := by
  refine r7_Hb_hi (by linarith) h' (by norm_num) (by norm_num) ?_
  norm_num1
  nlinarith only [h, h', mul_nonneg (sub_nonneg.2 h) (sub_nonneg.2 h'), mul_nonneg (mul_nonneg (sub_nonneg.2 h) (sub_nonneg.2 h')) (show (0:ℝ) ≤ b by linarith), mul_nonneg (mul_nonneg (sub_nonneg.2 h) (sub_nonneg.2 h')) (mul_nonneg (show (0:ℝ) ≤ b by linarith) (show (0:ℝ) ≤ b by linarith))]
lemma r7_Hb34 {b γ : ℝ} (h : 0.1 ≤ b) (h' : b ≤ 0.45) (g : γ ≤ 0.34) (g' : -(1/2) ≤ γ) : 0.99 ≤ r9H b γ := by
  refine r6_Hlo (j := b) (g := 0.34) (by linarith) (by linarith) (by norm_num) g g' ?_
  norm_num1
  have p : 0 < 1 - b / 2 := by linarith
  generalize hy : (1 + b) * (1 - b) ^ 2 / (1 - b / 2) = y
  have hy' : y * (1 - b / 2) = (1 + b) * (1 - b) ^ 2 := by rw [← hy]; exact div_mul_cancel₀ _ p.ne'
  refine le_of_mul_le_mul_right ?_ p
  ring_nf
  ring_nf at hy'
  nlinarith only [hy', h, h', mul_nonneg (sub_nonneg.2 h) (sub_nonneg.2 h'), mul_nonneg (mul_nonneg (sub_nonneg.2 h) (sub_nonneg.2 h')) (show (0:ℝ) ≤ b by linarith)]

/-! ## the vertices of the two tables -/
lemma r7va {t γ D : ℝ} (r0 : ∀ i ∈ Finset.range 5, 0 < r7ea i * (i + 1 + γ))
    (E0 : 0 < 0.39 * (1 - γ) - ∑ i ∈ Finset.range 5, (r7ta i * (i / 2 + γ)) ^ 2 / (r7ea i * (i + 1 + γ)))
    (det : ((1 - t - 0.39 - ∑ i ∈ Finset.range 5, r7ta i) / 2
        - ∑ i ∈ Finset.range 5, (r7ta i * (i / 2 + γ)) * (-(r7fa i * (i + 1 + t)) - r7ea i + r7ta i) / (2 * (r7ea i * (i + 1 + γ)))) ^ 2
      ≤ (0.39 * (1 - γ) - ∑ i ∈ Finset.range 5, (r7ta i * (i / 2 + γ)) ^ 2 / (r7ea i * (i + 1 + γ)))
        * ((∑ i ∈ Finset.range 5, r7fa i) + D - 1
          - ∑ i ∈ Finset.range 5, (-(r7fa i * (i + 1 + t)) - r7ea i + r7ta i) ^ 2 / (4 * (r7ea i * (i + 1 + γ))))) :
    r9Q 5 r7fa r7ea r7ta 0.39 t γ D := r9Q_of r0 rfl rfl rfl E0 det

lemma r7vb {γ D : ℝ} (r0 : ∀ i ∈ Finset.range 3, 0 < r7eb i * (i + 1 + γ))
    (E0 : 0 < 0.42 * (1 - γ) - ∑ i ∈ Finset.range 3, (r7tb i * (i / 2 + γ)) ^ 2 / (r7eb i * (i + 1 + γ)))
    (det : ((1 - 0 - 0.42 - ∑ i ∈ Finset.range 3, r7tb i) / 2
        - ∑ i ∈ Finset.range 3, (r7tb i * (i / 2 + γ)) * (-(r7fb i * (i + 1 + 0)) - r7eb i + r7tb i) / (2 * (r7eb i * (i + 1 + γ)))) ^ 2
      ≤ (0.42 * (1 - γ) - ∑ i ∈ Finset.range 3, (r7tb i * (i / 2 + γ)) ^ 2 / (r7eb i * (i + 1 + γ)))
        * ((∑ i ∈ Finset.range 3, r7fb i) + D - 1
          - ∑ i ∈ Finset.range 3, (-(r7fb i * (i + 1 + 0)) - r7eb i + r7tb i) ^ 2 / (4 * (r7eb i * (i + 1 + γ))))) :
    r9Q 3 r7fb r7eb r7tb 0.42 0 γ D := r9Q_of r0 rfl rfl rfl E0 det

lemma r7vap0 : r9Q 5 r7fa r7ea r7ta 0.39 (0.1) (-0.25) ((0.4205) - ((-0.25) - (0.1)) * r7Sa (-0.25)) := by
  refine r7va (fun i hi => ?_) ?_ ?_
  · have := Finset.mem_range.1 hi; interval_cases i <;> norm_num [r7fa, r7ea, r7ta]
  all_goals norm_num [r7fa, r7ea, r7ta, r7Sa, Finset.sum_range_succ]
lemma r7vap1 : r9Q 5 r7fa r7ea r7ta 0.39 (0.1) (0.1) ((0.466) - ((0.1) - (0.1)) * r7Sa (0.1)) := by
  refine r7va (fun i hi => ?_) ?_ ?_
  · have := Finset.mem_range.1 hi; interval_cases i <;> norm_num [r7fa, r7ea, r7ta]
  all_goals norm_num [r7fa, r7ea, r7ta, r7Sa, Finset.sum_range_succ]
lemma r7vap2 : r9Q 5 r7fa r7ea r7ta 0.39 (0.1) (0.46) ((0.7036) - ((0.46) - (0.1)) * r7Sa (0.46)) := by
  refine r7va (fun i hi => ?_) ?_ ?_
  · have := Finset.mem_range.1 hi; interval_cases i <;> norm_num [r7fa, r7ea, r7ta]
  all_goals norm_num [r7fa, r7ea, r7ta, r7Sa, Finset.sum_range_succ]
lemma r7vaq0 : r9Q 5 r7fa r7ea r7ta 0.39 (0.24) (-0.25) ((0.4527) - ((-0.25) - (0.24)) * r7Sa (-0.25)) := by
  refine r7va (fun i hi => ?_) ?_ ?_
  · have := Finset.mem_range.1 hi; interval_cases i <;> norm_num [r7fa, r7ea, r7ta]
  all_goals norm_num [r7fa, r7ea, r7ta, r7Sa, Finset.sum_range_succ]
lemma r7vaq1 : r9Q 5 r7fa r7ea r7ta 0.39 (0.24) (0.24) ((0.5164) - ((0.24) - (0.24)) * r7Sa (0.24)) := by
  refine r7va (fun i hi => ?_) ?_ ?_
  · have := Finset.mem_range.1 hi; interval_cases i <;> norm_num [r7fa, r7ea, r7ta]
  all_goals norm_num [r7fa, r7ea, r7ta, r7Sa, Finset.sum_range_succ]
lemma r7vaq2 : r9Q 5 r7fa r7ea r7ta 0.39 (0.24) (0.46) ((0.6616) - ((0.46) - (0.24)) * r7Sa (0.46)) := by
  refine r7va (fun i hi => ?_) ?_ ?_
  · have := Finset.mem_range.1 hi; interval_cases i <;> norm_num [r7fa, r7ea, r7ta]
  all_goals norm_num [r7fa, r7ea, r7ta, r7Sa, Finset.sum_range_succ]
lemma r7var0 : r9Q 5 r7fa r7ea r7ta 0.39 (0.22) (-0.25) ((0.5421) - ((-0.25) - (0.22)) * r7Sa (-0.25)) := by
  refine r7va (fun i hi => ?_) ?_ ?_
  · have := Finset.mem_range.1 hi; interval_cases i <;> norm_num [r7fa, r7ea, r7ta]
  all_goals norm_num [r7fa, r7ea, r7ta, r7Sa, Finset.sum_range_succ]
lemma r7var1 : r9Q 5 r7fa r7ea r7ta 0.39 (0.22) (0.22) ((0.5092) - ((0.22) - (0.22)) * r7Sa (0.22)) := by
  refine r7va (fun i hi => ?_) ?_ ?_
  · have := Finset.mem_range.1 hi; interval_cases i <;> norm_num [r7fa, r7ea, r7ta]
  all_goals norm_num [r7fa, r7ea, r7ta, r7Sa, Finset.sum_range_succ]
lemma r7var2 : r9Q 5 r7fa r7ea r7ta 0.39 (0.22) (0.51) ((0.7006) - ((0.51) - (0.22)) * r7Sa (0.51)) := by
  refine r7va (fun i hi => ?_) ?_ ?_
  · have := Finset.mem_range.1 hi; interval_cases i <;> norm_num [r7fa, r7ea, r7ta]
  all_goals norm_num [r7fa, r7ea, r7ta, r7Sa, Finset.sum_range_succ]
lemma r7vas0 : r9Q 5 r7fa r7ea r7ta 0.39 (0.45) (-0.25) ((0.641) - ((-0.25) - (0.45)) * r7Sa (-0.25)) := by
  refine r7va (fun i hi => ?_) ?_ ?_
  · have := Finset.mem_range.1 hi; interval_cases i <;> norm_num [r7fa, r7ea, r7ta]
  all_goals norm_num [r7fa, r7ea, r7ta, r7Sa, Finset.sum_range_succ]
lemma r7vas1 : r9Q 5 r7fa r7ea r7ta 0.39 (0.45) (0.45) ((0.592) - ((0.45) - (0.45)) * r7Sa (0.45)) := by
  refine r7va (fun i hi => ?_) ?_ ?_
  · have := Finset.mem_range.1 hi; interval_cases i <;> norm_num [r7fa, r7ea, r7ta]
  all_goals norm_num [r7fa, r7ea, r7ta, r7Sa, Finset.sum_range_succ]
lemma r7vas2 : r9Q 5 r7fa r7ea r7ta 0.39 (0.45) (0.51) ((0.6316) - ((0.51) - (0.45)) * r7Sa (0.51)) := by
  refine r7va (fun i hi => ?_) ?_ ?_
  · have := Finset.mem_range.1 hi; interval_cases i <;> norm_num [r7fa, r7ea, r7ta]
  all_goals norm_num [r7fa, r7ea, r7ta, r7Sa, Finset.sum_range_succ]
lemma r7vb0 : r9Q 3 r7fb r7eb r7tb 0.42 0 (-0.38) ((0.33) - (-0.38) * r7Sb (-0.38)) := by
  refine r7vb (fun i hi => ?_) ?_ ?_
  · have := Finset.mem_range.1 hi; interval_cases i <;> norm_num [r7fb, r7eb, r7tb]
  all_goals norm_num [r7fb, r7eb, r7tb, r7Sb, Finset.sum_range_succ]
lemma r7vb1 : r9Q 3 r7fb r7eb r7tb 0.42 0 (-0.32) ((0.31) - (-0.32) * r7Sb (-0.32)) := by
  refine r7vb (fun i hi => ?_) ?_ ?_
  · have := Finset.mem_range.1 hi; interval_cases i <;> norm_num [r7fb, r7eb, r7tb]
  all_goals norm_num [r7fb, r7eb, r7tb, r7Sb, Finset.sum_range_succ]
lemma r7vb2 : r9Q 3 r7fb r7eb r7tb 0.42 0 (0) ((0.39) - (0) * r7Sb (0)) := by
  refine r7vb (fun i hi => ?_) ?_ ?_
  · have := Finset.mem_range.1 hi; interval_cases i <;> norm_num [r7fb, r7eb, r7tb]
  all_goals norm_num [r7fb, r7eb, r7tb, r7Sb, Finset.sum_range_succ]
lemma r7vb3 : r9Q 3 r7fb r7eb r7tb 0.42 0 (0.31) ((0.61) - (0.31) * r7Sb (0.31)) := by
  refine r7vb (fun i hi => ?_) ?_ ?_
  · have := Finset.mem_range.1 hi; interval_cases i <;> norm_num [r7fb, r7eb, r7tb]
  all_goals norm_num [r7fb, r7eb, r7tb, r7Sb, Finset.sum_range_succ]
lemma r7vb4 : r9Q 3 r7fb r7eb r7tb 0.42 0 (0.34) ((0.67) - (0.34) * r7Sb (0.34)) := by
  refine r7vb (fun i hi => ?_) ?_ ?_
  · have := Finset.mem_range.1 hi; interval_cases i <;> norm_num [r7fb, r7eb, r7tb]
  all_goals norm_num [r7fb, r7eb, r7tb, r7Sb, Finset.sum_range_succ]

end
end Smol1
