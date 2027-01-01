import Pos.R6a
/-! R6 §3: point checks and the two loss bounds. -/
open MeasureTheory Set Filter Topology Real Bio.smoluchowski_self_similar_uniqueness
namespace Smol1
noncomputable section
lemma r6_low0 : r6Q 5 r6fa r6ta 0.38 (0.2) (-0.25) (0.505 + 0.6 * 0 + (0.2 + 0.25) * (0.08 + (0.444 / (1 + (-0.25)) + 0.339 / (2 + (-0.25)) + 0.287 / (3 + (-0.25)) + 0.256 / (4 + (-0.25)) + 0.231 / (5 + (-0.25))))) (0) := by
  refine r6Q_of (fun i hi => ?_) ?_ ?_
  · have : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 := by have := Finset.mem_range.1 hi; omega
    rcases this with rfl | rfl | rfl | rfl | rfl <;> norm_num [r6fa, r6ta]
  · simp only [Finset.sum_range_succ, Finset.sum_range_zero, r6fa, r6ta]
    norm_num
  · simp only [Finset.sum_range_succ, Finset.sum_range_zero, r6fa, r6ta]
    norm_num
lemma r6_low1 : r6Q 5 r6fa r6ta 0.38 (1 / 3) (-0.25) (0.505 + 0.6 * 0 + (1 / 3 + 0.25) * (0.08 + (0.444 / (1 + (-0.25)) + 0.339 / (2 + (-0.25)) + 0.287 / (3 + (-0.25)) + 0.256 / (4 + (-0.25)) + 0.231 / (5 + (-0.25))))) (0) := by
  refine r6Q_of (fun i hi => ?_) ?_ ?_
  · have : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 := by have := Finset.mem_range.1 hi; omega
    rcases this with rfl | rfl | rfl | rfl | rfl <;> norm_num [r6fa, r6ta]
  · simp only [Finset.sum_range_succ, Finset.sum_range_zero, r6fa, r6ta]
    norm_num
  · simp only [Finset.sum_range_succ, Finset.sum_range_zero, r6fa, r6ta]
    norm_num
lemma r6_low2 : r6Q 5 r6fa r6ta 0.38 (0.4) (-0.25) (0.505 + 0.6 * (0.4 - 1 / 3) + (0.4 + 0.25) * (0.08 + (0.444 / (1 + (-0.25)) + 0.339 / (2 + (-0.25)) + 0.287 / (3 + (-0.25)) + 0.256 / (4 + (-0.25)) + 0.231 / (5 + (-0.25))))) (0) := by
  refine r6Q_of (fun i hi => ?_) ?_ ?_
  · have : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 := by have := Finset.mem_range.1 hi; omega
    rcases this with rfl | rfl | rfl | rfl | rfl <;> norm_num [r6fa, r6ta]
  · simp only [Finset.sum_range_succ, Finset.sum_range_zero, r6fa, r6ta]
    norm_num
  · simp only [Finset.sum_range_succ, Finset.sum_range_zero, r6fa, r6ta]
    norm_num
lemma r6_mid00 : r6Q 5 r6fa r6ta 0.38 (0.2) (1 * (0.2) + 0) (0.505 + 0.6 * 0) (1 * ((0.27) - (0.2)) ^ 2 / 4) := by
  refine r6Q_of (fun i hi => ?_) ?_ ?_
  · have : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 := by have := Finset.mem_range.1 hi; omega
    rcases this with rfl | rfl | rfl | rfl | rfl <;> norm_num [r6fa, r6ta]
  · simp only [Finset.sum_range_succ, Finset.sum_range_zero, r6fa, r6ta]
    norm_num
  · simp only [Finset.sum_range_succ, Finset.sum_range_zero, r6fa, r6ta]
    norm_num
lemma r6_top00 : r6Q 5 r6fa r6ta 0.38 (0.2) ((1 / 2) * (0.2) + 0.255) (0.505 + 0.6 * 0 + (0.255 - (0.2) / 2) * (0.65 - (0.444 / (1 + (0.255 + (0.2) / 2)) + 0.339 / (2 + (0.255 + (0.2) / 2)) + 0.287 / (3 + (0.255 + (0.2) / 2)) + 0.256 / (4 + (0.255 + (0.2) / 2)) + 0.231 / (5 + (0.255 + (0.2) / 2))))) ((1 / 2) * ((0.27) - (0.2)) ^ 2 / 4) := by
  refine r6Q_of (fun i hi => ?_) ?_ ?_
  · have : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 := by have := Finset.mem_range.1 hi; omega
    rcases this with rfl | rfl | rfl | rfl | rfl <;> norm_num [r6fa, r6ta]
  · simp only [Finset.sum_range_succ, Finset.sum_range_zero, r6fa, r6ta]
    norm_num
  · simp only [Finset.sum_range_succ, Finset.sum_range_zero, r6fa, r6ta]
    norm_num
lemma r6_mid01 : r6Q 5 r6fa r6ta 0.38 (0.27) (1 * (0.27) + 0) (0.505 + 0.6 * 0) (1 * ((0.27) - (0.2)) ^ 2 / 4) := by
  refine r6Q_of (fun i hi => ?_) ?_ ?_
  · have : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 := by have := Finset.mem_range.1 hi; omega
    rcases this with rfl | rfl | rfl | rfl | rfl <;> norm_num [r6fa, r6ta]
  · simp only [Finset.sum_range_succ, Finset.sum_range_zero, r6fa, r6ta]
    norm_num
  · simp only [Finset.sum_range_succ, Finset.sum_range_zero, r6fa, r6ta]
    norm_num
lemma r6_top01 : r6Q 5 r6fa r6ta 0.38 (0.27) ((1 / 2) * (0.27) + 0.255) (0.505 + 0.6 * 0 + (0.255 - (0.27) / 2) * (0.65 - (0.444 / (1 + (0.255 + (0.2) / 2)) + 0.339 / (2 + (0.255 + (0.2) / 2)) + 0.287 / (3 + (0.255 + (0.2) / 2)) + 0.256 / (4 + (0.255 + (0.2) / 2)) + 0.231 / (5 + (0.255 + (0.2) / 2))))) ((1 / 2) * ((0.27) - (0.2)) ^ 2 / 4) := by
  refine r6Q_of (fun i hi => ?_) ?_ ?_
  · have : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 := by have := Finset.mem_range.1 hi; omega
    rcases this with rfl | rfl | rfl | rfl | rfl <;> norm_num [r6fa, r6ta]
  · simp only [Finset.sum_range_succ, Finset.sum_range_zero, r6fa, r6ta]
    norm_num
  · simp only [Finset.sum_range_succ, Finset.sum_range_zero, r6fa, r6ta]
    norm_num
lemma r6_mid10 : r6Q 5 r6fa r6ta 0.38 (0.27) (1 * (0.27) + 0) (0.505 + 0.6 * 0) (1 * ((1 / 3) - (0.27)) ^ 2 / 4) := by
  refine r6Q_of (fun i hi => ?_) ?_ ?_
  · have : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 := by have := Finset.mem_range.1 hi; omega
    rcases this with rfl | rfl | rfl | rfl | rfl <;> norm_num [r6fa, r6ta]
  · simp only [Finset.sum_range_succ, Finset.sum_range_zero, r6fa, r6ta]
    norm_num
  · simp only [Finset.sum_range_succ, Finset.sum_range_zero, r6fa, r6ta]
    norm_num
lemma r6_top10 : r6Q 5 r6fa r6ta 0.38 (0.27) ((1 / 2) * (0.27) + 0.255) (0.505 + 0.6 * 0 + (0.255 - (0.27) / 2) * (0.65 - (0.444 / (1 + (0.255 + (0.27) / 2)) + 0.339 / (2 + (0.255 + (0.27) / 2)) + 0.287 / (3 + (0.255 + (0.27) / 2)) + 0.256 / (4 + (0.255 + (0.27) / 2)) + 0.231 / (5 + (0.255 + (0.27) / 2))))) ((1 / 2) * ((1 / 3) - (0.27)) ^ 2 / 4) := by
  refine r6Q_of (fun i hi => ?_) ?_ ?_
  · have : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 := by have := Finset.mem_range.1 hi; omega
    rcases this with rfl | rfl | rfl | rfl | rfl <;> norm_num [r6fa, r6ta]
  · simp only [Finset.sum_range_succ, Finset.sum_range_zero, r6fa, r6ta]
    norm_num
  · simp only [Finset.sum_range_succ, Finset.sum_range_zero, r6fa, r6ta]
    norm_num
lemma r6_mid11 : r6Q 5 r6fa r6ta 0.38 (1 / 3) (1 * (1 / 3) + 0) (0.505 + 0.6 * 0) (1 * ((1 / 3) - (0.27)) ^ 2 / 4) := by
  refine r6Q_of (fun i hi => ?_) ?_ ?_
  · have : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 := by have := Finset.mem_range.1 hi; omega
    rcases this with rfl | rfl | rfl | rfl | rfl <;> norm_num [r6fa, r6ta]
  · simp only [Finset.sum_range_succ, Finset.sum_range_zero, r6fa, r6ta]
    norm_num
  · simp only [Finset.sum_range_succ, Finset.sum_range_zero, r6fa, r6ta]
    norm_num
lemma r6_top11 : r6Q 5 r6fa r6ta 0.38 (1 / 3) ((1 / 2) * (1 / 3) + 0.255) (0.505 + 0.6 * 0 + (0.255 - (1 / 3) / 2) * (0.65 - (0.444 / (1 + (0.255 + (0.27) / 2)) + 0.339 / (2 + (0.255 + (0.27) / 2)) + 0.287 / (3 + (0.255 + (0.27) / 2)) + 0.256 / (4 + (0.255 + (0.27) / 2)) + 0.231 / (5 + (0.255 + (0.27) / 2))))) ((1 / 2) * ((1 / 3) - (0.27)) ^ 2 / 4) := by
  refine r6Q_of (fun i hi => ?_) ?_ ?_
  · have : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 := by have := Finset.mem_range.1 hi; omega
    rcases this with rfl | rfl | rfl | rfl | rfl <;> norm_num [r6fa, r6ta]
  · simp only [Finset.sum_range_succ, Finset.sum_range_zero, r6fa, r6ta]
    norm_num
  · simp only [Finset.sum_range_succ, Finset.sum_range_zero, r6fa, r6ta]
    norm_num
lemma r6_mid20 : r6Q 5 r6fa r6ta 0.38 (1 / 3) (1 * (1 / 3) + 0) (0.505 + 0.6 * 0) (1 * ((0.4) - (1 / 3)) ^ 2 / 4) := by
  refine r6Q_of (fun i hi => ?_) ?_ ?_
  · have : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 := by have := Finset.mem_range.1 hi; omega
    rcases this with rfl | rfl | rfl | rfl | rfl <;> norm_num [r6fa, r6ta]
  · simp only [Finset.sum_range_succ, Finset.sum_range_zero, r6fa, r6ta]
    norm_num
  · simp only [Finset.sum_range_succ, Finset.sum_range_zero, r6fa, r6ta]
    norm_num
lemma r6_top20 : r6Q 5 r6fa r6ta 0.38 (1 / 3) ((1 / 2) * (1 / 3) + 0.255) (0.505 + 0.6 * 0 + (0.255 - (1 / 3) / 2) * (0.65 - (0.444 / (1 + (0.255 + (1 / 3) / 2)) + 0.339 / (2 + (0.255 + (1 / 3) / 2)) + 0.287 / (3 + (0.255 + (1 / 3) / 2)) + 0.256 / (4 + (0.255 + (1 / 3) / 2)) + 0.231 / (5 + (0.255 + (1 / 3) / 2))))) ((1 / 2) * ((0.4) - (1 / 3)) ^ 2 / 4) := by
  refine r6Q_of (fun i hi => ?_) ?_ ?_
  · have : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 := by have := Finset.mem_range.1 hi; omega
    rcases this with rfl | rfl | rfl | rfl | rfl <;> norm_num [r6fa, r6ta]
  · simp only [Finset.sum_range_succ, Finset.sum_range_zero, r6fa, r6ta]
    norm_num
  · simp only [Finset.sum_range_succ, Finset.sum_range_zero, r6fa, r6ta]
    norm_num
lemma r6_mid21 : r6Q 5 r6fa r6ta 0.38 (0.4) (1 * (0.4) + 0) (0.505 + 0.6 * (0.4 - 1 / 3)) (1 * ((0.4) - (1 / 3)) ^ 2 / 4) := by
  refine r6Q_of (fun i hi => ?_) ?_ ?_
  · have : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 := by have := Finset.mem_range.1 hi; omega
    rcases this with rfl | rfl | rfl | rfl | rfl <;> norm_num [r6fa, r6ta]
  · simp only [Finset.sum_range_succ, Finset.sum_range_zero, r6fa, r6ta]
    norm_num
  · simp only [Finset.sum_range_succ, Finset.sum_range_zero, r6fa, r6ta]
    norm_num
lemma r6_top21 : r6Q 5 r6fa r6ta 0.38 (0.4) ((1 / 2) * (0.4) + 0.255) (0.505 + 0.6 * (0.4 - 1 / 3) + (0.255 - (0.4) / 2) * (0.65 - (0.444 / (1 + (0.255 + (1 / 3) / 2)) + 0.339 / (2 + (0.255 + (1 / 3) / 2)) + 0.287 / (3 + (0.255 + (1 / 3) / 2)) + 0.256 / (4 + (0.255 + (1 / 3) / 2)) + 0.231 / (5 + (0.255 + (1 / 3) / 2))))) ((1 / 2) * ((0.4) - (1 / 3)) ^ 2 / 4) := by
  refine r6Q_of (fun i hi => ?_) ?_ ?_
  · have : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 := by have := Finset.mem_range.1 hi; omega
    rcases this with rfl | rfl | rfl | rfl | rfl <;> norm_num [r6fa, r6ta]
  · simp only [Finset.sum_range_succ, Finset.sum_range_zero, r6fa, r6ta]
    norm_num
  · simp only [Finset.sum_range_succ, Finset.sum_range_zero, r6fa, r6ta]
    norm_num
lemma r6_b4 : r6Q 3 r6fb r6tb 0.36 (0) (-0.4) ((0.025 - 3.32 * (-0.4) + (-0.4) * (2.48 - (0.72 / (1 + (-0.4)) + 0.476 / (2 + (-0.4)) + 0.369 / (3 + (-0.4)))))) (0) := by
  refine r6Q_of (fun i hi => ?_) ?_ ?_
  · have : i = 0 ∨ i = 1 ∨ i = 2 := by have := Finset.mem_range.1 hi; omega
    rcases this with rfl | rfl | rfl <;> norm_num [r6fb, r6tb]
  · simp only [Finset.sum_range_succ, Finset.sum_range_zero, r6fb, r6tb]
    norm_num
  · simp only [Finset.sum_range_succ, Finset.sum_range_zero, r6fb, r6tb]
    norm_num
lemma r6_b1 : r6Q 3 r6fb r6tb 0.36 (0) (-0.22) ((0.025 - 3.32 * (-0.22) + (-0.22) * (2.04 - (0.72 / (1 + (-0.22)) + 0.476 / (2 + (-0.22)) + 0.369 / (3 + (-0.22)))))) (0) := by
  refine r6Q_of (fun i hi => ?_) ?_ ?_
  · have : i = 0 ∨ i = 1 ∨ i = 2 := by have := Finset.mem_range.1 hi; omega
    rcases this with rfl | rfl | rfl <;> norm_num [r6fb, r6tb]
  · simp only [Finset.sum_range_succ, Finset.sum_range_zero, r6fb, r6tb]
    norm_num
  · simp only [Finset.sum_range_succ, Finset.sum_range_zero, r6fb, r6tb]
    norm_num
lemma r6_b2 : r6Q 3 r6fb r6tb 0.36 (0) (-0.22) ((0.37 - 1.8 * (-0.22) + (-0.22) * (2.04 - (0.72 / (1 + (-0.22)) + 0.476 / (2 + (-0.22)) + 0.369 / (3 + (-0.22)))))) (0) := by
  refine r6Q_of (fun i hi => ?_) ?_ ?_
  · have : i = 0 ∨ i = 1 ∨ i = 2 := by have := Finset.mem_range.1 hi; omega
    rcases this with rfl | rfl | rfl <;> norm_num [r6fb, r6tb]
  · simp only [Finset.sum_range_succ, Finset.sum_range_zero, r6fb, r6tb]
    norm_num
  · simp only [Finset.sum_range_succ, Finset.sum_range_zero, r6fb, r6tb]
    norm_num
lemma r6_b0 : r6Q 3 r6fb r6tb 0.36 (0) (0) ((0.37)) (0) := by
  refine r6Q_of (fun i hi => ?_) ?_ ?_
  · have : i = 0 ∨ i = 1 ∨ i = 2 := by have := Finset.mem_range.1 hi; omega
    rcases this with rfl | rfl | rfl <;> norm_num [r6fb, r6tb]
  · simp only [Finset.sum_range_succ, Finset.sum_range_zero, r6fb, r6tb]
    norm_num
  · simp only [Finset.sum_range_succ, Finset.sum_range_zero, r6fb, r6tb]
    norm_num
lemma r6_b5 : r6Q 3 r6fb r6tb 0.36 (0) (0.255) ((0.37 + 0.255 * (1.14 - (0.72 / (1 + 0.255) + 0.476 / (2 + 0.255) + 0.369 / (3 + 0.255))))) (0) := by
  refine r6Q_of (fun i hi => ?_) ?_ ?_
  · have : i = 0 ∨ i = 1 ∨ i = 2 := by have := Finset.mem_range.1 hi; omega
    rcases this with rfl | rfl | rfl <;> norm_num [r6fb, r6tb]
  · simp only [Finset.sum_range_succ, Finset.sum_range_zero, r6fb, r6tb]
    norm_num
  · simp only [Finset.sum_range_succ, Finset.sum_range_zero, r6fb, r6tb]
    norm_num
def r6LA (t h : ℝ) : ℝ := 0.505 + 0.6 * max 0 (t - 1 / 3) + max (-(0.2 * h)) (-(0.97 * h))
def r6LB (h : ℝ) : ℝ := max 0.37 (max (0.37 - 0.9 * h) (0.025 - 1.66 * h))
lemma r6_piece0 {a t γ : ℝ} (ha : 0.6 ≤ a) (ha' : a ≤ 2 / 3) (t0 : 0.2 ≤ t) (t1 : t ≤ 0.27)
    (g0 : -0.25 ≤ γ) (g1 : γ ≤ 0.255 + t / 2) :
    r6Q 5 r6fa r6ta 0.38 t γ (r6LA t (2 * (γ - t)) + (γ - t) * r6T 5 r6fa a γ) 0 := by
  have a0 : 0 < a := by linarith
  have a1 : a < 1 := by linarith
  have c0 := r6_c0 a0 a1 (r6_ca ha ha')
  obtain ⟨s, hs⟩ : ∃ s : ℝ, s = (t - 0.2) / ((0.27) - 0.2) := ⟨_, rfl⟩
  have s0 : 0 ≤ s := by rw [hs]; exact div_nonneg (by linarith) (by norm_num)
  have s1 : s ≤ 1 := by rw [hs, div_le_one (by norm_num)]; linarith
  have et : t = (1 - s) * (0.2) + s * (0.27) := by rw [hs]; ring
  have mid : r6Q 5 r6fa r6ta 0.38 t (1 * t + 0) (0.505 + 0.6 * 0) 0 :=
    r6_line (κ := 1 * ((0.27) - (0.2)) ^ 2 / 4) s0 s1 (by norm_num) le_rfl r6_mid00 r6_mid01 et (by rw [hs]; ring)
  have e3 : max 0 (t - 1 / 3) = 0 := max_eq_left (by linarith : t - 1 / 3 ≤ 0)
  rcases le_total γ t with g | g
  · obtain ⟨r, hr⟩ : ∃ r : ℝ, r = (t - (0.2)) / ((1 / 3) - 0.2) := ⟨_, rfl⟩
    have r0 : 0 ≤ r := by rw [hr]; exact div_nonneg (by linarith) (by norm_num)
    have r1 : r ≤ 1 := by rw [hr, div_le_one (by norm_num)]; linarith
    have low : r6Q 5 r6fa r6ta 0.38 t (0 * t + -0.25) (0.505 + 0.6 * 0 + (t + 0.25) * (0.08 + (0.444 / (1 + (-0.25)) + 0.339 / (2 + (-0.25)) + 0.287 / (3 + (-0.25)) + 0.256 / (4 + (-0.25)) + 0.231 / (5 + (-0.25))))) 0 := by
      refine r6_line (α := 0) (β := -0.25) (κ := 0) (t0 := 0.2) (t1 := 1 / 3)
        (D0 := 0.505 + 0.6 * 0 + (0.2 + 0.25) * (0.08 + (0.444 / (1 + (-0.25)) + 0.339 / (2 + (-0.25)) + 0.287 / (3 + (-0.25)) + 0.256 / (4 + (-0.25)) + 0.231 / (5 + (-0.25))))) (D1 := 0.505 + 0.6 * 0 + (1 / 3 + 0.25) * (0.08 + (0.444 / (1 + (-0.25)) + 0.339 / (2 + (-0.25)) + 0.287 / (3 + (-0.25)) + 0.256 / (4 + (-0.25)) + 0.231 / (5 + (-0.25))))) r0 r1 le_rfl (by simp) ?_ ?_
        (by rw [hr]; ring) (by rw [hr]; ring)
      · rw [zero_mul, zero_add]; exact r6_low0
      · rw [zero_mul, zero_add]; exact r6_low1
    rw [zero_mul, zero_add] at low
    rw [one_mul, add_zero] at mid
    have tp : 0 < t + 0.25 := by linarith
    obtain ⟨z, hz⟩ : ∃ z : ℝ, z = (γ + 0.25) / (t + 0.25) := ⟨_, rfl⟩
    have z0 : 0 ≤ z := by rw [hz]; exact div_nonneg (by linarith) tp.le
    have z1 : z ≤ 1 := by rw [hz, div_le_one tp]; linarith
    have hz' : z * (t + 0.25) = γ + 0.25 := by rw [hz]; exact div_mul_cancel₀ _ tp.ne'
    refine r6Q_mono (r6_gam5 (g := γ) (D := 0.505 + 0.6 * 0 + (t - γ) * (0.08 + (0.444 / (1 + (-0.25)) + 0.339 / (2 + (-0.25)) + 0.287 / (3 + (-0.25)) + 0.256 / (4 + (-0.25)) + 0.231 / (5 + (-0.25))))) low mid z0 z1
      (by linear_combination -hz') (by linear_combination (0.08 + (0.444 / (1 + (-0.25)) + 0.339 / (2 + (-0.25)) + 0.287 / (3 + (-0.25)) + 0.256 / (4 + (-0.25)) + 0.231 / (5 + (-0.25)))) * hz')) ?_
    have T1 := r6_Tanti (N := 5) (f := r6fa) (γ := -0.25) (γ' := γ) a0 a1 (by norm_num) g0 c0
    have e4 : r6T 5 r6fa a (-0.25) = r6H a (-0.25) - (0.444 / (1 + (-0.25)) + 0.339 / (2 + (-0.25)) + 0.287 / (3 + (-0.25)) + 0.256 / (4 + (-0.25)) + 0.231 / (5 + (-0.25))) := by
      unfold r6T; simp only [Finset.sum_range_succ, Finset.sum_range_zero, r6fa]; norm_num
    have T2 : r6T 5 r6fa a γ ≤ 1.86 - (0.444 / (1 + (-0.25)) + 0.339 / (2 + (-0.25)) + 0.287 / (3 + (-0.25)) + 0.256 / (4 + (-0.25)) + 0.231 / (5 + (-0.25))) := by
      refine T1.trans ?_
      rw [e4]; exact sub_le_sub_right (r6_Ha_hi ha ha') _
    have M := mul_le_mul_of_nonneg_left T2 (sub_nonneg.2 g)
    have m2 : 1.94 * (t - γ) ≤ max (-(0.2 * (2 * (γ - t)))) (-(0.97 * (2 * (γ - t)))) :=
      le_trans (le_of_eq (by ring)) (le_max_right _ _)
    unfold r6LA
    rw [e3]
    generalize r6T 5 r6fa a γ = T at M ⊢
    linear_combination M + m2
  · have top : r6Q 5 r6fa r6ta 0.38 t ((1 / 2) * t + 0.255) (0.505 + 0.6 * 0 + (0.255 - t / 2) * (0.65 - (0.444 / (1 + (0.255 + (0.2) / 2)) + 0.339 / (2 + (0.255 + (0.2) / 2)) + 0.287 / (3 + (0.255 + (0.2) / 2)) + 0.256 / (4 + (0.255 + (0.2) / 2)) + 0.231 / (5 + (0.255 + (0.2) / 2))))) 0 :=
      r6_line (κ := (1 / 2) * ((0.27) - (0.2)) ^ 2 / 4) s0 s1 (by norm_num) le_rfl r6_top00 r6_top01 et (by rw [hs]; ring)
    have tp : 0 < 0.255 - t / 2 := by linarith
    obtain ⟨z, hz⟩ : ∃ z : ℝ, z = (γ - t) / (0.255 - t / 2) := ⟨_, rfl⟩
    have z0 : 0 ≤ z := by rw [hz]; exact div_nonneg (by linarith) tp.le
    have z1 : z ≤ 1 := by rw [hz, div_le_one tp]; linarith
    have hz' : z * (0.255 - t / 2) = γ - t := by rw [hz]; exact div_mul_cancel₀ _ tp.ne'
    refine r6Q_mono (r6_gam5 (g := γ) (D := 0.505 + 0.6 * 0 + (γ - t) * (0.65 - (0.444 / (1 + (0.255 + (0.2) / 2)) + 0.339 / (2 + (0.255 + (0.2) / 2)) + 0.287 / (3 + (0.255 + (0.2) / 2)) + 0.256 / (4 + (0.255 + (0.2) / 2)) + 0.231 / (5 + (0.255 + (0.2) / 2))))) mid top z0 z1
      (by linear_combination -hz') (by linear_combination -(0.65 - (0.444 / (1 + (0.255 + (0.2) / 2)) + 0.339 / (2 + (0.255 + (0.2) / 2)) + 0.287 / (3 + (0.255 + (0.2) / 2)) + 0.256 / (4 + (0.255 + (0.2) / 2)) + 0.231 / (5 + (0.255 + (0.2) / 2)))) * hz')) ?_
    have T1 := r6_Tanti (N := 5) (f := r6fa) (γ := γ) (γ' := 0.255 + t / 2) a0 a1 (by linarith) g1 c0
    have e4 : r6T 5 r6fa a (0.255 + t / 2) = r6H a (0.255 + t / 2) - (0.444 / (1 + (0.255 + t / 2)) + 0.339 / (2 + (0.255 + t / 2)) + 0.287 / (3 + (0.255 + t / 2)) + 0.256 / (4 + (0.255 + t / 2)) + 0.231 / (5 + (0.255 + t / 2))) := by
      unfold r6T; simp only [Finset.sum_range_succ, Finset.sum_range_zero, r6fa]; norm_num
    have H1 := r6_Ha_lo (γ := 0.255 + t / 2) ha ha' (by linarith) (by linarith)
    have mono : (0.444 / (1 + (0.255 + t / 2)) + 0.339 / (2 + (0.255 + t / 2)) + 0.287 / (3 + (0.255 + t / 2)) + 0.256 / (4 + (0.255 + t / 2)) + 0.231 / (5 + (0.255 + t / 2))) ≤ (0.444 / (1 + (0.255 + (0.2) / 2)) + 0.339 / (2 + (0.255 + (0.2) / 2)) + 0.287 / (3 + (0.255 + (0.2) / 2)) + 0.256 / (4 + (0.255 + (0.2) / 2)) + 0.231 / (5 + (0.255 + (0.2) / 2))) := by
      refine add_le_add (add_le_add (add_le_add (add_le_add ?_ ?_) ?_) ?_) ?_ <;>
        exact div_le_div_of_nonneg_left (by norm_num) (by norm_num) (by linarith)
    have T2 : 1.05 - (0.444 / (1 + (0.255 + (0.2) / 2)) + 0.339 / (2 + (0.255 + (0.2) / 2)) + 0.287 / (3 + (0.255 + (0.2) / 2)) + 0.256 / (4 + (0.255 + (0.2) / 2)) + 0.231 / (5 + (0.255 + (0.2) / 2))) ≤ r6T 5 r6fa a γ := by
      refine le_trans ?_ T1
      rw [e4]; exact sub_le_sub H1 mono
    have M := mul_le_mul_of_nonneg_left T2 (sub_nonneg.2 g)
    have m2 : -(0.4 * (γ - t)) ≤ max (-(0.2 * (2 * (γ - t)))) (-(0.97 * (2 * (γ - t)))) :=
      le_trans (le_of_eq (by ring)) (le_max_left _ _)
    unfold r6LA
    rw [e3]
    generalize r6T 5 r6fa a γ = T at M ⊢
    linear_combination M + m2
lemma r6_piece1 {a t γ : ℝ} (ha : 0.6 ≤ a) (ha' : a ≤ 2 / 3) (t0 : 0.27 ≤ t) (t1 : t ≤ 1 / 3)
    (g0 : -0.25 ≤ γ) (g1 : γ ≤ 0.255 + t / 2) :
    r6Q 5 r6fa r6ta 0.38 t γ (r6LA t (2 * (γ - t)) + (γ - t) * r6T 5 r6fa a γ) 0 := by
  have a0 : 0 < a := by linarith
  have a1 : a < 1 := by linarith
  have c0 := r6_c0 a0 a1 (r6_ca ha ha')
  obtain ⟨s, hs⟩ : ∃ s : ℝ, s = (t - 0.27) / ((1 / 3) - 0.27) := ⟨_, rfl⟩
  have s0 : 0 ≤ s := by rw [hs]; exact div_nonneg (by linarith) (by norm_num)
  have s1 : s ≤ 1 := by rw [hs, div_le_one (by norm_num)]; linarith
  have et : t = (1 - s) * (0.27) + s * (1 / 3) := by rw [hs]; ring
  have mid : r6Q 5 r6fa r6ta 0.38 t (1 * t + 0) (0.505 + 0.6 * 0) 0 :=
    r6_line (κ := 1 * ((1 / 3) - (0.27)) ^ 2 / 4) s0 s1 (by norm_num) le_rfl r6_mid10 r6_mid11 et (by rw [hs]; ring)
  have e3 : max 0 (t - 1 / 3) = 0 := max_eq_left (by linarith : t - 1 / 3 ≤ 0)
  rcases le_total γ t with g | g
  · obtain ⟨r, hr⟩ : ∃ r : ℝ, r = (t - (0.2)) / ((1 / 3) - 0.2) := ⟨_, rfl⟩
    have r0 : 0 ≤ r := by rw [hr]; exact div_nonneg (by linarith) (by norm_num)
    have r1 : r ≤ 1 := by rw [hr, div_le_one (by norm_num)]; linarith
    have low : r6Q 5 r6fa r6ta 0.38 t (0 * t + -0.25) (0.505 + 0.6 * 0 + (t + 0.25) * (0.08 + (0.444 / (1 + (-0.25)) + 0.339 / (2 + (-0.25)) + 0.287 / (3 + (-0.25)) + 0.256 / (4 + (-0.25)) + 0.231 / (5 + (-0.25))))) 0 := by
      refine r6_line (α := 0) (β := -0.25) (κ := 0) (t0 := 0.2) (t1 := 1 / 3)
        (D0 := 0.505 + 0.6 * 0 + (0.2 + 0.25) * (0.08 + (0.444 / (1 + (-0.25)) + 0.339 / (2 + (-0.25)) + 0.287 / (3 + (-0.25)) + 0.256 / (4 + (-0.25)) + 0.231 / (5 + (-0.25))))) (D1 := 0.505 + 0.6 * 0 + (1 / 3 + 0.25) * (0.08 + (0.444 / (1 + (-0.25)) + 0.339 / (2 + (-0.25)) + 0.287 / (3 + (-0.25)) + 0.256 / (4 + (-0.25)) + 0.231 / (5 + (-0.25))))) r0 r1 le_rfl (by simp) ?_ ?_
        (by rw [hr]; ring) (by rw [hr]; ring)
      · rw [zero_mul, zero_add]; exact r6_low0
      · rw [zero_mul, zero_add]; exact r6_low1
    rw [zero_mul, zero_add] at low
    rw [one_mul, add_zero] at mid
    have tp : 0 < t + 0.25 := by linarith
    obtain ⟨z, hz⟩ : ∃ z : ℝ, z = (γ + 0.25) / (t + 0.25) := ⟨_, rfl⟩
    have z0 : 0 ≤ z := by rw [hz]; exact div_nonneg (by linarith) tp.le
    have z1 : z ≤ 1 := by rw [hz, div_le_one tp]; linarith
    have hz' : z * (t + 0.25) = γ + 0.25 := by rw [hz]; exact div_mul_cancel₀ _ tp.ne'
    refine r6Q_mono (r6_gam5 (g := γ) (D := 0.505 + 0.6 * 0 + (t - γ) * (0.08 + (0.444 / (1 + (-0.25)) + 0.339 / (2 + (-0.25)) + 0.287 / (3 + (-0.25)) + 0.256 / (4 + (-0.25)) + 0.231 / (5 + (-0.25))))) low mid z0 z1
      (by linear_combination -hz') (by linear_combination (0.08 + (0.444 / (1 + (-0.25)) + 0.339 / (2 + (-0.25)) + 0.287 / (3 + (-0.25)) + 0.256 / (4 + (-0.25)) + 0.231 / (5 + (-0.25)))) * hz')) ?_
    have T1 := r6_Tanti (N := 5) (f := r6fa) (γ := -0.25) (γ' := γ) a0 a1 (by norm_num) g0 c0
    have e4 : r6T 5 r6fa a (-0.25) = r6H a (-0.25) - (0.444 / (1 + (-0.25)) + 0.339 / (2 + (-0.25)) + 0.287 / (3 + (-0.25)) + 0.256 / (4 + (-0.25)) + 0.231 / (5 + (-0.25))) := by
      unfold r6T; simp only [Finset.sum_range_succ, Finset.sum_range_zero, r6fa]; norm_num
    have T2 : r6T 5 r6fa a γ ≤ 1.86 - (0.444 / (1 + (-0.25)) + 0.339 / (2 + (-0.25)) + 0.287 / (3 + (-0.25)) + 0.256 / (4 + (-0.25)) + 0.231 / (5 + (-0.25))) := by
      refine T1.trans ?_
      rw [e4]; exact sub_le_sub_right (r6_Ha_hi ha ha') _
    have M := mul_le_mul_of_nonneg_left T2 (sub_nonneg.2 g)
    have m2 : 1.94 * (t - γ) ≤ max (-(0.2 * (2 * (γ - t)))) (-(0.97 * (2 * (γ - t)))) :=
      le_trans (le_of_eq (by ring)) (le_max_right _ _)
    unfold r6LA
    rw [e3]
    generalize r6T 5 r6fa a γ = T at M ⊢
    linear_combination M + m2
  · have top : r6Q 5 r6fa r6ta 0.38 t ((1 / 2) * t + 0.255) (0.505 + 0.6 * 0 + (0.255 - t / 2) * (0.65 - (0.444 / (1 + (0.255 + (0.27) / 2)) + 0.339 / (2 + (0.255 + (0.27) / 2)) + 0.287 / (3 + (0.255 + (0.27) / 2)) + 0.256 / (4 + (0.255 + (0.27) / 2)) + 0.231 / (5 + (0.255 + (0.27) / 2))))) 0 :=
      r6_line (κ := (1 / 2) * ((1 / 3) - (0.27)) ^ 2 / 4) s0 s1 (by norm_num) le_rfl r6_top10 r6_top11 et (by rw [hs]; ring)
    have tp : 0 < 0.255 - t / 2 := by linarith
    obtain ⟨z, hz⟩ : ∃ z : ℝ, z = (γ - t) / (0.255 - t / 2) := ⟨_, rfl⟩
    have z0 : 0 ≤ z := by rw [hz]; exact div_nonneg (by linarith) tp.le
    have z1 : z ≤ 1 := by rw [hz, div_le_one tp]; linarith
    have hz' : z * (0.255 - t / 2) = γ - t := by rw [hz]; exact div_mul_cancel₀ _ tp.ne'
    refine r6Q_mono (r6_gam5 (g := γ) (D := 0.505 + 0.6 * 0 + (γ - t) * (0.65 - (0.444 / (1 + (0.255 + (0.27) / 2)) + 0.339 / (2 + (0.255 + (0.27) / 2)) + 0.287 / (3 + (0.255 + (0.27) / 2)) + 0.256 / (4 + (0.255 + (0.27) / 2)) + 0.231 / (5 + (0.255 + (0.27) / 2))))) mid top z0 z1
      (by linear_combination -hz') (by linear_combination -(0.65 - (0.444 / (1 + (0.255 + (0.27) / 2)) + 0.339 / (2 + (0.255 + (0.27) / 2)) + 0.287 / (3 + (0.255 + (0.27) / 2)) + 0.256 / (4 + (0.255 + (0.27) / 2)) + 0.231 / (5 + (0.255 + (0.27) / 2)))) * hz')) ?_
    have T1 := r6_Tanti (N := 5) (f := r6fa) (γ := γ) (γ' := 0.255 + t / 2) a0 a1 (by linarith) g1 c0
    have e4 : r6T 5 r6fa a (0.255 + t / 2) = r6H a (0.255 + t / 2) - (0.444 / (1 + (0.255 + t / 2)) + 0.339 / (2 + (0.255 + t / 2)) + 0.287 / (3 + (0.255 + t / 2)) + 0.256 / (4 + (0.255 + t / 2)) + 0.231 / (5 + (0.255 + t / 2))) := by
      unfold r6T; simp only [Finset.sum_range_succ, Finset.sum_range_zero, r6fa]; norm_num
    have H1 := r6_Ha_lo (γ := 0.255 + t / 2) ha ha' (by linarith) (by linarith)
    have mono : (0.444 / (1 + (0.255 + t / 2)) + 0.339 / (2 + (0.255 + t / 2)) + 0.287 / (3 + (0.255 + t / 2)) + 0.256 / (4 + (0.255 + t / 2)) + 0.231 / (5 + (0.255 + t / 2))) ≤ (0.444 / (1 + (0.255 + (0.27) / 2)) + 0.339 / (2 + (0.255 + (0.27) / 2)) + 0.287 / (3 + (0.255 + (0.27) / 2)) + 0.256 / (4 + (0.255 + (0.27) / 2)) + 0.231 / (5 + (0.255 + (0.27) / 2))) := by
      refine add_le_add (add_le_add (add_le_add (add_le_add ?_ ?_) ?_) ?_) ?_ <;>
        exact div_le_div_of_nonneg_left (by norm_num) (by norm_num) (by linarith)
    have T2 : 1.05 - (0.444 / (1 + (0.255 + (0.27) / 2)) + 0.339 / (2 + (0.255 + (0.27) / 2)) + 0.287 / (3 + (0.255 + (0.27) / 2)) + 0.256 / (4 + (0.255 + (0.27) / 2)) + 0.231 / (5 + (0.255 + (0.27) / 2))) ≤ r6T 5 r6fa a γ := by
      refine le_trans ?_ T1
      rw [e4]; exact sub_le_sub H1 mono
    have M := mul_le_mul_of_nonneg_left T2 (sub_nonneg.2 g)
    have m2 : -(0.4 * (γ - t)) ≤ max (-(0.2 * (2 * (γ - t)))) (-(0.97 * (2 * (γ - t)))) :=
      le_trans (le_of_eq (by ring)) (le_max_left _ _)
    unfold r6LA
    rw [e3]
    generalize r6T 5 r6fa a γ = T at M ⊢
    linear_combination M + m2
lemma r6_piece2 {a t γ : ℝ} (ha : 0.6 ≤ a) (ha' : a ≤ 2 / 3) (t0 : 1 / 3 ≤ t) (t1 : t ≤ 0.4)
    (g0 : -0.25 ≤ γ) (g1 : γ ≤ 0.255 + t / 2) :
    r6Q 5 r6fa r6ta 0.38 t γ (r6LA t (2 * (γ - t)) + (γ - t) * r6T 5 r6fa a γ) 0 := by
  have a0 : 0 < a := by linarith
  have a1 : a < 1 := by linarith
  have c0 := r6_c0 a0 a1 (r6_ca ha ha')
  obtain ⟨s, hs⟩ : ∃ s : ℝ, s = (t - 1 / 3) / ((0.4) - 1 / 3) := ⟨_, rfl⟩
  have s0 : 0 ≤ s := by rw [hs]; exact div_nonneg (by linarith) (by norm_num)
  have s1 : s ≤ 1 := by rw [hs, div_le_one (by norm_num)]; linarith
  have et : t = (1 - s) * (1 / 3) + s * (0.4) := by rw [hs]; ring
  have mid : r6Q 5 r6fa r6ta 0.38 t (1 * t + 0) (0.505 + 0.6 * (t - 1 / 3)) 0 :=
    r6_line (κ := 1 * ((0.4) - (1 / 3)) ^ 2 / 4) s0 s1 (by norm_num) le_rfl r6_mid20 r6_mid21 et (by rw [hs]; ring)
  have e3 : max 0 (t - 1 / 3) = (t - 1 / 3) := max_eq_right (by linarith : (0:ℝ) ≤ t - 1 / 3)
  rcases le_total γ t with g | g
  · obtain ⟨r, hr⟩ : ∃ r : ℝ, r = (t - (1 / 3)) / ((0.4) - 1 / 3) := ⟨_, rfl⟩
    have r0 : 0 ≤ r := by rw [hr]; exact div_nonneg (by linarith) (by norm_num)
    have r1 : r ≤ 1 := by rw [hr, div_le_one (by norm_num)]; linarith
    have low : r6Q 5 r6fa r6ta 0.38 t (0 * t + -0.25) (0.505 + 0.6 * (t - 1 / 3) + (t + 0.25) * (0.08 + (0.444 / (1 + (-0.25)) + 0.339 / (2 + (-0.25)) + 0.287 / (3 + (-0.25)) + 0.256 / (4 + (-0.25)) + 0.231 / (5 + (-0.25))))) 0 := by
      refine r6_line (α := 0) (β := -0.25) (κ := 0) (t0 := 1 / 3) (t1 := 0.4)
        (D0 := 0.505 + 0.6 * 0 + (1 / 3 + 0.25) * (0.08 + (0.444 / (1 + (-0.25)) + 0.339 / (2 + (-0.25)) + 0.287 / (3 + (-0.25)) + 0.256 / (4 + (-0.25)) + 0.231 / (5 + (-0.25))))) (D1 := 0.505 + 0.6 * (0.4 - 1 / 3) + (0.4 + 0.25) * (0.08 + (0.444 / (1 + (-0.25)) + 0.339 / (2 + (-0.25)) + 0.287 / (3 + (-0.25)) + 0.256 / (4 + (-0.25)) + 0.231 / (5 + (-0.25))))) r0 r1 le_rfl (by simp) ?_ ?_
        (by rw [hr]; ring) (by rw [hr]; ring)
      · rw [zero_mul, zero_add]; exact r6_low1
      · rw [zero_mul, zero_add]; exact r6_low2
    rw [zero_mul, zero_add] at low
    rw [one_mul, add_zero] at mid
    have tp : 0 < t + 0.25 := by linarith
    obtain ⟨z, hz⟩ : ∃ z : ℝ, z = (γ + 0.25) / (t + 0.25) := ⟨_, rfl⟩
    have z0 : 0 ≤ z := by rw [hz]; exact div_nonneg (by linarith) tp.le
    have z1 : z ≤ 1 := by rw [hz, div_le_one tp]; linarith
    have hz' : z * (t + 0.25) = γ + 0.25 := by rw [hz]; exact div_mul_cancel₀ _ tp.ne'
    refine r6Q_mono (r6_gam5 (g := γ) (D := 0.505 + 0.6 * (t - 1 / 3) + (t - γ) * (0.08 + (0.444 / (1 + (-0.25)) + 0.339 / (2 + (-0.25)) + 0.287 / (3 + (-0.25)) + 0.256 / (4 + (-0.25)) + 0.231 / (5 + (-0.25))))) low mid z0 z1
      (by linear_combination -hz') (by linear_combination (0.08 + (0.444 / (1 + (-0.25)) + 0.339 / (2 + (-0.25)) + 0.287 / (3 + (-0.25)) + 0.256 / (4 + (-0.25)) + 0.231 / (5 + (-0.25)))) * hz')) ?_
    have T1 := r6_Tanti (N := 5) (f := r6fa) (γ := -0.25) (γ' := γ) a0 a1 (by norm_num) g0 c0
    have e4 : r6T 5 r6fa a (-0.25) = r6H a (-0.25) - (0.444 / (1 + (-0.25)) + 0.339 / (2 + (-0.25)) + 0.287 / (3 + (-0.25)) + 0.256 / (4 + (-0.25)) + 0.231 / (5 + (-0.25))) := by
      unfold r6T; simp only [Finset.sum_range_succ, Finset.sum_range_zero, r6fa]; norm_num
    have T2 : r6T 5 r6fa a γ ≤ 1.86 - (0.444 / (1 + (-0.25)) + 0.339 / (2 + (-0.25)) + 0.287 / (3 + (-0.25)) + 0.256 / (4 + (-0.25)) + 0.231 / (5 + (-0.25))) := by
      refine T1.trans ?_
      rw [e4]; exact sub_le_sub_right (r6_Ha_hi ha ha') _
    have M := mul_le_mul_of_nonneg_left T2 (sub_nonneg.2 g)
    have m2 : 1.94 * (t - γ) ≤ max (-(0.2 * (2 * (γ - t)))) (-(0.97 * (2 * (γ - t)))) :=
      le_trans (le_of_eq (by ring)) (le_max_right _ _)
    unfold r6LA
    rw [e3]
    generalize r6T 5 r6fa a γ = T at M ⊢
    linear_combination M + m2
  · have top : r6Q 5 r6fa r6ta 0.38 t ((1 / 2) * t + 0.255) (0.505 + 0.6 * (t - 1 / 3) + (0.255 - t / 2) * (0.65 - (0.444 / (1 + (0.255 + (1 / 3) / 2)) + 0.339 / (2 + (0.255 + (1 / 3) / 2)) + 0.287 / (3 + (0.255 + (1 / 3) / 2)) + 0.256 / (4 + (0.255 + (1 / 3) / 2)) + 0.231 / (5 + (0.255 + (1 / 3) / 2))))) 0 :=
      r6_line (κ := (1 / 2) * ((0.4) - (1 / 3)) ^ 2 / 4) s0 s1 (by norm_num) le_rfl r6_top20 r6_top21 et (by rw [hs]; ring)
    have tp : 0 < 0.255 - t / 2 := by linarith
    obtain ⟨z, hz⟩ : ∃ z : ℝ, z = (γ - t) / (0.255 - t / 2) := ⟨_, rfl⟩
    have z0 : 0 ≤ z := by rw [hz]; exact div_nonneg (by linarith) tp.le
    have z1 : z ≤ 1 := by rw [hz, div_le_one tp]; linarith
    have hz' : z * (0.255 - t / 2) = γ - t := by rw [hz]; exact div_mul_cancel₀ _ tp.ne'
    refine r6Q_mono (r6_gam5 (g := γ) (D := 0.505 + 0.6 * (t - 1 / 3) + (γ - t) * (0.65 - (0.444 / (1 + (0.255 + (1 / 3) / 2)) + 0.339 / (2 + (0.255 + (1 / 3) / 2)) + 0.287 / (3 + (0.255 + (1 / 3) / 2)) + 0.256 / (4 + (0.255 + (1 / 3) / 2)) + 0.231 / (5 + (0.255 + (1 / 3) / 2))))) mid top z0 z1
      (by linear_combination -hz') (by linear_combination -(0.65 - (0.444 / (1 + (0.255 + (1 / 3) / 2)) + 0.339 / (2 + (0.255 + (1 / 3) / 2)) + 0.287 / (3 + (0.255 + (1 / 3) / 2)) + 0.256 / (4 + (0.255 + (1 / 3) / 2)) + 0.231 / (5 + (0.255 + (1 / 3) / 2)))) * hz')) ?_
    have T1 := r6_Tanti (N := 5) (f := r6fa) (γ := γ) (γ' := 0.255 + t / 2) a0 a1 (by linarith) g1 c0
    have e4 : r6T 5 r6fa a (0.255 + t / 2) = r6H a (0.255 + t / 2) - (0.444 / (1 + (0.255 + t / 2)) + 0.339 / (2 + (0.255 + t / 2)) + 0.287 / (3 + (0.255 + t / 2)) + 0.256 / (4 + (0.255 + t / 2)) + 0.231 / (5 + (0.255 + t / 2))) := by
      unfold r6T; simp only [Finset.sum_range_succ, Finset.sum_range_zero, r6fa]; norm_num
    have H1 := r6_Ha_lo (γ := 0.255 + t / 2) ha ha' (by linarith) (by linarith)
    have mono : (0.444 / (1 + (0.255 + t / 2)) + 0.339 / (2 + (0.255 + t / 2)) + 0.287 / (3 + (0.255 + t / 2)) + 0.256 / (4 + (0.255 + t / 2)) + 0.231 / (5 + (0.255 + t / 2))) ≤ (0.444 / (1 + (0.255 + (1 / 3) / 2)) + 0.339 / (2 + (0.255 + (1 / 3) / 2)) + 0.287 / (3 + (0.255 + (1 / 3) / 2)) + 0.256 / (4 + (0.255 + (1 / 3) / 2)) + 0.231 / (5 + (0.255 + (1 / 3) / 2))) := by
      refine add_le_add (add_le_add (add_le_add (add_le_add ?_ ?_) ?_) ?_) ?_ <;>
        exact div_le_div_of_nonneg_left (by norm_num) (by norm_num) (by linarith)
    have T2 : 1.05 - (0.444 / (1 + (0.255 + (1 / 3) / 2)) + 0.339 / (2 + (0.255 + (1 / 3) / 2)) + 0.287 / (3 + (0.255 + (1 / 3) / 2)) + 0.256 / (4 + (0.255 + (1 / 3) / 2)) + 0.231 / (5 + (0.255 + (1 / 3) / 2))) ≤ r6T 5 r6fa a γ := by
      refine le_trans ?_ T1
      rw [e4]; exact sub_le_sub H1 mono
    have M := mul_le_mul_of_nonneg_left T2 (sub_nonneg.2 g)
    have m2 : -(0.4 * (γ - t)) ≤ max (-(0.2 * (2 * (γ - t)))) (-(0.97 * (2 * (γ - t)))) :=
      le_trans (le_of_eq (by ring)) (le_max_left _ _)
    unfold r6LA
    rw [e3]
    generalize r6T 5 r6fa a γ = T at M ⊢
    linear_combination M + m2
lemma r6_La {a t γ : ℝ} (ha : 0.6 ≤ a) (ha' : a ≤ 2 / 3) (t0 : 0.2 ≤ t) (t1 : t ≤ 0.4)
    (g0 : -0.25 ≤ γ) (g1 : γ ≤ 0.255 + t / 2) :
    r6Q 5 r6fa r6ta 0.38 t γ (r6LA t (2 * (γ - t)) + (γ - t) * r6T 5 r6fa a γ) 0 := by
  rcases le_total t 0.27 with h | h
  · exact r6_piece0 ha ha' t0 h g0 g1
  rcases le_total t (1 / 3) with h' | h'
  · exact r6_piece1 ha ha' h h' g0 g1
  · exact r6_piece2 ha ha' h' t1 g0 g1
lemma r6_Bseg0 {b γ : ℝ} (hb : 0.2 ≤ b) (hb' : b ≤ 0.4) (g0 : -0.4 ≤ γ) (g1 : γ ≤ -0.22) :
    r6Q 3 r6fb r6tb 0.36 0 γ (r6LB (2 * γ) + γ * r6T 3 r6fb b γ) 0 := by
  have b0 : 0 < b := by linarith
  have b1 : b < 1 := by linarith
  have c0 := r6_c0 b0 b1 (r6_cb hb hb')
  obtain ⟨s, hs⟩ : ∃ s : ℝ, s = (γ - (-0.4)) / ((-0.22) - (-0.4)) := ⟨_, rfl⟩
  have s0 : 0 ≤ s := by rw [hs]; exact div_nonneg (by linarith) (by norm_num)
  have s1 : s ≤ 1 := by rw [hs, div_le_one (by norm_num)]; linarith
  have eg : γ = (1 - s) * (-0.4) + s * (-0.22) := by rw [hs]; ring
  refine r6Q_mono (r6_gam3 r6_b4 r6_b1 s0 s1 eg rfl) ?_
  have C := r6_Tconc (N := 3) (f := r6fb) (g0 := -0.4) (g1 := -0.22) b0 b1 (by norm_num) (by norm_num) c0 s0 s1 eg
  have e0 : r6T 3 r6fb b (-0.4) = r6H b (-0.4) - (0.72 / (1 + (-0.4)) + 0.476 / (2 + (-0.4)) + 0.369 / (3 + (-0.4))) := by
    unfold r6T; simp only [Finset.sum_range_succ, Finset.sum_range_zero, r6fb]; norm_num
  have T0 : r6T 3 r6fb b (-0.4) ≤ 2.48 - (0.72 / (1 + (-0.4)) + 0.476 / (2 + (-0.4)) + 0.369 / (3 + (-0.4))) := by
    rw [e0]; exact sub_le_sub_right (r6_Hb4 hb hb') _
  have U0 := mul_le_mul_of_nonneg_left T0 (show (0:ℝ) ≤ -(-0.4) by norm_num)
  generalize r6T 3 r6fb b (-0.4) = R0 at U0 C
  have e1 : r6T 3 r6fb b (-0.22) = r6H b (-0.22) - (0.72 / (1 + (-0.22)) + 0.476 / (2 + (-0.22)) + 0.369 / (3 + (-0.22))) := by
    unfold r6T; simp only [Finset.sum_range_succ, Finset.sum_range_zero, r6fb]; norm_num
  have T1 : r6T 3 r6fb b (-0.22) ≤ 2.04 - (0.72 / (1 + (-0.22)) + 0.476 / (2 + (-0.22)) + 0.369 / (3 + (-0.22))) := by
    rw [e1]; exact sub_le_sub_right (r6_Hb22 hb hb') _
  have U1 := mul_le_mul_of_nonneg_left T1 (show (0:ℝ) ≤ -(-0.22) by norm_num)
  generalize r6T 3 r6fb b (-0.22) = R1 at U1 C
  have L : 0.025 - 1.66 * (2 * γ) ≤ r6LB (2 * γ) := (le_trans (le_max_right _ _) (le_max_right _ _))
  generalize r6T 3 r6fb b γ = R at C ⊢
  subst eg
  have hs1 : 0 ≤ 1 - s := sub_nonneg.2 s1
  have W0 := mul_le_mul_of_nonneg_left U0 hs1
  have W1 := mul_le_mul_of_nonneg_left U1 s0
  linear_combination C + L + W0 + W1

lemma r6_Bseg1 {b γ : ℝ} (hb : 0.2 ≤ b) (hb' : b ≤ 0.4) (g0 : -0.22 ≤ γ) (g1 : γ ≤ 0) :
    r6Q 3 r6fb r6tb 0.36 0 γ (r6LB (2 * γ) + γ * r6T 3 r6fb b γ) 0 := by
  have b0 : 0 < b := by linarith
  have b1 : b < 1 := by linarith
  have c0 := r6_c0 b0 b1 (r6_cb hb hb')
  obtain ⟨s, hs⟩ : ∃ s : ℝ, s = (γ - (-0.22)) / ((0) - (-0.22)) := ⟨_, rfl⟩
  have s0 : 0 ≤ s := by rw [hs]; exact div_nonneg (by linarith) (by norm_num)
  have s1 : s ≤ 1 := by rw [hs, div_le_one (by norm_num)]; linarith
  have eg : γ = (1 - s) * (-0.22) + s * (0) := by rw [hs]; ring
  refine r6Q_mono (r6_gam3 r6_b2 r6_b0 s0 s1 eg rfl) ?_
  have C := r6_Tconc (N := 3) (f := r6fb) (g0 := -0.22) (g1 := 0) b0 b1 (by norm_num) (by norm_num) c0 s0 s1 eg
  have e0 : r6T 3 r6fb b (-0.22) = r6H b (-0.22) - (0.72 / (1 + (-0.22)) + 0.476 / (2 + (-0.22)) + 0.369 / (3 + (-0.22))) := by
    unfold r6T; simp only [Finset.sum_range_succ, Finset.sum_range_zero, r6fb]; norm_num
  have T0 : r6T 3 r6fb b (-0.22) ≤ 2.04 - (0.72 / (1 + (-0.22)) + 0.476 / (2 + (-0.22)) + 0.369 / (3 + (-0.22))) := by
    rw [e0]; exact sub_le_sub_right (r6_Hb22 hb hb') _
  have U0 := mul_le_mul_of_nonneg_left T0 (show (0:ℝ) ≤ -(-0.22) by norm_num)
  generalize r6T 3 r6fb b (-0.22) = R0 at U0 C
  have L : 0.37 - 0.9 * (2 * γ) ≤ r6LB (2 * γ) := (le_trans (le_max_left _ _) (le_max_right _ _))
  generalize r6T 3 r6fb b γ = R at C ⊢
  subst eg
  have hs1 : 0 ≤ 1 - s := sub_nonneg.2 s1
  have W0 := mul_le_mul_of_nonneg_left U0 hs1
  linear_combination C + L + W0

lemma r6_Bseg2 {b γ : ℝ} (hb : 0.2 ≤ b) (hb' : b ≤ 0.4) (g0 : 0 ≤ γ) (g1 : γ ≤ 0.255) :
    r6Q 3 r6fb r6tb 0.36 0 γ (r6LB (2 * γ) + γ * r6T 3 r6fb b γ) 0 := by
  have b0 : 0 < b := by linarith
  have b1 : b < 1 := by linarith
  have c0 := r6_c0 b0 b1 (r6_cb hb hb')
  obtain ⟨s, hs⟩ : ∃ s : ℝ, s = (γ - (0)) / ((0.255) - (0)) := ⟨_, rfl⟩
  have s0 : 0 ≤ s := by rw [hs]; exact div_nonneg (by linarith) (by norm_num)
  have s1 : s ≤ 1 := by rw [hs, div_le_one (by norm_num)]; linarith
  have eg : γ = (1 - s) * (0) + s * (0.255) := by rw [hs]; ring
  refine r6Q_mono (r6_gam3 r6_b0 r6_b5 s0 s1 eg rfl) ?_
  have C := r6_Tconc (N := 3) (f := r6fb) (g0 := 0) (g1 := 0.255) b0 b1 (by norm_num) (by norm_num) c0 s0 s1 eg
  have e1 : r6T 3 r6fb b (0.255) = r6H b (0.255) - (0.72 / (1 + (0.255)) + 0.476 / (2 + (0.255)) + 0.369 / (3 + (0.255))) := by
    unfold r6T; simp only [Finset.sum_range_succ, Finset.sum_range_zero, r6fb]; norm_num
  have T1 : 1.14 - (0.72 / (1 + (0.255)) + 0.476 / (2 + (0.255)) + 0.369 / (3 + (0.255))) ≤ r6T 3 r6fb b (0.255) := by
    rw [e1]; exact sub_le_sub_right (r6_Hb255 hb hb') _
  have U1 := mul_le_mul_of_nonneg_left T1 (show (0:ℝ) ≤ 0.255 by norm_num)
  generalize r6T 3 r6fb b (0.255) = R1 at U1 C
  have L : 0.37 ≤ r6LB (2 * γ) := (le_max_left _ _)
  generalize r6T 3 r6fb b γ = R at C ⊢
  subst eg
  have hs1 : 0 ≤ 1 - s := sub_nonneg.2 s1
  have W1 := mul_le_mul_of_nonneg_left U1 s0
  linear_combination C + L + W1

lemma r6_Lb {b γ : ℝ} (hb : 0.2 ≤ b) (hb' : b ≤ 0.4) (g0 : -0.4 ≤ γ) (g1 : γ ≤ 0.255) :
    r6Q 3 r6fb r6tb 0.36 0 γ (r6LB (2 * γ) + γ * r6T 3 r6fb b γ) 0 := by
  rcases le_total γ (-0.22) with h | h
  · exact r6_Bseg0 hb hb' g0 h
  rcases le_total γ 0 with h' | h'
  · exact r6_Bseg1 hb hb' h h'
  · exact r6_Bseg2 hb hb' h' g1

end
end Smol1
