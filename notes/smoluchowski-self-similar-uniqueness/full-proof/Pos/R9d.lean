import Pos.R9b
import Pos.Gam
/-! R9, the series `H` and the elementary facts about it. -/
open MeasureTheory Set Filter Topology Real Bio.smoluchowski_self_similar_uniqueness
namespace Smol1
noncomputable section

def r9H (j γ : ℝ) : ℝ := ∑' i : ℕ, hc j (i + 1) / j / (i + 1 + γ)

lemma r9H_sum {j γ : ℝ} (j0 : 0 < j) (j1 : j < 1) (g : -1 < γ) : Summable fun i : ℕ => hc j (i + 1) / j / (i + 1 + γ) := by
  have s1 : Summable fun i : ℕ => hc j (i + 1) / (i + 1) / (j * min 1 (1 + γ)) := (summable_hc_div j0 j1).div_const _
  have m0 : 0 < min 1 (1 + γ) := lt_min one_pos (by linarith)
  have p : ∀ i : ℕ, min 1 (1 + γ) * (i + 1) ≤ i + 1 + γ := fun i => by
    have i0 : (0:ℝ) ≤ i := Nat.cast_nonneg i
    have h1 := mul_le_mul_of_nonneg_right (min_le_left 1 (1 + γ)) i0
    have h2 := min_le_right 1 (1 + γ)
    linarith
  refine Summable.of_nonneg_of_le (fun i => div_nonneg (div_nonneg (hc_nonneg j0 j1.le _) j0.le)
    (le_trans (by positivity) (p i))) (fun i => ?_) s1
  have c0 := hc_nonneg j0 j1.le (i + 1)
  rw [div_div, div_div]
  refine div_le_div_of_nonneg_left c0 (by positivity) ?_
  have := mul_le_mul_of_nonneg_left (p i) j0.le
  linarith

lemma r9H0 {j : ℝ} (j0 : 0 < j) (j1 : j < 1) : r9H j 0 = (1 - (j + j ^ 2) / 2) + S2 j / j := by
  unfold r9H
  rw [(r9H_sum j0 j1 (by norm_num)).tsum_eq_zero_add]
  congr 1
  · rw [zero_add, Nat.cast_zero, add_zero, zero_add, div_one, hc_one j0.ne']
  · unfold S2
    rw [← tsum_div_const]; congr 1; funext i
    push_cast; rw [add_zero, show ((i:ℝ) + 1 + 1) = i + 2 by ring, show i + 1 + 1 = i + 2 by ring]; ring

/-- the split off of the first term, compared with `H(0)` -/
lemma r9H_split {j γ : ℝ} (j0 : 0 < j) (j1 : j < 1) (g : -1 < γ) :
    r9H j γ = (1 - (j + j ^ 2) / 2) / (1 + γ) + ∑' i : ℕ, hc j (i + 1 + 1) / j / (((i + 1 : ℕ) : ℝ) + 1 + γ)
    ∧ Summable (fun i : ℕ => hc j (i + 1 + 1) / j / (((i + 1 : ℕ) : ℝ) + 1 + γ)) := by
  have s := r9H_sum j0 j1 g
  refine ⟨?_, (summable_nat_add_iff 1).2 s⟩
  unfold r9H
  rw [s.tsum_eq_zero_add]
  congr 1
  rw [zero_add, Nat.cast_zero, zero_add, hc_one j0.ne']

lemma r9H_neg {j γ : ℝ} (j0 : 0 < j) (j1 : j < 1) (g : -1 < γ) (g0 : γ ≤ 0) :
    r9H j γ ≤ (1 - (j + j ^ 2) / 2) / (1 + γ) + (S2 j / j) / (1 + γ / 2) := by
  obtain ⟨e, s⟩ := r9H_split j0 j1 g
  obtain ⟨e0, s0⟩ := r9H_split j0 j1 (γ := 0) (by norm_num)
  have h0 : S2 j / j = ∑' i : ℕ, hc j (i + 1 + 1) / j / (((i + 1 : ℕ) : ℝ) + 1 + 0) := by
    have h := r9H0 j0 j1
    rw [e0, add_zero (1:ℝ), div_one] at h; linarith
  rw [e, h0, ← tsum_div_const]
  refine add_le_add le_rfl (s.tsum_le_tsum (fun i => ?_) (s0.div_const _))
  have c0 := div_nonneg (hc_nonneg j0 j1.le (i + 1 + 1)) j0.le
  have i0 : (0:ℝ) ≤ i := Nat.cast_nonneg i
  rw [add_zero, div_div (hc j (i + 1 + 1) / j)]
  refine div_le_div_of_nonneg_left c0 (mul_pos (by positivity) (by linarith)) ?_
  push_cast
  nlinarith [mul_nonpos_of_nonneg_of_nonpos i0 g0]

lemma r9H_ge {j γ : ℝ} (j0 : 0 < j) (j1 : j < 1) (g0 : 0 ≤ γ) :
    (1 - (j + j ^ 2) / 2) / (1 + γ) + (S2 j / j) / (1 + γ / 2) ≤ r9H j γ := by
  obtain ⟨e, s⟩ := r9H_split j0 j1 (γ := γ) (by linarith)
  obtain ⟨e0, s0⟩ := r9H_split j0 j1 (γ := 0) (by norm_num)
  have h0 : S2 j / j = ∑' i : ℕ, hc j (i + 1 + 1) / j / (((i + 1 : ℕ) : ℝ) + 1 + 0) := by
    have h := r9H0 j0 j1
    rw [e0, add_zero (1:ℝ), div_one] at h; linarith
  rw [e, h0, ← tsum_div_const]
  refine add_le_add le_rfl ((s0.div_const _).tsum_le_tsum (fun i => ?_) s)
  have c0 := div_nonneg (hc_nonneg j0 j1.le (i + 1 + 1)) j0.le
  have i0 : (0:ℝ) ≤ i := Nat.cast_nonneg i
  rw [add_zero, div_div (hc j (i + 1 + 1) / j)]
  refine div_le_div_of_nonneg_left c0 (by positivity) ?_
  push_cast
  nlinarith [mul_nonneg i0 g0]

lemma r9H_sub {j γ : ℝ} (j0 : 0 < j) (j1 : j < 1) (g0 : 0 ≤ γ) (N : ℕ) (f : ℕ → ℝ) (hf : ∀ i ∈ Finset.range N, f i ≤ hc j (i + 1) / j) :
    r9H j γ ≤ r9H j 0 - ∑ i ∈ Finset.range N, f i * (γ / ((i + 1) * (i + 1 + γ))) := by
  have s := r9H_sum j0 j1 (γ := γ) (by linarith)
  have s0 := r9H_sum j0 j1 (γ := 0) (by norm_num)
  set F : ℕ → ℝ := fun i => hc j (i + 1) / j / (i + 1 + 0) - hc j (i + 1) / j / (i + 1 + γ) with hF
  have e : ∀ i : ℕ, F i = hc j (i + 1) / j * (γ / ((i + 1) * (i + 1 + γ))) := fun i => by
    have : (0:ℝ) < i + 1 := by positivity
    have : (0:ℝ) < i + 1 + γ := by linarith
    simp only [hF]; rw [add_zero]; generalize hc j (i + 1) / j = c; field_simp; ring
  have w : ∀ i : ℕ, 0 ≤ γ / ((i + 1) * (i + 1 + γ)) := fun i => by
    have : (0:ℝ) < i + 1 := by positivity
    exact div_nonneg g0 (mul_nonneg this.le (by linarith))
  have h1 : ∑ i ∈ Finset.range N, F i ≤ ∑' i, F i :=
    (s0.sub s).sum_le_tsum _ fun i _ => by
      rw [e]; exact mul_nonneg (div_nonneg (hc_nonneg j0 j1.le _) j0.le) (w i)
  have h2 : ∑ i ∈ Finset.range N, f i * (γ / ((i + 1) * (i + 1 + γ))) ≤ ∑ i ∈ Finset.range N, F i :=
    Finset.sum_le_sum fun i hi => by rw [e]; exact mul_le_mul_of_nonneg_right (hf i hi) (w i)
  have h3 : ∑' i, F i = r9H j 0 - r9H j γ := s0.tsum_sub s
  linarith

/-- `(τ - γ) (H - Σ f/(i+γ))` is convex in `γ` -/
lemma r9W_conv {j τ γ0 γ1 s : ℝ} (j0 : 0 < j) (j1 : j < 1) (τ0 : 0 ≤ τ) (g0 : -1 < γ0) (g1 : -1 < γ1) (s0 : 0 ≤ s) (s1 : s ≤ 1)
    (N : ℕ) (f : ℕ → ℝ) (hf : ∀ i ∈ Finset.range N, f i ≤ hc j (i + 1) / j) :
    (τ - ((1 - s) * γ0 + s * γ1)) * (r9H j ((1 - s) * γ0 + s * γ1) - ∑ i ∈ Finset.range N, f i / (i + 1 + ((1 - s) * γ0 + s * γ1)))
    ≤ (1 - s) * ((τ - γ0) * (r9H j γ0 - ∑ i ∈ Finset.range N, f i / (i + 1 + γ0)))
      + s * ((τ - γ1) * (r9H j γ1 - ∑ i ∈ Finset.range N, f i / (i + 1 + γ1))) := by
  set γ := (1 - s) * γ0 + s * γ1 with hγ
  have g : -1 < γ := by
    rcases s0.eq_or_lt with h | h
    · rw [hγ, ← h]; linarith
    · have := mul_lt_mul_of_pos_left g1 h
      have := mul_le_mul_of_nonneg_left g0.le (sub_nonneg.2 s1)
      linarith
  set w : ℕ → ℝ := fun i => hc j (i + 1) / j - (if i ∈ Finset.range N then f i else 0) with hw
  have w0 : ∀ i, 0 ≤ w i := fun i => by
    simp only [hw]; split_ifs with h
    · linarith [hf i h]
    · have := div_nonneg (hc_nonneg j0 j1.le (i + 1)) j0.le; linarith
  have rep : ∀ x : ℝ, -1 < x → HasSum (fun i : ℕ => w i * ((τ - x) / (i + 1 + x)))
      ((τ - x) * (r9H j x - ∑ i ∈ Finset.range N, f i / (i + 1 + x))) := fun x hx => by
    have h1 : HasSum (fun i : ℕ => hc j (i + 1) / j / (i + 1 + x)) (r9H j x) := (r9H_sum j0 j1 hx).hasSum
    have h2 : HasSum (fun i : ℕ => (if i ∈ Finset.range N then f i else 0) / (i + 1 + x))
        (∑ i ∈ Finset.range N, f i / (i + 1 + x)) := by
      have h := hasSum_sum_of_ne_finset_zero (s := Finset.range N)
        (f := fun i : ℕ => (if i ∈ Finset.range N then f i else 0) / (i + 1 + x)) (L := SummationFilter.unconditional ℕ)
        (fun i hi => by rw [if_neg hi, zero_div])
      rw [show ∑ i ∈ Finset.range N, f i / (i + 1 + x) = ∑ i ∈ Finset.range N, (if i ∈ Finset.range N then f i else 0) / (i + 1 + x)
        from Finset.sum_congr rfl fun i hi => by rw [if_pos hi]]
      exact h
    refine ((h1.sub h2).mul_left (τ - x)).congr_fun fun i => ?_
    simp only [hw]; ring
  refine hasSum_le (fun i => ?_) (rep γ g) (((rep γ0 g0).mul_left (1 - s)).add ((rep γ1 g1).mul_left s))
  have i0 : (0:ℝ) ≤ i := Nat.cast_nonneg i
  have key : (τ - γ) / (i + 1 + γ) ≤ (1 - s) * ((τ - γ0) / (i + 1 + γ0)) + s * ((τ - γ1) / (i + 1 + γ1)) := by
    have c : ((i:ℝ) + 1 + γ)⁻¹ ≤ (1 - s) * (i + 1 + γ0)⁻¹ + s * (i + 1 + γ1)⁻¹ := by
      have p0 : (0:ℝ) < i + 1 + γ0 := by linarith
      have p1 : (0:ℝ) < i + 1 + γ1 := by linarith
      have p : (0:ℝ) < i + 1 + γ := by linarith
      have e : (1 - s) * (i + 1 + γ0)⁻¹ + s * (i + 1 + γ1)⁻¹ - ((i:ℝ) + 1 + γ)⁻¹
          = s * (1 - s) * (γ0 - γ1) ^ 2 / ((i + 1 + γ0) * (i + 1 + γ1) * (i + 1 + γ)) := by
        have a0 := p0.ne'; have a1 := p1.ne'; have a := p.ne'
        field_simp
        rw [hγ]; ring
      have : 0 ≤ s * (1 - s) * (γ0 - γ1) ^ 2 / ((i + 1 + γ0) * (i + 1 + γ1) * (i + 1 + γ)) :=
        div_nonneg (mul_nonneg (mul_nonneg s0 (sub_nonneg.2 s1)) (sq_nonneg _)) (mul_pos (mul_pos p0 p1) p).le
      linarith
    have e : ∀ x : ℝ, -1 < x → (τ - x) / (i + 1 + x) = (τ + i + 1) * (i + 1 + x)⁻¹ - 1 := fun x hx => by
      have : (i + 1 + x : ℝ) ≠ 0 := by
        have : (0:ℝ) < i + 1 + x := by linarith
        exact this.ne'
      field_simp; ring
    rw [e γ g, e γ0 g0, e γ1 g1]
    have := mul_le_mul_of_nonneg_left c (show (0:ℝ) ≤ τ + i + 1 by linarith)
    linarith
  have := mul_le_mul_of_nonneg_left key (w0 i)
  linarith
end
end Smol1
