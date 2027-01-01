import Pos.R6c
import Pos.R6e
/-! R6: gamma bounds on the region and the square `M`. -/
open Set Real
namespace Smol1
noncomputable section

lemma r6_G32 : -0.12079 ≤ lG (3 / 2) ∧ lG (3 / 2) ≤ -0.12069 := by
  have g := Gamma32
  have G0 : 0 < Gamma (3 / 2) := Gamma_pos_of_pos (by norm_num)
  unfold lG
  constructor
  · rw [le_log_iff_exp_le G0]
    refine le_trans ?_ g.1
    rw [show (-0.12079:ℝ) = -(0.12079) by norm_num, exp_neg, inv_le_comm₀ (exp_pos _) (by norm_num)]
    refine le_trans ?_ (sum_le_exp_of_nonneg (by norm_num : (0:ℝ) ≤ 0.12079) 6)
    norm_num [Finset.sum_range_succ, Nat.factorial]
  · rw [log_le_iff_le_exp G0]
    refine g.2.trans ?_
    have h := Real.exp_bound' (x := 0.12069) (by norm_num) (by norm_num) (n := 5) (by norm_num)
    rw [show (-0.12069:ℝ) = -(0.12069) by norm_num, exp_neg, le_inv_comm₀ (by norm_num) (exp_pos _)]
    refine h.trans ?_
    norm_num [Finset.sum_range_succ, Nat.factorial]

lemma r6_lG1 : lG 1 = 0 ∧ lG 2 = 0 := by
  unfold lG; rw [Gamma_one, Gamma_two, log_one]; exact ⟨rfl, rfl⟩

/-- `Γ(2-a)` and `Γ(2-b)` on the region -/
lemma r6_Ga {a : ℝ} (h : 0.6 ≤ a) (h' : a ≤ 2 / 3) :
    0.878 ≤ Gamma (2 - a) ∧ Gamma (2 - a) ≤ exp (-(0.2413 * (1 - a))) := by
  have G0 : 0 < Gamma (2 - a) := Gamma_pos_of_pos (by linarith)
  have g := r6_G32
  constructor
  · have sl : lG (3 / 2) - lG (2 - a) ≤ 0.053 * (3 / 2 - (2 - a)) := by
      have m := r6_mid (m := 1.51) (h := 0.01) (by norm_num) (by norm_num)
      have l351 : log (1.51 + 2) ≤ 1.2557 := by
        refine log_le_of (by norm_num) 1 0.2557 (by norm_num) (by norm_num) rfl ?_
        norm_num [Finset.sum_range_succ, Nat.factorial]
      have S : lG (1.52) - lG (3 / 2) ≤ 0.053 * 0.02 := by
        rw [show (1.52:ℝ) = 1.51 + 0.01 by norm_num, show (3 / 2 : ℝ) = 1.51 - 0.01 by norm_num]
        refine m.trans ?_
        norm_num at l351 ⊢
        linarith only [l351]
      have c := lG_conv.slope_mono_adjacent (x := 2 - a) (y := 3 / 2) (z := 1.52)
        (by exact mem_Ioi.2 (by linarith)) (by norm_num) (by linarith) (by norm_num)
      have d : 0 < 3 / 2 - (2 - a) := by linarith
      rw [div_le_iff₀ d] at c
      refine c.trans (mul_le_mul_of_nonneg_right ?_ d.le)
      rw [div_le_iff₀ (by norm_num)]
      norm_num at S ⊢
      linarith only [S]
    have low : -0.1297 ≤ lG (2 - a) := by linarith only [sl, g.1, h']
    have e : exp (-0.1297) ≤ Gamma (2 - a) := by
      unfold lG at low; exact (le_log_iff_exp_le G0).1 low
    refine le_trans ?_ e
    rw [show (-0.1297:ℝ) = -(0.1297) by norm_num, exp_neg, le_inv_comm₀ (by norm_num) (exp_pos _)]
    have h5 := Real.exp_bound' (x := 0.1297) (by norm_num) (by norm_num) (n := 5) (by norm_num)
    refine h5.trans ?_
    norm_num [Finset.sum_range_succ, Nat.factorial]
  · have s0 : 0 ≤ 2 * (1 - a) := by linarith
    have s1 : 2 * (1 - a) ≤ 1 := by linarith
    have c := lG_conv.2 (x := 1) (by norm_num) (y := 3 / 2) (by norm_num) (sub_nonneg.2 s1) s0 (sub_add_cancel _ _)
    simp only [smul_eq_mul] at c
    rw [show (1 - 2 * (1 - a)) * 1 + 2 * (1 - a) * (3 / 2) = 2 - a by ring, r6_lG1.1] at c
    have m := mul_le_mul_of_nonneg_left g.2 s0
    have : lG (2 - a) ≤ -(0.2413 * (1 - a)) := by linarith only [c, m, s0]
    unfold lG at this
    exact (log_le_iff_le_exp G0).1 this

lemma r6_Gb {b : ℝ} (h : 0.2 ≤ b) (h' : b ≤ 0.4) : exp (-0.117) ≤ Gamma (2 - b) := by
  have G0 : 0 < Gamma (2 - b) := Gamma_pos_of_pos (by linarith)
  have g := r6_G32
  have at16 : -0.117 ≤ lG 1.6 := by
    have m := r6_mid (m := 1.8) (h := 0.2) (by norm_num) (by norm_num)
    have l38 : log (1.8 + 2) ≤ 1.3352 := by
      refine log_le_of (by norm_num) 1 0.3352 (by norm_num) (by norm_num) rfl ?_
      norm_num [Finset.sum_range_succ, Nat.factorial]
    rw [show (1.8:ℝ) + 0.2 = 2 by norm_num, show (1.8:ℝ) - 0.2 = 1.6 by norm_num, r6_lG1.2] at m
    norm_num at l38 m ⊢
    linarith only [l38, m]
  have low : -0.117 ≤ lG (2 - b) := by
    rcases eq_or_lt_of_le (show 1.6 ≤ 2 - b by linarith) with e | e
    · rw [← e]; exact at16
    have c := lG_conv.slope_mono_adjacent (x := 3 / 2) (y := 1.6) (z := 2 - b)
      (by norm_num) (mem_Ioi.2 (by linarith)) (by norm_num) e
    have s : 0 ≤ (lG 1.6 - lG (3 / 2)) / (1.6 - 3 / 2) := div_nonneg (by linarith only [at16, g.2]) (by norm_num)
    have := (le_div_iff₀ (sub_pos.2 e)).1 (s.trans c)
    linarith only [this, at16]
  unfold lG at low
  exact (le_log_iff_exp_le G0).1 low

/-- the square `M = d+S-J*` -/
lemma r6_M {d S ρ : ℝ} (d0 : 0 ≤ d) (S0 : 0 ≤ S) (ρ0 : 0 < ρ) (k : ρ * (S + d) ≤ 1) :
    ρ * (1 - ρ * (S + d) / 2) * (d - S) ^ 2 ≤ d + S - (d * exp (ρ * (S - d)) + S / exp (ρ * (S - d))) ∧
      d + S - (d * exp (ρ * (S - d)) + S / exp (ρ * (S - d))) ≤ ρ * (d - S) ^ 2 := by
  obtain ⟨t, ht⟩ : ∃ t, t = ρ * (S - d) := ⟨_, rfl⟩
  rw [← ht, div_eq_mul_inv S, ← exp_neg]
  constructor
  swap
  · have h1 := mul_le_mul_of_nonneg_left (add_one_le_exp t) d0
    have h2 := mul_le_mul_of_nonneg_left (add_one_le_exp (-t)) S0
    have e : ρ * (d - S) ^ 2 = t * (S - d) := by rw [ht]; ring
    linarith only [h1, h2, e]
  obtain ⟨u, hu⟩ : ∃ u, u = t / 2 := ⟨_, rfl⟩
  obtain ⟨s, hs⟩ : ∃ s, s = sinh u := ⟨_, rfl⟩
  obtain ⟨c, hc⟩ : ∃ c, c = cosh u := ⟨_, rfl⟩
  obtain ⟨κ, hκ⟩ : ∃ κ, κ = ρ * (S + d) / 2 := ⟨_, rfl⟩
  have κ0 : 0 ≤ κ := by rw [hκ]; exact div_nonneg (mul_nonneg ρ0.le (by linarith)) zero_le_two
  have κ1 : κ ≤ 1 := by rw [hκ]; linarith
  have c1 : 1 ≤ c := hc ▸ one_le_cosh u
  have ep : exp u = c + s := by rw [hs, hc]; exact (cosh_add_sinh u).symm
  have em : exp (-u) = c - s := by rw [hs, hc]; exact (cosh_sub_sinh u).symm
  have cs : c ^ 2 - s ^ 2 = 1 := by rw [hs, hc]; exact cosh_sq_sub_sinh_sq u
  have e1 : exp t = (c + s) ^ 2 := by rw [← ep, sq, ← exp_add, hu]; congr 1; ring
  have e2 : exp (-t) = (c - s) ^ 2 := by rw [← em, sq, ← exp_add, hu]; congr 1; ring
  have eM : ρ * (d + S - (d * exp t + S * exp (-t))) = 4 * s * (u * c - κ * s) := by
    have eS : ρ * (S - d) = 2 * u := by rw [hu, ← ht]; ring
    have eT : ρ * (S + d) = 2 * κ := by rw [hκ]; ring
    have eS' : ρ * S = κ + u := by linear_combination (eS + eT) / 2
    have ed' : ρ * d = κ - u := by linear_combination (eT - eS) / 2
    rw [e1, e2]
    linear_combination (1 - (c + s) ^ 2) * ed' + (1 - (c - s) ^ 2) * eS' - 2 * κ * cs
  have key : (1 - κ) * u ^ 2 ≤ s * (u * c - κ * s) := by
    have main : ∀ v : ℝ, 0 ≤ v → (1 - κ) * v ^ 2 ≤ sinh v * (v * cosh v - κ * sinh v) := by
      intro v v0
      have h1 : v ≤ sinh v := self_le_sinh_iff.2 v0
      have h2 : sinh v ≤ v * cosh v := by
        have m : MonotoneOn (fun x : ℝ => x * cosh x - sinh x) (Ici 0) := by
          have D : ∀ x : ℝ, HasDerivAt (fun x : ℝ => x * cosh x - sinh x) (x * sinh x) x := fun x => by
            have h := ((hasDerivAt_id x).mul (hasDerivAt_cosh x)).sub (hasDerivAt_sinh x)
            exact h.congr_deriv (by simp only [id]; ring)
          refine monotoneOn_of_hasDerivWithinAt_nonneg (f' := fun x => x * sinh x) (convex_Ici 0)
            (fun x _ => (D x).continuousAt.continuousWithinAt) (fun x _ => (D x).hasDerivWithinAt) (fun x hx => ?_)
          rw [interior_Ici] at hx
          exact mul_nonneg hx.le (sinh_nonneg_iff.2 hx.le)
        have := m (show (0:ℝ) ∈ Ici 0 by simp) (show v ∈ Ici 0 from v0) v0
        simp only [zero_mul, sinh_zero, sub_zero] at this
        linarith only [this]
      have h3 : (1 - κ) * v ≤ v * cosh v - κ * sinh v := by
        have a := mul_le_mul_of_nonneg_left h2 κ0
        have b := mul_le_mul_of_nonneg_left (one_le_cosh v) (mul_nonneg (sub_nonneg.2 κ1) v0)
        linarith only [a, b]
      have := mul_le_mul h1 h3 (mul_nonneg (sub_nonneg.2 κ1) v0) (v0.trans h1)
      linarith only [this]
    rw [hs, hc]
    rcases le_total 0 u with h | h
    · exact main u h
    · have := main (-u) (by linarith)
      rw [sinh_neg, cosh_neg] at this
      linear_combination this
  have e : ρ * (ρ * (1 - κ) * (d - S) ^ 2) = 4 * ((1 - κ) * u ^ 2) := by
    have : u = ρ * (S - d) / 2 := by rw [hu, ht]
    rw [this]; ring
  rw [← hκ]
  refine le_of_mul_le_mul_left ?_ ρ0
  rw [e, eM]; linarith only [key]

end
end Smol1
