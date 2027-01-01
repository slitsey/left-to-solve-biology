import Piece1.Moments
import Piece1.Dilate

/-! Reduction of uniqueness to profiles with one matched moment. -/
open MeasureTheory Set Filter Topology Real Bio.smoluchowski_self_similar_uniqueness
open scoped ENNReal
namespace Smol1
noncomputable section

/-- Profiles with one matched moment coincide, hence profiles of equal mass coincide. -/
theorem unique_of_matched {α β q : ℝ} (hs : α + β < 1) (hq : α + β - q ≠ 0)
    (hi : ∀ ν, WP α β ν → HasMom ν q)
    (H : ∀ μ ν : Measure ℝ, WP α β μ → WP α β ν → Mom μ q = Mom ν q → μ = ν) : UniqueAt α β := by
  intro M hM φ ψ p p'
  obtain ⟨P, mP⟩ := bridge hs hM p
  obtain ⟨Q, mQ⟩ := bridge hs hM p'
  refine dens_inj hs p p' ?_
  set μ := ENNReal.ofReal (1 - (α + β)) • dens φ
  set ν := ENNReal.ofReal (1 - (α + β)) • dens ψ
  have m1 := mom_pos P (hi μ P)
  have m2 := mom_pos Q (hi ν Q)
  have r : 0 < Mom μ q / Mom ν q := div_pos m1 m2
  set κ := (Mom μ q / Mom ν q) ^ (α + β - q)⁻¹ with hκd
  have hκ : 0 < κ := Real.rpow_pos_of_pos r _
  have e : μ = dil α β κ ν := by
    refine H _ _ P (dil_wp hκ Q) ?_
    rw [dil_mom hκ Q, hκd, Real.rpow_inv_rpow r.le hq, div_mul_cancel₀ _ m2.ne']
  have k1 : κ ^ (α + β - 1) = 1 := by
    have h := mP
    rw [e, dil_mom hκ Q, mQ] at h
    have : 0 < (1 - (α + β)) * M := mul_pos (by linarith) hM
    exact (mul_eq_right₀ this.ne').1 h
  have k : κ = 1 := Real.rpow_left_injOn (show α + β - 1 ≠ 0 by linarith) hκ.le
    (zero_le_one' ℝ) (k1.trans (Real.one_rpow _).symm)
  rw [e, k]
  simp [dil]

end
end Smol1
