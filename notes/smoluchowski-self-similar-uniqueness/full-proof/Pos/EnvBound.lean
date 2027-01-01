import Pos.inf2_Env
/-! CONTINUATION-SHORT 1: the weighted bound, uniform for exponents in a compact set. -/
open MeasureTheory Set Filter Topology Real Bio.smoluchowski_self_similar_uniqueness
namespace Smol1
noncomputable section

theorem env_delta {K : Set (ℝ × ℝ)} (hK : IsCompact K) (h : ∀ q ∈ K, 0 < q.2 ∧ q.2 ≤ q.1 ∧ q.1 + q.2 < 1) :
    ∃ δ > 0, ∀ q ∈ K, δ ≤ q.2 ∧ q.2 ≤ q.1 ∧ q.1 + q.2 ≤ 1 - δ := by
  rcases K.eq_empty_or_nonempty with rfl | ne
  · exact ⟨1, one_pos, fun q hq => absurd hq (notMem_empty q)⟩
  have c : ContinuousOn (fun q : ℝ × ℝ => min q.2 (1 - q.1 - q.2)) K := by fun_prop
  obtain ⟨m, hm, hmin⟩ := hK.exists_isMinOn ne c
  obtain ⟨h1, _, h3⟩ := h m hm
  refine ⟨min m.2 (1 - m.1 - m.2), lt_min h1 (by linarith), fun q hq => ?_⟩
  have le : min m.2 (1 - m.1 - m.2) ≤ min q.2 (1 - q.1 - q.2) := hmin hq
  exact ⟨le.trans (min_le_left _ _), (h q hq).2.1, by linarith [le.trans (min_le_right _ _)]⟩

/-- uniform weighted bound (CONTINUATION-SHORT 1) -/
theorem env_bound {K : Set (ℝ × ℝ)} (hK : IsCompact K) (h : ∀ q ∈ K, 0 < q.2 ∧ q.2 ≤ q.1 ∧ q.1 + q.2 < 1) :
    ∃ C, ∀ q ∈ K, ∀ φ, Pr q.1 q.2 φ → ∀ᵐ x ∂volume.restrict (Ioi 0), φ x ≤ C * x ^ (-1 - q.1 - q.2) * (1 + x) ^ (-3 : ℝ) := by
  obtain ⟨δ, δ0, hδ⟩ := env_delta hK h
  obtain ⟨C, C0, hC⟩ := env_uni δ0
  refine ⟨C, fun q hq φ p => ?_⟩
  obtain ⟨h1, h2, h3⟩ := hδ q hq
  filter_upwards [hC q.1 q.2 h1 h2 h3 φ p, ae_restrict_mem measurableSet_Ioi] with t ht (t0 : 0 < t)
  rw [show -1 - q.1 - q.2 = -(1 + (q.1 + q.2)) by ring, rpow_neg t0.le, rpow_neg (by linarith : (0:ℝ) ≤ 1 + t),
    show (1 + t) ^ (3:ℝ) = (1 + t) ^ 3 by exact_mod_cast rpow_natCast (1 + t) 3, mul_assoc, ← mul_inv, ← div_eq_mul_inv,
    le_div_iff₀ (mul_pos (rpow_pos_of_pos t0 _) (by positivity)), mul_comm]
  exact ht

end
end Smol1
