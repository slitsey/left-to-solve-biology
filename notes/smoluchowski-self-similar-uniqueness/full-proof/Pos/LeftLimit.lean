import Pos.LeftLimit2
import Pos.LeftLimit3
/-! Uniform left limit (CONTINUATION-SHORT 2-3), assembled by compactness. -/
open MeasureTheory Set Filter Topology Real Bio.smoluchowski_self_similar_uniqueness
namespace Smol1
noncomputable section

/-- solutions are close to the constant one at small sizes, uniformly in the exponents -/
theorem left_key {K : Set (ℝ × ℝ)} (hK : IsCompact K) (h : ∀ q ∈ K, 0 < q.2 ∧ q.2 ≤ q.1 ∧ q.1 + q.2 < 1) {C : NNReal} {δ V ε : ℝ}
    (δ0 : 0 < δ) (ε0 : 0 < ε) : ∃ T : ℝ, ∀ q ∈ K, ∀ f : ℝ → ℝ, LipschitzWith C f → (∀ v, 0 ≤ f v ∧ f v ≤ C) →
      (∀ v ≤ V, δ ≤ f v) → (∀ v, f v = Lc q * LB q f v) → ∀ v ≤ T, |Lc q * f v - Lc q| < ε := by
  by_contra hc
  push Not at hc
  choose q hq f lf bf low eq v hv far using fun n : ℕ => hc (-(n:ℝ))
  obtain ⟨Q, QK, σ, F, σm, tq, lF, tF, eF⟩ := sol_limit hK (fun p hp => ⟨(h p hp).1, (h p hp).2.1, (h p hp).2.2⟩)
    (Lc_lim hK h) hq (g := fun n x => f n (v n + x)) (fun n => lip_add (lf n) _) (fun n x => bf n _) fun n x => by
      rw [LB_shift]; exact eq n _
  have vlim : Tendsto (fun n => v (σ n)) atTop atBot := tendsto_atBot_mono (fun n => hv (σ n))
    (tendsto_neg_atTop_atBot.comp (tendsto_natCast_atTop_atTop.comp σm.tendsto_atTop))
  have SF : LSol Q F δ C := ⟨h Q QK, lF, δ0, fun x => ⟨ge_of_tendsto (tF x) ((vlim.eventually_le_atBot (V - x)).mono
    fun n hn => low _ _ (by linarith only [hn])), le_of_tendsto' (tF x) fun n => (bf _ _).2⟩, eF⟩
  have t1 := Lc_lim hK h _ Q (fun n => hq (σ n)) QK tq
  have := ge_of_tendsto' ((t1.mul (tF 0)).sub t1).abs fun n => by simpa only [add_zero] using far (σ n)
  rw [SF.rigid 0, mul_one, sub_self, abs_zero] at this
  linarith only [this, ε0]

theorem left_limit {K : Set (ℝ × ℝ)} (hK : IsCompact K) (h : ∀ q ∈ K, 0 < q.2 ∧ q.2 ≤ q.1 ∧ q.1 + q.2 < 1) :
    ∃ c : ℝ × ℝ → ℝ, ∀ ε > 0, ∃ x₀ > 0, ∀ q ∈ K, 0 < c q ∧ ∀ φ, Pr q.1 q.2 φ →
      ∀ᵐ x ∂volume.restrict (Ioo 0 x₀), |x ^ (1 + q.1 + q.2) * φ x - c q| < ε := by
  refine ⟨Lc, fun ε ε0 => ?_⟩
  obtain ⟨C, δ, δ0, V, R⟩ := left_rep hK h
  obtain ⟨T, hT⟩ := left_key hK h (V := V) (C := C) δ0 ε0
  refine ⟨exp T, exp_pos T, fun q hq => ⟨Lc_pos (h q hq), fun φ p => ?_⟩⟩
  obtain ⟨f, lf, bf, low, eq, rep⟩ := R q hq φ p
  have rep' := ae_restrict_of_ae_restrict_of_subset (show Ioo (0:ℝ) (exp T) ⊆ Ioi 0 from fun _ hx => hx.1) rep
  filter_upwards [rep', ae_restrict_mem measurableSet_Ioo] with x e hx
  have x0 : 0 < x := hx.1
  have lx : log x ≤ T := by
    have := log_le_log x0 hx.2.le
    rwa [log_exp] at this
  have : x ^ (1 + q.1 + q.2) * φ x = Lc q * f (log x) := by
    have z : x ^ (1 + q.1 + q.2) * x ^ (-1 - q.1 - q.2) = 1 := by
      rw [← rpow_add x0, show 1 + q.1 + q.2 + (-1 - q.1 - q.2) = 0 by ring, rpow_zero]
    rw [e]
    linear_combination (Lc q * f (log x)) * z
  rw [this]
  exact hT q hq f lf bf low eq _ lx

end
end Smol1
