import Piece1.Common

/-! Injectivity of `Tr`. The Hausdorff moment step is adapted from `smol-mixed/lean/Smol/Dilate.lean`. -/
open MeasureTheory Set Filter Topology Real Bio.smoluchowski_self_similar_uniqueness
open scoped ENNReal
namespace Smol1
noncomputable section

/-- Finite measures on `ℝ` with values of `Y` in `[0,1]` and equal moments of `Y`. -/
lemma lap_moments {α β : Measure ℝ} [IsFiniteMeasure α] [IsFiniteMeasure β] {Y : ℝ → ℝ} (mY : Measurable Y)
  (hα : ∀ᵐ x ∂α, ‖Y x‖ ≤ 1) (hβ : ∀ᵐ x ∂β, ‖Y x‖ ≤ 1) (h : ∀ n : ℕ, ∫ x, Y x ^ n ∂α = ∫ x, Y x ^ n ∂β) :
  α.map Y = β.map Y := by
 have key : ∀ (ρ : Measure ℝ) [IsFiniteMeasure ρ], (∀ᵐ x ∂ρ, ‖Y x‖ ≤ 1) → ∀ z : ℂ,
   ProbabilityTheory.complexMGF Y ρ z = ∑' n : ℕ, z ^ n / n.factorial * ((∫ x, Y x ^ n ∂ρ : ℝ) : ℂ) := by
  intro ρ _ hρ z
  have b : ∀ n : ℕ, ∀ᵐ x ∂ρ, ‖z ^ n / n.factorial * ((Y x ^ n : ℝ) : ℂ)‖ ≤ ‖z‖ ^ n / n.factorial := fun n => hρ.mono fun x hx => by
   rw [norm_mul, norm_div, norm_pow, Complex.norm_natCast, Complex.norm_real, norm_pow]
   exact mul_le_of_le_one_right (by positivity) (pow_le_one₀ (norm_nonneg _) hx)
  have S : Summable fun n : ℕ => ∫ x, ‖z ^ n / n.factorial * ((Y x ^ n : ℝ) : ℂ)‖ ∂ρ :=
   .of_nonneg_of_le (fun n => integral_nonneg fun x => norm_nonneg _) (fun n =>
    (integral_mono_of_nonneg (.of_forall fun _ => norm_nonneg _) (integrable_const _) (b n)).trans_eq
     (by rw [integral_const, smul_eq_mul, mul_comm])) ((summable_pow_div_factorial ‖z‖).mul_right (ρ.real univ))
  simp only [← integral_complex_ofReal, ← integral_const_mul]
  rw [integral_tsum_of_summable_integral_norm (fun n => .of_bound (by fun_prop) _ (b n)) S]
  refine integral_congr_ae (.of_forall fun x => ?_)
  simp only [Complex.exp_eq_exp_ℂ, NormedSpace.exp_eq_tsum_div, mul_pow, div_mul_eq_mul_div, Complex.ofReal_pow]
 refine Measure.ext_of_complexMGF_eq mY.aemeasurable mY.aemeasurable (funext fun z => ?_)
 simp only [key α hα, key β hβ, h]

/-- `Tr_q` determines a measure: apply `lap_moments` to `x^{1+q} e^{-x} dμ` and `Y = e^{-x}`. -/
theorem tr_injective {q : ℝ} {μ ν : Measure ℝ} (pμ : ∀ᵐ x ∂μ, 0 < x) (pν : ∀ᵐ x ∂ν, 0 < x) [SigmaFinite μ] [SigmaFinite ν]
  (iμ : HasMom μ (1 + q)) (iν : HasMom ν (1 + q))
  (h : ∀ s, 0 < s → Tr μ q s = Tr ν q s) : μ = ν := by
 set w : ℝ → ℝ := fun x => x ^ (1 + q) * exp (-x) with hw
 have mw : Measurable w := by fun_prop
 have w0 : ∀ x : ℝ, 0 < x → 0 < w x := fun x hx => mul_pos (rpow_pos_of_pos hx _) (exp_pos _)
 have fin : ∀ ρ : Measure ℝ, (∀ᵐ x ∂ρ, 0 < x) → HasMom ρ (1 + q) →
   IsFiniteMeasure (ρ.withDensity fun x => ENNReal.ofReal (w x)) := fun ρ p i =>
  isFiniteMeasure_withDensity_ofReal ((exp_int p zero_le_one i).congr (.of_forall fun x => by simp only [hw, one_mul])).2
 have := fin μ pμ iμ
 have := fin ν pν iν
 have back : ∀ ρ : Measure ℝ, (∀ᵐ x ∂ρ, 0 < x) →
   (ρ.withDensity fun x => ENNReal.ofReal (w x)).withDensity (fun x => ENNReal.ofReal (w x))⁻¹ = ρ := fun ρ p =>
  withDensity_inv_same mw.ennreal_ofReal (p.mono fun x hx => (ENNReal.ofReal_pos.2 (w0 x hx)).ne')
   (.of_forall fun _ => ENNReal.ofReal_ne_top)
 have tr : ∀ ρ : Measure ℝ, (∀ᵐ x ∂ρ, 0 < x) → ∀ n : ℕ,
   ∫ x, exp (-x) ^ n ∂(ρ.withDensity fun x => ENNReal.ofReal (w x)) = Td ρ q (n + 1) := fun ρ p n => by
  rw [(int_wd mw (p.mono fun x hx => (w0 x hx).le) _).1]
  refine integral_congr_ae (.of_forall fun x => ?_)
  simp only [hw]
  rw [mul_assoc, ← exp_nat_mul, ← exp_add]; congr 2; ring
 have le1 : ∀ ρ : Measure ℝ, (∀ᵐ x ∂ρ, 0 < x) → ∀ᵐ x ∂(ρ.withDensity fun x => ENNReal.ofReal (w x)), ‖exp (-x)‖ ≤ 1 :=
  fun ρ p => (withDensity_absolutelyContinuous ρ _).ae_le (p.mono fun x hx => by
   rw [norm_of_nonneg (exp_pos _).le, exp_le_one_iff]; linarith)
 rw [← back μ pμ, ← back ν pν, ((by fun_prop : Continuous fun x : ℝ => exp (-x)).measurableEmbedding
  fun x y e => neg_injective (exp_injective e)).map_injective (lap_moments (by fun_prop) (le1 μ pμ) (le1 ν pν) fun n => ?_)]
 rw [tr μ pμ, tr ν pν]
 have hs : (0:ℝ) < n + 1 := by positivity
 exact (tr_deriv pμ hs iμ).unique ((tr_deriv pν hs iν).congr_of_eventuallyEq
  (by filter_upwards [Ioi_mem_nhds hs] with t ht using h t ht))

end
end Smol1
