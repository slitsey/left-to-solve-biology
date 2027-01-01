import Pos.inf2_Test
import Pos.Gam1
/-! The pairing of the past with `N` futures, and the multiplier structure with arbitrary short coefficients. -/
open MeasureTheory Set Filter Topology Real Bio.smoluchowski_self_similar_uniqueness
namespace Smol1
noncomputable section

/-- positivity of the arrow-shaped quadratic form left after pairing `N` futures -/
def r9Q (N : ℕ) (f η θ : ℕ → ℝ) (v τ γ D : ℝ) : Prop := ∀ (a y : ℝ) (b : ℕ → ℝ),
  0 ≤ v * (1 - γ) * a ^ 2
    + ∑ i ∈ Finset.range N, (η i * (i + 1 + γ) * b i ^ 2 + 2 * (θ i * (i / 2 + γ)) * a * b i
        + y * b i * (-(f i * (i + 1 + τ)) - η i + θ i))
    + y * a * (1 - τ - v - ∑ i ∈ Finset.range N, θ i) + ((∑ i ∈ Finset.range N, f i) + D - 1) * y ^ 2

lemma r9Q_mono {N : ℕ} {f η θ : ℕ → ℝ} {v τ γ D D' : ℝ} (h : r9Q N f η θ v τ γ D) (hD : D ≤ D') : r9Q N f η θ v τ γ D' := by
  intro a y b
  refine (h a y b).trans ?_
  have := mul_le_mul_of_nonneg_right hD (sq_nonneg y)
  linarith

lemma r9Q_of {N : ℕ} {f η θ : ℕ → ℝ} {v τ γ D E F G : ℝ} (r0 : ∀ i ∈ Finset.range N, 0 < η i * (i + 1 + γ))
    (hE : E = v * (1 - γ) - ∑ i ∈ Finset.range N, (θ i * (i / 2 + γ)) ^ 2 / (η i * (i + 1 + γ)))
    (hF : F = (1 - τ - v - ∑ i ∈ Finset.range N, θ i) / 2
      - ∑ i ∈ Finset.range N, (θ i * (i / 2 + γ)) * (-(f i * (i + 1 + τ)) - η i + θ i) / (2 * (η i * (i + 1 + γ))))
    (hG : G = (∑ i ∈ Finset.range N, f i) + D - 1
      - ∑ i ∈ Finset.range N, (-(f i * (i + 1 + τ)) - η i + θ i) ^ 2 / (4 * (η i * (i + 1 + γ))))
    (E0 : 0 < E) (det : F ^ 2 ≤ E * G) : r9Q N f η θ v τ γ D := by
  intro a y b
  set r : ℕ → ℝ := fun i => η i * (i + 1 + γ) with hr
  set u : ℕ → ℝ := fun i => θ i * (i / 2 + γ) with hu
  set c : ℕ → ℝ := fun i => -(f i * (i + 1 + τ)) - η i + θ i with hcc
  have key : ∑ i ∈ Finset.range N, (r i * b i ^ 2 + 2 * u i * a * b i + y * b i * c i)
      = ∑ i ∈ Finset.range N, r i * (b i + (u i * a + c i * y / 2) / r i) ^ 2
        - (∑ i ∈ Finset.range N, u i ^ 2 / r i) * a ^ 2 - 2 * (∑ i ∈ Finset.range N, u i * c i / (2 * r i)) * a * y
        - (∑ i ∈ Finset.range N, c i ^ 2 / (4 * r i)) * y ^ 2 := by
    simp only [Finset.mul_sum, Finset.sum_mul, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i hi => ?_
    have : r i ≠ 0 := (r0 i hi).ne'
    field_simp
    ring
  have sq : 0 ≤ ∑ i ∈ Finset.range N, r i * (b i + (u i * a + c i * y / 2) / r i) ^ 2 :=
    Finset.sum_nonneg fun i hi => mul_nonneg (r0 i hi).le (sq_nonneg _)
  have q : 0 ≤ E * a ^ 2 + 2 * F * a * y + G * y ^ 2 := by
    have : 0 ≤ E * (E * a ^ 2 + 2 * F * a * y + G * y ^ 2) := by
      have e : E * (E * a ^ 2 + 2 * F * a * y + G * y ^ 2) = (E * a + F * y) ^ 2 + (E * G - F ^ 2) * y ^ 2 := by ring
      rw [e]; exact add_nonneg (sq_nonneg _) (mul_nonneg (sub_nonneg.2 det) (sq_nonneg _))
    exact nonneg_of_mul_nonneg_right this E0
  change 0 ≤ v * (1 - γ) * a ^ 2 + ∑ i ∈ Finset.range N, (r i * b i ^ 2 + 2 * u i * a * b i + y * b i * c i)
    + y * a * (1 - τ - v - ∑ i ∈ Finset.range N, θ i) + ((∑ i ∈ Finset.range N, f i) + D - 1) * y ^ 2
  change E = v * (1 - γ) - ∑ i ∈ Finset.range N, u i ^ 2 / r i at hE
  change F = (1 - τ - v - ∑ i ∈ Finset.range N, θ i) / 2 - ∑ i ∈ Finset.range N, u i * c i / (2 * r i) at hF
  change G = (∑ i ∈ Finset.range N, f i) + D - 1 - ∑ i ∈ Finset.range N, c i ^ 2 / (4 * r i) at hG
  rw [key]
  rw [hE, hF, hG] at q
  linarith

lemma r9_short {j τ : ℝ} (j0 : 0 < j) (j1 : j < 1) (τ0 : 0 ≤ τ) (τ1 : τ < 1) {M M' Y Y' K : ℝ → ℝ} {δ CK : ℝ} (δ0 : 0 < δ)
    (M0 : ∀ t, 0 < M t) (dM : ∀ t, HasDerivAt M (M t * M' t) t) (dY : ∀ t, HasDerivAt Y (Y' t) t)
    (g1 : ∀ t, δ ≤ 1 - τ - M' t / 2) (g2 : ∀ t, δ ≤ 1 + τ + M' t / 2)
    (i1 : Integrable fun t => M t * Y t ^ 2) (i2 : Integrable fun t => M t * Y' t ^ 2)
    (mK : Measurable K) (bK : ∀ t, |K t| ≤ CK) (N : ℕ) (f η θ : ℕ → ℝ) (v : ℝ) (hf : ∀ i ∈ Finset.range N, f i ≤ hc j (i + 1) / j)
    (psd : ∀ t, r9Q N f η θ v τ (τ + M' t / 2) ((1 - j ^ 2 - K t) / j + M' t / 2 *
      ((∑' i : ℕ, hc j (i + 1) / j / (i + 1 + (τ + M' t / 2))) - ∑ i ∈ Finset.range N, f i / (i + 1 + (τ + M' t / 2))))) :
    ShortLB j τ M K Y := by
  have g : ∀ t, |τ + M' t / 2| ≤ 1 - δ := fun t => abs_le.2 ⟨by linarith [g2 t], by linarith [g1 t]⟩
  refine (short_gen (j * (1 - τ)) j0 j1 τ0 δ0 (Wgt.on δ0 g M0 dM) dY τ1 g i1 i2).2.2 K N
    (fun i => j * η i + (hc j (i + 1) - j * f i) * (i + 1 + τ)) (fun i => j * θ i) (j * v) ?_ fun t a y b => ?_
  · exact (i1.bdd_mul (c := CK) mK.aestronglyMeasurable (.of_forall bK)).congr (.of_forall fun t => by ring)
  have gp : ∀ i : ℕ, 0 < (i:ℝ) + 1 + τ + M' t / 2 := fun i => by linarith [g2 t, (Nat.cast_nonneg i : (0:ℝ) ≤ i)]
  have key := mul_nonneg j0.le (psd t a y b)
  have R0 : 0 ≤ ∑ i ∈ Finset.range N, (hc j (i + 1) - j * f i) * (i + 1 + τ) / (i + 1 + τ + M' t / 2)
      * ((i + 1 + τ + M' t / 2) * b i - y) ^ 2 := Finset.sum_nonneg fun i hi => by
    have h := (le_div_iff₀ j0).1 (hf i hi)
    exact mul_nonneg (div_nonneg (mul_nonneg (by linarith) (by positivity)) (gp i).le) (sq_nonneg _)
  have T : ∑' i : ℕ, hc j (i + 1) * (M' t / 2) / (i + 1 + τ + M' t / 2)
      = j * (M' t / 2) * ∑' i : ℕ, hc j (i + 1) / j / (i + 1 + (τ + M' t / 2)) := by
    rw [← tsum_mul_left]
    refine tsum_congr fun i => ?_
    rw [← add_assoc ((i:ℝ) + 1)]
    have := (gp i).ne'; have := j0.ne'
    field_simp
  have S : ∑ i ∈ Finset.range N, (hc j (i + 1) * (y ^ 2 - (i + 1 + τ) * y * b i - M' t / 2 / (i + 1 + τ + M' t / 2) * y ^ 2)
        + (j * η i + (hc j (i + 1) - j * f i) * (i + 1 + τ)) * ((i + 1 + τ + M' t / 2) * b i ^ 2 - y * b i)
        + j * θ i * ((i + 2 * τ + M' t) * a * b i + y * b i - a * y))
      = j * ∑ i ∈ Finset.range N, (η i * (i + 1 + (τ + M' t / 2)) * b i ^ 2 + 2 * (θ i * (i / 2 + (τ + M' t / 2))) * a * b i
        + y * b i * (-(f i * (i + 1 + τ)) - η i + θ i)) - j * a * y * ∑ i ∈ Finset.range N, θ i
        + j * y ^ 2 * ∑ i ∈ Finset.range N, f i
        - j * (M' t / 2) * y ^ 2 * ∑ i ∈ Finset.range N, f i / (i + 1 + (τ + M' t / 2))
        + ∑ i ∈ Finset.range N, (hc j (i + 1) - j * f i) * (i + 1 + τ) / (i + 1 + τ + M' t / 2)
          * ((i + 1 + τ + M' t / 2) * b i - y) ^ 2 := by
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← add_assoc ((i:ℝ) + 1)]
    obtain ⟨E, hE⟩ : ∃ E, E = (i:ℝ) + 1 + τ + M' t / 2 := ⟨_, rfl⟩
    have E0 : E ≠ 0 := by rw [hE]; exact (gp i).ne'
    rw [← hE, show M' t = 2 * (E - (i + 1 + τ)) by linarith]
    field_simp
    ring
  have D : j * ((1 - j ^ 2 - K t) / j) = 1 - j ^ 2 - K t := by rw [mul_div_assoc', mul_div_cancel_left₀ _ j0.ne']
  refine (add_nonneg key R0).trans_eq ?_
  rw [S, T]
  linear_combination y ^ 2 * D

end
end Smol1
