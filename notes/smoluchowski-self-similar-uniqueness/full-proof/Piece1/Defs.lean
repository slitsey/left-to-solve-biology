import Statements.«smoluchowski-self-similar-uniqueness»

/-! Shared definitions for piece 1. Coordinator-owned: agents do not edit. -/
open MeasureTheory Set Filter Topology Real Bio.smoluchowski_self_similar_uniqueness
open scoped ENNReal
namespace Smol1
noncomputable section

/-- Uniqueness of the profile of each positive mass, for one pair of exponents. -/
def UniqueAt (α β : ℝ) : Prop :=
  ∀ M : ℝ, 0 < M → ∀ φ ψ : ℝ → ℝ,
    IsProfile (kernel α β) (α + β) M φ → IsProfile (kernel α β) (α + β) M ψ →
      φ =ᵐ[volume.restrict (Ioi 0)] ψ
/-- The range not covered here: `0 < β < α`, `α + β < 1`. -/
def H4 : Prop := ∀ α β : ℝ, 0 < β → β < α → α + β < 1 → UniqueAt α β

/-- The moment `∫ x^p dν` is finite. -/
abbrev HasMom (ν : Measure ℝ) (p : ℝ) : Prop := Integrable (fun x => x ^ p) ν
/-- A profile as a measure on `(0,∞)`, unit speed, weak form tested on all measurable `h ≥ 0`. -/
structure WP (α β : ℝ) (ν : Measure ℝ) : Prop where
  pos : ∀ᵐ x ∂ν, 0 < x
  sfin : SigmaFinite ν
  ne : ν ≠ 0
  i1 : HasMom ν 1
  weak : ∀ h : ℝ → ℝ≥0∞, Measurable h →
    ∫⁻ x, ENNReal.ofReal (x ^ 2) * h x ∂ν =
      ∫⁻ y, (∫⁻ z, ENNReal.ofReal (y * kernel α β y z) * (∫⁻ t in Ioo y (y + z), h t ∂volume) ∂ν) ∂ν

/-- The measure `φ(x) dx` on `(0,∞)`. -/
def dens (φ : ℝ → ℝ) : Measure ℝ :=
  (volume.restrict (Ioi 0)).withDensity (fun x => ENNReal.ofReal (φ x))

/-- Moment `∫ x^p dν`. -/
def Mom (ν : Measure ℝ) (p : ℝ) : ℝ := ∫ x, x ^ p ∂ν
/-- `∫ (1 - e^{-s x}) x^p dν`. `A = Tr ν α`, `B = Tr ν β`. -/
def Tr (ν : Measure ℝ) (p s : ℝ) : ℝ := ∫ x, (1 - Real.exp (-(s * x))) * x ^ p ∂ν
/-- `∫ (1 - (1 + s x) e^{-s x}) dν`, that is `C - s C'`. -/
def Ef (ν : Measure ℝ) (s : ℝ) : ℝ := ∫ x, (1 - (1 + s * x) * Real.exp (-(s * x))) ∂ν
/-- Dilate: `φ^κ(x) = κ^{1+α+β} φ(κ x)` as a measure. -/
def dil (α β κ : ℝ) (ν : Measure ℝ) : Measure ℝ :=
  ENNReal.ofReal (κ ^ (α + β)) • ν.map (fun x => x / κ)
end
end Smol1
