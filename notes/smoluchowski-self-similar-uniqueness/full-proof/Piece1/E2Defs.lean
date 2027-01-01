import Piece1.Defs

/-! Definitions shared by the modules of the range `α - β > 1/2`. Coordinator-owned. -/
open MeasureTheory Set Filter Topology Real Bio.smoluchowski_self_similar_uniqueness
open scoped ENNReal
namespace Smol1
noncomputable section
/-- The derivative of `Tr ν p`. -/
def Td (ν : Measure ℝ) (p s : ℝ) : ℝ := ∫ x, x ^ (1 + p) * Real.exp (-(s * x)) ∂ν
/-- `W = √(W₁W₂)`, `W_i = B_i/A_i`. -/
def Wg (α β : ℝ) (μ ν : Measure ℝ) (s : ℝ) : ℝ :=
  Real.sqrt ((Tr μ β s / Tr μ α s) * (Tr ν β s / Tr ν α s))
/-- `c = (1+α)/Γ(1-α)`. -/
def cst (α : ℝ) : ℝ := (1 + α) / Real.Gamma (1 - α)
/-- `c_p = α/Γ(2-α)`. -/
def cpst (α : ℝ) : ℝ := α / Real.Gamma (2 - α)
/-- `(1-e^{-y})^{-l} - 1`. -/
def g0 (l y : ℝ) : ℝ := (1 - Real.exp (-y)) ^ (-l) - 1
/-- `∫_0^∞ e^{-u} g0(w+u) du`. -/
def Pg (l w : ℝ) : ℝ := ∫ u in Set.Ioi 0, Real.exp (-u) * g0 l (w + u)
/-- The regular future kernel. -/
def Kk (l w : ℝ) : ℝ := (g0 l w + l * Pg l w) / Real.Gamma (1 - l)
/-- `h_j(l) = (1-l)(1+l/(j+1)) ∏_{i=1}^j (i-1+l)/i`, used for `j ≥ 1`. -/
def hc (l : ℝ) (j : ℕ) : ℝ :=
  (1 - l) * (1 + l / (j + 1)) * ∏ i ∈ Finset.range j, ((i:ℝ) + l) / (i + 1)
/-- `-(d/dx) log (Tr ν p s / s)`, `x = log s`. -/
def Dl (ν : Measure ℝ) (p s : ℝ) : ℝ := 1 - s * Td ν p s / Tr ν p s
/-- `h = 1 - Q(s) = 1 - Tr ν β s / (s M_{1+β})`. -/
def hd (β : ℝ) (ν : Measure ℝ) (s : ℝ) : ℝ := 1 - Tr ν β s / (s * Mom ν (1 + β))
/-- `R_0` of (10). -/
def R0 (α β : ℝ) : ℝ :=
  if α - β < 1 then Real.sqrt Real.pi / (4 * Real.Gamma (α - β + 1 / 2)) else max (3/5) (1 - 8/5 * (1 - α))
/-- `R` of (11), for `α ≥ 0`. -/
def Rp (α β : ℝ) : ℝ := (1 + 2/25 * (1 - α) ^ 2) * R0 α β
/-- `D_*` of Section 5. -/
def Dst (α β : ℝ) : ℝ :=
  (1 + β) * ((α - β) / 2) + -β * ((α - β) / 2) ^ 2 / ((1 - β) * (1 + (α - β) / 2)) +
    -β * (1 + β / 2) * min (1 - (α - β) / 2) (((α - β) / 2) ^ 2 / (1 - (α - β) / 2))
/-- `K_1` of (7). -/
def K1 (α : ℝ) : ℝ := 2 - (1 - α) ^ 2 * (6 + 2 * α) / (3 - α)
/-- `F_a` of Section 5. -/
def Fa (α : ℝ) : ℝ := α * (1 - 3/5 * (1 - α) * (1 + α / 2))
end
end Smol1
