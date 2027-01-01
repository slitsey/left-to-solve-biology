import Pos.LeftLimit4
/-! Entropy quantities of CONTINUATION-SHORT 2-3. -/
open MeasureTheory Set Filter Topology Real Bio.smoluchowski_self_similar_uniqueness
namespace Smol1
noncomputable section

def Le (x : ℝ) : ℝ := x * log x - x + 1
def Ld (x : ℝ) : ℝ := x - 1 - log x
def Lk (q : ℝ × ℝ) (u : ℝ) : ℝ := u ^ (-1 - q.1) * (1 - u) ^ (-1 - q.2) + u ^ (-1 - q.2) * (1 - u) ^ (-1 - q.1)
def LN (q : ℝ × ℝ) (u : ℝ) : ℝ := (1 + u) ^ (q.1 + q.2) * (u ^ (-1 - q.1) + u ^ (-1 - q.2))
def Lq (q : ℝ × ℝ) (u : ℝ) : ℝ := LN q u / Lk q u
/-- the bracket of the entropy density, `y = A / C`, `z = B / C` -/
def Lbrk (q : ℝ × ℝ) (u y z : ℝ) : ℝ := (1 - Lq q u) * Le y + y * Ld z - Lq q (1 - u) * Le z
/-- the entropy density `E(f)(v)` -/
def LEn (q : ℝ × ℝ) (f : ℝ → ℝ) (v : ℝ) : ℝ :=
  ∫ u in Ioo (0:ℝ) (1/2), Lk q u * f v * Lbrk q u (f (v + log u) / f v) (f (v + log (1 - u)) / f v)

end
end Smol1
