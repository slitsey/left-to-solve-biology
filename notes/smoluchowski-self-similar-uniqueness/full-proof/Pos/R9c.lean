import Pos.R9b
import Pos.Region
/-! `inj_fut` with the names used by `R6`-`R9`. -/
open MeasureTheory Set Filter Topology Real Bio.smoluchowski_self_similar_uniqueness
namespace Smol1
noncomputable section
abbrev SL9 := SLB
structure Mult9 (a b : ℝ) (P Q u w : ℝ → ℝ) extends FutMult a b P Q u w where
  br : ∀ t, |r' t| ≤ C
theorem inj9 {a b : ℝ} (hb : 0 < b) (hab : b < a) (hs : a + b < 1)
    (H : ∀ φ, Pr a b φ → Nonempty (Mult9 a b (Pp a b (dens φ)) (Qp a b (dens φ)) (sl a (dens φ)) (sl b (dens φ)))) :
    InjAt a b := inj_fut hb hab.le hs fun φ p => (H φ p).map fun D => D.toFutMult
end
end Smol1
