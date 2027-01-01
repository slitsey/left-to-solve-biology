import Pos.r15_Low
import Pos.Continuation
/-! From injectivity for `1/2 ≤ a` to uniqueness for `0 < b < a`, `a + b < 1`: the path starts on the diagonal at `(b, b)`. -/
open Set
namespace Smol1

theorem r15_h4_of (I : ∀ a b : ℝ, 0 < b → b < a → a + b < 1 → 1/2 ≤ a → InjAt a b) : H4 := fun a b hb hab hs => by
  refine continuation (a := b) (b := b) ⟨hb, le_rfl, by linarith⟩ ⟨hb, hab.le, hs⟩ (fun t ht => ?_)
    (combined (by linarith) le_rfl (by linarith) (by linarith) (.inr rfl))
  have u := mul_nonneg ht.1 (sub_nonneg.2 hab.le)
  have v := mul_nonneg (sub_nonneg.2 ht.2) (sub_nonneg.2 hab.le)
  rw [show (1 - t) * b + t * b = b by ring]
  rcases le_total ((1 - t) * b + t * a) (1/2) with h | h
  · exact r15_low hb (by linarith) h (by linarith)
  · exact I _ _ hb (by linarith) (by linarith) h
end Smol1
