import Piece1.Reduce
import Piece1.Mid
import Piece1.Diag
import Piece1.E2

/-! Uniqueness for `β ≤ 0` and for `α = β`. -/
open MeasureTheory Set Filter Topology Real Bio.smoluchowski_self_similar_uniqueness
open scoped ENNReal
namespace Smol1
noncomputable section

/-- Uniqueness for `β ≤ 0` and for `α = β`. -/
theorem combined {α β : ℝ} (hb : -1 < β) (hab : β ≤ α) (ha : α < 1) (hs : α + β < 1) (hc : β ≤ 0 ∨ α = β) :
    UniqueAt α β := by
  by_cases h0 : β ≤ 0
  · have int : ∀ p, α ≤ p → p ≤ 3 → ∀ ν, WP α β ν → HasMom ν p :=
      fun p h h3 ν P => moments_np hb h0 hab ha P (.inr h) h3
    by_cases d : α - β ≤ 1 / 2
    · exact unique_of_matched hs (by linarith) (int (1 + β) (by linarith) (by linarith))
        fun μ ν P Q e => P_matched hb h0 hab d P Q e
    · exact unique_of_matched hs (by linarith) (int (1 + α) (by linarith) (by linarith))
        fun μ ν P Q e => L_matched hb h0 ha (not_le.1 d) P Q e
  · obtain rfl := hc.resolve_left h0
    exact unique_of_matched hs (by linarith)
      (fun ν P => moments_pos (not_le.1 h0) le_rfl hs P (by linarith) (by linarith))
      fun μ ν P Q e => D_matched (not_le.1 h0) (by linarith) P Q e
/-- `combined` in the words of the official statement, with the extra hypothesis `β ≤ 0 ∨ α = β`. -/
theorem combined_statement : ∀ α β M : ℝ, -1 < β → β ≤ α → α < 1 → α + β < 1 → (β ≤ 0 ∨ α = β) → 0 < M →
    ∀ φ ψ : ℝ → ℝ, IsProfile (kernel α β) (α + β) M φ → IsProfile (kernel α β) (α + β) M ψ →
      φ =ᵐ[volume.restrict (Ioi 0)] ψ :=
  fun _ _ M a b c d h m => combined a b c d h M m

/-- With the remaining range the official statement follows. -/
theorem full (h4 : H4) : type_of% @Bio.smoluchowski_self_similar_uniqueness.statement := fun α β M hb hab ha hs hM => by
  rcases le_or_gt β 0 with h0 | h0
  · exact combined hb hab ha hs (.inl h0) M hM
  · rcases hab.eq_or_lt with e | h
    · exact combined hb hab ha hs (.inr e.symm) M hM
    · exact h4 α β h0 h hs M hM
end
end Smol1
