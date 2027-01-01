import Pos.R6m
/-! R6: the case split of the scalar sign. -/
open Real
set_option linter.all false
namespace Smol1

lemma r6m_all {a b d n z x y q w g τ M S Ga r : ℝ}
    (P : r6P a b d n z x y q w g τ M S Ga r (((1 - a) * (1 - a / 2) + 1.5 * a * w) / Gamma (2 - a))
      ((max q 0.2) ^ (-(1 / 2) : ℝ)) ((max q 0.2) ^ (-(1 / 3) : ℝ)) (r6F q) (q ^ (-z))) (h k : ℝ) :
    ∃ ξ l η : ℝ, max (-(0.2 * h)) (-(0.97 * h)) = -(ξ * h) ∧ r6LB k = l - η * k ∧
    0 < Ga * M / (a * q) + 0.75 * n - (0.505 + 0.6 * max 0 (d - 1 / 3)) + ξ * (n - d) + ξ * (q * (((1 - a) * (1 - a / 2) + 1.5 * a * w) / Gamma (2 - a)) - M)
      - (0.75 + ξ) * w
      + (r * (1 / a - a * (1 - z) ^ 2 - (1 - z) * (l + η * a)) + r * (1 - z) * η * (g + q * (((1 - a) * (1 - a / 2) + 1.5 * a * w) / Gamma (2 - a)) - M)) * τ := by
  have hA : ∃ ξ : ℝ, (ξ = 0.2 ∨ ξ = 0.97) ∧ max (-(0.2 * h)) (-(0.97 * h)) = -(ξ * h) := by
    rcases max_choice (-(0.2 * h)) (-(0.97 * h)) with e | e
    exacts [⟨0.2, Or.inl rfl, e⟩, ⟨0.97, Or.inr rfl, e⟩]
  have hB : ∃ l η : ℝ, ((l = 0.37 ∧ η = 0) ∨ (l = 0.37 ∧ η = 0.9) ∨ (l = 0.025 ∧ η = 1.66)) ∧ r6LB k = l - η * k := by
    unfold r6LB
    rcases max_choice (0.37 : ℝ) (max (0.37 - 0.9 * k) (0.025 - 1.66 * k)) with e | e
    · exact ⟨0.37, 0, Or.inl ⟨rfl, rfl⟩, by rw [e]; ring⟩
    rcases max_choice (0.37 - 0.9 * k) (0.025 - 1.66 * k) with f | f
    · exact ⟨0.37, 0.9, Or.inr (Or.inl ⟨rfl, rfl⟩), e.trans f⟩
    · exact ⟨0.025, 1.66, Or.inr (Or.inr ⟨rfl, rfl⟩), e.trans f⟩
  obtain ⟨ξ, cx, eA⟩ := hA
  obtain ⟨l, η, cl, eB⟩ := hB
  refine ⟨ξ, l, η, eA, eB, ?_⟩
  have q0 := P.q0.le
  have q1 := P.q1
  rcases le_total q 0.2 with c1 | c1
  ·
    rcases cx with rfl | rfl
    · rcases cl with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact r6m_c000 P q0 c1
      · exact r6m_c001 P q0 c1
      · exact r6m_c002 P q0 c1
    · rcases cl with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact r6m_c010 P q0 c1
      · exact r6m_c011 P q0 c1
      · exact r6m_c012 P q0 c1
  rcases le_total q 0.32 with c2 | c2
  ·
    rcases cx with rfl | rfl
    · rcases cl with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact r6m_c100 P c1 c2
      · exact r6m_c101 P c1 c2
      · exact r6m_c102 P c1 c2
    · rcases cl with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact r6m_c110 P c1 c2
      · exact r6m_c111 P c1 c2
      · exact r6m_c112 P c1 c2
  rcases cx with rfl | rfl
  · rcases cl with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact r6m_c200 P c2 q1
    · exact r6m_c201 P c2 q1
    · exact r6m_c202 P c2 q1
  · rcases cl with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact r6m_c210 P c2 q1
    · exact r6m_c211 P c2 q1
    · exact r6m_c212 P c2 q1

end Smol1
