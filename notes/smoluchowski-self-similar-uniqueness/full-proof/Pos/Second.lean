import Pos.inf2_Tangent
open MeasureTheory Set Filter Topology Real Bio.smoluchowski_self_similar_uniqueness
namespace Smol1
noncomputable section

/-- second-moment test (order two matched), constant or jumping `h`, `c = 0` -/
theorem second_moment {a b : ℝ} (hb : 0 < b) (hab : b < a) (hs : a + b < 1) (hn : 0.85 ≤ a) {φ : ℝ → ℝ} (p : Pr a b φ)
    {h v : ℝ → ℝ} {t₀ h₁ : ℝ} (th : Prop) [Decidable th] (h1 : 0 ≤ h₁) (hh : h = fun t => if t < t₀ then 0 else h₁)
    (mv : Measurable v) (bv : ∀ t, -0.12 ≤ v t ∧ v t ≤ 0.15) (lv : ∃ t₁, ∀ t ≤ t₁, v t = 0)
    (D0 : ∀ᵐ t, 0 < 1 - Qp a b (dens φ) t * Kj a (sl a (dens φ) t - sl b (dens φ) t + v t) - Pp a b (dens φ) t * Kj b (v t - (a - b)))
    (sign : ∀ᵐ t, let A := (1 - a ^ 2) * Qp a b (dens φ) t / Real.Gamma (2 - a); let B := (1 - b ^ 2) * Pp a b (dens φ) t / Real.Gamma (2 - b)
      let u := sl a (dens φ) t; let k := u - sl b (dens φ) t; let E := (2 - h t) * A + 2 * B - v t
      let D := 1 - Qp a b (dens φ) t * Kj a (k + v t) - Pp a b (dens φ) t * Kj b (v t - (a - b))
      h t ^ 2 * A ^ 2 / D < 2 * ((a - b) * B + (h t - 1) * k * A + v t * (A + B) - v t ^ 2 / 2)
        + (if th ∧ t₀ ≤ t then E ^ 2 - (E - 2 * (a - b) * B) ^ 2 / (1 - a + (1 - u) + v t) else 0))
    (J0 : ∀ t, t₀ ≤ t → th → 0 < 1 - a + (1 - sl a (dens φ) t) + v t) :
    ∀ ξ, Env a b ξ → Lin a b φ ξ → ∫ x in Ioi 0, x * ξ x = 0 → ξ =ᵐ[volume.restrict (Ioi 0)] 0 := by
  intro ξ env lin z
  subst hh
  obtain ⟨V, D, -, ⟨m, d, d0, lV, lD⟩, H⟩ := tangent hb hab.le hs p env lin z
  obtain ⟨⟨C, g⟩, eqn, inj⟩ := H (-(m / d))
  have A := fun t => adm_le hb hab.le hs p.wp t
  have PQ := fun t => PQ_deriv_le hb hab.le hs p.wp t
  refine inj (core hb hab hs hn th h1 (fun t => (A t).P0) (fun t => (A t).Q0)
    (fun t => ((A t).le_one hb (by linarith) (hb.trans hab)).1) (fun t => (A t).w0) (fun t => (A t).wu) (fun t => (A t).u1)
    (fun t => (PQ t).1) (fun t => (PQ t).2.1) mv bv lv g.c (g.mn le_rfl) ?_ (fun t => (eqn t).trans ?_) D0 sign J0)
  · have h := lV.add (lD.const_mul (-(m / d)))
    rw [neg_mul, div_mul_cancel₀ _ d0.ne', add_neg_cancel] at h
    exact h.congr fun t => by ring
  · simp only [Nn]; ring
end
end Smol1
