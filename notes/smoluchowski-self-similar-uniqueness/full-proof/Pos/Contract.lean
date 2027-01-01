import Pos.Defs
/-! Statements with `sorry`, in namespace `Smol1.C`. Coordinator-owned. Use as `C.name`; replaced by the proved theorem at assembly. -/
open MeasureTheory Set Filter Topology Real Bio.smoluchowski_self_similar_uniqueness
namespace Smol1.C
open Smol1
noncomputable section

/-! ## File B. Recovery (ONE-RECOVERY) -/
theorem recovery {j : ℝ} (h0 : 0 < j) (h1 : j < 1) {ξ : ℝ → ℝ} (m : Measurable ξ)
    (i : IntegrableOn (fun x => x ^ (1 + j) * ξ x) (Ioi 0)) (t : ℝ) :
    Summable (fun k : ℕ => hc j (k + 1) * Rf (k + 1) (Tx (1 - j) ξ) t) ∧
    Real.Gamma (2 - j) * Ex 0 j ξ t = j * Lf 1 (Tx (1 - j) ξ) t + (1 - j ^ 2) * Rf 0 (Tx (1 - j) ξ) t
      + ∑' k : ℕ, hc j (k + 1) * Rf (k + 1) (Tx (1 - j) ξ) t := sorry

/-- the primitive of a mass-zero tangent (PRIMITIVE-LEMMA 1), after removing a dilation multiple -/
theorem prim_input {a b : ℝ} {φ ξ : ℝ → ℝ} (hb : 0 < b) (hab : b < a) (hs : a + b < 1) (p : Pr a b φ) (e : Env a b ξ)
    (l : Lin a b φ ξ) (z : ∫ x in Ioi 0, x * ξ x = 0) : ∃ (Y : ℝ → ℝ) (C : ℝ),
    (∀ t, |Y t| ≤ C * min (exp ((1 - b) * t)) (exp (-((1 - a) * t)))) ∧
    (∀ t, |PrimRHS a b (Pp a b (dens φ)) (Qp a b (dens φ)) Y t| ≤ C * min (exp ((1 - b) * t)) (exp (-((1 - a) * t)))) ∧
    (∀ t, HasDerivAt Y (PrimRHS a b (Pp a b (dens φ)) (Qp a b (dens φ)) Y t) t) ∧
    (Y = 0 → ξ =ᵐ[volume.restrict (Ioi 0)] 0) := sorry

/-! ## File C. Bounds on one profile (Part II) -/
theorem adm {a b : ℝ} {φ : ℝ → ℝ} (hb : 0 < b) (hab : b < a) (hs : a + b < 1) (p : Pr a b φ) (t : ℝ) :
    Adm a b (Pp a b (dens φ) t) (Qp a b (dens φ) t) (sl a (dens φ) t) (sl b (dens φ) t) (Mt (dens φ) 1 t) := sorry
/-- general chord estimate (Part II), for any uniform ceiling `Q ≤ 1/L` -/
theorem chord {a b L : ℝ} {φ : ℝ → ℝ} (hb : 0 < b) (hab : b < a) (hs : a + b < 1) (p : Pr a b φ) (L0 : 0 < L)
    (hL : ∀ t, Qp a b (dens φ) t ≤ 1 / L) (t : ℝ) :
    let T₀ := (1 - a) / ((1 - b) * Real.Gamma (2 - (a - b))) * (1 + (a - b)) * (2 - a) ^ (-((a - b) / (1 - a))) *
      (L * Qp a b (dens φ) t) ^ ((a - b) / (1 - a))
    T₀ ≤ Pp a b (dens φ) t / Qp a b (dens φ) t ∧
    T₀ * (1 - sl b (dens φ) t) ^ ((1 - b) / (1 - a)) ≤ (1 - sl a (dens φ) t) * (Pp a b (dens φ) t / Qp a b (dens φ) t) := sorry
theorem PQ_deriv {a b : ℝ} {φ : ℝ → ℝ} (hb : 0 < b) (hab : b < a) (hs : a + b < 1) (p : Pr a b φ) (t : ℝ) :
    HasDerivAt (Pp a b (dens φ)) (Pp a b (dens φ) t * (1 - sl a (dens φ) t - b)) t ∧
    HasDerivAt (Qp a b (dens φ)) (Qp a b (dens φ) t * (1 - a - sl b (dens φ) t)) t ∧
    HasDerivAt (sl b (dens φ)) ((1 - sl b (dens φ) t) * (Pp a b (dens φ) t * Mt (dens φ) b t *
      (1 + (1 - sl a (dens φ) t) / (1 - sl b (dens φ) t)) - sl b (dens φ) t)) t := sorry
theorem start {a b : ℝ} {φ : ℝ → ℝ} (hb : 0 < b) (hab : b < a) (hs : a + b < 1) (mφ : Measurable φ) (p : WP a b (dens φ))
    (nrm : Mom (dens φ) (1 + a) = 1) (t : ℝ) :
    1 - exp (-(exp t * 6 ^ (1 / (1 - b)))) ≤ Pp a b (dens φ) t * exp (b * t) * 6 ^ (1 / (1 - b)) ∧
    sl a (dens φ) t - sl b (dens φ) t ≤ 2 * (1 - sl b (dens φ) t) * (6 ^ (b / (1 - b)) * exp (b * t) * Pp a b (dens φ) t) := sorry

/-! ## File D. Continuation (Part I) -/
theorem cont_method {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y] {T : unitInterval → X →L[ℝ] Y}
    (hc : Continuous T) {X₀ : Submodule ℝ X} (cl : IsClosed (X₀ : Set X)) [Module.Finite ℝ (X ⧸ X₀)] {δ : ℝ} (δ0 : 0 < δ)
    (hb : ∀ s, ∀ x ∈ X₀, δ * ‖x‖ ≤ ‖T s x‖) (h0 : Function.Bijective (T 0)) (h1 : Function.Injective (T 1)) :
    Function.Bijective (T 1) := sorry -- PROVED in test/Cont.lean
/-- uniform weighted bound (CONTINUATION-SHORT 1) -/
theorem env_bound {K : Set (ℝ × ℝ)} (hK : IsCompact K) (h : ∀ q ∈ K, 0 < q.2 ∧ q.2 < q.1 ∧ q.1 + q.2 < 1) :
    ∃ C, ∀ q ∈ K, ∀ φ, Pr q.1 q.2 φ → ∀ᵐ x ∂volume.restrict (Ioi 0), φ x ≤ C * x ^ (-1 - q.1 - q.2) * (1 + x) ^ (-3 : ℝ) := sorry
/-- left limit, uniform over a compact set of exponents (CONTINUATION-SHORT 2-3) -/
theorem left_limit {K : Set (ℝ × ℝ)} (hK : IsCompact K) (h : ∀ q ∈ K, 0 < q.2 ∧ q.2 < q.1 ∧ q.1 + q.2 < 1) :
    ∃ c : ℝ × ℝ → ℝ, ∀ ε > 0, ∃ x₀ > 0, ∀ q ∈ K, 0 < c q ∧ ∀ φ, Pr q.1 q.2 φ →
      ∀ᵐ x ∂volume.restrict (Ioo 0 x₀), |x ^ (1 + q.1 + q.2) * φ x - c q| < ε := sorry
theorem continuation {a b a' b' : ℝ} (h : 0 < b ∧ b < a ∧ a + b < 1) (h' : 0 < b' ∧ b' < a' ∧ a' + b' < 1)
    (inj : ∀ t ∈ Icc (0:ℝ) 1, InjAt ((1 - t) * a + t * a') ((1 - t) * b + t * b')) (u : UniqueAt a b) :
    UniqueAt a' b' := sorry

/-! ## File E. The three tests -/
/-- primitive test, future kept alone (sign (4)), for one coefficient pair `P, Q` -/
theorem prim_future {a b : ℝ} (hb : 0 < b) (hab : b < a) (hs : a + b < 1) {P Q Y W r Ka Kb : ℝ → ℝ} {W' r' : ℝ → ℝ} {C ε : ℝ}
    (ε0 : 0 < ε) (PQ : ∀ t, 0 < P t ∧ P t ≤ C ∧ 0 < Q t ∧ Q t ≤ C) (cP : Continuous P) (cQ : Continuous Q)
    (dY : ∀ t, HasDerivAt Y (PrimRHS a b P Q Y t) t)
    (bY : ∀ t, |Y t| ≤ C * min (exp ((1 - b) * t)) (exp (-((1 - a) * t))))
    (W0 : ∀ t, 0 < W t) (dW : ∀ t, HasDerivAt W (W t * W' t) t) (bW : ∀ t, |W' t| ≤ C)
    (WL : ∀ t ≤ 0, W t ≤ C * exp ((ε - 2 * (1 - b)) * t)) (WR : ∀ t, 0 ≤ t → W t ≤ C * exp ((2 * (1 - a) - ε) * t))
    (r0 : ∀ t, 0 < r t ∧ r t ≤ C) (dr : ∀ t, HasDerivAt r (r t * r' t) t) (br : ∀ t, |r' t| ≤ C)
    (lim : ∃ l, Tendsto (fun t => W t * r t ^ 2 * Rf (a - b) Y t ^ 2) atBot (𝓝 l))
    (limR : Tendsto (fun t => W t * r t ^ 2 * Rf (a - b) Y t ^ 2) atTop (𝓝 0))
    (sa : ShortLB a (a - b) (fun t => W t * Q t) Ka Y) (sb : ShortLB b 0 (fun t => W t * P t) Kb Y)
    (ia : Integrable fun t => W t * Q t * Y t * ∑' i : ℕ, hc a (i + 1) * (Y t - (i + 1 + (a - b)) * Rf (i + 1 + (a - b)) Y t))
    (ib : Integrable fun t => W t * P t * Y t * ∑' i : ℕ, hc b (i + 1) * (Y t - (i + 1) * Rf (i + 1) Y t))
    (bK : ∀ t, |Ka t| ≤ C ∧ |Kb t| ≤ C) (mKa : Measurable Ka) (mKb : Measurable Kb) (J0 : ∀ t, 0 < 2 * (a - b) + W' t + 2 * r' t)
    (sign : ∀ t, let S := (1 - a ^ 2) * Q t / Real.Gamma (2 - a); let Js := (a - b) * r t + S / r t
      0 < Ka t * Q t / Real.Gamma (2 - a) + Kb t * P t / Real.Gamma (2 - b) + (a - b) - Js + r' t
        - (2 * (a - b) + W' t + 2 * r' t - Js) ^ 2 / (2 * (2 * (a - b) + W' t + 2 * r' t))) : Y = 0 := sorry
/-- short averages: the general lower coefficient (R0) -/
theorem short_basic {j τ : ℝ} (j0 : 0 < j) (j1 : j < 1) (τ0 : 0 ≤ τ) (τ1 : τ < 1) {M M' Y Y' : ℝ → ℝ} {δ : ℝ} (δ0 : 0 < δ)
    (M0 : ∀ t, 0 < M t) (dM : ∀ t, HasDerivAt M (M t * M' t) t) (dY : ∀ t, HasDerivAt Y (Y' t) t)
    (g1 : ∀ t, δ ≤ 1 - τ - M' t / 2) (g2 : ∀ t, δ ≤ 1 + τ + M' t / 2)
    (i1 : Integrable fun t => M t * Y t ^ 2) (i2 : Integrable fun t => M t * Y' t ^ 2) :
    ShortLB j τ M (fun t => 1 - j ^ 2 - j + ∑' i : ℕ, hc j (i + 1) * (M' t / 2) / (i + 1 + τ + M' t / 2)) Y := sorry
/-- the short sum pairs integrably with `M Y` (R0, PRIMITIVE-LEMMA 2) -/
theorem short_int {j τ : ℝ} (j0 : 0 < j) (j1 : j < 1) (τ0 : 0 ≤ τ) (τ1 : τ < 1) {M M' Y Y' : ℝ → ℝ} {δ : ℝ} (δ0 : 0 < δ)
    (M0 : ∀ t, 0 < M t) (dM : ∀ t, HasDerivAt M (M t * M' t) t) (dY : ∀ t, HasDerivAt Y (Y' t) t)
    (g1 : ∀ t, δ ≤ 1 - τ - M' t / 2) (g2 : ∀ t, δ ≤ 1 + τ + M' t / 2)
    (i1 : Integrable fun t => M t * Y t ^ 2) (i2 : Integrable fun t => M t * Y' t ^ 2) :
    Integrable fun t => M t * Y t * ∑' i : ℕ, hc j (i + 1) * (Y t - (i + 1 + τ) * Rf (i + 1 + τ) Y t) := sorry
theorem short_paired {j τ ξ η θ : ℝ} (j0 : 0 < j) (j1 : j < 1) (τ0 : 0 ≤ τ) (τ1 : τ < 1) (ξ0 : 0 < ξ) (η0 : 0 < η)
    {M M' Y Y' : ℝ → ℝ} {δ : ℝ} (δ0 : 0 < δ) (M0 : ∀ t, 0 < M t) (dM : ∀ t, HasDerivAt M (M t * M' t) t)
    (dY : ∀ t, HasDerivAt Y (Y' t) t) (g1 : ∀ t, δ ≤ 1 - τ - M' t / 2) (g2 : ∀ t, δ ≤ 1 + τ + M' t / 2)
    (det : ∀ t, δ ≤ ξ * (1 - (τ + M' t / 2)) * (η * (1 + (τ + M' t / 2))) - (θ * (τ + M' t / 2)) ^ 2)
    (i1 : Integrable fun t => M t * Y t ^ 2) (i2 : Integrable fun t => M t * Y' t ^ 2) :
    ShortLB j τ M (fun t => 1 - j ^ 2 - j * (1 - hc j 1 / j + loss j τ (τ + M' t / 2) ξ η θ)
      + ∑' i : ℕ, hc j (i + 2) * (M' t / 2) / (i + 2 + τ + M' t / 2)) Y := sorry
/-- primitive test, past and future kept together (sign (5)); the weight is `e^{-2(d-σ)t}/q`, `q = Q̃` -/
theorem prim_both {a b : ℝ} (hb : 0 < b) (hab : b < a) (hs : a + b < 1) {P Q Y q q' Ka Kb Cst : ℝ → ℝ} {σ v s₀ l C δ : ℝ}
    (σ0 : 0 < σ) (σ1 : σ < a - b) (PQ : ∀ t, 0 < P t ∧ P t ≤ C ∧ 0 < Q t ∧ Q t ≤ C) (cP : Continuous P) (cQ : Continuous Q)
    (dY : ∀ t, HasDerivAt Y (PrimRHS a b P Q Y t) t)
    (bY : ∀ t, |Y t| ≤ C * min (exp ((1 - b) * t)) (exp (-((1 - a) * t))))
    (δ0 : 0 < δ) (bq : ∀ t, δ ≤ q t ∧ q t ≤ C) (dq : ∀ t, HasDerivAt q (q t * q' t) t) (bq' : ∀ t, |q' t| ≤ C)
    (ia : Integrable fun t => exp (-(2 * (a - b - σ) * t)) / q t * Q t * Y t *
      ∑' i : ℕ, hc a (i + 1) * (Y t - (i + 1 + (a - b)) * Rf (i + 1 + (a - b)) Y t))
    (ib : Integrable fun t => exp (-(2 * (a - b - σ) * t)) / q t * P t * Y t * ∑' i : ℕ, hc b (i + 1) * (Y t - (i + 1) * Rf (i + 1) Y t))
    (bK : ∀ t, |Ka t| ≤ C ∧ |Kb t| ≤ C) (mKa : Measurable Ka) (mKb : Measurable Kb)
    (sa : ∫ t, exp (-(2 * (a - b - σ) * t)) / q t * Q t * Ka t * Y t ^ 2 ≤
      ∫ t, exp (-(2 * (a - b - σ) * t)) / q t * Q t * Y t * ((1 - a ^ 2 - a) * Y t
        + ∑' i : ℕ, hc a (i + 1) * (Y t - (i + 1 + (a - b)) * Rf (i + 1 + (a - b)) Y t)))
    (sb : ShortLB b 0 (fun t => exp (-(2 * (a - b - σ) * t)) / q t * P t) Kb Y)
    (quad : ∀ t y U Z, let k := 1 - (a - b); let z := (a - b) * (1 - a ^ 2) / a; let ρ := Q t / q t
      0 ≤ Cst t * y ^ 2 + v * (1 - σ) * U ^ 2 + s₀ * (2 * σ - 1) * U * Z + l * σ * Z ^ 2
        + y * ((ρ * k - v - s₀) * U + (s₀ - l - ρ * z) * Z))
    (sign : ∀ t, q t * Cst t < Real.Gamma (2 - a) / a * (Ka t * Q t / Real.Gamma (2 - a) + Kb t * P t / Real.Gamma (2 - b)
      + (2 * (a - b - σ) + q' t) / 2)) : Y = 0 := sorry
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
    ∀ ξ, Env a b ξ → Lin a b φ ξ → ∫ x in Ioi 0, x * ξ x = 0 → ξ =ᵐ[volume.restrict (Ioi 0)] 0 := sorry

/-! ### The chain for `a ≥ 0.95` (the other bands have the same five steps with their own constants) -/
section
variable {a b : ℝ} {φ : ℝ → ℝ} (hb : 0 < b) (hs : a + b < 1) (ha : 0.95 ≤ a) (mφ : Measurable φ) (p : WP a b (dens φ))
include hb hs ha mφ p
theorem ascent_end (t : ℝ) : Pp a b (dens φ) t < Mx (1 - a) b ∧ sl b (dens φ) t ≤ 1.17 * Pp a b (dens φ) t := sorry
theorem upper_tilt {t₁ t : ℝ} (h : Visit a b φ ((1 - a) / 1.17) t₁ t) (hq : 0.06 ≤ Qp a b (dens φ) t) :
    exp (-(0.581 + log (1 - Qp a b (dens φ) t)) / (1 - a)) / (40 * max 0.30 (Qp a b (dens φ) t)) ≤ Pp a b (dens φ) t := sorry
theorem end_before {t₁ : ℝ} (h : ∀ r ∈ Icc (log 0.07) t₁, (1 - a) / 1.17 ≤ Pp a b (dens φ) r) (nrm : Mom (dens φ) (1 + a) = 1)
    (t : ℝ) (ht : t ≤ t₁) : 0 < 1 - Qp a b (dens φ) t * Kj a (sl a (dens φ) t - sl b (dens φ) t) - Pp a b (dens φ) t * Kj b (-(a - b)) ∧
    (1 - a ^ 2) * Qp a b (dens φ) t / Real.Gamma (2 - a) * (sl a (dens φ) t - sl b (dens φ) t) <
      (a - b) * ((1 - b ^ 2) * Pp a b (dens φ) t / Real.Gamma (2 - b)) := sorry
theorem end_after {t₁ t : ℝ} (h1 : Pp a b (dens φ) t₁ = (1 - a) / 1.17) (h2 : 1 - sl a (dens φ) t₁ ≤ b) (ht : t₁ ≤ t) :
    let A := (1 - a ^ 2) * Qp a b (dens φ) t / Real.Gamma (2 - a); let B := (1 - b ^ 2) * Pp a b (dens φ) t / Real.Gamma (2 - b)
    let k := sl a (dens φ) t - sl b (dens φ) t; let D := 1 - Qp a b (dens φ) t * Kj a k - Pp a b (dens φ) t * Kj b (-(a - b))
    0 < D ∧ 1.4 ^ 2 * A ^ 2 < 2 * D * ((a - b) * B + 0.4 * k * A) := sorry
end
/-- END-LOWER-SLOPE. PROVED in test/Lower.lean -/
theorem lower {y q : ℝ} (y1 : 1 ≤ y) (q0 : 0.3 ≤ q) (q1 : q ≤ 0.442) :
    0.0982 * q / (0.992 - 3.016 * q + 1.94 * q ^ 2) < y * (0.4 * (1 - 2 * q) / (1 - q)) +
      0.22 * y ^ 2 / q ^ 2 * exp (-(y * (20 * (0.581 + log (1 - q))))) := sorry
/-- ONE-LOG and the upper endpoint of END-COMMON -/
theorem upper {y q J : ℝ} (y1 : 1 ≤ y) (q0 : 0.3 ≤ q) (q1 : q ≤ 0.442) (hJ : J = (1.788 + 0.219 / min y 2) * q * (1 - q)) :
    0.0982 * q / (0.992 - q * (2.046 + 0.97 * (1 - 2 * J))) < y * (0.4 * (1 - 2 * J) / (1 - J)) +
      0.22 * y ^ 2 / q ^ 2 * exp (-(y * (20 * (0.581 + log (1 - q))))) := sorry

/-! ## File F. Regions -/
theorem R1 {a b : ℝ} (hb : 0 < b) (hab : b < a) (h : a ≤ 0.45) : UniqueAt a b := sorry
section
variable {a b : ℝ} (hb : 0 < b) (hab : b < a) (hs : a + b < 1)
include hb hab hs
theorem R2 (h : 0.45 ≤ a) (h' : a ≤ 0.55) (h2 : b ≤ 0.15) : InjAt a b := sorry
theorem R3 (h : 0.45 ≤ a) (h' : a ≤ 0.55) (h2 : a - b ≤ 0.10) : InjAt a b := sorry
theorem R4 (h : 0.45 ≤ a) (h' : a ≤ 0.55) (h2 : 0.10 ≤ a - b) (h3 : a - b ≤ 0.20) : InjAt a b := sorry
theorem R5 (h : 0.45 ≤ a) (h' : a ≤ 0.55) (h2 : 0.15 ≤ b) (h3 : 0.20 ≤ a - b) : InjAt a b := sorry
theorem R6 (h : 0.60 ≤ a) (h' : a < 2 / 3) (h2 : 2 * a - 1 ≤ b) : InjAt a b := sorry
theorem R7 (h : 0.55 ≤ a) (h' : a ≤ 0.60) (h2 : 2 * a - 1 ≤ b) : InjAt a b := sorry
theorem R8 (h : 0.55 ≤ a) (h' : a ≤ 0.60) (h2 : b ≤ 2 * a - 1) : InjAt a b := sorry
theorem R9 (h : 0.60 ≤ a) (h' : a ≤ 2 / 3) (h2 : b ≤ 2 * a - 1) : InjAt a b := sorry
theorem C85 (h : 2 / 3 ≤ a) (h' : a ≤ 0.85) : InjAt a b := sorry
theorem C8 (h : 0.85 ≤ a) (h' : a ≤ 0.87) (h2 : 0.118 ≤ b) : InjAt a b := sorry
theorem S15 (h : 0.85 ≤ a) (h' : a ≤ 0.90) (h2 : b ≤ 0.13) (h3 : a < 0.87 → b ≤ 0.118) : InjAt a b := sorry
theorem S10 (h : 0.90 ≤ a) (h' : a ≤ 0.93) : InjAt a b := sorry
theorem S07 (h : 0.93 ≤ a) (h' : a ≤ 0.94) : InjAt a b := sorry
theorem S06 (h : 0.94 ≤ a) (h' : a ≤ 0.95) : InjAt a b := sorry
theorem S05 (h : 0.95 ≤ a) : InjAt a b := sorry

/-- assembly, proved here from the statements above -/
theorem inj_all (h : 0.45 ≤ a) : InjAt a b := by
  rcases le_total a 0.55 with h1 | h1
  · rcases le_total b 0.15 with c | c
    · exact R2 hb hab hs h h1 c
    rcases le_total (a - b) 0.10 with d | d
    · exact R3 hb hab hs h h1 d
    rcases le_total (a - b) 0.20 with e | e
    exacts [R4 hb hab hs h h1 d e, R5 hb hab hs h h1 c e]
  rcases le_total a 0.60 with h2 | h2
  · rcases le_total b (2 * a - 1) with c | c
    exacts [R8 hb hab hs h1 h2 c, R7 hb hab hs h1 h2 c]
  rcases le_total (2 / 3) a with h3 | h3
  swap
  · rcases le_total b (2 * a - 1) with c | c
    · exact R9 hb hab hs h2 h3 c
    rcases h3.lt_or_eq with d | d
    exacts [R6 hb hab hs h2 d c, by linarith]
  rcases le_total a 0.85 with h4 | h4
  · exact C85 hb hab hs h3 h4
  rcases le_total a 0.90 with h5 | h5
  · rcases le_total a 0.87 with d | d
    · rcases le_total b 0.118 with c | c
      exacts [S15 hb hab hs h4 h5 (by linarith) fun _ => c, C8 hb hab hs h4 d c]
    · exact S15 hb hab hs h4 h5 (by linarith) fun e => absurd e (not_lt.2 d)
  rcases le_total a 0.93 with h6 | h6
  · exact S10 hb hab hs h5 h6
  rcases le_total a 0.94 with h7 | h7
  · exact S07 hb hab hs h6 h7
  rcases le_total a 0.95 with h8 | h8
  exacts [S06 hb hab hs h7 h8, S05 hb hab hs h8]
end
theorem h4 : H4 := fun a b hb hab hs => by
  rcases le_total a 0.45 with h | h
  · exact R1 hb hab h
  refine continuation (a := 0.45) (b := 0.20) (by norm_num) ⟨hb, hab, hs⟩ (fun t ht => ?_) (R1 (by norm_num) (by norm_num) le_rfl)
  obtain ⟨t0, t1⟩ := ht
  have t1' : 0 ≤ 1 - t := by linarith
  rcases t0.eq_or_lt with rfl | t0
  · norm_num; exact inj_all (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  refine inj_all ?_ ?_ ?_ ?_
  · positivity
  · nlinarith
  · nlinarith
  · nlinarith
end
end Smol1.C
