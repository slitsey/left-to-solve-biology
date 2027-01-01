import Piece1.Final
import Piece1.Dilate
import Piece1.Laplace
/-! Shared definitions. Coordinator-owned: agents do not edit. -/
open MeasureTheory Set Filter Topology Real Bio.smoluchowski_self_similar_uniqueness
namespace Smol1
noncomputable section

/-! ## File A. Definitions -/
/-- `t = log s`; `P = s^(1-b) p_a`, `Q = s^(1-a) p_b`. -/
def Pp (a b : ℝ) (ν : Measure ℝ) (t : ℝ) : ℝ := exp (-(b * t)) * Tr ν a (exp t)
def Qp (a b : ℝ) (ν : Measure ℝ) (t : ℝ) : ℝ := exp (-(a * t)) * Tr ν b (exp t)
/-- slope `-(d/dt) log p_j`; `u = sl a`, `w = sl b`. -/
def sl (j : ℝ) (ν : Measure ℝ) (t : ℝ) : ℝ := 1 - exp t * Td ν j (exp t) / Tr ν j (exp t)
/-- tilted moment `M_j`, weight `z² e^{-sz}`. -/
def Mt (ν : Measure ℝ) (j t : ℝ) : ℝ :=
  (∫ x, (exp t * x) ^ j * (x ^ 2 * exp (-(exp t * x))) ∂ν) / ∫ x, x ^ 2 * exp (-(exp t * x)) ∂ν
/-- past and future filters in log time -/
def Lf (i : ℝ) (f : ℝ → ℝ) (t : ℝ) : ℝ := ∫ y in Ioi 0, exp (-(i * y)) * f (t - y)
def Rf (i : ℝ) (f : ℝ → ℝ) (t : ℝ) : ℝ := ∫ y in Ioi 0, exp (-(i * y)) * f (t + y)
/-- a coefficient-one profile of unit mass, as a density -/
structure Pr (a b : ℝ) (φ : ℝ → ℝ) : Prop where
  meas : Measurable φ
  nn : ∀ x, 0 ≤ φ x
  wp : WP a b (dens φ)
  mass : Mom (dens φ) 1 = 1
/-- signed densities allowed as tangents -/
def Env (a b : ℝ) (ξ : ℝ → ℝ) : Prop :=
  Measurable ξ ∧ ∃ C, ∀ x, 0 < x → |ξ x| ≤ C * x ^ (-1 - a - b) * (1 + x) ^ (-3 : ℝ)
/-- the linearised profile equation -/
def Lin (a b : ℝ) (φ ξ : ℝ → ℝ) : Prop := ∀ᵐ x ∂volume.restrict (Ioi 0),
  x ^ 2 * ξ x = ∫ p in crossing x, p.1 * kernel a b p.1 p.2 * (ξ p.1 * φ p.2 + φ p.1 * ξ p.2)
def InjAt (a b : ℝ) : Prop := ∀ φ ξ, Pr a b φ → Env a b ξ → Lin a b φ ξ →
  ∫ x in Ioi 0, x * ξ x = 0 → ξ =ᵐ[volume.restrict (Ioi 0)] 0
/-- the transform `s^{-2} ∫ (1-(1+sx)e^{-sx}) ξ` times `s^e`, in log time -/
def Tx (e : ℝ) (ξ : ℝ → ℝ) (t : ℝ) : ℝ :=
  exp ((e - 2) * t) * ∫ x in Ioi 0, (1 - (1 + exp t * x) * exp (-(exp t * x))) * ξ x
/-- `s^e` times the signed `E_j` -/
def Ex (e j : ℝ) (ξ : ℝ → ℝ) (t : ℝ) : ℝ := exp (e * t) * ∫ x in Ioi 0, (1 - exp (-(exp t * x))) / exp t * x ^ j * ξ x
/-- everything the scalar parts may use about one point of one profile -/
structure Adm (a b P Q u w M : ℝ) : Prop where
  P0 : 0 < P
  Q0 : 0 < Q
  w0 : 0 < w
  wu : w ≤ u
  u1 : u < 1
  M0 : 0 < M
  M4 : M ≤ 4
  Pw : P * (2 * P) ^ (b / (1 - b)) ≤ w
  wP : w ≤ P * (u / Q) ^ (b / a)
  Q1 : Q ≤ (6 * (1 - a)) ^ (1 - a) * a ^ a / 2
  Q2 : Q ≤ 1 / min (4 ^ a) 2
  I1 : Q * (2 - u - w) ≤ M ^ (1 - a) * (1 - u)
  I2 : (1 - u) / (2 - u - w) ≤ Q * ((1 - w) / (2 - u - w) / P) ^ ((1 - a) / (1 - b))
  M1 : M * (2 - u - w) ≤ 2
  M2 : M ≤ 1 - 2 * (1 - u) * (1 - w) / (2 - u - w) + P * max 1 M ^ b + Q * max 1 M ^ a
  M3 : M ≤ 1 + P * max 1 M ^ b + (1 + P * max 1 M ^ b - 2 * (1 - w)) * ((1 - u) / (1 - w))

/-- the channel sum in the primitive test: `K_j`-form of (2) against `M Y` -/
def ShortLB (j τ : ℝ) (M K Y : ℝ → ℝ) : Prop :=
  ∫ t, M t * K t * Y t ^ 2 ≤ ∫ t, M t * Y t * ((1 - j ^ 2 - j) * Y t + j * (1 - τ) * Lf (1 - τ) Y t
    + ∑' i : ℕ, hc j (i + 1) * (Y t - (i + 1 + τ) * Rf (i + 1 + τ) Y t))
/-- the past paired with the first future (R0): `l` is the loss with parameters `ξ, η, θ` -/
def loss (j τ γ ξ η θ : ℝ) : ℝ := let J := hc j 1 / j
  let A := ξ * (1 - γ); let B := η * (1 + γ); let C := θ * γ
  let U := (1 - τ - ξ - θ) / 2; let V := (-(J * (1 + τ)) - η + θ) / 2
  (B * U ^ 2 + A * V ^ 2 - 2 * C * U * V) / (A * B - C ^ 2)
/-- `K_j(x)` of the second-moment test -/
def Kj (j x : ℝ) : ℝ := (j / (1 - x / 2) + ∑' i : ℕ, hc j (i + 1) / (i + 1 + x / 2)) / Real.Gamma (2 - j)
/-- a visit below level `L` that began by a downward arrival at time `t₁` -/
def Visit (a b : ℝ) (φ : ℝ → ℝ) (L t₁ t : ℝ) : Prop := t₁ ≤ t ∧ Pp a b (dens φ) t₁ = L ∧ 1 - sl a (dens φ) t₁ ≤ b ∧
  ∀ r ∈ Icc t₁ t, Pp a b (dens φ) r ≤ L
def Mx (n b : ℝ) : ℝ := 0.606 - 1.63 * b - b * log (0.106 / b) - 0.52 * (0.05 - n)
/-- right side of the primitive equation for `Y = R_0 (s^m V)`, with coefficients `P, Q` (PRIMITIVE-LEMMA (2)) -/
def PrimRHS (a b : ℝ) (P Q Y : ℝ → ℝ) (t : ℝ) : ℝ :=
  -(Q t * (Real.Gamma (2 - a))⁻¹ * ((1 - a ^ 2 - a) * Y t + a * (1 - (a - b)) * Lf (1 - (a - b)) Y t
        - (1 - a ^ 2) * (a - b) * Rf (a - b) Y t + ∑' i : ℕ, hc a (i + 1) * (Y t - (i + 1 + (a - b)) * Rf (i + 1 + (a - b)) Y t))
      + P t * (Real.Gamma (2 - b))⁻¹ * ((1 - b ^ 2 - b) * Y t + b * Lf 1 Y t
        + ∑' i : ℕ, hc b (i + 1) * (Y t - (i + 1) * Rf (i + 1) Y t)))
end
end Smol1
