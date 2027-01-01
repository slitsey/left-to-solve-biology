import Pos.R6f
import Pos.R6k
/-! R6: corrected row lemma and the 18 cases of the scalar sign. -/
open Real
set_option linter.all false
namespace Smol1
noncomputable section

lemma r6m_chB {y q w t τ χ α qh F lam b c p L0 A0 C0 D0 E0 T0 H0 U : ℝ}
    (y0 : 0 ≤ y) (y1 : y ≤ 1 / 6) (q0 : 0 < q) (q1 : q ≤ 0.46) (w0 : 0 ≤ w) (w1 : w ≤ 1) (t0 : 0 ≤ t)
    (et : t = 1.14 * q) (lam0 : 0 ≤ lam) (lam1 : lam ≤ 1) (eL : L0 = 0.2407 + 1.055 * w) (eU : U = t * (1 - w) ^ 2)
    (hb : 0.7 ≤ b) (b2 : b ≤ 1.12) (c0 : 0 ≤ c) (c1 : c ≤ 0.8) (A00 : 0 ≤ A0) (C0p : 0 ≤ C0)
    (p1 : 2.21 * c * 1.12 ≤ p)
    (p2 : (1.325 * b + 2.21 * c) ≤ p + 0.65 * b - 3.055 * c * (0.46 * 0.2407))
    (p3 : 0 ≤ p + 0.65 * b - 3.055 * c * (0.46 * 1.3))
    (hA : A0 ≤ b * lam) (hC : C0 ≤ c * lam) (hD : D0 ≤ 1.14 * (1 - lam) * b) (hE : E0 ≤ 1.14 * (lam * b / 2 + c))
    (α0 : 0 ≤ α) (F1 : 1 ≤ F) (hqh : F * α ≤ qh) (αq : α ≤ qh) (hχ : qh * (1 - 0.7 * y)⁻¹ ≤ χ)
    (hT0 : T0 ≤ F * α) (hH0 : H0 ≤ q * α) (tχ : t ≤ χ) (tτ : t ≤ τ) (hτ : χ * w + (1 / 2 - y) * U ≤ τ) :
    ∃ T, 0 ≤ T ∧ T ≤ τ ∧ T ≤ χ ∧
      A0 * T0 * w + C0 * H0 * L0 * w + D0 * q + E0 * q * (1 - w) ^ 2
        ≤ (b + p * y + c * (1 - 2.21 * y) * (q * L0)) * T + c * (1 - 2.21 * y) * U := by
  obtain ⟨V, hV⟩ : ∃ V, V = q * L0 := ⟨_, rfl⟩
  obtain ⟨C, hC'⟩ : ∃ C, C = c * (1 - 2.21 * y) := ⟨_, rfl⟩
  rw [← hV, ← hC']
  have L00 : 0 ≤ L0 := by rw [eL]; linarith
  have V0 : 0 ≤ V := by rw [hV]; exact mul_nonneg q0.le L00
  have V1 : V ≤ 0.46 * (0.2407 + 1.055 * w) := by rw [hV, eL]; exact mul_le_mul_of_nonneg_right q1 (by linarith)
  have yk : 0 < 1 - 2.21 * y := by linarith
  have CC0 : 0 ≤ C := by rw [hC']; exact mul_nonneg c0 yk.le
  have U0 : 0 ≤ U := by rw [eU]; exact mul_nonneg t0 (sq_nonneg _)
  have Ut : U ≤ t * (1 - w) := by
    rw [eU]; exact mul_le_mul_of_nonneg_left (by nlinarith only [w0, w1]) t0
  have χ0 : 0 ≤ χ := t0.trans tχ
  obtain ⟨b', hb'⟩ : ∃ b', b' = b * (1 - 0.65 * y) + 1.9 * c * y * V := ⟨_, rfl⟩
  have cyV : 0 ≤ c * y * V := mul_nonneg (mul_nonneg c0 y0) V0
  have by0 : 0 ≤ b * (1 - 0.65 * y) := mul_nonneg (by linarith) (by linarith)
  have b'0 : 0 ≤ b' := by rw [hb']; linarith only [by0, cyV]
  have pp : 0 ≤ b + p * y - b' := by
    have e : b + p * y - b' = y * (p + 0.65 * b - 1.9 * c * V) := by rw [hb']; ring
    rw [e]; refine mul_nonneg y0 ?_
    have h1 := mul_le_mul_of_nonneg_left (V1.trans (show _ ≤ 0.46 * (0.2407 + 1.055 * 1) by linarith)) c0
    have h2 := mul_le_mul_of_nonneg_left c1 (le_refl (0:ℝ))
    have h3 : 0 ≤ c * V := mul_nonneg c0 V0
    linarith only [p2, h1, h3, hb, c0]
  have P1 : 0 ≤ b' + C * V := add_nonneg b'0 (mul_nonneg CC0 V0)
  have S0 : 0 < b + p * y + C * V := by
    have : 0 ≤ p * y := by
      refine mul_nonneg ?_ y0
      linarith only [p1, c0]
    linarith only [this, mul_nonneg CC0 V0, hb]
  obtain ⟨μ, hμ⟩ : ∃ μ, μ = (b' + C * V) / (b + p * y + C * V) := ⟨_, rfl⟩
  have μ0 : 0 ≤ μ := by rw [hμ]; exact div_nonneg P1 S0.le
  have μ1 : μ ≤ 1 := by rw [hμ, div_le_one S0]; linarith only [pp]
  have μS : μ * (b + p * y + C * V) = b' + C * V := by rw [hμ]; exact div_mul_cancel₀ _ S0.ne'
  obtain ⟨X, hX⟩ : ∃ X, X = χ * w + (1 / 2 - y) * U := ⟨_, rfl⟩
  have X0 : 0 ≤ X := by rw [hX]; exact add_nonneg (mul_nonneg χ0 w0) (mul_nonneg (by linarith) U0)
  have Xχ : X ≤ χ := by
    have h1 : (1 / 2 - y) * U ≤ 1 * (χ * (1 - w)) :=
      mul_le_mul (by linarith) (Ut.trans (mul_le_mul_of_nonneg_right tχ (by linarith))) U0 zero_le_one
    rw [hX]; linarith only [h1]
  obtain ⟨T2, hT2⟩ : ∃ T2, T2 = (1 - μ) * t + μ * X := ⟨_, rfl⟩
  have T20 : 0 ≤ T2 := by rw [hT2]; exact add_nonneg (mul_nonneg (sub_nonneg.2 μ1) t0) (mul_nonneg μ0 X0)
  have T2τ : T2 ≤ τ := by
    have h1 := mul_le_mul_of_nonneg_left tτ (sub_nonneg.2 μ1)
    have h2 := mul_le_mul_of_nonneg_left (hX.le.trans hτ) μ0
    rw [hT2]; linarith only [h1, h2]
  have T2χ : T2 ≤ χ := by
    have h1 := mul_le_mul_of_nonneg_left tχ (sub_nonneg.2 μ1)
    have h2 := mul_le_mul_of_nonneg_left Xχ μ0
    rw [hT2]; linarith only [h1, h2]
  refine ⟨(1 - lam) * t + lam * T2, add_nonneg (mul_nonneg (sub_nonneg.2 lam1) t0) (mul_nonneg lam0 T20), ?_, ?_, ?_⟩
  · have h1 := mul_le_mul_of_nonneg_left tτ (sub_nonneg.2 lam1)
    have h2 := mul_le_mul_of_nonneg_left T2τ lam0
    linarith only [h1, h2]
  · have h1 := mul_le_mul_of_nonneg_left tχ (sub_nonneg.2 lam1)
    have h2 := mul_le_mul_of_nonneg_left T2χ lam0
    linarith only [h1, h2]
  -- F1 ≤ the value at `t`
  have F1le : (b + c * V) * t + c * U ≤ (b + p * y + C * V) * t + C * U := by
    have e : (b + p * y + C * V) * t + C * U - ((b + c * V) * t + c * U)
        = y * t * (p - 2.21 * c * (V + (1 - w) ^ 2)) := by rw [hC', eU]; ring
    have v2 : V + (1 - w) ^ 2 ≤ 1.12 := by nlinarith only [V1, w0, w1, mul_nonneg w0 (sub_nonneg.2 w1)]
    have h1 := mul_le_mul_of_nonneg_left v2 (show (0:ℝ) ≤ 2.21 * c by linarith)
    have h2 := mul_nonneg (mul_nonneg y0 t0) (show 0 ≤ p - 2.21 * c * (V + (1 - w) ^ 2) by linarith only [h1, p1])
    linarith only [e, h2]
  have F2le : (b + c * V) * (qh * w + U / 2) + c * U ≤ (b + p * y + C * V) * T2 + C * U := by
    have e1 : (b + p * y + C * V) * T2 = (b' + C * V) * X + (b + p * y - b') * t := by
      rw [hT2]; linear_combination (X - t) * μS
    have k1 : (b + c * V) * qh ≤ (b' + C * V) * χ := by
      have e : (b + c * V) * (1 - 0.65 * y) ≤ b' + C * V := by
        have h1 := mul_nonneg cyV (show (0:ℝ) ≤ 1.9 + 0.65 - 2.21 by norm_num)
        rw [hb', hC']; linarith only [h1]
      have yy : 0 < 1 - 0.7 * y := by linarith
      have qh0 : 0 ≤ qh := α0.trans αq
      have h1 : qh ≤ (1 - 0.7 * y) * χ := by
        have := mul_le_mul_of_nonneg_left hχ yy.le
        rwa [mul_comm qh, ← mul_assoc, mul_inv_cancel₀ yy.ne', one_mul] at this
      have h2 : qh ≤ (1 - 0.65 * y) * χ := h1.trans (mul_le_mul_of_nonneg_right (by linarith) χ0)
      have h3 := mul_le_mul_of_nonneg_left h2 (add_nonneg (by linarith : (0:ℝ) ≤ b) (mul_nonneg c0 V0))
      have h4 := mul_le_mul_of_nonneg_right e χ0
      linarith only [h3, h4]
    have k2 : (b + c * V) / 2 + c - y * (1.325 * b + 1.155 * c * V + 2.21 * c)
        ≤ (b' + C * V) * (1 / 2 - y) + C := by
      have e : (b' + C * V) * (1 / 2 - y) + C - ((b + c * V) / 2 + c - y * (1.325 * b + 1.155 * c * V + 2.21 * c))
          = y * (y * (0.65 * b) + c * V * (1.155 + 0.95 - 1.105 - 1) + y * (c * V) * (2.21 - 1.9)) := by
        rw [hb', hC']; ring
      have h1 : 0 ≤ y * (y * (0.65 * b) + c * V * (1.155 + 0.95 - 1.105 - 1) + y * (c * V) * (2.21 - 1.9)) := by
        refine mul_nonneg y0 (add_nonneg (add_nonneg (mul_nonneg y0 (by linarith)) ?_) ?_)
        · exact mul_nonneg (mul_nonneg c0 V0) (by norm_num)
        · exact mul_nonneg (mul_nonneg y0 (mul_nonneg c0 V0)) (by norm_num)
      linarith only [e, h1]
    have k3 : y * (1.325 * b + 1.155 * c * V + 2.21 * c) * U ≤ (b + p * y - b') * t := by
      have e : (b + p * y - b') * t = y * t * (p + 0.65 * b - 1.9 * c * V) := by rw [hb']; ring
      have key : (1.325 * b + 1.155 * c * V + 2.21 * c) * (1 - w) ^ 2 ≤ p + 0.65 * b - 1.9 * c * V := by
        have h1 : (1 - w) ^ 2 ≤ 1 := by nlinarith only [w0, w1]
        have h2 : 1.155 * c * V * (1 - w) ^ 2 ≤ 1.155 * c * V := by
          have := mul_le_mul_of_nonneg_left h1 (show 0 ≤ 1.155 * c * V by
            have := mul_nonneg c0 V0; linarith)
          linarith only [this]
        have h3 := mul_le_mul_of_nonneg_left V1 c0
        have h4 : (1.325 * b + 2.21 * c) * (1 - w) ^ 2
            ≤ p + 0.65 * b - 3.055 * c * (0.46 * (0.2407 + 1.055 * w)) := by
          have e : p + 0.65 * b - 3.055 * c * (0.46 * (0.2407 + 1.055 * w)) - (1.325 * b + 2.21 * c) * (1 - w) ^ 2
              = (1 - w) * (p + 0.65 * b - 3.055 * c * (0.46 * 0.2407) - (1.325 * b + 2.21 * c))
                + w * (p + 0.65 * b - 3.055 * c * (0.46 * (0.2407 + 1.055)))
                + (1.325 * b + 2.21 * c) * (w * (1 - w)) := by ring
          have s1 : 0 ≤ (1 - w) * (p + 0.65 * b - 3.055 * c * (0.46 * 0.2407) - (1.325 * b + 2.21 * c)) :=
            mul_nonneg (by linarith) (by linarith only [p2, c0])
          have s2 : 0 ≤ w * (p + 0.65 * b - 3.055 * c * (0.46 * (0.2407 + 1.055))) :=
            mul_nonneg w0 (by linarith only [p3, c0])
          have s3 : 0 ≤ (1.325 * b + 2.21 * c) * (w * (1 - w)) :=
            mul_nonneg (by linarith) (mul_nonneg w0 (by linarith))
          linarith only [e, s1, s2, s3]
        linarith only [h2, h3, h4]
      have := mul_le_mul_of_nonneg_left key (mul_nonneg y0 t0)
      rw [e, eU]; linarith only [this]
    have m1 := mul_le_mul_of_nonneg_right k1 w0
    have m2 := mul_le_mul_of_nonneg_right k2 U0
    rw [e1, hX]; linarith only [m1, m2, k3]
  have Aterm : A0 * T0 * w + C0 * H0 * L0 * w + D0 * q + E0 * q * (1 - w) ^ 2
      ≤ (1 - lam) * ((b + c * V) * t + c * U) + lam * ((b + c * V) * (qh * w + U / 2) + c * U) := by
    have qh0 : 0 ≤ qh := α0.trans αq
    have a1 : A0 * T0 ≤ b * lam * qh :=
      (mul_le_mul_of_nonneg_left (hT0.trans hqh) A00).trans (mul_le_mul_of_nonneg_right hA qh0)
    have a2 : C0 * H0 ≤ c * lam * (q * qh) :=
      (mul_le_mul_of_nonneg_left (hH0.trans (mul_le_mul_of_nonneg_left αq q0.le)) C0p).trans
        (mul_le_mul_of_nonneg_right hC (mul_nonneg q0.le qh0))
    have m1 := mul_le_mul_of_nonneg_right a1 w0
    have m2 := mul_le_mul_of_nonneg_right a2 (mul_nonneg L00 w0)
    have m3 := mul_le_mul_of_nonneg_right hD q0.le
    have m4 := mul_le_mul_of_nonneg_right hE (mul_nonneg q0.le (sq_nonneg (1 - w)))
    have rest : 0 ≤ c * V * ((1 - lam) * t + lam * U / 2) :=
      mul_nonneg (mul_nonneg c0 V0) (add_nonneg (mul_nonneg (sub_nonneg.2 lam1) t0)
        (by have := mul_nonneg lam0 U0; linarith))
    have id : (1 - lam) * ((b + c * V) * t + c * U) + lam * ((b + c * V) * (qh * w + U / 2) + c * U)
        = b * lam * qh * w + c * lam * (q * qh) * (L0 * w) + 1.14 * (1 - lam) * b * q
          + 1.14 * (lam * b / 2 + c) * (q * (1 - w) ^ 2) + c * V * ((1 - lam) * t + lam * U / 2) := by
      rw [eU, et, hV]; ring
    linarith only [id, m1, m2, m3, m4, rest]
  have n1 := mul_le_mul_of_nonneg_left F1le (sub_nonneg.2 lam1)
  have n2 := mul_le_mul_of_nonneg_left F2le lam0
  linarith only [Aterm, n1, n2]

lemma r6m_row {a b d n z x y q w g τ M S Ga r L α β F χ ξ l η bi c p lam s φ N q1' κ1 A0 A1 C0 C1 D0 D1 E0 E1 T0 T1 H0 H1 : ℝ}
    (P : r6P a b d n z x y q w g τ M S Ga r L α β F χ)
    (ξh : ξ = 0.2 ∨ ξ = 0.97) (lam0 : 0 ≤ lam) (lam1 : lam ≤ 1)
    (η0 : 0 ≤ η) (η1 : η ≤ 1.66) (cη : c ≤ 0.485 * η) (c0 : 0 ≤ c) (c1 : c ≤ 0.8)
    (b0 : 0.7 ≤ bi) (b2 : bi ≤ 1.12)
    (p1 : 2.21 * c * 1.12 ≤ p) (p2 : 1.325 * bi + 2.21 * c ≤ p + 0.65 * bi - 3.055 * c * (0.46 * 0.2407))
    (p3 : 0 ≤ p + 0.65 * bi - 3.055 * c * (0.46 * 1.3))
    (hBx : ∀ x : ℝ, 0 ≤ x → x ≤ 1 / 6 →
      (bi - 0.36 * x) * (1.5 + x) ≤ 0.97 * (2 + 2 * x - η * (0.5 + x) - (0.5 + x) * l * (1.5 + x)))
    (hBy : ∀ y : ℝ, 0 ≤ y → y ≤ 1 / 6 →
      (bi + p * y) * (1.5 + y) ≤ (0.97 - 0.2 * y) * (2 + 4 * y - η * (0.5 - y) - (0.5 - y) * l * (1.5 + y)))
    (A00 : 0 ≤ A0) (A10 : 0 ≤ A1) (C0p : 0 ≤ C0) (C1p : 0 ≤ C1)
    (κh : κ1 = 1 ∨ (q ≤ 0.32 ∧ κ1 = 1.18))
    (pA : ∀ θ s : ℝ, 0 ≤ θ → θ ≤ 1 → 0 ≤ s → s ≤ 0.269 →
      (1 - θ) * A0 + θ * A1 * exp (-s) ≤ (bi - 0.06 * θ) * lam * exp (-(θ * s)))
    (pC : ∀ θ s : ℝ, 0 ≤ θ → θ ≤ 1 → 0 ≤ s → s ≤ 0.269 →
      (1 - θ) * C0 + θ * C1 * exp (-s) ≤ c * (1 + θ / 3) * lam * exp (-(θ * s)))
    (pD : ∀ θ : ℝ, 0 ≤ θ → θ ≤ 1 → (1 - θ) * D0 + θ * D1 ≤ 1.14 * (1 + θ / 3) * (1 - lam) * (bi - 0.06 * θ))
    (pE : ∀ θ : ℝ, 0 ≤ θ → θ ≤ 1 → (1 - θ) * E0 + θ * E1
      ≤ 1.14 * (1 + θ / 3) * (1 + (κ1 - 1) * θ) * (lam * (bi - 0.06 * θ) * (1 / 2 + θ / 6) + c * (1 + θ / 3)))
    (hT0 : T0 ≤ F * α) (hT1 : T1 ≤ F * β) (hH0 : H0 ≤ q * α) (hH1 : H1 ≤ q * β)
    (s0 : 0 ≤ s) (s1 : s ≤ 0.9) (qs : q * s ≤ 0.2)
    (hφ : s = 0 ∨ (0 < φ ∧ q ≤ q1' ∧ (1 - z) * q ^ (1 - z) ≤ N ∧
      φ ≤ 0.7 * (1 - 0.35 * (0.4 + 0.73 * q1')) * (1.317 - ξ * q1' - 1.038 * η * N) ∧
      0 ≤ 1.317 - ξ * q1' - 1.038 * η * N ∧ q1' ≤ 0.46))
    (hχq : χ * q ≤ q ^ (1 - z))
    (fin : ∀ θ : ℝ, 0 ≤ θ → θ ≤ 1 →
      0 < -0.255 + s / 3 - 0.633 * q * s - s ^ 2 * q / (4 * φ)
        + θ / 6 * (0.3 + 1.2 * ξ - (0.8 + 0.604 * q) * s - 0.067 * max 0 (s - ξ))
        + ((1 - θ) * (A0 * T0 * w + C0 * H0 * (0.2407 + 1.055 * w) * w + D0 * q + E0 * q * (1 - w) ^ 2)
          + θ * (A1 * T1 * w + C1 * H1 * (0.2407 + 1.055 * w) * w + D1 * q + E1 * q * (1 - w) ^ 2))
        + ξ * (q * (0.2407 + 1.055 * w)) - (0.75 + ξ) * w) :
    0 < Ga * M / (a * q) + 0.75 * n - (0.505 + 0.6 * max 0 (d - 1 / 3)) + ξ * (n - d) + ξ * (q * L - M)
      - (0.75 + ξ) * w
      + (r * (1 / a - a * (1 - z) ^ 2 - (1 - z) * (l + η * a)) + r * (1 - z) * η * (g + q * L - M)) * τ := by
  have a0 : 0 < a := by linarith only [P.a0]
  have q0 := P.q0
  have ξ0 : 0 ≤ ξ := by rcases ξh with rfl | rfl <;> norm_num
  have ξ1 : ξ ≤ 0.97 := by rcases ξh with rfl | rfl <;> norm_num
  have x0 : 0 ≤ x := by rw [P.ex]; exact le_max_right _ _
  have y0 : 0 ≤ y := by rw [P.ey]; exact le_max_right _ _
  have x1 := P.x1
  have y1 := P.y1
  have zxy : z = 0.5 - x + y ∧ (x = 0 ∨ y = 0) := by
    rw [P.ex, P.ey]
    rcases le_total z 0.5 with h | h
    · rw [max_eq_left (by linarith), max_eq_right (by linarith)]; exact ⟨by ring, Or.inr rfl⟩
    · rw [max_eq_right (by linarith), max_eq_left (by linarith)]; exact ⟨by ring, Or.inl rfl⟩
  obtain ⟨ez, xy⟩ := zxy
  have eda : d = z * a := by rw [P.ez]; field_simp
  have z1 : 0 ≤ 1 - z := by linarith only [ez, x0, y1]
  have z2 : 1 - z ≤ 2 / 3 := by linarith only [ez, x1, y0]
  have r00 : 0 ≤ r := le_trans (by linarith only [y1]) P.r0
  have C00 : 0 ≤ r * (1 - z) * η := mul_nonneg (mul_nonneg r00 z1) η0
  have amax : a * (1.5 + x + y) ≤ 1 := by
    rcases xy with h | h
    · have e : a * (1 + z) ≤ 1 := by
        have := P.dn; rw [P.en, eda] at this; linarith only [this]
      rw [ez, h] at e; rw [h]; linarith only [e]
    · have e : a * (2 - z) ≤ 1 := by
        have := P.ab; rw [eda] at this; linarith only [this]
      rw [ez, h] at e; rw [h]; linarith only [e]
  -- B and C
  have br : (bi - 0.36 * x + p * y)
      ≤ r * (1 / a - a * (1 - z) ^ 2 - (1 - z) * (l + η * a)) ∧ c * (1 + 2 * x - 2.21 * y) ≤ r * (1 - z) * η := by
    obtain ⟨e, he⟩ : ∃ e, e = 1.5 + x + y := ⟨_, rfl⟩
    have e0 : 0 < e := by rw [he]; linarith
    have ae : a ≤ 1 / e := by rw [le_div_iff₀ e0, he]; exact amax
    have mono : e - (1 - z) ^ 2 / e - (1 - z) * (l + η / e)
        ≤ 1 / a - a * (1 - z) ^ 2 - (1 - z) * (l + η * a) := by
      have h1 : e ≤ 1 / a := by rw [le_div_iff₀ a0, he, mul_comm]; exact amax
      have h2 := mul_le_mul_of_nonneg_right ae (sq_nonneg (1 - z))
      have h3 := mul_le_mul_of_nonneg_left ae (mul_nonneg z1 η0)
      have e1 : (1 - z) ^ 2 / e = 1 / e * (1 - z) ^ 2 := by ring
      have e2 : (1 - z) * (l + η / e) = (1 - z) * l + (1 - z) * η * (1 / e) := by ring
      linarith only [h1, h2, h3, e1, e2]
    have low : bi - 0.36 * x + p * y ≤ (0.97 - 0.2 * y) * (e - (1 - z) ^ 2 / e - (1 - z) * (l + η / e)) ∧
        c * (1 + 2 * x - 2.21 * y) ≤ (0.97 - 0.2 * y) * ((1 - z) * η) := by
      have E : ∀ R : ℝ, R * e ≤ (0.97 - 0.2 * y) * (e ^ 2 - (1 - z) ^ 2 - (1 - z) * (l * e + η)) →
          R ≤ (0.97 - 0.2 * y) * (e - (1 - z) ^ 2 / e - (1 - z) * (l + η / e)) := by
        intro R h
        refine le_of_mul_le_mul_right (h.trans (le_of_eq ?_)) e0
        field_simp
      rcases xy with h | h
      · have hz : 1 - z = 0.5 - y := by rw [ez, h]; ring
        constructor
        · refine E _ ?_
          have := hBy y y0 y1
          rw [he, hz, h]; linear_combination this
        · rw [hz, h]
          have h1 := mul_le_mul_of_nonneg_right cη (show 0 ≤ 1 - 2.21 * y by linarith)
          have h2 : 0 ≤ η * (0.2 * y ^ 2 + 0.00185 * y) :=
            mul_nonneg η0 (add_nonneg (mul_nonneg (by norm_num) (sq_nonneg y)) (mul_nonneg (by norm_num) y0))
          linarith only [h1, h2]
      · have hz : 1 - z = 0.5 + x := by rw [ez, h]; ring
        constructor
        · refine E _ ?_
          have := hBx x x0 x1
          rw [he, hz, h]; linear_combination this
        · rw [hz, h]
          have h1 := mul_le_mul_of_nonneg_right cη (show 0 ≤ 1 + 2 * x by linarith)
          linarith only [h1]
    obtain ⟨l1, l2⟩ := low
    have pos : 0 ≤ e - (1 - z) ^ 2 / e - (1 - z) * (l + η / e) := by
      refine nonneg_of_mul_nonneg_right ?_ (show (0:ℝ) < 0.97 - 0.2 * y by linarith)
      refine le_trans ?_ l1
      have : 0 ≤ p * y := mul_nonneg (by linarith only [p1, c0]) y0
      linarith only [this, b0, x1]
    constructor
    · exact l1.trans (mul_le_mul P.r0 mono pos r00)
    · refine l2.trans ?_
      rw [mul_assoc]; exact mul_le_mul_of_nonneg_right P.r0 (mul_nonneg z1 η0)
  obtain ⟨hB, hC⟩ := br
  have Ch0 : 0 ≤ c * (1 + 2 * x - 2.21 * y) := mul_nonneg c0 (by linarith)
  have Cup : r * (1 - z) * η ≤ 1.038 * (1 - z) * η :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right P.r1 z1) η0
  have L00 : (0:ℝ) ≤ 0.2407 + 1.055 * w := by linarith only [P.w0]
  have CM : r * (1 - z) * η * M ≤ 1.038 * (2 / 3) * 1.66 * 0.144 := by
    refine mul_le_mul (mul_le_mul (mul_le_mul P.r1 z2 z1 (by norm_num)) η1 η0 (by norm_num)) P.M1 P.M0 (by norm_num)
  have Φ0 : 0 ≤ (bi - 0.36 * x + p * y) + c * (1 + 2 * x - 2.21 * y) * (q * (0.2407 + 1.055 * w))
      - r * (1 - z) * η * M := by
    have h1 := mul_nonneg Ch0 (mul_nonneg q0.le L00)
    have h2 : 0 ≤ p * y := mul_nonneg (by linarith only [p1, c0]) y0
    linarith only [h1, h2, CM, b0, x1]
  -- the second channel
  obtain ⟨θ, hθ⟩ : ∃ θ, θ = 6 * x := ⟨_, rfl⟩
  have θ0 : 0 ≤ θ := by rw [hθ]; linarith
  have θ1 : θ ≤ 1 := by rw [hθ]; linarith
  have ex6 : x = θ / 6 := by rw [hθ]; ring
  have κ10 : 1 ≤ 1 + (κ1 - 1) * θ := by
    have : 1 ≤ κ1 := by rcases κh with h | ⟨_, h⟩ <;> rw [h] <;> norm_num
    linarith only [mul_nonneg (sub_nonneg.2 this) θ0]
  have κP : 1 + (κ1 - 1) * θ = 1 ∨ (q ≤ 0.32 ∧ 1 + (κ1 - 1) * θ = 1 + 1.08 * x) := by
    rcases κh with h | ⟨h1, h⟩
    · left; rw [h]; ring
    · right; refine ⟨h1, ?_⟩; rw [h, ex6]; ring
  have sec : ∃ T, 0 ≤ T ∧ T ≤ τ ∧ T ≤ χ ∧
      (1 - θ) * (A0 * T0 * w + C0 * H0 * (0.2407 + 1.055 * w) * w + D0 * q + E0 * q * (1 - w) ^ 2)
      + θ * (A1 * T1 * w + C1 * H1 * (0.2407 + 1.055 * w) * w + D1 * q + E1 * q * (1 - w) ^ 2)
      ≤ ((bi - 0.36 * x + p * y) + c * (1 + 2 * x - 2.21 * y) * (q * (0.2407 + 1.055 * w))) * T
        + c * (1 + 2 * x - 2.21 * y) * (1.14 * (1 + 2 * x) * (1 + (κ1 - 1) * θ) * q * (1 - w) ^ 2) := by
    by_cases hy : y = 0
    · obtain ⟨t, ht⟩ : ∃ t, t = 1.14 * (1 + 2 * x) * (1 + (κ1 - 1) * θ) * q := ⟨_, rfl⟩
      have t0 : 0 ≤ t := by
        rw [ht]
        exact mul_nonneg (mul_nonneg (by linarith) (le_trans zero_le_one κ10)) q0.le
      have tτ : t ≤ τ := ht ▸ P.tτ _ κP
      have tχ : t ≤ χ := ht ▸ P.tχ _ κP
      have tg : t * (1 - w) ^ 2 ≤ g * τ := ht ▸ P.tg _ κP
      have χ0 : 0 ≤ χ := t0.trans tχ
      have eB : bi - 0.36 * x + p * y = bi - 0.06 * θ := by rw [hy, ex6]; ring
      have eC : c * (1 + 2 * x - 2.21 * y) = c * (1 + θ / 3) := by rw [hy, ex6]; ring
      have e2x : 1 + 2 * x = 1 + θ / 3 := by rw [ex6]; ring
      have h1z : 1 - z = 1 / 2 + θ / 6 := by rw [ez, hy, ex6]; ring
      have E1n : 0 ≤ exp (-(θ * (-log (max q 0.2) / 6))) := (exp_pos _).le
      have hA := mul_le_mul_of_nonneg_left (pA θ _ θ0 θ1 P.s0 P.s1) P.α0
      have hCC := mul_le_mul_of_nonneg_left (pC θ _ θ0 θ1 P.s0 P.s1) P.α0
      have B0 : 0 ≤ bi - 0.06 * θ := by linarith
      have hD : ((1 - θ) * D0 + θ * D1) * q ≤ (bi - 0.06 * θ) * (1 - lam) * t := by
        have h1 := mul_le_mul_of_nonneg_right (pD θ θ0 θ1) q0.le
        refine h1.trans ?_
        have h2 := mul_le_mul_of_nonneg_left κ10 (show 0 ≤ (bi - 0.06 * θ) * (1 - lam) * (1.14 * (1 + θ / 3) * q) from
          mul_nonneg (mul_nonneg B0 (sub_nonneg.2 lam1)) (mul_nonneg (by linarith) q0.le))
        rw [ht, e2x]; linarith only [h2]
      have hE : ((1 - θ) * E0 + θ * E1) * q ≤ (lam * (bi - 0.06 * θ) * (1 / 2 + θ / 6) + c * (1 + θ / 3)) * t := by
        refine (mul_le_mul_of_nonneg_right (pE θ θ0 θ1) q0.le).trans (le_of_eq ?_)
        rw [ht, e2x]; ring
      have main := r6_chA (θ := θ) (α := α) (β := β) (E1' := exp (-(θ * (-log (max q 0.2) / 6)))) (χ := χ) (F := F)
        (q := q) (w := w) (t := t) (lam := lam) (B := bi - 0.06 * θ) (C := c * (1 + θ / 3))
        (L0 := 0.2407 + 1.055 * w) (A0 := A0) (A1 := A1) (C0 := C0) (C1 := C1) (D0 := D0) (D1 := D1)
        (E0 := E0) (E1 := E1) (T0 := T0) (T1 := T1) (H0 := H0) (H1 := H1)
        θ0 θ1 q0 P.w0 P.w1 t0 lam0 lam1 B0 (mul_nonneg c0 (by linarith)) L00 P.α0 P.F1 E1n A00 A10 C0p C1p
        (by rw [← P.αβ]; linear_combination hA) (by rw [← P.αβ]; linear_combination hCC) hD hE hT0 hT1 hH0 hH1
        (by rw [hθ]; exact P.Fα)
      have T1le : χ * w + (1 / 2 + θ / 6) * (t * (1 - w) ^ 2) ≤ τ := by
        rw [← h1z]
        exact (add_le_add le_rfl (mul_le_mul_of_nonneg_left tg z1)).trans P.hτ
      have T1χ : χ * w + (1 / 2 + θ / 6) * (t * (1 - w) ^ 2) ≤ χ := by
        have h1 : (1 / 2 + θ / 6) * (t * (1 - w) ^ 2) ≤ 1 * (χ * (1 - w)) := by
          refine mul_le_mul (by linarith) ?_ (mul_nonneg t0 (sq_nonneg _)) zero_le_one
          exact mul_le_mul tχ (by nlinarith only [P.w0, P.w1]) (sq_nonneg _) χ0
        linarith only [h1]
      have T10 : 0 ≤ χ * w + (1 / 2 + θ / 6) * (t * (1 - w) ^ 2) :=
        add_nonneg (mul_nonneg χ0 P.w0) (mul_nonneg (by linarith) (mul_nonneg t0 (sq_nonneg _)))
      refine ⟨lam * (χ * w + (1 / 2 + θ / 6) * (t * (1 - w) ^ 2)) + (1 - lam) * t,
        add_nonneg (mul_nonneg lam0 T10) (mul_nonneg (sub_nonneg.2 lam1) t0), ?_, ?_, ?_⟩
      · have h1 := mul_le_mul_of_nonneg_left T1le lam0
        have h2 := mul_le_mul_of_nonneg_left tτ (sub_nonneg.2 lam1)
        linarith only [h1, h2]
      · have h1 := mul_le_mul_of_nonneg_left T1χ lam0
        have h2 := mul_le_mul_of_nonneg_left tχ (sub_nonneg.2 lam1)
        linarith only [h1, h2]
      · rw [eB, eC, ← ht]; exact main
    · have hx : x = 0 := xy.resolve_right hy
      have θz : θ = 0 := by rw [hθ, hx, mul_zero]
      have κz : 1 + (κ1 - 1) * θ = 1 := by rw [θz]; ring
      have et : 1.14 * (1 + 2 * x) * (1 + (κ1 - 1) * θ) * q = 1.14 * q := by rw [κz, hx]; ring
      have tτ : 1.14 * q ≤ τ := et ▸ P.tτ _ κP
      have tχ : 1.14 * q ≤ χ := et ▸ P.tχ _ κP
      have tg : 1.14 * q * (1 - w) ^ 2 ≤ g * τ := et ▸ P.tg _ κP
      have h1z : 1 - z = 1 / 2 - y := by rw [ez, hx]; ring
      have pA0 := pA 0 0 le_rfl zero_le_one le_rfl (by norm_num)
      have pC0 := pC 0 0 le_rfl zero_le_one le_rfl (by norm_num)
      have pD0 := pD 0 le_rfl zero_le_one
      have pE0 := pE 0 le_rfl zero_le_one
      norm_num at pA0 pC0 pD0 pE0
      have αq : α ≤ F * α := le_mul_of_one_le_left P.α0 P.F1
      obtain ⟨T, T0', Tτ, Tχ, main⟩ := r6m_chB (y := y) (q := q) (w := w) (t := 1.14 * q) (τ := τ) (χ := χ) (α := α)
        (qh := F * α) (F := F) (lam := lam) (b := bi) (c := c) (p := p) (L0 := 0.2407 + 1.055 * w) (A0 := A0) (C0 := C0)
        (D0 := D0) (E0 := E0) (T0 := T0) (H0 := H0) (U := 1.14 * q * (1 - w) ^ 2)
        y0 y1 q0 P.q1 P.w0 P.w1 (by positivity) rfl lam0 lam1 rfl rfl b0 b2 c0 c1 A00 C0p p1 p2 p3
        pA0 pC0 (by linarith only [pD0]) (by linarith only [pE0]) P.α0 P.F1 le_rfl αq (P.Fq hy) hT0 hH0 tχ tτ
        (by rw [← h1z]; exact (add_le_add le_rfl (mul_le_mul_of_nonneg_left tg z1)).trans P.hτ)
      refine ⟨T, T0', Tτ, Tχ, ?_⟩
      rw [et, θz, hx]
      norm_num
      norm_num at main
      linear_combination main
  obtain ⟨T, T0', Tτ, Tχ, main⟩ := sec
  -- the first channel
  have S0 := P.S0
  have R : ξ + r * (1 - z) * η * χ ≤ Ga / (a * q) ∧ s * (d - S) - s ^ 2 * q / (4 * φ)
      ≤ M * (Ga / (a * q) - ξ - r * (1 - z) * η * χ) := by
    have χ0 : 0 ≤ χ := T0'.trans Tχ
    have low : ∀ N' : ℝ, (1 - z) * q ^ (1 - z) ≤ N' → 1.317 - ξ * q - 1.038 * η * N'
        ≤ q * (Ga / (a * q) - ξ - r * (1 - z) * η * χ) := by
      intro N' hN
      have e : q * (Ga / (a * q) - ξ - r * (1 - z) * η * χ) = Ga / a - ξ * q - r * η * ((1 - z) * (χ * q)) := by
        field_simp
      have h1 : 1.317 ≤ Ga / a := by
        rw [le_div_iff₀ a0]; linarith only [P.a1, P.Ga0]
      have h2 : (1 - z) * (χ * q) ≤ N' := (mul_le_mul_of_nonneg_left hχq z1).trans hN
      have h3 := mul_le_mul (mul_le_mul_of_nonneg_right P.r1 η0) h2 (mul_nonneg z1 (mul_nonneg χ0 q0.le))
        (mul_nonneg (by norm_num : (0:ℝ) ≤ 1.038) η0)
      linarith only [e, h1, h3]
    have G0 : 0 ≤ Ga / (a * q) - ξ - r * (1 - z) * η * χ := by
      have h2 := mul_le_mul ξ1 P.q1 q0.le (by norm_num : (0:ℝ) ≤ 0.97)
      have q13 : q ^ (1 / 3 : ℝ) ≤ 0.773 := by
        refine (rpow_le_rpow q0.le P.q1 (by norm_num)).trans ?_
        refine le_of_pow_le_pow_left₀ (n := 3) (by norm_num) (by norm_num) ?_
        rw [← rpow_mul_natCast (by norm_num), show (1 / 3 : ℝ) * ((3:ℕ):ℝ) = 1 by norm_num, rpow_one]; norm_num
      have zz : 1 / 3 ≤ 1 - z := by linarith only [ez, x0, y1]
      have qz : q ^ (1 - z) ≤ 0.773 :=
        (rpow_le_rpow_of_exponent_ge q0 (by linarith only [P.q1]) zz).trans q13
      have G : 0 ≤ q * (Ga / (a * q) - ξ - r * (1 - z) * η * χ) := by
        rcases le_total (1 - z) 0.6 with k | k
        · have h1 := low _ (mul_le_mul k qz (rpow_nonneg q0.le _) (by norm_num))
          linarith only [h1, h2, η1]
        · have a625 : a ≤ 0.625 := by
            have x1' : 0.1 ≤ x := by linarith only [k, ez, y0]
            have h3 := mul_le_mul_of_nonneg_left (show 1.6 ≤ 1.5 + x + y by linarith) a0.le
            linarith only [h3, amax]
          have hN : (1 - z) * q ^ (1 - z) ≤ 2 / 3 * 0.66 := by
            refine mul_le_mul z2 ?_ (rpow_nonneg q0.le _) (by norm_num)
            refine (rpow_le_rpow_of_exponent_ge q0 (by linarith only [P.q1]) k).trans ?_
            refine (rpow_le_rpow q0.le P.q1 (by norm_num)).trans ?_
            refine le_of_pow_le_pow_left₀ (n := 5) (by norm_num) (by norm_num) ?_
            rw [← rpow_mul_natCast (by norm_num), show (0.6 : ℝ) * ((5:ℕ):ℝ) = ((3:ℕ):ℝ) by norm_num, rpow_natCast]
            norm_num
          have e : q * (Ga / (a * q) - ξ - r * (1 - z) * η * χ) = Ga / a - ξ * q - r * η * ((1 - z) * (χ * q)) := by
            field_simp
          have h1 : 1.4 ≤ Ga / a := by
            rw [le_div_iff₀ a0]; linarith only [a625, P.Ga0]
          have h4 : (1 - z) * (χ * q) ≤ 2 / 3 * 0.66 := (mul_le_mul_of_nonneg_left hχq z1).trans hN
          have h3 := mul_le_mul (mul_le_mul_of_nonneg_right P.r1 η0) h4 (mul_nonneg z1 (mul_nonneg χ0 q0.le))
            (mul_nonneg (by norm_num : (0:ℝ) ≤ 1.038) η0)
          linarith only [e, h1, h2, h3, η1]
      exact nonneg_of_mul_nonneg_right G q0
    refine ⟨by linarith only [G0], ?_⟩
    rcases hφ with h | ⟨φ0, qq, hN, hf, hf0, q146⟩
    · rw [h]; norm_num; exact mul_nonneg P.M0 G0
    · refine r6_sq q0 φ0 ?_
      rw [div_le_iff₀ q0]
      have h1 := low N hN
      have h2 : 1.317 - ξ * q1' - 1.038 * η * N ≤ 1.317 - ξ * q - 1.038 * η * N := by
        linarith only [mul_le_mul_of_nonneg_left qq ξ0]
      have h3 : 0.7 * (1 - 0.35 * (0.4 + 0.73 * q1')) ≤ 0.7 * (1 - 0.35 * (0.4 + 0.73 * q)) := by linarith only [qq]
      have h4 : φ ≤ 0.7 * (1 - 0.35 * (0.4 + 0.73 * q))
          * (q * (Ga / (a * q) - ξ - r * (1 - z) * η * χ)) :=
        hf.trans (mul_le_mul h3 (h2.trans h1) hf0 (by linarith only [P.q1]))
      have h5 := mul_le_mul_of_nonneg_right h4 (sq_nonneg (d - S))
      have h6 := mul_le_mul_of_nonneg_right P.hM (mul_nonneg q0.le G0)
      linarith only [h5, h6]
  have U0 := r6_U0 (a := a) (d := d) (n := n) (ε := 2 / 3 - a) (x := x) (y := y) (s := s) (ξ := ξ) (q := q) (S := S)
    P.a0 P.a1 P.en rfl x0 y0 P.dn xy (by rw [P.en, eda, ez]; ring) P.xε P.Sε q0.le P.q1 s0 s1 qs ξh
  have F := fin θ θ0 θ1
  refine r6_asm (Bh := bi - 0.36 * x + p * y) (Ch := c * (1 + 2 * x - 2.21 * y)) (T := T) (χ := χ)
    (U := 1.14 * (1 + 2 * x) * (1 + (κ1 - 1) * θ) * q * (1 - w) ^ 2) (s := s) (S := S) (φ := φ)
    (L0 := 0.2407 + 1.055 * w)
    (RHS := (1 - θ) * (A0 * T0 * w + C0 * H0 * (0.2407 + 1.055 * w) * w + D0 * q + E0 * q * (1 - w) ^ 2)
      + θ * (A1 * T1 * w + C1 * H1 * (0.2407 + 1.055 * w) * w + D1 * q + E1 * q * (1 - w) ^ 2))
    (U0 := -0.255 + s / 3 - 0.633 * q * s - s ^ 2 * q / (4 * φ)
      + θ / 6 * (0.3 + 1.2 * ξ - (0.8 + 0.604 * q) * s - 0.067 * max 0 (s - ξ)))
    q0 P.M0 ξ0 T0' Tτ Tχ P.L1 hB hC C00 Ch0 L00 P.g0 P.τ0 Φ0 (P.tg _ κP) main R.1 ?_ F
  have h := R.2
  rw [ex6] at U0
  linarith only [U0, h]

end

lemma r6m_chq {q z : ℝ} (q0 : 0 < q) : q ^ (-z) * q ≤ q ^ (1 - z) := by
  rw [show (1:ℝ) - z = -z + 1 by ring, rpow_add_one q0.ne']

lemma r6m_N0 {q x : ℝ} (x0 : 0 ≤ x) (x1 : x ≤ 2 / 3) (q0 : 0 < q) (q1 : q ≤ 0.2) : x * q ^ x ≤ 0.229 := by
  have h5 : 1.609 ≤ log 5 := by
    have e : log 5 = 2 * log 2 + log (5 / 4) := by
      rw [show (5:ℝ) = 2 ^ 2 * (5 / 4) by norm_num, log_mul (by norm_num) (by norm_num), log_pow]; norm_num
    have l2 := log_two_gt_d9
    have l54 : (0.2231:ℝ) ≤ log (5 / 4) := by
      rw [le_log_iff_exp_le (by norm_num)]
      have h := exp_bound' (x := 0.2231) (by norm_num) (by norm_num) (n := 5) (by norm_num)
      refine h.trans ?_
      norm_num [Finset.sum_range_succ, Nat.factorial]
    linarith only [e, l2, l54]
  have h1 : q ^ x ≤ exp (-(1.609 * x)) := by
    rw [rpow_def_of_pos q0]; apply exp_le_exp.2
    have l : log q ≤ -log 5 := by
      rw [← log_inv]; exact log_le_log q0 (q1.trans (by norm_num))
    have := mul_le_mul_of_nonneg_right (show log q ≤ -1.609 by linarith only [l, h5]) x0
    linarith only [this]
  have h2 : 1.609 * x * exp (-(1.609 * x)) ≤ exp (-1) := by
    have h := add_one_le_exp (1.609 * x - 1)
    have h' := mul_le_mul_of_nonneg_right (show 1.609 * x ≤ exp (1.609 * x - 1) by linarith only [h]) (exp_pos (-(1.609 * x))).le
    rwa [← exp_add, show 1.609 * x - 1 + -(1.609 * x) = -1 by ring] at h'
  have h3 : exp (-1) ≤ 0.36788 := by
    have := exp_neg_one_lt_d9; linarith only [this]
  have h4 := mul_le_mul_of_nonneg_left h1 x0
  linarith only [h2, h3, h4]

lemma r6m_N1 {q x : ℝ} (x0 : 0 ≤ x) (x1 : x ≤ 2 / 3) (q0 : 0 < q) (q1 : q ≤ 0.32) : x * q ^ x ≤ 0.312 := by
  have h1 : q ^ x ≤ (0.32:ℝ) ^ x := rpow_le_rpow q0.le q1 x0
  obtain ⟨c, hc⟩ : ∃ c : ℝ, c = -log 0.32 := ⟨_, rfl⟩
  have c1 : c ≤ 3 / 2 := by
    have : exp (-(3 / 2)) ≤ 0.32 := by
      have h := sum_le_exp_of_nonneg (by norm_num : (0:ℝ) ≤ 3 / 2) 5
      rw [exp_neg]
      refine (inv_anti₀ (by norm_num [Finset.sum_range_succ, Nat.factorial]) h).trans ?_
      norm_num [Finset.sum_range_succ, Nat.factorial]
    have := (le_log_iff_exp_le (by norm_num)).2 this
    linarith only [this, hc]
  have e : ∀ t : ℝ, (0.32:ℝ) ^ t = exp (-(c * t)) := by
    intro t; rw [rpow_def_of_pos (by norm_num), hc]; congr 1; ring
  have m : x * exp (-(c * x)) ≤ 2 / 3 * exp (-(c * (2 / 3))) := by
    obtain ⟨y, hy⟩ : ∃ y, y = 2 / 3 - x := ⟨_, rfl⟩
    have y0 : 0 ≤ y := by linarith only [hy, x1]
    have k : x * exp (c * y) ≤ 2 / 3 := by
      have h2 : exp (c * y) ≤ exp (3 / 2 * y) := exp_le_exp.2 (mul_le_mul_of_nonneg_right c1 y0)
      have h3 := add_one_le_exp (-(3 / 2 * y))
      have h4 := mul_le_mul_of_nonneg_right h3 (exp_pos (3 / 2 * y)).le
      rw [← exp_add, neg_add_cancel, exp_zero] at h4
      have h5 := mul_le_mul_of_nonneg_left h2 x0
      have e2 : x = 2 / 3 * (-(3 / 2 * y) + 1) := by rw [hy]; ring
      have e3 : x * exp (3 / 2 * y) = 2 / 3 * ((-(3 / 2 * y) + 1) * exp (3 / 2 * y)) := by
        conv_lhs => arg 1; rw [e2]
        ring
      linarith only [h4, h5, e3]
    have h := mul_le_mul_of_nonneg_right k (exp_pos (-(c * (2 / 3)))).le
    rw [mul_assoc, ← exp_add, show c * y + -(c * (2 / 3)) = -(c * x) by rw [hy]; ring] at h
    exact h
  have v : (0.32:ℝ) ^ (2 / 3 : ℝ) ≤ 0.468 := by
    have h : ((0.32:ℝ) ^ (2 / 3 : ℝ)) ^ 3 = 0.32 ^ 2 := by
      rw [← rpow_natCast, ← rpow_mul (by norm_num), show (2 / 3 : ℝ) * (3 : ℕ) = (2 : ℕ) by norm_num, rpow_natCast]
    refine le_of_pow_le_pow_left₀ three_ne_zero (by norm_num) ?_
    rw [h]; norm_num
  rw [← e, ← e] at m
  have h4 := mul_le_mul_of_nonneg_left h1 x0
  linarith only [h4, m, v]

lemma r6m_c000 {a b d n z x y q w g τ M S Ga r : ℝ}
    (P : r6P a b d n z x y q w g τ M S Ga r (((1 - a) * (1 - a / 2) + 1.5 * a * w) / Gamma (2 - a))
      ((max q 0.2) ^ (-(1 / 2) : ℝ)) ((max q 0.2) ^ (-(1 / 3) : ℝ)) (r6F q) (q ^ (-z)))
    (lo : 0 ≤ q) (hi : q ≤ 0.2) :
    0 < Ga * M / (a * q) + 0.75 * n - (0.505 + 0.6 * max 0 (d - 1 / 3)) + 0.2 * (n - d) + 0.2 * (q * (((1 - a) * (1 - a / 2) + 1.5 * a * w) / Gamma (2 - a)) - M)
      - (0.75 + 0.2) * w
      + (r * (1 / a - a * (1 - z) ^ 2 - (1 - z) * (0.37 + 0 * a)) + r * (1 - z) * 0 * (g + q * (((1 - a) * (1 - a / 2) + 1.5 * a * w) / Gamma (2 - a)) - M)) * τ := by
  have q0 := P.q0
  have z1 : 0 ≤ 1 - z := by
    have h1 := P.ez
    have h2 : d / a ≤ 1 := by
      have a0 : (0:ℝ) < a := by linarith only [P.a0]
      rw [div_le_one a0]; have h3 := P.dn; rw [P.en] at h3; linarith only [h3, P.a0]
    linarith only [h1, h2]
  have z2 : 1 - z ≤ 2 / 3 := by
    have h1 : z = d / a := P.ez
    have a0 : (0:ℝ) < a := by linarith only [P.a0]
    have h2 : 1 / 3 ≤ d / a := by
      rw [le_div_iff₀ a0]; have h3 := P.ab; linarith only [h3, P.a1, P.a0, P.ed, P.dl]
    linarith only [h1, h2]
  have TH := r6_TH0 (q := q) q0 hi
  have eF : r6F q = max 1 (1.41 - 2.1 * q) := by unfold r6F; rw [if_pos hi]
  have em : max q 0.2 = 0.2 := max_eq_right hi
  have hN : (1 - z) * q ^ (1 - z) ≤ 0.229 := r6m_N0 z1 z2 q0 hi
  exact r6m_row (ξ := 0.2) (l := 0.37) (η := 0) (bi := 1.11) (c := 0) (p := 1.6) (lam := 0.7) (s := 0.9) (φ := 0.71) (N := 0.229) (q1' := 0.2) (κ1 := 1.18)
    (A0 := 0.763) (A1 := 0.721) (C0 := 0) (C1 := 0) (D0 := 0.378) (D1 := 0.477) (E0 := 0.441) (E1 := 0.784)
    P (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) r6_Bx0 r6_By0
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (Or.inr ⟨by linarith only [hi], rfl⟩)
    (fun θ s t0 t1 s0 s1 => by
      have h := mul_le_mul_of_nonneg_left (r6_A0 θ s t0 t1 s0 s1) (show (0:ℝ) ≤ 0.7 by norm_num)
      linarith only [h])
    (fun θ s _ _ _ _ => by simp)
    (fun θ t0 t1 => by
      nlinarith only [t0, t1, mul_nonneg t0 (sub_nonneg.2 t1), mul_nonneg (mul_nonneg t0 t0) (sub_nonneg.2 t1)])
    (fun θ t0 t1 => by
      nlinarith only [t0, t1, mul_nonneg t0 (sub_nonneg.2 t1), mul_nonneg (mul_nonneg t0 t0) (sub_nonneg.2 t1), mul_nonneg (mul_nonneg t0 t0) t0])
    (by rw [eF, em]; exact TH.1) (by rw [eF, em]; exact TH.2.1) (by rw [em]; exact TH.2.2.1) (by rw [em]; exact TH.2.2.2)
    (by norm_num) (by norm_num) (by linarith only [hi, q0]) (Or.inr ⟨by norm_num, hi, hN, by norm_num, by norm_num, by norm_num⟩)
    (r6m_chq q0)
    (fun θ t0 t1 => r6_fin000 (q := q) q0.le hi P.w0 P.w1 t0 t1)

lemma r6m_c001 {a b d n z x y q w g τ M S Ga r : ℝ}
    (P : r6P a b d n z x y q w g τ M S Ga r (((1 - a) * (1 - a / 2) + 1.5 * a * w) / Gamma (2 - a))
      ((max q 0.2) ^ (-(1 / 2) : ℝ)) ((max q 0.2) ^ (-(1 / 3) : ℝ)) (r6F q) (q ^ (-z)))
    (lo : 0 ≤ q) (hi : q ≤ 0.2) :
    0 < Ga * M / (a * q) + 0.75 * n - (0.505 + 0.6 * max 0 (d - 1 / 3)) + 0.2 * (n - d) + 0.2 * (q * (((1 - a) * (1 - a / 2) + 1.5 * a * w) / Gamma (2 - a)) - M)
      - (0.75 + 0.2) * w
      + (r * (1 / a - a * (1 - z) ^ 2 - (1 - z) * (0.37 + 0.9 * a)) + r * (1 - z) * 0.9 * (g + q * (((1 - a) * (1 - a / 2) + 1.5 * a * w) / Gamma (2 - a)) - M)) * τ := by
  have q0 := P.q0
  have z1 : 0 ≤ 1 - z := by
    have h1 := P.ez
    have h2 : d / a ≤ 1 := by
      have a0 : (0:ℝ) < a := by linarith only [P.a0]
      rw [div_le_one a0]; have h3 := P.dn; rw [P.en] at h3; linarith only [h3, P.a0]
    linarith only [h1, h2]
  have z2 : 1 - z ≤ 2 / 3 := by
    have h1 : z = d / a := P.ez
    have a0 : (0:ℝ) < a := by linarith only [P.a0]
    have h2 : 1 / 3 ≤ d / a := by
      rw [le_div_iff₀ a0]; have h3 := P.ab; linarith only [h3, P.a1, P.a0, P.ed, P.dl]
    linarith only [h1, h2]
  have TH := r6_TH0 (q := q) q0 hi
  have eF : r6F q = max 1 (1.41 - 2.1 * q) := by unfold r6F; rw [if_pos hi]
  have em : max q 0.2 = 0.2 := max_eq_right hi
  have hN : (1 - z) * q ^ (1 - z) ≤ 0.229 := r6m_N0 z1 z2 q0 hi
  exact r6m_row (ξ := 0.2) (l := 0.37) (η := 0.9) (bi := 0.82) (c := 0.435) (p := 2.2) (lam := 1) (s := 0.9) (φ := 0.59) (N := 0.229) (q1' := 0.2) (κ1 := 1.18)
    (A0 := 0.807) (A1 := 0.747) (C0 := 0.435) (C1 := 0.577) (D0 := 0) (D1 := 0) (E0 := 0.96) (E1 := 1.7)
    P (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) r6_Bx1 r6_By1
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (Or.inr ⟨by linarith only [hi], rfl⟩)
    (fun θ s t0 t1 s0 s1 => by
      have h := mul_le_mul_of_nonneg_left (r6_A1 θ s t0 t1 s0 s1) (show (0:ℝ) ≤ 1 by norm_num)
      linarith only [h])
    (fun θ s t0 t1 s0 s1 => by
      have h := r6_C1 θ s t0 t1 s0 s1
      linarith only [h])
    (fun θ t0 t1 => by
      nlinarith only [t0, t1, mul_nonneg t0 (sub_nonneg.2 t1), mul_nonneg (mul_nonneg t0 t0) (sub_nonneg.2 t1)])
    (fun θ t0 t1 => by
      nlinarith only [t0, t1, mul_nonneg t0 (sub_nonneg.2 t1), mul_nonneg (mul_nonneg t0 t0) (sub_nonneg.2 t1), mul_nonneg (mul_nonneg t0 t0) t0])
    (by rw [eF, em]; exact TH.1) (by rw [eF, em]; exact TH.2.1) (by rw [em]; exact TH.2.2.1) (by rw [em]; exact TH.2.2.2)
    (by norm_num) (by norm_num) (by linarith only [hi, q0]) (Or.inr ⟨by norm_num, hi, hN, by norm_num, by norm_num, by norm_num⟩)
    (r6m_chq q0)
    (fun θ t0 t1 => r6_fin001 (q := q) q0.le hi P.w0 P.w1 t0 t1)

lemma r6m_c002 {a b d n z x y q w g τ M S Ga r : ℝ}
    (P : r6P a b d n z x y q w g τ M S Ga r (((1 - a) * (1 - a / 2) + 1.5 * a * w) / Gamma (2 - a))
      ((max q 0.2) ^ (-(1 / 2) : ℝ)) ((max q 0.2) ^ (-(1 / 3) : ℝ)) (r6F q) (q ^ (-z)))
    (lo : 0 ≤ q) (hi : q ≤ 0.2) :
    0 < Ga * M / (a * q) + 0.75 * n - (0.505 + 0.6 * max 0 (d - 1 / 3)) + 0.2 * (n - d) + 0.2 * (q * (((1 - a) * (1 - a / 2) + 1.5 * a * w) / Gamma (2 - a)) - M)
      - (0.75 + 0.2) * w
      + (r * (1 / a - a * (1 - z) ^ 2 - (1 - z) * (0.025 + 1.66 * a)) + r * (1 - z) * 1.66 * (g + q * (((1 - a) * (1 - a / 2) + 1.5 * a * w) / Gamma (2 - a)) - M)) * τ := by
  have q0 := P.q0
  have z1 : 0 ≤ 1 - z := by
    have h1 := P.ez
    have h2 : d / a ≤ 1 := by
      have a0 : (0:ℝ) < a := by linarith only [P.a0]
      rw [div_le_one a0]; have h3 := P.dn; rw [P.en] at h3; linarith only [h3, P.a0]
    linarith only [h1, h2]
  have z2 : 1 - z ≤ 2 / 3 := by
    have h1 : z = d / a := P.ez
    have a0 : (0:ℝ) < a := by linarith only [P.a0]
    have h2 : 1 / 3 ≤ d / a := by
      rw [le_div_iff₀ a0]; have h3 := P.ab; linarith only [h3, P.a1, P.a0, P.ed, P.dl]
    linarith only [h1, h2]
  have TH := r6_TH0 (q := q) q0 hi
  have eF : r6F q = max 1 (1.41 - 2.1 * q) := by unfold r6F; rw [if_pos hi]
  have em : max q 0.2 = 0.2 := max_eq_right hi
  have hN : (1 - z) * q ^ (1 - z) ≤ 0.229 := r6m_N0 z1 z2 q0 hi
  exact r6m_row (ξ := 0.2) (l := 0.025) (η := 1.66) (bi := 0.74) (c := 0.8) (p := 2.55) (lam := 1) (s := 0.9) (φ := 0.49) (N := 0.229) (q1' := 0.2) (κ1 := 1.18)
    (A0 := 0.728) (A1 := 0.667) (C0 := 0.8) (C1 := 1.06) (D0 := 0) (D1 := 0) (E0 := 1.33) (E1 := 2.4)
    P (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) r6_Bx2 r6_By2
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (Or.inr ⟨by linarith only [hi], rfl⟩)
    (fun θ s t0 t1 s0 s1 => by
      have h := mul_le_mul_of_nonneg_left (r6_A2 θ s t0 t1 s0 s1) (show (0:ℝ) ≤ 1 by norm_num)
      linarith only [h])
    (fun θ s t0 t1 s0 s1 => by
      have h := r6_C2 θ s t0 t1 s0 s1
      linarith only [h])
    (fun θ t0 t1 => by
      nlinarith only [t0, t1, mul_nonneg t0 (sub_nonneg.2 t1), mul_nonneg (mul_nonneg t0 t0) (sub_nonneg.2 t1)])
    (fun θ t0 t1 => by
      nlinarith only [t0, t1, mul_nonneg t0 (sub_nonneg.2 t1), mul_nonneg (mul_nonneg t0 t0) (sub_nonneg.2 t1), mul_nonneg (mul_nonneg t0 t0) t0])
    (by rw [eF, em]; exact TH.1) (by rw [eF, em]; exact TH.2.1) (by rw [em]; exact TH.2.2.1) (by rw [em]; exact TH.2.2.2)
    (by norm_num) (by norm_num) (by linarith only [hi, q0]) (Or.inr ⟨by norm_num, hi, hN, by norm_num, by norm_num, by norm_num⟩)
    (r6m_chq q0)
    (fun θ t0 t1 => r6_fin002 (q := q) q0.le hi P.w0 P.w1 t0 t1)

lemma r6m_c010 {a b d n z x y q w g τ M S Ga r : ℝ}
    (P : r6P a b d n z x y q w g τ M S Ga r (((1 - a) * (1 - a / 2) + 1.5 * a * w) / Gamma (2 - a))
      ((max q 0.2) ^ (-(1 / 2) : ℝ)) ((max q 0.2) ^ (-(1 / 3) : ℝ)) (r6F q) (q ^ (-z)))
    (lo : 0 ≤ q) (hi : q ≤ 0.2) :
    0 < Ga * M / (a * q) + 0.75 * n - (0.505 + 0.6 * max 0 (d - 1 / 3)) + 0.97 * (n - d) + 0.97 * (q * (((1 - a) * (1 - a / 2) + 1.5 * a * w) / Gamma (2 - a)) - M)
      - (0.75 + 0.97) * w
      + (r * (1 / a - a * (1 - z) ^ 2 - (1 - z) * (0.37 + 0 * a)) + r * (1 - z) * 0 * (g + q * (((1 - a) * (1 - a / 2) + 1.5 * a * w) / Gamma (2 - a)) - M)) * τ := by
  have q0 := P.q0
  have z1 : 0 ≤ 1 - z := by
    have h1 := P.ez
    have h2 : d / a ≤ 1 := by
      have a0 : (0:ℝ) < a := by linarith only [P.a0]
      rw [div_le_one a0]; have h3 := P.dn; rw [P.en] at h3; linarith only [h3, P.a0]
    linarith only [h1, h2]
  have z2 : 1 - z ≤ 2 / 3 := by
    have h1 : z = d / a := P.ez
    have a0 : (0:ℝ) < a := by linarith only [P.a0]
    have h2 : 1 / 3 ≤ d / a := by
      rw [le_div_iff₀ a0]; have h3 := P.ab; linarith only [h3, P.a1, P.a0, P.ed, P.dl]
    linarith only [h1, h2]
  have TH := r6_TH0 (q := q) q0 hi
  have eF : r6F q = max 1 (1.41 - 2.1 * q) := by unfold r6F; rw [if_pos hi]
  have em : max q 0.2 = 0.2 := max_eq_right hi
  have hN : (1 - z) * q ^ (1 - z) ≤ 0.229 := r6m_N0 z1 z2 q0 hi
  exact r6m_row (ξ := 0.97) (l := 0.37) (η := 0) (bi := 1.11) (c := 0) (p := 1.6) (lam := 0.94) (s := 0.78) (φ := 0.63) (N := 0.229) (q1' := 0.2) (κ1 := 1.18)
    (A0 := 1.0246) (A1 := 0.9682) (C0 := 0) (C1 := 0) (D0 := 0.0756) (D1 := 0.0954) (E0 := 0.5922) (E1 := 1.0528)
    P (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) r6_Bx0 r6_By0
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (Or.inr ⟨by linarith only [hi], rfl⟩)
    (fun θ s t0 t1 s0 s1 => by
      have h := mul_le_mul_of_nonneg_left (r6_A0 θ s t0 t1 s0 s1) (show (0:ℝ) ≤ 0.94 by norm_num)
      linarith only [h])
    (fun θ s _ _ _ _ => by simp)
    (fun θ t0 t1 => by
      nlinarith only [t0, t1, mul_nonneg t0 (sub_nonneg.2 t1), mul_nonneg (mul_nonneg t0 t0) (sub_nonneg.2 t1)])
    (fun θ t0 t1 => by
      nlinarith only [t0, t1, mul_nonneg t0 (sub_nonneg.2 t1), mul_nonneg (mul_nonneg t0 t0) (sub_nonneg.2 t1), mul_nonneg (mul_nonneg t0 t0) t0])
    (by rw [eF, em]; exact TH.1) (by rw [eF, em]; exact TH.2.1) (by rw [em]; exact TH.2.2.1) (by rw [em]; exact TH.2.2.2)
    (by norm_num) (by norm_num) (by linarith only [hi, q0]) (Or.inr ⟨by norm_num, hi, hN, by norm_num, by norm_num, by norm_num⟩)
    (r6m_chq q0)
    (fun θ t0 t1 => r6_fin010 (q := q) q0.le hi P.w0 P.w1 t0 t1)

lemma r6m_c011 {a b d n z x y q w g τ M S Ga r : ℝ}
    (P : r6P a b d n z x y q w g τ M S Ga r (((1 - a) * (1 - a / 2) + 1.5 * a * w) / Gamma (2 - a))
      ((max q 0.2) ^ (-(1 / 2) : ℝ)) ((max q 0.2) ^ (-(1 / 3) : ℝ)) (r6F q) (q ^ (-z)))
    (lo : 0 ≤ q) (hi : q ≤ 0.2) :
    0 < Ga * M / (a * q) + 0.75 * n - (0.505 + 0.6 * max 0 (d - 1 / 3)) + 0.97 * (n - d) + 0.97 * (q * (((1 - a) * (1 - a / 2) + 1.5 * a * w) / Gamma (2 - a)) - M)
      - (0.75 + 0.97) * w
      + (r * (1 / a - a * (1 - z) ^ 2 - (1 - z) * (0.37 + 0.9 * a)) + r * (1 - z) * 0.9 * (g + q * (((1 - a) * (1 - a / 2) + 1.5 * a * w) / Gamma (2 - a)) - M)) * τ := by
  have q0 := P.q0
  have z1 : 0 ≤ 1 - z := by
    have h1 := P.ez
    have h2 : d / a ≤ 1 := by
      have a0 : (0:ℝ) < a := by linarith only [P.a0]
      rw [div_le_one a0]; have h3 := P.dn; rw [P.en] at h3; linarith only [h3, P.a0]
    linarith only [h1, h2]
  have z2 : 1 - z ≤ 2 / 3 := by
    have h1 : z = d / a := P.ez
    have a0 : (0:ℝ) < a := by linarith only [P.a0]
    have h2 : 1 / 3 ≤ d / a := by
      rw [le_div_iff₀ a0]; have h3 := P.ab; linarith only [h3, P.a1, P.a0, P.ed, P.dl]
    linarith only [h1, h2]
  have TH := r6_TH0 (q := q) q0 hi
  have eF : r6F q = max 1 (1.41 - 2.1 * q) := by unfold r6F; rw [if_pos hi]
  have em : max q 0.2 = 0.2 := max_eq_right hi
  have hN : (1 - z) * q ^ (1 - z) ≤ 0.229 := r6m_N0 z1 z2 q0 hi
  exact r6m_row (ξ := 0.97) (l := 0.37) (η := 0.9) (bi := 0.82) (c := 0.435) (p := 2.2) (lam := 1) (s := 0.78) (φ := 0.514) (N := 0.229) (q1' := 0.2) (κ1 := 1.18)
    (A0 := 0.807) (A1 := 0.747) (C0 := 0.435) (C1 := 0.577) (D0 := 0) (D1 := 0) (E0 := 0.96) (E1 := 1.7)
    P (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) r6_Bx1 r6_By1
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (Or.inr ⟨by linarith only [hi], rfl⟩)
    (fun θ s t0 t1 s0 s1 => by
      have h := mul_le_mul_of_nonneg_left (r6_A1 θ s t0 t1 s0 s1) (show (0:ℝ) ≤ 1 by norm_num)
      linarith only [h])
    (fun θ s t0 t1 s0 s1 => by
      have h := r6_C1 θ s t0 t1 s0 s1
      linarith only [h])
    (fun θ t0 t1 => by
      nlinarith only [t0, t1, mul_nonneg t0 (sub_nonneg.2 t1), mul_nonneg (mul_nonneg t0 t0) (sub_nonneg.2 t1)])
    (fun θ t0 t1 => by
      nlinarith only [t0, t1, mul_nonneg t0 (sub_nonneg.2 t1), mul_nonneg (mul_nonneg t0 t0) (sub_nonneg.2 t1), mul_nonneg (mul_nonneg t0 t0) t0])
    (by rw [eF, em]; exact TH.1) (by rw [eF, em]; exact TH.2.1) (by rw [em]; exact TH.2.2.1) (by rw [em]; exact TH.2.2.2)
    (by norm_num) (by norm_num) (by linarith only [hi, q0]) (Or.inr ⟨by norm_num, hi, hN, by norm_num, by norm_num, by norm_num⟩)
    (r6m_chq q0)
    (fun θ t0 t1 => r6_fin011 (q := q) q0.le hi P.w0 P.w1 t0 t1)

lemma r6m_c012 {a b d n z x y q w g τ M S Ga r : ℝ}
    (P : r6P a b d n z x y q w g τ M S Ga r (((1 - a) * (1 - a / 2) + 1.5 * a * w) / Gamma (2 - a))
      ((max q 0.2) ^ (-(1 / 2) : ℝ)) ((max q 0.2) ^ (-(1 / 3) : ℝ)) (r6F q) (q ^ (-z)))
    (lo : 0 ≤ q) (hi : q ≤ 0.2) :
    0 < Ga * M / (a * q) + 0.75 * n - (0.505 + 0.6 * max 0 (d - 1 / 3)) + 0.97 * (n - d) + 0.97 * (q * (((1 - a) * (1 - a / 2) + 1.5 * a * w) / Gamma (2 - a)) - M)
      - (0.75 + 0.97) * w
      + (r * (1 / a - a * (1 - z) ^ 2 - (1 - z) * (0.025 + 1.66 * a)) + r * (1 - z) * 1.66 * (g + q * (((1 - a) * (1 - a / 2) + 1.5 * a * w) / Gamma (2 - a)) - M)) * τ := by
  have q0 := P.q0
  have z1 : 0 ≤ 1 - z := by
    have h1 := P.ez
    have h2 : d / a ≤ 1 := by
      have a0 : (0:ℝ) < a := by linarith only [P.a0]
      rw [div_le_one a0]; have h3 := P.dn; rw [P.en] at h3; linarith only [h3, P.a0]
    linarith only [h1, h2]
  have z2 : 1 - z ≤ 2 / 3 := by
    have h1 : z = d / a := P.ez
    have a0 : (0:ℝ) < a := by linarith only [P.a0]
    have h2 : 1 / 3 ≤ d / a := by
      rw [le_div_iff₀ a0]; have h3 := P.ab; linarith only [h3, P.a1, P.a0, P.ed, P.dl]
    linarith only [h1, h2]
  have TH := r6_TH0 (q := q) q0 hi
  have eF : r6F q = max 1 (1.41 - 2.1 * q) := by unfold r6F; rw [if_pos hi]
  have em : max q 0.2 = 0.2 := max_eq_right hi
  have hN : (1 - z) * q ^ (1 - z) ≤ 0.229 := r6m_N0 z1 z2 q0 hi
  exact r6m_row (ξ := 0.97) (l := 0.025) (η := 1.66) (bi := 0.74) (c := 0.8) (p := 2.55) (lam := 1) (s := 0.78) (φ := 0.41) (N := 0.229) (q1' := 0.2) (κ1 := 1.18)
    (A0 := 0.728) (A1 := 0.667) (C0 := 0.8) (C1 := 1.06) (D0 := 0) (D1 := 0) (E0 := 1.33) (E1 := 2.4)
    P (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) r6_Bx2 r6_By2
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (Or.inr ⟨by linarith only [hi], rfl⟩)
    (fun θ s t0 t1 s0 s1 => by
      have h := mul_le_mul_of_nonneg_left (r6_A2 θ s t0 t1 s0 s1) (show (0:ℝ) ≤ 1 by norm_num)
      linarith only [h])
    (fun θ s t0 t1 s0 s1 => by
      have h := r6_C2 θ s t0 t1 s0 s1
      linarith only [h])
    (fun θ t0 t1 => by
      nlinarith only [t0, t1, mul_nonneg t0 (sub_nonneg.2 t1), mul_nonneg (mul_nonneg t0 t0) (sub_nonneg.2 t1)])
    (fun θ t0 t1 => by
      nlinarith only [t0, t1, mul_nonneg t0 (sub_nonneg.2 t1), mul_nonneg (mul_nonneg t0 t0) (sub_nonneg.2 t1), mul_nonneg (mul_nonneg t0 t0) t0])
    (by rw [eF, em]; exact TH.1) (by rw [eF, em]; exact TH.2.1) (by rw [em]; exact TH.2.2.1) (by rw [em]; exact TH.2.2.2)
    (by norm_num) (by norm_num) (by linarith only [hi, q0]) (Or.inr ⟨by norm_num, hi, hN, by norm_num, by norm_num, by norm_num⟩)
    (r6m_chq q0)
    (fun θ t0 t1 => r6_fin012 (q := q) q0.le hi P.w0 P.w1 t0 t1)

lemma r6m_c100 {a b d n z x y q w g τ M S Ga r : ℝ}
    (P : r6P a b d n z x y q w g τ M S Ga r (((1 - a) * (1 - a / 2) + 1.5 * a * w) / Gamma (2 - a))
      ((max q 0.2) ^ (-(1 / 2) : ℝ)) ((max q 0.2) ^ (-(1 / 3) : ℝ)) (r6F q) (q ^ (-z)))
    (lo : 0.2 ≤ q) (hi : q ≤ 0.32) :
    0 < Ga * M / (a * q) + 0.75 * n - (0.505 + 0.6 * max 0 (d - 1 / 3)) + 0.2 * (n - d) + 0.2 * (q * (((1 - a) * (1 - a / 2) + 1.5 * a * w) / Gamma (2 - a)) - M)
      - (0.75 + 0.2) * w
      + (r * (1 / a - a * (1 - z) ^ 2 - (1 - z) * (0.37 + 0 * a)) + r * (1 - z) * 0 * (g + q * (((1 - a) * (1 - a / 2) + 1.5 * a * w) / Gamma (2 - a)) - M)) * τ := by
  have q0 := P.q0
  have z1 : 0 ≤ 1 - z := by
    have h1 := P.ez
    have h2 : d / a ≤ 1 := by
      have a0 : (0:ℝ) < a := by linarith only [P.a0]
      rw [div_le_one a0]; have h3 := P.dn; rw [P.en] at h3; linarith only [h3, P.a0]
    linarith only [h1, h2]
  have z2 : 1 - z ≤ 2 / 3 := by
    have h1 : z = d / a := P.ez
    have a0 : (0:ℝ) < a := by linarith only [P.a0]
    have h2 : 1 / 3 ≤ d / a := by
      rw [le_div_iff₀ a0]; have h3 := P.ab; linarith only [h3, P.a1, P.a0, P.ed, P.dl]
    linarith only [h1, h2]
  have TH := r6_TH1 (q := q) lo hi
  have eF : r6F q = 1 := by
    unfold r6F; split_ifs with h
    · have : q = 0.2 := le_antisymm h (by linarith only [lo])
      rw [this]; norm_num
    · rfl
  have em : max q 0.2 = q := max_eq_left (by linarith only [lo])
  have hN : (1 - z) * q ^ (1 - z) ≤ 0.312 := r6m_N1 z1 z2 q0 hi
  exact r6m_row (ξ := 0.2) (l := 0.37) (η := 0) (bi := 1.11) (c := 0) (p := 1.6) (lam := 0.7) (s := 0.55) (φ := 0.67) (N := 0.312) (q1' := 0.32) (κ1 := 1.18)
    (A0 := 0.763) (A1 := 0.721) (C0 := 0) (C1 := 0) (D0 := 0.378) (D1 := 0.477) (E0 := 0.441) (E1 := 0.784)
    P (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) r6_Bx0 r6_By0
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (Or.inr ⟨by linarith only [hi], rfl⟩)
    (fun θ s t0 t1 s0 s1 => by
      have h := mul_le_mul_of_nonneg_left (r6_A0 θ s t0 t1 s0 s1) (show (0:ℝ) ≤ 0.7 by norm_num)
      linarith only [h])
    (fun θ s _ _ _ _ => by simp)
    (fun θ t0 t1 => by
      nlinarith only [t0, t1, mul_nonneg t0 (sub_nonneg.2 t1), mul_nonneg (mul_nonneg t0 t0) (sub_nonneg.2 t1)])
    (fun θ t0 t1 => by
      nlinarith only [t0, t1, mul_nonneg t0 (sub_nonneg.2 t1), mul_nonneg (mul_nonneg t0 t0) (sub_nonneg.2 t1), mul_nonneg (mul_nonneg t0 t0) t0])
    (by rw [eF, em, one_mul]; exact TH.1) (by rw [eF, em, one_mul]; exact TH.2.1) (by rw [em]; exact TH.2.2.1) (by rw [em]; exact TH.2.2.2)
    (by norm_num) (by norm_num) (by linarith only [hi, q0]) (Or.inr ⟨by norm_num, hi, hN, by norm_num, by norm_num, by norm_num⟩)
    (r6m_chq q0)
    (fun θ t0 t1 => r6_fin100 (q := q) lo hi P.w0 P.w1 t0 t1)

lemma r6m_c101 {a b d n z x y q w g τ M S Ga r : ℝ}
    (P : r6P a b d n z x y q w g τ M S Ga r (((1 - a) * (1 - a / 2) + 1.5 * a * w) / Gamma (2 - a))
      ((max q 0.2) ^ (-(1 / 2) : ℝ)) ((max q 0.2) ^ (-(1 / 3) : ℝ)) (r6F q) (q ^ (-z)))
    (lo : 0.2 ≤ q) (hi : q ≤ 0.32) :
    0 < Ga * M / (a * q) + 0.75 * n - (0.505 + 0.6 * max 0 (d - 1 / 3)) + 0.2 * (n - d) + 0.2 * (q * (((1 - a) * (1 - a / 2) + 1.5 * a * w) / Gamma (2 - a)) - M)
      - (0.75 + 0.2) * w
      + (r * (1 / a - a * (1 - z) ^ 2 - (1 - z) * (0.37 + 0.9 * a)) + r * (1 - z) * 0.9 * (g + q * (((1 - a) * (1 - a / 2) + 1.5 * a * w) / Gamma (2 - a)) - M)) * τ := by
  have q0 := P.q0
  have z1 : 0 ≤ 1 - z := by
    have h1 := P.ez
    have h2 : d / a ≤ 1 := by
      have a0 : (0:ℝ) < a := by linarith only [P.a0]
      rw [div_le_one a0]; have h3 := P.dn; rw [P.en] at h3; linarith only [h3, P.a0]
    linarith only [h1, h2]
  have z2 : 1 - z ≤ 2 / 3 := by
    have h1 : z = d / a := P.ez
    have a0 : (0:ℝ) < a := by linarith only [P.a0]
    have h2 : 1 / 3 ≤ d / a := by
      rw [le_div_iff₀ a0]; have h3 := P.ab; linarith only [h3, P.a1, P.a0, P.ed, P.dl]
    linarith only [h1, h2]
  have TH := r6_TH1 (q := q) lo hi
  have eF : r6F q = 1 := by
    unfold r6F; split_ifs with h
    · have : q = 0.2 := le_antisymm h (by linarith only [lo])
      rw [this]; norm_num
    · rfl
  have em : max q 0.2 = q := max_eq_left (by linarith only [lo])
  have hN : (1 - z) * q ^ (1 - z) ≤ 0.312 := r6m_N1 z1 z2 q0 hi
  exact r6m_row (ξ := 0.2) (l := 0.37) (η := 0.9) (bi := 0.82) (c := 0.435) (p := 2.2) (lam := 1) (s := 0.55) (φ := 0.52) (N := 0.312) (q1' := 0.32) (κ1 := 1.18)
    (A0 := 0.807) (A1 := 0.747) (C0 := 0.435) (C1 := 0.577) (D0 := 0) (D1 := 0) (E0 := 0.96) (E1 := 1.7)
    P (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) r6_Bx1 r6_By1
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (Or.inr ⟨by linarith only [hi], rfl⟩)
    (fun θ s t0 t1 s0 s1 => by
      have h := mul_le_mul_of_nonneg_left (r6_A1 θ s t0 t1 s0 s1) (show (0:ℝ) ≤ 1 by norm_num)
      linarith only [h])
    (fun θ s t0 t1 s0 s1 => by
      have h := r6_C1 θ s t0 t1 s0 s1
      linarith only [h])
    (fun θ t0 t1 => by
      nlinarith only [t0, t1, mul_nonneg t0 (sub_nonneg.2 t1), mul_nonneg (mul_nonneg t0 t0) (sub_nonneg.2 t1)])
    (fun θ t0 t1 => by
      nlinarith only [t0, t1, mul_nonneg t0 (sub_nonneg.2 t1), mul_nonneg (mul_nonneg t0 t0) (sub_nonneg.2 t1), mul_nonneg (mul_nonneg t0 t0) t0])
    (by rw [eF, em, one_mul]; exact TH.1) (by rw [eF, em, one_mul]; exact TH.2.1) (by rw [em]; exact TH.2.2.1) (by rw [em]; exact TH.2.2.2)
    (by norm_num) (by norm_num) (by linarith only [hi, q0]) (Or.inr ⟨by norm_num, hi, hN, by norm_num, by norm_num, by norm_num⟩)
    (r6m_chq q0)
    (fun θ t0 t1 => r6_fin101 (q := q) lo hi P.w0 P.w1 t0 t1)

lemma r6m_c102 {a b d n z x y q w g τ M S Ga r : ℝ}
    (P : r6P a b d n z x y q w g τ M S Ga r (((1 - a) * (1 - a / 2) + 1.5 * a * w) / Gamma (2 - a))
      ((max q 0.2) ^ (-(1 / 2) : ℝ)) ((max q 0.2) ^ (-(1 / 3) : ℝ)) (r6F q) (q ^ (-z)))
    (lo : 0.2 ≤ q) (hi : q ≤ 0.32) :
    0 < Ga * M / (a * q) + 0.75 * n - (0.505 + 0.6 * max 0 (d - 1 / 3)) + 0.2 * (n - d) + 0.2 * (q * (((1 - a) * (1 - a / 2) + 1.5 * a * w) / Gamma (2 - a)) - M)
      - (0.75 + 0.2) * w
      + (r * (1 / a - a * (1 - z) ^ 2 - (1 - z) * (0.025 + 1.66 * a)) + r * (1 - z) * 1.66 * (g + q * (((1 - a) * (1 - a / 2) + 1.5 * a * w) / Gamma (2 - a)) - M)) * τ := by
  have q0 := P.q0
  have z1 : 0 ≤ 1 - z := by
    have h1 := P.ez
    have h2 : d / a ≤ 1 := by
      have a0 : (0:ℝ) < a := by linarith only [P.a0]
      rw [div_le_one a0]; have h3 := P.dn; rw [P.en] at h3; linarith only [h3, P.a0]
    linarith only [h1, h2]
  have z2 : 1 - z ≤ 2 / 3 := by
    have h1 : z = d / a := P.ez
    have a0 : (0:ℝ) < a := by linarith only [P.a0]
    have h2 : 1 / 3 ≤ d / a := by
      rw [le_div_iff₀ a0]; have h3 := P.ab; linarith only [h3, P.a1, P.a0, P.ed, P.dl]
    linarith only [h1, h2]
  have TH := r6_TH1 (q := q) lo hi
  have eF : r6F q = 1 := by
    unfold r6F; split_ifs with h
    · have : q = 0.2 := le_antisymm h (by linarith only [lo])
      rw [this]; norm_num
    · rfl
  have em : max q 0.2 = q := max_eq_left (by linarith only [lo])
  have hN : (1 - z) * q ^ (1 - z) ≤ 0.312 := r6m_N1 z1 z2 q0 hi
  exact r6m_row (ξ := 0.2) (l := 0.025) (η := 1.66) (bi := 0.74) (c := 0.8) (p := 2.55) (lam := 1) (s := 0.55) (φ := 0.38) (N := 0.312) (q1' := 0.32) (κ1 := 1.18)
    (A0 := 0.728) (A1 := 0.667) (C0 := 0.8) (C1 := 1.06) (D0 := 0) (D1 := 0) (E0 := 1.33) (E1 := 2.4)
    P (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) r6_Bx2 r6_By2
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (Or.inr ⟨by linarith only [hi], rfl⟩)
    (fun θ s t0 t1 s0 s1 => by
      have h := mul_le_mul_of_nonneg_left (r6_A2 θ s t0 t1 s0 s1) (show (0:ℝ) ≤ 1 by norm_num)
      linarith only [h])
    (fun θ s t0 t1 s0 s1 => by
      have h := r6_C2 θ s t0 t1 s0 s1
      linarith only [h])
    (fun θ t0 t1 => by
      nlinarith only [t0, t1, mul_nonneg t0 (sub_nonneg.2 t1), mul_nonneg (mul_nonneg t0 t0) (sub_nonneg.2 t1)])
    (fun θ t0 t1 => by
      nlinarith only [t0, t1, mul_nonneg t0 (sub_nonneg.2 t1), mul_nonneg (mul_nonneg t0 t0) (sub_nonneg.2 t1), mul_nonneg (mul_nonneg t0 t0) t0])
    (by rw [eF, em, one_mul]; exact TH.1) (by rw [eF, em, one_mul]; exact TH.2.1) (by rw [em]; exact TH.2.2.1) (by rw [em]; exact TH.2.2.2)
    (by norm_num) (by norm_num) (by linarith only [hi, q0]) (Or.inr ⟨by norm_num, hi, hN, by norm_num, by norm_num, by norm_num⟩)
    (r6m_chq q0)
    (fun θ t0 t1 => r6_fin102 (q := q) lo hi P.w0 P.w1 t0 t1)

lemma r6m_c110 {a b d n z x y q w g τ M S Ga r : ℝ}
    (P : r6P a b d n z x y q w g τ M S Ga r (((1 - a) * (1 - a / 2) + 1.5 * a * w) / Gamma (2 - a))
      ((max q 0.2) ^ (-(1 / 2) : ℝ)) ((max q 0.2) ^ (-(1 / 3) : ℝ)) (r6F q) (q ^ (-z)))
    (lo : 0.2 ≤ q) (hi : q ≤ 0.32) :
    0 < Ga * M / (a * q) + 0.75 * n - (0.505 + 0.6 * max 0 (d - 1 / 3)) + 0.97 * (n - d) + 0.97 * (q * (((1 - a) * (1 - a / 2) + 1.5 * a * w) / Gamma (2 - a)) - M)
      - (0.75 + 0.97) * w
      + (r * (1 / a - a * (1 - z) ^ 2 - (1 - z) * (0.37 + 0 * a)) + r * (1 - z) * 0 * (g + q * (((1 - a) * (1 - a / 2) + 1.5 * a * w) / Gamma (2 - a)) - M)) * τ := by
  have q0 := P.q0
  have z1 : 0 ≤ 1 - z := by
    have h1 := P.ez
    have h2 : d / a ≤ 1 := by
      have a0 : (0:ℝ) < a := by linarith only [P.a0]
      rw [div_le_one a0]; have h3 := P.dn; rw [P.en] at h3; linarith only [h3, P.a0]
    linarith only [h1, h2]
  have z2 : 1 - z ≤ 2 / 3 := by
    have h1 : z = d / a := P.ez
    have a0 : (0:ℝ) < a := by linarith only [P.a0]
    have h2 : 1 / 3 ≤ d / a := by
      rw [le_div_iff₀ a0]; have h3 := P.ab; linarith only [h3, P.a1, P.a0, P.ed, P.dl]
    linarith only [h1, h2]
  have TH := r6_TH1 (q := q) lo hi
  have eF : r6F q = 1 := by
    unfold r6F; split_ifs with h
    · have : q = 0.2 := le_antisymm h (by linarith only [lo])
      rw [this]; norm_num
    · rfl
  have em : max q 0.2 = q := max_eq_left (by linarith only [lo])
  have hN : (1 - z) * q ^ (1 - z) ≤ 0.312 := r6m_N1 z1 z2 q0 hi
  exact r6m_row (ξ := 0.97) (l := 0.37) (η := 0) (bi := 1.11) (c := 0) (p := 1.6) (lam := 0.94) (s := 0.5) (φ := 0.54) (N := 0.312) (q1' := 0.32) (κ1 := 1.18)
    (A0 := 1.0246) (A1 := 0.9682) (C0 := 0) (C1 := 0) (D0 := 0.0756) (D1 := 0.0954) (E0 := 0.5922) (E1 := 1.0528)
    P (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) r6_Bx0 r6_By0
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (Or.inr ⟨by linarith only [hi], rfl⟩)
    (fun θ s t0 t1 s0 s1 => by
      have h := mul_le_mul_of_nonneg_left (r6_A0 θ s t0 t1 s0 s1) (show (0:ℝ) ≤ 0.94 by norm_num)
      linarith only [h])
    (fun θ s _ _ _ _ => by simp)
    (fun θ t0 t1 => by
      nlinarith only [t0, t1, mul_nonneg t0 (sub_nonneg.2 t1), mul_nonneg (mul_nonneg t0 t0) (sub_nonneg.2 t1)])
    (fun θ t0 t1 => by
      nlinarith only [t0, t1, mul_nonneg t0 (sub_nonneg.2 t1), mul_nonneg (mul_nonneg t0 t0) (sub_nonneg.2 t1), mul_nonneg (mul_nonneg t0 t0) t0])
    (by rw [eF, em, one_mul]; exact TH.1) (by rw [eF, em, one_mul]; exact TH.2.1) (by rw [em]; exact TH.2.2.1) (by rw [em]; exact TH.2.2.2)
    (by norm_num) (by norm_num) (by linarith only [hi, q0]) (Or.inr ⟨by norm_num, hi, hN, by norm_num, by norm_num, by norm_num⟩)
    (r6m_chq q0)
    (fun θ t0 t1 => r6_fin110 (q := q) lo hi P.w0 P.w1 t0 t1)

lemma r6m_c111 {a b d n z x y q w g τ M S Ga r : ℝ}
    (P : r6P a b d n z x y q w g τ M S Ga r (((1 - a) * (1 - a / 2) + 1.5 * a * w) / Gamma (2 - a))
      ((max q 0.2) ^ (-(1 / 2) : ℝ)) ((max q 0.2) ^ (-(1 / 3) : ℝ)) (r6F q) (q ^ (-z)))
    (lo : 0.2 ≤ q) (hi : q ≤ 0.32) :
    0 < Ga * M / (a * q) + 0.75 * n - (0.505 + 0.6 * max 0 (d - 1 / 3)) + 0.97 * (n - d) + 0.97 * (q * (((1 - a) * (1 - a / 2) + 1.5 * a * w) / Gamma (2 - a)) - M)
      - (0.75 + 0.97) * w
      + (r * (1 / a - a * (1 - z) ^ 2 - (1 - z) * (0.37 + 0.9 * a)) + r * (1 - z) * 0.9 * (g + q * (((1 - a) * (1 - a / 2) + 1.5 * a * w) / Gamma (2 - a)) - M)) * τ := by
  have q0 := P.q0
  have z1 : 0 ≤ 1 - z := by
    have h1 := P.ez
    have h2 : d / a ≤ 1 := by
      have a0 : (0:ℝ) < a := by linarith only [P.a0]
      rw [div_le_one a0]; have h3 := P.dn; rw [P.en] at h3; linarith only [h3, P.a0]
    linarith only [h1, h2]
  have z2 : 1 - z ≤ 2 / 3 := by
    have h1 : z = d / a := P.ez
    have a0 : (0:ℝ) < a := by linarith only [P.a0]
    have h2 : 1 / 3 ≤ d / a := by
      rw [le_div_iff₀ a0]; have h3 := P.ab; linarith only [h3, P.a1, P.a0, P.ed, P.dl]
    linarith only [h1, h2]
  have TH := r6_TH1 (q := q) lo hi
  have eF : r6F q = 1 := by
    unfold r6F; split_ifs with h
    · have : q = 0.2 := le_antisymm h (by linarith only [lo])
      rw [this]; norm_num
    · rfl
  have em : max q 0.2 = q := max_eq_left (by linarith only [lo])
  have hN : (1 - z) * q ^ (1 - z) ≤ 0.312 := r6m_N1 z1 z2 q0 hi
  exact r6m_row (ξ := 0.97) (l := 0.37) (η := 0.9) (bi := 0.82) (c := 0.435) (p := 2.2) (lam := 1) (s := 0.24) (φ := 0.38) (N := 0.312) (q1' := 0.32) (κ1 := 1.18)
    (A0 := 0.807) (A1 := 0.747) (C0 := 0.435) (C1 := 0.577) (D0 := 0) (D1 := 0) (E0 := 0.96) (E1 := 1.7)
    P (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) r6_Bx1 r6_By1
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (Or.inr ⟨by linarith only [hi], rfl⟩)
    (fun θ s t0 t1 s0 s1 => by
      have h := mul_le_mul_of_nonneg_left (r6_A1 θ s t0 t1 s0 s1) (show (0:ℝ) ≤ 1 by norm_num)
      linarith only [h])
    (fun θ s t0 t1 s0 s1 => by
      have h := r6_C1 θ s t0 t1 s0 s1
      linarith only [h])
    (fun θ t0 t1 => by
      nlinarith only [t0, t1, mul_nonneg t0 (sub_nonneg.2 t1), mul_nonneg (mul_nonneg t0 t0) (sub_nonneg.2 t1)])
    (fun θ t0 t1 => by
      nlinarith only [t0, t1, mul_nonneg t0 (sub_nonneg.2 t1), mul_nonneg (mul_nonneg t0 t0) (sub_nonneg.2 t1), mul_nonneg (mul_nonneg t0 t0) t0])
    (by rw [eF, em, one_mul]; exact TH.1) (by rw [eF, em, one_mul]; exact TH.2.1) (by rw [em]; exact TH.2.2.1) (by rw [em]; exact TH.2.2.2)
    (by norm_num) (by norm_num) (by linarith only [hi, q0]) (Or.inr ⟨by norm_num, hi, hN, by norm_num, by norm_num, by norm_num⟩)
    (r6m_chq q0)
    (fun θ t0 t1 => r6_fin111 (q := q) lo hi P.w0 P.w1 t0 t1)

lemma r6m_c112 {a b d n z x y q w g τ M S Ga r : ℝ}
    (P : r6P a b d n z x y q w g τ M S Ga r (((1 - a) * (1 - a / 2) + 1.5 * a * w) / Gamma (2 - a))
      ((max q 0.2) ^ (-(1 / 2) : ℝ)) ((max q 0.2) ^ (-(1 / 3) : ℝ)) (r6F q) (q ^ (-z)))
    (lo : 0.2 ≤ q) (hi : q ≤ 0.32) :
    0 < Ga * M / (a * q) + 0.75 * n - (0.505 + 0.6 * max 0 (d - 1 / 3)) + 0.97 * (n - d) + 0.97 * (q * (((1 - a) * (1 - a / 2) + 1.5 * a * w) / Gamma (2 - a)) - M)
      - (0.75 + 0.97) * w
      + (r * (1 / a - a * (1 - z) ^ 2 - (1 - z) * (0.025 + 1.66 * a)) + r * (1 - z) * 1.66 * (g + q * (((1 - a) * (1 - a / 2) + 1.5 * a * w) / Gamma (2 - a)) - M)) * τ := by
  have q0 := P.q0
  have z1 : 0 ≤ 1 - z := by
    have h1 := P.ez
    have h2 : d / a ≤ 1 := by
      have a0 : (0:ℝ) < a := by linarith only [P.a0]
      rw [div_le_one a0]; have h3 := P.dn; rw [P.en] at h3; linarith only [h3, P.a0]
    linarith only [h1, h2]
  have z2 : 1 - z ≤ 2 / 3 := by
    have h1 : z = d / a := P.ez
    have a0 : (0:ℝ) < a := by linarith only [P.a0]
    have h2 : 1 / 3 ≤ d / a := by
      rw [le_div_iff₀ a0]; have h3 := P.ab; linarith only [h3, P.a1, P.a0, P.ed, P.dl]
    linarith only [h1, h2]
  have TH := r6_TH1 (q := q) lo hi
  have eF : r6F q = 1 := by
    unfold r6F; split_ifs with h
    · have : q = 0.2 := le_antisymm h (by linarith only [lo])
      rw [this]; norm_num
    · rfl
  have em : max q 0.2 = q := max_eq_left (by linarith only [lo])
  have hN : (1 - z) * q ^ (1 - z) ≤ 0.312 := r6m_N1 z1 z2 q0 hi
  exact r6m_row (ξ := 0.97) (l := 0.025) (η := 1.66) (bi := 0.74) (c := 0.8) (p := 2.55) (lam := 1) (s := 0.1) (φ := 0.25) (N := 0.312) (q1' := 0.32) (κ1 := 1.18)
    (A0 := 0.728) (A1 := 0.667) (C0 := 0.8) (C1 := 1.06) (D0 := 0) (D1 := 0) (E0 := 1.33) (E1 := 2.4)
    P (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) r6_Bx2 r6_By2
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (Or.inr ⟨by linarith only [hi], rfl⟩)
    (fun θ s t0 t1 s0 s1 => by
      have h := mul_le_mul_of_nonneg_left (r6_A2 θ s t0 t1 s0 s1) (show (0:ℝ) ≤ 1 by norm_num)
      linarith only [h])
    (fun θ s t0 t1 s0 s1 => by
      have h := r6_C2 θ s t0 t1 s0 s1
      linarith only [h])
    (fun θ t0 t1 => by
      nlinarith only [t0, t1, mul_nonneg t0 (sub_nonneg.2 t1), mul_nonneg (mul_nonneg t0 t0) (sub_nonneg.2 t1)])
    (fun θ t0 t1 => by
      nlinarith only [t0, t1, mul_nonneg t0 (sub_nonneg.2 t1), mul_nonneg (mul_nonneg t0 t0) (sub_nonneg.2 t1), mul_nonneg (mul_nonneg t0 t0) t0])
    (by rw [eF, em, one_mul]; exact TH.1) (by rw [eF, em, one_mul]; exact TH.2.1) (by rw [em]; exact TH.2.2.1) (by rw [em]; exact TH.2.2.2)
    (by norm_num) (by norm_num) (by linarith only [hi, q0]) (Or.inr ⟨by norm_num, hi, hN, by norm_num, by norm_num, by norm_num⟩)
    (r6m_chq q0)
    (fun θ t0 t1 => r6_fin112 (q := q) lo hi P.w0 P.w1 t0 t1)

lemma r6m_c200 {a b d n z x y q w g τ M S Ga r : ℝ}
    (P : r6P a b d n z x y q w g τ M S Ga r (((1 - a) * (1 - a / 2) + 1.5 * a * w) / Gamma (2 - a))
      ((max q 0.2) ^ (-(1 / 2) : ℝ)) ((max q 0.2) ^ (-(1 / 3) : ℝ)) (r6F q) (q ^ (-z)))
    (lo : 0.32 ≤ q) (hi : q ≤ 0.46) :
    0 < Ga * M / (a * q) + 0.75 * n - (0.505 + 0.6 * max 0 (d - 1 / 3)) + 0.2 * (n - d) + 0.2 * (q * (((1 - a) * (1 - a / 2) + 1.5 * a * w) / Gamma (2 - a)) - M)
      - (0.75 + 0.2) * w
      + (r * (1 / a - a * (1 - z) ^ 2 - (1 - z) * (0.37 + 0 * a)) + r * (1 - z) * 0 * (g + q * (((1 - a) * (1 - a / 2) + 1.5 * a * w) / Gamma (2 - a)) - M)) * τ := by
  have q0 := P.q0
  have z1 : 0 ≤ 1 - z := by
    have h1 := P.ez
    have h2 : d / a ≤ 1 := by
      have a0 : (0:ℝ) < a := by linarith only [P.a0]
      rw [div_le_one a0]; have h3 := P.dn; rw [P.en] at h3; linarith only [h3, P.a0]
    linarith only [h1, h2]
  have z2 : 1 - z ≤ 2 / 3 := by
    have h1 : z = d / a := P.ez
    have a0 : (0:ℝ) < a := by linarith only [P.a0]
    have h2 : 1 / 3 ≤ d / a := by
      rw [le_div_iff₀ a0]; have h3 := P.ab; linarith only [h3, P.a1, P.a0, P.ed, P.dl]
    linarith only [h1, h2]
  have TH := r6_TH2 (q := q) lo hi
  have eF : r6F q = 1 := by
    unfold r6F; split_ifs with h
    · have : q = 0.2 := le_antisymm h (by linarith only [lo])
      rw [this]; norm_num
    · rfl
  have em : max q 0.2 = q := max_eq_left (by linarith only [lo])
  exact r6m_row (ξ := 0.2) (l := 0.37) (η := 0) (bi := 1.11) (c := 0) (p := 1.6) (lam := 0.64) (s := 0) (φ := 1) (N := 0.312) (q1' := 0.46) (κ1 := 1)
    (A0 := 0.6976) (A1 := 0.6592) (C0 := 0) (C1 := 0) (D0 := 0.4536) (D1 := 0.5724) (E0 := 0.4032) (E1 := 0.65152)
    P (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) r6_Bx0 r6_By0
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (Or.inl rfl)
    (fun θ s t0 t1 s0 s1 => by
      have h := mul_le_mul_of_nonneg_left (r6_A0 θ s t0 t1 s0 s1) (show (0:ℝ) ≤ 0.64 by norm_num)
      linarith only [h])
    (fun θ s _ _ _ _ => by simp)
    (fun θ t0 t1 => by
      nlinarith only [t0, t1, mul_nonneg t0 (sub_nonneg.2 t1), mul_nonneg (mul_nonneg t0 t0) (sub_nonneg.2 t1)])
    (fun θ t0 t1 => by
      nlinarith only [t0, t1, mul_nonneg t0 (sub_nonneg.2 t1), mul_nonneg (mul_nonneg t0 t0) (sub_nonneg.2 t1), mul_nonneg (mul_nonneg t0 t0) t0])
    (by rw [eF, em, one_mul]; exact TH.1) (by rw [eF, em, one_mul]; exact TH.2.1) (by rw [em]; exact TH.2.2.1) (by rw [em]; exact TH.2.2.2)
    (by norm_num) (by norm_num) (by linarith only [hi, q0]) (Or.inl rfl)
    (r6m_chq q0)
    (fun θ t0 t1 => r6_fin200 (q := q) lo hi P.w0 P.w1 t0 t1)

lemma r6m_c201 {a b d n z x y q w g τ M S Ga r : ℝ}
    (P : r6P a b d n z x y q w g τ M S Ga r (((1 - a) * (1 - a / 2) + 1.5 * a * w) / Gamma (2 - a))
      ((max q 0.2) ^ (-(1 / 2) : ℝ)) ((max q 0.2) ^ (-(1 / 3) : ℝ)) (r6F q) (q ^ (-z)))
    (lo : 0.32 ≤ q) (hi : q ≤ 0.46) :
    0 < Ga * M / (a * q) + 0.75 * n - (0.505 + 0.6 * max 0 (d - 1 / 3)) + 0.2 * (n - d) + 0.2 * (q * (((1 - a) * (1 - a / 2) + 1.5 * a * w) / Gamma (2 - a)) - M)
      - (0.75 + 0.2) * w
      + (r * (1 / a - a * (1 - z) ^ 2 - (1 - z) * (0.37 + 0.9 * a)) + r * (1 - z) * 0.9 * (g + q * (((1 - a) * (1 - a / 2) + 1.5 * a * w) / Gamma (2 - a)) - M)) * τ := by
  have q0 := P.q0
  have z1 : 0 ≤ 1 - z := by
    have h1 := P.ez
    have h2 : d / a ≤ 1 := by
      have a0 : (0:ℝ) < a := by linarith only [P.a0]
      rw [div_le_one a0]; have h3 := P.dn; rw [P.en] at h3; linarith only [h3, P.a0]
    linarith only [h1, h2]
  have z2 : 1 - z ≤ 2 / 3 := by
    have h1 : z = d / a := P.ez
    have a0 : (0:ℝ) < a := by linarith only [P.a0]
    have h2 : 1 / 3 ≤ d / a := by
      rw [le_div_iff₀ a0]; have h3 := P.ab; linarith only [h3, P.a1, P.a0, P.ed, P.dl]
    linarith only [h1, h2]
  have TH := r6_TH2 (q := q) lo hi
  have eF : r6F q = 1 := by
    unfold r6F; split_ifs with h
    · have : q = 0.2 := le_antisymm h (by linarith only [lo])
      rw [this]; norm_num
    · rfl
  have em : max q 0.2 = q := max_eq_left (by linarith only [lo])
  exact r6m_row (ξ := 0.2) (l := 0.37) (η := 0.9) (bi := 0.82) (c := 0.435) (p := 2.2) (lam := 1) (s := 0) (φ := 1) (N := 0.312) (q1' := 0.46) (κ1 := 1)
    (A0 := 0.807) (A1 := 0.747) (C0 := 0.435) (C1 := 0.577) (D0 := 0) (D1 := 0) (E0 := 0.96) (E1 := 1.56)
    P (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) r6_Bx1 r6_By1
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (Or.inl rfl)
    (fun θ s t0 t1 s0 s1 => by
      have h := mul_le_mul_of_nonneg_left (r6_A1 θ s t0 t1 s0 s1) (show (0:ℝ) ≤ 1 by norm_num)
      linarith only [h])
    (fun θ s t0 t1 s0 s1 => by
      have h := r6_C1 θ s t0 t1 s0 s1
      linarith only [h])
    (fun θ t0 t1 => by
      nlinarith only [t0, t1, mul_nonneg t0 (sub_nonneg.2 t1), mul_nonneg (mul_nonneg t0 t0) (sub_nonneg.2 t1)])
    (fun θ t0 t1 => by
      nlinarith only [t0, t1, mul_nonneg t0 (sub_nonneg.2 t1), mul_nonneg (mul_nonneg t0 t0) (sub_nonneg.2 t1), mul_nonneg (mul_nonneg t0 t0) t0])
    (by rw [eF, em, one_mul]; exact TH.1) (by rw [eF, em, one_mul]; exact TH.2.1) (by rw [em]; exact TH.2.2.1) (by rw [em]; exact TH.2.2.2)
    (by norm_num) (by norm_num) (by linarith only [hi, q0]) (Or.inl rfl)
    (r6m_chq q0)
    (fun θ t0 t1 => r6_fin201 (q := q) lo hi P.w0 P.w1 t0 t1)

lemma r6m_c202 {a b d n z x y q w g τ M S Ga r : ℝ}
    (P : r6P a b d n z x y q w g τ M S Ga r (((1 - a) * (1 - a / 2) + 1.5 * a * w) / Gamma (2 - a))
      ((max q 0.2) ^ (-(1 / 2) : ℝ)) ((max q 0.2) ^ (-(1 / 3) : ℝ)) (r6F q) (q ^ (-z)))
    (lo : 0.32 ≤ q) (hi : q ≤ 0.46) :
    0 < Ga * M / (a * q) + 0.75 * n - (0.505 + 0.6 * max 0 (d - 1 / 3)) + 0.2 * (n - d) + 0.2 * (q * (((1 - a) * (1 - a / 2) + 1.5 * a * w) / Gamma (2 - a)) - M)
      - (0.75 + 0.2) * w
      + (r * (1 / a - a * (1 - z) ^ 2 - (1 - z) * (0.025 + 1.66 * a)) + r * (1 - z) * 1.66 * (g + q * (((1 - a) * (1 - a / 2) + 1.5 * a * w) / Gamma (2 - a)) - M)) * τ := by
  have q0 := P.q0
  have z1 : 0 ≤ 1 - z := by
    have h1 := P.ez
    have h2 : d / a ≤ 1 := by
      have a0 : (0:ℝ) < a := by linarith only [P.a0]
      rw [div_le_one a0]; have h3 := P.dn; rw [P.en] at h3; linarith only [h3, P.a0]
    linarith only [h1, h2]
  have z2 : 1 - z ≤ 2 / 3 := by
    have h1 : z = d / a := P.ez
    have a0 : (0:ℝ) < a := by linarith only [P.a0]
    have h2 : 1 / 3 ≤ d / a := by
      rw [le_div_iff₀ a0]; have h3 := P.ab; linarith only [h3, P.a1, P.a0, P.ed, P.dl]
    linarith only [h1, h2]
  have TH := r6_TH2 (q := q) lo hi
  have eF : r6F q = 1 := by
    unfold r6F; split_ifs with h
    · have : q = 0.2 := le_antisymm h (by linarith only [lo])
      rw [this]; norm_num
    · rfl
  have em : max q 0.2 = q := max_eq_left (by linarith only [lo])
  exact r6m_row (ξ := 0.2) (l := 0.025) (η := 1.66) (bi := 0.74) (c := 0.8) (p := 2.55) (lam := 1) (s := 0) (φ := 1) (N := 0.312) (q1' := 0.46) (κ1 := 1)
    (A0 := 0.728) (A1 := 0.667) (C0 := 0.8) (C1 := 1.06) (D0 := 0) (D1 := 0) (E0 := 1.33) (E1 := 2.18)
    P (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) r6_Bx2 r6_By2
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (Or.inl rfl)
    (fun θ s t0 t1 s0 s1 => by
      have h := mul_le_mul_of_nonneg_left (r6_A2 θ s t0 t1 s0 s1) (show (0:ℝ) ≤ 1 by norm_num)
      linarith only [h])
    (fun θ s t0 t1 s0 s1 => by
      have h := r6_C2 θ s t0 t1 s0 s1
      linarith only [h])
    (fun θ t0 t1 => by
      nlinarith only [t0, t1, mul_nonneg t0 (sub_nonneg.2 t1), mul_nonneg (mul_nonneg t0 t0) (sub_nonneg.2 t1)])
    (fun θ t0 t1 => by
      nlinarith only [t0, t1, mul_nonneg t0 (sub_nonneg.2 t1), mul_nonneg (mul_nonneg t0 t0) (sub_nonneg.2 t1), mul_nonneg (mul_nonneg t0 t0) t0])
    (by rw [eF, em, one_mul]; exact TH.1) (by rw [eF, em, one_mul]; exact TH.2.1) (by rw [em]; exact TH.2.2.1) (by rw [em]; exact TH.2.2.2)
    (by norm_num) (by norm_num) (by linarith only [hi, q0]) (Or.inl rfl)
    (r6m_chq q0)
    (fun θ t0 t1 => r6_fin202 (q := q) lo hi P.w0 P.w1 t0 t1)

lemma r6m_c210 {a b d n z x y q w g τ M S Ga r : ℝ}
    (P : r6P a b d n z x y q w g τ M S Ga r (((1 - a) * (1 - a / 2) + 1.5 * a * w) / Gamma (2 - a))
      ((max q 0.2) ^ (-(1 / 2) : ℝ)) ((max q 0.2) ^ (-(1 / 3) : ℝ)) (r6F q) (q ^ (-z)))
    (lo : 0.32 ≤ q) (hi : q ≤ 0.46) :
    0 < Ga * M / (a * q) + 0.75 * n - (0.505 + 0.6 * max 0 (d - 1 / 3)) + 0.97 * (n - d) + 0.97 * (q * (((1 - a) * (1 - a / 2) + 1.5 * a * w) / Gamma (2 - a)) - M)
      - (0.75 + 0.97) * w
      + (r * (1 / a - a * (1 - z) ^ 2 - (1 - z) * (0.37 + 0 * a)) + r * (1 - z) * 0 * (g + q * (((1 - a) * (1 - a / 2) + 1.5 * a * w) / Gamma (2 - a)) - M)) * τ := by
  have q0 := P.q0
  have z1 : 0 ≤ 1 - z := by
    have h1 := P.ez
    have h2 : d / a ≤ 1 := by
      have a0 : (0:ℝ) < a := by linarith only [P.a0]
      rw [div_le_one a0]; have h3 := P.dn; rw [P.en] at h3; linarith only [h3, P.a0]
    linarith only [h1, h2]
  have z2 : 1 - z ≤ 2 / 3 := by
    have h1 : z = d / a := P.ez
    have a0 : (0:ℝ) < a := by linarith only [P.a0]
    have h2 : 1 / 3 ≤ d / a := by
      rw [le_div_iff₀ a0]; have h3 := P.ab; linarith only [h3, P.a1, P.a0, P.ed, P.dl]
    linarith only [h1, h2]
  have TH := r6_TH2 (q := q) lo hi
  have eF : r6F q = 1 := by
    unfold r6F; split_ifs with h
    · have : q = 0.2 := le_antisymm h (by linarith only [lo])
      rw [this]; norm_num
    · rfl
  have em : max q 0.2 = q := max_eq_left (by linarith only [lo])
  exact r6m_row (ξ := 0.97) (l := 0.37) (η := 0) (bi := 1.11) (c := 0) (p := 1.6) (lam := 0.9) (s := 0) (φ := 1) (N := 0.312) (q1' := 0.46) (κ1 := 1)
    (A0 := 0.981) (A1 := 0.927) (C0 := 0) (C1 := 0) (D0 := 0.126) (D1 := 0.159) (E0 := 0.567) (E1 := 0.9162)
    P (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) r6_Bx0 r6_By0
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (Or.inl rfl)
    (fun θ s t0 t1 s0 s1 => by
      have h := mul_le_mul_of_nonneg_left (r6_A0 θ s t0 t1 s0 s1) (show (0:ℝ) ≤ 0.9 by norm_num)
      linarith only [h])
    (fun θ s _ _ _ _ => by simp)
    (fun θ t0 t1 => by
      nlinarith only [t0, t1, mul_nonneg t0 (sub_nonneg.2 t1), mul_nonneg (mul_nonneg t0 t0) (sub_nonneg.2 t1)])
    (fun θ t0 t1 => by
      nlinarith only [t0, t1, mul_nonneg t0 (sub_nonneg.2 t1), mul_nonneg (mul_nonneg t0 t0) (sub_nonneg.2 t1), mul_nonneg (mul_nonneg t0 t0) t0])
    (by rw [eF, em, one_mul]; exact TH.1) (by rw [eF, em, one_mul]; exact TH.2.1) (by rw [em]; exact TH.2.2.1) (by rw [em]; exact TH.2.2.2)
    (by norm_num) (by norm_num) (by linarith only [hi, q0]) (Or.inl rfl)
    (r6m_chq q0)
    (fun θ t0 t1 => r6_fin210 (q := q) lo hi P.w0 P.w1 t0 t1)

lemma r6m_c211 {a b d n z x y q w g τ M S Ga r : ℝ}
    (P : r6P a b d n z x y q w g τ M S Ga r (((1 - a) * (1 - a / 2) + 1.5 * a * w) / Gamma (2 - a))
      ((max q 0.2) ^ (-(1 / 2) : ℝ)) ((max q 0.2) ^ (-(1 / 3) : ℝ)) (r6F q) (q ^ (-z)))
    (lo : 0.32 ≤ q) (hi : q ≤ 0.46) :
    0 < Ga * M / (a * q) + 0.75 * n - (0.505 + 0.6 * max 0 (d - 1 / 3)) + 0.97 * (n - d) + 0.97 * (q * (((1 - a) * (1 - a / 2) + 1.5 * a * w) / Gamma (2 - a)) - M)
      - (0.75 + 0.97) * w
      + (r * (1 / a - a * (1 - z) ^ 2 - (1 - z) * (0.37 + 0.9 * a)) + r * (1 - z) * 0.9 * (g + q * (((1 - a) * (1 - a / 2) + 1.5 * a * w) / Gamma (2 - a)) - M)) * τ := by
  have q0 := P.q0
  have z1 : 0 ≤ 1 - z := by
    have h1 := P.ez
    have h2 : d / a ≤ 1 := by
      have a0 : (0:ℝ) < a := by linarith only [P.a0]
      rw [div_le_one a0]; have h3 := P.dn; rw [P.en] at h3; linarith only [h3, P.a0]
    linarith only [h1, h2]
  have z2 : 1 - z ≤ 2 / 3 := by
    have h1 : z = d / a := P.ez
    have a0 : (0:ℝ) < a := by linarith only [P.a0]
    have h2 : 1 / 3 ≤ d / a := by
      rw [le_div_iff₀ a0]; have h3 := P.ab; linarith only [h3, P.a1, P.a0, P.ed, P.dl]
    linarith only [h1, h2]
  have TH := r6_TH2 (q := q) lo hi
  have eF : r6F q = 1 := by
    unfold r6F; split_ifs with h
    · have : q = 0.2 := le_antisymm h (by linarith only [lo])
      rw [this]; norm_num
    · rfl
  have em : max q 0.2 = q := max_eq_left (by linarith only [lo])
  exact r6m_row (ξ := 0.97) (l := 0.37) (η := 0.9) (bi := 0.82) (c := 0.435) (p := 2.2) (lam := 1) (s := 0) (φ := 1) (N := 0.312) (q1' := 0.46) (κ1 := 1)
    (A0 := 0.807) (A1 := 0.747) (C0 := 0.435) (C1 := 0.577) (D0 := 0) (D1 := 0) (E0 := 0.96) (E1 := 1.56)
    P (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) r6_Bx1 r6_By1
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (Or.inl rfl)
    (fun θ s t0 t1 s0 s1 => by
      have h := mul_le_mul_of_nonneg_left (r6_A1 θ s t0 t1 s0 s1) (show (0:ℝ) ≤ 1 by norm_num)
      linarith only [h])
    (fun θ s t0 t1 s0 s1 => by
      have h := r6_C1 θ s t0 t1 s0 s1
      linarith only [h])
    (fun θ t0 t1 => by
      nlinarith only [t0, t1, mul_nonneg t0 (sub_nonneg.2 t1), mul_nonneg (mul_nonneg t0 t0) (sub_nonneg.2 t1)])
    (fun θ t0 t1 => by
      nlinarith only [t0, t1, mul_nonneg t0 (sub_nonneg.2 t1), mul_nonneg (mul_nonneg t0 t0) (sub_nonneg.2 t1), mul_nonneg (mul_nonneg t0 t0) t0])
    (by rw [eF, em, one_mul]; exact TH.1) (by rw [eF, em, one_mul]; exact TH.2.1) (by rw [em]; exact TH.2.2.1) (by rw [em]; exact TH.2.2.2)
    (by norm_num) (by norm_num) (by linarith only [hi, q0]) (Or.inl rfl)
    (r6m_chq q0)
    (fun θ t0 t1 => r6_fin211 (q := q) lo hi P.w0 P.w1 t0 t1)

lemma r6m_c212 {a b d n z x y q w g τ M S Ga r : ℝ}
    (P : r6P a b d n z x y q w g τ M S Ga r (((1 - a) * (1 - a / 2) + 1.5 * a * w) / Gamma (2 - a))
      ((max q 0.2) ^ (-(1 / 2) : ℝ)) ((max q 0.2) ^ (-(1 / 3) : ℝ)) (r6F q) (q ^ (-z)))
    (lo : 0.32 ≤ q) (hi : q ≤ 0.46) :
    0 < Ga * M / (a * q) + 0.75 * n - (0.505 + 0.6 * max 0 (d - 1 / 3)) + 0.97 * (n - d) + 0.97 * (q * (((1 - a) * (1 - a / 2) + 1.5 * a * w) / Gamma (2 - a)) - M)
      - (0.75 + 0.97) * w
      + (r * (1 / a - a * (1 - z) ^ 2 - (1 - z) * (0.025 + 1.66 * a)) + r * (1 - z) * 1.66 * (g + q * (((1 - a) * (1 - a / 2) + 1.5 * a * w) / Gamma (2 - a)) - M)) * τ := by
  have q0 := P.q0
  have z1 : 0 ≤ 1 - z := by
    have h1 := P.ez
    have h2 : d / a ≤ 1 := by
      have a0 : (0:ℝ) < a := by linarith only [P.a0]
      rw [div_le_one a0]; have h3 := P.dn; rw [P.en] at h3; linarith only [h3, P.a0]
    linarith only [h1, h2]
  have z2 : 1 - z ≤ 2 / 3 := by
    have h1 : z = d / a := P.ez
    have a0 : (0:ℝ) < a := by linarith only [P.a0]
    have h2 : 1 / 3 ≤ d / a := by
      rw [le_div_iff₀ a0]; have h3 := P.ab; linarith only [h3, P.a1, P.a0, P.ed, P.dl]
    linarith only [h1, h2]
  have TH := r6_TH2 (q := q) lo hi
  have eF : r6F q = 1 := by
    unfold r6F; split_ifs with h
    · have : q = 0.2 := le_antisymm h (by linarith only [lo])
      rw [this]; norm_num
    · rfl
  have em : max q 0.2 = q := max_eq_left (by linarith only [lo])
  exact r6m_row (ξ := 0.97) (l := 0.025) (η := 1.66) (bi := 0.74) (c := 0.8) (p := 2.55) (lam := 1) (s := 0) (φ := 1) (N := 0.312) (q1' := 0.46) (κ1 := 1)
    (A0 := 0.728) (A1 := 0.667) (C0 := 0.8) (C1 := 1.06) (D0 := 0) (D1 := 0) (E0 := 1.33) (E1 := 2.18)
    P (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) r6_Bx2 r6_By2
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (Or.inl rfl)
    (fun θ s t0 t1 s0 s1 => by
      have h := mul_le_mul_of_nonneg_left (r6_A2 θ s t0 t1 s0 s1) (show (0:ℝ) ≤ 1 by norm_num)
      linarith only [h])
    (fun θ s t0 t1 s0 s1 => by
      have h := r6_C2 θ s t0 t1 s0 s1
      linarith only [h])
    (fun θ t0 t1 => by
      nlinarith only [t0, t1, mul_nonneg t0 (sub_nonneg.2 t1), mul_nonneg (mul_nonneg t0 t0) (sub_nonneg.2 t1)])
    (fun θ t0 t1 => by
      nlinarith only [t0, t1, mul_nonneg t0 (sub_nonneg.2 t1), mul_nonneg (mul_nonneg t0 t0) (sub_nonneg.2 t1), mul_nonneg (mul_nonneg t0 t0) t0])
    (by rw [eF, em, one_mul]; exact TH.1) (by rw [eF, em, one_mul]; exact TH.2.1) (by rw [em]; exact TH.2.2.1) (by rw [em]; exact TH.2.2.2)
    (by norm_num) (by norm_num) (by linarith only [hi, q0]) (Or.inl rfl)
    (r6m_chq q0)
    (fun θ t0 t1 => r6_fin212 (q := q) lo hi P.w0 P.w1 t0 t1)

end Smol1
