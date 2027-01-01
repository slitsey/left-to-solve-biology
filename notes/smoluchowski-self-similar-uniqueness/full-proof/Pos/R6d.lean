import Mathlib
/-! R6 §5-7: the generic scalar steps. -/
open Real
namespace Smol1
noncomputable section

lemma r6_quad {I J K w : ℝ} (I0 : 0 < I) (K0 : 0 < K) (d : J ^ 2 < 4 * I * K) : 0 < I + J * w + K * w ^ 2 := by
  have h : 0 < K * (I + J * w + K * w ^ 2) := by
    have e : K * (I + J * w + K * w ^ 2) = (K * w + J / 2) ^ 2 + (4 * I * K - J ^ 2) / 4 := by ring
    rw [e]; exact add_pos_of_nonneg_of_pos (sq_nonneg _) (by linarith)
  exact pos_of_mul_pos_right h K0.le
lemma r6_lin {I J K w : ℝ} (I0 : 0 < I) (IJ : 0 < I + J) (K0 : 0 ≤ K) (w0 : 0 ≤ w) (w1 : w ≤ 1) :
    0 < I + J * w + K * w ^ 2 := by
  have h1 : 0 < (1 - w) * I + w * (I + J) := by
    rcases eq_or_lt_of_le w1 with h | h
    · rw [h]; linarith
    · exact add_pos_of_pos_of_nonneg (mul_pos (by linarith) I0) (mul_nonneg w0 IJ.le)
  nlinarith only [h1, mul_nonneg K0 (sq_nonneg w)]
lemma r6_mix {X Y s : ℝ} (s0 : 0 ≤ s) (s1 : s ≤ 1) (hX : 0 < X) (hY : 0 < Y) : 0 < (1 - s) * X + s * Y := by
  rcases eq_or_lt_of_le s1 with h | h
  · rw [h]; linarith
  · exact add_pos_of_pos_of_nonneg (mul_pos (by linarith) hX) (mul_nonneg s0 hY.le)

/-- second channel, `x = θ/6 ≥ 0`, `y = 0` -/
lemma r6_chA {θ α β E1' χ F q w t lam B C L0 A0 A1 C0 C1 D0 D1 E0 E1 T0 T1 H0 H1 : ℝ}
    (θ0 : 0 ≤ θ) (θ1 : θ ≤ 1) (q0 : 0 < q) (w0 : 0 ≤ w) (w1 : w ≤ 1) (t0 : 0 ≤ t) (lam0 : 0 ≤ lam) (lam1 : lam ≤ 1)
    (B0 : 0 ≤ B) (C00 : 0 ≤ C) (L00 : 0 ≤ L0) (α0 : 0 ≤ α) (F1 : 1 ≤ F) (E10 : 0 ≤ E1')
    (A00 : 0 ≤ A0) (A10 : 0 ≤ A1) (C0p : 0 ≤ C0) (C1p : 0 ≤ C1)
    (hA : (1 - θ) * A0 * α + θ * A1 * β ≤ B * lam * (α * E1'))
    (hC : (1 - θ) * C0 * α + θ * C1 * β ≤ C * lam * (α * E1'))
    (hD : ((1 - θ) * D0 + θ * D1) * q ≤ B * (1 - lam) * t)
    (hE : ((1 - θ) * E0 + θ * E1) * q ≤ (lam * B * (1 / 2 + θ / 6) + C) * t)
    (hT0 : T0 ≤ F * α) (hT1 : T1 ≤ F * β) (hH0 : H0 ≤ q * α) (hH1 : H1 ≤ q * β)
    (hχ : F * α * E1' ≤ χ) :
    (1 - θ) * (A0 * T0 * w + C0 * H0 * L0 * w + D0 * q + E0 * q * (1 - w) ^ 2)
      + θ * (A1 * T1 * w + C1 * H1 * L0 * w + D1 * q + E1 * q * (1 - w) ^ 2)
    ≤ (B + C * (q * L0)) * (lam * (χ * w + (1 / 2 + θ / 6) * (t * (1 - w) ^ 2)) + (1 - lam) * t)
      + C * (t * (1 - w) ^ 2) := by
  have h1 : 0 ≤ 1 - θ := sub_nonneg.2 θ1
  have F0 : 0 ≤ F := le_trans zero_le_one F1
  have χ' : α * E1' ≤ χ := by
    refine le_trans ?_ hχ
    have := mul_le_mul_of_nonneg_right F1 (mul_nonneg α0 E10)
    linarith only [this]
  have a1 : (1 - θ) * A0 * T0 + θ * A1 * T1 ≤ B * lam * χ := by
    have s1 := mul_le_mul_of_nonneg_left hT0 (mul_nonneg h1 A00)
    have s2 := mul_le_mul_of_nonneg_left hT1 (mul_nonneg θ0 A10)
    have s3 := mul_le_mul_of_nonneg_left hA F0
    have s4 := mul_le_mul_of_nonneg_left hχ (mul_nonneg B0 lam0)
    linarith only [s1, s2, s3, s4]
  have a2 : (1 - θ) * C0 * H0 + θ * C1 * H1 ≤ C * q * lam * χ := by
    have s1 := mul_le_mul_of_nonneg_left hH0 (mul_nonneg h1 C0p)
    have s2 := mul_le_mul_of_nonneg_left hH1 (mul_nonneg θ0 C1p)
    have s3 := mul_le_mul_of_nonneg_left hC q0.le
    have s4 := mul_le_mul_of_nonneg_left χ' (mul_nonneg (mul_nonneg C00 lam0) q0.le)
    linarith only [s1, s2, s3, s4]
  have m1 := mul_le_mul_of_nonneg_right a1 w0
  have m2 := mul_le_mul_of_nonneg_right a2 (mul_nonneg L00 w0)
  have m3 := mul_le_mul_of_nonneg_right hE (sq_nonneg (1 - w))
  have rest : 0 ≤ C * (q * L0) * (lam * (1 / 2 + θ / 6) * (t * (1 - w) ^ 2) + (1 - lam) * t) := by
    refine mul_nonneg (mul_nonneg C00 (mul_nonneg q0.le L00)) (add_nonneg ?_ (mul_nonneg (sub_nonneg.2 lam1) t0))
    exact mul_nonneg (mul_nonneg lam0 (by linarith)) (mul_nonneg t0 (sq_nonneg _))
  nlinarith only [m1, m2, m3, hD, rest]

/-- second channel, `y > 0`, `x = 0` (paper's reduction to `z = 1/2`) -/
lemma r6_chB {y q w t τ χ α qh F lam b c p L0 A0 C0 D0 E0 T0 H0 U : ℝ}
    (y0 : 0 ≤ y) (y1 : y ≤ 1 / 6) (q0 : 0 < q) (q1 : q ≤ 0.46) (w0 : 0 ≤ w) (w1 : w ≤ 1) (t0 : 0 ≤ t)
    (et : t = 1.14 * q) (lam0 : 0 ≤ lam) (lam1 : lam ≤ 1) (eL : L0 = 0.2407 + 1.055 * w) (eU : U = t * (1 - w) ^ 2)
    (hb : 0.7 ≤ b) (b2 : b ≤ 1.12) (c0 : 0 ≤ c) (c1 : c ≤ 0.8) (A00 : 0 ≤ A0) (C0p : 0 ≤ C0)
    (p1 : 2.21 * c * 1.5 ≤ p)
    (p2 : (1.325 * b + 2.21 * c) ≤ p + 0.65 * b - 3.055 * c * (0.46 * 1.3))
    (p3 : 0 ≤ p + 0.65 * b - 3.055 * c * (0.46 * 0.2407))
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
    have v2 : V + (1 - w) ^ 2 ≤ 1.5 := by nlinarith only [V1, w0, w1, sq_nonneg (w - 1 / 2)]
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
            mul_nonneg w0 (by linarith only [p2, hb, c0])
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

/-- the assembly of one row: from the second-channel bound and the first-channel square -/
lemma r6_asm {Ga M a q n d ℓ ξ w L L0 B C Bh Ch g τ χ T U s S φ RHS U0 : ℝ}
    (q0 : 0 < q) (M0 : 0 ≤ M) (ξ0 : 0 ≤ ξ) (T0 : 0 ≤ T) (Tτ : T ≤ τ) (Tχ : T ≤ χ)
    (hL : L0 ≤ L) (hB : Bh ≤ B) (hC : Ch ≤ C) (C0 : 0 ≤ C) (Ch0 : 0 ≤ Ch) (L00 : 0 ≤ L0) (g0 : 0 ≤ g) (τ0 : 0 ≤ τ)
    (Φ0 : 0 ≤ Bh + Ch * (q * L0) - C * M) (gτ : U ≤ g * τ)
    (sec : RHS ≤ (Bh + Ch * (q * L0)) * T + Ch * U)
    (R : ξ + C * χ ≤ Ga / (a * q))
    (sq : U0 ≤ 0.75 * n - ℓ + ξ * (n - d) + M * (Ga / (a * q) - ξ - C * χ))
    (fin : 0 < U0 + RHS + ξ * (q * L0) - (0.75 + ξ) * w) :
    0 < Ga * M / (a * q) + 0.75 * n - ℓ + ξ * (n - d) + ξ * (q * L - M) - (0.75 + ξ) * w
      + (B + C * (g + q * L - M)) * τ := by
  have qL : q * L0 ≤ q * L := mul_le_mul_of_nonneg_left hL q0.le
  have mid : Ch * (q * L0) ≤ C * (q * L) :=
    mul_le_mul hC qL (mul_nonneg q0.le L00) C0
  have Φle : Bh + Ch * (q * L0) - C * M ≤ B + C * (q * L - M) := by linarith only [mid, hB]
  have h1 : (Bh + Ch * (q * L0) - C * M) * T ≤ (B + C * (q * L - M)) * τ :=
    mul_le_mul Φle Tτ T0 (Φ0.trans Φle)
  have h2 : Ch * U ≤ C * (g * τ) := by
    refine (mul_le_mul_of_nonneg_left gτ Ch0).trans (mul_le_mul_of_nonneg_right hC (mul_nonneg g0 τ0))
  have h3 : C * M * T ≤ C * M * χ := mul_le_mul_of_nonneg_left Tχ (mul_nonneg C0 M0)
  have h4 : ξ * (q * L0) ≤ ξ * (q * L) := mul_le_mul_of_nonneg_left qL ξ0
  have e : Ga * M / (a * q) = M * (Ga / (a * q)) := by ring
  rw [e]
  linarith only [h1, h2, h3, h4, sec, sq, fin]

/-- the first-channel square `R ≥ s(d-S) - s²q/(4φ)` -/
lemma r6_sq {M q s d S φ G : ℝ} (q0 : 0 < q) (φ0 : 0 < φ) (hφ : φ * (d - S) ^ 2 / q ≤ M * G) :
    s * (d - S) - s ^ 2 * q / (4 * φ) ≤ M * G := by
  refine le_trans ?_ hφ
  have e : φ * (d - S) ^ 2 / q - (s * (d - S) - s ^ 2 * q / (4 * φ))
      = (2 * φ * (d - S) - s * q) ^ 2 / (4 * φ * q) := by
    have := q0.ne'; have := φ0.ne'; field_simp; ring
  have : 0 ≤ (2 * φ * (d - S) - s * q) ^ 2 / (4 * φ * q) := div_nonneg (sq_nonneg _) (by positivity)
  linarith only [e, this]

/-- paper (11) -/
lemma r6_U0 {a d n ε x y s ξ q S : ℝ} (ha : 0.6 ≤ a) (ha' : a ≤ 2 / 3) (en : n = 1 - a) (ε0 : ε = 2 / 3 - a)
    (x0 : 0 ≤ x) (y0 : 0 ≤ y) (dn : d ≤ n) (xy : x = 0 ∨ y = 0) (ed : n - d = 1.5 * ε + a * (x - y)) (xε : x ≤ 2.5 * ε)
    (hS : S ≤ (0.633 + 1.51 * ε) * q) (q0 : 0 ≤ q) (q1 : q ≤ 0.46) (s0 : 0 ≤ s) (s1 : s ≤ 0.9) (qs1 : q * s ≤ 0.2)
    (ξh : ξ = 0.2 ∨ ξ = 0.97) :
    -0.255 + s / 3 - 0.633 * q * s + x * (0.3 + 1.2 * ξ - (0.8 + 0.604 * q) * s - 0.067 * max 0 (s - ξ))
      ≤ 0.75 * n - (0.505 + 0.6 * max 0 (d - 1 / 3)) + ξ * (n - d) + s * (d - S) := by
  have εp : 0 ≤ ε := by linarith
  have ε1 : ε ≤ 0.067 := by rw [ε0]; linarith
  have hsS := mul_le_mul_of_nonneg_left hS s0
  have en' : n = 1 / 3 + ε := by rw [en, ε0]; ring
  have ed' : d = 1 / 3 - 0.5 * ε - a * x + a * y := by linear_combination -ed + en'
  have qs : 0 ≤ q * s := mul_nonneg q0 s0
  have m0 := le_max_left 0 (s - ξ)
  have m1 := le_max_right 0 (s - ξ)
  rcases xy with h | h
  · subst h
    have dd : max 0 (d - 1 / 3) ≤ a * y := by
      refine max_le (mul_nonneg (by linarith) y0) ?_
      linarith only [ed', εp]
    have ay : a * y ≤ 1.5 * ε := by linear_combination dn + ed
    have m0' := le_max_left 0 (d - 1 / 3)
    have mε : max 0 (d - 1 / 3) ≤ ε := max_le εp (by linarith only [dn, en'])
    have c : 0 ≤ 0.75 + 1.5 * ξ - (0.5 + 1.51 * q) * s := by
      have : 0.2 ≤ ξ := by rcases ξh with rfl | rfl <;> norm_num
      linarith only [qs1, s1, this]
    have ξ0 : 0.2 ≤ ξ := by rcases ξh with rfl | rfl <;> norm_num
    have key : 0 ≤ ε * (0.75 + 1.5 * ξ - (0.5 + 1.51 * q) * s) + (s - ξ) * (a * y) - 0.6 * max 0 (d - 1 / 3) := by
      rcases le_total s ξ with k | k
      · have h1 := mul_le_mul_of_nonneg_left ay (sub_nonneg.2 k)
        have h2 : 0 ≤ ε * ((1 - 1.51 * q) * s) := mul_nonneg εp (mul_nonneg (by linarith) s0)
        linarith only [h1, h2, mε, εp]
      rcases le_total 0.6 (s - ξ) with k' | k'
      · have h1 := mul_le_mul_of_nonneg_right k' (mul_nonneg (by linarith : (0:ℝ) ≤ a) y0)
        have h2 := mul_nonneg εp c
        linarith only [h1, h2, dd]
      · have h1 := mul_le_mul_of_nonneg_left dd (sub_nonneg.2 k)
        have h2 := mul_le_mul_of_nonneg_left mε (sub_nonneg.2 k')
        have h3 : 0 ≤ ε * (0.15 + 0.5 * ξ + 0.5 * s - 1.51 * (q * s)) :=
          mul_nonneg εp (by linarith only [qs1, k, ξ0])
        linarith only [h1, h2, h3]
    rw [show n - d = 1.5 * ε - a * y by rw [ed]; ring]
    rw [show s * (d - S) = s * (1 / 3 - 0.5 * ε + a * y) - s * S by rw [ed']; ring]
    rw [en']
    linarith only [key, hsS]
  · subst h
    have dd : max 0 (d - 1 / 3) = 0 := by
      refine max_eq_left ?_
      have : 0 ≤ a * x := mul_nonneg (by linarith) x0
      linarith only [ed', this, εp]
    rw [dd]
    have c : 0 ≤ 0.75 + 1.5 * ξ - (0.5 + 1.51 * q) * s := by
      have : 0.2 ≤ ξ := by rcases ξh with rfl | rfl <;> norm_num
      linarith only [qs1, s1, this]
    have h1 := mul_le_mul_of_nonneg_right (show 0.4 * x ≤ ε by linarith) c
    have h2 : x * (0.6 * (ξ - s) - 0.067 * max 0 (s - ξ)) ≤ x * ((ξ - s) * a) := by
      refine mul_le_mul_of_nonneg_left ?_ x0
      rcases le_total s ξ with k | k
      · rw [max_eq_left (by linarith)]
        have := mul_le_mul_of_nonneg_left ha (sub_nonneg.2 k)
        linarith only [this]
      · rw [max_eq_right (by linarith)]
        have := mul_le_mul_of_nonneg_left ha' (sub_nonneg.2 k)
        linarith only [this, k]
    rw [show n - d = 1.5 * ε + a * x by rw [ed]; ring, en']
    rw [show d = 1 / 3 - 0.5 * ε - a * x by rw [ed']; ring]
    linarith only [h1, h2, hsS]

end
end Smol1
