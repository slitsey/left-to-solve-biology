import Pos.Pass3
import Pos.R7P2
import Pos.R7P7
import Pos.R7P14
import Pos.R7P15
/-! `R7`: `.55 ≤ a ≤ .60`, `b ≥ 2a - 1`, by the proof of the paper: quadratic corrections (section 1),
the sign of R6 (5) for `z ≥ .40` (sections 2, 3) and for `z ≤ .40` (sections 4-6). -/
open Real MeasureTheory
namespace Smol1
noncomputable section

/-- `0 ≤ M ≤ ρ (d - S)²` -/
lemma r7_Mb {d S ρ M : ℝ} (d0 : 0 ≤ d) (d1 : d ≤ 0.45) (S0 : 0 ≤ S) (S1 : S ≤ 0.38) (r0 : 0 < ρ) (r1 : ρ ≤ 0.66)
    (hM : M = d + S - (d * exp (ρ * (S - d)) + S / exp (ρ * (S - d)))) : 0 ≤ M ∧ M ≤ 0.14 := by
  have k : ρ * (S + d) ≤ 1 :=
    (mul_le_mul r1 (show S + d ≤ 0.83 by linarith) (by linarith) (by norm_num)).trans (by norm_num)
  have m := r6_M d0 S0 r0 k
  rw [← hM] at m
  have l : 0 ≤ ρ * (1 - ρ * (S + d) / 2) := mul_nonneg r0.le (by linarith)
  refine ⟨le_trans (mul_nonneg l (sq_nonneg _)) m.1, m.2.trans ?_⟩
  have s : (d - S) ^ 2 ≤ 0.45 ^ 2 := sq_le_sq' (by linarith) (by linarith)
  exact (mul_le_mul r1 s (sq_nonneg _) (by norm_num)).trans (by norm_num)

/-- `qL(w) - w ≤ C`, by the maximum of `A q - B q^{5/2}` -/
lemma r7_qLw {q w Λ0 Δ A B C q0 p15 p25 : ℝ} (q00 : 0 < q) (q1 : q ≤ 0.48) (w0 : q ^ (2.5:ℝ) ≤ w)
    (h0 : Λ0 ≤ A) (Δ0 : 0 ≤ Δ) (hB : B ≤ 1 - 0.48 * Δ) (B0 : 0 ≤ B) (qq : 0 < q0)
    (l15 : p15 ≤ q0 ^ (1.5:ℝ)) (u25 : q0 ^ (2.5:ℝ) ≤ p25) (hA : A ≤ B * (2.5 * p15)) (hC : 1.5 * B * p25 ≤ C) :
    q * Λ0 + q * Δ * w - w ≤ C := by
  have P : 0 ≤ q ^ (2.5:ℝ) := rpow_nonneg q00.le _
  have e2 : q0 ^ (2.5:ℝ) = q0 ^ (1.5:ℝ) * q0 := by
    rw [show (2.5:ℝ) = 1.5 + 1 by norm_num, rpow_add qq, rpow_one]
  have m := r7_max (q := q) (q0 := q0) (A := B * (2.5 * q0 ^ (1.5:ℝ))) (B := B) (C := C) qq q00.le B0 rfl (by
    have e : B * (2.5 * q0 ^ (1.5:ℝ)) * q0 - B * q0 ^ (2.5:ℝ) = 1.5 * B * q0 ^ (2.5:ℝ) := by rw [e2]; ring
    rw [e]
    exact (mul_le_mul_of_nonneg_left u25 (mul_nonneg (by norm_num) B0)).trans hC)
  have a1 : Λ0 ≤ B * (2.5 * q0 ^ (1.5:ℝ)) :=
    h0.trans (hA.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left l15 (by norm_num)) B0))
  have a2 := mul_le_mul_of_nonneg_left a1 q00.le
  have qΔ : q * Δ ≤ 0.48 * Δ := mul_le_mul_of_nonneg_right q1 Δ0
  have b1 : B ≤ 1 - q * Δ := by linarith
  have b2 := mul_le_mul b1 w0 P (B0.trans b1)
  linarith only [m, a2, b2]

lemma r7_pows {q0 p15 p25 : ℝ} (qq : 0 ≤ q0) (p0 : 0 ≤ p15) (p1 : 0 ≤ p25) (h1 : p15 ^ 2 ≤ q0 ^ 3)
    (h2 : q0 ^ 5 ≤ p25 ^ 2) : p15 ≤ q0 ^ (1.5:ℝ) ∧ q0 ^ (2.5:ℝ) ≤ p25 := by
  constructor
  · refine le_of_pow_le_pow_left₀ (n := 2) (by norm_num) (rpow_nonneg qq _) ?_
    rw [← rpow_natCast (q0 ^ (1.5:ℝ)), ← rpow_mul qq, show (1.5:ℝ) * ((2:ℕ):ℝ) = ((3:ℕ):ℝ) by norm_num,
      rpow_natCast]
    exact h1
  · refine le_of_pow_le_pow_left₀ (n := 2) (by norm_num) p1 ?_
    rw [← rpow_natCast (q0 ^ (2.5:ℝ)), ← rpow_mul qq, show (2.5:ℝ) * ((2:ℕ):ℝ) = ((5:ℕ):ℝ) by norm_num,
      rpow_natCast]
    exact h2

/-- the two shift formulas with their bounds (section 1), for given `k` -/
lemma r7_shift {a d q w u S M G ρ k C : ℝ} (ha : 0.55 ≤ a) (ha' : a ≤ 0.6) (d0 : 0 ≤ d) (d1 : d ≤ 0.45)
    (q0 : 0 < q) (G0 : 0 < G) (w0 : 0 ≤ w) (w1 : w ≤ 1) (u1 : u ≤ 1) (wu : w ≤ u) (k0 : 0 < k)
    (eS : S = (1 - a ^ 2) * q / G) (S1 : S ≤ 0.38) (eρ : ρ = k * a / (1 - a ^ 2)) (r1 : ρ ≤ 0.66)
    (hM : M = d + S - (d * exp (ρ * (S - d)) + S / exp (ρ * (S - d)))) (M0 : 0 ≤ M)
    (hC : q * ((1 - a) * (1 + a - 2 * k * a) / G) + q * (2 * k * a / G) * w - w ≤ C) :
    -a + d - ρ * d ^ 2 ≤ 2 * d + (1 - a - d - w + q * (((1 - a) * (1 + a - 2 * k * a) + 2 * k * a * w) / G) - M)
      ∧ 2 * d + (1 - a - d - w + q * (((1 - a) * (1 + a - 2 * k * a) + 2 * k * a * w) / G) - M) ≤ 1 - a + d + C
      ∧ -a - ρ * d ^ 2 ≤ -a + (1 - u) + q * (((1 - a) * (1 + a - 2 * k * a) + 2 * k * a * w) / G) - M
      ∧ -a + (1 - u) + q * (((1 - a) * (1 + a - 2 * k * a) + 2 * k * a * w) / G) - M ≤ 1 - a + C := by
  have a0 : 0 < a := by linarith
  have s0 : 0 < 1 - a ^ 2 := by nlinarith only [ha, ha']
  have ρ0 : 0 < ρ := by rw [eρ]; exact div_pos (mul_pos k0 a0) s0
  have S0 : 0 ≤ S := by rw [eS]; exact div_nonneg (mul_nonneg s0.le q0.le) G0.le
  have eL : q * (((1 - a) * (1 + a - 2 * k * a) + 2 * k * a * w) / G)
      = q * ((1 - a) * (1 + a - 2 * k * a) / G) + q * (2 * k * a / G) * w := by ring
  have eqS : q * (((1 - a) * (1 + a - 2 * k * a) + 2 * k * a * w) / G) - S = -(2 * ρ * S * (1 - a - w)) := by
    rw [eρ, eS]; have := s0.ne'; have := G0.ne'; field_simp; ring
  obtain ⟨qL, hqL⟩ : ∃ qL, qL = q * (((1 - a) * (1 + a - 2 * k * a) + 2 * k * a * w) / G) := ⟨_, rfl⟩
  rw [← hqL] at eqS eL ⊢
  rw [← eL] at hC
  have J : d * (1 - ρ * d) + 0.749 * S ≤ d * exp (ρ * (S - d)) + S / exp (ρ * (S - d)) := by
    have h1 : d * (1 - ρ * d) ≤ d * exp (ρ * (S - d)) := by
      refine mul_le_mul_of_nonneg_left ?_ d0
      have := add_one_le_exp (ρ * (S - d))
      have := mul_nonneg ρ0.le S0
      linarith
    have h2 : 0.749 * S ≤ S / exp (ρ * (S - d)) := by
      rw [div_eq_mul_inv, ← exp_neg, mul_comm]
      refine mul_le_mul_of_nonneg_left ?_ S0
      have := add_one_le_exp (-(ρ * (S - d)))
      have k1 := mul_le_mul r1 S1 S0 (by norm_num : (0:ℝ) ≤ 0.66)
      have := mul_nonneg ρ0.le d0
      linarith
    linarith
  obtain ⟨Js, hJ⟩ : ∃ Js, Js = d * exp (ρ * (S - d)) + S / exp (ρ * (S - d)) := ⟨_, rfl⟩
  rw [← hJ] at J hM
  have c1 : 2 * ρ * (1 - a) * S ≤ 0.749 * S := by
    refine mul_le_mul_of_nonneg_right ?_ S0
    have := mul_le_mul r1 (show 1 - a ≤ 0.45 by linarith) (by linarith) (by norm_num : (0:ℝ) ≤ 0.66)
    linarith
  have c2 : 0 ≤ 2 * ρ * S * w := mul_nonneg (mul_nonneg (by linarith) S0) w0
  refine ⟨?_, ?_, ?_, ?_⟩
  · linarith only [J, hM, eqS, c1, c2, w1]
  · linarith only [hC, M0]
  · linarith only [J, hM, eqS, c1, c2, u1]
  · linarith only [hC, M0, wu]

/-- the assembly: the multiplier of R6.2 with the corrections of section 1 reduces `R7` to the sign in R6 (5) -/
theorem r7_gen {a b k ξh ηh : ℝ} (ha : 0.55 ≤ a) (ha' : a ≤ 0.6) (h2 : 2 * a - 1 ≤ b) (hb : 0 < b)
    (hab : b < a) (hs : a + b < 1) (k0 : 0 < k) (k7 : k ≤ 0.7) (ξ0 : 0.2 ≤ ξh) (ξ1 : ξh ≤ 1) (η0 : 0 ≤ ηh)
    (η1 : ηh ≤ 1.19)
    (rng : ∀ φ, Pr a b φ → ∀ t q w u S M G : ℝ, q = Qp a b (dens φ) t → w = sl b (dens φ) t → u = sl a (dens φ) t →
      G = Gamma (2 - a) → S = (1 - a ^ 2) * q / G →
      M = (a - b) + S - ((a - b) * exp (k * a / (1 - a ^ 2) * (S - (a - b)))
            + S / exp (k * a / (1 - a ^ 2) * (S - (a - b)))) →
      q ≤ 0.48 ∧ q * (((1 - a) * (1 + a - 2 * k * a) + 2 * k * a * w) / G) ≤ 0.66)
    (Ha : ∀ h : ℝ → ℝ, Measurable h →
      (∀ t, ∃ φ, ∃ _ : Pr a b φ, ∃ s : ℝ, h t = 1 - a - (a - b) - sl b (dens φ) s
        + Qp a b (dens φ) s * (((1 - a) * (1 + a - 2 * k * a) + 2 * k * a * sl b (dens φ) s) / Gamma (2 - a))
        - ((a - b) + (1 - a ^ 2) * Qp a b (dens φ) s / Gamma (2 - a)
          - ((a - b) * exp (k * a / (1 - a ^ 2) * ((1 - a ^ 2) * Qp a b (dens φ) s / Gamma (2 - a) - (a - b)))
            + (1 - a ^ 2) * Qp a b (dens φ) s / Gamma (2 - a)
              / exp (k * a / (1 - a ^ 2) * ((1 - a ^ 2) * Qp a b (dens φ) s / Gamma (2 - a) - (a - b)))))) →
      (∀ t, -0.25 ≤ (a - b) + h t / 2 ∧ (a - b) + h t / 2 ≤ 0.51) ∧ SL9 a (a - b) h (fun t => 1 - a ^ 2 - a * r7La ξh (a - b) (h t)))
    (Hb : ∀ h : ℝ → ℝ, Measurable h →
      (∀ t, ∃ φ, ∃ _ : Pr a b φ, ∃ s : ℝ, h t = -a + (1 - sl a (dens φ) s)
        + Qp a b (dens φ) s * (((1 - a) * (1 + a - 2 * k * a) + 2 * k * a * sl b (dens φ) s) / Gamma (2 - a))
        - ((a - b) + (1 - a ^ 2) * Qp a b (dens φ) s / Gamma (2 - a)
          - ((a - b) * exp (k * a / (1 - a ^ 2) * ((1 - a ^ 2) * Qp a b (dens φ) s / Gamma (2 - a) - (a - b)))
            + (1 - a ^ 2) * Qp a b (dens φ) s / Gamma (2 - a)
              / exp (k * a / (1 - a ^ 2) * ((1 - a ^ 2) * Qp a b (dens φ) s / Gamma (2 - a) - (a - b)))))) →
      (∀ t, -0.38 ≤ h t / 2 ∧ h t / 2 ≤ 0.34) ∧ SL9 b 0 h (fun t => 1 - b ^ 2 - b * r7Lb ηh (h t)))
    (sign : ∀ a' d q S M G r w g τ : ℝ, a' = a → d = a - b → r7F a d q S M G r w g τ →
      M = d + S - (d * exp (k * a / (1 - a ^ 2) * (S - d)) + S / exp (k * a / (1 - a ^ 2) * (S - d))) →
      ∀ ξ η : ℝ, ξ = 0.2 ∨ ξ = ξh → η = 0 ∨ η = ηh → 0 < r7E k a d q S M G r w g τ ξ η) :
    InjAt a b := by
  refine inj9 hb hab hs fun φ p => ?_
  have a0 : (0:ℝ) < a := by linarith
  have a1 : a < 1 := by linarith
  have n0 : 0 < 1 - a := by linarith
  have s0 : 0 < 1 - a ^ 2 := by nlinarith only [ha, ha']
  have d0 : 0.1 ≤ a - b := by linarith
  have d1 : a - b ≤ 0.45 := by linarith
  have b1 : 0.1 ≤ b := by linarith
  have G := r8_Ga ha ha'
  have G0 : 0 < Gamma (2 - a) := lt_of_lt_of_le (by norm_num) G.1
  have Gb0 : 0 < Gamma (2 - b) := lt_of_lt_of_le (by norm_num) (r7_Gb b1 (by linarith))
  obtain ⟨ρ, hρ⟩ : ∃ ρ, ρ = k * a / (1 - a ^ 2) := ⟨_, rfl⟩
  have r0 : 0 < ρ := by rw [hρ]; exact div_pos (mul_pos k0 a0) s0
  have r1 : ρ ≤ 0.66 := by
    rw [hρ, div_le_iff₀ s0]
    have := mul_le_mul_of_nonneg_right k7 a0.le
    nlinarith only [this, ha, ha']
  obtain ⟨q, hq⟩ : ∃ q : ℝ → ℝ, q = Qp a b (dens φ) := ⟨_, rfl⟩
  obtain ⟨w, hw⟩ : ∃ w : ℝ → ℝ, w = sl b (dens φ) := ⟨_, rfl⟩
  obtain ⟨u, hu⟩ : ∃ u : ℝ → ℝ, u = sl a (dens φ) := ⟨_, rfl⟩
  obtain ⟨S, hS⟩ : ∃ S : ℝ → ℝ, S = fun t => (1 - a ^ 2) * q t / Gamma (2 - a) := ⟨_, rfl⟩
  obtain ⟨E, hE⟩ : ∃ E : ℝ → ℝ, E = fun t => exp (ρ * (S t - (a - b))) := ⟨_, rfl⟩
  obtain ⟨M, hM⟩ : ∃ M : ℝ → ℝ, M = fun t => (a - b) + S t - ((a - b) * E t + S t / E t) := ⟨_, rfl⟩
  obtain ⟨R, hR⟩ : ∃ R : ℝ → ℝ, R = fun t => ρ * S t * (1 - a - w t) := ⟨_, rfl⟩
  obtain ⟨W, hW⟩ : ∃ W : ℝ → ℝ, W = fun t => S t - (a - b) - M t - 2 * R t := ⟨_, rfl⟩
  have cq : Continuous q := by
    rw [hq]; exact continuous_iff_continuousAt.2 fun t => (PQ_deriv hb hab hs p t).2.1.continuousAt
  have cu : Continuous u := by
    rw [hu]; exact continuous_iff_continuousAt.2 fun t => (ps_du hb hab hs p t).1.continuousAt
  have cw : Continuous w := by
    rw [hw]; exact continuous_iff_continuousAt.2 fun t => (PQ_deriv hb hab hs p t).2.2.continuousAt
  have cS : Continuous S := by rw [hS]; fun_prop
  have cE : Continuous E := by rw [hE]; fun_prop
  have E0 : ∀ t, 0 < E t := fun t => by rw [hE]; exact exp_pos _
  have cM : Continuous M := by
    have := cS.div cE fun t => (E0 t).ne'
    rw [hM]; exact (continuous_const.add cS).sub ((continuous_const.mul cE).add this)
  have cR : Continuous R := by rw [hR]; fun_prop
  have cW : Continuous W := by rw [hW]; fun_prop
  have F : ∀ t, r7F a (a - b) (q t) (S t) (M t) (Gamma (2 - a)) (Gamma (2 - a) / Gamma (2 - b)) (w t) (1 - u t)
      (Pp a b (dens φ) t / q t) ∧ q t ^ (2.5:ℝ) ≤ w t ∧ w t ≤ u t ∧ w t < 1 ∧ 0 < w t := by
    intro t
    have eS : S t = (1 - a ^ 2) * q t / Gamma (2 - a) := by rw [hS]
    rw [eS, hq, hw, hu]
    exact r7_facts ha ha' hb hab hs h2 p t (M t)
  have Mt : ∀ t, M t = (a - b) + S t - ((a - b) * exp (ρ * (S t - (a - b))) + S t / exp (ρ * (S t - (a - b)))) := by
    intro t; rw [hM, hE]
  have St : ∀ t, 0 ≤ S t ∧ S t ≤ 0.38 := fun t =>
    ⟨(F t).1.S0, (F t).1.S1.trans (by linarith [(F t).1.q1])⟩
  have Mb : ∀ t, 0 ≤ M t ∧ M t ≤ 0.14 := fun t =>
    r7_Mb (by linarith) d1 (St t).1 (St t).2 r0 r1 (Mt t)
  have Rt : ∀ t, |R t| ≤ 0.4 := by
    intro t
    have h1 : |1 - a - w t| ≤ 1 := by
      rw [abs_le]; constructor <;> linarith [(F t).2.2.2.1, (F t).2.2.2.2]
    have h3 : 0 ≤ ρ * S t := mul_nonneg r0.le (St t).1
    have h4 : ρ * S t ≤ 0.4 := (mul_le_mul r1 (St t).2 (St t).1 (by norm_num)).trans (by norm_num)
    have e : R t = ρ * S t * (1 - a - w t) := by rw [hR]
    rw [e, abs_mul, abs_of_nonneg h3]
    exact (mul_le_mul h4 h1 (abs_nonneg _) (by norm_num)).trans (by norm_num)
  have eW : ∀ t, W t = q t * (((1 - a) * (1 + a - 2 * k * a) + 2 * k * a * w t) / Gamma (2 - a)) - (a - b) - M t := by
    intro t
    have e : W t = S t - (a - b) - M t - 2 * (ρ * S t * (1 - a - w t)) := by rw [hW, hR]
    have eS : S t = (1 - a ^ 2) * q t / Gamma (2 - a) := by rw [hS]
    have k1 : q t * (((1 - a) * (1 + a - 2 * k * a) + 2 * k * a * w t) / Gamma (2 - a))
        = S t - 2 * (ρ * S t * (1 - a - w t)) := by
      rw [hρ, eS]; have := s0.ne'; have := G0.ne'; field_simp; ring
    rw [e, k1]; ring
  have Wb : ∀ t, -(a - b) - 0.14 ≤ W t ∧ W t ≤ 0.66 - (a - b) := by
    intro t
    have h := rng φ p t (q t) (w t) (u t) (S t) (M t) (Gamma (2 - a)) (by rw [hq]) (by rw [hw]) (by rw [hu]) rfl
      (by rw [hS]) (by rw [← hρ]; exact Mt t)
    have qL0 : 0 ≤ q t * (((1 - a) * (1 + a - 2 * k * a) + 2 * k * a * w t) / Gamma (2 - a)) := by
      have v : 0 ≤ 1 + a - 2 * k * a := by
        have := mul_le_mul_of_nonneg_right k7 a0.le
        linarith
      exact mul_nonneg (F t).1.q0.le (div_nonneg (add_nonneg (mul_nonneg n0.le v)
        (mul_nonneg (mul_nonneg (by linarith) a0.le) (F t).2.2.2.2.le)) G0.le)
    rw [eW t]
    exact ⟨by linarith [(Mb t).2], by linarith [(Mb t).1, h.2]⟩
  have Wlo : ∀ t, 0.05 - 2 * (1 - b) ≤ W t := fun t => by linarith [(Wb t).1]
  have Whi : ∀ t, W t ≤ 2 * (1 - a) - 0.05 := fun t => by linarith [(Wb t).2]
  have cha : Continuous fun t => W t + (1 - a - w t) := by fun_prop
  have chb : Continuous fun t => W t + (1 - b - u t) := by fun_prop
  have eha : ∀ t, W t + (1 - a - w t) = 1 - a - (a - b) - w t
      + q t * (((1 - a) * (1 + a - 2 * k * a) + 2 * k * a * w t) / Gamma (2 - a)) - M t := by
    intro t; rw [eW t]; ring
  have ehb : ∀ t, W t + (1 - b - u t) = -a + (1 - u t)
      + q t * (((1 - a) * (1 + a - 2 * k * a) + 2 * k * a * w t) / Gamma (2 - a)) - M t := by
    intro t; rw [eW t]; ring
  have eMq : ∀ t, M t = (a - b) + (1 - a ^ 2) * Qp a b (dens φ) t / Gamma (2 - a)
      - ((a - b) * exp (k * a / (1 - a ^ 2) * ((1 - a ^ 2) * Qp a b (dens φ) t / Gamma (2 - a) - (a - b)))
        + (1 - a ^ 2) * Qp a b (dens φ) t / Gamma (2 - a)
          / exp (k * a / (1 - a ^ 2) * ((1 - a ^ 2) * Qp a b (dens φ) t / Gamma (2 - a) - (a - b)))) := by
    intro t
    have eS : S t = (1 - a ^ 2) * Qp a b (dens φ) t / Gamma (2 - a) := by rw [hS, hq]
    rw [← hρ, ← eS]; exact Mt t
  have A := Ha (fun t => W t + (1 - a - w t)) cha.measurable
    (fun t => ⟨φ, p, t, by rw [eha t, eMq t, hq, hw]⟩)
  have B := Hb (fun t => W t + (1 - b - u t)) chb.measurable
    (fun t => ⟨φ, p, t, by rw [ehb t, eMq t, hq, hw, hu]⟩)
  have mLa : Continuous fun t => 1 - a ^ 2 - a * r7La ξh (a - b) (W t + (1 - a - w t)) := by unfold r7La; fun_prop
  have mLb : Continuous fun t => 1 - b ^ 2 - b * r7Lb ηh (W t + (1 - b - u t)) := by unfold r7Lb; fun_prop
  have bKa : ∀ t, |1 - a ^ 2 - a * r7La ξh (a - b) (W t + (1 - a - w t))| ≤ 4 := by
    intro t
    obtain ⟨l', m'⟩ := A.1 t
    obtain ⟨x, hx⟩ : ∃ x, x = W t + (1 - a - w t) := ⟨_, rfl⟩
    rw [← hx] at l' m' ⊢
    have l : -1.4 ≤ x := by linarith
    have m : x ≤ 1.3 := by linarith
    have x1 : -1.4 ≤ ξh * x := by
      have := mul_le_mul_of_nonneg_left l (show 0 ≤ ξh by linarith)
      have := mul_le_mul_of_nonneg_right ξ1 (show (0:ℝ) ≤ 1.4 by norm_num)
      linarith
    have x2 : ξh * x ≤ 1.3 := by
      have := mul_le_mul_of_nonneg_left m (show 0 ≤ ξh by linarith)
      have := mul_le_mul_of_nonneg_right ξ1 (show (0:ℝ) ≤ 1.3 by norm_num)
      linarith
    have L1 : r7La ξh (a - b) x ≤ 2 := by
      unfold r7La; exact max_le (by linarith) (by linarith)
    have L0 : -1.3 ≤ r7La ξh (a - b) x := by
      unfold r7La; exact le_trans (by linarith) (le_max_right _ _)
    have p0 := mul_le_mul_of_nonneg_left L1 a0.le
    have p1 := mul_le_mul_of_nonneg_left L0 a0.le
    rw [abs_le]
    constructor <;> nlinarith only [p0, p1, s0, ha, ha']
  have bKb : ∀ t, |1 - b ^ 2 - b * r7Lb ηh (W t + (1 - b - u t))| ≤ 4 := by
    intro t
    obtain ⟨l', m'⟩ := B.1 t
    obtain ⟨x, hx⟩ : ∃ x, x = W t + (1 - b - u t) := ⟨_, rfl⟩
    rw [← hx] at l' m' ⊢
    have l : -0.78 ≤ x := by linarith
    have m : x ≤ 0.7 := by linarith
    have M0 : 0 ≤ max (-x) 0 := le_max_right _ _
    have M1 : max (-x) 0 ≤ 0.78 := max_le (by linarith) (by norm_num)
    have L0 : 0 ≤ r7Lb ηh x := by unfold r7Lb; have := mul_nonneg η0 M0; linarith
    have L1 : r7Lb ηh x ≤ 2 := by
      unfold r7Lb; have := mul_le_mul η1 M1 M0 (by norm_num : (0:ℝ) ≤ 1.19); linarith
    have p0 := mul_nonneg hb.le L0
    have p1 := mul_le_mul (show b ≤ 0.6 by linarith) L1 L0 (by norm_num)
    have b2 : b ^ 2 ≤ 1 := pow_le_one₀ hb.le (by linarith)
    have := sq_nonneg b
    rw [abs_le]
    constructor <;> linarith
  have J : ∀ t, 2 * (a - b) + W t + 2 * R t = (a - b) * E t + S t / E t := by
    intro t
    have e : W t = S t - (a - b) - M t - 2 * R t := by rw [hW]
    have em : M t = (a - b) + S t - ((a - b) * E t + S t / E t) := by rw [hM]
    linarith
  have ga : ∀ t, |(a - b) + (W t + (1 - a - w t)) / 2| ≤ 1 - 0.1 := by
    intro t
    obtain ⟨l, m⟩ := A.1 t
    rw [abs_le]; constructor <;> linarith only [l, m]
  have gb : ∀ t, |(W t + (1 - b - u t)) / 2| ≤ 1 - 0.1 := by
    intro t
    obtain ⟨l, m⟩ := B.1 t
    rw [abs_le]; constructor <;> linarith
  refine
    ⟨{ r := E, r' := R, W' := W
       Ka := fun t => 1 - a ^ 2 - a * r7La ξh (a - b) (W t + (1 - a - w t))
       Kb := fun t => 1 - b ^ 2 - b * r7Lb ηh (W t + (1 - b - u t))
       C := 4, ε := 0.05, δ := 0.1, ε0 := by norm_num, δ0 := by norm_num, cW := cW
       r0 := fun t => ⟨E0 t, ?_⟩
       dr := fun t => ?_
       br := fun t => (Rt t).trans (by norm_num)
       Wlo := Wlo
       Whi := Whi
       J0 := fun t => ?_
       ga := fun t => ?_
       gb := fun t => ?_
       CK := 4, mKa := mLa.measurable, mKb := mLb.measurable
       bKa := bKa, bKb := bKb
       Ha := ?_, Hb := ?_
       sign := fun t => ?_ }⟩
  · have e : E t = exp (ρ * (S t - (a - b))) := by rw [hE]
    rw [e]
    have h1 : ρ * (S t - (a - b)) ≤ 1 :=
      (mul_le_mul_of_nonneg_left (show S t - (a - b) ≤ 0.38 by linarith [(St t).2]) r0.le).trans (by linarith)
    exact (exp_le_exp.2 h1).trans (exp_one_lt_d9.le.trans (by norm_num))
  · have dq := (PQ_deriv hb hab hs p t).2.1
    rw [← hq, ← hw] at dq
    have dS : HasDerivAt S (S t * (1 - a - w t)) t := by
      have := (dq.const_mul (1 - a ^ 2)).div_const (Gamma (2 - a))
      rw [hS]
      exact this.congr_deriv (by ring)
    rw [hE, hR]
    exact ((dS.sub_const (a - b)).const_mul ρ).exp.congr_deriv (by ring)
  · rw [J t]
    exact add_pos_of_pos_of_nonneg (mul_pos (by linarith) (E0 t)) (div_nonneg (St t).1 (E0 t).le)
  · try simp only [← hu]
    try simp only [← hw]
    exact ga t
  · try simp only [← hu]
    try simp only [← hw]
    exact gb t
  · rw [← hw]
    exact A.2
  · rw [← hu]
    exact B.2
  · intro S' Js'
    have eS : S' = S t := by simp only [S', hS, hq]
    have eJ : Js' = (a - b) * E t + S t / E t := by simp only [Js', eS]
    have z : 2 * (a - b) + W t + 2 * R t - Js' = 0 := by rw [eJ, J t]; ring
    rw [z]
    have eJ' : Js' = (a - b) + S t - M t := by
      have em : M t = (a - b) + S t - ((a - b) * E t + S t / E t) := by rw [hM]
      rw [eJ, em]; ring
    have eR : R t = ρ * S t * (1 - a - w t) := by rw [hR]
    have eSq : S t = (1 - a ^ 2) * q t / Gamma (2 - a) := by rw [hS]
    have q0 := (F t).1.q0
    -- choose the slopes of the two corrections
    obtain ⟨ξ, hξ, eLa⟩ : ∃ ξ, (ξ = 0.2 ∨ ξ = ξh) ∧
        r7La ξh (a - b) (W t + (1 - a - w t)) = 0.43 + 0.36 * (a - b) - ξ * (W t + (1 - a - w t)) := by
      unfold r7La
      rcases le_total (0.43 + 0.36 * (a - b) - 0.2 * (W t + (1 - a - w t)))
        (0.43 + 0.36 * (a - b) - ξh * (W t + (1 - a - w t))) with c | c
      · exact ⟨ξh, Or.inr rfl, max_eq_right c⟩
      · exact ⟨0.2, Or.inl rfl, max_eq_left c⟩
    obtain ⟨η, hη, eLb⟩ : ∃ η, (η = 0 ∨ η = ηh) ∧
        r7Lb ηh (W t + (1 - b - u t)) = 0.39 - η * (W t + (1 - b - u t)) := by
      unfold r7Lb
      rcases le_total 0 (W t + (1 - b - u t)) with c | c
      · exact ⟨0, Or.inl rfl, by rw [max_eq_right (by linarith)]; ring⟩
      · exact ⟨ηh, Or.inr rfl, by rw [max_eq_left (by linarith)]; ring⟩
    have main := sign a (a - b) (q t) (S t) (M t) (Gamma (2 - a)) (Gamma (2 - a) / Gamma (2 - b)) (w t) (1 - u t)
      (Pp a b (dens φ) t / q t) rfl rfl (F t).1 (by rw [← hρ]; exact Mt t) ξ η hξ hη
    have key := mul_pos main (div_pos (mul_pos a0 q0) G0)
    rw [eJ', eR, ← hq]
    refine lt_of_lt_of_eq key ?_
    rw [eLa, eLb, eha t, ehb t]
    have eab : (a - b) / a = 1 - b / a := by field_simp
    unfold r7E
    rw [eab, eSq, hρ]
    have := G0.ne'
    have := Gb0.ne'
    have := q0.ne'
    have := a0.ne'
    have := s0.ne'
    field_simp
    ring

/-- the ranges of the shifts for a given `k` (section 1) -/
lemma r7_core {a b : ℝ} (hb : 0 < b) (hab : b < a) (hs : a + b < 1) (h : 0.55 ≤ a) (h' : a ≤ 0.60)
    (h2 : 2 * a - 1 ≤ b) :
    ∀ k C Λm Δm : ℝ, 0 < k → k ≤ 0.7 → Λm + Δm ≤ 1.36 → 0 ≤ Δm →
      (1 - a) * (1 + a - 2 * k * a) / Gamma (2 - a) ≤ Λm → 2 * k * a / Gamma (2 - a) ≤ Δm →
      (∀ q w : ℝ, 0 < q → q ≤ 0.48 → q ^ (2.5:ℝ) ≤ w →
        q * ((1 - a) * (1 + a - 2 * k * a) / Gamma (2 - a)) + q * (2 * k * a / Gamma (2 - a)) * w - w ≤ C) →
      ∀ φ, Pr a b φ → ∀ s : ℝ, ∀ S M : ℝ, S = (1 - a ^ 2) * Qp a b (dens φ) s / Gamma (2 - a) →
        M = (a - b) + S - ((a - b) * exp (k * a / (1 - a ^ 2) * (S - (a - b)))
            + S / exp (k * a / (1 - a ^ 2) * (S - (a - b)))) →
        let qL := Qp a b (dens φ) s * (((1 - a) * (1 + a - 2 * k * a) + 2 * k * a * sl b (dens φ) s) / Gamma (2 - a))
        qL ≤ 0.66 ∧ Qp a b (dens φ) s ≤ 0.48
          ∧ -a + (a - b) - k * a / (1 - a ^ 2) * (a - b) ^ 2
              ≤ 2 * (a - b) + (1 - a - (a - b) - sl b (dens φ) s + qL - M)
          ∧ 2 * (a - b) + (1 - a - (a - b) - sl b (dens φ) s + qL - M) ≤ 1 - a + (a - b) + C
          ∧ -a - k * a / (1 - a ^ 2) * (a - b) ^ 2 ≤ -a + (1 - sl a (dens φ) s) + qL - M
          ∧ -a + (1 - sl a (dens φ) s) + qL - M ≤ 1 - a + C := by
  have ha' : a ≤ 0.6 := by linarith
  have a0 : 0 < a := by linarith
  have a1 : a < 1 := by linarith
  have n0 : 0 < 1 - a := by linarith
  have b1 : 0.1 ≤ b := by linarith
  have d0 : 0.1 ≤ a - b := by linarith
  have d1 : a - b ≤ 0.45 := by linarith
  have G := r8_Ga h ha'
  have G0 : 0 < Gamma (2 - a) := lt_of_lt_of_le (by norm_num) G.1
  have s0 : 0 < 1 - a ^ 2 := by nlinarith only [h, ha']
  intro k C Λm Δm k0 k7 summ Δm0 hΛ hΔ hC φ p s S M eS hM qL
  obtain ⟨F, w25, wu, w1, w0⟩ := r7_facts h ha' hb hab hs h2 p s M
  have q0 := F.q0
  have q1 := F.q1
  have u1 := (adm hb hab hs p s).u1
  have ρ0 : 0 < k * a / (1 - a ^ 2) := div_pos (mul_pos k0 a0) s0
  have r1 : k * a / (1 - a ^ 2) ≤ 0.66 := by
    rw [div_le_iff₀ s0]
    have := mul_le_mul_of_nonneg_right k7 a0.le
    nlinarith only [this, h, ha']
  have S1 : S ≤ 0.38 := by
    have := F.S1
    rw [eS]; linarith
  have S0 : 0 ≤ S := by rw [eS]; exact F.S0
  have Mb := r7_Mb (d := a - b) (by linarith) d1 S0 S1 ρ0 r1 hM
  have sh := r7_shift (d := a - b) (w := sl b (dens φ) s) (u := sl a (dens φ) s) (C := C) h ha' (by linarith) d1 q0 G0
    w0.le w1.le u1.le wu k0 eS S1 rfl r1 hM Mb.1 (hC _ _ q0 q1 w25)
  refine ⟨?_, q1, sh⟩
  have e : qL = Qp a b (dens φ) s * ((1 - a) * (1 + a - 2 * k * a) / Gamma (2 - a))
      + Qp a b (dens φ) s * (2 * k * a / Gamma (2 - a)) * sl b (dens φ) s := by simp only [qL]; ring
  have Δ0 : 0 ≤ 2 * k * a / Gamma (2 - a) := div_nonneg (mul_nonneg (by linarith) a0.le) G0.le
  have t1 := mul_le_mul_of_nonneg_left hΛ q0.le
  have t2 : Qp a b (dens φ) s * (2 * k * a / Gamma (2 - a)) * sl b (dens φ) s ≤ Qp a b (dens φ) s * Δm := by
    have := mul_le_mul (mul_le_mul_of_nonneg_left hΔ q0.le) w1.le w0.le (mul_nonneg q0.le Δm0)
    rwa [mul_one] at this
  have t3 := mul_le_mul q1 summ (show 0 ≤ Λm + Δm by
    have v : 0 ≤ 1 + a - 2 * k * a := by
      have := mul_le_mul_of_nonneg_right k7 a0.le
      linarith
    have : 0 ≤ Λm := le_trans (div_nonneg (mul_nonneg n0.le v) G0.le) hΛ
    linarith) (by norm_num : (0:ℝ) ≤ 0.48)
  linarith only [e, t1, t2, t3]

/-- the case `z ≤ .40` (sections 4-6) -/
lemma r7_small {a b : ℝ} (hb : 0 < b) (hab : b < a) (hs : a + b < 1) (h : 0.55 ≤ a) (h' : a ≤ 0.60)
    (h2 : 2 * a - 1 ≤ b) (z4 : (a - b) / a ≤ 0.4) : InjAt a b := by
  have ha' : a ≤ 0.6 := by linarith
  have a0 : 0 < a := by linarith
  have a1 : a < 1 := by linarith
  have n0 : 0 < 1 - a := by linarith
  have b1 : 0.1 ≤ b := by linarith
  have d0 : 0.1 ≤ a - b := by linarith
  have d1 : a - b ≤ 0.45 := by linarith
  have G := r8_Ga h ha'
  have G0 : 0 < Gamma (2 - a) := lt_of_lt_of_le (by norm_num) G.1
  have s0 : 0 < 1 - a ^ 2 := by nlinarith only [h, ha']
  -- the bounds for `qL(w) - w` at the three values of `k`
  have Λd : ∀ k Λm Δm : ℝ, 0 ≤ k → (1 - a) * (1 + a - 2 * k * a) ≤ Λm * 0.884 → 2 * k * a ≤ Δm * 0.884 →
      0 ≤ (1 - a) * (1 + a - 2 * k * a) → (1 - a) * (1 + a - 2 * k * a) / Gamma (2 - a) ≤ Λm
        ∧ 2 * k * a / Gamma (2 - a) ≤ Δm := by
    intro k Λm Δm k0 h1 h3 h4
    have L0 : 0 ≤ Λm := by linarith
    have D0 : 0 ≤ Δm := by
      have := mul_nonneg (mul_nonneg (show 0 ≤ 2 * k by linarith) a0.le) (zero_le_one' ℝ)
      linarith
    constructor
    · rw [div_le_iff₀ G0]; exact h1.trans (mul_le_mul_of_nonneg_left G.1 L0)
    · rw [div_le_iff₀ G0]; exact h3.trans (mul_le_mul_of_nonneg_left G.1 D0)
  have L2 := Λd 0.2 0.68 0.272 (by norm_num)
    (by nlinarith only [h, ha', mul_nonneg (sub_nonneg.2 h) (sub_nonneg.2 ha')]) (by linarith)
    (mul_nonneg n0.le (by linarith))
  have L35 := Λd 0.35 0.6 0.476 (by norm_num)
    (by nlinarith only [h, ha', mul_nonneg (sub_nonneg.2 h) (sub_nonneg.2 ha')]) (by linarith)
    (mul_nonneg n0.le (by linarith))
  have L7 := Λd 0.7 0.4 0.951 (by norm_num)
    (by nlinarith only [h, ha', mul_nonneg (sub_nonneg.2 h) (sub_nonneg.2 ha')]) (by linarith)
    (mul_nonneg n0.le (by linarith))
  have C2 : ∀ q w : ℝ, 0 < q → q ≤ 0.48 → q ^ (2.5:ℝ) ≤ w →
      q * ((1 - a) * (1 + a - 2 * 0.2 * a) / Gamma (2 - a)) + q * (2 * 0.2 * a / Gamma (2 - a)) * w - w ≤ 0.21 := by
    intro q w q0 q1 w25
    have pw := r7_pows (q0 := 0.47) (p15 := 0.3222) (p25 := 0.1515) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num)
    exact r7_qLw (A := 0.68) (B := 0.86) q0 q1 w25 L2.1 (div_nonneg (by linarith) G0.le) (by linarith [L2.2])
      (by norm_num) (by norm_num) pw.1 pw.2 (by norm_num) (by norm_num)
  have C35 : ∀ q w : ℝ, 0 < q → q ≤ 0.48 → q ^ (2.5:ℝ) ≤ w →
      q * ((1 - a) * (1 + a - 2 * 0.35 * a) / Gamma (2 - a)) + q * (2 * 0.35 * a / Gamma (2 - a)) * w - w ≤ 0.17 := by
    intro q w q0 q1 w25
    have pw := r7_pows (q0 := 0.46) (p15 := 0.31198) (p25 := 0.1436) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num)
    exact r7_qLw (A := 0.6) (B := 0.77) q0 q1 w25 L35.1 (div_nonneg (by linarith) G0.le) (by linarith [L35.2])
      (by norm_num) (by norm_num) pw.1 pw.2 (by norm_num) (by norm_num)
  have C7 : ∀ q w : ℝ, 0 < q → q ≤ 0.48 → q ^ (2.5:ℝ) ≤ w →
      q * ((1 - a) * (1 + a - 2 * 0.7 * a) / Gamma (2 - a)) + q * (2 * 0.7 * a / Gamma (2 - a)) * w - w ≤ 0.12 := by
    intro q w q0 q1 w25
    have pw := r7_pows (q0 := 0.445) (p15 := 0.2968) (p25 := 0.1322) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num)
    exact r7_qLw (A := 0.4) (B := 0.54) q0 q1 w25 L7.1 (div_nonneg (by linarith) G0.le) (by linarith [L7.2])
      (by norm_num) (by norm_num) pw.1 pw.2 (by norm_num) (by norm_num)
  have d24 : a - b ≤ 0.24 := by
    rw [div_le_iff₀ a0] at z4; linarith
  have b33 : 0.33 ≤ b := by rw [div_le_iff₀ a0] at z4; linarith
  have small : ∀ k C Λm Δm : ℝ, 0 < k → k ≤ 0.35 → C ≤ 0.21 → Λm + Δm ≤ 1.36 → 0 ≤ Δm →
      (1 - a) * (1 + a - 2 * k * a) / Gamma (2 - a) ≤ Λm → 2 * k * a / Gamma (2 - a) ≤ Δm →
      (∀ q w : ℝ, 0 < q → q ≤ 0.48 → q ^ (2.5:ℝ) ≤ w →
        q * ((1 - a) * (1 + a - 2 * k * a) / Gamma (2 - a)) + q * (2 * k * a / Gamma (2 - a)) * w - w ≤ C) →
      (k = 0.2 ∧ (a - b) / a ≤ 0.25) ∨ (k = 0.35 ∧ 0.25 ≤ (a - b) / a) → InjAt a b := by
    intro k C Λm Δm k0 k35 C1 summ Δm0 hΛ hΔ hC hk
    have c := r7_core hb hab hs h h' h2 k C Λm Δm k0 (by linarith) summ Δm0 hΛ hΔ hC
    have ρ33 : k * a / (1 - a ^ 2) ≤ 0.33 := by
      rw [div_le_iff₀ s0]
      have := mul_le_mul_of_nonneg_right k35 a0.le
      nlinarith only [this, h, ha']
    have ρd : k * a / (1 - a ^ 2) * (a - b) ^ 2 ≤ 0.02 := by
      have s : (a - b) ^ 2 ≤ 0.24 ^ 2 := pow_le_pow_left₀ (by linarith) d24 2
      exact (mul_le_mul ρ33 s (sq_nonneg _) (by norm_num)).trans (by norm_num)
    refine r7_gen (k := k) (ξh := 0.89) (ηh := 1) h ha' h2 hb hab hs k0 (by linarith) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) ?_ ?_ ?_ ?_
    · intro φ p t q w u S M G' eq ew eu eG eS eM
      subst eq ew eu eG
      have x := c φ p t S M eS eM
      exact ⟨x.2.1, x.1⟩
    · intro h' mh hh
      have rg : ∀ t, -0.25 ≤ (a - b) + h' t / 2 ∧ (a - b) + h' t / 2 ≤ 0.46 := by
        intro t
        obtain ⟨φ, p, s, e⟩ := hh t
        have x := c φ p s _ _ rfl rfl
        simp only at x
        rw [← e] at x
        exact ⟨by linarith only [x.2.2.1, ρd, h2, hs, d0, ha'], by linarith only [x.2.2.2.1, C1, d24, h]⟩
      refine ⟨fun t => ⟨(rg t).1, by linarith only [(rg t).2]⟩, ?_⟩
      exact r7_SLa h ha' d0 d1 (by norm_num) (by norm_num) (by norm_num)
        (fun γ g1 g2 => r7_claimA1 h ha' d0 d24 g1 g2) mh (fun t => (rg t).1) (fun t => (rg t).2)
    · intro h' mh hh
      have rg : ∀ t, -0.32 ≤ h' t / 2 ∧ h' t / 2 ≤ 0.34 := by
        intro t
        obtain ⟨φ, p, s, e⟩ := hh t
        have x := c φ p s _ _ rfl rfl
        simp only at x
        rw [← e] at x
        exact ⟨by linarith only [x.2.2.2.2.1, ρd, ha'], by linarith only [x.2.2.2.2.2, C1, h]⟩
      refine ⟨fun t => ⟨by linarith only [(rg t).1], by linarith only [(rg t).2]⟩, ?_⟩
      exact r7_SLb b1 (by linarith) (by norm_num) (by norm_num) (by norm_num) le_rfl
        (fun γ g1 g2 => r7_claimB1 b33 (by linarith) g1 g2) mh (fun t => (rg t).1) (fun t => (rg t).2)
    · intro a'' d q S M G' r w g τ _ ed F hM ξ η hξ hη
      subst ed
      have z0 : 2 / 11 ≤ (a - b) / a := by
        rw [le_div_iff₀ a0]; linarith
      have az : a * (2 - (a - b) / a) ≤ 1 := by
        have e : a * (2 - (a - b) / a) = a + b := by field_simp; ring
        rw [e]; linarith
      exact r7_sign_small ⟨F, z0, z4, az, hM⟩ hk hξ hη
  rcases le_total ((a - b) / a) 0.25 with z25 | z25
  · exact small 0.2 0.21 0.68 0.272 (by norm_num) (by norm_num) le_rfl (by norm_num) (by norm_num) L2.1 L2.2 C2
      (Or.inl ⟨rfl, z25⟩)
  · exact small 0.35 0.17 0.6 0.476 (by norm_num) le_rfl (by norm_num) (by norm_num) (by norm_num) L35.1 L35.2 C35
      (Or.inr ⟨rfl, z25⟩)

/-- the case `z ≥ .40` (sections 2, 3) -/
lemma r7_big {a b : ℝ} (hb : 0 < b) (hab : b < a) (hs : a + b < 1) (h : 0.55 ≤ a) (h' : a ≤ 0.60)
    (h2 : 2 * a - 1 ≤ b) (z4 : 0.4 < (a - b) / a) : InjAt a b := by
  have ha' : a ≤ 0.6 := by linarith
  have a0 : 0 < a := by linarith
  have a1 : a < 1 := by linarith
  have n0 : 0 < 1 - a := by linarith
  have b1 : 0.1 ≤ b := by linarith
  have d0 : 0.1 ≤ a - b := by linarith
  have d1 : a - b ≤ 0.45 := by linarith
  have G := r8_Ga h ha'
  have G0 : 0 < Gamma (2 - a) := lt_of_lt_of_le (by norm_num) G.1
  have s0 : 0 < 1 - a ^ 2 := by nlinarith only [h, ha']
  -- the bounds for `qL(w) - w` at the three values of `k`
  have Λd : ∀ k Λm Δm : ℝ, 0 ≤ k → (1 - a) * (1 + a - 2 * k * a) ≤ Λm * 0.884 → 2 * k * a ≤ Δm * 0.884 →
      0 ≤ (1 - a) * (1 + a - 2 * k * a) → (1 - a) * (1 + a - 2 * k * a) / Gamma (2 - a) ≤ Λm
        ∧ 2 * k * a / Gamma (2 - a) ≤ Δm := by
    intro k Λm Δm k0 h1 h3 h4
    have L0 : 0 ≤ Λm := by linarith
    have D0 : 0 ≤ Δm := by
      have := mul_nonneg (mul_nonneg (show 0 ≤ 2 * k by linarith) a0.le) (zero_le_one' ℝ)
      linarith
    constructor
    · rw [div_le_iff₀ G0]; exact h1.trans (mul_le_mul_of_nonneg_left G.1 L0)
    · rw [div_le_iff₀ G0]; exact h3.trans (mul_le_mul_of_nonneg_left G.1 D0)
  have L2 := Λd 0.2 0.68 0.272 (by norm_num)
    (by nlinarith only [h, ha', mul_nonneg (sub_nonneg.2 h) (sub_nonneg.2 ha')]) (by linarith)
    (mul_nonneg n0.le (by linarith))
  have L35 := Λd 0.35 0.6 0.476 (by norm_num)
    (by nlinarith only [h, ha', mul_nonneg (sub_nonneg.2 h) (sub_nonneg.2 ha')]) (by linarith)
    (mul_nonneg n0.le (by linarith))
  have L7 := Λd 0.7 0.4 0.951 (by norm_num)
    (by nlinarith only [h, ha', mul_nonneg (sub_nonneg.2 h) (sub_nonneg.2 ha')]) (by linarith)
    (mul_nonneg n0.le (by linarith))
  have C2 : ∀ q w : ℝ, 0 < q → q ≤ 0.48 → q ^ (2.5:ℝ) ≤ w →
      q * ((1 - a) * (1 + a - 2 * 0.2 * a) / Gamma (2 - a)) + q * (2 * 0.2 * a / Gamma (2 - a)) * w - w ≤ 0.21 := by
    intro q w q0 q1 w25
    have pw := r7_pows (q0 := 0.47) (p15 := 0.3222) (p25 := 0.1515) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num)
    exact r7_qLw (A := 0.68) (B := 0.86) q0 q1 w25 L2.1 (div_nonneg (by linarith) G0.le) (by linarith [L2.2])
      (by norm_num) (by norm_num) pw.1 pw.2 (by norm_num) (by norm_num)
  have C35 : ∀ q w : ℝ, 0 < q → q ≤ 0.48 → q ^ (2.5:ℝ) ≤ w →
      q * ((1 - a) * (1 + a - 2 * 0.35 * a) / Gamma (2 - a)) + q * (2 * 0.35 * a / Gamma (2 - a)) * w - w ≤ 0.17 := by
    intro q w q0 q1 w25
    have pw := r7_pows (q0 := 0.46) (p15 := 0.31198) (p25 := 0.1436) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num)
    exact r7_qLw (A := 0.6) (B := 0.77) q0 q1 w25 L35.1 (div_nonneg (by linarith) G0.le) (by linarith [L35.2])
      (by norm_num) (by norm_num) pw.1 pw.2 (by norm_num) (by norm_num)
  have C7 : ∀ q w : ℝ, 0 < q → q ≤ 0.48 → q ^ (2.5:ℝ) ≤ w →
      q * ((1 - a) * (1 + a - 2 * 0.7 * a) / Gamma (2 - a)) + q * (2 * 0.7 * a / Gamma (2 - a)) * w - w ≤ 0.12 := by
    intro q w q0 q1 w25
    have pw := r7_pows (q0 := 0.445) (p15 := 0.2968) (p25 := 0.1322) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num)
    exact r7_qLw (A := 0.4) (B := 0.54) q0 q1 w25 L7.1 (div_nonneg (by linarith) G0.le) (by linarith [L7.2])
      (by norm_num) (by norm_num) pw.1 pw.2 (by norm_num) (by norm_num)
  have d22 : 0.22 ≤ a - b := by rw [lt_div_iff₀ a0] at z4; linarith
  have c := r7_core hb hab hs h h' h2 0.7 0.12 0.4 0.951 (by norm_num) le_rfl (by norm_num) (by norm_num) L7.1 L7.2 C7
  have ρ66 : 0.7 * a / (1 - a ^ 2) ≤ 0.66 := by
    rw [div_le_iff₀ s0]; nlinarith only [h, ha']
  refine r7_gen (k := 0.7) (ξh := 0.99) (ηh := 1.19) h ha' h2 hb hab hs (by norm_num) le_rfl (by norm_num)
    (by norm_num) (by norm_num) le_rfl ?_ ?_ ?_ ?_
  · intro φ p t q w u S M G' eq ew eu eG eS eM
    subst eq ew eu eG
    have x := c φ p t S M eS eM
    exact ⟨x.2.1, x.1⟩
  · intro h' mh hh
    have rg : ∀ t, -0.25 ≤ (a - b) + h' t / 2 ∧ (a - b) + h' t / 2 ≤ 0.51 := by
      intro t
      obtain ⟨φ, p, s, e⟩ := hh t
      have x := c φ p s _ _ rfl rfl
      simp only at x
      rw [← e] at x
      have da : 2 * a - 1 ≤ a - b := by linarith
      have ρd : 0.7 * a / (1 - a ^ 2) * (a - b) ^ 2 ≤ 0.66 * (a - b) ^ 2 :=
        mul_le_mul_of_nonneg_right ρ66 (sq_nonneg _)
      have q : 0.66 * (a - b) ^ 2 ≤ (a - b) / 2 - 0.0 := by
        have := mul_le_mul_of_nonneg_left d1 (show 0 ≤ a - b by linarith)
        nlinarith only [this, d0]
      exact ⟨by linarith only [x.2.2.1, ρd, q, h2, hs], by linarith only [x.2.2.2.1, d1, h]⟩
    refine ⟨fun t => ⟨(rg t).1, by linarith only [(rg t).2]⟩, ?_⟩
    exact r7_SLa h ha' d0 d1 (by norm_num) (by norm_num) le_rfl
      (fun γ g1 g2 => r7_claimA2 h ha' d22 d1 g1 g2) mh (fun t => (rg t).1) (fun t => (rg t).2)
  · intro h' mh hh
    have rg : ∀ t, -0.38 ≤ h' t / 2 ∧ h' t / 2 ≤ 0.31 := by
      intro t
      obtain ⟨φ, p, s, e⟩ := hh t
      have x := c φ p s _ _ rfl rfl
      simp only at x
      rw [← e] at x
      have ρd : 0.7 * a / (1 - a ^ 2) * (a - b) ^ 2 ≤ 0.66 * 0.45 ^ 2 :=
        mul_le_mul ρ66 (pow_le_pow_left₀ (by linarith) d1 2) (sq_nonneg _) (by norm_num)
      exact ⟨by linarith only [x.2.2.2.2.1, ρd, ha'], by linarith only [x.2.2.2.2.2, h]⟩
    refine ⟨fun t => ⟨by linarith only [(rg t).1], by linarith only [(rg t).2]⟩, ?_⟩
    exact r7_SLb b1 (by linarith) (by norm_num) (by norm_num) le_rfl (by norm_num)
      (fun γ g1 g2 => r7_claimB2 b1 (by linarith) g1 g2) mh (fun t => (rg t).1) (fun t => (rg t).2)
  · intro a'' d q S M G' r w g τ _ ed F hM ξ η hξ hη
    subst ed
    exact r7_sign_big F hM z4.le hξ hη

theorem R7 {a b : ℝ} (hb : 0 < b) (hab : b < a) (hs : a + b < 1) (h : 0.55 ≤ a) (h' : a ≤ 0.60)
    (h2 : 2 * a - 1 ≤ b) : InjAt a b := by
  rcases le_or_gt ((a - b) / a) 0.4 with z4 | z4
  · exact r7_small hb hab hs h h' h2 z4
  · exact r7_big hb hab hs h h' h2 z4

end
end Smol1
