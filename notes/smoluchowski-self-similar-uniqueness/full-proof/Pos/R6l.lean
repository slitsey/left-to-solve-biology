import Pos.R6k
import Pos.Pass3

/-! `R6` reduced to one pointwise statement: the multiplier and all regularity fields of `Mult9`.
This is a conditional lemma, not `R6`: the hypothesis `H` (ranges of `γ` and the sign) is open. -/

open Real MeasureTheory

set_option linter.all false

namespace Smol1

theorem r6_of_pointwise {a b : ℝ} (ha : 0.6 ≤ a) (ha' : a < 2 / 3) (h2 : 2 * a - 1 ≤ b) (hb : 0 < b)
    (hab : b < a) (hs : a + b < 1)
    (H : ∀ φ, Pr a b φ → ∀ t q w g P S M h k : ℝ, q = Qp a b (dens φ) t → w = sl b (dens φ) t →
      g = 1 - sl a (dens φ) t → P = Pp a b (dens φ) t → S = (1 - a ^ 2) * q / Gamma (2 - a) →
      M = (a - b) + S - ((a - b) * exp (0.75 * a / (1 - a ^ 2) * (S - (a - b)))
            + S / exp (0.75 * a / (1 - a ^ 2) * (S - (a - b)))) →
      h = S - (a - b) - M - 2 * (0.75 * a / (1 - a ^ 2) * S * (1 - a - w)) + (1 - a - w) →
      k = h - (1 - a - w) + (g - b) →
      (-0.25 ≤ (a - b) + h / 2 ∧ (a - b) + h / 2 ≤ 0.255 + (a - b) / 2) ∧
      (-0.4 ≤ k / 2 ∧ k / 2 ≤ 0.255) ∧
      0 < Gamma (2 - a) * M / (a * q) + 0.75 * (1 - a - w) - r6LA (a - b) h
          + Gamma (2 - a) / Gamma (2 - b) * (P / q) * ((1 - b ^ 2 - b * r6LB k) / a)) :
    InjAt a b := by
  have ha2 : a ≤ 2 / 3 := ha'.le
  refine inj9 hb hab hs fun φ p => ?_
  obtain ⟨bl, bu, dl, du, dn, _, _, _⟩ := r6_geo ha ha2 h2 hab hs
  have a0 : (0:ℝ) < a := by linarith
  have s0 : 0 < 1 - a ^ 2 := by nlinarith only [ha, ha']
  have G := r6_Ga ha ha2
  have G0 : 0 < Gamma (2 - a) := lt_of_lt_of_le (by norm_num) G.1
  have Gb0 : 0 < Gamma (2 - b) := lt_of_lt_of_le (exp_pos _) (r6_Gb bl bu)
  obtain ⟨ρ, hρ⟩ : ∃ ρ, ρ = 0.75 * a / (1 - a ^ 2) := ⟨_, rfl⟩
  have r0 : 0.7 ≤ ρ := by rw [hρ, le_div_iff₀ s0]; nlinarith only [ha]
  have r1 : ρ ≤ 0.9 := by rw [hρ, div_le_iff₀ s0]; nlinarith only [ha, ha']
  have rn : 2 * ρ * (1 - a) ≤ 1 := by
    have e : 2 * ρ * (1 - a) = 1.5 * a / (1 + a) := by
      have : 1 + a ≠ 0 := by linarith
      rw [hρ]; field_simp; ring
    rw [e, div_le_one (by linarith)]; linarith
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
  have pt : ∀ t, 0 < q t ∧ q t ≤ 0.46 ∧ 0 < w t ∧ w t < 1 ∧ u t < 1 ∧ 0 < u t := by
    intro t
    have A := adm hb hab hs p t
    rw [hq, hw, hu]
    exact ⟨A.Q0, r6_Q46 hb hab hs p t ha ha2, A.w0, lt_of_le_of_lt A.wu A.u1, A.u1, lt_of_lt_of_le A.w0 A.wu⟩
  have St : ∀ t, 0 ≤ S t ∧ S t ≤ 0.34 := by
    intro t
    have h := r6_S ha ha2 (pt t).1.le
    have e : S t = (1 - a ^ 2) * q t / Gamma (2 - a) := by rw [hS]
    rw [← e] at h
    exact ⟨h.1, h.2.1.trans (by linarith [(pt t).2.1])⟩
  have Mt' : ∀ t, 0 ≤ M t ∧ M t ≤ 0.144 := by
    intro t
    have h := r6_S ha ha2 (pt t).1.le
    have e : S t = (1 - a ^ 2) * q t / Gamma (2 - a) := by rw [hS]
    rw [← e] at h
    have m := r6_Mf (d := a - b) (q := q t) (S := S t) ha ha2 dl du (pt t).2.1 h.1 h.2.1 hρ
    have em : M t = (a - b) + S t - ((a - b) * exp (ρ * (S t - (a - b))) + S t / exp (ρ * (S t - (a - b)))) := by
      rw [hM, hE]
    rw [← em] at m
    exact ⟨le_trans (mul_nonneg (mul_nonneg (by norm_num) (by linarith [(pt t).2.1])) (sq_nonneg _)) m.2, m.1⟩
  have Rt : ∀ t, |R t| ≤ 0.4 := by
    intro t
    have h1 : |1 - a - w t| ≤ 1 := by
      rw [abs_le]; constructor <;> linarith [(pt t).2.2.1, (pt t).2.2.2.1]
    have h3 : 0 ≤ ρ * S t := mul_nonneg (by linarith) (St t).1
    have h4 : ρ * S t ≤ 0.4 := (mul_le_mul r1 (St t).2 (St t).1 (by norm_num)).trans (by norm_num)
    have e : R t = ρ * S t * (1 - a - w t) := by rw [hR]
    rw [e, abs_mul, abs_of_nonneg h3]
    exact (mul_le_mul h4 h1 (abs_nonneg _) (by norm_num)).trans (by norm_num)
  have Wlo : ∀ t, -0.6 ≤ W t := by
    intro t
    have n0 : 0 ≤ 1 - 2 * ρ * (1 - a - w t) := by
      have := mul_nonneg (show 0 ≤ 2 * ρ by linarith) (pt t).2.2.1.le
      linear_combination rn + this
    have e : W t = S t * (1 - 2 * ρ * (1 - a - w t)) - (a - b) - M t := by rw [hW, hR]; ring
    have := mul_nonneg (St t).1 n0
    linarith [(Mt' t).2]
  have Whi : ∀ t, W t ≤ 0.6 := by
    intro t
    have n1 : 1 - 2 * ρ * (1 - a - w t) ≤ 2.2 := by
      have h1 : 2 * ρ * (w t - (1 - a)) ≤ 1.8 * (2 / 3) :=
        (mul_le_mul_of_nonneg_left (show w t - (1 - a) ≤ 2 / 3 by linarith [(pt t).2.2.2.1]) (by linarith)).trans
          (by linarith)
      linear_combination h1
    have e : W t = S t * (1 - 2 * ρ * (1 - a - w t)) - (a - b) - M t := by rw [hW, hR]; ring
    have := mul_le_mul_of_nonneg_left n1 (St t).1
    linarith [(Mt' t).1, (St t).2]
  have Ht := fun t => H φ p t (q t) (w t) (1 - u t) (Pp a b (dens φ) t) (S t) (M t)
    (W t + (1 - a - w t)) (W t + (1 - b - u t)) (by rw [hq]) (by rw [hw]) (by rw [hu]) rfl (by rw [hS])
    (by rw [hM, hE, hρ]) (by rw [hW, hR, hρ]) (by ring)
  have cha : Continuous fun t => W t + (1 - a - w t) := by fun_prop
  have chb : Continuous fun t => W t + (1 - b - u t) := by fun_prop
  have mLa : Continuous fun t => (1 - a ^ 2) - a * r6LA (a - b) (W t + (1 - a - w t)) := by unfold r6LA; fun_prop
  have mLb : Continuous fun t => (1 - b ^ 2) - b * r6LB (W t + (1 - b - u t)) := by unfold r6LB; fun_prop
  have bKa : ∀ t, |(1 - a ^ 2) - a * r6LA (a - b) (W t + (1 - a - w t))| ≤ 4 := by
    intro t
    have l := (Ht t).1.1
    have m := (Ht t).1.2
    have m0 : 0 ≤ max 0 (a - b - 1 / 3) := le_max_left _ _
    have m1 : max 0 (a - b - 1 / 3) ≤ 0.1 := max_le (by norm_num) (by linarith)
    obtain ⟨x, hx⟩ : ∃ x, x = W t + (1 - a - w t) := ⟨_, rfl⟩
    rw [← hx] at l m ⊢
    have n1 : max (-(0.2 * x)) (-(0.97 * x)) ≤ 1.5 := max_le (by linarith) (by linarith)
    have n0 : -0.2 ≤ max (-(0.2 * x)) (-(0.97 * x)) := le_trans (by linarith) (le_max_left _ _)
    have L0 : 0 ≤ r6LA (a - b) x := by unfold r6LA; linarith
    have L1 : r6LA (a - b) x ≤ 3 := by unfold r6LA; linarith
    have p0 := mul_nonneg a0.le L0
    have p1 : a * r6LA (a - b) x ≤ 1 * 3 := mul_le_mul (by linarith) L1 L0 zero_le_one
    rw [abs_le]
    constructor <;> nlinarith only [p0, p1, s0, sq_nonneg a]
  have bKb : ∀ t, |(1 - b ^ 2) - b * r6LB (W t + (1 - b - u t))| ≤ 4 := by
    intro t
    have l := (Ht t).2.1.1
    have m := (Ht t).2.1.2
    obtain ⟨x, hx⟩ : ∃ x, x = W t + (1 - b - u t) := ⟨_, rfl⟩
    rw [← hx] at l m ⊢
    have L0 : 0 ≤ r6LB x := le_trans (by norm_num) (le_max_left _ _)
    have L1 : r6LB x ≤ 3 := max_le (by norm_num) (max_le (by linarith) (by linarith))
    have p0 := mul_nonneg hb.le L0
    have p1 : b * r6LB x ≤ 1 * 3 := mul_le_mul (by linarith) L1 L0 zero_le_one
    have b1 : b ^ 2 ≤ 1 := pow_le_one₀ hb.le (by linarith)
    rw [abs_le]
    constructor <;> nlinarith only [p0, p1, b1, sq_nonneg b]
  have Js : ∀ t, (a - b) * E t + (1 - a ^ 2) * q t / Gamma (2 - a) / E t = (a - b) * E t + S t / E t := by
    intro t; rw [hS]
  refine
    ⟨{ r := E, r' := R, W' := W
       Ka := fun t => (1 - a ^ 2) - a * r6LA (a - b) (W t + (1 - a - w t))
       Kb := fun t => (1 - b ^ 2) - b * r6LB (W t + (1 - b - u t))
       C := 4, ε := 0.05, δ := 0.4, ε0 := by norm_num, δ0 := by norm_num, cW := cW
       r0 := fun t => ⟨E0 t, ?_⟩
       dr := fun t => ?_
       br := fun t => (Rt t).trans (by norm_num)
       Wlo := fun t => by linarith [Wlo t]
       Whi := fun t => by linarith [Whi t]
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
      (mul_le_mul_of_nonneg_left (show S t - (a - b) ≤ 0.2 by linarith [(St t).2]) (by linarith)).trans (by linarith)
    exact (exp_le_exp.2 h1).trans (exp_one_lt_d9.le.trans (by norm_num))
  · have dq := (PQ_deriv hb hab hs p t).2.1
    rw [← hq, ← hw] at dq
    have dS : HasDerivAt S (S t * (1 - a - w t)) t := by
      have := (dq.const_mul (1 - a ^ 2)).div_const (Gamma (2 - a))
      rw [hS]
      exact this.congr_deriv (by ring)
    rw [hE, hR]
    exact ((dS.sub_const (a - b)).const_mul ρ).exp.congr_deriv (by ring)
  · have e : W t = S t - (a - b) - M t - 2 * R t := by rw [hW]
    have em : M t = (a - b) + S t - ((a - b) * E t + S t / E t) := by rw [hM]
    have p1 : 0 < (a - b) * E t := mul_pos (by linarith) (E0 t)
    have p2 : 0 ≤ S t / E t := div_nonneg (St t).1 (E0 t).le
    linarith
  · have l := (Ht t).1.1
    have m := (Ht t).1.2
    try simp only [← hu]
    try simp only [← hw]
    rw [abs_le]; constructor <;> linarith
  · have l := (Ht t).2.1.1
    have m := (Ht t).2.1.2

    try simp only [← hu]
    try simp only [← hw]
    rw [abs_le]; constructor <;> linarith
  · rw [← hw]
    exact r6_SLa ha ha2 dl du cha (fun t => (Ht t).1.1) (fun t => (Ht t).1.2)
  · rw [← hu]
    exact r6_SLb bl bu chb (fun t => (Ht t).2.1.1) (fun t => (Ht t).2.1.2)
  · intro S' Js'
    have eS : S' = S t := by simp only [S', hS, hq]
    have eJ : Js' = (a - b) * E t + S t / E t := by simp only [Js', eS]
    have em : M t = (a - b) + S t - ((a - b) * E t + S t / E t) := by rw [hM]
    have e : W t = S t - (a - b) - M t - 2 * R t := by rw [hW]
    have z : 2 * (a - b) + W t + 2 * R t - Js' = 0 := by rw [eJ]; linarith
    rw [z]
    have main := (Ht t).2.2
    have q0 := (pt t).1
    have eR : R t = ρ * S t * (1 - a - w t) := by rw [hR]
    have eSq : S t = (1 - a ^ 2) * q t / Gamma (2 - a) := by rw [hS]
    have k := mul_pos main (div_pos (mul_pos a0 q0) G0)
    have eJ' : Js' = (a - b) + S t - M t := by rw [eJ, em]; ring
    have eρ : ρ * (1 - a ^ 2) = 0.75 * a := by rw [hρ, div_mul_cancel₀ _ s0.ne']
    rw [eJ', eR, ← hq]
    refine lt_of_lt_of_eq k ?_
    rw [eSq]
    have eρ' : ρ = 0.75 * a / (1 - a ^ 2) := hρ
    rw [eρ']
    have := G0.ne'
    have := Gb0.ne'
    have := q0.ne'
    have := a0.ne'
    have := s0.ne'
    field_simp
    ring

end Smol1
