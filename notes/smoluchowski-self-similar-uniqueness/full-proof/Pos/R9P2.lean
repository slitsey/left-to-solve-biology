import Pos.R9P1b
/-! R9.2 and (5): the weight with `Delta = .60 q (d-n)` and the sign on one profile. -/
open MeasureTheory Set Filter Topology Real Bio.smoluchowski_self_similar_uniqueness
namespace Smol1
noncomputable section

/-- the paper's weight change `Delta = .60 q (d-n)` -/
def r9D2 (a b q : ℝ) : ℝ := 0.60 * q * ((a - b) - (1 - a))
def r9W2 (a b q w : ℝ) : ℝ := r9Js a b q + r9D2 a b q - 2 * (a - b) - r9X a q * (1 - a - w)

/-- the sign (5), multiplied by `q a / G_a` -/
def R9S2 : Prop := ∀ a b q τ u w : ℝ, 0.6 ≤ a → a ≤ 2/3 → 0 < b → b ≤ 2 * a - 1 → 0 < q → q ≤ r6Z a → 0 < τ →
  0 < w → w ≤ u → u < 1 → r9T1 a b q ≤ τ → r9T0 a b q * (1 - w) ^ (1 + 3 * (a - b)) ≤ (1 - u) * τ →
  w ≤ q ^ ((a - b) / a) * (τ - (1 - (a - b) / a) * ((1 - u) * τ)) →
  q / ((3.2:ℝ) ^ (1 - a) - q) * (1 - w) ≤ 1 - u →
  0 < r9Ka a (a - b) (r9W2 a b q w + (1 - a - w)) * q / Gamma (2 - a)
    + r9Kb b (r9W2 a b q w + (1 - b - u)) * (q * τ) / Gamma (2 - b) + (a - b) - r9Js a b q + r9X a q * (1 - a - w) / 2
    - r9D2 a b q ^ 2 / (2 * (r9Js a b q + r9D2 a b q))

theorem r9p_of_sign (HS : R9S2) {a b : ℝ} (hb : 0 < b) (hab : b < a) (hs : a + b < 1) (h : 0.6 ≤ a) (h' : a ≤ 2 / 3)
    (h2 : b ≤ 2 * a - 1) : InjAt a b := by
  refine inj9 hb hab hs fun φ p => ⟨?_⟩
  have A := fun t => Smol1.adm hb hab hs p t
  have PQ := fun t => Smol1.PQ_deriv hb hab hs p t
  have a0 : 0 < a := by linarith
  have a1 : a < 1 := by linarith
  have n0 : 0 < 1 - a := by linarith
  have Z0 : 0 < r6Z a := by
    unfold r6Z
    have : 0 < (a / 16) ^ a := rpow_pos_of_pos (by linarith) _
    have : 0 < ((1 - a) / 5) ^ (1 - a) := rpow_pos_of_pos (by linarith) _
    positivity
  have QZ : ∀ t, Qp a b (dens φ) t ≤ r6Z a := fun t => by
    have P := p.wp
    have := P.sfin
    have ia : HasMom (dens φ) (1 + a) := ad_mom hb hab hs P (by linarith) (by linarith)
    have s0 := exp_pos t
    have A0 := ra_tr_pos P s0 ia
    have c := ad_ceil hb hab hs P s0 a0.le a1.le (fun v v0 => r6_ceil v0 a0 a1)
    have H : Tr (dens φ) b (exp t) ≤ r6Z a * exp t ^ a := by
      refine le_of_mul_le_mul_left ?_ A0
      linarith
    rw [ad_Qp, div_le_iff₀ (rpow_pos_of_pos s0 a)]
    exact H
  have Q46 : ∀ t, Qp a b (dens φ) t ≤ 0.46 := fun t => (QZ t).trans (r6_Z46 h h')
  set d := a - b with hd
  set n := 1 - a with hn
  set P := Pp a b (dens φ)
  set Q := Qp a b (dens φ) with hQ
  set u := sl a (dens φ)
  set w := sl b (dens φ)
  have F : ∀ t, 0 ≤ r9X a (Q t) ∧ r9X a (Q t) ≤ 0.87 ∧ r9S a (Q t) = r9X a (Q t) * (1 - a) ∧ 0 < r9r a b (Q t) ∧
      r9r a b (Q t) ≤ 1 ∧ 0 < r9Js a b (Q t) ∧ 0.6 * (1 - a) * (1 + r9X a (Q t) / 2) ≤ r9Js a b (Q t) ∧
      0 ≤ (a - b) + r9S a (Q t) - r9Js a b (Q t) ∧
      r9D2 a b (Q t) - ((a - b) + r9S a (Q t) - r9Js a b (Q t)) ≤ 0.1 ∧
      (a - b) + r9S a (Q t) - r9Js a b (Q t) + a ≤ 1.06 ∧ 0 ≤ r9D2 a b (Q t) ∧ r9D2 a b (Q t) ≤ (a - b) - (1 - a) := by
    intro t
    obtain ⟨X0, X1, eS, r0, r1, Js0, J1, M0, DM, Ma, D0, D1⟩ := r9_facts h h' hb h2 (A t).Q0 (Q46 t)
    have e : r9D2 a b (Q t) = 0.6 * r9D a b (Q t) := by unfold r9D2 r9D; ring
    exact ⟨X0, X1, eS, r0, r1, Js0, J1, M0, by linarith, Ma, by linarith, by linarith⟩
  have d0 : 0 < a - b := by linarith
  have t1 : 1/3 ≤ d := by rw [hd]; linarith
  have t2 : d ≤ 2/3 := by rw [hd]; linarith
  set W : ℝ → ℝ := fun t => r9W2 a b (Q t) (w t) with hW
  set ha : ℝ → ℝ := fun t => W t + (1 - a - w t) with hha
  set hbb : ℝ → ℝ := fun t => W t + (1 - b - u t) with hhb
  have cQ : Continuous Q := continuous_iff_continuousAt.2 fun t => (PQ t).2.1.continuousAt
  have cw : Continuous w := continuous_iff_continuousAt.2 fun t => (ps_du hb hab hs p t).2.continuousAt
  have cu : Continuous u := continuous_iff_continuousAt.2 fun t => (ps_du hb hab hs p t).1.continuousAt
  have cr : Continuous fun t => r9r a b (Q t) := by
    unfold r9r r9X r9S; fun_prop
  have cJ : Continuous fun t => r9Js a b (Q t) := by
    unfold r9Js r9S
    exact (continuous_const.mul cr).add ((by fun_prop : Continuous fun t => (1 - a ^ 2) * Q t / Gamma (2 - a)).div cr
      fun t => (F t).2.2.2.1.ne')
  have cW : Continuous W := by
    have : Continuous fun t => r9D2 a b (Q t) := by unfold r9D2; fun_prop
    have : Continuous fun t => r9X a (Q t) := by unfold r9X r9S; fun_prop
    simp only [hW]; unfold r9W2; fun_prop
  -- the two slopes
  have key : ∀ t, ha t ≤ 0 ∧ -0.24 ≤ d + ha t / 2 ∧ d + ha t / 2 ≤ 0.55 ∧ -0.53 ≤ hbb t / 2 ∧ hbb t / 2 ≤ 0.25
      ∧ 2 * n - 2 * 1 ≤ 2 * n ∧ -(2 * (1 - b)) + 0.05 ≤ W t ∧ W t ≤ 2 * (1 - a) - 0.05 := fun t => by
    obtain ⟨X0, X1, eS, r0, r1, Js0, J1, M0, DM, Ma, D0, D1⟩ := F t
    have w0 := (A t).w0
    have wu := (A t).wu
    have u1 := (A t).u1
    have w1 : w t < 1 := wu.trans_lt u1
    have Xw : r9X a (Q t) * w t ≤ w t := mul_le_of_le_one_left w0.le (by linarith)
    have Xw0 : 0 ≤ r9X a (Q t) * w t := mul_nonneg X0 w0.le
    have Xn : r9X a (Q t) * n ≤ 0.87 * 0.4 := mul_le_mul X1 (by rw [hn]; linarith) n0.le (by norm_num)
    have Xn0 : 0 ≤ r9X a (Q t) * n := mul_nonneg X0 n0.le
    obtain ⟨M, hM⟩ : ∃ M, M = d + r9S a (Q t) - r9Js a b (Q t) := ⟨_, rfl⟩
    rw [← hM] at M0 DM Ma
    have eW : W t = -M + r9D2 a b (Q t) - d + r9X a (Q t) * w t := by
      simp only [hW, r9W2]; rw [hM, eS, ← hn, ← hd]; ring
    have ea : ha t = -M + r9D2 a b (Q t) + n - d - (1 - r9X a (Q t)) * w t := by
      simp only [hha]; rw [eW]; ring
    have eb : hbb t = -a + (1 - u t) - M + r9D2 a b (Q t) + r9X a (Q t) * w t := by
      simp only [hhb]; rw [eW, hd]; ring
    have Xw1 : 0 ≤ (1 - r9X a (Q t)) * w t := mul_nonneg (by linarith) w0.le
    have hle : ha t ≤ 0 := by linarith
    have g2 : 2 * d + ha t = r9Js a b (Q t) + r9D2 a b (Q t) + (1 - r9X a (Q t)) * (n - w t) := by
      simp only [hha, hW, r9W2, ← hn, ← hd]; ring
    have l1 : -((1 - r9X a (Q t)) * a) ≤ (1 - r9X a (Q t)) * (n - w t) := by
      rw [← mul_neg]
      exact mul_le_mul_of_nonneg_left (by rw [hn]; linarith) (by linarith)
    have gl : -0.24 ≤ d + ha t / 2 := by
      have n3 : 1/3 ≤ n := by rw [hn]; linarith only [h']
      have n4 : n ≤ 0.4 := by rw [hn]; linarith only [h]
      have k : -0.48 ≤ 0.6 * n * (1 + r9X a (Q t) / 2) - (1 - r9X a (Q t)) * (1 - n) := by
        have k1 := mul_nonneg X0 (show 0 ≤ 1 - n + 0.3 * n by linarith only [n3, n4])
        linarith only [k1, n3]
      have ea' : a = 1 - n := by rw [hn]; ring
      rw [← ea'] at k
      have D0' := D0
      linarith only [k, J1, l1, g2, D0']
    have gr : d + ha t / 2 ≤ 0.55 := by
      have : d + n ≤ 1 := by rw [hd, hn]; linarith
      linarith
    refine ⟨hle, gl, gr, by linarith, ?_, by linarith, ?_, ?_⟩
    · have : n ≤ 0.4 := by rw [hn]; linarith
      have : a + n = 1 := by rw [hn]; ring
      linarith
    · have J := Js0
      have e : W t = r9Js a b (Q t) + r9D2 a b (Q t) - 2 * d - r9X a (Q t) * n + r9X a (Q t) * w t := by
        simp only [hW, r9W2, ← hn, ← hd]; ring
      have : n + d = 1 - b := by rw [hn, hd]; ring
      have : 1/3 ≤ n := by rw [hn]; linarith
      linarith
    · have nd : n ≤ d := by rw [hn, hd]; linarith only [h2]
      have n3 : 1/3 ≤ n := by rw [hn]; linarith only [h']
      have D2 : r9D2 a b (Q t) ≤ d - n := by rw [hd, hn]; exact D1
      rw [eW, ← hn]; linarith only [M0, D2, Xw, Xw1, X1, w1, n3, nd, mul_le_mul_of_nonneg_left w1.le X0]
  have mha : Measurable ha := by
    simp only [hha]; exact (cW.add (continuous_const.sub cw)).measurable
  have mhb : Measurable hbb := by
    simp only [hhb]; exact (cW.add (continuous_const.sub cu)).measurable
  have mKa : Measurable fun t => r9Ka a d (ha t) := by unfold r9Ka r9La r9l; fun_prop
  have mKb : Measurable fun t => r9Kb b (hbb t) := by unfold r9Kb r9Lb; fun_prop
  have bKa : ∀ t, |r9Ka a d (ha t)| ≤ 10 := fun t => by
    obtain ⟨hle, gl, gr, _⟩ := key t
    have m0 : (0:ℝ) ≤ max (0.06 - (d + ha t / 2)) 0 := le_max_right _ _
    have m1 : max (0.06 - (d + ha t / 2)) 0 ≤ 0.3 := max_le (by linarith) (by norm_num)
    have l0 : 0 ≤ r9l d := le_min (by linarith) (by linarith)
    have l1 : r9l d ≤ 1 := (min_le_left _ _).trans (by linarith)
    refine r9_Kbd (d := 0) (y := r9La d (d + ha t / 2)) a0.le a1.le ?_ ?_ rfl le_rfl
    · unfold r9La; linarith
    · unfold r9La; linarith
  have bKb : ∀ t, |r9Kb b (hbb t)| ≤ 10 := fun t => by
    obtain ⟨_, _, _, gl, gr, _⟩ := key t
    have m0 : (0:ℝ) ≤ max (-(2 * (hbb t / 2))) 0 := le_max_right _ _
    have m1 : max (-(2 * (hbb t / 2))) 0 ≤ 1.06 := max_le (by linarith) (by norm_num)
    have n0 : (0:ℝ) ≤ max (-(2 * (hbb t / 2)) - 0.54) 0 := le_max_right _ _
    have n1 : max (-(2 * (hbb t / 2)) - 0.54) 0 ≤ 0.52 := max_le (by linarith) (by norm_num)
    refine r9_Kbd (d := 0) (y := r9Lb (hbb t / 2)) hb.le (by linarith) ?_ ?_ rfl le_rfl
    · unfold r9Lb; linarith
    · unfold r9Lb; linarith
  refine
    { r := fun t => r9r a b (Q t), r' := fun t => r9X a (Q t) * (n - w t) / 2, W' := W,
      Ka := fun t => r9Ka a d (ha t), Kb := fun t => r9Kb b (hbb t),
      C := 1, ε := 0.05, δ := 0.1, ε0 := by norm_num, δ0 := by norm_num, cW := cW,
      r0 := fun t => ⟨(F t).2.2.2.1, (F t).2.2.2.2.1⟩,
      dr := fun t => ?_, br := fun t => ?_,
      Wlo := fun t => by have := (key t).2.2.2.2.2.2.1; linarith,
      Whi := fun t => (key t).2.2.2.2.2.2.2,
      J0 := fun t => ?_, ga := fun t => ?_, gb := fun t => ?_,
      CK := 10, mKa := mKa, mKb := mKb, bKa := bKa, bKb := bKb,
      Ha := r9_SLa h h' t1 t2 mha (fun t => (key t).2.1) (fun t => by have := (key t).1; linarith) (fun t => (key t).2.2.1),
      Hb := r9_SLb hb (by linarith) mhb (fun t => (key t).2.2.2.1) (fun t => (key t).2.2.2.2.1),
      sign := fun t => ?_ }
  · have X : HasDerivAt (fun x => r9X a (Q x)) (r9X a (Q t) * (n - w t)) t := by
      have h := ((((PQ t).2.1).const_mul (1 - a ^ 2)).div_const (Gamma (2 - a))).div_const (1 - a)
      refine h.congr_deriv ?_
      unfold r9X r9S; rw [← hn]; ring
    have h := (((X.sub_const 1).div_const 2).exp).const_mul (sqrt ((1 - a) / (a - b)))
    refine h.congr_deriv ?_
    unfold r9r; ring
  · have X := (F t).1
    have X1 := (F t).2.1
    have w0 := (A t).w0
    have w1 : w t < 1 := (A t).wu.trans_lt (A t).u1
    have : |n - w t| ≤ 1 := abs_le.2 ⟨by rw [hn]; linarith, by rw [hn]; linarith⟩
    rw [abs_div, abs_mul, abs_of_nonneg X, abs_two]
    have := mul_le_mul X1 this (abs_nonneg _) (by norm_num)
    linarith
  · have e : 2 * (a - b) + W t + 2 * (r9X a (Q t) * (n - w t) / 2) = r9Js a b (Q t) + r9D2 a b (Q t) := by
      simp only [hW, r9W2, ← hn]; ring
    rw [e]
    have := (F t).2.2.2.2.2.1
    have := (F t).2.2.2.2.2.2.2.2.2.2.1
    linarith
  · obtain ⟨hle, gl, gr, _⟩ := key t
    rw [← hd]
    exact abs_le.2 ⟨by simp only [hha] at gl; linarith, by simp only [hha] at gr; linarith⟩
  · obtain ⟨_, _, _, gl, gr, _⟩ := key t
    exact abs_le.2 ⟨by simp only [hhb] at gl; linarith, by simp only [hhb] at gr; linarith⟩
  · obtain ⟨c1, c2, c3, c4⟩ := r9p_one hb hab hs p h h' h2 t QZ
    have τ0 : 0 < P t / Q t := div_pos (A t).P0 (A t).Q0
    have s := HS a b (Q t) (P t / Q t) (u t) (w t) h h' hb h2 (A t).Q0 (QZ t) τ0 (A t).w0 (A t).wu (A t).u1
      c1 c2 c3 c4
    have eP : Q t * (P t / Q t) = P t := mul_div_cancel₀ _ (A t).Q0.ne'
    rw [eP] at s
    intro S Js
    have e : 2 * (a - b) + W t + 2 * (r9X a (Q t) * (n - w t) / 2) = r9Js a b (Q t) + r9D2 a b (Q t) := by
      simp only [hW, r9W2, ← hn]; ring
    have eJs : Js = r9Js a b (Q t) := rfl
    rw [e, eJs, show r9Js a b (Q t) + r9D2 a b (Q t) - r9Js a b (Q t) = r9D2 a b (Q t) by ring]
    exact s
end
end Smol1
