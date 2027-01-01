import Pos.R9c
import Pos.R9e
/-! One assembly for the primitive test with `J = J_* + Δ` and a multiplier `r = exp (g S)`, `S = (1-a²)Q/Γ(2-a)`:
the sign at every point of every profile gives injectivity. -/
open MeasureTheory Set Filter Topology Real Bio.smoluchowski_self_similar_uniqueness
namespace Smol1
noncomputable section

/-- `P, Q, u, w` are the values of one profile at one point -/
def Val (a b P Q u w : ℝ) : Prop := ∃ φ t, Pr a b φ ∧ P = Pp a b (dens φ) t ∧ Q = Qp a b (dens φ) t ∧
  u = sl a (dens φ) t ∧ w = sl b (dens φ) t

/-- the short averages lose at most `L h` when the shift `τ + h/2` stays in `[l, r]` -/
structure Row (j τ l r : ℝ) (L : ℝ → ℝ) : Prop where
  l1 : -1 < l
  r1 : r < 1
  cont : Continuous L
  short : ∀ h : ℝ → ℝ, Measurable h → (∀ t, l ≤ τ + h t / 2 ∧ τ + h t / 2 ≤ r) →
    SL9 j τ h fun t => 1 - j ^ 2 - j * L (h t)

/-- the value of a loss at a shift, as the coefficient of `y²` in the form `r9Q` -/
def rD (N : ℕ) (f : ℕ → ℝ) (j τ γ A : ℝ) : ℝ := A + (γ - τ) * (r9H j γ - ∑ i ∈ Finset.range N, f i / (i + 1 + γ))

lemma Row_of {j τ l r v : ℝ} {L : ℝ → ℝ} (j0 : 0 < j) (j1 : j < 1) (τ0 : 0 ≤ τ) (τ1 : τ < 1) (l1 : -1 < l) (r1 : r < 1)
    (cL : Continuous L) {N : ℕ} {f η θ : ℕ → ℝ} (hf : ∀ i ∈ Finset.range N, f i ≤ hc j (i + 1) / j)
    (H : ∀ h, l ≤ τ + h / 2 → τ + h / 2 ≤ r → r9Q N f η θ v τ (τ + h / 2) (rD N f j τ (τ + h / 2) (L h))) : Row j τ l r L := by
  refine ⟨l1, r1, cL, fun h mh g M Y Y' M0 dM dY i1 i2 => ?_⟩
  obtain ⟨A, hA⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (f := fun x => 1 - j ^ 2 - j * L x) (s := Icc (2 * (l - τ)) (2 * (r - τ)))
    (continuous_const.sub (continuous_const.mul cL)).continuousOn
  refine r9_short (δ := min (1 + l) (1 - r)) (CK := A) j0 j1 τ0 τ1
    (lt_min (by linarith) (by linarith)) M0 dM dY (fun t => (min_le_right _ _).trans (by linarith [(g t).2]))
    (fun t => (min_le_left _ _).trans (by linarith [(g t).1])) i1 i2
    (measurable_const.sub (measurable_const.mul (cL.measurable.comp mh)))
    (fun t => hA _ ⟨by linarith [(g t).1], by linarith [(g t).2]⟩) N f η θ v hf fun t => ?_
  have q := H (h t) (g t).1 (g t).2
  have e : (1 - j ^ 2 - (1 - j ^ 2 - j * L (h t))) / j = L (h t) := by field_simp; ring
  rw [e]
  unfold rD r9H at q
  rwa [add_sub_cancel_left] at q

/-- between two shifts at which the form is checked the loss is at most the chord -/
lemma r9Q_seg {j τ l r A B D v γ : ℝ} (j0 : 0 < j) (j1 : j < 1) (τ0 : 0 ≤ τ) (l1 : -1 < l) (lr : l < r)
    {N : ℕ} {f η θ : ℕ → ℝ} (hf : ∀ i ∈ Finset.range N, f i ≤ hc j (i + 1) / j)
    (hl : r9Q N f η θ v τ l (rD N f j τ l A)) (hr : r9Q N f η θ v τ r (rD N f j τ r B)) (gl : l ≤ γ) (gr : γ ≤ r)
    (hD : A + (B - A) / (r - l) * (γ - l) ≤ D) : r9Q N f η θ v τ γ (rD N f j τ γ D) := by
  have d : 0 < r - l := by linarith
  obtain ⟨s, hs⟩ : ∃ s, s = (γ - l) / (r - l) := ⟨_, rfl⟩
  have s0 : 0 ≤ s := by rw [hs]; exact div_nonneg (by linarith) d.le
  have s1 : s ≤ 1 := by rw [hs]; exact (div_le_one d).2 (by linarith)
  have e : γ = (1 - s) * l + s * r := by rw [hs]; field_simp; ring
  have e1 : (B - A) / (r - l) * (γ - l) = s * (B - A) := by rw [hs]; field_simp
  refine r9Q_conv1 s0 s1 hl hr (by ring) e ?_
  have W := r9W_conv j0 j1 (τ := τ) (γ1 := r) τ0 l1 (by linarith) s0 s1 N f hf
  rw [← e] at W
  unfold rD
  linarith

/-- an affine loss from the form at the two ends of the shift interval -/
lemma Row_line {j τ l r ℓ ξ v : ℝ} (j0 : 0 < j) (j1 : j < 1) (τ0 : 0 ≤ τ) (τ1 : τ < 1) (l1 : -1 < l) (lr : l < r) (r1 : r < 1)
    {N : ℕ} {f η θ : ℕ → ℝ} (hf : ∀ i ∈ Finset.range N, f i ≤ hc j (i + 1) / j)
    (hl : r9Q N f η θ v τ l (rD N f j τ l (ℓ - ξ * (2 * (l - τ)))))
    (hr : r9Q N f η θ v τ r (rD N f j τ r (ℓ - ξ * (2 * (r - τ))))) :
    Row j τ l r fun h => ℓ - ξ * h :=
  Row_of j0 j1 τ0 τ1 l1 r1 (by fun_prop) hf fun h g1 g2 => r9Q_seg j0 j1 τ0 l1 lr hf hl hr g1 g2 (by
    have : r - l ≠ 0 := by linarith
    refine le_of_eq ?_
    field_simp
    ring)

/-- the same with three shifts: the loss is the larger of the two chords -/
lemma Row_two {j τ l m r A B C v : ℝ} (j0 : 0 < j) (j1 : j < 1) (τ0 : 0 ≤ τ) (τ1 : τ < 1) (l1 : -1 < l) (lm : l < m)
    (mr : m < r) (r1 : r < 1) {N : ℕ} {f η θ : ℕ → ℝ} (hf : ∀ i ∈ Finset.range N, f i ≤ hc j (i + 1) / j)
    (hl : r9Q N f η θ v τ l (rD N f j τ l A)) (hm : r9Q N f η θ v τ m (rD N f j τ m B))
    (hr : r9Q N f η θ v τ r (rD N f j τ r C)) :
    Row j τ l r fun h => max (A + (B - A) / (m - l) * (τ + h / 2 - l)) (B + (C - B) / (r - m) * (τ + h / 2 - m)) :=
  Row_of j0 j1 τ0 τ1 l1 r1 (by fun_prop) hf fun h g1 g2 => (le_total (τ + h / 2) m).elim
    (fun g => r9Q_seg j0 j1 τ0 l1 lm hf hl hm g1 g (le_max_left _ _))
    (fun g => r9Q_seg j0 j1 τ0 (l1.trans lm) mr hf hm hr g g2 (le_max_right _ _))

/-- the assembly -/
theorem inj_mult {a b C ε la ra lb rb : ℝ} {g g' Δ La Lb : ℝ → ℝ} (hb : 0 < b) (hab : b ≤ a) (hs : a + b < 1) (ε0 : 0 < ε)
    (dg : ∀ x, 0 < x → HasDerivAt g (g' x) x) (cg : ContinuousOn g' (Ioi 0)) (cΔ : ContinuousOn Δ (Ioi 0))
    (Ra : Row a (a - b) la ra La) (Rb : Row b 0 lb rb Lb)
    (H : ∀ P Q u w S J R W : ℝ, Val a b P Q u w → S = (1 - a ^ 2) * Q / Gamma (2 - a) →
      J = (a - b) * exp (g S) + S / exp (g S) → R = S * g' S * (1 - a - w) → W = J + Δ S - 2 * (a - b) - 2 * R →
      exp (g S) ≤ C ∧ |R| ≤ C ∧ ε - 2 * (1 - b) ≤ W ∧ W ≤ 2 * (1 - a) - ε ∧ 0 < J + Δ S ∧
      (la ≤ a - b + (W + (1 - a - w)) / 2 ∧ a - b + (W + (1 - a - w)) / 2 ≤ ra) ∧
      (lb ≤ (W + (1 - b - u)) / 2 ∧ (W + (1 - b - u)) / 2 ≤ rb) ∧
      0 < (a - b + S - J - Δ S ^ 2 / (2 * (J + Δ S))) * Gamma (2 - a) / (a * Q) + (1 - a ^ 2) / a * g' S * (1 - a - w)
        - La (W + (1 - a - w)) + (1 - b ^ 2 - b * Lb (W + (1 - b - u))) * Gamma (2 - a) / (a * Gamma (2 - b)) * (P / Q)) :
    InjAt a b := by
  refine inj_fut hb hab hs fun φ p => ?_
  have a0 : 0 < a := hb.trans_le hab
  have a1 : a < 1 := by linarith
  have s0 : 0 < 1 - a ^ 2 := by nlinarith
  have G0 : 0 < Gamma (2 - a) := Gamma_pos_of_pos (by linarith)
  have Gb0 : 0 < Gamma (2 - b) := Gamma_pos_of_pos (by linarith)
  have PQ := fun t => PQ_deriv_le hb hab hs p.wp t
  have P0 := fun t => (adm_le hb hab hs p.wp t).P0
  have Q0 := fun t => (adm_le hb hab hs p.wp t).Q0
  have F := fun t => H _ _ _ _ _ _ _ _ ⟨φ, t, p, rfl, rfl, rfl, rfl⟩ rfl rfl rfl rfl
  set P := Pp a b (dens φ)
  set Q := Qp a b (dens φ)
  set u := sl a (dens φ)
  set w := sl b (dens φ)
  have cw : Continuous w := continuous_iff_continuousAt.2 fun t => (PQ t).2.2.continuousAt
  have mu : Measurable u := by
    have e : u = fun t => 1 - b - deriv P t / P t := funext fun t => by
      rw [(PQ t).1.deriv, mul_div_cancel_left₀ _ (P0 t).ne']; ring
    rw [e]
    exact ((measurable_deriv P).div (continuous_iff_continuousAt.2 fun t => (PQ t).1.continuousAt).measurable).const_sub _
  let S : ℝ → ℝ := fun t => (1 - a ^ 2) * Q t / Gamma (2 - a)
  have S0 : ∀ t, 0 < S t := fun t => div_pos (mul_pos s0 (Q0 t)) G0
  have dS : ∀ t, HasDerivAt S (S t * (1 - a - w t)) t := fun t =>
    (((PQ t).2.1.const_mul (1 - a ^ 2)).div_const _).congr_deriv (by simp only [S]; ring)
  let r : ℝ → ℝ := fun t => exp (g (S t))
  let R : ℝ → ℝ := fun t => S t * g' (S t) * (1 - a - w t)
  have dr : ∀ t, HasDerivAt r (r t * R t) t := fun t =>
    ((dg _ (S0 t)).comp t (dS t)).exp.congr_deriv (by simp only [r, R, Function.comp]; ring)
  have cS : Continuous S := continuous_iff_continuousAt.2 fun t => (dS t).continuousAt
  have cr : Continuous r := continuous_iff_continuousAt.2 fun t => (dr t).continuousAt
  have cR : Continuous R := (cS.mul (cg.comp_continuous cS S0)).mul (continuous_const.sub cw)
  let J : ℝ → ℝ := fun t => (a - b) * r t + S t / r t
  have cJ : Continuous J := (continuous_const.mul cr).add (cS.div cr fun t => (exp_pos _).ne')
  let W : ℝ → ℝ := fun t => J t + Δ (S t) - 2 * (a - b) - 2 * R t
  have cW : Continuous W :=
    ((cJ.add (cΔ.comp_continuous cS S0)).sub continuous_const).sub (continuous_const.mul cR)
  have ma : Measurable fun t => W t + (1 - a - w t) := (cW.add (continuous_const.sub cw)).measurable
  have mb : Measurable fun t => W t + (1 - b - u t) := cW.measurable.add (mu.const_sub _)
  obtain ⟨A, hA⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (f := fun x => 1 - a ^ 2 - a * La x) (s := Icc (2 * (la - (a - b))) (2 * (ra - (a - b))))
    (continuous_const.sub (continuous_const.mul Ra.cont)).continuousOn
  obtain ⟨B, hB⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (f := fun x => 1 - b ^ 2 - b * Lb x) (s := Icc (2 * lb) (2 * rb))
    (continuous_const.sub (continuous_const.mul Rb.cont)).continuousOn
  have Fa := fun t => (F t).2.2.2.2.2.1
  have Fb := fun t => (F t).2.2.2.2.2.2.1
  refine ⟨{ r := r, r' := R, W' := W, Ka := fun t => 1 - a ^ 2 - a * La (W t + (1 - a - w t)),
            Kb := fun t => 1 - b ^ 2 - b * Lb (W t + (1 - b - u t)), C := C, ε := ε,
            δ := min (min (1 + la) (1 - ra)) (min (1 + lb) (1 - rb)), ε0 := ε0, cW := cW, CK := max A B
            δ0 := lt_min (lt_min (by linarith [Ra.l1]) (by linarith [Ra.r1])) (lt_min (by linarith [Rb.l1]) (by linarith [Rb.r1]))
            r0 := fun t => ⟨exp_pos _, (F t).1⟩, dr := dr
            Wlo := fun t => (F t).2.2.1, Whi := fun t => (F t).2.2.2.1
            J0 := fun t => ?_, ga := fun t => ?_, gb := fun t => ?_
            mKa := measurable_const.sub (measurable_const.mul (Ra.cont.measurable.comp ma))
            mKb := measurable_const.sub (measurable_const.mul (Rb.cont.measurable.comp mb))
            bKa := fun t => (hA _ ⟨by linarith [(Fa t).1], by linarith [(Fa t).2]⟩).trans (le_max_left _ _)
            bKb := fun t => (hB _ ⟨by linarith [(Fb t).1], by linarith [(Fb t).2]⟩).trans (le_max_right _ _)
            Ha := Ra.short _ ma Fa
            Hb := Rb.short _ mb fun t => by rw [zero_add]; exact Fb t
            sign := fun t => ?_ }⟩
  · have h := (F t).2.2.2.2.1
    change 0 < J t + Δ (S t) at h
    change 0 < 2 * (a - b) + (J t + Δ (S t) - 2 * (a - b) - 2 * R t) + 2 * R t
    linarith
  · have h1 := (min_le_left (min (1 + la) (1 - ra)) (min (1 + lb) (1 - rb)))
    exact abs_le.2 ⟨by linarith [(Fa t).1, h1.trans (min_le_left _ _)], by linarith [(Fa t).2, h1.trans (min_le_right _ _)]⟩
  · have h1 := (min_le_right (min (1 + la) (1 - ra)) (min (1 + lb) (1 - rb)))
    exact abs_le.2 ⟨by linarith [(Fb t).1, h1.trans (min_le_left _ _)], by linarith [(Fb t).2, h1.trans (min_le_right _ _)]⟩
  · have h := mul_pos (div_pos (mul_pos a0 (Q0 t)) G0) (F t).2.2.2.2.2.2.2
    change 0 < a * Q t / Gamma (2 - a) * ((a - b + S t - J t - Δ (S t) ^ 2 / (2 * (J t + Δ (S t)))) * Gamma (2 - a) / (a * Q t)
      + (1 - a ^ 2) / a * g' (S t) * (1 - a - w t) - La (W t + (1 - a - w t))
      + (1 - b ^ 2 - b * Lb (W t + (1 - b - u t))) * Gamma (2 - a) / (a * Gamma (2 - b)) * (P t / Q t)) at h
    change 0 < (1 - a ^ 2 - a * La (W t + (1 - a - w t))) * Q t / Gamma (2 - a)
      + (1 - b ^ 2 - b * Lb (W t + (1 - b - u t))) * P t / Gamma (2 - b) + (a - b) - J t + R t
      - (2 * (a - b) + W t + 2 * R t - J t) ^ 2 / (2 * (2 * (a - b) + W t + 2 * R t))
    rw [show 2 * (a - b) + W t + 2 * R t = J t + Δ (S t) by simp only [W]; ring, add_sub_cancel_left]
    have eR : R t = (1 - a ^ 2) * Q t / Gamma (2 - a) * g' (S t) * (1 - a - w t) := rfl
    have eS : S t = (1 - a ^ 2) * Q t / Gamma (2 - a) := rfl
    have q := (Q0 t).ne'
    convert h using 1
    rw [eR]
    generalize Δ (S t) ^ 2 / (2 * (J t + Δ (S t))) = X
    generalize g' (S t) = Y
    rw [eS]
    field_simp
    ring
end
end Smol1
