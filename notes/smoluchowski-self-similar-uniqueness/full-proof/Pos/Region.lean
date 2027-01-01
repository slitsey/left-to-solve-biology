import Pos.inf2_Test
import Pos.Input
import Pos.Gam
/-! The future-only primitive test turned into injectivity: regions only do scalar work. -/
open MeasureTheory Set Filter Topology Real Bio.smoluchowski_self_similar_uniqueness
namespace Smol1
noncomputable section

/-- basic lower coefficient (`Smol1.short_basic`), as a function of `h = (log M)'` -/
def Kbas (j τ h : ℝ) : ℝ := 1 - j ^ 2 - j + ∑' i : ℕ, hc j (i + 1) * (h / 2) / (i + 1 + τ + h / 2)
/-- paired lower coefficient (`Smol1.short_paired`) -/
def Kpar (j τ ξ η θ h : ℝ) : ℝ := 1 - j ^ 2 - j * (1 - hc j 1 / j + loss j τ (τ + h / 2) ξ η θ)
  + ∑' i : ℕ, hc j (i + 2) * (h / 2) / (i + 2 + τ + h / 2)
/-- which coefficient a channel uses -/
def KC (j τ : ℝ) (h K : ℝ → ℝ) : Prop := (∀ t, K t = Kbas j τ (h t)) ∨ ∃ ξ η θ δ : ℝ, 0 < ξ ∧ 0 < η ∧ 0 < δ ∧
  (∀ t, δ ≤ ξ * (1 - (τ + h t / 2)) * (η * (1 + (τ + h t / 2))) - (θ * (τ + h t / 2)) ^ 2) ∧
  ∀ t, K t = Kpar j τ ξ η θ (h t)

/-- the multiplier data of one region, on one profile; `W' = (log W)'` -/
structure Mult (a b : ℝ) (P Q u w : ℝ → ℝ) where
  (r r' W' Ka Kb : ℝ → ℝ)
  (C ε δ : ℝ)
  ε0 : 0 < ε
  δ0 : 0 < δ
  cW : Continuous W'
  r0 : ∀ t, 0 < r t ∧ r t ≤ C
  dr : ∀ t, HasDerivAt r (r t * r' t) t
  br : ∀ t, |r' t| ≤ C
  Wlo : ∀ t, ε - 2 * (1 - b) ≤ W' t
  Whi : ∀ t, W' t ≤ 2 * (1 - a) - ε
  J0 : ∀ t, 0 < 2 * (a - b) + W' t + 2 * r' t
  ga : ∀ t, |(a - b) + (W' t + (1 - a - w t)) / 2| ≤ 1 - δ
  gb : ∀ t, |(W' t + (1 - b - u t)) / 2| ≤ 1 - δ
  Ha : KC a (a - b) (fun t => W' t + (1 - a - w t)) Ka
  Hb : KC b 0 (fun t => W' t + (1 - b - u t)) Kb
  sign : ∀ t, let S := (1 - a ^ 2) * Q t / Real.Gamma (2 - a); let Js := (a - b) * r t + S / r t
      0 < Ka t * Q t / Real.Gamma (2 - a) + Kb t * P t / Real.Gamma (2 - b) + (a - b) - Js + r' t
        - (2 * (a - b) + W' t + 2 * r' t - Js) ^ 2 / (2 * (2 * (a - b) + W' t + 2 * r' t))

lemma int_exp2 {f : ℝ → ℝ} (m : AEStronglyMeasurable f volume) {K ε : ℝ} (ε0 : 0 < ε)
    (l : ∀ t ≤ 0, |f t| ≤ K * exp (ε * t)) (r : ∀ t, 0 ≤ t → |f t| ≤ K * exp (-(ε * t))) : Integrable f := by
  rw [← integrableOn_univ, ← Iic_union_Ioi (a := (0:ℝ)), integrableOn_union]
  exact ⟨((integrableOn_exp_mul_Iic ε0 0).const_mul K).mono' m.restrict
      ((ae_restrict_iff' measurableSet_Iic).2 (.of_forall fun t ht => l t ht)),
    ((exp_neg_integrableOn_Ioi 0 ε0).const_mul K).mono' m.restrict
      ((ae_restrict_iff' measurableSet_Ioi).2 (.of_forall fun t (ht : 0 < t) => by rw [neg_mul]; exact r t ht.le))⟩

/-- the series of `Kbas` on the range of a channel -/
lemma ser_bd {j τ δ : ℝ} (j0 : 0 < j) (j1 : j < 1) (δ0 : 0 < δ) :
    ∃ C, ∀ h : ℝ, |τ + h / 2| ≤ 1 - δ → 0 ≤ τ → τ < 1 →
      (Summable fun i : ℕ => hc j (i + 1) * (h / 2) / (i + 1 + τ + h / 2)) ∧
      |∑' i : ℕ, hc j (i + 1) * (h / 2) / (i + 1 + τ + h / 2)| ≤ C := by
  obtain ⟨hc0, hcs⟩ := pr_hc j0 j1 δ0
  refine ⟨(∑' i : ℕ, hc j (i + 1) / (i + δ)) * 2, fun h g τ0 τ1 => ?_⟩
  obtain ⟨g1, g2⟩ := abs_le.1 g
  have b : ∀ i : ℕ, ‖hc j (i + 1) * (h / 2) / (i + 1 + τ + h / 2)‖ ≤ hc j (i + 1) / (i + δ) * 2 := fun i => by
    have i0 : (0:ℝ) < i + δ := by positivity
    rw [norm_div, norm_mul, norm_of_nonneg (hc0 i), norm_of_nonneg (by linarith : 0 ≤ (i:ℝ) + 1 + τ + h / 2),
      div_mul_eq_mul_div]
    exact div_le_div₀ (mul_nonneg (hc0 i) zero_le_two) (mul_le_mul_of_nonneg_left
      (abs_le.2 ⟨by linarith, by linarith⟩) (hc0 i)) i0 (by linarith)
  exact ⟨.of_norm_bounded (hcs.mul_right 2) b, tsum_of_norm_bounded (hcs.hasSum.mul_right 2) b⟩

lemma Kpar_eq {j τ δ ξ η θ h : ℝ} (j0 : 0 < j) (j1 : j < 1) (τ0 : 0 ≤ τ) (τ1 : τ < 1) (δ0 : 0 < δ) (g : |τ + h / 2| ≤ 1 - δ) :
    Kpar j τ ξ η θ h = Kbas j τ h + hc j 1 * ((1 + τ) / (1 + τ + h / 2)) - j * loss j τ (τ + h / 2) ξ η θ := by
  obtain ⟨C, H⟩ := ser_bd (τ := τ) j0 j1 δ0
  have p : 1 + τ + h / 2 ≠ 0 := by linarith [(abs_le.1 g).1]
  have e := (H h g τ0 τ1).1.tsum_eq_zero_add
  have f : ∀ i : ℕ, hc j (i + 1 + 1) * (h / 2) / (((i + 1 : ℕ) : ℝ) + 1 + τ + h / 2)
      = hc j (i + 2) * (h / 2) / (i + 2 + τ + h / 2) := fun i => by push_cast; ring_nf
  simp only [f, Nat.cast_zero, zero_add] at e
  have q : h / 2 / (1 + τ + h / 2) + (1 + τ) / (1 + τ + h / 2) = 1 := by
    rw [← add_div, show h / 2 + (1 + τ) = 1 + τ + h / 2 by ring, div_self p]
  have r : j * (hc j 1 / j) = hc j 1 := by field_simp
  rw [Kpar, Kbas, e]
  linear_combination r - hc j 1 * q

lemma KC_bd {j τ δ : ℝ} (j0 : 0 < j) (j1 : j < 1) (τ0 : 0 ≤ τ) (τ1 : τ < 1) (δ0 : 0 < δ) {h K : ℝ → ℝ}
    (g : ∀ t, |τ + h t / 2| ≤ 1 - δ) (k : KC j τ h K) : ∃ C, ∀ t, |K t| ≤ C := by
  obtain ⟨C, H⟩ := ser_bd (τ := τ) j0 j1 δ0
  have B : ∀ t, |Kbas j τ (h t)| ≤ |1 - j ^ 2 - j| + C := fun t =>
    (abs_add_le _ _).trans (add_le_add le_rfl (H _ (g t) τ0 τ1).2)
  rcases k with k | ⟨ξ, η, θ, d, ξ0, η0, d0, det, k⟩
  · exact ⟨_, fun t => by rw [k t]; exact B t⟩
  set N : ℝ → ℝ := fun γ => η * (1 + γ) * ((1 - τ - ξ - θ) / 2) ^ 2
      + ξ * (1 - γ) * ((-(hc j 1 / j * (1 + τ)) - η + θ) / 2) ^ 2
      - 2 * (θ * γ) * ((1 - τ - ξ - θ) / 2) * ((-(hc j 1 / j * (1 + τ)) - η + θ) / 2) with hN
  obtain ⟨L, hL⟩ := (isCompact_Icc (a := (-1:ℝ)) (b := 1)).exists_bound_of_continuousOn
    (f := N) (by rw [hN]; fun_prop)
  refine ⟨|1 - j ^ 2 - j| + C + |hc j 1| * ((1 + τ) / δ) + j * (L / d), fun t => ?_⟩
  obtain ⟨g1, g2⟩ := abs_le.1 (g t)
  rw [k t, Kpar_eq j0 j1 τ0 τ1 δ0 (g t)]
  refine (abs_sub _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add (B t) ?_)) ?_)
  · rw [abs_mul, abs_of_nonneg (div_nonneg (by linarith) (by linarith) : 0 ≤ (1 + τ) / (1 + τ + h t / 2))]
    exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_left (by linarith) δ0 (by linarith)) (abs_nonneg _)
  · rw [abs_mul, abs_of_pos j0]
    refine mul_le_mul_of_nonneg_left ?_ j0.le
    have l := hL (τ + h t / 2) ⟨by linarith, by linarith⟩
    change |N (τ + h t / 2) / _| ≤ _
    rw [abs_div, abs_of_pos (d0.trans_le (det t))]
    exact div_le_div₀ ((norm_nonneg _).trans l) l d0 (det t)

lemma KC_meas {j τ : ℝ} (j0 : 0 < j) (j1 : j < 1) (τ0 : 0 ≤ τ) (τ1 : τ < 1) {δ : ℝ} (δ0 : 0 < δ) {h K : ℝ → ℝ}
    (m : Measurable h) (g : ∀ t, |τ + h t / 2| ≤ 1 - δ) (k : KC j τ h K) : Measurable K := by
  have S : ∀ (n : ℕ), 1 ≤ n → Measurable fun t => ∑' i : ℕ, hc j (i + n) * (h t / 2) / (i + n + τ + h t / 2) :=
    fun n _ => Measurable.tsum fun i => by fun_prop
  rcases k with k | ⟨ξ, η, θ, d, ξ0, η0, d0, det, k⟩
  · rw [show K = _ from funext k]
    have := S 1 le_rfl
    simp only [Nat.cast_one] at this
    exact this.const_add _
  · rw [show K = _ from funext k]
    have := S 2 one_le_two
    simp only [Nat.cast_ofNat] at this
    refine Measurable.add ?_ this
    unfold loss
    fun_prop

lemma quad3 {A B C : ℝ} (A0 : 0 < A) (D0 : 0 < A * B - C ^ 2) (a b y U V : ℝ) :
    0 ≤ A * a ^ 2 + B * b ^ 2 + 2 * C * a * b + 2 * U * a * y + 2 * V * b * y
      + (B * U ^ 2 + A * V ^ 2 - 2 * C * U * V) / (A * B - C ^ 2) * y ^ 2 := by
  have := A0.ne'
  have := D0.ne'
  rw [show _ + _ = ((A * B - C ^ 2) * (A * a + C * b + U * y) ^ 2 + ((A * B - C ^ 2) * b + (A * V - C * U) * y) ^ 2)
    / (A * (A * B - C ^ 2)) by field_simp; ring]
  exact div_nonneg (add_nonneg (mul_nonneg D0.le (sq_nonneg _)) (sq_nonneg _)) (mul_pos A0 D0).le

lemma KC_short {j τ δ : ℝ} (j0 : 0 < j) (j1 : j < 1) (τ0 : 0 ≤ τ) (τ1 : τ < 1) (δ0 : 0 < δ) {h K : ℝ → ℝ} (mh : Measurable h)
    (g : ∀ t, |τ + h t / 2| ≤ 1 - δ) (k : KC j τ h K) : SLB j τ h K := by
  intro M Y Y' M0 dM dY i1 i2
  obtain ⟨C, bK⟩ := KC_bd j0 j1 τ0 τ1 δ0 g k
  have iK : Integrable fun t => M t * K t * Y t ^ 2 := (i1.bdd_mul (KC_meas j0 j1 τ0 τ1 δ0 mh g k).aestronglyMeasurable
    (.of_forall bK)).congr (.of_forall fun t => by ring)
  have G := (short_gen (j * (1 - τ)) j0 j1 τ0 δ0 (.on δ0 g M0 dM) dY τ1 g i1 i2).2.2
  rcases k with k | ⟨ξ, η, θ, d, ξ0, η0, d0, det, k⟩
  · refine G K 0 0 0 (j * (1 - τ)) iK fun t a y b => ?_
    have := mul_nonneg (mul_nonneg (mul_nonneg j0.le (sub_pos.2 τ1).le)
      (by linarith [(abs_le.1 (g t)).2] : 0 ≤ 1 - τ - h t / 2)) (sq_nonneg a)
    rw [k t, Kbas, Finset.sum_range_zero]
    linarith
  refine G K 1 (fun _ => j * η) (fun _ => j * θ) (j * ξ) iK fun t a y b => ?_
  obtain ⟨g1, g2⟩ := abs_le.1 (g t)
  rw [k t, Kpar_eq j0 j1 τ0 τ1 δ0 (g t), Kbas, Finset.sum_range_one, Nat.cast_zero, zero_add, zero_add, zero_add]
  have p : 1 + τ + h t / 2 ≠ 0 := by linarith
  obtain ⟨J, hJ⟩ : ∃ J, hc j 1 = j * J := ⟨hc j 1 / j, by field_simp⟩
  have hJ' : hc j 1 / j = J := by rw [hJ]; field_simp
  have q : h t / 2 / (1 + τ + h t / 2) + (1 + τ) / (1 + τ + h t / 2) = 1 := by
    rw [← add_div, show h t / 2 + (1 + τ) = 1 + τ + h t / 2 by ring, div_self p]
  refine (mul_nonneg j0.le (quad3 (mul_pos ξ0 (by linarith : 0 < 1 - (τ + h t / 2))) (d0.trans_le (det t)) a (b 0) y
    ((1 - τ - ξ - θ) / 2) ((-(J * (1 + τ)) - η + θ) / 2))).trans_eq ?_
  simp only [loss, hJ']
  rw [hJ]
  generalize ∑' i : ℕ, hc j (i + 1) * (h t / 2) / (i + 1 + τ + h t / 2) = s
  linear_combination j * J * y ^ 2 * q

/-- the channels `KC` give the general multiplier data -/
def Mult.toFut {a b : ℝ} {P Q u w : ℝ → ℝ} (D : Mult a b P Q u w) (hb : 0 < b) (hab : b ≤ a) (hs : a + b < 1)
    (P0 : ∀ t, 0 < P t) (dP : ∀ t, HasDerivAt P (P t * (1 - u t - b)) t) (mw : Measurable w) : FutMult a b P Q u w := by
  have a0 : 0 < a := hb.trans_le hab
  have a1 : a < 1 := by linarith
  have gb : ∀ t, |0 + (D.W' t + (1 - b - u t)) / 2| ≤ 1 - D.δ := fun t => by rw [zero_add]; exact D.gb t
  have mu : Measurable u := by
    have cP : Continuous P := continuous_iff_continuousAt.2 fun t => (dP t).continuousAt
    rw [show u = fun t => 1 - b - deriv P t / P t from funext fun t => by
      rw [(dP t).deriv, mul_div_cancel_left₀ _ (P0 t).ne']; ring]
    exact ((measurable_deriv P).div cP.measurable).const_sub _
  have ma : Measurable fun t => D.W' t + (1 - a - w t) := D.cW.measurable.add (mw.const_sub _)
  have mb : Measurable fun t => D.W' t + (1 - b - u t) := D.cW.measurable.add (mu.const_sub _)
  have Ba := KC_bd a0 a1 (sub_nonneg.2 hab) (by linarith) D.δ0 D.ga D.Ha
  have Bb := KC_bd hb (by linarith) le_rfl one_pos D.δ0 gb D.Hb
  exact {
    r := D.r, r' := D.r', W' := D.W', Ka := D.Ka, Kb := D.Kb, C := D.C, ε := D.ε, δ := D.δ, ε0 := D.ε0, δ0 := D.δ0,
    cW := D.cW, r0 := D.r0, dr := D.dr, Wlo := D.Wlo, Whi := D.Whi, J0 := D.J0, ga := D.ga, gb := D.gb,
    CK := max Ba.choose Bb.choose,
    mKa := KC_meas a0 a1 (sub_nonneg.2 hab) (by linarith) D.δ0 ma D.ga D.Ha,
    mKb := KC_meas hb (by linarith) le_rfl one_pos D.δ0 mb gb D.Hb,
    bKa := fun t => (Ba.choose_spec t).trans (le_max_left _ _), bKb := fun t => (Bb.choose_spec t).trans (le_max_right _ _),
    Ha := KC_short a0 a1 (sub_nonneg.2 hab) (by linarith) D.δ0 ma D.ga D.Ha,
    Hb := KC_short hb (by linarith) le_rfl one_pos D.δ0 mb gb D.Hb, sign := D.sign }

theorem inj_fut {a b : ℝ} (hb : 0 < b) (hab : b ≤ a) (hs : a + b < 1)
    (H : ∀ φ, Pr a b φ → Nonempty (FutMult a b (Pp a b (dens φ)) (Qp a b (dens φ)) (sl a (dens φ)) (sl b (dens φ)))) :
    InjAt a b := by
  intro φ ξ p e l z
  obtain ⟨D⟩ := H φ p
  obtain ⟨Y, CY, bY, bY', dY, inj⟩ := prim_input hb hab hs p e l z
  have A := fun t => adm_le hb hab hs p.wp t
  have PQ := fun t => PQ_deriv_le hb hab hs p.wp t
  have L := fun t => (A t).le_one hb (by linarith) (hb.trans_le hab)
  exact inj (fut_test hb hab hs (fun t => (A t).P0) (fun t => (A t).Q0) (fun t => (L t).1) (fun t => (L t).2)
    (fun t => (PQ t).1) (fun t => (PQ t).2.1) bY bY' dY D)

theorem inj_future {a b : ℝ} (hb : 0 < b) (hab : b < a) (hs : a + b < 1)
    (H : ∀ φ, Pr a b φ → Nonempty (Mult a b (Pp a b (dens φ)) (Qp a b (dens φ)) (sl a (dens φ)) (sl b (dens φ)))) :
    InjAt a b := inj_fut hb hab.le hs fun φ p => (H φ p).map fun D =>
  D.toFut hb hab.le hs (fun t => (adm hb hab hs p t).P0) (fun t => (PQ_deriv hb hab hs p t).1)
    (continuous_iff_continuousAt.2 fun t => (PQ_deriv hb hab hs p t).2.2.continuousAt).measurable
end
end Smol1
