import Pos.R9b
import Pos.Region
/-! `inj_future` for a multiplier whose short coefficients are arbitrary bounded functions. -/
open MeasureTheory Set Filter Topology Real Bio.smoluchowski_self_similar_uniqueness
namespace Smol1
noncomputable section

/-- a short lower bound valid for every weight with log-derivative `h` -/
def SL9 (j τ : ℝ) (h K : ℝ → ℝ) : Prop := ∀ M Y Y' : ℝ → ℝ, (∀ t, 0 < M t) → (∀ t, HasDerivAt M (M t * h t) t) →
  (∀ t, HasDerivAt Y (Y' t) t) → Integrable (fun t => M t * Y t ^ 2) → Integrable (fun t => M t * Y' t ^ 2) → ShortLB j τ M K Y

structure Mult9 (a b : ℝ) (P Q u w : ℝ → ℝ) where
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
  CK : ℝ
  mKa : Measurable Ka
  mKb : Measurable Kb
  bKa : ∀ t, |Ka t| ≤ CK
  bKb : ∀ t, |Kb t| ≤ CK
  Ha : SL9 a (a - b) (fun t => W' t + (1 - a - w t)) Ka
  Hb : SL9 b 0 (fun t => W' t + (1 - b - u t)) Kb
  sign : ∀ t, let S := (1 - a ^ 2) * Q t / Real.Gamma (2 - a); let Js := (a - b) * r t + S / r t
      0 < Ka t * Q t / Real.Gamma (2 - a) + Kb t * P t / Real.Gamma (2 - b) + (a - b) - Js + r' t
        - (2 * (a - b) + W' t + 2 * r' t - Js) ^ 2 / (2 * (2 * (a - b) + W' t + 2 * r' t))

theorem inj9 {a b : ℝ} (hb : 0 < b) (hab : b < a) (hs : a + b < 1)
    (H : ∀ φ, Pr a b φ → Nonempty (Mult9 a b (Pp a b (dens φ)) (Qp a b (dens φ)) (sl a (dens φ)) (sl b (dens φ)))) :
    InjAt a b := by
  intro φ ξ p e l z
  obtain ⟨D⟩ := H φ p
  obtain ⟨Y, CY, bY, bY', dY, inj⟩ := Smol1.prim_input hb hab hs p e l z
  apply inj
  have A := fun t => Smol1.adm hb hab hs p t
  have PQ := fun t => Smol1.PQ_deriv hb hab hs p t
  set P := Pp a b (dens φ) with hP
  set Q := Qp a b (dens φ) with hQ
  set u := sl a (dens φ)
  set w := sl b (dens φ)
  have d0 : 0 < a - b := by linarith
  have a0 : 0 < a := by linarith
  have a1 : a < 1 := by linarith
  have b1 : b < 1 := by linarith
  have m0 : 0 < 1 - b := by linarith
  have n0 : 0 < 1 - a := by linarith
  have cP : Continuous P := continuous_iff_continuousAt.2 fun t => (PQ t).1.continuousAt
  have cQ : Continuous Q := continuous_iff_continuousAt.2 fun t => (PQ t).2.1.continuousAt
  have cY : Continuous Y := continuous_iff_continuousAt.2 fun t => (dY t).continuousAt
  have P1 : ∀ t, P t ≤ 1 := fun t => by
    by_contra h
    have h' := not_le.1 h
    have : (1:ℝ) ≤ (2 * P t) ^ (b / (1 - b)) := Real.one_le_rpow (by linarith) (div_nonneg hb.le m0.le)
    have := (le_mul_of_one_le_right (A t).P0.le this).trans (A t).Pw
    linarith [(A t).wu, (A t).u1]
  have Q1 : ∀ t, Q t ≤ 1 := fun t => by
    refine (A t).Q2.trans ?_
    rw [div_le_one (lt_min (by positivity) two_pos)]
    exact le_min (Real.one_le_rpow (by norm_num) a0.le) one_le_two
  have CY0 : 0 ≤ CY := by
    have := (abs_nonneg _).trans (bY 0); simpa using this
  -- the weight
  set W : ℝ → ℝ := fun t => exp (∫ s in (0:ℝ)..t, D.W' s) with hW
  have W0 : ∀ t, 0 < W t := fun t => exp_pos _
  have dW : ∀ t, HasDerivAt W (W t * D.W' t) t := fun t =>
    (D.cW.integral_hasStrictDerivAt 0 t).hasDerivAt.exp
  have cWW : Continuous W := continuous_iff_continuousAt.2 fun t => (dW t).continuousAt
  have WL : ∀ t ≤ 0, W t ≤ exp ((D.ε - 2 * (1 - b)) * t) := fun t ht => by
    refine exp_le_exp.2 ?_
    have := intervalIntegral.integral_mono_on (μ := volume) ht (_root_.intervalIntegrable_const (c := D.ε - 2 * (1 - b)))
      (D.cW.intervalIntegrable _ _) fun x _ => D.Wlo x
    rw [intervalIntegral.integral_symm]
    simp only [intervalIntegral.integral_const, smul_eq_mul] at this
    linarith
  have WR : ∀ t, 0 ≤ t → W t ≤ exp ((2 * (1 - a) - D.ε) * t) := fun t ht => by
    refine exp_le_exp.2 ?_
    have := intervalIntegral.integral_mono_on (μ := volume) ht (D.cW.intervalIntegrable _ _)
      (_root_.intervalIntegrable_const (c := 2 * (1 - a) - D.ε)) fun x _ => D.Whi x
    simp only [intervalIntegral.integral_const, smul_eq_mul] at this
    linarith
  have EL : ∀ t : ℝ, t ≤ 0 → min (exp ((1 - b) * t)) (exp (-((1 - a) * t))) ≤ exp ((1 - b) * t) := fun t _ => min_le_left _ _
  -- square integrability against the two weights
  have sq : ∀ (R F : ℝ → ℝ), Continuous R → (∀ t, 0 < R t) → (∀ t, R t ≤ 1) → AEStronglyMeasurable F volume →
      (∀ t, |F t| ≤ CY * min (exp ((1 - b) * t)) (exp (-((1 - a) * t)))) → Integrable fun t => W t * R t * F t ^ 2 := by
    intro R F cR R0 R1 mF bF
    refine int_exp2 (((cWW.mul cR).aestronglyMeasurable).mul (mF.pow 2)) (K := CY^2) D.ε0 ?_ ?_
    all_goals
      intro t ht
      rw [abs_of_nonneg (mul_nonneg (mul_nonneg (W0 t).le (R0 t).le) (sq_nonneg _))]
    · have h1 : F t ^ 2 ≤ (CY * exp ((1 - b) * t)) ^ 2 := by
        rw [← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) ((bF t).trans (mul_le_mul_of_nonneg_left (min_le_left _ _) CY0)) 2
      have h2 : W t * R t ≤ exp ((D.ε - 2 * (1 - b)) * t) :=
        (mul_le_of_le_one_right (W0 t).le (R1 t)).trans (WL t ht)
      refine (mul_le_mul h2 h1 (sq_nonneg _) (exp_pos _).le).trans_eq ?_
      rw [mul_pow, ← exp_nat_mul, mul_left_comm, ← exp_add]; push_cast; ring_nf
    · have h1 : F t ^ 2 ≤ (CY * exp (-((1 - a) * t))) ^ 2 := by
        rw [← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) ((bF t).trans (mul_le_mul_of_nonneg_left (min_le_right _ _) CY0)) 2
      have h2 : W t * R t ≤ exp ((2 * (1 - a) - D.ε) * t) :=
        (mul_le_of_le_one_right (W0 t).le (R1 t)).trans (WR t ht)
      refine (mul_le_mul h2 h1 (sq_nonneg _) (exp_pos _).le).trans_eq ?_
      rw [mul_pow, ← exp_nat_mul, mul_left_comm, ← exp_add]; push_cast; ring_nf
  have mY' : AEStronglyMeasurable (PrimRHS a b P Q Y) volume := by
    rw [show PrimRHS a b P Q Y = deriv Y from funext fun t => ((dY t).deriv).symm]
    exact (measurable_deriv Y).aestronglyMeasurable
  -- the two short channels
  have Qpos := fun t => (A t).Q0
  have Ppos := fun t => (A t).P0
  have dMa : ∀ t, HasDerivAt (fun t => W t * Q t) (W t * Q t * (D.W' t + (1 - a - w t))) t := fun t =>
    ((dW t).mul (PQ t).2.1).congr_deriv (by ring)
  have dMb : ∀ t, HasDerivAt (fun t => W t * P t) (W t * P t * (D.W' t + (1 - b - u t))) t := fun t =>
    ((dW t).mul (PQ t).1).congr_deriv (by
      change _ = W t * P t * (D.W' t + (1 - b - u t))
      ring)
  have ga : ∀ t, |(a - b) + (D.W' t + (1 - a - w t)) / 2| ≤ 1 - D.δ := D.ga
  have gb : ∀ t, |0 + (D.W' t + (1 - b - u t)) / 2| ≤ 1 - D.δ := fun t => by rw [zero_add]; exact D.gb t
  have g1a : ∀ t, D.δ ≤ 1 - (a - b) - (D.W' t + (1 - a - w t)) / 2 := fun t => by linarith [(abs_le.1 (ga t)).2]
  have g2a : ∀ t, D.δ ≤ 1 + (a - b) + (D.W' t + (1 - a - w t)) / 2 := fun t => by linarith [(abs_le.1 (ga t)).1]
  have g1b : ∀ t, D.δ ≤ 1 - 0 - (D.W' t + (1 - b - u t)) / 2 := fun t => by linarith [(abs_le.1 (gb t)).2]
  have g2b : ∀ t, D.δ ≤ 1 + 0 + (D.W' t + (1 - b - u t)) / 2 := fun t => by linarith [(abs_le.1 (gb t)).1]
  have i1a := sq Q Y cQ Qpos Q1 cY.aestronglyMeasurable bY
  have i2a := sq Q _ cQ Qpos Q1 mY' bY'
  have i1b := sq P Y cP Ppos P1 cY.aestronglyMeasurable bY
  have i2b := sq P _ cP Ppos P1 mY' bY'
  have ca := And.intro (D.Ha _ Y _ (fun t => mul_pos (W0 t) (Qpos t)) dMa dY i1a i2a)
    (Smol1.short_int (j := a) (τ := a - b) a0 a1 d0.le (by linarith) D.δ0 (fun t => mul_pos (W0 t) (Qpos t)) dMa dY g1a g2a i1a i2a)
  have cb := And.intro (D.Hb _ Y _ (fun t => mul_pos (W0 t) (Ppos t)) dMb dY i1b i2b)
    (Smol1.short_int (j := b) (τ := 0) hb b1 le_rfl one_pos D.δ0 (fun t => mul_pos (W0 t) (Ppos t)) dMb dY g1b g2b i1b i2b)
  obtain ⟨Ca, hCa⟩ : ∃ C, ∀ t, |D.Ka t| ≤ C := ⟨_, D.bKa⟩
  obtain ⟨Cb, hCb⟩ : ∃ C, ∀ t, |D.Kb t| ≤ C := ⟨_, D.bKb⟩
  have mu : Measurable u := by
    have e : u = fun t => 1 - b - deriv P t / P t := funext fun t => by
      rw [(PQ t).1.deriv, mul_div_cancel_left₀ _ (Ppos t).ne']; ring
    rw [e]; exact ((measurable_deriv P).div cP.measurable).const_sub _
  have mw : Measurable w :=
    (continuous_iff_continuousAt.2 fun t => (PQ t).2.2.continuousAt).measurable
  have mKa := D.mKa
  have mKb := D.mKb
  -- boundary terms
  set F : ℝ → ℝ := fun t => W t * D.r t ^ 2 * Rf (a - b) Y t ^ 2 with hF
  have bY2 : ∀ t, |Y t| ≤ CY * exp (-((1 - a) * t)) := fun t =>
    (bY t).trans (mul_le_mul_of_nonneg_left (min_le_right _ _) CY0)
  have bY1 : ∀ t, |Y t| ≤ CY * exp ((1 - b) * t) := fun t =>
    (bY t).trans (mul_le_mul_of_nonneg_left (min_le_left _ _) CY0)
  set f : ℝ → ℝ := fun x => exp (-((a - b) * x)) * Y x with hf
  have If : Integrable f := by
    refine int_exp2 (by fun_prop) (K := CY) (ε := 1 - a) n0 (fun t ht => ?_) (fun t ht => ?_)
    all_goals rw [hf]; simp only; rw [abs_mul, abs_of_pos (exp_pos _)]
    · refine (mul_le_mul_of_nonneg_left (bY1 t) (exp_pos _).le).trans_eq ?_
      rw [mul_left_comm, ← exp_add]; ring_nf
    · refine (mul_le_mul_of_nonneg_left (bY2 t) (exp_pos _).le).trans ?_
      rw [mul_left_comm, ← exp_add]
      refine mul_le_mul_of_nonneg_left (exp_le_exp.2 ?_) CY0
      nlinarith [mul_nonneg d0.le ht]
  have eR : ∀ t, Rf (a - b) Y t = exp ((a - b) * t) * ∫ x in Ioi t, f x := fun t => by
    have h := (measurePreserving_add_right volume t).setIntegral_preimage_emb (measurableEmbedding_addRight t) f (Ioi t)
    rw [show (fun x => x + t) ⁻¹' Ioi t = Ioi 0 by ext x; simp] at h
    rw [← h, Rf, ← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun y => ?_)
    simp only [hf]
    rw [← mul_assoc, ← exp_add]; ring_nf
  have tI : Tendsto (fun t => ∫ x in Ioi t, f x) atBot (𝓝 (∫ x, f x)) := by
    have h := intervalIntegral_tendsto_integral_Ioi (μ := volume) (f := f) 0 If.integrableOn tendsto_id
    have h2 : Tendsto (fun t => (∫ x in (t:ℝ)..0, f x) + ∫ x in Ioi 0, f x) atBot
        (𝓝 ((∫ x in Iic 0, f x) + ∫ x in Ioi 0, f x)) :=
      (intervalIntegral_tendsto_integral_Iic (μ := volume) (f := f) 0 If.integrableOn tendsto_id).add_const _
    rw [intervalIntegral.integral_Iic_add_Ioi If.integrableOn If.integrableOn] at h2
    refine h2.congr fun t => ?_
    exact intervalIntegral.integral_interval_add_Ioi If.integrableOn If.integrableOn
  have lim : ∃ l, Tendsto F atBot (𝓝 l) := by
    set G : ℝ → ℝ := fun t => W t * D.r t ^ 2 * exp (2 * (a - b) * t) with hG
    have dG : ∀ t, HasDerivAt G (G t * (2 * (a - b) + D.W' t + 2 * D.r' t)) t := fun t => by
      have := ((dW t).mul ((D.dr t).pow 2)).mul (((hasDerivAt_id t).const_mul (2 * (a - b))).exp)
      refine this.congr_deriv ?_
      simp only [hG, id, Pi.mul_apply, Pi.pow_apply]; push_cast; ring
    have G0 : ∀ t, 0 ≤ G t := fun t => by
      have := (W0 t).le; simp only [hG]; positivity
    have mono : Monotone G := monotone_of_deriv_nonneg (fun t => (dG t).differentiableAt) fun t => by
      rw [(dG t).deriv]; exact mul_nonneg (G0 t) (D.J0 t).le
    have hb' : BddBelow (range G) := ⟨0, by rintro _ ⟨t, rfl⟩; exact G0 t⟩
    refine ⟨_, ((tendsto_atBot_ciInf mono hb').mul (tI.pow 2)).congr fun t => ?_⟩
    simp only [hF, hG, eR]
    have : exp (2 * (a - b) * t) = exp ((a - b) * t) ^ 2 := by
      rw [← exp_nat_mul]; push_cast; ring_nf
    rw [this]; ring
  have limR : Tendsto F atTop (𝓝 0) := by
    have c0 : 0 ≤ D.C := (D.r0 0).1.le.trans (D.r0 0).2
    have hn : 0 < 1 - a + (a - b) := by linarith
    have bR : ∀ t, 0 ≤ t → |Rf (a - b) Y t| ≤ CY * exp (-((1 - a) * t)) / (1 - a + (a - b)) := fun t _ => by
      have I : IntegrableOn (fun y => CY * exp (-((1 - a) * t)) * exp (-(1 - a + (a - b)) * y)) (Ioi 0) :=
        (integrableOn_exp_mul_Ioi (neg_lt_zero.2 hn) 0).const_mul _
      have := norm_integral_le_of_norm_le I (f := fun y => exp (-((a - b) * y)) * Y (t + y)) (ae_of_all _ fun y => by
        rw [Real.norm_eq_abs, abs_mul, abs_of_pos (exp_pos _)]
        refine (mul_le_mul_of_nonneg_left (bY2 _) (exp_pos _).le).trans_eq ?_
        rw [mul_left_comm, mul_assoc, ← exp_add, ← exp_add]; ring_nf)
      rw [integral_const_mul, integral_exp_mul_Ioi (neg_lt_zero.2 hn) 0] at this
      rw [Real.norm_eq_abs] at this
      refine this.trans_eq ?_
      rw [mul_zero, exp_zero, neg_div_neg_eq, mul_one_div]
    have key : ∀ t, 0 ≤ t → F t ≤ D.C ^ 2 * (CY / (1 - a + (a - b))) ^ 2 * exp (-(D.ε * t)) := fun t ht => by
      have h1 : Rf (a - b) Y t ^ 2 ≤ (CY / (1 - a + (a - b)) * exp (-((1 - a) * t))) ^ 2 := by
        rw [← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) ((bR t ht).trans_eq (by ring)) 2
      have h2 : D.r t ^ 2 ≤ D.C ^ 2 := pow_le_pow_left₀ (D.r0 t).1.le (D.r0 t).2 2
      refine (mul_le_mul (mul_le_mul (WR t ht) h2 (sq_nonneg _) (exp_pos _).le) h1 (sq_nonneg _)
        (mul_nonneg (exp_pos _).le (sq_nonneg _))).trans_eq ?_
      have : exp (-(D.ε * t)) = exp ((2 * (1 - a) - D.ε) * t) * exp (-((1 - a) * t)) ^ 2 := by
        rw [← exp_nat_mul, ← exp_add]; push_cast; ring_nf
      rw [this]; ring
    refine squeeze_zero' (Eventually.of_forall fun t => ?_) ((eventually_ge_atTop 0).mono key) ?_
    · have := (W0 t).le; simp only [hF]; positivity
    have := (tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_id.const_mul_atTop D.ε0)).const_mul
      (D.C ^ 2 * (CY / (1 - a + (a - b))) ^ 2)
    simpa using this
  -- assemble
  set K := max (max (max D.C CY) (max Ca Cb)) (max (max 1 (4 : ℝ)) (2 * (1 - b) + 2 * (1 - a))) with hK
  have k1 : D.C ≤ K := le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_max_left _ _))
  have k2 : CY ≤ K := le_trans (le_max_right _ _) (le_trans (le_max_left _ _) (le_max_left _ _))
  have k3 : Ca ≤ K := le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_left _ _))
  have k4 : Cb ≤ K := le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_left _ _))
  have k5 : 1 ≤ K := le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_max_right _ _))
  have k6 : 2 * (1 - b) + 2 * (1 - a) ≤ K := le_trans (le_max_right _ _) (le_max_right _ _)
  have K0 : 0 ≤ K := zero_le_one.trans k5
  refine Smol1.prim_future hb hab hs (W := W) (W' := D.W') (r := D.r) (r' := D.r') (Ka := D.Ka) (Kb := D.Kb) (C := K)
    (ε := D.ε) D.ε0 (fun t => ⟨Ppos t, (P1 t).trans k5, Qpos t, (Q1 t).trans k5⟩) cP cQ dY
    (fun t => (bY t).trans (mul_le_mul_of_nonneg_right k2 (le_min (exp_pos _).le (exp_pos _).le)))
    W0 dW (fun t => ?_) (fun t ht => (WL t ht).trans (le_mul_of_one_le_left (exp_pos _).le k5))
    (fun t ht => (WR t ht).trans (le_mul_of_one_le_left (exp_pos _).le k5))
    (fun t => ⟨(D.r0 t).1, (D.r0 t).2.trans k1⟩) D.dr (fun t => (D.br t).trans k1) lim limR ca.1 cb.1 ca.2
    (by simpa only [add_zero] using cb.2) (fun t => ⟨(hCa t).trans k3, (hCb t).trans k4⟩) mKa mKb D.J0 D.sign
  have := D.Wlo t; have := D.Whi t; have := D.ε0
  rw [abs_le]; constructor <;> linarith
end

end Smol1
