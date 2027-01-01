import Pos.Prim2
/-! The two primitive tests. -/
open MeasureTheory Set Filter Topology Real Bio.smoluchowski_self_similar_uniqueness
namespace Smol1

def PrB (f : ℝ → ℝ) (K α β : ℝ) : Prop := (∀ t ≤ 0, |f t| ≤ K * exp (α * t)) ∧ (∀ t, 0 ≤ t → |f t| ≤ K * exp (-(β * t)))

lemma pr_exp {h : ℝ → ℝ} {K ε : ℝ} (ε0 : 0 < ε) (mh : Measurable h) (b : PrB h K ε ε) :
    Integrable h ∧ Tendsto h atTop (𝓝 0) ∧ Tendsto h atBot (𝓝 0) := by
  refine ⟨?_, ?_, ?_⟩
  · rw [← integrableOn_univ, ← Iic_union_Ioi (a := (0:ℝ))]
    refine IntegrableOn.union ?_ ?_
    · exact ((integrableOn_exp_mul_Iic ε0 0).const_mul K).mono' mh.aestronglyMeasurable
        ((ae_restrict_iff' measurableSet_Iic).2 (.of_forall fun t ht => b.1 t ht))
    · exact ((exp_neg_integrableOn_Ioi 0 ε0).const_mul K).mono' mh.aestronglyMeasurable
        ((ae_restrict_iff' measurableSet_Ioi).2 (.of_forall fun t (ht : 0 < t) => by
          rw [neg_mul]; exact b.2 t ht.le))
  · have l : Tendsto (fun t => K * exp (-(ε * t))) atTop (𝓝 (K * 0)) :=
      (tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_id.const_mul_atTop ε0)).const_mul K
    rw [mul_zero] at l
    exact squeeze_zero_norm' ((eventually_ge_atTop 0).mono fun t ht => b.2 t ht) l
  · have l : Tendsto (fun t => K * exp (ε * t)) atBot (𝓝 (K * 0)) :=
      (tendsto_exp_atBot.comp (tendsto_id.const_mul_atBot ε0)).const_mul K
    rw [mul_zero] at l
    exact squeeze_zero_norm' ((eventually_le_atBot 0).mono fun t ht => b.1 t ht) l

lemma pr_prod {f g : ℝ → ℝ} {K L α β γ δ ε κ : ℝ} (bf : PrB f K α β) (bg : PrB g L γ δ) (h1 : κ ≤ α + γ) (h2 : ε ≤ β + δ) :
    PrB (fun t => f t * g t) (K * L) κ ε := by
  have K0 : 0 ≤ K := by
    have := (abs_nonneg _).trans (bf.1 0 le_rfl); rwa [mul_zero, exp_zero, mul_one] at this
  have L0 : 0 ≤ L := by
    have := (abs_nonneg _).trans (bg.1 0 le_rfl); rwa [mul_zero, exp_zero, mul_one] at this
  constructor
  · intro t ht
    rw [abs_mul]
    refine (mul_le_mul (bf.1 t ht) (bg.1 t ht) (abs_nonneg _) (mul_nonneg K0 (exp_pos _).le)).trans ?_
    rw [mul_mul_mul_comm, ← exp_add]
    exact mul_le_mul_of_nonneg_left (exp_le_exp.2 (by nlinarith)) (mul_nonneg K0 L0)
  · intro t ht
    rw [abs_mul]
    refine (mul_le_mul (bf.2 t ht) (bg.2 t ht) (abs_nonneg _) (mul_nonneg K0 (exp_pos _).le)).trans ?_
    rw [mul_mul_mul_comm, ← exp_add]
    exact mul_le_mul_of_nonneg_left (exp_le_exp.2 (by nlinarith)) (mul_nonneg K0 L0)

lemma pr_of {f : ℝ → ℝ} {K α β : ℝ} (h1 : ∀ t, |f t| ≤ K * exp (α * t)) (h2 : ∀ t, |f t| ≤ K * exp (-(β * t))) :
    PrB f K α β := ⟨fun t _ => h1 t, fun t _ => h2 t⟩

lemma pr_Lbd {ρ κ C : ℝ} {f : ℝ → ℝ} (h : 0 < ρ + κ) (b : ∀ t, |f t| ≤ C * exp (κ * t)) (t : ℝ) :
    |Lf ρ f t| ≤ C / (ρ + κ) * exp (κ * t) := by
  have e : ∀ y, exp (-(ρ * y)) * (C * exp (κ * (t - y))) = C * exp (κ * t) * exp (-((ρ + κ) * y)) := fun y => by
    rw [mul_left_comm, mul_assoc, ← exp_add, ← exp_add]; congr 2; ring
  have l := norm_integral_le_of_norm_le (μ := volume.restrict (Ioi 0)) (f := fun y => exp (-(ρ * y)) * f (t - y))
    ((pr_eint h).1.const_mul (C * exp (κ * t))) (.of_forall fun y => by
      rw [norm_mul, norm_of_nonneg (exp_pos _).le, ← e]
      exact mul_le_mul_of_nonneg_left (b _) (exp_pos _).le)
  rw [integral_const_mul, (pr_eint h).2] at l
  exact l.trans_eq (by ring)

lemma pr_Rbd {ρ κ C : ℝ} {f : ℝ → ℝ} (h : 0 < ρ - κ) (b : ∀ t, |f t| ≤ C * exp (κ * t)) (t : ℝ) :
    |Rf ρ f t| ≤ C / (ρ - κ) * exp (κ * t) := by
  have e : ∀ y, exp (-(ρ * y)) * (C * exp (κ * (t + y))) = C * exp (κ * t) * exp (-((ρ - κ) * y)) := fun y => by
    rw [mul_left_comm, mul_assoc, ← exp_add, ← exp_add]; congr 2; ring
  have l := norm_integral_le_of_norm_le (μ := volume.restrict (Ioi 0)) (f := fun y => exp (-(ρ * y)) * f (t + y))
    ((pr_eint h).1.const_mul (C * exp (κ * t))) (.of_forall fun y => by
      rw [norm_mul, norm_of_nonneg (exp_pos _).le, ← e]
      exact mul_le_mul_of_nonneg_left (b _) (exp_pos _).le)
  rw [integral_const_mul, (pr_eint h).2] at l
  exact l.trans_eq (by ring)

/-- `L Y`, `R Y` keep the two-sided bound of `Y` -/
lemma pr_Y {a b C : ℝ} {Y : ℝ → ℝ} (hb : 0 < b) (hab : b < a) (hs : a + b < 1) (cY : Continuous Y)
    (bY : ∀ t, |Y t| ≤ C * min (exp ((1 - b) * t)) (exp (-((1 - a) * t)))) :
    0 ≤ C ∧ PrB Y C (1 - b) (1 - a) ∧ PrB (Lf (1 - (a - b)) Y) (C / (1 - (a - b) - (1 - a))) (1 - b) (1 - a) ∧
    PrB (Lf 1 Y) (C / (1 - (1 - a))) (1 - b) (1 - a) ∧
    (∃ K, PrB (Rf (a - b) Y) K (a - b) (1 - a)) ∧
    (∀ t, HasDerivAt (Lf (1 - (a - b)) Y) (Y t - (1 - (a - b)) * Lf (1 - (a - b)) Y t) t) ∧
    (∀ t, HasDerivAt (Rf (a - b) Y) ((a - b) * Rf (a - b) Y t - Y t) t) := by
  have C0 : 0 ≤ C := by
    have h := (abs_nonneg _).trans (bY 0)
    exact nonneg_of_mul_nonneg_left h (lt_min (exp_pos _) (exp_pos _))
  have y1 : ∀ t, |Y t| ≤ C * exp ((1 - b) * t) := fun t =>
    (bY t).trans (mul_le_mul_of_nonneg_left (min_le_left _ _) C0)
  have y2 : ∀ t, |Y t| ≤ C * exp (-(1 - a) * t) := fun t => by
    rw [neg_mul]; exact (bY t).trans (mul_le_mul_of_nonneg_left (min_le_right _ _) C0)
  have y2' : ∀ t, |Y t| ≤ C * exp (-((1 - a) * t)) := fun t => by rw [← neg_mul]; exact y2 t
  have L : ∀ ρ, 0 < ρ + (1 - b) → 0 < ρ - (1 - a) → PrB (Lf ρ Y) (C / (ρ - (1 - a))) (1 - b) (1 - a) := by
    intro ρ h1 h2
    refine pr_of (fun t => (pr_Lbd h1 y1 t).trans ?_) (fun t => ?_)
    · exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_left C0 h2 (by linarith)) (exp_pos _).le
    · have := pr_Lbd (ρ := ρ) (κ := -(1 - a)) (by linarith) y2 t
      rwa [neg_mul, ← sub_eq_add_neg] at this
  -- integrability of `e^{-(a-b)s} Y`
  have iz : Integrable fun s => exp (-((a - b) * s)) * Y s := by
    have e : PrB (fun s => exp (-((a - b) * s))) 1 (-(a - b)) (a - b) :=
      pr_of (fun t => by rw [abs_of_pos (exp_pos _), one_mul, neg_mul])
        (fun t => by rw [abs_of_pos (exp_pos _), one_mul])
    refine (pr_exp (K := 1 * C) (ε := 1 - a) (by linarith) (by fun_prop) ?_).1
    exact pr_prod e (pr_of y1 y2') (by linarith) (by linarith)
  set K0 := ∫ s, |exp (-((a - b) * s)) * Y s|
  have z1 : ∀ t, |Rf (a - b) Y t| ≤ K0 * exp ((a - b) * t) := fun t => by
    rw [pr_Rf_eq, abs_mul, abs_of_pos (exp_pos _), mul_comm]
    exact mul_le_mul_of_nonneg_right ((abs_integral_le_integral_abs).trans
      (setIntegral_le_integral iz.abs (.of_forall fun _ => abs_nonneg _))) (exp_pos _).le
  have z2 : ∀ t, |Rf (a - b) Y t| ≤ C / (a - b - -(1 - a)) * exp (-((1 - a) * t)) := fun t => by
    have := pr_Rbd (ρ := a - b) (κ := -(1 - a)) (by linarith) y2 t
    rwa [neg_mul] at this
  refine ⟨C0, pr_of y1 y2', L _ (by linarith) (by linarith), L 1 (by linarith) (by linarith),
    ⟨max K0 (C / (a - b - -(1 - a))), fun t _ => ?_, fun t _ => ?_⟩, ?_, ?_⟩
  · exact (z1 t).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (exp_pos _).le)
  · exact (z2 t).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (exp_pos _).le)
  · refine pr_Lf_deriv cY fun t => ?_
    refine ((exp_neg_integrableOn_Ioi t (b := 1 - (a - b) + (1 - b)) (by linarith)).const_mul C).mono'
      (Measurable.aestronglyMeasurable (by fun_prop)) (.of_forall fun s => ?_)
    rw [norm_mul, norm_of_nonneg (exp_pos _).le]
    refine (mul_le_mul_of_nonneg_left (y1 (-s)) (exp_pos _).le).trans_eq ?_
    rw [mul_left_comm, ← exp_add]; congr 2; ring
  · exact pr_Rf_deriv cY fun t => iz.integrableOn

/-- the common part: `∫ I ≤ 0` -/
lemma pr_I {a b C : ℝ} (hb : 0 < b) (hab : b < a) (hs : a + b < 1) {P Q Y W W' Ka Kb V : ℝ → ℝ}
    (PQ : ∀ t, 0 < P t ∧ P t ≤ C ∧ 0 < Q t ∧ Q t ≤ C) (cP : Continuous P) (cQ : Continuous Q)
    (dY : ∀ t, HasDerivAt Y (PrimRHS a b P Q Y t) t) (cY : Continuous Y)
    (dW : ∀ t, HasDerivAt W (W t * W' t) t) {B : ℝ} (bW : ∀ t, |W' t| ≤ B) (mW' : Measurable W')
    (mKa : Measurable Ka) (mKb : Measurable Kb) (bK : ∀ t, |Ka t| ≤ C ∧ |Kb t| ≤ C)
    (i1 : Integrable fun t => W t * Y t ^ 2)
    (iV : Integrable fun t => W t * Q t * Y t * V t)
    (iU : Integrable fun t => W t * Q t * Y t * Lf (1 - (a - b)) Y t)
    (iL : Integrable fun t => W t * P t * Y t * Lf 1 Y t)
    (iZ : Integrable fun t => W t * Q t * Y t * Rf (a - b) Y t)
    (ia : Integrable fun t => W t * Q t * Y t * ∑' i : ℕ, hc a (i + 1) * (Y t - (i + 1 + (a - b)) * Rf (i + 1 + (a - b)) Y t))
    (ib : Integrable fun t => W t * P t * Y t * ∑' i : ℕ, hc b (i + 1) * (Y t - (i + 1) * Rf (i + 1) Y t))
    (sa : ∫ t, W t * Q t * Ka t * Y t ^ 2 ≤ ∫ t, W t * Q t * Y t * ((1 - a ^ 2 - a) * Y t + V t
        + ∑' i : ℕ, hc a (i + 1) * (Y t - (i + 1 + (a - b)) * Rf (i + 1 + (a - b)) Y t)))
    (sb : ∫ t, W t * P t * Kb t * Y t ^ 2 ≤ ∫ t, W t * P t * Y t * ((1 - b ^ 2 - b) * Y t + b * Lf 1 Y t
        + ∑' i : ℕ, hc b (i + 1) * (Y t - (i + 1) * Rf (i + 1) Y t))) :
    let I := fun t => W t * (Ka t * Q t / Gamma (2 - a) + Kb t * P t / Gamma (2 - b) - W' t / 2) * Y t ^ 2
      + (Gamma (2 - a))⁻¹ * (W t * Q t * Y t * (a * (1 - (a - b)) * Lf (1 - (a - b)) Y t - V t))
      - (Gamma (2 - a))⁻¹ * ((1 - a ^ 2) * (a - b)) * (W t * Q t * Y t * Rf (a - b) Y t)
    Integrable I ∧ ∫ t, I t ≤ 0 := by
  intro I
  have cW : Continuous W := continuous_iff_continuousAt.2 fun t => (dW t).continuousAt
  have C0 : 0 ≤ C := (abs_nonneg _).trans (bK 0).1
  have bd : ∀ (g h : ℝ → ℝ) (c : ℝ), Measurable g → (∀ t, |g t| ≤ c) → Integrable h → Integrable fun t => g t * h t :=
    fun g h c mg bg ih => ih.bdd_mul mg.aestronglyMeasurable (.of_forall bg)
  have aP : ∀ t, |P t| ≤ C := fun t => by rw [abs_of_pos (PQ t).1]; exact (PQ t).2.1
  have aQ : ∀ t, |Q t| ≤ C := fun t => by rw [abs_of_pos (PQ t).2.2.1]; exact (PQ t).2.2.2
  have jQ : Integrable fun t => W t * Q t * Y t ^ 2 :=
    (bd Q _ C cQ.measurable aQ i1).congr (.of_forall fun t => by ring)
  have jP : Integrable fun t => W t * P t * Y t ^ 2 :=
    (bd P _ C cP.measurable aP i1).congr (.of_forall fun t => by ring)
  have kQ : Integrable fun t => W t * Q t * Ka t * Y t ^ 2 :=
    (bd Ka _ C mKa (fun t => (bK t).1) jQ).congr (.of_forall fun t => by ring)
  have kP : Integrable fun t => W t * P t * Kb t * Y t ^ 2 :=
    (bd Kb _ C mKb (fun t => (bK t).2) jP).congr (.of_forall fun t => by ring)
  have iw : Integrable fun t => W t * W' t * Y t ^ 2 :=
    (bd W' _ B mW' bW i1).congr (.of_forall fun t => by ring)
  -- boundary identity
  set SA := fun t => ∑' i : ℕ, hc a (i + 1) * (Y t - (i + 1 + (a - b)) * Rf (i + 1 + (a - b)) Y t) with hSA
  set SB := fun t => ∑' i : ℕ, hc b (i + 1) * (Y t - (i + 1) * Rf (i + 1) Y t) with hSB
  set ga := (Gamma (2 - a))⁻¹ with hga
  set gb := (Gamma (2 - b))⁻¹ with hgb
  have ga0 : 0 ≤ ga := inv_nonneg.2 (Gamma_pos_of_pos (by linarith)).le
  have gb0 : 0 ≤ gb := inv_nonneg.2 (Gamma_pos_of_pos (by linarith)).le
  have iA : Integrable fun t => W t * Q t * Y t * ((1 - a ^ 2 - a) * Y t + V t + SA t) := by
    refine (((jQ.const_mul (1 - a ^ 2 - a)).add iV).add ia).congr (.of_forall fun t => ?_)
    simp only [Pi.add_apply]; ring
  have iB : Integrable fun t => W t * P t * Y t * ((1 - b ^ 2 - b) * Y t + b * Lf 1 Y t + SB t) := by
    refine (((jP.const_mul (1 - b ^ 2 - b)).add (iL.const_mul b)).add ib).congr (.of_forall fun t => ?_)
    simp only [Pi.add_apply]; ring
  have iVU : Integrable fun t => W t * Q t * Y t * (a * (1 - (a - b)) * Lf (1 - (a - b)) Y t - V t) := by
    refine ((iU.const_mul (a * (1 - (a - b)))).sub iV).congr (.of_forall fun t => ?_)
    simp only [Pi.sub_apply]; ring
  have d : ∀ t, HasDerivAt (fun t => W t * Y t ^ 2 / 2)
      (W t * W' t * Y t ^ 2 / 2 + W t * Y t * PrimRHS a b P Q Y t) t := fun t =>
    (((dW t).mul ((dY t).pow 2)).div_const 2).congr_deriv (by simp only [Pi.pow_apply]; ring)
  have eY : ∀ t, W t * Y t * PrimRHS a b P Q Y t =
      -(ga * (W t * Q t * Y t * ((1 - a ^ 2 - a) * Y t + V t + SA t)))
      - gb * (W t * P t * Y t * ((1 - b ^ 2 - b) * Y t + b * Lf 1 Y t + SB t))
      - ga * (W t * Q t * Y t * (a * (1 - (a - b)) * Lf (1 - (a - b)) Y t - V t))
      + ga * ((1 - a ^ 2) * (a - b)) * (W t * Q t * Y t * Rf (a - b) Y t) := fun t => by
    simp only [PrimRHS, hSA, hSB, ← hga, ← hgb]; ring
  have i1' := (iA.const_mul ga).neg
  have i2' := iB.const_mul gb
  have i3' := iVU.const_mul ga
  have i4' := iZ.const_mul (ga * ((1 - a ^ 2) * (a - b)))
  have i12 := i1'.sub i2'
  have i123 := i12.sub i3'
  have iR : Integrable fun t => W t * Y t * PrimRHS a b P Q Y t := by
    refine (i123.add i4').congr (.of_forall fun t => ?_)
    exact (eY t).symm
  have z := integral_eq_zero_of_hasDerivAt_of_integrable d ((iw.div_const 2).add iR) (i1.div_const 2)
  rw [integral_add (iw.div_const 2) iR, integral_div] at z
  have eR : ∫ t, W t * Y t * PrimRHS a b P Q Y t =
      -(ga * ∫ t, W t * Q t * Y t * ((1 - a ^ 2 - a) * Y t + V t + SA t))
      - gb * (∫ t, W t * P t * Y t * ((1 - b ^ 2 - b) * Y t + b * Lf 1 Y t + SB t))
      - ga * (∫ t, W t * Q t * Y t * (a * (1 - (a - b)) * Lf (1 - (a - b)) Y t - V t))
      + ga * ((1 - a ^ 2) * (a - b)) * ∫ t, W t * Q t * Y t * Rf (a - b) Y t := by
    simp only [← integral_const_mul, ← integral_neg]
    erw [← integral_sub i1' i2', ← integral_sub i12 i3', ← integral_add i123 i4']
    congr 1; funext t; rw [eY]; rfl
  -- assemble
  have j1 := (kQ.const_mul ga).add (kP.const_mul gb)
  have j2 := j1.sub (iw.div_const 2)
  have eI : I = fun t => ga * (W t * Q t * Ka t * Y t ^ 2) + gb * (W t * P t * Kb t * Y t ^ 2) - W t * W' t * Y t ^ 2 / 2
      + ga * (W t * Q t * Y t * (a * (1 - (a - b)) * Lf (1 - (a - b)) Y t - V t))
      - ga * ((1 - a ^ 2) * (a - b)) * (W t * Q t * Y t * Rf (a - b) Y t) := by
    funext t
    simp only [I, div_eq_mul_inv, ← hga, ← hgb]; ring
  have j3 := j2.add i3'
  rw [eI]
  refine ⟨j3.sub i4', ?_⟩
  erw [integral_sub j3 i4', integral_add j2 i3', integral_sub j1 (iw.div_const 2),
    integral_add (kQ.const_mul ga) (kP.const_mul gb)]
  simp only [integral_const_mul, integral_div]
  have h1 := mul_le_mul_of_nonneg_left sa ga0
  have h2 := mul_le_mul_of_nonneg_left sb gb0
  linarith

lemma pr_bdd {f : ℝ → ℝ} {l m : ℝ} (c : Continuous f) (h1 : Tendsto f atBot (𝓝 l)) (h2 : Tendsto f atTop (𝓝 m)) :
    ∃ B, ∀ t, f t ≤ B := by
  obtain ⟨x, hx⟩ := eventually_atBot.1 (h1.eventually_le_const (lt_add_one l))
  obtain ⟨y, hy⟩ := eventually_atTop.1 (h2.eventually_le_const (lt_add_one m))
  obtain ⟨B, hB⟩ := (isCompact_Icc (a := x) (b := y)).bddAbove_image c.continuousOn
  refine ⟨max B (max (l + 1) (m + 1)), fun t => ?_⟩
  rcases le_total t x with h | h
  · exact (hx t h).trans ((le_max_left _ _).trans (le_max_right _ _))
  rcases le_total y t with h' | h'
  · exact (hy t h').trans ((le_max_right _ _).trans (le_max_right _ _))
  exact (hB (mem_image_of_mem f ⟨h, h'⟩)).trans (le_max_left _ _)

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
        - (2 * (a - b) + W' t + 2 * r' t - Js) ^ 2 / (2 * (2 * (a - b) + W' t + 2 * r' t))) : Y = 0 := by
  have cY : Continuous Y := continuous_iff_continuousAt.2 fun t => (dY t).continuousAt
  have cW : Continuous W := continuous_iff_continuousAt.2 fun t => (dW t).continuousAt
  have cr : Continuous r := continuous_iff_continuousAt.2 fun t => (dr t).continuousAt
  have mW' : Measurable W' := by
    have : W' = fun t => deriv W t / W t := funext fun t => by rw [(dW t).deriv, mul_div_cancel_left₀ _ (W0 t).ne']
    rw [this]; exact (measurable_deriv W).div cW.measurable
  have mr' : Measurable r' := by
    have : r' = fun t => deriv r t / r t := funext fun t => by rw [(dr t).deriv, mul_div_cancel_left₀ _ (r0 t).1.ne']
    rw [this]; exact (measurable_deriv r).div cr.measurable
  obtain ⟨C0, yB, uB, lB, ⟨KZ, zB⟩, _, dZ⟩ := pr_Y hb hab hs cY bY
  have cZ : Continuous (Rf (a - b) Y) := continuous_iff_continuousAt.2 fun t => (dZ t).continuousAt
  have C00 : 0 < C := (r0 0).1.trans_le (r0 0).2
  have wB : PrB W C (ε - 2 * (1 - b)) (-(2 * (1 - a) - ε)) :=
    ⟨fun t ht => by rw [abs_of_pos (W0 t)]; exact WL t ht,
     fun t ht => by rw [abs_of_pos (W0 t), ← neg_mul, neg_neg]; exact WR t ht⟩
  have wy := pr_prod (κ := ε - (1 - b)) (ε := -(1 - a) + ε) wB yB (by linarith) (by linarith)
  have wyf : ∀ (f : ℝ → ℝ) (K : ℝ), Continuous (fun t => f t) ∨ Measurable f → PrB f K (1 - b) (1 - a) →
      Integrable fun t => W t * Y t * f t := by
    intro f K mf bf
    have mf' : Measurable f := mf.elim (fun h => h.measurable) id
    exact (pr_exp ε0 ((cW.measurable.mul cY.measurable).mul mf')
      (pr_prod (κ := ε) (ε := ε) wy bf (by linarith) (by linarith))).1
  have i1 : Integrable fun t => W t * Y t ^ 2 :=
    (wyf Y C (.inr cY.measurable) yB).congr (.of_forall fun t => by ring)
  have aP : ∀ t, |P t| ≤ C := fun t => by rw [abs_of_pos (PQ t).1]; exact (PQ t).2.1
  have aQ : ∀ t, |Q t| ≤ C := fun t => by rw [abs_of_pos (PQ t).2.2.1]; exact (PQ t).2.2.2
  have mU : Measurable (Lf (1 - (a - b)) Y) := by
    rw [show Lf (1 - (a - b)) Y = _ from funext fun t => pr_Lf_eq _ _ t]
    exact (pr_Rf_meas _ (cY.measurable.comp measurable_neg)).comp measurable_neg
  have mL : Measurable (Lf 1 Y) := by
    rw [show Lf 1 Y = _ from funext fun t => pr_Lf_eq _ _ t]
    exact (pr_Rf_meas _ (cY.measurable.comp measurable_neg)).comp measurable_neg
  have iU : Integrable fun t => W t * Q t * Y t * Lf (1 - (a - b)) Y t :=
    ((wyf _ _ (.inr mU) uB).bdd_mul cQ.aestronglyMeasurable (.of_forall aQ)).congr (.of_forall fun t => by ring)
  have iL : Integrable fun t => W t * P t * Y t * Lf 1 Y t :=
    ((wyf _ _ (.inr mL) lB).bdd_mul cP.aestronglyMeasurable (.of_forall aP)).congr (.of_forall fun t => by ring)
  -- the long term, through the sign condition
  have Ga := Gamma_pos_of_pos (show (0:ℝ) < 2 - a by linarith)
  have Gb := Gamma_pos_of_pos (show (0:ℝ) < 2 - b by linarith)
  have d0 : 0 < a - b := sub_pos.2 hab
  have a2 : 0 < 1 - a ^ 2 := by nlinarith
  set M1 := C * C / Gamma (2 - a) + C * C / Gamma (2 - b) + (a - b) + C with hM1
  have SJ : ∀ t, (1 - a ^ 2) * Q t / Gamma (2 - a) / r t ≤ M1 := fun t => by
    have s := sign t
    simp only at s
    have q := div_nonneg (sq_nonneg (2 * (a - b) + W' t + 2 * r' t - ((a - b) * r t
      + (1 - a ^ 2) * Q t / Gamma (2 - a) / r t))) (mul_nonneg zero_le_two (J0 t).le)
    have k1 : Ka t * Q t / Gamma (2 - a) ≤ C * C / Gamma (2 - a) := by
      refine div_le_div_of_nonneg_right ?_ Ga.le
      exact mul_le_mul (le_of_abs_le (bK t).1) (PQ t).2.2.2 (PQ t).2.2.1.le C0
    have k2 : Kb t * P t / Gamma (2 - b) ≤ C * C / Gamma (2 - b) := by
      refine div_le_div_of_nonneg_right ?_ Gb.le
      exact mul_le_mul (le_of_abs_le (bK t).2) (PQ t).2.1 (PQ t).1.le C0
    have := le_of_abs_le (br t)
    have := mul_nonneg d0.le (r0 t).1.le
    linarith
  set M2 := M1 * Gamma (2 - a) / (1 - a ^ 2) with hM2
  have Qr : ∀ t, Q t ≤ M2 * r t := fun t => by
    have h := (div_le_iff₀ (r0 t).1).1 (SJ t)
    rw [div_le_iff₀ Ga] at h
    rw [hM2, div_mul_eq_mul_div, le_div_iff₀ a2]
    linarith
  have M20 : 0 ≤ M2 := nonneg_of_mul_nonneg_left ((PQ 0).2.2.1.le.trans (Qr 0)) (r0 0).1
  obtain ⟨l, hl⟩ := lim
  have cH : Continuous fun t => W t * r t ^ 2 * Rf (a - b) Y t ^ 2 := by fun_prop
  obtain ⟨BH, hBH⟩ := pr_bdd cH hl limR
  have H0 : ∀ t, 0 ≤ W t * r t ^ 2 * Rf (a - b) Y t ^ 2 := fun t =>
    mul_nonneg (mul_nonneg (W0 t).le (sq_nonneg _)) (sq_nonneg _)
  have BH0 : 0 ≤ BH := (H0 0).trans (hBH 0)
  have iZ : Integrable fun t => W t * Q t * Y t * Rf (a - b) Y t := by
    have wyy := pr_prod (κ := ε) (ε := ε) wy yB (by linarith) (by linarith)
    have sq : PrB (fun t => sqrt (W t * Y t * Y t)) (sqrt (C * C * C)) (ε / 2) (ε / 2) := by
      have e : ∀ x : ℝ, sqrt (C * C * C * exp (ε * x)) = sqrt (C * C * C) * exp (ε / 2 * x) := fun x => by
        rw [sqrt_mul (by positivity), show exp (ε * x) = exp (ε / 2 * x) ^ 2 by
          rw [← exp_nat_mul]; congr 1; push_cast; ring, sqrt_sq (exp_pos _).le]
      refine ⟨fun t ht => ?_, fun t ht => ?_⟩
      · rw [abs_of_nonneg (sqrt_nonneg _), ← e]
        exact sqrt_le_sqrt ((le_abs_self _).trans (wyy.1 t ht))
      · have h := sqrt_le_sqrt ((le_abs_self _).trans (wyy.2 t ht))
        rw [show -(ε * t) = ε * -t by ring, e] at h
        rw [abs_of_nonneg (sqrt_nonneg _), show -(ε / 2 * t) = ε / 2 * -t by ring]
        exact h
    have is := (pr_exp (half_pos ε0) (Measurable.sqrt ((cW.measurable.mul cY.measurable).mul cY.measurable)) sq).1
    refine (is.const_mul (M2 * sqrt BH)).mono'
      (((cW.mul cQ).mul cY).mul cZ).aestronglyMeasurable (.of_forall fun t => ?_)
    have e : W t * r t * |Y t| * |Rf (a - b) Y t|
        = sqrt (W t * r t ^ 2 * Rf (a - b) Y t ^ 2) * sqrt (W t * Y t * Y t) := by
      rw [← sqrt_mul (H0 t), ← sqrt_sq (mul_nonneg (mul_nonneg (mul_nonneg (W0 t).le (r0 t).1.le) (abs_nonneg _))
        (abs_nonneg _))]
      congr 1
      rw [mul_pow, mul_pow, mul_pow, sq_abs, sq_abs]; ring
    rw [norm_eq_abs, abs_mul, abs_mul, abs_mul, abs_of_pos (W0 t), abs_of_pos (PQ t).2.2.1]
    calc W t * Q t * |Y t| * |Rf (a - b) Y t| ≤ W t * (M2 * r t) * |Y t| * |Rf (a - b) Y t| :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (Qr t) (W0 t).le)
            (abs_nonneg _)) (abs_nonneg _)
      _ = M2 * (W t * r t * |Y t| * |Rf (a - b) Y t|) := by ring
      _ ≤ M2 * (sqrt BH * sqrt (W t * Y t * Y t)) := by
          rw [e]
          exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (sqrt_le_sqrt (hBH t)) (sqrt_nonneg _)) M20
      _ = M2 * sqrt BH * sqrt (W t * Y t * Y t) := by ring
  have iV : Integrable fun t => W t * Q t * Y t * (a * (1 - (a - b)) * Lf (1 - (a - b)) Y t) :=
    (iU.const_mul (a * (1 - (a - b)))).congr (.of_forall fun t => by ring)
  obtain ⟨iI, hI⟩ := pr_I hb hab hs (V := fun t => a * (1 - (a - b)) * Lf (1 - (a - b)) Y t) PQ cP cQ dY cY dW bW mW'
    mKa mKb bK i1 iV iU iL iZ ia ib (by
      unfold ShortLB at sa
      exact sa) (by
      unfold ShortLB at sb
      simpa only [sub_zero, mul_one, add_zero] using sb)
  set d := a - b with hd
  set Z := Rf d Y with hZ
  set F := fun t => d ^ 2 / 2 * (W t * r t ^ 2 * Z t ^ 2) with hF
  set F' := fun t => d ^ 2 * (W t * r t ^ 2 * Z t ^ 2 * (W' t / 2 + r' t) + W t * r t ^ 2 * Z t * (d * Z t - Y t)) with hF'
  have dF : ∀ t, HasDerivAt F (F' t) t := fun t => by
    have h := (((dW t).mul ((dr t).pow 2)).mul ((dZ t).pow 2)).const_mul (d ^ 2 / 2)
    refine h.congr_deriv ?_
    simp only [hF', Pi.pow_apply, Pi.mul_apply]; ring
  have lF : LocallyIntegrable F' := by
    have g : Continuous fun t => d ^ 2 * (W t * r t ^ 2 * Z t ^ 2 * (C / 2 + C) + |W t * r t ^ 2 * Z t * (d * Z t - Y t)|) := by
      fun_prop
    refine g.locallyIntegrable.mono (Measurable.aestronglyMeasurable (by
      have := cZ.measurable; have := cW.measurable; have := cr.measurable; have := cY.measurable
      simp only [hF']; fun_prop)) (.of_forall fun t => ?_)
    refine le_trans ?_ (le_abs_self _)
    simp only [hF', norm_mul, norm_of_nonneg (sq_nonneg d)]
    refine mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans (add_le_add ?_ ?_)) (sq_nonneg _)
    · rw [norm_mul, norm_of_nonneg (H0 t)]
      refine mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans (add_le_add ?_ ?_)) (H0 t)
      · rw [norm_div, Real.norm_two]; exact div_le_div_of_nonneg_right (bW t) zero_le_two
      · exact br t
    · rw [norm_eq_abs]
  have l0 : 0 ≤ l := ge_of_tendsto' hl H0
  have top : Tendsto F atTop (𝓝 0) := by simpa only [mul_zero] using limR.const_mul (d ^ 2 / 2)
  have bot : Tendsto F atBot (𝓝 (d ^ 2 / 2 * l)) := hl.const_mul (d ^ 2 / 2)
  refine pr_energy (c := fun t => W t * (Ka t * Q t / Gamma (2 - a) + Kb t * P t / Gamma (2 - b) + d
      - (d * r t + (1 - a ^ 2) * Q t / Gamma (2 - a) / r t) + r' t
      - (2 * d + W' t + 2 * r' t - (d * r t + (1 - a ^ 2) * Q t / Gamma (2 - a) / r t)) ^ 2 / (2 * (2 * d + W' t + 2 * r' t))))
    iI hI dF lF top bot (mul_nonneg (by positivity) l0) (fun t => mul_pos (W0 t) (sign t)) (fun t => ?_) cY
  simp only [hF', sub_self, mul_zero, add_zero]
  set S := (1 - a ^ 2) * Q t / Gamma (2 - a) with hS
  set J := 2 * d + W' t + 2 * r' t with hJ
  set Js := d * r t + S / r t with hJs
  set K := Ka t * Q t / Gamma (2 - a) + Kb t * P t / Gamma (2 - b) with hK
  have J00 : 0 < J := J0 t
  have rne := (r0 t).1.ne'
  have eS : (Gamma (2 - a))⁻¹ * ((1 - a ^ 2) * d) * (W t * Q t * Y t * Z t) = W t * (S / r t) * Y t * (d * r t * Z t) := by
    rw [hS]; field_simp
  have key : W t * (K - W' t / 2) * Y t ^ 2 - W t * (S / r t) * Y t * (d * r t * Z t)
      + d ^ 2 * (W t * r t ^ 2 * Z t ^ 2 * (W' t / 2 + r' t) + W t * r t ^ 2 * Z t * (d * Z t - Y t))
      = W t * (K + d - Js + r' t - (J - Js) ^ 2 / (2 * J)) * Y t ^ 2
        + W t * (J / 2) * (d * r t * Z t - Js * Y t / J) ^ 2 := by
    have eW : W' t = J - 2 * d - 2 * r' t := by rw [hJ]; ring
    have eS' : S / r t = Js - d * r t := by rw [hJs]; ring
    rw [eS', eW]
    have := J00.ne'
    field_simp; ring
  rw [eS, key]
  exact le_add_of_nonneg_right (mul_nonneg (mul_nonneg (W0 t).le (by positivity)) (sq_nonneg _))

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
      + (2 * (a - b - σ) + q' t) / 2)) : Y = 0 := by
  have cY : Continuous Y := continuous_iff_continuousAt.2 fun t => (dY t).continuousAt
  have cq : Continuous q := continuous_iff_continuousAt.2 fun t => (dq t).continuousAt
  have q0 : ∀ t, 0 < q t := fun t => δ0.trans_le (bq t).1
  have mq' : Measurable q' := by
    have : q' = fun t => deriv q t / q t := funext fun t => by rw [(dq t).deriv, mul_div_cancel_left₀ _ (q0 t).ne']
    rw [this]; exact (measurable_deriv q).div cq.measurable
  have a0 : 0 < a := hb.trans hab
  have d0 : 0 < a - b := sub_pos.2 hab
  obtain ⟨C0, yB, uB, lB, ⟨KZ, zB⟩, dU, dZ⟩ := pr_Y hb hab hs cY bY
  have cU : Continuous (Lf (1 - (a - b)) Y) := continuous_iff_continuousAt.2 fun t => (dU t).continuousAt
  have cZ : Continuous (Rf (a - b) Y) := continuous_iff_continuousAt.2 fun t => (dZ t).continuousAt
  have mL : Measurable (Lf 1 Y) := by
    rw [show Lf 1 Y = _ from funext fun t => pr_Lf_eq _ _ t]
    exact (pr_Rf_meas _ (cY.measurable.comp measurable_neg)).comp measurable_neg
  set d := a - b with hd
  set U := Lf (1 - d) Y with hU
  set Z := Rf d Y with hZ
  set W := fun t => exp (-(2 * (d - σ) * t)) / q t with hW
  set W' := fun t => -(2 * (d - σ)) - q' t with hW'
  have cW : Continuous W := Continuous.div (by fun_prop) cq fun t => (q0 t).ne'
  have W0 : ∀ t, 0 < W t := fun t => div_pos (exp_pos _) (q0 t)
  have dW : ∀ t, HasDerivAt W (W t * W' t) t := fun t => by
    have d1 : HasDerivAt (fun x => exp (-(2 * (d - σ) * x))) (exp (-(2 * (d - σ) * t)) * -(2 * (d - σ))) t := by
      simpa using (((hasDerivAt_id t).const_mul (2 * (d - σ))).neg).exp
    refine (d1.div (dq t) (q0 t).ne').congr_deriv ?_
    have := (q0 t).ne'
    simp only [hW, hW']; field_simp
  have mW' : Measurable W' := measurable_const.sub mq'
  have bW : ∀ t, |W' t| ≤ 2 * (d - σ) + C := fun t => by
    have h := abs_le.1 (bq' t)
    simp only [hW']
    exact abs_le.2 ⟨by linarith [h.2], by linarith [h.1]⟩
  -- `Y`, `U`, `Z` below a common two-sided bound
  have up : ∀ (f : ℝ → ℝ) (K α : ℝ), PrB f K α (1 - a) → d ≤ α → PrB f K d (1 - a) := by
    intro f K α h hα
    have K0 : 0 ≤ K := by
      have := (abs_nonneg _).trans (h.1 0 le_rfl); rwa [mul_zero, exp_zero, mul_one] at this
    exact ⟨fun t ht => (h.1 t ht).trans (mul_le_mul_of_nonneg_left (exp_le_exp.2
      (mul_le_mul_of_nonpos_right hα ht)) K0), h.2⟩
  have yB' := up _ _ _ yB (by linarith)
  have uB' := up _ _ _ uB (by linarith)
  set ε := min (2 * σ) (1 - a) with hε
  have ε0 : 0 < ε := lt_min (by linarith) (by linarith)
  have e1 : ε ≤ 2 * σ := min_le_left _ _
  have e2 : ε ≤ 1 - a := min_le_right _ _
  have eB : PrB (fun t => exp (-(2 * (d - σ) * t))) 1 (-(2 * (d - σ))) (2 * (d - σ)) :=
    pr_of (fun t => by rw [abs_of_pos (exp_pos _), one_mul, neg_mul])
      (fun t => by rw [abs_of_pos (exp_pos _), one_mul])
  have WfB : ∀ (f g : ℝ → ℝ) (K L : ℝ), PrB f K d (1 - a) → PrB g L d (1 - a) →
      PrB (fun t => exp (-(2 * (d - σ) * t)) * f t * g t) (1 * K * L) ε ε := fun f g K L hf hg =>
    pr_prod (pr_prod (κ := -(2 * (d - σ)) + d) (ε := 2 * (d - σ) + (1 - a)) eB hf le_rfl le_rfl) hg
      (by linarith) (by linarith)
  have iW : ∀ (f g : ℝ → ℝ) (K L : ℝ), Measurable f → Measurable g → PrB f K d (1 - a) → PrB g L d (1 - a) →
      Integrable fun t => W t * f t * g t := by
    intro f g K L mf mg hf hg
    have i := (pr_exp ε0 (((by fun_prop : Measurable fun t => exp (-(2 * (d - σ) * t))).mul mf).mul mg)
      (WfB f g K L hf hg)).1
    refine (i.bdd_mul (c := 1 / δ) (f := fun t => 1 / q t) (measurable_const.div cq.measurable).aestronglyMeasurable
      (.of_forall fun t => ?_)).congr (.of_forall fun t => by simp only [hW, Pi.mul_apply]; ring)
    rw [norm_of_nonneg (div_nonneg zero_le_one (q0 t).le)]
    exact one_div_le_one_div_of_le δ0 (bq t).1
  have i1 : Integrable fun t => W t * Y t ^ 2 :=
    (iW Y Y _ _ cY.measurable cY.measurable yB' yB').congr (.of_forall fun t => by ring)
  have aP : ∀ t, |P t| ≤ C := fun t => by rw [abs_of_pos (PQ t).1]; exact (PQ t).2.1
  have aQ : ∀ t, |Q t| ≤ C := fun t => by rw [abs_of_pos (PQ t).2.2.1]; exact (PQ t).2.2.2
  have iU : Integrable fun t => W t * Q t * Y t * U t :=
    ((iW Y U _ _ cY.measurable cU.measurable yB' uB').bdd_mul cQ.aestronglyMeasurable (.of_forall aQ)).congr
      (.of_forall fun t => by ring)
  have iZ : Integrable fun t => W t * Q t * Y t * Z t :=
    ((iW Y Z _ _ cY.measurable cZ.measurable yB' zB).bdd_mul cQ.aestronglyMeasurable (.of_forall aQ)).congr
      (.of_forall fun t => by ring)
  have iL : Integrable fun t => W t * P t * Y t * Lf 1 Y t :=
    ((iW Y _ _ _ cY.measurable mL yB' (up _ _ _ lB (by linarith))).bdd_mul cP.aestronglyMeasurable
      (.of_forall aP)).congr (.of_forall fun t => by ring)
  obtain ⟨iI, hI⟩ := pr_I hb hab hs (W := W) (V := fun _ => 0) PQ cP cQ dY cY dW bW mW' mKa mKb bK i1
    (by simp) iU iL iZ ia ib (by simpa only [add_zero] using sa) (by
      unfold ShortLB at sb
      simpa only [sub_zero, mul_one, add_zero] using sb)
  have Ga := Gamma_pos_of_pos (show (0:ℝ) < 2 - a by linarith)
  set A := Gamma (2 - a) / a with hA
  have A0 : 0 < A := div_pos Ga a0
  set m := fun t => exp (-(2 * (d - σ) * t)) / A with hm
  set F := fun t => m t * (-v * U t ^ 2 / 2 + s₀ * U t * Z t + l * Z t ^ 2 / 2) with hF
  set F' := fun t => m t * (-(2 * (d - σ)) * (-v * U t ^ 2 / 2 + s₀ * U t * Z t + l * Z t ^ 2 / 2)
      - v * U t * (Y t - (1 - d) * U t) + s₀ * ((Y t - (1 - d) * U t) * Z t + U t * (d * Z t - Y t))
      + l * Z t * (d * Z t - Y t)) with hF'
  have dF : ∀ t, HasDerivAt F (F' t) t := fun t => by
    have d1 : HasDerivAt m (m t * -(2 * (d - σ))) t := by
      have d0' : HasDerivAt (fun x => exp (-(2 * (d - σ) * x))) (exp (-(2 * (d - σ) * t)) * -(2 * (d - σ))) t := by
        simpa using (((hasDerivAt_id t).const_mul (2 * (d - σ))).neg).exp
      exact (d0'.div_const A).congr_deriv (by simp only [hm]; ring)
    have h := d1.mul ((((((dU t).pow 2).const_mul (-v)).div_const 2).add (((dU t).const_mul s₀).mul (dZ t))).add
      ((((dZ t).pow 2).const_mul l).div_const 2))
    refine h.congr_deriv ?_
    simp only [hF', Pi.add_apply, Pi.pow_apply, Pi.mul_apply]; ring
  have cF : Continuous F' := by
    have cm : Continuous m := by simp only [hm]; fun_prop
    simp only [hF']; fun_prop
  have lim : Tendsto F atTop (𝓝 0) ∧ Tendsto F atBot (𝓝 0) := by
    have T : ∀ (f g : ℝ → ℝ) (K L : ℝ), Continuous f → Continuous g → PrB f K d (1 - a) → PrB g L d (1 - a) →
        Tendsto (fun t => exp (-(2 * (d - σ) * t)) * f t * g t) atTop (𝓝 0) ∧
        Tendsto (fun t => exp (-(2 * (d - σ) * t)) * f t * g t) atBot (𝓝 0) := fun f g K L cf cg hf hg =>
      (pr_exp ε0 (((by fun_prop : Measurable fun t => exp (-(2 * (d - σ) * t))).mul cf.measurable).mul cg.measurable)
        (WfB f g K L hf hg)).2
    have uu := T U U _ _ cU cU uB' uB'
    have uz := T U Z _ _ cU cZ uB' zB
    have zz := T Z Z _ _ cZ cZ zB zB
    have e : F = fun t => -v / 2 / A * (exp (-(2 * (d - σ) * t)) * U t * U t)
        + s₀ / A * (exp (-(2 * (d - σ) * t)) * U t * Z t) + l / 2 / A * (exp (-(2 * (d - σ) * t)) * Z t * Z t) := by
      funext t; simp only [hF, hm]; ring
    rw [e]
    constructor
    · simpa only [mul_zero, add_zero] using
        ((uu.1.const_mul (-v / 2 / A)).add (uz.1.const_mul (s₀ / A))).add (zz.1.const_mul (l / 2 / A))
    · simpa only [mul_zero, add_zero] using
        ((uu.2.const_mul (-v / 2 / A)).add (uz.2.const_mul (s₀ / A))).add (zz.2.const_mul (l / 2 / A))
  refine pr_energy (c := fun t => m t * (A * (Ka t * Q t / Gamma (2 - a) + Kb t * P t / Gamma (2 - b)
      + (2 * (d - σ) + q' t) / 2) / q t - Cst t))
    iI hI dF cF.locallyIntegrable lim.1 lim.2 le_rfl (fun t => ?_) (fun t => ?_) cY
  · refine mul_pos (div_pos (exp_pos _) A0) (sub_pos.2 ?_)
    rw [lt_div_iff₀ (q0 t), mul_comm]
    exact sign t
  have h := quad t (Y t) (U t) (Z t)
  simp only at h
  have m0 : 0 ≤ m t := (div_pos (exp_pos _) A0).le
  have key := mul_nonneg m0 h
  have eW : W t = m t * A / q t := by
    have := A0.ne'
    simp only [hW, hm]; field_simp
  have eG : (Gamma (2 - a))⁻¹ = (A * a)⁻¹ := by rw [hA, div_mul_cancel₀ _ a0.ne']
  have e : W t * (Ka t * Q t / Gamma (2 - a) + Kb t * P t / Gamma (2 - b) - W' t / 2) * Y t ^ 2
        + (Gamma (2 - a))⁻¹ * (W t * Q t * Y t * (a * (1 - d) * U t - 0))
        - (Gamma (2 - a))⁻¹ * ((1 - a ^ 2) * d) * (W t * Q t * Y t * Z t) + F' t
      = m t * (A * (Ka t * Q t / Gamma (2 - a) + Kb t * P t / Gamma (2 - b) + (2 * (d - σ) + q' t) / 2) / q t - Cst t)
          * Y t ^ 2
        + m t * (Cst t * Y t ^ 2 + v * (1 - σ) * U t ^ 2 + s₀ * (2 * σ - 1) * U t * Z t + l * σ * Z t ^ 2
          + Y t * ((Q t / q t * (1 - d) - v - s₀) * U t + (s₀ - l - Q t / q t * (d * (1 - a ^ 2) / a)) * Z t)) := by
    have eW' : -W' t / 2 = (2 * (d - σ) + q' t) / 2 := by simp only [hW']; ring
    have eK : ∀ K : ℝ, K - W' t / 2 = K + (2 * (d - σ) + q' t) / 2 := fun K => by rw [← eW']; ring
    rw [eK, eG, eW]
    simp only [hF']
    have := (q0 t).ne'
    have := A0.ne'
    have := a0.ne'
    field_simp
    ring
  rw [e]
  exact le_add_of_nonneg_right key
end Smol1
