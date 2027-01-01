import Pos.inf2_Short
import Pos.Adm
/-! The primitive energy test (one theorem for both tests) and the test that keeps only the future. -/
open MeasureTheory Set Filter Topology Real Bio.smoluchowski_self_similar_uniqueness
namespace Smol1
noncomputable section

def PrB (f : ℝ → ℝ) (K α β : ℝ) : Prop := (∀ t ≤ 0, |f t| ≤ K * exp (α * t)) ∧ (∀ t, 0 ≤ t → |f t| ≤ K * exp (-(β * t)))

lemma pr_top {h : ℝ → ℝ} {K α ε : ℝ} (ε0 : 0 < ε) (b : PrB h K α ε) : Tendsto h atTop (𝓝 0) := by
  have l : Tendsto (fun t => K * exp (-(ε * t))) atTop (𝓝 (K * 0)) :=
    (tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_id.const_mul_atTop ε0)).const_mul K
  rw [mul_zero] at l
  exact squeeze_zero_norm' ((eventually_ge_atTop 0).mono fun t ht => b.2 t ht) l

lemma pr_bot {h : ℝ → ℝ} {K α ε : ℝ} (α0 : 0 < α) (b : PrB h K α ε) : Tendsto h atBot (𝓝 0) := by
  have l : Tendsto (fun t => K * exp (α * t)) atBot (𝓝 (K * 0)) :=
    (tendsto_exp_atBot.comp (tendsto_id.const_mul_atBot α0)).const_mul K
  rw [mul_zero] at l
  exact squeeze_zero_norm' ((eventually_le_atBot 0).mono fun t ht => b.1 t ht) l

lemma pr_exp {h : ℝ → ℝ} {K α ε : ℝ} (α0 : 0 < α) (ε0 : 0 < ε) (mh : Measurable h) (b : PrB h K α ε) : Integrable h := by
  rw [← integrableOn_univ, ← Iic_union_Ioi (a := (0:ℝ))]
  refine IntegrableOn.union ?_ ?_
  · exact ((integrableOn_exp_mul_Iic α0 0).const_mul K).mono' mh.aestronglyMeasurable
      ((ae_restrict_iff' measurableSet_Iic).2 (.of_forall fun t ht => b.1 t ht))
  · exact ((exp_neg_integrableOn_Ioi 0 ε0).const_mul K).mono' mh.aestronglyMeasurable
      ((ae_restrict_iff' measurableSet_Ioi).2 (.of_forall fun t (ht : 0 < t) => by
        rw [neg_mul]; exact b.2 t ht.le))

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

lemma pr_min {f : ℝ → ℝ} {C α β : ℝ} (h : ∀ t, |f t| ≤ C * min (exp (α * t)) (exp (-(β * t)))) : 0 ≤ C ∧ PrB f C α β := by
  have C0 : 0 ≤ C := nonneg_of_mul_nonneg_left ((abs_nonneg _).trans (h 0)) (lt_min (exp_pos _) (exp_pos _))
  exact ⟨C0, pr_of (fun t => (h t).trans (mul_le_mul_of_nonneg_left (min_le_left _ _) C0))
    fun t => (h t).trans (mul_le_mul_of_nonneg_left (min_le_right _ _) C0)⟩

lemma pr_smul {f : ℝ → ℝ} {K α β : ℝ} (c : ℝ) (b : PrB f K α β) : PrB (fun t => c * f t) (|c| * K) α β := by
  constructor <;> intro t ht <;> rw [abs_mul, mul_assoc]
  · exact mul_le_mul_of_nonneg_left (b.1 t ht) (abs_nonneg c)
  · exact mul_le_mul_of_nonneg_left (b.2 t ht) (abs_nonneg c)

lemma pr_bdd {f : ℝ → ℝ} {C α β : ℝ} (α0 : 0 ≤ α) (β0 : 0 ≤ β) (h : ∀ t, |f t| ≤ C * min (exp (α * t)) (exp (-(β * t)))) (t : ℝ) :
    |f t| ≤ C := by
  refine (h t).trans (mul_le_of_le_one_right (pr_min h).1 ?_)
  rcases le_total t 0 with c | c
  · exact (min_le_left _ _).trans (exp_le_one_iff.2 (mul_nonpos_of_nonneg_of_nonpos α0 c))
  · exact (min_le_right _ _).trans (exp_le_one_iff.2 (neg_nonpos.2 (mul_nonneg β0 c)))

/-- a weight between two exponentials -/
lemma Wgt.prB {M h : ℝ → ℝ} {m n : ℝ} (w : Wgt M h) (lo : ∀ t, m ≤ h t) (hi : ∀ t, h t ≤ -n) : PrB M (M 0) m n := by
  constructor <;> intro t ht <;> rw [abs_of_pos (w.pos t)]
  · have := w.up lo (t := t) (y := -t) (by linarith)
    rwa [add_neg_cancel, show -(m * -t) = m * t by ring] at this
  · have := w.dn hi (t := t) (y := t) ht
    rwa [sub_self, neg_mul] at this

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

/-- `R_τ Y` for a function between two exponentials -/
lemma pr_R {m n τ C : ℝ} {Y : ℝ → ℝ} (cY : Continuous Y) (bY : ∀ t, |Y t| ≤ C * min (exp (m * t)) (exp (-(n * t))))
    (τ0 : 0 ≤ τ) (hm : τ < m) (n0 : 0 < n) :
    (∃ K, PrB (Rf τ Y) K τ n) ∧ ∀ t, HasDerivAt (Rf τ Y) (τ * Rf τ Y t - Y t) t := by
  obtain ⟨C0, B⟩ := pr_min bY
  have iz : Integrable fun s => exp (-(τ * s)) * Y s := pr_exp (sub_pos.2 hm) n0 (by fun_prop)
    (pr_prod (K := 1) (α := -τ) (β := τ) (pr_of (fun t => by rw [abs_of_pos (exp_pos _), one_mul, neg_mul])
      fun t => by rw [abs_of_pos (exp_pos _), one_mul]) B (by linarith) (by linarith))
  refine ⟨⟨max (∫ s, |exp (-(τ * s)) * Y s|) (C / (τ - -n)), fun t _ => ?_, fun t _ => ?_⟩, pr_Rf_deriv cY fun t => iz.integrableOn⟩
  · rw [pr_Rf_eq, abs_mul, abs_of_pos (exp_pos _), mul_comm]
    exact mul_le_mul_of_nonneg_right (((abs_integral_le_integral_abs).trans
      (setIntegral_le_integral iz.abs (.of_forall fun _ => abs_nonneg _))).trans (le_max_left _ _)) (exp_pos _).le
  · have h := pr_Rbd (ρ := τ) (κ := -n) (C := C) (by linarith) (fun t => by
      rw [neg_mul]; exact (bY t).trans (mul_le_mul_of_nonneg_left (min_le_right _ _) C0)) t
    rw [neg_mul] at h
    exact h.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (exp_pos _).le)

/-- `L Y`, `R Y` keep the two-sided bound of `Y` -/
lemma pr_Y {a b C : ℝ} {Y : ℝ → ℝ} (hb : 0 < b) (hab : b ≤ a) (hs : a + b < 1) (cY : Continuous Y)
    (bY : ∀ t, |Y t| ≤ C * min (exp ((1 - b) * t)) (exp (-((1 - a) * t)))) :
    PrB Y C (1 - b) (1 - a) ∧ (∃ K, PrB (Lf (1 - (a - b)) Y) K (1 - b) (1 - a)) ∧ (∃ K, PrB (Rf (a - b) Y) K (a - b) (1 - a)) ∧
    (∀ t, HasDerivAt (Lf (1 - (a - b)) Y) (Y t - (1 - (a - b)) * Lf (1 - (a - b)) Y t) t) ∧
    (∀ t, HasDerivAt (Rf (a - b) Y) ((a - b) * Rf (a - b) Y t - Y t) t) := by
  obtain ⟨C0, B⟩ := pr_min bY
  have y1 : ∀ t, |Y t| ≤ C * exp ((1 - b) * t) := fun t => (bY t).trans (mul_le_mul_of_nonneg_left (min_le_left _ _) C0)
  have y2 : ∀ t, |Y t| ≤ C * exp (-(1 - a) * t) := fun t => by
    rw [neg_mul]; exact (bY t).trans (mul_le_mul_of_nonneg_left (min_le_right _ _) C0)
  obtain ⟨hR, dR⟩ := pr_R cY bY (sub_nonneg.2 hab) (by linarith) (by linarith)
  refine ⟨B, ⟨C / b, pr_of (fun t => (pr_Lbd (by linarith) y1 t).trans ?_) fun t => ?_⟩, hR, pr_Lf_deriv cY fun t => ?_, dR⟩
  · exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_left C0 hb (by linarith)) (exp_pos _).le
  · have := pr_Lbd (ρ := 1 - (a - b)) (κ := -(1 - a)) (by linarith) y2 t
    rwa [neg_mul, show 1 - (a - b) + -(1 - a) = b by ring] at this
  · refine ((exp_neg_integrableOn_Ioi t (b := 1 - (a - b) + (1 - b)) (by linarith)).const_mul C).mono'
      (Measurable.aestronglyMeasurable (by fun_prop)) (.of_forall fun s => ?_)
    rw [norm_mul, norm_of_nonneg (exp_pos _).le]
    refine (mul_le_mul_of_nonneg_left (y1 (-s)) (exp_pos _).le).trans_eq ?_
    rw [mul_left_comm, ← exp_add]; congr 2; ring

/-- a function below the derivative of `F` has integral at most the increment of `F` -/
lemma inc_ac {F φ : ℝ → ℝ} {l r : ℝ} (ac : AbsolutelyContinuousOnInterval F l r) (h : l ≤ r) (iφ : IntervalIntegrable φ volume l r)
    (le : ∀ᵐ t, t ∈ Ioo l r → φ t ≤ deriv F t) : ∫ t in l..r, φ t ≤ F r - F l := by
  rw [← ac.integral_deriv_eq_sub]
  refine intervalIntegral.integral_mono_ae_restrict h iφ ac.intervalIntegrable_deriv
    ((ae_restrict_iff' measurableSet_Icc).2 ?_)
  filter_upwards [le, Measure.ae_ne volume l, Measure.ae_ne volume r] with t h1 h2 h3 ht
  exact h1 ⟨lt_of_le_of_ne ht.1 (Ne.symm h2), lt_of_le_of_ne ht.2 h3⟩

lemma inc_all {F F' : ℝ → ℝ} (dF : ∀ t, HasDerivAt F (F' t) t) : ∀ᶠ R in atTop, ∀ φ : ℝ → ℝ,
    IntervalIntegrable φ volume (-R) R → (∀ᵐ t, φ t ≤ F' t) → ∫ t in (-R)..R, φ t ≤ F R - F (-R) := by
  filter_upwards [eventually_ge_atTop 0] with R R0 φ iφ h
  have e : (fun t => -φ t) =ᵐ[volume] fun t => -min (φ t) (F' t) := h.mono fun t ht => by simp only [min_eq_left ht]
  have l : -R ≤ R := by linarith
  have h := intervalIntegral.sub_le_integral_of_hasDeriv_right_of_le (g := fun t => -F t) (g' := fun t => -F' t)
    (φ := fun t => -min (φ t) (F' t)) l (fun t _ => (dF t).neg.continuousAt.continuousWithinAt)
    (fun t _ => (dF t).neg.hasDerivWithinAt)
    (((intervalIntegrable_iff_integrableOn_Icc_of_le l).1 iφ.neg).congr (ae_restrict_of_ae e))
    (fun t _ => neg_le_neg (min_le_right _ _))
  rw [← intervalIntegral.integral_congr_ae (e.mono fun t ht _ => ht), intervalIntegral.integral_neg] at h
  linarith

/-- `c Y² ≤ I + F'` with `∫ I ≤ 0`, where `F'` is the derivative of a function that is `F` on the left, `F₁` on the right
(possibly with an upward jump between), `F₁ → 0` and `F⁻ → 0`, forces `Y = 0` -/
lemma energy {I F F₁ F' Y : ℝ → ℝ} (iI : Integrable I) (hI : ∫ t, I t ≤ 0) (mF' : AEStronglyMeasurable F' volume)
    (inc : ∀ᶠ R in atTop, ∀ φ : ℝ → ℝ, IntervalIntegrable φ volume (-R) R → (∀ᵐ t, φ t ≤ F' t) →
      ∫ t in (-R)..R, φ t ≤ F₁ R - F (-R))
    (top : Tendsto F₁ atTop (𝓝 0)) (bot : Tendsto (fun t => min (F t) 0) atBot (𝓝 0))
    (N : ∀ᵐ t, ∃ c, 0 < c ∧ c * Y t ^ 2 ≤ I t + F' t) (cY : Continuous Y) : Y = 0 := by
  set g : ℝ → ℝ := fun t => min (max (I t + F' t) 0) 1 with hg
  have n0 : ∀ t, 0 ≤ g t := fun t => le_min (le_max_right _ _) zero_le_one
  have le : ∀ᵐ t, g t - I t ≤ F' t := N.mono fun t ⟨c, c0, h⟩ => by
    have := min_le_left (max (I t + F' t) 0) 1
    rw [max_eq_left ((mul_nonneg c0.le (sq_nonneg _)).trans h)] at this
    simp only [hg, max_eq_left ((mul_nonneg c0.le (sq_nonneg _)).trans h)]; linarith
  have lg : LocallyIntegrable g := (locallyIntegrable_const (1:ℝ)).mono
    (((iI.1.add mF').sup aestronglyMeasurable_const).inf aestronglyMeasurable_const) (.of_forall fun t => by
      rw [norm_of_nonneg (n0 t), norm_one]; exact min_le_right _ _)
  have ii : ∀ x y : ℝ, IntervalIntegrable g volume x y := fun x y =>
    (lg.integrableOn_isCompact isCompact_uIcc).intervalIntegrable
  have b : ∀ᶠ R in atTop, ∫ t in (-R)..R, g t ≤ (∫ t in (-R)..R, I t) + (F₁ R - min (F (-R)) 0) := inc.mono fun R h => by
    have h := h _ ((ii _ _).sub iI.intervalIntegrable) le
    rw [intervalIntegral.integral_sub (ii _ _) iI.intervalIntegrable] at h
    linarith [min_le_left (F (-R)) 0]
  have lim : Tendsto (fun R : ℝ => (∫ t in (-R)..R, I t) + (F₁ R - min (F (-R)) 0)) atTop (𝓝 ((∫ t, I t) + (0 - 0))) :=
    (intervalIntegral_tendsto_integral iI tendsto_neg_atTop_atBot tendsto_id).add
      (top.sub (bot.comp tendsto_neg_atTop_atBot))
  have iG : Integrable g := integrable_of_intervalIntegral_norm_bounded (l := atTop) (a := fun R : ℝ => -R) (b := id)
    ((∫ t, I t) + (0 - 0) + 1) (fun R => (lg.integrableOn_isCompact (isCompact_Icc (a := -R) (b := R))).mono_set
      Ioc_subset_Icc_self) tendsto_neg_atTop_atBot tendsto_id (by
      filter_upwards [lim.eventually_le_const (lt_add_one _), b] with R h b
      simp only [norm_of_nonneg (n0 _)]
      exact b.trans h)
  have z : ∫ t, g t ≤ 0 := by
    refine (le_of_tendsto_of_tendsto (intervalIntegral_tendsto_integral iG tendsto_neg_atTop_atBot tendsto_id) lim b).trans ?_
    linarith
  refine (Continuous.ae_eq_iff_eq volume cY continuous_const).1 ?_
  filter_upwards [(integral_eq_zero_iff_of_nonneg n0 iG).1 (le_antisymm z (integral_nonneg n0)), N] with t ht ⟨c, c0, h⟩
  by_contra hh
  have p := (mul_pos c0 (sq_pos_of_ne_zero hh)).trans_le h
  exact (lt_min (lt_max_of_lt_left p) one_pos).ne' ht

/-- The energy test. `p` is the part of the past kept in the short average of the first channel. -/
theorem prim_test {a b p C : ℝ} {P Q Y W W' Ka Kb F F' c : ℝ → ℝ} (a2 : a < 2) (b2 : b < 2)
    (cP : Continuous P) (cQ : Continuous Q) (bP : ∀ t, |P t| ≤ 1) (bQ : ∀ t, |Q t| ≤ 1)
    (w : Wgt W W') (bW : ∀ t, |W' t| ≤ C) (bY : ∀ t, |PrimRHS a b P Q Y t| ≤ C)
    (mKa : Measurable Ka) (mKb : Measurable Kb)
    (bKa : ∀ t, |Ka t| ≤ C) (bKb : ∀ t, |Kb t| ≤ C) (dY : ∀ t, HasDerivAt Y (PrimRHS a b P Q Y t) t)
    (i1 : Integrable fun t => W t * Y t ^ 2) (i2 : Integrable fun t => W t * PrimRHS a b P Q Y t ^ 2)
    (ia : Integrable fun t => W t * Q t * Y t * ((1 - a ^ 2 - a) * Y t + p * Lf (1 - (a - b)) Y t
      + ∑' i : ℕ, hc a (i + 1) * (Y t - (i + 1 + (a - b)) * Rf (i + 1 + (a - b)) Y t)))
    (sa : ∫ t, W t * Q t * Ka t * Y t ^ 2 ≤ ∫ t, W t * Q t * Y t * ((1 - a ^ 2 - a) * Y t + p * Lf (1 - (a - b)) Y t
      + ∑' i : ℕ, hc a (i + 1) * (Y t - (i + 1 + (a - b)) * Rf (i + 1 + (a - b)) Y t)))
    (ib : Integrable fun t => W t * P t * Y t * ((1 - b ^ 2 - b) * Y t + b * (1 - 0) * Lf (1 - 0) Y t
      + ∑' i : ℕ, hc b (i + 1) * (Y t - (i + 1 + 0) * Rf (i + 1 + 0) Y t)))
    (sb : ShortLB b 0 (fun t => W t * P t) Kb Y)
    (dF : ∀ t, HasDerivAt F (F' t) t) (top : Tendsto F atTop (𝓝 0)) (bot : Tendsto (fun t => min (F t) 0) atBot (𝓝 0))
    (c0 : ∀ t, 0 < c t) (N : ∀ t, c t * Y t ^ 2 ≤
      W t * (Ka t * Q t / Gamma (2 - a) + Kb t * P t / Gamma (2 - b) - W' t / 2) * Y t ^ 2
        + W t * Q t / Gamma (2 - a) * Y t * ((a * (1 - (a - b)) - p) * Lf (1 - (a - b)) Y t
          - (1 - a ^ 2) * (a - b) * Rf (a - b) Y t) + F' t) : Y = 0 := by
  have cY : Continuous Y := continuous_iff_continuousAt.2 fun t => (dY t).continuousAt
  have mY' : Measurable (PrimRHS a b P Q Y) := by
    rw [show PrimRHS a b P Q Y = deriv Y from funext fun t => (dY t).deriv.symm]; exact measurable_deriv Y
  have iY := (pr_pair one_pos w.c.measurable w.pos cY.measurable mY' i1 i2).1
  have k : ∀ R K : ℝ → ℝ, Continuous R → Measurable K → (∀ t, |R t| ≤ 1) → (∀ t, |K t| ≤ C) →
      Integrable fun t => W t * R t * K t * Y t ^ 2 := fun R K cR mK bR bK =>
    (i1.bdd_mul (c := 1 * C) (f := fun t => R t * K t) (cR.measurable.mul mK).aestronglyMeasurable (.of_forall fun t => by
      rw [norm_mul]; exact mul_le_mul (bR t) (bK t) (norm_nonneg _) zero_le_one)).congr (.of_forall fun t => by ring)
  have iw : Integrable fun t => W t * W' t * Y t ^ 2 / 2 + W t * Y t * PrimRHS a b P Q Y t :=
    (((i1.bdd_mul w.m.aestronglyMeasurable (.of_forall bW)).div_const 2).congr (.of_forall fun t => by ring)).add iY
  have aY := fun l r : ℝ => ac_bd (l := l) (r := r) dY fun t _ => bY t
  have z := line_zero (f := fun t => W t * Y t ^ 2 / 2) (fun l r => by
      have h := (((w.ac l r).mul (aY l r)).mul (aY l r)).const_mul 2⁻¹
      rwa [show (fun t => W t * Y t ^ 2 / 2) = fun t => 2⁻¹ * (W t * Y t * Y t) from funext fun t => by ring])
    (w.d.mono fun t ht => ((ht.fun_mul ((dY t).fun_pow 2)).div_const 2).congr_deriv (by push_cast; ring)) iw (i1.div_const 2)
  have I := (((HasInt.of (k Q Ka cQ mKa bQ bKa)).sub (.of ia)).mul (Gamma (2 - a))⁻¹).add
    (((HasInt.of (k P Kb cP mKb bP bKb)).sub (.of ib)).mul (Gamma (2 - b))⁻¹) |>.sub (.of iw)
  have mF' : Measurable F' := by rw [show F' = deriv F from funext fun t => (dF t).deriv.symm]; exact measurable_deriv F
  refine energy I.1 (I.2.trans_le ?_) mF'.aestronglyMeasurable (inc_all dF) top bot
    (.of_forall fun t => ⟨c t, c0 t, (N t).trans_eq ?_⟩) cY
  · rw [z]
    have h1 := mul_nonneg (inv_nonneg.2 (Gamma_pos_of_pos (show (0:ℝ) < 2 - a by linarith)).le) (sub_nonneg.2 sa)
    have h2 := mul_nonneg (inv_nonneg.2 (Gamma_pos_of_pos (show (0:ℝ) < 2 - b by linarith)).le) (sub_nonneg.2 sb)
    linarith
  · simp only [PrimRHS, sub_zero, add_zero]; ring

/-- a short lower bound valid for every weight with logarithmic derivative `h` -/
def SLB (j τ : ℝ) (h K : ℝ → ℝ) : Prop := ∀ M Y Y' : ℝ → ℝ, (∀ t, 0 < M t) → (∀ t, HasDerivAt M (M t * h t) t) →
  (∀ t, HasDerivAt Y (Y' t) t) → Integrable (fun t => M t * Y t ^ 2) → Integrable (fun t => M t * Y' t ^ 2) → ShortLB j τ M K Y

/-- the multiplier data of one region, on one profile; `W' = (log W)'` -/
structure FutMult (a b : ℝ) (P Q u w : ℝ → ℝ) where
  (r r' W' Ka Kb : ℝ → ℝ)
  (C ε δ : ℝ)
  ε0 : 0 < ε
  δ0 : 0 < δ
  cW : Continuous W'
  r0 : ∀ t, 0 < r t ∧ r t ≤ C
  dr : ∀ t, HasDerivAt r (r t * r' t) t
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
  Ha : SLB a (a - b) (fun t => W' t + (1 - a - w t)) Ka
  Hb : SLB b 0 (fun t => W' t + (1 - b - u t)) Kb
  sign : ∀ t, let S := (1 - a ^ 2) * Q t / Real.Gamma (2 - a); let Js := (a - b) * r t + S / r t
      0 < Ka t * Q t / Real.Gamma (2 - a) + Kb t * P t / Real.Gamma (2 - b) + (a - b) - Js + r' t
        - (2 * (a - b) + W' t + 2 * r' t - Js) ^ 2 / (2 * (2 * (a - b) + W' t + 2 * r' t))

/-- a weight on the admissible range of a channel -/
lemma Wgt.on {τ δ : ℝ} (δ0 : 0 < δ) {M h : ℝ → ℝ} (g : ∀ t, |τ + h t / 2| ≤ 1 - δ) (M0 : ∀ t, 0 < M t)
    (dM : ∀ t, HasDerivAt M (M t * h t) t) : Wgt M h :=
  .of (C := 2 * (1 + |τ|)) (fun t => by
    have := abs_le.1 (g t)
    exact abs_le.2 ⟨by linarith [le_abs_self τ], by linarith [neg_abs_le τ]⟩) M0 dM

lemma Adm.le_one {a b P Q u w M : ℝ} (hb : 0 < b) (b1 : b < 1) (a0 : 0 < a) (A : Adm a b P Q u w M) : P ≤ 1 ∧ Q ≤ 1 := by
  refine ⟨?_, A.Q2.trans ?_⟩
  · by_contra h
    have h' := not_le.1 h
    have : (1:ℝ) ≤ (2 * P) ^ (b / (1 - b)) := Real.one_le_rpow (by linarith) (div_nonneg hb.le (by linarith))
    have := (le_mul_of_one_le_right A.P0.le this).trans A.Pw
    linarith [A.wu, A.u1]
  · rw [div_le_one (lt_min (by positivity) two_pos)]
    exact le_min (Real.one_le_rpow (by norm_num) a0.le) one_le_two

/-- the test that keeps only the future, for one coefficient pair `P, Q` -/
theorem fut_test {a b CY : ℝ} (hb : 0 < b) (hab : b ≤ a) (hs : a + b < 1) {P Q u w Y : ℝ → ℝ}
    (Ppos : ∀ t, 0 < P t) (Qpos : ∀ t, 0 < Q t) (P1 : ∀ t, P t ≤ 1) (Q1 : ∀ t, Q t ≤ 1)
    (dP : ∀ t, HasDerivAt P (P t * (1 - u t - b)) t) (dQ : ∀ t, HasDerivAt Q (Q t * (1 - a - w t)) t)
    (bY : ∀ t, |Y t| ≤ CY * min (exp ((1 - b) * t)) (exp (-((1 - a) * t))))
    (bY' : ∀ t, |PrimRHS a b P Q Y t| ≤ CY * min (exp ((1 - b) * t)) (exp (-((1 - a) * t))))
    (dY : ∀ t, HasDerivAt Y (PrimRHS a b P Q Y t) t) (D : FutMult a b P Q u w) : Y = 0 := by
  have a1 : a < 1 := by linarith
  have a0 : 0 < a := hb.trans_le hab
  have cont : ∀ {f f' : ℝ → ℝ}, (∀ t, HasDerivAt f (f' t) t) → Continuous f := fun d =>
    continuous_iff_continuousAt.2 fun t => (d t).continuousAt
  have cP := cont dP
  have cQ := cont dQ
  have cY := cont dY
  have mY' : Measurable (PrimRHS a b P Q Y) := by
    rw [show PrimRHS a b P Q Y = deriv Y from funext fun t => (dY t).deriv.symm]; exact measurable_deriv Y
  set d := a - b with hd
  -- the weight
  set W : ℝ → ℝ := fun t => exp (∫ s in (0:ℝ)..t, D.W' s) with hW
  have W0 : ∀ t, 0 < W t := fun t => exp_pos _
  have dW : ∀ t, HasDerivAt W (W t * D.W' t) t := fun t => (D.cW.integral_hasStrictDerivAt 0 t).hasDerivAt.exp
  have cW := cont dW
  have bW : ∀ t, |D.W' t| ≤ |D.ε - 2 * (1 - b)| + |2 * (1 - a) - D.ε| := fun t => abs_le.2
    ⟨by linarith [D.Wlo t, neg_abs_le (D.ε - 2 * (1 - b)), abs_nonneg (2 * (1 - a) - D.ε)],
      by linarith [D.Whi t, le_abs_self (2 * (1 - a) - D.ε), abs_nonneg (D.ε - 2 * (1 - b))]⟩
  have wW : Wgt W D.W' := .of bW W0 dW
  have wB := wW.prB (n := -(2 * (1 - a) - D.ε)) D.Wlo fun t => (D.Whi t).trans_eq (neg_neg _).symm
  have sq : ∀ f : ℝ → ℝ, Measurable f → (∀ t, |f t| ≤ CY * min (exp ((1 - b) * t)) (exp (-((1 - a) * t)))) →
      Integrable fun t => W t * f t ^ 2 := fun f mf bf => by
    have fB := (pr_min bf).2
    exact (pr_exp D.ε0 D.ε0 ((cW.measurable.mul mf).mul mf) (pr_prod (pr_prod (κ := D.ε - (1 - b)) (ε := -(1 - a) + D.ε) wB fB
      (by linarith) (by linarith)) fB (by linarith) (by linarith))).congr (.of_forall fun t => by
        simp only [Pi.mul_apply]; ring)
  have i1 := sq Y cY.measurable bY
  have i2 := sq _ mY' bY'
  have wt : ∀ R f : ℝ → ℝ, Continuous R → (∀ t, |R t| ≤ 1) → (Integrable fun t => W t * f t ^ 2) →
      Integrable fun t => W t * R t * f t ^ 2 := fun R f cR bR i =>
    (i.bdd_mul cR.aestronglyMeasurable (.of_forall bR)).congr (.of_forall fun t => by ring)
  have bP : ∀ t, |P t| ≤ 1 := fun t => by rw [abs_of_pos (Ppos t)]; exact P1 t
  have bQ : ∀ t, |Q t| ≤ 1 := fun t => by rw [abs_of_pos (Qpos t)]; exact Q1 t
  have dMa : ∀ t, HasDerivAt (fun t => W t * Q t) (W t * Q t * (D.W' t + (1 - a - w t))) t := fun t =>
    ((dW t).fun_mul (dQ t)).congr_deriv (by ring)
  have dMb : ∀ t, HasDerivAt (fun t => W t * P t) (W t * P t * (D.W' t + (1 - b - u t))) t := fun t =>
    ((dW t).fun_mul (dP t)).congr_deriv (by ring)
  have i1a := wt Q Y cQ bQ i1
  have i2a := wt Q _ cQ bQ i2
  have i1b := wt P Y cP bP i1
  have i2b := wt P _ cP bP i2
  have wa := Wgt.on D.δ0 D.ga (fun t => mul_pos (W0 t) (Qpos t)) dMa
  have gb : ∀ t, |0 + (D.W' t + (1 - b - u t)) / 2| ≤ 1 - D.δ := fun t => by rw [zero_add]; exact D.gb t
  have wb := Wgt.on D.δ0 gb (fun t => mul_pos (W0 t) (Ppos t)) dMb
  -- the boundary term
  obtain ⟨-, -, ⟨KZ, zB⟩, -, dZ⟩ := pr_Y hb hab hs cY bY
  have bot : ∀ t, 0 ≤ d ^ 2 / 2 * (W t * D.r t ^ 2 * Rf d Y t ^ 2) := fun t => by have := (W0 t).le; positivity
  have top : Tendsto (fun t => d ^ 2 / 2 * (W t * D.r t ^ 2 * Rf d Y t ^ 2)) atTop (𝓝 0) := by
    have t1 := pr_top D.ε0 (pr_prod (pr_prod (κ := D.ε - 2 * (1 - b) + d) (ε := -(1 - a) + D.ε) wB zB
      (by linarith) (by linarith)) zB (κ := D.ε - 2 * (1 - b) + d + d) le_rfl (by linarith))
    refine squeeze_zero bot (fun t => ?_) (by simpa only [mul_zero] using t1.const_mul (d ^ 2 / 2 * D.C ^ 2))
    have := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (D.r0 t).1.le (D.r0 t).2 2)
      (by have := (W0 t).le; positivity : 0 ≤ d ^ 2 / 2 * (W t * Rf d Y t ^ 2))
    linarith
  set Z := Rf d Y with hZ
  refine prim_test (W := W) (W' := D.W') (Ka := D.Ka) (Kb := D.Kb) (p := a * (1 - d))
    (C := max (max D.CK (|D.ε - 2 * (1 - b)| + |2 * (1 - a) - D.ε|)) CY) (F := fun t => d ^ 2 / 2 * (W t * D.r t ^ 2 * Z t ^ 2))
    (F' := fun t => d ^ 2 * (W t * D.r t ^ 2 * Z t ^ 2 * (D.W' t / 2 + D.r' t) + W t * D.r t ^ 2 * Z t * (d * Z t - Y t)))
    (c := fun t => W t * (D.Ka t * Q t / Gamma (2 - a) + D.Kb t * P t / Gamma (2 - b) + d
      - (d * D.r t + (1 - a ^ 2) * Q t / Gamma (2 - a) / D.r t) + D.r' t
      - (2 * d + D.W' t + 2 * D.r' t - (d * D.r t + (1 - a ^ 2) * Q t / Gamma (2 - a) / D.r t)) ^ 2
        / (2 * (2 * d + D.W' t + 2 * D.r' t))))
    (by linarith) (by linarith) cP cQ bP bQ wW
    (fun t => (bW t).trans ((le_max_right _ _).trans (le_max_left _ _))) (fun t => ?_) D.mKa D.mKb
    (fun t => (D.bKa t).trans ((le_max_left _ _).trans (le_max_left _ _)))
    (fun t => (D.bKb t).trans ((le_max_left _ _).trans (le_max_left _ _))) dY i1 i2
    (short_gen _ a0 a1 (sub_nonneg.2 hab) D.δ0 wa dY (by linarith) D.ga i1a i2a).1 (D.Ha _ Y _ wa.pos dMa dY i1a i2a)
    (short_gen _ hb (by linarith) le_rfl D.δ0 wb dY one_pos gb i1b i2b).1 (D.Hb _ Y _ wb.pos dMb dY i1b i2b)
    (fun t => ?_) top (by simpa only [min_eq_right (bot _)] using tendsto_const_nhds)
    (fun t => mul_pos (W0 t) (D.sign t)) (fun t => ?_)
  · exact (pr_bdd (by linarith) (by linarith) bY' t).trans (le_max_right _ _)
  · refine ((((dW t).fun_mul ((D.dr t).fun_pow 2)).fun_mul ((dZ t).fun_pow 2)).const_mul (d ^ 2 / 2)).congr_deriv ?_
    push_cast; ring
  set S := (1 - a ^ 2) * Q t / Gamma (2 - a) with hS
  set J := 2 * d + D.W' t + 2 * D.r' t with hJ
  set Js := d * D.r t + S / D.r t with hJs
  set K := D.Ka t * Q t / Gamma (2 - a) + D.Kb t * P t / Gamma (2 - b) with hK
  have J00 : 0 < J := D.J0 t
  have rne := (D.r0 t).1.ne'
  have eS : W t * Q t / Gamma (2 - a) * Y t * ((a * (1 - d) - a * (1 - d)) * Lf (1 - d) Y t - (1 - a ^ 2) * d * Z t)
      = -(W t * (S / D.r t) * Y t * (d * D.r t * Z t)) := by
    rw [hS]; field_simp; ring
  have key : W t * (K - D.W' t / 2) * Y t ^ 2 - W t * (S / D.r t) * Y t * (d * D.r t * Z t)
      + d ^ 2 * (W t * D.r t ^ 2 * Z t ^ 2 * (D.W' t / 2 + D.r' t) + W t * D.r t ^ 2 * Z t * (d * Z t - Y t))
      = W t * (K + d - Js + D.r' t - (J - Js) ^ 2 / (2 * J)) * Y t ^ 2
        + W t * (J / 2) * (d * D.r t * Z t - Js * Y t / J) ^ 2 := by
    have eW : D.W' t = J - 2 * d - 2 * D.r' t := by rw [hJ]; ring
    have eS' : S / D.r t = Js - d * D.r t := by rw [hJs]; ring
    rw [eS', eW]
    have := J00.ne'
    field_simp; ring
  rw [eS, ← sub_eq_add_neg, key]
  exact le_add_of_nonneg_right (mul_nonneg (mul_nonneg (W0 t).le (by positivity)) (sq_nonneg _))
end
end Smol1
