import Pos.Input1
open MeasureTheory Set Filter Topology Real Bio.smoluchowski_self_similar_uniqueness
namespace Smol1
noncomputable section

/-! ### the linearised product law -/
def Dk (s p q : ℝ) : ℝ := (1 - exp (-(s * p))) / p - (1 - exp (-(s * (p + q)))) / (p + q)

lemma Dk_int {s p q : ℝ} (hs : 0 < s) (hp : 0 < p) (hq : 0 < q) :
    IntegrableOn (fun x => Jf (s * x) / x ^ 2) (Ioc p (p + q)) ∧ ∫ x in Ioc p (p + q), Jf (s * x) / x ^ 2 = Dk s p q := by
  have pq : p ≤ p + q := by linarith
  have c : ContinuousOn (fun x => Jf (s * x) / x ^ 2) (uIcc p (p + q)) := by
    rw [uIcc_of_le pq]
    refine ContinuousOn.div (by unfold Jf; fun_prop) (by fun_prop) fun x hx => ?_
    exact pow_ne_zero _ (hp.trans_le hx.1).ne'
  have i := c.intervalIntegrable (μ := volume)
  have d : ∀ x ∈ uIcc p (p + q), HasDerivAt (fun x => -((1 - exp (-(s * x))) / x)) (Jf (s * x) / x ^ 2) x := fun x hx => by
    rw [uIcc_of_le pq] at hx
    have x0 : x ≠ 0 := (hp.trans_le hx.1).ne'
    have h := ((((((hasDerivAt_id x).const_mul s).neg).exp).const_sub 1).div (hasDerivAt_id x) x0).neg
    refine h.congr_deriv ?_
    simp only [id, Pi.neg_apply, Jf]; field_simp; ring
  refine ⟨(intervalIntegrable_iff_integrableOn_Ioc_of_le pq).1 i, ?_⟩
  rw [← intervalIntegral.integral_of_le pq, intervalIntegral.integral_eq_sub_of_hasDerivAt d i]
  unfold Dk; ring

lemma Dk_sym {s p q : ℝ} (hp : 0 < p) (hq : 0 < q) :
    p * Dk s p q + q * Dk s q p = (1 - exp (-(s * p))) * (1 - exp (-(s * q))) := by
  have e : exp (-(s * (p + q))) = exp (-(s * p)) * exp (-(s * q)) := by rw [← exp_add]; congr 1; ring
  have := hp.ne'
  have := hq.ne'
  have := (add_pos hp hq).ne'
  unfold Dk
  rw [add_comm q p, e]; field_simp; ring

lemma prodlaw {a b s : ℝ} {φ ξ : ℝ → ℝ} (hs : 0 < s) (mφ : Measurable φ) (nn : ∀ x, 0 ≤ φ x) (mξ : Measurable ξ)
    (l : Lin a b φ ξ)
    (fa : IntegrableOn (fun x => (1 - exp (-(s * x))) * x ^ a * φ x) (Ioi 0))
    (fb : IntegrableOn (fun x => (1 - exp (-(s * x))) * x ^ b * φ x) (Ioi 0))
    (ga : IntegrableOn (fun x => (1 - exp (-(s * x))) * x ^ a * ξ x) (Ioi 0))
    (gb : IntegrableOn (fun x => (1 - exp (-(s * x))) * x ^ b * ξ x) (Ioi 0)) :
    ∫ x in Ioi 0, Jf (s * x) * ξ x
      = (∫ x in Ioi 0, (1 - exp (-(s * x))) * x ^ a * ξ x) * (∫ x in Ioi 0, (1 - exp (-(s * x))) * x ^ b * φ x)
      + (∫ x in Ioi 0, (1 - exp (-(s * x))) * x ^ b * ξ x) * (∫ x in Ioi 0, (1 - exp (-(s * x))) * x ^ a * φ x) := by
  set μ : Measure ℝ := volume.restrict (Ioi 0) with hμ
  set pr := μ.prod μ with hpr
  have pos2 : ∀ᵐ z ∂pr, 0 < z.1 ∧ 0 < z.2 := by
    rw [hpr, hμ, Measure.prod_restrict]
    exact ae_restrict_of_forall_mem (measurableSet_Ioi.prod measurableSet_Ioi) fun z hz => hz
  set br : ℝ × ℝ → ℝ := fun z => z.1 * kernel a b z.1 z.2 * (ξ z.1 * φ z.2 + φ z.1 * ξ z.2) with hbr
  set S : Set (ℝ × ℝ × ℝ) := {w | w.2.1 < w.1 ∧ w.1 < w.2.1 + w.2.2} with hS
  have mS : MeasurableSet S := (measurableSet_lt (measurable_fst.comp measurable_snd) measurable_fst).inter
    (measurableSet_lt measurable_fst (by fun_prop))
  set F : ℝ → ℝ × ℝ → ℝ := fun x z => S.indicator (fun w => Jf (s * w.1) / w.1 ^ 2 * br w.2) (x, z) with hF
  have mbr : Measurable br := by simp only [hbr, kernel]; fun_prop
  have mF : Measurable (Function.uncurry F) := by
    have : Measurable (fun w : ℝ × ℝ × ℝ => Jf (s * w.1) / w.1 ^ 2 * br w.2) := by unfold Jf; fun_prop
    exact this.indicator mS
  -- the two orders
  have Fx : ∀ z : ℝ × ℝ, (fun x => F x z) = (Ioo z.1 (z.1 + z.2)).indicator (fun x => Jf (s * x) / x ^ 2 * br z) := fun z => by
    funext x; rfl
  have inner : ∀ᵐ z ∂pr, Integrable (fun x => F x z) μ ∧ ∫ x, F x z ∂μ = Dk s z.1 z.2 * br z ∧
      ∫ x, ‖F x z‖ ∂μ = Dk s z.1 z.2 * ‖br z‖ := by
    filter_upwards [pos2] with z hz
    obtain ⟨h1, h2⟩ := hz
    have sub : Ioo z.1 (z.1 + z.2) ⊆ Ioi 0 := fun x hx => h1.trans hx.1
    have D := Dk_int hs h1 h2
    have I : ∀ c : ℝ, Integrable ((Ioo z.1 (z.1 + z.2)).indicator (fun x => Jf (s * x) / x ^ 2 * c)) μ ∧
        ∫ x, (Ioo z.1 (z.1 + z.2)).indicator (fun x => Jf (s * x) / x ^ 2 * c) x ∂μ = Dk s z.1 z.2 * c := fun c => by
      have e : μ.restrict (Ioo z.1 (z.1 + z.2)) = volume.restrict (Ioo z.1 (z.1 + z.2)) := by
        rw [hμ, Measure.restrict_restrict measurableSet_Ioo, inter_eq_self_of_subset_left sub]
      constructor
      · rw [integrable_indicator_iff measurableSet_Ioo, IntegrableOn, e]; exact (D.1.mono_set Ioo_subset_Ioc_self).mul_const c
      · rw [integral_indicator measurableSet_Ioo, e, integral_mul_const, ← integral_Ioc_eq_integral_Ioo, D.2]
    refine ⟨Fx z ▸ (I _).1, by rw [Fx z]; exact (I _).2, ?_⟩
    have n : (fun x => ‖F x z‖) = (Ioo z.1 (z.1 + z.2)).indicator (fun x => Jf (s * x) / x ^ 2 * ‖br z‖) := by
      funext x
      rw [congrFun (Fx z) x, norm_indicator_eq_indicator_norm]
      by_cases hx : x ∈ Ioo z.1 (z.1 + z.2)
      · rw [indicator_of_mem hx, indicator_of_mem hx, norm_mul,
          norm_of_nonneg (div_nonneg (Jf_nn (mul_nonneg hs.le (sub hx).out.le)) (sq_nonneg _))]
      · rw [indicator_of_notMem hx, indicator_of_notMem hx]
    rw [n]; exact (I _).2
  set gp : ℝ → ℝ → ℝ := fun j x => (1 - exp (-(s * x))) * x ^ j * φ x with hgp
  set gx : ℝ → ℝ → ℝ := fun j x => (1 - exp (-(s * x))) * x ^ j * ξ x with hgx
  have g0' : ∀ x : ℝ, 0 < x → 0 ≤ 1 - exp (-(s * x)) := fun x hx =>
    sub_nonneg.2 (exp_le_one_iff.2 (neg_nonpos.2 (mul_pos hs hx).le))
  have M : Integrable (fun z : ℝ × ℝ => |gx a z.1| * |gp b z.2| + |gp a z.1| * |gx b z.2|
      + |gx b z.1| * |gp a z.2| + |gp b z.1| * |gx a z.2|) pr :=
    (((ga.abs.mul_prod fb.abs).add (fa.abs.mul_prod gb.abs)).add (gb.abs.mul_prod fa.abs)).add (fb.abs.mul_prod ga.abs)
  have bound : ∀ᵐ z ∂pr, Dk s z.1 z.2 * ‖br z‖ ≤ |gx a z.1| * |gp b z.2| + |gp a z.1| * |gx b z.2|
      + |gx b z.1| * |gp a z.2| + |gp b z.1| * |gx a z.2| ∧ 0 ≤ Dk s z.1 z.2 := by
    filter_upwards [pos2] with z hz
    obtain ⟨h1, h2⟩ := hz
    have D0 : ∀ p q : ℝ, 0 < p → 0 < q → 0 ≤ Dk s p q := fun p q hp hq => by
      rw [← (Dk_int hs hp hq).2]
      exact setIntegral_nonneg measurableSet_Ioc fun x hx =>
        div_nonneg (Jf_nn (mul_nonneg hs.le (hp.trans hx.1).le)) (sq_nonneg _)
    refine ⟨?_, D0 _ _ h1 h2⟩
    have le : z.1 * Dk s z.1 z.2 ≤ (1 - exp (-(s * z.1))) * (1 - exp (-(s * z.2))) := by
      rw [← Dk_sym h1 h2]; exact le_add_of_nonneg_right (mul_nonneg h2.le (D0 _ _ h2 h1))
    have k0 : 0 ≤ kernel a b z.1 z.2 := add_nonneg (mul_nonneg (rpow_nonneg h1.le _) (rpow_nonneg h2.le _))
      (mul_nonneg (rpow_nonneg h1.le _) (rpow_nonneg h2.le _))
    have t : |ξ z.1 * φ z.2 + φ z.1 * ξ z.2| ≤ |ξ z.1| * φ z.2 + φ z.1 * |ξ z.2| := by
      refine (abs_add_le _ _).trans_eq ?_
      rw [abs_mul, abs_mul, abs_of_nonneg (nn _), abs_of_nonneg (nn _)]
    have n : ‖br z‖ = z.1 * kernel a b z.1 z.2 * |ξ z.1 * φ z.2 + φ z.1 * ξ z.2| := by
      simp only [hbr, Real.norm_eq_abs, abs_mul, abs_of_nonneg h1.le, abs_of_nonneg k0]
    have G1 := g0' _ h1
    have G2 := g0' _ h2
    have ax : ∀ (j : ℝ) (x : ℝ), 0 < x → |gx j x| = (1 - exp (-(s * x))) * x ^ j * |ξ x| := fun j x hx => by
      simp only [hgx, abs_mul, abs_of_nonneg (g0' x hx), abs_of_nonneg (rpow_nonneg hx.le j)]
    have ap : ∀ (j : ℝ) (x : ℝ), 0 < x → |gp j x| = (1 - exp (-(s * x))) * x ^ j * φ x := fun j x hx => by
      simp only [hgp, abs_mul, abs_of_nonneg (g0' x hx), abs_of_nonneg (rpow_nonneg hx.le j), abs_of_nonneg (nn x)]
    rw [n, ax a _ h1, ax b _ h1, ax a _ h2, ax b _ h2, ap a _ h1, ap b _ h1, ap a _ h2, ap b _ h2]
    calc Dk s z.1 z.2 * (z.1 * kernel a b z.1 z.2 * |ξ z.1 * φ z.2 + φ z.1 * ξ z.2|)
        = (z.1 * Dk s z.1 z.2) * (kernel a b z.1 z.2 * |ξ z.1 * φ z.2 + φ z.1 * ξ z.2|) := by ring
      _ ≤ ((1 - exp (-(s * z.1))) * (1 - exp (-(s * z.2))))
            * (kernel a b z.1 z.2 * (|ξ z.1| * φ z.2 + φ z.1 * |ξ z.2|)) :=
          mul_le_mul le (mul_le_mul_of_nonneg_left t k0) (mul_nonneg k0 (abs_nonneg _)) (mul_nonneg G1 G2)
      _ = _ := by unfold kernel; ring
  have mDb : AEStronglyMeasurable (fun z : ℝ × ℝ => Dk s z.1 z.2 * br z) pr := by
    refine Measurable.aestronglyMeasurable ?_
    unfold Dk; fun_prop
  have I : Integrable (fun z : ℝ × ℝ => Dk s z.1 z.2 * br z) pr := by
    refine M.mono' mDb ?_
    filter_upwards [bound] with z hz
    rw [norm_mul, norm_of_nonneg hz.2]; exact hz.1
  have T : Integrable (Function.uncurry F) (μ.prod pr) := by
    rw [integrable_prod_iff' mF.aestronglyMeasurable]
    refine ⟨inner.mono fun z hz => hz.1, M.mono' (mF.aestronglyMeasurable.norm.prod_swap.integral_prod_right') ?_⟩
    filter_upwards [bound, inner] with z hz hi
    rw [norm_of_nonneg (integral_nonneg fun _ => norm_nonneg _)]
    exact hi.2.2.le.trans hz.1
  have L : ∫ x, Jf (s * x) * ξ x ∂μ = ∫ z, Dk s z.1 z.2 * br z ∂pr := by
    have e : ∀ᵐ x ∂μ, Jf (s * x) * ξ x = ∫ z, F x z ∂pr := by
      filter_upwards [l, ae_restrict_mem measurableSet_Ioi] with x hx (x0 : 0 < x)
      have mC : MeasurableSet (crossing x) := by
        unfold crossing
        exact ((measurableSet_lt measurable_const measurable_fst).inter
          ((measurableSet_lt measurable_fst measurable_const).inter (measurableSet_lt (by fun_prop) measurable_snd)))
      have R : ∫ p in crossing x, br p = ∫ z, (crossing x).indicator br z ∂pr := by
        rw [integral_indicator mC, hpr, hμ, Measure.prod_restrict, Measure.restrict_restrict mC, ← Measure.volume_eq_prod,
          inter_eq_self_of_subset_left]
        rintro ⟨p, q⟩ ⟨h1, h2, h3⟩
        exact ⟨h1, show 0 < q by simp only at h2 h3; linarith⟩
      have Fe : (fun z => F x z) =ᵐ[pr] fun z => Jf (s * x) / x ^ 2 * (crossing x).indicator br z := by
        filter_upwards [pos2] with z hz
        have iff : (x, z) ∈ S ↔ z ∈ crossing x := by
          constructor
          · rintro ⟨h1, h2⟩
            have h1' : z.1 < x := h1
            have h2' : x < z.1 + z.2 := h2
            exact ⟨hz.1, h1', by linarith⟩
          · rintro ⟨_, h1, h2⟩
            exact ⟨h1, show x < z.1 + z.2 by linarith⟩
        simp only [hF]
        by_cases h : z ∈ crossing x
        · rw [indicator_of_mem (iff.2 h), indicator_of_mem h]
        · rw [indicator_of_notMem (mt iff.1 h), indicator_of_notMem h, mul_zero]
      have x2 : x ^ 2 ≠ 0 := pow_ne_zero _ x0.ne'
      rw [integral_congr_ae Fe, integral_const_mul, ← R, ← hx]
      field_simp
    rw [integral_congr_ae e, integral_integral_swap T]
    exact integral_congr_ae (inner.mono fun z hz => hz.2.1)
  -- symmetrisation
  have I' : Integrable (fun z : ℝ × ℝ => Dk s z.2 z.1 * br z.swap) pr := I.swap
  have sw : ∫ z, Dk s z.2 z.1 * br z.swap ∂pr = ∫ z, Dk s z.1 z.2 * br z ∂pr :=
    integral_prod_swap (μ := μ) (ν := μ) fun z => Dk s z.1 z.2 * br z
  have A : Integrable (fun z : ℝ × ℝ => gx a z.1 * gp b z.2) pr := ga.mul_prod fb
  have B : Integrable (fun z : ℝ × ℝ => gp a z.1 * gx b z.2) pr := fa.mul_prod gb
  have C : Integrable (fun z : ℝ × ℝ => gx b z.1 * gp a z.2) pr := gb.mul_prod fa
  have D : Integrable (fun z : ℝ × ℝ => gp b z.1 * gx a z.2) pr := fb.mul_prod ga
  have AB : Integrable (fun z : ℝ × ℝ => gx a z.1 * gp b z.2 + gp a z.1 * gx b z.2) pr := A.add B
  have ABC : Integrable (fun z : ℝ × ℝ => gx a z.1 * gp b z.2 + gp a z.1 * gx b z.2 + gx b z.1 * gp a z.2) pr := AB.add C
  have two : (∫ z, Dk s z.1 z.2 * br z ∂pr) + (∫ z, Dk s z.1 z.2 * br z ∂pr)
      = ∫ z, (gx a z.1 * gp b z.2 + gp a z.1 * gx b z.2 + gx b z.1 * gp a z.2 + gp b z.1 * gx a z.2) ∂pr := by
    nth_rewrite 2 [← sw]
    rw [← integral_add I I']
    refine integral_congr_ae ?_
    filter_upwards [pos2] with z hz
    have h := Dk_sym (s := s) hz.1 hz.2
    simp only [hbr, hgx, hgp, Prod.fst_swap, Prod.snd_swap, kernel]
    linear_combination ((z.1 ^ a * z.2 ^ b + z.1 ^ b * z.2 ^ a) * (ξ z.1 * φ z.2 + φ z.1 * ξ z.2)) * h
  rw [integral_add ABC D, integral_add AB C, integral_add A B] at two
  have pm : ∀ f g : ℝ → ℝ, ∫ z, f z.1 * g z.2 ∂pr = (∫ x, f x ∂μ) * ∫ x, g x ∂μ := fun f g => integral_prod_mul f g
  rw [pm (gx a), pm (gp a), pm (gx b), pm (gp b), ← L] at two
  simp only [hgx, hgp] at two
  linarith


/-! ### transforms of a signed density -/
lemma Sm_cont {g U : ℝ → ℝ} {C : ℝ} (ig : IntegrableOn g (Ioi 0)) (cU : Continuous U) (b : ∀ z, |U z| ≤ C) :
    Continuous (Sm g U) := by
  refine continuous_of_dominated (bound := fun x => |g x| * C)
    (fun t => ig.aestronglyMeasurable.mul (cU.measurable.comp (by fun_prop)).aestronglyMeasurable)
    (fun t => .of_forall fun x => ?_) (ig.abs.mul_const C) (.of_forall fun x => by fun_prop)
  rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_left (b _) (abs_nonneg _)

/-- `∫ Sm g U = (∫ U)(∫ g)` -/
lemma Sm_line {g U : ℝ → ℝ} (mg : Measurable g) (ig : IntegrableOn g (Ioi 0)) (cU : Continuous U) (iU : Integrable U)
    (U0 : ∀ z, 0 ≤ U z) : Integrable (Sm g U) ∧ ∫ t, Sm g U t = (∫ z, U z) * ∫ x in Ioi 0, g x := by
  have I : Integrable (Function.uncurry fun t x => g x * U (t + log x)) (volume.prod (volume.restrict (Ioi 0))) := by
    have m : AEStronglyMeasurable (Function.uncurry fun t x => g x * U (t + log x)) (volume.prod (volume.restrict (Ioi 0))) := by
      refine Measurable.aestronglyMeasurable ?_
      have := cU.measurable
      unfold Function.uncurry; fun_prop
    rw [integrable_prod_iff' m]
    refine ⟨.of_forall fun x => (iU.comp_add_right (log x)).const_mul (g x), (ig.abs.mul_const (∫ z, U z)).congr (.of_forall fun x => ?_)⟩
    simp only [Function.uncurry, norm_mul, Real.norm_eq_abs, abs_of_nonneg (U0 _)]
    rw [integral_const_mul, integral_add_right_eq_self U]
  refine ⟨I.integral_prod_left, ?_⟩
  unfold Sm
  rw [integral_integral_swap I, ← integral_const_mul]
  refine integral_congr_ae (.of_forall fun x => ?_)
  simp only
  rw [integral_const_mul, integral_add_right_eq_self U, mul_comm]

lemma Tx_left {e : ℝ} {ξ : ℝ → ℝ} (i : IntegrableOn (fun x => x ^ (2:ℝ) * ξ x) (Ioi 0)) (t : ℝ) :
    |Tx e ξ t| ≤ (∫ x in Ioi 0, |x ^ (2:ℝ) * ξ x|) * exp (e * t) := by
  unfold Tx
  rw [abs_mul, abs_of_pos (exp_pos _)]
  have h : |∫ x in Ioi 0, (1 - (1 + exp t * x) * exp (-(exp t * x))) * ξ x|
      ≤ exp t ^ 2 * ∫ x in Ioi 0, |x ^ (2:ℝ) * ξ x| := by
    rw [← integral_const_mul, ← Real.norm_eq_abs]
    refine norm_integral_le_of_norm_le (i.abs.const_mul _) (ae_restrict_of_forall_mem measurableSet_Ioi fun x (hx : 0 < x) => ?_)
    have v := mul_nonneg (exp_pos t).le hx.le
    change ‖Jf (exp t * x) * ξ x‖ ≤ _
    rw [norm_mul, norm_of_nonneg (Jf_nn v), Real.norm_eq_abs, abs_mul, rpow_two, abs_of_nonneg (sq_nonneg x), ← mul_assoc, ← mul_pow]
    exact mul_le_mul_of_nonneg_right (Jf_le v).2 (abs_nonneg _)
  refine (mul_le_mul_of_nonneg_left h (exp_pos _).le).trans_eq ?_
  rw [← mul_assoc, ← exp_nat_mul, ← exp_add, mul_comm]
  congr 2; push_cast; ring

/-- the envelope integrals -/
lemma env_int {a b C p : ℝ} {ξ : ℝ → ℝ} (mξ : Measurable ξ) (h : ∀ x, 0 < x → |ξ x| ≤ C * x ^ (-1 - a - b) * (1 + x) ^ (-3 : ℝ))
    (C0 : 0 ≤ C) (s0 : 0 < a + b) (p1 : a + b < p) (p3 : p ≤ 3) : IntegrableOn (fun x => x ^ p * ξ x) (Ioi 0) := by
  have key : ∀ x : ℝ, 0 < x → ‖x ^ p * ξ x‖ ≤ C * x ^ (p - 1 - a - b) * (1 + x) ^ (-3 : ℝ) := fun x hx => by
    rw [norm_mul, norm_of_nonneg (rpow_nonneg hx.le _), Real.norm_eq_abs]
    refine (mul_le_mul_of_nonneg_left (h x hx) (rpow_nonneg hx.le _)).trans_eq ?_
    rw [show p - 1 - a - b = p + (-1 - a - b) by ring, rpow_add hx p]; ring
  have m : Measurable (fun x => x ^ p * ξ x) := by fun_prop
  rw [← Ioc_union_Ioi_eq_Ioi (zero_le_one' ℝ)]
  refine IntegrableOn.union ?_ ?_
  · have i : IntegrableOn (fun x : ℝ => x ^ (p - 1 - a - b)) (Ioc 0 1) := rpow_intOn (by linarith) 1
    refine (i.const_mul C).mono' m.aestronglyMeasurable (ae_restrict_of_forall_mem measurableSet_Ioc fun x hx => ?_)
    exact (key x hx.1).trans (mul_le_of_le_one_right (mul_nonneg C0 (rpow_nonneg hx.1.le _))
      (rpow_le_one_of_one_le_of_nonpos (by linarith [hx.1]) (by norm_num)))
  · have i : IntegrableOn (fun x : ℝ => x ^ (p - 4 - a - b)) (Ioi 1) := integrableOn_Ioi_rpow_of_lt (by linarith) one_pos
    refine (i.const_mul C).mono' m.aestronglyMeasurable (ae_restrict_of_forall_mem measurableSet_Ioi fun x (hx : 1 < x) => ?_)
    have x0 : (0:ℝ) < x := one_pos.trans hx
    refine (key x x0).trans ?_
    rw [show p - 4 - a - b = (p - 1 - a - b) + (-3) by ring, rpow_add x0, ← mul_assoc]
    exact mul_le_mul_of_nonneg_left (rpow_le_rpow_of_nonpos x0 (by linarith) (by norm_num))
      (mul_nonneg C0 (rpow_nonneg x0.le _))

lemma K0_int {l : ℝ} (l0 : 0 < l) (l1 : l < 1) : IntegrableOn (fun u => Jf u * u ^ (-1 - l)) (Ioi 0) := by
  have m : Measurable (fun u => Jf u * u ^ (-1 - l)) := by unfold Jf; fun_prop
  have key : ∀ u : ℝ, 0 < u → ‖Jf u * u ^ (-1 - l)‖ = Jf u * u ^ (-1 - l) := fun u hu =>
    norm_of_nonneg (mul_nonneg (Jf_nn hu.le) (rpow_nonneg hu.le _))
  rw [← Ioc_union_Ioi_eq_Ioi (zero_le_one' ℝ)]
  refine IntegrableOn.union ?_ ?_
  · have i : IntegrableOn (fun x : ℝ => x ^ (1 - l)) (Ioc 0 1) := rpow_intOn (by linarith) 1
    refine i.mono' m.aestronglyMeasurable (ae_restrict_of_forall_mem measurableSet_Ioc fun u hu => ?_)
    rw [key u hu.1, show (1:ℝ) - l = 2 + (-1 - l) by ring, rpow_add hu.1 2, rpow_two]
    exact mul_le_mul_of_nonneg_right (Jf_le hu.1.le).2 (rpow_nonneg hu.1.le _)
  · have i : IntegrableOn (fun x : ℝ => x ^ (-1 - l)) (Ioi 1) := integrableOn_Ioi_rpow_of_lt (by linarith) one_pos
    refine i.mono' m.aestronglyMeasurable (ae_restrict_of_forall_mem measurableSet_Ioi fun u (hu : 1 < u) => ?_)
    have u0 : (0:ℝ) < u := one_pos.trans hu
    rw [key u u0]
    exact mul_le_of_le_one_left (rpow_nonneg u0.le _) (Jf_le u0.le).1

lemma Tx_right {a b C : ℝ} {ξ : ℝ → ℝ} (h : ∀ x, 0 < x → |ξ x| ≤ C * x ^ (-1 - a - b) * (1 + x) ^ (-3 : ℝ))
    (C0 : 0 ≤ C) (s0 : 0 < a + b) (s1 : a + b < 1) (t : ℝ) :
    |Tx (1 - b) ξ t| ≤ (C * ∫ u in Ioi 0, Jf u * u ^ (-1 - (a + b))) * exp (-((1 - a) * t)) := by
  set l := a + b with hl
  set s := exp t with hs
  have s0' : 0 < s := exp_pos _
  have i := K0_int s0 s1
  have i2 : IntegrableOn (fun x => Jf (s * x) * x ^ (-1 - l)) (Ioi 0) := by
    have := (integrableOn_Ioi_comp_mul_left_iff (fun u => Jf u * u ^ (-1 - l)) 0 s0').2 (by rwa [mul_zero])
    refine IntegrableOn.congr_fun (this.const_mul (s ^ (1 + l))) (fun x (hx : 0 < x) => ?_) measurableSet_Ioi
    have e : s ^ (1 + l) * s ^ (-1 - l) = 1 := by rw [← rpow_add s0', show 1 + l + (-1 - l) = 0 by ring, rpow_zero]
    simp only [mul_rpow s0'.le hx.le]
    linear_combination (Jf (s * x) * x ^ (-1 - l)) * e
  have v : ∫ x in Ioi 0, Jf (s * x) * x ^ (-1 - l) = s ^ l * ∫ u in Ioi 0, Jf u * u ^ (-1 - l) := by
    have e : ∀ x ∈ Ioi (0:ℝ), Jf (s * x) * x ^ (-1 - l) = s ^ (1 + l) * (Jf (s * x) * (s * x) ^ (-1 - l)) := fun x (hx : 0 < x) => by
      have e : s ^ (1 + l) * s ^ (-1 - l) = 1 := by rw [← rpow_add s0', show 1 + l + (-1 - l) = 0 by ring, rpow_zero]
      rw [mul_rpow s0'.le hx.le]
      linear_combination (-(Jf (s * x) * x ^ (-1 - l))) * e
    rw [setIntegral_congr_fun measurableSet_Ioi e, integral_const_mul,
      integral_comp_mul_left_Ioi (fun u => Jf u * u ^ (-1 - l)) 0 s0', mul_zero, smul_eq_mul, ← mul_assoc,
      rpow_add s0', rpow_one]
    field_simp
  have le : |∫ x in Ioi 0, (1 - (1 + s * x) * exp (-(s * x))) * ξ x| ≤ C * (s ^ l * ∫ u in Ioi 0, Jf u * u ^ (-1 - l)) := by
    rw [← v, ← integral_const_mul, ← Real.norm_eq_abs]
    refine norm_integral_le_of_norm_le (i2.const_mul C) (ae_restrict_of_forall_mem measurableSet_Ioi fun x (hx : 0 < x) => ?_)
    have vv := mul_nonneg s0'.le hx.le
    change ‖Jf (s * x) * ξ x‖ ≤ _
    rw [norm_mul, norm_of_nonneg (Jf_nn vv), Real.norm_eq_abs]
    have hx' : |ξ x| ≤ C * x ^ (-1 - l) := by
      refine (h x hx).trans ?_
      rw [show -1 - a - b = -1 - l by rw [hl]; ring]
      exact mul_le_of_le_one_right (mul_nonneg C0 (rpow_nonneg hx.le _))
        (rpow_le_one_of_one_le_of_nonpos (by linarith) (by norm_num))
    exact (mul_le_mul_of_nonneg_left hx' (Jf_nn vv)).trans_eq (by ring)
  unfold Tx
  rw [← hs, abs_mul, abs_of_pos (exp_pos _)]
  refine (mul_le_mul_of_nonneg_left le (exp_pos _).le).trans_eq ?_
  have k : exp ((1 - b - 2) * t) * s ^ l = exp (-((1 - a) * t)) := by
    rw [hs, ← exp_mul, ← exp_add, hl]; congr 1; ring
  rw [← k]; ring

/-! ### calculus of the recovery operator -/
lemma Gd.ofle {m n A B : ℝ} {f : ℝ → ℝ} (c : Continuous f) (l : ∀ t, |f t| ≤ A * exp (m * t))
    (r : ∀ t, |f t| ≤ B * exp (-(n * t))) : Gd m n (max A B) f :=
  ⟨c, fun t => (l t).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (exp_pos _).le),
   fun t => (r t).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (exp_pos _).le)⟩

lemma Gd.tilt {m n C τ : ℝ} {f : ℝ → ℝ} (g : Gd m n C f) : Gd (m - τ) (n + τ) C (fun t => exp (-(τ * t)) * f t) := by
  have c := g.c
  refine ⟨by fun_prop, fun t => ?_, fun t => ?_⟩ <;> rw [abs_mul, abs_of_pos (exp_pos _)]
  · refine (mul_le_mul_of_nonneg_left (g.l t) (exp_pos _).le).trans_eq ?_
    rw [mul_left_comm, ← exp_add]; congr 2; ring
  · refine (mul_le_mul_of_nonneg_left (g.r t) (exp_pos _).le).trans_eq ?_
    rw [mul_left_comm, ← exp_add]; congr 2; ring

/-- the integrability behind `Cv j f t` -/
structure Cg (j : ℝ) (f : ℝ → ℝ) : Prop where
  c : Continuous f
  iL : ∀ t, IntegrableOn (fun y => exp (-(1 * y)) * f (t - y)) (Ioi 0)
  iR : ∀ (r t : ℝ), 0 ≤ r → IntegrableOn (fun y => exp (-(r * y)) * f (t + y)) (Ioi 0)
  S : ∀ t, Summable (fun k : ℕ => hc j (k + 1) * Rf (k + 1) f t)

lemma Gd.cg {m n C j : ℝ} {f : ℝ → ℝ} (g : Gd m n C f) (m0 : 0 < m) (n0 : 0 < n)
    (S : ∀ t, Summable (fun k : ℕ => hc j (k + 1) * Rf (k + 1) f t)) : Cg j f := by
  have c := g.c
  have i := g.int m0 n0
  refine ⟨c, fun t => ?_, fun r t r0 => ?_, S⟩
  · exact (integrableOn_exp_neg_Ioi 0).mul_bdd (g := fun y => f (t - y)) (c := C) (Continuous.aestronglyMeasurable (by fun_prop))
      (.of_forall fun y => g.bdd m0 n0 _) |>.congr (.of_forall fun y => by simp only [one_mul])
  · refine ((i.comp_add_left t).integrableOn).bdd_mul (c := 1) (Continuous.aestronglyMeasurable (by fun_prop))
      (ae_restrict_of_forall_mem measurableSet_Ioi fun y (hy : 0 < y) => ?_)
    rw [norm_of_nonneg (exp_pos _).le, exp_le_one_iff, neg_nonpos]
    exact mul_nonneg r0 hy.le

lemma Cv_lin {j c : ℝ} {f g : ℝ → ℝ} (F : Cg j f) (G : Cg j g) (t : ℝ) :
    Summable (fun k : ℕ => hc j (k + 1) * Rf (k + 1) (fun s => f s + c * g s) t) ∧
    Cv j (fun s => f s + c * g s) t = Cv j f t + c * Cv j g t := by
  have L : Lf 1 (fun s => f s + c * g s) t = Lf 1 f t + c * Lf 1 g t := by
    unfold Lf
    rw [← integral_const_mul, ← integral_add (F.iL t) ((G.iL t).const_mul c)]
    exact integral_congr_ae (.of_forall fun y => by ring)
  have R : ∀ r : ℝ, 0 ≤ r → Rf r (fun s => f s + c * g s) t = Rf r f t + c * Rf r g t := fun r r0 => by
    unfold Rf
    rw [← integral_const_mul, ← integral_add (F.iR r t r0) ((G.iR r t r0).const_mul c)]
    exact integral_congr_ae (.of_forall fun y => by ring)
  have e : (fun k : ℕ => hc j (k + 1) * Rf (k + 1) (fun s => f s + c * g s) t)
      = fun k : ℕ => hc j (k + 1) * Rf (k + 1) f t + c * (hc j (k + 1) * Rf (k + 1) g t) := by
    funext k; rw [R _ (by positivity)]; ring
  refine ⟨e ▸ (F.S t).add ((G.S t).mul_left c), ?_⟩
  unfold Cv
  rw [e, (F.S t).tsum_add ((G.S t).mul_left c), tsum_mul_left, L, R 0 le_rfl]
  ring

/-- `|f'| ≤ 2 f` lets one differentiate the recovery operator -/
lemma shift_bd {f f' : ℝ → ℝ} (d : ∀ t, HasDerivAt f (f' t) t) (b : ∀ t, |f' t| ≤ 2 * f t) (z w : ℝ) :
    f z ≤ exp (2 * |z - w|) * f w := by
  have d2 : ∀ c t : ℝ, HasDerivAt (fun t => f t * exp (c * t)) ((f' t + c * f t) * exp (c * t)) t := fun c t => by
    refine ((d t).mul ((hasDerivAt_id t).const_mul c).exp).congr_deriv ?_
    simp only [id]; ring
  have A : Antitone (fun t => f t * exp (-2 * t)) := by
    refine antitone_of_hasDerivAt_nonpos (d2 (-2)) fun t => mul_nonpos_of_nonpos_of_nonneg ?_ (exp_pos _).le
    have := (abs_le.1 (b t)).2; linarith
  have M : Monotone (fun t => f t * exp (2 * t)) := by
    refine monotone_of_hasDerivAt_nonneg (d2 2) fun t => mul_nonneg ?_ (exp_pos _).le
    have := (abs_le.1 (b t)).1; linarith
  have f0 : ∀ t, 0 ≤ f t := fun t => by have := (abs_nonneg _).trans (b t); linarith
  rcases le_total z w with h | h
  · have m : f z * exp (2 * z) ≤ f w * exp (2 * w) := M h
    rw [abs_of_nonpos (by linarith : z - w ≤ 0)]
    refine le_of_mul_le_mul_right (m.trans_eq ?_) (exp_pos (2 * z))
    rw [mul_right_comm, ← exp_add, mul_comm]; congr 2; ring
  · have m : f z * exp (-2 * z) ≤ f w * exp (-2 * w) := A h
    rw [abs_of_nonneg (by linarith : 0 ≤ z - w)]
    refine le_of_mul_le_mul_right (m.trans_eq ?_) (exp_pos (-2 * z))
    rw [mul_right_comm, ← exp_add, mul_comm]; congr 2; ring

lemma conv_deriv {f f' w : ℝ → ℝ} {σ : ℝ} (cf : Continuous f) (mf' : Measurable f') (d : ∀ t, HasDerivAt f (f' t) t)
    (b : ∀ t, |f' t| ≤ 2 * f t) (cw : Continuous w) (w0 : ∀ y, 0 ≤ w y)
    (i : ∀ t, IntegrableOn (fun y => w y * f (t + σ * y)) (Ioi 0)) (t : ℝ) :
    HasDerivAt (fun t => ∫ y in Ioi 0, w y * f (t + σ * y)) (∫ y in Ioi 0, w y * f' (t + σ * y)) t := by
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (F := fun x y => w y * f (x + σ * y))
    (F' := fun x y => w y * f' (x + σ * y)) (bound := fun y => 2 * exp 2 * (w y * f (t + σ * y)))
    (Metric.ball_mem_nhds t one_pos) (.of_forall fun x => (by fun_prop : Continuous _).aestronglyMeasurable) (i t)
    (cw.measurable.mul (mf'.comp (by fun_prop))).aestronglyMeasurable (.of_forall fun y x hx => ?_) ((i t).const_mul _)
    (.of_forall fun y x _ => ((d (x + σ * y)).comp_add_const x (σ * y)).const_mul (w y))).2
  rw [norm_mul, norm_of_nonneg (w0 y), Real.norm_eq_abs]
  have f0 : ∀ t, 0 ≤ f t := fun t => by have := (abs_nonneg _).trans (b t); linarith
  have h := shift_bd d b (x + σ * y) (t + σ * y)
  have e : |x + σ * y - (t + σ * y)| ≤ 1 := by
    rw [add_sub_add_right_eq_sub]; exact (Metric.mem_ball.1 hx).le
  have h' : f (x + σ * y) ≤ exp 2 * f (t + σ * y) :=
    h.trans (mul_le_mul_of_nonneg_right (exp_le_exp.2 (by linarith)) (f0 _))
  refine (mul_le_mul_of_nonneg_left ((b _).trans (mul_le_mul_of_nonneg_left h' zero_le_two)) (w0 y)).trans_eq ?_
  ring

lemma Cv_deriv {j : ℝ} (j0 : 0 < j) (j1 : j < 1) {f f' : ℝ → ℝ} (F : Cg j f) (cf' : Continuous f')
    (d : ∀ t, HasDerivAt f (f' t) t) (b : ∀ t, |f' t| ≤ 2 * f t) :
    Cg j f' ∧ ∀ t, HasDerivAt (Cv j f) (Cv j f' t) t := by
  have mf' := cf'.measurable
  have f0 : ∀ t, 0 ≤ f t := fun t => by have := (abs_nonneg _).trans (b t); linarith
  have dom : ∀ (g : ℝ → ℝ) (w : ℝ → ℝ), Continuous g → Continuous w → (∀ y, 0 ≤ w y) → (∀ y, |f' (g y)| ≤ 2 * f (g y)) →
      IntegrableOn (fun y => w y * f (g y)) (Ioi 0) → IntegrableOn (fun y => w y * f' (g y)) (Ioi 0) := fun g w cg cw w0 h i => by
    refine (i.const_mul 2).mono' (cw.mul (cf'.comp cg)).aestronglyMeasurable (.of_forall fun y => ?_)
    rw [norm_mul, norm_of_nonneg (w0 y), Real.norm_eq_abs, mul_left_comm]
    exact mul_le_mul_of_nonneg_left (h y) (w0 y)
  have iL' : ∀ t, IntegrableOn (fun y => exp (-(1 * y)) * f' (t - y)) (Ioi 0) := fun t =>
    dom (fun y => t - y) (fun y => exp (-(1 * y))) (by fun_prop) (by fun_prop) (fun _ => (exp_pos _).le) (fun _ => b _) (F.iL t)
  have iR' : ∀ (r t : ℝ), 0 ≤ r → IntegrableOn (fun y => exp (-(r * y)) * f' (t + y)) (Ioi 0) := fun r t r0 =>
    dom (fun y => t + y) (fun y => exp (-(r * y))) (by fun_prop) (by fun_prop) (fun _ => (exp_pos _).le) (fun _ => b _) (F.iR r t r0)
  have dR : ∀ r : ℝ, 0 ≤ r → ∀ t, HasDerivAt (Rf r f) (Rf r f' t) t := fun r r0 t => by
    have := conv_deriv (w := fun y => exp (-(r * y))) (σ := 1) F.c mf' d b (by fun_prop) (fun _ => (exp_pos _).le)
      (fun s => by simpa only [one_mul] using F.iR r s r0) t
    simp only [one_mul] at this
    exact this
  have dL : ∀ t, HasDerivAt (Lf 1 f) (Lf 1 f' t) t := fun t => by
    have := conv_deriv (w := fun y => exp (-(1 * y))) (σ := -1) F.c mf' d b (by fun_prop) (fun _ => (exp_pos _).le)
      (fun s => by simpa only [neg_one_mul, ← sub_eq_add_neg] using F.iL s) t
    simp only [neg_one_mul, ← sub_eq_add_neg] at this
    exact this
  have hnn : ∀ k : ℕ, 0 ≤ hc j (k + 1) := fun k => (hc_sign (by linarith) j1 k).1 j0.le
  have bR : ∀ (k : ℕ) t, ‖hc j (k + 1) * Rf (k + 1) f' t‖ ≤ 2 * (hc j (k + 1) * Rf (k + 1) f t) := fun k t => by
    rw [norm_mul, norm_of_nonneg (hnn k), mul_left_comm]
    refine mul_le_mul_of_nonneg_left ?_ (hnn k)
    unfold Rf
    rw [← integral_const_mul]
    refine norm_integral_le_of_norm_le ((F.iR _ t (by positivity)).const_mul 2) (.of_forall fun y => ?_)
    rw [norm_mul, norm_of_nonneg (exp_pos _).le, Real.norm_eq_abs, mul_left_comm]
    exact mul_le_mul_of_nonneg_left (b _) (exp_pos _).le
  have S' : ∀ t, Summable (fun k : ℕ => hc j (k + 1) * Rf (k + 1) f' t) := fun t =>
    Summable.of_norm_bounded ((F.S t).mul_left 2) fun k => bR k t
  refine ⟨⟨cf', iL', iR', S'⟩, fun t => ?_⟩
  have sb : ∀ (k : ℕ), ∀ s ∈ Metric.ball t 1, ‖hc j (k + 1) * Rf (k + 1) f' s‖
      ≤ 2 * exp 2 * (hc j (k + 1) * Rf (k + 1) f t) := fun k s hs => by
    refine (bR k s).trans ?_
    rw [mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ zero_le_two
    rw [mul_left_comm]
    refine mul_le_mul_of_nonneg_left ?_ (hnn k)
    unfold Rf
    rw [← integral_const_mul]
    refine integral_mono (F.iR _ s (by positivity)) ((F.iR _ t (by positivity)).const_mul _) fun y => ?_
    have e : |s + y - (t + y)| ≤ 1 := by rw [add_sub_add_right_eq_sub]; exact (Metric.mem_ball.1 hs).le
    have h : f (s + y) ≤ exp 2 * f (t + y) :=
      (shift_bd d b _ _).trans (mul_le_mul_of_nonneg_right (exp_le_exp.2 (by linarith)) (f0 _))
    exact (mul_le_mul_of_nonneg_left h (exp_pos _).le).trans_eq (by ring)
  have dS := hasDerivAt_tsum_of_isPreconnected (u := fun k : ℕ => 2 * exp 2 * (hc j (k + 1) * Rf (k + 1) f t))
    (g := fun (k : ℕ) s => hc j (k + 1) * Rf (k + 1) f s) (g' := fun (k : ℕ) s => hc j (k + 1) * Rf (k + 1) f' s)
    ((F.S t).mul_left _) Metric.isOpen_ball (convex_ball t 1).isPreconnected
    (fun k s _ => (dR _ (by positivity) s).const_mul _) sb (Metric.mem_ball_self one_pos) (F.S t)
    (Metric.mem_ball_self one_pos)
  exact (((dL t).const_mul j).add ((dR 0 le_rfl t).const_mul (1 - j ^ 2))).add dS

/-! ### integration by parts for the primitive -/
lemma parts {T Y : ℝ → ℝ} {C D r σ : ℝ} (cT : Continuous T) (bT : ∀ t, |T t| ≤ C) (bY : ∀ t, |Y t| ≤ D)
    (d : ∀ t, HasDerivAt Y (-(T t)) t) (r0 : 0 < r) (t : ℝ) :
    σ * (∫ y in Ioi 0, exp (-(r * y)) * T (t + σ * y)) = Y t - r * ∫ y in Ioi 0, exp (-(r * y)) * Y (t + σ * y) := by
  have cY : Continuous Y := continuous_iff_continuousAt.2 fun t => (d t).continuousAt
  have E := (exp_int_Ioi r0).1
  have iT : IntegrableOn (fun y => exp (-(r * y)) * T (t + σ * y)) (Ioi 0) :=
    E.mul_bdd (c := C) (Continuous.aestronglyMeasurable (by fun_prop)) (.of_forall fun y => bT _)
  have iY : IntegrableOn (fun y => exp (-(r * y)) * Y (t + σ * y)) (Ioi 0) :=
    E.mul_bdd (c := D) (Continuous.aestronglyMeasurable (by fun_prop)) (.of_forall fun y => bY _)
  have dd : ∀ y ∈ Ici (0:ℝ), HasDerivAt (fun y => exp (-(r * y)) * Y (t + σ * y))
      (-r * (exp (-(r * y)) * Y (t + σ * y)) + -σ * (exp (-(r * y)) * T (t + σ * y))) y := fun y _ => by
    have h1 := (((hasDerivAt_id y).const_mul r).neg).exp
    have h2 := (d (t + σ * y)).comp y (((hasDerivAt_id y).const_mul σ).const_add t)
    refine (h1.mul h2).congr_deriv ?_
    simp only [id, Pi.neg_apply, Function.comp_def]; ring
  have L : Tendsto (fun y => exp (-(r * y)) * Y (t + σ * y)) atTop (𝓝 0) := by
    have e : Tendsto (fun y => exp (-(r * y)) * D) atTop (𝓝 0) := by
      have := (tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_id.const_mul_atTop r0)).mul_const D
      simpa using this
    refine squeeze_zero_norm (fun y => ?_) e
    rw [norm_mul, norm_of_nonneg (exp_pos _).le, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left (bY _) (exp_pos _).le
  have I := integral_Ioi_of_hasDerivAt_of_tendsto' dd ((iY.const_mul (-r)).add (iT.const_mul (-σ))) L
  rw [integral_add (iY.const_mul (-r)) (iT.const_mul (-σ)), integral_const_mul, integral_const_mul] at I
  simp only [mul_zero, neg_zero, exp_zero, one_mul, add_zero] at I
  linarith


end
end Smol1
