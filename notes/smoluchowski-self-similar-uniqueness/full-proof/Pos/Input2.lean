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

/-- testing the linearised flux equation with a weight `w`; `D p q` is the mass of `w` between `p` and `p + q` -/
lemma flux_test {a b : ℝ} {w g φ ξ : ℝ → ℝ} {D : ℝ → ℝ → ℝ} (mw : Measurable w) (mg : Measurable g)
    (mD : Measurable fun z : ℝ × ℝ => D z.1 z.2) (w0 : ∀ x, 0 < x → 0 ≤ w x) (g0 : ∀ x, 0 < x → 0 ≤ g x)
    (hD : ∀ p q, 0 < p → 0 < q → IntegrableOn w (Ioo p (p + q)) ∧ ∫ x in Ioo p (p + q), w x = D p q)
    (hg : ∀ p q, 0 < p → 0 < q → p * D p q + q * D q p ≤ g p * g q)
    (mφ : Measurable φ) (nn : ∀ x, 0 ≤ φ x) (mξ : Measurable ξ) (l : Lin a b φ ξ)
    (fa : IntegrableOn (fun x => g x * x ^ a * φ x) (Ioi 0)) (fb : IntegrableOn (fun x => g x * x ^ b * φ x) (Ioi 0))
    (ga : IntegrableOn (fun x => g x * x ^ a * ξ x) (Ioi 0)) (gb : IntegrableOn (fun x => g x * x ^ b * ξ x) (Ioi 0)) :
    IntegrableOn (fun z : ℝ × ℝ => (z.1 * D z.1 z.2 + z.2 * D z.2 z.1) *
      (z.1 ^ a * z.2 ^ b * (ξ z.1 * φ z.2 + φ z.1 * ξ z.2))) (Ioi 0 ×ˢ Ioi 0) ∧
    ∫ x in Ioi 0, w x * (x ^ 2 * ξ x) = ∫ z in Ioi 0 ×ˢ Ioi 0, (z.1 * D z.1 z.2 + z.2 * D z.2 z.1) *
      (z.1 ^ a * z.2 ^ b * (ξ z.1 * φ z.2 + φ z.1 * ξ z.2)) := by
  rw [IntegrableOn, Measure.volume_eq_prod, ← Measure.prod_restrict]
  set μ : Measure ℝ := volume.restrict (Ioi 0) with hμ
  have pos2 : ∀ᵐ z ∂μ.prod μ, 0 < z.1 ∧ 0 < z.2 := by
    rw [hμ, Measure.prod_restrict]
    exact ae_restrict_of_forall_mem (measurableSet_Ioi.prod measurableSet_Ioi) fun z hz => hz
  have D0 : ∀ p q, 0 < p → 0 < q → 0 ≤ D p q := fun p q hp hq => by
    rw [← (hD p q hp hq).2]; exact setIntegral_nonneg measurableSet_Ioo fun x hx => w0 x (hp.trans hx.1)
  set t : ℝ × ℝ → ℝ := fun z => ξ z.1 * φ z.2 + φ z.1 * ξ z.2 with ht
  -- each of the two channels is integrable
  have ch : ∀ {i j : ℝ}, IntegrableOn (fun x => g x * x ^ i * φ x) (Ioi 0) → IntegrableOn (fun x => g x * x ^ j * φ x) (Ioi 0) →
      IntegrableOn (fun x => g x * x ^ i * ξ x) (Ioi 0) → IntegrableOn (fun x => g x * x ^ j * ξ x) (Ioi 0) →
      Integrable (fun z : ℝ × ℝ => D z.1 z.2 * (z.1 * (z.1 ^ i * z.2 ^ j) * t z)) (μ.prod μ) := fun {i j} fi fj gi gj => by
    refine ((gi.norm.mul_prod fj.norm).add (fi.norm.mul_prod gj.norm)).mono' (by
      simp only [ht]; exact (mD.mul (by fun_prop)).aestronglyMeasurable) ?_
    filter_upwards [pos2] with z ⟨h1, h2⟩
    have k := mul_nonneg (rpow_nonneg h1.le i) (rpow_nonneg h2.le j)
    have le : z.1 * D z.1 z.2 ≤ g z.1 * g z.2 :=
      (le_add_of_nonneg_right (mul_nonneg h2.le (D0 _ _ h2 h1))).trans (hg _ _ h1 h2)
    have T : ‖t z‖ ≤ ‖ξ z.1‖ * ‖φ z.2‖ + ‖φ z.1‖ * ‖ξ z.2‖ := (norm_add_le _ _).trans_eq (by rw [norm_mul, norm_mul])
    have := mul_le_mul (mul_le_mul_of_nonneg_right le k) T (norm_nonneg _)
      (mul_nonneg (mul_nonneg (g0 _ h1) (g0 _ h2)) k)
    simp only [Pi.add_apply, norm_mul, norm_of_nonneg (D0 _ _ h1 h2), norm_of_nonneg h1.le, norm_of_nonneg (g0 _ h1),
      norm_of_nonneg (g0 _ h2), norm_of_nonneg (rpow_nonneg h1.le _), norm_of_nonneg (rpow_nonneg h2.le _)]
    linarith only [this]
  have c1 := ch fa fb ga gb
  have c2 := ch fb fa gb ga
  have sw : ∀ {i j : ℝ}, (fun z : ℝ × ℝ => D z.swap.1 z.swap.2 * (z.swap.1 * (z.swap.1 ^ i * z.swap.2 ^ j) * t z.swap))
      = fun z => z.2 * D z.2 z.1 * (z.1 ^ j * z.2 ^ i * t z) := fun {i j} => by
    funext z; simp only [ht, Prod.fst_swap, Prod.snd_swap]; ring
  have c2' := c2.swap
  rw [show (fun z : ℝ × ℝ => D z.1 z.2 * (z.1 * (z.1 ^ b * z.2 ^ a) * t z)) ∘ Prod.swap = _ from sw] at c2'
  have e : (fun z : ℝ × ℝ => (z.1 * D z.1 z.2 + z.2 * D z.2 z.1) * (z.1 ^ a * z.2 ^ b * t z))
      = fun z => D z.1 z.2 * (z.1 * (z.1 ^ a * z.2 ^ b) * t z) + z.2 * D z.2 z.1 * (z.1 ^ a * z.2 ^ b * t z) := by
    funext z; ring
  rw [e]
  refine ⟨c1.add c2', ?_⟩
  have e2 : ∫ z, z.2 * D z.2 z.1 * (z.1 ^ a * z.2 ^ b * t z) ∂μ.prod μ
      = ∫ z, D z.1 z.2 * (z.1 * (z.1 ^ b * z.2 ^ a) * t z) ∂μ.prod μ := by
    rw [← sw]; exact integral_prod_swap (μ := μ) (ν := μ) fun z => D z.1 z.2 * (z.1 * (z.1 ^ b * z.2 ^ a) * t z)
  rw [integral_add c1 c2', e2, ← integral_add c1 c2]
  -- the two orders of integration
  set br : ℝ × ℝ → ℝ := fun z => z.1 * kernel a b z.1 z.2 * t z with hbr
  have Ib : Integrable (fun z => D z.1 z.2 * br z) (μ.prod μ) :=
    (c1.add c2).congr (ae_of_all _ fun z => by simp only [hbr, kernel, Pi.add_apply]; ring)
  have mbr : Measurable br := by simp only [hbr, ht, kernel]; fun_prop
  set F : ℝ → ℝ × ℝ → ℝ := fun x z => (Ioo z.1 (z.1 + z.2)).indicator (fun x => w x * br z) x with hF
  have mF : Measurable (Function.uncurry F) := (show Measurable fun p : ℝ × ℝ × ℝ => w p.1 * br p.2 by fun_prop).indicator
    ((measurableSet_lt (measurable_fst.comp measurable_snd) measurable_fst).inter
      (measurableSet_lt measurable_fst (by fun_prop)) : MeasurableSet {p : ℝ × ℝ × ℝ | p.2.1 < p.1 ∧ p.1 < p.2.1 + p.2.2})
  have inner : ∀ c : ℝ, ∀ z : ℝ × ℝ, 0 < z.1 → 0 < z.2 → Integrable ((Ioo z.1 (z.1 + z.2)).indicator fun x => w x * c) μ ∧
      ∫ x, (Ioo z.1 (z.1 + z.2)).indicator (fun x => w x * c) x ∂μ = D z.1 z.2 * c := fun c z h1 h2 => by
    have e : μ.restrict (Ioo z.1 (z.1 + z.2)) = volume.restrict (Ioo z.1 (z.1 + z.2)) := by
      exact Measure.restrict_restrict_of_subset fun x hx => h1.trans hx.1
    constructor
    · rw [integrable_indicator_iff measurableSet_Ioo, IntegrableOn, e]; exact (hD _ _ h1 h2).1.mul_const c
    · rw [integral_indicator measurableSet_Ioo, e, integral_mul_const, (hD _ _ h1 h2).2]
  have T : Integrable (Function.uncurry F) (μ.prod (μ.prod μ)) := by
    rw [integrable_prod_iff' mF.aestronglyMeasurable]
    refine ⟨pos2.mono fun z hz => (inner (br z) z hz.1 hz.2).1, Ib.norm.congr (pos2.mono fun z hz => ?_)⟩
    show ‖D z.1 z.2 * br z‖ = ∫ x, ‖Function.uncurry F (x, z)‖ ∂μ
    rw [norm_mul, norm_of_nonneg (D0 _ _ hz.1 hz.2), ← (inner ‖br z‖ z hz.1 hz.2).2]
    refine integral_congr_ae (ae_restrict_of_forall_mem measurableSet_Ioi fun x hx => ?_)
    simp only [Function.uncurry, hF, indicator_apply]
    split_ifs
    · rw [norm_mul (w x), norm_of_nonneg (w0 x hx)]
    · rw [norm_zero]
  have L : ∫ x, w x * (x ^ 2 * ξ x) ∂μ = ∫ x, ∫ z, F x z ∂μ.prod μ ∂μ := by
    refine integral_congr_ae ?_
    filter_upwards [l] with x hx
    have mC : MeasurableSet (crossing x) := (measurableSet_lt measurable_const measurable_fst).inter
      ((measurableSet_lt measurable_fst measurable_const).inter (measurableSet_lt (by fun_prop) measurable_snd))
    have R : ∫ z, (crossing x).indicator br z ∂μ.prod μ = ∫ p in crossing x, br p := by
      rw [integral_indicator mC, hμ, Measure.prod_restrict, Measure.restrict_restrict mC, ← Measure.volume_eq_prod,
        inter_eq_self_of_subset_left]
      rintro ⟨p, q⟩ ⟨h1, h2, h3⟩
      exact ⟨h1, show 0 < q by simp only at h2 h3; linarith⟩
    rw [hx, ← R, ← integral_const_mul]
    refine integral_congr_ae (pos2.mono fun z hz => ?_)
    have iff : z ∈ crossing x ↔ x ∈ Ioo z.1 (z.1 + z.2) :=
      ⟨fun h => ⟨h.2.1, by linarith only [h.2.2]⟩, fun h => ⟨hz.1, h.1, by linarith only [h.2]⟩⟩
    by_cases h : z ∈ crossing x
    · simp only [hF, indicator_of_mem h, indicator_of_mem (iff.1 h)]
    · simp only [hF, indicator_of_notMem h, indicator_of_notMem (mt iff.2 h), mul_zero]
  rw [L, integral_integral_swap T]
  refine integral_congr_ae (pos2.mono fun z hz => ((inner (br z) z hz.1 hz.2).2).trans ?_)
  simp only [hbr, kernel]; ring

lemma prodlaw {a b s : ℝ} {φ ξ : ℝ → ℝ} (hs : 0 < s) (mφ : Measurable φ) (nn : ∀ x, 0 ≤ φ x) (mξ : Measurable ξ)
    (l : Lin a b φ ξ)
    (fa : IntegrableOn (fun x => (1 - exp (-(s * x))) * x ^ a * φ x) (Ioi 0))
    (fb : IntegrableOn (fun x => (1 - exp (-(s * x))) * x ^ b * φ x) (Ioi 0))
    (ga : IntegrableOn (fun x => (1 - exp (-(s * x))) * x ^ a * ξ x) (Ioi 0))
    (gb : IntegrableOn (fun x => (1 - exp (-(s * x))) * x ^ b * ξ x) (Ioi 0)) :
    ∫ x in Ioi 0, Jf (s * x) * ξ x
      = (∫ x in Ioi 0, (1 - exp (-(s * x))) * x ^ a * ξ x) * (∫ x in Ioi 0, (1 - exp (-(s * x))) * x ^ b * φ x)
      + (∫ x in Ioi 0, (1 - exp (-(s * x))) * x ^ b * ξ x) * (∫ x in Ioi 0, (1 - exp (-(s * x))) * x ^ a * φ x) := by
  have T := (flux_test (w := fun x => Jf (s * x) / x ^ 2) (g := fun x => 1 - exp (-(s * x))) (D := Dk s)
    (by unfold Jf; fun_prop) (by fun_prop) (by unfold Dk; fun_prop)
    (fun x hx => div_nonneg (Jf_nn (mul_pos hs hx).le) (sq_nonneg _))
    (fun x hx => sub_nonneg.2 (exp_le_one_iff.2 (neg_nonpos.2 (mul_pos hs hx).le)))
    (fun p q hp hq => ⟨(Dk_int hs hp hq).1.mono_set Ioo_subset_Ioc_self, by
      rw [← integral_Ioc_eq_integral_Ioo]; exact (Dk_int hs hp hq).2⟩)
    (fun p q hp hq => (Dk_sym hp hq).le) mφ nn mξ l fa fb ga gb).2
  have e : ∫ x in Ioi 0, Jf (s * x) / x ^ 2 * (x ^ 2 * ξ x) = ∫ x in Ioi 0, Jf (s * x) * ξ x :=
    setIntegral_congr_fun measurableSet_Ioi fun x (hx : 0 < x) => by field_simp
  rw [e, setIntegral_congr_fun (measurableSet_Ioi.prod measurableSet_Ioi) fun z (hz : 0 < z.1 ∧ 0 < z.2) =>
    (show _ = (1 - exp (-(s * z.1))) * z.1 ^ a * ξ z.1 * ((1 - exp (-(s * z.2))) * z.2 ^ b * φ z.2)
      + (1 - exp (-(s * z.1))) * z.1 ^ a * φ z.1 * ((1 - exp (-(s * z.2))) * z.2 ^ b * ξ z.2) by
      rw [Dk_sym hz.1 hz.2]; ring), Measure.volume_eq_prod, ← Measure.prod_restrict,
    integral_add (ga.mul_prod fb) (fa.mul_prod gb),
    integral_prod_mul (fun x => (1 - exp (-(s * x))) * x ^ a * ξ x) (fun x => (1 - exp (-(s * x))) * x ^ b * φ x),
    integral_prod_mul (fun x => (1 - exp (-(s * x))) * x ^ a * φ x) (fun x => (1 - exp (-(s * x))) * x ^ b * ξ x)] at T
  rw [T]; ring

/-! ### transforms of a signed density -/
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
