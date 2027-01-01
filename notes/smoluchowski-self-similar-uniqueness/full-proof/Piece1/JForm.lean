import Piece1.Common
import Piece1.Transform
import Piece1.FactorId
import Piece1.Laplace

/-! The transforms through one measure, and the identity (6) for two profiles. -/
open MeasureTheory Set Filter Topology Real Bio.smoluchowski_self_similar_uniqueness
open scoped ENNReal
namespace Smol1
noncomputable section

lemma rpow_intOn {a : ℝ} (ha : -1 < a) (x : ℝ) : IntegrableOn (fun y : ℝ => y ^ a) (Ioc 0 x) :=
 (intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := x) ha).1

/-- The law of `x y`, `x` under `x dμ` and `y` uniform on `(0,1]`. Its density is `μ[z,∞)`. -/
def tl (μ : Measure ℝ) : Measure ℝ :=
 ((μ.withDensity fun x => ENNReal.ofReal x).prod (volume.restrict (Ioc 0 1))).map fun z => z.1 * z.2

instance {μ : Measure ℝ} [SFinite μ] : SFinite (tl μ) := by unfold tl; infer_instance

lemma tl_ae {μ : Measure ℝ} [SFinite μ] (pos : ∀ᵐ x ∂μ, 0 < x) :
  ∀ᵐ z ∂((μ.withDensity fun x => ENNReal.ofReal x).prod (volume.restrict (Ioc (0:ℝ) 1))), 0 < z.1 ∧ 0 < z.2 := by
 filter_upwards [Measure.quasiMeasurePreserving_fst.ae ((withDensity_absolutelyContinuous μ _).ae_le pos),
  Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem measurableSet_Ioc)] with z a b using ⟨a, b.1⟩

lemma tl_pos {μ : Measure ℝ} [SFinite μ] (pos : ∀ᵐ x ∂μ, 0 < x) : ∀ᵐ z ∂tl μ, 0 < z :=
 (ae_map_iff (by fun_prop) measurableSet_Ioi).2 ((tl_ae pos).mono fun _ h => mul_pos h.1 h.2)

/-- `∫ f dtl = ∫ ∫_0^x f dμ(x)`. -/
lemma tl_fub {μ : Measure ℝ} [SFinite μ] (pos : ∀ᵐ x ∂μ, 0 < x) {f : ℝ → ℝ} (i : Integrable f (tl μ)) :
  ∫ z, f z ∂tl μ = ∫ x, (∫ y in (0:ℝ)..x, f y) ∂μ := by
 have m : Measurable fun z : ℝ × ℝ => z.1 * z.2 := by fun_prop
 rw [tl, integral_map m.aemeasurable i.1, integral_prod (fun z : ℝ × ℝ => f (z.1 * z.2)) ((integrable_map_measure i.1 m.aemeasurable).1 i),
  (int_wd (φ := fun x => x) measurable_id (pos.mono fun _ h => h.le) _).1]
 congr 1 with x
 rw [← intervalIntegral.integral_of_le zero_le_one, intervalIntegral.mul_integral_comp_mul_left, mul_zero, mul_one]

lemma tl_int {μ : Measure ℝ} [SFinite μ] (pos : ∀ᵐ x ∂μ, 0 < x) {a : ℝ} (ha : -1 < a)
  (i : HasMom μ (1 + a)) :
  Integrable (fun z => z ^ a) (tl μ) ∧ Mom (tl μ) a = Mom μ (1 + a) / (1 + a) := by
 have j : Integrable (fun z => z ^ a) (tl μ) := by
  have A := (int_wd (φ := fun x => x) measurable_id (pos.mono fun _ h => h.le) fun x => x ^ a).2.2
   (i.congr (pos.mono fun x hx => by simp only [rpow_add hx, rpow_one]))
  refine (integrable_map_measure (by fun_prop) (by fun_prop)).2 ((A.mul_prod (rpow_intOn ha 1)).congr
   ((tl_ae pos).mono fun z h => (mul_rpow h.1.le h.2.le).symm))
 refine ⟨j, (tl_fub pos j).trans ((integral_congr_ae (pos.mono fun x hx => ?_)).trans (integral_div _ _))⟩
 rw [integral_rpow (.inl ha), zero_rpow (by linarith), sub_zero, add_comm]

/-- `J_a(s) = ∫ z^a e^{-sz} μ[z,∞) dz`; `J_1 = v`. -/
def Ja (μ : Measure ℝ) (a s : ℝ) : ℝ := ∫ z, z ^ a * exp (-(s * z)) ∂tl μ

lemma Ja_bd {μ : Measure ℝ} [SFinite μ] (pos : ∀ᵐ x ∂μ, 0 < x) {a s : ℝ} (ha : -1 < a) (hs : 0 ≤ s)
  (i : HasMom μ (1 + a)) : 0 ≤ Ja μ a s ∧ Ja μ a s ≤ Mom μ (1 + a) / (1 + a) := by
 have p := tl_pos pos
 obtain ⟨j, e⟩ := tl_int pos ha i
 refine ⟨integral_nonneg_of_ae (p.mono fun z hz => by positivity), e ▸ integral_mono_ae (exp_int p hs j) j
  (p.mono fun z hz => mul_le_of_le_one_right (by positivity) (exp_le_one_iff.2 (neg_nonpos.2 (mul_nonneg hs hz.le))))⟩

/-- `∫_0^∞ t^{-a} v(s+t) dt = Γ(1-a) J_a(s)`, that is `I^{1-a} v = J_a`. -/
lemma frac_J {μ : Measure ℝ} [SFinite μ] (pos : ∀ᵐ x ∂μ, 0 < x) {a s : ℝ} (ha : -1 < a) (ha1 : a < 1) (hs : 0 ≤ s)
  (i : HasMom μ (1 + a)) :
  ∫ t in Ioi 0, t ^ (-a) * Ja μ 1 (s + t) = Gamma (1 - a) * Ja μ a s := by
 have p := tl_pos pos
 have e : (fun z => z ^ a * exp (-(s * z))) =ᵐ[tl μ] fun z => z * exp (-(s * z)) * z ^ (a - 1) :=
  p.mono fun z hz => by simp only [rpow_sub_one hz.ne']; field_simp
 have h := (frac_pos (w := fun z => z * exp (-(s * z))) (hasK_exp ha1) (by fun_prop) (fun _ _ => (exp_pos _).le) p
  (by fun_prop) (fun z hz => by positivity) ((exp_int p hs (tl_int pos ha i).1).congr e)).2
 rw [← integral_congr_ae e] at h
 rw [Ja, ← h]
 refine setIntegral_congr_fun measurableSet_Ioi fun t _ => ?_
 rw [show -1 - (a - 1) = -a by ring, mul_comm]
 congr 1
 refine integral_congr_ae (.of_forall fun z => ?_)
 simp only
 rw [rpow_one, add_mul, neg_add, exp_add]; ring

/-- `Tr_a(s)/s = J_a(s) + (a/s) ∫_0^s J_a`, in the variable `x = log s`. -/
lemma Tr_J {μ : Measure ℝ} [SFinite μ] (pos : ∀ᵐ x ∂μ, 0 < x) {a : ℝ} (ha : -1 < a)
  (i : HasMom μ (1 + a)) (x : ℝ) :
  IntegrableOn (fun u => exp (-(1 * u)) * Ja μ a (exp (x - u))) (Ioi 0) ∧
   Tr μ a (exp x) / exp x = Ja μ a (exp x) + a * Kc 1 (fun t => Ja μ a (exp t)) x := by
 set s := exp x with hs
 have s0 : 0 < s := exp_pos x
 have p := tl_pos pos
 have j := (tl_int pos ha i).1
 have K : ∀ z, 0 < z → IntegrableOn (fun u => exp (-u) * exp (-(s * exp (-u) * z))) (Ioi 0) ∧
   ∫ u in Ioi 0, exp (-u) * exp (-(s * exp (-u) * z)) = k0 (s * z) / (s * z) := by
  intro z hz
  have d : ∀ u ∈ Ici (0:ℝ), HasDerivAt (fun u => exp (-(s * exp (-u) * z)) / (s * z))
    (exp (-u) * exp (-(s * exp (-u) * z))) u := fun u _ =>
   ((((hasDerivAt_neg u).exp.const_mul s).mul_const z).neg.exp.div_const (s * z)).congr_deriv (by
    simp only [Pi.neg_apply]; field_simp)
  have l := ((((tendsto_exp_neg_atTop_nhds_zero.const_mul s).mul_const z).neg).rexp).div_const (s * z)
  have n : ∀ u ∈ Ioi (0:ℝ), 0 ≤ exp (-u) * exp (-(s * exp (-u) * z)) := fun u _ => by positivity
  refine ⟨integrableOn_Ioi_deriv_of_nonneg' d n l, (integral_Ioi_of_hasDerivAt_of_nonneg' d n l).trans ?_⟩
  simp only [neg_zero, exp_zero, mul_one, mul_zero, zero_mul]; unfold k0; ring
 set F : ℝ → ℝ → ℝ := fun u z => z ^ a * (exp (-u) * exp (-(s * exp (-u) * z))) with hF
 have b : ∀ y, 0 < y → 0 ≤ k0 (s * y) / (s * y) ∧ k0 (s * y) / (s * y) ≤ 1 := fun y hy =>
  ⟨div_nonneg (k0_nonneg (mul_pos s0 hy).le) (mul_pos s0 hy).le, (div_le_one (mul_pos s0 hy)).2 (k0_le_self _)⟩
 have q : Integrable (fun z => z ^ a * (k0 (s * z) / (s * z))) (tl μ) :=
  int_le p (by unfold k0; fun_prop) j fun z hz =>
   ⟨mul_nonneg (rpow_nonneg hz.le _) (b z hz).1, mul_le_of_le_one_right (rpow_nonneg hz.le _) (b z hz).2⟩
 have eF : ∀ z, 0 < z → ∫ u in Ioi 0, F u z = z ^ a * (k0 (s * z) / (s * z)) := fun z hz =>
  (integral_const_mul _ _).trans (by rw [(K z hz).2])
 have J : Integrable (Function.uncurry F) ((volume.restrict (Ioi 0)).prod (tl μ)) :=
  swap_nn (by unfold Function.uncurry; simp only [hF]; fun_prop)
   (p.mono fun z hz => ⟨(K z hz).1.const_mul _, .of_forall fun u => by positivity⟩)
   (q.congr (p.mono fun z hz => (eF z hz).symm))
 have e : ∀ u, ∫ z, F u z ∂tl μ = exp (-(1 * u)) * Ja μ a (exp (x - u)) := fun u => by
  rw [Ja, ← integral_const_mul]
  congr 1 with z
  simp only [hF, one_mul, sub_eq_add_neg, exp_add, ← hs]; ring
 refine ⟨J.integral_prod_left.congr (.of_forall e), ?_⟩
 have k : Kc 1 (fun t => Ja μ a (exp t)) x = ∫ z, z ^ a * (k0 (s * z) / (s * z)) ∂tl μ := by
  unfold Kc
  rw [← integral_congr_ae (.of_forall e), integral_integral_swap J]
  exact integral_congr_ae (p.mono eF)
 have ij := (exp_int p s0.le j).add (q.const_mul a)
 rw [k, Ja, ← integral_const_mul, ← integral_add (exp_int p s0.le j) (q.const_mul a)]
 refine .trans ((integral_div _ _).symm.trans (integral_congr_ae (pos.mono fun x hx => ?_))) (tl_fub pos ij).symm
 have d : ∀ y, 0 < y → HasDerivAt (fun y => k0 (s * y) * y ^ a / s)
   (y ^ a * exp (-(s * y)) + a * (y ^ a * (k0 (s * y) / (s * y)))) y := fun y hy => by
  refine ((((hasDerivAt_id y).const_mul s).neg.exp.const_sub 1).mul
   (hasDerivAt_rpow_const (p := a) (.inl hy.ne'))).div_const s |>.congr_deriv ?_
  simp only [id, Pi.neg_apply, k0, rpow_sub_one hy.ne']; field_simp
 have l : Tendsto (fun y => k0 (s * y) * y ^ a / s) (𝓝[>] 0) (𝓝 0) := by
  have t := (continuousAt_rpow_const 0 (a + 1) (.inr (by linarith))).tendsto
  rw [zero_rpow (by linarith)] at t
  refine squeeze_zero' ?_ ?_ (t.mono_left nhdsWithin_le_nhds) <;>
   filter_upwards [self_mem_nhdsWithin] with y (hy : 0 < y)
  · have := k0_nonneg (mul_pos s0 hy).le
    positivity
  · rw [div_le_iff₀ s0, rpow_add_one hy.ne']
    linear_combination mul_le_mul_of_nonneg_right (k0_le_self (s * y)) (rpow_nonneg hy.le a)
 refine (sub_zero _).symm.trans (intervalIntegral.integral_eq_sub_of_hasDerivAt_of_tendsto hx (fun y hy => d y hy.1)
  ((intervalIntegrable_iff_integrableOn_Ioc_of_le hx.le).2 (((rpow_intOn ha x).const_mul (1 + |a|)).mono'
   (by unfold k0; fun_prop) ((ae_restrict_iff' measurableSet_Ioc).2 (.of_forall fun y hy => ?_)))) l
  ((d x hx).continuousAt.tendsto.mono_left nhdsWithin_le_nhds)).symm
 obtain ⟨b0, b1⟩ := b y hy.1
 have r := rpow_nonneg hy.1.le a
 have x1 : exp (-(s * y)) ≤ 1 := exp_le_one_iff.2 (neg_nonpos.2 (mul_pos s0 hy.1).le)
 refine (norm_add_le _ _).trans ?_
 rw [norm_mul, norm_mul, norm_mul, norm_of_nonneg r, norm_of_nonneg (exp_pos _).le, norm_of_nonneg b0, Real.norm_eq_abs a]
 linear_combination mul_le_mul_of_nonneg_left x1 r + |a| * mul_le_mul_of_nonneg_left b1 r

lemma J_one {μ : Measure ℝ} [SFinite μ] (pos : ∀ᵐ x ∂μ, 0 < x) {s : ℝ} (hs : 0 < s)
  (i2 : HasMom μ (1 + (1:ℝ))) : Ja μ 1 s = Ef μ s / s ^ 2 := by
 refine (tl_fub pos (exp_int (tl_pos pos) hs.le (tl_int pos (by norm_num) i2).1)).trans
  (.trans (integral_congr_ae (.of_forall fun x => ?_)) (integral_div _ _))
 have d : ∀ y ∈ uIcc 0 x, HasDerivAt (fun y => -((1 + s * y) * exp (-(s * y))) / s ^ 2) (y ^ (1:ℝ) * exp (-(s * y))) y := by
  intro y _
  have h := (hasDerivAt_id y).const_mul s
  refine (((h.const_add 1).mul h.neg.exp).neg.div_const _).congr_deriv ?_
  simp only [id, Pi.neg_apply, rpow_one]
  field_simp
  ring
 refine (intervalIntegral.integral_eq_sub_of_hasDerivAt d
  (Continuous.intervalIntegrable (by simp only [rpow_one]; fun_prop) _ _)).trans ?_
 simp only [mul_zero, neg_zero, exp_zero, add_zero, mul_one]
 ring

/-- `U_l(x) = e^{(1-l)x} v(e^x)`. -/
def Um (l : ℝ) (μ : Measure ℝ) (x : ℝ) : ℝ := exp ((1 - l) * x) * Ja μ 1 (exp x)

lemma Um_eq {α β l : ℝ} {μ : Measure ℝ} (P : WP α β μ) (ia : HasMom μ (1 + α))
  (ib : HasMom μ (1 + β)) (i2 : HasMom μ (1 + (1:ℝ))) (x : ℝ) :
  Um l μ x = exp ((1 - l) * x) * (Tr μ α (exp x) / exp x * (Tr μ β (exp x) / exp x)) := by
 have := P.sfin
 rw [Um, J_one P.pos (exp_pos x) i2, transform_eq P ia ib (exp_pos x)]; ring

lemma k0_le_rpow {u m : ℝ} (u0 : 0 < u) (m0 : 0 ≤ m) (m1 : m ≤ 1) : k0 u ≤ u ^ m := by
 rcases le_total u 1 with c | c
 · have := rpow_le_rpow_of_exponent_ge u0 c m1
   rw [rpow_one] at this
   exact (k0_le_self u).trans this
 · exact (k0_le_one u).trans (one_le_rpow c m0)

/-- `|U_l| ≤ C min(e^{(1-l)x}, e^{-(1+l-m)x})`. -/
lemma Um_bd {l m : ℝ} {μ : Measure ℝ} [SFinite μ] (pos : ∀ᵐ x ∂μ, 0 < x) (m0 : 0 ≤ m) (m1 : m ≤ 1)
  (i1 : HasMom μ (1 + (0:ℝ))) (i2 : HasMom μ (1 + (1:ℝ)))
  (im : HasMom μ m) : Bd (1 - l) (1 + l - m) (Um l μ) := by
 have p := tl_pos pos
 have j := (tl_int pos (by norm_num) i2).1
 have M0 : ∀ p : ℝ, 0 ≤ Mom μ p := fun p => integral_nonneg_of_ae (pos.mono fun x hx => by positivity)
 have c : Continuous (Um l μ) := (by fun_prop : Continuous fun x => exp ((1 - l) * x)).mul
  (continuous_iff_continuousAt.2 fun x => lim_dom p (f := fun x z => z ^ (1:ℝ) * exp (-(exp x * z)))
   (fun x => by fun_prop) j (.of_forall fun x z hz => ⟨by positivity, mul_le_of_le_one_right (by positivity)
    (exp_le_one_iff.2 (neg_nonpos.2 (by positivity)))⟩) fun z _ =>
     (by fun_prop : Continuous fun x => z ^ (1:ℝ) * exp (-(exp x * z))).tendsto x)
 have a : ∀ x, |Um l μ x| = exp ((1 - l) * x) * Ja μ 1 (exp x) := fun x =>
  abs_of_nonneg (mul_nonneg (exp_pos _).le (Ja_bd pos (by norm_num) (exp_pos x).le i2).1)
 refine .of (C := Mom μ (1 + 1) + Mom μ m) c (fun x => ?_) fun x => ?_ <;> rw [a]
 · rw [mul_comm (_ + _)]
   have b := (Ja_bd pos (by norm_num) (exp_pos x).le i2).2
   rw [le_div_iff₀ (by norm_num)] at b
   exact mul_le_mul_of_nonneg_left (by linarith [M0 m, M0 (1 + 1)]) (exp_pos _).le
 set s := exp x with hs
 have s0 : 0 < s := exp_pos x
 have b2 : Ja μ 1 s ≤ Mom μ m * s ^ (m - 2) := by
  have e := ed_int pos s0 i1
  simp only [rpow_zero, mul_one] at e
  have h : Ef μ s ≤ Mom μ m * s ^ m := by
   unfold Ef Mom
   rw [← integral_mul_const]
   refine integral_mono_ae e.1 (im.mul_const _) (pos.mono fun y hy => ?_)
   have c := mul_pos s0 hy
   have k := k0_le_rpow c m0 m1
   rw [mul_rpow s0.le hy.le] at k
   have := mul_pos c (exp_pos (-(s * y)))
   unfold k0 at k
   linarith
  rw [J_one pos s0 i2, rpow_sub s0, rpow_two, mul_div_assoc']
  exact div_le_div_of_nonneg_right h (sq_nonneg _)
 have h := mul_le_mul_of_nonneg_left b2 (exp_pos ((1 - l) * x)).le
 have e : exp ((1 - l) * x) * (Mom μ m * s ^ (m - 2)) = Mom μ m * exp (-(1 + l - m) * x) := by
  rw [hs, ← exp_mul, mul_left_comm, ← exp_add]; congr 2; ring
 rw [e] at h
 exact h.trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (M0 _)) (exp_pos _).le)

/-- The substitution `t = e^y`. -/
lemma exp_line (f : ℝ → ℝ) : (IntegrableOn f (Ioi 0) ↔ Integrable fun y => exp y * f (exp y)) ∧
  ∫ t in Ioi 0, f t = ∫ y, exp y * f (exp y) := by
 have d := fun y (_ : y ∈ univ) => (hasDerivAt_exp y).hasDerivWithinAt (s := univ)
 have a := integrableOn_image_iff_integrableOn_abs_deriv_smul MeasurableSet.univ d exp_injective.injOn f
 have b := integral_image_eq_integral_abs_deriv_smul MeasurableSet.univ d exp_injective.injOn f
 simp only [image_univ, range_exp, abs_exp, smul_eq_mul, integrableOn_univ, setIntegral_univ] at a b
 exact ⟨a, b⟩

/-- The substitution `t = s (e^y - 1)`. -/
lemma exp_sub1 {s : ℝ} (s0 : 0 < s) (f : ℝ → ℝ) :
  (IntegrableOn f (Ioi 0) ↔ IntegrableOn (fun y => s * exp y * f (s * (exp y - 1))) (Ioi 0)) ∧
  ∫ t in Ioi 0, f t = ∫ y in Ioi 0, s * exp y * f (s * (exp y - 1)) := by
 have img : (fun y => s * (exp y - 1)) '' Ioi 0 = Ioi 0 := by
  ext t
  refine ⟨?_, fun (ht : 0 < t) => ?_⟩
  · rintro ⟨y, hy, rfl⟩
    exact mul_pos s0 (sub_pos.2 (one_lt_exp_iff.2 hy))
  · have q : 0 < t / s := div_pos ht s0
    exact ⟨log (1 + t / s), log_pos (by linarith), by simp only; rw [exp_log (by linarith)]; field_simp; ring⟩
 have d := fun y (_ : y ∈ Ioi (0:ℝ)) => (((hasDerivAt_exp y).sub_const 1).const_mul s).hasDerivWithinAt (s := Ioi 0)
 have inj : InjOn (fun y => s * (exp y - 1)) (Ioi 0) := fun u _ v _ h => exp_injective (by linarith [mul_left_cancel₀ s0.ne' h])
 have a := integrableOn_image_iff_integrableOn_abs_deriv_smul measurableSet_Ioi d inj f
 have b := integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi d inj f
 simp only [img, abs_of_pos (mul_pos s0 (exp_pos _)), smul_eq_mul] at a b
 exact ⟨a, b⟩

lemma line_split {f : ℝ → ℝ} (i : Integrable f) (x : ℝ) :
  (∫ w in Ioi 0, f (x + w)) + ∫ w in Ioi 0, f (x - w) = ∫ y, f y := by
 have h := integral_comp_neg_Ioi (-x) f
 rw [neg_neg, ← int_shift (fun y => f (-y)) (-x)] at h
 rw [int_shift f x, ← intervalIntegral.integral_Iic_add_Ioi (b := x) i.integrableOn i.integrableOn, ← h, add_comm]
 simp only [neg_add, neg_neg, sub_eq_add_neg]

/-- `∫ U_l = Γ(1-l) M_{1+l}/(1+l)`. -/
lemma Um_total {l : ℝ} {μ : Measure ℝ} [SFinite μ] (pos : ∀ᵐ x ∂μ, 0 < x) (l0 : -1 < l) (l1 : l < 1)
  (i : HasMom μ (1 + l)) : ∫ x, Um l μ x = Gamma (1 - l) * (Mom μ (1 + l) / (1 + l)) := by
 have h := frac_J pos l0 l1 le_rfl i
 simp only [zero_add] at h
 have z : Ja μ l 0 = Mom (tl μ) l := by simp only [Ja, zero_mul, neg_zero, exp_zero, mul_one]; rfl
 rw [← (tl_int pos l0 i).2, ← z, ← h, (exp_line _).2]
 congr 1 with x
 simp only [Um]
 rw [← mul_assoc, ← exp_mul, ← exp_add]; congr 2; ring

/-- `J_l(e^x) = Γ(1-l)^{-1} ∫_0^∞ (1-e^{-y})^{-l} U_l(x+y) dy`, from `t = e^x (e^y - 1)`. -/
lemma Um_J {l : ℝ} {μ : Measure ℝ} [SFinite μ] (pos : ∀ᵐ x ∂μ, 0 < x) (l0 : -1 < l) (l1 : l < 1)
  (i : HasMom μ (1 + l)) (x : ℝ) :
  Ja μ l (exp x) = (∫ y in Ioi 0, (g0 l y + 1) * Um l μ (x + y)) / Gamma (1 - l) := by
 rw [eq_div_iff (Gamma_pos_of_pos (by linarith)).ne', mul_comm, ← frac_J pos l0 l1 (exp_pos x).le i]
 set s := exp x with hs
 have s0 : 0 < s := exp_pos x
 rw [(exp_sub1 s0 _).2]
 refine setIntegral_congr_fun measurableSet_Ioi fun y (hy : 0 < y) => ?_
 have w := one_sub_exp_pos hy
 have e1 : s * (exp y - 1) = exp (x + y) * (1 - exp (-y)) := by
  have : exp y * exp (-y) = 1 := by rw [← exp_add, add_neg_cancel, exp_zero]
  rw [exp_add, ← hs]; linear_combination s * this
 have e2 : s + s * (exp y - 1) = exp (x + y) := by rw [exp_add, ← hs]; ring
 simp only [g0, sub_add_cancel, Um]
 rw [e2, e1, mul_rpow (exp_pos _).le w.le, hs, ← exp_add, ← exp_mul,
  show (1 - l) * (x + y) = (x + y) + (x + y) * -l by ring, exp_add (x + y) (_ * _)]
 ring

/-- `U_l` determines the profile. -/
lemma Um_inj {l : ℝ} {μ ν : Measure ℝ} [SigmaFinite μ] [SigmaFinite ν] (p : ∀ᵐ x ∂μ, 0 < x) (q : ∀ᵐ x ∂ν, 0 < x)
  (l0 : -1 < l) (l1 : l < 1) (i : HasMom μ (1 + l)) (j : HasMom ν (1 + l))
  (h : ∀ x, Um l μ x = Um l ν x) : μ = ν := by
 refine tr_injective p q i j fun s hs => ?_
 have a := (Tr_J p l0 i (log s)).2
 have b := (Tr_J q l0 j (log s)).2
 simp only [Um_J p l0 l1 i, Um_J q l0 l1 j, h] at a b
 rw [exp_log hs] at a b
 exact (div_left_inj' hs.ne').1 (a.trans b.symm)

/-- The identity (6) for the difference of two factors. -/
lemma en_factor {l a κ : ℝ} {μ ν : Measure ℝ} [SFinite μ] [SFinite ν] (p : ∀ᵐ x ∂μ, 0 < x) (q : ∀ᵐ x ∂ν, 0 < x)
  (l0 : -1 < l) (l1 : l < 1) (i : HasMom μ (1 + l)) (j : HasMom ν (1 + l))
  (a0 : 0 < a) (κ0 : 0 < κ) (κ1 : κ < 1) (A : Bd a κ (Um l μ)) (B : Bd a κ (Um l ν)) (x : ℝ) :
  Tr μ l (exp x) / exp x - Tr ν l (exp x) / exp x
   = (∫ w in Ioi 0, Kk l w * (Um l μ (x + w) - Um l ν (x + w))) + cpst l * Kc 1 (fun x => Um l μ x - Um l ν x) x
    + cst l * ∫ y in Ioi x, (Um l μ y - Um l ν y) := by
 rw [← factor_id l0 l1 a0 κ0 κ1 (A.sub B) (fun z => Ja μ l (exp z) - Ja ν l (exp z)) (fun z => ?_) x,
  (Tr_J p l0 i x).2, (Tr_J q l0 j x).2]
 · unfold Kc
   simp only [mul_sub]
   rw [integral_sub (Tr_J p l0 i x).1 (Tr_J q l0 j x).1]; ring
 have int : ∀ {h : ℝ → ℝ}, Bd a κ h → IntegrableOn (fun y => (g0 l y + 1) * h (z + y)) (Ioi 0) := fun {h} G => by
  obtain ⟨M, hM⟩ := G.bdd a0.le κ0.le
  have := G.1
  refine (((g0_int l0 l1).mul_bdd (g := fun y => h (z + y)) (c := M) (by fun_prop)
   (.of_forall fun z => hM _)).add ((G.int a0 κ0).comp_add_left z).integrableOn).congr (.of_forall fun y => ?_)
  simp only [Pi.add_apply]; ring
 rw [Um_J p l0 l1 i z, Um_J q l0 l1 j z, ← sub_div, ← integral_sub (int A) (int B)]
 simp only [mul_sub]

end
end Smol1
