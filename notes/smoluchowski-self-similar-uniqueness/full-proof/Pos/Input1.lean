import Pos.Defs
open MeasureTheory Set Filter Topology Real Bio.smoluchowski_self_similar_uniqueness
namespace Smol1
noncomputable section

def Jf (v : ℝ) : ℝ := 1 - (1 + v) * exp (-v)
def Uf (e z : ℝ) : ℝ := exp ((e - 2) * z) * Jf (exp z)
def Fr (z : ℝ) : ℝ := (1 - exp (-exp z)) * exp (-z)
def Cv (j : ℝ) (f : ℝ → ℝ) (t : ℝ) : ℝ := j * Lf 1 f t + (1 - j ^ 2) * Rf 0 f t + ∑' k : ℕ, hc j (k + 1) * Rf (k + 1) f t

lemma Jf_nn {v : ℝ} (_h : 0 ≤ v) : 0 ≤ Jf v := by
  have a := add_one_le_exp v
  have : (1 + v) * exp (-v) ≤ 1 := by
    rw [exp_neg, ← div_eq_mul_inv, div_le_one (exp_pos _)]; linarith
  unfold Jf; linarith
lemma Jf_le {v : ℝ} (h : 0 ≤ v) : Jf v ≤ 1 ∧ Jf v ≤ v ^ 2 := by
  constructor
  · have : 0 ≤ (1 + v) * exp (-v) := mul_nonneg (by linarith) (exp_pos _).le
    unfold Jf; linarith
  · have a : 1 - v ≤ exp (-v) := by linarith [add_one_le_exp (-v)]
    have := mul_le_mul_of_nonneg_left a (show 0 ≤ 1 + v by linarith)
    unfold Jf; nlinarith

lemma Uf_cont (e : ℝ) : Continuous (Uf e) := by unfold Uf Jf; fun_prop
lemma Uf_nn (e z : ℝ) : 0 ≤ Uf e z := mul_nonneg (exp_pos _).le (Jf_nn (exp_pos _).le)
lemma Uf_le (e z : ℝ) : Uf e z ≤ exp (e * z) ∧ Uf e z ≤ exp ((e - 2) * z) := by
  have h := Jf_le (exp_pos z).le
  constructor
  · refine (mul_le_mul_of_nonneg_left h.2 (exp_pos _).le).trans_eq ?_
    rw [← exp_nat_mul, ← exp_add]; congr 1; push_cast; ring
  · exact mul_le_of_le_one_right (exp_pos _).le h.1

/-- continuous, `O(e^{mt})` at `-∞` and `O(e^{-nt})` at `+∞` -/
structure Gd (m n C : ℝ) (f : ℝ → ℝ) : Prop where
  c : Continuous f
  l : ∀ t, |f t| ≤ C * exp (m * t)
  r : ∀ t, |f t| ≤ C * exp (-(n * t))

lemma Gd.C0 {m n C : ℝ} {f : ℝ → ℝ} (g : Gd m n C f) : 0 ≤ C := by
  have := (abs_nonneg _).trans (g.l 0); simpa using this
lemma Gd.bdd {m n C : ℝ} {f : ℝ → ℝ} (g : Gd m n C f) (m0 : 0 < m) (n0 : 0 < n) (t : ℝ) : |f t| ≤ C := by
  rcases le_total t 0 with h | h
  · exact (g.l t).trans (mul_le_of_le_one_right g.C0 (exp_le_one_iff.2 (mul_nonpos_of_nonneg_of_nonpos m0.le h)))
  · exact (g.r t).trans (mul_le_of_le_one_right g.C0 (exp_le_one_iff.2 (neg_nonpos.2 (mul_nonneg n0.le h))))
lemma Gd.int {m n C : ℝ} {f : ℝ → ℝ} (g : Gd m n C f) (m0 : 0 < m) (n0 : 0 < n) : Integrable f := by
  rw [← integrableOn_univ, ← Iic_union_Ioi (a := (0:ℝ))]
  refine IntegrableOn.union ?_ ?_
  · exact ((integrableOn_exp_mul_Iic m0 0).const_mul C).mono' g.c.aestronglyMeasurable (.of_forall fun t => g.l t)
  · refine ((integrableOn_exp_mul_Ioi (neg_neg_of_pos n0) 0).const_mul C).mono' g.c.aestronglyMeasurable (.of_forall fun t => ?_)
    rw [neg_mul]; exact g.r t

lemma Uf_gd {e : ℝ} : Gd e (2 - e) 1 (Uf e) := by
  refine ⟨Uf_cont e, fun t => ?_, fun t => ?_⟩ <;> rw [abs_of_nonneg (Uf_nn _ _), one_mul]
  · exact (Uf_le e t).1
  · rw [show -((2 - e) * t) = (e - 2) * t by ring]; exact (Uf_le e t).2

lemma Fr_nn (z : ℝ) : 0 ≤ Fr z := mul_nonneg (sub_nonneg.2 (exp_le_one_iff.2 (neg_nonpos.2 (exp_pos _).le))) (exp_pos _).le
lemma Fr_le (z : ℝ) : Fr z ≤ 1 := by
  have a : 1 - exp (-exp z) ≤ exp z := by linarith [add_one_le_exp (-exp z)]
  refine (mul_le_mul_of_nonneg_right a (exp_pos _).le).trans_eq ?_
  rw [← exp_add, add_neg_cancel, exp_zero]

/-! ### the kernel identity -/
lemma exp_tail {c : ℝ} (c0 : 0 < c) : IntegrableOn (fun y => exp (-y) * exp (-(c * exp (-y)))) (Ioi 0) ∧
    ∫ y in Ioi 0, exp (-y) * exp (-(c * exp (-y))) = (1 - exp (-c)) / c := by
  have i : IntegrableOn (fun y => exp (-y) * exp (-(c * exp (-y)))) (Ioi 0) :=
    (integrableOn_exp_neg_Ioi 0).mul_bdd (c := 1) (Continuous.aestronglyMeasurable (by fun_prop))
      (.of_forall fun y => by
        rw [norm_of_nonneg (exp_pos _).le, exp_le_one_iff, neg_nonpos]; exact mul_nonneg c0.le (exp_pos _).le)
  refine ⟨i, ?_⟩
  have d : ∀ y ∈ Ici (0:ℝ), HasDerivAt (fun y => exp (-(c * exp (-y))) / c) (exp (-y) * exp (-(c * exp (-y)))) y := fun y _ => by
    refine (((((hasDerivAt_neg y).exp).const_mul c).neg.exp).div_const c).congr_deriv ?_
    simp only [Pi.neg_apply]; field_simp
  have L : Tendsto (fun y => exp (-(c * exp (-y))) / c) atTop (𝓝 (1 / c)) := by
    have := ((tendsto_exp_neg_atTop_nhds_zero.const_mul c).neg.rexp).div_const c
    simpa using this
  rw [integral_Ioi_of_hasDerivAt_of_tendsto' d i L, neg_zero, exp_zero, mul_one]
  ring

def Gu (j z : ℝ) : ℝ := ∫ u in Ioc (0:ℝ) 1, u ^ j * exp (-(exp z * u))

lemma Gu_int {j : ℝ} (j0 : 0 ≤ j) (z : ℝ) : IntegrableOn (fun u => u ^ j * exp (-(exp z * u))) (Ioc (0:ℝ) 1) :=
  (((continuous_rpow_const j0).mul (by fun_prop)).integrableOn_Ioc)

lemma Gu_sum {j : ℝ} (j0 : 0 < j) (z : ℝ) : Gu j z + j * Lf 1 (Gu j) z = Fr z := by
  set s := exp z with hs
  have s0 : 0 < s := exp_pos _
  have L : Lf 1 (Gu j) z = ∫ u in Ioc (0:ℝ) 1, u ^ j * ((1 - exp (-(s * u))) / (s * u)) := by
    unfold Lf Gu
    have e : ∀ y u : ℝ, exp (-(1 * y)) * (u ^ j * exp (-(exp (z - y) * u)))
        = u ^ j * (exp (-y) * exp (-((s * u) * exp (-y)))) := fun y u => by
      rw [one_mul, sub_eq_add_neg, exp_add, ← hs, show s * exp (-y) * u = s * u * exp (-y) by ring]; ring
    simp only [← integral_const_mul]
    simp only [e]
    rw [integral_integral_swap]
    · refine setIntegral_congr_fun measurableSet_Ioc fun u hu => ?_
      rw [integral_const_mul, (exp_tail (mul_pos s0 hu.1)).2]
    · have : Integrable (fun p : ℝ × ℝ => exp (-p.1) * 1) ((volume.restrict (Ioi 0)).prod (volume.restrict (Ioc (0:ℝ) 1))) :=
        (integrableOn_exp_neg_Ioi 0).mul_prod (integrable_const (1:ℝ))
      refine this.mono' (Measurable.aestronglyMeasurable (by unfold Function.uncurry; fun_prop)) ?_
      rw [Measure.prod_restrict]
      filter_upwards [ae_restrict_mem (measurableSet_Ioi.prod measurableSet_Ioc)] with p hp
      obtain ⟨_, u0, u1⟩ := hp
      simp only [Function.uncurry, mul_one]
      rw [norm_of_nonneg (mul_nonneg (rpow_nonneg u0.le _) (mul_nonneg (exp_pos _).le (exp_pos _).le))]
      refine (mul_le_of_le_one_left (mul_nonneg (exp_pos _).le (exp_pos _).le) (rpow_le_one u0.le u1 j0.le)).trans
        (mul_le_of_le_one_right (exp_pos _).le ?_)
      rw [exp_le_one_iff, neg_nonpos]
      exact mul_nonneg (mul_nonneg s0.le u0.le) (exp_pos _).le
  have d : ∀ u ∈ Ioo (0:ℝ) 1, HasDerivAt (fun u => u ^ j * ((1 - exp (-(s * u))) / s))
      (u ^ j * exp (-(s * u)) + j * (u ^ j * ((1 - exp (-(s * u))) / (s * u)))) u := fun u hu => by
    have h1 := hasDerivAt_rpow_const (p := j) (Or.inl hu.1.ne')
    have h2 := ((((hasDerivAt_id u).const_mul s).neg.exp).const_sub 1).div_const s
    refine (h1.mul h2).congr_deriv ?_
    have := hu.1.ne'
    have := s0.ne'
    rw [rpow_sub_one hu.1.ne']
    simp only [id, Pi.neg_apply]
    field_simp
    ring
  have c : ContinuousOn (fun u => u ^ j * ((1 - exp (-(s * u))) / s)) (Icc (0:ℝ) 1) :=
    ((continuous_rpow_const j0.le).mul (by fun_prop)).continuousOn
  have i1 := Gu_int j0.le z
  rw [← hs] at i1
  have i2 : IntegrableOn (fun u => u ^ j * ((1 - exp (-(s * u))) / (s * u))) (Ioc (0:ℝ) 1) := by
    refine (integrable_const (1:ℝ)).mono' (Measurable.aestronglyMeasurable (by fun_prop)) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
    have su := mul_pos s0 hu.1
    have a : 0 ≤ 1 - exp (-(s * u)) := sub_nonneg.2 (exp_le_one_iff.2 (neg_nonpos.2 su.le))
    rw [norm_of_nonneg (mul_nonneg (rpow_nonneg hu.1.le _) (div_nonneg a su.le))]
    refine mul_le_one₀ (rpow_le_one hu.1.le hu.2 j0.le) (div_nonneg a su.le) ((div_le_one su).2 ?_)
    linarith [add_one_le_exp (-(s * u))]
  have i : IntervalIntegrable (fun u => u ^ j * exp (-(s * u)) + j * (u ^ j * ((1 - exp (-(s * u))) / (s * u)))) volume 0 1 :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).2 (i1.add (i2.const_mul j))
  have F := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le zero_le_one c d i
  rw [intervalIntegral.integral_of_le zero_le_one, integral_add i1 (i2.const_mul j), integral_const_mul] at F
  rw [L]; unfold Gu; rw [← hs, F, zero_rpow j0.ne', one_rpow, mul_one]
  unfold Fr; rw [← hs, exp_neg z, ← hs]; ring

lemma Jf_int {v : ℝ} (v0 : 0 < v) : Jf v = v ^ 2 * ∫ u in Ioc (0:ℝ) 1, u * exp (-(v * u)) := by
  have d : ∀ u ∈ uIcc (0:ℝ) 1, HasDerivAt (fun u => -((1 + v * u) * exp (-(v * u))) / v ^ 2) (u * exp (-(v * u))) u := fun u _ => by
    have h := ((((hasDerivAt_id u).const_mul v).const_add 1).mul (((hasDerivAt_id u).const_mul v).neg.exp)).neg.div_const (v ^ 2)
    refine h.congr_deriv ?_
    have := v0.ne'
    simp only [id, Pi.neg_apply]; field_simp; ring
  rw [← intervalIntegral.integral_of_le zero_le_one,
    intervalIntegral.integral_eq_sub_of_hasDerivAt d (Continuous.intervalIntegrable (by fun_prop) _ _)]
  have := v0.ne'
  simp only [Jf, mul_one, mul_zero, neg_zero, exp_zero, add_zero]
  field_simp
  ring

/-- `∫ (1-e^{-y})^{-j} e^{(1-j)y} e^{-c e^y} dy` -/
lemma sub1_gamma {j c : ℝ} (j1 : j < 1) (c0 : 0 < c) :
    IntegrableOn (fun y => (g0 j y + 1) * exp ((1 - j) * y) * exp (-(c * exp y))) (Ioi 0) ∧
    ∫ y in Ioi 0, (g0 j y + 1) * exp ((1 - j) * y) * exp (-(c * exp y)) = exp (-c) * (c ^ (j - 1) * Gamma (1 - j)) := by
  set f : ℝ → ℝ := fun t => exp (-c) * (t ^ (-j) * exp (-(c * t))) with hf
  have e : ∀ y ∈ Ioi (0:ℝ), 1 * exp y * f (1 * (exp y - 1)) = (g0 j y + 1) * exp ((1 - j) * y) * exp (-(c * exp y)) := by
    intro y hy
    have a : 0 < 1 - exp (-y) := sub_pos.2 (exp_lt_one_iff.2 (neg_neg_of_pos hy))
    have b : exp y - 1 = exp y * (1 - exp (-y)) := by rw [exp_neg]; field_simp
    have k : (exp y - 1) ^ (-j) = exp (-j * y) * (1 - exp (-y)) ^ (-j) := by
      rw [b, mul_rpow (exp_pos _).le a.le, ← exp_mul, mul_comm y]
    have k2 : exp (-c) * exp (-(c * (exp y - 1))) = exp (-(c * exp y)) := by rw [← exp_add]; congr 1; ring
    have k3 : exp ((1 - j) * y) = exp y * exp (-j * y) := by rw [← exp_add]; congr 1; ring
    simp only [hf, one_mul, g0, sub_add_cancel]
    rw [k, k3, ← k2]; ring
  have G := integral_rpow_mul_exp_neg_mul_Ioi (sub_pos.2 j1) c0
  have i : IntegrableOn (fun t => t ^ (-j) * exp (-(c * t))) (Ioi 0) := by
    have := integrableOn_rpow_mul_exp_neg_mul_rpow (p := 1) (s := -j) (b := c) (by linarith) one_pos c0
    simpa only [rpow_one, neg_mul] using this
  have i' : IntegrableOn f (Ioi 0) := i.const_mul _
  obtain ⟨a, b⟩ := exp_sub1 one_pos f
  refine ⟨(a.1 i').congr_fun e measurableSet_Ioi, ?_⟩
  rw [← setIntegral_congr_fun measurableSet_Ioi e, ← b]
  simp only [hf]
  rw [integral_const_mul, show (-j) = (1 - j) - 1 by ring, G, one_div, inv_rpow c0.le, ← rpow_neg c0.le, neg_sub]

lemma G_U {j : ℝ} (j0 : 0 < j) (j1 : j < 1) (z : ℝ) :
    ∫ y in Ioi 0, (g0 j y + 1) * Uf (1 - j) (z + y) = Gamma (1 - j) * Gu j z := by
  set s := exp z with hs
  have s0 : 0 < s := exp_pos _
  set F : ℝ → ℝ → ℝ := fun u y => s ^ (1 - j) * u * ((g0 j y + 1) * exp ((1 - j) * y) * exp (-((s * u) * exp y))) with hF
  have e : ∀ y ∈ Ioi (0:ℝ), (g0 j y + 1) * Uf (1 - j) (z + y) = ∫ u in Ioc (0:ℝ) 1, F u y := by
    intro y _
    have v0 : 0 < s * exp y := mul_pos s0 (exp_pos _)
    unfold Uf
    rw [exp_add z y, ← hs, Jf_int v0]
    have k : exp ((1 - j - 2) * (z + y)) * (s * exp y) ^ 2 = s ^ (1 - j) * exp ((1 - j) * y) := by
      rw [hs, ← exp_mul, ← exp_add, ← exp_nat_mul, ← exp_add, ← exp_add]; congr 1; push_cast; ring
    rw [← mul_assoc (exp _), k, ← mul_assoc, ← integral_const_mul]
    refine integral_congr_ae (.of_forall fun u => ?_)
    simp only [hF]
    rw [show s * u * exp y = s * exp y * u by ring]; ring
  have Fnn : ∀ u ∈ Ioc (0:ℝ) 1, ∀ y ∈ Ioi (0:ℝ), 0 ≤ F u y := fun u hu y hy => by
    have : 0 ≤ g0 j y + 1 := by
      simp only [g0, sub_add_cancel]
      exact rpow_nonneg (sub_nonneg.2 (exp_le_one_iff.2 (neg_nonpos.2 (le_of_lt hy)))) _
    exact mul_nonneg (mul_nonneg (rpow_nonneg s0.le _) hu.1.le) (mul_nonneg (mul_nonneg this (exp_pos _).le) (exp_pos _).le)
  have inner : ∀ u ∈ Ioc (0:ℝ) 1, ∫ y in Ioi 0, F u y = Gamma (1 - j) * (u ^ j * exp (-(s * u))) := fun u hu => by
    simp only [hF]
    rw [integral_const_mul, (sub1_gamma j1 (mul_pos s0 hu.1)).2, mul_rpow s0.le hu.1.le]
    have a : s ^ (1 - j) * s ^ (j - 1) = 1 := by
      rw [← rpow_add s0, show 1 - j + (j - 1) = 0 by ring, rpow_zero]
    have b : u * u ^ (j - 1) = u ^ j := by
      rw [rpow_sub_one hu.1.ne']; have := hu.1.ne'; field_simp
    linear_combination (u * u ^ (j - 1) * exp (-(s * u)) * Gamma (1 - j)) * a + (exp (-(s * u)) * Gamma (1 - j)) * b
  have I : Integrable (Function.uncurry F) ((volume.restrict (Ioc (0:ℝ) 1)).prod (volume.restrict (Ioi 0))) := by
    have m : AEStronglyMeasurable (Function.uncurry F) ((volume.restrict (Ioc (0:ℝ) 1)).prod (volume.restrict (Ioi 0))) := by
      refine Measurable.aestronglyMeasurable ?_
      have := g0_meas j
      unfold Function.uncurry; fun_prop
    rw [integrable_prod_iff m]
    constructor
    · filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
      simp only [Function.uncurry, hF]
      exact (sub1_gamma j1 (mul_pos s0 hu.1)).1.const_mul _
    · refine ((Gu_int j0.le z).const_mul (Gamma (1 - j))).congr ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
      rw [← hs, ← inner u hu]
      exact setIntegral_congr_fun measurableSet_Ioi fun y hy => (norm_of_nonneg (Fnn u hu y hy)).symm
  rw [setIntegral_congr_fun measurableSet_Ioi e, ← integral_integral_swap I,
    setIntegral_congr_fun measurableSet_Ioc inner, integral_const_mul]
  rfl

lemma kernel_id {j : ℝ} (j0 : 0 < j) (j1 : j < 1) (z : ℝ) :
    Summable (fun k : ℕ => hc j (k + 1) * Rf (k + 1) (Uf (1 - j)) z) ∧ Gamma (2 - j) * Fr z = Cv j (Uf (1 - j)) z := by
  set U := Uf (1 - j) with hU
  have g : Gd (1 - j) (1 + j) 1 U := by
    rw [hU, show (1:ℝ) + j = 2 - (1 - j) by ring]; exact Uf_gd
  have m0 : 0 < 1 - j := by linarith
  have n0 : 0 < 1 + j := by linarith
  have Unn : ∀ x, 0 ≤ U x := Uf_nn _
  have B : Bd (1 - j) (1 / 2) U := by
    refine ⟨g.c, 1, fun c c1 c2 x => ?_⟩
    rw [one_mul]
    rcases le_total x 0 with h | h
    · refine (g.l x).trans ?_
      rw [one_mul, exp_le_exp]; exact mul_le_mul_of_nonpos_right c2 h
    · refine (g.r x).trans ?_
      rw [one_mul, exp_le_exp, ← neg_mul]; exact mul_le_mul_of_nonneg_right (by linarith) h
  have F := factor_id (l := j) (a := 1 - j) (κ := 1 / 2) (by linarith) j1 m0 (by norm_num) (by norm_num) B (Gu j)
    (fun w => by
      have G := (Gamma_pos_of_pos m0).ne'
      rw [hU, G_U j0 j1 w]; field_simp) z
  have KcL : Kc 1 (Gu j) z = Lf 1 (Gu j) z := rfl
  rw [KcL, Gu_sum j0 z] at F
  have G2 := cst_mul j1
  have Ki : IntegrableOn (fun w => Kk j w * U (z + w)) (Ioi 0) :=
    (kernel_mass (by linarith) j1).1.mul_bdd (c := 1) (g.c.comp (continuous_const.add continuous_id)).aestronglyMeasurable
      (.of_forall fun w => g.bdd m0 n0 _)
  have hnn : ∀ k : ℕ, 0 ≤ hc j (k + 1) := fun k => (hc_sign (by linarith) j1 k).1 j0.le
  have S : HasSum (fun k : ℕ => hc j (k + 1) * Rf (k + 1) U z) (∫ w in Ioi 0, Gamma (2 - j) * (Kk j w * U (z + w))) := by
    have P : ∀ w ∈ Ioi (0:ℝ), HasSum (fun k : ℕ => hc j (k + 1) * (exp (-(((k:ℝ) + 1) * w)) * U (z + w)))
        (Gamma (2 - j) * (Kk j w * U (z + w))) := fun w hw => by
      have := (kernel_series j1 hw).mul_right (U (z + w))
      simpa only [mul_assoc] using this
    have h := hasSum_integral_of_dominated_convergence (μ := volume.restrict (Ioi (0:ℝ)))
      (F := fun (k : ℕ) w => hc j (k + 1) * (exp (-(((k:ℝ) + 1) * w)) * U (z + w)))
      (f := fun w => Gamma (2 - j) * (Kk j w * U (z + w)))
      (fun (k : ℕ) w => hc j (k + 1) * (exp (-(((k:ℝ) + 1) * w)) * U (z + w)))
      (fun k => by
        have := g.c
        exact Continuous.aestronglyMeasurable (by fun_prop))
      (fun k => .of_forall fun w => by
        rw [norm_of_nonneg (mul_nonneg (hnn k) (mul_nonneg (exp_pos _).le (Unn _)))])
      (ae_restrict_of_forall_mem measurableSet_Ioi fun w hw => (P w hw).summable)
      ((Ki.const_mul (Gamma (2 - j))).congr (ae_restrict_of_forall_mem measurableSet_Ioi fun w hw => (P w hw).tsum_eq.symm))
      (ae_restrict_of_forall_mem measurableSet_Ioi fun w hw => P w hw)
    simpa only [integral_const_mul, Rf] using h
  refine ⟨S.summable, ?_⟩
  unfold Cv
  rw [S.tsum_eq, integral_const_mul, F]
  have e1 : Kc 1 U z = Lf 1 U z := rfl
  have e2 : ∫ y in Ioi z, U y = Rf 0 U z := by
    unfold Rf; simp only [zero_mul, neg_zero, exp_zero, one_mul]; exact (int_shift U z).symm
  rw [e1, e2]
  linear_combination (Lf 1 U z) * G2.1 + (Rf 0 U z) * G2.2

/-! ### Fubini for the scaled transforms -/
def Sm (g U : ℝ → ℝ) (t : ℝ) : ℝ := ∫ x in Ioi 0, g x * U (t + log x)

lemma Sm_fub {g U w : ℝ → ℝ} {σ : ℝ} (mg : Measurable g) (ig : IntegrableOn g (Ioi 0)) (cU : Continuous U) (iU : Integrable U)
    (U0 : ∀ z, 0 ≤ U z) (mw : Measurable w) (w1 : ∀ y, 0 < y → |w y| ≤ 1) (hσ : σ = 1 ∨ σ = -1) (t : ℝ) :
    Integrable (Function.uncurry fun x y => g x * (w y * U (t + σ * y + log x)))
      ((volume.restrict (Ioi 0)).prod (volume.restrict (Ioi 0))) := by
  have m : AEStronglyMeasurable (Function.uncurry fun x y => g x * (w y * U (t + σ * y + log x)))
      ((volume.restrict (Ioi 0)).prod (volume.restrict (Ioi 0))) := by
    refine Measurable.aestronglyMeasurable ?_
    have := cU.measurable
    unfold Function.uncurry; fun_prop
  have sh : ∀ c : ℝ, Integrable (fun y => U (t + σ * y + c)) ∧ ∫ y, U (t + σ * y + c) = ∫ z, U z := fun c => by
    rcases hσ with h | h <;> subst h
    · have e : (fun y => U (t + 1 * y + c)) = fun y => U (y + (t + c)) := by funext y; congr 1; ring
      rw [e]; exact ⟨iU.comp_add_right _, integral_add_right_eq_self U _⟩
    · have e : (fun y => U (t + -1 * y + c)) = fun y => U ((t + c) - y) := by funext y; congr 1; ring
      rw [e]; exact ⟨iU.comp_sub_left _, integral_sub_left_eq_self U _ _⟩
  have key : ∀ x y : ℝ, 0 < y → ‖g x * (w y * U (t + σ * y + log x))‖ ≤ |g x| * U (t + σ * y + log x) := fun x y hy => by
    rw [norm_mul, norm_mul, norm_of_nonneg (U0 _), Real.norm_eq_abs, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_left (U0 _) (w1 y hy)) (abs_nonneg _)
  have one : ∀ x, IntegrableOn (fun y => g x * (w y * U (t + σ * y + log x))) (Ioi 0) := fun x => by
    refine (((sh (log x)).1.integrableOn (s := Ioi 0)).const_mul |g x|).mono' (Measurable.aestronglyMeasurable ?_)
      (ae_restrict_of_forall_mem measurableSet_Ioi fun y hy => key x y hy)
    have := cU.measurable
    fun_prop
  rw [integrable_prod_iff m]
  refine ⟨.of_forall fun x => one x, (ig.abs.mul_const (∫ z, U z)).mono' m.norm.integral_prod_right' (.of_forall fun x => ?_)⟩
  rw [norm_of_nonneg (integral_nonneg fun _ => norm_nonneg _)]
  simp only [Function.uncurry]
  refine (integral_mono_ae (one x).norm (((sh (log x)).1.integrableOn (s := Ioi 0)).const_mul |g x|)
    (ae_restrict_of_forall_mem measurableSet_Ioi fun y hy => key x y hy)).trans ?_
  rw [integral_const_mul, ← (sh (log x)).2]
  exact mul_le_mul_of_nonneg_left (setIntegral_le_integral (sh _).1 (.of_forall fun _ => U0 _)) (abs_nonneg _)

lemma Sm_swap {g U w : ℝ → ℝ} {σ : ℝ} (mg : Measurable g) (ig : IntegrableOn g (Ioi 0)) (cU : Continuous U) (iU : Integrable U)
    (U0 : ∀ z, 0 ≤ U z) (mw : Measurable w) (w1 : ∀ y, 0 < y → |w y| ≤ 1) (hσ : σ = 1 ∨ σ = -1) (t : ℝ) :
    ∫ y in Ioi 0, w y * Sm g U (t + σ * y) = ∫ x in Ioi 0, g x * ∫ y in Ioi 0, w y * U (t + log x + σ * y) := by
  have I := Sm_fub mg ig cU iU U0 mw w1 hσ t
  have e : ∀ x y : ℝ, w y * U (t + log x + σ * y) = w y * U (t + σ * y + log x) := fun x y => by
    rw [add_right_comm]
  simp only [Sm, e, ← integral_const_mul]
  rw [integral_integral_swap I]
  exact integral_congr_ae (.of_forall fun y => integral_congr_ae (.of_forall fun x => by ring))

lemma Rf_Sm {g U : ℝ → ℝ} {r : ℝ} (r0 : 0 ≤ r) (mg : Measurable g) (ig : IntegrableOn g (Ioi 0)) (cU : Continuous U) (iU : Integrable U)
    (U0 : ∀ z, 0 ≤ U z) (t : ℝ) : Rf r (Sm g U) t = ∫ x in Ioi 0, g x * Rf r U (t + log x) := by
  have h := Sm_swap mg ig cU iU U0 (w := fun y => exp (-(r * y))) (by fun_prop)
    (fun y hy => by rw [abs_of_pos (exp_pos _), exp_le_one_iff, neg_nonpos]; exact mul_nonneg r0 hy.le) (Or.inl rfl) t
  simpa only [Rf, one_mul] using h
lemma Lf_Sm {g U : ℝ → ℝ} {r : ℝ} (r0 : 0 ≤ r) (mg : Measurable g) (ig : IntegrableOn g (Ioi 0)) (cU : Continuous U) (iU : Integrable U)
    (U0 : ∀ z, 0 ≤ U z) (t : ℝ) : Lf r (Sm g U) t = ∫ x in Ioi 0, g x * Lf r U (t + log x) := by
  have h := Sm_swap mg ig cU iU U0 (w := fun y => exp (-(r * y))) (by fun_prop)
    (fun y hy => by rw [abs_of_pos (exp_pos _), exp_le_one_iff, neg_nonpos]; exact mul_nonneg r0 hy.le) (Or.inr rfl) t
  simpa only [Lf, neg_one_mul, ← sub_eq_add_neg] using h

lemma Sm_int {g U : ℝ → ℝ} {C : ℝ} (ig : IntegrableOn g (Ioi 0)) (cU : Continuous U)
    (b : ∀ z, |U z| ≤ C) (t : ℝ) : IntegrableOn (fun x => g x * U (t + log x)) (Ioi 0) :=
  ig.mul_bdd (c := C) (cU.measurable.comp (by fun_prop)).aestronglyMeasurable (.of_forall fun _ => b _)

lemma Tx_Sm (e : ℝ) (ξ : ℝ → ℝ) : Tx e ξ = Sm (fun x => x ^ (2 - e) * ξ x) (Uf e) := by
  funext t
  unfold Tx Sm
  rw [← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioi fun x (hx : 0 < x) => ?_
  have a : exp (t + log x) = exp t * x := by rw [exp_add, exp_log hx]
  have b : x ^ (2 - e) * exp ((e - 2) * (t + log x)) = exp ((e - 2) * t) := by
    rw [rpow_def_of_pos hx, ← exp_add]; congr 1; ring
  simp only [Uf, a, Jf]
  rw [← b]; ring

lemma Ex_Sm (j : ℝ) (ξ : ℝ → ℝ) (t : ℝ) : Ex 0 j ξ t = Sm (fun x => x ^ (1 + j) * ξ x) Fr t := by
  unfold Ex Sm
  rw [zero_mul, exp_zero, one_mul]
  refine setIntegral_congr_fun measurableSet_Ioi fun x (hx : 0 < x) => ?_
  have a : exp (t + log x) = exp t * x := by rw [exp_add, exp_log hx]
  have b : x ^ (1 + j) = x ^ j * x := by rw [add_comm, rpow_add_one hx.ne']
  have c : exp (-(t + log x)) = (exp t)⁻¹ * x⁻¹ := by rw [exp_neg, a, mul_inv]
  simp only [Fr, a, c, b]
  have := hx.ne'
  field_simp

theorem recovery {j : ℝ} (h0 : 0 < j) (h1 : j < 1) {ξ : ℝ → ℝ} (m : Measurable ξ)
    (i : IntegrableOn (fun x => x ^ (1 + j) * ξ x) (Ioi 0)) (t : ℝ) :
    Summable (fun k : ℕ => hc j (k + 1) * Rf (k + 1) (Tx (1 - j) ξ) t) ∧
    Real.Gamma (2 - j) * Ex 0 j ξ t = j * Lf 1 (Tx (1 - j) ξ) t + (1 - j ^ 2) * Rf 0 (Tx (1 - j) ξ) t
      + ∑' k : ℕ, hc j (k + 1) * Rf (k + 1) (Tx (1 - j) ξ) t := by
  set g : ℝ → ℝ := fun x => x ^ (1 + j) * ξ x with hg
  have T : Tx (1 - j) ξ = Sm g (Uf (1 - j)) := by
    rw [Tx_Sm, hg, show (2:ℝ) - (1 - j) = 1 + j by ring]
  set U := Uf (1 - j) with hU
  have mg : Measurable g := by rw [hg]; fun_prop
  have gd : Gd (1 - j) (1 + j) 1 U := by
    rw [hU, show (1:ℝ) + j = 2 - (1 - j) by ring]; exact Uf_gd
  have m0 : 0 < 1 - j := by linarith
  have n0 : 0 < 1 + j := by linarith
  have Unn : ∀ x, 0 ≤ U x := Uf_nn _
  have iU := gd.int m0 n0
  have cU := gd.c
  have G0 : 0 < Gamma (2 - j) := Gamma_pos_of_pos (by linarith)
  have j2 : 0 ≤ 1 - j ^ 2 := by nlinarith
  have hnn : ∀ k : ℕ, 0 ≤ hc j (k + 1) := fun k => (hc_sign (by linarith) h1 k).1 h0.le
  have Lnn : ∀ z, 0 ≤ Lf 1 U z := fun z => integral_nonneg fun y => mul_nonneg (exp_pos _).le (Unn _)
  have Rnn : ∀ r z, 0 ≤ Rf r U z := fun r z => integral_nonneg fun y => mul_nonneg (exp_pos _).le (Unn _)
  set S : ℝ → ℝ := fun z => ∑' k : ℕ, hc j (k + 1) * Rf (k + 1) U z with hS
  have Snn : ∀ z, 0 ≤ S z := fun z => tsum_nonneg fun k => mul_nonneg (hnn k) (Rnn _ _)
  have K : ∀ z, Gamma (2 - j) * Fr z = j * Lf 1 U z + (1 - j ^ 2) * Rf 0 U z + S z := fun z => (kernel_id h0 h1 z).2
  have le : ∀ z, j * Lf 1 U z ≤ Gamma (2 - j) ∧ (1 - j ^ 2) * Rf 0 U z ≤ Gamma (2 - j) ∧ S z ≤ Gamma (2 - j) := fun z => by
    have a := (K z).symm.le.trans (mul_le_of_le_one_right G0.le (Fr_le z))
    have b := mul_nonneg h0.le (Lnn z)
    have c := mul_nonneg j2 (Rnn 0 z)
    have d := Snn z
    exact ⟨by linarith, by linarith, by linarith⟩
  have j21 : 0 < 1 - j ^ 2 := by nlinarith
  have bL : ∀ z, |Lf 1 U z| ≤ Gamma (2 - j) / j := fun z => by
    rw [abs_of_nonneg (Lnn z), le_div_iff₀' h0]; exact (le z).1
  have bR : ∀ z, |Rf 0 U z| ≤ Gamma (2 - j) / (1 - j ^ 2) := fun z => by
    rw [abs_of_nonneg (Rnn _ z), le_div_iff₀' j21]; exact (le z).2.1
  have mR : ∀ r : ℝ, Measurable (Rf r U) := fun r => by
    refine (StronglyMeasurable.integral_prod_right' (ν := volume.restrict (Ioi (0:ℝ)))
      (f := fun p : ℝ × ℝ => exp (-(r * p.2)) * U (p.1 + p.2)) ?_).measurable
    exact Continuous.stronglyMeasurable (by fun_prop)
  have mL : ∀ r : ℝ, Measurable (Lf r U) := fun r => by
    refine (StronglyMeasurable.integral_prod_right' (ν := volume.restrict (Ioi (0:ℝ)))
      (f := fun p : ℝ × ℝ => exp (-(r * p.2)) * U (p.1 - p.2)) ?_).measurable
    exact Continuous.stronglyMeasurable (by fun_prop)
  have P : ∀ (k : ℕ) x, ‖g x * (hc j (k + 1) * Rf (k + 1) U (t + log x))‖ = |g x| * (hc j (k + 1) * Rf (k + 1) U (t + log x)) := fun k x => by
    rw [norm_mul, norm_of_nonneg (mul_nonneg (hnn k) (Rnn _ _)), Real.norm_eq_abs]
  have sm : ∀ k : ℕ, AEStronglyMeasurable (fun x => g x * (hc j (k + 1) * Rf (k + 1) U (t + log x))) (volume.restrict (Ioi 0)) := fun k => by
    have := mR (k + 1)
    exact Measurable.aestronglyMeasurable (by fun_prop)
  have bS : ∀ x, ‖|g x| * S (t + log x)‖ ≤ |g x| * Gamma (2 - j) := fun x => by
    rw [norm_of_nonneg (mul_nonneg (abs_nonneg _) (Snn _))]
    exact mul_le_mul_of_nonneg_left (le _).2.2 (abs_nonneg _)
  have sumk : ∀ x, Summable (fun k : ℕ => hc j (k + 1) * Rf (k + 1) U (t + log x)) := fun x => (kernel_id h0 h1 _).1
  have mS : AEStronglyMeasurable (fun x => |g x| * S (t + log x)) (volume.restrict (Ioi 0)) := by
    have : Measurable S := by
      refine measurable_of_tendsto_metrizable (f := fun n z => ∑ k ∈ Finset.range n, hc j (k + 1) * Rf (k + 1) U z)
        (fun n => Finset.measurable_sum _ fun k _ => (mR _).const_mul _)
        (tendsto_pi_nhds.2 fun z => (kernel_id h0 h1 z).1.hasSum.tendsto_sum_nat)
    exact Measurable.aestronglyMeasurable (by fun_prop)
  have iS : IntegrableOn (fun x => |g x| * S (t + log x)) (Ioi 0) :=
    (i.abs.mul_const (Gamma (2 - j))).mono' mS (.of_forall bS)
  have H : HasSum (fun k : ℕ => ∫ x in Ioi 0, g x * (hc j (k + 1) * Rf (k + 1) U (t + log x)))
      (∫ x in Ioi 0, g x * S (t + log x)) := by
    refine hasSum_integral_of_dominated_convergence
      (fun (k : ℕ) x => |g x| * (hc j (k + 1) * Rf (k + 1) U (t + log x))) sm
      (fun k => .of_forall fun x => (P k x).le) (.of_forall fun x => (sumk x).mul_left _)
      (iS.congr (.of_forall fun x => ?_)) (.of_forall fun x => (sumk x).hasSum.mul_left _)
    simp only [hS, tsum_mul_left]
  have E : ∀ k : ℕ, hc j (k + 1) * Rf (k + 1) (Tx (1 - j) ξ) t = ∫ x in Ioi 0, g x * (hc j (k + 1) * Rf (k + 1) U (t + log x)) := fun k => by
    rw [T, Rf_Sm (by positivity) mg i cU iU Unn, ← integral_const_mul]
    exact integral_congr_ae (.of_forall fun x => by ring)
  have H' := H.congr_fun E
  refine ⟨H'.summable, ?_⟩
  have iL : IntegrableOn (fun x => g x * Lf 1 U (t + log x)) (Ioi 0) :=
    i.mul_bdd ((mL 1).comp (by fun_prop)).aestronglyMeasurable (.of_forall fun x => bL _)
  have iR : IntegrableOn (fun x => g x * Rf 0 U (t + log x)) (Ioi 0) :=
    i.mul_bdd ((mR 0).comp (by fun_prop)).aestronglyMeasurable (.of_forall fun x => bR _)
  have iS' : IntegrableOn (fun x => g x * S (t + log x)) (Ioi 0) := by
    have : AEStronglyMeasurable (fun x => g x * S (t + log x)) (volume.restrict (Ioi 0)) := by
      have m2 : Measurable S := by
        refine measurable_of_tendsto_metrizable (f := fun n z => ∑ k ∈ Finset.range n, hc j (k + 1) * Rf (k + 1) U z)
          (fun n => Finset.measurable_sum _ fun k _ => (mR _).const_mul _)
          (tendsto_pi_nhds.2 fun z => (kernel_id h0 h1 z).1.hasSum.tendsto_sum_nat)
      exact Measurable.aestronglyMeasurable (by fun_prop)
    refine iS.mono' this (.of_forall fun x => ?_)
    rw [norm_mul, norm_of_nonneg (Snn _), Real.norm_eq_abs]
  rw [H'.tsum_eq, T, Lf_Sm zero_le_one mg i cU iU Unn, Rf_Sm le_rfl mg i cU iU Unn, Ex_Sm, ← hg]
  unfold Sm
  have a1 : Integrable (fun x => j * (g x * Lf 1 U (t + log x))) (volume.restrict (Ioi 0)) := iL.const_mul j
  have a2 : Integrable (fun x => (1 - j ^ 2) * (g x * Rf 0 U (t + log x))) (volume.restrict (Ioi 0)) := iR.const_mul _
  have a3 : Integrable (fun x => j * (g x * Lf 1 U (t + log x)) + (1 - j ^ 2) * (g x * Rf 0 U (t + log x)))
    (volume.restrict (Ioi 0)) := a1.add a2
  rw [← integral_const_mul, ← integral_const_mul j, ← integral_const_mul (1 - j ^ 2), ← integral_add a1 a2, ← integral_add a3 iS']
  refine integral_congr_ae (.of_forall fun x => ?_)
  simp only
  linear_combination (g x) * K (t + log x)

end
end Smol1
