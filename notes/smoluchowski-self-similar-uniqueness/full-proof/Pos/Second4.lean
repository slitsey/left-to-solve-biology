import Pos.Second1
/-! Transforms of densities under the envelope, the linearised product identity, and the recovery operator. -/
open MeasureTheory Set Filter Topology Real Bio.smoluchowski_self_similar_uniqueness
namespace Smol1.Sec
noncomputable section

/-- measurable densities under the envelope (almost everywhere) -/
def Small (a b : ℝ) (ξ : ℝ → ℝ) : Prop := Measurable ξ ∧
  ∃ C, 0 ≤ C ∧ ∀ᵐ x ∂volume.restrict (Ioi 0), |ξ x| ≤ C * x ^ (-1 - a - b) * (1 + x) ^ (-3 : ℝ)

lemma int_split {f : ℝ → ℝ} {C p q : ℝ} (mf : AEStronglyMeasurable f (volume.restrict (Ioi 0))) (hp : -1 < p)
    (hq : q < -1) (h : ∀ᵐ x ∂volume.restrict (Ioi 0), |f x| ≤ C * x ^ p ∧ |f x| ≤ C * x ^ q) :
    IntegrableOn f (Ioi 0) := by
  have e : Ioi (0:ℝ) = Ioc 0 1 ∪ Ioi 1 := (Ioc_union_Ioi_eq_Ioi zero_le_one).symm
  have s1 : Ioc (0:ℝ) 1 ⊆ Ioi 0 := Ioc_subset_Ioi_self
  have s2 : Ioi (1:ℝ) ⊆ Ioi 0 := Ioi_subset_Ioi zero_le_one
  rw [e]
  refine IntegrableOn.union ?_ ?_
  · have i : IntegrableOn (fun x : ℝ => x ^ p) (Ioc 0 1) :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).1 (intervalIntegral.intervalIntegrable_rpow' hp)
    exact Integrable.mono' (i.const_mul C) (mf.mono_measure (Measure.restrict_mono s1 le_rfl))
      ((ae_restrict_of_ae_restrict_of_subset s1 h).mono fun x hx => hx.1)
  · have i : IntegrableOn (fun x : ℝ => x ^ q) (Ioi 1) := integrableOn_Ioi_rpow_of_lt hq one_pos
    exact Integrable.mono' (i.const_mul C) (mf.mono_measure (Measure.restrict_mono s2 le_rfl))
      ((ae_restrict_of_ae_restrict_of_subset s2 h).mono fun x hx => hx.2)

lemma small_mom {a b p : ℝ} {ξ : ℝ → ℝ} (h : Small a b ξ) (p1 : a + b < p) (p2 : p < a + b + 3) :
    IntegrableOn (fun x => x ^ p * ξ x) (Ioi 0) := by
  obtain ⟨m, C, C0, hC⟩ := h
  refine int_split (C := C) (p := p - 1 - a - b) (q := p - 1 - a - b - 3)
    ((measurable_id.pow_const p).mul m).aestronglyMeasurable (by linarith) (by linarith) ?_
  filter_upwards [hC, ae_restrict_mem measurableSet_Ioi] with x hx (x0 : 0 < x)
  have key : |x ^ p * ξ x| ≤ C * x ^ (p - 1 - a - b) * (1 + x) ^ (-3 : ℝ) := by
    rw [abs_mul, abs_of_pos (rpow_pos_of_pos x0 _)]
    refine (mul_le_mul_of_nonneg_left hx (rpow_pos_of_pos x0 _).le).trans (le_of_eq ?_)
    rw [show p - 1 - a - b = p + (-1 - a - b) by ring, rpow_add x0]; ring
  have c0 : 0 ≤ C * x ^ (p - 1 - a - b) := mul_nonneg C0 (rpow_pos_of_pos x0 _).le
  refine ⟨key.trans (mul_le_of_le_one_right c0 (rpow_le_one_of_one_le_of_nonpos (by linarith) (by norm_num))),
    key.trans ?_⟩
  rw [show p - 1 - a - b - 3 = (p - 1 - a - b) + (-3) by ring, rpow_add x0, ← mul_assoc]
  exact mul_le_mul_of_nonneg_left (rpow_le_rpow_of_nonpos x0 (by linarith) (by norm_num)) c0

lemma ker_int {k : ℝ → ℝ} {M n e : ℝ} (mk : Measurable k) (k1 : ∀ u, 0 < u → |k u| ≤ M)
    (k2 : ∀ u, 0 < u → |k u| ≤ u ^ n) (h1 : -1 < n + e) (h2 : e < -1) :
    IntegrableOn (fun u => |k u| * u ^ e) (Ioi 0) := by
  refine int_split (C := max M 1) (p := n + e) (q := e)
    (mk.abs.mul (measurable_id.pow_const e)).aestronglyMeasurable h1 h2 ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with u (u0 : 0 < u)
  have ue := (rpow_pos_of_pos u0 e).le
  rw [abs_mul, abs_abs, abs_of_nonneg ue]
  refine ⟨?_, mul_le_mul_of_nonneg_right ((k1 u u0).trans (le_max_left _ _)) ue⟩
  rw [rpow_add u0]
  refine (mul_le_mul_of_nonneg_right (k2 u u0) ue).trans (le_mul_of_one_le_left ?_ (le_max_right _ _))
  exact mul_nonneg (rpow_pos_of_pos u0 _).le ue

/-- scaling: `∫ k(sx) x^r ξ = O(s^{a+b-r})` -/
lemma scale {a b r : ℝ} {ξ k : ℝ → ℝ} (h : Small a b ξ) (mk : Measurable k)
    (ik : IntegrableOn (fun u => |k u| * u ^ (r - 1 - a - b)) (Ioi 0)) :
    ∃ K, 0 ≤ K ∧ ∀ s, 0 < s → IntegrableOn (fun x => k (s * x) * (x ^ r * ξ x)) (Ioi 0) ∧
      |∫ x in Ioi 0, k (s * x) * (x ^ r * ξ x)| ≤ K * s ^ (a + b - r) := by
  obtain ⟨m, C, C0, hC⟩ := h
  set g : ℝ → ℝ := fun u => |k u| * u ^ (r - 1 - a - b) with hg
  have g0 : 0 ≤ ∫ u in Ioi 0, g u := setIntegral_nonneg measurableSet_Ioi fun u (u0 : 0 < u) =>
    mul_nonneg (abs_nonneg _) (rpow_pos_of_pos u0 _).le
  refine ⟨C * ∫ u in Ioi 0, g u, mul_nonneg C0 g0, fun s s0 => ?_⟩
  set e := r - 1 - a - b with he
  have gi : IntegrableOn (fun x => g (s * x)) (Ioi 0) :=
    (integrableOn_Ioi_comp_mul_left_iff g 0 s0).2 (by rwa [mul_zero])
  have gint : ∫ x in Ioi 0, g (s * x) = s⁻¹ * ∫ u in Ioi 0, g u := by
    have h := integral_comp_mul_left_Ioi g 0 s0
    rwa [mul_zero, smul_eq_mul] at h
  have le : ∀ᵐ x ∂volume.restrict (Ioi 0), ‖k (s * x) * (x ^ r * ξ x)‖ ≤ C * s ^ (-e) * g (s * x) := by
    filter_upwards [hC, ae_restrict_mem measurableSet_Ioi] with x hx (x0 : 0 < x)
    have xr := rpow_pos_of_pos x0 r
    have h3 : (1 + x) ^ (-3 : ℝ) ≤ 1 := rpow_le_one_of_one_le_of_nonpos (by linarith) (by norm_num)
    have h4 : |ξ x| ≤ C * x ^ (-1 - a - b) :=
      hx.trans (mul_le_of_le_one_right (mul_nonneg C0 (rpow_pos_of_pos x0 _).le) h3)
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos xr]
    refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h4 xr.le) (abs_nonneg _)).trans (le_of_eq ?_)
    have e1 : x ^ e = x ^ r * x ^ (-1 - a - b) := by rw [← rpow_add x0, he]; ring_nf
    have e2 : s ^ (-e) * s ^ e = 1 := by rw [← rpow_add s0, neg_add_cancel, rpow_zero]
    simp only [hg]
    rw [mul_rpow s0.le x0.le, e1]
    linear_combination (-(C * |k (s * x)| * (x ^ r * x ^ (-1 - a - b)))) * e2
  have ig := gi.const_mul (C * s ^ (-e))
  refine ⟨Integrable.mono' ig ((mk.comp (measurable_const_mul s)).mul
    ((measurable_id.pow_const r).mul m)).aestronglyMeasurable le, ?_⟩
  rw [← Real.norm_eq_abs]
  refine (norm_integral_le_of_norm_le ig le).trans (le_of_eq ?_)
  rw [integral_const_mul, gint]
  have e3 : s ^ (-e) * s⁻¹ = s ^ (a + b - r) := by
    rw [← rpow_neg_one, ← rpow_add s0, he]; ring_nf
  rw [← e3]; ring

/-! ## The transforms -/
def gk (u : ℝ) : ℝ := 1 - (1 + u) * exp (-u)
def Fx (ξ : ℝ → ℝ) (s : ℝ) : ℝ := ∫ x in Ioi 0, gk (s * x) * ξ x
def Dx (j : ℝ) (ξ : ℝ → ℝ) (s : ℝ) : ℝ := ∫ x in Ioi 0, (1 - exp (-(s * x))) * (x ^ j * ξ x)
def Ed (j : ℝ) (ξ : ℝ → ℝ) (s : ℝ) : ℝ := ∫ x in Ioi 0, x ^ (1 + j) * exp (-(s * x)) * ξ x

lemma gk_deriv (u : ℝ) : HasDerivAt gk (u * exp (-u)) u := by
  have e := (hasDerivAt_id u).neg.exp
  refine ((((hasDerivAt_id u).const_add 1).mul e).const_sub 1).congr_deriv ?_
  simp only [id, Pi.neg_apply]; ring

lemma gk_bounds {u : ℝ} (u0 : 0 ≤ u) : 0 ≤ gk u ∧ gk u ≤ 1 ∧ gk u ≤ u ^ 2 / 2 ∧ u ^ 2 / 2 - u ^ 3 / 3 ≤ gk u := by
  have m1 : MonotoneOn gk (Ici 0) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici 0)
      (fun x _ => (gk_deriv x).continuousAt.continuousWithinAt) (fun x _ => (gk_deriv x).hasDerivWithinAt) fun x hx => ?_
    rw [interior_Ici] at hx
    exact mul_nonneg (mem_Ioi.1 hx).le (exp_pos _).le
  have d2 : ∀ x : ℝ, HasDerivAt (fun x => x ^ 2 / 2 - gk x) (x * (1 - exp (-x))) x := fun x =>
    (((hasDerivAt_pow 2 x).div_const 2).sub (gk_deriv x)).congr_deriv (by push_cast; ring)
  have d3 : ∀ x : ℝ, HasDerivAt (fun x => gk x - x ^ 2 / 2 + x ^ 3 / 3) (x * (exp (-x) - (-x + 1))) x := fun x =>
    (((gk_deriv x).sub ((hasDerivAt_pow 2 x).div_const 2)).add ((hasDerivAt_pow 3 x).div_const 3)).congr_deriv
      (by push_cast; ring)
  have m2 : MonotoneOn (fun x => x ^ 2 / 2 - gk x) (Ici 0) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici 0)
      (fun x _ => (d2 x).continuousAt.continuousWithinAt) (fun x _ => (d2 x).hasDerivWithinAt) fun x hx => ?_
    rw [interior_Ici] at hx
    have h : exp (-x) ≤ 1 := exp_le_one_iff.2 (by linarith [mem_Ioi.1 hx])
    exact mul_nonneg (mem_Ioi.1 hx).le (by linarith)
  have m3 : MonotoneOn (fun x => gk x - x ^ 2 / 2 + x ^ 3 / 3) (Ici 0) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici 0)
      (fun x _ => (d3 x).continuousAt.continuousWithinAt) (fun x _ => (d3 x).hasDerivWithinAt) fun x hx => ?_
    rw [interior_Ici] at hx
    exact mul_nonneg (mem_Ioi.1 hx).le (by linarith [add_one_le_exp (-x)])
  have z : gk 0 = 0 := by simp [gk]
  have h1 := m1 self_mem_Ici u0 u0
  have h2 := m2 self_mem_Ici u0 u0
  have h3 := m3 self_mem_Ici u0 u0
  simp only [z] at h1 h2 h3
  refine ⟨h1, ?_, by linarith, by linarith⟩
  unfold gk
  have : 0 ≤ (1 + u) * exp (-u) := mul_nonneg (by linarith) (exp_pos _).le
  linarith

lemma k0_b {u : ℝ} (u0 : 0 < u) : |1 - exp (-u)| ≤ 1 ∧ |1 - exp (-u)| ≤ u := by
  have h : exp (-u) ≤ 1 := exp_le_one_iff.2 (by linarith)
  rw [abs_of_nonneg (by linarith)]
  exact ⟨by linarith [exp_pos (-u)], by linarith [add_one_le_exp (-u)]⟩

/-- `F = O(s^{a+b})` -/
lemma Fx_bd {a b : ℝ} {ξ : ℝ → ℝ} (h : Small a b ξ) (l0 : 0 < a + b) (l1 : a + b < 1) :
    ∃ K, 0 ≤ K ∧ ∀ s, 0 < s → IntegrableOn (fun x => gk (s * x) * ξ x) (Ioi 0) ∧ |Fx ξ s| ≤ K * s ^ (a + b) := by
  have mg : Measurable gk := by unfold gk; fun_prop
  have ik : IntegrableOn (fun u => |gk u| * u ^ (0 - 1 - a - b)) (Ioi 0) := by
    refine ker_int (M := 1) (n := 2) mg (fun u u0 => ?_) (fun u u0 => ?_) (by linarith) (by linarith)
    · rw [abs_of_nonneg (gk_bounds u0.le).1]; exact (gk_bounds u0.le).2.1
    · rw [abs_of_nonneg (gk_bounds u0.le).1, rpow_two]
      exact (gk_bounds u0.le).2.2.1.trans (by linarith [sq_nonneg u])
  obtain ⟨K, K0, hK⟩ := scale h mg ik
  refine ⟨K, K0, fun s s0 => ?_⟩
  simpa only [rpow_zero, one_mul, sub_zero, Fx] using hK s s0

lemma Dx_bd {a b j : ℝ} {ξ : ℝ → ℝ} (h : Small a b ξ) (j1 : j < a + b) (j2 : a + b < j + 1) :
    ∃ K, 0 ≤ K ∧ ∀ s, 0 < s → IntegrableOn (fun x => (1 - exp (-(s * x))) * (x ^ j * ξ x)) (Ioi 0) ∧
      |Dx j ξ s| ≤ K * s ^ (a + b - j) := by
  have mg : Measurable fun u : ℝ => 1 - exp (-u) := by fun_prop
  have ik : IntegrableOn (fun u => |1 - exp (-u)| * u ^ (j - 1 - a - b)) (Ioi 0) :=
    ker_int (M := 1) (n := 1) mg (fun u u0 => (k0_b u0).1) (fun u u0 => by rw [rpow_one]; exact (k0_b u0).2)
      (by linarith) (by linarith)
  exact scale h mg ik

/-- `D` for any order, from the first absolute moment -/
lemma Dx_int {a b j s : ℝ} {ξ : ℝ → ℝ} (h : Small a b ξ) (l1 : a + b < 1) (l0 : 0 < a + b) (j0 : 0 ≤ j) (j1 : j < 1) (s0 : 0 < s) :
    IntegrableOn (fun x => (1 - exp (-(s * x))) * (x ^ j * ξ x)) (Ioi 0) ∧
    |Dx j ξ s| ≤ s * ∫ x in Ioi 0, x ^ (1 + j) * |ξ x| := by
  have i := small_mom h (p := 1 + j) (by linarith) (by linarith)
  have ia : IntegrableOn (fun x => x ^ (1 + j) * |ξ x|) (Ioi 0) := by
    refine i.norm.congr ((ae_restrict_mem measurableSet_Ioi).mono fun x (x0 : 0 < x) => ?_)
    simp only [norm_mul, Real.norm_of_nonneg (rpow_pos_of_pos x0 _).le, Real.norm_eq_abs]
  have le : ∀ᵐ x ∂volume.restrict (Ioi 0),
      ‖(1 - exp (-(s * x))) * (x ^ j * ξ x)‖ ≤ s * (x ^ (1 + j) * |ξ x|) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x (x0 : 0 < x)
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (rpow_pos_of_pos x0 j), rpow_add x0, rpow_one]
    refine (mul_le_mul_of_nonneg_right (k0_b (mul_pos s0 x0)).2
      (mul_nonneg (rpow_pos_of_pos x0 j).le (abs_nonneg _))).trans (le_of_eq (by ring))
  have mf : AEStronglyMeasurable (fun x => (1 - exp (-(s * x))) * (x ^ j * ξ x)) (volume.restrict (Ioi 0)) :=
    ((show Measurable fun x : ℝ => 1 - exp (-(s * x)) by fun_prop).mul
      ((measurable_id.pow_const j).mul h.1)).aestronglyMeasurable
  refine ⟨Integrable.mono' (ia.const_mul s) mf le, ?_⟩
  unfold Dx
  rw [← Real.norm_eq_abs, ← integral_const_mul]
  exact norm_integral_le_of_norm_le (ia.const_mul s) le

lemma Dx_deriv {a b j s : ℝ} {ξ : ℝ → ℝ} (h : Small a b ξ) (l1 : a + b < 1) (j0 : 0 ≤ j) (j1 : j < 1)
    (l0 : 0 < a + b) (s0 : 0 < s) : HasDerivAt (Dx j ξ) (Ed j ξ s) s := by
  have i := small_mom h (p := 1 + j) (by linarith) (by linarith)
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume.restrict (Ioi 0))
    (bound := fun x => ‖x ^ (1 + j) * ξ x‖)
    (F := fun t x => (1 - exp (-(t * x))) * (x ^ j * ξ x))
    (F' := fun t x => x ^ (1 + j) * exp (-(t * x)) * ξ x) (Ioi_mem_nhds s0)
    (.of_forall fun t => ((show Measurable fun x : ℝ => 1 - exp (-(t * x)) by fun_prop).mul
      ((measurable_id.pow_const j).mul h.1)).aestronglyMeasurable)
    (Dx_int h l1 l0 j0 j1 s0).1
    (((measurable_id.pow_const (1 + j)).mul (show Measurable fun x : ℝ => exp (-(s * x)) by fun_prop)).mul
      h.1).aestronglyMeasurable
    ((ae_restrict_mem measurableSet_Ioi).mono fun x (x0 : 0 < x) t (t0 : 0 < t) => ?_) i.norm
    ((ae_restrict_mem measurableSet_Ioi).mono fun x (x0 : 0 < x) t _ => ?_)).2
  · have e : exp (-(t * x)) ≤ 1 := exp_le_one_iff.2 (by nlinarith [mul_pos t0 x0])
    rw [norm_mul, norm_mul, norm_mul, Real.norm_of_nonneg (exp_pos _).le]
    exact mul_le_mul_of_nonneg_right (mul_le_of_le_one_right (norm_nonneg _) e) (norm_nonneg _)
  · have d := ((((hasDerivAt_id t).mul_const x).neg.exp).const_sub 1).mul_const (x ^ j * ξ x)
    refine d.congr_deriv ?_
    rw [rpow_add x0, rpow_one]; simp only [id, Pi.neg_apply]; ring

lemma Fx_deriv {a b s : ℝ} {ξ : ℝ → ℝ} (h : Small a b ξ) (l0 : 0 < a + b) (l1 : a + b < 1) (s0 : 0 < s) :
    HasDerivAt (Fx ξ) (s * ∫ x in Ioi 0, x ^ 2 * exp (-(s * x)) * ξ x) s := by
  have i := small_mom h (p := 2) (by linarith) (by linarith)
  obtain ⟨K, _, hK⟩ := Fx_bd h l0 l1
  have mg : Measurable gk := by unfold gk; fun_prop
  have d := (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume.restrict (Ioi 0))
    (bound := fun x => (2 * s) * ‖x ^ (2:ℝ) * ξ x‖)
    (F := fun t x => gk (t * x) * ξ x)
    (F' := fun t x => t * (x ^ 2 * exp (-(t * x)) * ξ x)) (Ioo_mem_nhds (half_lt_self s0) (by linarith : s < 2 * s))
    (.of_forall fun t => ((mg.comp (measurable_const_mul t)).mul h.1).aestronglyMeasurable)
    (hK s s0).1
    (((((measurable_id.pow_const 2)).mul (show Measurable fun x : ℝ => exp (-(s * x)) by fun_prop)).mul
      h.1).const_mul s).aestronglyMeasurable
    ((ae_restrict_mem measurableSet_Ioi).mono fun x (x0 : 0 < x) t ht => ?_) (i.norm.const_mul (2 * s))
    ((ae_restrict_mem measurableSet_Ioi).mono fun x (x0 : 0 < x) t _ => ?_)).2
  · rwa [integral_const_mul] at d
  · have t0 : 0 < t := (half_pos s0).trans ht.1
    have e : exp (-(t * x)) ≤ 1 := exp_le_one_iff.2 (by nlinarith [mul_pos t0 x0])
    rw [norm_mul, norm_mul, norm_mul, norm_mul, Real.norm_of_nonneg (exp_pos _).le, Real.norm_of_nonneg t0.le,
      rpow_two]
    exact mul_le_mul ht.2.le (mul_le_mul_of_nonneg_right (mul_le_of_le_one_right (norm_nonneg _) e)
      (norm_nonneg _)) (by positivity) (by linarith)
  · have d := ((gk_deriv (t * x)).comp t ((hasDerivAt_id t).mul_const x)).mul_const (ξ x)
    refine d.congr_deriv ?_
    ring

lemma Dx_lim {a b j : ℝ} {ξ : ℝ → ℝ} (h : Small a b ξ) (l1 : a + b < 1) (l0 : 0 < a + b) (j0 : 0 ≤ j) (j1 : j < 1) :
    Tendsto (fun s => Dx j ξ s / s) (𝓝[>] 0) (𝓝 (∫ x in Ioi 0, x ^ (1 + j) * ξ x)) ∧
    Tendsto (Dx j ξ) (𝓝[>] 0) (𝓝 0) := by
  have i := small_mom h (p := 1 + j) (by linarith) (by linarith)
  have t1 : Tendsto (fun s => Dx j ξ s / s) (𝓝[>] 0) (𝓝 (∫ x in Ioi 0, x ^ (1 + j) * ξ x)) := by
    have key : Tendsto (fun s => ∫ x in Ioi 0, (1 - exp (-(s * x))) / s * (x ^ j * ξ x)) (𝓝[>] 0)
        (𝓝 (∫ x in Ioi 0, x ^ (1 + j) * ξ x)) := by
      refine tendsto_integral_filter_of_dominated_convergence (fun x => ‖x ^ (1 + j) * ξ x‖)
        (.of_forall fun s => ((show Measurable fun x : ℝ => (1 - exp (-(s * x))) / s by fun_prop).mul
          ((measurable_id.pow_const j).mul h.1)).aestronglyMeasurable) ?_ i.norm ?_
      · filter_upwards [self_mem_nhdsWithin] with s (s0 : 0 < s)
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with x (x0 : 0 < x)
        have k := (k0_b (mul_pos s0 x0)).2
        rw [norm_mul, norm_mul, norm_mul, Real.norm_eq_abs, abs_div, abs_of_pos s0, rpow_add x0, rpow_one,
          norm_mul, Real.norm_of_nonneg x0.le, mul_assoc x]
        exact mul_le_mul_of_nonneg_right ((div_le_iff₀ s0).2 (by rwa [mul_comm x]))
          (mul_nonneg (norm_nonneg _) (norm_nonneg _))
      · filter_upwards [ae_restrict_mem measurableSet_Ioi] with x (x0 : 0 < x)
        have d : HasDerivAt (fun s => 1 - exp (-(s * x))) x 0 := by
          refine ((((hasDerivAt_id (0:ℝ)).mul_const x).neg.exp).const_sub 1).congr_deriv ?_
          simp
        have sl := (hasDerivAt_iff_tendsto_slope.1 d).mono_left
          (nhdsWithin_mono 0 fun y (hy : 0 < y) => (ne_of_gt hy : y ≠ 0))
        have sl' : Tendsto (fun s => (1 - exp (-(s * x))) / s) (𝓝[>] 0) (𝓝 x) := by
          refine sl.congr fun s => ?_
          simp [slope_def_field]
        have h2 := sl'.mul_const (x ^ j * ξ x)
        rw [rpow_add x0, rpow_one, mul_assoc]
        exact h2
    refine key.congr fun s => ?_
    unfold Dx
    rw [← integral_div]
    exact integral_congr_ae (.of_forall fun x => by ring)
  refine ⟨t1, ?_⟩
  have h2 := t1.mul (tendsto_nhdsWithin_of_tendsto_nhds (s := Ioi (0:ℝ)) (tendsto_id (x := 𝓝 (0:ℝ))))
  rw [mul_zero] at h2
  refine h2.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with s (s0 : 0 < s)
  exact div_mul_cancel₀ _ s0.ne'

/-! ## The linearised product identity -/
lemma lin_deriv {a b s : ℝ} {φ ξ : ℝ → ℝ} (hb : 0 < b) (hab : b < a) (hs : a + b < 1) (hf : Small a b φ)
    (hx : Small a b ξ) (l : Lin a b φ ξ) (s0 : 0 < s) :
    s * ∫ x in Ioi 0, x ^ 2 * exp (-(s * x)) * ξ x
      = Ed a φ s * Dx b ξ s + Dx a φ s * Ed b ξ s + (Ed a ξ s * Dx b φ s + Dx a ξ s * Ed b φ s) := by
  set μ : Measure ℝ := volume.restrict (Ioi 0) with hμ
  have a0 : 0 < a := hb.trans hab
  have b1 : b < 1 := by linarith
  have a1 : a < 1 := by linarith
  -- one-variable factors
  have iE : ∀ (η : ℝ → ℝ), Small a b η → ∀ j : ℝ, 0 < j → j < 1 →
      Integrable (fun y => y ^ (1 + j) * exp (-(s * y)) * η y) μ := by
    intro η hη j j0 j1
    have i := small_mom hη (p := 1 + j) (by linarith) (by linarith)
    refine Integrable.mono' i.norm (((measurable_id.pow_const (1 + j)).mul
      (show Measurable fun x : ℝ => exp (-(s * x)) by fun_prop)).mul hη.1).aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with y (y0 : 0 < y)
    have e : exp (-(s * y)) ≤ 1 := exp_le_one_iff.2 (by nlinarith [mul_pos s0 y0])
    rw [norm_mul, norm_mul, norm_mul, Real.norm_of_nonneg (exp_pos _).le]
    exact mul_le_mul_of_nonneg_right (mul_le_of_le_one_right (norm_nonneg _) e) (norm_nonneg _)
  have iD : ∀ (η : ℝ → ℝ), Small a b η → ∀ j : ℝ, 0 < j → j < 1 →
      Integrable (fun z => (1 - exp (-(s * z))) * (z ^ j * η z)) μ := fun η hη j j0 j1 =>
    (Dx_int hη hs (by linarith) j0.le j1 s0).1
  set T : ℝ → ℝ → (ℝ → ℝ) → (ℝ → ℝ) → ℝ × ℝ → ℝ := fun i j f g p =>
    (p.1 ^ (1 + i) * exp (-(s * p.1)) * f p.1) * ((1 - exp (-(s * p.2))) * (p.2 ^ j * g p.2)) with hT
  set W : ℝ × ℝ → ℝ := fun p => p.1 * kernel a b p.1 p.2 * (ξ p.1 * φ p.2 + φ p.1 * ξ p.2) with hW
  have iT1 : Integrable (T a b ξ φ) (μ.prod μ) := (iE ξ hx a a0 a1).mul_prod (iD φ hf b hb b1)
  have iT2 : Integrable (T a b φ ξ) (μ.prod μ) := (iE φ hf a a0 a1).mul_prod (iD ξ hx b hb b1)
  have iT3 : Integrable (T b a ξ φ) (μ.prod μ) := (iE ξ hx b hb b1).mul_prod (iD φ hf a a0 a1)
  have iT4 : Integrable (T b a φ ξ) (μ.prod μ) := (iE φ hf b hb b1).mul_prod (iD ξ hx a a0 a1)
  have pos : ∀ᵐ p ∂μ.prod μ, 0 < p.1 ∧ 0 < p.2 := by
    rw [hμ, Measure.prod_restrict]
    exact (ae_restrict_mem (measurableSet_Ioi.prod measurableSet_Ioi)).mono fun p hp => ⟨hp.1, hp.2⟩
  have eW : ∀ᵐ p ∂μ.prod μ, W p * (exp (-(s * p.1)) * (1 - exp (-(s * p.2))))
      = T a b ξ φ p + T a b φ ξ p + (T b a ξ φ p + T b a φ ξ p) := by
    filter_upwards [pos] with p hp
    simp only [hW, hT, kernel]
    rw [rpow_add hp.1, rpow_add hp.1, rpow_one]; ring
  have iW : Integrable (fun p => W p * (exp (-(s * p.1)) * (1 - exp (-(s * p.2))))) (μ.prod μ) :=
    ((iT1.add iT2).add (iT3.add iT4)).congr (eW.mono fun p h => by simp only [Pi.add_apply]; exact h.symm)
  have mW : Measurable W := by
    have mk : Measurable fun p : ℝ × ℝ => kernel a b p.1 p.2 := by unfold kernel; fun_prop
    exact (measurable_fst.mul mk).mul (((hx.1.comp measurable_fst).mul (hf.1.comp measurable_snd)).add
      ((hf.1.comp measurable_fst).mul (hx.1.comp measurable_snd)))
  set S : Set (ℝ × (ℝ × ℝ)) := {q | q.2.1 < q.1 ∧ q.1 < q.2.1 + q.2.2} with hS
  have mS : MeasurableSet S := (measurableSet_lt (measurable_fst.comp measurable_snd) measurable_fst).inter
    (measurableSet_lt measurable_fst ((measurable_fst.comp measurable_snd).add (measurable_snd.comp measurable_snd)))
  set G : ℝ → ℝ × ℝ → ℝ := fun x p => S.indicator (fun q => exp (-(s * q.1)) * W q.2) (x, p) with hG
  have mG : Measurable (Function.uncurry G) :=
    ((show Measurable fun q : ℝ × (ℝ × ℝ) => exp (-(s * q.1)) by fun_prop).mul (mW.comp measurable_snd)).indicator mS
  have inner : ∀ p : ℝ × ℝ, 0 < p.1 → 0 < p.2 → ∀ c : ℝ,
      ∫ x, S.indicator (fun q => exp (-(s * q.1)) * c) (x, p) ∂μ
        = exp (-(s * p.1)) * (1 - exp (-(s * p.2))) / s * c := by
    intro p p1 p2 c
    have e : (fun x => S.indicator (fun q => exp (-(s * q.1)) * c) (x, p))
        = (Ioo p.1 (p.1 + p.2)).indicator fun x => exp (-(s * x)) * c := by
      funext x
      simp only [indicator_apply, hS, mem_setOf_eq, mem_Ioo]
    have sub : Ioo p.1 (p.1 + p.2) ⊆ Ioi 0 := fun x hx => p1.trans hx.1
    have I : ∫ x in Ioo p.1 (p.1 + p.2), exp (-(s * x))
        = exp (-(s * p.1)) * (1 - exp (-(s * p.2))) / s := by
      rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le (by linarith)]
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun x => -exp (-(s * x)) / s)
        (fun x _ => ((((hasDerivAt_id x).const_mul s).neg.exp).neg.div_const s).congr_deriv
          (by simp only [id, Pi.neg_apply]; field_simp)) (Continuous.intervalIntegrable (by fun_prop) _ _)]
      rw [show -(s * (p.1 + p.2)) = -(s * p.1) + -(s * p.2) by ring, exp_add]
      ring
    rw [e, integral_indicator measurableSet_Ioo, hμ, Measure.restrict_restrict measurableSet_Ioo,
      inter_eq_self_of_subset_left sub, integral_mul_const, I]
  have iG : Integrable (Function.uncurry G) (μ.prod (μ.prod μ)) := by
    rw [integrable_prod_iff' mG.aestronglyMeasurable]
    constructor
    · filter_upwards [pos] with p hp
      have e : (fun x => Function.uncurry G (x, p))
          = (Ioo p.1 (p.1 + p.2)).indicator fun x => exp (-(s * x)) * W p := by
        funext x
        simp only [Function.uncurry, hG, indicator_apply, hS, mem_setOf_eq, mem_Ioo]
      rw [e]
      refine Integrable.indicator ?_ measurableSet_Ioo
      have ie : IntegrableOn (fun x => exp (-s * x)) (Ioi 0) := integrableOn_exp_mul_Ioi (by linarith) 0
      simp only [neg_mul] at ie
      exact ie.mul_const _
    · refine (iW.norm.const_mul (1 / s)).congr (pos.mono fun p hp => ?_)
      have e : (fun x => ‖Function.uncurry G (x, p)‖)
          = fun x => S.indicator (fun q => exp (-(s * q.1)) * ‖W p‖) (x, p) := by
        funext x
        simp only [Function.uncurry, hG, indicator_apply]
        split_ifs
        · rw [norm_mul, Real.norm_of_nonneg (exp_pos _).le]
        · exact norm_zero
      have k0 : 0 ≤ 1 - exp (-(s * p.2)) := by
        have : exp (-(s * p.2)) ≤ 1 := exp_le_one_iff.2 (by nlinarith [mul_pos s0 hp.2])
        linarith
      show 1 / s * ‖W p * (exp (-(s * p.1)) * (1 - exp (-(s * p.2))))‖ = ∫ x, ‖Function.uncurry G (x, p)‖ ∂μ
      rw [e, inner p hp.1 hp.2, norm_mul, Real.norm_of_nonneg (mul_nonneg (exp_pos _).le k0)]
      ring
  have swap := integral_integral_swap iG
  have L : ∫ x, ∫ p, G x p ∂μ.prod μ ∂μ = ∫ x in Ioi 0, x ^ 2 * exp (-(s * x)) * ξ x := by
    refine integral_congr_ae ?_
    filter_upwards [l] with x hx'
    set U : Set (ℝ × ℝ) := {p | p.1 < x ∧ x < p.1 + p.2} with hU
    have mU : MeasurableSet U := (measurableSet_lt measurable_fst measurable_const).inter
      (measurableSet_lt measurable_const (measurable_fst.add measurable_snd))
    have e : (fun p => G x p) = U.indicator fun p => exp (-(s * x)) * W p := by
      funext p
      simp only [hG, indicator_apply, hS, hU, mem_setOf_eq]
    have eU : U ∩ Ioi (0:ℝ) ×ˢ Ioi (0:ℝ) = crossing x := by
      ext p
      simp only [hU, crossing, mem_inter_iff, mem_setOf_eq, mem_prod, mem_Ioi]
      constructor
      · rintro ⟨⟨h1, h2⟩, h3, _⟩
        exact ⟨h3, h1, by linarith⟩
      · rintro ⟨h1, h2, h3⟩
        exact ⟨⟨h2, by linarith⟩, h1, by linarith⟩
    rw [e, integral_indicator mU, hμ, Measure.prod_restrict, Measure.restrict_restrict mU, eU,
      ← Measure.volume_eq_prod, integral_const_mul, ← hx']
    ring
  have R : ∫ p, ∫ x, G x p ∂μ ∂μ.prod μ
      = (1 / s) * ∫ p, W p * (exp (-(s * p.1)) * (1 - exp (-(s * p.2)))) ∂μ.prod μ := by
    rw [← integral_const_mul]
    refine integral_congr_ae (pos.mono fun p hp => ?_)
    show ∫ x, S.indicator (fun q => exp (-(s * q.1)) * W q.2) (x, p) ∂μ = _
    have e : (fun x => S.indicator (fun q => exp (-(s * q.1)) * W q.2) (x, p))
        = fun x => S.indicator (fun q => exp (-(s * q.1)) * W p) (x, p) := by
      funext x; simp only [indicator_apply]
    rw [e, inner p hp.1 hp.2]; ring
  rw [L, R, integral_congr_ae eW] at swap
  have s4 : ∫ p, T a b ξ φ p + T a b φ ξ p + (T b a ξ φ p + T b a φ ξ p) ∂μ.prod μ
      = Ed a ξ s * Dx b φ s + Ed a φ s * Dx b ξ s + (Ed b ξ s * Dx a φ s + Ed b φ s * Dx a ξ s) := by
    have h12 : Integrable (fun p => T a b ξ φ p + T a b φ ξ p) (μ.prod μ) := iT1.add iT2
    have h34 : Integrable (fun p => T b a ξ φ p + T b a φ ξ p) (μ.prod μ) := iT3.add iT4
    rw [integral_add h12 h34, integral_add iT1 iT2, integral_add iT3 iT4]
    have P : ∀ (i j : ℝ) (f g : ℝ → ℝ), ∫ p, T i j f g p ∂μ.prod μ = Ed i f s * Dx j g s := fun i j f g =>
      integral_prod_mul (fun y => y ^ (1 + i) * exp (-(s * y)) * f y) (fun z => (1 - exp (-(s * z))) * (z ^ j * g z))
    rw [P, P, P, P]
  rw [swap, s4]
  have := s0.ne'; field_simp; ring

lemma lin_id {a b s : ℝ} {φ ξ : ℝ → ℝ} (hb : 0 < b) (hab : b < a) (hs : a + b < 1) (hf : Small a b φ)
    (hx : Small a b ξ) (l : Lin a b φ ξ) (s0 : 0 < s) :
    Fx ξ s = Dx a φ s * Dx b ξ s + Dx a ξ s * Dx b φ s := by
  have a0 : 0 < a := hb.trans hab
  have b1 : b < 1 := by linarith
  have a1 : a < 1 := by linarith
  have l0 : 0 < a + b := by linarith
  set G : ℝ → ℝ := fun s => Fx ξ s - (Dx a φ s * Dx b ξ s + Dx a ξ s * Dx b φ s) with hG
  have D : ∀ t, 0 < t → HasDerivAt G 0 t := fun t t0 => by
    refine ((Fx_deriv hx l0 hs t0).sub
      (((Dx_deriv hf hs a0.le a1 l0 t0).mul (Dx_deriv hx hs hb.le b1 l0 t0)).add
        ((Dx_deriv hx hs a0.le a1 l0 t0).mul (Dx_deriv hf hs hb.le b1 l0 t0)))).congr_deriv ?_
    rw [lin_deriv hb hab hs hf hx l t0]; ring
  have tF : Tendsto (Fx ξ) (𝓝[>] 0) (𝓝 0) := by
    obtain ⟨K, _, hK⟩ := Fx_bd hx l0 hs
    have t : Tendsto (fun s : ℝ => K * s ^ (a + b)) (𝓝[>] 0) (𝓝 0) := by
      have h := ((continuous_rpow_const l0.le).tendsto (0:ℝ)).const_mul K
      rw [zero_rpow l0.ne', mul_zero] at h
      exact tendsto_nhdsWithin_of_tendsto_nhds h
    refine squeeze_zero_norm' ?_ t
    filter_upwards [self_mem_nhdsWithin] with s (s0 : 0 < s)
    exact (hK s s0).2
  have L : Tendsto G (𝓝[>] 0) (𝓝 (0 - (0 * 0 + 0 * 0))) :=
    tF.sub ((((Dx_lim hf hs l0 a0.le a1).2).mul (Dx_lim hx hs l0 hb.le b1).2).add
      (((Dx_lim hx hs l0 a0.le a1).2).mul (Dx_lim hf hs l0 hb.le b1).2))
  have c := tendsto_nhds_unique (tendsto_const_nhds.congr' (by
    filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
    exact isOpen_Ioi.is_const_of_deriv_eq_zero isPreconnected_Ioi
      (fun t ht => (D t ht).differentiableAt.differentiableWithinAt)
      (fun t ht => (D t ht).deriv) (mem_Ioi.2 s0) ht)) L
  simp only [hG, mul_zero, add_zero, sub_zero] at c
  linarith

/-! ## The recovery operator -/
def Rec (j : ℝ) (f : ℝ → ℝ) (t : ℝ) : ℝ :=
  j * Lf 1 f t + (1 - j ^ 2) * Rf 0 f t + ∑' k : ℕ, hc j (k + 1) * Rf (k + 1) f t

/-- continuous, bounded, and exponentially small at `+∞` -/
def Bdd (σ : ℝ) (f : ℝ → ℝ) : Prop := Continuous f ∧ ∃ C, (∀ t, |f t| ≤ C * exp (0 * t)) ∧ ∀ t, |f t| ≤ C * exp (σ * t)

lemma Rec_sum {j σ : ℝ} {f : ℝ → ℝ} (j0 : 0 < j) (j1 : j < 1) (σ0 : σ < 0) (h : Bdd σ f) (t : ℝ) :
    Summable fun k : ℕ => hc j (k + 1) * Rf (k + 1) f t := by
  obtain ⟨cf, C, b0, _⟩ := h
  refine Summable.of_norm_bounded ((hc_sum j0 j1).mul_left C) fun k => ?_
  have k0 : (0:ℝ) ≤ k := k.cast_nonneg
  have h := R_bd cf b0 (i := (k:ℝ) + 1) (by linarith) t
  rw [zero_mul, exp_zero, mul_one, sub_zero] at h
  rw [norm_mul, Real.norm_of_nonneg (hc_nonneg j0 j1 _), Real.norm_eq_abs]
  exact (mul_le_mul_of_nonneg_left h (hc_nonneg j0 j1 _)).trans (le_of_eq (by ring))

lemma Rec_lin {j σ c : ℝ} {f g : ℝ → ℝ} (j0 : 0 < j) (j1 : j < 1) (σ0 : σ < 0) (hf : Bdd σ f) (hg : Bdd σ g)
    (t : ℝ) : Rec j (fun u => f u - c * g u) t = Rec j f t - c * Rec j g t := by
  have sf := Rec_sum j0 j1 σ0 hf t
  have sg := Rec_sum j0 j1 σ0 hg t
  obtain ⟨cf, C, f0, fσ⟩ := hf
  obtain ⟨cg, C', g0, gσ⟩ := hg
  have hL : Lf 1 (fun u => f u - c * g u) t = Lf 1 f t - c * Lf 1 g t := by
    rw [Lf_rep, Lf_rep, Lf_rep]
    have i1 := L_int (i := 1) cf f0 (by norm_num) t
    have i2 := L_int (i := 1) cg g0 (by norm_num) t
    have e : (fun u => exp (1 * u) * (f u - c * g u)) = fun u => exp (1 * u) * f u - c * (exp (1 * u) * g u) := by
      funext u; ring
    rw [e, integral_sub i1 (i2.const_mul c), integral_const_mul]; ring
  have hR : ∀ i : ℝ, σ < i → Rf i (fun u => f u - c * g u) t = Rf i f t - c * Rf i g t := by
    intro i hi
    rw [Rf_rep, Rf_rep, Rf_rep]
    have i1 := R_int (i := i) cf fσ hi t
    have i2 := R_int (i := i) cg gσ hi t
    have e : (fun u => exp (-(i * u)) * (f u - c * g u))
        = fun u => exp (-(i * u)) * f u - c * (exp (-(i * u)) * g u) := by funext u; ring
    rw [e, integral_sub i1 (i2.const_mul c), integral_const_mul]; ring
  have hk : ∀ k : ℕ, σ < (k:ℝ) + 1 := fun k => by
    have k0 : (0:ℝ) ≤ k := k.cast_nonneg
    linarith
  unfold Rec
  have e : (fun k : ℕ => hc j (k + 1) * Rf (k + 1) (fun u => f u - c * g u) t)
      = fun k : ℕ => hc j (k + 1) * Rf (k + 1) f t - c * (hc j (k + 1) * Rf (k + 1) g t) := by
    funext k; rw [hR _ (hk k)]; ring
  rw [e, sf.tsum_sub (sg.mul_left c), tsum_mul_left, hL, hR 0 σ0]
  ring

lemma Rec_deriv {j σ : ℝ} {B B' : ℝ → ℝ} (j0 : 0 < j) (j1 : j < 1) (σ0 : σ < 0) (hB : Bdd σ B) (hB' : Bdd σ B')
    (d : ∀ t, HasDerivAt B (B' t) t) (t : ℝ) : HasDerivAt (Rec j B) (Rec j B' t) t := by
  have sB := Rec_sum j0 j1 σ0 hB
  obtain ⟨cf, C, f0, fσ⟩ := hB
  obtain ⟨cg, C', g0, gσ⟩ := hB'
  have L1 : Lf 1 B' t = B t - 1 * Lf 1 B t := by
    have i1 := L_int (i := 1) cf f0 (by norm_num) t
    have i2 := L_int (i := 1) cg g0 (by norm_num) t
    have h : ∫ u in Iic t, (exp (1 * u) * B u + exp (1 * u) * B' u) = exp (1 * t) * B t - 0 := by
      refine integral_Iic_of_hasDerivAt_of_tendsto' (f := fun u => exp (1 * u) * B u) (fun u _ => ?_) (i1.add i2) ?_
      · exact ((((hasDerivAt_id u).const_mul 1).exp).mul (d u)).congr_deriv (by simp only [id]; ring)
      · refine tend0 (K := C) (γ := 1) (.of_forall fun u => ?_) (by simp only [one_mul]; exact tendsto_id)
        rw [abs_mul, abs_of_pos (exp_pos _)]
        have h := f0 u
        rw [zero_mul, exp_zero, mul_one] at h
        exact (mul_le_mul_of_nonneg_left h (exp_pos _).le).trans (le_of_eq (by ring))
    rw [integral_add i1 i2, sub_zero] at h
    rw [Lf_rep, Lf_rep]
    have c : exp (-(1 * t)) * exp (1 * t) = 1 := by rw [← exp_add, neg_add_cancel, exp_zero]
    linear_combination (exp (-(1 * t))) * h + (B t) * c
  have RB : ∀ i : ℝ, 0 ≤ i → Rf i B' t = i * Rf i B t - B t := by
    intro i i0
    have i1 := R_int (i := i) cf fσ (by linarith) t
    have i2 := R_int (i := i) cg gσ (by linarith) t
    have h : ∫ u in Ioi t, ((-i) * (exp (-(i * u)) * B u) + exp (-(i * u)) * B' u) = 0 - exp (-(i * t)) * B t := by
      refine integral_Ioi_of_hasDerivAt_of_tendsto' (f := fun u => exp (-(i * u)) * B u) (fun u _ => ?_)
        ((i1.const_mul (-i)).add i2) ?_
      · exact ((((hasDerivAt_id u).const_mul i).neg.exp).mul (d u)).congr_deriv
          (by simp only [id, Pi.neg_apply]; ring)
      · refine tend0 (K := C) (γ := σ - i) (.of_forall fun u => ?_)
          (tendsto_id.const_mul_atTop_of_neg (show σ - i < 0 by linarith))
        rw [abs_mul, abs_of_pos (exp_pos _)]
        refine (mul_le_mul_of_nonneg_left (fσ u) (exp_pos _).le).trans (le_of_eq ?_)
        rw [mul_left_comm, ← exp_add]; ring_nf
    rw [integral_add (i1.const_mul (-i)) i2, integral_const_mul, zero_sub] at h
    rw [Rf_rep, Rf_rep]
    have c : exp (i * t) * exp (-(i * t)) = 1 := by rw [← exp_add, add_neg_cancel, exp_zero]
    linear_combination (exp (i * t)) * h - (B t) * c
  have dL := L_deriv (i := 1) cf f0 (by norm_num) t
  have d0 := R_deriv (i := 0) cf fσ σ0 t
  have dk : ∀ (k : ℕ) u, HasDerivAt (fun s => hc j (k + 1) * Rf (k + 1) B s)
      (hc j (k + 1) * (((k:ℝ) + 1) * Rf (k + 1) B u - B u)) u := fun k u => by
    have k0 : (0:ℝ) ≤ k := k.cast_nonneg
    exact (R_deriv cf fσ (by linarith) u).const_mul _
  have RB' : ∀ (k : ℕ) u, ((k:ℝ) + 1) * Rf (k + 1) B u - B u = Rf (k + 1) B' u := by
    intro k u
    have k0 : (0:ℝ) ≤ k := k.cast_nonneg
    have i1 := R_int (i := (k:ℝ) + 1) cf fσ (by linarith) u
    have i2 := R_int (i := (k:ℝ) + 1) cg gσ (by linarith) u
    set i : ℝ := (k:ℝ) + 1 with hi
    have h : ∫ v in Ioi u, ((-i) * (exp (-(i * v)) * B v) + exp (-(i * v)) * B' v) = 0 - exp (-(i * u)) * B u := by
      refine integral_Ioi_of_hasDerivAt_of_tendsto' (f := fun v => exp (-(i * v)) * B v) (fun v _ => ?_)
        ((i1.const_mul (-i)).add i2) ?_
      · exact ((((hasDerivAt_id v).const_mul i).neg.exp).mul (d v)).congr_deriv
          (by simp only [id, Pi.neg_apply]; ring)
      · refine tend0 (K := C) (γ := σ - i) (.of_forall fun v => ?_)
          (tendsto_id.const_mul_atTop_of_neg (show σ - i < 0 by rw [hi]; linarith))
        rw [abs_mul, abs_of_pos (exp_pos _)]
        refine (mul_le_mul_of_nonneg_left (fσ v) (exp_pos _).le).trans (le_of_eq ?_)
        rw [mul_left_comm, ← exp_add]; ring_nf
    rw [integral_add (i1.const_mul (-i)) i2, integral_const_mul, zero_sub] at h
    rw [Rf_rep, Rf_rep]
    have c : exp (i * u) * exp (-(i * u)) = 1 := by rw [← exp_add, add_neg_cancel, exp_zero]
    linear_combination -(exp (i * u)) * h + (B u) * c
  have dS : HasDerivAt (fun s => ∑' k : ℕ, hc j (k + 1) * Rf (k + 1) B s)
      (∑' k : ℕ, hc j (k + 1) * Rf (k + 1) B' t) t := by
    have h := hasDerivAt_tsum (u := fun k : ℕ => C' * (hc j (k + 1) / (k + 1))) ((hc_sum j0 j1).mul_left C') dk
      (fun k u => by
        have k0 : (0:ℝ) ≤ k := k.cast_nonneg
        have h := R_bd cg g0 (i := (k:ℝ) + 1) (by linarith) u
        rw [zero_mul, exp_zero, mul_one, sub_zero] at h
        rw [RB', norm_mul, Real.norm_of_nonneg (hc_nonneg j0 j1 _), Real.norm_eq_abs]
        exact (mul_le_mul_of_nonneg_left h (hc_nonneg j0 j1 _)).trans (le_of_eq (by ring))) (sB t) t
    simpa only [RB'] using h
  have h := ((dL.const_mul j).add (d0.const_mul (1 - j ^ 2))).add dS
  refine h.congr_deriv ?_
  unfold Rec
  rw [L1, RB 0 le_rfl]
end
end Smol1.Sec
