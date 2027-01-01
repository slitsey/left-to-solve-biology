import Piece1.E2Form
import Piece1.E2Defs

/-! The future kernel: (6) and (7) of the paper, for every exponent `l` in `(-1,1)`. -/
open MeasureTheory Set Filter Topology Real Bio.smoluchowski_self_similar_uniqueness
open scoped ENNReal
namespace Smol1
noncomputable section

lemma one_sub_exp_pos {y : ℝ} (hy : 0 < y) : 0 < 1 - exp (-y) :=
 sub_pos.2 (exp_lt_one_iff.2 (neg_neg_of_pos hy))

lemma Gamma_two_sub {l : ℝ} (h : l < 1) : Gamma (2 - l) = (1 - l) * Gamma (1 - l) := by
 rw [show (2:ℝ) - l = (1 - l) + 1 by ring, Gamma_add_one (sub_pos.2 h).ne']

lemma atom {b : ℝ} (hb : 0 < b) : IntegrableOn (fun y => exp (-y) * (1 - exp (-y)) ^ (b - 1)) (Ioi 0) ∧
  ∫ y in Ioi 0, exp (-y) * (1 - exp (-y)) ^ (b - 1) = 1 / b := by
 have c : Continuous fun y : ℝ => (1 - exp (-y)) ^ b / b :=
  ((by fun_prop : Continuous fun y : ℝ => 1 - exp (-y)).rpow_const fun _ => .inr hb.le).div_const b
 have d : ∀ y ∈ Ioi (0:ℝ), HasDerivAt (fun y => (1 - exp (-y)) ^ b / b) (exp (-y) * (1 - exp (-y)) ^ (b - 1)) y :=
  fun y hy => ((((hasDerivAt_neg y).exp.const_sub 1).rpow_const (.inl (one_sub_exp_pos hy).ne')).div_const b).congr_deriv
   (by field_simp)
 have l : Tendsto (fun y : ℝ => (1 - exp (-y)) ^ b / b) atTop (𝓝 (1 / b)) := by
  have := ((tendsto_exp_neg_atTop_nhds_zero.const_sub 1).rpow_const (p := b) (.inl (by norm_num))).div_const b
  rwa [sub_zero, one_rpow] at this
 have n : ∀ y ∈ Ioi (0:ℝ), 0 ≤ exp (-y) * (1 - exp (-y)) ^ (b - 1) := fun y hy =>
  mul_nonneg (exp_pos _).le (rpow_nonneg (one_sub_exp_pos hy).le _)
 refine ⟨integrableOn_Ioi_deriv_of_nonneg c.continuousWithinAt d n l,
  (integral_Ioi_of_hasDerivAt_of_nonneg c.continuousWithinAt d n l).trans ?_⟩
 simp [zero_rpow hb.ne']

lemma g0_meas (l : ℝ) : Measurable (g0 l) := by unfold g0; fun_prop

lemma g0_anti {l w u : ℝ} (hw : 0 < w) (hu : 0 ≤ u) : |g0 l (w + u)| ≤ |g0 l w| := by
 have a := one_sub_exp_pos hw
 have b : 1 - exp (-w) ≤ 1 - exp (-(w + u)) := sub_le_sub_left (exp_le_exp.2 (by linarith)) _
 have d : 1 - exp (-(w + u)) ≤ 1 := sub_le_self _ (exp_pos _).le
 unfold g0
 rcases le_total 0 l with h | h
 · have h := neg_nonpos.2 h
   rw [abs_of_nonneg (sub_nonneg.2 (one_le_rpow_of_pos_of_le_one_of_nonpos (a.trans_le b) d h)),
    abs_of_nonneg (sub_nonneg.2 (one_le_rpow_of_pos_of_le_one_of_nonpos a (b.trans d) h))]
   exact sub_le_sub_right (rpow_le_rpow_of_nonpos a b h) _
 · have h := neg_nonneg.2 h
   rw [abs_of_nonpos (sub_nonpos.2 (rpow_le_one (a.trans_le b).le d h)),
    abs_of_nonpos (sub_nonpos.2 (rpow_le_one a.le (b.trans d) h))]
   exact neg_le_neg (sub_le_sub_right (rpow_le_rpow a.le b h) _)

lemma g0_int {l : ℝ} (l0 : -1 < l) (l1 : l < 1) : IntegrableOn (g0 l) (Ioi 0) := by
 refine ((atom (sub_pos.2 l1)).1.add (integrableOn_exp_neg_Ioi 0)).mono' (g0_meas l).aestronglyMeasurable
  (ae_Ioi fun y (hy : 0 < y) => ?_)
 have w0 := one_sub_exp_pos hy
 have w1 : 1 - exp (-y) ≤ 1 := sub_le_self _ (exp_pos _).le
 have a := rpow_le_rpow_of_exponent_ge w0 w1 (show -l ≤ 1 by linarith)
 have b := rpow_le_one w0.le w1 (show 0 ≤ -l + 1 by linarith)
 rw [rpow_add_one w0.ne'] at b
 rw [rpow_one] at a
 have c := mul_nonneg (exp_pos (-y)).le (rpow_nonneg w0.le (-l))
 simp only [Pi.add_apply]
 rw [show 1 - l - 1 = -l by ring, norm_eq_abs, g0, abs_le]
 constructor <;> linarith

/-- `(1 - w^l) ≤ (1 - w) (l/2) (1 + w^{l-1})`, the trapezoidal rule for the convex function `t^{l-1}`. -/
lemma trapez {l w : ℝ} (l0 : 0 ≤ l) (l1 : l < 1) (w0 : 0 < w) (w1 : w ≤ 1) :
  1 - w ^ l ≤ (1 - w) * (l / 2) * (1 + w ^ (l - 1)) := by
 have d : ∀ t, 0 < t → HasDerivAt (fun t => t ^ l + (1 - t) * (l / 2) * (1 + t ^ (l - 1)))
   (l / 2 * t ^ (l - 2) * (t - (1 - l) * (1 - t) - t ^ (2 - l))) t := fun t ht => by
  refine ((hasDerivAt_rpow_const (.inl ht.ne')).add (((((hasDerivAt_id t).const_sub 1).mul_const (l / 2))).mul
   ((hasDerivAt_rpow_const (p := l - 1) (.inl ht.ne')).const_add 1))).congr_deriv ?_
  have e : t ^ (l - 2) * t ^ (2 - l) = 1 := by rw [← rpow_add ht, sub_add_sub_cancel, sub_self, rpow_zero]
  have f : t ^ (l - 1) = t ^ (l - 2) * t := by rw [← rpow_add_one ht.ne']; congr 1; ring
  simp only [id]
  rw [show l - 1 - 1 = l - 2 by ring, f]
  linear_combination (l / 2) * e
 have m : AntitoneOn (fun t => t ^ l + (1 - t) * (l / 2) * (1 + t ^ (l - 1))) (Ioi 0) :=
  antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ioi 0) (fun t ht => (d t ht).continuousAt.continuousWithinAt)
   (fun t ht => (d t (interior_subset ht)).hasDerivWithinAt) fun t ht => by
    have t0 : 0 < t := interior_subset ht
    have b := one_add_mul_self_le_rpow_one_add (show -1 ≤ t - 1 by linarith) (show 1 ≤ 2 - l by linarith)
    rw [add_sub_cancel] at b
    exact mul_nonpos_of_nonneg_of_nonpos (by positivity) (by linarith)
 have := m w0 (mem_Ioi.2 one_pos) w1
 simp only [one_rpow, sub_self, zero_mul, add_zero] at this
 linarith

lemma g0_le {l : ℝ} (l0 : 0 ≤ l) (l1 : l < 1) :
  ∫ y in Ioi 0, g0 l y ≤ 1 / (1 - l) + 1 / (2 - l) - 3 / 2 + l / 2 * (1 / (3 - l) + 1 / 2) := by
 obtain ⟨i1, e1⟩ := atom (sub_pos.2 l1)
 obtain ⟨i2, e2⟩ := atom (show 0 < 2 - l by linarith)
 obtain ⟨i3, e3⟩ := atom (show 0 < 3 - l by linarith)
 obtain ⟨j1, f1⟩ := atom one_pos
 obtain ⟨j2, f2⟩ := atom two_pos
 obtain ⟨j, e⟩ := lin3 (h := fun y => exp (-y) * ((1 - exp (-y)) ^ (1 - l - 1) + (1 - exp (-y)) ^ (2 - l - 1)
   + l / 2 * (1 - exp (-y)) ^ (3 - l - 1) - (1 - exp (-y)) ^ ((1:ℝ) - 1) - (1 - l / 2) * (1 - exp (-y)) ^ ((2:ℝ) - 1)))
  1 (l / 2) (-1) (i1.add i2) i3 (j1.add (j2.const_mul (1 - l / 2))) fun y => by simp only [Pi.add_apply]; ring
 refine (setIntegral_mono_on (g0_int (by linarith) l1) j measurableSet_Ioi fun y (hy : 0 < y) => ?_).trans_eq
  (e.trans ?_)
 · obtain ⟨w, hw⟩ : ∃ w, exp (-y) = 1 - w := ⟨1 - exp (-y), by ring⟩
   have w0 : 0 < w := by have := one_sub_exp_pos hy; linarith
   have t := mul_le_mul_of_nonneg_right (trapez l0 l1 w0 (by linarith [exp_pos (-y)])) (mul_nonneg (rpow_nonneg w0.le (-l)) (sq_nonneg w))
   simp only [g0, hw, sub_sub_cancel]
   have e0 : w ^ l * w ^ (-l) = 1 := by rw [← rpow_add w0, add_neg_cancel, rpow_zero]
   have e1 : w ^ (l - 1) * w = w ^ l := by rw [← rpow_add_one w0.ne', sub_add_cancel]
   have e2 : w ^ (2 - l - 1) = w ^ (-l) * w := by rw [← rpow_add_one w0.ne']; congr 1; ring
   have e3 : w ^ (3 - l - 1) = w ^ (-l) * w ^ 2 := by rw [← rpow_two, ← rpow_add w0]; congr 1; ring
   rw [e2, e3, show 1 - l - 1 = -l by ring, sub_self, rpow_zero, show (2:ℝ) - 1 = 1 by norm_num, rpow_one]
   linear_combination t + (w ^ 2 + (1 - w) * (l / 2) * w) * e0 + (1 - w) * (l / 2) * w * w ^ (-l) * e1
 · simp only [Pi.add_apply]
   rw [integral_add i1 i2, integral_add j1 (j2.const_mul _), integral_const_mul, e1, e2, e3, f1, f2]
   ring

/-- `(u, w) ↦ e^{-u} (g0(w+u) + c) U(x+w)` is integrable on the quadrant. -/
lemma g0_prod {l c : ℝ} {U : ℝ → ℝ} (m : Measurable U)
  (i : IntegrableOn (fun w => (|g0 l w| + |c|) * |U w|) (Ioi 0)) :
  Integrable (fun z : ℝ × ℝ => exp (-z.2) * (g0 l (z.1 + z.2) + c) * U z.1)
   ((volume.restrict (Ioi 0)).prod (volume.restrict (Ioi 0))) := by
 have := g0_meas l
 refine (i.mul_prod (integrableOn_exp_neg_Ioi 0)).mono' (by fun_prop) ?_
 rw [Measure.prod_restrict]
 filter_upwards [ae_restrict_mem (measurableSet_Ioi.prod measurableSet_Ioi)] with z hz
 rw [norm_mul, norm_mul, norm_of_nonneg (exp_pos _).le, mul_assoc]
 exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right ((abs_add_le _ _).trans
  (add_le_add_left (g0_anti hz.1 (le_of_lt hz.2)) _)) (abs_nonneg _)) (exp_pos _).le).trans_eq (mul_comm _ _)

/-- `K_1` applied to `∫ k(w) U(· + w)`. -/
lemma conv {k U : ℝ → ℝ} {x : ℝ}
  (i1 : Integrable (Function.uncurry fun u y => exp (-u) * (k y * U (x - u + y)))
   ((volume.restrict (Ioi 0)).prod (volume.restrict (Ioi 0))))
  (i2 : Integrable (fun z : ℝ × ℝ => exp (-z.2) * k (z.1 + z.2) * U (x + z.1))
   ((volume.restrict (Ioi 0)).prod (volume.restrict (Ioi 0)))) :
  Kc 1 (fun x => ∫ w in Ioi 0, k w * U (x + w)) x = (∫ y in Ioi 0, exp (-y) * k y) * Kc 1 U x
   + ∫ w in Ioi 0, (∫ u in Ioi 0, exp (-u) * k (w + u)) * U (x + w) := by
 set F : ℝ → ℝ → ℝ := fun u y => exp (-u) * (k y * U (x - u + y)) with hF
 set G : ℝ → ℝ → ℝ := fun u y => if y ≤ u then F u y else 0 with hG
 have iG : Integrable (Function.uncurry G) ((volume.restrict (Ioi 0)).prod (volume.restrict (Ioi 0))) :=
  i1.indicator (measurableSet_le measurable_snd measurable_fst)
 have split : ∀ᵐ u ∂(volume.restrict (Ioi (0:ℝ))), ∫ y in Ioi 0, F u y
   = (∫ y in Ioi 0, G u y) + ∫ w in Ioi 0, exp (-u) * k (w + u) * U (x + w) := by
  filter_upwards [i1.prod_right_ae, ae_restrict_mem measurableSet_Ioi] with u hu (u0 : 0 < u)
  replace hu : IntegrableOn (F u) (Ioi 0) := hu
  rw [← intervalIntegral.integral_interval_add_Ioi hu (hu.mono_set (Ioi_subset_Ioi u0.le)),
   show G u = (Iic u).indicator (F u) from funext fun y => by simp only [hG, indicator_apply, mem_Iic],
   setIntegral_indicator measurableSet_Iic, Ioi_inter_Iic, intervalIntegral.integral_of_le u0.le, ← int_shift]
  congr 1
  refine integral_congr_ae (.of_forall fun w => ?_)
  simp only [hF]
  rw [add_comm u w, show x - u + (w + u) = x + w by ring]; ring
 have first : ∫ u in Ioi 0, ∫ y in Ioi 0, G u y = (∫ y in Ioi 0, exp (-y) * k y) * Kc 1 U x := by
  rw [integral_integral_swap iG, ← integral_mul_const]
  refine setIntegral_congr_fun measurableSet_Ioi fun y (y0 : 0 < y) => ?_
  rw [show (fun u => G u y) = (Ici y).indicator (fun u => F u y) from
    funext fun u => by simp only [hG, indicator_apply, mem_Ici],
   setIntegral_indicator measurableSet_Ici, inter_eq_right.2 (show Ici y ⊆ Ioi 0 from fun u hu => y0.trans_le hu),
   integral_Ici_eq_integral_Ioi, ← int_shift, Kc, ← integral_const_mul]
  refine integral_congr_ae (.of_forall fun v => ?_)
  simp only [hF, one_mul]
  rw [show x - (y + v) + y = x - v by ring, neg_add, exp_add]; ring
 have e : Kc 1 (fun x => ∫ w in Ioi 0, k w * U (x + w)) x = ∫ u in Ioi 0, ∫ y in Ioi 0, F u y := by
  simp only [Kc, hF, one_mul, integral_const_mul]
 rw [e, integral_congr_ae split, integral_add (f := fun u => ∫ y in Ioi 0, G u y)
  (g := fun u => ∫ w in Ioi 0, exp (-u) * k (w + u) * U (x + w)) iG.integral_prod_left i2.integral_prod_right, first,
  ← integral_integral_swap i2]
 simp only [integral_mul_const]

lemma Pg_int {l : ℝ} (l0 : -1 < l) (l1 : l < 1) : IntegrableOn (Pg l) (Ioi 0) ∧
  ∫ w in Ioi 0, Pg l w = (∫ y in Ioi 0, g0 l y) - (1 / (1 - l) - 1) ∧ ∫ y in Ioi 0, exp (-y) * (g0 l y + 1) = 1 / (1 - l) := by
 have gi := g0_int l0 l1
 have E := integrableOn_exp_neg_Ioi 0
 have i2 := g0_prod (c := 0) (U := fun _ => 1) measurable_const (by simpa using (show IntegrableOn (fun w => |g0 l w|) (Ioi 0) volume from Integrable.abs gi))
 have h := conv (k := g0 l) (U := fun _ => 1) (x := 0) ((E.mul_prod gi).congr (.of_forall fun z => by
  simp only [Function.uncurry, mul_one])) (by simpa using i2)
 obtain ⟨a, b⟩ := atom (sub_pos.2 l1)
 have e : (fun y => exp (-y) * g0 l y) = fun y => exp (-y) * (1 - exp (-y)) ^ (1 - l - 1) - exp (-y) := by
  funext y; rw [g0, show 1 - l - 1 = -l by ring]; ring
 have v : ∫ y in Ioi 0, exp (-y) * g0 l y = 1 / (1 - l) - 1 := by
  rw [e, integral_sub a E, b, integral_exp_neg_Ioi_zero]
 simp only [Kc, mul_one, one_mul, integral_mul_const, integral_exp_neg_Ioi_zero, v] at h
 simp only [add_zero, mul_one] at i2
 refine ⟨i2.integral_prod_left, by unfold Pg; linarith, b ▸ ?_⟩
 simp only [g0, sub_add_cancel, show 1 - l - 1 = -l by ring]

/-- (7): the mass of the regular kernel. -/
lemma kernel_mass {l : ℝ} (l0 : -1 < l) (l1 : l < 1) : IntegrableOn (Kk l) (Ioi 0) ∧
  (0 ≤ l → Gamma (2 - l) * ∫ w in Ioi 0, Kk l w ≤ K1 l - l) := by
 have gi := g0_int l0 l1
 obtain ⟨pi, pv, _⟩ := Pg_int l0 l1
 have n0 : 0 < 1 - l := by linarith
 have G := (Gamma_pos_of_pos n0).ne'
 refine ⟨(gi.add (pi.const_mul l)).div_const _, fun h => ?_⟩
 have b := mul_le_mul_of_nonneg_left (g0_le h l1) (show 0 ≤ (1 - l) * (1 + l) from mul_nonneg n0.le (by linarith))
 have r : 0 ≤ l ^ 2 * (1 - l) ^ 2 * (1 + l) / (4 * (3 - l) * (2 - l)) :=
  div_nonneg (by positivity) (mul_nonneg (by linarith) (by linarith))
 have e : Gamma (2 - l) * ∫ w in Ioi 0, Kk l w = (1 - l) * (1 + l) * (∫ y in Ioi 0, g0 l y) - l ^ 2 := by
  unfold Kk
  rw [integral_div, integral_add gi (pi.const_mul l), integral_const_mul, pv,
   Gamma_two_sub l1]
  field_simp
  ring
 rw [e]
 refine (sub_le_sub_right b _).trans (le_of_sub_nonneg (r.trans_eq ?_))
 have : 2 - l ≠ 0 := by linarith
 have : 3 - l ≠ 0 := by linarith
 unfold K1
 field_simp
 ring

lemma cst_mul {l : ℝ} (l1 : l < 1) : Gamma (2 - l) * cpst l = l ∧ Gamma (2 - l) * cst l = 1 - l ^ 2 := by
 have n0 : 0 < 1 - l := by linarith
 have := (Gamma_pos_of_pos n0).ne'
 unfold cpst cst
 rw [Gamma_two_sub l1]
 constructor <;> field_simp
 ring

lemma fi_choose (a : ℝ) (n : ℕ) :
  Ring.choose (a + n - 1) n = ∏ i ∈ Finset.range n, ((i:ℝ) + a) / (i + 1) := by
 have h : (descPochhammer ℤ n).smeval (a + n - 1) = ∏ i ∈ Finset.range n, ((i:ℝ) + a) := by
  rw [show (descPochhammer ℤ n).smeval (a + n - 1) = (descPochhammer ℝ n).eval (a + n - 1) by
   rw [← descPochhammer_map (algebraMap ℤ ℝ), Polynomial.eval_map_algebraMap, Polynomial.aeval_eq_smeval],
   descPochhammer_eval_eq_prod_range, ← Finset.prod_range_reflect (fun i : ℕ => (i:ℝ) + a)]
  refine Finset.prod_congr rfl fun i hi => ?_
  have := Finset.mem_range.1 hi
  rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]
  push_cast; ring
 have f : ∏ i ∈ Finset.range n, ((i:ℝ) + 1) = (n.factorial : ℝ) := by
  exact_mod_cast Finset.prod_range_add_one_eq_factorial n
 rw [Ring.choose_eq_smul, h, Finset.prod_div_distrib, f, smul_eq_mul, inv_mul_eq_div]

/-- The binomial series of `g0`. -/
lemma fi_ser (l : ℝ) {w : ℝ} (hw : 0 < w) :
  HasSum (fun j : ℕ => (∏ i ∈ Finset.range (j + 1), ((i:ℝ) + l) / (i + 1)) * exp (-(((j:ℝ) + 1) * w))) (g0 l w) := by
 have z1 : exp (-w) < 1 := exp_lt_one_iff.2 (neg_neg_of_pos hw)
 have h := (one_div_one_sub_rpow_hasFPowerSeriesOnBall_zero l).hasSum (y := exp (-w)) (by
  rwa [mem_eball_zero_iff, ← ofReal_norm, ENNReal.ofReal_lt_one, norm_of_nonneg (exp_pos _).le])
 simp only [FormalMultilinearSeries.ofScalars_apply_eq, zero_add, smul_eq_mul, fi_choose] at h
 have h' := (hasSum_nat_add_iff' 1).2 h
 simp only [Finset.sum_range_one, Finset.range_zero, Finset.prod_empty, pow_zero, mul_one] at h'
 rw [g0, rpow_neg (one_sub_exp_pos hw).le, ← one_div]
 refine h'.congr_fun fun j => ?_
 rw [← exp_nat_mul]; congr 2; push_cast; ring

lemma kernel_series {l w : ℝ} (l1 : l < 1) (hw : 0 < w) :
  HasSum (fun j : ℕ => hc l (j + 1) * exp (-(((j:ℝ) + 1) * w))) (Gamma (2 - l) * Kk l w) := by
 set c : ℕ → ℝ := fun j => (∏ i ∈ Finset.range (j + 1), ((i:ℝ) + l) / (i + 1)) * exp (-(((j:ℝ) + 1) * w)) with hc'
 have j0 : ∀ j : ℕ, (0:ℝ) < j + 2 := fun j => by positivity
 have P : HasSum (fun j : ℕ => c j / ((j:ℝ) + 2)) (Pg l w) := by
  have h := hasSum_integral_of_summable_integral_norm (μ := volume.restrict (Ioi 0))
   (F := fun j u => c j * exp (-(((j:ℝ) + 2) * u))) (fun j => (exp_int_Ioi (j0 j)).1.const_mul _)
   ((fi_ser l hw).summable.abs.of_nonneg_of_le (fun j => integral_nonneg fun y => norm_nonneg _) fun j => by
    simp only [norm_mul, norm_of_nonneg (exp_pos _).le, integral_const_mul, (exp_int_Ioi (j0 j)).2, norm_eq_abs]
    exact mul_le_of_le_one_right (abs_nonneg _) ((div_le_one (j0 j)).2 (by linarith [j.cast_nonneg (α := ℝ)])))
  simp only [integral_const_mul, (exp_int_Ioi (j0 _)).2, mul_one_div] at h
  have e : Pg l w = ∫ u in Ioi 0, ∑' j, c j * exp (-(((j:ℝ) + 2) * u)) := setIntegral_congr_fun measurableSet_Ioi
   fun u (hu : 0 < u) => (((fi_ser l (add_pos hw hu)).mul_left (exp (-u))).congr_fun fun j => ?_).tsum_eq.symm
  · rwa [e]
  simp only [hc']
  rw [mul_left_comm (exp (-u)), mul_assoc, ← exp_add, ← exp_add]
  congr 2; ring_nf
 have n0 : 0 < 1 - l := by linarith
 have G := (Gamma_pos_of_pos n0).ne'
 rw [show Gamma (2 - l) * Kk l w = (1 - l) * (g0 l w + l * Pg l w) by
  rw [Kk, Gamma_two_sub l1]; field_simp]
 refine (((fi_ser l hw).add (P.mul_left l)).mul_left (1 - l)).congr_fun fun j => ?_
 have := j0 j
 simp only [hc, hc']
 rw [show ((j + 1 : ℕ) : ℝ) + 1 = j + 2 by push_cast; ring]
 ring

lemma hc_sign {l : ℝ} (l0 : -1 < l) (l1 : l < 1) (j : ℕ) : (0 ≤ l → 0 ≤ hc l (j + 1)) ∧ (l ≤ 0 → hc l (j + 1) ≤ 0) := by
 have f : 0 ≤ (1 - l) * (1 + l / (((j + 1 : ℕ) : ℝ) + 1)) := by
  refine mul_nonneg (by linarith) ?_
  have : -1 ≤ l / (((j + 1 : ℕ) : ℝ) + 1) := by
   rw [le_div_iff₀ (by positivity)]; push_cast; linarith [j.cast_nonneg (α := ℝ)]
  linarith
 have p : 0 ≤ ∏ i ∈ Finset.range j, (((i + 1 : ℕ) : ℝ) + l) / ((i + 1 : ℕ) + 1) := Finset.prod_nonneg fun i _ =>
  div_nonneg (by push_cast; linarith [i.cast_nonneg (α := ℝ)]) (by positivity)
 unfold hc
 rw [Finset.prod_range_succ']
 simp only [Nat.cast_zero, zero_add, div_one]
 exact ⟨fun h => mul_nonneg f (mul_nonneg p h), fun h => mul_nonpos_of_nonneg_of_nonpos f (mul_nonpos_of_nonneg_of_nonpos p h)⟩

/-- `(1 + l K_1) G = K U + c_p K_1 U + c ∫_x^∞ U`, where `G = I^{1-l} (s^{1-l} v)`. -/
lemma factor_id {l a κ : ℝ} {U : ℝ → ℝ} (l0 : -1 < l) (l1 : l < 1) (ha : 0 < a) (κ0 : 0 < κ) (κ1 : κ < 1)
  (B : Bd a κ U) (G : ℝ → ℝ) (hG : ∀ z, G z = (∫ y in Ioi 0, (g0 l y + 1) * U (z + y)) / Gamma (1 - l)) (x : ℝ) :
  G x + l * Kc 1 G x = (∫ w in Ioi 0, Kk l w * U (x + w)) + cpst l * Kc 1 U x + cst l * ∫ y in Ioi x, U y := by
 have n0 : 0 < 1 - l := by linarith
 have G0 := (Gamma_pos_of_pos n0).ne'
 have gi := g0_int l0 l1
 have gm := g0_meas l
 have Uc := B.1.measurable
 obtain ⟨M, hM⟩ := B.bdd ha.le κ0.le
 have Us : IntegrableOn (fun w => U (x + w)) (Ioi 0) := ((B.int ha κ0).comp_add_left x).integrableOn
 have gU : IntegrableOn (fun w => g0 l w * U (x + w)) (Ioi 0) := gi.mul_bdd (Measurable.aestronglyMeasurable (by fun_prop)) (.of_forall fun w => hM _)
 have i2 := g0_prod (c := 1) (U := fun w => U (x + w)) (by fun_prop) ((gU.abs.add Us.abs).congr (.of_forall
  fun w => by simp only [Pi.add_apply, abs_mul, abs_one]; ring))
 have i1 : Integrable (Function.uncurry fun u y => exp (-u) * ((g0 l y + 1) * U (x - u + y)))
   ((volume.restrict (Ioi 0)).prod (volume.restrict (Ioi 0))) := by
  obtain ⟨C, hC⟩ := B.2
  have E := exp_int_Ioi κ0
  have k : IntegrableOn (fun y => (g0 l y + 1) * exp (-(κ * y))) (Ioi 0) :=
   ((gi.mul_bdd (g := fun y => exp (-(κ * y))) (c := 1) (by fun_prop) (ae_Ioi fun y (hy : 0 < y) => by rw [norm_of_nonneg (exp_pos _).le]; exact exp_le_one_iff.2 (neg_nonpos.2 (by positivity)))).add
     E.1).congr (.of_forall fun y => by simp only [Pi.add_apply]; ring)
  refine (((exp_int_Ioi (sub_pos.2 κ1)).1.const_mul (C * exp (-κ * x))).mul_prod k.norm).mono' (Measurable.aestronglyMeasurable (by unfold Function.uncurry; fun_prop))
   (.of_forall fun z => ?_)
  simp only [Function.uncurry]
  rw [norm_mul, norm_mul, norm_mul, norm_of_nonneg (exp_pos _).le, norm_of_nonneg (exp_pos _).le]
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hC (-κ) le_rfl (by linarith) (x - z.1 + z.2))
   (norm_nonneg _)) (exp_pos _).le).trans_eq ?_
  rw [show -κ * (x - z.1 + z.2) = -κ * x + (κ * z.1 + -(κ * z.2)) by ring, exp_add, exp_add,
   show -((1 - κ) * z.1) = -z.1 + κ * z.1 by ring, exp_add]
  ring
 have K := conv i1 i2
 rw [(Pg_int l0 l1).2.2] at K
 have e : ∀ w ∈ Ioi (0:ℝ), ∫ u in Ioi 0, exp (-u) * (g0 l (w + u) + 1) = Pg l w + 1 := fun w (hw : 0 < w) => by
  have i : IntegrableOn (fun u => exp (-u) * g0 l (w + u)) (Ioi 0) :=
   (integrableOn_exp_neg_Ioi 0).mul_bdd (c := |g0 l w|) (Measurable.aestronglyMeasurable (by fun_prop)) (ae_Ioi fun u hu => g0_anti hw (le_of_lt hu))
  simp only [mul_add, mul_one]
  rw [integral_add i (integrableOn_exp_neg_Ioi 0), integral_exp_neg_Ioi_zero, Pg]
 rw [show ∫ w in Ioi 0, (∫ u in Ioi 0, exp (-u) * (g0 l (w + u) + 1)) * U (x + w) = ∫ w in Ioi 0, (Pg l w + 1) * U (x + w)
  from setIntegral_congr_fun measurableSet_Ioi fun w hw => by simp only [e w hw]] at K
 have iP : IntegrableOn (fun w => Pg l w * U (x + w)) (Ioi 0) :=
  (Pg_int l0 l1).1.mul_bdd (Measurable.aestronglyMeasurable (by fun_prop)) (.of_forall fun w => hM _)
 have a1 := (lin3 (h := fun w => (g0 l w + 1) * U (x + w)) 1 1 0 gU Us Us fun w => by ring).2
 have a2 := (lin3 (h := fun w => (Pg l w + 1) * U (x + w)) 1 1 0 iP Us Us fun w => by ring).2
 have a3 := (lin3 (h := fun w => Kk l w * U (x + w)) (1 / Gamma (1 - l)) (l / Gamma (1 - l)) 0 gU iP Us
  fun w => by unfold Kk; ring).2
 have KG : Kc 1 G x = Kc 1 (fun x => ∫ w in Ioi 0, (g0 l w + 1) * U (x + w)) x / Gamma (1 - l) := by
  simp only [Kc, hG]; rw [← integral_div]; simp only [mul_div_assoc]
 rw [KG, K, a2, hG x, a1, a3, ← int_shift U x]
 unfold cpst cst
 rw [Gamma_two_sub l1]
 field_simp
 ring

end
end Smol1
