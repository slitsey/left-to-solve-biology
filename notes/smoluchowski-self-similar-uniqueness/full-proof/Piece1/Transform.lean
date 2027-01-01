import Piece1.Common

/-! The transformed equation `E = A B` and the second and third moments (notes/TRANSFORM.md). -/
open MeasureTheory Set Filter Topology Real Bio.smoluchowski_self_similar_uniqueness
open scoped ENNReal
namespace Smol1
noncomputable section

/-- The weak form with real integrals, for a continuous test function. -/
lemma weak_int {α β : ℝ} {ν : Measure ℝ} (P : WP α β ν) {h : ℝ → ℝ} (hc : Continuous h) (h0 : ∀ x, 0 < x → 0 ≤ h x)
  (i : Integrable (fun x => x ^ 2 * h x) ν) {F : ℝ × ℝ → ℝ} (j : Integrable F (ν.prod ν))
  (e : ∀ y z, 0 < y → 0 < z → y * kernel α β y z * ∫ t in y..y + z, h t = F (y, z)) :
  ∫ x, x ^ 2 * h x ∂ν = ∫ q, F q ∂(ν.prod ν) := by
 have := P.sfin
 have k : ∀ y z, 0 < y → 0 < z → 0 ≤ y * kernel α β y z := fun y z hy hz => by unfold kernel; positivity
 have n : 0 ≤ᵐ[ν.prod ν] F := by
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae P.pos, Measure.quasiMeasurePreserving_snd.ae P.pos] with q hy hz
  rw [Pi.zero_apply, ← e _ _ hy hz]
  exact mul_nonneg (k _ _ hy hz) (intervalIntegral.integral_nonneg (by linarith) fun t ht => h0 t (hy.trans_le ht.1))
 have m : 0 ≤ᵐ[ν] fun x => x ^ 2 * h x := P.pos.mono fun x hx => mul_nonneg (sq_nonneg x) (h0 x hx)
 rw [← ENNReal.ofReal_eq_ofReal_iff (integral_nonneg_of_ae m) (integral_nonneg_of_ae n),
  ofReal_integral_eq_lintegral_ofReal i m, ofReal_integral_eq_lintegral_ofReal j n,
  lintegral_prod _ j.1.aemeasurable.ennreal_ofReal]
 simp only [ENNReal.ofReal_mul (sq_nonneg _)]
 rw [P.weak _ hc.measurable.ennreal_ofReal]
 refine lintegral_congr_ae (P.pos.mono fun y hy => lintegral_congr_ae (P.pos.mono fun z hz => ?_))
 simp only
 rw [← e y z hy hz, ENNReal.ofReal_mul (k y z hy hz), intervalIntegral.integral_of_le (by linarith),
  integral_Ioc_eq_integral_Ioo, ofReal_integral_eq_lintegral_ofReal (hc.integrableOn_Icc.mono_set Ioo_subset_Icc_self)
   ((ae_restrict_iff' measurableSet_Ioo).2 (.of_forall fun t ht => h0 t (hy.trans ht.1)))]

lemma int_two {ν : Measure ℝ} [SFinite ν] {f g u v : ℝ → ℝ} (jf : Integrable f ν) (jg : Integrable g ν) (ju : Integrable u ν)
  (jv : Integrable v ν) : Integrable (fun q : ℝ × ℝ => f q.1 * g q.2 + u q.1 * v q.2) (ν.prod ν) ∧
   ∫ q : ℝ × ℝ, (f q.1 * g q.2 + u q.1 * v q.2) ∂(ν.prod ν) = (∫ x, f x ∂ν) * (∫ x, g x ∂ν) + (∫ x, u x ∂ν) * ∫ x, v x ∂ν :=
 ⟨(jf.mul_prod jg).add (ju.mul_prod jv), by
  rw [integral_add (jf.mul_prod jg) (ju.mul_prod jv), integral_prod_mul, integral_prod_mul]⟩

theorem mom_two {α β : ℝ} {ν : Measure ℝ} (P : WP α β ν) (i : HasMom ν (2:ℝ))
  (ia : HasMom ν (1 + α)) (ib : HasMom ν (1 + β)) :
  Mom ν 2 = 2 * Mom ν (1 + α) * Mom ν (1 + β) := by
 have := P.sfin
 have p := int_two ia ib ib ia
 have w := (weak_int P continuous_const (fun _ _ => zero_le_one) (by simpa [HasMom] using i) p.1 fun y z hy hz => by
  simp only [kernel, rpow_add hy, rpow_add hz, rpow_one, intervalIntegral.integral_const, smul_eq_mul]; ring).trans p.2
 simp only [mul_one] at w
 simp only [Mom, rpow_two]
 rw [w]; ring

theorem mom_three {α β : ℝ} {ν : Measure ℝ} (P : WP α β ν) (i : HasMom ν (3:ℝ))
  (ja : HasMom ν (2 + α)) (jb : HasMom ν (2 + β))
  (ia : HasMom ν (1 + α)) (ib : HasMom ν (1 + β)) :
  Mom ν 3 = 3 / 2 * (Mom ν (2 + α) * Mom ν (1 + β) + Mom ν (2 + β) * Mom ν (1 + α)) := by
 have := P.sfin
 have c : ∀ x : ℝ, x ^ (3:ℝ) = x ^ 2 * x := fun x => by rw [← pow_succ]; exact rpow_natCast x 3
 have p := int_two ja ib jb ia
 have q := int_two ia jb ib ja
 simp only [HasMom, c] at i
 have w := weak_int P continuous_id (fun _ => le_of_lt) i (p.1.add (q.1.const_mul (1 / 2))) fun y z hy hz => by
  simp only [Pi.add_apply, kernel, rpow_add hy, rpow_add hz, rpow_one, rpow_two, id, integral_id]; ring
 rw [integral_add' p.1 (q.1.const_mul _), integral_const_mul, p.2, q.2] at w
 simp only [Mom, c]
 exact w.trans (by ring)

lemma ed_le {v : ℝ} (hv : 0 < v) : 0 ≤ ed v ∧ ed v ≤ v ∧ v * exp (-v) ≤ 1 := by
 have a := ed_pos hv
 have b := k0_le_self v
 have c := exp_pos (-v)
 have d := mul_pos hv c
 unfold ed at a ⊢; unfold k0 at b
 refine ⟨?_, ?_, ?_⟩ <;> linarith

lemma sq_exp {t x : ℝ} (ht : 0 < t) (hx : 0 < x) : 0 ≤ x ^ 2 * (t * exp (-(t * x))) ∧ x ^ 2 * (t * exp (-(t * x))) ≤ x :=
 ⟨by positivity, by linarith [mul_le_mul_of_nonneg_left (ed_le (mul_pos ht hx)).2.2 hx.le]⟩

/-- The weak form for `s e^{-sx}`: `∫ s x² e^{-sx} = (AB)'`. -/
lemma weak_exp {α β : ℝ} {ν : Measure ℝ} (P : WP α β ν) (ia : HasMom ν (1 + α))
  (ib : HasMom ν (1 + β)) {t : ℝ} (ht : 0 < t) :
  ∫ x, x ^ 2 * (t * exp (-(t * x))) ∂ν = Td ν α t * Tr ν β t + Td ν β t * Tr ν α t := by
 have := P.sfin
 have i1 : Integrable (fun x => x) ν := by simpa only [HasMom, rpow_one] using P.i1
 have p := int_two (exp_int P.pos ht.le ia) (ra_tr_int P.pos ht.le ib) (exp_int P.pos ht.le ib) (ra_tr_int P.pos ht.le ia)
 refine (weak_int P (by fun_prop) (fun _ _ => by positivity) (int_le P.pos (by fun_prop) i1 fun x => sq_exp ht) p.1
  fun y z hy hz => ?_).trans p.2
 rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun x => -exp (-(t * x)))
  (fun x _ => ((hasDerivAt_id x).const_mul t).neg.exp.neg.congr_deriv (by simp only [id, Pi.neg_apply]; ring))
  (Continuous.intervalIntegrable (by fun_prop) _ _)]
 simp only [kernel, k0, rpow_add hy, rpow_one, mul_add, neg_add, exp_add]; ring

theorem transform_eq {α β : ℝ} {ν : Measure ℝ} (P : WP α β ν) (ia : HasMom ν (1 + α))
  (ib : HasMom ν (1 + β)) {s : ℝ} (hs : 0 < s) : Ef ν s = Tr ν α s * Tr ν β s := by
 have pos := P.pos
 have i1 : Integrable (fun x => x) ν := by simpa only [HasMom, rpow_one] using P.i1
 have D : ∀ t, 0 < t → HasDerivAt (fun s => Ef ν s - Tr ν α s * Tr ν β s) 0 t := fun t ht => by
  have d := (hasDerivAt_integral_of_dominated_loc_of_deriv_le (F := fun t x => ed (t * x))
   (F' := fun t x => x ^ 2 * (t * exp (-(t * x)))) (Ioi_mem_nhds ht) (.of_forall fun t => (by unfold ed; fun_prop))
   (int_le pos (by unfold ed; fun_prop) (i1.const_mul t) fun x hx => (ed_le (mul_pos ht hx)).imp_right And.left)
   (by fun_prop) (pos.mono fun x hx t (ht : 0 < t) => by rw [Real.norm_of_nonneg (sq_exp ht hx).1]; exact (sq_exp ht hx).2) i1
   (pos.mono fun x hx t _ => by
    have e := (hasDerivAt_id t).mul_const x
    refine (((e.const_add 1).mul e.neg.exp).const_sub 1).congr_deriv ?_
    simp only [id, Pi.neg_apply]; ring)).2
  refine (d.sub ((tr_deriv pos ht ia).mul (tr_deriv pos ht ib))).congr_deriv ?_
  rw [weak_exp P ia ib ht]; ring
 have L : Tendsto (fun s => Ef ν s - Tr ν α s * Tr ν β s) (𝓝[>] 0) (𝓝 (0 - Mom ν (1 + α) * Mom ν (1 + β) * 0 ^ 2)) := by
  refine .sub ?_ ((((tr_lim pos ia).mul (tr_lim pos ib)).mul ((continuous_pow 2).tendsto' 0 _ rfl |>.mono_left nhdsWithin_le_nhds)).congr'
   (by filter_upwards [self_mem_nhdsWithin] with s (hs : 0 < s); field_simp))
  refine (lim_dom pos (f := fun s x => ed (s * x)) (F := fun _ => 0) (fun s => by unfold ed; fun_prop) i1 ?_ fun x _ =>
   (((by unfold ed; fun_prop : Continuous fun s => ed (s * x)).tendsto' 0 0 (by simp [ed])).mono_left nhdsWithin_le_nhds)).trans
   (by rw [integral_zero])
  filter_upwards [Ioc_mem_nhdsGT zero_lt_one] with s hs x hx
  have h := ed_le (mul_pos hs.1 hx)
  exact ⟨h.1, h.2.1.trans (mul_le_of_le_one_left hx.le hs.2)⟩
 have c := tendsto_nhds_unique (tendsto_const_nhds.congr' (by
  filter_upwards [self_mem_nhdsWithin] with t ht
  exact isOpen_Ioi.is_const_of_deriv_eq_zero isPreconnected_Ioi (fun t ht => (D t ht).differentiableAt.differentiableWithinAt)
   (fun t ht => (D t ht).deriv) (mem_Ioi.2 hs) ht)) L
 linarith

end
end Smol1
