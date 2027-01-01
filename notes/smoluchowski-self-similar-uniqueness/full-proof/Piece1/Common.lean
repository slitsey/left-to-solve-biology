import Piece1.Moments
import Piece1.Frac
import Piece1.E2Defs

/-! Integrals over measures on `(0,∞)`: domination, limits, the transforms `Tr` and their derivatives. -/
open MeasureTheory Set Filter Topology Real Bio.smoluchowski_self_similar_uniqueness
open scoped ENNReal
namespace Smol1
noncomputable section

lemma int_le {ν : Measure ℝ} (pos : ∀ᵐ x ∂ν, 0 < x) {f g : ℝ → ℝ} (m : Measurable f) (i : Integrable g ν)
  (h : ∀ x, 0 < x → 0 ≤ f x ∧ f x ≤ g x) : Integrable f ν :=
 i.mono' m.aestronglyMeasurable (pos.mono fun x hx => by
  rw [Real.norm_of_nonneg (h x hx).1]; exact (h x hx).2)

lemma lim_dom {ν : Measure ℝ} (pos : ∀ᵐ x ∂ν, 0 < x) {l : Filter ℝ} [l.IsCountablyGenerated]
  {f : ℝ → ℝ → ℝ} {g F : ℝ → ℝ} (m : ∀ t, Measurable (f t)) (i : Integrable g ν)
  (h : ∀ᶠ t in l, ∀ x, 0 < x → 0 ≤ f t x ∧ f t x ≤ g x)
  (L : ∀ x, 0 < x → Tendsto (fun t => f t x) l (𝓝 (F x))) :
  Tendsto (fun t => ∫ x, f t x ∂ν) l (𝓝 (∫ x, F x ∂ν)) :=
 tendsto_integral_filter_of_dominated_convergence g (.of_forall fun t => (m t).aestronglyMeasurable)
  (h.mono fun t h => pos.mono fun x hx => by
   rw [Real.norm_of_nonneg (h x hx).1]; exact (h x hx).2) i (pos.mono L)

lemma mono_of {f f' : ℝ → ℝ} (h : ∀ t, 0 < t → HasDerivAt f (f' t) t) (n : ∀ t, 0 < t → 0 ≤ f' t) :
  MonotoneOn f (Ioi 0) :=
 monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ioi 0) (fun t ht => (h t ht).continuousAt.continuousWithinAt)
  (fun t ht => (h t (interior_subset ht)).hasDerivWithinAt) fun t ht => n t (interior_subset ht)

lemma exp_int {ν : Measure ℝ} (pos : ∀ᵐ x ∂ν, 0 < x) {p s : ℝ} (hs : 0 ≤ s)
  (i : HasMom ν p) : Integrable (fun x => x ^ p * exp (-(s * x))) ν :=
 int_le pos (by fun_prop) i fun x hx => ⟨by positivity, mul_le_of_le_one_right (by positivity)
  (exp_le_one_iff.2 (neg_nonpos.2 (mul_nonneg hs hx.le)))⟩

lemma ra_tr_int {ν : Measure ℝ} (pos : ∀ᵐ x ∂ν, 0 < x) {p s : ℝ} (hs : 0 ≤ s)
  (i : HasMom ν (1 + p)) : Integrable (fun x => k0 (s * x) * x ^ p) ν :=
 int_le pos (by unfold k0; fun_prop) (i.const_mul s) fun x hx => by
  have h := k0_nonneg (mul_nonneg hs hx.le)
  refine ⟨by positivity, ?_⟩
  rw [rpow_add hx, rpow_one, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right (k0_le_self _) (by positivity)

lemma ra_tr_pos {α β p s : ℝ} {μ : Measure ℝ} (P : WP α β μ) (hs : 0 < s)
  (i : HasMom μ (1 + p)) : 0 < Tr μ p s :=
 ra_int_pos P (ra_tr_int P.pos hs.le i) fun _ hx =>
  mul_pos (k0_pos (mul_pos hs hx)) (rpow_pos_of_pos hx _)

lemma tr_deriv {ν : Measure ℝ} (pos : ∀ᵐ x ∂ν, 0 < x) {p s : ℝ} (hs : 0 < s)
  (i : HasMom ν (1 + p)) : HasDerivAt (Tr ν p) (Td ν p s) s := by
 refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (bound := fun x => x ^ (1 + p))
  (F := fun t x => k0 (t * x) * x ^ p) (F' := fun t x => x ^ (1 + p) * exp (-(t * x)))
  (Ioi_mem_nhds hs) (.of_forall fun t => (by unfold k0; fun_prop)) (ra_tr_int pos hs.le i)
  (by fun_prop) (pos.mono fun x hx t (ht : 0 < t) => ?_) i (pos.mono fun x hx t _ => ?_)).2
 · rw [Real.norm_of_nonneg (by positivity)]
   exact mul_le_of_le_one_right (by positivity) (exp_le_one_iff.2 (neg_nonpos.2 (mul_pos ht hx).le))
 · refine ((((hasDerivAt_id t).mul_const x).neg.exp.const_sub 1).mul_const (x ^ p)).congr_deriv ?_
   simp only [id, Pi.neg_apply]
   rw [rpow_add hx, rpow_one]; ring

lemma tr_lim {ν : Measure ℝ} (pos : ∀ᵐ x ∂ν, 0 < x) {p : ℝ} (i : HasMom ν (1 + p)) :
  Tendsto (fun s => Tr ν p s / s) (𝓝[>] 0) (𝓝 (Mom ν (1 + p))) := by
 refine (lim_dom pos (f := fun s x => k0 (s * x) * x ^ p / s) (fun s => by unfold k0; fun_prop) i ?_
  fun x hx => ?_).congr fun s => integral_div _ _
 · filter_upwards [self_mem_nhdsWithin] with s (hs : 0 < s) x hx
   have h := k0_nonneg (mul_pos hs hx).le
   refine ⟨by positivity, (div_le_iff₀ hs).2 ?_⟩
   rw [rpow_add hx, rpow_one]
   exact (mul_le_mul_of_nonneg_right (k0_le_self _) (by positivity)).trans_eq (by ring)
 · have d : HasDerivAt (fun s => k0 (s * x)) x 0 :=
    (((hasDerivAt_id (0:ℝ)).mul_const x).neg.exp.const_sub 1).congr_deriv (by simp)
   rw [rpow_add hx, rpow_one]
   refine (d.tendsto_slope_zero_right.mul_const (x ^ p)).congr fun s => ?_
   simp only [zero_add, zero_mul, k0_zero, sub_zero, smul_eq_mul]
   ring

/-- `1 - (1+v)e^{-v}`. -/
def ed (v : ℝ) : ℝ := 1 - (1 + v) * exp (-v)

lemma ed_pos {v : ℝ} (hv : 0 < v) : 0 < ed v := by
 have := mul_lt_mul_of_pos_right (add_one_lt_exp hv.ne') (exp_pos (-v))
 rw [← exp_add, add_neg_cancel, exp_zero] at this
 unfold ed; linarith

lemma k1_pos {v : ℝ} (hv : 0 < v) : 0 < k1 v := by
 have := add_one_lt_exp (neg_ne_zero.2 hv.ne')
 unfold k1; linarith

lemma k1_le {v : ℝ} (hv : 0 ≤ v) : k1 v ≤ v ^ 2 / 2 := by
 have a := quadratic_le_exp_of_nonneg hv
 have b : exp (-v) ≤ 1 - v + v ^ 2 / 2 := by
  rw [exp_neg, inv_le_iff_one_le_mul₀ (exp_pos v)]
  have := mul_le_mul_of_nonneg_left a (show 0 ≤ 1 - v + v ^ 2 / 2 by nlinarith [sq_nonneg (v - 1)])
  nlinarith [sq_nonneg (v ^ 2)]
 unfold k1; linarith

lemma k1_int {ν : Measure ℝ} (pos : ∀ᵐ x ∂ν, 0 < x) {p s : ℝ} (hs : 0 < s)
  (i : HasMom ν (1 + p)) : Integrable (fun x => k1 (s * x) * x ^ p) ν ∧
   ∫ x, k1 (s * x) * x ^ p ∂ν = s * Mom ν (1 + p) - Tr ν p s := by
 have e : (fun x => s * x ^ (1 + p) - k0 (s * x) * x ^ p) =ᵐ[ν] fun x => k1 (s * x) * x ^ p :=
  pos.mono fun x hx => by simp only [rpow_add hx, rpow_one, k1, k0]; ring
 have j := ra_tr_int pos hs.le i
 refine ⟨((i.const_mul s).sub j).congr e, ?_⟩
 rw [← integral_congr_ae e, integral_sub (i.const_mul s) j, integral_const_mul]; rfl

lemma ed_int {ν : Measure ℝ} (pos : ∀ᵐ x ∂ν, 0 < x) {p s : ℝ} (hs : 0 < s)
  (i : HasMom ν (1 + p)) : Integrable (fun x => ed (s * x) * x ^ p) ν ∧
   ∫ x, ed (s * x) * x ^ p ∂ν = Tr ν p s - s * Td ν p s := by
 have e : (fun x => k0 (s * x) * x ^ p - s * (x ^ (1 + p) * exp (-(s * x)))) =ᵐ[ν]
   fun x => ed (s * x) * x ^ p :=
  pos.mono fun x hx => by simp only [rpow_add hx, rpow_one, ed, k0]; ring
 have j := ra_tr_int pos hs.le i
 have k := (exp_int pos hs.le i).const_mul s
 refine ⟨(j.sub k).congr e, ?_⟩
 rw [← integral_congr_ae e, integral_sub j k, integral_const_mul]; rfl

lemma int_wd {μ : Measure ℝ} {φ : ℝ → ℝ} (m : Measurable φ) (n : ∀ᵐ x ∂μ, 0 ≤ φ x) (f : ℝ → ℝ) :
  (∫ x, f x ∂(μ.withDensity fun x => ENNReal.ofReal (φ x))) = ∫ x, φ x * f x ∂μ ∧
   (Integrable f (μ.withDensity fun x => ENNReal.ofReal (φ x)) ↔ Integrable (fun x => φ x * f x) μ) := by
 have e : (fun x => (ENNReal.ofReal (φ x)).toReal • f x) =ᵐ[μ] fun x => φ x * f x :=
  n.mono fun x hx => by simp only [ENNReal.toReal_ofReal hx, smul_eq_mul]
 have lt : ∀ᵐ x ∂μ, ENNReal.ofReal (φ x) < ∞ := .of_forall fun _ => ENNReal.ofReal_lt_top
 exact ⟨(integral_withDensity_eq_integral_toReal_smul m.ennreal_ofReal lt f).trans (integral_congr_ae e),
  (integrable_withDensity_iff_integrable_smul' m.ennreal_ofReal lt).trans (integrable_congr e)⟩

/-- Chebyshev: `u` increases and `v` decreases, weight `w`. -/
lemma cheb {ν : Measure ℝ} [SFinite ν] (pos : ∀ᵐ x ∂ν, 0 < x) {f w a b u v : ℝ → ℝ}
  (jf : Integrable f ν) (jw : Integrable w ν) (ja : Integrable a ν) (jb : Integrable b ν)
  (e : ∀ x, 0 < x → 0 ≤ w x ∧ a x = w x * u x ∧ b x = w x * v x ∧ f x = w x * (u x * v x))
  (h : ∀ x y, 0 < x → x ≤ y → u x ≤ u y ∧ v y ≤ v x) :
  (∫ x, f x ∂ν) * (∫ x, w x ∂ν) ≤ (∫ x, a x ∂ν) * (∫ x, b x ∂ν) := by
 have p := (ja.mul_prod jb).add (jb.mul_prod ja)
 have q := (jf.mul_prod jw).add (jw.mul_prod jf)
 have nn : 0 ≤ ∫ z, (a z.1 * b z.2 + b z.1 * a z.2) - (f z.1 * w z.2 + w z.1 * f z.2) ∂(ν.prod ν) := by
  refine integral_nonneg_of_ae ?_
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae pos, Measure.quasiMeasurePreserving_snd.ae pos]
   with z h1 h2
  obtain ⟨w1, a1, b1, f1⟩ := e _ h1
  obtain ⟨w2, a2, b2, f2⟩ := e _ h2
  have k : 0 ≤ (u z.2 - u z.1) * (v z.1 - v z.2) := by
   rcases le_total z.1 z.2 with c | c
   · exact mul_nonneg (sub_nonneg.2 (h _ _ h1 c).1) (sub_nonneg.2 (h _ _ h1 c).2)
   · linarith [mul_nonneg (sub_nonneg.2 (h _ _ h2 c).1) (sub_nonneg.2 (h _ _ h2 c).2)]
  simp only [Pi.zero_apply]
  rw [a1, b1, f1, a2, b2, f2]
  linarith [mul_nonneg (mul_nonneg w1 w2) k]
 have e := integral_sub p q
 simp only [Pi.add_apply] at e
 rw [e, integral_add (ja.mul_prod jb) (jb.mul_prod ja), integral_add (jf.mul_prod jw) (jw.mul_prod jf),
  integral_prod_mul, integral_prod_mul, integral_prod_mul, integral_prod_mul] at nn
 linarith

end
end Smol1
