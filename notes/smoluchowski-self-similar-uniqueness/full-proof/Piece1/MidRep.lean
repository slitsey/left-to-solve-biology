import Piece1.JForm

/-! The range `0 ≤ α - β ≤ 1/2`: the profile in the variable `x = log s`, and `Tr α` as a functional of `Tr β`
(paper proof: `notes/MID.md`). -/
open MeasureTheory Set Filter Topology Real Bio.smoluchowski_self_similar_uniqueness
open scoped ENNReal
namespace Smol1
noncomputable section

/-- `(1 - e^{-t})/t`. -/
def kq (t : ℝ) : ℝ := k0 t / t

lemma kq_bd {t : ℝ} (h : 0 < t) : 0 ≤ kq t ∧ kq t ≤ 1 ∧ 1 - kq t ≤ t ∧ ∀ m : ℝ, 0 ≤ m → m ≤ 1 → kq t ≤ t ^ (m - 1) := by
 refine ⟨div_nonneg (k0_nonneg h.le) h.le, (div_le_one h).2 (k0_le_self t), ?_, fun m a b => ?_⟩
 · rw [kq, one_sub_div h.ne', div_le_iff₀ h]
   have := k1_le h.le
   unfold k1 at this; unfold k0; linarith [sq_nonneg t]
 · rw [rpow_sub_one h.ne']; exact div_le_div_of_nonneg_right (k0_le_rpow h a b) h.le

/-- `kq` decreases, `t kq(t)` increases and is concave. -/
lemma kq_shift {t u : ℝ} (h : 0 < t) (u0 : 0 < u) (u1 : u ≤ 1) :
  kq t ≤ kq (u * t) ∧ u * kq (u * t) ≤ kq t ∧ u * (kq (u * (u * t)) - kq (u * t)) ≤ kq (u * t) - kq t := by
 have f : ∀ y z, exp (-y) * (1 + (y - z)) ≤ exp (-z) := fun y z => by
  have := mul_le_mul_of_nonneg_left (add_one_le_exp (y - z)) (exp_pos (-y)).le
  rw [← exp_add, show -y + (y - z) = -z by ring] at this; linarith
 have p := mul_pos u0 h
 have e : ∀ y, kq y = k0 y / y := fun _ => rfl
 refine ⟨?_, ?_, ?_⟩
 · rw [e, e, div_le_div_iff₀ h p]
   have a := f (u * t) t
   have b := f (u * t) 0
   rw [neg_zero, exp_zero] at b
   unfold k0
   linear_combination t * (u * a + (1 - u) * b)
 · rw [e, e, mul_div_assoc', mul_div_mul_left _ _ u0.ne']
   exact div_le_div_of_nonneg_right (k0_mono (mul_le_of_le_one_left h.le u1)) h.le
 · have a := f (u * t) (u * (u * t))
   have b := f (u * t) t
   rw [e, e, e, ← sub_nonneg, show k0 (u * t) / (u * t) - k0 t / t - u * (k0 (u * (u * t)) / (u * (u * t)) - k0 (u * t) / (u * t))
    = ((1 + u) * k0 (u * t) - k0 (u * (u * t)) - u * k0 t) / (u * t) by field_simp; ring]
   refine div_nonneg ?_ p.le
   unfold k0
   linear_combination a + u * b

/-- `v(x) = Tr_β(e^x)/e^x`. -/
def qv (ρ : Measure ℝ) (β x : ℝ) : ℝ := Tr ρ β (exp x) / exp x

lemma qv_facts {ρ : Measure ℝ} {β m : ℝ} (pos : ∀ᵐ x ∂ρ, 0 < x) (i1 : HasMom ρ (1 + β))
  (i2 : HasMom ρ (2 + β)) (m0 : 0 ≤ m) (m1 : m ≤ 1) (im : HasMom ρ (β + m)) :
  Continuous (qv ρ β) ∧ ∀ x, 0 ≤ qv ρ β x ∧ qv ρ β x ≤ Mom ρ (1 + β) ∧ Mom ρ (1 + β) - qv ρ β x ≤ exp x * Mom ρ (2 + β) ∧
   qv ρ β x ≤ exp ((m - 1) * x) * Mom ρ (β + m) ∧ ∀ w, 0 < w → qv ρ β (x + w) ≤ qv ρ β x ∧
   exp (-w) * qv ρ β x ≤ qv ρ β (x + w) ∧ exp (-w) * (qv ρ β (x - w) - qv ρ β x) ≤ qv ρ β x - qv ρ β (x + w) := by
 have e : ∀ x, Integrable (fun y => kq (exp x * y) * y ^ (1 + β)) ρ ∧ qv ρ β x = ∫ y, kq (exp x * y) * y ^ (1 + β) ∂ρ := fun x => by
  have h : (fun y => k0 (exp x * y) * y ^ β / exp x) =ᵐ[ρ] fun y => kq (exp x * y) * y ^ (1 + β) := pos.mono fun y hy => by
   simp only [kq, rpow_add hy, rpow_one]; field_simp
  exact ⟨((ra_tr_int pos (exp_pos x).le i1).div_const _).congr h, (integral_div _ _).symm.trans (integral_congr_ae h)⟩
 have le : ∀ {f g : ℝ → ℝ}, Integrable f ρ → Integrable g ρ → (∀ y, 0 < y → f y ≤ g y) → ∫ y, f y ∂ρ ≤ ∫ y, g y ∂ρ :=
  fun i j h => integral_mono_ae i j (pos.mono h)
 refine ⟨continuous_iff_continuousAt.2 fun x => ((tr_deriv pos (exp_pos x) i1).continuousAt.comp
  continuous_exp.continuousAt).div continuous_exp.continuousAt (exp_ne_zero x), fun x => ?_⟩
 have b := fun y (hy : 0 < y) => kq_bd (mul_pos (exp_pos x) hy)
 have r := fun y (hy : 0 < y) => rpow_nonneg hy.le (1 + β)
 refine ⟨?_, ?_, ?_, ?_, fun w hw => ?_⟩
 · rw [(e x).2]; exact integral_nonneg_of_ae (pos.mono fun y hy => mul_nonneg (b y hy).1 (r y hy))
 · rw [(e x).2]; exact le (e x).1 i1 fun y hy => mul_le_of_le_one_left (r y hy) (b y hy).2.1
 · rw [(e x).2, Mom, Mom, ← integral_sub i1 (e x).1, ← integral_const_mul]
   refine le (i1.sub (e x).1) (i2.const_mul _) fun y hy => ?_
   have q : y ^ (2 + β) = y * y ^ (1 + β) := by rw [show 2 + β = 1 + (1 + β) by ring, rpow_add hy 1, rpow_one]
   rw [q]; linear_combination mul_le_mul_of_nonneg_right (b y hy).2.2.1 (r y hy)
 · rw [(e x).2, Mom, ← integral_const_mul]
   refine le (e x).1 (im.const_mul _) fun y hy => (mul_le_mul_of_nonneg_right ((b y hy).2.2.2 m m0 m1) (r y hy)).trans_eq ?_
   rw [mul_rpow (exp_pos x).le hy.le, ← exp_mul, mul_comm x, mul_assoc, ← rpow_add hy]; congr 2; ring
 have s : ∀ y : ℝ, 0 < y → _ := fun y hy => kq_shift (mul_pos (exp_pos (x + w)) hy) (exp_pos (-w)) (exp_le_one_iff.2 (neg_nonpos.2 hw.le))
 have e1 : ∀ z y, exp (-w) * (exp z * y) = exp (z - w) * y := fun z y => by rw [← mul_assoc, ← exp_add, neg_add_eq_sub]
 simp only [e1, add_sub_cancel_right] at s
 obtain ⟨i, a⟩ := e x
 obtain ⟨j, c⟩ := e (x + w)
 obtain ⟨k, d⟩ := e (x - w)
 refine ⟨?_, ?_, ?_⟩
 · rw [a, c]; exact le j i fun y hy => mul_le_mul_of_nonneg_right (s y hy).1 (r y hy)
 · rw [a, c, ← integral_const_mul]
   refine le (i.const_mul _) j fun y hy => ?_
   linear_combination mul_le_mul_of_nonneg_right (s y hy).2.1 (r y hy)
 · rw [a, c, d, ← integral_sub k i, ← integral_sub i j, ← integral_const_mul]
   refine le ((k.sub i).const_mul _) (i.sub j) fun y hy => ?_
   linear_combination mul_le_mul_of_nonneg_right (s y hy).2.2 (r y hy)

/-- The kernels `P` and `Q`. -/
def mdP (d w : ℝ) : ℝ := exp (-((1 - d) * w))
def mdQ (d w : ℝ) : ℝ := exp ((1 - d) * w) * ((1 - exp (-w)) ^ (-1 - d) - 1)
/-- The integrand of `T f (x)`. -/
def mdI (d : ℝ) (f : ℝ → ℝ) (x w : ℝ) : ℝ := mdP d w * (f (x - w) - f x) - mdQ d w * (f (x + w) - f x)

lemma mdQ_mul {d w : ℝ} (hw : 0 < w) :
  mdQ d w * (1 - exp (-w)) = exp ((1 - d) * w) * ((1 - exp (-w)) ^ (-d) - 1) + exp (-(d * w)) := by
 have h := rpow_add_one (one_sub_exp_pos hw).ne' (-1 - d)
 have e : exp ((1 - d) * w) * exp (-w) = exp (-(d * w)) := by rw [← exp_add]; congr 1; ring
 rw [show -1 - d + 1 = -d by ring] at h
 rw [mdQ, h, ← e]; ring

/-- `∫ P = ∫ e^{(1-d)w} ((1-e^{-w})^{-d} - 1) dw`. -/
lemma md_PS {d : ℝ} (d0 : 0 < d) (d1 : d < 1) : IntegrableOn (mdP d) (Ioi 0) ∧
  IntegrableOn (fun w => exp ((1 - d) * w) * ((1 - exp (-w)) ^ (-d) - 1)) (Ioi 0) ∧
  ∫ w in Ioi 0, exp ((1 - d) * w) * ((1 - exp (-w)) ^ (-d) - 1) = ∫ w in Ioi 0, mdP d w := by
 have n : 0 < 1 - d := by linarith
 have h := exp_int_Ioi n
 set F : ℝ → ℝ := fun w => exp ((1 - d) * w) * ((1 - exp (-w)) ^ (1 - d) - 1) / (1 - d) with hF
 have c : ContinuousWithinAt F (Ici 0) 0 := (Continuous.div_const ((by fun_prop : Continuous fun w => exp ((1 - d) * w)).mul
  (((by fun_prop : Continuous fun w : ℝ => 1 - exp (-w)).rpow_const fun _ => .inr n.le).sub continuous_const)) _).continuousWithinAt
 have D : ∀ w ∈ Ioi (0:ℝ), HasDerivAt F (exp ((1 - d) * w) * ((1 - exp (-w)) ^ (-d) - 1)) w := fun w hw => by
  have u := one_sub_exp_pos hw
  refine ((((hasDerivAt_id w).const_mul (1 - d)).exp.mul ((((hasDerivAt_neg w).exp.const_sub 1).rpow_const
   (p := 1 - d) (.inl u.ne')).sub_const 1)).div_const (1 - d)).congr_deriv ?_
  have e := rpow_add_one u.ne' (-d)
  rw [show -d + 1 = 1 - d by ring] at e
  simp only [id]
  rw [e, show 1 - d - 1 = -d by ring]; field_simp; ring
 have pos : ∀ w ∈ Ioi (0:ℝ), 0 ≤ exp ((1 - d) * w) * ((1 - exp (-w)) ^ (-d) - 1) := fun w hw =>
  mul_nonneg (exp_pos _).le (sub_nonneg.2 (one_le_rpow_of_pos_of_le_one_of_nonpos (one_sub_exp_pos hw)
   (by linarith [exp_pos (-w)]) (by linarith)))
 have l : Tendsto F atTop (𝓝 0) := by
  have t : Tendsto (fun w => exp (-(d * w)) / (1 - d)) atTop (𝓝 0) := by
   simpa using (tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_id.const_mul_atTop d0)).div_const (1 - d)
  refine squeeze_zero_norm' ((eventually_gt_atTop 0).mono fun w hw => ?_) t
  have u := one_sub_exp_pos hw
  have u1 : 1 - exp (-w) ≤ 1 := by linarith [exp_pos (-w)]
  have a := rpow_le_rpow_of_exponent_ge u u1 (by linarith : 1 - d ≤ 1)
  rw [rpow_one] at a
  rw [norm_div, norm_of_nonneg n.le, norm_mul, norm_of_nonneg (exp_pos _).le, norm_eq_abs,
   abs_of_nonpos (sub_nonpos.2 (rpow_le_one u.le u1 n.le)), show -(d * w) = (1 - d) * w + -w by ring, exp_add]
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (by linarith) (exp_pos _).le) n.le
 refine ⟨h.1, integrableOn_Ioi_deriv_of_nonneg c D pos l, (integral_Ioi_of_hasDerivAt_of_nonneg c D pos l).trans (.trans ?_ h.2.symm)⟩
 simp only [hF, neg_zero, exp_zero, sub_self, zero_rpow n.ne', mul_zero]; ring

/-- `C₀(d) Tr_{β+d}(e^x) = e^{(1-d)x} T v (x)`. -/
lemma md_rep {ρ : Measure ℝ} [SFinite ρ] {β d : ℝ} (pos : ∀ᵐ x ∂ρ, 0 < x) (d0 : 0 < d) (d1 : d < 1)
  (i1 : HasMom ρ (1 + β)) (ia : HasMom ρ (β + d)) (x : ℝ) :
  IntegrableOn (mdI d (qv ρ β) x) (Ioi 0) ∧
   C0 d * Tr ρ (β + d) (exp x) = exp ((1 - d) * x) * ∫ w in Ioi 0, mdI d (qv ρ β) x w := by
 set s := exp x with hs
 have s0 : 0 < s := exp_pos x
 have ek : ∀ y : ℝ, 0 < y → y ^ (β + d) = y ^ β * y ^ d := fun y hy => rpow_add hy _ _
 have ib := exp_int pos s0.le ia
 have T : ∀ z, Tr ρ β (exp z) = exp z * qv ρ β z := fun z => (mul_div_cancel₀ _ (exp_ne_zero z)).symm
 obtain ⟨a, a'⟩ := frac_pos (w := fun y => y ^ β) (hasK_k0 d0 d1) continuous_k0 (fun _ => k0_nonneg) pos (by fun_prop)
  (fun y hy => rpow_nonneg hy.le _) (ia.congr (pos.mono ek))
 obtain ⟨b, b'⟩ := frac_pos (w := fun y => y ^ β * exp (-(s * y))) (hasK_k0 d0 d1) continuous_k0 (fun _ => k0_nonneg) pos
  (by fun_prop) (fun y hy => by positivity) (ib.congr (pos.mono fun y hy => by simp only [ek y hy]; ring))
 have val : C0 d * Tr ρ (β + d) s = C0 d * (∫ y, y ^ β * y ^ d ∂ρ) - C0 d * ∫ y, y ^ β * exp (-(s * y)) * y ^ d ∂ρ := by
  rw [← mul_sub, ← integral_congr_ae (pos.mono ek), ← integral_congr_ae (pos.mono fun y hy =>
   (by rw [ek y hy]; ring : y ^ (β + d) * exp (-(s * y)) = y ^ β * exp (-(s * y)) * y ^ d)), ← integral_sub ia ib]
  congr 1; exact integral_congr_ae (.of_forall fun y => by ring)
 rw [← a', ← b', (exp_line _).2, (exp_sub1 s0 _).2] at val
 replace a := (exp_line _).1.1 a
 replace b := (exp_sub1 s0 _).1.1 b
 obtain ⟨p, q, e⟩ := md_PS d0 d1
 rw [← line_split a x] at val
 have key : ∀ w ∈ Ioi (0:ℝ), mdI d (qv ρ β) x w = exp (-((1 - d) * x)) * (
   1 * (exp (x + w) * ((∫ y, k0 (exp (x + w) * y) * y ^ β ∂ρ) * exp (x + w) ^ (-1 - d)))
    + 1 * (exp (x - w) * ((∫ y, k0 (exp (x - w) * y) * y ^ β ∂ρ) * exp (x - w) ^ (-1 - d)))
    + -1 * (s * exp w * ((∫ y, k0 (s * (exp w - 1) * y) * (y ^ β * exp (-(s * y))) ∂ρ) * (s * (exp w - 1)) ^ (-1 - d))))
   + -qv ρ β x * mdP d w + qv ρ β x * (exp ((1 - d) * w) * ((1 - exp (-w)) ^ (-d) - 1)) := fun w (hw : 0 < w) => by
  have u := one_sub_exp_pos hw
  have t : s * (exp w - 1) = exp (x + w) * (1 - exp (-w)) := by 
   have : exp w * exp (-w) = 1 := by rw [← exp_add, add_neg_cancel, exp_zero]
   rw [exp_add, ← hs]; linear_combination s * this
  have d' : ∫ y, k0 (s * (exp w - 1) * y) * (y ^ β * exp (-(s * y))) ∂ρ = exp (x + w) * qv ρ β (x + w) - s * qv ρ β x := by
   rw [← T, hs, ← T]; refine .trans ?_ (integral_sub (ra_tr_int pos (exp_pos _).le i1) (ra_tr_int pos (exp_pos _).le i1))
   refine integral_congr_ae (.of_forall fun y => ?_)
   have : exp (-(exp (x + w) * y)) = exp (-(exp x * (exp w - 1) * y)) * exp (-(exp x * y)) := by
    rw [← exp_add, exp_add x]; congr 1; ring
   simp only [k0, this]; ring
  have g : ∀ z, ∫ y, k0 (exp z * y) * y ^ β ∂ρ = exp z * qv ρ β z := T
  have h := mdQ_mul (d := d) hw
  rw [g, g, d', t, mul_rpow (exp_pos _).le u.le, ← exp_mul, ← exp_mul, show exp ((1 - d) * w) * ((1 - exp (-w)) ^ (-d) - 1)
   = mdQ d w * (1 - exp (-w)) - exp (-(d * w)) by rw [h]; ring]
  have E1 : exp (-((1 - d) * x)) * (exp (x + w) * exp (x + w) * exp ((x + w) * (-1 - d))) = exp ((1 - d) * w) := by
   rw [← exp_add, ← exp_add, ← exp_add]; congr 1; ring
  have E2 : exp (-((1 - d) * x)) * (exp (x - w) * exp (x - w) * exp ((x - w) * (-1 - d))) = mdP d w := by
   rw [← exp_add, ← exp_add, ← exp_add, mdP]; congr 1; ring
  have E3 : exp (-((1 - d) * x)) * (s * exp w * s * exp ((x + w) * (-1 - d))) = exp (-(d * w)) := by
   rw [hs, ← exp_add, ← exp_add, ← exp_add, ← exp_add]; congr 1; ring
  have E4 : exp ((1 - d) * w) * exp (-w) = exp (-(d * w)) := by rw [← exp_add]; congr 1; ring
  have E5 : s * exp w = exp (x + w) := (exp_add _ _).symm
  rw [mdI, mdQ]
  generalize (1 - exp (-w)) ^ (-1 - d) = K
  rw [← E5] at E1 ⊢
  linear_combination (qv ρ β (x + w) * (K - 1)) * E1 - qv ρ β (x - w) * E2 - K * qv ρ β x * E3 + (K - 1) * qv ρ β x * E4
 obtain ⟨i, e1⟩ := lin3 1 1 (-1) (a.comp_add_left x).integrableOn (a.comp_sub_left x).integrableOn b fun _ => rfl
 obtain ⟨j, e2⟩ := lin3 (exp (-((1 - d) * x))) (-qv ρ β x) (qv ρ β x) i p q fun _ => rfl
 refine ⟨IntegrableOn.congr_fun j (fun w hw => (key w hw).symm) measurableSet_Ioi, ?_⟩
 rw [setIntegral_congr_fun measurableSet_Ioi key, e2, e1, e, val]
 rw [show ∀ E e a b c p q : ℝ, E * (e * (1 * a + 1 * b + -1 * c) + -q * p + q * p) = E * e * (a + b - c) from
  fun _ _ _ _ _ _ _ => by ring, ← exp_add, add_neg_cancel, exp_zero, one_mul]

end
end Smol1
