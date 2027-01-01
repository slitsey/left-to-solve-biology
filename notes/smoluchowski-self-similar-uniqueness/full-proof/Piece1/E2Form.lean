import Piece1.Frac

/-! Exponentially decaying functions on the line, and the resolvents of `d/dx`. -/
open MeasureTheory Set Filter Topology Real Bio.smoluchowski_self_similar_uniqueness
open scoped ENNReal
namespace Smol1
noncomputable section

lemma lin3 {ν : Measure ℝ} {f g k h : ℝ → ℝ} (a b c : ℝ) (F : Integrable f ν) (G : Integrable g ν)
  (K : Integrable k ν) (e : ∀ x, h x = a * f x + b * g x + c * k x) :
  Integrable h ν ∧ ∫ x, h x ∂ν = a * (∫ x, f x ∂ν) + b * (∫ x, g x ∂ν) + c * ∫ x, k x ∂ν := by
 rw [funext e]
 have j : Integrable (fun x => a * f x + b * g x) ν := (F.const_mul a).add (G.const_mul b)
 exact ⟨j.add (K.const_mul c), by rw [integral_add j (K.const_mul c), integral_add (F.const_mul a) (G.const_mul b),
  integral_const_mul, integral_const_mul, integral_const_mul]⟩

/-- `h` is continuous and `O(e^{cx})`, uniformly for `-b ≤ c ≤ a`. -/
def Bd (a b : ℝ) (h : ℝ → ℝ) : Prop :=
 Continuous h ∧ ∃ C, ∀ c, -b ≤ c → c ≤ a → ∀ x, |h x| ≤ C * exp (c * x)
/-- Causal resolvent of `d/dx + ρ`. -/
def Kc (ρ : ℝ) (h : ℝ → ℝ) (x : ℝ) : ℝ := ∫ u in Ioi 0, exp (-(ρ * u)) * h (x - u)
/-- Anticausal resolvent of `t - d/dx`. -/
def Ac (t : ℝ) (h : ℝ → ℝ) (x : ℝ) : ℝ := ∫ u in Ioi 0, exp (-(t * u)) * h (x + u)

lemma Bd.of {a b C : ℝ} {h : ℝ → ℝ} (c : Continuous h) (A : ∀ x, |h x| ≤ C * exp (a * x))
  (B : ∀ x, |h x| ≤ C * exp (-b * x)) : Bd a b h := by
 have C0 := nonneg_of_mul_nonneg_left ((abs_nonneg _).trans (A 0)) (exp_pos _)
 refine ⟨c, C, fun c h1 h2 x => ?_⟩
 rcases le_total 0 x with hx | hx
 · exact (B x).trans (mul_le_mul_of_nonneg_left (exp_le_exp.2 (mul_le_mul_of_nonneg_right h1 hx)) C0)
 · exact (A x).trans (mul_le_mul_of_nonneg_left (exp_le_exp.2 (mul_le_mul_of_nonpos_right h2 hx)) C0)

lemma Bd.mono {a a' b b' : ℝ} {h : ℝ → ℝ} (H : Bd a b h) (ha : a' ≤ a) (hb : b' ≤ b) : Bd a' b' h :=
 ⟨H.1, H.2.imp fun _ hC c h1 h2 => hC c (by linarith) (h2.trans ha)⟩

lemma Bd.bdd {a b : ℝ} {h : ℝ → ℝ} (H : Bd a b h) (ha : 0 ≤ a) (hb : 0 ≤ b) : ∃ C, ∀ x, ‖h x‖ ≤ C :=
 H.2.imp fun _ hC x => by simpa using hC 0 (by linarith) ha x

lemma Bd.int {a b : ℝ} {h : ℝ → ℝ} (H : Bd a b h) (ha : 0 < a) (hb : 0 < b) : Integrable h := by
 obtain ⟨c, C, hC⟩ := H
 rw [← integrableOn_univ, ← Iic_union_Ioi (a := (0:ℝ))]
 exact IntegrableOn.union (((integrableOn_exp_mul_Iic ha 0).const_mul C).mono' c.aestronglyMeasurable
  (.of_forall (hC a (by linarith) le_rfl))) (((integrableOn_exp_mul_Ioi (neg_neg_of_pos hb) 0).const_mul C).mono'
  c.aestronglyMeasurable (.of_forall (hC (-b) le_rfl (by linarith))))

lemma Bd.intMul {a b c d : ℝ} {h g : ℝ → ℝ} (H : Bd a b h) (G : Bd c d g) (ha : 0 < a) (hb : 0 < b)
  (hc : 0 ≤ c) (hd : 0 ≤ d) : Integrable (fun x => h x * g x) := by
 obtain ⟨C, hC⟩ := G.bdd hc hd
 exact (H.int ha hb).mul_bdd G.1.aestronglyMeasurable (.of_forall hC)

lemma Bd.cmul {a b : ℝ} {h : ℝ → ℝ} (H : Bd a b h) (c : ℝ) : Bd a b (fun x => c * h x) := by
 obtain ⟨m, C, hC⟩ := H
 refine ⟨continuous_const.mul m, |c| * C, fun d h1 h2 x => ?_⟩
 rw [abs_mul, mul_assoc]
 exact mul_le_mul_of_nonneg_left (hC d h1 h2 x) (abs_nonneg _)

lemma Bd.sub {a b : ℝ} {h g : ℝ → ℝ} (H : Bd a b h) (G : Bd a b g) : Bd a b (fun x => h x - g x) := by
 obtain ⟨m, C, hC⟩ := H
 obtain ⟨n, D, hD⟩ := G
 exact ⟨m.sub n, C + D, fun d h1 h2 x =>
  (abs_sub _ _).trans ((add_le_add (hC d h1 h2 x) (hD d h1 h2 x)).trans_eq (by ring))⟩

lemma Bd.expMul {a b : ℝ} {h : ℝ → ℝ} (H : Bd a b h) (r : ℝ) : Bd (a + r) (b - r) (fun x => exp (r * x) * h x) := by
 obtain ⟨m, C, hC⟩ := H
 refine ⟨(by fun_prop : Continuous fun x => exp (r * x)).mul m, C, fun c h1 h2 x => ?_⟩
 rw [abs_mul, abs_exp]
 refine (mul_le_mul_of_nonneg_left (hC (c - r) (by linarith) (by linarith) x) (exp_pos _).le).trans_eq ?_
 rw [mul_left_comm, ← exp_add]; congr 2; ring

lemma exp_int_Ioi {c : ℝ} (hc : 0 < c) :
  IntegrableOn (fun u => exp (-(c * u))) (Ioi 0) ∧ ∫ u in Ioi 0, exp (-(c * u)) = 1 / c := by
 simp only [← neg_mul]
 exact ⟨integrableOn_exp_mul_Ioi (neg_neg_of_pos hc) 0, by
  rw [integral_exp_mul_Ioi (neg_neg_of_pos hc), mul_zero, exp_zero, neg_div_neg_eq]⟩

lemma Iic_deriv {F : ℝ → ℝ} (Fc : Continuous F) (Fi : ∀ x, IntegrableOn F (Iic x)) (x : ℝ) :
  HasDerivAt (fun z => ∫ y in Iic z, F y) (F x) x := by
 have e : (fun z => ∫ y in Iic z, F y) = fun z => (∫ y in Iic (0:ℝ), F y) + ∫ y in (0:ℝ)..z, F y :=
  funext fun z => by rw [← intervalIntegral.integral_Iic_sub_Iic (Fi 0) (Fi z)]; ring
 rw [e]
 exact ((Fc.integral_hasStrictDerivAt 0 x).hasDerivAt).const_add _

/-- `K_ρ h` decays like `h`, and `(K_ρ h)' = h - ρ K_ρ h`. -/
lemma Kc_bd {a b ρ : ℝ} {h : ℝ → ℝ} (H : Bd a b h) (hab : -b ≤ a) (hρ : b < ρ) :
  Bd a b (Kc ρ h) ∧ ∀ x, HasDerivAt (Kc ρ h) (h x - ρ * Kc ρ h x) x := by
 obtain ⟨m, C, hC⟩ := H
 have C0 := nonneg_of_mul_nonneg_left ((abs_nonneg _).trans (hC a hab le_rfl 0)) (exp_pos _)
 set F : ℝ → ℝ := fun y => exp (ρ * y) * h y with hF
 have Fc : Continuous F := (by fun_prop : Continuous fun y => exp (ρ * y)).mul m
 have eK : Kc ρ h = fun x => exp (-(ρ * x)) * ∫ y in Iic x, F y := funext fun x => by
  have := integral_comp_neg_Iic x fun z => F (-z)
  simp only [neg_neg] at this
  rw [this, ← int_shift, Kc, ← integral_const_mul]
  refine integral_congr_ae (.of_forall fun u => ?_)
  simp only [hF]
  rw [show -(-x + u) = x - u by ring, ← mul_assoc, ← exp_add]; congr 2; ring
 have dK : ∀ x, HasDerivAt (Kc ρ h) (h x - ρ * Kc ρ h x) x := fun x => by
  have d := Iic_deriv Fc (fun x => ((integrableOn_exp_mul_Iic (sub_pos.2 hρ) x).const_mul C).mono'
   Fc.aestronglyMeasurable (.of_forall fun y => by
    rw [norm_mul, norm_of_nonneg (exp_pos _).le]
    refine (mul_le_mul_of_nonneg_left (hC (-b) le_rfl hab y) (exp_pos _).le).trans_eq ?_
    rw [mul_left_comm, ← exp_add]; congr 2; ring)) x
  rw [eK]
  refine ((((hasDerivAt_id x).const_mul ρ).neg.exp).mul d).congr_deriv ?_
  have : exp (-(ρ * x)) * exp (ρ * x) = 1 := by rw [← exp_add, neg_add_cancel, exp_zero]
  simp only [id, Pi.neg_apply, hF]
  linear_combination h x * this
 refine ⟨⟨continuous_iff_continuousAt.2 fun x => (dK x).continuousAt, C * ∫ u in Ioi 0, exp (-((ρ - b) * u)),
  fun c h1 h2 x => ?_⟩, dK⟩
 have n := norm_integral_le_of_norm_le (f := fun u => exp (-(ρ * u)) * h (x - u))
  ((exp_int_Ioi (sub_pos.2 hρ)).1.const_mul (C * exp (c * x)))
  (ae_Ioi fun u (hu : 0 < u) => ?_)
 · rw [integral_const_mul] at n; exact n.trans_eq (by ring)
 rw [norm_mul, norm_of_nonneg (exp_pos _).le]
 refine (mul_le_mul_of_nonneg_left (hC c h1 h2 (x - u)) (exp_pos _).le).trans ?_
 rw [mul_left_comm, mul_assoc C, ← exp_add, ← exp_add]
 refine mul_le_mul_of_nonneg_left (exp_le_exp.2 ?_) C0
 linear_combination mul_le_mul_of_nonneg_right h1 hu.le

lemma Ac_bd {a b t : ℝ} {h : ℝ → ℝ} (H : Bd a b h) (hab : -b ≤ a) (ht : a < t) :
  Bd a b (Ac t h) ∧ ∀ x, HasDerivAt (Ac t h) (t * Ac t h x - h x) x := by
 have neg : ∀ {a b : ℝ} {h : ℝ → ℝ}, Bd a b h → Bd b a fun y => h (-y) := fun ⟨m, C, hC⟩ =>
  ⟨m.comp continuous_neg, C, fun c h1 h2 x => by simpa using hC (-c) (neg_le_neg h2) (by linarith) (-x)⟩
 have e : Ac t h = fun x => Kc t (fun y => h (-y)) (-x) := funext fun x => by
  unfold Ac Kc
  congr 1; funext u; congr 2; ring
 obtain ⟨B, d⟩ := Kc_bd (neg H) (by linarith) ht
 rw [e]
 exact ⟨neg B, fun x => ((d (-x)).comp x (hasDerivAt_neg x)).congr_deriv (by rw [neg_neg]; ring)⟩

/-- Conjugation by an exponential shifts the resolvents. -/
lemma res_exp (c ρ : ℝ) (h : ℝ → ℝ) (x : ℝ) : Kc ρ (fun y => exp (c * y) * h y) x = exp (c * x) * Kc (ρ + c) h x ∧
  Ac ρ (fun y => exp (c * y) * h y) x = exp (c * x) * Ac (ρ - c) h x := by
 unfold Kc Ac
 constructor <;> rw [← integral_const_mul] <;> refine integral_congr_ae (.of_forall fun u => ?_) <;>
  simp only [← mul_assoc, ← exp_add] <;> congr 2 <;> ring

/-- `∫ h h' = 0`. -/
lemma int_self_deriv {a b c d : ℝ} {h h' : ℝ → ℝ} (H : Bd a b h) (H' : Bd c d h') (ha : 0 < a)
  (hb : 0 < b) (hc : 0 ≤ c) (hd : 0 ≤ d) (D : ∀ x, HasDerivAt h (h' x) x) : ∫ x, h x * h' x = 0 := by
 have i := H.intMul H' ha hb hc hd
 have := integral_mul_deriv_eq_deriv_mul_of_integrable (fun x _ => D x) (fun x _ => D x) i (i.congr (.of_forall fun x => mul_comm _ _))
  (H.intMul H ha hb ha.le hb.le)
 simp only [mul_comm (h' _)] at this
 linarith

/-- `z' = c z + e y` gives `e ∫ y z = -c ∫ z²`. -/
lemma Bd.quad {a b c e : ℝ} {y z : ℝ → ℝ} (Y : Bd a b y) (Z : Bd a b z) (ha : 0 < a) (hb : 0 < b)
  (d : ∀ x, HasDerivAt z (c * z x + e * y x) x) :
  Integrable (fun x => y x * z x) ∧ e * ∫ x, y x * z x = -(c * ∫ x, z x * z x) ∧
   0 ≤ ∫ x, z x * z x := by
 have i := Y.intMul Z ha hb ha.le hb.le
 have h := (lin3 c e 0 (Z.intMul Z ha hb ha.le hb.le) i i fun x => by ring).2.symm.trans (int_self_deriv Z
  ((Z.cmul c).sub (Y.cmul (-e))) ha hb ha.le hb.le fun x => (d x).congr_deriv (by ring))
 exact ⟨i, by linarith, integral_nonneg fun x => mul_self_nonneg _⟩

lemma zero_of_int {f g : ℝ → ℝ} (c : Continuous f) (n : ∀ x, 0 ≤ g x) (i : Integrable g) (h : ∫ x, g x ≤ 0)
  (z : ∀ x, g x = 0 → f x = 0) (x : ℝ) : f x = 0 :=
 congrFun ((c.ae_eq_iff_eq volume continuous_const).1 (((integral_eq_zero_iff_of_nonneg n i).1
  (h.antisymm (integral_nonneg n))).mono z)) x

/-- `T(x) = ∫_x^∞ h`; it decays at both ends if `∫ h = 0`. -/
lemma Bd.tail {a b : ℝ} {h : ℝ → ℝ} (H : Bd a b h) (ha : 0 < a) (hb : 0 < b) :
  (∀ x, HasDerivAt (fun x => ∫ y in Ioi x, h y) (-h x) x) ∧ (∀ x, ‖∫ y in Ioi x, h y‖ ≤ ∫ y, ‖h y‖) ∧
   (∫ x, h x = 0 → Bd a b fun x => ∫ y in Ioi x, h y) := by
 have i := H.int ha hb
 have t : ∀ x, ∫ y in Ioi x, h y = (∫ y, h y) - ∫ y in Iic x, h y := fun x => by
  rw [← intervalIntegral.integral_Iic_add_Ioi (b := x) i.integrableOn i.integrableOn, add_sub_cancel_left]
 have d : ∀ x, HasDerivAt (fun x => ∫ y in Ioi x, h y) (-h x) x := fun x => by
  rw [funext t]; exact (Iic_deriv H.1 (fun _ => i.integrableOn) x).const_sub _
 refine ⟨d, fun x => (norm_integral_le_integral_norm _).trans
  (setIntegral_le_integral i.norm (.of_forall fun _ => norm_nonneg _)), fun h0 => ?_⟩
 obtain ⟨_, C, hC⟩ := H
 have C0 := nonneg_of_mul_nonneg_left ((abs_nonneg _).trans (hC a (by linarith) le_rfl 0)) (exp_pos _)
 have A := div_nonneg C0 ha.le
 have B := div_nonneg C0 hb.le
 refine .of (C := C / a + C / b) (continuous_iff_continuousAt.2 fun x => (d x).continuousAt) (fun x => ?_) fun x => ?_
 · rw [t, h0, zero_sub, abs_neg, ← norm_eq_abs]
   refine (norm_integral_le_of_norm_le ((integrableOn_exp_mul_Iic ha x).const_mul C)
    (.of_forall (hC a (by linarith) le_rfl))).trans ?_
   rw [integral_const_mul, integral_exp_mul_Iic ha]
   linear_combination mul_nonneg B (exp_pos (a * x)).le
 · rw [← norm_eq_abs]
   refine (norm_integral_le_of_norm_le ((integrableOn_exp_mul_Ioi (neg_neg_of_pos hb) x).const_mul C)
    (.of_forall (hC (-b) le_rfl (by linarith)))).trans ?_
   rw [integral_const_mul, integral_exp_mul_Ioi (neg_neg_of_pos hb), neg_div_neg_eq]
   linear_combination mul_nonneg A (exp_pos (-b * x)).le

/-- Fubini for `∫ f(x) ∫ w(y) g(x+y)`. -/
lemma pair_swap {f g w : ℝ → ℝ} {C : ℝ} (fi : Integrable f) (gc : Continuous g) (gb : ∀ x, ‖g x‖ ≤ C)
  (wi : IntegrableOn w (Ioi 0)) : Integrable (fun x => f x * ∫ y in Ioi 0, w y * g (x + y)) ∧
   ∫ x, f x * ∫ y in Ioi 0, w y * g (x + y) = ∫ y in Ioi 0, w y * ∫ x, f x * g (x + y) := by
 have i : Integrable (Function.uncurry fun x y => f x * (w y * g (x + y))) (volume.prod (volume.restrict (Ioi 0))) :=
  ((fi.mul_prod wi).mul_bdd (g := fun z => g (z.1 + z.2)) (c := C) (by fun_prop) (.of_forall fun _ => gb _)).congr
   (.of_forall fun z => mul_assoc _ _ _)
 have h := integral_integral_swap i
 have j := i.integral_prod_left
 simp only [Function.uncurry_apply_pair, integral_const_mul] at h j
 refine ⟨j, h.trans (integral_congr_ae (.of_forall fun y => ?_))⟩
 simp only [← integral_const_mul, mul_left_comm (w y)]

/-- The correlation of `f` and `g` is continuous and bounded. -/
lemma en_corr {f g : ℝ → ℝ} {C : ℝ} (fi : Integrable f) (gc : Continuous g) (gb : ∀ x, ‖g x‖ ≤ C) :
  Continuous (fun y => ∫ x, f x * g (x + y)) ∧ ∀ y, ‖∫ x, f x * g (x + y)‖ ≤ ∫ x, ‖f x‖ * C := by
 have h : ∀ y, ∀ᵐ x, ‖f x * g (x + y)‖ ≤ ‖f x‖ * C := fun y => .of_forall fun x => by
  rw [norm_mul]; exact mul_le_mul_of_nonneg_left (gb _) (norm_nonneg _)
 exact ⟨continuous_of_dominated (fun y => fi.aestronglyMeasurable.mul (by fun_prop)) h (fi.norm.mul_const C)
  (.of_forall fun x => by fun_prop), fun y => norm_integral_le_of_norm_le (fi.norm.mul_const C) (h y)⟩

end
end Smol1
