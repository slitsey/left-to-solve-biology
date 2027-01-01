import Piece1.Defs

/-! Fractional moments of positive measures on `(0,∞)` (Lemma 1.2), and shifts of the half line. -/
open MeasureTheory Set Filter Topology Real Bio.smoluchowski_self_similar_uniqueness
open scoped ENNReal
namespace Smol1
noncomputable section

/-- A property on the half line holds almost everywhere there. -/
lemma ae_Ioi {p : ℝ → Prop} (h : ∀ x, 0 < x → p x) : ∀ᵐ x ∂(volume.restrict (Ioi 0)), p x :=
  (ae_restrict_iff' measurableSet_Ioi).2 (.of_forall h)

def k0 (v : ℝ) : ℝ := 1 - Real.exp (-v)
def k1 (v : ℝ) : ℝ := Real.exp (-v) - 1 + v

lemma continuous_k0 : Continuous k0 := by unfold k0; fun_prop
lemma continuous_k1 : Continuous k1 := by unfold k1; fun_prop
@[simp] lemma k0_zero : k0 0 = 0 := by simp [k0]

lemma k0_nonneg {v : ℝ} (h : 0 ≤ v) : 0 ≤ k0 v :=
  sub_nonneg.2 (Real.exp_le_one_iff.2 (neg_nonpos.2 h))
lemma k0_pos {v : ℝ} (h : 0 < v) : 0 < k0 v :=
  sub_pos.2 (Real.exp_lt_one_iff.2 (neg_neg_of_pos h))
lemma k0_le_one (v : ℝ) : k0 v ≤ 1 := sub_le_self _ (Real.exp_pos _).le
lemma k0_le_self (v : ℝ) : k0 v ≤ v := by
  have := Real.add_one_le_exp (-v); unfold k0; linarith
lemma k0_mono {a b : ℝ} (h : a ≤ b) : k0 a ≤ k0 b :=
  sub_le_sub_left (Real.exp_le_exp.2 (neg_le_neg h)) _

lemma k1_nonneg (v : ℝ) : 0 ≤ k1 v := by
  have := Real.add_one_le_exp (-v); unfold k1; linarith
/-- `HasK k p C`: `∫₀^∞ k(v) v^{-1-p} dv = C`, absolutely convergent. -/
def HasK (k : ℝ → ℝ) (p C : ℝ) : Prop :=
  IntegrableOn (fun v => k v * v ^ (-1 - p)) (Ioi 0) ∧
    ∫ v in Ioi (0:ℝ), k v * v ^ (-1 - p) = C

/-- The scaled kernel integral. -/
lemma hasK_scale {k : ℝ → ℝ} {p C x : ℝ} (h : HasK k p C) (hx : 0 < x) :
    IntegrableOn (fun u => k (u * x) * u ^ (-1 - p)) (Ioi 0) ∧
      ∫ u in Ioi (0:ℝ), k (u * x) * u ^ (-1 - p) = x ^ p * C := by
  obtain ⟨hi, he⟩ := h
  have e : EqOn (fun u => x ^ (1 + p) * (k (u * x) * (u * x) ^ (-1 - p)))
      (fun u => k (u * x) * u ^ (-1 - p)) (Ioi 0) := fun u hu => by
    have := (Real.rpow_pos_of_pos hx (1 + p)).ne'
    simp only [Real.mul_rpow (le_of_lt hu) hx.le]
    rw [show -1 - p = -(1 + p) by ring, Real.rpow_neg hx.le]
    field_simp
  have I : IntegrableOn (fun u => k (u * x) * (u * x) ^ (-1 - p)) (Ioi 0) :=
    (integrableOn_Ioi_comp_mul_right_iff (fun v => k v * v ^ (-1 - p)) 0 hx).2 (by rwa [zero_mul])
  refine ⟨IntegrableOn.congr_fun (I.const_mul (x ^ (1 + p))) e measurableSet_Ioi, ?_⟩
  rw [← setIntegral_congr_fun measurableSet_Ioi e, integral_const_mul,
    integral_comp_mul_right_Ioi (fun v => k v * v ^ (-1 - p)) 0 hx, zero_mul, he, smul_eq_mul,
    Real.rpow_add hx, Real.rpow_one]
  field_simp

lemma int_shift (h : ℝ → ℝ) (w : ℝ) : ∫ u in Ioi 0, h (w + u) = ∫ y in Ioi w, h y := by
  have e := (measurePreserving_add_left volume w).setIntegral_preimage_emb
    (MeasurableEquiv.addLeft w).measurableEmbedding h (Ioi w)
  rwa [show (fun u : ℝ => w + u) ⁻¹' Ioi w = Ioi 0 by ext u; simp] at e

lemma int_shift' {h : ℝ → ℝ} {w : ℝ} (i : IntegrableOn (fun u => h (w + u)) (Ioi 0)) : IntegrableOn h (Ioi w) := by
  refine ((measurePreserving_add_left volume w).integrableOn_comp_preimage
    (MeasurableEquiv.addLeft w).measurableEmbedding).1 ?_
  rwa [show (fun u : ℝ => w + u) ⁻¹' Ioi w = Ioi 0 by ext u; simp]

/-- Fubini's hypothesis for a nonnegative function, one slice at a time. -/
lemma swap_nn {μ ν : Measure ℝ} [SFinite μ] [SFinite ν] {F : ℝ → ℝ → ℝ}
    (Fm : Measurable (Function.uncurry F))
    (h : ∀ᵐ x ∂ν, Integrable (fun u => F u x) μ ∧ ∀ᵐ u ∂μ, 0 ≤ F u x)
    (g : Integrable (fun x => ∫ u, F u x ∂μ) ν) : Integrable (Function.uncurry F) (μ.prod ν) :=
  (integrable_prod_iff' Fm.aestronglyMeasurable).2 ⟨h.mono fun _ h => h.1,
    g.congr (h.mono fun _ h => integral_congr_ae
      (h.2.mono fun _ hu => (Real.norm_of_nonneg hu).symm))⟩

/-- Fractional moments against a weight: Tonelli with the kernel. -/
lemma frac_pos {k w : ℝ → ℝ} {p C : ℝ} {ρ : Measure ℝ} [SFinite ρ] (h : HasK k p C) (kc : Continuous k)
    (kn : ∀ v, 0 ≤ v → 0 ≤ k v) (pos : ∀ᵐ x ∂ρ, 0 < x) (mw : Measurable w) (w0 : ∀ x, 0 < x → 0 ≤ w x)
    (iw : Integrable (fun x => w x * x ^ p) ρ) :
    IntegrableOn (fun u => (∫ x, k (u * x) * w x ∂ρ) * u ^ (-1 - p)) (Ioi 0) ∧
      ∫ u in Ioi (0:ℝ), (∫ x, k (u * x) * w x ∂ρ) * u ^ (-1 - p) = C * ∫ x, w x * x ^ p ∂ρ := by
  set F : ℝ → ℝ → ℝ := fun u x => w x * (k (u * x) * u ^ (-1 - p)) with hF
  have inner : ∀ x : ℝ, 0 < x → ∫ u in Ioi (0:ℝ), F u x = C * (w x * x ^ p) := fun x hx => by
    simp only [hF]
    rw [integral_const_mul, (hasK_scale h hx).2]; ring
  have J : Integrable (Function.uncurry F) ((volume.restrict (Ioi 0)).prod ρ) := by
    refine swap_nn (by unfold Function.uncurry; simp only [hF]; have := kc.measurable; fun_prop)
      (pos.mono fun x hx => ⟨(hasK_scale h hx).1.const_mul _, ?_⟩)
      ((iw.const_mul C).congr (pos.mono fun x hx => (inner x hx).symm))
    exact ae_Ioi fun u (hu : 0 < u) =>
      mul_nonneg (w0 x hx) (mul_nonneg (kn _ (mul_pos hu hx).le) (Real.rpow_nonneg hu.le _))
  have e : ∀ u : ℝ, ∫ x, F u x ∂ρ = (∫ x, k (u * x) * w x ∂ρ) * u ^ (-1 - p) := fun u => by
    rw [← integral_mul_const]
    exact integral_congr_ae (.of_forall fun x => by simp only [hF]; ring)
  refine ⟨J.integral_prod_left.congr (.of_forall e), ?_⟩
  rw [← integral_congr_ae (.of_forall e), integral_integral_swap J,
    integral_congr_ae (g := fun x => C * (w x * x ^ p)) (pos.mono inner), integral_const_mul]

/-- One primitive: `∫ (∫₀^v g) v^{-1-p} dv = p⁻¹ ∫ g(t) t^{-p} dt`. -/
lemma hasK_prim {g G : ℝ → ℝ} {p C : ℝ} (hp : 0 < p) (hg : Continuous g)
    (g0 : ∀ t, 0 ≤ t → 0 ≤ g t) (hG : ∀ v, 0 < v → ∫ t in (0:ℝ)..v, g t = G v)
    (h : HasK g (p - 1) C) : HasK G p (C / p) := by
  have A := frac_pos (ρ := volume.restrict (Ioc (0:ℝ) 1)) (w := fun _ => 1) h hg g0
    ((ae_restrict_iff' measurableSet_Ioc).2 (.of_forall fun x hx => hx.1)) measurable_const
    (fun _ _ => zero_le_one) (by
      simp only [one_mul]
      exact (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).1
        (intervalIntegral.intervalIntegrable_rpow' (by linarith)))
  simp only [one_mul, mul_one, ← intervalIntegral.integral_of_le zero_le_one] at A
  have e : EqOn (fun u => (∫ x in (0:ℝ)..1, g (u * x)) * u ^ (-1 - (p - 1)))
      (fun v => G v * v ^ (-1 - p)) (Ioi 0) := by
    intro u (hu : 0 < u)
    have := hu.ne'
    simp only
    rw [intervalIntegral.integral_comp_mul_left _ hu.ne', mul_zero, mul_one, hG u hu, smul_eq_mul,
      show -1 - (p - 1) = -1 - p + 1 by ring, Real.rpow_add hu, Real.rpow_one]
    field_simp
  refine ⟨A.1.congr_fun e measurableSet_Ioi, ?_⟩
  rw [← setIntegral_congr_fun measurableSet_Ioi e, A.2, integral_rpow (Or.inl (by linarith)),
    sub_add_cancel, Real.one_rpow, Real.zero_rpow hp.ne', sub_zero, mul_one_div]

lemma hasK_exp {p : ℝ} (hp : p < 1) :
    HasK (fun t => Real.exp (-t)) (p - 1) (Real.Gamma (1 - p)) := by
  have e : ∀ t : ℝ, Real.exp (-t) * t ^ (-1 - (p - 1)) = Real.exp (-t) * t ^ ((1 - p) - 1) := by
    intro t; congr 2; ring
  unfold HasK
  simp only [e]
  exact ⟨Real.GammaIntegral_convergent (by linarith), (Real.Gamma_eq_integral (by linarith)).symm⟩

def C0 (p : ℝ) : ℝ := Real.Gamma (1 - p) / p
def C1 (p : ℝ) : ℝ := C0 (p - 1) / p

lemma C0_pos {p : ℝ} (h0 : 0 < p) (h1 : p < 1) : 0 < C0 p :=
  div_pos (Real.Gamma_pos_of_pos (by linarith)) h0
lemma hasK_k0 {p : ℝ} (h0 : 0 < p) (h1 : p < 1) : HasK k0 p (C0 p) := by
  refine hasK_prim h0 (g := fun t => Real.exp (-t)) (by fun_prop) (fun t _ => (Real.exp_pos _).le)
    (fun v _ => ?_) (hasK_exp h1)
  rw [intervalIntegral.integral_comp_neg (f := Real.exp), integral_exp]
  simp [k0]

lemma hasK_k1 {p : ℝ} (h0 : 1 < p) (h1 : p < 2) : HasK k1 p (C1 p) := by
  refine hasK_prim (by linarith) (g := k0) continuous_k0 (fun _ => k0_nonneg)
    (fun v _ => ?_) (hasK_k0 (by linarith) (by linarith))
  unfold k0
  rw [intervalIntegral.integral_sub (Continuous.intervalIntegrable (by fun_prop) _ _)
      (Continuous.intervalIntegrable (by fun_prop) _ _),
    intervalIntegral.integral_comp_neg (f := Real.exp), integral_exp]
  simp [k1]; ring

end
end Smol1
