import Pos.inf1_Gam
import Pos.inf1_Wie
import Pos.inf1_Op
/-! Bounded solutions of the linear limit equations vanish: the symbol is never `1`. -/
open MeasureTheory Set Filter Topology Real Complex
namespace Smol1
noncomputable section

/-- the image under `g` of the measure with density `w` -/
def md {α : Type*} [MeasurableSpace α] (μ : Measure α) (w g : α → ℝ) : Measure ℝ :=
  (μ.withDensity fun x => ENNReal.ofReal (w x)).map g

lemma md_int {α F : Type*} [MeasurableSpace α] [NormedAddCommGroup F] [NormedSpace ℝ F] {μ : Measure α} {w g : α → ℝ}
    (mw : Measurable w) (mg : Measurable g) (w0 : ∀ᵐ x ∂μ, 0 ≤ w x) {f : ℝ → F} (sf : StronglyMeasurable f)
    (i : Integrable (fun x => w x • f (g x)) μ) : Integrable f (md μ w g) ∧ ∫ y, f y ∂md μ w g = ∫ x, w x • f (g x) ∂μ := by
  have t : ∀ᵐ x ∂μ, ENNReal.ofReal (w x) < ⊤ := ae_of_all _ fun _ => ENNReal.ofReal_lt_top
  have e : (fun x => (ENNReal.ofReal (w x)).toReal • f (g x)) =ᵐ[μ] fun x => w x • f (g x) := w0.mono fun x hx => by
    simp only [ENNReal.toReal_ofReal hx]
  constructor
  · exact (integrable_map_measure sf.aestronglyMeasurable mg.aemeasurable).2
      ((integrable_withDensity_iff_integrable_smul' mw.ennreal_ofReal t).2 (i.congr e.symm))
  · rw [md, integral_map mg.aemeasurable sf.aestronglyMeasurable, integral_withDensity_eq_integral_toReal_smul mw.ennreal_ofReal t]
    exact integral_congr_ae e

theorem rigid {q : ℝ × ℝ} (h : Adq q) {t : ℝ} (t0 : 0 ≤ t) (t1 : t ≤ 1) {H : ℝ → ℝ} (cH : Continuous H) {M : ℝ} (bH : ∀ v, |H v| ≤ M)
    (eq : ∀ v, H v = (1 - t) * (2 * (1 - (q.1 + q.2)) * Lf (1 - (q.1 + q.2)) H v) +
      t * ((∫ p in LS, Lwt q p * (Lc q * H (v + Real.log p.2))) + ∫ p in LS, Lwt q p * (H (v + Real.log p.1) * Lc q))) : ∀ v, H v = 0 := by
  obtain ⟨b0, hab, hs⟩ := id h
  have L0 := Lc_pos h
  set k := 1 - (q.1 + q.2) with hk
  have k0 : 0 < k := by linarith
  set w : ℝ × ℝ → ℝ := fun p => t * Lc q * Lwt q p with hw
  set e : ℝ → ℝ := fun r => (1 - t) * (2 * k) * Real.exp (-(k * r)) with he
  have mw : Measurable w := by
    show Measurable fun p => t * Lc q * Lwt q p
    unfold Lwt; fun_prop
  have me : Measurable e := by fun_prop
  have m1 : Measurable fun p : ℝ × ℝ => Real.log p.1 := by fun_prop
  have m2 : Measurable fun p : ℝ × ℝ => Real.log p.2 := by fun_prop
  have w0 : ∀ᵐ p ∂volume.restrict LS, 0 ≤ w p := ae_restrict_of_forall_mem LS_meas fun p hp => mul_nonneg (by positivity) (Lwt_nn hp)
  have e0 : ∀ᵐ r ∂volume.restrict (Ioi (0:ℝ)), 0 ≤ e r := ae_of_all _ fun r => by
    have : 0 ≤ 1 - t := by linarith
    positivity
  set ν := md (volume.restrict LS) w (fun p => Real.log p.1) + md (volume.restrict LS) w (fun p => Real.log p.2) +
    md (volume.restrict (Ioi 0)) e (fun r => -r) with hν
  have sum : ∀ {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] {f : ℝ → F}, StronglyMeasurable f →
      IntegrableOn (fun p => w p • f (Real.log p.1)) LS → IntegrableOn (fun p => w p • f (Real.log p.2)) LS →
      IntegrableOn (fun r => e r • f (-r)) (Ioi 0) → Integrable f ν ∧ ∫ y, f y ∂ν = (∫ p in LS, w p • f (Real.log p.1)) +
        (∫ p in LS, w p • f (Real.log p.2)) + ∫ r in Ioi 0, e r • f (-r) := fun sf i1 i2 i3 => by
    obtain ⟨a1, b1⟩ := md_int mw m1 w0 sf i1
    obtain ⟨a2, b2⟩ := md_int mw m2 w0 sf i2
    obtain ⟨a3, b3⟩ := md_int me measurable_neg e0 sf i3
    exact ⟨(a1.add_measure a2).add_measure a3, by rw [hν, integral_add_measure (a1.add_measure a2) a3, integral_add_measure a1 a2, b1, b2, b3]⟩
  -- exponential moments
  have ex : ∀ s ∈ Ioo (-min q.2 (min (1 - q.1) k)) (min q.2 (min (1 - q.1) k)), Integrable (fun y => Real.exp (s * y)) ν := fun s hs => by
    obtain ⟨s1, s2⟩ := hs
    obtain ⟨c1, c2, c3⟩ := (by simpa only [lt_min_iff] using s2 : s < q.2 ∧ s < 1 - q.1 ∧ s < k)
    obtain ⟨d1, d2, d3⟩ := (by simpa only [lt_min_iff] using neg_lt.1 s1 : -s < q.2 ∧ -s < 1 - q.1 ∧ -s < k)
    have E : ∀ x : ℝ, 0 < x → Real.exp (s * Real.log x) = x ^ s := fun x x0 => by rw [rpow_def_of_pos x0, mul_comm]
    refine (sum (by fun_prop : Measurable fun y => Real.exp (s * y)).stronglyMeasurable ?_ ?_ ?_).1
    · refine IntegrableOn.congr_fun (((Lm_int (i := q.1 - s) (j := q.2) (by linarith) (by linarith) (by linarith) (by linarith)).add
        (Lm_int (i := q.2 - s) (j := q.1) (by linarith) (by linarith) (by linarith) (by linarith))).const_mul (t * Lc q))
        (fun p hp => ?_) LS_meas
      obtain ⟨p1, p2⟩ := LS_pos hp
      simp only [Pi.add_apply, Lm, hw, Lwt, smul_eq_mul]
      rw [E _ p1, show -(q.1 - s) = s + -q.1 by ring, show -(q.2 - s) = s + -q.2 by ring, rpow_add p1, rpow_add p1]; ring
    · refine IntegrableOn.congr_fun (((Lm_int (i := q.1) (j := q.2 - s) (by linarith) (by linarith) (by linarith) (by linarith)).add
        (Lm_int (i := q.2) (j := q.1 - s) (by linarith) (by linarith) (by linarith) (by linarith))).const_mul (t * Lc q))
        (fun p hp => ?_) LS_meas
      obtain ⟨p1, p2⟩ := LS_pos hp
      simp only [Pi.add_apply, Lm, hw, Lwt, smul_eq_mul]
      rw [E _ p2, show -1 - (q.2 - s) = s + (-1 - q.2) by ring, show -1 - (q.1 - s) = s + (-1 - q.1) by ring, rpow_add p2, rpow_add p2]; ring
    · refine IntegrableOn.congr_fun ((exp_neg_integrableOn_Ioi 0 (show 0 < k + s by linarith)).const_mul ((1 - t) * (2 * k))) (fun r _ => ?_) measurableSet_Ioi
      simp only [he, smul_eq_mul]
      rw [mul_assoc ((1 - t) * (2 * k)), ← Real.exp_add]; congr 2; ring
  have ε0 : 0 < min q.2 (min (1 - q.1) k) := lt_min b0 (lt_min (by linarith) k0)
  have fν : IsFiniteMeasure ν := by
    have := ex 0 ⟨neg_lt_zero.2 ε0, ε0⟩
    simp only [zero_mul, Real.exp_zero] at this
    exact (integrable_const_iff_isFiniteMeasure one_ne_zero).1 this
  have mom : ∀ n : ℕ, MemLp id n ν := fun n => by
    have := ProbabilityTheory.memLp_of_mem_interior_integrableExpSet (X := id) (μ := ν)
      (mem_interior.2 ⟨_, fun s hs => ex s hs, isOpen_Ioo, neg_lt_zero.2 ε0, ε0⟩) n
    exact_mod_cast this
  have iw : IntegrableOn w LS := (Lwt_int h).const_mul _
  have ie : IntegrableOn e (Ioi 0) := by
    have := (exp_neg_integrableOn_Ioi 0 k0).const_mul ((1 - t) * (2 * k))
    unfold IntegrableOn
    simp only [he, ← neg_mul]
    exact this
  -- bounded functions are integrable
  have bd : ∀ {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] {f : ℝ → F} {B : ℝ}, StronglyMeasurable f → (∀ x, ‖f x‖ ≤ B) →
      ∫ y, f y ∂ν = (∫ p in LS, w p • f (Real.log p.1)) + (∫ p in LS, w p • f (Real.log p.2)) + ∫ r in Ioi 0, e r • f (-r) := fun sf b =>
    (sum sf (iw.smul_bdd _ (sf.comp_measurable m1).aestronglyMeasurable (ae_of_all _ fun _ => b _))
      (iw.smul_bdd _ (sf.comp_measurable m2).aestronglyMeasurable (ae_of_all _ fun _ => b _))
      (ie.smul_bdd _ (sf.comp_measurable measurable_neg).aestronglyMeasurable (ae_of_all _ fun _ => b _))).2
  refine cn_wiener (ν := ν) mom (fun ξ => ?_) cH bH fun v => ?_
  · set z : ℂ := ξ * I with hz
    have z0 : z.re = 0 := by simp [hz]
    have cf : charFun ν ξ = ∫ y, Complex.exp ((ξ * y : ℝ) * I) ∂ν := by rw [charFun_apply_real]; push_cast; rfl
    rw [cf, bd (f := fun y => Complex.exp ((ξ * y : ℝ) * I)) (B := 1) (by fun_prop : Continuous fun y : ℝ => Complex.exp ((ξ * y : ℝ) * I)).stronglyMeasurable
      fun y => (norm_exp_ofReal_mul_I _).le]
    have pw : ∀ x : ℝ, 0 < x → Complex.exp ((ξ * Real.log x : ℝ) * I) = (x:ℂ) ^ z := fun x x0 => by
      rw [cpow_def_of_ne_zero (ofReal_ne_zero.2 x0.ne'), ← ofReal_log x0.le, hz]
      congr 1; push_cast; ring
    have A : ∫ p in LS, w p • Complex.exp ((ξ * Real.log p.1 : ℝ) * I) = t * Lc q * cBhat q.1 q.2 z 0 := by
      rw [← cn_LS h z 0 z0 rfl, ← integral_const_mul]
      refine setIntegral_congr_fun LS_meas fun p hp => ?_
      simp only [hw, pw _ (LS_pos hp).1, cpow_zero, Complex.real_smul]; push_cast; ring
    have B : ∫ p in LS, w p • Complex.exp ((ξ * Real.log p.2 : ℝ) * I) = t * Lc q * cBhat q.1 q.2 0 z := by
      rw [← cn_LS h 0 z rfl z0, ← integral_const_mul]
      refine setIntegral_congr_fun LS_meas fun p hp => ?_
      simp only [hw, pw _ (LS_pos hp).2, cpow_zero, Complex.real_smul]; push_cast; ring
    have C : ∫ r in Ioi (0:ℝ), e r • Complex.exp ((ξ * -r : ℝ) * I) = (1 - t) * (2 * k) * (1 / (k + z)) := by
      have E : ∀ r : ℝ, e r • Complex.exp ((ξ * -r : ℝ) * I) = (1 - t) * (2 * k) * Complex.exp (-((k:ℂ) + z) * r) := fun r => by
        rw [Complex.real_smul, he]
        push_cast
        rw [mul_assoc ((1 - (t:ℂ)) * (2 * k)), ← Complex.exp_add, hz]; congr 2; ring
      simp only [E]
      rw [integral_const_mul, integral_exp_mul_complex_Ioi (by simp [z0]; linarith), ofReal_zero, mul_zero, Complex.exp_zero, neg_div_neg_eq]
    rw [A, B, C, ← mul_add]
    exact_mod_cast cn_symbol h t0 t1 ξ
  · rw [bd (f := fun y => H (v + y)) (B := M) (cH.comp (by fun_prop : Continuous fun y => v + y)).stronglyMeasurable fun y => bH _, eq v, Lf]
    simp only [hw, he, smul_eq_mul, mul_assoc, integral_const_mul, ← sub_eq_add_neg, mul_left_comm _ (Lc q), mul_comm _ (Lc q)]
    ring

end
end Smol1
