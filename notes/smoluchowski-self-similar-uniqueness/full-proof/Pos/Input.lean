import Pos.inf2_Tangent
open MeasureTheory Set Filter Topology Real Bio.smoluchowski_self_similar_uniqueness
namespace Smol1
noncomputable section

/-- PRIMITIVE-LEMMA 1: the combination of mean zero has a decaying primitive, and `T = N T` becomes an equation for it -/
theorem prim_input {a b : ℝ} {φ ξ : ℝ → ℝ} (hb : 0 < b) (hab : b ≤ a) (hs : a + b < 1) (p : Pr a b φ) (e : Env a b ξ)
    (l : Lin a b φ ξ) (z : ∫ x in Ioi 0, x * ξ x = 0) : ∃ (Y : ℝ → ℝ) (C : ℝ),
    (∀ t, |Y t| ≤ C * min (exp ((1 - b) * t)) (exp (-((1 - a) * t)))) ∧
    (∀ t, |PrimRHS a b (Pp a b (dens φ)) (Qp a b (dens φ)) Y t| ≤ C * min (exp ((1 - b) * t)) (exp (-((1 - a) * t)))) ∧
    (∀ t, HasDerivAt Y (PrimRHS a b (Pp a b (dens φ)) (Qp a b (dens φ)) Y t) t) ∧
    (Y = 0 → ξ =ᵐ[volume.restrict (Ioi 0)] 0) := by
  have m1 : 0 < 1 - b := by linarith
  have n1 : 0 < 1 - a := by linarith
  obtain ⟨V, D, ⟨iV, iD, D0⟩, -, H⟩ := tangent hb hab hs p e l z
  obtain ⟨⟨C, g⟩, eqn, inj⟩ := H (-((∫ t, V t) / ∫ t, D t))
  set T : ℝ → ℝ := fun t => V t + -((∫ t, V t) / ∫ t, D t) * D t with hT
  have iT := g.int m1 n1
  have T0 : ∫ t, T t = 0 := by
    simp only [hT]
    rw [integral_add iV (iD.const_mul _), integral_const_mul, neg_mul, div_mul_cancel₀ _ D0.ne', add_neg_cancel]
  have LR : ∀ t, Lf 0 T t = -Rf 0 T t := fun t => by
    have h := integral_comp_neg_Ioi 0 fun y => T (t + y)
    have i := iT.comp_add_left t
    have s := intervalIntegral.integral_Iic_add_Ioi (f := fun x => T (t + x)) (b := 0) i.integrableOn i.integrableOn
    rw [integral_add_left_eq_self (μ := volume) T t, T0] at s
    simp only [neg_zero, ← sub_eq_add_neg] at h
    simp only [Lf, Rf, zero_mul, neg_zero, exp_zero, one_mul]; linarith
  have dY : ∀ t, HasDerivAt (Lf 0 T) (T t) t := fun t =>
    (pr_Lf_deriv g.c (fun t => ex_int le_rfl iT.comp_neg) t).congr_deriv (by rw [zero_mul, sub_zero])
  have gY : Gd (1 - b) (1 - a) (max (C / (1 - b)) (C / (1 - a))) (Lf 0 T) :=
    Gd.ofle (continuous_iff_continuousAt.2 fun t => (dY t).continuousAt) (fun t => by
      have h := pr_Lbd (ρ := 0) (by linarith) g.l t
      rwa [zero_add] at h) fun t => by
      have h := pr_Rbd (ρ := 0) (κ := -(1 - a)) (f := T) (C := C) (by linarith) (fun t => by rw [neg_mul]; exact g.r t) t
      rw [zero_sub, neg_neg, neg_mul] at h
      rwa [LR, abs_neg]
  have prim : ∀ t, PrimRHS a b (Pp a b (dens φ)) (Qp a b (dens φ)) (Lf 0 T) t = T t := fun t => by
    have h1 := N_parts (j := a) (sub_nonneg.2 hab) (by linarith) m1 n1 gY g dY t
    have h2 := N_parts (j := b) le_rfl one_pos m1 n1 gY g dY t
    simp only [sub_zero, add_zero, mul_one, mul_zero, zero_mul] at h2
    refine Eq.symm ((eqn t).trans ?_)
    rw [h1, h2, PrimRHS]; ring
  refine ⟨Lf 0 T, max (max (C / (1 - b)) (C / (1 - a))) C, gY.mn (le_max_left _ _), fun t => ?_, fun t => ?_, fun Y0 => inj fun t => ?_⟩
  · rw [prim]; exact g.mn (le_max_right _ _) t
  · rw [prim]; exact dY t
  · have h := dY t
    rw [Y0] at h
    exact h.unique (hasDerivAt_const t (0:ℝ))
end
end Smol1
