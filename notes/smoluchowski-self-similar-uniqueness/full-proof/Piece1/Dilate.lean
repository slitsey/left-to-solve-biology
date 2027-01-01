import Piece1.Moments

/-! Dilation (UNIQUENESS.md (1.6)). Adapted from `smol-mixed/lean/Smol/Dilate.lean`. -/
open MeasureTheory Set Filter Topology Real Bio.smoluchowski_self_similar_uniqueness
open scoped ENNReal
namespace Smol1
noncomputable section

private lemma dil_emb {κ : ℝ} (hκ : 0 < κ) : MeasurableEmbedding (fun x : ℝ => x / κ) := by
  simp only [div_eq_mul_inv]
  exact (Homeomorph.mulRight₀ κ⁻¹ (inv_ne_zero hκ.ne')).measurableEmbedding

private lemma dil_lint {α β κ : ℝ} (hκ : 0 < κ) (ν : Measure ℝ) (f : ℝ → ℝ≥0∞) :
    ∫⁻ x, f x ∂(dil α β κ ν) = ENNReal.ofReal (κ ^ (α + β)) * ∫⁻ x, f (x / κ) ∂ν := by
  rw [dil, lintegral_smul_measure, (dil_emb hκ).lintegral_map, smul_eq_mul]

private lemma dil_Ioo {κ : ℝ} (hκ : 0 < κ) (h : ℝ → ℝ≥0∞) (a b : ℝ) :
    ∫⁻ t in Ioo (a / κ) (b / κ), h t = ENNReal.ofReal κ⁻¹ * ∫⁻ t in Ioo a b, h (t / κ) := by
  have e := lintegral_image_eq_lintegral_abs_deriv_mul (s := Ioo a b) measurableSet_Ioo
    (fun x _ => ((hasDerivAt_id x).div_const κ).hasDerivWithinAt) (dil_emb hκ).injective.injOn h
  rwa [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, show (fun x => id x / κ) '' Ioo a b = Ioo (a / κ) (b / κ) by
    simpa only [id, div_eq_mul_inv] using image_mul_right_Ioo a b (inv_pos.2 hκ), one_div, abs_of_pos (inv_pos.2 hκ)] at e

theorem dil_wp {α β κ : ℝ} {ν : Measure ℝ} (hκ : 0 < κ) (P : WP α β ν) : WP α β (dil α β κ ν) := by
  have := P.sfin
  have e := dil_emb hκ
  have hc : 0 < κ ^ (α + β) := Real.rpow_pos_of_pos hκ _
  have i0 := inv_nonneg.2 hκ.le
  refine ⟨Measure.ae_smul_measure (e.ae_map_iff.2 (P.pos.mono fun x hx => div_pos hx hκ)) _, ?_, fun z => P.ne ?_,
    (e.integrable_map_iff.2 (by simpa only [HasMom, Function.comp_def, Real.rpow_one] using P.i1.div_const κ)).smul_measure
      ENNReal.ofReal_ne_top, fun h hm => ?_⟩
  · have := e.sigmaFinite_map (μ := ν)
    exact inferInstanceAs (SigmaFinite ((κ ^ (α + β)).toNNReal • ν.map (fun x => x / κ)))
  · have := congrArg (· univ) z
    simpa [dil, e.map_apply, hc.not_ge] using this
  have L := dil_lint (α := α) (β := β) hκ ν
  set c := ENNReal.ofReal (κ ^ (α + β)) with hcd
  set k := ENNReal.ofReal κ⁻¹ with hkd
  have kt : k * k ≠ ⊤ := ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top
  have w := congrArg (k * k * ·) (P.weak (fun t => h (t / κ)) (hm.comp (measurable_id.div_const κ)))
  simp only [← lintegral_const_mul' _ _ kt] at w
  rw [L, L]
  congr 1
  refine .trans (lintegral_congr fun x => ?_) (w.trans (lintegral_congr_ae (P.pos.mono fun y hy => ?_)))
  · rw [← mul_assoc, hkd, ← ENNReal.ofReal_mul i0, ← ENNReal.ofReal_mul (mul_nonneg i0 i0)]
    congr 2
    field_simp
  simp only [L, ← lintegral_const_mul' c _ ENNReal.ofReal_ne_top]
  refine lintegral_congr_ae (P.pos.mono fun z hz => ?_)
  have hq : k * ENNReal.ofReal (y * kernel α β y z) = c * ENNReal.ofReal (y / κ * kernel α β (y / κ) (z / κ)) := by
    rw [hcd, hkd, ← ENNReal.ofReal_mul hc.le, ← ENNReal.ofReal_mul i0]
    unfold kernel
    rw [Real.div_rpow hy.le hκ.le, Real.div_rpow hy.le hκ.le, Real.div_rpow hz.le hκ.le, Real.div_rpow hz.le hκ.le,
      Real.rpow_add hκ]
    congr 1
    have := (Real.rpow_pos_of_pos hκ α).ne'
    have := (Real.rpow_pos_of_pos hκ β).ne'
    field_simp
  simp only
  rw [← add_div, dil_Ioo hκ, ← hkd, ← mul_assoc c, ← hq]
  ring

theorem dil_mom {α β κ : ℝ} {ν : Measure ℝ} (hκ : 0 < κ) (P : WP α β ν) (p : ℝ) :
    Mom (dil α β κ ν) p = κ ^ (α + β - p) * Mom ν p := by
  unfold Mom dil
  rw [integral_smul_measure, (dil_emb hκ).integral_map,
    ENNReal.toReal_ofReal (Real.rpow_pos_of_pos hκ _).le, smul_eq_mul]
  have h : ∫ x, (x / κ) ^ p ∂ν = ∫ x, x ^ p / κ ^ p ∂ν :=
    integral_congr_ae (P.pos.mono fun x hx => Real.div_rpow hx.le hκ.le p)
  rw [h, integral_div, Real.rpow_sub hκ]
  ring

end
end Smol1
