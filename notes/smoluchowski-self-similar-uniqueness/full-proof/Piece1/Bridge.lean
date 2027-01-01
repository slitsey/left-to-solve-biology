import Piece1.Defs

/-! The official profile equation gives the weak form `WP`. -/
open MeasureTheory Set Filter Topology Real Bio.smoluchowski_self_similar_uniqueness
open scoped ENNReal
namespace Smol1
noncomputable section

/-- length-of-crossing integral `∫_y^{y+z} h` is measurable in `(y,z)` -/
theorem bridge_measH {h : ℝ → ℝ≥0∞} (hh : Measurable h) :
    Measurable (fun p : ℝ × ℝ => ∫⁻ t in Ioo p.1 (p.1 + p.2), h t) := by
  have hS : MeasurableSet {q : (ℝ × ℝ) × ℝ | q.1.1 < q.2 ∧ q.2 < q.1.1 + q.1.2} :=
    (measurableSet_lt measurable_fst.fst measurable_snd).inter
      (measurableSet_lt measurable_snd (measurable_fst.fst.add measurable_fst.snd))
  have := ((hh.comp measurable_snd).indicator hS).lintegral_prod_right' (ν := volume)
  convert this using 1
  funext p
  rw [← lintegral_indicator measurableSet_Ioo]
  rfl

/-- a measurable version of the density on `(0,∞)` -/
theorem bridge_exists_dens {φ : ℝ → ℝ} (i : IntegrableOn (fun x => x * φ x) (Ioi 0)) :
    ∃ g : ℝ → ℝ≥0∞, Measurable g ∧
      (∀ᵐ x ∂(volume.restrict (Ioi 0)), ENNReal.ofReal (φ x) = g x) := by
  have h : AEMeasurable (fun x => ENNReal.ofReal (φ x)) (volume.restrict (Ioi 0)) := by
    refine AEMeasurable.ennreal_ofReal ?_
    refine (i.aestronglyMeasurable.aemeasurable.mul measurable_inv.aemeasurable).congr ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    have : x ≠ 0 := (show 0 < x from hx).ne'
    simp only [Pi.mul_apply]
    field_simp
  exact ⟨h.mk _, h.measurable_mk, h.ae_eq_mk⟩

theorem bridge {α β M : ℝ} {φ : ℝ → ℝ} (hs : α + β < 1) (hM : 0 < M)
    (p : IsProfile (kernel α β) (α + β) M φ) :
    WP α β (ENNReal.ofReal (1 - (α + β)) • dens φ) ∧
      Mom (ENNReal.ofReal (1 - (α + β)) • dens φ) 1 = (1 - (α + β)) * M := by
  obtain ⟨hpos, hint, hmass, heq⟩ := p
  obtain ⟨g, hg, hge⟩ := bridge_exists_dens hint
  have hlam : 0 < 1 - (α + β) := by linarith
  set c := ENNReal.ofReal (1 - (α + β)) with hc
  have hct : c ≠ ⊤ := ENNReal.ofReal_ne_top
  have hd : dens φ = (volume.restrict (Ioi 0)).withDensity g := withDensity_congr_ae hge
  have hL : ∀ F : ℝ → ℝ≥0∞, Measurable F →
      ∫⁻ x, F x ∂(dens φ) = ∫⁻ x in Ioi 0, g x * F x := by
    intro F hF
    rw [hd, lintegral_withDensity_eq_lintegral_mul _ hg hF]
    rfl
  have hD : ∀ᵐ x ∂(dens φ), 0 < x := (withDensity_absolutelyContinuous _ _).ae_le (ae_restrict_mem measurableSet_Ioi)
  have hmassD : ∫⁻ x, ENNReal.ofReal x ∂(dens φ) = ENNReal.ofReal M := by
    rw [hL _ (by fun_prop), ← hmass, ofReal_integral_eq_lintegral_ofReal hint
      ((hpos.and (ae_restrict_mem measurableSet_Ioi)).mono fun x h => mul_nonneg (le_of_lt h.2) h.1)]
    apply lintegral_congr_ae
    filter_upwards [hge, ae_restrict_mem measurableSet_Ioi] with x h1 h2
    rw [← h1, mul_comm, ENNReal.ofReal_mul (le_of_lt h2)]
  have hsf : SigmaFinite (dens φ) := SigmaFinite.withDensity_ofReal _
  have h0 : ∀ᵐ x ∂(dens φ), 0 ≤ x := hD.mono fun _ => le_of_lt
  have hmom : Mom (c • dens φ) 1 = (1 - (α + β)) * M := by
    simp only [Mom, Real.rpow_one]
    rw [integral_smul_measure, integral_eq_lintegral_of_nonneg_ae h0 (by fun_prop), hmassD,
      ENNReal.toReal_ofReal hM.le, hc, ENNReal.toReal_ofReal hlam.le, smul_eq_mul]
  refine ⟨⟨Measure.ae_smul_measure hD _, inferInstanceAs (SigmaFinite ((1 - (α + β)).toNNReal • dens φ)),
    fun z => (mul_pos hlam hM).ne' (hmom.symm.trans (by rw [z]; simp [Mom])), ?_, ?_⟩, hmom⟩
  · simp only [HasMom, Real.rpow_one]
    exact ((lintegral_ofReal_ne_top_iff_integrable (by fun_prop) h0).1 (hmassD ▸ ENNReal.ofReal_ne_top)).smul_measure hct
  intro h hh
  set H : ℝ × ℝ → ℝ≥0∞ := fun p => ∫⁻ t in Ioo p.1 (p.1 + p.2), h t with hH
  have mH : Measurable H := bridge_measH hh
  set F : ℝ × ℝ → ℝ≥0∞ := fun p =>
    ENNReal.ofReal (p.1 * kernel α β p.1 p.2) * g p.1 * g p.2 with hF
  have mK : Measurable (fun p : ℝ × ℝ => ENNReal.ofReal (p.1 * kernel α β p.1 p.2)) := by
    unfold kernel
    fun_prop
  have mF : Measurable F := (mK.mul (hg.comp measurable_fst)).mul (hg.comp measurable_snd)
  -- the right-hand side as a double integral
  have hR : (∫⁻ y, (∫⁻ z, ENNReal.ofReal (y * kernel α β y z) * H (y, z) ∂(c • dens φ))
      ∂(c • dens φ)) = c * (c * ∫⁻ q in Ioi (0:ℝ) ×ˢ Ioi (0:ℝ), F q * H q) := by
    have := hsf
    simp only [lintegral_smul_measure, smul_eq_mul, lintegral_const_mul' _ _ hct]
    congr 2
    refine (lintegral_prod _ (mK.mul mH).aemeasurable).symm.trans ?_
    rw [hd, prod_withDensity hg hg, Measure.prod_restrict, ← Measure.volume_eq_prod,
      lintegral_withDensity_eq_lintegral_mul _ (by fun_prop) (mK.mul mH)]
    refine lintegral_congr fun q => ?_
    simp only [hF, Pi.mul_apply]
    ring
  show _ = ∫⁻ y, (∫⁻ z, ENNReal.ofReal (y * kernel α β y z) * H (y, z) ∂(c • dens φ))
      ∂(c • dens φ)
  rw [hR, lintegral_smul_measure, smul_eq_mul, hL _ (by fun_prop)]
  congr 1
  -- the flux identity
  have hflux : ∀ᵐ x ∂(volume.restrict (Ioi 0)),
      g x * (ENNReal.ofReal (x ^ 2) * h x) = c * ∫⁻ q in crossing x, h x * F q := by
    filter_upwards [hge, hpos, heq, ae_restrict_mem measurableSet_Ioi] with x h1 h2 h3 hx
    obtain ⟨hi, he⟩ := h3
    have hsub : crossing x ⊆ Ioi (0:ℝ) ×ˢ Ioi (0:ℝ) := fun q ⟨a, b, d⟩ =>
      ⟨a, show 0 < q.2 by linarith⟩
    have hm : MeasurableSet (crossing x) :=
      (measurableSet_lt measurable_const measurable_fst).inter
        ((measurableSet_lt measurable_fst measurable_const).inter
          (measurableSet_lt (by fun_prop) measurable_snd))
    have hae : ∀ᵐ q ∂(volume.restrict (crossing x)), 0 ≤ q.1 * kernel α β q.1 q.2 ∧
        (0 ≤ φ q.1 ∧ ENNReal.ofReal (φ q.1) = g q.1) ∧
          (0 ≤ φ q.2 ∧ ENNReal.ofReal (φ q.2) = g q.2) := by
      have a : ∀ᵐ q ∂(volume.restrict (Ioi (0:ℝ) ×ˢ Ioi (0:ℝ))),
          (0 ≤ φ q.1 ∧ ENNReal.ofReal (φ q.1) = g q.1) ∧
            (0 ≤ φ q.2 ∧ ENNReal.ofReal (φ q.2) = g q.2) := by
        rw [Measure.volume_eq_prod, ← Measure.prod_restrict]
        exact (Measure.quasiMeasurePreserving_fst.ae (hpos.and hge)).and
          (Measure.quasiMeasurePreserving_snd.ae (hpos.and hge))
      filter_upwards [ae_restrict_of_ae_restrict_of_subset hsub a, ae_restrict_mem hm] with q a b
      have b1 : 0 < q.1 := (hsub b).1
      have b2 : 0 < q.2 := (hsub b).2
      exact ⟨by unfold kernel; positivity, a⟩
    have hfl : ENNReal.ofReal (flux (kernel α β) φ x) = ∫⁻ q in crossing x, F q := by
      unfold flux
      rw [ofReal_integral_eq_lintegral_ofReal hi
        (hae.mono fun q hq => mul_nonneg (mul_nonneg hq.1 hq.2.1.1) hq.2.2.1)]
      refine lintegral_congr_ae (hae.mono fun q hq => ?_)
      simp only [hF]
      rw [ENNReal.ofReal_mul (mul_nonneg hq.1 hq.2.1.1), ENNReal.ofReal_mul hq.1, hq.2.1.2,
        hq.2.2.2]
    rw [lintegral_const_mul _ mF, ← hfl, ← h1, ← mul_assoc, mul_comm (ENNReal.ofReal (φ x)),
      ← ENNReal.ofReal_mul (sq_nonneg x), he, ENNReal.ofReal_mul hlam.le, ← hc]
    ring
  rw [lintegral_congr_ae hflux, lintegral_const_mul' _ _ hct]
  congr 1
  -- Tonelli
  set Q : Set (ℝ × ℝ) := Ioi (0:ℝ) ×ˢ Ioi (0:ℝ) with hQ
  set S : Set (ℝ × (ℝ × ℝ)) := {w | w.2 ∈ Q ∧ w.1 ∈ Ioo w.2.1 (w.2.1 + w.2.2)} with hS
  have mS : MeasurableSet S :=
    ((measurableSet_Ioi.prod measurableSet_Ioi).preimage measurable_snd).inter
      ((measurableSet_lt measurable_snd.fst measurable_fst).inter
        (measurableSet_lt measurable_fst (measurable_snd.fst.add measurable_snd.snd)))
  have mG : Measurable (S.indicator (fun w : ℝ × (ℝ × ℝ) => h w.1 * F w.2)) :=
    ((hh.comp measurable_fst).mul (mF.comp measurable_snd)).indicator mS
  have e1 : ∀ x, (∫⁻ q in crossing x, h x * F q)
      = ∫⁻ q, S.indicator (fun w : ℝ × (ℝ × ℝ) => h w.1 * F w.2) (x, q) := by
    intro x
    have e : crossing x = Prod.mk x ⁻¹' S := Set.ext fun q => ⟨fun ⟨a, b, d⟩ => ⟨⟨a, show 0 < q.2 by linarith⟩, b, show x < q.1 + q.2 by linarith⟩,
      fun ⟨a, b, d⟩ => ⟨a.1, b, show x - q.1 < q.2 by linarith [show x < q.1 + q.2 from d]⟩⟩
    rw [e, ← lintegral_indicator (measurable_prodMk_left mS)]
    rfl
  simp only [e1]
  rw [lintegral_lintegral_swap (by exact mG.aemeasurable),
    ← lintegral_indicator (measurableSet_Ioi.prod measurableSet_Ioi)]
  refine lintegral_congr fun q => ?_
  by_cases hq : q ∈ Q
  swap
  · have z : ∀ x, S.indicator (fun w : ℝ × (ℝ × ℝ) => h w.1 * F w.2) (x, q) = 0 :=
      fun x => indicator_of_notMem (fun hx => hq hx.1) _
    simp [← hQ, z, hq]
  have e2 : ∀ x, S.indicator (fun w : ℝ × (ℝ × ℝ) => h w.1 * F w.2) (x, q)
      = (Ioo q.1 (q.1 + q.2)).indicator (fun x => h x * F q) x := fun x => by
    simp only [indicator, hS, mem_ofPred_eq, hq, true_and]
  have hsub : Ioo q.1 (q.1 + q.2) ⊆ Ioi (0:ℝ) := fun x hx => lt_trans hq.1 hx.1
  simp only [e2]
  rw [indicator_of_mem hq, lintegral_indicator measurableSet_Ioo,
    Measure.restrict_restrict measurableSet_Ioo, inter_eq_left.mpr hsub, lintegral_mul_const _ hh,
    mul_comm]

theorem dens_inj {α β M : ℝ} {φ ψ : ℝ → ℝ} (hs : α + β < 1)
    (p : IsProfile (kernel α β) (α + β) M φ) (q : IsProfile (kernel α β) (α + β) M ψ)
    (h : ENNReal.ofReal (1 - (α + β)) • dens φ = ENNReal.ofReal (1 - (α + β)) • dens ψ) :
    φ =ᵐ[volume.restrict (Ioi 0)] ψ := by
  have h' : dens φ = dens ψ := by
    have := congrArg (fun m => (ENNReal.ofReal (1 - (α + β)))⁻¹ • m) h
    simpa only [smul_smul, ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.mpr (sub_pos.2 hs)).ne' ENNReal.ofReal_ne_top,
      one_smul] using this
  obtain ⟨f, hf, hfe⟩ := bridge_exists_dens p.2.1
  obtain ⟨g, hg, hge⟩ := bridge_exists_dens q.2.1
  unfold dens at h'
  rw [withDensity_congr_ae hfe, withDensity_congr_ae hge,
    withDensity_eq_iff_of_sigmaFinite hf.aemeasurable hg.aemeasurable] at h'
  filter_upwards [hfe, hge, h', p.1, q.1] with x h1 h2 h3 h4 h5
  rw [h3, ← h2] at h1
  exact (ENNReal.ofReal_eq_ofReal_iff h4 h5).mp h1

end
end Smol1
