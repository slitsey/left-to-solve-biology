import Mathlib
import Statements.«smoluchowski-self-similar-uniqueness»
section
open MeasureTheory Set
namespace Smol1
open Bio.smoluchowski_self_similar_uniqueness
def UniqueAt (α β : ℝ) : Prop :=
 ∀ M : ℝ, 0 < M → ∀ φ ψ : ℝ → ℝ,
  IsProfile (kernel α β) (α + β) M φ → IsProfile (kernel α β) (α + β) M ψ →
   φ =ᵐ[volume.restrict (Ioi 0)] ψ
def H1 : Prop := ∀ α β : ℝ, -1 < β → β ≤ α → α < 1 → β ≤ 0 → α ≤ 1 + β → UniqueAt α β
def H2 : Prop := ∀ α : ℝ, 0 < α → α < 1 / 2 → UniqueAt α α
def H3 : Prop := ∀ α β : ℝ, -1 < β → β < 0 → 1 + β < α → α < 1 → UniqueAt α β
def H4 : Prop := ∀ α β : ℝ, 0 < β → β < α → α + β < 1 → UniqueAt α β
theorem split (h1 : H1) (h2 : H2) (h3 : H3) (h4 : H4) :
  ∀ (α β M : ℝ), -1 < β → β ≤ α → α < 1 → α + β < 1 → 0 < M →
   ∀ φ ψ : ℝ → ℝ,
    IsProfile (kernel α β) (α + β) M φ → IsProfile (kernel α β) (α + β) M ψ →
     φ =ᵐ[volume.restrict (Ioi 0)] ψ := by
 intro α β M hb hab ha hs hM
 rcases le_or_gt β 0 with h0 | h0
 ·rcases le_or_gt α (1 + β) with h | h
  ·exact h1 α β hb hab ha h0 h M hM
  ·exact h3 α β hb (by linarith) h ha M hM
 ·rcases hab.eq_or_lt with rfl | h
  ·exact h2 β h0 (by linarith) M hM
  ·exact h4 α β h0 h hs M hM
example (h1 : H1) (h2 : H2) (h3 : H3) (h4 : H4) :
 type_of% @Bio.smoluchowski_self_similar_uniqueness.statement := split h1 h2 h3 h4
end Smol1
end
section
open MeasureTheory Set Filter
open scoped ENNReal
namespace Smol1
noncomputable section
open Bio.smoluchowski_self_similar_uniqueness
structure WP (α β : ℝ) (ν : Measure ℝ) : Prop where
 pos : ν (Iic 0) = 0
 sfin : SigmaFinite ν
 mass_ne_zero : ∫⁻ x, ENNReal.ofReal x ∂ν ≠ 0
 mass_ne_top : ∫⁻ x, ENNReal.ofReal x ∂ν ≠ ⊤
 weak : ∀ h : ℝ → ℝ≥0∞, Measurable h →
  ∫⁻ x, ENNReal.ofReal (x ^ 2) * h x ∂ν =
   ∫⁻ y, (∫⁻ z, ENNReal.ofReal (y * kernel α β y z) * (∫⁻ t in Ioo y (y + z), h t ∂volume) ∂ν) ∂ν
def dens (φ : ℝ → ℝ) : Measure ℝ :=
 (volume.restrict (Ioi 0)).withDensity (fun x => ENNReal.ofReal (φ x))
def Mom (ν : Measure ℝ) (p : ℝ) : ℝ := ∫ x, x ^ p ∂ν
def Tr (ν : Measure ℝ) (p s : ℝ) : ℝ := ∫ x, (1 - Real.exp (-(s * x))) * x ^ p ∂ν
def Ef (ν : Measure ℝ) (s : ℝ) : ℝ := ∫ x, (1 - (1 + s * x) * Real.exp (-(s * x))) ∂ν
def dil (α β κ : ℝ) (ν : Measure ℝ) : Measure ℝ :=
 ENNReal.ofReal (κ ^ (α + β)) • ν.map (fun x => x / κ)
end
end Smol1
end
section
open MeasureTheory Filter
open scoped Topology
namespace Smol1
open Real
noncomputable section
def Wg (α β : ℝ) (μ ν : Measure ℝ) (s : ℝ) : ℝ :=
 sqrt ((Tr μ β s / Tr μ α s) * (Tr ν β s / Tr ν α s))
def cst (α : ℝ) : ℝ := (1 + α) / Gamma (1 - α)
def cpst (α : ℝ) : ℝ := α / Gamma (2 - α)
def kst (α : ℝ) : ℝ :=
 ((1 + α) * (1 / (1 - α) - (1 - α) * ∑' j : ℕ, 1 / (((j:ℝ) + 1) * ((j:ℝ) + 1 + (1 - α)))) + α) /
  Gamma (1 - α)
def g0 (l y : ℝ) : ℝ := (1 - exp (-y)) ^ (-l) - 1
def Pg (l w : ℝ) : ℝ := ∫ u in Set.Ioi 0, exp (-u) * g0 l (w + u)
def Kk (l w : ℝ) : ℝ := (g0 l w + l * Pg l w) / Gamma (1 - l)
def hc (l : ℝ) (j : ℕ) : ℝ :=
 (1 - l) * (1 + l / (j + 1)) * ∏ i ∈ Finset.range j, ((i:ℝ) + l) / (i + 1)
def Dl (ν : Measure ℝ) (p s : ℝ) : ℝ :=
 1 - s * (∫ x, x ^ (p + 1) * exp (-(s * x)) ∂ν) / Tr ν p s
def hd (β : ℝ) (ν : Measure ℝ) (s : ℝ) : ℝ := 1 - Tr ν β s / (s * Mom ν (1 + β))
def R0 (α β : ℝ) : ℝ :=
 if α - β < 1 then sqrt π / (4 * Gamma (α - β + 1 / 2)) else max (3/5) (1 - 8/5 * (1 - α))
def Rp (α β : ℝ) : ℝ := (1 + 2/25 * (1 - α) ^ 2) * R0 α β
def Dst (α β : ℝ) : ℝ :=
 (1 + β) * ((α - β) / 2) + -β * ((α - β) / 2) ^ 2 / ((1 - β) * (1 + (α - β) / 2)) +
  -β * (1 + β / 2) * min (1 - (α - β) / 2) (((α - β) / 2) ^ 2 / (1 - (α - β) / 2))
def K1 (α : ℝ) : ℝ := 2 - (1 - α) ^ 2 * (6 + 2 * α) / (3 - α)
def Fa (α : ℝ) : ℝ := α * (1 - 3/5 * (1 - α) * (1 + α / 2) - (1 - α ^ 2) * (1 + α / 3) / 12)
lemma co_tel : HasSum (fun j : ℕ => 1 / ((j:ℝ) + 1) - 1 / ((j:ℝ) + 1 + 1)) 1 := by
 rw [hasSum_iff_tendsto_nat_of_nonneg fun j => sub_nonneg.2
  (one_div_le_one_div_of_le (by positivity) (by linarith))]
 have h := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_sub 1
 rw [sub_zero] at h
 refine h.congr fun N => ?_
 have := Finset.sum_range_sub' (fun j : ℕ => 1 / ((j:ℝ) + 1)) N
 push_cast at this
 rw [this]; simp
end
end Smol1
end
section
open MeasureTheory Set Filter
open scoped ENNReal
namespace Smol1
open Real
open Bio.smoluchowski_self_similar_uniqueness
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
 have hc0 : c ≠ 0 := (ENNReal.ofReal_pos.mpr hlam).ne'
 have hct : c ≠ ⊤ := ENNReal.ofReal_ne_top
 have hd : dens φ = (volume.restrict (Ioi 0)).withDensity g := withDensity_congr_ae hge
 have hL : ∀ F : ℝ → ℝ≥0∞, Measurable F →
   ∫⁻ x, F x ∂(dens φ) = ∫⁻ x in Ioi 0, g x * F x := by
  intro F hF
  rw [hd, lintegral_withDensity_eq_lintegral_mul _ hg hF]
  rfl
 have hD0 : dens φ (Iic 0) = 0 := by
  have : dens φ ≪ volume.restrict (Ioi 0) := withDensity_absolutelyContinuous _ _
  apply this
  rw [Measure.restrict_apply measurableSet_Iic]
  simp [Iic_inter_Ioi]
 have hxφ : ∀ᵐ x ∂(volume.restrict (Ioi 0)), 0 ≤ x * φ x := by
  filter_upwards [hpos, ae_restrict_mem measurableSet_Ioi] with x h1 h2
  exact mul_nonneg (le_of_lt h2) h1
 have hmassD : ∫⁻ x, ENNReal.ofReal x ∂(dens φ) = ENNReal.ofReal M := by
  rw [hL _ (by fun_prop), ← hmass, ofReal_integral_eq_lintegral_ofReal hint hxφ]
  apply lintegral_congr_ae
  filter_upwards [hge, ae_restrict_mem measurableSet_Ioi] with x h1 h2
  rw [← h1, mul_comm, ENNReal.ofReal_mul (le_of_lt h2)]
 have hsf : SigmaFinite (dens φ) := SigmaFinite.withDensity_ofReal _
 have hmom : Mom (c • dens φ) 1 = (1 - (α + β)) * M := by
  have h0 : ∀ᵐ x ∂(dens φ), 0 ≤ x := by
   rw [ae_iff]
   exact measure_mono_null (fun x (hx : ¬ 0 ≤ x) => show x ≤ 0 from (not_le.mp hx).le) hD0
  simp only [Mom, rpow_one]
  rw [integral_smul_measure, integral_eq_lintegral_of_nonneg_ae h0 (by fun_prop), hmassD,
   ENNReal.toReal_ofReal hM.le, hc, ENNReal.toReal_ofReal hlam.le, smul_eq_mul]
 refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, hmom⟩
 ·simp [Measure.smul_apply, hD0]
 ·have : c = ((1 - (α + β)).toNNReal : ℝ≥0∞) := rfl
  rw [this]
  exact inferInstanceAs (SigmaFinite ((1 - (α + β)).toNNReal • dens φ))
 ·rw [lintegral_smul_measure, hmassD, smul_eq_mul]
  exact mul_ne_zero hc0 (ENNReal.ofReal_pos.mpr hM).ne'
 ·rw [lintegral_smul_measure, hmassD, smul_eq_mul]
  exact ENNReal.mul_ne_top hct ENNReal.ofReal_ne_top
 intro h hh
 set H : ℝ × ℝ → ℝ≥0∞ := fun p => ∫⁻ t in Ioo p.1 (p.1 + p.2), h t with hH
 have mH : Measurable H := bridge_measH hh
 set F : ℝ × ℝ → ℝ≥0∞ := fun p =>
  ENNReal.ofReal (p.1 * kernel α β p.1 p.2) * g p.1 * g p.2 with hF
 have mK : Measurable (fun p : ℝ × ℝ => ENNReal.ofReal (p.1 * kernel α β p.1 p.2)) := by
  unfold kernel
  fun_prop
 have mF : Measurable F := (mK.mul (hg.comp measurable_fst)).mul (hg.comp measurable_snd)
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
  have e : crossing x = Prod.mk x ⁻¹' S := by
   ext q
   simp only [crossing, hS, hQ, mem_preimage, mem_setOf_eq, mem_prod, mem_Ioi, mem_Ioo]
   exact ⟨fun ⟨a, b, d⟩ => ⟨⟨a, by linarith⟩, b, by linarith⟩,
    fun ⟨⟨a, _⟩, b, d⟩ => ⟨a, b, by linarith⟩⟩
  rw [e, ← lintegral_indicator (measurable_prodMk_left mS)]
  rfl
 simp only [e1]
 rw [lintegral_lintegral_swap (by exact mG.aemeasurable),
  ← lintegral_indicator (measurableSet_Ioi.prod measurableSet_Ioi)]
 refine lintegral_congr fun q => ?_
 by_cases hq : q ∈ Q
 swap
 ·have z : ∀ x, S.indicator (fun w : ℝ × (ℝ × ℝ) => h w.1 * F w.2) (x, q) = 0 :=
   fun x => indicator_of_notMem (fun hx => hq hx.1) _
  simp [← hQ, z, hq]
 have e2 : ∀ x, S.indicator (fun w : ℝ × (ℝ × ℝ) => h w.1 * F w.2) (x, q)
   = (Ioo q.1 (q.1 + q.2)).indicator (fun x => h x * F q) x := fun x => by
  simp only [indicator, hS, mem_setOf_eq, hq, true_and]
 have hsub : Ioo q.1 (q.1 + q.2) ⊆ Ioi (0:ℝ) := fun x hx => lt_trans hq.1 hx.1
 simp only [e2]
 rw [indicator_of_mem hq, lintegral_indicator measurableSet_Ioo,
  Measure.restrict_restrict measurableSet_Ioo, inter_eq_left.mpr hsub, lintegral_mul_const _ hh,
  mul_comm]
theorem dens_inj {α β M : ℝ} {φ ψ : ℝ → ℝ} (hs : α + β < 1)
  (p : IsProfile (kernel α β) (α + β) M φ) (q : IsProfile (kernel α β) (α + β) M ψ)
  (h : ENNReal.ofReal (1 - (α + β)) • dens φ = ENNReal.ofReal (1 - (α + β)) • dens ψ) :
  φ =ᵐ[volume.restrict (Ioi 0)] ψ := by
 set c := ENNReal.ofReal (1 - (α + β)) with hc
 have hc0 : c ≠ 0 := (ENNReal.ofReal_pos.mpr (by linarith)).ne'
 have hct : c ≠ ⊤ := ENNReal.ofReal_ne_top
 have h' : dens φ = dens ψ := by
  have := congrArg (fun m => c⁻¹ • m) h
  simpa only [smul_smul, ENNReal.inv_mul_cancel hc0 hct, one_smul] using this
 obtain ⟨f, hf, hfe⟩ := bridge_exists_dens p.2.1
 obtain ⟨g, hg, hge⟩ := bridge_exists_dens q.2.1
 unfold dens at h'
 rw [withDensity_congr_ae hfe, withDensity_congr_ae hge,
  withDensity_eq_iff_of_sigmaFinite hf.aemeasurable hg.aemeasurable] at h'
 filter_upwards [hfe, hge, h', p.1, q.1] with x h1 h2 h3 h4 h5
 rw [h3, ← h2] at h1
 exact (ENNReal.ofReal_eq_ofReal_iff h4 h5).mp h1
end Smol1
end
section
open MeasureTheory Set Filter
open scoped ENNReal
namespace Smol1
open Real
open Bio.smoluchowski_self_similar_uniqueness
noncomputable def momT (α β : ℝ) (h : ℝ → ℝ≥0∞) (y z : ℝ) : ℝ≥0∞ :=
 ENNReal.ofReal (y * kernel α β y z) * ∫⁻ t in Ioo y (y + z), h t
theorem mom_measT {α β : ℝ} {h : ℝ → ℝ≥0∞} (hh : Measurable h) :
  Measurable (fun p : ℝ × ℝ => momT α β h p.1 p.2) := by
 refine Measurable.mul ?_ (bridge_measH hh)
 unfold kernel
 fun_prop
theorem mom_ae_pos {α β : ℝ} {ν : Measure ℝ} (P : WP α β ν) : ∀ᵐ x ∂ν, 0 < x := by
 simpa only [ae_iff, not_lt, Iic_def] using P.pos
lemma mom_nn {α β : ℝ} {ν : Measure ℝ} (P : WP α β ν) (p : ℝ) : ∀ᵐ x ∂ν, 0 ≤ x ^ p :=
 (mom_ae_pos P).mono fun _ hx => rpow_nonneg hx.le _
theorem mom_int_iff {α β : ℝ} {ν : Measure ℝ} (P : WP α β ν) (p : ℝ) :
  Integrable (fun x => x ^ p) ν ↔ ∫⁻ x, ENNReal.ofReal (x ^ p) ∂ν ≠ ⊤ :=
 (lintegral_ofReal_ne_top_iff_integrable
  (measurable_id.pow_const p).aestronglyMeasurable (mom_nn P p)).symm
theorem mom_int_one {α β : ℝ} {ν : Measure ℝ} (P : WP α β ν) :
  Integrable (fun x => x ^ (1:ℝ)) ν := by
 rw [mom_int_iff P]
 simpa only [rpow_one] using P.mass_ne_top
theorem mom_between {α β : ℝ} {ν : Measure ℝ} (P : WP α β ν) {a b p : ℝ}
  (ia : Integrable (fun x => x ^ a) ν) (ib : Integrable (fun x => x ^ b) ν) (h1 : a ≤ p)
  (h2 : p ≤ b) : Integrable (fun x => x ^ p) ν := by
 refine Integrable.mono' (ia.add ib) (measurable_id.pow_const p).aestronglyMeasurable
  ((mom_ae_pos P).mono fun x hx => ?_)
 rw [norm_of_nonneg (rpow_nonneg hx.le _), Pi.add_apply]
 rcases le_total x 1 with h | h
 ·exact (rpow_le_rpow_of_exponent_ge hx h h1).trans
   (le_add_of_nonneg_right (rpow_nonneg hx.le b))
 ·exact (rpow_le_rpow_of_exponent_le h h2).trans
   (le_add_of_nonneg_left (rpow_nonneg hx.le a))
theorem mom_ftc {a b p : ℝ} (ha : 0 < a) (hab : a ≤ b) (hp : p ≠ 1) :
  (∫⁻ t in Ioo a b, ENNReal.ofReal (t ^ (p - 2))) =
   ENNReal.ofReal ((b ^ (p - 1) - a ^ (p - 1)) / (p - 1)) := by
 have h0 : (0:ℝ) ∉ uIcc a b := by
  rw [uIcc_of_le hab]
  exact fun h => ha.not_ge h.1
 have v : (∫ t in a..b, t ^ (p - 2)) = (b ^ (p - 1) - a ^ (p - 1)) / (p - 1) := by
  rw [integral_rpow (Or.inr ⟨fun h => hp (by linarith), h0⟩), show p - 2 + 1 = p - 1 by ring]
 rw [← v, intervalIntegral.integral_of_le hab, setLIntegral_congr Ioo_ae_eq_Ioc,
  ofReal_integral_eq_lintegral_ofReal]
 ·exact (intervalIntegrable_iff_integrableOn_Ioc_of_le hab).mp
   (intervalIntegral.intervalIntegrable_rpow (Or.inr h0))
 ·exact (ae_restrict_iff' measurableSet_Ioc).2
   (.of_forall fun t ht => rpow_nonneg (ha.trans ht.1).le _)
theorem mom_prod {ν : Measure ℝ} [SFinite ν] {f g : ℝ → ℝ≥0∞} (mf : Measurable f)
  (mg : Measurable g) : (∫⁻ y, ∫⁻ z, (f y * g z + g y * f z) ∂ν ∂ν) =
   2 * ((∫⁻ x, f x ∂ν) * ∫⁻ x, g x ∂ν) := by
 simp only [lintegral_add_left (mg.const_mul _), lintegral_const_mul _ mg,
  lintegral_const_mul _ mf]
 rw [lintegral_add_left (mf.mul_const _), lintegral_mul_const _ mf, lintegral_mul_const _ mg,
  two_mul, mul_comm (∫⁻ x, g x ∂ν)]
noncomputable def momh (p ε : ℝ) : ℝ → ℝ≥0∞ :=
 (Ioi ε).indicator fun t => ENNReal.ofReal (t ^ (p - 2))
lemma momh_meas (p ε : ℝ) : Measurable (momh p ε) :=
 ((measurable_id.pow_const _).ennreal_ofReal).indicator measurableSet_Ioi
lemma momh_int {p ε y z : ℝ} (hy : ε < y) :
  (∫⁻ t in Ioo y (y + z), momh p ε t) = ∫⁻ t in Ioo y (y + z), ENNReal.ofReal (t ^ (p - 2)) :=
 setLIntegral_congr_fun measurableSet_Ioo
  fun _ ht => indicator_of_mem (show _ ∈ Ioi ε from hy.trans ht.1) _
lemma mom_weak {α β : ℝ} {ν : Measure ℝ} (P : WP α β ν) {p ε : ℝ} (hε : 0 ≤ ε) :
  (∫⁻ x in Ioi ε, ENNReal.ofReal (x ^ p) ∂ν) = ∫⁻ y, ∫⁻ z, momT α β (momh p ε) y z ∂ν ∂ν := by
 unfold momT
 rw [← P.weak _ (momh_meas p ε), ← lintegral_indicator measurableSet_Ioi]
 refine lintegral_congr fun x => ?_
 unfold momh
 by_cases hx : x ∈ Ioi ε
 ·have hx0 : 0 < x := hε.trans_lt hx
  rw [indicator_of_mem hx, indicator_of_mem hx, ← ENNReal.ofReal_mul (sq_nonneg x),
   ← rpow_two, ← rpow_add hx0, show 2 + (p - 2) = p by ring]
 ·rw [indicator_of_notMem hx, indicator_of_notMem hx, mul_zero]
lemma mom_bracket {p s w : ℝ} (hp : p < 1) (hs : 0 < s) (hsw : s ≤ w) :
  min 1 (2 - (2:ℝ) ^ p) * s ^ p ≤ s ^ p + w ^ p - (s + w) ^ p := by
 have hw := hs.trans_le hsw
 have A := rpow_nonneg hs.le p
 rcases le_or_gt p 0 with h | h
 ·have h1 : (s + w) ^ p ≤ w ^ p := rpow_le_rpow_of_nonpos hw (by linarith) h
  linarith [mul_le_mul_of_nonneg_right (min_le_left 1 (2 - (2:ℝ) ^ p)) A]
 ·have c := (concaveOn_rpow h.le hp.le).2
  have t0 : 0 ≤ s / w := div_nonneg hs.le hw.le
  have t1 : 0 ≤ 1 - s / w := sub_nonneg.2 ((div_le_one hw).2 hsw)
  have m1 : s ∈ Ici (0:ℝ) := hs.le
  have m2 : s + w ∈ Ici (0:ℝ) := (add_pos hs hw).le
  have a := c m1 m2 t1 t0 (sub_add_cancel _ _)
  have b := c m1 m2 t0 t1 (add_sub_cancel _ _)
  have e1 : (1 - s / w) * s + s / w * (s + w) = 2 * s := by field_simp; ring
  have e2 : s / w * s + (1 - s / w) * (s + w) = w := by field_simp; ring
  simp only [smul_eq_mul, e1, e2, mul_rpow zero_le_two hs.le] at a b
  linarith [mul_le_mul_of_nonneg_right (min_le_right 1 (2 - (2:ℝ) ^ p)) A]
lemma mom_low {α β p ε s w : ℝ} (hp : p < 1) (hε : 0 < ε) (hs : ε < s) (hsw : s ≤ w) :
  ENNReal.ofReal (min 1 (2 - (2:ℝ) ^ p) * s ^ p * (w ^ α * s ^ β) / (1 - p)) ≤
   momT α β (momh p ε) s w + momT α β (momh p ε) w s := by
 have s0 := hε.trans hs
 have w0 := s0.trans_le hsw
 have K : ∀ u v : ℝ, 0 < u → 0 < v → 0 ≤ u * kernel α β u v := fun u v hu hv => by
  unfold kernel; positivity
 have one : ∀ u v : ℝ, ε < u → 0 < v → momT α β (momh p ε) u v =
    ENNReal.ofReal (u * kernel α β u v * ((u ^ (p - 1) - (u + v) ^ (p - 1)) / (1 - p))) ∧
   0 ≤ u * kernel α β u v * ((u ^ (p - 1) - (u + v) ^ (p - 1)) / (1 - p)) := by
  intro u v hu hv
  have hu0 := hε.trans hu
  refine ⟨?_, mul_nonneg (K u v hu0 hv) (div_nonneg (sub_nonneg.2
   (rpow_le_rpow_of_nonpos hu0 (by linarith) (by linarith))) (by linarith))⟩
  rw [momT, momh_int hu, mom_ftc hu0 (by linarith) hp.ne, ← ENNReal.ofReal_mul (K u v hu0 hv),
   ← neg_div_neg_eq, neg_sub, neg_sub]
 have a := one s w hs w0
 have b := one w s (hs.trans_le hsw) s0
 rw [a.1, b.1, ← ENNReal.ofReal_add a.2 b.2]
 refine ENNReal.ofReal_le_ofReal ?_
 have e : ∀ u : ℝ, 0 < u → u ^ p = u * u ^ (p - 1) := fun u hu => by
  rw [rpow_sub_one hu.ne']
  field_simp
 have E : s * kernel α β s w * ((s ^ (p - 1) - (s + w) ^ (p - 1)) / (1 - p))
   + w * kernel α β w s * ((w ^ (p - 1) - (w + s) ^ (p - 1)) / (1 - p))
   = kernel α β s w * (s ^ p + w ^ p - (s + w) ^ p) / (1 - p) := by
  have k : kernel α β w s = kernel α β s w := by unfold kernel; ring
  rw [k, add_comm w s, e s s0, e w w0, e (s + w) (add_pos s0 w0)]
  ring
 have k : w ^ α * s ^ β ≤ kernel α β s w := by
  unfold kernel
  rw [mul_comm (s ^ β)]
  exact le_add_of_nonneg_left (by positivity)
 rw [E, mul_comm (kernel α β s w)]
 exact div_le_div_of_nonneg_right (mul_le_mul (mom_bracket hp s0 hsw) k
  (mul_nonneg (rpow_nonneg w0.le _) (rpow_nonneg s0.le _))
  (le_trans (mul_nonneg (lt_min one_pos (sub_pos.2 (by
   simpa only [rpow_one] using rpow_lt_rpow_of_exponent_lt one_lt_two hp))).le
   (rpow_nonneg s0.le _)) (mom_bracket hp s0 hsw))) (by linarith)
lemma mom_const_pos {p : ℝ} (hp : p < 1) : 0 < min 1 (2 - (2:ℝ) ^ p) :=
 lt_min one_pos (sub_pos.2 (by
  simpa only [rpow_one] using rpow_lt_rpow_of_exponent_lt one_lt_two hp))
lemma mom_pairs {α β : ℝ} {ν : Measure ℝ} (P : WP α β ν) {p ε : ℝ} (hε : 0 ≤ ε)
  (S A : Set ℝ) :
  (∫⁻ s in S, ∫⁻ w in A, (momT α β (momh p ε) s w + momT α β (momh p ε) w s) ∂ν ∂ν) ≤
   (∫⁻ x in Ioi ε, ENNReal.ofReal (x ^ p) ∂ν) + ∫⁻ x in Ioi ε, ENNReal.ofReal (x ^ p) ∂ν := by
 have := P.sfin
 have mT := mom_measT (α := α) (β := β) (momh_meas p ε)
 have le : ∀ S A : Set ℝ, (∫⁻ s in S, ∫⁻ w in A, momT α β (momh p ε) s w ∂ν ∂ν) ≤
   ∫⁻ x in Ioi ε, ENNReal.ofReal (x ^ p) ∂ν := fun S A => by
  rw [mom_weak P hε]
  exact (lintegral_mono fun s => setLIntegral_le_lintegral _ _).trans
   (setLIntegral_le_lintegral _ _)
 have m1 : Measurable (fun s => ∫⁻ w in A, momT α β (momh p ε) s w ∂ν) := mT.lintegral_prod_right'
 have inner : ∀ s, (∫⁻ w in A, (momT α β (momh p ε) s w + momT α β (momh p ε) w s) ∂ν) =
   (∫⁻ w in A, momT α β (momh p ε) s w ∂ν) + ∫⁻ w in A, momT α β (momh p ε) w s ∂ν :=
  fun s => lintegral_add_left (mT.comp measurable_prodMk_left) _
 simp only [inner]
 rw [lintegral_add_left m1, lintegral_lintegral_swap (μ := ν.restrict S)
  (f := fun s w => momT α β (momh p ε) w s) (mT.comp measurable_swap).aemeasurable]
 exact add_le_add (le S A) (le A S)
lemma mom_tail_ne_top {α β : ℝ} {ν : Measure ℝ} (P : WP α β ν) {p ε : ℝ} (hp : p ≤ 1)
  (hε : 0 < ε) : (∫⁻ x in Ioi ε, ENNReal.ofReal (x ^ p) ∂ν) ≠ ⊤ := by
 refine ne_top_of_le_ne_top (ENNReal.mul_ne_top (ENNReal.ofReal_ne_top (r := ε ^ (p - 1)))
  P.mass_ne_top) ?_
 rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
 refine (setLIntegral_mono (by fun_prop) fun x (hx : ε < x) => ?_).trans
  (setLIntegral_le_lintegral _ _)
 have hx0 := hε.trans hx
 rw [← ENNReal.ofReal_mul (rpow_nonneg hε.le _)]
 refine ENNReal.ofReal_le_ofReal (le_of_eq_of_le ?_ (mul_le_mul_of_nonneg_right
  (rpow_le_rpow_of_nonpos hε hx.le (by linarith : p - 1 ≤ 0)) hx0.le))
 rw [rpow_sub_one hx0.ne']
 field_simp
lemma mom_of_tails {α β : ℝ} {ν : Measure ℝ} (P : WP α β ν) {f : ℝ → ℝ≥0∞} {C : ℝ≥0∞}
  {δ : ℝ} (hδ : 0 < δ) (H : ∀ ε, 0 < ε → ε < δ → (∫⁻ x in Ioi ε, f x ∂ν) ≤ C) :
  (∫⁻ x, f x ∂ν) ≤ C := by
 have U : (⋃ n : ℕ, Ioi (δ / (n + 2))) = Ioi (0:ℝ) := by
  refine Subset.antisymm (iUnion_subset fun n => Ioi_subset_Ioi (by positivity)) fun x hx => ?_
  obtain ⟨n, hn⟩ := exists_nat_gt (δ / x)
  refine mem_iUnion.2 ⟨n, (div_lt_iff₀ (by positivity : (0:ℝ) < n + 2)).2 ?_⟩
  rw [div_lt_iff₀ hx] at hn
  linarith [show x * (n + 2) = n * x + 2 * x by ring, show (0:ℝ) < x from hx]
 have mono : Monotone (fun n : ℕ => Ioi (δ / (n + 2))) := fun a b hab =>
  Ioi_subset_Ioi (div_le_div_of_nonneg_left hδ.le (by positivity) (by gcongr))
 rw [← Measure.restrict_eq_self_of_ae_mem (s := Ioi (0:ℝ)) (mom_ae_pos P), ← U,
  setLIntegral_iUnion_of_directed f mono.directed_le]
 refine iSup_le fun n => H _ (by positivity) (div_lt_self hδ ?_)
 linarith [(n.cast_nonneg : (0:ℝ) ≤ n)]
lemma mom_ne_zero {α β : ℝ} {ν : Measure ℝ} (P : WP α β ν) : ν ≠ 0 :=
 fun h => P.mass_ne_zero (by rw [h, lintegral_zero_measure])
lemma mom_window {α β : ℝ} {ν : Measure ℝ} (P : WP α β ν) :
  ∃ a b : ℝ, 0 < a ∧ a ≤ b ∧ ν (Icc a b) ≠ 0 ∧ ν (Icc a b) ≠ ⊤ := by
 have h : ∃ n : ℕ, ν (Icc (1 / ((n:ℝ) + 1)) (n + 1)) ≠ 0 := by
  by_contra h
  push Not at h
  have z : ν (Ioi (0:ℝ)) = 0 := by
   refine measure_mono_null (fun x (hx : 0 < x) => ?_) (measure_iUnion_null h)
   obtain ⟨n, hn⟩ := exists_nat_gt (max x (1 / x))
   have h2 := (le_max_right x (1 / x)).trans_lt hn
   refine mem_iUnion.mpr ⟨n, ?_, by linarith [le_max_left x (1 / x)]⟩
   rw [div_le_iff₀ (by positivity)]
   rw [div_lt_iff₀ hx] at h2
   linarith
  refine mom_ne_zero P (Measure.measure_univ_eq_zero.1 ?_)
  rw [← Iic_union_Ioi (a := (0:ℝ))]
  exact measure_union_null P.pos z
 obtain ⟨n, hn⟩ := h
 have a0 : (0:ℝ) < 1 / ((n:ℝ) + 1) := by positivity
 have n0 : (0:ℝ) ≤ n := Nat.cast_nonneg n
 refine ⟨_, _, a0, (div_le_self zero_le_one (by linarith)).trans (by linarith), hn, ?_⟩
 have i := mom_int_one P
 simp only [rpow_one] at i
 exact ((measure_mono fun x hx => le_trans hx.1 (le_abs_self x)).trans_lt
  (i.measure_norm_ge_lt_top a0)).ne
lemma mom_small {α β : ℝ} {ν : Measure ℝ} (P : WP α β ν) (h0 : β < 0) {p : ℝ} (hp : p < 1) :
  Integrable (fun x => x ^ p) ν := by
 rw [mom_int_iff P]
 obtain ⟨a, b, ha, hab, hA0, hAt⟩ := mom_window P
 have hb := ha.trans_le hab
 set A := Icc a b with hA
 set d := min 1 (2 - (2:ℝ) ^ p) with hd
 have d0 : 0 < d := mom_const_pos hp
 set m := min (a ^ α) (b ^ α) with hm
 have m0 : 0 < m := lt_min (rpow_pos_of_pos ha _) (rpow_pos_of_pos hb _)
 set c' := m * d / (1 - p) with hc'
 have c'0 : 0 < c' := div_pos (mul_pos m0 d0) (by linarith)
 set c := c' * (ν A).toReal with hc
 have c0 : 0 < c := mul_pos c'0 (ENNReal.toReal_pos hA0 hAt)
 set η := min a ((c / 4) ^ (-β)⁻¹) with hη
 have η0 : 0 < η := lt_min ha (rpow_pos_of_pos (by linarith) _)
 set R := ∫⁻ x in Ici η, ENNReal.ofReal (x ^ p) ∂ν with hR
 have Rt : R ≠ ⊤ := ne_top_of_le_ne_top (mom_tail_ne_top P hp.le (half_pos η0))
  (lintegral_mono_set (Ici_subset_Ioi.mpr (half_lt_self η0)))
 refine ne_top_of_le_ne_top (ENNReal.add_ne_top.mpr ⟨Rt, Rt⟩)
  (mom_of_tails P η0 fun ε hε hεη => ?_)
 set S := Ioo ε η with hS
 set N := ∫⁻ x in Ioi ε, ENNReal.ofReal (x ^ p) ∂ν with hN
 have Nt : N ≠ ⊤ := mom_tail_ne_top P hp.le hε
 have split : N = (∫⁻ x in S, ENNReal.ofReal (x ^ p) ∂ν) + R := by
  rw [hN, hR, ← Ioo_union_Ici_eq_Ioi hεη, lintegral_union measurableSet_Ici]
  exact Set.disjoint_left.mpr fun x h1 h2 => not_le.mpr h1.2 h2
 have pt : ∀ s ∈ S, 4 * ENNReal.ofReal (s ^ p)
   ≤ ∫⁻ w in A, (momT α β (momh p ε) s w + momT α β (momh p ε) w s) ∂ν := by
  intro s hs
  have s0 : 0 < s := hε.trans hs.1
  have big : 4 ≤ c * s ^ β := by
   have h := rpow_le_rpow s0.le (hs.2.le.trans (min_le_right _ _))
    (by linarith : (0:ℝ) ≤ -β)
   rw [rpow_inv_rpow (by linarith) (by linarith), rpow_neg s0.le,
    inv_le_iff_one_le_mul₀ (rpow_pos_of_pos s0 _)] at h
   linarith
  have le : 4 * ENNReal.ofReal (s ^ p) ≤ ENNReal.ofReal (c' * s ^ (p + β)) * ν A := by
   have e : ENNReal.ofReal (c' * s ^ (p + β)) * ν A = ENNReal.ofReal ((c * s ^ β) * s ^ p) := by
    conv_lhs => rw [← ENNReal.ofReal_toReal hAt]
    rw [← ENNReal.ofReal_mul (mul_nonneg c'0.le (rpow_nonneg s0.le _)),
     rpow_add s0, hc]
    congr 1
    ring
   rw [e, show (4:ℝ≥0∞) = ENNReal.ofReal 4 by simp, ← ENNReal.ofReal_mul (by norm_num)]
   exact ENNReal.ofReal_le_ofReal
    (mul_le_mul_of_nonneg_right big (rpow_nonneg s0.le _))
  refine le.trans ?_
  rw [← setLIntegral_const]
  refine setLIntegral_mono' measurableSet_Icc fun w hw => ?_
  have sw : s ≤ w := (hs.2.le.trans (min_le_left _ _)).trans hw.1
  have w0 := s0.trans_le sw
  refine le_trans (ENNReal.ofReal_le_ofReal ?_) (mom_low hp hε hs.1 sw)
  have mw : m ≤ w ^ α := by
   rcases le_total 0 α with q | q
   ·exact (min_le_left _ _).trans (rpow_le_rpow ha.le hw.1 q)
   ·exact (min_le_right _ _).trans (rpow_le_rpow_of_nonpos w0 hw.2 q)
  have e : c' * s ^ (p + β) = d * s ^ p * (m * s ^ β) / (1 - p) := by
   rw [rpow_add s0, hc']
   ring
  rw [e, ← hd]
  refine div_le_div_of_nonneg_right ?_ (by linarith)
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right mw (rpow_nonneg s0.le _))
   (mul_nonneg d0.le (rpow_nonneg s0.le _))
 have key : 4 * (∫⁻ x in S, ENNReal.ofReal (x ^ p) ∂ν) ≤ N + N := by
  rw [← lintegral_const_mul' _ _ ENNReal.ofNat_ne_top]
  exact (setLIntegral_mono' measurableSet_Ioo pt).trans (mom_pairs P hε.le S A)
 have St : (∫⁻ x in S, ENNReal.ofReal (x ^ p) ∂ν) ≠ ⊤ :=
  ne_top_of_le_ne_top Nt (split ▸ le_self_add)
 rw [split] at key ⊢
 set X := ∫⁻ x in S, ENNReal.ofReal (x ^ p) ∂ν
 have k2 : (X + X) + (X + X) ≤ (X + X) + (R + R) :=
  le_of_eq_of_le (by ring) (key.trans_eq (by ring))
 rw [ENNReal.add_le_add_iff_left (ENNReal.add_ne_top.2 ⟨St, St⟩), ← two_mul, ← two_mul,
  ENNReal.mul_le_mul_iff_right two_ne_zero ENNReal.ofNat_ne_top] at k2
 exact add_le_add k2 le_rfl
lemma mom_alpha_zero {α : ℝ} {ν : Measure ℝ} (ha : α < 1) (P : WP α 0 ν) :
  Integrable (fun x => x ^ α) ν := by
 rw [mom_int_iff P]
 set k := min 1 (2 - (2:ℝ) ^ α) / (1 - α) with hk
 have k0 : 0 < k := div_pos (mom_const_pos ha) (by linarith)
 have k' : ENNReal.ofReal k ≠ 0 := (ENNReal.ofReal_pos.2 k0).ne'
 refine ne_top_of_le_ne_top (ENNReal.div_ne_top ENNReal.ofNat_ne_top k' : (2:ℝ≥0∞) / _ ≠ ⊤)
  (mom_of_tails P one_pos fun ε hε _ => ?_)
 set N := ∫⁻ x in Ioi ε, ENNReal.ofReal (x ^ α) ∂ν with hN
 have Nt : N ≠ ⊤ := mom_tail_ne_top P ha.le hε
 have pt : ∀ y ∈ Ioi ε, ∀ z ∈ Ioi ε,
   ENNReal.ofReal k * ENNReal.ofReal (y ^ α) * ENNReal.ofReal (z ^ α)
    ≤ momT α 0 (momh α ε) y z + momT α 0 (momh α ε) z y := by
  intro y hy z hz
  have main : ∀ s w : ℝ, ε < s → s ≤ w →
    ENNReal.ofReal k * ENNReal.ofReal (s ^ α) * ENNReal.ofReal (w ^ α)
     ≤ momT α 0 (momh α ε) s w + momT α 0 (momh α ε) w s := by
   intro s w hs sw
   have s0 := rpow_nonneg (hε.trans hs).le α
   rw [← ENNReal.ofReal_mul k0.le, ← ENNReal.ofReal_mul (mul_nonneg k0.le s0)]
   refine le_trans (ENNReal.ofReal_le_ofReal (le_of_eq ?_)) (mom_low ha hε hs sw)
   rw [rpow_zero, mul_one, hk]
   ring
  rcases le_total y z with q | q
  ·exact main y z hy q
  ·rw [mul_right_comm, add_comm]
   exact main z y hz q
 have mf : Measurable (fun x : ℝ => ENNReal.ofReal (x ^ α)) :=
  (measurable_id.pow_const _).ennreal_ofReal
 have low : ENNReal.ofReal k * N * N ≤ N + N := by
  refine le_trans (le_of_eq ?_) ((setLIntegral_mono' measurableSet_Ioi fun y hy =>
   setLIntegral_mono' measurableSet_Ioi (pt y hy)).trans
    (mom_pairs P hε.le (Ioi ε) (Ioi ε)))
  have inner : ∀ y : ℝ, (∫⁻ z in Ioi ε,
   ENNReal.ofReal k * ENNReal.ofReal (y ^ α) * ENNReal.ofReal (z ^ α) ∂ν)
    = ENNReal.ofReal k * ENNReal.ofReal (y ^ α) * N := fun y => lintegral_const_mul _ mf
  simp only [inner]
  rw [lintegral_mul_const _ (mf.const_mul _), lintegral_const_mul _ mf]
 rcases eq_or_ne N 0 with q | q
 ·rw [q]; exact zero_le
 rw [ENNReal.le_div_iff_mul_le (Or.inl k') (Or.inl ENNReal.ofReal_ne_top), mul_comm]
 exact (ENNReal.mul_le_mul_iff_left q Nt).1 (low.trans_eq (two_mul N).symm)
lemma mom_step {α β : ℝ} {ν : Measure ℝ} (P : WP α β ν) (hab : β ≤ α) (ha : α < 1)
  (ia : Integrable (fun x => x ^ α) ν) (ib : Integrable (fun x => x ^ (1 + β)) ν) {q : ℝ}
  (q1 : 1 ≤ q) (iq : Integrable (fun x => x ^ q) ν) :
  Integrable (fun x => x ^ (min 2 (q + 1 - α))) ν := by
 have := P.sfin
 set p := min 2 (q + 1 - α) with hp
 have p1 : 1 < p := lt_min one_lt_two (by linarith)
 have p2 : p ≤ 2 := min_le_left _ _
 have pq : p ≤ q + 1 - α := min_le_right _ _
 have ir : Integrable (fun x => x ^ (p - 1 + α)) ν :=
  mom_between P ia iq (by linarith) (by linarith)
 rw [mom_int_iff P, ← Measure.restrict_eq_self_of_ae_mem (s := Ioi (0:ℝ)) (mom_ae_pos P),
  mom_weak P le_rfl]
 set C := 4 / (p - 1) with hC
 have C2 : 2 ≤ C := by
  rw [hC, le_div_iff₀ (by linarith)]; linarith
 set f : ℝ → ℝ≥0∞ := fun x => ENNReal.ofReal (x ^ (p - 1 + α)) with hf
 set g : ℝ → ℝ≥0∞ := fun x => ENNReal.ofReal (x ^ (1 + β)) with hg
 have mf : Measurable f := (measurable_id.pow_const _).ennreal_ofReal
 have mg : Measurable g := (measurable_id.pow_const _).ennreal_ofReal
 have bound : ∀ y z : ℝ, 0 < y → 0 < z →
   momT α β (momh p 0) y z ≤ ENNReal.ofReal C * (f y * g z + g y * f z) := by
  intro y z y0 z0
  have yz : y ≤ y + z := by linarith
  have K0 : 0 ≤ y * kernel α β y z := by unfold kernel; positivity
  set I := ((y + z) ^ (p - 1) - y ^ (p - 1)) / (p - 1) with hI
  have H : (∫⁻ t in Ioo y (y + z), momh p 0 t) = ENNReal.ofReal I := by
   rw [momh_int y0, mom_ftc y0 yz p1.ne']
  have I0 : 0 ≤ I :=
   div_nonneg (sub_nonneg.mpr (rpow_le_rpow y0.le yz (by linarith))) (by linarith)
  have key : ∀ M m : ℝ, 0 < m → m ≤ M → y * z = M * m →
    kernel α β y z = M ^ α * m ^ β + m ^ α * M ^ β → I ≤ C / 2 * z * M ^ (p - 2) →
    y * kernel α β y z * I ≤ C * (M ^ (p - 1 + α) * m ^ (1 + β)) := by
   intro M m m0 mM e k hI'
   have M0 := m0.trans_le mM
   have order : m ^ α * M ^ β ≤ M ^ α * m ^ β := by
    have es : m ^ α = m ^ (α - β) * m ^ β := by rw [← rpow_add m0, sub_add_cancel]
    have ew : M ^ α = M ^ (α - β) * M ^ β := by rw [← rpow_add M0, sub_add_cancel]
    rw [es, ew, mul_right_comm (M ^ (α - β))]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
     (rpow_le_rpow m0.le mM (sub_nonneg.2 hab)) (rpow_nonneg m0.le _))
     (rpow_nonneg M0.le _)
   have K : kernel α β y z ≤ 2 * (M ^ α * m ^ β) := by linarith
   refine (mul_le_mul (mul_le_mul_of_nonneg_left K y0.le) hI' I0 (by positivity)).trans_eq ?_
   have a1 : M ^ (p - 1 + α) = M * M ^ α * M ^ (p - 2) := by
    rw [show p - 1 + α = 1 + α + (p - 2) by ring, rpow_add M0, rpow_add M0,
     rpow_one]
   have a2 : m ^ (1 + β) = m * m ^ β := by rw [rpow_add m0, rpow_one]
   rw [a1, a2]
   linear_combination (C * M ^ α * m ^ β * M ^ (p - 2)) * e
  rw [momT, H, ← ENNReal.ofReal_mul K0]
  simp only [hf, hg]
  rw [← ENNReal.ofReal_mul (rpow_nonneg y0.le _),
   ← ENNReal.ofReal_mul (rpow_nonneg y0.le _),
   ← ENNReal.ofReal_add (by positivity) (by positivity), ← ENNReal.ofReal_mul (by linarith)]
  refine ENNReal.ofReal_le_ofReal ?_
  have C0 : 0 ≤ C := by linarith
  rcases le_total z y with zy | zy
  ·refine (key y z z0 zy rfl (by unfold kernel; ring) ?_).trans
    (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (by positivity)) C0)
   have le : ENNReal.ofReal I ≤ ENNReal.ofReal (y ^ (p - 2) * z) := by
    rw [← H, momh_int y0, ENNReal.ofReal_mul (rpow_nonneg y0.le _)]
    refine (setLIntegral_mono measurable_const fun t ht => ENNReal.ofReal_le_ofReal
     (rpow_le_rpow_of_nonpos y0 ht.1.le (by linarith : p - 2 ≤ 0))).trans_eq ?_
    rw [setLIntegral_const, volume_Ioo, add_sub_cancel_left]
   rw [ENNReal.ofReal_le_ofReal_iff (by positivity), mul_comm] at le
   exact le.trans (mul_le_mul_of_nonneg_right
    (le_mul_of_one_le_left z0.le (by linarith)) (rpow_nonneg y0.le _))
  ·refine (key z y y0 zy (mul_comm _ _) (by unfold kernel; ring) ?_).trans
    (mul_le_mul_of_nonneg_left ((mul_comm _ _).trans_le
     (le_add_of_nonneg_left (by positivity))) C0)
   have h1 : (y + z) ^ (p - 1) ≤ 2 * z ^ (p - 1) := by
    refine (rpow_le_rpow (by linarith) (by linarith : y + z ≤ 2 * z) (by linarith)).trans ?_
    rw [mul_rpow zero_le_two z0.le]
    refine mul_le_mul_of_nonneg_right ?_ (rpow_nonneg z0.le _)
    simpa only [rpow_one] using
     rpow_le_rpow_of_exponent_le one_le_two (by linarith : p - 1 ≤ 1)
   have e : C / 2 * z * z ^ (p - 2) = 2 * z ^ (p - 1) / (p - 1) := by
    rw [hC, show p - 1 = 1 + (p - 2) by ring, rpow_add z0, rpow_one]; ring
   rw [e]
   exact div_le_div_of_nonneg_right (by linarith [rpow_nonneg y0.le (p - 1)]) (by linarith)
 have le : (∫⁻ y, ∫⁻ z, momT α β (momh p 0) y z ∂ν ∂ν) ≤
   ∫⁻ y, ∫⁻ z, ENNReal.ofReal C * (f y * g z + g y * f z) ∂ν ∂ν :=
  lintegral_mono_ae ((mom_ae_pos P).mono fun y hy =>
   lintegral_mono_ae ((mom_ae_pos P).mono fun z hz => bound y z hy hz))
 refine ne_top_of_le_ne_top ?_ le
 have If : (∫⁻ x, f x ∂ν) ≠ ⊤ := (mom_int_iff P _).mp ir
 have Ig : (∫⁻ x, g x ∂ν) ≠ ⊤ := (mom_int_iff P _).mp ib
 simp only [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
 rw [mom_prod mf mg]
 exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top
  (ENNReal.mul_ne_top ENNReal.ofNat_ne_top (ENNReal.mul_ne_top If Ig))
lemma mom_int_two {α β : ℝ} {ν : Measure ℝ} (P : WP α β ν) (hab : β ≤ α) (ha : α < 1)
  (ia : Integrable (fun x => x ^ α) ν) (ib : Integrable (fun x => x ^ (1 + β)) ν) :
  Integrable (fun x => x ^ (2:ℝ)) ν := by
 have it : ∀ n : ℕ, ∃ q : ℝ, min 2 (1 + n * (1 - α)) ≤ q ∧ 1 ≤ q ∧
   Integrable (fun x => x ^ q) ν := by
  intro n
  induction n with
  | zero => exact ⟨1, by norm_num, le_rfl, mom_int_one P⟩
  | succ n ih =>
   obtain ⟨q, h, q1, iq⟩ := ih
   refine ⟨_, ?_, le_min one_le_two (by linarith), mom_step P hab ha ia ib q1 iq⟩
   push_cast
   refine le_min (min_le_left _ _) ?_
   rcases min_le_iff.1 h with h | h
   ·exact (min_le_left _ _).trans (by linarith)
   ·exact (min_le_right _ _).trans (by linarith)
 obtain ⟨n, hn⟩ := exists_nat_gt (1 / (1 - α))
 rw [div_lt_iff₀ (by linarith)] at hn
 obtain ⟨q, h, _, iq⟩ := it n
 rw [min_eq_left (by linarith)] at h
 exact mom_between P (mom_int_one P) iq one_le_two h
theorem moments_neg {α β : ℝ} {ν : Measure ℝ} (hb : -1 < β) (h0 : β < 0) (hab : β ≤ α) (ha : α < 1)
  (P : WP α β ν) {p : ℝ} (hp : p ≤ 2) : Integrable (fun x => x ^ p) ν := by
 rcases lt_or_ge p 1 with h | h
 ·exact mom_small P h0 h
 ·exact mom_between P (mom_int_one P)
   (mom_int_two P hab ha (mom_small P h0 ha) (mom_small P h0 (by linarith))) h hp
theorem moments_zero {α : ℝ} {ν : Measure ℝ} (h0 : 0 ≤ α) (ha : α < 1) (P : WP α 0 ν)
  {p : ℝ} (h1 : α ≤ p) (hp : p ≤ 2) : Integrable (fun x => x ^ p) ν := by
 have ia := mom_alpha_zero ha P
 have i2 := mom_int_two P h0 ha ia (by rw [add_zero]; exact mom_int_one P)
 exact mom_between P ia i2 h1 hp
theorem mom_pos {α β : ℝ} {ν : Measure ℝ} (P : WP α β ν) {p : ℝ}
  (i : Integrable (fun x => x ^ p) ν) : 0 < Mom ν p := by
 rw [Mom, integral_pos_iff_support_of_nonneg_ae (mom_nn P p) i,
  measure_congr (eventuallyEq_univ.2 ((mom_ae_pos P).mono fun x hx =>
   (rpow_pos_of_pos hx p).ne') : Function.support (fun x => x ^ p) =ᵐ[ν] (univ : Set ℝ))]
 exact Measure.measure_univ_pos.2 (mom_ne_zero P)
theorem mom_two {α β : ℝ} {ν : Measure ℝ} (P : WP α β ν) (i : Integrable (fun x => x ^ (2:ℝ)) ν)
  (ia : Integrable (fun x => x ^ (1 + α)) ν) (ib : Integrable (fun x => x ^ (1 + β)) ν) :
  Mom ν 2 = 2 * Mom ν (1 + α) * Mom ν (1 + β) := by
 have := P.sfin
 have M0 : ∀ r : ℝ, 0 ≤ Mom ν r := fun r => integral_nonneg_of_ae (mom_nn P r)
 have val : ∀ r : ℝ, Integrable (fun x => x ^ r) ν →
   (∫⁻ x, ENNReal.ofReal (x ^ r) ∂ν) = ENNReal.ofReal (Mom ν r) := fun r ir =>
  (ofReal_integral_eq_lintegral_ofReal ir (mom_nn P r)).symm
 set f : ℝ → ℝ≥0∞ := fun x => ENNReal.ofReal (x ^ (1 + α)) with hf
 set g : ℝ → ℝ≥0∞ := fun x => ENNReal.ofReal (x ^ (1 + β)) with hg
 have mf : Measurable f := (measurable_id.pow_const _).ennreal_ofReal
 have mg : Measurable g := (measurable_id.pow_const _).ennreal_ofReal
 have w := P.weak (fun _ => 1) measurable_const
 simp only [mul_one, setLIntegral_one, volume_Ioo, add_sub_cancel_left] at w
 have rhs : (∫⁻ y, ∫⁻ z, ENNReal.ofReal (y * kernel α β y z) * ENNReal.ofReal z ∂ν ∂ν)
   = ∫⁻ y, ∫⁻ z, (f y * g z + g y * f z) ∂ν ∂ν := by
  refine lintegral_congr_ae ((mom_ae_pos P).mono fun y hy =>
   lintegral_congr_ae ((mom_ae_pos P).mono fun z hz => ?_))
  have K0 : 0 ≤ y * kernel α β y z := by unfold kernel; positivity
  simp only [hf, hg]
  rw [← ENNReal.ofReal_mul K0, ← ENNReal.ofReal_mul (rpow_nonneg hy.le _),
   ← ENNReal.ofReal_mul (rpow_nonneg hy.le _),
   ← ENNReal.ofReal_add (by positivity) (by positivity)]
  congr 1
  simp only [kernel, rpow_add hy, rpow_add hz, rpow_one]
  ring
 simp only [← rpow_two] at w
 rw [val 2 i, rhs, mom_prod mf mg, val _ ia, val _ ib, ← ENNReal.ofReal_mul (M0 _),
  ← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_mul zero_le_two] at w
 rw [(ENNReal.ofReal_eq_ofReal_iff (M0 _)
  (mul_nonneg zero_le_two (mul_nonneg (M0 _) (M0 _)))).mp w]
 ring
end Smol1
end
section
open MeasureTheory Set Filter
open scoped ENNReal
namespace Smol1
open Real
open Bio.smoluchowski_self_similar_uniqueness
lemma fi_mom_step {α β : ℝ} {ν : Measure ℝ} (P : WP α β ν) (h0 : 0 < β) (hab : β ≤ α) {p : ℝ}
  (p1 : 1 < p) (p2 : p ≤ 2) (ir : Integrable (fun x => x ^ (p - 1 + α + β)) ν) :
  Integrable (fun x => x ^ p) ν := by
 have := P.sfin
 have a0 : 0 ≤ α := h0.le.trans hab
 set C := 4 / (p - 1) with hC
 have C2 : 2 ≤ C := by
  rw [hC, le_div_iff₀ (by linarith)]; linarith
 have C0 : 0 ≤ C := by linarith
 set h : ℝ → ℝ≥0∞ := fun t => ENNReal.ofReal (t ^ (p - 2)) with hh
 have mh : Measurable h := (measurable_id.pow_const _).ennreal_ofReal
 have lhs : ∫⁻ x, ENNReal.ofReal (x ^ p) ∂ν = ∫⁻ y, ∫⁻ z, momT α β h y z ∂ν ∂ν := by
  unfold momT
  rw [← P.weak h mh]
  refine lintegral_congr_ae ((mom_ae_pos P).mono fun x hx => ?_)
  simp only [hh]
  rw [← ENNReal.ofReal_mul (sq_nonneg x), ← rpow_two, ← rpow_add hx, add_sub_cancel]
 rw [mom_int_iff P, lhs]
 set f : ℝ → ℝ≥0∞ := fun x => ENNReal.ofReal (x ^ (p - 1 + α + β)) with hf
 set g : ℝ → ℝ≥0∞ := fun x => ENNReal.ofReal (x ^ (1:ℝ)) with hg
 have mf : Measurable f := (measurable_id.pow_const _).ennreal_ofReal
 have mg : Measurable g := (measurable_id.pow_const _).ennreal_ofReal
 have bound : ∀ y z : ℝ, 0 < y → 0 < z →
   momT α β h y z ≤ ENNReal.ofReal C * (f y * g z + g y * f z) := by
  intro y z y0 z0
  have yz : y ≤ y + z := by linarith
  have K0 : 0 ≤ y * kernel α β y z := by unfold kernel; positivity
  set I := ((y + z) ^ (p - 1) - y ^ (p - 1)) / (p - 1) with hI
  have H : (∫⁻ t in Ioo y (y + z), h t) = ENNReal.ofReal I := mom_ftc y0 yz p1.ne'
  have I0 : 0 ≤ I :=
   div_nonneg (sub_nonneg.mpr (rpow_le_rpow y0.le yz (by linarith))) (by linarith)
  have key : ∀ M m : ℝ, 0 < m → m ≤ M → y * z = M * m →
    kernel α β y z = M ^ α * m ^ β + m ^ α * M ^ β → I ≤ C / 2 * z * M ^ (p - 2) →
    y * kernel α β y z * I ≤ C * (M ^ (p - 1 + α + β) * m) := by
   intro M m m0 mM e k hI'
   have M0 := m0.trans_le mM
   have k1 : M ^ α * m ^ β ≤ M ^ α * M ^ β :=
    mul_le_mul_of_nonneg_left (rpow_le_rpow m0.le mM h0.le) (rpow_nonneg M0.le _)
   have k2 : m ^ α * M ^ β ≤ M ^ α * M ^ β :=
    mul_le_mul_of_nonneg_right (rpow_le_rpow m0.le mM a0) (rpow_nonneg M0.le _)
   have K : kernel α β y z ≤ 2 * (M ^ α * M ^ β) := by linarith
   refine (mul_le_mul (mul_le_mul_of_nonneg_left K y0.le) hI' I0 (by positivity)).trans_eq ?_
   have a1 : M ^ (p - 1 + α + β) = M * M ^ α * M ^ β * M ^ (p - 2) := by
    rw [show p - 1 + α + β = 1 + α + β + (p - 2) by ring, rpow_add M0, rpow_add M0,
     rpow_add M0, rpow_one]
   rw [a1]
   linear_combination (C * M ^ α * M ^ β * M ^ (p - 2)) * e
  rw [momT, H, ← ENNReal.ofReal_mul K0]
  simp only [hf, hg, rpow_one]
  rw [← ENNReal.ofReal_mul (rpow_nonneg y0.le _), ← ENNReal.ofReal_mul y0.le,
   ← ENNReal.ofReal_add (by positivity) (by positivity), ← ENNReal.ofReal_mul C0]
  refine ENNReal.ofReal_le_ofReal ?_
  rcases le_total z y with zy | zy
  ·refine (key y z z0 zy rfl (by unfold kernel; ring) ?_).trans
    (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (by positivity)) C0)
   have le : ENNReal.ofReal I ≤ ENNReal.ofReal (y ^ (p - 2) * z) := by
    rw [← H, ENNReal.ofReal_mul (rpow_nonneg y0.le _)]
    refine (setLIntegral_mono measurable_const fun t ht => ENNReal.ofReal_le_ofReal
     (rpow_le_rpow_of_nonpos y0 ht.1.le (by linarith : p - 2 ≤ 0))).trans_eq ?_
    rw [setLIntegral_const, volume_Ioo, add_sub_cancel_left]
   rw [ENNReal.ofReal_le_ofReal_iff (by positivity), mul_comm] at le
   exact le.trans (mul_le_mul_of_nonneg_right
    (le_mul_of_one_le_left z0.le (by linarith)) (rpow_nonneg y0.le _))
  ·refine (key z y y0 zy (mul_comm _ _) (by unfold kernel; ring) ?_).trans
    (mul_le_mul_of_nonneg_left ((mul_comm _ _).trans_le
     (le_add_of_nonneg_left (by positivity))) C0)
   have h1 : (y + z) ^ (p - 1) ≤ 2 * z ^ (p - 1) := by
    refine (rpow_le_rpow (by linarith) (by linarith : y + z ≤ 2 * z) (by linarith)).trans ?_
    rw [mul_rpow zero_le_two z0.le]
    refine mul_le_mul_of_nonneg_right ?_ (rpow_nonneg z0.le _)
    simpa only [rpow_one] using
     rpow_le_rpow_of_exponent_le one_le_two (by linarith : p - 1 ≤ 1)
   have e : C / 2 * z * z ^ (p - 2) = 2 * z ^ (p - 1) / (p - 1) := by
    rw [hC, show p - 1 = 1 + (p - 2) by ring, rpow_add z0, rpow_one]; ring
   rw [e]
   exact div_le_div_of_nonneg_right (by linarith [rpow_nonneg y0.le (p - 1)]) (by linarith)
 have le : (∫⁻ y, ∫⁻ z, momT α β h y z ∂ν ∂ν) ≤
   ∫⁻ y, ∫⁻ z, ENNReal.ofReal C * (f y * g z + g y * f z) ∂ν ∂ν :=
  lintegral_mono_ae ((mom_ae_pos P).mono fun y hy =>
   lintegral_mono_ae ((mom_ae_pos P).mono fun z hz => bound y z hy hz))
 refine ne_top_of_le_ne_top ?_ le
 have If : (∫⁻ x, f x ∂ν) ≠ ⊤ := (mom_int_iff P _).mp ir
 have Ig : (∫⁻ x, g x ∂ν) ≠ ⊤ := (mom_int_iff P _).mp (mom_int_one P)
 simp only [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
 rw [mom_prod mf mg]
 exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top
  (ENNReal.mul_ne_top ENNReal.ofNat_ne_top (ENNReal.mul_ne_top If Ig))
theorem moments_pos {α β : ℝ} {ν : Measure ℝ} (h0 : 0 < β) (hab : β ≤ α) (hs : α + β < 1) (P : WP α β ν)
  {p : ℝ} (h1 : 1 ≤ p) (hp : p ≤ 2) : Integrable (fun x => x ^ p) ν := by
 set d := 1 - (α + β) with hd
 have d0 : 0 < d := by rw [hd]; linarith
 have key : ∀ n : ℕ, Integrable (fun x => x ^ (min 2 (1 + n * d))) ν := by
  intro n
  induction n with
  | zero => simpa using mom_int_one P
  | succ n ih =>
   have nd : 0 ≤ (n:ℝ) * d := mul_nonneg (Nat.cast_nonneg n) d0.le
   set q := min 2 (1 + (n:ℝ) * d) with hq
   have q1 : 1 ≤ q := le_min one_le_two (by linarith)
   have e : min 2 (1 + ((n + 1 : ℕ) : ℝ) * d) = min 2 (q + d) := by
    rw [hq, ← min_add_add_right, ← min_assoc, min_eq_left (show (2:ℝ) ≤ 2 + d by linarith)]
    push_cast; ring_nf
   rw [e]
   have p1 : 1 < min 2 (q + d) := lt_min one_lt_two (by linarith)
   refine fi_mom_step P h0 hab p1 (min_le_left _ _) (mom_between P (mom_int_one P) ih ?_ ?_)
   ·have : 1 - (α + β) + 1 ≤ min 2 (q + d) := le_min (by linarith) (by linarith)
    linarith
   ·have := min_le_right 2 (q + d)
    linarith
 obtain ⟨n, hn⟩ := exists_nat_gt (1 / d)
 rw [div_lt_iff₀ d0] at hn
 have k := key n
 rw [min_eq_left (show (2:ℝ) ≤ 1 + n * d by linarith)] at k
 exact mom_between P (mom_int_one P) k h1 hp
end Smol1
end
section
open MeasureTheory Set Filter Topology
open scoped ENNReal
namespace Smol1
open Real
noncomputable section
def k0 (v : ℝ) : ℝ := 1 - exp (-v)
def k1 (v : ℝ) : ℝ := exp (-v) - 1 + v
def k2 (v : ℝ) : ℝ := v ^ 2 / 2 - k1 v
lemma continuous_k0 : Continuous k0 := by unfold k0; fun_prop
lemma continuous_k1 : Continuous k1 := by unfold k1; fun_prop
@[simp] lemma k0_zero : k0 0 = 0 := by simp [k0]
lemma k0_nonneg {v : ℝ} (h : 0 ≤ v) : 0 ≤ k0 v :=
 sub_nonneg.2 (exp_le_one_iff.2 (neg_nonpos.2 h))
lemma k0_pos {v : ℝ} (h : 0 < v) : 0 < k0 v :=
 sub_pos.2 (exp_lt_one_iff.2 (neg_neg_of_pos h))
lemma k0_le_one (v : ℝ) : k0 v ≤ 1 := sub_le_self _ (exp_pos _).le
lemma k0_le_self (v : ℝ) : k0 v ≤ v := by
 have := add_one_le_exp (-v); unfold k0; linarith
lemma k0_mono {a b : ℝ} (h : a ≤ b) : k0 a ≤ k0 b :=
 sub_le_sub_left (exp_le_exp.2 (neg_le_neg h)) _
def psi (v : ℝ) : ℝ := ∫ t in (0:ℝ)..1, (1 - t) * exp (-(t * v))
lemma continuous_psi : Continuous psi := by
 unfold psi
 exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
  (f := fun v t : ℝ => (1 - t) * exp (-(t * v))) (by unfold Function.uncurry; fun_prop) 0 1
lemma psi_intble (v : ℝ) : IntervalIntegrable (fun t : ℝ => (1 - t) * exp (-(t * v)))
 volume 0 1 := Continuous.intervalIntegrable (by fun_prop) _ _
lemma k1_eq_psi (v : ℝ) : k1 v = v ^ 2 * psi v := by
 have D : ∀ t : ℝ, HasDerivAt (fun t => exp (-(t * v)) * (1 - (1 - t) * v))
   (v ^ 2 * ((1 - t) * exp (-(t * v)))) t := by
  intro t
  have a : HasDerivAt (fun t => exp (-(t * v))) (exp (-(t * v)) * -(1 * v)) t :=
   (((hasDerivAt_id t).mul_const v).neg).exp
  have b : HasDerivAt (fun t : ℝ => 1 - (1 - t) * v) (-((0 - 1) * v)) t :=
   (((hasDerivAt_const t (1:ℝ)).sub (hasDerivAt_id t)).mul_const v).const_sub 1
  exact (a.mul b).congr_deriv (by ring)
 have E := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := 1) (fun t _ => D t)
  (Continuous.intervalIntegrable (by fun_prop) _ _)
 rw [intervalIntegral.integral_const_mul] at E
 unfold psi k1
 rw [E]; simp; ring
lemma psi_anti {a b : ℝ} (h : a ≤ b) : psi b ≤ psi a := by
 refine intervalIntegral.integral_mono_on zero_le_one (psi_intble b) (psi_intble a) fun t ht => ?_
 refine mul_le_mul_of_nonneg_left (exp_le_exp.2 ?_) (by linarith [ht.2])
 have := mul_le_mul_of_nonneg_left h ht.1
 linarith
lemma psi_zero : psi 0 = 1 / 2 := by
 simp only [psi, mul_zero, neg_zero, exp_zero, mul_one]
 rw [intervalIntegral.integral_sub intervalIntegrable_const intervalIntegral.intervalIntegrable_id]
 norm_num
lemma psi_pos (v : ℝ) : 0 < psi v := by
 refine intervalIntegral.intervalIntegral_pos_of_pos_on (psi_intble v) (fun t ht => ?_) one_pos
 exact mul_pos (by linarith [ht.2]) (exp_pos _)
lemma psi_le_half {v : ℝ} (h : 0 ≤ v) : psi v ≤ 1 / 2 := psi_zero ▸ psi_anti h
lemma k1_nonneg (v : ℝ) : 0 ≤ k1 v := by
 have := add_one_le_exp (-v); unfold k1; linarith
lemma k2_nonneg {v : ℝ} (h : 0 ≤ v) : 0 ≤ k2 v := by
 have := mul_le_mul_of_nonneg_left (psi_le_half h) (sq_nonneg v)
 unfold k2; rw [k1_eq_psi]; linarith
def HasK (k : ℝ → ℝ) (p C : ℝ) : Prop :=
 IntegrableOn (fun v => k v * v ^ (-1 - p)) (Ioi 0) ∧
  ∫ v in Ioi (0:ℝ), k v * v ^ (-1 - p) = C
lemma hasK_scale {k : ℝ → ℝ} {p C x : ℝ} (h : HasK k p C) (hx : 0 < x) :
  IntegrableOn (fun u => k (u * x) * u ^ (-1 - p)) (Ioi 0) ∧
   ∫ u in Ioi (0:ℝ), k (u * x) * u ^ (-1 - p) = x ^ p * C := by
 obtain ⟨hi, he⟩ := h
 have e : EqOn (fun u => x ^ (1 + p) * (k (u * x) * (u * x) ^ (-1 - p)))
   (fun u => k (u * x) * u ^ (-1 - p)) (Ioi 0) := fun u hu => by
  have := (rpow_pos_of_pos hx (1 + p)).ne'
  simp only [mul_rpow (le_of_lt hu) hx.le]
  rw [show -1 - p = -(1 + p) by ring, rpow_neg hx.le]
  field_simp
 have I : IntegrableOn (fun u => k (u * x) * (u * x) ^ (-1 - p)) (Ioi 0) :=
  (integrableOn_Ioi_comp_mul_right_iff (fun v => k v * v ^ (-1 - p)) 0 hx).2 (by rwa [zero_mul])
 refine ⟨IntegrableOn.congr_fun (I.const_mul (x ^ (1 + p))) e measurableSet_Ioi, ?_⟩
 rw [← setIntegral_congr_fun measurableSet_Ioi e, integral_const_mul,
  integral_comp_mul_right_Ioi (fun v => k v * v ^ (-1 - p)) 0 hx, zero_mul, he, smul_eq_mul,
  rpow_add hx, rpow_one]
 field_simp
lemma swap_nn {μ ν : Measure ℝ} [SFinite μ] [SFinite ν] {F : ℝ → ℝ → ℝ}
  (Fm : Measurable (Function.uncurry F))
  (h : ∀ᵐ x ∂ν, Integrable (fun u => F u x) μ ∧ ∀ᵐ u ∂μ, 0 ≤ F u x)
  (g : Integrable (fun x => ∫ u, F u x ∂μ) ν) : Integrable (Function.uncurry F) (μ.prod ν) :=
 (integrable_prod_iff' Fm.aestronglyMeasurable).2 ⟨h.mono fun _ h => h.1,
  g.congr (h.mono fun _ h => integral_congr_ae
   (h.2.mono fun _ hu => (norm_of_nonneg hu).symm))⟩
lemma frac_pos {k : ℝ → ℝ} {p C s : ℝ} {ρ : Measure ℝ} [SFinite ρ] (h : HasK k p C)
  (kc : Continuous k) (kn : ∀ v, 0 ≤ v → 0 ≤ k v) (hρ : ∀ᵐ x ∂ρ, 0 < x)
  (hi : Integrable (fun x => x ^ p * exp (-(s * x))) ρ) :
  IntegrableOn (fun u => (∫ x, exp (-(s * x)) * k (u * x) ∂ρ) * u ^ (-1 - p)) (Ioi 0) ∧
   ∫ u in Ioi (0:ℝ), (∫ x, exp (-(s * x)) * k (u * x) ∂ρ) * u ^ (-1 - p)
    = C * ∫ x, x ^ p * exp (-(s * x)) ∂ρ := by
 set F : ℝ → ℝ → ℝ := fun u x => exp (-(s * x)) * (k (u * x) * u ^ (-1 - p)) with hF
 have Fm : Measurable (Function.uncurry F) :=
  (by fun_prop : Measurable fun z : ℝ × ℝ => exp (-(s * z.2))).mul
   ((kc.measurable.comp (measurable_fst.mul measurable_snd)).mul (measurable_fst.pow_const _))
 have inner : ∀ x : ℝ, 0 < x → ∫ u in Ioi (0:ℝ), F u x = C * (x ^ p * exp (-(s * x))) := by
  intro x hx
  simp only [hF]
  rw [integral_const_mul, (hasK_scale h hx).2]; ring
 have J : Integrable (Function.uncurry F) ((volume.restrict (Ioi 0)).prod ρ) := by
  refine swap_nn Fm (hρ.mono fun x hx => ⟨(hasK_scale h hx).1.const_mul _, ?_⟩)
   ((hi.const_mul C).congr (hρ.mono fun x hx => (inner x hx).symm))
  refine (ae_restrict_iff' measurableSet_Ioi).2 (.of_forall fun u (hu : 0 < u) => ?_)
  exact mul_nonneg (exp_pos _).le
   (mul_nonneg (kn _ (mul_pos hu hx).le) (rpow_nonneg hu.le _))
 have e : ∀ u : ℝ, ∫ x, F u x ∂ρ
   = (∫ x, exp (-(s * x)) * k (u * x) ∂ρ) * u ^ (-1 - p) := by
  intro u
  rw [← integral_mul_const]
  exact integral_congr_ae (.of_forall fun x => by simp only [hF]; ring)
 refine ⟨J.integral_prod_left.congr (.of_forall e), ?_⟩
 rw [← integral_congr_ae (.of_forall e), integral_integral_swap J,
  integral_congr_ae (g := fun x => C * (x ^ p * exp (-(s * x))))
   (hρ.mono fun x hx => inner x hx), integral_const_mul]
lemma hasK_prim {g G : ℝ → ℝ} {p C : ℝ} (hp : 0 < p) (hg : Continuous g)
  (g0 : ∀ t, 0 ≤ t → 0 ≤ g t) (hG : ∀ v, 0 < v → ∫ t in (0:ℝ)..v, g t = G v)
  (h : HasK g (p - 1) C) : HasK G p (C / p) := by
 have A := frac_pos (ρ := volume.restrict (Ioc (0:ℝ) 1)) (s := 0) h hg g0
  ((ae_restrict_iff' measurableSet_Ioc).2 (.of_forall fun x hx => hx.1))
  (by
   simp only [zero_mul, neg_zero, exp_zero, mul_one]
   exact (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).1
    (intervalIntegral.intervalIntegrable_rpow' (by linarith)))
 simp only [zero_mul, neg_zero, exp_zero, one_mul, mul_one,
  ← intervalIntegral.integral_of_le zero_le_one] at A
 have e : EqOn (fun u => (∫ x in (0:ℝ)..1, g (u * x)) * u ^ (-1 - (p - 1)))
   (fun v => G v * v ^ (-1 - p)) (Ioi 0) := by
  intro u (hu : 0 < u)
  have := hu.ne'
  simp only
  rw [intervalIntegral.integral_comp_mul_left _ hu.ne', mul_zero, mul_one, hG u hu, smul_eq_mul,
   show -1 - (p - 1) = -1 - p + 1 by ring, rpow_add hu, rpow_one]
  field_simp
 refine ⟨A.1.congr_fun e measurableSet_Ioi, ?_⟩
 rw [← setIntegral_congr_fun measurableSet_Ioi e, A.2, integral_rpow (Or.inl (by linarith)),
  sub_add_cancel, one_rpow, zero_rpow hp.ne', sub_zero, mul_one_div]
lemma hasK_exp {p : ℝ} (hp : p < 1) :
  HasK (fun t => exp (-t)) (p - 1) (Gamma (1 - p)) := by
 have e : ∀ t : ℝ, exp (-t) * t ^ (-1 - (p - 1)) = exp (-t) * t ^ ((1 - p) - 1) := by
  intro t; congr 2; ring
 unfold HasK
 simp only [e]
 exact ⟨GammaIntegral_convergent (by linarith), (Gamma_eq_integral (by linarith)).symm⟩
def C0 (p : ℝ) : ℝ := Gamma (1 - p) / p
def C1 (p : ℝ) : ℝ := C0 (p - 1) / p
def C2 (p : ℝ) : ℝ := C1 (p - 1) / p
lemma C0_pos {p : ℝ} (h0 : 0 < p) (h1 : p < 1) : 0 < C0 p :=
 div_pos (Gamma_pos_of_pos (by linarith)) h0
lemma hasK_k0 {p : ℝ} (h0 : 0 < p) (h1 : p < 1) : HasK k0 p (C0 p) := by
 refine hasK_prim h0 (g := fun t => exp (-t)) (by fun_prop) (fun t _ => (exp_pos _).le)
  (fun v _ => ?_) (hasK_exp h1)
 rw [intervalIntegral.integral_comp_neg (f := exp), integral_exp]
 simp [k0]
lemma hasK_k1 {p : ℝ} (h0 : 1 < p) (h1 : p < 2) : HasK k1 p (C1 p) := by
 refine hasK_prim (by linarith) (g := k0) continuous_k0 (fun _ => k0_nonneg)
  (fun v _ => ?_) (hasK_k0 (by linarith) (by linarith))
 unfold k0
 rw [intervalIntegral.integral_sub (Continuous.intervalIntegrable (by fun_prop) _ _)
   (Continuous.intervalIntegrable (by fun_prop) _ _),
  intervalIntegral.integral_comp_neg (f := exp), integral_exp]
 simp [k1]; ring
structure Adm (P : ℝ) (ρ : Measure ℝ) : Prop where
 fin : IsFiniteMeasure ρ
 pos : ∀ᵐ x ∂ρ, 0 < x
 int : ∀ p : ℝ, 0 ≤ p → p ≤ P → Integrable (fun x => x ^ p) ρ
def Fm (ρ : Measure ℝ) (s : ℝ) : ℝ := ∫ x, k0 (s * x) ∂ρ
lemma Adm.intK0 {P : ℝ} {ρ : Measure ℝ} (A : Adm P ρ) {s : ℝ} (hs : 0 ≤ s) : Integrable (fun x => k0 (s * x)) ρ := by
 have := A.fin
 refine (integrable_const (1:ℝ)).mono' ?_ ?_
 ·exact (continuous_k0.comp (by fun_prop : Continuous fun x : ℝ => s * x)).aestronglyMeasurable
 ·filter_upwards [A.pos] with x hx
  rw [norm_of_nonneg (k0_nonneg (mul_nonneg hs hx.le))]
  exact k0_le_one _
lemma exp_k0 (s u x : ℝ) :
  exp (-(s * x)) * k0 (u * x) = k0 ((s + u) * x) - k0 (s * x) := by
 unfold k0
 rw [add_mul, neg_add, exp_add]; ring
lemma H0 {P : ℝ} {ρ : Measure ℝ} (A : Adm P ρ) {s u : ℝ} (hs : 0 ≤ s) (hu : 0 ≤ u) :
  ∫ x, exp (-(s * x)) * k0 (u * x) ∂ρ = Fm ρ (s + u) - Fm ρ s := by
 simp only [exp_k0]
 exact integral_sub (A.intK0 (add_nonneg hs hu)) (A.intK0 hs)
end
end Smol1
end
section
open MeasureTheory Set Filter Topology Real
open scoped ENNReal
namespace Smol1
noncomputable section
lemma ra_tr_int {ν : Measure ℝ} (pos : ∀ᵐ x ∂ν, 0 < x) {p s : ℝ} (hs : 0 ≤ s)
  (i : Integrable (fun x => x ^ (p + 1)) ν) : Integrable (fun x => k0 (s * x) * x ^ p) ν := by
 refine Integrable.mono' (i.const_mul s)
  ((continuous_k0.comp (continuous_const.mul continuous_id)).measurable.mul
   (measurable_id.pow_const p)).aestronglyMeasurable ?_
 filter_upwards [pos] with x hx
 have h := mul_nonneg hs hx.le
 rw [Real.norm_of_nonneg (mul_nonneg (k0_nonneg h) (rpow_nonneg hx.le _)), rpow_add hx,
  rpow_one, mul_comm (x ^ p), ← mul_assoc]
 exact mul_le_mul_of_nonneg_right (k0_le_self _) (rpow_nonneg hx.le _)
lemma ra_int_pos {α β : ℝ} {μ : Measure ℝ} (P : WP α β μ) {f : ℝ → ℝ} (i : Integrable f μ)
  (h : ∀ x, 0 < x → 0 < f x) : 0 < ∫ x, f x ∂μ := by
 have pos := mom_ae_pos P
 have nn : 0 ≤ᵐ[μ] f := by
  filter_upwards [pos] with x hx
  exact (h x hx).le
 refine (integral_nonneg_of_ae nn).lt_of_ne fun e => ?_
 have z := (integral_eq_zero_iff_of_nonneg_ae nn i).1 e.symm
 have : μ = 0 := by
  refine Measure.measure_univ_eq_zero.1 (measure_eq_zero_iff_ae_notMem.2 ?_)
  filter_upwards [pos, z] with x hx e
  exact absurd e (h x hx).ne'
 exact P.mass_ne_zero (by rw [this, lintegral_zero_measure])
lemma ra_tr_pos {α β p s : ℝ} {μ : Measure ℝ} (P : WP α β μ) (hs : 0 < s)
  (i : Integrable (fun x => x ^ (1 + p)) μ) : 0 < Tr μ p s :=
 ra_int_pos P (ra_tr_int (mom_ae_pos P) hs.le (by rwa [add_comm]))
  fun _ hx => mul_pos (k0_pos (mul_pos hs hx)) (rpow_pos_of_pos hx _)
end
end Smol1
end
section
open MeasureTheory Set Filter
open scoped ENNReal
namespace Smol1
open Real
open Bio.smoluchowski_self_similar_uniqueness
lemma tfE_le_one (u : ℝ) : (1 + u) * exp (-u) ≤ 1 := by
 have h := mul_le_mul_of_nonneg_right (add_one_le_exp u) (exp_pos (-u)).le
 rwa [← exp_add, add_neg_cancel, exp_zero, add_comm u] at h
lemma tf_int (s : ℝ) {y z : ℝ} (hy : 0 < y) (hz : 0 < z) :
  0 ≤ (1 - exp (-(s * y))) / y - (1 - exp (-(s * (y + z)))) / (y + z) ∧
  ∫⁻ t in Ioo y (y + z), ENNReal.ofReal ((1 - (1 + s * t) * exp (-(s * t))) / t ^ 2)
   = ENNReal.ofReal ((1 - exp (-(s * y))) / y
    - (1 - exp (-(s * (y + z)))) / (y + z)) := by
 have hyz : y ≤ y + z := by linarith
 have pos : ∀ t ∈ uIcc y (y + z), t ≠ 0 := fun t ht => by
  rw [uIcc_of_le hyz] at ht
  exact (hy.trans_le ht.1).ne'
 have nn : ∀ t : ℝ, 0 ≤ (1 - (1 + s * t) * exp (-(s * t))) / t ^ 2 := fun t =>
  div_nonneg (sub_nonneg.2 (tfE_le_one (s * t))) (sq_nonneg t)
 have hi : IntervalIntegrable (fun t => (1 - (1 + s * t) * exp (-(s * t))) / t ^ 2)
   volume y (y + z) :=
  (ContinuousOn.div (by fun_prop) (by fun_prop) fun t ht =>
   pow_ne_zero 2 (pos t ht)).intervalIntegrable
 have key := intervalIntegral.integral_eq_sub_of_hasDerivAt
  (f := fun t => -((1 - exp (-(s * t))) / t)) (fun t ht => by
   have ht0 := pos t ht
   refine ((((hasDerivAt_id t).const_mul s).neg.exp.const_sub 1).div
    (hasDerivAt_id t) ht0).neg.congr_deriv ?_
   simp only [id, Pi.neg_apply]
   field_simp
   ring) hi
 rw [neg_sub_neg] at key
 refine ⟨key ▸ intervalIntegral.integral_nonneg hyz fun t _ => nn t, ?_⟩
 rw [intervalIntegral.integral_of_le hyz, integral_Ioc_eq_integral_Ioo] at key
 rw [← ofReal_integral_eq_lintegral_ofReal
  ((intervalIntegrable_iff_integrableOn_Ioo_of_le hyz).1 hi) (.of_forall nn), key]
theorem transform_eq {α β : ℝ} {ν : Measure ℝ} (P : WP α β ν)
  (i1 : Integrable (fun x => x) ν) (i2 : Integrable (fun x => x ^ 2) ν)
  (ia : Integrable (fun x => x ^ (1 + α)) ν) (ib : Integrable (fun x => x ^ (1 + β)) ν)
  {s : ℝ} (hs : 0 < s) : Ef ν s = Tr ν α s * Tr ν β s := by
 have := P.sfin
 have pos := mom_ae_pos P
 set a : ℝ → ℝ := fun x => 1 - exp (-(s * x)) with ha
 have a0 : ∀ x, 0 < x → 0 ≤ a x := fun x hx =>
  sub_nonneg.2 (exp_le_one_iff.2 (neg_nonpos.2 (mul_pos hs hx).le))
 have a1 : ∀ x, a x ≤ s * x := fun x => by
  have := add_one_le_exp (-(s * x))
  simp only [ha]; linarith
 have n : ∀ (p x : ℝ), 0 < x → 0 ≤ a x * x ^ p := fun p x hx =>
  mul_nonneg (a0 x hx) (rpow_nonneg hx.le p)
 have nnA : ∀ p : ℝ, ∀ᵐ x ∂ν, 0 ≤ a x * x ^ p := fun p => pos.mono (n p)
 have trA : ∀ p : ℝ, Integrable (fun x => x ^ (1 + p)) ν →
   ∫⁻ x, ENNReal.ofReal (a x * x ^ p) ∂ν = ENNReal.ofReal (Tr ν p s) := fun p ip => by
  refine (ofReal_integral_eq_lintegral_ofReal ?_ (nnA p)).symm
  refine (ip.const_mul s).mono' (by fun_prop) (pos.mono fun x hx => ?_)
  rw [norm_of_nonneg (n p x hx), rpow_add hx, rpow_one, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right (a1 x) (rpow_nonneg hx.le p)
 have tr0 : ∀ p : ℝ, 0 ≤ Tr ν p s := fun p => integral_nonneg_of_ae (nnA p)
 have E0 : ∀ x, 0 ≤ 1 - (1 + s * x) * exp (-(s * x)) := fun x =>
  sub_nonneg.2 (tfE_le_one (s * x))
 have iE : Integrable (fun x => 1 - (1 + s * x) * exp (-(s * x))) ν := by
  refine (i1.const_mul s).mono' (by fun_prop) (pos.mono fun x hx => ?_)
  rw [norm_of_nonneg (E0 x)]
  have h1 := a1 x
  have h2 : 0 ≤ s * x * exp (-(s * x)) :=
   mul_nonneg (mul_pos hs hx).le (exp_pos _).le
  simp only [ha] at h1
  linarith
 have W := P.weak (fun t => ENNReal.ofReal ((1 - (1 + s * t) * exp (-(s * t))) / t ^ 2))
  (by fun_prop)
 have lhs : ∫⁻ x, ENNReal.ofReal (x ^ 2) *
   ENNReal.ofReal ((1 - (1 + s * x) * exp (-(s * x))) / x ^ 2) ∂ν
   = ENNReal.ofReal (Ef ν s) := by
  unfold Ef
  rw [ofReal_integral_eq_lintegral_ofReal iE (.of_forall E0)]
  refine lintegral_congr_ae (pos.mono fun x hx => ?_)
  simp only [← ENNReal.ofReal_mul (sq_nonneg x), mul_div_cancel₀ _ (pow_ne_zero 2 hx.ne')]
 set F : ℝ → ℝ → ℝ≥0∞ := fun y z => ENNReal.ofReal (y * kernel α β y z) *
  ENNReal.ofReal (a y / y - a (y + z) / (y + z)) with hF
 have mF : Measurable (Function.uncurry F) := by
  unfold Function.uncurry
  simp only [hF, ha, kernel]
  fun_prop
 have rhs : (∫⁻ y, (∫⁻ z, ENNReal.ofReal (y * kernel α β y z) * (∫⁻ t in Ioo y (y + z),
    ENNReal.ofReal ((1 - (1 + s * t) * exp (-(s * t))) / t ^ 2) ∂volume) ∂ν) ∂ν)
   = ∫⁻ y, ∫⁻ z, F y z ∂ν ∂ν :=
  lintegral_congr_ae (pos.mono fun y hy => lintegral_congr_ae (pos.mono fun z hz => by
   simp only [(tf_int s hy hz).2, hF, ha]))
 rw [lhs, rhs] at W
 have mA : ∀ p : ℝ, Measurable (fun x => ENNReal.ofReal (a x * x ^ p)) := fun p => by
  simp only [ha]; fun_prop
 have sym : (∫⁻ y, ∫⁻ z, F y z ∂ν ∂ν) + (∫⁻ y, ∫⁻ z, F y z ∂ν ∂ν)
   = 2 * (ENNReal.ofReal (Tr ν α s) * ENNReal.ofReal (Tr ν β s)) := by
  nth_rewrite 2 [lintegral_lintegral_swap mF.aemeasurable]
  rw [← lintegral_add_left (show Measurable (fun y => ∫⁻ z, F y z ∂ν) from mF.lintegral_prod_right'),
   ← trA α ia, ← trA β ib,
   ← mom_prod (mA α) (mA β)]
  have add : ∀ y, (∫⁻ z, F y z ∂ν) + (∫⁻ z, F z y ∂ν) = ∫⁻ z, F y z + F z y ∂ν := fun y =>
   (lintegral_add_left (mF.comp measurable_prodMk_left) _).symm
  simp only [add]
  refine lintegral_congr_ae (pos.mono fun y hy => lintegral_congr_ae (pos.mono fun z hz => ?_))
  have K0 : 0 ≤ kernel α β y z := by unfold kernel; positivity
  have Ks : kernel α β z y = kernel α β y z := by unfold kernel; ring
  have m1 : 0 ≤ a y / y - a (y + z) / (y + z) := (tf_int s hy hz).1
  have m2 : 0 ≤ a z / z - a (z + y) / (z + y) := (tf_int s hz hy).1
  have e1 : F y z + F z y = ENNReal.ofReal (kernel α β y z * (a y * a z)) := by
   simp only [hF]
   rw [Ks, ← ENNReal.ofReal_mul (mul_nonneg hy.le K0),
    ← ENNReal.ofReal_mul (mul_nonneg hz.le K0),
    ← ENNReal.ofReal_add (mul_nonneg (mul_nonneg hy.le K0) m1)
     (mul_nonneg (mul_nonneg hz.le K0) m2)]
   congr 1
   have hyz : y + z ≠ 0 := by positivity
   have hsum : a y + a z - a (y + z) = a y * a z := by
    simp only [ha]
    rw [mul_add, neg_add, exp_add]
    ring
   rw [← hsum, add_comm z y]
   have := hy.ne'
   have := hz.ne'
   field_simp
   ring
  simp only
  rw [e1, ← ENNReal.ofReal_mul (n α y hy), ← ENNReal.ofReal_mul (n β y hy),
   ← ENNReal.ofReal_add (mul_nonneg (n α y hy) (n β z hz)) (mul_nonneg (n β y hy) (n α z hz))]
  congr 1
  unfold kernel
  ring
 rw [← W, ← ENNReal.ofReal_mul (tr0 α), ← two_mul] at sym
 exact (ENNReal.ofReal_eq_ofReal_iff (integral_nonneg E0) (mul_nonneg (tr0 α) (tr0 β))).1
  ((ENNReal.mul_right_inj two_ne_zero ENNReal.ofNat_ne_top).1 sym)
end Smol1
end
section
open MeasureTheory Set Filter
open ProbabilityTheory
open scoped ENNReal Topology
namespace Smol1
open Real
lemma lap_moments {α β : Measure ℝ} [IsFiniteMeasure α] [IsFiniteMeasure β] {Y : ℝ → ℝ}
  (mY : Measurable Y) (hα : ∀ᵐ x ∂α, ‖Y x‖ ≤ 1) (hβ : ∀ᵐ x ∂β, ‖Y x‖ ≤ 1)
  (h : ∀ n : ℕ, ∫ x, Y x ^ n ∂α = ∫ x, Y x ^ n ∂β) : α.map Y = β.map Y := by
 have key : ∀ (ρ : Measure ℝ) [IsFiniteMeasure ρ], (∀ᵐ x ∂ρ, ‖Y x‖ ≤ 1) → ∀ z : ℂ,
   complexMGF Y ρ z = ∑' n : ℕ, z ^ n / n.factorial * ((∫ x, Y x ^ n ∂ρ : ℝ) : ℂ) := by
  intro ρ _ hρ z
  have b : ∀ n : ℕ, ∀ᵐ x ∂ρ, ‖z ^ n / n.factorial * ((Y x ^ n : ℝ) : ℂ)‖
    ≤ ‖z‖ ^ n / n.factorial := fun n => hρ.mono fun x hx => by
   rw [norm_mul, norm_div, norm_pow, Complex.norm_natCast, Complex.norm_real, norm_pow]
   exact mul_le_of_le_one_right (by positivity) (pow_le_one₀ (norm_nonneg _) hx)
  have i : ∀ n : ℕ, Integrable (fun x => z ^ n / n.factorial * ((Y x ^ n : ℝ) : ℂ)) ρ :=
   fun n => .of_bound (by fun_prop) _ (b n)
  have S : Summable fun n : ℕ => ∫ x, ‖z ^ n / n.factorial * ((Y x ^ n : ℝ) : ℂ)‖ ∂ρ := by
   refine .of_nonneg_of_le (fun n => integral_nonneg fun x => norm_nonneg _) (fun n => ?_)
    ((summable_pow_div_factorial ‖z‖).mul_right (ρ.real univ))
   refine (integral_mono_of_nonneg (.of_forall fun _ => norm_nonneg _) (integrable_const _)
    (b n)).trans_eq ?_
   rw [integral_const, smul_eq_mul, mul_comm]
  simp only [← integral_complex_ofReal, ← integral_const_mul]
  rw [integral_tsum_of_summable_integral_norm i S]
  refine integral_congr_ae (.of_forall fun x => ?_)
  simp only [Complex.exp_eq_exp_ℂ, NormedSpace.exp_eq_tsum_div, mul_pow, div_mul_eq_mul_div,
   Complex.ofReal_pow]
 refine Measure.ext_of_complexMGF_eq mY.aemeasurable mY.aemeasurable (funext fun z => ?_)
 simp only [key α hα, key β hβ, h]
lemma lap_deriv {q : ℝ} {μ : Measure ℝ} (pos : ∀ᵐ x ∂μ, 0 < x)
  (i : Integrable (fun x => x ^ (1 + q)) μ) {s : ℝ} (hs : 0 < s) :
  HasDerivAt (Tr μ q) (∫ x, x ^ (1 + q) * exp (-(s * x)) ∂μ) s := by
 have meas : ∀ t : ℝ, AEStronglyMeasurable (fun x => (1 - exp (-(t * x))) * x ^ q) μ :=
  fun t => (by fun_prop : Measurable _).aestronglyMeasurable
 have i0 : Integrable (fun x => (1 - exp (-(s * x))) * x ^ q) μ := by
  refine (i.const_mul s).mono' (meas s) (pos.mono fun x hx => ?_)
  have hq : 0 ≤ x ^ q := rpow_nonneg hx.le q
  have h1 : 0 ≤ 1 - exp (-(s * x)) :=
   sub_nonneg.2 (exp_le_one_iff.2 (neg_nonpos.2 (mul_pos hs hx).le))
  have h2 := add_one_le_exp (-(s * x))
  rw [norm_of_nonneg (mul_nonneg h1 hq), rpow_add hx, rpow_one, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right (by linarith) hq
 refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le
  (F := fun t x => (1 - exp (-(t * x))) * x ^ q)
  (F' := fun t x => x ^ (1 + q) * exp (-(t * x))) (bound := fun x => x ^ (1 + q))
  (Ioi_mem_nhds hs) (.of_forall meas) i0 ((by fun_prop : Measurable _).aestronglyMeasurable)
  (pos.mono fun x hx t (ht : 0 < t) => ?_) i (pos.mono fun x hx t _ => ?_)).2
 ·rw [norm_of_nonneg (mul_nonneg (rpow_nonneg hx.le _) (exp_pos _).le)]
  exact mul_le_of_le_one_right (rpow_nonneg hx.le _)
   (exp_le_one_iff.2 (neg_nonpos.2 (mul_pos ht hx).le))
 ·refine (((((hasDerivAt_id t).mul_const x).neg.exp).const_sub 1).mul_const
   (x ^ q)).congr_deriv ?_
  rw [rpow_add hx, rpow_one]
  simp only [Pi.neg_apply, id]; ring
theorem tr_injective {q : ℝ} {μ ν : Measure ℝ} (hμ : μ (Iic 0) = 0) (hν : ν (Iic 0) = 0)
  [SigmaFinite μ] [SigmaFinite ν]
  (iμ : Integrable (fun x => x ^ (1 + q)) μ) (iν : Integrable (fun x => x ^ (1 + q)) ν)
  (h : ∀ s, 0 < s → Tr μ q s = Tr ν q s) : μ = ν := by
 have pμ : ∀ᵐ x ∂μ, 0 < x := by simpa only [ae_iff, not_lt, Iic_def] using hμ
 have pν : ∀ᵐ x ∂ν, 0 < x := by simpa only [ae_iff, not_lt, Iic_def] using hν
 set w : ℝ → ℝ := fun x => x ^ (1 + q) * exp (-x) with hw
 set f : ℝ → ℝ≥0∞ := fun x => ENNReal.ofReal (w x) with hf
 have mw : Measurable w := by simp only [hw]; fun_prop
 have mf : Measurable f := mw.ennreal_ofReal
 have w0 : ∀ x : ℝ, 0 < x → 0 < w x := fun x hx =>
  mul_pos (rpow_pos_of_pos hx _) (exp_pos _)
 have fin : ∀ ρ : Measure ℝ, (∀ᵐ x ∂ρ, 0 < x) → Integrable (fun x => x ^ (1 + q)) ρ →
   IsFiniteMeasure (ρ.withDensity f) := by
  intro ρ pρ i
  refine isFiniteMeasure_withDensity_ofReal
   (i.mono' mw.aestronglyMeasurable (pρ.mono fun x hx => ?_)).2
  rw [norm_of_nonneg (w0 x hx).le]
  exact mul_le_of_le_one_right (rpow_nonneg hx.le _)
   (exp_le_one_iff.2 (neg_nonpos.2 hx.le))
 have := fin μ pμ iμ
 have := fin ν pν iν
 have back : ∀ (ρ : Measure ℝ), (∀ᵐ x ∂ρ, 0 < x) → (ρ.withDensity f).withDensity f⁻¹ = ρ :=
  fun ρ pρ => withDensity_inv_same mf
   (pρ.mono fun x hx => (ENNReal.ofReal_pos.2 (w0 x hx)).ne')
   (.of_forall fun _ => ENNReal.ofReal_ne_top)
 have e : MeasurableEmbedding (fun x : ℝ => exp (-x)) :=
  (by fun_prop : Continuous fun x : ℝ => exp (-x)).measurableEmbedding
   (fun x y hxy => neg_injective (exp_injective hxy))
 have tr : ∀ (ρ : Measure ℝ), (∀ᵐ x ∂ρ, 0 < x) → ∀ n : ℕ,
   ∫ x, exp (-x) ^ n ∂(ρ.withDensity f)
    = ∫ x, x ^ (1 + q) * exp (-(((n:ℝ) + 1) * x)) ∂ρ := by
  intro ρ pρ n
  rw [integral_withDensity_eq_integral_toReal_smul mf (.of_forall fun x => ENNReal.ofReal_lt_top)]
  refine integral_congr_ae (pρ.mono fun x hx => ?_)
  simp only [hf, ENNReal.toReal_ofReal (w0 x hx).le, smul_eq_mul]
  rw [hw, mul_assoc, ← exp_nat_mul, ← exp_add]
  congr 2
  ring
 have le1 : ∀ ρ : Measure ℝ, (∀ᵐ x ∂ρ, 0 < x) →
   ∀ᵐ x ∂(ρ.withDensity f), ‖exp (-x)‖ ≤ 1 := fun ρ pρ =>
  (withDensity_absolutelyContinuous ρ f).ae_le (pρ.mono fun x hx => by
   rw [norm_of_nonneg (exp_pos _).le, exp_le_one_iff]; linarith)
 have hab : μ.withDensity f = ν.withDensity f := by
  refine e.map_injective (lap_moments (by fun_prop) (le1 μ pμ) (le1 ν pν) fun n => ?_)
  rw [tr μ pμ, tr ν pν]
  have hs : (0:ℝ) < (n:ℝ) + 1 := by positivity
  have heq : Tr μ q =ᶠ[𝓝 ((n:ℝ) + 1)] Tr ν q := by
   filter_upwards [Ioi_mem_nhds hs] with t ht using h t ht
  exact (lap_deriv pμ iμ hs).unique ((lap_deriv pν iν hs).congr_of_eventuallyEq heq)
 rw [← back μ pμ, ← back ν pν, hab]
end Smol1
end
section
open MeasureTheory Set Filter
open scoped ENNReal
namespace Smol1
open Real
open Bio.smoluchowski_self_similar_uniqueness
lemma dil_emb {κ : ℝ} (hκ : 0 < κ) : MeasurableEmbedding (fun x : ℝ => x / κ) := by
 simp only [div_eq_mul_inv]
 exact (Homeomorph.mulRight₀ κ⁻¹ (inv_ne_zero hκ.ne')).measurableEmbedding
lemma dil_lint {α β κ : ℝ} (hκ : 0 < κ) (ν : Measure ℝ) (f : ℝ → ℝ≥0∞) :
  ∫⁻ x, f x ∂(dil α β κ ν) = ENNReal.ofReal (κ ^ (α + β)) * ∫⁻ x, f (x / κ) ∂ν := by
 rw [dil, lintegral_smul_measure, (dil_emb hκ).lintegral_map, smul_eq_mul]
lemma dil_Ioo {κ : ℝ} (hκ : 0 < κ) (h : ℝ → ℝ≥0∞) (a b : ℝ) :
  ∫⁻ t in Ioo (a / κ) (b / κ), h t = ENNReal.ofReal κ⁻¹ * ∫⁻ t in Ioo a b, h (t / κ) := by
 have e := dil_emb hκ
 have hm : volume.map (fun x : ℝ => x / κ) = ENNReal.ofReal κ • volume := by
  simp only [div_eq_mul_inv]
  rw [map_volume_mul_right (inv_ne_zero hκ.ne'), inv_inv, abs_of_pos hκ]
 have hp : (fun x : ℝ => x / κ) ⁻¹' Ioo (a / κ) (b / κ) = Ioo a b := by
  ext x
  simp only [mem_preimage, mem_Ioo, div_lt_div_iff_of_pos_right hκ]
 have key := e.lintegral_map (μ := volume.restrict (Ioo a b)) h
 rw [← hp, ← e.restrict_map, hm, Measure.restrict_smul, lintegral_smul_measure, smul_eq_mul,
  hp] at key
 rw [← key, ← mul_assoc, ← ENNReal.ofReal_mul (inv_nonneg.2 hκ.le), inv_mul_cancel₀ hκ.ne',
  ENNReal.ofReal_one, one_mul]
theorem dil_wp {α β κ : ℝ} {ν : Measure ℝ} (hκ : 0 < κ) (P : WP α β ν) :
  WP α β (dil α β κ ν) := by
 have := P.sfin
 have e := dil_emb hκ
 have pos := mom_ae_pos P
 have hc : 0 < κ ^ (α + β) := rpow_pos_of_pos hκ _
 have mass : ∫⁻ x, ENNReal.ofReal x ∂(dil α β κ ν)
   = ENNReal.ofReal (κ ^ (α + β)) * (ENNReal.ofReal κ⁻¹ * ∫⁻ x, ENNReal.ofReal x ∂ν) := by
  rw [dil_lint hκ, ← lintegral_const_mul' (ENNReal.ofReal κ⁻¹) _ ENNReal.ofReal_ne_top]
  congr 1
  refine lintegral_congr fun x => ?_
  rw [← ENNReal.ofReal_mul (inv_nonneg.2 hκ.le), inv_mul_eq_div]
 refine ⟨?_, ?_, ?_, ?_, ?_⟩
 ·rw [dil, Measure.smul_apply, e.map_apply]
  have h : (fun x : ℝ => x / κ) ⁻¹' Iic 0 = Iic 0 := by
   ext x
   simp only [mem_preimage, mem_Iic, div_le_iff₀ hκ, zero_mul]
  rw [h, P.pos, smul_zero]
 ·have := e.sigmaFinite_map (μ := ν)
  unfold dil ENNReal.ofReal
  exact inferInstanceAs (SigmaFinite ((κ ^ (α + β)).toNNReal • ν.map (fun x => x / κ)))
 ·rw [mass]
  exact mul_ne_zero (ENNReal.ofReal_pos.2 hc).ne'
   (mul_ne_zero (ENNReal.ofReal_pos.2 (inv_pos.2 hκ)).ne' P.mass_ne_zero)
 ·rw [mass]
  exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top
   (ENNReal.mul_ne_top ENNReal.ofReal_ne_top P.mass_ne_top)
 ·intro h hm
  set c := ENNReal.ofReal (κ ^ (α + β)) with hcd
  set k := ENNReal.ofReal κ⁻¹ with hkd
  have L : ∫⁻ x, ENNReal.ofReal (x ^ 2) * h x ∂(dil α β κ ν)
    = c * (k * k) * ∫⁻ x, ENNReal.ofReal (x ^ 2) * h (x / κ) ∂ν := by
   rw [dil_lint hκ, mul_assoc c, ← lintegral_const_mul' (k * k) _
    (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top)]
   congr 1
   refine lintegral_congr fun x => ?_
   rw [hkd, ← ENNReal.ofReal_mul (inv_nonneg.2 hκ.le), ← mul_assoc,
    ← ENNReal.ofReal_mul (mul_nonneg (inv_nonneg.2 hκ.le) (inv_nonneg.2 hκ.le))]
   congr 2
   field_simp
  have R : (∫⁻ y, (∫⁻ z, ENNReal.ofReal (y * kernel α β y z) * (∫⁻ t in Ioo y (y + z), h t ∂volume)
     ∂(dil α β κ ν)) ∂(dil α β κ ν))
    = c * (k * k) * ∫⁻ y, (∫⁻ z, ENNReal.ofReal (y * kernel α β y z) *
     (∫⁻ t in Ioo y (y + z), h (t / κ) ∂volume) ∂ν) ∂ν := by
   have inner : ∀ᵐ y ∂ν, (∫⁻ z, ENNReal.ofReal (y / κ * kernel α β (y / κ) z) *
      (∫⁻ t in Ioo (y / κ) (y / κ + z), h t ∂volume) ∂(dil α β κ ν))
     = (k * k) * ∫⁻ z, ENNReal.ofReal (y * kernel α β y z) *
      (∫⁻ t in Ioo y (y + z), h (t / κ) ∂volume) ∂ν := by
    filter_upwards [pos] with y hy
    rw [dil_lint hκ, ← lintegral_const_mul' c _ ENNReal.ofReal_ne_top,
     ← lintegral_const_mul' (k * k) _
      (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top)]
    refine lintegral_congr_ae ?_
    filter_upwards [pos] with z hz
    have hK : kernel α β (y / κ) (z / κ) = kernel α β y z / κ ^ (α + β) := by
     unfold kernel
     rw [div_rpow hy.le hκ.le, div_rpow hy.le hκ.le, div_rpow hz.le hκ.le,
      div_rpow hz.le hκ.le, rpow_add hκ]
     have := (rpow_pos_of_pos hκ α).ne'
     have := (rpow_pos_of_pos hκ β).ne'
     field_simp
    have hq : c * ENNReal.ofReal (y / κ * kernel α β (y / κ) (z / κ))
      = k * ENNReal.ofReal (y * kernel α β y z) := by
     rw [hcd, hkd, ← ENNReal.ofReal_mul hc.le, ← ENNReal.ofReal_mul (inv_nonneg.2 hκ.le), hK]
     congr 1
     have := hc.ne'
     field_simp
    rw [← add_div, dil_Ioo hκ, ← hkd, ← mul_assoc, hq]
    ring
   rw [dil_lint hκ, mul_assoc c, ← lintegral_const_mul' (k * k) _
    (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top)]
   congr 1
   exact lintegral_congr_ae inner
  rw [L, R, P.weak (fun t => h (t / κ)) (hm.comp (measurable_id.div_const κ))]
theorem dil_mom {α β κ : ℝ} {ν : Measure ℝ} (hκ : 0 < κ) (P : WP α β ν) (p : ℝ) :
  Mom (dil α β κ ν) p = κ ^ (α + β - p) * Mom ν p := by
 unfold Mom dil
 rw [integral_smul_measure, (dil_emb hκ).integral_map,
  ENNReal.toReal_ofReal (rpow_pos_of_pos hκ _).le, smul_eq_mul]
 have h : ∫ x, (x / κ) ^ p ∂ν = ∫ x, x ^ p / κ ^ p ∂ν :=
  integral_congr_ae ((mom_ae_pos P).mono fun x hx => div_rpow hx.le hκ.le p)
 rw [h, integral_div, rpow_sub hκ]
 ring
end Smol1
end
section
open MeasureTheory Set Filter
open scoped ENNReal
namespace Smol1
open Bio.smoluchowski_self_similar_uniqueness
theorem unique_of_matched {α β q : ℝ} (hs : α + β < 1) (hq : α + β - q ≠ 0)
  (hi : ∀ ν, WP α β ν → Integrable (fun x => x ^ q) ν)
  (H : ∀ μ ν : Measure ℝ, WP α β μ → WP α β ν → Mom μ q = Mom ν q → μ = ν) : UniqueAt α β := by
 intro M hM φ ψ p p'
 obtain ⟨P, mP⟩ := bridge hs hM p
 obtain ⟨Q, mQ⟩ := bridge hs hM p'
 refine dens_inj hs p p' ?_
 set μ := ENNReal.ofReal (1 - (α + β)) • dens φ
 set ν := ENNReal.ofReal (1 - (α + β)) • dens ψ
 have m1 := mom_pos P (hi μ P)
 have m2 := mom_pos Q (hi ν Q)
 have r : 0 < Mom μ q / Mom ν q := div_pos m1 m2
 set κ := (Mom μ q / Mom ν q) ^ (α + β - q)⁻¹ with hκd
 have hκ : 0 < κ := Real.rpow_pos_of_pos r _
 have e : μ = dil α β κ ν := by
  refine H _ _ P (dil_wp hκ Q) ?_
  rw [dil_mom hκ Q, hκd, Real.rpow_inv_rpow r.le hq, div_mul_cancel₀ _ m2.ne']
 have k1 : κ ^ (α + β - 1) = 1 := by
  have h := mP
  rw [e, dil_mom hκ Q, mQ] at h
  have : 0 < (1 - (α + β)) * M := mul_pos (by linarith) hM
  exact (mul_eq_right₀ this.ne').1 h
 have k : κ = 1 := Real.rpow_left_injOn (show α + β - 1 ≠ 0 by linarith) hκ.le
  (zero_le_one' ℝ) (k1.trans (Real.one_rpow _).symm)
 rw [e, k]
 simp [dil]
end Smol1
end
section
open MeasureTheory Set Filter
open scoped Topology ENNReal
namespace Smol1
open Real
noncomputable section
open Bio.smoluchowski_self_similar_uniqueness
lemma md_min_int {b : ℝ} (b0 : 0 < b) (b1 : b < 1) :
  IntegrableOn (fun u : ℝ => min u 1 * u ^ (-1 - b)) (Ioi 0) := by
 rw [← Ioc_union_Ioi_eq_Ioi (zero_le_one' ℝ)]
 refine IntegrableOn.union ?_ ?_
 ·have i : IntegrableOn (fun u : ℝ => u ^ (-b)) (Ioc 0 1) :=
   (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).1
    (intervalIntegral.intervalIntegrable_rpow' (by linarith))
  refine i.congr_fun (fun u hu => ?_) measurableSet_Ioc
  dsimp only
  rw [min_eq_left hu.2, show -b = 1 + (-1 - b) by ring, rpow_add hu.1, rpow_one]
 ·refine (integrableOn_Ioi_rpow_of_lt (show -1 - b < -1 by linarith) one_pos).congr_fun
   (fun u (hu : 1 < u) => ?_) measurableSet_Ioi
  dsimp only
  rw [min_eq_right hu.le, one_mul]
lemma md_kb {b y : ℝ} (b0 : 0 < b) (y0 : 0 < y) :
  0 ≤ y ^ (-b) - (y + 1) ^ (-b) ∧ y ^ (-b) - (y + 1) ^ (-b) ≤ b * y ^ (-1 - b) := by
 have t0 : 0 < 1 + 1 / y := by positivity
 have l : 1 - b * (1 / y) ≤ (1 + 1 / y) ^ (-b) := by
  rw [rpow_def_of_pos t0]
  refine le_trans ?_ (add_one_le_exp _)
  have := mul_le_mul_of_nonneg_left (log_le_sub_one_of_pos t0) b0.le
  linarith
 have ev : y + 1 = y * (1 + 1 / y) := by field_simp
 have m := mul_le_mul_of_nonneg_left l (rpow_nonneg y0.le (-b))
 rw [← mul_rpow y0.le t0.le, ← ev] at m
 have e : y ^ (-b) * (1 - b * (1 / y)) = y ^ (-b) - b * y ^ (-1 - b) := by
  rw [show -1 - b = -b - 1 by ring, rpow_sub_one y0.ne']; field_simp
 have := rpow_le_rpow_of_nonpos y0 (by linarith : y ≤ y + 1) (by linarith : -b ≤ 0)
 exact ⟨by linarith, by linarith⟩
lemma md_shift {g : ℝ → ℝ} {p C : ℝ} (p0 : 0 < p) (ig : ∀ a b, 0 ≤ a → 0 ≤ b → IntervalIntegrable g volume a b)
  (bg : ∀ v, 1 ≤ v → |g v| ≤ C * v ^ (-p)) (iD : IntegrableOn (fun u => g u - g (u + 1)) (Ioi 0)) :
  ∫ u in Ioi (0:ℝ), (g u - g (u + 1)) = ∫ u in (0:ℝ)..1, g u := by
 have C0 : 0 ≤ C := by
  have := (abs_nonneg _).trans (bg 1 le_rfl); simpa using this
 refine tendsto_nhds_unique (intervalIntegral_tendsto_integral_Ioi 0 iD tendsto_id) ?_
 have lim : Tendsto (fun L : ℝ => ∫ u in L..(L + 1), g u) atTop (𝓝 0) := by
  have l : Tendsto (fun L : ℝ => C * L ^ (-p)) atTop (𝓝 0) := by
   simpa using (tendsto_rpow_neg_atTop p0).const_mul C
  refine squeeze_zero_norm' ((eventually_ge_atTop 1).mono fun L L1 => ?_) l
  refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := C * L ^ (-p)) fun v hv => ?_).trans_eq
   (by rw [add_sub_cancel_left, abs_one, mul_one])
  rw [uIoc_of_le (by linarith)] at hv
  exact (bg v (L1.trans hv.1.le)).trans (mul_le_mul_of_nonneg_left
   (rpow_le_rpow_of_nonpos (by linarith) hv.1.le (by linarith)) C0)
 rw [← sub_zero (∫ u in (0:ℝ)..1, g u)]
 refine (tendsto_const_nhds.sub lim).congr' ((eventually_ge_atTop 0).mono fun L L0 => ?_)
 have L1 : 0 ≤ L + 1 := by linarith
 have i1 : IntervalIntegrable (fun u => g (u + 1)) volume 0 L := by
  simpa using (ig 1 (L + 1) zero_le_one L1).comp_add_right 1
 simp only [id]
 rw [intervalIntegral.integral_sub (ig 0 L le_rfl L0) i1, intervalIntegral.integral_comp_add_right, zero_add,
  intervalIntegral.integral_interval_sub_interval_comm (ig _ _ le_rfl L0) (ig _ _ zero_le_one L1)
   (ig _ _ le_rfl zero_le_one)]
lemma md_zp {b K : ℝ} {G G1 : ℝ → ℝ} (b0 : 0 < b) (b1 : b < 1)
  (dG : ∀ v, 0 < v → HasDerivAt G (G1 v) v) (mG : Measurable G) (mG1 : Measurable G1)
  (G0 : ∀ v, 0 < v → 0 ≤ G v) (Ga : ∀ u, 0 < u → u ≤ 1 → G u ≤ K * u)
  (Gb : ∀ u, 0 < u → u ≤ 1 → G (1 + u) ≤ K * u ^ 2) (Gc : ∀ u, 0 < u → u ≤ 1 → |G1 (1 + u)| ≤ K * u)
  (Gd : ∀ v, 1 ≤ v → |G1 v| ≤ K * v) (Ge : ∀ v, 1 ≤ v → G v ≤ K * v ^ 2)
  (br : ∀ u, 0 < u → |G u - G (1 + u) + G1 (1 + u)| ≤ K * min u 1) :
  0 ≤ ∫ u in Ioi (0:ℝ), (G u - G (1 + u) + G1 (1 + u)) * u ^ (-1 - b) := by
 have K0 : 0 ≤ K := by
  have := (abs_nonneg _).trans (Gd 1 le_rfl); simpa using this
 have i : IntegrableOn (fun u => (G u - G (1 + u) + G1 (1 + u)) * u ^ (-1 - b)) (Ioi 0) := by
  refine ((md_min_int b0 b1).const_mul K).mono' (by fun_prop) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with u (u0 : 0 < u)
  have q := rpow_nonneg u0.le (-1 - b)
  rw [norm_mul, norm_of_nonneg q, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right (br u u0) q
 have l : Tendsto (fun L : ℝ => -(2 * K * L ^ (-b))) atTop (𝓝 0) := by
  simpa using ((tendsto_rpow_neg_atTop b0).const_mul (2 * K)).neg
 refine le_of_tendsto_of_tendsto l (intervalIntegral_tendsto_integral_Ioi 0 i tendsto_id)
  ((eventually_ge_atTop 1).mono fun L L1 => ?_)
 simp only [id]
 have L0 : 0 ≤ L := by linarith
 have hi : ∀ f : ℝ → ℝ, Measurable f → (∀ u, 0 < u → u ≤ 1 → |f u| ≤ K * u ^ (-b)) → ∀ c N : ℝ, 1 ≤ N →
   (∀ u, 1 < u → u ≤ N → |f u| ≤ c) → IntervalIntegrable f volume 0 N := by
  intro f mf near c N N1 far
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le (by linarith), ← Ioc_union_Ioc_eq_Ioc zero_le_one N1]
  refine IntegrableOn.union ?_ ?_
  ·have j : IntegrableOn (fun u : ℝ => u ^ (-b)) (Ioc 0 1) :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).1
     (intervalIntegral.intervalIntegrable_rpow' (by linarith))
   exact (j.const_mul K).mono' mf.aestronglyMeasurable
    ((ae_restrict_iff' measurableSet_Ioc).2 (.of_forall fun u hu => near u hu.1 hu.2))
  ·exact Measure.integrableOn_of_bounded measure_Ioc_lt_top.ne mf.aestronglyMeasurable (M := c)
    ((ae_restrict_iff' measurableSet_Ioc).2 (.of_forall fun u hu => far u hu.1 hu.2))
 have pw : ∀ u : ℝ, 0 < u → u ^ (-b) = u ^ (-1 - b) * u ∧ u ^ (-1 - b) = u ^ (-2 - b) * u := by
  intro u u0
  constructor <;> rw [← rpow_add_one u0.ne'] <;> congr 1 <;> ring
 have le1 : ∀ u r : ℝ, 1 < u → r ≤ 0 → 0 ≤ u ^ r ∧ u ^ r ≤ 1 := fun u r h hr =>
  ⟨rpow_nonneg (by linarith) _, rpow_le_one_of_one_le_of_nonpos h.le hr⟩
 have big : ∀ x r y c : ℝ, 0 ≤ x → x ≤ c → 0 ≤ y ^ r ∧ y ^ r ≤ 1 → |x * y ^ r| ≤ c := by
  intro x r y c x0 xc h
  rw [abs_of_nonneg (mul_nonneg x0 h.1)]
  exact (mul_le_of_le_one_right x0 h.2).trans xc
 have Gbig : ∀ v N : ℝ, 1 ≤ v → v ≤ N → G v ≤ K * N ^ 2 := fun v N a c =>
  (Ge v a).trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by linarith) c 2) K0)
 have ia : ∀ N : ℝ, 1 ≤ N → IntervalIntegrable (fun u => G u * u ^ (-1 - b)) volume 0 N := by
  intro N N1
  refine hi _ (by fun_prop) (fun u u0 u1 => ?_) (K * N ^ 2) N N1 fun u a c =>
   big _ _ _ _ (G0 u (by linarith)) (Gbig u N a.le c) (le1 u _ a (by linarith))
  have q := rpow_nonneg u0.le (-1 - b)
  rw [abs_of_nonneg (mul_nonneg (G0 u u0) q), (pw u u0).1]
  exact (mul_le_mul_of_nonneg_right (Ga u u0 u1) q).trans_eq (by ring)
 have m1 : Measurable (fun u : ℝ => G (1 + u)) := mG.comp (measurable_const_add 1)
 have Gs : ∀ u : ℝ, 1 < u → u ≤ L → G (1 + u) ≤ K * (L + 1) ^ 2 := fun u a c =>
  Gbig _ _ (by linarith) (by linarith)
 have ic : IntervalIntegrable (fun u => G (1 + u) * u ^ (-1 - b)) volume 0 L := by
  refine hi _ (by fun_prop) (fun u u0 u1 => ?_) (K * (L + 1) ^ 2) L L1 fun u a c =>
   big _ _ _ _ (G0 _ (by linarith)) (Gs u a c) (le1 u _ a (by linarith))
  have q := rpow_nonneg u0.le (-1 - b)
  have g0 := G0 (1 + u) (by linarith)
  have : G (1 + u) ≤ K * u := (Gb u u0 u1).trans (mul_le_mul_of_nonneg_left (by nlinarith) K0)
  rw [abs_of_nonneg (mul_nonneg g0 q), (pw u u0).1]
  exact (mul_le_mul_of_nonneg_right this q).trans_eq (by ring)
 have ie : IntervalIntegrable (fun u => G (1 + u) * u ^ (-2 - b)) volume 0 L := by
  refine hi _ (by fun_prop) (fun u u0 u1 => ?_) (K * (L + 1) ^ 2) L L1 fun u a c =>
   big _ _ _ _ (G0 _ (by linarith)) (Gs u a c) (le1 u _ a (by linarith))
  have q := rpow_nonneg u0.le (-2 - b)
  have g0 := G0 (1 + u) (by linarith)
  rw [abs_of_nonneg (mul_nonneg g0 q), (pw u u0).1, (pw u u0).2]
  exact (mul_le_mul_of_nonneg_right (Gb u u0 u1) q).trans_eq (by ring)
 have ih : IntervalIntegrable (fun u => G1 (1 + u) * u ^ (-1 - b)) volume 0 L := by
  have m : Measurable (fun u : ℝ => G1 (1 + u)) := mG1.comp (measurable_const_add 1)
  refine hi _ (by fun_prop) (fun u u0 u1 => ?_) (K * (L + 1)) L L1 fun u a c => ?_
  ·have q := rpow_nonneg u0.le (-1 - b)
   rw [abs_mul, abs_of_nonneg q, (pw u u0).1]
   exact (mul_le_mul_of_nonneg_right (Gc u u0 u1) q).trans_eq (by ring)
  ·obtain ⟨q0, q1⟩ := le1 u (-1 - b) a (by linarith)
   rw [abs_mul, abs_of_nonneg q0]
   exact (mul_le_of_le_one_right (abs_nonneg _) q1).trans ((Gd _ (by linarith)).trans
    (mul_le_mul_of_nonneg_left (by linarith) K0))
 set Q : ℝ → ℝ := fun u => u ^ (-1 - b) * G (1 + u) with hQ
 have dQ : ∀ u : ℝ, 0 < u → HasDerivAt Q
   (G1 (1 + u) * u ^ (-1 - b) - (1 + b) * (G (1 + u) * u ^ (-2 - b))) u := by
  intro u u0
  have a := hasDerivAt_rpow_const (p := -1 - b) (Or.inl u0.ne')
  have c := (dG (1 + u) (by linarith)).comp u ((hasDerivAt_id u).const_add 1)
  refine (a.mul c).congr_deriv ?_
  rw [show -1 - b - 1 = -2 - b by ring]
  simp only [id, Function.comp_apply]; ring
 have Q00 : Q 0 = 0 := by
  simp only [hQ]; rw [zero_rpow (by linarith : -1 - b ≠ 0), zero_mul]
 have cQ : ContinuousOn Q (Icc 0 L) := by
  intro v hv
  rcases hv.1.eq_or_lt with h | h
  swap; · exact (dQ v h).continuousAt.continuousWithinAt
  subst h
  have l : Tendsto (fun u : ℝ => K * u ^ (1 - b)) (𝓝[Icc 0 L] 0) (𝓝 0) := by
   have := ((continuousAt_rpow_const 0 (1 - b) (Or.inr (by linarith))).tendsto).const_mul K
   rw [zero_rpow (by linarith), mul_zero] at this
   exact this.mono_left nhdsWithin_le_nhds
  unfold ContinuousWithinAt
  rw [Q00]
  refine squeeze_zero_norm' ?_ l
  filter_upwards [nhdsWithin_le_nhds (Iio_mem_nhds one_pos), self_mem_nhdsWithin] with u h1 h2
  rcases h2.1.eq_or_lt with h | h
  ·subst h; rw [Q00, norm_zero, zero_rpow (by linarith : 1 - b ≠ 0), mul_zero]
  ·have q := rpow_nonneg h.le (-1 - b)
   have e : u ^ (1 - b) = u ^ (-1 - b) * u ^ 2 := by
    rw [← rpow_two, ← rpow_add h]; congr 1; ring
   rw [norm_of_nonneg (mul_nonneg q (G0 _ (by linarith))), e]
   exact (mul_le_mul_of_nonneg_left (Gb u h (le_of_lt h1)) q).trans_eq (by ring)
 have Z := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le L0 cQ (fun u hu => dQ u hu.1)
  (ih.sub (ie.const_mul (1 + b)))
 rw [Q00, sub_zero, intervalIntegral.integral_sub ih (ie.const_mul (1 + b)),
  intervalIntegral.integral_const_mul] at Z
 have sp : (fun u => (G u - G (1 + u) + G1 (1 + u)) * u ^ (-1 - b))
   = fun u => G u * u ^ (-1 - b) - G (1 + u) * u ^ (-1 - b) + G1 (1 + u) * u ^ (-1 - b) := by
  funext u; ring
 have i0 : IntervalIntegrable (fun u => G u * u ^ (-1 - b)) volume 0 L := ia L L1
 have i1 := ia 1 le_rfl
 have iL := ia (L + 1) (by linarith)
 have i1L : IntervalIntegrable (fun u => G u * u ^ (-1 - b)) volume 1 L := i1.symm.trans i0
 have iLL : IntervalIntegrable (fun u => G u * u ^ (-1 - b)) volume L (L + 1) := i0.symm.trans iL
 have it : IntervalIntegrable (fun u => G (1 + u) * (1 + u) ^ (-1 - b)) volume 0 L := by
  have := (i1.symm.trans iL).comp_add_left 1
  rwa [sub_self, add_sub_cancel_right] at this
 have et : ∫ u in (0:ℝ)..L, G (1 + u) * (1 + u) ^ (-1 - b) = ∫ u in (1:ℝ)..(L + 1), G u * u ^ (-1 - b) := by
  rw [intervalIntegral.integral_comp_add_left (fun u => G u * u ^ (-1 - b)) 1, add_zero, add_comm 1 L]
 have pos : 0 ≤ ∫ u in (0:ℝ)..L, (G (1 + u) * (1 + u) ^ (-1 - b) - G (1 + u) * u ^ (-1 - b)
   + (1 + b) * (G (1 + u) * u ^ (-2 - b))) := by
  refine intervalIntegral.integral_nonneg L0 fun u hu => ?_
  rcases hu.1.eq_or_lt with h | h
  ·subst h
   simpa [zero_rpow (by linarith : -1 - b ≠ 0), zero_rpow (by linarith : -2 - b ≠ 0)] using G0 1 one_pos
  have k := (md_kb (b := 1 + b) (by linarith) h).2
  rw [show -(1 + b) = -1 - b by ring, show -1 - (1 + b) = -2 - b by ring, add_comm u 1] at k
  have := mul_le_mul_of_nonneg_left k (G0 (1 + u) (by linarith))
  linear_combination this
 rw [intervalIntegral.integral_add (it.sub ic) (ie.const_mul (1 + b)), intervalIntegral.integral_sub it ic,
  intervalIntegral.integral_const_mul, et] at pos
 have near : 0 ≤ ∫ u in (0:ℝ)..1, G u * u ^ (-1 - b) := by
  refine intervalIntegral.integral_nonneg zero_le_one fun u hu => ?_
  rcases hu.1.eq_or_lt with h | h
  ·subst h; rw [zero_rpow (by linarith : -1 - b ≠ 0), mul_zero]
  ·exact mul_nonneg (G0 u h) (rpow_nonneg h.le _)
 have qL := rpow_nonneg L0 (-1 - b)
 have far : ∫ u in L..(L + 1), G u * u ^ (-1 - b) ≤ (G (L + 1) + K * (L + 1)) * L ^ (-1 - b) := by
  have h : ∀ v ∈ Icc L (L + 1), G v * v ^ (-1 - b) ≤ (G (L + 1) + K * (L + 1)) * L ^ (-1 - b) := by
   intro v hv
   have v0 : 0 < v := by linarith [hv.1]
   have m := (convex_Icc v (L + 1)).norm_image_sub_le_of_norm_hasDerivWithin_le (f := G) (f' := G1)
    (C := K * (L + 1)) (fun z hz => (dG z (v0.trans_le hz.1)).hasDerivWithinAt)
    (fun z hz => (Gd z (by linarith [hz.1, hv.1])).trans (mul_le_mul_of_nonneg_left hz.2 K0))
    (left_mem_Icc.2 hv.2) (right_mem_Icc.2 hv.2)
   rw [norm_eq_abs, norm_eq_abs, abs_of_nonneg (by linarith [hv.2] : 0 ≤ L + 1 - v)] at m
   have m' := m.trans (mul_le_of_le_one_right (mul_nonneg K0 (by linarith)) (by linarith [hv.1]))
   refine mul_le_mul (by linarith [(abs_le.1 m').1]) (rpow_le_rpow_of_nonpos (by linarith) hv.1 (by linarith))
    (rpow_nonneg v0.le _) (add_nonneg (G0 _ (by linarith)) (mul_nonneg K0 (by linarith)))
  refine (intervalIntegral.integral_mono_on (by linarith) iLL intervalIntegrable_const h).trans_eq ?_
  rw [intervalIntegral.integral_const, smul_eq_mul, add_sub_cancel_left, one_mul]
 rw [sp, intervalIntegral.integral_add (i0.sub ic) ih, intervalIntegral.integral_sub i0 ic,
  ← intervalIntegral.integral_add_adjacent_intervals i1 i1L]
 rw [← intervalIntegral.integral_add_adjacent_intervals i1L iLL] at pos
 have QL : Q L = G (L + 1) * L ^ (-1 - b) := by simp only [hQ]; rw [add_comm, mul_comm]
 have k : K * (L + 1) * L ^ (-1 - b) ≤ 2 * K * L ^ (-b) := by
  rw [(pw L (by linarith)).1]
  have := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (by linarith : L + 1 ≤ 2 * L) K0) qL
  linear_combination this
 linear_combination near + pos + far + k - Z - QL
def mdBr (V V1 : ℝ → ℝ) (x u : ℝ) : ℝ :=
 V1 (x + log (1 + u)) - V1 x + u * (V (x + log u) - V (x + log (1 + u)))
lemma md_lip {f f1 : ℝ → ℝ} {M : ℝ} (d : ∀ x, HasDerivAt f (f1 x) x) (h : ∀ x, |f1 x| ≤ M) (x y : ℝ) :
  |f y - f x| ≤ M * |y - x| := by
 have := convex_univ.norm_image_sub_le_of_norm_hasDerivWithin_le (f := f) (f' := f1) (C := M)
  (fun z _ => (d z).hasDerivWithinAt) (fun z _ => h z) (mem_univ x) (mem_univ y)
 exact this
lemma md_lipmin {f f1 : ℝ → ℝ} {M : ℝ} (d : ∀ x, HasDerivAt f (f1 x) x) (h1 : ∀ x, |f1 x| ≤ M)
  (h0 : ∀ x, |f x| ≤ M) (x h : ℝ) : |f (x + h) - f x| ≤ 2 * M * min |h| 1 := by
 have M0 : 0 ≤ M := (abs_nonneg _).trans (h0 0)
 rcases le_total |h| 1 with c | c
 ·rw [min_eq_left c]
  have := md_lip d h1 x (x + h)
  rw [add_sub_cancel_left] at this
  exact this.trans (mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _))
 ·rw [min_eq_right c, mul_one, two_mul]
  exact (abs_sub _ _).trans (add_le_add (h0 _) (h0 _))
lemma md_log {u : ℝ} (u0 : 0 < u) : 0 ≤ log (1 + u) ∧ log (1 + u) ≤ u ∧
  log (1 + u) - log u = log (1 + 1 / u) ∧ 0 ≤ log (1 + 1 / u) ∧
  log (1 + 1 / u) ≤ 1 / u := by
 have a : 0 < 1 / u := by positivity
 refine ⟨log_nonneg (by linarith), ?_, ?_, log_nonneg (by linarith), ?_⟩
 ·have := log_le_sub_one_of_pos (by linarith : 0 < 1 + u); linarith
 ·rw [← log_div (by linarith) u0.ne']; congr 1; field_simp; ring
 ·have := log_le_sub_one_of_pos (by linarith : 0 < 1 + 1 / u); linarith
lemma md_br {p r M : ℝ} {g g1 g2 : ℝ → ℝ} (p0 : 0 ≤ p) (p1 : p ≤ 1) (r0 : 0 ≤ r) (r2 : r ≤ 2)
  (d1 : ∀ y, HasDerivAt g (g1 y) y) (d2 : ∀ y, HasDerivAt g1 (g2 y) y)
  (B0 : ∀ y, |g y| ≤ M * exp (-(r * |y|))) (B1 : ∀ y, |g1 y| ≤ M * exp (-(r * |y|)))
  (B2 : ∀ y, |g2 y| ≤ M * exp (-(r * |y|))) (x : ℝ) {u : ℝ} (u0 : 0 < u) :
  |exp (-(p * x)) * mdBr (fun y => exp (p * y) * g y) (fun y => exp (p * y) * (p * g y + g1 y)) x u|
   ≤ 48 * M * min u 1 * (exp (-(r * |x|)) + exp (-(r * |x + log u|))) := by
 have M0 : 0 ≤ M := by
  have := (abs_nonneg _).trans (B0 0); simpa using this
 set E : ℝ → ℝ := fun t => M * exp (-(r * |x + log t|)) with hE
 have E0 : ∀ t, 0 ≤ E t := fun t => mul_nonneg M0 (exp_pos _).le
 set φ : ℝ → ℝ := fun t => t ^ (1 + p) * g (x + log t) with hφ
 set ψ : ℝ → ℝ := fun t => t ^ p * ((1 + p) * g (x + log t) + g1 (x + log t)) with hψ
 set χ : ℝ → ℝ := fun t => t ^ (p - 1) *
  ((1 + p) * p * g (x + log t) + (1 + 2 * p) * g1 (x + log t) + g2 (x + log t)) with hχ
 have dl : ∀ (f f' : ℝ → ℝ), (∀ y, HasDerivAt f (f' y) y) → ∀ t, 0 < t →
   HasDerivAt (fun t => f (x + log t)) (f' (x + log t) * t⁻¹) t := fun f f' d t t0 =>
  (d _).comp t ((hasDerivAt_log t0.ne').const_add x)
 have dφ : ∀ t, 0 < t → HasDerivAt φ (ψ t) t := by
  intro t t0
  refine ((hasDerivAt_rpow_const (p := 1 + p) (Or.inl t0.ne')).mul (dl g g1 d1 t t0)).congr_deriv ?_
  have := t0.ne'
  simp only [hψ]
  rw [add_sub_cancel_left, show 1 + p = p + 1 by ring, rpow_add_one t0.ne']; field_simp
 have dψ : ∀ t, 0 < t → HasDerivAt ψ (χ t) t := by
  intro t t0
  refine ((hasDerivAt_rpow_const (p := p) (Or.inl t0.ne')).mul
   (((dl g g1 d1 t t0).const_mul (1 + p)).add (dl g1 g2 d2 t t0))).congr_deriv ?_
  have := t0.ne'
  have e : t ^ p = t ^ (p - 1) * t := by rw [← rpow_add_one t0.ne', sub_add_cancel]
  simp only [hχ, Pi.add_apply]
  rw [e]; field_simp; ring
 have eq : exp (-(p * x)) * mdBr (fun y => exp (p * y) * g y)
   (fun y => exp (p * y) * (p * g y + g1 y)) x u = φ u - φ (1 + u) + ψ (1 + u) - (p * g x + g1 x) := by
  have e : ∀ t : ℝ, 0 < t → exp (p * (x + log t)) = exp (p * x) * t ^ p := fun t t0 => by
   rw [rpow_def_of_pos t0, ← exp_add]; congr 1; ring
  have u1 : (0:ℝ) < 1 + u := by linarith
  simp only [mdBr, hφ, hψ, e u u0, e _ u1]
  rw [add_comm 1 p, rpow_add_one u0.ne', rpow_add_one u1.ne', exp_neg]
  have := exp_ne_zero (p * x)
  field_simp
  ring
 have sh : ∀ a z, 0 < a → a ≤ z → z ≤ 2 * a → E z ≤ 4 * E a := by
  intro a z a0 az za
  have z0 : 0 < z := a0.trans_le az
  have l1 := log_le_log a0 az
  have l2 := log_le_log z0 za
  rw [log_mul two_ne_zero a0.ne'] at l2
  have l3 : |x + log a| - |x + log z| ≤ log 2 := by
   refine (abs_sub_abs_le_abs_sub _ _).trans ?_
   rw [abs_le]; constructor <;> linarith
  have e4 : (4:ℝ) = exp (2 * log 2) := by
   rw [two_mul, exp_add, exp_log two_pos]; norm_num
  simp only [hE]
  rw [mul_left_comm, e4, ← exp_add]
  refine mul_le_mul_of_nonneg_left (exp_le_exp.2 ?_) M0
  have := mul_le_mul_of_nonneg_left l3 r0
  have := mul_le_mul_of_nonneg_right r2 (log_nonneg one_le_two)
  linarith
 have bds : ∀ a z, 0 < a → a ≤ z → z ≤ 2 * a →
   |ψ z| ≤ z ^ p * (12 * E a) ∧ |χ z| ≤ z ^ (p - 1) * (24 * E a) := by
  intro a z a0 az za
  have z0 : 0 < z := a0.trans_le az
  have s := sh a z a0 az za
  have c0 := (B0 (x + log z)).trans s
  have c1 := (B1 (x + log z)).trans s
  have c2 := (B2 (x + log z)).trans s
  have q := rpow_nonneg z0.le p
  have q' := rpow_nonneg z0.le (p - 1)
  have m : ∀ (c y : ℝ), 0 ≤ c → |y| ≤ 4 * E a → |c * y| ≤ c * (4 * E a) := fun c y c0 h => by
   rw [abs_mul, abs_of_nonneg c0]; exact mul_le_mul_of_nonneg_left h c0
  constructor
  ·simp only [hψ]
   rw [abs_mul, abs_of_nonneg q]
   refine mul_le_mul_of_nonneg_left ((abs_add_le _ _).trans ?_) q
   have := m (1 + p) _ (by linarith) c0
   have := mul_le_mul_of_nonneg_right p1 (E0 a)
   linarith
  ·simp only [hχ]
   rw [abs_mul, abs_of_nonneg q']
   refine mul_le_mul_of_nonneg_left ((abs_add_three _ _ _).trans ?_) q'
   have pp : (1 + p) * p ≤ 2 := by nlinarith
   have a0' := (m ((1 + p) * p) _ (mul_nonneg (by linarith) p0) c0).trans
    (mul_le_mul_of_nonneg_right pp (mul_nonneg (by norm_num) (E0 a)))
   have a1' := (m (1 + 2 * p) _ (by linarith) c1).trans
    (mul_le_mul_of_nonneg_right (by linarith : 1 + 2 * p ≤ 3) (mul_nonneg (by norm_num) (E0 a)))
   linarith
 have mvt : ∀ (f f' : ℝ → ℝ) (C a b : ℝ), 0 < a → a ≤ b → (∀ z, 0 < z → HasDerivAt f (f' z) z) →
   (∀ z ∈ Icc a b, |f' z| ≤ C) → ∀ z ∈ Icc a b, |f b - f z| ≤ C * (b - z) := by
  intro f f' C a b a0 ab d h z hz
  have := (convex_Icc a b).norm_image_sub_le_of_norm_hasDerivWithin_le (f := f) (f' := f') (C := C)
   (fun t ht => (d t (a0.trans_le ht.1)).hasDerivWithinAt) h hz (right_mem_Icc.2 ab)
  rwa [norm_eq_abs, norm_eq_abs, abs_of_nonneg (sub_nonneg.2 hz.2)] at this
 have ex : M * exp (-(r * |x|)) = E 1 := by simp [hE]
 rw [eq, show 48 * M * min u 1 * (exp (-(r * |x|)) + exp (-(r * |x + log u|)))
  = 48 * min u 1 * (E 1 + E u) by rw [← ex]; simp only [hE]; ring]
 have g0x : |g x| ≤ E 1 := by rw [← ex]; exact B0 x
 have g1x : |g1 x| ≤ E 1 := by rw [← ex]; exact B1 x
 have pg : |p * g x + g1 x| ≤ 2 * E 1 := by
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_of_nonneg p0]
  linarith [mul_le_of_le_one_left (abs_nonneg (g x)) p1]
 rcases le_total u 1 with h | h
 ·rw [min_eq_left h]
  have b1 : ∀ z ∈ Icc (1:ℝ) (1 + u), |ψ z| ≤ 24 * E 1 ∧ |χ z| ≤ 24 * E 1 := by
   intro z hz
   obtain ⟨a, c⟩ := bds 1 z one_pos hz.1 (by linarith [hz.2])
   have q : z ^ p ≤ 2 := (rpow_le_rpow_of_exponent_le hz.1 p1).trans
    (by rw [rpow_one]; linarith [hz.2])
   have q' : z ^ (p - 1) ≤ 1 := rpow_le_one_of_one_le_of_nonpos hz.1 (by linarith)
   exact ⟨(a.trans (mul_le_mul_of_nonneg_right q (mul_nonneg (by norm_num) (E0 1)))).trans_eq (by ring),
    c.trans (mul_le_of_le_one_left (mul_nonneg (by norm_num) (E0 1)) q')⟩
  have l : (1:ℝ) ≤ 1 + u := by linarith
  have a := mvt ψ χ _ _ _ one_pos l dψ (fun z hz => (b1 z hz).2) 1 (left_mem_Icc.2 l)
  have c := mvt φ ψ _ _ _ one_pos l dφ (fun z hz => (b1 z hz).1) 1 (left_mem_Icc.2 l)
  rw [add_sub_cancel_left] at a c
  have e1 : ψ 1 = (1 + p) * g x + g1 x := by simp only [hψ, log_one, add_zero, one_rpow, one_mul]
  have e2 : φ 1 = g x := by simp only [hφ, log_one, add_zero, one_rpow, one_mul]
  have f : |φ u| ≤ u * E u := by
   have q : u ^ (1 + p) ≤ u := by
    have := rpow_le_rpow_of_exponent_ge u0 h (show (1:ℝ) ≤ 1 + p by linarith)
    rwa [rpow_one] at this
   simp only [hφ]
   rw [abs_mul, abs_of_nonneg (rpow_nonneg u0.le _)]
   exact mul_le_mul q (B0 _) (abs_nonneg _) u0.le
  have id' : φ u - φ (1 + u) + ψ (1 + u) - (p * g x + g1 x)
   = (ψ (1 + u) - ψ 1) - (φ (1 + u) - φ 1) + φ u := by rw [e1, e2]; ring
  rw [id']
  refine ((abs_add_le _ _).trans (add_le_add (abs_sub _ _) le_rfl)).trans ?_
  have := mul_nonneg u0.le (E0 u)
  linarith
 ·rw [min_eq_right h, mul_one]
  have l : u ≤ 1 + u := by linarith
  obtain ⟨c, hc, ec⟩ := exists_hasDerivAt_eq_slope φ ψ (show u < 1 + u by linarith)
   (fun z hz => (dφ z (u0.trans_le hz.1)).continuousAt.continuousWithinAt) (fun z hz => dφ z (u0.trans hz.1))
  rw [add_sub_cancel_right, div_one] at ec
  have b2 : ∀ z ∈ Icc u (1 + u), |χ z| ≤ 24 * E u := by
   intro z hz
   refine (bds u z u0 hz.1 (by linarith [hz.2])).2.trans
    (mul_le_of_le_one_left (mul_nonneg (by norm_num) (E0 u)) ?_)
   exact rpow_le_one_of_one_le_of_nonpos (by linarith [hz.1]) (by linarith)
  have a := mvt ψ χ _ _ _ u0 l dψ b2 c ⟨hc.1.le, hc.2.le⟩
  have a' := a.trans (mul_le_of_le_one_right (mul_nonneg (by norm_num) (E0 u)) (by linarith [hc.1]))
  have id' : φ u - φ (1 + u) + ψ (1 + u) - (p * g x + g1 x) = (ψ (1 + u) - ψ c) - (p * g x + g1 x) := by
   rw [ec]; ring
  rw [id']
  refine (abs_sub _ _).trans ?_
  have := E0 u
  have := E0 1
  linarith
lemma md_exp : Integrable (fun x : ℝ => exp (-|x|)) := by
 have a : IntegrableOn (fun x : ℝ => exp (-|x|)) (Ioi 0) :=
  (exp_neg_integrableOn_Ioi 0 one_pos).congr_fun (fun x (hx : 0 < x) => by
   simp [abs_of_pos hx]) measurableSet_Ioi
 have c : IntegrableOn (fun x : ℝ => exp (-|x|)) (Iic 0) :=
  (integrableOn_exp_Iic 0).congr_fun (fun x (hx : x ≤ 0) => by simp [abs_of_nonpos hx]) measurableSet_Iic
 rw [← integrableOn_univ, ← Iic_union_Ioi (a := (0:ℝ))]
 exact c.union a
lemma md_prod {h e φ : ℝ → ℝ} (ih : IntegrableOn h (Ioi 0)) (ie : Integrable e) (mh : Measurable h)
  (me : Measurable e) (mφ : Measurable φ) :
  Integrable (fun p : ℝ × ℝ => h p.2 * e (p.1 + φ p.2)) (volume.prod (volume.restrict (Ioi 0))) := by
 have m : Measurable (fun p : ℝ × ℝ => h p.2 * e (p.1 + φ p.2)) := by fun_prop
 rw [integrable_prod_iff' m.aestronglyMeasurable]
 refine ⟨.of_forall fun u => (ie.comp_add_right (φ u)).const_mul (h u), ?_⟩
 refine (ih.norm.mul_const (∫ x, ‖e x‖)).congr (.of_forall fun u => ?_)
 simp only [norm_mul]
 rw [integral_const_mul, integral_add_right_eq_self (fun x => ‖e x‖) (φ u)]
lemma md_left {b q C : ℝ} {V V1 V2 : ℝ → ℝ} (b0 : 0 < b) (b1 : b < 1) (q0 : 0 ≤ q) (q2 : q < 2)
  (d1 : ∀ x, HasDerivAt V (V1 x) x) (d2 : ∀ x, HasDerivAt V1 (V2 x) x)
  (B0 : ∀ x, |V x| ≤ C * exp (-|x|)) (B1 : ∀ x, |V1 x| ≤ C * exp (-|x|))
  (B2 : ∀ x, |V2 x| ≤ C * exp (-|x|))
  (iE : Integrable (fun x => exp (-(q * x)) * V x * ∫ u in Ioi (0:ℝ), mdBr V V1 x u * u ^ (-1 - b))) :
  ∫ x, exp (-(q * x)) * V x * (∫ u in Ioi (0:ℝ), mdBr V V1 x u * u ^ (-1 - b)) ≤ 0 := by
 have C0 : 0 ≤ C := by
  have := (abs_nonneg _).trans (B0 0)
  simpa using this
 set p := q / 2 with hp
 have p0 : 0 ≤ p := by linarith
 have p1 : p < 1 := by linarith
 set r := 1 - p with hr
 have r0 : 0 < r := by linarith
 have r1 : r ≤ 1 := by linarith
 set M := 4 * C with hM
 have M0 : 0 ≤ M := by positivity
 set w : ℝ → ℝ := fun y => exp (-(p * y)) with hw
 set H : ℝ → ℝ := fun y => w y * V y with hH
 set H1 : ℝ → ℝ := fun y => w y * (V1 y - p * V y) with hH1
 set H2 : ℝ → ℝ := fun y => w y * (V2 y - 2 * p * V1 y + p ^ 2 * V y) with hH2
 have dw : ∀ y, HasDerivAt w (-p * w y) y := fun y =>
  (((hasDerivAt_id y).const_mul p).neg.exp).congr_deriv (by simp only [id, hw, Pi.neg_apply]; ring)
 have dH : ∀ y, HasDerivAt H (H1 y) y := fun y => ((dw y).mul (d1 y)).congr_deriv (by simp only [hH1]; ring)
 have dH1 : ∀ y, HasDerivAt H1 (H2 y) y := fun y =>
  ((dw y).mul ((d2 y).sub ((d1 y).const_mul p))).congr_deriv (by simp only [hH2, Pi.sub_apply]; ring)
 have bw : ∀ y z c : ℝ, |z| ≤ c * C * exp (-|y|) → 0 ≤ c → c ≤ 4 → |w y * z| ≤ M * exp (-(r * |y|)) := by
  intro y z c h c0 c4
  have e : w y * exp (-|y|) ≤ exp (-(r * |y|)) := by
   rw [← exp_add, exp_le_exp, hr]
   have := mul_le_mul_of_nonneg_left (neg_le_abs y) p0
   linarith
  rw [abs_mul, abs_of_pos (exp_pos _)]
  refine (mul_le_mul_of_nonneg_left (h.trans (mul_le_mul_of_nonneg_right
   (mul_le_mul_of_nonneg_right c4 C0) (exp_pos _).le)) (exp_pos _).le).trans ?_
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left e M0
 have pV : ∀ y (f : ℝ → ℝ), (∀ x, |f x| ≤ C * exp (-|x|)) → ∀ c, 0 ≤ c → |c * f y| ≤ c * C * exp (-|y|) :=
  fun y f h c c0 => by
   rw [abs_mul, abs_of_nonneg c0, mul_assoc]; exact mul_le_mul_of_nonneg_left (h y) c0
 have bH : ∀ y, |H y| ≤ M * exp (-(r * |y|)) := fun y =>
  bw y _ 1 (by rw [one_mul]; exact B0 y) zero_le_one (by norm_num)
 have bH1 : ∀ y, |H1 y| ≤ M * exp (-(r * |y|)) := by
  intro y
  refine bw y _ 2 ((abs_sub _ _).trans ?_) zero_le_two (by norm_num)
  have := pV y V B0 p p0
  have := mul_le_mul_of_nonneg_right p1.le (mul_nonneg C0 (exp_pos (-|y|)).le)
  linarith [B1 y]
 have bH2 : ∀ y, |H2 y| ≤ M * exp (-(r * |y|)) := by
  intro y
  refine bw y _ 4 ((abs_add_le _ _).trans (add_le_add (abs_sub _ _) le_rfl) |>.trans ?_) (by norm_num) le_rfl
  have CE := mul_nonneg C0 (exp_pos (-|y|)).le
  have a := pV y V1 B1 (2 * p) (by linarith)
  have c := pV y V B0 (p ^ 2) (sq_nonneg p)
  have := mul_le_mul_of_nonneg_right (by linarith : 2 * p ≤ 2) CE
  have := mul_le_mul_of_nonneg_right (pow_le_one₀ p0 p1.le : p ^ 2 ≤ 1) CE
  linarith [B2 y]
 set g : ℝ → ℝ := fun y => H y ^ 2 with hg
 set g1 : ℝ → ℝ := fun y => 2 * H y * H1 y with hg1
 set g2 : ℝ → ℝ := fun y => 2 * H1 y * H1 y + 2 * H y * H2 y with hg2
 have dg : ∀ y, HasDerivAt g (g1 y) y := fun y => ((dH y).pow 2).congr_deriv (by simp [hg1])
 have dg1 : ∀ y, HasDerivAt g1 (g2 y) y := fun y => ((dH y).const_mul 2).mul (dH1 y)
 have two : ∀ a c y : ℝ, |a| ≤ M * exp (-(r * |y|)) → |c| ≤ M * exp (-(r * |y|)) →
   |a * c| ≤ M ^ 2 * exp (-(2 * r * |y|)) := by
  intro a c y ha hc
  rw [abs_mul]
  refine (mul_le_mul ha hc (abs_nonneg _) (mul_nonneg M0 (exp_pos _).le)).trans_eq ?_
  rw [show -(2 * r * |y|) = -(r * |y|) + -(r * |y|) by ring, exp_add]; ring
 set N2 := 4 * M ^ 2 with hN2
 have up : ∀ c y : ℝ, c ≤ 4 → c * (M ^ 2 * exp (-(2 * r * |y|))) ≤ N2 * exp (-(2 * r * |y|)) :=
  fun c y h => (mul_le_mul_of_nonneg_right h (mul_nonneg (sq_nonneg M) (exp_pos _).le)).trans_eq
   (by rw [hN2]; ring)
 have bg : ∀ y, |g y| ≤ N2 * exp (-(2 * r * |y|)) := by
  intro y
  have := two _ _ y (bH y) (bH y)
  rw [← pow_two] at this
  exact this.trans (by simpa using up 1 y (by norm_num))
 have bg1 : ∀ y, |g1 y| ≤ N2 * exp (-(2 * r * |y|)) := by
  intro y
  have := two _ _ y (bH y) (bH1 y)
  rw [show g1 y = 2 * (H y * H1 y) by simp only [hg1]; ring, abs_mul, abs_two]
  exact (mul_le_mul_of_nonneg_left this zero_le_two).trans (up 2 y (by norm_num))
 have bg2 : ∀ y, |g2 y| ≤ N2 * exp (-(2 * r * |y|)) := by
  intro y
  have a := two _ _ y (bH1 y) (bH1 y)
  have c := two _ _ y (bH y) (bH2 y)
  rw [show g2 y = 2 * (H1 y * H1 y) + 2 * (H y * H2 y) by simp only [hg2]; ring]
  refine (abs_add_le _ _).trans (le_trans ?_ (up 4 y le_rfl))
  rw [abs_mul 2, abs_mul 2, abs_two]
  linarith
 set Bg : (ℝ → ℝ) → (ℝ → ℝ) → ℝ → ℝ → ℝ := fun f f1 x u =>
  mdBr (fun y => exp (p * y) * f y) (fun y => exp (p * y) * (p * f y + f1 y)) x u with hBg
 have ew : ∀ y, exp (p * y) * w y = 1 := fun y => by
  simp only [hw]; rw [← exp_add, add_neg_cancel, exp_zero]
 have eV : ∀ x u, Bg H H1 x u = mdBr V V1 x u := by
  intro x u
  have a : (fun y => exp (p * y) * H y) = V := by
   funext y; simp only [hH]; rw [← mul_assoc, ew, one_mul]
  have c : (fun y => exp (p * y) * (p * H y + H1 y)) = V1 := by
   funext y
   rw [show p * H y + H1 y = w y * V1 y by simp only [hH, hH1]; ring, ← mul_assoc, ew, one_mul]
  simp only [hBg, a, c]
 have r2 : r ≤ 2 := by linarith
 have iBr : ∀ (f f1 f2 : ℝ → ℝ) (s m x : ℝ), 0 ≤ s → s ≤ 2 → (∀ y, HasDerivAt f (f1 y) y) →
   (∀ y, HasDerivAt f1 (f2 y) y) → (∀ y, |f y| ≤ m * exp (-(s * |y|))) →
   (∀ y, |f1 y| ≤ m * exp (-(s * |y|))) → (∀ y, |f2 y| ≤ m * exp (-(s * |y|))) →
   IntegrableOn (fun u => Bg f f1 x u * u ^ (-1 - b)) (Ioi 0) := by
  intro f f1 f2 s m x s0 s2 a c h0 h1 h2
  have m0 : 0 ≤ m := by
   have := (abs_nonneg _).trans (h0 0); simpa using this
  have cf : Continuous f := continuous_iff_continuousAt.2 fun y => (a y).continuousAt
  have cf1 : Continuous f1 := continuous_iff_continuousAt.2 fun y => (c y).continuousAt
  have meas : Measurable (fun u => Bg f f1 x u * u ^ (-1 - b)) := by
   have := cf.measurable
   have := cf1.measurable
   simp only [hBg, mdBr]; fun_prop
  refine ((md_min_int b0 b1).const_mul (96 * m * exp (p * x))).mono' meas.aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with u (u0 : 0 < u)
  have q := rpow_nonneg u0.le (-1 - b)
  have k := md_br p0 p1.le s0 s2 a c h0 h1 h2 x u0
  have le1 : ∀ z : ℝ, exp (-(s * |z|)) ≤ 1 := fun z =>
   exp_le_one_iff.2 (neg_nonpos.2 (mul_nonneg s0 (abs_nonneg _)))
  have k' := k.trans (mul_le_mul_of_nonneg_left (add_le_add (le1 x) (le1 (x + log u)))
   (mul_nonneg (mul_nonneg (by norm_num) m0) (le_min u0.le zero_le_one)))
  have e : exp (p * x) * exp (-(p * x)) = 1 := by
   rw [← exp_add, add_neg_cancel, exp_zero]
  have := mul_le_mul_of_nonneg_left k' (exp_pos (p * x)).le
  rw [abs_mul, abs_of_pos (exp_pos _), ← mul_assoc, e, one_mul] at this
  rw [norm_mul, norm_of_nonneg q, norm_eq_abs, ← mul_assoc]
  refine mul_le_mul_of_nonneg_right (this.trans_eq ?_) q
  ring
 have d0 : ∀ y : ℝ, HasDerivAt (fun _ : ℝ => (1:ℝ)) 0 y := fun y => hasDerivAt_const _ _
 have d00 : ∀ y : ℝ, HasDerivAt (fun _ : ℝ => (0:ℝ)) 0 y := fun y => hasDerivAt_const _ _
 have iV : ∀ x, IntegrableOn (fun u => Bg H H1 x u * u ^ (-1 - b)) (Ioi 0) := fun x =>
  iBr H H1 H2 r M x r0.le r2 dH dH1 bH bH1 bH2
 have r20 : 0 ≤ 2 * r := by linarith
 have r22 : 2 * r ≤ 2 := by linarith
 have ig : ∀ x, IntegrableOn (fun u => Bg g g1 x u * u ^ (-1 - b)) (Ioi 0) := fun x =>
  iBr g g1 g2 (2 * r) N2 x r20 r22 dg dg1 bg bg1 bg2
 have i1 : ∀ x, IntegrableOn (fun u => Bg (fun _ => 1) (fun _ => 0) x u * u ^ (-1 - b)) (Ioi 0) := fun x =>
  iBr _ _ (fun _ => 0) 0 1 x le_rfl zero_le_two d0 d00 (by simp) (by simp) (by simp)
 set κ : ℝ → ℝ := fun u => p * ((1 + u) ^ p - 1) - u * ((1 + u) ^ p - u ^ p) with hκ
 have er : ∀ t : ℝ, 0 < t → exp (p * log t) = t ^ p := fun t t0 => by
  rw [rpow_def_of_pos t0, mul_comm]
 have scaled : ∀ (f f1 : ℝ → ℝ) (x u : ℝ), 0 < u → exp (-(p * x)) * Bg f f1 x u
   = (1 + u) ^ p * (p * f (x + log (1 + u)) + f1 (x + log (1 + u))) - (p * f x + f1 x)
    + u * (u ^ p * f (x + log u) - (1 + u) ^ p * f (x + log (1 + u))) := by
  intro f f1 x u u0
  have u1 : (0:ℝ) < 1 + u := by linarith
  simp only [hBg, mdBr, mul_add p x, exp_add, er u u0, er _ u1, exp_neg]
  have := exp_ne_zero (p * x)
  field_simp
 have e1 : ∀ x u, 0 < u → exp (-(p * x)) * Bg (fun _ => 1) (fun _ => 0) x u = κ u := by
  intro x u u0
  rw [scaled _ _ x u u0]; simp only [hκ]; ring
 set K0 := ∫ u in Ioi (0:ℝ), κ u * u ^ (-1 - b) with hK0
 have iκ : IntegrableOn (fun u => κ u * u ^ (-1 - b)) (Ioi 0) := by
  refine IntegrableOn.congr_fun (Integrable.const_mul (i1 0) (exp (-(p * 0)))) (fun u (u0 : 0 < u) => ?_)
   measurableSet_Ioi
  rw [← mul_assoc, e1 0 u u0]
 have κ0 : ∀ u : ℝ, 0 < u → κ u ≤ 0 := by
  intro u u0
  have u1 : (0:ℝ) < 1 + u := by linarith
  set y := (1 + u) ^ (p - 1) with hy
  have y0 : 0 ≤ y := rpow_nonneg u1.le _
  have y1 : y ≤ 1 := rpow_le_one_of_one_le_of_nonpos (by linarith) (by linarith)
  have e : (1 + u) ^ p = (1 + u) * y := by
   rw [hy, mul_comm, ← rpow_add_one u1.ne', sub_add_cancel]
  have conc : p * y ≤ (1 + u) ^ p - u ^ p := by
   have B := rpow_one_add_le_one_add_mul_self (s := -(1 / (1 + u))) (p := p)
    (by rw [neg_le_neg_iff, div_le_one u1]; linarith) p0 p1.le
   have eu : u = (1 + u) * (1 + -(1 / (1 + u))) := by field_simp; ring
   have t0 : 0 ≤ 1 + -(1 / (1 + u)) := by
    have : 1 / (1 + u) ≤ 1 := by rw [div_le_one u1]; linarith
    linarith
   have := mul_le_mul_of_nonneg_left B (rpow_nonneg u1.le p)
   rw [← mul_rpow u1.le t0, ← eu, e] at this
   have e3 : (1 + u) * y * (1 + p * -(1 / (1 + u))) = (1 + u) * y - p * y := by field_simp; ring
   rw [e]; linarith
  have k1 := mul_le_mul_of_nonneg_left conc u0.le
  have k2 : p * ((1 + u) * y - 1) ≤ p * (u * y) := mul_le_mul_of_nonneg_left (by linarith) p0
  simp only [hκ]
  rw [e] at k1 ⊢
  linarith
 have K00 : K0 ≤ 0 := setIntegral_nonpos measurableSet_Ioi fun u (u0 : 0 < u) =>
  mul_nonpos_of_nonpos_of_nonneg (κ0 u u0) (rpow_nonneg u0.le _)
 have pt : ∀ x, 2 * (exp (-(q * x)) * V x * ∫ u in Ioi (0:ℝ), mdBr V V1 x u * u ^ (-1 - b))
   ≤ exp (-(p * x)) * (∫ u in Ioi (0:ℝ), Bg g g1 x u * u ^ (-1 - b)) + g x * K0 := by
  intro x
  set h : ℝ → ℝ := fun y => (H y - H x) ^ 2 with hh
  set h1 : ℝ → ℝ := fun y => 2 * (H y - H x) * H1 y with hh1
  set h2 : ℝ → ℝ := fun y => 2 * H1 y * H1 y + 2 * (H y - H x) * H2 y with hh2
  have dh : ∀ y, HasDerivAt h (h1 y) y := fun y => (((dH y).sub_const (H x)).pow 2).congr_deriv (by simp [hh1])
  have dh1 : ∀ y, HasDerivAt h1 (h2 y) y := fun y => (((dH y).sub_const (H x)).const_mul 2).mul (dH1 y)
  have le : ∀ y : ℝ, M * exp (-(r * |y|)) ≤ M := fun y =>
   mul_le_of_le_one_right M0 (exp_le_one_iff.2 (neg_nonpos.2 (mul_nonneg r0.le (abs_nonneg _))))
  have aH : ∀ y, |H y - H x| ≤ 2 * M := fun y =>
   (abs_sub _ _).trans (by linarith [(bH x).trans (le x), (bH y).trans (le y)])
  have a1 : ∀ y, |H1 y| ≤ M := fun y => (bH1 y).trans (le y)
  have a2 : ∀ y, |H2 y| ≤ M := fun y => (bH2 y).trans (le y)
  have prod : ∀ a c A B : ℝ, |a| ≤ A → |c| ≤ B → |a * c| ≤ A * B := fun a c A B ha hc => by
   rw [abs_mul]; exact mul_le_mul ha hc (abs_nonneg _) ((abs_nonneg _).trans ha)
  have b0' : ∀ y, |h y| ≤ 8 * M ^ 2 := fun y => by
   have := prod _ _ _ _ (aH y) (aH y)
   rw [← pow_two] at this
   exact this.trans (by linarith [sq_nonneg M])
  have b1' : ∀ y, |h1 y| ≤ 8 * M ^ 2 := fun y => by
   rw [show h1 y = 2 * ((H y - H x) * H1 y) by simp only [hh1]; ring, abs_mul, abs_two]
   linarith [prod _ _ _ _ (aH y) (a1 y), sq_nonneg M]
  have b2' : ∀ y, |h2 y| ≤ 8 * M ^ 2 := fun y => by
   rw [show h2 y = 2 * (H1 y * H1 y) + 2 * ((H y - H x) * H2 y) by simp only [hh2]; ring]
   refine (abs_add_le _ _).trans ?_
   rw [abs_mul 2, abs_mul 2, abs_two]
   linarith [prod _ _ _ _ (a1 y) (a1 y), prod _ _ _ _ (aH y) (a2 y), sq_nonneg M]
  have h00 : h x = 0 := by simp [hh]
  have h10 : h1 x = 0 := by simp [hh1]
  set Φ : ℝ → ℝ := fun v => v ^ (1 + p) * h (x + log v) with hΦ
  set Φ1 : ℝ → ℝ := fun v => v ^ p * ((1 + p) * h (x + log v) + h1 (x + log v)) with hΦ1
  have dΦ : ∀ v, 0 < v → HasDerivAt Φ (Φ1 v) v := by
   intro v v0
   have a := (dh (x + log v)).comp v ((hasDerivAt_log v0.ne').const_add x)
   refine ((hasDerivAt_rpow_const (p := 1 + p) (Or.inl v0.ne')).mul a).congr_deriv ?_
   have := v0.ne'
   simp only [hΦ1, Function.comp_apply]
   rw [add_sub_cancel_left, show 1 + p = p + 1 by ring, rpow_add_one v0.ne']; field_simp
  have ch : Continuous h := continuous_iff_continuousAt.2 fun y => (dh y).continuousAt
  have ch1 : Continuous h1 := continuous_iff_continuousAt.2 fun y => (dh1 y).continuousAt
  have mΦ : Measurable Φ := by have := ch.measurable; simp only [hΦ]; fun_prop
  have mΦ1 : Measurable Φ1 := by
   have := ch.measurable
   have := ch1.measurable
   simp only [hΦ1]; fun_prop
  have near : ∀ u : ℝ, 0 < u → |H (x + log (1 + u)) - H x| ≤ M * u := fun u u0 => by
   obtain ⟨l0, l1, _⟩ := md_log u0
   have := md_lip dH a1 x (x + log (1 + u))
   rw [add_sub_cancel_left, abs_of_nonneg l0] at this
   exact this.trans (mul_le_mul_of_nonneg_left l1 M0)
  have vp : ∀ v : ℝ, 1 ≤ v → 0 ≤ v ^ p ∧ v ^ p ≤ v := fun v v1 => by
   refine ⟨rpow_nonneg (by linarith) _, ?_⟩
   have := rpow_le_rpow_of_exponent_le v1 p1.le
   rwa [rpow_one] at this
  set K := 768 * M ^ 2 with hK
  have K8 : ∀ c : ℝ, c ≤ 768 → c * M ^ 2 ≤ K := fun c hc => mul_le_mul_of_nonneg_right hc (sq_nonneg M)
  have h0n : ∀ y, 0 ≤ h y := fun y => sq_nonneg _
  have big : ∀ v : ℝ, 1 ≤ v → Φ v ≤ K * v ^ 2 := fun v v1 => by
   have v0 : 0 < v := by linarith
   have q : v ^ (1 + p) ≤ v ^ 2 := by
    rw [← rpow_two]; exact rpow_le_rpow_of_exponent_le v1 (by linarith)
   refine (mul_le_mul q ((le_abs_self _).trans ((b0' _).trans (K8 8 (by norm_num)))) (h0n _)
    (sq_nonneg _)).trans_eq (mul_comm _ _)
  have Z := md_zp (b := b) (K := K) (G := Φ) (G1 := Φ1) b0 b1 dΦ mΦ mΦ1
   (fun v v0 => mul_nonneg (rpow_nonneg v0.le _) (h0n _))
   (fun u u0 u1 => by
    have q : u ^ (1 + p) ≤ u := by
     have := rpow_le_rpow_of_exponent_ge u0 u1 (show (1:ℝ) ≤ 1 + p by linarith)
     rwa [rpow_one] at this
    exact (mul_le_mul q ((le_abs_self _).trans ((b0' _).trans (K8 8 (by norm_num)))) (h0n _)
     u0.le).trans_eq (mul_comm _ _))
   (fun u u0 u1 => by
    have q : (1 + u) ^ (1 + p) ≤ 4 := by
     have := rpow_le_rpow_of_exponent_le (show 1 ≤ 1 + u by linarith) (show 1 + p ≤ 2 by linarith)
     rw [rpow_two] at this
     exact this.trans (by nlinarith)
    have s : h (x + log (1 + u)) ≤ M ^ 2 * u ^ 2 := by
     rw [← mul_pow]
     exact sq_le_sq' (abs_le.1 (near u u0)).1 (abs_le.1 (near u u0)).2
    refine (mul_le_mul q s (h0n _) (by norm_num)).trans ?_
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (K8 4 (by norm_num)) (sq_nonneg u))
   (fun u u0 u1 => by
    obtain ⟨q0, q1⟩ := vp (1 + u) (by linarith)
    have a := near u u0
    have s0 : |h (x + log (1 + u))| ≤ M ^ 2 * u := by
     have := prod _ _ _ _ a a
     rw [← pow_two] at this
     refine this.trans ?_
     have := mul_le_mul_of_nonneg_left (show u * u ≤ u by nlinarith) (sq_nonneg M)
     linear_combination this
    have s1 : |h1 (x + log (1 + u))| ≤ 2 * M ^ 2 * u := by
     rw [show h1 (x + log (1 + u)) = 2 * ((H (x + log (1 + u)) - H x) * H1 (x + log (1 + u))) by
      simp only [hh1]; ring, abs_mul, abs_two]
     linear_combination 2 * prod _ _ _ _ a (a1 (x + log (1 + u)))
    have s : |(1 + p) * h (x + log (1 + u)) + h1 (x + log (1 + u))| ≤ 4 * M ^ 2 * u := by
     refine (abs_add_le _ _).trans ?_
     rw [abs_mul, abs_of_nonneg (by linarith : 0 ≤ 1 + p)]
     have := mul_le_mul (by linarith : 1 + p ≤ 2) s0 (abs_nonneg _) zero_le_two
     linarith
    rw [abs_mul, abs_of_nonneg q0]
    refine (mul_le_mul (q1.trans (by linarith : 1 + u ≤ 2)) s (abs_nonneg _) zero_le_two).trans ?_
    have := mul_le_mul_of_nonneg_right (K8 8 (by norm_num)) u0.le
    linear_combination this)
   (fun v v1 => by
    obtain ⟨q0, q1⟩ := vp v v1
    have s : |(1 + p) * h (x + log v) + h1 (x + log v)| ≤ K := by
     refine (abs_add_le _ _).trans ?_
     rw [abs_mul, abs_of_nonneg (by linarith : 0 ≤ 1 + p)]
     have := mul_le_mul (by linarith : 1 + p ≤ 2) (b0' (x + log v)) (abs_nonneg _) zero_le_two
     have := K8 24 (by norm_num)
     linarith [b1' (x + log v)]
    rw [abs_mul, abs_of_nonneg q0, mul_comm K]
    exact mul_le_mul q1 s (abs_nonneg _) (by linarith))
   big
   (fun u u0 => by
    have k := md_br (r := 0) (M := 8 * M ^ 2) p0 p1.le le_rfl zero_le_two dh dh1
     (by simpa using b0') (by simpa using b1') (by simpa using b2') 0 u0
    have br' := md_br (r := 0) (M := 8 * M ^ 2) p0 p1.le le_rfl zero_le_two dh dh1
     (by simpa using b0') (by simpa using b1') (by simpa using b2') x u0
    have e : Φ u - Φ (1 + u) + Φ1 (1 + u) = exp (-(p * x)) * Bg h h1 x u := by
     have u1 : (0:ℝ) < 1 + u := by linarith
     rw [scaled h h1 x u u0, h00, h10]
     simp only [hΦ, hΦ1]
     rw [add_comm 1 p, rpow_add_one u0.ne', rpow_add_one u1.ne']; ring
    rw [e]
    refine br'.trans ?_
    simp only [zero_mul, neg_zero, exp_zero]
    have := mul_le_mul_of_nonneg_right (K8 768 le_rfl) (le_min u0.le zero_le_one)
    linear_combination this)
  have split : ∀ u : ℝ, 0 < u → (Φ u - Φ (1 + u) + Φ1 (1 + u)) * u ^ (-1 - b)
    = exp (-(p * x)) * (Bg g g1 x u * u ^ (-1 - b))
     - 2 * H x * exp (-(p * x)) * (Bg H H1 x u * u ^ (-1 - b)) + g x * (κ u * u ^ (-1 - b)) := by
   intro u u0
   have u1 : (0:ℝ) < 1 + u := by linarith
   have e : Φ u - Φ (1 + u) + Φ1 (1 + u) = exp (-(p * x)) * Bg h h1 x u := by
    rw [scaled h h1 x u u0, h00, h10]
    simp only [hΦ, hΦ1]
    rw [add_comm 1 p, rpow_add_one u0.ne', rpow_add_one u1.ne']; ring
   have l : exp (-(p * x)) * Bg h h1 x u = exp (-(p * x)) * Bg g g1 x u
     - 2 * H x * (exp (-(p * x)) * Bg H H1 x u) + g x * κ u := by
    rw [← e1 x u u0, scaled h h1 x u u0, scaled g g1 x u u0, scaled H H1 x u u0, scaled _ _ x u u0]
    simp only [hh, hh1, hg, hg1]; ring
   rw [e, l]; ring
  have i2 : IntegrableOn (fun u => exp (-(p * x)) * (Bg g g1 x u * u ^ (-1 - b))) (Ioi 0) :=
   Integrable.const_mul (ig x) _
  have i3 : IntegrableOn (fun u => 2 * H x * exp (-(p * x)) * (Bg H H1 x u * u ^ (-1 - b))) (Ioi 0) :=
   Integrable.const_mul (iV x) _
  have i23 : IntegrableOn (fun u => exp (-(p * x)) * (Bg g g1 x u * u ^ (-1 - b))
   - 2 * H x * exp (-(p * x)) * (Bg H H1 x u * u ^ (-1 - b))) (Ioi 0) := Integrable.sub i2 i3
  have i4 : IntegrableOn (fun u => g x * (κ u * u ^ (-1 - b))) (Ioi 0) := Integrable.const_mul iκ _
  rw [setIntegral_congr_fun measurableSet_Ioi split, integral_add i23 i4, integral_sub i2 i3,
   integral_const_mul, integral_const_mul, integral_const_mul, ← hK0] at Z
  have eq : exp (-(q * x)) * V x = H x * exp (-(p * x)) := by
   simp only [hH, hw]
   rw [show -(q * x) = -(p * x) + -(p * x) by rw [hp]; ring, exp_add]; ring
  simp only [eV] at Z
  rw [eq]
  linear_combination Z
 have cg : Continuous g := continuous_iff_continuousAt.2 fun y => (dg y).continuousAt
 have cg1 : Continuous g1 := continuous_iff_continuousAt.2 fun y => (dg1 y).continuousAt
 have ie : Integrable (fun x : ℝ => exp (-(2 * r * |x|))) := by
  refine (md_exp.comp_mul_left' (R := 2 * r) (by positivity)).congr (.of_forall fun x => ?_)
  dsimp only
  rw [abs_mul, abs_of_nonneg r20]
 have ge : ∀ (f : ℝ → ℝ), Continuous f → (∀ y, |f y| ≤ N2 * exp (-(2 * r * |y|))) → Integrable f :=
  fun f cf h => (ie.const_mul N2).mono' cf.aestronglyMeasurable (.of_forall h)
 have igg := ge g cg bg
 have igg1 := ge g1 cg1 bg1
 set N := ∫ x, g x with hN
 have N0 : 0 ≤ N := integral_nonneg fun x => sq_nonneg _
 have z1 : ∫ x, g1 x = 0 := integral_eq_zero_of_hasDerivAt_of_integrable dg igg1 igg
 set F : ℝ → ℝ → ℝ := fun x u => exp (-(p * x)) * (Bg g g1 x u * u ^ (-1 - b)) with hF
 have mF : Measurable (Function.uncurry F) := by
  have := cg.measurable
  have := cg1.measurable
  unfold Function.uncurry
  simp only [hF, hBg, mdBr]
  fun_prop
 have iF : Integrable (Function.uncurry F) (volume.prod (volume.restrict (Ioi (0:ℝ)))) := by
  have mh : Measurable (fun u : ℝ => 48 * N2 * (min u 1 * u ^ (-1 - b))) := by fun_prop
  have ih := (md_min_int b0 b1).const_mul (48 * N2)
  have me : Measurable (fun x : ℝ => exp (-(2 * r * |x|))) := by fun_prop
  have P := (md_prod ih ie mh me (measurable_const (a := (0:ℝ)))).add (md_prod ih ie mh me measurable_log)
  refine P.mono' mF.aestronglyMeasurable ?_
  filter_upwards [Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem measurableSet_Ioi)] with z hz
  obtain ⟨x, u⟩ := z
  have u0 : 0 < u := hz
  have q' := rpow_nonneg u0.le (-1 - b)
  have k := md_br p0 p1.le r20 r22 dg dg1 bg bg1 bg2 x u0
  simp only [Function.uncurry_apply_pair, hF, Pi.add_apply, add_zero]
  rw [← mul_assoc, norm_mul, norm_of_nonneg q', norm_eq_abs]
  refine (mul_le_mul_of_nonneg_right k q').trans_eq ?_
  ring
 have inner : ∀ u : ℝ, 0 < u → ∫ x, F x u = N * (κ u * u ^ (-1 - b)) := by
  intro u u0
  have e : (fun x => F x u) = fun x => ((1 + u) ^ p * (p * g (x + log (1 + u)) + g1 (x + log (1 + u)))
    - (p * g x + g1 x) + u * (u ^ p * g (x + log u) - (1 + u) ^ p * g (x + log (1 + u))))
     * u ^ (-1 - b) := by
   funext x
   simp only [hF]
   rw [← mul_assoc, scaled g g1 x u u0]
  have a := (igg.comp_add_right (log (1 + u)))
  have a1 := (igg1.comp_add_right (log (1 + u)))
  have c := (igg.comp_add_right (log u))
  have s1 : Integrable (fun x => p * g (x + log (1 + u)) + g1 (x + log (1 + u))) :=
   (a.const_mul p).add a1
  have s2 : Integrable (fun x => p * g x + g1 x) := (igg.const_mul p).add igg1
  have s3 : Integrable (fun x => u ^ p * g (x + log u) - (1 + u) ^ p * g (x + log (1 + u))) :=
   (c.const_mul _).sub (a.const_mul _)
  have s4 : Integrable (fun x => (1 + u) ^ p * (p * g (x + log (1 + u)) + g1 (x + log (1 + u)))
   - (p * g x + g1 x)) := (s1.const_mul _).sub s2
  rw [e, integral_mul_const, integral_add s4 (s3.const_mul u), integral_sub (s1.const_mul _) s2,
   integral_const_mul, integral_const_mul, integral_add (a.const_mul p) a1,
   integral_add (igg.const_mul p) igg1, integral_sub (c.const_mul _) (a.const_mul _),
   integral_const_mul, integral_const_mul, integral_const_mul, integral_const_mul,
   integral_add_right_eq_self g, integral_add_right_eq_self g1, integral_add_right_eq_self g, z1, ← hN]
  simp only [hκ]; ring
 have total : ∫ x, (∫ u in Ioi (0:ℝ), F x u) = N * K0 := by
  rw [integral_integral_swap iF, setIntegral_congr_fun measurableSet_Ioi inner, integral_const_mul]
 have iJ : Integrable (fun x => ∫ u in Ioi (0:ℝ), F x u) := iF.integral_prod_left
 have iR : Integrable (fun x => (∫ u in Ioi (0:ℝ), F x u) + g x * K0) := iJ.add (igg.mul_const K0)
 have := integral_mono (iE.const_mul 2) iR fun x => by
  have e : ∫ u in Ioi (0:ℝ), F x u
   = exp (-(p * x)) * ∫ u in Ioi (0:ℝ), Bg g g1 x u * u ^ (-1 - b) := integral_const_mul _ _
  simp only [e]
  exact pt x
 rw [integral_const_mul, integral_add iJ (igg.mul_const K0), total, integral_mul_const, ← hN] at this
 have := mul_nonpos_of_nonneg_of_nonpos N0 K00
 linarith
lemma md_img1 : exp '' Ioi 0 = Ioi 1 := by
 ext t
 constructor
 ·rintro ⟨w, hw, rfl⟩; exact one_lt_exp_iff.2 hw
 ·intro (ht : 1 < t)
  exact ⟨log t, log_pos ht, exp_log (by linarith)⟩
lemma md_img0 : (fun w => exp (-w)) '' Ioi 0 = Ioo 0 1 := by
 ext t
 constructor
 ·rintro ⟨w, (hw : 0 < w), rfl⟩
  exact ⟨exp_pos _, exp_lt_one_iff.2 (by linarith)⟩
 ·intro ht
  refine ⟨-log t, neg_pos.2 (log_neg ht.1 ht.2), ?_⟩
  simp only [neg_neg, exp_log ht.1]
lemma md_sub1 (f : ℝ → ℝ) : ∫ u in Ioi (1:ℝ), f u = ∫ w in Ioi (0:ℝ), exp w * f (exp w) := by
 rw [← md_img1, integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi
  (fun w _ => (hasDerivAt_exp w).hasDerivWithinAt) exp_injective.injOn]
 simp [abs_of_pos, exp_pos]
lemma md_inj0 : InjOn (fun w : ℝ => exp (-w)) (Ioi 0) := fun _ _ _ _ h => neg_injective (exp_injective h)
lemma md_d0 (w : ℝ) : HasDerivAt (fun w : ℝ => exp (-w)) (-exp (-w)) w :=
 ((hasDerivAt_neg w).exp).congr_deriv (by ring)
lemma md_sub0 (f : ℝ → ℝ) : ∫ u in Ioo (0:ℝ) 1, f u = ∫ w in Ioi (0:ℝ), exp (-w) * f (exp (-w)) := by
 rw [← md_img0, integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi
  (fun w _ => (md_d0 w).hasDerivWithinAt) md_inj0]
 simp [abs_of_pos, exp_pos]
lemma md_lsub (f : ℝ → ℝ≥0∞) (mf : Measurable f) : ∫⁻ u in Ioi (0:ℝ), f u = ∫⁻ w in Ioi (0:ℝ),
  (ENNReal.ofReal (exp w) * f (exp w) + ENNReal.ofReal (exp (-w)) * f (exp (-w))) := by
 have a : ∫⁻ u in Ioi (1:ℝ), f u
   = ∫⁻ w in Ioi (0:ℝ), ENNReal.ofReal (exp w) * f (exp w) := by
  rw [← md_img1, lintegral_image_eq_lintegral_abs_deriv_mul measurableSet_Ioi
   (fun w _ => (hasDerivAt_exp w).hasDerivWithinAt) exp_injective.injOn]
  simp [abs_of_pos, exp_pos]
 have c : ∫⁻ u in Ioo (0:ℝ) 1, f u
   = ∫⁻ w in Ioi (0:ℝ), ENNReal.ofReal (exp (-w)) * f (exp (-w)) := by
  rw [← md_img0, lintegral_image_eq_lintegral_abs_deriv_mul measurableSet_Ioi
   (fun w _ => (md_d0 w).hasDerivWithinAt) md_inj0]
  simp [abs_of_pos, exp_pos]
 have s : ∫⁻ u in Ioi (0:ℝ), f u = (∫⁻ u in Ioo (0:ℝ) 1, f u) + ∫⁻ u in Ioi (1:ℝ), f u := by
  rw [setLIntegral_congr (Ioi_ae_eq_Ici (a := (1:ℝ))), ← lintegral_union measurableSet_Ici
   (Set.disjoint_left.2 fun x hx hy => not_le.2 hx.2 hy), Ioo_union_Ici_eq_Ioi zero_lt_one]
 rw [s, a, c, add_comm, lintegral_add_left (by fun_prop)]
def mdQ (d w : ℝ) : ℝ := exp ((1 - d) * w) * ((1 - exp (-w)) ^ (-1 - d) - 1)
def mdP (d w : ℝ) : ℝ := exp (-((1 - d) * w))
lemma md_u {v : ℝ} (hv : 0 < v) : 0 < 1 - exp (-v) ∧ 1 - exp (-v) < 1 := by
 have h1 : exp (-v) < 1 := exp_lt_one_iff.2 (by linarith)
 have h2 := exp_pos (-v)
 exact ⟨by linarith, by linarith⟩
lemma md_Q0 {d w : ℝ} (d0 : 0 < d) (w0 : 0 < w) : 0 ≤ mdQ d w := mul_nonneg (exp_pos _).le (sub_nonneg.2
 (one_le_rpow_of_pos_of_le_one_of_nonpos (md_u w0).1 (md_u w0).2.le (by linarith)))
lemma md_Qint {d : ℝ} (d0 : 0 < d) (d1 : d < 1) :
  IntegrableOn (fun w => (mdP d w + mdQ d w) * min w 1) (Ioi 0) := by
 have mQ : Measurable (mdQ d) := by unfold mdQ; fun_prop
 have mP : Measurable (mdP d) := by unfold mdP; fun_prop
 have pint : IntegrableOn (mdP d) (Ioi 0) := by
  refine (exp_neg_integrableOn_Ioi 0 (by linarith : 0 < 1 - d)).congr_fun (fun w _ => ?_) measurableSet_Ioi
  simp only [mdP, neg_mul]
 have p : IntegrableOn (fun w => mdP d w * min w 1) (Ioi 0) := by
  refine pint.mono' (by fun_prop) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with w (w0 : 0 < w)
  have e : 0 ≤ mdP d w := (exp_pos _).le
  rw [norm_of_nonneg (mul_nonneg e (le_min w0.le zero_le_one))]
  exact mul_le_of_le_one_right e (min_le_right _ _)
 have q : IntegrableOn (fun w => mdQ d w * min w 1) (Ioi 0) := by
  have meas : Measurable (fun w => mdQ d w * min w 1) := by fun_prop
  have i : IntegrableOn (fun w : ℝ => w ^ (-d) * exp (-d * w)) (Ioi 0) := by
   simpa only [rpow_one] using
    integrableOn_rpow_mul_exp_neg_mul_rpow (by linarith : -1 < -d) one_pos d0
  have j := Integrable.add i (exp_neg_integrableOn_Ioi 0 d0)
  refine (j.const_mul 8).mono' meas.aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with w (w0 : 0 < w)
  have hu := md_u w0
  set y := 1 - exp (-w) with hy
  set m := min w 1 with hm
  have m0 : 0 < m := lt_min w0 one_pos
  have low : m / 2 ≤ y := by
   have a : exp (-w) * exp w = 1 := by rw [← exp_add, neg_add_cancel, exp_zero]
   have c := mul_le_mul_of_nonneg_left (add_one_le_exp w) (exp_pos (-w)).le
   have h1 : m ≤ w := min_le_left _ _
   have h2 : m ≤ 1 := min_le_right _ _
   nlinarith [exp_pos (-w)]
  have b : y ^ (-1 - d) ≤ 4 * m ^ (-1 - d) := by
   refine (rpow_le_rpow_of_nonpos (by linarith) low (by linarith)).trans ?_
   rw [div_rpow m0.le zero_le_two, div_eq_mul_inv, ← rpow_neg zero_le_two, mul_comm]
   refine mul_le_mul_of_nonneg_right ?_ (rpow_nonneg m0.le _)
   refine (rpow_le_rpow_of_exponent_le one_le_two (show -(-1 - d) ≤ 2 by linarith)).trans ?_
   norm_num
  have B : y ^ (-1 - d) - 1 ≤ (1 + d) * exp (-w) * y ^ (-1 - d) := by
   have bern : 1 - (1 + d) * exp (-w) ≤ y ^ (1 + d) := by
    have := one_add_mul_self_le_rpow_one_add (s := -exp (-w)) (p := 1 + d)
     (by have := hu.1; linarith) (by linarith)
    rw [hy, sub_eq_add_neg, sub_eq_add_neg, ← mul_neg]; exact this
   have e : y ^ (-1 - d) * y ^ (1 + d) = 1 := by
    rw [← rpow_add hu.1, show -1 - d + (1 + d) = 0 by ring, rpow_zero]
   have := mul_le_mul_of_nonneg_left bern (rpow_nonneg hu.1.le (-1 - d))
   rw [e] at this
   linear_combination this
  have Q : mdQ d w ≤ 8 * exp (-d * w) * m ^ (-1 - d) := by
   have e : exp ((1 - d) * w) * exp (-w) = exp (-d * w) := by
    rw [← exp_add]; congr 1; ring
   refine (mul_le_mul_of_nonneg_left (B.trans (mul_le_mul
    (mul_le_mul_of_nonneg_right (by linarith : 1 + d ≤ 2) (exp_pos _).le) b
    (rpow_nonneg hu.1.le _) (by positivity))) (exp_pos _).le).trans_eq ?_
   linear_combination 8 * m ^ (-1 - d) * e
  have le : m ^ (-d) ≤ w ^ (-d) + 1 := by
   have := rpow_nonneg w0.le (-d)
   rcases le_total w 1 with h | h
   ·rw [hm, min_eq_left h]; linarith
   ·rw [hm, min_eq_right h, one_rpow]; linarith
  rw [norm_of_nonneg (mul_nonneg (md_Q0 d0 w0) m0.le), Pi.add_apply]
  refine (mul_le_mul_of_nonneg_right Q m0.le).trans ?_
  have e : m ^ (-d) = m ^ (-1 - d) * m := by rw [← rpow_add_one m0.ne']; congr 1; ring
  have := mul_le_mul_of_nonneg_left le (show 0 ≤ 8 * exp (-d * w) by positivity)
  rw [e] at this
  linear_combination this
 exact (p.add q).congr (.of_forall fun w => by simp only [Pi.add_apply, add_mul])
lemma md_conv {d C : ℝ} {D : ℝ → ℝ} (d0 : 0 < d) (d1 : d < 1) (mD : Measurable D) (D0 : D 0 = 0)
  (bD : ∀ h, |D h| ≤ C * min |h| 1)
  (iF : IntegrableOn (fun u => (u * D (log u) - (1 + u) * D (log (1 + u))) * u ^ (-1 - d)) (Ioi 0)) :
  ∫ u in Ioi (0:ℝ), (u * D (log u) - (1 + u) * D (log (1 + u))) * u ^ (-1 - d)
   = ∫ w in Ioi (0:ℝ), (mdP d w * D (-w) - mdQ d w * D w) := by
 have C0 : 0 ≤ C := by
  have := (abs_nonneg _).trans (bD 1); simpa using this
 have bD1 : ∀ h, |D h| ≤ C := fun h => (bD h).trans (mul_le_of_le_one_right C0 (min_le_right _ _))
 set g : ℝ → ℝ := fun v => v ^ (-d) * D (log v) with hg
 set c : ℝ → ℝ := fun v => (v * (v - 1) ^ (-1 - d) - v ^ (-d)) * D (log v) with hc
 have mg : Measurable g := by simp only [hg]; fun_prop
 have pw : ∀ v : ℝ, 0 < v → v ^ (-d) = v * v ^ (-1 - d) := fun v v0 => by
  rw [mul_comm, ← rpow_add_one v0.ne']; congr 1; ring
 have split : ∀ u : ℝ, 0 < u → (u * D (log u) - (1 + u) * D (log (1 + u))) * u ^ (-1 - d)
   = (g u - g (u + 1)) - c (u + 1) := by
  intro u u0
  simp only [hg, hc, pw u u0, add_sub_cancel_right, add_comm u 1]; ring
 have ic : IntegrableOn (fun u => c (u + 1)) (Ioi 0) := by
  have m : Measurable (fun u => c (u + 1)) := by simp only [hc]; fun_prop
  refine ((md_min_int d0 d1).const_mul (2 * C)).mono' m.aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with u (u0 : 0 < u)
  have q := rpow_nonneg u0.le (-1 - d)
  obtain ⟨l0, l1, _⟩ := md_log u0
  have l1' : |D (log (1 + u))| ≤ C * min u 1 := by
   refine (bD _).trans (mul_le_mul_of_nonneg_left (min_le_min ?_ le_rfl) C0)
   rwa [abs_of_nonneg l0]
  have e : c (u + 1) = (u ^ (-1 - d) + (u ^ (-d) - (u + 1) ^ (-d))) * D (log (1 + u)) := by
   simp only [hc, add_sub_cancel_right, pw u u0, add_comm u 1]; ring
  have k := md_kb d0 u0
  rw [e, norm_mul, norm_of_nonneg (by linarith [k.1]), norm_eq_abs]
  refine (mul_le_mul (show _ ≤ 2 * u ^ (-1 - d) by
   linarith [k.2, mul_le_of_le_one_left q d1.le]) l1' (abs_nonneg _) (by positivity)).trans_eq ?_
  ring
 have iD : IntegrableOn (fun u => g u - g (u + 1)) (Ioi 0) :=
  (Integrable.add iF ic).congr ((ae_restrict_iff' measurableSet_Ioi).2 (.of_forall fun u u0 => by
   simp only [Pi.add_apply, split u u0]; ring))
 have gb : ∀ v : ℝ, 0 ≤ v → ‖g v‖ ≤ C * v ^ (-d) := fun v v0 => by
  have q := rpow_nonneg v0 (-d)
  rw [norm_mul, norm_of_nonneg q, mul_comm C]
  exact mul_le_mul_of_nonneg_left (bD1 _) q
 have ig : ∀ x y : ℝ, 0 ≤ x → 0 ≤ y → IntervalIntegrable g volume x y := fun x y x0 y0 =>
  ((intervalIntegral.intervalIntegrable_rpow' (by linarith : -1 < -d)).const_mul C).mono_fun'
   mg.aestronglyMeasurable ((ae_restrict_iff' measurableSet_uIoc).2 (.of_forall fun u hu =>
    gb u ((le_min x0 y0).trans_lt hu.1).le))
 have sh := md_shift d0 ig (fun v v1 => gb v (by linarith)) iD
 rw [setIntegral_congr_fun measurableSet_Ioi split, integral_sub iD ic, sh,
  intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo]
 have va : ∫ u in Ioo (0:ℝ) 1, g u = ∫ w in Ioi (0:ℝ), mdP d w * D (-w) := by
  rw [md_sub0]
  refine setIntegral_congr_fun measurableSet_Ioi fun w _ => ?_
  simp only [hg, mdP, log_exp]
  rw [← exp_mul, ← mul_assoc, ← exp_add]; congr 2; ring
 have vc : ∫ u in Ioi (0:ℝ), c (u + 1) = ∫ w in Ioi (0:ℝ), mdQ d w * D w := by
  have sh : ∫ u in Ioi (0:ℝ), c (u + 1) = ∫ v in Ioi (1:ℝ), c v := by
   have := (measurePreserving_add_right volume (1:ℝ)).setIntegral_preimage_emb
    (MeasurableEquiv.addRight (1:ℝ)).measurableEmbedding c (Ioi 1)
   rwa [preimage_add_const_Ioi, sub_self] at this
  rw [sh, md_sub1]
  refine setIntegral_congr_fun measurableSet_Ioi fun w (w0 : 0 < w) => ?_
  have hu := (md_u w0).1
  have e : exp w - 1 = exp w * (1 - exp (-w)) := by
   rw [mul_sub, ← exp_add, add_neg_cancel, exp_zero, mul_one]
  have e1 : exp w * (exp w * exp (w * (-1 - d))) = exp ((1 - d) * w) := by
   rw [← exp_add, ← exp_add]; congr 1; ring
  have e2 : exp w * exp (w * -d) = exp ((1 - d) * w) := by
   rw [← exp_add]; congr 1; ring
  simp only [hc, mdQ, log_exp]
  rw [e, mul_rpow (exp_pos _).le hu.le, ← exp_mul, ← exp_mul]
  linear_combination (D w * (1 - exp (-w)) ^ (-1 - d)) * e1 - D w * e2
 have iP : IntegrableOn (fun w => mdP d w * D (-w)) (Ioi 0) ∧ IntegrableOn (fun w => mdQ d w * D w) (Ioi 0) := by
  have mQ : Measurable (mdQ d) := by unfold mdQ; fun_prop
  have mP : Measurable (mdP d) := by unfold mdP; fun_prop
  have B := (md_Qint d0 d1).const_mul C
  constructor <;> refine B.mono' (by fun_prop) ?_ <;>
   filter_upwards [ae_restrict_mem measurableSet_Ioi] with w (w0 : 0 < w)
  all_goals
   have P0 : 0 ≤ mdP d w := (exp_pos _).le
   have Q0 := md_Q0 d0 w0
   have m0 : 0 ≤ min w 1 := le_min w0.le zero_le_one
  ·rw [norm_mul, norm_of_nonneg P0, norm_eq_abs]
   have := bD (-w)
   rw [abs_neg, abs_of_pos w0] at this
   refine (mul_le_mul_of_nonneg_left this P0).trans ?_
   nlinarith [mul_nonneg (mul_nonneg C0 Q0) m0]
  ·rw [norm_mul, norm_of_nonneg Q0, norm_eq_abs]
   have := bD w
   rw [abs_of_pos w0] at this
   refine (mul_le_mul_of_nonneg_left this Q0).trans ?_
   nlinarith [mul_nonneg (mul_nonneg C0 P0) m0]
 rw [va, vc, integral_sub iP.1 iP.2]
lemma md_PQ {d K w a c : ℝ} {f g : ℝ → ℝ} (d0 : 0 < d) (w0 : 0 < w) (K0 : 0 ≤ K)
  (hf : ∀ h, |f h| ≤ K * min |h| 1) (hg : ∀ h, |g h| ≤ K * min |h| 1) (ha : |a| = w) (hc : |c| = w) :
  |mdP d w * f a - mdQ d w * g c| ≤ K * ((mdP d w + mdQ d w) * min w 1) := by
 have P0 : 0 ≤ mdP d w := (exp_pos _).le
 have Q0 := md_Q0 d0 w0
 have x := hf a
 have y := hg c
 rw [ha] at x
 rw [hc] at y
 refine (abs_sub _ _).trans ?_
 rw [abs_mul, abs_mul, abs_of_nonneg P0, abs_of_nonneg Q0]
 refine (add_le_add (mul_le_mul_of_nonneg_left x P0) (mul_le_mul_of_nonneg_left y Q0)).trans_eq ?_
 ring
lemma md_prodPQ {d K : ℝ} {h : ℝ → ℝ} {B : ℝ → ℝ → ℝ} (d0 : 0 < d) (d1 : d < 1) (ih : Integrable h)
  (m : Measurable (fun p : ℝ × ℝ => h p.1 * B p.1 p.2))
  (bB : ∀ x w, 0 < w → |B x w| ≤ K * ((mdP d w + mdQ d w) * min w 1)) :
  Integrable (fun p : ℝ × ℝ => h p.1 * B p.1 p.2) (volume.prod (volume.restrict (Ioi 0))) := by
 refine (ih.norm.mul_prod ((md_Qint d0 d1).const_mul K)).mono' m.aestronglyMeasurable ?_
 filter_upwards [Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem measurableSet_Ioi)] with p hp
 rw [norm_mul]
 exact mul_le_mul_of_nonneg_left (bB _ _ hp) (norm_nonneg _)
lemma md_sym {d C M : ℝ} {V N : ℝ → ℝ} (d0 : 0 < d) (d2 : d ≤ 1 / 2) (iV : Integrable V) (cV : Continuous V)
  (bV : ∀ x, |V x| ≤ C) (lV : ∀ x h, |V (x + h) - V x| ≤ C * min |h| 1) (cN : Continuous N)
  (N0 : ∀ x, 0 ≤ N x) (bN : ∀ x, |N x| ≤ M) (lN : ∀ x h, |N (x + h) - N x| ≤ M * min |h| 1)
  (gN : ∀ x w, 0 < w → N (x + w) ≤ exp ((1 - 2 * d) * w) * N x) :
  Integrable (fun x => N x * V x * ∫ w in Ioi (0:ℝ), (mdP d w * (V (x + -w) - V x) - mdQ d w * (V (x + w) - V x)))
  ∧ Integrable (fun x => V x ^ 2 * ∫ w in Ioi (0:ℝ), (mdP d w * (N (x + w) - N x) - mdQ d w * (N (x + -w) - N x)))
  ∧ ∫ x, V x ^ 2 * (∫ w in Ioi (0:ℝ), (mdP d w * (N (x + w) - N x) - mdQ d w * (N (x + -w) - N x)))
   ≤ 2 * ∫ x, N x * V x * ∫ w in Ioi (0:ℝ), (mdP d w * (V (x + -w) - V x) - mdQ d w * (V (x + w) - V x)) := by
 have d1 : d < 1 := by linarith
 have C0 : 0 ≤ C := (abs_nonneg _).trans (bV 0)
 have M0 : 0 ≤ M := (abs_nonneg _).trans (bN 0)
 have mQ : Measurable (mdQ d) := by unfold mdQ; fun_prop
 have mP : Measurable (mdP d) := by unfold mdP; fun_prop
 have mV := cV.measurable
 have mN := cN.measurable
 have bi : ∀ (f g : ℝ → ℝ) (K : ℝ), Integrable f → Measurable g → (∀ x, |g x| ≤ K) →
   Integrable (fun x => g x * f x) := fun f g K hf hg hb =>
  hf.bdd_mul (c := K) hg.aestronglyMeasurable (.of_forall hb)
 have i2 : Integrable (fun x => V x ^ 2) := by
  simp only [pow_two]
  exact iV.mul_bdd (c := C) cV.aestronglyMeasurable (.of_forall bV)
 set X : ℝ → ℝ → ℝ := fun x w => N x * V x * (mdP d w * (V (x + -w) - V x) - mdQ d w * (V (x + w) - V x)) with hX
 set Y : ℝ → ℝ → ℝ := fun x w => V x ^ 2 * (mdP d w * (N (x + w) - N x) - mdQ d w * (N (x + -w) - N x)) with hY
 have iX : Integrable (Function.uncurry X) (volume.prod (volume.restrict (Ioi (0:ℝ)))) :=
  md_prodPQ (K := C) (h := fun x => N x * V x)
   (B := fun x w => mdP d w * (V (x + -w) - V x) - mdQ d w * (V (x + w) - V x)) d0 d1 (bi _ _ M iV mN bN)
   (by fun_prop) fun x w w0 => md_PQ d0 w0 (f := fun h => V (x + h) - V x) (g := fun h => V (x + h) - V x)
    C0 (lV x) (lV x) (by rw [abs_neg, abs_of_pos w0]) (abs_of_pos w0)
 have iY : Integrable (Function.uncurry Y) (volume.prod (volume.restrict (Ioi (0:ℝ)))) :=
  md_prodPQ (K := M) (h := fun x => V x ^ 2)
   (B := fun x w => mdP d w * (N (x + w) - N x) - mdQ d w * (N (x + -w) - N x)) d0 d1 i2
   (by fun_prop) fun x w w0 => md_PQ d0 w0 (f := fun h => N (x + h) - N x) (g := fun h => N (x + h) - N x)
    M0 (lN x) (lN x) (abs_of_pos w0) (by rw [abs_neg, abs_of_pos w0])
 have eX : ∀ x, ∫ w in Ioi (0:ℝ), X x w
   = N x * V x * ∫ w in Ioi (0:ℝ), (mdP d w * (V (x + -w) - V x) - mdQ d w * (V (x + w) - V x)) :=
  fun x => integral_const_mul _ _
 have eY : ∀ x, ∫ w in Ioi (0:ℝ), Y x w
   = V x ^ 2 * ∫ w in Ioi (0:ℝ), (mdP d w * (N (x + w) - N x) - mdQ d w * (N (x + -w) - N x)) :=
  fun x => integral_const_mul _ _
 refine ⟨iX.integral_prod_left.congr (.of_forall eX), iY.integral_prod_left.congr (.of_forall eY), ?_⟩
 rw [← integral_congr_ae (.of_forall eX), ← integral_congr_ae (.of_forall eY),
  integral_integral_swap iX, integral_integral_swap iY, ← integral_const_mul]
 refine integral_mono_ae iY.integral_prod_right (iX.integral_prod_right.const_mul 2) ?_
 filter_upwards [iX.prod_left_ae, iY.prod_left_ae, ae_restrict_mem measurableSet_Ioi] with w hXw hYw (w0 : 0 < w)
 simp only [Function.uncurry_apply_pair] at hXw hYw
 set P := mdP d w with hP
 set Q := mdQ d w with hQ
 have P0 : 0 ≤ P := (exp_pos _).le
 have Q0 : 0 ≤ Q := md_Q0 d0 w0
 have sq : ∀ h : ℝ, Integrable (fun x => (V (x + h) - V x) ^ 2) := by
  intro h
  simp only [pow_two]
  exact ((iV.comp_add_right h).sub iV).mul_bdd (c := C + C) (by fun_prop)
   (.of_forall fun x => (abs_sub _ _).trans (add_le_add (bV _) (bV _)))
 have tr : ∀ f : ℝ → ℝ, Integrable f → ∀ a : ℝ,
   Integrable (fun x => f (x + a) - f x) ∧ ∫ x, (f (x + a) - f x) = 0 := fun f hf a =>
  ⟨(hf.comp_add_right a).sub hf, by
   rw [integral_sub (hf.comp_add_right a) hf, integral_add_right_eq_self f a, sub_self]⟩
 have g := tr (fun x => N (x + w) * V x ^ 2) (bi _ _ M i2 (by fun_prop) (fun x => bN _)) (-w)
 have h := tr (fun x => N (x + -w) * V x ^ 2) (bi _ _ M i2 (by fun_prop) (fun x => bN _)) w
 have k := tr (fun x => N (x + w) * (V (x + w) - V x) ^ 2) (bi _ _ M (sq _) (by fun_prop) (fun x => bN _)) (-w)
 have i1 : Integrable (fun x => P * (N (x + -w + w) * V (x + -w) ^ 2 - N (x + w) * V x ^ 2)
  - Q * (N (x + w + -w) * V (x + w) ^ 2 - N (x + -w) * V x ^ 2)) := (g.1.const_mul P).sub (h.1.const_mul Q)
 have i3 : Integrable (fun x => P * (N (x + -w + w) * V (x + -w) ^ 2 - N (x + w) * V x ^ 2)
   - Q * (N (x + w + -w) * V (x + w) ^ 2 - N (x + -w) * V x ^ 2)
   - P * (N (x + -w + w) * (V (x + -w + w) - V (x + -w)) ^ 2 - N (x + w) * (V (x + w) - V x) ^ 2)) :=
  i1.sub (k.1.const_mul P)
 have z : Integrable (fun x => (Q * N x - P * N (x + w)) * (V (x + w) - V x) ^ 2) :=
  bi _ _ (Q * M + P * M) (sq w) (by fun_prop) fun x => by
   refine (abs_sub _ _).trans ?_
   rw [abs_mul, abs_mul, abs_of_nonneg Q0, abs_of_nonneg P0]
   exact add_le_add (mul_le_mul_of_nonneg_left (bN _) Q0) (mul_le_mul_of_nonneg_left (bN _) P0)
 have e : (fun x => 2 * X x w - Y x w) = fun x =>
   P * (N (x + -w + w) * V (x + -w) ^ 2 - N (x + w) * V x ^ 2)
   - Q * (N (x + w + -w) * V (x + w) ^ 2 - N (x + -w) * V x ^ 2)
   - P * (N (x + -w + w) * (V (x + -w + w) - V (x + -w)) ^ 2 - N (x + w) * (V (x + w) - V x) ^ 2)
   + (Q * N x - P * N (x + w)) * (V (x + w) - V x) ^ 2 := by
  funext x
  simp only [hX, hY, neg_add_cancel_right, add_neg_cancel_right, ← hP, ← hQ]; ring
 have pos : 0 ≤ ∫ x, (Q * N x - P * N (x + w)) * (V (x + w) - V x) ^ 2 := by
  refine integral_nonneg fun x => mul_nonneg (sub_nonneg.2 ?_) (sq_nonneg _)
  refine (mul_le_mul_of_nonneg_left (gN x w w0) P0).trans ?_
  rw [← mul_assoc]
  refine mul_le_mul_of_nonneg_right ?_ (N0 x)
  have hu := md_u w0
  have bern : 1 + (1 + d) * exp (-w) ≤ (1 - exp (-w)) ^ (-1 - d) := by
   rw [rpow_def_of_pos hu.1]
   refine le_trans ?_ (add_one_le_exp _)
   have := log_le_sub_one_of_pos hu.1
   nlinarith
  have a : exp (-(d * w)) ≤ Q := by
   have e : exp (-(d * w)) = exp ((1 - d) * w) * exp (-w) := by
    rw [← exp_add]; congr 1; ring
   rw [e, hQ]
   refine mul_le_mul_of_nonneg_left ?_ (exp_pos _).le
   have := mul_nonneg d0.le (exp_pos (-w)).le
   linarith
  refine le_trans (le_of_eq ?_) a
  rw [hP, mdP, ← exp_add]; congr 1; ring
 have iXw : Integrable (fun x => 2 * X x w) := hXw.const_mul 2
 have total : ∫ x, (2 * X x w - Y x w) = ∫ x, (Q * N x - P * N (x + w)) * (V (x + w) - V x) ^ 2 := by
  rw [e, integral_add i3 z, integral_sub i1 (k.1.const_mul P), integral_sub (g.1.const_mul P) (h.1.const_mul Q),
   integral_const_mul, integral_const_mul, integral_const_mul, g.2, h.2, k.2]
  ring
 rw [integral_sub iXw hYw, integral_const_mul] at total
 linarith
def mdPhi (d s : ℝ) (f : ℝ → ℝ) (u : ℝ) : ℝ :=
 (if u < 1 then -(((1 - u) ^ (-1 - d) - 1) * u ^ (-1 - d)) else u ^ (-1 - d)) * (f s - f (s * u) / u)
def mdD (f : ℝ → ℝ) (s t : ℝ) : ℝ := f s + f t - f (s + t)
def mdm (τ : ℝ) : ℝ → ℝ := fun x => min x τ
lemma md_m1_nn {d s u : ℝ} (d0 : 0 ≤ d) (hs : 0 < s) (u0 : 0 < u) : 0 ≤ mdPhi d s (mdm 1) u := by
 unfold mdPhi mdm
 have q := rpow_nonneg u0.le (-1 - d)
 have e : min (s * u) 1 / u = min s (1 / u) := by
  rw [← min_div_div_right u0.le, mul_div_cancel_right₀ _ u0.ne']
 rw [e]
 split_ifs with h
 ·have : (1:ℝ) ≤ 1 / u := by rw [le_div_iff₀ u0]; linarith
  have h1 : min s 1 ≤ min s (1 / u) := min_le_min le_rfl this
  have : 1 ≤ (1 - u) ^ (-1 - d) :=
   one_le_rpow_of_pos_of_le_one_of_nonpos (by linarith) (by linarith) (by linarith)
  exact mul_nonneg_of_nonpos_of_nonpos (neg_nonpos.2 (mul_nonneg (by linarith) q)) (by linarith)
 ·have : 1 / u ≤ 1 := by rw [div_le_one u0]; linarith
  have h1 : min s (1 / u) ≤ min s 1 := min_le_min le_rfl this
  exact mul_nonneg q (by linarith)
lemma md_D_nn {τ s t : ℝ} (τ0 : 0 ≤ τ) (s0 : 0 ≤ s) (t0 : 0 ≤ t) : 0 ≤ mdD (mdm τ) s t := by
 unfold mdD mdm
 rcases le_total s τ with a | a <;> rcases le_total t τ with b | b <;>
  rcases le_total (s + t) τ with c | c <;>
  simp only [min_eq_left, min_eq_right, a, b, c] <;> linarith
lemma md_H {u : ℝ} (u0 : 0 < u) (u1 : u < 1) :
  (1 - u) * u ^ (-(5:ℝ)/2) * ((1 - u) ^ (-(3:ℝ)/2) - 1 - 3 * u / 2)
   ≤ 15/8 * u ^ (-(1:ℝ)/2) + (1 - u) ^ (-(1:ℝ)/2) := by
 have v0 : 0 < 1 - u := by linarith
 have half : ∀ v : ℝ, 0 ≤ v → v ^ (-(1:ℝ)/2) = (√v)⁻¹ := fun v h => by
  rw [neg_div, rpow_neg h, ← sqrt_eq_rpow]
 rw [show -(5:ℝ)/2 = -(1:ℝ)/2 - 2 by ring, show -(3:ℝ)/2 = -(1:ℝ)/2 - 1 by ring, rpow_sub u0,
  rpow_sub_one v0.ne', rpow_two, half u u0.le, half _ v0.le]
 set a := √u
 set w := √(1 - u) with hw
 have a0 : 0 < a := sqrt_pos.2 u0
 have w0 : 0 < w := sqrt_pos.2 v0
 have aa : a ^ 2 = u := sq_sqrt u0.le
 have ww : w ^ 2 = 1 - u := sq_sqrt v0.le
 have w1 : w ≤ 1 := by nlinarith
 have a1 : a ≤ 1 := by nlinarith
 have eu : u = 1 - w ^ 2 := by linarith
 have e : (1 - u) * (w⁻¹ / (1 - u) - 1 - 3 * u / 2) = u ^ 2 * ((2 + w) / (2 * w * (1 + w) ^ 2) + 3 / 2) := by
  have h : 1 - w ^ 2 ≠ 0 := by rw [← eu]; exact u0.ne'
  have h' : 1 - (1 - w ^ 2) ≠ 0 := by rw [sub_sub_cancel]; positivity
  rw [eu]
  field_simp
  ring
 have X : (2 + w) / (2 * w * (1 + w) ^ 2) ≤ w⁻¹ - 5 / 8 := by
  rw [div_le_iff₀ (by positivity)]
  have : (w⁻¹ - 5 / 8) * (2 * w * (1 + w) ^ 2) = 2 * (1 - 5 / 8 * w) * (1 + w) ^ 2 := by field_simp
  rw [this]
  nlinarith [mul_nonneg w0.le (sub_nonneg.2 w1), mul_nonneg (mul_nonneg w0.le w0.le) (sub_nonneg.2 w1)]
 have aw : a⁻¹ * w⁻¹ ≤ a⁻¹ + w⁻¹ := by
  have h : 1 ≤ a + w := by nlinarith
  have := mul_le_mul_of_nonneg_left h (mul_pos (inv_pos.2 a0) (inv_pos.2 w0)).le
  have e : a⁻¹ * w⁻¹ * (a + w) = a⁻¹ + w⁻¹ := by field_simp; ring
  linarith
 have l : (1 - u) * (a⁻¹ / u ^ 2) * (w⁻¹ / (1 - u) - 1 - 3 * u / 2)
   = a⁻¹ * ((2 + w) / (2 * w * (1 + w) ^ 2) + 3 / 2) := by
  have := u0.ne'
  rw [mul_right_comm, e]; field_simp
 rw [l]
 have := mul_le_mul_of_nonneg_left X (inv_pos.2 a0).le
 linarith [inv_pos.2 a0]
lemma md_Hint : IntegrableOn (fun u : ℝ => 15/8 * u ^ (-(1:ℝ)/2) + (1 - u) ^ (-(1:ℝ)/2)) (Ioo 0 1) ∧
  ∫ u in Ioo (0:ℝ) 1, (15/8 * u ^ (-(1:ℝ)/2) + (1 - u) ^ (-(1:ℝ)/2)) = 23/4 := by
 have a : IntervalIntegrable (fun u : ℝ => u ^ (-(1:ℝ)/2)) volume 0 1 :=
  intervalIntegral.intervalIntegrable_rpow' (by norm_num)
 have c : IntervalIntegrable (fun u : ℝ => (1 - u) ^ (-(1:ℝ)/2)) volume 0 1 := by
  have := (a.comp_sub_left 1).symm
  rwa [sub_self, sub_zero] at this
 have v : ∫ u in (0:ℝ)..1, u ^ (-(1:ℝ)/2) = 2 := by
  rw [integral_rpow (Or.inl (by norm_num)), one_rpow, zero_rpow (by norm_num)]; norm_num
 have w : ∫ u in (0:ℝ)..1, (1 - u) ^ (-(1:ℝ)/2) = 2 := by
  rw [intervalIntegral.integral_comp_sub_left (fun u => u ^ (-(1:ℝ)/2)) 1, sub_self, sub_zero, v]
 have i := (a.const_mul (15/8)).add c
 refine ⟨((intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).1 i).mono_set Ioo_subset_Ioc_self, ?_⟩
 rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le zero_le_one,
  intervalIntegral.integral_add (a.const_mul _) c, intervalIntegral.integral_const_mul, v, w]
 norm_num
lemma md_scaleI {p a : ℝ} (a0 : 0 < a) {f : ℝ → ℝ} (i : IntegrableOn (fun t => t ^ (-1 - p) * f t) (Ioi 0)) :
  IntegrableOn (fun t => t ^ (-1 - p) * f (a * t)) (Ioi 0) ∧
  ∫ t in Ioi (0:ℝ), t ^ (-1 - p) * f (a * t) = a ^ p * ∫ t in Ioi (0:ℝ), t ^ (-1 - p) * f t := by
 have e : EqOn (fun t => a ^ (1 + p) * ((a * t) ^ (-1 - p) * f (a * t)))
   (fun t => t ^ (-1 - p) * f (a * t)) (Ioi 0) := by
  intro t (t0 : 0 < t)
  dsimp only
  rw [mul_rpow a0.le t0.le, mul_assoc, ← mul_assoc, ← mul_assoc, ← rpow_add a0,
   show 1 + p + (-1 - p) = 0 by ring, rpow_zero, one_mul]
 have j : IntegrableOn (fun t => (a * t) ^ (-1 - p) * f (a * t)) (Ioi 0) :=
  (integrableOn_Ioi_comp_mul_left_iff (fun t => t ^ (-1 - p) * f t) 0 a0).2 (by rwa [mul_zero])
 refine ⟨IntegrableOn.congr_fun (Integrable.const_mul j _) e measurableSet_Ioi, ?_⟩
 rw [← setIntegral_congr_fun measurableSet_Ioi e, integral_const_mul,
  integral_comp_mul_left_Ioi (fun t => t ^ (-1 - p) * f t) 0 a0, mul_zero, smul_eq_mul,
  rpow_add a0, rpow_one]
 field_simp
lemma md_pow {p c : ℝ} (p0 : 0 < p) (c0 : 0 < c) : IntegrableOn (fun u : ℝ => u ^ (-1 - p)) (Ioi c) ∧
  ∫ u in Ioi c, u ^ (-1 - p) = c ^ (-p) / p := by
 refine ⟨integrableOn_Ioi_rpow_of_lt (by linarith) c0, ?_⟩
 rw [integral_Ioi_rpow_of_lt (by linarith) c0, show -1 - p + 1 = -p by ring, neg_div_neg_eq]
lemma md_T {d s : ℝ} (d0 : 0 < d) (d1 : d < 1) (s0 : 0 ≤ s) :
  IntegrableOn (fun t => t ^ (-1 - d) * mdD (mdm 1) s t) (Ioi 0) := by
 have m : Measurable (fun t => t ^ (-1 - d) * mdD (mdm 1) s t) := by unfold mdD mdm; fun_prop
 refine (md_min_int d0 d1).mono' m.aestronglyMeasurable ?_
 filter_upwards [ae_restrict_mem measurableSet_Ioi] with t (t0 : 0 < t)
 have q := rpow_nonneg t0.le (-1 - d)
 have le : mdD (mdm 1) s t ≤ min t 1 := by
  have : min s 1 ≤ min (s + t) 1 := min_le_min (by linarith) le_rfl
  simp only [mdD, mdm]; linarith
 rw [norm_of_nonneg (mul_nonneg q (md_D_nn zero_le_one s0 t0.le)), mul_comm]
 exact mul_le_mul_of_nonneg_right le q
lemma md_K1 {d s : ℝ} (d0 : 0 < d) (d2 : d ≤ 1 / 2) (s0 : 0 < s) :
  ∫⁻ u in Ioi (0:ℝ), ENNReal.ofReal (mdPhi d s (mdm 1) u)
   ≤ ENNReal.ofReal (19/10 * s ^ d * ∫ t in Ioi (0:ℝ), t ^ (-1 - d) * mdD (mdm 1) s t) := by
 have d1 : d < 1 := by linarith
 have h1 : 0 < 1 - d := by linarith
 have h2 : 0 < 1 + d := by linarith
 have sd : 0 < s ^ d := rpow_pos_of_pos s0 d
 have i1 : ∀ c : ℝ, 0 < c → IntegrableOn (fun u : ℝ => u ^ (-1 - d)) (Ioi c) ∧
  ∫ u in Ioi c, u ^ (-1 - d) = c ^ (-d) / d := fun c c0 => md_pow d0 c0
 have i2 : ∀ c : ℝ, 0 < c → IntegrableOn (fun u : ℝ => u ^ (-2 - d)) (Ioi c) ∧
   ∫ u in Ioi c, u ^ (-2 - d) = c ^ (-1 - d) / (1 + d) := by
  intro c c0
  have := md_pow h2 c0
  rwa [show -1 - (1 + d) = -2 - d by ring, show -(1 + d) = -1 - d by ring] at this
 have p2 : ∀ u : ℝ, 0 < u → u ^ (-2 - d) = u ^ (-1 - d) / u := fun u u0 => by
  rw [show -2 - d = -1 - d - 1 by ring, rpow_sub_one u0.ne']
 have inv : ∀ p : ℝ, (1 / s) ^ (-p) = s ^ p := fun p => by
  rw [one_div, inv_rpow s0.le, rpow_neg s0.le, inv_inv]
 have iT := md_T d0 d1 s0.le
 have nT : 0 ≤ᵐ[volume.restrict (Ioi 0)] fun t => t ^ (-1 - d) * mdD (mdm 1) s t :=
  (ae_restrict_iff' measurableSet_Ioi).2 (.of_forall fun t (t0 : 0 < t) =>
   mul_nonneg (rpow_nonneg t0.le _) (md_D_nn zero_le_one s0.le t0.le))
 suffices ∃ g, IntegrableOn g (Ioi 0) ∧ (∀ u, 0 < u → mdPhi d s (mdm 1) u ≤ g u) ∧
   ∫ u in Ioi (0:ℝ), g u ≤ 19/10 * s ^ d * ∫ t in Ioi (0:ℝ), t ^ (-1 - d) * mdD (mdm 1) s t by
  obtain ⟨g, ig, le, I⟩ := this
  refine (setLIntegral_mono' measurableSet_Ioi fun u hu => ENNReal.ofReal_le_ofReal (le u hu)).trans ?_
  rw [← ofReal_integral_eq_lintegral_ofReal ig ((ae_restrict_iff' measurableSet_Ioi).2
   (.of_forall fun u u0 => (md_m1_nn d0.le s0 u0).trans (le u u0)))]
  exact ENNReal.ofReal_le_ofReal I
 rcases le_total s 1 with s1 | s1
 ·have T : s / d ≤ ∫ t in Ioi (0:ℝ), t ^ (-1 - d) * mdD (mdm 1) s t := by
   refine le_of_eq_of_le ?_ (setIntegral_mono_set iT nT (Ioi_subset_Ioi zero_le_one).eventuallyLE)
   have e : EqOn (fun t => t ^ (-1 - d) * mdD (mdm 1) s t) (fun t : ℝ => s * t ^ (-1 - d)) (Ioi 1) := by
    intro t (t1 : 1 < t)
    simp only [mdD, mdm, min_eq_left s1, min_eq_right t1.le, min_eq_right (by linarith : 1 ≤ s + t)]
    ring
   rw [setIntegral_congr_fun measurableSet_Ioi e, integral_const_mul, (i1 1 one_pos).2, one_rpow,
    mul_one_div]
  set c := 1 / s with hc
  have c0 : 0 < c := by positivity
  have c1 : 1 ≤ c := by rw [hc, le_div_iff₀ s0]; linarith
  have ig0 : IntegrableOn (fun u : ℝ => s * u ^ (-1 - d) - u ^ (-2 - d)) (Ioi c) :=
   Integrable.sub (Integrable.const_mul (i1 c c0).1 s) (i2 c c0).1
  refine ⟨(Ioi c).indicator (fun u => s * u ^ (-1 - d) - u ^ (-2 - d)),
   (ig0.integrable_indicator measurableSet_Ioi).integrableOn, fun u u0 => le_of_eq ?_, ?_⟩
  ·unfold mdPhi mdm
   rw [min_eq_left s1]
   by_cases h : c < u
   ·have su : 1 < s * u := by rwa [hc, div_lt_iff₀ s0, mul_comm] at h
    rw [indicator_of_mem (show u ∈ Ioi c from h), if_neg (not_lt.2 (c1.trans h.le)),
     min_eq_right su.le, p2 u u0]
    ring
   ·have su : s * u ≤ 1 := by
     have := (le_div_iff₀ s0).1 (not_lt.1 h); linarith
    rw [indicator_of_notMem (show u ∉ Ioi c from h), min_eq_left su,
     mul_div_cancel_right₀ _ u0.ne', sub_self, mul_zero]
  ·have e2 : c ^ (-1 - d) = s ^ d * s := by
    rw [show -1 - d = -(d + 1) by ring, hc, inv, rpow_add_one s0.ne']
   rw [setIntegral_indicator measurableSet_Ioi, Set.inter_eq_right.2 (Ioi_subset_Ioi c0.le),
    integral_sub ((i1 c c0).1.const_mul s) (i2 c c0).1, integral_const_mul, (i1 c c0).2,
    (i2 c c0).2, hc, inv, ← hc, e2]
   refine le_trans ?_ (mul_le_mul_of_nonneg_left T (by positivity))
   have e : s * (s ^ d / d) - s ^ d * s / (1 + d) = s ^ d * (s / d) * (1 / (1 + d)) := by
    field_simp; ring
   rw [e, show 19 / 10 * s ^ d * (s / d) = s ^ d * (s / d) * (19/10) by ring]
   refine mul_le_mul_of_nonneg_left ?_ (by positivity)
   rw [div_le_iff₀ h2]; linarith
 ·set A := 1 / (1 - d) + 1 / d with hA
  have im := md_min_int d0 d1
  have vm : ∫ t in Ioi (0:ℝ), t ^ (-1 - d) * min t 1 = A := by
   have im' : IntegrableOn (fun t : ℝ => t ^ (-1 - d) * min t 1) (Ioi 0) :=
    im.congr (.of_forall fun t => mul_comm _ _)
   have a : EqOn (fun t : ℝ => t ^ (-1 - d) * min t 1) (fun t => t ^ (-d)) (Ioc 0 1) := by
    intro t ht
    dsimp only
    rw [min_eq_left ht.2, ← rpow_add_one ht.1.ne']; congr 1; ring
   have b : EqOn (fun t : ℝ => t ^ (-1 - d) * min t 1) (fun t => t ^ (-1 - d)) (Ioi 1) := by
    intro t (ht : 1 < t)
    dsimp only
    rw [min_eq_right ht.le, mul_one]
   rw [← Ioc_union_Ioi_eq_Ioi (zero_le_one' ℝ), setIntegral_union (Ioc_disjoint_Ioi le_rfl)
     measurableSet_Ioi (im'.mono_set Ioc_subset_Ioi_self) (im'.mono_set (Ioi_subset_Ioi zero_le_one)),
    setIntegral_congr_fun measurableSet_Ioc a, setIntegral_congr_fun measurableSet_Ioi b,
    ← intervalIntegral.integral_of_le zero_le_one, integral_rpow (Or.inl (by linarith)),
    (i1 1 one_pos).2, one_rpow, one_rpow, zero_rpow (by linarith), sub_zero, neg_add_eq_sub]
  have T : ∫ t in Ioi (0:ℝ), t ^ (-1 - d) * mdD (mdm 1) s t = A := by
   rw [← vm]
   refine setIntegral_congr_fun measurableSet_Ioi fun t (t0 : 0 < t) => ?_
   simp only [mdD, mdm, min_eq_right s1, min_eq_right (by linarith : 1 ≤ s + t)]
   ring
  have j := md_scaleI (p := d) (f := fun t => min t 1) s0 (im.congr (.of_forall fun t => mul_comm _ _))
  set M : ℝ → ℝ := fun u => u ^ (-1 - d) * min (s * u) 1 - u ^ (-1 - d) * min u 1 with hM
  have i0 : IntegrableOn (fun u : ℝ => u ^ (-1 - d) * min u 1) (Ioi 0) := im.congr (.of_forall fun t => mul_comm _ _)
  have iM : IntegrableOn M (Ioi 0) := Integrable.sub j.1 i0
  have vM : ∫ u in Ioi (0:ℝ), M u = (s ^ d - 1) * A := by
   rw [integral_sub j.1 i0, j.2, vm]; ring
  have H := md_Hint
  set F : ℝ → ℝ := fun u => 15/8 * u ^ (-(1:ℝ)/2) + (1 - u) ^ (-(1:ℝ)/2) with hF
  have ig1 := IntegrableOn.integrable_indicator (s := Ioo (0:ℝ) 1) (f := F) H.1 measurableSet_Ioo
  have ig20 : IntegrableOn (fun u : ℝ => u ^ (-1 - d) - u ^ (-2 - d)) (Ici 1) := by
   rw [integrableOn_Ici_iff_integrableOn_Ioi]; exact (i1 1 one_pos).1.sub (i2 1 one_pos).1
  have ig2 := ig20.integrable_indicator measurableSet_Ici
  have iM' : IntegrableOn (fun u => (1 + d) * M u) (Ioi 0) := Integrable.const_mul iM _
  have i12 : IntegrableOn (fun u => (1 + d) * M u + (Ioo 0 1).indicator F u) (Ioi 0) :=
   Integrable.add iM' ig1.integrableOn
  refine ⟨fun u => (1 + d) * M u + (Ioo 0 1).indicator F u
   + (Ici 1).indicator (fun u => u ^ (-1 - d) - u ^ (-2 - d)) u, Integrable.add i12 ig2.integrableOn,
   fun u u0 => ?_, ?_⟩
  ·have q := rpow_nonneg u0.le (-1 - d)
   dsimp only
   unfold mdPhi mdm
   rw [min_eq_right s1]
   by_cases h : u < 1
   ·have v0 : 0 < 1 - u := by linarith
    have e : min (s * u) 1 / u = min s (1 / u) := by
     rw [← min_div_div_right u0.le, mul_div_cancel_right₀ _ u0.ne']
    rw [indicator_of_mem (show u ∈ Ioo (0:ℝ) 1 from ⟨u0, h⟩),
     indicator_of_notMem (show u ∉ Ici (1:ℝ) from not_le.2 h), add_zero, if_pos h, e]
    have iu : 1 ≤ 1 / u := by rw [le_div_iff₀ u0]; linarith
    have e2 : -(((1 - u) ^ (-1 - d) - 1) * u ^ (-1 - d)) * (1 - min s (1 / u))
      = ((1 - u) ^ (-1 - d) - 1) * u ^ (-1 - d) * min (s - 1) (1 / u - 1) := by
     rw [min_sub_sub_right]; ring
    rw [e2]
    set m := min (s - 1) (1 / u - 1) with hm
    have m0 : 0 ≤ m := le_min (by linarith) (by linarith)
    have m1 : m ≤ 1 / u - 1 := min_le_right _ _
    set Fu := (1 - u) ^ (-(3:ℝ)/2) - 1 - 3 * u / 2 with hFu
    have bern : ∀ c : ℝ, 0 ≤ c → 1 + c * u ≤ (1 - u) ^ (-c) := by
     intro c c0
     rw [rpow_def_of_pos v0]
     refine le_trans ?_ (add_one_le_exp _)
     have := mul_le_mul_of_nonneg_left (log_le_sub_one_of_pos v0) c0
     linarith
    have F0 : 0 ≤ Fu := by
     have := bern (3/2) (by norm_num)
     rw [show -(3/2 : ℝ) = -(3:ℝ)/2 by ring] at this
     linarith
    have key : (1 - u) ^ (-1 - d) - 1 ≤ (1 + d) * u + Fu := by
     have a : (1 - u) ^ (-(3:ℝ)/2) = (1 - u) ^ (-1 - d) * (1 - u) ^ (-(1/2 - d)) := by
      rw [← rpow_add v0]; congr 1; ring
     have c2 : 1 ≤ (1 - u) ^ (-1 - d) :=
      one_le_rpow_of_pos_of_le_one_of_nonpos v0 (by linarith) (by linarith)
     have : 0 ≤ (1/2 - d) * u := mul_nonneg (by linarith) u0.le
     have c4 := mul_le_mul_of_nonneg_left (bern (1/2 - d) (by linarith)) (zero_le_one.trans c2)
     rw [← a] at c4
     have c5 := mul_le_mul_of_nonneg_right c2 this
     rw [hFu]; nlinarith
    have pu : u ^ (-1 - d) * u = u ^ (-d) := by
     rw [← rpow_add_one u0.ne']; congr 1; ring
    have le32 : u ^ (-1 - d) ≤ u ^ (-(3:ℝ)/2) := rpow_le_rpow_of_exponent_ge u0 h.le (by linarith)
    have p5 : u ^ (-(3:ℝ)/2) * (1 / u - 1) = (1 - u) * u ^ (-(5:ℝ)/2) := by
     rw [show -(3:ℝ)/2 = -(5:ℝ)/2 + 1 by ring, rpow_add_one u0.ne']
     field_simp
    have t : u ^ (-1 - d) * m ≤ (1 - u) * u ^ (-(5:ℝ)/2) :=
     (mul_le_mul le32 m1 m0 (rpow_nonneg u0.le _)).trans_eq p5
    have s1' := mul_le_mul_of_nonneg_right key (mul_nonneg q m0)
    have s2 := mul_le_mul_of_nonneg_left t F0
    have eM : M u = u ^ (-1 - d) * u * m := by
     have e3 : min (s * u) 1 - u = u * m := by
      rw [hm, mul_min_of_nonneg _ _ u0.le, mul_sub u, mul_sub u, mul_one_div_cancel u0.ne', mul_one, mul_comm u s,
       min_sub_sub_right]
     simp only [hM]
     rw [min_eq_left h.le, mul_assoc, ← e3, mul_sub]
    simp only [hF, eM]
    linear_combination s1' + s2 + md_H u0 h
   ·have h' : 1 ≤ u := not_lt.1 h
    have su : 1 ≤ s * u := by
     have := mul_le_mul s1 h' zero_le_one s0.le; simpa using this
    have eM : M u = 0 := by simp only [hM, min_eq_right su, min_eq_right h', sub_self]
    rw [indicator_of_notMem (show u ∉ Ioo (0:ℝ) 1 from fun k => h k.2),
     indicator_of_mem (show u ∈ Ici (1:ℝ) from h'), eM, mul_zero, zero_add, zero_add, if_neg h,
     min_eq_right su, p2 u u0]
    exact le_of_eq (by ring)
  ·rw [integral_add i12 ig2.integrableOn, integral_add iM' ig1.integrableOn, T, integral_const_mul, vM,
    setIntegral_indicator measurableSet_Ioo,
    Set.inter_eq_right.2 Ioo_subset_Ioi_self, H.2, setIntegral_indicator measurableSet_Ici,
    Set.inter_eq_right.2 (Ici_subset_Ioi.2 (one_pos (α := ℝ))), integral_Ici_eq_integral_Ioi,
    integral_sub (i1 1 one_pos).1 (i2 1 one_pos).1, (i1 1 one_pos).2, (i2 1 one_pos).2,
    one_rpow, one_rpow, hA]
   have s1d : 1 ≤ s ^ d := one_le_rpow s1 d0.le
   have q' : (1 - d) / (1 + d) + 23/4 * d * (1 - d) ≤ 19/10 := by
    rw [div_add' _ _ _ h2.ne', div_le_iff₀ h2]
    nlinarith [mul_nonneg (sq_nonneg (d - 0.4)) (by linarith : 0 ≤ d + 0.8)]
   have key : (1 + d) * (s ^ d - 1) + 23/4 * (d * (1 - d)) + (1 - d) / (1 + d) ≤ 19/10 * s ^ d := by
    nlinarith [mul_nonneg (by linarith : 0 ≤ 9/10 - d) (by linarith : 0 ≤ s ^ d - 1)]
   have e1 : (1 + d) * ((s ^ d - 1) * (1 / (1 - d) + 1 / d)) + 23/4 + (1 / d - 1 / (1 + d))
     = ((1 + d) * (s ^ d - 1) + 23/4 * (d * (1 - d)) + (1 - d) / (1 + d)) / (d * (1 - d)) := by
    field_simp
    ring
   have e2 : 19/10 * s ^ d * (1 / (1 - d) + 1 / d) = 19/10 * s ^ d / (d * (1 - d)) := by
    field_simp; ring
   rw [e1, e2]
   exact div_le_div_of_nonneg_right key (mul_pos d0 h1).le
lemma md_K2 {d s : ℝ} {ι : Type*} [MeasurableSpace ι] {μ : Measure ι} [SFinite μ] {w a : ι → ℝ} {B : ℝ → ℝ}
  (d0 : 0 < d) (d2 : d ≤ 1 / 2) (s0 : 0 < s) (mw : Measurable w) (ma : Measurable a)
  (pos : ∀ᵐ z ∂μ, 0 ≤ w z ∧ 0 < a z) (iB : ∀ t, 0 < t → Integrable (fun z => w z * mdm 1 (a z * t)) μ)
  (hB : ∀ t, 0 < t → B t = ∫ z, w z * mdm 1 (a z * t) ∂μ)
  (I : IntegrableOn (fun t => t ^ (-1 - d) * mdD B s t) (Ioi 0)) :
  (∀ u, 0 < u → 0 ≤ mdPhi d s B u) ∧
  ∫⁻ u in Ioi (0:ℝ), ENNReal.ofReal (mdPhi d s B u)
   ≤ ENNReal.ofReal (19/10 * s ^ d * ∫ t in Ioi (0:ℝ), t ^ (-1 - d) * mdD B s t) := by
 have c0 : 0 ≤ 19/10 * s ^ d := by have := rpow_nonneg s0.le d; positivity
 have P : ∀ u : ℝ, 0 < u → 0 ≤ mdPhi d s B u ∧ ENNReal.ofReal (mdPhi d s B u)
   = ∫⁻ z, ENNReal.ofReal (w z) * ENNReal.ofReal (mdPhi d (a z * s) (mdm 1) u) ∂μ := by
  intro u u0
  have su : 0 < s * u := mul_pos s0 u0
  set L := (if u < 1 then -(((1 - u) ^ (-1 - d) - 1) * u ^ (-1 - d)) else u ^ (-1 - d)) with hL
  have e : (fun z => w z * mdPhi d (a z * s) (mdm 1) u)
    = fun z => L * (w z * mdm 1 (a z * s)) - L / u * (w z * mdm 1 (a z * (s * u))) := by
   funext z; simp only [mdPhi, ← hL]; rw [mul_assoc (a z) s u]; ring
  have i1 := (iB s s0).const_mul L
  have i2 := (iB _ su).const_mul (L / u)
  have i : Integrable (fun z => w z * mdPhi d (a z * s) (mdm 1) u) μ := by rw [e]; exact i1.sub i2
  have v : mdPhi d s B u = ∫ z, w z * mdPhi d (a z * s) (mdm 1) u ∂μ := by
   rw [e, integral_sub i1 i2, integral_const_mul, integral_const_mul, mdPhi, ← hL, hB s s0, hB _ su]
   ring
  have nn : ∀ᵐ z ∂μ, 0 ≤ w z * mdPhi d (a z * s) (mdm 1) u :=
   pos.mono fun z h => mul_nonneg h.1 (md_m1_nn d0.le (mul_pos h.2 s0) u0)
  refine ⟨v ▸ integral_nonneg_of_ae nn, ?_⟩
  rw [v, ofReal_integral_eq_lintegral_ofReal i nn]
  exact lintegral_congr_ae (pos.mono fun z h => ENNReal.ofReal_mul h.1)
 refine ⟨fun u u0 => (P u u0).1, ?_⟩
 have m1 : Measurable (Function.uncurry fun u z =>
   ENNReal.ofReal (w z) * ENNReal.ofReal (mdPhi d (a z * s) (mdm 1) u)) := by
  unfold Function.uncurry mdPhi mdm
  exact (by fun_prop : Measurable fun p : ℝ × ι => ENNReal.ofReal (w p.2)).mul
   (Measurable.ennreal_ofReal (Measurable.mul (Measurable.ite
    (measurableSet_lt measurable_fst measurable_const) (by fun_prop) (by fun_prop)) (by fun_prop)))
 have m2 : Measurable (Function.uncurry fun z t =>
   ENNReal.ofReal (w z) * ENNReal.ofReal (t ^ (-1 - d) * mdD (mdm 1) (a z * s) (a z * t))) := by
  unfold Function.uncurry mdD mdm; fun_prop
 have S : ∀ z, 0 ≤ w z ∧ 0 < a z → ENNReal.ofReal (w z) * ∫⁻ u in Ioi (0:ℝ),
    ENNReal.ofReal (mdPhi d (a z * s) (mdm 1) u)
   ≤ ENNReal.ofReal (19/10 * s ^ d) * ∫⁻ t in Ioi (0:ℝ),
    ENNReal.ofReal (w z) * ENNReal.ofReal (t ^ (-1 - d) * mdD (mdm 1) (a z * s) (a z * t)) := by
  intro z ⟨_, a0⟩
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, mul_left_comm (ENNReal.ofReal (19/10 * s ^ d))]
  refine mul_le_mul' le_rfl ((md_K1 d0 d2 (mul_pos a0 s0)).trans ?_)
  have j := md_scaleI (p := d) a0 (md_T d0 (by linarith : d < 1) (mul_pos a0 s0).le)
  rw [← ofReal_integral_eq_lintegral_ofReal j.1 ((ae_restrict_iff' measurableSet_Ioi).2
   (.of_forall fun t (t0 : 0 < t) => mul_nonneg (rpow_nonneg t0.le _)
    (md_D_nn zero_le_one (mul_pos a0 s0).le (mul_pos a0 t0).le))), j.2, ← ENNReal.ofReal_mul c0,
   mul_rpow a0.le s0.le]
  exact le_of_eq (congrArg _ (by ring))
 have Q : ∀ t : ℝ, 0 < t → ∫⁻ z, ENNReal.ofReal (w z) *
   ENNReal.ofReal (t ^ (-1 - d) * mdD (mdm 1) (a z * s) (a z * t)) ∂μ
   = ENNReal.ofReal (t ^ (-1 - d) * mdD B s t) ∧ 0 ≤ t ^ (-1 - d) * mdD B s t := by
  intro t t0
  have e : (fun z => w z * (t ^ (-1 - d) * mdD (mdm 1) (a z * s) (a z * t))) = fun z => t ^ (-1 - d) *
    (w z * mdm 1 (a z * s) + w z * mdm 1 (a z * t) - w z * mdm 1 (a z * (s + t))) := by
   funext z; simp only [mdD]; rw [mul_add (a z)]; ring
  have i1 := iB s s0
  have i2 := iB t t0
  have i3 := iB _ (add_pos s0 t0)
  have i12 : Integrable (fun z => w z * mdm 1 (a z * s) + w z * mdm 1 (a z * t)) μ := i1.add i2
  have i : Integrable (fun z => w z * (t ^ (-1 - d) * mdD (mdm 1) (a z * s) (a z * t))) μ := by
   rw [e]; exact (i12.sub i3).const_mul _
  have v : t ^ (-1 - d) * mdD B s t = ∫ z, w z * (t ^ (-1 - d) * mdD (mdm 1) (a z * s) (a z * t)) ∂μ := by
   rw [e, integral_const_mul, integral_sub i12 i3, integral_add i1 i2, mdD, hB s s0, hB t t0,
    hB _ (add_pos s0 t0)]
  have nn : ∀ᵐ z ∂μ, 0 ≤ w z * (t ^ (-1 - d) * mdD (mdm 1) (a z * s) (a z * t)) :=
   pos.mono fun z h => mul_nonneg h.1 (mul_nonneg (rpow_nonneg t0.le _)
    (md_D_nn zero_le_one (mul_pos h.2 s0).le (mul_pos h.2 t0).le))
  refine ⟨?_, v ▸ integral_nonneg_of_ae nn⟩
  rw [v, ofReal_integral_eq_lintegral_ofReal i nn]
  exact lintegral_congr_ae (pos.mono fun z h => (ENNReal.ofReal_mul h.1).symm)
 rw [setLIntegral_congr_fun measurableSet_Ioi (fun u u0 => (P u u0).2),
  lintegral_lintegral_swap m1.aemeasurable, ENNReal.ofReal_mul c0, ofReal_integral_eq_lintegral_ofReal I
   ((ae_restrict_iff' measurableSet_Ioi).2 (.of_forall fun t ht => (Q t ht).2)),
  ← setLIntegral_congr_fun measurableSet_Ioi (fun t ht => (Q t ht).1),
  ← lintegral_lintegral_swap m2.aemeasurable, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
 refine lintegral_mono_ae (pos.mono fun z h => ?_)
 rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
 exact S z h
lemma md_mix {X : ℝ} (X0 : 0 ≤ X) : ∫ τ in Ioi (0:ℝ), exp (-τ) * min X τ = k0 X := by
 have i : IntegrableOn (fun τ => exp (-τ) * min X τ) (Ioi 0) := by
  have e0 : IntegrableOn (fun t : ℝ => exp (-t)) (Ioi 0) := by
   simpa using exp_neg_integrableOn_Ioi 0 one_pos
  refine (e0.mul_const X).mono' (by fun_prop) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with τ (t0 : 0 < τ)
  rw [norm_of_nonneg (mul_nonneg (exp_pos _).le (le_min X0 t0.le))]
  exact mul_le_mul_of_nonneg_left (min_le_left _ _) (exp_pos _).le
 have a : ∫ τ in (0:ℝ)..X, exp (-τ) * min X τ = 1 - (X + 1) * exp (-X) := by
  have D : ∀ τ : ℝ, HasDerivAt (fun τ => -((τ + 1) * exp (-τ))) (exp (-τ) * τ) τ := fun τ =>
   (((hasDerivAt_id τ).add_const 1).mul ((hasDerivAt_neg τ).exp)).neg.congr_deriv (by simp only [id]; ring)
  have e : EqOn (fun τ => exp (-τ) * min X τ) (fun τ => exp (-τ) * τ) (uIcc 0 X) := by
   intro τ hτ
   rw [uIcc_of_le X0] at hτ
   simp only [min_eq_right hτ.2]
  rw [intervalIntegral.integral_congr e, intervalIntegral.integral_eq_sub_of_hasDerivAt
   (fun τ _ => D τ) (Continuous.intervalIntegrable (by fun_prop) _ _)]
  simp; ring
 have b : ∫ τ in Ioi X, exp (-τ) * min X τ = exp (-X) * X := by
  have : EqOn (fun τ => exp (-τ) * min X τ) (fun τ => exp (-τ) * X) (Ioi X) := by
   intro τ (h : X < τ)
   simp only [min_eq_left h.le]
  rw [setIntegral_congr_fun measurableSet_Ioi this, integral_mul_const, integral_exp_neg_Ioi]
 rw [← intervalIntegral.integral_interval_add_Ioi i (i.mono_set (Ioi_subset_Ioi X0)), a, b, k0]
 ring
def md1 (ν : Measure ℝ) (β s : ℝ) : ℝ := ∫ x, x * exp (-(s * x)) * x ^ β ∂ν
def md2 (ν : Measure ℝ) (β s : ℝ) : ℝ := ∫ x, x ^ 2 * exp (-(s * x)) * x ^ β ∂ν
lemma md_elem {y : ℝ} (y0 : 0 ≤ y) : y * exp (-y) ≤ k0 y ∧ y ^ 2 * exp (-y) ≤ 2 * k0 y ∧
  k0 y ≤ y ∧ y - k0 y ≤ y ^ 2 / 2 := by
 have e : exp (-y) * exp y = 1 := by rw [← exp_add, neg_add_cancel, exp_zero]
 have p := (exp_pos (-y)).le
 have q := quadratic_le_exp_of_nonneg y0
 have m := mul_le_mul_of_nonneg_left q p
 rw [e] at m
 have a := mul_nonneg p y0
 have b := mul_nonneg p (sq_nonneg y)
 have k := k2_nonneg y0
 unfold k2 k1 at k
 refine ⟨?_, ?_, k0_le_self y, ?_⟩
 ·unfold k0; nlinarith
 ·unfold k0; nlinarith
 ·unfold k0; linarith
structure MdD (ν : Measure ℝ) (β : ℝ) : Prop where
 pos : ∀ᵐ x ∂ν, 0 < x
 i1 : Integrable (fun x => x ^ (1 + β)) ν
 i2 : Integrable (fun x => x ^ (2 + β)) ν
lemma md_facts {ν : Measure ℝ} {β : ℝ} (h : MdD ν β) {s : ℝ} (s0 : 0 < s) :
  Integrable (fun x => k0 (s * x) * x ^ β) ν ∧ Integrable (fun x => x * exp (-(s * x)) * x ^ β) ν ∧
  Integrable (fun x => x ^ 2 * exp (-(s * x)) * x ^ β) ν ∧
  0 ≤ Tr ν β s ∧ 0 ≤ md1 ν β s ∧ 0 ≤ md2 ν β s ∧ s * md1 ν β s ≤ Tr ν β s ∧
  s ^ 2 * md2 ν β s ≤ 2 * Tr ν β s ∧ Tr ν β s ≤ s * (∫ x, x ^ (1 + β) ∂ν) ∧
  s * (∫ x, x ^ (1 + β) ∂ν) - Tr ν β s ≤ s ^ 2 * (∫ x, x ^ (2 + β) ∂ν) / 2 ∧
  md1 ν β s ≤ ∫ x, x ^ (1 + β) ∂ν ∧ (∫ x, x ^ (1 + β) ∂ν) - md1 ν β s ≤ s * (∫ x, x ^ (2 + β) ∂ν) ∧
  md2 ν β s ≤ ∫ x, x ^ (2 + β) ∂ν := by
 have p1 : ∀ x : ℝ, 0 < x → x ^ (1 + β) = x * x ^ β := fun x x0 => by rw [rpow_add x0, rpow_one]
 have p2 : ∀ x : ℝ, 0 < x → x ^ (2 + β) = x ^ 2 * x ^ β := fun x x0 => by rw [rpow_add x0, rpow_two]
 have pt : ∀ x : ℝ, 0 < x → 0 ≤ k0 (s * x) * x ^ β ∧ 0 ≤ x * exp (-(s * x)) * x ^ β ∧
   0 ≤ x ^ 2 * exp (-(s * x)) * x ^ β ∧
   s * (x * exp (-(s * x)) * x ^ β) ≤ k0 (s * x) * x ^ β ∧
   s ^ 2 * (x ^ 2 * exp (-(s * x)) * x ^ β) ≤ 2 * (k0 (s * x) * x ^ β) ∧
   k0 (s * x) * x ^ β ≤ s * x ^ (1 + β) ∧
   s * x ^ (1 + β) - k0 (s * x) * x ^ β ≤ s ^ 2 * x ^ (2 + β) / 2 ∧
   x * exp (-(s * x)) * x ^ β ≤ x ^ (1 + β) ∧
   x ^ (1 + β) - x * exp (-(s * x)) * x ^ β ≤ s * x ^ (2 + β) ∧
   x ^ 2 * exp (-(s * x)) * x ^ β ≤ x ^ (2 + β) := by
  intro x x0
  have sx : 0 ≤ s * x := (mul_pos s0 x0).le
  obtain ⟨a, b, c, d⟩ := md_elem sx
  have q := rpow_nonneg x0.le β
  have e0 := (exp_pos (-(s * x))).le
  have e1 : exp (-(s * x)) ≤ 1 := exp_le_one_iff.2 (by linarith)
  have k := k0_nonneg sx
  have xq := mul_nonneg x0.le q
  have x2q := mul_nonneg (sq_nonneg x) q
  rw [p1 x x0, p2 x x0]
  refine ⟨mul_nonneg k q, mul_nonneg (mul_nonneg x0.le e0) q, mul_nonneg (mul_nonneg (sq_nonneg x) e0) q,
   ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  ·have := mul_le_mul_of_nonneg_right a q; linear_combination this
  ·have := mul_le_mul_of_nonneg_right b q; linear_combination this
  ·have := mul_le_mul_of_nonneg_right c q; linear_combination this
  ·have := mul_le_mul_of_nonneg_right d q; linear_combination this
  ·have := mul_le_mul_of_nonneg_left e1 xq; linear_combination this
  ·have : 1 - exp (-(s * x)) ≤ s * x := c
   have := mul_le_mul_of_nonneg_left this xq; linear_combination this
  ·have := mul_le_mul_of_nonneg_left e1 x2q; linear_combination this
 have mk : Measurable (fun x => k0 (s * x) * x ^ β) :=
  (continuous_k0.measurable.comp (measurable_const_mul s)).mul (by fun_prop)
 have dom : ∀ (f g : ℝ → ℝ), Measurable f → Integrable g ν → (∀ x, 0 < x → 0 ≤ f x ∧ f x ≤ g x) →
   Integrable f ν := fun f g mf ig H =>
  ig.mono' mf.aestronglyMeasurable (h.pos.mono fun x x0 => by
   rw [norm_of_nonneg (H x x0).1]; exact (H x x0).2)
 have ik : Integrable (fun x => k0 (s * x) * x ^ β) ν :=
  dom _ _ mk (h.i1.const_mul s) fun x x0 => ⟨(pt x x0).1, (pt x x0).2.2.2.2.2.1⟩
 have i1 : Integrable (fun x => x * exp (-(s * x)) * x ^ β) ν :=
  dom _ _ (by fun_prop) h.i1 fun x x0 => ⟨(pt x x0).2.1, (pt x x0).2.2.2.2.2.2.2.1⟩
 have i2 : Integrable (fun x => x ^ 2 * exp (-(s * x)) * x ^ β) ν :=
  dom _ _ (by fun_prop) h.i2 fun x x0 => ⟨(pt x x0).2.2.1, (pt x x0).2.2.2.2.2.2.2.2.2⟩
 have T : Tr ν β s = ∫ x, k0 (s * x) * x ^ β ∂ν := rfl
 have mono : ∀ f g : ℝ → ℝ, Integrable f ν → Integrable g ν → (∀ x, 0 < x → f x ≤ g x) →
  ∫ x, f x ∂ν ≤ ∫ x, g x ∂ν := fun f g a b H => integral_mono_ae a b (h.pos.mono H)
 have nn : ∀ f : ℝ → ℝ, (∀ x, 0 < x → 0 ≤ f x) → 0 ≤ ∫ x, f x ∂ν := fun f H => integral_nonneg_of_ae (h.pos.mono H)
 refine ⟨ik, i1, i2, nn _ fun x x0 => (pt x x0).1, nn _ fun x x0 => (pt x x0).2.1,
  nn _ fun x x0 => (pt x x0).2.2.1, ?_, ?_, ?_, ?_, mono _ _ i1 h.i1 fun x x0 => (pt x x0).2.2.2.2.2.2.2.1,
  ?_, mono _ _ i2 h.i2 fun x x0 => (pt x x0).2.2.2.2.2.2.2.2.2⟩
 ·rw [T, md1, ← integral_const_mul]
  exact mono _ _ (i1.const_mul _) ik fun x x0 => (pt x x0).2.2.2.1
 ·rw [T, md2, ← integral_const_mul, ← integral_const_mul]
  exact mono _ _ (i2.const_mul _) (ik.const_mul _) fun x x0 => (pt x x0).2.2.2.2.1
 ·rw [T, ← integral_const_mul]
  exact mono _ _ ik (h.i1.const_mul _) fun x x0 => (pt x x0).2.2.2.2.2.1
 ·have a : Integrable (fun x => s * x ^ (1 + β) - k0 (s * x) * x ^ β) ν := (h.i1.const_mul s).sub ik
  rw [T, ← integral_const_mul, ← integral_const_mul, ← integral_sub (h.i1.const_mul s) ik, ← integral_div]
  exact mono _ _ a ((h.i2.const_mul _).div_const _) fun x x0 => (pt x x0).2.2.2.2.2.2.1
 ·have a : Integrable (fun x => x ^ (1 + β) - x * exp (-(s * x)) * x ^ β) ν := h.i1.sub i1
  rw [md1, ← integral_const_mul, ← integral_sub h.i1 i1]
  exact mono _ _ a (h.i2.const_mul _) fun x x0 => (pt x x0).2.2.2.2.2.2.2.2.1
lemma md_deriv {ν : Measure ℝ} {β : ℝ} (h : MdD ν β) {s : ℝ} (s0 : 0 < s) :
  HasDerivAt (Tr ν β) (md1 ν β s) s ∧ HasDerivAt (md1 ν β) (-md2 ν β s) s := by
 have F := md_facts h s0
 have nn : Ioi (0:ℝ) ∈ 𝓝 s := Ioi_mem_nhds s0
 constructor
 ·refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := ν) (x₀ := s) (s := Ioi 0)
   (F := fun t x => (1 - exp (-(t * x))) * x ^ β)
   (F' := fun t x => x * exp (-(t * x)) * x ^ β) (bound := fun x => x ^ (1 + β)) nn
   (.of_forall fun t => (by fun_prop : Measurable _).aestronglyMeasurable) F.1
   (by fun_prop : Measurable _).aestronglyMeasurable ?_ h.i1 ?_).2
  ·refine h.pos.mono fun x x0 t (t0 : 0 < t) => ?_
   have q := rpow_nonneg x0.le β
   have e1 : exp (-(t * x)) ≤ 1 := exp_le_one_iff.2 (by nlinarith)
   rw [norm_of_nonneg (mul_nonneg (mul_nonneg x0.le (exp_pos _).le) q), rpow_add x0, rpow_one]
   exact mul_le_mul_of_nonneg_right (mul_le_of_le_one_right x0.le e1) q
  ·refine .of_forall fun x t _ => ?_
   exact ((((hasDerivAt_id t).mul_const x).neg.exp.const_sub 1).mul_const _).congr_deriv (by
    simp only [id, Pi.neg_apply]; ring)
 ·have := (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := ν) (x₀ := s) (s := Ioi 0)
   (F := fun t x => x * exp (-(t * x)) * x ^ β)
   (F' := fun t x => -(x ^ 2 * exp (-(t * x)) * x ^ β)) (bound := fun x => x ^ (2 + β)) nn
   (.of_forall fun t => (by fun_prop : Measurable _).aestronglyMeasurable) F.2.1
   (by fun_prop : Measurable _).aestronglyMeasurable ?_ h.i2 ?_).2
  ·rw [integral_neg] at this; exact this
  ·refine h.pos.mono fun x x0 t (t0 : 0 < t) => ?_
   have q := rpow_nonneg x0.le β
   have e1 : exp (-(t * x)) ≤ 1 := exp_le_one_iff.2 (by nlinarith)
   rw [norm_neg, norm_of_nonneg (mul_nonneg (mul_nonneg (sq_nonneg x) (exp_pos _).le) q),
    rpow_add x0, rpow_two]
   exact mul_le_mul_of_nonneg_right (mul_le_of_le_one_right (sq_nonneg x) e1) q
  ·refine .of_forall fun x t _ => ?_
   exact ((((hasDerivAt_id t).mul_const x).neg.exp.const_mul x).mul_const _).congr_deriv (by
    simp only [id, Pi.neg_apply]; ring)
lemma md_ton {ν : Measure ℝ} [SFinite ν] {p : ℝ} {w : ℝ → ℝ} (p0 : 0 < p) (p1 : p < 1)
  (pos : ∀ᵐ x ∂ν, 0 < x) (mw : Measurable w) (w0 : ∀ x, 0 < x → 0 ≤ w x)
  (iw : Integrable (fun x => w x * x ^ p) ν) :
  IntegrableOn (fun t => (∫ x, k0 (t * x) * w x ∂ν) * t ^ (-1 - p)) (Ioi 0) ∧
   ∫ t in Ioi (0:ℝ), (∫ x, k0 (t * x) * w x ∂ν) * t ^ (-1 - p) = C0 p * ∫ x, w x * x ^ p ∂ν := by
 have h := hasK_k0 p0 p1
 set F : ℝ → ℝ → ℝ := fun t x => w x * (k0 (t * x) * t ^ (-1 - p)) with hF
 have mF : Measurable (Function.uncurry F) := by
  unfold Function.uncurry
  exact (mw.comp measurable_snd).mul ((continuous_k0.measurable.comp
   (measurable_fst.mul measurable_snd)).mul (measurable_fst.pow_const _))
 have inner : ∀ x : ℝ, 0 < x → ∫ t in Ioi (0:ℝ), F t x = C0 p * (w x * x ^ p) := by
  intro x x0
  simp only [hF]
  rw [integral_const_mul, (hasK_scale h x0).2]; ring
 have J : Integrable (Function.uncurry F) ((volume.restrict (Ioi 0)).prod ν) := by
  rw [integrable_prod_iff' mF.aestronglyMeasurable]
  refine ⟨pos.mono fun x x0 => Integrable.const_mul (hasK_scale h x0).1 (w x), ?_⟩
  refine (iw.const_mul (C0 p)).congr (pos.mono fun x x0 => ?_)
  dsimp only
  rw [← inner x x0]
  refine setIntegral_congr_fun measurableSet_Ioi fun t (t0 : 0 < t) => ?_
  exact (norm_of_nonneg (mul_nonneg (w0 x x0)
   (mul_nonneg (k0_nonneg (mul_pos t0 x0).le) (rpow_nonneg t0.le _)))).symm
 have e : ∀ t : ℝ, ∫ x, F t x ∂ν = (∫ x, k0 (t * x) * w x ∂ν) * t ^ (-1 - p) := by
  intro t
  rw [← integral_mul_const]
  exact integral_congr_ae (.of_forall fun x => by simp only [hF]; ring)
 refine ⟨J.integral_prod_left.congr (.of_forall e), ?_⟩
 rw [← integral_congr_ae (.of_forall e), integral_integral_swap J,
  integral_congr_ae (g := fun x => C0 p * (w x * x ^ p)) (pos.mono inner), integral_const_mul]
lemma md_unscale {g f : ℝ → ℝ} {p s : ℝ} (s0 : 0 < s) (e : EqOn (fun u => g (s * u)) (fun u => s ^ (-p) * f u) (Ioi 0)) :
  (IntegrableOn g (Ioi 0) → IntegrableOn f (Ioi 0)) ∧
   ∫ u in Ioi (0:ℝ), g u = s * s ^ (-p) * ∫ u in Ioi (0:ℝ), f u := by
 have p0 : s ^ (-p) ≠ 0 := (rpow_pos_of_pos s0 _).ne'
 refine ⟨fun i => ?_, ?_⟩
 ·have j : IntegrableOn (fun u => g (s * u)) (Ioi 0) :=
   (integrableOn_Ioi_comp_mul_left_iff g 0 s0).2 (by rwa [mul_zero])
  exact (Integrable.const_mul (j.congr_fun e measurableSet_Ioi) (s ^ (-p))⁻¹).congr
   (.of_forall fun u => by dsimp only; rw [inv_mul_cancel_left₀ p0])
 ·have h := integral_comp_mul_left_Ioi g 0 s0
  rw [mul_zero, setIntegral_congr_fun measurableSet_Ioi e, integral_const_mul, smul_eq_mul] at h
  rw [mul_assoc, h, mul_inv_cancel_left₀ s0.ne']
lemma md_repA {ρ : Measure ℝ} [SFinite ρ] {β d s : ℝ} (D : MdD ρ β) (d0 : 0 < d) (d1 : d < 1) (s0 : 0 < s)
  (iA : Integrable (fun x => k0 (s * x) * x ^ (β + d)) ρ) :
  IntegrableOn (fun t => (Tr ρ β s + Tr ρ β t - Tr ρ β (s + t)) * t ^ (-1 - d)) (Ioi 0) ∧
   ∫ t in Ioi (0:ℝ), (Tr ρ β s + Tr ρ β t - Tr ρ β (s + t)) * t ^ (-1 - d) = C0 d * Tr ρ (β + d) s := by
 have eA : ∀ y : ℝ, 0 < y → k0 (s * y) * y ^ β * y ^ d = k0 (s * y) * y ^ (β + d) := fun y y0 => by
  rw [mul_assoc, ← rpow_add y0]
 have t := md_ton (w := fun y => k0 (s * y) * y ^ β) d0 d1 D.pos
  ((continuous_k0.measurable.comp (measurable_const_mul s)).mul (by fun_prop))
  (fun y y0 => mul_nonneg (k0_nonneg (mul_pos s0 y0).le) (rpow_nonneg y0.le _))
  (iA.congr (D.pos.mono fun y y0 => (eA y y0).symm))
 have e : EqOn (fun t => (∫ x, k0 (t * x) * (k0 (s * x) * x ^ β) ∂ρ) * t ^ (-1 - d))
   (fun t => (Tr ρ β s + Tr ρ β t - Tr ρ β (s + t)) * t ^ (-1 - d)) (Ioi 0) := by
  intro t (t0 : 0 < t)
  have a := (md_facts D s0).1
  have b := (md_facts D t0).1
  have c := (md_facts D (add_pos s0 t0)).1
  have ab : Integrable (fun x => k0 (s * x) * x ^ β + k0 (t * x) * x ^ β) ρ := a.add b
  dsimp only
  rw [show Tr ρ β s + Tr ρ β t - Tr ρ β (s + t)
    = ∫ x, k0 (s * x) * x ^ β + k0 (t * x) * x ^ β - k0 ((s + t) * x) * x ^ β ∂ρ by
   rw [integral_sub ab c, integral_add a b]; rfl]
  congr 1
  refine integral_congr_ae (.of_forall fun y => ?_)
  have : exp (-((s + t) * y)) = exp (-(s * y)) * exp (-(t * y)) := by
   rw [← exp_add]; congr 1; ring
  simp only [k0, this]; ring
 refine ⟨t.1.congr_fun e measurableSet_Ioi, ?_⟩
 rw [← setIntegral_congr_fun measurableSet_Ioi e, t.2]
 exact congrArg (C0 d * ·) (integral_congr_ae (D.pos.mono eA))
lemma md_repE {ρ : Measure ℝ} [SFinite ρ] {β b s : ℝ} (D : MdD ρ β) (b0 : 0 < b) (b1 : b < 1) (hb : β = -b)
  (s0 : 0 < s) (i : Integrable (fun x => x) ρ) :
  IntegrableOn (fun t => (Tr ρ β s - s * md1 ρ β s + Tr ρ β t - Tr ρ β (s + t) + s * md1 ρ β (s + t))
    * t ^ (-1 - b)) (Ioi 0) ∧
   ∫ t in Ioi (0:ℝ), (Tr ρ β s - s * md1 ρ β s + Tr ρ β t - Tr ρ β (s + t) + s * md1 ρ β (s + t))
    * t ^ (-1 - b) = C0 b * Ef ρ s := by
 set w : ℝ → ℝ := fun y => (1 - (1 + s * y) * exp (-(s * y))) * y ^ β with hw
 have q : ∀ y : ℝ, 0 < y → 0 ≤ 1 - (1 + s * y) * exp (-(s * y)) ∧
   1 - (1 + s * y) * exp (-(s * y)) ≤ s * y := by
  intro y y0
  have h := md_elem (mul_pos s0 y0).le
  have e0 := mul_nonneg (mul_pos s0 y0).le (exp_pos (-(s * y))).le
  unfold k0 at h
  exact ⟨by linear_combination h.1, by linear_combination h.2.2.1 + e0⟩
 have eA : ∀ y : ℝ, 0 < y → w y * y ^ b = 1 - (1 + s * y) * exp (-(s * y)) := by
  intro y y0
  simp only [hw]
  rw [mul_assoc, ← rpow_add y0, hb, neg_add_cancel, rpow_zero, mul_one]
 have iE : Integrable (fun y => 1 - (1 + s * y) * exp (-(s * y))) ρ :=
  (i.const_mul s).mono' (by fun_prop) (D.pos.mono fun y y0 => by
   rw [norm_of_nonneg (q y y0).1]; exact (q y y0).2)
 have t := md_ton (w := w) b0 b1 D.pos (by simp only [hw]; fun_prop)
  (fun y y0 => mul_nonneg (q y y0).1 (rpow_nonneg y0.le _))
  (iE.congr (D.pos.mono fun y y0 => (eA y y0).symm))
 have e : EqOn (fun t => (∫ x, k0 (t * x) * w x ∂ρ) * t ^ (-1 - b))
   (fun t => (Tr ρ β s - s * md1 ρ β s + Tr ρ β t - Tr ρ β (s + t) + s * md1 ρ β (s + t)) * t ^ (-1 - b))
   (Ioi 0) := by
  intro t (t0 : 0 < t)
  have a := md_facts D s0
  have c := md_facts D t0
  have z := md_facts D (add_pos s0 t0)
  have i1 : Integrable (fun x => k0 (s * x) * x ^ β - s * (x * exp (-(s * x)) * x ^ β)) ρ :=
   a.1.sub (a.2.1.const_mul s)
  have i2 : Integrable (fun x => k0 (s * x) * x ^ β - s * (x * exp (-(s * x)) * x ^ β)
   + k0 (t * x) * x ^ β) ρ := i1.add c.1
  have i3 : Integrable (fun x => k0 (s * x) * x ^ β - s * (x * exp (-(s * x)) * x ^ β)
   + k0 (t * x) * x ^ β - k0 ((s + t) * x) * x ^ β) ρ := i2.sub z.1
  dsimp only
  rw [show Tr ρ β s - s * md1 ρ β s + Tr ρ β t - Tr ρ β (s + t) + s * md1 ρ β (s + t)
    = ∫ x, k0 (s * x) * x ^ β - s * (x * exp (-(s * x)) * x ^ β) + k0 (t * x) * x ^ β
     - k0 ((s + t) * x) * x ^ β + s * (x * exp (-((s + t) * x)) * x ^ β) ∂ρ by
   rw [integral_add i3 (z.2.1.const_mul s), integral_sub i2 z.1, integral_add i1 c.1,
    integral_sub a.1 (a.2.1.const_mul s), integral_const_mul, integral_const_mul]; rfl]
  congr 1
  refine integral_congr_ae (.of_forall fun y => ?_)
  have : exp (-((s + t) * y)) = exp (-(s * y)) * exp (-(t * y)) := by
   rw [← exp_add]; congr 1; ring
  simp only [k0, this, hw]; ring
 refine ⟨t.1.congr_fun e measurableSet_Ioi, ?_⟩
 rw [← setIntegral_congr_fun measurableSet_Ioi e, t.2]
 exact congrArg (C0 b * ·) (integral_congr_ae (D.pos.mono eA))
lemma md_mixT {ρ : Measure ℝ} [SFinite ρ] {β t : ℝ} (D : MdD ρ β) (t0 : 0 < t) :
  Integrable (fun z : ℝ × ℝ => z.1 ^ β * exp (-z.2) * z.2 * mdm 1 (z.1 / z.2 * t))
   (ρ.prod (volume.restrict (Ioi 0))) ∧
  Tr ρ β t = ∫ z : ℝ × ℝ, z.1 ^ β * exp (-z.2) * z.2 * mdm 1 (z.1 / z.2 * t)
   ∂(ρ.prod (volume.restrict (Ioi 0))) := by
 have pos : ∀ᵐ z ∂(ρ.prod (volume.restrict (Ioi (0:ℝ)))), 0 < z.1 ∧ 0 < z.2 :=
  (Measure.quasiMeasurePreserving_fst.ae D.pos).and
   (Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem measurableSet_Ioi))
 have e : (fun z : ℝ × ℝ => z.1 ^ β * exp (-z.2) * z.2 * mdm 1 (z.1 / z.2 * t))
   =ᵐ[ρ.prod (volume.restrict (Ioi (0:ℝ)))] fun z => z.1 ^ β * (exp (-z.2) * min (t * z.1) z.2) := by
  refine pos.mono fun z h => ?_
  have : z.2 * min (z.1 / z.2 * t) 1 = min (t * z.1) z.2 := by
   rw [mul_min_of_nonneg _ _ h.2.le, mul_one]; congr 1; have := h.2.ne'; field_simp
  simp only [mdm, ← this]; ring
 have i : Integrable (fun z : ℝ × ℝ => z.1 ^ β * (exp (-z.2) * min (t * z.1) z.2))
   (ρ.prod (volume.restrict (Ioi 0))) := by
  have e0 : IntegrableOn (fun τ : ℝ => exp (-τ)) (Ioi 0) := by
   simpa using exp_neg_integrableOn_Ioi 0 one_pos
  refine ((D.i1.const_mul t).mul_prod e0).mono' (by fun_prop) (pos.mono fun z h => ?_)
  have q := rpow_nonneg h.1.le β
  have e1 := (exp_pos (-z.2)).le
  rw [norm_of_nonneg (mul_nonneg q (mul_nonneg e1 (le_min (mul_pos t0 h.1).le h.2.le))),
   rpow_add h.1, rpow_one]
  have := mul_le_mul_of_nonneg_left (min_le_left (t * z.1) z.2) (mul_nonneg q e1)
  linear_combination this
 refine ⟨i.congr e.symm, ?_⟩
 rw [integral_congr_ae e, integral_prod _ i]
 refine integral_congr_ae (D.pos.mono fun x x0 => ?_)
 dsimp only
 rw [integral_const_mul, md_mix (mul_pos t0 x0).le, mul_comm]; rfl
set_option maxHeartbeats 400000 in
theorem P_matched {α β : ℝ} (hb : -1 < β) (h0 : β ≤ 0) (hab : β ≤ α) (h1 : α - β ≤ 1 / 2)
  {μ ν : Measure ℝ} (P : WP α β μ) (Q : WP α β ν) (h : Mom μ (1 + β) = Mom ν (1 + β)) : μ = ν := by
 have ha : α < 1 := by
  rcases h0.lt_or_eq with c | c <;> linarith
 set d := α - β with hd
 have d0 : 0 ≤ d := by linarith
 have mom : ∀ ρ, WP α β ρ → ∀ p, α ≤ p → p ≤ 2 → Integrable (fun x => x ^ p) ρ := by
  intro ρ R p a c
  rcases h0.lt_or_eq with e | e
  ·exact moments_neg hb e hab ha R c
  ·subst e; exact moments_zero hab ha R a c
 have data : ∀ ρ, WP α β ρ → MdD ρ β := by
  intro ρ R
  exact ⟨mom_ae_pos R, mom ρ R _ (by linarith) (by linarith), mom ρ R _ (by linarith) (by linarith)⟩
 have Dμ := data μ P
 have Dν := data ν Q
 have := P.sfin
 have := Q.sfin
 set F : ℝ → ℝ := fun s => Tr μ β s - Tr ν β s with hF
 set F1 : ℝ → ℝ := fun s => md1 μ β s - md1 ν β s with hF1
 set F2 : ℝ → ℝ := fun s => md2 μ β s - md2 ν β s with hF2
 set V : ℝ → ℝ := fun x => F (exp x) / exp x with hV
 set V1 : ℝ → ℝ := fun x => F1 (exp x) - V x with hV1
 set V2 : ℝ → ℝ := fun x => -F2 (exp x) * exp x - V1 x with hV2
 have eF : ∀ x, F (exp x) = exp x * V x := fun x => by
  simp only [hV]; rw [mul_div_cancel₀ _ (exp_ne_zero x)]
 have dV : ∀ x, HasDerivAt V (V1 x) x := by
  intro x
  have a := ((md_deriv Dμ (exp_pos x)).1.sub (md_deriv Dν (exp_pos x)).1).comp x
   (hasDerivAt_exp x)
  refine (a.div (hasDerivAt_exp x) (exp_ne_zero x)).congr_deriv ?_
  simp only [hV1, hV, hF1, hF, Function.comp_apply, Pi.sub_apply]
  field_simp
 have dV1 : ∀ x, HasDerivAt V1 (V2 x) x := by
  intro x
  have a := ((md_deriv Dμ (exp_pos x)).2.sub (md_deriv Dν (exp_pos x)).2).comp x
   (hasDerivAt_exp x)
  refine (a.sub (dV x)).congr_deriv ?_
  simp only [hV2, hF2]; ring
 have cV : Continuous V := continuous_iff_continuousAt.2 fun x => (dV x).continuousAt
 have cV1 : Continuous V1 := continuous_iff_continuousAt.2 fun x => (dV1 x).continuousAt
 have mT : ∀ (ρ : Measure ℝ) [SFinite ρ] (p : ℝ), Measurable (Tr ρ p) := fun ρ _ p =>
  (StronglyMeasurable.integral_prod_right' (ν := ρ)
   (f := fun z : ℝ × ℝ => (1 - exp (-(z.1 * z.2))) * z.2 ^ p)
   (by fun_prop : Measurable _).stronglyMeasurable).measurable
 have AB : ∀ ρ, WP α β ρ → ∀ s, 0 < s → Ef ρ s = Tr ρ α s * Tr ρ β s := by
  intro ρ R s s0
  have i1 := mom ρ R 1 ha.le (by norm_num)
  have i2 := mom ρ R 2 (by linarith) le_rfl
  refine transform_eq R (by simpa only [rpow_one] using i1) (by simpa only [rpow_two] using i2)
   (mom ρ R _ (by linarith) (by linarith)) (data ρ R).i1 s0
 have Ak : ∀ ρ, WP α β ρ → ∀ s, 0 < s → Integrable (fun x => k0 (s * x) * x ^ α) ρ ∧
   0 < Tr ρ α s ∧ Tr ρ α s ≤ ∫ x, x ^ α ∂ρ := by
  intro ρ R s s0
  have D := data ρ R
  have iA := mom ρ R α le_rfl (by linarith)
  have le : ∀ x : ℝ, 0 < x → 0 ≤ k0 (s * x) * x ^ α ∧ k0 (s * x) * x ^ α ≤ x ^ α := fun x x0 =>
   ⟨mul_nonneg (k0_nonneg (mul_pos s0 x0).le) (rpow_nonneg x0.le _),
    mul_le_of_le_one_left (rpow_nonneg x0.le _) (k0_le_one _)⟩
  have ik : Integrable (fun x => k0 (s * x) * x ^ α) ρ := by
   refine iA.mono' ((continuous_k0.measurable.comp (measurable_const_mul s)).mul
    (by fun_prop : Measurable fun x : ℝ => x ^ α)).aestronglyMeasurable (D.pos.mono fun x x0 => ?_)
   rw [norm_of_nonneg (le x x0).1]; exact (le x x0).2
  have nn : 0 ≤ᵐ[ρ] fun x => k0 (s * x) * x ^ α := D.pos.mono fun x x0 => (le x x0).1
  refine ⟨ik, ?_, integral_mono_ae ik iA (D.pos.mono fun x x0 => (le x x0).2)⟩
  refine lt_of_le_of_ne (integral_nonneg_of_ae nn) fun c => R.mass_ne_zero ?_
  have z := (integral_eq_zero_iff_of_nonneg_ae nn ik).1 c.symm
  have f : ∀ᵐ x ∂ρ, False := by
   filter_upwards [z, D.pos] with x a x0
   exact (mul_pos (k0_pos (mul_pos s0 x0)) (rpow_pos_of_pos x0 α)).ne' a
  rw [Filter.eventually_false_iff_eq_bot, ae_eq_bot] at f
  rw [f, lintegral_zero_measure]
 set σ := μ + ν with hσ
 have Dσ : MdD σ β := ⟨ae_add_measure_iff.2 ⟨Dμ.pos, Dν.pos⟩, Dμ.i1.add_measure Dν.i1, Dμ.i2.add_measure Dν.i2⟩
 have TS : ∀ s, 0 < s → Tr σ β s = Tr μ β s + Tr ν β s := fun s s0 =>
  integral_add_measure (md_facts Dμ s0).1 (md_facts Dν s0).1
 have large : ∃ Cm m : ℝ, 0 ≤ m ∧ m ≤ 1 / 2 ∧ m ≤ 2 * d ∧ (β < 0 → m = 0) ∧ 0 ≤ Cm ∧
   ∀ s, 0 < s → Tr σ β s ≤ Cm * s ^ m := by
  obtain ⟨m, m0, m1, m2, mz, mi⟩ : ∃ m : ℝ, 0 ≤ m ∧ m ≤ 1 / 2 ∧ m ≤ 2 * d ∧ (β < 0 → m = 0) ∧
    ∀ ρ, WP α β ρ → Integrable (fun x => x ^ (β + m)) ρ := by
   rcases h0.lt_or_eq with e | e
   ·exact ⟨0, le_rfl, by norm_num, by linarith, fun _ => rfl,
     fun ρ R => by rw [add_zero]; exact moments_neg hb e hab ha R (by linarith)⟩
   ·exact ⟨α, by linarith, by linarith, by linarith, fun c => absurd e c.ne,
     fun ρ R => by rw [e, zero_add]; exact mom ρ R α le_rfl (by linarith)⟩
  have i : Integrable (fun x => x ^ (β + m)) σ := (mi μ P).add_measure (mi ν Q)
  refine ⟨∫ x, x ^ (β + m) ∂σ, m, m0, m1, m2, mz,
   integral_nonneg_of_ae (Dσ.pos.mono fun x x0 => rpow_nonneg x0.le _), fun s s0 => ?_⟩
  have a := (md_facts Dσ s0).1
  rw [show Tr σ β s = ∫ x, k0 (s * x) * x ^ β ∂σ from rfl, mul_comm, ← integral_const_mul]
  refine integral_mono_ae a (i.const_mul _) (Dσ.pos.mono fun x x0 => ?_)
  have k : k0 (s * x) ≤ (s * x) ^ m := by
   rcases le_total (s * x) 1 with c | c
   ·have := rpow_le_rpow_of_exponent_ge (mul_pos s0 x0) c (show m ≤ 1 by linarith)
    rw [rpow_one] at this
    exact (k0_le_self _).trans this
   ·exact (k0_le_one _).trans (one_le_rpow c m0)
  refine (mul_le_mul_of_nonneg_right k (rpow_nonneg x0.le _)).trans_eq ?_
  dsimp only
  rw [mul_rpow s0.le x0.le, rpow_add x0]; ring
 obtain ⟨Cm, m, m0, m1, m2, mz, Cm0, Gle⟩ := large
 set M1 := ∫ x, x ^ (1 + β) ∂μ with hM1
 have eM : ∫ x, x ^ (1 + β) ∂ν = M1 := h.symm
 set K := (∫ x, x ^ (2 + β) ∂μ) + ∫ x, x ^ (2 + β) ∂ν with hK
 have n2 : ∀ ρ, WP α β ρ → 0 ≤ ∫ x, x ^ (2 + β) ∂ρ := fun ρ R =>
  integral_nonneg_of_ae ((data ρ R).pos.mono fun x x0 => rpow_nonneg x0.le _)
 have K0 : 0 ≤ K := add_nonneg (n2 μ P) (n2 ν Q)
 set C := 4 * K + 4 * Cm with hC
 have C0' : 0 ≤ C := by positivity
 set R : ℝ → ℝ := fun x => C * exp (min x ((m - 1) * x)) with hR
 have bV : ∀ x, |V x| ≤ R x ∧ |V1 x| ≤ R x ∧ |V2 x| ≤ R x := by
  intro x
  set s := exp x with hs
  have s0 : 0 < s := exp_pos x
  obtain ⟨_, _, _, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10⟩ := md_facts Dμ s0
  obtain ⟨_, _, _, c1, c2, c3, c4, c5, c6, c7, c8, c9, c10⟩ := md_facts Dν s0
  rw [eM] at c6 c7 c8 c9
  rw [← hM1] at a6 a7 a8 a9
  have sa := mul_nonneg (sq_nonneg s) (n2 μ P)
  have sc := mul_nonneg (sq_nonneg s) (n2 ν Q)
  have pa := mul_nonneg s0.le (n2 μ P)
  have pc := mul_nonneg s0.le (n2 ν Q)
  have v : V x = F s / s := rfl
  have gen : ∀ y, |F s| ≤ s * y → |F1 s| ≤ y → |F2 s| * s ≤ 2 * y →
    |V x| ≤ 4 * y ∧ |V1 x| ≤ 4 * y ∧ |V2 x| ≤ 4 * y := by
   intro y y0 y1 y2
   have b0 : |V x| ≤ y := by
    rw [v, abs_div, abs_of_pos s0, div_le_iff₀ s0, mul_comm]; exact y0
   have t1 : |V1 x| ≤ |F1 s| + |V x| := abs_sub _ _
   have t2 : |V2 x| ≤ |F2 s| * s + |V1 x| := by
    refine (abs_sub _ _).trans_eq ?_
    rw [abs_mul, abs_neg, ← hs, abs_of_pos s0]
   have := abs_nonneg (V x)
   exact ⟨by linarith, by linarith, by linarith⟩
  have z0 : |F s| ≤ s ^ 2 * K := by
   rw [abs_le]; simp only [hF, hK, mul_add]; constructor <;> linarith
  have z1 : |F1 s| ≤ s * K := by
   rw [abs_le]; simp only [hF1, hK, mul_add]; constructor <;> linarith
  have z2 : |F2 s| ≤ K := by
   rw [abs_le]; simp only [hF2, hK]; constructor <;> linarith
  have A : |V x| ≤ C * s ∧ |V1 x| ≤ C * s ∧ |V2 x| ≤ C * s := by
   have sK := mul_nonneg s0.le K0
   obtain ⟨y0, y1, y2⟩ := gen (s * K) (z0.trans_eq (by ring)) z1
    (by have := mul_le_mul_of_nonneg_right z2 s0.le; linarith)
   have : 4 * (s * K) ≤ C * s := by
    have := mul_nonneg s0.le Cm0
    rw [hC]; linear_combination 4 * this
   exact ⟨y0.trans this, y1.trans this, y2.trans this⟩
  have B : |V x| ≤ C * exp ((m - 1) * x) ∧ |V1 x| ≤ C * exp ((m - 1) * x) ∧
    |V2 x| ≤ C * exp ((m - 1) * x) := by
   set W := Tr σ β s / s with hW
   have sW : s * W = Tr μ β s + Tr ν β s := (mul_div_cancel₀ _ s0.ne').trans (TS s s0)
   have y0 : |F s| ≤ s * W := by
    rw [sW, abs_le]; simp only [hF]; constructor <;> linarith
   have y1 : |F1 s| ≤ W := by
    rw [hW, le_div_iff₀ s0, TS s s0]
    have : |F1 s| ≤ md1 μ β s + md1 ν β s := by
     rw [abs_le]; simp only [hF1]; constructor <;> linarith
    have := mul_le_mul_of_nonneg_right this s0.le
    linear_combination this + a4 + c4
   have y2 : |F2 s| * s ≤ 2 * W := by
    rw [hW, ← mul_div_assoc, le_div_iff₀ s0, TS s s0]
    have : |F2 s| ≤ md2 μ β s + md2 ν β s := by
     rw [abs_le]; simp only [hF2]; constructor <;> linarith
    have := mul_le_mul_of_nonneg_right this (sq_nonneg s)
    linear_combination this + a5 + c5
   have Wl : W ≤ Cm * exp ((m - 1) * x) := by
    have e : exp ((m - 1) * x) = s ^ m / s := by
     rw [hs, ← exp_mul, ← exp_sub]; congr 1; ring
    rw [hW, e, ← mul_div_assoc]
    exact div_le_div_of_nonneg_right (Gle s s0) s0.le
   have : 4 * W ≤ C * exp ((m - 1) * x) := by
    have := mul_nonneg K0 (exp_pos ((m - 1) * x)).le
    rw [hC]; linear_combination 4 * Wl + 4 * this
   obtain ⟨b0, b1, b2⟩ := gen W y0 y1 y2
   exact ⟨b0.trans this, b1.trans this, b2.trans this⟩
  simp only [hR, exp_monotone.map_min, mul_min_of_nonneg _ _ C0']
  exact ⟨le_min A.1 B.1, le_min A.2.1 B.2.1, le_min A.2.2 B.2.2⟩
 have half : ∀ x, R x ≤ C * exp (-(|x| / 2)) := fun x => by
  refine mul_le_mul_of_nonneg_left (exp_le_exp.2 ?_) C0'
  rcases le_total x 0 with e | e
  ·exact (min_le_left _ _).trans (by rw [abs_of_nonpos e]; linarith)
  ·exact (min_le_right _ _).trans (by rw [abs_of_nonneg e]; nlinarith)
 have B0 : ∀ x, |V x| ≤ C * exp (-(|x| / 2)) := fun x => (bV x).1.trans (half x)
 have B1 : ∀ x, |V1 x| ≤ C * exp (-(|x| / 2)) := fun x => (bV x).2.1.trans (half x)
 have le1 : ∀ x : ℝ, C * exp (-(|x| / 2)) ≤ C := fun x =>
  mul_le_of_le_one_right C0' (exp_le_one_iff.2 (by linarith [abs_nonneg x]))
 have iV : Integrable V := by
  have i : Integrable (fun x : ℝ => exp (-(|x| / 2))) := by
   refine (md_exp.comp_mul_right' (R := 1/2) (by norm_num)).congr (.of_forall fun x => ?_)
   dsimp only
   rw [abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 1/2)]; congr 1; ring
  exact (i.const_mul C).mono' cV.aestronglyMeasurable (.of_forall B0)
 set A : ℝ → ℝ := fun x => Tr σ α (exp x) with hA
 set G : ℝ → ℝ := fun x => exp (-(d * x)) * (A x / 2) * V x ^ 2 with hG
 set E : ℝ → ℝ := fun x => exp (-((1 + d) * x)) * (Ef μ (exp x) - Ef ν (exp x)) * V x with hE
 have AS : ∀ x, A x = Tr μ α (exp x) + Tr ν α (exp x) := fun x =>
  integral_add_measure (Ak μ P _ (exp_pos x)).1 (Ak ν Q _ (exp_pos x)).1
 have A0 : ∀ x, 0 < A x := fun x => by
  rw [AS]; exact add_pos (Ak μ P _ (exp_pos x)).2.1 (Ak ν Q _ (exp_pos x)).2.1
 set MA := (∫ x, x ^ α ∂μ) + ∫ x, x ^ α ∂ν with hMA
 have Ale : ∀ x, A x ≤ MA := fun x => by
  rw [AS]; exact add_le_add (Ak μ P _ (exp_pos x)).2.2 (Ak ν Q _ (exp_pos x)).2.2
 have mA : Measurable A := (mT σ α).comp measurable_exp
 have G0 : ∀ x, 0 ≤ G x := fun x =>
  mul_nonneg (mul_nonneg (exp_pos _).le (div_nonneg (A0 x).le zero_le_two)) (sq_nonneg _)
 have iG0 : Integrable (fun x => exp (-(d * x)) * V x ^ 2) := by
  have mc : Continuous (fun x => exp (-(d * x)) * V x ^ 2) := by fun_prop
  refine (md_exp.const_mul (C ^ 2)).mono' mc.aestronglyMeasurable (.of_forall fun x => ?_)
  rw [norm_of_nonneg (mul_nonneg (exp_pos _).le (sq_nonneg _))]
  have sq : V x ^ 2 ≤ C ^ 2 * exp (min x ((m - 1) * x) + min x ((m - 1) * x)) := by
   rw [exp_add, ← sq_abs]
   exact (pow_le_pow_left₀ (abs_nonneg _) (bV x).1 2).trans_eq (by simp only [hR]; ring)
  refine (mul_le_mul_of_nonneg_left sq (exp_pos _).le).trans ?_
  rw [mul_left_comm, ← exp_add]
  refine mul_le_mul_of_nonneg_left (exp_le_exp.2 ?_) (sq_nonneg _)
  rcases le_total x 0 with e | e
  ·have := min_le_left x ((m - 1) * x)
   rw [abs_of_nonpos e]; nlinarith
  ·have := min_le_right x ((m - 1) * x)
   rw [abs_of_nonneg e]; nlinarith
 have iG : Integrable G := by
  refine (iG0.const_mul (MA / 2)).mono' ?_ (.of_forall fun x => ?_)
  ·have := cV.measurable
   exact (by simp only [hG]; fun_prop : Measurable G).aestronglyMeasurable
  ·rw [norm_of_nonneg (G0 x)]
   have := mul_le_mul_of_nonneg_right (Ale x) (mul_nonneg (exp_pos (-(d * x))).le (sq_nonneg (V x)))
   simp only [hG]; linear_combination this / 2
 set B : ℝ → ℝ := fun x => Tr σ β (exp x) with hB
 have Esplit : ∀ x, E x = G x + exp (-((1 + d) * x)) * V x * (B x / 2) *
   (Tr μ α (exp x) - Tr ν α (exp x)) := by
  intro x
  have e : exp (-((1 + d) * x)) * exp x = exp (-(d * x)) := by
   rw [← exp_add]; congr 1; ring
  have f := eF x
  simp only [hF] at f
  have BS : B x = Tr μ β (exp x) + Tr ν β (exp x) := TS _ (exp_pos x)
  simp only [hE, hG]
  rw [AB μ P _ (exp_pos x), AB ν Q _ (exp_pos x), AS, BS]
  linear_combination (exp (-((1 + d) * x)) * V x * (Tr μ α (exp x) + Tr ν α (exp x)) / 2) * f
   + (V x ^ 2 * (Tr μ α (exp x) + Tr ν α (exp x)) / 2) * e
 have right : Integrable E ∧ (1/20) * ∫ x, G x ≤ ∫ x, E x := by
  rcases d0.eq_or_lt with dz | dp
  ·have ab : α = β := by rw [hd] at dz; linarith
   have e : E = fun x => 2 * G x := by
    funext x
    have f := eF x
    simp only [hF] at f
    rw [Esplit]
    have e1 : exp (-((1 + d) * x)) * exp x = 1 := by
     rw [← exp_add, ← dz, add_zero, one_mul, neg_add_cancel, exp_zero]
    have e2 : exp (-(d * x)) = 1 := by rw [← dz]; simp
    have e3 : B x = A x := by simp only [hB, hA, ab]
    rw [e3, ab, f]
    simp only [hG, e2]
    linear_combination (V x ^ 2 * A x / 2) * e1
   rw [e]
   refine ⟨iG.const_mul 2, ?_⟩
   rw [integral_const_mul]
   have := integral_nonneg (μ := volume) (f := G) G0
   linarith
  ·have d1 : d < 1 := by linarith
   have c0 := C0_pos dp d1
   set N : ℝ → ℝ := fun x => exp (-(2 * d * x)) * B x with hN
   have dB : ∀ x, HasDerivAt B (exp x * md1 σ β (exp x)) x := fun x =>
    ((md_deriv Dσ (exp_pos x)).1.comp x (hasDerivAt_exp x)).congr_deriv (mul_comm _ _)
   have dN : ∀ x, HasDerivAt N (-(2 * d) * N x + exp (-(2 * d * x)) *
     (exp x * md1 σ β (exp x))) x := fun x =>
    ((((hasDerivAt_id x).const_mul (2 * d)).neg.exp).mul (dB x)).congr_deriv (by
     simp only [id, hN, Pi.neg_apply]; ring)
   set MS := ∫ x, x ^ (1 + β) ∂σ with hMS
   have Bf : ∀ x, 0 ≤ B x ∧ B x ≤ MS * exp x ∧ B x ≤ Cm * exp (m * x) ∧
     0 ≤ exp x * md1 σ β (exp x) ∧ exp x * md1 σ β (exp x) ≤ B x := by
    intro x
    obtain ⟨_, _, _, a1, a2, _, a4, _, a6, _⟩ := md_facts Dσ (exp_pos x)
    have g := Gle _ (exp_pos x)
    rw [← exp_mul, mul_comm x] at g
    exact ⟨a1, a6.trans_eq (mul_comm _ _), g, mul_nonneg (exp_pos _).le a2, a4⟩
   have N0 : ∀ x, 0 ≤ N x := fun x => mul_nonneg (exp_pos _).le (Bf x).1
   have M10 : 0 ≤ MS := integral_nonneg_of_ae (Dσ.pos.mono fun x x0 => rpow_nonneg x0.le _)
   set M0 := MS + Cm with hM0
   have Nle : ∀ x, N x ≤ M0 := by
    intro x
    have key : ∀ c r : ℝ, 0 ≤ c → B x ≤ c * exp (r * x) → (r - 2 * d) * x ≤ 0 → N x ≤ c := by
     intro c r c0 b le
     refine (mul_le_mul_of_nonneg_left b (exp_pos _).le).trans ?_
     rw [mul_left_comm, ← exp_add]
     exact mul_le_of_le_one_right c0 (exp_le_one_iff.2 (by linarith))
    rcases le_total x 0 with e | e
    ·have := key MS 1 M10 (by rw [one_mul]; exact (Bf x).2.1)
      (mul_nonpos_of_nonneg_of_nonpos (by linarith) e)
     linarith
    ·have := key Cm m Cm0 (Bf x).2.2.1 (mul_nonpos_of_nonpos_of_nonneg (by linarith) e)
     linarith
   have M00 : 0 ≤ M0 := add_nonneg M10 Cm0
   have N' : ∀ x, |-(2 * d) * N x + exp (-(2 * d * x)) *
     (exp x * md1 σ β (exp x))| ≤ M0 := by
    intro x
    have z := mul_le_mul_of_nonneg_left (Bf x).2.2.2.2 (exp_pos (-(2 * d * x))).le
    have z0 := mul_nonneg (exp_pos (-(2 * d * x))).le (Bf x).2.2.2.1
    have e : N x = exp (-(2 * d * x)) * B x := rfl
    have dn := mul_le_mul_of_nonneg_right (show 2 * d ≤ 1 by linarith) (N0 x)
    have := mul_nonneg d0 (N0 x)
    have := Nle x
    rw [abs_le]; constructor <;> linarith
   have lN : ∀ x h, |N (x + h) - N x| ≤ 2 * M0 * min |h| 1 :=
    md_lipmin dN N' (fun y => (abs_of_nonneg (N0 y)).trans_le (Nle y))
   have lV : ∀ x h, |V (x + h) - V x| ≤ 2 * C * min |h| 1 :=
    md_lipmin dV (fun y => (B1 y).trans (le1 y)) (fun y => (B0 y).trans (le1 y))
   have anti : Antitone (fun x => B x * exp (-x)) := by
    refine antitone_of_hasDerivAt_nonpos (fun x => (dB x).mul (hasDerivAt_neg x).exp) fun x => ?_
    have := mul_le_mul_of_nonneg_right (Bf x).2.2.2.2 (exp_pos (-x)).le
    simp only [Pi.zero_apply]
    linarith
   have gN : ∀ x w, 0 < w → N (x + w) ≤ exp ((1 - 2 * d) * w) * N x := by
    intro x w w0
    have b : B (x + w) ≤ exp w * B x := by
     have := mul_le_mul_of_nonneg_right (anti (by linarith : x ≤ x + w)) (exp_pos (x + w)).le
     rw [mul_assoc, mul_assoc, ← exp_add, ← exp_add, neg_add_cancel, exp_zero, mul_one,
      show -x + (x + w) = w by ring] at this
     rwa [mul_comm (exp w)]
    refine (mul_le_mul_of_nonneg_left b (exp_pos _).le).trans_eq ?_
    simp only [hN]
    rw [← mul_assoc, ← mul_assoc, ← exp_add, ← exp_add]; congr 2; ring
   have cN : Continuous N := continuous_iff_continuousAt.2 fun x => (dN x).continuousAt
   obtain ⟨iX, iY, sym⟩ := md_sym (C := 2 * C) (M := 2 * M0) dp h1 iV cV
    (fun x => ((B0 x).trans (le1 x)).trans (by linarith)) lV cN N0
    (fun x => by rw [abs_of_nonneg (N0 x)]; linarith [Nle x]) lN gN
   set T : ℝ → ℝ := fun x => ∫ w in Ioi (0:ℝ), (mdP d w * (V (x + -w) - V x) - mdQ d w * (V (x + w) - V x)) with hT
   set Z : ℝ → ℝ := fun x => ∫ w in Ioi (0:ℝ), (mdP d w * (N (x + w) - N x) - mdQ d w * (N (x + -w) - N x)) with hZ
   have Adiff : ∀ x, Tr μ α (exp x) - Tr ν α (exp x)
     = (C0 d)⁻¹ * (exp ((1 - d) * x) * T x) := by
    intro x
    set s := exp x with hs
    have s0 : 0 < s := exp_pos x
    have rep : ∀ ρ, WP α β ρ →
      IntegrableOn (fun t => (Tr ρ β s + Tr ρ β t - Tr ρ β (s + t)) * t ^ (-1 - d)) (Ioi 0) ∧
      ∫ t in Ioi (0:ℝ), (Tr ρ β s + Tr ρ β t - Tr ρ β (s + t)) * t ^ (-1 - d) = C0 d * Tr ρ α s := by
     intro ρ R
     have := R.sfin
     rw [show α = β + d by rw [hd]; ring]
     refine md_repA (data ρ R) dp d1 s0 ?_
     rw [show β + d = α by rw [hd]; ring]; exact (Ak ρ R s s0).1
    obtain ⟨i1, e1⟩ := rep μ P
    obtain ⟨i2, e2⟩ := rep ν Q
    set g : ℝ → ℝ := fun t => (F s + F t - F (s + t)) * t ^ (-1 - d) with hg
    have eg : (fun t => (Tr μ β s + Tr μ β t - Tr μ β (s + t)) * t ^ (-1 - d)
      - (Tr ν β s + Tr ν β t - Tr ν β (s + t)) * t ^ (-1 - d)) = g := by
     funext t; simp only [hg, hF]; ring
    have ig : IntegrableOn g (Ioi 0) := eg ▸ Integrable.sub i1 i2
    have vg : ∫ t in Ioi (0:ℝ), g t = C0 d * (Tr μ α s - Tr ν α s) := by
     rw [← eg, integral_sub i1 i2, e1, e2, mul_sub]
    set f : ℝ → ℝ := fun u => (u * (V (x + log u) - V x)
     - (1 + u) * (V (x + log (1 + u)) - V x)) * u ^ (-1 - d) with hf
    have gf : EqOn (fun u => g (s * u)) (fun u => s ^ (-d) * f u) (Ioi 0) := by
     intro u (u0 : 0 < u)
     have u1 : (0:ℝ) < 1 + u := by linarith
     have a : F (s * u) = s * u * V (x + log u) := by
      have := eF (x + log u)
      rwa [exp_add, exp_log u0, ← hs] at this
     have b : F (s + s * u) = s * (1 + u) * V (x + log (1 + u)) := by
      have := eF (x + log (1 + u))
      rw [exp_add, exp_log u1, ← hs] at this
      rwa [show s + s * u = s * (1 + u) by ring]
     have c : F s = s * V x := eF x
     have p : s ^ (-d) = s * s ^ (-1 - d) := by
      conv_rhs => arg 1; rw [← rpow_one s]
      rw [← rpow_add s0]; congr 1; ring
     simp only [hg, hf]
     rw [a, b, c, mul_rpow s0.le u0.le, p]; ring
    have un := md_unscale s0 gf
    have conv := md_conv (d := d) (C := 2 * C) (D := fun h => V (x + h) - V x) dp d1
     ((cV.measurable.comp (measurable_const_add x)).sub_const _) (by simp) (lV x) (un.1 ig)
    have sub := un.2
    rw [vg, show (∫ u in Ioi (0:ℝ), f u) = T x from conv] at sub
    have e3 : exp ((1 - d) * x) = s * s ^ (-d) := by
     conv_rhs => arg 1; rw [← rpow_one s]
     rw [← rpow_add s0, hs, ← exp_mul]; congr 1; ring
    have := c0.ne'
    rw [e3, ← sub]
    field_simp
   have Ee : ∀ x, E x = G x + (C0 d)⁻¹ / 2 * (N x * V x * T x) := by
    intro x
    rw [Esplit, Adiff]
    have e : exp (-((1 + d) * x)) * exp ((1 - d) * x) = exp (-(2 * d * x)) := by
     rw [← exp_add]; congr 1; ring
    simp only [hN]
    linear_combination (V x * B x * (C0 d)⁻¹ * T x / 2) * e
   have Zlow : ∀ x, -(19/10 * C0 d * (exp (-(d * x)) * A x)) ≤ Z x := by
    intro x
    set s := exp x with hs
    have s0 : 0 < s := exp_pos x
    set g : ℝ → ℝ := fun w => exp w * mdPhi d s (Tr σ β) (exp w)
     + exp (-w) * mdPhi d s (Tr σ β) (exp (-w)) with hg
    have e : β + d = α := by rw [hd]; ring
    have rep := md_repA Dσ dp d1 s0 (by rw [e]; exact (Ak μ P s s0).1.add_measure (Ak ν Q s s0).1)
    rw [e] at rep
    have eD : (fun t => t ^ (-1 - d) * mdD (Tr σ β) s t)
      = fun t => (Tr σ β s + Tr σ β t - Tr σ β (s + t)) * t ^ (-1 - d) := by
     funext t; exact mul_comm _ _
    obtain ⟨nn, le⟩ := md_K2 (B := Tr σ β) (w := fun z : ℝ × ℝ => z.1 ^ β * exp (-z.2) * z.2)
     (a := fun z : ℝ × ℝ => z.1 / z.2) (μ := σ.prod (volume.restrict (Ioi 0))) dp h1 s0 (by fun_prop)
     (by fun_prop) (((Measure.quasiMeasurePreserving_fst.ae Dσ.pos).and
         (Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem measurableSet_Ioi))).mono
       fun z (h : 0 < z.1 ∧ 0 < z.2) => ⟨mul_nonneg (mul_nonneg (rpow_nonneg h.1.le _)
         (exp_pos _).le) h.2.le, div_pos h.1 h.2⟩)
     (fun t t0 => (md_mixT Dσ t0).1) (fun t t0 => (md_mixT Dσ t0).2) (by rw [eD]; exact rep.1)
    rw [eD, rep.2] at le
    have mP : Measurable (mdPhi d s (Tr σ β)) := by
     unfold mdPhi
     have a : Measurable (fun u : ℝ => Tr σ β (s * u)) := (mT σ β).comp (measurable_const_mul s)
     exact Measurable.mul (Measurable.ite (measurableSet_lt measurable_id measurable_const)
      (by fun_prop) (by fun_prop)) ((measurable_const (a := Tr σ β s)).sub (a.div measurable_id))
    rw [md_lsub _ mP.ennreal_ofReal] at le
    have n1 : ∀ w, 0 ≤ exp w * mdPhi d s (Tr σ β) (exp w) := fun w =>
     mul_nonneg (exp_pos _).le (nn _ (exp_pos _))
    have n2 : ∀ w, 0 ≤ exp (-w) * mdPhi d s (Tr σ β) (exp (-w)) := fun w =>
     mul_nonneg (exp_pos _).le (nn _ (exp_pos _))
    have nng : ∀ w, 0 ≤ g w := fun w => add_nonneg (n1 w) (n2 w)
    have mg : Measurable g := by
     have a := mP.comp measurable_exp
     have b : Measurable (fun w : ℝ => mdPhi d s (Tr σ β) (exp (-w))) :=
      mP.comp (measurable_exp.comp measurable_neg)
     exact (measurable_exp.mul a).add ((measurable_exp.comp measurable_neg).mul b)
    have le' : ∫⁻ w in Ioi (0:ℝ), ENNReal.ofReal (g w)
      ≤ ENNReal.ofReal (19/10 * s ^ d * (C0 d * A x)) := by
     refine le_trans (le_of_eq (lintegral_congr fun w => ?_)) le
     rw [ENNReal.ofReal_add (n1 w) (n2 w), ENNReal.ofReal_mul (exp_pos _).le,
      ENNReal.ofReal_mul (exp_pos _).le]
    have i : IntegrableOn g (Ioi 0) := ⟨mg.aestronglyMeasurable,
     (hasFiniteIntegral_iff_ofReal (.of_forall nng)).2 (le'.trans_lt ENNReal.ofReal_lt_top)⟩
    rw [← ofReal_integral_eq_lintegral_ofReal i (.of_forall nng)] at le'
    have I := (ENNReal.ofReal_le_ofReal_iff (by
     have := rpow_nonneg s0.le d
     have := (A0 x).le
     have := c0.le
     positivity)).1 le'
    set k : ℝ → ℝ := fun w => -(exp (-(2 * d * x)) * g w) with hk
    have ik : IntegrableOn k (Ioi 0) := (Integrable.const_mul i _).neg
    have iZ : IntegrableOn (fun w => mdP d w * (N (x + w) - N x) - mdQ d w * (N (x + -w) - N x)) (Ioi 0) := by
     have mQ : Measurable (mdQ d) := by unfold mdQ; fun_prop
     have mP : Measurable (mdP d) := by unfold mdP; fun_prop
     have := cN.measurable
     refine ((md_Qint dp d1).const_mul (2 * M0)).mono' (by fun_prop) ?_
     filter_upwards [ae_restrict_mem measurableSet_Ioi] with w (w0 : 0 < w)
     exact md_PQ dp w0 (f := fun h => N (x + h) - N x) (g := fun h => N (x + h) - N x)
      (mul_nonneg zero_le_two M00) (lN x) (lN x) (abs_of_pos w0) (by rw [abs_neg, abs_of_pos w0])
    have mono : ∫ w in Ioi (0:ℝ), k w ≤ Z x := by
     refine setIntegral_mono_on ik iZ measurableSet_Ioi fun w (w0 : 0 < w) => ?_
     have Q0 := md_Q0 dp w0
     have P0 : 0 ≤ mdP d w := (exp_pos _).le
     have wd : 0 ≤ (1 - 2 * d) * w := mul_nonneg (by linarith) w0.le
     have mult : 0 ≤ mdP d w * (exp ((1 - 2 * d) * w) - 1)
       - mdQ d w * (exp (-((1 - 2 * d) * w)) - 1) := by
      have a := mul_nonneg P0 (sub_nonneg.2 (one_le_exp wd))
      have b := mul_nonneg Q0 (sub_nonneg.2 (exp_le_one_iff.2 (neg_nonpos.2 wd)))
      linear_combination a + b
     have u1 : ¬ exp w < 1 := not_lt.2 (one_le_exp w0.le)
     have u0 : exp (-w) < 1 := exp_lt_one_iff.2 (by linarith)
     have p1 : exp w ^ (-1 - d) = exp (w * (-1 - d)) := (exp_mul _ _).symm
     have p2 : exp (-w) ^ (-1 - d) = exp (-w * (-1 - d)) := (exp_mul _ _).symm
     have q1 : exp w * exp (w * (-1 - d)) = exp (-(d * w)) := by
      rw [← exp_add]; congr 1; ring
     have q2 : exp (-w) * exp (-w * (-1 - d)) = exp (d * w) := by
      rw [← exp_add]; congr 1; ring
     have s1 : s * exp w = exp (x + w) := by rw [exp_add, ← hs]
     have s2 : s * exp (-w) = exp (x + -w) := by rw [exp_add, ← hs]
     have r1 : exp (-w) = (exp w)⁻¹ := exp_neg w
     have gb : g w = exp (-(d * w)) * (B x - B (x + w) * exp (-w))
       + exp (d * w) * ((1 - exp (-w)) ^ (-1 - d) - 1) * (B (x + -w) * exp w - B x) := by
      have e1 : Tr σ β (exp (x + w)) / exp w = B (x + w) * exp (-w) := by
       rw [r1, div_eq_mul_inv]
      have e2 : Tr σ β (exp (x + -w)) / exp (-w) = B (x + -w) * exp w := by
       rw [r1, div_inv_eq_mul]
      have e3 : Tr σ β s = B x := rfl
      simp only [hg, mdPhi, if_neg u1, if_pos u0, s1, s2, p1, p2, e1, e2, e3]
      linear_combination (B x - B (x + w) * exp (-w)) * q1
       + (((1 - exp (-w)) ^ (-1 - d) - 1) * (B (x + -w) * exp w - B x)) * q2
     set R := (1 - exp (-w)) ^ (-1 - d) - 1 with hR
     have eQ : mdQ d w = exp ((1 - d) * w) * R := rfl
     have eP : mdP d w = exp (-((1 - d) * w)) := rfl
     have h1a : exp (-((1 - d) * w)) * exp (-(2 * d * (x + w)))
       = exp (-(2 * d * x)) * (exp (-(d * w)) * exp (-w)) := by
      rw [← exp_add, ← exp_add, ← exp_add]; congr 1; ring
     have h2a : exp (-((1 - d) * w)) * exp ((1 - 2 * d) * w) = exp (-(d * w)) := by
      rw [← exp_add]; congr 1; ring
     have h3a : exp ((1 - d) * w) * exp (-(2 * d * (x + -w)))
       = exp (-(2 * d * x)) * (exp (d * w) * exp w) := by
      rw [← exp_add, ← exp_add, ← exp_add]; congr 1; ring
     have h4a : exp ((1 - d) * w) * exp (-((1 - 2 * d) * w)) = exp (d * w) := by
      rw [← exp_add]; congr 1; ring
     have key : mdP d w * (N (x + w) - N x) - mdQ d w * (N (x + -w) - N x)
       = N x * (mdP d w * (exp ((1 - 2 * d) * w) - 1)
        - mdQ d w * (exp (-((1 - 2 * d) * w)) - 1)) + k w := by
      simp only [hk, gb, eQ, eP, hN]
      linear_combination B (x + w) * h1a - (exp (-(2 * d * x)) * B x) * h2a
       - (R * B (x + -w)) * h3a + (R * exp (-(2 * d * x)) * B x) * h4a
     rw [key]
     exact le_add_of_nonneg_left (mul_nonneg (N0 x) mult)
    refine le_trans ?_ mono
    have e2 : exp (-(2 * d * x)) * s ^ d = exp (-(d * x)) := by
     rw [hs, ← exp_mul, ← exp_add]; congr 1; ring
    have := mul_le_mul_of_nonneg_left I (exp_pos (-(2 * d * x))).le
    rw [hk, integral_neg, integral_const_mul, neg_le_neg_iff, ← e2]
    linear_combination this
   have iX' : Integrable (fun x => (C0 d)⁻¹ / 2 * (N x * V x * T x)) := iX.const_mul _
   have eE : E = fun x => G x + (C0 d)⁻¹ / 2 * (N x * V x * T x) := funext Ee
   refine ⟨eE ▸ iG.add iX', ?_⟩
   have low : ∫ x, -(19/5 * C0 d) * G x ≤ ∫ x, V x ^ 2 * Z x := by
    refine integral_mono (iG.const_mul _) iY fun x => ?_
    have := mul_le_mul_of_nonneg_left (Zlow x) (sq_nonneg (V x))
    simp only [hG]; linear_combination this
   rw [integral_const_mul] at low
   have le' := mul_le_mul_of_nonneg_left (low.trans sym) (inv_nonneg.2 c0.le)
   have e : (C0 d)⁻¹ * (-(19/5 * C0 d) * ∫ x, G x) = -(19/5) * ∫ x, G x := by
    have := c0.ne'
    field_simp
   rw [e, mul_left_comm] at le'
   rw [eE, integral_add iG iX', integral_const_mul]
   linarith
 obtain ⟨iE, rle⟩ := right
 have left : ∫ x, E x ≤ 0 := by
  rcases h0.lt_or_eq with bn | bz
  ·set b := -β with hb'
   have b0 : 0 < b := by linarith
   have b1 : b < 1 := by linarith
   have c0 := C0_pos b0 b1
   have m00 : m = 0 := mz bn
   have full : ∀ x, R x ≤ C * exp (-|x|) := fun x => by
    refine mul_le_mul_of_nonneg_left (exp_le_exp.2 ?_) C0'
    rcases le_total x 0 with e | e
    ·exact (min_le_left _ _).trans (by rw [abs_of_nonpos e, neg_neg])
    ·exact (min_le_right _ _).trans (by rw [abs_of_nonneg e, m00]; linarith)
   set J : ℝ → ℝ := fun x => ∫ u in Ioi (0:ℝ), mdBr V V1 x u * u ^ (-1 - b) with hJ
   have Ee : ∀ x, E x = (C0 b)⁻¹ * (exp (-((d + b) * x)) * V x * J x) := by
    intro x
    set s := exp x with hs
    have s0 : 0 < s := exp_pos x
    have rep : ∀ ρ, WP α β ρ → IntegrableOn (fun t => (Tr ρ β s - s * md1 ρ β s + Tr ρ β t
       - Tr ρ β (s + t) + s * md1 ρ β (s + t)) * t ^ (-1 - b)) (Ioi 0) ∧
      ∫ t in Ioi (0:ℝ), (Tr ρ β s - s * md1 ρ β s + Tr ρ β t - Tr ρ β (s + t)
       + s * md1 ρ β (s + t)) * t ^ (-1 - b) = C0 b * Ef ρ s := by
     intro ρ R
     have := R.sfin
     exact md_repE (data ρ R) b0 b1 (by rw [hb', neg_neg]) s0
      (by simpa only [rpow_one] using mom ρ R 1 ha.le one_le_two)
    obtain ⟨i1, e1⟩ := rep μ P
    obtain ⟨i2, e2⟩ := rep ν Q
    set g : ℝ → ℝ := fun t => (F s - s * F1 s + F t - F (s + t) + s * F1 (s + t)) * t ^ (-1 - b) with hg
    have eg : (fun t => (Tr μ β s - s * md1 μ β s + Tr μ β t - Tr μ β (s + t) + s * md1 μ β (s + t))
       * t ^ (-1 - b)
      - (Tr ν β s - s * md1 ν β s + Tr ν β t - Tr ν β (s + t) + s * md1 ν β (s + t)) * t ^ (-1 - b))
       = g := by
     funext t; simp only [hg, hF, hF1]; ring
    have vg : ∫ t in Ioi (0:ℝ), g t = C0 b * (Ef μ s - Ef ν s) := by
     rw [← eg, integral_sub i1 i2, e1, e2, mul_sub]
    have gf : EqOn (fun u => g (s * u)) (fun u => s ^ (-b) * (mdBr V V1 x u * u ^ (-1 - b))) (Ioi 0) := by
     intro u (u0 : 0 < u)
     have u1 : (0:ℝ) < 1 + u := by linarith
     have su : s + s * u = s * (1 + u) := by ring
     have sl : exp (x + log (1 + u)) = s * (1 + u) := by
      rw [exp_add, exp_log u1, ← hs]
     have a : F (s * u) = s * u * V (x + log u) := by
      have := eF (x + log u)
      rwa [exp_add, exp_log u0, ← hs] at this
     have b' : F (s * (1 + u)) = s * (1 + u) * V (x + log (1 + u)) := by
      have := eF (x + log (1 + u))
      rwa [sl] at this
     have c : F s = s * V x := eF x
     have f1 : F1 s = V x + V1 x := by
      have : V1 x = F1 s - V x := rfl
      linarith
     have f2 : F1 (s * (1 + u)) = V (x + log (1 + u)) + V1 (x + log (1 + u)) := by
      have : V1 (x + log (1 + u)) = F1 (exp (x + log (1 + u)))
       - V (x + log (1 + u)) := rfl
      rw [sl] at this
      linarith
     have p : s ^ (-b) = s * s ^ (-1 - b) := by
      conv_rhs => arg 1; rw [← rpow_one s]
      rw [← rpow_add s0]; congr 1; ring
     simp only [hg, mdBr]
     rw [su, a, b', c, f1, f2, mul_rpow s0.le u0.le, p]; ring
    have sub := (md_unscale s0 gf).2
    rw [vg, show (∫ u in Ioi (0:ℝ), mdBr V V1 x u * u ^ (-1 - b)) = J x from rfl] at sub
    have e3 : exp (-((d + b) * x)) = exp (-((1 + d) * x)) * (s * s ^ (-b)) := by
     conv_rhs => arg 2; arg 1; rw [← rpow_one s]
     rw [← rpow_add s0, hs, ← exp_mul, ← exp_add]; congr 1; ring
    have := c0.ne'
    have e4 : Ef μ s - Ef ν s = (C0 b)⁻¹ * (s * s ^ (-b) * J x) := by
     rw [← sub]; field_simp
    simp only [hE, ← hs]
    rw [e4, e3]; ring
   have eE : E = fun x => (C0 b)⁻¹ * (exp (-((d + b) * x)) * V x * J x) := funext Ee
   have i : Integrable (fun x => exp (-((d + b) * x)) * V x * J x) := by
    refine (iE.const_mul (C0 b)).congr (.of_forall fun x => ?_)
    dsimp only
    rw [Ee, mul_inv_cancel_left₀ c0.ne']
   have L := md_left b0 b1 (q := d + b) (by linarith) (by linarith) dV dV1
    (fun x => (bV x).1.trans (full x)) (fun x => (bV x).2.1.trans (full x))
    (fun x => (bV x).2.2.trans (full x)) i
   rw [eE, integral_const_mul]
   exact mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.2 c0.le) L
  ·have Ee : ∀ x, E x = -(exp (-(d * x)) * V x * V1 x) := by
    intro x
    set s := exp x with hs
    have s0 : 0 < s := exp_pos x
    have rep : ∀ ρ, WP α β ρ → Ef ρ s = Tr ρ β s - s * md1 ρ β s := by
     intro ρ R
     have a := md_facts (data ρ R) s0
     rw [show Tr ρ β s = ∫ x, k0 (s * x) * x ^ β ∂ρ from rfl, md1, ← integral_const_mul, ← integral_sub a.1 (a.2.1.const_mul s)]
     refine integral_congr_ae (.of_forall fun y => ?_)
     dsimp only
     rw [bz, rpow_zero, k0]; ring
    have e : Ef μ s - Ef ν s = -(s * V1 x) := by
     have v : V1 x = F1 s - V x := rfl
     have c : F s = s * V x := eF x
     have : Ef μ s - Ef ν s = F s - s * F1 s := by rw [rep μ P, rep ν Q]; simp only [hF, hF1]; ring
     rw [this, c, v]; ring
    have e1 : exp (-((1 + d) * x)) * s = exp (-(d * x)) := by
     rw [hs, ← exp_add]; congr 1; ring
    simp only [hE, ← hs]
    rw [e, ← e1]; ring
   have D : ∀ x, HasDerivAt (fun x => exp (-(d * x)) * V x ^ 2)
     (-d * (exp (-(d * x)) * V x ^ 2) - 2 * E x) x := by
    intro x
    exact ((((hasDerivAt_id x).const_mul d).neg.exp).mul ((dV x).pow 2)).congr_deriv (by
     rw [Ee]; simp [Pi.neg_apply]; ring)
   have i' : Integrable (fun x => -d * (exp (-(d * x)) * V x ^ 2) - 2 * E x) :=
    (iG0.const_mul (-d)).sub (iE.const_mul 2)
   have z := integral_eq_zero_of_hasDerivAt_of_integrable D i' iG0
   rw [integral_sub (iG0.const_mul (-d)) (iE.const_mul 2), integral_const_mul, integral_const_mul] at z
   have := integral_nonneg (μ := volume) (f := fun x => exp (-(d * x)) * V x ^ 2)
    (fun x => mul_nonneg (exp_pos _).le (sq_nonneg _))
   have := mul_nonneg d0 this
   linarith
 have G00 : ∫ x, G x = 0 := by
  have := integral_nonneg (μ := volume) (f := G) G0
  linarith
 have Gz := (integral_eq_zero_iff_of_nonneg G0 iG).1 G00
 have Vz : V = fun _ => 0 := by
  refine (Continuous.ae_eq_iff_eq volume cV continuous_const).1 (Gz.mono fun x hx => ?_)
  have : exp (-(d * x)) * (A x / 2) * V x ^ 2 = 0 := hx
  exact pow_eq_zero_iff two_ne_zero |>.1
   ((mul_eq_zero.1 this).resolve_left (mul_pos (exp_pos _) (half_pos (A0 x))).ne')
 refine tr_injective (q := β) P.pos Q.pos Dμ.i1 Dν.i1 fun s s0 => ?_
 have e := eF (log s)
 rw [exp_log s0, congrFun Vz, mul_zero] at e
 exact sub_eq_zero.1 e
end
end Smol1
end
section
open MeasureTheory Set Real Filter
open scoped Topology
namespace Smol1
noncomputable section
lemma co_tan {f : ℝ → ℝ} {d x y : ℝ} (hf : ConvexOn ℝ (Ioi 0) f) (hx : 0 < x) (hy : 0 < y)
  (hd : HasDerivAt f d x) : f x + d * (y - x) ≤ f y := by
 rcases lt_trichotomy x y with h | h | h
 ·
  have := hf.le_slope_of_hasDerivAt (mem_Ioi.2 hx) (mem_Ioi.2 hy) h hd
  rw [slope_def_field, le_div_iff₀ (by linarith)] at this
  linarith
 ·
  subst h; simp
 ·
  have := hf.slope_le_of_hasDerivAt (mem_Ioi.2 hy) (mem_Ioi.2 hx) h hd
  rw [slope_def_field, div_le_iff₀ (by linarith)] at this
  linarith
lemma co_sqrt_pi : 1.7724 < √π := by
 rw [lt_sqrt (by norm_num)]
 have := pi_gt_d4
 norm_num at this ⊢
 linarith
lemma co_G32 : Gamma (3 / 2) = √π / 2 := by
 rw [show (3:ℝ)/2 = 1/2 + 1 by norm_num, Gamma_add_one (by norm_num), Gamma_one_half_eq]
 ring
lemma co_d32 : HasDerivAt (fun x => log (Gamma x)) (2 - eulerMascheroniConstant - 2 * log 2)
  (3 / 2) := by
 have h1 : HasDerivAt (fun x : ℝ => x * Gamma x)
   (1 * Gamma (1/2) + (1/2) * (-√π * (eulerMascheroniConstant + 2 * log 2))) (1/2) :=
  (hasDerivAt_id (1/2 : ℝ)).mul hasDerivAt_Gamma_one_half
 have h2 : HasDerivAt (fun x : ℝ => Gamma (x + 1))
   (1 * Gamma (1/2) + (1/2) * (-√π * (eulerMascheroniConstant + 2 * log 2))) (1/2) := by
  refine h1.congr_of_eventuallyEq ?_
  filter_upwards [lt_mem_nhds (show (0:ℝ) < 1/2 by norm_num)] with x hx
  exact Gamma_add_one hx.ne'
 have h3 : HasDerivAt Gamma
   (1 * Gamma (1/2) + (1/2) * (-√π * (eulerMascheroniConstant + 2 * log 2))) (3/2) := by
  have h2' : HasDerivAt (fun x : ℝ => Gamma (x + 1))
    (1 * Gamma (1/2) + (1/2) * (-√π * (eulerMascheroniConstant + 2 * log 2))) (3/2 - 1) := by
   rw [show (3:ℝ)/2 - 1 = 1/2 by norm_num]; exact h2
  have := HasDerivAt.comp_sub_const (3/2 : ℝ) 1 h2'
  simpa only [sub_add_cancel] using this
 have := h3.log (Gamma_pos_of_pos (by norm_num)).ne'
 refine this.congr_deriv ?_
 rw [co_G32, Gamma_one_half_eq]
 have : √π ≠ 0 := (sqrt_pos.2 pi_pos).ne'
 field_simp
 ring
lemma co_S {α : ℝ} (α0 : 0 ≤ α) (h1 : α < 1) :
  3 / (3 - α) ≤ ∑' j : ℕ, 1 / (((j:ℝ) + 1) * ((j:ℝ) + 1 + (1 - α))) := by
 obtain ⟨n, hn⟩ : ∃ n, n = 1 - α := ⟨_, rfl⟩
 rw [← hn]
 have n0 : 0 < n := by rw [hn]; linarith
 set f : ℕ → ℝ := fun j => 1 / (((j:ℝ) + 1) * ((j:ℝ) + 1 + n)) with hf
 set w : ℕ → ℝ := fun j => 1 / ((j:ℝ) + 1) - 1 / ((j:ℝ) + 1 + 1) with hw
 set q : ℕ → ℝ := fun j => 1 / (((j:ℝ) + 1) * ((j:ℝ) + 1 + 1)^2) with hq
 have j0 : ∀ j : ℕ, (0:ℝ) ≤ j := fun j => Nat.cast_nonneg j
 have tel : HasSum w 1 := co_tel
 have ew : ∀ j, w j = 1 / (((j:ℝ) + 1) * ((j:ℝ) + 1 + 1)) := fun j => by
  have := j0 j
  have : (j:ℝ) + 1 ≠ 0 := by positivity
  have : (j:ℝ) + 1 + 1 ≠ 0 := by positivity
  simp only [hw]; field_simp; ring
 have w0 : ∀ j, 0 ≤ w j := fun j => by rw [ew]; have := j0 j; positivity
 have sq' : Summable q := by
  refine tel.summable.of_nonneg_of_le (fun j => by simp only [hq]; have := j0 j; positivity) fun j => ?_
  have := j0 j
  rw [ew]
  simp only [hq]
  refine one_div_le_one_div_of_le (by positivity) (mul_le_mul_of_nonneg_left ?_ (by positivity))
  nlinarith
 have sf : Summable f := by
  refine (tel.summable.mul_left (1/n)).of_nonneg_of_le (fun j => by
   simp only [hf]; have := j0 j; positivity) fun j => ?_
  have := j0 j
  rw [ew, one_div_mul_one_div]
  simp only [hf]
  refine one_div_le_one_div_of_le (by positivity) ?_
  have : n ≤ 1 := by rw [hn]; linarith
  nlinarith [mul_nonneg (mul_nonneg (show (0:ℝ) ≤ j + 1 by positivity) (show (0:ℝ) ≤ j + 1 by positivity))
   (sub_nonneg.2 this), mul_nonneg (show (0:ℝ) ≤ j + 1 by positivity) (mul_nonneg n0.le (j0 j))]
 have q3 : 1/3 ≤ ∑' j, q j := by
  refine le_trans ?_ (sq'.sum_le_tsum (Finset.range 4) fun j _ => by
   simp only [hq]; have := j0 j; positivity)
  norm_num [Finset.sum_range_succ, hq]
 set s := α / 3 with hs
 have s1 : 0 < 1 - s := by rw [hs]; linarith
 have le : ∀ j, (1/(1-s) - s/(1-s)^2) * w j + α/(1-s)^2 * q j ≤ f j := by
  intro j
  have := j0 j
  have j1 : (0:ℝ) < j + 1 := by positivity
  have j2 : (0:ℝ) < j + 1 + 1 := by positivity
  have jn : (0:ℝ) < j + 1 + n := by positivity
  set u := α / ((j:ℝ) + 1 + 1) with hu
  have u1 : 0 < 1 - u := by
   rw [hu, sub_pos, div_lt_one j2]; linarith
  have tg : 1/(1-s) + (u - s)/(1-s)^2 ≤ 1/(1-u) := by
   have e : 1/(1-u) - (1/(1-s) + (u - s)/(1-s)^2) = (u - s)^2 / ((1-s)^2 * (1-u)) := by
    have := s1.ne'
    have := u1.ne'
    field_simp
    ring
   have : 0 ≤ (u - s)^2 / ((1-s)^2 * (1-u)) := by positivity
   linarith
  have ef : f j = w j * (1/(1-u)) := by
   have e : (j:ℝ) + 1 + n = (j + 1 + 1) * (1 - u) := by
    rw [hu, hn]; field_simp; ring
   rw [ew]
   simp only [hf]
   rw [e, one_div_mul_one_div]; ring
  rw [ef]
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left tg (w0 j))
  rw [ew, hu]
  simp only [hq]
  have := s1.ne'
  field_simp
  ring
 have h := hasSum_le le ((tel.mul_left _).add (sq'.hasSum.mul_left _)) sf.hasSum
 refine le_trans ?_ h
 have m := mul_le_mul_of_nonneg_left q3 (show 0 ≤ α/(1-s)^2 from div_nonneg α0 (sq_nonneg _))
 refine le_trans (le_of_eq ?_) (add_le_add le_rfl m)
 have e : 3 - α = 3 * (1 - s) := by rw [hs]; ring
 have := s1.ne'
 rw [e, show α = 3 * s by rw [hs]; ring]
 field_simp
 ring
lemma co_gamma : 0.577 < eulerMascheroniConstant ∧ eulerMascheroniConstant < 0.5773 := by
 have inv : Tendsto (fun n : ℕ => (n:ℝ)⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_nhds_zero_nat
 have la : Tendsto (fun n : ℕ => (harmonic n : ℝ) - log n - (n:ℝ)⁻¹ / 2) atTop
   (𝓝 eulerMascheroniConstant) := by
  simpa using tendsto_harmonic_sub_log.sub (inv.div_const 2)
 have lb : Tendsto (fun n : ℕ => (harmonic n : ℝ) - log (n + 1/2)) atTop (𝓝 eulerMascheroniConstant) := by
  have := tendsto_harmonic_sub_log.sub (((inv.div_const 2).const_add 1).log (by norm_num))
  rw [zero_div, add_zero, log_one, sub_zero] at this
  refine this.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  have n0 : (0:ℝ) < n := Nat.cast_pos.2 hn
  rw [show (n:ℝ) + 1/2 = n * (1 + (n:ℝ)⁻¹ / 2) by field_simp, log_mul n0.ne' (by positivity)]
  ring
 have hs : ∀ n : ℕ, (harmonic (n+1) : ℝ) = harmonic n + ((n:ℝ)+1)⁻¹ := fun n => by
  rw [harmonic_succ]; push_cast; ring
 have ma : Monotone (fun n : ℕ => (harmonic (n+1) : ℝ) - log ((n:ℝ)+1) - ((n:ℝ)+1)⁻¹ / 2) := by
  refine monotone_nat_of_le_succ fun n => ?_
  have n1 : (0:ℝ) < n + 1 := by positivity
  have n2 : (0:ℝ) < n + 1 + 1 := by positivity
  have h := self_le_sinh_iff.2 (log_nonneg (x := ((n:ℝ)+1+1) / (n+1)) (by rw [one_le_div n1]; linarith))
  rw [sinh_log (div_pos n2 n1), log_div n2.ne' n1.ne'] at h
  have e : ((((n:ℝ)+1+1) / (n+1)) - (((n:ℝ)+1+1) / (n+1))⁻¹) / 2
    = (((n:ℝ)+1)⁻¹ + ((n:ℝ)+1+1)⁻¹) / 2 := by
   field_simp
   ring
  rw [hs (n+1)]
  push_cast
  linarith
 have mb : Antitone (fun n : ℕ => (harmonic n : ℝ) - log (n + 1/2)) := by
  refine antitone_nat_of_succ_le fun n => ?_
  have m : (0:ℝ) < n + 1/2 := by positivity
  have l := le_log_one_add_of_nonneg (x := ((n:ℝ) + 1/2)⁻¹) (by positivity)
  rw [show 1 + ((n:ℝ) + 1/2)⁻¹ = ((n:ℝ)+1+1/2) / (n + 1/2) by field_simp; ring,
   log_div (by positivity) m.ne',
   show 2 * ((n:ℝ) + 1/2)⁻¹ / (((n:ℝ) + 1/2)⁻¹ + 2) = ((n:ℝ)+1)⁻¹ by field_simp; ring] at l
  rw [hs n]
  push_cast
  linarith
 have a := ma.ge_of_tendsto ((la.comp (tendsto_add_atTop_nat 1)).congr fun n => by
  simp only [Function.comp_apply]; push_cast; ring) 39
 have b := mb.le_of_tendsto lb 40
 have h40 : (harmonic 40 : ℝ) = (2078178381193813 : ℝ) / 485721041551200 := by
  have : harmonic 40 = (2078178381193813 : ℚ) / 485721041551200 := by
   norm_num [harmonic, Finset.sum_range_succ]
  rw [this]; norm_num
 have l40 : log 40 = 3 * log 2 + log 5 := by
  rw [show (40:ℝ) = 2 ^ 3 * 5 by norm_num, log_mul (by norm_num) (by norm_num), log_pow]
  norm_num
 have l81 : log (81/2) = 4 * log 3 - log 2 := by
  rw [log_div (by norm_num) (by norm_num), show (81:ℝ) = 3 ^ 4 by norm_num, log_pow]
  norm_num
 norm_num only [h40, Nat.cast_ofNat, l40, l81] at a b
 have := log_two_gt_d9
 have := log_two_lt_d9
 have := log_three_gt_d9
 have := log_five_lt_d9
 constructor <;> linarith
lemma co_rec (N : ℕ) : ∀ u t d : ℝ, 0 < u → 0 < u + t → HasDerivAt (fun x => log (Gamma x)) d u →
  log (Gamma u) + d * t + ∑ j ∈ Finset.range N, (t / (u + j) - log (1 + t / (u + j)))
   ≤ log (Gamma (u + t)) := by
 induction N with
 | zero =>
  intro u t d u0 ut hd
  have := co_tan convexOn_log_Gamma u0 ut hd
  simp only [Function.comp_apply, add_sub_cancel_left] at this
  simpa using this
 | succ N ih =>
  intro u t d u0 ut hd
  have rec' : ∀ x : ℝ, 0 < x → log (Gamma (x+1)) = log x + log (Gamma x) := fun x x0 => by
   rw [Gamma_add_one x0.ne', log_mul x0.ne' (Gamma_pos_of_pos x0).ne']
  have h1 : HasDerivAt (fun x => log (Gamma (x+1))) (u⁻¹ + d) u := by
   refine ((hasDerivAt_log u0.ne').add hd).congr_of_eventuallyEq ?_
   filter_upwards [lt_mem_nhds u0] with x hx
   exact rec' x hx
  have h2 : HasDerivAt (fun x => log (Gamma x)) (u⁻¹ + d) (u+1) := by
   have h1' : HasDerivAt (fun x => log (Gamma (x+1))) (u⁻¹ + d) (u+1-1) := by
    rwa [add_sub_cancel_right]
   simpa only [sub_add_cancel] using HasDerivAt.comp_sub_const (u+1) 1 h1'
  have h := ih (u+1) t _ (by linarith) (by linarith) h2
  rw [show u + 1 + t = u + t + 1 by ring, rec' _ ut, rec' _ u0] at h
  have e : log (1 + t/u) = log (u+t) - log u := by
   rw [← log_div ut.ne' u0.ne']; congr 1; field_simp
  rw [Finset.sum_range_succ']
  simp only [Nat.cast_add, Nat.cast_one, Nat.cast_zero, add_zero]
  have s : ∑ x ∈ Finset.range N, (t / (u + (x + 1)) - log (1 + t / (u + (x + 1))))
    = ∑ x ∈ Finset.range N, (t / (u + 1 + x) - log (1 + t / (u + 1 + x))) :=
   Finset.sum_congr rfl fun j _ => by rw [show u + ((j:ℝ) + 1) = u + 1 + j by ring]
  rw [s, e, div_eq_inv_mul t u]
  rw [add_mul] at h
  linarith
lemma co_xl {x : ℝ} (h0 : -(1/3) ≤ x) (h1 : x ≤ 1/3) : 3/8 * x^2 ≤ x - log (1 + x) := by
 have x1 : 0 < 1 + x := by linarith
 rcases le_total 0 x with h | h
 ·
  have s := self_le_sinh_iff.2 (log_nonneg (show 1 ≤ 1 + x by linarith))
  rw [sinh_log x1] at s
  have e : (1 + x - (1+x)⁻¹) / 2 = x - x^2 / (2 * (1+x)) := by field_simp; ring
  have : 3/8 * x^2 ≤ x^2 / (2 * (1+x)) := by
   rw [le_div_iff₀ (by positivity)]
   nlinarith [mul_le_mul_of_nonneg_left h1 (sq_nonneg x)]
  linarith
 ·
  have y : 0 ≤ -x / (1+x) := div_nonneg (by linarith) x1.le
  have l := le_log_one_add_of_nonneg y
  rw [show 1 + -x / (1+x) = (1+x)⁻¹ by field_simp; ring, log_inv,
   show 2 * (-x / (1+x)) / (-x / (1+x) + 2) = -x + x^2 / (2 + x) by
    have : (2:ℝ) + x ≠ 0 := by linarith
    have : -x + 2 * (1 + x) ≠ 0 := by linarith
    field_simp
    ring] at l
  have : 3/8 * x^2 ≤ x^2 / (2 + x) := by
   rw [le_div_iff₀ (by linarith)]
   nlinarith [mul_nonneg (sq_nonneg x) (show 0 ≤ -x by linarith)]
  linarith
theorem gamma_low {u : ℝ} (h1 : 1 ≤ u) (h2 : u ≤ 2) : 221/250 ≤ Real.Gamma u := by
 have g := co_gamma
 have l0 := log_two_gt_d9
 have l1 := log_two_lt_d9
 set t := u - 3/2 with ht
 have t0 : -(1/2) ≤ t := by rw [ht]; linarith
 have t1 : t ≤ 1/2 := by rw [ht]; linarith
 have h := co_rec 2 (3/2) t _ (by norm_num) (by linarith) co_d32
 rw [show 3/2 + t = u by rw [ht]; ring, co_G32] at h
 simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.cast_zero, Nat.cast_one, zero_add,
  add_zero] at h
 have a := co_xl (x := t / (3/2)) (by norm_num; linarith) (by norm_num; linarith)
 have b := co_xl (x := t / (3/2 + 1)) (by norm_num; linarith) (by norm_num; linarith)
 set d := 2 - eulerMascheroniConstant - 2 * log 2 with hd
 have d0 : 0 ≤ d := by rw [hd]; linarith [g.2]
 have d1 : d ≤ 0.037 := by rw [hd]; linarith [g.1]
 have k : -0.0019 ≤ d * t + (t / (3/2) - log (1 + t / (3/2))) + (t / (3/2+1) - log (1 + t / (3/2+1))) := by
  have dd : d^2 ≤ 0.00137 := by nlinarith
  have ea : 3/8 * (t / (3/2))^2 = t^2/6 := by ring
  have eb : 3/8 * (t / (3/2+1))^2 = 3*t^2/50 := by ring
  nlinarith [sq_nonneg (t + 5 * d / 2), sq_nonneg t]
 have p : (0:ℝ) < √π / 2 := by positivity
 have G := exp_le_exp.2 (show log (√π/2) + -0.0019 ≤ log (Gamma u) by linarith)
 rw [exp_add, exp_log p, exp_log (Gamma_pos_of_pos (by linarith))] at G
 refine le_trans ?_ G
 have e := add_one_le_exp (-0.0019 : ℝ)
 have := mul_le_mul (show 0.8862 ≤ √π/2 by linarith [co_sqrt_pi]) e (by norm_num) p.le
 refine le_trans (by norm_num) this
lemma co_log3 {x : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ 0.3) : log (1 + x) ≤ x - x^2/2 + x^3/3 := by
 set y := x - x^2/2 + x^3/3 with hy
 have y0 : 0 ≤ y := by rw [hy]; nlinarith [pow_nonneg h0 3]
 rw [log_le_iff_le_exp (by linarith)]
 refine le_trans ?_ (sum_le_exp_of_nonneg y0 4)
 norm_num [Finset.sum_range_succ, Nat.factorial]
 rw [hy]
 have a : 0 ≤ 0.3 - x := by linarith
 nlinarith [pow_nonneg h0 4, mul_nonneg (pow_nonneg h0 4) a, mul_nonneg (pow_nonneg h0 5) a,
  mul_nonneg (pow_nonneg h0 6) a, pow_nonneg h0 7, pow_nonneg h0 9, mul_nonneg (pow_nonneg h0 7) a]
lemma co_G1n {n : ℝ} (n0 : 0 ≤ n) (n1 : n ≤ 0.3) : 1 - 0.58 * n + 0.74 * n^2 ≤ Gamma (1 + n) := by
 have g := co_gamma
 have d1 : HasDerivAt (fun x => log (Gamma x)) (-eulerMascheroniConstant) 1 := by
  simpa using hasDerivAt_Gamma_one.log (by rw [Gamma_one]; norm_num)
 have h := co_rec 20 1 n _ one_pos (by linarith) d1
 have s : ∑ j ∈ Finset.range 20, n^2 * (1/(2 * (1+(j:ℝ))^2) - 1/(10 * (1+(j:ℝ))^3))
   ≤ ∑ j ∈ Finset.range 20, (n / (1 + (j:ℝ)) - log (1 + n / (1 + j))) := by
  refine Finset.sum_le_sum fun j _ => ?_
  have j1 : (1:ℝ) ≤ 1 + j := by have := Nat.cast_nonneg (α := ℝ) j; linarith
  have j0 : (0:ℝ) < 1 + j := by linarith
  have := co_log3 (x := n / (1+j)) (div_nonneg n0 j0.le) ((div_le_self n0 j1).trans n1)
  have c : (n / (1+(j:ℝ)))^3 / 3 ≤ n^2 / (10 * (1+(j:ℝ))^3) := by
   rw [div_pow, div_div, div_le_div_iff₀ (by positivity) (by positivity)]
   have := mul_le_mul_of_nonneg_left n1 (show 0 ≤ n^2 * (1+(j:ℝ))^3 by positivity)
   nlinarith
  have e : n^2 * (1/(2 * (1+(j:ℝ))^2) - 1/(10 * (1+(j:ℝ))^3))
    = (n / (1+(j:ℝ)))^2 / 2 - n^2 / (10 * (1+(j:ℝ))^3) := by
   field_simp
  linarith
 rw [← Finset.mul_sum] at s
 have c : 0.677 ≤ ∑ j ∈ Finset.range 20, (1/(2 * (1+(j:ℝ))^2) - 1/(10 * (1+(j:ℝ))^3)) := by
  norm_num [Finset.sum_range_succ]
 have c' := mul_le_mul_of_nonneg_left c (sq_nonneg n)
 rw [Gamma_one, log_one] at h
 set z := -0.58 * n + 0.677 * n^2 with hz
 have l : z ≤ log (Gamma (1+n)) := by
  have := mul_le_mul_of_nonneg_right (show eulerMascheroniConstant ≤ 0.58 by linarith [g.2]) n0
  rw [hz]; linarith
 have z0 : z ≤ 0 := by rw [hz]; nlinarith
 have z1 : -0.15 ≤ z := by rw [hz]; nlinarith
 have G := exp_le_exp.2 l
 rw [exp_log (Gamma_pos_of_pos (by linarith))] at G
 refine le_trans ?_ G
 have az : |z| = -z := abs_of_nonpos z0
 have b := (abs_le.1 (exp_bound (x := z) (by rw [az]; linarith) (n := 3) (by norm_num))).1
 rw [az] at b
 norm_num [Finset.sum_range_succ, Nat.factorial] at b
 have z3 : -z^3 ≤ 0.15 * z^2 := by
  have := mul_le_mul_of_nonneg_left (show -z ≤ 0.15 by linarith) (sq_nonneg z)
  nlinarith
 have w : (0.3769 * n)^2 ≤ z^2 := by
  have : 0.3769 * n ≤ -z := by rw [hz]; nlinarith
  have := pow_le_pow_left₀ (by positivity) this 2
  rwa [neg_sq] at this
 have e : (-z)^3 = -z^3 := by ring
 rw [e] at b
 rw [hz] at b w z3 ⊢
 nlinarith
def coD (X : ℝ) : ℝ := 1 - X / (exp X - 1)
lemma coD_le_one {X : ℝ} (hX : 0 < X) : coD X ≤ 1 := by
 have : 0 < exp X - 1 := by have := one_lt_exp_iff.2 hX; linarith
 have := div_nonneg hX.le this.le
 unfold coD; linarith
lemma coD_nonneg {X : ℝ} (hX : 0 < X) : 0 ≤ coD X := by
 have h : 0 < exp X - 1 := by have := one_lt_exp_iff.2 hX; linarith
 unfold coD
 rw [sub_nonneg, div_le_one h]
 have := add_one_le_exp X
 linarith
lemma co_quad {x : ℝ} (x0 : 0 ≤ x) (x6 : x < 6) :
  (2 + x/3 + x^2/18) * (exp x - 1 - x) ≤ x * (exp x - 1) := by
 set P : ℝ → ℝ := fun y => 36 + 24*y + 7*y^2 + y^3 with hP
 have P0 : ∀ y : ℝ, 0 ≤ y → 0 < P y := fun y y0 => by simp only [hP]; positivity
 set f : ℝ → ℝ := fun y => log (P y) - 2 * log (6 - y) - y with hf
 have d : ∀ y ∈ Ico (0:ℝ) 6, HasDerivAt f (y^4 / (P y * (6-y))) y := by
  intro y hy
  have p := P0 y hy.1
  have q : 0 < 6 - y := by linarith [hy.2]
  have dP : HasDerivAt P (24 + 14*y + 3*y^2) y := by
   exact ((((hasDerivAt_id y).const_mul 24).const_add 36).add ((hasDerivAt_pow 2 y).const_mul 7)
    |>.add (hasDerivAt_pow 3 y)).congr_deriv (by simp; ring)
  refine (((dP.log p.ne').sub ((((hasDerivAt_id y).const_sub 6).log q.ne').const_mul 2)).sub
   (hasDerivAt_id y)).congr_deriv ?_
  simp only [id_eq]
  have := p.ne'
  have := q.ne'
  field_simp
  simp only [hP]
  ring
 have m : MonotoneOn f (Ico 0 6) := by
  refine monotoneOn_of_hasDerivWithinAt_nonneg (f' := fun y => y^4 / (P y * (6-y))) (convex_Ico 0 6)
   (fun y hy => (d y hy).continuousAt.continuousWithinAt) (fun y hy => ?_) (fun y hy => ?_)
  ·exact (d y (interior_subset hy)).hasDerivWithinAt
  ·have h := interior_subset hy
   have := P0 y h.1
   have : 0 < 6 - y := by linarith [h.2]
   positivity
 have h := m (left_mem_Ico.2 (by norm_num)) ⟨x0, x6⟩ x0
 have f0 : f 0 = 0 := by
  simp only [hf, hP]
  rw [show (36:ℝ) + 24*0 + 7*0^2 + 0^3 = 6^2 by norm_num, log_pow, sub_zero, sub_zero]
  push_cast; ring
 rw [f0] at h
 simp only [hf] at h
 have q : 0 < 6 - x := by linarith
 have p := P0 x x0
 have e : exp x * (6-x)^2 ≤ P x := by
  have := exp_le_exp.2 (show x + 2 * log (6-x) ≤ log (P x) by linarith)
  rwa [exp_add, exp_log p, two_mul, exp_add, exp_log q, ← sq] at this
 simp only [hP] at e
 nlinarith
lemma co_env {X t : ℝ} (X0 : 0 < X) (t0 : 0 ≤ t) (t6 : t ≤ 6) :
  (2 - t^2/18 + (1/3 + t/9) * X) * coD X ≤ X := by
 have e0 : 0 < exp X - 1 := by have := one_lt_exp_iff.2 X0; linarith
 have C0 : 0 ≤ 2 - t^2/18 + (1/3 + t/9) * X := by
  have := mul_nonneg t0 (sub_nonneg.2 t6)
  have : 0 ≤ (1/3 + t/9) * X := mul_nonneg (by linarith) X0.le
  nlinarith
 rcases le_or_gt 6 X with h | h
 ·
  refine (mul_le_of_le_one_right C0 (coD_le_one X0)).trans ?_
  have := mul_nonneg (show 0 ≤ 6 - t by linarith) (sub_nonneg.2 h)
  nlinarith [sq_nonneg (t - 6)]
 ·
  have q := co_quad X0.le h
  have l : 2 - t^2/18 + (1/3 + t/9) * X ≤ 2 + X/3 + X^2/18 := by nlinarith [sq_nonneg (X - t)]
  have e : coD X = (exp X - 1 - X) / (exp X - 1) := by
   unfold coD; rw [sub_div, div_self e0.ne']
  rw [e, mul_div_assoc', div_le_iff₀ e0]
  exact (mul_le_mul_of_nonneg_right l (by linarith [add_one_le_exp X])).trans q
theorem sqrt_bound {X : ℝ} (hX : 0 < X) : 1 - X / (Real.exp X - 1) ≤ Real.sqrt X / 2 := by
 have h := co_env hX (t := 3) (by norm_num) (by norm_num)
 change coD X ≤ _
 have s : 0 < √X := sqrt_pos.2 hX
 have e := sq_sqrt hX.le
 have a : 2 * √X ≤ 2 - 3^2/18 + (1/3 + 3/9) * X := by nlinarith [sq_nonneg (√X - 3/2)]
 have := (mul_le_mul_of_nonneg_right a (coD_nonneg hX)).trans h
 nlinarith
theorem Dst_pos {α β : ℝ} (hb : -1 < β) (h0 : β ≤ 0) (h1 : α < 1) (h3 : 1 / 2 < α - β) : 0 < Dst α β := by
 unfold Dst
 set r := (α - β) / 2 with hr
 have r0 : 0 < r := by rw [hr]; linarith
 have r1 : r < 1 := by rw [hr]; linarith
 have b0 : 0 ≤ -β := by linarith
 have a : 0 < (1 + β) * r := mul_pos (by linarith) r0
 have b : 0 ≤ -β * r^2 / ((1 - β) * (1 + r)) :=
  div_nonneg (mul_nonneg b0 (sq_nonneg _)) (mul_nonneg (by linarith) (by linarith))
 have c : 0 ≤ -β * (1 + β / 2) * min (1 - r) (r^2 / (1 - r)) :=
  mul_nonneg (mul_nonneg b0 (by linarith)) (le_min (by linarith) (div_nonneg (sq_nonneg _) (by linarith)))
 linarith
theorem Fa_nonneg {α : ℝ} (h0 : 0 ≤ α) (h1 : α < 1) : 0 ≤ Fa α := by
 unfold Fa
 refine mul_nonneg h0 ?_
 have a : (1 - α) * (1 + α/2) ≤ 1 := by nlinarith
 have b : (1 - α^2) * (1 + α/3) ≤ 4/3 := by
  have := mul_le_mul (show 1 - α^2 ≤ 1 by nlinarith) (show 1 + α/3 ≤ 4/3 by linarith) (by linarith) zero_le_one
  linarith
 linarith
theorem K0_le {α : ℝ} (h0 : 0 ≤ α) (h1 : α < 1) : Real.Gamma (2 - α) * kst α ≤ K1 α := by
 have s := co_S h0 h1
 unfold kst K1
 set S := ∑' j : ℕ, 1 / (((j:ℝ) + 1) * ((j:ℝ) + 1 + (1 - α)))
 have n0 : 0 < 1 - α := by linarith
 have G := (Gamma_pos_of_pos n0).ne'
 have e : Gamma (2 - α) = (1 - α) * Gamma (1 - α) := by
  rw [show (2:ℝ) - α = (1 - α) + 1 by ring, Gamma_add_one n0.ne']
 have e2 : Gamma (2 - α) * (((1 + α) * (1 / (1 - α) - (1 - α) * S) + α) / Gamma (1 - α))
   = 2 - (1-α)^2 * (1 + (1+α) * S) := by
  rw [e]
  have := n0.ne'
  field_simp
  ring
 rw [e2]
 have d : (0:ℝ) < 3 - α := by linarith
 have k : (6 + 2 * α) / (3 - α) ≤ 1 + (1+α) * S := by
  have := mul_le_mul_of_nonneg_left s (show 0 ≤ 1 + α by linarith)
  refine le_trans (le_of_eq ?_) (add_le_add le_rfl this)
  field_simp
  ring
 have := mul_le_mul_of_nonneg_left k (sq_nonneg (1 - α))
 rw [mul_div_assoc]
 linarith
theorem scalar_neg {α β : ℝ} (hb : -1 < β) (ha : α < 0) (h3 : 1 / 2 < α - β) :
    137/250 * (1 - α ^ 2) ^ 2 < 4 * Real.Gamma (2 - α) * Dst α β := by
 obtain ⟨δ, rfl⟩ : ∃ δ, α = -δ := ⟨-α, by ring⟩
 obtain ⟨d, rfl⟩ : ∃ d, β = -δ - d := ⟨-δ - β, by ring⟩
 have δ0 : 0 < δ := by linarith
 have d0 : 1/2 < d := by linarith
 have bd : d + δ < 1 := by linarith
 have δ1 : δ < 1/2 := by linarith
 have D : 19/30 - 11 * δ / 15 ≤ 4 * Dst (-δ) (-δ - d) := by
  have m : min (1 - d/2) ((d/2)^2 / (1 - d/2)) = (d/2)^2 / (1 - d/2) := by
   refine min_eq_right ?_
   rw [div_le_iff₀ (by linarith), sq]
   exact mul_self_le_mul_self (by linarith) (by linarith)
  unfold Dst
  rw [show (-δ - (-δ - d)) / 2 = d/2 by ring, m, show -(-δ - d) = d + δ by ring,
   show 1 - (-δ - d) = 1 + (d + δ) by ring, show 1 + (-δ - d) = 1 - (d + δ) by ring,
   show 1 + (-δ - d) / 2 = 1 - (d+δ)/2 by ring]
  set b := d + δ with hbb
  have b0 : 0 ≤ b := by rw [hbb]; linarith
  have c1 : b * d^2 / (4 * (2 + d)) ≤ b * (d/2)^2 / ((1 + b) * (1 + d/2)) := by
   rw [show b * (d/2)^2 / ((1 + b) * (1 + d/2)) = b * d^2 / (2 * (1+b) * (2 + d)) by
    field_simp]
   exact div_le_div_of_nonneg_left (mul_nonneg b0 (sq_nonneg _)) (mul_pos (by linarith) (by linarith))
    (mul_le_mul_of_nonneg_right (by linarith) (by linarith))
  have c2 : b * d^2 / (4 * (2 - d)) ≤ b * (1 - b/2) * ((d/2)^2 / (1 - d/2)) := by
   rw [show b * (1 - b/2) * ((d/2)^2 / (1 - d/2)) = b * d^2 / (4 * (2 - d)) * (2 - b) by
    have : (2:ℝ) - d ≠ 0 := by linarith
    have : (1:ℝ) - d/2 ≠ 0 := by linarith
    field_simp
    ring]
   exact le_mul_of_one_le_right (div_nonneg (mul_nonneg b0 (sq_nonneg _)) (by linarith)) (by linarith)
  have c3 : 19/30 - 11 * δ / 15 ≤ 2 * d * (1 - b) + 4 * (b * d^2 / (4 * (2 + d)) + b * d^2 / (4 * (2 - d))) := by
   have p : 0 < 4 - d^2 := by nlinarith
   have e : 4 * (b * d^2 / (4 * (2 + d)) + b * d^2 / (4 * (2 - d))) = 4 * b * d^2 / (4 - d^2) := by
    have : (2:ℝ) - d ≠ 0 := by linarith
    have : (2:ℝ) + d ≠ 0 := by linarith
    have := p.ne'
    field_simp
    ring
   rw [e, ← sub_le_iff_le_add', le_div_iff₀ p, hbb]
   have x : 0 ≤ d - 1/2 := by linarith
   have y : 0 ≤ 1 - d - δ := by linarith
   nlinarith [mul_nonneg x y, mul_nonneg x δ0.le, mul_nonneg (mul_nonneg x y) x, mul_nonneg (mul_nonneg x x) δ0.le,
    mul_nonneg (mul_nonneg x y) δ0.le, pow_nonneg x 3, mul_nonneg x x]
  linarith
 have G : 1 + 0.42 * δ ≤ Gamma (2 - -δ) := by
  have g := co_gamma
  have d2 : HasDerivAt (fun x => log (Gamma x)) (1 - eulerMascheroniConstant) 2 := by
   have h := hasDerivAt_Gamma_nat 1
   norm_num at h
   have h' := h.log (by rw [Gamma_two]; norm_num)
   rw [Gamma_two, div_one] at h'
   exact h'.congr_deriv (by ring)
  have t := co_tan convexOn_log_Gamma (show (0:ℝ) < 2 by norm_num) (show 0 < 2 - -δ by linarith) d2
  simp only [Function.comp_apply, Gamma_two, log_one, zero_add] at t
  have := exp_le_exp.2 t
  rw [exp_log (Gamma_pos_of_pos (by linarith))] at this
  refine le_trans ?_ this
  refine le_trans ?_ (add_one_le_exp _)
  have := mul_le_mul_of_nonneg_right (show 0.42 ≤ 1 - eulerMascheroniConstant by linarith [g.2]) δ0.le
  linarith
 have p : 137/250 * (1 - δ^2)^2 < (1 + 0.42 * δ) * (19/30 - 11 * δ / 15) := by
  have h4 : δ^4 ≤ δ^2/4 := by
   have := mul_le_mul_of_nonneg_left (show δ^2 ≤ 1/4 by nlinarith) (sq_nonneg δ)
   nlinarith
  nlinarith [sq_nonneg (δ - 0.36)]
 rw [neg_sq]
 refine p.trans_le ?_
 have := mul_le_mul G D (by linarith) (Gamma_pos_of_pos (by linarith)).le
 linarith
lemma co_Gn {n : ℝ} (n0 : 0 ≤ n) : exp (-0.58*n) ≤ Gamma (1 + n) := by
 have g := co_gamma
 have d1 : HasDerivAt (fun x => log (Gamma x)) (-eulerMascheroniConstant) 1 := by
  simpa using hasDerivAt_Gamma_one.log (by rw [Gamma_one]; norm_num)
 have t := co_tan convexOn_log_Gamma (show (0:ℝ) < 1 by norm_num) (show 0 < 1 + n by linarith) d1
 simp only [Function.comp_apply, Gamma_one, log_one, zero_add, add_sub_cancel_left] at t
 have := exp_le_exp.2 (show -0.58*n ≤ log (Gamma (1+n)) by
  have := mul_le_mul_of_nonneg_right (show eulerMascheroniConstant ≤ 0.58 by linarith [g.2]) n0
  linarith)
 rwa [exp_log (Gamma_pos_of_pos (by linarith))] at this
lemma co_bern {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
  0 ≤ y^10 ∧ 0 ≤ x*y^9 ∧ 0 ≤ x^2*y^8 ∧ 0 ≤ x^3*y^7 ∧ 0 ≤ x^4*y^6 ∧ 0 ≤ x^5*y^5 ∧ 0 ≤ x^6*y^4 ∧
  0 ≤ x^7*y^3 ∧ 0 ≤ x^8*y^2 ∧ 0 ≤ x^9*y ∧ 0 ≤ x^10 := by
 refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> positivity
def coP (g T R E u v Ju Jv a : ℝ) : ℝ :=
 (v-u)*Ju*Jv*(4*g*(3-a)*T)*g - ((v-a)*Jv+(a-u)*Ju) *
  (4*g*(2*(3-a)-(1-a)^2*(6+2*a))*T + (1-a^2)^2*(1+2/25*(1-a)^2)*R*(3-a) + 4*g*(3-a)*T*E)
def coG (a : ℝ) : ℝ := 1 - 0.58 * (1-a) + 0.74 * (1-a)^2
lemma cP1 {a : ℝ} (h0 : 0 ≤ a) (h1 : a ≤ 0.2) :
  0 < coP 0.884 (1+a) 2.67 (Fa a / 3) 0 0.2 1 1.388 a := by
 obtain ⟨b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10⟩ := co_bern (sub_nonneg.2 h0) (sub_nonneg.2 h1)
 unfold coP Fa
 linarith
lemma cP2 {a : ℝ} (h0 : 0 ≤ a) (h1 : a ≤ 0.2) :
  0 < coP 0.884 1 (0.6*(3+a)) (Fa a / 3) 0 0.2 1 1.388 a := by
 obtain ⟨b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10⟩ := co_bern (sub_nonneg.2 h0) (sub_nonneg.2 h1)
 unfold coP Fa
 linarith
lemma cP3 {a : ℝ} (h0 : 0.2 ≤ a) (h1 : a ≤ 0.4) :
  0 < coP 0.884 (1+a) 2.67 (Fa a / 3) 0.2 0.4 1.388 1.809 a := by
 obtain ⟨b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10⟩ := co_bern (sub_nonneg.2 h0) (sub_nonneg.2 h1)
 unfold coP Fa
 linarith
lemma cP4 {a : ℝ} (h0 : 0.2 ≤ a) (h1 : a ≤ 0.4) :
  0 < coP 0.884 1 (0.6*(3+a)) (Fa a / 3) 0.2 0.4 1.388 1.809 a := by
 obtain ⟨b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10⟩ := co_bern (sub_nonneg.2 h0) (sub_nonneg.2 h1)
 unfold coP Fa
 linarith
lemma cP5 {a : ℝ} (h0 : 0.4 ≤ a) (h1 : a ≤ 0.6) :
  0 < coP 0.884 1 (0.6*(3+a)) (Fa a / 3) 0.4 0.6 1.809 2.188 a := by
 obtain ⟨b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10⟩ := co_bern (sub_nonneg.2 h0) (sub_nonneg.2 h1)
 unfold coP Fa
 linarith
lemma cP6 {a : ℝ} (h0 : 0.6 ≤ a) (h1 : a ≤ 0.7) :
  0 < coP 0.884 1 (0.6*(3+a)) (Fa a / 3) 0.6 0.7 2.188 2.323 a := by
 obtain ⟨b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10⟩ := co_bern (sub_nonneg.2 h0) (sub_nonneg.2 h1)
 unfold coP Fa
 linarith
lemma cP7 {a : ℝ} (h0 : 0.7 ≤ a) (h1 : a ≤ 0.75) :
  0 < coP (coG a) 1 (0.6*(3+a)) (Fa a / 3) 0.7 0.75 2.323 2.366 a := by
 obtain ⟨b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10⟩ := co_bern (sub_nonneg.2 h0) (sub_nonneg.2 h1)
 unfold coP coG Fa
 linarith
lemma cP8 {a : ℝ} (h0 : 0.75 ≤ a) (h1 : a ≤ 0.8) :
  0 < coP (coG a) 1 ((3+a)*(1-1.6*(1-a))) (Fa a / 3) 0.75 0.8 2.366 2.387 a := by
 obtain ⟨b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10⟩ := co_bern (sub_nonneg.2 h0) (sub_nonneg.2 h1)
 unfold coP coG Fa
 linarith
lemma cP9 {a : ℝ} (h0 : 0.8 ≤ a) (h1 : a ≤ 0.9) :
  0 < coP (coG a) 1 ((3+a)*(1-1.6*(1-a))) 0.21 0.8 0.9 2.387 2.335 a := by
 obtain ⟨b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10⟩ := co_bern (sub_nonneg.2 h0) (sub_nonneg.2 h1)
 unfold coP coG
 linarith
lemma cP10 {a : ℝ} (h0 : 0.8 ≤ a) (h1 : a ≤ 1) :
  (4*coG a*(2*(3-a)-(1-a)^2*(6+2*a))*1 + (1-a^2)^2*(1+2/25*(1-a)^2)*((3+a)*(1-1.6*(1-a)))*(3-a))
   ≤ 2 * (4 * coG a * (3-a) * 1) := by
 obtain ⟨b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10⟩ := co_bern (sub_nonneg.2 h0) (sub_nonneg.2 h1)
 unfold coG
 linarith
lemma co_knot {X t J u : ℝ} (m k : ℕ) (X0 : 0 < X) (t0 : 0 ≤ t) (t6 : t ≤ 6) (J0 : 0 ≤ J)
  (hk : k ≠ 0) (hu : u * k = m) (u0 : 0 < u) (u1 : u < 1) (C0 : 0 < 2 - t^2/18)
  (h : J^k * u^m * (1-u)^(k-m) ≤ (2 - t^2/18)^m * (1/3 + t/9)^(k-m)) : J * coD X ≤ X ^ u := by
 have env := co_env X0 t0 t6
 have L0 : 0 < 1/3 + t/9 := by linarith
 generalize 2 - t^2/18 = C at C0 h env
 generalize 1/3 + t/9 = L at L0 h env
 have v0 : 0 < 1 - u := by linarith
 have k0 : (0:ℝ) < k := by positivity
 have mk : m ≤ k := by
  have : (m:ℝ) ≤ k := by rw [← hu]; nlinarith
  exact_mod_cast this
 have am := geom_mean_le_arith_mean2_weighted u0.le v0.le (div_pos C0 u0).le
  (div_pos (mul_pos L0 X0) v0).le (by ring)
 rw [mul_div_cancel₀ _ u0.ne', mul_div_cancel₀ _ v0.ne', show L * X / (1-u) = L / (1-u) * X by ring,
  mul_rpow (div_pos L0 v0).le X0.le, ← mul_assoc] at am
 have P0 : 0 ≤ (C/u)^u * (L/(1-u))^(1-u) :=
  mul_nonneg (rpow_nonneg (div_pos C0 u0).le _) (rpow_nonneg (div_pos L0 v0).le _)
 have JP : J ≤ (C/u)^u * (L/(1-u))^(1-u) := by
  refine (pow_le_pow_iff_left₀ J0 P0 hk).1 ?_
  have e : ((C/u)^u * (L/(1-u))^(1-u))^k = (C/u)^m * (L/(1-u))^(k-m) := by
   rw [mul_pow, ← rpow_mul_natCast (div_pos C0 u0).le, ← rpow_mul_natCast (div_pos L0 v0).le, hu,
    show (1-u) * (k:ℝ) = ((k-m : ℕ) : ℝ) by rw [Nat.cast_sub mk, ← hu]; ring, rpow_natCast, rpow_natCast]
  rw [e, div_pow, div_pow, div_mul_div_comm, le_div_iff₀ (mul_pos (pow_pos u0 _) (pow_pos v0 _)), ← mul_assoc]
  exact h
 have D0 := coD_nonneg X0
 have Xv : 0 < X^(1-u) := rpow_pos_of_pos X0 _
 have e : X^u * X^(1-u) = X := by rw [← rpow_add X0, add_sub_cancel, rpow_one]
 refine le_of_mul_le_mul_right ?_ Xv
 rw [e]
 refine le_trans ?_ env
 rw [mul_right_comm]
 exact mul_le_mul_of_nonneg_right ((mul_le_mul_of_nonneg_right JP Xv.le).trans am) D0
lemma co_k2 {X : ℝ} (X0 : 0 < X) : 1.388 * coD X ≤ X ^ (0.2:ℝ) :=
 co_knot (t := 4.375) 1 5 X0 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  (by norm_num) (by norm_num) (by norm_num) (by norm_num)
lemma co_k4 {X : ℝ} (X0 : 0 < X) : 1.809 * coD X ≤ X ^ (0.4:ℝ) :=
 co_knot (t := 3.125) 2 5 X0 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  (by norm_num) (by norm_num) (by norm_num) (by norm_num)
lemma co_k6 {X : ℝ} (X0 : 0 < X) : 2.188 * coD X ≤ X ^ (0.6:ℝ) :=
 co_knot (t := 2.125) 3 5 X0 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  (by norm_num) (by norm_num) (by norm_num) (by norm_num)
lemma co_k7 {X : ℝ} (X0 : 0 < X) : 2.323 * coD X ≤ X ^ (0.7:ℝ) :=
 co_knot (t := 1.625) 7 10 X0 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  (by norm_num) (by norm_num) (by norm_num) (by norm_num)
lemma co_k75 {X : ℝ} (X0 : 0 < X) : 2.366 * coD X ≤ X ^ (0.75:ℝ) :=
 co_knot (t := 1.375) 3 4 X0 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  (by norm_num) (by norm_num) (by norm_num) (by norm_num)
lemma co_k8 {X : ℝ} (X0 : 0 < X) : 2.387 * coD X ≤ X ^ (0.8:ℝ) :=
 co_knot (t := 1.125) 4 5 X0 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  (by norm_num) (by norm_num) (by norm_num) (by norm_num)
lemma co_k9 {X : ℝ} (X0 : 0 < X) : 2.335 * coD X ≤ X ^ (0.9:ℝ) :=
 co_knot (t := 0.5) 9 10 X0 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  (by norm_num) (by norm_num) (by norm_num) (by norm_num)
lemma co_row {u v Ju Jv α g T R E : ℝ} (uv : u < v) (Ju0 : 0 < Ju) (Jv0 : 0 < Jv)
  (hu : ∀ X : ℝ, 0 < X → Ju * coD X ≤ X ^ u) (hv : ∀ X : ℝ, 0 < X → Jv * coD X ≤ X ^ v)
  (ha : u ≤ α) (hb : α ≤ v) (g0 : 0 < g) (gG : g ≤ Gamma (2 - α)) (α1 : α < 1) (T0 : 0 < T)
  (R0 : 0 ≤ R) (p : 0 < coP g T R E u v Ju Jv α) :
  ∃ Z : ℝ, 0 < Z ∧ (∀ X, 0 < X → coD X ≤ Z * X ^ α) ∧
   K1 α + (1-α^2)^2 * (1+2/25*(1-α)^2) * (R/T) / (4 * Gamma (2 - α)) + E < Gamma (2 - α) / Z := by
 have vu : 0 < v - u := by linarith
 obtain ⟨l, hl⟩ : ∃ l, l = (α - u) / (v - u) := ⟨_, rfl⟩
 have l0 : 0 ≤ l := by rw [hl]; exact div_nonneg (by linarith) vu.le
 have l1 : 0 ≤ 1 - l := by rw [hl, sub_nonneg, div_le_one vu]; linarith
 obtain ⟨Z, hZ⟩ : ∃ Z, Z = (1-l) * Ju⁻¹ + l * Jv⁻¹ := ⟨_, rfl⟩
 have Z0 : 0 < Z := by
  have a := inv_pos.2 Ju0
  have b := inv_pos.2 Jv0
  rcases l0.lt_or_eq with h | h
  ·rw [hZ]; exact add_pos_of_nonneg_of_pos (mul_nonneg l1 a.le) (mul_pos h b)
  ·rw [hZ, ← h]; simpa using a
 refine ⟨Z, Z0, fun X X0 => ?_, ?_⟩
 ·
  have D0 := coD_nonneg X0
  have A : coD X ≤ Ju⁻¹ * X^u := by
   rw [inv_mul_eq_div, le_div_iff₀ Ju0, mul_comm]; exact hu X X0
  have B : coD X ≤ Jv⁻¹ * X^v := by
   rw [inv_mul_eq_div, le_div_iff₀ Jv0, mul_comm]; exact hv X X0
  have h := mul_le_mul (rpow_le_rpow D0 A l1) (rpow_le_rpow D0 B l0) (rpow_nonneg D0 _)
   (rpow_nonneg (mul_nonneg (inv_nonneg.2 Ju0.le) (rpow_nonneg X0.le _)) _)
  rw [← rpow_add' D0 (by norm_num), sub_add_cancel, rpow_one,
   mul_rpow (inv_nonneg.2 Ju0.le) (rpow_nonneg X0.le _),
   mul_rpow (inv_nonneg.2 Jv0.le) (rpow_nonneg X0.le _), mul_mul_mul_comm, ← rpow_mul X0.le,
   ← rpow_mul X0.le, ← rpow_add X0,
   show u * (1-l) + v * l = α by rw [hl]; field_simp; ring] at h
  rw [hZ]
  refine h.trans (mul_le_mul_of_nonneg_right ?_ (rpow_nonneg X0.le _))
  exact geom_mean_le_arith_mean2_weighted l1 l0 (inv_nonneg.2 Ju0.le) (inv_nonneg.2 Jv0.le) (by ring)
 ·
  obtain ⟨N, hN⟩ : ∃ N, N = (1-α^2)^2 * (1+2/25*(1-α)^2) := ⟨_, rfl⟩
  have N0 : 0 ≤ N := by rw [hN]; exact mul_nonneg (sq_nonneg _) (by positivity)
  rw [← hN]
  have G0 : 0 < Gamma (2 - α) := g0.trans_le gG
  have mono : N * (R/T) / (4 * Gamma (2 - α)) ≤ N * (R/T) / (4 * g) :=
   div_le_div_of_nonneg_left (mul_nonneg N0 (div_nonneg R0 T0.le)) (by linarith) (by linarith)
  have d : (0:ℝ) < 3 - α := by linarith
  have key : (K1 α + N * (R/T) / (4 * g) + E) * Z < g := by
   have e : g - (K1 α + N * (R/T) / (4 * g) + E) * Z
     = coP g T R E u v Ju Jv α / ((v-u)*Ju*Jv*(4*g*(3-α)*T)) := by
    have := vu.ne'
    have := Ju0.ne'
    have := Jv0.ne'
    have := g0.ne'
    have := T0.ne'
    have := d.ne'
    rw [hZ, hl, hN]
    unfold coP K1
    field_simp
    ring
   have := div_pos p (show 0 < (v-u)*Ju*Jv*(4*g*(3-α)*T) from
    mul_pos (mul_pos (mul_pos vu Ju0) Jv0) (mul_pos (mul_pos (by linarith) d) T0))
   linarith
  rw [lt_div_iff₀ Z0]
  refine lt_of_le_of_lt (mul_le_mul_of_nonneg_right ?_ Z0.le) (key.trans_le gG)
  linarith
def coJ (α : ℝ) : ℝ := max (2.67/(1+α)) (max (0.6*(3+α)) ((3+α)*(1-1.6*(1-α))))
lemma co_14 {α β : ℝ} (hb : -1 < β) (h0 : β ≤ 0) (ha : 0 ≤ α) (h1 : α < 1) (h3 : 1 / 2 < α - β) :
  R0 α β ≤ coJ α * Dst α β := by
 have D0 := Dst_pos hb h0 h1 h3
 obtain ⟨b, rfl⟩ : ∃ b, β = -b := ⟨-β, by ring⟩
 have b0 : 0 ≤ b := by linarith
 have b1 : b < 1 := by linarith
 have a1 : (0:ℝ) < 1 + α := by linarith
 obtain ⟨d, hd⟩ : ∃ d, d = α - -b := ⟨_, rfl⟩
 obtain ⟨r, hr⟩ : ∃ r, r = d / 2 := ⟨_, rfl⟩
 have eD : Dst α (-b) = (1-b) * r + b * r^2 / ((1+b) * (1+r))
   + b * (1-b/2) * min (1-r) (r^2/(1-r)) := by
  unfold Dst
  rw [← hd, ← hr, neg_neg, sub_neg_eq_add, show 1 + -b = 1 - b by ring,
   show 1 + -b/2 = 1 - b/2 by ring]
 unfold R0
 rw [← hd]
 split_ifs with c
 ·
  have r1 : r < 1/2 := by rw [hr]; linarith
  have r0 : 0 < r := by rw [hr]; linarith
  have m : min (1-r) (r^2/(1-r)) = r^2/(1-r) := by
   refine min_eq_right ?_
   rw [div_le_iff₀ (by linarith), sq]
   exact mul_self_le_mul_self r0.le (by linarith)
  have D1 : (1 + α)/6 + (d - 1/2)/4 ≤ Dst α (-b) := by
   have bd : b ≤ d := by rw [hd]; linarith
   have p : b * r * (d/6) ≤ b * r^2 / ((1+b) * (1+r)) := by
    rw [show b * r^2 / ((1+b) * (1+r)) = b * r * (r / ((1+b) * (1+r))) by ring]
    refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg b0 r0.le)
    rw [le_div_iff₀ (mul_pos (by linarith) (by linarith)), hr]
    have : (1+b) * (1+d/2) ≤ 3 := by
     have := mul_le_mul (show 1 + b ≤ 2 by linarith) (show 1 + d/2 ≤ 3/2 by linarith)
      (by linarith) (by norm_num : (0:ℝ) ≤ 2)
     linarith
    have := mul_le_mul_of_nonneg_left this (show 0 ≤ d/6 by linarith)
    linarith
   have q : b * r * (d/2) ≤ b * (1-b/2) * (r^2/(1-r)) := by
    rw [show b * (1-b/2) * (r^2/(1-r)) = b * r * ((1-b/2) * r / (1-r)) by ring]
    refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg b0 r0.le)
    rw [le_div_iff₀ (by linarith), hr]
    nlinarith [mul_nonneg (sub_nonneg.2 bd) (show 0 ≤ d by linarith)]
   have s : (1+α)/3 + (d - 1/2)/2 ≤ d * (1 - b + 2*b*d/3) := by
    have e : b = d - α := by rw [hd]; ring
    have x : 0 ≤ d - 1/2 := by linarith
    have y : 0 ≤ 1 - d := by linarith
    rw [e]
    nlinarith [mul_nonneg ha (mul_nonneg x y), mul_nonneg x y, mul_nonneg x (sq_nonneg (d - 1/2)),
     mul_nonneg x x]
   rw [eD, m]
   have : d * (1 - b + 2*b*d/3) = 2 * ((1-b) * r + b * r * (d/6) + b * r * (d/2)) := by rw [hr]; ring
   linarith
  have R : √π / (4 * Gamma (d + 1/2)) ≤ 0.444 * (1 + 0.75 * (d - 1/2)) := by
   have G0 : 0 < Gamma (d + 1/2) := Gamma_pos_of_pos (by linarith)
   obtain ⟨y, hy⟩ : ∃ y, y = d - 1/2 := ⟨_, rfl⟩
   rw [← hy]
   have y0 : 0 ≤ y := by rw [hy]; linarith
   have y1 : y ≤ 1/2 := by rw [hy]; linarith
   have G1 : exp (-(0.58*y)) ≤ Gamma (d + 1/2) := by
    have := co_Gn y0
    rwa [show 1 + y = d + 1/2 by rw [hy]; ring, neg_mul] at this
   have E : exp (0.58*y) ≤ 1 + 0.75*y := by
    have x1 : |0.58*y| ≤ 1 := by rw [abs_of_nonneg (by linarith)]; linarith
    have := (abs_le.1 (abs_exp_sub_one_sub_id_le x1)).2
    nlinarith [mul_le_mul_of_nonneg_left y1 y0]
   have sp : √π ≤ 1.776 := by
    rw [sqrt_le_left (by norm_num)]
    have := pi_lt_d4
    norm_num at this ⊢
    linarith
   have one : 1 ≤ Gamma (d+1/2) * (1 + 0.75*y) := by
    have := mul_le_mul G1 E (exp_pos _).le G0.le
    rwa [← exp_add, neg_add_cancel, exp_zero] at this
   rw [div_le_iff₀ (by positivity)]
   linarith
  have J : 2.67/(1+α) ≤ coJ α := le_max_left _ _
  refine R.trans (le_trans ?_ (mul_le_mul_of_nonneg_right J D0.le))
  rw [div_mul_eq_mul_div, le_div_iff₀ a1]
  have := mul_nonneg (show 0 ≤ d - 1/2 by linarith) (show 0 ≤ 1 - α by linarith)
  linarith
 ·
  rw [not_lt] at c
  have r0 : 1/2 ≤ r := by rw [hr]; linarith
  have r1 : r < 1 := by rw [hr]; linarith
  have r2 : r ≤ (1+α)/2 := by rw [hr, hd]; linarith
  have m : min (1-r) (r^2/(1-r)) = 1 - r := by
   refine min_eq_left ?_
   rw [le_div_iff₀ (by linarith), ← sq]
   exact pow_le_pow_left₀ (by linarith) (by linarith) 2
  have a3 : (0:ℝ) < 3 + α := by linarith
  have D1 : 1/(3+α) ≤ Dst α (-b) := by
   have p : b * r^2 / (2 * (1+r)) ≤ b * r^2 / ((1+b) * (1+r)) :=
    div_le_div_of_nonneg_left (mul_nonneg b0 (sq_nonneg _)) (mul_pos (by linarith) (by linarith))
     (mul_le_mul_of_nonneg_right (by linarith) (by linarith))
   have q : b/2 * (1-r) ≤ b * (1-b/2) * (1-r) := by
    refine mul_le_mul_of_nonneg_right ?_ (by linarith)
    have := mul_le_mul_of_nonneg_left (show 1/2 ≤ 1 - b/2 by linarith) b0
    linarith
   have e : b * r^2 / (2 * (1+r)) + b/2 * (1-r) = b * (1 / (2 * (1+r))) := by
    have : (1:ℝ) + r ≠ 0 := by linarith
    field_simp
    ring
   have i1 : 1/(3+α) ≤ 1 / (2 * (1+r)) := one_div_le_one_div_of_le (by linarith) (by linarith)
   have i2 : 1/(3+α) ≤ r := le_trans (by rw [div_le_iff₀ a3]; linarith) r0
   have w := add_le_add (mul_le_mul_of_nonneg_left i2 (show 0 ≤ 1 - b by linarith))
    (mul_le_mul_of_nonneg_left i1 b0)
   rw [eD, m]
   linarith
  have J : (3+α) * max (3/5) (1 - 8/5 * (1-α)) ≤ coJ α := by
   refine le_trans (le_of_eq ?_) (le_max_right _ _)
   rw [mul_max_of_nonneg _ _ a3.le]
   congr 1 <;> ring
  refine le_trans ?_ (mul_le_mul_of_nonneg_right J D0.le)
  have := mul_le_mul_of_nonneg_left D1 (mul_nonneg a3.le
   (le_trans (by norm_num : (0:ℝ) ≤ 3/5) (le_max_left _ (1 - 8/5 * (1-α)))))
  refine le_trans (le_of_eq ?_) this
  field_simp
def coB (α : ℝ) : ℝ := K1 α + (1-α^2)^2 * (1+2/25*(1-α)^2) * coJ α / (4 * Gamma (2 - α))
def coGood (α E : ℝ) : Prop :=
 ∃ Z : ℝ, 0 < Z ∧ (∀ X, 0 < X → coD X ≤ Z * X ^ α) ∧ coB α + E < Gamma (2 - α) / Z
lemma co_g9 {α : ℝ} (h0 : 0.7 ≤ α) (h1 : α < 1) : coG α ≤ Gamma (2 - α) ∧ 0 < coG α := by
 refine ⟨?_, by unfold coG; nlinarith⟩
 have := co_G1n (n := 1 - α) (by linarith) (by linarith)
 rwa [show 1 + (1 - α) = 2 - α by ring] at this
lemma co_J3 {α : ℝ} (h : 0.75 ≤ α) : coJ α = (3+α)*(1-1.6*(1-α)) := by
 have a : 0.6*(3+α) ≤ (3+α)*(1-1.6*(1-α)) := by
  have := mul_le_mul_of_nonneg_left (show 0.6 ≤ 1-1.6*(1-α) by linarith) (show 0 ≤ 3+α by linarith)
  linarith
 unfold coJ
 rw [max_eq_right a, max_eq_right (le_trans ?_ a)]
 rw [div_le_iff₀ (by linarith)]
 nlinarith
lemma co_17 {α : ℝ} (h0 : 0 ≤ α) (h1 : α ≤ 0.8) : coGood α (Fa α / 3) := by
 have α1 : α < 1 := by linarith
 have g1 : (0.884:ℝ) ≤ Gamma (2 - α) := by
  have := gamma_low (u := 2 - α) (by linarith) (by linarith)
  norm_num at this ⊢; linarith
 have a1 : (0:ℝ) < 1 + α := by linarith
 have R2 : (0:ℝ) ≤ 0.6*(3+α) := by linarith
 have k0 : ∀ X : ℝ, 0 < X → 1 * coD X ≤ X ^ (0:ℝ) := fun X X0 => by
  rw [rpow_zero, one_mul]; exact coD_le_one X0
 have J2 : α ≤ 0.75 → coJ α = max (2.67/(1+α)) (0.6*(3+α)) := fun h => by
  unfold coJ
  rw [max_eq_left (a := 0.6*(3+α))]
  have := mul_le_mul_of_nonneg_left (show 1-1.6*(1-α) ≤ 0.6 by linarith) (show 0 ≤ 3+α by linarith)
  linarith
 have J1 : 0.4 ≤ α → α ≤ 0.75 → coJ α = 0.6*(3+α) := fun h h' => by
  rw [J2 h', max_eq_right]
  rw [div_le_iff₀ a1]
  nlinarith
 unfold coGood coB
 rcases le_total α 0.4 with a | a
 ·
  rw [J2 (by linarith)]
  rcases le_total α 0.2 with b | b
  ·
   rcases max_cases (2.67/(1+α)) (0.6*(3+α)) with ⟨e, -⟩ | ⟨e, -⟩
   ·
    rw [e]
    exact co_row (by norm_num) one_pos (by norm_num) k0 (fun X => co_k2) h0 b (by norm_num) g1 α1 a1
     (by norm_num) (cP1 h0 b)
   ·
    rw [e, ← div_one (0.6*(3+α))]
    exact co_row (by norm_num) one_pos (by norm_num) k0 (fun X => co_k2) h0 b (by norm_num) g1 α1
     one_pos R2 (cP2 h0 b)
  ·
   rcases max_cases (2.67/(1+α)) (0.6*(3+α)) with ⟨e, -⟩ | ⟨e, -⟩
   ·
    rw [e]
    exact co_row (by norm_num) (by norm_num) (by norm_num) (fun X => co_k2) (fun X => co_k4) b a
     (by norm_num) g1 α1 a1 (by norm_num) (cP3 b a)
   ·
    rw [e, ← div_one (0.6*(3+α))]
    exact co_row (by norm_num) (by norm_num) (by norm_num) (fun X => co_k2) (fun X => co_k4) b a
     (by norm_num) g1 α1 one_pos R2 (cP4 b a)
 rcases le_total α 0.75 with b | b
 ·
  rw [J1 a b, ← div_one (0.6*(3+α))]
  rcases le_total α 0.6 with c | c
  ·exact co_row (by norm_num) (by norm_num) (by norm_num) (fun X => co_k4) (fun X => co_k6) a c
    (by norm_num) g1 α1 one_pos R2 (cP5 a c)
  rcases le_total α 0.7 with d | d
  ·exact co_row (by norm_num) (by norm_num) (by norm_num) (fun X => co_k6) (fun X => co_k7) c d
    (by norm_num) g1 α1 one_pos R2 (cP6 c d)
  ·
   have g := co_g9 d α1
   exact co_row (by norm_num) (by norm_num) (by norm_num) (fun X => co_k7) (fun X => co_k75) d b
    g.2 g.1 α1 one_pos R2 (cP7 d b)
 ·
  have g := co_g9 (show 0.7 ≤ α by linarith) α1
  have R3 : 0 ≤ (3+α)*(1-1.6*(1-α)) := mul_nonneg (by linarith) (by linarith)
  rw [co_J3 b, ← div_one ((3+α)*(1-1.6*(1-α)))]
  exact co_row (by norm_num) (by norm_num) (by norm_num) (fun X => co_k75) (fun X => co_k8) b h1
   g.2 g.1 α1 one_pos R3 (cP8 b h1)
lemma co_17b {α : ℝ} (h0 : 0.8 ≤ α) (h1 : α ≤ 0.9) : coGood α 0.21 := by
 have α1 : α < 1 := by linarith
 have g := co_g9 (show 0.7 ≤ α by linarith) α1
 have R3 : 0 ≤ (3+α)*(1-1.6*(1-α)) := mul_nonneg (by linarith) (by linarith)
 unfold coGood coB
 rw [co_J3 (by linarith), ← div_one ((3+α)*(1-1.6*(1-α)))]
 exact co_row (by norm_num) (by norm_num) (by norm_num) (fun X => co_k8) (fun X => co_k9) h0 h1
  g.2 g.1 α1 one_pos R3 (cP9 h0 h1)
lemma co_17c {α : ℝ} (h0 : 0.8 ≤ α) (h1 : α < 1) : coB α ≤ 2 := by
 have g := co_g9 (show 0.7 ≤ α by linarith) h1
 have p := cP10 h0 h1.le
 rw [← co_J3 (show 0.75 ≤ α by linarith)] at p
 have J0 : 0 ≤ coJ α := by
  rw [co_J3 (by linarith)]; exact mul_nonneg (by linarith) (by linarith)
 unfold coB
 obtain ⟨N, hN⟩ : ∃ N, N = (1-α^2)^2 * (1+2/25*(1-α)^2) := ⟨_, rfl⟩
 rw [← hN] at p ⊢
 have N0 : 0 ≤ N := by rw [hN]; exact mul_nonneg (sq_nonneg _) (by positivity)
 have d : (0:ℝ) < 3 - α := by linarith
 have m : N * coJ α / (4 * Gamma (2 - α)) ≤ N * coJ α / (4 * coG α) :=
  div_le_div_of_nonneg_left (mul_nonneg N0 J0) (by linarith [g.2]) (by linarith [g.1])
 have g0 := g.2
 have e : 2 - (K1 α + N * coJ α / (4 * coG α)) = (2 * (4 * coG α * (3-α) * 1)
   - (4*coG α*(2*(3-α)-(1-α)^2*(6+2*α))*1 + N * coJ α * (3-α))) / (4 * coG α * (3-α)) := by
  have := d.ne'
  have := g0.ne'
  unfold K1
  field_simp
 have : 0 ≤ 2 - (K1 α + N * coJ α / (4 * coG α)) := by
  rw [e]
  exact div_nonneg (by linarith) (mul_nonneg (by linarith) d.le)
 linarith
lemma co_A0 {l m : ℝ} (h : l ≤ m) (hm : m ≤ 1/2) : l/(2-l) ≤ m/(2-m) := by
 rw [div_le_div_iff₀ (by linarith) (by linarith)]
 linarith
lemma co_A0d {l m : ℝ} (h : l ≤ m) (hm : m ≤ 1/2) : m/(2-m) - l/(2-l) ≤ 8/9 * (m - l) := by
 have a : 0 < 2 - m := by linarith
 have b : 0 < 2 - l := by linarith
 have e : m/(2-m) - l/(2-l) = 2 * (m - l) / ((2-m) * (2-l)) := by
  have := a.ne'
  have := b.ne'
  field_simp
  ring
 rw [e, div_le_iff₀ (mul_pos a b)]
 have : 9/4 ≤ (2-m) * (2-l) := by
  have := mul_le_mul (show 3/2 ≤ 2-m by linarith) (show 3/2 ≤ 2-l by linarith) (by norm_num) a.le
  linarith
 have := mul_le_mul_of_nonneg_left this (show 0 ≤ m - l by linarith)
 linarith
lemma co_f {x y : ℝ} (x0 : 0 ≤ x) (h : x ≤ y) (y1 : y ≤ 1) :
  x/(1+x)^2 ≤ y/(1+y)^2 ∧ y/(1+y)^2 - x/(1+x)^2 ≤ (y - x) / (1+x)^2 ∧ y/(1+y)^2 ≤ 1/4 := by
 have y0 : 0 ≤ y := x0.trans h
 have a : 0 < (1+x)^2 := by positivity
 have b : 0 < (1+y)^2 := by positivity
 have e : y/(1+y)^2 - x/(1+x)^2 = (y-x) / (1+x)^2 * ((1 - x*y) / (1+y)^2) := by
  have : (1:ℝ) + x ≠ 0 := by linarith
  have : (1:ℝ) + y ≠ 0 := by linarith
  field_simp
  ring
 have xy : x * y ≤ 1 := mul_le_one₀ (h.trans y1) y0 y1
 have q0 : 0 ≤ (1 - x*y) / (1+y)^2 := div_nonneg (by linarith) b.le
 have q1 : (1 - x*y) / (1+y)^2 ≤ 1 := by
  rw [div_le_one b]; nlinarith [mul_nonneg x0 y0]
 have p : 0 ≤ (y-x) / (1+x)^2 := div_nonneg (by linarith) a.le
 refine ⟨?_, ?_, ?_⟩
 ·
  have := mul_nonneg p q0
  linarith
 ·rw [e]; exact mul_le_of_le_one_right p q1
 ·rw [div_le_iff₀ b]; nlinarith [sq_nonneg (1-y)]
lemma co_Th0 {n : ℝ} (n0 : 0.1 ≤ n) (n1 : n ≤ 0.2) :
  0.11 ≤ -0.58*n - n * log (6 * (3.2*n-0.1)) - (1-2*n) * log (1 - (3.2*n-0.1)) := by
 obtain ⟨f, hf⟩ : ∃ f : ℝ → ℝ, f = fun n => -0.58*n - n * log (6 * (3.2*n-0.1))
  - (1-2*n) * log (1 - (3.2*n-0.1)) := ⟨_, rfl⟩
 obtain ⟨f1, hf1⟩ : ∃ f1 : ℝ → ℝ, f1 = fun n => -0.58 - log (6 * (3.2*n-0.1)) - 3.2*n/(3.2*n-0.1)
  + 2 * log (1 - (3.2*n-0.1)) + 3.2*(1-2*n)/(1 - (3.2*n-0.1)) := ⟨_, rfl⟩
 have pos : ∀ x ∈ Icc (0.1:ℝ) 0.2, 0 < 3.2*x-0.1 ∧ 0 < 1 - (3.2*x-0.1) :=
  fun x hx => ⟨by linarith [hx.1], by linarith [hx.2]⟩
 have h0' : ∀ x : ℝ, HasDerivAt (fun n : ℝ => 3.2*n-0.1) 3.2 x := fun x => by
  simpa using ((hasDerivAt_id x).const_mul 3.2).sub_const 0.1
 have d1 : ∀ x ∈ Icc (0.1:ℝ) 0.2, HasDerivAt f (f1 x) x := by
  intro x hx
  obtain ⟨p, q⟩ := pos x hx
  have A := ((h0' x).const_mul 6).log (mul_pos (by norm_num : (0:ℝ) < 6) p).ne'
  have B := ((h0' x).const_sub 1).log q.ne'
  rw [hf, hf1]
  refine ((((hasDerivAt_id x).const_mul (-0.58)).sub ((hasDerivAt_id x).mul A)).sub
   ((((hasDerivAt_id x).const_mul 2).const_sub 1).mul B)).congr_deriv ?_
  simp only [id_eq]
  have := p.ne'
  have := q.ne'
  field_simp
  ring
 have d2 : ∀ x ∈ Icc (0.1:ℝ) 0.2, HasDerivAt f1
   (3.2 * (-((3.2*x-0.1) - 0.1) / (3.2*x-0.1)^2 + (2*(3.2*x-0.1)-1) / (1-(3.2*x-0.1))^2)) x := by
  intro x hx
  obtain ⟨p, q⟩ := pos x hx
  have A := ((h0' x).const_mul 6).log (mul_pos (by norm_num : (0:ℝ) < 6) p).ne'
  have B := ((h0' x).const_sub 1).log q.ne'
  have C := ((hasDerivAt_id x).const_mul 3.2).div (h0' x) p.ne'
  have E := ((((hasDerivAt_id x).const_mul 2).const_sub 1).const_mul 3.2).div ((h0' x).const_sub 1) q.ne'
  rw [hf1]
  refine ((((A.const_sub (-0.58)).sub C).add (B.const_mul 2)).add E).congr_deriv ?_
  simp only [id_eq]
  have := p.ne'
  have := q.ne'
  field_simp
  ring
 have anti : AntitoneOn f1 (Icc 0.1 0.2) := by
  refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc _ _)
   (fun x hx => (d2 x hx).continuousAt.continuousWithinAt)
   (fun x hx => (d2 x (interior_subset hx)).hasDerivWithinAt) (fun x hx => ?_)
  have hx' := interior_subset hx
  obtain ⟨p, q⟩ := pos x hx'
  have l : 0.22 ≤ 3.2*x-0.1 := by linarith [hx'.1]
  have u : 3.2*x-0.1 ≤ 0.54 := by linarith [hx'.2]
  generalize 3.2*x-0.1 = h at p q l u ⊢
  have a : 1 ≤ (h - 0.1) / h^2 := by
   rw [one_le_div (pow_pos p 2)]; nlinarith
  have b : (2*h-1) / (1-h)^2 ≤ 1 := by
   rw [div_le_one (pow_pos q 2)]; nlinarith
  rw [neg_div]
  linarith
 have con : ConcaveOn ℝ (Icc (0.1:ℝ) 0.2) f := by
  refine AntitoneOn.concaveOn_of_deriv (convex_Icc _ _)
   (fun x hx => (d1 x hx).continuousAt.continuousWithinAt)
   (fun x hx => (d1 x (interior_subset hx)).differentiableAt.differentiableWithinAt) ?_
  intro x hx y hy xy
  rw [(d1 x (interior_subset hx)).deriv, (d1 y (interior_subset hy)).deriv]
  exact anti (interior_subset hx) (interior_subset hy) xy
 have elt : ∀ x c : ℝ, 0 < x → 0 ≤ c → x ≤ ∑ i ∈ Finset.range 8, c^i / i.factorial → log x ≤ c :=
  fun x c x0 c0 h => (log_le_iff_le_exp x0).2 (h.trans (sum_le_exp_of_nonneg c0 8))
 have egt : ∀ x c : ℝ, 0 < x → 0 ≤ c → c ≤ 1 →
   (∑ i ∈ Finset.range 8, c^i / i.factorial) + c^8 * 9 / (Nat.factorial 8 * 8) ≤ x⁻¹ → log x ≤ -c := by
  intro x c x0 c0 c1 h
  have := (exp_bound' c0 c1 (n := 8) (by norm_num)).trans (le_trans (le_of_eq (by norm_num)) h)
  have := (le_log_iff_exp_le (inv_pos.2 x0)).2 this
  rw [log_inv] at this
  linarith
 have a : 0.11 ≤ f 0.1 := by
  have p := elt 1.32 0.278 (by norm_num) (by norm_num) (by norm_num [Finset.sum_range_succ, Nat.factorial])
  have q := egt 0.78 0.248 (by norm_num) (by norm_num) (by norm_num)
   (by norm_num [Finset.sum_range_succ, Nat.factorial])
  rw [hf]
  dsimp only
  rw [show (6:ℝ) * (3.2*0.1-0.1) = 1.32 by norm_num, show (1:ℝ) - (3.2*0.1-0.1) = 0.78 by norm_num]
  linarith
 have b : 0.11 ≤ f 0.2 := by
  have p := elt 3.24 1.176 (by norm_num) (by norm_num) (by norm_num [Finset.sum_range_succ, Nat.factorial])
  have q := egt 0.46 0.776 (by norm_num) (by norm_num) (by norm_num)
   (by norm_num [Finset.sum_range_succ, Nat.factorial])
  rw [hf]
  dsimp only
  rw [show (6:ℝ) * (3.2*0.2-0.1) = 3.24 by norm_num, show (1:ℝ) - (3.2*0.2-0.1) = 0.46 by norm_num]
  linarith
 have := con.min_le_of_mem_Icc (left_mem_Icc.2 (by norm_num)) (right_mem_Icc.2 (by norm_num))
  (show n ∈ Icc (0.1:ℝ) 0.2 from ⟨n0, n1⟩)
 have := (le_min a b).trans this
 rwa [hf] at this
lemma cP11 {a : ℝ} (h0 : 0.8 ≤ a) (h1 : a ≤ 0.9) :
  0 ≤ 0.21 * (2 * (1+(3.2*(1-a)-0.1))^2 - (3.2*(1-a)-0.1 + (1+(3.2*(1-a)-0.1))^2/4))
   - Fa a * (3.2*(1-a)-0.1 + (1+(3.2*(1-a)-0.1))^2/4) := by
 obtain ⟨b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10⟩ := co_bern (sub_nonneg.2 h0) (sub_nonneg.2 h1)
 unfold Fa
 linarith
lemma cP12 {h : ℝ} (h0 : 0 ≤ h) (h1 : h ≤ 0.28) :
  0 ≤ 2*h * (2 * ((1+h)^2 * ((1-h)^2 + 7/4*h)^2)
    - (h * ((1-h)^2 + 7/4*h)^2 + 7/4*h * (1-h)^2 * (1+h)^2))
   - (h * ((1-h)^2 + 7/4*h)^2 + 7/4*h * (1-h)^2 * (1+h)^2) := by
 obtain ⟨b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10⟩ := co_bern (sub_nonneg.2 h0) (sub_nonneg.2 h1)
 linarith
lemma cP13 {h : ℝ} (h0 : 0 ≤ h) (h1 : h ≤ 0.28) :
  0 ≤ (0.06+0.86*h) * (2 * ((1+h)^2 * ((1-h)^2 + 7/4*h)^2)
    - (h * ((1-h)^2 + 7/4*h)^2 + 7/4*h * (1-h)^2 * (1+h)^2))
   - (h * ((1-h)^2 + 7/4*h)^2 + 7/4*h * (1-h)^2 * (1+h)^2) := by
 obtain ⟨b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10⟩ := co_bern (sub_nonneg.2 h0) (sub_nonneg.2 h1)
 linarith
lemma cP14 {a : ℝ} (h0 : 0.9 ≤ a) (h1 : a ≤ 1) : Fa a ≤ 1 - 1.8*(1-a) := by
 obtain ⟨b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10⟩ := co_bern (sub_nonneg.2 h0) (sub_nonneg.2 h1)
 unfold Fa
 linarith
lemma co_GT {n S h : ℝ} (n0 : 0 ≤ n) (S0 : 0 < S) (h0 : 0 < h) (h1 : h < 1)
  (hS : S ≤ (6*h)^n * (1-h)^(1-2*n) / 2) :
  2 * (1 + (-0.58*n - n * log (6*h) - (1-2*n) * log (1-h))) ≤ Gamma (1+n) / S := by
 have h6 : 0 < 6*h := by linarith
 have q : 0 < 1-h := by linarith
 have G := co_Gn n0
 rw [rpow_def_of_pos h6, rpow_def_of_pos q, ← exp_add] at hS
 obtain ⟨T, hT⟩ : ∃ T, T = -0.58*n - n * log (6*h) - (1-2*n) * log (1-h) := ⟨_, rfl⟩
 rw [← hT]
 have m : 2 * exp T * S ≤ exp (-0.58*n) := by
  have := mul_le_mul_of_nonneg_left hS (show 0 ≤ 2 * exp T by positivity)
  refine this.trans_eq ?_
  rw [show ∀ a b : ℝ, 2 * a * (b/2) = b * a from fun a b => by ring, ← exp_add]
  congr 1
  rw [hT]; ring
 rw [le_div_iff₀ S0]
 refine le_trans (mul_le_mul_of_nonneg_right ?_ S0.le) (m.trans G)
 have := add_one_le_exp T
 linarith
lemma co_mid {α h m : ℝ} (ha : 0 ≤ α) (c : 0.8 < α) (e : α ≤ 0.9) (h1 : α < 1) (p : 0 < h) (q : h < 1)
  (m1 : m ≤ h/(1+h)^2 + 1/4) (a : h/(1+h)^2 ≤ 1/4) :
  (h ≤ 3.2*(1-α)-0.1 → Fa α * (m / (2 - m)) ≤ 0.21) ∧ (3.2*(1-α)-0.1 ≤ h →
   Fa α * (m / (2 - m)) < 2 * (-0.58*(1-α) - (1-α) * log (6*h) - (1-2*(1-α)) * log (1-h))) := by
 have F0 := Fa_nonneg ha h1
 obtain ⟨k, hk⟩ : ∃ k, k = 3.2*(1-α)-0.1 := ⟨_, rfl⟩
 have k0 : 0.22 ≤ k := by rw [hk]; linarith
 have k1 : k ≤ 0.54 := by rw [hk]; linarith
 have fk := co_f (x := k) (y := 1) (by linarith) (by linarith) le_rfl
 have mk : k/(1+k)^2 + 1/4 ≤ 1/2 := by
  have := fk.1.trans (show (1:ℝ)/(1+1)^2 ≤ 1/4 by norm_num)
  linarith
 have Ak : Fa α * ((k/(1+k)^2 + 1/4) / (2 - (k/(1+k)^2 + 1/4))) ≤ 0.21 := by
  have c11 := cP11 c.le e
  rw [← hk] at c11
  have I : (0:ℝ) < (1+k)^2 := pow_pos (by linarith) 2
  have el : k/(1+k)^2 + 1/4 = (k + (1+k)^2/4) / (1+k)^2 := by
   rw [add_div]; congr 1; field_simp
  have d : 0 < 2 * (1+k)^2 - (k + (1+k)^2/4) := by nlinarith
  have e' : (k/(1+k)^2 + 1/4) / (2 - (k/(1+k)^2 + 1/4))
    = (k + (1+k)^2/4) / (2 * (1+k)^2 - (k + (1+k)^2/4)) := by
   rw [el, show 2 - (k + (1+k)^2/4) / (1+k)^2 = (2 * (1+k)^2 - (k + (1+k)^2/4)) / (1+k)^2 by
    rw [sub_div, mul_div_cancel_right₀ _ I.ne'], div_div_div_cancel_right₀ I.ne']
  rw [e', mul_div_assoc', div_le_iff₀ d]
  linarith
 constructor
 ·intro s
  rw [← hk] at s
  have f := (co_f p.le s (by linarith)).1
  have := co_A0 (l := m) (m := k/(1+k)^2 + 1/4) (by linarith) mk
  exact (mul_le_mul_of_nonneg_left this F0).trans Ak
 ·intro s
  rw [← hk] at s
  have f := co_f (x := k) (y := h) (by linarith) s q.le
  have mh : h/(1+h)^2 + 1/4 ≤ 1/2 := by linarith
  have c1 := co_A0 (l := m) (m := h/(1+h)^2 + 1/4) (by linarith) mh
  have c2 := co_A0d (l := k/(1+k)^2 + 1/4) (m := h/(1+h)^2 + 1/4) (by linarith [f.1]) mh
  have c3 : h/(1+h)^2 - k/(1+k)^2 ≤ h - k :=
   f.2.1.trans (div_le_self (by linarith) (one_le_pow₀ (by linarith)))
  have F1 : Fa α ≤ 1 := by
   have y : 0 ≤ 3/5 * (1-α) * (1+α/2) := mul_nonneg (by linarith) (by linarith)
   have z : 0 ≤ (1-α^2) * (1+α/3) := mul_nonneg (by nlinarith) (by linarith)
   have : Fa α ≤ α := mul_le_of_le_one_right ha (by linarith)
   linarith
  have c4 : Fa α * (m / (2 - m)) ≤ 0.21 + (h - k) := by
   have u := mul_le_mul_of_nonneg_left c1 F0
   have v : Fa α * ((h/(1+h)^2 + 1/4) / (2 - (h/(1+h)^2 + 1/4))
     - (k/(1+k)^2 + 1/4) / (2 - (k/(1+k)^2 + 1/4))) ≤ h - k := by
    refine le_trans (mul_le_mul_of_nonneg_left (show _ ≤ h - k by linarith) F0) ?_
    exact mul_le_of_le_one_left (by linarith) F1
   rw [mul_sub] at v
   linarith
  have T0 := co_Th0 (n := 1 - α) (by linarith) (by linarith)
  rw [← hk] at T0
  have k2 : 0 < k := by linarith
  have q2 : 0 < 1 - k := by linarith
  have q3 : 0 < 1 - h := by linarith
  have L1 : log (6*h) - log (6*k) ≤ (h-k)/k := by
   have := log_le_sub_one_of_pos (div_pos p k2)
   rw [log_div p.ne' k2.ne'] at this
   rw [log_mul (by norm_num) p.ne', log_mul (by norm_num) k2.ne', sub_div, div_self k2.ne']
   linarith
  have L2 : (h-k)/(1-k) ≤ log (1-k) - log (1-h) := by
   have := log_le_sub_one_of_pos (div_pos q3 q2)
   rw [log_div q3.ne' q2.ne'] at this
   have e' : (h-k)/(1-k) = 1 - (1-h)/(1-k) := by
    field_simp; ring
   linarith
  have slope : 1/2 ≤ (1-2*(1-α))/(1-k) - (1-α)/k := by
   rw [div_sub_div _ _ q2.ne' k2.ne', le_div_iff₀ (mul_pos q2 k2), hk]
   nlinarith
  have M1 := mul_le_mul_of_nonneg_left L1 (show 0 ≤ 1 - α by linarith)
  have M2 := mul_le_mul_of_nonneg_left L2 (show 0 ≤ 1 - 2*(1-α) by linarith)
  have M3 := mul_le_mul_of_nonneg_left slope (show 0 ≤ h - k by linarith)
  have e' : (h-k) * ((1-2*(1-α))/(1-k) - (1-α)/k)
   = (1-2*(1-α)) * ((h-k)/(1-k)) - (1-α) * ((h-k)/k) := by ring
  linarith
lemma co_top {α h h' Q : ℝ} (c : 0.9 < α) (h1 : α < 1) (p : 0 < h) (q : h < 1)
  (p' : 0 < h') (hu : h' ≤ 7 * h / (4 * (1 - h) ^ 2)) (m0 : 0 ≤ Q) (m1 : Q ≤ h/(1+h)^2 + h'/(1+h')^2)
  (a : h/(1+h)^2 ≤ 1/4) (a' : h'/(1+h')^2 ≤ 1/4) :
  Fa α * (Q / (2 - Q)) < 2 * (-0.58*(1-α) - (1-α) * log (6*h) - (1-2*(1-α)) * log (1-h)) := by
 have am : 0 ≤ Q / (2 - Q) := div_nonneg m0 (by linarith)
 have m2 : Q ≤ 1/2 := by linarith
 have Ab : Q / (2 - Q) ≤ 2*h ∧ Q / (2 - Q) ≤ 0.06 + 0.86*h := by
  rcases le_total h 0.28 with s | s
  ·
   obtain ⟨w, hw⟩ : ∃ w, w = (1-h)^2 := ⟨_, rfl⟩
   have w0 : 0 < w := by rw [hw]; exact pow_pos (by linarith) 2
   obtain ⟨t, ht⟩ : ∃ t, t = 7/4*h := ⟨_, rfl⟩
   have t0 : 0 < t := by rw [ht]; linarith
   have u1 : t / w ≤ 1 := by
    rw [div_le_one w0, ht, hw]; nlinarith
   have uu : h' ≤ t / w := by
    refine hu.trans_eq ?_
    rw [ht, ← hw]; field_simp
   have f := (co_f p'.le uu u1).1
   have f' := (co_f p'.le uu u1).2.2
   have wt : 0 < (w+t)^2 := pow_pos (by linarith) 2
   have h2 : (0:ℝ) < (1+h)^2 := pow_pos (by linarith) 2
   have eu : (t/w)/(1+t/w)^2 = t*w/(w+t)^2 := by
    have : w + t ≠ 0 := by linarith
    have := w0.ne'
    field_simp
   obtain ⟨M, hM⟩ : ∃ M, M = h * (w+t)^2 + t * w * (1+h)^2 := ⟨_, rfl⟩
   obtain ⟨J, hJ⟩ : ∃ J, J = (1+h)^2 * (w+t)^2 := ⟨_, rfl⟩
   have J0 : 0 < J := by rw [hJ]; exact mul_pos h2 wt
   have es : h/(1+h)^2 + (t/w)/(1+t/w)^2 = M / J := by
    rw [eu, hM, hJ, div_add_div _ _ h2.ne' wt.ne']; ring
   have m3 : M / J ≤ 1/2 := by rw [← es]; linarith
   have c1 := co_A0 (l := Q) (m := M/J) (by rw [← es]; linarith) m3
   have d : 0 < 2*J - M := by
    rw [div_le_iff₀ J0] at m3; linarith
   have e' : (M/J) / (2 - M/J) = M / (2*J - M) := by
    rw [show 2 - M/J = (2*J - M)/J by rw [sub_div, mul_div_cancel_right₀ _ J0.ne'],
     div_div_div_cancel_right₀ J0.ne']
   rw [e'] at c1
   have x := cP12 p.le s
   have y := cP13 p.le s
   rw [← hw, ← ht, ← hM, ← hJ] at x y
   constructor
   ·
    refine c1.trans ?_
    rw [div_le_iff₀ d]; linarith
   ·
    refine c1.trans ?_
    rw [div_le_iff₀ d]; linarith
  ·
   have f := co_f (x := 0.28) (y := h) (by norm_num) s q.le
   have mh : h/(1+h)^2 + 1/4 ≤ 1/2 := by linarith
   have c1 := co_A0 (l := Q) (m := h/(1+h)^2 + 1/4) (by linarith) mh
   have c2 := co_A0d (l := 0.28/(1+0.28)^2 + 1/4) (m := h/(1+h)^2 + 1/4) (by linarith [f.1]) mh
   have c3 := f.2.1
   norm_num at c2 c3
   norm_num at c1 ⊢
   constructor <;> linarith
 have q3 : 0 < 1 - h := by linarith
 have T0 : h ≤ -log (1-h) := by
  have := log_le_sub_one_of_pos q3; linarith
 have T1 : 0.0276 + 0.36*h ≤ -0.058 - 0.1 * log (6*h) - 0.8 * log (1-h) := by
  have x := log_le_sub_one_of_pos (show 0 < 6*h by linarith)
  have y := log_le_sub_one_of_pos (show 0 < 6/5*(1-h) by linarith)
  rw [log_mul (by norm_num) q3.ne', log_div (by norm_num) (by norm_num),
   show (6:ℝ) = 2*3 by norm_num, log_mul (by norm_num) (by norm_num)] at y
  have := log_two_gt_d9
  have := log_three_gt_d9
  have := log_five_lt_d9
  linarith
 have F1 := cP14 c.le h1.le
 obtain ⟨n, hn⟩ : ∃ n, n = 1 - α := ⟨_, rfl⟩
 rw [← hn] at F1 ⊢
 have n0 : 0 < n := by rw [hn]; linarith
 have n1 : n ≤ 0.1 := by rw [hn]; linarith
 refine lt_of_le_of_lt (mul_le_mul_of_nonneg_right F1 am) ?_
 obtain ⟨Ab1, Ab2⟩ := Ab
 generalize Q / (2 - Q) = A at am Ab1 Ab2 ⊢
 have u := mul_le_mul_of_nonneg_left (show A ≤ 2 * -log (1-h) by linarith) (show 0 ≤ 1 - 10*n by linarith)
 have v := mul_lt_mul_of_pos_left (show 0.82 * A < 2 * (-0.058 - 0.1 * log (6*h) - 0.8 * log (1-h)) by
  linarith) (show 0 < 10*n by linarith)
 linarith
set_option maxHeartbeats 400000 in
theorem scalar_pos {α β : ℝ} (hb : -1 < β) (h0 : β ≤ 0) (ha : 0 ≤ α) (h1 : α < 1) (h3 : 1 / 2 < α - β) :
    ∃ Z : ℝ, 0 < Z ∧ (∀ X, 0 < X → 1 - X / (Real.exp X - 1) ≤ Z * X ^ α) ∧
     ∀ S h h' l l' : ℝ, 0 < S → S ≤ Z → 0 < h → h < 1 → 0 < h' → h' < 1 →
      S ≤ (6 * h) ^ (1 - α) * (1 - h) ^ (1 - 2 * (1 - α)) / 2 → h' ≤ 7 * h / (4 * (1 - h) ^ 2) →
      0 ≤ l → l ≤ 2 * h / (1 + h) ^ 2 → 0 ≤ l' → l' ≤ 2 * h' / (1 + h') ^ 2 →
      K1 α + (1 - α ^ 2) ^ 2 * Rp α β / (4 * Real.Gamma (2 - α) * Dst α β)
       + Fa α * (((l + l') / 2) / (2 - (l + l') / 2)) < Real.Gamma (2 - α) / S := by
 have G0 : 0 < Gamma (2 - α) := Gamma_pos_of_pos (by linarith)
 have D0 := Dst_pos hb h0 h1 h3
 have F0 := Fa_nonneg ha h1
 have B : K1 α + (1 - α ^ 2) ^ 2 * Rp α β / (4 * Gamma (2 - α) * Dst α β) ≤ coB α := by
  have J := co_14 hb h0 ha h1 h3
  obtain ⟨N, hN⟩ : ∃ N, N = (1-α^2)^2 * (1+2/25*(1-α)^2) := ⟨_, rfl⟩
  have N0 : 0 ≤ N := by rw [hN]; exact mul_nonneg (sq_nonneg _) (by positivity)
  have e : (1 - α ^ 2) ^ 2 * Rp α β = N * R0 α β := by rw [hN]; unfold Rp; ring
  unfold coB
  rw [e, ← hN]
  refine add_le_add le_rfl ?_
  rw [div_le_div_iff₀ (mul_pos (by linarith) D0) (by linarith)]
  have := mul_le_mul_of_nonneg_left J (show 0 ≤ N * (4 * Gamma (2 - α)) from mul_nonneg N0 (by linarith))
  linarith
 have A : ∀ h h' l l' : ℝ, 0 < h → h < 1 → 0 < h' → h' < 1 → 0 ≤ l → l ≤ 2 * h / (1 + h) ^ 2 →
   0 ≤ l' → l' ≤ 2 * h' / (1 + h') ^ 2 →
   0 ≤ (l+l')/2 ∧ (l+l')/2 ≤ h/(1+h)^2 + h'/(1+h')^2 ∧ h/(1+h)^2 ≤ 1/4 ∧ h'/(1+h')^2 ≤ 1/4 ∧
    0 ≤ ((l+l')/2) / (2 - (l+l')/2) := by
  intro h h' l l' p q p' q' l0 ll l0' ll'
  have a := (co_f p.le q.le le_rfl).1.trans (show (1:ℝ)/(1+1)^2 ≤ 1/4 by norm_num)
  have a' := (co_f p'.le q'.le le_rfl).1.trans (show (1:ℝ)/(1+1)^2 ≤ 1/4 by norm_num)
  rw [mul_div_assoc] at ll ll'
  exact ⟨by linarith, by linarith, a, a', div_nonneg (by linarith) (by linarith)⟩
 have easy : ∀ Z E S F : ℝ, 0 < S → S ≤ Z → coB α + E < Gamma (2 - α) / Z → F ≤ E →
   K1 α + (1 - α ^ 2) ^ 2 * Rp α β / (4 * Gamma (2 - α) * Dst α β) + F < Gamma (2 - α) / S := by
  intro Z E S F S0 SZ lt le
  have := div_le_div_of_nonneg_left G0.le S0 SZ
  linarith
 change ∃ Z : ℝ, 0 < Z ∧ (∀ X, 0 < X → coD X ≤ Z * X ^ α) ∧ _
 rcases le_or_gt α 0.8 with c | c
 ·
  obtain ⟨Z, Z0, hD, lt⟩ := co_17 ha c
  refine ⟨Z, Z0, hD, fun S h h' l l' S0 SZ p q p' q' _ _ l0 ll l0' ll' => ?_⟩
  obtain ⟨m0, m1, a, a', _⟩ := A h h' l l' p q p' q' l0 ll l0' ll'
  refine easy Z _ S _ S0 SZ lt ?_
  have := co_A0 (l := (l+l')/2) (m := 1/2) (by linarith) le_rfl
  have := mul_le_mul_of_nonneg_left this F0
  linarith
 have B2 := B.trans (co_17c c.le h1)
 have eG : Gamma (2 - α) = Gamma (1 + (1 - α)) := by rw [show 1 + (1 - α) = 2 - α by ring]
 have hard : ∀ S h F : ℝ, 0 < S → 0 < h → h < 1 →
   S ≤ (6 * h) ^ (1 - α) * (1 - h) ^ (1 - 2 * (1 - α)) / 2 →
   F < 2 * (-0.58*(1-α) - (1-α) * log (6*h) - (1-2*(1-α)) * log (1-h)) →
   K1 α + (1 - α ^ 2) ^ 2 * Rp α β / (4 * Gamma (2 - α) * Dst α β) + F < Gamma (2 - α) / S := by
  intro S h F S0 p q hS lt
  have := co_GT (show 0 ≤ 1 - α by linarith) S0 p q hS
  rw [← eG] at this
  linarith
 rcases le_or_gt α 0.9 with e | e
 ·
  obtain ⟨Z, Z0, hD, lt⟩ := co_17b c.le e
  refine ⟨Z, Z0, hD, fun S h h' l l' S0 SZ p q p' q' hS _ l0 ll l0' ll' => ?_⟩
  obtain ⟨m0, m1, a, a', am⟩ := A h h' l l' p q p' q' l0 ll l0' ll'
  have c' := co_mid ha c e h1 p q (show (l+l')/2 ≤ h/(1+h)^2 + 1/4 by linarith) a
  rcases le_total h (3.2*(1-α)-0.1) with s | s
  ·exact easy Z _ S _ S0 SZ lt (c'.1 s)
  ·exact hard S h _ S0 p q hS (c'.2 s)
 ·
  refine ⟨1, one_pos, fun X X0 => ?_, fun S h h' l l' S0 _ p q p' q' hS hu l0 ll l0' ll' => ?_⟩
  rw [one_mul]
  rcases le_total 1 X with x | x
  ·exact (coD_le_one X0).trans (one_le_rpow x ha)
  ·
   have v := co_env X0 (t := 0) le_rfl (by norm_num)
   have d0 := coD_nonneg X0
   have : 0 ≤ (1/3 + 0/9) * X * coD X := mul_nonneg (by linarith) d0
   have y := rpow_le_rpow_of_exponent_ge X0 x h1.le
   rw [rpow_one] at y
   linarith
  obtain ⟨m0, m1, a, a', am⟩ := A h h' l l' p q p' q' l0 ll l0' ll'
  exact hard S h _ S0 p q hS (co_top e h1 p q p' hu m0 m1 a a')
end
end Smol1
end
section
open MeasureTheory Set Filter Topology Real
open scoped ENNReal
namespace Smol1
noncomputable section
open Bio.smoluchowski_self_similar_uniqueness
lemma ra_cheb {ν : Measure ℝ} [SFinite ν] (pos : ∀ᵐ x ∂ν, 0 < x) {f1 g1 f2 g2 : ℝ → ℝ}
  (i1 : Integrable f1 ν) (j1 : Integrable g1 ν) (i2 : Integrable f2 ν) (j2 : Integrable g2 ν)
  (h : ∀ x y, 0 < x → x ≤ y → f1 x * g2 y + f1 y * g2 x ≤ f2 x * g1 y + f2 y * g1 x) :
  (∫ x, f1 x ∂ν) * (∫ x, g2 x ∂ν) ≤ (∫ x, f2 x ∂ν) * (∫ x, g1 x ∂ν) := by
 have a := (i2.mul_prod j1).add (j1.mul_prod i2)
 have b := (i1.mul_prod j2).add (j2.mul_prod i1)
 have nn : 0 ≤ ∫ z, (f2 z.1 * g1 z.2 + g1 z.1 * f2 z.2)
   - (f1 z.1 * g2 z.2 + g2 z.1 * f1 z.2) ∂(ν.prod ν) := by
  refine integral_nonneg_of_ae ?_
  have q1 : ∀ᵐ z ∂(ν.prod ν), 0 < z.1 := Measure.quasiMeasurePreserving_fst.ae pos
  have q2 : ∀ᵐ z ∂(ν.prod ν), 0 < z.2 := Measure.quasiMeasurePreserving_snd.ae pos
  filter_upwards [q1, q2] with z h1 h2
  refine sub_nonneg.2 ?_
  rcases le_total z.1 z.2 with c | c
  ·linear_combination h _ _ h1 c
  ·linear_combination h _ _ h2 c
 have e := integral_sub a b
 simp only [Pi.add_apply] at e
 rw [e,
  integral_add (i2.mul_prod j1) (j1.mul_prod i2), integral_add (i1.mul_prod j2) (j2.mul_prod i1),
  integral_prod_mul, integral_prod_mul, integral_prod_mul, integral_prod_mul] at nn
 linarith
lemma ra_tr_lim {ν : Measure ℝ} (pos : ∀ᵐ x ∂ν, 0 < x) {p : ℝ}
  (i : Integrable (fun x => x ^ (p + 1)) ν) :
  Tendsto (fun s => Tr ν p s / s) (𝓝[>] 0) (𝓝 (Mom ν (p + 1))) := by
 have L : Tendsto (fun s => ∫ x, k0 (s * x) * x ^ p / s ∂ν) (𝓝[>] 0) (𝓝 (Mom ν (p + 1))) := by
  refine tendsto_integral_filter_of_dominated_convergence (fun x => x ^ (p + 1))
   (Eventually.of_forall fun s => (((continuous_k0.comp (continuous_const.mul
    continuous_id)).measurable.mul (measurable_id.pow_const p)).div_const s).aestronglyMeasurable)
   ?_ i ?_
  ·filter_upwards [self_mem_nhdsWithin] with s (hs : 0 < s)
   filter_upwards [pos] with x hx
   have h := mul_pos hs hx
   rw [norm_of_nonneg (div_nonneg (mul_nonneg (k0_nonneg h.le) (rpow_nonneg hx.le _)) hs.le),
    div_le_iff₀ hs, rpow_add hx, rpow_one]
   exact (mul_le_mul_of_nonneg_right (k0_le_self _) (rpow_nonneg hx.le _)).trans_eq (by ring)
  ·filter_upwards [pos] with x hx
   have d : HasDerivAt (fun s => k0 (s * x)) x 0 :=
    (((hasDerivAt_id (0:ℝ)).mul_const x).neg.exp.const_sub 1).congr_deriv (by simp)
   rw [rpow_add hx, rpow_one, mul_comm]
   refine (d.tendsto_slope_zero_right.mul_const (x ^ p)).congr fun s => ?_
   simp only [zero_add, zero_mul, k0_zero, sub_zero, smul_eq_mul]
   ring
 exact L.congr fun s => integral_div _ _
lemma ra_deriv {ν : Measure ℝ} (pos : ∀ᵐ x ∂ν, 0 < x) {p s : ℝ} (hs : 0 < s)
  (i : Integrable (fun x => x ^ (p + 1)) ν) :
  HasDerivAt (Tr ν p) (∫ x, x ^ (p + 1) * exp (-(s * x)) ∂ν) s := by
 have m : ∀ t : ℝ, AEStronglyMeasurable (fun x => k0 (t * x) * x ^ p) ν := fun t =>
  ((continuous_k0.comp (continuous_const.mul continuous_id)).measurable.mul
   (measurable_id.pow_const p)).aestronglyMeasurable
 refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (bound := fun x => x ^ (p + 1))
  (F := fun t x => k0 (t * x) * x ^ p) (F' := fun t x => x ^ (p + 1) * exp (-(t * x)))
  (Ioi_mem_nhds hs) (Eventually.of_forall m) (ra_tr_int pos hs.le i)
  ((measurable_id.pow_const _).mul
   (measurable_const.mul measurable_id).neg.exp).aestronglyMeasurable ?_ i ?_).2
 ·
  filter_upwards [pos] with x hx t (ht : 0 < t)
  rw [norm_of_nonneg (mul_nonneg (rpow_nonneg hx.le _) (exp_pos _).le)]
  exact mul_le_of_le_one_right (rpow_nonneg hx.le _)
   (exp_le_one_iff.2 (neg_nonpos.2 (mul_pos ht hx).le))
 ·
  filter_upwards [pos] with x hx t _
  have := ((((hasDerivAt_id t).mul_const x).neg.exp).const_sub 1).mul_const (x ^ p)
  refine this.congr_deriv ?_
  simp only [id, Pi.neg_apply]
  rw [rpow_add hx, rpow_one]; ring
lemma ra_ratio {k k' : ℝ → ℝ} (hk : ∀ v, 0 < v → HasDerivAt k (k' v) v)
  (kp : ∀ v, 0 < v → 0 < k v) (E : AntitoneOn (fun v => v * k' v / k v) (Ioi 0))
  {s t x y : ℝ} (hs : 0 < s) (hst : s ≤ t) (hx : 0 < x) (hxy : x ≤ y) :
  k (t * y) * k (s * x) ≤ k (t * x) * k (s * y) := by
 have ht : 0 < t := hs.trans_le hst
 have d : ∀ c v : ℝ, 0 < c → 0 < v →
   HasDerivAt (fun v => log (k (c * v))) (k' (c * v) * c / k (c * v)) v := by
  intro c v hc hv
  have h := (hk _ (mul_pos hc hv)).comp v ((hasDerivAt_id v).const_mul c)
  rw [mul_one] at h
  exact h.log (kp _ (mul_pos hc hv)).ne'
 have D := fun v (hv : 0 < v) => (d t v ht hv).sub (d s v hs hv)
 have A : AntitoneOn (fun v => log (k (t * v)) - log (k (s * v))) (Ioi 0) := by
  refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ioi 0)
   (fun v hv => (D v hv).continuousAt.continuousWithinAt)
   (fun v hv => (D v (by simpa using hv)).hasDerivWithinAt) (fun v hv => ?_)
  have v0 : 0 < v := by simpa using hv
  have := E (mem_Ioi.2 (mul_pos hs v0)) (mem_Ioi.2 (mul_pos ht v0))
   (mul_le_mul_of_nonneg_right hst v0.le)
  have e : ∀ c : ℝ, k' (c * v) * c / k (c * v) = c * v * k' (c * v) / k (c * v) / v := by
   intro c
   have := v0.ne'
   field_simp
  rw [e t, e s, ← sub_div]
  exact div_nonpos_of_nonpos_of_nonneg (sub_nonpos.2 this) v0.le
 have := A (mem_Ioi.2 hx) (mem_Ioi.2 (hx.trans_le hxy)) hxy
 have p := fun c v (hc : 0 < c) (hv : 0 < v) => kp _ (mul_pos hc hv)
 have y0 := hx.trans_le hxy
 rw [← log_le_log_iff (mul_pos (p t y ht y0) (p s x hs hx)) (mul_pos (p t x ht hx) (p s y hs y0)),
  log_mul (p t y ht y0).ne' (p s x hs hx).ne', log_mul (p t x ht hx).ne' (p s y hs y0).ne']
 linarith
lemma ra_exp_psi (v : ℝ) : exp v = 1 + v + v ^ 2 * psi (-v) := by
 have := k1_eq_psi (-v)
 unfold k1 at this
 rw [neg_neg, neg_sq] at this
 linarith
lemma ra_k0_ratio {s t x y : ℝ} (hs : 0 < s) (hst : s ≤ t) (hx : 0 < x) (hxy : x ≤ y) :
  k0 (t * y) * k0 (s * x) ≤ k0 (t * x) * k0 (s * y) := by
 refine ra_ratio (k' := fun v => exp (-v)) (fun v _ => ?_) (fun v hv => k0_pos hv) ?_ hs hst hx hxy
 ·
  exact ((hasDerivAt_neg v).exp.const_sub 1).congr_deriv (by ring)
 have e : ∀ v : ℝ, 0 < v → v * exp (-v) / k0 v = (1 + v * psi (-v))⁻¹ := by
  intro v hv
  have h : exp v - 1 = v * (1 + v * psi (-v)) := by rw [ra_exp_psi v]; ring
  have h2 : k0 v = exp (-v) * (exp v - 1) := by
   unfold k0
   rw [mul_sub, ← exp_add, neg_add_cancel, exp_zero, mul_one]
  rw [h2, h]
  have := (exp_pos (-v)).ne'
  have := hv.ne'
  field_simp
 intro a ha b hb hab
 have a0 : 0 < a := ha
 have b0 : 0 < b := hb
 simp only
 rw [e a a0, e b b0]
 have := mul_le_mul hab (psi_anti (neg_le_neg hab)) (psi_pos _).le b0.le
 exact inv_anti₀ (by have := mul_pos a0 (psi_pos (-a)); linarith) (by linarith)
def ra_d (v : ℝ) : ℝ := 1 - (1 + v) * exp (-v)
lemma ra_d_eq (v : ℝ) : ra_d v = exp (-v) * (v ^ 2 * psi (-v)) := by
 have h : v ^ 2 * psi (-v) = exp v - 1 - v := by rw [ra_exp_psi v]; ring
 have : exp (-v) * exp v = 1 := by rw [← exp_add, neg_add_cancel, exp_zero]
 unfold ra_d
 rw [h]
 linear_combination -this
lemma ra_d_pos {v : ℝ} (hv : 0 < v) : 0 < ra_d v := by
 rw [ra_d_eq]
 exact mul_pos (exp_pos _) (mul_pos (pow_pos hv 2) (psi_pos _))
lemma ra_d_ratio {s t x y : ℝ} (hs : 0 < s) (hst : s ≤ t) (hx : 0 < x) (hxy : x ≤ y) :
  ra_d (t * y) * ra_d (s * x) ≤ ra_d (t * x) * ra_d (s * y) := by
 refine ra_ratio (k' := fun v => v * exp (-v)) (fun v _ => ?_) (fun v hv => ra_d_pos hv) ?_
  hs hst hx hxy
 ·
  exact ((((hasDerivAt_id v).const_add 1).mul (hasDerivAt_neg v).exp).const_sub 1).congr_deriv
   (by simp; ring)
 have e : ∀ v : ℝ, 0 < v → v * (v * exp (-v)) / ra_d v = (psi (-v))⁻¹ := by
  intro v hv
  rw [ra_d_eq]
  have := (exp_pos (-v)).ne'
  have := hv.ne'
  have := (psi_pos (-v)).ne'
  field_simp
 intro a ha b hb hab
 simp only
 rw [e a ha, e b hb]
 exact inv_anti₀ (psi_pos _) (psi_anti (neg_le_neg hab))
lemma ra_int {α β : ℝ} {ν : Measure ℝ} (hb : -1 < β) (h0 : β ≤ 0) (h1 : α < 1)
  (h3 : 1 / 2 < α - β) (P : WP α β ν) {p : ℝ} (p1 : β < 0 ∨ α ≤ p) (p2 : p ≤ 2) :
  Integrable (fun x => x ^ p) ν := by
 rcases h0.lt_or_eq with h | rfl
 ·exact moments_neg hb h (by linarith) h1 P p2
 ·exact moments_zero (by linarith) h1 P (p1.resolve_left (lt_irrefl 0)) p2
lemma ra_iH {α β : ℝ} {ν : Measure ℝ} (hb : -1 < β) (h0 : β ≤ 0) (h1 : α < 1)
  (h3 : 1 / 2 < α - β) (P : WP α β ν) : Integrable (fun x => x ^ (1 + β)) ν :=
 ra_int hb h0 h1 h3 P (h0.lt_or_eq.imp_right fun e => by rw [e]; linarith) (by linarith)
lemma ra_four {α β a b c : ℝ} {ν : Measure ℝ} [SFinite ν] (pos : ∀ᵐ x ∂ν, 0 < x) (c0 : 0 ≤ c)
  (ia : Integrable (fun x => x ^ a) ν) (ib : Integrable (fun x => x ^ b) ν)
  (iA : Integrable (fun x => x ^ (1 + α)) ν) (iH : Integrable (fun x => x ^ (1 + β)) ν)
  (hn : Mom ν (1 + α) = 1) :
  ∫⁻ y, ∫⁻ z, ENNReal.ofReal (y ^ a * z ^ (1 + β) + c * (y ^ (1 + α) * z ^ b) + y ^ b * z ^ (1 + α)
   + c * (y ^ (1 + β) * z ^ a)) ∂ν ∂ν = ENNReal.ofReal ((1 + c) * (Mom ν a * Mom ν (1 + β) + Mom ν b)) := by
 have j1 := ia.mul_prod iH
 have j2 := (iA.mul_prod ib).const_mul c
 have j3 := ib.mul_prod iA
 have j4 := (iH.mul_prod ia).const_mul c
 have j : Integrable (fun z : ℝ × ℝ => z.1 ^ a * z.2 ^ (1 + β) + c * (z.1 ^ (1 + α) * z.2 ^ b)
  + z.1 ^ b * z.2 ^ (1 + α) + c * (z.1 ^ (1 + β) * z.2 ^ a)) (ν.prod ν) := ((j1.add j2).add j3).add j4
 rw [← lintegral_prod _ j.aemeasurable.ennreal_ofReal, ← ofReal_integral_eq_lintegral_ofReal j,
  integral_add (by exact (j1.add j2).add j3) j4, integral_add (by exact j1.add j2) j3, integral_add j1 j2,
  integral_const_mul, integral_const_mul,
  integral_prod_mul (fun x => x ^ a) (fun x => x ^ (1 + β)),
  integral_prod_mul (fun x => x ^ (1 + α)) (fun x => x ^ b),
  integral_prod_mul (fun x => x ^ b) (fun x => x ^ (1 + α)),
  integral_prod_mul (fun x => x ^ (1 + β)) (fun x => x ^ a)]
 ·unfold Mom at hn ⊢
  rw [hn]; ring_nf
 ·have q1 : ∀ᵐ z ∂(ν.prod ν), 0 < z.1 := Measure.quasiMeasurePreserving_fst.ae pos
  have q2 : ∀ᵐ z ∂(ν.prod ν), 0 < z.2 := Measure.quasiMeasurePreserving_snd.ae pos
  filter_upwards [q1, q2] with z h1 h2
  simp only [Pi.zero_apply]
  positivity
lemma ra_M3 {α β : ℝ} {ν : Measure ℝ} (hb : -1 < β) (h0 : β ≤ 0) (h1 : α < 1)
  (h3 : 1 / 2 < α - β) (P : WP α β ν) (hn : Mom ν (1 + α) = 1) :
  Integrable (fun x => x ^ (3:ℝ)) ν ∧
   Mom ν 3 = 3/2 * (Mom ν (1 + β) * Mom ν (2 + α) + Mom ν (2 + β)) := by
 have := P.sfin
 have pos := mom_ae_pos P
 have I := fun p (p1 : α ≤ p) (p2 : p ≤ 2) => ra_int hb h0 h1 h3 P (Or.inr p1) p2
 have iH := ra_iH hb h0 h1 h3 P
 have im : Integrable (fun x => x ^ (min α (1 + β))) ν :=
  ra_int hb h0 h1 h3 P (h0.lt_or_eq.imp_right fun e => le_min le_rfl (by rw [e]; linarith))
   ((min_le_left _ _).trans (by linarith))
 have iA := I (1+α) (by linarith) (by linarith)
 have K0 : ∀ y z : ℝ, 0 < y → 0 < z → 0 ≤ y * kernel α β y z := fun y z hy hz => by
  unfold kernel; positivity
 have ex : ∀ y r p : ℝ, 0 < y → y ^ (p - 1 + r) = y ^ (p - 2) * (y * y ^ r) := by
  intro y r p hy
  rw [show p - 1 + r = p - 2 + (1 + r) by ring, rpow_add hy, rpow_add hy 1, rpow_one]
 have w : ∀ p : ℝ, ∫⁻ x, ENNReal.ofReal (x ^ p) ∂ν
   = ∫⁻ y, ∫⁻ z, momT α β (fun t => ENNReal.ofReal (t ^ (p - 2))) y z ∂ν ∂ν := by
  intro p
  refine Eq.trans (lintegral_congr_ae ?_) (P.weak _ (measurable_id.pow_const _).ennreal_ofReal)
  filter_upwards [pos] with x hx
  rw [← ENNReal.ofReal_mul (sq_nonneg x), ← rpow_two, ← rpow_add hx, add_sub_cancel]
 have step : ∀ q p : ℝ, 2 ≤ q → Integrable (fun x => x ^ q) ν → 2 ≤ p → p ≤ 3 → p ≤ q + 1 - α →
   Integrable (fun x => x ^ p) ν := by
  intro q p q2 iq p2 p3 pq
  have J := fun r (a : min α (1 + β) ≤ r) (b : r ≤ q) => mom_between P im iq a b
  have mα := min_le_left α (1 + β)
  have mβ := min_le_right α (1 + β)
  rw [mom_int_iff P, w]
  refine ne_top_of_le_ne_top (ENNReal.ofReal_ne_top
   (r := (1 + 1) * (Mom ν (p - 1 + α) * Mom ν (1 + β) + Mom ν (p - 1 + β)))) ?_
  rw [← ra_four pos zero_le_one (J (p - 1 + α) (mα.trans (by linarith)) (by linarith))
   (J (p - 1 + β) (mβ.trans (by linarith)) (by linarith)) iA iH hn]
  refine lintegral_mono_ae ?_
  filter_upwards [pos] with y hy
  refine lintegral_mono_ae ?_
  filter_upwards [pos] with z hz
  have le : ∫⁻ t in Ioo y (y + z), ENNReal.ofReal (t ^ (p - 2))
    ≤ ENNReal.ofReal ((y ^ (p - 2) + z ^ (p - 2)) * z) := by
   refine (setLIntegral_mono measurable_const (g := fun _ => ENNReal.ofReal (y ^ (p - 2) + z ^ (p - 2)))
    fun t ht => ENNReal.ofReal_le_ofReal ?_).trans_eq ?_
   ·exact (rpow_le_rpow (hy.trans ht.1).le ht.2.le (by linarith)).trans
     (rpow_add_le_add_rpow hy.le hz.le (by linarith) (by linarith))
   ·rw [setLIntegral_const, volume_Ioo, add_sub_cancel_left, ← ENNReal.ofReal_mul (by positivity)]
  refine (mul_le_mul_right le _).trans_eq ?_
  rw [← ENNReal.ofReal_mul (K0 y z hy hz), ex y α p hy, ex y β p hy, ex z α p hz, ex z β p hz,
   rpow_add hy 1, rpow_add hy 1, rpow_add hz 1, rpow_add hz 1, rpow_one, rpow_one]
  congr 1
  unfold kernel; ring
 have it : ∀ n : ℕ, Integrable (fun x => x ^ (min 3 (2 + n * (1 - α)))) ν := by
  intro n
  induction n with
  | zero =>
   rw [show min (3:ℝ) (2 + ((0:ℕ):ℝ) * (1 - α)) = 2 by norm_num]
   exact I 2 (by linarith) le_rfl
  | succ n ih =>
   have n0 : (0:ℝ) ≤ n * (1 - α) := mul_nonneg (Nat.cast_nonneg n) (by linarith)
   have s : ((n + 1 : ℕ) : ℝ) * (1 - α) = n * (1 - α) + (1 - α) := by push_cast; ring
   rw [s]
   refine step _ _ (le_min (by norm_num) (by linarith)) ih (le_min (by norm_num) (by linarith))
    (min_le_left _ _) ?_
   rcases min_cases (3:ℝ) (2 + n * (1 - α)) with ⟨e, _⟩ | ⟨e, _⟩ <;> rw [e]
   ·exact (min_le_left _ _).trans (by linarith)
   ·exact (min_le_right _ _).trans (by linarith)
 have i3 : Integrable (fun x => x ^ (3:ℝ)) ν := by
  obtain ⟨n, hn⟩ := exists_nat_gt (1 / (1 - α))
  rw [div_lt_iff₀ (by linarith)] at hn
  have := it n
  rwa [min_eq_left (by linarith)] at this
 refine ⟨i3, ?_⟩
 have pn : ∀ p : ℝ, 0 ≤ Mom ν p := fun p => integral_nonneg_of_ae (by
  filter_upwards [pos] with x hx; exact rpow_nonneg hx.le _)
 have S := w 3
 rw [← ofReal_integral_eq_lintegral_ofReal i3 (by
  filter_upwards [pos] with x hx; exact rpow_nonneg hx.le _)] at S
 have eq : (∫⁻ y, ∫⁻ z, momT α β (fun t => ENNReal.ofReal (t ^ ((3:ℝ) - 2))) y z ∂ν ∂ν)
   = ENNReal.ofReal ((1 + 1/2) * (Mom ν (2 + α) * Mom ν (1 + β) + Mom ν (2 + β))) := by
  rw [← ra_four pos (by norm_num : (0:ℝ) ≤ 1/2) (mom_between P iA i3 (p := 2 + α) (by linarith)
   (by linarith)) (mom_between P im i3 (p := 2 + β) ((min_le_right _ _).trans (by linarith))
   (by linarith)) iA iH hn]
  refine lintegral_congr_ae ?_
  filter_upwards [pos] with y hy
  refine lintegral_congr_ae ?_
  filter_upwards [pos] with z hz
  unfold momT
  rw [mom_ftc hy (by linarith) (by norm_num), ← ENNReal.ofReal_mul (K0 y z hy hz),
   show (2:ℝ) + α = 1 + (1 + α) by ring, show (2:ℝ) + β = 1 + (1 + β) by ring,
   show (3:ℝ) - 1 = 2 by norm_num, rpow_two, rpow_two]
  simp only [rpow_add hy, rpow_add hz, rpow_one]
  congr 1
  unfold kernel; ring
 rw [eq] at S
 change ENNReal.ofReal (Mom ν 3) = _ at S
 rw [ENNReal.ofReal_eq_ofReal_iff (pn _) (by
  have := pn (2 + α); have := pn (1 + β); have := pn (2 + β); positivity)] at S
 rw [S]; ring
theorem ratio_mono {α β s t : ℝ} {μ : Measure ℝ} (P : WP α β μ) (hab : β ≤ α) (hs : 0 < s) (hst : s ≤ t)
    (ia : Integrable (fun x => x ^ (1 + α)) μ) (ib : Integrable (fun x => x ^ (1 + β)) μ) :
    Tr μ β s / Tr μ α s ≤ Tr μ β t / Tr μ α t := by
 have := P.sfin
 have pos := mom_ae_pos P
 have t0 := hs.trans_le hst
 have I : ∀ p u : ℝ, 0 < u → Integrable (fun x => x ^ (1 + p)) μ →
   Integrable (fun x => k0 (u * x) * x ^ p) μ := fun p u hu i =>
  ra_tr_int pos hu.le (by rwa [add_comm])
 rw [div_le_div_iff₀ (ra_tr_pos P hs ia) (ra_tr_pos P t0 ia)]
 show (∫ x, k0 (s * x) * x ^ β ∂μ) * (∫ x, k0 (t * x) * x ^ α ∂μ)
  ≤ (∫ x, k0 (t * x) * x ^ β ∂μ) * (∫ x, k0 (s * x) * x ^ α ∂μ)
 refine ra_cheb pos (I _ _ hs ib) (I _ _ hs ia) (I _ _ t0 ib) (I _ _ t0 ia) fun x y hx hxy => ?_
 have y0 := hx.trans_le hxy
 have h := ra_k0_ratio hs hst hx hxy
 have hpow : x ^ α * y ^ β ≤ x ^ β * y ^ α := by
  have ex : ∀ z : ℝ, 0 < z → z ^ α = z ^ β * z ^ (α - β) := fun z hz => by
   rw [← rpow_add hz]; congr 1; ring
  rw [ex x hx, ex y y0]
  have := mul_le_mul_of_nonneg_left (rpow_le_rpow hx.le hxy (sub_nonneg.2 hab))
   (mul_nonneg (rpow_nonneg hx.le β) (rpow_nonneg y0.le β))
  linear_combination this
 have := mul_nonneg (sub_nonneg.2 h) (sub_nonneg.2 hpow)
 linear_combination this
lemma ra_Dint {ν : Measure ℝ} (pos : ∀ᵐ x ∂ν, 0 < x) {p t : ℝ} (ht : 0 < t)
  (i : Integrable (fun x => x ^ (p + 1)) ν) :
  Integrable (fun x => ra_d (t * x) * x ^ p) ν ∧
   ∫ x, ra_d (t * x) * x ^ p ∂ν = Tr ν p t - (∫ x, x ^ (p + 1) * exp (-(t * x)) ∂ν) * t := by
 have i1 := ra_tr_int pos ht.le i
 have i2 : Integrable (fun x => x ^ (p + 1) * exp (-(t * x))) ν := by
  refine Integrable.mono' i ((measurable_id.pow_const _).mul
   (measurable_const.mul measurable_id).neg.exp).aestronglyMeasurable ?_
  filter_upwards [pos] with x hx
  rw [norm_of_nonneg (mul_nonneg (rpow_nonneg hx.le _) (exp_pos _).le)]
  exact mul_le_of_le_one_right (rpow_nonneg hx.le _)
   (exp_le_one_iff.2 (neg_nonpos.2 (mul_pos ht hx).le))
 have e : (fun x => ra_d (t * x) * x ^ p) =ᵐ[ν]
   fun x => k0 (t * x) * x ^ p - x ^ (p + 1) * exp (-(t * x)) * t := by
  filter_upwards [pos] with x hx
  rw [rpow_add hx, rpow_one]
  unfold ra_d k0; ring
 refine ⟨(i1.sub (i2.mul_const t)).congr e.symm, ?_⟩
 rw [integral_congr_ae e, integral_sub i1 (i2.mul_const t), integral_mul_const]
 rfl
lemma ra_dq {ν : Measure ℝ} (pos : ∀ᵐ x ∂ν, 0 < x) {p t : ℝ} (ht : 0 < t)
  (i : Integrable (fun x => x ^ (p + 1)) ν) :
  HasDerivAt (fun t => Tr ν p t / t) (-(∫ x, ra_d (t * x) * x ^ p ∂ν) / t ^ 2) t := by
 refine ((ra_deriv pos ht i).div (hasDerivAt_id t) ht.ne').congr_deriv ?_
 rw [(ra_Dint pos ht i).2]
 simp only [id]; ring
lemma ra_prof {α β : ℝ} {μ : Measure ℝ} (hb : -1 < β) (h0 : β ≤ 0) (h1 : α < 1)
  (h3 : 1 / 2 < α - β) (P : WP α β μ) (hn : Mom μ (1 + α) = 1) :
  (∀ t, 0 < t → 0 < Tr μ β t / t ∧ Tr μ β t / t < Mom μ (1 + β)) ∧
   MonotoneOn (fun t => Mom μ (1 + β) * (Mom μ (1 + β) - Tr μ β t / t) / (t * (Tr μ β t / t) ^ 2))
    (Ioi 0) ∧
   (∀ s, 0 < s → (Mom μ (1 + β) - Tr μ β s / s) * Tr μ β s
    ≤ (∫ x, ra_d (s * x) * x ^ β ∂μ) * (2 * Mom μ (1 + β) - Tr μ β s / s)) ∧
   ∀ t, 0 < t → ∫ x, ra_d (t * x) * x ^ (0:ℝ) ∂μ = Tr μ α t * Tr μ β t ∧
    Mom μ 1 - Tr μ 0 t / t = Tr μ 1 t - Tr μ α t * (Tr μ β t / t) := by
 have := P.sfin
 have pos := mom_ae_pos P
 have I := fun p (p1 : α ≤ p) (p2 : p ≤ 2) => ra_int hb h0 h1 h3 P (Or.inr p1) p2
 have iH := ra_iH hb h0 h1 h3 P
 have iA := I (1 + α) (by linarith) (by linarith)
 have i1 := I 1 h1.le (by norm_num)
 have i2 := I 2 (by linarith) le_rfl
 set H := Mom μ (1 + β) with hH
 have H0 : 0 < H := mom_pos P iH
 have ib : Integrable (fun x => x ^ (β + 1)) μ := by rwa [add_comm]
 have ia : Integrable (fun x => x ^ (α + 1)) μ := by rwa [add_comm]
 have i0 : Integrable (fun x => x ^ ((0:ℝ) + 1)) μ := by rwa [zero_add]
 have i11 : Integrable (fun x => x ^ ((1:ℝ) + 1)) μ := by rwa [show (1:ℝ) + 1 = 2 by norm_num]
 have B0 : ∀ t, 0 < t → 0 < Tr μ β t := fun t ht => ra_tr_pos P ht iH
 have lt : ∀ t, 0 < t → Tr μ β t / t < H := by
  intro t ht
  have j := ra_tr_int pos ht.le ib
  have := ra_int_pos P (f := fun x => x ^ (1 + β) - k0 (t * x) * x ^ β / t)
   (iH.sub (j.div_const t)) (fun x hx => by
    have h := mul_pos ht hx
    have k := k1_eq_psi (t * x)
    have : 0 < (t * x) ^ 2 * psi (t * x) := mul_pos (pow_pos h 2) (psi_pos _)
    have c : k0 (t * x) / t < x := by
     rw [div_lt_iff₀ ht]; unfold k1 at k; unfold k0; linarith
    rw [rpow_add hx, rpow_one, mul_div_right_comm, sub_pos]
    exact mul_lt_mul_of_pos_right c (rpow_pos_of_pos hx _))
  rw [integral_sub iH (j.div_const t), integral_div] at this
  exact sub_pos.1 this
 suffices rest : _ ∧ _ from ⟨fun t ht => ⟨div_pos (B0 t ht) ht, lt t ht⟩, rest.1, rest.2⟩
 have E : ∀ t, 0 < t → Integrable (fun x => ra_d (t * x) * x ^ (0:ℝ)) μ ∧
   ∫ x, ra_d (t * x) * x ^ (0:ℝ) ∂μ = Tr μ α t * Tr μ β t ∧
   Mom μ 1 - Tr μ 0 t / t = Tr μ 1 t - Tr μ α t * (Tr μ β t / t) := by
  intro t ht
  have d := ra_Dint pos ht i0
  have T := transform_eq P (by simpa using i1) (by simpa using i2) iA iH ht
  have e : Ef μ t = ∫ x, ra_d (t * x) * x ^ (0:ℝ) ∂μ := by
   unfold Ef ra_d; simp only [rpow_zero, mul_one]
  rw [e] at T
  refine ⟨d.1, T, ?_⟩
  have e1 : Tr μ 1 t = Mom μ 1 - ∫ x, x ^ ((0:ℝ) + 1) * exp (-(t * x)) ∂μ := by
   have j : Integrable (fun x => x ^ (1:ℝ) * exp (-(t * x))) μ := by
    refine (i1.sub (ra_tr_int pos ht.le i11)).congr (ae_of_all _ fun x => ?_)
    simp only [Pi.sub_apply, k0]; ring
   unfold Tr Mom
   rw [zero_add, ← integral_sub i1 j]
   exact integral_congr_ae (ae_of_all _ fun x => by ring)
  rw [mul_div_assoc', ← T, d.2, e1]
  field_simp
  ring
 have D : ∀ s, 0 < s → (H - Tr μ β s / s) * Tr μ β s
   ≤ (∫ x, ra_d (s * x) * x ^ β ∂μ) * (2 * H - Tr μ β s / s) := by
  intro s hs
  set Jb := ∫ x, ra_d (s * x) * x ^ β ∂μ with hJb
  have A0 := ra_tr_pos P hs iA
  have N0 := B0 s hs
  obtain ⟨Ei, Ee, Ec⟩ := E s hs
  set m := Jb / (Tr μ α s * Tr μ β s) with hm
  have m0 : 0 ≤ m := div_nonneg (integral_nonneg_of_ae (by
   filter_upwards [pos] with x hx
   exact mul_nonneg (ra_d_pos (mul_pos hs hx)).le (rpow_nonneg hx.le _))) (mul_pos A0 N0).le
  set G := fun t => Tr μ β t / t - m * (Tr μ 0 t / t) with hG
  have dG : ∀ t, 0 < t → HasDerivAt G (-(∫ x, ra_d (t * x) * x ^ β ∂μ) / t ^ 2
    - m * (-(∫ x, ra_d (t * x) * x ^ (0:ℝ) ∂μ) / t ^ 2)) t := fun t ht =>
   (ra_dq pos ht ib).sub ((ra_dq pos ht i0).const_mul m)
  have mono : MonotoneOn G (Ioc 0 s) := by
   refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ioc 0 s)
    (fun t ht => (dG t ht.1).continuousAt.continuousWithinAt)
    (fun t ht => (dG t (interior_subset ht).1).hasDerivWithinAt) fun t ht => ?_
   obtain ⟨t0, ts⟩ := interior_subset ht
   have ch := ra_cheb pos (ra_Dint pos t0 ib).1 (E t t0).1 (ra_Dint pos hs ib).1 (E s hs).1
    (fun x y hx hxy => by
     have y0 := hx.trans_le hxy
     have h := ra_d_ratio t0 ts hx hxy
     have hp : y ^ β ≤ x ^ β := rpow_le_rpow_of_nonpos hx hxy h0
     have := mul_nonneg (sub_nonneg.2 h) (sub_nonneg.2 hp)
     simp only [rpow_zero, mul_one]
     linear_combination this)
   have Et : 0 ≤ ∫ x, ra_d (t * x) * x ^ (0:ℝ) ∂μ := integral_nonneg_of_ae (by
    filter_upwards [pos] with x hx
    exact mul_nonneg (ra_d_pos (mul_pos t0 hx)).le (rpow_nonneg hx.le _))
   have : ∫ x, ra_d (t * x) * x ^ β ∂μ ≤ m * ∫ x, ra_d (t * x) * x ^ (0:ℝ) ∂μ := by
    rw [hm, ← Ee, div_mul_eq_mul_div, le_div_iff₀ (by rw [Ee]; exact mul_pos A0 N0)]
    exact ch
   rw [show ∀ a b c : ℝ, -a / c - m * (-b / c) = (m * b - a) / c by intros; ring]
   exact div_nonneg (sub_nonneg.2 this) (sq_nonneg _)
  have l : Tendsto G (𝓝[>] 0) (𝓝 (H - m * Mom μ 1)) := by
   have a := ra_tr_lim pos ib
   have b := ra_tr_lim pos i0
   rw [add_comm, ← hH] at a
   rw [zero_add] at b
   exact a.sub (b.const_mul m)
  have le : H - m * Mom μ 1 ≤ G s := by
   refine le_of_tendsto l ?_
   filter_upwards [Ioo_mem_nhdsGT hs] with t ht
   exact mono ⟨ht.1, ht.2.le⟩ ⟨hs, le_rfl⟩ ht.2.le
  have ch : Tr μ 1 s ≤ 2 * H * Tr μ α s := by
   have ja := ra_tr_int pos hs.le ia
   have j1 := ra_tr_int pos hs.le i11
   have c := ra_cheb pos j1 ja i2 iA (fun x y hx hxy => by
    have y0 := hx.trans_le hxy
    have k : x * k0 (s * y) ≤ y * k0 (s * x) := by
     have b := one_add_mul_self_le_rpow_one_add (s := -k0 (s * x))
      (by have := k0_le_one (s * x); linarith) ((one_le_div hx).2 hxy)
     rw [show 1 + -k0 (s * x) = exp (-(s * x)) by unfold k0; ring, ← exp_mul,
      show -(s * x) * (y / x) = -(s * y) by field_simp] at b
     have : k0 (s * y) ≤ y / x * k0 (s * x) := by
      have e : k0 (s * y) = 1 - exp (-(s * y)) := rfl
      linarith
     rw [div_mul_eq_mul_div, le_div_iff₀ hx] at this
     linarith
    have p : x ^ (1 - α) ≤ y ^ (1 - α) := rpow_le_rpow hx.le hxy (by linarith)
    have ex : ∀ z : ℝ, 0 < z → z = z ^ α * z ^ (1 - α) ∧ z ^ (1 + α) = z * z ^ α ∧
      z ^ (2:ℝ) = z * z := fun z hz => by
     refine ⟨by rw [← rpow_add hz, add_sub_cancel, rpow_one], by rw [rpow_add hz, rpow_one],
      by rw [rpow_two, sq]⟩
    obtain ⟨x1, x2, x3⟩ := ex x hx
    obtain ⟨y1, y2, y3⟩ := ex y y0
    have := mul_nonneg (mul_nonneg (mul_pos (rpow_pos_of_pos hx α) (rpow_pos_of_pos y0 α)).le
     (sub_nonneg.2 p)) (sub_nonneg.2 k)
    simp only [rpow_one]
    rw [x2, y2, x3, y3]
    generalize k0 (s * x) = K at *
    generalize k0 (s * y) = L at *
    generalize x ^ α = a at *
    generalize y ^ α = b at *
    generalize x ^ (1 - α) = c at *
    generalize y ^ (1 - α) = e at *
    subst x1 y1
    linear_combination this)
   have M2 : Mom μ 2 = 2 * H := by
    rw [mom_two P i2 iA iH, hn, mul_one]
   unfold Mom at hn M2
   rw [hn, M2, mul_one] at c
   exact c
  have key : H - Tr μ β s / s ≤ m * (Tr μ α s * (2 * H - Tr μ β s / s)) := by
   have h1 : H - Tr μ β s / s ≤ m * (Mom μ 1 - Tr μ 0 s / s) := by
    simp only [hG] at le
    linear_combination le
   refine h1.trans (mul_le_mul_of_nonneg_left ?_ m0)
   rw [Ec]; linear_combination ch
  have := mul_le_mul_of_nonneg_right key N0.le
  refine this.trans_eq ?_
  rw [hm]
  have := A0.ne'
  have := N0.ne'
  field_simp
 refine ⟨?_, D, fun t ht => (E t ht).2⟩
 have dq := fun t (ht : 0 < t) => ra_dq pos ht ib
 have df : ∀ t, 0 < t → ∃ f', HasDerivAt
   (fun t => H * (H - Tr μ β t / t) / (t * (Tr μ β t / t) ^ 2)) f' t ∧ 0 ≤ f' := by
  intro t ht
  have q0 := div_pos (B0 t ht) ht
  have den : t * (Tr μ β t / t) ^ 2 ≠ 0 := (mul_pos ht (pow_pos q0 2)).ne'
  refine ⟨_, (((dq t ht).const_sub H).const_mul H).div
   ((hasDerivAt_id t).mul ((dq t ht).pow 2)) den, div_nonneg ?_ (sq_nonneg _)⟩
  have d := D t ht
  set J := ∫ x, ra_d (t * x) * x ^ β ∂μ with hJ
  set q := Tr μ β t / t with hq
  have e : Tr μ β t = q * t := by rw [hq]; field_simp
  rw [e] at d
  have key : 0 ≤ H * q * (J * (2 * H - q) / t - (H - q) * q) := by
   refine mul_nonneg (mul_pos H0 q0).le (sub_nonneg.2 ?_)
   rw [le_div_iff₀ ht]
   linear_combination d
  refine key.trans_eq ?_
  simp only [id]
  have := ht.ne'
  field_simp
  ring
 refine monotoneOn_of_deriv_nonneg (convex_Ioi 0)
  (fun t ht => (df t ht).choose_spec.1.continuousAt.continuousWithinAt) (fun t ht => ?_) fun t ht => ?_
 all_goals
  obtain ⟨f', d, n⟩ := df t (interior_subset (s := Ioi (0:ℝ)) ht)
 ·exact d.differentiableAt.differentiableWithinAt
 ·rw [d.deriv]; exact n
def ra_g (ρ : Measure ℝ) (u : ℝ) : ℝ := ∫ x, k0 (u * x) ∂ρ
structure RaLaw (ρ : Measure ℝ) (d : ℝ) : Prop where
 pos : ∀ᵐ x ∂ρ, 0 < x
 j1 : Integrable (fun x => x ^ (1:ℝ)) ρ
 jd : Integrable (fun x => x ^ d) ρ
 jD : Integrable (fun x => x ^ (1 + d)) ρ
 m1 : ∫ x, x ^ (1:ℝ) ∂ρ = 1
lemma ra_ik {ρ : Measure ℝ} {d u : ℝ} (L : RaLaw ρ d) (hu : 0 ≤ u) :
  Integrable (fun x => k0 (u * x)) ρ := by
 have := ra_tr_int (p := 0) L.pos hu (by rw [zero_add]; exact L.j1)
 simpa only [rpow_zero, mul_one] using this
lemma ra_rho {ρ : Measure ℝ} [SFinite ρ] {d s : ℝ} (d0 : 0 < d) (d1 : d < 1) (hs : 0 < s)
  (L : RaLaw ρ d) :
  IntegrableOn (fun u => ra_g ρ u * u ^ (-1 - d)) (Ioi 0) ∧
  IntegrableOn (fun u => (ra_g ρ (s + u) - ra_g ρ s) * u ^ (-1 - d)) (Ioi 0) ∧
  (∫ u in Ioi 0, ra_g ρ u * u ^ (-1 - d))
   - (∫ u in Ioi 0, (ra_g ρ (s + u) - ra_g ρ s) * u ^ (-1 - d))
   = C0 d * ∫ x, x ^ d * k0 (s * x) ∂ρ ∧
  IntegrableOn (fun u => (u - ra_g ρ u) * u ^ (-1 - (1 + d))) (Ioi 0) ∧
  ∫ u in Ioi 0, (u - ra_g ρ u) * u ^ (-1 - (1 + d)) = C1 (1 + d) * ∫ x, x ^ (1 + d) ∂ρ := by
 have pos := L.pos
 have je : Integrable (fun x => x ^ d * exp (-(s * x))) ρ := by
  refine Integrable.mono' L.jd ((measurable_id.pow_const _).mul
   (measurable_const.mul measurable_id).neg.exp).aestronglyMeasurable ?_
  filter_upwards [pos] with x hx
  rw [norm_of_nonneg (mul_nonneg (rpow_nonneg hx.le _) (exp_pos _).le)]
  exact mul_le_of_le_one_right (rpow_nonneg hx.le _)
   (exp_le_one_iff.2 (neg_nonpos.2 (mul_pos hs hx).le))
 have F0 := frac_pos (s := 0) (ρ := ρ) (hasK_k0 d0 d1) continuous_k0 (fun _ => k0_nonneg) pos
  (by simpa using L.jd)
 have Fs := frac_pos (s := s) (ρ := ρ) (hasK_k0 d0 d1) continuous_k0 (fun _ => k0_nonneg) pos je
 have F1 := frac_pos (s := 0) (ρ := ρ) (hasK_k1 (p := 1 + d) (by linarith) (by linarith))
  continuous_k1 (fun v _ => k1_nonneg v) pos (by simpa using L.jD)
 simp only [zero_mul, neg_zero, exp_zero, one_mul, mul_one] at F0 F1
 have e0 : ∀ u ∈ Ioi (0:ℝ), (∫ x, exp (-(s * x)) * k0 (u * x) ∂ρ) * u ^ (-1 - d)
    = (ra_g ρ (s + u) - ra_g ρ s) * u ^ (-1 - d) := by
  intro u (hu : 0 < u)
  have p : ∀ x, exp (-(s * x)) * k0 (u * x) = k0 ((s + u) * x) - k0 (s * x) := fun x => by
   unfold k0; rw [add_mul, neg_add, exp_add]; ring
  unfold ra_g
  rw [integral_congr_ae (ae_of_all _ p), integral_sub (ra_ik L (add_pos hs hu).le) (ra_ik L hs.le)]
 have e1 : ∀ u ∈ Ioi (0:ℝ), (∫ x, k1 (u * x) ∂ρ) * u ^ (-1 - (1 + d))
    = (u - ra_g ρ u) * u ^ (-1 - (1 + d)) := by
  intro u (hu : 0 < u)
  have j : Integrable (fun x => u * x) ρ := by
   simpa only [rpow_one] using L.j1.const_mul u
  have m1 := L.m1
  simp only [rpow_one] at m1
  have p : ∀ x, k1 (u * x) = u * x - k0 (u * x) := fun x => by unfold k1 k0; ring
  unfold ra_g
  rw [integral_congr_ae (ae_of_all _ p), integral_sub j (ra_ik L hu.le), integral_const_mul, m1,
   mul_one]
 refine ⟨F0.1,
  Fs.1.congr_fun e0 measurableSet_Ioi, ?_, F1.1.congr_fun e1 measurableSet_Ioi, ?_⟩
 ·rw [← setIntegral_congr_fun measurableSet_Ioi e0, Fs.2]
  unfold ra_g
  rw [F0.2, ← mul_sub, ← integral_sub L.jd je]
  congr 1
  exact integral_congr_ae (ae_of_all _ fun x => by unfold k0; ring)
 ·rw [← setIntegral_congr_fun measurableSet_Ioi e1, F1.2]
lemma ra_cmp {ρ σ : Measure ℝ} [SFinite ρ] [SFinite σ] {d s : ℝ} (d0 : 0 < d) (d1 : d < 1)
  (hs : 0 < s) (L : RaLaw ρ d) (K : RaLaw σ d) (e : ra_g ρ s = ra_g σ s)
  (lo : ∀ u, 0 < u → u ≤ s → ra_g σ u ≤ ra_g ρ u)
  (hi : ∀ u, s ≤ u → ra_g ρ u ≤ ra_g σ u) :
  ∫ x, x ^ d * k0 (s * x) ∂σ ≤ ∫ x, x ^ d * k0 (s * x) ∂ρ ∧
  s * ((∫ x, x ^ (1 + d) ∂ρ) - ∫ x, x ^ (1 + d) ∂σ)
   ≤ (∫ x, x ^ d * k0 (s * x) ∂ρ) - ∫ x, x ^ d * k0 (s * x) ∂σ := by
 obtain ⟨a1, b1, c1, d1', e1⟩ := ra_rho d0 d1 hs L
 obtain ⟨a2, b2, c2, d2, e2⟩ := ra_rho d0 d1 hs K
 set P := ∫ x, x ^ d * k0 (s * x) ∂ρ
 set Q := ∫ x, x ^ d * k0 (s * x) ∂σ
 set M := ∫ x, x ^ (1 + d) ∂ρ
 set N := ∫ x, x ^ (1 + d) ∂σ
 set g := fun u => ra_g ρ u - ra_g σ u with hg
 have gs : g s = 0 := sub_eq_zero.2 e
 set F := fun u => g u * u ^ (-1 - d) with hF
 set G := fun u => g u * u ^ (-1 - (1 + d)) with hG
 set h := fun u => g (s + u) * u ^ (-1 - d) with hh
 have iF : IntegrableOn F (Ioi 0) := (a1.sub a2).congr_fun (fun u _ => by
  simp only [hF, hg, Pi.sub_apply]; ring) measurableSet_Ioi
 have ih : IntegrableOn h (Ioi 0) := (b1.sub b2).congr_fun (fun u _ => by
  simp only [hh, hg, Pi.sub_apply, e]; ring) measurableSet_Ioi
 have iG : IntegrableOn G (Ioi 0) := (d2.sub d1').congr_fun (fun u _ => by
  simp only [hG, hg, Pi.sub_apply]; ring) measurableSet_Ioi
 have vG : ∫ u in Ioi 0, G u = C1 (1 + d) * (N - M) := by
  rw [mul_sub, ← e1, ← e2, ← integral_sub d2 d1']
  exact setIntegral_congr_fun measurableSet_Ioi fun u _ => by simp only [hG, hg]; ring
 have vF : C0 d * (P - Q) = (∫ u in Ioi 0, F u) - ∫ u in Ioi 0, h u := by
  have x : ∫ u in Ioi 0, F u = (∫ u in Ioi 0, ra_g ρ u * u ^ (-1 - d))
    - ∫ u in Ioi 0, ra_g σ u * u ^ (-1 - d) := by
   rw [← integral_sub a1 a2]
   exact setIntegral_congr_fun measurableSet_Ioi fun u _ => by simp only [hF, hg]; ring
  have y : ∫ u in Ioi 0, h u = (∫ u in Ioi 0, (ra_g ρ (s + u) - ra_g ρ s) * u ^ (-1 - d))
    - ∫ u in Ioi 0, (ra_g σ (s + u) - ra_g σ s) * u ^ (-1 - d) := by
   rw [← integral_sub b1 b2]
   exact setIntegral_congr_fun measurableSet_Ioi fun u _ => by simp only [hh, hg, e]; ring
  rw [x, y, mul_sub, ← c1, ← c2]; ring
 set k := fun y => g y * (y - s) ^ (-1 - d) with hk
 have pre : (fun u : ℝ => s + u) ⁻¹' Ioi s = Ioi 0 := by ext u; simp
 have mp := measurePreserving_add_left (volume : Measure ℝ) s
 have emb := (MeasurableEquiv.addLeft s).measurableEmbedding
 have kh : k ∘ (fun u => s + u) = h := by
  funext u; simp only [Function.comp, hk, hh, add_sub_cancel_left]
 have ik : IntegrableOn k (Ioi s) := by
  refine (mp.integrableOn_comp_preimage emb).1 ?_
  rw [pre, kh]; exact ih
 have vk : ∫ u in Ioi 0, h u = ∫ y in Ioi s, k y := by
  have := mp.setIntegral_preimage_emb emb k (Ioi s)
  rw [pre] at this
  rw [← this, ← kh]; rfl
 have split : ∀ f : ℝ → ℝ, IntegrableOn f (Ioi 0) →
   ∫ u in Ioi 0, f u = (∫ u in Ioc 0 s, f u) + ∫ u in Ioi s, f u := by
  intro f i
  rw [← setIntegral_union (Ioc_disjoint_Ioi le_rfl) measurableSet_Ioi
   (i.mono_set Ioc_subset_Ioi_self) (i.mono_set (Ioi_subset_Ioi hs.le)),
   Ioc_union_Ioi_eq_Ioi hs.le]
 have gl : ∀ u ∈ Ioc 0 s, 0 ≤ g u := fun u hu => sub_nonneg.2 (lo u hu.1 hu.2)
 have gr : ∀ u ∈ Ioi s, g u ≤ 0 := fun u hu => sub_nonpos.2 (hi u (le_of_lt hu))
 have F1 : 0 ≤ ∫ u in Ioc 0 s, F u := setIntegral_nonneg measurableSet_Ioc fun u hu =>
  mul_nonneg (gl u hu) (rpow_nonneg hu.1.le _)
 have G1 : 0 ≤ ∫ u in Ioc 0 s, G u := setIntegral_nonneg measurableSet_Ioc fun u hu =>
  mul_nonneg (gl u hu) (rpow_nonneg hu.1.le _)
 have G2 : ∫ u in Ioi s, G u ≤ 0 := setIntegral_nonpos measurableSet_Ioi fun u hu =>
  mul_nonpos_of_nonpos_of_nonneg (gr u hu) (rpow_nonneg (hs.trans hu).le _)
 have iF2 : IntegrableOn F (Ioi s) := iF.mono_set (Ioi_subset_Ioi hs.le)
 have iG2 : IntegrableOn G (Ioi s) := iG.mono_set (Ioi_subset_Ioi hs.le)
 have main : -((1 + d) * s) * (∫ u in Ioi s, G u) ≤ ∫ u in Ioi s, (F u - k u) := by
  rw [← integral_const_mul]
  refine setIntegral_mono_on (iG2.const_mul _) (iF2.sub ik) measurableSet_Ioi fun y hy => ?_
  have y0 : 0 < y := hs.trans hy
  have sy : s / y < 1 := (div_lt_one y0).2 hy
  have c : y ^ (-1 - d) + (1 + d) * s * y ^ (-1 - (1 + d)) ≤ (y - s) ^ (-1 - d) := by
   have a : (y - s) ^ (-1 - d) = y ^ (-1 - d) * (1 - s / y) ^ (-1 - d) := by
    rw [← mul_rpow y0.le (by linarith)]; congr 1; field_simp
   have b : 1 + (1 + d) * (s / y) ≤ (1 - s / y) ^ (-1 - d) := by
    rw [rpow_def_of_pos (by linarith)]
    refine le_trans ?_ (add_one_le_exp _)
    have := log_le_sub_one_of_pos (show 0 < 1 - s / y by linarith)
    have := mul_le_mul_of_nonneg_left this (show 0 ≤ 1 + d by linarith)
    linarith
   have p : y ^ (-1 - (1 + d)) = y ^ (-1 - d) / y := by
    rw [show -1 - (1 + d) = (-1 - d) - 1 by ring, rpow_sub y0, rpow_one]
   rw [a, p]
   have := mul_le_mul_of_nonneg_left b (rpow_nonneg y0.le (-1 - d))
   exact le_trans (le_of_eq (by ring)) this
  have := mul_le_mul_of_nonneg_left c (neg_nonneg.2 (gr y hy))
  simp only [hF, hG, hk]
  linear_combination this
 rw [integral_sub iF2 ik] at main
 have tot : (1 + d) * s * (-∫ u in Ioi s, G u) ≤ C0 d * (P - Q) := by
  rw [vF, vk, split F iF]
  linear_combination main + F1
 have C00 := C0_pos d0 d1
 have sd : 0 ≤ (1 + d) * s := (mul_pos (by linarith) hs).le
 refine ⟨?_, ?_⟩
 ·have := (mul_nonneg sd (neg_nonneg.2 G2)).trans tot
  exact sub_nonneg.1 (nonneg_of_mul_nonneg_right this C00)
 ·have : C1 (1 + d) * (M - N) ≤ -∫ u in Ioi s, G u := by
   have := split G iG
   rw [vG] at this
   linarith
  have := (mul_le_mul_of_nonneg_left this sd).trans tot
  have c : C1 (1 + d) = C0 d / (1 + d) := by unfold C1; rw [add_sub_cancel_left]
  refine le_of_mul_le_mul_left (le_trans (le_of_eq ?_) this) C00
  rw [c]
  have : (1:ℝ) + d ≠ 0 := by linarith
  field_simp
lemma ra_wd {μ : Measure ℝ} {φ : ℝ → ℝ} (m : Measurable φ) (n : ∀ᵐ x ∂μ, 0 ≤ φ x)
  (f : ℝ → ℝ) :
  (∫ x, f x ∂(μ.withDensity fun x => ENNReal.ofReal (φ x))) = ∫ x, φ x * f x ∂μ ∧
   (Integrable f (μ.withDensity fun x => ENNReal.ofReal (φ x)) ↔
    Integrable (fun x => φ x * f x) μ) := by
 have e : (fun x => (ENNReal.ofReal (φ x)).toReal • f x) =ᵐ[μ] fun x => φ x * f x := by
  filter_upwards [n] with x hx
  rw [ENNReal.toReal_ofReal hx, smul_eq_mul]
 have lt : ∀ᵐ x ∂μ, ENNReal.ofReal (φ x) < ∞ := ae_of_all _ fun _ => ENNReal.ofReal_lt_top
 exact ⟨(integral_withDensity_eq_integral_toReal_smul m.ennreal_ofReal lt f).trans
   (integral_congr_ae e),
  (integrable_withDensity_iff_integrable_smul' m.ennreal_ofReal lt).trans (integrable_congr e)⟩
lemma ra_plaw {α β H : ℝ} {μ : Measure ℝ} (pos : ∀ᵐ x ∂μ, 0 < x) (H0 : 0 < H)
  (hH : Mom μ (1 + β) = H) (hn : Mom μ (1 + α) = 1)
  (I : ∀ p, α ≤ p → p ≤ 2 → Integrable (fun x => x ^ p) μ) (hab : β ≤ α) (h1 : α < 1)
  (b0 : β ≤ 0) (d1 : α - β < 1) :
  let ρ := μ.withDensity fun x => ENNReal.ofReal (x ^ β / H)
  RaLaw ρ (α - β) ∧ (∀ t, ra_g ρ t = Tr μ β t / H) ∧
   (∀ s, ∫ x, x ^ (α - β) * k0 (s * x) ∂ρ = Tr μ α s / H) ∧
   ∫ x, x ^ (1 + (α - β)) ∂ρ = 1 / H := by
 intro ρ
 have w := ra_wd (μ := μ) (φ := fun x => x ^ β / H) ((measurable_id.pow_const _).div_const _)
  (by
   filter_upwards [pos] with x hx
   exact div_nonneg (rpow_nonneg hx.le _) H0.le)
 have ev : ∀ e : ℝ, (fun x => x ^ β / H * x ^ e) =ᵐ[μ] fun x => x ^ (β + e) / H := by
  intro e
  filter_upwards [pos] with x hx
  rw [rpow_add hx, div_mul_eq_mul_div]
 have V : ∀ e : ℝ, α ≤ β + e → β + e ≤ 2 → Integrable (fun x => x ^ e) ρ ∧
   ∫ x, x ^ e ∂ρ = Mom μ (β + e) / H := by
  intro e a b
  refine ⟨(w _).2.2 (((I _ a b).div_const H).congr (ev e).symm), ?_⟩
  rw [(w _).1, integral_congr_ae (ev e), integral_div]; rfl
 have v1 := V 1 (by linarith) (by linarith)
 have vd := V (α - β) (by linarith) (by linarith)
 have vD := V (1 + (α - β)) (by linarith) (by linarith)
 rw [show β + 1 = 1 + β by ring, hH, div_self H0.ne'] at v1
 rw [show β + (1 + (α - β)) = 1 + α by ring, hn] at vD
 refine ⟨⟨(withDensity_absolutelyContinuous μ _).ae_le pos, v1.1, vd.1, vD.1, v1.2⟩,
  fun t => ?_, fun s => ?_, vD.2⟩
 ·unfold ra_g Tr
  rw [(w _).1, ← integral_div]
  exact integral_congr_ae (ae_of_all _ fun x => by unfold k0; ring)
 ·rw [(w _).1]
  unfold Tr
  rw [← integral_div]
  refine integral_congr_ae ?_
  filter_upwards [pos] with x hx
  rw [show x ^ α = x ^ β * x ^ (α - β) by rw [← rpow_add hx]; congr 1; ring]
  unfold k0; ring
lemma ra_gam {d κ s : ℝ} (hκ : 0 < κ) (d0 : 1 / 2 < d) (hs : 0 < s) :
  ∃ σ : Measure ℝ, SFinite σ ∧ RaLaw σ d ∧
   (∀ t, 0 < t → ra_g σ t = (√(1 + 4 * κ * t) - 1) / (2 * κ)) ∧
   ∫ x, x ^ (1 + d) ∂σ = (4 * κ) ^ d * Gamma (d + 1 / 2) / √π ∧
   ∫ x, x ^ d * k0 (s * x) ∂σ = s * ((1 - (1 + 4 * (κ * s)) ^ (-(d - 1 / 2)))
    / (4 * (κ * s) * (d - 1 / 2))) * ((4 * κ) ^ d * Gamma (d + 1 / 2) / √π) := by
 set a := 4 * κ with ha
 have a0 : 0 < a := by positivity
 set c := √(π * a) with hc
 have c0 : 0 < c := by positivity
 set φ : ℝ → ℝ := fun z => z ^ (-(3/2) : ℝ) * exp (-(z / a)) / c with hφ
 set σ := (volume.restrict (Ioi (0:ℝ))).withDensity fun x => ENNReal.ofReal (φ x) with hσ
 have pos0 : ∀ᵐ x ∂(volume.restrict (Ioi (0:ℝ))), 0 < x := ae_restrict_mem measurableSet_Ioi
 have pos : ∀ᵐ x ∂σ, 0 < x := (withDensity_absolutelyContinuous _ _).ae_le pos0
 have w := ra_wd (μ := volume.restrict (Ioi (0:ℝ))) (φ := φ) (by fun_prop) (by
  filter_upwards [pos0] with x hx
  exact div_nonneg (mul_nonneg (rpow_nonneg hx.le _) (exp_pos _).le) c0.le)
 have G : ∀ e u : ℝ, 1 / 2 < e → 0 ≤ u → Integrable (fun x => x ^ e * exp (-(u * x))) σ ∧
   ∫ x, x ^ e * exp (-(u * x)) ∂σ
    = Gamma (e - 1 / 2) * (1 / (u + 1 / a)) ^ (e - 1 / 2) / c := by
  intro e u he hu
  have r0 : 0 < u + 1 / a := by positivity
  have v : ∫ x, x ^ e * exp (-(u * x)) ∂σ
    = Gamma (e - 1 / 2) * (1 / (u + 1 / a)) ^ (e - 1 / 2) / c := by
   rw [(w _).1, mul_comm (Gamma _),
    ← integral_rpow_mul_exp_neg_mul_Ioi (a := e - 1 / 2) (by linarith) r0, ← integral_div]
   refine integral_congr_ae ?_
   filter_upwards [pos0] with x hx
   rw [show x ^ (e - 1 / 2 - 1) = x ^ (-(3/2) : ℝ) * x ^ e by rw [← rpow_add hx]; congr 1; ring,
    show -((u + 1 / a) * x) = -(x / a) + -(u * x) by ring, exp_add]
   simp only [hφ]; ring
  refine ⟨Integrable.of_integral_ne_zero ?_, v⟩
  rw [v]
  exact (div_pos (mul_pos (Gamma_pos_of_pos (by linarith))
   (rpow_pos_of_pos (one_div_pos.2 r0) _)) c0).ne'
 have G0 : ∀ e : ℝ, 1 / 2 < e → Integrable (fun x => x ^ e) σ ∧
   ∫ x, x ^ e ∂σ = Gamma (e - 1 / 2) * a ^ (e - 1 / 2) / c := by
  intro e he
  have := G e 0 he le_rfl
  simpa only [zero_mul, neg_zero, exp_zero, mul_one, zero_add, one_div_one_div] using this
 have sq : c = √π * √a := by rw [hc, sqrt_mul pi_pos.le]
 have half : a ^ ((1:ℝ) / 2) = √a := (sqrt_eq_rpow a).symm
 have v1 := G0 1 (by norm_num)
 have m1 : ∫ x, x ^ (1:ℝ) ∂σ = 1 := by
  rw [v1.2, show (1:ℝ) - 1 / 2 = 1 / 2 by norm_num, Gamma_one_half_eq, half, ← sq,
   div_self c0.ne']
 have L : RaLaw σ d := ⟨pos, v1.1, (G0 d d0).1, (G0 _ (by linarith)).1, m1⟩
 refine ⟨σ, by rw [hσ]; infer_instance, L, fun t ht => ?_, ?_, ?_⟩
 ·have K := hasK_k0 (p := 1/2) (by norm_num) (by norm_num)
  have A := hasK_scale K (show 0 < t + 1 / a by positivity)
  have B := hasK_scale K (show 0 < 1 / a by positivity)
  have e : ra_g σ t = ((t + 1 / a) ^ ((1:ℝ)/2) * C0 (1/2) - (1 / a) ^ ((1:ℝ)/2) * C0 (1/2)) / c := by
   rw [← A.2, ← B.2, ← integral_sub A.1 B.1, ← integral_div]
   unfold ra_g
   rw [(w _).1]
   refine setIntegral_congr_fun measurableSet_Ioi fun x _ => ?_
   have p : exp (-(x / a)) * k0 (t * x) = k0 (x * (t + 1 / a)) - k0 (x * (1 / a)) := by
    unfold k0
    rw [show -(x * (t + 1 / a)) = -(x / a) + -(t * x) by ring, exp_add,
     show x * (1 / a) = x / a by ring]
    ring
   simp only [hφ]
   rw [show (-1 - 1 / 2 : ℝ) = -(3/2) by norm_num, ← sub_mul, ← p]; ring
  have g : C0 (1/2) = 2 * √π := by unfold C0; norm_num [Gamma_one_half_eq]; ring
  have q : t + 1 / a = (1 + a * t) / a := by field_simp; ring
  rw [e, g, sq, ← sqrt_eq_rpow, ← sqrt_eq_rpow, q, sqrt_div (by positivity), sqrt_div zero_le_one,
   sqrt_one]
  have := (sqrt_pos.2 a0).ne'
  have := (sqrt_pos.2 pi_pos).ne'
  field_simp
  rw [sq_sqrt a0.le, ha]; ring
 ·rw [(G0 _ (by linarith)).2, show 1 + d - 1 / 2 = d + 1 / 2 by ring, rpow_add a0, half, sq]
  have := (sqrt_pos.2 a0).ne'
  field_simp
 ·have i := G0 d d0
  have j := G d s d0 hs.le
  have e : ∫ x, x ^ d * k0 (s * x) ∂σ = (∫ x, x ^ d ∂σ) - ∫ x, x ^ d * exp (-(s * x)) ∂σ := by
   rw [← integral_sub i.1 j.1]
   exact integral_congr_ae (ae_of_all _ fun x => by unfold k0; ring)
  have p : (1 / (s + 1 / a)) = a * (1 + 4 * (κ * s))⁻¹ := by
   have : 1 + a * s ≠ 0 := by positivity
   rw [show 4 * (κ * s) = a * s by rw [ha]; ring]
   field_simp
   ring
  have g : Gamma (d + 1 / 2) = (d - 1 / 2) * Gamma (d - 1 / 2) := by
   rw [← Gamma_add_one (by linarith)]; congr 1; ring
  have q : a ^ d = a ^ (d - 1 / 2) * √a := by
   rw [← half, ← rpow_add a0]; congr 1; ring
  have y0 : (0:ℝ) < 1 + 4 * (κ * s) := by positivity
  rw [e, i.2, j.2, p, mul_rpow a0.le (inv_nonneg.2 y0.le), inv_rpow y0.le, ← rpow_neg y0.le,
   g, q, sq, show 4 * (κ * s) = a * s by rw [ha]; ring]
  have := (sqrt_pos.2 a0).ne'
  have : d - 1 / 2 ≠ 0 := by linarith
  have : -1 + d * 2 ≠ 0 := by linarith
  have : d * 2 - 1 ≠ 0 := by linarith
  have := a0.ne'
  have := hs.ne'
  have m : √a * √a = a := mul_self_sqrt a0.le
  field_simp
  rw [sq_sqrt a0.le]
lemma ra_F {d t : ℝ} (d0 : 1 / 2 < d) (d1 : d ≤ 1) (t0 : 0 < t) :
  (2 * d - 1) * (exp t - 1) / (1 - exp (-((2 * d - 1) * t)))
   ≤ (exp (2 * d * t) - 1) / (2 * d * t) := by
 have c : ConvexOn ℝ (Ici 0) sinh := by
  refine MonotoneOn.convexOn_of_deriv (convex_Ici 0) (by fun_prop) (by fun_prop) ?_
  rw [Real.deriv_sinh, interior_Ici]
  exact fun a (ha : 0 < a) b (hb : 0 < b) h => cosh_le_cosh.2 (by rwa [abs_of_pos ha, abs_of_pos hb])
 set h := 2 * d - 1 with hh
 have h0 : 0 < h := by linarith
 have S : ∀ v : ℝ, exp (2 * v) - 1 = 2 * exp v * sinh v := fun v => by
  rw [sinh_eq, two_mul, exp_add, exp_neg]; field_simp
 have a1 : exp t - 1 = 2 * exp (t / 2) * sinh (t / 2) := by rw [← S]; ring_nf
 have a2 : 1 - exp (-(h * t)) = 2 * exp (-(h * t / 2)) * sinh (h * t / 2) := by
  rw [sinh_eq, show -(h * t) = -(h * t / 2) + -(h * t / 2) by ring, exp_add, exp_neg]; field_simp
 have a3 : exp (2 * d * t) - 1 = 2 * exp (d * t) * sinh (d * t) := by rw [← S]; ring_nf
 have a4 : exp (d * t) = exp (t / 2) / exp (-(h * t / 2)) := by
  rw [← exp_sub]; congr 1; rw [hh]; ring
 have s0 : 0 < sinh (h * t / 2) := sinh_pos_iff.2 (by positivity)
 have dt : 0 < d * t := mul_pos (by linarith) t0
 have s1 : h * t / 2 ≤ sinh (h * t / 2) := self_le_sinh_iff.2 (by positivity)
 have s2 := c.secant_mono (a := 0) self_mem_Ici (mem_Ici.2 (half_pos t0).le) (mem_Ici.2 dt.le)
  (half_pos t0).ne' dt.ne' (by have := mul_le_mul_of_nonneg_right d0.le t0.le; linarith)
 simp only [sinh_zero, sub_zero] at s2
 rw [div_le_div_iff₀ (half_pos t0) dt] at s2
 have key : h * sinh (t / 2) * (2 * d * t) ≤ 2 * sinh (d * t) * sinh (h * t / 2) := by
  have x := mul_le_mul_of_nonneg_left s2 (show 0 ≤ 2 * h by linarith)
  have y := mul_le_mul_of_nonneg_left s1 (show 0 ≤ 2 * sinh (d * t) from
   mul_nonneg zero_le_two (sinh_nonneg_iff.2 dt.le))
  linear_combination x + y
 have den : 0 < 1 - exp (-(h * t)) := by
  rw [a2]; exact mul_pos (mul_pos two_pos (exp_pos _)) s0
 rw [div_le_div_iff₀ den (by positivity), a1, a2, a3, a4]
 have e0 := (exp_pos (-(h * t / 2))).ne'
 have := mul_le_mul_of_nonneg_left key (show 0 ≤ 2 * exp (t / 2) from
  mul_nonneg zero_le_two (exp_pos _).le)
 refine le_trans (le_of_eq (by ring)) (this.trans_eq ?_)
 field_simp
lemma ra_one {α β : ℝ} {μ : Measure ℝ} (hb : -1 < β) (h0 : β ≤ 0) (h1 : α < 1)
  (d1 : α - β < 1) (h3 : 1 / 2 < α - β) (P : WP α β μ) (hn : Mom μ (1 + α) = 1) {s : ℝ} (hs : 0 < s) :
  Mom μ (1 + β) ≤ Tr μ β s / Tr μ α s ∧
   (Tr μ β s / Tr μ α s - Mom μ (1 + β)) ^ 2
    ≤ Tr μ β s / Tr μ α s * s ^ (α - β) * (√π / (4 * Gamma (α - β + 1 / 2))) := by
 have := P.sfin
 have pos := mom_ae_pos P
 have I := fun p (p1 : α ≤ p) (p2 : p ≤ 2) => ra_int hb h0 h1 h3 P (Or.inr p1) p2
 have iH := ra_iH hb h0 h1 h3 P
 have iA := I (1 + α) (by linarith) (by linarith)
 have prof := ra_prof hb h0 h1 h3 P hn
 set H := Mom μ (1 + β) with hH
 set d := α - β with hd
 have d0 : 0 < d := by linarith
 have H0 : 0 < H := mom_pos P iH
 have A0 := ra_tr_pos P hs iA
 have B0 := ra_tr_pos P hs iH
 have B0' := fun u (hu : 0 < u) => ra_tr_pos P hu iH
 set A := Tr μ α s with hA
 set B := Tr μ β s with hB
 have Hw : H ≤ B / A := by
  have a := ra_tr_lim pos (p := β) (by rwa [add_comm])
  have b := ra_tr_lim pos (p := α) (by rwa [add_comm])
  rw [add_comm, ← hH] at a
  rw [add_comm, hn] at b
  have l := a.div b one_ne_zero
  rw [div_one] at l
  refine le_of_tendsto l ?_
  filter_upwards [Ioo_mem_nhdsGT hs] with t ht
  have := ratio_mono P (by linarith) ht.1 ht.2.le iA iH
  simp only [Pi.div_apply]
  rwa [div_div_div_cancel_right₀ ht.1.ne']
 refine ⟨Hw, ?_⟩
 set q := fun t => Tr μ β t / t with hq
 set f := fun t => H * (H - q t) / (t * q t ^ 2) with hf
 set κ := f s with hκ
 have qs := prof.1 s hs
 have κ0 : 0 < κ := div_pos (mul_pos H0 (sub_pos.2 qs.2)) (mul_pos hs (pow_pos qs.1 2))
 obtain ⟨σ, _, K, gσ, Mσ, Pσ⟩ := ra_gam (d := d) κ0 (by linarith) hs
 obtain ⟨L, gρ, Pρ, Mρ⟩ := ra_plaw pos H0 hH.symm hn I (by linarith) h1 h0 d1
 set ρ := μ.withDensity fun x => ENNReal.ofReal (x ^ β / H)
 have cur : ∀ u, 0 < u → ∃ y z : ℝ, 0 ≤ y ∧ 0 ≤ z ∧ ra_g ρ u = y ∧ ra_g σ u = z ∧
   u - y = f u * y ^ 2 ∧ u - z = κ * z ^ 2 := by
  intro u hu
  have qu := prof.1 u hu
  have rr := sq_sqrt (show 0 ≤ 1 + 4 * κ * u by positivity)
  have r1 : 1 ≤ √(1 + 4 * κ * u) := one_le_sqrt.2 (le_add_of_nonneg_right (by positivity))
  refine ⟨_, _, ?_, div_nonneg (sub_nonneg.2 r1) (by positivity), rfl, gσ u hu, ?_, ?_⟩
  ·rw [gρ]; exact div_nonneg (B0' u hu).le H0.le
  ·have : q u ≠ 0 := qu.1.ne'
   have e : Tr μ β u = q u * u := by simp only [hq]; field_simp
   rw [gρ, e]; simp only [hf]; field_simp
  ·generalize √(1 + 4 * κ * u) = r at rr ⊢
   have e : u = (r ^ 2 - 1) / (4 * κ) := by rw [rr]; field_simp; ring
   rw [e]; field_simp; ring
 have sc : ∀ f g a b : ℝ, 0 < g → 0 ≤ a → f ≤ g → a + f * a ^ 2 = b + g * b ^ 2 → b ≤ a := by
  intro f g a b g0 a0 fg e
  refine not_lt.1 fun h => ?_
  have := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ a0 h.le 2) g0.le
  have := mul_le_mul_of_nonneg_right fg (sq_nonneg a)
  linarith
 have lo : ∀ u, 0 < u → u ≤ s → ra_g σ u ≤ ra_g ρ u := by
  intro u hu us
  obtain ⟨y, z, y0, z0, a, b, ey, ez⟩ := cur u hu
  rw [a, b]
  exact sc (f u) κ y z κ0 y0 (prof.2.1 hu hs us) (by linarith)
 have hi : ∀ u, s ≤ u → ra_g ρ u ≤ ra_g σ u := by
  intro u su
  have hu := hs.trans_le su
  obtain ⟨y, z, y0, z0, a, b, ey, ez⟩ := cur u hu
  rw [a, b]
  have k : κ ≤ f u := prof.2.1 hs hu su
  exact sc κ (f u) z y (κ0.trans_le k) z0 k (by linarith)
 have es : ra_g ρ s = ra_g σ s := le_antisymm (hi s le_rfl) (lo s hs le_rfl)
 have cmp := ra_cmp d0 d1 hs L K es lo hi
 rw [Pρ, Pσ, Mρ, Mσ, ← hA] at cmp
 set c := 2 / (1 + √(1 + 4 * κ * s)) with ec
 have c0 : 0 < c := by positivity
 have eB : B = H * (s * c) := by
  have rr := sq_sqrt (show 0 ≤ 1 + 4 * κ * s by positivity)
  have b : ra_g σ s = s * c := by
   rw [gσ s hs, ec]; field_simp; linear_combination rr
  have := es
  rw [b, gρ, ← hB, div_eq_iff H0.ne'] at this
  linear_combination this
 set y := κ * s with hy
 have y0 : 0 < y := mul_pos κ0 hs
 set r := √(1 + 4 * y) with hr
 have rr : r ^ 2 = 1 + 4 * y := sq_sqrt (by positivity)
 have r1 : 1 < r := by
  rw [hr, lt_sqrt zero_le_one]; linarith
 have r0 : 0 < r := by linarith
 rw [show 1 + 4 * κ * s = 1 + 4 * y by rw [hy]; ring, ← hr] at ec
 set t := log r with ht
 have t0 : 0 < t := log_pos r1
 have er : exp t = r := exp_log r0
 set h := 2 * d - 1 with hh
 have h0' : 0 < h := by linarith
 set T := (1 - (1 + 4 * y) ^ (-(d - 1 / 2))) / (4 * y * (d - 1 / 2)) with hT
 set N := (4 * κ) ^ d * Gamma (d + 1 / 2) / √π with hN
 have G0 : 0 < Gamma (d + 1 / 2) := Gamma_pos_of_pos (by linarith)
 have N0 : 0 < N := div_pos (mul_pos (rpow_pos_of_pos (by positivity) _) G0) (sqrt_pos.2 pi_pos)
 have pw : (1 + 4 * y) ^ (-(d - 1 / 2)) = exp (-(h * t)) := by
  rw [← rr, ← er, ← exp_nat_mul, ← exp_mul]; congr 1; rw [hh]; push_cast; ring
 have dn : 0 < 1 - exp (-(h * t)) :=
  sub_pos.2 (exp_lt_one_iff.2 (neg_lt_zero.2 (mul_pos h0' t0)))
 have T0 : 0 < T := by
  rw [hT, pw]; exact div_pos dn (mul_pos (by positivity) (by linarith))
 have T1 : T ≤ 1 := by
  rw [hT, div_le_one (mul_pos (by positivity) (by linarith)), rpow_def_of_pos (by positivity)]
  have a := add_one_le_exp (log (1 + 4 * y) * -(d - 1 / 2))
  have b := mul_le_mul_of_nonneg_right (log_le_sub_one_of_pos (show 0 < 1 + 4 * y by positivity))
   (show 0 ≤ d - 1 / 2 by linarith)
  linear_combination a + b
 have AT : s * T ≤ A := by
  have key : s * T * (1 / H) ≤ A / H := by
   rcases le_total N (1 / H) with n | n
   ·have := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left T1 (sub_nonneg.2 n)) hs.le
    linear_combination cmp.2 + this
   ·exact (mul_le_mul_of_nonneg_left n (mul_pos hs T0).le).trans cmp.1
  rw [mul_one_div] at key
  exact (div_le_div_iff_of_pos_right H0).1 key
 set F := c / T with hF
 have wN : B / A * N ≤ F := by
  have x := cmp.1
  rw [le_div_iff₀ H0] at x
  rw [hF, div_mul_eq_mul_div, div_le_div_iff₀ A0 T0, eB]
  have := mul_le_mul_of_nonneg_left x c0.le
  linear_combination this
 have wF : B / A ≤ F * H := by
  rw [hF, div_mul_eq_mul_div, div_le_div_iff₀ A0 T0, eB]
  have := mul_le_mul_of_nonneg_left AT (mul_pos c0 H0).le
  linear_combination this
 set X := 2 * d * t with hX
 have X0 : 0 < X := mul_pos (by linarith) t0
 have E0 : 0 < exp X - 1 := sub_pos.2 (one_lt_exp_iff.2 X0)
 have FG : F ≤ (exp X - 1) / X := by
  refine le_trans (le_of_eq ?_) (ra_F (d := d) (by linarith) d1.le t0)
  have y4 : 4 * y = (r - 1) * (r + 1) := by linear_combination -rr
  have e4 : 4 * y * (d - 1 / 2) = (r - 1) * (r + 1) * (h / 2) := by rw [y4, hh]; ring
  rw [hF, hT, pw, ← hh, er, ec, e4]
  have : r - 1 ≠ 0 := by linarith
  have := dn.ne'
  have := h0'.ne'
  field_simp
  ring
 have big : (exp X - 1) * Gamma (d + 1 / 2) / √π ≤ N * s ^ d := by
  have a : exp X - 1 ≤ (4 * y) ^ d := by
   have e2 : exp (2 * t) = r ^ 2 := by rw [← er, ← exp_nat_mul]; norm_num
   have := rpow_add_le_add_rpow (a := 4 * y) (b := 1) (by positivity) zero_le_one d0.le d1.le
   rw [one_rpow, add_comm (4 * y), ← rr, ← e2, ← exp_mul,
    show 2 * t * d = X by rw [hX]; ring] at this
   linarith
  have b : N * s ^ d = (4 * y) ^ d * Gamma (d + 1 / 2) / √π := by
   rw [hN, hy, show 4 * (κ * s) = 4 * κ * s by ring, mul_rpow (by positivity : (0:ℝ) ≤ 4 * κ) hs.le]
   ring
  rw [b]
  gcongr
 set w := B / A with hw
 have w0 : 0 < w := H0.trans_le Hw
 have u2 : w - H ≤ w * (√X / 2) := by
  have a := wF.trans (mul_le_mul_of_nonneg_right FG H0.le)
  rw [div_mul_eq_mul_div, le_div_iff₀ X0] at a
  have b : w * (X / (exp X - 1)) ≤ H := by
   rw [← mul_div_assoc, div_le_iff₀ E0]
   linear_combination a
  have := mul_le_mul_of_nonneg_left (sqrt_bound X0) w0.le
  linear_combination this + b
 have u3 : (w - H) ^ 2 ≤ w ^ 2 * (X / 4) := by
  have := pow_le_pow_left₀ (sub_nonneg.2 Hw) u2 2
  rw [mul_pow, div_pow (√X), sq_sqrt X0.le] at this
  linear_combination this
 have u4 : w * X * N ≤ exp X - 1 := by
  have a := wN.trans FG
  rw [le_div_iff₀ X0] at a
  linear_combination a
 have u5 : w * X ≤ s ^ d * (√π / Gamma (d + 1 / 2)) := by
  refine le_of_mul_le_mul_right (u4.trans ?_) N0
  have := (div_le_iff₀ (sqrt_pos.2 pi_pos)).1 big
  rw [show s ^ d * (√π / Gamma (d + 1 / 2)) * N = N * s ^ d * √π / Gamma (d + 1 / 2) by
   ring, le_div_iff₀ G0]
  exact this
 refine u3.trans ?_
 have := mul_le_mul_of_nonneg_left u5 (show 0 ≤ w / 4 by positivity)
 refine le_trans (le_of_eq (by ring)) (this.trans_eq (by ring))
lemma ra_hol {α β p q t r : ℝ} {μ : Measure ℝ} (P : WP α β μ) (t0 : 0 ≤ t) (t1 : t ≤ 1)
  (e : (1 - t) * p + t * q = r) (ip : Integrable (fun x => x ^ p) μ) (iq : Integrable (fun x => x ^ q) μ)
  (ir : Integrable (fun x => x ^ r) μ) : Mom μ r ≤ Mom μ p ^ (1 - t) * Mom μ q ^ t := by
 have A := mom_pos P ip
 have B := mom_pos P iq
 set C := Mom μ p ^ (1 - t) * Mom μ q ^ t with hC
 have C0 : 0 < C := mul_pos (rpow_pos_of_pos A _) (rpow_pos_of_pos B _)
 have i := (ip.div_const (Mom μ p)).const_mul (C * (1 - t))
 have j := (iq.div_const (Mom μ q)).const_mul (C * t)
 refine (integral_mono_ae ir (i.add j) ?_).trans_eq ?_
 ·filter_upwards [mom_ae_pos P] with x hx
  have h := geom_mean_le_arith_mean2_weighted (sub_nonneg.2 t1) t0
   (div_nonneg (rpow_nonneg hx.le p) A.le) (div_nonneg (rpow_nonneg hx.le q) B.le) (sub_add_cancel 1 t)
  rw [div_rpow (rpow_nonneg hx.le _) A.le, div_rpow (rpow_nonneg hx.le _) B.le, ← rpow_mul hx.le,
   ← rpow_mul hx.le, div_mul_div_comm, ← rpow_add hx, mul_comm p, mul_comm q, e, ← hC,
   div_le_iff₀ C0] at h
  exact h.trans_eq (by simp only [Pi.add_apply]; ring)
 ·simp only [Pi.add_apply]
  rw [integral_add i j, integral_const_mul, integral_const_mul, integral_div, integral_div]
  change C * (1 - t) * (Mom μ p / Mom μ p) + C * t * (Mom μ q / Mom μ q) = C
  rw [div_self A.ne', div_self B.ne']; ring
lemma ra_H {α β : ℝ} {μ : Measure ℝ} (hb : -1 < β) (h0 : β ≤ 0) (h1 : α < 1) (h3 : 1 / 2 < α - β)
  (P : WP α β μ) (hn : Mom μ (1 + α) = 1) :
  log (Mom μ (2 + β)) - log (Mom μ (1 + β)) ≤ log 2 / (1 - β) ∧
   log 2 / (1 - β) - log 3 / 2 ≤ log (Mom μ (2 + β)) - log (Mom μ (1 + β)) ∧
   log (2 * Mom μ (1 + β)) ≤ (1 - α) * (log 3 + log (Mom μ (2 + β)) - log (Mom μ (1 + β))) ∧
   0 ≤ (α - β) * (log 2 / (1 - β)) + log (Mom μ (1 + β)) := by
 have I := fun p (p1 : α ≤ p) (p2 : p ≤ 2) => ra_int hb h0 h1 h3 P (Or.inr p1) p2
 have iH := ra_iH hb h0 h1 h3 P
 have iA := I (1 + α) (by linarith) (by linarith)
 have i2 := I 2 (by linarith) le_rfl
 have iK := I (2 + β) (by linarith) (by linarith)
 obtain ⟨i3, M3⟩ := ra_M3 hb h0 h1 h3 P hn
 have iN : Integrable (fun x => x ^ (2 + α)) μ := mom_between P iA i3 (by linarith) (by linarith)
 have M2 := mom_two P i2 iA iH
 have H0 : 0 < Mom μ (1 + β) := mom_pos P iH
 have K0 : 0 < Mom μ (2 + β) := mom_pos P iK
 have N0 : 0 < Mom μ (2 + α) := mom_pos P iN
 have M30 : 0 < Mom μ 3 := mom_pos P i3
 rw [hn, mul_one] at M2
 set H := Mom μ (1 + β)
 set K := Mom μ (2 + β)
 set N := Mom μ (2 + α)
 set l := log 2 / (1 - β) with hl
 have b1 : 1 - β ≠ 0 := by linarith
 have l2 : log 2 = (1 - β) * l := by rw [hl]; field_simp
 have t1 : 1 / (1 - β) ≤ 1 := by rw [div_le_one] <;> linarith
 have t0 : 0 ≤ 1 / (1 - β) := div_nonneg zero_le_one (by linarith)
 have KH : log K - log H ≤ l := by
  have := log_le_log K0 (ra_hol P (t := 1 / (1 - β)) t0 t1
   (p := 1 + β) (q := 2) (by field_simp; ring) iH i2 iK)
  rw [M2, log_mul (rpow_pos_of_pos H0 _).ne' (rpow_pos_of_pos (mul_pos two_pos H0) _).ne',
   log_rpow H0, log_rpow (mul_pos two_pos H0), log_mul two_ne_zero H0.ne'] at this
  have e : (1 - 1 / (1 - β)) * log H + 1 / (1 - β) * (log 2 + log H) = l + log H := by rw [hl]; ring
  linarith
 have a2 : 2 - α ≠ 0 := by linarith
 have s0 : 0 ≤ (1 - α) / (2 - α) := div_nonneg (by linarith) (by linarith)
 have s1 : (1 - α) / (2 - α) ≤ 1 := by rw [div_le_one] <;> linarith
 have up := ra_hol P s0 s1 (p := 1 + α) (q := 3) (r := 2) (by field_simp; ring) iA i3 i2
 have up' := ra_hol P (sub_nonneg.2 s1) (sub_le_self 1 s0) (p := 1 + α) (q := 3) (r := 2 + α)
  (by field_simp; ring) iA i3 iN
 have NM : Mom μ 2 * N ≤ Mom μ 3 := by
  refine (mul_le_mul up up' N0.le (by rw [hn, one_rpow, one_mul]; exact rpow_nonneg M30.le _)).trans_eq ?_
  rw [hn, one_rpow, one_rpow, one_mul, one_mul, ← rpow_add M30, add_sub_cancel, rpow_one]
 rw [M2, M3] at NM
 have c : Mom μ 3 ≤ 6 * K := by rw [M3]; linear_combination 3 * NM
 have c' := log_le_log M30 c
 rw [log_mul (by norm_num) K0.ne', show (6:ℝ) = 2 * 3 by norm_num,
  log_mul two_ne_zero three_ne_zero] at c'
 refine ⟨KH, ?_, ?_, ?_⟩
 ·have u0 : 0 ≤ -β / (1 - β) := div_nonneg (by linarith) (by linarith)
  have u1 : -β / (1 - β) ≤ 1 / 2 := by rw [div_le_iff₀ (by linarith)]; linarith
  have := log_le_log (by rw [M2]; positivity) (ra_hol P u0 (by linarith) (p := 2 + β) (q := 3)
   (r := 2) (by field_simp; ring) iK i3 i2)
  rw [M2, log_mul (rpow_pos_of_pos K0 _).ne' (rpow_pos_of_pos M30 _).ne', log_rpow K0,
   log_rpow M30, log_mul two_ne_zero H0.ne'] at this
  have d := mul_le_mul_of_nonneg_left c' u0
  have e : (1 - -β / (1 - β)) * log 2 = l := by rw [hl]; field_simp; ring
  have f := mul_le_mul_of_nonneg_right u1 (log_nonneg (show (1:ℝ) ≤ 3 by norm_num))
  linear_combination this + d + f - e
 ·have := log_le_log (by rw [M2]; positivity) (up.trans_eq (by rw [hn, one_rpow, one_mul]))
  rw [log_rpow M30, M2, div_mul_eq_mul_div, le_div_iff₀ (by linarith)] at this
  have d := mul_le_mul_of_nonneg_left c' (show 0 ≤ 1 - α by linarith)
  linear_combination this + d + (1 - α) * (log_mul two_ne_zero H0.ne').symm
 ·have t2 : (α - β) / (1 - β) ≤ 1 := by rw [div_le_one] <;> linarith
  have t3 : 0 ≤ (α - β) / (1 - β) := div_nonneg (by linarith) (by linarith)
  have low := ra_hol P t3 t2 (p := 1 + β) (q := 2) (r := 1 + α) (by field_simp; ring) iH i2 iA
  rw [hn, M2] at low
  have := log_le_log one_pos low
  rw [log_one, log_mul (rpow_pos_of_pos H0 _).ne' (rpow_pos_of_pos (mul_pos two_pos H0) _).ne',
   log_rpow H0, log_rpow (mul_pos two_pos H0), log_mul two_ne_zero H0.ne'] at this
  have e : (α - β) / (1 - β) * log 2 = (α - β) * l := by rw [hl]; ring
  linear_combination this + e
lemma ra_low {α β : ℝ} {μ : Measure ℝ} (hb : -1 < β) (h0 : β ≤ 0) (h1 : α < 1)
  (h3 : 1 / 2 < α - β) (P : WP α β μ) (hn : Mom μ (1 + α) = 1) :
  Tendsto (fun t => Tr μ β t / Tr μ α t) (𝓝[>] 0) (𝓝 (Mom μ (1 + β))) ∧
   ∀ s, 0 < s → Mom μ (1 + β) ≤ Tr μ β s / Tr μ α s := by
 have pos := mom_ae_pos P
 have iH := ra_iH hb h0 h1 h3 P
 have iA : Integrable (fun x => x ^ (1 + α)) μ :=
  ra_int hb h0 h1 h3 P (Or.inr (by linarith)) (by linarith)
 have L : Tendsto (fun t => Tr μ β t / Tr μ α t) (𝓝[>] 0) (𝓝 (Mom μ (1 + β))) := by
  have a := ra_tr_lim pos (p := β) (by rwa [add_comm])
  have b := ra_tr_lim pos (p := α) (by rwa [add_comm])
  rw [add_comm] at a
  rw [add_comm, hn] at b
  have l := a.div b one_ne_zero
  rw [div_one] at l
  refine l.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
  exact div_div_div_cancel_right₀ ht.ne' _ _
 refine ⟨L, fun s hs => le_of_tendsto L ?_⟩
 filter_upwards [Ioo_mem_nhdsGT hs] with t ht
 exact ratio_mono P (by linarith) ht.1 ht.2.le iA iH
lemma ra_h {α β s : ℝ} {μ : Measure ℝ} (hb : -1 < β) (h0 : β ≤ 0) (h1 : α < 1)
  (h3 : 1 / 2 < α - β) (P : WP α β μ) (hn : Mom μ (1 + α) = 1) (hs : 0 < s) :
  0 < hd β μ s ∧ hd β μ s < 1 ∧ Mom μ (1 + β) * hd β μ s ≤ s * Mom μ (2 + β) / 2 ∧
   Tr μ β s / s = Mom μ (1 + β) * (1 - hd β μ s) := by
 have pos := mom_ae_pos P
 have iH := ra_iH hb h0 h1 h3 P
 have iK : Integrable (fun x => x ^ (2 + β)) μ :=
  ra_int hb h0 h1 h3 P (Or.inr (by linarith)) (by linarith)
 have q := (ra_prof hb h0 h1 h3 P hn).1 s hs
 have H0 : 0 < Mom μ (1 + β) := mom_pos P iH
 have e : hd β μ s = 1 - Tr μ β s / s / Mom μ (1 + β) := by unfold hd; rw [div_div]
 have e' : Mom μ (1 + β) * hd β μ s = Mom μ (1 + β) - Tr μ β s / s := by
  rw [e]; field_simp
 refine ⟨?_, ?_, ?_, ?_⟩
 ·rw [e, sub_pos, div_lt_one H0]; exact q.2
 ·rw [e]; exact sub_lt_self _ (div_pos q.1 H0)
 ·have j : Integrable (fun x => k0 (s * x) * x ^ β) μ := ra_tr_int pos hs.le (by rwa [add_comm])
  have m : ∫ x, (x ^ (1 + β) - k0 (s * x) * x ^ β / s) ∂μ ≤ ∫ x, s / 2 * x ^ (2 + β) ∂μ := by
   refine integral_mono_ae (iH.sub (j.div_const s)) (iK.const_mul _) ?_
   filter_upwards [pos] with x hx
   have h := mul_pos hs hx
   have a : k1 (s * x) ≤ (s * x) ^ 2 / 2 := by
    rw [k1_eq_psi]
    exact (mul_le_mul_of_nonneg_left (psi_le_half h.le) (sq_nonneg _)).trans_eq (by ring)
   have c : x - k0 (s * x) / s ≤ s / 2 * x ^ 2 := by
    rw [sub_le_iff_le_add, ← sub_le_iff_le_add', le_div_iff₀ hs]
    unfold k1 at a; unfold k0; linear_combination a
   have := mul_le_mul_of_nonneg_right c (rpow_nonneg hx.le β)
   have a1 : x ^ (1 + β) = x * x ^ β := by rw [rpow_add hx, rpow_one]
   have a2 : x ^ (2 + β) = x ^ 2 * x ^ β := by rw [rpow_add hx, rpow_two]
   simp only [a1, a2]
   linear_combination this
  rw [integral_sub iH (j.div_const s), integral_div, integral_const_mul] at m
  rw [e']
  exact m.trans_eq (by unfold Mom; ring)
 ·rw [e]; field_simp; ring
theorem slope_deriv {α β s : ℝ} (hb : -1 < β) (h0 : β ≤ 0) (h1 : α < 1) (h3 : 1 / 2 < α - β)
   {μ : Measure ℝ} (P : WP α β μ) (hs : 0 < s) :
   HasDerivAt (fun t => Tr μ β t / Tr μ α t) (Tr μ β s / Tr μ α s * (Dl μ α s - Dl μ β s) / s) s := by
 have pos := mom_ae_pos P
 have iH := ra_iH hb h0 h1 h3 P
 have iA : Integrable (fun x => x ^ (1 + α)) μ :=
  ra_int hb h0 h1 h3 P (Or.inr (by linarith)) (by linarith)
 have A0 := ra_tr_pos P hs iA
 have B0 := ra_tr_pos P hs iH
 refine ((ra_deriv pos hs (by rwa [add_comm])).div (ra_deriv pos hs (by rwa [add_comm]))
  A0.ne').congr_deriv ?_
 unfold Dl
 have := hs.ne'
 have := A0.ne'
 have := B0.ne'
 field_simp
 ring
theorem slope_bound {α β s : ℝ} (hb : -1 < β) (h0 : β ≤ 0) (h1 : α < 1) (h3 : 1 / 2 < α - β)
    {μ : Measure ℝ} (P : WP α β μ) (hμ : Mom μ (1 + α) = 1) (hs : 0 < s) :
    0 < hd β μ s ∧ hd β μ s < 1 ∧ 0 ≤ Dl μ α s - Dl μ β s ∧
     Dl μ α s - Dl μ β s ≤ 2 * hd β μ s / (1 + hd β μ s) ^ 2 := by
 have := P.sfin
 have pos := mom_ae_pos P
 have I := fun p (p1 : α ≤ p) (p2 : p ≤ 2) => ra_int hb h0 h1 h3 P (Or.inr p1) p2
 have iH := ra_iH hb h0 h1 h3 P
 have iA := I (1 + α) (by linarith) (by linarith)
 have i2 := I 2 (by linarith) le_rfl
 have ib : Integrable (fun x => x ^ (β + 1)) μ := by rwa [add_comm]
 have ia : Integrable (fun x => x ^ (α + 1)) μ := by rwa [add_comm]
 obtain ⟨hp, hl, _, _⟩ := ra_h hb h0 h1 h3 P hμ hs
 have A0 := ra_tr_pos P hs iA
 have B0 := ra_tr_pos P hs iH
 have H0 : 0 < Mom μ (1 + β) := mom_pos P iH
 obtain ⟨prf, _, D, E⟩ := ra_prof hb h0 h1 h3 P hμ
 have q := prf s hs
 have ell : 0 ≤ Dl μ α s - Dl μ β s := by
  have m : MonotoneOn (fun t => Tr μ β t / Tr μ α t) (Ioi 0) := fun a ha b _ hab =>
   ratio_mono P (by linarith) ha hab iA iH
  have n := m.derivWithin_nonneg (x := s)
  rw [derivWithin_of_isOpen isOpen_Ioi (mem_Ioi.2 hs), (slope_deriv hb h0 h1 h3 P hs).deriv] at n
  exact nonneg_of_mul_nonneg_right ((div_nonneg_iff.1 n).resolve_right
   fun c => absurd c.2 (not_le.2 hs)).1 (div_pos B0 A0)
 refine ⟨hp, hl, ell, ?_⟩
 set T1 := ∫ x, x ^ ((1:ℝ) + 1) * exp (-(s * x)) ∂μ with hT1
 set Ta := ∫ x, x ^ (α + 1) * exp (-(s * x)) ∂μ with hTa
 set Tb := ∫ x, x ^ (β + 1) * exp (-(s * x)) ∂μ with hTb
 have i11 : Integrable (fun x => x ^ ((1:ℝ) + 1)) μ := by rwa [show (1:ℝ) + 1 = 2 by norm_num]
 have i0 : Integrable (fun x => x ^ ((0:ℝ) + 1)) μ := by
  rw [zero_add]; exact mom_int_one P
 have je : ∀ e : ℝ, Integrable (fun x => x ^ e) μ → Integrable (fun x => x ^ e * exp (-(s * x))) μ := by
  intro e i
  refine Integrable.mono' i ((measurable_id.pow_const _).mul
   (measurable_const.mul measurable_id).neg.exp).aestronglyMeasurable ?_
  filter_upwards [pos] with x hx
  rw [norm_of_nonneg (mul_nonneg (rpow_nonneg hx.le _) (exp_pos _).le)]
  exact mul_le_of_le_one_right (rpow_nonneg hx.le _)
   (exp_le_one_iff.2 (neg_nonpos.2 (mul_pos hs hx).le))
 have Ta0 : 0 ≤ Ta := integral_nonneg_of_ae (by
  filter_upwards [pos] with x hx
  exact mul_nonneg (rpow_nonneg hx.le _) (exp_pos _).le)
 have iden : s * T1 = Ta * Tr μ β s + Tr μ α s * Tb := by
  have L := (ra_dq pos hs i0).const_sub (Mom μ 1)
  have R := (ra_deriv pos hs i11).sub ((ra_deriv pos hs ia).mul
   ((ra_deriv pos hs ib).div (hasDerivAt_id s) hs.ne'))
  have e := L.unique (R.congr_of_eventuallyEq (by
   filter_upwards [Ioi_mem_nhds hs] with t ht
   exact (E t ht).2))
  simp only [id, Pi.div_apply, ← hT1, ← hTa, ← hTb] at e
  rw [(E s hs).1] at e
  have := hs.ne'
  field_simp at e
  refine mul_left_cancel₀ hs.ne' ?_
  linear_combination -e
 have cheb : T1 ≤ 2 * Mom μ (1 + β) * Ta := by
  have M2 : Mom μ 2 = 2 * Mom μ (1 + β) := by rw [mom_two P i2 iA iH, hμ, mul_one]
  have c := ra_cheb pos (je _ i11) i11 (je _ ia) ia (fun x y hx hxy => by
   have y0 := hx.trans_le hxy
   have p : x ^ (1 - α) ≤ y ^ (1 - α) := rpow_le_rpow hx.le hxy (by linarith)
   have k : exp (-(s * y)) ≤ exp (-(s * x)) :=
    exp_le_exp.2 (neg_le_neg (mul_le_mul_of_nonneg_left hxy hs.le))
   have ex : ∀ z : ℝ, 0 < z → z ^ ((1:ℝ) + 1) = z ^ (α + 1) * z ^ (1 - α) := fun z hz => by
    rw [← rpow_add hz]; congr 1; ring
   rw [ex x hx, ex y y0]
   have := mul_nonneg (mul_nonneg (mul_pos (rpow_pos_of_pos hx (α + 1))
    (rpow_pos_of_pos y0 (α + 1))).le (sub_nonneg.2 p)) (sub_nonneg.2 k)
   linear_combination this)
  have a : ∫ x, x ^ (α + 1) ∂μ = 1 := by rw [add_comm]; exact hμ
  have b : ∫ x, x ^ ((1:ℝ) + 1) ∂μ = 2 * Mom μ (1 + β) := by
   rw [show (1:ℝ) + 1 = 2 by norm_num]; exact M2
  rw [a, b, mul_one, ← hT1, ← hTa] at c
  exact c.trans_eq (mul_comm _ _)
 have JB := (ra_Dint pos hs ib).2
 rw [← hTb] at JB
 have Ds := D s hs
 rw [JB] at Ds
 have e1 : Dl μ α s = 1 - s * Ta / Tr μ α s := rfl
 have e2 : Dl μ β s = 1 - s * Tb / Tr μ β s := rfl
 have eh : hd β μ s = 1 - Tr μ β s / s / Mom μ (1 + β) := by unfold hd; rw [div_div]
 set H := Mom μ (1 + β) with hH
 set h := hd β μ s with hh
 set A := Tr μ α s with hA
 set B := Tr μ β s with hB
 have eB : B = H * (1 - h) * s := by rw [eh]; field_simp; ring
 have h1p : 0 < 1 + h := by linarith
 have Z : h / (1 + h) ≤ s * (0:ℝ) + (1 - s * Tb / B) := by
  rw [mul_zero, zero_add, one_sub_div B0.ne', div_le_div_iff₀ h1p B0]
  have : B / s = H * (1 - h) := by rw [eB]; field_simp
  rw [this] at Ds
  refine le_of_mul_le_mul_left ?_ H0
  linear_combination Ds
 rw [mul_zero, zero_add] at Z
 have k : A * Tb ≤ s * Ta * (H * (1 + h)) := by
  have := mul_le_mul_of_nonneg_left cheb hs.le
  have eq : A * Tb = s * T1 - Ta * B := by linear_combination -iden
  rw [eq, eB]; linear_combination this
 have H1 : 0 < H * (1 + h) := mul_pos H0 h1p
 have Y : Tb / (H * (1 + h)) ≤ s * Ta / A := by
  rw [div_le_div_iff₀ H1 A0]; linear_combination k
 have x : s * Tb / B = Tb / (H * (1 - h)) := by
  have : 1 - h ≠ 0 := by linarith
  rw [eB]; field_simp
 have e : Tb / (H * (1 + h)) = s * Tb / B * ((1 - h) / (1 + h)) := by
  have : 1 - h ≠ 0 := by linarith
  rw [x]; field_simp
 have z : s * Tb / B ≤ 1 / (1 + h) := by
  have : 1 / (1 + h) = 1 - h / (1 + h) := by field_simp; ring
  linarith
 have f := mul_le_mul_of_nonneg_right z (show 0 ≤ 2 * h / (1 + h) by
  exact div_nonneg (by linarith) h1p.le)
 have g : 1 / (1 + h) * (2 * h / (1 + h)) = 2 * h / (1 + h) ^ 2 := by field_simp
 have q : s * Tb / B * ((1 - h) / (1 + h)) = s * Tb / B - s * Tb / B * (2 * h / (1 + h)) := by
  field_simp; ring
 rw [e1, e2]
 linarith
lemma ra_t {α β s : ℝ} {μ : Measure ℝ} (hb : -1 < β) (h0 : β ≤ 0) (h1 : α < 1)
  (h3 : 1 / 2 < α - β) (P : WP α β μ) (hμ : Mom μ (1 + α) = 1) (hs : 0 < s) :
  s * (Mom μ (2 + β) / Mom μ (1 + β)) ≤ 2 * hd β μ s / (1 - hd β μ s) ^ 2 := by
 obtain ⟨hp, hl, _, hq⟩ := ra_h hb h0 h1 h3 P hμ hs
 have iH := ra_iH hb h0 h1 h3 P
 have iK : Integrable (fun x => x ^ (2 + β)) μ :=
  ra_int hb h0 h1 h3 P (Or.inr (by linarith)) (by linarith)
 have H0 : 0 < Mom μ (1 + β) := mom_pos P iH
 set h := hd β μ s with hh
 set H := Mom μ (1 + β) with hH
 set K := Mom μ (2 + β) with hK
 have h1m : 0 < 1 - h := by linarith
 have pos := mom_ae_pos P
 have mono := (ra_prof hb h0 h1 h3 P hμ).2.1
 have low : K / H / 2 ≤ h / (s * (1 - h) ^ 2) := by
  have lim : Tendsto (fun t => H * (H - Tr μ β t / t) / (t * (Tr μ β t / t) ^ 2)) (𝓝[>] 0)
    (𝓝 (K / H / 2)) := by
   have a : Tendsto (fun t => ∫ x, psi (t * x) * x ^ (2 + β) ∂μ) (𝓝[>] 0) (𝓝 (K / 2)) := by
    have : K / 2 = ∫ x, 1 / 2 * x ^ (2 + β) ∂μ := by
     rw [integral_const_mul, hK]; unfold Mom; ring
    rw [this]
    refine tendsto_integral_filter_of_dominated_convergence (fun x => x ^ (2 + β))
     (Eventually.of_forall fun t => ((continuous_psi.comp (continuous_id.const_mul t)).measurable.mul
      (measurable_id.pow_const _)).aestronglyMeasurable) ?_ iK ?_
    ·filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
     filter_upwards [pos] with x hx
     rw [norm_of_nonneg (mul_nonneg (psi_pos _).le (rpow_nonneg hx.le _))]
     exact mul_le_of_le_one_left (rpow_nonneg hx.le _)
      ((psi_le_half (mul_pos ht hx).le).trans (by norm_num))
    ·refine ae_of_all _ fun x => ?_
     have : Tendsto (fun t => psi (t * x)) (𝓝 0) (𝓝 (1 / 2)) := by
      have := (continuous_psi.comp (continuous_id.mul_const x)).tendsto 0
      simpa only [Function.comp_def, id, zero_mul, psi_zero] using this
     exact (this.mono_left nhdsWithin_le_nhds).mul_const _
   have b := ra_tr_lim pos (p := β) (by rwa [add_comm])
   rw [add_comm, ← hH] at b
   have l := (a.const_mul H).div (b.pow 2) (pow_ne_zero 2 H0.ne')
   rw [show H * (K / 2) / H ^ 2 = K / H / 2 by field_simp] at l
   refine l.congr' ?_
   filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
   have q := ((ra_prof hb h0 h1 h3 P hμ).1 t ht).1
   have j : Integrable (fun x => k0 (t * x) * x ^ β) μ := ra_tr_int pos ht.le (by rwa [add_comm])
   have ee : ∫ x, psi (t * x) * x ^ (2 + β) ∂μ = (H - Tr μ β t / t) / t := by
    have : H - Tr μ β t / t = ∫ x, (x ^ (1 + β) - k0 (t * x) * x ^ β / t) ∂μ := by
     rw [integral_sub iH (j.div_const t), integral_div]; rfl
    rw [this, ← integral_div]
    refine integral_congr_ae ?_
    filter_upwards [pos] with x hx
    have a1 : x ^ (1 + β) = x * x ^ β := by rw [rpow_add hx, rpow_one]
    have a2 : x ^ (2 + β) = x ^ 2 * x ^ β := by rw [rpow_add hx, rpow_two]
    have k' : k0 (t * x) = t * x - (t * x) ^ 2 * psi (t * x) := by
     rw [← k1_eq_psi]; unfold k0 k1; ring
    rw [a1, a2, k']
    field_simp
    ring
   simp only [Pi.div_apply]
   rw [ee]
   field_simp
  have le : K / H / 2 ≤ H * (H - Tr μ β s / s) / (s * (Tr μ β s / s) ^ 2) := by
   refine le_of_tendsto lim ?_
   filter_upwards [Ioo_mem_nhdsGT hs] with t ht
   exact mono ht.1 hs ht.2.le
  refine le.trans_eq ?_
  have : H - Tr μ β s / s = H * h := by rw [hq]; ring
  rw [this, hq]
  have := H0.ne'
  have := h1m.ne'
  field_simp
 rw [le_div_iff₀ (mul_pos hs (pow_pos h1m 2))] at low
 rw [le_div_iff₀ (pow_pos h1m 2)]
 linear_combination 2 * low
theorem lower_factor_bound {α β s : ℝ} (hb : -1 < β) (h0 : β ≤ 0) (h1 : α < 1) (h3 : 1 / 2 < α - β)
   {μ : Measure ℝ} (P : WP α β μ) (hμ : Mom μ (1 + α) = 1) (hs : 0 < s) :
   s ^ (-α) * Tr μ β s ≤ (6 * hd β μ s) ^ (1 - α) * (1 - hd β μ s) ^ (1 - 2 * (1 - α)) / 2 := by
 obtain ⟨hp, hl, hK, hq⟩ := ra_h hb h0 h1 h3 P hμ hs
 have iH := ra_iH hb h0 h1 h3 P
 have iK : Integrable (fun x => x ^ (2 + β)) μ :=
  ra_int hb h0 h1 h3 P (Or.inr (by linarith)) (by linarith)
 have H0 : 0 < Mom μ (1 + β) := mom_pos P iH
 have K0 : 0 < Mom μ (2 + β) := mom_pos P iK
 have c := (ra_H hb h0 h1 h3 P hμ).2.2.1
 have t := ra_t hb h0 h1 h3 P hμ hs
 have e : s ^ (-α) * Tr μ β s = s ^ (1 - α) * (Tr μ β s / s) := by
  rw [show 1 - α = -α + 1 by ring, rpow_add hs, rpow_one]; field_simp
 rw [e, hq]
 set h := hd β μ s with hh
 set H := Mom μ (1 + β)
 set K := Mom μ (2 + β)
 have h1m : 0 < 1 - h := by linarith
 have n0 : 0 < 1 - α := by linarith
 have x0 : 0 < s * (K / H) := mul_pos hs (div_pos K0 H0)
 have lt := log_le_log x0 t
 rw [log_mul hs.ne' (div_pos K0 H0).ne', log_div K0.ne' H0.ne',
  log_div (mul_pos two_pos hp).ne' (pow_pos h1m 2).ne', log_mul two_ne_zero hp.ne', log_pow] at lt
 push_cast at lt
 have L0 : 0 < s ^ (1 - α) * (H * (1 - h)) := mul_pos (rpow_pos_of_pos hs _) (mul_pos H0 h1m)
 have R0 : 0 < (6 * h) ^ (1 - α) * (1 - h) ^ (1 - 2 * (1 - α)) / 2 :=
  div_pos (mul_pos (rpow_pos_of_pos (by linarith) _) (rpow_pos_of_pos h1m _)) two_pos
 rw [← log_le_log_iff L0 R0, log_mul (rpow_pos_of_pos hs _).ne' (mul_pos H0 h1m).ne',
  log_mul H0.ne' h1m.ne', log_div (mul_pos (rpow_pos_of_pos (by linarith) _)
  (rpow_pos_of_pos h1m _)).ne' two_ne_zero, log_mul (rpow_pos_of_pos (by linarith) _).ne'
  (rpow_pos_of_pos h1m _).ne', log_rpow hs, log_rpow (by linarith), log_rpow h1m,
  show (6:ℝ) = 2 * 3 by norm_num, log_mul (by norm_num) hp.ne', log_mul two_ne_zero three_ne_zero]
 rw [log_mul two_ne_zero H0.ne'] at c
 have m := mul_le_mul_of_nonneg_left lt n0.le
 linear_combination c + m
theorem two_profile_h {α β s : ℝ} (hb : -1 < β) (h0 : β ≤ 0) (h1 : α < 1) (h3 : 1 / 2 < α - β)
    {μ ν : Measure ℝ} (P : WP α β μ) (Q : WP α β ν) (hμ : Mom μ (1 + α) = 1) (hν : Mom ν (1 + α) = 1)
    (hs : 0 < s) : hd β ν s ≤ 7 * hd β μ s / (4 * (1 - hd β μ s) ^ 2) := by
 have key : ∀ ρ : Measure ℝ, WP α β ρ → Mom ρ (1 + α) = 1 →
   0 < Mom ρ (1 + β) ∧ 0 < Mom ρ (2 + β) := fun ρ R _ =>
  ⟨mom_pos R (ra_iH hb h0 h1 h3 R),
   mom_pos R (ra_int hb h0 h1 h3 R (Or.inr (by linarith)) (by linarith))⟩
 obtain ⟨H0, K0⟩ := key μ P hμ
 obtain ⟨H1, K1⟩ := key ν Q hν
 have m0 := div_pos K0 H0
 have m1 := div_pos K1 H1
 have b : hd β ν s ≤ s / 2 * (Mom ν (2 + β) / Mom ν (1 + β)) := by
  have := (ra_h hb h0 h1 h3 Q hν hs).2.2.1
  rw [mul_div_assoc', le_div_iff₀ H1]
  linear_combination this
 obtain ⟨hp, hl, _, _⟩ := ra_h hb h0 h1 h3 P hμ hs
 have t := ra_t hb h0 h1 h3 P hμ hs
 have x := ra_H hb h0 h1 h3 P hμ
 have y := ra_H hb h0 h1 h3 Q hν
 have r : Mom ν (2 + β) / Mom ν (1 + β) ≤ 7 / 4 * (Mom μ (2 + β) / Mom μ (1 + β)) := by
  have c : log 3 / 2 ≤ log (7 / 4) := by
   have := log_le_log (by norm_num) (show (3:ℝ) ≤ (7 / 4) ^ 2 by norm_num)
   rw [log_pow] at this
   push_cast at this
   linarith
  rw [← log_le_log_iff m1 (mul_pos (by norm_num) m0), log_mul (by norm_num) m0.ne',
   log_div K1.ne' H1.ne', log_div K0.ne' H0.ne']
  linarith [x.2.1, y.1]
 set h := hd β μ s with hh
 have h1m : 0 < 1 - h := by linarith
 refine b.trans ?_
 have c := mul_le_mul_of_nonneg_left r (show 0 ≤ s / 2 by linarith)
 have e : 7 * h / (4 * (1 - h) ^ 2) = 7 / 8 * (2 * h / (1 - h) ^ 2) := by
  have := h1m.ne'
  field_simp
  ring
 rw [e]
 have d := mul_le_mul_of_nonneg_left t (show (0:ℝ) ≤ 7 / 8 by norm_num)
 linear_combination c + d
lemma ra_sc {t d n F : ℝ} (t0 : 0 < t) (n0 : 0 < n) (n1 : n ≤ 1) (d1 : 1 ≤ d) (d2 : n ≤ 2 - d)
  (F1 : 1 ≤ F) (a : t ≤ 1 → F ≤ 1 + t) (b : 1 ≤ t → F ≤ 2 * √t) :
  (F - 1) ^ 2 ≤ F * t ^ d * max (3/5) (1 - 8/5 * n) := by
 set R := max (3/5 : ℝ) (1 - 8/5 * n) with hR
 have R0 : 3/5 ≤ R := le_max_left _ _
 have R1 : 1 - 8/5 * n ≤ R := le_max_right _ _
 have td : 0 < t ^ d := rpow_pos_of_pos t0 _
 have key : ∀ G : ℝ, F ≤ G → (G - 1) ^ 2 ≤ G * t ^ d * R → (F - 1) ^ 2 ≤ F * t ^ d * R := by
  intro G FG h
  have G0 : 0 < G := by linarith
  refine le_of_mul_le_mul_right ?_ G0
  have x : (F - 1) ^ 2 * G ≤ (G - 1) ^ 2 * F := by
   have : 0 ≤ F * G - 1 := by
    have := mul_le_mul F1 (F1.trans FG) zero_le_one (zero_le_one.trans F1)
    linarith
   have := mul_nonneg (sub_nonneg.2 FG) this
   linear_combination this
  have y := mul_le_mul_of_nonneg_right h (zero_le_one.trans F1)
  exact x.trans (y.trans_eq (by ring))
 rcases le_total t 1 with ht | ht
 ·refine key (1 + t) (a ht) ?_
  have p : t ^ (2 - d) ≤ t ^ n := rpow_le_rpow_of_exponent_ge t0 ht d2
  have e : (1 + t - 1) ^ 2 = t ^ d * t ^ (2 - d) := by
   rw [← rpow_add t0, add_sub_cancel, rpow_two]; ring
  have m : t ^ n ≤ R * (1 + t) := by
   set y := t ^ (1/4 : ℝ) with hy
   have y0 : 0 ≤ y := rpow_nonneg t0.le _
   have y4 : y ^ 4 = t := by
    rw [hy, ← rpow_natCast, ← rpow_mul t0.le]; norm_num
   have q : y ≤ 3/5 * (1 + t) := by
    rw [← y4]
    nlinarith [sq_nonneg (y - 3/4), sq_nonneg (y + 3/4), sq_nonneg (y^2 - 9/16)]
   rcases le_total (1/4) n with h | h
   ·have := rpow_le_rpow_of_exponent_ge t0 ht h
    exact this.trans (q.trans (mul_le_mul_of_nonneg_right R0 (by linarith)))
   ·have g := geom_mean_le_arith_mean2_weighted (w₁ := 4 * n) (w₂ := 1 - 4 * n) (p₁ := y) (p₂ := 1)
     (by linarith) (by linarith) y0 zero_le_one (by ring)
    rw [one_rpow, mul_one, mul_one, hy, ← rpow_mul t0.le,
     show 1 / 4 * (4 * n) = n by ring, ← hy] at g
    have u := mul_le_mul_of_nonneg_left q (show 0 ≤ 4 * n by linarith)
    have v := mul_le_mul_of_nonneg_left (show (1:ℝ) ≤ 1 + t by linarith)
     (show 0 ≤ 1 - 4 * n by linarith)
    have w := mul_le_mul_of_nonneg_right R1 (show 0 ≤ 1 + t by linarith)
    have z := mul_nonneg n0.le t0.le
    nlinarith
  rw [e]
  exact (mul_le_mul_of_nonneg_left (p.trans m) td.le).trans_eq (by ring)
 ·refine key (2 * √t) (b ht) ?_
  set x := √t with hx
  have x1 : 1 ≤ x := one_le_sqrt.2 ht
  have xx : x ^ 2 = t := sq_sqrt t0.le
  have p : x ^ 2 ≤ t ^ d := by
   rw [xx]
   simpa only [rpow_one] using rpow_le_rpow_of_exponent_le ht d1
  have c : (2 * x - 1) ^ 2 ≤ 6/5 * x ^ 3 := by
   have := mul_nonneg (sq_nonneg (2 * x - 3)) (show 0 ≤ 8 * x - 3 by linarith)
   have := pow_nonneg (zero_le_one.trans x1) 3
   nlinarith
  have m := mul_le_mul p R0 (by norm_num) td.le
  have := mul_le_mul_of_nonneg_left m (show 0 ≤ 2 * x by linarith)
  linear_combination c + this
lemma ra_big {α β s : ℝ} {μ : Measure ℝ} (hb : -1 < β) (h0 : β ≤ 0) (h1 : α < 1)
  (hd1 : 1 ≤ α - β) (P : WP α β μ) (hn : Mom μ (1 + α) = 1) (hs : 0 < s) :
  (Tr μ β s / Tr μ α s - Mom μ (1 + β)) ^ 2
   ≤ Tr μ β s / Tr μ α s * (s ^ (α - β) * max (3/5) (1 - 8/5 * (1 - α))) := by
 have h3 : 1 / 2 < α - β := by linarith
 have pos := mom_ae_pos P
 have iH := ra_iH hb h0 h1 h3 P
 have iA : Integrable (fun x => x ^ (1 + α)) μ :=
  ra_int hb h0 h1 h3 P (Or.inr (by linarith)) (by linarith)
 have iK : Integrable (fun x => x ^ (2 + β)) μ :=
  ra_int hb h0 h1 h3 P (Or.inr (by linarith)) (by linarith)
 have H0 : 0 < Mom μ (1 + β) := mom_pos P iH
 have K0 : 0 < Mom μ (2 + β) := mom_pos P iK
 obtain ⟨L, low⟩ := ra_low hb h0 h1 h3 P hn
 set H := Mom μ (1 + β) with hH
 set m := Mom μ (2 + β) / H with hm
 have m0 : 0 < m := div_pos K0 H0
 set w := fun t => Tr μ β t / Tr μ α t with hw
 have w0 : ∀ t, 0 < t → 0 < w t := fun t ht => H0.trans_le (low t ht)
 set l := fun t => Dl μ α t - Dl μ β t with hl
 have dw : ∀ t, 0 < t → HasDerivAt w (w t * l t / t) t := fun t ht => slope_deriv hb h0 h1 h3 P ht
 have ell : ∀ t, 0 < t → l t ≤ 1 / 2 ∧ l t * (1 + t * m) ≤ t * m := by
  intro t ht
  obtain ⟨hp, hl1, l0, lb⟩ := slope_bound hb h0 h1 h3 P hn ht
  have small := (ra_h hb h0 h1 h3 P hn ht).2.2.1
  set h := hd β μ t
  have th : 2 * h ≤ t * m := by
   rw [hm, mul_div_assoc', le_div_iff₀ H0]
   linear_combination 2 * small
  have p : 0 < (1 + h) ^ 2 := by positivity
  change l t ≤ _ at lb
  rw [le_div_iff₀ p] at lb
  have q : l t * (1 + h) ^ 2 ≤ 2 * h := lb
  refine ⟨le_of_mul_le_mul_right ?_ p, le_of_mul_le_mul_right ?_ p⟩
  ·nlinarith [sq_nonneg (1 - h)]
  ·have a := mul_le_mul_of_nonneg_right q (show 0 ≤ 1 + t * m by positivity)
   have b := mul_le_mul_of_nonneg_left (show 1 ≤ 1 + h ^ 2 by nlinarith) (mul_pos ht m0).le
   nlinarith
 have B1' : ∀ s, 0 < s → w s ≤ H * (1 + s * m) := by
  intro s hs
  set G := fun t => w t / (1 + t * m) with hG
  have dG : ∀ t, 0 < t → ∃ g, HasDerivAt G g t ∧ g ≤ 0 := by
   intro t ht
   have den : 0 < 1 + t * m := by positivity
   refine ⟨_, (dw t ht).div (((hasDerivAt_id t).mul_const m).const_add 1) den.ne', ?_⟩
   refine div_nonpos_of_nonpos_of_nonneg ?_ (sq_nonneg _)
   have e : w t * l t / t * (1 + t * m) - w t * (1 * m)
     = w t / t * (l t * (1 + t * m) - t * m) := by
    have := ht.ne'
    field_simp
   rw [e]
   exact mul_nonpos_of_nonneg_of_nonpos (div_pos (w0 t ht) ht).le (sub_nonpos.2 (ell t ht).2)
  have A : AntitoneOn G (Ioi 0) := by
   refine antitoneOn_of_deriv_nonpos (convex_Ioi 0)
    (fun t ht => (dG t ht).choose_spec.1.continuousAt.continuousWithinAt) (fun t ht => ?_) fun t ht => ?_
   all_goals
    obtain ⟨g, d, n⟩ := dG t (interior_subset (s := Ioi (0:ℝ)) ht)
   ·exact d.differentiableAt.differentiableWithinAt
   ·rw [d.deriv]; exact n
  have lim : Tendsto G (𝓝[>] 0) (𝓝 H) := by
   have c : Tendsto (fun t : ℝ => 1 + t * m) (𝓝[>] 0) (𝓝 1) := by
    have := (((continuous_id.mul_const m).const_add 1).tendsto (0:ℝ))
    simp only [id, zero_mul, add_zero] at this
    exact this.mono_left nhdsWithin_le_nhds
   have := L.div c one_ne_zero
   rwa [div_one] at this
  have : G s ≤ H := by
   refine ge_of_tendsto lim ?_
   filter_upwards [Ioo_mem_nhdsGT hs] with t ht
   exact A ht.1 hs ht.2.le
  rwa [hG, div_le_iff₀ (by positivity)] at this
 have B1 := B1' s hs
 have B2 : 1 ≤ s * m → w s ≤ H * (2 * √(s * m)) := by
  intro sm
  set G := fun t => w t / √t with hG
  have dG : ∀ t, 0 < t → ∃ g, HasDerivAt G g t ∧ g ≤ 0 := by
   intro t ht
   have r0 : 0 < √t := sqrt_pos.2 ht
   refine ⟨_, (dw t ht).div (hasDerivAt_sqrt ht.ne') r0.ne', ?_⟩
   refine div_nonpos_of_nonpos_of_nonneg ?_ (sq_nonneg _)
   have e : w t * l t / t * √t - w t * (1 / (2 * √t)) = w t / √t * (l t - 1 / 2) := by
    have rr := sq_sqrt ht.le
    generalize √t = r at rr r0 ⊢
    subst rr
    have := r0.ne'
    field_simp
   rw [e]
   exact mul_nonpos_of_nonneg_of_nonpos (div_pos (w0 t ht) r0).le (sub_nonpos.2 (ell t ht).1)
  have A : AntitoneOn G (Ioi 0) := by
   refine antitoneOn_of_deriv_nonpos (convex_Ioi 0)
    (fun t ht => (dG t ht).choose_spec.1.continuousAt.continuousWithinAt) (fun t ht => ?_) fun t ht => ?_
   all_goals
    obtain ⟨g, d, n⟩ := dG t (interior_subset (s := Ioi (0:ℝ)) ht)
   ·exact d.differentiableAt.differentiableWithinAt
   ·rw [d.deriv]; exact n
  set u := 1 / m with hu
  have u0 : 0 < u := one_div_pos.2 m0
  have us : u ≤ s := by rw [hu, div_le_iff₀ m0]; exact sm
  have a : G s ≤ G u := A u0 hs us
  have wu : w u ≤ H * 2 := by
   have um : u * m = 1 := by rw [hu]; field_simp
   have := B1' u u0
   rwa [um, one_add_one_eq_two] at this
  have e : √(s * m) = √s / √u := by
   rw [hu, sqrt_div zero_le_one, sqrt_one, sqrt_mul hs.le, div_div_eq_mul_div, div_one]
  have su := sqrt_pos.2 u0
  have ss := sqrt_pos.2 hs
  have := a.trans (div_le_div_of_nonneg_right wu su.le)
  rw [hG, div_le_iff₀ ss] at this
  rw [e]
  exact this.trans_eq (by ring)
 have Hm : H ≤ m ^ (-(α - β)) := by
  have d0 : 0 < α - β := by linarith
  have t1 : 1 / (α - β) ≤ 1 := by rw [div_le_one d0]; exact hd1
  have := log_le_log K0 (ra_hol P (t := 1 / (α - β)) (one_div_pos.2 d0).le t1 (p := 1 + β)
   (q := 1 + α) (r := 2 + β) (by
    have : α - β ≠ 0 := d0.ne'
    field_simp; ring) iH iA iK)
  rw [hn, one_rpow, mul_one, ← hH, log_rpow H0] at this
  have c := mul_le_mul_of_nonneg_left this d0.le
  have e : (α - β) * ((1 - 1 / (α - β)) * log H) = (α - β - 1) * log H := by
   have : α - β ≠ 0 := d0.ne'
   field_simp
  rw [← log_le_log_iff H0 (rpow_pos_of_pos m0 _), log_rpow m0, hm,
   log_div K0.ne' H0.ne']
  linear_combination c + e
 have Hw := low s hs
 change (w s - H) ^ 2 ≤ w s * (s ^ (α - β) * _)
 have ws := w0 s hs
 set F := w s / H with hF
 have eF : w s = H * F := by rw [hF]; field_simp
 have F1 : 1 ≤ F := by rw [hF, one_le_div H0]; exact Hw
 have sm : 0 < s * m := mul_pos hs m0
 have c := ra_sc (t := s * m) (d := α - β) (n := 1 - α) (F := F) sm (by linarith) (by linarith) hd1
  (by linarith) F1 (fun _ => by rw [hF, div_le_iff₀ H0, mul_comm]; exact B1)
  (fun h => by rw [hF, div_le_iff₀ H0, mul_comm _ H]; exact B2 h)
 set R := max (3/5 : ℝ) (1 - 8/5 * (1 - α))
 have R0 : 0 ≤ R := le_trans (by norm_num) (le_max_left _ _)
 have Hm' : H * (s * m) ^ (α - β) ≤ s ^ (α - β) := by
  rw [mul_rpow hs.le m0.le]
  have := mul_le_mul_of_nonneg_right Hm (rpow_nonneg m0.le (α - β))
  rw [← rpow_add m0, neg_add_cancel, rpow_zero] at this
  have := mul_le_mul_of_nonneg_left this (rpow_nonneg hs.le (α - β))
  linear_combination this
 rw [eF]
 have x := mul_le_mul_of_nonneg_left c (sq_nonneg H)
 have y := mul_le_mul_of_nonneg_left Hm' (mul_nonneg (mul_nonneg H0.le (zero_le_one.trans F1)) R0)
 linear_combination x + y
lemma ra_comb {H K w v S c : ℝ} (H0 : 0 < H) (K0 : 0 < K) (Hw : H ≤ w) (Kv : K ≤ v) (S0 : 0 ≤ S)
  (x : (w - H) ^ 2 ≤ w * S) (y : (v - K) ^ 2 ≤ v * S) (l : |log H - log K| ≤ 4 * c) :
  (√(w * v) - √(H * K)) ^ 2 ≤ √(w * v) * S * cosh c ^ 2 := by
 have one : ∀ H w : ℝ, 0 < H → H ≤ w → (w - H) ^ 2 ≤ w * S → ∃ a h : ℝ, 0 < h ∧ h ≤ a ∧
   a ^ 2 - h ^ 2 ≤ a * √S ∧ h ^ 2 = H ∧ a ^ 2 = w := by
  intro H w h Hw B
  have w0 := h.trans_le Hw
  refine ⟨√w, √H, sqrt_pos.2 h, sqrt_le_sqrt Hw, ?_, sq_sqrt h.le, sq_sqrt w0.le⟩
  rw [sq_sqrt w0.le, sq_sqrt h.le, ← sqrt_mul w0.le]
  exact le_sqrt_of_sq_le B
 obtain ⟨a, h, h0', ha, ea, eh, ew⟩ := one H w H0 Hw x
 obtain ⟨b, k, k0', hb, eb, ek, ev⟩ := one K v K0 Kv y
 have a0 := h0'.trans_le ha
 have b0 := k0'.trans_le hb
 have W : √(w * v) = a * b := by rw [← ew, ← ev, ← mul_pow, sqrt_sq (by positivity)]
 have W0 : √(H * K) = h * k := by rw [← eh, ← ek, ← mul_pow, sqrt_sq (by positivity)]
 have gap : (h + k) ^ 2 ≤ 4 * (h * k) * cosh c ^ 2 := by
  rw [← eh, ← ek, log_pow, log_pow] at l
  push_cast at l
  have z := abs_le.1 l
  have c' : cosh ((log h - log k) / 2) ^ 2 ≤ cosh c ^ 2 := by
   refine pow_le_pow_left₀ (cosh_pos _).le (cosh_le_cosh.2 ((abs_le.2 ?_).trans (le_abs_self _))) 2
   constructor <;> linarith [z.1, z.2]
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left c' (by positivity))
  have q : exp ((log h - log k) / 2) ^ 2 = h / k := by
   rw [← exp_nat_mul, Nat.cast_ofNat, mul_div_cancel₀ _ two_ne_zero, exp_sub, exp_log h0', exp_log k0']
  rw [cosh_eq, exp_neg]
  set x := exp ((log h - log k) / 2) with hx
  have x0 : 0 < x := exp_pos _
  have e : h = x ^ 2 * k := by rw [q]; field_simp
  rw [e]; field_simp; ring
 have key : (a * b - h * k) * (a * k + b * h) ≤ a * b * √S * (h + k) := by
  have x := mul_le_mul_of_nonneg_left ea (mul_nonneg b0.le k0'.le)
  have y := mul_le_mul_of_nonneg_left eb (mul_nonneg a0.le h0'.le)
  linear_combination x + y
 have am : 4 * (a * b) * (h * k) ≤ (a * k + b * h) ^ 2 := by linear_combination sq_nonneg (a * k - b * h)
 have le : h * k ≤ a * b := mul_le_mul ha hb k0'.le a0.le
 have sq := pow_le_pow_left₀ (mul_nonneg (sub_nonneg.2 le) (by positivity)) key 2
 rw [W, W0]
 refine le_of_mul_le_mul_right ?_ (show 0 < 4 * (a * b) * (h * k) by positivity)
 refine (mul_le_mul_of_nonneg_left am (sq_nonneg _)).trans ?_
 rw [← mul_pow]
 refine sq.trans ?_
 rw [mul_pow, mul_pow (a * b), sq_sqrt S0]
 exact (mul_le_mul_of_nonneg_left gap (by positivity)).trans_eq (by ring)
lemma ra_logH {α β : ℝ} {μ : Measure ℝ} (hb : -1 < β) (h0 : β ≤ 0) (h1 : α < 1)
  (h3 : 1 / 2 < α - β) (P : WP α β μ) (hn : Mom μ (1 + α) = 1) :
  -((α - β) * (log 2 / (1 - β))) ≤ log (Mom μ (1 + β)) ∧
   log (Mom μ (1 + β)) ≤ (1 - α) * log 3 - (α - β) * (log 2 / (1 - β)) := by
 obtain ⟨a, _, c, d⟩ := ra_H hb h0 h1 h3 P hn
 have H0 : 0 < Mom μ (1 + β) := mom_pos P (ra_iH hb h0 h1 h3 P)
 refine ⟨by linarith, ?_⟩
 rw [log_mul two_ne_zero H0.ne'] at c
 have e : log 2 = (1 - β) * (log 2 / (1 - β)) := by
  have : 1 - β ≠ 0 := by linarith
  field_simp
 have m := mul_le_mul_of_nonneg_left a (show 0 ≤ 1 - α by linarith)
 linear_combination c + m - e
theorem ratio_pos {α β s : ℝ} (hb : -1 < β) (h0 : β ≤ 0) (ha : 0 ≤ α) (h1 : α < 1) (h3 : 1 / 2 < α - β)
    {μ ν : Measure ℝ} (P : WP α β μ) (Q : WP α β ν) (hμ : Mom μ (1 + α) = 1) (hν : Mom ν (1 + α) = 1)
    (hs : 0 < s) :
    (Wg α β μ ν s - sqrt (Mom μ (1 + β) * Mom ν (1 + β))) ^ 2
     ≤ Rp α β * (Wg α β μ ν s * s ^ (α - β)) := by
 have R0' : 0 ≤ R0 α β := by
  unfold R0
  split_ifs
  ·exact div_nonneg (sqrt_nonneg _)
    (mul_nonneg (by norm_num) (Gamma_pos_of_pos (by linarith)).le)
  ·exact le_trans (by norm_num) (le_max_left _ _)
 set S := s ^ (α - β) * R0 α β with hS
 have S0 : 0 ≤ S := mul_nonneg (rpow_nonneg hs.le _) R0'
 have one : ∀ ρ : Measure ℝ, WP α β ρ → Mom ρ (1 + α) = 1 → 0 < Mom ρ (1 + β) ∧
   Mom ρ (1 + β) ≤ Tr ρ β s / Tr ρ α s ∧
   (Tr ρ β s / Tr ρ α s - Mom ρ (1 + β)) ^ 2 ≤ Tr ρ β s / Tr ρ α s * S := by
  intro ρ R hn
  refine ⟨mom_pos R (ra_iH hb h0 h1 h3 R), (ra_low hb h0 h1 h3 R hn).2 s hs, ?_⟩
  rw [hS]
  unfold R0
  split_ifs with d
  ·exact (ra_one hb h0 h1 d h3 R hn hs).2.trans_eq (by ring)
  ·exact ra_big hb h0 h1 (not_lt.1 d) R hn hs
 obtain ⟨H0, Hw, x⟩ := one μ P hμ
 obtain ⟨K0, Kv, y⟩ := one ν Q hν
 have l : |log (Mom μ (1 + β)) - log (Mom ν (1 + β))| ≤ 4 * ((1 - α) * (log 3 / 4)) := by
  have a := ra_logH hb h0 h1 h3 P hμ
  have b := ra_logH hb h0 h1 h3 Q hν
  rw [abs_le]
  constructor <;> linarith [a.1, a.2, b.1, b.2]
 refine (ra_comb H0 K0 Hw Kv S0 x y l).trans ?_
 have c : cosh ((1 - α) * (log 3 / 4)) ^ 2 ≤ 1 + 2/25 * (1 - α) ^ 2 := by
  set c := log 3 / 4 with hc
  have c0 : 0 ≤ c := div_nonneg (log_nonneg (by norm_num)) (by norm_num)
  have cv : ConvexOn ℝ (Ici 0) sinh := by
   refine MonotoneOn.convexOn_of_deriv (convex_Ici 0) (by fun_prop) (by fun_prop) ?_
   rw [Real.deriv_sinh, interior_Ici]
   exact fun a (ha : 0 < a) b (hb : 0 < b) h => cosh_le_cosh.2 (by rwa [abs_of_pos ha, abs_of_pos hb])
  have a := cv.2 (mem_Ici.2 c0) self_mem_Ici (show 0 ≤ 1 - α by linarith) ha (by ring)
  simp only [smul_eq_mul, mul_zero, add_zero, sinh_zero] at a
  have b : sinh c ^ 2 ≤ 2/25 := by
   have u4 : exp c ^ 2 = √3 := by
    rw [← exp_nat_mul, sqrt_eq_rpow, rpow_def_of_pos (by norm_num)]
    congr 1; rw [hc]; push_cast; ring
   have r3 : √3 ^ 2 = 3 := sq_sqrt (by norm_num)
   have r0 : 0 < √3 := by positivity
   have r1 : 1.73 ≤ √3 := le_sqrt_of_sq_le (by norm_num)
   have r2 : √3 ≤ 1.74 := (sqrt_le_left (by norm_num)).2 (by norm_num)
   have e : sinh c ^ 2 = (√3 - 2 + (√3)⁻¹) / 4 := by
    rw [← u4, sinh_eq, exp_neg]
    have := (exp_pos c).ne'
    field_simp
    ring
   have i : (√3)⁻¹ = √3 / 3 := by
    rw [inv_eq_one_div, div_eq_div_iff r0.ne' (by norm_num)]; linear_combination -r3
   rw [e, i]; linarith
  have s0 : 0 ≤ sinh ((1 - α) * c) := sinh_nonneg_iff.2 (mul_nonneg (by linarith) c0)
  have d := pow_le_pow_left₀ s0 a 2
  rw [mul_pow] at d
  have e := mul_le_mul_of_nonneg_left b (sq_nonneg (1 - α))
  rw [cosh_sq]; linarith
 have W0 : 0 ≤ Wg α β μ ν s := sqrt_nonneg _
 exact (mul_le_mul_of_nonneg_left c (mul_nonneg W0 S0)).trans_eq (by unfold Rp; rw [hS]; ring)
lemma ra_tr_top {ν : Measure ℝ} (pos : ∀ᵐ x ∂ν, 0 < x) {p : ℝ}
  (i : Integrable (fun x => x ^ p) ν) : Tendsto (Tr ν p) atTop (𝓝 (Mom ν p)) ∧
   ∀ s, 0 < s → Tr ν p s ≤ Mom ν p := by
 have m : ∀ t : ℝ, AEStronglyMeasurable (fun x => k0 (t * x) * x ^ p) ν := fun t =>
  ((continuous_k0.comp (continuous_const.mul continuous_id)).measurable.mul
   (measurable_id.pow_const p)).aestronglyMeasurable
 have b : ∀ t, 0 < t → ∀ᵐ x ∂ν, ‖k0 (t * x) * x ^ p‖ ≤ x ^ p := by
  intro t ht
  filter_upwards [pos] with x hx
  rw [norm_of_nonneg (mul_nonneg (k0_nonneg (mul_pos ht hx).le) (rpow_nonneg hx.le _))]
  exact mul_le_of_le_one_left (rpow_nonneg hx.le _) (k0_le_one _)
 constructor
 ·refine tendsto_integral_filter_of_dominated_convergence (fun x => x ^ p) (Eventually.of_forall m)
   ?_ i ?_
  ·filter_upwards [eventually_gt_atTop (0:ℝ)] with t ht using b t ht
  ·filter_upwards [pos] with x hx
   have : Tendsto (fun t => k0 (t * x)) atTop (𝓝 (1 - 0)) :=
    (tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_id.atTop_mul_const hx)).const_sub 1
   rw [sub_zero] at this
   have := this.mul_const (x ^ p)
   rw [one_mul] at this
   exact this
 ·intro s hs
  refine integral_mono_ae (i.mono' (m s) (b s hs)) i ?_
  filter_upwards [pos] with x hx
  exact mul_le_of_le_one_left (rpow_nonneg hx.le _) (k0_le_one _)
lemma ra_negone {α β s : ℝ} {μ : Measure ℝ} (hb : -1 < β) (ha : α < 0) (h3 : 1 / 2 < α - β)
  (P : WP α β μ) (hn : Mom μ (1 + α) = 1) (hs : 0 < s) :
  log (Mom μ (1 + β)) ≤ -((α - β) / (1 - β) * log (Tr μ β s / Tr μ α s / Mom μ (1 + β))) ∧
   -(log 2 / 2) ≤ log (Mom μ (1 + β)) ∧ log (Mom μ (1 + β)) ≤ 0 ∧
   Tr μ β s / Tr μ α s / Mom μ (1 + β) ≤ 2 ∧
   s ^ (-α) * Tr μ β s ≤ s ^ (-α) * 2 ^ (-α / (1 - α)) := by
 have h0 : β ≤ 0 := by linarith
 have h1 : α < 1 := by linarith
 have bn : β < 0 := by linarith
 have := P.sfin
 have pos := mom_ae_pos P
 have I := fun p (p2 : p ≤ 2) => ra_int hb h0 h1 h3 P (p := p) (Or.inl bn) p2
 have iH := I (1 + β) (by linarith)
 have iA := I (1 + α) (by linarith)
 have i2 := I 2 le_rfl
 have ia := I α (by linarith)
 have ib := I β (by linarith)
 have i0 := I 0 (by norm_num)
 have H0 : 0 < Mom μ (1 + β) := mom_pos P iH
 have A0 : 0 < Mom μ α := mom_pos P ia
 have B0 : 0 < Mom μ β := mom_pos P ib
 have N0 : 0 < Mom μ 0 := mom_pos P i0
 have d0 : 0 < α - β := by linarith
 have d1 : α - β ≤ 1 := by linarith
 have M2 := mom_two P i2 iA iH
 rw [hn, mul_one] at M2
 obtain ⟨La, ua⟩ := ra_tr_top pos ia
 obtain ⟨Lb, ub⟩ := ra_tr_top pos ib
 have E := (ra_prof hb h0 h1 h3 P hn).2.2.2
 have AB : Mom μ 0 = Mom μ α * Mom μ β := by
  have a : Tendsto (fun t => ∫ x, ra_d (t * x) * x ^ (0:ℝ) ∂μ) atTop (𝓝 (Mom μ α * Mom μ β)) := by
   refine (La.mul Lb).congr' ?_
   filter_upwards [eventually_gt_atTop (0:ℝ)] with t ht using (E t ht).1.symm
  have b : Tendsto (fun t => ∫ x, ra_d (t * x) * x ^ (0:ℝ) ∂μ) atTop (𝓝 (Mom μ 0)) := by
   refine tendsto_integral_filter_of_dominated_convergence (fun x => x ^ (0:ℝ))
    (Eventually.of_forall fun t => (Continuous.measurable (by unfold ra_d; fun_prop :
     Continuous fun x => ra_d (t * x))).mul (measurable_id.pow_const _) |>.aestronglyMeasurable)
    ?_ i0 ?_
   ·filter_upwards [eventually_gt_atTop (0:ℝ)] with t ht
    filter_upwards [pos] with x hx
    have h := mul_pos ht hx
    rw [rpow_zero, mul_one, norm_of_nonneg (ra_d_pos h).le]
    exact sub_le_self _ (mul_nonneg (by linarith) (exp_pos _).le)
   ·filter_upwards [pos] with x hx
    have u := tendsto_id.atTop_mul_const hx
    have c : Tendsto (fun v : ℝ => 1 - (1 + v) * exp (-v)) atTop (𝓝 (1 - (0 + 0))) := by
     have p := tendsto_pow_mul_exp_neg_atTop_nhds_zero 1
     simp only [pow_one] at p
     refine ((tendsto_exp_neg_atTop_nhds_zero.add p).const_sub 1).congr fun v => ?_
     ring
    rw [add_zero, sub_zero] at c
    have q := (c.comp u).mul_const (x ^ (0:ℝ))
    rw [one_mul] at q
    exact q
  exact tendsto_nhds_unique b a
 have logs : ∀ {r p q t : ℝ}, 0 ≤ t → t ≤ 1 → (1 - t) * p + t * q = r →
   Integrable (fun x => x ^ p) μ → Integrable (fun x => x ^ q) μ → Integrable (fun x => x ^ r) μ →
   log (Mom μ r) ≤ (1 - t) * log (Mom μ p) + t * log (Mom μ q) := by
  intro r p q t t0 t1 e ip iq ir
  have p0 := mom_pos P ip
  have q0 := mom_pos P iq
  have := log_le_log (mom_pos P ir) (ra_hol P t0 t1 e ip iq ir)
  rwa [log_mul (rpow_pos_of_pos p0 _).ne' (rpow_pos_of_pos q0 _).ne', log_rpow p0, log_rpow q0] at this
 have c1 := logs (r := 0) (p := α) (q := 1 + α) (t := -α) (by linarith) (by linarith) (by ring)
  ia iA i0
 have a2 : 2 - α ≠ 0 := by linarith
 have c2 := logs (r := 1 + α) (p := α) (q := 2) (t := 1 / (2 - α)) (div_nonneg zero_le_one (by linarith))
  (by rw [div_le_one] <;> linarith) (by field_simp; ring) ia i2 iA
 have c3 := logs (r := 1 + β) (p := α) (q := 1 + α) (t := 1 + β - α) (by linarith) (by linarith)
  (by ring) ia iA iH
 rw [hn, log_one, AB, log_mul A0.ne' B0.ne'] at c1
 rw [hn, log_one, M2, log_mul two_ne_zero H0.ne'] at c2
 rw [hn, log_one, mul_zero, add_zero] at c3
 have n0 : 0 < 1 - α := by linarith
 have An : -(log 2 + log (Mom μ (1 + β))) ≤ (1 - α) * log (Mom μ α) := by
  have := mul_le_mul_of_nonneg_left c2 (show 0 ≤ 2 - α by linarith)
  have e : (2 - α) * ((1 - 1 / (2 - α)) * log (Mom μ α) + 1 / (2 - α) * (log 2 + log (Mom μ (1 + β))))
   = (1 - α) * log (Mom μ α) + (log 2 + log (Mom μ (1 + β))) := by field_simp; ring
  linarith
 have Bb : log (Mom μ β) ≤ α * log (Mom μ α) := by linear_combination c1
 have HA : log (Mom μ (1 + β)) ≤ (α - β) * log (Mom μ α) := by linear_combination c3
 obtain ⟨_, low⟩ := ra_low hb h0 h1 h3 P hn
 have Hw := low s hs
 have w0 := H0.trans_le Hw
 set w := Tr μ β s / Tr μ α s with hw
 set H := Mom μ (1 + β) with hH
 have top : w ≤ Mom μ β / Mom μ α := by
  have l := Lb.div La A0.ne'
  refine ge_of_tendsto l ?_
  filter_upwards [eventually_ge_atTop s] with t ht
  exact ratio_mono P (by linarith) hs ht iA iH
 have lF : log (w / H) ≤ -(1 - α) * log (Mom μ α) - log H := by
  have := log_le_log w0 top
  rw [log_div B0.ne' A0.ne'] at this
  rw [log_div w0.ne' H0.ne']
  linarith
 have F1 : 0 ≤ log (w / H) := log_nonneg ((one_le_div H0).2 Hw)
 have low2 : -(log 2 / 2) ≤ log H := by
  have a := (ra_logH hb h0 h1 h3 P hn).1
  have e : (α - β) * (log 2 / (1 - β)) ≤ log 2 / 2 := by
   rw [mul_div_assoc', div_le_div_iff₀ (by linarith) two_pos]
   have := mul_le_mul_of_nonneg_left (show 2 * (α - β) ≤ 1 - β by linarith)
    (log_nonneg (show (1:ℝ) ≤ 2 by norm_num))
   linear_combination this
  linarith
 have key : (α - β) * log (w / H) ≤ -(1 - β) * log H := by
  have a := mul_le_mul_of_nonneg_left lF d0.le
  have b := mul_le_mul_of_nonneg_left HA n0.le
  linear_combination a + b
 have H1 : log H ≤ 0 := by
  have := mul_nonneg d0.le F1
  exact nonpos_of_neg_nonneg (nonneg_of_mul_nonneg_right
   (show 0 ≤ (1 - β) * -log H by linear_combination this + key) (by linarith))
 refine ⟨?_, low2, H1, ?_, ?_⟩
 ·rw [div_mul_eq_mul_div, ← neg_div, le_div_iff₀ (by linarith)]
  linear_combination key
 ·rw [← log_le_log_iff (div_pos w0 H0) two_pos]
  linarith
 ·refine mul_le_mul_of_nonneg_left ((ub s hs).trans ?_) (rpow_nonneg hs.le _)
  rw [← log_le_log_iff B0 (rpow_pos_of_pos two_pos _), log_rpow two_pos, div_mul_eq_mul_div,
   le_div_iff₀ n0]
  have a := mul_le_mul_of_nonneg_left Bb n0.le
  have b := mul_le_mul_of_nonneg_left (show -log 2 ≤ (1 - α) * log (Mom μ α) by linarith)
   (show 0 ≤ -α by linarith)
  linear_combination a + b
set_option maxHeartbeats 400000 in
theorem ratio_neg {α β s : ℝ} (hb : -1 < β) (ha : α < 0) (h3 : 1 / 2 < α - β)
    {μ ν : Measure ℝ} (P : WP α β μ) (Q : WP α β ν) (hμ : Mom μ (1 + α) = 1) (hν : Mom ν (1 + α) = 1)
    (hs : 0 < s) :
    (Wg α β μ ν s - sqrt (Mom μ (1 + β) * Mom ν (1 + β))) ^ 2 * (s ^ (-α) * max (Tr μ β s) (Tr ν β s))
     ≤ 137/250 * (Wg α β μ ν s * s ^ (α - β)) := by
 have h0 : β ≤ 0 := by linarith
 have h1 : α < 1 := by linarith
 have d1 : α - β < 1 := by linarith
 have G := gamma_low (u := α - β + 1 / 2) (by linarith) (by linarith)
 set R := √π / (4 * Gamma (α - β + 1 / 2)) with hR
 have R0 : 0 ≤ R := div_nonneg (sqrt_nonneg _) (by linarith)
 set S := s ^ (α - β) * R with hS
 have S0 : 0 ≤ S := mul_nonneg (rpow_nonneg hs.le _) R0
 have one : ∀ ρ : Measure ℝ, WP α β ρ → Mom ρ (1 + α) = 1 → 0 < Mom ρ (1 + β) ∧
   Mom ρ (1 + β) ≤ Tr ρ β s / Tr ρ α s ∧
   (Tr ρ β s / Tr ρ α s - Mom ρ (1 + β)) ^ 2 ≤ Tr ρ β s / Tr ρ α s * S := by
  intro ρ Rr hn
  refine ⟨mom_pos Rr (ra_iH hb h0 h1 h3 Rr), (ra_low hb h0 h1 h3 Rr hn).2 s hs, ?_⟩
  exact (ra_one hb h0 h1 d1 h3 Rr hn hs).2.trans_eq (by rw [hS]; ring)
 obtain ⟨H0, Hw, x⟩ := one μ P hμ
 obtain ⟨K0, Kv, y⟩ := one ν Q hν
 have a := ra_negone hb ha h3 P hμ hs
 have b := ra_negone hb ha h3 Q hν hs
 set H := Mom μ (1 + β)
 set K := Mom ν (1 + β)
 set w := Tr μ β s / Tr μ α s with hw
 set v := Tr ν β s / Tr ν α s with hv
 have w0 := H0.trans_le Hw
 have v0 := K0.trans_le Kv
 have eW : Wg α β μ ν s = √(w * v) := rfl
 rw [eW]
 have l : |log H - log K| ≤ 4 * (log 2 / 8) := by
  rw [abs_le]
  constructor <;> linarith [a.2.1, a.2.2.1, b.2.1, b.2.2.1]
 have E1 := ra_comb H0 K0 Hw Kv S0 x y l
 set W := √(w * v) with hW
 set W0 := √(H * K) with hW0
 have Wp : 0 < W := sqrt_pos.2 (mul_pos w0 v0)
 have W0p : 0 < W0 := sqrt_pos.2 (mul_pos H0 K0)
 set X := (W - W0) ^ 2 / W with hX
 have X1 : X ≤ 51/100 * s ^ (α - β) := by
  have c : cosh (log 2 / 8) ^ 2 ≤ 101/100 := by
   have l0 : 0 ≤ log 2 := log_nonneg (by norm_num)
   have l1 := log_two_lt_d9
   have q := pow_le_pow_left₀ (cosh_pos _).le (cosh_le_exp_half_sq (log 2 / 8)) 2
   refine q.trans ?_
   rw [← exp_nat_mul]
   have z : (log 2 / 8) ^ 2 ≤ 8/1000 :=
    (pow_le_pow_left₀ (div_nonneg l0 (by norm_num)) (show log 2 / 8 ≤ 87/1000 by linarith) 2).trans
     (by norm_num)
   have e : ((2:ℕ):ℝ) * ((log 2 / 8) ^ 2 / 2) = (log 2 / 8) ^ 2 := by push_cast; ring
   rw [e]
   exact ((exp_le_exp.2 z).trans (exp_bound_div_one_sub_of_interval (by norm_num) (by norm_num))).trans
    (by norm_num)
  have r : R ≤ 502/1000 := by
   have p : √π ≤ 17725/10000 := (sqrt_le_left (by norm_num)).2 (by linarith [pi_lt_d6])
   rw [hR, div_le_iff₀ (by linarith)]
   linarith
  have rc : R * cosh (log 2 / 8) ^ 2 ≤ 51/100 :=
   (mul_le_mul r c (sq_nonneg _) (by norm_num)).trans (by norm_num)
  rw [hX, div_le_iff₀ Wp]
  refine E1.trans ?_
  have := mul_le_mul_of_nonneg_left rc (mul_nonneg Wp.le (rpow_nonneg hs.le (α - β)))
  rw [hS]; linear_combination this
 set k := (α - β) / (1 - β) with hk
 have k0' : 0 ≤ k := div_nonneg (by linarith) (by linarith)
 have k1' : k ≤ 1 := by rw [hk, div_le_one] <;> linarith
 have X2 : log X ≤ -(1 + k) * log 2 ∨ X = 0 := by
  rcases eq_or_ne X 0 with z | z
  ·exact Or.inr z
  refine Or.inl ?_
  set F := W / W0 with hF
  have F0 : 0 < F := div_pos Wp W0p
  have lW : log W = (log w + log v) / 2 := by rw [hW, log_sqrt (mul_pos w0 v0).le, log_mul w0.ne' v0.ne']
  have lW0 : log W0 = (log H + log K) / 2 := by rw [hW0, log_sqrt (mul_pos H0 K0).le, log_mul H0.ne' K0.ne']
  have lF : log F = (log (w / H) + log (v / K)) / 2 := by
   rw [hF, log_div Wp.ne' W0p.ne', log_div w0.ne' H0.ne', log_div v0.ne' K0.ne', lW, lW0]; ring
  have F1 : 1 ≤ F := by
   rw [hF, one_le_div W0p]
   exact sqrt_le_sqrt (mul_le_mul Hw Kv K0.le w0.le)
  have F2 : F ≤ 2 := by
   rw [← log_le_log_iff F0 two_pos, lF]
   have p := log_le_log (div_pos w0 H0) a.2.2.2.1
   have q := log_le_log (div_pos v0 K0) b.2.2.2.1
   linarith
  have W0F : log W0 ≤ -(k * log F) := by
   rw [lW0, lF]; linear_combination (a.1 + b.1) / 2
  have eX : X = W0 * (F - 1) ^ 2 / F := by
   rw [hX, hF]; have := W0p.ne'; have := Wp.ne'; field_simp
  have F1' : F - 1 ≠ 0 := by
   intro e
   apply z
   rw [eX, e]; simp
  have F1p : 0 < F - 1 := lt_of_le_of_ne (sub_nonneg.2 F1) F1'.symm
  have lX : log X = log W0 + 2 * log (F - 1) - log F := by
   rw [eX, log_div (mul_pos W0p (pow_pos F1p 2)).ne' F0.ne', log_mul W0p.ne' (pow_pos F1p 2).ne',
    log_pow]; push_cast; ring
  have c := log_le_log F1p (show F - 1 ≤ F / 2 by linarith)
  rw [log_div F0.ne' two_ne_zero] at c
  have m := mul_le_mul_of_nonneg_left (log_le_log F0 F2) (show 0 ≤ 1 - k by linarith)
  linear_combination W0F + 2 * c + lX + m
 have main : ∀ T : ℝ, 0 < T → s ^ (-α) * T ≤ s ^ (-α) * 2 ^ (-α / (1 - α)) →
   X * (s ^ (-α) * T) ≤ 137/250 * s ^ (α - β) := by
  intro T T0 hT
  have sa : 0 < s ^ (-α) := rpow_pos_of_pos hs _
  have sd : 0 < s ^ (α - β) := rpow_pos_of_pos hs _
  have X0 : 0 ≤ X := div_nonneg (sq_nonneg _) Wp.le
  rcases X2 with X2 | X2
  swap
  ·rw [X2, zero_mul]; positivity
  rcases X0.eq_or_lt with z | Xp
  ·rw [← z, zero_mul]; positivity
  have lT := log_le_log (mul_pos sa T0) hT
  rw [log_mul sa.ne' (rpow_pos_of_pos two_pos _).ne', log_rpow two_pos] at lT
  have l1 := log_le_log Xp X1
  rw [log_mul (by norm_num) sd.ne', log_rpow hs] at l1
  rw [← log_le_log_iff (mul_pos Xp (mul_pos sa T0)) (mul_pos (by norm_num) sd),
   log_mul Xp.ne' (mul_pos sa T0).ne', log_mul (by norm_num) sd.ne', log_rpow hs]
  rw [log_rpow hs] at lT
  set δ := -α with hδ
  have δ0 : 0 < δ := by linarith
  set d := α - β with hd
  have dp : 0 < d := by linarith
  set th := δ / d with hth
  have th0 : 0 ≤ th := div_nonneg δ0.le dp.le
  have th1 : th ≤ 1 := by rw [hth, div_le_one dp]; linarith
  have g := add_le_add (mul_le_mul_of_nonneg_left l1 (sub_nonneg.2 th1))
   (mul_le_mul_of_nonneg_left X2 th0)
  have gap : δ / (1 - α) - δ / (1 - β) ≤ 1 / 10 := by
   have e1 : 1 - α = 1 + δ := by rw [hδ]; ring
   have e2 : 1 - β = 1 + δ + d := by rw [hδ, hd]; ring
   have p : (0:ℝ) < (1 + δ) * (1 + δ + d) := mul_pos (by linarith) (by linarith)
   rw [e1, e2, div_sub_div _ _ (by linarith) (by linarith), div_le_iff₀ p]
   have dd : d ≤ 1 - δ := by linarith
   have dh : δ ≤ 1 / 2 := by linarith
   have u : 0 ≤ (1 + δ) * (1 + δ + d) - 10 * (δ * d) := by
    rcases le_total (10 * δ) (1 + δ) with c | c
    ·nlinarith only [mul_nonneg dp.le (sub_nonneg.2 c), sq_nonneg (1 + δ)]
    ·nlinarith only [mul_le_mul_of_nonneg_left dd (sub_nonneg.2 c), sq_nonneg (δ - 2 / 5)]
   linear_combination (1/10 : ℝ) * u
  have thk : th * k = δ / (1 - β) := by
   rw [hth, hk]; have := dp.ne'; field_simp
  have thd : th * d = δ := by rw [hth]; field_simp
  have small : 0 ≤ log (51/100) + log 2 := by
   rw [← log_mul (by norm_num) two_ne_zero]; exact log_nonneg (by norm_num)
  have num : log (51/100) + 1 / 10 * log 2 ≤ log (137/250) := by
   have := log_le_log (by norm_num) (show (51/100 : ℝ) ^ 10 * 2 ≤ (137/250) ^ 10 by norm_num)
   rw [log_mul (by norm_num) two_ne_zero, log_pow, log_pow] at this
   push_cast at this
   linarith
  have m1 := mul_le_mul_of_nonneg_right gap (log_nonneg (show (1:ℝ) ≤ 2 by norm_num))
  have m2 := mul_nonneg th0 small
  have e3 : (-α) / (1 - α) * log 2 = δ / (1 - α) * log 2 := rfl
  have e4 : th * k * log 2 = δ / (1 - β) * log 2 := by rw [thk]
  have e5 : th * d * log s = δ * log s := by rw [thd]
  linear_combination g + lT + m1 + m2 + num - e4 - e5
 have one' : ∀ ρ : Measure ℝ, WP α β ρ → 0 < Tr ρ β s := fun ρ Rr =>
  ra_tr_pos Rr hs (ra_iH hb h0 h1 h3 Rr)
 have mx : X * (s ^ (-α) * max (Tr μ β s) (Tr ν β s)) ≤ 137/250 * s ^ (α - β) := by
  rcases max_choice (Tr μ β s) (Tr ν β s) with e | e <;> rw [e]
  ·exact main _ (one' μ P) a.2.2.2.2
  ·exact main _ (one' ν Q) b.2.2.2.2
 have := mul_le_mul_of_nonneg_left mx Wp.le
 have e : W * X = (W - W0) ^ 2 := by rw [hX]; field_simp
 rw [← mul_assoc, e] at this
 linear_combination this
end
end Smol1
end
section
open MeasureTheory Set Filter
open scoped Topology
namespace Smol1
open Real
noncomputable section
def Ebd (a b x : ℝ) : ℝ := min (exp (a * x)) (exp (-(b * x)))
def Bd (a b : ℝ) (h : ℝ → ℝ) : Prop := Continuous h ∧ ∃ C, 0 ≤ C ∧ ∀ x, |h x| ≤ C * Ebd a b x
def Kc (ρ : ℝ) (h : ℝ → ℝ) (x : ℝ) : ℝ := ∫ u in Ioi 0, exp (-(ρ * u)) * h (x - u)
def Ac (t : ℝ) (h : ℝ → ℝ) (x : ℝ) : ℝ := ∫ u in Ioi 0, exp (-(t * u)) * h (x + u)
lemma Ebd_pos (a b x : ℝ) : 0 < Ebd a b x := lt_min (exp_pos _) (exp_pos _)
lemma Ebd_cont (a b : ℝ) : Continuous (Ebd a b) := by unfold Ebd; fun_prop
lemma Ebd_le_one {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (x : ℝ) : Ebd a b x ≤ 1 := by
 rcases le_total x 0 with h | h
 ·exact (min_le_left _ _).trans (exp_le_one_iff.2 (mul_nonpos_of_nonneg_of_nonpos ha h))
 ·exact (min_le_right _ _).trans (exp_le_one_iff.2 (neg_nonpos.2 (mul_nonneg hb h)))
lemma Ebd_integrable {a b : ℝ} (ha : 0 < a) (hb : 0 < b) : Integrable (Ebd a b) := by
 rw [← integrableOn_univ, ← Iic_union_Ioi (a := (0:ℝ))]
 refine IntegrableOn.union ?_ ?_
 ·refine Integrable.mono' (integrableOn_exp_mul_Iic ha 0)
   (Ebd_cont a b).aestronglyMeasurable (Eventually.of_forall fun x => ?_)
  rw [norm_of_nonneg (Ebd_pos a b x).le]; exact min_le_left _ _
 ·refine Integrable.mono' (integrableOn_exp_mul_Ioi (neg_neg_of_pos hb) 0)
   (Ebd_cont a b).aestronglyMeasurable (Eventually.of_forall fun x => ?_)
  rw [norm_of_nonneg (Ebd_pos a b x).le, neg_mul]; exact min_le_right _ _
lemma Ebd_sub {a b u : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hu : 0 ≤ u) (x : ℝ) :
  Ebd a b (x - u) ≤ Ebd a b x * exp (b * u) := by
 unfold Ebd
 rw [min_mul_of_nonneg _ _ (exp_pos _).le, ← exp_add, ← exp_add]
 have h1 : a * (x - u) ≤ a * x + b * u := by nlinarith [mul_nonneg ha hu, mul_nonneg hb hu]
 have h2 : -(b * (x - u)) = -(b * x) + b * u := by ring
 exact min_le_min (exp_le_exp.2 h1) (exp_le_exp.2 h2.le)
lemma Ebd_neg (a b x : ℝ) : Ebd a b (-x) = Ebd b a x := by
 unfold Ebd; rw [min_comm]; congr 2 <;> ring
lemma Bd.bdd {a b : ℝ} {h : ℝ → ℝ} (H : Bd a b h) (ha : 0 ≤ a) (hb : 0 ≤ b) :
  ∃ C, 0 ≤ C ∧ ∀ x, |h x| ≤ C := by
 obtain ⟨_, C, C0, hC⟩ := H
 exact ⟨C, C0, fun x => (hC x).trans (mul_le_of_le_one_right C0 (Ebd_le_one ha hb x))⟩
lemma Bd.int {a b : ℝ} {h : ℝ → ℝ} (H : Bd a b h) (ha : 0 < a) (hb : 0 < b) : Integrable h := by
 obtain ⟨c, C, _, hC⟩ := H
 exact ((Ebd_integrable ha hb).const_mul C).mono' c.aestronglyMeasurable
  (Eventually.of_forall hC)
lemma Bd.intMul {a b c d : ℝ} {h g : ℝ → ℝ} (H : Bd a b h) (G : Bd c d g) (ha : 0 < a) (hb : 0 < b)
  (hc : 0 ≤ c) (hd : 0 ≤ d) : Integrable (fun x => h x * g x) := by
 obtain ⟨C, _, hC⟩ := G.bdd hc hd
 exact (H.int ha hb).mul_bdd G.1.aestronglyMeasurable (Eventually.of_forall hC)
lemma Bd.add {a b : ℝ} {h g : ℝ → ℝ} (H : Bd a b h) (G : Bd a b g) : Bd a b (fun x => h x + g x) := by
 obtain ⟨c1, C1, n1, h1⟩ := H
 obtain ⟨c2, C2, n2, h2⟩ := G
 refine ⟨c1.add c2, C1 + C2, add_nonneg n1 n2, fun x => ?_⟩
 rw [add_mul]
 exact (abs_add_le _ _).trans (add_le_add (h1 x) (h2 x))
lemma Bd.cmul {a b : ℝ} {h : ℝ → ℝ} (H : Bd a b h) (c : ℝ) : Bd a b (fun x => c * h x) := by
 obtain ⟨c1, C1, n1, h1⟩ := H
 refine ⟨continuous_const.mul c1, |c| * C1, mul_nonneg (abs_nonneg _) n1, fun x => ?_⟩
 rw [abs_mul, mul_assoc]
 exact mul_le_mul_of_nonneg_left (h1 x) (abs_nonneg _)
lemma Bd.sub {a b : ℝ} {h g : ℝ → ℝ} (H : Bd a b h) (G : Bd a b g) : Bd a b (fun x => h x - g x) := by
 have := H.add (G.cmul (-1))
 simpa only [neg_one_mul, ← sub_eq_add_neg] using this
lemma Bd.expMul {a b r : ℝ} {h : ℝ → ℝ} (H : Bd a b h) (ha : 0 ≤ a) (hr : 0 ≤ r) (hrb : r ≤ b) :
  Bd a (b - r) (fun x => exp (r * x) * h x) := by
 obtain ⟨c1, C1, n1, h1⟩ := H
 refine ⟨(by fun_prop : Continuous fun x => exp (r * x)).mul c1, C1, n1, fun x => ?_⟩
 rw [abs_mul, abs_exp]
 have key : exp (r * x) * Ebd a b x ≤ Ebd a (b - r) x := by
  unfold Ebd
  rw [mul_min_of_nonneg _ _ (exp_pos _).le, ← exp_add, ← exp_add]
  rcases le_total x 0 with hx | hx
  ·have e : min (exp (a * x)) (exp (-((b - r) * x))) = exp (a * x) := by
    refine min_eq_left (exp_le_exp.2 ?_)
    nlinarith [mul_nonpos_of_nonneg_of_nonpos (add_nonneg ha (sub_nonneg.2 hrb)) hx]
   rw [e]
   refine (min_le_left _ _).trans (exp_le_exp.2 ?_)
   nlinarith [mul_nonpos_of_nonneg_of_nonpos hr hx]
  ·refine le_min ((min_le_right _ _).trans (exp_le_exp.2 ?_))
    ((min_le_right _ _).trans (exp_le_exp.2 (le_of_eq (by ring))))
   nlinarith [mul_nonneg (add_nonneg ha (sub_nonneg.2 hrb)) hx]
 calc exp (r * x) * |h x| ≤ exp (r * x) * (C1 * Ebd a b x) :=
       mul_le_mul_of_nonneg_left (h1 x) (exp_pos _).le
   _ = C1 * (exp (r * x) * Ebd a b x) := by ring
   _ ≤ C1 * Ebd a (b - r) x := mul_le_mul_of_nonneg_left key n1
lemma Bd.mono {a b b' : ℝ} {h : ℝ → ℝ} (H : Bd a b h) (ha : 0 ≤ a) (h0 : 0 ≤ b') (hb : b' ≤ b) :
  Bd a b' h := by
 obtain ⟨c1, C, C0, hC⟩ := H
 refine ⟨c1, C, C0, fun x => (hC x).trans (mul_le_mul_of_nonneg_left ?_ C0)⟩
 unfold Ebd
 rcases le_total x 0 with hx | hx
 ·refine le_min (min_le_left _ _) ((min_le_left _ _).trans (exp_le_exp.2 ?_))
  nlinarith [mul_nonpos_of_nonneg_of_nonpos ha hx, mul_nonpos_of_nonneg_of_nonpos h0 hx]
 ·exact min_le_min le_rfl (exp_le_exp.2 (by nlinarith [mul_le_mul_of_nonneg_right hb hx]))
lemma exp_int_Ioi {c : ℝ} (hc : 0 < c) : IntegrableOn (fun u => exp (-(c * u))) (Ioi 0) := by
 simpa only [neg_mul] using integrableOn_exp_mul_Ioi (neg_neg_of_pos hc) 0
lemma Kc_dom {a b ρ C : ℝ} {h : ℝ → ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (C0 : 0 ≤ C)
  (hC : ∀ x, |h x| ≤ C * Ebd a b x) (x : ℝ) {u : ℝ} (hu : 0 ≤ u) :
  ‖exp (-(ρ * u)) * h (x - u)‖ ≤ C * Ebd a b x * exp (-((ρ - b) * u)) := by
 rw [norm_eq_abs, abs_mul, abs_exp]
 calc exp (-(ρ * u)) * |h (x - u)|
     ≤ exp (-(ρ * u)) * (C * (Ebd a b x * exp (b * u))) :=
       mul_le_mul_of_nonneg_left ((hC _).trans (mul_le_mul_of_nonneg_left (Ebd_sub ha hb hu x) C0))
         (exp_pos _).le
   _ = C * Ebd a b x * (exp (-(ρ * u)) * exp (b * u)) := by ring
   _ = C * Ebd a b x * exp (-((ρ - b) * u)) := by rw [← exp_add]; congr 2; ring
lemma Kc_intOn {a b ρ : ℝ} {h : ℝ → ℝ} (H : Bd a b h) (ha : 0 ≤ a) (hb : 0 ≤ b) (hρ : b < ρ) (x : ℝ) :
  IntegrableOn (fun u => exp (-(ρ * u)) * h (x - u)) (Ioi 0) := by
 obtain ⟨c1, C, C0, hC⟩ := H
 refine ((exp_int_Ioi (sub_pos.2 hρ)).const_mul (C * Ebd a b x)).mono'
  (Continuous.aestronglyMeasurable (by fun_prop)) ?_
 filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
 exact Kc_dom ha hb C0 hC x (le_of_lt hu)
lemma Kc_eq_Iic (ρ : ℝ) (h : ℝ → ℝ) (x : ℝ) :
  Kc ρ h x = ∫ y in Iic x, exp (-(ρ * (x - y))) * h y := by
 have mp : MeasurePreserving (fun y : ℝ => x - y) volume volume :=
  Measure.measurePreserving_sub_left volume x
 have emb : MeasurableEmbedding (fun y : ℝ => x - y) :=
  (MeasurableEquiv.subLeft x).measurableEmbedding
 have := mp.setIntegral_preimage_emb emb (fun u => exp (-(ρ * u)) * h (x - u)) (Ioi 0)
 have e : (fun y : ℝ => x - y) ⁻¹' Ioi 0 = Iio x := by ext y; simp
 rw [e] at this
 unfold Kc
 rw [← this, integral_Iic_eq_integral_Iio]
 simp only [sub_sub_cancel]
lemma Iic_deriv {F : ℝ → ℝ} (Fc : Continuous F) (Fi : ∀ x, IntegrableOn F (Iic x)) (x : ℝ) :
  HasDerivAt (fun z => ∫ y in Iic z, F y) (F x) x := by
 have e : (fun z => ∫ y in Iic z, F y) = fun z => (∫ y in Iic (0:ℝ), F y) + ∫ y in (0:ℝ)..z, F y := by
  funext z
  rw [← intervalIntegral.integral_Iic_sub_Iic (Fi 0) (Fi z)]; ring
 rw [e]
 exact ((Fc.integral_hasStrictDerivAt 0 x).hasDerivAt).const_add _
lemma Kc_bd {a b ρ : ℝ} {h : ℝ → ℝ} (H : Bd a b h) (ha : 0 ≤ a) (hb : 0 ≤ b) (hρ : b < ρ) :
  Bd a b (Kc ρ h) ∧ ∀ x, HasDerivAt (Kc ρ h) (h x - ρ * Kc ρ h x) x := by
 set F : ℝ → ℝ := fun y => exp (ρ * y) * h y with hF
 have Fc : Continuous F := (by fun_prop : Continuous fun y => exp (ρ * y)).mul H.1
 have eK : ∀ x, Kc ρ h x = exp (-(ρ * x)) * ∫ y in Iic x, F y := by
  intro x
  rw [Kc_eq_Iic, ← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun y => ?_)
  simp only [hF]
  rw [← mul_assoc, ← exp_add]; congr 2; ring
 have Fi : ∀ x, IntegrableOn F (Iic x) := by
  intro x
  obtain ⟨c1, C, C0, hC⟩ := H
  refine ((integrableOn_exp_mul_Iic (sub_pos.2 hρ) x).const_mul (C * exp (b * x) * Ebd a b x)).mono'
   Fc.aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Iic] with y hy
  have h1 := Ebd_sub ha hb (sub_nonneg.2 (mem_Iic.1 hy)) x
  rw [sub_sub_cancel] at h1
  rw [hF, norm_eq_abs, abs_mul, abs_exp]
  calc exp (ρ * y) * |h y| ≤ exp (ρ * y) * (C * (Ebd a b x * exp (b * (x - y)))) :=
        mul_le_mul_of_nonneg_left ((hC y).trans (mul_le_mul_of_nonneg_left h1 C0)) (exp_pos _).le
    _ = C * Ebd a b x * (exp (ρ * y) * exp (b * (x - y))) := by ring
    _ = C * exp (b * x) * Ebd a b x * exp ((ρ - b) * y) := by
        rw [← exp_add, show ρ * y + b * (x - y) = b * x + (ρ - b) * y by ring, exp_add]
        ring
 have dK : ∀ x, HasDerivAt (Kc ρ h) (h x - ρ * Kc ρ h x) x := by
  intro x
  have d1 := Iic_deriv Fc Fi x
  have d2 : HasDerivAt (fun z => exp (-(ρ * z))) (exp (-(ρ * x)) * -(ρ * 1)) x :=
   ((hasDerivAt_id x).const_mul ρ).neg.exp
  have d3 := d2.mul d1
  have e3 : Kc ρ h = fun z => exp (-(ρ * z)) * ∫ y in Iic z, F y := funext eK
  rw [e3]
  refine d3.congr_deriv ?_
  have : exp (-(ρ * x)) * F x = h x := by
   simp only [hF]
   rw [← mul_assoc, ← exp_add, neg_add_cancel, exp_zero, one_mul]
  rw [this]; ring
 refine ⟨⟨continuous_iff_continuousAt.2 fun x => (dK x).continuousAt, ?_⟩, dK⟩
 obtain ⟨c1, C, C0, hC⟩ := H
 refine ⟨C * ∫ u in Ioi 0, exp (-((ρ - b) * u)),
  mul_nonneg C0 (integral_nonneg fun u => (exp_pos _).le), fun x => ?_⟩
 have := norm_integral_le_of_norm_le (μ := volume.restrict (Ioi 0))
  (f := fun u => exp (-(ρ * u)) * h (x - u))
  ((exp_int_Ioi (sub_pos.2 hρ)).const_mul (C * Ebd a b x)) (by
   filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
   exact Kc_dom ha hb C0 hC x (le_of_lt hu))
 rw [integral_const_mul] at this
 exact this.trans_eq (by ring)
lemma Ac_bd {a b t : ℝ} {h : ℝ → ℝ} (H : Bd a b h) (ha : 0 ≤ a) (hb : 0 ≤ b) (ht : a < t) :
  Bd a b (Ac t h) ∧ ∀ x, HasDerivAt (Ac t h) (t * Ac t h x - h x) x := by
 have Hn : Bd b a (fun y => h (-y)) := by
  obtain ⟨c1, C, C0, hC⟩ := H
  exact ⟨c1.comp continuous_neg, C, C0, fun x => by rw [← Ebd_neg a b]; exact hC _⟩
 have e : ∀ x, Ac t h x = Kc t (fun y => h (-y)) (-x) := by
  intro x
  unfold Ac Kc
  congr 1; funext u; congr 2; ring
 obtain ⟨⟨c, C, C0, hC⟩, d⟩ := Kc_bd Hn hb ha ht
 have e' : Ac t h = fun x => Kc t (fun y => h (-y)) (-x) := funext e
 refine ⟨⟨by rw [e']; exact c.comp continuous_neg, C, C0, fun x => ?_⟩, fun x => ?_⟩
 ·rw [e, ← Ebd_neg b a]; exact hC _
 ·have := (d (-x)).comp x (hasDerivAt_neg x)
  rw [e x, e']
  refine this.congr_deriv ?_
  rw [neg_neg]; ring
lemma int_self_deriv {a b c d : ℝ} {h h' : ℝ → ℝ} (H : Bd a b h) (H' : Bd c d h') (ha : 0 < a)
  (hb : 0 < b) (hc : 0 ≤ c) (hd : 0 ≤ d) (D : ∀ x, HasDerivAt h (h' x) x) :
  ∫ x, h x * h' x = 0 := by
 have i1 := H.intMul H' ha hb hc hd
 have i2 := H.intMul H ha hb ha.le hb.le
 have i3 : Integrable (fun x => h' x * h x + h x * h' x) :=
  (i1.add i1).congr (Eventually.of_forall fun x => by simp only [Pi.add_apply]; ring)
 have := integral_eq_zero_of_hasDerivAt_of_integrable (f := fun x => h x * h x)
  (fun x => (D x).mul (D x)) i3 i2
 have e : (fun x => h' x * h x + h x * h' x) = fun x => 2 * (h x * h' x) := by funext x; ring
 rw [e, integral_const_mul] at this
 linarith
lemma one_sub_exp_pos {y : ℝ} (hy : 0 < y) : 0 < 1 - exp (-y) :=
 sub_pos.2 (exp_lt_one_iff.2 (neg_neg_of_pos hy))
lemma beta_exp {p b : ℝ} (hp : 0 < p) (hb : 0 < b) :
  IntegrableOn (fun y => exp (-(p * y)) * (1 - exp (-y)) ^ (b - 1)) (Ioi 0) ∧
   ∫ y in Ioi 0, exp (-(p * y)) * (1 - exp (-y)) ^ (b - 1)
    = Gamma p * Gamma b / Gamma (p + b) := by
 have img : (fun y : ℝ => exp (-y)) '' Ioi 0 = Ioo 0 1 := by
  ext u
  constructor
  ·rintro ⟨y, hy, rfl⟩
   exact ⟨exp_pos _, exp_lt_one_iff.2 (neg_neg_of_pos hy)⟩
  ·rintro ⟨h0, h1⟩
   exact ⟨-log u, neg_pos.2 (log_neg h0 h1), by simp [exp_log h0]⟩
 have der : ∀ y ∈ Ioi (0:ℝ), HasDerivWithinAt (fun y => exp (-y)) (-exp (-y)) (Ioi 0) y :=
  fun y _ => by
   have := (hasDerivAt_neg y).exp
   rw [mul_neg_one] at this
   exact this.hasDerivWithinAt
 have inj : InjOn (fun y : ℝ => exp (-y)) (Ioi 0) := fun x _ y _ h => by
  simpa using exp_injective h
 set g : ℝ → ℝ := fun u => u ^ (p - 1) * (1 - u) ^ (b - 1) with hg
 have eq : EqOn (fun y => |(-exp (-y))| • g (exp (-y)))
   (fun y => exp (-(p * y)) * (1 - exp (-y)) ^ (b - 1)) (Ioi 0) := fun y _ => by
  simp only [hg, smul_eq_mul, abs_neg, abs_exp]
  rw [← exp_mul, ← mul_assoc, ← exp_add]; congr 2; ring
 have I1 := integrableOn_image_iff_integrableOn_abs_deriv_smul measurableSet_Ioi der inj g
 have I2 := integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi der inj g
 rw [img] at I1 I2
 rw [integrableOn_congr_fun eq measurableSet_Ioi] at I1
 rw [setIntegral_congr_fun measurableSet_Ioi eq] at I2
 have cx : ∀ u ∈ Ioo (0:ℝ) 1, ((u:ℂ) ^ ((p:ℂ) - 1) * (1 - (u:ℂ)) ^ ((b:ℂ) - 1)) = ((g u : ℝ) : ℂ) := by
  intro u hu
  simp only [hg]
  push_cast [Complex.ofReal_cpow hu.1.le, Complex.ofReal_cpow (sub_nonneg.2 hu.2.le)]
  rfl
 have conv := Complex.betaIntegral_convergent (u := p) (v := b) (by simpa) (by simpa)
 rw [intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one] at conv
 have gi : IntegrableOn g (Ioo 0 1) := by
  have := (conv.congr_fun cx measurableSet_Ioo)
  exact (show Integrable (fun u => (g u : ℂ).re) (volume.restrict (Ioo 0 1)) from this.re)
 have val : ∫ u in Ioo (0:ℝ) 1, g u = Gamma p * Gamma b / Gamma (p + b) := by
  have h := Complex.betaIntegral_eq_Gamma_mul_div p b (by simpa) (by simpa)
  rw [Complex.betaIntegral, intervalIntegral.integral_of_le zero_le_one,
   integral_Ioc_eq_integral_Ioo, setIntegral_congr_fun measurableSet_Ioo cx,
   integral_complex_ofReal, ← Complex.ofReal_add, Complex.Gamma_ofReal, Complex.Gamma_ofReal,
   Complex.Gamma_ofReal] at h
  exact_mod_cast h
 exact ⟨I1.1 gi, I2.symm.trans val⟩
lemma pair_swap {f g w : ℝ → ℝ} (fi : Integrable f) (fm : Continuous f) (gc : Continuous g) {C : ℝ}
  (gb : ∀ x, |g x| ≤ C) (wi : IntegrableOn w (Ioi 0)) :
  Integrable (fun x => f x * ∫ y in Ioi 0, w y * g (x + y)) ∧
   IntegrableOn (fun y => w y * ∫ x, f x * g (x + y)) (Ioi 0) ∧
   ∫ x, f x * ∫ y in Ioi 0, w y * g (x + y) = ∫ y in Ioi 0, w y * ∫ x, f x * g (x + y) := by
 have int : Integrable (Function.uncurry fun x y => f x * (w y * g (x + y)))
   (volume.prod (volume.restrict (Ioi 0))) := by
  have m : AEStronglyMeasurable (Function.uncurry fun x y => f x * (w y * g (x + y)))
    (volume.prod (volume.restrict (Ioi 0))) := by
   refine (fm.comp continuous_fst).aestronglyMeasurable.mul
    ((wi.aestronglyMeasurable.comp_snd).mul ?_)
   exact (gc.comp (continuous_fst.add continuous_snd)).aestronglyMeasurable
  refine (fi.norm.mul_prod (wi.norm.mul_const C)).mono' m (Eventually.of_forall fun z => ?_)
  simp only [Function.uncurry, norm_mul]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (gb _) (norm_nonneg _)) (norm_nonneg _)
 have e1 : (fun x => ∫ y in Ioi 0, f x * (w y * g (x + y)))
  = fun x => f x * ∫ y in Ioi 0, w y * g (x + y) := by simp only [integral_const_mul]
 have e2 : (fun y => ∫ x, f x * (w y * g (x + y))) = fun y => w y * ∫ x, f x * g (x + y) := by
  funext y
  rw [← integral_const_mul]
  congr 1; funext x; ring
 have h1 := int.integral_prod_left
 have h2 := int.integral_prod_right
 have h3 := integral_integral_swap int
 simp only [Function.uncurry_apply_pair] at h1 h2
 rw [e1] at h1
 rw [e2] at h2
 rw [e1, e2] at h3
 exact ⟨h1, h2, h3⟩
lemma int_shift (h : ℝ → ℝ) (w : ℝ) : ∫ u in Ioi 0, h (w + u) = ∫ y in Ioi w, h y := by
 have e := (measurePreserving_add_left volume w).setIntegral_preimage_emb
  (MeasurableEquiv.addLeft w).measurableEmbedding h (Ioi w)
 rwa [show (fun u : ℝ => w + u) ⁻¹' Ioi w = Ioi 0 by ext u; simp] at e
lemma prim_bd {a b : ℝ} {h : ℝ → ℝ} (H : Bd a b h) (ha : 0 < a) (hb : 0 < b) (h0 : ∫ x, h x = 0) :
  Bd a b (fun x => ∫ y in Iic x, h y) ∧ (∀ x, HasDerivAt (fun x => ∫ y in Iic x, h y) (h x) x) ∧
   ∀ x, ∫ w in Ioi 0, h (x + w) = -∫ y in Iic x, h y := by
 have hi := H.int ha hb
 have d := Iic_deriv H.1 (fun _ => hi.integrableOn)
 have tail : ∀ x, ∫ y in Ioi x, h y = -∫ y in Iic x, h y := fun x => by
  have := intervalIntegral.integral_Iic_add_Ioi (b := x) hi.integrableOn hi.integrableOn
  linarith
 refine ⟨?_, d, fun x => ?_⟩
 swap
 ·rw [int_shift, tail]
 refine ⟨continuous_iff_continuousAt.2 fun x => (d x).continuousAt, ?_⟩
 obtain ⟨_, C, C0, hC⟩ := H
 refine ⟨C / a + C / b, add_nonneg (div_nonneg C0 ha.le) (div_nonneg C0 hb.le), fun x => ?_⟩
 have ea := div_nonneg C0 ha.le
 have eb := div_nonneg C0 hb.le
 unfold Ebd
 rcases le_total x 0 with hx | hx
 ·have m : min (exp (a * x)) (exp (-(b * x))) = exp (a * x) :=
   min_eq_left (exp_le_exp.2 (by nlinarith [mul_nonpos_of_nonneg_of_nonpos (add_pos ha hb).le hx]))
  have h1 := norm_integral_le_of_norm_le (μ := volume.restrict (Iic x)) (f := h)
   ((integrableOn_exp_mul_Iic ha x).const_mul C) (by
    filter_upwards [ae_restrict_mem measurableSet_Iic] with y _
    exact (hC y).trans (mul_le_mul_of_nonneg_left (min_le_left _ _) C0))
  rw [integral_const_mul, integral_exp_mul_Iic ha] at h1
  rw [m, add_mul, ← norm_eq_abs]
  exact (h1.trans_eq (by ring)).trans (le_add_of_nonneg_right (mul_nonneg eb (exp_pos _).le))
 ·have m : min (exp (a * x)) (exp (-(b * x))) = exp (-b * x) := by
   rw [neg_mul]
   exact min_eq_right (exp_le_exp.2 (by nlinarith [mul_nonneg (add_pos ha hb).le hx]))
  have h1 := norm_integral_le_of_norm_le (μ := volume.restrict (Ioi x)) (f := h)
   ((integrableOn_exp_mul_Ioi (neg_neg_of_pos hb) x).const_mul C) (by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with y _
    refine (hC y).trans (mul_le_mul_of_nonneg_left ((min_le_right _ _).trans_eq ?_) C0)
    rw [neg_mul])
  rw [integral_const_mul, integral_exp_mul_Ioi (neg_neg_of_pos hb), tail, norm_neg, neg_div_neg_eq] at h1
  rw [m, add_mul, ← norm_eq_abs]
  exact (h1.trans_eq (by ring)).trans (le_add_of_nonneg_left (mul_nonneg ea (exp_pos _).le))
end
end Smol1
end
section
open MeasureTheory Set Filter
open scoped ENNReal Topology
namespace Smol1
open Real
noncomputable section
lemma rpow_intOn {a : ℝ} (ha : -1 < a) (x : ℝ) : IntegrableOn (fun y : ℝ => y ^ a) (Ioc 0 x) := by
 rcases le_total 0 x with h | h
 ·exact (intervalIntegrable_iff_integrableOn_Ioc_of_le h).1 (intervalIntegral.intervalIntegrable_rpow' ha)
 ·rw [Ioc_eq_empty (not_lt.2 h)]; exact integrableOn_empty
lemma exp_sub_rpow {y : ℝ} (hy : 0 < y) (c : ℝ) :
  (exp y - 1) ^ c = (1 - exp (-y)) ^ c * exp (c * y) := by
 have e : exp y - 1 = (1 - exp (-y)) * exp y := by
  rw [sub_mul, one_mul, ← exp_add, neg_add_cancel, exp_zero]
 rw [e, mul_rpow (one_sub_exp_pos hy).le (exp_pos _).le, ← exp_mul, mul_comm y]
lemma g0_meas (α : ℝ) : Measurable (g0 α) := by unfold g0; fun_prop
lemma g0_nonneg {α y : ℝ} (α0 : 0 ≤ α) (hy : 0 < y) : 0 ≤ g0 α y := by
 refine sub_nonneg.2 (one_le_rpow_of_pos_of_le_one_of_nonpos (one_sub_exp_pos hy) ?_ (neg_nonpos.2 α0))
 linarith [exp_pos (-y)]
lemma fi_g0_nonpos {l y : ℝ} (l0 : l ≤ 0) (hy : 0 < y) : g0 l y ≤ 0 := by
 refine sub_nonpos.2 (rpow_le_one (one_sub_exp_pos hy).le ?_ (neg_nonneg.2 l0))
 linarith [exp_pos (-y)]
lemma fi_g0_abs_le {l y : ℝ} (l0 : -1 < l) (l1 : l < 1) (hy : 0 < y) :
   |g0 l y| ≤ exp (-y) * (1 - exp (-y)) ^ (-max l 0) := by
 have w0 := one_sub_exp_pos hy
 have w1 : 1 - exp (-y) ≤ 1 := by linarith [exp_pos (-y)]
 rcases le_total 0 l with h | h
 ·have a := rpow_le_rpow_of_exponent_ge w0 w1 l1.le
  rw [rpow_one] at a
  have b := mul_le_mul_of_nonneg_left a (rpow_nonneg w0.le (-l))
  rw [← rpow_add w0 (-l) l, neg_add_cancel, rpow_zero] at b
  rw [max_eq_left h, abs_of_nonneg (g0_nonneg h hy), g0]
  linarith
 ·have a := rpow_le_rpow_of_exponent_ge w0 w1 (show -l ≤ 1 by linarith)
  rw [rpow_one] at a
  rw [max_eq_right h, neg_zero, rpow_zero, mul_one, abs_of_nonpos (fi_g0_nonpos h hy), g0]
  linarith
lemma fi_g0_anti_abs {l w u : ℝ} (hw : 0 < w) (hu : 0 ≤ u) : |g0 l (w + u)| ≤ |g0 l w| := by
 have a := one_sub_exp_pos hw
 have b : 1 - exp (-w) ≤ 1 - exp (-(w + u)) :=
  sub_le_sub_left (exp_le_exp.2 (by linarith)) _
 have d : 1 - exp (-(w + u)) ≤ 1 := by linarith [exp_pos (-(w + u))]
 rcases le_total 0 l with h | h
 ·rw [abs_of_nonneg (g0_nonneg h (by linarith)), abs_of_nonneg (g0_nonneg h hw)]
  exact sub_le_sub_right (rpow_le_rpow_of_nonpos a b (neg_nonpos.2 h)) _
 ·rw [abs_of_nonpos (fi_g0_nonpos h (by linarith)), abs_of_nonpos (fi_g0_nonpos h hw)]
  exact neg_le_neg (sub_le_sub_right (rpow_le_rpow a.le b (neg_nonneg.2 h)) _)
lemma g0_int {α : ℝ} (α0 : -1 < α) (α1 : α < 1) : IntegrableOn (g0 α) (Ioi 0) ∧
  ∫ y in Ioi 0, g0 α y = 1 / (1 - α) - (1 - α) * ∑' j : ℕ, 1 / (((j:ℝ) + 1) * ((j:ℝ) + 1 + (1 - α))) := by
 set n := 1 - α with hn
 have n0 : 0 < n := by rw [hn]; linarith
 have j0 : ∀ j : ℕ, (0:ℝ) ≤ j := fun j => Nat.cast_nonneg j
 set T : ℕ → ℝ := fun j => 1 / ((j:ℝ) + n) - 1 / ((j:ℝ) + 1) with hT
 set S : ℕ → ℝ := fun j => 1 / (((j:ℝ) + 1) * ((j:ℝ) + 1 + n)) with hS
 have Ss : Summable S := by
  refine (co_tel.summable.mul_left 2).of_nonneg_of_le (fun j => ?_) (fun j => ?_)
  ·have := j0 j; positivity
  ·have := j0 j
   simp only [hS]
   rw [show 2 * (1 / ((j:ℝ) + 1) - 1 / ((j:ℝ) + 1 + 1)) = 1 / (((j:ℝ) + 1) * ((j:ℝ) + 1 + 1) / 2) by
    field_simp; ring]
   refine one_div_le_one_div_of_le (by positivity) ?_
   nlinarith
 have HT : HasSum T (1 / n - n * ∑' j, S j) := by
  have e : (fun j => T (j + 1)) = fun j : ℕ => (1 / ((j:ℝ) + 1) - 1 / ((j:ℝ) + 1 + 1)) - n * S j := by
   funext j
   have h1 : (0:ℝ) < j + 1 := by linarith [j0 j]
   have h2 : (0:ℝ) < j + 1 + n := by linarith
   simp only [hT, hS]; push_cast; field_simp; ring
  have h := co_tel.sub (Ss.hasSum.mul_left n)
  rw [← e] at h
  have h2 := (hasSum_nat_add_iff (f := T) 1).1 h
  simp only [Finset.sum_range_one, hT, Nat.cast_zero, zero_add, div_one] at h2
  rwa [show 1 - n * ∑' j, S j + (1 / n - 1) = 1 / n - n * ∑' j, S j by ring] at h2
 set F : ℕ → ℝ → ℝ := fun j y => exp (-y) * (1 - exp (-y)) ^ ((j:ℝ) - α)
  - exp (-y) * (1 - exp (-y)) ^ (j:ℝ) with hF
 have atom : ∀ b : ℝ, 0 < b → IntegrableOn (fun y => exp (-y) * (1 - exp (-y)) ^ (b - 1)) (Ioi 0) ∧
   ∫ y in Ioi 0, exp (-y) * (1 - exp (-y)) ^ (b - 1) = 1 / b := by
  intro b hb
  obtain ⟨bi, bv⟩ := beta_exp (p := 1) one_pos hb
  simp only [one_mul] at bi bv
  refine ⟨bi, bv.trans ?_⟩
  rw [Gamma_one, one_mul, add_comm 1 b, Gamma_add_one hb.ne']
  have := (Gamma_pos_of_pos hb).ne'
  field_simp
 have term : ∀ j : ℕ, IntegrableOn (F j) (Ioi 0) ∧ ∫ y in Ioi 0, F j y = T j := by
  intro j
  have a := atom ((j:ℝ) - α + 1) (by linarith [j0 j])
  have b := atom ((j:ℝ) + 1) (by linarith [j0 j])
  rw [add_sub_cancel_right] at a b
  refine ⟨a.1.sub b.1, ?_⟩
  rw [integral_sub a.1 b.1, a.2, b.2]
  simp only [hT]
  rw [show (j:ℝ) - α + 1 = j + n by rw [hn]; ring]
 have pw : ∀ y ∈ Ioi (0:ℝ), (∀ j, (0 ≤ α → 0 ≤ F j y) ∧ (α ≤ 0 → F j y ≤ 0)) ∧ HasSum (fun j => F j y) (g0 α y) := by
  intro y hy
  have w0 := one_sub_exp_pos (show (0:ℝ) < y from hy)
  have w1 : 1 - exp (-y) < 1 := by linarith [exp_pos (-y)]
  set w := 1 - exp (-y) with hw
  have e : ∀ j : ℕ, F j y = exp (-y) * (w ^ (-α) - 1) * w ^ j := by
   intro j
   simp only [hF, ← hw]
   rw [sub_eq_add_neg (j:ℝ), rpow_add w0, rpow_natCast]; ring
  refine ⟨fun j => ?_, ?_⟩
  ·have q : 0 ≤ exp (-y) * w ^ j := mul_nonneg (exp_pos _).le (pow_nonneg w0.le _)
   have e' : F j y = (w ^ (-α) - 1) * (exp (-y) * w ^ j) := by rw [e]; ring
   have g : g0 α y = w ^ (-α) - 1 := rfl
   exact ⟨fun h => by rw [e', ← g]; exact mul_nonneg (g0_nonneg h hy) q,
    fun h => by rw [e', ← g]; exact mul_nonpos_of_nonpos_of_nonneg (fi_g0_nonpos h hy) q⟩
  ·simp only [e]
   have h := (hasSum_geometric_of_lt_one w0.le w1).mul_left (exp (-y) * (w ^ (-α) - 1))
   have v : exp (-y) * (w ^ (-α) - 1) * (1 - w)⁻¹ = g0 α y := by
    rw [show 1 - w = exp (-y) by rw [hw]; ring, g0, ← hw]
    have := (exp_pos (-y)).ne'
    field_simp
   rwa [v] at h
 have gi : IntegrableOn (g0 α) (Ioi 0) := by
  have m1 : max α 0 < 1 := max_lt α1 one_pos
  obtain ⟨bi, _⟩ := beta_exp (p := 1) (b := 1 - max α 0) one_pos (by linarith)
  refine bi.mono' (g0_meas α).aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with y (hy : 0 < y)
  rw [one_mul, show 1 - max α 0 - 1 = -max α 0 by ring]
  exact fi_g0_abs_le α0 α1 hy
 refine ⟨gi, ?_⟩
 have h := hasSum_integral_of_summable_integral_norm (μ := volume.restrict (Ioi 0)) (F := F)
  (fun j => (term j).1) (by
   refine HT.summable.abs.of_nonneg_of_le (fun j => integral_nonneg fun y => norm_nonneg _) fun j => ?_
   rw [← (term j).2]
   rcases le_total 0 α with h | h
   ·refine le_trans (le_of_eq ?_) (le_abs_self _)
    exact setIntegral_congr_fun measurableSet_Ioi fun y hy => norm_of_nonneg (((pw y hy).1 j).1 h)
   ·refine le_trans (le_of_eq ?_) (neg_le_abs _)
    rw [← integral_neg]
    exact setIntegral_congr_fun measurableSet_Ioi fun y hy => norm_of_nonpos (((pw y hy).1 j).2 h))
 simp only [fun j => (term j).2] at h
 rw [← HT.tsum_eq, h.tsum_eq]
 exact setIntegral_congr_fun measurableSet_Ioi fun y hy => (pw y hy).2.tsum_eq.symm
lemma g0_lap {α : ℝ} (α1 : α < 1) : IntegrableOn (fun u => exp (-u) * g0 α u) (Ioi 0) ∧
  ∫ u in Ioi 0, exp (-u) * g0 α u = 1 / (1 - α) - 1 := by
 have n0 : 0 < 1 - α := by linarith
 have e1 : IntegrableOn (fun u : ℝ => exp (-u)) (Ioi 0) := integrableOn_exp_neg_Ioi 0
 obtain ⟨bi, bv⟩ := beta_exp (p := 1) one_pos n0
 rw [show 1 - α - 1 = -α by ring] at bi bv
 have e : (fun u => exp (-u) * g0 α u)
   = fun y => exp (-(1 * y)) * (1 - exp (-y)) ^ (-α) - exp (-y) := by
  funext y; simp only [g0, one_mul]; ring
 rw [e]
 refine ⟨bi.sub e1, ?_⟩
 rw [integral_sub bi e1, bv, integral_exp_neg_Ioi_zero, Gamma_one, one_mul,
  add_comm 1 (1 - α), Gamma_add_one n0.ne']
 have := (Gamma_pos_of_pos n0).ne'
 field_simp
lemma g0_anti {α w u : ℝ} (α0 : 0 < α) (hw : 0 < w) (hu : 0 < u) : g0 α (w + u) ≤ g0 α w :=
 sub_le_sub_right (rpow_le_rpow_of_nonpos (one_sub_exp_pos hw)
  (sub_le_sub_left (exp_le_exp.2 (by linarith)) _) (neg_nonpos.2 α0.le)) _
lemma g0_prod {α M : ℝ} {c : ℝ × ℝ → ℝ} (α0 : -1 < α) (α1 : α < 1) (cm : Measurable c) (cb : ∀ z, ‖c z‖ ≤ M) :
  Integrable (fun z : ℝ × ℝ => exp (-z.2) * g0 α (z.1 + z.2) * c z)
   ((volume.restrict (Ioi 0)).prod (volume.restrict (Ioi 0))) := by
 have e1 : IntegrableOn (fun u : ℝ => exp (-u)) (Ioi 0) := integrableOn_exp_neg_Ioi 0
 refine (((g0_int α0 α1).1.norm.mul_prod e1).mul_const M).mono' ?_ ?_
 ·exact (((by fun_prop : Measurable fun z : ℝ × ℝ => exp (-z.2)).mul
   ((g0_meas α).comp (measurable_fst.add measurable_snd))).mul cm).aestronglyMeasurable
 ·rw [Measure.prod_restrict]
  filter_upwards [ae_restrict_mem (measurableSet_Ioi.prod measurableSet_Ioi)] with z hz
  have h1 : 0 < z.1 := hz.1
  have h2 : 0 < z.2 := hz.2
  rw [norm_mul, norm_mul, norm_of_nonneg (exp_pos _).le, mul_comm ‖g0 α z.1‖]
  exact mul_le_mul (mul_le_mul_of_nonneg_left (fi_g0_anti_abs h1 h2.le) (exp_pos _).le) (cb z)
   (norm_nonneg _) (mul_nonneg (exp_pos _).le (norm_nonneg _))
lemma g0_conv {α M : ℝ} {U : ℝ → ℝ} (α0 : -1 < α) (α1 : α < 1) (Um : Measurable U) (hM : ∀ x, ‖U x‖ ≤ M)
  (x : ℝ) : IntegrableOn (fun u => exp (-(1 * u)) * ∫ w in Ioi 0, g0 α w * U (x - u + w)) (Ioi 0) ∧
  ∫ u in Ioi 0, exp (-(1 * u)) * ∫ w in Ioi 0, g0 α w * U (x - u + w)
   = (1 / (1 - α) - 1) * Kc 1 U x + ∫ w in Ioi 0, Pg α w * U (x + w) := by
 obtain ⟨gi, _⟩ := g0_int α0 α1
 set F : ℝ → ℝ → ℝ := fun u y => exp (-u) * (g0 α y * U (x - u + y)) with hF
 have Fi : Integrable (Function.uncurry F) ((volume.restrict (Ioi 0)).prod (volume.restrict (Ioi 0))) := by
  refine (((integrableOn_exp_neg_Ioi 0).mul_prod gi).mul_bdd (g := fun z => U (x - z.1 + z.2)) (c := M)
   (Um.comp (by fun_prop)).aestronglyMeasurable (Eventually.of_forall fun z => hM _)).congr
   (Eventually.of_forall fun z => ?_)
  simp only [Function.uncurry, hF, mul_assoc]
 have K1A : (fun u => exp (-(1 * u)) * ∫ w in Ioi 0, g0 α w * U (x - u + w)) = fun u => ∫ y in Ioi 0, F u y := by
  funext u; simp only [hF, one_mul, integral_const_mul]
 set G1 : ℝ → ℝ → ℝ := fun u y => if y ≤ u then F u y else 0 with hG1
 have i1 : Integrable (Function.uncurry G1) ((volume.restrict (Ioi 0)).prod (volume.restrict (Ioi 0))) :=
  Fi.indicator (measurableSet_le measurable_snd measurable_fst)
 have i2 := g0_prod α0 α1 (c := fun z => U (x + z.1)) (M := M) (Um.comp (by fun_prop)) (fun z => hM _)
 have split : ∀ᵐ u ∂(volume.restrict (Ioi (0:ℝ))), ∫ y in Ioi 0, F u y
   = (∫ y in Ioi 0, G1 u y) + ∫ w in Ioi 0, exp (-u) * g0 α (w + u) * U (x + w) := by
  filter_upwards [Fi.prod_right_ae, ae_restrict_mem measurableSet_Ioi] with u hu (u0 : 0 < u)
  have e : (fun y => G1 u y) = (Iic u).indicator (F u) := by
   funext y; simp only [hG1, indicator_apply, mem_Iic]
  have h := intervalIntegral.integral_interval_add_Ioi (a := 0) (b := u) (f := F u) (μ := volume) hu
   (IntegrableOn.mono_set hu (Ioi_subset_Ioi u0.le))
  rw [← h, e, setIntegral_indicator measurableSet_Iic, Ioi_inter_Iic, intervalIntegral.integral_of_le u0.le,
   ← int_shift]
  congr 1
  refine integral_congr_ae (Eventually.of_forall fun w => ?_)
  simp only [hF]
  rw [add_comm u w, show x - u + (w + u) = x + w by ring]; ring
 have first : ∫ u in Ioi 0, ∫ y in Ioi 0, G1 u y = (1 / (1 - α) - 1) * Kc 1 U x := by
  rw [integral_integral_swap i1, ← (g0_lap α1).2, ← integral_mul_const]
  refine setIntegral_congr_fun measurableSet_Ioi fun y (y0 : 0 < y) => ?_
  have e : (fun u => G1 u y) = (Ici y).indicator (fun u => F u y) := by
   funext u; simp only [hG1, indicator_apply, mem_Ici]
  have h2 : Ioi (0:ℝ) ∩ Ici y = Ici y := inter_eq_right.2 fun u hu => show (0:ℝ) < u from lt_of_lt_of_le y0 hu
  rw [e, setIntegral_indicator measurableSet_Ici, h2, integral_Ici_eq_integral_Ioi, ← int_shift]
  unfold Kc
  rw [← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun v => ?_)
  simp only [hF, one_mul]
  rw [show x - (y + v) + y = x - v by ring, neg_add, exp_add]; ring
 refine ⟨by rw [K1A]; exact Fi.integral_prod_left, ?_⟩
 have j2 := i2.integral_prod_right
 rw [K1A, integral_congr_ae split, integral_add (f := fun u => ∫ y in Ioi 0, G1 u y)
  (g := fun u => ∫ w in Ioi 0, exp (-u) * g0 α (w + u) * U (x + w)) i1.integral_prod_left j2, first,
  ← integral_integral_swap i2]
 simp only [Pg, ← integral_mul_const]
lemma Pg_int {α : ℝ} (α0 : -1 < α) (α1 : α < 1) : IntegrableOn (Pg α) (Ioi 0) ∧
  ∫ w in Ioi 0, Pg α w = (∫ y in Ioi 0, g0 α y) - (1 / (1 - α) - 1) := by
 have int := g0_prod α0 α1 (c := fun _ => 1) measurable_const (M := 1) (fun _ => by simp)
 simp only [mul_one] at int
 refine ⟨int.integral_prod_left, ?_⟩
 have h := (g0_conv α0 α1 (U := fun _ => 1) (M := 1) measurable_const (fun _ => by simp) 0).2
 simp only [Kc, mul_one, one_mul, integral_mul_const, integral_exp_neg_Ioi_zero] at h
 linarith
lemma kernel_mass {l : ℝ} (l0 : -1 < l) (l1 : l < 1) :
  IntegrableOn (Kk l) (Ioi 0) ∧ ∫ w in Ioi 0, Kk l w = kst l - cpst l := by
 obtain ⟨gi, gv⟩ := g0_int l0 l1
 obtain ⟨pi, pv⟩ := Pg_int l0 l1
 have n0 : 0 < 1 - l := by linarith
 have G := (Gamma_pos_of_pos n0).ne'
 refine ⟨(gi.add (pi.const_mul l)).div_const _, ?_⟩
 unfold Kk kst cpst
 rw [integral_div, integral_add gi (pi.const_mul l), integral_const_mul, pv, gv,
  show (2:ℝ) - l = (1 - l) + 1 by ring, Gamma_add_one n0.ne']
 field_simp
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
lemma fi_ser (l : ℝ) {w : ℝ} (hw : 0 < w) :
  HasSum (fun j : ℕ => (∏ i ∈ Finset.range (j + 1), ((i:ℝ) + l) / (i + 1)) * exp (-(((j:ℝ) + 1) * w)))
   (g0 l w) := by
 set z := exp (-w) with hz
 have z0 : 0 < z := exp_pos _
 have z1 : z < 1 := exp_lt_one_iff.2 (neg_neg_of_pos hw)
 have mem : z ∈ Metric.eball (0:ℝ) 1 := by
  rw [mem_eball_zero_iff, ← ofReal_norm, ENNReal.ofReal_lt_one, norm_of_nonneg z0.le]
  exact z1
 have h := (one_div_one_sub_rpow_hasFPowerSeriesOnBall_zero l).hasSum mem
 simp only [FormalMultilinearSeries.ofScalars_apply_eq, zero_add, smul_eq_mul, fi_choose] at h
 have h' := (hasSum_nat_add_iff' 1).2 h
 simp only [Finset.sum_range_one, Finset.range_zero, Finset.prod_empty, pow_zero, mul_one] at h'
 have v : g0 l w = 1 / (1 - z) ^ l - 1 := by
  rw [g0, ← hz, rpow_neg (by linarith : 0 ≤ 1 - z), one_div]
 rw [v]
 refine h'.congr_fun fun j => ?_
 rw [hz, ← exp_nat_mul]; congr 2; push_cast; ring
lemma fi_Pg (l : ℝ) {w : ℝ} (hw : 0 < w) :
  HasSum (fun j : ℕ => (∏ i ∈ Finset.range (j + 1), ((i:ℝ) + l) / (i + 1)) * exp (-(((j:ℝ) + 1) * w))
   / ((j:ℝ) + 2)) (Pg l w) := by
 set c : ℕ → ℝ := fun j => (∏ i ∈ Finset.range (j + 1), ((i:ℝ) + l) / (i + 1)) * exp (-(((j:ℝ) + 1) * w))
  with hc'
 set F : ℕ → ℝ → ℝ := fun j u => c j * exp (-(((j:ℝ) + 2) * u)) with hF
 have j0 : ∀ j : ℕ, (0:ℝ) < j + 2 := fun j => by positivity
 have val : ∀ j : ℕ, ∫ u in Ioi (0:ℝ), exp (-(((j:ℝ) + 2) * u)) = 1 / ((j:ℝ) + 2) := by
  intro j
  simp only [← neg_mul]
  rw [integral_exp_mul_Ioi (neg_neg_of_pos (j0 j)), mul_zero, exp_zero, neg_div_neg_eq]
 have Fi : ∀ j, IntegrableOn (F j) (Ioi 0) := fun j => (exp_int_Ioi (j0 j)).const_mul _
 have S : Summable fun j => ∫ u in Ioi (0:ℝ), ‖F j u‖ := by
  refine (fi_ser l hw).summable.abs.of_nonneg_of_le (fun j => integral_nonneg fun y => norm_nonneg _) fun j => ?_
  simp only [hF, norm_mul, norm_of_nonneg (exp_pos _).le, integral_const_mul, val, norm_eq_abs]
  refine mul_le_of_le_one_right (abs_nonneg _) ((div_le_one (j0 j)).2 ?_)
  linarith [Nat.cast_nonneg (α := ℝ) j]
 have h := hasSum_integral_of_summable_integral_norm (μ := volume.restrict (Ioi 0)) Fi S
 have e : ∫ u in Ioi (0:ℝ), ∑' j, F j u = Pg l w := by
  refine setIntegral_congr_fun measurableSet_Ioi fun u (hu : 0 < u) => ?_
  refine (((fi_ser l (add_pos hw hu)).mul_left (exp (-u))).congr_fun fun j => ?_).tsum_eq
  simp only [hF, hc']
  rw [mul_left_comm (exp (-u)), mul_assoc, ← exp_add, ← exp_add]
  congr 2; ring_nf
 rw [e] at h
 refine h.congr_fun fun j => ?_
 simp only [hF, integral_const_mul, val, hc', mul_one_div]
lemma kernel_series {l w : ℝ} (l0 : -1 < l) (l1 : l < 1) (hw : 0 < w) :
  HasSum (fun j : ℕ => hc l (j + 1) * exp (-(((j:ℝ) + 1) * w))) (Gamma (2 - l) * Kk l w) := by
 have n0 : 0 < 1 - l := by linarith
 have G := (Gamma_pos_of_pos n0).ne'
 have v : Gamma (2 - l) * Kk l w = (1 - l) * (g0 l w + l * Pg l w) := by
  rw [Kk, show (2:ℝ) - l = (1 - l) + 1 by ring, Gamma_add_one n0.ne']
  field_simp
 rw [v]
 refine (((fi_ser l hw).add ((fi_Pg l hw).mul_left l)).mul_left (1 - l)).congr_fun fun j => ?_
 unfold hc
 have : (0:ℝ) < j + 2 := by positivity
 rw [show ((j + 1 : ℕ) : ℝ) + 1 = j + 2 by push_cast; ring]
 ring
lemma fi_hc_fac {l : ℝ} (l0 : -1 < l) (l1 : l < 1) (j : ℕ) : 0 ≤ (1 - l) * (1 + l / (((j + 1 : ℕ) : ℝ) + 1)) := by
 refine mul_nonneg (by linarith) ?_
 have q : (1:ℝ) ≤ ((j + 1 : ℕ) : ℝ) + 1 := by
  have := Nat.cast_nonneg (α := ℝ) (j + 1); linarith
 have : -1 ≤ l / (((j + 1 : ℕ) : ℝ) + 1) := by
  rw [le_div_iff₀ (by linarith)]; linarith
 linarith
lemma hc_nonneg {l : ℝ} (l0 : 0 ≤ l) (l1 : l < 1) (j : ℕ) : 0 ≤ hc l (j + 1) :=
 mul_nonneg (fi_hc_fac (by linarith) l1 j)
  (Finset.prod_nonneg fun i _ => div_nonneg (add_nonneg (Nat.cast_nonneg _) l0) (by positivity))
lemma hc_nonpos {l : ℝ} (l0 : -1 < l) (l1 : l ≤ 0) (j : ℕ) : hc l (j + 1) ≤ 0 := by
 refine mul_nonpos_of_nonneg_of_nonpos (fi_hc_fac l0 (by linarith) j) ?_
 rw [Finset.prod_range_succ']
 refine mul_nonpos_of_nonneg_of_nonpos (Finset.prod_nonneg fun i _ => div_nonneg ?_ (by positivity)) ?_
 ·have := Nat.cast_nonneg (α := ℝ) i; push_cast; linarith
 ·simpa using l1
lemma factor_id {l a κ : ℝ} {U : ℝ → ℝ} (l0 : -1 < l) (l1 : l < 1) (ha : 0 < a) (κ0 : 0 < κ) (κ1 : κ < 1)
  (B : Bd a κ U) (G : ℝ → ℝ)
  (hG : ∀ z, G z = (∫ y in Ioi 0, (g0 l y + 1) * U (z + y)) / Gamma (1 - l)) (x : ℝ) :
  G x + l * Kc 1 G x
   = (∫ w in Ioi 0, Kk l w * U (x + w)) + cpst l * Kc 1 U x + cst l * ∫ y in Ioi x, U y := by
 have n0 : 0 < 1 - l := by linarith
 have G0 := Gamma_pos_of_pos n0
 obtain ⟨gi, _⟩ := g0_int l0 l1
 obtain ⟨pi, _⟩ := Pg_int l0 l1
 obtain ⟨M, M0, hM⟩ := B.bdd ha.le κ0.le
 have Ui := B.int ha κ0
 set Z : ℝ → ℝ := fun z => ∫ y in Ioi z, U y with hZ
 have Ze : Z = fun z => (∫ y, U y) - ∫ y in Iic z, U y := by
  funext z
  have h := intervalIntegral.integral_Iic_add_Ioi (b := z) Ui.integrableOn Ui.integrableOn
  simp only [hZ]; linarith
 have dZ : ∀ z, HasDerivAt Z (-U z) z := fun z => by
  rw [Ze]; exact (Iic_deriv B.1 (fun _ => Ui.integrableOn) z).const_sub _
 have Zc : Continuous Z := continuous_iff_continuousAt.2 fun z => (dZ z).continuousAt
 have Zb : ∀ z, ‖Z z‖ ≤ ∫ y, ‖U y‖ := fun z =>
  (norm_integral_le_integral_norm _).trans (setIntegral_le_integral Ui.norm (Eventually.of_forall fun _ => norm_nonneg _))
 have e1 : IntegrableOn (fun u : ℝ => exp (-(1 * u))) (Ioi 0) := exp_int_Ioi one_pos
 have iZ : IntegrableOn (fun u => exp (-(1 * u)) * Z (x - u)) (Ioi 0) :=
  e1.mul_bdd (c := ∫ y, ‖U y‖) (g := fun u => Z (x - u))
   (Zc.comp (continuous_const.sub continuous_id)).aestronglyMeasurable (Eventually.of_forall fun u => Zb _)
 have shiftc : ∀ z : ℝ, AEStronglyMeasurable (fun w => U (z + w)) (volume.restrict (Ioi 0)) := fun z =>
  (B.1.comp (continuous_const.add continuous_id)).aestronglyMeasurable
 have gU : ∀ z, IntegrableOn (fun w => g0 l w * U (z + w)) (Ioi 0) := fun z =>
  gi.mul_bdd (shiftc z) (Eventually.of_forall fun w => hM _)
 set A : ℝ → ℝ := fun z => ∫ w in Ioi 0, g0 l w * U (z + w) with hA
 have GA : ∀ z, G z = (A z + Z z) / Gamma (1 - l) := by
  intro z
  have Us : IntegrableOn (fun w => U (z + w)) (Ioi 0) := (Ui.comp_add_left z).integrableOn
  rw [hG, hZ, hA]
  simp only
  rw [← int_shift U z, ← integral_add (gU z) Us]
  congr 1
  exact integral_congr_ae (Eventually.of_forall fun w => by simp only; ring)
 obtain ⟨BY, _⟩ := Kc_bd B ha.le κ0.le κ1
 set Y := Kc 1 U with hY
 have iU := Kc_intOn B ha.le κ0.le κ1 x
 have KZ : Kc 1 Z x = Z x + Y x := by
  set V : ℝ → ℝ := fun u => -(exp (-(1 * u)) * Z (x - u)) with hV
  have d : ∀ u, HasDerivAt V (exp (-(1 * u)) * Z (x - u) - exp (-(1 * u)) * U (x - u)) u := by
   intro u
   have a1 : HasDerivAt (fun u => exp (-(1 * u))) (-exp (-(1 * u))) u := by
    simpa using ((hasDerivAt_id u).const_mul 1).neg.exp
   have a2 : HasDerivAt (fun u => Z (x - u)) (U (x - u)) u := by
    simpa [Function.comp_def] using (dZ (x - u)).comp u ((hasDerivAt_id u).const_sub x)
   exact (a1.mul a2).neg.congr_deriv (by ring)
  have t : Tendsto V atTop (𝓝 0) := by
   have h : Tendsto (fun u : ℝ => exp (-u) * ∫ y, ‖U y‖) atTop (𝓝 0) := by
    simpa using tendsto_exp_neg_atTop_nhds_zero.mul_const (∫ y, ‖U y‖)
   refine squeeze_zero_norm (fun u => ?_) h
   rw [hV]; simp only [one_mul, norm_neg, norm_mul, norm_of_nonneg (exp_pos _).le]
   exact mul_le_mul_of_nonneg_left (Zb _) (exp_pos _).le
  have h := integral_Ioi_of_hasDerivAt_of_tendsto' (a := 0) (fun u _ => d u) (iZ.sub iU) t
  rw [integral_sub iZ iU] at h
  simp only [hV, neg_zero, exp_zero, one_mul, sub_zero, zero_sub, neg_neg] at h
  simp only [hY, Kc, one_mul]
  linarith
 have K1 := g0_conv l0 l1 B.1.measurable hM x
 have iA : IntegrableOn (fun u => exp (-(1 * u)) * A (x - u)) (Ioi 0) := K1.1
 have KA : Kc 1 A x = (1 / (1 - l) - 1) * Y x + ∫ w in Ioi 0, Pg l w * U (x + w) := K1.2
 have KG : Kc 1 G x = (Kc 1 A x + Kc 1 Z x) / Gamma (1 - l) := by
  unfold Kc
  rw [← integral_add iA iZ, ← integral_div]
  exact integral_congr_ae (Eventually.of_forall fun u => by simp only [GA]; ring)
 have iP : IntegrableOn (fun w => Pg l w * U (x + w)) (Ioi 0) :=
  pi.mul_bdd (shiftc x) (Eventually.of_forall fun w => hM _)
 have KK : ∫ w in Ioi 0, Kk l w * U (x + w)
   = (A x + l * ∫ w in Ioi 0, Pg l w * U (x + w)) / Gamma (1 - l) := by
  simp only [hA]
  rw [← integral_const_mul, ← integral_add (gU x) (iP.const_mul l), ← integral_div]
  exact integral_congr_ae (Eventually.of_forall fun w => by simp only [Kk]; ring)
 rw [GA x, KG, KA, KZ, KK, show (∫ y in Ioi x, U y) = Z x from rfl]
 unfold cpst cst
 rw [show (2:ℝ) - l = (1 - l) + 1 by ring, Gamma_add_one n0.ne']
 have := G0.ne'
 have := n0.ne'
 field_simp
 ring
end
end Smol1
end
section
open MeasureTheory Set Filter
open scoped ENNReal Topology
namespace Smol1
open Real
noncomputable section
def Hm (μ : Measure ℝ) (y : ℝ) : ℝ := μ.real (Ici y)
def Ja (μ : Measure ℝ) (a s : ℝ) : ℝ := ∫ y in Ioi 0, y ^ a * exp (-(s * y)) * Hm μ y
lemma Hm_meas (μ : Measure ℝ) : Measurable (Hm μ) :=
 Measurable.ennreal_toReal (Antitone.measurable fun _ _ h => measure_mono (Ici_subset_Ici.2 h))
lemma Hm_nonneg (μ : Measure ℝ) (y : ℝ) : 0 ≤ Hm μ y := measureReal_nonneg
lemma layer {α β a C : ℝ} {μ : Measure ℝ} {f : ℝ → ℝ} (P : WP α β μ) (ha : -1 < a)
  (i : Integrable (fun x => x ^ (1 + a)) μ) (fm : Measurable f) (fb : ∀ y, 0 < y → ‖f y‖ ≤ C * y ^ a) :
  IntegrableOn (fun y => f y * Hm μ y) (Ioi 0) ∧ Integrable (fun x => ∫ y in Ioc 0 x, f y) μ ∧
   ∫ y in Ioi 0, f y * Hm μ y = ∫ x, (∫ y in Ioc 0 x, f y) ∂μ := by
 have := P.sfin
 set F : ℝ → ℝ → ℝ := fun x y => (Iic x).indicator f y with hF
 have Fm : Measurable (Function.uncurry F) := by
  have e : Function.uncurry F = fun z => if z.2 ≤ z.1 then f z.2 else 0 := by
   funext z; simp only [Function.uncurry, hF, indicator_apply, mem_Iic]
  rw [e]
  exact Measurable.ite (measurableSet_le measurable_snd measurable_fst) (fm.comp measurable_snd)
   measurable_const
 have res : ∀ (g : ℝ → ℝ) (x : ℝ), ∫ y in Ioi 0, (Iic x).indicator g y = ∫ y in Ioc 0 x, g y := fun g x => by
  rw [setIntegral_indicator measurableSet_Iic, Ioi_inter_Iic]
 have dom : ∀ x, IntegrableOn (fun y => C * y ^ a) (Ioc 0 x) := fun x => (rpow_intOn ha x).const_mul C
 have fi : ∀ x, IntegrableOn f (Ioc 0 x) := fun x => (dom x).mono' fm.aestronglyMeasurable (by
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with y hy using fb y hy.1)
 have int : Integrable (Function.uncurry F) (μ.prod (volume.restrict (Ioi 0))) := by
  refine (integrable_prod_iff Fm.aestronglyMeasurable).2 ⟨Eventually.of_forall fun x => ?_, ?_⟩
  ·show Integrable ((Iic x).indicator f) (volume.restrict (Ioi 0))
   rw [integrable_indicator_iff measurableSet_Iic, IntegrableOn, Measure.restrict_restrict measurableSet_Iic,
    inter_comm, Ioi_inter_Iic]
   exact fi x
  refine (i.const_mul (C / (1 + a))).mono' Fm.stronglyMeasurable.norm.integral_prod_right'.aestronglyMeasurable ?_
  filter_upwards [mom_ae_pos P] with x hx
  have e : (fun y => ‖F x y‖) = (Iic x).indicator (fun y => ‖f y‖) := by
   funext y; simp only [hF, norm_indicator_eq_indicator_norm]
  simp only [Function.uncurry]
  rw [norm_of_nonneg (integral_nonneg fun _ => norm_nonneg _), e, res]
  refine (setIntegral_mono_on (fi x).norm (dom x) measurableSet_Ioc fun y hy => fb y hy.1).trans_eq ?_
  rw [integral_const_mul, ← intervalIntegral.integral_of_le hx.le, integral_rpow (Or.inl ha),
   zero_rpow (by linarith), sub_zero, add_comm 1 a]
  ring
 have l : ∀ y, ∫ x, F x y ∂μ = f y * Hm μ y := by
  intro y
  have e : (fun x => F x y) = (Ici y).indicator (fun _ => f y) := by
   funext x; simp only [hF, indicator_apply, mem_Ici, mem_Iic]
  rw [e, integral_indicator_const _ measurableSet_Ici, smul_eq_mul, mul_comm]; rfl
 have r : ∀ x, ∫ y in Ioi 0, F x y = ∫ y in Ioc 0 x, f y := fun x => res f x
 refine ⟨int.integral_prod_right.congr (Eventually.of_forall l),
  int.integral_prod_left.congr (Eventually.of_forall r), ?_⟩
 simp only [← l, ← r]
 exact (integral_integral_swap int).symm
lemma base {α β a : ℝ} {μ : Measure ℝ} (P : WP α β μ) (ha : -1 < a) (i : Integrable (fun x => x ^ (1 + a)) μ) :
  IntegrableOn (fun y => y ^ a * Hm μ y) (Ioi 0) ∧ ∫ y in Ioi 0, y ^ a * Hm μ y = Mom μ (1 + a) / (1 + a) := by
 have e : (fun x => ∫ y in Ioc 0 x, y ^ a) =ᵐ[μ] fun x => x ^ (1 + a) / (1 + a) := by
  filter_upwards [mom_ae_pos P] with x hx
  rw [← intervalIntegral.integral_of_le hx.le, integral_rpow (Or.inl ha),
   zero_rpow (by linarith), sub_zero, add_comm]
 obtain ⟨j, _, v⟩ := layer P ha i (C := 1) (f := fun y => y ^ a) (by fun_prop) (fun y hy => by
  rw [one_mul, norm_of_nonneg (rpow_nonneg hy.le _)])
 refine ⟨j, v.trans ?_⟩
 rw [integral_congr_ae e, integral_div]; rfl
lemma Ja_dom {a s y : ℝ} (μ : Measure ℝ) (hs : 0 ≤ s) (hy : 0 < y) :
  ‖y ^ a * exp (-(s * y)) * Hm μ y‖ ≤ y ^ a * Hm μ y := by
 have p := rpow_nonneg hy.le a
 rw [norm_of_nonneg (mul_nonneg (mul_nonneg p (exp_pos _).le) (Hm_nonneg _ _))]
 exact mul_le_mul_of_nonneg_right (mul_le_of_le_one_right p
  (exp_le_one_iff.2 (neg_nonpos.2 (mul_nonneg hs hy.le)))) (Hm_nonneg _ _)
lemma Ja_int {α β a s : ℝ} {μ : Measure ℝ} (P : WP α β μ) (ha : -1 < a) (hs : 0 ≤ s)
  (i : Integrable (fun x => x ^ (1 + a)) μ) :
  IntegrableOn (fun y => y ^ a * exp (-(s * y)) * Hm μ y) (Ioi 0) := by
 refine (base P ha i).1.mono' (((by fun_prop : Measurable fun y : ℝ => y ^ a * exp (-(s * y))).mul
  (Hm_meas μ)).aestronglyMeasurable) ?_
 filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy using Ja_dom μ hs hy
lemma Ja_nonneg (μ : Measure ℝ) (a s : ℝ) : 0 ≤ Ja μ a s :=
 setIntegral_nonneg measurableSet_Ioi fun y hy =>
  mul_nonneg (mul_nonneg (rpow_nonneg (le_of_lt hy) _) (exp_pos _).le) (Hm_nonneg _ _)
lemma Ja_le {α β a s : ℝ} {μ : Measure ℝ} (P : WP α β μ) (ha : -1 < a) (hs : 0 ≤ s)
  (i : Integrable (fun x => x ^ (1 + a)) μ) : Ja μ a s ≤ Mom μ (1 + a) / (1 + a) := by
 rw [← (base P ha i).2]
 refine setIntegral_mono_on (Ja_int P ha hs i) (base P ha i).1 measurableSet_Ioi fun y hy => ?_
 exact (le_abs_self _).trans (Ja_dom μ hs hy)
lemma Ja_zero {α β a : ℝ} {μ : Measure ℝ} (P : WP α β μ) (ha : -1 < a)
  (i : Integrable (fun x => x ^ (1 + a)) μ) : Ja μ a 0 = Mom μ (1 + a) / (1 + a) := by
 rw [← (base P ha i).2, Ja]
 simp only [zero_mul, neg_zero, exp_zero, mul_one]
lemma Ja_cont {α β a s : ℝ} {μ : Measure ℝ} (P : WP α β μ) (ha : -1 < a) (hs : 0 < s)
  (i : Integrable (fun x => x ^ (1 + a)) μ) : ContinuousAt (Ja μ a) s := by
 refine continuousAt_of_dominated (bound := fun y => y ^ a * Hm μ y)
  (Eventually.of_forall fun t => (((by fun_prop : Measurable fun y : ℝ => y ^ a * exp (-(t * y))).mul
   (Hm_meas μ)).aestronglyMeasurable)) ?_ (base P ha i).1
  (Eventually.of_forall fun y => by fun_prop)
 filter_upwards [eventually_gt_nhds hs] with t ht
 filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy using Ja_dom μ ht.le hy
lemma frac_J {α β a s : ℝ} {μ : Measure ℝ} (P : WP α β μ) (ha : -1 < a) (ha1 : a < 1) (hs : 0 ≤ s)
  (i : Integrable (fun x => x ^ (1 + a)) μ) :
  ∫ t in Ioi 0, t ^ (-a) * Ja μ 1 (s + t) = Gamma (1 - a) * Ja μ a s := by
 set F : ℝ → ℝ → ℝ := fun t y => t ^ (-a) * (y ^ (1:ℝ) * exp (-((s + t) * y)) * Hm μ y) with hF
 have inner : ∀ y, 0 < y → IntegrableOn (fun t => F t y) (Ioi 0) ∧
   ∫ t in Ioi 0, F t y = Gamma (1 - a) * (y ^ a * exp (-(s * y)) * Hm μ y) := by
  intro y hy
  have v := integral_rpow_mul_exp_neg_mul_Ioi (sub_pos.2 ha1) hy
  rw [show (1:ℝ) - a - 1 = -a by ring] at v
  have e2 : y * (1 / y) ^ (1 - a) = y ^ a := by
   rw [one_div, inv_rpow hy.le, ← rpow_neg hy.le]
   conv_lhs => lhs; rw [← rpow_one y]
   rw [← rpow_add hy]; congr 1; ring
  have ig : IntegrableOn (fun t => t ^ (-a) * exp (-(y * t))) (Ioi 0) :=
   Integrable.of_integral_ne_zero (by
    rw [v]
    exact (mul_pos (rpow_pos_of_pos (one_div_pos.2 hy) _)
     (Gamma_pos_of_pos (sub_pos.2 ha1))).ne')
  have e : (fun t => F t y) = fun t => y * exp (-(s * y)) * Hm μ y * (t ^ (-a) * exp (-(y * t))) := by
   funext t
   simp only [hF, rpow_one]
   rw [show -((s + t) * y) = -(s * y) + -(y * t) by ring, exp_add]; ring
  rw [e]
  refine ⟨ig.const_mul _, ?_⟩
  rw [integral_const_mul, v, ← e2]; ring
 have int : Integrable (Function.uncurry F) ((volume.restrict (Ioi 0)).prod (volume.restrict (Ioi 0))) := by
  have m : AEStronglyMeasurable (Function.uncurry F) ((volume.restrict (Ioi 0)).prod (volume.restrict (Ioi 0))) := by
   refine Measurable.aestronglyMeasurable ?_
   exact (by fun_prop : Measurable fun p : ℝ × ℝ => p.1 ^ (-a)).mul
    ((by fun_prop : Measurable fun p : ℝ × ℝ => p.2 ^ (1:ℝ) * exp (-((s + p.1) * p.2))).mul
     ((Hm_meas μ).comp measurable_snd))
  refine (integrable_prod_iff' m).2 ⟨?_, ?_⟩
  ·filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy using (inner y hy).1
  ·refine ((Ja_int P ha hs i).const_mul (Gamma (1 - a))).congr ?_
   filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
   rw [← (inner y hy).2]
   refine setIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
   refine (norm_of_nonneg ?_).symm
   exact mul_nonneg (rpow_nonneg (le_of_lt ht) _) (mul_nonneg (mul_nonneg
    (rpow_nonneg (le_of_lt hy) _) (exp_pos _).le) (Hm_nonneg _ _))
 unfold Ja
 simp only [← integral_const_mul]
 rw [integral_integral_swap int]
 exact setIntegral_congr_fun measurableSet_Ioi fun y hy => (inner y hy).2
lemma J_log {α β a : ℝ} {μ : Measure ℝ} (P : WP α β μ) (ha : -1 < a) (i : Integrable (fun x => x ^ (1 + a)) μ)
  (x : ℝ) : IntegrableOn (fun y => Ja μ a (exp y) * exp y) (Iic x) ∧
   IntegrableOn (fun y => y ^ (a - 1) * (1 - exp (-(exp x * y))) * Hm μ y) (Ioi 0) ∧
   ∫ y in Iic x, Ja μ a (exp y) * exp y
    = ∫ y in Ioi 0, y ^ (a - 1) * (1 - exp (-(exp x * y))) * Hm μ y := by
 set s := exp x with hs
 have s0 : 0 < s := exp_pos x
 have int : Integrable (Function.uncurry fun t y => y ^ a * exp (-(t * y)) * Hm μ y)
   ((volume.restrict (Ioc 0 s)).prod (volume.restrict (Ioi 0))) := by
  have c : Integrable (fun _ : ℝ => (1:ℝ)) (volume.restrict (Ioc 0 s)) := integrable_const _
  refine (c.mul_prod (base P ha i).1).mono' ?_ ?_
  ·refine Measurable.aestronglyMeasurable ?_
   exact (by fun_prop : Measurable fun p : ℝ × ℝ => p.2 ^ a * exp (-(p.1 * p.2))).mul
    ((Hm_meas μ).comp measurable_snd)
  ·rw [Measure.prod_restrict]
   filter_upwards [ae_restrict_mem (measurableSet_Ioc.prod measurableSet_Ioi)] with w hw
   simp only [Function.uncurry, one_mul]
   exact Ja_dom μ hw.1.1.le hw.2
 have inner : ∀ y ∈ Ioi (0:ℝ), ∫ t in Ioc 0 s, y ^ a * exp (-(t * y)) * Hm μ y
   = y ^ (a - 1) * (1 - exp (-(s * y))) * Hm μ y := by
  intro y (y0 : 0 < y)
  have e : ∫ t in Ioc 0 s, exp (-(t * y)) = (1 - exp (-(s * y))) / y := by
   have d : ∀ t ∈ uIcc 0 s, HasDerivAt (fun t => -exp (-(t * y)) / y) (exp (-(t * y))) t := by
    intro t _
    have := ((((hasDerivAt_id t).mul_const y).neg.exp).neg).div_const y
    refine this.congr_deriv ?_
    simp only [Pi.neg_apply, id]; field_simp
   rw [← intervalIntegral.integral_of_le s0.le, intervalIntegral.integral_eq_sub_of_hasDerivAt d
    ((by fun_prop : Continuous fun t => exp (-(t * y))).intervalIntegrable 0 s)]
   rw [zero_mul, neg_zero, exp_zero]; ring
  rw [integral_mul_const, integral_const_mul, e, rpow_sub_one y0.ne']
  ring
 have main : ∫ t in Ioc 0 s, Ja μ a t = ∫ y in Ioi 0, y ^ (a - 1) * (1 - exp (-(s * y))) * Hm μ y := by
  unfold Ja
  rw [integral_integral_swap int]
  exact setIntegral_congr_fun measurableSet_Ioi inner
 have img : exp '' Iic x = Ioc 0 s := by
  ext t
  constructor
  ·rintro ⟨y, hy, rfl⟩
   exact ⟨exp_pos _, exp_le_exp.2 hy⟩
  ·rintro ⟨t0, ts⟩
   exact ⟨log t, (log_le_iff_le_exp t0).2 ts, exp_log t0⟩
 have der : ∀ y ∈ Iic x, HasDerivWithinAt exp (exp y) (Iic x) y :=
  fun y _ => (hasDerivAt_exp y).hasDerivWithinAt
 have I1 := integrableOn_image_iff_integrableOn_abs_deriv_smul measurableSet_Iic der
  exp_injective.injOn (Ja μ a)
 have I2 := integral_image_eq_integral_abs_deriv_smul measurableSet_Iic der
  exp_injective.injOn (Ja μ a)
 rw [img] at I1 I2
 have e : (fun y => |exp y| • Ja μ a (exp y)) = fun y => Ja μ a (exp y) * exp y := by
  funext y; rw [abs_exp, smul_eq_mul, mul_comm]
 rw [e] at I1 I2
 refine ⟨I1.1 (int.integral_prod_left.congr (Eventually.of_forall fun t => ?_)), ?_, I2.symm.trans main⟩
 ·simp only [Function.uncurry, Ja]
 ·refine int.integral_prod_right.congr ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy using inner y hy
lemma Tr_J {α β a : ℝ} {μ : Measure ℝ} (P : WP α β μ) (ha : -1 < a)
  (i : Integrable (fun x => x ^ (1 + a)) μ) (x : ℝ) :
  Tr μ a (exp x) / exp x
   = Ja μ a (exp x) + a * Kc 1 (fun t => Ja μ a (exp t)) x := by
 obtain ⟨_, _, v⟩ := J_log P ha i x
 set s := exp x with hs'
 have hs : 0 < s := exp_pos x
 set g : ℝ → ℝ := fun y => y ^ (a - 1) * (1 - exp (-(s * y))) / s with hg
 have gm : Measurable g := by simp only [hg]; fun_prop
 have m : ∀ y, 0 < y → 0 ≤ 1 - exp (-(s * y)) ∧ 1 - exp (-(s * y)) ≤ s * y := by
  intro y hy
  refine ⟨(one_sub_exp_pos (mul_pos hs hy)).le, ?_⟩
  have := add_one_le_exp (-(s * y))
  linarith
 have g0 : ∀ y, 0 < y → 0 ≤ g y := fun y hy =>
  div_nonneg (mul_nonneg (rpow_nonneg hy.le _) (m y hy).1) hs.le
 have xa : ∀ y : ℝ, 0 < y → y * y ^ (a - 1) = y ^ a := fun y hy => by
  rw [rpow_sub_one hy.ne']; field_simp
 have gb : ∀ y, 0 < y → g y ≤ y ^ a := by
  intro y hy
  simp only [hg]
  rw [div_le_iff₀ hs, ← xa y hy]
  exact (mul_le_mul_of_nonneg_left (m y hy).2 (rpow_nonneg hy.le _)).trans_eq (by ring)
 set e : ℝ → ℝ := fun y => y ^ a * exp (-(s * y)) with he
 have em : Measurable e := by simp only [he]; fun_prop
 have e0 : ∀ y, 0 < y → 0 ≤ e y := fun y hy => mul_nonneg (rpow_nonneg hy.le _) (exp_pos _).le
 have eb : ∀ y, 0 < y → e y ≤ y ^ a := fun y hy => mul_le_of_le_one_right (rpow_nonneg hy.le _)
  (exp_le_one_iff.2 (neg_nonpos.2 (mul_pos hs hy).le))
 have nm : ∀ f : ℝ → ℝ, (∀ y, 0 < y → 0 ≤ f y) → (∀ y, 0 < y → f y ≤ y ^ a) →
   ∀ y, 0 < y → ‖f y‖ ≤ 1 * y ^ a := fun f f0 fb y hy => by
  rw [one_mul, norm_of_nonneg (f0 y hy)]; exact fb y hy
 have ii : ∀ f : ℝ → ℝ, Measurable f → (∀ y, 0 < y → ‖f y‖ ≤ 1 * y ^ a) → ∀ x, IntegrableOn f (Ioc 0 x) :=
  fun f fm fb x => by
   refine (rpow_intOn ha x).mono' fm.aestronglyMeasurable ?_
   filter_upwards [ae_restrict_mem measurableSet_Ioc] with y hy
   rw [← one_mul (y ^ a)]; exact fb y hy.1
 have ei := ii e em (nm e e0 eb)
 have gi := ii g gm (nm g g0 gb)
 obtain ⟨j1, ie, v1⟩ := layer P ha i em (nm e e0 eb)
 obtain ⟨j2, ig, v2⟩ := layer P ha i gm (nm g g0 gb)
 have eg : ∀ y, g y * Hm μ y = y ^ (a - 1) * (1 - exp (-(s * y))) * Hm μ y / s := fun y => by
  simp only [hg]; ring
 have PT : Kc 1 (fun t => Ja μ a (exp t)) x = ∫ y in Ioi 0, g y * Hm μ y := by
  have e : (fun y => exp (-(1 * (x - y))) * Ja μ a (exp y))
    = fun y => Ja μ a (exp y) * exp y / s := by
   funext y; rw [one_mul, neg_sub, exp_sub, ← hs']; ring
  rw [Kc_eq_Iic, e, integral_div, v]
  simp only [eg, integral_div]
 have atom : ∀ x, 0 < x → x * g x = (∫ y in Ioc 0 x, e y) + a * ∫ y in Ioc 0 x, g y := by
  intro x hx
  have Fd : ∀ y, 0 < y → HasDerivAt (fun y => y * g y) (e y + a * g y) y := by
   intro y hy
   have h1 := hasDerivAt_rpow_const (p := a) (Or.inl hy.ne')
   have h2 : HasDerivAt (fun y => 1 - exp (-(s * y))) (-(exp (-(s * y)) * -(s * 1))) y :=
    (((hasDerivAt_id y).const_mul s).neg.exp).const_sub 1
   have h : HasDerivAt (fun y => y ^ a * (1 - exp (-(s * y))) / s) (e y + a * g y) y := by
    refine ((h1.mul h2).div_const s).congr_deriv ?_
    simp only [hg, he]
    field_simp
    ring
   refine h.congr_of_eventuallyEq ?_
   filter_upwards [lt_mem_nhds hy] with z hz
   simp only [hg]; rw [← xa z hz]; ring
  have l : Tendsto (fun y => y * g y) (𝓝[>] 0) (𝓝 0) := by
   refine squeeze_zero_norm' (a := fun y => y ^ (a + 1)) ?_ ?_
   ·filter_upwards [self_mem_nhdsWithin] with y (hy : 0 < y)
    rw [norm_of_nonneg (mul_nonneg hy.le (g0 y hy)), rpow_add_one hy.ne', mul_comm (y ^ a)]
    exact mul_le_mul_of_nonneg_left (gb y hy) hy.le
   ·have := (continuousAt_rpow_const 0 (a + 1) (Or.inr (by linarith))).tendsto
    rw [zero_rpow (by linarith)] at this
    exact this.mono_left nhdsWithin_le_nhds
  have i12 : IntegrableOn (fun y => e y + a * g y) (Ioc 0 x) := (ei x).add ((gi x).const_mul a)
  have ftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_tendsto hx (fun y hy => Fd y hy.1)
   ((intervalIntegrable_iff_integrableOn_Ioc_of_le hx.le).2 i12) l
   ((Fd x hx).continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
  rw [intervalIntegral.integral_of_le hx.le, sub_zero,
   integral_add (ei x) ((gi x).const_mul a), integral_const_mul] at ftc
  exact ftc.symm
 have J : Ja μ a s = ∫ y in Ioi 0, e y * Hm μ y := rfl
 rw [J, PT, v1, v2, Tr, ← integral_div, ← integral_const_mul, ← integral_add ie (ig.const_mul a)]
 refine integral_congr_ae ?_
 filter_upwards [mom_ae_pos P] with x hx
 rw [← atom x hx]
 simp only [hg, k0]
 rw [← xa x hx]; ring
lemma Ef_int {α β s : ℝ} {μ : Measure ℝ} (P : WP α β μ) (hs : 0 < s) (i1 : Integrable (fun x => x) μ) :
  Integrable (fun x => 1 - (1 + s * x) * exp (-(s * x))) μ := by
 refine (i1.const_mul s).mono' (Measurable.aestronglyMeasurable (by fun_prop)) ?_
 filter_upwards [mom_ae_pos P] with x hx
 have X0 := mul_pos hs hx
 have h1 : (1 + s * x) * exp (-(s * x)) ≤ 1 := by
  have := mul_le_mul_of_nonneg_right (add_one_le_exp (s * x)) (exp_pos (-(s * x))).le
  rwa [← exp_add, add_neg_cancel, exp_zero, add_comm (s * x)] at this
 have h2 := add_one_le_exp (-(s * x))
 have h4 : exp (-(s * x)) ≤ 1 := exp_le_one_iff.2 (neg_nonpos.2 X0.le)
 rw [norm_of_nonneg (sub_nonneg.2 h1)]
 nlinarith [mul_le_mul_of_nonneg_left h4 X0.le, mul_nonneg X0.le (exp_pos (-(s * x))).le]
lemma J_one {α β s : ℝ} {μ : Measure ℝ} (P : WP α β μ) (hs : 0 < s) (i1 : Integrable (fun x => x) μ) :
  Ja μ 1 s = Ef μ s / s ^ 2 := by
 have atom : ∀ x, 0 ≤ x → ∫ y in Ioc 0 x, y * exp (-(s * y))
   = (1 - (1 + s * x) * exp (-(s * x))) / s ^ 2 := by
  intro x hx
  have d : ∀ y ∈ uIcc 0 x, HasDerivAt (fun y => -((1 + s * y) * exp (-(s * y))) / s ^ 2)
    (y * exp (-(s * y))) y := by
   intro y _
   have h1 : HasDerivAt (fun y => 1 + s * y) (s * 1) y := ((hasDerivAt_id y).const_mul s).const_add 1
   have h2 : HasDerivAt (fun y => exp (-(s * y))) (exp (-(s * y)) * -(s * 1)) y :=
    (((hasDerivAt_id y).const_mul s).neg).exp
   refine ((h1.mul h2).neg.div_const _).congr_deriv ?_
   field_simp
   ring
  rw [← intervalIntegral.integral_of_le hx, intervalIntegral.integral_eq_sub_of_hasDerivAt d
   ((by fun_prop : Continuous fun y => y * exp (-(s * y))).intervalIntegrable 0 x)]
  simp only [mul_zero, neg_zero, exp_zero, add_zero, mul_one]
  ring
 have e : (fun x => ∫ y in Ioc 0 x, y * exp (-(s * y)))
   =ᵐ[μ] fun x => (1 - (1 + s * x) * exp (-(s * x))) / s ^ 2 := by
  filter_upwards [mom_ae_pos P] with x hx using atom x hx.le
 have i0 : Integrable (fun x => x ^ (1 + (0:ℝ))) μ := by simpa only [add_zero, rpow_one] using i1
 have v := (layer P (by norm_num) i0 (C := 1 / s) (f := fun y => y * exp (-(s * y))) (by fun_prop)
  (fun y hy => by
   rw [norm_of_nonneg (mul_nonneg hy.le (exp_pos _).le), rpow_zero, mul_one,
    le_div_iff₀ hs]
   have := mul_le_mul_of_nonneg_right (add_one_le_exp (s * y)) (exp_pos (-(s * y))).le
   rw [← exp_add, add_neg_cancel, exp_zero] at this
   nlinarith [exp_pos (-(s * y))])).2.2
 unfold Ja Ef
 simp only [rpow_one]
 rw [v, integral_congr_ae e, integral_div]
lemma B_le {α β Zc s : ℝ} {μ : Measure ℝ} (P : WP α β μ) (hs : 0 < s)
  (hD : ∀ X, 0 < X → 1 - X / (exp X - 1) ≤ Zc * X ^ α)
  (tr : Ef μ s = Tr μ α s * Tr μ β s) (ia : Integrable (fun x => x ^ (1 + α)) μ)
  (i1 : Integrable (fun x => x) μ) : Tr μ β s ≤ Zc * s ^ α := by
 have Ap := ra_tr_pos P hs ia
 have h : Ef μ s ≤ Zc * s ^ α * Tr μ α s := by
  unfold Ef Tr
  rw [← integral_const_mul]
  refine integral_mono_ae (Ef_int P hs i1)
   ((ra_tr_int (p := α) (mom_ae_pos P) hs.le (by rwa [add_comm])).const_mul _) ?_
  filter_upwards [mom_ae_pos P] with x hx
  have X0 := mul_pos hs hx
  have h := mul_le_mul_of_nonneg_left (hD _ X0) (one_sub_exp_pos X0).le
  have e1 : (1 - exp (-(s * x))) * (s * x / (exp (s * x) - 1))
    = s * x * exp (-(s * x)) := by
   have : exp (s * x) - 1 ≠ 0 := (sub_pos.2 (one_lt_exp_iff.2 X0)).ne'
   rw [exp_neg]
   field_simp
  rw [mul_sub, e1, mul_rpow hs.le hx.le] at h
  exact le_trans (le_of_eq (by ring)) (h.trans_eq (by ring))
 rw [tr, mul_comm] at h
 exact le_of_mul_le_mul_right h Ap
def Um (α : ℝ) (μ : Measure ℝ) (x : ℝ) : ℝ := exp ((1 - α) * x) * Ja μ 1 (exp x)
lemma sub_exp (F : ℝ → ℝ) (a x : ℝ) :
  ∫ t in Ioi 0, t ^ (-a) * F (exp x + t)
   = exp ((1 - a) * x) * ∫ y in Ioi 0, (exp y - 1) ^ (-a) * exp y * F (exp (x + y)) := by
 set s := exp x with hs
 have s0 : 0 < s := exp_pos x
 have img : (fun y => s * (exp y - 1)) '' Ioi 0 = Ioi 0 := by
  ext t
  constructor
  ·rintro ⟨y, hy, rfl⟩
   exact mul_pos s0 (sub_pos.2 (one_lt_exp_iff.2 hy))
  ·intro (ht : 0 < t)
   have q : 0 < t / s := div_pos ht s0
   refine ⟨log (1 + t / s), log_pos (by linarith), ?_⟩
   simp only
   rw [exp_log (by linarith)]
   field_simp
   ring
 have der : ∀ y ∈ Ioi (0:ℝ), HasDerivWithinAt (fun y => s * (exp y - 1)) (s * exp y) (Ioi 0) y :=
  fun y _ => (((hasDerivAt_exp y).sub_const 1).const_mul s).hasDerivWithinAt
 have inj : InjOn (fun y => s * (exp y - 1)) (Ioi 0) := fun u _ v _ h => by
  have := mul_left_cancel₀ s0.ne' h
  exact exp_injective (by linarith)
 have h := integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi der inj
  (fun t => t ^ (-a) * F (s + t))
 rw [img] at h
 rw [h, ← integral_const_mul]
 refine setIntegral_congr_fun measurableSet_Ioi fun y hy => ?_
 have e1 : 0 ≤ exp y - 1 := sub_nonneg.2 (one_le_exp (le_of_lt hy))
 have e2 : s + s * (exp y - 1) = exp (x + y) := by rw [exp_add, ← hs]; ring
 have e3 : exp ((1 - a) * x) = s * s ^ (-a) := by
  rw [hs, ← exp_mul, ← exp_add]; congr 1; ring
 simp only [smul_eq_mul]
 rw [abs_of_nonneg (mul_nonneg s0.le (exp_pos _).le), e2, mul_rpow s0.le e1, e3]
 ring
lemma J_exp {α β a : ℝ} {μ : Measure ℝ} (P : WP α β μ) (ha : -1 < a) (ha1 : a < 1)
  (i : Integrable (fun x => x ^ (1 + a)) μ) (x : ℝ) :
  Gamma (1 - a) * Ja μ a (exp x) = exp ((1 - a) * x) *
   ∫ y in Ioi 0, (exp y - 1) ^ (-a) * exp y * Ja μ 1 (exp (x + y)) := by
 rw [← frac_J P ha ha1 (exp_pos x).le i, sub_exp (Ja μ 1) a x]
lemma J_alpha {α β : ℝ} {μ : Measure ℝ} (P : WP α β μ) (α0 : 0 < α) (α1 : α < 1)
  (i : Integrable (fun x => x ^ (1 + α)) μ) (x : ℝ) :
  Ja μ α (exp x) = (∫ y in Ioi 0, (g0 α y + 1) * Um α μ (x + y)) / Gamma (1 - α) := by
 have G0 : 0 < Gamma (1 - α) := Gamma_pos_of_pos (by linarith)
 rw [eq_div_iff G0.ne', mul_comm, J_exp P (by linarith) α1 i x, ← integral_const_mul]
 refine setIntegral_congr_fun measurableSet_Ioi fun y hy => ?_
 have e : exp ((1 - α) * x) * (exp (-α * y) * exp y) = exp ((1 - α) * (x + y)) := by
  rw [← exp_add, ← exp_add]; congr 1; ring
 simp only [g0, sub_add_cancel, Um]
 rw [exp_sub_rpow hy, ← e]; ring
lemma cont_Um {α β : ℝ} {μ : Measure ℝ} (P : WP α β μ) (i2 : Integrable (fun x => x ^ (2:ℝ)) μ) :
  Continuous (Um α μ) := by
 have i1 : Integrable (fun x => x ^ (1 + (1:ℝ))) μ := by rwa [one_add_one_eq_two]
 refine continuous_iff_continuousAt.2 fun x => ?_
 refine (by fun_prop : ContinuousAt (fun x => exp ((1 - α) * x)) x).mul ?_
 exact (Ja_cont P (by norm_num) (exp_pos x) i1).comp continuous_exp.continuousAt
lemma Um_total {α β : ℝ} {μ : Measure ℝ} (P : WP α β μ) (α0 : 0 < α) (α1 : α < 1)
  (i : Integrable (fun x => x ^ (1 + α)) μ) :
  ∫ x, Um α μ x = Gamma (1 - α) * (Mom μ (1 + α) / (1 + α)) := by
 have h := frac_J P (by linarith) α1 le_rfl i
 simp only [zero_add] at h
 rw [Ja_zero P (by linarith) i] at h
 have h2 := integral_image_eq_integral_abs_deriv_smul MeasurableSet.univ
  (fun y _ => (hasDerivAt_exp y).hasDerivWithinAt) exp_injective.injOn
  (fun t => t ^ (-α) * Ja μ 1 t)
 rw [image_univ, range_exp, setIntegral_univ] at h2
 rw [← h, h2]
 refine integral_congr_ae (Eventually.of_forall fun x => ?_)
 simp only [Um, smul_eq_mul, abs_exp]
 rw [← mul_assoc, ← exp_mul, ← exp_add]; congr 2; ring
end
end Smol1
end
section
open MeasureTheory Set Filter
open scoped ENNReal Topology
namespace Smol1
open Real
noncomputable section
lemma dg_kernel {k U H H' : ℝ → ℝ} {M L B : ℝ} (k0 : ∀ w, 0 < w → 0 ≤ k w) (ka : AntitoneOn k (Ioi 0))
  (ki : IntegrableOn k (Ioi 0)) (Uc : Continuous U) (Ui : Integrable U) (Ub : ∀ x, |U x| ≤ M)
  (Ul : ∀ x y, |U x - U y| ≤ L * |x - y|) (eH : ∀ x, H x = ∫ w in Ioi 0, k w * U (x + w))
  (dH : ∀ x, HasDerivAt H (H' x) x) (Hb : ∀ x, |H' x| ≤ B) :
  ∫ x, U x * H' x ≤ 0 ∧ ∫ x, U x * H x ≤ (∫ w in Ioi 0, k w) * ∫ x, U x ^ 2 := by
 have M0 : 0 ≤ M := (abs_nonneg _).trans (Ub 0)
 have L0 : 0 ≤ L := by
  have h := (abs_nonneg _).trans (Ul 1 0)
  simpa using h
 have B0 : 0 ≤ B := (abs_nonneg _).trans (Hb 0)
 set C : ℝ → ℝ := fun w => ∫ x, U x * U (x + w) with hC
 have shiftU : ∀ w, Integrable (fun x => U (x + w)) := fun w => Ui.comp_add_right w
 have iUU : ∀ w, Integrable (fun x => U x * U (x + w)) := fun w =>
  Ui.mul_bdd (shiftU w).aestronglyMeasurable (Eventually.of_forall fun x => Ub _)
 have i2 : Integrable (fun x => U x ^ 2) := by
  refine (iUU 0).congr (Eventually.of_forall fun x => ?_)
  simp only [add_zero, sq]
 have C0 : C 0 = ∫ x, U x ^ 2 := by simp only [hC, add_zero, sq]
 have Cle : ∀ w, C w ≤ C 0 := by
  intro w
  have j : Integrable (fun x => U (x + w) ^ 2) := i2.comp_add_right w
  have h : ∫ x, U x * U (x + w) ≤ ∫ x, (1 / 2) * (U x ^ 2 + U (x + w) ^ 2) :=
   integral_mono (iUU w) ((i2.add j).const_mul _) fun x => by
    nlinarith [sq_nonneg (U x - U (x + w))]
  rw [integral_const_mul, integral_add i2 j, integral_add_right_eq_self (fun x => U x ^ 2) w] at h
  rw [C0]; simp only [hC]; linarith
 set N := ∫ x, |U x| with hN
 have N0 : 0 ≤ N := integral_nonneg fun x => abs_nonneg _
 have Cdiff : ∀ w, 0 ≤ w → C 0 - C w ≤ L * w * N := by
  intro w w0
  simp only [hC, hN]
  rw [← integral_sub (iUU 0) (iUU w), ← integral_const_mul]
  refine integral_mono ((iUU 0).sub (iUU w)) (Ui.abs.const_mul _) fun x => ?_
  simp only [add_zero]
  rw [← mul_sub, mul_comm (L * w)]
  refine (le_abs_self _).trans ?_
  rw [abs_mul]
  refine mul_le_mul_of_nonneg_left ((Ul _ _).trans_eq ?_) (abs_nonneg _)
  rw [sub_add_cancel_left, abs_neg, abs_of_nonneg w0]
 have p0 := pair_swap (g := U) Ui Uc Uc Ub ki
 have eUH : (fun x => U x * H x) = fun x => U x * ∫ w in Ioi 0, k w * U (x + w) := by
  funext x; rw [eH]
 have v0 : ∫ x, U x * H x = ∫ w in Ioi 0, k w * C w := by rw [eUH]; exact p0.2.2
 have i0 : IntegrableOn (fun w => k w * C w) (Ioi 0) := p0.2.1
 have iUH : Integrable (fun x => U x * H x) := by rw [eUH]; exact p0.1
 refine ⟨?_, ?_⟩
 swap
 ·rw [v0, ← C0, ← integral_mul_const]
  exact setIntegral_mono_on i0 (ki.mul_const _) measurableSet_Ioi fun w hw =>
   mul_le_mul_of_nonneg_left (Cle w) (k0 w hw)
 have key : ∀ h, 0 < h → ∫ x, U x * slope H x (x + h) ≤ L * N * ∫ w in Ioc 0 h, k w := by
  intro h h0
  have p1 := pair_swap (g := fun x => U (x + h)) (C := M) Ui Uc (Uc.comp (continuous_add_const h))
   (fun x => Ub _) ki
  have eUH1 : (fun x => U x * H (x + h)) = fun x => U x * ∫ w in Ioi 0, k w * U (x + w + h) := by
   funext x
   rw [eH]; congr 1
   exact integral_congr_ae (Eventually.of_forall fun w => by simp only; rw [add_right_comm])
  have eC : ∀ w, (∫ x, U x * U (x + w + h)) = C (h + w) := fun w => by
   simp only [hC]
   exact integral_congr_ae (Eventually.of_forall fun x => by simp only; rw [add_assoc, add_comm w])
  have v1 : ∫ x, U x * H (x + h) = ∫ w in Ioi 0, k w * C (h + w) := by
   rw [eUH1, p1.2.2]; simp only [eC]
  have i1 : IntegrableOn (fun w => k w * C (h + w)) (Ioi 0) := by
   have := p1.2.1; simp only [eC] at this; exact this
  have iUH1 : Integrable (fun x => U x * H (x + h)) := by rw [eUH1]; exact p1.1
  have pre : (fun u : ℝ => h + u) ⁻¹' Ioi h = Ioi 0 := by ext u; simp
  have shiftI : ∀ f : ℝ → ℝ, IntegrableOn (fun u => f (h + u)) (Ioi 0) → IntegrableOn f (Ioi h) := by
   intro f hf
   have := (measurePreserving_add_left volume h).integrableOn_comp_preimage
    (MeasurableEquiv.addLeft h).measurableEmbedding (f := f) (s := Ioi h)
   rw [pre] at this
   exact this.1 hf
  have j1 : IntegrableOn (fun w => k (w - h) * C w) (Ioi h) :=
   shiftI _ (by simp only [add_sub_cancel_left]; exact i1)
  have j2 : IntegrableOn (fun w => k (w - h)) (Ioi h) :=
   shiftI _ (by simp only [add_sub_cancel_left]; exact ki)
  have s1 : ∫ w in Ioi 0, k w * C (h + w) = ∫ w in Ioi h, k (w - h) * C w := by
   rw [← int_shift (fun w => k (w - h) * C w) h]
   simp only [add_sub_cancel_left]
  have s2 : ∫ w in Ioi h, k (w - h) = ∫ w in Ioi 0, k w := by
   rw [← int_shift (fun w => k (w - h)) h]
   simp only [add_sub_cancel_left]
  have split : ∀ f : ℝ → ℝ, IntegrableOn f (Ioi 0) →
    ∫ w in Ioi 0, f w = (∫ w in Ioc 0 h, f w) + ∫ w in Ioi h, f w := by
   intro f hf
   rw [← Ioc_union_Ioi_eq_Ioi h0.le]
   exact setIntegral_union (Ioc_disjoint_Ioi le_rfl) measurableSet_Ioi
    (hf.mono_set Ioc_subset_Ioi_self) (hf.mono_set (Ioi_subset_Ioi h0.le))
  have i0h := i0.mono_set (Ioi_subset_Ioi h0.le)
  have kih := ki.mono_set (Ioi_subset_Ioi h0.le)
  have tail : ∫ w in Ioi h, (k (w - h) - k w) * C w ≤ ∫ w in Ioi h, (k (w - h) - k w) * C 0 := by
   refine setIntegral_mono_on ?_ ((j2.sub kih).mul_const _) measurableSet_Ioi fun w (hw : h < w) => ?_
   ·refine (j1.sub i0h).congr (Eventually.of_forall fun w => ?_)
    simp only [Pi.sub_apply]; ring
   refine mul_le_mul_of_nonneg_left (Cle w) (sub_nonneg.2 ?_)
   exact ka (sub_pos.2 hw) (h0.trans hw) (by linarith)
  have e1 : ∫ w in Ioi h, (k (w - h) - k w) * C w
    = (∫ w in Ioi h, k (w - h) * C w) - ∫ w in Ioi h, k w * C w := by
   rw [← integral_sub j1 i0h]; exact integral_congr_ae (Eventually.of_forall fun w => by simp only; ring)
  have e2 : ∫ w in Ioi h, (k (w - h) - k w) * C 0 = (∫ w in Ioc 0 h, k w) * C 0 := by
   rw [integral_mul_const, integral_sub j2 kih, s2, split k ki, add_sub_cancel_right]
  have near : (∫ w in Ioc 0 h, k w) * C 0 - ∫ w in Ioc 0 h, k w * C w
    ≤ (∫ w in Ioc 0 h, k w) * (L * h * N) := by
   have a := ki.mono_set (show Ioc 0 h ⊆ Ioi 0 from fun _ hw => hw.1)
   have b := i0.mono_set (show Ioc 0 h ⊆ Ioi 0 from fun _ hw => hw.1)
   rw [← integral_mul_const, ← integral_mul_const, ← integral_sub (a.mul_const _) b]
   refine setIntegral_mono_on ((a.mul_const _).sub b) (a.mul_const _) measurableSet_Ioc fun w hw => ?_
   rw [← mul_sub]
   refine mul_le_mul_of_nonneg_left ((Cdiff w hw.1.le).trans ?_) (k0 w hw.1)
   exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hw.2 L0) N0
  have D : (∫ x, U x * H (x + h)) - ∫ x, U x * H x ≤ h * (L * N * ∫ w in Ioc 0 h, k w) := by
   rw [v1, v0, s1, split _ i0]
   linear_combination tail + near + e2 + (-1 : ℝ) * e1
  have e : (fun x => U x * slope H x (x + h)) = fun x => (U x * H (x + h) - U x * H x) / h := by
   funext x; rw [slope_def_field, add_sub_cancel_left]; ring
  rw [e, integral_div, integral_sub iUH1 iUH, div_le_iff₀ h0, mul_comm _ h]
  exact D
 have lim : Tendsto (fun h => ∫ x, U x * slope H x (x + h)) (𝓝[>] 0) (𝓝 (∫ x, U x * H' x)) := by
  have Hc : Continuous H := continuous_iff_continuousAt.2 fun x => (dH x).continuousAt
  refine tendsto_integral_filter_of_dominated_convergence (fun x => |U x| * B) ?_ ?_ (Ui.abs.mul_const _) ?_
  ·refine Eventually.of_forall fun h => Measurable.aestronglyMeasurable ?_
   simp only [slope_def_field]
   exact Uc.measurable.mul (((Hc.measurable.comp (measurable_id.add_const h)).sub Hc.measurable).div
    ((measurable_id.add_const h).sub measurable_id))
  ·filter_upwards [self_mem_nhdsWithin] with h (h0 : 0 < h)
   refine Eventually.of_forall fun x => ?_
   rw [norm_mul, norm_eq_abs, slope_def_field, add_sub_cancel_left, norm_div]
   refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
   rw [norm_of_nonneg h0.le, div_le_iff₀ h0]
   have := convex_univ.norm_image_sub_le_of_norm_hasDerivWithin_le (f := H) (f' := H') (C := B)
    (fun y _ => (dH y).hasDerivWithinAt) (fun y _ => Hb y) (mem_univ x) (mem_univ (x + h))
   rwa [add_sub_cancel_left, norm_of_nonneg h0.le] at this
  ·refine Eventually.of_forall fun x => Tendsto.const_mul _ ?_
   have t : Tendsto (fun h : ℝ => x + h) (𝓝[>] 0) (𝓝[≠] x) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    ·have : Tendsto (fun h : ℝ => x + h) (𝓝 0) (𝓝 (x + 0)) := tendsto_const_nhds.add tendsto_id
     rw [add_zero] at this
     exact this.mono_left nhdsWithin_le_nhds
    ·filter_upwards [self_mem_nhdsWithin] with h (h0 : 0 < h)
     exact (lt_add_of_pos_right x h0).ne'
   exact (hasDerivAt_iff_tendsto_slope.1 (dH x)).comp t
 have small : Tendsto (fun h => L * N * ∫ w in Ioc 0 h, k w) (𝓝[>] 0) (𝓝 (L * N * 0)) := by
  refine Tendsto.const_mul _ ?_
  have m : Tendsto (fun h => (volume.restrict (Ioi (0:ℝ))) (Ioc 0 h)) (𝓝[>] 0) (𝓝 0) := by
   have t : Tendsto (fun h : ℝ => ENNReal.ofReal h) (𝓝[>] 0) (𝓝 0) := by
    have := (ENNReal.continuous_ofReal.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi (0:ℝ)))
    rwa [ENNReal.ofReal_zero] at this
   refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds t (fun h => zero_le) fun h => ?_
   refine (Measure.restrict_apply_le _ _).trans_eq ?_
   rw [volume_Ioc, sub_zero]
  refine (Integrable.tendsto_setIntegral_nhds_zero ki m).congr fun h => ?_
  rw [Measure.restrict_restrict measurableSet_Ioc, inter_eq_left.2 Ioc_subset_Ioi_self]
 rw [mul_zero] at small
 refine le_of_tendsto_of_tendsto lim small ?_
 filter_upwards [self_mem_nhdsWithin] with h h0 using key h h0
lemma dg_deriv {ν : Measure ℝ} (pos : ∀ᵐ x ∂ν, 0 < x) {p s : ℝ} (hs : 0 < s)
  (i : Integrable (fun x => x ^ (p + 1)) ν) :
  HasDerivAt (Tr ν p) (∫ x, x ^ (p + 1) * exp (-(s * x)) ∂ν) s := by
 have m : ∀ t : ℝ, AEStronglyMeasurable (fun x => k0 (t * x) * x ^ p) ν := fun t =>
  ((continuous_k0.comp (continuous_const.mul continuous_id)).measurable.mul
   (measurable_id.pow_const p)).aestronglyMeasurable
 refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (bound := fun x => x ^ (p + 1))
  (F := fun t x => k0 (t * x) * x ^ p) (F' := fun t x => x ^ (p + 1) * exp (-(t * x)))
  (Ioi_mem_nhds hs) (Eventually.of_forall m) (ra_tr_int pos hs.le i)
  (Measurable.aestronglyMeasurable (by fun_prop)) ?_ i ?_).2
 ·filter_upwards [pos] with x hx t (ht : 0 < t)
  rw [norm_of_nonneg (mul_nonneg (rpow_nonneg hx.le _) (exp_pos _).le)]
  exact mul_le_of_le_one_right (rpow_nonneg hx.le _)
   (exp_le_one_iff.2 (neg_nonpos.2 (mul_pos ht hx).le))
 ·filter_upwards [pos] with x hx t _
  refine (((((hasDerivAt_id t).mul_const x).neg.exp).const_sub 1).mul_const (x ^ p)).congr_deriv ?_
  rw [rpow_add_one hx.ne']
  simp only [Pi.neg_apply, id_eq]; ring
lemma dg_side {α : ℝ} {ρ : Measure ℝ} (h0 : 0 < α) (h1 : α < 1 / 2) (R : WP α α ρ) :
  ∃ p p' : ℝ → ℝ, (∀ x, p x = Tr ρ α (exp x) / exp x) ∧ (∀ x, 0 < p x) ∧
   (∀ x, p x ≤ Mom ρ (1 + α)) ∧ (∀ x, HasDerivAt p (p' x) x) ∧ (∀ x, p' x ≤ 0 ∧ -p x ≤ p' x) ∧
   (∀ x, Um α ρ x = exp ((1 - α) * x) * p x ^ 2) ∧ Bd (1 - α) (1 - α) (Um α ρ) ∧
   Integrable (fun x => x ^ (1 + α)) ρ := by
 have M : ∀ q : ℝ, 1 ≤ q → q ≤ 2 → Integrable (fun x => x ^ q) ρ := fun q a b =>
  moments_pos h0 le_rfl (by linarith) R a b
 have ia := M (1 + α) (by linarith) (by linarith)
 have i1 : Integrable (fun x => x) ρ := by simpa only [rpow_one] using M 1 le_rfl one_le_two
 have i2 : Integrable (fun x => x ^ 2) ρ := by simpa only [rpow_two] using M 2 one_le_two le_rfl
 have pos := mom_ae_pos R
 have ia' : Integrable (fun x => x ^ (α + 1)) ρ := by rwa [add_comm]
 set p : ℝ → ℝ := fun x => Tr ρ α (exp x) / exp x with hp
 set T' : ℝ → ℝ := fun s => ∫ x, x ^ (α + 1) * exp (-(s * x)) ∂ρ with hT'
 have p0 : ∀ x, 0 < p x := fun x => div_pos (ra_tr_pos R (exp_pos x) ia) (exp_pos x)
 have T0 : ∀ x, 0 ≤ T' (exp x) := fun x => integral_nonneg_of_ae (by
  filter_upwards [pos] with y hy using mul_nonneg (rpow_nonneg hy.le _) (exp_pos _).le)
 have Tle : ∀ x, T' (exp x) ≤ p x := by
  intro x
  have s0 := exp_pos x
  simp only [hp, hT']
  rw [le_div_iff₀ s0, ← integral_mul_const]
  refine integral_mono_of_nonneg ?_ (ra_tr_int pos s0.le ia') ?_
  ·filter_upwards [pos] with y hy
   exact mul_nonneg (mul_nonneg (rpow_nonneg hy.le _) (exp_pos _).le) s0.le
  filter_upwards [pos] with y hy
  have h := mul_le_mul_of_nonneg_right (add_one_le_exp (exp x * y))
   (exp_pos (-(exp x * y))).le
  rw [← exp_add, add_neg_cancel, exp_zero] at h
  have h' := mul_le_mul_of_nonneg_right (show exp x * y * exp (-(exp x * y))
   ≤ k0 (exp x * y) by unfold k0; linarith) (rpow_nonneg hy.le α)
  refine le_trans (le_of_eq ?_) h'
  rw [rpow_add_one hy.ne']; ring
 have pM : ∀ x, p x ≤ Mom ρ (1 + α) := by
  intro x
  have s0 := exp_pos x
  simp only [hp, Tr, Mom]
  rw [div_le_iff₀ s0, ← integral_mul_const]
  refine integral_mono_ae (ra_tr_int pos s0.le ia') (ia.mul_const _) ?_
  filter_upwards [pos] with y hy
  refine (mul_le_mul_of_nonneg_right (k0_le_self _) (rpow_nonneg hy.le α)).trans_eq ?_
  rw [add_comm 1 α, rpow_add_one hy.ne']; ring
 have dp : ∀ x, HasDerivAt p (T' (exp x) - p x) x := by
  intro x
  have s0 := exp_pos x
  have d := (dg_deriv pos s0 ia').comp x (hasDerivAt_exp x)
  refine (d.div (hasDerivAt_exp x) s0.ne').congr_deriv ?_
  simp only [hp, hT', Function.comp_apply]
  field_simp
 have v : ∀ x, Um α ρ x = exp ((1 - α) * x) * p x ^ 2 := by
  intro x
  have s0 := exp_pos x
  unfold Um
  rw [J_one R s0 i1, transform_eq R i1 i2 ia ia s0]
  simp only [hp]; ring
 have pdec : ∀ x, p x ≤ exp (-((1 - α) * x)) := by
  intro x
  have s0 := exp_pos x
  have D : ∀ X : ℝ, 0 < X → 1 - X / (exp X - 1) ≤ 1 * X ^ α := by
   intro X X0
   have e : 0 < exp X - 1 := sub_pos.2 (one_lt_exp_iff.2 X0)
   rw [one_mul]
   rcases le_total 1 X with c | c
   ·exact (sub_le_self _ (div_nonneg X0.le e.le)).trans (one_le_rpow c h0.le)
   have c1 := rpow_le_rpow_of_exponent_ge X0 c (show α ≤ 1 by linarith)
   rw [rpow_one] at c1
   refine le_trans ?_ c1
   rw [sub_le_comm, le_div_iff₀ e]
   have h := mul_le_mul_of_nonneg_left (add_one_le_exp (-X)) (exp_pos X).le
   rw [← exp_add, add_neg_cancel, exp_zero] at h
   nlinarith
  have h := B_le R s0 D (transform_eq R i1 i2 ia ia s0) ia i1
  rw [one_mul] at h
  simp only [hp]
  rw [div_le_iff₀ s0]
  refine h.trans_eq ?_
  rw [← exp_mul, ← exp_add]; congr 1; ring
 have M0 : 0 ≤ Mom ρ (1 + α) := (p0 0).le.trans (pM 0)
 have B : Bd (1 - α) (1 - α) (Um α ρ) := by
  refine ⟨cont_Um R (M 2 one_le_two le_rfl), Mom ρ (1 + α) ^ 2 + 1, by positivity, fun x => ?_⟩
  have E := exp_pos ((1 - α) * x)
  rw [v, abs_of_nonneg (mul_nonneg E.le (sq_nonneg _))]
  unfold Ebd
  rw [mul_min_of_nonneg _ _ (by positivity)]
  refine le_min ?_ ?_
  ·rw [mul_comm]
   refine mul_le_mul_of_nonneg_right ?_ E.le
   have := pow_le_pow_left₀ (p0 x).le (pM x) 2
   linarith
  have h := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (p0 x).le (pdec x) 2) E.le
  have e : exp ((1 - α) * x) * exp (-((1 - α) * x)) ^ 2 = exp (-((1 - α) * x)) := by
   rw [sq, ← exp_add, ← exp_add]; congr 1; ring
  rw [e] at h
  exact h.trans (le_mul_of_one_le_left (exp_pos _).le (by nlinarith))
 exact ⟨p, fun x => T' (exp x) - p x, fun x => rfl, p0, pM, dp,
  fun x => ⟨sub_nonpos.2 (Tle x), by linarith [T0 x]⟩, v, B, ia⟩
lemma dg_Kk {l : ℝ} (l0 : 0 < l) (l1 : l < 1) : (∀ w, 0 < w → 0 ≤ Kk l w) ∧ AntitoneOn (Kk l) (Ioi 0) := by
 have G := (Gamma_pos_of_pos (show 0 < 1 - l by linarith)).le
 have nn : ∀ w, 0 < w → ∀ u ∈ Ioi (0:ℝ), 0 ≤ exp (-u) * g0 l (w + u) := fun w hw u hu =>
  mul_nonneg (exp_pos _).le (g0_nonneg l0.le (add_pos hw hu))
 have int : ∀ w, 0 < w → IntegrableOn (fun u => exp (-u) * g0 l (w + u)) (Ioi 0) := by
  intro w hw
  refine ((integrableOn_exp_neg_Ioi 0).mul_const (g0 l w)).mono'
   ((measurable_exp.comp measurable_neg).mul ((g0_meas l).comp
    (measurable_const_add w))).aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
  rw [norm_of_nonneg (nn w hw u hu)]
  exact mul_le_mul_of_nonneg_left (g0_anti l0 hw hu) (exp_pos _).le
 refine ⟨fun w hw => div_nonneg (add_nonneg (g0_nonneg l0.le hw)
  (mul_nonneg l0.le (setIntegral_nonneg measurableSet_Ioi (nn w hw)))) G, fun a (ha : 0 < a) b (hb : 0 < b) hab => ?_⟩
 have mono : ∀ u : ℝ, 0 ≤ u → g0 l (b + u) ≤ g0 l (a + u) := by
  intro u hu
  rcases hab.eq_or_lt with rfl | h
  ·exact le_rfl
  have := g0_anti l0 (add_pos_of_pos_of_nonneg ha hu) (sub_pos.2 h)
  rwa [show a + u + (b - a) = b + u by ring] at this
 refine div_le_div_of_nonneg_right (add_le_add (by simpa using mono 0 le_rfl)
  (mul_le_mul_of_nonneg_left ?_ l0.le)) G
 exact setIntegral_mono_on (int b hb) (int a ha) measurableSet_Ioi fun u hu =>
  mul_le_mul_of_nonneg_left (mono u (le_of_lt hu)) (exp_pos _).le
lemma dg_bracket {α : ℝ} (h0 : 0 < α) (h1 : α < 1 / 2) :
  cpst α - cst α + (1 - α) / 2 * (kst α - cpst α) < 0 := by
 have hK := K0_le h0.le (show α < 1 by linarith)
 have n0 : 0 < 1 - α := by linarith
 have G := Gamma_pos_of_pos n0
 have e : Gamma (2 - α) = (1 - α) * Gamma (1 - α) := by
  rw [show (2:ℝ) - α = (1 - α) + 1 by ring, Gamma_add_one n0.ne']
 have G2 : 0 < Gamma (2 - α) := by rw [e]; exact mul_pos n0 G
 have a : Gamma (2 - α) * cpst α = α := by unfold cpst; field_simp
 have b : Gamma (2 - α) * cst α = (1 + α) * (1 - α) := by
  unfold cst; rw [e]; have := G.ne'; field_simp
 have c : α - (1 + α) * (1 - α) + (1 - α) / 2 * (K1 α - α) < 0 := by
  have d : 0 < 3 - α := by linarith
  have q : α - (1 + α) * (1 - α) + (1 - α) / 2 * (K1 α - α)
    = (2 * α ^ 4 - 3 * α ^ 3 - 2 * α ^ 2 + 13 * α - 6) / (2 * (3 - α)) := by
   unfold K1; field_simp; ring
  rw [q]
  refine div_neg_of_neg_of_pos ?_ (by linarith)
  have a2 : α ^ 2 ≤ α / 2 := by nlinarith
  have a3 : 0 ≤ α ^ 3 := pow_nonneg h0.le 3
  have a4 : α ^ 4 ≤ α ^ 3 / 2 := by
   have := mul_le_mul_of_nonneg_left h1.le a3
   nlinarith
  nlinarith [sq_nonneg α]
 have m := mul_le_mul_of_nonneg_left (sub_le_sub_right hK α) (show 0 ≤ (1 - α) / 2 by linarith)
 refine neg_of_mul_neg_right (a := Gamma (2 - α)) ?_ G2.le
 have x : Gamma (2 - α) * (cpst α - cst α + (1 - α) / 2 * (kst α - cpst α))
   = α - (1 + α) * (1 - α) + (1 - α) / 2 * (Gamma (2 - α) * kst α - α) := by
  linear_combination (1 - (1 - α) / 2) * a - b
 rw [x]; linarith
theorem D_matched {α : ℝ} (h0 : 0 < α) (h1 : α < 1 / 2) {μ ν : Measure ℝ} (P : WP α α μ) (Q : WP α α ν)
  (h : Mom μ (1 + α) = Mom ν (1 + α)) : μ = ν := by
 obtain ⟨p, p', ep, p0, pM, dp, sp, vp, Bp, iaμ⟩ := dg_side h0 h1 P
 obtain ⟨q, q', eq, q0, qM, dq, sq', vq, Bq, iaν⟩ := dg_side h0 h1 Q
 have α1 : α < 1 := by linarith
 set n := 1 - α with hn
 have n0 : 0 < n := by rw [hn]; linarith
 have n1 : n < 1 := by rw [hn]; linarith
 set U : ℝ → ℝ := fun x => Um α μ x - Um α ν x with hU
 have BU : Bd n n U := Bp.sub Bq
 have Ui := BU.int n0 n0
 have U0 : ∫ x, U x = 0 := by
  simp only [hU]
  rw [integral_sub (Bp.int n0 n0) (Bq.int n0 n0), Um_total P h0 α1 iaμ, Um_total Q h0 α1 iaν, h, sub_self]
 set M := Mom μ (1 + α) + Mom ν (1 + α) with hM
 have dU : ∀ (ρ : Measure ℝ) (r r' : ℝ → ℝ), (∀ x, 0 < r x) → (∀ x, HasDerivAt r (r' x) x) →
   (∀ x, r' x ≤ 0 ∧ -r x ≤ r' x) → (∀ x, Um α ρ x = exp (n * x) * r x ^ 2) → ∀ x,
   HasDerivAt (Um α ρ) (n * Um α ρ x + exp (n * x) * (2 * r x * r' x)) x ∧
    |n * Um α ρ x + exp (n * x) * (2 * r x * r' x)| ≤ 3 * |Um α ρ x| := by
  intro ρ r r' r0 dr sr v x
  have E := exp_pos (n * x)
  have u0 : 0 ≤ Um α ρ x := by rw [v]; exact mul_nonneg E.le (sq_nonneg _)
  constructor
  ·have d := (((hasDerivAt_id x).const_mul n).exp).mul ((dr x).pow 2)
   rw [show Um α ρ = fun x => exp (n * x) * r x ^ 2 from funext v]
   refine d.congr_deriv ?_
   simp only [id_eq, Pi.pow_apply]; push_cast; ring
  have a : exp (n * x) * (2 * r x * r' x) ≤ 0 :=
   mul_nonpos_of_nonneg_of_nonpos E.le
    (mul_nonpos_of_nonneg_of_nonpos (by linarith [r0 x]) (sr x).1)
  have b : -(2 * Um α ρ x) ≤ exp (n * x) * (2 * r x * r' x) := by
   have := mul_le_mul_of_nonneg_left (sr x).2 (show 0 ≤ exp (n * x) * (2 * r x) by
    have := r0 x; positivity)
   rw [v]; linear_combination this
  have c := mul_le_mul_of_nonneg_right n1.le u0
  have c' := mul_nonneg n0.le u0
  rw [abs_of_nonneg u0, abs_le]
  constructor <;> linarith
 set U' : ℝ → ℝ := fun x => (n * Um α μ x + exp (n * x) * (2 * p x * p' x))
  - (n * Um α ν x + exp (n * x) * (2 * q x * q' x)) with hU'
 have DU : ∀ x, HasDerivAt U (U' x) x := fun x =>
  (dU μ p p' p0 dp sp vp x).1.sub (dU ν q q' q0 dq sq' vq x).1
 obtain ⟨Cu, Cu0, hCu⟩ := BU.bdd n0.le n0.le
 obtain ⟨C1, C10, hC1⟩ := Bp.bdd n0.le n0.le
 obtain ⟨C2, C20, hC2⟩ := Bq.bdd n0.le n0.le
 have U'b : ∀ x, |U' x| ≤ 3 * |Um α μ x| + 3 * |Um α ν x| := fun x =>
  (abs_sub _ _).trans (add_le_add (dU μ p p' p0 dp sp vp x).2 (dU ν q q' q0 dq sq' vq x).2)
 have Ul : ∀ x y, |U x - U y| ≤ (3 * C1 + 3 * C2) * |x - y| := by
  intro x y
  have := convex_univ.norm_image_sub_le_of_norm_hasDerivWithin_le (f := U) (f' := U')
   (C := 3 * C1 + 3 * C2) (fun z _ => (DU z).hasDerivWithinAt)
   (fun z _ => (U'b z).trans (by linarith [hC1 z, hC2 z])) (mem_univ y) (mem_univ x)
  simpa only [norm_eq_abs] using this
 set e : ℝ → ℝ := fun x => p x - q x with he
 set e' : ℝ → ℝ := fun x => p' x - q' x with he'
 have de : ∀ x, HasDerivAt e (e' x) x := fun x => (dp x).sub (dq x)
 have eb : ∀ x, |e x| ≤ M := fun x => by
  rw [abs_le]; constructor <;> simp only [he, hM] <;> linarith [p0 x, q0 x, pM x, qM x]
 have e'b : ∀ x, |e' x| ≤ M := fun x => by
  rw [abs_le]; constructor <;> simp only [he', hM] <;>
   linarith [(sp x).1, (sp x).2, (sq' x).1, (sq' x).2, pM x, qM x]
 have ec : Continuous e := continuous_iff_continuousAt.2 fun x => (de x).continuousAt
 have e'm : Measurable e' := by
  rw [show e' = deriv e from funext fun x => (de x).deriv.symm]
  exact measurable_deriv e
 obtain ⟨BP, dP, tP⟩ := prim_bd BU n0 n0 U0
 set Pr : ℝ → ℝ := fun x => ∫ y in Iic x, U y with hPr
 obtain ⟨BY, dY⟩ := Kc_bd (ρ := 1) BU n0.le n0.le n1
 set Y := Kc 1 U with hY
 set H : ℝ → ℝ := fun x => ∫ w in Ioi 0, Kk α w * U (x + w) with hH
 have id6 : ∀ x, e x = H x + cpst α * Y x - cst α * Pr x := by
  intro x
  set G : ℝ → ℝ := fun z => Ja μ α (exp z) - Ja ν α (exp z) with hG
  have GU : ∀ z, G z = (∫ y in Ioi 0, (g0 α y + 1) * U (z + y)) / Gamma (1 - α) := by
   intro z
   obtain ⟨gi, _⟩ := g0_int (show -1 < α by linarith) α1
   have i : ∀ ρ : Measure ℝ, Bd n n (Um α ρ) →
     IntegrableOn (fun y => (g0 α y + 1) * Um α ρ (z + y)) (Ioi 0) := by
    intro ρ Gd
    obtain ⟨C, _, hC⟩ := Gd.bdd n0.le n0.le
    have a := gi.mul_bdd (g := fun y => Um α ρ (z + y)) (c := C)
     (Gd.1.comp (continuous_const.add continuous_id)).aestronglyMeasurable
     (Eventually.of_forall fun z => hC _)
    refine (a.add ((Gd.int n0 n0).comp_add_left z).integrableOn).congr (Eventually.of_forall fun y => ?_)
    simp only [Pi.add_apply]; ring
   simp only [hG]
   rw [J_alpha P h0 α1 iaμ z, J_alpha Q h0 α1 iaν z, ← sub_div, ← integral_sub (i μ Bp) (i ν Bq)]
   congr 1
   exact integral_congr_ae (Eventually.of_forall fun y => by simp only [hU]; ring)
  have KJ : ∀ ρ : Measure ℝ, WP α α ρ → Integrable (fun x => x ^ (1 + α)) ρ →
    IntegrableOn (fun u => exp (-(1 * u)) * Ja ρ α (exp (x - u))) (Ioi 0) := by
   intro ρ R i
   have c : Continuous (fun u => Ja ρ α (exp (x - u))) := continuous_iff_continuousAt.2 fun u =>
    (Ja_cont R (by linarith) (exp_pos _) i).comp (f := fun u => exp (x - u))
     (by fun_prop : Continuous fun u => exp (x - u)).continuousAt
   refine (exp_int_Ioi one_pos).mul_bdd (c := Mom ρ (1 + α) / (1 + α)) c.aestronglyMeasurable
    (Eventually.of_forall fun u => ?_)
   rw [norm_of_nonneg (Ja_nonneg _ _ _)]
   exact Ja_le R (by linarith) (exp_pos _).le i
  have l : Kc 1 G x = Kc 1 (fun t => Ja μ α (exp t)) x - Kc 1 (fun t => Ja ν α (exp t)) x := by
   unfold Kc
   rw [← integral_sub (KJ μ P iaμ) (KJ ν Q iaν)]
   congr 1; funext u; simp only [hG]; ring
  have eG : e x = G x + α * Kc 1 G x := by
   simp only [he]
   rw [ep, eq, Tr_J P (by linarith) iaμ x, Tr_J Q (by linarith) iaν x, l]
   simp only [hG]; ring
  have t : ∫ y in Ioi x, U y = -Pr x := by rw [← int_shift U x]; exact tP x
  rw [eG, factor_id (l := α) (by linarith) α1 n0 n0 n1 BU G GU x, t]
  simp only [hH, hY]; ring
 set H' : ℝ → ℝ := fun x => e' x - cpst α * (U x - Y x) + cst α * U x with hH'
 have dH : ∀ x, HasDerivAt H (H' x) x := by
  intro x
  rw [show H = fun x => e x - cpst α * Y x + cst α * Pr x by funext y; rw [id6]; ring]
  refine (((de x).sub ((dY x).const_mul _)).add ((dP x).const_mul _)).congr_deriv ?_
  simp only [hH', one_mul]
 obtain ⟨Cy, Cy0, hCy⟩ := BY.bdd n0.le n0.le
 have H'b : ∀ x, |H' x| ≤ M + |cpst α| * (Cu + Cy) + |cst α| * Cu := by
  intro x
  refine (abs_add_le _ _).trans (add_le_add ((abs_sub _ _).trans (add_le_add (e'b x) ?_)) ?_)
  ·rw [abs_mul]
   exact mul_le_mul_of_nonneg_left ((abs_sub _ _).trans (add_le_add (hCu x) (hCy x))) (abs_nonneg _)
  ·rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hCu x) (abs_nonneg _)
 obtain ⟨Kn, Ka⟩ := dg_Kk h0 α1
 obtain ⟨Ki, Km⟩ := kernel_mass (l := α) (by linarith) α1
 obtain ⟨kd, kv⟩ := dg_kernel Kn Ka Ki BU.1 Ui hCu Ul (fun x => rfl : ∀ x, H x = _) dH H'b
 rw [Km] at kv
 have iUU := BU.intMul BU n0 n0 n0.le n0.le
 have iUY := BU.intMul BY n0 n0 n0.le n0.le
 have iYY := BY.intMul BY n0 n0 n0.le n0.le
 have iUP := BU.intMul BP n0 n0 n0.le n0.le
 simp only [← sq] at iUU iYY
 have mU : ∀ f : ℝ → ℝ, Measurable f → (∀ x, |f x| ≤ M) → Integrable (fun x => U x * f x) := fun f fm fb =>
  Ui.mul_bdd fm.aestronglyMeasurable (Eventually.of_forall fb)
 have iUe := mU e ec.measurable eb
 have iUe' := mU e' e'm e'b
 have iUH : Integrable (fun x => U x * H x) := by
  refine ((iUe.sub (iUY.const_mul (cpst α))).add (iUP.const_mul (cst α))).congr
   (Eventually.of_forall fun x => ?_)
  simp only [Pi.add_apply, Pi.sub_apply, id6]; ring
 have iUH' : Integrable (fun x => U x * H' x) := by
  refine ((iUe'.sub ((iUU.sub iUY).const_mul (cpst α))).add (iUU.const_mul (cst α))).congr
   (Eventually.of_forall fun x => ?_)
  simp only [Pi.add_apply, Pi.sub_apply, hH']; ring
 have UP : ∫ x, U x * Pr x = 0 := by
  have := int_self_deriv BP BU n0 n0 n0.le n0.le dP
  simpa only [mul_comm] using this
 have UY : ∫ x, U x * Y x = ∫ x, Y x ^ 2 := by
  have z := int_self_deriv (h' := fun x => U x - Y x) BY (BU.sub BY) n0 n0 n0.le n0.le
   (fun x => by simpa only [one_mul] using dY x)
  have e : (fun x => Y x * (U x - Y x)) = fun x => U x * Y x - Y x ^ 2 := by funext x; ring
  rw [e, integral_sub iUY iYY] at z
  linarith
 have Y0 : 0 ≤ ∫ x, Y x ^ 2 := integral_nonneg fun x => sq_nonneg _
 have YU : ∫ x, Y x ^ 2 ≤ ∫ x, U x ^ 2 := by
  have m : ∫ x, U x * Y x ≤ ∫ x, (1 / 2) * (U x ^ 2 + Y x ^ 2) :=
   integral_mono iUY ((iUU.add iYY).const_mul _) fun x => by nlinarith [sq_nonneg (U x - Y x)]
  rw [integral_const_mul, integral_add iUU iYY, UY] at m
  linarith
 have Ue : ∫ x, U x * e x = (∫ x, U x * H x) + cpst α * ∫ x, Y x ^ 2 := by
  have f : (fun x => U x * e x) = fun x => U x * H x + cpst α * (U x * Y x) - cst α * (U x * Pr x) := by
   funext x; rw [id6]; ring
  have j : Integrable (fun x => U x * H x + cpst α * (U x * Y x)) := iUH.add (iUY.const_mul _)
  rw [f, integral_sub j (iUP.const_mul _), integral_add iUH (iUY.const_mul _), integral_const_mul,
   integral_const_mul, UP, UY, mul_zero, sub_zero]
 have Ue' : ∫ x, U x * e' x = (∫ x, U x * H' x) + cpst α * ((∫ x, U x ^ 2) - ∫ x, Y x ^ 2)
   - cst α * ∫ x, U x ^ 2 := by
  have f : (fun x => U x * e' x)
    = fun x => U x * H' x + cpst α * (U x ^ 2 - U x * Y x) - cst α * U x ^ 2 := by
   funext x; simp only [hH']; ring
  have a : Integrable (fun x => cpst α * (U x ^ 2 - U x * Y x)) := (iUU.sub iUY).const_mul _
  have j : Integrable (fun x => U x * H' x + cpst α * (U x ^ 2 - U x * Y x)) := iUH'.add a
  rw [f, integral_sub j (iUU.const_mul _), integral_add iUH' a, integral_const_mul, integral_const_mul,
   integral_sub iUU iUY, UY]
 have mono : 0 ≤ (∫ x, U x * e' x) + n / 2 * ∫ x, U x * e x := by
  set F' : ℝ → ℝ := fun x => U' x * e x + U x * e' x with hF'
  have iU' : Integrable U' := by
   refine (((Bp.int n0 n0).abs.const_mul 3).add ((Bq.int n0 n0).abs.const_mul 3)).mono'
    (by rw [show U' = deriv U from funext fun x => (DU x).deriv.symm]
        exact (measurable_deriv U).aestronglyMeasurable)
    (Eventually.of_forall U'b)
  have iF' : Integrable F' :=
   (iU'.mul_bdd ec.aestronglyMeasurable (Eventually.of_forall eb)).add iUe'
  have z : ∫ x, F' x = 0 :=
   integral_eq_zero_of_hasDerivAt_of_integrable (f := fun x => U x * e x)
    (fun x => (DU x).mul (de x)) iF' iUe
  have i : Integrable (fun x => 2 * (U x * e' x) + n * (U x * e x)) :=
   (iUe'.const_mul 2).add (iUe.const_mul n)
  have le := integral_mono iF' i fun x => by
   have E := exp_pos (n * x)
   have eU : U x = exp (n * x) * ((p x + q x) * e x) := by
    simp only [hU, he, vp, vq]; ring
   have eU' : U' x = n * U x + exp (n * x) * (2 * p x * p' x - 2 * q x * q' x) := by
    simp only [hU', hU]; ring
   have key : 2 * (U x * e' x) + n * (U x * e x) - F' x
     = -(exp (n * x) * (p' x + q' x) * e x ^ 2) := by
    simp only [hF']
    rw [eU', eU]; simp only [he, he']; ring
   have : exp (n * x) * (p' x + q' x) * e x ^ 2 ≤ 0 :=
    mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos E.le
     (by linarith [(sp x).1, (sq' x).1])) (sq_nonneg _)
   linarith
  rw [z, integral_add (iUe'.const_mul 2) (iUe.const_mul n), integral_const_mul, integral_const_mul] at le
  linarith
 have zero : ∫ x, U x ^ 2 = 0 := by
  have cp0 : 0 ≤ cpst α := div_nonneg h0.le (Gamma_pos_of_pos (by linarith)).le
  have X0 : 0 ≤ ∫ x, U x ^ 2 := integral_nonneg fun x => sq_nonneg _
  have b := dg_bracket h0 h1
  rw [← hn] at b
  rw [Ue, Ue'] at mono
  have a := mul_le_mul_of_nonneg_left kv (show 0 ≤ n / 2 by linarith)
  have c := mul_nonneg (mul_nonneg cp0 (show 0 ≤ 1 - n / 2 by linarith)) Y0
  have le : 0 ≤ (cpst α - cst α + n / 2 * (kst α - cpst α)) * ∫ x, U x ^ 2 := by
   linear_combination mono + kd + a + c
  exact le_antisymm (nonpos_of_mul_nonneg_right le b) X0
 have Uz : ∀ x, U x = 0 := by
  intro x
  have ae := (integral_eq_zero_iff_of_nonneg (fun x => sq_nonneg _) iUU).1 zero
  have := congrFun ((Continuous.ae_eq_iff_eq volume (BU.1.pow 2) continuous_const).1 ae) x
  exact pow_eq_zero_iff two_ne_zero |>.1 this
 have := P.sfin
 have := Q.sfin
 refine tr_injective P.pos Q.pos iaμ iaν fun s hs => ?_
 have z := Uz (log s)
 simp only [hU, vp, vq] at z
 rw [← mul_sub, mul_eq_zero, sub_eq_zero] at z
 have z' := (pow_left_inj₀ (p0 _).le (q0 _).le two_ne_zero).1 (z.resolve_left (exp_pos _).ne')
 rw [ep, eq, exp_log hs] at z'
 exact (div_left_inj' hs.ne').1 z'
end
end Smol1
end
section
open MeasureTheory Set Filter
open scoped Topology
namespace Smol1
open Real
noncomputable section
lemma Bd.mulW {a κ m C : ℝ} {h W : ℝ → ℝ} (H : Bd a κ h) (ha : 0 ≤ a) (m0 : 0 ≤ m) (mκ : m ≤ κ)
  (Wc : Continuous W) (W0 : ∀ x, 0 ≤ W x) (Wb : ∀ x, W x ≤ C * (1 + exp (m * x))) :
  Bd a (κ - m) (fun x => W x * h x) := by
 obtain ⟨c1, C1, n1, h1⟩ := H.mono ha (sub_nonneg.2 mκ) (sub_le_self κ m0)
 obtain ⟨_, C2, n2, h2⟩ := H.expMul ha m0 mκ
 have C0 : 0 ≤ C := by
  have := (W0 0).trans (Wb 0)
  rw [mul_zero, exp_zero] at this
  linarith
 refine ⟨Wc.mul c1, C * (C1 + C2), mul_nonneg C0 (add_nonneg n1 n2), fun x => ?_⟩
 have u := h2 x
 rw [abs_mul, abs_exp] at u
 rw [abs_mul, abs_of_nonneg (W0 x)]
 refine (mul_le_mul_of_nonneg_right (Wb x) (abs_nonneg _)).trans ?_
 have := mul_le_mul_of_nonneg_left (add_le_add (h1 x) u) C0
 exact le_trans (le_of_eq (by ring)) (this.trans_eq (by ring))
lemma en_young {c δ z L E T : ℝ} (hL : 0 < L) (hE : 0 < E) (h : δ ^ 2 ≤ T * E) :
  -(c * (δ * z)) ≤ L * (E * z ^ 2) + c ^ 2 / (4 * L) * T := by
 refine le_of_mul_le_mul_left ?_ (show 0 < 4 * L * E by positivity)
 have e : 4 * L * E * (L * (E * z ^ 2) + c ^ 2 / (4 * L) * T)
  = (2 * L * E * z) ^ 2 + c ^ 2 * (T * E) := by field_simp; ring
 rw [e]
 nlinarith [mul_le_mul_of_nonneg_left h (sq_nonneg c), sq_nonneg (2 * L * E * z + c * δ)]
lemma en_norm {a b r t : ℝ} {f Z Y : ℝ → ℝ} (BZ : Bd a b Z) (BY : Bd a b Y) (ha : 0 < a)
  (hb : 0 < b) (t0 : t ≠ 0) (dZ : ∀ x, HasDerivAt Z (r * Z x + f x) x)
  (dY : ∀ x, HasDerivAt Y (t * Y x - f x) x) :
  min 1 (r ^ 2 / t ^ 2) * ∫ x, Z x ^ 2 ≤ ∫ x, Y x ^ 2 := by
 have iZ : Integrable (fun x => Z x ^ 2) := by
  simpa only [sq] using BZ.intMul BZ ha hb ha.le hb.le
 have iY : Integrable (fun x => Y x ^ 2) := by
  simpa only [sq] using BY.intMul BY ha hb ha.le hb.le
 have iC := BZ.intMul BY ha hb ha.le hb.le
 set A := ∫ x, Z x ^ 2 with hA
 set B := ∫ x, Y x ^ 2 with hB
 set C := ∫ x, Z x * Y x with hC
 have quad : ∀ c d e : ℝ, ∫ x, (c * Z x ^ 2 + d * (Z x * Y x) + e * Y x ^ 2) = c * A + d * C + e * B := by
  intro c d e
  have i : Integrable (fun x => c * Z x ^ 2 + d * (Z x * Y x)) := (iZ.const_mul c).add (iC.const_mul d)
  rw [integral_add i (iY.const_mul e), integral_add (iZ.const_mul c) (iC.const_mul d),
   integral_const_mul, integral_const_mul, integral_const_mul]
 have z := int_self_deriv (BZ.add BY) ((BZ.cmul r).add (BY.cmul t)) ha hb ha.le hb.le
  (fun x => ((dZ x).add (dY x)).congr_deriv (by ring))
 have e1 : r * A + (r + t) * C + t * B = 0 := by
  rw [← quad, ← z]; congr 1; funext x; ring
 have cs : C ^ 2 ≤ A * B := by
  have h : ∀ s : ℝ, 0 ≤ A * (s * s) + 2 * C * s + B := by
   intro s
   have : 0 ≤ ∫ x, (s ^ 2 * Z x ^ 2 + 2 * s * (Z x * Y x) + 1 * Y x ^ 2) :=
    integral_nonneg fun x => by
     have := sq_nonneg (s * Z x + Y x)
     simp only [Pi.zero_apply]; linear_combination this
   rw [quad] at this
   linear_combination this
  have := discrim_le_zero h
  unfold discrim at this
  linarith
 have key : (r ^ 2 * A - t ^ 2 * B) * (A - B) ≤ 0 := by
  have h := mul_le_mul_of_nonneg_left cs (sq_nonneg (r + t))
  rw [← mul_pow, show (r + t) * C = -(r * A + t * B) by linarith] at h
  linear_combination h
 have A0 : 0 ≤ A := integral_nonneg fun x => sq_nonneg _
 rcases le_or_gt A B with h | h
 ·exact (mul_le_of_le_one_left A0 (min_le_left _ _)).trans h
 ·refine (mul_le_mul_of_nonneg_right (min_le_right _ _) A0).trans ?_
  rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
  have := nonpos_of_mul_nonpos_left key (sub_pos.2 h)
  linarith
lemma en_pairA {a b r t : ℝ} {f Z : ℝ → ℝ} (F : Bd a b f) (BZ : Bd a b Z) (ha : 0 < a) (hb : 0 < b)
  (t0 : 0 < t) (ht : a < t) (dZ : ∀ x, HasDerivAt Z (r * Z x + f x) x) :
  min t (r ^ 2 / t) * ∫ x, Z x ^ 2 ≤ ∫ x, f x * Ac t f x := by
 obtain ⟨BY, dY⟩ := Ac_bd F ha.le hb.le ht
 have n := mul_le_mul_of_nonneg_left (en_norm BZ BY ha hb t0.ne' dZ dY) t0.le
 have z := int_self_deriv BY ((BY.cmul t).sub F) ha hb ha.le hb.le dY
 have i1 := F.intMul BY ha hb ha.le hb.le
 have i2 : Integrable (fun x => t * Ac t f x ^ 2) := by
  simpa only [sq] using (BY.intMul BY ha hb ha.le hb.le).const_mul t
 have e : (fun x => Ac t f x * (t * Ac t f x - f x)) = fun x => t * Ac t f x ^ 2 - f x * Ac t f x := by
  funext x; ring
 rw [e, integral_sub i2 i1, integral_const_mul] at z
 have m : min t (r ^ 2 / t) = t * min 1 (r ^ 2 / t ^ 2) := by
  rw [mul_min_of_nonneg _ _ t0.le, mul_one]
  congr 1; field_simp
 rw [m, mul_assoc]
 linarith
lemma en_pairK {a b r t : ℝ} {f Z : ℝ → ℝ} (F : Bd a b f) (BZ : Bd a b Z) (ha : 0 < a) (hb : 0 < b)
  (t0 : 0 < t) (ht : b < t) (dZ : ∀ x, HasDerivAt Z (r * Z x + f x) x) :
  min t (r ^ 2 / t) * ∫ x, Z x ^ 2 ≤ ∫ x, f x * Kc t f x := by
 obtain ⟨BY, dY⟩ := Kc_bd F ha.le hb.le ht
 have Bn : Bd a b (fun x => -Kc t f x) := by simpa only [neg_one_mul] using BY.cmul (-1)
 have n := mul_le_mul_of_nonneg_left (en_norm (t := -t) BZ Bn ha hb (neg_ne_zero.2 t0.ne') dZ
  (fun x => (dY x).neg.congr_deriv (by ring))) t0.le
 simp only [neg_sq] at n
 have z := int_self_deriv BY (F.sub (BY.cmul t)) ha hb ha.le hb.le dY
 have i1 := F.intMul BY ha hb ha.le hb.le
 have i2 : Integrable (fun x => t * Kc t f x ^ 2) := by
  simpa only [sq] using (BY.intMul BY ha hb ha.le hb.le).const_mul t
 have e : (fun x => Kc t f x * (f x - t * Kc t f x)) = fun x => f x * Kc t f x - t * Kc t f x ^ 2 := by
  funext x; ring
 rw [e, integral_sub i1 i2, integral_const_mul] at z
 have m : min t (r ^ 2 / t) = t * min 1 (r ^ 2 / t ^ 2) := by
  rw [mul_min_of_nonneg _ _ t0.le, mul_one]
  congr 1; field_simp
 rw [m, mul_assoc]
 linarith
lemma en_series {c t : ℕ → ℝ} {g R : ℝ → ℝ} {M : ℝ} (c0 : ∀ j, c j ≤ 0)
  (S : ∀ w, 0 < w → HasSum (fun j => c j * exp (-(t j * w))) (g w)) (gi : IntegrableOn g (Ioi 0))
  (Rm : Continuous R) (Rb : ∀ w, ‖R w‖ ≤ M) (pos : ∀ j, 0 ≤ ∫ w in Ioi 0, exp (-(t j * w)) * R w) :
  ∫ w in Ioi 0, g w * R w ≤ c 0 * ∫ w in Ioi 0, exp (-(t 0 * w)) * R w := by
 have H : HasSum (fun j => ∫ w in Ioi 0, c j * exp (-(t j * w)) * R w) (∫ w in Ioi 0, g w * R w) := by
  refine hasSum_integral_of_dominated_convergence (fun j w => -(c j * exp (-(t j * w))) * M)
   (fun j => ((Continuous.aestronglyMeasurable (by fun_prop)).mul Rm.aestronglyMeasurable))
   (fun j => Eventually.of_forall fun w => ?_) ?_ ?_ ?_
  ·rw [norm_mul, norm_of_nonpos (mul_nonpos_of_nonpos_of_nonneg (c0 j) (exp_pos _).le)]
   exact mul_le_mul_of_nonneg_left (Rb w)
    (neg_nonneg.2 (mul_nonpos_of_nonpos_of_nonneg (c0 j) (exp_pos _).le))
  ·filter_upwards [ae_restrict_mem measurableSet_Ioi] with w hw
    using (S w hw).summable.neg.mul_right M
  ·refine Integrable.congr (gi.neg.mul_const M) ?_
   filter_upwards [ae_restrict_mem measurableSet_Ioi] with w hw
   rw [tsum_mul_right, (S w hw).neg.tsum_eq]; rfl
  ·filter_upwards [ae_restrict_mem measurableSet_Ioi] with w hw
   exact (S w hw).mul_right (R w)
 simp only [mul_assoc, integral_const_mul] at H
 have h := le_hasSum H.neg 0 fun j _ => neg_nonneg.2 (mul_nonpos_of_nonpos_of_nonneg (c0 j) (pos j))
 exact neg_le_neg_iff.1 h
lemma en_corr {f g : ℝ → ℝ} {C : ℝ} (fi : Integrable f) (gc : Continuous g) (gb : ∀ x, |g x| ≤ C) :
  Continuous (fun y => ∫ x, f x * g (x + y)) ∧ ∀ y, ‖∫ x, f x * g (x + y)‖ ≤ (∫ x, ‖f x‖) * C := by
 have h : ∀ x y, ‖f x * g (x + y)‖ ≤ ‖f x‖ * C := fun x y => by
  rw [norm_mul]; exact mul_le_mul_of_nonneg_left (gb _) (norm_nonneg _)
 refine ⟨continuous_of_dominated (bound := fun x => ‖f x‖ * C) (fun y => ?_) (fun y => ?_)
  (fi.norm.mul_const C) (Eventually.of_forall fun x => ?_), fun y => ?_⟩
 ·exact fi.aestronglyMeasurable.mul (gc.comp (continuous_id.add continuous_const)).aestronglyMeasurable
 ·exact Eventually.of_forall fun x => h x y
 ·exact continuous_const.mul (gc.comp (continuous_const.add continuous_id))
 ·rw [← integral_mul_const]
  exact norm_integral_le_of_norm_le (fi.norm.mul_const C) (Eventually.of_forall fun x => h x y)
lemma en_low {α β a ρ : ℝ} {U : ℝ → ℝ} (hb : -1 < β) (h0 : β ≤ 0) (h1 : α < 1) (h3 : 1 / 2 < α - β)
  (D0 : 0 < Dst α β) (a0 : 0 < a) (a1 : a < 1 - (α - β) / 2) (σ0 : α - β < ρ) (BU : Bd a ρ U)
  (U0 : ∫ x, U x = 0) (V F : ℝ → ℝ) (eV : ∀ x, V x = exp ((α - β) * x) * U x)
  (eF : ∀ x, F x = (∫ w in Ioi 0, Kk β w * V (x + w)) + cpst β * Kc 1 V x + cst β * ∫ y in Ioi x, V y) :
  ∫ x, U x * F x ≤ -(Dst α β * ∫ x, (exp ((α - β) / 2 * x) * ∫ y in Iic x, U y) ^ 2) := by
 set r := (α - β) / 2 with hr
 have dr : α - β = 2 * r := by rw [hr]; ring
 have r0 : 0 < r := by rw [hr]; linarith
 have r1 : r < 1 := by rw [hr]; linarith
 have ρ0 : 0 < ρ := by linarith
 obtain ⟨BZ, dZ, _⟩ := prim_bd BU a0 ρ0 U0
 set Z := fun x => ∫ y in Iic x, U y with hZ
 set ν := min (ρ - r) (1 / 4) with hν
 have ν0 : 0 < ν := lt_min (by linarith) (by norm_num)
 have conj : ∀ {g : ℝ → ℝ}, Bd a ρ g → Bd a ν (fun x => exp (r * x) * g x) := fun G =>
  (G.expMul a0.le r0.le (by linarith)).mono a0.le ν0.le (min_le_left _ _)
 set Vr := fun x => exp (r * x) * U x with hVr
 set Zr := fun x => exp (r * x) * Z x with hZr
 have BVr : Bd a ν Vr := conj BU
 have BZr : Bd a ν Zr := conj BZ
 have dZr : ∀ x, HasDerivAt Zr (r * Zr x + Vr x) x := fun x => by
  have := ((hasDerivAt_id x).const_mul r).exp
  simp only [id, mul_one] at this
  exact (this.mul (dZ x)).congr_deriv (by simp only [hZr, hVr]; ring)
 set X := ∫ x, Zr x ^ 2 with hX
 have X0 : 0 ≤ X := integral_nonneg fun x => sq_nonneg _
 have BV : Bd a (ρ - (α - β)) V := by
  rw [show V = _ from funext eV]
  exact BU.expMul a0.le (by linarith) σ0.le
 have σ1 : 0 < ρ - (α - β) := by linarith
 have eVV : ∀ x w, U x * V (x + w) = exp (r * w) * (Vr x * Vr (x + w)) := by
  intro x w
  have e : exp ((α - β) * (x + w))
    = exp (r * w) * (exp (r * x) * exp (r * (x + w))) := by
   rw [dr]; simp only [← exp_add]; congr 1; ring
  simp only [eV, hVr, e]; ring
 have Ui := BU.int a0 ρ0
 obtain ⟨M, _, hM⟩ := BV.bdd a0.le σ1.le
 have Vi := BV.int a0 σ1
 set T := fun x => ∫ y in Ioi x, V y with hT
 have dT : ∀ x, HasDerivAt T (-V x) x := by
  intro x
  have e : T = fun z => (∫ y, V y) - ∫ y in Iic z, V y := by
   funext z
   have h := intervalIntegral.integral_Iic_add_Ioi (b := z) Vi.integrableOn Vi.integrableOn
   simp only [hT]; linarith
  rw [e]
  exact (Iic_deriv BV.1 (fun _ => Vi.integrableOn) x).const_sub _
 have Tc : Continuous T := continuous_iff_continuousAt.2 fun x => (dT x).continuousAt
 have Tb : ∀ x, ‖T x‖ ≤ ∫ y, ‖V y‖ := fun x => (norm_integral_le_integral_norm _).trans
  (setIntegral_le_integral Vi.norm (Eventually.of_forall fun _ => norm_nonneg _))
 have iUT : Integrable (fun x => U x * T x) :=
  Ui.mul_bdd Tc.aestronglyMeasurable (Eventually.of_forall Tb)
 have iZV : Integrable (fun x => Z x * V x) := BZ.intMul BV a0 ρ0 a0.le σ1.le
 have iZT : Integrable (fun x => Z x * T x) :=
  (BZ.int a0 ρ0).mul_bdd Tc.aestronglyMeasurable (Eventually.of_forall Tb)
 have c : ∫ x, U x * T x = -(r * X) := by
  have h := integral_eq_zero_of_hasDerivAt_of_integrable (f := fun x => Z x * T x)
   (fun x => (dZ x).mul (dT x)) ((iUT.sub iZV).congr (Eventually.of_forall fun x => by
    simp only [Pi.sub_apply]; ring)) iZT
  have h' : (∫ x, U x * T x) = ∫ x, Z x * V x := by
   have e : (fun x => U x * T x + Z x * -V x) = fun x => U x * T x - Z x * V x := by funext x; ring
   rw [e, integral_sub iUT iZV] at h
   linarith
  have z := int_self_deriv BZr ((BZr.cmul r).add BVr) a0 ν0 a0.le ν0.le dZr
  have e : (fun x => Zr x * (r * Zr x + Vr x)) = fun x => r * Zr x ^ 2 + Z x * V x := by
   funext x
   have : exp ((α - β) * x) = exp (r * x) * exp (r * x) := by
    rw [dr, ← exp_add]; congr 1; ring
   simp only [hZr, hVr, eV, this]; ring
  have i : Integrable (fun x => r * Zr x ^ 2) := by
   simpa only [sq] using (BZr.intMul BZr a0 ν0 a0.le ν0.le).const_mul r
  rw [e, integral_add i iZV, integral_const_mul] at z
  rw [h']; linarith
 have past : ∫ x, U x * Kc 1 V x = ∫ x, Vr x * Kc (1 + r) Vr x := by
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  simp only [Kc]
  rw [← integral_const_mul, ← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun u => ?_)
  have e : exp (-(1 * u)) * exp ((α - β) * (x - u))
    = exp (r * x) * (exp (-((1 + r) * u)) * exp (r * (x - u))) := by
   rw [dr]; simp only [← exp_add]; congr 1; ring
  simp only [eV, hVr]
  linear_combination (U x * U (x - u)) * e
 have iUK : Integrable (fun x => U x * Kc 1 V x) := by
  have B1 := (Kc_bd (BV.mono a0.le (le_min σ1.le (by norm_num : (0:ℝ) ≤ 1 / 2)) (min_le_left _ _)) a0.le
   (le_min σ1.le (by norm_num)) (lt_of_le_of_lt (min_le_right _ _) (by norm_num : (1 / 2 : ℝ) < 1))).1
  exact BU.intMul B1 a0 ρ0 a0.le (le_min σ1.le (by norm_num))
 have p := en_pairK (t := 1 + r) BVr BZr a0 ν0 (by linarith)
  (lt_of_le_of_lt (min_le_right _ _) (by linarith)) dZr
 rw [← past, min_eq_right (by rw [div_le_iff₀ (by linarith)]; nlinarith)] at p
 set g := fun w => Gamma (2 - β) * Kk β w * exp (r * w) with hg
 have S : ∀ w, 0 < w → HasSum (fun j : ℕ => hc β (j + 1) * exp (-(((j:ℝ) + 1 - r) * w))) (g w) := by
  intro w hw
  refine ((kernel_series hb (by linarith) hw).mul_right (exp (r * w))).congr_fun fun j => ?_
  rw [mul_assoc, ← exp_add]; congr 2; ring
 have Ki := (kernel_mass hb (show β < 1 by linarith)).1
 have gi : IntegrableOn g (Ioi 0) := by
  set k := fun w => Gamma (2 - β) * Kk β w with hk
  have ki : IntegrableOn k (Ioi 0) := Ki.const_mul _
  have km : ∀ w, 1 ≤ w → ‖k w‖ ≤ ‖k 1‖ * exp (1 - w) := by
   intro w hw
   have H := (kernel_series hb (show β < 1 by linarith) (lt_of_lt_of_le one_pos hw)).neg
   have H1 := (kernel_series hb (show β < 1 by linarith) one_pos).neg.mul_right (exp (1 - w))
   have le : -k w ≤ -k 1 * exp (1 - w) := by
    refine hasSum_le (fun j => ?_) H H1
    rw [neg_mul, mul_assoc, ← exp_add]
    refine neg_le_neg (mul_le_mul_of_nonpos_left (exp_le_exp.2 ?_) (hc_nonpos hb h0 j))
    have : (0:ℝ) ≤ j := Nat.cast_nonneg j
    nlinarith [mul_nonneg this (sub_nonneg.2 hw)]
   have n : ∀ w, 0 < w → k w ≤ 0 := fun w hw =>
    (kernel_series hb (show β < 1 by linarith) hw).nonpos fun j =>
     mul_nonpos_of_nonpos_of_nonneg (hc_nonpos hb h0 j) (exp_pos _).le
   rw [norm_of_nonpos (n w (lt_of_lt_of_le one_pos hw)), norm_of_nonpos (n 1 one_pos)]
   exact le
  refine ((ki.norm.const_mul (exp r)).add
   ((exp_int_Ioi (sub_pos.2 r1)).const_mul (‖k 1‖ * exp 1))).mono'
   (ki.aestronglyMeasurable.mul (Continuous.aestronglyMeasurable (by fun_prop))) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with w hw
  have e : g w = k w * exp (r * w) := rfl
  rw [e, norm_mul, norm_of_nonneg (exp_pos _).le]
  simp only [Pi.add_apply]
  rcases le_total w 1 with c | c
  ·refine le_add_of_le_of_nonneg ?_ (mul_nonneg (mul_nonneg (norm_nonneg _) (exp_pos _).le)
    (exp_pos _).le)
   rw [mul_comm (exp r)]
   exact mul_le_mul_of_nonneg_left (exp_le_exp.2 (mul_le_of_le_one_right r0.le c)) (norm_nonneg _)
  ·refine le_add_of_nonneg_of_le (mul_nonneg (exp_pos _).le (norm_nonneg _)) ?_
   refine (mul_le_mul_of_nonneg_right (km w c) (exp_pos _).le).trans_eq ?_
   rw [mul_assoc, mul_assoc, ← exp_add, ← exp_add]; congr 2; ring
 obtain ⟨C, _, hC⟩ := BVr.bdd a0.le ν0.le
 have Vri := BVr.int a0 ν0
 obtain ⟨Rm, Rb⟩ := en_corr Vri BVr.1 hC
 set R := fun w => ∫ x, Vr x * Vr (x + w) with hR
 have sw : ∀ k : ℝ → ℝ, IntegrableOn k (Ioi 0) →
   Integrable (fun x => Vr x * ∫ w in Ioi 0, k w * Vr (x + w)) ∧
    ∫ x, Vr x * (∫ w in Ioi 0, k w * Vr (x + w)) = ∫ w in Ioi 0, k w * R w := fun k ki => by
  obtain ⟨i, _, e⟩ := pair_swap Vri BVr.1 BVr.1 hC ki
  exact ⟨i, e⟩
 have tpos : ∀ j : ℕ, (0:ℝ) < (j:ℝ) + 1 - r := fun j => by
  have : (0:ℝ) ≤ j := Nat.cast_nonneg j
  linarith
 have val : ∀ j : ℕ, ∫ w in Ioi 0, exp (-(((j:ℝ) + 1 - r) * w)) * R w
  = ∫ x, Vr x * Ac ((j:ℝ) + 1 - r) Vr x := fun j => (sw _ (exp_int_Ioi (tpos j))).2.symm
 have low : ∀ j : ℕ, min ((j:ℝ) + 1 - r) (r ^ 2 / ((j:ℝ) + 1 - r)) * X
   ≤ ∫ w in Ioi 0, exp (-(((j:ℝ) + 1 - r) * w)) * R w := by
  intro j
  rw [val]
  refine en_pairA BVr BZr a0 ν0 (tpos j) (lt_of_lt_of_le a1 ?_) dZr
  have : (0:ℝ) ≤ j := Nat.cast_nonneg j
  linarith
 have fut := en_series (c := fun j => hc β (j + 1)) (t := fun j : ℕ => (j:ℝ) + 1 - r)
  (hc_nonpos hb h0) S gi Rm Rb (fun j => le_trans (mul_nonneg (le_min (tpos j).le
   (div_nonneg (sq_nonneg _) (tpos j).le)) X0) (low j))
 have h1' : hc β 1 = (1 - β) * (1 + β / 2) * β := by
  unfold hc
  norm_num [Finset.prod_range_succ]
 have fut' : ∫ w in Ioi 0, g w * R w ≤ (1 - β) * (1 + β / 2) * β * (min (1 - r) (r ^ 2 / (1 - r)) * X) := by
  have l := low 0
  simp only [Nat.cast_zero, zero_add] at l fut
  rw [h1'] at fut
  exact fut.trans (mul_le_mul_of_nonpos_left l (mul_nonpos_of_nonneg_of_nonpos
   (mul_nonneg (by linarith) (by linarith)) h0))
 have ki : IntegrableOn (fun w => Gamma (2 - β) * Kk β w * exp (r * w)) (Ioi 0) := gi
 obtain ⟨iA, eA⟩ := sw g ki
 have eU : ∀ x, U x * (Gamma (2 - β) * ∫ w in Ioi 0, Kk β w * V (x + w))
   = Vr x * ∫ w in Ioi 0, g w * Vr (x + w) := by
  intro x
  rw [← integral_const_mul, ← integral_const_mul, ← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun w => ?_)
  simp only [hg]
  linear_combination (Gamma (2 - β) * Kk β w) * eVV x w
 have G1 : Gamma (1 - β) ≤ 1 := by
  have h := convexOn_Gamma.2 (mem_Ioi.2 one_pos) (mem_Ioi.2 two_pos)
   (show (0:ℝ) ≤ 1 + β by linarith) (show (0:ℝ) ≤ -β by linarith) (by ring)
  simp only [smul_eq_mul, Gamma_one, Gamma_two, mul_one] at h
  rw [show 1 + β + -β * 2 = 1 - β by ring] at h
  linarith
 have n0 : 0 < 1 - β := by linarith
 have G0 : 0 < Gamma (1 - β) := Gamma_pos_of_pos n0
 have G2 : Gamma (2 - β) = (1 - β) * Gamma (1 - β) := by
  rw [show (2:ℝ) - β = (1 - β) + 1 by ring, Gamma_add_one n0.ne']
 have G2p : 0 < Gamma (2 - β) := by rw [G2]; exact mul_pos n0 G0
 have eq : ∀ x, Gamma (2 - β) * (U x * F x)
   = Vr x * (∫ w in Ioi 0, g w * Vr (x + w)) + β * (U x * Kc 1 V x) + (1 - β ^ 2) * (U x * T x) := by
  intro x
  have c1 : Gamma (2 - β) * cpst β = β := by unfold cpst; field_simp
  have c2 : Gamma (2 - β) * cst β = 1 - β ^ 2 := by
   unfold cst; rw [G2]; field_simp; ring
  rw [← eU, eF, hT]
  linear_combination (U x * Kc 1 V x) * c1 + (U x * ∫ y in Ioi x, V y) * c2
 have total : Gamma (2 - β) * ∫ x, U x * F x
   = (∫ w in Ioi 0, g w * R w) + β * (∫ x, U x * Kc 1 V x) + (1 - β ^ 2) * ∫ x, U x * T x := by
  have j := iA.add (iUK.const_mul β)
  rw [← integral_const_mul, integral_congr_ae (Eventually.of_forall eq),
   integral_add (f := fun x => Vr x * (∫ w in Ioi 0, g w * Vr (x + w)) + β * (U x * Kc 1 V x)) j
    (iUT.const_mul _), integral_add iA (iUK.const_mul β), integral_const_mul, integral_const_mul, eA]
 have bound : Gamma (2 - β) * ∫ x, U x * F x ≤ -((1 - β) * (Dst α β * X)) := by
  rw [total, c]
  have p' := mul_le_mul_of_nonpos_left p h0
  have e : (1 - β) * Dst α β = (1 - β ^ 2) * r + -β * (r ^ 2 / (1 + r))
    + -((1 - β) * (1 + β / 2) * β) * min (1 - r) (r ^ 2 / (1 - r)) := by
   unfold Dst
   rw [← hr]
   have : (1:ℝ) + r ≠ 0 := by positivity
   field_simp
   ring
  rw [← mul_assoc (1 - β), e]
  linear_combination fut' + p'
 have DX : 0 ≤ Dst α β * X := mul_nonneg D0.le X0
 have le : Gamma (2 - β) ≤ 1 - β := by rw [G2]; exact mul_le_of_le_one_right n0.le G1
 refine le_of_mul_le_mul_left ?_ G2p
 refine bound.trans ?_
 have := mul_le_mul_of_nonneg_right le DX
 linear_combination this
lemma en_weight {a κ m C t k : ℝ} {U Y W l : ℝ → ℝ} (BU : Bd a κ U) (BY : Bd a κ Y) (a0 : 0 < a)
  (m0 : 0 ≤ m) (mκ : m < κ) (Wp : ∀ x, 0 < W x) (dW : ∀ x, HasDerivAt W (W x * l x) x)
  (lm : Measurable l) (l0 : ∀ x, 0 ≤ l x) (l1 : ∀ x, l x ≤ 1 / 2)
  (Wb : ∀ x, W x ≤ C * (1 + exp (m * x))) (k1 : k = 1 ∨ k = -1) (t1 : 1 ≤ t)
  (dY : ∀ x, HasDerivAt Y (k * (U x - t * Y x)) x) :
  IntegrableOn (fun x => W x * U x ^ 2 / (t - k * l x / 2)) univ ∧
   0 ≤ ∫ x, W x * U x * Y x ∧ ∫ x, W x * U x * Y x ≤ ∫ x, W x * U x ^ 2 / (t - k * l x / 2) := by
 have κ0 : 0 < κ := m0.trans_lt mκ
 have Wc : Continuous W := continuous_iff_continuousAt.2 fun x => (dW x).continuousAt
 have mm : ∀ x, 3 / 4 ≤ t - k * l x / 2 := fun x => by
  have := l0 x
  have := l1 x
  rcases k1 with rfl | rfl <;> linarith
 have BWU := BU.mulW a0.le m0 mκ.le Wc (fun x => (Wp x).le) Wb
 have BWY := BY.mulW a0.le m0 mκ.le Wc (fun x => (Wp x).le) Wb
 have σ0 : 0 < κ - m := sub_pos.2 mκ
 have iUU : Integrable (fun x => W x * U x ^ 2) :=
  (BWU.intMul BU a0 σ0 a0.le κ0.le).congr (Eventually.of_forall fun x => by ring)
 have iYY : Integrable (fun x => W x * Y x ^ 2) :=
  (BWY.intMul BY a0 σ0 a0.le κ0.le).congr (Eventually.of_forall fun x => by ring)
 have iUY : Integrable (fun x => W x * U x * Y x) := BWU.intMul BY a0 σ0 a0.le κ0.le
 have mmeas : Measurable fun x => t - k * l x / 2 := measurable_const.sub ((lm.const_mul k).div_const 2)
 have iq : Integrable (fun x => W x * U x ^ 2 / (t - k * l x / 2)) := by
  refine (iUU.const_mul (4 / 3)).mono' (iUU.aestronglyMeasurable.aemeasurable.div
   mmeas.aemeasurable).aestronglyMeasurable (Eventually.of_forall fun x => ?_)
  have u : 0 ≤ W x * U x ^ 2 := mul_nonneg (Wp x).le (sq_nonneg _)
  rw [norm_of_nonneg (div_nonneg u (by linarith [mm x])), div_le_iff₀ (by linarith [mm x])]
  nlinarith [mul_le_mul_of_nonneg_left (mm x) u]
 have iY' : Integrable (fun x => W x * Y x * (k * (U x - t * Y x))) :=
  BWY.intMul ((BU.sub (BY.cmul t)).cmul k) a0 σ0 a0.le κ0.le
 have ilY : Integrable (fun x => W x * l x * Y x ^ 2) := by
  refine (iYY.const_mul (1 / 2)).mono' ((Wc.measurable.mul lm).mul
   (BY.1.measurable.pow_const 2)).aestronglyMeasurable (Eventually.of_forall fun x => ?_)
  have u : 0 ≤ W x * Y x ^ 2 := mul_nonneg (Wp x).le (sq_nonneg _)
  have e : W x * l x * Y x ^ 2 = l x * (W x * Y x ^ 2) := by ring
  rw [e, norm_of_nonneg (mul_nonneg (l0 x) u)]
  exact mul_le_mul_of_nonneg_right (l1 x) u
 have D : ∀ x, HasDerivAt (fun x => W x * Y x ^ 2)
   (W x * l x * Y x ^ 2 + 2 * (W x * Y x * (k * (U x - t * Y x)))) x := fun x =>
  ((dW x).mul ((dY x).pow 2)).congr_deriv (by simp only [Pi.pow_apply]; push_cast; ring)
 have z := integral_eq_zero_of_hasDerivAt_of_integrable D (ilY.add (iY'.const_mul 2)) iYY
 rw [integral_add ilY (iY'.const_mul 2), integral_const_mul] at z
 have imY : Integrable (fun x => W x * Y x ^ 2 * (t - k * l x / 2)) :=
  ((iYY.const_mul t).sub (ilY.const_mul (k / 2))).congr (Eventually.of_forall fun x => by
   simp only [Pi.sub_apply]; ring)
 have kk : k * k = 1 := by rcases k1 with rfl | rfl <;> norm_num
 have e : ∫ x, W x * U x * Y x = ∫ x, W x * Y x ^ 2 * (t - k * l x / 2) := by
  have h : ∫ x, W x * U x * Y x
    = ∫ x, (W x * Y x ^ 2 * (t - k * l x / 2)) + (k / 2) * (W x * l x * Y x ^ 2
     + 2 * (W x * Y x * (k * (U x - t * Y x)))) := by
   refine integral_congr_ae (Eventually.of_forall fun x => ?_)
   linear_combination (-(W x * Y x * (U x - t * Y x))) * kk
  have j : Integrable (fun x => W x * l x * Y x ^ 2 + 2 * (W x * Y x * (k * (U x - t * Y x)))) :=
   ilY.add (iY'.const_mul 2)
  rw [h, integral_add imY (j.const_mul _), integral_const_mul, integral_add ilY (iY'.const_mul 2),
   integral_const_mul, z, mul_zero, add_zero]
 have nn : 0 ≤ ∫ x, W x * U x * Y x := by
  rw [e]
  exact integral_nonneg fun x => mul_nonneg (mul_nonneg (Wp x).le (sq_nonneg _)) (by
   simp only; linarith [mm x])
 refine ⟨iq.integrableOn, nn, ?_⟩
 have h : ∫ x, W x * U x * Y x
   ≤ ∫ x, (W x * U x ^ 2 / (t - k * l x / 2) + W x * Y x ^ 2 * (t - k * l x / 2)) / 2 := by
  refine integral_mono iUY ((iq.add imY).div_const 2) fun x => ?_
  have m0' : 0 < t - k * l x / 2 := by linarith [mm x]
  simp only
  generalize t - k * l x / 2 = M at m0' ⊢
  have d : W x * U x ^ 2 / M + W x * Y x ^ 2 * M - 2 * (W x * U x * Y x)
    = W x * (U x - M * Y x) ^ 2 / M := by
   field_simp; ring
  have := div_nonneg (mul_nonneg (Wp x).le (sq_nonneg (U x - M * Y x))) m0'.le
  linarith
 rw [integral_div, integral_add iq imY, ← e] at h
 linarith
set_option maxHeartbeats 400000 in
theorem en_core {α β a κ ρ m C w0 : ℝ} {U V W l S E F ψ : ℝ → ℝ}
  (hb : -1 < β) (h0 : β ≤ 0) (h1 : α < 1) (h3 : 1 / 2 < α - β) (D0 : 0 < Dst α β)
  (a0 : 0 < a) (a1 : a < 1 - (α - β) / 2) (σ0 : α - β < ρ)
  (m0 : 0 ≤ m) (mκ : m < κ) (κ1 : κ < 1) (κρ : κ ≤ ρ) (BU : Bd a ρ U) (U0 : ∫ x, U x = 0)
  (Wp : ∀ x, 0 < W x) (dW : ∀ x, HasDerivAt W (W x * l x) x) (l0 : ∀ x, 0 ≤ l x) (l1 : ∀ x, l x ≤ 1 / 2)
  (Wb : ∀ x, W x ≤ C * (1 + exp (m * x))) (S0 : ∀ x, 0 < S x)
  (eV : ∀ x, V x = exp ((α - β) * x) * U x)
  (eE : ∀ x, E x = (∫ w in Ioi 0, Kk α w * U (x + w)) + cpst α * Kc 1 U x + cst α * ∫ y in Ioi x, U y)
  (eF : ∀ x, F x = (∫ w in Ioi 0, Kk β w * V (x + w)) + cpst β * Kc 1 V x + cst β * ∫ y in Ioi x, V y)
  (pt : ∀ x, S x * (W x * E x + F x) = W x * U x)
  (Wr : ∀ x, (W x - w0) ^ 2 ≤ ψ x * (W x * exp ((α - β) * x)))
  (cases : (0 ≤ α ∧ Gamma (2 - α) * kst α ≤ K1 α ∧ 0 ≤ Fa α ∧ ∃ R, (∀ x, ψ x = R) ∧ ∀ x,
    K1 α + (1 - α ^ 2) ^ 2 * R / (4 * Gamma (2 - α) * Dst α β) + Fa α * (l x / (2 - l x))
     < Gamma (2 - α) / S x) ∨
   (α < 0 ∧ ∃ θ, (∀ x, ψ x = θ / S x) ∧ θ * (1 - α ^ 2) ^ 2 < 4 * Gamma (2 - α) * Dst α β)) :
  ∀ x, U x = 0 := by
 have κ0 : 0 < κ := m0.trans_lt mκ
 have ρ0 : 0 < ρ := κ0.trans_le κρ
 have aκ : a < 1 := by linarith
 set d := α - β with hd
 set r := d / 2 with hr
 have r0 : 0 < r := by rw [hr]; linarith
 set G := Gamma (2 - α) with hG
 set D := Dst α β with hD
 have n0 : 0 < 1 - α := by linarith
 have G0 : 0 < G := Gamma_pos_of_pos (by linarith)
 have BUκ : Bd a κ U := BU.mono a0.le κ0.le κρ
 have Wc : Continuous W := continuous_iff_continuousAt.2 fun x => (dW x).continuousAt
 have lm : Measurable l := by
  have e : l = fun x => deriv W x / W x := by
   funext x; rw [(dW x).deriv, mul_div_cancel_left₀ _ (Wp x).ne']
  rw [e]; exact (measurable_deriv W).div Wc.measurable
 have Wm : Monotone W := monotone_of_hasDerivAt_nonneg dW fun x => mul_nonneg (Wp x).le (l0 x)
 have low := en_low hb h0 h1 h3 D0 a0 a1 σ0 BU U0 V F eV eF
 obtain ⟨BZ, dZ, _⟩ := prim_bd BU a0 ρ0 U0
 set Z := fun x => ∫ y in Iic x, U y with hZ
 have Ui := BU.int a0 ρ0
 have eT : ∀ x, ∫ y in Ioi x, U y = -Z x := by
  intro x
  have h := intervalIntegral.integral_Iic_add_Ioi (b := x) Ui.integrableOn Ui.integrableOn
  rw [U0] at h
  simp only [hZ]; linarith
 set H := fun x => W x * U x with hH
 have BH : Bd a (κ - m) H := BUκ.mulW a0.le m0 mκ.le Wc (fun x => (Wp x).le) Wb
 have σ1 : 0 < κ - m := sub_pos.2 mκ
 set X := ∫ x, (exp (r * x) * Z x) ^ 2 with hX
 have iX : Integrable (fun x => (exp (r * x) * Z x) ^ 2) := by
  have B := BZ.expMul a0.le r0.le (show r ≤ ρ by linarith)
  simpa only [sq] using B.intMul B a0 (by linarith) a0.le (by linarith)
 obtain ⟨M, _, hM⟩ := BUκ.bdd a0.le κ0.le
 have Ki := (kernel_mass (l := α) (by linarith) h1).1
 have Km := (kernel_mass (l := α) (by linarith) h1).2
 obtain ⟨BY, dY⟩ := Kc_bd BUκ a0.le κ0.le κ1
 obtain ⟨iA, _, sw⟩ := pair_swap (f := H) (BH.int a0 σ1) BH.1 BU.1 hM Ki
 set A := fun x => ∫ w in Ioi 0, Kk α w * U (x + w) with hA
 have iK : Integrable (fun x => H x * Kc 1 U x) := BH.intMul BY a0 σ1 a0.le κ0.le
 have iHZ : Integrable (fun x => H x * Z x) := BH.intMul BZ a0 σ1 a0.le ρ0.le
 have iUZ : Integrable (fun x => U x * Z x) := BU.intMul BZ a0 ρ0 a0.le ρ0.le
 have UZ0 : ∫ x, U x * Z x = 0 := by
  have z := int_self_deriv BZ BU a0 ρ0 a0.le ρ0.le dZ
  rw [← z]; congr 1; funext x; ring
 have iHE : Integrable (fun x => H x * E x) := by
  refine ((iA.add (iK.const_mul (cpst α))).sub (iHZ.const_mul (cst α))).congr
   (Eventually.of_forall fun x => ?_)
  simp only [Pi.add_apply, Pi.sub_apply, eE, eT]; ring
 have eHE : G * ∫ x, H x * E x
   = G * (∫ x, H x * A x) + α * (∫ x, H x * Kc 1 U x) - (1 - α ^ 2) * ∫ x, H x * Z x := by
  have c1 : G * cpst α = α := by unfold cpst; rw [← hG]; field_simp
  have c2 : G * cst α = 1 - α ^ 2 := by
   unfold cst
   rw [hG, show (2:ℝ) - α = (1 - α) + 1 by ring, Gamma_add_one n0.ne']
   have := (Gamma_pos_of_pos n0).ne'
   field_simp; ring
  have e : (fun x => H x * E x)
    = fun x => H x * A x + cpst α * (H x * Kc 1 U x) - cst α * (H x * Z x) := by
   funext x; simp only [eE, eT, hA]; ring
  have j := iA.add (iK.const_mul (cpst α))
  rw [e, integral_sub (f := fun x => H x * A x + cpst α * (H x * Kc 1 U x)) j (iHZ.const_mul _),
   integral_add iA (iK.const_mul _), integral_const_mul, integral_const_mul]
  linear_combination (∫ x, H x * Kc 1 U x) * c1 - (∫ x, H x * Z x) * c2
 obtain ⟨MV, _, hMV⟩ := (BU.expMul a0.le (by linarith : (0:ℝ) ≤ d) σ0.le).bdd a0.le (by linarith)
 have eq12 : ∀ x, W x * U x ^ 2 / S x = H x * E x + U x * F x := by
  intro x
  rw [div_eq_iff (S0 x).ne']
  linear_combination (-U x) * pt x
 have iUF : Integrable (fun x => U x * F x) := by
  have BV : Bd a (ρ - d) V := by
   rw [show V = _ from funext eV]
   exact BU.expMul a0.le (by linarith) σ0.le
  have τ0 : 0 < min (ρ - d) (1 / 2) := lt_min (by linarith) (by norm_num)
  have BV' := BV.mono a0.le τ0.le (min_le_left _ _)
  have τ1 : min (ρ - d) (1 / 2) < 1 := lt_of_le_of_lt (min_le_right _ _) (by norm_num)
  have BK := (Kc_bd BV' a0.le τ0.le τ1).1
  have Ki' := (kernel_mass (l := β) hb (by linarith)).1
  obtain ⟨MV', _, hV'⟩ := BV'.bdd a0.le τ0.le
  obtain ⟨j1, _, _⟩ := pair_swap (f := U) Ui BU.1 BV'.1 hV' Ki'
  have j2 := BU.intMul BK a0 ρ0 a0.le τ0.le
  have Vi := BV'.int a0 τ0
  have Tc : Continuous fun x => ∫ y in Ioi x, V y := by
   have e : (fun x => ∫ y in Ioi x, V y) = fun z => (∫ y, V y) - ∫ y in Iic z, V y := by
    funext z
    have h := intervalIntegral.integral_Iic_add_Ioi (b := z) Vi.integrableOn Vi.integrableOn
    linarith
   rw [e]
   exact continuous_const.sub (continuous_iff_continuousAt.2 fun x =>
    (Iic_deriv BV.1 (fun _ => Vi.integrableOn) x).continuousAt)
  have j3 : Integrable (fun x => U x * ∫ y in Ioi x, V y) :=
   Ui.mul_bdd (c := ∫ y, ‖V y‖) Tc.aestronglyMeasurable (Eventually.of_forall fun x =>
    (norm_integral_le_integral_norm _).trans
     (setIntegral_le_integral Vi.norm (Eventually.of_forall fun _ => norm_nonneg _)))
  refine ((j1.add (j2.const_mul (cpst β))).add (j3.const_mul (cst β))).congr
   (Eventually.of_forall fun x => ?_)
  simp only [Pi.add_apply, eF]; ring
 have iS : Integrable (fun x => W x * U x ^ 2 / S x) :=
  (iHE.add iUF).congr (Eventually.of_forall fun x => (eq12 x).symm)
 have iWU : Integrable (fun x => W x * U x ^ 2) :=
  (BH.intMul BUκ a0 σ1 a0.le κ0.le).congr (Eventually.of_forall fun x => by simp only [hH]; ring)
 have iψ : Integrable (fun x => ψ x * (W x * U x ^ 2)) := by
  rcases cases with ⟨_, _, _, R, eψ, _⟩ | ⟨_, θ, eψ, _⟩
  ·simp only [eψ]; exact iWU.const_mul R
  ·exact (iS.const_mul θ).congr (Eventually.of_forall fun x => by simp only [eψ]; ring)
 set c := 1 - α ^ 2 with hc'
 have cross : -(c * ∫ x, H x * Z x) ≤ G * D * X + c ^ 2 / (4 * (G * D)) * ∫ x, ψ x * (W x * U x ^ 2) := by
  have e : ∫ x, H x * Z x = ∫ x, (W x - w0) * U x * Z x := by
   have h : (fun x => (W x - w0) * U x * Z x) = fun x => H x * Z x - w0 * (U x * Z x) := by
    funext x; simp only [hH]; ring
   rw [h, integral_sub iHZ (iUZ.const_mul _), integral_const_mul, UZ0, mul_zero, sub_zero]
  have i : Integrable (fun x => (W x - w0) * U x * Z x) :=
   (iHZ.sub (iUZ.const_mul w0)).congr (Eventually.of_forall fun x => by
    simp only [Pi.sub_apply, hH]; ring)
  have i1 := iX.const_mul (G * D)
  have i2 := iψ.const_mul (c ^ 2 / (4 * (G * D)))
  have j : Integrable (fun x => G * D * (exp (r * x) * Z x) ^ 2
   + c ^ 2 / (4 * (G * D)) * (ψ x * (W x * U x ^ 2))) := i1.add i2
  rw [e, ← integral_const_mul, ← integral_neg, hX, ← integral_const_mul, ← integral_const_mul,
   ← integral_add i1 i2]
  refine integral_mono (i.const_mul c).neg j fun x => ?_
  have ex : (exp (r * x) * Z x) ^ 2 = exp (d * x) * Z x ^ 2 := by
   rw [mul_pow, ← exp_nat_mul]; congr 2; rw [hr]; push_cast; ring
  simp only [ex]
  refine en_young (mul_pos G0 D0) (exp_pos _) ?_
  have := mul_le_mul_of_nonneg_right (Wr x) (sq_nonneg (U x))
  linear_combination this
 have main : G * (∫ x, W x * U x ^ 2 / S x) ≤ G * (∫ x, H x * A x) + α * (∫ x, H x * Kc 1 U x)
   + c ^ 2 / (4 * (G * D)) * ∫ x, ψ x * (W x * U x ^ 2) := by
  have e : ∫ x, W x * U x ^ 2 / S x = (∫ x, H x * E x) + ∫ x, U x * F x := by
   rw [← integral_add iHE iUF]; exact integral_congr_ae (Eventually.of_forall eq12)
  have l := mul_le_mul_of_nonneg_left low G0.le
  rw [e, mul_add, eHE]
  have l' : G * ∫ x, U x * F x ≤ -(G * D * X) := l.trans_eq (by rw [hX, hD, hr]; ring)
  linarith
 set Rw := fun w => ∫ x, H x * U (x + w) with hRw
 obtain ⟨Rm, Rb⟩ := en_corr (f := H) (BH.int a0 σ1) BU.1 hM
 have sw' : ∀ t : ℝ, 0 < t → ∫ w in Ioi 0, exp (-(t * w)) * Rw w = ∫ x, H x * Ac t U x := fun t t0 =>
  (pair_swap (f := H) (BH.int a0 σ1) BH.1 BU.1 hM (exp_int_Ioi t0)).2.2.symm
 have wt : ∀ t : ℝ, 1 ≤ t → IntegrableOn (fun x => W x * U x ^ 2 / (t - -1 * l x / 2)) univ ∧
   0 ≤ ∫ x, H x * Ac t U x ∧ ∫ x, H x * Ac t U x ≤ ∫ x, W x * U x ^ 2 / (t - -1 * l x / 2) := by
  intro t t1
  obtain ⟨B, dB⟩ := Ac_bd BUκ a0.le κ0.le (lt_of_lt_of_le aκ t1)
  exact en_weight (k := -1) BUκ B a0 m0 mκ Wp dW lm l0 l1 Wb (Or.inr rfl) t1
   (fun x => (dB x).congr_deriv (by ring))
 have past := en_weight (t := 1) (k := 1) BUκ BY a0 m0 mκ Wp dW lm l0 l1 Wb (Or.inl rfl) le_rfl
  (fun x => (dY x).congr_deriv (by ring))
 set g := fun w => G * Kk α w with hg
 have gi : IntegrableOn g (Ioi 0) := Ki.const_mul G
 have eA : G * ∫ x, H x * A x = ∫ w in Ioi 0, g w * Rw w := by
  rw [hA, sw, ← integral_const_mul]
  congr 1; funext w; simp only [hg, hRw]; ring
 have ser : ∀ w, 0 < w → HasSum (fun j : ℕ => hc α (j + 1) * exp (-(((j:ℝ) + 1) * w))) (g w) :=
  fun w hw => kernel_series (by linarith) h1 hw
 have finish : ∀ q : ℝ → ℝ, (∀ x, 0 < q x) → Integrable (fun x => q x * (W x * U x ^ 2)) →
   ∫ x, q x * (W x * U x ^ 2) ≤ 0 → ∀ x, U x = 0 := by
  intro q q0 iq le x
  have nn : ∀ x, 0 ≤ q x * (W x * U x ^ 2) := fun x =>
   mul_nonneg (q0 x).le (mul_nonneg (Wp x).le (sq_nonneg _))
  have z := (integral_eq_zero_iff_of_nonneg nn iq).1 (le_antisymm le (integral_nonneg nn))
  have U2 : (fun x => U x ^ 2) =ᵐ[volume] fun _ => 0 := by
   filter_upwards [z] with x hx
   exact (mul_eq_zero.1 ((mul_eq_zero.1 hx).resolve_left (q0 x).ne')).resolve_left (Wp x).ne'
  have := congrFun ((Continuous.ae_eq_iff_eq volume (BU.1.pow 2) continuous_const).1 U2) x
  exact pow_eq_zero_iff two_ne_zero |>.1 this
 rcases cases with ⟨α0, K0, Fa0, R, eψ, br⟩ | ⟨α0, θ, eψ, hθ⟩
 ·set h1' := hc α 1 with e1
  set h2 := hc α 2 with e2
  have v1 : h1' = (1 - α) * (1 + α / 2) * α := by
   rw [e1]; unfold hc; norm_num [Finset.prod_range_succ]
  have v2 : h2 = (1 - α) * (1 + α / 3) * (α * (1 + α) / 2) := by
   rw [e2]; unfold hc; norm_num [Finset.prod_range_succ]
  have p1 : 0 ≤ h1' := hc_nonneg α0 h1 0
  have p2 : 0 ≤ h2 := hc_nonneg α0 h1 1
  set rem := fun w => g w - h1' * exp (-(1 * w)) - h2 * exp (-(2 * w)) with hrem
  have rem0 : ∀ w, 0 < w → 0 ≤ rem w := by
   intro w hw
   have h := sum_le_hasSum (Finset.range 2) (fun j _ => mul_nonneg (hc_nonneg α0 h1 j) (exp_pos _).le)
    (ser w hw)
   simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.cast_zero, Nat.cast_one,
    one_add_one_eq_two] at h
   simp only [hrem, e1, e2]; linarith
  have e1i := (exp_int_Ioi one_pos).const_mul h1'
  have e2i := (exp_int_Ioi two_pos).const_mul h2
  have ri : IntegrableOn rem (Ioi 0) := (gi.sub e1i).sub e2i
  have mass : ∫ w in Ioi 0, rem w = G * kst α - α - h1' - h2 / 2 := by
   have j : IntegrableOn (fun w => g w - h1' * exp (-(1 * w))) (Ioi 0) := gi.sub e1i
   have x2 : ∫ w in Ioi 0, exp (-(2 * w)) = 1 / 2 := by
    have e := integral_exp_mul_Ioi (show (-2:ℝ) < 0 by norm_num) 0
    rw [mul_zero, exp_zero, neg_div_neg_eq] at e
    simpa only [neg_mul] using e
   have x1 : ∫ w in Ioi 0, exp (-(1 * w)) = 1 := by
    simp only [one_mul, integral_exp_neg_Ioi_zero]
   have c1 : G * cpst α = α := by unfold cpst; rw [← hG]; field_simp
   rw [integral_sub (f := fun w => g w - h1' * exp (-(1 * w))) j e2i, integral_sub gi e1i,
    show ∫ w in Ioi 0, g w = G * (kst α - cpst α) by simp only [hg, integral_const_mul, Km]]
   simp only [integral_const_mul, x1, x2]
   rw [mul_sub, c1]; ring
  have shift : ∀ w, 0 < w → Rw w ≤ ∫ x, W x * U x ^ 2 := by
   intro w hw
   have i2 : Integrable (fun x => W (x + w) * U (x + w) ^ 2) := iWU.comp_add_right w
   have e2' : ∫ x, W (x + w) * U (x + w) ^ 2 = ∫ x, W x * U x ^ 2 :=
    integral_add_right_eq_self (fun x => W x * U x ^ 2) w
   have i1 : Integrable (fun x => H x * U (x + w)) :=
    (BH.int a0 σ1).mul_bdd (BU.1.comp (continuous_id.add continuous_const)).aestronglyMeasurable
     (Eventually.of_forall fun x => hM _)
   have : Rw w ≤ ∫ x, (W x * U x ^ 2 + W (x + w) * U (x + w) ^ 2) / 2 := by
    refine integral_mono i1 ((iWU.add i2).div_const 2) fun x => ?_
    have m := mul_le_mul_of_nonneg_right (Wm (by linarith : x ≤ x + w)) (sq_nonneg (U (x + w)))
    have := mul_nonneg (Wp x).le (sq_nonneg (U x - U (x + w)))
    simp only [hH]
    nlinarith
   rw [integral_div, integral_add iWU i2, e2'] at this
   linarith
  have Ri : ∀ k : ℝ → ℝ, IntegrableOn k (Ioi 0) → IntegrableOn (fun w => k w * Rw w) (Ioi 0) :=
   fun k ki => ki.mul_bdd Rm.aestronglyMeasurable (Eventually.of_forall Rb)
  have split : ∫ w in Ioi 0, g w * Rw w = (∫ w in Ioi 0, rem w * Rw w)
    + h1' * (∫ x, H x * Ac 1 U x) + h2 * ∫ x, H x * Ac 2 U x := by
   have r1 := (Ri _ (exp_int_Ioi one_pos)).const_mul h1'
   have r2 := (Ri _ (exp_int_Ioi two_pos)).const_mul h2
   have j : IntegrableOn (fun w => rem w * Rw w + h1' * (exp (-(1 * w)) * Rw w)) (Ioi 0) :=
    (Ri _ ri).add r1
   rw [← sw' 1 one_pos, ← sw' 2 two_pos, ← integral_const_mul, ← integral_const_mul,
    ← integral_add (Ri _ ri) r1, ← integral_add j r2]
   congr 1; funext w; simp only [hrem]; ring
  have remle : ∫ w in Ioi 0, rem w * Rw w ≤ (G * kst α - α - h1' - h2 / 2) * ∫ x, W x * U x ^ 2 := by
   rw [← mass, ← integral_mul_const]
   refine integral_mono_ae (Ri _ ri) (ri.mul_const _) ?_
   filter_upwards [ae_restrict_mem measurableSet_Ioi] with w hw
   exact mul_le_mul_of_nonneg_left (shift w hw) (rem0 w hw)
  have w1 := wt 1 le_rfl
  have w2 := wt 2 one_le_two
  have i1 := (integrableOn_univ.1 w1.1).const_mul h1'
  have i2 := (integrableOn_univ.1 w2.1).const_mul h2
  have i3 := (integrableOn_univ.1 past.1).const_mul α
  set R0 := G * kst α - α - h1' - h2 / 2 with hR0
  set B := c ^ 2 * R / (4 * G * D) with hB
  set q := fun x => G / S x - (K1 α + B + Fa α * (l x / (2 - l x))) with hq
  have q0 : ∀ x, 0 < q x := fun x => sub_pos.2 (br x)
  have iF : Integrable (fun x => Fa α * (l x / (2 - l x)) * (W x * U x ^ 2)) := by
   refine (iWU.const_mul (Fa α)).mono' ((measurable_const.mul (lm.div (measurable_const.sub lm))).aestronglyMeasurable.mul
    iWU.aestronglyMeasurable) (Eventually.of_forall fun x => ?_)
   have u : 0 ≤ W x * U x ^ 2 := mul_nonneg (Wp x).le (sq_nonneg _)
   have t0 : 0 ≤ l x / (2 - l x) := div_nonneg (l0 x) (by linarith [l1 x])
   have t1 : l x / (2 - l x) ≤ 1 := by
    rw [div_le_one (by linarith [l1 x])]; linarith [l1 x]
   rw [norm_of_nonneg (mul_nonneg (mul_nonneg Fa0 t0) u)]
   exact mul_le_mul_of_nonneg_right (mul_le_of_le_one_right Fa0 t1) u
  have iKB : Integrable (fun x => (K1 α + B) * (W x * U x ^ 2)) := iWU.const_mul _
  have iG : Integrable (fun x => G * (W x * U x ^ 2 / S x)) := iS.const_mul G
  have iKF : Integrable (fun x => (K1 α + B) * (W x * U x ^ 2)
   + Fa α * (l x / (2 - l x)) * (W x * U x ^ 2)) := iKB.add iF
  have eq : (fun x => q x * (W x * U x ^ 2)) = fun x => G * (W x * U x ^ 2 / S x)
    - ((K1 α + B) * (W x * U x ^ 2) + Fa α * (l x / (2 - l x)) * (W x * U x ^ 2)) := by
   funext x; simp only [hq]; ring
  have iq : Integrable (fun x => q x * (W x * U x ^ 2)) := by rw [eq]; exact iG.sub iKF
  refine finish q q0 iq ?_
  rw [eq, integral_sub iG iKF, integral_add iKB iF, integral_const_mul, integral_const_mul]
  have jR : Integrable (fun x => R0 * (W x * U x ^ 2)) := iWU.const_mul _
  have j1 : Integrable (fun x => R0 * (W x * U x ^ 2) + h1' * (W x * U x ^ 2 / (1 - -1 * l x / 2))) :=
   jR.add i1
  have j2 : Integrable (fun x => R0 * (W x * U x ^ 2) + h1' * (W x * U x ^ 2 / (1 - -1 * l x / 2))
   + h2 * (W x * U x ^ 2 / (2 - -1 * l x / 2))) := j1.add i2
  have j3 : Integrable (fun x => R0 * (W x * U x ^ 2) + h1' * (W x * U x ^ 2 / (1 - -1 * l x / 2))
   + h2 * (W x * U x ^ 2 / (2 - -1 * l x / 2)) + α * (W x * U x ^ 2 / (1 - 1 * l x / 2))) := j2.add i3
  have jK : Integrable (fun x => K1 α * (W x * U x ^ 2)) := iWU.const_mul _
  have jKF : Integrable (fun x => K1 α * (W x * U x ^ 2) + Fa α * (l x / (2 - l x)) * (W x * U x ^ 2)) :=
   jK.add iF
  have pw := integral_mono j3 jKF fun x => by
   have u : 0 ≤ W x * U x ^ 2 := mul_nonneg (Wp x).le (sq_nonneg _)
   have a1 := l0 x
   have a2 := l1 x
   have x1 : (1:ℝ) - -1 * l x / 2 ≠ 0 := by intro h; linarith
   have x2 : (2:ℝ) - -1 * l x / 2 ≠ 0 := by intro h; linarith
   have x3 : (1:ℝ) - 1 * l x / 2 ≠ 0 := by intro h; linarith
   have x4 : (2:ℝ) - l x ≠ 0 := by intro h; linarith
   have x5 : (2:ℝ) + l x ≠ 0 := by intro h; linarith
   have x6 : (4:ℝ) + l x ≠ 0 := by intro h; linarith
   have key : R0 + h1' / (1 - -1 * l x / 2) + h2 / (2 - -1 * l x / 2) + α / (1 - 1 * l x / 2)
     = G * kst α + (l x / (2 - l x)) * (α - h1' * ((2 - l x) / (2 + l x))
      - h2 * ((2 - l x) / (2 * (4 + l x)))) := by
    have y1 : (1:ℝ) - -1 * l x / 2 = (2 + l x) / 2 := by ring
    have y2 : (2:ℝ) - -1 * l x / 2 = (4 + l x) / 2 := by ring
    have y3 : (1:ℝ) - 1 * l x / 2 = (2 - l x) / 2 := by ring
    rw [hR0, y1, y2, y3]
    field_simp
    ring
   have b1 : 3 / 5 ≤ (2 - l x) / (2 + l x) := by
    rw [le_div_iff₀ (by linarith)]; linarith
   have b2 : 1 / 6 ≤ (2 - l x) / (2 * (4 + l x)) := by
    rw [le_div_iff₀ (by linarith)]; linarith
   have Fe : α - h1' * (3 / 5) - h2 * (1 / 6) = Fa α := by
    unfold Fa; rw [v1, v2]; ring
   have le : R0 + h1' / (1 - -1 * l x / 2) + h2 / (2 - -1 * l x / 2) + α / (1 - 1 * l x / 2)
     ≤ K1 α + Fa α * (l x / (2 - l x)) := by
    rw [key, mul_comm (Fa α)]
    refine add_le_add K0 (mul_le_mul_of_nonneg_left ?_ (div_nonneg a1 (by linarith)))
    rw [← Fe]
    have m1 := mul_le_mul_of_nonneg_left b1 p1
    have m2 := mul_le_mul_of_nonneg_left b2 p2
    linarith
   refine le_trans (le_of_eq (by ring)) ((mul_le_mul_of_nonneg_right le u).trans_eq (by ring))
  rw [integral_add j2 i3, integral_add j1 i2, integral_add jR i1, integral_add jK iF,
   integral_const_mul, integral_const_mul, integral_const_mul, integral_const_mul,
   integral_const_mul] at pw
  have s1 := mul_le_mul_of_nonneg_left w1.2.2 p1
  have s2 := mul_le_mul_of_nonneg_left w2.2.2 p2
  have s3 := mul_le_mul_of_nonneg_left past.2.2 α0
  have ψe : ∫ x, ψ x * (W x * U x ^ 2) = R * ∫ x, W x * U x ^ 2 := by
   simp only [eψ, integral_const_mul]
  have Be : c ^ 2 / (4 * (G * D)) * (R * ∫ x, W x * U x ^ 2) = B * ∫ x, W x * U x ^ 2 := by
   rw [hB]; ring
  have past3 : α * (∫ x, H x * Kc 1 U x) ≤ α * ∫ x, W x * U x ^ 2 / (1 - 1 * l x / 2) := s3
  rw [eA, split, ψe, Be] at main
  linear_combination main + remle + s1 + s2 + past3 + pw
 ·have c2 : 0 ≤ c ^ 2 := sq_nonneg _
  have G1 : 1 ≤ G := by
   have h := Gamma_strictMonoOn_Ici.monotoneOn (mem_Ici.2 le_rfl)
    (mem_Ici.2 (show (2:ℝ) ≤ 2 - α by linarith)) (by linarith)
   rwa [Gamma_two] at h
  set θ' := c ^ 2 * θ / (4 * (G * D)) with hθ'
  have θG : θ' < G := by
   have : θ' < 1 := by
    rw [hθ', div_lt_one (mul_pos (by norm_num) (mul_pos G0 D0))]
    linear_combination hθ
   linarith
  have fut : ∫ w in Ioi 0, g w * Rw w ≤ 0 := by
   have tp : ∀ j : ℕ, (0:ℝ) < (j:ℝ) + 1 := fun j => by positivity
   have pos : ∀ j : ℕ, 0 ≤ ∫ w in Ioi 0, exp (-(((j:ℝ) + 1) * w)) * Rw w := fun j => by
    rw [sw' _ (tp j)]
    exact (wt _ (le_add_of_nonneg_left (Nat.cast_nonneg j))).2.1
   have h := en_series (c := fun j => hc α (j + 1)) (t := fun j : ℕ => (j:ℝ) + 1)
    (hc_nonpos (by linarith) α0.le) ser gi Rm Rb pos
   exact h.trans (mul_nonpos_of_nonpos_of_nonneg (hc_nonpos (by linarith) α0.le 0) (pos 0))
  have pk : α * (∫ x, H x * Kc 1 U x) ≤ 0 := mul_nonpos_of_nonpos_of_nonneg α0.le past.2.1
  have ψe : ∫ x, ψ x * (W x * U x ^ 2) = θ * ∫ x, W x * U x ^ 2 / S x := by
   rw [← integral_const_mul]
   congr 1; funext x; simp only [eψ]; ring
  have e : (fun x => (G - θ') / S x * (W x * U x ^ 2)) = fun x => (G - θ') * (W x * U x ^ 2 / S x) := by
   funext x; ring
  refine finish (fun x => (G - θ') / S x) (fun x => div_pos (sub_pos.2 θG) (S0 x))
   (by rw [e]; exact iS.const_mul _) ?_
  have Te : c ^ 2 / (4 * (G * D)) * (θ * ∫ x, W x * U x ^ 2 / S x) = θ' * ∫ x, W x * U x ^ 2 / S x := by
   rw [hθ']; ring
  rw [eA, ψe, Te] at main
  rw [e, integral_const_mul]
  linear_combination main + fut + pk
end
end Smol1
end
section
open MeasureTheory Set Filter
open scoped ENNReal Topology
namespace Smol1
open Real
noncomputable section
lemma Bd.weaken {a a' b : ℝ} {h : ℝ → ℝ} (H : Bd a b h) (h0 : 0 ≤ a') (ha : a' ≤ a) (hb : 0 ≤ b) :
  Bd a' b h := by
 obtain ⟨c1, C, C0, hC⟩ := H
 refine ⟨c1, C, C0, fun x => (hC x).trans (mul_le_mul_of_nonneg_left ?_ C0)⟩
 unfold Ebd
 rcases le_total x 0 with hx | hx
 ·exact min_le_min (exp_le_exp.2 (mul_le_mul_of_nonpos_right ha hx)) le_rfl
 ·exact le_min ((min_le_right _ _).trans (exp_le_exp.2
   (by nlinarith [mul_nonneg h0 hx, mul_nonneg hb hx]))) (min_le_right _ _)
lemma en_atom {u m : ℝ} (u0 : 0 < u) (m0 : 0 ≤ m) (m1 : m ≤ 1) :
  1 - (1 + u) * exp (-u) ≤ u ^ m ∧ 1 - exp (-u) ≤ u ^ m := by
 have e1 := add_one_le_exp (-u)
 have e2 := exp_pos (-u)
 have b : 1 - exp (-u) ≤ u ^ m := by
  rcases le_total u 1 with c | c
  ·have := rpow_le_rpow_of_exponent_ge u0 c m1
   rw [rpow_one] at this
   linarith
  ·have := one_le_rpow c m0
   linarith
 refine ⟨le_trans ?_ b, b⟩
 nlinarith [mul_nonneg u0.le e2.le]
lemma en_Um {α β l m : ℝ} {μ : Measure ℝ} (P : WP α β μ) (m0 : 0 ≤ m) (m1 : m ≤ 1)
  (i1 : Integrable (fun x => x) μ) (i2 : Integrable (fun x => x ^ (2:ℝ)) μ)
  (im : Integrable (fun x => x ^ m) μ) : Bd (1 - l) (1 + l - m) (Um l μ) := by
 have i11 : Integrable (fun x => x ^ (1 + (1:ℝ))) μ := by rwa [one_add_one_eq_two]
 have M0 : ∀ p : ℝ, 0 ≤ Mom μ p := fun p => integral_nonneg_of_ae (by
  filter_upwards [mom_ae_pos P] with x hx using rpow_nonneg hx.le _)
 have c : Continuous (Um l μ) := by
  refine continuous_iff_continuousAt.2 fun x => ?_
  refine (by fun_prop : ContinuousAt (fun x => exp ((1 - l) * x)) x).mul ?_
  exact (Ja_cont P (by norm_num) (exp_pos x) i11).comp continuous_exp.continuousAt
 refine ⟨c, Mom μ 2 + Mom μ m, add_nonneg (M0 _) (M0 _), fun x => ?_⟩
 set s := exp x with hs
 have s0 : 0 < s := exp_pos x
 have J0 := Ja_nonneg μ 1 s
 have b1 : Ja μ 1 s ≤ Mom μ 2 := by
  have := Ja_le (a := 1) P (by norm_num) s0.le i11
  rw [one_add_one_eq_two] at this
  linarith
 have b2 : Ja μ 1 s ≤ Mom μ m * s ^ (m - 2) := by
  have h : Ef μ s ≤ Mom μ m * s ^ m := by
   unfold Ef Mom
   rw [← integral_mul_const]
   refine integral_mono_ae (Ef_int P s0 i1) (im.mul_const _) ?_
   filter_upwards [mom_ae_pos P] with y hy
   rw [mul_comm (y ^ m), ← mul_rpow s0.le hy.le]
   exact (en_atom (mul_pos s0 hy) m0 m1).1
  rw [J_one P s0 i1, rpow_sub s0, rpow_two, mul_div_assoc']
  exact div_le_div_of_nonneg_right h (sq_nonneg _)
 unfold Um Ebd
 rw [← hs, abs_of_nonneg (mul_nonneg (exp_pos _).le J0),
  mul_min_of_nonneg _ _ (add_nonneg (M0 2) (M0 m))]
 refine le_min ?_ ?_
 ·rw [mul_comm (Mom μ 2 + Mom μ m)]
  exact mul_le_mul_of_nonneg_left (b1.trans (le_add_of_nonneg_right (M0 m))) (exp_pos _).le
 ·have h := mul_le_mul_of_nonneg_left b2 (exp_pos ((1 - l) * x)).le
  have e : exp ((1 - l) * x) * (Mom μ m * s ^ (m - 2)) = Mom μ m * exp (-((1 + l - m) * x)) := by
   rw [hs, ← exp_mul, mul_left_comm, ← exp_add]; congr 2; ring
  rw [e] at h
  exact h.trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (M0 2)) (exp_pos _).le)
lemma en_total {α β : ℝ} {μ : Measure ℝ} (P : WP α β μ) (α0 : -1 < α) (α1 : α < 1)
  (i : Integrable (fun x => x ^ (1 + α)) μ) :
  ∫ x, Um α μ x = Gamma (1 - α) * (Mom μ (1 + α) / (1 + α)) := by
 have h := frac_J P α0 α1 le_rfl i
 simp only [zero_add] at h
 rw [Ja_zero P α0 i] at h
 have h2 := integral_image_eq_integral_abs_deriv_smul MeasurableSet.univ
  (fun y _ => (hasDerivAt_exp y).hasDerivWithinAt) exp_injective.injOn
  (fun t => t ^ (-α) * Ja μ 1 t)
 rw [image_univ, range_exp, setIntegral_univ] at h2
 rw [← h, h2]
 refine integral_congr_ae (Eventually.of_forall fun x => ?_)
 simp only [Um, smul_eq_mul, abs_exp]
 rw [← mul_assoc, ← exp_mul, ← exp_add]; congr 2; ring
lemma en_J {α β l : ℝ} {μ : Measure ℝ} (P : WP α β μ) (l0 : -1 < l) (l1 : l < 1)
  (i : Integrable (fun x => x ^ (1 + l)) μ) (x : ℝ) :
  Ja μ l (exp x) = (∫ y in Ioi 0, (g0 l y + 1) * Um l μ (x + y)) / Gamma (1 - l) := by
 have G0 : 0 < Gamma (1 - l) := Gamma_pos_of_pos (by linarith)
 rw [eq_div_iff G0.ne', mul_comm, J_exp P l0 l1 i x, ← integral_const_mul]
 refine setIntegral_congr_fun measurableSet_Ioi fun y hy => ?_
 have e : exp ((1 - l) * x) * (exp (-l * y) * exp y) = exp ((1 - l) * (x + y)) := by
  rw [← exp_add, ← exp_add]; congr 1; ring
 simp only [g0, sub_add_cancel, Um]
 rw [exp_sub_rpow hy, ← e]; ring
lemma en_factor {α β l a κ : ℝ} {μ ν : Measure ℝ} {D : ℝ → ℝ} (P : WP α β μ) (Q : WP α β ν)
  (l0 : -1 < l) (l1 : l < 1) (i : Integrable (fun x => x ^ (1 + l)) μ)
  (j : Integrable (fun x => x ^ (1 + l)) ν) (a0 : 0 < a) (κ0 : 0 < κ) (κ1 : κ < 1) (BD : Bd a κ D)
  (Cμ : Bd a κ (Um l μ)) (Cν : Bd a κ (Um l ν)) (eD : ∀ x, D x = Um l μ x - Um l ν x) (x : ℝ) :
  Tr μ l (exp x) / exp x - Tr ν l (exp x) / exp x
   = (∫ w in Ioi 0, Kk l w * D (x + w)) + cpst l * Kc 1 D x + cst l * ∫ y in Ioi x, D y := by
 set G : ℝ → ℝ := fun z => Ja μ l (exp z) - Ja ν l (exp z) with hG
 have KJ : ∀ ρ : Measure ℝ, WP α β ρ → Integrable (fun x => x ^ (1 + l)) ρ →
   IntegrableOn (fun u => exp (-(1 * u)) * Ja ρ l (exp (x - u))) (Ioi 0) := by
  intro ρ R i
  have c : Continuous (fun u => Ja ρ l (exp (x - u))) := continuous_iff_continuousAt.2 fun u =>
   (Ja_cont R l0 (exp_pos _) i).comp (f := fun u => exp (x - u))
    (by fun_prop : Continuous fun u => exp (x - u)).continuousAt
  refine (exp_int_Ioi one_pos).mul_bdd (c := Mom ρ (1 + l) / (1 + l)) c.aestronglyMeasurable
   (Eventually.of_forall fun u => ?_)
  rw [norm_of_nonneg (Ja_nonneg _ _ _)]
  exact Ja_le R l0 (exp_pos _).le i
 have e : Kc 1 G x = Kc 1 (fun t => Ja μ l (exp t)) x - Kc 1 (fun t => Ja ν l (exp t)) x := by
  unfold Kc
  rw [← integral_sub (KJ μ P i) (KJ ν Q j)]
  congr 1; funext u; simp only [hG]; ring
 have h : Tr μ l (exp x) / exp x - Tr ν l (exp x) / exp x = G x + l * Kc 1 G x := by
  rw [Tr_J P l0 i x, Tr_J Q l0 j x, e]
  simp only [hG]; ring
 rw [h]
 refine factor_id l0 l1 a0 κ0 κ1 BD G (fun z => ?_) x
 obtain ⟨gi, _⟩ := g0_int l0 l1
 have int : ∀ ρ : Measure ℝ, Bd a κ (Um l ρ) → IntegrableOn (fun y => (g0 l y + 1) * Um l ρ (z + y)) (Ioi 0) := by
  intro ρ Gd
  obtain ⟨M, _, hM⟩ := Gd.bdd a0.le κ0.le
  have b := gi.mul_bdd (g := fun y => Um l ρ (z + y)) (c := M)
   (Gd.1.comp (continuous_const.add continuous_id)).aestronglyMeasurable (Eventually.of_forall fun z => hM _)
  refine (b.add ((Gd.int a0 κ0).comp_add_left z).integrableOn).congr (Eventually.of_forall fun y => ?_)
  simp only [Pi.add_apply]; ring
 simp only [hG]
 rw [en_J P l0 l1 i z, en_J Q l0 l1 j z, ← sub_div, ← integral_sub (int μ Cμ) (int ν Cν)]
 congr 1
 exact integral_congr_ae (Eventually.of_forall fun y => by simp only [eD]; ring)
lemma en_int {α β p : ℝ} {μ : Measure ℝ} (hb : -1 < β) (h0 : β ≤ 0) (h1 : α < 1) (h3 : 1 / 2 < α - β)
  (P : WP α β μ) (p1 : β < 0 ∨ α ≤ p) (p2 : p ≤ 2) : Integrable (fun x => x ^ p) μ := by
 rcases h0.lt_or_eq with h | rfl
 ·exact moments_neg hb h (by linarith) h1 P p2
 ·exact moments_zero (by linarith) h1 P (p1.resolve_left (lt_irrefl 0)) p2
lemma en_ratio_bd {α β m : ℝ} {μ : Measure ℝ} (P : WP α β μ) (hab : β ≤ α) (m0 : 0 ≤ m) (m1 : m ≤ 1)
  (ia : Integrable (fun x => x ^ (1 + α)) μ) (ib : Integrable (fun x => x ^ (1 + β)) μ)
  (im : Integrable (fun x => x ^ (β + m)) μ) :
  ∃ C, ∀ s, 0 < s → Tr μ β s / Tr μ α s ≤ C * (1 + s ^ m) := by
 have A1 : 0 < Tr μ α 1 := ra_tr_pos P one_pos ia
 have M0 : 0 ≤ Mom μ (β + m) := integral_nonneg_of_ae (by
  filter_upwards [mom_ae_pos P] with x hx using rpow_nonneg hx.le _)
 have w1 : 0 ≤ Tr μ β 1 / Tr μ α 1 := (div_pos (ra_tr_pos P one_pos ib) A1).le
 have K0 : 0 ≤ Mom μ (β + m) / Tr μ α 1 := div_nonneg M0 A1.le
 refine ⟨Tr μ β 1 / Tr μ α 1 + Mom μ (β + m) / Tr μ α 1, fun s s0 => ?_⟩
 have sm : 0 ≤ s ^ m := rpow_nonneg s0.le _
 rcases le_total s 1 with c | c
 ·refine (ratio_mono P hab s0 c ia ib).trans ((le_add_of_nonneg_right K0).trans ?_)
  exact le_mul_of_one_le_right (add_nonneg w1 K0) (le_add_of_nonneg_right sm)
 have pos := mom_ae_pos P
 have mono : Tr μ α 1 ≤ Tr μ α s := by
  have i : ∀ t, 0 ≤ t → Integrable (fun x => k0 (t * x) * x ^ α) μ := fun t t0 =>
   ra_tr_int pos t0 (by rwa [add_comm])
  refine integral_mono_ae (i 1 zero_le_one) (i s s0.le) ?_
  filter_upwards [pos] with x hx
  exact mul_le_mul_of_nonneg_right (k0_mono (mul_le_mul_of_nonneg_right c hx.le))
   (rpow_nonneg hx.le _)
 have up : Tr μ β s ≤ Mom μ (β + m) * s ^ m := by
  unfold Tr Mom
  rw [← integral_mul_const]
  refine integral_mono_ae (ra_tr_int (p := β) pos s0.le (by rwa [add_comm])) (im.mul_const _) ?_
  filter_upwards [pos] with x hx
  have h := mul_le_mul_of_nonneg_right (en_atom (mul_pos s0 hx) m0 m1).2 (rpow_nonneg hx.le β)
  refine h.trans_eq ?_
  rw [mul_rpow s0.le hx.le, rpow_add hx]; ring
 have h : Tr μ β s / Tr μ α s ≤ Mom μ (β + m) / Tr μ α 1 * s ^ m := by
  rw [div_mul_eq_mul_div]
  exact div_le_div₀ (mul_nonneg M0 sm) up A1 mono
 refine h.trans (mul_le_mul (le_add_of_nonneg_left w1) (le_add_of_nonneg_left zero_le_one) sm
  (add_nonneg w1 K0))
lemma en_unit {α β : ℝ} {μ ν : Measure ℝ} (hb : -1 < β) (h0 : β ≤ 0) (h1 : α < 1) (h3 : 1 / 2 < α - β)
  (P : WP α β μ) (Q : WP α β ν) (hμ : Mom μ (1 + α) = 1) (hν : Mom ν (1 + α) = 1) : μ = ν := by
 have α0 : -1 < α := by linarith
 have n0 : 0 < 1 - α := by linarith
 have β1 : β < 1 := by linarith
 obtain ⟨m, m0, m1, mb, mα, mr⟩ : ∃ m : ℝ, 0 ≤ m ∧ m < 1 ∧ m < 1 + β ∧ 3 * m ≤ 1 + 2 * α ∧
   (β < 0 ∨ α ≤ m ∧ α ≤ β + m) := by
  rcases h0.lt_or_eq with h | h
  ·exact ⟨0, le_rfl, one_pos, by linarith, by linarith, Or.inl h⟩
  ·exact ⟨α, by linarith, h1, by linarith, by linarith, Or.inr ⟨le_rfl, by linarith⟩⟩
 have mom : ∀ ρ : Measure ℝ, WP α β ρ → Integrable (fun x => x) ρ ∧ Integrable (fun x => x ^ (2:ℝ)) ρ ∧
   Integrable (fun x => x ^ 2) ρ ∧ Integrable (fun x => x ^ (1 + α)) ρ ∧
   Integrable (fun x => x ^ (1 + β)) ρ ∧ Integrable (fun x => x ^ m) ρ ∧
   Integrable (fun x => x ^ (β + m)) ρ := by
  intro ρ R
  have I := fun p => en_int (p := p) hb h0 h1 h3 R
  have i2 := I 2 (Or.inr (by linarith)) le_rfl
  refine ⟨?_, i2, ?_, I _ (Or.inr (by linarith)) (by linarith), I _ ?_ (by linarith),
   I _ (mr.imp_right And.left) (by linarith), I _ (mr.imp_right And.right) (by linarith)⟩
  ·simpa only [rpow_one] using I 1 (Or.inr h1.le) one_le_two
  ·simpa only [rpow_two] using i2
  ·exact h0.lt_or_eq.imp_right fun e => by rw [e]; linarith
 obtain ⟨i1μ, i2μ, sqμ, iaμ, ibμ, imμ, ibmμ⟩ := mom μ P
 obtain ⟨i1ν, i2ν, sqν, iaν, ibν, imν, ibmν⟩ := mom ν Q
 set d := α - β with hd'
 set r := d / 2 with hr
 set a := min (1 - α) (1 - r) / 2 with ha
 set ρ := 1 + α - m with hρ
 set κ := (1 + m) / 2 with hκ
 have r1 : r < 1 := by rw [hr]; linarith
 have a0 : 0 < a := half_pos (lt_min n0 (by linarith))
 have aα : a ≤ 1 - α := (half_le_self (le_min n0.le (by linarith))).trans (min_le_left _ _)
 have aβ : a ≤ 1 - β := aα.trans (by linarith)
 have a1 : a < 1 - r := by
  have := min_le_right (1 - α) (1 - r)
  rw [ha]; linarith
 have σ0 : d < ρ := by rw [hρ]; linarith
 have ρ0 : 0 < ρ := by linarith
 have mκ : m < κ := by rw [hκ]; linarith
 have κ1 : κ < 1 := by rw [hκ]; linarith
 have κ0 : 0 < κ := m0.trans_lt mκ
 have κρ : κ ≤ ρ := by rw [hκ, hρ]; linarith
 have Cμ : Bd a ρ (Um α μ) := (en_Um P m0 m1.le i1μ i2μ imμ).weaken a0.le aα ρ0.le
 have Cν : Bd a ρ (Um α ν) := (en_Um Q m0 m1.le i1ν i2ν imν).weaken a0.le aα ρ0.le
 set U : ℝ → ℝ := fun x => Um α μ x - Um α ν x with hU
 have BU : Bd a ρ U := Cμ.sub Cν
 have U0 : ∫ x, U x = 0 := by
  simp only [hU]
  rw [integral_sub (Cμ.int a0 ρ0) (Cν.int a0 ρ0), en_total P α0 h1 iaμ, en_total Q α0 h1 iaν,
   hμ, hν, sub_self]
 set V : ℝ → ℝ := fun x => Um β μ x - Um β ν x with hV
 have eum : ∀ (η : Measure ℝ) (x : ℝ), Um β η x = exp (d * x) * Um α η x := by
  intro η x
  unfold Um
  rw [← mul_assoc, ← exp_add]; congr 2; rw [hd']; ring
 have eV : ∀ x, V x = exp (d * x) * U x := fun x => by simp only [hV, hU, eum]; ring
 set κv := min (ρ - d) (1 / 2) with hκv
 have v0 : 0 < κv := lt_min (by linarith) (by norm_num)
 have v1 : κv < 1 := lt_of_le_of_lt (min_le_right _ _) (by norm_num)
 have vle : κv ≤ 1 + β - m := (min_le_left _ _).trans_eq (by rw [hρ, hd']; ring)
 have v2 : (0:ℝ) ≤ 1 + β - m := by linarith
 have Dμ : Bd a κv (Um β μ) := ((en_Um P m0 m1.le i1μ i2μ imμ).weaken a0.le aβ v2).mono a0.le v0.le vle
 have Dν : Bd a κv (Um β ν) := ((en_Um Q m0 m1.le i1ν i2ν imν).weaken a0.le aβ v2).mono a0.le v0.le vle
 set E := fun x => Tr μ α (exp x) / exp x - Tr ν α (exp x) / exp x with hE
 set F := fun x => Tr μ β (exp x) / exp x - Tr ν β (exp x) / exp x with hF
 have eE : ∀ x, E x = (∫ w in Ioi 0, Kk α w * U (x + w)) + cpst α * Kc 1 U x + cst α * ∫ y in Ioi x, U y :=
  fun x => en_factor P Q α0 h1 iaμ iaν a0 κ0 κ1 (BU.mono a0.le κ0.le κρ) (Cμ.mono a0.le κ0.le κρ)
   (Cν.mono a0.le κ0.le κρ) (fun _ => rfl) x
 have eF : ∀ x, F x = (∫ w in Ioi 0, Kk β w * V (x + w)) + cpst β * Kc 1 V x + cst β * ∫ y in Ioi x, V y :=
  fun x => en_factor P Q hb β1 ibμ ibν a0 v0 v1 (Dμ.sub Dν) Dμ Dν (fun _ => rfl) x
 set W : ℝ → ℝ := fun x => Wg α β μ ν (exp x) with hW
 set lg : Measure ℝ → ℝ → ℝ := fun η x => Dl η α (exp x) - Dl η β (exp x) with hlg
 set l := fun x => (lg μ x + lg ν x) / 2 with hl
 have rpos : ∀ η : Measure ℝ, WP α β η → Integrable (fun x => x ^ (1 + α)) η →
   Integrable (fun x => x ^ (1 + β)) η → ∀ x, 0 < Tr η β (exp x) / Tr η α (exp x) :=
  fun η R ia ib x => div_pos (ra_tr_pos R (exp_pos x) ib) (ra_tr_pos R (exp_pos x) ia)
 have Wp : ∀ x, 0 < W x := fun x =>
  sqrt_pos.2 (mul_pos (rpos μ P iaμ ibμ x) (rpos ν Q iaν ibν x))
 have dr : ∀ η : Measure ℝ, WP α β η → ∀ x,
   HasDerivAt (fun y => Tr η β (exp y) / Tr η α (exp y))
    (Tr η β (exp x) / Tr η α (exp x) * lg η x) x := by
  intro η R x
  have s0 := exp_pos x
  refine ((slope_deriv hb h0 h1 h3 R s0).comp x (hasDerivAt_exp x)).congr_deriv ?_
  simp only [hlg]
  exact div_mul_cancel₀ _ s0.ne'
 have dW : ∀ x, HasDerivAt W (W x * l x) x := by
  intro x
  have p1 := rpos μ P iaμ ibμ x
  have p2 := rpos ν Q iaν ibν x
  refine (((dr μ P x).mul (dr ν Q x)).sqrt (mul_pos p1 p2).ne').congr_deriv ?_
  have e : W x = sqrt ((Tr μ β (exp x) / Tr μ α (exp x))
   * (Tr ν β (exp x) / Tr ν α (exp x))) := rfl
  have w2 : W x ^ 2 = (Tr μ β (exp x) / Tr μ α (exp x))
    * (Tr ν β (exp x) / Tr ν α (exp x)) := by
   rw [e, sq_sqrt (mul_pos p1 p2).le]
  simp only [Pi.mul_apply]
  rw [← e, div_eq_iff (mul_pos two_pos (Wp x)).ne']
  simp only [hl]
  linear_combination (-(lg μ x + lg ν x)) * w2
 have sb : ∀ η : Measure ℝ, WP α β η → Mom η (1 + α) = 1 → ∀ x,
   (0 < hd β η (exp x) ∧ hd β η (exp x) < 1) ∧ 0 ≤ lg η x ∧
    lg η x ≤ 2 * hd β η (exp x) / (1 + hd β η (exp x)) ^ 2 ∧ lg η x ≤ 1 / 2 := by
  intro η R hη x
  obtain ⟨b1, b2, b3, b4⟩ := slope_bound hb h0 h1 h3 R hη (exp_pos x)
  refine ⟨⟨b1, b2⟩, b3, b4, b4.trans ?_⟩
  rw [div_le_iff₀ (by positivity)]
  nlinarith [sq_nonneg (1 - hd β η (exp x))]
 have l0 : ∀ x, 0 ≤ l x := fun x => by
  have := (sb μ P hμ x).2.1
  have := (sb ν Q hν x).2.1
  simp only [hl]; linarith
 have l1 : ∀ x, l x ≤ 1 / 2 := fun x => by
  have := (sb μ P hμ x).2.2.2
  have := (sb ν Q hν x).2.2.2
  simp only [hl]; linarith
 obtain ⟨C, Wb⟩ : ∃ C, ∀ x, W x ≤ C * (1 + exp (m * x)) := by
  obtain ⟨C1, c1⟩ := en_ratio_bd P (by linarith) m0 m1.le iaμ ibμ ibmμ
  obtain ⟨C2, c2⟩ := en_ratio_bd Q (by linarith) m0 m1.le iaν ibν ibmν
  refine ⟨C1 + C2, fun x => ?_⟩
  have s0 := exp_pos x
  have e : exp x ^ m = exp (m * x) := by rw [← exp_mul, mul_comm]
  have q1 := c1 _ s0
  have q2 := c2 _ s0
  rw [e] at q1 q2
  have p1 := rpos μ P iaμ ibμ x
  have p2 := rpos ν Q iaν ibν x
  have h : W x ≤ Tr μ β (exp x) / Tr μ α (exp x) + Tr ν β (exp x) / Tr ν α (exp x) := by
   refine sqrt_le_iff.2 ⟨(add_pos p1 p2).le, ?_⟩
   nlinarith [mul_pos p1 p2]
  linear_combination h + q1 + q2
 set q : Measure ℝ → ℝ → ℝ := fun η x => Tr η β (exp x) / exp x with hq
 set p : Measure ℝ → ℝ → ℝ := fun η x => Tr η α (exp x) / exp x with hp
 have v : ∀ η : Measure ℝ, WP α β η → Integrable (fun x => x) η → Integrable (fun x => x ^ 2) η →
   Integrable (fun x => x ^ (1 + α)) η → Integrable (fun x => x ^ (1 + β)) η → ∀ x,
   Um α η x = exp ((1 - α) * x) * (p η x * q η x) := by
  intro η R j1 j2 ja jb x
  have s0 := exp_pos x
  unfold Um
  rw [J_one R s0 j1, transform_eq R j1 j2 ja jb s0]
  simp only [hp, hq]; ring
 have side : ∀ η : Measure ℝ, WP α β η → Integrable (fun x => x ^ (1 + α)) η →
   Integrable (fun x => x ^ (1 + β)) η → ∀ x, ∃ a c : ℝ, 0 < a ∧ 0 < c ∧ p η x = a ^ 2 ∧
    q η x = c ^ 2 ∧ Tr η β (exp x) / Tr η α (exp x) = (c / a) ^ 2 := by
  intro η R ja jb x
  have s0 := exp_pos x
  have p0 : 0 < p η x := div_pos (ra_tr_pos R s0 ja) s0
  have q0 : 0 < q η x := div_pos (ra_tr_pos R s0 jb) s0
  refine ⟨_, _, sqrt_pos.2 p0, sqrt_pos.2 q0, (sq_sqrt p0.le).symm,
   (sq_sqrt q0.le).symm, ?_⟩
  rw [div_pow, sq_sqrt p0.le, sq_sqrt q0.le]
  simp only [hp, hq]
  rw [div_div_div_cancel_right₀ s0.ne']
 set Qs : ℝ → ℝ := fun x => (q μ x * sqrt (p μ x * q ν x) + q ν x * sqrt (p ν x * q μ x))
  / (sqrt (p μ x * q ν x) + sqrt (p ν x * q μ x)) with hQs
 set S := fun x => exp ((1 - α) * x) * Qs x with hS
 have pq0 : ∀ x, 0 < p μ x ∧ 0 < p ν x ∧ 0 < q μ x ∧ 0 < q ν x := fun x =>
  ⟨div_pos (ra_tr_pos P (exp_pos x) iaμ) (exp_pos x),
   div_pos (ra_tr_pos Q (exp_pos x) iaν) (exp_pos x),
   div_pos (ra_tr_pos P (exp_pos x) ibμ) (exp_pos x),
   div_pos (ra_tr_pos Q (exp_pos x) ibν) (exp_pos x)⟩
 have Q0 : ∀ x, 0 < Qs x := fun x => by
  obtain ⟨a1, a2, c1, c2⟩ := pq0 x
  have s1 := sqrt_pos.2 (mul_pos a1 c2)
  have s2 := sqrt_pos.2 (mul_pos a2 c1)
  exact div_pos (add_pos (mul_pos c1 s1) (mul_pos c2 s2)) (add_pos s1 s2)
 have S0 : ∀ x, 0 < S x := fun x => mul_pos (exp_pos _) (Q0 x)
 have Qle : ∀ x, Qs x ≤ max (q μ x) (q ν x) := by
  intro x
  obtain ⟨a1, a2, c1, c2⟩ := pq0 x
  have s1 := sqrt_pos.2 (mul_pos a1 c2)
  have s2 := sqrt_pos.2 (mul_pos a2 c1)
  simp only [hQs]
  rw [div_le_iff₀ (add_pos s1 s2), mul_add]
  exact add_le_add (mul_le_mul_of_nonneg_right (le_max_left _ _) s1.le)
   (mul_le_mul_of_nonneg_right (le_max_right _ _) s2.le)
 have pt : ∀ x, S x * (W x * E x + F x) = W x * U x := by
  intro x
  obtain ⟨a1, c1, a10, c10, p1, q1, w1⟩ := side μ P iaμ ibμ x
  obtain ⟨a2, c2, a20, c20, p2, q2, w2⟩ := side ν Q iaν ibν x
  have eW : W x = c1 * c2 / (a1 * a2) := by
   simp only [hW, Wg]
   rw [w1, w2, ← mul_pow, sqrt_sq (by positivity), div_mul_div_comm]
  have eQ : Qs x = (c1 ^ 2 * (a1 * c2) + c2 ^ 2 * (a2 * c1)) / (a1 * c2 + a2 * c1) := by
   simp only [hQs, p1, p2, q1, q2, ← mul_pow]
   rw [sqrt_sq (by positivity), sqrt_sq (by positivity)]
  have eEx : E x = p μ x - p ν x := rfl
  have eFx : F x = q μ x - q ν x := rfl
  have eUx : U x = Um α μ x - Um α ν x := rfl
  rw [eUx, v μ P i1μ sqμ iaμ ibμ, v ν Q i1ν sqν iaν ibν, eEx, eFx, eW]
  simp only [hS, eQ, p1, p2, q1, q2]
  have : a1 * c2 + a2 * c1 ≠ 0 := by positivity
  field_simp
  ring
 set w0 := sqrt (Mom μ (1 + β) * Mom ν (1 + β)) with hw0
 have D0 := Dst_pos hb h0 h1 h3
 have ed : ∀ x, exp x ^ (α - β) = exp (d * x) := fun x => by
  rw [← exp_mul, mul_comm]
 have eq' : ∀ (η : Measure ℝ) (x : ℝ), exp ((1 - α) * x) * q η x
   = exp x ^ (-α) * Tr η β (exp x) := by
  intro η x
  have e : exp ((1 - α) * x) = exp x ^ (-α) * exp x := by
   rw [← exp_mul, ← exp_add]; congr 1; ring
  simp only [hq]
  rw [e, mul_assoc, mul_div_cancel₀ _ (exp_pos x).ne']
 obtain ⟨ψ, Wr, cases⟩ : ∃ ψ : ℝ → ℝ, (∀ x, (W x - w0) ^ 2 ≤ ψ x * (W x * exp (d * x))) ∧
   ((0 ≤ α ∧ Gamma (2 - α) * kst α ≤ K1 α ∧ 0 ≤ Fa α ∧ ∃ R, (∀ x, ψ x = R) ∧ ∀ x,
     K1 α + (1 - α ^ 2) ^ 2 * R / (4 * Gamma (2 - α) * Dst α β) + Fa α * (l x / (2 - l x))
      < Gamma (2 - α) / S x) ∨
    (α < 0 ∧ ∃ θ, (∀ x, ψ x = θ / S x) ∧ θ * (1 - α ^ 2) ^ 2 < 4 * Gamma (2 - α) * Dst α β)) := by
  rcases le_or_gt 0 α with ha0 | ha0
  swap
  ·refine ⟨fun x => 137 / 250 / S x, fun x => ?_, Or.inr ⟨ha0, _, fun _ => rfl, scalar_neg hb ha0 h3⟩⟩
   have s0 := exp_pos x
   have h := ratio_neg hb ha0 h3 P Q hμ hν s0
   rw [ed] at h
   have le : S x ≤ exp x ^ (-α) * max (Tr μ β (exp x)) (Tr ν β (exp x)) := by
    have c0 := (rpow_pos_of_pos s0 (-α)).le
    refine (mul_le_mul_of_nonneg_left (Qle x) (exp_pos _).le).trans_eq ?_
    rw [mul_max_of_nonneg _ _ (exp_pos _).le, mul_max_of_nonneg _ _ c0, eq', eq']
   rw [div_mul_eq_mul_div, le_div_iff₀ (S0 x)]
   exact (mul_le_mul_of_nonneg_left le (sq_nonneg _)).trans h
  refine ⟨fun _ => Rp α β, fun x => ?_, Or.inl ⟨ha0, K0_le ha0 h1, Fa_nonneg ha0 h1, _, fun _ => rfl,
   fun x => ?_⟩⟩
  ·have h := ratio_pos hb h0 ha0 h1 h3 P Q hμ hν (exp_pos x)
   rwa [ed] at h
  obtain ⟨Z, _, hD, key⟩ := scalar_pos hb h0 ha0 h1 h3
  have s0 := exp_pos x
  have Sle : ∀ η : Measure ℝ, WP α β η → Mom η (1 + α) = 1 → Integrable (fun x => x) η →
    Integrable (fun x => x ^ 2) η → Integrable (fun x => x ^ (1 + α)) η →
    Integrable (fun x => x ^ (1 + β)) η → Qs x ≤ q η x →
    S x ≤ Z ∧ S x ≤ (6 * hd β η (exp x)) ^ (1 - α)
     * (1 - hd β η (exp x)) ^ (1 - 2 * (1 - α)) / 2 := by
   intro η R hη j1 j2 ja jb le
   have m := (mul_le_mul_of_nonneg_left le (exp_pos ((1 - α) * x)).le).trans_eq (eq' η x)
   have B := B_le R s0 hD (transform_eq R j1 j2 ja jb s0) ja j1
   have b := mul_le_mul_of_nonneg_left B (rpow_pos_of_pos s0 (-α)).le
   have e : exp x ^ (-α) * (Z * exp x ^ α) = Z := by
    rw [rpow_neg s0.le, mul_left_comm,
     inv_mul_cancel₀ (rpow_pos_of_pos s0 α).ne', mul_one]
   exact ⟨m.trans (b.trans_eq e), m.trans (lower_factor_bound hb h0 h1 h3 R hη s0)⟩
  obtain ⟨⟨a1, a2⟩, a3, a4, _⟩ := sb μ P hμ x
  obtain ⟨⟨b1, b2⟩, b3, b4, _⟩ := sb ν Q hν x
  rcases le_total (q ν x) (q μ x) with c | c
  ·obtain ⟨z1, z2⟩ := Sle μ P hμ i1μ sqμ iaμ ibμ ((Qle x).trans_eq (max_eq_left c))
   exact key (S x) _ _ _ _ (S0 x) z1 a1 a2 b1 b2 z2
    (two_profile_h hb h0 h1 h3 P Q hμ hν s0) a3 a4 b3 b4
  ·obtain ⟨z1, z2⟩ := Sle ν Q hν i1ν sqν iaν ibν ((Qle x).trans_eq (max_eq_right c))
   have h := key (S x) _ _ _ _ (S0 x) z1 b1 b2 a1 a2 z2
    (two_profile_h hb h0 h1 h3 Q P hν hμ s0) b3 b4 a3 a4
   rwa [add_comm (lg ν x)] at h
 have U_zero : ∀ x, U x = 0 := en_core (C := C) (W := W) (l := l) (S := S) (E := E) (F := F) (V := V)
  (ψ := ψ) (w0 := w0) (m := m) (κ := κ) (ρ := ρ) (a := a) hb h0 h1 h3 D0 a0 a1 σ0 m0 mκ κ1 κρ BU U0
  Wp dW l0 l1 Wb S0 eV eE eF pt Wr cases
 have pp : ∀ x, p μ x = p ν x := by
  intro x
  have h := eE x
  have U' : U = fun _ => 0 := funext U_zero
  rw [U'] at h
  simp only [mul_zero, integral_zero, Kc, add_zero] at h
  exact sub_eq_zero.1 h
 have := P.sfin
 have := Q.sfin
 refine tr_injective P.pos Q.pos iaμ iaν fun s hs => ?_
 have h := pp (log s)
 simp only [hp, exp_log hs] at h
 exact (div_left_inj' hs.ne').1 h
theorem L_matched {α β : ℝ} (hb : -1 < β) (h0 : β ≤ 0) (h1 : α < 1) (h3 : 1 / 2 < α - β)
  {μ ν : Measure ℝ} (P : WP α β μ) (Q : WP α β ν) (h : Mom μ (1 + α) = Mom ν (1 + α)) : μ = ν := by
 set m := Mom μ (1 + α) with hm
 have m0 : 0 < m := mom_pos P (en_int hb h0 h1 h3 P (Or.inr (by linarith)) (by linarith))
 have β1 : (0:ℝ) < 1 - β := by linarith
 set c := m ^ (1 - β)⁻¹ with hc
 have c0 : 0 < c := rpow_pos_of_pos m0 _
 have one : ∀ ρ : Measure ℝ, WP α β ρ → Mom ρ (1 + α) = m → Mom (dil α β c ρ) (1 + α) = 1 := by
  intro ρ R e
  rw [dil_mom c0 R, e, show α + β - (1 + α) = -(1 - β) by ring, rpow_neg c0.le, hc,
   rpow_inv_rpow m0.le β1.ne', inv_mul_cancel₀ m0.ne']
 have main : dil α β c μ = dil α β c ν :=
  en_unit hb h0 h1 h3 (dil_wp c0 P) (dil_wp c0 Q) (one μ P rfl) (one ν Q h.symm)
 have undo : ∀ ρ : Measure ℝ, dil α β c⁻¹ (dil α β c ρ) = ρ := by
  intro ρ
  unfold dil
  have m1 : Measurable (fun x : ℝ => x / c) := by fun_prop
  have m2 : Measurable (fun x : ℝ => x / c⁻¹) := by fun_prop
  have e : (fun x : ℝ => x / c⁻¹) ∘ (fun x => x / c) = id := by
   funext x
   simp only [Function.comp, id, div_inv_eq_mul]
   exact div_mul_cancel₀ x c0.ne'
  rw [Measure.map_smul, Measure.map_map m2 m1, e, Measure.map_id, smul_smul,
   ← ENNReal.ofReal_mul (rpow_nonneg (inv_nonneg.2 c0.le) _),
   ← mul_rpow (inv_nonneg.2 c0.le) c0.le, inv_mul_cancel₀ c0.ne', one_rpow,
   ENNReal.ofReal_one, one_smul]
 rw [← undo μ, main, undo ν]
end
end Smol1
end
section
open MeasureTheory Set Filter
open scoped ENNReal
namespace Smol1
open Bio.smoluchowski_self_similar_uniqueness
theorem combined {α β : ℝ} (hb : -1 < β) (hab : β ≤ α) (ha : α < 1) (hs : α + β < 1) (hc : β ≤ 0 ∨ α = β) :
  UniqueAt α β := by
 by_cases h0 : β ≤ 0
 ·have int : ∀ p, p ≤ 2 → α ≤ p → ∀ ν, WP α β ν → Integrable (fun x => x ^ p) ν := by
   intro p p2 p3 ν P
   rcases h0.lt_or_eq with h | rfl
   ·exact moments_neg hb h hab ha P p2
   ·exact moments_zero hab ha P p3 p2
  by_cases d : α - β ≤ 1 / 2
  ·exact unique_of_matched hs (by linarith) (int (1 + β) (by linarith) (by linarith))
    fun μ ν P Q e => P_matched hb h0 hab d P Q e
  ·exact unique_of_matched hs (by linarith) (int (1 + α) (by linarith) (by linarith))
    fun μ ν P Q e => L_matched hb h0 ha (not_le.1 d) P Q e
 ·obtain rfl := hc.resolve_left h0
  exact unique_of_matched hs (by linarith)
   (fun ν P => moments_pos (not_le.1 h0) le_rfl hs P (by linarith) (by linarith))
   fun μ ν P Q e => D_matched (not_le.1 h0) (by linarith) P Q e
theorem piece1 : H1 := fun α β hb hab ha h0 _ => combined hb hab ha (by linarith) (.inl h0)
theorem piece2 : H2 := fun α h0 h1 => combined (by linarith) le_rfl (by linarith) (by linarith) (.inr rfl)
theorem piece3 : H3 := fun α β hb h0 h ha => combined hb (by linarith) ha (by linarith) (.inl h0.le)
theorem combined_statement : ∀ α β M : ℝ, -1 < β → β ≤ α → α < 1 → α + β < 1 → (β ≤ 0 ∨ α = β) → 0 < M →
  ∀ φ ψ : ℝ → ℝ, IsProfile (kernel α β) (α + β) M φ → IsProfile (kernel α β) (α + β) M ψ →
   φ =ᵐ[volume.restrict (Ioi 0)] ψ :=
 fun _ _ M a b c d h m => combined a b c d h M m
end Smol1
end

open MeasureTheory Set Bio.smoluchowski_self_similar_uniqueness

lemma unique_nonpos_or_diag (α β M : ℝ) (hβ : -1 < β) (hle : β ≤ α) (hα : α < 1) (hsum : α + β < 1) (hc : β ≤ 0 ∨ α = β) (hM : 0 < M) (φ ψ : ℝ → ℝ) (h1 : IsProfile (kernel α β) (α + β) M φ) (h2 : IsProfile (kernel α β) (α + β) M ψ) : φ =ᵐ[volume.restrict (Ioi 0)] ψ :=
  Smol1.combined_statement α β M hβ hle hα hsum hc hM φ ψ h1 h2

#print axioms unique_nonpos_or_diag
