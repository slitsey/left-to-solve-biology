import Pos.LeftLimit1
/-! CONTINUATION-SHORT 1: equicontinuity of `B`, and the equation for a profile in log size. -/
open MeasureTheory Set Filter Topology Real Bio.smoluchowski_self_similar_uniqueness
open scoped ENNReal
namespace Smol1
noncomputable section

/-- exponents in a compact set lie in a box -/
lemma Kbox {K : Set (ℝ × ℝ)} (hK : IsCompact K) (ne : K.Nonempty)
    (h : ∀ q ∈ K, 0 < q.2 ∧ q.2 ≤ q.1 ∧ q.1 + q.2 < 1) :
    ∃ l u : ℝ, 0 < l ∧ l ≤ u ∧ u < 1 ∧ ∀ q ∈ K, l ≤ q.1 ∧ q.1 ≤ u ∧ l ≤ q.2 ∧ q.2 ≤ u := by
  obtain ⟨ql, qlK, hl⟩ := hK.exists_isMinOn ne continuous_snd.continuousOn
  obtain ⟨qu, quK, hu⟩ := hK.exists_isMaxOn ne continuous_fst.continuousOn
  have box : ∀ p ∈ K, ql.2 ≤ p.1 ∧ p.1 ≤ qu.1 ∧ ql.2 ≤ p.2 ∧ p.2 ≤ qu.1 := fun p hp => by
    have a : ql.2 ≤ p.2 := hl hp
    have b : p.1 ≤ qu.1 := hu hp
    have c := (h p hp).2.1
    exact ⟨by linarith, b, a, by linarith⟩
  exact ⟨ql.2, qu.1, (h ql qlK).1, (box _ qlK).2.2.1.trans (box _ qlK).2.2.2,
    by linarith [(h qu quK).1, (h qu quK).2.2], box⟩

/-- `B(1,1)` is bounded above and below on compact sets of exponents -/
lemma LB_one_bounds {K : Set (ℝ × ℝ)} (hK : IsCompact K) (ne : K.Nonempty)
    (h : ∀ q ∈ K, 0 < q.2 ∧ q.2 ≤ q.1 ∧ q.1 + q.2 < 1) :
    ∃ m M : ℝ, 0 < m ∧ ∀ q ∈ K, m ≤ LB q (fun _ => 1) 0 ∧ LB q (fun _ => 1) 0 ≤ M := by
  obtain ⟨l, u, l0, lu, u1, box⟩ := Kbox hK ne h
  have c : ContinuousOn (fun q => LB q (fun _ => (1:ℝ)) 0) K := by
    intro Q hQ
    refine tendsto_iff_seq_tendsto.2 fun x hx => ?_
    obtain ⟨hx1, hx2⟩ := tendsto_nhdsWithin_iff.1 hx
    obtain ⟨N, hN⟩ := eventually_atTop.1 hx2
    refine (tendsto_add_atTop_iff_nat N).1 ?_
    exact LB_tendsto (C := 1) l0 lu u1 (q := fun n => x (n + N)) (fun n => box _ (hN _ (by omega)))
      (hx1.comp (tendsto_add_atTop_nat N)) (f := fun _ _ => (1:ℝ))
      (fun _ => continuous_const) (fun _ _ => by simp) (fun _ => tendsto_const_nhds) 0
  obtain ⟨p, pK, hp⟩ := hK.exists_isMinOn ne c
  obtain ⟨r, rK, hr⟩ := hK.exists_isMaxOn ne c
  exact ⟨_, _, LB_one_pos (h p pK), fun q hq => ⟨hp hq, hr hq⟩⟩

lemma log_null {N : Set ℝ} (hN : volume N = 0) (v : ℝ) :
    volume {u : ℝ | 0 < u ∧ v + log u ∈ N} = 0 := by
  have d : DifferentiableOn ℝ (fun x => exp (x - v)) N := by fun_prop
  refine measure_mono_null ?_ (addHaar_image_eq_zero_of_differentiableOn_of_addHaar_eq_zero volume d hN)
  rintro u ⟨u0, hu⟩
  exact ⟨_, hu, by simp [exp_log u0]⟩

lemma ae_log {f g : ℝ → ℝ} (h : f =ᵐ[volume] g) (v : ℝ) :
    ∀ᵐ u : ℝ, 0 < u → f (v + log u) = g (v + log u) := by
  rw [ae_iff]
  refine measure_mono_null (fun u hu => ?_) (log_null (ae_iff.1 h) v)
  exact ⟨(Classical.not_imp.1 hu).1, (Classical.not_imp.1 hu).2⟩

lemma ae_LS {f g : ℝ → ℝ} (h : f =ᵐ[volume] g) (v : ℝ) :
    ∀ᵐ p ∂volume.restrict LS, f (v + log p.1) = g (v + log p.1) ∧ f (v + log p.2) = g (v + log p.2) := by
  have a := ae_log h v
  have p1 : ∀ᵐ p : ℝ × ℝ, 0 < p.1 → f (v + log p.1) = g (v + log p.1) :=
    Measure.quasiMeasurePreserving_fst.ae a
  have p2 : ∀ᵐ p : ℝ × ℝ, 0 < p.2 → f (v + log p.2) = g (v + log p.2) :=
    Measure.quasiMeasurePreserving_snd.ae a
  rw [ae_restrict_iff' LS_meas]
  filter_upwards [p1, p2] with p a b hp
  exact ⟨a (LS_pos hp).1, b (LS_pos hp).2⟩

lemma LB_congr {f g : ℝ → ℝ} (h : f =ᵐ[volume] g) (q : ℝ × ℝ) (v : ℝ) : LB q f v = LB q g v := by
  refine integral_congr_ae ?_
  filter_upwards [ae_LS h v] with p hp
  rw [hp.1, hp.2]

lemma LB_int {q : ℝ × ℝ} (h : 0 < q.2 ∧ q.2 ≤ q.1 ∧ q.1 + q.2 < 1) {f : ℝ → ℝ} (m : Measurable f) {C : ℝ}
    (bf : ∀ x, |f x| ≤ C) (v : ℝ) :
    IntegrableOn (fun p => Lwt q p * (f (v + log p.1) * f (v + log p.2))) LS := by
  have C0 : 0 ≤ C := (abs_nonneg _).trans (bf 0)
  refine Integrable.mul_bdd (c := C * C) (Lwt_int h)
    (Measurable.aestronglyMeasurable (by fun_prop)) (ae_of_all _ fun p => ?_)
  rw [norm_mul]
  exact mul_le_mul (bf _) (bf _) (norm_nonneg _) C0

end
end Smol1
