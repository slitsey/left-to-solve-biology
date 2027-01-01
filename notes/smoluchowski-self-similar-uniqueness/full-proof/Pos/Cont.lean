import Mathlib
open Function Set Filter Topology
namespace Smol1

lemma cp_inj {V Y : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup Y] [NormedSpace ℝ Y] {k : ℕ} {S : V →L[ℝ] Y} {J : (Fin k → ℝ) →L[ℝ] Y} (hS : Injective S) :
    Injective (S.coprod J) ↔ Injective (S.range.mkQ ∘ₗ J.toLinearMap) := by
  constructor
  · intro h; rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro c hc
    obtain ⟨v, hv⟩ : J c ∈ S.range := by simpa using hc
    have : S.coprod J (-v, c) = S.coprod J 0 := by simp [← hv]
    simpa using congrArg Prod.snd (h this)
  · intro h; refine (injective_iff_map_eq_zero _).2 fun ⟨v, c⟩ hc => ?_
    simp only [ContinuousLinearMap.coprod_apply] at hc
    have c0 : c = 0 := h (by
      have : J c ∈ S.range := ⟨-v, by simp [eq_neg_of_add_eq_zero_left hc]⟩
      simpa using this)
    subst c0; simp only [map_zero, add_zero] at hc
    simp [hS (hc.trans (map_zero S).symm)]
lemma cp_sur {V Y : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup Y] [NormedSpace ℝ Y] {k : ℕ} {S : V →L[ℝ] Y} {J : (Fin k → ℝ) →L[ℝ] Y} :
    Surjective (S.coprod J) ↔ Surjective (S.range.mkQ ∘ₗ J.toLinearMap) := by
  constructor
  · intro h z; obtain ⟨y, rfl⟩ := S.range.mkQ_surjective z
    obtain ⟨⟨v, c⟩, rfl⟩ := h y
    exact ⟨c, by simp⟩
  · intro h y; obtain ⟨c, hc⟩ := h (S.range.mkQ y)
    have : y - J c ∈ S.range := by
      rw [← Submodule.Quotient.mk_eq_zero, Submodule.Quotient.mk_sub, sub_eq_zero]; simpa using hc.symm
    obtain ⟨v, hv⟩ := this
    exact ⟨(v, c), by rw [ContinuousLinearMap.coprod_apply, show S v = y - J c from hv]; abel⟩
lemma lift {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y] {k : ℕ} (R : Submodule ℝ Y) (L : (Fin k → ℝ) →ₗ[ℝ] Y ⧸ R) :
    ∃ J : (Fin k → ℝ) →L[ℝ] Y, R.mkQ ∘ₗ J.toLinearMap = L := by
  obtain ⟨g, hg⟩ := Module.projective_lifting_property R.mkQ L R.mkQ_surjective
  exact ⟨g.toContinuousLinearMap, by simpa using hg⟩

/-- Along a norm-continuous path of operators bounded below, the codimension of the range stays constant. -/
theorem codim_const {V Y : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [CompleteSpace V] [CompleteSpace Y] {k : ℕ} {S : unitInterval → V →L[ℝ] Y} (hc : Continuous S) {δ : ℝ} (δ0 : 0 < δ)
    (hb : ∀ s v, δ * ‖v‖ ≤ ‖S s v‖) (h0 : ∃ J : (Fin k → ℝ) →L[ℝ] Y, Bijective ((S 0).coprod J)) (s) :
    ∃ J : (Fin k → ℝ) →L[ℝ] Y, Bijective ((S s).coprod J) := by
  have hi : ∀ s, Injective (S s) := fun s => (injective_iff_map_eq_zero _).2 fun v h => by
    have := hb s v; rw [h, norm_zero] at this
    exact norm_le_zero_iff.1 (nonpos_of_mul_nonpos_right this δ0)
  have cl : ∀ s, IsClosed ((S s).range : Set Y) := fun s => by
    have : AntilipschitzWith (Real.toNNReal δ⁻¹) (S s) := (S s).antilipschitz_of_bound fun v => by
      rw [Real.coe_toNNReal _ (inv_pos.2 δ0).le, inv_mul_eq_div, le_div_iff₀ δ0]; linarith [hb s v]
    have := this.isClosed_range (S s).uniformContinuous
    rwa [LinearMap.coe_range]
  have cj : ∀ (j) (J : (Fin j → ℝ) →L[ℝ] Y), Continuous fun s => (S s).coprod J := fun j J => by
    have : (fun s => (S s).coprod J) = fun s => (S s).comp (.fst ℝ V (Fin j → ℝ)) + J.comp (.snd ℝ V _) := by
      ext s x <;> simp
    rw [this]; exact (hc.clm_comp continuous_const).add continuous_const
  have ob : ∀ (j) (J : (Fin j → ℝ) →L[ℝ] Y), IsOpen {s | Bijective ((S s).coprod J)} := fun j J => by
    have : {s | Bijective ((S s).coprod J)} = (fun s => (S s).coprod J) ⁻¹' range ((↑) : ((V × (Fin j → ℝ)) ≃L[ℝ] Y) → _) := by
      ext s; constructor
      · intro h; exact ⟨.ofBijective _ (LinearMap.ker_eq_bot.2 h.1) (LinearMap.range_eq_top.2 h.2), by ext <;> simp⟩
      · rintro ⟨e, he⟩; change Bijective ((S s).coprod J); rw [← show _ = (S s).coprod J from he]; exact e.bijective
    rw [this]; exact ContinuousLinearEquiv.isOpen.preimage (cj j J)
  have dim : ∀ s, (∃ J : (Fin k → ℝ) →L[ℝ] Y, Bijective ((S s).coprod J)) →
      Module.Finite ℝ (Y ⧸ (S s).range) ∧ Module.finrank ℝ (Y ⧸ (S s).range) = k := fun s ⟨J, h⟩ => by
    have e := LinearEquiv.ofBijective _ ⟨(cp_inj (hi s)).1 h.1, cp_sur.1 h.2⟩
    exact ⟨.equiv e, by rw [← e.finrank_eq]; simp⟩
  have : IsClopen {s | ∃ J : (Fin k → ℝ) →L[ℝ] Y, Bijective ((S s).coprod J)} := by
    refine ⟨isOpen_compl_iff.1 (isOpen_iff_mem_nhds.2 fun s hs => ?_), by
      simp only [ofPred_exists]; exact isOpen_iUnion fun J => ob k J⟩
    by_cases hf : Module.Finite ℝ (Y ⧸ (S s).range) ∧ Module.finrank ℝ (Y ⧸ (S s).range) ≤ k
    · obtain ⟨f, le⟩ := hf
      obtain ⟨j, hj⟩ : ∃ j, j = Module.finrank ℝ (Y ⧸ (S s).range) := ⟨_, rfl⟩
      have e : (Fin j → ℝ) ≃ₗ[ℝ] Y ⧸ (S s).range := LinearEquiv.ofFinrankEq _ _ (by simp [hj])
      obtain ⟨J, hJ⟩ := lift _ e.toLinearMap
      have b : Bijective ((S s).coprod J) := ⟨(cp_inj (hi s)).2 (hJ ▸ e.injective), cp_sur.2 (hJ ▸ e.surjective)⟩
      filter_upwards [(ob j J).mem_nhds b] with t ht hk
      have e' := LinearEquiv.ofBijective _ ⟨(cp_inj (hi t)).1 ht.1, cp_sur.1 ht.2⟩
      have : j = k := by rw [← (dim t hk).2, ← e'.finrank_eq]; simp
      subst this; exact hs ⟨J, b⟩
    · have r : ((k + 1 : ℕ) : Cardinal) ≤ Module.rank ℝ (Y ⧸ (S s).range) := by
        by_contra! h
        have f : Module.Finite ℝ (Y ⧸ (S s).range) := Module.rank_lt_aleph0_iff.1 (h.trans (Cardinal.natCast_lt_aleph0))
        rw [← Module.finrank_eq_rank, Nat.cast_lt] at h
        exact hf ⟨f, by omega⟩
      obtain ⟨b, hb'⟩ := (Module.le_rank_iff_exists_linearMap).1 r
      obtain ⟨J, hJ⟩ := lift _ b
      have i : Injective ((S s).coprod J) := (cp_inj (hi s)).2 (hJ ▸ hb')
      have ic : IsClosed (range ((S s).coprod J)) := by
        have : range ((S s).coprod J) = ((S s).range ⊔ J.range : Submodule ℝ Y) := by
          ext y; simp [Submodule.mem_sup]
        rw [this]; exact Submodule.isClosed_sup_finiteDimensional _ _ (cl s)
      obtain ⟨K, hK⟩ := ((S s).coprod J).antilipschitz_of_injective_of_isClosed_range i ic
      have K0 : (0:ℝ) < K + 1 := by positivity
      filter_upwards [Metric.ball_mem_nhds _ (inv_pos.2 K0) |> (cj _ J).continuousAt.preimage_mem_nhds] with t ht hk
      have it : Injective ((S t).coprod J) := (injective_iff_map_eq_zero _).2 fun x hx => by
        have a : ‖x‖ ≤ K * ‖(S s).coprod J x‖ := by simpa using hK.le_mul_dist x 0
        have b : ‖(S s).coprod J x‖ ≤ (K + 1 : ℝ)⁻¹ * ‖x‖ := by
          have := ((S t).coprod J - (S s).coprod J).le_opNorm x
          rw [sub_apply, hx, zero_sub, norm_neg] at this
          exact this.trans (by gcongr; exact (mem_ball_iff_norm.1 ht).le)
        by_contra h
        have p := norm_pos_iff.2 h
        rw [inv_mul_eq_div, le_div_iff₀ K0] at b
        nlinarith [norm_nonneg ((S s).coprod J x)]
      obtain ⟨f, e⟩ := dim t hk
      have := LinearMap.finrank_le_finrank_of_injective ((cp_inj (hi t)).1 it)
      simp [e] at this
  exact (this.eq_univ ⟨0, h0⟩ ▸ mem_univ s : s ∈ {s | _})
/-- Continuity method: bounded below on a closed subspace of finite codimension, bijective at 0 and injective at 1
gives bijective at 1. -/
theorem cont_method {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [CompleteSpace Y] {T : unitInterval → X →L[ℝ] Y}
    (hc : Continuous T) {X₀ : Submodule ℝ X} (cl : IsClosed (X₀ : Set X)) [Module.Finite ℝ (X ⧸ X₀)] {δ : ℝ} (δ0 : 0 < δ)
    (hb : ∀ s, ∀ x ∈ X₀, δ * ‖x‖ ≤ ‖T s x‖) (h0 : Bijective (T 0)) (h1 : Injective (T 1)) : Bijective (T 1) := by
  have : CompleteSpace X₀ := cl.completeSpace_coe
  obtain ⟨k, hk⟩ : ∃ k, k = Module.finrank ℝ (X ⧸ X₀) := ⟨_, rfl⟩
  have e : (Fin k → ℝ) ≃ₗ[ℝ] X ⧸ X₀ := LinearEquiv.ofFinrankEq _ _ (by simp [hk])
  obtain ⟨J, hJ⟩ := lift X₀ e.toLinearMap
  have r : X₀.subtypeL.range = X₀ := X₀.range_subtype
  have b : Bijective (X₀.subtypeL.coprod J) := by
    refine ⟨(cp_inj X₀.injective_subtype).2 ?_, cp_sur.2 ?_⟩ <;> rw [r, hJ]
    exacts [e.injective, e.surjective]
  have c : ∀ s, ((T s).comp X₀.subtypeL).coprod ((T s).comp J) = (T s).comp (X₀.subtypeL.coprod J) := fun s => by ext <;> simp
  have i : Injective ((T 1).comp X₀.subtypeL) := h1.comp X₀.injective_subtype
  obtain ⟨J', h'⟩ := codim_const (k := k) (S := fun s => (T s).comp X₀.subtypeL) (hc.clm_comp continuous_const) δ0 (fun s x => hb s x x.2)
    ⟨(T 0).comp J, by rw [c]; exact h0.comp b⟩ 1
  have q := LinearEquiv.ofBijective _ ⟨(cp_inj i).1 h'.1, cp_sur.1 h'.2⟩
  have a : Injective (((T 1).comp X₀.subtypeL).coprod ((T 1).comp J)) := by rw [c]; exact h1.comp b.1
  have := (cp_inj i).1 a
  have s : Surjective (((T 1).comp X₀.subtypeL).coprod ((T 1).comp J)) := cp_sur.2 (by
    have := (LinearMap.injective_iff_surjective (f := q.symm.toLinearMap ∘ₗ _)).1 (q.symm.injective.comp this)
    intro z; obtain ⟨w, hw⟩ := this (q.symm z); exact ⟨w, q.symm.injective hw⟩)
  rw [c] at s
  exact ⟨h1, fun y => let ⟨x, h⟩ := s y; ⟨_, h⟩⟩
end Smol1
