import Mathlib
/-! Continuation for a quadratic equation `G = B t G G`, `l t G = 1` over an interval of parameters. -/
open Set Filter Topology Metric
open scoped NNReal
namespace Smol1
noncomputable section

/-- the equation is `qmap B l G = (0, 1)` -/
def qmap {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] (B : X →L[ℝ] X →L[ℝ] X) (l : X →L[ℝ] ℝ) (G : X) : X × ℝ :=
  (G - B G G, l G)
/-- its derivative at `G` -/
def cT {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] (B : X →L[ℝ] X →L[ℝ] X) (l : X →L[ℝ] ℝ) (G : X) :
    X →L[ℝ] X × ℝ := (ContinuousLinearMap.id ℝ X - (B G + B.flip G)).prod l

lemma cn_diff {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] (B : X →L[ℝ] X →L[ℝ] X) (l : X →L[ℝ] ℝ) (H K : X) :
    qmap B l H - qmap B l K = cT B l ((2:ℝ)⁻¹ • (H + K)) (H - K) := by
  refine Prod.ext ?_ (map_sub l H K).symm
  show H - B H H - (K - B K K) = (H - K) - (B ((2:ℝ)⁻¹ • (H + K)) (H - K) + B (H - K) ((2:ℝ)⁻¹ • (H + K)))
  simp only [map_smul, map_add, map_sub, ContinuousLinearMap.smul_apply, ContinuousLinearMap.add_apply,
    ContinuousLinearMap.sub_apply]
  module

/-- continuous dependence of the bilinear map on the parameter -/
def BCt {I X : Type*} [TopologicalSpace I] [NormedAddCommGroup X] [NormedSpace ℝ X] (B : I → X →L[ℝ] X →L[ℝ] X) : Prop := Continuous B

lemma clm_lim {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y] {T : ℕ → X →L[ℝ] Y}
    {T₀ : X →L[ℝ] Y} {d : ℕ → ℝ} (d0 : ∀ n, 0 ≤ d n) (td : Tendsto d atTop (𝓝 0)) (h : ∀ n x, ‖T n x - T₀ x‖ ≤ d n * ‖x‖) :
    Tendsto T atTop (𝓝 T₀) :=
  tendsto_iff_norm_sub_tendsto_zero.2 (squeeze_zero (fun _ => norm_nonneg _)
    (fun n => ContinuousLinearMap.opNorm_le_bound _ (d0 n) (h n)) td)

lemma BCt.of_seq {I X : Type*} [TopologicalSpace I] [FirstCountableTopology I] [NormedAddCommGroup X] [NormedSpace ℝ X]
    {B : I → X →L[ℝ] X →L[ℝ] X} (h : ∀ (t : ℕ → I) (t₀ : I), Tendsto t atTop (𝓝 t₀) → ∃ d : ℕ → ℝ, (∀ n, 0 ≤ d n) ∧
      Tendsto d atTop (𝓝 0) ∧ ∀ n F L, ‖B (t n) F L - B t₀ F L‖ ≤ d n * ‖F‖ * ‖L‖) : BCt B :=
  continuous_iff_seqContinuous.2 fun t t₀ ht => by
    obtain ⟨d, d0, td, b⟩ := h t t₀ ht
    exact clm_lim d0 td fun n F => ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg (d0 n) (norm_nonneg _)) (b n F)

lemma BCt.qmap {I X : Type*} [TopologicalSpace I] [NormedAddCommGroup X] [NormedSpace ℝ X] {B : I → X →L[ℝ] X →L[ℝ] X}
    {l : I → X →L[ℝ] ℝ} (hB : BCt B) (hl : Continuous l) : Continuous fun p : I × X => Smol1.qmap (B p.1) (l p.1) p.2 :=
  have c : Continuous fun p : I × X => B p.1 := Continuous.comp hB continuous_fst
  (continuous_snd.sub ((c.clm_apply continuous_snd).clm_apply continuous_snd)).prodMk ((hl.comp continuous_fst).clm_apply continuous_snd)

/-- local uniqueness and persistence of a nondegenerate solution -/
lemma cn_local {I X : Type*} [TopologicalSpace I] [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    {B : I → X →L[ℝ] X →L[ℝ] X} {l : I → X →L[ℝ] ℝ} (hB : BCt B) (hl : Continuous l) {t₀ : I} {G : X}
    (bij : Function.Bijective (cT (B t₀) (l t₀) G)) :
    ∃ ρ > 0, (∀ᶠ t in 𝓝 t₀, InjOn (qmap (B t) (l t)) (closedBall G ρ)) ∧
      ∀ ε > 0, ∀ᶠ t in 𝓝 t₀, ∃ H ∈ closedBall G ε, qmap (B t) (l t) H = qmap (B t₀) (l t₀) G := by
  set E := ContinuousLinearEquiv.ofBijective (cT (B t₀) (l t₀) G) (LinearMap.ker_eq_bot.2 bij.1)
    (LinearMap.range_eq_top.2 bij.2)
  have : Nontrivial X := E.symm.injective.nontrivial
  set N := ‖(E.symm : X × ℝ →L[ℝ] X)‖₊ with hN
  have N0 : 0 < N := E.nnnorm_symm_pos
  have half : N⁻¹ / 2 < N⁻¹ := NNReal.half_lt_self (inv_pos.2 N0).ne'
  have cont : Continuous fun p : I × X => cT (B p.1) (l p.1) p.2 := by
    have c : Continuous fun p : I × X => B p.1 := Continuous.comp hB continuous_fst
    exact (ContinuousLinearMap.prodₗᵢ ℝ).continuous.comp ((continuous_const.sub ((c.clm_apply continuous_snd).add
      (((ContinuousLinearMap.flipₗᵢ ℝ X X X).continuous.comp c).clm_apply continuous_snd))).prodMk (hl.comp continuous_fst))
  have near : ∀ᶠ p in 𝓝 (t₀, G), ‖cT (B p.1) (l p.1) p.2 - cT (B t₀) (l t₀) G‖ < ((N⁻¹ / 2 : ℝ≥0) : ℝ) := by
    refine (cont.sub continuous_const).norm.continuousAt.eventually_lt_const ?_
    show ‖cT (B t₀) (l t₀) G - cT (B t₀) (l t₀) G‖ < _
    rw [sub_self, norm_zero]
    exact_mod_cast half_pos (inv_pos.2 N0)
  rw [nhds_prod_eq] at near
  obtain ⟨P, hP, Q, hQ, h⟩ := eventually_prod_iff.1 near
  obtain ⟨ρ, ρ0, hρ⟩ := nhds_basis_closedBall.eventually_iff.1 hQ
  have ap : ∀ t, P t → ApproximatesLinearOn (qmap (B t) (l t)) (E : X →L[ℝ] X × ℝ) (closedBall G ρ) (N⁻¹ / 2) := by
    intro t ht x hx y hy
    have mid : (2:ℝ)⁻¹ • (x + y) ∈ closedBall G ρ := by
      have := (convex_closedBall G ρ) hx hy (a := (2:ℝ)⁻¹) (b := 2⁻¹) (by norm_num) (by norm_num) (by norm_num)
      rwa [← smul_add] at this
    rw [cn_diff]
    exact (ContinuousLinearMap.le_opNorm (cT (B t) (l t) ((2:ℝ)⁻¹ • (x + y)) - cT (B t₀) (l t₀) G) (x - y)).trans
      (mul_le_mul_of_nonneg_right (h ht (hρ mid)).le (norm_nonneg _))
  refine ⟨ρ, ρ0, hP.mono fun t ht => (ap t ht).injOn (.inr half), fun ε ε0 => ?_⟩
  have r0 : 0 < min ρ ε := lt_min ρ0 ε0
  have s0 : 0 < ((N:ℝ)⁻¹ - ((N⁻¹ / 2 : ℝ≥0) : ℝ)) * min ρ ε := mul_pos (sub_pos.2 (by exact_mod_cast half)) r0
  have c1 : Continuous fun t => qmap (B t) (l t) G := (hB.qmap hl).comp (continuous_id.prodMk continuous_const)
  filter_upwards [hP, c1.continuousAt.eventually (closedBall_mem_nhds _ s0)] with t ht h1
  obtain ⟨H, hH, e⟩ := (ap t ht).surjOn_closedBall_of_nonlinearRightInverse E.toNonlinearRightInverse r0.le
    (closedBall_subset_closedBall (min_le_left _ _)) (mem_closedBall_comm.1 h1)
  exact ⟨H, closedBall_subset_closedBall (min_le_right _ _) hH, e⟩

/-- if the solutions in `S` form a compact set, are nondegenerate, and nearby solutions are again in `S`, then uniqueness
at one end gives uniqueness at the other -/
theorem cn_abstract {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    {B : unitInterval → X →L[ℝ] X →L[ℝ] X} {l : unitInterval → X →L[ℝ] ℝ} (hB : BCt B) (hl : Continuous l)
    {S : unitInterval → X → Prop} (sol : ∀ t G, S t G → qmap (B t) (l t) G = (0, 1))
    (bij : ∀ t G, S t G → Function.Bijective (cT (B t) (l t) G))
    (cpt : IsSeqCompact {p : unitInterval × X | S p.1 p.2})
    (stab : ∀ t₀ G₀, S t₀ G₀ → ∀ᶠ p in 𝓝 (t₀, G₀), qmap (B p.1) (l p.1) p.2 = (0, 1) → S p.1 p.2)
    (u : ∀ G K, S 0 G → S 0 K → G = K) : ∀ G K, S 1 G → S 1 K → G = K := by
  set Z : Set unitInterval := {t | ∃ G K, S t G ∧ S t K ∧ G ≠ K} with hZ
  have closed : IsClosed Z := by
    refine isSeqClosed_iff_isClosed.1 fun t t₀ ht lim => ?_
    choose G K hG hK ne using ht
    obtain ⟨⟨s, G₀⟩, s0, σ, σm, l1⟩ := cpt (x := fun n => (t n, G n)) hG
    obtain rfl : s = t₀ := tendsto_nhds_unique ((continuous_fst.tendsto _).comp l1) (lim.comp σm.tendsto_atTop)
    obtain ⟨⟨s', K₀⟩, k0, τ, τm, l2⟩ := cpt (x := fun n => (t (σ n), K (σ n))) fun n => hK _
    have lt := (lim.comp σm.tendsto_atTop).comp τm.tendsto_atTop
    obtain rfl : s' = s := tendsto_nhds_unique ((continuous_fst.tendsto _).comp l2) lt
    refine ⟨G₀, K₀, s0, k0, fun eq => ?_⟩
    obtain rfl : G₀ = K₀ := eq
    obtain ⟨ρ, ρ0, inj, _⟩ := cn_local hB hl (bij _ _ s0)
    obtain ⟨n, ⟨h1, h2⟩, h3⟩ := ((lt.eventually inj).and ((((continuous_snd.tendsto _).comp l1).comp
      τm.tendsto_atTop).eventually (closedBall_mem_nhds _ ρ0))).and
      (((continuous_snd.tendsto _).comp l2).eventually (closedBall_mem_nhds _ ρ0)) |>.exists
    exact ne _ (h1 h2 h3 ((sol _ _ (hG _)).trans (sol _ _ (hK _)).symm))
  have near : ∀ t₀ G₀, S t₀ G₀ → ∀ U ∈ 𝓝 G₀, ∀ᶠ t in 𝓝 t₀, ∃ H ∈ U, S t H := by
    intro t₀ G₀ s0 U hU
    have st := stab _ _ s0
    rw [nhds_prod_eq] at st
    obtain ⟨P, hP, Q, hQ, h⟩ := eventually_prod_iff.1 st
    obtain ⟨ε, ε0, hε⟩ := nhds_basis_closedBall.mem_iff.1 (inter_mem hU hQ)
    obtain ⟨_, _, _, ex⟩ := cn_local hB hl (bij _ _ s0)
    filter_upwards [hP, ex ε ε0] with t ht ⟨H, hH, e⟩
    exact ⟨H, (hε hH).1, h ht (hε hH).2 (e.trans (sol _ _ s0))⟩
  have opn : IsOpen Z := by
    refine isOpen_iff_mem_nhds.2 fun t₀ ⟨G, K, sG, sK, ne⟩ => ?_
    obtain ⟨U, V, hU, hV, d⟩ := t2_separation_nhds ne
    filter_upwards [near _ _ sG U hU, near _ _ sK V hV] with t ⟨H, h1, h2⟩ ⟨J, h3, h4⟩
    exact ⟨H, J, h2, h4, fun e => disjoint_left.1 d h1 (e ▸ h3)⟩
  intro G K sG sK
  by_contra ne
  have un := IsClopen.eq_univ ⟨closed, opn⟩ ⟨1, G, K, sG, sK, ne⟩
  obtain ⟨G', K', a, b, c⟩ := (un ▸ mem_univ 0 : (0 : unitInterval) ∈ Z)
  exact c (u G' K' a b)

end
end Smol1
