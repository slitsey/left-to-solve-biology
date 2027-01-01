import Mathlib
/-! The abstract continuation argument for a quadratic equation `G = B t G G`, `l t G = 1`. -/
open Set Filter Topology Metric
namespace Smol1
noncomputable section

/-- derivative of `H ↦ (H - B H H, l H - 1)` at `G` -/
def cT {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] (B : X →L[ℝ] X →L[ℝ] X) (l : X →L[ℝ] ℝ) (G : X) :
    X →L[ℝ] X × ℝ := (ContinuousLinearMap.id ℝ X - B G - B.flip G).prod l

def cSol {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] (B : X →L[ℝ] X →L[ℝ] X) (l : X →L[ℝ] ℝ)
    (good : X → Prop) (G : X) : Prop := good G ∧ G = B G G ∧ l G = 1

lemma cn_diff {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] (B : X →L[ℝ] X →L[ℝ] X) (l : X →L[ℝ] ℝ)
    (H K : X) : ((H - B H H, l H - 1) : X × ℝ) - (K - B K K, l K - 1) = cT B l ((2:ℝ)⁻¹ • (H + K)) (H - K) := by
  have e : B H H - B K K = B ((2:ℝ)⁻¹ • (H + K)) (H - K) + B (H - K) ((2:ℝ)⁻¹ • (H + K)) := by
    simp only [map_smul, map_add, map_sub, ContinuousLinearMap.smul_apply, ContinuousLinearMap.add_apply,
      ContinuousLinearMap.sub_apply]
    all_goals module
  unfold cT
  refine Prod.ext ?_ ?_
  · simp only [Prod.fst_sub, ContinuousLinearMap.prod_apply, ContinuousLinearMap.sub_apply,
      ContinuousLinearMap.id_apply, ContinuousLinearMap.flip_apply]
    rw [sub_sub (H - K), ← e]; abel
  · simp [map_sub]

lemma cn_bil_cont {T X : Type*} [TopologicalSpace T] [NormedAddCommGroup X] [NormedSpace ℝ X]
    (B : T → X →L[ℝ] X →L[ℝ] X) (hB : ∀ t0, ∃ d : T → ℝ, Tendsto d (𝓝 t0) (𝓝 0) ∧
      ∀ t F L, ‖B t F L - B t0 F L‖ ≤ d t * ‖F‖ * ‖L‖) :
    Continuous (fun p : T × X => B p.1 p.2) ∧ Continuous (fun p : T × X => (B p.1).flip p.2) := by
  constructor
  all_goals
    refine continuous_iff_continuousAt.2 fun ⟨t0, G⟩ => ?_
    obtain ⟨d, hd, h⟩ := hB t0
    have a : Tendsto (fun p : T × X => |d p.1| * ‖p.2‖) (𝓝 (t0, G)) (𝓝 (|0| * ‖G‖)) :=
      (hd.comp (continuous_fst.tendsto _)).abs.mul (continuous_snd.tendsto _).norm
  · have b : Tendsto (fun p : T × X => ‖B t0 p.2 - B t0 G‖) (𝓝 (t0, G)) (𝓝 0) :=
      tendsto_iff_norm_sub_tendsto_zero.1 (((B t0).continuous.comp continuous_snd).tendsto (t0, G))
    refine tendsto_iff_norm_sub_tendsto_zero.2 (squeeze_zero (fun _ => ContinuousLinearMap.opNorm_nonneg _)
      (g := fun p => |d p.1| * ‖p.2‖ + ‖B t0 p.2 - B t0 G‖) (fun p => ?_) (by simpa using a.add b))
    refine (norm_sub_le_norm_sub_add_norm_sub _ (B t0 p.2) _).trans (add_le_add ?_ le_rfl)
    refine ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg (abs_nonneg _) (norm_nonneg _)) fun L => ?_
    exact (h p.1 p.2 L).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_abs_self _) (norm_nonneg _)) (norm_nonneg _))
  · have b : Tendsto (fun p : T × X => ‖(B t0).flip p.2 - (B t0).flip G‖) (𝓝 (t0, G)) (𝓝 0) :=
      tendsto_iff_norm_sub_tendsto_zero.1 (((B t0).flip.continuous.comp continuous_snd).tendsto (t0, G))
    refine tendsto_iff_norm_sub_tendsto_zero.2 (squeeze_zero (fun _ => ContinuousLinearMap.opNorm_nonneg _)
      (g := fun p => |d p.1| * ‖p.2‖ + ‖(B t0).flip p.2 - (B t0).flip G‖) (fun p => ?_) (by simpa using a.add b))
    refine (norm_sub_le_norm_sub_add_norm_sub _ ((B t0).flip p.2) _).trans (add_le_add ?_ le_rfl)
    refine ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg (abs_nonneg _) (norm_nonneg _)) fun L => ?_
    refine (h p.1 L p.2).trans ?_
    rw [mul_right_comm]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_abs_self _) (norm_nonneg _)) (norm_nonneg _)

/-- local existence and uniqueness near a nondegenerate solution -/
lemma cn_local {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    (B : unitInterval → X →L[ℝ] X →L[ℝ] X) (l : unitInterval → X →L[ℝ] ℝ) (hB : ∀ t0, ∃ d : unitInterval → ℝ, Tendsto d (𝓝 t0) (𝓝 0) ∧
      ∀ t F L, ‖B t F L - B t0 F L‖ ≤ d t * ‖F‖ * ‖L‖) (hl : Continuous l)
    (t0 : unitInterval) (G : X) (e : G = B t0 G G) (m : l t0 G = 1) (bij : Function.Bijective (cT (B t0) (l t0) G)) :
    ∃ ρ > 0, ∀ ε > 0, ∀ᶠ t in 𝓝 t0,
      (∀ H ∈ closedBall G ρ, ∀ K ∈ closedBall G ρ, H = B t H H → l t H = 1 → K = B t K K → l t K = 1 → H = K) ∧
      ∃ H ∈ closedBall G ρ, H = B t H H ∧ l t H = 1 ∧ dist H G ≤ ε := by
  set T0 := cT (B t0) (l t0) G with hT0
  set E := ContinuousLinearEquiv.ofBijective T0 (LinearMap.ker_eq_bot.2 bij.1) (LinearMap.range_eq_top.2 bij.2) with hE
  set M : X × ℝ →L[ℝ] X := E.symm.toContinuousLinearMap with hM
  have MT : ∀ d, M (T0 d) = d := fun d => by
    have : E d = T0 d := by rw [hE]; rfl
    rw [← this]; exact E.symm_apply_apply d
  have Minj : ∀ y, M y = 0 → y = 0 := fun y hy => E.symm.injective (by rw [map_zero]; exact hy)
  have cont : Continuous (fun p : unitInterval × X => cT (B p.1) (l p.1) p.2) := by
    have c2 : Continuous (fun p : unitInterval × X => B p.1 p.2) := (cn_bil_cont B hB).1
    have c3 : Continuous (fun p : unitInterval × X => (B p.1).flip p.2) := (cn_bil_cont B hB).2
    have c4 : Continuous (fun p : unitInterval × X => (ContinuousLinearMap.id ℝ X - B p.1 p.2 - (B p.1).flip p.2,
        l p.1)) := ((continuous_const.sub c2).sub c3).prodMk (hl.comp continuous_fst)
    exact (ContinuousLinearMap.prodₗᵢ ℝ).continuous.comp c4
  have near : ∀ᶠ p in 𝓝 (t0, G), ‖M‖ * ‖T0 - cT (B p.1) (l p.1) p.2‖ < 1/2 := by
    have c : Continuous (fun p : unitInterval × X => ‖M‖ * ‖T0 - cT (B p.1) (l p.1) p.2‖) :=
      continuous_const.mul (continuous_const.sub cont).norm
    refine c.continuousAt.eventually_lt_const ?_
    simp [hT0]
  rw [nhds_prod_eq] at near
  obtain ⟨Pt, hPt, Px, hPx, hP⟩ := eventually_prod_iff.1 near
  obtain ⟨ρ, ρ0, hρ⟩ := nhds_basis_closedBall.eventually_iff.1 hPx
  refine ⟨ρ, ρ0, fun ε ε0 => ?_⟩
  set η := min ρ ε with hη
  have η0 : 0 < η := lt_min ρ0 ε0
  have res : ∀ᶠ t in 𝓝 t0, ‖M (G - B t G G, l t G - 1)‖ < η / 2 := by
    have c : Continuous (fun t => ‖M (G - B t G G, l t G - 1)‖) :=
      (M.continuous.comp ((continuous_const.sub (((cn_bil_cont B hB).1.comp (continuous_id.prodMk continuous_const)).clm_apply continuous_const)).prodMk
        ((hl.clm_apply continuous_const).sub continuous_const))).norm
    refine c.continuousAt.eventually_lt_const ?_
    have z : (G - B t0 G G, l t0 G - 1) = (0 : X × ℝ) :=
      Prod.ext (sub_eq_zero.2 e) (by simp [m])
    show ‖M (G - B t0 G G, l t0 G - 1)‖ < η / 2
    rw [z, map_zero, norm_zero]; positivity
  filter_upwards [hPt, res] with t ht rt
  set Φ : X → X := fun H => H - M (H - B t H H, l t H - 1) with hΦ
  have lip : ∀ H ∈ closedBall G ρ, ∀ K ∈ closedBall G ρ, dist (Φ H) (Φ K) ≤ 1/2 * dist H K := by
    intro H hH K hK
    have mid : (2:ℝ)⁻¹ • (H + K) ∈ closedBall G ρ := by
      have := (convex_closedBall G ρ) hH hK (a := (2:ℝ)⁻¹) (b := 2⁻¹) (by norm_num) (by norm_num) (by norm_num)
      rwa [← smul_add] at this
    have small := hP ht (hρ mid)
    have eq : Φ H - Φ K = M ((T0 - cT (B t) (l t) ((2:ℝ)⁻¹ • (H + K))) (H - K)) := by
      rw [ContinuousLinearMap.sub_apply, map_sub, MT, ← cn_diff (B t) (l t) H K,
        map_sub M (H - B t H H, l t H - 1)]
      simp only [hΦ]; abel
    rw [dist_eq_norm, dist_eq_norm, eq]
    refine (M.le_opNorm _).trans ?_
    refine (mul_le_mul_of_nonneg_left (ContinuousLinearMap.le_opNorm _ _) (norm_nonneg _)).trans ?_
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right small.le (norm_nonneg _)
  have fp : ∀ H, H = B t H H → l t H = 1 → Φ H = H := fun H h1 h2 => by
    simp only [hΦ]; rw [← h1, h2, sub_self, sub_self, Prod.mk_zero_zero, map_zero, sub_zero]
  have maps : ∀ r, η ≤ r → r ≤ ρ → MapsTo Φ (closedBall G r) (closedBall G r) := by
    intro r r1 r2 H hH
    have Gm : G ∈ closedBall G ρ := mem_closedBall_self ρ0.le
    have h1 := lip H (closedBall_subset_closedBall r2 hH) G Gm
    have h2 : dist (Φ G) G < η / 2 := by
      rw [dist_eq_norm]; simp only [hΦ]; rw [sub_sub_cancel_left, norm_neg]; exact rt
    rw [mem_closedBall] at hH ⊢
    linarith [dist_triangle (Φ H) (Φ G) G]
  refine ⟨fun H hH K hK h1 h2 k1 k2 => ?_, ?_⟩
  · have := lip H hH K hK
    rw [fp H h1 h2, fp K k1 k2] at this
    exact dist_le_zero.1 (by linarith [dist_nonneg (x := H) (y := K)])
  have ηρ : η ≤ ρ := min_le_left _ _
  have c : ContractingWith (1/2) ((maps η le_rfl ηρ).restrict Φ _ _) := by
    refine ⟨by rw [← NNReal.coe_lt_coe]; norm_num, LipschitzWith.of_dist_le_mul fun x y => ?_⟩
    have := lip x.1 (closedBall_subset_closedBall ηρ x.2) y.1 (closedBall_subset_closedBall ηρ y.2)
    simpa [Subtype.dist_eq, MapsTo.val_restrict_apply] using this
  obtain ⟨H, hH, fix, _⟩ := c.exists_fixedPoint' isClosed_closedBall.isComplete (maps η le_rfl ηρ)
    (mem_closedBall_self η0.le) (edist_ne_top _ _)
  have z : M (H - B t H H, l t H - 1) = 0 := by
    have : H - M (H - B t H H, l t H - 1) = H := fix
    exact sub_eq_self.1 this
  have z' := Prod.ext_iff.1 (Minj _ z)
  refine ⟨H, closedBall_subset_closedBall ηρ hH, sub_eq_zero.1 z'.1, sub_eq_zero.1 z'.2, ?_⟩
  exact (mem_closedBall.1 hH).trans (min_le_right _ _)

lemma cn_clm_tendsto {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
    [NormedSpace ℝ F] (Ts : ℕ → E →L[ℝ] F) (T : E →L[ℝ] F) (d : ℕ → ℝ) (d0 : ∀ n, 0 ≤ d n)
    (lim : Tendsto d atTop (𝓝 0)) (h : ∀ n x, ‖Ts n x - T x‖ ≤ d n * ‖x‖) : Tendsto Ts atTop (𝓝 T) := by
  have key : ∀ n, ‖Ts n - T‖ ≤ d n := fun n => ContinuousLinearMap.opNorm_le_bound _ (d0 n) fun x => h n x
  have U : Tendsto (fun n => ‖Ts n - T‖) atTop (𝓝 0) := squeeze_zero (fun _ => ContinuousLinearMap.opNorm_nonneg _) key lim
  exact tendsto_iff_norm_sub_tendsto_zero.2 U

theorem cn_abstract {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    (B : unitInterval → X →L[ℝ] X →L[ℝ] X) (l : unitInterval → X →L[ℝ] ℝ) (hB : ∀ t0, ∃ d : unitInterval → ℝ, Tendsto d (𝓝 t0) (𝓝 0) ∧
      ∀ t F L, ‖B t F L - B t0 F L‖ ≤ d t * ‖F‖ * ‖L‖) (hl : Continuous l)
    (good : X → Prop) (bij : ∀ t G, cSol (B t) (l t) good G → Function.Bijective (cT (B t) (l t) G))
    (cpt : ∀ (t : ℕ → unitInterval) t0 (G : ℕ → X), Tendsto t atTop (𝓝 t0) → (∀ n, cSol (B (t n)) (l (t n)) good (G n)) →
      ∃ (σ : ℕ → ℕ) (G0 : X), StrictMono σ ∧ cSol (B t0) (l t0) good G0 ∧ Tendsto (G ∘ σ) atTop (𝓝 G0))
    (stab : ∀ (t : ℕ → unitInterval) t0 (G : ℕ → X) G0, Tendsto t atTop (𝓝 t0) → cSol (B t0) (l t0) good G0 →
      Tendsto G atTop (𝓝 G0) → (∀ n, G n = B (t n) (G n) (G n) ∧ l (t n) (G n) = 1) → ∀ᶠ n in atTop, good (G n))
    (u : ∀ G K, cSol (B 0) (l 0) good G → cSol (B 0) (l 0) good K → G = K) :
    ∀ G K, cSol (B 1) (l 1) good G → cSol (B 1) (l 1) good K → G = K := by
  set Z : Set unitInterval := {t | ∃ G K, cSol (B t) (l t) good G ∧ cSol (B t) (l t) good K ∧ G ≠ K} with hZ
  have closed : IsClosed Z := by
    refine isSeqClosed_iff_isClosed.1 fun t t0 ht lim => ?_
    choose G K hG hK ne using ht
    obtain ⟨σ, G0, σm, s0, lG⟩ := cpt t t0 G lim hG
    have lim' : Tendsto (t ∘ σ) atTop (𝓝 t0) := lim.comp σm.tendsto_atTop
    obtain ⟨τ, K0, τm, k0, lK⟩ := cpt (t ∘ σ) t0 (K ∘ σ) lim' (fun n => hK _)
    have lG' : Tendsto (G ∘ σ ∘ τ) atTop (𝓝 G0) := lG.comp τm.tendsto_atTop
    refine ⟨G0, K0, s0, k0, fun eq => ?_⟩
    subst eq
    obtain ⟨ρ, ρ0, loc⟩ := cn_local B l hB hl t0 G0 s0.2.1 s0.2.2 (bij _ _ s0)
    have e1 := (lim'.comp τm.tendsto_atTop).eventually (loc 1 one_pos)
    have e2 := lG'.eventually (closedBall_mem_nhds G0 ρ0)
    have e3 := lK.eventually (closedBall_mem_nhds G0 ρ0)
    obtain ⟨n, ⟨⟨h1, _⟩, h2⟩, h3⟩ := ((e1.and e2).and e3).exists
    exact ne (σ (τ n)) (h1 _ h2 _ h3 (hG _).2.1 (hG _).2.2 (hK _).2.1 (hK _).2.2)
  have opn : IsOpen Z := by
    refine isOpen_iff_mem_nhds.2 fun t0 ht => ?_
    obtain ⟨G, K, sG, sK, ne⟩ := ht
    by_contra nb
    obtain ⟨t, lim, out⟩ := Filter.exists_seq_forall_of_frequently
      (show ∃ᶠ t in 𝓝 t0, t ∉ Z from fun h => nb (h.mono fun x hx => not_not.1 hx))
    have d0 : 0 < dist G K := dist_pos.2 ne
    have build : ∀ G0, cSol (B t0) (l t0) good G0 → ∀ᶠ n in atTop,
        ∃ H, cSol (B (t n)) (l (t n)) good H ∧ dist H G0 < dist G K / 2 := by
      intro G0 s0
      obtain ⟨ρ, ρ0, loc⟩ := cn_local B l hB hl t0 G0 s0.2.1 s0.2.2 (bij _ _ s0)
      have diag : ∃ J : ℕ → X, Tendsto J atTop (𝓝 G0) ∧ ∀ᶠ n in atTop, J n = B (t n) (J n) (J n) ∧ l (t n) (J n) = 1 := by
        classical
        set S : ℕ → Set X := fun n => {H | H = B (t n) H H ∧ l (t n) H = 1 ∧ H ∈ closedBall G0 ρ} with hS
        refine ⟨fun n => Classical.epsilon fun H => H ∈ S n, ?_, ?_⟩
        · refine Metric.tendsto_nhds.2 fun ε ε0 => ?_
          have ev := lim.eventually (loc (min (ε / 2) ρ) (lt_min (half_pos ε0) ρ0))
          refine ev.mono fun n h => ?_
          obtain ⟨H, hb, a, b, c⟩ := h.2
          have sp : (Classical.epsilon fun H => H ∈ S n) ∈ S n :=
            Classical.epsilon_spec (p := fun H => H ∈ S n) ⟨H, a, b, hb⟩
          rw [h.1 _ sp.2.2 H hb sp.1 sp.2.1 a b]
          linarith [c.trans (min_le_left _ _)]
        · refine (lim.eventually (loc ρ ρ0)).mono fun n h => ?_
          obtain ⟨H, hb, a, b, _⟩ := h.2
          have sp : (Classical.epsilon fun H => H ∈ S n) ∈ S n :=
            Classical.epsilon_spec (p := fun H => H ∈ S n) ⟨H, a, b, hb⟩
          exact ⟨sp.1, sp.2.1⟩
      obtain ⟨J, lJ, hJ⟩ := diag
      obtain ⟨N, hN⟩ := eventually_atTop.1 hJ
      have g := stab (fun n => t (n + N)) t0 (fun n => J (n + N)) G0 (lim.comp (tendsto_add_atTop_nat N)) s0
        (lJ.comp (tendsto_add_atTop_nat N)) (fun n => hN _ (Nat.le_add_left _ _))
      have g' : ∀ᶠ n in atTop, good (J n) := by
        obtain ⟨M, hM⟩ := eventually_atTop.1 g
        refine eventually_atTop.2 ⟨M + N, fun n hn => ?_⟩
        have := hM (n - N) (by omega)
        rwa [Nat.sub_add_cancel (by omega : N ≤ n)] at this
      have close := Metric.tendsto_nhds.1 lJ _ (half_pos d0)
      filter_upwards [hJ, g', close] with n a b c
      exact ⟨J n, ⟨b, a.1, a.2⟩, c⟩
    obtain ⟨n, ⟨H, sH, dH⟩, ⟨J, sJ, dJ⟩⟩ := ((build G sG).and (build K sK)).exists
    refine out n ⟨H, J, sH, sJ, fun e => ?_⟩
    rw [← e] at dJ
    linarith [dist_triangle_left G K H]
  intro G K sG sK
  by_contra ne
  have m : (1 : unitInterval) ∈ Z := ⟨G, K, sG, sK, ne⟩
  have un := IsClopen.eq_univ ⟨closed, opn⟩ ⟨1, m⟩
  have z : (0 : unitInterval) ∈ Z := un ▸ mem_univ _
  obtain ⟨G', K', a, b, c⟩ := z
  exact c (u G' K' a b)

end
end Smol1
