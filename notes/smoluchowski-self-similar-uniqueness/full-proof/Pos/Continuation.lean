import Pos.inf1_Hom
/-! Continuation in the exponents. -/
open MeasureTheory Set Filter Topology Real Bio.smoluchowski_self_similar_uniqueness
open scoped BoundedContinuousFunction ENNReal
namespace Smol1
noncomputable section

/-! ### compactness of the solutions -/
/-- convergence in norm, tested along points which converge in `[-∞, ∞]` -/
lemma to_zero {D : ℕ → ℝ →ᵇ ℝ} (H : ∀ (σ : ℕ → ℕ) (V : ℕ → ℝ), StrictMono σ →
    (Tendsto V atTop atBot ∨ Tendsto V atTop atTop ∨ ∃ v, Tendsto V atTop (𝓝 v)) → Tendsto (fun n => D (σ n) (V n)) atTop (𝓝 0)) :
    Tendsto D atTop (𝓝 0) := by
  by_contra c
  rw [Metric.tendsto_nhds] at c
  push Not at c
  obtain ⟨ε, ε0, c⟩ := c
  obtain ⟨τ, τm, hτ⟩ := extraction_of_frequently_atTop c
  obtain ⟨σ, V, σm, hV, alt⟩ := esc (H := fun n => D (τ n)) (ε := ε / 2) (by positivity) fun n => by
    have := hτ n
    rw [dist_zero_right] at this; linarith
  have := ge_of_tendsto' (H (fun n => τ (σ n)) V (τm.comp σm) alt).abs fun n => (hV n).le
  rw [abs_zero] at this; linarith

lemma cn_bot {K : Set (ℝ × ℝ)} (hK : IsCompact K) (hA : ∀ q ∈ K, Adq q) {C : NNReal} {δ V : ℝ} (δ0 : 0 < δ) {q : ℕ → ℝ × ℝ} {Q : ℝ × ℝ}
    (hq : ∀ n, q n ∈ K) (hQ : Q ∈ K) (tq : Tendsto q atTop (𝓝 Q)) {f : ℕ → ℝ → ℝ} (lf : ∀ n, LipschitzWith C (f n))
    (bf : ∀ n v, 0 ≤ f n v ∧ f n v ≤ C) (low : ∀ n, ∀ v ≤ V, δ ≤ f n v) (eq : ∀ n v, f n v = Lc (q n) * LB (q n) (f n) v)
    {w : ℕ → ℝ} (tw : Tendsto w atTop atBot) : Tendsto (fun n => cw (w n) * (Lc (q n) * f n (w n))) atTop (𝓝 (Lc Q)) := by
  have d : Tendsto (fun n => Lc (q n) * f n (w n) - Lc (q n)) atTop (𝓝 0) := Metric.tendsto_nhds.2 fun ε ε0 => by
    obtain ⟨T, hT⟩ := left_key hK hA (V := V) (C := C) δ0 ε0
    filter_upwards [tw.eventually_le_atBot T] with n hn
    rw [dist_zero_right]
    exact hT _ (hq n) _ (lf n) (bf n) (low n) (eq n) _ hn
  have := (cw_bot.comp tw).mul (d.add (Lc_lim hK hA q Q hq hQ tq))
  rw [zero_add, one_mul] at this
  exact this.congr fun n => by rw [Function.comp, sub_add_cancel]

/-- a sequence of solutions has a norm convergent subsequence -/
lemma cn_cpt {K : Set (ℝ × ℝ)} (hK : IsCompact K) (hA : ∀ q ∈ K, Adq q) {q : ℕ → ℝ × ℝ} (hq : ∀ n, q n ∈ K) (h : ∀ n, Adq (q n))
    {G : ℕ → ℝ →ᵇ ℝ} (s : ∀ n, Csol (q n) (h n) (G n)) : ∃ (σ : ℕ → ℕ) (F : ℝ →ᵇ ℝ), StrictMono σ ∧ Tendsto (fun n => G (σ n)) atTop (𝓝 F) := by
  obtain ⟨C, δ, V, M, δ0, R⟩ := cn_reps hK hA
  choose f r using fun n => R _ (hq n) (h n) _ (s n)
  obtain ⟨Q, QK, σ, F, σm, tq, lF, tF, eF⟩ := sol_limit hK (fun p hp => ⟨(hA p hp).1, (hA p hp).2.1, (hA p hp).2.2⟩)
    (Lc_lim hK hA) hq (fun n => (r n).lip) (fun n => (r n).bd) fun n => (r n).eq
  have tL := Lc_lim hK hA _ Q (fun n => hq (σ n)) QK tq
  have pt : ∀ v, Tendsto (fun n => G (σ n) v) atTop (𝓝 (cw v * (Lc Q * F v))) := fun v =>
    ((tL.mul (tF v)).const_mul (cw v)).congr fun n => ((r (σ n)).rep v).symm
  have bG : ∀ n v, |G n v| ≤ M := fun n v => ((G n).norm_coe_le_norm v).trans (r n).le
  have cG : Continuous fun v => cw v * (Lc Q * F v) := cw_cont.mul (continuous_const.mul lF.continuous)
  set G' : ℝ →ᵇ ℝ := .ofNormedAddCommGroup (fun v => cw v * (Lc Q * F v)) cG M fun v => le_of_tendsto' (pt v).norm fun n => bG _ v
  refine ⟨σ, G', σm, tendsto_sub_nhds_zero_iff.1 (to_zero fun τ w τm alt => ?_)⟩
  have m := τm.tendsto_atTop
  show Tendsto (fun n => G (σ (τ n)) (w n) - cw (w n) * (Lc Q * F (w n))) atTop (𝓝 0)
  rcases alt with t | t | ⟨v, t⟩
  · have a := cn_bot hK hA δ0 (fun n => hq (σ (τ n))) QK (tq.comp m) (fun n => (r _).lip) (fun n => (r _).bd) (fun n => (r _).low)
      (fun n => (r _).eq) t
    have b := cn_bot hK hA δ0 (fun _ => QK) QK tendsto_const_nhds (fun _ => lF)
      (fun _ v => ⟨ge_of_tendsto' (tF v) fun n => ((r _).bd v).1, le_of_tendsto' (tF v) fun n => ((r _).bd v).2⟩)
      (fun _ v hv => ge_of_tendsto' (tF v) fun n => (r _).low v hv) (fun _ => eF) t
    simpa only [sub_self, (r _).rep] using a.sub b
  · refine Metric.tendsto_nhds.2 fun ε ε0 => ?_
    have M0 : 0 ≤ M := (norm_nonneg _).trans (r 0).le
    obtain ⟨R, hR⟩ := cJ_far hK hA (show 0 < ε / (3 * (M * M + 1)) by positivity)
    have far : ∀ n, ∀ v ≥ R, |G n v| ≤ ε / 3 := fun n v hv => by
      rw [(s n).eq]
      refine (hR _ (hq n) v hv _ _).trans ((mul_le_mul_of_nonneg_left (mul_le_mul (r n).le (r n).le (norm_nonneg _) M0) (by positivity)).trans ?_)
      rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by norm_num)]
      nlinarith
    filter_upwards [t.eventually_ge_atTop R] with n hn
    have a := far (σ (τ n)) _ hn
    have b := le_of_tendsto' (pt (w n)).abs fun n => far (σ n) _ hn
    rw [dist_zero_right, Real.norm_eq_abs]
    exact (abs_sub _ _).trans_lt (by linarith)
  · have a : Tendsto (fun n => f (σ (τ n)) (w n)) atTop (𝓝 (F v)) := by
      refine tendsto_iff_dist_tendsto_zero.2 (squeeze_zero (fun _ => dist_nonneg) (fun n => (dist_triangle _ (f (σ (τ n)) v) _).trans
        (add_le_add ((r _).lip.dist_le_mul _ _) le_rfl)) ?_)
      simpa using ((tendsto_iff_dist_tendsto_zero.1 t).const_mul (C:ℝ)).add (tendsto_iff_dist_tendsto_zero.1 ((tF v).comp m))
    have b := ((cw_cont.tendsto v).comp t).mul ((tL.comp m).mul a)
    have c := (cG.tendsto v).comp t
    simpa only [sub_self, (r _).rep, Function.comp] using b.sub c

/-! ### nonnegativity is stable -/
/-- the negative part of a nearby solution is at most a quarter of itself -/
lemma cn_stab {K : Set (ℝ × ℝ)} (hK : IsCompact K) (hA : ∀ q ∈ K, Adq q) {q : ℝ × ℝ} {h : Adq q} {G₀ : ℝ →ᵇ ℝ} (s : Csol q h G₀) :
    ∃ ε > 0, ∀ r ∈ K, ∀ (hr : Adq r) (G : ℝ →ᵇ ℝ), dist G G₀ < ε → qmap (cBl r hr) (cell r hr) G = (0, 1) → Csol r hr G := by
  set A := ‖G₀‖ + 1 with hAd
  have A0 : 0 < A := by positivity
  obtain ⟨R, hR⟩ := cJ_far hK hA (show 0 < 1 / (8 * A) by positivity)
  obtain ⟨m, m0, hm⟩ : ∃ m > 0, ∀ v ≤ R, m ≤ G₀ v := by
    have L := Lc_pos h
    obtain ⟨T, hT⟩ := eventually_atBot.1 (s.lim.eventually (Ioi_mem_nhds (half_lt_self L)))
    rcases lt_or_ge R T with c | c
    · exact ⟨_, half_pos L, fun v hv => (hT v (hv.trans c.le)).le⟩
    obtain ⟨u, _, hu⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.2 c) G₀.continuous.continuousOn
    refine ⟨min (Lc q / 2) (G₀ u), lt_min (half_pos L) (s.pos u), fun v hv => ?_⟩
    rcases le_total v T with d | d
    · exact (min_le_left _ _).trans (hT v d).le
    · exact (min_le_right _ _).trans (hu ⟨d, hv⟩)
  refine ⟨min m 1, lt_min m0 one_pos, fun r hr har G D e => ⟨fun v => ?_, e⟩⟩
  have left : ∀ v ≤ R, 0 ≤ G v := fun v hv => by
    have a := (BoundedContinuousFunction.dist_coe_le_dist (f := G) (g := G₀) v).trans_lt (D.trans_le (min_le_left _ _))
    rw [Real.dist_eq, abs_lt] at a
    linarith [hm v hv, a.1]
  have nG : ‖G‖ ≤ A := by
    have := norm_le_norm_add_norm_sub' G G₀
    rw [← dist_eq_norm] at this
    linarith [min_le_right m 1]
  have part : ∀ E : ℝ →ᵇ ℝ, (∀ v, |E v| ≤ |G v|) → ‖E‖ ≤ A := fun E hE =>
    (BoundedContinuousFunction.norm_le A0.le).2 fun v => (hE v).trans ((G.norm_coe_le_norm v).trans nG)
  have P0 : ∀ v, G⁺ v = max (G v) 0 := fun _ => rfl
  have N0 : ∀ v, G⁻ v = max (-G v) 0 := fun _ => rfl
  have nP := part G⁺ fun v => by
    rw [P0, abs_of_nonneg (le_max_right _ _)]; exact max_le (le_abs_self _) (abs_nonneg _)
  have sm : ∀ v, |G⁻ v| ≤ ‖G⁻‖ / 4 := fun v => by
    rw [N0, abs_of_nonneg (le_max_right _ _)]
    refine max_le ?_ (by positivity)
    rcases le_total v R with c | c
    · linarith [left v c, norm_nonneg G⁻]
    have key : ∀ x y z : ℝ →ᵇ ℝ, cBl r har (x - y) z = cBl r har x z - cBl r har y z := fun x y z => by
      rw [← ContinuousLinearMap.flip_apply (cBl r har) (x - y), map_sub]; rfl
    have E : G v = cJ (Lwt r) ⇑(G⁺ : ℝ →ᵇ ℝ) ⇑(G⁺ : ℝ →ᵇ ℝ) v - cJ (Lwt r) ⇑(G⁺ : ℝ →ᵇ ℝ) ⇑(G⁻ : ℝ →ᵇ ℝ) v
        - (cJ (Lwt r) ⇑(G⁻ : ℝ →ᵇ ℝ) ⇑(G⁺ : ℝ →ᵇ ℝ) v - cJ (Lwt r) ⇑(G⁻ : ℝ →ᵇ ℝ) ⇑(G⁻ : ℝ →ᵇ ℝ) v) := by
      have a := DFunLike.congr_fun (sub_eq_zero.1 (Prod.ext_iff.1 e).1) v
      refine a.trans ?_
      have b : cBl r har G G = cBl r har G⁺ G⁺ - cBl r har G⁺ G⁻ - (cBl r har G⁻ G⁺ - cBl r har G⁻ G⁻) := by
        conv_lhs => rw [← posPart_sub_negPart G]
        rw [key, map_sub, map_sub]
      rw [b]
      rfl
    have nn : ∀ F : ℝ →ᵇ ℝ, (∀ v, 0 ≤ F v) → 0 ≤ cJ (Lwt r) F F v := fun F hF => setIntegral_nonneg LS_meas fun p hp =>
      mul_nonneg (Lwt_nn hp) (mul_nonneg (cW_pos v p).le (mul_nonneg (hF _) (hF _)))
    have a := nn G⁺ fun _ => le_max_right _ _
    have b := nn G⁻ fun _ => le_max_right _ _
    have c1 := (le_abs_self _).trans (hR r hr v c G⁺ G⁻)
    have c2 := (le_abs_self _).trans (hR r hr v c G⁻ G⁺)
    have g : 1 / (8 * A) * (‖G⁺‖ * ‖G⁻‖) ≤ ‖G⁻‖ / 8 := by
      rw [one_div_mul_eq_div, div_le_div_iff₀ (by positivity) (by norm_num)]
      nlinarith [mul_le_mul_of_nonneg_right nP (norm_nonneg G⁻)]
    rw [mul_comm ‖G⁻‖] at c2
    linarith
  have z : ‖G⁻‖ ≤ ‖G⁻‖ / 4 := (BoundedContinuousFunction.norm_le (by positivity)).2 sm
  have := (sm v).trans (show ‖G⁻‖ / 4 ≤ 0 by linarith [norm_nonneg G⁻])
  rw [N0, abs_of_nonneg (le_max_right _ _)] at this
  linarith [le_max_left (-G v) 0]

/-! ### profiles as measures -/
/-- a profile measure has a density -/
lemma WP.exists_dens {a b : ℝ} {ν : Measure ℝ} (P : WP a b ν) : ∃ φ : ℝ → ℝ, Measurable φ ∧ (∀ x, 0 ≤ φ x) ∧ ν = dens φ := by
  have := P.sfin
  have ac : ν ≪ volume.restrict (Ioi 0) := Measure.AbsolutelyContinuous.mk fun N mN hN => by
    have z := P.weak (N.indicator 1) (measurable_one.indicator mN)
    have F : (∫⁻ y, (∫⁻ z, ENNReal.ofReal (y * kernel a b y z) * (∫⁻ t in Ioo y (y + z), N.indicator 1 t ∂volume) ∂ν) ∂ν) = 0 := by
      refine (lintegral_congr_ae (g := fun _ => 0) (P.pos.mono fun y hy => ?_)).trans lintegral_zero
      refine (lintegral_congr fun w => ?_).trans lintegral_zero
      have : ∫⁻ t in Ioo y (y + w), N.indicator 1 t = 0 := by
        rw [lintegral_indicator_one mN]
        exact Measure.restrict_mono_set volume (fun t ht => hy.trans ht.1) |>.absolutelyContinuous hN
      rw [this, mul_zero]
    rw [F, lintegral_eq_zero_iff (by fun_prop (disch := exact mN))] at z
    refine measure_eq_zero_iff_ae_notMem.2 ?_
    filter_upwards [z, P.pos] with x hx x0 xN
    rw [indicator_of_mem xN, Pi.one_apply, mul_one] at hx
    exact (ENNReal.ofReal_pos.2 (by positivity : 0 < x ^ 2)).ne' hx
  refine ⟨fun x => (ν.rnDeriv (volume.restrict (Ioi 0)) x).toReal, (Measure.measurable_rnDeriv _ _).ennreal_toReal,
    fun _ => ENNReal.toReal_nonneg, ?_⟩
  conv_lhs => rw [← Measure.withDensity_rnDeriv_eq ν _ ac]
  exact withDensity_congr_ae ((Measure.rnDeriv_lt_top ν _).mono fun x hx => (ENNReal.ofReal_toReal hx.ne).symm)

/-- uniqueness for unit mass gives uniqueness -/
lemma unique_of_Pr {a b : ℝ} (h : a + b < 1) (U : ∀ φ ψ, Pr a b φ → Pr a b ψ → dens φ = dens ψ) : UniqueAt a b := by
  refine unique_of_matched (q := 1) h (by linarith) (fun ν P => P.i1) fun μ ν P Q e => ?_
  have m0 := mom_pos P P.i1
  have c0 : 0 < 1 - (a + b) := by linarith
  set κ := Mom μ 1 ^ (1 - (a + b))⁻¹ with hκ
  have k0 : 0 < κ := rpow_pos_of_pos m0 _
  have key : ∀ ρ, WP a b ρ → Mom ρ 1 = Mom μ 1 → ∃ φ, Pr a b φ ∧ dil a b κ ρ = dens φ := fun ρ R hm => by
    obtain ⟨φ, mφ, nn, e⟩ := (dil_wp k0 R).exists_dens
    refine ⟨φ, ⟨mφ, nn, e ▸ dil_wp k0 R, ?_⟩, e⟩
    rw [← e, dil_mom k0 R, hm, show a + b - 1 = -(1 - (a + b)) by ring, rpow_neg k0.le, hκ, rpow_inv_rpow m0.le c0.ne', inv_mul_cancel₀ m0.ne']
  obtain ⟨φ, pφ, e1⟩ := key μ P rfl
  obtain ⟨ψ, pψ, e2⟩ := key ν Q e.symm
  have E : dil a b κ μ = dil a b κ ν := by rw [e1, e2, U φ ψ pφ pψ]
  have E' := congrArg (fun m => (ENNReal.ofReal (κ ^ (a + b)))⁻¹ • m) E
  simp only [dil, smul_smul, ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.2 (rpow_pos_of_pos k0 _)).ne' ENNReal.ofReal_ne_top, one_smul,
    div_eq_mul_inv] at E'
  exact (Homeomorph.mulRight₀ κ⁻¹ (inv_ne_zero k0.ne')).toMeasurableEquiv.map_measurableEquiv_injective E'

theorem continuation {a b a' b' : ℝ} (h : 0 < b ∧ b ≤ a ∧ a + b < 1) (h' : 0 < b' ∧ b' ≤ a' ∧ a' + b' < 1)
    (inj : ∀ t ∈ Icc (0:ℝ) 1, InjAt ((1 - t) * a + t * a') ((1 - t) * b + t * b')) (u : UniqueAt a b) :
    UniqueAt a' b' := by
  set qt : unitInterval → ℝ × ℝ := fun t => ((1 - (t:ℝ)) * a + t * a', (1 - (t:ℝ)) * b + t * b') with hqt
  have adm : ∀ t : unitInterval, Adq (qt t) := fun t => by
    obtain ⟨t0, t1⟩ := t.2
    have m : ∀ x y : ℝ, 0 < x → 0 < y → 0 < (1 - (t:ℝ)) * x + t * y := fun x y x0 y0 => by
      rcases t0.eq_or_lt with e | e
      · rw [← e]; simpa using x0
      · exact add_pos_of_nonneg_of_pos (mul_nonneg (by linarith) x0.le) (mul_pos e y0)
    have p2 := add_nonneg (mul_nonneg (sub_nonneg.2 t1) (sub_nonneg.2 h.2.1)) (mul_nonneg t0 (sub_nonneg.2 h'.2.1))
    have p3 := m (1 - a - b) (1 - a' - b') (by linarith [h.2.2]) (by linarith [h'.2.2])
    exact ⟨m _ _ h.1 h'.1, by simp only [hqt]; linarith, by simp only [hqt]; linarith⟩
  have cq : Continuous qt := by simp only [hqt]; fun_prop
  have hK : IsCompact (range qt) := isCompact_range cq
  have hA : ∀ q ∈ range qt, Adq q := by rintro q ⟨t, rfl⟩; exact adm t
  have hB : BCt fun t => cBl (qt t) (adm t) := .of_seq fun ts t0 ht =>
    cB_lim hK hA (fun n => mem_range_self (ts n)) (mem_range_self t0) ((cq.tendsto _).comp ht)
  have hl : Continuous fun t => cell (qt t) (adm t) := continuous_iff_seqContinuous.2 fun ts t0 ht =>
    cell_lim (fun n => adm (ts n)) (adm t0) ((cq.tendsto _).comp ht)
  have cm := hB.qmap hl
  have q0 : qt 0 = (a, b) := by simp [hqt]
  have q1 : qt 1 = (a', b') := by simp [hqt]
  have fin : ∀ G H, Csol (qt 1) (adm 1) G → Csol (qt 1) (adm 1) H → G = H := by
    refine cn_abstract hB hl (S := fun t G => Csol (qt t) (adm t) G) (fun t G s => s.2) (fun t G s => cn_bij (inj t t.2) s) (fun p hp => ?_)
      (fun t0 G0 s => ?_) fun G H sG sH => cphi_inj (q := qt 0) ?_
    · obtain ⟨t0, ρ, ρm, tt⟩ := CompactSpace.tendsto_subseq fun n => (p n).1
      obtain ⟨σ, F, σm, tF⟩ := cn_cpt hK hA (fun n => mem_range_self (p (ρ n)).1) (fun n => adm _) fun n => hp (ρ n)
      have t : Tendsto (fun n => p (ρ (σ n))) atTop (𝓝 (t0, F)) := (tt.comp σm.tendsto_atTop).prodMk_nhds tF
      refine ⟨(t0, F), ⟨fun v => ?_, ?_⟩, fun n => ρ (σ n), ρm.comp σm, t⟩
      · exact ge_of_tendsto' (((BoundedContinuousFunction.lipschitz_eval_const v).continuous.tendsto F).comp tF) fun n => (hp (ρ (σ n))).1 v
      · exact tendsto_nhds_unique ((cm.tendsto _).comp t) (tendsto_const_nhds.congr fun n => (hp (ρ (σ n))).2.symm)
    · obtain ⟨ε, ε0, H⟩ := cn_stab hK hA s
      filter_upwards [(continuous_snd.tendsto (t0, G0)).eventually (Metric.ball_mem_nhds _ ε0)] with p hp e
      exact H _ (mem_range_self p.1) _ _ hp e
    · have c0 := inv_pos.2 (adq_pos (adm 0))
      have U : UniqueAt (qt 0).1 (qt 0).2 := by rw [q0]; exact u
      filter_upwards [U _ c0 _ _ sG.profile sH.profile] with x hx
      exact mul_left_cancel₀ c0.ne' hx
  have e1 : (qt 1).1 = a' := by rw [q1]
  have e2 : (qt 1).2 = b' := by rw [q1]
  obtain ⟨_, _, _, _, _, D⟩ := cn_dic hK hA
  refine unique_of_Pr h'.2.2 fun φ ψ pφ pψ => ?_
  rw [← e1, ← e2] at pφ pψ
  obtain ⟨G, _, sG, aG, _⟩ := D _ (mem_range_self 1) (adm 1) φ pφ
  obtain ⟨H, _, sH, aH, _⟩ := D _ (mem_range_self 1) (adm 1) ψ pψ
  rw [fin G H sG sH] at aG
  exact withDensity_congr_ae ((aG.trans aH.symm).mono fun x hx => by simp only [hx])

end
end Smol1
