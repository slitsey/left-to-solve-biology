import Pos.Contract
import Pos.Cont
import Pos.LeftLimit
import Pos.Continuation1
import Pos.Continuation7
/-! Continuation in the exponents (CONTINUATION-SHORT). -/
open MeasureTheory Set Filter Topology Real Bio.smoluchowski_self_similar_uniqueness
open scoped BoundedContinuousFunction ENNReal
namespace Smol1
noncomputable section

/-! ### flux of a pair -/
lemma cn_pair {q : ℝ × ℝ} (h : Adq q) (F L : ℝ →ᵇ ℝ) {x : ℝ} (x0 : 0 < x) :
    IntegrableOn (fun p : ℝ × ℝ => p.1 * kernel q.1 q.2 p.1 p.2 * (cphi q F p.1 * cphi q L p.2)) (crossing x) ∧
    ∫ p in crossing x, p.1 * kernel q.1 q.2 p.1 p.2 * (cphi q F p.1 * cphi q L p.2)
      = x ^ 2 * (cI q cW F L (log x) / cw (log x) * x ^ (-1 - q.1 - q.2)) := by
  set f : ℝ → ℝ := fun v => F v / cw v with hf
  set l : ℝ → ℝ := fun v => L v / cw v with hl
  have cf : ∀ E : ℝ →ᵇ ℝ, Continuous (fun v => E v / cw v) := fun E =>
    E.continuous.div (by unfold cw; fun_prop) fun v => (cw_pos v).ne'
  have bf : ∀ (E : ℝ →ᵇ ℝ) v, ‖E v / cw v‖ ≤ ‖E‖ := fun E v => by
    rw [norm_div, Real.norm_of_nonneg (cw_pos v).le]
    exact (div_le_self (norm_nonneg _) (cw_ge v)).trans (E.norm_coe_le_norm _)
  set P : ℝ × ℝ → ℝ := fun p => f (log p.1) * l (log p.2) with hP
  have mP : Measurable P :=
    ((cf F).measurable.comp (measurable_log.comp measurable_fst)).mul
      ((cf L).measurable.comp (measurable_log.comp measurable_snd))
  have W := ll_int (q := q) (δ := min q.2 (ch q)) (lt_min h.1 (ch_pos h)) (min_le_left _ _) h.2.1.le
    (by have := min_le_right q.2 (ch q); unfold ch at this ⊢; linarith)
  have I : IntegrableOn (fun p => Lwt q p * P p) (LD x) := by
    refine (ll_intD W x0).mul_bdd (c := ‖F‖ * ‖L‖) mP.aestronglyMeasurable (Eventually.of_forall fun p => ?_)
    simp only [hP]; rw [norm_mul]
    exact mul_le_mul (bf F _) (bf L _) (norm_nonneg _) (norm_nonneg _)
  have J : EqOn (fun p : ℝ × ℝ => p.1 * kernel q.1 q.2 p.1 p.2 * (cphi q F p.1 * cphi q L p.2))
      (fun p => Lwt q p * P p) (LD x) := by
    intro p hp
    have p1 : 0 < p.1 := hp.1
    have p2 : 0 < p.2 := lt_trans (by have := hp.2.1; linarith) hp.2.2
    have key : ∀ i j : ℝ, i + j = q.1 + q.2 →
        p.1 * (p.1 ^ i * p.2 ^ j) * (p.1 ^ (-1 - q.1 - q.2) * p.2 ^ (-1 - q.1 - q.2))
          = p.1 ^ (-j) * p.2 ^ (-1 - i) := by
      intro i j ij
      have a : p.1 ^ (-j) = p.1 * p.1 ^ i * p.1 ^ (-1 - q.1 - q.2) := by
        rw [show -j = 1 + i + (-1 - q.1 - q.2) by linarith, rpow_add p1, rpow_add p1, rpow_one]
      have b : p.2 ^ (-1 - i) = p.2 ^ j * p.2 ^ (-1 - q.1 - q.2) := by
        rw [← rpow_add p2]; congr 1; linarith
      rw [a, b]; ring
    have k1 := key q.1 q.2 rfl
    have k2 := key q.2 q.1 (add_comm _ _)
    simp only [kernel, cphi, Lwt, hP, hf, hl, abs_of_pos p1, abs_of_pos p2]
    linear_combination (F (log p.1) / cw (log p.1) * (L (log p.2) / cw (log p.2))) * (k1 + k2)
  have cr : crossing x = LD x := rfl
  rw [cr]
  refine ⟨I.congr_fun (fun p hp => (J hp).symm) (ll_LD_meas x), ?_⟩
  rw [setIntegral_congr_fun (ll_LD_meas x) J]
  have S := ll_scale q x0 P
  have LL : ∫ p in LS, Lwt q p * P (x • p) = cI q cW F L (log x) / cw (log x) := by
    rw [cI_LB, mul_div_cancel_left₀ _ (cw_pos _).ne']
    refine setIntegral_congr_fun LS_meas fun p hp => ?_
    have p1 : 0 < p.1 := hp.1
    have p2 : 0 < p.2 := lt_trans (by have := hp.2.1; linarith) hp.2.2
    simp only [hP, hf, hl, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
    rw [log_mul x0.ne' p1.ne', log_mul x0.ne' p2.ne']
  rw [LL] at S
  have e : x ^ 2 * x ^ (-1 - q.1 - q.2) * x ^ (q.1 + q.2 - 1) = 1 := by
    rw [← rpow_natCast x 2, ← rpow_add x0, ← rpow_add x0]
    convert rpow_zero x using 2
    push_cast; ring
  rw [S]
  linear_combination (-(∫ p in LD x, Lwt q p * P p)) * e

/-- injectivity of the derivative, from `InjAt` -/
lemma cn_inj {q : ℝ × ℝ} {h : Adq q} (inj : InjAt q.1 q.2) {G : ℝ →ᵇ ℝ} (s : Csol q h G) :
    Function.Injective (cT (cB q h) (cell q h) G) := by
  refine (injective_iff_map_eq_zero _).2 fun H z => ?_
  have z' := Prod.ext_iff.1 z
  have z1 : H - cB q h G H - (cB q h).flip G H = 0 := z'.1
  have z2 : cell q h H = 0 := z'.2
  have eqH : ∀ v, H v = cI q cW G H v + cI q cW H G v := fun v => by
    have := DFunLike.congr_fun z1 v
    simp only [BoundedContinuousFunction.coe_sub, Pi.sub_apply, BoundedContinuousFunction.coe_zero,
      Pi.zero_apply, ContinuousLinearMap.flip_apply] at this
    change H v - cI q cW G H v - cI q cW H G v = 0 at this
    linarith
  set ξ := cphi q H with hξ
  have E : Env q.1 q.2 ξ := by
    refine ⟨cphi_meas q H, ‖H‖, fun x x0 => ?_⟩
    have w : cw (log x) = (1 + x) ^ 3 := by unfold cw; rw [exp_log x0]
    have e3 : (1 + x) ^ (-3:ℝ) = ((1 + x) ^ 3)⁻¹ := by
      rw [rpow_neg (by linarith)]; congr 1; exact_mod_cast rpow_natCast (1 + x) 3
    have px : (0:ℝ) ≤ x ^ (-1 - q.1 - q.2) := rpow_nonneg x0.le _
    have p3 : (0:ℝ) < (1 + x) ^ 3 := by positivity
    simp only [hξ, cphi, abs_of_pos x0]
    rw [abs_mul, abs_div, abs_of_pos (cw_pos _), abs_of_nonneg px, w, e3,
      show ‖H‖ * x ^ (-1 - q.1 - q.2) * ((1 + x) ^ 3)⁻¹ = ‖H‖ / (1 + x) ^ 3 * x ^ (-1 - q.1 - q.2) by ring]
    exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right (H.norm_coe_le_norm _) p3.le) px
  have Ln : Lin q.1 q.2 (cphi q G) ξ := by
    refine (ae_restrict_mem measurableSet_Ioi).mono fun x (x0 : 0 < x) => ?_
    obtain ⟨i1, e1⟩ := cn_pair h H G x0
    obtain ⟨i2, e2⟩ := cn_pair h G H x0
    have s' : ∫ p in crossing x, p.1 * kernel q.1 q.2 p.1 p.2 * (ξ p.1 * cphi q G p.2 + cphi q G p.1 * ξ p.2)
        = (∫ p in crossing x, p.1 * kernel q.1 q.2 p.1 p.2 * (ξ p.1 * cphi q G p.2))
          + ∫ p in crossing x, p.1 * kernel q.1 q.2 p.1 p.2 * (cphi q G p.1 * ξ p.2) := by
      rw [← integral_add i1 i2]
      congr 1; funext p; ring
    rw [s', e1, e2]
    simp only [hξ, cphi, abs_of_pos x0]
    rw [eqH (log x)]
    ring
  have m : ∫ x in Ioi 0, x * ξ x = 0 := by rw [hξ, ← cell_mass q h]; exact z2
  have ae := inj (cphi q G) ξ (cn_Pr s) E Ln m
  have zero : ∀ᵐ x ∂volume.restrict (Ioi 0), H (log x) = 0 := by
    filter_upwards [ae, ae_restrict_mem measurableSet_Ioi] with x hx (x0 : 0 < x)
    simp only [hξ, cphi, abs_of_pos x0, Pi.zero_apply] at hx
    exact (div_eq_zero_iff.1 ((mul_eq_zero.1 hx).resolve_right (rpow_pos_of_pos x0 _).ne')).resolve_right (cw_pos _).ne'
  ext v
  have a := cn_allpos H.continuous (C := 0) (zero.mono fun x hx => hx.le) v
  have b := cn_allpos (f := fun u => -H u) H.continuous.neg (C := 0) (zero.mono fun x hx => by rw [hx, neg_zero]) v
  rw [BoundedContinuousFunction.coe_zero, Pi.zero_apply]
  linarith

/-! ### compactness -/
lemma cn_arz {f : ℕ → ℝ → ℝ} {M : ℝ} (bd : ∀ n v, |f n v| ≤ M)
    (ec : ∀ ε > 0, ∃ δ > 0, ∀ᶠ n in atTop, ∀ v t, |t| < δ → |f n (v + t) - f n v| ≤ ε) :
    ∃ (σ : ℕ → ℕ) (F : ℝ → ℝ), StrictMono σ ∧ Continuous F ∧
      ∀ (x : ℕ → ℝ) (x0 : ℝ), Tendsto x atTop (𝓝 x0) → Tendsto (fun n => f (σ n) (x n)) atTop (𝓝 (F x0)) := by
  have cpt : IsCompact (univ.pi fun _ : ℚ => Icc (-M) M) := isCompact_univ_pi fun _ => isCompact_Icc
  obtain ⟨G, _, σ, σm, tσ⟩ := cpt.tendsto_subseq (x := fun n (r : ℚ) => f n r)
    (fun n r _ => abs_le.1 (bd n r))
  have tr : ∀ r : ℚ, Tendsto (fun n => f (σ n) r) atTop (𝓝 (G r)) := fun r => ((continuous_apply r).tendsto _).comp tσ
  have ec' : ∀ ε > 0, ∃ δ > 0, ∀ᶠ n in atTop, ∀ x y : ℝ, |y - x| < δ → |f (σ n) y - f (σ n) x| ≤ ε := by
    intro ε ε0
    obtain ⟨δ, δ0, h⟩ := ec ε ε0
    refine ⟨δ, δ0, (σm.tendsto_atTop.eventually h).mono fun n hn x y xy => ?_⟩
    have := hn x (y - x) xy
    rwa [add_sub_cancel] at this
  have cau : ∀ x : ℝ, CauchySeq (fun n => f (σ n) x) := by
    intro x
    refine Metric.cauchySeq_iff.2 fun e e0 => ?_
    obtain ⟨δ, δ0, h⟩ := ec' (e / 4) (by positivity)
    obtain ⟨r, r1, r2⟩ := exists_rat_btwn (show x < x + δ by linarith)
    obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.1 (tr r).cauchySeq (e / 4) (by positivity)
    obtain ⟨N', hN'⟩ := eventually_atTop.1 h
    refine ⟨max N N', fun m hm n hn => ?_⟩
    have d : |(r:ℝ) - x| < δ := by rw [abs_of_pos (by linarith)]; linarith
    have a := hN' m (le_trans (le_max_right _ _) hm) x r d
    have b := hN' n (le_trans (le_max_right _ _) hn) x r d
    have c := hN m (le_trans (le_max_left _ _) hm) n (le_trans (le_max_left _ _) hn)
    rw [Real.dist_eq] at c ⊢
    rw [abs_le] at a b
    rw [abs_lt] at c ⊢
    constructor <;> linarith [a.1, a.2, b.1, b.2, c.1, c.2]
  choose F tF using fun x => cauchySeq_tendsto_of_complete (cau x)
  have uF : ∀ ε > 0, ∃ δ > 0, ∀ x y : ℝ, |y - x| < δ → |F y - F x| ≤ ε := by
    intro ε ε0
    obtain ⟨δ, δ0, h⟩ := ec' ε ε0
    refine ⟨δ, δ0, fun x y xy => ?_⟩
    exact le_of_tendsto ((tF y).sub (tF x)).abs (h.mono fun n hn => hn x y xy)
  have cF : Continuous F := by
    refine Metric.continuous_iff.2 fun x e e0 => ?_
    obtain ⟨δ, δ0, h⟩ := uF (e / 2) (by positivity)
    refine ⟨δ, δ0, fun y hy => ?_⟩
    rw [Real.dist_eq] at hy ⊢
    exact (h x y hy).trans_lt (by linarith)
  refine ⟨σ, F, σm, cF, fun x x0 hx => ?_⟩
  refine Metric.tendsto_nhds.2 fun e e0 => ?_
  obtain ⟨δ, δ0, h⟩ := ec' (e / 3) (by positivity)
  have a := Metric.tendsto_nhds.1 (tF x0) (e / 3) (by positivity)
  filter_upwards [h, a, Metric.tendsto_nhds.1 hx δ δ0] with n h1 h2 h3
  rw [Real.dist_eq] at h2 h3 ⊢
  have b := h1 x0 (x n) h3
  have := abs_sub_le (f (σ n) (x n)) (f (σ n) x0) (F x0)
  linarith

/-- the left limit of a solution -/
lemma cn_left {K : Set (ℝ × ℝ)} (hK : IsCompact K) (hA : ∀ q ∈ K, 0 < q.2 ∧ q.2 < q.1 ∧ q.1 + q.2 < 1) :
    ∀ ε > 0, ∃ T : ℝ, ∀ q ∈ K, ∀ (h : Adq q) (G : ℝ →ᵇ ℝ), Csol q h G → ∀ v ≤ T, |G v / cw v - (cc0 q)⁻¹| ≤ ε := by
  obtain ⟨c, hc⟩ := left_limit hK hA
  have near : ∀ ε > 0, ∃ T : ℝ, ∀ q ∈ K, 0 < c q ∧ ∀ (h : Adq q) (G : ℝ →ᵇ ℝ), Csol q h G →
      ∀ v ≤ T, |G v / cw v - c q| ≤ ε := by
    intro ε ε0
    obtain ⟨x0, x00, hx⟩ := hc ε ε0
    refine ⟨log x0 - 1, fun q hq => ⟨(hx q hq).1, fun h G s v hv => ?_⟩⟩
    have ae := (hx q hq).2 _ (cn_Pr s)
    have cg : Continuous (fun u => G u / cw u) :=
      G.continuous.div (by unfold cw; fun_prop) fun u => (cw_pos u).ne'
    have ae' : ∀ᵐ x ∂volume.restrict (Ioo 0 x0), |G (log x) / cw (log x) - c q| ≤ ε := by
      filter_upwards [ae, ae_restrict_mem measurableSet_Ioo] with x h1 h2
      have p : x ^ (1 + q.1 + q.2) * x ^ (-1 - q.1 - q.2) = 1 := by
        rw [← rpow_add h2.1]; convert rpow_zero x using 2; ring
      have e : x ^ (1 + q.1 + q.2) * cphi q G x = G (log x) / cw (log x) := by
        simp only [cphi, abs_of_pos h2.1]
        linear_combination (G (log x) / cw (log x)) * p
      rw [e] at h1; exact h1.le
    have ev : exp v < x0 := by
      have := exp_lt_exp.2 (show v < log x0 by linarith)
      rwa [exp_log x00] at this
    have a := cn_all (cg.sub continuous_const) (C := ε) (ae'.mono fun x hx => (abs_le.1 hx).2) v ev
    have b := cn_all (f := fun u => c q - G u / cw u) (continuous_const.sub cg) (C := ε)
      (ae'.mono fun x hx => by have := (abs_le.1 hx).1; linarith) v ev
    simp only [Pi.sub_apply] at a
    rw [abs_le]; constructor <;> linarith
  intro ε ε0
  obtain ⟨T, hT⟩ := near ε ε0
  refine ⟨T, fun q hq h G s v hv => ?_⟩
  have c0 := (hT q hq).1
  set g : ℝ → ℝ := fun u => G u / cw u with hg
  have cg : Continuous g := G.continuous.div (by unfold cw; fun_prop) fun u => (cw_pos u).ne'
  have lim : Tendsto g atBot (𝓝 (c q)) := by
    refine Metric.tendsto_nhds.2 fun e e0 => ?_
    obtain ⟨T', hT'⟩ := near (e / 2) (by positivity)
    refine (eventually_le_atBot T').mono fun u hu => ?_
    rw [Real.dist_eq]
    exact ((hT' q hq).2 h G s u hu).trans_lt (by linarith)
  have eq : ∀ u, g u = ∫ p, g (u + log p.1) * g (u + log p.2) ∂cmeas q := by
    intro u
    have := cn_eq_LB s.2.1 u
    rw [cn_int_cmeas]
    exact this
  have := cn_finite h.1 h.2.1 h.2.2
  have bg : ∀ u, ‖g u‖ ≤ ‖G‖ := fun u => by
    simp only [hg]
    rw [norm_div, Real.norm_of_nonneg (cw_pos u).le]
    exact (div_le_self (norm_nonneg _) (cw_ge u)).trans (G.norm_coe_le_norm _)
  have lim2 : Tendsto g atBot (𝓝 (∫ p, c q * c q ∂cmeas q)) := by
    have : Tendsto (fun u => ∫ p, g (u + log p.1) * g (u + log p.2) ∂cmeas q) atBot (𝓝 (∫ p, c q * c q ∂cmeas q)) := by
      refine tendsto_integral_filter_of_dominated_convergence (fun _ => ‖G‖ * ‖G‖) (Eventually.of_forall fun u => ?_)
        (Eventually.of_forall fun u => Eventually.of_forall fun p => ?_) (integrable_const _)
        (Eventually.of_forall fun p => ?_)
      · have := cg.measurable
        exact (by fun_prop : Measurable fun p : ℝ × ℝ => g (u + log p.1) * g (u + log p.2)).aestronglyMeasurable
      · rw [norm_mul]; exact mul_le_mul (bg _) (bg _) (norm_nonneg _) (norm_nonneg _)
      · exact (lim.comp (tendsto_atBot_add_const_right _ _ tendsto_id)).mul
          (lim.comp (tendsto_atBot_add_const_right _ _ tendsto_id))
    exact this.congr fun u => (eq u).symm
  have val := tendsto_nhds_unique lim lim2
  rw [integral_const, smul_eq_mul] at val
  have e : c q = (cc0 q)⁻¹ := by
    refine eq_inv_of_mul_eq_one_right ?_
    unfold cc0
    exact mul_right_cancel₀ c0.ne' (by rw [one_mul, mul_assoc]; exact val.symm)
  rw [← e]
  exact (hT q hq).2 h G s v hv

/-- modulus of continuity along a convergent sequence of exponents -/
lemma cn_mod_seq {qs : ℕ → ℝ × ℝ} {q : ℝ × ℝ} (h : Adq q) (hs : ∀ n, Adq (qs n)) (lim : Tendsto qs atTop (𝓝 q)) :
    ∀ ε > 0, ∃ δ > 0, ∀ᶠ n in atTop, ∀ t, |t| < δ → cmod (qs n) t ≤ ε := by
  intro ε ε0
  have a := Metric.tendsto_nhds.1 (cn_mod_zero h) (ε / 2) (by positivity)
  obtain ⟨δ, δ0, hδ⟩ := Metric.eventually_nhds_iff.1 a
  have D := cn_kap_tendsto h hs lim
  have small := Metric.tendsto_nhds.1 D (ε / (6 * exp 3)) (by positivity)
  refine ⟨min δ 1, lt_min δ0 one_pos, small.mono fun n hn t ht => ?_⟩
  have t1 : |t| < 1 := ht.trans_le (min_le_right _ _)
  have m := hδ (show dist t 0 < δ by rw [Real.dist_eq, sub_zero]; exact ht.trans_le (min_le_left _ _))
  rw [Real.dist_eq, sub_zero] at m hn
  set d := ∫ y, |ckap (qs n) y - ckap q y| with hd
  have d0 : 0 ≤ d := integral_nonneg fun _ => abs_nonneg _
  rw [abs_of_nonneg d0] at hn
  set E := exp (3 * |t|) with hE
  have E1 : 1 ≤ E := one_le_exp (by positivity)
  have E3 : E ≤ exp 3 := exp_le_exp.2 (by linarith)
  have ki := cn_kap_integrable h
  have kn := cn_kap_integrable (hs n)
  have i1 : Integrable (fun y => |ckap (qs n) (y - (t, t)) - ckap q (y - (t, t))|) :=
    ((kn.sub ki).abs).comp_sub_right (t, t)
  have i2 : Integrable (fun y => |ckap q (y - (t, t)) - ckap q y|) := ((ki.comp_sub_right (t, t)).sub ki).abs
  have i3 : Integrable (fun y => |ckap (qs n) y - ckap q y|) := (kn.sub ki).abs
  have S : (∫ y, |ckap (qs n) (y - (t, t)) - ckap (qs n) y|) ≤ d + (∫ y, |ckap q (y - (t, t)) - ckap q y|) + d := by
    have e1 : ∫ y, |ckap (qs n) (y - (t, t)) - ckap q (y - (t, t))| = d :=
      integral_sub_right_eq_self (fun y => |ckap (qs n) y - ckap q y|) (t, t)
    have i12 : Integrable (fun y => |ckap (qs n) (y - (t, t)) - ckap q (y - (t, t))|
        + |ckap q (y - (t, t)) - ckap q y|) := i1.add i2
    have := integral_mono (((kn.comp_sub_right (t, t)).sub kn).abs) (i12.add i3) (fun y => by
      have a := abs_sub_le (ckap (qs n) (y - (t, t))) (ckap q (y - (t, t))) (ckap (qs n) y)
      have b := abs_sub_le (ckap q (y - (t, t))) (ckap q y) (ckap (qs n) y)
      rw [abs_sub_comm (ckap q y) (ckap (qs n) y)] at b
      simp only [Pi.add_apply, Pi.sub_apply]
      linarith)
    simp only [Pi.add_apply, Pi.sub_apply] at this
    rw [integral_add i12 i3, integral_add i1 i2, e1] at this
    exact this
  have cc : cc0 (qs n) ≤ cc0 q + d := by
    have := integral_mono kn (ki.add i3) (fun y => by
      simp only [Pi.add_apply]; linarith [le_abs_self (ckap (qs n) y - ckap q y)])
    simp only [Pi.add_apply] at this
    rw [integral_add ki i3, cn_kap_total, cn_kap_total] at this
    exact this
  have m' : cmod q t < ε / 2 := (le_abs_self _).trans_lt m
  have main : cmod (qs n) t ≤ cmod q t + 3 * E * d := by
    unfold cmod
    rw [← hE]
    have a := mul_le_mul_of_nonneg_left S (zero_le_one.trans E1)
    have b := mul_le_mul_of_nonneg_left cc (sub_nonneg.2 E1)
    nlinarith
  have : 3 * E * d ≤ ε / 2 := by
    have : d * (6 * exp 3) ≤ ε := ((lt_div_iff₀ (by positivity)).1 hn).le
    nlinarith [mul_le_mul_of_nonneg_right E3 d0]
  linarith

lemma cn_small_mod {qs : ℕ → ℝ × ℝ} {q : ℝ × ℝ} (h : Adq q) (hs : ∀ n, Adq (qs n)) (lim : Tendsto qs atTop (𝓝 q))
    {f : ℕ → ℝ → ℝ} {A : ℝ} (A0 : 0 ≤ A) {e : ℕ → ℝ} (e0 : Tendsto e atTop (𝓝 0))
    (bnd : ∀ n v t, |f n (v + t) - f n v| ≤ A * (|t| + cmod (qs n) t) + e n) :
    ∀ ε > 0, ∃ δ > 0, ∀ᶠ n in atTop, ∀ v t, |t| < δ → |f n (v + t) - f n v| ≤ ε := by
  intro ε ε0
  set η := ε / (4 * (A + 1)) with hη
  have η0 : 0 < η := by positivity
  obtain ⟨δ, δ0, hδ⟩ := cn_mod_seq h hs lim η η0
  refine ⟨min δ η, lt_min δ0 η0, ?_⟩
  filter_upwards [hδ, e0.eventually (Iic_mem_nhds (half_pos ε0))] with n h1 h2 v t ht
  have a := h1 t (ht.trans_le (min_le_left _ _))
  have b := (ht.trans_le (min_le_right _ _)).le
  have c : A * (|t| + cmod (qs n) t) ≤ (A + 1) * (2 * η) := by
    have m0 : |t| + cmod (qs n) t ≤ 2 * η := by linarith
    exact (mul_le_mul_of_nonneg_left m0 A0).trans (mul_le_mul_of_nonneg_right (by linarith) (by linarith))
  have d : (A + 1) * (2 * η) = ε / 2 := by rw [hη]; field_simp; ring
  linarith [bnd n v t]

/-- weighted operator far to the right, uniformly along a sequence of exponents -/
lemma cn_far {qs : ℕ → ℝ × ℝ} {q : ℝ × ℝ} (h : Adq q) (hs : ∀ n, Adq (qs n)) (lim : Tendsto qs atTop (𝓝 q)) :
    ∀ ε > 0, ∃ R : ℝ, ∀ᶠ n in atTop, ∀ v ≥ R, ∫ y, ckap (qs n) y * cW v y ≤ ε := by
  intro ε ε0
  obtain ⟨R, hR⟩ := eventually_atTop.1 ((cn_right h).eventually (Iic_mem_nhds (half_pos ε0)))
  refine ⟨R, ((cn_kap_tendsto h hs lim).eventually (Iic_mem_nhds (half_pos ε0))).mono fun n hn v hv => ?_⟩
  have i : ∀ r : ℝ × ℝ, Adq r → Integrable (fun y => ckap r y * cW v y) := fun r hr => by
    have := cI_int hr cwt_W (BoundedContinuousFunction.const ℝ 1) (BoundedContinuousFunction.const ℝ 1) v
    simpa using this
  have d : Integrable (fun y => |ckap (qs n) y - ckap q y|) := ((cn_kap_integrable (hs n)).sub (cn_kap_integrable h)).abs
  have := integral_mono (i _ (hs n)) ((i q h).add d) (fun y => by
    simp only [Pi.add_apply]
    rcases cW_or (qs n) q v y with c | ⟨c1, c2⟩
    · have a := mul_le_mul_of_nonneg_right (le_abs_self (ckap (qs n) y - ckap q y)) (cW_pos v y).le
      have b := mul_le_of_le_one_right (abs_nonneg (ckap (qs n) y - ckap q y)) c
      linarith
    · rw [c1, c2]; simp)
  simp only [Pi.add_apply] at this
  rw [integral_add (i q h) d] at this
  have a : ∫ y, ckap q y * cW v y ≤ ε / 2 := hR v hv
  have b : ∫ y, |ckap (qs n) y - ckap q y| ≤ ε / 2 := hn
  linarith

/-! ### the operators of the linear homotopy -/
def cone : ℝ →ᵇ ℝ := BoundedContinuousFunction.const ℝ 1
def cchib : ℝ →ᵇ ℝ := BoundedContinuousFunction.ofNormedAddCommGroup cchi cchi_cont 1 fun v => by
  rw [Real.norm_of_nonneg (cchi_nn v)]; exact cchi_le v
def cKK (q : ℝ × ℝ) (h : Adq q) : (ℝ →ᵇ ℝ) →L[ℝ] (ℝ →ᵇ ℝ) := (cc0 q)⁻¹ • (cB1 q h cone + (cB1 q h).flip cone)
def cK (q : ℝ × ℝ) (h : Adq q) : (ℝ →ᵇ ℝ) →L[ℝ] (ℝ →ᵇ ℝ) :=
  (ContinuousLinearMap.mul ℝ (ℝ →ᵇ ℝ) cchib).comp (cKK q h)
def cA (q : ℝ × ℝ) (h : Adq q) (G : ℝ →ᵇ ℝ) : (ℝ →ᵇ ℝ) →L[ℝ] (ℝ →ᵇ ℝ) := cB q h G + (cB q h).flip G
def cal (s : unitInterval) : ℝ := max (1 - 2 * (s:ℝ)) 0
def cga (s : unitInterval) : ℝ := max (2 * (s:ℝ) - 1) 0
def cbe (s : unitInterval) : ℝ := 1 - cal s - cga s
def cAs (q : ℝ × ℝ) (h : Adq q) (G : ℝ →ᵇ ℝ) (s : unitInterval) : (ℝ →ᵇ ℝ) →L[ℝ] (ℝ →ᵇ ℝ) :=
  cal s • cD (ch q) (ch_pos h) + cbe s • cK q h + cga s • cA q h G
def cTs (q : ℝ × ℝ) (h : Adq q) (G : ℝ →ᵇ ℝ) (s : unitInterval) : (ℝ →ᵇ ℝ) →L[ℝ] (ℝ →ᵇ ℝ) × ℝ :=
  (ContinuousLinearMap.id ℝ (ℝ →ᵇ ℝ) - cAs q h G s).prod (cell q h)

lemma cal_cont : Continuous cal := by unfold cal; fun_prop
lemma cga_cont : Continuous cga := by unfold cga; fun_prop
lemma cbe_cont : Continuous cbe := (continuous_const.sub cal_cont).sub cga_cont
lemma cw_nonneg3 (s : unitInterval) : 0 ≤ cal s ∧ 0 ≤ cbe s ∧ 0 ≤ cga s ∧ cal s ≤ 1 ∧ cbe s ≤ 1 ∧ cga s ≤ 1 := by
  obtain ⟨a, b⟩ := s.2
  unfold cbe cal cga
  rcases le_total (s:ℝ) (1/2) with c | c
  · rw [max_eq_left (by linarith), max_eq_right (by linarith)]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> linarith
  · rw [max_eq_right (by linarith), max_eq_left (by linarith)]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> linarith

lemma cn_cont_hom {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] (a b c : unitInterval → ℝ)
    (ha : Continuous a) (hb : Continuous b) (hc : Continuous c) (A B C : X →L[ℝ] X) (l : X →L[ℝ] ℝ) :
    Continuous (fun s => (ContinuousLinearMap.id ℝ X - (a s • A + b s • B + c s • C)).prod l) := by
  have d : Continuous (fun s => a s • A + b s • B + c s • C) :=
    ((ha.smul continuous_const).add (hb.smul continuous_const)).add (hc.smul continuous_const)
  have : Continuous (fun s => (ContinuousLinearMap.id ℝ X - (a s • A + b s • B + c s • C), l)) :=
    (continuous_const.sub d).prodMk continuous_const
  exact (ContinuousLinearMap.prodₗᵢ ℝ).continuous.comp this

lemma cTs_cont (q : ℝ × ℝ) (h : Adq q) (G : ℝ →ᵇ ℝ) : Continuous (cTs q h G) := by
  exact cn_cont_hom cal cbe cga cal_cont cbe_cont cga_cont _ _ _ _

lemma cKK_apply (q : ℝ × ℝ) (h : Adq q) (H : ℝ →ᵇ ℝ) (v : ℝ) :
    cKK q h H v = (cc0 q)⁻¹ * (cI q (fun _ _ => 1) cone H v + cI q (fun _ _ => 1) H cone v) := rfl
lemma cKK_int (q : ℝ × ℝ) (h : Adq q) (H : ℝ →ᵇ ℝ) (v : ℝ) :
    cKK q h H v = (cc0 q)⁻¹ * ∫ p, (H (v + log p.1) + H (v + log p.2)) ∂cmeas q := by
  have := cn_finite h.1 h.2.1 h.2.2
  have i : ∀ g : ℝ × ℝ → ℝ, Measurable g → Integrable (fun p => H (v + g p)) (cmeas q) := fun g mg =>
    (integrable_const ‖H‖).mono' (H.continuous.measurable.comp (mg.const_add v)).aestronglyMeasurable
      (Eventually.of_forall fun _ => H.norm_coe_le_norm _)
  have i1 := i (fun p => log p.1) (measurable_log.comp measurable_fst)
  have i2 := i (fun p => log p.2) (measurable_log.comp measurable_snd)
  have e1 : cI q (fun _ _ => 1) cone H v = ∫ p, H (v + log p.2) ∂cmeas q := by
    rw [← cn_kap_int q (fun y => H (v + y.2))]; unfold cI; congr 1; funext y; simp [cone]
  have e2 : cI q (fun _ _ => 1) H cone v = ∫ p, H (v + log p.1) ∂cmeas q := by
    rw [← cn_kap_int q (fun y => H (v + y.1))]; unfold cI; congr 1; funext y; simp [cone]
  rw [cKK_apply, e1, e2, integral_add i1 i2, add_comm]
lemma cA_apply (q : ℝ × ℝ) (h : Adq q) (G H : ℝ →ᵇ ℝ) (v : ℝ) : cA q h G H v = cI q cW G H v + cI q cW H G v := rfl
lemma cAs_apply (q : ℝ × ℝ) (h : Adq q) (G H : ℝ →ᵇ ℝ) (s : unitInterval) (v : ℝ) :
    cAs q h G s H v = cal s * (cchi v * (2 * ch q * cY (ch q) H v)) + cbe s * (cchi v * cKK q h H v)
      + cga s * (cI q cW G H v + cI q cW H G v) := rfl

lemma cKK_bound (q : ℝ × ℝ) (h : Adq q) (H : ℝ →ᵇ ℝ) (v : ℝ) : |cKK q h H v| ≤ 2 * ‖H‖ := by
  have c0 := (cn_c0 h.1 h.2.1 h.2.2).2
  have one : ‖cone‖ ≤ 1 := (BoundedContinuousFunction.norm_le zero_le_one).2 fun _ => by simp [cone]
  have a := cI_norm h cwt_one cone H v
  have b := cI_norm h cwt_one H cone v
  have a' : ‖cI q (fun _ _ => 1) cone H v‖ ≤ cc0 q * ‖H‖ :=
    a.trans (mul_le_mul_of_nonneg_right (mul_le_of_le_one_right c0.le one) (norm_nonneg _))
  have b' : ‖cI q (fun _ _ => 1) H cone v‖ ≤ cc0 q * ‖H‖ :=
    b.trans (mul_le_of_le_one_right (mul_nonneg c0.le (norm_nonneg _)) one)
  rw [Real.norm_eq_abs] at a' b'
  rw [cKK_apply, abs_mul, abs_inv, abs_of_pos c0, inv_mul_le_iff₀ c0]
  exact (abs_add_le _ _).trans (by linarith)

lemma cn_prod_mod {a a' b b' B da db : ℝ} (ha : |a| ≤ 1) (hb : |b'| ≤ B) (x : |a - a'| ≤ da) (y : |b - b'| ≤ db)
    (B0 : 0 ≤ B) : |a * b - a' * b'| ≤ db + da * B := by
  have e : a * b - a' * b' = a * (b - b') + (a - a') * b' := by ring
  rw [e]
  refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [abs_mul]
    exact (mul_le_mul ha y (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
  · rw [abs_mul]
    exact mul_le_mul x hb (abs_nonneg _) ((abs_nonneg _).trans x)

lemma cAs_mod (q : ℝ × ℝ) (h : Adq q) (G H : ℝ →ᵇ ℝ) (s : unitInterval) (H1 : ‖H‖ ≤ 1) (v t : ℝ) :
    |cAs q h G s H (v + t) - cAs q h G s H v| ≤ 6 * |t| + 2 * cmod q t / cc0 q + 2 * ‖G‖ * cmod q t := by
  have c0 := (cn_c0 h.1 h.2.1 h.2.2).2
  have h0 := ch_pos h
  have h1 := ch_le h
  obtain ⟨a0, b0, g0, a1, b1, g1⟩ := cw_nonneg3 s
  have m0 : 0 ≤ cmod q t := by
    have E1 : 1 ≤ exp (3 * |t|) := one_le_exp (by positivity)
    exact add_nonneg (mul_nonneg (exp_pos _).le (integral_nonneg fun _ => abs_nonneg _))
      (mul_nonneg (sub_nonneg.2 E1) c0.le)
  have chi1 : |cchi (v + t)| ≤ 1 := by rw [abs_of_nonneg (cchi_nn _)]; exact cchi_le _
  have D : |cchi (v + t) * (2 * ch q * cY (ch q) H (v + t)) - cchi v * (2 * ch q * cY (ch q) H v)| ≤ 6 * |t| := by
    have B : |2 * ch q * cY (ch q) H v| ≤ 2 := by
      have := cY_bound h0 H v
      rw [le_div_iff₀ h0] at this
      rw [abs_mul, abs_of_pos (by positivity : 0 < 2 * ch q)]
      nlinarith
    have Y : |2 * ch q * cY (ch q) H (v + t) - 2 * ch q * cY (ch q) H v| ≤ 4 * |t| := by
      rw [← mul_sub, abs_mul, abs_of_pos (by positivity : 0 < 2 * ch q)]
      have := cY_lip h0 H v t
      have := abs_nonneg t
      nlinarith [abs_nonneg (cY (ch q) H (v + t) - cY (ch q) H v), norm_nonneg H]
    have := cn_prod_mod chi1 B (cchi_lip v t) Y (by norm_num)
    linarith
  have K : |cchi (v + t) * cKK q h H (v + t) - cchi v * cKK q h H v| ≤ 2 * |t| + 2 * cmod q t / cc0 q := by
    have B : |cKK q h H v| ≤ 2 := (cKK_bound q h H v).trans (by linarith)
    have Y : |cKK q h H (v + t) - cKK q h H v| ≤ 2 * cmod q t / cc0 q := by
      have one : ‖cone‖ ≤ 1 := (BoundedContinuousFunction.norm_le zero_le_one).2 fun _ => by simp [cone]
      have a := cI_mod h cwm_one cone H v t
      have b := cI_mod h cwm_one H cone v t
      have n : ‖cone‖ * ‖H‖ ≤ 1 := mul_le_one₀ one (norm_nonneg _) H1
      have a' := a.trans (mul_le_of_le_one_left m0 n)
      have b' := b.trans (mul_le_of_le_one_left m0 (by rwa [mul_comm]))
      rw [cKK_apply, cKK_apply, ← mul_sub, abs_mul, abs_inv, abs_of_pos c0, inv_mul_eq_div]
      refine div_le_div_of_nonneg_right ?_ c0.le
      rw [add_sub_add_comm]
      exact (abs_add_le _ _).trans (by linarith)
    have := cn_prod_mod chi1 B (cchi_lip v t) Y (by norm_num)
    linarith
  have A : |(cI q cW G H (v + t) + cI q cW H G (v + t)) - (cI q cW G H v + cI q cW H G v)| ≤ 2 * ‖G‖ * cmod q t := by
    have a := cI_mod h cwm_W G H v t
    have b := cI_mod h cwm_W H G v t
    have n : ‖G‖ * ‖H‖ ≤ ‖G‖ := mul_le_of_le_one_right (norm_nonneg _) H1
    have a' := a.trans (mul_le_mul_of_nonneg_right n m0)
    have b' := b.trans (mul_le_mul_of_nonneg_right (show ‖H‖ * ‖G‖ ≤ ‖G‖ by rw [mul_comm]; exact n) m0)
    rw [add_sub_add_comm]
    exact (abs_add_le _ _).trans (by linarith)
  have e : cAs q h G s H (v + t) - cAs q h G s H v
      = cal s * (cchi (v + t) * (2 * ch q * cY (ch q) H (v + t)) - cchi v * (2 * ch q * cY (ch q) H v))
      + cbe s * (cchi (v + t) * cKK q h H (v + t) - cchi v * cKK q h H v)
      + cga s * ((cI q cW G H (v + t) + cI q cW H G (v + t)) - (cI q cW G H v + cI q cW H G v)) := by
    rw [cAs_apply, cAs_apply]; ring
  have w : ∀ c x B : ℝ, 0 ≤ c → c ≤ 1 → |x| ≤ B → |c * x| ≤ B := fun c x B c0 c1 hx => by
    rw [abs_mul, abs_of_nonneg c0]
    exact (mul_le_mul c1 hx (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
  -- the weights of the two channels other than `A` add up to at most one
  have two : |cal s * (cchi (v + t) * (2 * ch q * cY (ch q) H (v + t)) - cchi v * (2 * ch q * cY (ch q) H v))
      + cbe s * (cchi (v + t) * cKK q h H (v + t) - cchi v * cKK q h H v)| ≤ 6 * |t| + 2 * cmod q t / cc0 q := by
    have ab : cal s + cbe s ≤ 1 := by unfold cbe; linarith
    have z : 0 ≤ 2 * cmod q t / cc0 q := by positivity
    have D' := D.trans (le_add_of_nonneg_right z)
    have K' := K.trans (show 2 * |t| + 2 * cmod q t / cc0 q ≤ 6 * |t| + 2 * cmod q t / cc0 q by
      linarith [abs_nonneg t])
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul, abs_of_nonneg a0, abs_of_nonneg b0]
    have T0 : 0 ≤ 6 * |t| + 2 * cmod q t / cc0 q := add_nonneg (by positivity) z
    refine (add_le_add (mul_le_mul_of_nonneg_left D' a0) (mul_le_mul_of_nonneg_left K' b0)).trans ?_
    rw [← add_mul]
    exact mul_le_of_le_one_left T0 ab
  rw [e]
  exact (abs_add_le _ _).trans (add_le_add two (w _ _ _ g0 g1 A))

/-- uniform lower bound on a subspace of finite codimension -/
lemma cn_lower {q : ℝ × ℝ} (h : Adq q) {G : ℝ →ᵇ ℝ} (s : Csol q h G) :
    ∃ N : ℕ, ∃ δ > 0, ∀ s, ∀ H : ℝ →ᵇ ℝ, (∀ i < N, H ((Denumerable.ofNat ℚ i : ℚ) : ℝ) = 0) →
      δ * ‖H‖ ≤ ‖cTs q h G s H‖ := by
  by_contra bad
  push Not at bad
  have c0 := (cn_c0 h.1 h.2.1 h.2.2).2
  have h0 := ch_pos h
  have pick : ∀ n : ℕ, ∃ s, ∃ H : ℝ →ᵇ ℝ, (∀ i < n, H ((Denumerable.ofNat ℚ i : ℚ) : ℝ) = 0) ∧ ‖H‖ = 1 ∧
      ‖cTs q h G s H‖ < 1 / (n + 1) := by
    intro n
    obtain ⟨s, H, z, lt⟩ := bad n (1 / (n + 1)) Nat.one_div_pos_of_nat
    have H0 : 0 < ‖H‖ := by
      refine norm_pos_iff.2 fun e => ?_
      rw [e, map_zero, norm_zero, norm_zero, mul_zero] at lt
      exact lt_irrefl _ lt
    refine ⟨s, ‖H‖⁻¹ • H, fun i hi => ?_, ?_, ?_⟩
    · change ‖H‖⁻¹ • H (Denumerable.ofNat ℚ i) = 0
      rw [z i hi, smul_zero]
    · rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ H0.ne']
    · rw [map_smul, norm_smul, norm_inv, norm_norm, inv_mul_lt_iff₀ H0, mul_comm]; exact lt
  choose S H zs n1 small using pick
  obtain ⟨s0, _, ρ, ρm, ts⟩ := isCompact_univ.tendsto_subseq (x := S) fun _ => mem_univ _
  set H' : ℕ → ℝ →ᵇ ℝ := fun n => H (ρ n) with hH'
  set S' : ℕ → unitInterval := fun n => S (ρ n) with hS'
  set e : ℕ → ℝ := fun n => 1 / ((ρ n : ℝ) + 1) with he
  have e0 : Tendsto e atTop (𝓝 0) :=
    (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp ρm.tendsto_atTop
  have H1 : ∀ n, ‖H' n‖ = 1 := fun n => n1 _
  have res : ∀ n v, |H' n v - cAs q h G (S' n) (H' n) v| ≤ e n := fun n v => by
    have a := (norm_fst_le (cTs q h G (S' n) (H' n))).trans (small (ρ n)).le
    exact (BoundedContinuousFunction.norm_coe_le_norm _ v).trans a
  set A := 6 + 2 / cc0 q + 2 * ‖G‖ with hA
  have A0 : 0 ≤ A := by positivity
  have m0 : ∀ t, 0 ≤ cmod q t := fun t =>
    add_nonneg (mul_nonneg (exp_pos _).le (integral_nonneg fun _ => abs_nonneg _))
      (mul_nonneg (sub_nonneg.2 (one_le_exp (by positivity))) c0.le)
  have modH : ∀ n v t, |H' n (v + t) - H' n v| ≤ A * (|t| + cmod q t) + 2 * e n := by
    intro n v t
    have a := cAs_mod q h G (H' n) (S' n) (H1 n).le v t
    have b := res n (v + t)
    have c := res n v
    have d : 6 * |t| + 2 * cmod q t / cc0 q + 2 * ‖G‖ * cmod q t ≤ A * (|t| + cmod q t) := by
      have e1 : 2 * cmod q t / cc0 q = 2 / cc0 q * cmod q t := by ring
      have p : 0 ≤ (2 / cc0 q + 2 * ‖G‖) * |t| := by positivity
      have r : 0 ≤ 6 * cmod q t := by have := m0 t; positivity
      rw [e1, hA]; nlinarith
    rw [abs_le] at a b c ⊢
    constructor <;> linarith [a.1, a.2, b.1, b.2, c.1, c.2]
  have bd : ∀ n v, |H' n v| ≤ 1 := fun n v =>
    ((H' n).norm_coe_le_norm v).trans_eq (H1 n)
  have ec := fun (w : ℕ → ℝ) => cn_small_mod (qs := fun _ => q) h (fun _ => h) tendsto_const_nhds
    (f := fun n v => H' n (v + w n)) A0 (e := fun n => 2 * e n) (by simpa using e0.const_mul 2)
    (fun n v t => by
      have := modH n (v + w n) t
      rwa [show v + w n + t = v + t + w n by ring] at this)
  -- the limit without translation vanishes
  obtain ⟨σ, F, σm, cF, tF⟩ := cn_arz (f := fun n v => H' n v) bd (by
    simpa only [add_zero] using ec fun _ => 0)
  have F0 : ∀ v, F v = 0 := by
    have rat : ∀ r : ℚ, F r = 0 := by
      intro r
      have a := tF (fun _ => (r:ℝ)) r tendsto_const_nhds
      refine tendsto_nhds_unique a (tendsto_const_nhds.congr' ?_)
      obtain ⟨i, back⟩ : ∃ i, Denumerable.ofNat ℚ i = r := ⟨_, Denumerable.ofNat_encode r⟩
      filter_upwards [eventually_gt_atTop i] with n hn
      have := zs (ρ (σ n)) i (hn.trans_le ((σm.id_le n).trans (ρm.id_le _)))
      rw [back] at this
      exact this.symm
    have := Continuous.ext_on Rat.denseRange_cast cF continuous_const (g := fun _ => (0:ℝ)) (by
      rintro _ ⟨r, rfl⟩; exact rat r)
    exact fun v => congrFun this v
  have half : ∀ n, ∃ v, 1/2 < |H' (σ n) v| := fun n => by
    by_contra c
    push Not at c
    have : ‖H' (σ n)‖ ≤ 1/2 := (BoundedContinuousFunction.norm_le (by norm_num)).2 c
    rw [H1] at this
    norm_num at this
  choose V hV using half
  -- the points escape to the left
  have eσ : Tendsto (fun n => e (σ n)) atTop (𝓝 0) := e0.comp σm.tendsto_atTop
  have right : ∃ R, ∀ᶠ n in atTop, V n < R := by
    obtain ⟨R, hR⟩ := cn_far (qs := fun _ => q) h (fun _ => h) tendsto_const_nhds (1 / (8 * (‖G‖ + 1))) (by positivity)
    refine ⟨max R 0, ?_⟩
    filter_upwards [hR, eσ.eventually (Iio_mem_nhds (show (0:ℝ) < 1/4 by norm_num))] with n h1 h2
    by_contra c
    push Not at c
    have v0 : 0 ≤ V n := (le_max_right _ _).trans c
    have far := h1 (V n) ((le_max_left _ _).trans c)
    have I : ∀ F L : ℝ →ᵇ ℝ, |cI q cW F L (V n)| ≤ ‖F‖ * ‖L‖ * (1 / (8 * (‖G‖ + 1))) := by
      intro F L
      have i : Integrable (fun y => ckap q y * cW (V n) y) := by
        have := cI_int h cwt_W cone cone (V n)
        simpa [cone] using this
      rw [← Real.norm_eq_abs]
      refine (norm_integral_le_of_norm_le (i.mul_const (‖F‖ * ‖L‖)) (Eventually.of_forall fun y => ?_)).trans ?_
      · rw [norm_mul, Real.norm_of_nonneg (mul_nonneg (ckap_nn _ _) (cW_pos _ _).le), norm_mul]
        exact mul_le_mul_of_nonneg_left (mul_le_mul (F.norm_coe_le_norm _) (L.norm_coe_le_norm _)
          (norm_nonneg _) (norm_nonneg _)) (mul_nonneg (ckap_nn _ _) (cW_pos _ _).le)
      · rw [integral_mul_const, mul_comm]
        exact mul_le_mul_of_nonneg_left far (by positivity)
    have a := I G (H' (σ n))
    have b := I (H' (σ n)) G
    rw [H1, mul_one] at a
    rw [H1, one_mul] at b
    have p : ‖G‖ * (1 / (8 * (‖G‖ + 1))) ≤ 1/8 := by
      rw [mul_one_div, div_le_iff₀ (by positivity)]; linarith
    have r := res (σ n) (V n)
    rw [cAs_apply, cchi_right v0] at r
    simp only [zero_mul, mul_zero, add_zero, zero_add] at r
    obtain ⟨_, _, g0, _, _, g1⟩ := cw_nonneg3 (S' (σ n))
    have z : |cga (S' (σ n)) * (cI q cW G (H' (σ n)) (V n) + cI q cW (H' (σ n)) G (V n))| ≤ 1/4 := by
      rw [abs_mul, abs_of_nonneg g0]
      refine (mul_le_mul g1 ((abs_add_le _ _).trans (show _ ≤ (1:ℝ)/4 by linarith)) (abs_nonneg _) zero_le_one).trans_eq
        (one_mul _)
    have := hV n
    have t := abs_sub_abs_le_abs_sub (H' (σ n) (V n))
      (cga (S' (σ n)) * (cI q cW G (H' (σ n)) (V n) + cI q cW (H' (σ n)) G (V n)))
    linarith
  have left : Tendsto V atTop atBot := by
    obtain ⟨R, hR⟩ := right
    refine tendsto_atBot.2 fun b => ?_
    by_contra c
    obtain ⟨τ, τm, hτ⟩ := extraction_of_frequently_atTop
      ((not_eventually.1 c).and_eventually hR)
    obtain ⟨x, _, μ, μm, tx⟩ := (isCompact_Icc (a := b) (b := R)).tendsto_subseq (x := fun n => V (τ n))
      (fun n => ⟨(not_le.1 (hτ n).1).le, (hτ n).2.le⟩)
    -- contradiction with local uniform convergence to zero
    have inv : Tendsto (fun n => H' (σ (τ (μ n))) (V (τ (μ n)))) atTop (𝓝 0) := by
      have key : ∀ ε > 0, ∀ᶠ n in atTop, |H' (σ (τ (μ n))) (V (τ (μ n)))| < ε := by
        intro ε ε0
        obtain ⟨δ, δ0, hδ⟩ := cn_small_mod (qs := fun _ => q) h (fun _ => h) tendsto_const_nhds
          (f := fun n v => H' n v) A0 (e := fun n => 2 * e n) (by simpa using e0.const_mul 2) modH (ε / 3) (by positivity)
        have a := tF (fun _ => x) x tendsto_const_nhds
        rw [F0] at a
        have m : Tendsto (fun n => τ (μ n)) atTop atTop := τm.tendsto_atTop.comp μm.tendsto_atTop
        have b1 := Metric.tendsto_nhds.1 (a.comp m) (ε / 3) (by positivity)
        have b2 := (σm.tendsto_atTop.comp m).eventually hδ
        have b3 := Metric.tendsto_nhds.1 tx δ δ0
        filter_upwards [b1, b2, b3] with n c1 c2 c3
        rw [Real.dist_eq] at c3
        have := c2 x (V (τ (μ n)) - x) c3
        rw [add_sub_cancel] at this
        simp only [Function.comp, Real.dist_eq, sub_zero] at c1 this
        have t := abs_sub_abs_le_abs_sub (H' (σ (τ (μ n))) (V (τ (μ n)))) (H' (σ (τ (μ n))) x)
        linarith
      refine Metric.tendsto_nhds.2 fun ε ε0 => (key ε ε0).mono fun n hn => ?_
      rwa [Real.dist_eq, sub_zero]
    have := ge_of_tendsto inv.abs (Eventually.of_forall fun n => (hV (τ (μ n))).le)
    norm_num at this
  -- translate to these points
  obtain ⟨σ2, F2, σ2m, cF2, tF2⟩ := cn_arz (f := fun n v => H' (σ n) (v + V n)) (M := 1) (fun n v => bd _ _) (by
    intro ε ε0
    obtain ⟨δ, δ0, hδ⟩ := cn_small_mod (qs := fun _ => q) h (fun _ => h) tendsto_const_nhds
      (f := fun n v => H' n v) A0 (e := fun n => 2 * e n) (by simpa using e0.const_mul 2) modH ε ε0
    refine ⟨δ, δ0, (σm.tendsto_atTop.eventually hδ).mono fun n hn v t ht => ?_⟩
    have := hn (v + V n) t ht
    rwa [show v + V n + t = v + t + V n by ring] at this)
  set N : ℕ → ℕ := fun n => σ (σ2 n) with hN
  have Nm : Tendsto N atTop atTop := σm.tendsto_atTop.comp σ2m.tendsto_atTop
  set W : ℕ → ℝ := fun n => V (σ2 n) with hW
  have Wm : Tendsto W atTop atBot := left.comp σ2m.tendsto_atTop
  set T : ℕ → ℝ → ℝ := fun n v => H' (N n) (v + W n) with hT
  have pt : ∀ v, Tendsto (fun n => T n v) atTop (𝓝 (F2 v)) := fun v => tF2 (fun _ => v) v tendsto_const_nhds
  have F2b : ∀ v, |F2 v| ≤ 1 := fun v => le_of_tendsto (pt v).abs (Eventually.of_forall fun n => bd _ _)
  have F20 : 1/2 ≤ |F2 0| :=
    ge_of_tendsto (pt 0).abs (Eventually.of_forall fun n => by
      simp only [hT, zero_add]; exact (hV (σ2 n)).le)
  -- the limit equation
  have tsN : Tendsto (fun n => S' (N n)) atTop (𝓝 s0) := ts.comp Nm
  have cT1 : ∀ n, Continuous (T n) := fun n => (H' (N n)).continuous.comp (by fun_prop)
  have shift : ∀ (v c : ℝ), Tendsto (fun n => v + W n + c) atTop atBot := fun v c =>
    tendsto_atBot_add_const_right _ _ (tendsto_atBot_add_const_left _ _ Wm)
  have cGlim : Tendsto (fun u => G u) atBot (𝓝 (cc0 q)⁻¹) := by
    have hK : ∀ r ∈ ({q} : Set (ℝ × ℝ)), 0 < r.2 ∧ r.2 < r.1 ∧ r.1 + r.2 < 1 := fun r hr => by
      rw [mem_singleton_iff.1 hr]; exact h
    have g : Tendsto (fun u => G u / cw u) atBot (𝓝 (cc0 q)⁻¹) := by
      refine Metric.tendsto_nhds.2 fun ε ε0 => ?_
      obtain ⟨R, hR⟩ := cn_left isCompact_singleton hK (ε / 2) (by positivity)
      refine (eventually_le_atBot R).mono fun u hu => ?_
      rw [Real.dist_eq]
      exact (hR q rfl h G s u hu).trans_lt (by linarith)
    have w : Tendsto cw atBot (𝓝 1) := by
      have := ((tendsto_exp_atBot.const_add (1:ℝ)).pow 3)
      unfold cw
      simpa using this
    have := g.mul w
    rw [mul_one] at this
    exact this.congr fun u => div_mul_cancel₀ _ (cw_pos u).ne'
  have limD : ∀ v, Tendsto (fun n => cY (ch q) (H' (N n)) (v + W n)) atTop (𝓝 (cY (ch q) F2 v)) := by
    intro v
    have e1 : ∀ n, cY (ch q) (H' (N n)) (v + W n) = ∫ r in Ioi (0:ℝ), exp (-(ch q * r)) * T n (v - r) := fun n => by
      unfold cY
      congr 1; funext r
      simp only [hT]
      rw [show v + W n - r = v - r + W n by ring]
    simp only [e1]
    have ib : IntegrableOn (fun r => exp (-(ch q * r))) (Ioi 0) := by
      simpa only [neg_mul] using exp_neg_integrableOn_Ioi 0 h0
    unfold cY
    refine tendsto_integral_of_dominated_convergence (fun r => exp (-(ch q * r))) (fun n => ?_) ib
      (fun n => Eventually.of_forall fun r => ?_) (Eventually.of_forall fun r => (pt _).const_mul _)
    · exact ((show Continuous fun r => exp (-(ch q * r)) by fun_prop).mul
        ((cT1 n).comp (by fun_prop))).aestronglyMeasurable
    · rw [norm_mul, Real.norm_of_nonneg (exp_pos _).le]
      exact mul_le_of_le_one_right (exp_pos _).le (bd _ _)
  have := cn_finite h.1 h.2.1 h.2.2
  have mT : ∀ (g : ℝ × ℝ → ℝ), Measurable g → ∀ v n, AEStronglyMeasurable (fun p => T n (v + g p)) (cmeas q) :=
    fun g mg v n => ((cT1 n).measurable.comp (mg.const_add v)).aestronglyMeasurable
  have l1 : Measurable (fun p : ℝ × ℝ => log p.1) := measurable_log.comp measurable_fst
  have l2 : Measurable (fun p : ℝ × ℝ => log p.2) := measurable_log.comp measurable_snd
  have dom : ∀ (g : ℝ × ℝ → ℝ), Measurable g → ∀ v,
      Tendsto (fun n => ∫ p, T n (v + g p) ∂cmeas q) atTop (𝓝 (∫ p, F2 (v + g p) ∂cmeas q)) := fun g mg v =>
    tendsto_integral_of_dominated_convergence (fun _ => 1) (fun n => mT g mg v n) (integrable_const _)
      (fun n => Eventually.of_forall fun p => bd _ _) (Eventually.of_forall fun p => pt _)
  have limK : ∀ v, Tendsto (fun n => cKK q h (H' (N n)) (v + W n)) atTop
      (𝓝 ((cc0 q)⁻¹ * ∫ p, (F2 (v + log p.1) + F2 (v + log p.2)) ∂cmeas q)) := by
    intro v
    have e1 : ∀ n, cKK q h (H' (N n)) (v + W n)
        = (cc0 q)⁻¹ * ((∫ p, T n (v + log p.1) ∂cmeas q) + ∫ p, T n (v + log p.2) ∂cmeas q) := fun n => by
      have i : ∀ g : ℝ × ℝ → ℝ, Measurable g → Integrable (fun p => T n (v + g p)) (cmeas q) := fun g mg =>
        (integrable_const (1:ℝ)).mono' (mT g mg v n) (Eventually.of_forall fun p => bd _ _)
      rw [cKK_int, ← integral_add (i _ l1) (i _ l2)]
      congr 1
      refine integral_congr_ae (Eventually.of_forall fun p => ?_)
      simp only [hT]
      rw [add_right_comm v (log p.1), add_right_comm v (log p.2)]
    have i : ∀ g : ℝ × ℝ → ℝ, Measurable g → Integrable (fun p => F2 (v + g p)) (cmeas q) := fun g mg =>
      (integrable_const (1:ℝ)).mono' (cF2.measurable.comp (mg.const_add v)).aestronglyMeasurable
        (Eventually.of_forall fun p => F2b _)
    simp only [e1]
    rw [integral_add (i _ l1) (i _ l2)]
    exact ((dom _ l1 v).add (dom _ l2 v)).const_mul _
  have limA : ∀ (v : ℝ) (i j : ℝ × ℝ → ℝ), Measurable i → Measurable j → ∀ (F L : ℕ → ℝ × ℝ → ℝ) (M : ℝ)
      (f : ℝ × ℝ → ℝ),
      (∀ n, Measurable (F n)) → (∀ n, Measurable (L n)) → (∀ n p, |F n p| ≤ ‖G‖) → (∀ n p, |L n p| ≤ 1) →
      (∀ p, Tendsto (fun n => F n p * L n p) atTop (𝓝 (f p))) →
      Tendsto (fun n => ∫ y, ckap q y * cW (v + W n) y * (F n y * L n y)) atTop (𝓝 (∫ y, ckap q y * f y)) := by
    intro v _ _ _ _ F L _ f mF mL bF bL tend
    refine tendsto_integral_of_dominated_convergence (fun y => ckap q y * ‖G‖) (fun n => ?_)
      ((cn_kap_integrable h).mul_const _) (fun n => Eventually.of_forall fun y => ?_)
      (Eventually.of_forall fun y => ?_)
    · exact (((ckap_meas q).mul (cW_meas _)).mul ((mF n).mul (mL n))).aestronglyMeasurable
    · rw [norm_mul, Real.norm_of_nonneg (mul_nonneg (ckap_nn _ _) (cW_pos _ _).le), norm_mul, Real.norm_eq_abs,
        Real.norm_eq_abs]
      have b : |F n y| * |L n y| ≤ ‖G‖ := (mul_le_mul (bF n y) (bL n y) (abs_nonneg _) (norm_nonneg _)).trans_eq
        (mul_one _)
      refine mul_le_mul ?_ b (mul_nonneg (abs_nonneg _) (abs_nonneg _)) (ckap_nn _ _)
      rcases eq_or_ne (ckap q y) 0 with z | z
      · rw [z, zero_mul]
      exact mul_le_of_le_one_right (ckap_nn _ _) (cW_le (ckap_supp z))
    · have w : Tendsto (fun n => cW (v + W n) y) atTop (𝓝 1) := by
        have one : Tendsto cw atBot (𝓝 1) := by
          have := ((tendsto_exp_atBot.const_add (1:ℝ)).pow 3)
          unfold cw
          simpa using this
        have a := one.comp (tendsto_atBot_add_const_left _ v Wm)
        have b := one.comp (shift v y.1)
        have c := one.comp (shift v y.2)
        have := a.div (b.mul c) (by norm_num)
        rw [mul_one, div_one] at this
        exact this
      have := (w.const_mul (ckap q y)).mul (tend y)
      rwa [mul_one] at this
  have limB : ∀ v, Tendsto (fun n => cI q cW G (H' (N n)) (v + W n) + cI q cW (H' (N n)) G (v + W n)) atTop
      (𝓝 ((cc0 q)⁻¹ * ∫ p, (F2 (v + log p.1) + F2 (v + log p.2)) ∂cmeas q)) := by
    intro v
    have mG := G.continuous.measurable
    have m1 : ∀ n, Measurable (fun y : ℝ × ℝ => G (v + W n + y.1)) := fun n => mG.comp (by fun_prop)
    have m2 : ∀ n, Measurable (fun y : ℝ × ℝ => G (v + W n + y.2)) := fun n => mG.comp (by fun_prop)
    have h1 : ∀ n, Measurable (fun y : ℝ × ℝ => T n (v + y.1)) := fun n => (cT1 n).measurable.comp (by fun_prop)
    have h2 : ∀ n, Measurable (fun y : ℝ × ℝ => T n (v + y.2)) := fun n => (cT1 n).measurable.comp (by fun_prop)
    have gb : ∀ u, |G u| ≤ ‖G‖ := fun u => G.norm_coe_le_norm u
    have a := limA v (fun _ => 0) (fun _ => 0) measurable_const measurable_const (fun n y => G (v + W n + y.1))
      (fun n y => T n (v + y.2)) 0 (fun y => (cc0 q)⁻¹ * F2 (v + y.2)) m1 h2 (fun n p => gb _) (fun n p => bd _ _)
      (fun y => (cGlim.comp (shift v y.1)).mul (pt _))
    have b := limA v (fun _ => 0) (fun _ => 0) measurable_const measurable_const (fun n y => G (v + W n + y.2))
      (fun n y => T n (v + y.1)) 0 (fun y => (cc0 q)⁻¹ * F2 (v + y.1)) m2 h1 (fun n p => gb _) (fun n p => bd _ _)
      (fun y => (cGlim.comp (shift v y.2)).mul (pt _))
    have i : ∀ g : ℝ × ℝ → ℝ, Measurable g → Integrable (fun p => F2 (v + g p)) (cmeas q) := fun g mg =>
      (integrable_const (1:ℝ)).mono' (cF2.measurable.comp (mg.const_add v)).aestronglyMeasurable
        (Eventually.of_forall fun p => F2b _)
    have lim := a.add b
    have val : (∫ y, ckap q y * ((cc0 q)⁻¹ * F2 (v + y.2))) + (∫ y, ckap q y * ((cc0 q)⁻¹ * F2 (v + y.1)))
        = (cc0 q)⁻¹ * ∫ p, (F2 (v + log p.1) + F2 (v + log p.2)) ∂cmeas q := by
      rw [cn_kap_int q (fun y => (cc0 q)⁻¹ * F2 (v + y.2)), cn_kap_int q (fun y => (cc0 q)⁻¹ * F2 (v + y.1)),
        integral_const_mul, integral_const_mul, integral_add (i _ l1) (i _ l2)]
      ring
    rw [val] at lim
    refine lim.congr fun n => ?_
    unfold cI
    congr 1
    · congr 1; funext y
      simp only [hT]
      rw [add_right_comm v (W n) y.2]
    · congr 1; funext y
      simp only [hT]
      rw [add_right_comm v (W n) y.1]
      ring
  have al : ∀ (f : unitInterval → ℝ), Continuous f → Tendsto (fun n => f (S' (N n))) atTop (𝓝 (f s0)) :=
    fun f cf => (cf.tendsto s0).comp tsN
  have eqn : ∀ v, F2 v = cal s0 * (2 * ch q * cY (ch q) F2 v)
      + (cbe s0 + cga s0) * ((cc0 q)⁻¹ * ∫ p, (F2 (v + log p.1) + F2 (v + log p.2)) ∂cmeas q) := by
    intro v
    have chi : ∀ᶠ n in atTop, cchi (v + W n) = 1 :=
      ((tendsto_atBot_add_const_left _ v Wm).eventually (eventually_le_atBot (-1))).mono fun n hn => cchi_left hn
    have rhs : Tendsto (fun n => cAs q h G (S' (N n)) (H' (N n)) (v + W n)) atTop
        (𝓝 (cal s0 * (2 * ch q * cY (ch q) F2 v)
          + cbe s0 * ((cc0 q)⁻¹ * ∫ p, (F2 (v + log p.1) + F2 (v + log p.2)) ∂cmeas q)
          + cga s0 * ((cc0 q)⁻¹ * ∫ p, (F2 (v + log p.1) + F2 (v + log p.2)) ∂cmeas q))) := by
      have a := (al _ cal_cont).mul ((limD v).const_mul (2 * ch q))
      have b := (al _ cbe_cont).mul (limK v)
      have c := (al _ cga_cont).mul (limB v)
      refine ((a.add b).add c).congr' (chi.mono fun n hn => ?_)
      dsimp only
      rw [cAs_apply, hn, one_mul, one_mul]
    have diff : Tendsto (fun n => H' (N n) (v + W n) - cAs q h G (S' (N n)) (H' (N n)) (v + W n)) atTop (𝓝 0) :=
      squeeze_zero_norm (fun n => res (N n) (v + W n)) (e0.comp Nm)
    have lhs := diff.add rhs
    rw [zero_add] at lhs
    have := tendsto_nhds_unique (pt v) (lhs.congr fun n => sub_add_cancel _ _)
    rw [this]; ring
  have zero : ∀ v, F2 v = 0 := by
    obtain ⟨a0, b0, g0, a1, b1, g1⟩ := cw_nonneg3 s0
    have t1 : cbe s0 + cga s0 = 1 - cal s0 := by unfold cbe; ring
    refine cn_rigid (q := q) h.1 h.2.1 h.2.2 (t := cbe s0 + cga s0) (by linarith) (by linarith) cF2 F2b fun v => ?_
    have := eqn v
    have e : 1 - (cbe s0 + cga s0) = cal s0 := by rw [t1]; ring
    rw [e]
    change F2 v = (cbe s0 + cga s0) * ((cc0 q)⁻¹ * ∫ p, (F2 (v + log p.1) + F2 (v + log p.2)) ∂cmeas q)
      + cal s0 * (2 * ch q * cY (ch q) F2 v)
    linear_combination this
  rw [zero, abs_zero] at F20
  norm_num at F20

/-- the derivative at every solution is an isomorphism -/
lemma cn_bij {q : ℝ × ℝ} {h : Adq q} (inj : InjAt q.1 q.2) {G : ℝ →ᵇ ℝ} (s : Csol q h G) :
    Function.Bijective (cT (cB q h) (cell q h) G) := by
  obtain ⟨N, δ, δ0, low⟩ := cn_lower h s
  set ev : (ℝ →ᵇ ℝ) →L[ℝ] (Fin N → ℝ) := ContinuousLinearMap.pi fun i =>
    BoundedContinuousFunction.evalCLM ℝ ((Denumerable.ofNat ℚ i : ℚ) : ℝ) with hev
  set X0 : Submodule ℝ (ℝ →ᵇ ℝ) := LinearMap.ker ev.toLinearMap with hX
  have : Module.Finite ℝ ((ℝ →ᵇ ℝ) ⧸ X0) := Module.Finite.equiv ev.toLinearMap.quotKerEquivRange.symm
  have T0 : cTs q h G 0 = (ContinuousLinearMap.id ℝ (ℝ →ᵇ ℝ) - cD (ch q) (ch_pos h)).prod (cell q h) := by
    have a : cal 0 = 1 := by unfold cal; simp
    have c : cga 0 = 0 := by unfold cga; simp
    have b : cbe 0 = 0 := by unfold cbe; rw [a, c]; ring
    unfold cTs cAs
    rw [a, b, c, one_smul, zero_smul, zero_smul, add_zero, add_zero]
  have T1 : cTs q h G 1 = cT (cB q h) (cell q h) G := by
    have a : cal 1 = 0 := by unfold cal; norm_num
    have c : cga 1 = 1 := by unfold cga; norm_num
    have b : cbe 1 = 0 := by unfold cbe; rw [a, c]; ring
    unfold cTs cAs cT cA
    rw [a, b, c, one_smul, zero_smul, zero_smul, zero_add, zero_add, sub_sub]
  rw [← T1]
  refine cont_method (cTs_cont q h G) (X₀ := X0) (ContinuousLinearMap.isClosed_ker ev) δ0
    (fun t H hH => low t H fun i hi => ?_) (by rw [T0]; exact cn_T0 h) (by rw [T1]; exact cn_inj inj s)
  exact congrFun (LinearMap.mem_ker.1 hH) ⟨i, hi⟩

/-! ### compactness of the solutions -/
lemma cn_bounded {K : Set (ℝ × ℝ)} (hK : IsCompact K) (hA : ∀ q ∈ K, 0 < q.2 ∧ q.2 < q.1 ∧ q.1 + q.2 < 1) :
    ∃ M, 0 ≤ M ∧ ∀ q ∈ K, ∀ (h : Adq q) (G : ℝ →ᵇ ℝ), Csol q h G → ‖G‖ ≤ M := by
  obtain ⟨E, hE⟩ := env_bound hK hA
  refine ⟨max E 0, le_max_right _ _, fun q hq h G s => ?_⟩
  refine (BoundedContinuousFunction.norm_le (le_max_right _ _)).2 fun v => ?_
  rw [Real.norm_of_nonneg (s.1 v)]
  refine (cn_allpos G.continuous (C := E) ?_ v).trans (le_max_left _ _)
  filter_upwards [hE q hq _ (cn_Pr s), ae_restrict_mem measurableSet_Ioi] with x h1 (x0 : 0 < x)
  have w : cw (log x) = (1 + x) ^ 3 := by unfold cw; rw [exp_log x0]
  have px : (0:ℝ) < x ^ (-1 - q.1 - q.2) := rpow_pos_of_pos x0 _
  have e3 : (1 + x) ^ (-3:ℝ) = ((1 + x) ^ 3)⁻¹ := by
    rw [rpow_neg (by linarith)]; congr 1; exact_mod_cast rpow_natCast (1 + x) 3
  simp only [cphi, abs_of_pos x0, w] at h1
  rw [e3, show E * x ^ (-1 - q.1 - q.2) * ((1 + x) ^ 3)⁻¹ = (E / (1 + x) ^ 3) * x ^ (-1 - q.1 - q.2) by ring] at h1
  have := le_of_mul_le_mul_right h1 px
  exact (div_le_div_iff_of_pos_right (by positivity)).1 this

lemma cn_cpt {K : Set (ℝ × ℝ)} (hK : IsCompact K) (hA : ∀ q ∈ K, 0 < q.2 ∧ q.2 < q.1 ∧ q.1 + q.2 < 1)
    {qs : ℕ → ℝ × ℝ} {q : ℝ × ℝ} (qm : ∀ n, qs n ∈ K) (q0 : q ∈ K) (h : Adq q) (hs : ∀ n, Adq (qs n))
    (lim : Tendsto qs atTop (𝓝 q)) (G : ℕ → ℝ →ᵇ ℝ) (sol : ∀ n, Csol (qs n) (hs n) (G n)) :
    ∃ (σ : ℕ → ℕ) (G0 : ℝ →ᵇ ℝ), StrictMono σ ∧ Csol q h G0 ∧ Tendsto (G ∘ σ) atTop (𝓝 G0) := by
  obtain ⟨M, M0, hM⟩ := cn_bounded hK hA
  have bd : ∀ n v, |G n v| ≤ M := fun n v => ((G n).norm_coe_le_norm v).trans (hM _ (qm n) (hs n) _ (sol n))
  have eqn : ∀ n v, G n v = cI (qs n) cW (G n) (G n) v := fun n v => by
    conv_lhs => rw [(sol n).2.1]
    rfl
  obtain ⟨σ, F, σm, cF, tF⟩ := cn_arz (f := fun n v => G n v) bd
    (cn_small_mod h hs lim (f := fun n v => G n v) (A := M * M) (mul_nonneg M0 M0) (e := fun _ => 0)
      tendsto_const_nhds (fun n v t => by
        have m0 : 0 ≤ cmod (qs n) t :=
          add_nonneg (mul_nonneg (exp_pos _).le (integral_nonneg fun _ => abs_nonneg _))
            (mul_nonneg (sub_nonneg.2 (one_le_exp (by positivity))) measureReal_nonneg)
        have a := cI_mod (hs n) cwm_W (G n) (G n) v t
        rw [← eqn, ← eqn] at a
        have nb := hM _ (qm n) (hs n) _ (sol n)
        have b := a.trans (mul_le_mul_of_nonneg_right (mul_le_mul nb nb (norm_nonneg _) M0) m0)
        rw [add_zero]
        exact b.trans (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (abs_nonneg t)) (mul_nonneg M0 M0))))
  have pt : ∀ v, Tendsto (fun n => G (σ n) v) atTop (𝓝 (F v)) := fun v => tF (fun _ => v) v tendsto_const_nhds
  have Fb : ∀ v, |F v| ≤ M := fun v => le_of_tendsto (pt v).abs (Eventually.of_forall fun n => bd _ _)
  set G0 : ℝ →ᵇ ℝ := BoundedContinuousFunction.ofNormedAddCommGroup F cF M Fb with hG0
  have F0 : ∀ v, 0 ≤ F v := fun v => ge_of_tendsto (pt v) (Eventually.of_forall fun n => (sol _).1 v)
  have lq : Tendsto (fun n => qs (σ n)) atTop (𝓝 q) := lim.comp σm.tendsto_atTop
  have kt := cn_kap_tendsto h (fun n => hs (σ n)) lq
  have c0 := (cn_c0 h.1 h.2.1 h.2.2).2
  have ct : Tendsto (fun n => cc0 (qs (σ n))) atTop (𝓝 (cc0 q)) := by
    refine tendsto_iff_norm_sub_tendsto_zero.2 (squeeze_zero (fun _ => norm_nonneg _) (fun n => ?_) kt)
    rw [← cn_kap_total, ← cn_kap_total, ← integral_sub (cn_kap_integrable (hs _)) (cn_kap_integrable h)]
    exact norm_integral_le_integral_norm _
  -- the equation in the limit
  have eq0 : ∀ v, F v = cI q cW G0 G0 v := by
    intro v
    have a : Tendsto (fun n => cI q cW (G (σ n)) (G (σ n)) v) atTop (𝓝 (cI q cW G0 G0 v)) := by
      unfold cI
      refine tendsto_integral_of_dominated_convergence (fun y => ckap q y * (M * M))
        (fun n => cI_meas cwt_W _ _ v) ((cn_kap_integrable h).mul_const _)
        (fun n => Eventually.of_forall fun y => ?_) (Eventually.of_forall fun y => ?_)
      · have nb := hM _ (qm (σ n)) (hs _) _ (sol _)
        exact (cI_bound cwt_W _ _ v y).trans
          (mul_le_mul_of_nonneg_left (mul_le_mul nb nb (norm_nonneg _) M0) (ckap_nn _ _))
      · exact ((pt _).mul (pt _)).const_mul _
    have b : Tendsto (fun n => cI (qs (σ n)) cW (G (σ n)) (G (σ n)) v - cI q cW (G (σ n)) (G (σ n)) v) atTop (𝓝 0) := by
      refine squeeze_zero_norm (a := fun n => (∫ y, |ckap (qs (σ n)) y - ckap q y|) * (M * M)) (fun n => ?_)
        (by simpa using kt.mul_const (M * M))
      have nb := hM _ (qm (σ n)) (hs _) _ (sol _)
      refine (cOp_dist (hs (σ n)) h cwt_W (cW_or _ _) _ _ v).trans ?_
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left (mul_le_mul nb nb (norm_nonneg _) M0) (integral_nonneg fun _ => abs_nonneg _)
    have c := b.add a
    rw [zero_add] at c
    exact tendsto_nhds_unique (pt v) (c.congr fun n => by rw [sub_add_cancel, ← eqn])
  -- uniform convergence
  have unif : Tendsto (G ∘ σ) atTop (𝓝 G0) := by
    refine Metric.tendsto_nhds.2 fun ε ε0 => ?_
    -- right tail
    obtain ⟨R, hR⟩ := cn_far h (fun n => hs (σ n)) lq (ε / (4 * (M * M + 1))) (by positivity)
    have right : ∀ᶠ n in atTop, ∀ v ≥ R, |G (σ n) v - F v| ≤ ε / 2 := by
      filter_upwards [hR] with n hn v hv
      have small : ∀ m, (∀ w ≥ R, ∫ y, ckap (qs (σ m)) y * cW w y ≤ ε / (4 * (M * M + 1))) → |G (σ m) v| ≤ ε / 4 := by
        intro m hm
        have i : Integrable (fun y => ckap (qs (σ m)) y * cW v y) := by
          have := cI_int (hs (σ m)) cwt_W cone cone v
          simpa [cone] using this
        have nb := hM _ (qm (σ m)) (hs _) _ (sol _)
        have a : |G (σ m) v| ≤ (∫ y, ckap (qs (σ m)) y * cW v y) * (M * M) := by
          rw [eqn, ← Real.norm_eq_abs, ← integral_mul_const]
          refine norm_integral_le_of_norm_le (i.mul_const _) (Eventually.of_forall fun y => ?_)
          rw [norm_mul, Real.norm_of_nonneg (mul_nonneg (ckap_nn _ _) (cW_pos _ _).le), norm_mul]
          exact mul_le_mul_of_nonneg_left (mul_le_mul (((G (σ m)).norm_coe_le_norm _).trans nb)
            (((G (σ m)).norm_coe_le_norm _).trans nb) (norm_nonneg _) M0) (mul_nonneg (ckap_nn _ _) (cW_pos _ _).le)
        refine a.trans ((mul_le_mul_of_nonneg_right (hm v hv) (mul_nonneg M0 M0)).trans ?_)
        rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
        nlinarith
      have a := small n hn
      have b : |F v| ≤ ε / 4 := le_of_tendsto (pt v).abs (hR.mono fun m hm => small m hm)
      have := abs_sub (G (σ n) v) (F v)
      linarith
    -- left tail
    obtain ⟨T, hT⟩ := cn_left hK hA (ε / (8 * 2 ^ 3)) (by positivity)
    set T' := min T 0 with hT'
    have left : ∀ᶠ n in atTop, ∀ v ≤ T', |G (σ n) v - F v| ≤ ε / 2 := by
      have inv : Tendsto (fun n => (cc0 (qs (σ n)))⁻¹) atTop (𝓝 (cc0 q)⁻¹) := ct.inv₀ c0.ne'
      filter_upwards [Metric.tendsto_nhds.1 inv (ε / (8 * 2 ^ 3)) (by positivity)] with n hn v hv
      have wle : cw v ≤ 2 ^ 3 := by
        unfold cw
        refine pow_le_pow_left₀ (by positivity) ?_ 3
        have := exp_le_one_iff.2 (hv.trans (min_le_right _ _))
        linarith
      have w0 := cw_pos v
      have a := hT _ (qm (σ n)) (hs _) _ (sol _) v (hv.trans (min_le_left _ _))
      have b : |F v / cw v - (cc0 q)⁻¹| ≤ ε / (8 * 2 ^ 3) :=
        le_of_tendsto (((pt v).div_const (cw v)).sub inv).abs (Eventually.of_forall fun m =>
          hT _ (qm (σ m)) (hs _) _ (sol _) v (hv.trans (min_le_left _ _)))
      rw [Real.dist_eq] at hn
      have d : |G (σ n) v / cw v - F v / cw v| ≤ 3 * (ε / (8 * 2 ^ 3)) := by
        have t1 := abs_sub_le (G (σ n) v / cw v) (cc0 (qs (σ n)))⁻¹ (F v / cw v)
        have t2 := abs_sub_le (cc0 (qs (σ n)))⁻¹ (cc0 q)⁻¹ (F v / cw v)
        rw [abs_sub_comm (cc0 q)⁻¹] at t2
        linarith
      rw [div_sub_div_same, abs_div, abs_of_pos w0, div_le_iff₀ w0] at d
      refine d.trans ?_
      have := mul_le_mul_of_nonneg_left wle (show 0 ≤ 3 * (ε / (8 * 2 ^ 3)) by positivity)
      linarith
    -- middle
    have middle : ∀ᶠ n in atTop, ∀ v ∈ Icc T' R, |G (σ n) v - F v| ≤ ε / 2 := by
      by_contra c
      obtain ⟨τ, τm, hτ⟩ := extraction_of_frequently_atTop (not_eventually.1 c)
      push Not at hτ
      choose V hV far using hτ
      obtain ⟨x, _, μ, μm, tx⟩ := (isCompact_Icc (a := T') (b := R)).tendsto_subseq (x := V) hV
      have a : Tendsto (fun n => G (σ (τ (μ n))) (V (μ n))) atTop (𝓝 (F x)) := by
        refine Metric.tendsto_nhds.2 fun e e0 => ?_
        have ec := cn_small_mod h hs lim (f := fun n v => G n v) (A := M * M) (mul_nonneg M0 M0) (e := fun _ => 0)
          tendsto_const_nhds (fun n v t => by
            have m0 : 0 ≤ cmod (qs n) t :=
              add_nonneg (mul_nonneg (exp_pos _).le (integral_nonneg fun _ => abs_nonneg _))
                (mul_nonneg (sub_nonneg.2 (one_le_exp (by positivity))) measureReal_nonneg)
            have a := cI_mod (hs n) cwm_W (G n) (G n) v t
            rw [← eqn, ← eqn] at a
            have nb := hM _ (qm n) (hs n) _ (sol n)
            have b := a.trans (mul_le_mul_of_nonneg_right (mul_le_mul nb nb (norm_nonneg _) M0) m0)
            rw [add_zero]
            exact b.trans (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (abs_nonneg t)) (mul_nonneg M0 M0)))
          (e / 3) (by positivity)
        obtain ⟨δ, δ0, hδ⟩ := ec
        have m : Tendsto (fun n => σ (τ (μ n))) atTop atTop :=
          σm.tendsto_atTop.comp (τm.tendsto_atTop.comp μm.tendsto_atTop)
        have p := Metric.tendsto_nhds.1 ((pt x).comp (τm.tendsto_atTop.comp μm.tendsto_atTop)) (e / 3) (by positivity)
        filter_upwards [m.eventually hδ, p, Metric.tendsto_nhds.1 tx δ δ0] with n c1 c2 c3
        simp only [Function.comp, Real.dist_eq] at c2 c3 ⊢
        have := c1 x (V (μ n) - x) c3
        rw [add_sub_cancel] at this
        have t := abs_sub_le (G (σ (τ (μ n))) (V (μ n))) (G (σ (τ (μ n))) x) (F x)
        linarith
      have b : Tendsto (fun n => F (V (μ n))) atTop (𝓝 (F x)) := (cF.tendsto x).comp tx
      have z := (a.sub b).abs
      rw [sub_self, abs_zero] at z
      have := ge_of_tendsto z (Eventually.of_forall fun n => (far (μ n)).le)
      linarith
    filter_upwards [right, left, middle] with n h1 h2 h3
    have : dist (G (σ n)) G0 ≤ ε / 2 := by
      refine (BoundedContinuousFunction.dist_le (by positivity)).2 fun v => ?_
      rw [Real.dist_eq]
      change |G (σ n) v - F v| ≤ ε / 2
      rcases le_total R v with c | c
      · exact h1 v c
      rcases le_total v T' with d | d
      · exact h2 v d
      exact h3 v ⟨d, c⟩
    exact this.trans_lt (by linarith)
  refine ⟨σ, G0, σm, ⟨F0, ?_, ?_⟩, unif⟩
  · ext v; exact eq0 v
  · have a : Tendsto (fun n => cell (qs (σ n)) (hs (σ n)) (G (σ n))) atTop (𝓝 (cell q h G0)) :=
      (isBoundedBilinearMap_apply.continuous.tendsto (cell q h, G0)).comp
        ((cell_tendsto h (fun n => hs (σ n)) lq).prodMk_nhds unif)
    exact tendsto_nhds_unique a (tendsto_const_nhds.congr fun n => ((sol (σ n)).2.2).symm)

/-- solutions of nearby equations close to a solution are nonnegative -/
lemma cn_stab {qs : ℕ → ℝ × ℝ} {q : ℝ × ℝ} (h : Adq q) (hs : ∀ n, Adq (qs n)) (lim : Tendsto qs atTop (𝓝 q))
    (G : ℕ → ℝ →ᵇ ℝ) (G0 : ℝ →ᵇ ℝ) (s0 : Csol q h G0) (tG : Tendsto G atTop (𝓝 G0))
    (eq : ∀ n, G n = cB (qs n) (hs n) (G n) (G n)) : ∀ᶠ n in atTop, ∀ v, 0 ≤ G n v := by
  set M := ‖G0‖ + 1 with hM
  have M0 : 0 < M := by positivity
  have nb : ∀ᶠ n in atTop, ‖G n‖ ≤ M := tG.norm.eventually (Iic_mem_nhds (by linarith))
  obtain ⟨R, hR⟩ := cn_far h hs lim (1 / (4 * M)) (by positivity)
  have hK : ∀ r ∈ ({q} : Set (ℝ × ℝ)), 0 < r.2 ∧ r.2 < r.1 ∧ r.1 + r.2 < 1 := fun r hr => by
    rw [mem_singleton_iff.1 hr]; exact h
  have c0 := (cn_c0 h.1 h.2.1 h.2.2).2
  obtain ⟨T, hT⟩ := cn_left isCompact_singleton hK ((cc0 q)⁻¹ / 2) (by positivity)
  have low : ∃ m > 0, ∀ v ≤ R, m ≤ G0 v := by
    have l : ∀ v ≤ T, (cc0 q)⁻¹ / 2 ≤ G0 v := fun v hv => by
      have a := (abs_le.1 (hT q rfl h G0 s0 v hv)).1
      have b : (cc0 q)⁻¹ / 2 ≤ G0 v / cw v := by linarith
      exact b.trans (div_le_self (s0.1 v) (cw_ge v))
    have ne : (Icc (min T R) R).Nonempty := nonempty_Icc.2 (min_le_right _ _)
    obtain ⟨x, _, mn⟩ := isCompact_Icc.exists_isMinOn ne G0.continuous.continuousOn
    refine ⟨min ((cc0 q)⁻¹ / 2) (G0 x), lt_min (by positivity) (cn_pos s0 x), fun v hv => ?_⟩
    rcases le_total v T with c | c
    · exact (min_le_left _ _).trans (l v c)
    · exact (min_le_right _ _).trans (mn ⟨(min_le_left _ _).trans c, hv⟩)
  obtain ⟨m, m0, low⟩ := low
  filter_upwards [nb, hR, Metric.tendsto_nhds.1 tG m m0] with n h1 h2 h3
  have left : ∀ v ≤ R, 0 ≤ G n v := fun v hv => by
    have a := (BoundedContinuousFunction.dist_coe_le_dist (f := G n) (g := G0) v).trans_lt h3
    rw [Real.dist_eq, abs_lt] at a
    have := low v hv
    linarith [a.1]
  -- the negative part
  set P : Set ℝ := range fun v => max 0 (-(G n v)) with hP
  have bdd : BddAbove P := ⟨‖G n‖, by
    rintro _ ⟨v, rfl⟩
    exact max_le (norm_nonneg _) ((neg_le_abs _).trans ((G n).norm_coe_le_norm v))⟩
  set N := sSup P with hN
  have le : ∀ v, -(G n v) ≤ N := fun v => (le_max_right _ _).trans (le_csSup bdd ⟨v, rfl⟩)
  have N0 : 0 ≤ N := (le_max_left _ _).trans (le_csSup bdd ⟨0, rfl⟩)
  have half : N ≤ N / 2 := by
    refine csSup_le (range_nonempty _) ?_
    rintro _ ⟨v, rfl⟩
    refine max_le (by positivity) ?_
    rcases le_total v R with c | c
    · have := left v c; linarith
    have far := h2 v c
    have i : Integrable (fun y => ckap (qs n) y * cW v y) := by
      have := cI_int (hs n) cwt_W cone cone v
      simpa [cone] using this
    have e : G n v = cI (qs n) cW (G n) (G n) v := by
      conv_lhs => rw [eq n]
      rfl
    have prod : ∀ a b : ℝ, |G n a| ≤ M → |G n b| ≤ M → -(G n a * G n b) ≤ N * M := by
      intro a b ha hb
      rcases le_total 0 (G n a) with x | x <;> rcases le_total 0 (G n b) with y | y
      · have := mul_nonneg x y; nlinarith [mul_nonneg N0 M0.le]
      · have := le b
        have := (le_abs_self _).trans ha
        nlinarith
      · have := le a
        have := (le_abs_self _).trans hb
        nlinarith
      · have := mul_nonneg_of_nonpos_of_nonpos x y; nlinarith [mul_nonneg N0 M0.le]
    have gb : ∀ a, |G n a| ≤ M := fun a => ((G n).norm_coe_le_norm a).trans h1
    have b : -(G n v) ≤ (∫ y, ckap (qs n) y * cW v y) * (N * M) := by
      have ii : Integrable (fun y => ckap (qs n) y * cW v y * (G n (v + y.1) * G n (v + y.2))) :=
        cI_int (hs n) cwt_W (G n) (G n) v
      rw [e]
      unfold cI
      rw [← integral_neg, ← integral_mul_const]
      refine integral_mono ii.neg (i.mul_const _) fun y => ?_
      rw [← mul_neg]
      exact mul_le_mul_of_nonneg_left (prod _ _ (gb _) (gb _)) (mul_nonneg (ckap_nn _ _) (cW_pos _ _).le)
    refine b.trans ((mul_le_mul_of_nonneg_right far (mul_nonneg N0 M0.le)).trans ?_)
    have : 1 / (4 * M) * (N * M) = N / 4 := by field_simp
    rw [this]; linarith
  intro v
  have := le v
  linarith

/-! ### dilation to mass one -/
lemma cn_toPr {a b M : ℝ} (h : Adq (a, b)) (M0 : 0 < M) {ψ : ℝ → ℝ} (p : IsProfile (kernel a b) (a + b) M ψ) :
    ∃ g : ℝ → ℝ≥0∞, Measurable g ∧ (∀ᵐ x ∂(volume.restrict (Ioi 0)), ENNReal.ofReal (ψ x) = g x) ∧
      let κ := ((1 - (a + b)) * M) ^ (1 - (a + b))⁻¹
      Pr a b (fun x => (1 - (a + b)) * κ ^ (1 + a + b) * (g (κ * x)).toReal) := by
  obtain ⟨g, mg, ge⟩ := bridge_exists_dens p.2.1
  refine ⟨g, mg, ge, ?_⟩
  intro κ
  have hs : a + b < 1 := h.2.2
  have c0 : 0 < 1 - (a + b) := by linarith
  have κ0 : 0 < κ := rpow_pos_of_pos (mul_pos c0 M0) _
  obtain ⟨P, mP⟩ := bridge hs M0 p
  set c := 1 - (a + b) with hc
  set φ : ℝ → ℝ := fun x => c * κ ^ (1 + a + b) * (g (κ * x)).toReal with hφ
  have mφ : Measurable φ := ((mg.comp (measurable_const_mul κ)).ennreal_toReal).const_mul _
  have gfin : ∀ᵐ y : ℝ, y ∈ Ioi (0:ℝ) → g y ≠ ⊤ := (ae_restrict_iff' measurableSet_Ioi).1
    (ge.mono fun x hx => hx ▸ ENNReal.ofReal_ne_top)
  have key : dens φ = dil a b κ (ENNReal.ofReal c • dens ψ) := by
    have d : dens ψ = (volume.restrict (Ioi 0)).withDensity g := withDensity_congr_ae ge
    refine Measure.ext_of_lintegral _ fun f mf => ?_
    unfold dil
    rw [d, lintegral_smul_measure, lintegral_map mf (by fun_prop), lintegral_smul_measure,
      lintegral_withDensity_eq_lintegral_mul _ mg (by fun_prop)]
    unfold dens
    rw [lintegral_withDensity_eq_lintegral_mul _ mφ.ennreal_ofReal mf]
    set F : ℝ → ℝ≥0∞ := (Ioi 0).indicator (fun x => g x * f (x / κ)) with hF
    have mF : Measurable F := (mg.mul (mf.comp (by fun_prop))).indicator measurableSet_Ioi
    have cov : ∫⁻ y, F (κ * y) = ENNReal.ofReal κ⁻¹ * ∫⁻ x, F x := by
      rw [← lintegral_map mF (measurable_const_mul κ), Real.map_volume_mul_left κ0.ne', lintegral_smul_measure,
        abs_of_pos (inv_pos.2 κ0), smul_eq_mul]
    have rhs : ∫⁻ x in Ioi 0, (g * fun x => f (x / κ)) x = ∫⁻ x, F x := by
      rw [hF, lintegral_indicator measurableSet_Ioi]; rfl
    have lhs : ∫⁻ y in Ioi 0, ((fun x => ENNReal.ofReal (φ x)) * f) y
        = ENNReal.ofReal (c * κ ^ (1 + a + b)) * ∫⁻ y, F (κ * y) := by
      rw [← lintegral_const_mul _ (show Measurable fun y => F (κ * y) from mF.comp (measurable_const_mul κ)),
        ← lintegral_indicator measurableSet_Ioi]
      refine lintegral_congr_ae ?_
      have q : ∀ᵐ y : ℝ, y ∈ Ioi (0:ℝ) → g (κ * y) ≠ ⊤ := by
        have := env_ae_scale κ0 gfin
        exact this.mono fun y hy y0 => hy (mul_pos κ0 y0)
      filter_upwards [q] with y hy
      by_cases y0 : y ∈ Ioi (0:ℝ)
      · have ky : κ * y ∈ Ioi (0:ℝ) := mul_pos κ0 y0
        rw [indicator_of_mem y0, hF, indicator_of_mem ky, Pi.mul_apply, hφ]
        simp only
        rw [ENNReal.ofReal_mul (mul_nonneg c0.le (rpow_nonneg κ0.le _)), ENNReal.ofReal_toReal (hy y0),
          mul_div_cancel_left₀ _ κ0.ne', mul_assoc]
      · have ky : κ * y ∉ Ioi (0:ℝ) := fun c => y0 (pos_of_mul_pos_right c κ0.le)
        rw [indicator_of_notMem y0, hF, indicator_of_notMem ky, mul_zero]
    rw [lhs, cov, rhs, smul_eq_mul, smul_eq_mul, ← mul_assoc, ← mul_assoc,
      ← ENNReal.ofReal_mul (mul_nonneg c0.le (rpow_nonneg κ0.le _)), ← ENNReal.ofReal_mul (rpow_nonneg κ0.le _)]
    congr 2
    rw [show 1 + a + b = (a + b) + 1 by ring, rpow_add κ0, rpow_one]
    field_simp
  have W : WP a b (dens φ) := by rw [key]; exact dil_wp κ0 P
  refine ⟨mφ, fun x => mul_nonneg (mul_nonneg c0.le (rpow_nonneg κ0.le _)) ENNReal.toReal_nonneg, W, ?_⟩
  rw [key, dil_mom κ0 P, mP]
  have : κ ^ c = c * M := rpow_inv_rpow (mul_pos c0 M0).le c0.ne'
  rw [show a + b - 1 = -c by rw [hc]; ring, rpow_neg κ0.le, this]
  exact inv_mul_cancel₀ (mul_pos c0 M0).ne'

theorem continuation {a b a' b' : ℝ} (h : 0 < b ∧ b < a ∧ a + b < 1) (h' : 0 < b' ∧ b' < a' ∧ a' + b' < 1)
    (inj : ∀ t ∈ Icc (0:ℝ) 1, InjAt ((1 - t) * a + t * a') ((1 - t) * b + t * b')) (u : UniqueAt a b) :
    UniqueAt a' b' := by
  set qt : unitInterval → ℝ × ℝ := fun t => ((1 - (t:ℝ)) * a + t * a', (1 - (t:ℝ)) * b + t * b') with hqt
  have adm : ∀ t : unitInterval, Adq (qt t) := by
    intro t
    obtain ⟨t0, t1⟩ := t.2
    have m : ∀ x y : ℝ, 0 < x → 0 < y → 0 < (1 - (t:ℝ)) * x + t * y := by
      intro x y x0 y0
      rcases t0.eq_or_lt with e | e
      · rw [← e]; simpa using x0
      exact add_pos_of_nonneg_of_pos (mul_nonneg (by linarith) x0.le) (mul_pos e y0)
    have p1 := m _ _ h.1 h'.1
    have p2 := m (a - b) (a' - b') (by linarith [h.2.1]) (by linarith [h'.2.1])
    have p3 := m (1 - a - b) (1 - a' - b') (by linarith [h.2.2]) (by linarith [h'.2.2])
    refine ⟨p1, ?_, ?_⟩ <;> simp only [hqt] <;> linarith
  have cq : Continuous qt := by simp only [hqt]; fun_prop
  set K := range qt with hKd
  have hK : IsCompact K := isCompact_range cq
  have hA : ∀ q ∈ K, 0 < q.2 ∧ q.2 < q.1 ∧ q.1 + q.2 < 1 := by
    rintro q ⟨t, rfl⟩; exact adm t
  set B := fun t => cB (qt t) (adm t) with hB
  set l := fun t => cell (qt t) (adm t) with hl
  have cB' : ∀ t0, ∃ d : unitInterval → ℝ, Tendsto d (𝓝 t0) (𝓝 0) ∧
      ∀ t F L, ‖B t F L - B t0 F L‖ ≤ d t * ‖F‖ * ‖L‖ := by
    intro t0
    refine ⟨fun t => ∫ y, |ckap (qt t) y - ckap (qt t0) y|, tendsto_iff_seq_tendsto.2 fun ts ht =>
      cn_kap_tendsto (adm t0) (fun n => adm (ts n)) ((cq.tendsto _).comp ht), fun t F L => ?_⟩
    exact (BoundedContinuousFunction.norm_le (mul_nonneg (mul_nonneg (integral_nonneg fun _ => abs_nonneg _)
      (norm_nonneg _)) (norm_nonneg _))).2 fun v => cOp_dist (adm t) (adm t0) cwt_W (cW_or _ _) F L v
  have cl : Continuous l := by
    refine continuous_iff_seqContinuous.2 fun ts t0 ht => ?_
    exact cell_tendsto (adm t0) (fun n => adm (ts n)) ((cq.tendsto _).comp ht)
  have sol : ∀ t G, cSol (B t) (l t) (fun G => ∀ v, 0 ≤ G v) G ↔ Csol (qt t) (adm t) G := fun t G => Iff.rfl
  have q0 : qt 0 = (a, b) := by simp [hqt]
  have q1 : qt 1 = (a', b') := by simp [hqt]
  have start : ∀ G H, Csol (qt 0) (adm 0) G → Csol (qt 0) (adm 0) H → G = H := by
    intro G H sG sH
    have P := cn_profile sG
    have Q := cn_profile sH
    have c0 : 0 < (1 - ((qt 0).1 + (qt 0).2))⁻¹ := inv_pos.2 (ch_pos (adm 0))
    have e1 : (qt 0).1 = a := by rw [q0]
    have e2 : (qt 0).2 = b := by rw [q0]
    have ae : (fun x => (1 - ((qt 0).1 + (qt 0).2))⁻¹ * cphi (qt 0) G x) =ᵐ[volume.restrict (Ioi 0)]
        fun x => (1 - ((qt 0).1 + (qt 0).2))⁻¹ * cphi (qt 0) H x := by
      rw [e1, e2] at P Q c0 ⊢
      exact u _ c0 _ _ P Q
    have z : ∀ᵐ x ∂volume.restrict (Ioi 0), G (log x) - H (log x) = 0 := by
      filter_upwards [ae, ae_restrict_mem measurableSet_Ioi] with x hx (x0 : 0 < x)
      have := mul_left_cancel₀ c0.ne' hx
      simp only [cphi, abs_of_pos x0] at this
      have := mul_right_cancel₀ (rpow_pos_of_pos x0 _).ne' this
      rw [div_left_inj' (cw_pos _).ne'] at this
      rw [this, sub_self]
    ext v
    have x := cn_allpos (f := fun v => G v - H v) (G.continuous.sub H.continuous) (C := 0) (z.mono fun x hx => hx.le) v
    have y := cn_allpos (f := fun v => H v - G v) (H.continuous.sub G.continuous) (C := 0)
      (z.mono fun x hx => by linarith) v
    linarith
  have fin : ∀ G H, Csol (qt 1) (adm 1) G → Csol (qt 1) (adm 1) H → G = H := by
    refine cn_abstract B l cB' cl (fun G => ∀ v, 0 ≤ G v) (fun t G s => ?_) (fun ts t0 G ht s => ?_)
      (fun ts t0 G G0 ht s0 tG eq => ?_) start
    · exact cn_bij (inj t t.2) ((sol t G).1 s)
    · exact cn_cpt hK hA (qs := fun n => qt (ts n)) (fun n => mem_range_self _) (mem_range_self t0) (adm t0)
        (fun n => adm (ts n)) ((cq.tendsto _).comp ht) G s
    · exact cn_stab (qs := fun n => qt (ts n)) (adm t0) (fun n => adm (ts n)) ((cq.tendsto _).comp ht) G G0 s0 tG
        fun n => (eq n).1
  have uPr : ∀ φ ψ, Pr a' b' φ → Pr a' b' ψ → φ =ᵐ[volume.restrict (Ioi 0)] ψ := by
    intro φ ψ pφ pψ
    have e1 : (qt 1).1 = a' := by rw [q1]
    have e2 : (qt 1).2 = b' := by rw [q1]
    obtain ⟨G, sG, aG⟩ := cn_rep (adm 1) (φ := φ) (by rw [e1, e2]; exact pφ)
    obtain ⟨H, sH, aH⟩ := cn_rep (adm 1) (φ := ψ) (by rw [e1, e2]; exact pψ)
    rw [fin G H sG sH] at aG
    exact aG.trans aH.symm
  intro M M0 ψ1 ψ2 p1 p2
  have A : Adq (a', b') := h'
  obtain ⟨g1, m1, e1, P1⟩ := cn_toPr A M0 p1
  obtain ⟨g2, m2, e2, P2⟩ := cn_toPr A M0 p2
  have c0 : 0 < 1 - (a' + b') := by linarith [h'.2.2]
  set κ := ((1 - (a' + b')) * M) ^ (1 - (a' + b'))⁻¹ with hκ
  have κ0 : 0 < κ := rpow_pos_of_pos (mul_pos c0 M0) _
  have E := uPr _ _ P1 P2
  have geq : ∀ᵐ x ∂volume.restrict (Ioi 0), g1 x = g2 x := by
    have q : ∀ᵐ y : ℝ, y ∈ Ioi (0:ℝ) → (g1 (κ * y)).toReal = (g2 (κ * y)).toReal := by
      refine (ae_restrict_iff' measurableSet_Ioi).1 (E.mono fun x hx => ?_)
      exact mul_left_cancel₀ (mul_pos c0 (rpow_pos_of_pos κ0 _)).ne' hx
    have fin : ∀ (ψ : ℝ → ℝ) (g : ℝ → ℝ≥0∞), (∀ᵐ x ∂(volume.restrict (Ioi 0)), ENNReal.ofReal (ψ x) = g x) →
        ∀ᵐ y : ℝ, y ∈ Ioi (0:ℝ) → g y ≠ ⊤ := fun ψ g e =>
      (ae_restrict_iff' measurableSet_Ioi).1 (e.mono fun x hx => hx ▸ ENNReal.ofReal_ne_top)
    have back := env_ae_scale (inv_pos.2 κ0) q
    refine (ae_restrict_iff' measurableSet_Ioi).2 ?_
    filter_upwards [back, fin ψ1 g1 e1, fin ψ2 g2 e2] with x hx f1 f2 x0
    have y0 : κ⁻¹ * x ∈ Ioi (0:ℝ) := mul_pos (inv_pos.2 κ0) x0
    have := hx y0
    rw [mul_inv_cancel_left₀ κ0.ne'] at this
    exact (ENNReal.toReal_eq_toReal_iff' (f1 x0) (f2 x0)).1 this
  filter_upwards [geq, e1, e2, p1.1, p2.1] with x h1 h2 h3 n1 n2
  exact (ENNReal.ofReal_eq_ofReal_iff n1 n2).1 (by rw [h2, h3, h1])

end
end Smol1
