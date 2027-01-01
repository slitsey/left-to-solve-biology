import Pos.EnvBound2
import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm

/-! The weighted bound `G ≤ C` (averaging and absorption) and positivity of bounded solutions. -/
open MeasureTheory Set Filter Topology Real Bio.smoluchowski_self_similar_uniqueness
open scoped ENNReal
namespace Smol1
noncomputable section

theorem env_Kq_meas (a b : ℝ) : Measurable (fun p : ℝ × ℝ => Kq a b p.1 p.2) := by
  unfold Kq; fun_prop

theorem env_Kq_nn {a b s r : ℝ} (s0 : 0 ≤ s) (r0 : 0 ≤ r) : 0 ≤ Kq a b s r := by
  unfold Kq; positivity

/-- splitting the two terms of the kernel in the inner integral -/
theorem env_inner {a b s t d : ℝ} {g h : ℝ → ℝ≥0∞} (mh : Measurable h) (s0 : 0 < s) (d0 : 0 ≤ d) :
    ∫⁻ r in Ioi d, ENNReal.ofReal (Kq a b s r) * g (t * s) * h (t * r)
      = g (t * s) * (ENNReal.ofReal (s ^ (-a)) * (∫⁻ r in Ioi d, ENNReal.ofReal (r ^ (-1 - b)) * h (t * r))
        + ENNReal.ofReal (s ^ (-b)) * ∫⁻ r in Ioi d, ENNReal.ofReal (r ^ (-1 - a)) * h (t * r)) := by
  have m : ∀ j : ℝ, Measurable fun r => ENNReal.ofReal (r ^ (-1 - j)) * h (t * r) := fun j => by fun_prop
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    ← lintegral_add_left ((m b).const_mul _), ← lintegral_const_mul]
  · refine setLIntegral_congr_fun measurableSet_Ioi fun r (hr : d < r) => ?_
    have r0 : 0 < r := d0.trans_lt hr
    simp only [Kq]
    rw [ENNReal.ofReal_add (by positivity) (by positivity), ENNReal.ofReal_mul (rpow_nonneg s0.le _),
      ENNReal.ofReal_mul (rpow_nonneg s0.le _)]
    ring
  · exact ((m b).const_mul _).add ((m a).const_mul _)

theorem env_G_le {a b : ℝ} {φ : ℝ → ℝ} (a0 : 0 ≤ a) (b0 : 0 ≤ b) (p : Pr a b φ) :
    ∀ᵐ t ∂volume.restrict (Ioi 0), GqE a b φ t ≤ Bq a b (GqE a b φ) (GqE a b φ) t := by
  filter_upwards [env_eq p, ae_restrict_mem measurableSet_Ioi] with t ht (t0 : 0 < t)
  unfold GqE
  conv_lhs => rw [ht]
  unfold Bq
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine setLIntegral_mono' measurableSet_Ioo fun s hs => ?_
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine setLIntegral_mono' measurableSet_Ioi fun r (hr : 1 - s < r) => ?_
  have r0 : 0 < r := by linarith [hs.2]
  have ts := mul_pos t0 hs.1
  have tr := mul_pos t0 r0
  have w : (1 + t) ^ 3 ≤ (1 + t * s) ^ 3 * (1 + t * r) ^ 3 := by
    rw [← mul_pow]
    refine pow_le_pow_left₀ (by linarith) ?_ 3
    nlinarith [mul_nonneg t0.le (show 0 ≤ s + r - 1 by linarith), mul_pos ts tr]
  have W := ENNReal.ofReal_le_ofReal w
  rw [ENNReal.ofReal_mul (by positivity)] at W
  refine (mul_le_mul' W le_rfl).trans_eq ?_
  ring

/-- uniform weighted bound for `G = (1+x)^3 x^(1+a+b) φ` -/
theorem env_G_bound {δ : ℝ} (δ0 : 0 < δ) : ∃ C, 0 < C ∧ ∀ a b : ℝ, δ ≤ b → b ≤ a → a + b ≤ 1 - δ →
    ∀ φ, Pr a b φ → ∀ᵐ t ∂volume.restrict (Ioi 0), GqE a b φ t ≤ ENNReal.ofReal C := by
  obtain ⟨A, A0, hA⟩ := env_shell δ0
  have S0 := (env_Sd δ0).1
  set c1 := 2 * (A * Sd δ) with hc1
  have c10 : 0 < c1 := by positivity
  set η := min (1 / 2) ((δ / (4 * c1)) ^ δ⁻¹) with hη
  have η0 : 0 < η := lt_min (by norm_num) (by positivity)
  have η2 : η ≤ 1 / 2 := min_le_left _ _
  have ηδ : η ^ δ ≤ δ / (4 * c1) := by
    refine (rpow_le_rpow η0.le (min_le_right _ _) δ0.le).trans_eq ?_
    rw [rpow_inv_rpow (by positivity) δ0.ne']
  set C0 := c1 * (η⁻¹ * (A * Sd δ)) with hC0
  have C00 : 0 < C0 := by positivity
  refine ⟨2 * C0, by positivity, fun a b h1 h2 h3 φ p => ?_⟩
  have a0 : 0 ≤ a := by linarith
  have b0 : 0 ≤ b := by linarith
  have a1 : δ ≤ 1 - a := by linarith
  set G := GqE a b φ with hG
  have mG : Measurable G := env_Gq_meas p.meas
  have sh : Shell A G := hA a b h1 h2 h3 φ p
  set k : ℝ → ℝ≥0∞ := fun s => ENNReal.ofReal (2 * (1 - s) ^ (-a)) with hk
  have mk : Measurable k := by rw [hk]; fun_prop
  have main : ∀ᵐ t ∂volume.restrict (Ioi 0), G t ≤ ENNReal.ofReal C0 +
      ENNReal.ofReal c1 * ∫⁻ s in Ioo (1 - η) 1, k s * G (t * s) := by
    filter_upwards [env_G_le a0 b0 p, ae_restrict_mem measurableSet_Ioi] with t ht (t0 : 0 < t)
    have step : G t ≤ ENNReal.ofReal c1 * ∫⁻ s in Ioo 0 1,
        ENNReal.ofReal (s ^ (-a) * (1 - s) ^ (-a)) * G (t * s) := by
      refine ht.trans ?_
      rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      refine setLIntegral_mono' measurableSet_Ioo fun s hs => ?_
      have d0 : 0 < 1 - s := by linarith [hs.2]
      rw [env_inner mG hs.1 d0.le]
      have T : ∀ j, δ ≤ j → j ≤ a → ∫⁻ r in Ioi (1 - s), ENNReal.ofReal (r ^ (-1 - j)) * G (t * r)
          ≤ ENNReal.ofReal (A * (1 - s) ^ (-a) * Sd δ) := fun j j1 j2 => by
        refine (env_tail mG sh A0.le δ0 j1 t0 d0).trans (ENNReal.ofReal_le_ofReal ?_)
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
          (rpow_le_rpow_of_exponent_ge d0 (by linarith [hs.1]) (neg_le_neg j2)) A0.le) S0.le
      have sb : ENNReal.ofReal (s ^ (-b)) ≤ ENNReal.ofReal (s ^ (-a)) :=
        ENNReal.ofReal_le_ofReal (rpow_le_rpow_of_exponent_ge hs.1 hs.2.le (neg_le_neg h2))
      refine (mul_le_mul' le_rfl (add_le_add (mul_le_mul' le_rfl (T b h1 h2))
        (mul_le_mul' sb (T a (h1.trans h2) le_rfl)))).trans_eq ?_
      have s0 := rpow_nonneg hs.1.le (-a)
      have d := rpow_nonneg d0.le (-a)
      rw [← two_mul, ← ENNReal.ofReal_mul s0, ← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_mul zero_le_two,
        mul_comm (G (t * s))]
      rw [← mul_assoc (ENNReal.ofReal c1), ← ENNReal.ofReal_mul c10.le]
      congr 2
      rw [hc1]; ring
    have split : ∫⁻ s in Ioo 0 1, ENNReal.ofReal (s ^ (-a) * (1 - s) ^ (-a)) * G (t * s)
        ≤ ENNReal.ofReal (η⁻¹ * (A * Sd δ)) + ∫⁻ s in Ioo (1 - η) 1, k s * G (t * s) := by
      have U : Ioo (0:ℝ) 1 ⊆ Ioc 0 (1 - η) ∪ Ioo (1 - η) 1 := fun s hs => by
        rcases le_or_gt s (1 - η) with q | q
        exacts [Or.inl ⟨hs.1, q⟩, Or.inr ⟨q, hs.2⟩]
      refine (lintegral_mono_set U).trans ((lintegral_union_le _ _ _).trans (add_le_add ?_ ?_))
      · have le : ∀ s ∈ Ioc 0 (1 - η), ENNReal.ofReal (s ^ (-a) * (1 - s) ^ (-a)) * G (t * s)
            ≤ ENNReal.ofReal η⁻¹ * (ENNReal.ofReal (s ^ (-a)) * G (t * s)) := fun s hs => by
          have q : (1 - s) ^ (-a) ≤ η⁻¹ := by
            rw [← rpow_neg_one]
            refine (rpow_le_rpow_of_nonpos η0 (by linarith [hs.2]) (by linarith)).trans ?_
            exact rpow_le_rpow_of_exponent_ge η0 (by linarith) (by linarith)
          rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity), mul_comm η⁻¹]
          exact mul_le_mul' (ENNReal.ofReal_le_ofReal
            (mul_le_mul_of_nonneg_left q (rpow_nonneg hs.1.le _))) le_rfl
        refine (setLIntegral_mono' measurableSet_Ioc le).trans ?_
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, ENNReal.ofReal_mul (inv_nonneg.2 η0.le)]
        exact mul_le_mul' le_rfl ((lintegral_mono_set (Ioc_subset_Ioo_right (by linarith))).trans
          (env_head mG sh A0.le δ0 a0 a1 t0))
      · refine setLIntegral_mono' measurableSet_Ioo fun s hs => ?_
        refine mul_le_mul' (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right ?_
          (rpow_nonneg (by linarith [hs.2]) _))) le_rfl
        have s2 : 1 / 2 ≤ s := by linarith [hs.1]
        refine (rpow_le_rpow_of_nonpos (by norm_num) s2 (by linarith)).trans ?_
        rw [one_div, inv_rpow zero_le_two, ← rpow_neg zero_le_two, neg_neg]
        exact (rpow_le_rpow_of_exponent_le one_le_two (show a ≤ 1 by linarith)).trans_eq (rpow_one _)
    refine step.trans ((mul_le_mul' le_rfl split).trans_eq ?_)
    rw [mul_add, ← ENNReal.ofReal_mul c10.le, ← hC0]
  have kint : ENNReal.ofReal c1 * ∫⁻ s in Ioo (1 - η) 1, k s ≤ 2⁻¹ := by
    have e : ∫⁻ s in Ioo (1 - η) 1, k s = ENNReal.ofReal (2 * (η ^ (1 - a) / (1 - a))) := by
      simp only [hk, ENNReal.ofReal_mul zero_le_two]
      rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, env_int_end (by linarith) η0]
    have le : η ^ (1 - a) / (1 - a) ≤ (δ / (4 * c1)) / δ :=
      div_le_div₀ (by positivity) ((rpow_le_rpow_of_exponent_ge η0 (by linarith) a1).trans ηδ) δ0 a1
    rw [e, ← ENNReal.ofReal_mul c10.le, show (2⁻¹ : ℝ≥0∞) = ENNReal.ofReal 2⁻¹ by
      rw [ENNReal.ofReal_inv_of_pos two_pos, ENNReal.ofReal_ofNat]]
    refine ENNReal.ofReal_le_ofReal ?_
    refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left le zero_le_two) c10.le).trans_eq ?_
    field_simp
    ring
  -- averaging
  have avg : ∀ h : ℝ, 0 < h → h ≤ 1 → ∀ t, 0 < t →
      ENNReal.ofReal h⁻¹ * ∫⁻ μ in Ioc 1 (1 + h), G (t * μ) ≤ ENNReal.ofReal (2 * C0) := by
    intro h h0 h1'
    set Av : ℝ → ℝ≥0∞ := fun t => ENNReal.ofReal h⁻¹ * ∫⁻ μ in Ioc 1 (1 + h), G (t * μ) with hAv
    set T := ⨆ t ∈ Ioi (0:ℝ), Av t with hT
    have Tfin : T ≠ ⊤ := by
      refine ne_top_of_le_ne_top (ENNReal.mul_ne_top (ENNReal.ofReal_ne_top (r := h⁻¹))
        (ENNReal.ofReal_ne_top (r := A * 1))) (iSup₂_le fun t ht => mul_le_mul' le_rfl ?_)
      exact (lintegral_mono_set (Ioc_subset_Ioc_right (by linarith))).trans
        (env_dyad (δ := δ) mG sh ht one_pos)
    have step : ∀ t, 0 < t → Av t ≤ ENNReal.ofReal C0 + 2⁻¹ * T := by
      intro t t0
      have ae : ∀ᵐ μ ∂volume.restrict (Ioc 1 (1 + h)), G (t * μ) ≤ ENNReal.ofReal C0 +
          ENNReal.ofReal c1 * ∫⁻ s in Ioo (1 - η) 1, k s * G (t * μ * s) := by
        have := env_ae_scale t0 ((ae_restrict_iff' measurableSet_Ioi).1 main)
        filter_upwards [ae_restrict_of_ae this, ae_restrict_mem measurableSet_Ioc] with μ h1 h2
        exact h1 (mul_pos t0 (lt_trans one_pos h2.1))
      have m2 : Measurable (Function.uncurry fun μ s : ℝ => k s * G (t * μ * s)) := by
        exact (mk.comp measurable_snd).mul (mG.comp (by fun_prop))
      have mi : Measurable fun μ => ∫⁻ s in Ioo (1 - η) 1, k s * G (t * μ * s) :=
        m2.lintegral_prod_right'
      have swap : ∫⁻ μ in Ioc 1 (1 + h), ∫⁻ s in Ioo (1 - η) 1, k s * G (t * μ * s)
          = ∫⁻ s in Ioo (1 - η) 1, k s * ∫⁻ μ in Ioc 1 (1 + h), G (t * s * μ) := by
        rw [lintegral_lintegral_swap m2.aemeasurable]
        refine lintegral_congr fun s => ?_
        rw [← lintegral_const_mul _ (show Measurable fun μ => G (t * s * μ) from mG.comp (by fun_prop))]
        exact lintegral_congr fun μ => by rw [mul_right_comm]
      have X : ENNReal.ofReal h⁻¹ * ∫⁻ μ in Ioc 1 (1 + h), ∫⁻ s in Ioo (1 - η) 1, k s * G (t * μ * s)
          ≤ (∫⁻ s in Ioo (1 - η) 1, k s) * T := by
        rw [swap, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, ← lintegral_mul_const _ mk]
        refine setLIntegral_mono' measurableSet_Ioo fun s hs => ?_
        rw [mul_left_comm]
        refine mul_le_mul' le_rfl (le_iSup₂ (f := fun t (_ : t ∈ Ioi (0:ℝ)) => Av t) (t * s) ?_)
        exact mul_pos t0 (by linarith [hs.1])
      refine (mul_le_mul' le_rfl (lintegral_mono_ae ae)).trans ?_
      rw [lintegral_add_left measurable_const, setLIntegral_const, Real.volume_Ioc, add_sub_cancel_left,
        lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, mul_add]
      refine add_le_add (le_of_eq ?_) ?_
      · rw [mul_left_comm, ← ENNReal.ofReal_mul (inv_nonneg.2 h0.le), inv_mul_cancel₀ h0.ne',
          ENNReal.ofReal_one, mul_one]
      · rw [mul_left_comm]
        refine (mul_le_mul' le_rfl X).trans ?_
        rw [← mul_assoc]
        exact mul_le_mul' kint le_rfl
    have TT : T ≤ ENNReal.ofReal C0 + 2⁻¹ * T := iSup₂_le fun t ht => step t ht
    have half : 2⁻¹ * T ≠ ⊤ := ENNReal.mul_ne_top (by simp) Tfin
    have T2 : 2⁻¹ * T ≤ ENNReal.ofReal C0 := by
      have e : 2⁻¹ * T + 2⁻¹ * T = T := by rw [← add_mul, ENNReal.inv_two_add_inv_two, one_mul]
      exact (ENNReal.add_le_add_iff_right half).1 (e.le.trans TT)
    intro t t0
    refine (le_iSup₂ (f := fun t (_ : t ∈ Ioi (0:ℝ)) => Av t) t t0).trans (TT.trans ?_)
    rw [two_mul, ENNReal.ofReal_add C00.le C00.le]
    exact add_le_add le_rfl T2
  -- Lebesgue differentiation
  have loc : ∀ n : ℕ, ∀ᵐ t, t ∈ Ioo (1 / (n + 2) : ℝ) (n + 2) → G t ≤ ENNReal.ofReal (2 * C0) := by
    intro n
    set c : ℝ := 1 / (n + 2) with hc
    set d : ℝ := n + 2 with hd
    have c0 : 0 < c := by positivity
    set H : ℝ → ℝ := (Icc c d).indicator fun x => (1 + x) ^ 3 * (x ^ (1 + a + b) * φ x) with hH
    have GH : ∀ x ∈ Icc c d, G x = ENNReal.ofReal (H x) := fun x hx => by
      have x0 : 0 < x := c0.trans_le hx.1
      rw [hG, GqE, gq, hH, indicator_of_mem hx, ENNReal.ofReal_mul (by positivity : (0:ℝ) ≤ (1 + x) ^ 3),
        ENNReal.ofReal_mul (rpow_nonneg x0.le _)]
    have H0 : ∀ x, 0 ≤ H x := fun x => by
      rw [hH]; refine indicator_nonneg (fun y hy => ?_) x
      have y0 : 0 < y := c0.trans_le hy.1
      have := p.nn y
      positivity
    have mH : Measurable H := by
      have := p.meas
      rw [hH]; exact (by fun_prop : Measurable _).indicator measurableSet_Icc
    have Hint : Integrable H := by
      refine ⟨mH.aestronglyMeasurable, (hasFiniteIntegral_iff_ofReal (ae_of_all _ H0)).2 ?_⟩
      have U : ∫⁻ x, ENNReal.ofReal (H x) ≤ ∫⁻ x in Icc c d, G x := by
        rw [← lintegral_indicator measurableSet_Icc]
        refine lintegral_mono fun x => ?_
        by_cases hx : x ∈ Icc c d
        · rw [indicator_of_mem hx, GH x hx]
        · simp [hH, indicator_of_notMem hx]
      refine U.trans_lt (lt_top_iff_ne_top.2 ?_)
      have fin : ∀ m : ℕ, ∫⁻ x in Ioc c (2 ^ m * c), G x ≠ ⊤ := by
        intro m
        induction m with
        | zero => simp
        | succ m ih =>
          have Y : 0 < 2 ^ m * c := by positivity
          have le : c ≤ 2 ^ m * c := le_mul_of_one_le_left c0.le (one_le_pow₀ one_le_two)
          rw [show (2:ℝ) ^ (m + 1) * c = 2 * (2 ^ m * c) by ring,
            ← Ioc_union_Ioc_eq_Ioc le (by linarith),
            lintegral_union measurableSet_Ioc (Ioc_disjoint_Ioc_of_le le_rfl)]
          exact ENNReal.add_ne_top.2 ⟨ih, ne_top_of_le_ne_top ENNReal.ofReal_ne_top (sh _ Y)⟩
      obtain ⟨m, hm⟩ := pow_unbounded_of_one_lt (d / c) (one_lt_two (α := ℝ))
      rw [div_lt_iff₀ c0] at hm
      rw [setLIntegral_congr Ioc_ae_eq_Icc.symm]
      exact ne_top_of_le_ne_top (fin m) (lintegral_mono_set (Ioc_subset_Ioc_right hm.le))
    filter_upwards [_root_.LocallyIntegrable.ae_hasDerivAt_integral Hint.locallyIntegrable] with t ht htm
    have t0 : 0 < t := c0.trans htm.1
    have D := ht c
    have Ht : G t = ENNReal.ofReal (H t) := GH t (Ioo_subset_Icc_self htm)
    rw [Ht]
    refine ENNReal.ofReal_le_ofReal ?_
    have sl := D.tendsto_slope_zero_right
    refine le_of_tendsto sl ?_
    have small : ∀ᶠ u in 𝓝[>] (0:ℝ), u ∈ Ioo 0 (min t (d - t)) :=
      Ioo_mem_nhdsGT (lt_min t0 (by linarith [htm.2]))
    filter_upwards [small] with u hu
    have u0 := hu.1
    have ut : u ≤ t := (hu.2.trans_le (min_le_left _ _)).le
    have ud : t + u ≤ d := by linarith [hu.2.trans_le (min_le_right t (d - t))]
    set h := u / t with hh
    have h0 : 0 < h := div_pos u0 t0
    have h1' : h ≤ 1 := (div_le_one t0).2 ut
    have th : t * h = u := by rw [hh]; field_simp
    have sub : Ioc t (t + u) ⊆ Icc c d := fun x hx => ⟨by linarith [htm.1, hx.1], hx.2.trans ud⟩
    have I : ∫⁻ x in Ioc t (t + u), ENNReal.ofReal (H x) ≤ ENNReal.ofReal (u * (2 * C0)) := by
      rw [setLIntegral_congr_fun measurableSet_Ioc (fun x hx => (GH x (sub hx)).symm)]
      have e : (fun μ => t * μ) ⁻¹' Ioc t (t + u) = Ioc 1 (1 + h) := by
        ext μ
        simp only [mem_preimage, mem_Ioc]
        rw [show t + u = t * (1 + h) by rw [mul_add, mul_one, th], mul_le_mul_iff_right₀ t0,
          lt_mul_iff_one_lt_right t0]
      rw [env_scale t0 _ G mG measurableSet_Ioc, e]
      have A1 := avg h h0 h1' t t0
      have e2 : ∫⁻ μ in Ioc 1 (1 + h), G (t * μ)
          = ENNReal.ofReal h * (ENNReal.ofReal h⁻¹ * ∫⁻ μ in Ioc 1 (1 + h), G (t * μ)) := by
        rw [← mul_assoc, ← ENNReal.ofReal_mul h0.le, mul_inv_cancel₀ h0.ne', ENNReal.ofReal_one, one_mul]
      rw [e2, ← mul_assoc, ← ENNReal.ofReal_mul t0.le, th, ENNReal.ofReal_mul u0.le]
      exact mul_le_mul' le_rfl A1
    rw [← ofReal_integral_eq_lintegral_ofReal Hint.integrableOn (ae_of_all _ H0),
      ENNReal.ofReal_le_ofReal_iff (by positivity), ← intervalIntegral.integral_of_le (by linarith)] at I
    rw [intervalIntegral.integral_interval_sub_left Hint.intervalIntegrable Hint.intervalIntegrable,
      smul_eq_mul, inv_mul_le_iff₀ u0]
    exact I
  have all := ae_all_iff.2 loc
  filter_upwards [ae_restrict_of_ae all, ae_restrict_mem measurableSet_Ioi] with t ht (t0 : 0 < t)
  obtain ⟨n, hn⟩ := exists_nat_gt (max t (1 / t))
  refine ht n ⟨?_, by linarith [le_max_left t (1 / t)]⟩
  have : 1 / t < n + 2 := by linarith [le_max_right t (1 / t)]
  rw [div_lt_iff₀ (by positivity : (0:ℝ) < n + 2)]
  rw [div_lt_iff₀ t0] at this
  linarith

end
end Smol1
