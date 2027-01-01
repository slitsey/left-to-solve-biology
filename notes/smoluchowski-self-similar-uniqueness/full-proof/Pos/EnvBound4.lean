import Pos.EnvBound3

/-! Positivity of bounded nonnegative solutions of `g = Bq g g`. -/
open MeasureTheory Set Filter Topology Real Bio.smoluchowski_self_similar_uniqueness
open scoped ENNReal
namespace Smol1
noncomputable section

/-- a bounded nonnegative solution in the multiplicative variable -/
structure Sol (a b C : ℝ) (g : ℝ → ℝ≥0∞) : Prop where
  meas : Measurable g
  bd : ∀ᵐ t ∂volume.restrict (Ioi 0), g t ≤ ENNReal.ofReal C
  eq : ∀ᵐ t ∂volume.restrict (Ioi 0), g t = Bq a b g g t

theorem env_ae_mul {t : ℝ} (t0 : 0 < t) {Q : ℝ → Prop} (h : ∀ᵐ x ∂volume.restrict (Ioi 0), Q x) :
    ∀ᵐ s, 0 < s → Q (t * s) := by
  filter_upwards [env_ae_scale t0 ((ae_restrict_iff' measurableSet_Ioi).1 h)] with s hs s0
  exact hs (mul_pos t0 s0)

/-- if `g = 0` a.e. near each point of a set of positive reals then `g = 0` a.e. on it -/
private lemma env_local {g : ℝ → ℝ≥0∞} {S : Set ℝ} (h : ∀ x ∈ S, ∃ e > 0, volume (Ioo (x - e) (x + e) ∩ {y | g y ≠ 0}) = 0) :
    ∀ᵐ y, y ∈ S → g y = 0 := by
  have : volume (S ∩ {y | g y ≠ 0}) = 0 := by
    refine measure_null_of_locally_null (S ∩ {y | g y ≠ 0}) fun x hx => ?_
    obtain ⟨e, e0, he⟩ := h x hx.1
    refine ⟨S ∩ {y | g y ≠ 0} ∩ Ioo (x - e) (x + e),
      inter_mem_nhdsWithin _ (Ioo_mem_nhds (by linarith) (by linarith)), ?_⟩
    exact measure_mono_null (fun y (hy : y ∈ S ∩ {y | g y ≠ 0} ∩ Ioo (x - e) (x + e)) =>
      (show y ∈ Ioo (x - e) (x + e) ∩ {y | g y ≠ 0} from ⟨hy.2, hy.1.2⟩)) he
  rw [ae_iff]
  refine measure_mono_null (fun y hy => ?_) this
  simp only [mem_ofPred_eq, Classical.not_imp] at hy
  exact hy

private lemma env_zero_of_le {g : ℝ → ℝ≥0∞} {X q C : ℝ} (q1 : q < 1) (q0 : 0 ≤ q)
    (bd : ∀ᵐ t ∂volume.restrict (Ioo 0 X), g t ≤ ENNReal.ofReal C)
    (h : ∀ S : ℝ≥0∞, (∀ᵐ t ∂volume.restrict (Ioo 0 X), g t ≤ S) →
      ∀ᵐ t ∂volume.restrict (Ioo 0 X), g t ≤ ENNReal.ofReal q * S) :
    ∀ᵐ t ∂volume.restrict (Ioo 0 X), g t = 0 := by
  set S := essSup g (volume.restrict (Ioo 0 X)) with hS
  have Sf : S ≠ ⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top (essSup_le_of_ae_le _ bd)
  have le : S ≤ ENNReal.ofReal q * S := essSup_le_of_ae_le _ (h S (ENNReal.ae_le_essSup g))
  have S0 : S = 0 := by
    by_contra hS0
    have : ENNReal.ofReal q * S < 1 * S := (ENNReal.mul_lt_mul_iff_left hS0 Sf).2
      (by rw [← ENNReal.ofReal_one]; exact (ENNReal.ofReal_lt_ofReal_iff one_pos).2 q1)
    rw [one_mul] at this
    exact absurd le (not_le.2 this)
  filter_upwards [ENNReal.ae_le_essSup (μ := volume.restrict (Ioo 0 X)) g] with t ht
  rw [← hS, S0] at ht
  exact nonpos_iff_eq_zero.1 ht

private lemma env_pow_half {j : ℝ} (j1 : j ≤ 1) {s : ℝ} (hs : 1 / 2 ≤ s) (j0 : 0 ≤ j) : s ^ (-j) ≤ 2 := by
  refine (rpow_le_rpow_of_nonpos (by norm_num) hs (by linarith)).trans ?_
  rw [one_div, inv_rpow zero_le_two, ← rpow_neg zero_le_two, neg_neg]
  exact (rpow_le_rpow_of_exponent_le one_le_two j1).trans_eq (rpow_one _)

/-- vanishing on a left half line propagates to the right -/
private lemma env_prop {a b C δ : ℝ} {g : ℝ → ℝ≥0∞} (G : Sol a b C g) (C0 : 0 ≤ C) (δ0 : 0 < δ) (h1 : δ ≤ b) (h2 : b ≤ a)
    (h3 : a + b ≤ 1 - δ) {m : ℝ} (m0 : 0 < m) (z : ∀ᵐ y, y ∈ Ioo 0 m → g y = 0) :
    ∃ η > 0, ∀ᵐ t ∂volume.restrict (Ioo 0 (m * (1 + η))), g t = 0 := by
  set c := 8 / δ * C with hc
  have c0 : 0 ≤ c := by positivity
  set η := min (1 / 2) (1 / (2 * c + 2)) with hη
  have η0 : 0 < η := lt_min (by norm_num) (by positivity)
  have η2 : η ≤ 1 / 2 := min_le_left _ _
  have q1 : η * c < 1 := by
    have : η * (2 * c + 2) ≤ 1 := (le_div_iff₀ (by positivity)).1 (min_le_right _ _)
    nlinarith
  refine ⟨η, η0, env_zero_of_le (C := C) q1 (mul_nonneg η0.le c0)
    (ae_restrict_of_ae_restrict_of_subset Ioo_subset_Ioi_self G.bd) fun S hS => ?_⟩
  set X := m * (1 + η) with hX
  filter_upwards [ae_restrict_of_ae_restrict_of_subset Ioo_subset_Ioi_self G.eq,
    ae_restrict_mem measurableSet_Ioo] with t ht tm
  have t0 := tm.1
  rw [ht, Bq]
  have K : ∀ s ∈ Ioo (1 - η) 1, ∀ r ∈ Ioi (1 / 2 : ℝ), Kq a b s r ≤ 2 * (r ^ (-1 - a) + r ^ (-1 - b)) := by
    intro s hs r (hr : 1 / 2 < r)
    have s2 : 1 / 2 ≤ s := by linarith [hs.1]
    have r0 : 0 < r := by linarith
    unfold Kq
    have A := env_pow_half (j := a) (by linarith) s2 (by linarith)
    have B := env_pow_half (j := b) (by linarith) s2 (by linarith)
    nlinarith [mul_le_mul_of_nonneg_right A (rpow_nonneg r0.le (-1 - b)),
      mul_le_mul_of_nonneg_right B (rpow_nonneg r0.le (-1 - a))]
  have I : ∀ j, δ ≤ j → j ≤ 1 → ∫⁻ r in Ioi (1 / 2 : ℝ), ENNReal.ofReal (r ^ (-1 - j)) ≤ ENNReal.ofReal (2 / δ) := by
    intro j j1 j2
    rw [env_int_tail (by linarith) (by norm_num)]
    refine ENNReal.ofReal_le_ofReal (div_le_div₀ zero_le_two ?_ δ0 j1)
    rw [one_div, inv_rpow zero_le_two, ← rpow_neg zero_le_two, neg_neg]
    exact (rpow_le_rpow_of_exponent_le one_le_two j2).trans_eq (rpow_one _)
  have inner : ∀ᵐ s ∂volume.restrict (Ioo 0 1), (∫⁻ r in Ioi (1 - s), ENNReal.ofReal (Kq a b s r) * g (t * s) * g (t * r))
      ≤ (Ioo (1 - η) 1).indicator (fun _ => S * ENNReal.ofReal c) s := by
    filter_upwards [ae_restrict_of_ae z, ae_restrict_of_ae (env_ae_scale t0 z),
      ae_restrict_of_ae (env_ae_mul t0 ((ae_restrict_iff' measurableSet_Ioo).1 hS |> ae_restrict_of_ae)),
      ae_restrict_mem measurableSet_Ioo] with s _ zs hs sm
    by_cases q : g (t * s) = 0
    · simp [q]
    have s0 := sm.1
    have ts := mul_pos t0 s0
    have mts : m ≤ t * s := by
      by_contra h
      exact q (zs ⟨ts, not_le.1 h⟩)
    have tX : t < m * (1 + η) := tm.2
    have s1 : 1 - η < s := by
      by_contra h
      have : t * s ≤ m * (1 + η) * (1 - η) :=
        mul_le_mul tX.le (not_lt.1 h) s0.le (by positivity)
      nlinarith [mul_pos m0 (mul_pos η0 η0)]
    rw [indicator_of_mem (show s ∈ Ioo (1 - η) 1 from ⟨s1, sm.2⟩)]
    have gs : g (t * s) ≤ S := by
      refine hs s0 ⟨ts, ?_⟩
      exact (mul_lt_of_lt_one_right t0 sm.2).trans tX
    have pt : ∀ᵐ r ∂volume.restrict (Ioi (1 - s)), ENNReal.ofReal (Kq a b s r) * g (t * s) * g (t * r)
        ≤ (Ioi (1 / 2 : ℝ)).indicator (fun r => S * ENNReal.ofReal C *
            (ENNReal.ofReal 2 * (ENNReal.ofReal (r ^ (-1 - a)) + ENNReal.ofReal (r ^ (-1 - b))))) r := by
      filter_upwards [ae_restrict_of_ae (env_ae_scale t0 z), ae_restrict_of_ae (env_ae_mul t0 G.bd),
        ae_restrict_mem measurableSet_Ioi] with r zr br (rm : 1 - s < r)
      have r0 : 0 < r := by linarith [sm.2]
      by_cases q' : g (t * r) = 0
      · simp [q']
      have mtr : m ≤ t * r := by
        by_contra h
        exact q' (zr ⟨mul_pos t0 r0, not_le.1 h⟩)
      have r2 : 1 / 2 < r := by
        by_contra h
        have : t * r ≤ m * (1 + η) * (1 / 2) := mul_le_mul tX.le (not_lt.1 h) r0.le (by positivity)
        nlinarith
      rw [indicator_of_mem (show r ∈ Ioi (1 / 2 : ℝ) from r2)]
      have k := ENNReal.ofReal_le_ofReal (K s ⟨s1, sm.2⟩ r r2)
      rw [ENNReal.ofReal_mul zero_le_two, ENNReal.ofReal_add (rpow_nonneg r0.le _) (rpow_nonneg r0.le _)] at k
      refine (mul_le_mul' (mul_le_mul' k gs) (br r0)).trans_eq ?_
      ring
    refine (lintegral_mono_ae pt).trans ?_
    rw [lintegral_indicator measurableSet_Ioi, Measure.restrict_restrict measurableSet_Ioi]
    refine (lintegral_mono_set inter_subset_left).trans ?_
    have m1 : ∀ j : ℝ, Measurable fun r : ℝ => ENNReal.ofReal (r ^ (-1 - j)) := fun j => by fun_prop
    have fin : S * ENNReal.ofReal C * (ENNReal.ofReal 2 * (ENNReal.ofReal (2 / δ) + ENNReal.ofReal (2 / δ)))
        = S * ENNReal.ofReal c := by
      rw [← ENNReal.ofReal_add (by positivity) (by positivity), ← ENNReal.ofReal_mul zero_le_two, mul_assoc,
        ← ENNReal.ofReal_mul C0]
      congr 2; rw [hc]; ring
    have m3 : Measurable fun r : ℝ => ENNReal.ofReal (r ^ (-1 - a)) + ENNReal.ofReal (r ^ (-1 - b)) := by fun_prop
    rw [lintegral_const_mul _ (show Measurable fun r : ℝ => ENNReal.ofReal 2 * (ENNReal.ofReal (r ^ (-1 - a))
      + ENNReal.ofReal (r ^ (-1 - b))) by fun_prop), lintegral_const_mul _ m3, lintegral_add_left (m1 a), ← fin]
    exact mul_le_mul' le_rfl (mul_le_mul' le_rfl (add_le_add (I a (h1.trans h2) (by linarith)) (I b h1 (by linarith))))
  refine (lintegral_mono_ae inner).trans ?_
  rw [lintegral_indicator measurableSet_Ioo, Measure.restrict_restrict measurableSet_Ioo, setLIntegral_const]
  refine (mul_le_mul' le_rfl (measure_mono (μ := volume) inter_subset_left)).trans_eq ?_
  rw [Real.volume_Ioo, sub_sub_cancel, ENNReal.ofReal_mul η0.le]
  ring

/-- a nonzero bounded solution is positive everywhere -/
theorem env_sol_pos {a b C : ℝ} {g : ℝ → ℝ≥0∞} (G : Sol a b C g) (b0 : 0 < b) (h2 : b ≤ a) (hs : a + b < 1)
    (ne : ¬ ∀ᵐ t ∂volume.restrict (Ioi 0), g t = 0) : ∀ᵐ t ∂volume.restrict (Ioi 0), g t ≠ 0 := by
  set δ := min b (1 - a - b) with hδ
  have δ0 : 0 < δ := lt_min b0 (by linarith)
  have d1 : δ ≤ b := min_le_left _ _
  have d3 : a + b ≤ 1 - δ := by linarith [min_le_right b (1 - a - b)]
  set C' := max C 0 with hC'
  have G' : Sol a b C' g := ⟨G.meas, G.bd.mono fun t h => h.trans (ENNReal.ofReal_le_ofReal (le_max_left _ _)), G.eq⟩
  set E : Set ℝ := {x | 0 < x ∧ ∀ e > 0, volume (Ioo (x - e) (x + e) ∩ {y | g y ≠ 0}) ≠ 0} with hE
  have off : ∀ x, 0 < x → x ∉ E → ∃ e > 0, volume (Ioo (x - e) (x + e) ∩ {y | g y ≠ 0}) = 0 := by
    intro x x0 h
    by_contra c
    exact h ⟨x0, fun e e0 q => c ⟨e, e0, q⟩⟩
  -- positivity spreads from `x` to `(x, 2x)`
  have spread : ∀ x ∈ E, ∀ᵐ t, t ∈ Ioo x (2 * x) → g t ≠ 0 := by
    intro x hx
    have x0 := hx.1
    have all : ∀ᵐ t, t ∈ Ioo x (2 * x) → Bq a b g g t ≠ 0 := by
      refine ae_of_all _ fun t ht => ?_
      have t0 : 0 < t := x0.trans ht.1
      set e := min (t - x) (2 * x - t) / 3 with he
      have e0 : 0 < e := div_pos (lt_min (by linarith [ht.1]) (by linarith [ht.2])) three_pos
      have e1 : 3 * e ≤ t - x := by
        have := min_le_left (t - x) (2 * x - t); rw [he]; linarith
      have e2 : 3 * e ≤ 2 * x - t := by
        have := min_le_right (t - x) (2 * x - t); rw [he]; linarith
      set U := Ioo (x - e) (x + e) ∩ {y | g y ≠ 0} with hU
      have mU : MeasurableSet U := measurableSet_Ioo.inter (G.meas (measurableSet_singleton 0).compl)
      set V := (fun s => t * s) ⁻¹' U with hV
      have Vpos : volume V ≠ 0 := by
        rw [hV, Real.volume_preimage_mul_left t0.ne']
        exact mul_ne_zero (ENNReal.ofReal_pos.2 (abs_pos.2 (inv_ne_zero t0.ne'))).ne' (hx.2 e e0)
      have mV : MeasurableSet V := mU.preimage (measurable_const_mul t)
      have V01 : V ⊆ Ioo 0 1 := fun s hs => by
        have h1 : x - e < t * s := hs.1.1
        have h4 : t * s < x + e := hs.1.2
        constructor
        · exact pos_of_mul_pos_right (show 0 < t * s by linarith) t0.le
        · exact lt_of_mul_lt_mul_left (show t * s < t * 1 by linarith) t0.le
      have Vr : ∀ s ∈ V, V ⊆ Ioi (1 - s) := fun s hs r hr => by
        have h1 : x - e < t * r := hr.1.1
        have h4 : x - e < t * s := hs.1.1
        show 1 - s < r
        exact lt_of_mul_lt_mul_left (show t * (1 - s) < t * r by rw [mul_sub, mul_one]; linarith) t0.le
      have inner : ∀ s ∈ V, (∫⁻ r in Ioi (1 - s), ENNReal.ofReal (Kq a b s r) * g (t * s) * g (t * r)) ≠ 0 := by
        intro s hs
        have s0 := (V01 hs).1
        have m : Measurable fun r => ENNReal.ofReal (Kq a b s r) * g (t * s) * g (t * r) := by
          have := G.meas
          have k : Measurable fun r => Kq a b s r := by unfold Kq; fun_prop
          exact (k.ennreal_ofReal.mul_const _).mul (this.comp (measurable_const_mul t))
        refine (pos_iff_ne_zero.1 ((setLIntegral_pos_iff m).2 ?_))
        refine lt_of_lt_of_le (pos_iff_ne_zero.2 Vpos) (measure_mono fun r hr => ⟨?_, Vr s hs hr⟩)
        have r0 := (V01 hr).1
        have K : 0 < Kq a b s r := by unfold Kq; positivity
        exact mul_ne_zero (mul_ne_zero (ENNReal.ofReal_pos.2 K).ne' hs.2) hr.2
      have mI : Measurable fun s => ∫⁻ r in Ioi (1 - s), ENNReal.ofReal (Kq a b s r) * g (t * s) * g (t * r) := by
        have := G.meas
        have F : Measurable fun p : ℝ × ℝ => ({p : ℝ × ℝ | 1 - p.1 < p.2}).indicator
            (fun p => ENNReal.ofReal (Kq a b p.1 p.2) * g (t * p.1) * g (t * p.2)) p := by
          refine Measurable.indicator ?_ (measurableSet_lt (measurable_const.sub measurable_fst) measurable_snd)
          have k : Measurable fun p : ℝ × ℝ => Kq a b p.1 p.2 := by unfold Kq; fun_prop
          exact (k.ennreal_ofReal.mul (this.comp (measurable_fst.const_mul t))).mul (this.comp (measurable_snd.const_mul t))
        have h := Measurable.lintegral_prod_right' (ν := (volume : Measure ℝ)) F
        convert h using 1
        funext s
        rw [← lintegral_indicator measurableSet_Ioi]
        refine lintegral_congr fun r => ?_
        by_cases q : 1 - s < r
        · rw [indicator_of_mem (show r ∈ Ioi (1 - s) from q),
            indicator_of_mem (show (s, r) ∈ {p : ℝ × ℝ | 1 - p.1 < p.2} from q)]
        · rw [indicator_of_notMem (show r ∉ Ioi (1 - s) from q),
            indicator_of_notMem (show (s, r) ∉ {p : ℝ × ℝ | 1 - p.1 < p.2} from q)]
      refine (pos_iff_ne_zero.1 ((setLIntegral_pos_iff mI).2 ?_))
      exact lt_of_lt_of_le (pos_iff_ne_zero.2 Vpos) (measure_mono fun s hs => ⟨inner s hs, V01 hs⟩)
    filter_upwards [all, (ae_restrict_iff' measurableSet_Ioi).1 G.eq] with t h1 h2 ht
    rw [h2 (x0.trans ht.1)]
    exact h1 ht
  have inE : ∀ u v : ℝ, 0 ≤ u → (∀ᵐ t, t ∈ Ioo u v → g t ≠ 0) → ∀ y ∈ Ioo u v, y ∈ E := by
    intro u v u0 h y hy
    refine ⟨u0.trans_lt hy.1, fun e e0 q => ?_⟩
    have l : max u (y - e) < min v (y + e) :=
      max_lt (lt_min (hy.1.trans hy.2) (by linarith [hy.1])) (lt_min (by linarith [hy.2]) (by linarith))
    have sub : volume (Ioo (max u (y - e)) (min v (y + e))) = 0 := by
      have h' : ∀ᵐ t, t ∉ Ioo (max u (y - e)) (min v (y + e)) := by
        filter_upwards [h, measure_eq_zero_iff_ae_notMem.1 q] with t h1 h2 ht
        exact h2 ⟨⟨(le_max_right _ _).trans_lt ht.1, ht.2.trans_le (min_le_right _ _)⟩,
          h1 ⟨(le_max_left _ _).trans_lt ht.1, ht.2.trans_le (min_le_left _ _)⟩⟩
      exact measure_eq_zero_iff_ae_notMem.2 h'
    rw [Real.volume_Ioo, ENNReal.ofReal_eq_zero] at sub
    linarith
  have far : ∀ x ∈ E, ∀ᵐ t, x < t → g t ≠ 0 := by
    intro x hx
    have x0 := hx.1
    have ind : ∀ n : ℕ, ∀ᵐ t, t ∈ Ioo x (x * (3 / 2) ^ (n + 1)) → g t ≠ 0 := by
      intro n
      induction n with
      | zero =>
        filter_upwards [spread x hx] with t h ht
        exact h ⟨ht.1, ht.2.trans_le (by norm_num; linarith)⟩
      | succ n ih =>
        set P := x * (3 / 2 : ℝ) ^ (n + 1) with hP
        have P1 : x * (3 / 2) ≤ P := by
          rw [hP]
          exact mul_le_mul_of_nonneg_left (le_self_pow₀ (by norm_num) (Nat.succ_ne_zero n)) x0.le
        have y : 7 / 8 * P ∈ E := inE x P x0.le ih _ ⟨by linarith, by linarith⟩
        have e : x * (3 / 2) ^ (n + 1 + 1) = P * (3 / 2) := by rw [hP, pow_succ, mul_assoc]
        filter_upwards [ih, spread _ y, (volume : Measure ℝ).ae_ne (15 / 16 * P)] with t h1 h2 _ ht
        rw [e] at ht
        rcases lt_or_ge t (15 / 16 * P) with q | q
        · exact h1 ⟨ht.1, by linarith⟩
        · exact h2 ⟨by linarith, by linarith [ht.2]⟩
    filter_upwards [ae_all_iff.2 ind] with t h xt
    obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (t / x) (show (1:ℝ) < 3 / 2 by norm_num)
    refine h n ⟨xt, ?_⟩
    rw [div_lt_iff₀ x0, mul_comm] at hn
    exact hn.trans_le (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num) (Nat.le_succ n)) x0.le)
  have Ene : E.Nonempty := by
    by_contra h
    refine ne ((ae_restrict_iff' measurableSet_Ioi).2 (env_local fun x (hx : 0 < x) => off x hx fun q => h ⟨x, q⟩))
  have bdd : BddBelow E := ⟨0, fun x hx => hx.1.le⟩
  set m := sInf E with hm
  have m0 : 0 ≤ m := le_csInf Ene fun x hx => hx.1.le
  rcases m0.eq_or_lt with mz | mpos
  · have : ∀ n : ℕ, ∀ᵐ t, 1 / (n + 1 : ℝ) < t → g t ≠ 0 := fun n => by
      obtain ⟨x, hx, xn⟩ := exists_lt_of_csInf_lt Ene (show sInf E < 1 / (n + 1 : ℝ) by rw [← hm, ← mz]; positivity)
      filter_upwards [far x hx] with t h q
      exact h (xn.trans q)
    refine (ae_restrict_iff' measurableSet_Ioi).2 ?_
    filter_upwards [ae_all_iff.2 this] with t h (t0 : 0 < t)
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt t0
    exact h n hn
  · exfalso
    have z : ∀ᵐ y, y ∈ Ioo 0 m → g y = 0 :=
      env_local fun x hx => off x hx.1 fun q => (csInf_le bdd q).not_gt hx.2
    obtain ⟨η, η0, hz⟩ := env_prop G' (le_max_right _ _) δ0 d1 h2 d3 mpos z
    have none : ∀ x ∈ E, m * (1 + η) ≤ x := fun x hx => by
      by_contra q
      rw [not_le] at q
      have e0 : 0 < min x (m * (1 + η) - x) := lt_min hx.1 (by linarith)
      refine hx.2 _ e0 (measure_eq_zero_iff_ae_notMem.2 ?_)
      filter_upwards [(ae_restrict_iff' measurableSet_Ioo).1 hz] with y h hy
      exact hy.2 (h ⟨by linarith [hy.1.1, min_le_left x (m * (1 + η) - x)],
        by linarith [hy.1.2, min_le_right x (m * (1 + η) - x)]⟩)
    have := le_csInf Ene none
    rw [← hm] at this
    nlinarith [mul_pos mpos η0]

/-- a nonzero solution does not stay below a uniform threshold on a left half line -/
theorem env_sol_small {δ C : ℝ} (δ0 : 0 < δ) : ∃ ε > 0, ∀ a b : ℝ, δ ≤ b → b ≤ a → a + b ≤ 1 - δ →
    ∀ g, Sol a b C g → ∀ X > 0, (∀ᵐ t ∂volume.restrict (Ioo 0 X), g t ≤ ENNReal.ofReal ε) →
    ∀ᵐ t ∂volume.restrict (Ioi 0), g t = 0 := by
  set C' := max C 0 with hC'
  have C0 : 0 ≤ C' := le_max_right _ _
  set ε := δ ^ 2 / 32 with hε
  have ε0 : 0 < ε := by positivity
  set R := max 1 ((32 * (C' + 1) / δ ^ 2) ^ δ⁻¹) with hR
  have R1 : 1 ≤ R := le_max_left _ _
  have R0 : 0 < R := by linarith
  have CR : C' * R ^ (-δ) ≤ δ ^ 2 / 32 := by
    have h : 32 * (C' + 1) / δ ^ 2 ≤ R ^ δ := by
      have := rpow_le_rpow (by positivity) (le_max_right 1 ((32 * (C' + 1) / δ ^ 2) ^ δ⁻¹)) δ0.le
      rwa [rpow_inv_rpow (by positivity) δ0.ne', ← hR] at this
    rw [rpow_neg R0.le, ← div_eq_mul_inv, div_le_iff₀ (rpow_pos_of_pos R0 _)]
    rw [div_le_iff₀ (by positivity)] at h
    linarith
  refine ⟨ε, ε0, fun a b h1 h2 h3 g G X X0 small => ?_⟩
  have a0 : 0 ≤ a := by linarith
  have a1 : δ ≤ 1 - a := by linarith
  have bd : ∀ᵐ t ∂volume.restrict (Ioi 0), g t ≤ ENNReal.ofReal C' :=
    G.bd.mono fun t h => h.trans (ENNReal.ofReal_le_ofReal (le_max_left _ _))
  set q := 8 * (ε + C' * R ^ (-δ)) / δ ^ 2 with hq
  have q0 : 0 ≤ q := by
    have := rpow_nonneg R0.le (-δ)
    positivity
  have q1 : q < 1 := by
    rw [hq, div_lt_one (by positivity)]
    nlinarith [pow_pos δ0 2]
  have zero : ∀ᵐ t ∂volume.restrict (Ioo 0 (X / R)), g t = 0 := by
    refine env_zero_of_le (C := C') q1 q0 (ae_restrict_of_ae_restrict_of_subset Ioo_subset_Ioi_self bd) fun S hS => ?_
    filter_upwards [ae_restrict_of_ae_restrict_of_subset Ioo_subset_Ioi_self G.eq,
      ae_restrict_mem measurableSet_Ioo] with t ht tm
    have t0 := tm.1
    have tR : t * R < X := (lt_div_iff₀ R0).1 tm.2
    rw [ht, Bq]
    set c := 2 * ((ε + C' * R ^ (-δ)) / δ) with hc
    have Rn := rpow_nonneg R0.le (-δ)
    have c0 : 0 ≤ c := by positivity
    have inner : ∀ᵐ s ∂volume.restrict (Ioo 0 1), (∫⁻ r in Ioi (1 - s), ENNReal.ofReal (Kq a b s r) * g (t * s) * g (t * r))
        ≤ S * ENNReal.ofReal c * ENNReal.ofReal (s ^ (-a) * (1 - s) ^ (-a)) := by
      filter_upwards [ae_restrict_of_ae (env_ae_mul t0 ((ae_restrict_iff' measurableSet_Ioo).1 hS |> ae_restrict_of_ae)),
        ae_restrict_mem measurableSet_Ioo] with s hs sm
      have s0 := sm.1
      have d0 : 0 < 1 - s := by linarith [sm.2]
      have gs : g (t * s) ≤ S := hs s0 ⟨mul_pos t0 s0, (mul_lt_of_lt_one_right t0 sm.2).trans tm.2⟩
      rw [env_inner G.meas s0 d0.le]
      have T : ∀ j, δ ≤ j → j ≤ a → ∫⁻ r in Ioi (1 - s), ENNReal.ofReal (r ^ (-1 - j)) * g (t * r)
          ≤ ENNReal.ofReal ((ε + C' * R ^ (-δ)) / δ * (1 - s) ^ (-a)) := by
        intro j j1 j2
        have j0 : 0 < j := by linarith
        have m1 : Measurable fun r : ℝ => ENNReal.ofReal (r ^ (-1 - j)) := by fun_prop
        have pt : ∀ᵐ r ∂volume.restrict (Ioi (1 - s)), ENNReal.ofReal (r ^ (-1 - j)) * g (t * r)
            ≤ ENNReal.ofReal ε * ENNReal.ofReal (r ^ (-1 - j)) +
              (Ioi R).indicator (fun r => ENNReal.ofReal C' * ENNReal.ofReal (r ^ (-1 - j))) r := by
          filter_upwards [ae_restrict_of_ae (env_ae_mul t0 ((ae_restrict_iff' measurableSet_Ioo).1 small |> ae_restrict_of_ae)),
            ae_restrict_of_ae (env_ae_mul t0 bd), ae_restrict_mem measurableSet_Ioi] with r sr br (rm : 1 - s < r)
          have r0 : 0 < r := d0.trans rm
          by_cases c : R < r
          · rw [indicator_of_mem (show r ∈ Ioi R from c), mul_comm (ENNReal.ofReal C')]
            exact le_add_left (mul_le_mul' le_rfl (br r0))
          · rw [mul_comm (ENNReal.ofReal ε)]
            refine le_add_right (mul_le_mul' le_rfl (sr r0 ⟨mul_pos t0 r0, ?_⟩))
            exact (mul_le_mul_of_nonneg_left (not_lt.1 c) t0.le).trans_lt tR
        refine (lintegral_mono_ae pt).trans ?_
        rw [lintegral_add_left (m1.const_mul _), lintegral_const_mul _ m1, lintegral_indicator measurableSet_Ioi,
          Measure.restrict_restrict measurableSet_Ioi]
        refine (add_le_add le_rfl (lintegral_mono_set inter_subset_left)).trans ?_
        rw [lintegral_const_mul _ m1, env_int_tail j0 d0, env_int_tail j0 R0, ← ENNReal.ofReal_mul ε0.le,
          ← ENNReal.ofReal_mul C0, ← ENNReal.ofReal_add
            (mul_nonneg ε0.le (div_nonneg (rpow_nonneg d0.le _) j0.le))
            (mul_nonneg C0 (div_nonneg (rpow_nonneg R0.le _) j0.le))]
        refine ENNReal.ofReal_le_ofReal ?_
        have d1 : 1 ≤ (1 - s) ^ (-a) := one_le_rpow_of_pos_of_le_one_of_nonpos d0 (by linarith) (by linarith)
        have A : (1 - s) ^ (-j) / j ≤ (1 - s) ^ (-a) / δ :=
          div_le_div₀ (rpow_nonneg d0.le _) (rpow_le_rpow_of_exponent_ge d0 (by linarith) (neg_le_neg j2)) δ0 j1
        have B : R ^ (-j) / j ≤ R ^ (-δ) * (1 - s) ^ (-a) / δ :=
          div_le_div₀ (mul_nonneg Rn (rpow_nonneg d0.le _))
            ((rpow_le_rpow_of_exponent_le R1 (neg_le_neg j1)).trans (le_mul_of_one_le_right Rn d1)) δ0 j1
        refine (add_le_add (mul_le_mul_of_nonneg_left A ε0.le) (mul_le_mul_of_nonneg_left B C0)).trans_eq ?_
        ring
      have sb : ENNReal.ofReal (s ^ (-b)) ≤ ENNReal.ofReal (s ^ (-a)) :=
        ENNReal.ofReal_le_ofReal (rpow_le_rpow_of_exponent_ge s0 sm.2.le (neg_le_neg h2))
      refine (mul_le_mul' gs (add_le_add (mul_le_mul' le_rfl (T b h1 h2))
        (mul_le_mul' sb (T a (h1.trans h2) le_rfl)))).trans_eq ?_
      have s1 := rpow_nonneg s0.le (-a)
      have s2 := rpow_nonneg d0.le (-a)
      rw [← two_mul, mul_assoc S]
      congr 1
      rw [← ENNReal.ofReal_mul s1, ← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_mul zero_le_two,
        ← ENNReal.ofReal_mul c0]
      congr 1; rw [hc]; ring
    refine (lintegral_mono_ae inner).trans ?_
    have m2 : Measurable fun s : ℝ => ENNReal.ofReal (s ^ (-a) * (1 - s) ^ (-a)) := by fun_prop
    rw [lintegral_const_mul _ m2]
    have beta : ∫⁻ s in Ioo (0:ℝ) 1, ENNReal.ofReal (s ^ (-a) * (1 - s) ^ (-a)) ≤ ENNReal.ofReal (4 / δ) := by
      have half : (1 / 2 : ℝ) ^ (1 - a) / (1 - a) ≤ 1 / δ :=
        div_le_div₀ zero_le_one (rpow_le_one (by norm_num) (by norm_num) (by linarith)) δ0 a1
      have e1 : ∫⁻ s in Ioo (1 - 1 / 2 : ℝ) 1, ENNReal.ofReal ((1 - s) ^ (-a)) ≤ ENNReal.ofReal (1 / δ) := by
        rw [env_int_end (by linarith) (by norm_num)]; exact ENNReal.ofReal_le_ofReal half
      have e0 : ∫⁻ s in Ioc (0:ℝ) (1 / 2), ENNReal.ofReal (s ^ (-a)) ≤ ENNReal.ofReal (1 / δ) := by
        have i : IntervalIntegrable (fun x : ℝ => x ^ (-a)) volume 0 (1 / 2) :=
          intervalIntegral.intervalIntegrable_rpow' (by linarith)
        rw [← ofReal_integral_eq_lintegral_ofReal ((intervalIntegrable_iff_integrableOn_Ioc_of_le (by norm_num)).1 i)
          ((ae_restrict_mem measurableSet_Ioc).mono fun s hs => rpow_nonneg hs.1.le _),
          ← intervalIntegral.integral_of_le (by norm_num), integral_rpow (Or.inl (by linarith)),
          show -a + 1 = 1 - a by ring, zero_rpow (by linarith), sub_zero]
        exact ENNReal.ofReal_le_ofReal half
      have U : Ioo (0:ℝ) 1 ⊆ Ioc 0 (1 / 2) ∪ Ioo (1 - 1 / 2) 1 := fun s hs => by
        rcases le_or_gt s (1 / 2) with c | c
        exacts [Or.inl ⟨hs.1, c⟩, Or.inr ⟨by linarith, hs.2⟩]
      have P0 : ∫⁻ s in Ioc (0:ℝ) (1 / 2), ENNReal.ofReal (s ^ (-a) * (1 - s) ^ (-a)) ≤ ENNReal.ofReal (2 / δ) := by
        have le : ∀ s ∈ Ioc (0:ℝ) (1 / 2), ENNReal.ofReal (s ^ (-a) * (1 - s) ^ (-a))
            ≤ ENNReal.ofReal 2 * ENNReal.ofReal (s ^ (-a)) := fun s hs => by
          rw [← ENNReal.ofReal_mul zero_le_two, mul_comm 2]
          exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left
            (env_pow_half (by linarith) (by linarith [hs.2]) a0) (rpow_nonneg hs.1.le _))
        refine (setLIntegral_mono' measurableSet_Ioc le).trans ?_
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        refine (mul_le_mul' le_rfl e0).trans_eq ?_
        rw [← ENNReal.ofReal_mul zero_le_two]; congr 1; ring
      have P1 : ∫⁻ s in Ioo (1 - 1 / 2 : ℝ) 1, ENNReal.ofReal (s ^ (-a) * (1 - s) ^ (-a)) ≤ ENNReal.ofReal (2 / δ) := by
        have le : ∀ s ∈ Ioo (1 - 1 / 2 : ℝ) 1, ENNReal.ofReal (s ^ (-a) * (1 - s) ^ (-a))
            ≤ ENNReal.ofReal 2 * ENNReal.ofReal ((1 - s) ^ (-a)) := fun s hs => by
          rw [← ENNReal.ofReal_mul zero_le_two]
          exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right
            (env_pow_half (by linarith) (by linarith [hs.1]) a0) (rpow_nonneg (by linarith [hs.2]) _))
        refine (setLIntegral_mono' measurableSet_Ioo le).trans ?_
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        refine (mul_le_mul' le_rfl e1).trans_eq ?_
        rw [← ENNReal.ofReal_mul zero_le_two]; congr 1; ring
      refine (lintegral_mono_set U).trans ((lintegral_union_le _ _ _).trans ((add_le_add P0 P1).trans_eq ?_))
      rw [← ENNReal.ofReal_add (by positivity) (by positivity)]; congr 1; ring
    refine (mul_le_mul' le_rfl beta).trans_eq ?_
    rw [mul_assoc, ← ENNReal.ofReal_mul c0, mul_comm]
    congr 2; rw [hc, hq]; ring
  by_contra ne
  have pos := env_sol_pos G (by linarith : 0 < b) h2 (by linarith) ne
  have XR : 0 < X / R := div_pos X0 R0
  have : ∀ᵐ t ∂volume.restrict (Ioo 0 (X / R)), False := by
    filter_upwards [zero, ae_restrict_of_ae_restrict_of_subset Ioo_subset_Ioi_self pos] with t h1 h2
    exact h2 h1
  rw [Filter.eventually_false_iff_eq_bot, ae_eq_bot, Measure.restrict_eq_zero, Real.volume_Ioo, sub_zero,
    ENNReal.ofReal_eq_zero] at this
  linarith

end
end Smol1
