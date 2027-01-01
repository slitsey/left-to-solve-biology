import Pos.LeftLimit9
import Pos.LeftLimit15
/-! The derivative identity `h + f'/f = c Σ Y`. -/
open MeasureTheory Set Filter Topology Real Bio.smoluchowski_self_similar_uniqueness
namespace Smol1
noncomputable section

def LY (i j : ℝ) (f : ℝ → ℝ) (v : ℝ) : ℝ :=
  (∫ z in Ioi (1/2 : ℝ), z ^ (-1 - i) * f (v + log z))
  + ∫ u in Ioo (0:ℝ) (1/2), u ^ (-1 - i) * f (v + log u) * (1 - (1 - u) ^ (-1 - j) * f (v + log (1 - u)) / f v)

lemma LSfub {g : ℝ × ℝ → ℝ} (h : IntegrableOn g LS) :
    ∫ p in LS, g p = ∫ s in Ioo (0:ℝ) 1, ∫ z in Ioi (1 - s), g (s, z) := by
  rw [← integral_indicator LS_meas, Measure.volume_eq_prod,
    integral_prod _ ((integrable_indicator_iff LS_meas).2 h), ← integral_indicator measurableSet_Ioo]
  congr 1; funext s
  by_cases c : s ∈ Ioo (0:ℝ) 1
  · rw [indicator_of_mem c, ← integral_indicator measurableSet_Ioi]
    congr 1; funext z
    by_cases d : z ∈ Ioi (1 - s)
    · have k : (s, z) ∈ LS := ⟨c.1, c.2, d⟩
      rw [indicator_of_mem k, indicator_of_mem d]
    · have k : (s, z) ∉ LS := fun k => d k.2.2
      rw [indicator_of_notMem k, indicator_of_notMem d]
  · rw [indicator_of_notMem c]
    have e : ∀ z, LS.indicator g (s, z) = 0 := fun z => indicator_of_notMem (fun k => c ⟨k.1, k.2.1⟩) _
    simp only [e, integral_zero]

lemma two_int {i j : ℝ} (i0 : 0 ≤ i) (i1 : i < 1) (j0 : 0 ≤ j) (j1 : j < 1) :
    IntegrableOn (fun s : ℝ => s ^ (-j) + (1 - s) ^ (-i)) (Ioo 0 1) := by
  have a : IntervalIntegrable (fun s : ℝ => s ^ (-j)) volume 0 1 :=
    intervalIntegral.intervalIntegrable_rpow' (by linarith only [j1])
  have b : IntervalIntegrable (fun s : ℝ => (1 - s) ^ (-i)) volume 0 1 := by
    have h : IntervalIntegrable (fun s : ℝ => s ^ (-i)) volume 0 1 :=
      intervalIntegral.intervalIntegrable_rpow' (by linarith only [i1])
    have := (h.comp_sub_left 1).symm
    simpa only [sub_zero, sub_self] using this
  exact ((intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).1 (a.add b))

lemma two_bd {i j s : ℝ} (i0 : 0 ≤ i) (i1 : i < 1) (j0 : 0 ≤ j) (j1 : j < 1) (s0 : 0 < s) (s1 : s < 1) :
    s ^ (-j) * (1 - s) ^ (-i) ≤ 2 * (s ^ (-j) + (1 - s) ^ (-i)) := by
  have r0 : 0 < 1 - s := by linarith only [s1]
  have A := rpow_nonneg s0.le (-j)
  have B := rpow_nonneg r0.le (-i)
  have two : ∀ x e : ℝ, 1/2 ≤ x → 0 ≤ e → e ≤ 1 → x ^ (-e) ≤ 2 := by
    intro x e hx e0 e1
    have x0 : 0 < x := by linarith only [hx]
    refine (rpow_le_rpow_of_nonpos (by norm_num) hx (neg_nonpos.2 e0)).trans ?_
    rw [one_div, inv_rpow zero_le_two, rpow_neg zero_le_two, inv_inv]
    exact (rpow_le_rpow_of_exponent_le one_le_two e1).trans_eq (rpow_one 2)
  rcases le_total s (1/2) with c | c
  · have := mul_le_mul_of_nonneg_left (two (1 - s) i (by linarith only [c]) i0 i1.le) A
    linarith only [this, B]
  · have := mul_le_mul_of_nonneg_right (two s j c j0 j1.le) B
    linarith only [this, A]

/-- the one-profile identity, at the base point -/
lemma flux_one {i j : ℝ} (i0 : 0 < i) (i1 : i < 1) (j0 : 0 < j) (j1 : j < 1) {g g' : ℝ → ℝ} {C K : ℝ}
    (D : ∀ t, HasDerivAt g (g' t) t) (cg' : Continuous g') (bg : ∀ t, |g t| ≤ C) (bg' : ∀ t, |g' t| ≤ K) :
    (∫ s in Ioo (0:ℝ) 1, s ^ (-j) * g' (log s) * ∫ z in Ioi (1 - s), z ^ (-1 - i) * g (log z))
    + (∫ s in Ioo (0:ℝ) 1, s ^ (-j) * g (log s) * ∫ z in Ioi (1 - s), z ^ (-1 - i) * g' (log z))
    = g 0 * (∫ z in Ioi (1:ℝ), z ^ (-1 - i) * g (log z))
      + (i + j - 1) * (∫ s in Ioo (0:ℝ) 1, s ^ (-j) * g (log s) * ∫ z in Ioi (1 - s), z ^ (-1 - i) * g (log z))
      - (∫ z in Ioo (0:ℝ) 1, z ^ (-1 - i) * g (log z) * ((1 - z) ^ (-j) * g (log (1 - z)) - g 0))
    ∧ IntegrableOn (fun z => z ^ (-1 - i) * g (log z) * ((1 - z) ^ (-j) * g (log (1 - z)) - g 0)) (Ioo 0 1) := by
  have cg : Continuous g := continuous_iff_continuousAt.2 fun t => (D t).continuousAt
  have mg := cg.measurable
  have mg' := cg'.measurable
  have C0 : 0 ≤ C := (abs_nonneg _).trans (bg 0)
  have K0 : 0 ≤ K := (abs_nonneg _).trans (bg' 0)
  have lip : ∀ t, |g t - g 0| ≤ K * |t| := fun t => by
    have h := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (𝕜 := ℝ) (s := univ) (f := g) (f' := g') (C := K)
      (fun x _ => (D x).hasDerivWithinAt) (fun x _ => by rw [Real.norm_eq_abs]; exact bg' x) convex_univ
      (mem_univ 0) (mem_univ t)
    simpa only [Real.norm_eq_abs, sub_zero] using h
  -- the tails
  have iS : ∀ (h : ℝ → ℝ), Measurable h → ∀ M, (∀ t, |h t| ≤ M) → ∀ w : ℝ, 0 < w →
      IntegrableOn (fun z => z ^ (-1 - i) * h (log z)) (Ioi w) := by
    intro h mh M bh w w0
    refine (integrableOn_Ioi_rpow_of_lt (show -1 - i < -1 by linarith only [i0]) w0).mul_bdd (c := M)
      (Measurable.aestronglyMeasurable (by fun_prop)) (ae_of_all _ fun z => ?_)
    rw [Real.norm_eq_abs]; exact bh _
  set S : ℝ → ℝ := fun w => ∫ z in Ioi w, z ^ (-1 - i) * g (log z) with hS
  have bS : ∀ w, 0 < w → |S w| ≤ C / i * w ^ (-i) := by
    intro w w0
    have I := (integrableOn_Ioi_rpow_of_lt (show -1 - i < -1 by linarith only [i0]) w0).mul_const C
    have h := norm_integral_le_of_norm_le (f := fun z => z ^ (-1 - i) * g (log z)) I
      ((ae_restrict_iff' measurableSet_Ioi).2 (ae_of_all _ fun z (hz : w < z) => by
        rw [norm_mul, Real.norm_of_nonneg (rpow_nonneg (w0.trans hz).le _)]
        exact mul_le_mul_of_nonneg_left (bg _) (rpow_nonneg (w0.trans hz).le _)))
    rw [integral_mul_const, integral_Ioi_rpow_of_lt (show -1 - i < -1 by linarith only [i0]) w0,
      show -1 - i + 1 = -i by ring] at h
    exact h.trans_eq (by field_simp)
  have dS : ∀ w, 0 < w → HasDerivAt S (-(w ^ (-1 - i) * g (log w))) w := by
    intro w w0
    have cont : ∀ x : ℝ, 0 < x → ContinuousAt (fun z => z ^ (-1 - i) * g (log z)) x := fun x x0 =>
      (continuousAt_rpow_const x _ (Or.inl x0.ne')).mul (cg.continuousAt.comp (continuousAt_log x0.ne'))
    have m : Measurable (fun z => z ^ (-1 - i) * g (log z)) := by fun_prop
    have i1w : IntervalIntegrable (fun z => z ^ (-1 - i) * g (log z)) volume 1 w := by
      refine ContinuousOn.intervalIntegrable fun x hx => (cont x ?_).continuousWithinAt
      exact lt_of_lt_of_le (lt_min one_pos w0) hx.1
    have F := intervalIntegral.integral_hasDerivAt_right i1w m.stronglyMeasurable.stronglyMeasurableAtFilter (cont w w0)
    refine (F.const_sub (S 1)).congr_of_eventuallyEq ?_
    filter_upwards [Ioi_mem_nhds w0] with x (x0 : 0 < x)
    have := intervalIntegral.integral_interval_add_Ioi (iS g mg C bg 1 one_pos) (iS g mg C bg x x0)
    simp only [hS]
    linear_combination this
  have mS : Measurable (fun s => S (1 - s)) := by
    have h : StronglyMeasurable (fun w => ∫ z, (Ioi w).indicator (fun z => z ^ (-1 - i) * g (log z)) z) := by
      have m : StronglyMeasurable (fun p : ℝ × ℝ => {p : ℝ × ℝ | p.1 < p.2}.indicator
          (fun p => p.2 ^ (-1 - i) * g (log p.2)) p) :=
        (Measurable.indicator (by fun_prop) (measurableSet_lt measurable_fst measurable_snd)).stronglyMeasurable
      exact m.integral_prod_right'
    have e : S = fun w => ∫ z, (Ioi w).indicator (fun z => z ^ (-1 - i) * g (log z)) z :=
      funext fun w => (integral_indicator measurableSet_Ioi).symm
    rw [e]; exact h.measurable.comp (measurable_const.sub measurable_id)
  -- the difference at `1`
  have near : ∀ s : ℝ, 0 < s → s < 1 → |s ^ (1 - j) * g (log s) - g 0| ≤ (C + 2 * K + 4 * C) * (1 - s) := by
    intro s s0 s1
    have r0 : 0 ≤ 1 - s := by linarith only [s1]
    have p1 : s ^ (1 - j) ≤ 1 := rpow_le_one s0.le s1.le (by linarith only [j1])
    have p2 : s ≤ s ^ (1 - j) := by
      have := rpow_le_rpow_of_exponent_ge s0 s1.le (show 1 - j ≤ 1 by linarith only [j0])
      rwa [rpow_one] at this
    have d : |g (log s) - g 0| ≤ (2 * K + 4 * C) * (1 - s) := by
      rcases le_total s (1/2) with c | c
      · have h : |g (log s) - g 0| ≤ 2 * C := (abs_sub _ _).trans (by linarith only [bg (log s), bg 0])
        have := mul_le_mul_of_nonneg_left (show 1/2 ≤ 1 - s by linarith only [c]) C0
        nlinarith only [h, this, mul_nonneg K0 r0]
      · have l1 : |log s| ≤ 2 * (1 - s) := by
          rw [abs_of_nonpos (log_nonpos s0.le s1.le)]
          have h := one_sub_inv_le_log_of_pos s0
          have h2 : s⁻¹ - 1 ≤ 2 * (1 - s) := by
            have : s⁻¹ - 1 = (1 - s) / s := by field_simp
            rw [this, div_le_iff₀ s0]
            nlinarith only [c, r0]
          linarith only [h, h2]
        have := (lip (log s)).trans (mul_le_mul_of_nonneg_left l1 K0)
        nlinarith only [this, mul_nonneg C0 r0]
    have e : s ^ (1 - j) * g (log s) - g 0 = (s ^ (1 - j) - 1) * g (log s) + (g (log s) - g 0) := by ring
    rw [e]
    refine (abs_add_le _ _).trans ?_
    have h1 : |(s ^ (1 - j) - 1) * g (log s)| ≤ (1 - s) * C := by
      rw [abs_mul, abs_of_nonpos (by linarith only [p1])]
      exact mul_le_mul (by linarith only [p2]) (bg _) (abs_nonneg _) r0
    linarith only [h1, d]
  set P1 : ℝ → ℝ := fun s => (1 - s) ^ (-1 - i) * g (log (1 - s)) * (s ^ (1 - j) * g (log s) - g 0) with hP1
  set P2 : ℝ → ℝ := fun s => s ^ (-j) * g (log s) * S (1 - s) with hP2
  set P3 : ℝ → ℝ := fun s => s ^ (-j) * g' (log s) * S (1 - s) with hP3
  set P4 : ℝ → ℝ := fun s => s ^ (-j) * (1 - s) ^ (-i) * g (log s) * g (log (1 - s)) with hP4
  have T := two_int i0.le i1 j0.le j1
  have iP : ∀ (P : ℝ → ℝ), Measurable P → ∀ M : ℝ, 0 ≤ M →
      (∀ s, 0 < s → s < 1 → |P s| ≤ M * (s ^ (-j) * (1 - s) ^ (-i))) → IntegrableOn P (Ioo 0 1) := by
    intro P mP M M0 h
    refine (T.const_mul (M * 2)).mono' mP.aestronglyMeasurable
      ((ae_restrict_iff' measurableSet_Ioo).2 (ae_of_all _ fun s hs => ?_))
    rw [Real.norm_eq_abs]
    refine (h s hs.1 hs.2).trans ?_
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (two_bd i0.le i1 j0.le j1 hs.1 hs.2) M0
  have pj : ∀ s : ℝ, 0 < s → s < 1 → 1 ≤ s ^ (-j) := fun s s0 s1 =>
    one_le_rpow_of_pos_of_le_one_of_nonpos s0 s1.le (neg_nonpos.2 j0.le)
  have split : ∀ s : ℝ, 0 < 1 - s → (1 - s) ^ (-1 - i) * (1 - s) = (1 - s) ^ (-i) := fun s r => by
    conv_lhs => arg 2; rw [← rpow_one (1 - s)]
    rw [← rpow_add r]; ring_nf
  have i1' : IntegrableOn P1 (Ioo 0 1) := by
    refine iP P1 (by simp only [hP1]; fun_prop) (C * (C + 2 * K + 4 * C)) (by positivity) fun s s0 s1 => ?_
    have r : 0 < 1 - s := by linarith only [s1]
    have q := rpow_nonneg r.le (-1 - i)
    simp only [hP1]
    rw [abs_mul, abs_mul, abs_of_nonneg q]
    refine (mul_le_mul (mul_le_mul_of_nonneg_left (bg _) q) (near s s0 s1) (abs_nonneg _) (mul_nonneg q C0)).trans ?_
    have e : (1 - s) ^ (-1 - i) * C * ((C + 2 * K + 4 * C) * (1 - s))
        = C * (C + 2 * K + 4 * C) * (1 - s) ^ (-i) := by
      rw [← split s r]; ring
    rw [e]
    exact mul_le_mul_of_nonneg_left (le_mul_of_one_le_left (rpow_nonneg r.le _) (pj s s0 s1)) (by positivity)
  have prod : ∀ (h : ℝ → ℝ) (M : ℝ), Measurable h → (∀ t, |h t| ≤ M) →
      IntegrableOn (fun s => s ^ (-j) * h (log s) * S (1 - s)) (Ioo 0 1) := by
    intro h M mh bh
    have M0 : 0 ≤ M := (abs_nonneg _).trans (bh 0)
    refine iP _ ?_ (M * (C / i)) (by positivity) fun s s0 s1 => ?_
    · exact Measurable.mul (Measurable.mul (by fun_prop) (mh.comp measurable_log)) mS
    have r : 0 < 1 - s := by linarith only [s1]
    have q := rpow_nonneg s0.le (-j)
    rw [abs_mul, abs_mul, abs_of_nonneg q]
    exact (mul_le_mul (mul_le_mul_of_nonneg_left (bh _) q) (bS _ r) (abs_nonneg _) (mul_nonneg q M0)).trans_eq (by ring)
  have i2' : IntegrableOn P2 (Ioo 0 1) := prod g C mg bg
  have i3' : IntegrableOn P3 (Ioo 0 1) := prod g' K mg' bg'
  have i4' : IntegrableOn P4 (Ioo 0 1) := by
    refine iP P4 (by simp only [hP4]; fun_prop) (C * C) (by positivity) fun s s0 s1 => ?_
    have r : 0 < 1 - s := by linarith only [s1]
    have q := mul_nonneg (rpow_nonneg s0.le (-j)) (rpow_nonneg r.le (-i))
    simp only [hP4]
    rw [abs_mul, abs_mul, abs_of_nonneg q]
    exact (mul_le_mul (mul_le_mul_of_nonneg_left (bg _) q) (bg _) (abs_nonneg _) (mul_nonneg q C0)).trans_eq (by ring)
  have ii : ∀ {P : ℝ → ℝ}, IntegrableOn P (Ioo 0 1) → IntervalIntegrable P volume 0 1 := fun h =>
    (intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).2 h
  have toI : ∀ P : ℝ → ℝ, ∫ s in Ioo (0:ℝ) 1, P s = ∫ s in (0:ℝ)..1, P s := fun P => by
    rw [intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo]
  -- integration by parts
  set H : ℝ → ℝ := fun s => S (1 - s) * (s ^ (1 - j) * g (log s) - g 0) with hH
  have dH : ∀ s ∈ Ioo (0:ℝ) 1, HasDerivAt H (P1 s + (1 - j) * P2 s + P3 s) s := by
    intro s hs
    have s0 : 0 < s := hs.1
    have r : 0 < 1 - s := by linarith only [hs.2]
    have A := (dS (1 - s) r).comp s ((hasDerivAt_id s).const_sub 1)
    have B := ((hasDerivAt_rpow_const (p := 1 - j) (Or.inl s0.ne')).mul ((D (log s)).comp s (hasDerivAt_log s0.ne'))).sub_const (g 0)
    refine (A.mul B).congr_deriv ?_
    have e1 : s ^ (1 - j - 1) = s ^ (-j) := by ring_nf
    have e2 : s ^ (1 - j) * s⁻¹ = s ^ (-j) := by
      rw [← rpow_neg_one, ← rpow_add s0]; ring_nf
    simp only [hP1, hP2, hP3, Function.comp_apply, id_eq, Pi.mul_apply]
    rw [e1]
    linear_combination (S (1 - s) * g' (log s)) * e2
  have H0 : Tendsto H (𝓝[>] 0) (𝓝 (S 1 * (-g 0))) := by
    have a : Tendsto (fun s => S (1 - s)) (𝓝[>] (0:ℝ)) (𝓝 (S 1)) := by
      have c := (dS 1 one_pos).continuousAt
      have l : Tendsto (fun s : ℝ => 1 - s) (𝓝[>] 0) (𝓝 1) := by
        have : Tendsto (fun s : ℝ => 1 - s) (𝓝 0) (𝓝 (1 - 0)) := tendsto_const_nhds.sub tendsto_id
        rw [sub_zero] at this; exact this.mono_left nhdsWithin_le_nhds
      exact c.tendsto.comp l
    have b : Tendsto (fun s => s ^ (1 - j) * g (log s)) (𝓝[>] (0:ℝ)) (𝓝 0) := by
      have p : Tendsto (fun s : ℝ => s ^ (1 - j)) (𝓝[>] 0) (𝓝 0) := by
        have h := (continuousAt_rpow_const 0 (1 - j) (Or.inr (by linarith only [j1]))).tendsto
        rw [zero_rpow (by linarith only [j1])] at h
        exact h.mono_left nhdsWithin_le_nhds
      refine squeeze_zero_norm' (a := fun s => s ^ (1 - j) * C) ?_ (by simpa only [zero_mul] using p.mul_const C)
      filter_upwards [self_mem_nhdsWithin] with s (s0 : 0 < s)
      rw [norm_mul, Real.norm_of_nonneg (rpow_nonneg s0.le _)]
      exact mul_le_mul_of_nonneg_left (bg _) (rpow_nonneg s0.le _)
    have := a.mul (b.sub_const (g 0))
    rwa [zero_sub] at this
  have H1 : Tendsto H (𝓝[<] 1) (𝓝 0) := by
    have p : Tendsto (fun s : ℝ => C / i * (C + 2 * K + 4 * C) * (1 - s) ^ (1 - i)) (𝓝[<] 1) (𝓝 0) := by
      have c : Continuous (fun s : ℝ => (1 - s) ^ (1 - i)) :=
        (continuous_const.sub continuous_id).rpow_const fun _ => Or.inr (by linarith only [i1])
      have h := c.tendsto 1
      rw [sub_self, zero_rpow (by linarith only [i1])] at h
      have := (h.mono_left (nhdsWithin_le_nhds (s := Iio 1))).const_mul (C / i * (C + 2 * K + 4 * C))
      rwa [mul_zero] at this
    refine squeeze_zero_norm' ?_ p
    filter_upwards [Ioo_mem_nhdsLT (zero_lt_one' ℝ)] with s hs
    have r : 0 < 1 - s := by linarith only [hs.2]
    simp only [hH]
    rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]
    refine (mul_le_mul (bS _ r) (near s hs.1 hs.2) (abs_nonneg _)
      (mul_nonneg (div_nonneg C0 i0.le) (rpow_nonneg r.le _))).trans_eq ?_
    have e : (1 - s) ^ (1 - i) = (1 - s) ^ (-i) * (1 - s) := by
      conv_rhs => arg 2; rw [← rpow_one (1 - s)]
      rw [← rpow_add r]; ring_nf
    rw [e]; ring
  have i23 : IntegrableOn (fun s => (1 - j) * P2 s) (Ioo 0 1) := i2'.const_mul _
  have parts : (∫ s in (0:ℝ)..1, P1 s) + (1 - j) * (∫ s in (0:ℝ)..1, P2 s) + (∫ s in (0:ℝ)..1, P3 s)
      = S 1 * g 0 := by
    have h := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_tendsto zero_lt_one dH
      (ii ((i1'.add i23).add i3')) H0 H1
    have e1 : ∫ s in (0:ℝ)..1, (P1 s + (1 - j) * P2 s + P3 s) = (∫ s in (0:ℝ)..1, P1 s)
        + (1 - j) * (∫ s in (0:ℝ)..1, P2 s) + (∫ s in (0:ℝ)..1, P3 s) := by
      have a := ii i1'
      have b : IntervalIntegrable (fun s => (1 - j) * P2 s) volume 0 1 := ii i23
      rw [intervalIntegral.integral_add (a.add b) (ii i3'), intervalIntegral.integral_add a b,
        intervalIntegral.integral_const_mul]
    rw [e1] at h
    rw [h]; ring
  -- the derivative of the tail
  set S' : ℝ → ℝ := fun w => ∫ z in Ioi w, z ^ (-1 - i) * g' (log z) with hS'
  have S'v : ∀ w, 0 < w → S' w = -(w ^ (-i) * g (log w)) + i * S w := by
    intro w w0
    have F : ∀ z ∈ Ici w, HasDerivAt (fun z => z ^ (-i) * g (log z))
        (z ^ (-1 - i) * g' (log z) - i * (z ^ (-1 - i) * g (log z))) z := by
      intro z hz
      have z0 : 0 < z := w0.trans_le hz
      have h := (hasDerivAt_rpow_const (p := -i) (Or.inl z0.ne')).mul ((D (log z)).comp z (hasDerivAt_log z0.ne'))
      refine h.congr_deriv ?_
      have e1 : z ^ (-i - 1) = z ^ (-1 - i) := by ring_nf
      have e2 : z ^ (-i) * z⁻¹ = z ^ (-1 - i) := by rw [← rpow_neg_one, ← rpow_add z0]; ring_nf
      simp only [Function.comp_apply]
      rw [e1]
      linear_combination (g' (log z)) * e2
    have I1 := iS g' mg' K bg' w w0
    have I2 := (iS g mg C bg w w0).const_mul i
    have l : Tendsto (fun z => z ^ (-i) * g (log z)) atTop (𝓝 0) := by
      refine squeeze_zero_norm' (a := fun z => z ^ (-i) * C) ?_
        (by simpa only [zero_mul] using (tendsto_rpow_neg_atTop i0).mul_const C)
      filter_upwards [eventually_gt_atTop (0:ℝ)] with z z0
      rw [norm_mul, Real.norm_of_nonneg (rpow_nonneg z0.le _)]
      exact mul_le_mul_of_nonneg_left (bg _) (rpow_nonneg z0.le _)
    have h := integral_Ioi_of_hasDerivAt_of_tendsto' F (I1.sub I2) l
    rw [integral_sub I1 I2, integral_const_mul] at h
    simp only [hS', hS]
    linear_combination h
  have second : ∫ s in Ioo (0:ℝ) 1, s ^ (-j) * g (log s) * S' (1 - s)
      = -(∫ s in (0:ℝ)..1, P4 s) + i * ∫ s in (0:ℝ)..1, P2 s := by
    have e : ∀ s ∈ Ioo (0:ℝ) 1, s ^ (-j) * g (log s) * S' (1 - s) = -P4 s + i * P2 s := by
      intro s hs
      rw [S'v _ (by linarith only [hs.2])]
      simp only [hP4, hP2]; ring
    have a : Integrable (fun x => -P4 x) (volume.restrict (Ioo (0:ℝ) 1)) := i4'.neg
    rw [setIntegral_congr_fun measurableSet_Ioo e, integral_add a (i2'.const_mul i), integral_neg,
      integral_const_mul, toI, toI]
  -- the remainder
  have R : ∀ s ∈ Ioo (0:ℝ) 1, P1 s + P4 s
      = (1 - s) ^ (-1 - i) * g (log (1 - s)) * ((1 - (1 - s)) ^ (-j) * g (log (1 - (1 - s))) - g 0) := by
    intro s hs
    have r : 0 < 1 - s := by linarith only [hs.2]
    have e1 : s ^ (1 - j) = s ^ (-j) * s := by
      conv_rhs => arg 2; rw [← rpow_one s]
      rw [← rpow_add hs.1]; ring_nf
    rw [show 1 - (1 - s) = s by ring]
    simp only [hP1, hP4]
    rw [e1, ← split s r]; ring
  set F : ℝ → ℝ := fun z => z ^ (-1 - i) * g (log z) * ((1 - z) ^ (-j) * g (log (1 - z)) - g 0) with hF
  have iF1 : IntervalIntegrable (fun s => F (1 - s)) volume 0 1 := by
    refine ii ((i1'.add i4').congr ((ae_restrict_iff' measurableSet_Ioo).2 (ae_of_all _ fun s hs => ?_)))
    exact R s hs
  have iF : IntervalIntegrable F volume 0 1 := by
    have := (iF1.comp_sub_left 1).symm
    simpa only [sub_sub_cancel, sub_zero, sub_self] using this
  have remv : (∫ s in (0:ℝ)..1, P1 s) + (∫ s in (0:ℝ)..1, P4 s) = ∫ z in (0:ℝ)..1, F z := by
    rw [← intervalIntegral.integral_add (ii i1') (ii i4'), ← toI, setIntegral_congr_fun measurableSet_Ioo R, toI]
    change ∫ s in (0:ℝ)..1, F (1 - s) = _
    rw [intervalIntegral.integral_comp_sub_left, sub_self, sub_zero]
  refine ⟨?_, (intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).1 iF⟩
  change (∫ s in Ioo (0:ℝ) 1, P3 s) + (∫ s in Ioo (0:ℝ) 1, s ^ (-j) * g (log s) * S' (1 - s))
    = g 0 * S 1 + (i + j - 1) * (∫ s in Ioo (0:ℝ) 1, P2 s) - ∫ z in Ioo (0:ℝ) 1, F z
  rw [second, toI, toI, toI]
  linear_combination parts - remv

/-- the two halves of `(0,1)` recombined -/
lemma flux_split {i j : ℝ} (i0 : 0 < i) (i1 : i < 1) (j0 : 0 < j) (j1 : j < 1) {g : ℝ → ℝ} (cg : Continuous g)
    {C : ℝ} (bg : ∀ t, |g t| ≤ C) (g00 : g 0 ≠ 0)
    (iF : IntegrableOn (fun z => z ^ (-1 - i) * g (log z) * ((1 - z) ^ (-j) * g (log (1 - z)) - g 0)) (Ioo 0 1)) :
    IntegrableOn (fun u => u ^ (-1 - i) * g (log u) * (1 - (1 - u) ^ (-1 - j) * g (log (1 - u)) / g 0))
      (Ioo 0 (1/2)) ∧
    g 0 * (∫ z in Ioi (1:ℝ), z ^ (-1 - i) * g (log z))
      - (∫ z in Ioo (0:ℝ) 1, z ^ (-1 - i) * g (log z) * ((1 - z) ^ (-j) * g (log (1 - z)) - g 0))
    = g 0 * ((∫ z in Ioi (1/2:ℝ), z ^ (-1 - i) * g (log z))
      + (∫ u in Ioo (0:ℝ) (1/2), u ^ (-1 - i) * g (log u) * (1 - (1 - u) ^ (-1 - j) * g (log (1 - u)) / g 0)))
      + (∫ u in Ioo (0:ℝ) (1/2), u ^ (-i) * (1 - u) ^ (-1 - j) * g (log u) * g (log (1 - u)))
      - (∫ u in Ioo (0:ℝ) (1/2), u ^ (-j) * (1 - u) ^ (-1 - i) * g (log u) * g (log (1 - u))) := by
  have mg := cg.measurable
  have C0 : 0 ≤ C := (abs_nonneg _).trans (bg 0)
  have h2 : (0:ℝ) < 1/2 := by norm_num
  set G : ℝ → ℝ := fun u => g (log u) * g (log (1 - u)) with hG
  have bG : ∀ u, |G u| ≤ C * C := fun u => by
    simp only [hG]; rw [abs_mul]; exact mul_le_mul (bg _) (bg _) (abs_nonneg _) C0
  -- the weights with one singular end on `(0,1/2)`
  have half : ∀ e p : ℝ, -1 < e → IntegrableOn (fun u => u ^ e * (1 - u) ^ p * G u) (Ioo 0 (1/2)) := by
    intro e p e1
    have a : IntervalIntegrable (fun u : ℝ => u ^ e) volume 0 (1/2) := intervalIntegral.intervalIntegrable_rpow' e1
    have b : ContinuousOn (fun u : ℝ => (1 - u) ^ p) (uIcc 0 (1/2)) := by
      rw [uIcc_of_le h2.le]
      exact (continuousOn_const.sub continuousOn_id).rpow_const fun x hx => Or.inl (by
        have := hx.2; exact (show (0:ℝ) < 1 - x by linarith only [this]).ne')
    exact ((intervalIntegrable_iff_integrableOn_Ioo_of_le h2.le).1 (a.mul_continuousOn b)).mul_bdd (c := C * C)
      (Measurable.aestronglyMeasurable (by simp only [hG]; fun_prop))
      (ae_of_all _ fun u => by rw [Real.norm_eq_abs]; exact bG u)
  have W1 := half (-i) (-1 - j) (by linarith only [i1])
  have W2 := half (-j) (-1 - i) (by linarith only [j1])
  set F : ℝ → ℝ := fun z => z ^ (-1 - i) * g (log z) * ((1 - z) ^ (-j) * g (log (1 - z)) - g 0) with hF
  set Y : ℝ → ℝ := fun u => u ^ (-1 - i) * g (log u) * (1 - (1 - u) ^ (-1 - j) * g (log (1 - u)) / g 0) with hY
  have Fh : IntegrableOn F (Ioo 0 (1/2)) := iF.mono_set (Ioo_subset_Ioo_right (by norm_num))
  have key : ∀ u ∈ Ioo (0:ℝ) (1/2), g 0 * Y u = -F u - u ^ (-i) * (1 - u) ^ (-1 - j) * G u := by
    intro u hu
    have u0 : 0 < u := hu.1
    have r : 0 < 1 - u := by linarith only [hu.2]
    have e1 : (1 - u) ^ (-j) = (1 - u) ^ (-1 - j) * (1 - u) := by
      conv_rhs => arg 2; rw [← rpow_one (1 - u)]
      rw [← rpow_add r]; ring_nf
    have e2 : u ^ (-i) = u ^ (-1 - i) * u := by
      conv_rhs => arg 2; rw [← rpow_one u]
      rw [← rpow_add u0]; ring_nf
    simp only [hY, hF, hG]
    rw [e1, e2]
    field_simp
    ring
  have iY : IntegrableOn Y (Ioo 0 (1/2)) := by
    have h : IntegrableOn (fun u => (g 0)⁻¹ * (-F u - u ^ (-i) * (1 - u) ^ (-1 - j) * G u)) (Ioo 0 (1/2)) :=
      (Fh.neg.sub W1).const_mul _
    refine h.congr ((ae_restrict_iff' measurableSet_Ioo).2 (ae_of_all _ fun u hu => ?_))
    dsimp only; rw [← key u hu]; field_simp
  refine ⟨iY, ?_⟩
  have vY : g 0 * ∫ u in Ioo (0:ℝ) (1/2), Y u
      = -(∫ u in Ioo (0:ℝ) (1/2), F u) - ∫ u in Ioo (0:ℝ) (1/2), u ^ (-i) * (1 - u) ^ (-1 - j) * G u := by
    have e : ∫ u in Ioo (0:ℝ) (1/2), (-F u - u ^ (-i) * (1 - u) ^ (-1 - j) * G u)
        = -(∫ u in Ioo (0:ℝ) (1/2), F u) - ∫ u in Ioo (0:ℝ) (1/2), u ^ (-i) * (1 - u) ^ (-1 - j) * G u := by
      have a : Integrable (fun u => -F u) (volume.restrict (Ioo (0:ℝ) (1/2))) := Fh.neg
      rw [integral_sub a W1, integral_neg]
    rw [← integral_const_mul, setIntegral_congr_fun measurableSet_Ioo key, e]
  -- the upper half
  have toI : ∀ (P : ℝ → ℝ) (a b : ℝ), a ≤ b → ∫ s in Ioo a b, P s = ∫ s in a..b, P s := fun P a b h => by
    rw [intervalIntegral.integral_of_le h, integral_Ioc_eq_integral_Ioo]
  have iF' : IntervalIntegrable F volume 0 1 := (intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).2 iF
  have sF : ∫ z in (0:ℝ)..1, F z = (∫ z in (0:ℝ)..(1/2), F z) + ∫ z in (1/2:ℝ)..1, F z := by
    refine (intervalIntegral.integral_add_adjacent_intervals (iF'.mono_set ?_) (iF'.mono_set ?_)).symm
    · rw [uIcc_of_le h2.le, uIcc_of_le zero_le_one]; exact Icc_subset_Icc_right (by norm_num)
    · rw [uIcc_of_le (by norm_num : (1/2:ℝ) ≤ 1), uIcc_of_le zero_le_one]; exact Icc_subset_Icc_left (by norm_num)
  have iS : IntegrableOn (fun z => z ^ (-1 - i) * g (log z)) (Ioi (1/2)) := by
    refine (integrableOn_Ioi_rpow_of_lt (show -1 - i < -1 by linarith only [i0]) h2).mul_bdd (c := C)
      (Measurable.aestronglyMeasurable (by fun_prop)) (ae_of_all _ fun z => ?_)
    rw [Real.norm_eq_abs]; exact bg _
  have iS1 : IntegrableOn (fun z => z ^ (-1 - i) * g (log z)) (Ioi 1) :=
    iS.mono_set (Ioi_subset_Ioi (by norm_num))
  have sS : ∫ z in Ioi (1/2:ℝ), z ^ (-1 - i) * g (log z)
      = (∫ z in (1/2:ℝ)..1, z ^ (-1 - i) * g (log z)) + ∫ z in Ioi (1:ℝ), z ^ (-1 - i) * g (log z) :=
    (intervalIntegral.integral_interval_add_Ioi iS iS1).symm
  set V : ℝ → ℝ := fun z => z ^ (-1 - i) * g (log z) with hV
  set U : ℝ → ℝ := fun u => u ^ (-j) * (1 - u) ^ (-1 - i) * G u with hU
  have upper : ∫ z in (1/2:ℝ)..1, F z = (∫ u in (0:ℝ)..(1/2), U u) - g 0 * ∫ z in (1/2:ℝ)..1, V z := by
    have iV : IntervalIntegrable V volume (1/2) 1 :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le (by norm_num)).2 (iS.mono_set Ioc_subset_Ioi_self)
    have iU : IntervalIntegrable (fun z => U (1 - z)) volume (1/2) 1 := by
      have a : IntervalIntegrable U volume 0 (1/2) :=
        (intervalIntegrable_iff_integrableOn_Ioo_of_le h2.le).2 W2
      have := (a.comp_sub_left 1).symm
      rwa [show (1:ℝ) - 1/2 = 1/2 by norm_num, sub_zero] at this
    have e : ∀ z, F z = U (1 - z) - g 0 * V z := by
      intro z
      simp only [hF, hU, hV, hG, sub_sub_cancel]; ring
    have b : IntervalIntegrable (fun z => g 0 * V z) volume (1/2) 1 := iV.const_mul _
    simp only [e]
    rw [intervalIntegral.integral_sub iU b, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_comp_sub_left, sub_self, show (1:ℝ) - 1/2 = 1/2 by norm_num]
  have W1e : (fun u => u ^ (-i) * (1 - u) ^ (-1 - j) * g (log u) * g (log (1 - u)))
      = fun u => u ^ (-i) * (1 - u) ^ (-1 - j) * G u := by funext u; simp only [hG]; ring
  have W2e : (fun u => u ^ (-j) * (1 - u) ^ (-1 - i) * g (log u) * g (log (1 - u))) = U := by
    funext u; simp only [hU, hG]; ring
  change g 0 * (∫ z in Ioi (1:ℝ), V z) - (∫ z in Ioo (0:ℝ) 1, F z)
    = g 0 * ((∫ z in Ioi (1/2:ℝ), V z) + ∫ u in Ioo (0:ℝ) (1/2), Y u)
      + (∫ u in Ioo (0:ℝ) (1/2), u ^ (-i) * (1 - u) ^ (-1 - j) * g (log u) * g (log (1 - u)))
      - ∫ u in Ioo (0:ℝ) (1/2), u ^ (-j) * (1 - u) ^ (-1 - i) * g (log u) * g (log (1 - u))
  rw [W1e, W2e, mul_add, vY, sS, toI F 0 1 zero_le_one, toI F 0 (1/2) h2.le, toI U 0 (1/2) h2.le, sF, upper]
  ring

set_option maxHeartbeats 400000 in
lemma LSol.deriv_id {q : ℝ × ℝ} {f : ℝ → ℝ} {δ C : ℝ} (s : LSol q f δ C) {L : NNReal} (lf : LipschitzWith L f)
    (v : ℝ) :
    1 - (q.1 + q.2) + deriv f v / f v = Lc q * (LY q.1 q.2 f v + LY q.2 q.1 f v) ∧
    Continuous (deriv f) := by
  obtain ⟨b0, ba, hl⟩ := s.h
  have a0 : 0 < q.1 := b0.trans ba
  have a1 : q.1 < 1 := by linarith only [hl, b0]
  have b1 : q.2 < 1 := by linarith only [hl, a0]
  have C0 : 0 ≤ C := (abs_nonneg _).trans (s.abs 0)
  have S := sol_C1 (C := Real.toNNReal C ⊔ L) s.h (f := f) (lf.weaken le_sup_right)
    (fun x => (s.abs x).trans ((Real.le_coe_toNNReal C).trans (NNReal.coe_le_coe.2 le_sup_left))) s.eq
  set K : ℝ := ((Real.toNNReal C ⊔ L : NNReal) : ℝ) with hK
  have D : ∀ x, HasDerivAt f (deriv f x) x := fun x => (S.1 x)
  have bd : ∀ x, |deriv f x| ≤ K := S.2.1
  have cd : Continuous (deriv f) := S.2.2.continuous
  refine ⟨?_, cd⟩
  have mf := s.cont.measurable
  have md := cd.measurable
  have K0 : 0 ≤ K := (abs_nonneg _).trans (bd 0)
  have iB : ∀ (i j : ℝ), 0 ≤ i → i < 1 → 0 < j → j < 1 → ∀ (F G : ℝ → ℝ), Measurable F → Measurable G →
      ∀ M N : ℝ, (∀ x, |F x| ≤ M) → (∀ x, |G x| ≤ N) → ∀ t : ℝ,
      IntegrableOn (fun p => Lm i j p * (F (t + log p.1) * G (t + log p.2))) LS := by
    intro i j i0 i1 j0 j1 F G mF mG M N bF bG t
    refine Integrable.mul_bdd (c := M * N) (Lm_int i0 i1 j0 j1)
      (Measurable.aestronglyMeasurable (by fun_prop)) (ae_of_all _ fun p => ?_)
    rw [norm_mul]; exact mul_le_mul (bF _) (bG _) (norm_nonneg _) ((abs_nonneg _).trans (bF 0))
  have one : ∀ (i j : ℝ), 0 < i → i < 1 → 0 < j → j < 1 →
      HasDerivAt (fun t => ∫ p in LS, Lm j i p * (f (t + log p.1) * f (t + log p.2)))
        ((∫ p in LS, Lm j i p * (deriv f (v + log p.1) * f (v + log p.2)))
          + ∫ p in LS, Lm j i p * (f (v + log p.1) * deriv f (v + log p.2))) v := by
    intro i j i0 i1 j0 j1
    have I := Lm_int j0.le j1 i0 i1
    have h := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume.restrict LS)
      (F := fun t p => Lm j i p * (f (t + log p.1) * f (t + log p.2)))
      (F' := fun t p => Lm j i p * (deriv f (t + log p.1) * f (t + log p.2))
        + Lm j i p * (f (t + log p.1) * deriv f (t + log p.2)))
      (x₀ := v) (s := univ) (bound := fun p => ‖Lm j i p‖ * (K * C + C * K)) univ_mem
      (Eventually.of_forall fun t => (iB j i j0.le j1 i0 i1 f f mf mf C C s.abs s.abs t).aestronglyMeasurable)
      (iB j i j0.le j1 i0 i1 f f mf mf C C s.abs s.abs v)
      (((iB j i j0.le j1 i0 i1 _ f md mf K C bd s.abs v).aestronglyMeasurable).add
        (iB j i j0.le j1 i0 i1 f _ mf md C K s.abs bd v).aestronglyMeasurable)
      (ae_of_all _ fun p t _ => by
        rw [← mul_add, norm_mul]
        refine mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans (add_le_add ?_ ?_)) (norm_nonneg _)
        · rw [norm_mul]; exact mul_le_mul (bd _) (s.abs _) (norm_nonneg _) K0
        · rw [norm_mul]; exact mul_le_mul (s.abs _) (bd _) (norm_nonneg _) C0)
      (I.norm.mul_const _)
      (ae_of_all _ fun p t _ => by
        have A := (D (t + log p.1)).comp_add_const t (log p.1)
        have B := (D (t + log p.2)).comp_add_const t (log p.2)
        exact ((A.mul B).const_mul (Lm j i p)).congr_deriv (by ring))
    refine h.2.congr_deriv ?_
    exact integral_add (iB j i j0.le j1 i0 i1 _ f md mf K C bd s.abs v)
      (iB j i j0.le j1 i0 i1 f _ mf md C K s.abs bd v)
  -- differentiate the equation
  have eq2 : f = fun t => Lc q * ((∫ p in LS, Lm q.2 q.1 p * (f (t + log p.1) * f (t + log p.2)))
      + ∫ p in LS, Lm q.1 q.2 p * (f (t + log p.1) * f (t + log p.2))) := by
    funext t
    conv_lhs => rw [s.eq t]
    congr 1
    rw [← integral_add (iB q.2 q.1 b0.le b1 a0 a1 f f mf mf C C s.abs s.abs t)
      (iB q.1 q.2 a0.le a1 b0 b1 f f mf mf C C s.abs s.abs t)]
    unfold LB
    congr 1; funext p
    unfold Lwt Lm
    ring
  have E := s.eq v
  have d2 := ((one q.1 q.2 a0 a1 b0 b1).add (one q.2 q.1 b0 b1 a0 a1)).const_mul (Lc q)
  have d1 := d2.congr_of_eventuallyEq (f₁ := f) (Eventually.of_forall fun t => congrFun eq2 t)
  -- iterated form, shifted to the base point
  have key : ∀ i j : ℝ, 0 < i → i < 1 → 0 < j → j < 1 →
      (∫ p in LS, Lm j i p * (deriv f (v + log p.1) * f (v + log p.2)))
        + (∫ p in LS, Lm j i p * (f (v + log p.1) * deriv f (v + log p.2)))
      = f v * LY i j f v + (i + j - 1) * (∫ p in LS, Lm j i p * (f (v + log p.1) * f (v + log p.2)))
        + (∫ u in Ioo (0:ℝ) (1/2), u ^ (-i) * (1 - u) ^ (-1 - j) * f (v + log u) * f (v + log (1 - u)))
        - (∫ u in Ioo (0:ℝ) (1/2), u ^ (-j) * (1 - u) ^ (-1 - i) * f (v + log u) * f (v + log (1 - u))) := by
    intro i j i0 i1 j0 j1
    have iter : ∀ (F G : ℝ → ℝ), Measurable F → Measurable G → ∀ M N : ℝ, (∀ x, |F x| ≤ M) → (∀ x, |G x| ≤ N) →
        ∫ p in LS, Lm j i p * (F (v + log p.1) * G (v + log p.2))
          = ∫ t in Ioo (0:ℝ) 1, t ^ (-j) * F (v + log t) * ∫ z in Ioi (1 - t), z ^ (-1 - i) * G (v + log z) := by
      intro F G mF mG M N bF bG
      rw [LSfub (iB j i j0.le j1 i0 i1 F G mF mG M N bF bG v)]
      refine setIntegral_congr_fun measurableSet_Ioo fun t _ => ?_
      dsimp only
      rw [← integral_const_mul]
      congr 1; funext z
      unfold Lm; ring
    have F := flux_one i0 i1 j0 j1 (g := fun t => f (v + t)) (g' := fun t => deriv f (v + t)) (C := C) (K := K)
      (fun t => (D (v + t)).comp_const_add v t) (cd.comp (continuous_const_add v)) (fun t => s.abs _) (fun t => bd _)
    have G := flux_split i0 i1 j0 j1 (g := fun t => f (v + t)) (s.cont.comp (continuous_const_add v))
      (C := C) (fun t => s.abs _) (s.pos _).ne' F.2
    have F1 := F.1
    have G2 := G.2
    simp only [add_zero] at F1 G2
    rw [iter _ f md mf K C bd s.abs, iter f _ mf md C K s.abs bd, iter f f mf mf C C s.abs s.abs]
    unfold LY
    linear_combination F1 + G2
  have k1 := key q.1 q.2 a0 a1 b0 b1
  have k2 := key q.2 q.1 b0 b1 a0 a1
  have U := (D v).unique d1
  rw [k1, k2] at U
  have E2 : f v = Lc q * ((∫ p in LS, Lm q.2 q.1 p * (f (v + log p.1) * f (v + log p.2)))
      + ∫ p in LS, Lm q.1 q.2 p * (f (v + log p.1) * f (v + log p.2))) := congrFun eq2 v
  have f0 := (s.pos v).ne'
  have U2 : deriv f v = f v * (Lc q * (LY q.1 q.2 f v + LY q.2 q.1 f v)) - (1 - (q.1 + q.2)) * f v := by
    linear_combination U - (q.1 + q.2 - 1) * E2
  rw [U2, sub_div, mul_div_cancel_left₀ _ f0, mul_div_cancel_right₀ _ f0]
  ring

end
end Smol1
