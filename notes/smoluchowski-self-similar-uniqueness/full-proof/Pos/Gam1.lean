import Pos.Defs
/-! Gamma and series bounds used by the regions (PAPER.md 681-795). -/
open MeasureTheory Set Filter Topology Real Bio.smoluchowski_self_similar_uniqueness
namespace Smol1
noncomputable section

/-- `(l)_n / n!` -/
def pf (l : ℝ) (n : ℕ) : ℝ := ∏ i ∈ Finset.range n, ((i:ℝ) + l) / (i + 1)
lemma pf_zero (l : ℝ) : pf l 0 = 1 := by simp [pf]
lemma pf_succ (l : ℝ) (n : ℕ) : pf l (n + 1) = pf l n * ((n + l) / (n + 1)) := by
  rw [pf, Finset.prod_range_succ]; rfl
lemma pf_pos {l : ℝ} (l0 : 0 < l) (n : ℕ) : 0 < pf l n :=
  Finset.prod_pos fun i _ => by positivity
lemma hc_eq (l : ℝ) (n : ℕ) : hc l n = (1 - l) * (1 + l / (n + 1)) * pf l n := rfl
lemma hc_nonneg {l : ℝ} (l0 : 0 < l) (l1 : l ≤ 1) (n : ℕ) : 0 ≤ hc l n := by
  rw [hc_eq]
  have := (pf_pos l0 n).le
  have : (0:ℝ) ≤ 1 - l := by linarith
  positivity
/-- telescoping: `(1-l) π_n/(n+1) = π_n - π_{n+1}` -/
lemma pf_tel (l : ℝ) (n : ℕ) : (1 - l) * (pf l n / (n + 1)) = pf l n - pf l (n + 1) := by
  have : (n:ℝ) + 1 ≠ 0 := by positivity
  rw [pf_succ]; field_simp; ring
lemma pf_sum (l : ℝ) (N : ℕ) : ∑ n ∈ Finset.range N, (1 - l) * (pf l n / (n + 1)) = 1 - pf l N := by
  simp_rw [pf_tel]; rw [Finset.sum_range_sub', pf_zero]
lemma summable_hc_div {l : ℝ} (l0 : 0 < l) (l1 : l < 1) : Summable fun n : ℕ => hc l (n + 1) / (n + 1) := by
  have s : Summable fun n : ℕ => (1 - l) * (pf l n / (n + 1)) := by
    refine summable_of_sum_range_le (c := 1) (fun n => ?_) (fun N => ?_)
    · have := pf_pos l0 n; have : (0:ℝ) ≤ 1 - l := by linarith
      positivity
    · rw [pf_sum]; linarith [pf_pos l0 N]
  refine Summable.of_nonneg_of_le (fun n => ?_) (fun n => ?_) (s.mul_left 2)
  · have := hc_nonneg l0 l1.le (n+1); positivity
  have h1 : pf l (n+1) ≤ pf l n := by
    rw [pf_succ]
    refine mul_le_of_le_one_right (pf_pos l0 n).le ?_
    rw [div_le_one (by positivity)]; linarith
  have h2 : l / (((n+1 : ℕ):ℝ) + 1) ≤ 1 := by
    rw [div_le_one (by positivity)]; push_cast; linarith [n.cast_nonneg (α := ℝ)]
  have h3 : hc l (n+1) ≤ (1 - l) * 2 * pf l n := by
    rw [hc_eq]
    exact mul_le_mul (mul_le_mul_of_nonneg_left (by linarith) (by linarith)) h1 (pf_pos l0 _).le (by linarith)
  calc hc l (n+1) / (n+1) ≤ (1 - l) * 2 * pf l n / (n+1) := by gcongr
    _ = _ := by ring

/-! ### the series `H_λ` -/
lemma lint_pow {p : ℝ} (hp : -1 < p) : ∫⁻ x in Ioo (0:ℝ) 1, ENNReal.ofReal (x ^ p) = ENNReal.ofReal (1 / (p + 1)) := by
  have i : IntegrableOn (fun x : ℝ => x ^ p) (Ioc 0 1) := by
    have := intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := 1) hp
    rwa [intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one] at this
  rw [← ofReal_integral_eq_lintegral_ofReal (i.mono_set Ioo_subset_Ioc_self)
    ((ae_restrict_iff' measurableSet_Ioo).2 (ae_of_all _ fun x hx => Real.rpow_nonneg hx.1.le p)),
    ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le zero_le_one, integral_rpow (Or.inl hp),
    Real.one_rpow, Real.zero_rpow (by linarith : p + 1 ≠ 0), sub_zero]
lemma pf_hasSum {l x : ℝ} (hx : |x| < 1) : HasSum (fun n => pf l n * x ^ n) (1 / (1 - x) ^ l) := by
  have h := (Real.one_div_one_sub_rpow_hasFPowerSeriesOnBall_zero l).hasSum (y := x) (by
    rw [Metric.mem_eball, edist_zero_right, ← ofReal_norm_eq_enorm, Real.norm_eq_abs]
    exact_mod_cast ENNReal.ofReal_lt_one.2 hx)
  rw [zero_add] at h
  refine h.congr_fun fun n => ?_
  rw [FormalMultilinearSeries.ofScalars_apply_eq, smul_eq_mul, fi_choose]
  rfl
/-- `Σ_{n≥1} (l)_n/(n! n) = ψ(1) - ψ(1-l)` -/
def As (l : ℝ) : ℝ := ∑' n : ℕ, pf l (n + 1) / (n + 1)
def Sl (l : ℝ) : ℝ := ∑' k : ℕ, 1 / ((k + 1) * (k + 2 - l))

lemma Sl_summable {l : ℝ} (l0 : 0 ≤ l) (l1 : l < 1) : Summable fun k : ℕ => 1 / (((k:ℝ) + 1) * (k + 2 - l)) := by
  have s : Summable fun k : ℕ => 1 / ((k:ℝ) + 1) ^ 2 := by
    have := (summable_nat_add_iff 1).2 (Real.summable_one_div_nat_pow.2 one_lt_two)
    simpa using this
  refine Summable.of_nonneg_of_le (fun k => ?_) (fun k => ?_) s
  all_goals
    have : (0:ℝ) < k + 2 - l := by linarith [k.cast_nonneg (α := ℝ)]
  · positivity
  · rw [sq]; gcongr; linarith
/-- telescoping `Σ (1/(k+a) - 1/(k+1+a)) = 1/a` -/
lemma tel_hasSum {a : ℝ} (a0 : 0 < a) : HasSum (fun k : ℕ => 1 / ((k:ℝ) + a) - 1 / ((k:ℝ) + 1 + a)) (1 / a) := by
  have nn : ∀ k : ℕ, 0 ≤ 1 / ((k:ℝ) + a) - 1 / ((k:ℝ) + 1 + a) := fun k => by
    have : (0:ℝ) < k + a := by positivity
    exact sub_nonneg.2 (one_div_le_one_div_of_le this (by linarith))
  rw [hasSum_iff_tendsto_nat_of_nonneg nn]
  have e : (fun n : ℕ => ∑ k ∈ Finset.range n, (1 / ((k:ℝ) + a) - 1 / ((k:ℝ) + 1 + a))) = fun n : ℕ => 1 / a - 1 / ((n:ℝ) + a) := by
    funext n
    have := Finset.sum_range_sub' (fun k : ℕ => 1 / ((k:ℝ) + a)) n
    simpa only [Nat.cast_add, Nat.cast_one, Nat.cast_zero, zero_add] using this
  rw [e]
  have : Tendsto (fun n : ℕ => 1 / ((n:ℝ) + a)) atTop (𝓝 0) := by
    simp only [one_div]
    exact (tendsto_natCast_atTop_atTop.atTop_add (tendsto_const_nhds (x := a))).inv_tendsto_atTop
  simpa using this.const_sub (1 / a)
lemma As_eq {l : ℝ} (l0 : 0 < l) (l1 : l < 1) : As l = 1 / (1 - l) - (1 - l) * Sl l := by
  set f : ℝ → ℝ := fun x => (1 / (1 - x) ^ l - 1) / x with hf
  -- left side as an integral
  have L : ∫⁻ x in Ioo (0:ℝ) 1, ENNReal.ofReal (f x) = ∑' n : ℕ, ENNReal.ofReal (pf l (n+1) / (n+1)) := by
    have e : ∀ x ∈ Ioo (0:ℝ) 1, ENNReal.ofReal (f x) = ∑' n : ℕ, ENNReal.ofReal (pf l (n+1) * x ^ (n:ℝ)) := by
      intro x hx
      have h := (hasSum_nat_add_iff' 1).2 (pf_hasSum (l := l) (x := x) (by rw [abs_of_pos hx.1]; exact hx.2))
      simp only [Finset.sum_range_one, pf_zero, pow_zero, mul_one] at h
      have h' : HasSum (fun n : ℕ => pf l (n+1) * x ^ (n:ℝ)) (f x) := by
        refine (h.div_const x).congr_fun fun n => ?_
        rw [Real.rpow_natCast, pow_succ, ← mul_assoc, mul_div_cancel_right₀ _ hx.1.ne']
      rw [← h'.tsum_eq, ENNReal.ofReal_tsum_of_nonneg (fun n => mul_nonneg (pf_pos l0 _).le (Real.rpow_nonneg hx.1.le _)) h'.summable]
    rw [setLIntegral_congr_fun measurableSet_Ioo e, lintegral_tsum (fun n => by fun_prop)]
    refine tsum_congr fun n => ?_
    simp_rw [ENNReal.ofReal_mul (pf_pos l0 (n+1)).le]
    rw [lintegral_const_mul _ (by fun_prop), lint_pow (by linarith [n.cast_nonneg (α := ℝ)]),
      ← ENNReal.ofReal_mul (pf_pos l0 (n+1)).le, mul_one_div]
  -- the reflected integral
  have R : ∫⁻ x in Ioo (0:ℝ) 1, ENNReal.ofReal (f x) = ∑' k : ℕ, ENNReal.ofReal (1 / ((k:ℝ) + (1 - l)) - 1 / ((k:ℝ) + 1)) := by
    have r : ∫⁻ x in Ioo (0:ℝ) 1, ENNReal.ofReal (f x) = ∫⁻ x in Ioo (0:ℝ) 1, ENNReal.ofReal (f (1 - x)) := by
      have h := (Measure.measurePreserving_sub_left volume (1:ℝ)).setLIntegral_comp_preimage_emb
        (MeasurableEquiv.subLeft (1:ℝ)).measurableEmbedding (fun x => ENNReal.ofReal (f x)) (Ioo 0 1)
      rw [show (fun x : ℝ => 1 - x) ⁻¹' Ioo 0 1 = Ioo 0 1 by
        ext x; simp only [mem_preimage, mem_Ioo]; constructor <;> intro h <;> constructor <;> linarith [h.1, h.2]] at h
      exact h.symm
    have e : ∀ x ∈ Ioo (0:ℝ) 1, ENNReal.ofReal (f (1 - x)) = ∑' k : ℕ, ENNReal.ofReal (x ^ ((k:ℝ) - l) - x ^ (k:ℝ)) := by
      intro x hx
      have nn : ∀ k : ℕ, 0 ≤ x ^ ((k:ℝ) - l) - x ^ (k:ℝ) := fun k =>
        sub_nonneg.2 (Real.rpow_le_rpow_of_exponent_ge hx.1 hx.2.le (by linarith))
      have g := hasSum_geometric_of_lt_one hx.1.le hx.2
      have h : HasSum (fun k : ℕ => x ^ ((k:ℝ) - l) - x ^ (k:ℝ)) (f (1 - x)) := by
        have h := g.mul_left (x ^ (-l) - 1)
        have ev : f (1 - x) = (x ^ (-l) - 1) * (1 - x)⁻¹ := by
          simp only [hf, sub_sub_cancel]
          rw [Real.rpow_neg hx.1.le, one_div, div_eq_mul_inv]
        rw [ev]
        refine h.congr_fun fun k => ?_
        rw [sub_eq_add_neg (k:ℝ), Real.rpow_add hx.1, Real.rpow_natCast]; ring
      rw [← h.tsum_eq, ENNReal.ofReal_tsum_of_nonneg nn h.summable]
    rw [r, setLIntegral_congr_fun measurableSet_Ioo e, lintegral_tsum (fun n => by fun_prop)]
    refine tsum_congr fun k => ?_
    have k0 : (0:ℝ) ≤ k := k.cast_nonneg
    have i1 : IntegrableOn (fun x : ℝ => x ^ ((k:ℝ) - l)) (Ioo 0 1) := by
      refine IntegrableOn.mono_set ?_ Ioo_subset_Ioc_self
      exact (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).1
        (intervalIntegral.intervalIntegrable_rpow' (by linarith))
    have i2 : IntegrableOn (fun x : ℝ => x ^ (k:ℝ)) (Ioo 0 1) := by
      refine IntegrableOn.mono_set ?_ Ioo_subset_Ioc_self
      exact (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).1
        (intervalIntegral.intervalIntegrable_rpow' (by linarith))
    have val : ∀ p : ℝ, -1 < p → ∫ x in Ioo (0:ℝ) 1, x ^ p = 1 / (p + 1) := fun p hp => by
      rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le zero_le_one, integral_rpow (Or.inl hp),
        Real.one_rpow, Real.zero_rpow (by linarith : p + 1 ≠ 0), sub_zero]
    have i3 : Integrable (fun x : ℝ => x ^ ((k:ℝ) - l) - x ^ (k:ℝ)) (volume.restrict (Ioo 0 1)) := Integrable.sub i1 i2
    rw [← ofReal_integral_eq_lintegral_ofReal i3 ((ae_restrict_iff' measurableSet_Ioo).2 (ae_of_all _ fun x hx =>
      sub_nonneg.2 (Real.rpow_le_rpow_of_exponent_ge hx.1 hx.2.le (by linarith)))), integral_sub i1 i2,
      val _ (by linarith), val _ (by linarith)]
    congr 3; ring
  have nn2 : ∀ k : ℕ, 0 ≤ 1 / ((k:ℝ) + (1 - l)) - 1 / ((k:ℝ) + 1) := fun k => by
    have : (0:ℝ) < k + (1 - l) := by linarith [k.cast_nonneg (α := ℝ)]
    exact sub_nonneg.2 (one_div_le_one_div_of_le this (by linarith))
  -- second series
  have t := tel_hasSum (a := 1 - l) (by linarith)
  have s2 : Summable fun k : ℕ => (1 - l) * (1 / (((k:ℝ) + 1) * (k + 2 - l))) := (Sl_summable l0.le l1).mul_left _
  have h2 : HasSum (fun k : ℕ => 1 / ((k:ℝ) + (1 - l)) - 1 / ((k:ℝ) + 1)) (1 / (1 - l) - (1 - l) * Sl l) := by
    have := t.sub (s2.hasSum)
    rw [tsum_mul_left] at this
    refine this.congr_fun fun k => ?_
    have k0 : (0:ℝ) ≤ k := k.cast_nonneg
    have h1 : (k:ℝ) + (1 - l) ≠ 0 := by linarith
    have h3 : (k:ℝ) + 2 - l ≠ 0 := by linarith
    have h4 : (k:ℝ) + 1 ≠ 0 := by positivity
    rw [show (k:ℝ) + 1 + (1 - l) = k + 2 - l by ring]
    field_simp; ring
  have nnA : ∀ n : ℕ, 0 ≤ pf l (n+1) / (n+1) := fun n => by
    have := (pf_pos l0 (n+1)).le; positivity
  have e := L.symm.trans R
  rw [← ENNReal.ofReal_tsum_of_nonneg nn2 h2.summable, h2.tsum_eq] at e
  have fin : Summable fun n : ℕ => pf l (n+1) / (n+1) := by
    have := ENNReal.summable_toReal (e ▸ ENNReal.ofReal_ne_top)
    exact this.congr fun n => ENNReal.toReal_ofReal (nnA n)
  rw [← ENNReal.ofReal_tsum_of_nonneg nnA fin] at e
  have h0 : 0 ≤ 1 / (1 - l) - (1 - l) * Sl l := h2.nonneg nn2
  exact (ENNReal.ofReal_eq_ofReal_iff (tsum_nonneg nnA) h0).1 e

lemma Sl_le {l : ℝ} (l0 : 0 ≤ l) (l1 : l < 1) : Sl l ≤ 1 / (1 - l / 2) := by
  have t := (tel_hasSum (a := 1) one_pos).mul_right (1 / (1 - l / 2))
  rw [div_one, one_mul] at t
  refine hasSum_le (fun k => ?_) (Sl_summable l0 l1).hasSum t
  have k0 : (0:ℝ) ≤ k := k.cast_nonneg
  have h2 : 0 < 1 - l / 2 := by linarith
  have e : (1 / ((k:ℝ) + 1) - 1 / ((k:ℝ) + 1 + 1)) * (1 / (1 - l / 2)) = 1 / (((k:ℝ) + 1) * ((k + 2) * (1 - l / 2))) := by
    have : (k:ℝ) + 1 ≠ 0 := by positivity
    have : (k:ℝ) + 1 + 1 ≠ 0 := by positivity
    rw [show (k:ℝ) + 2 = k + 1 + 1 by ring]; field_simp; ring
  rw [e]
  refine one_div_le_one_div_of_le (by positivity) (mul_le_mul_of_nonneg_left ?_ (by positivity))
  nlinarith
/-- tangent of `1/(1-lx)` at `x = 1/3`; the mean of `1/(k+2)` exceeds `1/3` -/
lemma le_Sl {l : ℝ} (l0 : 0 ≤ l) (l1 : l < 1) : 1 / (1 - l / 3) ≤ Sl l := by
  have h3 : 0 < 1 - l / 3 := by linarith
  set c := 1 / (1 - l / 3) with hc'
  have c0 : 0 < c := one_div_pos.2 h3
  have t1 := tel_hasSum (a := 1) one_pos
  have s1 : Summable fun k : ℕ => 1 / (((k:ℝ) + 1) * (k + 2)) := by simpa using Sl_summable (l := 0) le_rfl one_pos
  have s2 : Summable fun k : ℕ => 1 / (((k:ℝ) + 1) * (k + 2) ^ 2) := by
    refine Summable.of_nonneg_of_le (fun k => by positivity) (fun k => ?_) s1
    have k0 : (0:ℝ) ≤ k := k.cast_nonneg
    exact one_div_le_one_div_of_le (by positivity) (mul_le_mul_of_nonneg_left (by nlinarith) (by positivity))
  have e1 : ∑' k : ℕ, 1 / (((k:ℝ) + 1) * (k + 2)) = 1 := by
    have : HasSum (fun k : ℕ => 1 / (((k:ℝ) + 1) * (k + 2))) 1 := by
      rw [div_one] at t1
      refine t1.congr_fun fun k => ?_
      have h1 : (k:ℝ) + 1 ≠ 0 := by positivity
      have h2 : (k:ℝ) + 1 + 1 ≠ 0 := by positivity
      rw [div_sub_div _ _ h1 h2, show (k:ℝ) + 2 = k + 1 + 1 by ring]; congr 1; ring
    exact this.tsum_eq
  have m : 1 / 3 ≤ ∑' k : ℕ, 1 / (((k:ℝ) + 1) * (k + 2) ^ 2) := by
    refine le_trans ?_ (s2.sum_le_tsum (Finset.range 6) fun k _ => by positivity)
    norm_num [Finset.sum_range_succ]
  have h := ((s1.hasSum.mul_left (c - c ^ 2 * l / 3)).add (s2.hasSum.mul_left (c ^ 2 * l)))
  have le := hasSum_le (fun k => ?_) h (Sl_summable l0 l1).hasSum
  · rw [e1] at le
    change _ ≤ Sl l at le
    nlinarith [mul_le_mul_of_nonneg_left m (show 0 ≤ c ^ 2 * l by positivity)]
  have k0 : (0:ℝ) ≤ k := k.cast_nonneg
  have k1 : (k:ℝ) + 1 ≠ 0 := by positivity
  have k2 : (k:ℝ) + 2 ≠ 0 := by positivity
  have hx : 0 < 1 - l / (k + 2) := by
    have : l / (k + 2) < 1 := by rw [div_lt_one (by positivity)]; linarith
    linarith
  have tan : c - c ^ 2 * l / 3 + c ^ 2 * l * (1 / (k + 2)) ≤ 1 / (1 - l / (k + 2)) := by
    rw [le_div_iff₀ hx]
    have h1 : c * (1 - l / 3) = 1 := by rw [hc']; exact one_div_mul_cancel h3.ne'
    have e : (c - c ^ 2 * l / 3 + c ^ 2 * l * (1 / (k + 2))) * (1 - l / (k + 2))
        = 1 - (c * (l / (k + 2) - l / 3)) ^ 2 := by
      linear_combination (1 + c * (l / (k + 2) - l / 3)) * h1
    rw [e]; linarith [sq_nonneg (c * (l / (k + 2) - l / 3))]
  have e : 1 / (((k:ℝ) + 1) * (k + 2 - l)) = 1 / (1 - l / (k + 2)) * (1 / (((k:ℝ) + 1) * (k + 2))) := by
    rw [one_div_mul_one_div]; congr 1; field_simp
  rw [e]
  refine le_of_eq_of_le ?_ (mul_le_mul_of_nonneg_right tan (by positivity))
  field_simp

/-- `H_λ(0) - J_1 = Σ_{i≥2} J_i/i`, as `S₂/λ` with `S₂ = Σ_{i≥2} h_i(λ)/i` -/
def S2 (l : ℝ) : ℝ := ∑' i : ℕ, hc l (i + 2) / (i + 2)
lemma S2_summable {l : ℝ} (l0 : 0 < l) (l1 : l < 1) : Summable fun i : ℕ => hc l (i + 2) / (i + 2) := by
  have h := (summable_nat_add_iff 1).2 (summable_hc_div l0 l1)
  refine h.congr fun i => ?_
  push_cast; ring_nf
lemma S2_eq {l : ℝ} (l0 : 0 < l) (l1 : l < 1) :
    S2 l = 1 + l - l ^ 2 - (1 + l) * (1 - l) ^ 2 * Sl l - (1 - l) * (1 + l / 2) * l := by
  have sA : Summable fun n : ℕ => pf l (n+1) / (n+1) := by
    have := (summable_hc_div l0 l1)
    refine Summable.of_nonneg_of_le (fun n => by have := (pf_pos l0 (n+1)).le; positivity) (fun n => ?_)
      (this.mul_left (1 / (1 - l)))
    have p := (pf_pos l0 (n+1)).le
    have : (0:ℝ) < 1 - l := by linarith
    have : pf l (n+1) ≤ 1 / (1 - l) * hc l (n+1) := by
      rw [hc_eq]; field_simp
      have : (0:ℝ) ≤ l / (((n+1:ℕ):ℝ)+1) := by positivity
      nlinarith [mul_nonneg p this]
    rw [mul_div_assoc']; gcongr
  have tel : HasSum (fun n : ℕ => pf l (n+1) / (n+2)) (l / (1 - l)) := by
    have h : HasSum (fun n : ℕ => (1 - l) * (pf l n / (n + 1))) 1 := by
      have hs : Summable fun n : ℕ => pf l n / (n + 1) := by
        have := (summable_nat_add_iff (f := fun n : ℕ => pf l n / (n + 1)) 1).1
        refine this (Summable.of_nonneg_of_le (fun n => by have := (pf_pos l0 (n+1)).le; positivity) (fun n => ?_) sA)
        have := (pf_pos l0 (n+1)).le
        push_cast; gcongr; linarith
      have s := (hs.mul_left (1 - l)).hasSum
      have t : Tendsto (fun N => 1 - pf l N) atTop (𝓝 (∑' n : ℕ, (1 - l) * (pf l n / (n + 1)))) := by
        simpa only [pf_sum] using s.tendsto_sum_nat
      have t2 : Tendsto (fun N => pf l N) atTop (𝓝 (1 - ∑' n : ℕ, (1 - l) * (pf l n / (n + 1)))) := by
        simpa using t.const_sub 1
      have z : 1 - ∑' n : ℕ, (1 - l) * (pf l n / (n + 1)) = 0 := by
        have nn : 0 ≤ 1 - ∑' n : ℕ, (1 - l) * (pf l n / (n + 1)) :=
          ge_of_tendsto' t2 fun N => (pf_pos l0 N).le
        by_contra hne
        have pos := lt_of_le_of_ne nn (Ne.symm hne)
        -- a positive limit would make `Σ π_n/(n+1)` diverge
        have low : ∀ n, (1 - ∑' n : ℕ, (1 - l) * (pf l n / (n + 1))) ≤ pf l n := fun n => by
          have anti : Antitone (pf l) := antitone_nat_of_succ_le fun m => by
            rw [pf_succ]
            refine mul_le_of_le_one_right (pf_pos l0 m).le ?_
            rw [div_le_one (by positivity)]; linarith
          exact anti.le_of_tendsto t2 n
        have d : Summable fun n : ℕ => 1 / ((n:ℝ) + 1) := by
          refine Summable.of_nonneg_of_le (fun n => by positivity) (fun n => ?_)
            (hs.mul_left (1 / (1 - ∑' n : ℕ, (1 - l) * (pf l n / (n + 1)))))
          rw [div_mul_div_comm, one_mul, div_le_div_iff₀ (by positivity) (mul_pos pos (by positivity)), one_mul]
          exact mul_le_mul_of_nonneg_right (low n) (by positivity)
        have := (summable_nat_add_iff (f := fun n : ℕ => 1 / (n:ℝ)) 1).1 (by simpa using d)
        exact Real.not_summable_one_div_natCast this
      have e : ∑' n : ℕ, (1 - l) * (pf l n / (n + 1)) = 1 := by linarith
      rw [e] at s; exact s
    have h' := (hasSum_nat_add_iff' 1).2 h
    simp only [Finset.sum_range_one, pf_zero, Nat.cast_zero, zero_add, div_one, mul_one, sub_sub_cancel] at h'
    have := h'.div_const (1 - l)
    refine this.congr_fun fun n => ?_
    have : (1 - l) ≠ 0 := by linarith
    rw [mul_div_cancel_left₀ _ this]; push_cast; ring_nf
  have all : HasSum (fun n : ℕ => hc l (n+1) / (n+1)) ((1 - l) * (1 + l) * As l - (1 - l) * l * (l / (1 - l))) := by
    refine ((sA.hasSum.mul_left ((1 - l) * (1 + l))).sub (tel.mul_left ((1 - l) * l))).congr_fun fun n => ?_
    have : (n:ℝ) + 1 ≠ 0 := by positivity
    have : (n:ℝ) + 2 ≠ 0 := by positivity
    rw [hc_eq, show (((n+1:ℕ):ℝ) + 1) = (n:ℝ) + 2 by push_cast; ring]
    field_simp; ring
  have h := (hasSum_nat_add_iff' 1).2 all
  simp only [Finset.sum_range_one, Nat.cast_zero, zero_add, div_one] at h
  have h2 : S2 l = (1 - l) * (1 + l) * As l - (1 - l) * l * (l / (1 - l)) - hc l 1 := by
    refine (h.congr_fun fun i => ?_).tsum_eq
    push_cast; ring_nf
  have c1 : hc l 1 = (1 - l) * (1 + l / 2) * l := by
    rw [hc_eq, pf_succ, pf_zero]; push_cast; ring
  have : (1 - l) ≠ 0 := by linarith
  rw [h2, c1, As_eq l0 l1]; field_simp; ring
lemma S2_bounds {l : ℝ} (l0 : 0 < l) (l1 : l < 1) :
    1 + l - l ^ 2 - (1 + l) * (1 - l) ^ 2 / (1 - l / 2) - (1 - l) * (1 + l / 2) * l ≤ S2 l ∧
    S2 l ≤ 1 + l - l ^ 2 - (1 + l) * (1 - l) ^ 2 / (1 - l / 3) - (1 - l) * (1 + l / 2) * l := by
  rw [S2_eq l0 l1]
  have p : 0 ≤ (1 + l) * (1 - l) ^ 2 := mul_nonneg (by linarith) (sq_nonneg _)
  have h1 := mul_le_mul_of_nonneg_left (Sl_le l0.le l1) p
  have h2 := mul_le_mul_of_nonneg_left (le_Sl l0.le l1) p
  rw [mul_one_div] at h1 h2
  constructor <;> linarith

/-- the short sum from `i = 2` with nonnegative `x = h/2` -/
lemma T2_pos {j x γ g : ℝ} (j0 : 0 < j) (j1 : j < 1) (x0 : 0 ≤ x) (g0 : 0 ≤ g) (hg : γ ≤ g) (hl : -1 ≤ γ) :
    S2 j * x / (1 + g / 2) ≤ ∑' i : ℕ, hc j (i + 2) * x / (i + 2 + γ) := by
  have s := ((S2_summable j0 j1).hasSum.mul_right (x / (1 + g / 2)))
  rw [mul_div_assoc]
  have bd : ∀ i : ℕ, 0 ≤ hc j (i+2) * x / (i + 2 + γ) := fun i => by
    have := hc_nonneg j0 j1.le (i+2)
    have : (0:ℝ) < i + 2 + γ := by linarith [i.cast_nonneg (α := ℝ)]
    positivity
  have s' : Summable fun i : ℕ => hc j (i + 2) * x / (i + 2 + γ) := by
    refine Summable.of_nonneg_of_le bd (fun i => ?_) ((S2_summable j0 j1).mul_left (2 * x))
    have h0 := hc_nonneg j0 j1.le (i+2)
    have i0 := i.cast_nonneg (α := ℝ)
    rw [mul_div_assoc', div_le_div_iff₀ (by linarith) (by linarith)]
    nlinarith [mul_nonneg (mul_nonneg h0 x0) (show (0:ℝ) ≤ i + 2 + 2 * γ by linarith)]
  refine hasSum_le (fun i => ?_) s s'.hasSum
  have h0 := hc_nonneg j0 j1.le (i+2)
  have i0 := i.cast_nonneg (α := ℝ)
  rw [div_mul_div_comm, div_le_div_iff₀ (mul_pos (by linarith) (by linarith)) (by linarith)]
  refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg h0 x0)
  nlinarith [mul_nonneg i0 g0]
/-- the same with `x ≤ 0`, the term `i = 2` kept apart -/
lemma T2_neg {j x γ g : ℝ} (j0 : 0 < j) (j1 : j < 1) (x0 : x ≤ 0) (g0 : 0 ≤ g) (g1 : g < 1) (hg : -g ≤ γ) :
    (hc j 2 / 2 / (1 - g / 2) + (S2 j - hc j 2 / 2) / (1 - g / 3)) * x ≤ ∑' i : ℕ, hc j (i + 2) * x / (i + 2 + γ) := by
  have h2 : 0 < 1 - g / 2 := by linarith
  have h3 : 0 < 1 - g / 3 := by linarith
  have s := S2_summable j0 j1
  have s1 := (summable_nat_add_iff 1).2 s
  have e1 : ∑' i : ℕ, hc j (i + 1 + 2) / (((i+1 : ℕ):ℝ) + 2) = S2 j - hc j 2 / 2 := by
    have := s.tsum_eq_zero_add
    simp only [Nat.cast_zero, zero_add] at this
    unfold S2; rw [this]; ring
  have den : ∀ i : ℕ, 0 < (i:ℝ) + 2 + γ := fun i => by linarith [i.cast_nonneg (α := ℝ)]
  have t : Summable fun i : ℕ => hc j (i + 2) / (i + 2 + γ) := by
    refine Summable.of_nonneg_of_le (fun i => ?_) (fun i => ?_) (s.mul_left 2)
    · have := hc_nonneg j0 j1.le (i+2); have := den i; positivity
    have h0 := hc_nonneg j0 j1.le (i+2)
    have i0 := i.cast_nonneg (α := ℝ)
    rw [mul_div_assoc', div_le_div_iff₀ (den i) (by linarith)]
    nlinarith [mul_nonneg h0 (show (0:ℝ) ≤ i + 2 + 2 * γ by linarith)]
  have le : ∑' i : ℕ, hc j (i + 2) / (i + 2 + γ) ≤ hc j 2 / 2 / (1 - g / 2) + (S2 j - hc j 2 / 2) / (1 - g / 3) := by
    rw [t.tsum_eq_zero_add]
    refine add_le_add ?_ ?_
    · have h0 := hc_nonneg j0 j1.le 2
      simp only [Nat.cast_zero, zero_add]
      rw [div_div]
      exact div_le_div_of_nonneg_left h0 (by positivity) (by linarith)
    · rw [← e1, ← tsum_div_const]
      refine Summable.tsum_le_tsum (fun i => ?_) ((summable_nat_add_iff 1).2 t) (s1.div_const _)
      have h0 := hc_nonneg j0 j1.le (i+1+2)
      have i0 := i.cast_nonneg (α := ℝ)
      rw [div_div]
      refine div_le_div_of_nonneg_left h0 (mul_pos (by positivity) h3) ?_
      push_cast; nlinarith [mul_nonneg i0 g0]
  have e : ∑' i : ℕ, hc j (i + 2) * x / (i + 2 + γ) = (∑' i : ℕ, hc j (i + 2) / (i + 2 + γ)) * x := by
    rw [← tsum_mul_right]; exact tsum_congr fun i => by ring
  rw [e]; exact mul_le_mul_of_nonpos_right le x0
end
end Smol1
