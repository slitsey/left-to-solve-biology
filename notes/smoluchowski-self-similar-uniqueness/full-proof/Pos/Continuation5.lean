import Pos.Continuation3
import Pos.Continuation4
import Pos.LeftLimit1
/-! Bounded solutions of the linear limit equations vanish (CONTINUATION-SHORT 4). -/
open MeasureTheory Set Filter Topology Real Complex
namespace Smol1
noncomputable section

def cmeas (q : ℝ × ℝ) : Measure (ℝ × ℝ) := (volume.restrict LS).withDensity (fun p => ENNReal.ofReal (Lwt q p))

lemma cn_meas_Lwt (q : ℝ × ℝ) : Measurable (fun p => ENNReal.ofReal (Lwt q p)) := by
  unfold Lwt; fun_prop

lemma cn_int_cmeas {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (q : ℝ × ℝ) (f : ℝ × ℝ → E) :
    ∫ p, f p ∂cmeas q = ∫ p in LS, Lwt q p • f p := by
  unfold cmeas
  rw [integral_withDensity_eq_integral_toReal_smul (cn_meas_Lwt q) (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  refine setIntegral_congr_fun LS_meas fun p hp => ?_
  simp only [ENNReal.toReal_ofReal (Lwt_nn hp)]

lemma cn_intble {q : ℝ × ℝ} (b0 : 0 < q.2) (hab : q.2 < q.1) (h : q.1 + q.2 < 1) {e1 e2 : ℝ}
    (h1 : |e1| ≤ min q.2 (1 - q.1) / 2) (h2 : |e2| ≤ min q.2 (1 - q.1) / 2) :
    Integrable (fun p : ℝ × ℝ => p.1 ^ e1 * p.2 ^ e2) (cmeas q) := by
  have m1 := min_le_left q.2 (1 - q.1)
  have m2 := min_le_right q.2 (1 - q.1)
  obtain ⟨l1, u1⟩ := abs_le.1 h1
  obtain ⟨l2, u2⟩ := abs_le.1 h2
  unfold cmeas
  rw [integrable_withDensity_iff (cn_meas_Lwt q) (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  have I : IntegrableOn (fun p => Lm (q.1 - e1) (q.2 - e2) p + Lm (q.2 - e1) (q.1 - e2) p) LS :=
    (Lm_int (by linarith) (by linarith) (by linarith) (by linarith)).add
      (Lm_int (by linarith) (by linarith) (by linarith) (by linarith))
  refine I.congr ((ae_restrict_mem LS_meas).mono fun p hp => ?_)
  have p1 : 0 < p.1 := hp.1
  have p2 : 0 < p.2 := lt_trans (by have := hp.2.1; linarith) hp.2.2
  simp only [Lm]
  rw [ENNReal.toReal_ofReal (Lwt_nn hp)]
  simp only [Lwt]
  rw [show -(q.1 - e1) = e1 + -q.1 by ring, show -(q.2 - e1) = e1 + -q.2 by ring,
    show -1 - (q.2 - e2) = e2 + (-1 - q.2) by ring, show -1 - (q.1 - e2) = e2 + (-1 - q.1) by ring,
    rpow_add p1, rpow_add p1, rpow_add p2, rpow_add p2]
  ring

lemma cn_finite {q : ℝ × ℝ} (b0 : 0 < q.2) (hab : q.2 < q.1) (h : q.1 + q.2 < 1) : IsFiniteMeasure (cmeas q) := by
  have e : |(0:ℝ)| ≤ min q.2 (1 - q.1) / 2 := by
    rw [abs_zero]; have : 0 < min q.2 (1 - q.1) := lt_min b0 (by linarith)
    linarith
  have := cn_intble b0 hab h e e
  simp only [rpow_zero, mul_one] at this
  exact (integrable_const_iff_isFiniteMeasure one_ne_zero).1 this

lemma cn_ae_cmeas (q : ℝ × ℝ) : ∀ᵐ p ∂cmeas q, p ∈ LS :=
  (withDensity_absolutelyContinuous _ _).ae_le (ae_restrict_mem LS_meas)

lemma cn_logpow {x e : ℝ} (x0 : 0 < x) (e0 : 0 < e) (k : ℕ) :
    |Real.log x| ^ k ≤ k.factorial / e ^ k * (x ^ e + x ^ (-e)) := by
  have h := pow_div_factorial_le_exp (e * |Real.log x|) (by positivity) k
  have m : Real.exp (e * |Real.log x|) ≤ x ^ e + x ^ (-e) := by
    rw [rpow_def_of_pos x0, rpow_def_of_pos x0]
    rcases le_total 0 (Real.log x) with c | c
    · rw [abs_of_nonneg c, mul_comm]; linarith [Real.exp_pos (Real.log x * -e)]
    · rw [abs_of_nonpos c, show e * -Real.log x = Real.log x * -e by ring]; linarith [Real.exp_pos (Real.log x * e)]
  have := h.trans m
  rw [div_le_iff₀ (by positivity), mul_pow] at this
  rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
  linarith

/-- the Beta form of the moments of the kernel -/
lemma cn_LS {q : ℝ × ℝ} (b0 : 0 < q.2) (hab : q.2 < q.1) (h : q.1 + q.2 < 1) (z w : ℂ) (z0 : z.re = 0) (w0 : w.re = 0) :
    ∫ p, (p.1:ℂ) ^ z * (p.2:ℂ) ^ w ∂cmeas q = cBhat q.1 q.2 z w := by
  have piece : ∀ i j : ℝ, 0 ≤ i → i < 1 → 0 < j → j < 1 →
      IntegrableOn (fun p : ℝ × ℝ => (p.1:ℂ) ^ (z - i) * (p.2:ℂ) ^ (w - 1 - j)) LS ∧
      ∫ p in LS, (p.1:ℂ) ^ (z - i) * (p.2:ℂ) ^ (w - 1 - j) = cBh i j z w := by
    intro i j i0 i1 j0 j1
    set F : ℝ × ℝ → ℂ := fun p => (p.1:ℂ) ^ (z - i) * (p.2:ℂ) ^ (w - 1 - j) with hF
    have mF : Measurable F := by simp only [hF]; fun_prop
    have pos : ∀ p ∈ LS, 0 < p.1 ∧ 0 < p.2 := fun p hp =>
      ⟨hp.1, lt_trans (by have := hp.2.1; linarith) hp.2.2⟩
    have int : IntegrableOn F LS := by
      refine (Lm_int i0 i1 j0 j1).mono' mF.aestronglyMeasurable ((ae_restrict_mem LS_meas).mono fun p hp => ?_)
      obtain ⟨p1, p2⟩ := pos p hp
      simp only [hF, Lm]
      rw [norm_mul, norm_cpow_eq_rpow_re_of_pos p1, norm_cpow_eq_rpow_re_of_pos p2]
      simp [z0, w0]
    refine ⟨int, ?_⟩
    rw [← integral_indicator LS_meas]
    have ii : Integrable (LS.indicator F) := (integrable_indicator_iff LS_meas).2 int
    rw [Measure.volume_eq_prod] at ii ⊢
    rw [integral_prod _ ii]
    have inner : (fun x => ∫ y, LS.indicator F (x, y)) = (Ioo (0:ℝ) 1).indicator
        (fun x => (x:ℂ) ^ (z - i) * ((1 - x : ℝ):ℂ) ^ (w - j) / (j - w)) := by
      funext x
      by_cases hx : x ∈ Ioo (0:ℝ) 1
      · have e : (fun y => LS.indicator F (x, y)) = (Ioi (1 - x)).indicator (fun y => F (x, y)) := by
          funext y
          have : (x, y) ∈ LS ↔ y ∈ Ioi (1 - x) := ⟨fun c => c.2.2, fun c => ⟨hx.1, hx.2, c⟩⟩
          by_cases hy : y ∈ Ioi (1 - x)
          · rw [indicator_of_mem (this.2 hy), indicator_of_mem hy]
          · rw [indicator_of_notMem (mt this.1 hy), indicator_of_notMem hy]
        have v0 : 0 < 1 - x := by linarith [hx.2]
        rw [indicator_of_mem hx, e, integral_indicator measurableSet_Ioi]
        simp only [hF]
        rw [integral_const_mul, integral_Ioi_cpow_of_lt (by simp [w0]; linarith) v0,
          show w - 1 - j + 1 = w - j by ring, mul_div_assoc]
        congr 1
        rw [neg_div, ← div_neg, neg_sub]
      · rw [indicator_of_notMem hx]
        have : (fun y => LS.indicator F (x, y)) = fun _ => 0 := by
          funext y; exact indicator_of_notMem (fun c => hx ⟨c.1, c.2.1⟩) _
        rw [this, integral_zero]
    rw [inner, integral_indicator measurableSet_Ioo, integral_div]
    unfold cBh betaIntegral
    rw [intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo]
    congr 1
    refine setIntegral_congr_fun measurableSet_Ioo fun x _ => ?_
    simp only [add_sub_cancel_right, ofReal_sub, ofReal_one]
  have a1 : q.1 < 1 := by linarith
  obtain ⟨i1, v1⟩ := piece q.1 q.2 (by linarith) a1 b0 (by linarith)
  obtain ⟨i2, v2⟩ := piece q.2 q.1 b0.le (by linarith) (by linarith) a1
  rw [cn_int_cmeas, cBhat, ← v1, ← v2, ← integral_add i1 i2]
  refine setIntegral_congr_fun LS_meas fun p hp => ?_
  have p1 : (p.1:ℂ) ≠ 0 := ofReal_ne_zero.2 hp.1.ne'
  have p2 : 0 < p.2 := lt_trans (by have := hp.2.1; linarith) hp.2.2
  have p2' : (p.2:ℂ) ≠ 0 := ofReal_ne_zero.2 p2.ne'
  have r : ∀ (x : ℝ), 0 < x → ∀ (u : ℂ) (e : ℝ), ((x ^ e : ℝ) : ℂ) * (x:ℂ) ^ u = (x:ℂ) ^ (u + e) := fun x x0 u e => by
    rw [ofReal_cpow x0.le, mul_comm, ← cpow_add _ _ (ofReal_ne_zero.2 x0.ne')]
  simp only [Lwt, Complex.real_smul, ofReal_add, add_mul]
  congr 1
  · rw [ofReal_mul, mul_mul_mul_comm, r p.1 hp.1, r p.2 p2]
    congr 2 <;> push_cast <;> ring
  · rw [ofReal_mul, mul_mul_mul_comm, r p.1 hp.1, r p.2 p2]
    congr 2 <;> push_cast <;> ring

/-- the total weight -/
def cc0 (q : ℝ × ℝ) : ℝ := (cmeas q).real univ

lemma cn_c0 {q : ℝ × ℝ} (b0 : 0 < q.2) (hab : q.2 < q.1) (h : q.1 + q.2 < 1) :
    cBhat q.1 q.2 0 0 = cc0 q ∧ 0 < cc0 q := by
  have e := cn_LS b0 hab h 0 0 rfl rfl
  simp only [cpow_zero, mul_one, integral_const, Complex.real_smul] at e
  refine ⟨e.symm, ?_⟩
  refine lt_of_le_of_ne measureReal_nonneg fun z => ?_
  have z' : (cmeas q).real univ = 0 := z.symm
  rw [z', ofReal_zero] at e
  have a1 : q.1 < 1 := by linarith
  have l0 : 0 < q.1 + q.2 := by linarith
  have g1 := cn_gne (s := 1 - q.1) (by linarith) 0 rfl
  have g2 := cn_gne (s := 1 - q.2) (by linarith) 0 rfl
  have g3 := cn_gne (s := 2 - (q.1 + q.2)) (by linarith) 0 rfl
  push_cast at g1 g2 g3
  simp only [add_zero] at g1 g2 g3
  have B := cn_B00 (by linarith : 0 < q.1) b0 a1 (by linarith)
  rw [← e] at B
  have n1 : (q.1:ℂ) + q.2 ≠ 0 := by exact_mod_cast l0.ne'
  have n2 : (q.1:ℂ) ≠ 0 := by exact_mod_cast (by linarith : 0 < q.1).ne'
  have n3 : (q.2:ℂ) ≠ 0 := by exact_mod_cast b0.ne'
  exact mul_ne_zero (div_ne_zero (mul_ne_zero g1 g2) g3) (div_ne_zero n1 (mul_ne_zero n2 n3)) B.symm

theorem cn_rigid {q : ℝ × ℝ} (b0 : 0 < q.2) (hab : q.2 < q.1) (hs : q.1 + q.2 < 1) {t : ℝ} (t0 : 0 ≤ t) (t1 : t ≤ 1)
    {H : ℝ → ℝ} (cH : Continuous H) {M : ℝ} (bH : ∀ v, |H v| ≤ M)
    (eq : ∀ v, H v = t * ((cc0 q)⁻¹ * ∫ p, (H (v + Real.log p.1) + H (v + Real.log p.2)) ∂cmeas q)
      + (1 - t) * (2 * (1 - (q.1 + q.2)) * ∫ r in Ioi (0:ℝ), Real.exp (-((1 - (q.1 + q.2)) * r)) * H (v - r))) :
    ∀ v, H v = 0 := by
  have := cn_finite b0 hab hs
  obtain ⟨B00, c00⟩ := cn_c0 b0 hab hs
  set h := 1 - (q.1 + q.2) with hh
  have h0 : 0 < h := by linarith
  set E : Measure ℝ := (volume.restrict (Ioi 0)).withDensity (fun r => ENNReal.ofReal (Real.exp (-(h * r)))) with hE
  have mE : Measurable (fun r : ℝ => ENNReal.ofReal (Real.exp (-(h * r)))) := by fun_prop
  have intE : ∀ {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] (f : ℝ → F),
      ∫ r, f r ∂E = ∫ r in Ioi (0:ℝ), Real.exp (-(h * r)) • f r := by
    intro F _ _ f
    rw [hE, integral_withDensity_eq_integral_toReal_smul mE (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
    simp only [ENNReal.toReal_ofReal (Real.exp_pos _).le]
  have iE : ∀ k : ℕ, Integrable (fun r : ℝ => r ^ k) E := by
    intro k
    rw [hE, integrable_withDensity_iff mE (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
    simp only [ENNReal.toReal_ofReal (Real.exp_pos _).le]
    have := integrableOn_rpow_mul_exp_neg_mul_rpow (s := k) (p := 1) (b := h)
      (by have : (0:ℝ) ≤ k := Nat.cast_nonneg _; linarith) one_pos h0
    refine this.congr_fun (fun r _ => ?_) measurableSet_Ioi
    simp only [rpow_natCast, rpow_one, neg_mul]
  have fE : IsFiniteMeasure E := by
    have := iE 0
    simp only [pow_zero] at this
    exact (integrable_const_iff_isFiniteMeasure one_ne_zero).1 this
  set l1 : ℝ × ℝ → ℝ := fun p => Real.log p.1 with hl1
  set l2 : ℝ × ℝ → ℝ := fun p => Real.log p.2 with hl2
  have m1 : Measurable l1 := Real.measurable_log.comp measurable_fst
  have m2 : Measurable l2 := Real.measurable_log.comp measurable_snd
  have mn : Measurable (fun r : ℝ => -r) := measurable_neg
  set k1 := ENNReal.ofReal (t / cc0 q) with hk1
  set k2 := ENNReal.ofReal ((1 - t) * (2 * h)) with hk2
  set ν : Measure ℝ := k1 • ((cmeas q).map l1 + (cmeas q).map l2) + k2 • E.map (fun r => -r) with hν
  have fν : IsFiniteMeasure ν := by
    have a : IsFiniteMeasure (k1 • ((cmeas q).map l1 + (cmeas q).map l2)) := Measure.smul_finite _ ENNReal.ofReal_ne_top
    have b : IsFiniteMeasure (k2 • E.map (fun r => -r)) := Measure.smul_finite _ ENNReal.ofReal_ne_top
    rw [hν]; infer_instance
  have r1 : (t / cc0 q) = k1.toReal := (ENNReal.toReal_ofReal (div_nonneg t0 c00.le)).symm
  have r2 : (1 - t) * (2 * h) = k2.toReal := (ENNReal.toReal_ofReal (mul_nonneg (by linarith) (by linarith))).symm
  have split : ∀ {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] (f : ℝ → F), AEStronglyMeasurable f volume →
      StronglyMeasurable f → Integrable (fun p => f (l1 p)) (cmeas q) → Integrable (fun p => f (l2 p)) (cmeas q) →
      Integrable (fun r => f (-r)) E → Integrable f ν ∧
      ∫ y, f y ∂ν = (t / cc0 q) • ((∫ p, f (l1 p) ∂cmeas q) + ∫ p, f (l2 p) ∂cmeas q)
        + ((1 - t) * (2 * h)) • ∫ r, f (-r) ∂E := by
    intro F _ _ f _ sf i1 i2 i3
    have j1 : Integrable f ((cmeas q).map l1) := (integrable_map_measure sf.aestronglyMeasurable m1.aemeasurable).2 i1
    have j2 : Integrable f ((cmeas q).map l2) := (integrable_map_measure sf.aestronglyMeasurable m2.aemeasurable).2 i2
    have j3 : Integrable f (E.map (fun r => -r)) := (integrable_map_measure sf.aestronglyMeasurable mn.aemeasurable).2 i3
    have J1 := (j1.add_measure j2).smul_measure (c := k1) ENNReal.ofReal_ne_top
    have J2 := j3.smul_measure (c := k2) ENNReal.ofReal_ne_top
    refine ⟨J1.add_measure J2, ?_⟩
    rw [hν, integral_add_measure J1 J2, integral_smul_measure, integral_smul_measure, integral_add_measure j1 j2,
      integral_map m1.aemeasurable sf.aestronglyMeasurable, integral_map m2.aemeasurable sf.aestronglyMeasurable,
      integral_map mn.aemeasurable sf.aestronglyMeasurable, ← r1, ← r2]
  have mom : ∀ k : ℕ, MemLp id k ν := by
    intro k
    rcases eq_or_ne k 0 with rfl | k0
    · simp only [Nat.cast_zero, memLp_zero_iff_aestronglyMeasurable]
      exact aestronglyMeasurable_id
    rw [← integrable_norm_rpow_iff aestronglyMeasurable_id (by exact_mod_cast k0) (ENNReal.natCast_ne_top k)]
    simp only [id, ENNReal.toReal_natCast, rpow_natCast, Real.norm_eq_abs]
    set e := min q.2 (1 - q.1) / 2 with he
    have e0 : 0 < e := by have : 0 < min q.2 (1 - q.1) := lt_min b0 (by linarith); positivity
    have z : |(0:ℝ)| ≤ e := by rw [abs_zero]; exact e0.le
    have p : |e| ≤ e := (abs_of_pos e0).le
    have n : |-e| ≤ e := by rw [abs_neg]; exact p
    have I1 : Integrable (fun x => |l1 x| ^ k) (cmeas q) := by
      refine (((cn_intble b0 hab hs p z).add (cn_intble b0 hab hs n z)).const_mul (k.factorial / e ^ k)).mono'
        (by fun_prop) ((cn_ae_cmeas q).mono fun x hx => ?_)
      rw [Real.norm_of_nonneg (by positivity)]
      simpa only [Pi.add_apply, rpow_zero, mul_one] using cn_logpow (x := x.1) hx.1 e0 k
    have I2 : Integrable (fun x => |l2 x| ^ k) (cmeas q) := by
      refine (((cn_intble b0 hab hs z p).add (cn_intble b0 hab hs z n)).const_mul (k.factorial / e ^ k)).mono'
        (by fun_prop) ((cn_ae_cmeas q).mono fun x hx => ?_)
      have x2 : 0 < x.2 := lt_trans (by have := hx.2.1; linarith) hx.2.2
      rw [Real.norm_of_nonneg (by positivity)]
      simpa only [Pi.add_apply, rpow_zero, one_mul] using cn_logpow x2 e0 k
    have I3 : Integrable (fun r : ℝ => |-r| ^ k) E := by
      refine (iE k).norm.congr (Eventually.of_forall fun r => ?_)
      simp only [norm_pow, Real.norm_eq_abs, abs_neg]
    have c : Continuous (fun y : ℝ => |y| ^ k) := by fun_prop
    exact (split _ c.aestronglyMeasurable c.stronglyMeasurable I1 I2 I3).1
  have bdd : ∀ {α : Type} [MeasurableSpace α] (μ : Measure α) [IsFiniteMeasure μ] (g : α → ℝ), Measurable g →
      Integrable (fun x => H (g x)) μ := fun μ _ g mg =>
    (integrable_const M).mono' (cH.measurable.comp mg).aestronglyMeasurable (Eventually.of_forall fun x => bH _)
  refine cn_wiener (ν := ν) mom (fun ξ => ?_) cH bH (fun v => ?_)
  · have ex : ∀ y : ℝ, ‖Complex.exp ((ξ * y : ℝ) * I)‖ = 1 := fun y => norm_exp_ofReal_mul_I _
    have c : Continuous (fun y : ℝ => Complex.exp ((ξ * y : ℝ) * I)) := by fun_prop
    have ib : ∀ {α : Type} [MeasurableSpace α] (μ : Measure α) [IsFiniteMeasure μ] (g : α → ℝ), Measurable g →
        Integrable (fun x => Complex.exp ((ξ * g x : ℝ) * I)) μ := fun μ _ g mg =>
      (integrable_const (1:ℝ)).mono' (c.measurable.comp mg).aestronglyMeasurable (Eventually.of_forall fun x => (ex _).le)
    have cf : charFun ν ξ = ∫ y, Complex.exp ((ξ * y : ℝ) * I) ∂ν := by
      rw [charFun_apply_real]; push_cast; rfl
    rw [cf, (split _ c.aestronglyMeasurable c.stronglyMeasurable (ib _ _ m1) (ib _ _ m2) (ib _ _ mn)).2]
    set z : ℂ := ξ * I with hz
    have z0 : z.re = 0 := by simp [hz]
    have pw : ∀ x : ℝ, 0 < x → Complex.exp ((ξ * Real.log x : ℝ) * I) = (x:ℂ) ^ z := fun x x0 => by
      rw [cpow_def_of_ne_zero (ofReal_ne_zero.2 x0.ne'), ← ofReal_log x0.le, hz]
      congr 1; push_cast; ring
    have A : ∫ p, Complex.exp ((ξ * l1 p : ℝ) * I) ∂cmeas q = cBhat q.1 q.2 z 0 := by
      rw [← cn_LS b0 hab hs z 0 z0 rfl]
      refine integral_congr_ae ((cn_ae_cmeas q).mono fun p hp => ?_)
      simp only [hl1, cpow_zero, mul_one]
      exact pw _ hp.1
    have B : ∫ p, Complex.exp ((ξ * l2 p : ℝ) * I) ∂cmeas q = cBhat q.1 q.2 0 z := by
      rw [← cn_LS b0 hab hs 0 z rfl z0]
      refine integral_congr_ae ((cn_ae_cmeas q).mono fun p hp => ?_)
      simp only [hl2, cpow_zero, one_mul]
      exact pw _ (lt_trans (by have := hp.2.1; linarith) hp.2.2)
    have C : ∫ r, Complex.exp ((ξ * -r : ℝ) * I) ∂E = 1 / ((h:ℂ) + z) := by
      rw [intE]
      have e : ∀ r : ℝ, Real.exp (-(h * r)) • Complex.exp ((ξ * -r : ℝ) * I) = Complex.exp (-((h:ℂ) + z) * r) := fun r => by
        rw [Complex.real_smul, ofReal_exp, ← Complex.exp_add, hz]; congr 1; push_cast; ring
      simp only [e]
      rw [integral_exp_mul_complex_Ioi (by simp [z0]; linarith), ofReal_zero, mul_zero, Complex.exp_zero, neg_div_neg_eq]
    rw [A, B, C]
    have sym := cn_symbol (a := q.1) (b := q.2) (by linarith) b0 hs t0 t1 ξ
    rw [← hz] at sym
    intro e
    apply sym
    refine Eq.trans ?_ e
    unfold cmu
    rw [B00, Complex.real_smul, Complex.real_smul]
    have c0n : (cc0 q : ℂ) ≠ 0 := ofReal_ne_zero.2 c00.ne'
    have eh : (1:ℂ) - (q.1 + q.2) = (h:ℂ) := by simp [hh]
    rw [eh]
    push_cast
    ring
  · have i1 := bdd (cmeas q) (fun p => v + l1 p) (m1.const_add v)
    have i2 := bdd (cmeas q) (fun p => v + l2 p) (m2.const_add v)
    have i3 := bdd E (fun r => v + -r) (mn.const_add v)
    have c : Continuous (fun y => H (v + y)) := cH.comp (by fun_prop)
    rw [(split _ c.aestronglyMeasurable c.stronglyMeasurable i1 i2 i3).2, intE]
    conv_lhs => rw [eq v]
    simp only [← sub_eq_add_neg, smul_eq_mul, hl1, hl2] at i1 i2 ⊢
    rw [integral_add i1 i2]
    ring

end
end Smol1
