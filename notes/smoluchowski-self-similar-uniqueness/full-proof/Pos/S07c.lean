import Pos.S07b
import Pos.Pass11
import Pos.Pass14

/-! UPPER-EDGE-93-ENTRY, section 1 (PAPER.md 7265-7305): the past comparison and the upper comparison. -/
namespace Smol1
open Real Set MeasureTheory Filter Topology

noncomputable section

/-- `Γ(2-b) v^b j(v) <= j(v) + b ∫ e^{bτ} j(v e^{-τ})` -/
lemma s07_kernel {b v : ℝ} (b0 : 0 < b) (b1 : b < 1) (v0 : 0 < v) :
    IntegrableOn (fun τ => exp (b * τ) * ed (v * exp (-τ))) (Ioi 0) ∧
    Gamma (2 - b) * v ^ b * ed v ≤ ed v + b * ∫ τ in Ioi (0:ℝ), exp (b * τ) * ed (v * exp (-τ)) := by
  have ed0 : ∀ y, 0 ≤ y → 0 ≤ ed y := by
    intro y y0
    have h := add_one_le_exp y
    have e : (1 + y) * exp (-y) ≤ 1 := by
      have := mul_le_mul_of_nonneg_right (show 1 + y ≤ exp y by linarith) (exp_pos (-y)).le
      rwa [← exp_add, add_neg_cancel, exp_zero] at this
    rw [ed]; linarith
  have ded : ∀ y, HasDerivAt ed (y * exp (-y)) y := by
    intro y
    have := (((hasDerivAt_id y).const_add 1).mul (hasDerivAt_neg y).exp).const_sub 1
    refine this.congr_deriv ?_
    simp only [id]; ring
  set g : ℝ → ℝ := fun z => z ^ (1 - b) * exp (-z) with hg
  have gc : Continuous g := by
    simp only [hg]
    exact (continuous_id.rpow_const fun _ => Or.inr (by linarith)).mul (by fun_prop)
  set J : ℝ → ℝ := fun y => ∫ z in (0:ℝ)..y, g z with hJ
  have dJ : ∀ y, HasDerivAt J (g y) y := fun y =>
    intervalIntegral.integral_hasDerivAt_right (gc.intervalIntegrable _ _) (gc.stronglyMeasurableAtFilter _ _)
      gc.continuousAt
  set F : ℝ → ℝ := fun τ => exp (b * τ) * ed (v * exp (-τ)) - v ^ b * J (v * exp (-τ)) with hF
  have dy : ∀ τ : ℝ, HasDerivAt (fun τ => v * exp (-τ)) (-(v * exp (-τ))) τ := by
    intro τ
    have := ((hasDerivAt_neg τ).exp).const_mul v
    refine this.congr_deriv ?_
    ring
  have dF : ∀ τ : ℝ, HasDerivAt F (b * (exp (b * τ) * ed (v * exp (-τ)))) τ := by
    intro τ
    have y0 : 0 < v * exp (-τ) := mul_pos v0 (exp_pos _)
    have h1 : HasDerivAt (fun τ => exp (b * τ)) (exp (b * τ) * b) τ := by
      simpa using ((hasDerivAt_id τ).const_mul b).exp
    have h2 := (ded (v * exp (-τ))).comp τ (dy τ)
    have h3 := (dJ (v * exp (-τ))).comp τ (dy τ)
    have := (h1.mul h2).sub (h3.const_mul (v ^ b))
    have key : v ^ b * g (v * exp (-τ)) * (v * exp (-τ))
        = exp (b * τ) * (v * exp (-τ) * exp (-(v * exp (-τ)))) * (v * exp (-τ)) := by
      have e : v ^ b * (v * exp (-τ)) ^ (1 - b) = exp (b * τ) * (v * exp (-τ)) := by
        rw [mul_rpow v0.le (exp_pos _).le, ← mul_assoc, ← rpow_add v0, ← exp_mul,
          show b + (1 - b) = 1 by ring, rpow_one]
        have : exp (-τ * (1 - b)) = exp (b * τ) * exp (-τ) := by
          rw [← exp_add]; congr 1; ring
        rw [this]; ring
      simp only [hg]
      linear_combination (exp (-(v * exp (-τ))) * (v * exp (-τ))) * e
    refine this.congr_deriv ?_
    simp only [Function.comp_apply]
    linear_combination key
  have Jc : Continuous J := continuous_iff_continuousAt.2 fun y => (dJ y).continuousAt
  have J0 : J 0 = 0 := intervalIntegral.integral_same
  have yl : Tendsto (fun τ => v * exp (-τ)) atTop (𝓝 0) := by
    simpa using tendsto_exp_neg_atTop_nhds_zero.const_mul v
  have e2 : Tendsto (fun τ => exp (b * τ) * ed (v * exp (-τ))) atTop (𝓝 0) := by
    have bound : ∀ τ, 0 ≤ τ → exp (b * τ) * ed (v * exp (-τ)) ≤ v ^ 2 * exp (-τ) := by
      intro τ τ0
      have y0 : 0 < v * exp (-τ) := mul_pos v0 (exp_pos _)
      have h : ed (v * exp (-τ)) ≤ (v * exp (-τ)) ^ 2 := by
        have h := add_one_le_exp (-(v * exp (-τ)))
        have := mul_le_mul_of_nonneg_left h (show 0 ≤ 1 + v * exp (-τ) by linarith)
        rw [ed]; nlinarith only [this]
      have a : exp (b * τ) * exp (-τ) ≤ 1 := by
        rw [← exp_add]; exact exp_le_one_iff.2 (by nlinarith only [τ0, b1])
      have := mul_le_mul_of_nonneg_left h (exp_pos (b * τ)).le
      refine this.trans ?_
      have e : exp (b * τ) * (v * exp (-τ)) ^ 2 = (exp (b * τ) * exp (-τ)) * (v ^ 2 * exp (-τ)) := by ring
      rw [e]
      exact mul_le_of_le_one_left (by positivity) a
    refine squeeze_zero' ?_ ?_ (by simpa using tendsto_exp_neg_atTop_nhds_zero.const_mul (v ^ 2))
    · exact .of_forall fun τ => mul_nonneg (exp_pos _).le (ed0 _ (mul_pos v0 (exp_pos _)).le)
    · filter_upwards [eventually_ge_atTop 0] with τ τ0 using bound τ τ0
  have Fl : Tendsto F atTop (𝓝 0) := by
    have := e2.sub (((Jc.tendsto 0).comp yl).const_mul (v ^ b))
    rw [J0, mul_zero, sub_zero] at this
    exact this
  have nn : ∀ τ ∈ Ioi (0:ℝ), 0 ≤ b * (exp (b * τ) * ed (v * exp (-τ))) := fun τ _ =>
    mul_nonneg b0.le (mul_nonneg (exp_pos _).le (ed0 _ (mul_pos v0 (exp_pos _)).le))
  have iF : IntegrableOn (fun τ => b * (exp (b * τ) * ed (v * exp (-τ)))) (Ioi 0) :=
    integrableOn_Ioi_deriv_of_nonneg' (fun τ _ => dF τ) nn Fl
  have eI := integral_Ioi_of_hasDerivAt_of_tendsto' (fun τ _ => dF τ) iF Fl
  have i1 : IntegrableOn (fun τ => exp (b * τ) * ed (v * exp (-τ))) (Ioi 0) := by
    have := iF.const_mul b⁻¹
    refine Integrable.congr this (.of_forall fun τ => ?_)
    simp only; rw [← mul_assoc, inv_mul_cancel₀ b0.ne', one_mul]
  refine ⟨i1, ?_⟩
  rw [integral_const_mul] at eI
  have F0 : F 0 = ed v - v ^ b * J v := by simp [hF]
  rw [eI, F0, zero_sub, neg_sub]
  -- the fraction of the gamma integral through `v` is at least `j(v)`
  have main : Gamma (2 - b) * ed v ≤ J v := by
    have eg : Gamma (2 - b) = ∫ z in Ioi (0:ℝ), g z := by
      rw [Gamma_eq_integral (by linarith)]
      refine setIntegral_congr_fun measurableSet_Ioi fun z _ => ?_
      simp only [hg]; rw [show 2 - b - 1 = 1 - b by ring, mul_comm]
    have ig : IntegrableOn g (Ioi 0) := by
      have := GammaIntegral_convergent (s := 2 - b) (by linarith)
      refine this.congr_fun (fun z _ => ?_) measurableSet_Ioi
      simp only [hg]; rw [show 2 - b - 1 = 1 - b by ring, mul_comm]
    have split : ∫ z in Ioi (0:ℝ), g z = J v + ∫ z in Ioi v, g z := by
      simp only [hJ]
      rw [intervalIntegral.integral_interval_add_Ioi ig (ig.mono_set (Ioi_subset_Ioi v0.le))]
    have dj : ∀ z, HasDerivAt (fun z => -((1 + z) * exp (-z))) (z * exp (-z)) z := by
      intro z
      have := (((hasDerivAt_id z).const_add 1).mul (hasDerivAt_neg z).exp).neg
      refine this.congr_deriv ?_
      simp only [id]; ring
    have tl : Tendsto (fun z : ℝ => -((1 + z) * exp (-z))) atTop (𝓝 0) := by
      have a := tendsto_pow_mul_exp_neg_atTop_nhds_zero 0
      have c := tendsto_pow_mul_exp_neg_atTop_nhds_zero 1
      have := (a.add c).neg
      simp only [pow_zero, pow_one, one_mul, add_zero, neg_zero] at this
      refine this.congr fun z => ?_
      ring
    have zi : IntegrableOn (fun z => z * exp (-z)) (Ioi v) :=
      integrableOn_Ioi_deriv_of_nonneg' (fun z _ => dj z)
        (fun z hz => mul_nonneg (v0.le.trans (le_of_lt hz)) (exp_pos _).le) tl
    have zI : ∫ z in Ioi v, z * exp (-z) = (1 + v) * exp (-v) := by
      rw [integral_Ioi_of_hasDerivAt_of_tendsto' (fun z _ => dj z) zi tl]; ring
    have zJ : ∫ z in (0:ℝ)..v, z * exp (-z) = ed v := by
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun z _ => ded z)
        (Continuous.intervalIntegrable (by fun_prop) _ _)]
      simp [ed]
    have gz : ∀ z, 0 < z → g z = z ^ (-b) * (z * exp (-z)) := by
      intro z z0
      simp only [hg]
      rw [← mul_assoc, show 1 - b = -b + 1 by ring, rpow_add z0, rpow_one]
    have lo : v ^ (-b) * ed v ≤ J v := by
      rw [← zJ, ← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_mono_on_of_le_Ioo v0.le
        (Continuous.intervalIntegrable (by fun_prop) _ _) (gc.intervalIntegrable _ _) fun z hz => ?_
      rw [gz z hz.1]
      exact mul_le_mul_of_nonneg_right (rpow_le_rpow_of_nonpos hz.1 hz.2.le (by linarith))
        (mul_nonneg hz.1.le (exp_pos _).le)
    have up : ∫ z in Ioi v, g z ≤ v ^ (-b) * ((1 + v) * exp (-v)) := by
      rw [← zI, ← integral_const_mul]
      refine setIntegral_mono_on (ig.mono_set (Ioi_subset_Ioi v0.le)) (zi.const_mul _) measurableSet_Ioi
        fun z hz => ?_
      have z0 : 0 < z := v0.trans hz
      rw [gz z z0]
      exact mul_le_mul_of_nonneg_right (rpow_le_rpow_of_nonpos v0 (le_of_lt hz) (by linarith))
        (mul_nonneg z0.le (exp_pos _).le)
    have E : (1 + v) * exp (-v) = 1 - ed v := by rw [ed]; ring
    rw [E] at up
    have e0 := ed0 v v0.le
    have e1 : 0 ≤ 1 - ed v := by rw [← E]; exact mul_nonneg (by linarith) (exp_pos _).le
    have a := mul_le_mul_of_nonneg_right lo e1
    have c := mul_le_mul_of_nonneg_left up e0
    rw [eg, split]
    linarith
  have := mul_le_mul_of_nonneg_left main (rpow_pos_of_pos v0 b).le
  linarith

/-- the past comparison: `w <= c` on the past gives `Γ(2-b) w <= P (1 + b/(1-c-b))` -/
theorem s07_past {a b c : ℝ} {φ : ℝ → ℝ} (hb : 0 < b) (hab : b < a) (hs : a + b < 1) (p : Pr a b φ) (t : ℝ)
    (cb : c < 1 - b) (past : ∀ x ≤ t, sl b (dens φ) x ≤ c) :
    Gamma (2 - b) * sl b (dens φ) t ≤ Pp a b (dens φ) t * (1 + b / (1 - c - b)) := by
  have P := p.wp
  have := P.sfin
  have a0 : 0 < a := hb.trans hab
  have a1 : a < 1 := by linarith
  have b1 : b < 1 := by linarith
  have ia := ad_mom hb hab hs P (p := 1 + a) (by linarith) (by linarith)
  have ib := ad_mom hb hab hs P (p := 1 + b) (by linarith) (by linarith)
  set ν := dens φ with hν
  set N : ℝ → ℝ := fun x => Tr ν a (exp x) * Tr ν b (exp x) with hN
  have Npos : ∀ x, 0 < N x := fun x =>
    mul_pos (ra_tr_pos P (exp_pos x) ia) (ra_tr_pos P (exp_pos x) ib)
  have Ne : ∀ x, N x = Pp a b ν x * Qp a b ν x * exp ((a + b) * x) := by
    intro x
    simp only [hN, Pp, Qp]
    have e : exp (-(b * x)) * exp (-(a * x)) * exp ((a + b) * x) = 1 := by
      rw [← exp_add, ← exp_add, ← exp_zero]; congr 1; ring
    linear_combination -(Tr ν a (exp x) * Tr ν b (exp x)) * e
  have dN : ∀ x, HasDerivAt (fun y => log (N y) - (1 - c) * y)
      ((1 - sl a ν x) + (1 - sl b ν x) - (1 - c)) x := by
    intro x
    obtain ⟨dP, dQ, _⟩ := PQ_deriv hb hab hs p x
    rw [← hν] at dP dQ
    have A := adm hb hab hs p x
    have P0 := A.P0
    have Q0 := A.Q0
    rw [← hν] at P0 Q0
    have e : (fun y => log (N y) - (1 - c) * y)
        = fun y => log (Pp a b ν y) + log (Qp a b ν y) + (a + b) * y - (1 - c) * y := by
      funext y
      have Ay := adm hb hab hs p y
      have Py := Ay.P0
      have Qy := Ay.Q0
      rw [← hν] at Py Qy
      rw [Ne, log_mul (mul_pos Py Qy).ne' (exp_pos _).ne', log_mul Py.ne' Qy.ne', log_exp]
    rw [e]
    have := (((dP.log P0.ne').add (dQ.log Q0.ne')).add ((hasDerivAt_id x).const_mul (a + b))).sub
      ((hasDerivAt_id x).const_mul (1 - c))
    refine this.congr_deriv ?_
    field_simp
    ring
  have mono : MonotoneOn (fun y => log (N y) - (1 - c) * y) (Iic t) := by
    refine monotoneOn_of_deriv_nonneg (convex_Iic t)
      (fun x _ => (dN x).continuousAt.continuousWithinAt)
      (fun x _ => (dN x).differentiableAt.differentiableWithinAt) fun x hx => ?_
    rw [(dN x).deriv]
    rw [interior_Iic] at hx
    have w := past x (le_of_lt hx)
    have A := adm hb hab hs p x
    have := A.u1
    rw [← hν] at this
    linarith
  have Nτ : ∀ τ, 0 ≤ τ → N (t - τ) ≤ N t * exp (-((1 - c) * τ)) := by
    intro τ τ0
    have h := mono (show t - τ ∈ Iic t from mem_Iic.2 (by linarith)) (show t ∈ Iic t from mem_Iic.2 le_rfl) (by linarith)
    simp only at h
    have h2 : log (N (t - τ)) ≤ log (N t * exp (-((1 - c) * τ))) := by
      rw [log_mul (Npos t).ne' (exp_pos _).ne', log_exp]; linarith
    exact (log_le_log_iff (Npos _) (mul_pos (Npos t) (exp_pos _))).1 h2
  set s := exp t with hsdef
  have s0 : 0 < s := exp_pos t
  have Nint : ∀ r, 0 < r → Integrable (fun x => ed (r * x)) ν ∧ ∫ x, ed (r * x) ∂ν = Tr ν a r * Tr ν b r := by
    intro r r0
    refine ⟨?_, transform_eq P ia ib r0⟩
    exact (Ej_int P.pos r0 (p := 0) (by simpa using P.i1)).1.congr (.of_forall fun x => by simp)
  have es : ∀ τ : ℝ, exp (t - τ) = s * exp (-τ) := by
    intro τ; rw [hsdef, ← exp_add]; ring_nf
  -- the integrals
  have Wint : Integrable (fun x => ed (s * x) * x ^ b) ν ∧
      ∫ x, ed (s * x) * x ^ b ∂ν = Tr ν b s - s * Tm ν (1 + b) s := by
    have i1 : Integrable (fun x => (1 - exp (-(s * x))) * x ^ b) ν :=
      (Tr_int P.pos s0 ib).congr (.of_forall fun x => by simp only [k0])
    have i2 : Integrable (fun x => x ^ (1 + b) * exp (-(s * x))) ν := exp_int P.pos s0.le ib
    have e : (fun x => ed (s * x) * x ^ b) =ᵐ[ν]
        fun x => (1 - exp (-(s * x))) * x ^ b - s * (x ^ (1 + b) * exp (-(s * x))) := by
      filter_upwards [P.pos] with x x0
      rw [ed, rpow_add x0, rpow_one]; ring
    refine ⟨(i1.sub (i2.const_mul s)).congr e.symm, ?_⟩
    rw [integral_congr_ae e, integral_sub i1 (i2.const_mul s), integral_const_mul]
    rfl
  have A := adm hb hab hs p t
  have B0 := ra_tr_pos P s0 ib
  have A0 := ra_tr_pos P s0 ia
  have wW : sl b ν t * Tr ν b s = ∫ x, ed (s * x) * x ^ b ∂ν := by
    rw [Wint.2, ad_sl, ← hsdef]
    have := B0.ne'
    field_simp
  -- Fubini
  set f : ℝ → ℝ → ℝ := fun x τ => exp (b * τ) * ed (s * x * exp (-τ)) with hf
  have ed0 : ∀ y, 0 ≤ y → 0 ≤ ed y := by
    intro y y0
    have e : (1 + y) * exp (-y) ≤ 1 := by
      have := mul_le_mul_of_nonneg_right (show 1 + y ≤ exp y by linarith [add_one_le_exp y]) (exp_pos (-y)).le
      rwa [← exp_add, add_neg_cancel, exp_zero] at this
    rw [ed]; linarith
  have xint : ∀ τ, Integrable (fun x => f x τ) ν ∧ ∫ x, f x τ ∂ν = exp (b * τ) * N (t - τ) := by
    intro τ
    have r0 : 0 < s * exp (-τ) := mul_pos s0 (exp_pos _)
    have h := Nint _ r0
    have e : (fun x => f x τ) = fun x => exp (b * τ) * ed (s * exp (-τ) * x) := by
      funext x; simp only [hf]; ring_nf
    rw [e]
    refine ⟨h.1.const_mul _, ?_⟩
    rw [integral_const_mul, h.2, hN]
    simp only [es]
  have dom : IntegrableOn (fun τ => N t * exp (-((1 - c - b) * τ))) (Ioi (0:ℝ)) := by
    have := (exp_neg_integrableOn_Ioi 0 (show 0 < 1 - c - b by linarith)).const_mul (N t)
    refine Integrable.congr this (.of_forall fun τ => ?_)
    simp only [neg_mul]
  have le : ∀ τ ∈ Ioi (0:ℝ), exp (b * τ) * N (t - τ) ≤ N t * exp (-((1 - c - b) * τ)) := by
    intro τ hτ
    have := mul_le_mul_of_nonneg_left (Nτ τ (le_of_lt hτ)) (exp_pos (b * τ)).le
    refine this.trans_eq ?_
    have e : exp (b * τ) * exp (-((1 - c) * τ)) = exp (-((1 - c - b) * τ)) := by
      rw [← exp_add]; congr 1; ring
    rw [← e]; ring
  have fc : Measurable (Function.uncurry f) := by
    have : Measurable ed := by unfold ed; fun_prop
    simp only [hf]
    exact (by fun_prop : Measurable fun q : ℝ × ℝ => exp (b * q.2)).mul (this.comp (by fun_prop))
  have prodI : Integrable (Function.uncurry f) (ν.prod (volume.restrict (Ioi (0:ℝ)))) := by
    rw [integrable_prod_iff' fc.aestronglyMeasurable]
    refine ⟨.of_forall fun τ => (xint τ).1, ?_⟩
    have eq : (fun τ => ∫ x, ‖Function.uncurry f (x, τ)‖ ∂ν) = fun τ => exp (b * τ) * N (t - τ) := by
      funext τ
      rw [← (xint τ).2]
      refine integral_congr_ae (P.pos.mono fun x x0 => ?_)
      exact norm_of_nonneg (mul_nonneg (exp_pos _).le (ed0 _ (mul_pos (mul_pos s0 x0) (exp_pos _)).le))
    rw [eq]
    have m : AEStronglyMeasurable (fun τ => exp (b * τ) * N (t - τ)) (volume.restrict (Ioi (0:ℝ))) := by
      rw [← eq]
      exact fc.stronglyMeasurable.norm.integral_prod_left'.aestronglyMeasurable
    refine Integrable.mono' dom m ((ae_restrict_iff' measurableSet_Ioi).2 (.of_forall fun τ hτ => ?_))
    rw [norm_of_nonneg (mul_nonneg (exp_pos _).le (Npos _).le)]
    exact le τ hτ
  have swap := integral_integral_swap prodI
  have inner : Integrable (fun x => ∫ τ in Ioi (0:ℝ), f x τ) ν := prodI.integral_prod_left
  -- integrate the pointwise inequality
  have point : ∀ᵐ x ∂ν, Gamma (2 - b) * s ^ b * (ed (s * x) * x ^ b) ≤ ed (s * x) + b * ∫ τ in Ioi (0:ℝ), f x τ := by
    filter_upwards [P.pos] with x x0
    have h := (s07_kernel hb b1 (mul_pos s0 x0)).2
    rw [mul_rpow s0.le x0.le] at h
    refine le_trans (le_of_eq ?_) h
    ring
  have i := integral_mono_ae (Wint.1.const_mul (Gamma (2 - b) * s ^ b)) ((Nint s s0).1.add (inner.const_mul b)) point
  rw [integral_add' (Nint s s0).1 (inner.const_mul b), integral_const_mul, integral_const_mul, swap,
    (Nint s s0).2, ← wW] at i
  have J : ∫ τ in Ioi (0:ℝ), ∫ x, f x τ ∂ν ≤ N t / (1 - c - b) := by
    rw [show (fun τ => ∫ x, f x τ ∂ν) = fun τ => exp (b * τ) * N (t - τ) from funext fun τ => (xint τ).2]
    have il : IntegrableOn (fun τ => exp (b * τ) * N (t - τ)) (Ioi (0:ℝ)) := by
      have := prodI.integral_prod_right
      refine this.congr (.of_forall fun τ => ?_)
      exact (xint τ).2
    refine (setIntegral_mono_on il dom measurableSet_Ioi le).trans_eq ?_
    rw [integral_const_mul]
    have h := integral_exp_mul_Ioi (a := -(1 - c - b)) (by linarith) 0
    simp only [neg_mul, mul_zero, neg_zero, exp_zero] at h
    rw [h, neg_div_neg_eq]; ring
  have Nt : Tr ν a s * Tr ν b s = N t := rfl
  rw [Nt] at i
  have J2 := mul_le_mul_of_nonneg_left J hb.le
  have Pt : Pp a b ν t * N t⁻¹ = Pp a b ν t * N t⁻¹ := rfl
  have Pe : Pp a b ν t = Tr ν a s / s ^ b := by rw [ad_Pp]
  have key : Gamma (2 - b) * sl b ν t * s ^ b * Tr ν b s ≤ Tr ν a s * (1 + b / (1 - c - b)) * Tr ν b s := by
    have e : Tr ν a s * (1 + b / (1 - c - b)) * Tr ν b s = N t + b * (N t / (1 - c - b)) := by
      rw [← Nt]; ring
    rw [e]
    refine le_trans (le_of_eq ?_) (i.trans (by linarith))
    ring
  have k2 := le_of_mul_le_mul_right key B0
  rw [Pe, div_mul_eq_mul_div, le_div_iff₀ (rpow_pos_of_pos s0 b)]
  exact k2

end
end Smol1
