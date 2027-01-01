import Pos.S06a
import Pos.Pass4
import Pos.Pass11
/-! S06, part c: the past bound (Tilted moments and the past). -/
open MeasureTheory Set Filter Topology Real Bio.smoluchowski_self_similar_uniqueness
namespace Smol1
noncomputable section

/-- the fraction of the gamma integral of the smaller exponent dominates `ed` -/
lemma s06_gamfrac {b v : ℝ} (b0 : 0 < b) (b1 : b < 1) (v0 : 0 ≤ v) :
    Gamma (2 - b) * ed v ≤ ∫ r in (0:ℝ)..v, r ^ (1 - b) * exp (-r) := by
  set f : ℝ → ℝ := fun r => r ^ (1 - b) * exp (-r) with hf
  have cf : Continuous f := (continuous_rpow_const (by linarith)).mul (continuous_exp.comp continuous_neg)
  set F : ℝ → ℝ := fun v => (∫ r in (0:ℝ)..v, f r) - Gamma (2 - b) * ed v with hF
  have G0 : 0 < Gamma (2 - b) := Gamma_pos_of_pos (by linarith)
  have dF : ∀ x, HasDerivAt F (exp (-x) * (x ^ (1 - b) - Gamma (2 - b) * x)) x := by
    intro x
    have d1 := intervalIntegral.integral_hasDerivAt_right (cf.intervalIntegrable 0 x)
      (cf.stronglyMeasurableAtFilter _ _) cf.continuousAt
    have d2 : HasDerivAt ed (x * exp (-x)) x := by
      have h := ((((hasDerivAt_id x).const_add 1).mul (hasDerivAt_id x).neg.exp).const_sub 1)
      refine h.congr_deriv ?_
      simp only [id, Pi.neg_apply]; ring
    refine (d1.sub (d2.const_mul (Gamma (2 - b)))).congr_deriv ?_
    rw [hf]; ring
  have F0 : F 0 = 0 := by simp [hF, ed]
  have cF : Continuous F := continuous_iff_continuousAt.2 fun x => (dF x).continuousAt
  set v₀ : ℝ := (Gamma (2 - b)) ^ (-b⁻¹) with hv₀
  have v00 : 0 < v₀ := rpow_pos_of_pos G0 _
  have e0 : v₀ ^ (-b) = Gamma (2 - b) := by
    rw [hv₀, ← rpow_mul G0.le, show -b⁻¹ * -b = 1 by field_simp, rpow_one]
  have split : ∀ x : ℝ, 0 < x → x ^ (1 - b) = x * x ^ (-b) := by
    intro x x0
    rw [show 1 - b = 1 + -b by ring, rpow_add x0, rpow_one]
  suffices h : 0 ≤ F v by simp only [hF] at h; linarith
  rcases le_total v v₀ with h | h
  · have m : MonotoneOn F (Icc 0 v₀) := by
      refine monotoneOn_of_deriv_nonneg (convex_Icc _ _) cF.continuousOn
        (fun x _ => (dF x).differentiableAt.differentiableWithinAt) (fun x hx => ?_)
      rw [interior_Icc] at hx
      rw [(dF x).deriv, split x hx.1]
      have : Gamma (2 - b) ≤ x ^ (-b) := by
        rw [← e0]; exact rpow_le_rpow_of_nonpos hx.1 hx.2.le (by linarith)
      exact mul_nonneg (exp_pos _).le (by nlinarith [hx.1])
    have := m (left_mem_Icc.2 v00.le) ⟨v0, h⟩ v0
    rwa [F0] at this
  · have m : AntitoneOn F (Ici v₀) := by
      refine antitoneOn_of_deriv_nonpos (convex_Ici _) cF.continuousOn
        (fun x _ => (dF x).differentiableAt.differentiableWithinAt) (fun x hx => ?_)
      rw [interior_Ici] at hx
      have x0 : 0 < x := v00.trans hx
      rw [(dF x).deriv, split x x0]
      have : x ^ (-b) ≤ Gamma (2 - b) := by
        rw [← e0]; exact rpow_le_rpow_of_nonpos v00 (le_of_lt hx) (by linarith)
      exact mul_nonpos_of_nonneg_of_nonpos (exp_pos _).le (by nlinarith)
    have lim : Tendsto F atTop (𝓝 0) := by
      have i : IntegrableOn f (Ioi 0) := by
        have h := Real.GammaIntegral_convergent (s := 2 - b) (by linarith)
        refine h.congr_fun (fun x _ => ?_) measurableSet_Ioi
        show exp (-x) * x ^ (2 - b - 1) = x ^ (1 - b) * exp (-x)
        rw [mul_comm, show 2 - b - 1 = 1 - b by ring]
      have l1 := intervalIntegral_tendsto_integral_Ioi 0 i tendsto_id
      have e : ∫ r in Ioi 0, f r = Gamma (2 - b) := by
        rw [Real.Gamma_eq_integral (by linarith)]
        refine setIntegral_congr_fun measurableSet_Ioi (fun x _ => ?_)
        show x ^ (1 - b) * exp (-x) = exp (-x) * x ^ (2 - b - 1)
        rw [mul_comm, show 2 - b - 1 = 1 - b by ring]
      rw [e] at l1
      have l2 : Tendsto ed atTop (𝓝 1) := by
        have h := (tendsto_exp_neg_atTop_nhds_zero.add (tendsto_pow_mul_exp_neg_atTop_nhds_zero 1)).const_sub 1
        simp only [pow_one, add_zero, sub_zero] at h
        refine h.congr fun x => ?_
        rw [ed]; ring
      have := l1.sub (l2.const_mul (Gamma (2 - b)))
      simpa [hF] using this
    exact le_of_tendsto lim ((eventually_ge_atTop v).mono fun x hx => m h (h.trans hx) hx)

/-- the past integral at one size -/
lemma s06_pastx {b v : ℝ} (b0 : 0 < b) (b1 : b < 1) (v0 : 0 < v) :
    IntegrableOn (fun y => exp (b * y) * ed (v * exp (-y))) (Ioi 0) ∧
    Gamma (2 - b) * v ^ b * ed v - ed v ≤ b * ∫ y in Ioi 0, exp (b * y) * ed (v * exp (-y)) := by
  set g : ℝ → ℝ := fun y => exp (b * y) * ed (v * exp (-y)) with hg
  have g0 : ∀ y, 0 ≤ g y := fun y => mul_nonneg (exp_pos _).le (ed_pos (mul_pos v0 (exp_pos _))).le
  have cg : Continuous g := by rw [hg]; unfold ed; fun_prop
  -- domination by `v² e^{-(2-b)y}`
  have dom : ∀ y, g y ≤ v ^ 2 * exp (-((2 - b) * y)) := by
    intro y
    have x0 : 0 ≤ v * exp (-y) := (mul_pos v0 (exp_pos _)).le
    have h : ed (v * exp (-y)) ≤ (v * exp (-y)) ^ 2 := by
      have e1 := add_one_le_exp (-(v * exp (-y)))
      have e2 := exp_le_one_iff.2 (neg_nonpos.2 x0)
      unfold ed
      nlinarith only [mul_le_mul_of_nonneg_left e1 (by linarith : (0:ℝ) ≤ 1 + v * exp (-y)), x0]
    refine (mul_le_mul_of_nonneg_left h (exp_pos _).le).trans_eq ?_
    rw [mul_pow, ← exp_nat_mul, show -((2 - b) * y) = b * y + ((2:ℕ):ℝ) * -y by push_cast; ring, exp_add]
    ring
  have di : IntegrableOn (fun y => v ^ 2 * exp (-((2 - b) * y))) (Ioi 0) := by
    refine Integrable.const_mul ?_ _
    refine (exp_neg_integrableOn_Ioi 0 (b := 2 - b) (by linarith)).congr_fun (fun x _ => ?_) measurableSet_Ioi
    show exp (-(2 - b) * x) = exp (-((2 - b) * x))
    rw [neg_mul]
  have gi : IntegrableOn g (Ioi 0) := di.mono' cg.aestronglyMeasurable
    (.of_forall fun y => by rw [norm_of_nonneg (g0 y)]; exact dom y)
  refine ⟨gi, ?_⟩
  -- the primitive
  set I : ℝ → ℝ := fun x => ∫ r in (0:ℝ)..x, r ^ (1 - b) * exp (-r) with hI
  have cf : Continuous fun r : ℝ => r ^ (1 - b) * exp (-r) :=
    (continuous_rpow_const (by linarith)).mul (continuous_exp.comp continuous_neg)
  set G : ℝ → ℝ := fun y => exp (b * y) * ed (v * exp (-y)) - v ^ b * I (v * exp (-y)) with hG
  have dG : ∀ y, HasDerivAt G (b * g y) y := by
    intro y
    have x0 : 0 < v * exp (-y) := mul_pos v0 (exp_pos _)
    have dx : HasDerivAt (fun y => v * exp (-y)) (-(v * exp (-y))) y := by
      have h := ((hasDerivAt_id y).neg.exp).const_mul v
      refine h.congr_deriv ?_
      simp only [id, Pi.neg_apply]; ring
    have d2 : ∀ x : ℝ, HasDerivAt ed (x * exp (-x)) x := by
      intro x
      have h := ((((hasDerivAt_id x).const_add 1).mul (hasDerivAt_id x).neg.exp).const_sub 1)
      refine h.congr_deriv ?_
      simp only [id, Pi.neg_apply]; ring
    have dI := (intervalIntegral.integral_hasDerivAt_right (cf.intervalIntegrable 0 (v * exp (-y)))
      (cf.stronglyMeasurableAtFilter _ _) cf.continuousAt).comp y dx
    have h := ((((hasDerivAt_id y).const_mul b).exp).mul ((d2 _).comp y dx)).sub (dI.const_mul (v ^ b))
    refine h.congr_deriv ?_
    have e : v ^ b * (v * exp (-y)) ^ (1 - b) = exp (b * y) * (v * exp (-y)) := by
      have p : (v * exp (-y)) ^ (1 - b) = (v * exp (-y)) * (v * exp (-y)) ^ (-b) := by
        rw [show 1 - b = 1 + -b by ring, rpow_add x0, rpow_one]
      have q : (v * exp (-y)) ^ (-b) = v ^ (-b) * exp (b * y) := by
        rw [mul_rpow v0.le (exp_pos _).le, ← exp_mul]; ring_nf
      have r : v ^ b * v ^ (-b) = 1 := by
        rw [← rpow_add v0, add_neg_cancel, rpow_zero]
      rw [p, q]
      linear_combination (v * exp (-y) * exp (b * y)) * r
    simp only [id, Function.comp, hg]
    linear_combination (v * exp (-y) * exp (-(v * exp (-y)))) * e
  have lim : Tendsto G atTop (𝓝 0) := by
    have l1 : Tendsto g atTop (𝓝 0) := by
      refine squeeze_zero g0 dom ?_
      have h : Tendsto (fun y => exp (-((2 - b) * y))) atTop (𝓝 0) :=
        tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_id.const_mul_atTop (by linarith : (0:ℝ) < 2 - b))
      simpa using h.const_mul (v ^ 2)
    have l2 : Tendsto (fun y => I (v * exp (-y))) atTop (𝓝 0) := by
      have cI : Continuous I := continuous_iff_continuousAt.2 fun x =>
        (intervalIntegral.integral_hasDerivAt_right (cf.intervalIntegrable 0 x)
          (cf.stronglyMeasurableAtFilter _ _) cf.continuousAt).continuousAt
      have h : Tendsto (fun y => v * exp (-y)) atTop (𝓝 0) := by
        simpa using tendsto_exp_neg_atTop_nhds_zero.const_mul v
      have := (cI.tendsto 0).comp h
      have e0 : I 0 = 0 := by simp [hI]
      rw [e0] at this
      exact this
    have := l1.sub (l2.const_mul (v ^ b))
    simpa [hG, hg] using this
  have ftc := integral_Ioi_of_hasDerivAt_of_tendsto' (f := G) (f' := fun y => b * g y) (a := 0) (m := 0)
    (fun y _ => dG y) (gi.const_mul b) lim
  rw [integral_const_mul] at ftc
  have G0 : G 0 = ed v - v ^ b * I v := by simp [hG]
  rw [ftc, G0]
  have h := mul_le_mul_of_nonneg_left (s06_gamfrac b0 b1 v0.le) (rpow_pos_of_pos v0 b).le
  rw [hI]
  linarith

/-- `w/P ≤ 1/((1 - b/(1-c)) G_b)` if `w ≤ c` on the whole past -/
theorem s06_wP {a b c : ℝ} {φ : ℝ → ℝ} (hb : 0 < b) (hab : b < a) (hs : a + b < 1) (p : Pr a b φ) (t : ℝ)
    (c1 : c < 1 - b) (hc : ∀ s ≤ t, sl b (dens φ) s ≤ c) :
    sl b (dens φ) t * (1 - c - b) * Gamma (2 - b) ≤ (1 - c) * Pp a b (dens φ) t := by
  have P := p.wp
  have := P.sfin
  have m : ∀ q, 1 ≤ q → q ≤ 3 → HasMom (dens φ) q := fun q => ad_mom hb hab hs P
  have a0 : 0 < a := hb.trans hab
  have a1 : a < 1 := by linarith
  have b1 : b < 1 := by linarith
  have ia := m (1 + a) (by linarith) (by linarith)
  have ib := m (1 + b) (by linarith) (by linarith)
  have s0 := exp_pos t
  set s := exp t with hs'
  set ν := dens φ with hν
  have A0 := ra_tr_pos P s0 ia
  have B0 := ra_tr_pos P s0 ib
  obtain ⟨jEb, eEb⟩ := Ej_int P.pos s0 ib
  have Edef : ∀ r : ℝ, 0 < r → ∫ x, ed (r * x) ∂ν = Tr ν a r * Tr ν b r := fun r r0 => transform_eq P ia ib r0
  have jE : ∀ r : ℝ, 0 < r → Integrable (fun x => ed (r * x)) ν := fun r r0 =>
    (Ej_int P.pos r0 (p := 0) (by simpa using P.i1)).1.congr (.of_forall fun x => by simp)
  -- `D` along the past
  set D : ℝ → ℝ := fun r => exp ((a + b) * r) * (Pp a b ν r * Qp a b ν r) with hD
  have DE : ∀ r, Tr ν a (exp r) * Tr ν b (exp r) = D r := by
    intro r
    have e : exp ((a + b) * r) * (exp (-(b * r)) * exp (-(a * r))) = 1 := by
      rw [← exp_add, ← exp_add]; ring_nf; exact exp_zero
    simp only [hD, Pp, Qp]
    linear_combination (-(Tr ν a (exp r) * Tr ν b (exp r))) * e
  have Dpos : ∀ r, 0 < D r := fun r => by
    rw [← DE]; exact mul_pos (ra_tr_pos P (exp_pos r) ia) (ra_tr_pos P (exp_pos r) ib)
  have Dmono : ∀ y, 0 ≤ y → D (t - y) ≤ D t * exp (-((1 - c) * y)) := by
    intro y y0
    have d : ∀ r, HasDerivAt (fun r => D r * exp (-((1 - c) * r)))
        (D r * exp (-((1 - c) * r)) * (2 - sl a ν r - sl b ν r - (1 - c))) r := by
      intro r
      obtain ⟨dP, dQ, _⟩ := PQ_deriv hb hab hs p r
      have h := ((((hasDerivAt_id r).const_mul (a + b)).exp).mul (dP.mul dQ)).mul
        (((hasDerivAt_id r).const_mul (1 - c)).neg.exp)
      refine h.congr_deriv ?_
      simp only [hD, id, Pi.mul_apply, Pi.neg_apply, ← hν]; ring
    have mo : MonotoneOn (fun r => D r * exp (-((1 - c) * r))) (Iic t) := by
      refine monotoneOn_of_deriv_nonneg (convex_Iic _)
        (fun r _ => (d r).continuousAt.continuousWithinAt)
        (fun r _ => (d r).differentiableAt.differentiableWithinAt) (fun r hr => ?_)
      rw [interior_Iic] at hr
      rw [(d r).deriv]
      have H := adm hb hab hs p r
      have := hc r (le_of_lt hr)
      refine mul_nonneg (mul_nonneg (Dpos r).le (exp_pos _).le) ?_
      have u1 := H.u1
      rw [← hν] at u1
      linarith
    have h := mo (show t - y ∈ Iic t from mem_Iic.2 (by linarith)) (self_mem_Iic) (by linarith)
    simp only at h
    have e : exp (-((1 - c) * t)) = exp (-((1 - c) * (t - y))) * exp (-((1 - c) * y)) := by
      rw [← exp_add]; ring_nf
    rw [e] at h
    refine le_of_mul_le_mul_right (h.trans_eq (by ring)) (exp_pos (-((1 - c) * (t - y))))
  -- Fubini
  set F : ℝ → ℝ → ℝ := fun x y => exp (b * y) * ed (s * x * exp (-y)) with hF
  have es : ∀ y x : ℝ, s * x * exp (-y) = exp (t - y) * x := by
    intro y x; rw [hs', sub_eq_add_neg, exp_add]; ring
  have Fnn : ∀ᵐ x ∂ν, ∀ y, 0 ≤ F x y := P.pos.mono fun x hx y =>
    mul_nonneg (exp_pos _).le (ed_pos (mul_pos (mul_pos s0 hx) (exp_pos _))).le
  have Fm : Measurable (Function.uncurry F) := by
    rw [hF]; unfold Function.uncurry ed; fun_prop
  have K : ∫⁻ x, (∫⁻ y in Ioi 0, ENNReal.ofReal (F x y)) ∂ν
      ≤ ENNReal.ofReal (D t * (1 / (1 - c - b))) := by
    rw [lintegral_lintegral_swap (Fm.ennreal_ofReal.aemeasurable)]
    have bc : 0 < 1 - c - b := by linarith
    have di : IntegrableOn (fun y => D t * exp (-((1 - c - b) * y))) (Ioi 0) := by
      refine Integrable.const_mul ?_ _
      refine (exp_neg_integrableOn_Ioi 0 (b := 1 - c - b) bc).congr_fun (fun x _ => ?_) measurableSet_Ioi
      show exp (-(1 - c - b) * x) = exp (-((1 - c - b) * x))
      rw [neg_mul]
    have val : ∫ y in Ioi 0, D t * exp (-((1 - c - b) * y)) = D t * (1 / (1 - c - b)) := by
      rw [integral_const_mul]
      congr 1
      have := integral_exp_mul_Ioi (a := -(1 - c - b)) (by linarith) 0
      simp only [mul_zero, exp_zero, neg_mul] at this
      rw [this]; field_simp
    rw [← val, ofReal_integral_eq_lintegral_ofReal di (.of_forall fun y => mul_nonneg (Dpos t).le (exp_pos _).le)]
    refine setLIntegral_mono_ae' measurableSet_Ioi (.of_forall fun y (hy : 0 < y) => ?_)
    have i : Integrable (fun x => F x y) ν := by
      refine ((jE (exp (t - y)) (exp_pos _)).const_mul (exp (b * y))).congr (.of_forall fun x => ?_)
      simp only [hF, es]
    rw [← ofReal_integral_eq_lintegral_ofReal i (Fnn.mono fun x hx => hx y)]
    refine ENNReal.ofReal_le_ofReal ?_
    have e : ∫ x, F x y ∂ν = exp (b * y) * D (t - y) := by
      simp only [hF, es]
      rw [integral_const_mul, Edef _ (exp_pos _), DE]
    rw [e]
    refine (mul_le_mul_of_nonneg_left (Dmono y hy.le) (exp_pos _).le).trans_eq ?_
    rw [show exp (-((1 - c - b) * y)) = exp (b * y) * exp (-((1 - c) * y)) by rw [← exp_add]; ring_nf]
    ring
  -- lower bound, one size at a time
  set L : ℝ → ℝ := fun x => Gamma (2 - b) * (s * x) ^ b * ed (s * x) - ed (s * x) with hL
  have Li : Integrable L ν := by
    have i1 : Integrable (fun x => Gamma (2 - b) * s ^ b * (ed (s * x) * x ^ b) - ed (s * x)) ν :=
      (jEb.const_mul _).sub (jE s s0)
    refine i1.congr (P.pos.mono fun x (hx : 0 < x) => ?_)
    simp only [hL, mul_rpow s0.le hx.le]; ring
  have Lv : ∫ x, L x ∂ν = Gamma (2 - b) * s ^ b * Ej ν b s - Tr ν a s * Tr ν b s := by
    have e : ∫ x, L x ∂ν = ∫ x, (Gamma (2 - b) * s ^ b * (ed (s * x) * x ^ b) - ed (s * x)) ∂ν := by
      refine integral_congr_ae (P.pos.mono fun x (hx : 0 < x) => ?_)
      simp only [hL, mul_rpow s0.le hx.le]; ring
    rw [e, integral_sub (jEb.const_mul _) (jE s s0), integral_const_mul, Edef s s0]
    rfl
  have key : b * (D t * (1 / (1 - c - b))) ≥ ∫ x, L x ∂ν := by
    have bc : 0 < 1 - c - b := by linarith
    set U : ℝ → ℝ := fun x => b * ∫ y in Ioi 0, F x y with hU
    have pt : ∀ᵐ x ∂ν, L x ≤ U x ∧ 0 ≤ U x ∧ ENNReal.ofReal (U x) = ENNReal.ofReal b * ∫⁻ y in Ioi 0, ENNReal.ofReal (F x y) := by
      filter_upwards [P.pos, Fnn] with x hx h
      obtain ⟨i, le⟩ := s06_pastx hb b1 (mul_pos s0 hx)
      have i' : IntegrableOn (F x) (Ioi 0) := i
      refine ⟨le, mul_nonneg hb.le (integral_nonneg h), ?_⟩
      rw [hU, ENNReal.ofReal_mul hb.le, ofReal_integral_eq_lintegral_ofReal i' (.of_forall h)]
    have Um : AEStronglyMeasurable U ν := by
      refine (StronglyMeasurable.const_mul ?_ b).aestronglyMeasurable
      exact (Fm.stronglyMeasurable).integral_prod_right
    have Ub : ∫⁻ x, ENNReal.ofReal (U x) ∂ν ≤ ENNReal.ofReal (b * (D t * (1 / (1 - c - b)))) := by
      rw [lintegral_congr_ae (pt.mono fun x h => h.2.2), lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
        ENNReal.ofReal_mul hb.le]
      gcongr
    have Ui : Integrable U ν := ⟨Um, (hasFiniteIntegral_iff_ofReal (pt.mono fun x h => h.2.1)).2
      (Ub.trans_lt ENNReal.ofReal_lt_top)⟩
    have h1 : ∫ x, L x ∂ν ≤ ∫ x, U x ∂ν := integral_mono_ae Li Ui (pt.mono fun x h => h.1)
    refine h1.trans ?_
    have e := ofReal_integral_eq_lintegral_ofReal Ui (pt.mono fun x h => h.2.1)
    rw [← e] at Ub
    exact (ENNReal.ofReal_le_ofReal_iff (mul_nonneg hb.le (mul_nonneg (Dpos t).le (div_nonneg zero_le_one bc.le)))).1 Ub
  -- conclude
  have bc : 0 < 1 - c - b := by linarith
  have w : sl b ν t = Ej ν b s / Tr ν b s := by
    rw [eEb]
    show 1 - s * Tm ν (1 + b) s / Tr ν b s = _
    field_simp
  have Pe : Pp a b ν t = Tr ν a s / s ^ b := ad_Pp a b ν t
  have sb := rpow_pos_of_pos s0 b
  have Dt : D t = Tr ν a s * Tr ν b s := (DE t).symm
  rw [Lv] at key
  have k : Gamma (2 - b) * s ^ b * Ej ν b s * (1 - c - b) ≤ Tr ν a s * Tr ν b s * (1 - c) := by
    have h := mul_le_mul_of_nonneg_right key.le bc.le
    have e : b * (D t * (1 / (1 - c - b))) * (1 - c - b) = b * D t := by field_simp
    rw [e, Dt] at h
    linarith
  rw [w, Pe]
  have e1 : Ej ν b s / Tr ν b s * (1 - c - b) * Gamma (2 - b)
      = Gamma (2 - b) * s ^ b * Ej ν b s * (1 - c - b) / (s ^ b * Tr ν b s) := by field_simp
  have e2 : (1 - c) * (Tr ν a s / s ^ b) = Tr ν a s * Tr ν b s * (1 - c) / (s ^ b * Tr ν b s) := by field_simp
  rw [e1, e2]
  exact div_le_div_of_nonneg_right k (mul_pos sb B0).le
end
end Smol1
