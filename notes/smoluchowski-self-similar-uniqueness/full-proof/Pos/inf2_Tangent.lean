import Pos.Input2
import Pos.inf2_Core
/-! The tangent in log time. For one list `j` the recovery operator is `N_j T = (1-j²) R_τ T + S_j T`, `τ = j - b`.
The transform `V` of the tangent and the derivative `D` of the profile's transform along the scaling both solve
`T = Q/Γ(2-a) N_a T + P/Γ(2-b) N_b T`, so every combination does, and it vanishes only for the zero tangent. -/
open MeasureTheory Set Filter Topology Real Bio.smoluchowski_self_similar_uniqueness
namespace Smol1
noncomputable section

/-! ### the transform `∫ (1 - e^{-sx}) x^q ξ` -/
lemma lap_int {ξ : ℝ → ℝ} {q s : ℝ} (m : Measurable ξ) (i : IntegrableOn (fun x => x ^ (1 + q) * ξ x) (Ioi 0)) (s0 : 0 ≤ s) :
    IntegrableOn (fun x => (1 - exp (-(s * x))) * x ^ q * ξ x) (Ioi 0) := by
  refine (i.norm.const_mul s).mono' (Measurable.aestronglyMeasurable (by fun_prop))
    (ae_restrict_of_forall_mem measurableSet_Ioi fun x (hx : 0 < x) => ?_)
  have k0 : 0 ≤ 1 - exp (-(s * x)) := sub_nonneg.2 (exp_le_one_iff.2 (neg_nonpos.2 (mul_nonneg s0 hx.le)))
  have k1 : 1 - exp (-(s * x)) ≤ s * x := by linarith [add_one_le_exp (-(s * x))]
  rw [norm_mul, norm_mul, norm_mul, norm_of_nonneg k0, norm_of_nonneg (rpow_nonneg hx.le _),
    norm_of_nonneg (rpow_nonneg hx.le _), add_comm 1 q, rpow_add_one hx.ne']
  exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right k1 (rpow_nonneg hx.le _)) (norm_nonneg _)).trans_eq (by ring)

/-- it determines `ξ`: compare the measures with densities `|ξ|` and `|ξ| - ξ` -/
lemma vanish {ξ : ℝ → ℝ} {q : ℝ} (m : Measurable ξ) (i : IntegrableOn (fun x => x ^ (1 + q) * ξ x) (Ioi 0))
    (h : ∀ s, 0 < s → ∫ x in Ioi 0, (1 - exp (-(s * x))) * x ^ q * ξ x = 0) : ξ =ᵐ[volume.restrict (Ioi 0)] 0 := by
  have pos : ∀ g : ℝ → ℝ, ∀ᵐ x ∂dens g, 0 < x := fun g =>
    (withDensity_absolutelyContinuous _ _).ae_le (ae_restrict_mem measurableSet_Ioi)
  have sf : ∀ g : ℝ → ℝ, SigmaFinite (dens g) := fun g => by unfold dens; infer_instance
  have f0 : ∀ x, 0 ≤ |ξ x| := fun x => abs_nonneg _
  have g0 : ∀ x, 0 ≤ |ξ x| - ξ x := fun x => sub_nonneg.2 (le_abs_self _)
  have mf : Measurable fun x => |ξ x| := m.norm
  have mg : Measurable fun x => |ξ x| - ξ x := mf.sub m
  have A : ∀ G : ℝ → ℝ, (∀ x, 0 < x → 0 ≤ G x) → IntegrableOn (fun x => G x * ξ x) (Ioi 0) →
      IntegrableOn (fun x => |ξ x| * G x) (Ioi 0) ∧ IntegrableOn (fun x => (|ξ x| - ξ x) * G x) (Ioi 0) := fun G G0 i => by
    have a : IntegrableOn (fun x => |ξ x| * G x) (Ioi 0) := i.norm.congr ((ae_restrict_mem measurableSet_Ioi).mono fun x hx => by
      simp only [norm_mul, norm_of_nonneg (G0 x hx), mul_comm, Real.norm_eq_abs])
    exact ⟨a, (a.sub i).congr (.of_forall fun x => by simp only [Pi.sub_apply]; ring)⟩
  have := sf fun x => |ξ x|
  have := sf fun x => |ξ x| - ξ x
  have E : dens (fun x => |ξ x|) = dens fun x => |ξ x| - ξ x := by
    obtain ⟨a, b⟩ := A _ (fun x hx => rpow_nonneg hx.le (1 + q)) i
    refine tr_injective (q := q) (pos _) (pos _) ((int_wd mf (.of_forall f0) _).2.2 a) ((int_wd mg (.of_forall g0) _).2.2 b)
      fun s s0 => ?_
    obtain ⟨a, b⟩ := A (fun x => (1 - exp (-(s * x))) * x ^ q) (fun x hx => mul_nonneg
      (sub_nonneg.2 (exp_le_one_iff.2 (neg_nonpos.2 (mul_pos s0 hx).le))) (rpow_nonneg hx.le _)) (lap_int m i s0.le)
    refine (int_wd (μ := volume.restrict (Ioi 0)) mf (.of_forall f0) _).1.trans
      (Eq.trans ?_ (int_wd (μ := volume.restrict (Ioi 0)) mg (.of_forall g0) _).1.symm)
    refine sub_eq_zero.1 ((integral_sub a b).symm.trans ((integral_congr_ae (.of_forall fun x => ?_)).trans (h s s0)))
    ring
  have ae := (withDensity_eq_iff_of_sigmaFinite (μ := volume.restrict (Ioi (0:ℝ)))
    mf.ennreal_ofReal.aemeasurable mg.ennreal_ofReal.aemeasurable).1 E
  refine ae.mono fun x hx => ?_
  have h := (ENNReal.ofReal_eq_ofReal_iff (f0 x) (g0 x)).1 hx
  simp only [Pi.zero_apply]; linarith

lemma Ex_eq (j : ℝ) (ξ : ℝ → ℝ) (t : ℝ) :
    Ex 0 j ξ t = exp (-t) * ∫ x in Ioi 0, (1 - exp (-(exp t * x))) * x ^ j * ξ x := by
  unfold Ex
  rw [zero_mul, exp_zero, one_mul, ← integral_const_mul]
  refine integral_congr_ae (.of_forall fun x => ?_)
  simp only [exp_neg]; ring

/-! ### limits at `-∞` -/
lemma Tx_lim {e : ℝ} {f : ℝ → ℝ} (mf : Measurable f) (i : IntegrableOn (fun x => x ^ (2:ℝ) * f x) (Ioi 0)) :
    Tendsto (fun t => exp (-(e * t)) * Tx e f t) atBot (𝓝 (1 / 2 * ∫ x in Ioi 0, x ^ (2:ℝ) * f x)) := by
  set K : ℝ → ℝ := fun s => ∫ u in Ioc (0:ℝ) 1, u * exp (-(|s| * u)) with hK
  have cK : Continuous K := by
    refine continuous_of_dominated (bound := fun _ => 1) (fun s => (by fun_prop : Measurable _).aestronglyMeasurable)
      (fun s => ae_restrict_of_forall_mem measurableSet_Ioc fun u hu => ?_) (integrable_const _) (.of_forall fun u => by fun_prop)
    rw [norm_mul, norm_of_nonneg hu.1.le, norm_of_nonneg (exp_pos _).le]
    exact mul_le_one₀ hu.2 (exp_pos _).le (exp_le_one_iff.2 (neg_nonpos.2 (mul_nonneg (abs_nonneg _) hu.1.le)))
  have K0 : K 0 = 1 / 2 := by
    simp only [hK, abs_zero, zero_mul, neg_zero, exp_zero, mul_one]
    rw [← intervalIntegral.integral_of_le zero_le_one, integral_id]; norm_num
  have JK : ∀ v, 0 < v → Jf v = v ^ 2 * K v := fun v v0 => by simp only [hK, abs_of_pos v0]; exact Jf_int v0
  have eq : ∀ t, ∫ x in Ioi 0, K (exp t * x) * (x ^ (2:ℝ) * f x) = exp (-(e * t)) * Tx e f t := fun t => by
    unfold Tx
    rw [← mul_assoc, ← exp_add, ← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun x (hx : 0 < x) => ?_
    change _ = exp (-(e * t) + (e - 2) * t) * (Jf (exp t * x) * f x)
    rw [JK _ (mul_pos (exp_pos t) hx), show -(e * t) + (e - 2) * t = -t + -t by ring, exp_add, exp_neg, rpow_two]
    have := (exp_pos t).ne'
    field_simp
  rw [← integral_const_mul]
  refine (tendsto_integral_filter_of_dominated_convergence (fun x => ‖x ^ (2:ℝ) * f x‖) (.of_forall fun t =>
    (by have := cK.measurable; fun_prop : Measurable _).aestronglyMeasurable) (.of_forall fun t =>
      ae_restrict_of_forall_mem measurableSet_Ioi fun x (hx : 0 < x) => ?_) i.norm (.of_forall fun x => ?_)).congr eq
  · have v := mul_pos (exp_pos t) hx
    have h1 := (Jf_le v.le).2
    have h0 := Jf_nn v.le
    rw [JK _ v] at h0 h1
    rw [norm_mul, norm_of_nonneg (nonneg_of_mul_nonneg_right h0 (pow_pos v 2))]
    exact mul_le_of_le_one_left (norm_nonneg _) (le_of_mul_le_mul_left (h1.trans_eq (mul_one _).symm) (pow_pos v 2))
  · refine Tendsto.mul_const _ (K0 ▸ (cK.tendsto 0).comp ?_)
    simpa only [zero_mul] using tendsto_exp_atBot.mul_const x

lemma sl_cont {a b j : ℝ} {ν : Measure ℝ} (P : WP a b ν) (i : HasMom ν (1 + j)) :
    Continuous (sl j ν) ∧ Tendsto (sl j ν) atBot (𝓝 0) := by
  set G : ℝ → ℝ := fun s => ∫ x, x ^ (1 + j) * exp (-(|s| * x)) ∂ν with hG
  have cG : Continuous G := by
    refine continuous_of_dominated (bound := fun x => x ^ (1 + j))
      (fun s => (by fun_prop : Measurable fun x : ℝ => x ^ (1 + j) * exp (-(|s| * x))).aestronglyMeasurable)
      (fun s => P.pos.mono fun x hx => ?_) i (.of_forall fun x => by fun_prop)
    rw [norm_mul, norm_of_nonneg (rpow_nonneg hx.le _), norm_of_nonneg (exp_pos _).le]
    exact mul_le_of_le_one_right (rpow_nonneg hx.le _)
      (exp_le_one_iff.2 (neg_nonpos.2 (mul_nonneg (abs_nonneg _) hx.le)))
  have e : sl j ν = fun t => 1 - G (exp t) / (Tr ν j (exp t) / exp t) := funext fun t => by
    simp only [sl, Td, hG, abs_of_pos (exp_pos t)]
    rw [div_div_eq_mul_div, mul_comm (exp t)]
  have cT : Continuous fun t => Tr ν j (exp t) := continuous_iff_continuousAt.2 fun t =>
    ((tr_deriv P.pos (exp_pos t) i).comp t (hasDerivAt_exp t)).continuousAt
  have M := mom_pos P i
  rw [e]
  refine ⟨continuous_const.sub ((cG.comp continuous_exp).div (cT.div continuous_exp fun t => (exp_pos t).ne')
    fun t => (div_pos (ra_tr_pos P (exp_pos t) i) (exp_pos t)).ne'), ?_⟩
  have h := (((cG.tendsto 0).comp tendsto_exp_atBot).div ((tr_lim P.pos i).comp tendsto_exp_atBot_nhdsGT) M.ne').const_sub 1
  have G0 : G 0 = Mom ν (1 + j) := by simp only [hG, Mom, abs_zero, zero_mul, neg_zero, exp_zero, mul_one]
  rwa [G0, div_self M.ne', sub_self] at h

/-! ### the recovery operator of one list -/
def Nn (j τ : ℝ) (T : ℝ → ℝ) (t : ℝ) : ℝ := (1 - j ^ 2) * Rf τ T t + Ss j τ T t

lemma ex_int {r t : ℝ} {f : ℝ → ℝ} (r0 : 0 ≤ r) (i : Integrable f) : IntegrableOn (fun s => exp (-(r * s)) * f s) (Ioi t) :=
  i.integrableOn.bdd_mul (c := exp (-(r * t))) (Continuous.aestronglyMeasurable (by fun_prop))
    (ae_restrict_of_forall_mem measurableSet_Ioi fun s (hs : t < s) => by
      rw [norm_of_nonneg (exp_pos _).le]; exact exp_le_exp.2 (neg_le_neg (mul_le_mul_of_nonneg_left hs.le r0)))

/-- integration by parts against `e^{-ry}`, `r ≥ 0` -/
lemma ibp {g g' : ℝ → ℝ} {r : ℝ} (r0 : 0 ≤ r) (d : ∀ y, HasDerivAt g (g' y) y) (i : Integrable g) (i' : Integrable g')
    (l : Tendsto g atTop (𝓝 0)) :
    ∫ y in Ioi 0, exp (-(r * y)) * g' y = r * (∫ y in Ioi 0, exp (-(r * y)) * g y) - g 0 := by
  have E : ∀ y, HasDerivAt (fun y => exp (-(r * y)) * g y) (-r * (exp (-(r * y)) * g y) + exp (-(r * y)) * g' y) y := fun y =>
    ((((hasDerivAt_id' y).const_mul r).fun_neg.exp).fun_mul (d y)).congr_deriv (by ring)
  have L : Tendsto (fun y => exp (-(r * y)) * g y) atTop (𝓝 0) := by
    refine squeeze_zero_norm' ((eventually_ge_atTop 0).mono fun y hy => ?_) (by simpa using l.norm : Tendsto (fun y => ‖g y‖) atTop (𝓝 0))
    rw [norm_mul, norm_of_nonneg (exp_pos _).le]
    exact mul_le_of_le_one_left (norm_nonneg _) (exp_le_one_iff.2 (neg_nonpos.2 (mul_nonneg r0 hy)))
  have I := integral_Ioi_of_hasDerivAt_of_tendsto' (a := 0) (fun y _ => E y)
    (((ex_int r0 i).const_mul (-r)).add (ex_int r0 i')) L
  rw [integral_add ((ex_int r0 i).const_mul (-r)) (ex_int r0 i'), integral_const_mul, mul_zero, neg_zero, exp_zero, one_mul] at I
  linarith

lemma Gd.add {m n C D c : ℝ} {f g : ℝ → ℝ} (F : Gd m n C f) (G : Gd m n D g) : Gd m n (C + |c| * D) (fun s => f s + c * g s) := by
  have cf := F.c
  have cg := G.c
  have h : ∀ {x t : ℝ}, |f t| ≤ C * x → |g t| ≤ D * x → |f t + c * g t| ≤ (C + |c| * D) * x := fun h1 h2 =>
    (abs_add_le _ _).trans ((add_le_add h1 ((abs_mul c _).trans_le (mul_le_mul_of_nonneg_left h2 (abs_nonneg c)))).trans_eq (by ring))
  exact ⟨by fun_prop, fun t => h (F.l t) (G.l t), fun t => h (F.r t) (G.r t)⟩

lemma Gd.mn {m n C C' : ℝ} {f : ℝ → ℝ} (g : Gd m n C f) (h : C ≤ C') (t : ℝ) : |f t| ≤ C' * min (exp (m * t)) (exp (-(n * t))) := by
  rw [mul_min_of_nonneg _ _ (g.C0.trans h)]
  exact le_min ((g.l t).trans (mul_le_mul_of_nonneg_right h (exp_pos _).le)) ((g.r t).trans (mul_le_mul_of_nonneg_right h (exp_pos _).le))

lemma N_lin {j τ m n C D c : ℝ} {f g : ℝ → ℝ} (j0 : 0 < j) (j1 : j < 1) (τ0 : 0 ≤ τ) (τ1 : τ < 1) (m0 : 0 < m) (n0 : 0 < n)
    (F : Gd m n C f) (G : Gd m n D g) (t : ℝ) : Nn j τ (fun s => f s + c * g s) t = Nn j τ f t + c * Nn j τ g t := by
  have iF := F.int m0 n0
  have iG := G.int m0 n0
  have L : Lf (1 - τ) (fun s => f s + c * g s) t = Lf (1 - τ) f t + c * Lf (1 - τ) g t := by
    unfold Lf
    rw [← integral_const_mul, ← integral_add (ex_int (by linarith) (iF.comp_sub_left t))
      ((ex_int (by linarith) (iG.comp_sub_left t)).const_mul c)]
    exact integral_congr_ae (.of_forall fun y => by ring)
  have R : ∀ r : ℝ, 0 ≤ r → Rf r (fun s => f s + c * g s) t = Rf r f t + c * Rf r g t := fun r r0 => by
    unfold Rf
    rw [← integral_const_mul, ← integral_add (ex_int r0 (iF.comp_add_left t)) ((ex_int r0 (iG.comp_add_left t)).const_mul c)]
    exact integral_congr_ae (.of_forall fun y => by ring)
  have s1 := (ser2 (x := 0) j0 j1 τ0 (F.bdd m0 n0) (by norm_num) (by norm_num) t).1
  have s2 := (ser2 (x := 0) j0 j1 τ0 (G.bdd m0 n0) (by norm_num) (by norm_num) t).1
  have e : (fun i : ℕ => hc j (i + 1) * Rf (i + 1 + τ) (fun s => f s + c * g s) t)
      = fun i : ℕ => hc j (i + 1) * Rf (i + 1 + τ) f t + c * (hc j (i + 1) * Rf (i + 1 + τ) g t) :=
    funext fun i => by rw [R _ (by positivity)]; ring
  rw [Nn, Nn, Nn, Ss, Ss, Ss, L, R τ τ0, e, s1.tsum_add (s2.mul_left c), tsum_mul_left]
  ring

lemma filt_parts {m n C D r : ℝ} {Y Y' : ℝ → ℝ} (m0 : 0 < m) (n0 : 0 < n) (G : Gd m n C Y) (G' : Gd m n D Y')
    (d : ∀ t, HasDerivAt Y (Y' t) t) (r0 : 0 ≤ r) (t : ℝ) :
    Rf r Y' t = r * Rf r Y t - Y t ∧ Lf r Y' t = Y t - r * Lf r Y t := by
  have i := G.int m0 n0
  have i' := G'.int m0 n0
  have B := pr_of G.l G.r
  constructor
  · have h := ibp r0 (fun y => (d (t + y)).comp_const_add t y) (i.comp_add_left t) (i'.comp_add_left t)
      ((pr_top n0 B).comp (tendsto_atTop_add_const_left _ t tendsto_id))
    rwa [add_zero] at h
  · have h := ibp r0 (fun y => (d (t - y)).comp_const_sub t y) (i.comp_sub_left t) (i'.comp_sub_left t).neg
      ((pr_bot m0 B).comp (tendsto_atBot_add_const_left _ t tendsto_neg_atTop_atBot))
    rw [sub_zero] at h
    simp only [Pi.neg_apply, mul_neg, integral_neg] at h
    simp only [Lf]; linarith

/-- the operator on a derivative, in terms of the primitive -/
lemma N_parts {j τ m n C D : ℝ} {Y Y' : ℝ → ℝ} (τ0 : 0 ≤ τ) (τ1 : τ < 1) (m0 : 0 < m) (n0 : 0 < n) (G : Gd m n C Y)
    (G' : Gd m n D Y') (d : ∀ t, HasDerivAt Y (Y' t) t) (t : ℝ) :
    Nn j τ Y' t = -((1 - j ^ 2 - j) * Y t + j * (1 - τ) * Lf (1 - τ) Y t - (1 - j ^ 2) * τ * Rf τ Y t
      + ∑' i : ℕ, hc j (i + 1) * (Y t - (i + 1 + τ) * Rf (i + 1 + τ) Y t)) := by
  have F := fun {r : ℝ} (r0 : 0 ≤ r) => filt_parts m0 n0 G G' d r0 t
  have e : ∑' i : ℕ, hc j (i + 1) * Rf (i + 1 + τ) Y' t = -∑' i : ℕ, hc j (i + 1) * (Y t - (i + 1 + τ) * Rf (i + 1 + τ) Y t) := by
    rw [← tsum_neg]; exact tsum_congr fun i => by rw [(F (by positivity)).1]; ring
  rw [Nn, Ss, e, (F τ0).1, (F (by linarith)).2]; ring

/-- it commutes with the derivative -/
lemma N_deriv {j τ m n C D : ℝ} {Y Y' : ℝ → ℝ} (j0 : 0 < j) (j1 : j < 1) (τ0 : 0 ≤ τ) (τ1 : τ < 1) (m0 : 0 < m) (n0 : 0 < n)
    (G : Gd m n C Y) (G' : Gd m n D Y') (d : ∀ t, HasDerivAt Y (Y' t) t) (t : ℝ) : HasDerivAt (Nn j τ Y) (Nn j τ Y' t) t := by
  have i := G.int m0 n0
  have dR : ∀ r, 0 ≤ r → ∀ t, HasDerivAt (Rf r Y) (Rf r Y' t) t := fun r r0 t =>
    (pr_Rf_deriv G.c (fun t => ex_int r0 i) t).congr_deriv (filt_parts m0 n0 G G' d r0 t).1.symm
  have r0 : 0 ≤ 1 - τ := by linarith
  have dL : HasDerivAt (Lf (1 - τ) Y) (Lf (1 - τ) Y' t) t :=
    (pr_Lf_deriv G.c (fun t => ex_int r0 i.comp_neg) t).congr_deriv (filt_parts m0 n0 G G' d r0 t).2.symm
  obtain ⟨h0, hs⟩ := pr_hc j0 j1 one_pos
  have dS := hasDerivAt_tsum (u := fun i : ℕ => hc j (i + 1) / (i + 1) * D) (g := fun (i : ℕ) t => hc j (i + 1) * Rf (i + 1 + τ) Y t)
    (g' := fun (i : ℕ) t => hc j (i + 1) * Rf (i + 1 + τ) Y' t) (hs.mul_right D)
    (fun i t => (dR _ (by positivity) t).const_mul _) (fun i t => by
      rw [norm_mul, norm_of_nonneg (h0 i)]
      exact (mul_le_mul_of_nonneg_left (Rf_bd τ0 (G'.bdd m0 n0) i t) (h0 i)).trans_eq (by ring))
    (ser2 (x := 0) j0 j1 τ0 (G.bdd m0 n0) (by norm_num) (by norm_num) 0).1 t
  exact ((dR τ τ0 t).const_mul (1 - j ^ 2)).fun_add ((dL.const_mul j).fun_add dS)

/-- the recovery formula at the common exponent `1 - b` -/
lemma rec_u {b j : ℝ} {ξ : ℝ → ℝ} (j0 : 0 < j) (j1 : j < 1) (m : Measurable ξ)
    (i : IntegrableOn (fun x => x ^ (1 + j) * ξ x) (Ioi 0)) (t : ℝ) :
    Nn j (j - b) (Tx (1 - b) ξ) t = Gamma (2 - j) * (exp ((j - b) * t) * Ex 0 j ξ t) := by
  have V : Tx (1 - j) ξ = fun s => exp (-((j - b) * s)) * Tx (1 - b) ξ s := by
    funext s; simp only [Tx]; rw [← mul_assoc, ← exp_add]; congr 2; ring
  have h := (recovery j0 j1 m i t).2
  rw [V] at h
  have eL : exp ((j - b) * t) * Lf 1 (fun s => exp (-((j - b) * s)) * Tx (1 - b) ξ s) t = Lf (1 - (j - b)) (Tx (1 - b) ξ) t := by
    unfold Lf
    rw [← integral_const_mul]
    refine integral_congr_ae (.of_forall fun y => ?_)
    have k : exp ((j - b) * t) * (exp (-(1 * y)) * exp (-((j - b) * (t - y)))) = exp (-((1 - (j - b)) * y)) := by
      rw [← exp_add, ← exp_add]; congr 1; ring
    simp only; rw [← k]; ring
  have eR : ∀ r, exp ((j - b) * t) * Rf r (fun s => exp (-((j - b) * s)) * Tx (1 - b) ξ s) t = Rf (r + (j - b)) (Tx (1 - b) ξ) t := fun r => by
    unfold Rf
    rw [← integral_const_mul]
    refine integral_congr_ae (.of_forall fun y => ?_)
    have k : exp ((j - b) * t) * (exp (-(r * y)) * exp (-((j - b) * (t + y)))) = exp (-((r + (j - b)) * y)) := by
      rw [← exp_add, ← exp_add]; congr 1; ring
    simp only; rw [← k]; ring
  have e0 := eR 0
  rw [zero_add] at e0
  have S : ∑' i : ℕ, hc j (i + 1) * Rf (i + 1 + (j - b)) (Tx (1 - b) ξ) t = exp ((j - b) * t)
      * ∑' i : ℕ, hc j (i + 1) * Rf (i + 1) (fun s => exp (-((j - b) * s)) * Tx (1 - b) ξ s) t := by
    rw [← tsum_mul_left]; exact tsum_congr fun i => by rw [← eR]; ring
  rw [mul_left_comm, h, Nn, Ss, S, ← eL, ← e0]
  ring

/-! ### the tangent -/
set_option maxHeartbeats 400000 in
theorem tangent {a b : ℝ} {φ ξ : ℝ → ℝ} (hb : 0 < b) (hab : b ≤ a) (hs : a + b < 1) (p : Pr a b φ) (e : Env a b ξ)
    (l : Lin a b φ ξ) (z : ∫ x in Ioi 0, x * ξ x = 0) : ∃ V D : ℝ → ℝ, (Integrable V ∧ Integrable D ∧ 0 < ∫ t, D t) ∧
    (∃ v d, 0 < d ∧ Tendsto (fun t => exp (-((1 - b) * t)) * V t) atBot (𝓝 v) ∧
      Tendsto (fun t => exp (-((1 - b) * t)) * D t) atBot (𝓝 d)) ∧
    ∀ lam : ℝ, (∃ C, Gd (1 - b) (1 - a) C fun t => V t + lam * D t) ∧
      (∀ t, V t + lam * D t = Qp a b (dens φ) t / Gamma (2 - a) * Nn a (a - b) (fun t => V t + lam * D t) t
        + Pp a b (dens φ) t / Gamma (2 - b) * Nn b 0 (fun t => V t + lam * D t) t) ∧
      ((∀ t, V t + lam * D t = 0) → ξ =ᵐ[volume.restrict (Ioi 0)] 0) := by
  have a0 : 0 < a := hb.trans_le hab
  have a1 : a < 1 := by linarith
  have b1 : b < 1 := by linarith
  have m1 : 0 < 1 - b := by linarith
  have n1 : 0 < 1 - a := by linarith
  have τ0 : 0 ≤ a - b := by linarith
  have τ1 : a - b < 1 := by linarith
  have Ga := (Gamma_pos_of_pos (show 0 < 2 - a by linarith)).ne'
  have Gb := (Gamma_pos_of_pos (show 0 < 2 - b by linarith)).ne'
  obtain ⟨mξ, Ce, he⟩ := e
  have Ce0 : 0 ≤ Ce := by
    have h := (abs_nonneg _).trans (he 1 one_pos)
    rw [one_rpow, mul_one] at h
    exact nonneg_of_mul_nonneg_left h (rpow_pos_of_pos (by norm_num) _)
  have iξ : ∀ q : ℝ, a + b < q → q ≤ 3 → IntegrableOn (fun x => x ^ q * ξ x) (Ioi 0) := fun q h1 h2 =>
    env_int mξ he Ce0 (by linarith) h1 h2
  set ν := dens φ with hν
  have W : WP a b ν := p.wp
  have dv : ∀ f : ℝ → ℝ, ∫ x, f x ∂ν = ∫ x in Ioi 0, φ x * f x := fun f => (int_wd p.meas (.of_forall p.nn) f).1
  have hm : ∀ q : ℝ, 1 ≤ q → q ≤ 3 → HasMom ν q := fun q h1 h2 => moments_pos hb hab hs W h1 h2
  have iφ : ∀ q : ℝ, 1 ≤ q → q ≤ 3 → IntegrableOn (fun x => x ^ q * φ x) (Ioi 0) := fun q h1 h2 =>
    ((int_wd p.meas (.of_forall p.nn) _).2.1 (hm q h1 h2)).congr (.of_forall fun x => mul_comm _ _)
  have trφ : ∀ j s, ∫ x in Ioi 0, (1 - exp (-(s * x))) * x ^ j * φ x = Tr ν j s := fun j s =>
    ((dv _).trans (integral_congr_ae (.of_forall fun x => mul_comm _ _))).symm
  have A := fun t => adm_le hb hab hs W t
  have PQ := fun t => PQ_deriv_le hb hab hs W t
  set P := Pp a b ν with hP
  set Q := Qp a b ν with hQ
  obtain ⟨cu, lu⟩ := sl_cont W (hm (1 + a) (by linarith) (by linarith))
  obtain ⟨cw, lw⟩ := sl_cont W (hm (1 + b) (by linarith) (by linarith))
  set u := sl a ν with hu
  set w := sl b ν with hw
  have bd : ∀ t c, -1 ≤ c → c ≤ 1 → |1 + c - u t - w t| ≤ 2 := fun t c h1 h2 =>
    abs_le.2 ⟨by linarith [(A t).wu, (A t).u1], by linarith [(A t).wu, (A t).w0]⟩
  -- the profile's transform and its derivative
  set B : ℝ → ℝ := Tx (1 - b) φ with hB
  have eB : ∀ t, B t = exp (-((1 - a) * t)) * (P t * Q t) := fun t => by
    have h := transform_eq W (hm (1 + a) (by linarith) (by linarith)) (hm (1 + b) (by linarith) (by linarith)) (exp_pos t)
    have E : Ef ν (exp t) = ∫ x in Ioi 0, (1 - (1 + exp t * x) * exp (-(exp t * x))) * φ x := by
      rw [Ef, dv]; simp only [mul_comm]
    have k : exp ((1 - b - 2) * t) = exp (-((1 - a) * t)) * (exp (-(b * t)) * exp (-(a * t))) := by
      rw [← exp_add, ← exp_add]; congr 1; ring
    simp only [hB, Tx, hP, hQ, Pp, Qp]
    rw [← E, h, k]; ring
  have Bpos : ∀ t, 0 < B t := fun t => by rw [eB]; exact mul_pos (exp_pos _) (mul_pos (A t).P0 (A t).Q0)
  set B' : ℝ → ℝ := fun t => B t * (1 + -b - u t - w t) with hB'
  have dε : ∀ t, HasDerivAt (fun t => exp (-((1 - a) * t))) (-(1 - a) * exp (-((1 - a) * t))) t := fun t =>
    (((hasDerivAt_id' t).const_mul (1 - a)).fun_neg.exp).congr_deriv (by ring)
  have dB : ∀ t, HasDerivAt B (B' t) t := fun t => by
    refine (((dε t).fun_mul ((PQ t).1.fun_mul (PQ t).2.1)).congr_of_eventuallyEq (.of_forall eB)).congr_deriv ?_
    simp only [hB', eB]; ring
  have cB : Continuous B := continuous_iff_continuousAt.2 fun t => (dB t).continuousAt
  have h2 := iφ 2 (by norm_num) (by norm_num)
  have gB := Gd.ofle (B := 1) (m := 1 - b) (n := 1 - a) cB (fun t => Tx_left h2 t) fun t => by
    obtain ⟨h1, h2⟩ := (A t).le_one hb b1 a0
    rw [abs_of_pos (Bpos t), eB, mul_comm]
    exact mul_le_mul_of_nonneg_right (mul_le_one₀ h1 (A t).Q0.le h2) (exp_pos _).le
  set CB := max (∫ x in Ioi 0, |x ^ (2:ℝ) * φ x|) 1
  have bB' : ∀ t, |B' t| ≤ 2 * |B t| := fun t => by
    rw [abs_mul, mul_comm]; exact mul_le_mul_of_nonneg_right (bd t (-b) (by linarith) (by linarith)) (abs_nonneg _)
  have gB' : Gd (1 - b) (1 - a) (2 * CB) B' := ⟨by rw [hB']; fun_prop,
    fun t => (bB' t).trans ((mul_le_mul_of_nonneg_left (gB.l t) zero_le_two).trans_eq (mul_assoc _ _ _).symm),
    fun t => (bB' t).trans ((mul_le_mul_of_nonneg_left (gB.r t) zero_le_two).trans_eq (mul_assoc _ _ _).symm)⟩
  have gD := gB'.add (c := 1 - a) gB
  have gV := Gd.ofle (m := 1 - b) (n := 1 - a) (f := Tx (1 - b) ξ) (by
    rw [Tx_Sm]
    exact Sm_cont (C := 1) (iξ _ (by linarith) (by linarith)) (Uf_cont _) fun z => Uf_gd.bdd (by linarith) (by linarith) z)
    (fun t => Tx_left (iξ 2 (by linarith) (by norm_num)) t) (fun t => Tx_right he Ce0 (by linarith) hs t)
  -- recovery
  have recb : ∀ f : ℝ → ℝ, Measurable f → IntegrableOn (fun x => x ^ (1 + b) * f x) (Ioi 0) → ∀ t,
      Nn b 0 (Tx (1 - b) f) t = Gamma (2 - b) * Ex 0 b f t := fun f mf i t => by
    have h := rec_u (b := b) hb b1 mf i t
    rwa [sub_self, zero_mul, exp_zero, one_mul] at h
  have Na : ∀ t, Nn a (a - b) B t = Gamma (2 - a) * (exp (-((1 - a) * t)) * P t) := fun t => by
    have k : exp ((a - b) * t) * exp (-t) = exp (-((1 - a) * t)) * exp (-(b * t)) := by
      rw [← exp_add, ← exp_add]; congr 1; ring
    rw [hB, rec_u a0 a1 p.meas (iφ _ (by linarith) (by linarith)), Ex_eq, trφ, ← mul_assoc (exp _), k, mul_assoc (exp _)]; rfl
  have Nb : ∀ t, Nn b 0 B t = Gamma (2 - b) * (exp (-((1 - a) * t)) * Q t) := fun t => by
    have k : exp (-t) = exp (-((1 - a) * t)) * exp (-(a * t)) := by rw [← exp_add]; congr 1; ring
    rw [hB, recb φ p.meas (iφ _ (by linarith) (by linarith)), Ex_eq, trφ, k, mul_assoc (exp _)]; rfl
  have eqD : ∀ t, B' t + (1 - a) * B t = Q t / Gamma (2 - a) * Nn a (a - b) (fun t => B' t + (1 - a) * B t) t
      + P t / Gamma (2 - b) * Nn b 0 (fun t => B' t + (1 - a) * B t) t := fun t => by
    have h1 := (N_deriv a0 a1 τ0 τ1 m1 n1 gB gB' dB t).unique
      ((((dε t).fun_mul (PQ t).1).const_mul (Gamma (2 - a))).congr_of_eventuallyEq (.of_forall Na))
    have h2 := (N_deriv hb b1 le_rfl one_pos m1 n1 gB gB' dB t).unique
      ((((dε t).fun_mul (PQ t).2.1).const_mul (Gamma (2 - b))).congr_of_eventuallyEq (.of_forall Nb))
    rw [N_lin a0 a1 τ0 τ1 m1 n1 gB' gB, N_lin hb b1 le_rfl one_pos m1 n1 gB' gB, h1, h2, Na, Nb]
    simp only [hB', eB]
    field_simp
    ring
  have eqV : ∀ t, Tx (1 - b) ξ t = Q t / Gamma (2 - a) * Nn a (a - b) (Tx (1 - b) ξ) t
      + P t / Gamma (2 - b) * Nn b 0 (Tx (1 - b) ξ) t := fun t => by
    have s0 := (exp_pos t).le
    have pl := prodlaw (a := a) (b := b) (exp_pos t) p.meas p.nn mξ l
      (lap_int p.meas (iφ _ (by linarith) (by linarith)) s0) (lap_int p.meas (iφ _ (by linarith) (by linarith)) s0)
      (lap_int mξ (iξ _ (by linarith) (by linarith)) s0) (lap_int mξ (iξ _ (by linarith) (by linarith)) s0)
    rw [trφ, trφ] at pl
    have e1 : exp (-(a * t)) * (exp ((a - b) * t) * exp (-t)) = exp ((1 - b - 2) * t) := by
      rw [← exp_add, ← exp_add]; congr 1; ring
    have e2 : exp (-(b * t)) * exp (-t) = exp ((1 - b - 2) * t) := by rw [← exp_add]; congr 1; ring
    have V : Tx (1 - b) ξ t = exp ((1 - b - 2) * t) * ∫ x in Ioi 0, Jf (exp t * x) * ξ x := rfl
    rw [rec_u a0 a1 mξ (iξ _ (by linarith) (by linarith)), recb ξ mξ (iξ _ (by linarith) (by linarith)), Ex_eq, Ex_eq,
      ← mul_assoc (Q t / _), div_mul_cancel₀ _ Ga, ← mul_assoc (P t / _), div_mul_cancel₀ _ Gb, V, pl]
    simp only [hP, hQ, Pp, Qp]
    generalize (∫ x in Ioi 0, (1 - exp (-(exp t * x))) * x ^ a * ξ x) = X
    generalize (∫ x in Ioi 0, (1 - exp (-(exp t * x))) * x ^ b * ξ x) = Y
    linear_combination (-(X * Tr ν b (exp t))) * e1 - Y * Tr ν a (exp t) * e2
  have iB := gB.int m1 n1
  have iB' := gB'.int m1 n1
  have ip : ∀ H : ℝ → ℝ, Continuous H → Integrable H → (∀ t, 0 < H t) → 0 < ∫ t, H t := fun H c i h =>
    integral_pos_of_integrable_nonneg_nonzero (x := 0) c i (fun t => (h t).le) (h 0).ne'
  refine ⟨Tx (1 - b) ξ, fun t => B' t + (1 - a) * B t, ⟨gV.int m1 n1, gD.int m1 n1, ?_⟩,
    ⟨_, 1 / 2 * (∫ x in Ioi 0, x ^ (2:ℝ) * φ x) * (1 + -b - 0 - 0 + (1 - a)), ?_, Tx_lim mξ (iξ 2 (by linarith) (by norm_num)), ?_⟩,
    fun lam => ⟨⟨_, gV.add gD⟩, fun t => ?_, fun T0 => ?_⟩⟩
  · rw [integral_add iB' (iB.const_mul _), integral_eq_zero_of_hasDerivAt_of_integrable dB iB' iB, zero_add, integral_const_mul]
    exact mul_pos n1 (ip B cB iB Bpos)
  · have h := mom_pos W (hm 2 (by norm_num) (by norm_num))
    rw [Mom, dv] at h
    simp only [mul_comm (φ _)] at h
    exact mul_pos (mul_pos (by norm_num) h) (by linarith)
  · exact ((Tx_lim p.meas h2).mul (((tendsto_const_nhds.sub lu).sub lw).add_const (1 - a))).congr fun t => by
      simp only [hB', ← hB]; ring
  · rw [N_lin a0 a1 τ0 τ1 m1 n1 gV gD, N_lin hb b1 le_rfl one_pos m1 n1 gV gD]
    linear_combination eqV t + lam * eqD t
  -- the zero combination: compare the integrals of `s^b` times it
  have T1 : ∀ f t, Tx 1 f t = exp (b * t) * Tx (1 - b) f t := fun f t => by
    simp only [Tx]; rw [← mul_assoc, ← exp_add]; congr 2; ring
  have U1 : Gd 1 1 1 (Uf 1) := by
    have h : Gd 1 (2 - 1) 1 (Uf 1) := Uf_gd
    norm_num at h; exact h
  have line : ∀ f : ℝ → ℝ, Measurable f → IntegrableOn (fun x => x ^ (1:ℝ) * f x) (Ioi 0) →
      Integrable (Tx 1 f) ∧ ∫ t, Tx 1 f t = (∫ z, Uf 1 z) * ∫ x in Ioi 0, x * f x := fun f mf i => by
    simp only [rpow_one] at i
    have e : Tx 1 f = Sm (fun x => x * f x) (Uf 1) := by
      rw [Tx_Sm]; norm_num
    rw [e]
    exact Sm_line (measurable_id.mul mf) i (Uf_cont 1) (U1.int one_pos one_pos) (Uf_nn 1)
  obtain ⟨iH, -⟩ := line φ p.meas (iφ 1 le_rfl (by norm_num))
  obtain ⟨iX, vX⟩ := line ξ mξ (iξ 1 hs (by norm_num))
  rw [z, mul_zero] at vX
  set H : ℝ → ℝ := Tx 1 φ with hH
  have Hpos : ∀ t, 0 < H t := fun t => by rw [hH, T1]; exact mul_pos (exp_pos _) (Bpos t)
  have dH : ∀ t, HasDerivAt H (H t * (1 + 0 - u t - w t)) t := fun t => by
    refine ((((hasDerivAt_id' t).const_mul b).exp.fun_mul (dB t)).congr_of_eventuallyEq (.of_forall (T1 φ))).congr_deriv ?_
    simp only [hH, T1, hB', ← hB]; ring
  have cH : Continuous H := continuous_iff_continuousAt.2 fun t => (dH t).continuousAt
  have iH' : Integrable fun t => H t * (1 + 0 - u t - w t) := by
    refine (iH.const_mul 2).mono' (Continuous.aestronglyMeasurable (by fun_prop)) (.of_forall fun t => ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Hpos t), mul_comm]
    exact mul_le_mul_of_nonneg_right (bd t 0 (by norm_num) zero_le_one) (Hpos t).le
  have I : ∫ t, ((Tx 1 ξ t + lam * (H t * (1 + 0 - u t - w t))) + lam * (1 - a - b) * H t) = 0 := by
    rw [integral_congr_ae (g := fun _ => (0:ℝ)) (.of_forall fun t => ?_), integral_zero]
    have h := T0 t
    simp only [hH, T1, hB', ← hB] at h ⊢
    linear_combination exp (b * t) * h
  have i1 : Integrable fun t => Tx 1 ξ t + lam * (H t * (1 + 0 - u t - w t)) := iX.add (iH'.const_mul lam)
  rw [integral_add i1 (iH.const_mul _), integral_add iX (iH'.const_mul lam), integral_const_mul,
    integral_const_mul, vX, integral_eq_zero_of_hasDerivAt_of_integrable dH iH' iH, mul_zero, add_zero, zero_add, mul_assoc] at I
  have lam0 := (mul_eq_zero.1 I).resolve_right (mul_pos (by linarith) (ip H cH iH Hpos)).ne'
  have V0 : Tx (1 - b) ξ = fun _ => 0 := funext fun t => by have h := T0 t; rwa [lam0, zero_mul, add_zero] at h
  refine vanish (q := b) mξ (iξ _ (by linarith) (by linarith)) fun s s0 => ?_
  have h := recb ξ mξ (iξ _ (by linarith) (by linarith)) (log s)
  rw [V0, Ex_eq, exp_log s0] at h
  simp only [Nn, Ss, Rf, Lf, mul_zero, integral_zero, tsum_zero, add_zero] at h
  exact (mul_eq_zero.1 ((mul_eq_zero.1 h.symm).resolve_left Gb)).resolve_left (exp_pos _).ne'
end
end Smol1
