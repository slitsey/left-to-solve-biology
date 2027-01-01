import Pos.Input2
import Pos.Adm
open MeasureTheory Set Filter Topology Real Bio.smoluchowski_self_similar_uniqueness
namespace Smol1
noncomputable section


/-! ### PRIMITIVE-LEMMA 1 -/
lemma Cg_add {j c : ℝ} {f g : ℝ → ℝ} (F : Cg j f) (G : Cg j g) : Cg j (fun s => f s + c * g s) := by
  have cf := F.c
  have cg := G.c
  refine ⟨by fun_prop, fun t => ?_, fun r t r0 => ?_, fun t => (Cv_lin F G t).1⟩
  · exact ((F.iL t).add ((G.iL t).const_mul c)).congr (.of_forall fun y => by simp only [Pi.add_apply]; ring)
  · exact ((F.iR r t r0).add ((G.iR r t r0).const_mul c)).congr (.of_forall fun y => by simp only [Pi.add_apply]; ring)

theorem prim_input {a b : ℝ} {φ ξ : ℝ → ℝ} (hb : 0 < b) (hab : b < a) (hs : a + b < 1) (p : Pr a b φ) (e : Env a b ξ)
    (l : Lin a b φ ξ) (z : ∫ x in Ioi 0, x * ξ x = 0) : ∃ (Y : ℝ → ℝ) (C : ℝ),
    (∀ t, |Y t| ≤ C * min (exp ((1 - b) * t)) (exp (-((1 - a) * t)))) ∧
    (∀ t, |PrimRHS a b (Pp a b (dens φ)) (Qp a b (dens φ)) Y t| ≤ C * min (exp ((1 - b) * t)) (exp (-((1 - a) * t)))) ∧
    (∀ t, HasDerivAt Y (PrimRHS a b (Pp a b (dens φ)) (Qp a b (dens φ)) Y t) t) ∧
    (Y = 0 → ξ =ᵐ[volume.restrict (Ioi 0)] 0) := by
  have a0 : 0 < a := hb.trans hab
  have a1 : a < 1 := by linarith
  have b1 : b < 1 := by linarith
  obtain ⟨mξ, Ce, he⟩ := e
  have Ce0 : 0 ≤ Ce := by
    have h := (abs_nonneg _).trans (he 1 one_pos)
    rw [one_rpow, mul_one] at h
    exact nonneg_of_mul_nonneg_left h (rpow_pos_of_pos (by norm_num) _)
  have iξ : ∀ q : ℝ, a + b < q → q ≤ 3 → IntegrableOn (fun x => x ^ q * ξ x) (Ioi 0) := fun q h1 h2 =>
    env_int mξ he Ce0 (by linarith) h1 h2
  set ν := dens φ with hν
  have P : WP a b ν := p.wp
  have nnae : ∀ᵐ x ∂(volume.restrict (Ioi (0:ℝ))), 0 ≤ φ x := .of_forall p.nn
  have dv : ∀ f : ℝ → ℝ, ∫ x, f x ∂ν = ∫ x in Ioi 0, φ x * f x := fun f => (int_wd p.meas nnae f).1
  have hm : ∀ q : ℝ, 1 ≤ q → q ≤ 3 → HasMom ν q := fun q h1 h2 => moments_pos hb hab.le hs P h1 h2
  have iφ : ∀ q : ℝ, 1 ≤ q → q ≤ 3 → IntegrableOn (fun x => x ^ q * φ x) (Ioi 0) := fun q h1 h2 =>
    ((int_wd p.meas nnae _).2.1 (hm q h1 h2)).congr (.of_forall fun x => mul_comm _ _)
  have mass : ∫ x in Ioi 0, x * φ x = 1 := by
    have h := p.mass
    unfold Mom at h
    rw [← hν, dv] at h
    simpa only [rpow_one, mul_comm] using h
  set q : ℝ → ℝ → ℝ := fun j t => exp (-t) * Tr ν j (exp t) with hq
  set u := sl a ν with hu
  set w := sl b ν with hw
  have mom : ∀ j, j = a ∨ j = b → 0 < j ∧ j < 1 ∧ b ≤ j ∧ j ≤ a := fun j h => by
    rcases h with h | h <;> subst j
    · exact ⟨a0, a1, hab.le, le_rfl⟩
    · exact ⟨hb, b1, le_rfl, hab.le⟩
  have Ha : a = a ∨ a = b := Or.inl rfl
  have Hb : b = a ∨ b = b := Or.inr rfl
  have trpos : ∀ j, j = a ∨ j = b → ∀ t, 0 < Tr ν j (exp t) := fun j h t => by
    obtain ⟨j0, j1, _, _⟩ := mom j h
    exact ra_tr_pos P (exp_pos t) (hm _ (by linarith) (by linarith))
  have qpos : ∀ j, j = a ∨ j = b → ∀ t, 0 < q j t := fun j h t => mul_pos (exp_pos _) (trpos j h t)
  have dq : ∀ j, j = a ∨ j = b → ∀ t, HasDerivAt (q j) (-(q j t * sl j ν t)) t := fun j h t => by
    obtain ⟨j0, j1, _, _⟩ := mom j h
    have d := (tr_deriv P.pos (exp_pos t) (hm (1 + j) (by linarith) (by linarith))).comp t (hasDerivAt_exp t)
    refine (((hasDerivAt_neg t).exp).mul d).congr_deriv ?_
    have := (trpos j h t).ne'
    simp only [hq, sl, Function.comp_def]
    field_simp
    ring
  have adm' := fun t => adm hb hab hs p t
  have uw : ∀ t, 0 < w t ∧ w t ≤ u t ∧ u t < 1 := fun t => ⟨(adm' t).w0, (adm' t).wu, (adm' t).u1⟩
  have Pe : ∀ t, Pp a b ν t = exp ((1 - b) * t) * q a t := fun t => by
    simp only [Pp, hq]; rw [← mul_assoc, ← exp_add]; congr 2; ring
  have Qe : ∀ t, Qp a b ν t = exp ((1 - a) * t) * q b t := fun t => by
    simp only [Qp, hq]; rw [← mul_assoc, ← exp_add]; congr 2; ring
  have P1 : ∀ t, Pp a b ν t ≤ 1 := fun t => by
    by_contra h
    push Not at h
    have h' := (adm' t).Pw
    have : 1 ≤ (2 * Pp a b ν t) ^ (b / (1 - b)) := one_le_rpow (by linarith) (div_nonneg hb.le (by linarith))
    have := le_mul_of_one_le_right (le_of_lt (one_pos.trans h)) this
    have := (uw t).2.1
    have := (uw t).2.2
    linarith
  set Qm : ℝ := 1 / min (4 ^ a) 2 with hQm
  -- the profile's transforms
  have qT : ∀ j t, Ex 0 j φ t = q j t := fun j t => by
    simp only [Ex, hq, Tr]
    rw [zero_mul, exp_zero, one_mul, dv, ← integral_const_mul]
    refine integral_congr_ae (.of_forall fun x => ?_)
    simp only [exp_neg]; ring
  have Txφ : ∀ e t, Tx e φ t = exp (e * t) * (q a t * q b t) := fun e t => by
    have h := transform_eq P (hm (1 + a) (by linarith) (by linarith)) (hm (1 + b) (by linarith) (by linarith)) (exp_pos t)
    have E : Ef ν (exp t) = ∫ x in Ioi 0, (1 - (1 + exp t * x) * exp (-(exp t * x))) * φ x := by
      rw [Ef, dv]; simp only [mul_comm]
    unfold Tx
    rw [← E, h]
    have k : exp ((e - 2) * t) = exp (e * t) * (exp (-t) * exp (-t)) := by rw [← exp_add, ← exp_add]; congr 1; ring
    simp only [hq]; rw [k]; ring
  set B : ℝ → ℝ := Tx (1 - b) φ with hB
  have Bq : ∀ t, B t = exp ((1 - b) * t) * (q a t * q b t) := fun t => Txφ _ t
  have Bpos : ∀ t, 0 < B t := fun t => by rw [Bq]; exact mul_pos (exp_pos _) (mul_pos (qpos a Ha t) (qpos b Hb t))
  set B' : ℝ → ℝ := fun t => B t * (1 - b - u t - w t) with hB'
  have dB : ∀ t, HasDerivAt B (B' t) t := fun t => by
    have h := (((hasDerivAt_id t).const_mul (1 - b)).exp).mul ((dq a Ha t).mul (dq b Hb t))
    have hh : HasDerivAt B _ t := h.congr_of_eventuallyEq (.of_forall fun s => by simp only [Bq, id, Pi.mul_apply])
    refine hh.congr_deriv ?_
    simp only [hB', Bq, id, Pi.mul_apply, ← hu, ← hw]; ring
  have cB : Continuous B := continuous_iff_continuousAt.2 fun t => (dB t).continuousAt
  have csl : ∀ j, j = a ∨ j = b → Continuous (sl j ν) := fun j h => by
    obtain ⟨j0, j1, _, _⟩ := mom j h
    have ct : Continuous fun t => Tr ν j (exp t) := continuous_iff_continuousAt.2 fun t =>
      ((tr_deriv P.pos (exp_pos t) (hm (1 + j) (by linarith) (by linarith))).comp t (hasDerivAt_exp t)).continuousAt
    have cd : Continuous fun t => Td ν j (exp t) := by
      refine continuous_of_dominated (bound := fun x => x ^ (1 + j))
        (fun t => (by fun_prop : Measurable fun x : ℝ => x ^ (1 + j) * exp (-(exp t * x))).aestronglyMeasurable)
        (fun t => P.pos.mono fun x hx => ?_) (hm (1 + j) (by linarith) (by linarith)) (.of_forall fun x => by fun_prop)
      rw [norm_mul, norm_of_nonneg (rpow_nonneg hx.le _), norm_of_nonneg (exp_pos _).le]
      exact mul_le_of_le_one_right (rpow_nonneg hx.le _)
        (exp_le_one_iff.2 (neg_nonpos.2 (mul_nonneg (exp_pos _).le hx.le)))
    unfold sl
    exact continuous_const.sub ((continuous_exp.mul cd).div ct fun t => (trpos j h t).ne')
  have cu : Continuous u := csl a Ha
  have cw : Continuous w := csl b Hb
  have cB' : Continuous B' := by rw [hB']; fun_prop
  have h2b : IntegrableOn (fun x => x ^ (2:ℝ) * φ x) (Ioi 0) := iφ 2 (by norm_num) (by norm_num)
  have gB : Gd (1 - b) (1 - a) (max (∫ x in Ioi 0, |x ^ (2:ℝ) * φ x|) Qm) B := by
    refine Gd.ofle cB (fun t => Tx_left h2b t) fun t => ?_
    have k : B t = Pp a b ν t * Qp a b ν t * exp (-((1 - a) * t)) := by
      have k : exp ((1 - b) * t) * exp ((1 - a) * t) * exp (-((1 - a) * t)) = exp ((1 - b) * t) := by
        rw [← exp_add, ← exp_add]; congr 1; ring
      rw [Bq, Pe, Qe]
      linear_combination (-(q a t * q b t)) * k
    rw [abs_of_pos (Bpos t), k]
    refine mul_le_mul_of_nonneg_right ?_ (exp_pos _).le
    have h := mul_le_mul (P1 t) (adm' t).Q2 (adm' t).Q0.le zero_le_one
    rwa [one_mul] at h
  have m1 : 0 < 1 - b := by linarith
  have n1 : 0 < 1 - a := by linarith
  set D : ℝ → ℝ := fun t => B' t + (1 - a) * B t with hD
  have bB' : ∀ t, |B' t| ≤ 2 * B t := fun t => by
    obtain ⟨h1, h2, h3⟩ := uw t
    simp only [hB']
    rw [abs_mul, abs_of_pos (Bpos t), mul_comm]
    exact mul_le_mul_of_nonneg_right (abs_le.2 ⟨by linarith, by linarith⟩) (Bpos t).le
  have bD : ∀ t, |D t| ≤ 2 * B t := fun t => by
    obtain ⟨h1, h2, h3⟩ := uw t
    have k : D t = B t * (2 - a - b - u t - w t) := by simp only [hD, hB']; ring
    rw [k, abs_mul, abs_of_pos (Bpos t), mul_comm]
    exact mul_le_mul_of_nonneg_right (abs_le.2 ⟨by linarith, by linarith⟩) (Bpos t).le
  have cD : Continuous D := by rw [hD]; fun_prop
  -- the tangent's transform
  set V : ℝ → ℝ := Tx (1 - b) ξ with hV
  have cV : Continuous V := by
    rw [hV, Tx_Sm]
    exact Sm_cont (C := 1) (iξ _ (by linarith) (by linarith)) (Uf_cont _) fun z => Uf_gd.bdd (by linarith) (by linarith) z
  have gV := Gd.ofle (m := 1 - b) (n := 1 - a) cV (fun t => Tx_left (iξ 2 (by linarith) (by norm_num)) t)
    (fun t => Tx_right he Ce0 (by linarith) hs t)
  have iV := gV.int m1 n1
  have iB := gB.int m1 n1
  have iB' : Integrable B' := (iB.const_mul 2).mono' cB'.aestronglyMeasurable (.of_forall fun t => bB' t)
  have iD : Integrable D := (iB.const_mul 2).mono' cD.aestronglyMeasurable (.of_forall fun t => bD t)
  have intB : 0 < ∫ t, B t := by
    rw [integral_pos_iff_support_of_nonneg (fun t => (Bpos t).le) iB]
    have : Function.support B = univ := eq_univ_of_forall fun t => (Bpos t).ne'
    rw [this]; simp
  set lam := (∫ t, V t) / ((1 - a) * ∫ t, B t) with hlam
  set T : ℝ → ℝ := fun t => V t + (-lam) * D t with hT
  have cT : Continuous T := by rw [hT]; fun_prop
  obtain ⟨CT, gT⟩ : ∃ CT, Gd (1 - b) (1 - a) CT T := by
    refine ⟨_, Gd.ofle (A := max (∫ x in Ioi 0, |x ^ (2:ℝ) * ξ x|) (Ce * ∫ u in Ioi 0, Jf u * u ^ (-1 - (a + b)))
      + |lam| * (2 * max (∫ x in Ioi 0, |x ^ (2:ℝ) * φ x|) Qm)) (B := max (∫ x in Ioi 0, |x ^ (2:ℝ) * ξ x|) (Ce * ∫ u in Ioi 0, Jf u * u ^ (-1 - (a + b)))
      + |lam| * (2 * max (∫ x in Ioi 0, |x ^ (2:ℝ) * φ x|) Qm)) cT (fun t => ?_) (fun t => ?_)⟩
    all_goals
      simp only [hT]
      refine (abs_add_le _ _).trans ?_
      rw [add_mul, abs_mul, abs_neg, mul_assoc |lam|, mul_assoc 2]
      refine add_le_add ?_ (mul_le_mul_of_nonneg_left ((bD t).trans (mul_le_mul_of_nonneg_left ?_ zero_le_two)) (abs_nonneg _))
    · exact gV.l t
    · exact (le_abs_self _).trans (gB.l t)
    · exact gV.r t
    · exact (le_abs_self _).trans (gB.r t)
  have iT := gT.int m1 n1
  have T0 : ∫ t, T t = 0 := by
    have B'0 : ∫ t, B' t = 0 := integral_eq_zero_of_hasDerivAt_of_integrable dB iB' iB
    have D0 : ∫ t, D t = (1 - a) * ∫ t, B t := by
      simp only [hD]
      rw [integral_add iB' (iB.const_mul _), B'0, zero_add, integral_const_mul]
    simp only [hT]
    rw [integral_add iV (iD.const_mul _), integral_const_mul, D0, hlam]
    have := intB.ne'
    have := n1.ne'
    field_simp
    ring
  -- the primitive
  set Y : ℝ → ℝ := Rf 0 T with hY
  have Ye : ∀ t, Y t = ∫ y in Ioi t, T y := fun t => by
    simp only [hY, Rf, zero_mul, neg_zero, exp_zero, one_mul]; exact int_shift T t
  have dY : ∀ t, HasDerivAt Y (-(T t)) t := fun t => by
    have e : Y = fun t => (∫ y in Ioi 0, T y) - ∫ y in (0:ℝ)..t, T y := by
      funext s
      rw [Ye, ← intervalIntegral.integral_interval_add_Ioi (a := 0) (b := s) iT.integrableOn iT.integrableOn]
      ring
    rw [e]
    exact (intervalIntegral.integral_hasDerivAt_right (cT.intervalIntegrable _ _)
      cT.aestronglyMeasurable.stronglyMeasurableAtFilter cT.continuousAt).const_sub _
  have CT0 := gT.C0
  set CC := CT / (1 - b) + CT / (1 - a) + CT with hCC
  have c1 : 0 ≤ CT / (1 - b) := div_nonneg CT0 m1.le
  have c2 : 0 ≤ CT / (1 - a) := div_nonneg CT0 n1.le
  have CC0 : 0 ≤ CC := by linarith
  have both : ∀ x t : ℝ, x ≤ CC * exp ((1 - b) * t) → x ≤ CC * exp (-((1 - a) * t)) →
      x ≤ CC * min (exp ((1 - b) * t)) (exp (-((1 - a) * t))) := fun x t h1 h2 => by
    rw [mul_min_of_nonneg _ _ CC0]; exact le_min h1 h2
  have Yb : ∀ t, |Y t| ≤ CC * min (exp ((1 - b) * t)) (exp (-((1 - a) * t))) := fun t => by
    refine both _ t ?_ ?_
    · have s := intervalIntegral.integral_Iic_add_Ioi (b := t) iT.integrableOn iT.integrableOn
      rw [T0, ← Ye] at s
      rw [show Y t = -∫ y in Iic t, T y by linarith, abs_neg, ← Real.norm_eq_abs]
      refine (norm_integral_le_of_norm_le ((integrableOn_exp_mul_Iic m1 t).const_mul CT) (.of_forall fun y => gT.l y)).trans ?_
      rw [integral_const_mul, integral_exp_mul_Iic m1, ← mul_div_assoc, mul_div_right_comm]
      exact mul_le_mul_of_nonneg_right (by linarith) (exp_pos _).le
    · have n2 : -(1 - a) < 0 := by linarith
      rw [Ye, ← Real.norm_eq_abs]
      refine (norm_integral_le_of_norm_le ((integrableOn_exp_mul_Ioi n2 t).const_mul CT)
        (.of_forall fun y => by rw [neg_mul]; exact gT.r y)).trans ?_
      rw [integral_const_mul, integral_exp_mul_Ioi n2, neg_div_neg_eq, neg_mul, ← mul_div_assoc, mul_div_right_comm]
      exact mul_le_mul_of_nonneg_right (by linarith) (exp_pos _).le
  have Tb : ∀ t, |T t| ≤ CC * min (exp ((1 - b) * t)) (exp (-((1 - a) * t))) := fun t =>
    both _ t ((gT.l t).trans (mul_le_mul_of_nonneg_right (by linarith) (exp_pos _).le))
      ((gT.r t).trans (mul_le_mul_of_nonneg_right (by linarith) (exp_pos _).le))
  -- recovery for the combination
  set E : ℝ → ℝ → ℝ := fun j t => Ex 0 j ξ t + (-lam) * (-(q j t * sl j ν t) + (1 - a - b + j) * q j t) with hE
  have hrec : ∀ j, j = a ∨ j = b → ∀ t,
      Summable (fun k : ℕ => hc j (k + 1) * Rf (k + 1) (fun s => exp (-((j - b) * s)) * T s) t) ∧
      Gamma (2 - j) * E j t = Cv j (fun s => exp (-((j - b) * s)) * T s) t := by
    intro j h t
    obtain ⟨j0, j1, bj, ja⟩ := mom j h
    set τ := j - b with hτ
    set Bj : ℝ → ℝ := fun s => exp (-(τ * s)) * B s with hBj
    have Bje : Tx (1 - j) φ = Bj := by
      funext s
      simp only [hBj, Txφ, Bq]
      rw [← mul_assoc (exp (-(τ * s))), ← exp_add]; congr 2; rw [hτ]; ring
    have Vje : Tx (1 - j) ξ = fun s => exp (-(τ * s)) * V s := by
      funext s
      simp only [hV, Tx]
      rw [← mul_assoc, ← exp_add]; congr 2; rw [hτ]; ring
    have m2 : 0 < 1 - b - τ := by rw [hτ]; linarith
    have n2 : 0 < 1 - a + τ := by rw [hτ]; linarith
    have recφ := fun s => recovery j0 j1 p.meas (iφ (1 + j) (by linarith) (by linarith)) s
    have recξ := fun s => recovery j0 j1 mξ (iξ (1 + j) (by linarith) (by linarith)) s
    simp only [Bje, qT] at recφ
    simp only [Vje] at recξ
    have F1 : Cg j Bj := (gB.tilt (τ := τ)).cg m2 n2 fun s => (recφ s).1
    have F2 : Cg j (fun s => exp (-(τ * s)) * V s) := (gV.tilt (τ := τ)).cg m2 n2 fun s => (recξ s).1
    set Bj' : ℝ → ℝ := fun s => Bj s * (1 - j - u s - w s) with hBj'
    have dBj : ∀ s, HasDerivAt Bj (Bj' s) s := fun s => by
      refine ((((hasDerivAt_id s).const_mul τ).neg.exp).mul (dB s)).congr_deriv ?_
      simp only [hBj', hBj, hB', id, Pi.neg_apply, hτ]; ring
    have cBj := F1.c
    have cBj' : Continuous Bj' := by rw [hBj']; fun_prop
    have bBj : ∀ s, |Bj' s| ≤ 2 * Bj s := fun s => by
      obtain ⟨h1, h2, h3⟩ := uw s
      have pos : 0 < Bj s := mul_pos (exp_pos _) (Bpos s)
      simp only [hBj']
      rw [abs_mul, abs_of_pos pos, mul_comm]
      exact mul_le_mul_of_nonneg_right (abs_le.2 ⟨by linarith, by linarith⟩) pos.le
    obtain ⟨F3, d3⟩ := Cv_deriv j0 j1 F1 cBj' dBj bBj
    have C1 : ∀ s, Cv j Bj s = Gamma (2 - j) * q j s := fun s => by
      unfold Cv; exact (recφ s).2.symm
    have C3 : Cv j Bj' t = Gamma (2 - j) * -(q j t * sl j ν t) :=
      (d3 t).unique (((dq j h t).const_mul (Gamma (2 - j))).congr_of_eventuallyEq (.of_forall C1))
    have C2 : Cv j (fun s => exp (-(τ * s)) * V s) t = Gamma (2 - j) * Ex 0 j ξ t := by
      unfold Cv; exact (recξ t).2.symm
    have F4 := Cg_add (c := 1 - a + τ) F3 F1
    have split : (fun s => exp (-(τ * s)) * T s)
        = fun s => exp (-(τ * s)) * V s + (-lam) * (Bj' s + (1 - a + τ) * Bj s) := by
      funext s
      simp only [hT, hD, hB', hBj', hBj, hτ]; ring
    rw [split]
    refine ⟨(Cv_lin F2 F4 t).1, ?_⟩
    rw [(Cv_lin F2 F4 t).2, (Cv_lin F3 F1 t).2, C1, C2, C3]
    simp only [hE, hτ]; ring
  have bT : ∀ t, |T t| ≤ CT := fun t => gT.bdd m1 n1 t
  have bY : ∀ t, |Y t| ≤ CC := fun t => by
    refine (Yb t).trans (mul_le_of_le_one_right CC0 ?_)
    rcases le_total t 0 with h | h
    · exact (min_le_left _ _).trans (exp_le_one_iff.2 (mul_nonpos_of_nonneg_of_nonpos m1.le h))
    · exact (min_le_right _ _).trans (exp_le_one_iff.2 (neg_nonpos.2 (mul_nonneg n1.le h)))
  have pR : ∀ r, 0 < r → ∀ t, Rf r T t = Y t - r * Rf r Y t := fun r r0 t => by
    have h := parts (σ := 1) cT bT bY dY r0 t
    simpa only [one_mul, Rf] using h
  have pL : ∀ r, 0 < r → ∀ t, Lf r T t = r * Lf r Y t - Y t := fun r r0 t => by
    have h := parts (σ := -1) cT bT bY dY r0 t
    simp only [neg_one_mul, ← sub_eq_add_neg] at h
    unfold Lf; linarith
  have br : ∀ j, j = a ∨ j = b → ∀ t,
      (1 - j ^ 2 - j) * Y t + j * (1 - (j - b)) * Lf (1 - (j - b)) Y t - (1 - j ^ 2) * (j - b) * Rf (j - b) Y t
        + ∑' i : ℕ, hc j (i + 1) * (Y t - (i + 1 + (j - b)) * Rf (i + 1 + (j - b)) Y t)
      = exp ((j - b) * t) * (Gamma (2 - j) * E j t) := by
    intro j h t
    obtain ⟨j0, j1, bj, ja⟩ := mom j h
    set τ := j - b with hτ
    have τ0 : 0 ≤ τ := by rw [hτ]; linarith
    have r0 : 0 < 1 - τ := by rw [hτ]; linarith
    have eL : exp (τ * t) * Lf 1 (fun s => exp (-(τ * s)) * T s) t = Lf (1 - τ) T t := by
      unfold Lf
      rw [← integral_const_mul]
      refine integral_congr_ae (.of_forall fun y => ?_)
      have k : exp (τ * t) * (exp (-(1 * y)) * exp (-(τ * (t - y)))) = exp (-((1 - τ) * y)) := by
        rw [← exp_add, ← exp_add]; congr 1; ring
      simp only; rw [← k]; ring
    have eR : ∀ r, exp (τ * t) * Rf r (fun s => exp (-(τ * s)) * T s) t = Rf (r + τ) T t := fun r => by
      unfold Rf
      rw [← integral_const_mul]
      refine integral_congr_ae (.of_forall fun y => ?_)
      have k : exp (τ * t) * (exp (-(r * y)) * exp (-(τ * (t + y)))) = exp (-((r + τ) * y)) := by
        rw [← exp_add, ← exp_add]; congr 1; ring
      simp only; rw [← k]; ring
    have R0 : Rf τ T t = Y t - τ * Rf τ Y t := by
      rcases τ0.lt_or_eq with h0 | h0
      · exact pR τ h0 t
      · rw [← h0, zero_mul, sub_zero, hY]
    have ser : ∑' i : ℕ, hc j (i + 1) * (Y t - (i + 1 + τ) * Rf (i + 1 + τ) Y t)
        = exp (τ * t) * ∑' i : ℕ, hc j (i + 1) * Rf (i + 1) (fun s => exp (-(τ * s)) * T s) t := by
      rw [← tsum_mul_left]
      refine tsum_congr fun i => ?_
      rw [← pR _ (by positivity) t, ← eR]; ring
    have R00 := eR 0
    rw [zero_add, R0] at R00
    have L0 := eL.trans (pL _ r0 t)
    rw [ser, (hrec j h t).2]
    unfold Cv
    linear_combination (-j) * L0 - (1 - j ^ 2) * R00
  have prod : ∀ t, Qp a b ν t * (exp ((a - b) * t) * E a t) + Pp a b ν t * E b t = T t := fun t => by
    have s0 := exp_pos t
    have ints : ∀ (j : ℝ) (f : ℝ → ℝ), Measurable f → IntegrableOn (fun x => x ^ (1 + j) * f x) (Ioi 0) → 0 ≤ j →
        IntegrableOn (fun x => (1 - exp (-(exp t * x))) * x ^ j * f x) (Ioi 0) := fun j f mf i j0 => by
      refine (i.norm.const_mul (exp t)).mono' (Measurable.aestronglyMeasurable (by fun_prop))
        (ae_restrict_of_forall_mem measurableSet_Ioi fun x (hx : 0 < x) => ?_)
      have k0' : 0 ≤ 1 - exp (-(exp t * x)) := sub_nonneg.2 (exp_le_one_iff.2 (neg_nonpos.2 (mul_pos s0 hx).le))
      have k1' : 1 - exp (-(exp t * x)) ≤ exp t * x := by linarith [add_one_le_exp (-(exp t * x))]
      rw [norm_mul, norm_mul, norm_mul, norm_of_nonneg k0', norm_of_nonneg (rpow_nonneg hx.le _),
        norm_of_nonneg (rpow_nonneg hx.le _), add_comm 1 j, rpow_add_one hx.ne']
      refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right k1' (rpow_nonneg hx.le _)) (norm_nonneg _)).trans_eq ?_
      ring
    have pl := prodlaw (a := a) (b := b) s0 p.meas p.nn mξ l
      (ints a φ p.meas (iφ _ (by linarith) (by linarith)) a0.le) (ints b φ p.meas (iφ _ (by linarith) (by linarith)) hb.le)
      (ints a ξ mξ (iξ _ (by linarith) (by linarith)) a0.le) (ints b ξ mξ (iξ _ (by linarith) (by linarith)) hb.le)
    have ex : ∀ j, Ex 0 j ξ t = exp (-t) * ∫ x in Ioi 0, (1 - exp (-(exp t * x))) * x ^ j * ξ x := fun j => by
      unfold Ex
      rw [zero_mul, exp_zero, one_mul, ← integral_const_mul]
      refine integral_congr_ae (.of_forall fun x => ?_)
      simp only [exp_neg]; ring
    have qi : ∀ j, q j t = exp (-t) * ∫ x in Ioi 0, (1 - exp (-(exp t * x))) * x ^ j * φ x := fun j => by
      simp only [hq, Tr]
      rw [dv]
      congr 1
      exact integral_congr_ae (.of_forall fun x => by simp only; ring)
    have Vq : V t = exp ((1 - b) * t) * (q b t * Ex 0 a ξ t + q a t * Ex 0 b ξ t) := by
      have k : exp ((1 - b - 2) * t) = exp ((1 - b) * t) * (exp (-t) * exp (-t)) := by rw [← exp_add, ← exp_add]; congr 1; ring
      simp only [hV, Tx]
      change exp ((1 - b - 2) * t) * (∫ x in Ioi 0, Jf (exp t * x) * ξ x) = _
      rw [pl, ex a, ex b, qi a, qi b, k]; ring
    have Qd : Qp a b ν t * exp ((a - b) * t) = exp ((1 - b) * t) * q b t := by
      have k : exp ((1 - a) * t) * exp ((a - b) * t) = exp ((1 - b) * t) := by rw [← exp_add]; congr 1; ring
      rw [Qe, ← k]; ring
    rw [← mul_assoc, Qd, Pe]
    simp only [hE, hT, hD, hB', Vq, Bq, ← hu, ← hw]
    ring
  have G : ∀ j, j = a ∨ j = b → Gamma (2 - j) ≠ 0 := fun j h => (Gamma_pos_of_pos (by linarith [(mom j h).2.1])).ne'
  have prim : ∀ t, PrimRHS a b (Pp a b ν) (Qp a b ν) Y t = -(T t) := fun t => by
    have ha := br a Ha t
    have hb' := br b Hb t
    simp only [sub_self, sub_zero, add_zero, mul_one, mul_zero, zero_mul] at hb'
    unfold PrimRHS
    rw [ha, hb', ← prod t]
    have i1 : (Gamma (2 - a))⁻¹ * Gamma (2 - a) = 1 := inv_mul_cancel₀ (G a Ha)
    have i2 : (Gamma (2 - b))⁻¹ * Gamma (2 - b) = 1 := inv_mul_cancel₀ (G b Hb)
    try rw [exp_zero]
    linear_combination (-(Qp a b ν t * exp ((a - b) * t) * E a t)) * i1 + (-(Pp a b ν t * E b t)) * i2
  refine ⟨Y, CC, Yb, fun t => ?_, fun t => ?_, fun Y0 => ?_⟩
  · rw [prim, abs_neg]; exact Tb t
  · rw [prim]; exact dY t
  have Tz : ∀ t, T t = 0 := fun t => by
    have h : HasDerivAt Y 0 t := by rw [Y0]; exact hasDerivAt_const t (0:ℝ)
    exact neg_eq_zero.1 ((dY t).unique h)
  have lam0 : lam = 0 := by
    set H : ℝ → ℝ := Tx 1 φ with hH
    have HB : ∀ t, H t = exp (b * t) * B t := fun t => by
      simp only [hH, Txφ, Bq]; rw [← mul_assoc (exp (b * t)), ← exp_add]; congr 2; ring
    have dH : ∀ t, HasDerivAt H (H t * (1 - u t - w t)) t := fun t => by
      have h := (((hasDerivAt_id t).const_mul b).exp).mul (dB t)
      have hh : HasDerivAt H _ t := h.congr_of_eventuallyEq (.of_forall fun s => by simp only [HB, id, Pi.mul_apply])
      refine hh.congr_deriv ?_
      simp only [HB, hB', id]; ring
    have U1 : Gd 1 1 1 (Uf 1) := by
      have h : Gd 1 (2 - 1) 1 (Uf 1) := Uf_gd
      norm_num at h; exact h
    have iU := U1.int one_pos one_pos
    have K : 0 < ∫ z, Uf 1 z := by
      refine integral_pos_of_integrable_nonneg_nonzero (x := 0) (Uf_cont 1) iU (Uf_nn 1) ?_
      have : 0 < Jf 1 := by
        unfold Jf
        have h := add_one_lt_exp (one_ne_zero (α := ℝ))
        rw [exp_neg, sub_pos, ← div_eq_mul_inv, div_lt_one (exp_pos _)]; linarith
      unfold Uf; rw [mul_zero, exp_zero, one_mul]; exact this.ne'
    have line : ∀ f : ℝ → ℝ, Measurable f → IntegrableOn (fun x => x * f x) (Ioi 0) →
        Integrable (Tx 1 f) ∧ ∫ t, Tx 1 f t = (∫ z, Uf 1 z) * ∫ x in Ioi 0, x * f x := fun f mf i => by
      have e : Tx 1 f = Sm (fun x => x * f x) (Uf 1) := by
        rw [Tx_Sm]; norm_num
      rw [e]
      exact Sm_line (measurable_id.mul mf) i (Uf_cont 1) iU (Uf_nn 1)
    have x1 : ∀ f : ℝ → ℝ, IntegrableOn (fun x => x ^ (1:ℝ) * f x) (Ioi 0) → IntegrableOn (fun x => x * f x) (Ioi 0) :=
      fun f i => by simpa only [rpow_one] using i
    obtain ⟨iH, vH⟩ := line φ p.meas (x1 φ (iφ 1 le_rfl (by norm_num)))
    obtain ⟨iW, vW⟩ := line ξ mξ (x1 ξ (iξ 1 hs (by norm_num)))
    rw [mass, mul_one] at vH
    rw [z, mul_zero] at vW
    have Hpos : ∀ t, 0 < H t := fun t => by rw [HB]; exact mul_pos (exp_pos _) (Bpos t)
    have cH : Continuous H := continuous_iff_continuousAt.2 fun t => (dH t).continuousAt
    have iH' : Integrable (fun t => H t * (1 - u t - w t)) := by
      refine (iH.const_mul 2).mono' (Continuous.aestronglyMeasurable (by fun_prop)) (.of_forall fun t => ?_)
      obtain ⟨h1, h2, h3⟩ := uw t
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Hpos t), mul_comm]
      exact mul_le_mul_of_nonneg_right (abs_le.2 ⟨by linarith, by linarith⟩) (Hpos t).le
    have zero : ∫ t, H t * (1 - u t - w t) = 0 := integral_eq_zero_of_hasDerivAt_of_integrable dH iH' iH
    have W : ∀ t, lam * (H t * (1 - u t - w t)) = Tx 1 ξ t - lam * (1 - a - b) * H t := fun t => by
      have h := Tz t
      simp only [hT, hD, hB'] at h
      have e : Tx 1 ξ t = exp (b * t) * V t := by
        simp only [hV, Tx]; rw [← mul_assoc, ← exp_add]; congr 2; ring
      rw [e, HB]
      linear_combination (-(exp (b * t))) * h
    have I := integral_congr_ae (μ := volume) (.of_forall W)
    rw [integral_const_mul, zero, mul_zero, integral_sub iW (iH.const_mul _), integral_const_mul, vW, vH, zero_sub] at I
    have h : lam * ((1 - a - b) * ∫ z, Uf 1 z) = 0 := by linear_combination I
    exact (mul_eq_zero.1 h).resolve_right (mul_pos (by linarith) K).ne'
  have Exb : ∀ t, Ex 0 b ξ t = 0 := fun t => by
    have h := br b Hb t
    have Y1 : ∀ r, Rf r Y t = 0 ∧ Lf r Y t = 0 := fun r => by simp [Rf, Lf, Y0]
    have Y2 : Y t = 0 := by rw [Y0]; rfl
    simp only [Y1, Y2, mul_zero, sub_self, tsum_zero, add_zero, zero_mul, exp_zero, one_mul] at h
    have h' := (mul_eq_zero.1 h.symm).resolve_left (G b Hb)
    simpa only [hE, lam0, neg_zero, zero_mul, add_zero] using h'
  -- Laplace uniqueness
  set fp : ℝ → ℝ := fun x => max (ξ x) 0 with hfp
  set fm : ℝ → ℝ := fun x => max (-ξ x) 0 with hfm
  have mp : Measurable fp := mξ.max measurable_const
  have mm : Measurable fm := mξ.neg.max measurable_const
  have dom : ∀ f g : ℝ → ℝ, Measurable f → (∀ x, 0 ≤ f x) → (∀ x, f x ≤ |ξ x|) → Measurable g → IntegrableOn (fun x => g x * ξ x) (Ioi 0) →
      (∀ x, 0 < x → 0 ≤ g x) → IntegrableOn (fun x => f x * g x) (Ioi 0) := fun f g mf f0 fle mg i g0' => by
    refine i.norm.mono' (mf.mul mg).aestronglyMeasurable (ae_restrict_of_forall_mem measurableSet_Ioi fun x (hx : 0 < x) => ?_)
    rw [norm_mul, norm_mul, norm_of_nonneg (f0 x), norm_of_nonneg (g0' x hx), Real.norm_eq_abs, mul_comm]
    exact mul_le_mul_of_nonneg_left (fle x) (g0' x hx)
  have fp0 : ∀ x, 0 ≤ fp x := fun x => le_max_right _ _
  have fm0 : ∀ x, 0 ≤ fm x := fun x => le_max_right _ _
  have fple : ∀ x, fp x ≤ |ξ x| := fun x => max_le (le_abs_self _) (abs_nonneg _)
  have fmle : ∀ x, fm x ≤ |ξ x| := fun x => max_le (neg_le_abs _) (abs_nonneg _)
  have dpos : ∀ f : ℝ → ℝ, ∀ᵐ x ∂dens f, 0 < x := fun f =>
    (withDensity_absolutelyContinuous _ _).ae_le (ae_restrict_mem measurableSet_Ioi)
  have sf : ∀ f : ℝ → ℝ, SigmaFinite (dens f) := fun f => by unfold dens; infer_instance
  have hmom : ∀ f : ℝ → ℝ, Measurable f → (∀ x, 0 ≤ f x) → (∀ x, f x ≤ |ξ x|) → HasMom (dens f) (1 + b) := fun f mf f0 fle =>
    (int_wd mf (.of_forall f0) _).2.2 (dom f _ mf f0 fle (by fun_prop) (iξ _ (by linarith) (by linarith))
      fun x hx => rpow_nonneg hx.le _)
  have trd : ∀ f : ℝ → ℝ, Measurable f → (∀ x, 0 ≤ f x) → ∀ s, Tr (dens f) b s
      = ∫ x in Ioi 0, f x * ((1 - exp (-(s * x))) * x ^ b) := fun f mf f0 s => (int_wd mf (.of_forall f0) _).1
  have := sf fp
  have := sf fm
  have μν : dens fp = dens fm := by
    refine tr_injective (q := b) (dpos fp) (dpos fm) (hmom fp mp fp0 fple) (hmom fm mm fm0 fmle) fun s s0 => ?_
    rw [trd fp mp fp0, trd fm mm fm0, ← sub_eq_zero]
    have ig : IntegrableOn (fun x => ((1 - exp (-(s * x))) * x ^ b) * ξ x) (Ioi 0) := by
      refine ((iξ (1 + b) (by linarith) (by linarith)).norm.const_mul s).mono' (Measurable.aestronglyMeasurable (by fun_prop))
        (ae_restrict_of_forall_mem measurableSet_Ioi fun x (hx : 0 < x) => ?_)
      have k0' : 0 ≤ 1 - exp (-(s * x)) := sub_nonneg.2 (exp_le_one_iff.2 (neg_nonpos.2 (mul_pos s0 hx).le))
      have k1' : 1 - exp (-(s * x)) ≤ s * x := by linarith [add_one_le_exp (-(s * x))]
      rw [norm_mul, norm_mul, norm_mul, norm_of_nonneg k0', norm_of_nonneg (rpow_nonneg hx.le _),
        norm_of_nonneg (rpow_nonneg hx.le _), add_comm 1 b, rpow_add_one hx.ne']
      refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right k1' (rpow_nonneg hx.le _)) (norm_nonneg _)).trans_eq ?_
      ring
    have g0' : ∀ x : ℝ, 0 < x → 0 ≤ (1 - exp (-(s * x))) * x ^ b := fun x hx => mul_nonneg
      (sub_nonneg.2 (exp_le_one_iff.2 (neg_nonpos.2 (mul_pos s0 hx).le))) (rpow_nonneg hx.le _)
    rw [← integral_sub (dom fp _ mp fp0 fple (by fun_prop) ig g0') (dom fm _ mm fm0 fmle (by fun_prop) ig g0')]
    have h := Exb (log s)
    unfold Ex at h
    rw [zero_mul, exp_zero, one_mul, exp_log s0] at h
    have h2 : ∫ x in Ioi 0, (fp x * ((1 - exp (-(s * x))) * x ^ b) - fm x * ((1 - exp (-(s * x))) * x ^ b))
        = s * ∫ x in Ioi 0, (1 - exp (-(s * x))) / s * x ^ b * ξ x := by
      rw [← integral_const_mul]
      refine integral_congr_ae (.of_forall fun x => ?_)
      have k : fp x - fm x = ξ x := by
        simp only [hfp, hfm]; rcases le_total (ξ x) 0 with h | h
        · rw [max_eq_right h, max_eq_left (neg_nonneg.2 h)]; ring
        · rw [max_eq_left h, max_eq_right (neg_nonpos.2 h)]; ring
      simp only
      rw [← sub_mul, k]
      have := s0.ne'
      field_simp
    rw [h2, h, mul_zero]
  have ae := (withDensity_eq_iff_of_sigmaFinite (μ := volume.restrict (Ioi (0:ℝ)))
    mp.ennreal_ofReal.aemeasurable mm.ennreal_ofReal.aemeasurable).1 μν
  refine ae.mono fun x hx => ?_
  have h := (ENNReal.ofReal_eq_ofReal_iff (fp0 x) (fm0 x)).1 hx
  simp only [hfp, hfm] at h
  simp only [Pi.zero_apply]
  rcases le_total (ξ x) 0 with k | k
  · rw [max_eq_right k, max_eq_left (neg_nonneg.2 k)] at h; linarith
  · rw [max_eq_left k, max_eq_right (neg_nonpos.2 k)] at h; linarith

end
end Smol1
