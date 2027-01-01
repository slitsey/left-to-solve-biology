import Pos.Pass8

namespace Smol1
open Real MeasureTheory Set

lemma ps_dw {a b : ℝ} {φ : ℝ → ℝ} (hb : 0 < b) (hab : b < a) (hs : a + b < 1) (p : Pr a b φ) (t : ℝ) :
    ∃ d, HasDerivAt (sl b (dens φ)) d t ∧ d ≤ sl b (dens φ) t * (1 - sl b (dens φ) t) ∧
      0 < sl b (dens φ) t ∧ sl b (dens φ) t < 1 := by
  have H := adm hb hab hs p t
  exact ⟨_, (ps_du hb hab hs p t).2, (ps_J hb hab hs p t).2, H.w0, lt_of_le_of_lt H.wu H.u1⟩

lemma ps_anti {f f' : ℝ → ℝ} (d : ∀ x, HasDerivAt f (f' x) x) {t : ℝ} (h : ∀ x ≤ t, f' x ≤ 0) {x y : ℝ}
    (xy : x ≤ y) (yt : y ≤ t) : f y ≤ f x := by
  have m : AntitoneOn f (Iic t) :=
    antitoneOn_of_hasDerivWithinAt_nonpos (f' := f') (convex_Iic t)
      (fun z _ => (d z).continuousAt.continuousWithinAt) (fun z _ => (d z).hasDerivWithinAt)
      (fun z hz => by rw [interior_Iic] at hz; exact h z (le_of_lt hz))
  exact m (xy.trans yt) yt xy

/-- FE: `w(t-L) ≥ w e^{-L}/(1-(1-e^{-L})w)`, and `w(t-L) ≥ w e^{-L}`. -/
theorem ps_logistic {a b L : ℝ} {φ : ℝ → ℝ} (hb : 0 < b) (hab : b < a) (hs : a + b < 1) (p : Pr a b φ) (t : ℝ)
    (L0 : 0 ≤ L) :
    let w := sl b (dens φ) t
    w * exp (-L) / (1 - (1 - exp (-L)) * w) ≤ sl b (dens φ) (t - L) ∧ w * exp (-L) ≤ sl b (dens φ) (t - L) := by
  intro w
  set f := sl b (dens φ) with hf
  have D : ∀ x, ∃ d, HasDerivAt f d x ∧ d ≤ f x * (1 - f x) ∧ 0 < f x ∧ f x < 1 := ps_dw hb hab hs p
  choose d hd hle h0 h1 using D
  have q : ∀ x, 0 < 1 - f x := fun x => sub_pos.2 (h1 x)
  have r : ∀ x, HasDerivAt (fun x => exp (-x) * (f x / (1 - f x))) (exp (-x) * (d x / (1 - f x) ^ 2 - f x / (1 - f x))) x := by
    intro x
    refine ((hasDerivAt_neg x).exp.mul ((hd x).div ((hd x).const_sub 1) (q x).ne')).congr_deriv ?_
    have := (q x).ne'
    simp only [Pi.div_apply]; field_simp; ring
  have r' : ∀ x, exp (-x) * (d x / (1 - f x) ^ 2 - f x / (1 - f x)) ≤ 0 := fun x => by
    refine mul_nonpos_of_nonneg_of_nonpos (exp_pos _).le (sub_nonpos.2 ?_)
    have qx := q x
    have e : f x / (1 - f x) = f x * (1 - f x) / (1 - f x) ^ 2 := by field_simp
    rw [e]; exact div_le_div_of_nonneg_right (hle x) (sq_nonneg _)
  have key := ps_anti r (t := t) (fun x _ => r' x) (show t - L ≤ t by linarith) le_rfl
  have ee : exp (-(t - L)) = exp (-t) * exp L := by rw [← exp_add]; ring_nf
  rw [ee, mul_assoc] at key
  have k := le_of_mul_le_mul_left key (exp_pos _)
  have eL : exp L * exp (-L) = 1 := by rw [← exp_add, add_neg_cancel, exp_zero]
  have E0 := exp_pos (-L)
  have E1 : exp (-L) ≤ 1 := exp_le_one_iff.2 (by linarith)
  have w0 : 0 < w := h0 t
  have w1 : 0 < 1 - w := q t
  have z0 : 0 < f (t - L) := h0 _
  have z1 := q (t - L)
  have k2 := mul_le_mul_of_nonneg_left k E0.le
  rw [← mul_assoc, mul_comm (exp (-L)) (exp L), eL, one_mul] at k2
  change exp (-L) * (w / (1 - w)) ≤ f (t - L) / (1 - f (t - L)) at k2
  rw [mul_div_assoc', div_le_div_iff₀ w1 z1] at k2
  have D0 : 0 < 1 - (1 - exp (-L)) * w := by
    have := mul_le_mul_of_nonneg_right (show 1 - exp (-L) ≤ 1 by linarith) w0.le
    linarith
  have A : w * exp (-L) / (1 - (1 - exp (-L)) * w) ≤ f (t - L) := by
    rw [div_le_iff₀ D0]; linarith
  refine ⟨A, le_trans ?_ A⟩
  rw [le_div_iff₀ D0]
  have : 0 ≤ (1 - exp (-L)) * w := mul_nonneg (by linarith) w0.le
  have := mul_le_of_le_one_right (mul_nonneg w0.le E0.le) (show 1 - (1 - exp (-L)) * w ≤ 1 by linarith)
  linarith

lemma ps_dlogq {a b : ℝ} {φ : ℝ → ℝ} (hb : 0 < b) (hab : b < a) (hs : a + b < 1) (p : Pr a b φ) (x : ℝ) :
    HasDerivAt (fun x => log (Qp a b (dens φ) x) - (1 - a) * x) (-sl b (dens φ) x) x := by
  have H := adm hb hab hs p x
  refine (((PQ_deriv hb hab hs p x).2.1.log H.Q0.ne').sub ((hasDerivAt_id x).const_mul (1 - a))).congr_deriv ?_
  rw [mul_div_cancel_left₀ _ H.Q0.ne']; ring

/-- FE: `q(t-L) ≥ q e^{-nL}/(1-(1-e^{-L})W)` for any `W ≤ w` (`n = 1-a`). -/
theorem ps_qback {a b L W : ℝ} {φ : ℝ → ℝ} (hb : 0 < b) (hab : b < a) (hs : a + b < 1) (p : Pr a b φ) (t : ℝ)
    (L0 : 0 ≤ L) (W0 : 0 ≤ W) (Ww : W ≤ sl b (dens φ) t) :
    Qp a b (dens φ) t * exp (-((1 - a) * L)) / (1 - (1 - exp (-L)) * W) ≤ Qp a b (dens φ) (t - L) := by
  set w := sl b (dens φ) t with hw
  have H := adm hb hab hs p t
  have w0 : 0 < w := H.w0
  have w1 : w < 1 := lt_of_le_of_lt H.wu H.u1
  have D0 : ∀ E : ℝ, 0 < E → 0 < 1 - w + w * E := fun E E0 => add_pos (sub_pos.2 w1) (mul_pos w0 E0)
  set g : ℝ → ℝ := fun x => log (Qp a b (dens φ) x) - (1 - a) * x + log (1 - w + w * exp (x - t)) with hg
  have dg : ∀ x, HasDerivAt g (-sl b (dens φ) x + w * exp (x - t) / (1 - w + w * exp (x - t))) x := by
    intro x
    refine (ps_dlogq hb hab hs p x).add ?_
    refine (((((hasDerivAt_id x).sub_const t).exp.const_mul w).const_add (1 - w)).log (D0 _ (exp_pos _)).ne').congr_deriv ?_
    simp
  have neg : ∀ x ≤ t, -sl b (dens φ) x + w * exp (x - t) / (1 - w + w * exp (x - t)) ≤ 0 := by
    intro x xt
    have h := (ps_logistic hb hab hs p t (L := t - x) (by linarith)).1
    rw [show t - (t - x) = x by ring, show -(t - x) = x - t by ring, ← hw,
      show 1 - (1 - exp (x - t)) * w = 1 - w + w * exp (x - t) by ring] at h
    linarith
  have key := ps_anti dg neg (show t - L ≤ t by linarith) le_rfl
  simp only [hg] at key
  rw [sub_self, exp_zero, mul_one, sub_add_cancel, log_one, add_zero, show t - L - t = -L by ring] at key
  have Qt := H.Q0
  have QL := (adm hb hab hs p (t - L)).Q0
  have E0 := exp_pos (-L)
  have E1 : exp (-L) ≤ 1 := exp_le_one_iff.2 (by linarith)
  have d0 := D0 _ E0
  have h1 : Qp a b (dens φ) t * exp (-((1 - a) * L)) ≤ Qp a b (dens φ) (t - L) * (1 - w + w * exp (-L)) := by
    rw [← log_le_log_iff (mul_pos Qt (exp_pos _)) (mul_pos QL d0), log_mul Qt.ne' (exp_pos _).ne',
      log_mul QL.ne' d0.ne', log_exp]
    linarith
  have D1 : 0 < 1 - (1 - exp (-L)) * W := by
    have := mul_le_mul (show 1 - exp (-L) ≤ 1 by linarith) Ww W0 zero_le_one
    linarith
  rw [div_le_iff₀ D1]
  refine h1.trans (mul_le_mul_of_nonneg_left ?_ QL.le)
  have := mul_le_mul_of_nonneg_left Ww (show 0 ≤ 1 - exp (-L) by linarith)
  linarith

/-- FE ceiling: `q ≤ K exp[-(w-n-n log(w/n))]` when `w > n` and `q ≤ K` a time `log(w/n)` earlier. -/
theorem ps_ceiling {a b K : ℝ} {φ : ℝ → ℝ} (hb : 0 < b) (hab : b < a) (hs : a + b < 1) (p : Pr a b φ) (t : ℝ)
    (wn : 1 - a < sl b (dens φ) t)
    (qK : Qp a b (dens φ) (t - log (sl b (dens φ) t / (1 - a))) ≤ K) :
    Qp a b (dens φ) t ≤ K * exp (-(sl b (dens φ) t - (1 - a) - (1 - a) * log (sl b (dens φ) t / (1 - a)))) := by
  set w := sl b (dens φ) t with hw
  set L := log (w / (1 - a)) with hL
  have n0 : 0 < 1 - a := by linarith
  have H := adm hb hab hs p t
  have w0 : 0 < w := H.w0
  have L0 : 0 ≤ L := log_nonneg (by rw [le_div_iff₀ n0]; linarith)
  set g : ℝ → ℝ := fun x => log (Qp a b (dens φ) x) - (1 - a) * x + w * exp (x - t) with hg
  have dg : ∀ x, HasDerivAt g (-sl b (dens φ) x + w * exp (x - t)) x := by
    intro x
    refine (ps_dlogq hb hab hs p x).add ?_
    refine (((hasDerivAt_id x).sub_const t).exp.const_mul w).congr_deriv ?_
    simp
  have neg : ∀ x ≤ t, -sl b (dens φ) x + w * exp (x - t) ≤ 0 := by
    intro x xt
    have h := (ps_logistic hb hab hs p t (L := t - x) (by linarith)).2
    rw [show t - (t - x) = x by ring, show -(t - x) = x - t by ring, ← hw] at h
    linarith
  have key := ps_anti dg neg (show t - L ≤ t by linarith) le_rfl
  simp only [hg] at key
  rw [sub_self, exp_zero, mul_one, show t - L - t = -L by ring] at key
  have eL : w * exp (-L) = 1 - a := by
    rw [hL, exp_neg, exp_log (div_pos w0 n0)]; field_simp
  have QL := (adm hb hab hs p (t - L)).Q0
  have K0 : 0 < K := QL.trans_le qK
  have lq := log_le_log QL qK
  rw [← log_le_log_iff H.Q0 (mul_pos K0 (exp_pos _)), log_mul K0.ne' (exp_pos _).ne', log_exp]
  linarith

/-- FE (2), second form. -/
theorem ps_gF {a b : ℝ} {φ : ℝ → ℝ} (hb : 0 < b) (hab : b < a) (hs : a + b < 1) (p : Pr a b φ) (t : ℝ) :
    let u := sl a (dens φ) t; let w := sl b (dens φ) t; let P := Pp a b (dens φ) t; let q := Qp a b (dens φ) t
    let r := (1 - a) / (1 - b)
    0 < P ^ r - (1 - r) * q → (1 - u) / (1 - w) / q ≤ 1 / (P ^ r - (1 - r) * q) := by
  intro u w P q r pos
  have H := adm hb hab hs p t
  have h := (ps_R hb hab hs p t).2.2
  rw [div_le_div_iff₀ H.Q0 pos, one_mul]
  change (1 - u) / (1 - w) * P ^ r ≤ q * (1 + (1 - r) * ((1 - u) / (1 - w))) at h
  linarith

/-- FE: `M_b ≤ ((1+4^b P)/(1-q))^b`. -/
theorem ps_Mb_bd {a b : ℝ} {φ : ℝ → ℝ} (hb : 0 < b) (hab : b < a) (hs : a + b < 1) (p : Pr a b φ) (t : ℝ)
    (q1 : Qp a b (dens φ) t < 1) :
    Mt (dens φ) b t ≤ ((1 + 4 ^ b * Pp a b (dens φ) t) / (1 - Qp a b (dens φ) t)) ^ b := by
  have H := adm hb hab hs p t
  have P := p.wp
  have m : ∀ q, 1 ≤ q → q ≤ 3 → HasMom (dens φ) q := fun q => ad_mom hb hab hs P
  have a1 : a < 1 := by linarith
  have b1 : b < 1 := by linarith
  have a0 : 0 < a := hb.trans hab
  set M := Mt (dens φ) 1 t with hM
  set s := exp t with hs'
  have s0 : 0 < s := exp_pos t
  have M0 : 0 < M := H.M0
  have i0 := ad_mt0i P.pos s0.le (m 2 (by norm_num) (by norm_num))
  have int : ∀ j : ℝ, 0 ≤ j → j ≤ 1 → Integrable (fun x => x ^ 2 * exp (-(s * x)) * (s * x) ^ j) (dens φ) :=
    fun j j0 j1 => (ad_mt P.pos s0 (m (2 + j) (by linarith) (by linarith))).1
  have Z0 : 0 < ∫ x, x ^ 2 * exp (-(s * x)) ∂(dens φ) := by
    rw [ad_mt0]
    exact (ps_base hb hab hs p t).2.2.1
  have eM : ∀ j : ℝ, Mt (dens φ) j t = (∫ x, x ^ 2 * exp (-(s * x)) * (s * x) ^ j ∂(dens φ))
      / ∫ x, x ^ 2 * exp (-(s * x)) ∂(dens φ) := fun j => by
    rw [Mt, ← hs']; simp only [mul_comm]
  have jen : Mt (dens φ) b t ≤ M ^ b := by
    have i1 : Integrable (fun x => x ^ 2 * exp (-(s * x)) * (s * x)) (dens φ) := by
      simpa only [rpow_one] using int 1 zero_le_one le_rfl
    have h := ad_jen_le P.pos (ρ := fun x => x ^ 2 * exp (-(s * x))) (f := fun x => s * x) (r := b) (c := M)
      i0 i1 (int b hb.le b1.le) (fun x x0 => ⟨by positivity, mul_pos s0 x0⟩) M0
      (by rw [hM, eM 1, div_mul_cancel₀ _ Z0.ne']; simp only [rpow_one]) hb.le b1.le
    rw [eM b, div_le_iff₀ Z0]; exact h
  refine jen.trans (rpow_le_rpow M0.le ?_ hb.le)
  have q0 := H.Q0
  have P0 := H.P0
  have q' : 0 < 1 - Qp a b (dens φ) t := sub_pos.2 q1
  rw [le_div_iff₀ q']
  have h4 : 1 ≤ (4:ℝ) ^ b := one_le_rpow (by norm_num) hb.le
  rcases le_total M 1 with c | c
  · have h1 := mul_le_mul_of_nonneg_right c q'.le
    have := mul_nonneg (rpow_nonneg (show (0:ℝ) ≤ 4 by norm_num) b) P0.le
    linarith
  have h2 := H.M2
  rw [max_eq_right c] at h2
  have l : 0 ≤ 2 * (1 - sl a (dens φ) t) * (1 - sl b (dens φ) t) / (2 - sl a (dens φ) t - sl b (dens φ) t) := by
    have u1 := H.u1
    have wu := H.wu
    exact div_nonneg (mul_nonneg (by linarith) (by linarith)) (by linarith)
  have mb : M ^ b ≤ 4 ^ b := rpow_le_rpow M0.le H.M4 hb.le
  have ma : M ^ a ≤ M := by
    have := rpow_le_rpow_of_exponent_le c a1.le
    rwa [rpow_one] at this
  have x := mul_le_mul_of_nonneg_left mb P0.le
  have y := mul_le_mul_of_nonneg_left ma q0.le
  linarith

/-- FE (5): with `c>0`, `z = cZ/n`, and the second assertion (`Z` increases where `F ≥ bC`). -/
theorem ps_FE5 {a b c : ℝ} {φ : ℝ → ℝ} (hb : 0 < b) (hab : b < a) (hs : a + b < 1) (p : Pr a b φ) (t : ℝ)
    (n0 : 0.06 ≤ 1 - a) (n1 : 1 - a ≤ 0.15) (bn : b < 1 - a) (hP : Pp a b (dens φ) t ≤ 0.12) (c0 : 0 < c)
    (Z0 : 0 < ps_Z a b (dens φ) t) (Zn : c * ps_Z a b (dens φ) t ≤ 1 - a) :
    let n := 1 - a; let C := (2.2:ℝ) ^ (1 - a)
    let F := fun x => Qp a b (dens φ) x * (1 - sl b (dens φ) x)
    let z := fun x => c * ps_Z a b (dens φ) x / (1 - a)
    let J := Pp a b (dens φ) t * Mt (dens φ) b t * (1 + (1 - sl a (dens φ) t) / (1 - sl b (dens φ) t))
    let T := ps_Tq a (Qp a b (dens φ) t)
    (∃ d, HasDerivAt (fun x => n * (z x - 1 - log (z x)) - b * log (F x) + F x / C) d t ∧
      d ≤ -(n - c * ps_Z a b (dens φ) t) * F t * T / C + (b - F t / C) * (J - c * ps_Z a b (dens φ) t)) ∧
    (b * C ≤ F t → ∃ d, HasDerivAt (ps_Z a b (dens φ)) d t ∧ 0 ≤ d) := by
  intro n C F z J T
  obtain ⟨dZ, hZ, le⟩ := ps_comp hb hab hs p t n0 n1 bn hP
  have H := adm hb hab hs p t
  have a0 : 0 < a := hb.trans hab
  set Z := ps_Z a b (dens φ) with hZd
  set q := Qp a b (dens φ) t with hq
  set w := sl b (dens φ) t with hw
  have w1 : 0 < 1 - w := sub_pos.2 (lt_of_le_of_lt H.wu H.u1)
  have q0 : 0 < q := H.Q0
  have C1 : 1 ≤ C := (ps_C (a := a) (by linarith) n1).1
  have C0 : 0 < C := by linarith
  have qC : q < C := by
    have h2 : q ≤ 1 / min (4 ^ a) 2 := H.Q2
    have h4 : (2:ℝ) ≤ 4 ^ a := by
      have h5 : (4:ℝ) ^ (0.5:ℝ) ≤ 4 ^ a := rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
      have h6 : (4:ℝ) ^ (0.5:ℝ) = 2 := by
        rw [show (4:ℝ) = 2 ^ (2:ℝ) by norm_num, ← rpow_mul (by norm_num)]; norm_num
      linarith
    rw [min_eq_right h4] at h2
    linarith
  have Cq : 0 < C - q := sub_pos.2 qC
  have eT : T = q / (C - q) := rfl
  have T0 : 0 ≤ T := by rw [eT]; exact div_nonneg q0.le Cq.le
  have P0 := H.P0
  have low : (-b + T * (1 - w)) * Z t ≤ dZ := by
    have : 0 ≤ 0.06 * T * Pp a b (dens φ) t * w := by
      have := H.w0
      exact mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) T0) P0.le) this.le
    change (-b + T * (1 - w)) * Z t + 0.06 * T * Pp a b (dens φ) t * w ≤ dZ at le
    linarith
  have F0 : 0 < F t := mul_pos q0 w1
  have n00 : 0 < n := by show 0 < 1 - a; linarith
  have z0 : 0 < z t := div_pos (mul_pos c0 Z0) n00
  have dF : HasDerivAt F (F t * (n - J)) t := by
    obtain ⟨_, dq, dw⟩ := PQ_deriv hb hab hs p t
    refine (dq.mul (dw.const_sub 1)).congr_deriv ?_
    have := w1.ne'
    rw [hw] at this
    simp only [F, n, J]; ring
  have dz : HasDerivAt z (c * dZ / (1 - a)) t := (hZ.const_mul c).div_const (1 - a)
  refine ⟨?_, fun big => ⟨dZ, hZ, ?_⟩⟩
  · refine ⟨_, ((((dz.sub_const 1).sub (dz.log z0.ne')).const_mul n).sub ((dF.log F0.ne').const_mul b)).add
      (dF.div_const C), ?_⟩
    set l := dZ / Z t with hl
    have lge : -b + T * (1 - w) ≤ l := by rw [hl, le_div_iff₀ Z0]; exact low
    have e1 : n * (c * dZ / (1 - a) - c * dZ / (1 - a) / z t) = (c * Z t - n) * l := by
      have := n00.ne'
      have := Z0.ne'
      have := c0.ne'
      have en : 1 - a = n := rfl
      simp only [z, en, hl]
      field_simp
      try rw [← hZd]
      try field_simp
    have e2 : F t * (n - J) / F t = n - J := by rw [mul_div_cancel_left₀ _ F0.ne']
    rw [e1, e2]
    have m := mul_le_mul_of_nonpos_left lge (show c * Z t - n ≤ 0 by change c * Z t ≤ n at Zn; linarith)
    have eF : T * (1 - w) = F t / C + F t * T / C := by
      have := Cq.ne'
      have := C0.ne'
      have eF : F t = q * (1 - w) := rfl
      rw [eT, eF]; field_simp; ring
    rw [eF] at m
    refine (add_le_add (sub_le_sub_right m _) le_rfl).trans_eq ?_
    ring
  · have h1 : 0 ≤ -b + T * (1 - w) := by
      have e : T * (1 - w) = F t / (C - q) := by rw [eT, div_mul_eq_mul_div]; try rfl
      have : b ≤ F t / (C - q) := by
        rw [le_div_iff₀ Cq]
        exact le_trans (mul_le_mul_of_nonneg_left (by linarith) hb.le) big
      rw [e]; linarith
    exact (mul_nonneg h1 Z0.le).trans low

end Smol1
