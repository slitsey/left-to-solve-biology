import Pos.Defs
/-! Passage lemmas, part 1: abstract real-variable facts. -/
open MeasureTheory Set Filter Topology Real
namespace Smol1
noncomputable section

/-- running maximum: a function starting at or below `C` whose right derivative is `≤ 0` wherever it exceeds `C` stays `≤ C` -/
theorem ps_barrier {f : ℝ → ℝ} {x y C : ℝ} (cf : ContinuousOn f (Icc x y)) (h0 : f x ≤ C)
    (d : ∀ t ∈ Ico x y, C < f t → ∃ d ≤ 0, HasDerivWithinAt f d (Ici t) t) : ∀ t ∈ Icc x y, f t ≤ C := by
  intro t1 ht1
  by_contra hc
  push Not at hc
  set S := Icc x t1 ∩ f ⁻¹' Iic C with hS
  have cf1 : ContinuousOn f (Icc x t1) := cf.mono (Icc_subset_Icc_right ht1.2)
  have Sc : IsClosed S := cf1.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic
  have Sne : S.Nonempty := ⟨x, ⟨le_rfl, ht1.1⟩, h0⟩
  have Sb : BddAbove S := ⟨t1, fun s hs => hs.1.2⟩
  have hm := Sc.csSup_mem Sne Sb
  set t0 := sSup S with ht0
  have t01 : t0 < t1 := lt_of_le_of_ne hm.1.2 fun h => by
    have : f t0 ≤ C := hm.2
    rw [h] at this; linarith
  have key : ∀ s ∈ Ioo t0 t1, f t1 ≤ f s := by
    intro s hs
    have hgt : ∀ r ∈ Icc s t1, C < f r := fun r hr => by
      by_contra h
      push Not at h
      have : r ≤ t0 := le_csSup Sb ⟨⟨hm.1.1.trans (hs.1.le.trans hr.1), hr.2⟩, h⟩
      linarith [hs.1, hr.1]
    have sub : Icc s t1 ⊆ Icc x t1 := Icc_subset_Icc_left (hm.1.1.trans hs.1.le)
    have H : ∀ r ∈ Ico s t1, ∃ d ≤ 0, HasDerivWithinAt f d (Ici r) r := fun r hr =>
      d r ⟨(sub ⟨hr.1, hr.2.le⟩).1, hr.2.trans_le ht1.2⟩ (hgt r ⟨hr.1, hr.2.le⟩)
    choose! f' hf' hD using H
    exact image_le_of_deriv_right_le_deriv_boundary (B := fun _ => f s) (B' := fun _ => 0)
      (cf1.mono sub) hD le_rfl continuousOn_const (fun r _ => hasDerivWithinAt_const _ _ _)
      (fun r hr => hf' r hr) (right_mem_Icc.2 hs.2.le)
  have cont : Tendsto f (𝓝[Ioo t0 t1] t0) (𝓝 (f t0)) :=
    (cf1 t0 hm.1).mono (Ioo_subset_Icc_self.trans (Icc_subset_Icc_left hm.1.1))
  have : (𝓝[Ioo t0 t1] t0).NeBot := by
    rw [← mem_closure_iff_nhdsWithin_neBot, closure_Ioo t01.ne]; exact left_mem_Icc.2 t01.le
  have : f t1 ≤ f t0 := ge_of_tendsto cont (eventually_nhdsWithin_of_forall key)
  have : f t0 ≤ C := hm.2
  linarith

/-- last crossing of the level `c` before `t` -/
theorem ps_last {f : ℝ → ℝ} (cf : Continuous f) {t c : ℝ} (h : c ≤ f t) (h0 : ∃ s ≤ t, f s ≤ c) :
    ∃ t0 ≤ t, f t0 = c ∧ ∀ r ∈ Icc t0 t, c ≤ f r := by
  obtain ⟨s, st, fs⟩ := h0
  set S := Icc s t ∩ f ⁻¹' Iic c with hS
  have Sc : IsClosed S := isClosed_Icc.inter (isClosed_Iic.preimage cf)
  have Sne : S.Nonempty := ⟨s, ⟨le_rfl, st⟩, fs⟩
  have Sb : BddAbove S := ⟨t, fun r hr => hr.1.2⟩
  have hm := Sc.csSup_mem Sne Sb
  set t0 := sSup S with ht0
  have above : ∀ r ∈ Ioc t0 t, c < f r := fun r hr => by
    by_contra hc
    push Not at hc
    have : r ≤ t0 := le_csSup Sb ⟨⟨hm.1.1.trans hr.1.le, hr.2⟩, hc⟩
    linarith [hr.1]
  have e : f t0 = c := by
    refine le_antisymm hm.2 ?_
    obtain ⟨r, hr, e⟩ := intermediate_value_Icc hm.1.2 cf.continuousOn ⟨hm.2, h⟩
    rcases eq_or_lt_of_le hr.1 with q | q
    · rw [q, e]
    · exact absurd (above r ⟨q, hr.2⟩) (by rw [e]; exact lt_irrefl _)
  refine ⟨t0, hm.1.2, e, fun r hr => ?_⟩
  rcases eq_or_lt_of_le hr.1 with q | q
  · rw [← q, e]
  · exact (above r ⟨q, hr.2⟩).le

/-- first hit of the level `M` -/
theorem ps_first {f : ℝ → ℝ} (cf : Continuous f) {x y M : ℝ} (xy : x ≤ y) (hx : f x ≤ M) (hy : M ≤ f y) :
    ∃ τ ∈ Icc x y, f τ = M ∧ ∀ r ∈ Icc x τ, f r ≤ M := by
  have n : Continuous fun s => -f (-s) := (cf.comp continuous_neg).neg
  obtain ⟨t0, h1, h2, h3⟩ := ps_last n (t := -x) (c := -M) (by simpa using hx)
    ⟨-y, neg_le_neg xy, by simpa using hy⟩
  have e : f (-t0) = M := by simpa using h2
  have le : ∀ r ∈ Icc x (-t0), f r ≤ M := fun r hr => by
    have := h3 (-r) ⟨by linarith [hr.2], by linarith [hr.1]⟩
    simpa using this
  obtain ⟨s, hs, es⟩ := intermediate_value_Icc xy cf.continuousOn ⟨hx, hy⟩
  by_cases hτ : -t0 ≤ y
  · exact ⟨-t0, ⟨by linarith, hτ⟩, e, le⟩
  · exact ⟨y, ⟨xy, le_rfl⟩, le_antisymm (le y ⟨xy, (not_le.1 hτ).le⟩) hy, fun r hr => le r ⟨hr.1, hr.2.trans (not_le.1 hτ).le⟩⟩

/-- integration through reversals: `Ψ = c E q + J - k (H - Ip) q` does not increase -/
theorem ps_rev {P q P' q' D dD A f J H : ℝ → ℝ} {t0 t1 z v c C k Ip : ℝ} (t01 : t0 ≤ t1) (c0 : 0 < c) (k0 : 0 ≤ k)
    (hP : ∀ t ∈ Icc t0 t1, HasDerivAt P (P' t) t ∧ P t ∈ Icc z v)
    (hq : ∀ t ∈ Icc t0 t1, HasDerivAt q (q' t) t ∧ q' t ≤ 0)
    (hD : ∀ p ∈ Icc z v, HasDerivAt D (dD p) p)
    (hJ : ∀ p ∈ Icc z v, HasDerivAt J (exp (-(C / c * D p)) * A p * dD p) p)
    (hH : ∀ p ∈ Icc z v, HasDerivAt H (f p * exp (-(C / c * D p)) * dD p) p)
    (HI : ∀ p ∈ Icc z v, H p ≤ Ip)
    (ineq : ∀ t ∈ Icc t0 t1, (A (P t) - C * q t - k * f (P t) * q t) * (dD (P t) * P' t) ≤ c * (-q' t)) :
    c * exp (-(C / c * D (P t1))) * q t1 + J (P t1) - k * (H (P t1) - Ip) * q t1 ≤
      c * exp (-(C / c * D (P t0))) * q t0 + J (P t0) - k * (H (P t0) - Ip) * q t0 := by
  set Ψ := fun t => c * exp (-(C / c * D (P t))) * q t + J (P t) - k * (H (P t) - Ip) * q t with hΨ
  have d : ∀ t ∈ Icc t0 t1, ∃ d ≤ 0, HasDerivAt Ψ d t := by
    intro t ht
    obtain ⟨dP, mP⟩ := hP t ht
    obtain ⟨dq, nq⟩ := hq t ht
    have dE := ((((hD _ mP).comp t dP).const_mul (C / c)).neg.exp).const_mul c
    have dJ := (hJ _ mP).comp t dP
    have dH := (((hH _ mP).comp t dP).sub_const Ip).const_mul k
    refine ⟨_, ?_, ((dE.mul dq).add dJ).sub (dH.mul dq)⟩
    simp only [Function.comp_apply, Pi.neg_apply]
    set E := exp (-(C / c * D (P t))) with hE
    have E0 : 0 < E := exp_pos _
    have h1 := mul_le_mul_of_nonneg_left (ineq t ht) E0.le
    have h2 : 0 ≤ k * (H (P t) - Ip) * q' t :=
      mul_nonneg_of_nonpos_of_nonpos (mul_nonpos_of_nonneg_of_nonpos k0 (sub_nonpos.2 (HI _ mP))) nq
    have e : c * (E * -(C / c * (dD (P t) * P' t))) = -(C * E * (dD (P t) * P' t)) := by
      field_simp
    rw [e]
    linear_combination (norm := (ring_nf; exact le_rfl)) h1 + h2
  have : AntitoneOn Ψ (Icc t0 t1) := by
    choose! d' h0 h1 using d
    refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc _ _) (f' := d')
      (fun t ht => (h1 t ht).continuousAt.continuousWithinAt) (fun t ht => ?_) (fun t ht => ?_)
    · exact (h1 t (interior_subset ht)).hasDerivWithinAt
    · exact h0 t (interior_subset ht)
  exact this (left_mem_Icc.2 t01) (right_mem_Icc.2 t01) t01

/-- `(h/2) coth(h/2) ≤ 1 + h²/12` -/
theorem ps_coth {h : ℝ} (h0 : 0 ≤ h) : h * (1 + exp (-h)) ≤ 2 * (1 + h ^ 2 / 12) * (1 - exp (-h)) := by
  have mono : ∀ (g g' : ℝ → ℝ), (∀ x, HasDerivAt g (g' x) x) → g 0 = 0 → (∀ x, 0 ≤ x → 0 ≤ g' x) → ∀ x, 0 ≤ x → 0 ≤ g x := by
    intro g g' d g0 p x x0
    have : MonotoneOn g (Ici 0) := monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici 0)
      (fun x _ => (d x).continuousAt.continuousWithinAt) (fun x _ => (d x).hasDerivWithinAt)
      (fun x hx => p x (interior_subset hx))
    exact g0 ▸ this self_mem_Ici x0 x0
  have d2 : ∀ x, 0 ≤ x → 0 ≤ exp x * (1/3 - x/3 + x^2/6) - 1/3 := by
    refine mono _ (fun x => exp x * (x^2/6)) (fun x => ?_) (by simp) (fun x _ => by positivity)
    have := ((hasDerivAt_exp x).mul ((((hasDerivAt_id x).div_const 3).const_sub (1/3)).add ((hasDerivAt_pow 2 x).div_const 6))).sub_const (1/3)
    exact this.congr_deriv (by simp; try ring)
  have d1 : ∀ x, 0 ≤ x → 0 ≤ exp x * (1 - 2*x/3 + x^2/6) - 1 - x/3 := by
    refine mono _ _ (fun x => ?_) (by simp) d2
    have := (((hasDerivAt_exp x).mul (((((hasDerivAt_id x).const_mul 2).div_const 3).const_sub 1).add ((hasDerivAt_pow 2 x).div_const 6))).sub_const 1).sub ((hasDerivAt_id x).div_const 3)
    exact this.congr_deriv (by simp; try ring)
  have d0 : 0 ≤ exp h * (2 - h + h^2/6) - (2 + h + h^2/6) := by
    refine mono (fun x => exp x * (2 - x + x^2/6) - (2 + x + x^2/6)) _ (fun x => ?_) (by simp; try norm_num) d1 h h0
    have := ((hasDerivAt_exp x).mul (((hasDerivAt_id x).const_sub 2).add ((hasDerivAt_pow 2 x).div_const 6))).sub
      (((hasDerivAt_id x).const_add 2).add ((hasDerivAt_pow 2 x).div_const 6))
    exact this.congr_deriv (by simp; try ring)
  have e : exp h * exp (-h) = 1 := by rw [← exp_add]; simp
  have := mul_nonneg d0 (exp_pos (-h)).le
  have : (exp h * (2 - h + h^2/6) - (2 + h + h^2/6)) * exp (-h) = (2 - h + h^2/6) - (2 + h + h^2/6) * exp (-h) := by
    linear_combination (2 - h + h^2/6) * e
  linarith

/-- the scalar consequence of the passage inequality (ASCENT (4)) -/
theorem ps_four {d A C c K Q h : ℝ} (d0 : 0 < d) (C0 : 0 < C) (c0 : 0 < c) (hh : h = C * d / c) (KQ : Q ≤ K)
    (H : A * (1 - exp (-h)) ≤ C * (K - Q * exp (-h))) :
    d * (A - C * (K + Q) / 2) ≤ (K - Q) * (c + C ^ 2 * d ^ 2 / (12 * c)) := by
  have h0 : 0 < h := by rw [hh]; positivity
  have e1 : 0 < 1 - exp (-h) := sub_pos.2 (exp_lt_one_iff.2 (neg_lt_zero.2 h0))
  have ct := mul_le_mul_of_nonneg_left (ps_coth h0.le) (mul_nonneg c0.le (sub_nonneg.2 KQ))
  have Cd : C * d = c * h := by rw [hh]; field_simp
  have H' := mul_le_mul_of_nonneg_left H (mul_nonneg d0.le (by norm_num : (0:ℝ) ≤ 2))
  have key : d * (A - C * (K + Q) / 2) * (1 - exp (-h)) ≤ (K - Q) * (c * (1 + h ^ 2 / 12)) * (1 - exp (-h)) := by
    have e : d * C * ((K - Q) * (1 + exp (-h))) = c * (K - Q) * (h * (1 + exp (-h))) := by
      linear_combination ((K - Q) * (1 + exp (-h))) * Cd
    nlinarith [ct, H', e]
  have := le_of_mul_le_mul_right key e1
  have e : C ^ 2 * d ^ 2 / (12 * c) = c * h ^ 2 / 12 := by
    rw [hh]; field_simp
  rw [e]; linear_combination this

/-- weighted mean of `√s` with weight `e^{-hs}`: decreasing in `h` -/
theorem ps_mean_mono {μ h h' : ℝ} (μ0 : 0 ≤ μ) (hh : h' ≤ h)
    (H : 0 ≤ ∫ s in (0:ℝ)..1, (√s - μ) * exp (-(h * s))) : 0 ≤ ∫ s in (0:ℝ)..1, (√s - μ) * exp (-(h' * s)) := by
  have i : ∀ k : ℝ, IntervalIntegrable (fun s => (√s - μ) * exp (-(k * s))) volume 0 1 := fun k =>
    (by fun_prop : Continuous fun s => (√s - μ) * exp (-(k * s))).intervalIntegrable _ _
  have : exp ((h - h') * μ ^ 2) * (∫ s in (0:ℝ)..1, (√s - μ) * exp (-(h * s))) ≤ ∫ s in (0:ℝ)..1, (√s - μ) * exp (-(h' * s)) := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_mono_on zero_le_one ((i h).const_mul _) (i h') fun s hs => ?_
    have e : exp (-(h' * s)) = exp ((h - h') * s) * exp (-(h * s)) := by rw [← exp_add]; ring_nf
    have key : 0 ≤ (√s - μ) * (exp ((h - h') * s) - exp ((h - h') * μ ^ 2)) := by
      have q := sq_sqrt hs.1
      rcases le_total μ (√s) with c | c
      · have : μ ^ 2 ≤ s := by nlinarith
        exact mul_nonneg (sub_nonneg.2 c) (sub_nonneg.2 (exp_le_exp.2 (mul_le_mul_of_nonneg_left this (sub_nonneg.2 hh))))
      · have : s ≤ μ ^ 2 := by nlinarith [sqrt_nonneg s]
        exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.2 c) (sub_nonpos.2 (exp_le_exp.2 (mul_le_mul_of_nonneg_left this (sub_nonneg.2 hh))))
    rw [e]
    nlinarith [mul_nonneg key (exp_pos (-(h * s))).le]
  exact (mul_nonneg (exp_pos _).le H).trans this

lemma ps_exp_taylor {x : ℝ} (x0 : 0 ≤ x) : 1 - x + x^2/2 - x^3/6 ≤ exp (-x) ∧ exp (-x) ≤ 1 - x + x^2/2 - x^3/6 + x^4/24 := by
  have mono : ∀ (g g' : ℝ → ℝ), (∀ x, HasDerivAt g (g' x) x) → g 0 = 0 → (∀ x, 0 ≤ x → 0 ≤ g' x) → ∀ x, 0 ≤ x → 0 ≤ g x := by
    intro g g' d g0 p x x0
    have : MonotoneOn g (Ici 0) := monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici 0)
      (fun x _ => (d x).continuousAt.continuousWithinAt) (fun x _ => (d x).hasDerivWithinAt)
      (fun x hx => p x (interior_subset hx))
    exact g0 ▸ this self_mem_Ici x0 x0
  have de : ∀ x : ℝ, HasDerivAt (fun x => exp (-x)) (-exp (-x)) x := fun x =>
    ((hasDerivAt_neg x).exp).congr_deriv (by ring)
  have h1 : ∀ x : ℝ, 0 ≤ x → 0 ≤ exp (-x) - (1 - x) := fun x _ => by linarith [add_one_le_exp (-x)]
  have h2 : ∀ x : ℝ, 0 ≤ x → 0 ≤ (1 - x + x^2/2) - exp (-x) := by
    refine mono _ _ (fun x => ?_) (by simp) h1
    exact ((((hasDerivAt_id x).const_sub 1).add ((hasDerivAt_pow 2 x).div_const 2)).sub (de x)).congr_deriv (by simp; try ring)
  have h3 : ∀ x : ℝ, 0 ≤ x → 0 ≤ exp (-x) - (1 - x + x^2/2 - x^3/6) := by
    refine mono _ _ (fun x => ?_) (by simp) h2
    exact ((de x).sub ((((hasDerivAt_id x).const_sub 1).add ((hasDerivAt_pow 2 x).div_const 2)).sub ((hasDerivAt_pow 3 x).div_const 6))).congr_deriv (by simp; try ring)
  have h4 : ∀ x : ℝ, 0 ≤ x → 0 ≤ (1 - x + x^2/2 - x^3/6 + x^4/24) - exp (-x) := by
    refine mono _ _ (fun x => ?_) (by simp) h3
    exact (((((( hasDerivAt_id x).const_sub 1).add ((hasDerivAt_pow 2 x).div_const 2)).sub ((hasDerivAt_pow 3 x).div_const 6)).add ((hasDerivAt_pow 4 x).div_const 24)).sub (de x)).congr_deriv (by simp; try ring)
  exact ⟨by linarith [h3 x x0], by linarith [h4 x x0]⟩

lemma ps_mean_num {μ h : ℝ} (μ0 : 0 ≤ μ) (h0 : 0 ≤ h)
    (num : μ * (1 - h/2 + h^2/6 - h^3/24 + h^4/120) ≤ 2/3 - 2*h/5 + h^2/7 - h^3/27) :
    0 ≤ ∫ s in (0:ℝ)..1, (√s - μ) * exp (-(h * s)) := by
  have c1 : Continuous fun s => (√s - μ) * exp (-(h * s)) := by fun_prop
  have sub : ∫ x in (0:ℝ)..1, ((fun s => (√s - μ) * exp (-(h * s))) ∘ fun x => x^2) x * (2 * x)
      = ∫ s in (0:ℝ)..1, (√s - μ) * exp (-(h * s)) := by
    have := intervalIntegral.integral_comp_mul_deriv (a := (0:ℝ)) (b := 1) (f := fun x : ℝ => x^2) (f' := fun x => 2 * x)
      (g := fun s => (√s - μ) * exp (-(h * s))) (fun x _ => (hasDerivAt_pow 2 x).congr_deriv (by simp))
      (by fun_prop) c1
    simpa using this
  rw [← sub]
  let F : ℝ → ℝ := fun x => 2 * (x^3/3 - h * x^5/5 + h^2 * x^7/14 - h^3 * x^9/54) -
    2 * μ * (x^2/2 - h * x^4/4 + h^2 * x^6/12 - h^3 * x^8/48 + h^4 * x^10/240)
  let F' : ℝ → ℝ := fun x => 2 * x^2 * (1 - h*x^2 + (h*x^2)^2/2 - (h*x^2)^3/6) -
    2 * μ * x * (1 - h*x^2 + (h*x^2)^2/2 - (h*x^2)^3/6 + (h*x^2)^4/24)
  have dF : ∀ x, HasDerivAt F (F' x) x := fun x => by
    have p := fun n : ℕ => hasDerivAt_pow n x
    have A := ((((p 3).div_const 3).sub (((p 5).const_mul h).div_const 5)).add (((p 7).const_mul (h^2)).div_const 14)).sub
      (((p 9).const_mul (h^3)).div_const 54)
    have B := ((((((p 2).div_const 2).sub (((p 4).const_mul h).div_const 4)).add (((p 6).const_mul (h^2)).div_const 12)).sub
      (((p 8).const_mul (h^3)).div_const 48)).add (((p 10).const_mul (h^4)).div_const 240))
    exact ((A.const_mul 2).sub (B.const_mul (2 * μ))).congr_deriv (by simp only [F']; push_cast; ring)
  have i' : IntervalIntegrable F' volume 0 1 := (by simp only [F']; fun_prop : Continuous F').intervalIntegrable _ _
  have e := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => dF x) i'
  have : 0 ≤ F 1 - F 0 := by
    simp only [F]; norm_num; linear_combination num
  refine (this.trans_eq e.symm).trans (intervalIntegral.integral_mono_on zero_le_one i' ?_ fun x hx => ?_)
  · exact ((c1.comp (continuous_pow 2)).mul (continuous_const.mul continuous_id)).intervalIntegrable _ _
  have t := ps_exp_taylor (mul_nonneg h0 (sq_nonneg x))
  have a1 := mul_le_mul_of_nonneg_left t.1 (by positivity : 0 ≤ 2 * x^2)
  have a2 := mul_le_mul_of_nonneg_left t.2 (by have := hx.1; positivity : 0 ≤ 2 * μ * x)
  simp only [Function.comp_apply, F', sqrt_sq hx.1]
  linear_combination a1 + a2

theorem ps_mean44 {h : ℝ} (h1 : h ≤ 0.44) : 0 ≤ ∫ s in (0:ℝ)..1, (√s - 0.635) * exp (-(h * s)) :=
  ps_mean_mono (by norm_num) h1 (ps_mean_num (by norm_num) (by norm_num) (by norm_num))

theorem ps_mean634 {h : ℝ} (h1 : h ≤ 0.634) : 0 ≤ ∫ s in (0:ℝ)..1, (√s - 0.62) * exp (-(h * s)) :=
  ps_mean_mono (by norm_num) h1 (ps_mean_num (by norm_num) (by norm_num) (by norm_num))
end
end Smol1
