import Pos.S15z1

namespace Smol1
open Real Set

/-! FOUR-RISE: the one chord estimate. -/

/-- `log (1 - p + p eᶻ) ≤ p z + z²/8` (PAIR-LOW) -/
lemma s15_hoeff {p z : ℝ} (p0 : 0 ≤ p) (p1 : p ≤ 1) : log (1 - p + p * exp z) ≤ p * z + z ^ 2 / 8 := by
  have D : ∀ t : ℝ, 0 < 1 - p + p * exp t := fun t => by
    rcases p1.lt_or_eq with h | h
    · have := mul_nonneg p0 (exp_pos t).le
      linarith
    · rw [h]
      have := exp_pos t
      linarith
  set f : ℝ → ℝ := fun t => p * t + t ^ 2 / 8 - log (1 - p + p * exp t) with hf
  set g : ℝ → ℝ := fun t => p + t / 4 - p * exp t / (1 - p + p * exp t) with hg
  have df : ∀ t, HasDerivAt f (g t) t := fun t => by
    have h1 := (hasDerivAt_id t).const_mul p
    have h2 := (hasDerivAt_pow 2 t).div_const 8
    have h3 := (((hasDerivAt_exp t).const_mul p).const_add (1 - p)).log (D t).ne'
    refine ((h1.add h2).sub h3).congr_deriv ?_
    simp only [hg, Nat.cast_ofNat, Nat.add_one_sub_one, pow_one]
    ring
  have dg : ∀ t, HasDerivAt g (1 / 4 - p * (1 - p) * exp t / (1 - p + p * exp t) ^ 2) t := fun t => by
    have h1 := ((hasDerivAt_id t).div_const 4).const_add p
    have h2 := ((hasDerivAt_exp t).const_mul p).div (((hasDerivAt_exp t).const_mul p).const_add (1 - p)) (D t).ne'
    refine (h1.sub h2).congr_deriv ?_
    ring
  have mg : Monotone g := by
    refine monotone_of_hasDerivAt_nonneg dg fun t => ?_
    have d2 : 0 < (1 - p + p * exp t) ^ 2 := pow_pos (D t) 2
    have : p * (1 - p) * exp t / (1 - p + p * exp t) ^ 2 ≤ 1 / 4 := by
      rw [div_le_iff₀ d2]
      have := sq_nonneg (1 - p - p * exp t)
      linarith
    simp only [Pi.zero_apply]
    linarith
  have g0 : g 0 = 0 := by
    simp only [hg, exp_zero, mul_one, sub_add_cancel]
    ring
  have f0 : f 0 = 0 := by
    simp only [hf, exp_zero, mul_one, sub_add_cancel, log_one]
    ring
  have fc : Continuous f := continuous_iff_continuousAt.2 fun t => (df t).continuousAt
  have main : 0 ≤ f z := by
    rcases le_total 0 z with h | h
    · have m : MonotoneOn f (Ici 0) := by
        refine monotoneOn_of_hasDerivWithinAt_nonneg (f' := g) (convex_Ici 0) fc.continuousOn
          (fun t _ => (df t).hasDerivWithinAt) fun t ht => ?_
        rw [interior_Ici] at ht
        exact g0 ▸ mg (le_of_lt ht)
      have := m self_mem_Ici h h
      rwa [f0] at this
    · have m : AntitoneOn f (Iic 0) := by
        refine antitoneOn_of_hasDerivWithinAt_nonpos (f' := g) (convex_Iic 0) fc.continuousOn
          (fun t _ => (df t).hasDerivWithinAt) fun t ht => ?_
        rw [interior_Iic] at ht
        exact g0 ▸ mg (le_of_lt ht)
      have := m h self_mem_Iic h
      rwa [f0] at this
  simp only [hf] at main
  linarith

/-- the chord estimate for a function with second derivative at least `-M` -/
lemma s15_semi {f f1 f2 : ℝ → ℝ} {a c q M : ℝ} (ac : a < c) (aq : a ≤ q) (qc : q ≤ c) (M0 : 0 ≤ M)
    (d1 : ∀ x ∈ Icc a c, HasDerivAt f (f1 x) x) (d2 : ∀ x ∈ Icc a c, HasDerivAt f1 (f2 x) x)
    (h : ∀ x ∈ Icc a c, -M ≤ f2 x) :
    f q ≤ (1 - (q - a) / (c - a)) * f a + (q - a) / (c - a) * f c + M * (c - a) ^ 2 / 8 := by
  have dg : ∀ x ∈ Icc a c, HasDerivAt (fun x => f x + M * x ^ 2 / 2) (f1 x + M * x) x := fun x hx => by
    refine ((d1 x hx).add (((hasDerivAt_pow 2 x).const_mul M).div_const 2)).congr_deriv ?_
    simp only [Nat.cast_ofNat, Nat.add_one_sub_one, pow_one]
    ring
  have dg2 : ∀ x ∈ Icc a c, HasDerivAt (fun x => f1 x + M * x) (f2 x + M) x := fun x hx =>
    ((d2 x hx).add ((hasDerivAt_id x).const_mul M)).congr_deriv (by rw [mul_one])
  have mono : MonotoneOn (fun x => f1 x + M * x) (Icc a c) :=
    monotoneOn_of_hasDerivWithinAt_nonneg (f' := fun x => f2 x + M) (convex_Icc a c)
      (fun x hx => (dg2 x hx).continuousAt.continuousWithinAt)
      (fun x hx => (dg2 x (interior_subset hx)).hasDerivWithinAt)
      (fun x hx => by have := h x (interior_subset hx); linarith)
  have cv : ConvexOn ℝ (Icc a c) (fun x => f x + M * x ^ 2 / 2) := by
    refine MonotoneOn.convexOn_of_deriv (convex_Icc a c)
      (fun x hx => (dg x hx).continuousAt.continuousWithinAt)
      (fun x hx => (dg x (interior_subset hx)).differentiableAt.differentiableWithinAt) ?_
    intro x hx y hy xy
    rw [(dg x (interior_subset hx)).deriv, (dg y (interior_subset hy)).deriv]
    exact mono (interior_subset hx) (interior_subset hy) xy
  have ca : 0 < c - a := by linarith
  set p := (q - a) / (c - a) with hp
  have p0 : 0 ≤ p := div_nonneg (by linarith) ca.le
  have p1 : p ≤ 1 := by rw [hp, div_le_one ca]; linarith
  have e : p * (c - a) = q - a := div_mul_cancel₀ _ ca.ne'
  have k := cv.2 (left_mem_Icc.2 ac.le) (right_mem_Icc.2 ac.le) (show 0 ≤ 1 - p by linarith) p0
    (sub_add_cancel 1 p)
  simp only [smul_eq_mul] at k
  have eq : (1 - p) * a + p * c = q := by linear_combination e
  rw [eq] at k
  have sq : M * ((1 - p) * a ^ 2 + p * c ^ 2 - q ^ 2) = M * (p * (1 - p)) * (c - a) ^ 2 := by
    rw [← eq]; ring
  have pp : p * (1 - p) ≤ 1 / 4 := by
    have := sq_nonneg (p - 1 / 2)
    linarith
  have t := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left pp M0) (sq_nonneg (c - a))
  linarith

/-- `E'` on the range -/
lemma s15_Ed {x : ℝ} (x0 : 0.28 ≤ x) (x1 : x ≤ 0.414) : ∃ e : ℝ, HasDerivAt ps_E e x ∧ e ≤ 7.5 := by
  have p1 : 0 < 1 - 0.89 * x := by linarith
  have p2 : 0 < 2 - 2.67 * x := by linarith
  have p3 : 0 < 1.126 - x := by linarith
  set h : ℝ → ℝ := fun q => log 2.2 + log (1 - 0.89 * q) - log (2 - 2.67 * q) - 0.006 / (2 - 2.67 * q) with hh
  set g : ℝ → ℝ := fun q => 1.126 / (1.126 - q) ^ 2 with hg
  have dh : HasDerivAt h (-0.89 / (1 - 0.89 * x) + 2.67 / (2 - 2.67 * x) - 0.006 * 2.67 / (2 - 2.67 * x) ^ 2) x := by
    have a := (((hasDerivAt_id x).const_mul 0.89).const_sub 1).log p1.ne'
    have b := ((hasDerivAt_id x).const_mul 2.67).const_sub 2
    have c := b.log p2.ne'
    have d := (hasDerivAt_const x (0.006:ℝ)).div b p2.ne'
    refine (((a.const_add (log 2.2)).sub c).sub d).congr_deriv ?_
    simp only [id_eq, mul_one]
    ring
  have dg : HasDerivAt g (2.252 / (1.126 - x) ^ 3) x := by
    have a := ((hasDerivAt_id x).const_sub 1.126).pow 2
    have := (hasDerivAt_const x (1.126:ℝ)).div a (pow_ne_zero 2 p3.ne')
    refine this.congr_deriv ?_
    have := p3.ne'
    simp only [id_eq, Pi.pow_apply, Nat.cast_ofNat, Nat.add_one_sub_one, pow_one]
    rw [div_eq_div_iff (pow_ne_zero 2 (pow_ne_zero 2 this)) (pow_ne_zero 3 this)]
    ring
  have eE : ps_E =ᶠ[nhds x] fun q => g q * h q := by
    filter_upwards [Ioo_mem_nhds (show 0 < x by linarith) (show x < 0.6 by linarith)] with q hq
    have q1 : 0 < 1 - 0.89 * q := by linarith [hq.2]
    have q2 : 0 < 2 - 2.67 * q := by linarith [hq.2]
    simp only [ps_E, hg, hh]
    rw [log_div (mul_ne_zero (by norm_num) q1.ne') q2.ne', log_mul (by norm_num) q1.ne']
  refine ⟨_, (dg.mul dh).congr_of_eventuallyEq eE, ?_⟩
  have hx : h x ≤ 0.445 := by
    have e : h x = log (2.2 * (1 - 0.89 * x) / (2 - 2.67 * x)) - 0.006 / (2 - 2.67 * x) := by
      simp only [hh]
      rw [log_div (mul_ne_zero (by norm_num) p1.ne') p2.ne', log_mul (by norm_num) p1.ne']
    have a1 : 2.2 * (1 - 0.89 * x) / (2 - 2.67 * x) ≤ 1.56 := by
      rw [div_le_iff₀ p2]; linarith
    have a2 : log 1.56 ≤ 0.445 := si_lub (by norm_num) (by norm_num)
    have a3 := log_le_log (div_pos (mul_pos (by norm_num) p1) p2) a1
    have a4 : 0 ≤ 0.006 / (2 - 2.67 * x) := div_nonneg (by norm_num) p2.le
    rw [e]
    linarith
  have g1 : g x ≤ 2.23 := by
    have q := pow_le_pow_left₀ (show (0:ℝ) ≤ 0.712 by norm_num) (show 0.712 ≤ 1.126 - x by linarith) 2
    simp only [hg]
    rw [div_le_iff₀ (pow_pos p3 2)]
    linarith
  have g2 : 2.252 / (1.126 - x) ^ 3 ≤ 6.25 := by
    have q := pow_le_pow_left₀ (show (0:ℝ) ≤ 0.712 by norm_num) (show 0.712 ≤ 1.126 - x by linarith) 3
    rw [div_le_iff₀ (pow_pos p3 3)]
    linarith
  have g0 : 0 ≤ g x := div_nonneg (by norm_num) (sq_nonneg _)
  have g20 : 0 ≤ 2.252 / (1.126 - x) ^ 3 := div_nonneg (by norm_num) (pow_pos p3 3).le
  have h1 : -0.89 / (1 - 0.89 * x) + 2.67 / (2 - 2.67 * x) - 0.006 * 2.67 / (2 - 2.67 * x) ^ 2 ≤ 2.1 := by
    have a : -0.89 / (1 - 0.89 * x) ≤ -1.15 := by rw [div_le_iff₀ p1]; linarith
    have b : 2.67 / (2 - 2.67 * x) ≤ 3.0 := by rw [div_le_iff₀ p2]; linarith
    have c : 0 ≤ 0.006 * 2.67 / (2 - 2.67 * x) ^ 2 := div_nonneg (by norm_num) (sq_nonneg _)
    linarith
  have t1 := (mul_le_mul_of_nonneg_left hx g20).trans (mul_le_mul_of_nonneg_right g2 (by norm_num))
  have t2 := (mul_le_mul_of_nonneg_left h1 g0).trans (mul_le_mul_of_nonneg_right g1 (by norm_num))
  linarith

/-- the second derivative of `log (1/F - c₀)` -/
lemma s15_lF {F F1 F2 c0 M : ℝ} (F0 : 0 < F) (a : 0 < 1 - c0 * F) (a2 : 0 < 1 - 2 * c0 * F) (M0 : 0 ≤ M)
    (h : F2 ^ 2 ≤ 4 * (1 - 2 * c0 * F) * F1 ^ 2 * M) :
    -M ≤ -F2 / (F * (1 - c0 * F)) + F1 ^ 2 * (1 - 2 * c0 * F) / (F * (1 - c0 * F)) ^ 2 := by
  have p : 0 < F * (1 - c0 * F) := mul_pos F0 a
  obtain ⟨z, hz⟩ : ∃ z : ℝ, z = (F * (1 - c0 * F))⁻¹ := ⟨_, rfl⟩
  have e : -F2 / (F * (1 - c0 * F)) + F1 ^ 2 * (1 - 2 * c0 * F) / (F * (1 - c0 * F)) ^ 2
      = -F2 * z + F1 ^ 2 * (1 - 2 * c0 * F) * z ^ 2 := by
    rw [hz, inv_pow, div_eq_mul_inv, div_eq_mul_inv]
  rw [e]
  obtain ⟨k, hk⟩ : ∃ k : ℝ, k = F1 ^ 2 * (1 - 2 * c0 * F) := ⟨_, rfl⟩
  rw [← hk]
  have k0 : 0 ≤ k := hk ▸ mul_nonneg (sq_nonneg _) a2.le
  have h' : F2 ^ 2 ≤ 4 * k * M := by rw [hk]; linarith
  rcases k0.lt_or_eq with kp | kz
  · have t := sq_nonneg (2 * k * z - F2)
    have m : 0 ≤ (4 * k) * (M + (-F2 * z + k * z ^ 2)) := by linarith
    have := nonneg_of_mul_nonneg_right m (by linarith)
    linarith
  · have f : F2 = 0 := by
      rw [← kz, mul_zero, zero_mul] at h'
      exact pow_eq_zero_iff two_ne_zero |>.1 (le_antisymm h' (sq_nonneg _))
    rw [f, ← kz]
    linarith

/-- FOUR-RISE, conclusion: one interpolation rule -/
lemma s15_interp {L F F1 F2 : ℝ → ℝ}
    {n n0 K a c q c0 MF M B0 Bs D0 Ds ρ E0 Fac J Ya Yc C : ℝ}
    (n00 : 0.10 ≤ n) (n1 : n ≤ 0.15) (nn : 0 ≤ n0)
    (a0 : 0.28 ≤ a) (ac : a < c) (c1 : c ≤ 0.414) (aq : a ≤ q) (qc : q ≤ c)
    (L0 : ∀ x, 0 < L x)
    (hL : ∀ x, 0.28 ≤ x → x ≤ 0.429 → log (L x) = K + ps_G x - (n0 * log x + log (1 - x / (2.2:ℝ) ^ n)) / n)
    (d1 : ∀ x ∈ Icc a c, HasDerivAt F (F1 x) x) (d2 : ∀ x ∈ Icc a c, HasDerivAt F1 (F2 x) x)
    (F0 : ∀ x ∈ Icc a c, 0 < F x) (Fc : ∀ x ∈ Icc a c, 0 < 1 - c0 * F x)
    (hF : ∀ x ∈ Icc a c, -MF ≤ -F2 x / (F x * (1 - c0 * F x))
      + F1 x ^ 2 * (1 - 2 * c0 * F x) / (F x * (1 - c0 * F x)) ^ 2)
    (D0a : ∀ x ∈ Icc a c, 0 < D0 - Ds * x) (Bc : 0 < B0 - Bs * c) (Bs0 : 0 ≤ Bs)
    (C0 : C ≤ (2.2:ℝ) ^ n) (cC : c < C)
    (M0 : 0 ≤ M) (hM : 7.5 + (2 + n0 / n) / a ^ 2 + 1 / (n * (C - c) ^ 2) + MF ≤ M)
    (hρ : log (B0 - Bs * a) - log (B0 - Bs * c) ≤ ρ)
    (hFac : M * (c - a) ^ 2 / 8 + ρ ^ 2 / 8 - E0 ≤ log Fac) (Fac0 : 0 < Fac) (J0 : 0 < J)
    (Yga : exp E0 * n ^ 2 * a ^ 2 / L a ≤ Ya) (Ygc : exp E0 * n ^ 2 * c ^ 2 / L c ≤ Yc)
    (ea : Ya * ((B0 - Bs * a) / (D0 - Ds * a)) * (1 - c0 * F a) * Fac < J * F a)
    (ec : Yc * ((B0 - Bs * c) / (D0 - Ds * c)) * (1 - c0 * F c) * Fac < J * F c) :
    n ^ 2 * q ^ 2 / L q * ((B0 - Bs * q) / (D0 - Ds * q)) * (1 - c0 * F q) < J * F q := by
  have np : 0 < n := by linarith
  have ca : 0 < c - a := by linarith
  have qm : q ∈ Icc a c := ⟨aq, qc⟩
  have Bp : ∀ x ∈ Icc a c, 0 < B0 - Bs * x := fun x hx => by
    have := mul_le_mul_of_nonneg_left hx.2 Bs0
    linarith
  obtain ⟨C2, hC2⟩ : ∃ C2 : ℝ, C2 = (2.2:ℝ) ^ n := ⟨_, rfl⟩
  have cC2 : c < C2 := hC2 ▸ lt_of_lt_of_le cC C0
  set g : ℝ → ℝ := fun x => 2 * log x - (K + ps_G x - (n0 * log x + log (1 - x / C2)) / n)
    - log (D0 - Ds * x) + (log (1 - c0 * F x) - log (F x)) with hg
  set g1 : ℝ → ℝ := fun x => 2 / x - (ps_E x + (1 / (C2 - x) - n0 / x) / n) + Ds / (D0 - Ds * x)
    + -F1 x / (F x * (1 - c0 * F x)) with hg1
  have dg : ∀ x ∈ Icc a c, HasDerivAt g (g1 x) x := fun x hx => by
    have x0 : 0 < x := by linarith [hx.1]
    have h1 := (hasDerivAt_log x0.ne').const_mul 2
    have h2 := s15_Fd (n0 := n0) (K := K) n00 n1 (a0.trans hx.1) (show x ≤ 0.429 by linarith [hx.2])
    rw [← hC2] at h2
    have h3 := (((hasDerivAt_id x).const_mul Ds).const_sub D0).log (D0a x hx).ne'
    have h4 := (((d1 x hx).const_mul c0).const_sub 1).log (Fc x hx).ne'
    have h5 := (d1 x hx).log (F0 x hx).ne'
    refine (((h1.sub h2).sub h3).add (h4.sub h5)).congr_deriv ?_
    have f1 := (F0 x hx).ne'
    have f2 := (Fc x hx).ne'
    have eF : -(c0 * F1 x) / (1 - c0 * F x) - F1 x / F x = -F1 x / (F x * (1 - c0 * F x)) := by
      rw [div_sub_div _ _ f2 f1, mul_comm (1 - c0 * F x) (F x)]
      congr 1
      ring
    simp only [hg1, id_eq, mul_one]
    rw [eF]
    ring
  have d2g : ∀ x ∈ Icc a c, ∃ y : ℝ, HasDerivAt g1 y x ∧ -M ≤ y := fun x hx => by
    have x0 : 0 < x := by linarith [hx.1]
    have Cx : 0 < C2 - x := by linarith [hx.2]
    obtain ⟨e, de, eb⟩ := s15_Ed (a0.trans hx.1) (hx.2.trans c1)
    have Dp := D0a x hx
    have Fp := F0 x hx
    have Ap := Fc x hx
    have h1 := (hasDerivAt_const x (2:ℝ)).div (hasDerivAt_id x) x0.ne'
    have h2 := (hasDerivAt_const x (1:ℝ)).div ((hasDerivAt_id x).const_sub C2) Cx.ne'
    have h3 := (hasDerivAt_const x n0).div (hasDerivAt_id x) x0.ne'
    have h4 := (hasDerivAt_const x Ds).div (((hasDerivAt_id x).const_mul Ds).const_sub D0) Dp.ne'
    have h5 := (d2 x hx).neg.div ((d1 x hx).mul (((d1 x hx).const_mul c0).const_sub 1)) (mul_pos Fp Ap).ne'
    have t := (((h1.sub (de.add ((h2.sub h3).div_const n))).add h4).add h5)
    refine ⟨_, t, ?_⟩
    have lF := hF x hx
    have eF : (-F2 x * (F x * (1 - c0 * F x)) - -F1 x * (F1 x * (1 - c0 * F x) + F x * -(c0 * F1 x)))
        / (F x * (1 - c0 * F x)) ^ 2 = -F2 x / (F x * (1 - c0 * F x))
        + F1 x ^ 2 * (1 - 2 * c0 * F x) / (F x * (1 - c0 * F x)) ^ 2 := by
      have e : -F2 x / (F x * (1 - c0 * F x))
          = -F2 x * (F x * (1 - c0 * F x)) / (F x * (1 - c0 * F x)) ^ 2 := by
        rw [sq, mul_div_mul_right _ _ (mul_pos Fp Ap).ne']
      rw [e, ← add_div]
      congr 1
      ring
    have p1 : 2 / x ^ 2 + n0 / n / x ^ 2 ≤ (2 + n0 / n) / a ^ 2 := by
      rw [← add_div]
      exact div_le_div_of_nonneg_left (add_nonneg (by norm_num) (div_nonneg nn np.le))
        (pow_pos (by linarith) 2) (pow_le_pow_left₀ (by linarith) hx.1 2)
    have p2 : 1 / (C2 - x) ^ 2 / n ≤ 1 / (n * (C - c) ^ 2) := by
      rw [div_div, mul_comm]
      have le : C - c ≤ C2 - x := by
        have := hx.2
        linarith
      exact one_div_le_one_div_of_le (mul_pos np (pow_pos (by linarith) 2))
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by linarith) le 2) np.le)
    have p3 : 0 ≤ Ds ^ 2 / (D0 - Ds * x) ^ 2 := div_nonneg (sq_nonneg _) (sq_nonneg _)
    have e1 : (0 * x - 2 * 1) / x ^ 2 = -(2 / x ^ 2) := by ring
    have e2 : ((0 * (C2 - x) - 1 * -1) / (C2 - x) ^ 2 - (0 * x - n0 * 1) / x ^ 2) / n
        = 1 / (C2 - x) ^ 2 / n + n0 / n / x ^ 2 := by ring
    have e3 : (0 * (D0 - Ds * x) - Ds * -(Ds * 1)) / (D0 - Ds * x) ^ 2 = Ds ^ 2 / (D0 - Ds * x) ^ 2 := by ring
    simp only [id_eq, Pi.neg_apply, Pi.mul_apply]
    rw [eF, e1, e2, e3]
    linarith
  choose! g2 hg2 using d2g
  have S := s15_semi (f := g) (f1 := g1) (f2 := g2) (q := q) (M := M) ac aq qc M0 dg
    (fun x hx => (hg2 x hx).1) (fun x hx => (hg2 x hx).2)
  set p := (q - a) / (c - a) with hp
  have p0 : 0 ≤ p := div_nonneg (by linarith) ca.le
  have p1 : p ≤ 1 := by rw [hp, div_le_one ca]; linarith
  have pe : p * (c - a) = q - a := div_mul_cancel₀ _ ca.ne'
  have Ba := Bp a (left_mem_Icc.2 ac.le)
  have H : log (B0 - Bs * q) ≤ (1 - p) * log (B0 - Bs * a) + p * log (B0 - Bs * c) + ρ ^ 2 / 8 := by
    obtain ⟨z, hz⟩ : ∃ z : ℝ, z = log (B0 - Bs * c) - log (B0 - Bs * a) := ⟨_, rfl⟩
    have ez : exp z = (B0 - Bs * c) / (B0 - Bs * a) := by rw [hz, exp_sub, exp_log Bc, exp_log Ba]
    have eq : B0 - Bs * q = (B0 - Bs * a) * (1 - p + p * exp z) := by
      have m : (B0 - Bs * a) * ((B0 - Bs * c) / (B0 - Bs * a)) = B0 - Bs * c := mul_div_cancel₀ _ Ba.ne'
      rw [ez]
      linear_combination (-p) * m + Bs * pe
    have dp : 0 < 1 - p + p * exp z := by
      have : 0 < (B0 - Bs * a) * (1 - p + p * exp z) := eq ▸ Bp q qm
      exact pos_of_mul_pos_right this Ba.le
    have h := s15_hoeff (z := z) p0 p1
    have z1 : z ≤ 0 := by
      have := log_le_log Bc (show B0 - Bs * c ≤ B0 - Bs * a by
        have := mul_le_mul_of_nonneg_left ac.le Bs0
        linarith)
      linarith
    have z2 : z ^ 2 ≤ ρ ^ 2 := by
      have := pow_le_pow_left₀ (show 0 ≤ -z by linarith) (show -z ≤ ρ by linarith) 2
      rwa [neg_sq] at this
    have ezz : log (B0 - Bs * c) = log (B0 - Bs * a) + z := by rw [hz]; ring
    rw [eq, log_mul Ba.ne' dp.ne', ezz]
    linarith
  have tot : ∀ x ∈ Icc a c, log (n ^ 2 * x ^ 2 / L x * ((B0 - Bs * x) / (D0 - Ds * x)) * (1 - c0 * F x) / F x)
      = 2 * log n + g x + log (B0 - Bs * x) := by
    intro x hx
    have x0 : 0 < x := by linarith [hx.1]
    have Bx := Bp x hx
    have Dx := D0a x hx
    have Fx := F0 x hx
    have Ax := Fc x hx
    have Lx := L0 x
    have n2 : 0 < n ^ 2 * x ^ 2 := mul_pos (pow_pos np 2) (pow_pos x0 2)
    rw [log_div (mul_pos (mul_pos (div_pos n2 Lx) (div_pos Bx Dx)) Ax).ne' Fx.ne',
      log_mul (mul_pos (div_pos n2 Lx) (div_pos Bx Dx)).ne' Ax.ne',
      log_mul (div_pos n2 Lx).ne' (div_pos Bx Dx).ne', log_div n2.ne' Lx.ne', log_div Bx.ne' Dx.ne',
      log_mul (pow_pos np 2).ne' (pow_pos x0 2).ne', log_pow, log_pow,
      hL x (a0.trans hx.1) (by linarith [hx.2])]
    simp only [hg, hC2, Nat.cast_ofNat]
    ring
  have ep : ∀ x ∈ Icc a c, ∀ Y : ℝ, exp E0 * n ^ 2 * x ^ 2 / L x ≤ Y →
      Y * ((B0 - Bs * x) / (D0 - Ds * x)) * (1 - c0 * F x) * Fac < J * F x →
      2 * log n + g x + log (B0 - Bs * x) < log J - E0 - log Fac := by
    intro x hx Y hY e
    have x0 : 0 < x := by linarith [hx.1]
    have Bx := Bp x hx
    have Dx := D0a x hx
    have Fx := F0 x hx
    have Ax := Fc x hx
    have Lx := L0 x
    rw [← tot x hx]
    obtain ⟨V, hV⟩ : ∃ V : ℝ, V = n ^ 2 * x ^ 2 / L x * ((B0 - Bs * x) / (D0 - Ds * x)) * (1 - c0 * F x) / F x :=
      ⟨_, rfl⟩
    rw [← hV]
    have Vp : 0 < V := hV ▸ div_pos (mul_pos (mul_pos (div_pos (mul_pos (pow_pos np 2) (pow_pos x0 2)) Lx)
      (div_pos Bx Dx)) Ax) Fx
    have lt : exp E0 * V * Fac < J := by
      have m : exp E0 * V * F x
          = (exp E0 * n ^ 2 * x ^ 2 / L x) * ((B0 - Bs * x) / (D0 - Ds * x)) * (1 - c0 * F x) := by
        have v : V * F x = n ^ 2 * x ^ 2 / L x * ((B0 - Bs * x) / (D0 - Ds * x)) * (1 - c0 * F x) := by
          rw [hV, div_mul_cancel₀ _ Fx.ne']
        rw [mul_assoc, v]
        ring
      have le : exp E0 * V * F x ≤ Y * ((B0 - Bs * x) / (D0 - Ds * x)) * (1 - c0 * F x) := by
        rw [m]
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hY (div_pos Bx Dx).le) Ax.le
      have : (exp E0 * V * Fac) * F x < J * F x := by
        have := mul_le_mul_of_nonneg_right le Fac0.le
        linarith
      exact lt_of_mul_lt_mul_right this Fx.le
    have := log_lt_log (mul_pos (mul_pos (exp_pos _) Vp) Fac0) lt
    rw [log_mul (mul_pos (exp_pos _) Vp).ne' Fac0.ne', log_mul (exp_pos _).ne' Vp.ne', log_exp] at this
    linarith
  have Ea := ep a (left_mem_Icc.2 ac.le) Ya Yga ea
  have Ec := ep c (right_mem_Icc.2 ac.le) Yc Ygc ec
  have Q : 2 * log n + g q + log (B0 - Bs * q) < log J := by
    have comb : (1 - p) * (2 * log n + g a + log (B0 - Bs * a)) + p * (2 * log n + g c + log (B0 - Bs * c))
        < log J - E0 - log Fac := by
      rcases p0.lt_or_eq with h | h
      · have := mul_le_mul_of_nonneg_left Ea.le (show 0 ≤ 1 - p by linarith)
        have := mul_lt_mul_of_pos_left Ec h
        linarith
      · rw [← h]
        linarith
    linarith
  rw [← tot q qm] at Q
  have x0 : 0 < q := by linarith
  have Vp : 0 < n ^ 2 * q ^ 2 / L q * ((B0 - Bs * q) / (D0 - Ds * q)) * (1 - c0 * F q) / F q :=
    div_pos (mul_pos (mul_pos (div_pos (mul_pos (pow_pos np 2) (pow_pos x0 2)) (L0 q))
      (div_pos (Bp q qm) (D0a q qm))) (Fc q qm)) (F0 q qm)
  have := (log_lt_log_iff Vp J0).1 Q
  rwa [div_lt_iff₀ (F0 q qm)] at this

end Smol1
