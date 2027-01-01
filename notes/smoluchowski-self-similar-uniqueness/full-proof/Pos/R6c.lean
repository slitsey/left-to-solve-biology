import Pos.R9c
/-! R6: the ceiling `Q ≤ .46` and the gamma ratio. -/
open MeasureTheory Set Filter Topology Real Bio.smoluchowski_self_similar_uniqueness
namespace Smol1
noncomputable section

lemma r6_log5 : (1.6:ℝ) ≤ log 5 := by
  rw [le_log_iff_exp_le (by norm_num)]
  refine le_of_pow_le_pow_left₀ (n := 5) (by norm_num) (by norm_num) ?_
  rw [← exp_nat_mul, show ((5:ℕ):ℝ) * 1.6 = ((8:ℕ):ℝ) * 1 by norm_num, exp_nat_mul]
  refine (pow_le_pow_left₀ (exp_pos 1).le exp_one_lt_d9.le 8).trans ?_
  norm_num

def r6h (v : ℝ) : ℝ := log (16 + 12 * v + 5 * v ^ 2) - v - log (16 - 4 * v)

lemma r6_hd {v : ℝ} (v0 : 0 ≤ v) (v4 : v < 4) :
    HasDerivAt r6h (v * (v - 1) * (5 * v - 8) / ((16 + 12 * v + 5 * v ^ 2) * (4 - v))) v := by
  have p1 : 0 < 16 + 12 * v + 5 * v ^ 2 := by nlinarith only [v0, sq_nonneg v]
  have p2 : 0 < 16 - 4 * v := by linarith
  have h1 : HasDerivAt (fun v : ℝ => 16 + 12 * v + 5 * v ^ 2) (12 + 10 * v) v := by
    have h := (((hasDerivAt_id v).const_mul 12).const_add 16).add (((hasDerivAt_id v).pow 2).const_mul 5)
    exact h.congr_deriv (by simp only [id, Nat.cast_ofNat]; ring)
  have h2 : HasDerivAt (fun v : ℝ => 16 - 4 * v) (-4) v := by
    have h := ((hasDerivAt_id v).const_mul 4).const_sub 16
    exact h.congr_deriv (by ring)
  have h := ((h1.log p1.ne').sub (hasDerivAt_id v)).sub (h2.log p2.ne')
  refine h.congr_deriv ?_
  have : 4 - v ≠ 0 := by linarith
  have := p1.ne'
  rw [show 16 - 4 * v = 4 * (4 - v) by ring]
  field_simp
  ring

lemma r6_h0 {v : ℝ} (v0 : 0 ≤ v) (v4 : v < 4) : 0 ≤ r6h v := by
  have cont : ∀ x y : ℝ, 0 ≤ x → y < 4 → ContinuousOn r6h (Icc x y) := fun x y hx hy z hz =>
    (r6_hd (hx.trans hz.1) (hz.2.trans_lt hy)).continuousAt.continuousWithinAt
  have den : ∀ z : ℝ, 0 ≤ z → z < 4 → 0 ≤ (16 + 12 * z + 5 * z ^ 2) * (4 - z) := fun z z0 z4 =>
    mul_nonneg (by nlinarith only [z0, sq_nonneg z]) (by linarith)
  have low : 0 ≤ r6h 1.6 := by
    have e : r6h 1.6 = log 5 - 1.6 := by
      unfold r6h
      rw [show (16:ℝ) + 12 * 1.6 + 5 * 1.6 ^ 2 = 5 * (16 - 4 * 1.6) by norm_num,
        log_mul (by norm_num) (by norm_num)]
      ring
    rw [e]; linarith only [r6_log5]
  rcases le_total v 1 with h | h
  · have m : MonotoneOn r6h (Icc 0 1) := by
      refine monotoneOn_of_hasDerivWithinAt_nonneg (f' := fun v => v * (v - 1) * (5 * v - 8)
        / ((16 + 12 * v + 5 * v ^ 2) * (4 - v))) (convex_Icc _ _) (cont 0 1 le_rfl (by norm_num))
        (fun z hz => ?_) (fun z hz => ?_)
      · rw [interior_Icc] at hz; exact (r6_hd hz.1.le (by linarith [hz.2])).hasDerivWithinAt
      · rw [interior_Icc] at hz
        refine div_nonneg ?_ (den z hz.1.le (by linarith [hz.2]))
        exact mul_nonneg_of_nonpos_of_nonpos (mul_nonpos_of_nonneg_of_nonpos hz.1.le (by linarith [hz.2])) (by linarith [hz.2])
    have := m ⟨le_rfl, zero_le_one⟩ ⟨v0, h⟩ v0
    have e : r6h 0 = 0 := by unfold r6h; norm_num
    linarith
  rcases le_total v 1.6 with h' | h'
  · have m : AntitoneOn r6h (Icc 1 1.6) := by
      refine antitoneOn_of_hasDerivWithinAt_nonpos (f' := fun v => v * (v - 1) * (5 * v - 8)
        / ((16 + 12 * v + 5 * v ^ 2) * (4 - v))) (convex_Icc _ _) (cont 1 1.6 zero_le_one (by norm_num))
        (fun z hz => ?_) (fun z hz => ?_)
      · rw [interior_Icc] at hz; exact (r6_hd (by linarith [hz.1]) (by linarith [hz.2])).hasDerivWithinAt
      · rw [interior_Icc] at hz
        refine div_nonpos_of_nonpos_of_nonneg ?_ (den z (by linarith [hz.1]) (by linarith [hz.2]))
        exact mul_nonpos_of_nonneg_of_nonpos (mul_nonneg (by linarith [hz.1]) (by linarith [hz.1])) (by linarith [hz.2])
    exact low.trans (m ⟨h, h'⟩ ⟨by norm_num, le_rfl⟩ h')
  · have m : MonotoneOn r6h (Icc 1.6 v) := by
      refine monotoneOn_of_hasDerivWithinAt_nonneg (f' := fun v => v * (v - 1) * (5 * v - 8)
        / ((16 + 12 * v + 5 * v ^ 2) * (4 - v))) (convex_Icc _ _) (cont 1.6 v (by norm_num) v4)
        (fun z hz => ?_) (fun z hz => ?_)
      · rw [interior_Icc] at hz; exact (r6_hd (by linarith [hz.1]) (hz.2.trans v4)).hasDerivWithinAt
      · rw [interior_Icc] at hz
        refine div_nonneg ?_ (den z (by linarith [hz.1]) (hz.2.trans v4))
        exact mul_nonneg (mul_nonneg (by linarith [hz.1]) (by linarith [hz.1])) (by linarith [hz.1])
    exact low.trans (m ⟨le_rfl, h'⟩ ⟨h', le_rfl⟩ h')

lemma r6_ker {v : ℝ} (v0 : 0 < v) : (16 + 5 * v) * ed v ≤ 9 * v * k0 v := by
  have key : exp v * (16 - 4 * v) ≤ 16 + 12 * v + 5 * v ^ 2 := by
    rcases lt_or_ge v 4 with h | h
    · have p1 : 0 < 16 + 12 * v + 5 * v ^ 2 := by nlinarith only [v0, sq_nonneg v]
      have p2 : 0 < 16 - 4 * v := by linarith
      have H := r6_h0 v0.le h
      unfold r6h at H
      have := exp_le_exp.2 (show v + log (16 - 4 * v) ≤ log (16 + 12 * v + 5 * v ^ 2) by linarith only [H])
      rwa [exp_add, exp_log p2, exp_log p1] at this
    · have : exp v * (16 - 4 * v) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (exp_pos v).le (by linarith)
      nlinarith only [this, v0, sq_nonneg v]
  have e : exp (-v) * exp v = 1 := by rw [← exp_add, neg_add_cancel, exp_zero]
  refine le_of_mul_le_mul_right ?_ (exp_pos v)
  have l : (16 + 5 * v) * ed v * exp v = (16 + 5 * v) * (exp v - (1 + v)) := by
    unfold ed; linear_combination (-(16 + 5 * v) * (1 + v)) * e
  have r : 9 * v * k0 v * exp v = 9 * v * (exp v - 1) := by
    unfold k0; linear_combination (-9 * v) * e
  rw [l, r]; nlinarith only [key]

def r6Z (a : ℝ) : ℝ := 9 * (a / 16) ^ a * ((1 - a) / 5) ^ (1 - a)

lemma r6_ceil {v a : ℝ} (v0 : 0 < v) (a0 : 0 < a) (a1 : a < 1) : ed v ≤ r6Z a * v ^ a * k0 v := by
  set n := 1 - a with hn
  have n0 : 0 < n := by linarith
  have am := geom_mean_le_arith_mean2_weighted a0.le n0.le (div_pos (by norm_num : (0:ℝ) < 16) a0).le
    (div_pos (by positivity : (0:ℝ) < 5 * v) n0).le (by linarith)
  have am' : (16 / a) ^ a * (5 * v / n) ^ n ≤ 16 + 5 * v := am.trans_eq (by field_simp)
  have k : 0 < k0 v := k0_pos v0
  have X0 : 0 < (16 / a) ^ a * (5 * v / n) ^ n :=
    mul_pos (rpow_pos_of_pos (by positivity) _) (rpow_pos_of_pos (by positivity) _)
  have e : r6Z a * v ^ a * ((16 / a) ^ a * (5 * v / n) ^ n) = 9 * v := by
    have h1 : (a / 16) ^ a * (16 / a) ^ a = 1 := by
      rw [← mul_rpow (by positivity) (by positivity), show a / 16 * (16 / a) = 1 by field_simp, one_rpow]
    have h2 : (n / 5) ^ n * (5 * v / n) ^ n = v ^ n := by
      rw [← mul_rpow (by positivity) (by positivity), show n / 5 * (5 * v / n) = v by field_simp]
    have h3 : v ^ a * v ^ n = v := by rw [← rpow_add v0, show a + n = 1 by linarith, rpow_one]
    unfold r6Z; rw [← hn]
    linear_combination (9 * v ^ a * (n / 5) ^ n * (5 * v / n) ^ n) * h1 + (9 * v ^ a) * h2 + 9 * h3
  have Z0 : 0 ≤ r6Z a * v ^ a := by
    unfold r6Z; rw [← hn]; positivity
  have h := (mul_le_mul_of_nonneg_right am' (show 0 ≤ ed v by
    have H := ad_third v0
    have : (16 + 5 * v) * 0 ≤ (16 + 5 * v) * ed v := by
      have hE : 0 ≤ ed v := by
        unfold ed
        have h1 := add_one_le_exp v
        have h2 : exp (-v) * exp v = 1 := by rw [← exp_add, neg_add_cancel, exp_zero]
        nlinarith only [h1, h2, exp_pos (-v)]
      exact mul_le_mul_of_nonneg_left hE (by linarith)
    exact le_of_mul_le_mul_left this (by linarith))).trans (r6_ker v0)
  refine le_of_mul_le_mul_left (le_trans h (le_of_eq ?_)) X0
  linear_combination (-(k0 v)) * e

lemma r6_Z46 {a : ℝ} (h : 0.6 ≤ a) (h' : a ≤ 2 / 3) : r6Z a ≤ 0.46 := by
  obtain ⟨F, hF⟩ : ∃ F : ℝ → ℝ, F = fun a => a * log a + (1 - a) * log (1 - a) + (log 9 - a * log 16 - (1 - a) * log 5) :=
    ⟨_, rfl⟩
  have eZ : ∀ x : ℝ, 0 < x → x < 1 → r6Z x = exp (F x) := by
    intro x x0 x1
    have n0 : 0 < 1 - x := by linarith
    unfold r6Z
    rw [hF, rpow_def_of_pos (by positivity), rpow_def_of_pos (by positivity),
      log_div x0.ne' (by norm_num), log_div n0.ne' (by norm_num)]
    conv_lhs => rw [← exp_log (show (0:ℝ) < 9 by norm_num)]
    rw [← exp_add, ← exp_add]
    congr 1; ring
  have p : ∀ x : ℝ, x = 0.6 ∨ x = 2 / 3 → F x ≤ log 0.46 := by
    intro x hx
    have x0 : 0 < x := by rcases hx with rfl | rfl <;> norm_num
    have x1 : x < 1 := by rcases hx with rfl | rfl <;> norm_num
    rw [le_log_iff_exp_le (by norm_num), ← eZ x x0 x1]
    rcases hx with rfl | rfl
    · refine le_of_pow_le_pow_left₀ (n := 5) (by norm_num) (by norm_num) ?_
      unfold r6Z
      rw [mul_pow, mul_pow, ← rpow_mul_natCast (by norm_num), ← rpow_mul_natCast (by norm_num),
        show (0.6:ℝ) * ((5:ℕ):ℝ) = ((3:ℕ):ℝ) by norm_num, show (1 - 0.6:ℝ) * ((5:ℕ):ℝ) = ((2:ℕ):ℝ) by norm_num,
        rpow_natCast, rpow_natCast]
      norm_num
    · refine le_of_pow_le_pow_left₀ (n := 3) (by norm_num) (by norm_num) ?_
      unfold r6Z
      rw [mul_pow, mul_pow, ← rpow_mul_natCast (by norm_num), ← rpow_mul_natCast (by norm_num),
        show (2 / 3:ℝ) * ((3:ℕ):ℝ) = ((2:ℕ):ℝ) by norm_num, show (1 - 2 / 3:ℝ) * ((3:ℕ):ℝ) = ((1:ℕ):ℝ) by norm_num,
        rpow_natCast, rpow_natCast]
      norm_num
  have a0 : 0 < a := by linarith
  have a1 : a < 1 := by linarith
  rw [eZ a a0 a1, ← exp_log (show (0:ℝ) < 0.46 by norm_num), exp_le_exp]
  obtain ⟨s, hs⟩ : ∃ s : ℝ, s = (a - 0.6) / (2 / 3 - 0.6) := ⟨_, rfl⟩
  have s0 : 0 ≤ s := by rw [hs]; exact div_nonneg (by linarith) (by norm_num)
  have s1 : s ≤ 1 := by rw [hs, div_le_one (by norm_num)]; linarith
  have ea : a = (1 - s) * 0.6 + s * (2 / 3) := by rw [hs]; ring
  have en : 1 - a = (1 - s) * (1 - 0.6) + s * (1 - 2 / 3) := by rw [ea]; ring
  have c1 := Real.convexOn_mul_log.2 (show (0.6:ℝ) ∈ Ici 0 by norm_num) (show (2 / 3:ℝ) ∈ Ici 0 by norm_num)
    (sub_nonneg.2 s1) s0 (sub_add_cancel 1 s)
  have c2 := Real.convexOn_mul_log.2 (show (1 - 0.6:ℝ) ∈ Ici 0 by norm_num) (show (1 - 2 / 3:ℝ) ∈ Ici 0 by norm_num)
    (sub_nonneg.2 s1) s0 (sub_add_cancel 1 s)
  simp only [smul_eq_mul] at c1 c2
  rw [← ea] at c1
  rw [← en] at c2
  have p0 := mul_le_mul_of_nonneg_left (p 0.6 (Or.inl rfl)) (sub_nonneg.2 s1)
  have p1 := mul_le_mul_of_nonneg_left (p (2 / 3) (Or.inr rfl)) s0
  have lin : F a = a * log a + (1 - a) * log (1 - a) + (1 - s) * (F 0.6 - (0.6 * log 0.6 + (1 - 0.6) * log (1 - 0.6)))
      + s * (F (2/3) - (2 / 3 * log (2 / 3) + (1 - 2 / 3) * log (1 - 2 / 3))) := by
    simp only [hF]; rw [ea]; ring
  linarith only [lin, c1, c2, p0, p1]

/-- the ceiling `Q ≤ Z_a^*` on a profile -/
lemma r6_Q46 {a b : ℝ} {φ : ℝ → ℝ} (hb : 0 < b) (hab : b < a) (hs : a + b < 1) (p : Pr a b φ) (t : ℝ)
    (h : 0.6 ≤ a) (h' : a ≤ 2 / 3) : Qp a b (dens φ) t ≤ 0.46 := by
  have P := p.wp
  have := P.sfin
  have a0 : 0 < a := hb.trans hab
  have a1 : a < 1 := by linarith
  have ia : HasMom (dens φ) (1 + a) := ad_mom hb hab hs P (by linarith) (by linarith)
  have s0 := exp_pos t
  have A0 := ra_tr_pos P s0 ia
  have c := ad_ceil hb hab hs P s0 a0.le a1.le (fun v v0 => r6_ceil v0 a0 a1)
  have H : Tr (dens φ) b (exp t) ≤ r6Z a * exp t ^ a := by
    refine le_of_mul_le_mul_left ?_ A0
    linarith
  rw [ad_Qp, div_le_iff₀ (rpow_pos_of_pos s0 a)]
  exact H.trans (mul_le_mul_of_nonneg_right (r6_Z46 h h') (rpow_nonneg s0.le _))

/-! ## the gamma ratio -/
lemma r6_trap {x : ℝ} (x0 : 0 < x) : log (x + 1) - log x ≤ (1 / x + 1 / (x + 1)) / 2 := by
  obtain ⟨f, hf⟩ : ∃ f : ℝ → ℝ, f = fun y => (1 / y + 1 / (y + 1)) / 2 - (log (y + 1) - log y) := ⟨_, rfl⟩
  have d : ∀ y : ℝ, 0 < y → HasDerivAt f (-(1 / (2 * y ^ 2 * (y + 1) ^ 2))) y := by
    intro y y0
    have y1 : 0 < y + 1 := by linarith
    have h1 := (hasDerivAt_id y).inv y0.ne'
    have h2 := ((hasDerivAt_id y).add_const 1).inv y1.ne'
    have h3 := ((hasDerivAt_id y).add_const 1).log y1.ne'
    have h4 := (hasDerivAt_id y).log y0.ne'
    have h := ((h1.add h2).div_const 2).sub (h3.sub h4)
    have e : f = fun y => (y⁻¹ + (y + 1)⁻¹) / 2 - (log (y + 1) - log y) := by
      rw [hf]; funext z; simp only [one_div]
    rw [e]
    refine h.congr_deriv ?_
    have := y0.ne'
    have := y1.ne'
    simp only [id]; field_simp; ring
  have anti : AntitoneOn f (Ioi 0) := by
    refine antitoneOn_of_hasDerivWithinAt_nonpos (f' := fun y => -(1 / (2 * y ^ 2 * (y + 1) ^ 2))) (convex_Ioi _)
      (fun y hy => (d y hy).continuousAt.continuousWithinAt) (fun y hy => ?_) (fun y _ => ?_)
    · rw [interior_Ioi] at hy; exact (d y hy).hasDerivWithinAt
    · exact neg_nonpos.2 (by positivity)
  have lim : Tendsto f atTop (𝓝 0) := by
    have h1 : Tendsto (fun y : ℝ => 1 / y) atTop (𝓝 0) := by simpa [one_div] using tendsto_inv_atTop_zero (𝕜 := ℝ)
    have h2 : Tendsto (fun y : ℝ => 1 / (y + 1)) atTop (𝓝 0) := h1.comp (tendsto_atTop_add_const_right atTop 1 tendsto_id)
    have h3 : Tendsto (fun y : ℝ => log (y + 1) - log y) atTop (𝓝 0) := by
      have : Tendsto (fun y : ℝ => log (1 + 1 / y)) atTop (𝓝 0) := by
        have := (h1.const_add 1).log (by norm_num)
        simpa using this
      refine this.congr' ?_
      filter_upwards [eventually_gt_atTop 0] with y y0
      rw [← log_div (by positivity) y0.ne']
      congr 1; field_simp
    have := ((h1.add h2).div_const 2).sub h3
    rw [hf]; simpa using this
  have : 0 ≤ f x := by
    refine le_of_tendsto lim ?_
    filter_upwards [eventually_ge_atTop x] with y hy
    exact anti x0 (x0.trans_le hy) hy
  rw [hf] at this; simp only at this; linarith

lemma r6_harm {m : ℝ} (m0 : 0 < m) (n : ℕ) :
    log (m + (n + 2 : ℕ)) - 1 / (2 * (m + (n + 2 : ℕ))) - (log (m + 2) - 1 / (2 * (m + 2)) - 1 / m - 1 / (m + 1))
      ≤ ∑ k ∈ Finset.range (n + 2), 1 / (m + k) := by
  induction n with
  | zero => simp [Finset.sum_range_succ]
  | succ n ih =>
    rw [Finset.sum_range_succ]
    have x0 : 0 < m + ((n + 2 : ℕ) : ℝ) := by positivity
    have e : m + ((n + 1 + 2 : ℕ) : ℝ) = m + ((n + 2 : ℕ) : ℝ) + 1 := by push_cast; ring
    rw [e]
    have t := r6_trap x0
    have h2 : (0:ℝ) ≤ 1 / (m + ((n + 2 : ℕ) : ℝ) + 1) := by positivity
    have e1 : 1 / (2 * (m + ((n + 2 : ℕ) : ℝ))) = (1 / (m + ((n + 2 : ℕ) : ℝ))) / 2 := by rw [div_div, mul_comm]
    have e2 : 1 / (2 * (m + ((n + 2 : ℕ) : ℝ) + 1)) = (1 / (m + ((n + 2 : ℕ) : ℝ) + 1)) / 2 := by rw [div_div, mul_comm]
    rw [e2]; rw [e1] at ih
    linarith only [ih, t]

/-- midpoint bound for `log Γ` -/
lemma r6_mid {m h : ℝ} (h0 : 0 ≤ h) (hm : h < m) :
    lG (m + h) - lG (m - h) ≤ 2 * h * (log (m + 2) - 1 / (2 * (m + 2)) - 1 / m - 1 / (m + 1)) := by
  have m0 : 0 < m := h0.trans_lt hm
  obtain ⟨P, hP⟩ : ∃ P : ℝ, P = log (m + 2) - 1 / (2 * (m + 2)) - 1 / m - 1 / (m + 1) := ⟨_, rfl⟩
  rw [← hP]
  have t1 := Real.BohrMollerup.tendsto_log_gamma (show 0 < m + h by linarith)
  have t2 := Real.BohrMollerup.tendsto_log_gamma (show 0 < m - h by linarith)
  have lim := (t1.sub t2).comp (tendsto_add_atTop_nat 2)
  refine le_of_tendsto lim (Eventually.of_forall fun n => ?_)
  simp only [Function.comp, Real.BohrMollerup.logGammaSeq]
  obtain ⟨N, hN⟩ : ∃ N : ℕ, N = n + 2 := ⟨_, rfl⟩
  rw [← hN]
  have N0 : (0:ℝ) < N := by rw [hN]; positivity
  have each : ∀ k ∈ Finset.range (N + 1), 2 * h * (1 / (m + k))
      ≤ log (m + h + k) - log (m - h + k) := by
    intro k _
    have k0' : (0:ℝ) ≤ k := k.cast_nonneg
    have p : 0 < m + k := by linarith
    have q : 0 < m - h + k := by linarith
    have x1 : h / (m + k) < 1 := by rw [div_lt_one p]; linarith
    have x0 : 0 ≤ h / (m + k) := div_nonneg h0 p.le
    have S := Real.hasSum_log_sub_log_of_abs_lt_one (x := h / (m + k)) (by rw [abs_of_nonneg x0]; exact x1)
    have le := le_hasSum S 0 (fun i _ => by positivity)
    norm_num at le
    have e1 : m + h + k = (m + k) * (1 + h / (m + k)) := by field_simp; ring
    have e2 : m - h + k = (m + k) * (1 - h / (m + k)) := by field_simp; ring
    rw [e1, e2, log_mul p.ne' (by positivity), log_mul p.ne' (sub_pos.2 x1).ne']
    rw [mul_one_div, mul_div_assoc]
    linarith only [le]
  have sum := Finset.sum_le_sum each
  rw [← Finset.mul_sum, Finset.sum_sub_distrib] at sum
  have H := r6_harm m0 (n + 1)
  rw [show n + 1 + 2 = N + 1 by omega, ← hP] at H
  have N1 : (0:ℝ) < m + (N + 1 : ℕ) := by positivity
  have mono : log N ≤ log (m + (N + 1 : ℕ)) - 1 / (2 * (m + (N + 1 : ℕ))) := by
    have le1 : (N:ℝ) ≤ m + (N + 1 : ℕ) - 1 := by push_cast; linarith
    have l := log_le_sub_one_of_pos (div_pos N0 N1)
    rw [log_div N0.ne' N1.ne'] at l
    have : (N:ℝ) / (m + (N + 1 : ℕ)) - 1 ≤ -(1 / (2 * (m + (N + 1 : ℕ)))) := by
      rw [div_sub_one N1.ne', ← neg_div, div_le_div_iff₀ N1 (by positivity)]
      nlinarith only [le1, N1]
    linarith only [l, this]
  have S : log N - P ≤ ∑ k ∈ Finset.range (N + 1), 1 / (m + k) := by linarith only [H, mono]
  have := mul_le_mul_of_nonneg_left S (show (0:ℝ) ≤ 2 * h by linarith)
  nlinarith only [this, sum]

lemma r6_ratio {a b y : ℝ} (h : 0.6 ≤ a) (h' : a ≤ 2 / 3) (b0 : 0.2 ≤ b) (h2 : 2 * a - 1 ≤ b) (s : a + b < 1)
    (y0 : 0 ≤ y) (y1 : y ≤ 1 / 6) (hy : (a - b) / a - 0.5 ≤ y) (hy' : y = 0 ∨ y = (a - b) / a - 0.5) :
    0.97 - 0.2 * y ≤ Gamma (2 - a) / Gamma (2 - b) := by
  have a0 : 0 < a := by linarith
  obtain ⟨d, hd⟩ : ∃ d : ℝ, d = a - b := ⟨_, rfl⟩
  rw [← hd] at hy hy'
  have d0 : 0 < d := by linarith
  have d1 : d ≤ 0.4 := by linarith
  have z : d ≤ a * (0.5 + y) := by
    have := (div_le_iff₀ a0).1 (show d / a ≤ 0.5 + y by linarith)
    linarith only [this]
  have dy : d ≤ 1 / 3 + 4 / 9 * y := by
    have z2 : a ≤ 1 - d := by linarith
    have q : d ≤ (1 - d) * (0.5 + y) := z.trans (mul_le_mul_of_nonneg_right z2 (by linarith))
    have q' : d * (1.5 + y) ≤ 0.5 + y := by linarith only [q]
    refine le_of_mul_le_mul_right (q'.trans ?_) (show (0:ℝ) < 1.5 + y by linarith)
    nlinarith only [y0, y1, mul_nonneg y0 (sub_nonneg.2 y1)]
  obtain ⟨m, hm⟩ : ∃ m : ℝ, m = 2 - a + d / 2 := ⟨_, rfl⟩
  have m1 : m ≤ 1.55 + 0.3 * y := by
    rcases hy' with e | e
    · rw [e] at z; rw [e, hm]; linarith
    · have e' : d = a * (0.5 + y) := by
        have := mul_div_cancel₀ d a0.ne'
        rw [show d / a = 0.5 + y by linarith] at this; linarith only [this]
      rw [hm, e']
      nlinarith only [y0, y1, h, h', mul_nonneg y0 (sub_nonneg.2 h')]
  have mlo : 1.3 ≤ m := by rw [hm]; linarith
  have mid := r6_mid (m := m) (h := d / 2) (by linarith) (by linarith)
  rw [show m + d / 2 = 2 - b by rw [hm, hd]; ring, show m - d / 2 = 2 - a by rw [hm]; ring,
    show 2 * (d / 2) = d by ring] at mid
  obtain ⟨M, hM⟩ : ∃ M : ℝ, M = 1.55 + 0.3 * y := ⟨_, rfl⟩
  rw [← hM] at m1
  have mono : log (m + 2) - 1 / (2 * (m + 2)) - 1 / m - 1 / (m + 1)
      ≤ log (M + 2) - 1 / (2 * (M + 2)) - 1 / M - 1 / (M + 1) := by
    have mp : 0 < m := by linarith
    refine sub_le_sub (sub_le_sub (sub_le_sub (log_le_log (by linarith) (by linarith)) ?_) ?_) ?_
    · exact one_div_le_one_div_of_le (by linarith) (by linarith)
    · exact one_div_le_one_div_of_le mp m1
    · exact one_div_le_one_div_of_le (by linarith) (by linarith)
  have val : log (M + 2) - 1 / (2 * (M + 2)) - 1 / M - 1 / (M + 1) ≤ 0.09 + 0.3 * y := by
    have l355 : log 3.55 ≤ 1.267 := by
      refine log_le_of (by norm_num) 1 0.267 (by norm_num) (by norm_num) rfl ?_
      norm_num [Finset.sum_range_succ, Nat.factorial]
    have lM : log (M + 2) ≤ 1.267 + (0.3 * y) / 3.55 := by
      have l := log_le_sub_one_of_pos (show 0 < (M + 2) / 3.55 by rw [hM]; positivity)
      rw [log_div (by rw [hM]; positivity) (by norm_num)] at l
      have e : (M + 2) / 3.55 - 1 = (0.3 * y) / 3.55 := by rw [hM]; ring
      linarith only [l, l355, e]
    have M0 : 0 < M := by rw [hM]; positivity
    have t1 : 0.645 - 0.13 * y ≤ 1 / M := by
      rw [le_div_iff₀ M0, hM]; nlinarith only [y0, y1, sq_nonneg y]
    have t2 : 0.392 - 0.05 * y ≤ 1 / (M + 1) := by
      rw [le_div_iff₀ (by linarith), hM]; nlinarith only [y0, y1, sq_nonneg y]
    have t3 : 0.1408 - 0.012 * y ≤ 1 / (2 * (M + 2)) := by
      rw [le_div_iff₀ (by linarith), hM]; nlinarith only [y0, y1, sq_nonneg y]
    have e355 : (0.3 * y) / 3.55 ≤ 0.085 * y := by
      rw [div_le_iff₀ (by norm_num)]; ring_nf; norm_num; linarith only [y0]
    linarith only [lM, t1, t2, t3, y0, e355]
  have L : lG (2 - b) - lG (2 - a) ≤ d * (0.09 + 0.3 * y) :=
    mid.trans (mul_le_mul_of_nonneg_left (mono.trans val) d0.le)
  have fin : d * (0.09 + 0.3 * y) ≤ 0.03 + 0.2 * y := by
    have := mul_le_mul_of_nonneg_right dy (show (0:ℝ) ≤ 0.09 + 0.3 * y by linarith)
    nlinarith only [this, y0, y1, mul_nonneg y0 (sub_nonneg.2 y1)]
  have Ga : 0 < Gamma (2 - a) := Gamma_pos_of_pos (by linarith)
  have Gb : 0 < Gamma (2 - b) := Gamma_pos_of_pos (by linarith)
  have e : Gamma (2 - a) / Gamma (2 - b) = exp (-(lG (2 - b) - lG (2 - a))) := by
    unfold lG; rw [neg_sub, exp_sub, exp_log Ga, exp_log Gb]
  rw [e]
  have := add_one_le_exp (-(lG (2 - b) - lG (2 - a)))
  linarith only [this, L, fin]

end
end Smol1
