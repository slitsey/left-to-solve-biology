import Pos.Pass5
/-! Passage lemmas, part 6: the two forms of ASCENT used by the bands, and ASCENT-PEAK. -/
open MeasureTheory Set Filter Topology Real Bio.smoluchowski_self_similar_uniqueness
namespace Smol1
noncomputable section

/-- `W(p) = n (p/z)^{1/(1-b)}`: the logarithm of `W/n` -/
lemma ps_Wf_log {n b x : ℝ} (n0 : 0 < n) (b1 : b < 1) (x0 : 0 < x) :
    log (ps_Wf b x) = log n + (log x - log (n * (2 * n) ^ (-b))) / (1 - b) := by
  have m0 : (1 - b) ≠ 0 := (sub_pos.2 b1).ne'
  have n2 : 0 < 2 * n := by linarith
  have e : ∀ y, 0 < y → log (ps_Wf b y) = (log y + b * log 2) / (1 - b) := by
    intro y y0
    rw [ps_Wf, log_mul y0.ne' (rpow_pos_of_pos (by linarith) _).ne', log_rpow (by linarith),
      log_mul two_ne_zero y0.ne']
    field_simp; ring
  have z0 : 0 < n * (2 * n) ^ (-b) := mul_pos n0 (rpow_pos_of_pos n2 _)
  have hz := e _ z0
  rw [ps_Wf_z n0 b1] at hz
  rw [e x x0, hz]; ring

/-- `∫₀^x ω₀ e^{ℓ√s} ds` -/
lemma ps_expsqrt {ω ω0 l x : ℝ} (l0 : l ≠ 0) (x0 : 0 ≤ x) :
    ∫ s in (0:ℝ)..x, (ω - ω0 * exp (l * √s)) = ω * x - 2 * ω0 * (exp (l * √x) * (l * √x - 1) + 1) / l ^ 2 := by
  set G : ℝ → ℝ := fun s => ω * s - 2 * ω0 * (exp (l * √s) * (l * √s - 1) + 1) / l ^ 2 with hG
  have d : ∀ s ∈ Ioo 0 x, HasDerivAt G (ω - ω0 * exp (l * √s)) s := by
    intro s hs
    have q : 0 < √s := sqrt_pos.2 hs.1
    have dq := (hasDerivAt_sqrt hs.1.ne').const_mul l
    have h := ((hasDerivAt_id s).const_mul ω).sub ((((dq.exp.mul (dq.sub_const 1)).add_const 1).const_mul (2 * ω0)).div_const (l ^ 2))
    refine h.congr_deriv ?_
    field_simp
    ring
  have := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le (f := G) x0
    (by simp only [hG]; fun_prop : Continuous G).continuousOn d
    ((by fun_prop : Continuous fun s => ω - ω0 * exp (l * √s)).intervalIntegrable _ _)
  rw [this]
  simp [hG]

/-- ASCENT with the value of `W` frozen at `ω` (`.20` or `.19`), `ω₀ ≤ n`, `w₁ ≤ W(v)` -/
theorem ps_ascent_frozen {a b : ℝ} {φ : ℝ → ℝ} (hb : 0 < b) (hab : b < a) (hs : a + b < 1) (p : Pr a b φ)
    {v Q K μ ω ω0 w1 : ℝ} :
    let n := 1 - a; let r := n / (1 - b); let z := n * (2 * n) ^ (-b); let d := ps_D n b v
    let c := (1 - 1.5 * b) ^ 2; let C := 1 - r + 2.25 * b * (1 - ω); let h := C * d / c
    let l := log (w1 / ω0); let lω := log (ω / ω0)
    let Ip := (ω * lω ^ 2 - 2 * (ω * (lω - 1) + ω0)) / l ^ 2
    let I1 := 2 * ω0 * (exp l * (l - 1) + 1) / l ^ 2 - ω
    n ≤ v → z < v → v < 1 / 2 → ps_Wf b v < 1 → 0 < Q → Q ≤ K → b < 2 / 3 →
    0 < ω0 → ω0 ≤ n → ω0 ≤ ω → ω ≤ w1 → ω0 < w1 → w1 ≤ ps_Wf b v → ω ≤ 1 →
    (∀ t, Qp a b (dens φ) t ≤ K) → (1 - r + 2.25 * b) * K < z ^ r →
    K * Ip ≤ Q * exp (-h) * (Ip + I1) →
    0 ≤ ∫ s in (0:ℝ)..1, (√s - μ) * exp (-(h * s)) →
    (K - Q) * (c + C ^ 2 * d ^ 2 / (12 * c)) < d * (exp (r * (μ * log v + (1 - μ) * log z)) - C * (K + Q) / 2) →
    ∀ t, v ≤ Pp a b (dens φ) t → Qp a b (dens φ) t ≤ Q := by
  intro n r z d c C h l lω Ip I1 nv zv v2 Wv Q0 QK b23 ω00 ω0n ω0ω ωw ω0w w1W ω1 hK pos herr hμ num
  have a0 : 0 < a := hb.trans hab
  have n0 : 0 < n := by simp only [n]; linarith
  have n1 : n < 1 := by simp only [n]; linarith
  have b1 : b < 1 := by linarith
  have m0 : 0 < 1 - b := by linarith
  have z0 : 0 < z := mul_pos n0 (rpow_pos_of_pos (by linarith) _)
  have c0 : 0 < c := by
    have : (1 - 1.5 * b) ≠ 0 := by intro e; linarith
    exact lt_of_le_of_ne (sq_nonneg _) (pow_ne_zero 2 this).symm
  have r1 : r ≤ 1 := (div_le_one m0).2 (by simp only [n]; linarith)
  have C0 : 0 < C := by
    have h1 : 0 ≤ 2.25 * b * (1 - ω) := mul_nonneg (by positivity) (by linarith)
    have h2 : r < 1 := (div_lt_one m0).2 (by simp only [n]; linarith)
    simp only [C]; linarith
  have Wz : ps_Wf b z = n := ps_Wf_z n0 b1
  have Wlt : ∀ x ∈ Icc z v, ps_Wf b x < 1 := fun x hx => (ps_Wf_mono hb.le b1 (z0.trans_le hx.1) hx.2).trans_lt Wv
  have Wge : ∀ x ∈ Icc z v, n ≤ ps_Wf b x := fun x hx => Wz ▸ ps_Wf_mono hb.le b1 z0 hx.1
  set dD : ℝ → ℝ := fun x => (1 - b + 4 * b * n / 3) / (1 - b) * ((ps_Wf b x - n) / (1 - ps_Wf b x)) / x with hdD
  have κ0 : 0 ≤ (1 - b + 4 * b * n / 3) / (1 - b) := div_nonneg (by have := mul_pos hb n0; linarith) m0.le
  have hD : ∀ x ∈ Icc z v, HasDerivAt (ps_D n b) (dD x) x := fun x hx =>
    ps_D_deriv n0 n1 b1 (z0.trans_le hx.1) (Wlt x hx)
  have dD0 : ∀ x ∈ Icc z v, 0 ≤ dD x := fun x hx =>
    div_nonneg (mul_nonneg κ0 (div_nonneg (sub_nonneg.2 (Wge x hx)) (sub_nonneg.2 (Wlt x hx).le))) (z0.trans_le hx.1).le
  have Dcont : ContinuousOn (ps_D n b) (Icc z v) := fun x hx => (hD x hx).continuousAt.continuousWithinAt
  have Dz : ps_D n b z = 0 := by
    have : (1 - n) / (1 - n) = 1 := div_self (sub_pos.2 n1).ne'
    simp only [ps_D, Wz, div_self n0.ne', this, log_one, mul_zero, add_zero]
  have zv' : z ∈ Icc z v := left_mem_Icc.2 zv.le
  have vv : v ∈ Icc z v := right_mem_Icc.2 zv.le
  have Dmono : MonotoneOn (ps_D n b) (Icc z v) := monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc _ _) Dcont
    (fun x hx => (hD x (interior_subset hx)).hasDerivWithinAt) (fun x hx => dD0 x (interior_subset hx))
  have Dnn : ∀ x ∈ Icc z v, 0 ≤ ps_D n b x := fun x hx => Dz ▸ Dmono zv' hx hx.1
  have d0 : 0 < d := by
    rcases eq_or_lt_of_le (Dnn v vv) with e | e
    swap
    · exact e
    rw [show ps_D n b v = d from rfl] at e
    rw [← e, zero_mul] at num
    have : 0 ≤ (K - Q) * (c + C ^ 2 * 0 ^ 2 / (12 * c)) := mul_nonneg (sub_nonneg.2 QK) (by simp [c0.le])
    linarith
  have h0 : 0 < h := div_pos (mul_pos C0 d0) c0
  have l0 : 0 < l := log_pos ((one_lt_div ω00).2 ω0w)
  have ω0' : 0 < ω := ω00.trans_le ω0ω
  have lω0 : 0 ≤ lω := log_nonneg ((one_le_div ω00).2 ω0ω)
  set s0 := (lω / l) ^ 2 with hs0
  have s00 : 0 ≤ s0 := sq_nonneg _
  have s01 : s0 ≤ 1 := by
    have : lω ≤ l := log_le_log (div_pos ω0' ω00) (div_le_div_of_nonneg_right ωw ω00.le)
    exact pow_le_one₀ (div_nonneg lω0 l0.le) ((div_le_one l0).2 this)
  have sq0 : √s0 = lω / l := sqrt_sq (div_nonneg lω0 l0.le)
  have el : l * √s0 = lω := by rw [sq0]; field_simp
  have eω : ω0 * exp lω = ω := by rw [exp_log (div_pos ω0' ω00)]; field_simp
  set ψ : ℝ → ℝ := fun s => ω - ω0 * exp (l * √s) with hψ
  have ψc : Continuous ψ := by simp only [hψ]; fun_prop
  have ψpos : ∀ s, s ≤ s0 → 0 ≤ ψ s := by
    intro s hs1
    have h1 : l * √s ≤ lω := el ▸ mul_le_mul_of_nonneg_left (sqrt_le_sqrt hs1) l0.le
    have h2 := mul_le_mul_of_nonneg_left (exp_le_exp.2 h1) ω00.le
    simp only [hψ]; linarith [eω]
  have ψneg : ∀ s, s0 ≤ s → ψ s ≤ 0 := by
    intro s hs1
    have h1 : lω ≤ l * √s := el ▸ mul_le_mul_of_nonneg_left (sqrt_le_sqrt hs1) l0.le
    have h2 := mul_le_mul_of_nonneg_left (exp_le_exp.2 h1) ω00.le
    simp only [hψ]; linarith [eω]
  have eIp : ∫ s in (0:ℝ)..s0, ψ s = Ip := by
    rw [hψ, ps_expsqrt l0.ne' s00, el]
    have e1 : exp lω = ω / ω0 := exp_log (div_pos ω0' ω00)
    rw [e1, hs0]
    simp only [Ip]
    field_simp
    try ring
  have eI1 : ∫ s in (0:ℝ)..1, ψ s = -I1 := by
    rw [hψ, ps_expsqrt l0.ne' zero_le_one, sqrt_one, mul_one, mul_one]
    simp only [I1]; ring
  set g : ℝ → ℝ := fun s => ψ s * exp (-(h * s)) with hg
  have gc : Continuous g := by simp only [hg]; fun_prop
  have gi : ∀ x y : ℝ, IntervalIntegrable g volume x y := fun x y => gc.intervalIntegrable _ _
  have ψi : ∀ x y : ℝ, IntervalIntegrable ψ volume x y := fun x y => ψc.intervalIntegrable _ _
  have first : ∫ s in (0:ℝ)..s0, g s ≤ Ip := by
    rw [← eIp]
    refine intervalIntegral.integral_mono_on s00 (gi _ _) (ψi _ _) fun s hs1 => ?_
    exact mul_le_of_le_one_right (ψpos s hs1.2) (exp_le_one_iff.2 (neg_nonpos.2 (mul_nonneg h0.le hs1.1)))
  have upto : ∀ x, 0 ≤ x → ∫ s in (0:ℝ)..x, g s ≤ Ip := by
    intro x x0
    rcases le_total x s0 with hx | hx
    · refine le_trans ?_ eIp.le
      refine le_trans (intervalIntegral.integral_mono_on x0 (gi _ _) (ψi _ _) fun s hs1 =>
        mul_le_of_le_one_right (ψpos s (hs1.2.trans hx)) (exp_le_one_iff.2 (neg_nonpos.2 (mul_nonneg h0.le hs1.1)))) ?_
      have := intervalIntegral.integral_add_adjacent_intervals (ψi 0 x) (ψi x s0)
      have nn : 0 ≤ ∫ s in x..s0, ψ s := intervalIntegral.integral_nonneg hx fun s hs1 => ψpos s hs1.2
      linarith
    · rw [← intervalIntegral.integral_add_adjacent_intervals (gi 0 s0) (gi s0 x)]
      have : ∫ s in s0..x, g s ≤ 0 := by
        have := intervalIntegral.integral_nonneg (μ := volume) hx (f := fun s => -g s) fun s hs1 =>
          neg_nonneg.2 (mul_nonpos_of_nonpos_of_nonneg (ψneg s hs1.1) (exp_pos _).le)
        rw [intervalIntegral.integral_neg] at this; linarith
      linarith
  have full : ∫ s in (0:ℝ)..1, g s ≤ Ip - exp (-h) * (Ip + I1) := by
    rw [← intervalIntegral.integral_add_adjacent_intervals (gi 0 s0) (gi s0 1)]
    have tail : ∫ s in s0..1, g s ≤ exp (-h) * ∫ s in s0..1, ψ s := by
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_mono_on s01 (gi _ _) ((ψi _ _).const_mul _) fun s hs1 => ?_
      rw [mul_comm (exp (-h))]
      exact mul_le_mul_of_nonpos_left (exp_le_exp.2 (neg_le_neg (mul_le_of_le_one_right h0.le hs1.2))) (ψneg s hs1.1)
    have e : ∫ s in s0..1, ψ s = -I1 - Ip := by
      have := intervalIntegral.integral_add_adjacent_intervals (ψi 0 s0) (ψi s0 1)
      rw [eIp, eI1] at this; linarith
    rw [e] at tail
    linear_combination first + tail
  -- the error primitive
  set f : ℝ → ℝ := fun x => ω - ps_Wf b x with hf
  set E : ℝ → ℝ := fun y => exp (-(C / c * y)) with hE
  have Econt : Continuous E := by simp only [hE]; fun_prop
  set F : ℝ → ℝ := fun x => f x * E (ps_D n b x) * dD x with hF
  have cont : ∀ x, 0 < x → ps_Wf b x < 1 → ContinuousAt F x := by
    intro x x0 W1
    have c1 := (ps_Wf_deriv b1 x0).continuousAt
    have c2 := (ps_D_deriv n0 n1 b1 x0 W1).continuousAt
    have c3 : ContinuousAt dD x := (continuousAt_const.mul ((c1.sub continuousAt_const).div (continuousAt_const.sub c1)
      (sub_pos.2 W1).ne')).div continuousAt_id x0.ne'
    exact ((continuousAt_const.sub c1).mul (Econt.continuousAt.comp c2)).mul c3
  have Fcont : ContinuousOn F (Icc z v) := fun x hx => (cont x (z0.trans_le hx.1) (Wlt x hx)).continuousWithinAt
  set H : ℝ → ℝ := fun x => ∫ y in z..x, F y with hH
  obtain ⟨v', vv', Wv'⟩ : ∃ v', v < v' ∧ ps_Wf b v' < 1 := by
    have ev : ∀ᶠ x in 𝓝 v, ps_Wf b x < 1 := (ps_Wf_deriv b1 (z0.trans zv)).continuousAt.eventually (gt_mem_nhds Wv)
    obtain ⟨v', h1, h2⟩ := ((ev.filter_mono nhdsWithin_le_nhds).and (self_mem_nhdsWithin : Ioi v ∈ 𝓝[>] v)).exists
    exact ⟨v', h2, h1⟩
  have dH : ∀ x ∈ Icc z v, HasDerivAt H (F x) x := by
    intro x hx
    have sub : ContinuousOn F (Ioo (z / 2) v') := fun y hy => by
      have y0 := (half_pos z0).trans hy.1
      exact (cont y y0 ((ps_Wf_mono hb.le b1 y0 hy.2.le).trans_lt Wv')).continuousWithinAt
    have m : x ∈ Ioo (z / 2) v' := ⟨(half_lt_self z0).trans_le hx.1, hx.2.trans_lt vv'⟩
    exact intervalIntegral.integral_hasDerivAt_right
      ((Fcont.mono (by rw [uIcc_of_le hx.1]; exact Icc_subset_Icc_right hx.2)).intervalIntegrable)
      (sub.stronglyMeasurableAtFilter isOpen_Ioo x m) (sub.continuousAt (isOpen_Ioo.mem_nhds m))
  have bound : ∀ x ∈ Icc z v, H x ≤ d * ∫ s in (0:ℝ)..(ps_D n b x / d), g s := by
    intro x hx
    set G : ℝ → ℝ := fun y => ψ (y / d) * E y with hG
    have Gc : Continuous G := by simp only [hG]; exact (ψc.comp (continuous_id.div_const _)).mul Econt
    have I : uIcc z x ⊆ Icc z v := by rw [uIcc_of_le hx.1]; exact Icc_subset_Icc_right hx.2
    have sub : ∫ y in z..x, (G ∘ ps_D n b) y * dD y = ∫ y in (0:ℝ)..(ps_D n b x), G y := by
      have := intervalIntegral.integral_comp_mul_deriv' (a := z) (b := x) (f := ps_D n b) (f' := dD) (g := G)
        (fun y hy => hD y (I hy)) (fun y hy => (show ContinuousWithinAt dD (uIcc z x) y by
          have y0 := z0.trans_le (I hy).1
          have c1 := (ps_Wf_deriv b1 y0).continuousAt
          exact ((continuousAt_const.mul ((c1.sub continuousAt_const).div (continuousAt_const.sub c1)
            (sub_pos.2 (Wlt y (I hy))).ne')).div continuousAt_id y0.ne').continuousWithinAt)) Gc.continuousOn
      rwa [Dz] at this
    have scale : ∫ y in (0:ℝ)..(ps_D n b x), G y = d * ∫ s in (0:ℝ)..(ps_D n b x / d), g s := by
      have h1 := intervalIntegral.mul_integral_comp_mul_left (a := 0) (b := ps_D n b x / d) (f := G) d
      rw [mul_zero, mul_div_cancel₀ _ d0.ne'] at h1
      rw [← h1]; congr 1
      refine intervalIntegral.integral_congr fun s _ => ?_
      have : C / c * (d * s) = h * s := by simp only [h]; ring
      simp only [hG, hg, hE, this, mul_div_cancel_left₀ s d0.ne']
    rw [← scale, ← sub]
    refine intervalIntegral.integral_mono_on hx.1
      ((Fcont.mono (by rw [uIcc_of_le hx.1]; exact Icc_subset_Icc_right hx.2)).intervalIntegrable)
      (((Gc.comp_continuousOn (Dcont.mono (Icc_subset_Icc_right hx.2))).mul
        (show ContinuousOn dD (Icc z x) from fun y hy => by
          have y' : y ∈ Icc z v := ⟨hy.1, hy.2.trans hx.2⟩
          have y0 := z0.trans_le hy.1
          have c1 := (ps_Wf_deriv b1 y0).continuousAt
          exact ((continuousAt_const.mul ((c1.sub continuousAt_const).div (continuousAt_const.sub c1)
            (sub_pos.2 (Wlt y y')).ne')).div continuousAt_id y0.ne').continuousWithinAt)).intervalIntegrable_of_Icc hx.1)
      fun y hy => ?_
    have y' : y ∈ Icc z v := ⟨hy.1, hy.2.trans hx.2⟩
    have y0 := z0.trans_le hy.1
    -- `W(y) ≥ ω₀ e^{ℓ √s}`
    have key : f y ≤ ψ (ps_D n b y / d) := by
      have D1 : ps_D n b y ≤ d := Dmono y' vv y'.2
      have s1 : 0 ≤ ps_D n b y / d := div_nonneg (Dnn y y') d0.le
      have s2 : ps_D n b y / d ≤ 1 := (div_le_one d0).2 D1
      have sq : √(ps_D n b y / d) * (log v - log z) ≤ log y - log z :=
        ps_sq (d := d) hb hab hs n0 b1 zv Wv d0 y' rfl n1
      have h1 : log ω0 + l * √(ps_D n b y / d) ≤ log (ps_Wf b y) := by
        set t := √(ps_D n b y / d) with ht
        have t0 : 0 ≤ t := sqrt_nonneg _
        have t1 : t ≤ 1 := sqrt_le_one.2 s2
        have ev : log (ps_Wf b v) = log n + (log v - log z) / (1 - b) := ps_Wf_log n0 b1 (z0.trans zv)
        have ey : log (ps_Wf b y) = log n + (log y - log z) / (1 - b) := ps_Wf_log n0 b1 y0
        have h2 : log n + t * (log (ps_Wf b v) - log n) ≤ log (ps_Wf b y) := by
          rw [ev, ey, add_sub_cancel_left, ← mul_div_assoc]
          exact add_le_add le_rfl (div_le_div_of_nonneg_right sq m0.le)
        have h3 := mul_le_mul_of_nonneg_left (log_le_log ω00 ω0n) (sub_nonneg.2 t1)
        have h4 := mul_le_mul_of_nonneg_left (log_le_log (ω00.trans ω0w) w1W) t0
        have el' : l = log w1 - log ω0 := log_div (ω00.trans ω0w).ne' ω00.ne'
        rw [el']
        linear_combination h2 + h3 + h4
      have h5 := exp_le_exp.2 h1
      rw [exp_add, exp_log ω00, exp_log (ps_Wf_pos y0)] at h5
      simp only [hf, hψ]; linarith
    have := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right key (exp_pos (-(C / c * ps_D n b y))).le) (dD0 y y')
    simpa only [hF, hG, hE, Function.comp_apply] using this
  have HI : ∀ x ∈ Icc z v, H x ≤ d * Ip := fun x hx =>
    (bound x hx).trans (mul_le_mul_of_nonneg_left (upto _ (div_nonneg (Dnn x hx) d0.le)) d0.le)
  have Hv : H v ≤ d * (Ip - exp (-h) * (Ip + I1)) := by
    refine (bound v vv).trans (mul_le_mul_of_nonneg_left ?_ d0.le)
    rw [show ps_D n b v / d = 1 from div_self d0.ne']; exact full
  have Ip0 : 0 ≤ Ip := eIp ▸ intervalIntegral.integral_nonneg s00 fun s hs1 => ψpos s hs1.2
  refine ps_ascent hb hab hs p (v := v) (Q := Q) (K := K) (C := C) (k := 2.25 * b) (Ip := d * Ip) (μ := μ) (f := f) (H := H)
    nv zv v2 Wv Q0 QK C0 b23 (by positivity) hK pos (fun x hx => ?_) intervalIntegral.integral_same dH HI
    (fun q0 q1 h1 h2 h3 => ?_) hμ num
  · have W0 : 0 ≤ ps_Wf b x := (ps_Wf_pos (z0.trans_le hx.1)).le
    have e : C + 2.25 * b * f x = 1 - r + 2.25 * b * (1 - ps_Wf b x) := by simp only [C, hf]; ring
    change 1 - r + 2.25 * b * (1 - ps_Wf b x) ≤ C + 2.25 * b * f x ∧ C + 2.25 * b * f x ≤ 1 - r + 2.25 * b
    rw [e]
    exact ⟨le_rfl, add_le_add le_rfl (mul_le_of_le_one_right (by positivity) (by linarith))⟩
  · refine mul_nonpos_of_nonneg_of_nonpos (by positivity) ?_
    have q10 : 0 ≤ q1 := Q0.le.trans h1
    have m1 := mul_le_mul_of_nonneg_right Hv q10
    have m2 := mul_le_mul_of_nonneg_left h3 Ip0
    have pos' : 0 ≤ exp (-h) * (Ip + I1) := by
      have : (0:ℝ) ≤ ∫ s in s0..1, -ψ s := intervalIntegral.integral_nonneg s01 fun s hs1 => neg_nonneg.2 (ψneg s hs1.1)
      rw [intervalIntegral.integral_neg] at this
      have h4 := intervalIntegral.integral_add_adjacent_intervals (ψi 0 s0) (ψi s0 1)
      rw [eIp, eI1] at h4
      exact mul_nonneg (exp_pos _).le (by linarith)
    have m3 := mul_le_mul_of_nonneg_left h1 pos'
    have m4 : d * (Ip * q0 - exp (-h) * (Ip + I1) * q1) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos d0.le (by linear_combination m2 + m3 + herr)
    linear_combination m1 + m4

/-- ASCENT with the correction discarded (`ω = 0`) -/
theorem ps_ascent_zero {a b : ℝ} {φ : ℝ → ℝ} (hb : 0 < b) (hab : b < a) (hs : a + b < 1) (p : Pr a b φ) {v Q K μ : ℝ} :
    let n := 1 - a; let r := n / (1 - b); let z := n * (2 * n) ^ (-b); let d := ps_D n b v
    let c := (1 - 1.5 * b) ^ 2; let C := 1 - r + 2.25 * b; let h := C * d / c
    n ≤ v → z < v → v < 1 / 2 → ps_Wf b v < 1 → 0 < Q → Q ≤ K → b < 2 / 3 →
    (∀ t, Qp a b (dens φ) t ≤ K) → C * K < z ^ r →
    0 ≤ ∫ s in (0:ℝ)..1, (√s - μ) * exp (-(h * s)) →
    (K - Q) * (c + C ^ 2 * d ^ 2 / (12 * c)) < d * (exp (r * (μ * log v + (1 - μ) * log z)) - C * (K + Q) / 2) →
    ∀ t, v ≤ Pp a b (dens φ) t → Qp a b (dens φ) t ≤ Q := by
  intro n r z d c C h nv zv v2 Wv Q0 QK b23 hK pos hμ num
  have a0 : 0 < a := hb.trans hab
  have C0 : 0 < C := by
    have : r < 1 := (div_lt_one (by linarith)).2 (by simp only [n]; linarith)
    simp only [C]; linarith
  refine ps_ascent hb hab hs p (v := v) (Q := Q) (K := K) (C := C) (k := 0) (Ip := 0) (μ := μ) (f := fun _ => 0)
    (H := fun _ => 0) nv zv v2 Wv Q0 QK C0 b23 le_rfl hK pos (fun x hx => ?_) rfl
    (fun x _ => by simpa using hasDerivAt_const x (0:ℝ)) (fun _ _ => le_rfl) (fun q0 q1 _ _ _ => by simp) hμ num
  have z0 : 0 < z := mul_pos (by simp only [n]; linarith) (rpow_pos_of_pos (by simp only [n]; linarith) _)
  have W0 : 0 ≤ ps_Wf b x := (ps_Wf_pos (z0.trans_le hx.1)).le
  rw [mul_zero, add_zero]
  refine ⟨add_le_add le_rfl (mul_le_of_le_one_right (by positivity) (by linarith)), le_rfl⟩
end
end Smol1
