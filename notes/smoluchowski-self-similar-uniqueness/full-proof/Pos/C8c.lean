import Pos.Pass13
/-! C8, part c: the logistic bound and the tangents of `Q` (PAPER.md 4449-4460, 4600-4604). -/
open MeasureTheory Set Filter Topology Real Bio.smoluchowski_self_similar_uniqueness
namespace Smol1
noncomputable section

/-- `q ≤ Z (w/n)^n ((1-w)/(1-n))^{1-n}` for `w ≤ n = 1-a`, from `w' ≤ w(1-w)` -/
lemma c8_slope_log {a b Z : ℝ} {φ : ℝ → ℝ} (hb : 0 < b) (hab : b < a) (hs : a + b < 1) (p : Pr a b φ)
    (hZ : ∀ s, Qp a b (dens φ) s ≤ Z) (t : ℝ) (wn : sl b (dens φ) t ≤ 1 - a) :
    Qp a b (dens φ) t ≤ Z * (sl b (dens φ) t / (1 - a)) ^ (1 - a) * ((1 - sl b (dens φ) t) / a) ^ a := by
  have a0 : 0 < a := hb.trans hab
  have n0 : 0 < 1 - a := by linarith
  set w := sl b (dens φ) t with hw
  have H := adm hb hab hs p t
  have w0 : 0 < w := H.w0
  have w1 : w < 1 := lt_of_le_of_lt H.wu H.u1
  set L := log ((1 - a) * (1 - w) / (w * a)) with hL
  have r1 : 1 ≤ (1 - a) * (1 - w) / (w * a) := by
    rw [le_div_iff₀ (mul_pos w0 a0)]; nlinarith only [wn]
  have L0 : 0 ≤ L := log_nonneg r1
  have eL : exp L = (1 - a) * (1 - w) / (w * a) := exp_log (lt_of_lt_of_le one_pos r1)
  have Dpos : ∀ s : ℝ, 0 < 1 - w + w * exp s := fun s => by
    have := mul_pos w0 (exp_pos s); linarith
  -- the forward logistic comparison
  have cmp : ∀ v, 0 ≤ v → sl b (dens φ) (t + v) * (1 - w + w * exp v) ≤ w * exp v := by
    intro v v0
    have h := (ps_logistic hb hab hs p (t + v) (L := v) v0).1
    rw [add_sub_cancel_right, ← hw] at h
    have H' := adm hb hab hs p (t + v)
    set y := sl b (dens φ) (t + v) with hy
    have y0 : 0 < y := H'.w0
    have y1 : y < 1 := lt_of_le_of_lt H'.wu H'.u1
    have e1 : 0 < exp (-v) := exp_pos _
    have e2 : exp (-v) ≤ 1 := exp_le_one_iff.2 (by linarith)
    have den : 0 < 1 - (1 - exp (-v)) * y := by
      have := mul_le_mul_of_nonneg_right (show 1 - exp (-v) ≤ 1 by linarith) y0.le
      linarith
    rw [div_le_iff₀ den] at h
    have m := mul_le_mul_of_nonneg_right h (exp_pos v).le
    have ee : exp (-v) * exp v = 1 := by rw [← exp_add, neg_add_cancel, exp_zero]
    have e3 : y * exp (-v) * exp v = y := by rw [mul_assoc, ee, mul_one]
    have e4 : w * (1 - (1 - exp (-v)) * y) * exp v = w * exp v - w * exp v * y + w * y := by
      linear_combination (w * y) * ee
    rw [e3, e4] at m
    nlinarith only [m]
  set g : ℝ → ℝ := fun x => log (Qp a b (dens φ) x) - (1 - a) * x + log (1 - w + w * exp (x - t)) with hg
  have dg : ∀ x, HasDerivAt g (-sl b (dens φ) x + w * exp (x - t) / (1 - w + w * exp (x - t))) x := by
    intro x
    refine (ps_dlogq hb hab hs p x).add ?_
    have d : HasDerivAt (fun x => 1 - w + w * exp (x - t)) (w * exp (x - t)) x := by
      refine ((((hasDerivAt_id x).sub_const t).exp.const_mul w).const_add (1 - w)).congr_deriv ?_
      simp only [id]; ring
    exact d.log (Dpos _).ne'
  have mono : g t ≤ g (t + L) := by
    have m : MonotoneOn g (Icc t (t + L)) := by
      refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc _ _)
        (fun x _ => (dg x).continuousAt.continuousWithinAt) (fun x _ => (dg x).hasDerivWithinAt) fun x hx => ?_
      rw [interior_Icc] at hx
      have c := cmp (x - t) (by linarith [hx.1])
      rw [show t + (x - t) = x by ring] at c
      have := (le_div_iff₀ (Dpos (x - t))).2 c
      linarith
    exact m (left_mem_Icc.2 (by linarith)) (right_mem_Icc.2 (by linarith)) (by linarith)
  simp only [hg] at mono
  rw [sub_self, exp_zero, mul_one, sub_add_cancel, log_one, add_zero, add_sub_cancel_left] at mono
  have eD : 1 - w + w * exp L = (1 - w) / a := by
    rw [eL]; field_simp; ring
  rw [eD] at mono
  have QL := (adm hb hab hs p (t + L)).Q0
  have Z0 : 0 < Z := QL.trans_le (hZ _)
  have lq := log_le_log QL (hZ (t + L))
  have w1' : 0 < 1 - w := by linarith
  have P1 : 0 < (w / (1 - a)) ^ (1 - a) := rpow_pos_of_pos (div_pos w0 n0) _
  have P2 : 0 < ((1 - w) / a) ^ a := rpow_pos_of_pos (div_pos w1' a0) _
  rw [← log_le_log_iff H.Q0 (mul_pos (mul_pos Z0 P1) P2), log_mul (mul_pos Z0 P1).ne' P2.ne',
    log_mul Z0.ne' P1.ne', log_rpow (div_pos w0 n0), log_rpow (div_pos w1' a0),
    log_div w0.ne' n0.ne', log_div w1'.ne' a0.ne']
  have eLL : L = log (1 - a) + log (1 - w) - (log w + log a) := by
    rw [hL, log_div (mul_pos n0 w1').ne' (mul_pos w0 a0).ne', log_mul n0.ne' w1'.ne', log_mul w0.ne' a0.ne']
  rw [log_div w1'.ne' a0.ne'] at mono
  have key : (1 - a) * L = (1 - a) * (log (1 - a) + log (1 - w) - (log w + log a)) := by rw [eLL]
  nlinarith only [mono, lq, key]

/-- `Q(w) = .423 (w/.13)^{.13} ((1-w)/.87)^{.87}` -/
def c8_Q (w : ℝ) : ℝ := 0.423 * (w / 0.13) ^ (0.13:ℝ) * ((1 - w) / 0.87) ^ (0.87:ℝ)

/-- the logistic bound at `n` implies the one at `.13` -/
lemma c8_logistic_Q {q w a : ℝ} (ha : 0.85 ≤ a) (ha' : a ≤ 0.87) (w0 : 0 < w) (wm : w ≤ 0.13) (q0 : 0 < q)
    (h : q ≤ 0.423 * (w / (1 - a)) ^ (1 - a) * ((1 - w) / a) ^ a) : q ≤ c8_Q w := by
  have n0 : 0 < 1 - a := by linarith
  have a0 : 0 < a := by linarith
  have w1 : 0 < 1 - w := by linarith
  refine h.trans ?_
  unfold c8_Q
  have P : ∀ x y e f : ℝ, 0 < x → 0 < y → 0 < 0.423 * x ^ e * y ^ f := fun x y e f x0 y0 =>
    mul_pos (mul_pos (by norm_num) (rpow_pos_of_pos x0 _)) (rpow_pos_of_pos y0 _)
  have L : ∀ x y e f : ℝ, 0 < x → 0 < y → log (0.423 * x ^ e * y ^ f) = log 0.423 + e * log x + f * log y := by
    intro x y e f x0 y0
    rw [log_mul (mul_pos (by norm_num) (rpow_pos_of_pos x0 _)).ne' (rpow_pos_of_pos y0 _).ne',
      log_mul (by norm_num) (rpow_pos_of_pos x0 _).ne', log_rpow x0, log_rpow y0]
  have x1 : 0 < w / (1 - a) := div_pos w0 n0
  have x2 : 0 < (1 - w) / a := div_pos w1 a0
  have x3 : 0 < w / 0.13 := div_pos w0 (by norm_num)
  have x4 : 0 < (1 - w) / 0.87 := div_pos w1 (by norm_num)
  rw [← log_le_log_iff (P _ _ _ _ x1 x2) (P _ _ _ _ x3 x4), L _ _ _ _ x1 x2, L _ _ _ _ x3 x4,
    log_div w0.ne' n0.ne', log_div w1.ne' a0.ne', log_div w0.ne' (by norm_num), log_div w1.ne' (by norm_num)]
  set n := 1 - a with hn
  have na : a = 1 - n := by rw [hn]; ring
  have nm : 0.13 ≤ n := by linarith
  have k1 : n - 0.13 ≤ n * (log n - log 0.13) := by
    have h := one_sub_inv_le_log_of_pos (div_pos n0 (show (0:ℝ) < 0.13 by norm_num))
    rw [inv_div, log_div n0.ne' (by norm_num)] at h
    have m := mul_le_mul_of_nonneg_left h n0.le
    rwa [mul_sub, mul_one, mul_div_cancel₀ _ n0.ne'] at m
  have k2 : 0.13 - n ≤ a * (log a - log 0.87) := by
    have h := one_sub_inv_le_log_of_pos (div_pos a0 (show (0:ℝ) < 0.87 by norm_num))
    rw [inv_div, log_div a0.ne' (by norm_num)] at h
    have m := mul_le_mul_of_nonneg_left h a0.le
    rw [mul_sub, mul_one, mul_div_cancel₀ _ a0.ne'] at m
    linarith
  have k3 : log w ≤ log 0.13 := log_le_log w0 wm
  have k4 : log 0.87 ≤ log (1 - w) := log_le_log (by norm_num) (by linarith)
  have k5 : 0 ≤ (n - 0.13) * ((log 0.13 - log w) + (log (1 - w) - log 0.87)) :=
    mul_nonneg (by linarith) (by linarith)
  rw [na] at k2 ⊢
  nlinarith only [k1, k2, k5]

/-- the tangent to `Q` at `v`, valid at every point (weighted AM-GM) -/
lemma c8_Q_tan {w v : ℝ} (w0 : 0 ≤ w) (w1 : w ≤ 1) (v0 : 0 < v) (v1 : v < 1) :
    c8_Q w ≤ c8_Q v / (1 - v) * (0.87 + (0.13 - v) / v * w) := by
  have v1' : 0 < 1 - v := by linarith
  have e : ∀ x y : ℝ, 0 ≤ x → 0 < y → ∀ r : ℝ, x ^ r = y ^ r * (x / y) ^ r := fun x y x0 y0 r => by
    rw [← mul_rpow y0.le (div_nonneg x0 y0.le), mul_div_cancel₀ _ y0.ne']
  have am := geom_mean_le_arith_mean2_weighted (show (0:ℝ) ≤ 0.13 by norm_num) (show (0:ℝ) ≤ 0.87 by norm_num)
    (div_nonneg w0 v0.le) (div_nonneg (show 0 ≤ 1 - w by linarith) v1'.le) (by norm_num)
  have e1 : (w / 0.13) ^ (0.13:ℝ) = (v / 0.13) ^ (0.13:ℝ) * (w / v) ^ (0.13:ℝ) := by
    rw [← mul_rpow (div_nonneg v0.le (by norm_num)) (div_nonneg w0 v0.le)]
    congr 1; field_simp
  have e2 : ((1 - w) / 0.87) ^ (0.87:ℝ) = ((1 - v) / 0.87) ^ (0.87:ℝ) * ((1 - w) / (1 - v)) ^ (0.87:ℝ) := by
    rw [← mul_rpow (div_nonneg v1'.le (by norm_num)) (div_nonneg (by linarith) v1'.le)]
    congr 1; field_simp
  have Qv : 0 ≤ c8_Q v := by
    unfold c8_Q
    exact mul_nonneg (mul_nonneg (by norm_num) (rpow_nonneg (div_nonneg v0.le (by norm_num)) _))
      (rpow_nonneg (div_nonneg v1'.le (by norm_num)) _)
  have eq : c8_Q w = c8_Q v * ((w / v) ^ (0.13:ℝ) * ((1 - w) / (1 - v)) ^ (0.87:ℝ)) := by
    unfold c8_Q; rw [e1, e2]; ring
  rw [eq]
  refine (mul_le_mul_of_nonneg_left am Qv).trans_eq ?_
  have := v0.ne'
  have := v1'.ne'
  field_simp
  ring

lemma c8_Q13 : c8_Q 0.13 = 0.423 := by
  unfold c8_Q
  rw [show (0.13:ℝ) / 0.13 = 1 by norm_num, show (1 - 0.13 : ℝ) / 0.87 = 1 by norm_num, one_rpow, one_rpow]
  norm_num

/-- the tangent bound for `q` -/
lemma c8_q_tan {q w v U : ℝ} (w0 : 0 ≤ w) (w1 : w ≤ 1) (v0 : 0 < v) (v1 : v < 0.13) (qZ : q ≤ 0.423)
    (qQ : w ≤ 0.13 → q ≤ c8_Q w) (hU : c8_Q v ≤ U) :
    q ≤ U / (1 - v) * (0.87 + (0.13 - v) / v * w) := by
  have v1' : 0 < 1 - v := by linarith
  have U0 : 0 ≤ U := by
    refine le_trans ?_ hU
    unfold c8_Q
    exact mul_nonneg (mul_nonneg (by norm_num) (rpow_nonneg (div_nonneg v0.le (by norm_num)) _))
      (rpow_nonneg (div_nonneg v1'.le (by norm_num)) _)
  have slope : 0 ≤ (0.13 - v) / v := div_nonneg (by linarith) v0.le
  have mono : ∀ x y : ℝ, 0 ≤ x → x ≤ y → c8_Q v / (1 - v) * (0.87 + (0.13 - v) / v * x)
      ≤ U / (1 - v) * (0.87 + (0.13 - v) / v * y) := fun x y x0 xy => by
    have := mul_le_mul_of_nonneg_left xy slope
    have := mul_nonneg slope x0
    exact mul_le_mul (div_le_div_of_nonneg_right hU v1'.le) (by linarith) (by linarith) (div_nonneg U0 v1'.le)
  rcases le_total w 0.13 with h | h
  · exact (qQ h).trans ((c8_Q_tan w0 w1 v0 (by linarith)).trans (mono w w w0 le_rfl))
  · refine qZ.trans (c8_Q13.symm.le.trans ((c8_Q_tan (by norm_num) (by norm_num) v0 (by linarith)).trans ?_))
    exact mono _ _ (by norm_num) h

/-! ## numerical values of `Q` -/
lemma c8_Q_le {v U : ℝ} (v0 : 0 ≤ v) (v1 : v ≤ 1) (U0 : 0 ≤ U)
    (h : (v / 0.13) ^ 13 * ((1 - v) / 0.87) ^ 87 ≤ (U / 0.423) ^ 100) : c8_Q v ≤ U := by
  have x : 0 ≤ v / 0.13 := div_nonneg v0 (by norm_num)
  have y : 0 ≤ (1 - v) / 0.87 := div_nonneg (by linarith) (by norm_num)
  have e : ((v / 0.13) ^ (0.13:ℝ) * ((1 - v) / 0.87) ^ (0.87:ℝ)) ^ 100 = (v / 0.13) ^ 13 * ((1 - v) / 0.87) ^ 87 := by
    rw [mul_pow, ← rpow_natCast ((v / 0.13) ^ (0.13:ℝ)) 100, ← rpow_mul x, ← rpow_natCast (((1 - v) / 0.87) ^ (0.87:ℝ)) 100,
      ← rpow_mul y, show (0.13:ℝ) * (100:ℕ) = (13:ℕ) by norm_num, show (0.87:ℝ) * (100:ℕ) = (87:ℕ) by norm_num,
      rpow_natCast, rpow_natCast]
  have k := le_of_pow_le_pow_left₀ (by norm_num : (100:ℕ) ≠ 0) (div_nonneg U0 (by norm_num : (0:ℝ) ≤ 0.423)) (e.le.trans h)
  rw [le_div_iff₀ (by norm_num)] at k
  unfold c8_Q; linarith

lemma c8_Q065 : c8_Q 0.065 ≤ 0.4117 := c8_Q_le (by norm_num) (by norm_num) (by norm_num) (by norm_num)
lemma c8_Q01051 : c8_Q 0.01051 ≤ 0.345 := c8_Q_le (by norm_num) (by norm_num) (by norm_num) (by norm_num)
lemma c8_Q014 : c8_Q 0.014 ≤ 0.35304 := c8_Q_le (by norm_num) (by norm_num) (by norm_num) (by norm_num)
lemma c8_Q022 : c8_Q 0.022 ≤ 0.37176 := c8_Q_le (by norm_num) (by norm_num) (by norm_num) (by norm_num)
lemma c8_Q031 : c8_Q 0.031 ≤ 0.38560 := c8_Q_le (by norm_num) (by norm_num) (by norm_num) (by norm_num)
lemma c8_Q043 : c8_Q 0.043 ≤ 0.39802 := c8_Q_le (by norm_num) (by norm_num) (by norm_num) (by norm_num)
lemma c8_Q056 : c8_Q 0.056 ≤ 0.40705 := c8_Q_le (by norm_num) (by norm_num) (by norm_num) (by norm_num)
lemma c8_Q068 : c8_Q 0.068 ≤ 0.41284 := c8_Q_le (by norm_num) (by norm_num) (by norm_num) (by norm_num)
lemma c8_Q081 : c8_Q 0.081 ≤ 0.41721 := c8_Q_le (by norm_num) (by norm_num) (by norm_num) (by norm_num)
lemma c8_Q096 : c8_Q 0.096 ≤ 0.42046 := c8_Q_le (by norm_num) (by norm_num) (by norm_num) (by norm_num)

end
end Smol1
