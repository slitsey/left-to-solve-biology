import Pos.S15I
import Pos.S15a
import Pos.Pass

namespace Smol1
open Real MeasureTheory Set

/-! COMMON-TURN (3) from the last crossing of `p_c` after contact, and its tangents. -/

/-- `∫ (n - w)` over `[t - L, t]` with `w` above the logistic curve through `w(t)` -/
lemma s15_decay {a b : ℝ} {φ : ℝ → ℝ} (hb : 0 < b) (hab : b < a) (hs : a + b < 1) (p : Pr a b φ) (t L : ℝ)
    (L0 : 0 ≤ L) :
    log (Qp a b (dens φ) t) ≤ log (Qp a b (dens φ) (t - L)) + (1 - a) * L
      + log (1 - sl b (dens φ) t + sl b (dens φ) t * exp (-L)) := by
  set w := sl b (dens φ) t with hw
  have H := adm hb hab hs p t
  have w0 : 0 < w := H.w0
  have w1 : w < 1 := lt_of_le_of_lt H.wu H.u1
  have D : ∀ x : ℝ, 0 < 1 - w + w * exp (x - t) := fun x => by
    have := mul_pos w0 (exp_pos (x - t))
    linarith
  set g : ℝ → ℝ := fun x => log (Qp a b (dens φ) x) - (1 - a) * x + log (1 - w + w * exp (x - t)) with hg
  have dg : ∀ x, HasDerivAt g (-sl b (dens φ) x + w * exp (x - t) / (1 - w + w * exp (x - t))) x := by
    intro x
    have h1 : HasDerivAt (fun x => 1 - w + w * exp (x - t)) (w * exp (x - t)) x := by
      refine ((((hasDerivAt_id x).sub_const t).exp.const_mul w).const_add (1 - w)).congr_deriv ?_
      simp
    exact (ps_dlogq hb hab hs p x).add (h1.log (D x).ne')
  have neg : ∀ x ≤ t, -sl b (dens φ) x + w * exp (x - t) / (1 - w + w * exp (x - t)) ≤ 0 := by
    intro x xt
    have h := (ps_logistic hb hab hs p t (L := t - x) (by linarith)).1
    rw [show t - (t - x) = x by ring, show -(t - x) = x - t by ring, ← hw] at h
    have e : 1 - (1 - exp (x - t)) * w = 1 - w + w * exp (x - t) := by ring
    rw [e] at h
    linarith
  have key := ps_anti dg neg (show t - L ≤ t by linarith) le_rfl
  simp only [hg] at key
  rw [sub_self, exp_zero, mul_one, show t - L - t = -L by ring, show 1 - w + w = 1 by ring, log_one] at key
  linarith

/-- (3): `q ≤ K (w/n)^n ((1-w)/(1-n))^(1-n)` after contact, as a logarithm -/
lemma s15_ceil3 {a b : ℝ} {φ : ℝ → ℝ} (hb : 0 < b) (hab : b < a) (hs : a + b < 1) (p : Pr a b φ)
    (n0 : 0.10 ≤ 1 - a) (n1 : 1 - a ≤ 0.15) (bn : b < 1 - a) (b1 : b ≤ 0.13) {t₀ t : ℝ}
    (hP : Pp a b (dens φ) t₀ = 0.72 * (1 - a)) (hq0 : Qp a b (dens φ) t₀ < 0.16) (tt : t₀ ≤ t)
    (q16 : 0.16 ≤ Qp a b (dens φ) t) (wn : 1 - a ≤ sl b (dens φ) t) :
    log (Qp a b (dens φ) t) ≤ log 0.411 + ((1 - a) * log (sl b (dens φ) t / (1 - a))
      + (1 - (1 - a)) * log ((1 - sl b (dens φ) t) / (1 - (1 - a)))) := by
  have H := adm hb hab hs p t
  have w0 : 0 < sl b (dens φ) t := H.w0
  have w1 : sl b (dens φ) t < 1 := lt_of_le_of_lt H.wu H.u1
  have Q0 := H.Q0
  set w := sl b (dens φ) t with hw
  have na : 0 < 1 - a := by linarith
  have na1 : 0 < 1 - (1 - a) := by linarith
  have l0 : 0 < 1 - w := by linarith
  set c := w * (1 - (1 - a)) / ((1 - a) * (1 - w)) with hc
  have c0 : 0 < c := div_pos (mul_pos w0 na1) (mul_pos na l0)
  have c1 : 1 ≤ c := by
    rw [hc, le_div_iff₀ (mul_pos na l0)]; linarith
  set L := log c with hL
  have L0 : 0 ≤ L := log_nonneg c1
  have eL : exp (-L) = (1 - a) * (1 - w) / (w * (1 - (1 - a))) := by
    rw [hL, exp_neg, exp_log c0, hc, inv_div]
  have eD : 1 - w + w * exp (-L) = (1 - w) / (1 - (1 - a)) := by
    rw [eL, eq_div_iff na1.ne']
    field_simp
    ring
  have tL : t₀ ≤ t - L := by
    by_contra h
    push Not at h
    have s0 : 0 ≤ t - t₀ := by linarith
    have k := s15_decay hb hab hs p t (t - t₀) s0
    rw [show t - (t - t₀) = t₀ by ring, ← hw] at k
    -- `s ↦ n s + log (1 - w + w e^{-s})` decreases up to `L`
    have m : (1 - a) * (t - t₀) + log (1 - w + w * exp (-(t - t₀))) ≤ 0 := by
      set f : ℝ → ℝ := fun s => (1 - a) * s + log (1 - w + w * exp (-s)) with hf
      have D : ∀ s : ℝ, 0 < 1 - w + w * exp (-s) := fun s => by
        have := mul_pos w0 (exp_pos (-s))
        linarith
      have df : ∀ s, HasDerivAt f ((1 - a) + w * (-exp (-s)) / (1 - w + w * exp (-s))) s := by
        intro s
        have h1 : HasDerivAt (fun s => 1 - w + w * exp (-s)) (w * (-exp (-s))) s := by
          refine (((hasDerivAt_neg s).exp.const_mul w).const_add (1 - w)).congr_deriv ?_
          ring
        exact (((hasDerivAt_id s).const_mul (1 - a)).congr_deriv (mul_one _)).add (h1.log (D s).ne')
      have neg : ∀ s ≤ L, (1 - a) + w * (-exp (-s)) / (1 - w + w * exp (-s)) ≤ 0 := by
        intro s sL
        have e1 : exp (-L) ≤ exp (-s) := exp_le_exp.2 (by linarith)
        have e2 : (1 - a) * (1 - w) ≤ exp (-s) * (w * (1 - (1 - a))) := by
          rw [eL, div_le_iff₀ (mul_pos w0 na1)] at e1
          exact e1
        have : (1 - a) ≤ w * exp (-s) / (1 - w + w * exp (-s)) := by
          rw [le_div_iff₀ (D s)]; linarith
        have e3 : w * (-exp (-s)) / (1 - w + w * exp (-s)) = -(w * exp (-s) / (1 - w + w * exp (-s))) := by ring
        linarith
      have key := ps_anti df neg (show (0:ℝ) ≤ t - t₀ by exact s0) (show t - t₀ ≤ L by linarith)
      simp only [hf] at key
      rw [mul_zero, zero_add, neg_zero, exp_zero, mul_one, show 1 - w + w = 1 by ring, log_one] at key
      exact key
    have Q00 := (adm hb hab hs p t₀).Q0
    have := log_lt_log Q00 hq0
    have := log_le_log (by norm_num) q16
    linarith
  have qK : Qp a b (dens φ) (t - L) ≤ 0.411 := (si_ceiling hb hab hs p n0 n1 bn b1 hP hq0 tL).le
  have k := s15_decay hb hab hs p t L L0
  rw [← hw, eD] at k
  have QL := (adm hb hab hs p (t - L)).Q0
  have lK := log_le_log QL qK
  have e1 : L = log (w / (1 - a)) - log ((1 - w) / (1 - (1 - a))) := by
    rw [← log_div (div_pos w0 na).ne' (div_pos l0 na1).ne', hL, hc]
    congr 1
    field_simp
  have e2 := congrArg (fun y => (1 - a) * y) e1
  linarith

/-- increasing `n` to `r` and taking the tangent at `v_j`:
`(n/w)`-Kullback–Leibler is at least that of `r` at `v_j` plus the slope -/
lemma s15_kl {n r w v x : ℝ} (n0 : 0 < n) (nr : n ≤ r) (rv : r ≤ x) (x1 : x < 1) (rw' : r ≤ w) (w1 : w < 1)
    (vw : v ≤ w) :
    n * log (w / n) + (1 - n) * log ((1 - w) / (1 - n))
      ≤ r * log (x / r) + (1 - r) * log ((1 - x) / (1 - r)) - (x - r) / (x * (1 - x)) * (v - x) := by
  have r0 : 0 < r := by linarith
  have r1 : r < 1 := by linarith
  have w0 : 0 < w := by linarith
  have x0 : 0 < x := by linarith
  have n1 : 0 < 1 - n := by linarith
  have nw : 0 < 1 - w := by linarith
  have nx : 0 < 1 - x := by linarith
  have nr1 : 0 < 1 - r := by linarith
  have A : n * log (w / n) + (1 - n) * log ((1 - w) / (1 - n))
      ≤ r * log (w / r) + (1 - r) * log ((1 - w) / (1 - r)) := by
    have e : r * log (w / r) + (1 - r) * log ((1 - w) / (1 - r))
        - (n * log (w / n) + (1 - n) * log ((1 - w) / (1 - n)))
        = n * -log (r / n) + (1 - n) * -log ((1 - r) / (1 - n))
          + (r - n) * (log (w / r) - log ((1 - w) / (1 - r))) := by
      rw [log_div w0.ne' r0.ne', log_div nw.ne' nr1.ne', log_div w0.ne' n0.ne', log_div nw.ne' n1.ne',
        log_div r0.ne' n0.ne', log_div nr1.ne' n1.ne']
      ring
    have h1 := mul_le_mul_of_nonneg_left (neg_le_neg (log_le_sub_one_of_pos (div_pos r0 n0))) n0.le
    have h2 := mul_le_mul_of_nonneg_left (neg_le_neg (log_le_sub_one_of_pos (div_pos nr1 n1))) n1.le
    have z : n * -(r / n - 1) + (1 - n) * -((1 - r) / (1 - n) - 1) = 0 := by
      field_simp
      ring
    have h3 : 0 ≤ (r - n) * (log (w / r) - log ((1 - w) / (1 - r))) := by
      refine mul_nonneg (by linarith) ?_
      have a : 0 ≤ log (w / r) := log_nonneg (by rw [le_div_iff₀ r0]; linarith)
      have b : log ((1 - w) / (1 - r)) ≤ 0 :=
        log_nonpos (div_nonneg nw.le nr1.le) (by rw [div_le_one nr1]; linarith)
      linarith
    linarith
  have B : r * log (w / r) + (1 - r) * log ((1 - w) / (1 - r))
      ≤ r * log (x / r) + (1 - r) * log ((1 - x) / (1 - r)) - (x - r) / (x * (1 - x)) * (w - x) := by
    have e : r * log (w / r) + (1 - r) * log ((1 - w) / (1 - r))
        - (r * log (x / r) + (1 - r) * log ((1 - x) / (1 - r)))
        = r * log (w / x) + (1 - r) * log ((1 - w) / (1 - x)) := by
      rw [log_div w0.ne' r0.ne', log_div nw.ne' nr1.ne', log_div x0.ne' r0.ne', log_div nx.ne' nr1.ne',
        log_div w0.ne' x0.ne', log_div nw.ne' nx.ne']
      ring
    have h1 := mul_le_mul_of_nonneg_left (log_le_sub_one_of_pos (div_pos w0 x0)) r0.le
    have h2 := mul_le_mul_of_nonneg_left (log_le_sub_one_of_pos (div_pos nw nx)) nr1.le
    have z : r * (w / x - 1) + (1 - r) * ((1 - w) / (1 - x) - 1) = -((x - r) / (x * (1 - x)) * (w - x)) := by
      field_simp
      ring
    linarith
  have s0 : 0 ≤ (x - r) / (x * (1 - x)) := div_nonneg (by linarith) (mul_pos x0 nx).le
  have := mul_le_mul_of_nonneg_left (show v - x ≤ w - x by linarith) s0
  linarith

/-- the tangent ceiling at the centre `x`: `q (1 + s (v - x)) ≤ c₀` -/
lemma s15_tan {a b r x v c0 : ℝ} {φ : ℝ → ℝ} (hb : 0 < b) (hab : b < a) (hs : a + b < 1) (p : Pr a b φ)
    (n0 : 0.10 ≤ 1 - a) (n1 : 1 - a ≤ 0.15) (bn : b < 1 - a) (b1 : b ≤ 0.13) {t₀ t : ℝ}
    (hP : Pp a b (dens φ) t₀ = 0.72 * (1 - a)) (hq0 : Qp a b (dens φ) t₀ < 0.16) (tt : t₀ ≤ t)
    (q16 : 0.16 ≤ Qp a b (dens φ) t) (nr : 1 - a ≤ r) (rx : r ≤ x) (x1 : x < 1)
    (rw' : r ≤ sl b (dens φ) t) (vw : v ≤ sl b (dens φ) t)
    (h0 : 0.411 * ((x / r) ^ r * ((1 - x) / (1 - r)) ^ (1 - r)) ≤ c0) :
    Qp a b (dens φ) t * (1 + (x - r) / (x * (1 - x)) * (v - x)) ≤ c0 := by
  have H := adm hb hab hs p t
  have Q0 := H.Q0
  have w1 : sl b (dens φ) t < 1 := lt_of_le_of_lt H.wu H.u1
  have h := s15_ceil3 hb hab hs p n0 n1 bn b1 hP hq0 tt q16 (nr.trans rw')
  have k := s15_kl (n := 1 - a) (r := r) (w := sl b (dens φ) t) (v := v) (x := x) (by linarith) nr rx x1 rw' w1 vw
  have r0 : 0 < r := by linarith
  have x0 : 0 < x := by linarith
  have A0 : 0 < x / r := div_pos x0 r0
  have B0 : 0 < (1 - x) / (1 - r) := div_pos (by linarith) (by linarith)
  set y := (x - r) / (x * (1 - x)) * (v - x) with hy
  have C0 : 0 < 0.411 * ((x / r) ^ r * ((1 - x) / (1 - r)) ^ (1 - r)) :=
    mul_pos (by norm_num) (mul_pos (rpow_pos_of_pos A0 _) (rpow_pos_of_pos B0 _))
  have lc : log (0.411 * ((x / r) ^ r * ((1 - x) / (1 - r)) ^ (1 - r)))
      = log 0.411 + (r * log (x / r) + (1 - r) * log ((1 - x) / (1 - r))) := by
    rw [log_mul (by norm_num) (mul_pos (rpow_pos_of_pos A0 _) (rpow_pos_of_pos B0 _)).ne',
      log_mul (rpow_pos_of_pos A0 _).ne' (rpow_pos_of_pos B0 _).ne', log_rpow A0, log_rpow B0]
  have q1 : Qp a b (dens φ) t * exp y ≤ c0 := by
    refine le_trans ?_ h0
    rw [← log_le_log_iff (mul_pos Q0 (exp_pos _)) C0, log_mul Q0.ne' (exp_pos _).ne', log_exp, lc]
    linarith
  refine le_trans (mul_le_mul_of_nonneg_left ?_ Q0.le) q1
  linarith [add_one_le_exp y]

end Smol1
