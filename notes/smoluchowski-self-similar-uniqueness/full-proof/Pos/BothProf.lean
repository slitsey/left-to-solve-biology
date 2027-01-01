import Pos.Pass4
/-! C1, the facts about a whole profile: the tangent ceilings for `q`, `w' ≤ w`, and (W). -/
open MeasureTheory Set Filter Topology Real Bio.smoluchowski_self_similar_uniqueness
namespace Smol1
noncomputable section

lemma exp_up6 {t : ℝ} (h : |t| ≤ 1) :
    exp t ≤ 1 + t + t^2/2 + t^3/6 + t^4/24 + t^5/120 + t^6 * (7 / 4320) := by
  have b := (abs_le.1 (Real.exp_bound h (n := 6) (by norm_num))).2
  have e : |t|^6 = t^6 := Even.pow_abs (by decide) t
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial, e] at b
  push_cast at b
  linarith

/-- the tangent inequality `r/κ(r) ≥ c0 + c1 r`, reduced to polynomial checks -/
lemma tan_gen {c0 c1 : ℝ} (c10 : 0 < c1) (c11 : c1 < 1)
    (low : ∀ v : ℝ, 0 ≤ v → v ≤ 1/2 → 0 ≤ ((1 - c1) * v - c0) * (1 + v + v^2/2 + v^3/6 + v^4/24 + v^5/120 + v^6 * (7 / 4320))
      + c1 * v^2 + (c0 + c1 - 1) * v + c0)
    (mid : ∀ t : ℝ, -(1/2) ≤ t → t ≤ 1/2 → 0 ≤ ((1 - c1) * (1 + t) - c0) * (exp 1 * (1 + t + t^2/2 + t^3/6 + t^4/24 + t^5/120 + t^6 * (7 / 4320)))
      + c1 * (1 + t)^2 + (c0 + c1 - 1) * (1 + t) + c0)
    (neg : ∀ v : ℝ, v ≤ 3/2 → (1 - c1) * v - c0 ≤ 0)
    (s3 : 0 ≤ (1 - c1) * (3/2) - c0 + 3 * (1 - c1))
    (h15 : 0 ≤ ((1 - c1) * (3/2) - c0 + 2 * (1 - c1)) * exp (3/2) + 2 * c1)
    (g15 : 0 ≤ ((1 - c1) * (3/2) - c0 + (1 - c1)) * exp (3/2) + 2 * c1 * (3/2) + (c0 + c1 - 1))
    {v : ℝ} (v0 : 0 < v) : (c0 + c1 * v) * ed v ≤ v * k0 v := by
  set f : ℝ → ℝ := fun v => ((1 - c1) * v - c0) * exp v + c1 * v^2 + (c0 + c1 - 1) * v + c0 with hf
  set g : ℝ → ℝ := fun v => ((1 - c1) * v - c0 + (1 - c1)) * exp v + 2 * c1 * v + (c0 + c1 - 1) with hg
  set h : ℝ → ℝ := fun v => ((1 - c1) * v - c0 + 2 * (1 - c1)) * exp v + 2 * c1 with hh
  have lin : ∀ (k x : ℝ), HasDerivAt (fun x => (1 - c1) * x - k) (1 - c1) x := fun k x => by
    simpa using ((hasDerivAt_id x).const_mul (1 - c1)).sub_const k
  have df : ∀ x, HasDerivAt f (g x) x := fun x => by
    have a := ((((lin c0 x).mul (Real.hasDerivAt_exp x)).add ((hasDerivAt_pow 2 x).const_mul c1)).add
      ((hasDerivAt_id x).const_mul (c0 + c1 - 1))).add_const c0
    refine a.congr_deriv ?_
    simp only [hg]; push_cast; ring
  have dg : ∀ x, HasDerivAt g (h x) x := fun x => by
    have a := (((((lin c0 x).add_const (1 - c1)).mul (Real.hasDerivAt_exp x)).add ((hasDerivAt_id x).const_mul (2 * c1))).add_const
      (c0 + c1 - 1))
    refine a.congr_deriv ?_
    simp only [hh]; ring
  have dh : ∀ x, HasDerivAt h (((1 - c1) * x - c0 + 3 * (1 - c1)) * exp x) x := fun x => by
    have a := (((lin c0 x).add_const (2 * (1 - c1))).mul (Real.hasDerivAt_exp x)).add_const (2 * c1)
    refine a.congr_deriv ?_
    ring
  have mono : ∀ (F F' : ℝ → ℝ), (∀ x, HasDerivAt F (F' x) x) → (∀ x, 3/2 ≤ x → 0 ≤ F' x) → ∀ x, 3/2 ≤ x → F (3/2) ≤ F x := by
    intro F F' d p x hx
    have m : MonotoneOn F (Ici (3/2)) := by
      refine monotoneOn_of_deriv_nonneg (convex_Ici _) (fun y _ => (d y).continuousAt.continuousWithinAt)
        (fun y _ => (d y).differentiableAt.differentiableWithinAt) fun y hy => ?_
      rw [(d y).deriv]; rw [interior_Ici] at hy; exact p y (le_of_lt hy)
    exact m self_mem_Ici hx hx
  have key : 0 ≤ f v := by
    rcases le_total v (1/2) with a | a
    · have u := exp_up6 (t := v) (by rw [abs_of_pos v0]; linarith)
      have := mul_le_mul_of_nonpos_left u (neg v (by linarith))
      have := low v v0.le a
      simp only [hf]; linarith
    rcases le_total v (3/2) with b | b
    · set t := v - 1 with ht
      have ev : v = 1 + t := by rw [ht]; ring
      have u := exp_up6 (t := t) (by rw [abs_le]; constructor <;> linarith)
      have u' : exp v ≤ exp 1 * (1 + t + t^2/2 + t^3/6 + t^4/24 + t^5/120 + t^6 * (7 / 4320)) := by
        rw [ev, exp_add]; exact mul_le_mul_of_nonneg_left u (exp_pos _).le
      have := mul_le_mul_of_nonpos_left u' (neg v b)
      have := mid t (by linarith) (by linarith)
      rw [← ev] at this
      simp only [hf]; linarith
    have hp : ∀ x, 3/2 ≤ x → 0 ≤ h x := fun x hx => by
      refine le_trans ?_ (mono h _ dh (fun y hy => mul_nonneg ?_ (exp_pos _).le) x hx)
      · simpa only [hh] using h15
      · have := mul_le_mul_of_nonneg_left hy (show 0 ≤ 1 - c1 by linarith)
        linarith
    have gp : ∀ x, 3/2 ≤ x → 0 ≤ g x := fun x hx => by
      refine le_trans ?_ (mono g h dg hp x hx)
      simpa only [hg] using g15
    refine le_trans ?_ (mono f g df gp v b)
    have m := mid (1/2) (by norm_num) le_rfl
    have u := exp_up6 (t := 1/2) (by rw [abs_of_pos] <;> norm_num)
    have u' : exp (3/2) ≤ exp 1 * (1 + 1/2 + (1/2)^2/2 + (1/2)^3/6 + (1/2)^4/24 + (1/2)^5/120 + (1/2)^6 * (7 / 4320)) := by
      rw [show (3:ℝ)/2 = 1 + 1/2 by norm_num, exp_add]; exact mul_le_mul_of_nonneg_left u (exp_pos _).le
    have := mul_le_mul_of_nonpos_left u' (neg (3/2) le_rfl)
    simp only [hf]
    rw [show (1:ℝ) + 1/2 = 3/2 by norm_num] at m this
    linarith
  have i : exp (-v) * exp v = 1 := by rw [← exp_add, neg_add_cancel, exp_zero]
  have e : v * k0 v - (c0 + c1 * v) * ed v = exp (-v) * f v := by
    simp only [hf, k0, ed]
    linear_combination (-((1 - c1) * v - c0)) * i
  have := mul_nonneg (exp_pos (-v)).le key
  linarith
lemma exp32 : 4.4816 ≤ exp (3/2) ∧ exp (3/2) ≤ 4.4817 := by
  have h := Real.exp_bound (x := 1/2) (by rw [abs_of_pos] <;> norm_num) (n := 9) (by norm_num)
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial] at h
  rw [abs_of_pos (show (0:ℝ) < 1/2 by norm_num)] at h
  have h' := abs_le.1 h
  push_cast at h'
  have a : 1.64872 ≤ exp (1/2) := by norm_num at h' ⊢; linarith [h'.1]
  have b : exp (1/2) ≤ 1.648722 := by norm_num at h' ⊢; linarith [h'.2]
  have e : exp (3/2) = exp 1 * exp (1/2) := by rw [← exp_add]; norm_num
  have c := Real.exp_one_gt_d9
  have d := Real.exp_one_lt_d9
  rw [e]
  constructor <;> nlinarith [mul_le_mul c.le a (by norm_num) (exp_pos 1).le,
    mul_le_mul d.le b (exp_pos _).le (by norm_num : (0:ℝ) ≤ 2.7182818286)]

/-- the three tangents used in C1 and C6 -/
lemma tan2 {v : ℝ} (v0 : 0 < v) : (16/9 + 5/9 * v) * ed v ≤ v * k0 v := by
  have e1 := Real.exp_one_lt_d9
  have E := exp32
  refine tan_gen (by norm_num) (by norm_num) (fun w w0 w1 => ?_) (fun t t0 t1 => ?_) (fun w hw => by linarith)
    (by norm_num) (by linarith [E.1, E.2]) (by linarith [E.1, E.2]) v0
  · nlinarith [mul_nonneg (mul_nonneg w0 w0) (sub_nonneg.2 w1), mul_nonneg (mul_nonneg w0 w0) w0, sq_nonneg w,
      pow_nonneg w0 4, mul_nonneg (pow_nonneg w0 4) (sub_nonneg.2 w1), mul_nonneg (pow_nonneg w0 5) (sub_nonneg.2 w1)]
  · have c : (1 - (5:ℝ)/9) * (1 + t) - 16/9 ≤ 0 := by linarith
    have s : 0 ≤ 1 + t + t^2/2 + t^3/6 + t^4/24 + t^5/120 + t^6 * (7 / 4320) := by
      nlinarith [sq_nonneg (t + 1), sq_nonneg (t^2), sq_nonneg (t^3), mul_nonneg (sq_nonneg t) (by linarith : (0:ℝ) ≤ t + 1/2)]
    refine le_trans ?_ (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonpos_left
      (mul_le_mul_of_nonneg_right e1.le s) c) le_rfl) le_rfl) le_rfl)
    have p : 0 ≤ (t + 1/2) * (1/2 - t) := mul_nonneg (by linarith) (by linarith)
    nlinarith [mul_nonneg p (sq_nonneg (t + 1/2)), mul_nonneg p (sq_nonneg t), mul_nonneg p (sq_nonneg (t - 1/4)),
      sq_nonneg (t + 1/2), sq_nonneg (t^2), sq_nonneg (t^3), p, mul_nonneg p (sq_nonneg (t^2))]
lemma tan65 {v : ℝ} (v0 : 0 < v) : (48/25 + 7/15 * v) * ed v ≤ v * k0 v := by
  have e1 := Real.exp_one_lt_d9
  have E := exp32
  refine tan_gen (by norm_num) (by norm_num) (fun w w0 w1 => ?_) (fun t t0 t1 => ?_) (fun w hw => by linarith)
    (by norm_num) (by linarith [E.1, E.2]) (by linarith [E.1, E.2]) v0
  · nlinarith [mul_nonneg (mul_nonneg w0 w0) (sub_nonneg.2 w1), mul_nonneg (mul_nonneg w0 w0) w0, sq_nonneg w,
      pow_nonneg w0 4, mul_nonneg (pow_nonneg w0 4) (sub_nonneg.2 w1), mul_nonneg (pow_nonneg w0 5) (sub_nonneg.2 w1)]
  · have c : (1 - (7:ℝ)/15) * (1 + t) - 48/25 ≤ 0 := by linarith
    have s : 0 ≤ 1 + t + t^2/2 + t^3/6 + t^4/24 + t^5/120 + t^6 * (7 / 4320) := by
      nlinarith [sq_nonneg (t + 1), sq_nonneg (t^2), sq_nonneg (t^3), mul_nonneg (sq_nonneg t) (by linarith : (0:ℝ) ≤ t + 1/2)]
    refine le_trans ?_ (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonpos_left
      (mul_le_mul_of_nonneg_right e1.le s) c) le_rfl) le_rfl) le_rfl)
    have p : 0 ≤ (t + 1/2) * (1/2 - t) := mul_nonneg (by linarith) (by linarith)
    nlinarith [mul_nonneg p (sq_nonneg (t + 1/2)), mul_nonneg p (sq_nonneg t), mul_nonneg p (sq_nonneg (t - 1/4)),
      sq_nonneg (t + 1/2), sq_nonneg (t^2), sq_nonneg (t^3), p, mul_nonneg p (sq_nonneg (t^2))]
lemma tan45 {v : ℝ} (v0 : 0 < v) : (442/225 + 19/45 * v) * ed v ≤ v * k0 v := by
  have e1 := Real.exp_one_lt_d9
  have E := exp32
  refine tan_gen (by norm_num) (by norm_num) (fun w w0 w1 => ?_) (fun t t0 t1 => ?_) (fun w hw => by linarith)
    (by norm_num) (by linarith [E.1, E.2]) (by linarith [E.1, E.2]) v0
  · nlinarith [mul_nonneg (mul_nonneg w0 w0) (sub_nonneg.2 w1), mul_nonneg (mul_nonneg w0 w0) w0, sq_nonneg w,
      pow_nonneg w0 4, mul_nonneg (pow_nonneg w0 4) (sub_nonneg.2 w1), mul_nonneg (pow_nonneg w0 5) (sub_nonneg.2 w1),
      mul_nonneg (mul_nonneg w0 w0) (sq_nonneg (w - 1/2))]
  · have c : (1 - (19:ℝ)/45) * (1 + t) - 442/225 ≤ 0 := by linarith
    have s : 0 ≤ 1 + t + t^2/2 + t^3/6 + t^4/24 + t^5/120 + t^6 * (7 / 4320) := by
      nlinarith [sq_nonneg (t + 1), sq_nonneg (t^2), sq_nonneg (t^3), mul_nonneg (sq_nonneg t) (by linarith : (0:ℝ) ≤ t + 1/2)]
    refine le_trans ?_ (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonpos_left
      (mul_le_mul_of_nonneg_right e1.le s) c) le_rfl) le_rfl) le_rfl)
    have p : 0 ≤ (t + 1/2) * (1/2 - t) := mul_nonneg (by linarith) (by linarith)
    nlinarith [mul_nonneg p (sq_nonneg (t + 3/10)), mul_nonneg p (sq_nonneg (t + 1/4)), mul_nonneg p (sq_nonneg t),
      sq_nonneg (t + 3/10), sq_nonneg (t^2), sq_nonneg (t^3), p, mul_nonneg p (sq_nonneg (t^2)),
      mul_nonneg p (sq_nonneg (t*(t + 3/10)))]

/-- a tangent of `r/κ(r)` gives a global ceiling for `q` -/
theorem ceil_tan {a b c0 c1 : ℝ} {φ : ℝ → ℝ} (hb : 0 < b) (hab : b < a) (hs : a + b < 1) (p : Pr a b φ)
    (c00 : 0 < c0) (c10 : 0 < c1) (tan : ∀ v : ℝ, 0 < v → (c0 + c1 * v) * ed v ≤ v * k0 v) (t : ℝ) :
    Qp a b (dens φ) t ≤ (a / c0) ^ a * ((1 - a) / c1) ^ (1 - a) := by
  have a0 : 0 < a := hb.trans hab
  have a1 : a < 1 := by linarith
  set n := 1 - a with hn
  have n0 : 0 < n := by linarith
  set K := (a / c0) ^ a * (n / c1) ^ n with hK
  have h : ∀ v, 0 < v → ed v ≤ K * v ^ a * k0 v := fun v v0 => by
    have am := geom_mean_le_arith_mean2_weighted a0.le n0.le (div_pos c00 a0).le (div_pos (mul_pos c10 v0) n0).le
      (by linarith)
    have am' : (c0 / a) ^ a * (c1 * v / n) ^ n ≤ c0 + c1 * v := am.trans_eq (by field_simp)
    have va : v ^ a * v ^ n = v := by rw [← rpow_add v0, show a + n = 1 by linarith, rpow_one]
    have e : K * v ^ a * ((c0 / a) ^ a * (c1 * v / n) ^ n) = v := by
      have x : (a / c0) ^ a * (c0 / a) ^ a = 1 := by
        rw [← mul_rpow (by positivity) (by positivity), show a / c0 * (c0 / a) = 1 by field_simp, one_rpow]
      have y : (n / c1) ^ n * (c1 * v / n) ^ n = v ^ n := by
        rw [← mul_rpow (by positivity) (by positivity), show n / c1 * (c1 * v / n) = v by field_simp]
      rw [hK]
      linear_combination (v ^ a * (n / c1) ^ n * (c1 * v / n) ^ n) * x + v ^ a * y + va
    have k := ad_k0_pos v0
    have K0 : 0 < K := mul_pos (rpow_pos_of_pos (div_pos a0 c00) _) (rpow_pos_of_pos (div_pos n0 c10) _)
    have m := mul_le_mul_of_nonneg_left am' (show 0 ≤ K * v ^ a by have := rpow_pos_of_pos v0 a; positivity)
    rw [e] at m
    refine le_of_mul_le_mul_left ?_ (show 0 < c0 + c1 * v by positivity)
    refine (tan v v0).trans ((mul_le_mul_of_nonneg_right m k.le).trans_eq ?_)
    ring
  have P := p.wp
  have c := ad_ceil hb hab hs P (exp_pos t) a0.le a1.le h
  have Ta : 0 < Tr (dens φ) a (exp t) := by
    have := (adm hb hab hs p t).P0
    rw [ad_Pp] at this
    exact (div_pos_iff_of_pos_right (rpow_pos_of_pos (exp_pos _) _)).1 this
  have : Tr (dens φ) b (exp t) ≤ K * exp t ^ a :=
    le_of_mul_le_mul_left (c.trans_eq (by ring)) Ta
  rw [ad_Qp, div_le_iff₀ (rpow_pos_of_pos (exp_pos _) _)]
  exact this

/-- (W) -/
theorem slope_W {a b Z : ℝ} {φ : ℝ → ℝ} (hb : 0 < b) (hab : b < a) (hs : a + b < 1) (p : Pr a b φ)
    (hZ : ∀ s, Qp a b (dens φ) s ≤ Z) (t : ℝ) :
    Qp a b (dens φ) t ≤ Z * (sl b (dens φ) t / (1 - a)) ^ (1 - a) * exp (1 - a - sl b (dens φ) t) := by
  have n0 : 0 < 1 - a := by linarith
  set n := 1 - a with hn
  set w := sl b (dens φ) with hw
  set q := Qp a b (dens φ) with hq
  have w0 : ∀ s, 0 < w s := fun s => (adm hb hab hs p s).w0
  have q0 : ∀ s, 0 < q s := fun s => (adm hb hab hs p s).Q0
  have Z0 : 0 < Z := (q0 0).trans_le (hZ 0)
  have dw : ∀ s, ∃ w', HasDerivAt w w' s ∧ w' ≤ w s := fun s =>
    ⟨_, (ps_du hb hab hs p s).2, (ps_J hb hab hs p s).2.trans (by rw [← hw]; linarith [sq_nonneg (w s)])⟩
  have anti : Antitone fun s => w s * exp (-s) := by
    have d : ∀ s, ∃ d, HasDerivAt (fun s => w s * exp (-s)) d s ∧ d ≤ 0 := fun s => by
      obtain ⟨w', d, le⟩ := dw s
      refine ⟨_, d.mul (hasDerivAt_id s).neg.exp, ?_⟩
      have := mul_le_mul_of_nonneg_right le (exp_pos (-s)).le
      simp only [Pi.neg_apply, id, ← hw] at this ⊢
      linarith
    refine antitone_of_deriv_nonpos (fun s => (d s).choose_spec.1.differentiableAt) fun s => ?_
    rw [(d s).choose_spec.1.deriv]; exact (d s).choose_spec.2
  set h : ℝ → ℝ := fun v => log (q v) - n * v + w t * exp (v - t) with hh
  have dh : ∀ v, HasDerivAt h (w t * exp (v - t) - w v) v := fun v => by
    have dq := (PQ_deriv hb hab hs p v).2.1
    rw [← hq, ← hw, ← hn] at dq
    have c := ((dq.log (q0 v).ne').sub ((hasDerivAt_id v).const_mul n)).add
      (((hasDerivAt_id v).sub_const t).exp.const_mul (w t))
    refine c.congr_deriv ?_
    have := (q0 v).ne'
    simp only [id]; field_simp; ring
  have ev : ∀ v, w t * exp (v - t) - w v = exp v * (w t * exp (-t) - w v * exp (-v)) := fun v => by
    have a : exp v * exp (-t) = exp (v - t) := by rw [← exp_add]; ring_nf
    have c : exp v * exp (-v) = 1 := by rw [← exp_add, add_neg_cancel, exp_zero]
    linear_combination (-(w t)) * a + w v * c
  have mn : h t ≤ h (t + log (n / w t)) := by
    have cn : Continuous h := continuous_iff_continuousAt.2 fun v => (dh v).continuousAt
    rcases le_total t (t + log (n / w t)) with c | c
    · have m : MonotoneOn h (Ici t) := by
        refine monotoneOn_of_deriv_nonneg (convex_Ici _) cn.continuousOn
          (fun v _ => (dh v).differentiableAt.differentiableWithinAt) fun v hv => ?_
        rw [interior_Ici] at hv
        rw [(dh v).deriv, ev]
        exact mul_nonneg (exp_pos _).le (sub_nonneg.2 (anti (le_of_lt hv)))
      exact m self_mem_Ici c c
    · have m : AntitoneOn h (Iic t) := by
        refine antitoneOn_of_deriv_nonpos (convex_Iic _) cn.continuousOn
          (fun v _ => (dh v).differentiableAt.differentiableWithinAt) fun v hv => ?_
        rw [interior_Iic] at hv
        rw [(dh v).deriv, ev]
        exact mul_nonpos_of_nonneg_of_nonpos (exp_pos _).le (sub_nonpos.2 (anti (le_of_lt hv)))
      exact m c self_mem_Iic c
  have wt := w0 t
  have ex : w t * exp (t + log (n / w t) - t) = n := by
    rw [add_sub_cancel_left, exp_log (div_pos n0 wt)]; field_simp
  simp only [hh, ex, sub_self, exp_zero, mul_one] at mn
  have lq : log (q (t + log (n / w t))) ≤ log Z := Real.log_le_log (q0 _) (hZ _)
  have el : log (n / w t) = -log (w t / n) := by rw [← log_inv, inv_div]
  have R : 0 < Z * (w t / n) ^ n * exp (n - w t) := by
    have := div_pos wt n0
    positivity
  rw [← log_le_log_iff (q0 t) R, log_mul (mul_pos Z0 (rpow_pos_of_pos (div_pos wt n0) _)).ne' (exp_pos _).ne',
    log_mul Z0.ne' (rpow_pos_of_pos (div_pos wt n0) _).ne', log_rpow (div_pos wt n0), log_exp]
  have e6 : n * (t + log (n / w t)) = n * t - n * log (w t / n) := by rw [el]; ring
  linarith
end
end Smol1
