import Pos.S10b1
/-! S10, EXCURSION-ENTRY §1 (PAPER.md 6796-6877): the preceding fall, ASCENT-FALL, inequality (2). -/
open MeasureTheory Set Filter Topology Real Bio.smoluchowski_self_similar_uniqueness
namespace Smol1
noncomputable section

/-- the tangent to `q^{1-β}` at `.05`, `β = b/a` -/
lemma s10_tanq {a b q : ℝ} (hb : 0 < b) (ha : 0.90 ≤ a) (b1 : b ≤ 0.10) (q0 : 0 < q) :
    q^(1-b/a) ≤ 0.080*b + (1+2.45*b)*q := by
  have a0 : 0 < a := by linarith
  obtain ⟨β, hβ⟩ : ∃ β, β = b/a := ⟨_, rfl⟩
  have β0 : 0 < β := by rw [hβ]; exact div_pos hb a0
  have βb : 0.9*β ≤ b := by
    have e : β * a = b := by rw [hβ]; field_simp
    have := mul_le_mul_of_nonneg_left ha β0.le
    linarith only [e, this]
  have β9 : β ≤ 1/9 := by linarith only [βb, b1]
  rw [← hβ]
  have t := ad_tan_le (y := q) (c := 0.05) (r := 1-β) q0 (by norm_num) (by linarith) (by linarith)
  obtain ⟨L, hL⟩ : ∃ L, L = log 20 := ⟨_, rfl⟩
  have Lb : 2.9957 ≤ L ∧ L ≤ 2.9958 := by
    have e : log 20 = 4 * log 2 + log 1.25 := by
      rw [show (20:ℝ) = 2^(4:ℕ) * 1.25 by norm_num, log_mul (by norm_num) (by norm_num), log_pow]; norm_num
    have h := s10_log (y := 1.25) (by norm_num)
    have h1 := h.1
    have h2 := h.2
    norm_num at h1 h2
    have l := log_two_gt_d9
    have l' := log_two_lt_d9
    norm_num at e
    rw [hL, e]
    constructor <;> linarith only [h1, h2, l, l']
  have x1 : β*L ≤ 1 := by
    have := mul_le_mul β9 Lb.2 (by linarith only [Lb.1]) (by norm_num)
    linarith only [this]
  have x0 : 0 ≤ β*L := mul_nonneg β0.le (by linarith only [Lb.1])
  have c : (0.05:ℝ)^(1-β) = 0.05 * exp (β*L) := by
    rw [rpow_sub (by norm_num), rpow_one, div_eq_mul_inv, ← rpow_neg (by norm_num), rpow_def_of_pos (by norm_num)]
    congr 2
    rw [hL, show (0.05:ℝ) = (20:ℝ)⁻¹ by norm_num, log_inv]; ring
  -- `(1-β) 20^β ≤ 1 + 2.2 β`
  have e3 : exp (β*L) ≤ 1 + β*L + (β*L)^2/2 + (β*L)^3*(2/9) := by
    have h := Real.exp_bound' x0 x1 (n := 3) (by norm_num)
    norm_num [Finset.sum_range_succ, Nat.factorial] at h
    linarith only [h]
  have e4 : exp (β*L) ≤ 1 + 2.9958*β + 4.4875*β^2 + 5.9751*β^3 := by
    have m1 := mul_le_mul_of_nonneg_left Lb.2 β0.le
    have m2 := pow_le_pow_left₀ x0 m1 2
    have m3 := pow_le_pow_left₀ x0 m1 3
    have k2 : (β*2.9958)^2 ≤ 8.975*β^2 := by
      rw [mul_pow, mul_comm]; exact mul_le_mul_of_nonneg_right (by norm_num) (sq_nonneg _)
    have k3 : (β*2.9958)^3 ≤ 26.887*β^3 := by
      rw [mul_pow, mul_comm]; exact mul_le_mul_of_nonneg_right (by norm_num) (pow_nonneg β0.le 3)
    have b3 : 0 ≤ β^3 := pow_nonneg β0.le 3
    linarith only [e3, m1, m2, m3, k2, k3, b3]
  have slope : (1-β) * exp (β*L) ≤ 1 + 2.2*β := by
    have m := mul_le_mul_of_nonneg_left e4 (show 0 ≤ 1-β by linarith)
    have b2 : β^2 ≤ β * (1/9) := by rw [sq]; exact mul_le_mul_of_nonneg_left β9 β0.le
    have b3 : β^3 ≤ β * (1/81) := by
      have := mul_le_mul_of_nonneg_left (mul_le_mul β9 β9 β0.le (by norm_num : (0:ℝ) ≤ 1/9)) β0.le
      have e : β^3 = β * (β*β) := by ring
      linarith only [this, e]
    have e : (1-β) * (1 + 2.9958*β + 4.4875*β^2 + 5.9751*β^3)
        = 1 + 1.9958*β + 1.4917*β^2 + 1.4876*β^3 - 5.9751*(β^3*β) := by ring
    have b4 : 0 ≤ β^3*β := mul_nonneg (pow_nonneg β0.le 3) β0.le
    linarith only [m, e, b2, b3, b4, β0]
  have ex : exp (β*L) ≤ 1.43 := by
    have b2 : β^2 ≤ (1/9)^2 := pow_le_pow_left₀ β0.le β9 2
    have b3 : β^3 ≤ (1/9)^3 := pow_le_pow_left₀ β0.le β9 3
    linarith only [e4, b2, b3, β9]
  rw [c] at t
  have e : 0.05 * exp (β*L) * (1 + (1-β) * (q/0.05 - 1))
      = β * (0.05 * exp (β*L)) + ((1-β) * exp (β*L)) * q := by ring
  rw [e] at t
  have h1 : β * (0.05 * exp (β*L)) ≤ 0.080*b := by
    have m := mul_le_mul_of_nonneg_left ex β0.le
    linarith only [m, βb, β0]
  have h2 := mul_le_mul_of_nonneg_right (slope.trans (show 1+2.2*β ≤ 1+2.45*b by linarith only [βb, β0])) q0.le
  linarith only [t, h1, h2]

/-- `q ≤ (F + .080 b P)/(1 - (1+2.45b)P)` -/
lemma s10_qF {a b : ℝ} {φ : ℝ → ℝ} (hb : 0 < b) (hab : b < a) (hs : a + b < 1) (p : Pr a b φ) (ha : 0.90 ≤ a) (t : ℝ) :
    Qp a b (dens φ) t * (1 - (1+2.45*b) * Pp a b (dens φ) t)
      ≤ Qp a b (dens φ) t * (1 - sl b (dens φ) t) + 0.080*b*Pp a b (dens φ) t := by
  have H := adm hb hab hs p t
  have a0 : 0 < a := hb.trans hab
  have w := s10_wle hb hab hs p t
  have tn := s10_tanq hb ha (show b ≤ 0.10 by linarith) H.Q0
  have m := mul_le_mul_of_nonneg_left w H.Q0.le
  have e : Qp a b (dens φ) t * (Pp a b (dens φ) t * Qp a b (dens φ) t ^ (-(b/a)))
      = Pp a b (dens φ) t * Qp a b (dens φ) t ^ (1-b/a) := by
    rw [sub_eq_add_neg, rpow_add H.Q0, rpow_one]; ring
  rw [e] at m
  have m2 := mul_le_mul_of_nonneg_left tn H.P0.le
  linarith only [m, m2]

/-- `p^{n/m} ≥ .751` -/
lemma s10_pr {a b P : ℝ} (hb : 0 < b) (hs : a + b < 1) (ha : 0.90 ≤ a) (ha' : a ≤ 0.93)
    (hP : (1-a)/1.30 ≤ P) : 0.751 ≤ P^((1-a)/(1-b)) := by
  obtain ⟨n, hn⟩ : ∃ n, n = 1 - a := ⟨_, rfl⟩
  rw [← hn] at hP ⊢
  have n0 : 0.07 ≤ n := by linarith
  have n1 : n ≤ 0.10 := by linarith
  have bn : b < n := by linarith
  have n00 : 0 < n := by linarith
  rw [s10_p] at hP
  have p0 : 0 < n*(10/13) := by positivity
  have r0 : 0 < n/(1-b) := div_pos n00 (by linarith)
  have r1 : n/(1-b) ≤ n/(1-n) := div_le_div_of_nonneg_left n00.le (by linarith) (by linarith)
  have P1 : n*(10/13) ≤ 1 := by linarith
  refine le_trans ?_ (rpow_le_rpow p0.le hP r0.le)
  refine le_trans ?_ (rpow_le_rpow_of_exponent_ge p0 P1 r1)
  rw [rpow_def_of_pos p0]
  refine s10_le_exp (by norm_num) ?_
  have l13 : log (13:ℝ) ≤ 2.565 := by
    have e : log 13 = 3 * log 2 + log (13/8) := by
      rw [log_div (by norm_num) (by norm_num), show (8:ℝ) = 2^(3:ℕ) by norm_num, log_pow]; push_cast; ring
    have h := (s10_log (y := 13/8) (by norm_num)).2
    norm_num at h e
    have := log_two_lt_d9
    linarith only [e, h, this]
  have lPn : log (n*(10/13)) = log (10*n) - log 13 := by
    rw [← log_div (by positivity) (by norm_num)]; congr 1; ring
  have l10 := one_sub_inv_le_log_of_pos (show 0 < 10*n by positivity)
  have l751 : log 0.751 ≤ -0.2862 := by
    have h1 := (s10_log (y := 1/0.751) (by norm_num)).1
    rw [one_div, log_inv] at h1
    norm_num at h1 ⊢
    linarith only [h1]
  have e : log (n*(10/13)) * (n/(1-n)) = (log (n*(10/13)) * n)/(1-n) := by ring
  rw [e, le_div_iff₀ (by linarith), lPn]
  have m := mul_le_mul_of_nonneg_left l10 n00.le
  have e2 : n * (1 - (10*n)⁻¹) = n - 0.1 := by
    have := n00.ne'; field_simp; ring
  rw [e2] at m
  have m2 := mul_le_mul_of_nonneg_left l13 n00.le
  have m3 := mul_le_mul_of_nonneg_right l751 (show 0 ≤ 1 - n by linarith)
  linarith only [m, m2, m3, n1]

/-- the upper integrand `Z_+` -/
def s10_Zp (n b v : ℝ) : ℝ :=
  if v ≤ 0.22 then max n ((1+0.36*b)*v) else if v ≤ 0.30 then (1+0.55*b)*v else (1+0.99*b)*v

/-- its primitive `S` -/
def s10_S (n b v : ℝ) : ℝ :=
  ((1+0.36*b) * (min (max v (n/(1+0.36*b))) 0.22 - n/(1+0.36*b))
      - n * log (min (max v (n/(1+0.36*b))) 0.22 / (n/(1+0.36*b))))
  + ((1+0.55*b) * (min (max v 0.22) 0.30 - 0.22) - n * log (min (max v 0.22) 0.30 / 0.22))
  + ((1+0.99*b) * (max v 0.30 - 0.30) - n * log (max v 0.30 / 0.30))



lemma s10_v0 {n b : ℝ} (n0 : 0.07 ≤ n) (n1 : n ≤ 0.10) (b0 : 0 < b) (b1 : b ≤ 0.10) :
    n/1.30 ≤ n/(1+0.36*b) ∧ n/(1+0.36*b) ≤ 0.10 ∧ 0 < n/(1+0.36*b) := by
  have d : 0 < 1+0.36*b := by positivity
  refine ⟨div_le_div_of_nonneg_left (by linarith) d (by linarith), ?_, div_pos (by linarith) d⟩
  rw [div_le_iff₀ d]; linarith

lemma s10_Scont {n b : ℝ} (n0 : 0.07 ≤ n) (n1 : n ≤ 0.10) (b0 : 0 < b) (b1 : b ≤ 0.10) : Continuous (s10_S n b) := by
  have v := (s10_v0 n0 n1 b0 b1).2.2
  have c1 : Continuous fun x : ℝ => min (max x (n/(1+0.36*b))) 0.22 :=
    (continuous_id.max continuous_const).min continuous_const
  have c2 : Continuous fun x : ℝ => min (max x 0.22) 0.30 := (continuous_id.max continuous_const).min continuous_const
  have c3 : Continuous fun x : ℝ => max x 0.30 := continuous_id.max continuous_const
  have l1 : Continuous fun x : ℝ => log (min (max x (n/(1+0.36*b))) 0.22 / (n/(1+0.36*b))) :=
    (c1.div_const _).log fun x => (div_pos (lt_min (lt_max_of_lt_right v) (by norm_num)) v).ne'
  have l2 : Continuous fun x : ℝ => log (min (max x 0.22) 0.30 / 0.22) :=
    (c2.div_const _).log fun x => (div_pos (lt_min (lt_max_of_lt_right (by norm_num)) (by norm_num)) (by norm_num)).ne'
  have l3 : Continuous fun x : ℝ => log (max x 0.30 / 0.30) :=
    (c3.div_const _).log fun x => (div_pos (lt_max_of_lt_right (by norm_num)) (by norm_num)).ne'
  unfold s10_S
  exact ((((c1.sub continuous_const).const_mul _).sub (l1.const_mul _)).add
    (((c2.sub continuous_const).const_mul _).sub (l2.const_mul _))).add
    (((c3.sub continuous_const).const_mul _).sub (l3.const_mul _))

/-- the values of `S` on the four pieces -/
lemma s10_S0 {n b x : ℝ} (n0 : 0.07 ≤ n) (n1 : n ≤ 0.10) (b0 : 0 < b) (b1 : b ≤ 0.10) (h : x ≤ n/(1+0.36*b)) :
    s10_S n b x = 0 := by
  obtain ⟨_, v1, v0⟩ := s10_v0 n0 n1 b0 b1
  have e1 : max x (n/(1+0.36*b)) = n/(1+0.36*b) := max_eq_right h
  have e2 : max x 0.22 = 0.22 := max_eq_right (by linarith)
  have e3 : max x 0.30 = 0.30 := max_eq_right (by linarith)
  unfold s10_S
  rw [e1, e2, e3, min_eq_left (show n/(1+0.36*b) ≤ 0.22 by linarith), min_eq_left (show (0.22:ℝ) ≤ 0.30 by norm_num),
    div_self v0.ne', div_self (show (0.22:ℝ) ≠ 0 by norm_num), div_self (show (0.30:ℝ) ≠ 0 by norm_num)]
  simp

lemma s10_S1 {n b x : ℝ} (n0 : 0.07 ≤ n) (n1 : n ≤ 0.10) (b0 : 0 < b) (b1 : b ≤ 0.10) (h : n/(1+0.36*b) ≤ x)
    (h' : x ≤ 0.22) : s10_S n b x = (1+0.36*b) * (x - n/(1+0.36*b)) - n * log (x / (n/(1+0.36*b))) := by
  have e1 : max x (n/(1+0.36*b)) = x := max_eq_left h
  have e2 : max x 0.22 = 0.22 := max_eq_right h'
  have e3 : max x 0.30 = 0.30 := max_eq_right (by linarith)
  unfold s10_S
  rw [e1, e2, e3, min_eq_left h', min_eq_left (show (0.22:ℝ) ≤ 0.30 by norm_num),
    div_self (show (0.22:ℝ) ≠ 0 by norm_num), div_self (show (0.30:ℝ) ≠ 0 by norm_num)]
  simp

lemma s10_S2 {n b x : ℝ} (n0 : 0.07 ≤ n) (n1 : n ≤ 0.10) (b0 : 0 < b) (b1 : b ≤ 0.10) (h : 0.22 ≤ x)
    (h' : x ≤ 0.30) : s10_S n b x = ((1+0.36*b) * (0.22 - n/(1+0.36*b)) - n * log (0.22 / (n/(1+0.36*b))))
      + ((1+0.55*b) * (x - 0.22) - n * log (x / 0.22)) := by
  obtain ⟨_, v1, v0⟩ := s10_v0 n0 n1 b0 b1
  have e1 : max x (n/(1+0.36*b)) = x := max_eq_left (by linarith)
  have e2 : max x 0.22 = x := max_eq_left h
  have e3 : max x 0.30 = 0.30 := max_eq_right h'
  unfold s10_S
  rw [e1, e2, e3, min_eq_right h, min_eq_left h', div_self (show (0.30:ℝ) ≠ 0 by norm_num)]
  simp

lemma s10_S3 {n b x : ℝ} (n0 : 0.07 ≤ n) (n1 : n ≤ 0.10) (b0 : 0 < b) (b1 : b ≤ 0.10) (h : 0.30 ≤ x) :
    s10_S n b x = ((1+0.36*b) * (0.22 - n/(1+0.36*b)) - n * log (0.22 / (n/(1+0.36*b))))
      + ((1+0.55*b) * (0.30 - 0.22) - n * log (0.30 / 0.22))
      + ((1+0.99*b) * (x - 0.30) - n * log (x / 0.30)) := by
  obtain ⟨_, v1, v0⟩ := s10_v0 n0 n1 b0 b1
  have e1 : max x (n/(1+0.36*b)) = x := max_eq_left (by linarith)
  have e2 : max x 0.22 = x := max_eq_left (by linarith)
  have e3 : max x 0.30 = x := max_eq_left h
  unfold s10_S
  rw [e1, e2, e3, min_eq_right (show (0.22:ℝ) ≤ x by linarith), min_eq_right h]

lemma s10_Sd {n b x : ℝ} (n0 : 0.07 ≤ n) (n1 : n ≤ 0.10) (b0 : 0 < b) (b1 : b ≤ 0.10) (x0 : 0 < x) :
    HasDerivWithinAt (s10_S n b) ((s10_Zp n b x - n) / x) (Iic x) x := by
  obtain ⟨_, v1, v0⟩ := s10_v0 n0 n1 b0 b1
  have d0 : 0 < 1+0.36*b := by positivity
  have piece : ∀ c k C y : ℝ, y ≠ 0 → c ≠ 0 → HasDerivAt (fun z : ℝ => C + (k * (z - c) - n * log (z/c))) (k - n/y) y := by
    intro c k C y y0 c0
    have h := (((hasDerivAt_id y).sub_const c).const_mul k).sub
      ((((hasDerivAt_id y).div_const c).log (by simpa using div_ne_zero y0 c0)).const_mul n)
    refine (h.const_add C).congr_deriv ?_
    simp only [id_eq]
    field_simp
  rcases le_or_gt x (n/(1+0.36*b)) with h1 | h1
  · have eZ : s10_Zp n b x = n := by
      unfold s10_Zp
      rw [if_pos (show x ≤ 0.22 by linarith), max_eq_left]
      rw [le_div_iff₀ d0] at h1; linarith
    rw [eZ, sub_self, zero_div]
    refine (hasDerivWithinAt_const x (Iic x) (0:ℝ)).congr_of_eventuallyEq ?_ (s10_S0 n0 n1 b0 b1 h1)
    refine Filter.Eventually.mono self_mem_nhdsWithin fun y hy => ?_
    exact s10_S0 n0 n1 b0 b1 (le_trans hy h1)
  rcases le_or_gt x 0.22 with h2 | h2
  · have eZ : s10_Zp n b x = (1+0.36*b)*x := by
      unfold s10_Zp
      rw [if_pos h2, max_eq_right]
      rw [div_lt_iff₀ d0] at h1; linarith
    have e : (s10_Zp n b x - n) / x = (1+0.36*b) - n/x := by rw [eZ]; have := x0.ne'; field_simp
    rw [e]
    have D := (piece (n/(1+0.36*b)) (1+0.36*b) 0 x x0.ne' v0.ne').hasDerivWithinAt (s := Iic x)
    refine D.congr_of_eventuallyEq ?_ ((s10_S1 n0 n1 b0 b1 h1.le h2).trans (zero_add _).symm)
    have ev : ∀ᶠ y in 𝓝[Iic x] x, n/(1+0.36*b) < y := nhdsWithin_le_nhds (eventually_gt_nhds h1)
    refine (ev.and self_mem_nhdsWithin).mono fun y hy => ?_
    exact (s10_S1 n0 n1 b0 b1 hy.1.le (le_trans hy.2 h2)).trans (zero_add _).symm
  rcases le_or_gt x 0.30 with h3 | h3
  · have eZ : s10_Zp n b x = (1+0.55*b)*x := by
      unfold s10_Zp; rw [if_neg (not_le.2 h2), if_pos h3]
    have e : (s10_Zp n b x - n) / x = (1+0.55*b) - n/x := by rw [eZ]; have := x0.ne'; field_simp
    rw [e]
    have D := (piece 0.22 (1+0.55*b) ((1+0.36*b) * (0.22 - n/(1+0.36*b)) - n * log (0.22 / (n/(1+0.36*b)))) x x0.ne'
      (by norm_num)).hasDerivWithinAt (s := Iic x)
    refine D.congr_of_eventuallyEq ?_ (s10_S2 n0 n1 b0 b1 h2.le h3)
    have ev : ∀ᶠ y in 𝓝[Iic x] x, 0.22 < y := nhdsWithin_le_nhds (eventually_gt_nhds h2)
    refine (ev.and self_mem_nhdsWithin).mono fun y hy => ?_
    exact s10_S2 n0 n1 b0 b1 hy.1.le (le_trans hy.2 h3)
  · have eZ : s10_Zp n b x = (1+0.99*b)*x := by
      unfold s10_Zp; rw [if_neg (not_le.2 h2), if_neg (not_le.2 h3)]
    have e : (s10_Zp n b x - n) / x = (1+0.99*b) - n/x := by rw [eZ]; have := x0.ne'; field_simp
    rw [e]
    have D := (piece 0.30 (1+0.99*b) (((1+0.36*b) * (0.22 - n/(1+0.36*b)) - n * log (0.22 / (n/(1+0.36*b))))
      + ((1+0.55*b) * (0.30 - 0.22) - n * log (0.30 / 0.22))) x x0.ne' (by norm_num)).hasDerivWithinAt (s := Iic x)
    refine D.congr_of_eventuallyEq ?_ (s10_S3 n0 n1 b0 b1 h3.le)
    have ev : ∀ᶠ y in 𝓝[Iic x] x, 0.30 < y := nhdsWithin_le_nhds (eventually_gt_nhds h3)
    refine (ev.and self_mem_nhdsWithin).mono fun y hy => ?_
    exact s10_S3 n0 n1 b0 b1 hy.1.le

/-- `S(M) ≤ H` -/
lemma s10_SM {n b : ℝ} (n0 : 0.07 ≤ n) (n1 : n ≤ 0.10) (b0 : 0 < b) (bn : b < n) :
    s10_S n b (s10_M n b) ≤ s10_X n b - n - n * log (s10_Y n b / n) := by
  have b1 : b ≤ 0.10 := by linarith
  have M0 : 0.479 ≤ s10_M n b := by unfold s10_M; linarith
  obtain ⟨_, v1, v0⟩ := s10_v0 n0 n1 b0 b1
  have d0 : 0 < 1+0.36*b := by positivity
  have n00 : 0 < n := by linarith
  have M00 : 0 < s10_M n b := by linarith
  rw [s10_S3 n0 n1 b0 b1 (by linarith)]
  have ev : (1+0.36*b) * (n/(1+0.36*b)) = n := by field_simp
  have el : log (s10_Y n b / n) = log (0.22 / (n/(1+0.36*b))) + log (0.30/0.22) + log (s10_M n b / 0.30) := by
    rw [← log_mul (div_pos (by norm_num) v0).ne' (by norm_num),
      ← log_mul (mul_pos (div_pos (by norm_num) v0) (by norm_num)).ne' (div_pos M00 (by norm_num)).ne']
    congr 1; unfold s10_Y; have := n00.ne'; field_simp
  have k := mul_nonneg b0.le (show 0 ≤ 0.01 * s10_M n b + 0.0038 by linarith)
  rw [el]
  unfold s10_X
  linarith only [ev, k]

/-- `S(M) - S(P)` on the two lower ranges -/
lemma s10_Sdiff {n b P v : ℝ} (n0 : 0.07 ≤ n) (n1 : n ≤ 0.10) (b0 : 0 < b) (bn : b < n) (P0 : 0 < P) (Pv : P ≤ v)
    (hv : v = 0.22 ∨ (v = 0.30 ∧ 0.22 ≤ P)) :
    (0.479 - v) - 0.10 * log (0.479 / v) ≤ s10_S n b (s10_M n b) - s10_S n b P := by
  have b1 : b ≤ 0.10 := by linarith
  have M0 : 0.479 ≤ s10_M n b := by unfold s10_M; linarith
  have M00 : 0 < s10_M n b := by linarith
  obtain ⟨_, v1, v0⟩ := s10_v0 n0 n1 b0 b1
  have d0 : 0 < 1+0.36*b := by positivity
  have n00 : 0 < n := by linarith
  have vv : 0.22 ≤ v ∧ v ≤ 0.30 := by
    rcases hv with h | ⟨h, _⟩ <;> constructor <;> linarith
  have v00 : 0 < v := by linarith [vv.1]
  -- the part above `v`
  have top : (0.479 - v) - n * log (0.479 / v) ≤ s10_S n b (s10_M n b) - s10_S n b v := by
    have mono : (0.479 - v) - n * log (0.479/v) ≤ (s10_M n b - v) - n * log (s10_M n b / v) := by
      have l := log_le_sub_one_of_pos (div_pos M00 (by norm_num : (0:ℝ) < 0.479))
      have e : log (s10_M n b / v) = log (0.479/v) + log (s10_M n b / 0.479) := by
        rw [← log_mul (div_pos (by norm_num) v00).ne' (div_pos M00 (by norm_num)).ne']
        congr 1; field_simp
      have m := mul_le_mul_of_nonneg_left l n00.le
      have k : n * (s10_M n b / 0.479 - 1) ≤ s10_M n b - 0.479 := by
        have e2 : n * (s10_M n b / 0.479 - 1) = (n/0.479) * (s10_M n b - 0.479) := by ring
        rw [e2]
        exact mul_le_of_le_one_left (by linarith) (by rw [div_le_one (by norm_num)]; linarith)
      rw [e]; linarith only [m, k]
    refine mono.trans ?_
    rw [s10_S3 n0 n1 b0 b1 (by linarith)]
    rcases hv with h | ⟨h, _⟩
    · subst h
      rw [s10_S1 n0 n1 b0 b1 (by linarith) le_rfl]
      have e : log (s10_M n b / 0.22) = log (0.30/0.22) + log (s10_M n b / 0.30) := by
        rw [← log_mul (by norm_num) (div_pos M00 (by norm_num)).ne']; congr 1; field_simp
      have k := mul_nonneg b0.le (show 0 ≤ 0.55*(0.30-0.22) + 0.99*(s10_M n b - 0.30) by linarith)
      rw [e]; linarith only [k]
    · subst h
      rw [s10_S2 n0 n1 b0 b1 (by norm_num) le_rfl]
      have k := mul_nonneg b0.le (show 0 ≤ 0.99*(s10_M n b - 0.30) by linarith)
      linarith only [k]
  have bot : s10_S n b P ≤ s10_S n b v := by
    have step : ∀ c k x y : ℝ, 0 < x → x ≤ y → n ≤ k * x → k * x - n * log (x/c) ≤ k * y - n * log (y/c) → True :=
      fun _ _ _ _ _ _ _ _ => trivial
    have inc : ∀ c k x y : ℝ, 0 < c → 0 < x → x ≤ y → n ≤ k * x → 0 ≤ k →
        k * (x - c) - n * log (x/c) ≤ k * (y - c) - n * log (y/c) := by
      intro c k x y c0 x0 xy h k0
      have y0 : 0 < y := lt_of_lt_of_le x0 xy
      have l := log_le_sub_one_of_pos (div_pos y0 x0)
      have e : log (y/c) = log (x/c) + log (y/x) := by
        rw [← log_mul (div_pos x0 c0).ne' (div_pos y0 x0).ne']; congr 1; field_simp
      have m := mul_le_mul_of_nonneg_left l n00.le
      have m2 : n * (y/x - 1) ≤ k * (y - x) := by
        have e2 : n * (y/x - 1) = (n/x) * (y - x) := by field_simp
        rw [e2]
        exact mul_le_mul_of_nonneg_right (by rw [div_le_iff₀ x0]; exact h) (by linarith)
      rw [e]; linarith only [m, m2]
    have nv : n ≤ (1+0.36*b) * (n/(1+0.36*b)) := le_of_eq (by field_simp)
    rcases hv with h | ⟨h, P22⟩
    · subst h
      rcases le_or_gt P (n/(1+0.36*b)) with h1 | h1
      · rw [s10_S0 n0 n1 b0 b1 h1, s10_S1 n0 n1 b0 b1 (by linarith) le_rfl]
        have := inc (n/(1+0.36*b)) (1+0.36*b) (n/(1+0.36*b)) 0.22 v0 v0 (by linarith) nv d0.le
        rw [sub_self, mul_zero, div_self v0.ne', log_one, mul_zero, sub_zero] at this
        exact this
      · rw [s10_S1 n0 n1 b0 b1 h1.le Pv, s10_S1 n0 n1 b0 b1 (by linarith) le_rfl]
        exact inc _ _ P 0.22 v0 P0 Pv (nv.trans (mul_le_mul_of_nonneg_left h1.le d0.le)) d0.le
    · subst h
      rw [s10_S2 n0 n1 b0 b1 P22 Pv, s10_S2 n0 n1 b0 b1 (by norm_num) le_rfl]
      have := inc 0.22 (1+0.55*b) P 0.30 (by norm_num) P0 Pv (by
        have := mul_le_mul_of_nonneg_left P22 (show 0 ≤ 1+0.55*b by positivity)
        linarith only [this, n1, b0]) (by positivity)
      linarith only [this]
  have l : 0 ≤ log (0.479/v) := log_nonneg (by rw [le_div_iff₀ v00]; linarith [vv.2])
  have := mul_le_mul_of_nonneg_right n1 l
  linarith only [top, bot, this]

/-- `M_b ≤ 1 + k b` from a bound on the base -/
lemma s10_chord {X x k b : ℝ} (b0 : 0 < b) (b1 : b ≤ 0.10) (x0 : 0 < x) (X0 : 0 ≤ X) (h : X ≤ x)
    (hx : 1 ≤ x) (c : x^(0.10:ℝ) ≤ 1 + k*0.10) : X^b ≤ 1 + k*b := by
  refine (rpow_le_rpow X0 h b0.le).trans ?_
  have t := ad_tan_le (y := x^(0.10:ℝ)) (c := 1) (r := 10*b) (rpow_pos_of_pos x0 _) one_pos (by linarith) (by linarith)
  rw [one_rpow, one_mul, div_one, ← rpow_mul x0.le, show 0.10 * (10*b) = b by ring] at t
  have m := mul_le_mul_of_nonneg_left (show x^(0.10:ℝ) - 1 ≤ k*0.10 by linarith) (show 0 ≤ 10*b by linarith)
  linarith only [t, m]

lemma s10_root {x y : ℝ} (x0 : 0 ≤ x) (y0 : 0 ≤ y) (h : x ≤ y^10) : x^(0.10:ℝ) ≤ y := by
  refine le_of_pow_le_pow_left₀ (n := 10) (by norm_num) y0 ?_
  rw [← rpow_natCast (x^(0.10:ℝ)) 10, ← rpow_mul x0, show (0.10:ℝ) * ((10:ℕ):ℝ) = 1 by norm_num, rpow_one]
  exact h

set_option maxHeartbeats 400000 in
/-- the sign of FE (3) through `P = .30`, above the level `S(M)` -/
lemma s10_low30 {a b : ℝ} {φ : ℝ → ℝ} (hb : 0 < b) (hab : b < a) (hs : a + b < 1) (p : Pr a b φ)
    (ha : 0.90 ≤ a) (ha' : a ≤ 0.93) (t : ℝ) (hP : (1-a)/1.30 ≤ Pp a b (dens φ) t) (h30 : Pp a b (dens φ) t ≤ 0.30)
    (hF : Qp a b (dens φ) t * (1 - sl b (dens φ) t) < b / 1.56) :
    1 - sl a (dens φ) t < b ∧
    (s10_S (1-a) b (s10_M (1-a) b) + b * (1 + log (1.56/b)) < s10_S (1-a) b (Pp a b (dens φ) t)
        - b * log (Qp a b (dens φ) t * (1 - sl b (dens φ) t)) + 1.56 * (Qp a b (dens φ) t * (1 - sl b (dens φ) t)) →
      (s10_Zp (1-a) b (Pp a b (dens φ) t) - (1-a)) * ((1 - sl a (dens φ) t)
          - 1.56 * (Qp a b (dens φ) t * (1 - sl b (dens φ) t)))
        + (b - 1.56 * (Qp a b (dens φ) t * (1 - sl b (dens φ) t)))
          * (Pp a b (dens φ) t * Mt (dens φ) b t * (1 + (1 - sl a (dens φ) t) / (1 - sl b (dens φ) t))
            - s10_Zp (1-a) b (Pp a b (dens φ) t)) ≤ 0) := by
  have H := adm hb hab hs p t
  have a0 : 0 < a := hb.trans hab
  have w0 : 0 < sl b (dens φ) t := H.w0
  have wu : sl b (dens φ) t ≤ sl a (dens φ) t := H.wu
  have u1 : sl a (dens φ) t < 1 := H.u1
  have q0 : 0 < Qp a b (dens φ) t := H.Q0
  have P0 : 0 < Pp a b (dens φ) t := H.P0
  have qF := s10_qF hb hab hs p ha t
  have gF := ps_gF hb hab hs p t
  have Mbd := fun h => ps_Mb_bd hb hab hs p t h
  have Mb0 := ps_Mj_pos hb hab hs p t (j := b) (by linarith) (by linarith)
  have Pr := s10_pr hb hs ha ha' hP
  obtain ⟨n, hn⟩ : ∃ n, n = 1 - a := ⟨_, rfl⟩
  obtain ⟨u, hu⟩ : ∃ u, u = sl a (dens φ) t := ⟨_, rfl⟩
  obtain ⟨w, hw⟩ : ∃ w, w = sl b (dens φ) t := ⟨_, rfl⟩
  obtain ⟨P, hPP⟩ : ∃ P, P = Pp a b (dens φ) t := ⟨_, rfl⟩
  obtain ⟨q, hqq⟩ : ∃ q, q = Qp a b (dens φ) t := ⟨_, rfl⟩
  obtain ⟨M, hM⟩ : ∃ M, M = Mt (dens φ) b t := ⟨_, rfl⟩
  have n0 : 0.07 ≤ n := by linarith
  have n1 : n ≤ 0.10 := by linarith
  have bn : b < n := by linarith
  have b1 : b ≤ 0.10 := by linarith
  have gF' : 0 < P^(n/(1-b)) - (1 - n/(1-b)) * q →
      (1 - u) / (1 - w) / q ≤ 1 / (P^(n/(1-b)) - (1 - n/(1-b)) * q) := by
    rw [hu, hw, hPP, hqq, hn]; exact gF
  have Mbd' : q < 1 → M ≤ ((1 + 4^b * P) / (1 - q))^b := by rw [hM, hPP, hqq]; exact Mbd
  rw [← hw] at w0 wu hF qF
  rw [← hu] at wu u1
  rw [← hPP] at P0 h30 hP qF
  rw [← hqq] at q0 hF qF
  rw [← hM] at Mb0
  rw [← hPP, ← hn] at Pr
  rw [← hn] at hP
  rw [← hn, ← hu, ← hw, ← hPP, ← hqq, ← hM]
  have l0 : 0 < 1 - w := by linarith
  have F0 : 0 < q * (1-w) := mul_pos q0 l0
  have r0 : 0 < n/(1-b) := div_pos (by linarith) (by linarith)
  have r9 : n/(1-b) ≤ 1/9 := by rw [div_le_iff₀ (by linarith)]; linarith
  -- `q` from `F`
  have qb : ∀ f v : ℝ, q*(1-w) ≤ f*b/1.56 → P ≤ v → v ≤ 0.30 → 0 ≤ f →
      q * (1 - 1.245*v) ≤ b * (f/1.56 + 0.080*v) := by
    intro f v hf Pv v3 f0
    have h1 := mul_le_mul_of_nonneg_left
      (show 1 - 1.245*v ≤ 1 - (1+2.45*b)*P by
        have := mul_le_mul (show 1+2.45*b ≤ 1.245 by linarith) Pv P0.le (by norm_num : (0:ℝ) ≤ 1.245)
        linarith only [this]) q0.le
    have h2 := mul_le_mul_of_nonneg_left Pv (show 0 ≤ 0.080*b by positivity)
    have e : b * (f/1.56 + 0.080*v) = f*b/1.56 + 0.080*b*v := by ring
    linarith only [h1, h2, qF, hf, e]
  have F1 : q*(1-w) ≤ 1*b/1.56 := by rw [one_mul]; exact hF.le
  have q1 := qb 1 0.30 F1 h30 le_rfl (by norm_num)
  have q107 : q ≤ 0.107 := by linarith only [q1, b1]
  have den : 0.644 ≤ P^(n/(1-b)) - (1 - n/(1-b)) * q := by
    have h := mul_le_mul (show 1 - n/(1-b) ≤ 1 by linarith) q107 q0.le (by norm_num)
    linarith only [h, Pr]
  have gq : ∀ d : ℝ, 0 < d → d ≤ P^(n/(1-b)) - (1 - n/(1-b)) * q → (1-u) ≤ (q*(1-w)) / d := by
    intro d d0 hd
    have h := (gF' (by linarith only [den])).trans (one_div_le_one_div_of_le d0 hd)
    rw [div_le_iff₀ q0, div_le_iff₀ l0] at h
    exact h.trans (le_of_eq (by ring))
  have small : 1 - u < b := by
    have h := gq 0.644 (by norm_num) den
    refine h.trans_lt ?_
    rw [div_lt_iff₀ (by norm_num)]
    have := (lt_div_iff₀ (by norm_num : (0:ℝ) < 1.56)).1 hF
    linarith only [this, hb]
  refine ⟨small, fun level => ?_⟩
  -- `f` is small
  obtain ⟨f, hf⟩ : ∃ f, f = 1.56*(q*(1-w))/b := ⟨_, rfl⟩
  have f0 : 0 < f := by rw [hf]; exact div_pos (by linarith) hb
  have f1 : f < 1 := by
    rw [hf, div_lt_one hb]
    have := (lt_div_iff₀ (by norm_num : (0:ℝ) < 1.56)).1 hF
    linarith only [this]
  have eF : q*(1-w) = f*b/1.56 := by rw [hf]; field_simp
  have lv : s10_S n b (s10_M n b) - s10_S n b P < b * (f - 1 - log f) := by
    have e1 : log (q*(1-w)) = log f - log (1.56/b) := by
      rw [← log_div f0.ne' (div_pos (by norm_num) hb).ne']; congr 1; rw [eF]; field_simp
    have e2 : 1.56 * (q*(1-w)) = b*f := by rw [eF]; ring
    rw [e1, e2] at level
    linarith only [level]
  have fsmall : ∀ v c : ℝ, (v = 0.22 ∨ (v = 0.30 ∧ 0.22 ≤ P)) → P ≤ v → 0 < c → c < 1 →
      c - 1 - log c ≤ ((0.479 - v) - 0.10 * log (0.479/v))/0.10 → f < c := by
    intro v c hv Pv c0 c1 hc
    by_contra e
    have e' := not_lt.1 e
    have d := s10_Sdiff n0 n1 hb bn P0 Pv hv
    have A : f - 1 - log f ≤ c - 1 - log c := by
      have l := log_le_sub_one_of_pos (div_pos c0 f0)
      rw [log_div c0.ne' f0.ne'] at l
      have h : c/f - 1 ≤ c - f := by
        have e2 : c/f - 1 = (c - f)/f := by field_simp
        rw [e2, div_le_iff₀ f0]
        nlinarith only [mul_nonneg (show 0 ≤ f - c by linarith) (show 0 ≤ 1 - f by linarith)]
      linarith only [l, h]
    have A0 : 0 ≤ f - 1 - log f := by have := log_le_sub_one_of_pos f0; linarith
    have m := mul_le_mul_of_nonneg_right (show b ≤ 0.10 from b1) A0
    rw [le_div_iff₀ (by norm_num)] at hc
    linarith only [d, lv, m, A, hc]
  -- the common conclusion
  have fin : ∀ lam y k qk : ℝ, 0 ≤ lam → 0 ≤ k → 0 ≤ y → y ≤ 1.35 → 0 ≤ qk → q ≤ qk*b → M ≤ 1 + k*b →
      (1-u) ≤ y * (q*(1-w)) → (1 + k*b) * (1 + y*(qk*b)) ≤ 1 + lam*b → (1+lam*b)*P ≤ s10_Zp n b P →
      n ≤ s10_Zp n b P →
      (s10_Zp n b P - n) * ((1-u) - 1.56*(q*(1-w))) + (b - 1.56*(q*(1-w))) * (P * M * (1 + (1-u)/(1-w)) - s10_Zp n b P) ≤ 0 := by
    intro lam y k qk _ k0 y0 y1 _ qq Mk gy prod Zl nZ
    have h1 : (1-u) - 1.56*(q*(1-w)) ≤ 0 := by
      have := mul_le_mul_of_nonneg_right (show y ≤ 1.56 by linarith) F0.le
      linarith only [gy, this]
    have R : (1-u)/(1-w) ≤ y*q := by
      rw [div_le_iff₀ l0]; linarith only [gy]
    have J : P * M * (1 + (1-u)/(1-w)) ≤ s10_Zp n b P := by
      have R0 : 0 ≤ (1-u)/(1-w) := div_nonneg (by linarith) l0.le
      have h2 : 1 + (1-u)/(1-w) ≤ 1 + y*(qk*b) := by
        have := mul_le_mul_of_nonneg_left qq y0
        linarith only [R, this]
      have h3 := mul_le_mul Mk h2 (by linarith) (by positivity)
      have h4 := mul_le_mul_of_nonneg_left (h3.trans prod) P0.le
      linarith only [h4, Zl]
    have h5 : 0 ≤ b - 1.56*(q*(1-w)) := by
      have := (lt_div_iff₀ (by norm_num : (0:ℝ) < 1.56)).1 hF
      linarith only [this]
    have p1 := mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.2 nZ) h1
    have p2 := mul_nonpos_of_nonneg_of_nonpos h5 (sub_nonpos.2 J)
    linarith only [p1, p2]
  have h4 : (4:ℝ)^b ≤ 1.15 := by
    refine (rpow_le_rpow_of_exponent_le (by norm_num) b1).trans (s10_root (by norm_num) (by norm_num) (by norm_num))
  have Mk : ∀ v c x k : ℝ, P ≤ v → q ≤ c → c < 1 → 0 ≤ v → (1 + 1.15*v)/(1-c) ≤ x → 1 ≤ x → x ≤ (1+k*0.10)^10 →
      0 ≤ k → M ≤ 1 + k*b := by
    intro v c x k Pv qc c1 v0 bx x1 xk k0
    refine (Mbd' (by linarith)).trans ?_
    have num : 0 ≤ 1 + 4^b * P := by
      have := mul_nonneg (rpow_nonneg (show (0:ℝ) ≤ 4 by norm_num) b) P0.le
      linarith
    refine s10_chord hb b1 (x := x) (by linarith) (div_nonneg num (by linarith)) ?_ x1
      (s10_root (by linarith) (by positivity) xk)
    refine le_trans (div_le_div₀ (by linarith) ?_ (by linarith) (by linarith)) bx
    have := mul_le_mul h4 Pv P0.le (by norm_num : (0:ℝ) ≤ 1.15)
    linarith only [this]
  rcases le_or_gt P 0.22 with h22 | h22
  · have fs := fsmall 0.22 0.067 (Or.inl rfl) h22 (by norm_num) (by norm_num) (by
      have e1 : log (0.067:ℝ) = log 1.072 - 4 * log 2 := by
        rw [show (0.067:ℝ) = 1.072 / 2^(4:ℕ) by norm_num, log_div (by norm_num) (by norm_num), log_pow]; norm_num
      have e2 : log (0.479/0.22 : ℝ) = log 2 + log (479/440) := by
        rw [← log_mul (by norm_num) (by norm_num)]; norm_num
      have h1 := (s10_log (y := 1.072) (by norm_num)).1
      have h2 := (s10_log (y := 479/440) (by norm_num)).2
      norm_num at h1 h2 e1 e2 ⊢
      have l := log_two_gt_d9
      have l' := log_two_lt_d9
      linarith only [e1, e2, h1, h2, l, l'])
    have Fs : q*(1-w) ≤ 0.067*b/1.56 := by
      rw [eF]; exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right fs.le hb.le) (by norm_num)
    have q2 := qb 0.067 0.22 Fs h22 (by norm_num) (by norm_num)
    have q86 : q ≤ 0.086*b := by linarith only [q2, hb]
    have q3 : q ≤ 0.0086 := by linarith only [q86, b1]
    have den2 : 0.7424 ≤ P^(n/(1-b)) - (1 - n/(1-b)) * q := by
      have h := mul_le_mul (show 1 - n/(1-b) ≤ 1 by linarith) q3 q0.le (by norm_num)
      linarith only [h, Pr]
    have gy : 1 - u ≤ 1.35 * (q*(1-w)) := by
      refine (gq 0.7424 (by norm_num) den2).trans ?_
      rw [div_le_iff₀ (by norm_num)]; linarith only [F0]
    have M24 := Mk 0.22 0.0086 1.2639 0.24 h22 q3 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num)
    have eZ : s10_Zp n b P = max n ((1+0.36*b)*P) := by unfold s10_Zp; rw [if_pos h22]
    exact fin 0.36 1.35 0.24 0.086 (by norm_num) (by norm_num) (by norm_num) le_rfl (by norm_num) q86 M24 gy
      (by nlinarith only [mul_nonneg hb.le (show 0 ≤ 0.10 - b by linarith), hb])
      (eZ ▸ le_max_right _ _) (eZ ▸ le_max_left _ _)
  · have fs := fsmall 0.30 0.115 (Or.inr ⟨rfl, h22.le⟩) h30 (by norm_num) (by norm_num) (by
      have e1 : log (0.115:ℝ) = -log (1/0.92) - 3 * log 2 := by
        rw [one_div, log_inv, neg_neg, show (0.115:ℝ) = 0.92 / 2^(3:ℕ) by norm_num,
          log_div (by norm_num) (by norm_num), log_pow]; norm_num
      have h1 := (s10_log (y := 1/0.92) (by norm_num)).2
      have h2 := (s10_log (y := 479/300) (by norm_num)).2
      have e2 : log (0.479/0.30 : ℝ) = log (479/300) := by norm_num
      norm_num at h1 h2 e1 e2 ⊢
      have l := log_two_gt_d9
      have l' := log_two_lt_d9
      linarith only [e1, e2, h1, h2, l, l'])
    have Fs : q*(1-w) ≤ 0.115*b/1.56 := by
      rw [eF]; exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right fs.le hb.le) (by norm_num)
    have q2 := qb 0.115 0.30 Fs h30 le_rfl (by norm_num)
    have q157 : q ≤ 0.157*b := by linarith only [q2, hb]
    have q3 : q ≤ 0.0157 := by linarith only [q157, b1]
    have P9 : 0.845 ≤ P^(n/(1-b)) := by
      have h1 : (0.22:ℝ)^(n/(1-b)) ≤ P^(n/(1-b)) := rpow_le_rpow (by norm_num) h22.le r0.le
      have h2 : (0.22:ℝ)^((1:ℝ)/9) ≤ (0.22:ℝ)^(n/(1-b)) := rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num) r9
      have h3 : (0.845:ℝ) ≤ (0.22:ℝ)^((1:ℝ)/9) := by
        refine le_of_pow_le_pow_left₀ (n := 9) (by norm_num) (rpow_nonneg (by norm_num) _) ?_
        rw [← rpow_natCast ((0.22:ℝ)^((1:ℝ)/9)) 9, ← rpow_mul (by norm_num),
          show (1:ℝ)/9 * ((9:ℕ):ℝ) = 1 by norm_num, rpow_one]
        norm_num
      linarith only [h1, h2, h3]
    have den2 : 0.829 ≤ P^(n/(1-b)) - (1 - n/(1-b)) * q := by
      have h := mul_le_mul (show 1 - n/(1-b) ≤ 1 by linarith) q3 q0.le (by norm_num)
      linarith only [h, P9]
    have gy : 1 - u ≤ 1.21 * (q*(1-w)) := by
      refine (gq 0.829 (by norm_num) den2).trans ?_
      rw [div_le_iff₀ (by norm_num)]; linarith only [F0]
    have M32 := Mk 0.30 0.0157 1.3668 0.32 h30 q3 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num)
    have eZ : s10_Zp n b P = (1+0.55*b)*P := by unfold s10_Zp; rw [if_neg (not_le.2 h22), if_pos h30]
    refine fin 0.55 1.21 0.32 0.157 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) q157 M32 gy
      (by nlinarith only [mul_nonneg hb.le (show 0 ≤ 0.10 - b by linarith), hb])
      (le_of_eq eZ.symm) ?_
    rw [eZ]
    have := mul_le_mul_of_nonneg_left h22.le (show 0 ≤ 1+0.55*b by positivity)
    linarith only [this, n1, hb]

set_option maxHeartbeats 400000 in
/-- ASCENT-FALL: the sign of FE (3) above `P = .30` -/
lemma s10_high30 {a b : ℝ} {φ : ℝ → ℝ} (hb : 0 < b) (hab : b < a) (hs : a + b < 1) (p : Pr a b φ)
    (ha : 0.90 ≤ a) (ha' : a ≤ 0.93) (t : ℝ) (h30 : 0.30 < Pp a b (dens φ) t)
    (hM : Pp a b (dens φ) t ≤ s10_M (1-a) b)
    (hF : Qp a b (dens φ) t * (1 - sl b (dens φ) t) < b / 1.56) :
    1 - sl a (dens φ) t < b ∧
      (s10_Zp (1-a) b (Pp a b (dens φ) t) - (1-a)) * ((1 - sl a (dens φ) t)
          - 1.56 * (Qp a b (dens φ) t * (1 - sl b (dens φ) t)))
        + (b - 1.56 * (Qp a b (dens φ) t * (1 - sl b (dens φ) t)))
          * (Pp a b (dens φ) t * Mt (dens φ) b t * (1 + (1 - sl a (dens φ) t) / (1 - sl b (dens φ) t))
            - s10_Zp (1-a) b (Pp a b (dens φ) t)) ≤ 0 := by
  have H := adm hb hab hs p t
  have a0 : 0 < a := hb.trans hab
  have w0 : 0 < sl b (dens φ) t := H.w0
  have wu : sl b (dens φ) t ≤ sl a (dens φ) t := H.wu
  have u1 : sl a (dens φ) t < 1 := H.u1
  have q0 : 0 < Qp a b (dens φ) t := H.Q0
  have P0 : 0 < Pp a b (dens φ) t := H.P0
  have qF := s10_qF hb hab hs p ha t
  have gF := ps_gF hb hab hs p t
  have M10 : 0 < Mt (dens φ) 1 t := H.M0
  have M14 : Mt (dens φ) 1 t ≤ 4 := H.M4
  have M2 := H.M2
  have Mb0 := ps_Mj_pos hb hab hs p t (j := b) (by linarith) (by linarith)
  have Mb1 := (ad_L3 hb hab hs p t).2.2.2
  obtain ⟨n, hn⟩ : ∃ n, n = 1 - a := ⟨_, rfl⟩
  obtain ⟨u, hu⟩ : ∃ u, u = sl a (dens φ) t := ⟨_, rfl⟩
  obtain ⟨w, hw⟩ : ∃ w, w = sl b (dens φ) t := ⟨_, rfl⟩
  obtain ⟨P, hPP⟩ : ∃ P, P = Pp a b (dens φ) t := ⟨_, rfl⟩
  obtain ⟨q, hqq⟩ : ∃ q, q = Qp a b (dens φ) t := ⟨_, rfl⟩
  obtain ⟨M, hMM⟩ : ∃ M, M = Mt (dens φ) b t := ⟨_, rfl⟩
  obtain ⟨m, hm⟩ : ∃ m, m = Mt (dens φ) 1 t := ⟨_, rfl⟩
  have n0 : 0.07 ≤ n := by linarith
  have n1 : n ≤ 0.10 := by linarith
  have bn : b < n := by linarith
  have b1 : b ≤ 0.10 := by linarith
  have gF' : 0 < P^(n/(1-b)) - (1 - n/(1-b)) * q →
      (1 - u) / (1 - w) / q ≤ 1 / (P^(n/(1-b)) - (1 - n/(1-b)) * q) := by
    rw [hu, hw, hPP, hqq, hn]; exact gF
  rw [← hw] at w0 wu hF qF M2
  rw [← hu] at wu u1 M2
  rw [← hPP] at P0 h30 hM qF M2
  rw [← hqq] at q0 hF qF M2
  rw [← hMM] at Mb0
  rw [← hMM, ← hm] at Mb1
  rw [← hm] at M10 M14 M2
  rw [← hn] at hM
  rw [← hn, ← hu, ← hw, ← hPP, ← hqq, ← hMM]
  have l0 : 0 < 1 - w := by linarith
  have F0 : 0 < q * (1-w) := mul_pos q0 l0
  obtain ⟨f, hf⟩ : ∃ f, f = 1.56*(q*(1-w))/b := ⟨_, rfl⟩
  have f0 : 0 < f := by rw [hf]; exact div_pos (by linarith) hb
  have f1 : f < 1 := by
    rw [hf, div_lt_one hb]
    have := (lt_div_iff₀ (by norm_num : (0:ℝ) < 1.56)).1 hF
    linarith only [this]
  have eF : q*(1-w) = f*b/1.56 := by rw [hf]; field_simp
  have PM : P ≤ 0.668 - 1.89*b := by
    refine hM.trans ?_
    unfold s10_M; linarith only [n1]
  -- `q` is bounded by `b(.162 + 1.94 f)` and `.0134 + .159 f`
  have q1 : q * (0.332 + 0.2534*b + 4.6305*b^2) ≤ b * (0.641026*f + 0.05344) := by
    have h1 : 0.332 + 0.2534*b + 4.6305*b^2 ≤ 1 - (1+2.45*b)*P := by
      have := mul_le_mul_of_nonneg_left PM (show 0 ≤ 1+2.45*b by positivity)
      linarith only [this]
    have h2 := mul_le_mul_of_nonneg_left h1 q0.le
    have h3 := mul_le_mul_of_nonneg_left (show P ≤ 0.668 by linarith) (show 0 ≤ 0.080*b by positivity)
    have h4 : q*(1-w) ≤ b*(0.641026*f) := by
      have := mul_le_mul_of_nonneg_left (show (1/1.56:ℝ) ≤ 0.641026 by norm_num) (mul_nonneg f0.le hb.le)
      have e : f*b/1.56 = f*b*(1/1.56) := by ring
      rw [eF]; linarith only [this, e]
    linarith only [h2, h3, h4, qF]
  have qa : q ≤ b * (0.162 + 1.94*f) := by
    have h1 : q * 0.332 ≤ q * (0.332 + 0.2534*b + 4.6305*b^2) :=
      mul_le_mul_of_nonneg_left (by have := sq_nonneg b; linarith) q0.le
    have := mul_nonneg hb.le f0.le
    linarith only [h1, q1, this, hb]
  have qc : q ≤ 0.0134 + 0.159*f := by
    have den : 0 < 0.332 + 0.2534*b + 4.6305*b^2 := by have := sq_nonneg b; linarith
    have key : b ≤ 0.24775 * (0.332 + 0.2534*b + 4.6305*b^2) := by
      nlinarith only [mul_nonneg (show 0 ≤ 0.10 - b by linarith) (show 0 ≤ 0.8225 - 1.147*b by linarith)]
    have h := mul_le_mul_of_nonneg_right key (show 0 ≤ 0.641026*f + 0.05344 by linarith)
    have h2 := q1.trans h
    have h3 : q ≤ 0.24775 * (0.641026*f + 0.05344) := le_of_mul_le_mul_right (by linarith only [h2]) den
    linarith only [h3, f0]
  -- `y ≤ 1/(U - D f)`
  have r0 : 0 < n/(1-b) := div_pos (by linarith) (by linarith)
  have r9 : n/(1-b) ≤ 1/9 := by rw [div_le_iff₀ (by linarith)]; linarith
  have q173 : q ≤ 0.173 := by linarith only [qc, f1]
  have den : 0.862 - 0.142*f ≤ P^(n/(1-b)) - (1 - n/(1-b)) * q := by
    have h1 : (0.30:ℝ)^(n/(1-b)) ≤ P^(n/(1-b)) := rpow_le_rpow (by norm_num) h30.le r0.le
    have h9 : (0.8747:ℝ) ≤ (0.30:ℝ)^((1:ℝ)/9) := by
      refine le_of_pow_le_pow_left₀ (n := 9) (by norm_num) (rpow_nonneg (by norm_num) _) ?_
      rw [← rpow_natCast ((0.30:ℝ)^((1:ℝ)/9)) 9, ← rpow_mul (by norm_num),
        show (1:ℝ)/9 * ((9:ℕ):ℝ) = 1 by norm_num, rpow_one]
      norm_num
    -- `.30^r - (1-r) q` decreases in `r`
    have h2 : (0.30:ℝ)^((1:ℝ)/9) + (0.30:ℝ)^((1:ℝ)/9) * 1.2 * (1/9 - n/(1-b)) ≤ (0.30:ℝ)^(n/(1-b)) := by
      have e : (0.30:ℝ)^(n/(1-b)) = (0.30:ℝ)^((1:ℝ)/9) * exp (-(log 0.30) * (1/9 - n/(1-b))) := by
        rw [rpow_def_of_pos (by norm_num : (0:ℝ) < 0.30), rpow_def_of_pos (by norm_num : (0:ℝ) < 0.30), ← exp_add]
        congr 1; ring
      have l : 1.2 ≤ -(log 0.30) := by
        have h := (s10_log (y := 1/0.30) (by norm_num)).1
        rw [one_div, log_inv] at h
        norm_num at h ⊢
        linarith only [h]
      have h3 := add_one_le_exp (-(log 0.30) * (1/9 - n/(1-b)))
      have h4 := mul_le_mul_of_nonneg_right l (show 0 ≤ 1/9 - n/(1-b) by linarith)
      have h5 := mul_le_mul_of_nonneg_left (show 1 + 1.2 * (1/9 - n/(1-b)) ≤ exp (-(log 0.30) * (1/9 - n/(1-b)))
        by linarith only [h3, h4]) (rpow_nonneg (show (0:ℝ) ≤ 0.30 by norm_num) ((1:ℝ)/9))
      rw [e]; linarith only [h5]
    have h6 : (1/9 - n/(1-b)) * q ≤ (0.30:ℝ)^((1:ℝ)/9) * 1.2 * (1/9 - n/(1-b)) := by
      rw [mul_comm ((0.30:ℝ)^((1:ℝ)/9) * 1.2)]
      exact mul_le_mul_of_nonneg_left (by linarith only [h9, q173]) (by linarith)
    have e : (1 - n/(1-b)) * q = (8/9) * q + (1/9 - n/(1-b)) * q := by ring
    linarith only [h1, h9, h2, h6, e, qc, f0]
  have Ud : 0 < 0.862 - 0.142*f := by linarith only [f1]
  have gy : 1 - u ≤ (q*(1-w)) / (0.862 - 0.142*f) := by
    have h := (gF' (by linarith only [den, Ud])).trans (one_div_le_one_div_of_le Ud den)
    rw [div_le_iff₀ q0, div_le_iff₀ l0] at h
    exact h.trans (le_of_eq (by ring))
  obtain ⟨y, hy⟩ : ∃ y, y = (1-u)/(q*(1-w)) := ⟨_, rfl⟩
  have eg : 1 - u = y * (q*(1-w)) := by rw [hy]; field_simp
  have y0 : 0 ≤ y := by rw [hy]; exact div_nonneg (by linarith) F0.le
  have yU : y * (0.862 - 0.142*f) ≤ 1 := by
    have h := mul_le_mul_of_nonneg_right gy Ud.le
    have e : q*(1-w) / (0.862 - 0.142*f) * (0.862 - 0.142*f) = q*(1-w) := by field_simp
    rw [e, eg] at h
    exact le_of_mul_le_mul_right (by linarith only [h]) F0
  have y139 : y ≤ 1.39 := by
    have := mul_le_mul_of_nonneg_left (show 0.72 ≤ 0.862 - 0.142*f by linarith only [f1]) y0
    linarith only [this, yU]
  have gL : 1 - u - 1.56*(q*(1-w)) = (q*(1-w)) * (y - 1.56) := by rw [eg]; ring
  have small : 1 - u < b := by
    have h := mul_le_mul_of_nonneg_right y139 F0.le
    have := (lt_div_iff₀ (by norm_num : (0:ℝ) < 1.56)).1 hF
    linarith only [eg, h, this, F0, hb]
  refine ⟨small, ?_⟩
  -- `M_b ≤ 1 + .68 b`
  have Mb68 : M ≤ 1 + 0.68*b := by
    have c10 : (1.925:ℝ)^(0.10:ℝ) ≤ 1 + 0.68*0.10 := s10_root (by norm_num) (by norm_num) (by norm_num)
    have mm : M ≤ (max 1 m)^b := Mb1.trans (rpow_le_rpow M10.le (le_max_right _ _) hb.le)
    rcases le_or_gt m 1 with h | h
    · rw [max_eq_left h, one_rpow] at mm
      linarith only [mm, hb]
    rw [max_eq_right h.le] at mm M2
    have m4b : m^b ≤ 4^b := rpow_le_rpow M10.le M14 hb.le
    have ma : m^a ≤ m := by
      have := rpow_le_rpow_of_exponent_le h.le (show a ≤ 1 by linarith)
      rwa [rpow_one] at this
    have k1 : m ≤ 1 + 4^b * (0.668 - 1.89*b) + q*m := by
      have A : 0 ≤ 2 * (1 - u) * (1 - w) / (2 - u - w) :=
        div_nonneg (mul_nonneg (mul_nonneg (by norm_num) (by linarith)) l0.le) (by linarith)
      have B := mul_le_mul PM m4b (rpow_nonneg M10.le b) (by linarith)
      have C := mul_le_mul_of_nonneg_left ma q0.le
      linarith only [M2, A, B, C]
    have k2 : (4:ℝ)^b * (0.668 - 1.89*b) ≤ 0.668 - 0.96*b := by
      obtain ⟨x, hx⟩ : ∃ x, x = b * log 4 := ⟨_, rfl⟩
      have l4 : 1.38629 ≤ log 4 ∧ log 4 ≤ 1.3863 := by
        have e : log 4 = 2 * log 2 := by rw [show (4:ℝ) = 2^(2:ℕ) by norm_num, log_pow]; norm_num
        have l := log_two_gt_d9
        have l' := log_two_lt_d9
        constructor <;> linarith only [e, l, l']
      have x0 : 0 ≤ x := by rw [hx]; exact mul_nonneg hb.le (by linarith only [l4.1])
      have xb : x ≤ 1.3863*b := by
        rw [hx, mul_comm 1.3863]; exact mul_le_mul_of_nonneg_left l4.2 hb.le
      have x1 : x ≤ 1 := by linarith only [xb, b1]
      have e4 : (4:ℝ)^b = exp x := by rw [rpow_def_of_pos (by norm_num), hx, mul_comm]
      have e3 : exp x ≤ 1 + x + x^2/2 + x^3*(2/9) := by
        have h := Real.exp_bound' x0 x1 (n := 3) (by norm_num)
        norm_num [Finset.sum_range_succ, Nat.factorial] at h
        linarith only [h]
      have m2 := pow_le_pow_left₀ x0 xb 2
      have m3 := pow_le_pow_left₀ x0 xb 3
      have b2 : b^2 ≤ 0.10*b := by rw [sq]; exact mul_le_mul_of_nonneg_right b1 hb.le
      have b3 : b^3 ≤ 0.01*b := by
        have := mul_le_mul_of_nonneg_left (mul_le_mul b1 b1 hb.le (by norm_num : (0:ℝ) ≤ 0.10)) hb.le
        have e : b^3 = b * (b*b) := by ring
        linarith only [this, e]
      have b2' : 0 ≤ b^2 := sq_nonneg _
      have b3' : 0 ≤ b^3 := pow_nonneg hb.le 3
      have e5 : exp x ≤ 1 + 1.3863*b + 0.961*b^2 + 0.5921*b^3 := by
        have e6 : (1.3863*b)^2 ≤ 1.922*b^2 := by
          rw [mul_pow]; exact mul_le_mul_of_nonneg_right (by norm_num) b2'
        have e7 : (1.3863*b)^3 ≤ 2.6643*b^3 := by
          rw [mul_pow]; exact mul_le_mul_of_nonneg_right (by norm_num) b3'
        linarith only [e3, xb, m2, m3, e6, e7, b3']
      rw [e4]
      have := mul_le_mul_of_nonneg_right e5 (show 0 ≤ 0.668 - 1.89*b by linarith)
      have e8 : (1 + 1.3863*b + 0.961*b^2 + 0.5921*b^3) * (0.668 - 1.89*b)
          = 0.668 - 0.9639516*b - 1.978159*b^2 - 1.4207672*b^3 - 1.119069*(b^3*b) := by ring
      have b4 : 0 ≤ b^3*b := mul_nonneg b3' hb.le
      linarith only [this, e8, b2', b3', b4, hb]
    have k3 : q ≤ 2.11*b := by
      have := mul_le_mul_of_nonneg_left (show 0.162 + 1.94*f ≤ 2.11 by linarith only [f1]) hb.le
      linarith only [qa, this]
    have m19 : m ≤ 1.925 := by
      have h1 : m * (1-q) ≤ 1.668 - 0.96*b := by linarith only [k1, k2]
      have h2 : 1.668 - 0.96*b ≤ 1.925 * (1-q) := by
        rcases le_total b 0.0812 with h | h
        · linarith only [k3, h]
        · linarith only [q173, h]
      exact le_of_mul_le_mul_right (h1.trans h2) (by linarith)
    exact mm.trans (s10_chord hb b1 (x := 1.925) (by norm_num) M10.le m19 (by norm_num) c10)
  -- the sign
  have eZ : s10_Zp n b P = (1+0.99*b)*P := by
    unfold s10_Zp; rw [if_neg (not_le.2 (by linarith)), if_neg (not_le.2 h30)]
  have zb : 7.65 * b * P ≤ s10_Zp n b P - n := by
    rw [eZ]
    have h := mul_le_mul h30.le (show 1 - 6.66*0.10 ≤ 1 - 6.66*b by linarith) (by norm_num) P0.le
    linarith only [h, n1]
  have R : (1-u)/(1-w) = y*q := by rw [eg]; field_simp
  rw [R]
  have JZ : P * M * (1 + y*q) - s10_Zp n b P ≤ P * (b * (2.117*f - 0.0942) * y) := by
    have h1 := mul_le_mul_of_nonneg_right Mb68 (show 0 ≤ 1 + y*q by have := mul_nonneg y0 q0.le; linarith)
    have h2 : M * (1 + y*q) - (1+0.99*b) ≤ b * (2.117*f - 0.0942) * y := by
      -- `-.31 b + 1.068 y q`, and `1 ≥ y (U - D f)`
      have h3 := mul_le_mul_of_nonneg_left yU (show 0 ≤ 0.31*b by positivity)
      have h4 := mul_le_mul_of_nonneg_left qa (show 0 ≤ 1.068*y by positivity)
      have h5 := mul_le_mul_of_nonneg_right (show 1+0.68*b ≤ 1.068 by linarith) (mul_nonneg y0 q0.le)
      have h6 := mul_nonneg (mul_nonneg hb.le y0) f0.le
      have h7 := mul_nonneg hb.le y0
      linarith only [h1, h3, h4, h5, h6, h7]
    have := mul_le_mul_of_nonneg_left h2 P0.le
    rw [eZ]; linarith only [this]
  have poly : (1-f) * (2.117*f - 0.0942) ≤ 7.65*f*(0.862 - 0.142*f - 0.641026) := by
    nlinarith only [sq_nonneg (0.3069*(1-f) - 0.775*f), mul_nonneg f0.le (show 0 ≤ 1-f by linarith)]
  have ybound : (0.862 - 0.142*f - 0.641026) * y ≤ (1 - y/1.56) := by
    have e : (0.862 - 0.142*f - 0.641026) * y = y * (0.862 - 0.142*f) - y*0.641026 := by ring
    have e2 : y/1.56 = y * (1/1.56) := by ring
    have h := mul_le_mul_of_nonneg_left (show (1/1.56:ℝ) ≤ 0.641026 by norm_num) y0
    linarith only [e, e2, h, yU]
  have main : (1-f) * (P * M * (1 + y*q) - s10_Zp n b P) ≤ (s10_Zp n b P - n) * f * (1 - y/1.56) := by
    have h1 := mul_le_mul_of_nonneg_left JZ (show 0 ≤ 1-f by linarith)
    have h2 := mul_le_mul_of_nonneg_left poly (show 0 ≤ P*b*y by have := mul_nonneg (mul_nonneg P0.le hb.le) y0; linarith)
    have h3 := mul_le_mul_of_nonneg_left ybound (show 0 ≤ 7.65*b*P*f by
      have := mul_nonneg (mul_nonneg hb.le P0.le) f0.le; linarith)
    have y156 : 0 ≤ 1 - y/1.56 := by
      rw [sub_nonneg, div_le_one (by norm_num)]; linarith
    have h4 := mul_le_mul_of_nonneg_right zb (mul_nonneg f0.le y156)
    linarith only [h1, h2, h3, h4]
  have e2 : b - 1.56 * (q*(1-w)) = b * (1-f) := by rw [eF]; ring
  have e1 : (1-u) - 1.56 * (q*(1-w)) = -(b * f * (1 - y/1.56)) := by
    rw [gL, eF]; ring
  rw [e1, e2]
  have := mul_le_mul_of_nonneg_left main hb.le
  linarith only [this]

/-- EXCURSION-ENTRY (2) -/
lemma s10_fall {a b : ℝ} {φ : ℝ → ℝ} (hb : 0 < b) (hab : b < a) (hs : a + b < 1) (p : Pr a b φ)
    (ha : 0.90 ≤ a) (ha' : a ≤ 0.93) (t₁ : ℝ) (P1 : Pp a b (dens φ) t₁ = (1-a)/1.30)
    (hF : Qp a b (dens φ) t₁ * (1 - sl b (dens φ) t₁) < b / 1.56) :
    -(b * log (Qp a b (dens φ) t₁ * (1 - sl b (dens φ) t₁))) + 1.56 * (Qp a b (dens φ) t₁ * (1 - sl b (dens φ) t₁))
      ≤ s10_X (1-a) b - (1-a) - (1-a) * log (s10_Y (1-a) b / (1-a)) + b * (1 + log (1.56/b)) := by
  have n0 : 0.07 ≤ 1-a := by linarith
  have n1 : 1-a ≤ 0.10 := by linarith
  have bn : b < 1-a := by linarith
  have b1 : b ≤ 0.10 := by linarith
  have p00 : 0 < (1-a)/1.30 := div_pos (by linarith) (by norm_num)
  have top : ∀ t, Pp a b (dens φ) t ≤ s10_M (1-a) b := fun t => (s10_peak hb hab hs p ha ha' t).le
  have h := ps_transfer (S := s10_S (1-a) b) (Z := s10_Zp (1-a) b) (p0 := (1-a)/1.30) (M := s10_M (1-a) b)
    (L := 1.56) (t1 := t₁) hb hab hs p p00 (by norm_num) (s10_Scont n0 n1 hb b1).continuousOn
    (fun x hx => s10_Sd n0 n1 hb b1 (p00.trans hx.1))
    (fun x hx => by
      have x0 : (1-a)/1.30 ≤ x := hx.1
      rw [s10_p] at x0
      unfold s10_Zp
      split_ifs with h1 h2
      · exact le_max_left _ _
      · have := mul_le_mul_of_nonneg_left (not_le.1 h1).le (show 0 ≤ 1+0.55*b by positivity)
        linarith only [this, n1, hb]
      · have h3 : 0.22 ≤ x := by linarith only [not_le.1 h1]
        have := mul_le_mul_of_nonneg_left h3 (show 0 ≤ 1+0.99*b by positivity)
        linarith only [this, n1, hb])
    top P1
    (fun t hP Fs => by
      rcases le_or_gt (Pp a b (dens φ) t) 0.30 with h | h
      · exact (s10_low30 hb hab hs p ha ha' t hP h Fs).1
      · exact (s10_high30 hb hab hs p ha ha' t h (top t) Fs).1)
    (fun t => by
      intro w g P F J hP Fs level
      rcases le_or_gt (Pp a b (dens φ) t) 0.30 with h | h
      · exact (s10_low30 hb hab hs p ha ha' t hP h Fs).2 level
      · exact (s10_high30 hb hab hs p ha ha' t h (top t) Fs).2)
    hF
  have e : s10_S (1-a) b ((1-a)/1.30) = 0 := s10_S0 n0 n1 hb b1 (s10_v0 n0 n1 hb b1).1
  have SM := s10_SM n0 n1 hb bn
  rw [e] at h
  linarith only [h, SM]

end
end Smol1
