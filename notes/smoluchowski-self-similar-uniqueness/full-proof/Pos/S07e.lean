import Pos.S07d
import Pos.Pass7

/-! UPPER-EDGE-93-ENTRY, section 1: the sign of FE (3) and FE (4) at a downward arrival (PAPER.md 7272-7305). -/
namespace Smol1
open Real Set MeasureTheory Filter Topology

noncomputable section

/-- the last row: `√b (σ - λ)` increases in `b` -/
lemma s07_row4 {b : ℝ} (b0 : 0 < b) (b7 : b ≤ 0.07) :
    √(1.305 * b / (0.194782 + 2.5284 * b)) - 0.40074 * √b
      ≤ √(1.305 * 0.07 / (0.194782 + 2.5284 * 0.07)) - 0.40074 * √0.07 := by
  set f : ℝ → ℝ := fun r => √1.305 * (r / √(0.194782 + 2.5284 * r ^ 2)) - 0.40074 * r with hf
  have e : ∀ x : ℝ, 0 ≤ x → √(1.305 * x / (0.194782 + 2.5284 * x)) - 0.40074 * √x = f (√x) := by
    intro x x0
    simp only [hf, sq_sqrt x0]
    rw [sqrt_div (mul_nonneg (by norm_num) x0), sqrt_mul (by norm_num), mul_div_assoc]
  rw [e b b0.le, e 0.07 (by norm_num)]
  have pos : ∀ r : ℝ, 0 < 0.194782 + 2.5284 * r ^ 2 := fun r => by positivity
  have df : ∀ r : ℝ, HasDerivAt f
      (√1.305 * (0.194782 / ((0.194782 + 2.5284 * r ^ 2) * √(0.194782 + 2.5284 * r ^ 2))) - 0.40074) r := by
    intro r
    have P := pos r
    have s0 : 0 < √(0.194782 + 2.5284 * r ^ 2) := sqrt_pos.2 P
    have h1 : HasDerivAt (fun r : ℝ => 0.194782 + 2.5284 * r ^ 2) (2.5284 * (2 * r)) r := by
      simpa using ((hasDerivAt_pow 2 r).const_mul 2.5284).const_add 0.194782
    have h2 := h1.sqrt P.ne'
    have h3 := ((hasDerivAt_id r).div h2 s0.ne').const_mul √1.305
    refine (h3.sub ((hasDerivAt_id r).const_mul 0.40074)).congr_deriv ?_
    have sq := sq_sqrt P.le
    simp only [id]
    generalize hs : √(0.194782 + 2.5284 * r ^ 2) = s at s0 sq ⊢
    rw [sq, ← sq]
    have := s0.ne'
    have e1 : (1 * s - r * (2.5284 * (2 * r) / (2 * s))) = 0.194782 / s := by
      rw [eq_div_iff this]
      field_simp
      linear_combination sq
    rw [e1]
    field_simp
  have mono : MonotoneOn f (Icc 0 (√0.07)) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc _ _)
      (fun r _ => (df r).continuousAt.continuousWithinAt)
      (fun r _ => (df r).differentiableAt.differentiableWithinAt) fun r hr => ?_
    rw [interior_Icc] at hr
    rw [(df r).deriv, sub_nonneg]
    have r2 : r ^ 2 ≤ 0.07 := by
      have := pow_le_pow_left₀ hr.1.le hr.2.le 2
      rwa [sq_sqrt (by norm_num)] at this
    have D : 0.194782 + 2.5284 * r ^ 2 ≤ 0.37177 := by linarith
    have sD : √(0.194782 + 2.5284 * r ^ 2) ≤ 0.6098 := by
      rw [sqrt_le_left (by norm_num)]; exact D.trans (by norm_num)
    have s5 : 1.1423 ≤ √1.305 := by
      apply le_sqrt_of_sq_le; norm_num
    have P := pos r
    have s0 : 0 < √(0.194782 + 2.5284 * r ^ 2) := sqrt_pos.2 P
    have den : (0.194782 + 2.5284 * r ^ 2) * √(0.194782 + 2.5284 * r ^ 2) ≤ 0.37177 * 0.6098 :=
      mul_le_mul D sD s0.le (by norm_num)
    have q : 0.194782 / (0.37177 * 0.6098)
        ≤ 0.194782 / ((0.194782 + 2.5284 * r ^ 2) * √(0.194782 + 2.5284 * r ^ 2)) :=
      div_le_div_of_nonneg_left (by norm_num) (mul_pos P s0) den
    have := mul_le_mul s5 q (by norm_num) (sqrt_nonneg _)
    refine le_trans (by norm_num) this
  have sb : √b ≤ √0.07 := sqrt_le_sqrt b7
  exact mono ⟨sqrt_nonneg _, sb⟩ ⟨sqrt_nonneg _, le_rfl⟩ sb

/-- the rows two to four of FE (3) -/
lemma s07_sign_row {n b P F g J y0 σ lam e β k s d y q m : ℝ} (b0 : 0 < b) (P0 : 0 < P) (F0 : 0 < F) (F1 : 1.46 * F < b)
    (n0 : 0 ≤ n) (nP : n ≤ P) (β0 : 0 ≤ β) (yy : y ≤ y0) (y0L : y0 ≤ 1.46) (yq0 : 0 ≤ y * q) (y00 : 0 ≤ y)
    (q0 : 0 ≤ q) (qd : q ≤ F / d) (d0 : 0 < d) (hg : g = y * F) (hJ : J = P * m * (1 + y * q))
    (m0 : 0 ≤ m) (mk : m ≤ 1 + k * b) (k0 : 0 ≤ k) (ek : e = β - k) (e0 : 0 ≤ e) (sk : y0 * (1 + k * b) ≤ s)
    (σ0 : 0 ≤ σ) (l0 : 0 ≤ lam) (hs : s / d = σ ^ 2) (hl : 1.46 * e = lam ^ 2)
    (fin : b * (σ - lam) ^ 2 ≤ (1 - n / P) * (1.46 - y0)) :
    ((1 + β * b) * P - n) * (g - 1.46 * F) + (b - 1.46 * F) * (J - (1 + β * b) * P) ≤ 0 := by
  have bF : 0 ≤ b - 1.46 * F := by linarith
  have yqF : y * q ≤ y0 * (F / d) := mul_le_mul yy qd q0 (y00.trans yy)
  have kb : 0 ≤ 1 + k * b := by have := mul_nonneg k0 b0.le; linarith
  have J1 : J ≤ P * ((1 + k * b) * (1 + y * q)) := by
    rw [hJ, mul_assoc]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right mk (by linarith)) P0.le
  have Fd : 0 ≤ F / d := div_nonneg F0.le d0.le
  have c1 : (1 + k * b) * (y * q) ≤ s * (F / d) := by
    have := mul_le_mul_of_nonneg_left yqF kb
    have := mul_le_mul_of_nonneg_right sk Fd
    linarith
  have J2 : J - (1 + β * b) * P ≤ P * (s / d * F - e * b) := by
    have := mul_le_mul_of_nonneg_left c1 P0.le
    have es : s / d * F = s * (F / d) := by ring
    rw [es, ek]; linarith
  have am := s07_amgm (b := b) (L := 1.46) (F := F) (s2 := s / d) (e := e) b0.le (by norm_num) e0 F0 hs hl σ0 l0
  have T2 : (b - 1.46 * F) * (J - (1 + β * b) * P) ≤ P * (F * (b * (σ - lam) ^ 2)) := by
    have a1 := mul_le_mul_of_nonneg_left J2 bF
    have a2 := mul_le_mul_of_nonneg_left am P0.le
    linarith
  have T3 : P * (F * (b * (σ - lam) ^ 2)) ≤ F * ((P - n) * (1.46 - y0)) := by
    have := mul_le_mul_of_nonneg_left fin (mul_nonneg P0.le F0.le)
    have e1 : P * F * ((1 - n / P) * (1.46 - y0)) = F * ((P - n) * (1.46 - y0)) := by
      have := P0.ne'
      field_simp
    rw [e1] at this
    linarith
  have T1 : F * ((P - n) * (1.46 - y0)) ≤ ((1 + β * b) * P - n) * (1.46 * F - g) := by
    rw [hg]
    have a1 : P - n ≤ (1 + β * b) * P - n := by
      have := mul_nonneg (mul_nonneg β0 b0.le) P0.le
      linarith
    have a2 : 1.46 - y0 ≤ 1.46 - y := by linarith
    have := mul_le_mul a1 a2 (by linarith) (le_trans (by linarith) a1)
    have := mul_le_mul_of_nonneg_left this F0.le
    linarith
  linarith

lemma s07_sq {σ lam c : ℝ} (h : lam ≤ σ) (u : σ ≤ c) (l0 : 0 ≤ lam) : (σ - lam) ^ 2 ≤ (c - lam) ^ 2 :=
  pow_le_pow_left₀ (by linarith) (by linarith) 2

lemma s07_slack {n P c P1 v : ℝ} (n0 : 0 ≤ n) (n1 : n ≤ 0.07) (P10 : 0 < P1) (h : P1 ≤ P) (v0 : 0 ≤ v)
    (hc : c ≤ (1 - 0.07 / P1) * v) : c ≤ (1 - n / P) * v := by
  have : n / P ≤ 0.07 / P1 := div_le_div₀ (by norm_num) n1 P10 h
  exact hc.trans (mul_le_mul_of_nonneg_right (by linarith) v0)

def s07_S (n b x : ℝ) : ℝ :=
  if x ≤ n / (1 + 1.43 * b) then 0
  else if x ≤ 0.14 then (1 + 1.43 * b) * x - n - n * log (x / (n / (1 + 1.43 * b)))
  else if x ≤ 0.30 then (1 + 1.43 * b) * 0.14 - n - n * log (0.14 / (n / (1 + 1.43 * b)))
      + (1 + 0.55 * b) * (x - 0.14) - n * log (x / 0.14)
  else (1 + 0.72 * b) * x + 0.0722 * b - n - n * log (x / (n / (1 + 1.43 * b)))

lemma s07_Sd {n b : ℝ} (n0 : 0.06 ≤ n) (n1 : n ≤ 0.07) (b0 : 0 < b) (b7 : b ≤ 0.07) {a0 M : ℝ} (a00 : 0 < a0) :
    ContinuousOn (s07_S n b) (Icc a0 M) ∧
    ∀ x ∈ Ioc a0 M, HasDerivWithinAt (s07_S n b) ((s07_Zp n b x - n) / x) (Iic x) x := by
  have c0 : (0:ℝ) < 1 + 1.43 * b := by linarith
  set x1 := n / (1 + 1.43 * b) with hx1
  have x10 : 0 < x1 := div_pos (by linarith) c0
  have x1e : (1 + 1.43 * b) * x1 = n := by rw [hx1]; field_simp
  have x1u : x1 ≤ 0.14 := by rw [hx1, div_le_iff₀ c0]; linarith
  have x1p : 0.05 ≤ x1 := by rw [hx1, le_div_iff₀ c0]; linarith
  set f2 : ℝ → ℝ := fun x => (1 + 1.43 * b) * x - n - n * log (x / x1) with hf2
  set f3 : ℝ → ℝ := fun x => (1 + 1.43 * b) * 0.14 - n - n * log (0.14 / x1)
      + (1 + 0.55 * b) * (x - 0.14) - n * log (x / 0.14) with hf3
  set f4 : ℝ → ℝ := fun x => (1 + 0.72 * b) * x + 0.0722 * b - n - n * log (x / x1) with hf4
  have dl : ∀ x c : ℝ, 0 < x → 0 < c → HasDerivAt (fun y => log (y / c)) (1 / x) x := by
    intro x c x0 c0'
    have := ((hasDerivAt_id x).div_const c).log (div_pos x0 c0').ne'
    refine this.congr_deriv ?_
    have := x0.ne'; have := c0'.ne'
    simp only [id]; field_simp
  have d2 : ∀ x, 0 < x → HasDerivAt f2 (1 + 1.43 * b - n * (1 / x)) x := by
    intro x x0
    have := (((hasDerivAt_id x).const_mul (1 + 1.43 * b)).sub_const n).sub ((dl x x1 x0 x10).const_mul n)
    refine this.congr_deriv ?_
    ring
  have d3 : ∀ x, 0 < x → HasDerivAt f3 (1 + 0.55 * b - n * (1 / x)) x := by
    intro x x0
    have := ((((hasDerivAt_id x).sub_const 0.14).const_mul (1 + 0.55 * b)).const_add
      ((1 + 1.43 * b) * 0.14 - n - n * log (0.14 / x1))).sub ((dl x 0.14 x0 (by norm_num)).const_mul n)
    refine this.congr_deriv ?_
    ring
  have d4 : ∀ x, 0 < x → HasDerivAt f4 (1 + 0.72 * b - n * (1 / x)) x := by
    intro x x0
    have := ((((hasDerivAt_id x).const_mul (1 + 0.72 * b)).add_const (0.0722 * b)).sub_const n).sub
      ((dl x x1 x0 x10).const_mul n)
    refine this.congr_deriv ?_
    ring
  have e12 : f2 x1 = 0 := by
    simp only [hf2]; rw [div_self x10.ne', log_one, x1e]; ring
  have e23 : f2 0.14 = f3 0.14 := by
    simp only [hf2, hf3]; rw [div_self (by norm_num : (0.14:ℝ) ≠ 0), log_one]; ring
  have e34 : f3 0.30 = f4 0.30 := by
    have l : log (0.30 / x1) = log (0.14 / x1) + log (0.30 / 0.14) := by
      rw [← log_mul (div_pos (by norm_num) x10).ne' (by norm_num)]
      congr 1
      have := x10.ne'
      field_simp
    simp only [hf3, hf4, l]; ring
  have eS : s07_S n b = fun x => if x ≤ x1 then 0 else if x ≤ 0.14 then f2 x else if x ≤ 0.30 then f3 x else f4 x := by
    funext x; simp only [s07_S, ← hx1, hf2, hf3, hf4]
  have c2 : ContinuousOn f2 (Ioi 0) := fun x hx => (d2 x hx).continuousAt.continuousWithinAt
  have c3 : ContinuousOn f3 (Ioi 0) := fun x hx => (d3 x hx).continuousAt.continuousWithinAt
  have c4 : ContinuousOn f4 (Ioi 0) := fun x hx => (d4 x hx).continuousAt.continuousWithinAt
  constructor
  · have eq : EqOn (s07_S n b) (fun x => f2 (max x1 (min x 0.14)) + (f3 (max 0.14 (min x 0.30)) - f3 0.14)
        + (f4 (max 0.30 x) - f4 0.30)) (Icc a0 M) := by
      intro x _
      rw [eS]
      simp only
      by_cases h1 : x ≤ x1
      · rw [if_pos h1, min_eq_left (h1.trans x1u), max_eq_left h1,
          min_eq_left (show x ≤ 0.30 by linarith), max_eq_left (h1.trans x1u),
          max_eq_left (show x ≤ 0.30 by linarith), e12]; ring
      rw [if_neg h1]
      push Not at h1
      by_cases h2 : x ≤ 0.14
      · rw [if_pos h2, min_eq_left h2, max_eq_right h1.le, min_eq_left (show x ≤ 0.30 by linarith),
          max_eq_left h2, max_eq_left (show x ≤ 0.30 by linarith)]; ring
      rw [if_neg h2]
      push Not at h2
      by_cases h3 : x ≤ 0.30
      · rw [if_pos h3, min_eq_right h2.le, max_eq_right x1u, min_eq_left h3, max_eq_right h2.le,
          max_eq_left h3, e23]; ring
      rw [if_neg h3]
      push Not at h3
      rw [min_eq_right h2.le, max_eq_right x1u, min_eq_right h3.le,
        max_eq_right (show (0.14:ℝ) ≤ 0.30 by norm_num), max_eq_right h3.le, e23, e34]; ring
    refine ContinuousOn.congr ?_ eq
    refine Continuous.continuousOn ?_
    have k : ∀ (f : ℝ → ℝ) (g : ℝ → ℝ), ContinuousOn f (Ioi 0) → Continuous g → (∀ x, 0 < g x) →
        Continuous fun x => f (g x) := fun f g cf cg g0 => cf.comp_continuous cg g0
    have a1 := k f2 (fun x => max x1 (min x 0.14)) c2 (by fun_prop) fun x => lt_of_lt_of_le x10 (le_max_left _ _)
    have a2 := k f3 (fun x => max 0.14 (min x 0.30)) c3 (by fun_prop) fun x =>
      lt_of_lt_of_le (by norm_num) (le_max_left _ _)
    have a3 := k f4 (fun x => max 0.30 x) c4 (by fun_prop) fun x => lt_of_lt_of_le (by norm_num) (le_max_left _ _)
    exact (a1.add (a2.sub continuous_const)).add (a3.sub continuous_const)
  · intro x hx
    have x0 : 0 < x := a00.trans hx.1
    have x0' := x0.ne'
    rw [eS]
    by_cases h1 : x ≤ x1
    · have Z : s07_Zp n b x = n := by
        rw [s07_Zp, if_pos (h1.trans x1u), max_eq_left]
        rw [← x1e]; exact mul_le_mul_of_nonneg_left h1 c0.le
      rw [Z, sub_self, zero_div]
      have key : ∀ y ∈ Iic x, (if y ≤ x1 then (0:ℝ) else if y ≤ 0.14 then f2 y else if y ≤ 0.30 then f3 y else f4 y) = 0 :=
        fun y hy => if_pos (le_trans (mem_Iic.1 hy) h1)
      exact (hasDerivWithinAt_const x (Iic x) (0:ℝ)).congr key (key x (mem_Iic.2 le_rfl))
    push Not at h1
    have near : ∀ c : ℝ, c < x → ∀ᶠ y in 𝓝[Iic x] x, c < y := fun c hc =>
      mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds hc)
    by_cases h2 : x ≤ 0.14
    · have Z : s07_Zp n b x = (1 + 1.43 * b) * x := by
        rw [s07_Zp, if_pos h2, max_eq_right]
        rw [← x1e]; exact mul_le_mul_of_nonneg_left h1.le c0.le
      have de : (s07_Zp n b x - n) / x = 1 + 1.43 * b - n * (1 / x) := by rw [Z]; field_simp
      rw [de]
      refine (d2 x x0).hasDerivWithinAt.congr_of_eventuallyEq ?_ ?_
      · filter_upwards [near x1 h1, self_mem_nhdsWithin] with y y1 yx
        have := le_trans (mem_Iic.1 yx) h2
        simp only [if_neg (not_le.2 y1), if_pos this]
      · simp only [if_neg (not_le.2 h1), if_pos h2]
    push Not at h2
    by_cases h3 : x ≤ 0.30
    · have Z : s07_Zp n b x = (1 + 0.55 * b) * x := by rw [s07_Zp, if_neg (not_le.2 h2), if_pos h3]
      have de : (s07_Zp n b x - n) / x = 1 + 0.55 * b - n * (1 / x) := by rw [Z]; field_simp
      rw [de]
      refine (d3 x x0).hasDerivWithinAt.congr_of_eventuallyEq ?_ ?_
      · filter_upwards [near 0.14 h2, self_mem_nhdsWithin] with y y1 yx
        have := le_trans (mem_Iic.1 yx) h3
        simp only [if_neg (not_le.2 (lt_of_le_of_lt x1u y1)), if_neg (not_le.2 y1), if_pos this]
      · simp only [if_neg (not_le.2 h1), if_neg (not_le.2 h2), if_pos h3]
    push Not at h3
    have Z : s07_Zp n b x = (1 + 0.72 * b) * x := by rw [s07_Zp, if_neg (not_le.2 h2), if_neg (not_le.2 h3)]
    have de : (s07_Zp n b x - n) / x = 1 + 0.72 * b - n * (1 / x) := by rw [Z]; field_simp
    rw [de]
    refine (d4 x x0).hasDerivWithinAt.congr_of_eventuallyEq ?_ ?_
    · filter_upwards [near 0.30 h3, self_mem_nhdsWithin] with y y1 _
      have y2 : 0.14 < y := lt_trans (by norm_num) y1
      simp only [if_neg (not_le.2 (lt_of_le_of_lt x1u y2)), if_neg (not_le.2 y2), if_neg (not_le.2 y1)]
    · simp only [if_neg (not_le.2 h1), if_neg (not_le.2 h2), if_neg (not_le.2 h3)]

set_option maxHeartbeats 400000 in
/-- FE (4) at a downward arrival at `p = n/1.23` -/
theorem s07_upper {a b : ℝ} {φ : ℝ → ℝ} (hb : 0 < b) (hab : b < a) (hs : a + b < 1) (h : 0.93 ≤ a) (h' : a ≤ 0.94)
    (p : Pr a b φ) (t1 : ℝ) (hP : Pp a b (dens φ) t1 = (1 - a) / 1.23)
    (hF : Qp a b (dens φ) t1 * (1 - sl b (dens φ) t1) < b / 1.46) :
    -(b * log (Qp a b (dens φ) t1 * (1 - sl b (dens φ) t1))) + 1.46 * (Qp a b (dens φ) t1 * (1 - sl b (dens φ) t1))
      ≤ s07_Hn a b + b * (1 + log (1.46 / b)) := by
  have n0 : 0.06 ≤ 1 - a := by linarith
  have n1 : 1 - a ≤ 0.07 := by linarith
  have b7 : b < 0.07 := by linarith
  have c0 : (0:ℝ) < 1 + 1.43 * b := by linarith
  set M := s07_M a b with hM
  have M0 : 0.487 ≤ M := by rw [hM, s07_M]; linarith
  have M1 : M ≤ 0.6242 - 1.96 * b := by rw [hM, s07_M]; linarith
  have p00 : 0 < (1 - a) / 1.23 := div_pos (by linarith) (by norm_num)
  have pu : (1 - a) / 1.23 ≤ 0.057 := by rw [div_le_iff₀ (by norm_num)]; linarith
  have px : (1 - a) / 1.23 ≤ (1 - a) / (1 + 1.43 * b) :=
    div_le_div_of_nonneg_left (by linarith) c0 (by linarith)
  have Sd := s07_Sd (n := 1 - a) (b := b) n0 n1 hb b7.le (a0 := (1 - a) / 1.23) (M := M) p00
  have Fpos : ∀ t, 0 < Qp a b (dens φ) t * (1 - sl b (dens φ) t) := fun t => by
    have A := adm hb hab hs p t
    exact mul_pos A.Q0 (sub_pos.2 (lt_of_le_of_lt A.wu A.u1))
  -- the facts on a level `p <= P`
  have data : ∀ t, (1 - a) / 1.23 ≤ Pp a b (dens φ) t → Qp a b (dens φ) t * (1 - sl b (dens φ) t) < b / 1.46 →
      let y := (1 - sl a (dens φ) t) / (1 - sl b (dens φ) t) / Qp a b (dens φ) t
      1 - sl a (dens φ) t = y * (Qp a b (dens φ) t * (1 - sl b (dens φ) t)) ∧
      (1 - sl a (dens φ) t) / (1 - sl b (dens φ) t) = y * Qp a b (dens φ) t ∧ 0 ≤ y ∧ y ≤ 1.36 := by
    intro t h1 h2 y
    have A := adm hb hab hs p t
    have Q0 := A.Q0
    have l0 : 0 < 1 - sl b (dens φ) t := sub_pos.2 (lt_of_le_of_lt A.wu A.u1)
    have g0 : 0 < 1 - sl a (dens φ) t := sub_pos.2 A.u1
    have e1 : (1 - sl a (dens φ) t) / (1 - sl b (dens φ) t) = y * Qp a b (dens φ) t := by
      show _ = _ / _ / _ * _
      rw [div_mul_cancel₀ _ Q0.ne']
    have e2 : 1 - sl a (dens φ) t = y * (Qp a b (dens φ) t * (1 - sl b (dens φ) t)) := by
      rw [← mul_assoc, ← e1, div_mul_cancel₀ _ l0.ne']
    refine ⟨e2, e1, (div_pos (div_pos g0 l0) Q0).le, ?_⟩
    have R := s07_rows hb hab hs h h' p t h1 h2
    rcases le_total (Pp a b (dens φ) t) 0.14 with c | c
    · exact (R.1 c).2.1
    rcases le_total (Pp a b (dens φ) t) 0.30 with c' | c'
    · exact (R.2.1 c c').2.1.trans (by norm_num)
    rcases le_total (Pp a b (dens φ) t) 0.40 with c'' | c''
    · exact (R.2.2.1 c' c'').2.1.trans (by norm_num)
    · exact (R.2.2.2 c'').2.1.trans (by norm_num)
  have T := ps_transfer hb hab hs p (S := s07_S (1 - a) b) (Z := s07_Zp (1 - a) b) (p0 := (1 - a) / 1.23) (M := M)
    (L := 1.46) (t1 := t1) p00 (by norm_num) Sd.1 Sd.2 ?nZ
    (fun t => (s07_peak hb hab hs h h' p t).le) hP ?small ?sign hF
  case nZ =>
    intro x _
    unfold s07_Zp
    split_ifs with c1 c2
    · exact le_max_left _ _
    · push Not at c1
      have := mul_nonneg (show 0 ≤ 0.55 * b by linarith) (show 0 ≤ x by linarith)
      linarith
    · push Not at c1
      have := mul_nonneg (show 0 ≤ 0.72 * b by linarith) (show 0 ≤ x by linarith)
      linarith
  case small =>
    intro t h1 h2
    have D := data t h1 h2
    simp only at D
    obtain ⟨e, _, y0, y1⟩ := D
    have F0 := Fpos t
    rw [lt_div_iff₀ (by norm_num)] at h2
    have := mul_le_mul_of_nonneg_right y1 F0.le
    rw [e]; linarith
  case sign =>
    intro t w g P F J h1 h2 _
    have D := data t h1 h2
    simp only at D
    obtain ⟨eg, ey, y00, _⟩ := D
    have A := adm hb hab hs p t
    have P0 : 0 < P := A.P0
    have q0 := A.Q0
    have F0 : 0 < F := Fpos t
    have F1 : 1.46 * F < b := by rw [lt_div_iff₀ (by norm_num)] at h2; linarith
    have R := s07_rows hb hab hs h h' p t h1 h2
    simp only at R
    have W := s07_w129 hb hab hs h h' p t
    have Pk : P < M := s07_peak hb hab hs h h' p t
    have PM : P ≤ 0.6242 - 1.96 * b := Pk.le.trans M1
    have l0 : 0 < 1 - w := sub_pos.2 (lt_of_le_of_lt A.wu A.u1)
    have m0 : 0 ≤ Mt (dens φ) b t := (ps_Mj_pos hb hab hs p t (by linarith) (by linarith)).le
    set q := Qp a b (dens φ) t with hq
    set y := (1 - sl a (dens φ) t) / (1 - sl b (dens φ) t) / q with hy
    set m := Mt (dens φ) b t with hm
    have hJ : J = P * m * (1 + y * q) := by
      show P * m * (1 + g / (1 - w)) = _
      rw [ey]
    have hg : g = y * F := eg
    have yq0 : 0 ≤ y * q := mul_nonneg y00 q0.le
    have qd : ∀ d : ℝ, 0 < d → d ≤ 1 - w → q ≤ F / d := by
      intro d d0 hd
      rw [le_div_iff₀ d0]
      exact mul_le_mul_of_nonneg_left hd q0.le
    unfold s07_Zp
    split_ifs with c1 c2
    · -- row one
      obtain ⟨_, y1, mk, q1⟩ := R.1 c1
      have Z : (1 + 1.43 * b) * P ≤ max (1 - a) ((1 + 1.43 * b) * P) := le_max_right _ _
      have gF : g - 1.46 * F ≤ 0 := by
        have := mul_le_mul_of_nonneg_right y1 F0.le
        rw [hg]; linarith
      have Jle : J ≤ (1 + 1.43 * b) * P := by
        rw [hJ, mul_comm (1 + 1.43 * b), mul_assoc]
        refine mul_le_mul_of_nonneg_left ?_ P0.le
        have yq : y * q ≤ 1.137 * b := by
          have := mul_le_mul y1 q1 q0.le (by norm_num)
          refine this.trans ?_
          rw [← mul_div_assoc, div_le_iff₀ (by norm_num)]; linarith
        have := mul_le_mul mk (show 1 + y * q ≤ 1 + 1.137 * b by linarith) (by linarith)
          (show (0:ℝ) ≤ 1 + 0.21 * b by linarith)
        refine this.trans ?_
        have := mul_le_mul_of_nonneg_left b7.le hb.le
        linarith
      have a1 := mul_nonpos_of_nonneg_of_nonpos
        (show 0 ≤ max (1 - a) ((1 + 1.43 * b) * P) - (1 - a) from sub_nonneg.2 (le_max_left _ _)) gF
      have a2 := mul_nonpos_of_nonneg_of_nonpos (show 0 ≤ b - 1.46 * F by linarith)
        (show J - max (1 - a) ((1 + 1.43 * b) * P) ≤ 0 by linarith)
      show (max (1 - a) ((1 + 1.43 * b) * P) - (1 - a)) * (g - 1.46 * F)
        + (b - 1.46 * F) * (J - max (1 - a) ((1 + 1.43 * b) * P)) ≤ 0
      linarith
    · -- row two
      push Not at c1
      have c2' : P ≤ 0.30 := c2
      obtain ⟨_, y1, mk⟩ := R.2.1 c1.le c2'
      have d : (0.613:ℝ) ≤ 1 - w := by
        have : w ≤ 1.29 * P := W
        linarith
      have σ2 : √(1.315 / 0.613) ≤ 1.4649 := by rw [sqrt_le_left (by norm_num)]; norm_num
      have σ1 : 1.46 ≤ √(1.315 / 0.613) := by apply le_sqrt_of_sq_le; norm_num
      have l2 : √(1.46 * 0.17) ≤ 0.4982 := by rw [sqrt_le_left (by norm_num)]; norm_num
      have l1 : 0.4981 ≤ √(1.46 * 0.17) := by apply le_sqrt_of_sq_le; norm_num
      refine s07_sign_row (y0 := 1.28) (σ := √(1.315 / 0.613)) (lam := √(1.46 * 0.17)) (e := 0.17) (k := 0.38)
        (s := 1.315) (d := 0.613) hb P0 F0 F1 (by linarith) (by linarith) (by norm_num) y1 (by norm_num) yq0 y00
        q0.le (qd _ (by norm_num) d) (by norm_num) hg hJ m0 mk (by norm_num) (by norm_num) (by norm_num) (by linarith)
        (sqrt_nonneg _) (sqrt_nonneg _) (sq_sqrt (by norm_num)).symm (sq_sqrt (by norm_num)).symm ?_
      have sq := s07_sq (show √(1.46 * 0.17) ≤ √(1.315 / 0.613) by linarith) (le_refl _) (sqrt_nonneg _)
      have sq2 : (√(1.315 / 0.613) - √(1.46 * 0.17)) ^ 2 ≤ (1.4649 - 0.4981) ^ 2 :=
        pow_le_pow_left₀ (by linarith) (by linarith) 2
      refine s07_slack (P1 := 0.14) (by linarith) n1 (by norm_num) c1.le (by norm_num) ?_
      have := mul_le_mul b7.le sq2 (sq_nonneg _) (by norm_num)
      refine this.trans (by norm_num)
    · push Not at c1 c2
      rcases le_total P 0.40 with c3 | c3
      · obtain ⟨_, y1, mk⟩ := R.2.2.1 c2.le c3
        have d : (0.484:ℝ) ≤ 1 - w := by
          have : w ≤ 1.29 * P := W
          linarith
        have σ2 : √(1.28 / 0.484) ≤ 1.6263 := by rw [sqrt_le_left (by norm_num)]; norm_num
        have σ1 : 1.62 ≤ √(1.28 / 0.484) := by apply le_sqrt_of_sq_le; norm_num
        have l2 : √(1.46 * 0.23) ≤ 0.5796 := by rw [sqrt_le_left (by norm_num)]; norm_num
        have l1 : 0.5794 ≤ √(1.46 * 0.23) := by apply le_sqrt_of_sq_le; norm_num
        refine s07_sign_row (y0 := 1.23) (σ := √(1.28 / 0.484)) (lam := √(1.46 * 0.23)) (e := 0.23) (k := 0.49)
          (s := 1.28) (d := 0.484) hb P0 F0 F1 (by linarith) (by linarith) (by norm_num) y1 (by norm_num) yq0 y00
          q0.le (qd _ (by norm_num) d) (by norm_num) hg hJ m0 mk (by norm_num) (by norm_num) (by norm_num) (by linarith)
          (sqrt_nonneg _) (sqrt_nonneg _) (sq_sqrt (by norm_num)).symm (sq_sqrt (by norm_num)).symm ?_
        have sq2 : (√(1.28 / 0.484) - √(1.46 * 0.23)) ^ 2 ≤ (1.6263 - 0.5794) ^ 2 :=
          pow_le_pow_left₀ (by linarith) (by linarith) 2
        refine s07_slack (P1 := 0.30) (by linarith) n1 (by norm_num) c2.le (by norm_num) ?_
        have := mul_le_mul b7.le sq2 (sq_nonneg _) (by norm_num)
        refine this.trans (by norm_num)
      · obtain ⟨_, y1, mk⟩ := R.2.2.2 c3
        set d := 0.194782 + 2.5284 * b with hd
        have d0 : 0 < d := by rw [hd]; linarith
        have dw : d ≤ 1 - w := by
          have : w ≤ 1.29 * P := W
          rw [hd]; linarith
        have dle : d ≤ 0.37177 := by rw [hd]; linarith
        have σ1 : 1.87 ≤ √(1.305 / d) := by
          apply le_sqrt_of_sq_le; rw [le_div_iff₀ d0]; linarith
        have l2 : √(1.46 * 0.11) ≤ 0.4008 := by rw [sqrt_le_left (by norm_num)]; norm_num
        have l1 : 0.40074 ≤ √(1.46 * 0.11) := by apply le_sqrt_of_sq_le; norm_num
        refine s07_sign_row (y0 := 1.25) (σ := √(1.305 / d)) (lam := √(1.46 * 0.11)) (e := 0.11) (k := 0.61)
          (s := 1.305) (d := d) hb P0 F0 F1 (by linarith) (by linarith) (by norm_num) y1 (by norm_num) yq0 y00
          q0.le (qd _ d0 dw) d0 hg hJ m0 mk (by norm_num) (by norm_num) (by norm_num) (by linarith)
          (sqrt_nonneg _) (sqrt_nonneg _) (sq_sqrt (div_nonneg (by norm_num) d0.le)).symm (sq_sqrt (by norm_num)).symm ?_
        refine s07_slack (P1 := 0.40) (by linarith) n1 (by norm_num) c3 (by norm_num) ?_
        have r := s07_row4 hb b7.le
        have e1 : √b * √(1.305 / d) = √(1.305 * b / (0.194782 + 2.5284 * b)) := by
          rw [← sqrt_mul hb.le, ← hd]; congr 1; ring
        have top : √(1.305 * 0.07 / (0.194782 + 2.5284 * 0.07)) ≤ 0.49576 := by
          rw [sqrt_le_left (by norm_num)]; norm_num
        have s7 : 0.26457 ≤ √0.07 := by apply le_sqrt_of_sq_le; norm_num
        have v : √b * (√(1.305 / d) - √(1.46 * 0.11)) ≤ 0.3898 := by
          have := mul_le_mul_of_nonneg_left l1 (sqrt_nonneg b)
          rw [mul_sub, e1]; linarith
        have v0 : 0 ≤ √b * (√(1.305 / d) - √(1.46 * 0.11)) := mul_nonneg (sqrt_nonneg _) (by linarith)
        have := pow_le_pow_left₀ v0 v 2
        rw [mul_pow, sq_sqrt hb.le] at this
        exact this.trans (by norm_num)
  -- read `S` at the two ends
  have S0 : s07_S (1 - a) b ((1 - a) / 1.23) = 0 := if_pos px
  have x1u : (1 - a) / (1 + 1.43 * b) ≤ 0.14 := by rw [div_le_iff₀ c0]; linarith
  have SM : s07_S (1 - a) b M = s07_Hn a b := by
    have c1 : ¬ M ≤ (1 - a) / (1 + 1.43 * b) := by push Not; linarith
    have c2 : ¬ M ≤ 0.14 := by push Not; linarith
    have c3 : ¬ M ≤ 0.30 := by push Not; linarith
    have e : M / ((1 - a) / (1 + 1.43 * b)) = (1 + 1.43 * b) * M / (1 - a) := by
      have : (1 - a) ≠ 0 := by intro h; linarith
      have := c0.ne'
      field_simp
    rw [s07_S, if_neg c1, if_neg c2, if_neg c3, e]
    rfl
  rw [S0, SM] at T
  linarith

end
end Smol1
