import Pos.S10d4
/-! S10, EXCURSION-RISE §4: monotonicity in q for (6), curvature and interpolation for (7) (PAPER.md 7196-7249). -/
open Real Set
namespace Smol1
noncomputable section

def s10t_F12 (q : ℝ) : ℝ := 0.974 - 3.008*q + 1.59*q^2
def s10t_F3 (q : ℝ) : ℝ := 0.9868 - 3.076*q + 2.068*q^2
def s10t_F4 (q : ℝ) : ℝ := 0.9746 - 2.956*q + 1.840*q^2
def s10t_K (i1 i0 q : ℝ) : ℝ := (1 - 2*(i1*q - i0)) / (1 - (i1*q - i0))

/-! ### (6): increase in `q` -/

lemma s10t_Phi_diff {n q q2 : ℝ} (n0 : 0.07 ≤ n) (n1 : n ≤ 0.10) (qq : q ≤ q2) (q2b : q2 ≤ 0.33) :
    -((q2 - q)/(0.07*(1.056 - q2))) ≤ s10t_Phi n q2 - s10t_Phi n q := by
  have C := s10t_C n0 n1
  have n00 : 0 < n := by linarith
  set c := (2.2:ℝ)^n with hc
  have c0 : 0 < c := by linarith [C.1]
  have a2 : 0 < c - q2 := by linarith [C.1]
  have a1 : 0 < c - q := by linarith
  have e : ∀ x, 0 < c - x → log (1 - x/c) = log (c - x) - log c := by
    intro x hx
    rw [show 1 - x/c = (c - x)/c by field_simp, log_div hx.ne' c0.ne']
  have l : -((q2 - q)/(c - q2)) ≤ log (c - q2) - log (c - q) := by
    have h := one_sub_inv_le_log_of_pos (div_pos a2 a1)
    rw [log_div a2.ne' a1.ne', inv_div] at h
    have e2 : 1 - (c - q)/(c - q2) = -((q2 - q)/(c - q2)) := by
      have := a2.ne'; field_simp; ring
    linarith
  have e3 : s10t_Phi n q2 - s10t_Phi n q = (log (c - q2) - log (c - q))/n := by
    unfold s10t_Phi; rw [← hc, e q2 a2, e q a1]; ring
  rw [e3, le_div_iff₀ n00]
  refine le_trans ?_ l
  rw [neg_mul, neg_le_neg_iff, div_mul_eq_mul_div, div_le_div_iff₀ a2 (mul_pos (by norm_num) (by linarith [C.1]))]
  have h1 : 0.07*(1.056 - q2) ≤ n * (c - q2) :=
    mul_le_mul n0 (by linarith [C.1]) (by linarith) n00.le
  have := mul_le_mul_of_nonneg_left h1 (show 0 ≤ q2 - q by linarith)
  linarith

lemma s10t_gex_diff {q q2 : ℝ} (qq : q ≤ q2) (q2a : 0.18 ≤ q2) (q2b : q2 ≤ 0.33) :
    s10t_gex (max 0.18 q2) - s10t_gex (max 0.18 q) ≤ 0.42 * (q2 - q) := by
  rw [max_eq_right q2a]
  set y := max 0.18 q with hy
  have y1 : 0.18 ≤ y := le_max_left _ _
  have y2 : y ≤ q2 := max_le q2a qq
  have y3 : q ≤ y := le_max_right _ _
  have e : s10t_gex q2 - s10t_gex y = (q2 - y) * (0.23 + 0.60*((q2 - 0.18) + (y - 0.18))) := by
    unfold s10t_gex; ring
  rw [e]
  have h := mul_le_mul_of_nonneg_left (show 0.23 + 0.60*((q2 - 0.18) + (y - 0.18)) ≤ 0.42 by linarith)
    (show 0 ≤ q2 - y by linarith)
  linarith

/-- `3 log q - 2 log F - c q` increases -/
lemma s10t_g_mono {f0 f1 f2 c lo hi q q2 : ℝ} (lo0 : 0 < lo) (h1 : lo ≤ q) (h2 : q ≤ q2) (h3 : q2 ≤ hi)
    (F0 : ∀ x ∈ Icc lo hi, 0 < f0 - f1*x + f2*x^2)
    (d : ∀ x ∈ Icc lo hi, 0 ≤ 3*(f0 - f1*x + f2*x^2) - 2*(2*f2*x - f1)*x - c*x*(f0 - f1*x + f2*x^2)) :
    3*log q - 2*log (f0 - f1*q + f2*q^2) - c*q ≤ 3*log q2 - 2*log (f0 - f1*q2 + f2*q2^2) - c*q2 := by
  set g : ℝ → ℝ := fun x => 3*log x - 2*log (f0 - f1*x + f2*x^2) - c*x with hg
  have dg : ∀ x ∈ Icc lo hi, HasDerivAt g (3/x - 2*((2*f2*x - f1)/(f0 - f1*x + f2*x^2)) - c) x := by
    intro x hx
    have x0 : 0 < x := lt_of_lt_of_le lo0 hx.1
    have A := (hasDerivAt_log x0.ne').const_mul 3
    have B := (((hasDerivAt_id x).const_mul f1).const_sub f0).add ((hasDerivAt_pow 2 x).const_mul f2)
    have B' := (B.log (F0 x hx).ne').const_mul 2
    have h := (A.sub B').sub ((hasDerivAt_id x).const_mul c)
    refine h.congr_deriv ?_
    simp only [id_eq, Pi.add_apply]
    push_cast; ring
  have m : MonotoneOn g (Icc lo hi) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc _ _) (fun x hx => (dg x hx).continuousAt.continuousWithinAt)
      (fun x hx => (dg x (interior_subset hx)).differentiableAt.differentiableWithinAt) (fun x hx => ?_)
    have hx' := interior_subset hx
    have x0 : 0 < x := lt_of_lt_of_le lo0 hx'.1
    have F := F0 x hx'
    rw [(dg x hx').deriv]
    have e : 3/x - 2*((2*f2*x - f1)/(f0 - f1*x + f2*x^2)) - c
        = (3*(f0 - f1*x + f2*x^2) - 2*(2*f2*x - f1)*x - c*x*(f0 - f1*x + f2*x^2)) / (x*(f0 - f1*x + f2*x^2)) := by
      rw [eq_div_iff (mul_ne_zero x0.ne' F.ne')]
      have := x0.ne'
      generalize hv : f0 - f1*x + f2*x^2 = Fv at F ⊢
      have := F.ne'
      field_simp
    rw [e]
    exact div_nonneg (d x hx') (mul_pos x0 F).le
  exact m ⟨h1, h2.trans h3⟩ ⟨h1.trans h2, h3⟩ h2

/-- the (6) test at `q` from the value at the right end `q2` -/
lemma s10t_w {f0 f1 f2 c lo hi α n q q2 N N2 : ℝ} (lo0 : 0 < lo) (h1 : lo ≤ q) (h2 : q ≤ q2) (h3 : q2 ≤ hi)
    (F0 : ∀ x ∈ Icc lo hi, 0 < f0 - f1*x + f2*x^2)
    (d : ∀ x ∈ Icc lo hi, 0 ≤ 3*(f0 - f1*x + f2*x^2) - 2*(2*f2*x - f1)*x - c*x*(f0 - f1*x + f2*x^2))
    (n0 : 0.07 ≤ n) (n1 : n ≤ 0.10) (q2a : 0.18 ≤ q2) (q2b : q2 ≤ 0.33) (α0 : 0 < α)
    (cc : 1/(0.07*(1.056 - q2)) + 0.42 ≤ c) (N0 : 0 ≤ N) (NN : N ≤ N2)
    (R : n^3 * (q2^3 * N2^2 * max 0.24 q2 / (0.48*α*(f0 - f1*q2 + f2*q2^2)^2*0.429*0.430))
      * exp (s10t_Phi n q2 - s10t_gex q2) < 1) :
    (n*q)^3 * N^2 < 0.48*α*(f0 - f1*q + f2*q^2)^2 * s10_U n q := by
  have n00 : 0 < n := by linarith
  have q0 : 0 < q := lt_of_lt_of_le lo0 h1
  have q20 : 0 < q2 := lt_of_lt_of_le q0 h2
  have Fq := F0 q ⟨h1, h2.trans h3⟩
  have Fq2 := F0 q2 ⟨h1.trans h2, h3⟩
  have mono := s10t_g_mono lo0 h1 h2 h3 F0 d
  set F := f0 - f1*q + f2*q^2 with hF
  set F2 := f0 - f1*q2 + f2*q2^2 with hF2
  have P := s10t_Phi_diff n0 n1 h2 q2b
  have G := s10t_gex_diff h2 q2a q2b
  have U : s10_U n q = 0.429 * (0.430 / max 0.24 q) * exp (s10t_gex (max 0.18 q) - s10t_Phi n q) := by
    rcases lt_or_ge q 0.18 with h | h
    · rw [s10t_U_low n00 h, max_eq_left h.le, show s10t_gex 0.18 = 0 by norm_num [s10t_gex], zero_sub]
    · rw [s10t_U_eq n00 h, max_eq_right h]
  set m := max (0.24:ℝ) q with hm
  set m2 := max (0.24:ℝ) q2 with hm2
  have m0 : 0 < m := lt_of_lt_of_le (by norm_num) (le_max_left _ _)
  have m20 : 0 < m2 := lt_of_lt_of_le (by norm_num) (le_max_left _ _)
  have mm : m ≤ m2 := max_le_max le_rfl h2
  have key : q^3 * m / F^2 * exp (s10t_Phi n q - s10t_gex (max 0.18 q))
      ≤ q2^3 * m2 / F2^2 * exp (s10t_Phi n q2 - s10t_gex q2) := by
    have e : ∀ x y z w : ℝ, 0 < x → 0 < y → 0 < z → x^3 * y / z^2 * exp w = exp (3*log x - 2*log z + log y + w) := by
      intro x y z w x0 y0 z0
      rw [exp_add, exp_add, exp_sub, show 3*log x = log (x^3) by rw [log_pow]; norm_num,
        show 2*log z = log (z^2) by rw [log_pow]; norm_num, exp_log (pow_pos x0 3), exp_log (pow_pos z0 2), exp_log y0]
      ring
    rw [e q m F _ q0 m0 Fq, e q2 m2 F2 _ q20 m20 Fq2, exp_le_exp]
    have lm := log_le_log m0 mm
    rw [max_eq_right q2a] at G
    have c1 : (q2 - q)/(0.07*(1.056 - q2)) + 0.42*(q2 - q) ≤ c*(q2 - q) := by
      have := mul_le_mul_of_nonneg_right cc (sub_nonneg.2 h2)
      refine le_trans (le_of_eq (by ring)) this
    linarith
  have N2' : N^2 ≤ N2^2 := pow_le_pow_left₀ N0 NN 2
  have c0 : (0:ℝ) < 0.48*α*0.429*0.430 := by positivity
  have R' : n^3 * N2^2 * (q2^3 * m2 / F2^2 * exp (s10t_Phi n q2 - s10t_gex q2)) < 0.48*α*0.429*0.430 := by
    have e : n^3 * (q2^3 * N2^2 * m2 / (0.48*α*F2^2*0.429*0.430)) * exp (s10t_Phi n q2 - s10t_gex q2)
        = n^3 * N2^2 * (q2^3 * m2 / F2^2 * exp (s10t_Phi n q2 - s10t_gex q2)) / (0.48*α*0.429*0.430) := by
      have := α0.ne'; have := Fq2.ne'; field_simp
    rw [e, div_lt_one c0] at R; exact R
  have R2 : n^3 * N^2 * (q^3 * m / F^2 * exp (s10t_Phi n q - s10t_gex (max 0.18 q))) < 0.48*α*0.429*0.430 := by
    refine lt_of_le_of_lt ?_ R'
    refine mul_le_mul (mul_le_mul_of_nonneg_left N2' (pow_nonneg n00.le 3)) key ?_ ?_
    · exact mul_nonneg (div_nonneg (mul_nonneg (pow_nonneg q0.le 3) m0.le) (sq_nonneg _)) (exp_pos _).le
    · exact mul_nonneg (pow_nonneg n00.le 3) (sq_nonneg _)
  rw [U]
  set E := exp (s10t_Phi n q - s10t_gex (max 0.18 q)) with hE
  have E0 : 0 < E := exp_pos _
  have Ei : exp (s10t_gex (max 0.18 q) - s10t_Phi n q) = E⁻¹ := by rw [hE, ← exp_neg, neg_sub]
  rw [Ei]
  have t : (n*q)^3 * N^2 = (n^3 * N^2 * (q^3 * m / F^2 * E)) * (F^2 / (m * E)) := by
    have := Fq.ne'; have := m0.ne'; have := E0.ne'; field_simp
  have t2 : 0.48*α*F^2 * (0.429 * (0.430 / m) * E⁻¹) = (0.48*α*0.429*0.430) * (F^2 / (m * E)) := by
    have := m0.ne'; have := E0.ne'; field_simp
  rw [t, t2]
  exact mul_lt_mul_of_pos_right R2 (div_pos (pow_pos Fq 2) (mul_pos m0 E0))

/-- the node values at `n = .07, .10` give the value at every `n` -/
lemma s10t_n3 {n q κ : ℝ} (n0 : 0.07 ≤ n) (n1 : n ≤ 0.10) (q0 : 0 < q) (q1 : q ≤ 0.418) (κ0 : 0 < κ)
    (h7 : (0.07:ℝ)^3 * κ * exp (s10t_Phi 0.07 q - s10t_gex q) ≤ 0.99)
    (h10 : (0.10:ℝ)^3 * κ * exp (s10t_Phi 0.10 q - s10t_gex q) ≤ 0.99) :
    n^3 * κ * exp (s10t_Phi n q - s10t_gex q) < 1 := by
  have key : ∀ m : ℝ, m^3 * κ * exp (s10t_Phi m q - s10t_gex q) ≤ 0.99 ↔
      m^3 * exp (s10t_Phi m q) * (1 - 0/m) ≤ 0.99 * exp (s10t_gex q) / κ := by
    intro m
    rw [zero_div, sub_zero, mul_one, le_div_iff₀ κ0, exp_sub, ← div_le_iff₀ (exp_pos _)]
    constructor <;> intro h <;> refine le_trans (le_of_eq (by ring)) h
  have h := s10t_nconv (c0 := 1) (c1 := 0) (β := 0.99 * exp (s10t_gex q) / κ) 3 (by norm_num) q0 q1 le_rfl (by norm_num)
    one_pos (div_pos (mul_pos (by norm_num) (exp_pos _)) κ0) n0 n1 ((key _).1 h7) ((key _).1 h10)
  exact lt_of_le_of_lt ((key n).2 h) (by norm_num)

lemma s10t_w1 {n q : ℝ} (n0 : 0.07 ≤ n) (n1 : n ≤ 0.10) (q0 : 0 < q) (q1 : q ≤ 0.22) :
    (n*q)^3 * (1.491:ℝ)^2 < 0.48*0.395*(s10t_F12 q)^2 * s10_U n q := by
  refine s10t_w (f0 := 0.974) (f1 := 3.008) (f2 := 1.59) (c := 19.32) (lo := q) (hi := 0.30) (q2 := 0.22)
    (N2 := 1.491) q0 le_rfl q1 (by norm_num) (fun x hx => ?_) (fun x hx => ?_) n0 n1 (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) le_rfl ?_
  · nlinarith only [hx.1, hx.2, q0, sq_nonneg x]
  · have x0 : 0 ≤ x := le_trans q0.le hx.1
    have h1 := mul_nonneg x0 (sub_nonneg.2 hx.2)
    have h2 := mul_nonneg h1 x0
    nlinarith only [x0, hx.2, h1, h2]
  · refine s10t_n3 n0 n1 (by norm_num) (by norm_num) (by norm_num) ?_ ?_
    · rw [show max (0.24:ℝ) 0.22 = 0.24 by norm_num]
      have h := s10t_n6a_07
      rw [show (1:ℝ) - 0/0.07 = 1 by norm_num, mul_one] at h
      exact h
    · rw [show max (0.24:ℝ) 0.22 = 0.24 by norm_num]
      have h := s10t_n6a_10
      rw [show (1:ℝ) - 0/0.10 = 1 by norm_num, mul_one] at h
      exact h

lemma s10t_w2 {n q : ℝ} (n0 : 0.07 ≤ n) (n1 : n ≤ 0.10) (q0 : 0.22 ≤ q) (q1 : q ≤ 0.30) :
    (n*q)^3 * (1.261 - 0.65 * s10t_F12 q)^2 < 0.48*0.408*(s10t_F12 q)^2 * s10_U n q := by
  have F1 : s10t_F12 q ≤ 1 := by unfold s10t_F12; nlinarith only [q0, q1, mul_nonneg (sub_nonneg.2 q1) (show (0:ℝ) ≤ q by linarith)]
  have Fm : s10t_F12 0.30 ≤ s10t_F12 q := by
    unfold s10t_F12; nlinarith only [q1, q0, mul_nonneg (sub_nonneg.2 q1) (show (0:ℝ) ≤ 2.531 - 1.59*(q+0.30) by linarith)]
  refine s10t_w (f0 := 0.974) (f1 := 3.008) (f2 := 1.59) (c := 19.32) (lo := q) (hi := 0.30) (q2 := 0.30)
    (N := 1.261 - 0.65 * s10t_F12 q) (N2 := 1.261 - 0.65 * s10t_F12 0.30)
    (by linarith) le_rfl q1 le_rfl (fun x hx => ?_) (fun x hx => ?_) n0 n1 (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by linarith) (by linarith) ?_
  · nlinarith only [hx.1, hx.2, q0, sq_nonneg x]
  · have x0 : 0 ≤ x := le_trans (by linarith) hx.1
    have h1 := mul_nonneg x0 (sub_nonneg.2 hx.2)
    have h2 := mul_nonneg h1 x0
    nlinarith only [x0, hx.2, h1, h2]
  · unfold s10t_F12
    refine s10t_n3 n0 n1 (by norm_num) (by norm_num) (by norm_num) ?_ ?_
    · rw [show max (0.24:ℝ) 0.30 = 0.3 by norm_num]
      have h := s10t_n6b_07
      rw [show (1:ℝ) - 0/0.07 = 1 by norm_num, mul_one] at h
      exact h
    · rw [show max (0.24:ℝ) 0.30 = 0.3 by norm_num]
      have h := s10t_n6b_10
      rw [show (1:ℝ) - 0/0.10 = 1 by norm_num, mul_one] at h
      exact h

lemma s10t_w3 {n q : ℝ} (n0 : 0.07 ≤ n) (n1 : n ≤ 0.10) (q0 : 0.30 ≤ q) (q1 : q ≤ 0.33) :
    (n*q)^3 * (1.261 - 0.74 * s10t_F3 q)^2 < 0.48*0.426*(s10t_F3 q)^2 * s10_U n q := by
  have F1 : s10t_F3 q ≤ 1 := by unfold s10t_F3; nlinarith only [q0, q1, mul_nonneg (sub_nonneg.2 q1) (show (0:ℝ) ≤ q by linarith)]
  have Fm : s10t_F3 0.33 ≤ s10t_F3 q := by
    unfold s10t_F3; nlinarith only [q1, q0, mul_nonneg (sub_nonneg.2 q1) (show (0:ℝ) ≤ 3.076 - 2.068*(q+0.33) by linarith)]
  refine s10t_w (f0 := 0.9868) (f1 := 3.076) (f2 := 2.068) (c := 20.11) (lo := q) (hi := 0.33) (q2 := 0.33)
    (N := 1.261 - 0.74 * s10t_F3 q) (N2 := 1.261 - 0.74 * s10t_F3 0.33)
    (by linarith) le_rfl q1 le_rfl (fun x hx => ?_) (fun x hx => ?_) n0 n1 (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by linarith) (by linarith) ?_
  · nlinarith only [hx.1, hx.2, q0, mul_nonneg (sub_nonneg.2 hx.2) (show (0:ℝ) ≤ x by linarith [hx.1])]
  · have x3 : 0.30 ≤ x := q0.trans hx.1
    have x0 : 0 ≤ x := by linarith
    have h1 := mul_nonneg (sub_nonneg.2 x3) (sub_nonneg.2 hx.2)
    have h2 := mul_nonneg h1 x0
    nlinarith only [x3, hx.2, h1, h2]
  · unfold s10t_F3
    refine s10t_n3 n0 n1 (by norm_num) (by norm_num) (by norm_num) ?_ ?_
    · rw [show max (0.24:ℝ) 0.33 = 0.33 by norm_num]
      have h := s10t_n6c_07
      rw [show (1:ℝ) - 0/0.07 = 1 by norm_num, mul_one] at h
      exact h
    · rw [show max (0.24:ℝ) 0.33 = 0.33 by norm_num]
      have h := s10t_n6c_10
      rw [show (1:ℝ) - 0/0.10 = 1 by norm_num, mul_one] at h
      exact h

end
end Smol1
