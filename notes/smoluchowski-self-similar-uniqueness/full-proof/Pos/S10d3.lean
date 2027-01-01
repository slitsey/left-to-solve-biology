import Pos.S10d1
import Pos.S10b
/-! S10, EXCURSION-RISE §4 (PAPER.md 7180-7249): the price check. General lemmas. -/
open Real Set
namespace Smol1
noncomputable section

/-- `(E(n) + log(1 - q/2.2^n))/n` -/
def s10t_Phi (n q : ℝ) : ℝ := (0.784 + 1.66*(n-0.085) + log (1 - q/(2.2:ℝ)^n)) / n
def s10t_gex (q : ℝ) : ℝ := 0.23*(q-0.18) + 0.60*(q-0.18)^2

lemma s10t_L : 0.788 ≤ log 2.2 ∧ log 2.2 ≤ 0.789 := by
  have e : log 2.2 = log 1.1 + log 2 := by
    rw [← log_mul (by norm_num) (by norm_num)]; norm_num
  have a : (0.0953:ℝ) ≤ log 1.1 := s10t_le_log (by rw [abs_of_nonneg (by norm_num)]; norm_num)
    (by rw [abs_of_nonneg (by norm_num : (0:ℝ) ≤ 0.0953)]; norm_num)
  have b : log 1.1 ≤ (0.09532:ℝ) := s10t_log_le (by rw [abs_of_nonneg (by norm_num)]; norm_num) (by norm_num)
    (by rw [abs_of_nonneg (by norm_num : (0:ℝ) ≤ 0.09532)]; norm_num)
  have c := log_two_gt_d9
  have d := log_two_lt_d9
  constructor <;> linarith

lemma s10t_C {n : ℝ} (n0 : 0.07 ≤ n) (n1 : n ≤ 0.10) : 1.056 ≤ (2.2:ℝ)^n ∧ (2.2:ℝ)^n ≤ 1.083 := by
  have L := s10t_L
  have e : (2.2:ℝ)^n = exp (log 2.2 * n) := rpow_def_of_pos (by norm_num) n
  have u : log 2.2 * n ≤ 0.0789 := by
    have := mul_le_mul L.2 n1 (by linarith) (by norm_num : (0:ℝ) ≤ 0.789)
    linarith
  have l : 0.05516 ≤ log 2.2 * n := by
    have := mul_le_mul L.1 n0 (by norm_num) (by linarith [L.1] : (0:ℝ) ≤ log 2.2)
    linarith
  rw [e]
  constructor
  · refine le_trans ?_ (exp_le_exp.2 l)
    have := add_one_le_exp (0.05516:ℝ)
    have h := quadratic_le_exp_of_nonneg (by norm_num : (0:ℝ) ≤ 0.05516)
    norm_num at h ⊢
    linarith
  · refine le_trans (exp_le_exp.2 u) ?_
    have h := (abs_le.1 (s10t_exp_sum (a := 0.0789) (by rw [abs_of_nonneg (by norm_num)]; norm_num))).2
    rw [abs_of_nonneg (by norm_num : (0:ℝ) ≤ 0.0789)] at h
    norm_num at h ⊢
    linarith

/-- the ratios are log convex in `y = 1/n`: endpoints suffice -/
lemma s10t_nconv {q c0 c1 β n : ℝ} (r : ℕ) (r2 : 2 ≤ r) (q0 : 0 < q) (q1 : q ≤ 0.418) (cz : 0 ≤ c1)
    (cc : c1 * (100/7) ≤ c0/2) (c00 : 0 < c0) (β0 : 0 < β) (n0 : 0.07 ≤ n) (n1 : n ≤ 0.10)
    (h7 : (0.07:ℝ)^r * exp (s10t_Phi 0.07 q) * (c0 - c1/0.07) ≤ β)
    (h10 : (0.10:ℝ)^r * exp (s10t_Phi 0.10 q) * (c0 - c1/0.10) ≤ β) :
    n^r * exp (s10t_Phi n q) * (c0 - c1/n) ≤ β := by
  set L := log 2.2 with hL
  have Lb : 0.788 ≤ L ∧ L ≤ 0.789 := s10t_L
  set z : ℝ → ℝ := fun y => q * exp (-L/y) with hz
  set G : ℝ → ℝ := fun y => -(r:ℝ) * log y + (0.784 - 1.66*0.085)*y + 1.66 + y * log (1 - z y) + log (c0 - c1*y) with hG
  set G' : ℝ → ℝ := fun y => -(r:ℝ)/y + (0.784 - 1.66*0.085) + (log (1 - z y) - L/y * (z y/(1 - z y)))
      + (-c1)/(c0 - c1*y) with hG'
  set G'' : ℝ → ℝ := fun y => (r:ℝ)/y^2 - L^2 * z y/(y^3 * (1 - z y)^2) - c1^2/(c0 - c1*y)^2 with hG''
  have base : ∀ y ∈ Icc (10:ℝ) (100/7), 0 < y ∧ 0 ≤ z y ∧ z y ≤ 0.3957 ∧ c0/2 ≤ c0 - c1*y ∧ 0 < c0 - c1*y := by
    intro y hy
    have y0 : 0 < y := by linarith only [hy.1]
    have e0 : 0 ≤ z y := mul_nonneg q0.le (exp_pos _).le
    have h1 : exp (-L/y) ≤ 0.9466 := by
      have h2 : -L/y ≤ -0.05516 := by
        rw [div_le_iff₀ y0]; have := hy.2; linarith only [this, Lb.1]
      refine (exp_le_exp.2 h2).trans ?_
      have h := (abs_le.1 (s10t_exp_sum (a := -0.05516) (by rw [abs_neg, abs_of_nonneg (by norm_num)]; norm_num))).2
      rw [abs_neg, abs_of_nonneg (by norm_num : (0:ℝ) ≤ 0.05516)] at h
      norm_num at h ⊢
      linarith
    have e1 : z y ≤ 0.3957 := by
      have := mul_le_mul q1 h1 (exp_pos _).le (by norm_num : (0:ℝ) ≤ 0.418)
      simp only [hz]; linarith
    have e2 : c1 * y ≤ c0/2 := (mul_le_mul_of_nonneg_left hy.2 cz).trans cc
    refine ⟨y0, e0, e1, by linarith, by linarith⟩
  have dz : ∀ y, 0 < y → HasDerivAt z (z y * (L/y^2)) y := by
    intro y y0
    have h := (((hasDerivAt_inv y0.ne').const_mul (-L)).exp).const_mul q
    have e : (fun y => q * exp (-L * y⁻¹)) = z := by funext y; simp only [hz, div_eq_mul_inv]
    rw [e] at h
    refine h.congr_deriv ?_
    have := congrFun e y
    rw [← this]; ring
  have d1 : ∀ y ∈ Icc (10:ℝ) (100/7), HasDerivAt G (G' y) y := by
    intro y hy
    obtain ⟨y0, z0, z1, -, c2⟩ := base y hy
    have w : 1 - z y ≠ 0 := by intro h; linarith
    have A := (hasDerivAt_log y0.ne').const_mul (-(r:ℝ))
    have B := (hasDerivAt_id y).const_mul (0.784 - 1.66*0.085)
    have C := (hasDerivAt_id y).mul (((dz y y0).const_sub 1).log w)
    have D := (((hasDerivAt_id y).const_mul c1).const_sub c0).log c2.ne'
    have h := (((A.add B).add_const 1.66).add C).add D
    refine h.congr_deriv ?_
    simp only [hG', id_eq]
    have := y0.ne'
    field_simp
    ring
  have d2 : ∀ y ∈ Icc (10:ℝ) (100/7), HasDerivAt G' (G'' y) y := by
    intro y hy
    obtain ⟨y0, z0, z1, -, c2⟩ := base y hy
    have w : 1 - z y ≠ 0 := by intro h; linarith
    have A := (hasDerivAt_inv y0.ne').const_mul (-(r:ℝ))
    have C1 := ((dz y y0).const_sub 1).log w
    have C2 := ((hasDerivAt_inv y0.ne').const_mul L).mul ((dz y y0).div ((dz y y0).const_sub 1) w)
    have D := (hasDerivAt_const y (-c1)).div (((hasDerivAt_id y).const_mul c1).const_sub c0) c2.ne'
    have h := ((A.add_const (0.784 - 1.66*0.085)).add (C1.sub C2)).add D
    have e : G' = fun y => -(r:ℝ) * y⁻¹ + (0.784 - 1.66*0.085) + (log (1 - z y) - L * y⁻¹ * (z y/(1 - z y)))
      + (-c1)/(c0 - c1*y) := by
      funext y; simp only [hG', div_eq_mul_inv]
    rw [e]
    refine h.congr_deriv ?_
    simp only [hG'', id_eq, Pi.div_apply]
    have := y0.ne'
    have := c2.ne'
    generalize z y = Z at w ⊢
    generalize c0 - c1 * y = D0 at *
    field_simp
    ring
  have pos : ∀ y ∈ Icc (10:ℝ) (100/7), 0 ≤ G'' y := by
    intro y hy
    obtain ⟨y0, z0, z1, c3, c2⟩ := base y hy
    have w : 0 < 1 - z y := by linarith
    have t1 : L^2 * z y/(y^3 * (1 - z y)^2) ≤ 1/y^2 := by
      rw [div_le_div_iff₀ (mul_pos (pow_pos y0 3) (pow_pos w 2)) (pow_pos y0 2), one_mul]
      have h1 : L^2 * z y ≤ 10 * (1 - z y)^2 := by
        have h2 : L^2 ≤ 0.6226 := by
          have := mul_le_mul Lb.2 Lb.2 (by linarith [Lb.1]) (by norm_num : (0:ℝ) ≤ 0.789)
          rw [sq]; linarith
        have h3 := mul_le_mul h2 z1 z0 (by norm_num : (0:ℝ) ≤ 0.6226)
        have h4 := mul_le_mul (show 0.6 ≤ 1 - z y by linarith) (show 0.6 ≤ 1 - z y by linarith) (by norm_num) w.le
        rw [sq (1 - z y)]; linarith
      have h5 : L^2 * z y ≤ y * (1 - z y)^2 := h1.trans (mul_le_mul_of_nonneg_right hy.1 (sq_nonneg _))
      have := mul_le_mul_of_nonneg_right h5 (pow_pos y0 2).le
      refine this.trans (le_of_eq (by ring))
    have t2 : c1^2/(c0 - c1*y)^2 ≤ 1/y^2 := by
      rw [div_le_div_iff₀ (pow_pos c2 2) (pow_pos y0 2), one_mul]
      have h1 : c1 * y ≤ c0 - c1 * y := by
        have := (mul_le_mul_of_nonneg_left hy.2 cz).trans cc
        linarith
      have := pow_le_pow_left₀ (mul_nonneg cz y0.le) h1 2
      rwa [mul_pow] at this
    have t3 : 2/y^2 ≤ (r:ℝ)/y^2 :=
      div_le_div_of_nonneg_right (by exact_mod_cast r2) (sq_nonneg _)
    have e : (2:ℝ)/y^2 = 1/y^2 + 1/y^2 := by ring
    simp only [hG'']; linarith
  have cv : ConvexOn ℝ (Icc (10:ℝ) (100/7)) G := by
    refine convexOn_of_hasDerivWithinAt2_nonneg (f' := G') (f'' := G'') (convex_Icc _ _)
      (fun y hy => (d1 y hy).continuousAt.continuousWithinAt) (fun y hy => (d1 y (interior_subset hy)).hasDerivWithinAt)
      (fun y hy => (d2 y (interior_subset hy)).hasDerivWithinAt) (fun y hy => pos y (interior_subset hy))
  have key : ∀ m : ℝ, 0.07 ≤ m → m ≤ 0.10 → m^r * exp (s10t_Phi m q) * (c0 - c1/m) = exp (G (1/m)) := by
    intro m m0 m1
    have mp : 0 < m := by linarith
    have hy : 1/m ∈ Icc (10:ℝ) (100/7) := by
      constructor
      · rw [le_div_iff₀ mp]; linarith
      · rw [div_le_iff₀ mp]; linarith
    obtain ⟨y0, z0, z1, -, c2⟩ := base _ hy
    have em : c1/m = c1 * (1/m) := by ring
    have ez : q/(2.2:ℝ)^m = z (1/m) := by
      simp only [hz]
      rw [show -L/(1/m) = -(L*m) by field_simp, exp_neg, ← rpow_def_of_pos (by norm_num), div_eq_mul_inv]
    have eP : s10t_Phi m q = (0.784 - 1.66*0.085)*(1/m) + 1.66 + 1/m * log (1 - z (1/m)) := by
      rw [s10t_Phi, ez]; field_simp; ring
    have er : exp (-(r:ℝ) * log (1/m)) = m^r := by
      rw [one_div, log_inv, show -(r:ℝ) * -log m = (r:ℝ) * log m by ring, ← log_pow, exp_log (pow_pos mp r)]
    rw [em, eP]
    simp only [hG]
    simp only [exp_add]
    rw [exp_log c2, er]
    ring
  have y7 : (1/(0.07:ℝ)) ∈ Icc (10:ℝ) (100/7) := by constructor <;> norm_num
  have y10 : (1/(0.10:ℝ)) ∈ Icc (10:ℝ) (100/7) := by constructor <;> norm_num
  have yn : 1/n ∈ Icc (1/(0.10:ℝ)) (1/0.07) :=
    ⟨one_div_le_one_div_of_le (by linarith) n1, one_div_le_one_div_of_le (by norm_num) n0⟩
  have m := cv.le_max_of_mem_Icc y10 y7 yn
  rw [key n n0 n1]
  rw [key 0.07 le_rfl (by norm_num)] at h7
  rw [key 0.10 (by norm_num) le_rfl] at h10
  refine (exp_le_exp.2 m).trans ?_
  rcases max_choice (G (1/0.10)) (G (1/0.07)) with h | h <;> rw [h] <;> assumption

/-- a node of the price check -/
lemma s10t_node {n q C K β l1 l2 : ℝ} (n0 : 0 < n) (q0 : 0 ≤ q) (CC : (2.2:ℝ)^n ≤ C) (qC : q < (2.2:ℝ)^n) (K0 : 0 < K)
    (β0 : 0 < β) (h1 : log (1 - q/C) ≤ l1) (h2 : l2 ≤ log (β/K))
    (h : (0.784 + 1.66*(n-0.085) + l1)/n - s10t_gex q ≤ l2) :
    K * exp (s10t_Phi n q - s10t_gex q) ≤ β := by
  have C0 : 0 < (2.2:ℝ)^n := rpow_pos_of_pos (by norm_num) _
  have a : 0 < 1 - q/(2.2:ℝ)^n := by
    have := (div_lt_one C0).2 qC; linarith
  have b : 1 - q/(2.2:ℝ)^n ≤ 1 - q/C := by
    have := div_le_div_of_nonneg_left q0 C0 CC; linarith
  have c : s10t_Phi n q ≤ (0.784 + 1.66*(n-0.085) + l1)/n := by
    refine div_le_div_of_nonneg_right ?_ n0.le
    have := (log_le_log a b).trans h1
    linarith
  have d : exp (s10t_Phi n q - s10t_gex q) ≤ β/K := by
    refine (exp_le_exp.2 (show s10t_Phi n q - s10t_gex q ≤ l2 by linarith)).trans ?_
    have := exp_le_exp.2 h2
    rwa [exp_log (div_pos β0 K0)] at this
  have := mul_le_mul_of_nonneg_left d K0.le
  rwa [mul_div_cancel₀ _ K0.ne'] at this

lemma s10t_U_eq {n q : ℝ} (n0 : 0 < n) (q0 : 0.18 ≤ q) :
    s10_U n q = 0.429 * (0.430 / max 0.24 q) * exp (s10t_gex q - s10t_Phi n q) := by
  have m0 : (0:ℝ) < max 0.24 q := lt_of_lt_of_le (by norm_num) (le_max_left _ _)
  unfold s10_U s10t_gex s10t_Phi
  rw [if_pos q0]
  generalize log (1 - q/(2.2:ℝ)^n) = l
  have e : -((0.784 + 1.66*(n-0.085) + n * log (max 0.24 q / 0.430) + l) / n)
      = -log (max 0.24 q / 0.430) + -((0.784 + 1.66*(n-0.085) + l) / n) := by
    field_simp; ring
  generalize (0.784 + 1.66*(n-0.085) + l) / n = X at e ⊢
  generalize 0.23*(q-0.18) + 0.60*(q-0.18)^2 = Y
  rw [e, exp_add, exp_neg (log _), exp_log (div_pos m0 (by norm_num)), inv_div,
    show Y - X = -X + Y by ring, exp_add (-X) Y]
  ring

lemma s10t_U_low {n q : ℝ} (n0 : 0 < n) (q0 : q < 0.18) :
    s10_U n q = 0.429 * (0.430 / max 0.24 q) * exp (- s10t_Phi n q) := by
  have m0 : (0:ℝ) < max 0.24 q := lt_of_lt_of_le (by norm_num) (le_max_left _ _)
  unfold s10_U s10t_Phi
  rw [if_neg (not_le.2 q0)]
  generalize log (1 - q/(2.2:ℝ)^n) = l
  have e : -((0.784 + 1.66*(n-0.085) + n * log (max 0.24 q / 0.430) + l) / n)
      = -log (max 0.24 q / 0.430) + -((0.784 + 1.66*(n-0.085) + l) / n) := by
    field_simp; ring
  generalize (0.784 + 1.66*(n-0.085) + l) / n = X at e ⊢
  rw [e, exp_add, exp_neg (log _), exp_log (div_pos m0 (by norm_num)), inv_div]
  ring

/-- test (6): AM-GM -/
lemma s10t_six {S P X α j F U : ℝ} (S0 : 0 < S) (P0 : 0 < P) (X0 : 0 < X) (α0 : 0 < α) (F0 : 0 < F)
    (jF : 0 ≤ 1.261 - j*F) (PX : U ≤ P*X) (h : S^3 * (1.261 - j*F)^2 < 0.48 * α * F^2 * U) :
    1.261 * S^2 / F < α*P + 0.12*S*X + j*S^2 := by
  have e : 1.261 * S^2 / F - j*S^2 = S^2 * (1.261 - j*F) / F := by field_simp
  have k : (S^2 * (1.261 - j*F) / F)^2 < (α*P + 0.12*S*X)^2 := by
    have h1 : (S^2 * (1.261 - j*F) / F)^2 = S * (S^3 * (1.261 - j*F)^2) / F^2 := by ring
    have h2 : S * (S^3 * (1.261 - j*F)^2) / F^2 < S * (0.48 * α * F^2 * U) / F^2 :=
      div_lt_div_of_pos_right (mul_lt_mul_of_pos_left h S0) (pow_pos F0 2)
    have h3 : S * (0.48 * α * F^2 * U) / F^2 = 0.48 * α * S * U := by
      have := F0.ne'; field_simp
    have h4 : 0.48 * α * S * U ≤ 0.48 * α * S * (P*X) :=
      mul_le_mul_of_nonneg_left PX (by positivity)
    have h5 : 0.48 * α * S * (P*X) ≤ (α*P + 0.12*S*X)^2 := by
      nlinarith only [sq_nonneg (α*P - 0.12*S*X)]
    rw [h1]; linarith only [h2, h3, h4, h5]
  have := lt_of_pow_lt_pow_left₀ 2 (by positivity) k
  linarith

/-- test (7) -/
lemma s10t_seven {S P X K α j F U : ℝ} (S0 : 0 < S) (P0 : 0 < P) (X0 : 0 < X) (XK : X ≤ K) (α0 : 0 < α) (F0 : 0 < F)
    (inc : 0.24 * K * F < (1.261 - j*F) * S) (PX : U ≤ P*X)
    (h : 1.261 * S^2 * K * (1 - j*F/1.261 - 0.095*K*F/S) < α * F * U) :
    1.261 * S^2 / F < α*P + 0.12*S*X + j*S^2 := by
  have K0 : 0 < K := lt_of_lt_of_le X0 XK
  set c := 1.261/F - j with hc
  have e1 : (1.261 - j*F) * S = c * S * F := by rw [hc]; field_simp
  have i1 : 0.24 * K < c * S := by
    rw [e1] at inc; exact lt_of_mul_lt_mul_right inc F0.le
  have e2 : 1.261 * S^2 * K * (1 - j*F/1.261 - 0.095*K*F/S) = (c * S^2 * K - 0.119795 * S * K^2) * F := by
    rw [hc]; have := F0.ne'; have := S0.ne'; field_simp; ring
  have h1 : c * S^2 * K - 0.119795 * S * K^2 < α * U := by
    rw [e2, show α * F * U = (α * U) * F by ring] at h
    exact lt_of_mul_lt_mul_right h F0.le
  have h2 : c * S^2 * K - 0.12 * S * K^2 < α * U := by
    have := mul_nonneg S0.le (sq_nonneg K)
    linarith
  have mono : c * S^2 * X - 0.12 * S * X^2 ≤ c * S^2 * K - 0.12 * S * K^2 := by
    have h3 : 0 ≤ (K - X) * (c * S - 0.12 * (K + X)) := mul_nonneg (by linarith) (by linarith)
    have := mul_nonneg S0.le h3
    nlinarith only [this]
  have h4 : c * S^2 * X - 0.12 * S * X^2 < α * (P*X) :=
    (mono.trans_lt h2).trans_le (mul_le_mul_of_nonneg_left PX α0.le)
  have h5 : c * S^2 < α*P + 0.12*S*X := by
    have : (c * S^2) * X < (α*P + 0.12*S*X) * X := by nlinarith only [h4]
    exact lt_of_mul_lt_mul_right this X0.le
  have e3 : 1.261 * S^2 / F = c * S^2 + j * S^2 := by rw [hc]; ring
  rw [e3]; linarith

end
end Smol1
