import Pos.R9P4
import Pos.R9P5
/-! R9.5 and R9.7: the sign on the whole range of `q`, and `R9S2`. -/
open Set Real
namespace Smol1
noncomputable section
set_option linter.unusedVariables false

/-- `J_* ≥ √(dn)(.606 + X)` and `J_* ≥ 2 √(dnX)` -/
lemma r9p_Js {a b q : ℝ} (n0 : 0 < 1 - a) (d0 : 0 < a - b) (X0 : 0 ≤ r9X a q) (X1 : r9X a q ≤ 1) :
    sqrt ((a - b) * (1 - a)) * (0.606 + r9X a q) ≤ r9Js a b q ∧
      2 * (sqrt ((a - b) * (1 - a)) * sqrt (r9X a q)) ≤ r9Js a b q := by
  set X := r9X a q with hX
  clear_value X
  set m := sqrt ((a - b) * (1 - a)) with hm
  clear_value m
  have m0 : 0 ≤ m := by rw [hm]; exact sqrt_nonneg _
  have es : r9S a q = X * (1 - a) := by
    rw [hX]; unfold r9X; rw [div_mul_cancel₀ _ n0.ne']
  have e1 : (a - b) * sqrt ((1 - a) / (a - b)) = m := by
    rw [eq_comm, hm, sqrt_eq_iff_eq_sq (mul_nonneg d0.le n0.le) (mul_nonneg d0.le (sqrt_nonneg _)), mul_pow,
      sq_sqrt (div_nonneg n0.le d0.le)]
    have := d0.ne'
    field_simp
  have s0 : 0 < sqrt ((1 - a) / (a - b)) := sqrt_pos.2 (div_pos n0 d0)
  have e2 : (1 - a) / sqrt ((1 - a) / (a - b)) = m := by
    rw [div_eq_iff s0.ne', ← e1, mul_assoc, mul_self_sqrt (div_nonneg n0.le d0.le)]
    have := d0.ne'
    field_simp
  have J : r9Js a b q = m * (exp ((X - 1) / 2) + X * (exp ((X - 1) / 2))⁻¹) := by
    have E := (exp_pos ((X - 1) / 2)).ne'
    unfold r9Js r9r
    rw [es, ← hX]
    have t1 : (a - b) * (sqrt ((1 - a) / (a - b)) * exp ((X - 1) / 2)) = m * exp ((X - 1) / 2) := by
      rw [← mul_assoc, e1]
    have t2 : X * (1 - a) / (sqrt ((1 - a) / (a - b)) * exp ((X - 1) / 2))
        = m * (X * (exp ((X - 1) / 2))⁻¹) := by
      rw [← e2]; field_simp
    rw [t1, t2]; ring
  have E0 := exp_pos ((X - 1) / 2)
  constructor
  · rw [J]
    refine mul_le_mul_of_nonneg_left ?_ m0
    have e6 : (0.606:ℝ) ≤ exp (-(1/2)) := by
      have h := exp_one_lt_d9
      have e : exp (-(1/2)) * exp (-(1/2)) = (exp 1)⁻¹ := by
        rw [← exp_add, ← exp_neg]; norm_num
      have h3 : (0.367236:ℝ) ≤ (exp 1)⁻¹ := by
        rw [le_inv_comm₀ (by norm_num) (exp_pos 1)]; norm_num; linarith only [h]
      nlinarith only [e, h3, exp_pos (-(1/2))]
    have A : 0.606 ≤ exp ((X - 1) / 2) := by
      refine e6.trans (exp_le_exp.2 (by linarith))
    have : 1 ≤ (exp ((X - 1) / 2))⁻¹ := by
      rw [← exp_neg]; exact one_le_exp (by linarith)
    have := mul_le_mul_of_nonneg_left this X0
    linarith
  · rw [J, show 2 * (m * sqrt X) = m * (2 * sqrt X) by ring]
    refine mul_le_mul_of_nonneg_left ?_ m0
    set E := exp ((X - 1) / 2) with hE
    clear_value E
    have h := sq_sqrt X0
    have e : E + X * E⁻¹ - 2 * sqrt X = (E - sqrt X) ^ 2 / E := by
      have := E0.ne'
      field_simp
      linear_combination (-1:ℝ) * h
    have : 0 ≤ (E - sqrt X) ^ 2 / E := div_nonneg (sq_nonneg _) E0.le
    linarith

/-- tangent to (3), for `q ≤ .46` -/
lemma r9p_sqM {a q x z e M A X s : ℝ} (q0 : 0 < q) (q2 : q ≤ 0.46) (x0 : 0 ≤ x) (x1 : x ≤ 1) (e0 : 0 ≤ e)
    (e1 : e ≤ 1/15) (s0 : 0 ≤ s) (X0 : 0 ≤ X) (Xu : X ≤ 1.886 * q - 1.13 * q * e) (A0 : 1.326 ≤ A)
    {d n : ℝ} (d3 : 3 * d = (1 + x) * (1 - 1.5 * e)) (n3 : 3 * n = 1 + 3 * e)
    (M3 : (sqrt d - sqrt n * (1 + X) / 2) ^ 2 ≤ M) :
    s * (0.5 - 0.943 * q + 0.474 * x - 0.06 * x ^ 2 - 2.53 * e) - 3 * s ^ 2 * q / (4 * (1.326 - 0.74 * q))
      ≤ (A / q - 0.74) * M := by
  have d0 : 0 ≤ d := by
    have := mul_nonneg (show 0 ≤ 1 + x by linarith) (show 0 ≤ 1 - 1.5 * e by linarith)
    linarith
  have n0 : 0 ≤ n := by linarith
  have M0 : 0 ≤ M := le_trans (sq_nonneg _) M3
  set κ : ℝ := (1.326 - 0.74 * q) / q with hκ
  have κ0 : 0 < κ := div_pos (by linarith) q0
  have kA : κ ≤ A / q - 0.74 := by
    rw [hκ, sub_div, mul_div_cancel_right₀ _ q0.ne']
    have := div_le_div_of_nonneg_right A0 q0.le
    linarith
  refine le_trans ?_ (mul_le_mul_of_nonneg_right kA M0)
  refine le_trans ?_ (mul_le_mul_of_nonneg_left M3 κ0.le)
  set m : ℝ := sqrt d - sqrt n * (1 + X) / 2 with hm
  clear_value m
  have r3 : 1.732 ≤ sqrt 3 := le_sqrt_of_sq_le (by norm_num)
  have sq3 := sq_sqrt (show (0:ℝ) ≤ 3 by norm_num)
  -- `√3 m ≥ U - 2.53 e`
  have h1 : sqrt (1 + x) - 1.12 * e ≤ sqrt 3 * sqrt d := by
    rw [← sqrt_mul (by norm_num), d3]
    rcases le_total (sqrt (1 + x)) (1.12 * e) with c | c
    · linarith [sqrt_nonneg ((1 + x) * (1 - 1.5 * e))]
    refine le_sqrt_of_sq_le ?_
    have t2 := sq_sqrt (show (0:ℝ) ≤ 1 + x by linarith)
    have t1 : 1 ≤ sqrt (1 + x) := by rw [one_le_sqrt]; linarith
    have t3 : sqrt (1 + x) ≤ 1.4143 := by rw [sqrt_le_left (by norm_num)]; norm_num; linarith
    generalize sqrt (1 + x) = t at t1 t2 t3 c ⊢
    rw [← t2]
    have p := mul_nonneg e0 (show 0 ≤ 2.24 * t - 1.5 * t ^ 2 + 0.75 - 1.2544 * e - 0.75 by
      have := mul_nonneg (show 0 ≤ t - 1 by linarith) (show 0 ≤ 1.4143 - t by linarith)
      nlinarith only [this, t1, t3, e1])
    nlinarith only [p]
  have h2 : 1 + 0.474 * x - 0.06 * x ^ 2 ≤ sqrt (1 + x) := by
    refine le_sqrt_of_sq_le ?_
    have p := mul_nonneg x0 (show 0 ≤ 1 - x by linarith)
    have p2 := mul_nonneg p x0
    have p3 := mul_nonneg p2 x0
    nlinarith only [p, p2, p3, x0, x1]
  have h3 : sqrt 3 * sqrt n ≤ 1 + 1.5 * e := by
    rw [← sqrt_mul (by norm_num), n3, sqrt_le_left (by linarith)]
    nlinarith only [sq_nonneg e]
  have h4 : sqrt 3 * sqrt n * (1 + X) / 2 ≤ 0.5 + 0.943 * q + 1.41 * e := by
    have a1 := mul_le_mul h3 (show 1 + X ≤ 1 + 1.886 * q - 1.13 * q * e by linarith) (by linarith) (by linarith)
    have a2 : 1.886 * q * e ≤ 1.886 * 0.46 * e := mul_le_mul_of_nonneg_right (by linarith) e0
    have a3 : 0 ≤ q * e := mul_nonneg q0.le e0
    have a4 : 0 ≤ q * e * e := mul_nonneg a3 e0
    nlinarith only [a1, a2, a3, a4, e0]
  have U : 0.5 - 0.943 * q + 0.474 * x - 0.06 * x ^ 2 - 2.53 * e ≤ sqrt 3 * m := by
    have e' : sqrt 3 * m = sqrt 3 * sqrt d - sqrt 3 * sqrt n * (1 + X) / 2 := by rw [hm]; ring
    rw [e']; linarith
  have h5 := mul_le_mul_of_nonneg_left U s0
  have key : s * (sqrt 3 * m) - 3 * s ^ 2 / (4 * κ) ≤ κ * m ^ 2 := by
    have e' : κ * m ^ 2 - (s * (sqrt 3 * m) - 3 * s ^ 2 / (4 * κ)) = (2 * κ * m - sqrt 3 * s) ^ 2 / (4 * κ) := by
      have := κ0.ne'
      field_simp
      linear_combination (-(s ^ 2)) * sq3
    have : 0 ≤ (2 * κ * m - sqrt 3 * s) ^ 2 / (4 * κ) := div_nonneg (sq_nonneg _) (by linarith)
    linarith
  have e6 : 3 * s ^ 2 / (4 * κ) = 3 * s ^ 2 * q / (4 * (1.326 - 0.74 * q)) := by
    have h6 : 1.326 - 0.74 * q ≠ 0 := by linarith
    have := q0.ne'
    have h7 : q * 0.74 - 1.326 ≠ 0 := by intro h; apply h6; linarith
    rw [hκ]; field_simp
  rw [← e6]; linarith

/-- `2 γ_a = J + (1 - X)(n - w)` -/
lemma r9p_two {a b w X M D ha2 γ J Js : ℝ} (hγ : γ = a - b + ha2 / 2) (hJ : J = Js + D)
    (eha : ha2 = 1 - a - (a - b) - M + D - (1 - X) * w) (hM : M = a - b + X * (1 - a) - Js) :
    2 * γ = J + (1 - X) * ((1 - a) - w) := by
  subst hγ hJ eha hM
  ring

/-- R9.4: the second channel for `q ≥ .30` -/
lemma r9p_hi_Eb {a q x e τ g w B P kk X J γ E hb2 M00 N : ℝ} (q3 : 0.30 ≤ q) (q46 : q ≤ 0.46)
    (x0 : 0 ≤ x) (x1 : x ≤ 1) (e0 : 0 ≤ e) (e1 : e ≤ 1 / 15) (τ0 : 0 < τ) (Tτ : r9Tx q x ≤ τ)
    (T0 : 0 ≤ r9Tx q x) (w0 : 0 ≤ w) (w1 : w ≤ 1) (hg : (q / (1.49 - q) - 0.68 * e) * (1 - w) ≤ g)
    (g1 : 0 ≤ g) (g2 : g ≤ 1) (hw' : w ≤ q ^ ((1 + x) / 2) * (τ - (1 - x) / 2 * (g * τ)))
    (kk0 : 0 ≤ kk) (qk : kk ≤ 1.99 - 1.365 * q + 1.64 * e) (hP : P = max (-hb2) 0)
    (hbn : -hb2 ≤ 2 / 3 + M00 + N * x - q / (1.49 - q) * (1 - w) - 1.85 * q * w
      + e * (-1 + 1.2 * q + 0.68 * (1 - w) + 1.12 * q * w))
    (hM00 : M00 = (sqrt (1/3) - sqrt (0.617 * q)) ^ 2) (hN : N = 0.334 - 0.375 * sqrt q - 0.20 * q)
    (eight : (1 + 1.5 * e) * (1.108 * (1 - x) + 1.326 * x + 0.177 * x * (1 - x)) - 0.461 * (1 - x) * P
      - 0.776 * (1 - x) * max (P - 0.54) 0 ≤ B)
    (X0 : 0 ≤ X) (X1 : X ≤ 1) (Xl : 1.85 * q - 1.12 * q * e ≤ X) (ha' : a ≤ 2 / 3)
    (hE : E = B * τ - kk * w - 2 * max (0.06 - γ) 0) (two : 2 * γ = J + (1 - X) * ((1 - a) - w))
    (Jsq : 2 * (1 / 3 * sqrt X) ≤ J) : r9L q x * r9Tx q x ≤ E := by
  have q0 : 0 < q := by linarith only [q3]
  have d149 : 0 < 1.49 - q := by linarith only [q46]
  have G00 : 0.25 ≤ q / (1.49 - q) := by rw [le_div_iff₀ d149]; linarith only [q3]
  have e24 : e * (-1 + 1.2 * q + 0.68 * (1 - w) + 1.12 * q * w) ≤ 0.24 * e := by
    have : -1 + 1.2 * q + 0.68 * (1 - w) + 1.12 * q * w ≤ 0.24 := by
      have := mul_le_mul_of_nonneg_right (show 1.12 * q ≤ 0.68 by linarith only [q46]) w0
      linarith only [this, q46]
    have := mul_le_mul_of_nonneg_left this e0
    linarith only [this]
  have P24 : P ≤ max (2/3 + M00 + N * x - q / (1.49 - q) * (1 - w) - 1.85 * q * w) 0 + 0.24 * e := by
    rw [hP]
    refine max_le ?_ (add_nonneg (le_max_right _ _) (by linarith only [e0]))
    have := le_max_left (2/3 + M00 + N * x - q / (1.49 - q) * (1 - w) - 1.85 * q * w) 0
    linarith only [this, hbn, e24]
  have P54 : P ≤ 0.54 := by
    rw [hP]
    refine max_le ?_ (by norm_num)
    have M022 := (r9p_M0 q3 q46).1
    rw [← hM00] at M022
    have N069 : N * x ≤ 0.069 := by
      have t := (r9p_sqrt_bds q3 q46).1
      have : N ≤ 0.069 := by rw [hN]; linarith only [t, q3]
      have := mul_le_mul_of_nonneg_right this x0
      linarith only [this, x1]
    have mm : 0.25 ≤ q / (1.49 - q) * (1 - w) + 1.85 * q * w := by
      have h1 := mul_le_mul_of_nonneg_right G00 (show 0 ≤ 1 - w by linarith only [w1])
      have h2 := mul_le_mul_of_nonneg_right (show 0.25 ≤ 1.85 * q by linarith only [q3]) w0
      linarith only [h1, h2]
    have e0' : e * (-1 + 1.2 * q + 0.68 * (1 - w) + 1.12 * q * w) ≤ 0.016 := by
      linarith only [e24, e1]
    linarith only [hbn, M022, N069, mm, e0']
  have m54 : max (P - 0.54) 0 = 0 := max_eq_right (by linarith only [P54])
  rw [m54, mul_zero, sub_zero] at eight
  rw [hM00, hN] at P24
  have nine := r9p_nine (q := q) (x := x) (e := e) (τ := τ) (g := g) (w := w) (B := B) (P := P)
    (k := kk) (T := r9Tx q x) q3 q46 x0 x1 e0 τ0 T0 Tτ (r9p_Tx_65 q0 q46 x0 x1)
    w0 w1 hg g1 g2 hw' kk0 qk P24 eight
  have g12 : 0.06 ≤ γ := by
    have j2 : -((1 - X) * (2/3)) ≤ (1 - X) * ((1 - a) - w) := by
      rw [← mul_neg]
      exact mul_le_mul_of_nonneg_left (by linarith only [ha', w1]) (by linarith only [X1])
    have X53 : 0.53 ≤ X := by
      have := mul_le_mul_of_nonneg_left e1 (show 0 ≤ 1.12 * q by linarith only [q3])
      linarith only [this, Xl, q3]
    have sX0 : 0.728 ≤ sqrt X := le_sqrt_of_sq_le (by norm_num; linarith only [X53])
    linarith only [two, Jsq, j2, sX0, X53]
  have m0 : max (0.06 - γ) 0 = 0 := max_eq_right (by linarith only [g12])
  rw [hE, m0, mul_zero, sub_zero]
  exact nine

/-- R9.4: the weight gain -/
lemma r9p_hi_gain {a b q X J D A : ℝ} (q0 : 0 < q) (d0 : 0 < a - b) (n0 : 0 < 1 - a)
    (dn0 : 0 ≤ (a - b) - (1 - a)) (d2 : a - b ≤ 2 * (1 - a)) (X53 : 0.53 ≤ X) (A1 : A ≤ 1.5)
    (Jsam : 2 * (sqrt ((a - b) * (1 - a)) * sqrt X) ≤ J) (Jp : 0 < J)
    (eD : D = 0.6 * q * (a - b - (1 - a))) :
    0.30 * q * ((a - b) - (1 - a)) ≤ 0.74 * D - A * D ^ 2 / (2 * q * J) := by
  have X0 : 0 ≤ X := by linarith only [X53]
  have sX0 : 0.728 ≤ sqrt X := le_sqrt_of_sq_le (by norm_num; linarith only [X53])
  have t1 : 2 * sqrt X * ((a - b) - (1 - a)) ≤ 0.7072 * J := by
    have hd := sq_sqrt d0.le
    have hn := sq_sqrt n0.le
    have es : sqrt ((a - b) * (1 - a)) = sqrt (a - b) * sqrt (1 - a) := sqrt_mul d0.le _
    have s1 : sqrt (1 - a) ≤ sqrt (a - b) := sqrt_le_sqrt (by linarith only [dn0])
    have s2 : sqrt (a - b) ≤ 1.41422 * sqrt (1 - a) := by
      rw [show (1.41422:ℝ) * sqrt (1 - a) = sqrt (1.41422 ^ 2 * (1 - a)) by
        rw [sqrt_mul (by norm_num), sqrt_sq (by norm_num)]]
      exact sqrt_le_sqrt (by linarith only [d2, n0])
    have key : (a - b) - (1 - a) ≤ 0.7072 * (sqrt (a - b) * sqrt (1 - a)) := by
      have p := mul_nonneg (show 0 ≤ 1.41422 * sqrt (1 - a) - sqrt (a - b) by linarith only [s2])
        (show 0 ≤ sqrt (a - b) + 0.70711 * sqrt (1 - a) by
          have := sqrt_nonneg (a - b)
          have := sqrt_nonneg (1 - a)
          positivity)
      have := mul_nonneg (sqrt_nonneg (a - b)) (sqrt_nonneg (1 - a))
      have nn := mul_le_mul_of_nonneg_right (sqrt_le_sqrt (show 1 - a ≤ a - b by linarith)) (sqrt_nonneg (1 - a))
      nlinarith only [p, this, hd, hn, nn]
    have := mul_le_mul_of_nonneg_left key (show 0 ≤ 2 * sqrt X by linarith only [sX0])
    have Jd : 2 * (sqrt (a - b) * sqrt (1 - a) * sqrt X) ≤ J := by rw [es] at Jsam; linarith only [Jsam]
    linarith only [this, Jd]
  have t3 : (a - b) - (1 - a) ≤ 0.486 * J := by
    have := mul_le_mul_of_nonneg_right sX0 dn0
    linarith only [this, t1, Jp]
  have t4 : A * D ^ 2 / (2 * q * J) ≤ 0.14 * q * ((a - b) - (1 - a)) := by
    rw [div_le_iff₀ (mul_pos (mul_pos two_pos q0) Jp), eD]
    have h1 := mul_le_mul A1 t3 dn0 (by norm_num)
    have h2 := mul_le_mul_of_nonneg_left h1 (show 0 ≤ 0.36 * q ^ 2 * ((a - b) - (1 - a)) by
      exact mul_nonneg (by positivity) dn0)
    have h3 : 0 ≤ q ^ 2 * J * ((a - b) - (1 - a)) := mul_nonneg (mul_nonneg (sq_nonneg _) Jp.le) dn0
    nlinarith only [h2, h3]
  have e74 : 0.74 * D = 0.444 * q * ((a - b) - (1 - a)) := by rw [eD]; ring
  have := mul_nonneg q0.le dn0
  linarith only [t4, e74, this]

/-- R9.5: (11), (12) -/
lemma r9p_hi_main {a b q x e X M A D J F k ell E : ℝ} (q3 : 0.30 ≤ q) (q46 : q ≤ 0.46) (x0 : 0 ≤ x)
    (x1 : x ≤ 1) (e0 : 0 ≤ e) (e1 : e ≤ 1 / 15) (X0 : 0 ≤ X) (Xu : X ≤ 1.886 * q - 1.13 * q * e)
    (A0 : 1.326 ≤ A) (d3 : 3 * (a - b) = (1 + x) * (1 - 1.5 * e)) (n3 : 3 * (1 - a) = 1 + 3 * e)
    (M3 : (sqrt (a - b) - sqrt (1 - a) * (1 + X) / 2) ^ 2 ≤ M) (z2 : 1 / 2 ≤ (a - b) / a)
    (dn : a - b - (1 - a) = x / 3 - (1 + (a - b) / a) * e)
    (gain : 0.30 * q * ((a - b) - (1 - a)) ≤ 0.74 * D - A * D ^ 2 / (2 * q * J))
    (kn : 5 / 12 + 1.625 * e ≤ k * (1 - a))
    (ellv : ell ≤ min (0.505 + 0.25 * x) (0.54 + 0.14 * x) - 0.42 * ((a - b) / a) * e)
    (Eb : r9L q x * r9Tx q x ≤ E)
    (hF : F = (A / q - 0.74) * M + (0.74 * D - A * D ^ 2 / (2 * q * J)) - 0.74 * (a - b - (1 - a))
      + k * (1 - a) - ell + E) : 0 < F := by
  have q0 : 0 < q := by linarith only [q3]
  have sq := r9p_sqM (a := a) (q := q) (x := x) (z := 0) (e := e) (M := M) (A := A) (X := X)
    (s := 0.42 + 0.40 * x) q0 q46 x0 x1 e0 e1 (by linarith only [x0]) X0 Xu A0 d3 n3 M3
  have chord : 3 * q / (4 * (1.326 - 0.74 * q)) ≤ 0.92 * q - 0.072 := by
    rw [div_le_iff₀ (by linarith only [q46])]
    nlinarith only [mul_nonneg (show 0 ≤ q - 0.30 by linarith only [q3]) (show 0 ≤ 0.46 - q by linarith only [q46]),
      q3, q46]
  have c2 := mul_le_mul_of_nonneg_left chord (sq_nonneg (0.42 + 0.40 * x))
  have c3 : 3 * (0.42 + 0.40 * x) ^ 2 * q / (4 * (1.326 - 0.74 * q))
      = (0.42 + 0.40 * x) ^ 2 * (3 * q / (4 * (1.326 - 0.74 * q))) := by ring
  rw [c3] at sq
  have twelve := r9p_twelve q3 q46 x0 x1
  have eb : 0 ≤ (1.625 + (0.74 - 0.30 * q) * (1 + (a - b) / a) - (0.42 + 0.40 * x) * 2.53) * e := by
    refine mul_nonneg ?_ e0
    have := mul_le_mul_of_nonneg_left (show 3/2 ≤ 1 + (a - b) / a by linarith only [z2])
      (show 0 ≤ 0.74 - 0.30 * q by linarith only [q46])
    linarith only [this, q46, x1]
  have z42 : 0 ≤ 0.42 * ((a - b) / a) * e := mul_nonneg (mul_nonneg (by norm_num) (by linarith only [z2])) e0
  have edn : 0.74 * ((a - b) - (1 - a)) - 0.30 * q * ((a - b) - (1 - a))
      = (0.74 - 0.30 * q) * (x / 3) - (0.74 - 0.30 * q) * (1 + (a - b) / a) * e := by
    rw [dn]; ring
  rw [hF]
  linarith only [sq, c2, twelve, eb, z42, edn, gain, kn, ellv, Eb]

/-! R9.4 and R9.5 -/
set_option maxHeartbeats 400000 in
lemma r9p_hi {a b q τ u w x e v X Js M D ha2 hb2 ell k A B J γ E F P M00 N : ℝ}
    (ha : 0.6 ≤ a)
    (ha' : a ≤ 2 / 3)
    (b0 : 0 < b)
    (hb : b ≤ 2 * a - 1)
    (q0 : 0 < q)
    (qZ : q ≤ r6Z a)
    (τ0 : 0 < τ)
    (w0 : 0 < w)
    (wu : w ≤ u)
    (u1 : u < 1)
    (hT1 : r9T1 a b q ≤ τ)
    (hg2 : r9T0 a b q * (1 - w) ^ (1 + 3 * (a - b)) ≤ (1 - u) * τ)
    (hw : w ≤ q ^ ((a - b) / a) * (τ - (1 - (a - b) / a) * ((1 - u) * τ)))
    (hmom : q / (3.2 ^ (1 - a) - q) * (1 - w) ≤ 1 - u)
    (q46 : q ≤ 0.46)
    (a0 : 0 < a)
    (n0 : 0 < 1 - a)
    (d0 : 0 < a - b)
    (w1 : w ≤ 1)
    (G0 : 0 < Gamma (2 - a))
    (Gl : 0.884 ≤ Gamma (2 - a))
    (Gu : Gamma (2 - a) ≤ 0.90)
    (r0 : 0 < r9r a b q)
    (r1 : r9r a b q ≤ 1)
    (D0 : 0 ≤ r9D a b q)
    (D1 : r9D a b q ≤ a - b - (1 - a))
    (hx : x = 2 * ((a - b) / a) - 1)
    (he : e = 2 / 3 - a)
    (e0 : 0 ≤ e)
    (e1 : e ≤ 1 / 15)
    (z1 : (a - b) / a ≤ 1)
    (z2 : 1 / 2 ≤ (a - b) / a)
    (za : (a - b) / a * a = a - b)
    (x0 : 0 ≤ x)
    (x1 : x ≤ 1)
    (hv : v = 3 * (a - b) - 1)
    (v0 : 0 ≤ v)
    (xv : x - v = 3 * ((a - b) / a) * e)
    (vx : v ≤ x)
    (Tτ : r9Tx q x ≤ τ)
    (T0 : 0 ≤ r9Tx q x)
    (dn : a - b - (1 - a) = x / 3 - (1 + (a - b) / a) * e)
    (ez : (a - b) / a = (1 + x) / 2)
    (d3 : 3 * (a - b) = (1 + x) * (1 - 1.5 * e))
    (n3 : 3 * (1 - a) = 1 + 3 * e)
    (X0 : 0 ≤ X)
    (X1 : X ≤ 0.87)
    (eS : r9S a q = X * (1 - a))
    (Xl : 1.85 * q - 1.12 * q * (2 / 3 - a) ≤ X)
    (eX : X = (1 + a) * q / Gamma (2 - a))
    (Xu : X ≤ 1.886 * q - 1.13 * q * (2 / 3 - a))
    (X177 : 1.77 * q ≤ X)
    (hXdef : X = r9X a q)
    (Js0 : 0 < Js)
    (J1 : 0.6 * (1 - a) * (1 + X / 2) ≤ Js)
    (Js606 : √((a - b) * (1 - a)) * (0.606 + X) ≤ Js)
    (Jsam : 2 * (√((a - b) * (1 - a)) * √X) ≤ Js)
    (hJs : Js = r9Js a b q)
    (M0 : 0 ≤ M)
    (DM : r9D a b q - M ≤ 0.1)
    (Ma : M + a ≤ 1.06)
    (M3 : (√(a - b) - √(1 - a) * (1 + X) / 2) ^ 2 ≤ M)
    (eM : a - b + X * (1 - a) - ((a - b) * (√((1 - a) / (a - b)) * rexp ((X - 1) / 2)) + X * (1 - a) / (√((1 - a) / (a - b)) * rexp ((X - 1) / 2))) = M)
    (hM : M = a - b + r9S a q - Js)
    (hD : D = r9D2 a b q)
    (eD : D = 0.6 * q * (a - b - (1 - a)))
    (hha : ha2 = r9W2 a b q w + (1 - a - w))
    (hhb : hb2 = r9W2 a b q w + (1 - b - u))
    (eW : r9W2 a b q w = -(a - b) - M + D + X * w)
    (eha : ha2 = 1 - a - (a - b) - M + D - (1 - X) * w)
    (ehb : hb2 = -a + (1 - u) - M + D + X * w)
    (hell : ell = min (0.505 + 0.25 * v) (0.54 + 0.14 * v))
    (ell' : r9l (a - b) = ell)
    (ku : k ≤ 1.25 + 1.25 * (2 / 3 - a))
    (hk : k = (1 + a) / (2 * a))
    (hA : A = Gamma (2 - a) / a)
    (A0 : 1.326 ≤ A)
    (A1 : A ≤ 1.5)
    (hB : B = Gamma (2 - a) / a * (1 - b ^ 2 - b * r9Lb (hb2 / 2)) / Gamma (2 - b))
    (hJ : J = Js + D)
    (Jp : 0 < J)
    (hγ : γ = a - b + ha2 / 2)
    (hE : E = B * τ - (k + 0.74 * (1 - X)) * w - 2 * max (6e-2 - γ) 0)
    (hF : F = (A / q - 0.74) * M + (0.74 * D - A * D ^ 2 / (2 * q * J)) - 0.74 * (a - b - (1 - a)) + k * (1 - a) - ell + E)
    (kn : 5 / 12 + 1.625 * e ≤ k * (1 - a))
    (ellv : ell ≤ min (0.505 + 0.25 * x) (0.54 + 0.14 * x) - 0.42 * ((a - b) / a) * e)
    (dn0 : 0 ≤ a - b - (1 - a))
    (qk : k + 0.74 * (1 - X) ≤ 1.99 - 1.365 * q + 1.64 * e)
    (kk0 : 0 ≤ k + 0.74 * (1 - X))
    (hP : P = max (-hb2) 0)
    (P0 : 0 ≤ P)
    (u0 : 0 < u)
    (Xw0 : 0 ≤ X * w)
    (P106 : P ≤ 1.06)
    (Lb : r9Lb (hb2 / 2) = 0.38 + 0.95 * P + 1.60 * max (P - 0.54) 0)
    (eight : (1 + 1.5 * e) * (1.108 * (1 - x) + 1.326 * x + 0.177 * x * (1 - x)) - 0.461 * (1 - x) * P - 0.776 * (1 - x) * max (P - 0.54) 0 ≤ B)
    (hM00 : M00 = (√(1 / 3) - √(0.617 * q)) ^ 2)
    (hN : N = 0.334 - 0.375 * √q - 0.20 * q)
    (seven : M - D ≤ M00 + N * x + 1.2 * q * e)
    (g1 : 0 ≤ 1 - u)
    (g2 : 1 - u ≤ 1)
    (hw' : w ≤ q ^ ((1 + x) / 2) * (τ - (1 - x) / 2 * ((1 - u) * τ)))
    (d149 : 0 < 1.49 - q)
    (hbneg : ∀ (K : ℝ), (q / (1.49 - q) - K * e) * (1 - w) ≤ 1 - u → -hb2 ≤ 2 / 3 + M00 + N * x - q / (1.49 - q) * (1 - w) - 1.85 * q * w + e * (-1 + 1.2 * q + K * (1 - w) + 1.12 * q * w))
    (q3 : 0.30 ≤ q) : 0 < F := by
  have hg := r9p_g0 (K := 0.68) ha ha' q0 q46 w1 hmom (by
    nlinarith only [q46, q3, mul_nonneg (show 0 ≤ q - 0.30 by linarith only [q3]) (show 0 ≤ 0.46 - q by linarith only [q46])])
  rw [← he] at hg
  have hbn := hbneg 0.68 hg
  have Xl' : 1.85 * q - 1.12 * q * e ≤ X := by rw [he]; exact Xl
  have Xu' : X ≤ 1.886 * q - 1.13 * q * e := by rw [he]; exact Xu
  have X53 : 0.53 ≤ X := by
    have := mul_le_mul_of_nonneg_left e1 (show 0 ≤ 1.12 * q by linarith only [q3])
    linarith only [this, Xl', q3]
  have two : 2 * γ = J + (1 - X) * ((1 - a) - w) := by
    exact r9p_two hγ hJ eha (by rw [hM, eS])
  have D00 : 0 ≤ D := by rw [eD]; exact mul_nonneg (by linarith only [q0]) dn0
  have JsamJ : 2 * (sqrt ((a - b) * (1 - a)) * sqrt X) ≤ J := by rw [hJ]; linarith only [Jsam, D00]
  have dn19 : 1/3 ≤ sqrt ((a - b) * (1 - a)) := by
    refine le_sqrt_of_sq_le ?_
    have := mul_le_mul (show 1/3 ≤ a - b by linarith only [dn0, d3, x0, ha, hb, b0, ha'])
      (show 1/3 ≤ 1 - a by linarith only [ha']) (by norm_num) d0.le
    norm_num at this ⊢; linarith only [this]
  have Jsq : 2 * (1/3 * sqrt X) ≤ J := by
    have := mul_le_mul_of_nonneg_right dn19 (sqrt_nonneg X)
    linarith only [this, JsamJ]
  have Eb := r9p_hi_Eb (a := a) (g := 1 - u) (kk := k + 0.74 * (1 - X)) (E := E) (hb2 := hb2) q3 q46 x0 x1 e0 e1
    τ0 Tτ T0 w0.le w1 hg g1 g2 hw' kk0 qk hP hbn hM00 hN eight X0 (by linarith only [X1]) Xl' ha' hE two Jsq
  have gain := r9p_hi_gain (a := a) (b := b) (q := q) (X := X) (J := J) (D := D) (A := A) q0 d0 n0 dn0
    (by linarith only [ha', b0]) X53 A1 JsamJ Jp eD
  exact r9p_hi_main q3 q46 x0 x1 e0 e1 X0 Xu' A0 d3 n3 M3 z2 dn gain kn ellv Eb hF

end
end Smol1
