import Pos.LeftLimit19
/-! The pointwise inequalities (5) and the positivity of the entropy bracket. -/
open MeasureTheory Set Filter Topology Real Bio.smoluchowski_self_similar_uniqueness
namespace Smol1
noncomputable section

lemma log_up {z : ℝ} (z1 : 1 ≤ z) : 2 * z * log z ≤ z ^ 2 - 1 := by
  have z0 : 0 < z := by linarith
  have h := self_le_sinh_iff.2 (log_nonneg z1)
  rw [sinh_eq, exp_neg, exp_log z0] at h
  have := mul_le_mul_of_nonneg_left h z0.le
  have e : z * ((z - z⁻¹) / 2) = (z ^ 2 - 1) / 2 := by field_simp
  linarith
lemma log_dn {z : ℝ} (z0 : 0 < z) (z1 : z ≤ 1) : (1 + z) * log z ≤ 2 * (z - 1) := by
  have h := le_log_one_add_of_nonneg (sub_nonneg.2 ((one_le_inv₀ z0).2 z1))
  rw [add_sub_cancel, log_inv, div_le_iff₀ (by linarith [(one_le_inv₀ z0).2 z1])] at h
  have := mul_le_mul_of_nonneg_left h z0.le
  have e : z * z⁻¹ = 1 := mul_inv_cancel₀ z0.ne'
  have l : z * (-log z * (z⁻¹ - 1 + 2)) = -((1 + z) * log z) := by linear_combination (-log z) * e
  have r : z * (2 * (z⁻¹ - 1)) = 2 * (1 - z) := by linear_combination 2 * e
  linarith
lemma Le_low {y : ℝ} (y0 : 0 < y) (y1 : y ≤ 1) : (1 - y) ^ 2 / 2 ≤ Le y := by
  have h := mul_le_mul_of_nonneg_left (log_up ((one_le_inv₀ y0).2 y1)) (sq_nonneg y)
  have e : y * y⁻¹ = 1 := mul_inv_cancel₀ y0.ne'
  rw [log_inv, show y ^ 2 * (2 * y⁻¹ * -log y) = -(2 * y * log y) by linear_combination (-2 * y * log y) * e,
    show y ^ 2 * (y⁻¹ ^ 2 - 1) = 1 - y ^ 2 by linear_combination (y * y⁻¹ + 1) * e] at h
  unfold Le; linarith
lemma Le_mid {z : ℝ} (z0 : 0 < z) (z1 : z ≤ 1) : Le z ≤ 0.7 * Ld z + 0.031 := by
  have w0 := sqrt_pos.2 z0
  have w1 : √z ≤ 1 := sqrt_le_one.2 z1
  have h := log_dn w0 w1
  have e : √z ^ 2 = z := sq_sqrt z0.le
  unfold Le Ld
  rw [← e, log_pow]
  generalize √z = w at *
  have k := mul_le_mul_of_nonneg_left h (show 0 ≤ 1.4 + 2 * w ^ 2 by positivity)
  have p : 0 ≤ -2.3 * w ^ 3 + 5.7 * w ^ 2 - 4.469 * w + 1.131 := by
    nlinarith only [mul_nonneg (sq_nonneg (w - 0.64)) (show 0 ≤ 2.756 - 2.3 * w by linarith), w0]
  refine le_of_mul_le_mul_left ?_ (show 0 < 1 + w by positivity)
  push_cast
  linarith only [k, p]

/-- `q` in terms of the powers of `x` and `1 - x` -/
lemma Lq_eq (q : ℝ × ℝ) {x : ℝ} (x0 : 0 < x) (x1 : x < 1) :
    Lq q x * (x ^ q.2 * (1 - x) ^ q.1 + x ^ q.1 * (1 - x) ^ q.2) =
      (1 - x) * (1 + x) ^ (q.1 + q.2) * (x ^ q.1 + x ^ q.2) * ((1 - x) ^ q.1 * (1 - x) ^ q.2) := by
  have r0 := sub_pos.2 x1
  unfold Lq LN Lk
  simp only [rpow_sub x0, rpow_sub r0, rpow_neg_one]
  have := rpow_pos_of_pos x0 q.1
  have := rpow_pos_of_pos x0 q.2
  have := rpow_pos_of_pos r0 q.1
  have := rpow_pos_of_pos r0 q.2
  generalize (1 + x) ^ (q.1 + q.2) = W
  generalize x ^ q.1 = A at *
  generalize x ^ q.2 = B at *
  generalize (1 - x) ^ q.1 = P at *
  generalize (1 - x) ^ q.2 = S at *
  generalize 1 - x = r at *
  rw [div_mul_eq_mul_div, div_eq_iff (by positivity)]
  field_simp
  ring

lemma Lq_low {q : ℝ × ℝ} (h : 0 < q.2 ∧ q.2 ≤ q.1 ∧ q.1 + q.2 < 1) {u : ℝ} (u0 : 0 < u) (u1 : u < 1) :
    2 * u ^ 2 / (1 + u) ≤ 1 - Lq q u := by
  obtain ⟨b0, ba, s⟩ := h
  have E := Lq_eq q u0 u1
  have A0 := rpow_pos_of_pos u0 q.1
  have B0 := rpow_pos_of_pos u0 q.2
  have P0 := rpow_pos_of_pos (sub_pos.2 u1) q.1
  have S0 := rpow_pos_of_pos (sub_pos.2 u1) q.2
  have pw : ∀ i : ℝ, 0 ≤ i → i ≤ 1 → (1 - u) ^ i * (1 + i * u) ≤ 1 := fun i i0 i1 => by
    have := rpow_one_add_le_one_add_mul_self (show -1 ≤ -u by linarith) i0 i1
    rw [← sub_eq_add_neg] at this
    nlinarith only [mul_le_mul_of_nonneg_right this (show 0 ≤ 1 + i * u by positivity), sq_nonneg (i * u)]
  have hP := pw q.1 (by linarith) (by linarith)
  have hS := pw q.2 b0.le (by linarith)
  have hW := rpow_one_add_le_one_add_mul_self (show -1 ≤ u by linarith) (show 0 ≤ q.1 + q.2 by linarith) s.le
  have AB : u * u ^ q.2 ≤ u ^ q.1 := by
    have := rpow_le_rpow_of_exponent_ge u0 u1.le (show q.1 ≤ 1 + q.2 by linarith)
    rwa [rpow_add u0, rpow_one] at this
  generalize (1 + u) ^ (q.1 + q.2) = W at *
  generalize u ^ q.1 = A at *
  generalize u ^ q.2 = B at *
  generalize (1 - u) ^ q.1 = P at *
  generalize (1 - u) ^ q.2 = S at *
  generalize q.1 = a at *
  generalize q.2 = b at *
  have key : (1 + (a + b) * u) * (1 + u) * (A + B) ≤ (1 + 2 * u) * (B * (1 + b * u) + A * (1 + a * u)) := by
    have k1 := mul_le_mul_of_nonneg_left AB (sub_nonneg.2 ba)
    have k2 : 0 ≤ u * ((1 - a) * (A + B) + u * (a - b) * A + ((a - b) * A - (a - b) * (u * B))) := by
      have e1 : 0 ≤ 1 - a := by linarith
      have e2 : 0 ≤ a - b := by linarith
      exact mul_nonneg u0.le (add_nonneg (add_nonneg (by positivity) (by positivity)) (sub_nonneg.2 k1))
    linarith only [k2]
  have D0 : 0 < B * P + A * S := by positivity
  rw [div_le_iff₀ (by positivity)]
  refine le_of_mul_le_mul_right ?_ D0
  have k3 := mul_le_mul_of_nonneg_left hS (mul_pos B0 P0).le
  have k4 := mul_le_mul_of_nonneg_left hP (mul_pos A0 S0).le
  have k5 := mul_le_mul_of_nonneg_left key (mul_pos P0 S0).le
  have k6 := mul_le_mul_of_nonneg_left hW (show 0 ≤ (1 + u) * (A + B) * (P * S) by positivity)
  have k7 : (1 + u) * (W * (A + B) * (P * S)) ≤ (1 + 2 * u) * (B * P + A * S) := by
    have := mul_le_mul_of_nonneg_left (add_le_add k3 k4) (show 0 ≤ 1 + 2 * u by positivity)
    linarith only [this, k5, k6]
  have k8 := mul_le_mul_of_nonneg_left k7 (sub_pos.2 u1).le
  linear_combination k8 + (1 + u) * E

lemma Lq_high {q : ℝ × ℝ} (h : 0 < q.2 ∧ q.2 ≤ q.1 ∧ q.1 + q.2 < 1) {u c X : ℝ} (u0 : 0 < u) (u1 : u < 1)
    (c0 : 0 < c) (c1 : c ≤ 1) (X0 : 0 < X) (H : c ^ 4 * (2 - u) ^ 8 * u ^ 2 ≤ 16 * X * (1 - u) ^ 2) :
    c * Lq q (1 - u) ≤ u * X ^ ((q.1 + q.2) / 4) := by
  obtain ⟨b0, ba, s⟩ := h
  have l0 : 0 < q.1 + q.2 := by linarith
  have E := Lq_eq q (sub_pos.2 u1) (sub_lt_self 1 u0)
  have Q0 : 0 ≤ Lq q (1 - u) := Lq_nn (by linarith) (by linarith)
  rw [sub_sub_cancel] at E
  have r0 := sub_pos.2 u1
  have r1 : 1 - u ≤ 1 := by linarith
  set r := 1 - u with hr
  rw [show 2 - u = 1 + r by rw [hr]; ring] at H
  have A0 := rpow_pos_of_pos r0 q.1
  have B0 := rpow_pos_of_pos r0 q.2
  have P0 := rpow_pos_of_pos u0 q.1
  have S0 := rpow_pos_of_pos u0 q.2
  have A1 := rpow_le_one r0.le r1 (show 0 ≤ q.1 by linarith)
  have B1 := rpow_le_one r0.le r1 b0.le
  have V := (concaveOn_rpow l0.le s.le).2 (show (1:ℝ) ∈ Ici 0 from mem_Ici.2 zero_le_one) (show r ∈ Ici 0 from mem_Ici.2 r0.le)
    (show (0:ℝ) ≤ 1/2 by norm_num) (show (0:ℝ) ≤ 1/2 by norm_num) (by norm_num)
  simp only [smul_eq_mul, one_rpow] at V
  have AB := rpow_add r0 q.1 q.2
  have PS := rpow_add u0 q.1 q.2
  set v := 1/2 * 1 + 1/2 * r with hv
  have v0 : 0 < v := by positivity
  set Y := (1 + r) * (1 + r) * (v * v) * u / r with hY
  have Y0 : 0 < Y := by positivity
  have sq : Lq q r ^ 2 ≤ u ^ 2 * Y ^ (q.1 + q.2) := by
    rw [hY, div_rpow (by positivity) r0.le, mul_rpow (by positivity) u0.le, mul_rpow (by positivity) (by positivity),
      mul_rpow (by positivity) (by positivity), mul_rpow v0.le v0.le, AB, PS]
    rw [AB] at V
    have V0 := rpow_pos_of_pos v0 (q.1 + q.2)
    have W0 := rpow_pos_of_pos (show 0 < 1 + r by positivity) (q.1 + q.2)
    generalize v ^ (q.1 + q.2) = v' at *
    generalize (1 + r) ^ (q.1 + q.2) = W at *
    generalize r ^ q.1 = A at *
    generalize r ^ q.2 = B at *
    generalize u ^ q.1 = P at *
    generalize u ^ q.2 = S at *
    have V' : A + B ≤ 2 * v' := by nlinarith only [V, mul_nonneg (sub_nonneg.2 A1) (sub_nonneg.2 B1)]
    rw [mul_div_assoc', le_div_iff₀ (by positivity)]
    refine le_of_mul_le_mul_right ?_ (show 0 < 4 * (P * S) by positivity)
    have k1 := mul_le_mul_of_nonneg_left (show 4 * (A * B * (P * S)) ≤ (B * P + A * S) ^ 2 by
      nlinarith only [sq_nonneg (B * P - A * S)]) (sq_nonneg (Lq q r))
    rw [← mul_pow, E] at k1
    have k2 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) V' 2) (sq_nonneg (u * W * (P * S)))
    linarith only [k1, k2]
  have cY : c ^ 4 * Y ^ 2 ≤ X := by
    rw [hY, div_pow, mul_div_assoc', div_le_iff₀ (by positivity)]
    have : ((1 + r) * (1 + r) * (v * v) * u) ^ 2 = (1 + r) ^ 8 * u ^ 2 / 16 := by rw [hv]; ring
    rw [this]; linarith only [H]
  have X4 : (X ^ ((q.1 + q.2) / 4)) ^ 4 = X ^ (q.1 + q.2) := by
    rw [← rpow_natCast, ← rpow_mul X0.le]; congr 1; push_cast; ring
  refine le_of_pow_le_pow_left₀ four_ne_zero (by positivity) ?_
  rw [mul_pow, mul_pow, X4]
  have c4 : c ^ 4 ≤ (c ^ 4) ^ (q.1 + q.2) := by
    simpa using rpow_le_rpow_of_exponent_ge (pow_pos c0 4) (pow_le_one₀ c0.le c1) s.le
  have k1 := rpow_le_rpow (by positivity) cY l0.le
  rw [mul_rpow (by positivity) (by positivity), pow_two, mul_rpow Y0.le Y0.le] at k1
  have k2 := pow_le_pow_left₀ (sq_nonneg _) sq 2
  have YY := rpow_pos_of_pos Y0 (q.1 + q.2)
  calc c ^ 4 * Lq q r ^ 4 = c ^ 4 * (Lq q r ^ 2) ^ 2 := by ring
    _ ≤ (c ^ 4) ^ (q.1 + q.2) * (u ^ 2 * Y ^ (q.1 + q.2)) ^ 2 := mul_le_mul c4 k2 (by positivity) (by positivity)
    _ = u ^ 4 * ((c ^ 4) ^ (q.1 + q.2) * (Y ^ (q.1 + q.2) * Y ^ (q.1 + q.2))) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left k1 (by positivity)

/-- the four bounds (5) for `Q = q(1-u)` -/
lemma L5 {q : ℝ × ℝ} (h : 0 < q.2 ∧ q.2 ≤ q.1 ∧ q.1 + q.2 < 1) {u : ℝ} (u0 : 0 < u) (u1 : u < 1/2) :
    Lq q (1 - u) ≤ 5 * u / 4 ∧ Lq q (1 - u) ≤ u ^ (1 + (q.1 + q.2) / 4) / (1 - u) ^ (1 + (q.1 + q.2) / 4) ∧
    0.7 * Lq q (1 - u) ≤ u ^ (1 + (q.1 + q.2) / 4) ∧ (u ≤ 1/20 → Lq q (1 - u) ≤ u ^ (1 + (q.1 + q.2) / 4)) := by
  have r0 : 0 < 1 - u := by linarith
  have cub : (2 - u) ^ 4 * u ≤ 3 := by
    have : 0 ≤ (2/5 - u) ^ 2 * ((1 - u) ^ 3 + 21/5 * (1 - u) ^ 2 + 167/25 * (1 - u) + 563/125) := by positivity
    nlinarith only [this]
  have sq : ((2 - u) ^ 4 * u) ^ 2 ≤ 3 * ((2 - u) ^ 4 * u) := by nlinarith only [cub, show 0 ≤ (2 - u) ^ 4 * u by positivity]
  rw [rpow_add u0, rpow_one]
  refine ⟨?_, ?_, ?_, fun c => ?_⟩
  · have := Lq_high h (c := 4/5) (X := 1) u0 (by linarith) (by norm_num) (by norm_num) one_pos (by nlinarith only [sq, cub, u1])
    rw [one_rpow] at this; linarith
  · rw [rpow_add r0, rpow_one, mul_div_mul_comm, ← div_rpow u0.le r0.le, div_mul_eq_mul_div, le_div_iff₀ r0, mul_comm (Lq _ _)]
    refine Lq_high h u0 (by linarith) r0 (by linarith) (div_pos u0 r0) ?_
    have e : 16 * (u / (1 - u)) * (1 - u) ^ 2 = 16 * u * (1 - u) := by field_simp
    have k1 : (1 - u) ^ 3 * (1 + u) ^ 3 ≤ 1 := by
      rw [← mul_pow]; exact pow_le_one₀ (by positivity) (by nlinarith only [sq_nonneg u])
    have k2 : (2 - u) ^ 8 * (1 + u / 2) ^ 8 ≤ 256 := by
      rw [← mul_pow]
      exact (pow_le_pow_left₀ (mul_nonneg (by linarith) (by linarith)) (show (2 - u) * (1 + u / 2) ≤ 2 by nlinarith only [sq_nonneg u]) 8).trans_eq (by norm_num)
    have k3 : 16 * u ≤ (1 + u) ^ 3 * (1 + u / 2) ^ 8 := by
      have a1 : 1 + 3 * u + 3 * u ^ 2 ≤ (1 + u) ^ 3 := by nlinarith only [pow_pos u0 3]
      have a2 : 1 + 4 * u + 7 * u ^ 2 ≤ (1 + u / 2) ^ 8 := by
        have : 0 ≤ 7 * u ^ 3 + 35/8 * u ^ 4 + 7/4 * u ^ 5 + 7/16 * u ^ 6 + u ^ 7 / 16 + u ^ 8 / 256 := by positivity
        linarith only [this]
      refine le_trans ?_ (mul_le_mul a1 a2 (by positivity) (by positivity))
      nlinarith only [sq_nonneg (u - 9/44), pow_pos u0 3, pow_pos u0 4]
    have k4 : (1 - u) ^ 3 * (2 - u) ^ 8 * u ≤ 16 := by
      have t := mul_le_mul k1 k2 (by positivity) zero_le_one
      have g : 0 ≤ (1 - u) ^ 3 * (2 - u) ^ 8 := by positivity
      linarith only [mul_le_mul_of_nonneg_left k3 g, t]
    rw [e]
    linarith only [mul_le_mul_of_nonneg_left k4 (mul_pos u0 r0).le]
  · refine Lq_high h u0 (by linarith) (by norm_num) (by norm_num) u0 ?_
    have : 0 ≤ 16 * (1 - u) ^ 2 - 0.7203 * (2 - u) ^ 4 := by
      have : (0.8488 * (2 - u) ^ 2) ^ 2 ≤ (4 * (1 - u)) ^ 2 := pow_le_pow_left₀ (by positivity) (by nlinarith only [u0, u1]) 2
      nlinarith only [this, sq_nonneg ((2 - u) ^ 2)]
    have a := mul_le_mul_of_nonneg_left cub (show 0 ≤ 0.2401 * (2 - u) ^ 4 by positivity)
    have b : 0.2401 * (2 - u) ^ 8 * u ≤ 16 * (1 - u) ^ 2 := by linarith only [a, this]
    linarith only [mul_le_mul_of_nonneg_left b u0.le]
  · have := Lq_high h (c := 1) u0 (by linarith) one_pos le_rfl u0 ?_
    · rwa [one_mul] at this
    have a : (2 - u) ^ 8 ≤ 2 ^ 8 := pow_le_pow_left₀ (by linarith) (by linarith) 8
    have b : (19/20 : ℝ) ^ 2 ≤ (1 - u) ^ 2 := pow_le_pow_left₀ (by norm_num) (by linarith) 2
    have d : (2 - u) ^ 8 * u ≤ 2 ^ 8 * (1/20) := mul_le_mul a c u0.le (by norm_num)
    have : (2 - u) ^ 8 * u ≤ 16 * (1 - u) ^ 2 := by linarith only [b, d]
    linarith only [mul_le_mul_of_nonneg_left this u0.le]

lemma left_entropy {q : ℝ × ℝ} (h : 0 < q.2 ∧ q.2 ≤ q.1 ∧ q.1 + q.2 < 1) {u y z : ℝ} (u0 : 0 < u) (u1 : u < 1/2)
    (z0 : 0 < z) (y1 : u ^ (1 + (q.1 + q.2) / 4) ≤ y)
    (y2 : u ^ (1 + (q.1 + q.2) / 4) * (z / (1 - u) ^ (1 + (q.1 + q.2) / 4)) ≤ y) :
    0.02 * (1 - Lq q u) * Le y ≤ Lbrk q u y z := by
  have F1 := Lq_low h u0 (by linarith)
  obtain ⟨F2, F3, F4, F5⟩ := L5 h u0 u1
  have Q0 : 0 ≤ Lq q (1 - u) := Lq_nn (by linarith) (by linarith)
  have y0 : 0 < y := lt_of_lt_of_le (rpow_pos_of_pos u0 _) y1
  have E0 : ∀ x : ℝ, 0 < x → 0 ≤ Le x := fun x x0 => by
    have h := mul_le_mul_of_nonneg_left (log_le_sub_one_of_pos (inv_pos.2 x0)) x0.le
    rw [log_inv, mul_sub, mul_inv_cancel₀ x0.ne'] at h
    unfold Le; linarith
  have Dz : 0 ≤ Ld z := by
    have := log_le_sub_one_of_pos z0; unfold Ld; linarith
  have Pq : 0 ≤ 1 - Lq q u := le_trans (by positivity) F1
  have P0 := mul_nonneg Pq (E0 y y0)
  have P1 : 0 ≤ y * Ld z := mul_nonneg y0.le Dz
  have Ez0 := E0 z z0
  unfold Lbrk
  generalize Lq q (1 - u) = Q at *
  rcases le_total 1 z with z1 | z1
  · have Qz : Q * z ≤ y := (mul_le_mul_of_nonneg_right F3 z0.le).trans (y2.trans_eq' (by ring))
    have a : Le z ≤ z * Ld z := by have := log_up z1; unfold Le Ld; linarith
    linarith [mul_le_mul_of_nonneg_left a Q0, mul_le_mul_of_nonneg_right Qz Dz]
  rcases le_total Q y with c | c
  · have a : Le z ≤ Ld z := by have := log_dn z0 z1; unfold Le Ld; linarith
    linarith [mul_le_mul c a Ez0 y0.le]
  rcases le_total u (1/20) with k | k
  · have a : Le z ≤ Ld z := by have := log_dn z0 z1; unfold Le Ld; linarith
    linarith [mul_le_mul ((F5 k).trans y1) a Ez0 y0.le]
  have s1 := mul_le_mul_of_nonneg_left (Le_mid z0 z1) Q0
  have s2 := mul_le_mul_of_nonneg_right (F4.trans y1) Dz
  have s3 : (1 - 5 * u / 4) ^ 2 / 2 ≤ Le y := by
    have := pow_le_pow_left₀ (show 0 ≤ 1 - 5 * u / 4 by linarith) (show 1 - 5 * u / 4 ≤ 1 - y by linarith) 2
    refine le_trans ?_ (Le_low y0 (by linarith))
    linarith
  have s4 := mul_le_mul F1 s3 (by positivity) Pq
  have s5 : 0.031 * (5 * u / 4) ≤ 0.98 * (2 * u ^ 2 / (1 + u) * ((1 - 5 * u / 4) ^ 2 / 2)) := by
    rw [show 0.98 * (2 * u ^ 2 / (1 + u) * ((1 - 5 * u / 4) ^ 2 / 2)) = 0.98 * (u ^ 2 * (1 - 5 * u / 4) ^ 2) / (1 + u) by ring,
      le_div_iff₀ (by positivity)]
    have : 0.03875 * (1 + u) ≤ 0.98 * u * (1 - 5 * u / 4) ^ 2 := by
      nlinarith only [mul_nonneg (mul_nonneg (sub_nonneg.2 k) (sub_nonneg.2 u1.le)) (show 0 ≤ 1.6 - 1.53125 * u by linarith), k, u1]
    linarith only [mul_le_mul_of_nonneg_left this u0.le]
  linarith

end
end Smol1
