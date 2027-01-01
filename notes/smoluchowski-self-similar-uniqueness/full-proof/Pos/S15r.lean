import Pos.S15k
import Pos.S15o
import Pos.S15f
import Pos.S15g

namespace Smol1
open Real MeasureTheory Set

/-! NEXT-LARGE s2 for `.34 < P ≤ .602`: the ceilings from the tangents of COMMON-TURN (3), then the
reduction (1) with `N = 1.082 + .50 (P - .34)`. -/

lemma s15_rp_ge {c d : ℝ} {p q : ℕ} (c0 : 0 ≤ c) (d0 : 0 ≤ d) (q0 : q ≠ 0) (h : d ^ q ≤ c ^ p) :
    d ≤ c ^ ((p : ℝ) / q) := by
  have e : (c ^ ((p : ℝ) / q)) ^ q = c ^ p := by
    rw [← rpow_natCast, ← rpow_mul c0, div_mul_cancel₀ _ (by exact_mod_cast q0), rpow_natCast]
  exact (pow_le_pow_iff_left₀ d0 (rpow_nonneg c0 _) q0).1 (e ▸ h)

/-- `w ≥ k P` from `P (2P)^{b/(1-b)} ≤ w` -/
lemma s15_wlin {b P w k c : ℝ} {p q : ℕ} (P0 : 0 < P) (Pw : P * (2 * P) ^ (b / (1 - b)) ≤ w) (c0 : 0 < c)
    (c1 : c ≤ 1) (cP : c ≤ 2 * P) (e0 : 0 ≤ b / (1 - b)) (eb : b / (1 - b) ≤ (p : ℝ) / q) (k0 : 0 ≤ k) (q0 : q ≠ 0)
    (h : k ^ q ≤ c ^ p) : k * P ≤ w := by
  have h1 : k ≤ (2 * P) ^ (b / (1 - b)) :=
    ((s15_rp_ge c0.le k0 q0 h).trans (rpow_le_rpow_of_exponent_ge c0 c1 eb)).trans (rpow_le_rpow c0.le cP e0)
  rw [mul_comm]
  exact (mul_le_mul_of_nonneg_left h1 P0.le).trans Pw

/-- `M_1^n ≤ N` and the bound of `k` -/
lemma s15_hiN {n b P q u w M : ℝ} (n0 : 0.1 ≤ n) (n1 : n ≤ 0.15) (b0 : 0 < b) (H : Adm (1 - n) b P q u w M)
    (P34 : 0.34 ≤ P) (P6 : P ≤ 0.602) (q30 : 0.30 < q) (q41 : q < 0.411) (w12 : w ≤ P * 1.203)
    (hM : M ≤ 1 + w + (3 * w - 1) * ((1 - u) / (1 - w))) :
    u - w ≤ 2 * (1 - w) * (1 - 2 * q / (1.082 + 0.5 * (P - 0.34))) / (1 + (1 - 2 * q / (1.082 + 0.5 * (P - 0.34)))) := by
  have q0 := H.Q0
  have P0 := H.P0
  have w0 := H.w0
  have wu := H.wu
  have u1 := H.u1
  have M0 := H.M0
  have g0 : 0 < 1 - u := by linarith
  have l0 : 0 < 1 - w := by linarith
  have I1 : q * (2 - u - w) ≤ M ^ n * (1 - u) := by
    have := H.I1; rwa [show 1 - (1 - n) = n by ring] at this
  have M48 : M ≤ 4.812 * P := by
    have R0 : 0 ≤ (1 - u) / (1 - w) := div_nonneg g0.le l0.le
    have R1 : (1 - u) / (1 - w) ≤ 1 := by rw [div_le_one l0]; linarith
    rcases le_total (3 * w - 1) 0 with c | c
    · have := mul_nonpos_of_nonpos_of_nonneg c R0
      linarith
    · have := mul_le_of_le_one_right c R1
      linarith
  have Mn : M ^ n ≤ 1.082 + 0.5 * (P - 0.34) := by
    have s0 : 0 ≤ P / 0.34 - 1 := by
      rw [sub_nonneg, le_div_iff₀ (by norm_num)]; linarith
    have e : 4.812 * P = 1.63608 * (1 + (P / 0.34 - 1)) := by ring
    have base : (1.63608:ℝ) ^ ((3:ℕ) / (20:ℕ) : ℝ) ≤ 1.0768 :=
      s15_rp_le (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have bern := rpow_one_add_le_one_add_mul_self (s := P / 0.34 - 1) (by linarith)
      (p := ((3:ℕ) / (20:ℕ) : ℝ)) (by positivity) (by norm_num)
    have M1 : 1 ≤ 4.812 * P := by linarith
    refine (rpow_le_rpow M0.le M48 (by linarith)).trans ?_
    refine (rpow_le_rpow_of_exponent_le M1 (show n ≤ ((3:ℕ) / (20:ℕ) : ℝ) by push_cast; linarith)).trans ?_
    rw [e, mul_rpow (by norm_num) (by linarith)]
    refine (mul_le_mul base bern (rpow_nonneg (by linarith) _) (by norm_num)).trans ?_
    push_cast
    have e2 : P / 0.34 = P * (50 / 17) := by ring
    rw [e2]
    linarith
  exact s15_k wu u1 (by linarith) (by linarith) (I1.trans (mul_le_mul_of_nonneg_right Mn g0.le))

/-- (1) with the ceiling `Q` and the coefficient `E` -/
lemma s15_hi_core {n b P q u w M Q E K r : ℝ} (n0 : 0.1 ≤ n) (n1 : n ≤ 0.15) (b0 : 0 < b) (bn : b < n) (b1 : b ≤ 0.13)
    (b2 : 0.13 < n → b ≤ 0.118) (H : Adm (1 - n) b P q u w M) (P34 : 0.34 ≤ P) (P6 : P ≤ 0.602) (q30 : 0.30 < q)
    (q41 : q < 0.411) (w12 : w ≤ P * 1.203) (w28 : P - 0.028 ≤ w) (hM : M ≤ 1 + w + (3 * w - 1) * ((1 - u) / (1 - w)))
    (qQ : q ≤ Q) (Q42 : Q ≤ 0.42) (E0 : 0 ≤ E) (E1 : E ≤ 0.92) (nr : n ≤ r) (Kb : Kj b (-(1 - n - b)) ≤ K)
    (Ka : Kj (1 - n) (u - w) ≤ 2.066 + E * ((u - w) / (2 - (u - w))))
    (num : (2.01 * r * Q) ^ 2 * (1.082 + 0.5 * (P - 0.34) + (P - 0.028) * (1.082 + 0.5 * (P - 0.34) - 2 * Q))
      < ((1 - K * P) * (1.082 + 0.5 * (P - 0.34) + (P - 0.028) * (1.082 + 0.5 * (P - 0.34) - 2 * Q))
        - Q * (2.066 * (1.082 + 0.5 * (P - 0.34) + (P - 0.028) * (1.082 + 0.5 * (P - 0.34) - 2 * Q))
          + E * ((1 - (P - 0.028)) * (1.082 + 0.5 * (P - 0.34) - 2 * Q)))) * (1.46 * P + 1.40 * P ^ 2)) :
    s15_R n b P q u w 0 := by
  have kk := s15_hiN n0 n1 b0 H P34 P6 q30 q41 w12 hM
  have q0 := H.Q0
  have P0 := H.P0
  have w0 := H.w0
  have wu := H.wu
  have u1 := H.u1
  set N := 1.082 + 0.5 * (P - 0.34) with hN
  have N1 : 1.082 ≤ N := by linarith
  have Np : 0 < N := by linarith
  set j := 1 - 2 * q / N with hj
  have j0 : 0 ≤ j := by
    have : 2 * q / N ≤ 1 := by rw [div_le_one Np]; linarith
    linarith
  set W := P - 0.028 with hW
  have W0 : 0 ≤ W := by linarith
  have Wj : 0 < 1 + W * j := by
    have := mul_nonneg W0 j0
    linarith
  have k0 : 0 ≤ u - w := by linarith
  have zz : (u - w) / (2 - (u - w)) ≤ (1 - W) * j / (1 + W * j) := by
    have h1 : (u - w) * (1 + j) ≤ 2 * (1 - w) * j := by
      rwa [le_div_iff₀ (by linarith)] at kk
    have h2 : (u - w) / (2 - (u - w)) ≤ (1 - w) * j / (1 + w * j) := by
      rw [div_le_div_iff₀ (by linarith) (by have := mul_nonneg w0.le j0; linarith)]
      nlinarith only [h1]
    refine h2.trans ?_
    rw [div_le_div_iff₀ (by have := mul_nonneg w0.le j0; linarith) Wj]
    have : 0 ≤ (w - W) * j * (1 + j) := mul_nonneg (mul_nonneg (by linarith) j0) (by linarith)
    nlinarith only [this]
  have mono := s15_lmono (Q := Q) (N := N) (W := W) (E := E) q0 qQ Q42 (by linarith) W0 (by linarith) E0 E1
  have Ka' : Kj (1 - n) (u - w) ≤ 2.066 + E * ((1 - W) * j / (1 + W * j)) :=
    Ka.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left zz E0))
  have F := (mul_le_mul_of_nonneg_left Ka' q0.le).trans mono
  refine s15_lred n0 n1 b0 bn b1 b2 H (by linarith) P6 q30 q41 w12 qQ nr Kb F ?_
  have d0 : 0 < 1.46 * P + 1.40 * P ^ 2 := by
    have := sq_nonneg P
    linarith
  set J := 1 - 2 * Q / N with hJ
  have J0 : 0 ≤ J := by
    have : 2 * Q / N ≤ 1 := by rw [div_le_one Np]; linarith
    linarith
  have D1 : 0 < N + W * (N - 2 * Q) := by
    have := mul_nonneg W0 (show 0 ≤ N - 2 * Q by linarith)
    linarith
  have WJ : 0 < 1 + W * J := by
    have := mul_nonneg W0 J0
    linarith
  have eJ : J * N = N - 2 * Q := by
    rw [hJ, sub_mul, one_mul, div_mul_cancel₀ _ Np.ne']
  have ez : (1 - W) * J / (1 + W * J) = (1 - W) * (N - 2 * Q) / (N + W * (N - 2 * Q)) := by
    rw [div_eq_div_iff WJ.ne' D1.ne']
    linear_combination (1 - W) * eJ
  rw [ez]
  set D := N + W * (N - 2 * Q) with hD
  have eF : Q * (2.066 + E * ((1 - W) * (N - 2 * Q) / D)) = Q * (2.066 * D + E * ((1 - W) * (N - 2 * Q))) / D := by
    rw [eq_div_iff D1.ne']
    have := div_mul_cancel₀ ((1 - W) * (N - 2 * Q)) D1.ne'
    linear_combination (Q * E) * this
  rw [eF]
  have key : (2.01 * r * Q) ^ 2 / (1.46 * P + 1.40 * P ^ 2)
      < 1 - K * P - Q * (2.066 * D + E * ((1 - W) * (N - 2 * Q))) / D := by
    have e : 1 - K * P - Q * (2.066 * D + E * ((1 - W) * (N - 2 * Q))) / D
        = ((1 - K * P) * D - Q * (2.066 * D + E * ((1 - W) * (N - 2 * Q)))) / D := by
      rw [sub_div, mul_div_cancel_right₀ _ D1.ne']
    rw [e, div_lt_div_iff₀ d0 D1]
    exact num
  linarith

lemma s15_hnumA1 {P : ℝ} (lo : 0.34 ≤ P) (hi : P ≤ 0.415) :
    (2.01 * 0.13 * 0.35) ^ 2 * (1.082 + 0.5 * (P - 0.34) + (P - 0.028) * (1.082 + 0.5 * (P - 0.34) - 2 * 0.35))
      < ((1 - 0.422 * P) * (1.082 + 0.5 * (P - 0.34) + (P - 0.028) * (1.082 + 0.5 * (P - 0.34) - 2 * 0.35))
        - 0.35 * (2.066 * (1.082 + 0.5 * (P - 0.34) + (P - 0.028) * (1.082 + 0.5 * (P - 0.34) - 2 * 0.35))
          + 0.92 * ((1 - (P - 0.028)) * (1.082 + 0.5 * (P - 0.34) - 2 * 0.35)))) * (1.46 * P + 1.40 * P ^ 2) := by
  have x0 : 0 ≤ P - 0.34 := by linarith
  have y0 : 0 ≤ 0.415 - P := by linarith
  nlinarith only [x0, y0, pow_nonneg x0 5, mul_nonneg (pow_nonneg x0 4) (pow_nonneg y0 1), mul_nonneg (pow_nonneg x0 3) (pow_nonneg y0 2),
      mul_nonneg (pow_nonneg x0 2) (pow_nonneg y0 3), mul_nonneg (pow_nonneg x0 1) (pow_nonneg y0 4), pow_nonneg y0 5]

lemma s15_hnumA2 {P : ℝ} (lo : 0.415 ≤ P) (hi : P ≤ 0.45) :
    (2.01 * 0.13 * (0.376 - 0.350 * (P - 0.34))) ^ 2 * (1.082 + 0.5 * (P - 0.34) + (P - 0.028) * (1.082 + 0.5 * (P - 0.34) - 2 * (0.376 - 0.350 * (P - 0.34))))
      < ((1 - 0.422 * P) * (1.082 + 0.5 * (P - 0.34) + (P - 0.028) * (1.082 + 0.5 * (P - 0.34) - 2 * (0.376 - 0.350 * (P - 0.34))))
        - (0.376 - 0.350 * (P - 0.34)) * (2.066 * (1.082 + 0.5 * (P - 0.34) + (P - 0.028) * (1.082 + 0.5 * (P - 0.34) - 2 * (0.376 - 0.350 * (P - 0.34))))
          + 0.92 * ((1 - (P - 0.028)) * (1.082 + 0.5 * (P - 0.34) - 2 * (0.376 - 0.350 * (P - 0.34)))))) * (1.46 * P + 1.40 * P ^ 2) := by
  have x0 : 0 ≤ P - 0.415 := by linarith
  have y0 : 0 ≤ 0.45 - P := by linarith
  nlinarith only [x0, y0, pow_nonneg x0 5, mul_nonneg (pow_nonneg x0 4) (pow_nonneg y0 1), mul_nonneg (pow_nonneg x0 3) (pow_nonneg y0 2),
      mul_nonneg (pow_nonneg x0 2) (pow_nonneg y0 3), mul_nonneg (pow_nonneg x0 1) (pow_nonneg y0 4), pow_nonneg y0 5]

lemma s15_hnumA3 {P : ℝ} (lo : 0.45 ≤ P) (hi : P ≤ 0.602) :
    (2.01 * 0.13 * (0.330 - 0.44 * (P - 0.45))) ^ 2 * (1.082 + 0.5 * (P - 0.34) + (P - 0.028) * (1.082 + 0.5 * (P - 0.34) - 2 * (0.330 - 0.44 * (P - 0.45))))
      < ((1 - 0.422 * P) * (1.082 + 0.5 * (P - 0.34) + (P - 0.028) * (1.082 + 0.5 * (P - 0.34) - 2 * (0.330 - 0.44 * (P - 0.45))))
        - (0.330 - 0.44 * (P - 0.45)) * (2.066 * (1.082 + 0.5 * (P - 0.34) + (P - 0.028) * (1.082 + 0.5 * (P - 0.34) - 2 * (0.330 - 0.44 * (P - 0.45))))
          + 0.92 * ((1 - (P - 0.028)) * (1.082 + 0.5 * (P - 0.34) - 2 * (0.330 - 0.44 * (P - 0.45)))))) * (1.46 * P + 1.40 * P ^ 2) := by
  have x0 : 0 ≤ P - 0.45 := by linarith
  have y0 : 0 ≤ 0.602 - P := by linarith
  nlinarith only [x0, y0, pow_nonneg x0 5, mul_nonneg (pow_nonneg x0 4) (pow_nonneg y0 1), mul_nonneg (pow_nonneg x0 3) (pow_nonneg y0 2),
      mul_nonneg (pow_nonneg x0 2) (pow_nonneg y0 3), mul_nonneg (pow_nonneg x0 1) (pow_nonneg y0 4), pow_nonneg y0 5]

lemma s15_hnumA4 {P : ℝ} (lo : 0.34 ≤ P) (hi : P ≤ 0.415) :
    (2.01 * 0.13 * (0.376 - 0.350 * (P - 0.34))) ^ 2 * (1.082 + 0.5 * (P - 0.34) + (P - 0.028) * (1.082 + 0.5 * (P - 0.34) - 2 * (0.376 - 0.350 * (P - 0.34))))
      < ((1 - 0.422 * P) * (1.082 + 0.5 * (P - 0.34) + (P - 0.028) * (1.082 + 0.5 * (P - 0.34) - 2 * (0.376 - 0.350 * (P - 0.34))))
        - (0.376 - 0.350 * (P - 0.34)) * (2.066 * (1.082 + 0.5 * (P - 0.34) + (P - 0.028) * (1.082 + 0.5 * (P - 0.34) - 2 * (0.376 - 0.350 * (P - 0.34))))
          + 0.845 * ((1 - (P - 0.028)) * (1.082 + 0.5 * (P - 0.34) - 2 * (0.376 - 0.350 * (P - 0.34)))))) * (1.46 * P + 1.40 * P ^ 2) := by
  have x0 : 0 ≤ P - 0.34 := by linarith
  have y0 : 0 ≤ 0.415 - P := by linarith
  nlinarith only [x0, y0, pow_nonneg x0 5, mul_nonneg (pow_nonneg x0 4) (pow_nonneg y0 1), mul_nonneg (pow_nonneg x0 3) (pow_nonneg y0 2),
      mul_nonneg (pow_nonneg x0 2) (pow_nonneg y0 3), mul_nonneg (pow_nonneg x0 1) (pow_nonneg y0 4), pow_nonneg y0 5]

lemma s15_hnumB1 {P : ℝ} (lo : 0.34 ≤ P) (hi : P ≤ 0.444) :
    (2.01 * 0.15 * 0.35) ^ 2 * (1.082 + 0.5 * (P - 0.34) + (P - 0.028) * (1.082 + 0.5 * (P - 0.34) - 2 * 0.35))
      < ((1 - 0.385 * P) * (1.082 + 0.5 * (P - 0.34) + (P - 0.028) * (1.082 + 0.5 * (P - 0.34) - 2 * 0.35))
        - 0.35 * (2.066 * (1.082 + 0.5 * (P - 0.34) + (P - 0.028) * (1.082 + 0.5 * (P - 0.34) - 2 * 0.35))
          + 0.92 * ((1 - (P - 0.028)) * (1.082 + 0.5 * (P - 0.34) - 2 * 0.35)))) * (1.46 * P + 1.40 * P ^ 2) := by
  have x0 : 0 ≤ P - 0.34 := by linarith
  have y0 : 0 ≤ 0.444 - P := by linarith
  nlinarith only [x0, y0, pow_nonneg x0 5, mul_nonneg (pow_nonneg x0 4) (pow_nonneg y0 1), mul_nonneg (pow_nonneg x0 3) (pow_nonneg y0 2),
      mul_nonneg (pow_nonneg x0 2) (pow_nonneg y0 3), mul_nonneg (pow_nonneg x0 1) (pow_nonneg y0 4), pow_nonneg y0 5]

lemma s15_hnumB2 {P : ℝ} (lo : 0.444 ≤ P) (hi : P ≤ 0.45) :
    (2.01 * 0.15 * (0.383 - 0.319 * (P - 0.34))) ^ 2 * (1.082 + 0.5 * (P - 0.34) + (P - 0.028) * (1.082 + 0.5 * (P - 0.34) - 2 * (0.383 - 0.319 * (P - 0.34))))
      < ((1 - 0.385 * P) * (1.082 + 0.5 * (P - 0.34) + (P - 0.028) * (1.082 + 0.5 * (P - 0.34) - 2 * (0.383 - 0.319 * (P - 0.34))))
        - (0.383 - 0.319 * (P - 0.34)) * (2.066 * (1.082 + 0.5 * (P - 0.34) + (P - 0.028) * (1.082 + 0.5 * (P - 0.34) - 2 * (0.383 - 0.319 * (P - 0.34))))
          + 0.92 * ((1 - (P - 0.028)) * (1.082 + 0.5 * (P - 0.34) - 2 * (0.383 - 0.319 * (P - 0.34)))))) * (1.46 * P + 1.40 * P ^ 2) := by
  have x0 : 0 ≤ P - 0.444 := by linarith
  have y0 : 0 ≤ 0.45 - P := by linarith
  nlinarith only [x0, y0, pow_nonneg x0 5, mul_nonneg (pow_nonneg x0 4) (pow_nonneg y0 1), mul_nonneg (pow_nonneg x0 3) (pow_nonneg y0 2),
      mul_nonneg (pow_nonneg x0 2) (pow_nonneg y0 3), mul_nonneg (pow_nonneg x0 1) (pow_nonneg y0 4), pow_nonneg y0 5]

lemma s15_hnumB3 {P : ℝ} (lo : 0.45 ≤ P) (hi : P ≤ 0.602) :
    (2.01 * 0.15 * (0.341 - 0.435 * (P - 0.45))) ^ 2 * (1.082 + 0.5 * (P - 0.34) + (P - 0.028) * (1.082 + 0.5 * (P - 0.34) - 2 * (0.341 - 0.435 * (P - 0.45))))
      < ((1 - 0.385 * P) * (1.082 + 0.5 * (P - 0.34) + (P - 0.028) * (1.082 + 0.5 * (P - 0.34) - 2 * (0.341 - 0.435 * (P - 0.45))))
        - (0.341 - 0.435 * (P - 0.45)) * (2.066 * (1.082 + 0.5 * (P - 0.34) + (P - 0.028) * (1.082 + 0.5 * (P - 0.34) - 2 * (0.341 - 0.435 * (P - 0.45))))
          + 0.92 * ((1 - (P - 0.028)) * (1.082 + 0.5 * (P - 0.34) - 2 * (0.341 - 0.435 * (P - 0.45)))))) * (1.46 * P + 1.40 * P ^ 2) := by
  have x0 : 0 ≤ P - 0.45 := by linarith
  have y0 : 0 ≤ 0.602 - P := by linarith
  nlinarith only [x0, y0, pow_nonneg x0 5, mul_nonneg (pow_nonneg x0 4) (pow_nonneg y0 1), mul_nonneg (pow_nonneg x0 3) (pow_nonneg y0 2),
      mul_nonneg (pow_nonneg x0 2) (pow_nonneg y0 3), mul_nonneg (pow_nonneg x0 1) (pow_nonneg y0 4), pow_nonneg y0 5]

lemma s15_hnumB4 {P : ℝ} (lo : 0.34 ≤ P) (hi : P ≤ 0.444) :
    (2.01 * 0.15 * (0.383 - 0.319 * (P - 0.34))) ^ 2 * (1.082 + 0.5 * (P - 0.34) + (P - 0.028) * (1.082 + 0.5 * (P - 0.34) - 2 * (0.383 - 0.319 * (P - 0.34))))
      < ((1 - 0.385 * P) * (1.082 + 0.5 * (P - 0.34) + (P - 0.028) * (1.082 + 0.5 * (P - 0.34) - 2 * (0.383 - 0.319 * (P - 0.34))))
        - (0.383 - 0.319 * (P - 0.34)) * (2.066 * (1.082 + 0.5 * (P - 0.34) + (P - 0.028) * (1.082 + 0.5 * (P - 0.34) - 2 * (0.383 - 0.319 * (P - 0.34))))
          + 0.799 * ((1 - (P - 0.028)) * (1.082 + 0.5 * (P - 0.34) - 2 * (0.383 - 0.319 * (P - 0.34)))))) * (1.46 * P + 1.40 * P ^ 2) := by
  have x0 : 0 ≤ P - 0.34 := by linarith
  have y0 : 0 ≤ 0.444 - P := by linarith
  nlinarith only [x0, y0, pow_nonneg x0 5, mul_nonneg (pow_nonneg x0 4) (pow_nonneg y0 1), mul_nonneg (pow_nonneg x0 3) (pow_nonneg y0 2),
      mul_nonneg (pow_nonneg x0 2) (pow_nonneg y0 3), mul_nonneg (pow_nonneg x0 1) (pow_nonneg y0 4), pow_nonneg y0 5]

set_option maxHeartbeats 400000 in
lemma s15_hcA1 {a b t₀ t : ℝ} {φ : ℝ → ℝ} (hb : 0 < b) (hab : b < a) (hs : a + b < 1) (p : Pr a b φ)
    (n0 : 0.10 ≤ 1 - a) (n1 : 1 - a ≤ 0.15) (bn : b < 1 - a) (b1 : b ≤ 0.13) (nA : 1 - a ≤ 0.13) (bb : b ≤ 0.13)
    (hP : Pp a b (dens φ) t₀ = 0.72 * (1 - a)) (hq0 : Qp a b (dens φ) t₀ < 0.16) (tt : t₀ ≤ t)
    (q16 : 0.16 ≤ Qp a b (dens φ) t) (lo : 0.34 ≤ Pp a b (dens φ) t) (hi : Pp a b (dens φ) t ≤ 0.45) :
    Qp a b (dens φ) t ≤ (0.376 - 0.350 * (Pp a b (dens φ) t - 0.34)) := by
  have H := adm hb hab hs p t
  set P := Pp a b (dens φ) t with hPt
  have e0 : 0 ≤ b / (1 - b) := div_nonneg hb.le (by linarith)
  have eb : b / (1 - b) ≤ 15 / 100 := by
    rw [div_le_div_iff₀ (by linarith) (by norm_num)]; linarith
  have vw : 0.943 * P ≤ sl b (dens φ) t :=
    s15_wlin (c := 0.68) (p := 15) (q := 100) H.P0 H.Pw (by norm_num) (by norm_num) (by linarith) e0
      (eb.trans (by norm_num)) (by norm_num) (by norm_num) (by norm_num)
  have x0 : 0 ≤ P - 0.34 := by linarith
  have y0 : 0 ≤ 0.45 - P := by linarith
  refine s15_Qrow (r := 0.13) (x := 0.373) (v := 0.943 * P) (c0 := 0.35451) hb hab hs p n0 n1 bn b1
    hP hq0 tt q16 nA (by norm_num) (by norm_num) (by linarith) vw ?_ ?_ ?_
  · have A := s15_rp100 (c := 0.373 / 0.13) (d := 1.14687) (e := 0.13) 13 (by norm_num) (by norm_num) (by norm_num)
      (by norm_num)
    have B := s15_rp100 (c := (1 - 0.373) / (1 - 0.13)) (d := 0.75206) (e := 1 - 0.13) 87 (by norm_num)
      (by norm_num) (by norm_num) (by norm_num)
    have := mul_le_mul A B (rpow_nonneg (by norm_num) _) (by norm_num)
    linarith
  · norm_num
    linarith
  · norm_num
    nlinarith only [x0, y0, pow_nonneg x0 2, mul_nonneg (pow_nonneg x0 1) (pow_nonneg y0 1), pow_nonneg y0 2]

set_option maxHeartbeats 400000 in
lemma s15_hcA2 {a b t₀ t : ℝ} {φ : ℝ → ℝ} (hb : 0 < b) (hab : b < a) (hs : a + b < 1) (p : Pr a b φ)
    (n0 : 0.10 ≤ 1 - a) (n1 : 1 - a ≤ 0.15) (bn : b < 1 - a) (b1 : b ≤ 0.13) (nA : 1 - a ≤ 0.13) (bb : b ≤ 0.13)
    (hP : Pp a b (dens φ) t₀ = 0.72 * (1 - a)) (hq0 : Qp a b (dens φ) t₀ < 0.16) (tt : t₀ ≤ t)
    (q16 : 0.16 ≤ Qp a b (dens φ) t) (lo : 0.45 ≤ Pp a b (dens φ) t) (hi : Pp a b (dens φ) t ≤ 0.5) :
    Qp a b (dens φ) t ≤ (0.330 - 0.44 * (Pp a b (dens φ) t - 0.45)) := by
  have H := adm hb hab hs p t
  set P := Pp a b (dens φ) t with hPt
  have e0 : 0 ≤ b / (1 - b) := div_nonneg hb.le (by linarith)
  have eb : b / (1 - b) ≤ 15 / 100 := by
    rw [div_le_div_iff₀ (by linarith) (by norm_num)]; linarith
  have vw : 0.984 * P ≤ sl b (dens φ) t :=
    s15_wlin (c := 0.9) (p := 15) (q := 100) H.P0 H.Pw (by norm_num) (by norm_num) (by linarith) e0
      (eb.trans (by norm_num)) (by norm_num) (by norm_num) (by norm_num)
  have x0 : 0 ≤ P - 0.45 := by linarith
  have y0 : 0 ≤ 0.5 - P := by linarith
  refine s15_Qrow (r := 0.13) (x := 0.475) (v := 0.984 * P) (c0 := 0.31347) hb hab hs p n0 n1 bn b1
    hP hq0 tt q16 nA (by norm_num) (by norm_num) (by linarith) vw ?_ ?_ ?_
  · have A := s15_rp100 (c := 0.475 / 0.13) (d := 1.18349) (e := 0.13) 13 (by norm_num) (by norm_num) (by norm_num)
      (by norm_num)
    have B := s15_rp100 (c := (1 - 0.475) / (1 - 0.13)) (d := 0.64442) (e := 1 - 0.13) 87 (by norm_num)
      (by norm_num) (by norm_num) (by norm_num)
    have := mul_le_mul A B (rpow_nonneg (by norm_num) _) (by norm_num)
    linarith
  · norm_num
    linarith
  · norm_num
    nlinarith only [x0, y0, pow_nonneg x0 2, mul_nonneg (pow_nonneg x0 1) (pow_nonneg y0 1), pow_nonneg y0 2]

set_option maxHeartbeats 400000 in
lemma s15_hcA3 {a b t₀ t : ℝ} {φ : ℝ → ℝ} (hb : 0 < b) (hab : b < a) (hs : a + b < 1) (p : Pr a b φ)
    (n0 : 0.10 ≤ 1 - a) (n1 : 1 - a ≤ 0.15) (bn : b < 1 - a) (b1 : b ≤ 0.13) (nA : 1 - a ≤ 0.13) (bb : b ≤ 0.13)
    (hP : Pp a b (dens φ) t₀ = 0.72 * (1 - a)) (hq0 : Qp a b (dens φ) t₀ < 0.16) (tt : t₀ ≤ t)
    (q16 : 0.16 ≤ Qp a b (dens φ) t) (lo : 0.5 ≤ Pp a b (dens φ) t) (hi : Pp a b (dens φ) t ≤ 0.602) :
    Qp a b (dens φ) t ≤ (0.330 - 0.44 * (Pp a b (dens φ) t - 0.45)) := by
  have H := adm hb hab hs p t
  set P := Pp a b (dens φ) t with hPt
  have e0 : 0 ≤ b / (1 - b) := div_nonneg hb.le (by linarith)
  have eb : b / (1 - b) ≤ 15 / 100 := by
    rw [div_le_div_iff₀ (by linarith) (by norm_num)]; linarith
  have vw : 1 * P ≤ sl b (dens φ) t := by
    have h1 : 1 ≤ (2 * P) ^ (b / (1 - b)) := one_le_rpow (by linarith) e0
    rw [one_mul]
    exact (le_mul_of_one_le_right H.P0.le h1).trans H.Pw
  have x0 : 0 ≤ P - 0.5 := by linarith
  have y0 : 0 ≤ 0.602 - P := by linarith
  refine s15_Qrow (r := 0.13) (x := 0.528) (v := 1 * P) (c0 := 0.2897) hb hab hs p n0 n1 bn b1
    hP hq0 tt q16 nA (by norm_num) (by norm_num) (by linarith) vw ?_ ?_ ?_
  · have A := s15_rp100 (c := 0.528 / 0.13) (d := 1.19987) (e := 0.13) 13 (by norm_num) (by norm_num) (by norm_num)
      (by norm_num)
    have B := s15_rp100 (c := (1 - 0.528) / (1 - 0.13)) (d := 0.58743) (e := 1 - 0.13) 87 (by norm_num)
      (by norm_num) (by norm_num) (by norm_num)
    have := mul_le_mul A B (rpow_nonneg (by norm_num) _) (by norm_num)
    linarith
  · norm_num
    linarith
  · norm_num
    nlinarith only [x0, y0, pow_nonneg x0 2, mul_nonneg (pow_nonneg x0 1) (pow_nonneg y0 1), pow_nonneg y0 2]

set_option maxHeartbeats 400000 in
lemma s15_hcB1 {a b t₀ t : ℝ} {φ : ℝ → ℝ} (hb : 0 < b) (hab : b < a) (hs : a + b < 1) (p : Pr a b φ)
    (n0 : 0.10 ≤ 1 - a) (n1 : 1 - a ≤ 0.15) (bn : b < 1 - a) (b1 : b ≤ 0.13) (bb : b ≤ 0.118)
    (hP : Pp a b (dens φ) t₀ = 0.72 * (1 - a)) (hq0 : Qp a b (dens φ) t₀ < 0.16) (tt : t₀ ≤ t)
    (q16 : 0.16 ≤ Qp a b (dens φ) t) (lo : 0.34 ≤ Pp a b (dens φ) t) (hi : Pp a b (dens φ) t ≤ 0.45) :
    Qp a b (dens φ) t ≤ (0.383 - 0.319 * (Pp a b (dens φ) t - 0.34)) := by
  have H := adm hb hab hs p t
  set P := Pp a b (dens φ) t with hPt
  have e0 : 0 ≤ b / (1 - b) := div_nonneg hb.le (by linarith)
  have eb : b / (1 - b) ≤ 27 / 200 := by
    rw [div_le_div_iff₀ (by linarith) (by norm_num)]; linarith
  have vw : 0.949 * P ≤ sl b (dens φ) t :=
    s15_wlin (c := 0.68) (p := 27) (q := 200) H.P0 H.Pw (by norm_num) (by norm_num) (by linarith) e0
      (eb.trans (by norm_num)) (by norm_num) (by norm_num) (by norm_num)
  have x0 : 0 ≤ P - 0.34 := by linarith
  have y0 : 0 ≤ 0.45 - P := by linarith
  refine s15_Qrow (r := 0.15) (x := 0.365) (v := 0.949 * P) (c0 := 0.36657) hb hab hs p n0 n1 bn b1
    hP hq0 tt q16 n1 (by norm_num) (by norm_num) (by linarith) vw ?_ ?_ ?_
  · have A := s15_rp100 (c := 0.365 / 0.15) (d := 1.14271) (e := 0.15) 15 (by norm_num) (by norm_num) (by norm_num)
      (by norm_num)
    have B := s15_rp100 (c := (1 - 0.365) / (1 - 0.15)) (d := 0.78048) (e := 1 - 0.15) 85 (by norm_num)
      (by norm_num) (by norm_num) (by norm_num)
    have := mul_le_mul A B (rpow_nonneg (by norm_num) _) (by norm_num)
    linarith
  · norm_num
    linarith
  · norm_num
    nlinarith only [x0, y0, pow_nonneg x0 2, mul_nonneg (pow_nonneg x0 1) (pow_nonneg y0 1), pow_nonneg y0 2]

set_option maxHeartbeats 400000 in
lemma s15_hcB2 {a b t₀ t : ℝ} {φ : ℝ → ℝ} (hb : 0 < b) (hab : b < a) (hs : a + b < 1) (p : Pr a b φ)
    (n0 : 0.10 ≤ 1 - a) (n1 : 1 - a ≤ 0.15) (bn : b < 1 - a) (b1 : b ≤ 0.13) (bb : b ≤ 0.118)
    (hP : Pp a b (dens φ) t₀ = 0.72 * (1 - a)) (hq0 : Qp a b (dens φ) t₀ < 0.16) (tt : t₀ ≤ t)
    (q16 : 0.16 ≤ Qp a b (dens φ) t) (lo : 0.45 ≤ Pp a b (dens φ) t) (hi : Pp a b (dens φ) t ≤ 0.5) :
    Qp a b (dens φ) t ≤ (0.341 - 0.435 * (Pp a b (dens φ) t - 0.45)) := by
  have H := adm hb hab hs p t
  set P := Pp a b (dens φ) t with hPt
  have e0 : 0 ≤ b / (1 - b) := div_nonneg hb.le (by linarith)
  have eb : b / (1 - b) ≤ 27 / 200 := by
    rw [div_le_div_iff₀ (by linarith) (by norm_num)]; linarith
  have vw : 0.985 * P ≤ sl b (dens φ) t :=
    s15_wlin (c := 0.9) (p := 27) (q := 200) H.P0 H.Pw (by norm_num) (by norm_num) (by linarith) e0
      (eb.trans (by norm_num)) (by norm_num) (by norm_num) (by norm_num)
  have x0 : 0 ≤ P - 0.45 := by linarith
  have y0 : 0 ≤ 0.5 - P := by linarith
  refine s15_Qrow (r := 0.15) (x := 0.479) (v := 0.985 * P) (c0 := 0.32271) hb hab hs p n0 n1 bn b1
    hP hq0 tt q16 n1 (by norm_num) (by norm_num) (by linarith) vw ?_ ?_ ?_
  · have A := s15_rp100 (c := 0.479 / 0.15) (d := 1.19026) (e := 0.15) 15 (by norm_num) (by norm_num) (by norm_num)
      (by norm_num)
    have B := s15_rp100 (c := (1 - 0.479) / (1 - 0.15)) (d := 0.65965) (e := 1 - 0.15) 85 (by norm_num)
      (by norm_num) (by norm_num) (by norm_num)
    have := mul_le_mul A B (rpow_nonneg (by norm_num) _) (by norm_num)
    linarith
  · norm_num
    linarith
  · norm_num
    nlinarith only [x0, y0, pow_nonneg x0 2, mul_nonneg (pow_nonneg x0 1) (pow_nonneg y0 1), pow_nonneg y0 2]

set_option maxHeartbeats 400000 in
lemma s15_hcB3 {a b t₀ t : ℝ} {φ : ℝ → ℝ} (hb : 0 < b) (hab : b < a) (hs : a + b < 1) (p : Pr a b φ)
    (n0 : 0.10 ≤ 1 - a) (n1 : 1 - a ≤ 0.15) (bn : b < 1 - a) (b1 : b ≤ 0.13) (bb : b ≤ 0.118)
    (hP : Pp a b (dens φ) t₀ = 0.72 * (1 - a)) (hq0 : Qp a b (dens φ) t₀ < 0.16) (tt : t₀ ≤ t)
    (q16 : 0.16 ≤ Qp a b (dens φ) t) (lo : 0.5 ≤ Pp a b (dens φ) t) (hi : Pp a b (dens φ) t ≤ 0.602) :
    Qp a b (dens φ) t ≤ (0.341 - 0.435 * (Pp a b (dens φ) t - 0.45)) := by
  have H := adm hb hab hs p t
  set P := Pp a b (dens φ) t with hPt
  have e0 : 0 ≤ b / (1 - b) := div_nonneg hb.le (by linarith)
  have eb : b / (1 - b) ≤ 27 / 200 := by
    rw [div_le_div_iff₀ (by linarith) (by norm_num)]; linarith
  have vw : 1 * P ≤ sl b (dens φ) t := by
    have h1 : 1 ≤ (2 * P) ^ (b / (1 - b)) := one_le_rpow (by linarith) e0
    rw [one_mul]
    exact (le_mul_of_one_le_right H.P0.le h1).trans H.Pw
  have x0 : 0 ≤ P - 0.5 := by linarith
  have y0 : 0 ≤ 0.602 - P := by linarith
  refine s15_Qrow (r := 0.15) (x := 0.528) (v := 1 * P) (c0 := 0.3011) hb hab hs p n0 n1 bn b1
    hP hq0 tt q16 n1 (by norm_num) (by norm_num) (by linarith) vw ?_ ?_ ?_
  · have A := s15_rp100 (c := 0.528 / 0.15) (d := 1.20778) (e := 0.15) 15 (by norm_num) (by norm_num) (by norm_num)
      (by norm_num)
    have B := s15_rp100 (c := (1 - 0.528) / (1 - 0.15)) (d := 0.60653) (e := 1 - 0.15) 85 (by norm_num)
      (by norm_num) (by norm_num) (by norm_num)
    have := mul_le_mul A B (rpow_nonneg (by norm_num) _) (by norm_num)
    linarith
  · norm_num
    linarith
  · norm_num
    nlinarith only [x0, y0, pow_nonneg x0 2, mul_nonneg (pow_nonneg x0 1) (pow_nonneg y0 1), pow_nonneg y0 2]

theorem s15_large2_hi {a b : ℝ} {φ : ℝ → ℝ} (hb : 0 < b) (hab : b < a) (hs : a + b < 1) (p : Pr a b φ)
    (n0 : 0.10 ≤ 1 - a) (n1 : 1 - a ≤ 0.15) (bn : b < 1 - a) (b1 : b ≤ 0.13) (b2 : 0.13 < 1 - a → b ≤ 0.118)
    {t₀ t : ℝ} (hP : Pp a b (dens φ) t₀ = 0.72 * (1 - a)) (hg : 1 - sl a (dens φ) t₀ ≤ b) (tt : t₀ ≤ t)
    (h1 : 0.34 < Pp a b (dens φ) t) (h2 : Pp a b (dens φ) t ≤ 0.602) (h3 : 0.30 < Qp a b (dens φ) t) :
    s15_R (1 - a) b (Pp a b (dens φ) t) (Qp a b (dens φ) t) (sl a (dens φ) t) (sl b (dens φ) t)
      0 := by
  have hq0 : Qp a b (dens φ) t₀ < 0.16 := s15_joining hb hab hs p n0 n1 bn b1 hP hg
  have hq : Qp a b (dens φ) t < 0.411 := si_ceiling hb hab hs p n0 n1 bn b1 hP hq0 tt
  have q16 : 0.16 ≤ Qp a b (dens φ) t := by linarith
  have n0' : (0.1:ℝ) ≤ 1 - a := by linarith
  have H := adm hb hab hs p t
  have H' : Adm (1 - (1 - a)) b (Pp a b (dens φ) t) (Qp a b (dens φ) t) (sl a (dens φ) t) (sl b (dens φ) t)
      (Mt (dens φ) 1 t) := by rwa [show 1 - (1 - a) = a by ring]
  have w28 : Pp a b (dens φ) t - 0.028 ≤ sl b (dens φ) t := s15_w28 hb hab hs p (by linarith) t
  have hM : Mt (dens φ) 1 t ≤ 1 + sl b (dens φ) t
      + (3 * sl b (dens φ) t - 1) * ((1 - sl a (dens φ) t) / (1 - sl b (dens φ) t)) := by
    have m1 := ps_M1_le hb hab hs p t
    have m2 := ps_Mb_le hb hab hs p t
    simp only at m1
    have R0 : 0 ≤ (1 - sl a (dens φ) t) / (1 - sl b (dens φ) t) :=
      div_nonneg (by linarith [H.u1]) (by linarith [H.u1, H.wu])
    have m := mul_le_mul_of_nonneg_right (show Pp a b (dens φ) t * Mt (dens φ) b t + 2 * sl b (dens φ) t - 1
      ≤ 3 * sl b (dens φ) t - 1 by linarith) R0
    linarith
  have w12 : sl b (dens φ) t ≤ Pp a b (dens φ) t * 1.203 := by
    have P0 := H.P0
    have q0 := H.Q0
    have u1 := H.u1
    have wu := H.wu
    have w0 := H.w0
    refine H.wP.trans (mul_le_mul_of_nonneg_left ?_ P0.le)
    have ba : b / a ≤ (13:ℝ) / 85 := by
      rw [div_le_div_iff₀ (by linarith) (by norm_num)]; linarith
    have x0 : 0 ≤ sl a (dens φ) t / Qp a b (dens φ) t := div_nonneg (by linarith) q0.le
    have x1 : sl a (dens φ) t / Qp a b (dens φ) t ≤ 3.334 := by rw [div_le_iff₀ q0]; linarith
    refine ((rpow_le_rpow x0 x1 (div_nonneg hb.le (by linarith))).trans
      (rpow_le_rpow_of_exponent_le (by norm_num) ba)).trans ?_
    have := s15_rp_le (p := 13) (q := 85) (x := 3.334) (c := 1.203) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num)
    simpa using this
  have x0 : 0 ≤ sl a (dens φ) t - sl b (dens φ) t := by linarith [H.wu]
  have Z0 : 0 ≤ (sl a (dens φ) t - sl b (dens φ) t) / (2 - (sl a (dens φ) t - sl b (dens φ) t)) :=
    div_nonneg x0 (by linarith [H.u1, H.w0])
  have kk := s15_hiN n0' n1 hb H' h1.le h2 h3 hq w12 hM
  -- `K_a` with `E = .92`
  have Ka92 : Kj (1 - (1 - a)) (sl a (dens φ) t - sl b (dens φ) t)
      ≤ 2.066 + 0.92 * ((sl a (dens φ) t - sl b (dens φ) t) / (2 - (sl a (dens φ) t - sl b (dens φ) t))) :=
    (s15_Ka n0' n1 (by linarith) Z0 le_rfl).1 (by
      have m : 2 * (1 - sl b (dens φ) t) * (1 - 2 * Qp a b (dens φ) t / (1.082 + 0.5 * (Pp a b (dens φ) t - 0.34)))
          / (1 + (1 - 2 * Qp a b (dens φ) t / (1.082 + 0.5 * (Pp a b (dens φ) t - 0.34)))) ≤ 1.05 := by
        have d : 0 < 1.082 + 0.5 * (Pp a b (dens φ) t - 0.34) := by linarith
        have j1 : 1 - 2 * Qp a b (dens φ) t / (1.082 + 0.5 * (Pp a b (dens φ) t - 0.34)) ≤ 0.52 := by
          have : 0.48 ≤ 2 * Qp a b (dens φ) t / (1.082 + 0.5 * (Pp a b (dens φ) t - 0.34)) := by
            rw [le_div_iff₀ d]; linarith
          linarith
        have j0 : 0 ≤ 1 - 2 * Qp a b (dens φ) t / (1.082 + 0.5 * (Pp a b (dens φ) t - 0.34)) := by
          rw [sub_nonneg, div_le_one d]; linarith
        rw [div_le_iff₀ (by linarith)]
        have := mul_le_mul_of_nonneg_right (show 1 - sl b (dens φ) t ≤ 1 by linarith [H.w0]) j0
        linarith
      exact kk.trans m)
  -- `k ≤ .40` from height `.35`
  have k40 : 0.35 ≤ Qp a b (dens φ) t → Pp a b (dens φ) t ≤ 0.444 →
      sl a (dens φ) t - sl b (dens φ) t ≤ 0.4 := by
    intro c d
    have dd : 0 < 1.082 + 0.5 * (Pp a b (dens φ) t - 0.34) := by linarith
    have j1 : 1 - 2 * Qp a b (dens φ) t / (1.082 + 0.5 * (Pp a b (dens φ) t - 0.34)) ≤ 0.39 := by
      have : 0.61 ≤ 2 * Qp a b (dens φ) t / (1.082 + 0.5 * (Pp a b (dens φ) t - 0.34)) := by
        rw [le_div_iff₀ dd]; linarith
      linarith
    have j0 : 0 ≤ 1 - 2 * Qp a b (dens φ) t / (1.082 + 0.5 * (Pp a b (dens φ) t - 0.34)) := by
      rw [sub_nonneg, div_le_one dd]; linarith
    refine kk.trans ?_
    rw [div_le_iff₀ (by linarith)]
    have := mul_le_mul_of_nonneg_right (show 1 - sl b (dens φ) t ≤ 0.69 by linarith) j0
    linarith
  have Kbv : ∀ B r0 r1 : ℝ, (B = 0.118 ∧ r0 = 0.385 ∧ r1 = 0.405) ∨ (B = 0.125 ∧ r0 = 0.406 ∧ r1 = 0.427) ∨
      (B = 0.13 ∧ r0 = 0.422 ∧ r1 = 0.442) → b ≤ B → Kj b (-(1 - (1 - a) - b)) ≤ r0 := by
    intro B r0 r1 row bB
    have h := (ps_Kb_next (v := 0) (B := B) (r0 := r0) (r1 := r1) hb bn n0' n1 row bB (by norm_num)).1 le_rfl
    rwa [zero_sub] at h
  rcases le_or_gt (1 - a) 0.13 with nA | nA
  · have Kb := Kbv 0.13 0.422 0.442 (Or.inr (Or.inr ⟨rfl, rfl, rfl⟩)) b1
    have c1 : Pp a b (dens φ) t ≤ 0.45 → Qp a b (dens φ) t ≤ 0.376 - 0.350 * (Pp a b (dens φ) t - 0.34) :=
      fun c => s15_hcA1 hb hab hs p n0 n1 bn b1 nA b1 hP hq0 tt q16 h1.le c
    have c2 : 0.45 ≤ Pp a b (dens φ) t → Qp a b (dens φ) t ≤ 0.330 - 0.44 * (Pp a b (dens φ) t - 0.45) := by
      intro c
      rcases le_total (Pp a b (dens φ) t) 0.5 with d | d
      · exact s15_hcA2 hb hab hs p n0 n1 bn b1 nA b1 hP hq0 tt q16 c d
      · exact s15_hcA3 hb hab hs p n0 n1 bn b1 nA b1 hP hq0 tt q16 d h2
    rcases le_total (Qp a b (dens φ) t) 0.35 with qc | qc
    · rcases le_total (Pp a b (dens φ) t) 0.415 with d | d
      · exact s15_hi_core (K := 0.422) (r := 0.13) n0' n1 hb bn b1 b2 H' h1.le h2 h3 hq w12 w28 hM
          qc (by norm_num) (by norm_num) le_rfl nA Kb Ka92
          (s15_hnumA1 h1.le d)
      rcases le_total (Pp a b (dens φ) t) 0.45 with e | e
      · exact s15_hi_core (K := 0.422) (r := 0.13) n0' n1 hb bn b1 b2 H' h1.le h2 h3 hq w12 w28 hM
          (c1 e) (by linarith) (by norm_num) le_rfl nA Kb Ka92
          (s15_hnumA2 d e)
      · exact s15_hi_core (K := 0.422) (r := 0.13) n0' n1 hb bn b1 b2 H' h1.le h2 h3 hq w12 w28 hM
          (c2 e) (by linarith) (by norm_num) le_rfl nA Kb Ka92
          (s15_hnumA3 e h2)
    · have d : Pp a b (dens φ) t ≤ 0.45 := by
        by_contra c
        have := c2 (by linarith)
        linarith
      have q1 := c1 d
      have e : Pp a b (dens φ) t ≤ 0.415 := by linarith
      have Ka : Kj (1 - (1 - a)) (sl a (dens φ) t - sl b (dens φ) t) ≤ 2.066 + 0.845
          * ((sl a (dens φ) t - sl b (dens φ) t) / (2 - (sl a (dens φ) t - sl b (dens φ) t))) :=
        (s15_Ka n0' n1 (by linarith) Z0 le_rfl).2.2 (k40 qc (by linarith))
      exact s15_hi_core (K := 0.422) (r := 0.13) n0' n1 hb bn b1 b2 H' h1.le h2 h3 hq w12 w28 hM
        q1 (by linarith) (by norm_num) (by norm_num) nA Kb Ka
        (s15_hnumA4 h1.le e)
  · have bb : b ≤ 0.118 := b2 nA
    have Kb := Kbv 0.118 0.385 0.405 (Or.inl ⟨rfl, rfl, rfl⟩) bb
    have c1 : Pp a b (dens φ) t ≤ 0.45 → Qp a b (dens φ) t ≤ 0.383 - 0.319 * (Pp a b (dens φ) t - 0.34) :=
      fun c => s15_hcB1 hb hab hs p n0 n1 bn b1 bb hP hq0 tt q16 h1.le c
    have c2 : 0.45 ≤ Pp a b (dens φ) t → Qp a b (dens φ) t ≤ 0.341 - 0.435 * (Pp a b (dens φ) t - 0.45) := by
      intro c
      rcases le_total (Pp a b (dens φ) t) 0.5 with d | d
      · exact s15_hcB2 hb hab hs p n0 n1 bn b1 bb hP hq0 tt q16 c d
      · exact s15_hcB3 hb hab hs p n0 n1 bn b1 bb hP hq0 tt q16 d h2
    rcases le_total (Qp a b (dens φ) t) 0.35 with qc | qc
    · rcases le_total (Pp a b (dens φ) t) 0.444 with d | d
      · exact s15_hi_core (K := 0.385) (r := 0.15) n0' n1 hb bn b1 b2 H' h1.le h2 h3 hq w12 w28 hM
          qc (by norm_num) (by norm_num) le_rfl n1 Kb Ka92
          (s15_hnumB1 h1.le d)
      rcases le_total (Pp a b (dens φ) t) 0.45 with e | e
      · exact s15_hi_core (K := 0.385) (r := 0.15) n0' n1 hb bn b1 b2 H' h1.le h2 h3 hq w12 w28 hM
          (c1 e) (by linarith) (by norm_num) le_rfl n1 Kb Ka92
          (s15_hnumB2 d e)
      · exact s15_hi_core (K := 0.385) (r := 0.15) n0' n1 hb bn b1 b2 H' h1.le h2 h3 hq w12 w28 hM
          (c2 e) (by linarith) (by norm_num) le_rfl n1 Kb Ka92
          (s15_hnumB3 e h2)
    · have d : Pp a b (dens φ) t ≤ 0.45 := by
        by_contra c
        have := c2 (by linarith)
        linarith
      have q1 := c1 d
      have e : Pp a b (dens φ) t ≤ 0.444 := by linarith
      have Ka : Kj (1 - (1 - a)) (sl a (dens φ) t - sl b (dens φ) t) ≤ 2.066 + 0.799
          * ((sl a (dens φ) t - sl b (dens φ) t) / (2 - (sl a (dens φ) t - sl b (dens φ) t))) := by
        have k4 := k40 qc e
        have h := (ps_Ka_next (n := 1 - a) (k := sl a (dens φ) t - sl b (dens φ) t) (by linarith)
          (by linarith) x0).1 (by linarith)
        exact h.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_right (by linarith) Z0))
      exact s15_hi_core (K := 0.385) (r := 0.15) n0' n1 hb bn b1 b2 H' h1.le h2 h3 hq w12 w28 hM
        q1 (by linarith) (by norm_num) (by norm_num) n1 Kb Ka
        (s15_hnumB4 h1.le e)

end Smol1
