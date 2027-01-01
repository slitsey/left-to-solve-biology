import Pos.S15k

namespace Smol1
open Real MeasureTheory Set

/-! NEXT-TURN s2, with the ONE-SWITCH replacement for small `b`. -/

/-- `A²/E(A)` increases: `E` concave in `A` and nonnegative at zero -/
lemma s15_quot0 {c s d G A A1 : ℝ} (G0 : 0 < G) (G1 : G ≤ 1) (F0 : 0 ≤ c + s ^ 2 - d ^ 2 / G)
    (A0 : 0 ≤ A) (AA : A ≤ A1) (A10 : 0 < A1) (Es : 0 < c + (A1 + s) ^ 2 - (A1 + d) ^ 2 / G) :
    A ^ 2 * (c + (A1 + s) ^ 2 - (A1 + d) ^ 2 / G) ≤ A1 ^ 2 * (c + (A + s) ^ 2 - (A + d) ^ 2 / G) := by
  set F : ℝ → ℝ := fun x => c + (x + s) ^ 2 - (x + d) ^ 2 / G with hF
  have key : F A = (A / A1) * F A1 + (1 - A / A1) * F 0 + (A / A1) * (1 - A / A1) * A1 ^ 2 * (1 / G - 1) := by
    simp only [hF]; field_simp; ring
  have t0 : 0 ≤ A / A1 := div_nonneg A0 A10.le
  have t1 : A / A1 ≤ 1 := (div_le_one A10).2 AA
  have F00 : 0 ≤ F 0 := by simp only [hF, zero_add]; exact F0
  have G2 : 0 ≤ 1 / G - 1 := by
    rw [sub_nonneg, le_div_iff₀ G0]; linarith
  have conc : (A / A1) * F A1 ≤ F A := by
    rw [key]
    have h1 := mul_nonneg (sub_nonneg.2 t1) F00
    have h2 := mul_nonneg (mul_nonneg (mul_nonneg t0 (sub_nonneg.2 t1)) (sq_nonneg A1)) G2
    linarith
  have h3 : (A / A1) ^ 2 * F A1 ≤ F A := by
    refine le_trans (mul_le_mul_of_nonneg_right ?_ Es.le) conc
    rw [sq]; exact mul_le_of_le_one_left t0 t1
  have h4 := mul_le_mul_of_nonneg_left h3 (sq_nonneg A1)
  have e : A1 ^ 2 * ((A / A1) ^ 2 * F A1) = A ^ 2 * F A1 := by field_simp
  rw [e] at h4
  exact h4

/-- `D(d,B) ≥ D(d₀, 1.015 P)` (ONE-SWITCH, the small change in `B`) -/
lemma s15_oneB {A B P d d0 G : ℝ} (G0 : 0.28 ≤ G) (A0 : 0 ≤ A) (A1 : A ≤ 0.125) (P15 : 0.15 ≤ P) (P34 : P ≤ 0.34)
    (PB : P ≤ B) (d00 : 0.732 ≤ d0) (d01 : d0 ≤ 0.74) (dd : d0 ≤ d) (d1 : d ≤ 1)
    (small : B < 1.015 * P → d0 ≤ d - 0.04) :
    2 * (d0 + 0.12) * (1.015 * P) + (A + 2 * (1.015 * P)) ^ 2 - (A + 0.12 + 2 * (1 - d0) * (1.015 * P)) ^ 2 / G
      ≤ 2 * (d + 0.12) * B + (A + 2 * B) ^ 2 - (A + 0.12 + 2 * (1 - d) * B) ^ 2 / G := by
  have Gp : 0 < G := by linarith
  have B0 : 0 ≤ B := by linarith
  have e0 : 0 ≤ 1 - d0 := by linarith
  have nn : 0 ≤ A + 0.12 + 2 * (1 - d) * B := by
    have := mul_nonneg (show 0 ≤ 2 * (1 - d) by linarith) B0
    linarith
  rcases le_or_gt (1.015 * P) B with c | c
  · set Bs := 1.015 * P with hBs
    have Bs0 : 0 ≤ Bs := by linarith
    have Bsu : Bs ≤ 0.3451 := by linarith
    -- increase `d`
    have h1 : 2 * (d0 + 0.12) * B + (A + 2 * B) ^ 2 - (A + 0.12 + 2 * (1 - d0) * B) ^ 2 / G
        ≤ 2 * (d + 0.12) * B + (A + 2 * B) ^ 2 - (A + 0.12 + 2 * (1 - d) * B) ^ 2 / G := by
      have a := mul_le_mul_of_nonneg_right dd B0
      have b : (A + 0.12 + 2 * (1 - d) * B) ^ 2 / G ≤ (A + 0.12 + 2 * (1 - d0) * B) ^ 2 / G := by
        refine div_le_div_of_nonneg_right (pow_le_pow_left₀ nn ?_ 2) Gp.le
        have := mul_le_mul_of_nonneg_right (show 1 - d ≤ 1 - d0 by linarith) B0
        linarith
      linarith
    -- increase `B`
    refine le_trans ?_ h1
    set e := 1 - d0 with he
    have e1 : e ≤ 0.268 := by linarith
    have key : (A + 0.12 + 2 * e * B) ^ 2 / G - (A + 0.12 + 2 * e * Bs) ^ 2 / G
        ≤ (B - Bs) * (2 * (d0 + 0.12) + 4 * A + 4 * (B + Bs)) := by
      rw [div_sub_div_same, div_le_iff₀ Gp]
      have e2 : (A + 0.12 + 2 * e * B) ^ 2 - (A + 0.12 + 2 * e * Bs) ^ 2
          = (B - Bs) * (2 * e * (2 * A + 0.24 + 2 * e * (B + Bs))) := by ring
      rw [e2, mul_assoc (B - Bs)]
      refine mul_le_mul_of_nonneg_left ?_ (by linarith)
      have f1 : 2 * A + 0.24 + 2 * e * (B + Bs) ≤ 2 * A + 0.24 + 0.536 * (B + Bs) := by
        have := mul_le_mul_of_nonneg_right (show 2 * e ≤ 0.536 by linarith) (show 0 ≤ B + Bs by linarith)
        linarith
      have f2 : 2 * e * (2 * A + 0.24 + 2 * e * (B + Bs)) ≤ 0.536 * (2 * A + 0.24 + 0.536 * (B + Bs)) := by
        refine mul_le_mul (by linarith) f1 ?_ (by norm_num)
        have := mul_nonneg (mul_nonneg (show (0:ℝ) ≤ 2 by norm_num) e0) (show 0 ≤ B + Bs by linarith)
        linarith
      have f3 : 0 ≤ 2 * (d0 + 0.12) + 4 * A + 4 * (B + Bs) := by linarith
      have f4 := mul_le_mul_of_nonneg_left G0 f3
      linarith
    have sq : (B - Bs) * (2 * (d0 + 0.12) + 4 * A + 4 * (B + Bs))
        = 2 * (d0 + 0.12) * B + (A + 2 * B) ^ 2 - (2 * (d0 + 0.12) * Bs + (A + 2 * Bs) ^ 2) := by ring
    linarith
  · have dd4 := small c
    have t1 : 2 * (d0 + 0.12) * (1.015 * P) + 0.054 * P ≤ 2 * (d + 0.12) * B := by
      have a := mul_le_mul (show d0 + 0.16 ≤ d + 0.12 by linarith) PB (by linarith) (by linarith)
      have b := mul_le_mul_of_nonneg_right (show 1.015 * (d0 + 0.12) + 0.027 ≤ d0 + 0.16 by linarith)
        (show 0 ≤ P by linarith)
      linarith
    have t2 : (A + 2 * (1.015 * P)) ^ 2 ≤ (A + 2 * B) ^ 2 + 0.054 * P := by
      have e : (A + 2 * (1.015 * P)) ^ 2 - (A + 2 * B) ^ 2
          = (2 * (1.015 * P) - 2 * B) * (2 * A + 2 * (1.015 * P) + 2 * B) := by ring
      have f := mul_le_mul (show 2 * (1.015 * P) - 2 * B ≤ 0.03 * P by linarith)
        (show 2 * A + 2 * (1.015 * P) + 2 * B ≤ 1.8 by linarith) (by linarith) (by linarith)
      linarith
    have t3 : (A + 0.12 + 2 * (1 - d) * B) ^ 2 / G ≤ (A + 0.12 + 2 * (1 - d0) * (1.015 * P)) ^ 2 / G := by
      refine div_le_div_of_nonneg_right (pow_le_pow_left₀ nn ?_ 2) Gp.le
      have := mul_le_mul (show 1 - d ≤ 1 - d0 by linarith) c.le B0 e0
      linarith
    linarith

/-- `q (2.066 + E max 0 z(q))` is below the same expression at the ceiling `Q` -/
lemma s15_tmono {q Q N W E : ℝ} (q0 : 0 < q) (q37 : 0.37 ≤ q) (qQ : q ≤ Q) (Q4 : Q ≤ 0.4143) (N0 : 0.98 ≤ N)
    (N1 : N ≤ 1.072) (W0 : 0 ≤ W) (W1 : W ≤ 0.32) (E0 : 0 ≤ E) (E1 : E ≤ 0.845)
    (z0 : 0 ≤ (((0.94 - W) * (1 - 2 * Q / N) - 0.06) / (1.06 + (0.06 + W) * (1 - 2 * Q / N)))) :
    q * (2.066 + E * max 0 (((0.94 - W) * (1 - 2 * q / N) - 0.06) / (1.06 + (0.06 + W) * (1 - 2 * q / N)))) ≤ Q * (2.066 + E * (((0.94 - W) * (1 - 2 * Q / N) - 0.06) / (1.06 + (0.06 + W) * (1 - 2 * Q / N)))) := by
  have Np : 0 < N := by linarith
  set j := 1 - 2 * q / N with hj
  set J := 1 - 2 * Q / N with hJ
  have jJ : j - J = 2 * (Q - q) / N := by rw [hj, hJ]; ring
  have J0 : 0 ≤ J := by
    have : 2 * Q / N ≤ 1 := by rw [div_le_one Np]; linarith
    linarith
  have Jj : J ≤ j := by
    have : 0 ≤ 2 * (Q - q) / N := div_nonneg (by linarith) Np.le
    linarith
  have j0 : 0 ≤ j := J0.trans Jj
  clear_value j J
  have Dj : 1.06 ≤ 1.06 + (0.06 + W) * j := le_add_of_nonneg_right (mul_nonneg (by linarith) j0)
  have DJ : 1.06 ≤ 1.06 + (0.06 + W) * J := le_add_of_nonneg_right (mul_nonneg (by linarith) J0)
  set z := ((0.94 - W) * j - 0.06) / (1.06 + (0.06 + W) * j) with hz
  set zQ := ((0.94 - W) * J - 0.06) / (1.06 + (0.06 + W) * J) with hzQ
  have zd : z - zQ ≤ j - J := by
    have e : z - zQ = (1 - W) * (j - J) / ((1.06 + (0.06 + W) * j) * (1.06 + (0.06 + W) * J)) := by
      have a : 1.06 + (0.06 + W) * j ≠ 0 := by linarith
      have b : 1.06 + (0.06 + W) * J ≠ 0 := by linarith
      rw [hz, hzQ, div_sub_div _ _ a b]
      congr 1
      ring
    rw [e, div_le_iff₀ (mul_pos (by linarith) (by linarith))]
    have DD : 1 ≤ (1.06 + (0.06 + W) * j) * (1.06 + (0.06 + W) * J) :=
      one_le_mul_of_one_le_of_one_le (by linarith) (by linarith)
    have := mul_le_mul (show 1 - W ≤ 1 by linarith) (le_refl (j - J)) (by linarith) (by norm_num)
    have := le_mul_of_one_le_right (show 0 ≤ j - J by linarith) DD
    linarith
  clear_value z zQ
  have m : max 0 z ≤ zQ + (j - J) := max_le (by linarith) (by linarith)
  have m1 := mul_le_mul_of_nonneg_left m (mul_nonneg q0.le E0)
  have m2 : q * E * (j - J) ≤ 2.066 * (Q - q) := by
    have e : q * E * (j - J) = (2 * q * E / N) * (Q - q) := by rw [jJ]; ring
    rw [e]
    refine mul_le_mul_of_nonneg_right ?_ (by linarith)
    rw [div_le_iff₀ Np]
    have := mul_le_mul (show q ≤ 0.4143 by linarith) E1 E0 (by norm_num)
    linarith
  have m3 := mul_le_mul_of_nonneg_right qQ (mul_nonneg E0 z0)
  linarith

/-- the argument of `K_a` at the shift `-.12` -/
lemma s15_tk {u w W j : ℝ} (j0 : 0 ≤ j) (w1 : w < 1) (j31 : j ≤ 0.31) (k0 : 0 ≤ u - w) (Ww : W ≤ w) (W1 : W ≤ 0.32)
    (W0 : 0 ≤ W)
    (hk : u - w ≤ 2 * (1 - w) * j / (1 + j)) :
    u - w + (-0.12) ≤ 0.36 ∧ (u - w + (-0.12)) / (2 - (u - w + (-0.12)))
      ≤ max 0 (((0.94 - W) * j - 0.06) / (1.06 + (0.06 + W) * j)) := by
  set x := u - w + (-0.12) with hx
  set x1 := 2 * (1 - W) * j / (1 + j) - 0.12 with hx1
  have xx1 : x ≤ x1 := by
    have : 2 * (1 - w) * j / (1 + j) ≤ 2 * (1 - W) * j / (1 + j) :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith) j0) (by linarith)
    linarith
  have x136 : x1 ≤ 0.36 := by
    have : 2 * (1 - W) * j / (1 + j) ≤ 0.48 := by
      rw [div_le_iff₀ (by linarith)]
      have := mul_le_mul_of_nonneg_right (show 1 - W ≤ 1 by linarith) j0
      linarith
    linarith
  have a : 1 + j ≠ 0 := by linarith
  have e1 : x1 = (2 * (1 - W) * j - 0.12 * (1 + j)) / (1 + j) := by
    rw [hx1, eq_div_iff a, sub_mul, div_mul_cancel₀ _ a]
  have e2 : 2 - x1 = (2 * (1.06 + (0.06 + W) * j)) / (1 + j) := by
    rw [hx1, eq_div_iff a]
    have := div_mul_cancel₀ (2 * (1 - W) * j) a
    linear_combination (-1 : ℝ) * this
  have D : 0 < 1.06 + (0.06 + W) * j := by
    by_contra c
    have h2 : 2 - x1 ≤ 0 := by
      rw [e2]; exact div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)
    linarith
  refine ⟨xx1.trans x136, ?_⟩
  have h1 : x / (2 - x) ≤ x1 / (2 - x1) := by
    rw [div_le_div_iff₀ (by linarith) (by linarith)]; linarith
  have e : x1 / (2 - x1) = ((0.94 - W) * j - 0.06) / (1.06 + (0.06 + W) * j) := by
    rw [e2, e1, div_div_div_cancel_right₀ a,
      div_eq_div_iff (ne_of_gt (show (0:ℝ) < 2 * (1.06 + (0.06 + W) * j) by linarith)) (ne_of_gt D)]
    ring
  exact le_trans (h1.trans_eq e) (le_max_right _ _)

set_option maxHeartbeats 400000 in
/-- NEXT-TURN s2 (1): the reduction of the sign with `v = -.12` -/
lemma s15_tred {n b P q u w M Q ql N E K r l W d0 G : ℝ} (n0 : 0.1 ≤ n) (n1 : n ≤ 0.15) (b0 : 0 < b) (bn : b < n)
    (b1 : b ≤ 0.13) (H : Adm (1 - n) b P q u w M) (P15 : 0.15 ≤ P) (P34 : P ≤ 0.34)
    (ql0 : 0.37 ≤ ql) (qlq : ql ≤ q) (qQ : q ≤ Q) (Q4 : Q ≤ 0.4143) (N0 : 0.98 ≤ N) (N1 : N ≤ 1.072) (MN : M ^ n ≤ N)
    (W0 : 0 ≤ W) (W1 : W ≤ 0.32) (Ww : W ≤ w) (w11 : w ≤ 1.11 * P) (nr : n ≤ r) (ln : l ≤ n)
    (E0 : 0 ≤ E) (E1 : E ≤ 0.845)
    (Ka : ∀ x Z : ℝ, -0.12 ≤ x → x ≤ 0.36 → 0 ≤ Z → x / (2 - x) ≤ Z → Kj (1 - n) x ≤ 2.066 + E * Z)
    (Kb : Kj b (-0.12 - (1 - n - b)) ≤ K)
    (d00 : 0.732 ≤ d0) (d01 : d0 ≤ 0.74) (dd : d0 ≤ 1 - n - b)
    (Gl : G ≤ l - 0.12 + (1 - 1.11 * P) * ql / (N - ql)) (G0 : 0.28 ≤ G) (G1 : G ≤ 1)
    (z0 : 0 ≤ ((0.94 - W) * (1 - 2 * Q / N) - 0.06) / (1.06 + (0.06 + W) * (1 - 2 * Q / N)))
    (F0 : 0 ≤ 2 * (d0 + 0.12) * (1.015 * P) + (2.03 * P) ^ 2 - (0.12 + (1 - d0) * (2.03 * P)) ^ 2 / G)
    (Den : 0 < 2 * (d0 + 0.12) * (1.015 * P) + (2.01 * r * Q + 2.03 * P) ^ 2
      - (2.01 * r * Q + (0.12 + (1 - d0) * (2.03 * P))) ^ 2 / G)
    (num : Q * (2.066 + E * (((0.94 - W) * (1 - 2 * Q / N) - 0.06) / (1.06 + (0.06 + W) * (1 - 2 * Q / N)))) + K * P
      + (2.01 * r * Q) ^ 2 / (2 * (d0 + 0.12) * (1.015 * P) + (2.01 * r * Q + 2.03 * P) ^ 2
        - (2.01 * r * Q + (0.12 + (1 - d0) * (2.03 * P))) ^ 2 / G) < 1) :
    s15_R n b P q u w (-0.12) := by
  have P0 := H.P0
  have q0 := H.Q0
  have w0 := H.w0
  have wu := H.wu
  have u1 := H.u1
  have g0 : 0 < 1 - u := by linarith
  have l0 : 0 < 1 - w := by linarith
  have Np : 0 < N := by linarith
  have k0 : 0 ≤ u - w := by linarith
  have I1 : q * (2 - u - w) ≤ M ^ n * (1 - u) := by
    have := H.I1; rwa [show 1 - (1 - n) = n by ring] at this
  have IN : q * (2 - u - w) ≤ N * (1 - u) := I1.trans (mul_le_mul_of_nonneg_right MN g0.le)
  have hk := s15_k wu u1 Np (by linarith) IN
  set j := 1 - 2 * q / N with hj
  set J := 1 - 2 * Q / N with hJ
  have jJ : j - J = 2 * (Q - q) / N := by rw [hj, hJ]; ring
  have J0 : 0 ≤ J := by
    have : 2 * Q / N ≤ 1 := by rw [div_le_one Np]; linarith
    linarith
  have Jj : J ≤ j := by
    have : 0 ≤ 2 * (Q - q) / N := div_nonneg (by linarith) Np.le
    linarith
  have j31 : j ≤ 0.31 := by
    have : 0.69 ≤ 2 * q / N := by rw [le_div_iff₀ Np]; linarith
    linarith
  have j0 : 0 ≤ j := J0.trans Jj
  set zQ := ((0.94 - W) * J - 0.06) / (1.06 + (0.06 + W) * J) with hzQ
  have mono := s15_tmono (q := q) (Q := Q) (N := N) (W := W) (E := E) q0 (ql0.trans qlq) qQ Q4 N0 N1 W0 W1 E0 E1 z0
  set x := u - w + (-0.12) with hx
  obtain ⟨x36, zx⟩ := s15_tk (u := u) (w := w) (W := W) (j := j) j0 (by linarith) j31 k0 Ww
    W1 W0 hk
  rw [← hx] at x36 zx
  have qKa : q * Kj (1 - n) x ≤ Q * (2.066 + E * zQ) :=
    (mul_le_mul_of_nonneg_left (Ka x _ (by linarith) x36 (le_max_left _ _) zx) q0.le).trans mono
  have PKb : P * Kj b (-0.12 - (1 - n - b)) ≤ K * P := by
    rw [mul_comm K]; exact mul_le_mul_of_nonneg_left Kb P0.le
  -- `A` and `B`
  obtain ⟨A0', A1', _, _, _, hB⟩ := ps_AB (n := n) (b := b) (q := q) (P := P) (by linarith) n1 b0 bn q0.le P0.le
  unfold s15_R
  set A := (1 - (1 - n) ^ 2) * q / Gamma (2 - (1 - n)) with hA
  set B := (1 - b ^ 2) * P / Gamma (2 - b) with hBd
  simp only
  rw [← hx]
  have Apos : 0 < A := lt_of_lt_of_le (by have := mul_pos (show (0:ℝ) < n by linarith) q0; linarith) A0'
  set a := 2.01 * r * Q with ha
  have AA : A ≤ a := by
    have := mul_le_mul nr qQ q0.le (by linarith : (0:ℝ) ≤ r)
    have e : 2.01 * n * q = 2.01 * (n * q) := by ring
    have e' : a = 2.01 * (r * Q) := by rw [ha]; ring
    linarith
  have a0 : 0 < a := lt_of_lt_of_le Apos AA
  have A125 : A ≤ 0.125 := by
    have := mul_le_mul n1 (show q ≤ 0.4143 by linarith) q0.le (by norm_num : (0:ℝ) ≤ 0.15)
    have e : 2.01 * n * q = 2.01 * (n * q) := by ring
    linarith
  have BP : P ≤ B := le_trans (le_mul_of_one_le_left P0.le (by linarith)) (hB b1).1
  have Gp : 0 < G := by linarith
  -- `G ≤ n + g + v`
  have Gn : G ≤ n + (1 - u) + (-0.12) := by
    have g1 : (1 - 1.11 * P) * ql / (N - ql) ≤ 1 - u := by
      rw [div_le_iff₀ (by linarith)]
      have h1 := mul_le_mul (show 1 - 1.11 * P ≤ 1 - w by linarith) qlq (by linarith) l0.le
      have h2 := mul_le_mul_of_nonneg_left (show N - q ≤ N - ql by linarith) g0.le
      linarith
    linarith
  have J1 : 0 < n + (1 - u) + (-0.12) := lt_of_lt_of_le Gp Gn
  -- the sign
  set Den' := 2 * (d0 + 0.12) * (1.015 * P) + (a + 2.03 * P) ^ 2 - (a + (0.12 + (1 - d0) * (2.03 * P))) ^ 2 / G
    with hDen
  set Eq := 2 * (d0 + 0.12) * (1.015 * P) + (A + 2.03 * P) ^ 2 - (A + (0.12 + (1 - d0) * (2.03 * P))) ^ 2 / G
    with hEq
  have quot := s15_quot0 (c := 2 * (d0 + 0.12) * (1.015 * P)) (s := 2.03 * P) (d := 0.12 + (1 - d0) * (2.03 * P))
    (G := G) Gp G1 F0 Apos.le AA a0 (by rw [← hDen]; exact Den)
  rw [← hDen, ← hEq] at quot
  set D1 := 1 - Q * (2.066 + E * zQ) - K * P with hD1
  set D := 1 - q * Kj (1 - n) x - P * Kj b (-0.12 - (1 - n - b)) with hD
  clear_value A B
  have DD : D1 ≤ D := by rw [hD, hD1]; linarith
  have lt1 : a ^ 2 / Den' < D1 := by rw [hD1]; linarith
  have D10 : 0 < D1 := lt_of_le_of_lt (div_nonneg (sq_nonneg _) Den.le) lt1
  have D0 : 0 < D := lt_of_lt_of_le D10 DD
  clear_value D D1 Den' Eq
  rw [div_lt_iff₀ Den] at lt1
  have Eq0 : 0 < Eq := by
    have h1 : 0 < a ^ 2 * Eq := lt_of_lt_of_le (mul_pos (pow_pos Apos 2) Den) quot
    exact pos_of_mul_pos_right h1 (sq_nonneg _)
  have AE : A ^ 2 < D1 * Eq := by
    have h := mul_lt_mul_of_pos_right lt1 Eq0
    have h' : A ^ 2 * Den' < D1 * Eq * Den' := by linarith
    exact lt_of_mul_lt_mul_right h' Den.le
  have ex : Eq ≤ 2 * (1 - n - b) * B + (A + 2 * B) ^ 2 - 2 * (-0.12) * B
      - (A + 2 * (1 - (1 - n - b)) * B - (-0.12)) ^ 2 / (n + (1 - u) + (-0.12)) := by
    have small : B < 1.015 * P → d0 ≤ 1 - n - b - 0.04 := by
      intro c
      have bs : b ≤ 0.07 := by
        by_contra h
        have := mul_lt_mul_of_pos_right (show (1.015:ℝ) < 1 + 0.22 * b by linarith [not_le.1 h]) P0
        linarith [(hB b1).1]
      linarith
    have o := s15_oneB (A := A) (B := B) (P := P) (d := 1 - n - b) (d0 := d0) (G := G) G0 Apos.le A125 P15 P34 BP
      d00 d01 dd (by linarith) small
    have e1 : A + 0.12 + 2 * (1 - d0) * (1.015 * P) = A + (0.12 + (1 - d0) * (2.03 * P)) := by ring
    have e2 : 2 * (1.015 * P) = 2.03 * P := by ring
    rw [e1, e2, ← hEq] at o
    have nn : 0 ≤ A + 0.12 + 2 * (1 - (1 - n - b)) * B := by
      have := mul_nonneg (show 0 ≤ 2 * (1 - (1 - n - b)) by linarith) (le_trans P0.le BP)
      linarith [Apos]
    have h := div_le_div_of_nonneg_left (sq_nonneg (A + 0.12 + 2 * (1 - (1 - n - b)) * B)) Gp Gn
    have e3 : A + 2 * (1 - (1 - n - b)) * B - (-0.12) = A + 0.12 + 2 * (1 - (1 - n - b)) * B := by ring
    rw [e3]
    linarith
  refine ⟨D0, J1, ?_⟩
  rw [div_lt_iff₀ D0]
  exact lt_of_lt_of_le AE (mul_comm D1 Eq ▸ mul_le_mul ex DD D10.le (le_trans Eq0.le ex))

end Smol1
