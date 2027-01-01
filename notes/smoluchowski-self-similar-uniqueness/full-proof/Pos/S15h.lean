import Pos.S15f

namespace Smol1
open Real MeasureTheory Set

/-! NEXT-CONTACT: `.72 n ≤ P ≤ .15`, `q > .30`, shift zero. -/

/-- `A²/E(A)` increases: `E` concave in `A` and nonnegative at zero -/
lemma s15_quot {c s d G A A1 : ℝ} (G0 : 0 < G) (G1 : G ≤ 1) (c0 : 0 ≤ c) (E0 : 0 ≤ s ^ 2 - d ^ 2 / G)
    (A0 : 0 ≤ A) (AA : A ≤ A1) (A10 : 0 < A1) (Es : 0 < c + (A1 + s) ^ 2 - (A1 + d) ^ 2 / G) :
    A ^ 2 * (c + (A1 + s) ^ 2 - (A1 + d) ^ 2 / G) ≤ A1 ^ 2 * (c + (A + s) ^ 2 - (A + d) ^ 2 / G) := by
  set F : ℝ → ℝ := fun x => c + (x + s) ^ 2 - (x + d) ^ 2 / G with hF
  have key : F A = (A / A1) * F A1 + (1 - A / A1) * F 0 + (A / A1) * (1 - A / A1) * A1 ^ 2 * (1 / G - 1) := by
    simp only [hF]; field_simp; ring
  have t0 : 0 ≤ A / A1 := div_nonneg A0 A10.le
  have t1 : A / A1 ≤ 1 := (div_le_one A10).2 AA
  have F0 : 0 ≤ F 0 := by simp only [hF, zero_add]; linarith
  have G2 : 0 ≤ 1 / G - 1 := by
    rw [sub_nonneg, le_div_iff₀ G0]; linarith
  have conc : (A / A1) * F A1 ≤ F A := by
    rw [key]
    have h1 := mul_nonneg (sub_nonneg.2 t1) F0
    have h2 := mul_nonneg (mul_nonneg (mul_nonneg t0 (sub_nonneg.2 t1)) (sq_nonneg A1)) G2
    linarith
  have h3 : (A / A1) ^ 2 * F A1 ≤ F A := by
    refine le_trans (mul_le_mul_of_nonneg_right ?_ Es.le) conc
    rw [sq]; exact mul_le_of_le_one_left t0 t1
  have h4 := mul_le_mul_of_nonneg_left h3 (sq_nonneg A1)
  have e : A1 ^ 2 * ((A / A1) ^ 2 * F A1) = A ^ 2 * F A1 := by field_simp
  rw [e] at h4
  exact h4

/-- the envelope for `q K_a(k)` increases in `q` -/
lemma s15_envmono {q q1 W N E : ℝ} (q0 : 0 < q) (qq : q ≤ q1) (q41 : q1 ≤ 0.415) (W0 : 0 ≤ W) (W1 : W ≤ 1)
    (N0 : 0.9 ≤ N) (E0 : 0 ≤ E) (E1 : E ≤ 0.92) :
    q * (2.066 + E * ((1 - W) * (1 - 2 * q / N) / (1 + W * (1 - 2 * q / N))))
      ≤ q1 * (2.066 + E * ((1 - W) * (1 - 2 * q1 / N) / (1 + W * (1 - 2 * q1 / N)))) := by
  have Np : 0 < N := by linarith
  have j : ∀ x, 0 ≤ x → x ≤ q1 → 0 ≤ 1 - 2 * x / N := fun x _ h => by
    rw [sub_nonneg, div_le_one Np]; linarith
  set J := 1 - 2 * q / N with hJ
  set J1 := 1 - 2 * q1 / N with hJ1
  have J0 : 0 ≤ J1 := j q1 (by linarith) le_rfl
  have dJ : J - J1 = 2 * (q1 - q) / N := by rw [hJ, hJ1]; ring
  have JJ : J1 ≤ J := by
    have : 0 ≤ 2 * (q1 - q) / N := div_nonneg (by linarith) Np.le
    linarith
  have d1 : 1 ≤ 1 + W * J := le_add_of_nonneg_right (mul_nonneg W0 (le_trans J0 JJ))
  have d2 : 1 ≤ 1 + W * J1 := le_add_of_nonneg_right (mul_nonneg W0 J0)
  have zd : (1 - W) * J / (1 + W * J) - (1 - W) * J1 / (1 + W * J1) ≤ J - J1 := by
    have e : (1 - W) * J / (1 + W * J) - (1 - W) * J1 / (1 + W * J1)
        = (1 - W) * (J - J1) / ((1 + W * J) * (1 + W * J1)) := by
      have a : 1 + W * J ≠ 0 := by linarith
      have b : 1 + W * J1 ≠ 0 := by linarith
      field_simp
      ring
    rw [e, div_le_iff₀ (by positivity)]
    have h1 : (1:ℝ) ≤ (1 + W * J) * (1 + W * J1) := one_le_mul_of_one_le_of_one_le d1 d2
    have h2 : (1 - W) * (J - J1) ≤ J - J1 := mul_le_of_le_one_left (by linarith) (by linarith)
    exact h2.trans (le_mul_of_one_le_right (by linarith) h1)
  have z10 : 0 ≤ (1 - W) * J1 / (1 + W * J1) := div_nonneg (mul_nonneg (by linarith) J0) (by linarith)
  have qd : q * (J - J1) ≤ 0.93 * (q1 - q) := by
    rw [dJ, mul_div_assoc', div_le_iff₀ Np]
    have := mul_le_mul_of_nonneg_right (show 2 * q ≤ 0.93 * N by linarith) (show 0 ≤ q1 - q by linarith)
    linarith
  set z := (1 - W) * J / (1 + W * J) with hz
  set z1 := (1 - W) * J1 / (1 + W * J1) with hz1
  have h1 := mul_le_mul_of_nonneg_left zd q0.le
  have h2 : q * z - q1 * z1 ≤ 0.93 * (q1 - q) := by
    have e : q * z - q1 * z1 = q * (z - z1) - (q1 - q) * z1 := by ring
    rw [e]
    have := mul_nonneg (show 0 ≤ q1 - q by linarith) z10
    linarith
  have h3 : E * (q * z - q1 * z1) ≤ 0.92 * (0.93 * (q1 - q)) := by
    rcases le_total (q * z - q1 * z1) 0 with c | c
    · exact (mul_nonpos_of_nonneg_of_nonpos E0 c).trans (by linarith)
    · exact mul_le_mul E1 h2 c (by norm_num)
  linarith

set_option maxHeartbeats 400000 in
/-- one row of the NEXT-CONTACT table -/
lemma s15_row {n b P q u w M q1 N E G K ε A1 : ℝ} (n0 : 0.10 ≤ n) (n1 : n ≤ 0.15) (b0 : 0 < b) (bn : b < n)
    (b1 : b ≤ 0.13) (b2 : 0.13 < n → b ≤ 0.118) (H : Adm (1 - n) b P q u w M)
    (P1 : 0.072 ≤ P) (P2 : P ≤ 0.15) (w28 : P - 0.028 ≤ w) (q30 : 0.30 ≤ q) (qq : q ≤ q1) (q41 : q1 ≤ 0.415)
    (N0 : 0.9 ≤ N) (MN : M ^ n ≤ N) (E0 : 0 ≤ E) (E1 : E ≤ 0.92)
    (Ka : Kj (1 - n) (u - w) ≤ 2.066 + E * ((u - w) / (2 - (u - w))))
    (G0 : 0 < G) (G1 : G ≤ 1) (Gg : G ≤ n + (1 - u)) (eG : ε ≤ G) (eH : ε ≤ 1 / 2) (ne : n + b ≤ ε)
    (Kb : Kj b (-(1 - n - b)) ≤ K) (K0 : 0 ≤ K) (AA : 2.01 * n * q ≤ A1) (A10 : 0 < A1) (A13 : A1 ≤ 0.13)
    (Es : 0 < 1.5 * P + (A1 + 2.03 * P) ^ 2 - (A1 + ε * (2.03 * P)) ^ 2 / G)
    (num : A1 ^ 2 < (1 - q1 * (2.066 + E * ((1 - (P - 0.028)) * (1 - 2 * q1 / N)
        / (1 + (P - 0.028) * (1 - 2 * q1 / N)))) - K * P)
      * (1.5 * P + (A1 + 2.03 * P) ^ 2 - (A1 + ε * (2.03 * P)) ^ 2 / G)) :
    s15_R n b P q u w 0 := by
  have P0 := H.P0
  have q0 := H.Q0
  have w0 := H.w0
  have wu := H.wu
  have u1 := H.u1
  have g0 : 0 < 1 - u := by linarith
  have l0 : 0 < 1 - w := by linarith
  have h0 : 0 < 2 - u - w := by linarith
  have k0 : 0 ≤ u - w := by linarith
  have Np : 0 < N := by linarith
  have I1 : q * (2 - u - w) ≤ M ^ n * (1 - u) := by
    have := H.I1; rwa [show 1 - (1 - n) = n by ring] at this
  have IN : q * (2 - u - w) ≤ N * (1 - u) := I1.trans (mul_le_mul_of_nonneg_right MN g0.le)
  have hk := s15_k wu u1 Np (by linarith) IN
  obtain ⟨A0', A1', _, _, _, hB⟩ := ps_AB (n := n) (b := b) (q := q) (P := P) (by linarith) n1 b0 bn q0.le P0.le
  unfold s15_R
  set A := (1 - (1 - n) ^ 2) * q / Gamma (2 - (1 - n)) with hA
  set B := (1 - b ^ 2) * P / Gamma (2 - b) with hBd
  clear_value A B
  simp only [zero_add, add_zero, sub_zero, mul_zero, zero_mul, zero_sub]
  have A0 : 0 ≤ A := le_trans (by have := mul_pos (show (0:ℝ) < n by linarith) q0; linarith) A0'
  have AA' : A ≤ A1 := A1'.trans AA
  have BP : P ≤ B := le_trans (le_mul_of_one_le_left P0.le (by linarith)) (hB b1).1
  have J0 : 0 < n + (1 - u) := by linarith
  -- the fraction `z`
  have j0 : 0 ≤ 1 - 2 * q / N := by
    rw [sub_nonneg, div_le_one Np]; linarith
  have W0 : 0 ≤ P - 0.028 := by linarith
  have zz : (u - w) / (2 - (u - w))
      ≤ (1 - (P - 0.028)) * (1 - 2 * q / N) / (1 + (P - 0.028) * (1 - 2 * q / N)) := by
    set j := 1 - 2 * q / N with hj
    have h1 := (le_div_iff₀ (show 0 < 1 + j by linarith)).1 hk
    have d : 0 < 2 - (u - w) := by linarith
    have d2 : 0 < 1 + (P - 0.028) * j := by
      have := mul_nonneg W0 j0; linarith
    rw [div_le_div_iff₀ d d2]
    have m := mul_le_mul_of_nonneg_right w28 (mul_nonneg j0 (show (0:ℝ) ≤ 2 by norm_num))
    nlinarith only [h1, m]
  have env := s15_envmono (W := P - 0.028) (N := N) (E := E) q0 qq q41 W0 (by linarith) N0 E0 E1
  have qKa : q * Kj (1 - n) (u - w) ≤ q1 * (2.066 + E * ((1 - (P - 0.028)) * (1 - 2 * q1 / N)
      / (1 + (P - 0.028) * (1 - 2 * q1 / N)))) := by
    refine le_trans (mul_le_mul_of_nonneg_left (Ka.trans ?_) q0.le) env
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_left zz E0)
  have PKb : P * Kj b (-(1 - n - b)) ≤ K * P := by
    rw [mul_comm K]; exact mul_le_mul_of_nonneg_left Kb P0.le
  set D := 1 - q * Kj (1 - n) (u - w) - P * Kj b (-(1 - n - b)) with hD
  set D1 := 1 - q1 * (2.066 + E * ((1 - (P - 0.028)) * (1 - 2 * q1 / N)
    / (1 + (P - 0.028) * (1 - 2 * q1 / N)))) - K * P with hD1
  have DD : D1 ≤ D := by rw [hD, hD1]; linarith
  have D10 : 0 < D1 := by
    by_contra c
    have := mul_nonpos_of_nonpos_of_nonneg (not_lt.1 c) Es.le
    linarith only [this, num, sq_nonneg A1]
  have D0 : 0 < D := lt_of_lt_of_le D10 DD
  refine ⟨D0, J0, ?_⟩
  rw [div_lt_iff₀ D0]
  -- the two square terms
  set E1s := 1.5 * P + (A1 + 2.03 * P) ^ 2 - (A1 + ε * (2.03 * P)) ^ 2 / G with hE1
  set Eq := 1.5 * P + (A + 2.03 * P) ^ 2 - (A + ε * (2.03 * P)) ^ 2 / G with hEq
  clear_value E1s Eq D D1
  clear hD hD1 hA hBd
  have ε0 : 0 ≤ ε := le_trans (by linarith) ne
  have ε27 : ε ≤ 1 / 2 := eH
  have E00 : 0 ≤ (2.03 * P) ^ 2 - (ε * (2.03 * P)) ^ 2 / G := by
    rw [sub_nonneg, div_le_iff₀ G0, mul_pow, mul_comm _ G]
    refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
    have := mul_le_mul eG ε27 ε0 G0.le
    nlinarith only [this, G0]
  have quot := s15_quot (c := 1.5 * P) (s := 2.03 * P) (d := ε * (2.03 * P)) (G := G) G0 G1 (by linarith) E00 A0 AA'
    A10 (by rw [← hE1]; exact Es)
  rw [← hE1, ← hEq] at quot
  have AE : A ^ 2 < D1 * Eq := by
    have h1 : A ^ 2 * E1s < D1 * Eq * E1s ∨ A = 0 := by
      rcases eq_or_lt_of_le A0 with c | c
      · exact Or.inr c.symm
      left
      have Eq0 : 0 < Eq := by
        have := mul_pos (pow_pos c 2) Es
        by_contra h
        have := mul_nonpos_of_nonneg_of_nonpos (sq_nonneg A1) (not_lt.1 h)
        linarith
      have m := mul_lt_mul_of_pos_right num Eq0
      nlinarith only [quot, m]
    rcases h1 with h | h
    · exact lt_of_mul_lt_mul_right h Es.le
    · have A1E : 0 < Eq := by
        rw [hEq, h]
        simp only [zero_add]
        linarith only [E00, P1]
      rw [h]
      simpa using mul_pos D10 A1E
  have Eq0 : 0 ≤ Eq := by
    by_contra c
    have := mul_nonpos_of_nonneg_of_nonpos D10.le (le_of_lt (not_le.1 c))
    linarith only [this, AE, sq_nonneg A]
  -- `E_q` is below the actual expression
  have ex : Eq ≤ 2 * (1 - n - b) * B + (A + 2 * B) ^ 2 - (A + 2 * (1 - (1 - n - b)) * B) ^ 2 / (n + (1 - u)) := by
    have e1 : A + 2 * (1 - (1 - n - b)) * B = A + 2 * (n + b) * B := by ring
    rw [e1]
    have nb0 : 0 ≤ n + b := by linarith
    have step1 : (A + 2 * (n + b) * B) ^ 2 / (n + (1 - u)) ≤ (A + ε * (2 * B)) ^ 2 / G := by
      have h1 : A + 2 * (n + b) * B ≤ A + ε * (2 * B) := by
        have := mul_le_mul_of_nonneg_right ne (show 0 ≤ 2 * B by linarith)
        linarith
      have h0' : 0 ≤ A + 2 * (n + b) * B := by
        have := mul_nonneg (mul_nonneg (show (0:ℝ) ≤ 2 by norm_num) nb0) (le_trans P0.le BP)
        linarith
      exact div_le_div₀ (sq_nonneg _) (pow_le_pow_left₀ h0' h1 2) G0 Gg
    -- increasing in `B`
    have mono : ∀ B1 B2 : ℝ, 0 ≤ B1 → B1 ≤ B2 →
        (A + 2 * B1) ^ 2 - (A + ε * (2 * B1)) ^ 2 / G ≤ (A + 2 * B2) ^ 2 - (A + ε * (2 * B2)) ^ 2 / G := by
      intro B1 B2 B10 B12
      have key : (A + ε * (2 * B2)) ^ 2 / G - (A + ε * (2 * B1)) ^ 2 / G
          ≤ (A + 2 * B2) ^ 2 - (A + 2 * B1) ^ 2 := by
        rw [div_sub_div_same, div_le_iff₀ G0]
        have e : (A + ε * (2 * B2)) ^ 2 - (A + ε * (2 * B1)) ^ 2
            = ε * (2 * (B2 - B1)) * (2 * A + ε * (2 * (B1 + B2))) := by ring
        have e' : (A + 2 * B2) ^ 2 - (A + 2 * B1) ^ 2 = (2 * (B2 - B1)) * (2 * A + 2 * (B1 + B2)) := by ring
        rw [e, e']
        have f1 : ε * (2 * A + ε * (2 * (B1 + B2))) ≤ G * (2 * A + 2 * (B1 + B2)) := by
          have h1 : ε * (2 * (B1 + B2)) ≤ 2 * (B1 + B2) :=
            mul_le_of_le_one_left (by linarith) (by linarith)
          exact mul_le_mul (by linarith) (by linarith)
            (by have := mul_nonneg ε0 (show 0 ≤ 2 * (B1 + B2) by linarith); linarith) G0.le
        have := mul_le_mul_of_nonneg_left f1 (show 0 ≤ 2 * (B2 - B1) by linarith)
        linarith only [this]
      linarith
    have B0 : 0 ≤ B := le_trans P0.le BP
    have dB : 1.5 * P ≤ 2 * (1 - n - b) * B := by
      have hb22 := (hB b1).1
      have d : 0.75 ≤ (1 - n - b) * (1 + 0.22 * b) := by
        rcases le_or_gt n 0.13 with h | h
        · have m := mul_le_mul_of_nonneg_right (show 0.87 - b ≤ 1 - n - b by linarith)
            (show 0 ≤ 1 + 0.22 * b by linarith)
          nlinarith only [m, b0, b1]
        · have hb := b2 h
          have m := mul_le_mul_of_nonneg_right (show 0.85 - b ≤ 1 - n - b by linarith)
            (show 0 ≤ 1 + 0.22 * b by linarith)
          nlinarith only [m, b0, hb]
      have m1 := mul_le_mul_of_nonneg_right d P0.le
      have m2 := mul_le_mul_of_nonneg_left hb22 (show 0 ≤ 1 - n - b by linarith)
      linarith only [m1, m2]
    rcases le_total (1.015 * P) B with c | c
    · have := mono (1.015 * P) B (by linarith) c
      rw [show 2 * (1.015 * P) = 2.03 * P by ring] at this
      rw [hEq]
      linarith only [this, step1, dB]
    · have gain : 0.06 * P ≤ 2 * (1 - n - b) * B - 1.5 * P := by
        have bs : b ≤ 0.07 := by
          by_contra h
          have := mul_lt_mul_of_pos_right (show (1.015:ℝ) < 1 + 0.22 * b by linarith [not_le.1 h]) P0
          linarith [(hB b1).1]
        have := mul_le_mul (show 0.78 ≤ 1 - n - b by linarith) BP P0.le (by linarith)
        linarith
      have loss : (A + 2.03 * P) ^ 2 - (A + ε * (2.03 * P)) ^ 2 / G
          ≤ (A + 2 * B) ^ 2 - (A + ε * (2 * B)) ^ 2 / G + 0.06 * P := by
        have h1 : (A + ε * (2 * B)) ^ 2 / G ≤ (A + ε * (2.03 * P)) ^ 2 / G := by
          refine div_le_div_of_nonneg_right (pow_le_pow_left₀ ?_ ?_ 2) G0.le
          · have := mul_nonneg ε0 (show 0 ≤ 2 * B by linarith); linarith
          · have := mul_le_mul_of_nonneg_left (show 2 * B ≤ 2.03 * P by linarith) ε0; linarith
        have h2 : (A + 2.03 * P) ^ 2 - (A + 2 * B) ^ 2 ≤ 0.06 * P := by
          have e : (A + 2.03 * P) ^ 2 - (A + 2 * B) ^ 2 = (2.03 * P - 2 * B) * (2 * A + 2.03 * P + 2 * B) := by ring
          rw [e]
          have f1 : 2.03 * P - 2 * B ≤ 0.03 * P := by linarith
          have f2 : 2 * A + 2.03 * P + 2 * B ≤ 2 := by linarith
          have := mul_le_mul f1 f2 (by linarith) (by linarith)
          linarith
        linarith
      rw [hEq]
      linarith only [step1, gain, loss]
  exact lt_of_lt_of_le AE (mul_comm D1 Eq ▸ mul_le_mul ex DD D10.le (le_trans Eq0 ex))

end Smol1
