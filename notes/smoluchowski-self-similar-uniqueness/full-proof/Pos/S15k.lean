import Pos.S15h

namespace Smol1
open Real MeasureTheory Set

/-! NEXT-LARGE s2, from height .30 with `v = 0`. -/

/-- `q (2.066 + E z(q))` increases, `z(q) = (1-W) j / (1 + W j)`, `j = 1 - 2q/N` -/
lemma s15_lmono {q Q N W E : ℝ} (q0 : 0 < q) (qQ : q ≤ Q) (Q1 : Q ≤ 0.42) (N1 : 1.05 ≤ N) (W0 : 0 ≤ W) (W1 : W ≤ 1)
    (E0 : 0 ≤ E) (E1 : E ≤ 0.92) :
    q * (2.066 + E * ((1 - W) * (1 - 2 * q / N) / (1 + W * (1 - 2 * q / N))))
      ≤ Q * (2.066 + E * ((1 - W) * (1 - 2 * Q / N) / (1 + W * (1 - 2 * Q / N)))) := by
  have N0 : 0 < N := by linarith
  have j0 : ∀ x : ℝ, x ≤ 0.42 → 0 ≤ 1 - 2 * x / N := fun x hx => by
    rw [sub_nonneg, div_le_one N0]; linarith
  have jq := j0 q (qQ.trans Q1)
  have jQ := j0 Q Q1
  set j1 := 1 - 2 * q / N with h1
  set j2 := 1 - 2 * Q / N with h2
  have D1 : 1 ≤ 1 + W * j1 := le_add_of_nonneg_right (mul_nonneg W0 jq)
  have D2 : 1 ≤ 1 + W * j2 := le_add_of_nonneg_right (mul_nonneg W0 jQ)
  have D10 : 0 < 1 + W * j1 := by linarith
  have D20 : 0 < 1 + W * j2 := by linarith
  have s : -0.6 ≤ 1 - 2 * (Q + q) / N := by
    have : 2 * (Q + q) / N ≤ 1.6 := by rw [div_le_iff₀ N0]; linarith
    linarith
  have key : Q * j2 * (1 + W * j1) - q * j1 * (1 + W * j2) = (Q - q) * (1 - 2 * (Q + q) / N + W * j1 * j2) := by
    rw [h1, h2]; ring
  have e : Q * (2.066 + E * ((1 - W) * j2 / (1 + W * j2))) - q * (2.066 + E * ((1 - W) * j1 / (1 + W * j1)))
      = (Q - q) * (2.066 * ((1 + W * j1) * (1 + W * j2)) + E * (1 - W) * (1 - 2 * (Q + q) / N + W * j1 * j2))
        / ((1 + W * j1) * (1 + W * j2)) := by
    rw [eq_div_iff (mul_pos D10 D20).ne']
    have c1 := div_mul_cancel₀ ((1 - W) * j1) D10.ne'
    have c2 := div_mul_cancel₀ ((1 - W) * j2) D20.ne'
    linear_combination (Q * E * (1 + W * j1)) * c2 - (q * E * (1 + W * j2)) * c1 + E * (1 - W) * key
  rw [← sub_nonneg, e]
  refine div_nonneg (mul_nonneg (by linarith) ?_) (mul_pos D10 D20).le
  have t : -0.6 ≤ 1 - 2 * (Q + q) / N + W * j1 * j2 := by
    linarith [mul_nonneg (mul_nonneg W0 jq) jQ]
  have a : -0.6 * 0.92 ≤ E * (1 - W) * (1 - 2 * (Q + q) / N + W * j1 * j2) := by
    have eW : 0 ≤ E * (1 - W) := mul_nonneg E0 (by linarith)
    have eW1 : E * (1 - W) ≤ 0.92 := (mul_le_of_le_one_right E0 (by linarith)).trans E1
    have := mul_le_mul_of_nonneg_left t eW
    linarith
  have DD : 1 ≤ (1 + W * j1) * (1 + W * j2) := one_le_mul_of_one_le_of_one_le D1 D2
  linarith

/-- the quadratic form of the reduction, for `n + g ≥ y` and `B ≥ B0` -/
lemma s15_lY {A B Y ε : ℝ} (ε0 : 0 ≤ ε) (ε1 : ε ≤ 0.268) (A0 : 0 ≤ A) (A1 : A ≤ 0.125) (Y0 : 0.188 ≤ Y)
    (B0 : 0.15 ≤ B) (h : (B ≤ 0.30 → 0.305 ≤ Y) ∧ (0.30 ≤ B → B ≤ 0.46 → 0.243 ≤ Y) ∧ 0.188 ≤ Y) :
    1.40 * B ^ 2 ≤ (A + 2 * B) ^ 2 - (A + 2 * ε * B) ^ 2 / Y := by
  have Yp : 0 < Y := by linarith
  have base : ∀ y : ℝ, 0 < y → y ≤ Y → (A + 0.536 * B) ^ 2 ≤ ((A + 2 * B) ^ 2 - 1.40 * B ^ 2) * y →
      1.40 * B ^ 2 ≤ (A + 2 * B) ^ 2 - (A + 2 * ε * B) ^ 2 / Y := by
    intro y y0 yY hy
    have m : (A + 2 * ε * B) ^ 2 ≤ (A + 0.536 * B) ^ 2 := by
      have x0 : 0 ≤ A + 2 * ε * B := by
        have := mul_nonneg (mul_nonneg (show (0:ℝ) ≤ 2 by norm_num) ε0) (show 0 ≤ B by linarith)
        linarith
      exact pow_le_pow_left₀ x0 (by nlinarith only [ε1, B0]) 2
    have n0 : 0 ≤ (A + 2 * B) ^ 2 - 1.40 * B ^ 2 := by
      have := mul_nonneg A0 (show 0 ≤ B by linarith)
      nlinarith only [this, sq_nonneg A, sq_nonneg B]
    have : (A + 2 * ε * B) ^ 2 / Y ≤ (A + 2 * B) ^ 2 - 1.40 * B ^ 2 := by
      rw [div_le_iff₀ Yp]
      exact m.trans (hy.trans (mul_le_mul_of_nonneg_left yY n0))
    linarith
  have AA : 0 ≤ A * (0.125 - A) := mul_nonneg A0 (by linarith)
  rcases le_total B 0.30 with c | c
  · refine base 0.305 (by norm_num) (h.1 c) ?_
    nlinarith only [AA, A0, A1, B0, c, mul_nonneg A0 (sub_nonneg.2 B0), mul_nonneg (sub_nonneg.2 B0) (sub_nonneg.2 B0)]
  rcases le_total B 0.46 with d | d
  · refine base 0.243 (by norm_num) (h.2.1 c d) ?_
    nlinarith only [AA, A0, A1, c, d, mul_nonneg (sub_nonneg.2 A1) (sub_nonneg.2 c), mul_nonneg (sub_nonneg.2 c) (sub_nonneg.2 c)]
  · refine base 0.188 (by norm_num) h.2.2 ?_
    nlinarith only [AA, A0, A1, d, mul_nonneg (sub_nonneg.2 A1) (sub_nonneg.2 d), mul_nonneg (sub_nonneg.2 d) (sub_nonneg.2 d)]

/-- NEXT-LARGE s2 (1): the reduction of the sign with `v = 0` -/
lemma s15_lred {n b P q u w M Q F r K : ℝ} (n0 : 0.1 ≤ n) (n1 : n ≤ 0.15) (b0 : 0 < b) (bn : b < n) (b1 : b ≤ 0.13)
    (b2 : 0.13 < n → b ≤ 0.118) (H : Adm (1 - n) b P q u w M) (P15 : 0.15 ≤ P) (P6 : P ≤ 0.602) (q30 : 0.30 < q)
    (q41 : q < 0.411) (w12 : w ≤ P * 1.203) (qQ : q ≤ Q) (nr : n ≤ r) (Kb : Kj b (-(1 - n - b)) ≤ K)
    (Ka : q * Kj (1 - n) (u - w) ≤ F) (num : F + K * P + (2.01 * r * Q) ^ 2 / (1.46 * P + 1.40 * P ^ 2) < 1) :
    s15_R n b P q u w 0 := by
  have P0 := H.P0
  have q0 := H.Q0
  have w0 := H.w0
  have wu := H.wu
  have u1 := H.u1
  have M0 := H.M0
  have g0 : 0 < 1 - u := by linarith
  have l0 : 0 < 1 - w := by linarith
  have I1 : q * (2 - u - w) ≤ M ^ n * (1 - u) := by
    have := H.I1; rwa [show 1 - (1 - n) = n by ring] at this
  have Mb : M ^ n ≤ 1.232 := by
    refine (rpow_le_rpow M0.le H.M4 (by linarith)).trans ?_
    refine (rpow_le_rpow_of_exponent_le (by norm_num) (show n ≤ (3:ℕ) / (20:ℕ) by push_cast; linarith)).trans ?_
    exact s15_rp_le (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  -- `g ≥ .30 (1-w) / .932`
  have gl : 0.30 * (1 - w) ≤ 0.932 * (1 - u) := by
    have h := I1.trans (mul_le_mul_of_nonneg_right Mb g0.le)
    have h2 := mul_le_mul_of_nonneg_right q30.le (show 0 ≤ 2 - u - w by linarith)
    linarith
  obtain ⟨AB1, AB2, _, _, _, AB3⟩ := ps_AB (n := n) (b := b) (q := q) (P := P) (by linarith) n1 b0 bn q0.le P0.le
  set A := (1 - (1 - n) ^ 2) * q / Gamma (2 - (1 - n)) with hA
  set B := (1 - b ^ 2) * P / Gamma (2 - b) with hB
  have BP : P ≤ B := le_trans (le_mul_of_one_le_left P0.le (by linarith)) (AB3 b1).1
  have B16 : B ≤ 0.628 := by
    have := (AB3 b1).2; linarith
  have A0 : 0 ≤ A := le_trans (mul_nonneg (mul_nonneg (by norm_num) (by linarith)) q0.le) AB1
  have nq : n * q ≤ r * Q := mul_le_mul nr qQ q0.le (by linarith)
  have AQ : A ≤ 2.01 * r * Q := by
    have e : 2.01 * n * q = 2.01 * (n * q) := by ring
    have e' : 2.01 * r * Q = 2.01 * (r * Q) := by ring
    linarith
  have A125 : A ≤ 0.125 := by
    have := mul_le_mul n1 q41.le q0.le (by norm_num : (0:ℝ) ≤ 0.15)
    have e : 2.01 * n * q = 2.01 * (n * q) := by ring
    linarith
  have Yg : ∀ P1 y : ℝ, P ≤ P1 → y ≤ 0.10 + 0.30 * (1 - P1 * 1.203) / 0.932 → y ≤ n + (1 - u) := by
    intro P1 y h hy
    have w1 : w ≤ P1 * 1.203 := w12.trans (mul_le_mul_of_nonneg_right h (by norm_num))
    have : 0.30 * (1 - P1 * 1.203) / 0.932 ≤ 1 - u := by
      rw [div_le_iff₀ (by norm_num)]; linarith
    linarith
  have PB : P ≤ B := BP
  have Y188 : 0.188 ≤ n + (1 - u) := Yg 0.602 _ P6 (by norm_num)
  have Yp : 0 < n + (1 - u) := by linarith
  have d73 : 0.732 ≤ 1 - n - b := by
    rcases le_or_gt n 0.13 with c | c
    · linarith
    · linarith [b2 c]
  -- the square part, with `B ≥ P`
  have quad : 1.40 * P ^ 2 ≤ (A + 2 * B) ^ 2 - (A + 2 * (n + b) * B) ^ 2 / (n + (1 - u)) := by
    have key : 1.40 * P ^ 2 ≤ (A + 2 * P) ^ 2 - (A + 2 * (n + b) * P) ^ 2 / (n + (1 - u)) := by
      refine s15_lY (by linarith) (by linarith) A0 A125 Y188 P15 ⟨fun c => Yg 0.30 _ c (by norm_num),
        fun _ c => Yg 0.46 _ c (by norm_num), Y188⟩
    refine key.trans ?_
    -- increasing in `B`
    have e0 : 0 ≤ n + b := by linarith
    have e1 : n + b ≤ 0.268 := by linarith
    have Y1 : 0.188 ≤ n + (1 - u) := Y188
    generalize n + (1 - u) = Y at Yp Y1 ⊢
    generalize n + b = ε at e0 e1 ⊢
    have eq : ∀ x : ℝ, (A + 2 * x) ^ 2 - (A + 2 * ε * x) ^ 2 / Y
        = ((A + 2 * x) ^ 2 * Y - (A + 2 * ε * x) ^ 2) / Y := fun x => by
      rw [eq_div_iff Yp.ne', sub_mul, div_mul_cancel₀ _ Yp.ne']
    rw [eq, eq]
    refine (div_le_div_iff_of_pos_right Yp).2 ?_
    have c1 : -0.04 ≤ 4 * A * (Y - ε) := by
      have h := mul_le_mul_of_nonneg_left (show -0.08 ≤ Y - ε by linarith) (show 0 ≤ 4 * A by linarith)
      linarith
    have c2 : 0.464 ≤ 4 * (Y - ε ^ 2) := by
      have : ε ^ 2 ≤ 0.072 := by nlinarith only [e0, e1]
      linarith
    have f : (A + 2 * B) ^ 2 * Y - (A + 2 * ε * B) ^ 2 - ((A + 2 * P) ^ 2 * Y - (A + 2 * ε * P) ^ 2)
        = (B - P) * (4 * A * (Y - ε) + 4 * (Y - ε ^ 2) * (B + P)) := by ring
    have c3 := mul_le_mul c2 (show 0.30 ≤ B + P by linarith) (by norm_num) (le_trans (by norm_num) c2)
    have := mul_nonneg (sub_nonneg.2 PB) (show 0 ≤ 4 * A * (Y - ε) + 4 * (Y - ε ^ 2) * (B + P) by linarith)
    linarith
  -- the sign
  have d0 : 0 < 1.46 * P + 1.40 * P ^ 2 := by
    have := sq_nonneg P
    linarith
  have Fn : 0 ≤ (2.01 * r * Q) ^ 2 / (1.46 * P + 1.40 * P ^ 2) := div_nonneg (sq_nonneg _) d0.le
  have Dlo : 1 - F - K * P ≤ 1 - q * Kj (1 - n) (u - w + 0) - P * Kj b (0 - (1 - n - b)) := by
    rw [add_zero, zero_sub]
    have := mul_le_mul_of_nonneg_left Kb P0.le
    linarith
  have A2 : A ^ 2 ≤ (2.01 * r * Q) ^ 2 := pow_le_pow_left₀ A0 AQ 2
  have lt1 : (2.01 * r * Q) ^ 2 / (1.46 * P + 1.40 * P ^ 2) < 1 - F - K * P := by linarith
  have FK : 0 < 1 - F - K * P := lt_of_le_of_lt Fn lt1
  unfold s15_R
  simp only [← hA, ← hB]
  refine ⟨lt_of_lt_of_le FK Dlo, by linarith, ?_⟩
  have L : A ^ 2 / (1 - q * Kj (1 - n) (u - w + 0) - P * Kj b (0 - (1 - n - b))) < 1.46 * P + 1.40 * P ^ 2 := by
    rw [div_lt_iff₀ (lt_of_lt_of_le FK Dlo)]
    rw [div_lt_iff₀ d0] at lt1
    have := mul_le_mul_of_nonneg_left Dlo d0.le
    linarith
  refine lt_of_lt_of_le L ?_
  have e : A + 2 * (1 - (1 - n - b)) * B - 0 = A + 2 * (n + b) * B := by ring
  rw [e, add_zero, mul_zero, zero_mul, sub_zero]
  have dB : 1.46 * P ≤ 2 * (1 - n - b) * B := by
    have := mul_le_mul d73 PB P0.le (by linarith)
    linarith
  linarith

/-- NEXT-LARGE s2 for `P ≤ .34` -/
lemma s15_large2_lo {n b P q u w M : ℝ} (n0 : 0.1 ≤ n) (n1 : n ≤ 0.15) (b0 : 0 < b) (bn : b < n) (b1 : b ≤ 0.13)
    (b2 : 0.13 < n → b ≤ 0.118) (H : Adm (1 - n) b P q u w M) (P15 : 0.15 ≤ P) (P34 : P ≤ 0.34) (q30 : 0.30 < q)
    (q37 : q < 0.37) (w28 : P - 0.028 ≤ w) (hM : M ≤ 1 + w + (3 * w - 1) * ((1 - u) / (1 - w))) :
    s15_R n b P q u w 0 := by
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
  have w12 : w ≤ P * 1.203 := by
    refine H.wP.trans (mul_le_mul_of_nonneg_left ?_ P0.le)
    have ba : b / (1 - n) ≤ (13:ℝ) / 85 := by
      rw [div_le_div_iff₀ (by linarith) (by norm_num)]; linarith
    have x0 : 0 ≤ u / q := div_nonneg (by linarith) q0.le
    have x1 : u / q ≤ 3.334 := by rw [div_le_iff₀ q0]; linarith
    refine ((rpow_le_rpow x0 x1 (div_nonneg b0.le (by linarith))).trans
      (rpow_le_rpow_of_exponent_le (by norm_num) ba)).trans ?_
    have := s15_rp_le (p := 13) (q := 85) (x := 3.334) (c := 1.203) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    simpa using this
  have M16 : M ≤ 1.637 := by
    have R0 : 0 ≤ (1 - u) / (1 - w) := div_nonneg g0.le l0.le
    have R1 : (1 - u) / (1 - w) ≤ 1 := by rw [div_le_one l0]; linarith
    rcases le_total (3 * w - 1) 0 with c | c
    · have := mul_nonpos_of_nonpos_of_nonneg c R0
      linarith
    · have := mul_le_of_le_one_right c R1
      linarith
  have Mn : M ^ n ≤ 1.08 := by
    refine (rpow_le_rpow M0.le M16 (by linarith)).trans ?_
    refine (rpow_le_rpow_of_exponent_le (by norm_num) (show n ≤ (3:ℕ) / (20:ℕ) by push_cast; linarith)).trans ?_
    exact s15_rp_le (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have Kb : Kj b (-(1 - n - b)) ≤ 0.422 := by
    have h := (ps_Kb_next (v := 0) (B := 0.13) (r0 := 0.422) (r1 := 0.442) b0 bn (by linarith) n1
      (Or.inr (Or.inr ⟨rfl, rfl, rfl⟩)) b1 (by norm_num)).1 le_rfl
    rwa [zero_sub] at h
  have kk := s15_k (N := 1.08) wu u1 (by norm_num) (by linarith) (I1.trans (mul_le_mul_of_nonneg_right Mn g0.le))
  set j := 1 - 2 * q / 1.08 with hj
  have j0 : 0 ≤ j := by
    have : 2 * q / 1.08 ≤ 1 := by rw [div_le_one (by norm_num)]; linarith
    linarith
  set W := P - 0.028 with hW
  have W0 : 0 ≤ W := by linarith
  have Wj : 0 < 1 + W * j := by
    have := mul_nonneg W0 j0
    linarith
  have k0 : 0 ≤ u - w := by linarith
  have k1 : u - w < 2 := by linarith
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
  have z0 : 0 ≤ (1 - W) * j / (1 + W * j) := div_nonneg (mul_nonneg (by linarith) j0) Wj.le
  have k105 : u - w ≤ 1.05 := by
    have j1 : j ≤ 0.45 := by
      have : 0.55 ≤ 2 * q / 1.08 := by rw [le_div_iff₀ (by norm_num)]; linarith
      linarith
    have : 2 * (1 - w) * j / (1 + j) ≤ 1.05 := by
      rw [div_le_iff₀ (by linarith)]
      have := mul_le_mul_of_nonneg_right (show 1 - w ≤ 1 by linarith) j0
      linarith
    exact kk.trans this
  have Ka := (s15_Ka n0 n1 (x := u - w) (by linarith) z0 zz).1 k105
  have mono := s15_lmono (Q := 0.37) (N := 1.08) (W := W) (E := 0.92) q0 q37.le (by norm_num) (by norm_num) W0
    (by linarith) (by norm_num) le_rfl
  have F := (mul_le_mul_of_nonneg_left Ka q0.le).trans mono
  refine s15_lred n0 n1 b0 bn b1 b2 H P15 (by linarith) q30 (by linarith) w12 q37.le n1 Kb F ?_
  have d0 : 0 < 1.46 * P + 1.40 * P ^ 2 := by
    have := sq_nonneg P
    linarith
  have ej : (1:ℝ) - 2 * 0.37 / 1.08 = 17 / 54 := by norm_num
  rw [ej]
  have Wd : 0 < 1 + W * (17 / 54) := by linarith
  have e1 : (1 - W) * (17 / 54) / (1 + W * (17 / 54)) = (1 - W) * 17 / (54 + 17 * W) := by
    rw [div_eq_div_iff Wd.ne' (by linarith)]; ring
  rw [e1]
  have W54 : 0 < 54 + 17 * W := by linarith
  have num : 0.37 * (2.066 + 0.92 * ((1 - W) * 17 / (54 + 17 * W))) + 0.422 * P
      = (0.37 * (2.066 * (54 + 17 * W) + 0.92 * ((1 - W) * 17)) + 0.422 * P * (54 + 17 * W)) / (54 + 17 * W) := by
    rw [eq_div_iff W54.ne']
    have := div_mul_cancel₀ ((1 - W) * 17) W54.ne'
    linear_combination (0.37 * 0.92) * this
  rw [num, div_add_div _ _ W54.ne' d0.ne', div_lt_one (mul_pos W54 d0), hW]
  have x0 : 0 ≤ P - 0.15 := by linarith
  have y0 : 0 ≤ 0.34 - P := by linarith
  nlinarith only [pow_nonneg x0 4, mul_nonneg (pow_nonneg x0 3) y0, mul_nonneg (pow_nonneg x0 2) (pow_nonneg y0 2),
    mul_nonneg x0 (pow_nonneg y0 3), pow_nonneg y0 4]

end Smol1
