import Pos.S15t

namespace Smol1
open Real MeasureTheory Set

/-! NEXT-LOW, using the entry estimate (`P ≤ .012`). -/

/-- `z_v`: adding the shift `v` to `k` -/
lemma s15_zadd {k v z : ℝ} (k1 : k < 1) (z0 : 0 ≤ z) (hz : k / (2 - k) ≤ z) (v0 : 0 ≤ v)
    (d : 0 < 1 - (1 + z) / 2 * v) (x2 : k + v < 2) :
    (k + v) / (2 - (k + v)) ≤ (z + (1 + z) / 2 * v) / (1 - (1 + z) / 2 * v) := by
  have kz : k * (1 + z) ≤ 2 * z := by
    have := (div_le_iff₀ (show 0 < 2 - k by linarith)).1 hz
    linarith
  rw [div_le_div_iff₀ (by linarith) d]
  nlinarith only [kz]

/-- the coefficient `.92 (z_v - 1) ≤ -e q` of the entry estimate -/
lemma s15_low_e {n q N v ql vmax e : ℝ} (n0 : 0 ≤ n) (n1 : n ≤ 0.15) (N0 : 0.9 ≤ N) (q0 : 0 < q) (q1 : q ≤ 0.28)
    (l0 : 0 ≤ ql) (lq : ql ≤ q) (v0 : 0 ≤ v) (vm : v ≤ vmax) (v2 : v ≤ 2.01 * (n * q)) (vm1 : vmax ≤ 0.1)
    (he : e ≤ 1.84 / N - 0.92 * 4.02 * 0.15 * (1 - ql / N) ^ 2 / (1 - vmax * (1 - ql / N))) :
    let j := 1 - 2 * q / N
    0.92 * ((j + (1 + j) / 2 * v) / (1 - (1 + j) / 2 * v) - 1) ≤ -(e * q) := by
  intro j
  have N00 : 0 < N := by linarith
  set h := 1 - q / N with hh
  set hl := 1 - ql / N with hhl
  have qN : q / N ≤ 0.32 := by rw [div_le_iff₀ N00]; linarith
  have qN0 : 0 ≤ q / N := div_nonneg q0.le N00.le
  have lN : ql / N ≤ q / N := div_le_div_of_nonneg_right lq N00.le
  have lN0 : 0 ≤ ql / N := div_nonneg l0 N00.le
  have h0 : 0 < h := by rw [hh]; linarith
  have h1 : h ≤ 1 := by rw [hh]; linarith
  have hhl' : h ≤ hl := by rw [hh, hhl]; linarith
  have hl1 : hl ≤ 1 := by rw [hhl]; linarith
  have vm0 : 0 ≤ vmax := v0.trans vm
  have ej : (1 + j) / 2 = h := by
    show (1 + (1 - 2 * q / N)) / 2 = 1 - q / N
    ring
  have ej2 : j = 1 - 2 * (q / N) := by
    show 1 - 2 * q / N = 1 - 2 * (q / N)
    ring
  rw [ej, ej2]
  have vh : v * h ≤ vmax * h := mul_le_mul_of_nonneg_right vm h0.le
  have vh1 : vmax * h ≤ 0.1 := by
    have := mul_le_mul vm1 h1 h0.le (by norm_num : (0:ℝ) ≤ 0.1)
    linarith
  have vhl : vmax * hl ≤ 0.1 := by
    have := mul_le_mul vm1 hl1 (h0.le.trans hhl') (by norm_num : (0:ℝ) ≤ 0.1)
    linarith
  have d : 0 < 1 - h * v := by rw [mul_comm]; linarith
  have e1 : (1 - 2 * (q / N) + h * v) / (1 - h * v) - 1 = -(2 * (q / N)) + 2 * (v * h ^ 2) / (1 - h * v) := by
    have eh : q / N = 1 - h := by rw [hh]; ring
    have d' : 1 - h * v ≠ 0 := d.ne'
    rw [eh]
    field_simp
    ring
  rw [e1]
  have m : 2 * (v * h ^ 2) / (1 - h * v) ≤ q * (4.02 * 0.15 * hl ^ 2 / (1 - vmax * hl)) := by
    have a1 : 2 * (v * h ^ 2) ≤ q * (4.02 * 0.15 * hl ^ 2) := by
      have v3 : v ≤ 2.01 * 0.15 * q := by
        have := mul_le_mul_of_nonneg_right n1 q0.le
        linarith
      have h2 : h ^ 2 ≤ hl ^ 2 := pow_le_pow_left₀ h0.le hhl' 2
      have := mul_le_mul v3 h2 (sq_nonneg h) (by positivity)
      nlinarith only [this]
    have a2 : 1 - vmax * hl ≤ 1 - h * v := by
      have := mul_le_mul_of_nonneg_left hhl' vm0
      rw [mul_comm h v]; linarith
    have a3 : 0 < 1 - vmax * hl := by linarith
    have a4 : 0 ≤ q * (4.02 * 0.15 * hl ^ 2) := mul_nonneg q0.le (by positivity)
    rw [mul_div_assoc']
    exact div_le_div₀ a4 a1 a3 a2
  have m2 := mul_le_mul_of_nonneg_left he q0.le
  have e2 : q * (1.84 / N - 0.92 * 4.02 * 0.15 * hl ^ 2 / (1 - vmax * hl))
      = 0.92 * (2 * (q / N)) - 0.92 * (q * (4.02 * 0.15 * hl ^ 2 / (1 - vmax * hl))) := by ring
  rw [e2] at m2
  linarith

/-- `1 - Θ ≥ F` from `z ≤ 1 - 2q/N` -/
lemma s15_low_FD {n b P q u w N e ql vmax A F : ℝ} (n0 : 0.10 ≤ n) (n1 : n ≤ 0.15) (b0 : 0 < b) (bn : b < n)
    (b1 : b ≤ 0.13) (q0 : 0 < q) (q1 : q ≤ 0.28) (P0 : 0 < P) (P1 : P ≤ 0.012) (k0 : 0 ≤ u - w) (k1 : u - w < 1)
    (N0 : 0.961 ≤ N) (N1 : N ≤ 1.04) (l0 : 0 ≤ ql) (lq : ql ≤ q) (vm : A ≤ vmax) (vm1 : vmax ≤ 0.1)
    (A0 : 0 ≤ A) (A2 : A ≤ 2.01 * (n * q))
    (he : e ≤ 1.84 / N - 0.92 * 4.02 * 0.15 * (1 - ql / N) ^ 2 / (1 - vmax * (1 - ql / N)))
    (hz : (u - w) / (2 - (u - w)) ≤ 1 - 2 * q / N) (hF : F = 0.9949 - 2.986 * q + e * q ^ 2) :
    F ≤ 1 - q * Kj (1 - n) (u - w + A) - P * Kj b (A - (1 - n - b)) := by
  have N00 : 0 < N := by linarith
  have A3 : A ≤ 0.31 * q := by
    have := mul_le_mul_of_nonneg_right n1 q0.le
    linarith
  have A91 : A ≤ 0.091 := by linarith
  set j := 1 - 2 * q / N with hj
  have j0 : 0 ≤ j := by
    rw [hj, sub_nonneg, div_le_one N00]; linarith
  have jq : j ≤ 1 - 1.8 * q := by
    have : 1.8 * q ≤ 2 * q / N := by
      rw [le_div_iff₀ N00]
      have := mul_le_mul_of_nonneg_left N1 (show 0 ≤ 1.8 * q by linarith)
      linarith
    rw [hj]; linarith
  have ze := s15_low_e (n := n) (q := q) (N := N) (v := A) (ql := ql) (vmax := vmax) (e := e) (by linarith) n1
    (by linarith) q0 q1 l0 lq A0 vm A2 vm1 he
  simp only at ze
  rw [← hj] at ze
  clear_value j
  have j1 : j ≤ 1 := by linarith
  have d : 0 < 1 - (1 + j) / 2 * A := by
    have := mul_le_mul (show (1 + j) / 2 ≤ 1 by linarith) A91 A0 zero_le_one
    linarith
  have zv := s15_zadd k1 j0 hz A0 d (by linarith)
  have Z0 : 0 ≤ (j + (1 + j) / 2 * A) / (1 - (1 + j) / 2 * A) :=
    div_nonneg (by have := mul_nonneg (show 0 ≤ (1 + j) / 2 by linarith) A0; linarith) d.le
  have kA : u - w + A ≤ 1.05 := by
    have kz := (div_le_iff₀ (show 0 < 2 - (u - w) by linarith)).1 hz
    have kh : u - w ≤ (1 + j) / 2 := by
      by_contra c
      have m := mul_lt_mul_of_pos_right (not_le.1 c) (show 0 < 1 + j by linarith)
      nlinarith only [m, kz, sq_nonneg (1 - j)]
    linarith
  have hKa := (s15_Ka (n := n) (x := u - w + A) (by linarith) n1 (by linarith) Z0 zv).1 kA
  have hKb : Kj b (A - (1 - n - b)) ≤ 0.422 :=
    (ps_Kb_next (v := A) (B := 0.13) (r0 := 0.422) (r1 := 0.442) b0 bn (by linarith) n1
      (Or.inr (Or.inr ⟨rfl, rfl, rfl⟩)) b1 (by linarith)).1 A0
  have m1 := mul_le_mul_of_nonneg_left hKa q0.le
  have m2 := mul_le_mul_of_nonneg_left hKb P0.le
  have m3 := mul_le_mul_of_nonneg_left ze q0.le
  rw [hF]
  clear ze hKa hKb zv
  nlinarith only [m1, m2, m3, P1]

/-- `P ≥ U / K` -/
lemma s15_low_UK {n P q u w N U : ℝ} (n0 : 0.10 ≤ n) (n1 : n ≤ 0.15) (q0 : 0 < q) (q1 : q ≤ 0.28) (P0 : 0 < P)
    (w0 : 0 < w) (N0 : 0.961 ≤ N) (I2 : q * (2 - u - w) ≤ N * (1 - u))
    (hU : U ≤ P * (u - (1.35 + 0.60 * (q / ((2.2:ℝ) ^ n - q))) * (q / ((2.2:ℝ) ^ n - q)) * w)) :
    U ≤ P * ((N - 2 * q) / (N - q)) := by
  refine hU.trans (mul_le_mul_of_nonneg_left ?_ P0.le)
  have Nq : 0 < N - q := by linarith
  obtain ⟨C1, C2⟩ := ps_C (a := 1 - n) (by linarith) (by linarith)
  rw [show 1 - (1 - n) = n by ring] at C1 C2
  set C := (2.2:ℝ) ^ n with hC
  clear_value C
  have Cq : 0 < C - q := by linarith
  set T := q / (C - q) with hT
  have T0 : 0 ≤ T := div_nonneg q0.le Cq.le
  set r := q / (N - q) with hr
  have rD : r ≤ (1.35 + 0.60 * T) * T := by
    have a1 : r ≤ 1.35 * T := by
      rw [hr, hT, mul_div_assoc', div_le_div_iff₀ Nq Cq]
      have := mul_le_mul_of_nonneg_left (show C - q ≤ 1.35 * (N - q) by linarith) q0.le
      linarith
    have := mul_nonneg (mul_nonneg (show (0:ℝ) ≤ 0.60 by norm_num) T0) T0
    linarith
  have rR : r * (1 - w) ≤ 1 - u := by
    rw [hr, div_mul_eq_mul_div, div_le_iff₀ Nq]
    linarith
  have e1 : (N - 2 * q) / (N - q) = 1 - r := by
    rw [hr, eq_sub_iff_add_eq, ← add_div, div_eq_one_iff_eq Nq.ne']
    ring
  rw [e1]
  clear_value T r
  have := mul_le_mul_of_nonneg_right rD w0.le
  linarith

/-- (2) of NEXT-LOW implies (1) -/
lemma s15_low_entry {n b P q u w M N e ql vmax U : ℝ} (n0 : 0.10 ≤ n) (n1 : n ≤ 0.15) (b0 : 0 < b) (bn : b < n)
    (b1 : b ≤ 0.13) (b2 : 0.13 < n → b ≤ 0.118) (H : Adm (1 - n) b P q u w M) (q1 : q ≤ 0.28) (P1 : P ≤ 0.012)
    (N0 : 0.961 ≤ N) (N1 : N ≤ 1.04) (MN : M ^ n ≤ N) (l0 : 0 ≤ ql) (lq : ql ≤ q)
    (vm : (1 - (1 - n) ^ 2) * q / Gamma (2 - (1 - n)) ≤ vmax) (vm1 : vmax ≤ 0.1)
    (e0 : 1.17 ≤ e) (e9 : e ≤ 1.59)
    (he : e ≤ 1.84 / N - 0.92 * 4.02 * 0.15 * (1 - ql / N) ^ 2 / (1 - vmax * (1 - ql / N)))
    (hU : U ≤ P * (u - (1.35 + 0.60 * (q / ((2.2:ℝ) ^ n - q))) * (q / ((2.2:ℝ) ^ n - q)) * w))
    (num : (n * q) ^ 2 * ((N - 2 * q) / (N - q)) * (1 - (0.9949 - 2.986 * q + e * q ^ 2))
      < (0.371 + n * q) * (0.9949 - 2.986 * q + e * q ^ 2) * U) :
    s15_R n b P q u w ((1 - (1 - n) ^ 2) * q / Gamma (2 - (1 - n))) := by
  have P0 := H.P0
  have q0 := H.Q0
  have w0 := H.w0
  have wu := H.wu
  have u1 := H.u1
  have I1 : q * (2 - u - w) ≤ M ^ n * (1 - u) := by
    have := H.I1; rwa [show 1 - (1 - n) = n by ring] at this
  have g0 : 0 < 1 - u := by linarith
  have l1 : 0 < 1 - w := by linarith
  have k0 : 0 ≤ u - w := by linarith
  have k1 : u - w < 1 := by linarith
  have N00 : 0 < N := by linarith
  have I2 : q * (2 - u - w) ≤ N * (1 - u) := I1.trans (mul_le_mul_of_nonneg_right MN g0.le)
  obtain ⟨A0', A1, _⟩ := ps_AB (n := n) (b := b) (q := q) (P := P) (by linarith) n1 b0 bn q0.le P0.le
  have nq2 : n * q ≤ 0.15 * 0.28 := mul_le_mul n1 q1 q0.le (by norm_num)
  have nq0 : 0 < n * q := mul_pos (by linarith) q0
  set F := 0.9949 - 2.986 * q + e * q ^ 2 with hF
  have F0 : 0 < F := by
    have := mul_le_mul_of_nonneg_right e0 (sq_nonneg q)
    have : 0 ≤ (0.28 - q) * (2.986 - 1.17 * (q + 0.28)) := mul_nonneg (by linarith) (by linarith)
    rw [hF]; nlinarith
  set A := (1 - (1 - n) ^ 2) * q / Gamma (2 - (1 - n)) with hA
  clear_value A
  have A0 : 0 ≤ A := le_trans (by linarith) A0'
  have A2 : A ≤ 2.01 * (n * q) := by linarith
  have j0 : 0 ≤ 1 - 2 * q / N := by
    rw [sub_nonneg, div_le_one N00]; linarith
  have hz : (u - w) / (2 - (u - w)) ≤ 1 - 2 * q / N := by
    have hk := s15_k (N := N) wu u1 N00 (by linarith) I2
    rw [le_div_iff₀ (by linarith)] at hk
    rw [div_le_iff₀ (by linarith)]
    have := mul_nonneg w0.le j0
    linarith
  have FD : F ≤ 1 - q * Kj (1 - n) (u - w + A) - P * Kj b (A - (1 - n - b)) :=
    s15_low_FD (N := N) (e := e) (ql := ql) (vmax := vmax) n0 n1 b0 bn b1 q0 q1 P0 P1 k0 k1 N0 N1 l0 lq vm vm1 A0 A2
      he hz hF
  have UK : U ≤ P * ((N - 2 * q) / (N - q)) := s15_low_UK n0 n1 q0 q1 P0 w0 N0 I2 hU
  clear hF
  clear_value F
  have T : (1 - F) * (n * q) ^ 2 < (0.371 + n * q) * P * F := by
    rcases le_or_gt 1 F with c | c
    · have m1 : (1 - F) * (n * q) ^ 2 ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (by linarith) (sq_nonneg _)
      have m2 : 0 < (0.371 + n * q) * P * F := mul_pos (mul_pos (by linarith) P0) F0
      linarith
    have c0 : 0 ≤ (0.371 + n * q) * F := mul_nonneg (by linarith) F0.le
    have m := mul_le_mul_of_nonneg_left UK c0
    have Nq : 0 < N - q := by linarith
    have K0 : 0 < (N - 2 * q) / (N - q) := div_pos (by linarith) Nq
    refine lt_of_mul_lt_mul_right ?_ K0.le
    set K := (N - 2 * q) / (N - q)
    clear_value K
    nlinarith only [num, m]
  have h := s15_lowR n0 n1 b0 bn b1 b2 H F0 (by rw [← hA]; exact FD) (s15_low_α n0 n1 b0 bn b1 b2 q0 q1) T
  rwa [← hA] at h

end Smol1
