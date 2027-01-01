import Pos.S15n

namespace Smol1
open Real MeasureTheory Set

/-! NEXT-TURN s2: the endpoint comparisons. The tangents of the paper are the affine bounds `zu` of the
substituted fraction and `gl` of `G` on each interval. -/

set_option maxHeartbeats 400000 in
lemma s15_tnumA {n b P q u w M Q ql N zu gl : ℝ} (n0 : 0.1 ≤ n) (n1 : n ≤ 0.15) (b0 : 0 < b) (bn : b < n)
    (b1 : b ≤ 0.13) (b2 : 0.13 < n → b ≤ 0.118) (H : Adm (1 - n) b P q u w M) (P15 : 0.15 ≤ P) (P34 : P ≤ 0.34)
    (ql0 : 0.37 ≤ ql) (qlq : ql ≤ q) (qQ : q ≤ Q) (Q4 : Q ≤ 0.4143) (N0 : 0.98 ≤ N) (N1 : N ≤ 1.072) (MN : M ^ n ≤ N)
    (Ww : P - 0.028 ≤ w) (w11 : w ≤ 1.11 * P) (nb : n ≤ 0.13)
    (z0 : 0 ≤ (0.94 - (P - 0.028)) * (N - 2 * Q) - 0.06 * N)
    (zz : (0.94 - (P - 0.028)) * (N - 2 * Q) - 0.06 * N ≤ zu * (1.06 * N + (0.06 + (P - 0.028)) * (N - 2 * Q)))
    (G0 : 0.28 ≤ gl) (G1 : gl ≤ 1) (Gl : gl * (N - ql) ≤ (0.10 - 0.12) * (N - ql) + (1 - 1.11 * P) * ql)
    (F0 : (0.12 + (1 - 0.74) * (2.03 * P)) ^ 2 ≤ (2 * (0.74 + 0.12) * (1.015 * P) + (2.03 * P) ^ 2) * gl)
    (Fp : Q * (2.066 + 0.845 * zu) + 0.442 * P ≤ 1)
    (num : (2.01 * 0.13 * Q) ^ 2 * gl
      < (1 - Q * (2.066 + 0.845 * zu) - 0.442 * P)
        * ((2 * (0.74 + 0.12) * (1.015 * P) + (2.01 * 0.13 * Q + 2.03 * P) ^ 2) * gl
          - (2.01 * 0.13 * Q + (0.12 + (1 - 0.74) * (2.03 * P))) ^ 2)) :
    s15_R n b P q u w (-0.12) := by
  have P0 := H.P0
  have Np : 0 < N := by linarith
  have gp : 0 < gl := by linarith
  have Q0 : 0 < Q := by linarith
  have J0 : 0 ≤ 1 - 2 * Q / N := by
    have : 2 * Q / N ≤ 1 := by rw [div_le_one Np]; linarith
    linarith
  have W0 : 0 ≤ P - 0.028 := by linarith
  have Dz : 0 < 1.06 + (0.06 + (P - 0.028)) * (1 - 2 * Q / N) := by
    have := mul_nonneg (show 0 ≤ 0.06 + (P - 0.028) by linarith) J0
    linarith
  have eJ : (1 - 2 * Q / N) * N = N - 2 * Q := by
    rw [sub_mul, one_mul, div_mul_cancel₀ _ Np.ne']
  have zn : ((0.94 - (P - 0.028)) * (1 - 2 * Q / N) - 0.06) * N
      = (0.94 - (P - 0.028)) * (N - 2 * Q) - 0.06 * N := by linear_combination (0.94 - (P - 0.028)) * eJ
  have zd : (1.06 + (0.06 + (P - 0.028)) * (1 - 2 * Q / N)) * N = 1.06 * N + (0.06 + (P - 0.028)) * (N - 2 * Q) := by
    linear_combination (0.06 + (P - 0.028)) * eJ
  set zQ := ((0.94 - (P - 0.028)) * (1 - 2 * Q / N) - 0.06) / (1.06 + (0.06 + (P - 0.028)) * (1 - 2 * Q / N)) with hz
  have zQ0 : 0 ≤ zQ := div_nonneg (nonneg_of_mul_nonneg_left (b := N) (by rw [zn]; exact z0) Np) Dz.le
  have zQu : zQ ≤ zu := by
    rw [hz, div_le_iff₀ Dz]
    refine le_of_mul_le_mul_right ?_ Np
    rw [zn, mul_assoc, zd]; exact zz
  have Gl' : gl ≤ 0.10 - 0.12 + (1 - 1.11 * P) * ql / (N - ql) := by
    have Nq : 0 < N - ql := by linarith
    rw [← sub_le_iff_le_add', le_div_iff₀ Nq]
    linarith
  set X := 2 * (0.74 + 0.12) * (1.015 * P) + (2.01 * 0.13 * Q + 2.03 * P) ^ 2 with hX
  set Y := 2.01 * 0.13 * Q + (0.12 + (1 - 0.74) * (2.03 * P)) with hY
  have eD : X - Y ^ 2 / gl = (X * gl - Y ^ 2) / gl := by
    rw [sub_div, mul_div_cancel_right₀ _ gp.ne']
  have XY : 0 < X * gl - Y ^ 2 := by
    have h1 : 0 ≤ (2.01 * 0.13 * Q) ^ 2 * gl := mul_nonneg (sq_nonneg _) gp.le
    have h2 : 0 < (1 - Q * (2.066 + 0.845 * zu) - 0.442 * P) * (X * gl - Y ^ 2) := lt_of_le_of_lt h1 num
    exact pos_of_mul_pos_right h2 (by linarith)
  have Den : 0 < X - Y ^ 2 / gl := by rw [eD]; exact div_pos XY gp
  have F0' : 0 ≤ 2 * (0.74 + 0.12) * (1.015 * P) + (2.03 * P) ^ 2 - (0.12 + (1 - 0.74) * (2.03 * P)) ^ 2 / gl := by
    rw [sub_nonneg, div_le_iff₀ gp]; exact F0
  have Ka : ∀ x Z : ℝ, -0.12 ≤ x → x ≤ 0.36 → 0 ≤ Z → x / (2 - x) ≤ Z → Kj (1 - n) x ≤ 2.066 + 0.845 * Z := by
    intro x Z x0 x1 Z0 xZ
    exact (s15_Ka n0 n1 x0 Z0 xZ).2.2 (by linarith)
  have Kb : Kj b (-0.12 - (1 - n - b)) ≤ 0.442 :=
    (ps_Kb_next (v := -0.12) (B := 0.13) (r0 := 0.422) (r1 := 0.442) b0 bn (by linarith) n1
      (Or.inr (Or.inr ⟨rfl, rfl, rfl⟩)) b1 (by norm_num)).2 le_rfl
  have dd : 0.74 ≤ 1 - n - b := by
    linarith
  clear_value zQ X Y
  refine s15_tred (Q := Q) (ql := ql) (N := N) (E := 0.845) (K := 0.442) (r := 0.13) (l := 0.10) (W := P - 0.028) (d0 := 0.74) (G := gl)
    n0 n1 b0 bn b1 H P15 P34 ql0 qlq qQ Q4 N0 N1 MN W0 (by linarith) Ww w11 (by linarith) (by linarith) (by norm_num)
    (by norm_num) Ka Kb (by norm_num) (by norm_num) dd Gl' G0 G1 (by rw [← hz]; exact zQ0) F0' (by rw [← hX, ← hY]; exact Den) ?_
  rw [← hz, ← hX, ← hY, eD]
  have h1 : (2.01 * 0.13 * Q) ^ 2 / ((X * gl - Y ^ 2) / gl) < 1 - Q * (2.066 + 0.845 * zu) - 0.442 * P := by
    rw [div_div_eq_mul_div, div_lt_iff₀ XY]; exact num
  have h2 := mul_le_mul_of_nonneg_left (show 2.066 + 0.845 * zQ ≤ 2.066 + 0.845 * zu by linarith) Q0.le
  linarith

set_option maxHeartbeats 400000 in
lemma s15_tnumB {n b P q u w M Q ql N zu gl : ℝ} (n0 : 0.1 ≤ n) (n1 : n ≤ 0.15) (b0 : 0 < b) (bn : b < n)
    (b1 : b ≤ 0.13) (b2 : 0.13 < n → b ≤ 0.118) (H : Adm (1 - n) b P q u w M) (P15 : 0.15 ≤ P) (P34 : P ≤ 0.34)
    (ql0 : 0.37 ≤ ql) (qlq : ql ≤ q) (qQ : q ≤ Q) (Q4 : Q ≤ 0.4143) (N0 : 0.98 ≤ N) (N1 : N ≤ 1.072) (MN : M ^ n ≤ N)
    (Ww : P - 0.025 ≤ w) (w11 : w ≤ 1.11 * P) (nb : 0.13 < n)
    (z0 : 0 ≤ (0.94 - (P - 0.025)) * (N - 2 * Q) - 0.06 * N)
    (zz : (0.94 - (P - 0.025)) * (N - 2 * Q) - 0.06 * N ≤ zu * (1.06 * N + (0.06 + (P - 0.025)) * (N - 2 * Q)))
    (G0 : 0.28 ≤ gl) (G1 : gl ≤ 1) (Gl : gl * (N - ql) ≤ (0.13 - 0.12) * (N - ql) + (1 - 1.11 * P) * ql)
    (F0 : (0.12 + (1 - 0.732) * (2.03 * P)) ^ 2 ≤ (2 * (0.732 + 0.12) * (1.015 * P) + (2.03 * P) ^ 2) * gl)
    (Fp : Q * (2.066 + 0.799 * zu) + 0.405 * P ≤ 1)
    (num : (2.01 * 0.15 * Q) ^ 2 * gl
      < (1 - Q * (2.066 + 0.799 * zu) - 0.405 * P)
        * ((2 * (0.732 + 0.12) * (1.015 * P) + (2.01 * 0.15 * Q + 2.03 * P) ^ 2) * gl
          - (2.01 * 0.15 * Q + (0.12 + (1 - 0.732) * (2.03 * P))) ^ 2)) :
    s15_R n b P q u w (-0.12) := by
  have P0 := H.P0
  have Np : 0 < N := by linarith
  have gp : 0 < gl := by linarith
  have Q0 : 0 < Q := by linarith
  have J0 : 0 ≤ 1 - 2 * Q / N := by
    have : 2 * Q / N ≤ 1 := by rw [div_le_one Np]; linarith
    linarith
  have W0 : 0 ≤ P - 0.025 := by linarith
  have Dz : 0 < 1.06 + (0.06 + (P - 0.025)) * (1 - 2 * Q / N) := by
    have := mul_nonneg (show 0 ≤ 0.06 + (P - 0.025) by linarith) J0
    linarith
  have eJ : (1 - 2 * Q / N) * N = N - 2 * Q := by
    rw [sub_mul, one_mul, div_mul_cancel₀ _ Np.ne']
  have zn : ((0.94 - (P - 0.025)) * (1 - 2 * Q / N) - 0.06) * N
      = (0.94 - (P - 0.025)) * (N - 2 * Q) - 0.06 * N := by linear_combination (0.94 - (P - 0.025)) * eJ
  have zd : (1.06 + (0.06 + (P - 0.025)) * (1 - 2 * Q / N)) * N = 1.06 * N + (0.06 + (P - 0.025)) * (N - 2 * Q) := by
    linear_combination (0.06 + (P - 0.025)) * eJ
  set zQ := ((0.94 - (P - 0.025)) * (1 - 2 * Q / N) - 0.06) / (1.06 + (0.06 + (P - 0.025)) * (1 - 2 * Q / N)) with hz
  have zQ0 : 0 ≤ zQ := div_nonneg (nonneg_of_mul_nonneg_left (b := N) (by rw [zn]; exact z0) Np) Dz.le
  have zQu : zQ ≤ zu := by
    rw [hz, div_le_iff₀ Dz]
    refine le_of_mul_le_mul_right ?_ Np
    rw [zn, mul_assoc, zd]; exact zz
  have Gl' : gl ≤ 0.13 - 0.12 + (1 - 1.11 * P) * ql / (N - ql) := by
    have Nq : 0 < N - ql := by linarith
    rw [← sub_le_iff_le_add', le_div_iff₀ Nq]
    linarith
  set X := 2 * (0.732 + 0.12) * (1.015 * P) + (2.01 * 0.15 * Q + 2.03 * P) ^ 2 with hX
  set Y := 2.01 * 0.15 * Q + (0.12 + (1 - 0.732) * (2.03 * P)) with hY
  have eD : X - Y ^ 2 / gl = (X * gl - Y ^ 2) / gl := by
    rw [sub_div, mul_div_cancel_right₀ _ gp.ne']
  have XY : 0 < X * gl - Y ^ 2 := by
    have h1 : 0 ≤ (2.01 * 0.15 * Q) ^ 2 * gl := mul_nonneg (sq_nonneg _) gp.le
    have h2 : 0 < (1 - Q * (2.066 + 0.799 * zu) - 0.405 * P) * (X * gl - Y ^ 2) := lt_of_le_of_lt h1 num
    exact pos_of_mul_pos_right h2 (by linarith)
  have Den : 0 < X - Y ^ 2 / gl := by rw [eD]; exact div_pos XY gp
  have F0' : 0 ≤ 2 * (0.732 + 0.12) * (1.015 * P) + (2.03 * P) ^ 2 - (0.12 + (1 - 0.732) * (2.03 * P)) ^ 2 / gl := by
    rw [sub_nonneg, div_le_iff₀ gp]; exact F0
  have Ka : ∀ x Z : ℝ, -0.12 ≤ x → x ≤ 0.36 → 0 ≤ Z → x / (2 - x) ≤ Z → Kj (1 - n) x ≤ 2.066 + 0.799 * Z := by
    intro x Z x0 x1 Z0 xZ
    rcases le_total x 0 with c | c
    · have h := ps_Ka_neg (n := n) (k := x) (by linarith) n1 x0 c
      have h' := h.1.trans h.2
      linarith
    · have h := (ps_Ka_next (n := n) (k := x) (by linarith) n1 c).1 (by linarith)
      have zz : x / (2 - x) ≤ Z := xZ
      have z0' : 0 ≤ x / (2 - x) := div_nonneg c (by linarith)
      exact h.trans (add_le_add le_rfl (mul_le_mul (by linarith) zz z0' (by norm_num)))
  have Kb : Kj b (-0.12 - (1 - n - b)) ≤ 0.405 := by
    have bb : b ≤ 0.118 := b2 nb
    exact (ps_Kb_next (v := -0.12) (B := 0.118) (r0 := 0.385) (r1 := 0.405) b0 bn (by linarith) n1
      (Or.inl ⟨rfl, rfl, rfl⟩) bb (by norm_num)).2 le_rfl
  have dd : 0.732 ≤ 1 - n - b := by
    linarith [b2 nb]
  clear_value zQ X Y
  refine s15_tred (Q := Q) (ql := ql) (N := N) (E := 0.799) (K := 0.405) (r := 0.15) (l := 0.13) (W := P - 0.025) (d0 := 0.732) (G := gl)
    n0 n1 b0 bn b1 H P15 P34 ql0 qlq qQ Q4 N0 N1 MN W0 (by linarith) Ww w11 (by linarith) (by linarith) (by norm_num)
    (by norm_num) Ka Kb (by norm_num) (by norm_num) dd Gl' G0 G1 (by rw [← hz]; exact zQ0) F0' (by rw [← hX, ← hY]; exact Den) ?_
  rw [← hz, ← hX, ← hY, eD]
  have h1 : (2.01 * 0.15 * Q) ^ 2 / ((X * gl - Y ^ 2) / gl) < 1 - Q * (2.066 + 0.799 * zu) - 0.405 * P := by
    rw [div_div_eq_mul_div, div_lt_iff₀ XY]; exact num
  have h2 := mul_le_mul_of_nonneg_left (show 2.066 + 0.799 * zQ ≤ 2.066 + 0.799 * zu by linarith) Q0.le
  linarith

lemma s15_t1 {n b P q u w M : ℝ} (n0 : 0.1 ≤ n) (n1 : n ≤ 0.15) (b0 : 0 < b) (bn : b < n) (b1 : b ≤ 0.13)
    (b2 : 0.13 < n → b ≤ 0.118) (H : Adm (1 - n) b P q u w M) (lo : 0.15 ≤ P) (hi : P ≤ 0.18) (ql : 0.37 ≤ q)
    (qQ : q ≤ 0.39000 - 0 * P) (MN : M ^ n ≤ 0.945 + 0.32 * P) (Ww : P - 0.028 ≤ w) (w11 : w ≤ 1.11 * P)
    (nb : n ≤ 0.13) :
    s15_R n b P q u w (-0.12) := by
  have x0 : 0 ≤ P - 0.15 := by linarith
  have y0 : 0 ≤ 0.18 - P := by linarith
  refine s15_tnumA n0 n1 b0 bn b1 b2 H (ql := 0.37) (Q := 0.39000 - 0 * P) (N := 0.945 + 0.32 * P) (zu := 0.1114 - 0.0407 * P)
    (gl := 0.6097 - 0.8996 * P) (by linarith) (by linarith) (by norm_num) ql qQ (by linarith) (by linarith) (by linarith) MN Ww w11 nb
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · nlinarith only [x0, y0, pow_nonneg x0 2, mul_nonneg (pow_nonneg x0 1) (pow_nonneg y0 1), pow_nonneg y0 2]
  · nlinarith only [x0, y0, pow_nonneg x0 3, mul_nonneg (pow_nonneg x0 2) (pow_nonneg y0 1), mul_nonneg (pow_nonneg x0 1) (pow_nonneg y0 2),
      pow_nonneg y0 3]
  · nlinarith only [x0, y0, pow_nonneg x0 1, pow_nonneg y0 1]
  · nlinarith only [x0, y0, pow_nonneg x0 1, pow_nonneg y0 1]
  · nlinarith only [x0, y0, pow_nonneg x0 2, mul_nonneg (pow_nonneg x0 1) (pow_nonneg y0 1), pow_nonneg y0 2]
  · nlinarith only [x0, y0, pow_nonneg x0 3, mul_nonneg (pow_nonneg x0 2) (pow_nonneg y0 1), mul_nonneg (pow_nonneg x0 1) (pow_nonneg y0 2),
      pow_nonneg y0 3]
  · nlinarith only [x0, y0, pow_nonneg x0 1, pow_nonneg y0 1]
  · nlinarith only [x0, y0, pow_nonneg x0 4, mul_nonneg (pow_nonneg x0 3) (pow_nonneg y0 1), mul_nonneg (pow_nonneg x0 2) (pow_nonneg y0 2),
      mul_nonneg (pow_nonneg x0 1) (pow_nonneg y0 3), pow_nonneg y0 4]


lemma s15_t2 {n b P q u w M : ℝ} (n0 : 0.1 ≤ n) (n1 : n ≤ 0.15) (b0 : 0 < b) (bn : b < n) (b1 : b ≤ 0.13)
    (b2 : 0.13 < n → b ≤ 0.118) (H : Adm (1 - n) b P q u w M) (lo : 0.18 ≤ P) (hi : P ≤ 0.21) (ql : 0.37 ≤ q)
    (qQ : q ≤ 0.39000 - 0 * P) (MN : M ^ n ≤ 0.945 + 0.32 * P) (Ww : P - 0.028 ≤ w) (w11 : w ≤ 1.11 * P)
    (nb : n ≤ 0.13) :
    s15_R n b P q u w (-0.12) := by
  have x0 : 0 ≤ P - 0.18 := by linarith
  have y0 : 0 ≤ 0.21 - P := by linarith
  refine s15_tnumA n0 n1 b0 bn b1 b2 H (ql := 0.37) (Q := 0.39000 - 0 * P) (N := 0.945 + 0.32 * P) (zu := 0.1145 - 0.0582 * P)
    (gl := 0.6049 - 0.8727 * P) (by linarith) (by linarith) (by norm_num) ql qQ (by linarith) (by linarith) (by linarith) MN Ww w11 nb
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · nlinarith only [x0, y0, pow_nonneg x0 2, mul_nonneg (pow_nonneg x0 1) (pow_nonneg y0 1), pow_nonneg y0 2]
  · nlinarith only [x0, y0, pow_nonneg x0 3, mul_nonneg (pow_nonneg x0 2) (pow_nonneg y0 1), mul_nonneg (pow_nonneg x0 1) (pow_nonneg y0 2),
      pow_nonneg y0 3]
  · nlinarith only [x0, y0, pow_nonneg x0 1, pow_nonneg y0 1]
  · nlinarith only [x0, y0, pow_nonneg x0 1, pow_nonneg y0 1]
  · nlinarith only [x0, y0, pow_nonneg x0 2, mul_nonneg (pow_nonneg x0 1) (pow_nonneg y0 1), pow_nonneg y0 2]
  · nlinarith only [x0, y0, pow_nonneg x0 3, mul_nonneg (pow_nonneg x0 2) (pow_nonneg y0 1), mul_nonneg (pow_nonneg x0 1) (pow_nonneg y0 2),
      pow_nonneg y0 3]
  · nlinarith only [x0, y0, pow_nonneg x0 1, pow_nonneg y0 1]
  · nlinarith only [x0, y0, pow_nonneg x0 4, mul_nonneg (pow_nonneg x0 3) (pow_nonneg y0 1), mul_nonneg (pow_nonneg x0 2) (pow_nonneg y0 2),
      mul_nonneg (pow_nonneg x0 1) (pow_nonneg y0 3), pow_nonneg y0 4]


lemma s15_t3 {n b P q u w M : ℝ} (n0 : 0.1 ≤ n) (n1 : n ≤ 0.15) (b0 : 0 < b) (bn : b < n) (b1 : b ≤ 0.13)
    (b2 : 0.13 < n → b ≤ 0.118) (H : Adm (1 - n) b P q u w M) (lo : 0.21 ≤ P) (hi : P ≤ 0.23) (ql : 0.37 ≤ q)
    (qQ : q ≤ 0.39000 - 0 * P) (MN : M ^ n ≤ 0.945 + 0.32 * P) (Ww : P - 0.028 ≤ w) (w11 : w ≤ 1.11 * P)
    (nb : n ≤ 0.13) :
    s15_R n b P q u w (-0.12) := by
  have x0 : 0 ≤ P - 0.21 := by linarith
  have y0 : 0 ≤ 0.23 - P := by linarith
  refine s15_tnumA n0 n1 b0 bn b1 b2 H (ql := 0.37) (Q := 0.39000 - 0 * P) (N := 0.945 + 0.32 * P) (zu := 0.1174 - 0.0719 * P)
    (gl := 0.6004 - 0.8512 * P) (by linarith) (by linarith) (by norm_num) ql qQ (by linarith) (by linarith) (by linarith) MN Ww w11 nb
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · nlinarith only [x0, y0, pow_nonneg x0 2, mul_nonneg (pow_nonneg x0 1) (pow_nonneg y0 1), pow_nonneg y0 2]
  · nlinarith only [x0, y0, pow_nonneg x0 3, mul_nonneg (pow_nonneg x0 2) (pow_nonneg y0 1), mul_nonneg (pow_nonneg x0 1) (pow_nonneg y0 2),
      pow_nonneg y0 3]
  · nlinarith only [x0, y0, pow_nonneg x0 1, pow_nonneg y0 1]
  · nlinarith only [x0, y0, pow_nonneg x0 1, pow_nonneg y0 1]
  · nlinarith only [x0, y0, pow_nonneg x0 2, mul_nonneg (pow_nonneg x0 1) (pow_nonneg y0 1), pow_nonneg y0 2]
  · nlinarith only [x0, y0, pow_nonneg x0 3, mul_nonneg (pow_nonneg x0 2) (pow_nonneg y0 1), mul_nonneg (pow_nonneg x0 1) (pow_nonneg y0 2),
      pow_nonneg y0 3]
  · nlinarith only [x0, y0, pow_nonneg x0 1, pow_nonneg y0 1]
  · nlinarith only [x0, y0, pow_nonneg x0 4, mul_nonneg (pow_nonneg x0 3) (pow_nonneg y0 1), mul_nonneg (pow_nonneg x0 2) (pow_nonneg y0 2),
      mul_nonneg (pow_nonneg x0 1) (pow_nonneg y0 3), pow_nonneg y0 4]


lemma s15_t4 {n b P q u w M : ℝ} (n0 : 0.1 ≤ n) (n1 : n ≤ 0.15) (b0 : 0 < b) (bn : b < n) (b1 : b ≤ 0.13)
    (b2 : 0.13 < n → b ≤ 0.118) (H : Adm (1 - n) b P q u w M) (lo : 0.23 ≤ P) (hi : P ≤ 0.26) (ql : 0.37 ≤ q)
    (qQ : q ≤ 0.39000 - 0 * P) (MN : M ^ n ≤ 0.945 + 0.32 * P) (Ww : P - 0.028 ≤ w) (w11 : w ≤ 1.11 * P)
    (nb : n ≤ 0.13) :
    s15_R n b P q u w (-0.12) := by
  have x0 : 0 ≤ P - 0.23 := by linarith
  have y0 : 0 ≤ 0.26 - P := by linarith
  refine s15_tnumA n0 n1 b0 bn b1 b2 H (ql := 0.37) (Q := 0.39000 - 0 * P) (N := 0.945 + 0.32 * P) (zu := 0.1204 - 0.0850 * P)
    (gl := 0.5956 - 0.8305 * P) (by linarith) (by linarith) (by norm_num) ql qQ (by linarith) (by linarith) (by linarith) MN Ww w11 nb
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · nlinarith only [x0, y0, pow_nonneg x0 2, mul_nonneg (pow_nonneg x0 1) (pow_nonneg y0 1), pow_nonneg y0 2]
  · nlinarith only [x0, y0, pow_nonneg x0 3, mul_nonneg (pow_nonneg x0 2) (pow_nonneg y0 1), mul_nonneg (pow_nonneg x0 1) (pow_nonneg y0 2),
      pow_nonneg y0 3]
  · nlinarith only [x0, y0, pow_nonneg x0 1, pow_nonneg y0 1]
  · nlinarith only [x0, y0, pow_nonneg x0 1, pow_nonneg y0 1]
  · nlinarith only [x0, y0, pow_nonneg x0 2, mul_nonneg (pow_nonneg x0 1) (pow_nonneg y0 1), pow_nonneg y0 2]
  · nlinarith only [x0, y0, pow_nonneg x0 3, mul_nonneg (pow_nonneg x0 2) (pow_nonneg y0 1), mul_nonneg (pow_nonneg x0 1) (pow_nonneg y0 2),
      pow_nonneg y0 3]
  · nlinarith only [x0, y0, pow_nonneg x0 1, pow_nonneg y0 1]
  · nlinarith only [x0, y0, pow_nonneg x0 4, mul_nonneg (pow_nonneg x0 3) (pow_nonneg y0 1), mul_nonneg (pow_nonneg x0 2) (pow_nonneg y0 2),
      mul_nonneg (pow_nonneg x0 1) (pow_nonneg y0 3), pow_nonneg y0 4]


lemma s15_t5 {n b P q u w M : ℝ} (n0 : 0.1 ≤ n) (n1 : n ≤ 0.15) (b0 : 0 < b) (bn : b < n) (b1 : b ≤ 0.13)
    (b2 : 0.13 < n → b ≤ 0.118) (H : Adm (1 - n) b P q u w M) (lo : 0.26 ≤ P) (hi : P ≤ 0.28) (ql : 0.37 ≤ q)
    (qQ : q ≤ 0.39000 - 0 * P) (MN : M ^ n ≤ 0.945 + 0.32 * P) (Ww : P - 0.028 ≤ w) (w11 : w ≤ 1.11 * P)
    (nb : n ≤ 0.13) :
    s15_R n b P q u w (-0.12) := by
  have x0 : 0 ≤ P - 0.26 := by linarith
  have y0 : 0 ≤ 0.28 - P := by linarith
  refine s15_tnumA n0 n1 b0 bn b1 b2 H (ql := 0.37) (Q := 0.39000 - 0 * P) (N := 0.945 + 0.32 * P) (zu := 0.1236 - 0.0975 * P)
    (gl := 0.5904 - 0.8105 * P) (by linarith) (by linarith) (by norm_num) ql qQ (by linarith) (by linarith) (by linarith) MN Ww w11 nb
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · nlinarith only [x0, y0, pow_nonneg x0 2, mul_nonneg (pow_nonneg x0 1) (pow_nonneg y0 1), pow_nonneg y0 2]
  · nlinarith only [x0, y0, pow_nonneg x0 3, mul_nonneg (pow_nonneg x0 2) (pow_nonneg y0 1), mul_nonneg (pow_nonneg x0 1) (pow_nonneg y0 2),
      pow_nonneg y0 3]
  · nlinarith only [x0, y0, pow_nonneg x0 1, pow_nonneg y0 1]
  · nlinarith only [x0, y0, pow_nonneg x0 1, pow_nonneg y0 1]
  · nlinarith only [x0, y0, pow_nonneg x0 2, mul_nonneg (pow_nonneg x0 1) (pow_nonneg y0 1), pow_nonneg y0 2]
  · nlinarith only [x0, y0, pow_nonneg x0 3, mul_nonneg (pow_nonneg x0 2) (pow_nonneg y0 1), mul_nonneg (pow_nonneg x0 1) (pow_nonneg y0 2),
      pow_nonneg y0 3]
  · nlinarith only [x0, y0, pow_nonneg x0 1, pow_nonneg y0 1]
  · nlinarith only [x0, y0, pow_nonneg x0 4, mul_nonneg (pow_nonneg x0 3) (pow_nonneg y0 1), mul_nonneg (pow_nonneg x0 2) (pow_nonneg y0 2),
      mul_nonneg (pow_nonneg x0 1) (pow_nonneg y0 3), pow_nonneg y0 4]


lemma s15_t6 {n b P q u w M : ℝ} (n0 : 0.1 ≤ n) (n1 : n ≤ 0.15) (b0 : 0 < b) (bn : b < n) (b1 : b ≤ 0.13)
    (b2 : 0.13 < n → b ≤ 0.118) (H : Adm (1 - n) b P q u w M) (lo : 0.28 ≤ P) (hi : P ≤ 0.3) (ql : 0.37 ≤ q)
    (qQ : q ≤ 0.39000 - 0 * P) (MN : M ^ n ≤ 0.945 + 0.32 * P) (Ww : P - 0.028 ≤ w) (w11 : w ≤ 1.11 * P)
    (nb : n ≤ 0.13) :
    s15_R n b P q u w (-0.12) := by
  have x0 : 0 ≤ P - 0.28 := by linarith
  have y0 : 0 ≤ 0.3 - P := by linarith
  refine s15_tnumA n0 n1 b0 bn b1 b2 H (ql := 0.37) (Q := 0.39000 - 0 * P) (N := 0.945 + 0.32 * P) (zu := 0.1263 - 0.1070 * P)
    (gl := 0.5861 - 0.7950 * P) (by linarith) (by linarith) (by norm_num) ql qQ (by linarith) (by linarith) (by linarith) MN Ww w11 nb
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · nlinarith only [x0, y0, pow_nonneg x0 2, mul_nonneg (pow_nonneg x0 1) (pow_nonneg y0 1), pow_nonneg y0 2]
  · nlinarith only [x0, y0, pow_nonneg x0 3, mul_nonneg (pow_nonneg x0 2) (pow_nonneg y0 1), mul_nonneg (pow_nonneg x0 1) (pow_nonneg y0 2),
      pow_nonneg y0 3]
  · nlinarith only [x0, y0, pow_nonneg x0 1, pow_nonneg y0 1]
  · nlinarith only [x0, y0, pow_nonneg x0 1, pow_nonneg y0 1]
  · nlinarith only [x0, y0, pow_nonneg x0 2, mul_nonneg (pow_nonneg x0 1) (pow_nonneg y0 1), pow_nonneg y0 2]
  · nlinarith only [x0, y0, pow_nonneg x0 3, mul_nonneg (pow_nonneg x0 2) (pow_nonneg y0 1), mul_nonneg (pow_nonneg x0 1) (pow_nonneg y0 2),
      pow_nonneg y0 3]
  · nlinarith only [x0, y0, pow_nonneg x0 1, pow_nonneg y0 1]
  · nlinarith only [x0, y0, pow_nonneg x0 4, mul_nonneg (pow_nonneg x0 3) (pow_nonneg y0 1), mul_nonneg (pow_nonneg x0 2) (pow_nonneg y0 2),
      mul_nonneg (pow_nonneg x0 1) (pow_nonneg y0 3), pow_nonneg y0 4]


lemma s15_t7 {n b P q u w M : ℝ} (n0 : 0.1 ≤ n) (n1 : n ≤ 0.15) (b0 : 0 < b) (bn : b < n) (b1 : b ≤ 0.13)
    (b2 : 0.13 < n → b ≤ 0.118) (H : Adm (1 - n) b P q u w M) (lo : 0.3 ≤ P) (hi : P ≤ 0.32) (ql : 0.37 ≤ q)
    (qQ : q ≤ 0.49352 - 0.344 * P) (MN : M ^ n ≤ 0.891 + 0.5 * P) (Ww : P - 0.028 ≤ w) (w11 : w ≤ 1.11 * P)
    (nb : n ≤ 0.13) :
    s15_R n b P q u w (-0.12) := by
  have x0 : 0 ≤ P - 0.3 := by linarith
  have y0 : 0 ≤ 0.32 - P := by linarith
  refine s15_tnumA n0 n1 b0 bn b1 b2 H (ql := 0.37) (Q := 0.49352 - 0.344 * P) (N := 0.891 + 0.5 * P) (zu := 0.0035 - (-0.3016) * P)
    (gl := 0.6095 - 0.8731 * P) (by linarith) (by linarith) (by norm_num) ql qQ (by linarith) (by linarith) (by linarith) MN Ww w11 nb
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · nlinarith only [x0, y0, pow_nonneg x0 2, mul_nonneg (pow_nonneg x0 1) (pow_nonneg y0 1), pow_nonneg y0 2]
  · nlinarith only [x0, y0, pow_nonneg x0 3, mul_nonneg (pow_nonneg x0 2) (pow_nonneg y0 1), mul_nonneg (pow_nonneg x0 1) (pow_nonneg y0 2),
      pow_nonneg y0 3]
  · nlinarith only [x0, y0, pow_nonneg x0 1, pow_nonneg y0 1]
  · nlinarith only [x0, y0, pow_nonneg x0 1, pow_nonneg y0 1]
  · nlinarith only [x0, y0, pow_nonneg x0 2, mul_nonneg (pow_nonneg x0 1) (pow_nonneg y0 1), pow_nonneg y0 2]
  · nlinarith only [x0, y0, pow_nonneg x0 3, mul_nonneg (pow_nonneg x0 2) (pow_nonneg y0 1), mul_nonneg (pow_nonneg x0 1) (pow_nonneg y0 2),
      pow_nonneg y0 3]
  · nlinarith only [x0, y0, pow_nonneg x0 2, mul_nonneg (pow_nonneg x0 1) (pow_nonneg y0 1), pow_nonneg y0 2]
  · nlinarith only [x0, y0, pow_nonneg x0 5, mul_nonneg (pow_nonneg x0 4) (pow_nonneg y0 1), mul_nonneg (pow_nonneg x0 3) (pow_nonneg y0 2),
      mul_nonneg (pow_nonneg x0 2) (pow_nonneg y0 3), mul_nonneg (pow_nonneg x0 1) (pow_nonneg y0 4), pow_nonneg y0 5]


lemma s15_t8 {n b P q u w M : ℝ} (n0 : 0.1 ≤ n) (n1 : n ≤ 0.15) (b0 : 0 < b) (bn : b < n) (b1 : b ≤ 0.13)
    (b2 : 0.13 < n → b ≤ 0.118) (H : Adm (1 - n) b P q u w M) (lo : 0.32 ≤ P) (hi : P ≤ 0.34) (ql : 0.37 ≤ q)
    (qQ : q ≤ 0.49352 - 0.344 * P) (MN : M ^ n ≤ 0.891 + 0.5 * P) (Ww : P - 0.028 ≤ w) (w11 : w ≤ 1.11 * P)
    (nb : n ≤ 0.13) :
    s15_R n b P q u w (-0.12) := by
  have x0 : 0 ≤ P - 0.32 := by linarith
  have y0 : 0 ≤ 0.34 - P := by linarith
  refine s15_tnumA n0 n1 b0 bn b1 b2 H (ql := 0.37) (Q := 0.49352 - 0.344 * P) (N := 0.891 + 0.5 * P) (zu := 0.0208 - (-0.2474) * P)
    (gl := 0.6014 - 0.8478 * P) (by linarith) (by linarith) (by norm_num) ql qQ (by linarith) (by linarith) (by linarith) MN Ww w11 nb
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · nlinarith only [x0, y0, pow_nonneg x0 2, mul_nonneg (pow_nonneg x0 1) (pow_nonneg y0 1), pow_nonneg y0 2]
  · nlinarith only [x0, y0, pow_nonneg x0 3, mul_nonneg (pow_nonneg x0 2) (pow_nonneg y0 1), mul_nonneg (pow_nonneg x0 1) (pow_nonneg y0 2),
      pow_nonneg y0 3]
  · nlinarith only [x0, y0, pow_nonneg x0 1, pow_nonneg y0 1]
  · nlinarith only [x0, y0, pow_nonneg x0 1, pow_nonneg y0 1]
  · nlinarith only [x0, y0, pow_nonneg x0 2, mul_nonneg (pow_nonneg x0 1) (pow_nonneg y0 1), pow_nonneg y0 2]
  · nlinarith only [x0, y0, pow_nonneg x0 3, mul_nonneg (pow_nonneg x0 2) (pow_nonneg y0 1), mul_nonneg (pow_nonneg x0 1) (pow_nonneg y0 2),
      pow_nonneg y0 3]
  · nlinarith only [x0, y0, pow_nonneg x0 2, mul_nonneg (pow_nonneg x0 1) (pow_nonneg y0 1), pow_nonneg y0 2]
  · nlinarith only [x0, y0, pow_nonneg x0 5, mul_nonneg (pow_nonneg x0 4) (pow_nonneg y0 1), mul_nonneg (pow_nonneg x0 3) (pow_nonneg y0 2),
      mul_nonneg (pow_nonneg x0 2) (pow_nonneg y0 3), mul_nonneg (pow_nonneg x0 1) (pow_nonneg y0 4), pow_nonneg y0 5]


lemma s15_t9 {n b P q u w M : ℝ} (n0 : 0.1 ≤ n) (n1 : n ≤ 0.15) (b0 : 0 < b) (bn : b < n) (b1 : b ≤ 0.13)
    (b2 : 0.13 < n → b ≤ 0.118) (H : Adm (1 - n) b P q u w M) (lo : 0.15 ≤ P) (hi : P ≤ 0.18) (ql : 0.37 ≤ q)
    (qQ : q ≤ 0.39000 - 0 * P) (MN : M ^ n ≤ 0.936 + 0.375 * P) (Ww : P - 0.025 ≤ w) (w11 : w ≤ 1.11 * P)
    (nb : 0.13 < n) :
    s15_R n b P q u w (-0.12) := by
  have x0 : 0 ≤ P - 0.15 := by linarith
  have y0 : 0 ≤ 0.18 - P := by linarith
  refine s15_tnumB n0 n1 b0 bn b1 b2 H (ql := 0.37) (Q := 0.39000 - 0 * P) (N := 0.936 + 0.375 * P) (zu := 0.1059 - 0.0110 * P)
    (gl := 0.6466 - 0.9416 * P) (by linarith) (by linarith) (by norm_num) ql qQ (by linarith) (by linarith) (by linarith) MN Ww w11 nb
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · nlinarith only [x0, y0, pow_nonneg x0 2, mul_nonneg (pow_nonneg x0 1) (pow_nonneg y0 1), pow_nonneg y0 2]
  · nlinarith only [x0, y0, pow_nonneg x0 3, mul_nonneg (pow_nonneg x0 2) (pow_nonneg y0 1), mul_nonneg (pow_nonneg x0 1) (pow_nonneg y0 2),
      pow_nonneg y0 3]
  · nlinarith only [x0, y0, pow_nonneg x0 1, pow_nonneg y0 1]
  · nlinarith only [x0, y0, pow_nonneg x0 1, pow_nonneg y0 1]
  · nlinarith only [x0, y0, pow_nonneg x0 3, mul_nonneg (pow_nonneg x0 2) (pow_nonneg y0 1), mul_nonneg (pow_nonneg x0 1) (pow_nonneg y0 2),
      pow_nonneg y0 3]
  · nlinarith only [x0, y0, pow_nonneg x0 3, mul_nonneg (pow_nonneg x0 2) (pow_nonneg y0 1), mul_nonneg (pow_nonneg x0 1) (pow_nonneg y0 2),
      pow_nonneg y0 3]
  · nlinarith only [x0, y0, pow_nonneg x0 1, pow_nonneg y0 1]
  · nlinarith only [x0, y0, pow_nonneg x0 4, mul_nonneg (pow_nonneg x0 3) (pow_nonneg y0 1), mul_nonneg (pow_nonneg x0 2) (pow_nonneg y0 2),
      mul_nonneg (pow_nonneg x0 1) (pow_nonneg y0 3), pow_nonneg y0 4]


lemma s15_t10 {n b P q u w M : ℝ} (n0 : 0.1 ≤ n) (n1 : n ≤ 0.15) (b0 : 0 < b) (bn : b < n) (b1 : b ≤ 0.13)
    (b2 : 0.13 < n → b ≤ 0.118) (H : Adm (1 - n) b P q u w M) (lo : 0.18 ≤ P) (hi : P ≤ 0.21) (ql : 0.37 ≤ q)
    (qQ : q ≤ 0.39000 - 0 * P) (MN : M ^ n ≤ 0.936 + 0.375 * P) (Ww : P - 0.025 ≤ w) (w11 : w ≤ 1.11 * P)
    (nb : 0.13 < n) :
    s15_R n b P q u w (-0.12) := by
  have x0 : 0 ≤ P - 0.18 := by linarith
  have y0 : 0 ≤ 0.21 - P := by linarith
  refine s15_tnumB n0 n1 b0 bn b1 b2 H (ql := 0.37) (Q := 0.39000 - 0 * P) (N := 0.936 + 0.375 * P) (zu := 0.1097 - 0.0325 * P)
    (gl := 0.6407 - 0.9087 * P) (by linarith) (by linarith) (by norm_num) ql qQ (by linarith) (by linarith) (by linarith) MN Ww w11 nb
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · nlinarith only [x0, y0, pow_nonneg x0 2, mul_nonneg (pow_nonneg x0 1) (pow_nonneg y0 1), pow_nonneg y0 2]
  · nlinarith only [x0, y0, pow_nonneg x0 3, mul_nonneg (pow_nonneg x0 2) (pow_nonneg y0 1), mul_nonneg (pow_nonneg x0 1) (pow_nonneg y0 2),
      pow_nonneg y0 3]
  · nlinarith only [x0, y0, pow_nonneg x0 1, pow_nonneg y0 1]
  · nlinarith only [x0, y0, pow_nonneg x0 1, pow_nonneg y0 1]
  · nlinarith only [x0, y0, pow_nonneg x0 3, mul_nonneg (pow_nonneg x0 2) (pow_nonneg y0 1), mul_nonneg (pow_nonneg x0 1) (pow_nonneg y0 2),
      pow_nonneg y0 3]
  · nlinarith only [x0, y0, pow_nonneg x0 3, mul_nonneg (pow_nonneg x0 2) (pow_nonneg y0 1), mul_nonneg (pow_nonneg x0 1) (pow_nonneg y0 2),
      pow_nonneg y0 3]
  · nlinarith only [x0, y0, pow_nonneg x0 1, pow_nonneg y0 1]
  · nlinarith only [x0, y0, pow_nonneg x0 4, mul_nonneg (pow_nonneg x0 3) (pow_nonneg y0 1), mul_nonneg (pow_nonneg x0 2) (pow_nonneg y0 2),
      mul_nonneg (pow_nonneg x0 1) (pow_nonneg y0 3), pow_nonneg y0 4]


lemma s15_t11 {n b P q u w M : ℝ} (n0 : 0.1 ≤ n) (n1 : n ≤ 0.15) (b0 : 0 < b) (bn : b < n) (b1 : b ≤ 0.13)
    (b2 : 0.13 < n → b ≤ 0.118) (H : Adm (1 - n) b P q u w M) (lo : 0.21 ≤ P) (hi : P ≤ 0.23) (ql : 0.37 ≤ q)
    (qQ : q ≤ 0.39000 - 0 * P) (MN : M ^ n ≤ 0.936 + 0.375 * P) (Ww : P - 0.025 ≤ w) (w11 : w ≤ 1.11 * P)
    (nb : 0.13 < n) :
    s15_R n b P q u w (-0.12) := by
  have x0 : 0 ≤ P - 0.21 := by linarith
  have y0 : 0 ≤ 0.23 - P := by linarith
  refine s15_tnumB n0 n1 b0 bn b1 b2 H (ql := 0.37) (Q := 0.39000 - 0 * P) (N := 0.936 + 0.375 * P) (zu := 0.1133 - 0.0495 * P)
    (gl := 0.6353 - 0.8827 * P) (by linarith) (by linarith) (by norm_num) ql qQ (by linarith) (by linarith) (by linarith) MN Ww w11 nb
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · nlinarith only [x0, y0, pow_nonneg x0 2, mul_nonneg (pow_nonneg x0 1) (pow_nonneg y0 1), pow_nonneg y0 2]
  · nlinarith only [x0, y0, pow_nonneg x0 3, mul_nonneg (pow_nonneg x0 2) (pow_nonneg y0 1), mul_nonneg (pow_nonneg x0 1) (pow_nonneg y0 2),
      pow_nonneg y0 3]
  · nlinarith only [x0, y0, pow_nonneg x0 1, pow_nonneg y0 1]
  · nlinarith only [x0, y0, pow_nonneg x0 1, pow_nonneg y0 1]
  · nlinarith only [x0, y0, pow_nonneg x0 2, mul_nonneg (pow_nonneg x0 1) (pow_nonneg y0 1), pow_nonneg y0 2]
  · nlinarith only [x0, y0, pow_nonneg x0 3, mul_nonneg (pow_nonneg x0 2) (pow_nonneg y0 1), mul_nonneg (pow_nonneg x0 1) (pow_nonneg y0 2),
      pow_nonneg y0 3]
  · nlinarith only [x0, y0, pow_nonneg x0 1, pow_nonneg y0 1]
  · nlinarith only [x0, y0, pow_nonneg x0 4, mul_nonneg (pow_nonneg x0 3) (pow_nonneg y0 1), mul_nonneg (pow_nonneg x0 2) (pow_nonneg y0 2),
      mul_nonneg (pow_nonneg x0 1) (pow_nonneg y0 3), pow_nonneg y0 4]


lemma s15_t12 {n b P q u w M : ℝ} (n0 : 0.1 ≤ n) (n1 : n ≤ 0.15) (b0 : 0 < b) (bn : b < n) (b1 : b ≤ 0.13)
    (b2 : 0.13 < n → b ≤ 0.118) (H : Adm (1 - n) b P q u w M) (lo : 0.23 ≤ P) (hi : P ≤ 0.26) (ql : 0.37 ≤ q)
    (qQ : q ≤ 0.39000 - 0 * P) (MN : M ^ n ≤ 0.936 + 0.375 * P) (Ww : P - 0.025 ≤ w) (w11 : w ≤ 1.11 * P)
    (nb : 0.13 < n) :
    s15_R n b P q u w (-0.12) := by
  have x0 : 0 ≤ P - 0.23 := by linarith
  have y0 : 0 ≤ 0.26 - P := by linarith
  refine s15_tnumB n0 n1 b0 bn b1 b2 H (ql := 0.37) (Q := 0.39000 - 0 * P) (N := 0.936 + 0.375 * P) (zu := 0.1170 - 0.0656 * P)
    (gl := 0.6295 - 0.8577 * P) (by linarith) (by linarith) (by norm_num) ql qQ (by linarith) (by linarith) (by linarith) MN Ww w11 nb
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · nlinarith only [x0, y0, pow_nonneg x0 2, mul_nonneg (pow_nonneg x0 1) (pow_nonneg y0 1), pow_nonneg y0 2]
  · nlinarith only [x0, y0, pow_nonneg x0 3, mul_nonneg (pow_nonneg x0 2) (pow_nonneg y0 1), mul_nonneg (pow_nonneg x0 1) (pow_nonneg y0 2),
      pow_nonneg y0 3]
  · nlinarith only [x0, y0, pow_nonneg x0 1, pow_nonneg y0 1]
  · nlinarith only [x0, y0, pow_nonneg x0 1, pow_nonneg y0 1]
  · nlinarith only [x0, y0, pow_nonneg x0 3, mul_nonneg (pow_nonneg x0 2) (pow_nonneg y0 1), mul_nonneg (pow_nonneg x0 1) (pow_nonneg y0 2),
      pow_nonneg y0 3]
  · nlinarith only [x0, y0, pow_nonneg x0 3, mul_nonneg (pow_nonneg x0 2) (pow_nonneg y0 1), mul_nonneg (pow_nonneg x0 1) (pow_nonneg y0 2),
      pow_nonneg y0 3]
  · nlinarith only [x0, y0, pow_nonneg x0 1, pow_nonneg y0 1]
  · nlinarith only [x0, y0, pow_nonneg x0 4, mul_nonneg (pow_nonneg x0 3) (pow_nonneg y0 1), mul_nonneg (pow_nonneg x0 2) (pow_nonneg y0 2),
      mul_nonneg (pow_nonneg x0 1) (pow_nonneg y0 3), pow_nonneg y0 4]


lemma s15_t13 {n b P q u w M : ℝ} (n0 : 0.1 ≤ n) (n1 : n ≤ 0.15) (b0 : 0 < b) (bn : b < n) (b1 : b ≤ 0.13)
    (b2 : 0.13 < n → b ≤ 0.118) (H : Adm (1 - n) b P q u w M) (lo : 0.26 ≤ P) (hi : P ≤ 0.28) (ql : 0.37 ≤ q)
    (qQ : q ≤ 0.39000 - 0 * P) (MN : M ^ n ≤ 0.936 + 0.375 * P) (Ww : P - 0.025 ≤ w) (w11 : w ≤ 1.11 * P)
    (nb : 0.13 < n) :
    s15_R n b P q u w (-0.12) := by
  have x0 : 0 ≤ P - 0.26 := by linarith
  have y0 : 0 ≤ 0.28 - P := by linarith
  refine s15_tnumB n0 n1 b0 bn b1 b2 H (ql := 0.37) (Q := 0.39000 - 0 * P) (N := 0.936 + 0.375 * P) (zu := 0.1209 - 0.0808 * P)
    (gl := 0.6233 - 0.8338 * P) (by linarith) (by linarith) (by norm_num) ql qQ (by linarith) (by linarith) (by linarith) MN Ww w11 nb
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · nlinarith only [x0, y0, pow_nonneg x0 2, mul_nonneg (pow_nonneg x0 1) (pow_nonneg y0 1), pow_nonneg y0 2]
  · nlinarith only [x0, y0, pow_nonneg x0 3, mul_nonneg (pow_nonneg x0 2) (pow_nonneg y0 1), mul_nonneg (pow_nonneg x0 1) (pow_nonneg y0 2),
      pow_nonneg y0 3]
  · nlinarith only [x0, y0, pow_nonneg x0 1, pow_nonneg y0 1]
  · nlinarith only [x0, y0, pow_nonneg x0 1, pow_nonneg y0 1]
  · nlinarith only [x0, y0, pow_nonneg x0 2, mul_nonneg (pow_nonneg x0 1) (pow_nonneg y0 1), pow_nonneg y0 2]
  · nlinarith only [x0, y0, pow_nonneg x0 3, mul_nonneg (pow_nonneg x0 2) (pow_nonneg y0 1), mul_nonneg (pow_nonneg x0 1) (pow_nonneg y0 2),
      pow_nonneg y0 3]
  · nlinarith only [x0, y0, pow_nonneg x0 1, pow_nonneg y0 1]
  · nlinarith only [x0, y0, pow_nonneg x0 4, mul_nonneg (pow_nonneg x0 3) (pow_nonneg y0 1), mul_nonneg (pow_nonneg x0 2) (pow_nonneg y0 2),
      mul_nonneg (pow_nonneg x0 1) (pow_nonneg y0 3), pow_nonneg y0 4]


lemma s15_t14 {n b P q u w M : ℝ} (n0 : 0.1 ≤ n) (n1 : n ≤ 0.15) (b0 : 0 < b) (bn : b < n) (b1 : b ≤ 0.13)
    (b2 : 0.13 < n → b ≤ 0.118) (H : Adm (1 - n) b P q u w M) (lo : 0.28 ≤ P) (hi : P ≤ 0.3) (ql : 0.37 ≤ q)
    (qQ : q ≤ 0.39000 - 0 * P) (MN : M ^ n ≤ 0.936 + 0.375 * P) (Ww : P - 0.025 ≤ w) (w11 : w ≤ 1.11 * P)
    (nb : 0.13 < n) :
    s15_R n b P q u w (-0.12) := by
  have x0 : 0 ≤ P - 0.28 := by linarith
  have y0 : 0 ≤ 0.3 - P := by linarith
  refine s15_tnumB n0 n1 b0 bn b1 b2 H (ql := 0.37) (Q := 0.39000 - 0 * P) (N := 0.936 + 0.375 * P) (zu := 0.1242 - 0.0925 * P)
    (gl := 0.6181 - 0.8153 * P) (by linarith) (by linarith) (by norm_num) ql qQ (by linarith) (by linarith) (by linarith) MN Ww w11 nb
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · nlinarith only [x0, y0, pow_nonneg x0 2, mul_nonneg (pow_nonneg x0 1) (pow_nonneg y0 1), pow_nonneg y0 2]
  · nlinarith only [x0, y0, pow_nonneg x0 3, mul_nonneg (pow_nonneg x0 2) (pow_nonneg y0 1), mul_nonneg (pow_nonneg x0 1) (pow_nonneg y0 2),
      pow_nonneg y0 3]
  · nlinarith only [x0, y0, pow_nonneg x0 1, pow_nonneg y0 1]
  · nlinarith only [x0, y0, pow_nonneg x0 1, pow_nonneg y0 1]
  · nlinarith only [x0, y0, pow_nonneg x0 2, mul_nonneg (pow_nonneg x0 1) (pow_nonneg y0 1), pow_nonneg y0 2]
  · nlinarith only [x0, y0, pow_nonneg x0 3, mul_nonneg (pow_nonneg x0 2) (pow_nonneg y0 1), mul_nonneg (pow_nonneg x0 1) (pow_nonneg y0 2),
      pow_nonneg y0 3]
  · nlinarith only [x0, y0, pow_nonneg x0 1, pow_nonneg y0 1]
  · nlinarith only [x0, y0, pow_nonneg x0 4, mul_nonneg (pow_nonneg x0 3) (pow_nonneg y0 1), mul_nonneg (pow_nonneg x0 2) (pow_nonneg y0 2),
      mul_nonneg (pow_nonneg x0 1) (pow_nonneg y0 3), pow_nonneg y0 4]


lemma s15_t15 {n b P q u w M : ℝ} (n0 : 0.1 ≤ n) (n1 : n ≤ 0.15) (b0 : 0 < b) (bn : b < n) (b1 : b ≤ 0.13)
    (b2 : 0.13 < n → b ≤ 0.118) (H : Adm (1 - n) b P q u w M) (lo : 0.3 ≤ P) (hi : P ≤ 0.32) (ql : 0.37 ≤ q)
    (qQ : q ≤ 0.39000 - 0 * P) (MN : M ^ n ≤ 0.881 + 0.56 * P) (Ww : P - 0.025 ≤ w) (w11 : w ≤ 1.11 * P)
    (nb : 0.13 < n) :
    s15_R n b P q u w (-0.12) := by
  have x0 : 0 ≤ P - 0.3 := by linarith
  have y0 : 0 ≤ 0.32 - P := by linarith
  refine s15_tnumB n0 n1 b0 bn b1 b2 H (ql := 0.37) (Q := 0.39000 - 0 * P) (N := 0.881 + 0.56 * P) (zu := 0.1074 - 0.0358 * P)
    (gl := 0.6402 - 0.8899 * P) (by linarith) (by linarith) (by norm_num) ql qQ (by linarith) (by linarith) (by linarith) MN Ww w11 nb
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · nlinarith only [x0, y0, pow_nonneg x0 2, mul_nonneg (pow_nonneg x0 1) (pow_nonneg y0 1), pow_nonneg y0 2]
  · nlinarith only [x0, y0, pow_nonneg x0 3, mul_nonneg (pow_nonneg x0 2) (pow_nonneg y0 1), mul_nonneg (pow_nonneg x0 1) (pow_nonneg y0 2),
      pow_nonneg y0 3]
  · nlinarith only [x0, y0, pow_nonneg x0 1, pow_nonneg y0 1]
  · nlinarith only [x0, y0, pow_nonneg x0 1, pow_nonneg y0 1]
  · nlinarith only [x0, y0, pow_nonneg x0 2, mul_nonneg (pow_nonneg x0 1) (pow_nonneg y0 1), pow_nonneg y0 2]
  · nlinarith only [x0, y0, pow_nonneg x0 3, mul_nonneg (pow_nonneg x0 2) (pow_nonneg y0 1), mul_nonneg (pow_nonneg x0 1) (pow_nonneg y0 2),
      pow_nonneg y0 3]
  · nlinarith only [x0, y0, pow_nonneg x0 1, pow_nonneg y0 1]
  · nlinarith only [x0, y0, pow_nonneg x0 4, mul_nonneg (pow_nonneg x0 3) (pow_nonneg y0 1), mul_nonneg (pow_nonneg x0 2) (pow_nonneg y0 2),
      mul_nonneg (pow_nonneg x0 1) (pow_nonneg y0 3), pow_nonneg y0 4]


lemma s15_t16 {n b P q u w M : ℝ} (n0 : 0.1 ≤ n) (n1 : n ≤ 0.15) (b0 : 0 < b) (bn : b < n) (b1 : b ≤ 0.13)
    (b2 : 0.13 < n → b ≤ 0.118) (H : Adm (1 - n) b P q u w M) (lo : 0.32 ≤ P) (hi : P ≤ 0.34) (ql : 0.37 ≤ q)
    (qQ : q ≤ 0.48996 - 0.312 * P) (MN : M ^ n ≤ 0.881 + 0.56 * P) (Ww : P - 0.025 ≤ w) (w11 : w ≤ 1.11 * P)
    (nb : 0.13 < n) :
    s15_R n b P q u w (-0.12) := by
  have x0 : 0 ≤ P - 0.32 := by linarith
  have y0 : 0 ≤ 0.34 - P := by linarith
  refine s15_tnumB n0 n1 b0 bn b1 b2 H (ql := 0.37) (Q := 0.48996 - 0.312 * P) (N := 0.881 + 0.56 * P) (zu := 0.0190 - (-0.2403) * P)
    (gl := 0.6311 - 0.8615 * P) (by linarith) (by linarith) (by norm_num) ql qQ (by linarith) (by linarith) (by linarith) MN Ww w11 nb
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · nlinarith only [x0, y0, pow_nonneg x0 2, mul_nonneg (pow_nonneg x0 1) (pow_nonneg y0 1), pow_nonneg y0 2]
  · nlinarith only [x0, y0, pow_nonneg x0 3, mul_nonneg (pow_nonneg x0 2) (pow_nonneg y0 1), mul_nonneg (pow_nonneg x0 1) (pow_nonneg y0 2),
      pow_nonneg y0 3]
  · nlinarith only [x0, y0, pow_nonneg x0 1, pow_nonneg y0 1]
  · nlinarith only [x0, y0, pow_nonneg x0 1, pow_nonneg y0 1]
  · nlinarith only [x0, y0, pow_nonneg x0 2, mul_nonneg (pow_nonneg x0 1) (pow_nonneg y0 1), pow_nonneg y0 2]
  · nlinarith only [x0, y0, pow_nonneg x0 3, mul_nonneg (pow_nonneg x0 2) (pow_nonneg y0 1), mul_nonneg (pow_nonneg x0 1) (pow_nonneg y0 2),
      pow_nonneg y0 3]
  · nlinarith only [x0, y0, pow_nonneg x0 2, mul_nonneg (pow_nonneg x0 1) (pow_nonneg y0 1), pow_nonneg y0 2]
  · nlinarith only [x0, y0, pow_nonneg x0 5, mul_nonneg (pow_nonneg x0 4) (pow_nonneg y0 1), mul_nonneg (pow_nonneg x0 3) (pow_nonneg y0 2),
      mul_nonneg (pow_nonneg x0 2) (pow_nonneg y0 3), mul_nonneg (pow_nonneg x0 1) (pow_nonneg y0 4), pow_nonneg y0 5]


lemma s15_t17 {n b P q u w M : ℝ} (n0 : 0.1 ≤ n) (n1 : n ≤ 0.15) (b0 : 0 < b) (bn : b < n) (b1 : b ≤ 0.13)
    (b2 : 0.13 < n → b ≤ 0.118) (H : Adm (1 - n) b P q u w M) (lo : 0.15 ≤ P) (hi : P ≤ 0.18) (ql : 0.39 ≤ q)
    (qQ : q ≤ 0.41100 - 0 * P) (MN : M ^ n ≤ 0.945 + 0.32 * P) (Ww : P - 0.028 ≤ w) (w11 : w ≤ 1.11 * P)
    (nb : n ≤ 0.13) :
    s15_R n b P q u w (-0.12) := by
  have x0 : 0 ≤ P - 0.15 := by linarith
  have y0 : 0 ≤ 0.18 - P := by linarith
  refine s15_tnumA n0 n1 b0 bn b1 b2 H (ql := 0.39) (Q := 0.41100 - 0 * P) (N := 0.945 + 0.32 * P) (zu := 0.0717 - (-0.0173) * P)
    (gl := 0.6670 - 0.9882 * P) (by linarith) (by linarith) (by norm_num) ql qQ (by linarith) (by linarith) (by linarith) MN Ww w11 nb
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · nlinarith only [x0, y0, pow_nonneg x0 2, mul_nonneg (pow_nonneg x0 1) (pow_nonneg y0 1), pow_nonneg y0 2]
  · nlinarith only [x0, y0, pow_nonneg x0 3, mul_nonneg (pow_nonneg x0 2) (pow_nonneg y0 1), mul_nonneg (pow_nonneg x0 1) (pow_nonneg y0 2),
      pow_nonneg y0 3]
  · nlinarith only [x0, y0, pow_nonneg x0 1, pow_nonneg y0 1]
  · nlinarith only [x0, y0, pow_nonneg x0 1, pow_nonneg y0 1]
  · nlinarith only [x0, y0, pow_nonneg x0 2, mul_nonneg (pow_nonneg x0 1) (pow_nonneg y0 1), pow_nonneg y0 2]
  · nlinarith only [x0, y0, pow_nonneg x0 3, mul_nonneg (pow_nonneg x0 2) (pow_nonneg y0 1), mul_nonneg (pow_nonneg x0 1) (pow_nonneg y0 2),
      pow_nonneg y0 3]
  · nlinarith only [x0, y0, pow_nonneg x0 1, pow_nonneg y0 1]
  · nlinarith only [x0, y0, pow_nonneg x0 4, mul_nonneg (pow_nonneg x0 3) (pow_nonneg y0 1), mul_nonneg (pow_nonneg x0 2) (pow_nonneg y0 2),
      mul_nonneg (pow_nonneg x0 1) (pow_nonneg y0 3), pow_nonneg y0 4]


lemma s15_t18 {n b P q u w M : ℝ} (n0 : 0.1 ≤ n) (n1 : n ≤ 0.15) (b0 : 0 < b) (bn : b < n) (b1 : b ≤ 0.13)
    (b2 : 0.13 < n → b ≤ 0.118) (H : Adm (1 - n) b P q u w M) (lo : 0.18 ≤ P) (hi : P ≤ 0.21) (ql : 0.39 ≤ q)
    (qQ : q ≤ 0.43940 - 0.14 * P) (MN : M ^ n ≤ 0.945 + 0.32 * P) (Ww : P - 0.028 ≤ w) (w11 : w ≤ 1.11 * P)
    (nb : n ≤ 0.13) :
    s15_R n b P q u w (-0.12) := by
  have x0 : 0 ≤ P - 0.18 := by linarith
  have y0 : 0 ≤ 0.21 - P := by linarith
  refine s15_tnumA n0 n1 b0 bn b1 b2 H (ql := 0.39) (Q := 0.43940 - 0.14 * P) (N := 0.945 + 0.32 * P) (zu := 0.0358 - (-0.1922) * P)
    (gl := 0.6616 - 0.9577 * P) (by linarith) (by linarith) (by norm_num) ql qQ (by linarith) (by linarith) (by linarith) MN Ww w11 nb
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · nlinarith only [x0, y0, pow_nonneg x0 2, mul_nonneg (pow_nonneg x0 1) (pow_nonneg y0 1), pow_nonneg y0 2]
  · nlinarith only [x0, y0, pow_nonneg x0 3, mul_nonneg (pow_nonneg x0 2) (pow_nonneg y0 1), mul_nonneg (pow_nonneg x0 1) (pow_nonneg y0 2),
      pow_nonneg y0 3]
  · nlinarith only [x0, y0, pow_nonneg x0 1, pow_nonneg y0 1]
  · nlinarith only [x0, y0, pow_nonneg x0 1, pow_nonneg y0 1]
  · nlinarith only [x0, y0, pow_nonneg x0 3, mul_nonneg (pow_nonneg x0 2) (pow_nonneg y0 1), mul_nonneg (pow_nonneg x0 1) (pow_nonneg y0 2),
      pow_nonneg y0 3]
  · nlinarith only [x0, y0, pow_nonneg x0 3, mul_nonneg (pow_nonneg x0 2) (pow_nonneg y0 1), mul_nonneg (pow_nonneg x0 1) (pow_nonneg y0 2),
      pow_nonneg y0 3]
  · nlinarith only [x0, y0, pow_nonneg x0 2, mul_nonneg (pow_nonneg x0 1) (pow_nonneg y0 1), pow_nonneg y0 2]
  · nlinarith only [x0, y0, pow_nonneg x0 5, mul_nonneg (pow_nonneg x0 4) (pow_nonneg y0 1), mul_nonneg (pow_nonneg x0 3) (pow_nonneg y0 2),
      mul_nonneg (pow_nonneg x0 2) (pow_nonneg y0 3), mul_nonneg (pow_nonneg x0 1) (pow_nonneg y0 4), pow_nonneg y0 5]


lemma s15_t19 {n b P q u w M : ℝ} (n0 : 0.1 ≤ n) (n1 : n ≤ 0.15) (b0 : 0 < b) (bn : b < n) (b1 : b ≤ 0.13)
    (b2 : 0.13 < n → b ≤ 0.118) (H : Adm (1 - n) b P q u w M) (lo : 0.21 ≤ P) (hi : P ≤ 0.23) (ql : 0.39 ≤ q)
    (qQ : q ≤ 0.43940 - 0.14 * P) (MN : M ^ n ≤ 0.945 + 0.32 * P) (Ww : P - 0.028 ≤ w) (w11 : w ≤ 1.11 * P)
    (nb : n ≤ 0.13) :
    s15_R n b P q u w (-0.12) := by
  have x0 : 0 ≤ P - 0.21 := by linarith
  have y0 : 0 ≤ 0.23 - P := by linarith
  refine s15_tnumA n0 n1 b0 bn b1 b2 H (ql := 0.39) (Q := 0.43940 - 0.14 * P) (N := 0.945 + 0.32 * P) (zu := 0.0429 - (-0.1580) * P)
    (gl := 0.6565 - 0.9334 * P) (by linarith) (by linarith) (by norm_num) ql qQ (by linarith) (by linarith) (by linarith) MN Ww w11 nb
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · nlinarith only [x0, y0, pow_nonneg x0 2, mul_nonneg (pow_nonneg x0 1) (pow_nonneg y0 1), pow_nonneg y0 2]
  · nlinarith only [x0, y0, pow_nonneg x0 3, mul_nonneg (pow_nonneg x0 2) (pow_nonneg y0 1), mul_nonneg (pow_nonneg x0 1) (pow_nonneg y0 2),
      pow_nonneg y0 3]
  · nlinarith only [x0, y0, pow_nonneg x0 1, pow_nonneg y0 1]
  · nlinarith only [x0, y0, pow_nonneg x0 1, pow_nonneg y0 1]
  · nlinarith only [x0, y0, pow_nonneg x0 2, mul_nonneg (pow_nonneg x0 1) (pow_nonneg y0 1), pow_nonneg y0 2]
  · nlinarith only [x0, y0, pow_nonneg x0 3, mul_nonneg (pow_nonneg x0 2) (pow_nonneg y0 1), mul_nonneg (pow_nonneg x0 1) (pow_nonneg y0 2),
      pow_nonneg y0 3]
  · nlinarith only [x0, y0, pow_nonneg x0 2, mul_nonneg (pow_nonneg x0 1) (pow_nonneg y0 1), pow_nonneg y0 2]
  · nlinarith only [x0, y0, pow_nonneg x0 5, mul_nonneg (pow_nonneg x0 4) (pow_nonneg y0 1), mul_nonneg (pow_nonneg x0 3) (pow_nonneg y0 2),
      mul_nonneg (pow_nonneg x0 2) (pow_nonneg y0 3), mul_nonneg (pow_nonneg x0 1) (pow_nonneg y0 4), pow_nonneg y0 5]


lemma s15_t20 {n b P q u w M : ℝ} (n0 : 0.1 ≤ n) (n1 : n ≤ 0.15) (b0 : 0 < b) (bn : b < n) (b1 : b ≤ 0.13)
    (b2 : 0.13 < n → b ≤ 0.118) (H : Adm (1 - n) b P q u w M) (lo : 0.23 ≤ P) (hi : P ≤ 0.26) (ql : 0.39 ≤ q)
    (qQ : q ≤ 0.46396 - 0.246 * P) (MN : M ^ n ≤ 0.945 + 0.32 * P) (Ww : P - 0.028 ≤ w) (w11 : w ≤ 1.11 * P)
    (nb : n ≤ 0.13) :
    s15_R n b P q u w (-0.12) := by
  have x0 : 0 ≤ P - 0.23 := by linarith
  have y0 : 0 ≤ 0.26 - P := by linarith
  refine s15_tnumA n0 n1 b0 bn b1 b2 H (ql := 0.39) (Q := 0.46396 - 0.246 * P) (N := 0.945 + 0.32 * P) (zu := 0.0215 - (-0.2510) * P)
    (gl := 0.6511 - 0.9099 * P) (by linarith) (by linarith) (by norm_num) ql qQ (by linarith) (by linarith) (by linarith) MN Ww w11 nb
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · nlinarith only [x0, y0, pow_nonneg x0 2, mul_nonneg (pow_nonneg x0 1) (pow_nonneg y0 1), pow_nonneg y0 2]
  · nlinarith only [x0, y0, pow_nonneg x0 3, mul_nonneg (pow_nonneg x0 2) (pow_nonneg y0 1), mul_nonneg (pow_nonneg x0 1) (pow_nonneg y0 2),
      pow_nonneg y0 3]
  · nlinarith only [x0, y0, pow_nonneg x0 1, pow_nonneg y0 1]
  · nlinarith only [x0, y0, pow_nonneg x0 1, pow_nonneg y0 1]
  · nlinarith only [x0, y0, pow_nonneg x0 2, mul_nonneg (pow_nonneg x0 1) (pow_nonneg y0 1), pow_nonneg y0 2]
  · nlinarith only [x0, y0, pow_nonneg x0 3, mul_nonneg (pow_nonneg x0 2) (pow_nonneg y0 1), mul_nonneg (pow_nonneg x0 1) (pow_nonneg y0 2),
      pow_nonneg y0 3]
  · nlinarith only [x0, y0, pow_nonneg x0 2, mul_nonneg (pow_nonneg x0 1) (pow_nonneg y0 1), pow_nonneg y0 2]
  · nlinarith only [x0, y0, pow_nonneg x0 5, mul_nonneg (pow_nonneg x0 4) (pow_nonneg y0 1), mul_nonneg (pow_nonneg x0 3) (pow_nonneg y0 2),
      mul_nonneg (pow_nonneg x0 2) (pow_nonneg y0 3), mul_nonneg (pow_nonneg x0 1) (pow_nonneg y0 4), pow_nonneg y0 5]


lemma s15_t21 {n b P q u w M : ℝ} (n0 : 0.1 ≤ n) (n1 : n ≤ 0.15) (b0 : 0 < b) (bn : b < n) (b1 : b ≤ 0.13)
    (b2 : 0.13 < n → b ≤ 0.118) (H : Adm (1 - n) b P q u w M) (lo : 0.26 ≤ P) (hi : P ≤ 0.28) (ql : 0.39 ≤ q)
    (qQ : q ≤ 0.46396 - 0.246 * P) (MN : M ^ n ≤ 0.945 + 0.32 * P) (Ww : P - 0.028 ≤ w) (w11 : w ≤ 1.11 * P)
    (nb : n ≤ 0.13) :
    s15_R n b P q u w (-0.12) := by
  have x0 : 0 ≤ P - 0.26 := by linarith
  have y0 : 0 ≤ 0.28 - P := by linarith
  refine s15_tnumA n0 n1 b0 bn b1 b2 H (ql := 0.39) (Q := 0.46396 - 0.246 * P) (N := 0.945 + 0.32 * P) (zu := 0.0333 - (-0.2049) * P)
    (gl := 0.6453 - 0.8874 * P) (by linarith) (by linarith) (by norm_num) ql qQ (by linarith) (by linarith) (by linarith) MN Ww w11 nb
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · nlinarith only [x0, y0, pow_nonneg x0 2, mul_nonneg (pow_nonneg x0 1) (pow_nonneg y0 1), pow_nonneg y0 2]
  · nlinarith only [x0, y0, pow_nonneg x0 3, mul_nonneg (pow_nonneg x0 2) (pow_nonneg y0 1), mul_nonneg (pow_nonneg x0 1) (pow_nonneg y0 2),
      pow_nonneg y0 3]
  · nlinarith only [x0, y0, pow_nonneg x0 1, pow_nonneg y0 1]
  · nlinarith only [x0, y0, pow_nonneg x0 1, pow_nonneg y0 1]
  · nlinarith only [x0, y0, pow_nonneg x0 2, mul_nonneg (pow_nonneg x0 1) (pow_nonneg y0 1), pow_nonneg y0 2]
  · nlinarith only [x0, y0, pow_nonneg x0 3, mul_nonneg (pow_nonneg x0 2) (pow_nonneg y0 1), mul_nonneg (pow_nonneg x0 1) (pow_nonneg y0 2),
      pow_nonneg y0 3]
  · nlinarith only [x0, y0, pow_nonneg x0 2, mul_nonneg (pow_nonneg x0 1) (pow_nonneg y0 1), pow_nonneg y0 2]
  · nlinarith only [x0, y0, pow_nonneg x0 5, mul_nonneg (pow_nonneg x0 4) (pow_nonneg y0 1), mul_nonneg (pow_nonneg x0 3) (pow_nonneg y0 2),
      mul_nonneg (pow_nonneg x0 2) (pow_nonneg y0 3), mul_nonneg (pow_nonneg x0 1) (pow_nonneg y0 4), pow_nonneg y0 5]


lemma s15_t22 {n b P q u w M : ℝ} (n0 : 0.1 ≤ n) (n1 : n ≤ 0.15) (b0 : 0 < b) (bn : b < n) (b1 : b ≤ 0.13)
    (b2 : 0.13 < n → b ≤ 0.118) (H : Adm (1 - n) b P q u w M) (lo : 0.28 ≤ P) (hi : P ≤ 0.3) (ql : 0.39 ≤ q)
    (qQ : q ≤ 0.46396 - 0.246 * P) (MN : M ^ n ≤ 0.945 + 0.32 * P) (Ww : P - 0.028 ≤ w) (w11 : w ≤ 1.11 * P)
    (nb : n ≤ 0.13) :
    s15_R n b P q u w (-0.12) := by
  have x0 : 0 ≤ P - 0.28 := by linarith
  have y0 : 0 ≤ 0.3 - P := by linarith
  refine s15_tnumA n0 n1 b0 bn b1 b2 H (ql := 0.39) (Q := 0.46396 - 0.246 * P) (N := 0.945 + 0.32 * P) (zu := 0.0433 - (-0.1694) * P)
    (gl := 0.6404 - 0.8699 * P) (by linarith) (by linarith) (by norm_num) ql qQ (by linarith) (by linarith) (by linarith) MN Ww w11 nb
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · nlinarith only [x0, y0, pow_nonneg x0 2, mul_nonneg (pow_nonneg x0 1) (pow_nonneg y0 1), pow_nonneg y0 2]
  · nlinarith only [x0, y0, pow_nonneg x0 3, mul_nonneg (pow_nonneg x0 2) (pow_nonneg y0 1), mul_nonneg (pow_nonneg x0 1) (pow_nonneg y0 2),
      pow_nonneg y0 3]
  · nlinarith only [x0, y0, pow_nonneg x0 1, pow_nonneg y0 1]
  · nlinarith only [x0, y0, pow_nonneg x0 1, pow_nonneg y0 1]
  · nlinarith only [x0, y0, pow_nonneg x0 2, mul_nonneg (pow_nonneg x0 1) (pow_nonneg y0 1), pow_nonneg y0 2]
  · nlinarith only [x0, y0, pow_nonneg x0 3, mul_nonneg (pow_nonneg x0 2) (pow_nonneg y0 1), mul_nonneg (pow_nonneg x0 1) (pow_nonneg y0 2),
      pow_nonneg y0 3]
  · nlinarith only [x0, y0, pow_nonneg x0 2, mul_nonneg (pow_nonneg x0 1) (pow_nonneg y0 1), pow_nonneg y0 2]
  · nlinarith only [x0, y0, pow_nonneg x0 5, mul_nonneg (pow_nonneg x0 4) (pow_nonneg y0 1), mul_nonneg (pow_nonneg x0 3) (pow_nonneg y0 2),
      mul_nonneg (pow_nonneg x0 2) (pow_nonneg y0 3), mul_nonneg (pow_nonneg x0 1) (pow_nonneg y0 4), pow_nonneg y0 5]


lemma s15_t23 {n b P q u w M : ℝ} (n0 : 0.1 ≤ n) (n1 : n ≤ 0.15) (b0 : 0 < b) (bn : b < n) (b1 : b ≤ 0.13)
    (b2 : 0.13 < n → b ≤ 0.118) (H : Adm (1 - n) b P q u w M) (lo : 0.3 ≤ P) (hi : P ≤ 0.301) (ql : 0.39 ≤ q)
    (qQ : q ≤ 0.49352 - 0.344 * P) (MN : M ^ n ≤ 0.891 + 0.5 * P) (Ww : P - 0.028 ≤ w) (w11 : w ≤ 1.11 * P)
    (nb : n ≤ 0.13) :
    s15_R n b P q u w (-0.12) := by
  have x0 : 0 ≤ P - 0.3 := by linarith
  have y0 : 0 ≤ 0.301 - P := by linarith
  refine s15_tnumA n0 n1 b0 bn b1 b2 H (ql := 0.39) (Q := 0.49352 - 0.344 * P) (N := 0.891 + 0.5 * P) (zu := -0.0045 - (-0.3282) * P)
    (gl := 0.6708 - 0.9711 * P) (by linarith) (by linarith) (by norm_num) ql qQ (by linarith) (by linarith) (by linarith) MN Ww w11 nb
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · nlinarith only [x0, y0, pow_nonneg x0 2, mul_nonneg (pow_nonneg x0 1) (pow_nonneg y0 1), pow_nonneg y0 2]
  · nlinarith only [x0, y0, pow_nonneg x0 3, mul_nonneg (pow_nonneg x0 2) (pow_nonneg y0 1), mul_nonneg (pow_nonneg x0 1) (pow_nonneg y0 2),
      pow_nonneg y0 3]
  · nlinarith only [x0, y0, pow_nonneg x0 1, pow_nonneg y0 1]
  · nlinarith only [x0, y0, pow_nonneg x0 1, pow_nonneg y0 1]
  · nlinarith only [x0, y0, pow_nonneg x0 2, mul_nonneg (pow_nonneg x0 1) (pow_nonneg y0 1), pow_nonneg y0 2]
  · nlinarith only [x0, y0, pow_nonneg x0 3, mul_nonneg (pow_nonneg x0 2) (pow_nonneg y0 1), mul_nonneg (pow_nonneg x0 1) (pow_nonneg y0 2),
      pow_nonneg y0 3]
  · nlinarith only [x0, y0, pow_nonneg x0 2, mul_nonneg (pow_nonneg x0 1) (pow_nonneg y0 1), pow_nonneg y0 2]
  · nlinarith only [x0, y0, pow_nonneg x0 5, mul_nonneg (pow_nonneg x0 4) (pow_nonneg y0 1), mul_nonneg (pow_nonneg x0 3) (pow_nonneg y0 2),
      mul_nonneg (pow_nonneg x0 2) (pow_nonneg y0 3), mul_nonneg (pow_nonneg x0 1) (pow_nonneg y0 4), pow_nonneg y0 5]


lemma s15_t24 {n b P q u w M : ℝ} (n0 : 0.1 ≤ n) (n1 : n ≤ 0.15) (b0 : 0 < b) (bn : b < n) (b1 : b ≤ 0.13)
    (b2 : 0.13 < n → b ≤ 0.118) (H : Adm (1 - n) b P q u w M) (lo : 0.15 ≤ P) (hi : P ≤ 0.18) (ql : 0.39 ≤ q)
    (qQ : q ≤ 0.41100 - 0 * P) (MN : M ^ n ≤ 0.936 + 0.375 * P) (Ww : P - 0.025 ≤ w) (w11 : w ≤ 1.11 * P)
    (nb : 0.13 < n) :
    s15_R n b P q u w (-0.12) := by
  have x0 : 0 ≤ P - 0.15 := by linarith
  have y0 : 0 ≤ 0.18 - P := by linarith
  refine s15_tnumB n0 n1 b0 bn b1 b2 H (ql := 0.39) (Q := 0.41100 - 0 * P) (N := 0.936 + 0.375 * P) (zu := 0.0660 - (-0.0491) * P)
    (gl := 0.7048 - 1.0355 * P) (by linarith) (by linarith) (by norm_num) ql qQ (by linarith) (by linarith) (by linarith) MN Ww w11 nb
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · nlinarith only [x0, y0, pow_nonneg x0 2, mul_nonneg (pow_nonneg x0 1) (pow_nonneg y0 1), pow_nonneg y0 2]
  · nlinarith only [x0, y0, pow_nonneg x0 3, mul_nonneg (pow_nonneg x0 2) (pow_nonneg y0 1), mul_nonneg (pow_nonneg x0 1) (pow_nonneg y0 2),
      pow_nonneg y0 3]
  · nlinarith only [x0, y0, pow_nonneg x0 1, pow_nonneg y0 1]
  · nlinarith only [x0, y0, pow_nonneg x0 1, pow_nonneg y0 1]
  · nlinarith only [x0, y0, pow_nonneg x0 3, mul_nonneg (pow_nonneg x0 2) (pow_nonneg y0 1), mul_nonneg (pow_nonneg x0 1) (pow_nonneg y0 2),
      pow_nonneg y0 3]
  · nlinarith only [x0, y0, pow_nonneg x0 3, mul_nonneg (pow_nonneg x0 2) (pow_nonneg y0 1), mul_nonneg (pow_nonneg x0 1) (pow_nonneg y0 2),
      pow_nonneg y0 3]
  · nlinarith only [x0, y0, pow_nonneg x0 1, pow_nonneg y0 1]
  · nlinarith only [x0, y0, pow_nonneg x0 4, mul_nonneg (pow_nonneg x0 3) (pow_nonneg y0 1), mul_nonneg (pow_nonneg x0 2) (pow_nonneg y0 2),
      mul_nonneg (pow_nonneg x0 1) (pow_nonneg y0 3), pow_nonneg y0 4]


lemma s15_t25 {n b P q u w M : ℝ} (n0 : 0.1 ≤ n) (n1 : n ≤ 0.15) (b0 : 0 < b) (bn : b < n) (b1 : b ≤ 0.13)
    (b2 : 0.13 < n → b ≤ 0.118) (H : Adm (1 - n) b P q u w M) (lo : 0.18 ≤ P) (hi : P ≤ 137 / 700) (ql : 0.39 ≤ q)
    (qQ : q ≤ 0.41100 - 0 * P) (MN : M ^ n ≤ 0.936 + 0.375 * P) (Ww : P - 0.025 ≤ w) (w11 : w ≤ 1.11 * P)
    (nb : 0.13 < n) :
    s15_R n b P q u w (-0.12) := by
  have x0 : 0 ≤ P - 0.18 := by linarith
  have y0 : 0 ≤ 137 / 700 - P := by linarith
  refine s15_tnumB n0 n1 b0 bn b1 b2 H (ql := 0.39) (Q := 0.41100 - 0 * P) (N := 0.936 + 0.375 * P) (zu := 0.0691 - (-0.0313) * P)
    (gl := 0.6997 - 1.0069 * P) (by linarith) (by linarith) (by norm_num) ql qQ (by linarith) (by linarith) (by linarith) MN Ww w11 nb
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · nlinarith only [x0, y0, pow_nonneg x0 2, mul_nonneg (pow_nonneg x0 1) (pow_nonneg y0 1), pow_nonneg y0 2]
  · nlinarith only [x0, y0, pow_nonneg x0 3, mul_nonneg (pow_nonneg x0 2) (pow_nonneg y0 1), mul_nonneg (pow_nonneg x0 1) (pow_nonneg y0 2),
      pow_nonneg y0 3]
  · nlinarith only [x0, y0, pow_nonneg x0 1, pow_nonneg y0 1]
  · nlinarith only [x0, y0, pow_nonneg x0 1, pow_nonneg y0 1]
  · nlinarith only [x0, y0, pow_nonneg x0 2, mul_nonneg (pow_nonneg x0 1) (pow_nonneg y0 1), pow_nonneg y0 2]
  · nlinarith only [x0, y0, pow_nonneg x0 3, mul_nonneg (pow_nonneg x0 2) (pow_nonneg y0 1), mul_nonneg (pow_nonneg x0 1) (pow_nonneg y0 2),
      pow_nonneg y0 3]
  · nlinarith only [x0, y0, pow_nonneg x0 1, pow_nonneg y0 1]
  · nlinarith only [x0, y0, pow_nonneg x0 4, mul_nonneg (pow_nonneg x0 3) (pow_nonneg y0 1), mul_nonneg (pow_nonneg x0 2) (pow_nonneg y0 2),
      mul_nonneg (pow_nonneg x0 1) (pow_nonneg y0 3), pow_nonneg y0 4]


lemma s15_t26 {n b P q u w M : ℝ} (n0 : 0.1 ≤ n) (n1 : n ≤ 0.15) (b0 : 0 < b) (bn : b < n) (b1 : b ≤ 0.13)
    (b2 : 0.13 < n → b ≤ 0.118) (H : Adm (1 - n) b P q u w M) (lo : 137 / 700 ≤ P) (hi : P ≤ 0.21) (ql : 0.39 ≤ q)
    (qQ : q ≤ 0.43355 - 0.105 * P) (MN : M ^ n ≤ 0.936 + 0.375 * P) (Ww : P - 0.025 ≤ w) (w11 : w ≤ 1.11 * P)
    (nb : 0.13 < n) :
    s15_R n b P q u w (-0.12) := by
  have x0 : 0 ≤ P - 137 / 700 := by linarith
  have y0 : 0 ≤ 0.21 - P := by linarith
  refine s15_tnumB n0 n1 b0 bn b1 b2 H (ql := 0.39) (Q := 0.43355 - 0.105 * P) (N := 0.936 + 0.375 * P) (zu := 0.0406 - (-0.1633) * P)
    (gl := 0.6962 - 0.9887 * P) (by linarith) (by linarith) (by norm_num) ql qQ (by linarith) (by linarith) (by linarith) MN Ww w11 nb
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · nlinarith only [x0, y0, pow_nonneg x0 2, mul_nonneg (pow_nonneg x0 1) (pow_nonneg y0 1), pow_nonneg y0 2]
  · nlinarith only [x0, y0, pow_nonneg x0 3, mul_nonneg (pow_nonneg x0 2) (pow_nonneg y0 1), mul_nonneg (pow_nonneg x0 1) (pow_nonneg y0 2),
      pow_nonneg y0 3]
  · nlinarith only [x0, y0, pow_nonneg x0 1, pow_nonneg y0 1]
  · nlinarith only [x0, y0, pow_nonneg x0 1, pow_nonneg y0 1]
  · nlinarith only [x0, y0, pow_nonneg x0 2, mul_nonneg (pow_nonneg x0 1) (pow_nonneg y0 1), pow_nonneg y0 2]
  · nlinarith only [x0, y0, pow_nonneg x0 3, mul_nonneg (pow_nonneg x0 2) (pow_nonneg y0 1), mul_nonneg (pow_nonneg x0 1) (pow_nonneg y0 2),
      pow_nonneg y0 3]
  · nlinarith only [x0, y0, pow_nonneg x0 2, mul_nonneg (pow_nonneg x0 1) (pow_nonneg y0 1), pow_nonneg y0 2]
  · nlinarith only [x0, y0, pow_nonneg x0 5, mul_nonneg (pow_nonneg x0 4) (pow_nonneg y0 1), mul_nonneg (pow_nonneg x0 3) (pow_nonneg y0 2),
      mul_nonneg (pow_nonneg x0 2) (pow_nonneg y0 3), mul_nonneg (pow_nonneg x0 1) (pow_nonneg y0 4), pow_nonneg y0 5]


lemma s15_t27 {n b P q u w M : ℝ} (n0 : 0.1 ≤ n) (n1 : n ≤ 0.15) (b0 : 0 < b) (bn : b < n) (b1 : b ≤ 0.13)
    (b2 : 0.13 < n → b ≤ 0.118) (H : Adm (1 - n) b P q u w M) (lo : 0.21 ≤ P) (hi : P ≤ 0.23) (ql : 0.39 ≤ q)
    (qQ : q ≤ 0.43355 - 0.105 * P) (MN : M ^ n ≤ 0.936 + 0.375 * P) (Ww : P - 0.025 ≤ w) (w11 : w ≤ 1.11 * P)
    (nb : 0.13 < n) :
    s15_R n b P q u w (-0.12) := by
  have x0 : 0 ≤ P - 0.21 := by linarith
  have y0 : 0 ≤ 0.23 - P := by linarith
  refine s15_tnumB n0 n1 b0 bn b1 b2 H (ql := 0.39) (Q := 0.43355 - 0.105 * P) (N := 0.936 + 0.375 * P) (zu := 0.0454 - (-0.1407) * P)
    (gl := 0.6919 - 0.9686 * P) (by linarith) (by linarith) (by norm_num) ql qQ (by linarith) (by linarith) (by linarith) MN Ww w11 nb
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · nlinarith only [x0, y0, pow_nonneg x0 2, mul_nonneg (pow_nonneg x0 1) (pow_nonneg y0 1), pow_nonneg y0 2]
  · nlinarith only [x0, y0, pow_nonneg x0 3, mul_nonneg (pow_nonneg x0 2) (pow_nonneg y0 1), mul_nonneg (pow_nonneg x0 1) (pow_nonneg y0 2),
      pow_nonneg y0 3]
  · nlinarith only [x0, y0, pow_nonneg x0 1, pow_nonneg y0 1]
  · nlinarith only [x0, y0, pow_nonneg x0 1, pow_nonneg y0 1]
  · nlinarith only [x0, y0, pow_nonneg x0 2, mul_nonneg (pow_nonneg x0 1) (pow_nonneg y0 1), pow_nonneg y0 2]
  · nlinarith only [x0, y0, pow_nonneg x0 3, mul_nonneg (pow_nonneg x0 2) (pow_nonneg y0 1), mul_nonneg (pow_nonneg x0 1) (pow_nonneg y0 2),
      pow_nonneg y0 3]
  · nlinarith only [x0, y0, pow_nonneg x0 2, mul_nonneg (pow_nonneg x0 1) (pow_nonneg y0 1), pow_nonneg y0 2]
  · nlinarith only [x0, y0, pow_nonneg x0 5, mul_nonneg (pow_nonneg x0 4) (pow_nonneg y0 1), mul_nonneg (pow_nonneg x0 3) (pow_nonneg y0 2),
      mul_nonneg (pow_nonneg x0 2) (pow_nonneg y0 3), mul_nonneg (pow_nonneg x0 1) (pow_nonneg y0 4), pow_nonneg y0 5]


lemma s15_t28 {n b P q u w M : ℝ} (n0 : 0.1 ≤ n) (n1 : n ≤ 0.15) (b0 : 0 < b) (bn : b < n) (b1 : b ≤ 0.13)
    (b2 : 0.13 < n → b ≤ 0.118) (H : Adm (1 - n) b P q u w M) (lo : 0.23 ≤ P) (hi : P ≤ 0.26) (ql : 0.39 ≤ q)
    (qQ : q ≤ 0.45704 - 0.204 * P) (MN : M ^ n ≤ 0.936 + 0.375 * P) (Ww : P - 0.025 ≤ w) (w11 : w ≤ 1.11 * P)
    (nb : 0.13 < n) :
    s15_R n b P q u w (-0.12) := by
  have x0 : 0 ≤ P - 0.23 := by linarith
  have y0 : 0 ≤ 0.26 - P := by linarith
  refine s15_tnumB n0 n1 b0 bn b1 b2 H (ql := 0.39) (Q := 0.45704 - 0.204 * P) (N := 0.936 + 0.375 * P) (zu := 0.0248 - (-0.2270) * P)
    (gl := 0.6854 - 0.9403 * P) (by linarith) (by linarith) (by norm_num) ql qQ (by linarith) (by linarith) (by linarith) MN Ww w11 nb
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · nlinarith only [x0, y0, pow_nonneg x0 2, mul_nonneg (pow_nonneg x0 1) (pow_nonneg y0 1), pow_nonneg y0 2]
  · nlinarith only [x0, y0, pow_nonneg x0 3, mul_nonneg (pow_nonneg x0 2) (pow_nonneg y0 1), mul_nonneg (pow_nonneg x0 1) (pow_nonneg y0 2),
      pow_nonneg y0 3]
  · nlinarith only [x0, y0, pow_nonneg x0 1, pow_nonneg y0 1]
  · nlinarith only [x0, y0, pow_nonneg x0 1, pow_nonneg y0 1]
  · nlinarith only [x0, y0, pow_nonneg x0 3, mul_nonneg (pow_nonneg x0 2) (pow_nonneg y0 1), mul_nonneg (pow_nonneg x0 1) (pow_nonneg y0 2),
      pow_nonneg y0 3]
  · nlinarith only [x0, y0, pow_nonneg x0 3, mul_nonneg (pow_nonneg x0 2) (pow_nonneg y0 1), mul_nonneg (pow_nonneg x0 1) (pow_nonneg y0 2),
      pow_nonneg y0 3]
  · nlinarith only [x0, y0, pow_nonneg x0 2, mul_nonneg (pow_nonneg x0 1) (pow_nonneg y0 1), pow_nonneg y0 2]
  · nlinarith only [x0, y0, pow_nonneg x0 5, mul_nonneg (pow_nonneg x0 4) (pow_nonneg y0 1), mul_nonneg (pow_nonneg x0 3) (pow_nonneg y0 2),
      mul_nonneg (pow_nonneg x0 2) (pow_nonneg y0 3), mul_nonneg (pow_nonneg x0 1) (pow_nonneg y0 4), pow_nonneg y0 5]


lemma s15_t29 {n b P q u w M : ℝ} (n0 : 0.1 ≤ n) (n1 : n ≤ 0.15) (b0 : 0 < b) (bn : b < n) (b1 : b ≤ 0.13)
    (b2 : 0.13 < n → b ≤ 0.118) (H : Adm (1 - n) b P q u w M) (lo : 0.26 ≤ P) (hi : P ≤ 0.28) (ql : 0.39 ≤ q)
    (qQ : q ≤ 0.45704 - 0.204 * P) (MN : M ^ n ≤ 0.936 + 0.375 * P) (Ww : P - 0.025 ≤ w) (w11 : w ≤ 1.11 * P)
    (nb : 0.13 < n) :
    s15_R n b P q u w (-0.12) := by
  have x0 : 0 ≤ P - 0.26 := by linarith
  have y0 : 0 ≤ 0.28 - P := by linarith
  refine s15_tnumB n0 n1 b0 bn b1 b2 H (ql := 0.39) (Q := 0.45704 - 0.204 * P) (N := 0.936 + 0.375 * P) (zu := 0.0361 - (-0.1829) * P)
    (gl := 0.6784 - 0.9133 * P) (by linarith) (by linarith) (by norm_num) ql qQ (by linarith) (by linarith) (by linarith) MN Ww w11 nb
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · nlinarith only [x0, y0, pow_nonneg x0 2, mul_nonneg (pow_nonneg x0 1) (pow_nonneg y0 1), pow_nonneg y0 2]
  · nlinarith only [x0, y0, pow_nonneg x0 3, mul_nonneg (pow_nonneg x0 2) (pow_nonneg y0 1), mul_nonneg (pow_nonneg x0 1) (pow_nonneg y0 2),
      pow_nonneg y0 3]
  · nlinarith only [x0, y0, pow_nonneg x0 1, pow_nonneg y0 1]
  · nlinarith only [x0, y0, pow_nonneg x0 1, pow_nonneg y0 1]
  · nlinarith only [x0, y0, pow_nonneg x0 2, mul_nonneg (pow_nonneg x0 1) (pow_nonneg y0 1), pow_nonneg y0 2]
  · nlinarith only [x0, y0, pow_nonneg x0 3, mul_nonneg (pow_nonneg x0 2) (pow_nonneg y0 1), mul_nonneg (pow_nonneg x0 1) (pow_nonneg y0 2),
      pow_nonneg y0 3]
  · nlinarith only [x0, y0, pow_nonneg x0 2, mul_nonneg (pow_nonneg x0 1) (pow_nonneg y0 1), pow_nonneg y0 2]
  · nlinarith only [x0, y0, pow_nonneg x0 5, mul_nonneg (pow_nonneg x0 4) (pow_nonneg y0 1), mul_nonneg (pow_nonneg x0 3) (pow_nonneg y0 2),
      mul_nonneg (pow_nonneg x0 2) (pow_nonneg y0 3), mul_nonneg (pow_nonneg x0 1) (pow_nonneg y0 4), pow_nonneg y0 5]


lemma s15_t30 {n b P q u w M : ℝ} (n0 : 0.1 ≤ n) (n1 : n ≤ 0.15) (b0 : 0 < b) (bn : b < n) (b1 : b ≤ 0.13)
    (b2 : 0.13 < n → b ≤ 0.118) (H : Adm (1 - n) b P q u w M) (lo : 0.28 ≤ P) (hi : P ≤ 0.3) (ql : 0.39 ≤ q)
    (qQ : q ≤ 0.45704 - 0.204 * P) (MN : M ^ n ≤ 0.936 + 0.375 * P) (Ww : P - 0.025 ≤ w) (w11 : w ≤ 1.11 * P)
    (nb : 0.13 < n) :
    s15_R n b P q u w (-0.12) := by
  have x0 : 0 ≤ P - 0.28 := by linarith
  have y0 : 0 ≤ 0.3 - P := by linarith
  refine s15_tnumB n0 n1 b0 bn b1 b2 H (ql := 0.39) (Q := 0.45704 - 0.204 * P) (N := 0.936 + 0.375 * P) (zu := 0.0456 - (-0.1491) * P)
    (gl := 0.6726 - 0.8925 * P) (by linarith) (by linarith) (by norm_num) ql qQ (by linarith) (by linarith) (by linarith) MN Ww w11 nb
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · nlinarith only [x0, y0, pow_nonneg x0 2, mul_nonneg (pow_nonneg x0 1) (pow_nonneg y0 1), pow_nonneg y0 2]
  · nlinarith only [x0, y0, pow_nonneg x0 3, mul_nonneg (pow_nonneg x0 2) (pow_nonneg y0 1), mul_nonneg (pow_nonneg x0 1) (pow_nonneg y0 2),
      pow_nonneg y0 3]
  · nlinarith only [x0, y0, pow_nonneg x0 1, pow_nonneg y0 1]
  · nlinarith only [x0, y0, pow_nonneg x0 1, pow_nonneg y0 1]
  · nlinarith only [x0, y0, pow_nonneg x0 2, mul_nonneg (pow_nonneg x0 1) (pow_nonneg y0 1), pow_nonneg y0 2]
  · nlinarith only [x0, y0, pow_nonneg x0 3, mul_nonneg (pow_nonneg x0 2) (pow_nonneg y0 1), mul_nonneg (pow_nonneg x0 1) (pow_nonneg y0 2),
      pow_nonneg y0 3]
  · nlinarith only [x0, y0, pow_nonneg x0 2, mul_nonneg (pow_nonneg x0 1) (pow_nonneg y0 1), pow_nonneg y0 2]
  · nlinarith only [x0, y0, pow_nonneg x0 5, mul_nonneg (pow_nonneg x0 4) (pow_nonneg y0 1), mul_nonneg (pow_nonneg x0 3) (pow_nonneg y0 2),
      mul_nonneg (pow_nonneg x0 2) (pow_nonneg y0 3), mul_nonneg (pow_nonneg x0 1) (pow_nonneg y0 4), pow_nonneg y0 5]


lemma s15_t31 {n b P q u w M : ℝ} (n0 : 0.1 ≤ n) (n1 : n ≤ 0.15) (b0 : 0 < b) (bn : b < n) (b1 : b ≤ 0.13)
    (b2 : 0.13 < n → b ≤ 0.118) (H : Adm (1 - n) b P q u w M) (lo : 0.3 ≤ P) (hi : P ≤ 0.321) (ql : 0.39 ≤ q)
    (qQ : q ≤ 0.48996 - 0.312 * P) (MN : M ^ n ≤ 0.881 + 0.56 * P) (Ww : P - 0.025 ≤ w) (w11 : w ≤ 1.11 * P)
    (nb : 0.13 < n) :
    s15_R n b P q u w (-0.12) := by
  have x0 : 0 ≤ P - 0.3 := by linarith
  have y0 : 0 ≤ 0.321 - P := by linarith
  refine s15_tnumB n0 n1 b0 bn b1 b2 H (ql := 0.39) (Q := 0.48996 - 0.312 * P) (N := 0.881 + 0.56 * P) (zu := 0.0022 - (-0.2927) * P)
    (gl := 0.6970 - 0.9749 * P) (by linarith) (by linarith) (by norm_num) ql qQ (by linarith) (by linarith) (by linarith) MN Ww w11 nb
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · nlinarith only [x0, y0, pow_nonneg x0 2, mul_nonneg (pow_nonneg x0 1) (pow_nonneg y0 1), pow_nonneg y0 2]
  · nlinarith only [x0, y0, pow_nonneg x0 3, mul_nonneg (pow_nonneg x0 2) (pow_nonneg y0 1), mul_nonneg (pow_nonneg x0 1) (pow_nonneg y0 2),
      pow_nonneg y0 3]
  · nlinarith only [x0, y0, pow_nonneg x0 1, pow_nonneg y0 1]
  · nlinarith only [x0, y0, pow_nonneg x0 1, pow_nonneg y0 1]
  · nlinarith only [x0, y0, pow_nonneg x0 2, mul_nonneg (pow_nonneg x0 1) (pow_nonneg y0 1), pow_nonneg y0 2]
  · nlinarith only [x0, y0, pow_nonneg x0 3, mul_nonneg (pow_nonneg x0 2) (pow_nonneg y0 1), mul_nonneg (pow_nonneg x0 1) (pow_nonneg y0 2),
      pow_nonneg y0 3]
  · nlinarith only [x0, y0, pow_nonneg x0 2, mul_nonneg (pow_nonneg x0 1) (pow_nonneg y0 1), pow_nonneg y0 2]
  · nlinarith only [x0, y0, pow_nonneg x0 5, mul_nonneg (pow_nonneg x0 4) (pow_nonneg y0 1), mul_nonneg (pow_nonneg x0 3) (pow_nonneg y0 2),
      mul_nonneg (pow_nonneg x0 2) (pow_nonneg y0 3), mul_nonneg (pow_nonneg x0 1) (pow_nonneg y0 4), pow_nonneg y0 5]


end Smol1
