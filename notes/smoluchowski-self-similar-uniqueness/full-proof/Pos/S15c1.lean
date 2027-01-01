import Pos.S15h

namespace Smol1
open Real MeasureTheory Set

/-! NEXT-CONTACT: the table rows at the two bands. -/

/-- clear denominators in the row test -/
lemma s15_numP {q1 N E W K P G ε A1 : ℝ} (D0 : 0 < N + W * (N - 2 * q1)) (N0 : 0 < N) (G0 : 0 < G)
    (h : A1 ^ 2 * ((N + W * (N - 2 * q1)) * G)
      < ((1 - 2.066 * q1 - K * P) * (N + W * (N - 2 * q1)) - q1 * E * ((1 - W) * (N - 2 * q1)))
        * (G * (1.5 * P + (A1 + 2.03 * P) ^ 2) - (A1 + ε * (2.03 * P)) ^ 2)) :
    A1 ^ 2 < (1 - q1 * (2.066 + E * ((1 - W) * (1 - 2 * q1 / N) / (1 + W * (1 - 2 * q1 / N)))) - K * P)
      * (1.5 * P + (A1 + 2.03 * P) ^ 2 - (A1 + ε * (2.03 * P)) ^ 2 / G) := by
  have e1 : (1 - W) * (1 - 2 * q1 / N) / (1 + W * (1 - 2 * q1 / N))
      = (1 - W) * (N - 2 * q1) / (N + W * (N - 2 * q1)) := by
    have e2 : 1 - 2 * q1 / N = (N - 2 * q1) / N := by field_simp
    have e3 : 1 + W * ((N - 2 * q1) / N) = (N + W * (N - 2 * q1)) / N := by field_simp
    rw [e2, e3, ← mul_div_assoc, div_div_div_cancel_right₀ N0.ne']
  have e4 : 1 - q1 * (2.066 + E * ((1 - W) * (N - 2 * q1) / (N + W * (N - 2 * q1)))) - K * P
      = ((1 - 2.066 * q1 - K * P) * (N + W * (N - 2 * q1)) - q1 * E * ((1 - W) * (N - 2 * q1)))
        / (N + W * (N - 2 * q1)) := by
    rw [eq_div_iff D0.ne']
    have := div_mul_cancel₀ ((1 - W) * (N - 2 * q1)) D0.ne'
    linear_combination (-(q1 * E)) * this
  have e5 : 1.5 * P + (A1 + 2.03 * P) ^ 2 - (A1 + ε * (2.03 * P)) ^ 2 / G
      = (G * (1.5 * P + (A1 + 2.03 * P) ^ 2) - (A1 + ε * (2.03 * P)) ^ 2) / G := by
    field_simp
  rw [e1, e4, e5, div_mul_div_comm, lt_div_iff₀ (mul_pos D0 G0)]
  exact h

/-- `M^n ≤ N` from `M ≤ c` and `c^l ≤ N` with `l ≤ n` -/
lemma s15_Mn {M c N n : ℝ} {k m : ℕ} (M0 : 0 ≤ M) (Mc : M ≤ c) (c0 : 0 < c) (c1 : c ≤ 1) (ln : (k:ℝ) / m ≤ n)
    (n0 : 0 ≤ n) (N0 : 0 ≤ N) (m0 : m ≠ 0) (h : c ^ k ≤ N ^ m) : M ^ n ≤ N :=
  ((rpow_le_rpow M0 Mc n0).trans (rpow_le_rpow_of_exponent_ge c0 c1 ln)).trans (s15_rp_le c0.le N0 m0 h)

/-- the row test of NEXT-CONTACT at `q₁`, with `A₁ = 2.01 q₁ min(P/.72, r)` -/
def s15_test (q1 N E G K ε r P : ℝ) : Prop :=
  ∀ A1 : ℝ, A1 = 2.01 * q1 * (P / 0.72) ∨ A1 = 2.01 * q1 * r → 0 < A1 → A1 ≤ 0.13 →
    (P / 0.72 ≤ r → A1 = 2.01 * q1 * (P / 0.72)) → (r ≤ P / 0.72 → A1 = 2.01 * q1 * r) →
    0 < 1.5 * P + (A1 + 2.03 * P) ^ 2 - (A1 + ε * (2.03 * P)) ^ 2 / G ∧
    A1 ^ 2 * ((N + (P - 0.028) * (N - 2 * q1)) * G)
      < ((1 - 2.066 * q1 - K * P) * (N + (P - 0.028) * (N - 2 * q1)) - q1 * E * ((1 - (P - 0.028)) * (N - 2 * q1)))
        * (G * (1.5 * P + (A1 + 2.03 * P) ^ 2) - (A1 + ε * (2.03 * P)) ^ 2)

set_option maxHeartbeats 400000 in
lemma s15_row1 (P : ℝ) (P0 : 0 < P) (P1 : 0.072 ≤ P) (P2 : P ≤ 0.15) :
    s15_test 0.38 1 0.92 0.45 0.422 0.260 0.13 P := by
  unfold s15_test
  intro A1 _ A10 A13 h1 h2
  rcases le_total (P / 0.72) 0.13 with c | c
  · rw [h1 c]
    have c' : P ≤ 0.0936 := by rw [div_le_iff₀ (by norm_num)] at c; linarith
    have hp := mul_nonneg (sub_nonneg.2 P1) (sub_nonneg.2 c')
    constructor
    · norm_num; nlinarith only [P1, c', hp]
    · norm_num; nlinarith only [P1, c', hp, mul_nonneg hp P0.le, mul_nonneg hp (mul_nonneg P0.le P0.le)]
  · rw [h2 c]
    have c' : 0.0936 ≤ P := by rw [le_div_iff₀ (by norm_num)] at c; linarith
    have hp := mul_nonneg (sub_nonneg.2 c') (sub_nonneg.2 P2)
    constructor
    · norm_num; nlinarith only [P2, c', hp]
    · norm_num; nlinarith only [P2, c', hp, mul_nonneg hp P0.le, mul_nonneg hp (mul_nonneg P0.le P0.le)]

set_option maxHeartbeats 400000 in
lemma s15_row2 (P : ℝ) (P0 : 0 < P) (P1 : 0.072 ≤ P) (P2 : P ≤ 0.15) (P93 : 0.0936 ≤ P) :
    s15_test 0.38 1 0.92 0.48 0.385 0.268 0.15 P := by
  unfold s15_test
  intro A1 _ A10 A13 h1 h2
  have P93 : 0.0936 ≤ P := by linarith
  rcases le_total (P / 0.72) 0.15 with c | c
  · rw [h1 c]
    have c' : P ≤ 0.108 := by rw [div_le_iff₀ (by norm_num)] at c; linarith
    have hp := mul_nonneg (sub_nonneg.2 P93) (sub_nonneg.2 c')
    constructor
    · norm_num; nlinarith only [P93, c', hp]
    · norm_num; nlinarith only [P93, c', hp, mul_nonneg hp P0.le, mul_nonneg hp (mul_nonneg P0.le P0.le)]
  · rw [h2 c]
    have c' : 0.108 ≤ P := by rw [le_div_iff₀ (by norm_num)] at c; linarith
    have hp := mul_nonneg (sub_nonneg.2 c') (sub_nonneg.2 P2)
    constructor
    · norm_num; nlinarith only [P2, c', hp]
    · norm_num; nlinarith only [P2, c', hp, mul_nonneg hp P0.le, mul_nonneg hp (mul_nonneg P0.le P0.le)]

set_option maxHeartbeats 400000 in
lemma s15_row3 (P : ℝ) (P0 : 0 < P) (P1 : 0.072 ≤ P) (P2 : P ≤ 0.15) :
    s15_test 0.40 0.986 0.845 0.60 0.422 0.260 0.13 P := by
  unfold s15_test
  intro A1 _ A10 A13 h1 h2
  rcases le_total (P / 0.72) 0.13 with c | c
  · rw [h1 c]
    have c' : P ≤ 0.0936 := by rw [div_le_iff₀ (by norm_num)] at c; linarith
    have hp := mul_nonneg (sub_nonneg.2 P1) (sub_nonneg.2 c')
    constructor
    · norm_num; nlinarith only [P1, c', hp]
    · norm_num; nlinarith only [P1, c', hp, mul_nonneg hp P0.le, mul_nonneg hp (mul_nonneg P0.le P0.le)]
  · rw [h2 c]
    have c' : 0.0936 ≤ P := by rw [le_div_iff₀ (by norm_num)] at c; linarith
    have hp := mul_nonneg (sub_nonneg.2 c') (sub_nonneg.2 P2)
    constructor
    · norm_num; nlinarith only [P2, c', hp]
    · norm_num; nlinarith only [P2, c', hp, mul_nonneg hp P0.le, mul_nonneg hp (mul_nonneg P0.le P0.le)]

set_option maxHeartbeats 400000 in
lemma s15_row4 (P : ℝ) (P0 : 0 < P) (P1 : 0.072 ≤ P) (P2 : P ≤ 0.15) (P93 : 0.0936 ≤ P) :
    s15_test 0.40 0.982 0.799 0.63 0.385 0.268 0.15 P := by
  unfold s15_test
  intro A1 _ A10 A13 h1 h2
  have P93 : 0.0936 ≤ P := by linarith
  rcases le_total (P / 0.72) 0.15 with c | c
  · rw [h1 c]
    have c' : P ≤ 0.108 := by rw [div_le_iff₀ (by norm_num)] at c; linarith
    have hp := mul_nonneg (sub_nonneg.2 P93) (sub_nonneg.2 c')
    constructor
    · norm_num; nlinarith only [P93, c', hp]
    · norm_num; nlinarith only [P93, c', hp, mul_nonneg hp P0.le, mul_nonneg hp (mul_nonneg P0.le P0.le)]
  · rw [h2 c]
    have c' : 0.108 ≤ P := by rw [le_div_iff₀ (by norm_num)] at c; linarith
    have hp := mul_nonneg (sub_nonneg.2 c') (sub_nonneg.2 P2)
    constructor
    · norm_num; nlinarith only [P2, c', hp]
    · norm_num; nlinarith only [P2, c', hp, mul_nonneg hp P0.le, mul_nonneg hp (mul_nonneg P0.le P0.le)]

set_option maxHeartbeats 400000 in
lemma s15_row5 (P : ℝ) (P0 : 0 < P) (P1 : 0.072 ≤ P) (P2 : P ≤ 0.15) :
    s15_test 0.408 0.978 0.845 0.66 0.422 0.260 0.13 P := by
  unfold s15_test
  intro A1 _ A10 A13 h1 h2
  rcases le_total (P / 0.72) 0.13 with c | c
  · rw [h1 c]
    have c' : P ≤ 0.0936 := by rw [div_le_iff₀ (by norm_num)] at c; linarith
    have hp := mul_nonneg (sub_nonneg.2 P1) (sub_nonneg.2 c')
    constructor
    · norm_num; nlinarith only [P1, c', hp]
    · norm_num; nlinarith only [P1, c', hp, mul_nonneg hp P0.le, mul_nonneg hp (mul_nonneg P0.le P0.le)]
  · rw [h2 c]
    have c' : 0.0936 ≤ P := by rw [le_div_iff₀ (by norm_num)] at c; linarith
    have hp := mul_nonneg (sub_nonneg.2 c') (sub_nonneg.2 P2)
    constructor
    · norm_num; nlinarith only [P2, c', hp]
    · norm_num; nlinarith only [P2, c', hp, mul_nonneg hp P0.le, mul_nonneg hp (mul_nonneg P0.le P0.le)]

set_option maxHeartbeats 400000 in
lemma s15_row6 (P : ℝ) (P0 : 0 < P) (P1 : 0.072 ≤ P) (P2 : P ≤ 0.15) (P93 : 0.0936 ≤ P) :
    s15_test 0.408 0.971 0.799 0.69 0.385 0.268 0.15 P := by
  unfold s15_test
  intro A1 _ A10 A13 h1 h2
  have P93 : 0.0936 ≤ P := by linarith
  rcases le_total (P / 0.72) 0.15 with c | c
  · rw [h1 c]
    have c' : P ≤ 0.108 := by rw [div_le_iff₀ (by norm_num)] at c; linarith
    have hp := mul_nonneg (sub_nonneg.2 P93) (sub_nonneg.2 c')
    constructor
    · norm_num; nlinarith only [P93, c', hp]
    · norm_num; nlinarith only [P93, c', hp, mul_nonneg hp P0.le, mul_nonneg hp (mul_nonneg P0.le P0.le)]
  · rw [h2 c]
    have c' : 0.108 ≤ P := by rw [le_div_iff₀ (by norm_num)] at c; linarith
    have hp := mul_nonneg (sub_nonneg.2 c') (sub_nonneg.2 P2)
    constructor
    · norm_num; nlinarith only [P2, c', hp]
    · norm_num; nlinarith only [P2, c', hp, mul_nonneg hp P0.le, mul_nonneg hp (mul_nonneg P0.le P0.le)]

set_option maxHeartbeats 400000 in
lemma s15_row7 (P : ℝ) (P0 : 0 < P) (P1 : 0.072 ≤ P) (P2 : P ≤ 0.15) :
    s15_test 0.414 (0.960 + 0.46 * (P - 0.12)) 0.845 0.71 0.422 0.260 0.13 P := by
  unfold s15_test
  intro A1 _ A10 A13 h1 h2
  rcases le_total (P / 0.72) 0.13 with c | c
  · rw [h1 c]
    have c' : P ≤ 0.0936 := by rw [div_le_iff₀ (by norm_num)] at c; linarith
    have hp := mul_nonneg (sub_nonneg.2 P1) (sub_nonneg.2 c')
    constructor
    · norm_num; nlinarith only [P1, c', hp]
    · norm_num; nlinarith only [P1, c', hp, mul_nonneg hp P0.le, mul_nonneg hp (mul_nonneg P0.le P0.le),
        mul_nonneg hp (pow_nonneg P0.le 3)]
  · rw [h2 c]
    have c' : 0.0936 ≤ P := by rw [le_div_iff₀ (by norm_num)] at c; linarith
    have hp := mul_nonneg (sub_nonneg.2 c') (sub_nonneg.2 P2)
    constructor
    · norm_num; nlinarith only [P2, c', hp]
    · norm_num; nlinarith only [P2, c', hp, mul_nonneg hp P0.le, mul_nonneg hp (mul_nonneg P0.le P0.le),
        mul_nonneg hp (pow_nonneg P0.le 3)]

set_option maxHeartbeats 400000 in
lemma s15_row8 (P : ℝ) (P0 : 0 < P) (P1 : 0.072 ≤ P) (P2 : P ≤ 0.15) (P93 : 0.0936 ≤ P) :
    s15_test 0.413 (0.948 + 0.591 * (P - 0.12)) 0.799 0.74 0.385 0.268 0.15 P := by
  unfold s15_test
  intro A1 _ A10 A13 h1 h2
  rcases le_total (P / 0.72) 0.15 with c | c
  · rw [h1 c]
    have c' : P ≤ 0.108 := by rw [div_le_iff₀ (by norm_num)] at c; linarith
    have hp := mul_nonneg (sub_nonneg.2 P93) (sub_nonneg.2 c')
    constructor
    · norm_num; nlinarith only [P93, c', hp]
    · norm_num; nlinarith only [P93, c', hp, mul_nonneg hp P0.le, mul_nonneg hp (mul_nonneg P0.le P0.le),
        mul_nonneg hp (pow_nonneg P0.le 3)]
  · rw [h2 c]
    have c' : 0.108 ≤ P := by rw [le_div_iff₀ (by norm_num)] at c; linarith
    have hp := mul_nonneg (sub_nonneg.2 c') (sub_nonneg.2 P2)
    constructor
    · norm_num; nlinarith only [P2, c', hp]
    · norm_num; nlinarith only [P2, c', hp, mul_nonneg hp P0.le, mul_nonneg hp (mul_nonneg P0.le P0.le),
        mul_nonneg hp (pow_nonneg P0.le 3)]

/-- the row test of NEXT-CONTACT gives the sign -/
lemma s15_use {n b P q u w M K ε r : ℝ} (n0 : 0.10 ≤ n) (n1 : n ≤ 0.15) (b0 : 0 < b) (bn : b < n) (b1 : b ≤ 0.13)
    (b2 : 0.13 < n → b ≤ 0.118) (H : Adm (1 - n) b P q u w M) (P72 : 0.72 * n ≤ P) (P2 : P ≤ 0.15)
    (w28 : P - 0.028 ≤ w) (q30 : 0.30 < q)
    (hband : (n ≤ 0.13 ∧ K = 0.422 ∧ ε = 0.260 ∧ r = 0.13) ∨ (0.13 ≤ n ∧ K = 0.385 ∧ ε = 0.268 ∧ r = 0.15))
    (Kb : Kj b (-(1 - n - b)) ≤ K) (ne : n + b ≤ ε) (nr : n ≤ r) (K0 : 0 ≤ K) :
    ∀ q1 N E G : ℝ, q ≤ q1 → q1 ≤ 0.415 → 0.30 ≤ q1 → 0.9 ≤ N → N ≤ 1 → M ^ n ≤ N → 0 ≤ E → E ≤ 0.92 →
      Kj (1 - n) (u - w) ≤ 2.066 + E * ((u - w) / (2 - (u - w))) → 0.45 ≤ G → G ≤ 0.74 → G ≤ n + (1 - u) →
      (∀ A1 : ℝ, A1 = 2.01 * q1 * (P / 0.72) ∨ A1 = 2.01 * q1 * r → 0 < A1 → A1 ≤ 0.13 →
        (P / 0.72 ≤ r → A1 = 2.01 * q1 * (P / 0.72)) → (r ≤ P / 0.72 → A1 = 2.01 * q1 * r) →
        0 < 1.5 * P + (A1 + 2.03 * P) ^ 2 - (A1 + ε * (2.03 * P)) ^ 2 / G ∧
        A1 ^ 2 * ((N + (P - 0.028) * (N - 2 * q1)) * G)
          < ((1 - 2.066 * q1 - K * P) * (N + (P - 0.028) * (N - 2 * q1)) - q1 * E * ((1 - (P - 0.028)) * (N - 2 * q1)))
            * (G * (1.5 * P + (A1 + 2.03 * P) ^ 2) - (A1 + ε * (2.03 * P)) ^ 2)) →
      s15_R n b P q u w 0 := by
  have P0 := H.P0
  have q0 := H.Q0
  have P1 : 0.072 ≤ P := by linarith
  intro q1 N E G qq q415 q13 N96 N1 MN E0 E1 Ka G45 G74 Gg test
  have r0 : 0 < r ∧ r ≤ 0.15 := by
    rcases hband with ⟨_, _, _, rfl⟩ | ⟨_, _, _, rfl⟩ <;> norm_num
  have ε0 : ε ≤ G ∧ ε ≤ 1 / 2 := by
    rcases hband with ⟨_, _, rfl, _⟩ | ⟨_, _, rfl, _⟩ <;> constructor <;> linarith
  have P720 : 0 < P / 0.72 := div_pos P0 (by norm_num)
  have nP : n ≤ P / 0.72 := by rw [le_div_iff₀ (by norm_num)]; linarith
  set m := min (P / 0.72) r with hm
  have m0 : 0 < m := lt_min P720 r0.1
  have q10 : 0 < q1 := by linarith
  have A10 : 0 < 2.01 * q1 * m := mul_pos (mul_pos (by norm_num) q10) m0
  have A13 : 2.01 * q1 * m ≤ 0.13 := by
    have := mul_le_mul q415 (show m ≤ 0.15 from le_trans (min_le_right _ _) r0.2) m0.le (by norm_num)
    linarith
  have AA : 2.01 * n * q ≤ 2.01 * q1 * m := by
    have := mul_le_mul (show n ≤ m from le_min nP nr) qq q0.le m0.le
    linarith
  have t := test (2.01 * q1 * m) (by
      rcases min_choice (P / 0.72) r with h | h
      · exact Or.inl (by rw [hm, h])
      · exact Or.inr (by rw [hm, h]))
    A10 A13 (fun h => by rw [hm, min_eq_left h]) (fun h => by rw [hm, min_eq_right h])
  have D0 : 0 < N + (P - 0.028) * (N - 2 * q1) := by
    have := mul_nonneg (show 0 ≤ P - 0.028 by linarith) (show 0 ≤ N - 2 * q1 by linarith)
    linarith
  exact s15_row n0 n1 b0 bn b1 b2 H P1 P2 w28 q30.le qq q415 N96 MN E0 E1 Ka (by linarith) (by linarith) Gg
    ε0.1 ε0.2 ne Kb K0 AA A10 A13 t.1 (s15_numP D0 (by linarith) (by linarith) t.2)

set_option maxHeartbeats 400000 in
/-- NEXT-CONTACT from `q = .408` on -/
lemma s15_contact_top {n b P q u w M K ε r : ℝ} (n0 : 0.10 ≤ n) (n1 : n ≤ 0.15) (b0 : 0 < b) (bn : b < n)
    (b1 : b ≤ 0.13) (H : Adm (1 - n) b P q u w M) (P72 : 0.72 * n ≤ P) (P2 : P ≤ 0.15)
    (c3 : 0.408 ≤ q) (q41 : q < 0.411) (M1 : M ≤ 1) (Mn975 : M ^ n ≤ 0.975) (w10 : w ≤ P * 1.012)
    (KaA : Kj (1 - n) (u - w) ≤ 2.066 + 0.845 * ((u - w) / (2 - (u - w))))
    (KaB : 0.13 ≤ n → Kj (1 - n) (u - w) ≤ 2.066 + 0.799 * ((u - w) / (2 - (u - w))))
    (hband : (n ≤ 0.13 ∧ K = 0.422 ∧ ε = 0.260 ∧ r = 0.13) ∨ (0.13 ≤ n ∧ K = 0.385 ∧ ε = 0.268 ∧ r = 0.15))
    (M3 : M ≤ 1 + P + (P + 2 * w - 1) * ((1 - u) / (1 - w)))
    (use : ∀ q1 N E G : ℝ, q ≤ q1 → q1 ≤ 0.415 → 0.30 ≤ q1 → 0.9 ≤ N → N ≤ 1 → M ^ n ≤ N → 0 ≤ E → E ≤ 0.92 →
      Kj (1 - n) (u - w) ≤ 2.066 + E * ((u - w) / (2 - (u - w))) → 0.45 ≤ G → G ≤ 0.74 → G ≤ n + (1 - u) →
      (∀ A1 : ℝ, A1 = 2.01 * q1 * (P / 0.72) ∨ A1 = 2.01 * q1 * r → 0 < A1 → A1 ≤ 0.13 →
        (P / 0.72 ≤ r → A1 = 2.01 * q1 * (P / 0.72)) → (r ≤ P / 0.72 → A1 = 2.01 * q1 * r) →
        0 < 1.5 * P + (A1 + 2.03 * P) ^ 2 - (A1 + ε * (2.03 * P)) ^ 2 / G ∧
        A1 ^ 2 * ((N + (P - 0.028) * (N - 2 * q1)) * G)
          < ((1 - 2.066 * q1 - K * P) * (N + (P - 0.028) * (N - 2 * q1)) - q1 * E * ((1 - (P - 0.028)) * (N - 2 * q1)))
            * (G * (1.5 * P + (A1 + 2.03 * P) ^ 2) - (A1 + ε * (2.03 * P)) ^ 2)) →
      s15_R n b P q u w 0) : s15_R n b P q u w 0 := by
  have P0 := H.P0
  have q0 := H.Q0
  have w0 := H.w0
  have wu := H.wu
  have u1 := H.u1
  have M0 := H.M0
  have g0 : 0 < 1 - u := by linarith
  have l0 : 0 < 1 - w := by linarith
  have h0 : 0 < 2 - u - w := by linarith
  have k0 : 0 ≤ u - w := by linarith
  have P1 : 0.072 ≤ P := by linarith
  have eR : (1 - u) / (1 - w) * (1 - w) = 1 - u := div_mul_cancel₀ _ l0.ne'
  have R0 : 0 ≤ (1 - u) / (1 - w) := div_nonneg g0.le l0.le
  have I1 : q * (2 - u - w) ≤ M ^ n * (1 - u) := by
    have := H.I1; rwa [show 1 - (1 - n) = n by ring] at this
  -- `R ≥ c/(N - c)` from `I ≥ q/M^n`
  have RR : ∀ c N : ℝ, c ≤ q → M ^ n ≤ N → 2 * c ≤ N → 0 < N - c → c / (N - c) ≤ (1 - u) / (1 - w) := by
    intro c N cq MN _ Nc
    rw [div_le_div_iff₀ Nc l0]
    have h1 := (mul_le_mul_of_nonneg_right cq h0.le).trans (I1.trans (mul_le_mul_of_nonneg_right MN g0.le))
    linarith
  -- `w ≤ P (u/q)^{b/a}`
  have wb : ∀ c e : ℝ, u / q ≤ c → 1 ≤ c → c ^ ((2:ℝ) / 13) ≤ e → w ≤ P * e := by
    intro c e hc c1 he
    have ba : b / (1 - n) ≤ (2:ℝ) / 13 := by
      rw [div_le_div_iff₀ (by linarith) (by norm_num)]; linarith
    have x0 : 0 ≤ u / q := div_nonneg (by linarith) q0.le
    have e1 : (u / q) ^ (b / (1 - n)) ≤ e :=
      ((rpow_le_rpow x0 hc (div_nonneg b0.le (by linarith))).trans (rpow_le_rpow_of_exponent_le c1 ba)).trans he
    exact H.wP.trans (mul_le_mul_of_nonneg_left e1 P0.le)
  have r13 : ∀ c e : ℝ, 0 ≤ c → 0 ≤ e → c ^ 2 ≤ e ^ 13 → c ^ ((2:ℝ) / 13) ≤ e := fun c e c0 e0 h => by
    have := s15_rp_le (p := 2) (q := 13) c0 e0 (by norm_num) h
    simpa using this
  -- from `.408`: `w ≤ P`, `M ≤ .281 + 3.157 P`
  have R71 : 0.7195 ≤ (1 - u) / (1 - w) :=
    le_trans (by norm_num) (RR 0.408 0.975 c3 Mn975 (by norm_num) (by norm_num))
  have g61 : 0.6102 ≤ 1 - u := by
    have := mul_le_mul R71 (show 0.8481 ≤ 1 - w by linarith) (by norm_num) R0
    linarith
  have wP : w ≤ P := by
    have h := wb 1 1 (by rw [div_le_iff₀ q0]; linarith) le_rfl (by rw [one_rpow])
    rwa [mul_one] at h
  have M31 : M ≤ 0.281 + 3.157 * P := by
    have m := mul_le_mul_of_nonpos_left R71 (show P + 2 * w - 1 ≤ 0 by linarith)
    have m2 := mul_le_mul_of_nonneg_right (show P + 2 * w - 1 ≤ 3 * P - 1 by linarith) R0
    have m3 := mul_le_mul_of_nonpos_left R71 (show 3 * P - 1 ≤ 0 by linarith)
    linarith
  -- tangent of `M^l` at `P = .12`
  have Mt : ∀ (k m : ℕ) (c0 N0' s : ℝ), m ≠ 0 → (k:ℝ) / m ≤ n → (k:ℝ) / m ≤ 1 → 0 ≤ c0 →
      (0.281 + 3.157 * 0.12 : ℝ) ^ k ≤ c0 ^ m → c0 * (1 + (k:ℝ) / m * (3.157 * (P - 0.12) / (0.281 + 3.157 * 0.12))) ≤ N0' →
      M ^ n ≤ N0' := by
    intro k m c0 N0' s m0 kn k1 c00 h1 h2
    have l0' : (0:ℝ) ≤ (k:ℝ) / m := div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
    have M1' : M ^ n ≤ M ^ ((k:ℝ) / m) := rpow_le_rpow_of_exponent_ge M0 M1 kn
    have e : M = (0.281 + 3.157 * 0.12) * (1 + (M / (0.281 + 3.157 * 0.12) - 1)) := by field_simp; ring
    have x1 : (-1:ℝ) ≤ M / (0.281 + 3.157 * 0.12) - 1 := by
      have : 0 ≤ M / (0.281 + 3.157 * 0.12) := div_nonneg M0.le (by norm_num)
      linarith
    have bern := rpow_one_add_le_one_add_mul_self x1 l0' k1
    have base : (0.281 + 3.157 * 0.12 : ℝ) ^ ((k:ℝ) / m) ≤ c0 := s15_rp_le (by norm_num) c00 m0 h1
    have xm : M / (0.281 + 3.157 * 0.12) - 1 ≤ 3.157 * (P - 0.12) / (0.281 + 3.157 * 0.12) := by
      rw [div_sub_one (by norm_num)]
      exact div_le_div_of_nonneg_right (by linarith) (by norm_num)
    have M2 : M ^ ((k:ℝ) / m) ≤ c0 * (1 + (k:ℝ) / m * (3.157 * (P - 0.12) / (0.281 + 3.157 * 0.12))) := by
      conv_lhs => rw [e]
      rw [mul_rpow (by norm_num) (by linarith)]
      refine mul_le_mul base (bern.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left xm l0')))
        (rpow_nonneg (by linarith) _) c00
    exact M1'.trans (M2.trans h2)
  rcases hband with ⟨nb, rfl, rfl, rfl⟩ | ⟨nb, rfl, rfl, rfl⟩
  · have MN : M ^ n ≤ 0.960 + 0.46 * (P - 0.12) := by
      refine Mt 1 10 0.9593 _ 0 (by norm_num) (by push_cast; linarith) (by norm_num) (by norm_num) (by norm_num) ?_
      push_cast; norm_num; linarith only [P1, P2]
    refine use 0.414 (0.960 + 0.46 * (P - 0.12)) 0.845 0.71 (by linarith) (by norm_num) (by norm_num) (by linarith)
      (by linarith) MN (by norm_num) (by norm_num) KaA (by norm_num) (by norm_num) (by linarith) ?_
    exact s15_row7 P P0 P1 P2
  · have P93 : 0.0936 ≤ P := by linarith
    have MN : M ^ n ≤ 0.948 + 0.591 * (P - 0.12) := by
      refine Mt 13 100 0.9474 _ 0 (by norm_num) (by push_cast; linarith) (by norm_num) (by norm_num) (by norm_num) ?_
      push_cast; norm_num; linarith only [P93, P2]
    refine use 0.413 (0.948 + 0.591 * (P - 0.12)) 0.799 0.74 (by linarith) (by norm_num) (by norm_num)
      (by linarith) (by linarith) MN (by norm_num) (by norm_num) (KaB nb) (by norm_num) le_rfl (by linarith) ?_
    exact s15_row8 P P0 P1 P2 (by linarith)

set_option maxHeartbeats 400000 in
theorem s15_contact {n b P q u w M : ℝ} (n0 : 0.10 ≤ n) (n1 : n ≤ 0.15) (b0 : 0 < b) (bn : b < n) (b1 : b ≤ 0.13)
    (b2 : 0.13 < n → b ≤ 0.118) (H : Adm (1 - n) b P q u w M) (P72 : 0.72 * n ≤ P) (P2 : P ≤ 0.15)
    (w28 : P - 0.028 ≤ w) (q30 : 0.30 < q) (q41 : q < 0.411)
    (hM : M ≤ 1 + w + (3 * w - 1) * ((1 - u) / (1 - w))) : s15_R n b P q u w 0 := by
  have P0 := H.P0
  have q0 := H.Q0
  have w0 := H.w0
  have wu := H.wu
  have u1 := H.u1
  have M0 := H.M0
  have g0 : 0 < 1 - u := by linarith
  have l0 : 0 < 1 - w := by linarith
  have h0 : 0 < 2 - u - w := by linarith
  have k0 : 0 ≤ u - w := by linarith
  have P1 : 0.072 ≤ P := by linarith
  have eR : (1 - u) / (1 - w) * (1 - w) = 1 - u := div_mul_cancel₀ _ l0.ne'
  have R0 : 0 ≤ (1 - u) / (1 - w) := div_nonneg g0.le l0.le
  have I1 : q * (2 - u - w) ≤ M ^ n * (1 - u) := by
    have := H.I1; rwa [show 1 - (1 - n) = n by ring] at this
  -- `R ≥ c/(N - c)` from `I ≥ q/M^n`
  have RR : ∀ c N : ℝ, c ≤ q → M ^ n ≤ N → 2 * c ≤ N → 0 < N - c → c / (N - c) ≤ (1 - u) / (1 - w) := by
    intro c N cq MN _ Nc
    rw [div_le_div_iff₀ Nc l0]
    have h1 := (mul_le_mul_of_nonneg_right cq h0.le).trans (I1.trans (mul_le_mul_of_nonneg_right MN g0.le))
    linarith
  -- `w ≤ P (u/q)^{b/a}`
  have wb : ∀ c e : ℝ, u / q ≤ c → 1 ≤ c → c ^ ((2:ℝ) / 13) ≤ e → w ≤ P * e := by
    intro c e hc c1 he
    have ba : b / (1 - n) ≤ (2:ℝ) / 13 := by
      rw [div_le_div_iff₀ (by linarith) (by norm_num)]; linarith
    have x0 : 0 ≤ u / q := div_nonneg (by linarith) q0.le
    have e1 : (u / q) ^ (b / (1 - n)) ≤ e :=
      ((rpow_le_rpow x0 hc (div_nonneg b0.le (by linarith))).trans (rpow_le_rpow_of_exponent_le c1 ba)).trans he
    exact H.wP.trans (mul_le_mul_of_nonneg_left e1 P0.le)
  have r13 : ∀ c e : ℝ, 0 ≤ c → 0 ≤ e → c ^ 2 ≤ e ^ 13 → c ^ ((2:ℝ) / 13) ≤ e := fun c e c0 e0 h => by
    have := s15_rp_le (p := 2) (q := 13) c0 e0 (by norm_num) h
    simpa using this
  have w12 : w ≤ P * 1.204 := by
    refine wb 3.334 1.204 ?_ (by norm_num) (r13 _ _ (by norm_num) (by norm_num) (by norm_num))
    rw [div_le_iff₀ q0]; linarith
  have w18 : w ≤ 0.1806 := by linarith
  -- `M ≤ 1`
  have M1 : M ≤ 1 := by
    have R32 : 0.321 ≤ (1 - u) / (1 - w) := by
      have Mb : M ^ n ≤ 1.232 := by
        refine (rpow_le_rpow M0.le H.M4 (by linarith)).trans ?_
        refine (rpow_le_rpow_of_exponent_le (by norm_num) (show n ≤ (3:ℕ) / (20:ℕ) by push_cast; linarith)).trans ?_
        exact s15_rp_le (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      exact le_trans (by norm_num) (RR 0.30 1.232 q30.le Mb (by norm_num) (by norm_num))
    have M33 : M ≤ 1.034 := by
      nlinarith only [hM, mul_le_mul_of_nonneg_left R32 (show 0 ≤ 1 - 3 * w by linarith), w18]
    have Mb : M ^ n ≤ 1.006 := by
      refine (rpow_le_rpow M0.le M33 (by linarith)).trans ?_
      refine (rpow_le_rpow_of_exponent_le (by norm_num) (show n ≤ (3:ℕ) / (20:ℕ) by push_cast; linarith)).trans ?_
      exact s15_rp_le (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have R42 : 0.4249 ≤ (1 - u) / (1 - w) :=
      le_trans (by norm_num) (RR 0.30 1.006 q30.le Mb (by norm_num) (by norm_num))
    nlinarith only [hM, mul_le_mul_of_nonneg_left R42 (show 0 ≤ 1 - 3 * w by linarith), w18]
  have Mn1 : M ^ n ≤ 1 := rpow_le_one M0.le M1 (by linarith)
  have M3 : M ≤ 1 + P + (P + 2 * w - 1) * ((1 - u) / (1 - w)) := by
    have h := H.M3
    rw [max_eq_left M1, one_rpow, mul_one] at h
    have e : 1 + P - 2 * (1 - w) = P + 2 * w - 1 := by ring
    rwa [e] at h
  -- band constants
  obtain ⟨K, ε, r, hband, Kb, ne, nr⟩ : ∃ K ε r : ℝ,
      ((n ≤ 0.13 ∧ K = 0.422 ∧ ε = 0.260 ∧ r = 0.13) ∨ (0.13 ≤ n ∧ K = 0.385 ∧ ε = 0.268 ∧ r = 0.15)) ∧
        Kj b (-(1 - n - b)) ≤ K ∧ n + b ≤ ε ∧ n ≤ r := by
    have Kz : ∀ B r0 r1 : ℝ, ((B = 0.118 ∧ r0 = 0.385 ∧ r1 = 0.405) ∨ (B = 0.13 ∧ r0 = 0.422 ∧ r1 = 0.442)) →
        b ≤ B → Kj b (-(1 - n - b)) ≤ r0 := by
      intro B r0 r1 hr bB
      have h := (ps_Kb_next (v := 0) (B := B) (r0 := r0) (r1 := r1) b0 bn (by linarith) n1
        (hr.elim Or.inl fun h => Or.inr (Or.inr h)) bB (by norm_num)).1 le_rfl
      rwa [zero_sub] at h
    rcases le_or_gt n 0.13 with h | h
    · exact ⟨0.422, 0.260, 0.13, Or.inl ⟨h, rfl, rfl, rfl⟩,
        Kz 0.13 0.422 0.442 (Or.inr ⟨rfl, rfl, rfl⟩) b1, by linarith, h⟩
    · exact ⟨0.385, 0.268, 0.15, Or.inr ⟨h.le, rfl, rfl, rfl⟩,
        Kz 0.118 0.385 0.405 (Or.inl ⟨rfl, rfl, rfl⟩) (b2 h), by linarith [b2 h], n1⟩
  have K0 : 0 ≤ K := by
    rcases hband with ⟨_, rfl, _⟩ | ⟨_, rfl, _⟩ <;> norm_num
  -- the row test at `q₁`, with `A₁ = 2.01 q₁ min(P/.72, r)`
  have use := s15_use n0 n1 b0 bn b1 b2 H P72 P2 w28 q30 hband Kb ne nr K0
  -- the coefficient `E`
  have Ka92 : Kj (1 - n) (u - w) ≤ 2.066 + 0.92 * ((u - w) / (2 - (u - w))) :=
    (s15_Ka (by linarith) n1 (x := u - w) (by linarith) (div_nonneg k0 (by linarith)) le_rfl).1 (by linarith)
  rcases le_total q 0.38 with c1 | c1
  · have R42 : 0.4285 ≤ (1 - u) / (1 - w) :=
      le_trans (by norm_num) (RR 0.30 1 q30.le Mn1 (by norm_num) (by norm_num))
    have g35 : 0.35 ≤ 1 - u := by
      have := mul_le_mul R42 (show 0.819 ≤ 1 - w by linarith) (by norm_num) R0
      linarith
    rcases hband with ⟨nb, rfl, rfl, rfl⟩ | ⟨nb, rfl, rfl, rfl⟩
    · refine use 0.38 1 0.92 0.45 c1 (by norm_num) (by norm_num) (by norm_num) le_rfl Mn1 (by norm_num) le_rfl Ka92
        le_rfl (by norm_num) (by linarith) ?_
      exact s15_row1 P P0 P1 P2
    · refine use 0.38 1 0.92 0.48 c1 (by norm_num) (by norm_num) (by norm_num) le_rfl Mn1 (by norm_num) le_rfl Ka92
        (by norm_num) (by norm_num) (by linarith) ?_
      exact s15_row2 P P0 P1 P2 (by linarith)
  -- from `.38`: `w ≤ 1.16 P`, `k < .40`
  have w16 : w ≤ P * 1.161 := by
    refine wb 2.632 1.161 ?_ (by norm_num) (r13 _ _ (by norm_num) (by norm_num) (by norm_num))
    rw [div_le_iff₀ q0]; linarith
  have R61 : 0.6129 ≤ (1 - u) / (1 - w) :=
    le_trans (by norm_num) (RR 0.38 1 c1 Mn1 (by norm_num) (by norm_num))
  have k40 : u - w ≤ 0.4 := by
    have := mul_le_mul_of_nonneg_right R61 l0.le
    rw [eR] at this
    linarith
  have k40' : u - w ≤ 0.40 := by linarith
  have zz0 : 0 ≤ (u - w) / (2 - (u - w)) := div_nonneg k0 (by linarith)
  have M84 : M ≤ 0.8426 := by
    have m := mul_le_mul_of_nonpos_left R61 (show P + 2 * w - 1 ≤ 0 by linarith)
    linarith
  obtain ⟨E, hE, KaE⟩ : ∃ E : ℝ, ((n ≤ 0.13 ∧ E = 0.845) ∨ (0.13 ≤ n ∧ E = 0.799)) ∧
      Kj (1 - n) (u - w) ≤ 2.066 + E * ((u - w) / (2 - (u - w))) := by
    have h := (ps_Ka_next (n := n) (k := u - w) (by linarith) n1 k0).1 k40'
    rcases le_or_gt n 0.13 with c | c
    · exact ⟨0.845, Or.inl ⟨c, rfl⟩, h.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_right (by linarith) zz0))⟩
    · exact ⟨0.799, Or.inr ⟨c.le, rfl⟩, h.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_right (by linarith) zz0))⟩
  rcases le_total q 0.40 with c2 | c2
  · have g50 : 0.506 ≤ 1 - u := by
      have := mul_le_mul R61 (show 0.8258 ≤ 1 - w by linarith) (by norm_num) R0
      linarith
    rcases hband with ⟨nb, rfl, rfl, rfl⟩ | ⟨nb, rfl, rfl, rfl⟩
    · have MN : M ^ n ≤ 0.986 := s15_Mn (k := 1) (m := 10) M0.le M84 (by norm_num) (by norm_num)
        (by push_cast; linarith) (by linarith) (by norm_num) (by norm_num) (by norm_num)
      have K845 : Kj (1 - n) (u - w) ≤ 2.066 + 0.845 * ((u - w) / (2 - (u - w))) := by
        have h := (ps_Ka_next (n := n) (k := u - w) (by linarith) n1 k0).1 k40'
        exact h.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_right (by linarith) zz0))
      refine use 0.40 0.986 0.845 0.60 c2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) MN (by norm_num)
        (by norm_num) K845 (by norm_num) (by norm_num) (by linarith) ?_
      exact s15_row3 P P0 P1 P2
    · have MN : M ^ n ≤ 0.982 := s15_Mn (k := 13) (m := 100) M0.le M84 (by norm_num) (by norm_num)
        (by push_cast; linarith) (by linarith) (by norm_num) (by norm_num) (by norm_num)
      have eE : E ≤ 0.845 ∧ 0 ≤ E := by
        rcases hE with ⟨_, h⟩ | ⟨_, h⟩ <;> rw [h] <;> norm_num
      have KaB : Kj (1 - n) (u - w) ≤ 2.066 + 0.799 * ((u - w) / (2 - (u - w))) := by
        have h := (ps_Ka_next (n := n) (k := u - w) (by linarith) n1 k0).1 k40'
        exact h.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_right (by linarith) zz0))
      refine use 0.40 0.982 0.799 0.63 c2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) MN (by norm_num)
        (by norm_num) KaB (by norm_num) (by norm_num) (by linarith) ?_
      exact s15_row4 P P0 P1 P2 (by linarith)
  -- from `.40`
  have w15 : w ≤ P * 1.152 := by
    refine wb 2.5 1.152 ?_ (by norm_num) (r13 _ _ (by norm_num) (by norm_num) (by norm_num))
    rw [div_le_iff₀ q0]; linarith
  have R66 : 0.6666 ≤ (1 - u) / (1 - w) :=
    le_trans (by norm_num) (RR 0.40 1 c2 Mn1 (by norm_num) (by norm_num))
  have M815 : M ≤ 0.815 := by
    have m := mul_le_mul_of_nonpos_left R66 (show P + 2 * w - 1 ≤ 0 by linarith)
    linarith
  have Mn98 : M ^ n ≤ 0.98 := s15_Mn (k := 1) (m := 10) M0.le M815 (by norm_num) (by norm_num)
    (by push_cast; linarith) (by linarith) (by norm_num) (by norm_num) (by norm_num)
  have R69 : 0.6896 ≤ (1 - u) / (1 - w) :=
    le_trans (by norm_num) (RR 0.40 0.98 c2 Mn98 (by norm_num) (by norm_num))
  have u431 : u ≤ 0.431 := by
    have := mul_le_mul R69 (show 0.827 ≤ 1 - w by linarith) (by norm_num) R0
    linarith
  have w10 : w ≤ P * 1.012 := by
    refine wb 1.0775 1.012 ?_ (by norm_num) (r13 _ _ (by norm_num) (by norm_num) (by norm_num))
    rw [div_le_iff₀ q0]; linarith
  have M775 : M ≤ 0.775 := by
    have m := mul_le_mul_of_nonpos_left R69 (show P + 2 * w - 1 ≤ 0 by linarith)
    linarith
  have Mn975 : M ^ n ≤ 0.975 := s15_Mn (k := 1) (m := 10) M0.le M775 (by norm_num) (by norm_num)
    (by push_cast; linarith) (by linarith) (by norm_num) (by norm_num) (by norm_num)
  have KaB : 0.13 ≤ n → Kj (1 - n) (u - w) ≤ 2.066 + 0.799 * ((u - w) / (2 - (u - w))) := fun nb => by
    have h := (ps_Ka_next (n := n) (k := u - w) (by linarith) n1 k0).1 k40'
    exact h.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_right (by linarith) zz0))
  have KaA : Kj (1 - n) (u - w) ≤ 2.066 + 0.845 * ((u - w) / (2 - (u - w))) := by
    have h := (ps_Ka_next (n := n) (k := u - w) (by linarith) n1 k0).1 k40'
    exact h.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_right (by linarith) zz0))
  rcases le_total q 0.408 with c3 | c3
  · have g58 : 0.5849 ≤ 1 - u := by
      have := mul_le_mul R69 (show 0.8482 ≤ 1 - w by linarith) (by norm_num) R0
      linarith
    rcases hband with ⟨nb, rfl, rfl, rfl⟩ | ⟨nb, rfl, rfl, rfl⟩
    · have MN : M ^ n ≤ 0.978 := s15_Mn (k := 1) (m := 10) M0.le M775 (by norm_num) (by norm_num)
        (by push_cast; linarith) (by linarith) (by norm_num) (by norm_num) (by norm_num)
      refine use 0.408 0.978 0.845 0.66 c3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) MN (by norm_num)
        (by norm_num) KaA (by norm_num) (by norm_num) (by linarith) ?_
      exact s15_row5 P P0 P1 P2
    · have MN : M ^ n ≤ 0.971 := s15_Mn (k := 13) (m := 100) M0.le M775 (by norm_num) (by norm_num)
        (by push_cast; linarith) (by linarith) (by norm_num) (by norm_num) (by norm_num)
      refine use 0.408 0.971 0.799 0.69 c3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) MN (by norm_num)
        (by norm_num) (KaB nb) (by norm_num) (by norm_num) (by linarith) ?_
      exact s15_row6 P P0 P1 P2 (by linarith)
  exact s15_contact_top n0 n1 b0 bn b1 H P72 P2 c3 q41 M1 Mn975 w10 KaA KaB hband M3 use

end Smol1
