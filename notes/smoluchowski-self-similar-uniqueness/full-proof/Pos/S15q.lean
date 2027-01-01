import Pos.S15o
import Pos.S15p
import Pos.S15a
import Pos.S15f
import Pos.S15g

namespace Smol1
open Real MeasureTheory Set

/-! NEXT-TURN: `.15 ≤ P ≤ .34`, `q ≥ .37`, shift `-.12`. -/

/-- `w ≤ 1.11 P` and the table of `N` -/
lemma s15_turnN {n b P q u w M : ℝ} (n0 : 0.1 ≤ n) (n1 : n ≤ 0.15) (b0 : 0 < b) (b1 : b ≤ 0.13)
    (H : Adm (1 - n) b P q u w M) (P15 : 0.15 ≤ P) (P34 : P ≤ 0.34) (q37 : 0.37 ≤ q)
    (hM : M ≤ 1 + w + (3 * w - 1) * ((1 - u) / (1 - w))) :
    w ≤ 1.11 * P ∧ (n ≤ 0.13 → (P ≤ 0.30 → M ^ n ≤ 0.945 + 0.32 * P) ∧ (0.30 ≤ P → M ^ n ≤ 0.891 + 0.50 * P)) ∧
      (P ≤ 0.30 → M ^ n ≤ 0.936 + 0.375 * P) ∧ (0.30 ≤ P → M ^ n ≤ 0.881 + 0.56 * P) := by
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
  have ba : b / (1 - n) ≤ (2:ℝ) / 13 := by
    rw [div_le_div_iff₀ (by linarith) (by norm_num)]; linarith
  have wb : ∀ c e : ℝ, u / q ≤ c → 1 ≤ c → c ^ 2 ≤ e ^ 13 → 0 ≤ e → w ≤ P * e := by
    intro c e hc c1 h e0
    have x0 : 0 ≤ u / q := div_nonneg (by linarith) q0.le
    have e1 : c ^ ((2:ℝ) / 13) ≤ e := by
      have := s15_rp_le (p := 2) (q := 13) (x := c) (c := e) (by linarith) e0 (by norm_num) h
      simpa using this
    exact H.wP.trans (mul_le_mul_of_nonneg_left
      (((rpow_le_rpow x0 hc (div_nonneg b0.le (by linarith))).trans (rpow_le_rpow_of_exponent_le c1 ba)).trans e1) P0.le)
  have w16 : w ≤ P * 1.1657 := by
    refine wb 2.7028 1.1657 ?_ (by norm_num) (by norm_num) (by norm_num)
    rw [div_le_iff₀ q0]; linarith
  have R0 : 0 ≤ (1 - u) / (1 - w) := div_nonneg g0.le l0.le
  have R1 : (1 - u) / (1 - w) ≤ 1 := by rw [div_le_one l0]; linarith
  have eR : (1 - u) / (1 - w) * (1 - w) = 1 - u := div_mul_cancel₀ _ l0.ne'
  have M16 : M ≤ 1.61 := by
    rcases le_total (3 * w - 1) 0 with c | c
    · have := mul_nonpos_of_nonpos_of_nonneg c R0
      linarith
    · have := mul_le_of_le_one_right c R1
      linarith
  have Mx : ∀ c e : ℝ, M ≤ c → 1 ≤ c → c ^ 3 ≤ e ^ 20 → 0 ≤ e → M ^ n ≤ e := by
    intro c e Mc c1 h e0
    refine (rpow_le_rpow M0.le Mc (by linarith)).trans ?_
    refine (rpow_le_rpow_of_exponent_le c1 (show n ≤ (3:ℕ) / (20:ℕ) by push_cast; linarith)).trans ?_
    exact s15_rp_le (by linarith) e0 (by norm_num) h
  have RR : ∀ N : ℝ, M ^ n ≤ N → 0.37 < N → 0.37 / (N - 0.37) ≤ (1 - u) / (1 - w) := by
    intro N MN N37
    rw [div_le_div_iff₀ (by linarith) l0]
    have h1 := (mul_le_mul_of_nonneg_right q37 (show 0 ≤ 2 - u - w by linarith)).trans
      (I1.trans (mul_le_mul_of_nonneg_right MN g0.le))
    linarith
  have R52 : 0.52 ≤ (1 - u) / (1 - w) :=
    le_trans (by norm_num) (RR 1.0741 (Mx 1.61 1.0741 M16 (by norm_num) (by norm_num) (by norm_num)) (by norm_num))
  have w11 : w ≤ 1.11 * P := by
    have g3 : 0.313 ≤ 1 - u := by
      have := mul_le_mul R52 (show 0.603 ≤ 1 - w by linarith) (by norm_num) R0
      linarith
    have := wb 1.857 1.1 (by rw [div_le_iff₀ q0]; linarith) (by norm_num) (by norm_num) (by norm_num)
    linarith
  refine ⟨w11, ?_⟩
  have M3 := H.M3
  have mb : ∀ c e : ℝ, M ≤ c → 1 ≤ c → c ^ 13 ≤ e ^ 100 → 0 ≤ e → max 1 M ^ b ≤ e := by
    intro c e Mc c1 h e0
    refine (rpow_le_rpow (le_trans zero_le_one (le_max_left _ _)) (max_le c1 Mc) b0.le).trans ?_
    refine (rpow_le_rpow_of_exponent_le c1 (show b ≤ (13:ℕ) / (100:ℕ) by push_cast; linarith)).trans ?_
    exact s15_rp_le (by linarith) e0 (by norm_num) h
  have m0 : 0 ≤ max 1 M ^ b := rpow_nonneg (le_trans zero_le_one (le_max_left _ _)) _
  have eb : 1 + P * max 1 M ^ b - 2 * (1 - w) = P * max 1 M ^ b + 2 * w - 1 := by ring
  rw [eb] at M3
  -- through `.30`
  have low : P ≤ 0.30 → M ≤ 0.46 + 2.801 * P := by
    intro c
    have M13 : M ≤ 1.333 := by
      have h3 : 3 * w - 1 ≤ 0 := by linarith
      have := mul_le_mul_of_nonpos_left R52 h3
      linarith
    have m4 := mb 1.333 1.04 M13 (by norm_num) (by norm_num) (by norm_num)
    have R54 : 0.54 ≤ (1 - u) / (1 - w) :=
      le_trans (by norm_num) (RR 1.0441 (Mx 1.333 1.0441 M13 (by norm_num) (by norm_num) (by norm_num)) (by norm_num))
    have Pm := mul_le_mul_of_nonneg_left m4 P0.le
    have beta : P * max 1 M ^ b + 2 * w - 1 ≤ 0 := by linarith
    have := mul_le_mul_of_nonpos_left R54 beta
    linarith
  have Bern : ∀ x r : ℝ, 0 ≤ x → 0 ≤ r → r ≤ 1 → x ^ r ≤ 1 + r * (x - 1) := by
    intro x r x0 r0 r1
    have := rpow_one_add_le_one_add_mul_self (s := x - 1) (by linarith) r0 r1
    rwa [add_sub_cancel] at this
  have Ml : ∀ l r : ℝ, 0 ≤ l → r ≤ 1 → l ≤ n → n ≤ r → ∀ y : ℝ, (M ≤ 1 → 1 + l * (M - 1) ≤ y) →
      (1 ≤ M → 1 + r * (M - 1) ≤ y) → M ^ n ≤ y := by
    intro l r l0' r1 ln nr y h1 h2
    rcases le_total M 1 with c | c
    · exact ((rpow_le_rpow_of_exponent_ge M0 c ln).trans (Bern M l M0.le l0' (by linarith))).trans (h1 c)
    · exact ((rpow_le_rpow_of_exponent_le c nr).trans (Bern M r M0.le (by linarith) r1)).trans (h2 c)
  -- from `.30`
  have high : 0.30 ≤ P → M ≤ 1 + 1.07 * P ∨ M ≤ 4.36 * P := by
    intro c
    have m7 := mb 1.61 1.07 M16 (by norm_num) (by norm_num) (by norm_num)
    have Pm := mul_le_mul_of_nonneg_left m7 P0.le
    rcases le_total (P * max 1 M ^ b + 2 * w - 1) 0 with d | d
    · have := mul_nonpos_of_nonpos_of_nonneg d R0
      exact Or.inl (by linarith)
    · have := mul_le_of_le_one_right d R1
      exact Or.inr (by linarith)
  have tang : 0.30 ≤ P → ∀ r e y : ℝ, n ≤ r → 0 ≤ r → r ≤ 1 → (1.31:ℝ) ^ r ≤ e → 1 ≤ y →
      (∀ M' : ℝ, (M' = 1 + 1.07 * P ∨ M' = 4.36 * P) → e * (1 + r * (M' / 1.31 - 1)) ≤ y) → M ^ n ≤ y := by
    intro c r e y nr r0 r1 he y1 h
    rcases le_total M 1 with d | d
    · exact (rpow_le_one M0.le d (by linarith)).trans y1
    have key : ∀ M' : ℝ, M ≤ M' → (M' = 1 + 1.07 * P ∨ M' = 4.36 * P) → M ^ n ≤ y := by
      intro M' MM hM'
      have M'0 : 0 ≤ M' := M0.le.trans MM
      have x0 : 0 ≤ M' / 1.31 := div_nonneg M'0 (by norm_num)
      have a1 : M ^ n ≤ M' ^ r :=
        (rpow_le_rpow_of_exponent_le d nr).trans (rpow_le_rpow M0.le MM r0)
      have a2 : M' ^ r = (1.31:ℝ) ^ r * (M' / 1.31) ^ r := by
        rw [← mul_rpow (by norm_num) x0, mul_div_cancel₀ _ (by norm_num : (1.31:ℝ) ≠ 0)]
      have a3 := mul_le_mul he (Bern _ r x0 r0 r1) (rpow_nonneg x0 _) (le_trans (rpow_nonneg (by norm_num) _) he)
      rw [a2] at a1
      exact a1.trans (a3.trans (h M' hM'))
    rcases high c with m | m
    · exact key _ m (Or.inl rfl)
    · exact key _ m (Or.inr rfl)
  refine ⟨fun nb => ⟨fun c => ?_, fun c => ?_⟩, fun c => ?_, fun c => ?_⟩
  · have m := low c
    exact Ml 0.10 0.13 (by norm_num) (by norm_num) (by linarith) nb _ (fun _ => by linarith) (fun _ => by linarith)
  · have e := s15_rp100 (c := 1.31) (d := 1.0358) (e := 0.13) 13 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    refine tang c 0.13 1.0358 _ nb (by norm_num) (by norm_num) e (by linarith) ?_
    rintro M' (rfl | rfl) <;> norm_num <;> linarith
  · have m := low c
    rcases le_total n 0.13 with d | d
    · exact Ml 0.10 0.13 (by norm_num) (by norm_num) (by linarith) d _ (fun _ => by linarith) (fun _ => by linarith)
    · exact Ml 0.13 0.15 (by norm_num) (by norm_num) d n1 _ (fun _ => by linarith) (fun _ => by linarith)
  · have e := s15_rp100 (c := 1.31) (d := 1.0414) (e := 0.15) 15 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    refine tang c 0.15 1.0414 _ n1 (by norm_num) (by norm_num) e (by linarith) ?_
    rintro M' (rfl | rfl) <;> norm_num <;> linarith

set_option maxHeartbeats 400000 in
lemma s15_turn_A1 {n b P q u w M : ℝ} (n0 : 0.1 ≤ n) (n1 : n ≤ 0.15) (b0 : 0 < b) (bn : b < n) (b1 : b ≤ 0.13)
    (b2 : 0.13 < n → b ≤ 0.118) (H : Adm (1 - n) b P q u w M) (P15 : 0.15 ≤ P) (P34 : P ≤ 0.34) (q37 : 0.37 ≤ q)
    (q41 : q ≤ 0.411) (w11 : w ≤ 1.11 * P)
    (NA : n ≤ 0.13 → (P ≤ 0.30 → M ^ n ≤ 0.945 + 0.32 * P) ∧ (0.30 ≤ P → M ^ n ≤ 0.891 + 0.50 * P))
    (NB1 : P ≤ 0.30 → M ^ n ≤ 0.936 + 0.375 * P) (NB2 : 0.30 ≤ P → M ^ n ≤ 0.881 + 0.56 * P)
    (wA : n ≤ 0.13 → P - 0.028 ≤ w) (wB : 0.13 < n → P - 0.025 ≤ w)
    (cA : n ≤ 0.13 → (0.18 ≤ P → P ≤ 0.23 → q ≤ 0.410 - 0.140 * (P - 0.21)) ∧
      (0.23 ≤ P → P ≤ 0.30 → q ≤ 0.400 - 0.246 * (P - 0.26)) ∧ (0.30 ≤ P → q ≤ 0.380 - 0.344 * (P - 0.33)))
    (cB : 0.13 < n → (137 / 700 ≤ P → P ≤ 0.23 → q ≤ 0.4115 - 0.105 * (P - 0.21)) ∧
      (0.23 ≤ P → P ≤ 0.30 → q ≤ 0.404 - 0.204 * (P - 0.26)) ∧ (0.30 ≤ P → q ≤ 0.387 - 0.312 * (P - 0.33)))
    (nb : n ≤ 0.13) (qc : q ≤ 0.39) :
    s15_R n b P q u w (-0.12) := by
  have wb := wA nb
  obtain ⟨c1, c2, c3⟩ := cA nb
  obtain ⟨N1, N2⟩ := NA nb
  rcases le_total P 0.18 with d1 | d1
  · exact s15_t1 n0 n1 b0 bn b1 b2 H (by linarith) (by linarith) (by linarith)
      (by
        linarith)
      (by linarith [N1 (by linarith)]) (by linarith) w11 (by linarith)
  rcases le_total P 0.21 with d2 | d2
  · exact s15_t2 n0 n1 b0 bn b1 b2 H (by linarith) (by linarith) (by linarith)
      (by
        linarith)
      (by linarith [N1 (by linarith)]) (by linarith) w11 (by linarith)
  rcases le_total P 0.23 with d3 | d3
  · exact s15_t3 n0 n1 b0 bn b1 b2 H (by linarith) (by linarith) (by linarith)
      (by
        linarith)
      (by linarith [N1 (by linarith)]) (by linarith) w11 (by linarith)
  rcases le_total P 0.26 with d4 | d4
  · exact s15_t4 n0 n1 b0 bn b1 b2 H (by linarith) (by linarith) (by linarith)
      (by
        linarith)
      (by linarith [N1 (by linarith)]) (by linarith) w11 (by linarith)
  rcases le_total P 0.28 with d5 | d5
  · exact s15_t5 n0 n1 b0 bn b1 b2 H (by linarith) (by linarith) (by linarith)
      (by
        linarith)
      (by linarith [N1 (by linarith)]) (by linarith) w11 (by linarith)
  rcases le_total P 0.30 with d6 | d6
  · exact s15_t6 n0 n1 b0 bn b1 b2 H (by linarith) (by linarith) (by linarith)
      (by
        linarith)
      (by linarith [N1 (by linarith)]) (by linarith) w11 (by linarith)
  rcases le_total P 0.32 with d7 | d7
  · exact s15_t7 n0 n1 b0 bn b1 b2 H (by linarith) (by linarith) (by linarith)
      (by
        have := c3 (by linarith)
        linarith)
      (by linarith [N2 (by linarith)]) (by linarith) w11 (by linarith)
  exact s15_t8 n0 n1 b0 bn b1 b2 H (by linarith) (by linarith) (by linarith)
      (by
        have := c3 (by linarith)
        linarith)
      (by linarith [N2 (by linarith)]) (by linarith) w11 (by linarith)

set_option maxHeartbeats 400000 in
lemma s15_turn_A2 {n b P q u w M : ℝ} (n0 : 0.1 ≤ n) (n1 : n ≤ 0.15) (b0 : 0 < b) (bn : b < n) (b1 : b ≤ 0.13)
    (b2 : 0.13 < n → b ≤ 0.118) (H : Adm (1 - n) b P q u w M) (P15 : 0.15 ≤ P) (P34 : P ≤ 0.34) (q37 : 0.37 ≤ q)
    (q41 : q ≤ 0.411) (w11 : w ≤ 1.11 * P)
    (NA : n ≤ 0.13 → (P ≤ 0.30 → M ^ n ≤ 0.945 + 0.32 * P) ∧ (0.30 ≤ P → M ^ n ≤ 0.891 + 0.50 * P))
    (NB1 : P ≤ 0.30 → M ^ n ≤ 0.936 + 0.375 * P) (NB2 : 0.30 ≤ P → M ^ n ≤ 0.881 + 0.56 * P)
    (wA : n ≤ 0.13 → P - 0.028 ≤ w) (wB : 0.13 < n → P - 0.025 ≤ w)
    (cA : n ≤ 0.13 → (0.18 ≤ P → P ≤ 0.23 → q ≤ 0.410 - 0.140 * (P - 0.21)) ∧
      (0.23 ≤ P → P ≤ 0.30 → q ≤ 0.400 - 0.246 * (P - 0.26)) ∧ (0.30 ≤ P → q ≤ 0.380 - 0.344 * (P - 0.33)))
    (cB : 0.13 < n → (137 / 700 ≤ P → P ≤ 0.23 → q ≤ 0.4115 - 0.105 * (P - 0.21)) ∧
      (0.23 ≤ P → P ≤ 0.30 → q ≤ 0.404 - 0.204 * (P - 0.26)) ∧ (0.30 ≤ P → q ≤ 0.387 - 0.312 * (P - 0.33)))
    (nb : n ≤ 0.13) (qc : 0.39 ≤ q) :
    s15_R n b P q u w (-0.12) := by
  have wb := wA nb
  obtain ⟨c1, c2, c3⟩ := cA nb
  obtain ⟨N1, N2⟩ := NA nb
  have Pm : P ≤ 0.301 := by
    by_contra h
    have := c3 (by linarith)
    linarith
  rcases le_total P 0.18 with d1 | d1
  · exact s15_t17 n0 n1 b0 bn b1 b2 H (by linarith) (by linarith) (by linarith)
      (by
        linarith)
      (by linarith [N1 (by linarith)]) (by linarith) w11 (by linarith)
  rcases le_total P 0.21 with d2 | d2
  · exact s15_t18 n0 n1 b0 bn b1 b2 H (by linarith) (by linarith) (by linarith)
      (by
        have := c1 (by linarith) (by linarith)
        linarith)
      (by linarith [N1 (by linarith)]) (by linarith) w11 (by linarith)
  rcases le_total P 0.23 with d3 | d3
  · exact s15_t19 n0 n1 b0 bn b1 b2 H (by linarith) (by linarith) (by linarith)
      (by
        have := c1 (by linarith) (by linarith)
        linarith)
      (by linarith [N1 (by linarith)]) (by linarith) w11 (by linarith)
  rcases le_total P 0.26 with d4 | d4
  · exact s15_t20 n0 n1 b0 bn b1 b2 H (by linarith) (by linarith) (by linarith)
      (by
        have := c2 (by linarith) (by linarith)
        linarith)
      (by linarith [N1 (by linarith)]) (by linarith) w11 (by linarith)
  rcases le_total P 0.28 with d5 | d5
  · exact s15_t21 n0 n1 b0 bn b1 b2 H (by linarith) (by linarith) (by linarith)
      (by
        have := c2 (by linarith) (by linarith)
        linarith)
      (by linarith [N1 (by linarith)]) (by linarith) w11 (by linarith)
  rcases le_total P 0.30 with d6 | d6
  · exact s15_t22 n0 n1 b0 bn b1 b2 H (by linarith) (by linarith) (by linarith)
      (by
        have := c2 (by linarith) (by linarith)
        linarith)
      (by linarith [N1 (by linarith)]) (by linarith) w11 (by linarith)
  exact s15_t23 n0 n1 b0 bn b1 b2 H (by linarith) (by linarith) (by linarith)
      (by
        have := c3 (by linarith)
        linarith)
      (by linarith [N2 (by linarith)]) (by linarith) w11 (by linarith)

set_option maxHeartbeats 400000 in
lemma s15_turn_B1 {n b P q u w M : ℝ} (n0 : 0.1 ≤ n) (n1 : n ≤ 0.15) (b0 : 0 < b) (bn : b < n) (b1 : b ≤ 0.13)
    (b2 : 0.13 < n → b ≤ 0.118) (H : Adm (1 - n) b P q u w M) (P15 : 0.15 ≤ P) (P34 : P ≤ 0.34) (q37 : 0.37 ≤ q)
    (q41 : q ≤ 0.411) (w11 : w ≤ 1.11 * P)
    (NA : n ≤ 0.13 → (P ≤ 0.30 → M ^ n ≤ 0.945 + 0.32 * P) ∧ (0.30 ≤ P → M ^ n ≤ 0.891 + 0.50 * P))
    (NB1 : P ≤ 0.30 → M ^ n ≤ 0.936 + 0.375 * P) (NB2 : 0.30 ≤ P → M ^ n ≤ 0.881 + 0.56 * P)
    (wA : n ≤ 0.13 → P - 0.028 ≤ w) (wB : 0.13 < n → P - 0.025 ≤ w)
    (cA : n ≤ 0.13 → (0.18 ≤ P → P ≤ 0.23 → q ≤ 0.410 - 0.140 * (P - 0.21)) ∧
      (0.23 ≤ P → P ≤ 0.30 → q ≤ 0.400 - 0.246 * (P - 0.26)) ∧ (0.30 ≤ P → q ≤ 0.380 - 0.344 * (P - 0.33)))
    (cB : 0.13 < n → (137 / 700 ≤ P → P ≤ 0.23 → q ≤ 0.4115 - 0.105 * (P - 0.21)) ∧
      (0.23 ≤ P → P ≤ 0.30 → q ≤ 0.404 - 0.204 * (P - 0.26)) ∧ (0.30 ≤ P → q ≤ 0.387 - 0.312 * (P - 0.33)))
    (nb : 0.13 < n) (qc : q ≤ 0.39) :
    s15_R n b P q u w (-0.12) := by
  have wb := wB nb
  obtain ⟨c1, c2, c3⟩ := cB nb
  have N1 := NB1
  have N2 := NB2
  rcases le_total P 0.18 with d1 | d1
  · exact s15_t9 n0 n1 b0 bn b1 b2 H (by linarith) (by linarith) (by linarith)
      (by
        linarith)
      (by linarith [N1 (by linarith)]) (by linarith) w11 (by linarith)
  rcases le_total P 0.21 with d2 | d2
  · exact s15_t10 n0 n1 b0 bn b1 b2 H (by linarith) (by linarith) (by linarith)
      (by
        linarith)
      (by linarith [N1 (by linarith)]) (by linarith) w11 (by linarith)
  rcases le_total P 0.23 with d3 | d3
  · exact s15_t11 n0 n1 b0 bn b1 b2 H (by linarith) (by linarith) (by linarith)
      (by
        linarith)
      (by linarith [N1 (by linarith)]) (by linarith) w11 (by linarith)
  rcases le_total P 0.26 with d4 | d4
  · exact s15_t12 n0 n1 b0 bn b1 b2 H (by linarith) (by linarith) (by linarith)
      (by
        linarith)
      (by linarith [N1 (by linarith)]) (by linarith) w11 (by linarith)
  rcases le_total P 0.28 with d5 | d5
  · exact s15_t13 n0 n1 b0 bn b1 b2 H (by linarith) (by linarith) (by linarith)
      (by
        linarith)
      (by linarith [N1 (by linarith)]) (by linarith) w11 (by linarith)
  rcases le_total P 0.30 with d6 | d6
  · exact s15_t14 n0 n1 b0 bn b1 b2 H (by linarith) (by linarith) (by linarith)
      (by
        linarith)
      (by linarith [N1 (by linarith)]) (by linarith) w11 (by linarith)
  rcases le_total P 0.32 with d7 | d7
  · exact s15_t15 n0 n1 b0 bn b1 b2 H (by linarith) (by linarith) (by linarith)
      (by
        linarith)
      (by linarith [N2 (by linarith)]) (by linarith) w11 (by linarith)
  exact s15_t16 n0 n1 b0 bn b1 b2 H (by linarith) (by linarith) (by linarith)
      (by
        have := c3 (by linarith)
        linarith)
      (by linarith [N2 (by linarith)]) (by linarith) w11 (by linarith)

set_option maxHeartbeats 400000 in
lemma s15_turn_B2 {n b P q u w M : ℝ} (n0 : 0.1 ≤ n) (n1 : n ≤ 0.15) (b0 : 0 < b) (bn : b < n) (b1 : b ≤ 0.13)
    (b2 : 0.13 < n → b ≤ 0.118) (H : Adm (1 - n) b P q u w M) (P15 : 0.15 ≤ P) (P34 : P ≤ 0.34) (q37 : 0.37 ≤ q)
    (q41 : q ≤ 0.411) (w11 : w ≤ 1.11 * P)
    (NA : n ≤ 0.13 → (P ≤ 0.30 → M ^ n ≤ 0.945 + 0.32 * P) ∧ (0.30 ≤ P → M ^ n ≤ 0.891 + 0.50 * P))
    (NB1 : P ≤ 0.30 → M ^ n ≤ 0.936 + 0.375 * P) (NB2 : 0.30 ≤ P → M ^ n ≤ 0.881 + 0.56 * P)
    (wA : n ≤ 0.13 → P - 0.028 ≤ w) (wB : 0.13 < n → P - 0.025 ≤ w)
    (cA : n ≤ 0.13 → (0.18 ≤ P → P ≤ 0.23 → q ≤ 0.410 - 0.140 * (P - 0.21)) ∧
      (0.23 ≤ P → P ≤ 0.30 → q ≤ 0.400 - 0.246 * (P - 0.26)) ∧ (0.30 ≤ P → q ≤ 0.380 - 0.344 * (P - 0.33)))
    (cB : 0.13 < n → (137 / 700 ≤ P → P ≤ 0.23 → q ≤ 0.4115 - 0.105 * (P - 0.21)) ∧
      (0.23 ≤ P → P ≤ 0.30 → q ≤ 0.404 - 0.204 * (P - 0.26)) ∧ (0.30 ≤ P → q ≤ 0.387 - 0.312 * (P - 0.33)))
    (nb : 0.13 < n) (qc : 0.39 ≤ q) :
    s15_R n b P q u w (-0.12) := by
  have wb := wB nb
  obtain ⟨c1, c2, c3⟩ := cB nb
  have N1 := NB1
  have N2 := NB2
  have Pm : P ≤ 0.321 := by
    by_contra h
    have := c3 (by linarith)
    linarith
  rcases le_total P 0.18 with d1 | d1
  · exact s15_t24 n0 n1 b0 bn b1 b2 H (by linarith) (by linarith) (by linarith)
      (by
        linarith)
      (by linarith [N1 (by linarith)]) (by linarith) w11 (by linarith)
  rcases le_total P (137 / 700) with d2 | d2
  · exact s15_t25 n0 n1 b0 bn b1 b2 H (by linarith) (by linarith) (by linarith)
      (by
        linarith)
      (by linarith [N1 (by linarith)]) (by linarith) w11 (by linarith)
  rcases le_total P 0.21 with d3 | d3
  · exact s15_t26 n0 n1 b0 bn b1 b2 H (by linarith) (by linarith) (by linarith)
      (by
        have := c1 (by linarith) (by linarith)
        linarith)
      (by linarith [N1 (by linarith)]) (by linarith) w11 (by linarith)
  rcases le_total P 0.23 with d4 | d4
  · exact s15_t27 n0 n1 b0 bn b1 b2 H (by linarith) (by linarith) (by linarith)
      (by
        have := c1 (by linarith) (by linarith)
        linarith)
      (by linarith [N1 (by linarith)]) (by linarith) w11 (by linarith)
  rcases le_total P 0.26 with d5 | d5
  · exact s15_t28 n0 n1 b0 bn b1 b2 H (by linarith) (by linarith) (by linarith)
      (by
        have := c2 (by linarith) (by linarith)
        linarith)
      (by linarith [N1 (by linarith)]) (by linarith) w11 (by linarith)
  rcases le_total P 0.28 with d6 | d6
  · exact s15_t29 n0 n1 b0 bn b1 b2 H (by linarith) (by linarith) (by linarith)
      (by
        have := c2 (by linarith) (by linarith)
        linarith)
      (by linarith [N1 (by linarith)]) (by linarith) w11 (by linarith)
  rcases le_total P 0.30 with d7 | d7
  · exact s15_t30 n0 n1 b0 bn b1 b2 H (by linarith) (by linarith) (by linarith)
      (by
        have := c2 (by linarith) (by linarith)
        linarith)
      (by linarith [N1 (by linarith)]) (by linarith) w11 (by linarith)
  exact s15_t31 n0 n1 b0 bn b1 b2 H (by linarith) (by linarith) (by linarith)
      (by
        have := c3 (by linarith)
        linarith)
      (by linarith [N2 (by linarith)]) (by linarith) w11 (by linarith)

/-- dispatch over the intervals of NEXT-TURN s2 -/
lemma s15_turn_pt {n b P q u w M : ℝ} (n0 : 0.1 ≤ n) (n1 : n ≤ 0.15) (b0 : 0 < b) (bn : b < n) (b1 : b ≤ 0.13)
    (b2 : 0.13 < n → b ≤ 0.118) (H : Adm (1 - n) b P q u w M) (P15 : 0.15 ≤ P) (P34 : P ≤ 0.34) (q37 : 0.37 ≤ q)
    (q41 : q ≤ 0.411) (w11 : w ≤ 1.11 * P)
    (NA : n ≤ 0.13 → (P ≤ 0.30 → M ^ n ≤ 0.945 + 0.32 * P) ∧ (0.30 ≤ P → M ^ n ≤ 0.891 + 0.50 * P))
    (NB1 : P ≤ 0.30 → M ^ n ≤ 0.936 + 0.375 * P) (NB2 : 0.30 ≤ P → M ^ n ≤ 0.881 + 0.56 * P)
    (wA : n ≤ 0.13 → P - 0.028 ≤ w) (wB : 0.13 < n → P - 0.025 ≤ w)
    (cA : n ≤ 0.13 → (0.18 ≤ P → P ≤ 0.23 → q ≤ 0.410 - 0.140 * (P - 0.21)) ∧
      (0.23 ≤ P → P ≤ 0.30 → q ≤ 0.400 - 0.246 * (P - 0.26)) ∧ (0.30 ≤ P → q ≤ 0.380 - 0.344 * (P - 0.33)))
    (cB : 0.13 < n → (137 / 700 ≤ P → P ≤ 0.23 → q ≤ 0.4115 - 0.105 * (P - 0.21)) ∧
      (0.23 ≤ P → P ≤ 0.30 → q ≤ 0.404 - 0.204 * (P - 0.26)) ∧ (0.30 ≤ P → q ≤ 0.387 - 0.312 * (P - 0.33))) :
    s15_R n b P q u w (-0.12) := by
  rcases le_or_gt n 0.13 with nb | nb
  · rcases le_total q 0.39 with qc | qc
    · exact s15_turn_A1 n0 n1 b0 bn b1 b2 H P15 P34 q37 q41 w11 NA NB1 NB2 wA wB cA cB nb qc
    · exact s15_turn_A2 n0 n1 b0 bn b1 b2 H P15 P34 q37 q41 w11 NA NB1 NB2 wA wB cA cB nb qc
  · rcases le_total q 0.39 with qc | qc
    · exact s15_turn_B1 n0 n1 b0 bn b1 b2 H P15 P34 q37 q41 w11 NA NB1 NB2 wA wB cA cB nb qc
    · exact s15_turn_B2 n0 n1 b0 bn b1 b2 H P15 P34 q37 q41 w11 NA NB1 NB2 wA wB cA cB nb qc

theorem s15_turn {a b : ℝ} {φ : ℝ → ℝ} (hb : 0 < b) (hab : b < a) (hs : a + b < 1) (p : Pr a b φ)
    (n0 : 0.10 ≤ 1 - a) (n1 : 1 - a ≤ 0.15) (bn : b < 1 - a) (b1 : b ≤ 0.13) (b2 : 0.13 < 1 - a → b ≤ 0.118)
    {t₀ t : ℝ} (hP : Pp a b (dens φ) t₀ = 0.72 * (1 - a)) (hg : 1 - sl a (dens φ) t₀ ≤ b) (tt : t₀ ≤ t)
    (h1 : 0.15 ≤ Pp a b (dens φ) t) (h2 : Pp a b (dens φ) t ≤ 0.34) (h3 : 0.37 ≤ Qp a b (dens φ) t) :
    s15_R (1 - a) b (Pp a b (dens φ) t) (Qp a b (dens φ) t) (sl a (dens φ) t) (sl b (dens φ) t)
      (-0.12) := by
  have hq0 : Qp a b (dens φ) t₀ < 0.16 := s15_joining hb hab hs p n0 n1 bn b1 hP hg
  have hq : Qp a b (dens φ) t < 0.411 := si_ceiling hb hab hs p n0 n1 bn b1 hP hq0 tt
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
  have w25 : 0.13 < 1 - a → Pp a b (dens φ) t - 0.025 ≤ sl b (dens φ) t := by
    intro c
    have bb := b2 c
    have k := ps_wlow hb hab hs p t
    have e1 : b / (2 * exp 1 * (1 - b)) ≤ 0.025 := by
      have e := exp_one_gt_d9
      have m : (2 * 2.7182818 * 0.882 : ℝ) ≤ 2 * exp 1 * (1 - b) :=
        mul_le_mul (by linarith) (by linarith) (by norm_num) (by positivity)
      rw [div_le_iff₀ (lt_of_lt_of_le (by norm_num) m)]
      linarith
    linarith
  obtain ⟨w11, NA, NB1, NB2⟩ := s15_turnN (by linarith) n1 hb b1 H' h1 h2 h3 hM
  obtain ⟨cA, cB⟩ := s15_turnQ hb hab hs p n0 n1 bn b1 hP hq0 tt (by linarith) h1 h2
  exact s15_turn_pt (by linarith) n1 hb bn b1 b2 H' h1 h2 h3 hq.le w11 NA NB1 NB2 (fun _ => w28) w25
    (fun c => cA c w28) (fun c => cB (w25 c))

end Smol1
