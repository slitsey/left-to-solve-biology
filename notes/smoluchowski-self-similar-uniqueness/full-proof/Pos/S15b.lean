import Pos.S15a

namespace Smol1
open Real MeasureTheory Set

/-! Pre-contact lemma (S), at one point (PAPER-C4-SWITCH.md). -/

/-- `k/(2-k) ≤ 1 - 1.8 q` (Part II) -/
lemma s15_z {n q u w M : ℝ} (n0 : 0 ≤ n) (n1 : n ≤ 0.15) (q0 : 0 < q) (q1 : q ≤ 0.4322) (wu : w ≤ u) (w0 : 0 < w)
    (u1 : u < 1) (M0 : 0 < M) (M1 : M * (2 - u - w) ≤ 2) (I1 : q * (2 - u - w) ≤ M ^ n * (1 - u)) :
    (u - w) / (2 - (u - w)) ≤ 1 - 1.8 * q := by
  have h0 : 0 < 2 - u - w := by linarith
  have d0 : 0 < 2 - (u - w) := by linarith
  have Mn : 0 < M ^ n := rpow_pos_of_pos M0 _
  have two := s15_two n1
  have t0 : (0:ℝ) < 2 ^ n := rpow_pos_of_pos two_pos _
  rw [div_le_iff₀ d0]
  rcases le_total 1 (2 - u - w) with hh | hh
  · have M2 : M ≤ 2 := le_trans (le_mul_of_one_le_right M0.le hh) M1
    have Mb : M ^ n ≤ 1.1097 := (rpow_le_rpow M0.le M2 n0).trans two
    have key : 0.9 * q * (2 - u - w) ≤ 1 - u := by
      have := I1.trans (mul_le_mul_of_nonneg_right Mb (show 0 ≤ 1 - u by linarith))
      nlinarith only [this, mul_pos q0 h0]
    -- `k/(2-k) ≤ k/h = 1 - 2I`
    have z0 : 0 ≤ 1 - 1.8 * q := by linarith
    have : u - w ≤ (1 - 1.8 * q) * (2 - u - w) := by nlinarith only [key]
    refine this.trans (mul_le_mul_of_nonneg_left (by linarith) z0)
  · have hn : M ^ n * (2 - u - w) ^ n ≤ 2 ^ n := by
      rw [← mul_rpow M0.le h0.le]
      exact rpow_le_rpow (mul_pos M0 h0).le M1 n0
    have hb : 1 + (1 + n) * ((2 - u - w) - 1) ≤ (2 - u - w) ^ (1 + n) := by
      have := one_add_mul_self_le_rpow_one_add (s := (2 - u - w) - 1) (by linarith) (p := 1 + n) (by linarith)
      rwa [show 1 + (2 - u - w - 1) = 2 - u - w by ring] at this
    have key : 0.9 * q * (2 - u - w) ^ (1 + n) ≤ 1 - u := by
      have hp : 0 < (2 - u - w) ^ n := rpow_pos_of_pos h0 _
      have e : (2 - u - w) ^ (1 + n) = (2 - u - w) * (2 - u - w) ^ n := by rw [rpow_add h0, rpow_one]
      have s1 : q * (2 - u - w) * (2 - u - w) ^ n ≤ 1.1097 * (1 - u) := by
        refine (mul_le_mul_of_nonneg_right I1 hp.le).trans ?_
        have := mul_le_mul_of_nonneg_right (hn.trans two) (show 0 ≤ 1 - u by linarith)
        linarith only [this, show M ^ n * (1 - u) * (2 - u - w) ^ n = M ^ n * (2 - u - w) ^ n * (1 - u) by ring]
      rw [e]
      nlinarith only [s1, mul_pos (mul_pos q0 h0) hp]
    have h2 : u - w ≤ 1 - 1.8 * q := by
      have m := mul_le_mul_of_nonneg_left hb (show 0 ≤ 1.8 * q by linarith)
      have c : 1.8 * q * (1 + n) ≤ 1 := by nlinarith only [q0, q1, n0, n1]
      nlinarith only [m, key, mul_nonneg (show 0 ≤ 1 - (2 - u - w) by linarith) (sub_nonneg.2 c)]
    have z0 : 0 ≤ 1 - 1.8 * q := by linarith
    have : 1 ≤ 2 - (u - w) := by linarith
    exact h2.trans (le_mul_of_one_le_right z0 this)

/-- `k ≤ 2 (1-w) j/(1+j)`, `j = 1 - 2q/N`, from `I ≥ q/N` -/
lemma s15_k {q u w N : ℝ} (wu : w ≤ u) (u1 : u < 1) (N0 : 0 < N) (qN : 2 * q < N)
    (I : q * (2 - u - w) ≤ N * (1 - u)) :
    (u - w) ≤ 2 * (1 - w) * (1 - 2 * q / N) / (1 + (1 - 2 * q / N)) := by
  have j0 : 0 < 1 - 2 * q / N := by
    rw [sub_pos, div_lt_one N0]; exact qN
  rw [le_div_iff₀ (by linarith)]
  have e : q / N * (2 - u - w) ≤ 1 - u := by
    rw [div_mul_eq_mul_div, div_le_iff₀ N0]; linarith
  have e1 : 2 * q / N = 2 * (q / N) := by ring
  rw [e1]
  nlinarith only [e]

/-- the shifted fraction: (1) of the short sign -/
lemma s15_zneg {k w j : ℝ} (w0 : 0 ≤ w) (w1 : w ≤ 1) (j0 : 0 ≤ j) (k2 : k ≤ 1)
    (h : k ≤ 2 * (1 - w) * j / (1 + j)) :
    (k - 0.12) / (2 - (k - 0.12)) ≤ max 0 ((0.94 - w) * j - 0.06) / 1.06 := by
  have d : 0 < 2 - (k - 0.12) := by linarith
  have h' : k * (1 + j) ≤ 2 * (1 - w) * j := (le_div_iff₀ (by linarith)).1 h
  rcases le_total k 0.12 with c | c
  · exact (div_nonpos_of_nonpos_of_nonneg (by linarith) d.le).trans (div_nonneg (le_max_left _ _) (by norm_num))
  rw [div_le_div_iff₀ d (by norm_num)]
  have h2 : (k - 0.12) * 1.06 ≤ ((0.94 - w) * j - 0.06) * (2 - (k - 0.12)) := by
    nlinarith only [h', mul_nonneg (mul_nonneg j0 (show 0 ≤ w + 0.06 by linarith)) (show 0 ≤ k - 0.12 by linarith)]
  exact h2.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) d.le)

/-- NEXT-SIGN (1) with `E = .92, .855, .845` -/
lemma s15_Ka {n x Z : ℝ} (n0 : 0.1 ≤ n) (n1 : n ≤ 0.15) (x0 : -0.12 ≤ x) (Z0 : 0 ≤ Z) (xZ : x / (2 - x) ≤ Z) :
    (x ≤ 1.05 → Kj (1 - n) x ≤ 2.066 + 0.92 * Z) ∧ (x ≤ 0.5 → Kj (1 - n) x ≤ 2.066 + 0.855 * Z) ∧
      (x ≤ 0.4 → Kj (1 - n) x ≤ 2.066 + 0.845 * Z) := by
  rcases le_total x 0 with c | c
  · have h := ps_Ka_neg (n := n) (k := x) (by linarith) n1 x0 c
    have h' := h.1.trans h.2
    exact ⟨fun _ => by linarith, fun _ => by linarith, fun _ => by linarith⟩
  have h := ps_Ka_next n0 n1 c
  have key : ∀ e E : ℝ, x < 2 → 1 - e * n ≤ E → 0 ≤ E → (1 - e * n) * (x / (2 - x)) ≤ E * Z := by
    intro e E x2 eE E0
    have f0 : 0 ≤ x / (2 - x) := div_nonneg c (by linarith)
    exact (mul_le_mul_of_nonneg_right eE f0).trans (mul_le_mul_of_nonneg_left xZ E0)
  refine ⟨fun y => ?_, fun y => ?_, fun y => ?_⟩
  · have := key 0.80 0.92 (by linarith) (by linarith) (by norm_num)
    linarith [h.2.2.2 y]
  · have := key 1.45 0.855 (by linarith) (by linarith) (by norm_num)
    linarith [h.2.1 (by linarith)]
  · have := key 1.55 0.845 (by linarith) (by linarith) (by norm_num)
    linarith [h.1 (by linarith)]

lemma s15_quad {a0 a1 a2 x : ℝ} (h2 : 0 < a2) (h : a1 ^ 2 < 4 * a2 * (1 - a0)) : a0 + a1 * x - a2 * x ^ 2 < 1 := by
  nlinarith only [h, h2, sq_nonneg (2 * a2 * x - a1)]

/-- (2) of the short sign: each of the three affine `N` -/
lemma s15_two_check {x q0 t L N0 j : ℝ}
    (hb : (q0 = 0.4106 ∧ t = 0.262 ∧ L = 0.442) ∨ (q0 = 0.4163 ∧ t = 0.222 ∧ L = 0.405))
    (hN : (N0 = 1.0125 ∧ j = 0.25) ∨ (N0 = 1.01875 ∧ j = 0.375) ∨ (N0 = 1 ∧ j = 0.6)) :
    (2.018 - 0.48 * (0.69 - x)) * (q0 - t * x) + 0.256 * (0.69 - x) * (N0 + j * x)
      + L * (0.953 * (0.25 + x) + 0.036) < 1 := by
  have e : (2.018 - 0.48 * (0.69 - x)) * (q0 - t * x) + 0.256 * (0.69 - x) * (N0 + j * x)
      + L * (0.953 * (0.25 + x) + 0.036)
      = (1.6868 * q0 + 0.17664 * N0 + 0.27425 * L)
        + (0.48 * q0 - 1.6868 * t + 0.256 * (0.69 * j - N0) + 0.953 * L) * x - (0.48 * t + 0.256 * j) * x ^ 2 := by
    ring
  rw [e]
  rcases hb with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;> rcases hN with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
    exact s15_quad (by norm_num) (by norm_num)

/-- the height bound increases with `n` once `6w ≥ 1-w` -/
lemma s15_hmono {n N w : ℝ} (w0 : 1 / 7 ≤ w) (w1 : w < 1) (nN : n ≤ N) :
    (6 * w) ^ n * (1 - w) ^ (1 - n) ≤ (6 * w) ^ N * (1 - w) ^ (1 - N) := by
  have c : 0 < 1 - w := by linarith
  have x0 : 0 ≤ 6 * w := by linarith
  have key : ∀ m : ℝ, (6 * w) ^ m * (1 - w) ^ (1 - m) = (1 - w) * (6 * w / (1 - w)) ^ m := fun m => by
    rw [div_rpow x0 c.le, rpow_sub c, rpow_one]; ring
  rw [key, key]
  refine mul_le_mul_of_nonneg_left (rpow_le_rpow_of_exponent_le ?_ nN) c.le
  rw [le_div_iff₀ c]; linarith

/-- the remaining cases of the short sign: `N` affine -/
lemma s15_rest {n b P q u w M : ℝ} (n0 : 0.1 ≤ n) (n1 : n ≤ 0.15) (b2 : 0.13 < n → b ≤ 0.118)
    (P0 : 0 < P) (q0 : 0 < q) (w0 : 0 < w) (wu : w ≤ u) (u1 : u < 1) (M0 : 0 < M) (q43 : q ≤ 0.4322)
    (I1 : q * (2 - u - w) ≤ M ^ n * (1 - u)) (hq : q ≤ (6 * w) ^ n * (1 - w) ^ (1 - n) / 2)
    (hM : M ≤ 1 + w + (3 * w - 1) * ((1 - u) / (1 - w)))
    (Kbn : Kj b (-0.12 - (1 - n - b)) ≤ 0.442) (Kbn' : b ≤ 0.118 → Kj b (-0.12 - (1 - n - b)) ≤ 0.405)
    (Pt : P ≤ 0.953 * w + 0.036) (w15 : 0.15 ≤ w) (w5 : w ≤ 0.5)
    (h3 : (w ≤ 1 / 3 ∧ 0.36 < q) ∨ (1 / 3 < w ∧ 0.28 < q)) :
    q * Kj (1 - n) (u - w + -0.12) + P * Kj b (-0.12 - (1 - n - b)) < 1 := by
  have w1 : w < 1 := lt_of_le_of_lt wu u1
  have l0 : 0 < 1 - w := by linarith
  have g0 : 0 < 1 - u := by linarith
  have h0 : 0 < 2 - u - w := by linarith
  have k0 : 0 ≤ u - w := by linarith
  have k1 : u - w < 1 := by linarith
  have em : u - w + -0.12 = u - w - 0.12 := by ring
  have R0 : 0 ≤ (1 - u) / (1 - w) := div_nonneg g0.le l0.le
  have R1 : (1 - u) / (1 - w) ≤ 1 := (div_le_one l0).2 (by linarith)
  have eR : (1 - u) / (1 - w) * (1 - w) = 1 - u := div_mul_cancel₀ _ l0.ne'
  have RR : ∀ c : ℝ, c * (2 - u - w) ≤ 1 - u → c < 1 → c / (1 - c) ≤ (1 - u) / (1 - w) := fun c hc c1 => by
    rw [div_le_div_iff₀ (by linarith) l0]; linarith
  have fin : ∀ {x E r p : ℝ}, Kj (1 - n) x ≤ E → Kj b (-0.12 - (1 - n - b)) ≤ r → 0 ≤ r → P ≤ p → q * E + r * p < 1 →
      q * Kj (1 - n) x + P * Kj b (-0.12 - (1 - n - b)) < 1 := by
    intro x E r p hx hr r0 Pp h
    have m1 := mul_le_mul_of_nonneg_left hx q0.le
    have m2 := mul_le_mul_of_nonneg_left hr P0.le
    have m3 := mul_le_mul_of_nonneg_right Pp r0
    linarith
  obtain ⟨N, hN⟩ : ∃ N : ℝ, N = max (max (1 + 0.25 * (w - 0.2)) (1 + 0.375 * (w - 0.2))) (1 + 0.6 * (w - 0.25)) := ⟨_, rfl⟩
  have Mbern : M ^ n ≤ 1 + n * (M - 1) := by
    have := rpow_one_add_le_one_add_mul_self (s := M - 1) (by linarith) (p := n) (by linarith) (by linarith)
    rwa [show 1 + (M - 1) = M by ring] at this
  have main : M ^ n ≤ N ∧ u - w ≤ 0.46 := by
    rcases h3 with ⟨w3, q36⟩ | ⟨w3, q28⟩
    · have M43 : M ≤ 4 / 3 := by
        nlinarith only [hM, mul_nonneg (show 0 ≤ 1 - 3 * w by linarith) R0, w3]
      have Mb : M ^ n ≤ 1.05 := by
        refine (rpow_le_rpow M0.le M43 (by linarith)).trans ?_
        refine (rpow_le_rpow_of_exponent_le (by norm_num) (show n ≤ (3:ℕ) / (20:ℕ) by push_cast; linarith)).trans ?_
        exact s15_rp_le (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have Ig : 0.34 * (2 - u - w) ≤ 1 - u := by
        have := I1.trans (mul_le_mul_of_nonneg_right Mb g0.le)
        nlinarith only [this, mul_le_mul_of_nonneg_right q36.le h0.le, h0]
      have R5 : 0.5 ≤ (1 - u) / (1 - w) := le_trans (by norm_num) (RR 0.34 Ig (by norm_num))
      have M5 : M ≤ 0.5 + 2.5 * w := by
        nlinarith only [hM, mul_le_mul_of_nonneg_left R5 (show 0 ≤ 1 - 3 * w by linarith)]
      constructor
      · have m := mul_le_mul_of_nonneg_left (show M - 1 ≤ 2.5 * (w - 0.2) by linarith) (show (0:ℝ) ≤ n by linarith)
        rcases le_total 0.2 w with c | c
        · rw [hN]
          refine le_trans ?_ (le_trans (le_max_right _ _) (le_max_left _ _))
          nlinarith only [Mbern, m, mul_le_mul_of_nonneg_right n1 (sub_nonneg.2 c)]
        · rw [hN]
          refine le_trans ?_ (le_trans (le_max_left _ _) (le_max_left _ _))
          nlinarith only [Mbern, m, mul_le_mul_of_nonneg_right n0 (sub_nonneg.2 c)]
      · have := mul_le_mul_of_nonneg_right R5 l0.le
        rw [eR] at this
        linarith
    · have M4w : M ≤ 4 * w := by
        nlinarith only [hM, mul_le_mul_of_nonneg_left R1 (show 0 ≤ 3 * w - 1 by linarith)]
      have Mb : M ^ n ≤ 1.1097 := (rpow_le_rpow M0.le (M4w.trans (by linarith)) (by linarith)).trans (s15_two n1)
      have Ig : 0.252 * (2 - u - w) ≤ 1 - u := by
        have := I1.trans (mul_le_mul_of_nonneg_right Mb g0.le)
        nlinarith only [this, mul_le_mul_of_nonneg_right q28.le h0.le, h0]
      have R3 : 0.3368 ≤ (1 - u) / (1 - w) := le_trans (by norm_num) (RR 0.252 Ig (by norm_num))
      constructor
      · rw [hN]
        refine le_trans ?_ (le_max_right _ _)
        have m := mul_le_mul_of_nonneg_left (show M - 1 ≤ 4 * (w - 0.25) by linarith) (show (0:ℝ) ≤ n by linarith)
        nlinarith only [Mbern, m, mul_le_mul_of_nonneg_right n1 (show 0 ≤ w - 0.25 by linarith)]
      · have := mul_le_mul_of_nonneg_right R3 l0.le
        rw [eR] at this
        linarith
  have Nlo : 0.98 ≤ N := by
    rw [hN]; exact le_trans (by linarith) (le_trans (le_max_left _ _) (le_max_left _ _))
  have N0 : 0 < N := by linarith
  have IN : q * (2 - u - w) ≤ N * (1 - u) := I1.trans (mul_le_mul_of_nonneg_right main.1 g0.le)
  have hk := s15_k wu u1 N0 (by linarith) IN
  have j0 : 0 ≤ 1 - 2 * q / N := by
    rw [sub_nonneg, div_le_one N0]; linarith
  have zn := s15_zneg w0.le w1.le j0 k1.le hk
  have m0 : (0:ℝ) ≤ max 0 ((0.94 - w) * (1 - 2 * q / N) - 0.06) := le_max_left _ _
  have hKa := (s15_Ka n0 n1 (x := u - w + -0.12) (by linarith) (Z := max 0 ((0.94 - w) * (1 - 2 * q / N) - 0.06) / 1.06) (div_nonneg m0 (by norm_num))
    (by rw [em]; exact zn)).2.2 (by linarith [main.2])
  have hKa' : Kj (1 - n) (u - w + -0.12) ≤ 2.066 + 0.80 * max 0 ((0.94 - w) * (1 - 2 * q / N) - 0.06) := by
    have m2 : 0.845 * (max 0 ((0.94 - w) * (1 - 2 * q / N) - 0.06) / 1.06) ≤ 0.80 * max 0 ((0.94 - w) * (1 - 2 * q / N) - 0.06) := by
      generalize max 0 ((0.94 - w) * (1 - 2 * q / N) - 0.06) = m at m0 ⊢
      rw [div_eq_mul_inv]; norm_num; linarith only [m0]
    exact hKa.trans (add_le_add le_rfl m2)
  -- height ceiling by the tangent at `w = .25`
  have tang : ∀ m H0 : ℝ, n ≤ m → 0 ≤ m → m ≤ 1 → (2:ℝ) ^ m ≤ H0 →
      q ≤ 0.375 * H0 * (1 + (16 * m - 4) / 3 * (w - 0.25)) := by
    intro m H0 nm mz m1 hH
    have h1 := s15_hmono (w := w) (by linarith) w1 nm
    have h2 := s15_htan (n := m) (w := w) (w0 := 0.25) mz m1 (by norm_num) (by norm_num) w0.le w1.le
    have e1 : (6 * 0.25 : ℝ) ^ m * (1 - 0.25) ^ (1 - m) = 0.75 * 2 ^ m := by
      rw [show (6 * 0.25 : ℝ) = 0.75 * 2 by norm_num, show (1 - 0.25 : ℝ) = 0.75 by norm_num,
        mul_rpow (by norm_num) two_pos.le, mul_right_comm, ← rpow_add (by norm_num), add_sub_cancel, rpow_one]
    have e2 : m * (w / 0.25) + (1 - m) * ((1 - w) / (1 - 0.25)) = 1 + (16 * m - 4) / 3 * (w - 0.25) := by ring
    rw [e1, e2] at h2
    have p0 : 0 ≤ 1 + (16 * m - 4) / 3 * (w - 0.25) := by
      rw [← e2]
      exact add_nonneg (mul_nonneg mz (div_nonneg w0.le (by norm_num)))
        (mul_nonneg (by linarith) (div_nonneg l0.le (by norm_num)))
    have h3 := mul_le_mul_of_nonneg_right hH p0
    nlinarith only [hq, h1, h2, h3]
  have last : ∀ q0' t L : ℝ, (q0' = 0.4106 ∧ t = 0.262 ∧ L = 0.442) ∨ (q0' = 0.4163 ∧ t = 0.222 ∧ L = 0.405) →
      q ≤ q0' - t * (w - 0.25) → Kj b (-0.12 - (1 - n - b)) ≤ L →
      q * Kj (1 - n) (u - w + -0.12) + P * Kj b (-0.12 - (1 - n - b)) < 1 := by
    intro q0' t L hb' qQ KL
    have L0 : 0 ≤ L := by rcases hb' with ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ <;> norm_num
    refine fin hKa' KL L0 Pt ?_
    rcases le_total ((0.94 - w) * (1 - 2 * q / N) - 0.06) 0 with c | c
    · rw [max_eq_left c]
      rcases hb' with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;> linarith only [qQ, w15, w5]
    rw [max_eq_right c]
    have sq : q * (1 - 2 * q / N) ≤ 0.32 * N - 0.6 * q := by
      have e : q * (1 - 2 * q / N) = (q * N - 2 * q ^ 2) / N := by field_simp
      rw [e, div_le_iff₀ N0]
      nlinarith only [sq_nonneg (q - 0.4 * N)]
    have c0 : 0 ≤ 0.94 - w := by linarith
    have s2 : q * (2.066 + 0.80 * ((0.94 - w) * (1 - 2 * q / N) - 0.06))
        ≤ (2.018 - 0.48 * (0.94 - w)) * q + 0.256 * (0.94 - w) * N := by
      have := mul_le_mul_of_nonneg_left sq c0
      nlinarith only [this]
    have s3 : (2.018 - 0.48 * (0.94 - w)) * q ≤ (2.018 - 0.48 * (0.94 - w)) * (q0' - t * (w - 0.25)) :=
      mul_le_mul_of_nonneg_left qQ (by linarith)
    have fin2 : ∀ N0' j : ℝ, ((N0' = 1.0125 ∧ j = 0.25) ∨ (N0' = 1.01875 ∧ j = 0.375) ∨ (N0' = 1 ∧ j = 0.6)) →
        N = N0' + j * (w - 0.25) → q * (2.066 + 0.80 * ((0.94 - w) * (1 - 2 * q / N) - 0.06))
          + L * (0.953 * w + 0.036) < 1 := by
      intro N0' j hj eN
      have h := s15_two_check (x := w - 0.25) hb' hj
      rw [show 0.69 - (w - 0.25) = 0.94 - w by ring, show 0.25 + (w - 0.25) = w by ring, ← eN] at h
      linarith only [s2, s3, h]
    rcases max_choice (max (1 + 0.25 * (w - 0.2)) (1 + 0.375 * (w - 0.2))) (1 + 0.6 * (w - 0.25)) with m | m
    · rcases max_choice (1 + 0.25 * (w - 0.2)) (1 + 0.375 * (w - 0.2)) with m' | m'
      · exact fin2 1.0125 0.25 (Or.inl ⟨rfl, rfl⟩) (by rw [hN, m, m']; linarith only [])
      · exact fin2 1.01875 0.375 (Or.inr (Or.inl ⟨rfl, rfl⟩)) (by rw [hN, m, m']; linarith only [])
    · exact fin2 1 0.6 (Or.inr (Or.inr ⟨rfl, rfl⟩)) (by rw [hN, m])
  rcases le_or_gt n 0.13 with hn | hn
  · have h13 : (2:ℝ) ^ (0.13:ℝ) ≤ 1.0944 := by
      have := s15_rp_le (x := 2) (c := 1.0944) (p := 13) (q := 100) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num)
      rwa [show ((13:ℕ):ℝ) / ((100:ℕ):ℝ) = 0.13 by norm_num] at this
    have t := tang 0.13 1.0944 hn (by norm_num) (by norm_num) h13
    exact last 0.4106 0.262 0.442 (Or.inl ⟨rfl, rfl, rfl⟩) (by linarith only [t, w15, w5]) Kbn
  · have h15 : (2:ℝ) ^ (0.15:ℝ) ≤ 1.1097 := s15_two le_rfl
    have t := tang 0.15 1.1097 n1 (by norm_num) (by norm_num) h15
    exact last 0.4163 0.222 0.405 (Or.inr ⟨rfl, rfl, rfl⟩) (by linarith only [t, w15, w5]) (Kbn' (b2 hn))


set_option maxHeartbeats 400000 in
/-- the short sign of (S) -/
theorem s15_pre_short {n b P q u w M : ℝ} (n0 : 0.1 ≤ n) (n1 : n ≤ 0.15) (b0 : 0 < b) (bn : b < n) (b1 : b ≤ 0.13)
    (b2 : 0.13 < n → b ≤ 0.118) (H : Adm (1 - n) b P q u w M)
    (hh : n ≤ w → q ≤ (6 * w) ^ n * (1 - w) ^ (1 - n) / 2)
    (hM : M ≤ 1 + w + (3 * w - 1) * ((1 - u) / (1 - w))) (w28 : P - 0.028 ≤ w) {v : ℝ}
    (hv : v = if P < 0.14 then 0 else -0.12) :
    q * Kj (1 - n) (u - w + v) + P * Kj b (v - (1 - n - b)) < 1 := by
  have P0 := H.P0
  have q0 := H.Q0
  have w0 := H.w0
  have wu := H.wu
  have u1 := H.u1
  have M0 := H.M0
  have Q1 := H.Q1
  rw [show 1 - (1 - n) = n by ring] at Q1
  have qK := s15_qK (by linarith) n1 Q1
  have q43 : q ≤ 0.4322 := qK.1
  have I1 : q * (2 - u - w) ≤ M ^ n * (1 - u) := by
    have := H.I1; rwa [show 1 - (1 - n) = n by ring] at this
  have M1 := H.M1
  have M4 := H.M4
  have w1 : w < 1 := lt_of_le_of_lt wu u1
  have l0 : 0 < 1 - w := by linarith
  have g0 : 0 < 1 - u := by linarith
  have h0 : 0 < 2 - u - w := by linarith
  have k0 : 0 ≤ u - w := by linarith
  have k1 : u - w < 1 := by linarith
  have Mn : 0 < M ^ n := rpow_pos_of_pos M0 _
  have zz := s15_z (by linarith) n1 q0 q43 wu w0 u1 M0 M1 I1
  have R0 : 0 ≤ (1 - u) / (1 - w) := div_nonneg g0.le l0.le
  have R1 : (1 - u) / (1 - w) ≤ 1 := (div_le_one l0).2 (by linarith)
  have eR : (1 - u) / (1 - w) * (1 - w) = 1 - u := div_mul_cancel₀ _ l0.ne'
  -- `R` from a lower bound for `I`
  have RR : ∀ c : ℝ, c * (2 - u - w) ≤ 1 - u → c < 1 → c / (1 - c) ≤ (1 - u) / (1 - w) := fun c hc c1 => by
    rw [div_le_div_iff₀ (by linarith) l0]; linarith
  have Kb := ps_Kb_next (v := 0) (B := 0.13) (r0 := 0.422) (r1 := 0.442) b0 bn n0 n1
    (Or.inr (Or.inr ⟨rfl, rfl, rfl⟩)) b1 (by norm_num)
  have Kb' := ps_Kb_next (v := -0.12) (B := 0.13) (r0 := 0.422) (r1 := 0.442) b0 bn n0 n1
    (Or.inr (Or.inr ⟨rfl, rfl, rfl⟩)) b1 (by norm_num)
  have Kb0 : Kj b (0 - (1 - n - b)) ≤ 0.422 := Kb.1 le_rfl
  have Kbn : Kj b (-0.12 - (1 - n - b)) ≤ 0.442 := Kb'.2 le_rfl
  have Kbn' : b ≤ 0.118 → Kj b (-0.12 - (1 - n - b)) ≤ 0.405 := fun hb =>
    (ps_Kb_next (v := -0.12) (B := 0.118) (r0 := 0.385) (r1 := 0.405) b0 bn n0 n1
      (Or.inl ⟨rfl, rfl, rfl⟩) hb (by norm_num)).2 le_rfl
  have fin : ∀ {x E r p : ℝ}, Kj (1 - n) x ≤ E → Kj b (v - (1 - n - b)) ≤ r → 0 ≤ r → P ≤ p → q * E + r * p < 1 →
      q * Kj (1 - n) x + P * Kj b (v - (1 - n - b)) < 1 := by
    intro x E r p hx hr r0 Pp h
    have m1 := mul_le_mul_of_nonneg_left hx q0.le
    have m2 := mul_le_mul_of_nonneg_left hr P0.le
    have m3 := mul_le_mul_of_nonneg_right Pp r0
    linarith
  by_cases hA : P < 0.14 ∨ w < 0.15
  · have P178 : P < 0.178 := by
      rcases hA with h | h <;> linarith
    rcases le_total 0.36 q with q36 | q36
    · have w165 : w < 0.165 := by
        rcases hA with h | h
        swap
        · linarith
        have ba : b / (1 - n) ≤ (2:ℕ) / (13:ℕ) := by
          rw [div_le_div_iff₀ (by linarith) (by norm_num)]; push_cast; linarith
        have x0 : 0 ≤ u / q := div_nonneg (by linarith) q0.le
        have x1 : u / q ≤ 2.7778 := by
          rw [div_le_iff₀ q0]; linarith
        have e : (u / q) ^ (b / (1 - n)) ≤ 1.175 := by
          refine (rpow_le_rpow x0 x1 (div_nonneg b0.le (by linarith))).trans ?_
          refine (rpow_le_rpow_of_exponent_le (by norm_num) ba).trans ?_
          exact s15_rp_le (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        have := H.wP.trans (mul_le_mul_of_nonneg_left e P0.le)
        linarith
      have M4n : M ^ n ≤ 1.232 := by
        refine (rpow_le_rpow M0.le M4 (by linarith)).trans ?_
        refine (rpow_le_rpow_of_exponent_le (by norm_num) (show n ≤ (3:ℕ) / (20:ℕ) by push_cast; linarith)).trans ?_
        exact s15_rp_le (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      have Ig : 0.292 * (2 - u - w) ≤ 1 - u := by
        have := I1.trans (mul_le_mul_of_nonneg_right M4n g0.le)
        nlinarith only [this, mul_le_mul_of_nonneg_right q36 h0.le, h0]
      have R4 : 0.41 ≤ (1 - u) / (1 - w) := le_trans (by norm_num) (RR 0.292 Ig (by norm_num))
      have M11 : M ≤ 1 := by
        nlinarith only [hM, mul_le_mul_of_nonneg_left R4 (show 0 ≤ 1 - 3 * w by linarith), w165]
      have N1 : M ^ n ≤ 1 := rpow_le_one M0.le M11 (by linarith)
      have I2 : q * (2 - u - w) ≤ 1 * (1 - u) := I1.trans (mul_le_mul_of_nonneg_right N1 g0.le)
      have hk := s15_k wu u1 one_pos (show 2 * q < 1 by linarith) I2
      rw [div_one] at hk
      have j0 : 0 ≤ 1 - 2 * q := by linarith
      have z2 : (u - w) / (2 - (u - w)) ≤ 1 - 2 * q := by
        have h' := (le_div_iff₀ (by linarith : (0:ℝ) < 1 + (1 - 2 * q))).1 hk
        rw [div_le_iff₀ (by linarith)]
        nlinarith only [h', mul_nonneg w0.le j0]
      have k44 : u - w ≤ 0.4375 := by
        have h' := (le_div_iff₀ (by linarith : (0:ℝ) < 1 + (1 - 2 * q))).1 hk
        by_contra c
        push Not at c
        nlinarith only [h', mul_nonneg w0.le j0, q36, mul_le_mul_of_nonneg_right c.le (show 0 ≤ 2 - 2 * q by linarith), c, mul_nonneg (sub_nonneg.2 q36) (sub_nonneg.2 c.le)]
      by_cases hP : P < 0.14
      · rw [if_pos hP] at hv
        subst hv
        rw [add_zero]
        have hKa := (s15_Ka n0 n1 (by linarith) j0 z2).2.1 (by linarith)
        rcases le_total n 0.125 with hn | hn
        · have Kb6 : Kj b (0 - (1 - n - b)) ≤ 0.406 := (ps_Kb_next (v := 0) (B := 0.125) (r0 := 0.406)
            (r1 := 0.427) b0 bn n0 n1 (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)) (by linarith) (by norm_num)).1 le_rfl
          refine fin hKa Kb6 (by norm_num) hP.le ?_
          nlinarith only [q43, q36]
        · have q430 := qK.2 hn
          refine fin hKa Kb0 (by norm_num) hP.le ?_
          nlinarith only [q430, q36]
      · rw [if_neg hP] at hv
        subst hv
        have zn := s15_zneg w0.le w1.le j0 k1.le (by rw [div_eq_mul_inv] at hk ⊢; simpa using hk)
        have m0 : (0:ℝ) ≤ max 0 ((0.94 - w) * (1 - 2 * q) - 0.06) / 1.06 :=
          div_nonneg (le_max_left _ _) (by norm_num)
        have hKa := (s15_Ka n0 n1 (x := u - w + -0.12) (by linarith) m0 (by
          rw [← sub_eq_add_neg]; exact zn)).2.2 (by linarith)
        have mx : max 0 ((0.94 - w) * (1 - 2 * q) - 0.06) ≤ 0.94 * (1 - 2 * q) - 0.06 :=
          max_le (by linarith) (by linarith [mul_nonneg w0.le j0])
        have hKa' : Kj (1 - n) (u - w + -0.12) ≤ 2.066 + 0.80 * (0.94 * (1 - 2 * q) - 0.06) := by
          have m1 := le_max_left (0:ℝ) ((0.94 - w) * (1 - 2 * q) - 0.06)
          have m2 : 0.845 * (max 0 ((0.94 - w) * (1 - 2 * q) - 0.06) / 1.06) ≤ 0.80 * max 0 ((0.94 - w) * (1 - 2 * q) - 0.06) := by
            generalize max 0 ((0.94 - w) * (1 - 2 * q) - 0.06) = m at m1 ⊢
            rw [div_eq_mul_inv]; norm_num; linarith only [m1]
          have m3 := mul_le_mul_of_nonneg_left mx (show (0:ℝ) ≤ 0.80 by norm_num)
          exact hKa.trans (add_le_add le_rfl (m2.trans m3))
        refine fin hKa' Kbn (by norm_num) P178.le ?_
        nlinarith only [q43, q36]
    · have k105 : u - w + v ≤ 1.05 ∧ -0.12 ≤ u - w + v ∧ u - w + v ≤ u - w := by
        rw [hv]; split_ifs <;> exact ⟨by linarith, by linarith, by linarith⟩
      have Z0 : (0:ℝ) ≤ 1 - 1.8 * q := by linarith
      have zv : (u - w + v) / (2 - (u - w + v)) ≤ 1 - 1.8 * q := by
        refine le_trans ?_ zz
        rw [div_le_div_iff₀ (by linarith [k105.2.2]) (by linarith)]
        nlinarith only [k105.2.2]
      have hKa := (s15_Ka n0 n1 k105.2.1 Z0 zv).1 k105.1
      have Kbv : Kj b (v - (1 - n - b)) ≤ 0.442 := by
        rw [hv]; split_ifs
        · exact Kb0.trans (by norm_num)
        · exact Kbn
      refine fin hKa Kbv (by norm_num) P178.le ?_
      nlinarith only [q36, q0]
  · push Not at hA
    obtain ⟨P14, w15⟩ := hA
    rw [if_neg (not_lt.2 P14)] at hv
    subst hv
    have em : u - w + -0.12 = u - w - 0.12 := by ring
    have PW : ∀ c : ℝ, 0.5 ≤ c → w ≤ c → P ≤ c := by
      intro c c5 wc
      by_contra hc
      push Not at hc
      have h1 : (1:ℝ) ≤ (2 * P) ^ (b / (1 - b)) :=
        one_le_rpow (by linarith) (div_nonneg b0.le (by linarith))
      have := (le_mul_of_one_le_right P0.le h1).trans H.Pw
      linarith
    have nw : n ≤ w := by linarith
    have hq := hh nw
    rcases le_total 0.5 w with w5 | w5
    · have PPw : P ≤ w := PW w w5 le_rfl
      have hq15 : q ≤ (6 * w) ^ (0.15:ℝ) * (1 - w) ^ (1 - (0.15:ℝ)) / 2 := by
        have := s15_hmono (w := w) (by linarith) w1 n1
        linarith
      have ht := s15_htan (n := 0.15) (w := w) (w0 := 0.5) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        w0.le w1.le
      have Hlo : (0.643:ℝ) ≤ (6 * 0.5) ^ (0.15:ℝ) * (1 - 0.5) ^ (1 - (0.15:ℝ)) ∧
          (6 * 0.5) ^ (0.15:ℝ) * (1 - 0.5) ^ (1 - (0.15:ℝ)) ≤ (0.658:ℝ) := by
        have a1 := s15_rp_le (x := 3) (c := 1.17915) (p := 3) (q := 20) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        have a2 := s15_le_rp (x := 3) (c := 1.17910) (p := 3) (q := 20) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        have a3 := s15_rp_le (x := 0.5) (c := 0.5549) (p := 17) (q := 20) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        have a4 := s15_le_rp (x := 0.5) (c := 0.5547) (p := 17) (q := 20) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        have e1 : (6 * 0.5 : ℝ) = 3 := by norm_num
        have e2 : (1 - 0.5 : ℝ) = 0.5 := by norm_num
        have e3 : (0.15:ℝ) = ((3:ℕ):ℝ) / ((20:ℕ):ℝ) := by norm_num
        have e4 : (1:ℝ) - ((3:ℕ):ℝ) / ((20:ℕ):ℝ) = ((17:ℕ):ℝ) / ((20:ℕ):ℝ) := by norm_num
        rw [e1, e2, e3, e4]
        constructor
        · refine le_trans (by norm_num) (mul_le_mul a2 a4 (by norm_num) (rpow_nonneg (by norm_num) _))
        · refine (mul_le_mul a1 a3 (rpow_nonneg (by norm_num) _) (by norm_num)).trans (by norm_num)
      set Hc := (6 * 0.5 : ℝ) ^ (0.15:ℝ) * (1 - 0.5 : ℝ) ^ (1 - (0.15:ℝ)) with hHc
      have el : (0.15:ℝ) * (w / 0.5) + (1 - 0.15) * ((1 - w) / (1 - 0.5)) = 1 - 1.4 * (w - 0.5) := by ring
      rw [el] at ht
      have qq : q ≤ 0.329 - 0.45 * (w - 0.5) := by
        have c0 : 0 ≤ w - 0.5 := by linarith
        have m1 := mul_le_mul_of_nonneg_right Hlo.1 c0
        nlinarith only [hq15, ht, Hlo.2, m1, c0]
      have x4 : u - w - 0.12 ≤ 0.38 := by linarith
      have zv : (u - w - 0.12) / (2 - (u - w - 0.12)) ≤ 0.235 := by
        rw [div_le_iff₀ (by linarith)]; linarith
      have hKa := (s15_Ka n0 n1 (x := u - w + -0.12) (by linarith) (Z := 0.235) (by norm_num)
        (by rw [em]; exact zv)).1 (by linarith)
      refine fin hKa Kbn (by norm_num) PPw ?_
      have m := mul_le_mul_of_nonneg_right qq (show (0:ℝ) ≤ 2.066 + 0.92 * 0.235 by norm_num)
      linarith only [m, w5]
    · have Pt : P ≤ 0.953 * w + 0.036 := by
        have b9 : 0 < 1 - b := by linarith
        have Y : P ≤ (2:ℝ) ^ (-b) * w ^ (1 - b) := by
          by_contra hc
          push Not at hc
          set Y := (2:ℝ) ^ (-b) * w ^ (1 - b) with hY
          have Y0 : 0 < Y := mul_pos (rpow_pos_of_pos two_pos _) (rpow_pos_of_pos w0 _)
          have β0 : 0 ≤ b / (1 - b) := div_nonneg b0.le b9.le
          have e : Y * (2 * Y) ^ (b / (1 - b)) = w := by
            have e1 : 2 * Y = (2 * w) ^ (1 - b) := by
              rw [hY, mul_rpow two_pos.le w0.le, ← mul_assoc]
              congr 1
              rw [show (1 - b) = 1 + -b by ring, rpow_add two_pos, rpow_one]
            rw [e1, ← rpow_mul (by linarith), mul_div_cancel₀ _ b9.ne', hY, mul_rpow two_pos.le w0.le]
            have e2 : (2:ℝ) ^ (-b) * (2:ℝ) ^ b = 1 := by
              rw [← rpow_add two_pos, neg_add_cancel, rpow_zero]
            have e3 : w ^ (1 - b) * w ^ b = w := by
              rw [← rpow_add w0, sub_add_cancel, rpow_one]
            linear_combination (w ^ (1 - b) * w ^ b) * e2 + e3
          have lt : Y * (2 * Y) ^ (b / (1 - b)) < P * (2 * P) ^ (b / (1 - b)) :=
            mul_lt_mul hc (rpow_le_rpow (by linarith) (by linarith) β0) (rpow_pos_of_pos (by linarith) _) P0.le
          rw [e] at lt
          exact absurd H.Pw (not_le.2 lt)
        have Y2 : (2:ℝ) ^ (-b) * w ^ (1 - b) ≤ (2:ℝ) ^ (-(0.13:ℝ)) * w ^ (1 - (0.13:ℝ)) := by
          have key : ∀ c : ℝ, (2:ℝ) ^ (-c) * w ^ (1 - c) = w * (1 / (2 * w)) ^ c := fun c => by
            rw [one_div, inv_rpow (by linarith), mul_rpow two_pos.le w0.le, rpow_sub w0, rpow_one,
              rpow_neg two_pos.le, mul_inv]
            ring
          rw [key, key]
          refine mul_le_mul_of_nonneg_left (rpow_le_rpow_of_exponent_le ?_ b1) w0.le
          rw [le_div_iff₀ (by linarith)]; linarith
        have Y3 : (2:ℝ) ^ (-(0.13:ℝ)) * w ^ (1 - (0.13:ℝ)) ≤ 0.2736 * (1 + 0.87 * (4 * w - 1)) := by
          have bern := rpow_one_add_le_one_add_mul_self (s := 4 * w - 1) (by linarith) (p := 0.87) (by norm_num)
            (by norm_num)
          rw [show 1 + (4 * w - 1) = 4 * w by ring] at bern
          have e : (2:ℝ) ^ (-(0.13:ℝ)) * w ^ (1 - (0.13:ℝ)) = (1 / 2) ^ (1.87:ℝ) * (4 * w) ^ (0.87:ℝ) := by
            have e4 : (4:ℝ) ^ (0.87:ℝ) = 2 ^ (1.74:ℝ) := by
              rw [show (4:ℝ) = 2 ^ (2:ℝ) by norm_num, ← rpow_mul two_pos.le]
              norm_num
            rw [show (1:ℝ) - 0.13 = 0.87 by norm_num, mul_rpow (by norm_num) w0.le, e4, one_div,
              inv_rpow two_pos.le, ← rpow_neg two_pos.le, ← mul_assoc, ← rpow_add two_pos]
            norm_num
          have c : (1 / 2 : ℝ) ^ (1.87:ℝ) ≤ 0.2736 := by
            have := s15_rp_le (x := 1 / 2) (c := 0.2736) (p := 187) (q := 100) (by norm_num) (by norm_num)
              (by norm_num) (by norm_num)
            rwa [show ((187:ℕ):ℝ) / ((100:ℕ):ℝ) = 1.87 by norm_num] at this
          rw [e]
          exact mul_le_mul c bern (rpow_nonneg (by linarith) _) (by norm_num)
        linarith only [Y, Y2, Y3, w0]
      rcases (show (w ≤ 1 / 3 ∧ q ≤ 0.36) ∨ (1 / 3 < w ∧ q ≤ 0.28) ∨ (w ≤ 1 / 3 ∧ 0.36 < q) ∨
          (1 / 3 < w ∧ 0.28 < q) by
        rcases le_or_gt w (1 / 3) with h1 | h1
        · rcases le_or_gt q 0.36 with h2 | h2
          exacts [Or.inl ⟨h1, h2⟩, Or.inr (Or.inr (Or.inl ⟨h1, h2⟩))]
        · rcases le_or_gt q 0.28 with h2 | h2
          exacts [Or.inr (Or.inl ⟨h1, h2⟩), Or.inr (Or.inr (Or.inr ⟨h1, h2⟩))]) with
        ⟨w3, q36⟩ | ⟨w3, q28⟩ | h3
      · have M43 : M ≤ 4 / 3 := by
          nlinarith only [hM, mul_nonneg (show 0 ≤ 1 - 3 * w by linarith) R0, w3]
        have Mb : M ^ n ≤ 1.1097 := (rpow_le_rpow M0.le (M43.trans (by norm_num : (4:ℝ) / 3 ≤ 2))
          (by linarith)).trans (s15_two n1)
        have I9 : q * (2 - u - w) ≤ 1.1097 * (1 - u) := I1.trans (mul_le_mul_of_nonneg_right Mb g0.le)
        have I9' : 0.9 * q * (2 - u - w) ≤ 1 * (1 - u) := by nlinarith only [I9, mul_pos q0 h0]
        have hk := s15_k (q := 0.9 * q) wu u1 one_pos (by linarith) I9'
        rw [div_one, show 1 - 2 * (0.9 * q) = 1 - 1.8 * q by ring] at hk
        have j0 : 0 ≤ 1 - 1.8 * q := by linarith
        have zn := s15_zneg w0.le w1.le j0 k1.le hk
        have mx : max 0 ((0.94 - w) * (1 - 1.8 * q) - 0.06) ≤ 0.79 * (1 - 1.8 * q) - 0.06 :=
          max_le (by linarith) (by nlinarith only [mul_le_mul_of_nonneg_right (show 0.94 - w ≤ 0.79 by linarith) j0])
        have hKa := (s15_Ka n0 n1 (x := u - w + -0.12) (by linarith)
          (Z := (0.79 * (1 - 1.8 * q) - 0.06) / 1.06) (div_nonneg ((le_max_left _ _).trans mx) (by norm_num))
          (by rw [em]; exact zn.trans (div_le_div_of_nonneg_right mx (by norm_num)))).1 (by linarith)
        refine fin hKa Kbn (by norm_num) (show P ≤ 0.953 / 3 + 0.036 by linarith) ?_
        have e : q * (2.066 + 0.92 * ((0.79 * (1 - 1.8 * q) - 0.06) / 1.06)) ≤ 0.813 := by
          rw [div_eq_mul_inv]; norm_num
          nlinarith only [q36, q0, mul_nonneg (sub_nonneg.2 q36) (show 0 ≤ 1.82 - q by linarith only [q36])]
        linarith only [e]
      · have P5 : P ≤ 0.5 := PW 0.5 le_rfl w5
        have x4 : u - w - 0.12 ≤ 0.5467 := by linarith
        have zv : (u - w - 0.12) / (2 - (u - w - 0.12)) ≤ 0.377 := by
          rw [div_le_iff₀ (by linarith)]; linarith
        have hKa := (s15_Ka n0 n1 (x := u - w + -0.12) (by linarith) (Z := 0.377) (by norm_num)
          (by rw [em]; exact zv)).1 (by linarith)
        refine fin hKa Kbn (by norm_num) P5 ?_
        linarith only [q28]
      · exact s15_rest n0 n1 b2 P0 q0 w0 wu u1 M0 q43 I1 hq hM Kbn Kbn' Pt w15 w5 h3

/-- the first sign of (S) -/
theorem s15_pre_first {n b P q u w M : ℝ} (n0 : 0.1 ≤ n) (n1 : n ≤ 0.15) (b0 : 0 < b) (bn : b < n) (b1 : b ≤ 0.13)
    (b2 : 0.13 < n → b ≤ 0.118) (H : Adm (1 - n) b P q u w M) {v : ℝ}
    (hv : v = if P < 0.14 then 0 else -0.12) (first : P < 0.14 → 0.72 * n ≤ P ∨ u - w ≤ 2.19 * P) :
    let A := (1 - (1 - n) ^ 2) * q / Gamma (2 - (1 - n)); let B := (1 - b ^ 2) * P / Gamma (2 - b)
    0 < (1 - n - b) * B - (u - w) * A + v * (A + B) - v ^ 2 / 2 := by
  intro A B
  have P0 := H.P0
  have q0 := H.Q0
  have w0 := H.w0
  have wu := H.wu
  have u1 := H.u1
  have Q1 := H.Q1
  rw [show 1 - (1 - n) = n by ring] at Q1
  have q43 : q ≤ 0.4322 := (s15_qK (by linarith) n1 Q1).1
  have I1 : q * (2 - u - w) ≤ M ^ n * (1 - u) := by
    have := H.I1; rwa [show 1 - (1 - n) = n by ring] at this
  have zz := s15_z (by linarith) n1 q0 q43 wu w0 u1 H.M0 H.M1 I1
  obtain ⟨_, A1, _, _, _, hB⟩ := ps_AB (n := n) (b := b) (q := q) (P := P) (by linarith) n1 b0 bn q0.le P0.le
  have A1' : A ≤ 2.01 * n * q := A1
  have A0 : 0 ≤ A := by
    have : 0 ≤ 1 - (1 - n) ^ 2 := by nlinarith only [n0, n1]
    exact div_nonneg (mul_nonneg this q0.le) (Gamma_pos_of_pos (by linarith)).le
  have BP : P ≤ B := le_trans (le_mul_of_one_le_left P0.le (by linarith)) (hB b1).1
  have k0 : 0 ≤ u - w := by linarith
  have qk : q * (u - w) ≤ 0.191 := by
    have d0 : 0 < 2 - (u - w) := by linarith
    have h := (div_le_iff₀ d0).1 zz
    have k2 : (u - w) * (2 - 1.8 * q) ≤ 2 * (1 - 1.8 * q) := by nlinarith only [h]
    have m := mul_le_mul_of_nonneg_left k2 q0.le
    have disc : 2 * q * (1 - 1.8 * q) ≤ 0.191 * (2 - 1.8 * q) := by
      nlinarith only [sq_nonneg (q - 0.3255)]
    have e : q * (u - w) * (2 - 1.8 * q) ≤ 0.191 * (2 - 1.8 * q) := by nlinarith only [m, disc]
    exact le_of_mul_le_mul_right e (by linarith)
  have kA : (u - w) * A ≤ 0.384 * n := by
    have m := mul_le_mul_of_nonneg_left A1' k0
    have m2 := mul_le_mul_of_nonneg_left qk (show (0:ℝ) ≤ 2.01 * n by linarith)
    nlinarith only [m, m2, n0]
  have d : 0.732 ≤ 1 - n - b := by
    rcases le_or_gt n 0.13 with h | h
    · linarith
    · linarith [b2 h]
  have dB : 0.732 * P ≤ (1 - n - b) * B := mul_le_mul d BP P0.le (by linarith)
  by_cases hP : P < 0.14
  · rw [if_pos hP] at hv
    subst hv
    simp only [zero_mul, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_div, add_zero, sub_zero]
    rcases first hP with h | h
    · linarith only [dB, kA, h, n0]
    · have m := mul_le_mul h A1' A0 (show 0 ≤ 2.19 * P by linarith)
      have nq : n * q ≤ 0.15 * 0.4322 := mul_le_mul n1 q43 q0.le (by norm_num)
      have m2 := mul_le_mul_of_nonneg_left nq (show (0:ℝ) ≤ 2.19 * 2.01 * P by linarith)
      nlinarith only [m, m2, dB, P0]
  · rw [if_neg hP] at hv
    subst hv
    have P14 := not_lt.1 hP
    have AA : A ≤ 0.1304 := by
      have nq : n * q ≤ 0.15 * 0.4322 := mul_le_mul n1 q43 q0.le (by norm_num)
      linarith only [A1', nq]
    have m : (0.732 - 0.12) * P ≤ (1 - n - b - 0.12) * B :=
      mul_le_mul (by linarith) BP P0.le (by linarith)
    nlinarith only [m, kA, AA, n1, P14]

end Smol1
