import Pos.R6g
import Pos.R6c
import Pos.R8
/-! R7, paper sections 2 (and the parts of R6 it uses): gamma ratio (R6.5), `φ` (R6.7), tangents and
chords (R6 (12)), the six rows of the comparison (2), and the assembly (R6 (5), (8)). -/
open Real Set
namespace Smol1
noncomputable section

/-! ## the midpoint digamma estimate -/
lemma r7_mid4 {m h : ℝ} (h0 : 0 ≤ h) (hm : h < m) :
    lG (m + h) - lG (m - h) ≤ 2 * h * (log (m + 4) - 1 / (2 * (m + 4)) - 1 / m - 1 / (m + 1) - 1 / (m + 2) - 1 / (m + 3)) := by
  have m0 : 0 < m := h0.trans_lt hm
  have c := r6_mid (m := m + 2) (h := h) h0 (by linarith)
  rw [show m + 2 + 2 = m + 4 by ring] at c
  have step : ∀ x : ℝ, 0 < x - h → lG (x + h) - lG (x - h) = lG (x + 1 + h) - lG (x + 1 - h) - (log (x + h) - log (x - h)) := by
    intro x x0
    rw [show x + 1 + h = x + h + 1 by ring, show x + 1 - h = x - h + 1 by ring,
      lG_succ (show 0 < x + h by linarith), lG_succ x0]
    ring
  have lg : ∀ x : ℝ, h < x → 2 * h / x ≤ log (x + h) - log (x - h) := by
    intro x hx
    have x0 : 0 < x := h0.trans_lt hx
    have x1 : h / x < 1 := by rw [div_lt_one x0]; exact hx
    have y0 : 0 ≤ h / x := div_nonneg h0 x0.le
    have S := Real.hasSum_log_sub_log_of_abs_lt_one (x := h / x) (by rw [abs_of_nonneg y0]; exact x1)
    have le := le_hasSum S 0 (fun i _ => by positivity)
    norm_num at le
    have e1 : x + h = x * (1 + h / x) := by field_simp
    have e2 : x - h = x * (1 - h / x) := by field_simp
    rw [e1, e2, log_mul x0.ne' (by positivity), log_mul x0.ne' (sub_pos.2 x1).ne', mul_div_assoc]
    linarith only [le]
  have s0 := step m (by linarith)
  have s1 := step (m + 1) (by linarith)
  rw [show m + 1 + 1 = m + 2 by ring] at s1
  have l0 := lg m hm
  have l1 := lg (m + 1) (by linarith)
  have e : 2 * h * (log (m + 4) - 1 / (2 * (m + 4)) - 1 / m - 1 / (m + 1) - 1 / (m + 2) - 1 / (m + 3))
      = 2 * h * (log (m + 4) - 1 / (2 * (m + 4)) - 1 / (m + 2) - 1 / (m + 2 + 1)) - 2 * h / m - 2 * h / (m + 1) := by
    rw [show m + 2 + 1 = m + 3 by ring]; ring
  rw [e]
  linarith only [s0, s1, c, l0, l1]

lemma r7_psi {m : ℝ} (m0 : 1.5 ≤ m) (m1 : m ≤ 2) :
    log (m + 4) - 1 / (2 * (m + 4)) - 1 / m - 1 / (m + 1) - 1 / (m + 2) - 1 / (m + 3) ≤ m - 1.46 := by
  obtain ⟨e, he⟩ : ∃ e, e = m - 1.5 := ⟨_, rfl⟩
  have e0 : 0 ≤ e := by linarith
  have tg : ∀ x0 : ℝ, 0 < x0 → 1 / x0 - e / x0 ^ 2 ≤ 1 / (x0 + e) := by
    intro x0 h
    have h' : 0 < x0 + e := by linarith
    have k : 1 / (x0 + e) - (1 / x0 - e / x0 ^ 2) = e ^ 2 / (x0 ^ 2 * (x0 + e)) := by
      field_simp; ring
    have : 0 ≤ e ^ 2 / (x0 ^ 2 * (x0 + e)) := by positivity
    linarith only [k, this]
  have l55 : log 5.5 ≤ 1.70475 :=
    r8_lg' (r := 0.70475) (by norm_num) 1 (by norm_num) (by norm_num) (by norm_num [Finset.sum_range_succ, Nat.factorial])
  have lm : log (m + 4) ≤ 1.70475 + e / 5.5 := by
    have h := log_le_sub_one_of_pos (show (0:ℝ) < (m + 4) / 5.5 by positivity)
    rw [log_div (by positivity) (by norm_num)] at h
    have : (m + 4) / 5.5 - 1 = e / 5.5 := by rw [he]; ring
    linarith only [h, this, l55]
  have t0 := tg 1.5 (by norm_num)
  have t1 := tg 2.5 (by norm_num)
  have t2 := tg 3.5 (by norm_num)
  have t3 := tg 4.5 (by norm_num)
  have t4 := tg 5.5 (by norm_num)
  rw [show (1.5:ℝ) + e = m by rw [he]; ring] at t0
  rw [show (2.5:ℝ) + e = m + 1 by rw [he]; ring] at t1
  rw [show (3.5:ℝ) + e = m + 2 by rw [he]; ring] at t2
  rw [show (4.5:ℝ) + e = m + 3 by rw [he]; ring] at t3
  rw [show (5.5:ℝ) + e = m + 4 by rw [he]; ring] at t4
  have h4 : 1 / (2 * (m + 4)) = 1 / (m + 4) / 2 := by rw [div_div, mul_comm]
  have em : m = 1.5 + e := by rw [he]; ring
  norm_num at t0 t1 t2 t3 t4 lm ⊢
  rw [show (m + 4)⁻¹ * (1/2 : ℝ) = (m+4)⁻¹/2 by ring] at *
  have h5 : (2 * (m + 4))⁻¹ = (m + 4)⁻¹ / 2 := by rw [mul_inv]; ring
  have h6 : (m + 4)⁻¹ * (2:ℝ)⁻¹ = (m + 4)⁻¹ / 2 := by ring
  try rw [h5]
  try rw [h6]
  linarith only [t0, t1, t2, t3, t4, lm, em, e0]

/-- the gamma ratio, paper R6.5 / R7.2 / R7.4 -/
lemma r7_ratio {a b : ℝ} (ha : 0.55 ≤ a) (ha' : a ≤ 0.6) (hb : 0.1 ≤ b) (hab : b < a) (hs : a + b < 1) :
    1 - (a - b) * (0.275 * ((a - b) / a) - 0.01) ≤ Gamma (2 - a) / Gamma (2 - b) := by
  have a0 : 0 < a := by linarith
  have Ga : 0 < Gamma (2 - a) := Gamma_pos_of_pos (by linarith)
  have Gb : 0 < Gamma (2 - b) := Gamma_pos_of_pos (by linarith)
  obtain ⟨m, hm⟩ : ∃ m, m = 2 - (a + b) / 2 := ⟨_, rfl⟩
  have m0 : 1.5 ≤ m := by linarith
  have m1 : m ≤ 2 := by linarith
  have c := r7_mid4 (m := m) (h := (a - b) / 2) (by linarith) (by linarith)
  rw [show m + (a - b) / 2 = 2 - b by rw [hm]; ring, show m - (a - b) / 2 = 2 - a by rw [hm]; ring,
    show 2 * ((a - b) / 2) = a - b by ring] at c
  have p := r7_psi m0 m1
  have z1 : (a - b) / a ≤ 1 := by rw [div_le_one a0]; linarith
  have em : m = 2 - a * (1 - (a - b) / a / 2) := by
    rw [hm]; field_simp; ring
  have m2 : m - 1.46 ≤ 0.275 * ((a - b) / a) - 0.01 := by
    have := mul_le_mul_of_nonneg_right ha (show 0 ≤ 1 - (a - b) / a / 2 by linarith)
    linarith only [this, em]
  have k := c.trans (mul_le_mul_of_nonneg_left (p.trans m2) (show 0 ≤ a - b by linarith))
  unfold lG at k
  have e := exp_le_exp.2 (neg_le_neg k)
  have e' : exp (-(log (Gamma (2 - b)) - log (Gamma (2 - a)))) = Gamma (2 - a) / Gamma (2 - b) := by
    rw [neg_sub, exp_sub, exp_log Ga, exp_log Gb]
  rw [e'] at e
  exact (le_trans (by have := add_one_le_exp (-((a - b) * (0.275 * ((a - b) / a) - 0.01))); linarith only [this]) e)

/-! ## `(1-z) q^{1-z}` and `φ` (argument of R6.7) -/
lemma r7_N {q s : ℝ} (q0 : 0.18888 ≤ q) (s0 : 0 ≤ s) (s1 : s ≤ 0.6) (L : -log q ≤ 1.6666) :
    s * q ^ s ≤ 0.6 * q ^ (0.6:ℝ) := by
  have qp : 0 < q := by linarith
  have e : q ^ (0.6:ℝ) = q ^ s * q ^ (0.6 - s) := by
    rw [← rpow_add qp]; congr 1; ring
  have h : s ≤ 0.6 * q ^ (0.6 - s) := by
    rw [rpow_def_of_pos qp]
    have := add_one_le_exp (log q * (0.6 - s))
    have k := mul_le_mul_of_nonneg_right L (show 0 ≤ 0.6 - s by linarith)
    linarith only [this, k, s1]
  rw [e]
  have := mul_le_mul_of_nonneg_left h (rpow_nonneg qp.le s)
  linarith only [this]

lemma r7_N2 {q s : ℝ} (q0 : 0 < q) (q1 : q ≤ 0.2) (s0 : 0 ≤ s) (s1 : s ≤ 0.6) : s * q ^ s ≤ 0.229 := by
  have h1 : s * q ^ s ≤ s * (0.2:ℝ) ^ s := mul_le_mul_of_nonneg_left (rpow_le_rpow q0.le q1 s0) s0
  have L : -log (0.2:ℝ) ≤ 1.6095 := by
    rw [show (0.2:ℝ) = 5⁻¹ by norm_num, log_inv, neg_neg]
    exact r8_lg' (r := 0.6095) (by norm_num) 1 (by norm_num) (by norm_num) (by norm_num [Finset.sum_range_succ, Nat.factorial])
  have h2 := r7_N (q := 0.2) (s := s) (by norm_num) s0 s1 (by linarith)
  have h3 : (0.2:ℝ) ^ (0.6:ℝ) ≤ 0.381 := by
    refine le_of_pow_le_pow_left₀ (n := 5) (by norm_num) (by norm_num) ?_
    rw [← rpow_natCast ((0.2:ℝ) ^ (0.6:ℝ)), ← rpow_mul (by norm_num), show (0.6:ℝ) * ((5:ℕ):ℝ) = ((3:ℕ):ℝ) by norm_num,
      rpow_natCast]
    norm_num
  linarith only [h1, h2, h3]

lemma r7_N3 {q s : ℝ} (q0 : 0 < q) (q1 : q ≤ 0.32) (s0 : 0 ≤ s) (s1 : s ≤ 0.6) : s * q ^ s ≤ 0.304 := by
  have h1 : s * q ^ s ≤ s * (0.32:ℝ) ^ s := mul_le_mul_of_nonneg_left (rpow_le_rpow q0.le q1 s0) s0
  have L : -log (0.32:ℝ) ≤ 1.6 := by
    rw [show (0.32:ℝ) = (3.125)⁻¹ by norm_num, log_inv, neg_neg]
    exact r8_lg' (r := 0.6) (by norm_num) 1 (by norm_num) (by norm_num) (by norm_num [Finset.sum_range_succ, Nat.factorial])
  have h2 := r7_N (q := 0.32) (s := s) (by norm_num) s0 s1 (by linarith)
  have h3 : (0.32:ℝ) ^ (0.6:ℝ) ≤ 0.505 := by
    refine le_of_pow_le_pow_left₀ (n := 5) (by norm_num) (by norm_num) ?_
    rw [← rpow_natCast ((0.32:ℝ) ^ (0.6:ℝ)), ← rpow_mul (by norm_num), show (0.6:ℝ) * ((5:ℕ):ℝ) = ((3:ℕ):ℝ) by norm_num,
      rpow_natCast]
    norm_num
  linarith only [h1, h2, h3]

lemma r7_N4 {q s : ℝ} (q0 : 0 < q) (q1 : q ≤ 0.48) (s0 : 0 ≤ s) (s1 : s ≤ 0.6) : s * q ^ s ≤ 0.39 := by
  have h1 : s * q ^ s ≤ s * (0.48:ℝ) ^ s := mul_le_mul_of_nonneg_left (rpow_le_rpow q0.le q1 s0) s0
  have L : -log (0.48:ℝ) ≤ 1.6 := by
    have h := one_sub_inv_le_log_of_pos (show (0:ℝ) < 0.48 by norm_num)
    have : (1:ℝ) - (0.48)⁻¹ = -(13 / 12) := by norm_num
    linarith
  have h2 := r7_N (q := 0.48) (s := s) (by norm_num) s0 s1 (by linarith)
  have h3 : (0.48:ℝ) ^ (0.6:ℝ) ≤ 0.65 := by
    refine le_of_pow_le_pow_left₀ (n := 5) (by norm_num) (by norm_num) ?_
    rw [← rpow_natCast ((0.48:ℝ) ^ (0.6:ℝ)), ← rpow_mul (by norm_num), show (0.6:ℝ) * ((5:ℕ):ℝ) = ((3:ℕ):ℝ) by norm_num,
      rpow_natCast]
    norm_num
  linarith only [h1, h2, h3]

/-- the data common to all scalar comparisons -/
structure r7G (a d q S M G : ℝ) : Prop where
  a0 : 0.55 ≤ a
  a1 : a ≤ 0.6
  d0 : 0.1 ≤ d
  d1 : d ≤ 0.45
  q0 : 0 < q
  q1 : q ≤ 0.48
  G0 : 0.884 ≤ G
  G1 : G ≤ 0.891
  S0 : 0 ≤ S
  S1 : S ≤ 0.79 * q

/-- `G M/(aq) - ξM - C χ M ≥ φ (d-S)²/q`, the argument of R6.7 -/
lemma r7_phi {a d q S M G ρ ξ C χ Cq N qm φ : ℝ} (h : r7G a d q S M G) (r0 : 0.55 ≤ ρ) (r1 : ρ ≤ 0.66)
    (hM : M = d + S - (d * exp (ρ * (S - d)) + S / exp (ρ * (S - d))))
    (ξ0 : 0 ≤ ξ) (qq : q ≤ qm) (hC : C * χ * q ≤ Cq)
    (φ0 : 0 ≤ φ) (hφ : φ ≤ 0.55 * (1 - 0.275 * (0.45 + 0.79 * qm)) * (1.473 - ξ * qm - Cq))
    (pos : 0 ≤ 1 - 0.275 * (0.45 + 0.79 * qm)) (pos' : 0 ≤ 1.473 - ξ * qm - Cq) :
    φ * (d - S) ^ 2 / q ≤ M * (G / (a * q) - ξ - C * χ) ∧ 0 ≤ M ∧ M ≤ 0.66 * (d - S) ^ 2 := by
  have q0 := h.q0
  have a0 : 0 < a := by linarith [h.a0]
  have d0 : 0 ≤ d := by linarith [h.d0]
  have ρ0 : 0 < ρ := by linarith
  have Sm : S ≤ 0.79 * qm := h.S1.trans (by linarith)
  have Sm' : S ≤ 0.38 := h.S1.trans (by linarith [h.q1])
  have Sd0 : 0 ≤ S + d := by linarith [h.S0]
  have Sd1 : S + d ≤ 0.83 := by linarith [h.d1]
  have k : ρ * (S + d) ≤ 0.55 * (0.45 + 0.79 * qm) + 0 ∨ True := Or.inr trivial
  have k1 : ρ * (S + d) ≤ 1 := (mul_le_mul r1 Sd1 Sd0 (by norm_num)).trans (by norm_num)
  have m := r6_M d0 h.S0 ρ0 k1
  rw [← hM] at m
  have low : 0.55 * (1 - 0.275 * (0.45 + 0.79 * qm)) ≤ ρ * (1 - ρ * (S + d) / 2) := by
    have x1 : S + d ≤ 0.45 + 0.79 * qm := by linarith [h.d1]
    have u : ρ * (S + d) ≤ 0.55 := (mul_le_mul r1 Sd1 Sd0 (by norm_num)).trans (by norm_num)
    have e : ρ * (1 - ρ * (S + d) / 2) - 0.55 * (1 - 0.55 * (S + d) / 2)
        = (ρ - 0.55) * (1 - (ρ + 0.55) * (S + d) / 2) := by ring
    have v : (ρ + 0.55) * (S + d) ≤ 1.21 * 0.83 := mul_le_mul (by linarith) Sd1 Sd0 (by norm_num)
    have := mul_nonneg (show 0 ≤ ρ - 0.55 by linarith) (show 0 ≤ 1 - (ρ + 0.55) * (S + d) / 2 by linarith only [v])
    linarith only [e, this, x1]
  have M1 : 0.55 * (1 - 0.275 * (0.45 + 0.79 * qm)) * (d - S) ^ 2 ≤ M :=
    le_trans (mul_le_mul_of_nonneg_right low (sq_nonneg _)) m.1
  have M0 : 0 ≤ M := le_trans (mul_nonneg (mul_nonneg (by norm_num) pos) (sq_nonneg _)) M1
  refine ⟨?_, M0, m.2.trans (mul_le_mul_of_nonneg_right r1 (sq_nonneg _))⟩
  have Ga : 1.473 ≤ G / a := by
    rw [le_div_iff₀ a0]; linarith [h.G0, h.a1]
  have qm' : ξ * q ≤ ξ * qm := mul_le_mul_of_nonneg_left qq ξ0
  have e : M * (G / (a * q) - ξ - C * χ) = M * (G / a - ξ * q - C * χ * q) / q := by
    have := q0.ne'; have := a0.ne'; field_simp
  rw [e]
  refine div_le_div_of_nonneg_right ?_ q0.le
  have k2 : 1.473 - ξ * qm - Cq ≤ G / a - ξ * q - C * χ * q := by linarith only [Ga, qm', hC]
  have := mul_le_mul M1 k2 pos' M0
  refine le_trans ?_ this
  have := mul_le_mul_of_nonneg_right hφ (sq_nonneg (d - S))
  exact this.trans (le_of_eq (by ring))

/-! ## tangents for `q^{-j}`, chords for `q^{1-j}` -/
lemma r7_tan {q t j K : ℝ} (q0 : 0 < q) (t0 : 0 < t) (j0 : 0 ≤ j) (hK : K ≤ t ^ (-j)) (p : 0 ≤ 1 - j * (q - t) / t) :
    K * (1 - j * (q - t) / t) ≤ q ^ (-j) := by
  refine (mul_le_mul_of_nonneg_right hK p).trans ?_
  have u : 0 < q / t := div_pos q0 t0
  have e : q ^ (-j) = t ^ (-j) * (q / t) ^ (-j) := by
    rw [← mul_rpow t0.le u.le, mul_div_cancel₀ _ t0.ne']
  rw [e]
  refine mul_le_mul_of_nonneg_left ?_ (rpow_nonneg t0.le _)
  rw [rpow_def_of_pos u]
  have h1 := add_one_le_exp (log (q / t) * -j)
  have h2 := mul_le_mul_of_nonneg_left (log_le_sub_one_of_pos u) j0
  have e2 : j * (q / t - 1) = j * (q - t) / t := by field_simp
  linarith only [h1, h2, e2]

lemma r7_chordH {p q0 q1 σ H0 H1 q : ℝ} (p0 : 0 ≤ p) (p1 : p ≤ 1) (x0 : 0 ≤ q0) (x1 : 0 ≤ q1) (s0 : 0 ≤ σ) (s1 : σ ≤ 1)
    (e : q = (1 - σ) * q0 + σ * q1) (h0 : H0 ≤ q0 ^ p) (h1 : H1 ≤ q1 ^ p) : (1 - σ) * H0 + σ * H1 ≤ q ^ p := by
  have c := (Real.concaveOn_rpow p0 p1).2 (show q0 ∈ Ici 0 from x0) (show q1 ∈ Ici 0 from x1)
    (show 0 ≤ 1 - σ by linarith) s0 (by ring)
  simp only [smul_eq_mul] at c
  rw [e]
  exact (add_le_add (mul_le_mul_of_nonneg_left h0 (by linarith)) (mul_le_mul_of_nonneg_left h1 s0)).trans c

/-! ## section 2: the comparison (2), one lemma per printed row -/
/-- conclusion of a row: a convex combination of the two lower bounds for `τ` does it -/
def r7S (Bh Ch A C0 D E z q w χ Xj t : ℝ) : Prop :=
  ∃ lam : ℝ, 0 ≤ lam ∧ lam ≤ 1 ∧
    A * Xj * w + C0 * (q * Xj) * (0.336 + 0.9 * w) * w + D * t + E * (t * (1 - w) ^ 2)
      ≤ (Bh + Ch * (q * (0.336 + 0.9 * w))) * (lam * (χ * w + (1 - z) * (t * (1 - w) ^ 2)) + (1 - lam) * t)
        + Ch * (t * (1 - w) ^ 2)

lemma r7_s2_zero_lo {A D E z q w χ Xj t : ℝ} (A0 : 0 ≤ A) (A1 : A ≤ 1.15) (eD : D = 1.15 - A) (eE : E ≤ A * 0.5)
    (z1 : z ≤ 0.5) (w0 : 0 ≤ w) (t0 : 0 ≤ t) (hX : Xj ≤ χ) : r7S 1.15 0 A 0 D E z q w χ Xj t := by
  refine ⟨A / 1.15, div_nonneg A0 (by norm_num), (div_le_one (by norm_num)).2 A1, ?_⟩
  have U0 : 0 ≤ t * (1 - w) ^ 2 := mul_nonneg t0 (sq_nonneg _)
  have h1 := mul_le_mul_of_nonneg_left hX (mul_nonneg A0 w0)
  have h2 := mul_le_mul_of_nonneg_right (show E ≤ A * (1 - z) from eE.trans (mul_le_mul_of_nonneg_left (by linarith) A0)) U0
  have e : (1.15 + 0 * (q * (0.336 + 0.9 * w))) * (A / 1.15 * (χ * w + (1 - z) * (t * (1 - w) ^ 2)) + (1 - A / 1.15) * t)
        + 0 * (t * (1 - w) ^ 2)
      = A * (χ * w + (1 - z) * (t * (1 - w) ^ 2)) + (1.15 - A) * t := by ring
  rw [e, eD]
  linarith only [h1, h2]

/-- rows `.40 ≤ z ≤ .50`, `η = 0`, `ξ = .20` and `.99` -/
lemma r7_s2_1 {z q w χ Xj t : ℝ} (z1 : z ≤ 0.5) (w0 : 0 ≤ w) (t0 : 0 ≤ t) (hX : Xj ≤ χ) :
    r7S 1.15 0 0.75 0 0.4 0.375 z q w χ Xj t :=
  r7_s2_zero_lo (by norm_num) (by norm_num) (by norm_num) (by norm_num) z1 w0 t0 hX
lemma r7_s2_2 {z q w χ Xj t : ℝ} (z1 : z ≤ 0.5) (w0 : 0 ≤ w) (t0 : 0 ≤ t) (hX : Xj ≤ χ) :
    r7S 1.15 0 0.94 0 0.21 0.47 z q w χ Xj t :=
  r7_s2_zero_lo (by norm_num) (by norm_num) (by norm_num) (by norm_num) z1 w0 t0 hX
/-- row `.40 ≤ z ≤ .50`, `η = 1.19` -/
lemma r7_s2_3 {z q w χ Xj t : ℝ} (z0 : 0.4 ≤ z) (z1 : z ≤ 0.5) (q0 : 0 ≤ q) (w0 : 0 ≤ w) (t0 : 0 ≤ t) (X0 : 0 ≤ Xj)
    (hX : Xj ≤ χ) : r7S (0.75 + 1.4 * (z - 0.4)) (1.14 * (1 - z)) 0.75 0.55 0 1 z q w χ Xj t := by
  refine ⟨1, zero_le_one, le_rfl, ?_⟩
  obtain ⟨U, hU⟩ : ∃ U, U = t * (1 - w) ^ 2 := ⟨_, rfl⟩
  obtain ⟨V, hV⟩ : ∃ V, V = q * (0.336 + 0.9 * w) := ⟨_, rfl⟩
  have U0 : 0 ≤ U := by rw [hU]; exact mul_nonneg t0 (sq_nonneg _)
  have V0 : 0 ≤ V := by rw [hV]; exact mul_nonneg q0 (by linarith)
  have eX : 0.55 * (q * Xj) * (0.336 + 0.9 * w) * w = 0.55 * V * Xj * w := by rw [hV]; ring
  rw [eX, ← hU, ← hV]
  have k : (0.75 + 0.55 * V) * Xj ≤ (0.75 + 1.4 * (z - 0.4) + 1.14 * (1 - z) * V) * χ := by
    refine mul_le_mul (add_le_add (by linarith) (mul_le_mul_of_nonneg_right (by linarith) V0)) hX X0 ?_
    have := mul_nonneg (show 0 ≤ 1.14 * (1 - z) by linarith) V0
    linarith
  have k1 := mul_le_mul_of_nonneg_right k w0
  have c : 1 ≤ (0.75 + 1.4 * (z - 0.4)) * (1 - z) + 1.14 * (1 - z) := by
    have := mul_nonneg (sub_nonneg.2 z0) (sub_nonneg.2 z1)
    nlinarith only [this, z0, z1]
  have c' : 1 ≤ (0.75 + 1.4 * (z - 0.4) + 1.14 * (1 - z) * V) * (1 - z) + 1.14 * (1 - z) := by
    have := mul_nonneg (mul_nonneg (show 0 ≤ 1.14 * (1 - z) by linarith) V0) (show 0 ≤ 1 - z by linarith)
    linarith only [c, this]
  have k2 := mul_le_mul_of_nonneg_right c' U0
  linarith only [k1, k2]

lemma r7_s2_zero_hi {A D E y z q w χ Xj t : ℝ} (A0 : 0 ≤ A) (A1 : A ≤ 0.93) (ez : z = 0.5 + y) (y0 : 0 ≤ y) (y1 : y ≤ 0.32)
    (hD : D ≤ 1.22 + 0.65 * y - A * (1 - 0.63 * y)) (hE : D + E ≤ 1.22 + 0.65 * y - z * (A * (1 - 0.63 * y)))
    (w0 : 0 ≤ w) (t0 : 0 ≤ t) (X0 : 0 ≤ Xj) (hX : Xj ≤ χ * (1 - 0.63 * y)) (w1 : w ≤ 1) :
    r7S (1.22 + 0.65 * y) 0 A 0 D E z q w χ Xj t := by
  obtain ⟨f, hf⟩ : ∃ f, f = A * (1 - 0.63 * y) := ⟨_, rfl⟩
  rw [← hf] at hD hE
  have g0 : 0 ≤ 1 - 0.63 * y := by linarith
  have f0 : 0 ≤ f := by rw [hf]; exact mul_nonneg A0 g0
  have B0 : 0 < 1.22 + 0.65 * y := by linarith
  have f1 : f ≤ 1.22 + 0.65 * y := by
    have : f ≤ A * 1 := by rw [hf]; exact mul_le_mul_of_nonneg_left (by linarith) A0
    linarith
  refine ⟨f / (1.22 + 0.65 * y), div_nonneg f0 B0.le, (div_le_one B0).2 f1, ?_⟩
  obtain ⟨U, hU⟩ : ∃ U, U = t * (1 - w) ^ 2 := ⟨_, rfl⟩
  have U0 : 0 ≤ U := by rw [hU]; exact mul_nonneg t0 (sq_nonneg _)
  have Ut : U ≤ t := by
    rw [hU]
    have : (1 - w) ^ 2 ≤ 1 := pow_le_one₀ (by linarith) (by linarith)
    have := mul_le_mul_of_nonneg_left this t0
    linarith
  rw [← hU]
  have e : (1.22 + 0.65 * y + 0 * (q * (0.336 + 0.9 * w))) *
        (f / (1.22 + 0.65 * y) * (χ * w + (1 - z) * U) + (1 - f / (1.22 + 0.65 * y)) * t) + 0 * U
      = f * (χ * w + (1 - z) * U) + (1.22 + 0.65 * y - f) * t := by
    have := B0.ne'; field_simp; ring
  rw [e]
  have h1 : A * Xj ≤ f * χ := by
    have := mul_le_mul_of_nonneg_left hX A0
    rw [hf]; linarith only [this]
  have h2 := mul_le_mul_of_nonneg_right h1 w0
  have h3 := mul_le_mul_of_nonneg_left Ut (show 0 ≤ 1.22 + 0.65 * y - f - D by linarith)
  have h4 := mul_le_mul_of_nonneg_right (show E ≤ 1.22 + 0.65 * y - f - D + f * (1 - z) by linarith only [hE]) U0
  linarith only [h2, h3, h4]

/-- rows `z ≥ .50`, `η = 0`, `ξ = .20` and `.99` -/
lemma r7_s2_4 {y z q w χ Xj t : ℝ} (ez : z = 0.5 + y) (y0 : 0 ≤ y) (y1 : y ≤ 0.32) (w0 : 0 ≤ w) (w1 : w ≤ 1) (t0 : 0 ≤ t)
    (X0 : 0 ≤ Xj) (hX : Xj ≤ χ * (1 - 0.63 * y)) : r7S (1.22 + 0.65 * y) 0 0.72 0 0.5 0.36 z q w χ Xj t := by
  refine r7_s2_zero_hi (by norm_num) (by norm_num) ez y0 y1 (by linarith) ?_ w0 t0 X0 hX w1
  have := mul_nonneg y0 (sub_nonneg.2 y1)
  have := mul_nonneg (mul_nonneg y0 y0) (sub_nonneg.2 y1)
  rw [ez]; nlinarith only [y0, y1, sq_nonneg y, this]
lemma r7_s2_5 {y z q w χ Xj t : ℝ} (ez : z = 0.5 + y) (y0 : 0 ≤ y) (y1 : y ≤ 0.32) (w0 : 0 ≤ w) (w1 : w ≤ 1) (t0 : 0 ≤ t)
    (X0 : 0 ≤ Xj) (hX : Xj ≤ χ * (1 - 0.63 * y)) : r7S (1.22 + 0.65 * y) 0 0.93 0 0.29 0.465 z q w χ Xj t := by
  refine r7_s2_zero_hi (by norm_num) (by norm_num) ez y0 y1 (by linarith) ?_ w0 t0 X0 hX w1
  have := mul_nonneg y0 (sub_nonneg.2 y1)
  have := mul_nonneg (mul_nonneg y0 y0) (sub_nonneg.2 y1)
  rw [ez]; nlinarith only [y0, y1, sq_nonneg y, this]

/-- row `z ≥ .50`, `η = 1.19` -/
lemma r7_s2_6 {y z q w χ Xj t : ℝ} (ez : z = 0.5 + y) (y0 : 0 ≤ y) (y1 : y ≤ 0.32) (q0 : 0 ≤ q) (q1 : q ≤ 0.48)
    (w0 : 0 ≤ w) (w1 : w ≤ 1) (t0 : 0 ≤ t) (X0 : 0 ≤ Xj) (hX : Xj ≤ χ * (1 - 0.63 * y)) :
    r7S (0.91 + 1.2 * y) (0.55 - 1.15 * y) 0.89 0.4 0 0.82 z q w χ Xj t := by
  obtain ⟨c, hc⟩ : ∃ c, c = 0.55 - 1.15 * y := ⟨_, rfl⟩
  obtain ⟨V, hV⟩ : ∃ V, V = q * (0.336 + 0.9 * w) := ⟨_, rfl⟩
  obtain ⟨g, hg⟩ : ∃ g, g = 1 - 0.63 * y := ⟨_, rfl⟩
  obtain ⟨m, hm⟩ : ∃ m, m = max (0.4 * g - c) 0 := ⟨_, rfl⟩
  obtain ⟨f, hf⟩ : ∃ f, f = 0.89 * g + m * V := ⟨_, rfl⟩
  rw [← hc]
  have c0 : 0 ≤ c := by rw [hc]; linarith
  have g0 : 0 ≤ g := by rw [hg]; linarith
  have V0 : 0 ≤ V := by rw [hV]; exact mul_nonneg q0 (by linarith)
  have V1 : V ≤ 0.594 := by
    rw [hV]
    exact (mul_le_mul q1 (show 0.336 + 0.9 * w ≤ 1.236 by linarith) (by linarith) (by norm_num)).trans (by norm_num)
  have m0 : 0 ≤ m := by rw [hm]; exact le_max_right _ _
  have m1 : 0.4 * g - c ≤ m := by rw [hm]; exact le_max_left _ _
  have f0 : 0 ≤ f := by rw [hf]; exact add_nonneg (mul_nonneg (by norm_num) g0) (mul_nonneg m0 V0)
  have B0 : 0 < 0.91 + 1.2 * y + c * V := by
    have := mul_nonneg c0 V0; linarith
  have key : f ≤ 0.91 + 1.2 * y ∧ 0.82 ≤ 0.91 + 1.2 * y - z * f + c := by
    rcases le_total (0.4 * g - c) 0 with k | k
    · have e : f = 0.89 * g := by rw [hf, hm, max_eq_right k]; ring
      constructor
      · rw [e, hg]; linarith
      · rw [e, hg, hc, ez]
        have := mul_nonneg y0 (sub_nonneg.2 y1)
        nlinarith only [y0, y1, this]
    · have e : m = 0.4 * g - c := by rw [hm, max_eq_left k]
      have y2 : 0.167 ≤ y := by rw [hg, hc] at k; linarith
      have fle : f ≤ 0.89 * g + (0.4 * g - c) * 0.594 := by
        rw [hf, e]; exact add_le_add le_rfl (mul_le_mul_of_nonneg_left V1 k)
      constructor
      · refine fle.trans ?_
        rw [hg, hc]; linarith
      · have z0 : 0 ≤ z := by linarith
        have := mul_le_mul_of_nonneg_left fle z0
        have h2 : z * (0.89 * g + (0.4 * g - c) * 0.594) ≤ 0.91 + 1.2 * y + c - 0.82 := by
          rw [hg, hc, ez]
          have := mul_nonneg (sub_nonneg.2 y2) (sub_nonneg.2 y1)
          nlinarith only [y2, y1, this]
        linarith only [this, h2]
  have f1 : f + c * V ≤ 0.91 + 1.2 * y + c * V := by linarith [key.1]
  refine ⟨(f + c * V) / (0.91 + 1.2 * y + c * V), div_nonneg (add_nonneg f0 (mul_nonneg c0 V0)) B0.le,
    (div_le_one B0).2 f1, ?_⟩
  obtain ⟨U, hU⟩ : ∃ U, U = t * (1 - w) ^ 2 := ⟨_, rfl⟩
  have U0 : 0 ≤ U := by rw [hU]; exact mul_nonneg t0 (sq_nonneg _)
  have Ut : U ≤ t := by
    rw [hU]
    have : (1 - w) ^ 2 ≤ 1 := pow_le_one₀ (by linarith) (by linarith)
    have := mul_le_mul_of_nonneg_left this t0
    linarith
  have eX : 0.4 * (q * Xj) * (0.336 + 0.9 * w) * w = 0.4 * V * Xj * w := by rw [hV]; ring
  rw [eX, ← hU, ← hV]
  have e : (0.91 + 1.2 * y + c * V) *
        ((f + c * V) / (0.91 + 1.2 * y + c * V) * (χ * w + (1 - z) * U) + (1 - (f + c * V) / (0.91 + 1.2 * y + c * V)) * t) + c * U
      = (f + c * V) * (χ * w + (1 - z) * U) + (0.91 + 1.2 * y - f) * t + c * U := by
    have := B0.ne'; field_simp; ring
  rw [e]
  have h1 : (0.89 + 0.4 * V) * Xj ≤ (f + c * V) * χ := by
    have a1 : (0.89 + 0.4 * V) * g ≤ f + c * V := by
      have k := mul_le_mul_of_nonneg_right (show 0.4 * g ≤ m + c by linarith) V0
      rw [hf]; linarith only [k]
    have χ0 : 0 ≤ χ := by
      have : 0 < 1 - 0.63 * y := by linarith
      exact nonneg_of_mul_nonneg_left (X0.trans hX) this
    have hX' : Xj ≤ χ * g := by rw [hg]; exact hX
    have b1 := mul_le_mul_of_nonneg_left hX' (show 0 ≤ 0.89 + 0.4 * V by linarith)
    have b2 := mul_le_mul_of_nonneg_right a1 χ0
    linarith only [b1, b2]
  have h2 := mul_le_mul_of_nonneg_right h1 w0
  have h3 := mul_le_mul_of_nonneg_left Ut (sub_nonneg.2 key.1)
  have z1 : 0 ≤ 1 - z := by linarith
  have h4 := mul_le_mul_of_nonneg_right (show 0.82 ≤ 0.91 + 1.2 * y - f + (f + c * V) * (1 - z) + c by
    have := mul_nonneg (mul_nonneg c0 V0) z1
    linarith only [key.2, this]) U0
  linarith only [h2, h3, h4]

/-! ## assembly: R6 (5) with the remainder (8) -/
lemma r7_asm {a d n q S M G ξ χ B C Bh Ch g τ w z t lam V qL s φ Xj T H k A C0 D E : ℝ}
    (q0 : 0 < q) (a0 : 0 < a) (ξ0 : 0 ≤ ξ) (M0 : 0 ≤ M) (φ0 : 0 < φ) (s0 : 0 ≤ s)
    (hV : V = q * (0.336 + 0.9 * w)) (VL : V ≤ qL) (hB : Bh ≤ B) (hC : Ch ≤ C) (Ch0 : 0 ≤ Ch) (BCM : 0 ≤ B - C * M)
    (w0 : 0 ≤ w) (w1 : w ≤ 1) (t0 : 0 ≤ t) (tχ : t ≤ χ) (z0 : 0 ≤ z) (z1 : z ≤ 1) (χ0 : 0 ≤ χ)
    (gτ : t * (1 - w) ^ 2 ≤ g * τ) (τt : t ≤ τ) (τ1 : χ * w + (1 - z) * (t * (1 - w) ^ 2) ≤ τ)
    (sec : ∃ lam : ℝ, 0 ≤ lam ∧ lam ≤ 1 ∧
      A * Xj * w + C0 * (q * Xj) * (0.336 + 0.9 * w) * w + D * t + E * (t * (1 - w) ^ 2)
        ≤ (Bh + Ch * (q * (0.336 + 0.9 * w))) * (lam * (χ * w + (1 - z) * (t * (1 - w) ^ 2)) + (1 - lam) * t)
          + Ch * (t * (1 - w) ^ 2))
    (Bh0 : 0 ≤ Bh) (R : φ * (d - S) ^ 2 / q ≤ M * (G / (a * q) - ξ - C * χ)) (S1 : S ≤ 0.79 * q)
    (A0 : 0 ≤ A) (C00 : 0 ≤ C0) (hT : T ≤ Xj) (hH : H ≤ q * Xj) :
    (s * d - s * (0.79 * q) - s ^ 2 * q / (4 * φ)) - (0.43 + 0.36 * d - k * n - ξ * (n - d))
      + ξ * (q * (0.336 + 0.9 * w)) - (k + ξ) * w
      + (A * T * w + C0 * H * (0.336 + 0.9 * w) * w + D * t + E * (t * (1 - w) ^ 2))
      ≤ G * M / (a * q) + k * n - (0.43 + 0.36 * d) + ξ * (n - d) + ξ * (qL - M) - (k + ξ) * w
        + (B + C * (g + qL - M)) * τ := by
  obtain ⟨lam, l0, l1, sec⟩ := sec
  rw [← hV] at sec ⊢
  obtain ⟨U, hU⟩ : ∃ U, U = t * (1 - w) ^ 2 := ⟨_, rfl⟩
  rw [← hU] at sec gτ τ1 ⊢
  have U0 : 0 ≤ U := by rw [hU]; exact mul_nonneg t0 (sq_nonneg _)
  have Ut : U ≤ t := by
    rw [hU]
    have : (1 - w) ^ 2 ≤ 1 := pow_le_one₀ (by linarith) (by linarith)
    have := mul_le_mul_of_nonneg_left this t0
    linarith
  have V0 : 0 ≤ V := by rw [hV]; exact mul_nonneg q0.le (by linarith)
  have C0' : 0 ≤ C := Ch0.trans hC
  have zz : 0 ≤ 1 - z := by linarith
  obtain ⟨T', hT'⟩ : ∃ T', T' = lam * (χ * w + (1 - z) * U) + (1 - lam) * t := ⟨_, rfl⟩
  rw [← hT'] at sec
  have l1' : 0 ≤ 1 - lam := by linarith
  have p0 : 0 ≤ χ * w + (1 - z) * U := add_nonneg (mul_nonneg χ0 w0) (mul_nonneg zz U0)
  have T0 : 0 ≤ T' := by rw [hT']; exact add_nonneg (mul_nonneg l0 p0) (mul_nonneg l1' t0)
  have Tτ : T' ≤ τ := by
    have h1 := mul_le_mul_of_nonneg_left τ1 l0
    have h2 := mul_le_mul_of_nonneg_left τt l1'
    linarith only [hT', h1, h2]
  have Tχ : T' ≤ χ := by
    have U1 : U ≤ χ := Ut.trans tχ
    have k1 : χ * w + (1 - z) * U ≤ χ := by
      have h1 : (1 - z) * U ≤ 1 * U := mul_le_mul_of_nonneg_right (by linarith) U0
      have h2 : U ≤ χ * (1 - w) := by
        have : (1 - w) ^ 2 ≤ 1 - w := by
          have := mul_nonneg w0 (sub_nonneg.2 w1); nlinarith only [this]
        have a1 := mul_le_mul_of_nonneg_left this t0
        have a2 := mul_le_mul_of_nonneg_right tχ (sub_nonneg.2 w1)
        rw [hU]; linarith only [a1, a2]
      linarith only [h1, h2]
    have h1 := mul_le_mul_of_nonneg_left k1 l0
    have h2 := mul_le_mul_of_nonneg_left tχ l1'
    linarith only [hT', h1, h2]
  have τ0 : 0 ≤ τ := t0.trans τt
  have qL0 : 0 ≤ qL := V0.trans VL
  have Φ0 : 0 ≤ B + C * (qL - M) := by
    have := mul_nonneg C0' qL0
    linarith only [this, BCM]
  have h1 := mul_le_mul_of_nonneg_left Tτ Φ0
  have h2 : Ch * U ≤ C * (g * τ) :=
    (mul_le_mul_of_nonneg_left gτ Ch0).trans (mul_le_mul_of_nonneg_right hC (U0.trans gτ))
  have h3 : (Bh + Ch * V) * T' ≤ (B + C * qL) * T' :=
    mul_le_mul_of_nonneg_right (add_le_add hB (mul_le_mul hC VL V0 C0')) T0
  have h4 : C * M * T' ≤ C * M * χ := mul_le_mul_of_nonneg_left Tχ (mul_nonneg C0' M0)
  have h5 : ξ * V ≤ ξ * qL := mul_le_mul_of_nonneg_left VL ξ0
  have sq := r6_sq (M := M) (q := q) (s := s) (d := d) (S := S) (φ := φ) (G := G / (a * q) - ξ - C * χ) q0 φ0 R
  have sS : s * S ≤ s * (0.79 * q) := mul_le_mul_of_nonneg_left S1 s0
  have h6 : A * T * w ≤ A * Xj * w := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hT A0) w0
  have h7 : C0 * H * (0.336 + 0.9 * w) * w ≤ C0 * (q * Xj) * (0.336 + 0.9 * w) * w :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hH C00) (by linarith)) w0
  have e : G * M / (a * q) = M * (G / (a * q)) := by ring
  rw [e]
  linarith only [h1, h2, h3, h4, h5, h6, h7, sq, sS, sec]

end
end Smol1
