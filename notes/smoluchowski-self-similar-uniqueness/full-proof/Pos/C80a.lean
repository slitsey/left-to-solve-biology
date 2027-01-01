import Pos.BothScalar
/-! Common point facts for C2 and C3, and C2 (PAPER.md 3248-3377). -/
open MeasureTheory Set Filter Topology Real Bio.smoluchowski_self_similar_uniqueness
namespace Smol1
noncomputable section

lemma c80_Ha_eq (a y : ℝ) : Hs a y = ∑' i : ℕ, hc a (i + 1) / (i + 1 + y) := rfl

lemma c80_Ha_nn {a y : ℝ} (a0 : 0 < a) (a1 : a < 1) (y0 : -0.5 ≤ y) : 0 ≤ Hs a y / a := by
  refine div_nonneg (tsum_nonneg fun i => div_nonneg (hc_pos a0 a1 _).le ?_) a0.le
  have i0 := i.cast_nonneg (α := ℝ)
  linarith

/-- chord between `0` and `0.5` -/
lemma c80_Ha_mid {a γ H0 H1 : ℝ} (a0 : 0 < a) (a1 : a < 1) (g0 : 0 ≤ γ) (g1 : γ ≤ 0.5)
    (h0 : Hs a 0 / a ≤ H0) (h1 : Hs a 0.50 / a ≤ H1) : Hs a γ / a ≤ H1 + (H0 - H1) * (1 - 2 * γ) := by
  have m0 : (0:ℝ) ∈ Ici (-0.5 : ℝ) := by rw [mem_Ici]; norm_num
  have m5 : (0.50:ℝ) ∈ Ici (-0.5 : ℝ) := by rw [mem_Ici]; norm_num
  have c := (Hs_convex a0 a1).2 m0 m5 (show 0 ≤ 1 - 2 * γ by linarith) (show 0 ≤ 2 * γ by linarith)
    (by ring)
  simp only [smul_eq_mul] at c
  rw [show (1 - 2 * γ) * 0 + 2 * γ * 0.50 = γ by ring] at c
  refine (div_le_div_of_nonneg_right c a0.le).trans ?_
  rw [add_div, mul_div_assoc, mul_div_assoc]
  have p := mul_le_mul_of_nonneg_left h0 (show 0 ≤ 1 - 2 * γ by linarith)
  have q := mul_le_mul_of_nonneg_left h1 (show 0 ≤ 2 * γ by linarith)
  linarith

/-- facts on `f = min 1 (F q^{b/a})`, `Q_*` -/
lemma c80_f {a b F q : ℝ} (b0 : 0 < b) (a0 : 0 < a) (F0 : 0 < F) (q0 : 0 < q) :
    0 < fQ a b F q ∧ fQ a b F q ≤ 1 ∧ fQ a b F q ≤ F * q ^ (b / a) ∧
    ((fQ a b F q < 1 ∧ q = F ^ (-(a / b)) * fQ a b F q ^ (a / b) ∧
        Qst a b F q = F ^ (-(a / b)) * exp (-(a / b * (1 - fQ a b F q)))) ∨
      (fQ a b F q = 1 ∧ Qst a b F q = q)) := by
  have p0 : 0 < a / b := div_pos a0 b0
  have e1 : b / a = (a / b)⁻¹ := by rw [inv_div]
  have x0 : 0 < F * q ^ (b / a) := mul_pos F0 (rpow_pos_of_pos q0 _)
  refine ⟨lt_min one_pos x0, min_le_left _ _, min_le_right _ _, ?_⟩
  have fp : (F * q ^ (b / a)) ^ (a / b) = F ^ (a / b) * q := by
    rw [mul_rpow F0.le (rpow_nonneg q0.le _), e1, rpow_inv_rpow q0.le p0.ne']
  have key : F ^ (-(a / b)) * (F * q ^ (b / a)) ^ (a / b) = q := by
    rw [fp, ← mul_assoc, ← rpow_add F0, neg_add_cancel, rpow_zero, one_mul]
  have qc0 : 0 < F ^ (-(a / b)) := rpow_pos_of_pos F0 _
  by_cases h : q < F ^ (-(a / b))
  · have f1 : F * q ^ (b / a) < 1 := by
      by_contra c
      have := le_mul_of_one_le_right qc0.le (one_le_rpow (not_lt.1 c) p0.le)
      rw [key] at this; linarith
    have e : fQ a b F q = F * q ^ (b / a) := min_eq_right f1.le
    refine Or.inl ⟨e ▸ f1, by rw [e, key], ?_⟩
    unfold Qst; rw [if_pos h, e]
  · have f1 : 1 ≤ F * q ^ (b / a) := by
      by_contra c
      have := mul_le_mul_of_nonneg_left (rpow_lt_one x0.le (not_le.1 c) p0).le qc0.le
      have l := rpow_lt_one x0.le (not_le.1 c) p0
      have := mul_lt_mul_of_pos_left l qc0
      rw [key, mul_one] at this; exact h this
    refine Or.inr ⟨min_eq_left f1, ?_⟩
    unfold Qst; rw [if_neg h]

lemma c80_exp_neg {x y : ℝ} (y0 : 0 < y) (h : y⁻¹ ≤ exp x) : exp (-x) ≤ y := by
  rw [exp_neg]; exact inv_le_of_inv_le₀ y0 h

lemma c80_exp_le {x y : ℝ} (x0 : 0 ≤ x) (h : y ≤ ∑ i ∈ Finset.range 9, x ^ i / i.factorial) : y ≤ exp x :=
  h.trans (sum_le_exp_of_nonneg x0 9)

/-! ## C2: the two squares -/
lemma c80_sq {V k z ρ : ℝ} (V0 : 0 < V) (k0 : 0 < k) (z0 : 0 < z) :
    (ρ * k - V * k / (k + z) - 2 * k * z / (k + z)) ^ 2 / (2 * (V * k / (k + z)))
      + (2 * k * z / (k + z) - V * z / (k + z) - ρ * z) ^ 2 / (2 * (V * z / (k + z)))
    = ((V + ρ * (z - k)) ^ 2 + 4 * k * z * (1 - ρ) ^ 2) / (2 * V) := by
  have s : k + z ≠ 0 := by positivity
  have := k0.ne'
  have := z0.ne'
  have := V0.ne'
  field_simp
  ring

/-- the box of C2 -/
def C2box (a b : ℝ) : Prop := 0 < b ∧ 2 / 3 ≤ a ∧ a ≤ 0.80 ∧ (a ≤ 0.70 → b ≤ a / 5) ∧ (0.70 < a → b ≤ 0.18) ∧
  (0.75 < a → b ≤ 0.14)

lemma c80_box {a b : ℝ} (h : C2box a b) : b ≤ 0.18 ∧ 0.52 ≤ a - b ∧ 35 / 9 * b ≤ a ∧ a + b < 1 ∧
    0.035 ≤ a - b - 1 / 2 + (1 - a) * 0.05 ∧ 0.047 ≤ a - b - 1 / 2 + (1 - a) * 0.09 ∧
    0.0575 ≤ a - b - 1 / 2 + (1 - a) / 8 ∧
    0 < 1.145 * (a / 2 - b) - 0.162 * (1.01 + 1.28 * (a - b - 1 / 2) - 2 * b) - 0.0573 := by
  obtain ⟨b0, l, u, h1, h2, h3⟩ := h
  rcases le_or_gt a 0.70 with c | c
  · have := h1 c
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> linarith only [this, l, c, b0]
  have B := h2 c
  rcases le_or_gt a 0.75 with c' | c'
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> linarith only [B, c, c', b0]
  have B' := h3 c'
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> linarith only [B', c', u, b0]

lemma c80_qc {p : ℝ} (p1 : 35 / 9 ≤ p) : (1.6:ℝ) ^ (-p) ≤ 0.162 := by
  refine (rpow_le_rpow_of_exponent_le (by norm_num) (neg_le_neg p1)).trans ?_
  refine le_of_pow_le_pow_left₀ (show 9 ≠ 0 by norm_num) (by norm_num) ?_
  rw [← rpow_natCast, ← rpow_mul (by norm_num), show -(35 / 9 : ℝ) * ((9:ℕ):ℝ) = -((35:ℕ):ℝ) by norm_num,
    rpow_neg (by norm_num), rpow_natCast]
  norm_num

/-- (4), the modified part -/
lemma c80_low {D n f q Q p K qc b a : ℝ} (e1 : D = a - b - 1 / 2) (e2 : n = 1 - a) (box : C2box a b)
    (f0 : 0 < f) (f1 : f < 1) (p1 : 35 / 9 ≤ p) (qc0 : 0 < qc) (qc1 : qc ≤ 0.162) (eq : q = qc * f ^ p)
    (eQ : Q = qc * exp (-(p * (1 - f)))) (q0 : 0 < q) (d3 : Q - q ≤ qc / (3 * p))
    (K0 : 0 ≤ K) (K1 : K ≤ 1.01 + 1.28 * D - 2 * b) :
    q * (K + 0.67 * (1 - f)) + 4.12 * (Q - q) < 1.145 * (D + n * f / 2) := by
  obtain ⟨b18, d52, -, -, D1, D2, D3, E1⟩ := c80_box box
  have D30 : D ≤ 0.30 := by linarith only [e1, box.2.2.1, box.1]
  have b0 := box.1
  have n0 : 0 < n := by linarith only [e2, box.2.2.1]
  have qf : q ≤ 0.162 * f ^ 3 := by
    rw [eq]
    refine mul_le_mul qc1 ?_ (rpow_nonneg f0.le _) (by norm_num)
    have := rpow_le_rpow_of_exponent_ge f0 f1.le (show ((3:ℕ):ℝ) ≤ p by norm_num; linarith only [p1])
    rwa [rpow_natCast] at this
  have K2 : K + 0.67 * (1 - f) ≤ 2.064 := by linarith only [K1, D30, b0, f0]
  have KK : 0 ≤ K + 0.67 * (1 - f) := by linarith only [K0, f1]
  have Qx : ∀ x y : ℝ, f ≤ x → 0 < y → y⁻¹ ≤ exp (35 / 9 * (1 - x)) → x ≤ 1 → Q ≤ 0.162 * y := by
    intro x y fx y0 hy x1
    rw [eQ]
    refine mul_le_mul qc1 ?_ (exp_pos _).le (by norm_num)
    refine le_trans (exp_le_exp.2 (neg_le_neg ?_)) (c80_exp_neg y0 hy)
    exact mul_le_mul p1 (by linarith only [fx]) (by linarith only [x1]) (by linarith only [p1])
  have small : ∀ x y : ℝ, f ≤ x → 0 < y → y⁻¹ ≤ exp (35 / 9 * (1 - x)) → x ≤ 1 →
      q * (K + 0.67 * (1 - f)) + 4.12 * (Q - q) ≤ 0.162 * x ^ 3 * 2.064 + 4.12 * (0.162 * y) := by
    intro x y fx y0 hy x1
    have h1 : q ≤ 0.162 * x ^ 3 := qf.trans (by gcongr)
    have h2 := mul_le_mul h1 K2 KK (q0.le.trans h1)
    linarith only [h2, Qx x y fx y0 hy x1, q0]
  rcases le_or_gt f 0.1 with c | c
  · have h := small 0.1 0.031 c (by norm_num)
      (c80_exp_le (by norm_num) (by simp only [Finset.sum_range_succ, Finset.sum_range_zero]; norm_num [Nat.factorial]))
      (by norm_num)
    have : 0 ≤ n * f := mul_nonneg n0.le f0.le
    have D02 : 0.02 ≤ D := by linarith only [e1, d52]
    refine lt_of_le_of_lt h (lt_of_lt_of_le (b := 1.145 * 0.02) (by norm_num) (by linarith only [this, D02]))
  rcases le_or_gt f 0.18 with c' | c'
  · have h := small 0.18 0.0420 c' (by norm_num)
      (c80_exp_le (by norm_num) (by simp only [Finset.sum_range_succ, Finset.sum_range_zero]; norm_num [Nat.factorial]))
      (by norm_num)
    have := mul_le_mul_of_nonneg_left c.le n0.le
    refine lt_of_le_of_lt h (lt_of_lt_of_le (b := 1.145 * 0.035) (by norm_num) (by linarith only [this, D1, e1, e2]))
  rcases le_or_gt f 0.25 with c'' | c''
  · have h := small 0.25 0.055 c'' (by norm_num)
      (c80_exp_le (by norm_num) (by simp only [Finset.sum_range_succ, Finset.sum_range_zero]; norm_num [Nat.factorial]))
      (by norm_num)
    have := mul_le_mul_of_nonneg_left c'.le n0.le
    refine lt_of_le_of_lt h (lt_of_lt_of_le (b := 1.145 * 0.047) (by norm_num) (by linarith only [this, D2, e1, e2]))
  have p0 : 0 < p := by linarith only [p1]
  have dq : Q - q ≤ 0.0139 := by
    refine d3.trans ?_
    rw [div_le_iff₀ (by positivity)]
    linarith only [p1, qc1]
  obtain ⟨c0, hc0⟩ : ∃ x, x = 1.01 + 1.28 * D - 2 * b + 0.67 := ⟨_, rfl⟩
  have cl : 1.3 ≤ c0 := by linarith only [hc0, e1, d52, b18]
  have cu : c0 ≤ 2.064 := by linarith only [hc0, D30, b0]
  have h1 : q * (K + 0.67 * (1 - f)) ≤ 0.162 * f ^ 3 * (c0 - 0.67 * f) := by
    refine mul_le_mul qf (by linarith only [K1, hc0]) KK (by positivity)
  have chord : f ^ 3 * (c0 - 0.67 * f) ≤ (1 - f) / 0.75 * ((1 / 64) * (c0 - 0.1675))
      + (f - 0.25) / 0.75 * (c0 - 0.67) := by
    have u : 0 ≤ (f - 0.25) * (1 - f) := mul_nonneg (by linarith only [c'']) (by linarith only [f1])
    have Q0 : 0 ≤ c0 * (f + 1.25) - 0.67 * (f ^ 2 + 1.25 * f + 1.3125) := by
      have := mul_le_mul_of_nonneg_right cl (show 0 ≤ f + 1.25 by linarith only [f0])
      have f2 : f ^ 2 ≤ f := by
        rw [sq]; exact mul_le_of_le_one_right f0.le f1.le
      linarith only [this, f2, f0, f1]
    have e : (1 - f) / 0.75 * ((1 / 64) * (c0 - 0.1675)) + (f - 0.25) / 0.75 * (c0 - 0.67) - f ^ 3 * (c0 - 0.67 * f)
        = (f - 0.25) * (1 - f) * (c0 * (f + 1.25) - 0.67 * (f ^ 2 + 1.25 * f + 1.3125)) := by ring
    have := mul_nonneg u Q0
    linarith only [this, e]
  have g0 : 0.162 * ((1 / 64) * (c0 - 0.1675)) + 0.0573 < 1.145 * (D + n / 8) := by
    linarith only [cu, D3, e1, e2]
  have g1 : 0.162 * (c0 - 0.67) + 0.0573 < 1.145 * (D + n / 2) := by
    linarith only [E1, hc0, e1, e2]
  obtain ⟨l, hl⟩ : ∃ x, x = (f - 0.25) / 0.75 := ⟨_, rfl⟩
  have l0 : 0 < l := by rw [hl]; exact div_pos (by linarith only [c'']) (by norm_num)
  have l1 : l < 1 := by rw [hl, div_lt_one (by norm_num)]; linarith only [f1]
  have el : (1 - f) / 0.75 = 1 - l := by rw [hl]; ring
  have ef : f = 0.25 + 0.75 * l := by rw [hl]; ring
  rw [el, ← hl] at chord
  have m0 := mul_lt_mul_of_pos_left g0 (show 0 < 1 - l by linarith only [l1])
  have m1 := mul_lt_mul_of_pos_left g1 l0
  have er : (1 - l) * (1.145 * (D + n / 8)) + l * (1.145 * (D + n / 2)) = 1.145 * (D + n * f / 2) := by
    rw [ef]; ring
  linarith only [h1, chord, m0, m1, er, dq]

/-- `q ≤ .409 (.90 + w)` -/
lemma c80_wmin {a b P q u w M : ℝ} (pt : Pt a b P q u w M) (l : 2 / 3 ≤ a) (h : a ≤ 0.80) :
    q ≤ 0.409 * (0.90 + w) := by
  have T := q_table pt
  have w0 := pt.adm.w0
  have key : ∀ Z m C : ℝ, 0 ≤ Z → 0.2 ≤ m → m ≤ 1 - a → Z ≤ C * (1 + m * 0.19314) →
      q ≤ Z * (w / (1 - a)) ^ (1 - a) * exp (1 - a - w) → w ≤ 0.2 → q ≤ C * (1 - m / 2 + w) := by
    intro Z m C Z0 m2 mn hC hq w2
    have m0 : 0 < m := by linarith only [m2]
    have wm : w ≤ m := w2.trans m2
    have h1 := hq.trans (le_of_eq (mul_assoc _ _ _))
    have h2 := h1.trans (mul_le_mul_of_nonneg_left (W_mono w0 wm mn) Z0)
    have m1 : m ≤ 1 := by linarith only [mn, l]
    have h3 : (w / m) ^ m ≤ (1 / 2) ^ m * (1 + m * (2 * w / m - 1)) := by
      have e : w / m = (1 / 2) * (2 * w / m) := by ring
      have s : -1 ≤ 2 * w / m - 1 := by
        have : 0 ≤ 2 * w / m := by positivity
        linarith only [this]
      have B := rpow_one_add_le_one_add_mul_self s m0.le m1
      rw [show 1 + (2 * w / m - 1) = 2 * w / m by ring] at B
      rw [e, mul_rpow (by norm_num) (by positivity)]
      exact mul_le_mul_of_nonneg_left B (by positivity)
    have e3 : 1 + m * (2 * w / m - 1) = 1 - m + 2 * w := by field_simp; ring
    rw [e3] at h3
    obtain ⟨s, hs⟩ : ∃ s, s = w - m / 2 := ⟨_, rfl⟩
    have X : 0 ≤ 1 - m + 2 * w := by linarith only [m1, w0]
    have h4 : (1 / 2 : ℝ) ^ m * exp (m - w) * (1 + 0.19314 * m) ≤ exp (-s) := by
      have l2 := Real.log_two_gt_d9
      have e : (1 / 2 : ℝ) ^ m = exp (-(log 2 * m)) := by
        rw [rpow_def_of_pos (by norm_num), one_div, log_inv]; congr 1; ring
      have a1 : 1 + 0.19314 * m ≤ exp ((log 2 - 1 / 2) * m) := by
        refine le_trans ?_ (add_one_le_exp _)
        have := mul_le_mul_of_nonneg_right (show 0.19314 ≤ log 2 - 1 / 2 by linarith only [l2]) m0.le
        linarith only [this]
      refine (mul_le_mul_of_nonneg_left a1 (by positivity)).trans (le_of_eq ?_)
      rw [e, ← exp_add, ← exp_add, hs]; congr 1; ring
    have h5 : exp (-s) * (1 + 2 * s) ≤ 1 + s := by
      rw [exp_neg, inv_mul_le_iff₀ (exp_pos _)]
      have s1 : 0 ≤ 1 + s := by linarith only [hs, w0, m1]
      have := mul_le_mul_of_nonneg_right (add_one_le_exp s) s1
      nlinarith only [this, sq_nonneg s]
    have es : 1 + 2 * s = 1 - m + 2 * w := by rw [hs]; ring
    have h6 : (w / m) ^ m * exp (m - w) * (1 + 0.19314 * m) ≤ 1 + s := by
      have p := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h3 (exp_pos (m - w)).le)
        (show 0 ≤ 1 + 0.19314 * m by linarith only [m0])
      have q := mul_le_mul_of_nonneg_right h4 X
      rw [← es] at q p
      linarith only [p, q, h5]
    have C0 : 0 ≤ C := by
      by_contra c
      have := mul_neg_of_neg_of_pos (not_le.1 c) (show 0 < 1 + m * 0.19314 by linarith only [m0])
      linarith only [this, hC, Z0, h2, pt.adm.Q0, show Z = 0 by linarith only [this, hC, Z0]]
    have h7 := mul_le_mul_of_nonneg_right hC (show 0 ≤ (w / m) ^ m * exp (m - w) by positivity)
    have h8 := mul_le_mul_of_nonneg_left h6 C0
    have es' : 1 + s = 1 - m / 2 + w := by rw [hs]; ring
    rw [← es']
    linarith only [h2, h7, h8]
  rcases le_or_gt w 0.2 with c | c
  · rcases le_or_gt a 0.70 with d | d
    · have := key 0.439 0.3 0.415 (by norm_num) (by norm_num) (by linarith only [d]) (by norm_num) (T.1 l d).2 c
      norm_num at this ⊢; linarith only [this, c, w0]
    rcases le_or_gt a 0.75 with d' | d'
    · have := key 0.434 0.25 0.415 (by norm_num) (by norm_num) (by linarith only [d']) (by norm_num) (T.2.1 d.le d').2 c
      norm_num at this ⊢; linarith only [this, c, w0]
    have := key 0.424 0.2 0.409 (by norm_num) (by norm_num) (by linarith only [h]) (by norm_num)
      (T.2.2.1 d'.le (by linarith only [h])).2 c
    norm_num at this ⊢; linarith only [this, c, w0]
  have : q ≤ 0.439 := by
    rcases le_or_gt a 0.70 with d | d
    · exact (T.1 l d).1
    rcases le_or_gt a 0.75 with d' | d'
    · exact (T.2.1 d.le d').1.trans (by norm_num)
    exact (T.2.2.1 d'.le (by linarith only [h])).1.trans (by norm_num)
  linarith only [this, c]

/-- the two polynomial comparisons of (5), in cleared form -/
lemma c80_K {a b q wm L : ℝ} (b0 : 0 ≤ b) (b1 : b ≤ 0.18) (a0 : 2 / 3 ≤ a)
    (h : (0.124 ≤ 0.16 - 0.2 * b) → (a * (0.16 - 0.2 * b) + (a ^ 2 - a ^ 3 - b * (1 + a - a ^ 2))) ^ 2
      < 2 * (0.16 - 0.2 * b) * a * (a * (1.145 * (a / 2 - b + (0.5 - 2.15 * b) * wm) / q) - (a ^ 2 + a - 1)
          - a * (L * (a - b - 1 / 2))))
    (q0 : 0 < q) :
    q * ((1 - (1 / a - a)) + L * (a - b - 1 / 2)
        + ((0.16 - 0.2 * b) + ((a - b) * (1 - a ^ 2) / a - (1 - (a - b)))) ^ 2 / (2 * (0.16 - 0.2 * b)))
      < 1.145 * (a / 2 - b + (0.5 - 2.15 * b) * wm) := by
  have ap : 0 < a := by linarith only [a0]
  have V0 : 0 < 0.16 - 0.2 * b := by linarith only [b1]
  have h' := h (by linarith only [b1])
  obtain ⟨V, hV⟩ : ∃ x, x = 0.16 - 0.2 * b := ⟨_, rfl⟩
  obtain ⟨R, hR⟩ : ∃ x, x = 1.145 * (a / 2 - b + (0.5 - 2.15 * b) * wm) := ⟨_, rfl⟩
  rw [← hV] at h' V0 ⊢
  rw [← hR] at h' ⊢
  have eJ : (a - b) * (1 - a ^ 2) / a - (1 - (a - b)) = (a ^ 2 - a ^ 3 - b * (1 + a - a ^ 2)) / a := by
    field_simp; ring
  have et : 1 - (1 / a - a) = (a ^ 2 + a - 1) / a := by field_simp; ring
  rw [eJ, et, mul_comm, ← lt_div_iff₀ q0]
  have e : (a ^ 2 + a - 1) / a + L * (a - b - 1 / 2)
      + (V + (a ^ 2 - a ^ 3 - b * (1 + a - a ^ 2)) / a) ^ 2 / (2 * V)
      = R / q - (2 * V * a * (a * (R / q) - (a ^ 2 + a - 1) - a * (L * (a - b - 1 / 2)))
          - (a * V + (a ^ 2 - a ^ 3 - b * (1 + a - a ^ 2))) ^ 2) / (2 * V * a ^ 2) := by
    have := V0.ne'
    have := ap.ne'
    have := q0.ne'
    field_simp
    ring
  rw [e, sub_lt_self_iff]
  exact div_pos (sub_pos.2 h') (by positivity)

/-- (5) at both ends of the `q` interval -/
lemma c80_ends {a b L qm : ℝ} (box : C2box a b) (hL : L = min 1.28 (1.20 + 1.60 * (0.80 - a)))
    (hq : (a ≤ 0.75 ∧ qm = 0.439) ∨ (0.75 < a ∧ qm = 0.424)) :
    let K := (1 - (1 / a - a)) + L * (a - b - 1 / 2)
        + ((0.16 - 0.2 * b) + ((a - b) * (1 - a ^ 2) / a - (1 - (a - b)))) ^ 2 / (2 * (0.16 - 0.2 * b))
    0.3681 * K < 1.145 * (a / 2 - b) ∧ qm * K < 1.145 * (a / 2 - b + (0.5 - 2.15 * b) * (qm / 0.409 - 0.9)) := by
  intro K
  have b18 := (c80_box box).1
  obtain ⟨b0, l, u, h1, h2, h3⟩ := box
  have first : 0.3681 * K < 1.145 * (a / 2 - b + (0.5 - 2.15 * b) * 0) := by
    refine c80_K b0.le b18 l (fun _ => ?_) (by norm_num)
    rcases le_or_gt a 0.75 with c | c
    · have e : L = 1.28 := by rw [hL]; exact min_eq_left (by linarith only [c])
      rw [e]
      have s0 : 0 ≤ a - 2 / 3 := by linarith only [l]
      have r0 : 0 ≤ 0.75 - a := by linarith only [c]
      have v0 : 0 ≤ 0.18 - b := by linarith only [b18]
      norm_num only at s0 r0 v0 ⊢
      linarith only [mul_nonneg (mul_nonneg (pow_nonneg s0 0) (pow_nonneg r0 6)) (mul_nonneg (pow_nonneg b0.le 0) (pow_nonneg v0 2)),
        mul_nonneg (mul_nonneg (pow_nonneg s0 0) (pow_nonneg r0 6)) (mul_nonneg (pow_nonneg b0.le 1) (pow_nonneg v0 1)),
        mul_nonneg (mul_nonneg (pow_nonneg s0 0) (pow_nonneg r0 6)) (mul_nonneg (pow_nonneg b0.le 2) (pow_nonneg v0 0)),
        mul_nonneg (mul_nonneg (pow_nonneg s0 1) (pow_nonneg r0 5)) (mul_nonneg (pow_nonneg b0.le 0) (pow_nonneg v0 2)),
        mul_nonneg (mul_nonneg (pow_nonneg s0 1) (pow_nonneg r0 5)) (mul_nonneg (pow_nonneg b0.le 1) (pow_nonneg v0 1)),
        mul_nonneg (mul_nonneg (pow_nonneg s0 1) (pow_nonneg r0 5)) (mul_nonneg (pow_nonneg b0.le 2) (pow_nonneg v0 0)),
        mul_nonneg (mul_nonneg (pow_nonneg s0 2) (pow_nonneg r0 4)) (mul_nonneg (pow_nonneg b0.le 0) (pow_nonneg v0 2)),
        mul_nonneg (mul_nonneg (pow_nonneg s0 2) (pow_nonneg r0 4)) (mul_nonneg (pow_nonneg b0.le 1) (pow_nonneg v0 1)),
        mul_nonneg (mul_nonneg (pow_nonneg s0 2) (pow_nonneg r0 4)) (mul_nonneg (pow_nonneg b0.le 2) (pow_nonneg v0 0)),
        mul_nonneg (mul_nonneg (pow_nonneg s0 3) (pow_nonneg r0 3)) (mul_nonneg (pow_nonneg b0.le 0) (pow_nonneg v0 2)),
        mul_nonneg (mul_nonneg (pow_nonneg s0 3) (pow_nonneg r0 3)) (mul_nonneg (pow_nonneg b0.le 1) (pow_nonneg v0 1)),
        mul_nonneg (mul_nonneg (pow_nonneg s0 3) (pow_nonneg r0 3)) (mul_nonneg (pow_nonneg b0.le 2) (pow_nonneg v0 0)),
        mul_nonneg (mul_nonneg (pow_nonneg s0 4) (pow_nonneg r0 2)) (mul_nonneg (pow_nonneg b0.le 0) (pow_nonneg v0 2)),
        mul_nonneg (mul_nonneg (pow_nonneg s0 4) (pow_nonneg r0 2)) (mul_nonneg (pow_nonneg b0.le 1) (pow_nonneg v0 1)),
        mul_nonneg (mul_nonneg (pow_nonneg s0 4) (pow_nonneg r0 2)) (mul_nonneg (pow_nonneg b0.le 2) (pow_nonneg v0 0)),
        mul_nonneg (mul_nonneg (pow_nonneg s0 5) (pow_nonneg r0 1)) (mul_nonneg (pow_nonneg b0.le 0) (pow_nonneg v0 2)),
        mul_nonneg (mul_nonneg (pow_nonneg s0 5) (pow_nonneg r0 1)) (mul_nonneg (pow_nonneg b0.le 1) (pow_nonneg v0 1)),
        mul_nonneg (mul_nonneg (pow_nonneg s0 5) (pow_nonneg r0 1)) (mul_nonneg (pow_nonneg b0.le 2) (pow_nonneg v0 0)),
        mul_nonneg (mul_nonneg (pow_nonneg s0 6) (pow_nonneg r0 0)) (mul_nonneg (pow_nonneg b0.le 0) (pow_nonneg v0 2)),
        mul_nonneg (mul_nonneg (pow_nonneg s0 6) (pow_nonneg r0 0)) (mul_nonneg (pow_nonneg b0.le 1) (pow_nonneg v0 1)),
        mul_nonneg (mul_nonneg (pow_nonneg s0 6) (pow_nonneg r0 0)) (mul_nonneg (pow_nonneg b0.le 2) (pow_nonneg v0 0))]
    · have e : L = 1.20 + 1.60 * (0.80 - a) := by rw [hL]; exact min_eq_right (by linarith only [c])
      rw [e]
      have b14 := h3 c
      have s0 : 0 ≤ a - 0.75 := by linarith only [c]
      have r0 : 0 ≤ 0.80 - a := by linarith only [u]
      have v0 : 0 ≤ 0.14 - b := by linarith only [b14]
      norm_num only at s0 r0 v0 ⊢
      linarith only [mul_nonneg (mul_nonneg (pow_nonneg s0 0) (pow_nonneg r0 6)) (mul_nonneg (pow_nonneg b0.le 0) (pow_nonneg v0 2)),
        mul_nonneg (mul_nonneg (pow_nonneg s0 0) (pow_nonneg r0 6)) (mul_nonneg (pow_nonneg b0.le 1) (pow_nonneg v0 1)),
        mul_nonneg (mul_nonneg (pow_nonneg s0 0) (pow_nonneg r0 6)) (mul_nonneg (pow_nonneg b0.le 2) (pow_nonneg v0 0)),
        mul_nonneg (mul_nonneg (pow_nonneg s0 1) (pow_nonneg r0 5)) (mul_nonneg (pow_nonneg b0.le 0) (pow_nonneg v0 2)),
        mul_nonneg (mul_nonneg (pow_nonneg s0 1) (pow_nonneg r0 5)) (mul_nonneg (pow_nonneg b0.le 1) (pow_nonneg v0 1)),
        mul_nonneg (mul_nonneg (pow_nonneg s0 1) (pow_nonneg r0 5)) (mul_nonneg (pow_nonneg b0.le 2) (pow_nonneg v0 0)),
        mul_nonneg (mul_nonneg (pow_nonneg s0 2) (pow_nonneg r0 4)) (mul_nonneg (pow_nonneg b0.le 0) (pow_nonneg v0 2)),
        mul_nonneg (mul_nonneg (pow_nonneg s0 2) (pow_nonneg r0 4)) (mul_nonneg (pow_nonneg b0.le 1) (pow_nonneg v0 1)),
        mul_nonneg (mul_nonneg (pow_nonneg s0 2) (pow_nonneg r0 4)) (mul_nonneg (pow_nonneg b0.le 2) (pow_nonneg v0 0)),
        mul_nonneg (mul_nonneg (pow_nonneg s0 3) (pow_nonneg r0 3)) (mul_nonneg (pow_nonneg b0.le 0) (pow_nonneg v0 2)),
        mul_nonneg (mul_nonneg (pow_nonneg s0 3) (pow_nonneg r0 3)) (mul_nonneg (pow_nonneg b0.le 1) (pow_nonneg v0 1)),
        mul_nonneg (mul_nonneg (pow_nonneg s0 3) (pow_nonneg r0 3)) (mul_nonneg (pow_nonneg b0.le 2) (pow_nonneg v0 0)),
        mul_nonneg (mul_nonneg (pow_nonneg s0 4) (pow_nonneg r0 2)) (mul_nonneg (pow_nonneg b0.le 0) (pow_nonneg v0 2)),
        mul_nonneg (mul_nonneg (pow_nonneg s0 4) (pow_nonneg r0 2)) (mul_nonneg (pow_nonneg b0.le 1) (pow_nonneg v0 1)),
        mul_nonneg (mul_nonneg (pow_nonneg s0 4) (pow_nonneg r0 2)) (mul_nonneg (pow_nonneg b0.le 2) (pow_nonneg v0 0)),
        mul_nonneg (mul_nonneg (pow_nonneg s0 5) (pow_nonneg r0 1)) (mul_nonneg (pow_nonneg b0.le 0) (pow_nonneg v0 2)),
        mul_nonneg (mul_nonneg (pow_nonneg s0 5) (pow_nonneg r0 1)) (mul_nonneg (pow_nonneg b0.le 1) (pow_nonneg v0 1)),
        mul_nonneg (mul_nonneg (pow_nonneg s0 5) (pow_nonneg r0 1)) (mul_nonneg (pow_nonneg b0.le 2) (pow_nonneg v0 0)),
        mul_nonneg (mul_nonneg (pow_nonneg s0 6) (pow_nonneg r0 0)) (mul_nonneg (pow_nonneg b0.le 0) (pow_nonneg v0 2)),
        mul_nonneg (mul_nonneg (pow_nonneg s0 6) (pow_nonneg r0 0)) (mul_nonneg (pow_nonneg b0.le 1) (pow_nonneg v0 1)),
        mul_nonneg (mul_nonneg (pow_nonneg s0 6) (pow_nonneg r0 0)) (mul_nonneg (pow_nonneg b0.le 2) (pow_nonneg v0 0))]
  refine ⟨by linarith only [first], ?_⟩
  rcases hq with ⟨c, e1⟩ | ⟨c, e1⟩
  · have e : L = 1.28 := by rw [hL]; exact min_eq_left (by linarith only [c])
    refine c80_K b0.le b18 l (fun _ => ?_) (by rw [e1]; norm_num)
    rw [e, e1]
    have s0 : 0 ≤ a - 2 / 3 := by linarith only [l]
    have r0 : 0 ≤ 0.75 - a := by linarith only [c]
    have v0 : 0 ≤ 0.18 - b := by linarith only [b18]
    norm_num only at s0 r0 v0 ⊢
    linarith only [mul_nonneg (mul_nonneg (pow_nonneg s0 0) (pow_nonneg r0 6)) (mul_nonneg (pow_nonneg b0.le 0) (pow_nonneg v0 2)),
      mul_nonneg (mul_nonneg (pow_nonneg s0 0) (pow_nonneg r0 6)) (mul_nonneg (pow_nonneg b0.le 1) (pow_nonneg v0 1)),
      mul_nonneg (mul_nonneg (pow_nonneg s0 0) (pow_nonneg r0 6)) (mul_nonneg (pow_nonneg b0.le 2) (pow_nonneg v0 0)),
      mul_nonneg (mul_nonneg (pow_nonneg s0 1) (pow_nonneg r0 5)) (mul_nonneg (pow_nonneg b0.le 0) (pow_nonneg v0 2)),
      mul_nonneg (mul_nonneg (pow_nonneg s0 1) (pow_nonneg r0 5)) (mul_nonneg (pow_nonneg b0.le 1) (pow_nonneg v0 1)),
      mul_nonneg (mul_nonneg (pow_nonneg s0 1) (pow_nonneg r0 5)) (mul_nonneg (pow_nonneg b0.le 2) (pow_nonneg v0 0)),
      mul_nonneg (mul_nonneg (pow_nonneg s0 2) (pow_nonneg r0 4)) (mul_nonneg (pow_nonneg b0.le 0) (pow_nonneg v0 2)),
      mul_nonneg (mul_nonneg (pow_nonneg s0 2) (pow_nonneg r0 4)) (mul_nonneg (pow_nonneg b0.le 1) (pow_nonneg v0 1)),
      mul_nonneg (mul_nonneg (pow_nonneg s0 2) (pow_nonneg r0 4)) (mul_nonneg (pow_nonneg b0.le 2) (pow_nonneg v0 0)),
      mul_nonneg (mul_nonneg (pow_nonneg s0 3) (pow_nonneg r0 3)) (mul_nonneg (pow_nonneg b0.le 0) (pow_nonneg v0 2)),
      mul_nonneg (mul_nonneg (pow_nonneg s0 3) (pow_nonneg r0 3)) (mul_nonneg (pow_nonneg b0.le 1) (pow_nonneg v0 1)),
      mul_nonneg (mul_nonneg (pow_nonneg s0 3) (pow_nonneg r0 3)) (mul_nonneg (pow_nonneg b0.le 2) (pow_nonneg v0 0)),
      mul_nonneg (mul_nonneg (pow_nonneg s0 4) (pow_nonneg r0 2)) (mul_nonneg (pow_nonneg b0.le 0) (pow_nonneg v0 2)),
      mul_nonneg (mul_nonneg (pow_nonneg s0 4) (pow_nonneg r0 2)) (mul_nonneg (pow_nonneg b0.le 1) (pow_nonneg v0 1)),
      mul_nonneg (mul_nonneg (pow_nonneg s0 4) (pow_nonneg r0 2)) (mul_nonneg (pow_nonneg b0.le 2) (pow_nonneg v0 0)),
      mul_nonneg (mul_nonneg (pow_nonneg s0 5) (pow_nonneg r0 1)) (mul_nonneg (pow_nonneg b0.le 0) (pow_nonneg v0 2)),
      mul_nonneg (mul_nonneg (pow_nonneg s0 5) (pow_nonneg r0 1)) (mul_nonneg (pow_nonneg b0.le 1) (pow_nonneg v0 1)),
      mul_nonneg (mul_nonneg (pow_nonneg s0 5) (pow_nonneg r0 1)) (mul_nonneg (pow_nonneg b0.le 2) (pow_nonneg v0 0)),
      mul_nonneg (mul_nonneg (pow_nonneg s0 6) (pow_nonneg r0 0)) (mul_nonneg (pow_nonneg b0.le 0) (pow_nonneg v0 2)),
      mul_nonneg (mul_nonneg (pow_nonneg s0 6) (pow_nonneg r0 0)) (mul_nonneg (pow_nonneg b0.le 1) (pow_nonneg v0 1)),
      mul_nonneg (mul_nonneg (pow_nonneg s0 6) (pow_nonneg r0 0)) (mul_nonneg (pow_nonneg b0.le 2) (pow_nonneg v0 0))]
  · have e : L = 1.20 + 1.60 * (0.80 - a) := by rw [hL]; exact min_eq_right (by linarith only [c])
    refine c80_K b0.le b18 l (fun _ => ?_) (by rw [e1]; norm_num)
    rw [e, e1]
    have b14 := h3 c
    have s0 : 0 ≤ a - 0.75 := by linarith only [c]
    have r0 : 0 ≤ 0.80 - a := by linarith only [u]
    have v0 : 0 ≤ 0.14 - b := by linarith only [b14]
    norm_num only at s0 r0 v0 ⊢
    linarith only [mul_nonneg (mul_nonneg (pow_nonneg s0 0) (pow_nonneg r0 6)) (mul_nonneg (pow_nonneg b0.le 0) (pow_nonneg v0 2)),
      mul_nonneg (mul_nonneg (pow_nonneg s0 0) (pow_nonneg r0 6)) (mul_nonneg (pow_nonneg b0.le 1) (pow_nonneg v0 1)),
      mul_nonneg (mul_nonneg (pow_nonneg s0 0) (pow_nonneg r0 6)) (mul_nonneg (pow_nonneg b0.le 2) (pow_nonneg v0 0)),
      mul_nonneg (mul_nonneg (pow_nonneg s0 1) (pow_nonneg r0 5)) (mul_nonneg (pow_nonneg b0.le 0) (pow_nonneg v0 2)),
      mul_nonneg (mul_nonneg (pow_nonneg s0 1) (pow_nonneg r0 5)) (mul_nonneg (pow_nonneg b0.le 1) (pow_nonneg v0 1)),
      mul_nonneg (mul_nonneg (pow_nonneg s0 1) (pow_nonneg r0 5)) (mul_nonneg (pow_nonneg b0.le 2) (pow_nonneg v0 0)),
      mul_nonneg (mul_nonneg (pow_nonneg s0 2) (pow_nonneg r0 4)) (mul_nonneg (pow_nonneg b0.le 0) (pow_nonneg v0 2)),
      mul_nonneg (mul_nonneg (pow_nonneg s0 2) (pow_nonneg r0 4)) (mul_nonneg (pow_nonneg b0.le 1) (pow_nonneg v0 1)),
      mul_nonneg (mul_nonneg (pow_nonneg s0 2) (pow_nonneg r0 4)) (mul_nonneg (pow_nonneg b0.le 2) (pow_nonneg v0 0)),
      mul_nonneg (mul_nonneg (pow_nonneg s0 3) (pow_nonneg r0 3)) (mul_nonneg (pow_nonneg b0.le 0) (pow_nonneg v0 2)),
      mul_nonneg (mul_nonneg (pow_nonneg s0 3) (pow_nonneg r0 3)) (mul_nonneg (pow_nonneg b0.le 1) (pow_nonneg v0 1)),
      mul_nonneg (mul_nonneg (pow_nonneg s0 3) (pow_nonneg r0 3)) (mul_nonneg (pow_nonneg b0.le 2) (pow_nonneg v0 0)),
      mul_nonneg (mul_nonneg (pow_nonneg s0 4) (pow_nonneg r0 2)) (mul_nonneg (pow_nonneg b0.le 0) (pow_nonneg v0 2)),
      mul_nonneg (mul_nonneg (pow_nonneg s0 4) (pow_nonneg r0 2)) (mul_nonneg (pow_nonneg b0.le 1) (pow_nonneg v0 1)),
      mul_nonneg (mul_nonneg (pow_nonneg s0 4) (pow_nonneg r0 2)) (mul_nonneg (pow_nonneg b0.le 2) (pow_nonneg v0 0)),
      mul_nonneg (mul_nonneg (pow_nonneg s0 5) (pow_nonneg r0 1)) (mul_nonneg (pow_nonneg b0.le 0) (pow_nonneg v0 2)),
      mul_nonneg (mul_nonneg (pow_nonneg s0 5) (pow_nonneg r0 1)) (mul_nonneg (pow_nonneg b0.le 1) (pow_nonneg v0 1)),
      mul_nonneg (mul_nonneg (pow_nonneg s0 5) (pow_nonneg r0 1)) (mul_nonneg (pow_nonneg b0.le 2) (pow_nonneg v0 0)),
      mul_nonneg (mul_nonneg (pow_nonneg s0 6) (pow_nonneg r0 0)) (mul_nonneg (pow_nonneg b0.le 0) (pow_nonneg v0 2)),
      mul_nonneg (mul_nonneg (pow_nonneg s0 6) (pow_nonneg r0 0)) (mul_nonneg (pow_nonneg b0.le 1) (pow_nonneg v0 1)),
      mul_nonneg (mul_nonneg (pow_nonneg s0 6) (pow_nonneg r0 0)) (mul_nonneg (pow_nonneg b0.le 2) (pow_nonneg v0 0))]

set_option maxHeartbeats 400000 in
lemma c80_two {a b P q u w M : ℝ} (pt : Pt a b P q u w M) (box : C2box a b) :
    let k := 1 - (a - b); let z := (a - b) * (1 - a ^ 2) / a; let V := 0.16 - 0.2 * b
    Good a b 1.60 (1 / 2) Corr.zero (fun ρ => (ρ * k - V * k / (k + z) - 2 * k * z / (k + z)) ^ 2 / (2 * (V * k / (k + z)))
      + (2 * k * z / (k + z) - V * z / (k + z) - ρ * z) ^ 2 / (2 * (V * z / (k + z)))) P q u w := by
  intro k z V
  have B := c80_box box
  obtain ⟨b18, d52, p35, ab1, -, -, -, -⟩ := B
  obtain ⟨b0, al, au, h1, h2, h3⟩ := box
  have A := pt.adm
  have a0 : 0 < a := by linarith only [al]
  have a1 : a < 1 := by linarith only [au]
  have q0 := A.Q0
  have w0 := A.w0
  have wu := A.wu
  have u1 := A.u1
  have w1 : w < 1 := lt_of_le_of_lt wu u1
  have p35' : 35 / 9 ≤ a / b := by rw [le_div_iff₀ b0]; exact p35
  obtain ⟨f0, f1, fF, fc⟩ := c80_f (F := 1.60) b0 a0 (by norm_num) q0
  obtain ⟨d, hd⟩ : ∃ x, x = a - b := ⟨_, rfl⟩
  obtain ⟨n, hn⟩ : ∃ x, x = 1 - a := ⟨_, rfl⟩
  obtain ⟨f, hf⟩ : ∃ x, x = fQ a b 1.60 q := ⟨_, rfl⟩
  rw [← hf] at f0 f1 fF fc
  have d8 : d ≤ 0.80 - b := by linarith only [hd, au]
  have d52' : 0.52 ≤ d := by rw [hd]; exact d52
  have n0 : 0.20 ≤ n := by linarith only [hn, au]
  have n3 : n ≤ 1 / 3 := by linarith only [hn, al]
  have dn : 1 - d + n ≤ 0.80 := by
    rcases le_or_gt a 0.70 with c | c
    · linarith only [h1 c, al, hd, hn]
    rcases le_or_gt a 0.75 with c' | c'
    · linarith only [h2 c, c, hd, hn]
    linarith only [h3 c', c', hd, hn]
  have eA : gmA a b 1.60 (1 / 2) Corr.zero P q u w = 1 / 2 + (1 - f) * (n - w) / 2 := by
    unfold gmA; rw [dlt_zero, ← hf, ← hn, sub_zero]
  have eB : gmB a b 1.60 (1 / 2) Corr.zero P q u w = -(d - (1 - u) - f * w - (1 - f) * n) / 2 := by
    unfold gmB; rw [dlt_zero, ← hf, ← hn, ← hd]; ring
  obtain ⟨γ, hγ⟩ : ∃ x, x = 1 / 2 + (1 - f) * (n - w) / 2 := ⟨_, rfl⟩
  obtain ⟨y, hy⟩ : ∃ x, x = -(d - (1 - u) - f * w - (1 - f) * n) / 2 := ⟨_, rfl⟩
  have x0 : 0 ≤ 1 - f := by linarith only [f1]
  have m1 : (1 - f) * (w - n) ≤ (1 - f) * 0.80 := mul_le_mul_of_nonneg_left (by linarith only [w1, n0]) x0
  have m2 : (1 - f) * (n - w) ≤ (1 - f) * (1 / 3) := mul_le_mul_of_nonneg_left (by linarith only [w0, n3]) x0
  have gl : 0.10 ≤ γ := by linarith only [hγ, m1, f0]
  have gu : γ ≤ 2 / 3 := by linarith only [hγ, m2, f0]
  have fw : 0 ≤ f * w := mul_nonneg f0.le w0.le
  have fn : 0 ≤ (1 - f) * n := mul_nonneg x0 (by linarith only [n0])
  have yl : -0.43 ≤ y := by linarith only [hy, d8, b0, fw, fn, u1]
  have fwu : (1 - f) * w ≥ 0 := mul_nonneg x0 w0.le
  have fn1 : (1 - f) * n ≤ n := mul_le_of_le_one_left (by linarith only [n0]) (by linarith only [f0])
  have yu : y ≤ 0.40 := by linarith only [hy, fwu, fn1, wu, dn]
  have hH : max (-2 * y) 0 ≤ 0.80 - b := by
    refine max_le ?_ (by linarith only [b18])
    linarith only [hy, d8, fw, fn, u1]
  have H0 : (0:ℝ) ≤ max (-2 * y) 0 := le_max_right _ _
  -- the past coefficient
  have etaG : ∀ Lc : ℝ, 0.40 + 0.97 * max (-2 * y) 0 + 1.40 * max (max (-2 * y) 0 - 0.54) 0 ≤ Lc →
      0 ≤ 1 - b ^ 2 - b * Lc → (1 + 0.29 * b) * (1 - b ^ 2 - b * Lc) ≤ etaB b y := by
    intro Lc hL pos
    have s := mul_le_mul_of_nonneg_left hL b0.le
    have h := etaB_ge (G := 1 + 0.29 * b) b0 (by linarith only [b18]) yl yu (by linarith only [b0])
      (Gb29 b0 (by linarith only [b18])) (by linarith only [s, pos])
    exact le_trans (mul_le_mul_of_nonneg_left (by linarith only [s]) (by linarith only [b0])) h
  have bb : b * b ≤ 0.18 * b := mul_le_mul_of_nonneg_right b18 b0.le
  have eta8 : 0.80 ≤ etaB b y := by
    have hL : 0.40 + 0.97 * max (-2 * y) 0 + 1.40 * max (max (-2 * y) 0 - 0.54) 0 ≤ 1.54 - 2.37 * b := by
      have : max (max (-2 * y) 0 - 0.54) 0 ≤ 0.26 - b :=
        max_le (by linarith only [hH]) (by linarith only [b18])
      linarith only [this, hH]
    have val : 0.80 ≤ (1 + 0.29 * b) * (1 - b ^ 2 - b * (1.54 - 2.37 * b)) := by
      have p : 0 ≤ (0.18 - b) * (1.2 - 2 * b) := mul_nonneg (by linarith only [b18]) (by linarith only [b18])
      nlinarith only [p, bb, b0, b18, mul_le_mul_of_nonneg_right bb b0.le]
    exact val.trans (etaG _ hL (by nlinarith only [bb, b18, b0, sq_nonneg b]))
  obtain ⟨e, he⟩ : ∃ x, x = etaB b y := ⟨_, rfl⟩
  have PG := P_ge A b0 a0
  have qb0 : 0 < q ^ (b / a) := rpow_pos_of_pos q0 _
  have S0 : 0 ≤ e * P - f * w / 2 := by
    have s1 := mul_le_mul (he ▸ eta8) PG (mul_nonneg w0.le qb0.le) (by linarith only [eta8, he])
    have s2 := mul_le_mul_of_nonneg_right fF w0.le
    linarith only [s1, s2]
  -- the short coefficient
  obtain ⟨L, hL⟩ : ∃ x, x = min (1.28:ℝ) (1.20 + 1.60 * (0.80 - a)) := ⟨_, rfl⟩
  have L1 : L ≤ 1.28 := by rw [hL]; exact min_le_left _ _
  have L2 : 1.20 ≤ L := by rw [hL]; exact le_min (by norm_num) (by linarith only [au])
  have Ha0 := (Ha0_table al (by linarith only [au])).2.2.2.1 au
  have Ha5 := (Ha_half al).1 au
  rw [← hL] at Ha5
  have HaN : 0 ≤ Hs a γ / a := c80_Ha_nn a0 a1 (by linarith only [gl])
  have Ha1 : Hs a γ / a ≤ L + 0.8 * (1.47 - L) * (1 - f) := by
    have z0 : 0 ≤ (1.47 - L) * (1 - f) := mul_nonneg (by linarith only [L1]) x0
    rcases le_or_gt γ 0.5 with c | c
    · have h := c80_Ha_mid a0 a1 (by linarith only [gl]) c Ha0 Ha5
      have : 1 - 2 * γ ≤ 0.8 * (1 - f) := by linarith only [hγ, m1]
      have := mul_le_mul_of_nonneg_left this (show 0 ≤ 1.47 - L by linarith only [L1])
      linarith only [h, this]
    · have h := div_le_div_of_nonneg_right (Hs_anti a0 a1 (y := 0.50) (by norm_num) (show (0.50:ℝ) ≤ γ by linarith only [c])) a0.le
      linarith only [h, Ha5, z0]
  obtain ⟨D, hD⟩ : ∃ x, x = d - 1 / 2 := ⟨_, rfl⟩
  have D0 : 0.02 ≤ D := by linarith only [hD, d52']
  have D3 : D ≤ 0.30 := by linarith only [hD, d8, b0]
  have prod : (d - γ) * (Hs a γ / a) ≤ D * L + 0.67 * (1 - f) := by
    have dg : d - γ ≤ D + 0.4 * (1 - f) := by linarith only [hD, hγ, m1]
    have X0 : 0 ≤ D + 0.4 * (1 - f) := by linarith only [D0, x0]
    refine (mul_le_mul dg Ha1 HaN X0).trans ?_
    have z : 0 ≤ 1.47 - L := by linarith only [L1]
    have c1 : 0.8 * (1.47 - L) * D + 0.4 * L + 0.32 * (1.47 - L) * (1 - f) ≤ 0.67 := by
      have p := mul_le_mul_of_nonneg_left D3 z
      have q' := mul_le_of_le_one_right z (show 1 - f ≤ 1 by linarith only [f0])
      linarith only [p, q', L1, L2]
    have := mul_le_mul_of_nonneg_right c1 x0
    linarith only [this]
  -- the cost
  have k0 : 0 < k := by simp only [k]; linarith only [d8, b0, hd]
  have z0 : 0 < z := by
    have : 0 < 1 - a ^ 2 := by nlinarith only [a0, a1]
    exact div_pos (mul_pos (by linarith only [d52]) this) a0
  have V0 : 0 < V := by simp only [V]; linarith only [b18]
  have ek : k = 1 - d := by simp only [k, hd]
  have ez : z = d * (1 - a ^ 2) / a := by simp only [z, hd]
  have ezt : z = d * (1 / a - a) := by rw [ez]; field_simp
  have t0 : 1 / a - a ≤ 1 := by
    have : 1 / a ≤ 1.5 := by rw [div_le_iff₀ a0]; linarith only [al]
    linarith only [this, al]
  have t55 : 1 - (1 / a - a) ≤ 0.55 := by
    have : 1.25 ≤ 1 / a := by rw [le_div_iff₀ a0]; linarith only [au]
    linarith only [this, au]
  have kz1 : k + z ≤ 1 := by
    have := mul_le_of_le_one_right (show 0 ≤ d by linarith only [d52']) t0
    linarith only [this, ek, ezt]
  have J1 : z - k ≤ 2 / 9 - 1.45 * b := by
    have e1 : z - k = a * (1 - a) - b * (1 / a - a + 1) := by rw [ez, ek, hd]; field_simp; ring
    have g1 : a * (1 - a) ≤ 2 / 9 := by nlinarith only [mul_nonneg (sub_nonneg.2 al) (show 0 ≤ a - 1 / 3 by linarith only [al])]
    have g2 := mul_le_mul_of_nonneg_left (show 1.45 ≤ 1 / a - a + 1 by linarith only [t55]) b0.le
    linarith only [e1, g1, g2]
  have J0 : -0.108 ≤ z - k := by
    have e1 : (z - k) * a = a ^ 2 - a ^ 3 - b * (1 + a - a ^ 2) := by rw [ez, ek, hd]; field_simp; ring
    have cq : 0 ≤ 1 + a - a ^ 2 := by nlinarith only [a0, a1]
    have g1 := mul_le_mul_of_nonneg_right b18 cq
    have g2 : -0.108 * a ≤ a ^ 2 - a ^ 3 - 0.18 * (1 + a - a ^ 2) := by
      have s := mul_nonneg (sub_nonneg.2 al) (sub_nonneg.2 au)
      nlinarith only [s, mul_nonneg s a0.le, al, au]
    exact le_of_mul_le_mul_right (by linarith only [e1, g1, g2]) a0
  obtain ⟨C, hC⟩ : ∃ C : ℝ → ℝ, C = fun ρ => (ρ * k - (V * k / (k + z) + 2 * k * z / (k + z))) ^ 2 / (2 * (V * k / (k + z)))
      + (2 * k * z / (k + z) - V * z / (k + z) - ρ * z) ^ 2 / (2 * (V * z / (k + z))) := ⟨_, rfl⟩
  have eC : ∀ ρ, C ρ = ((V + ρ * (z - k)) ^ 2 + 4 * k * z * (1 - ρ) ^ 2) / (2 * V) := fun ρ => by
    simp only [hC, ← sub_sub]; exact c80_sq V0 k0 z0
  have V1 : 0.124 ≤ V := by simp only [V]; linarith only [b18]
  have V2 : V ≤ 0.16 := by simp only [V]; linarith only [b0]
  have C00 : C 0 ≤ 4.12 := by
    rw [eC, div_le_iff₀ (by positivity)]
    have s : 4 * k * z ≤ 1 := by
      have := pow_le_one₀ (n := 2) (by positivity : 0 ≤ k + z) kz1
      linarith only [this, sq_nonneg (k - z)]
    have : V * V ≤ 0.16 * V := mul_le_mul_of_nonneg_right V2 V0.le
    linarith only [s, this, V1]
  have C1v : C 1 = (V + (z - k)) ^ 2 / (2 * V) := by rw [eC]; ring
  have C1 : C 1 ≤ 0.46 - 2 * b := by
    rw [C1v, div_le_iff₀ (by positivity)]
    have s0' : 0 ≤ V + (z - k) := by linarith only [J0, V1]
    have s1 : V + (z - k) ≤ 0.16 - 0.2 * b + (2 / 9 - 1.45 * b) := by simp only [V]; linarith only [J1]
    refine (pow_le_pow_left₀ s0' s1 2).trans ?_
    simp only [V]
    nlinarith only [b0, b18, bb]
  have C1n : 0 ≤ C 1 := by rw [C1v]; positivity
  -- assembly
  obtain ⟨t, ht⟩ : ∃ x, x = 1 - (1 / a - a) := ⟨_, rfl⟩
  have tn : 0 ≤ t := by linarith only [ht, t0]
  have Ag := (Aa_table (a := a) (by linarith only [al])).2.2.1 au
  obtain ⟨Q, hQ⟩ : ∃ x, x = Qst a b 1.60 q := ⟨_, rfl⟩
  have KC := K_cost (a := a) (F := 1.60) b0 (by linarith only [p35, b0]) (by norm_num) q0
  rw [← hQ] at KC fc
  have qQ : q ≤ Q := by linarith only [KC.1]
  have Qp' : 0 < Q := q0.trans_le qQ
  have cost : Q * C (q / Q) ≤ q * C 1 + (Q - q) * C 0 := by
    have v0 : 0 < V * k / (k + z) := by positivity
    have l0 : 0 < V * z / (k + z) := by positivity
    rw [hC]
    exact H_convex v0 l0 q0.le qQ Qp'
  have N : Q * C (q / Q) < Aa a * (D + n * f / 2 + (e * P - f * w / 2)) - q * (t + (d - γ) * (Hs a γ / a)) := by
    have nf : 0 ≤ n * f := mul_nonneg (by linarith only [n0]) f0.le
    have X0 : 0 ≤ D + n * f / 2 := by linarith only [D0, nf]
    have h1' : 1.145 * (D + n * f / 2) ≤ Aa a * (D + n * f / 2 + (e * P - f * w / 2)) :=
      mul_le_mul Ag (by linarith only [S0]) X0 (by linarith only [Ag])
    have h2' := mul_le_mul_of_nonneg_left prod q0.le
    rcases fc with ⟨fl, eq, eQ⟩ | ⟨fe, eQ⟩
    · have qc0 : (0:ℝ) < (1.60:ℝ) ^ (-(a / b)) := rpow_pos_of_pos (by norm_num) _
      have K1 : t + L * D + C 1 ≤ 1.01 + 1.28 * D - 2 * b := by
        have := mul_le_mul_of_nonneg_right L1 (show 0 ≤ D by linarith only [D0])
        linarith only [this, C1, ht, t55]
      have K0 : 0 ≤ t + L * D + C 1 := by
        have := mul_nonneg (show 0 ≤ L by linarith only [L2]) (show 0 ≤ D by linarith only [D0])
        linarith only [this, tn, C1n]
      have low := c80_low (D := D) (n := n) (f := f) (q := q) (Q := Q) (p := a / b) (K := t + L * D + C 1)
        (qc := (1.60:ℝ) ^ (-(a / b))) (b := b) (a := a) (by rw [hD, hd]) hn ⟨b0, al, au, h1, h2, h3⟩
        f0 fl p35' qc0 (by rw [show (1.60:ℝ) = 1.6 by norm_num]; exact c80_qc p35') eq eQ q0 KC.2.1 K0 K1
      have := mul_le_mul_of_nonneg_left C00 (show 0 ≤ Q - q by linarith only [qQ])
      linarith only [cost, this, low, h1', h2']
    · rw [eQ] at cost ⊢
      rw [sub_self, zero_mul, add_zero] at cost
      have main : q * (t + L * D + C 1) < 1.145 * (D + n * f / 2 + (e * P - f * w / 2)) := by
        have eR : D + n * f / 2 = a / 2 - b := by rw [fe, hD, hd, hn]; ring
        obtain ⟨qm, hqm⟩ : ∃ qm : ℝ, q ≤ qm ∧ ((a ≤ 0.75 ∧ qm = 0.439) ∨ (0.75 < a ∧ qm = 0.424)) := by
          have T := q_table pt
          rcases le_or_gt a 0.75 with c | c
          · refine ⟨0.439, ?_, Or.inl ⟨c, rfl⟩⟩
            rcases le_or_gt a 0.70 with c' | c'
            · exact (T.1 al c').1
            · exact (T.2.1 c'.le c).1.trans (by norm_num)
          · exact ⟨0.424, (T.2.2.1 c.le (by linarith only [au])).1, Or.inr ⟨c, rfl⟩⟩
        have E := c80_ends (a := a) (b := b) (L := L) (qm := qm) ⟨b0, al, au, h1, h2, h3⟩ hL hqm.2
        have eK : (1 - (1 / a - a)) + L * (a - b - 1 / 2)
            + ((0.16 - 0.2 * b) + ((a - b) * (1 - a ^ 2) / a - (1 - (a - b)))) ^ 2 / (2 * (0.16 - 0.2 * b))
            = t + L * D + C 1 := by rw [C1v, ht, hD, ← hd, ← ez, ← ek]
        simp only [eK] at E
        have K0 : 0 ≤ t + L * D + C 1 := by
          have := mul_nonneg (show 0 ≤ L by linarith only [L2]) (show 0 ≤ D by linarith only [D0])
          linarith only [this, tn, C1n]
        rcases le_or_gt q 0.3681 with c | c
        · have := mul_le_mul_of_nonneg_right c K0
          linarith only [this, E.1, eR, S0]
        have wm := c80_wmin pt al au
        have s0' : 0 ≤ 0.5 - 2.15 * b := by linarith only [b18]
        have S6 : (0.5 - 2.15 * b) * (q / 0.409 - 0.9) ≤ e * P - f * w / 2 := by
          have g3 : 0.30 * (1 - w) ≤ 1 - u := by
            have R := R_ge A
            have M13 : M ^ (1 - a) ≤ 1.59 := by
              refine (rpow_le_rpow A.M0.le A.M4 (by linarith only [a1])).trans ?_
              refine (rpow_le_rpow_of_exponent_le (by norm_num) (show 1 - a ≤ 1 / 3 by linarith only [al])).trans ?_
              refine le_of_pow_le_pow_left₀ (show 3 ≠ 0 by norm_num) (by norm_num) ?_
              rw [← rpow_natCast, ← rpow_mul (by norm_num)]
              norm_num
            have h3' := R.trans (mul_le_mul_of_nonneg_right (sub_le_sub_right M13 q) (by linarith only [u1]))
            have qm' : q ≤ 0.439 := by
              rcases hqm.2 with ⟨-, e2⟩ | ⟨-, e2⟩ <;> rw [e2] at hqm <;> linarith only [hqm.1]
            have i1 := mul_le_mul_of_nonneg_right c.le (show 0 ≤ (1 - w) + (1 - u) by linarith only [w1, u1])
            by_contra x
            have i2 := mul_le_mul_of_nonneg_left (not_le.1 x).le (show (0:ℝ) ≤ 1.59 - 0.3681 by norm_num)
            have i3 := mul_le_mul_of_nonneg_right c.le (show 0 ≤ (1 - w) - (1 - u) by linarith only [wu])
            have i4 := mul_le_mul_of_nonneg_right c.le (show 0 ≤ 1 - u by linarith only [u1])
            nlinarith only [h3', i1, i4, not_le.1 x, w1, c]
          have hH' : max (-2 * y) 0 ≤ 0.50 - b := by
            refine max_le ?_ (by linarith only [b18])
            rw [hy, fe]
            linarith only [g3, d8, wu, w0]
          have eta6 : 1 - 0.65 * b ≤ e := by
            have hL' : 0.40 + 0.97 * max (-2 * y) 0 + 1.40 * max (max (-2 * y) 0 - 0.54) 0 ≤ 0.885 - 0.97 * b := by
              rw [max_eq_right (show max (-2 * y) 0 - 0.54 ≤ 0 by linarith only [hH', b0])]
              linarith only [hH']
            rw [he]
            refine le_trans ?_ (etaG _ hL' (by nlinarith only [bb, b18, b0, sq_nonneg b]))
            have p : 0 ≤ b * (0.055 - 0.28665 * b - 0.0087 * (b * b)) := by
              refine mul_nonneg b0.le ?_
              nlinarith only [bb, b18, b0]
            nlinarith only [p, bb, mul_nonneg b0.le (mul_nonneg b0.le b0.le)]
          have qb : 1 - 1.5 * b ≤ q ^ (b / a) := by
            have l1 : -1 ≤ log q := by
              rw [le_log_iff_exp_le q0]
              refine le_trans ?_ c.le
              have := Real.exp_neg_one_lt_d9
              linarith only [this]
            have ba : b / a ≤ 1.5 * b := by rw [div_le_iff₀ a0]; nlinarith only [mul_le_mul_of_nonneg_left al b0.le]
            have ba0 : 0 ≤ b / a := div_nonneg b0.le a0.le
            have := mul_le_mul_of_nonneg_right l1 ba0
            rw [rpow_def_of_pos q0]
            refine le_trans ?_ (add_one_le_exp _)
            linarith only [this, ba]
          have P6 : w * (1 - 1.5 * b) ≤ P := le_trans (mul_le_mul_of_nonneg_left qb w0.le) PG
          have b3 : 0 ≤ 1 - 1.5 * b := by linarith only [b18]
          have e0 : 0 ≤ 1 - 0.65 * b := by linarith only [b18]
          have s1 := mul_le_mul eta6 P6 (mul_nonneg w0.le b3) (e0.trans eta6)
          have s2 : (0.5 - 2.15 * b) * w ≤ e * P - f * w / 2 := by
            have := mul_nonneg w0.le (mul_nonneg b0.le b0.le)
            rw [fe]; linarith only [s1, this]
          refine le_trans (mul_le_mul_of_nonneg_left ?_ s0') s2
          rw [sub_le_iff_le_add, div_le_iff₀ (by norm_num)]
          linarith only [wm]
        have qm0 : 0.3681 < qm := lt_of_lt_of_le c hqm.1
        obtain ⟨l, hl⟩ : ∃ x, x = (q - 0.3681) / (qm - 0.3681) := ⟨_, rfl⟩
        have l0 : 0 < l := by rw [hl]; exact div_pos (by linarith only [c]) (by linarith only [qm0])
        have l1 : l ≤ 1 := by rw [hl, div_le_one (by linarith only [qm0])]; linarith only [hqm.1]
        have eq' : q = (1 - l) * 0.3681 + l * qm := by
          rw [hl]; have : qm - 0.3681 ≠ 0 := (sub_pos.2 qm0).ne'; field_simp; ring
        have m0 := mul_le_mul_of_nonneg_left E.1.le (show 0 ≤ 1 - l by linarith only [l1])
        have m1' := mul_lt_mul_of_pos_left E.2 l0
        have er : (1 - l) * (1.145 * (a / 2 - b)) + l * (1.145 * (a / 2 - b + (0.5 - 2.15 * b) * (qm / 0.409 - 0.9)))
            = 1.145 * (a / 2 - b + (0.5 - 2.15 * b) * (q / 0.409 - 0.9)) := by rw [eq']; ring
        have eq'' : q * (t + L * D + C 1) = (1 - l) * (0.3681 * (t + L * D + C 1)) + l * (qm * (t + L * D + C 1)) := by
          rw [eq']; ring
        linarith only [m0, m1', er, eq'', S6, eR]
      have h3' : 1.145 * (D + n * f / 2 + (e * P - f * w / 2))
          ≤ Aa a * (D + n * f / 2 + (e * P - f * w / 2)) :=
        mul_le_mul_of_nonneg_right Ag (by linarith only [S0, X0])
      have h4 := mul_le_mul_of_nonneg_left prod q0.le
      rw [fe, sub_self, mul_zero, add_zero] at h4
      rw [fe] at h3' main ⊢
      linarith only [cost, main, h3', h4]
  refine ⟨?_, ?_, ?_⟩
  · rw [eA, ← hγ]; exact ⟨by linarith only [gl], by linarith only [gu]⟩
  · rw [eB, ← hy]; exact ⟨yl, yu⟩
  · rw [Qtl_zero, ← hQ]
    have eN : Ncost a b 1.60 (1 / 2) Corr.zero P q u w
        = Aa a * (D + n * f / 2 + (e * P - f * w / 2)) - q * (t + (d - γ) * (Hs a γ / a)) := by
      unfold Ncost Aa
      rw [dlt_zero, eA, eB, ← hf, ← hγ, ← hy, ← he, ← hn, ← hd, ← ht, hD, add_zero]
    rw [eN]
    have eC' : ∀ ρ : ℝ, (ρ * k - V * k / (k + z) - 2 * k * z / (k + z)) ^ 2 / (2 * (V * k / (k + z)))
        + (2 * k * z / (k + z) - V * z / (k + z) - ρ * z) ^ 2 / (2 * (V * z / (k + z))) = C ρ := fun ρ => by
      rw [hC]; simp only [sub_sub]
    simp only [eC']
    exact N

theorem c80_C2 {a b : ℝ} (hb : 0 < b) (hab : b < a) (hs : a + b < 1) (box : C2box a b) : InjAt a b := by
  have B := c80_box box
  have a0 : 0 < a := hb.trans hab
  have a1 : a < 1 := by linarith only [hs, hb]
  have d0 : 0 < a - b := sub_pos.2 hab
  have k0 : 0 < 1 - (a - b) := by linarith only [hs, hb]
  have z0 : 0 < (a - b) * (1 - a ^ 2) / a := div_pos (mul_pos d0 (by nlinarith only [a0, a1])) a0
  have V0 : 0 < 0.16 - 0.2 * b := by linarith only [B.1]
  refine inj_half (F := 1.60)
    (v := (0.16 - 0.2 * b) * (1 - (a - b)) / ((1 - (a - b)) + (a - b) * (1 - a ^ 2) / a))
    (s₀ := 2 * (1 - (a - b)) * ((a - b) * (1 - a ^ 2) / a) / ((1 - (a - b)) + (a - b) * (1 - a ^ 2) / a))
    (l := (0.16 - 0.2 * b) * ((a - b) * (1 - a ^ 2) / a) / ((1 - (a - b)) + (a - b) * (1 - a ^ 2) / a))
    hb hab hs (by linarith only [B.1]) (by norm_num) Corr.zero (by linarith only [B.2.1])
    (div_pos (mul_pos V0 k0) (add_pos k0 z0)) (div_pos (mul_pos V0 z0) (add_pos k0 z0))
    (fun P q u w M pt => c80_two pt box)
end
end Smol1
