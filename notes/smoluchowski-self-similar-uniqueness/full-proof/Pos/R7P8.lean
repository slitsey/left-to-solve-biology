import Pos.R7P5
/-! R7, paper section 4 (smaller gaps): the table, the bounds (3), and the sufficient tests (4), (5). -/
open Real Set
namespace Smol1
noncomputable section

/-! ## lower bounds for `B₀`, `B₁`, `C` (table of section 4 and (3)) -/
/-- `a` is replaced by `1/(2-z)` through `1/3` -/
lemma r7_brk {a z ia am e : ℝ} (a0 : 0 < a) (h : a ≤ am) (hia : ia ≤ 1 / a) (ie : 0 ≤ e) :
    ia - am * (1 - z) ^ 2 - (1 - z) * (0.39 + e * am) ≤ 1 / a - a * (1 - z) ^ 2 - (1 - z) * (0.39 + e * a)
      ∨ 1 < z := by
  rcases le_or_gt z 1 with c | c
  · left
    have h1 := mul_le_mul_of_nonneg_right h (sq_nonneg (1 - z))
    have h2 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h ie) (sub_nonneg.2 c)
    linarith only [h1, h2, hia]
  · exact Or.inr c

/-- a bound `B ≥ lin` follows from one at `a = am(z)` -/
lemma r7_Bgen {a z r e L : ℝ} (a0 : 0.55 ≤ a) (a1 : a ≤ 0.6) (az : a * (2 - z) ≤ 1) (z0 : 2 / 11 ≤ z) (z1 : z ≤ 0.4)
    (e0 : 0 ≤ e) (rr : 1 - 0.6 * z * (0.275 * z - 0.01) ≤ r) (L0 : 0 < L)
    (h1 : z ≤ 1 / 3 → L * (2 - z) ≤ (1 - 0.6 * z * (0.275 * z - 0.01))
      * ((2 - z) ^ 2 - (1 - z) ^ 2 - (1 - z) * (0.39 * (2 - z) + e)))
    (h2 : 1 / 3 ≤ z → L ≤ (1 - 0.6 * z * (0.275 * z - 0.01)) * (1.6666 - 0.6 * (1 - z) ^ 2 - (1 - z) * (0.39 + e * 0.6))) :
    L ≤ r * (1 / a - a * (1 - z) ^ 2 - (1 - z) * (0.39 + e * a)) := by
  have a00 : 0 < a := by linarith
  have zz : 0 ≤ 1 - z := by linarith
  have g0 : 0 ≤ 1 - 0.6 * z * (0.275 * z - 0.01) := by
    have := mul_le_mul (show 0.6 * z ≤ 0.24 by linarith) (show 0.275 * z - 0.01 ≤ 0.1 by linarith) (by linarith)
      (by norm_num)
    linarith
  have key : ∀ am ia : ℝ, a ≤ am → ia ≤ 1 / a →
      L ≤ (1 - 0.6 * z * (0.275 * z - 0.01)) * (ia - am * (1 - z) ^ 2 - (1 - z) * (0.39 + e * am)) →
      L ≤ r * (1 / a - a * (1 - z) ^ 2 - (1 - z) * (0.39 + e * a)) := by
    intro am ia ham hia k
    have k2 := (r7_brk (z := z) a00 ham hia e0).resolve_right (by linarith)
    have k3 : 0 ≤ ia - am * (1 - z) ^ 2 - (1 - z) * (0.39 + e * am) :=
      le_of_lt (pos_of_mul_pos_right (lt_of_lt_of_le L0 k) g0)
    exact k.trans (mul_le_mul rr k2 k3 (g0.trans rr))
  rcases le_total z (1 / 3) with c | c
  · have z2 : 0 < 2 - z := by linarith
    refine key (1 / (2 - z)) (2 - z) ?_ ?_ ?_
    · rw [le_div_iff₀ z2]; exact az
    · rw [le_div_iff₀ a00, mul_comm]; exact az
    · have eq : (2 - z) - 1 / (2 - z) * (1 - z) ^ 2 - (1 - z) * (0.39 + e * (1 / (2 - z)))
          = ((2 - z) ^ 2 - (1 - z) ^ 2 - (1 - z) * (0.39 * (2 - z) + e)) / (2 - z) := by
        have := z2.ne'; field_simp
      rw [eq, mul_div_assoc', le_div_iff₀ z2]
      exact h1 c
  · refine key 0.6 1.6666 a1 (by rw [le_div_iff₀ a00]; linarith) (h2 c)

/-- the facts of section 4 about one point with `z ≤ .40` -/
structure r7Sm (a d r : ℝ) : Prop where
  a0 : 0.55 ≤ a
  a1 : a ≤ 0.6
  az : a * (2 - d / a) ≤ 1
  z0 : 2 / 11 ≤ d / a
  z1 : d / a ≤ 0.4
  rr : 1 - 0.6 * (d / a) * (0.275 * (d / a) - 0.01) ≤ r

def r7b0 (a d r : ℝ) : ℝ := r * (1 / a - a * (1 - d / a) ^ 2 - (1 - d / a) * (0.39 + 0 * a))
def r7b1 (a d r : ℝ) : ℝ := r * (1 / a - a * (1 - d / a) ^ 2 - (1 - d / a) * (0.39 + 1 * a))

lemma r7Sm.B0a {a d r : ℝ} (h : r7Sm a d r) : 0.77 + 0.93 * (d / a) ≤ r7b0 a d r := by
  have z0 := h.z0
  have z1 := h.z1
  refine r7_Bgen h.a0 h.a1 h.az h.z0 h.z1 le_rfl h.rr (by linarith) (fun c => ?_) (fun c => ?_)
  · have := mul_nonneg (sub_nonneg.2 z0) (sub_nonneg.2 c)
    have := mul_nonneg this (show 0 ≤ d / a by linarith)
    nlinarith only [z0, c, this, mul_nonneg (sub_nonneg.2 z0) (sub_nonneg.2 c)]
  · have := mul_nonneg (sub_nonneg.2 c) (sub_nonneg.2 z1)
    have := mul_nonneg this (show 0 ≤ d / a by linarith)
    nlinarith only [c, z1, this, mul_nonneg (sub_nonneg.2 c) (sub_nonneg.2 z1)]
lemma r7Sm.B0b {a d r : ℝ} (h : r7Sm a d r) : 0.94 + 0.53 * (d / a) ≤ r7b0 a d r := by
  have z0 := h.z0
  have z1 := h.z1
  refine r7_Bgen h.a0 h.a1 h.az h.z0 h.z1 le_rfl h.rr (by linarith) (fun c => ?_) (fun c => ?_)
  · have := mul_nonneg (sub_nonneg.2 z0) (sub_nonneg.2 c)
    have := mul_nonneg this (show 0 ≤ d / a by linarith)
    nlinarith only [z0, c, this, mul_nonneg (sub_nonneg.2 z0) (sub_nonneg.2 c)]
  · have := mul_nonneg (sub_nonneg.2 c) (sub_nonneg.2 z1)
    have := mul_nonneg this (show 0 ≤ d / a by linarith)
    nlinarith only [c, z1, this, mul_nonneg (sub_nonneg.2 c) (sub_nonneg.2 z1)]
lemma r7Sm.B0c {a d r : ℝ} (h : r7Sm a d r) : 0.895 + 0.66 * (d / a) ≤ r7b0 a d r := by
  have z0 := h.z0
  have z1 := h.z1
  refine r7_Bgen h.a0 h.a1 h.az h.z0 h.z1 le_rfl h.rr (by linarith) (fun c => ?_) (fun c => ?_)
  · have := mul_nonneg (sub_nonneg.2 z0) (sub_nonneg.2 c)
    have := mul_nonneg this (show 0 ≤ d / a by linarith)
    nlinarith only [z0, c, this, mul_nonneg (sub_nonneg.2 z0) (sub_nonneg.2 c)]
  · have := mul_nonneg (sub_nonneg.2 c) (sub_nonneg.2 z1)
    have := mul_nonneg this (show 0 ≤ d / a by linarith)
    nlinarith only [c, z1, this, mul_nonneg (sub_nonneg.2 c) (sub_nonneg.2 z1)]

lemma r7Sm.B1I {a d r : ℝ} (h : r7Sm a d r) : 0.675 ≤ r7b1 a d r := by
  have z0 := h.z0
  have z1 := h.z1
  refine r7_Bgen h.a0 h.a1 h.az h.z0 h.z1 (by norm_num) h.rr (by norm_num) (fun c => ?_) (fun c => ?_)
  · have := mul_nonneg (sub_nonneg.2 z0) (sub_nonneg.2 c)
    have := mul_nonneg this (show 0 ≤ d / a by linarith)
    nlinarith only [z0, c, this, mul_nonneg (sub_nonneg.2 z0) (sub_nonneg.2 c)]
  · have := mul_nonneg (sub_nonneg.2 c) (sub_nonneg.2 z1)
    have := mul_nonneg this (show 0 ≤ d / a by linarith)
    nlinarith only [c, z1, this, mul_nonneg (sub_nonneg.2 c) (sub_nonneg.2 z1)]
lemma r7Sm.B1II {a d r : ℝ} (h : r7Sm a d r) (z : 0.25 ≤ d / a) : 0.7 ≤ r7b1 a d r := by
  have z0 := h.z0
  have z1 := h.z1
  refine r7_Bgen h.a0 h.a1 h.az h.z0 h.z1 (by norm_num) h.rr (by norm_num) (fun c => ?_) (fun c => ?_)
  · have := mul_nonneg (sub_nonneg.2 z) (sub_nonneg.2 c)
    have := mul_nonneg this (show 0 ≤ d / a by linarith)
    nlinarith only [z, c, this, mul_nonneg (sub_nonneg.2 z) (sub_nonneg.2 c)]
  · have := mul_nonneg (sub_nonneg.2 c) (sub_nonneg.2 z1)
    have := mul_nonneg this (show 0 ≤ d / a by linarith)
    nlinarith only [c, z1, this, mul_nonneg (sub_nonneg.2 c) (sub_nonneg.2 z1)]

lemma r7Sm.r97 {a d r : ℝ} (h : r7Sm a d r) : 0.976 ≤ r := by
  have z0 := h.z0
  have z1 := h.z1
  refine le_trans ?_ h.rr
  have := mul_le_mul (show 0.6 * (d / a) ≤ 0.24 by linarith) (show 0.275 * (d / a) - 0.01 ≤ 0.1 by linarith)
    (by linarith) (by norm_num)
  linarith

/-- the last bound of (3) -/
lemma r7Sm.E1 {a d r : ℝ} (h : r7Sm a d r) : 1.03 ≤ (1 - d / a) * r7b1 a d r + (1 - d / a) * r * 1 := by
  have z0 := h.z0
  have z1 := h.z1
  have rr := h.r97
  have zz : 0 ≤ 1 - d / a := by linarith
  have e : (1 - d / a) * r7b1 a d r + (1 - d / a) * r * 1 = (1 - d / a) * (r7b1 a d r + r) := by ring
  rw [e]
  rcases le_total (d / a) (1 / 3) with c | c
  · have := mul_le_mul (show 2 / 3 ≤ 1 - d / a by linarith) (add_le_add h.B1I rr) (by norm_num) zz
    linarith
  · have B : 0.72 + 1.3 * (d / a - 1 / 3) ≤ r7b1 a d r := by
      refine r7_Bgen h.a0 h.a1 h.az h.z0 h.z1 (by norm_num) h.rr (by linarith) (fun c' => ?_) (fun c' => ?_)
      · have e3 : d / a = 1 / 3 := le_antisymm c' c
        rw [e3]; norm_num
      · have := mul_nonneg (sub_nonneg.2 c') (sub_nonneg.2 z1)
        have := mul_nonneg this (show 0 ≤ d / a by linarith)
        nlinarith only [c', z1, this, mul_nonneg (sub_nonneg.2 c') (sub_nonneg.2 z1)]
    have k := mul_le_mul_of_nonneg_left (add_le_add B rr) zz
    refine le_trans ?_ k
    have := mul_nonneg (sub_nonneg.2 c) (sub_nonneg.2 z1)
    nlinarith only [c, z1, this]

/-- `(1-z) q^{-z}` is smallest at `q = .48` and the upper end of `z` -/
lemma r7_Cq {q z z1 V : ℝ} (q0 : 0 < q) (q1 : q ≤ 0.48) (z0 : 0 ≤ z) (zz : z ≤ z1) (z11 : z1 < 1)
    (V0 : 0 ≤ V) (hV : V ≤ (1 - z1) * (0.48:ℝ) ^ (-z1)) : V ≤ (1 - z) * q ^ (-z) := by
  have L : -log (0.48:ℝ) ≤ 1 := by
    have h := one_sub_inv_le_log_of_pos (show (0:ℝ) < 0.48 by norm_num)
    have k : log (0.5:ℝ) ≤ log 0.48 ∨ True := Or.inr trivial
    have h2 : log (2:ℝ)⁻¹ = -log 2 := log_inv 2
    have h3 := log_two_lt_d9
    have h4 := log_le_sub_one_of_pos (show (0:ℝ) < 0.5 / 0.48 by norm_num)
    rw [log_div (by norm_num) (by norm_num), show (0.5:ℝ) = 2⁻¹ by norm_num, h2] at h4
    have h5 : (2:ℝ)⁻¹ / 0.48 - 1 = 1 / 24 := by norm_num
    linarith
  have L0 : log (0.48:ℝ) ≤ 0 := log_nonpos (by norm_num) (by norm_num)
  have h1 : (0.48:ℝ) ^ (-z) ≤ q ^ (-z) := rpow_le_rpow_of_nonpos q0 q1 (by linarith)
  refine le_trans (hV.trans ?_) (mul_le_mul_of_nonneg_left h1 (by linarith))
  rw [rpow_def_of_pos (by norm_num), rpow_def_of_pos (by norm_num)]
  obtain ⟨δ, hδ⟩ : ∃ δ, δ = z1 - z := ⟨_, rfl⟩
  have e : log (0.48:ℝ) * -z1 = log 0.48 * -z + δ * -log 0.48 := by rw [hδ]; ring
  rw [e, exp_add]
  have δ0 : 0 ≤ δ := by linarith
  have k : (1 - z1) * exp (δ * -log 0.48) ≤ 1 - z := by
    have h2 : exp (δ * -log 0.48) ≤ exp δ :=
      exp_le_exp.2 (by have := mul_le_mul_of_nonneg_left L δ0; linarith)
    have h3 : exp δ * (1 - δ) ≤ 1 := by
      have := add_one_le_exp (-δ)
      have k := mul_le_mul_of_nonneg_left this (exp_pos δ).le
      rw [← exp_add, add_neg_cancel, exp_zero] at k
      linarith only [k]
    have h4 : 1 - z1 ≤ (1 - z) * (1 - δ) := by
      have := mul_nonneg δ0 z0
      rw [hδ] at this ⊢; linarith only [this]
    have h5 := mul_le_mul_of_nonneg_right h4 (exp_pos δ).le
    have h6 := mul_le_mul_of_nonneg_left h3 (show 0 ≤ 1 - z by linarith)
    have h7 := mul_le_mul_of_nonneg_left h2 (show 0 ≤ 1 - z1 by linarith)
    linarith only [h5, h6, h7]
  have := mul_le_mul_of_nonneg_left k (exp_pos (log 0.48 * -z)).le
  linarith only [this]

/-! ## the sufficient tests -/
lemma r7_w8 {w p : ℝ} (w0 : 0 ≤ w) (w1 : w ≤ 1) (p0 : 0 ≤ p) (p1 : p ≤ 1.6) : 0.8 < w + (1 - w) ^ p := by
  obtain ⟨x, hx⟩ : ∃ x, x = 1 - w := ⟨_, rfl⟩
  have x0 : 0 ≤ x := by linarith
  have x1 : x ≤ 1 := by linarith
  rw [show w = 1 - x by linarith, show 1 - (1 - x) = x by ring]
  rcases eq_or_lt_of_le x0 with c | c
  · rw [← c]
    have : 0 ≤ (0:ℝ) ^ p := rpow_nonneg le_rfl _
    linarith
  have h1 : x ^ (1.6:ℝ) ≤ x ^ p := rpow_le_rpow_of_exponent_ge c x1 p1
  have c0 : (0:ℝ) < 0.457 := by norm_num
  have B := one_add_mul_self_le_rpow_one_add (s := x / 0.457 - 1) (p := 1.6)
    (by have := div_nonneg x0 c0.le; linarith) (by norm_num)
  rw [show 1 + (x / 0.457 - 1) = x / 0.457 by ring, div_rpow x0 c0.le] at B
  have P : 0 < (0.457:ℝ) ^ (1.6:ℝ) := rpow_pos_of_pos c0 _
  rw [le_div_iff₀ P] at B
  have K : 0.285 ≤ (0.457:ℝ) ^ (1.6:ℝ) := by
    refine le_of_pow_le_pow_left₀ (n := 5) (by norm_num) P.le ?_
    rw [← rpow_natCast ((0.457:ℝ) ^ (1.6:ℝ)), ← rpow_mul c0.le,
      show (1.6:ℝ) * ((5:ℕ):ℝ) = ((8:ℕ):ℝ) by norm_num, rpow_natCast]
    norm_num
  have K1 : (0.457:ℝ) ^ (1.6:ℝ) ≤ 0.2857 := by
    refine le_of_pow_le_pow_left₀ (n := 5) (by norm_num) (by norm_num) ?_
    rw [← rpow_natCast ((0.457:ℝ) ^ (1.6:ℝ)), ← rpow_mul c0.le,
      show (1.6:ℝ) * ((5:ℕ):ℝ) = ((8:ℕ):ℝ) by norm_num, rpow_natCast]
    norm_num
  obtain ⟨P', hP'⟩ : ∃ P', P' = (0.457:ℝ) ^ (1.6:ℝ) := ⟨_, rfl⟩
  rw [← hP'] at B K K1
  have e : (1 + 1.6 * (x / 0.457 - 1)) * P' = (1.6 * P' / 0.457) * x - 0.6 * P' := by ring
  have m1 : 0.997 ≤ 1.6 * P' / 0.457 := by rw [le_div_iff₀ c0]; linarith
  have m2 := mul_le_mul_of_nonneg_right m1 x0
  linarith only [h1, B, e, m2, K1, x1]

/-- test (4) for `ξ = .89` -/
lemma r7_test89 {A ET Q w p Y Y0 : ℝ} (w0 : 0 ≤ w) (w1 : w ≤ 1) (p1 : 1 ≤ p) (p6 : p ≤ 1.6) (A0 : 0 ≤ A)
    (Y00 : 0 ≤ Y0) (hY : Y ≤ Y0) (Z : 1.25 * Y0 < A + ET) (M : 1.25 * Y0 < Q) :
    Y < A * (1 - w) + Q * w + ET * (1 - w) ^ p := by
  have x0 : 0 ≤ 1 - w := by linarith
  have pw : (1 - w) ^ p ≤ 1 - w := by
    have := rpow_le_rpow_of_exponent_ge' x0 (by linarith) zero_le_one p1
    rwa [rpow_one] at this
  have P0 : 0 ≤ (1 - w) ^ p := rpow_nonneg x0 _
  have h1 := mul_le_mul_of_nonneg_left pw A0
  have h8 := r7_w8 w0 w1 (by linarith) p6
  have key : 1.25 * Y0 * (w + (1 - w) ^ p) < (A + ET) * (1 - w) ^ p + Q * w := by
    rcases eq_or_lt_of_le w0 with c | c
    · rw [← c]; simp only [sub_zero, one_rpow, zero_add, mul_one, mul_zero, add_zero]; exact Z
    · have h2 := mul_le_mul_of_nonneg_right Z.le P0
      have h3 := mul_lt_mul_of_pos_right M c
      linarith only [h2, h3]
  have := mul_le_mul_of_nonneg_left h8.le (show 0 ≤ 1.25 * Y0 by linarith)
  linarith only [this, key, h1, hY]

/-- test (4) for `ξ = .20` -/
lemma r7_test20 {A ET Q w p Y Y0 : ℝ} (w0 : 0 ≤ w) (w1 : w ≤ 1) (p1 : 1 ≤ p) (A0 : 0 ≤ A) (E0 : 0 ≤ ET)
    (Y00 : 0 ≤ Y0) (hY : Y ≤ Y0) (Z : Y0 < A + ET) (M : p * Y0 < Q) :
    Y < A * (1 - w) + Q * w + ET * (1 - w) ^ p := by
  have x0 : 0 ≤ 1 - w := by linarith
  have p0 : 0 < p := by linarith
  have B := one_add_mul_self_le_rpow_one_add (s := -w) (p := p) (by linarith) p1
  rw [show 1 + -w = 1 - w by ring] at B
  have Q0 : 0 < Q := lt_of_le_of_lt (mul_nonneg p0.le Y00) M
  refine lt_of_le_of_lt hY ?_
  rcases le_total (p * w) 1 with c | c
  · have h1 := mul_le_mul_of_nonneg_left B E0
    obtain ⟨l, hl⟩ : ∃ l, l = p * w := ⟨_, rfl⟩
    have l0 : 0 ≤ l := by rw [hl]; exact mul_nonneg p0.le w0
    have l1 : 0 ≤ 1 - l := by linarith
    have end1 : Y0 < (1 - 1 / p) * A + Q / p := by
      have a1 : Y0 < Q / p := by rw [lt_div_iff₀ p0]; linarith
      have a2 : 0 ≤ (1 - 1 / p) * A :=
        mul_nonneg (by rw [sub_nonneg, div_le_one p0]; exact p1) A0
      linarith
    have mix : Y0 < (1 - l) * (A + ET) + l * ((1 - 1 / p) * A + Q / p) := by
      rcases eq_or_lt_of_le l1 with h | h
      · rw [show l = 1 by linarith]; linarith
      · have a1 := mul_lt_mul_of_pos_left Z h
        have a2 := mul_le_mul_of_nonneg_left end1.le l0
        linarith only [a1, a2]
    have e : (1 - l) * (A + ET) + l * ((1 - 1 / p) * A + Q / p) = A * (1 - w) + Q * w + ET * (1 + p * -w) := by
      rw [hl]; have := p0.ne'; field_simp; ring
    linarith only [mix, e, h1]
  · have h1 : p * Y0 * w < Q * w := by
      refine mul_lt_mul_of_pos_right M ?_
      rcases eq_or_lt_of_le w0 with h | h
      · rw [← h, mul_zero] at c; linarith
      · exact h
    have h2 := mul_le_mul_of_nonneg_left c Y00
    have h3 := mul_nonneg A0 x0
    have h4 := mul_nonneg E0 (rpow_nonneg x0 p)
    linarith only [h1, h2, h3, h4]

/-! ## the reduction (the positive contribution of section 4) -/
lemma r7_low {a d q S M G r w g τ ξ η k τ' : ℝ} (h : r7F a d q S M G r w g τ) (M0 : 0 ≤ M) (η0 : 0 ≤ η)
    (BCM : 0 ≤ r * (1 / a - a * (1 - d / a) ^ 2 - (1 - d / a) * (0.39 + η * a)) - r * (1 - d / a) * η * M)
    (r0 : 0 ≤ r) (z1 : 0 ≤ 1 - d / a)
    (qL : 0 ≤ q * (((1 - a) * (1 + a - 2 * k * a) + 2 * k * a * w) / G))
    (le1 : τ' ≤ τ) (le2 : r * (1 - d / a) * η * M * τ' ≤ r * (1 - d / a) * η * M * q ^ (-(d / a))) :
    M * (G / (a * q) - ξ - r * (1 - d / a) * η * q ^ (-(d / a)))
      - (0.43 + 0.36 * d - k * (1 - a) - ξ * (1 - a - d)) - (k + ξ) * w
      + ξ * (q * (((1 - a) * (1 + a - 2 * k * a) + 2 * k * a * w) / G))
      + (r * (1 / a - a * (1 - d / a) ^ 2 - (1 - d / a) * (0.39 + η * a))
          + r * (1 - d / a) * η * (q * (((1 - a) * (1 + a - 2 * k * a) + 2 * k * a * w) / G))) * τ'
      + r * (1 - d / a) * η * (r7T a d q * (1 - w) ^ ((1 - a + d) / (1 - a)))
      ≤ r7E k a d q S M G r w g τ ξ η := by
  have C0 : 0 ≤ r * (1 - d / a) * η := mul_nonneg (mul_nonneg r0 z1) η0
  unfold r7E
  obtain ⟨L, hL⟩ : ∃ L, L = q * (((1 - a) * (1 + a - 2 * k * a) + 2 * k * a * w) / G) := ⟨_, rfl⟩
  rw [← hL] at qL ⊢
  obtain ⟨B, hB⟩ : ∃ B, B = r * (1 / a - a * (1 - d / a) ^ 2 - (1 - d / a) * (0.39 + η * a)) := ⟨_, rfl⟩
  rw [← hB] at BCM ⊢
  obtain ⟨C, hC⟩ : ∃ C, C = r * (1 - d / a) * η := ⟨_, rfl⟩
  rw [← hC] at BCM le2 C0 ⊢
  have Φ : 0 ≤ B + C * (L - M) := by
    have := mul_nonneg C0 qL
    linarith only [this, BCM]
  have h1 := mul_le_mul_of_nonneg_left le1 Φ
  have h2 := mul_le_mul_of_nonneg_left h.gτ C0
  have e : G * M / (a * q) = M * (G / (a * q)) := by ring
  rw [e]
  linarith only [h1, h2, le2]

end
end Smol1
