import Pos.C8a
/-! C8, part d: the slope bounds (PAPER.md 4462-4567). `g = 1-u`, `R = g/(1-w)` is written
`R(1-w) ≤ g`. -/
open MeasureTheory Set Filter Topology Real Bio.smoluchowski_self_similar_uniqueness
namespace Smol1
noncomputable section

/-- `(M^n-q) g ≥ q (1-w)`: from `M^n ≤ y` and `q ≥ q_l`, `R ≥ R_new` -/
lemma c8_Rstep {a b P q u w M ql y Rn : ℝ} (h : Adm a b P q u w M) (ql0 : 0 < ql) (hq : ql ≤ q)
    (Mn : M ^ (1 - a) ≤ y) (hR : Rn * (y - ql) ≤ ql) : Rn * (1 - w) ≤ 1 - u := by
  have w1 : 0 < 1 - w := by linarith [h.wu, h.u1]
  have g0 : 0 < 1 - u := by linarith [h.u1]
  have e := R_ge h
  have e' : q * (1 - w) ≤ (y - q) * (1 - u) :=
    e.trans (mul_le_mul_of_nonneg_right (by linarith) g0.le)
  have yq : 0 < y - q := by
    by_contra c
    have := mul_nonpos_of_nonpos_of_nonneg (not_lt.1 c) g0.le
    have := mul_pos h.Q0 w1
    linarith
  have yl : 0 < y - ql := by linarith
  have key : ql * (1 - w) ≤ (y - ql) * (1 - u) := by
    have m1 := mul_le_mul_of_nonneg_right hq w1.le
    have m2 := mul_le_mul_of_nonneg_right (show y - q ≤ y - ql by linarith) g0.le
    linarith
  refine le_of_mul_le_mul_left ?_ yl
  have := mul_le_mul_of_nonneg_right hR w1.le
  linarith

/-- `w ≤ c P` from `g ≥ g_*` and `q ≥ q_l`: `w ≤ P ((1-g)/q)^{b/a}` -/
lemma c8_w {a b P q u w M ql gs c : ℝ} (h : Adm a b P q u w M) (ha : 0.85 ≤ a) (ha' : a ≤ 0.87)
    (hb : 0.118 ≤ b) (b1 : b ≤ 0.15) (ql0 : 0 < ql) (hq : ql ≤ q) (hg : gs ≤ 1 - u) (gs1 : gs ≤ 1) (c0 : 0 ≤ c)
    (hc : (1 ≤ (1 - gs) / ql ∧ ((1 - gs) / ql) ^ 3 ≤ c ^ 17) ∨
      ((1 - gs) / ql ≤ 1 ∧ ((1 - gs) / ql) ^ 27 ≤ c ^ 200)) : w ≤ c * P := by
  have a0 : 0 < a := by linarith
  have u0 : 0 ≤ u := (h.w0.trans_le h.wu).le
  set v := (1 - gs) / ql with hv
  have v0 : 0 ≤ v := div_nonneg (by linarith) ql0.le
  have e0 : 0 ≤ b / a := div_nonneg (by linarith) a0.le
  have uq : u / q ≤ v := by
    rw [hv, div_le_div_iff₀ h.Q0 ql0]
    exact mul_le_mul (by linarith) hq ql0.le (by linarith)
  have p : (u / q) ^ (b / a) ≤ v ^ (b / a) := rpow_le_rpow (div_nonneg u0 h.Q0.le) uq e0
  have k : v ^ (b / a) ≤ c := by
    rcases hc with ⟨v1, hk⟩ | ⟨v1, hk⟩
    · have e1 : b / a ≤ 3 / 17 := by rw [div_le_iff₀ a0]; linarith
      refine (rpow_le_rpow_of_exponent_le v1 e1).trans ?_
      refine le_of_pow_le_pow_left₀ (by norm_num : (17:ℕ) ≠ 0) c0 (le_trans (le_of_eq ?_) hk)
      rw [← rpow_natCast (v ^ (3/17:ℝ)) 17, ← rpow_mul v0, show (3/17:ℝ) * (17:ℕ) = (3:ℕ) by norm_num, rpow_natCast]
    · have e1 : 27 / 200 ≤ b / a := by rw [le_div_iff₀ a0]; linarith
      rcases v0.eq_or_lt with z | z
      · rw [← z, zero_rpow (div_pos (by linarith : (0:ℝ) < b) a0).ne']; exact c0
      refine (rpow_le_rpow_of_exponent_ge z v1 e1).trans ?_
      refine le_of_pow_le_pow_left₀ (by norm_num : (200:ℕ) ≠ 0) c0 (le_trans (le_of_eq ?_) hk)
      rw [← rpow_natCast (v ^ (27/200:ℝ)) 200, ← rpow_mul v0, show (27/200:ℝ) * (200:ℕ) = (27:ℕ) by norm_num,
        rpow_natCast]
  refine h.wP.trans ?_
  rw [mul_comm c]
  exact mul_le_mul_of_nonneg_left (p.trans k) h.P0.le

/-- the ceiling for `M` from `M ≤ 1 + PM^b + (PM^b + 2w - 1) R` -/
lemma c8_Mle {a b P q u w M mb c P0 Ri : ℝ} (h : Adm a b P q u w M) (Mb : max 1 M ^ b ≤ mb) (wc : w ≤ c * P)
    (P0' : P ≤ P0) (c0 : 0 ≤ c) (mb0 : 0 ≤ mb) (coef : mb * P0 + 2 * c * P0 - 1 ≤ 0) (Ri0 : 0 ≤ Ri)
    (hR : Ri * (1 - w) ≤ 1 - u) : M ≤ 1 + mb * P0 + (mb * P0 + 2 * c * P0 - 1) * Ri := by
  have w1 : 0 < 1 - w := by linarith [h.wu, h.u1]
  have R0 : Ri ≤ (1 - u) / (1 - w) := (le_div_iff₀ w1).2 hR
  have P0p : 0 ≤ P := h.P0.le
  have M3 := h.M3
  have m1 : P * max 1 M ^ b ≤ mb * P0 := by
    rw [mul_comm mb]; exact mul_le_mul P0' Mb (rpow_nonneg (le_trans zero_le_one (le_max_left _ _)) _) (P0p.trans P0')
  have m2 : w ≤ c * P0 := wc.trans (mul_le_mul_of_nonneg_left P0' c0)
  have R1 : 0 ≤ (1 - u) / (1 - w) := le_trans Ri0 R0
  have m3 : (1 + P * max 1 M ^ b - 2 * (1 - w)) * ((1 - u) / (1 - w))
      ≤ (mb * P0 + 2 * c * P0 - 1) * ((1 - u) / (1 - w)) :=
    mul_le_mul_of_nonneg_right (by linarith) R1
  have m4 := mul_le_mul_of_nonpos_left R0 coef
  linarith

lemma c8_M4 {a b P q u w M : ℝ} (h : Adm a b P q u w M) (b0 : 0 ≤ b) (b1 : b ≤ 0.15) : max 1 M ^ b ≤ 1.232 := by
  have m1 : 1 ≤ max 1 M := le_max_left _ _
  have m4 : max 1 M ≤ 4 := max_le (by norm_num) h.M4
  refine (rpow_le_rpow_of_exponent_le m1 b1).trans ((rpow_le_rpow (by linarith) m4 (by norm_num)).trans ?_)
  refine le_of_pow_le_pow_left₀ (by norm_num : (20:ℕ) ≠ 0) (by norm_num) ?_
  rw [← rpow_natCast ((4:ℝ) ^ (0.15:ℝ)) 20, ← rpow_mul (by norm_num), show (0.15:ℝ) * (20:ℕ) = (3:ℕ) by norm_num,
    rpow_natCast]
  norm_num

/-- `x^e ≤ T` for `x ≤ m`, `e ≤ .15` -/
lemma c8_pow15 {M e m T : ℝ} (e0 : 0 ≤ e) (e1 : e ≤ 0.15) (Mm : M ≤ m) (m1 : 1 ≤ m) (h : 1 + 0.15 * (m - 1) ≤ T) :
    max 1 M ^ e ≤ T := by
  have x1 : 1 ≤ max 1 M := le_max_left _ _
  have xm : max 1 M ≤ m := max_le m1 Mm
  refine (rpow_le_rpow_of_exponent_le x1 e1).trans ((rpow_le_rpow (by linarith) xm (by norm_num)).trans ?_)
  have := rpow_one_add_le_one_add_mul_self (s := m - 1) (by linarith) (p := 0.15) (by norm_num) (by norm_num)
  rw [show 1 + (m - 1) = m by ring] at this
  linarith

/-- `x^e ≤ T` for `x ≤ m`, `e ≤ .15`, by a power check -/
lemma c8_pow3 {M e m T : ℝ} (e0 : 0 ≤ e) (e1 : e ≤ 0.15) (Mm : M ≤ m) (m1 : 1 ≤ m) (T0 : 0 ≤ T)
    (h : m ^ 3 ≤ T ^ 20) : max 1 M ^ e ≤ T := by
  have x1 : 1 ≤ max 1 M := le_max_left _ _
  have xm : max 1 M ≤ m := max_le m1 Mm
  refine (rpow_le_rpow_of_exponent_le x1 e1).trans ((rpow_le_rpow (by linarith) xm (by norm_num)).trans ?_)
  refine le_of_pow_le_pow_left₀ (by norm_num : (20:ℕ) ≠ 0) T0 (le_trans (le_of_eq ?_) h)
  rw [← rpow_natCast (m ^ (0.15:ℝ)) 20, ← rpow_mul (by linarith), show (0.15:ℝ) * (20:ℕ) = (3:ℕ) by norm_num,
    rpow_natCast]

/-- `q ≥ .34` gives `w ≤ 1.21 P` -/
lemma c8_w121 {a b P q u w M : ℝ} (h : Adm a b P q u w M) (ha : 0.85 ≤ a) (ha' : a ≤ 0.87) (hb : 0.118 ≤ b)
    (b1 : b ≤ 0.15) (hq : 0.34 ≤ q) : w ≤ 1.21 * P :=
  c8_w (gs := 0) (ql := 0.34) h ha ha' hb b1 (by norm_num) hq (by linarith [h.u1]) zero_le_one (by norm_num)
    (Or.inl ⟨by norm_num, by norm_num⟩)

/-- the bounds of PAPER.md 4500-4504 (`P ≤ .20`) -/
lemma c8_start {a b P q u w M : ℝ} (h : Adm a b P q u w M) (ha : 0.85 ≤ a) (ha' : a ≤ 0.87) (hb : 0.118 ≤ b)
    (b1 : b ≤ 0.15) (hq : 0.34 ≤ q) (hP : P ≤ 0.20) :
    w ≤ 1.116 * P ∧ 0.489 * (1 - w) ≤ 1 - u ∧ M ≤ 1.039 ∧ (P ≤ 0.15 → M ≤ 0.906) := by
  have w121 := c8_w121 h ha ha' hb b1 hq
  have P0 := h.P0
  have w1 : 0 < 1 - w := by linarith [h.wu, h.u1]
  have g0 : 0 ≤ 1 - u := by linarith [h.u1]
  have M1 : M ≤ 1.247 := by
    have e := c8_Mle (mb := 1.232) (c := 1.21) (P0 := 0.20) (Ri := 0) h (c8_M4 h (by linarith) b1) w121 hP
      (by norm_num) (by norm_num) (by norm_num) le_rfl (by simpa using g0)
    norm_num at e; linarith
  have Mn : M ^ (1 - a) ≤ 1.034 :=
    (rpow_le_rpow h.M0.le (le_max_right 1 M) (by linarith)).trans
      (c8_pow3 (by linarith) (by linarith) M1 (by norm_num) (by norm_num) (by norm_num))
  have R1 : 0.489 * (1 - w) ≤ 1 - u := c8_Rstep (ql := 0.34) h (by norm_num) hq Mn (by norm_num)
  have g370 : 0.370 ≤ 1 - u := by
    have := mul_le_mul_of_nonneg_left (show 0.758 ≤ 1 - w by linarith) (show (0:ℝ) ≤ 0.489 by norm_num)
    linarith
  have wc : w ≤ 1.116 * P := c8_w (gs := 0.370) (ql := 0.34) h ha ha' hb b1 (by norm_num) hq g370 (by norm_num)
    (by norm_num) (Or.inl ⟨by norm_num, by norm_num⟩)
  have Mb : max 1 M ^ b ≤ 1.034 := c8_pow3 (by linarith) b1 M1 (by norm_num) (by norm_num) (by norm_num)
  have M2 : M ≤ 1.039 := by
    have e := c8_Mle (P0 := 0.20) (Ri := 0.489) h Mb wc hP
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) R1
    norm_num at e ⊢; linarith
  refine ⟨wc, R1, M2, fun hP' => ?_⟩
  have e := c8_Mle (P0 := 0.15) (Ri := 0.489) h Mb wc hP'
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) R1
  norm_num at e ⊢; linarith

/-- one iteration of the table: `M ≤ s`, `s^{.13} ≤ y`, `R ≥ q_l/(y - q_l)` -/
lemma c8_iter {a b P q u w M ql P0 Ri s y Rn : ℝ} (h : Adm a b P q u w M) (ha : 0.85 ≤ a) (ha' : a ≤ 0.87)
    (b0 : 0 ≤ b) (hP : P ≤ P0) (wc : w ≤ 1.116 * P) (M1 : M ≤ 1) (ql0 : 0 < ql) (hq : ql ≤ q)
    (hR : Ri * (1 - w) ≤ 1 - u) (Ri0 : 0 ≤ Ri)
    (coef : P0 + 2 * 1.12 * P0 - 1 ≤ 0) (hs : 1 + P0 + (P0 + 2 * 1.12 * P0 - 1) * Ri ≤ s) (s0 : 0 < s) (s1 : s ≤ 1)
    (y0 : 0 < y) (y1 : y ≤ 1)
    (hy : (1 - y) + (1 - y) ^ 2 / (2 * y) ≤ 0.26 * ((1 - s) / (1 + s) + ((1 - s) / (1 + s)) ^ 3 / 3))
    (hRn : Rn * (y - ql) ≤ ql) : Rn * (1 - w) ≤ 1 - u := by
  have Mb : max 1 M ^ b ≤ 1 := by rw [max_eq_left M1, one_rpow]
  have Ms : M ≤ s := by
    have wc' : w ≤ 1.12 * P := by
      have := h.P0
      linarith
    have e := c8_Mle (mb := 1) h Mb wc' hP (by norm_num) zero_le_one (by simpa using coef) Ri0 hR
    simp only [one_mul] at e; linarith
  have key : s ^ (0.13:ℝ) ≤ y := by
    set d := (1 - s) / (1 + s) with hd
    have s1' : (0:ℝ) < 1 + s := by linarith
    have d0 : 0 ≤ d := div_nonneg (by linarith) s1'.le
    have d1 : d < 1 := by rw [hd, div_lt_one s1']; linarith
    have hl := sum_le_hasSum (Finset.range 2) (fun k _ => by positivity)
      (hasSum_log_sub_log_of_abs_lt_one (x := d) (by rw [abs_of_nonneg d0]; exact d1))
    simp only [Finset.sum_range_succ, Finset.sum_range_zero] at hl
    norm_num at hl
    have p1 : 1 + d = 2 / (1 + s) := by rw [hd]; field_simp; ring
    have p2 : 1 - d = 2 * s / (1 + s) := by rw [hd]; field_simp; ring
    have ls : log (1 + d) - log (1 - d) = -log s := by
      rw [p1, p2, log_div two_ne_zero s1'.ne', log_div (mul_pos two_pos s0).ne' s1'.ne', log_mul two_ne_zero s0.ne']
      ring
    rw [ls] at hl
    have ly : -log y ≤ (1 - y) + (1 - y) ^ 2 / (2 * y) := by
      have t0 : 0 ≤ -log y := neg_nonneg.2 (log_nonpos y0.le y1)
      have sh := Real.self_le_sinh_iff.2 t0
      rw [sinh_eq, neg_neg, exp_neg, exp_log y0] at sh
      refine sh.trans_eq ?_
      field_simp; ring
    rw [rpow_def_of_pos s0, ← exp_log y0]
    exact exp_le_exp.2 (by linarith)
  refine c8_Rstep h ql0 hq ?_ hRn
  have n0 : 0 ≤ 1 - a := by linarith
  refine (rpow_le_rpow h.M0.le Ms n0).trans ((rpow_le_rpow_of_exponent_ge s0 s1 (show (0.13:ℝ) ≤ 1 - a by linarith)).trans key)

/-- the end of a row: `g` from `R`, then `w ≤ cP`, then `g` again -/
lemma c8_fin {a b P q u w M ql P0 Rl k gs c gm : ℝ} (h : Adm a b P q u w M) (ha : 0.85 ≤ a) (ha' : a ≤ 0.87)
    (hb : 0.118 ≤ b) (b1 : b ≤ 0.15) (ql0 : 0 < ql) (hq : ql ≤ q) (hP : P ≤ P0) (hR : Rl * (1 - w) ≤ 1 - u)
    (Rl0 : 0 ≤ Rl) (wk : w ≤ k * P) (k0 : 0 ≤ k) (k1 : k * P0 ≤ 1) (hgs : gs ≤ Rl * (1 - k * P0))
    (gs1 : gs ≤ 1) (c0 : 0 ≤ c)
    (hc : (1 ≤ (1 - gs) / ql ∧ ((1 - gs) / ql) ^ 3 ≤ c ^ 17) ∨
      ((1 - gs) / ql ≤ 1 ∧ ((1 - gs) / ql) ^ 27 ≤ c ^ 200))
    (c1 : c * P0 ≤ 1) (hgm : gm ≤ Rl * (1 - k * P0) ∨ gm ≤ Rl * (1 - c * P0)) :
    w ≤ c * P ∧ Rl * (1 - w) ≤ 1 - u ∧ gm ≤ 1 - u := by
  have g1 : Rl * (1 - k * P0) ≤ 1 - u := by
    refine le_trans (mul_le_mul_of_nonneg_left ?_ Rl0) hR
    have := wk.trans (mul_le_mul_of_nonneg_left hP k0)
    linarith
  have wc := c8_w h ha ha' hb b1 ql0 hq (hgs.trans g1) gs1 c0 hc
  refine ⟨wc, hR, ?_⟩
  rcases hgm with e | e
  · exact e.trans g1
  · refine e.trans (le_trans (mul_le_mul_of_nonneg_left ?_ Rl0) hR)
    have := wc.trans (mul_le_mul_of_nonneg_left hP c0)
    linarith

/-! ## (5) -/
/-- `S = ηP - w/2` above the cutoff -/
def c8_S (b P u w Λ δ : ℝ) : ℝ := etaB b (-(Λ - (1 - u) - w + 2 * δ) / 2) * P - w / 2

lemma c8_S5 {b P u w Λ δ r rr Rl c s : ℝ} (hb : 0.118 ≤ b) (b1 : b ≤ 0.15) (P0 : 0 ≤ P)
    (u1 : u ≤ 1) (w0 : 0 ≤ w) (wu : w ≤ u) (L0 : 0.70 ≤ Λ) (L1 : Λ ≤ 0.856) (δ0 : 0 ≤ δ)
    (hδ : 2 * δ ≤ r * (1 - u)) (r0 : 0 ≤ r) (rr0 : r ≤ rr) (rr1 : rr ≤ 1) (hR : Rl * (1 - w) ≤ 1 - u) (Rl0 : 0 ≤ Rl)
    (Rl1 : Rl ≤ 1) (m0 : 0.316 ≤ (1 - rr) * Rl) (m1 : (1 - rr) * Rl ≤ 0.856) (wc : w ≤ c * P)
    (hs : s ≤ 0.835771408 + 0.153357 * ((1 - rr) * Rl) - c / 2) : s * P ≤ c8_S b P u w Λ δ := by
  set m := (1 - rr) * Rl with hm
  have g0 : 0 ≤ 1 - u := by linarith
  have gw : (1 - u) + w ≤ 1 := by linarith
  have key : Λ - (1 - u) - w + 2 * δ ≤ 0.856 - m := by
    have m2 : r * (1 - u) ≤ rr * (1 - u) := mul_le_mul_of_nonneg_right rr0 g0
    have m3 := mul_le_mul_of_nonneg_left hR (show 0 ≤ 1 - rr by linarith)
    have m4 : 0 ≤ w * (1 - (1 - rr) * Rl) := mul_nonneg w0 (by rw [← hm]; linarith)
    have e1 : (1 - rr) * (Rl * (1 - w)) = (1 - rr) * Rl - (1 - rr) * Rl * w := by ring
    have e2 : w * (1 - (1 - rr) * Rl) = w - (1 - rr) * Rl * w := by ring
    rw [e1, ← hm] at m3
    rw [e2, ← hm] at m4
    linarith
  set y := -(Λ - (1 - u) - w + 2 * δ) / 2 with hy
  have yl : -0.43 ≤ y := by rw [hy]; linarith
  have yu : y ≤ 0.40 := by rw [hy]; linarith
  have hH : max (-2 * y) 0 ≤ 0.856 - m := max_le (by rw [hy]; linarith) (by linarith)
  have E := (c8_eta_ge (H := 0.856 - m) hb b1 yl yu hH (by linarith)).1
  have e0 : max (0.856 - m - 0.54) 0 = 0 := max_eq_right (by linarith)
  rw [e0, mul_zero, add_zero] at E
  have b0 : 0 ≤ b := by linarith
  have F : 0.835771408 + 0.153357 * m
      ≤ (1 + 0.36 * b) * (1 - b ^ 2 - b * (0.40 + 0.97 * (0.856 - m))) := by
    set H := 0.40 + 0.97 * (0.856 - m) with hH'
    have H0 : 0.40 ≤ H := by rw [hH']; linarith
    have mono : (1 + 0.36 * 0.15) * (1 - 0.15 ^ 2 - 0.15 * H) ≤ (1 + 0.36 * b) * (1 - b ^ 2 - b * H) := by
      have q : 0 ≤ (0.15 - b) * (H * (1 + 0.36 * (b + 0.15)) + (b + 0.15) + 0.36 * (b ^ 2 + 0.15 * b + 0.15 ^ 2) - 0.36) := by
        refine mul_nonneg (by linarith) ?_
        have t := mul_le_mul H0 (show (1.09:ℝ) ≤ 1 + 0.36 * (b + 0.15) by linarith) (by norm_num) (by linarith)
        have := sq_nonneg b
        linarith
      linear_combination (1:ℝ) * q
    refine le_trans (le_of_eq ?_) mono
    rw [hH']; ring
  have η : 0.835771408 + 0.153357 * m ≤ etaB b y := F.trans E
  have m5 := mul_le_mul_of_nonneg_right η P0
  have m6 := mul_le_mul_of_nonneg_right hs P0
  unfold c8_S
  rw [← hy]
  linear_combination m6 + m5 + (1/2 : ℝ) * wc

/-! ## the table -/
lemma c8_row36_34 {a b P q u w M : ℝ} (h : Adm a b P q u w M) (ha : 0.85 ≤ a) (ha' : a ≤ 0.87) (hb : 0.118 ≤ b)
    (b1 : b ≤ 0.15) (hq : 0.34 ≤ q) (hP : P ≤ 0.036) :
    w ≤ 1.051 * P ∧ 0.58 * (1 - w) ≤ 1 - u ∧ 0.554 ≤ 1 - u := by
  have q34 : (0.34:ℝ) ≤ q := by linarith
  obtain ⟨w1116, _, _, M09⟩ := c8_start h ha ha' hb b1 q34 (by linarith)
  have M1 : M ≤ 1 := by linarith [M09 (by linarith)]
  have b0 : 0 ≤ b := by linarith
  have R0 : 0.515 * (1 - w) ≤ 1 - u := c8_Rstep (ql := 0.34) h (by norm_num) hq
    (rpow_le_one h.M0.le M1 (by linarith)) (by norm_num)
  have R1 : 0.57 * (1 - w) ≤ 1 - u := c8_iter (ql := 0.34) (P0 := 0.036) (s := 0.582) (y := 0.935) h ha ha' b0 hP w1116 M1
    (by norm_num) hq R0 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)
  have R2 : 0.58 * (1 - w) ≤ 1 - u := c8_iter (ql := 0.34) (P0 := 0.036) (s := 0.533) (y := 0.925) h ha ha' b0 hP w1116 M1
    (by norm_num) hq R1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)
  exact c8_fin (ql := 0.34) (P0 := 0.036) (k := 1.21) (gs := 0.554) h ha ha' hb b1 (by norm_num) hq hP R2 (by norm_num)
    (c8_w121 h ha ha' hb b1 q34) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (Or.inl ⟨by norm_num, by norm_num⟩) (by norm_num) (Or.inl (by norm_num))

lemma c8_row36_37 {a b P q u w M : ℝ} (h : Adm a b P q u w M) (ha : 0.85 ≤ a) (ha' : a ≤ 0.87) (hb : 0.118 ≤ b)
    (b1 : b ≤ 0.15) (hq : 0.37 ≤ q) (hP : P ≤ 0.036) :
    w ≤ 1 * P ∧ 0.69 * (1 - w) ≤ 1 - u ∧ 0.659 ≤ 1 - u := by
  have q34 : (0.34:ℝ) ≤ q := by linarith
  obtain ⟨w1116, _, _, M09⟩ := c8_start h ha ha' hb b1 q34 (by linarith)
  have M1 : M ≤ 1 := by linarith [M09 (by linarith)]
  have b0 : 0 ≤ b := by linarith
  have R0 : 0.587 * (1 - w) ≤ 1 - u := c8_Rstep (ql := 0.37) h (by norm_num) hq
    (rpow_le_one h.M0.le M1 (by linarith)) (by norm_num)
  have R1 : 0.67 * (1 - w) ≤ 1 - u := c8_iter (ql := 0.37) (P0 := 0.036) (s := 0.519) (y := 0.922) h ha ha' b0 hP w1116 M1
    (by norm_num) hq R0 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)
  have R2 : 0.69 * (1 - w) ≤ 1 - u := c8_iter (ql := 0.37) (P0 := 0.036) (s := 0.445) (y := 0.904) h ha ha' b0 hP w1116 M1
    (by norm_num) hq R1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)
  exact c8_fin (ql := 0.37) (P0 := 0.036) (k := 1.21) (gs := 0.659) h ha ha' hb b1 (by norm_num) hq hP R2 (by norm_num)
    (c8_w121 h ha ha' hb b1 q34) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (Or.inr ⟨by norm_num, by norm_num⟩) (by norm_num) (Or.inl (by norm_num))

lemma c8_row36_38 {a b P q u w M : ℝ} (h : Adm a b P q u w M) (ha : 0.85 ≤ a) (ha' : a ≤ 0.87) (hb : 0.118 ≤ b)
    (b1 : b ≤ 0.15) (hq : 0.38 ≤ q) (hP : P ≤ 0.036) :
    w ≤ 0.977 * P ∧ 0.72 * (1 - w) ≤ 1 - u ∧ 0.688 ≤ 1 - u := by
  have q34 : (0.34:ℝ) ≤ q := by linarith
  obtain ⟨w1116, _, _, M09⟩ := c8_start h ha ha' hb b1 q34 (by linarith)
  have M1 : M ≤ 1 := by linarith [M09 (by linarith)]
  have b0 : 0 ≤ b := by linarith
  have R0 : 0.612 * (1 - w) ≤ 1 - u := c8_Rstep (ql := 0.38) h (by norm_num) hq
    (rpow_le_one h.M0.le M1 (by linarith)) (by norm_num)
  have R1 : 0.7 * (1 - w) ≤ 1 - u := c8_iter (ql := 0.38) (P0 := 0.036) (s := 0.496) (y := 0.92) h ha ha' b0 hP w1116 M1
    (by norm_num) hq R0 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)
  have R2 : 0.72 * (1 - w) ≤ 1 - u := c8_iter (ql := 0.38) (P0 := 0.036) (s := 0.419) (y := 0.9) h ha ha' b0 hP w1116 M1
    (by norm_num) hq R1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)
  exact c8_fin (ql := 0.38) (P0 := 0.036) (k := 1.21) (gs := 0.688) h ha ha' hb b1 (by norm_num) hq hP R2 (by norm_num)
    (c8_w121 h ha ha' hb b1 q34) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (Or.inr ⟨by norm_num, by norm_num⟩) (by norm_num) (Or.inl (by norm_num))

lemma c8_row75_34 {a b P q u w M : ℝ} (h : Adm a b P q u w M) (ha : 0.85 ≤ a) (ha' : a ≤ 0.87) (hb : 0.118 ≤ b)
    (b1 : b ≤ 0.15) (hq : 0.34 ≤ q) (hP : P ≤ 0.075) :
    w ≤ 1.07 * P ∧ 0.556 * (1 - w) ≤ 1 - u ∧ 0.505 ≤ 1 - u := by
  have q34 : (0.34:ℝ) ≤ q := by linarith
  obtain ⟨w1116, _, _, M09⟩ := c8_start h ha ha' hb b1 q34 (by linarith)
  have M1 : M ≤ 1 := by linarith [M09 (by linarith)]
  have b0 : 0 ≤ b := by linarith
  have R0 : 0.515 * (1 - w) ≤ 1 - u := c8_Rstep (ql := 0.34) h (by norm_num) hq
    (rpow_le_one h.M0.le M1 (by linarith)) (by norm_num)
  have R1 : 0.553 * (1 - w) ≤ 1 - u := c8_iter (ql := 0.34) (P0 := 0.075) (s := 0.686) (y := 0.954) h ha ha' b0 hP w1116 M1
    (by norm_num) hq R0 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)
  have R2 : 0.556 * (1 - w) ≤ 1 - u := c8_iter (ql := 0.34) (P0 := 0.075) (s := 0.657) (y := 0.95) h ha ha' b0 hP w1116 M1
    (by norm_num) hq R1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)
  exact c8_fin (ql := 0.34) (P0 := 0.075) (k := 1.21) (gs := 0.505) h ha ha' hb b1 (by norm_num) hq hP R2 (by norm_num)
    (c8_w121 h ha ha' hb b1 q34) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (Or.inl ⟨by norm_num, by norm_num⟩) (by norm_num) (Or.inl (by norm_num))

lemma c8_row75_38 {a b P q u w M : ℝ} (h : Adm a b P q u w M) (ha : 0.85 ≤ a) (ha' : a ≤ 0.87) (hb : 0.118 ≤ b)
    (b1 : b ≤ 0.15) (hq : 0.38 ≤ q) (hP : P ≤ 0.075) :
    w ≤ 1 * P ∧ 0.683 * (1 - w) ≤ 1 - u ∧ 0.62 ≤ 1 - u := by
  have q34 : (0.34:ℝ) ≤ q := by linarith
  obtain ⟨w1116, _, _, M09⟩ := c8_start h ha ha' hb b1 q34 (by linarith)
  have M1 : M ≤ 1 := by linarith [M09 (by linarith)]
  have b0 : 0 ≤ b := by linarith
  have R0 : 0.612 * (1 - w) ≤ 1 - u := c8_Rstep (ql := 0.38) h (by norm_num) hq
    (rpow_le_one h.M0.le M1 (by linarith)) (by norm_num)
  have R1 : 0.676 * (1 - w) ≤ 1 - u := c8_iter (ql := 0.38) (P0 := 0.075) (s := 0.612) (y := 0.941) h ha ha' b0 hP w1116 M1
    (by norm_num) hq R0 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)
  have R2 : 0.683 * (1 - w) ≤ 1 - u := c8_iter (ql := 0.38) (P0 := 0.075) (s := 0.564) (y := 0.932) h ha ha' b0 hP w1116 M1
    (by norm_num) hq R1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)
  exact c8_fin (ql := 0.38) (P0 := 0.075) (k := 1.21) (gs := 0.62) h ha ha' hb b1 (by norm_num) hq hP R2 (by norm_num)
    (c8_w121 h ha ha' hb b1 q34) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (Or.inl ⟨by norm_num, by norm_num⟩) (by norm_num) (Or.inl (by norm_num))

lemma c8_row75_39 {a b P q u w M : ℝ} (h : Adm a b P q u w M) (ha : 0.85 ≤ a) (ha' : a ≤ 0.87) (hb : 0.118 ≤ b)
    (b1 : b ≤ 0.15) (hq : 0.39 ≤ q) (hP : P ≤ 0.075) :
    w ≤ 0.983 * P ∧ 0.726 * (1 - w) ≤ 1 - u ∧ 0.66 ≤ 1 - u := by
  have q34 : (0.34:ℝ) ≤ q := by linarith
  obtain ⟨w1116, _, _, M09⟩ := c8_start h ha ha' hb b1 q34 (by linarith)
  have M1 : M ≤ 1 := by linarith [M09 (by linarith)]
  have b0 : 0 ≤ b := by linarith
  have R0 : 0.639 * (1 - w) ≤ 1 - u := c8_Rstep (ql := 0.39) h (by norm_num) hq
    (rpow_le_one h.M0.le M1 (by linarith)) (by norm_num)
  have R1 : 0.712 * (1 - w) ≤ 1 - u := c8_iter (ql := 0.39) (P0 := 0.075) (s := 0.592) (y := 0.937) h ha ha' b0 hP w1116 M1
    (by norm_num) hq R0 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)
  have R2 : 0.726 * (1 - w) ≤ 1 - u := c8_iter (ql := 0.39) (P0 := 0.075) (s := 0.537) (y := 0.925) h ha ha' b0 hP w1116 M1
    (by norm_num) hq R1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)
  exact c8_fin (ql := 0.39) (P0 := 0.075) (k := 1.21) (gs := 0.66) h ha ha' hb b1 (by norm_num) hq hP R2 (by norm_num)
    (c8_w121 h ha ha' hb b1 q34) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (Or.inr ⟨by norm_num, by norm_num⟩) (by norm_num) (Or.inl (by norm_num))

lemma c8_row110_34 {a b P q u w M : ℝ} (h : Adm a b P q u w M) (ha : 0.85 ≤ a) (ha' : a ≤ 0.87) (hb : 0.118 ≤ b)
    (b1 : b ≤ 0.15) (hq : 0.34 ≤ q) (hP : P ≤ 0.11) :
    w ≤ 1.09 * P ∧ 0.534 * (1 - w) ≤ 1 - u ∧ 0.46 ≤ 1 - u := by
  have q34 : (0.34:ℝ) ≤ q := by linarith
  obtain ⟨w1116, _, _, M09⟩ := c8_start h ha ha' hb b1 q34 (by linarith)
  have M1 : M ≤ 1 := by linarith [M09 (by linarith)]
  have b0 : 0 ≤ b := by linarith
  have R0 : 0.515 * (1 - w) ≤ 1 - u := c8_Rstep (ql := 0.34) h (by norm_num) hq
    (rpow_le_one h.M0.le M1 (by linarith)) (by norm_num)
  have R1 : 0.534 * (1 - w) ≤ 1 - u := c8_iter (ql := 0.34) (P0 := 0.11) (s := 0.779) (y := 0.972) h ha ha' b0 hP w1116 M1
    (by norm_num) hq R0 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)
  exact c8_fin (ql := 0.34) (P0 := 0.11) (k := 1.21) (gs := 0.46) h ha ha' hb b1 (by norm_num) hq hP R1 (by norm_num)
    (c8_w121 h ha ha' hb b1 q34) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (Or.inl ⟨by norm_num, by norm_num⟩) (by norm_num) (Or.inl (by norm_num))

lemma c8_row110_39 {a b P q u w M : ℝ} (h : Adm a b P q u w M) (ha : 0.85 ≤ a) (ha' : a ≤ 0.87) (hb : 0.118 ≤ b)
    (b1 : b ≤ 0.15) (hq : 0.39 ≤ q) (hP : P ≤ 0.11) :
    w ≤ 1.005 * P ∧ 0.695 * (1 - w) ≤ 1 - u ∧ 0.602 ≤ 1 - u := by
  have q34 : (0.34:ℝ) ≤ q := by linarith
  obtain ⟨w1116, _, _, M09⟩ := c8_start h ha ha' hb b1 q34 (by linarith)
  have M1 : M ≤ 1 := by linarith [M09 (by linarith)]
  have b0 : 0 ≤ b := by linarith
  have R0 : 0.639 * (1 - w) ≤ 1 - u := c8_Rstep (ql := 0.39) h (by norm_num) hq
    (rpow_le_one h.M0.le M1 (by linarith)) (by norm_num)
  have R1 : 0.688 * (1 - w) ≤ 1 - u := c8_iter (ql := 0.39) (P0 := 0.11) (s := 0.699) (y := 0.956) h ha ha' b0 hP w1116 M1
    (by norm_num) hq R0 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)
  have R2 : 0.695 * (1 - w) ≤ 1 - u := c8_iter (ql := 0.39) (P0 := 0.11) (s := 0.668) (y := 0.95) h ha ha' b0 hP w1116 M1
    (by norm_num) hq R1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)
  exact c8_fin (ql := 0.39) (P0 := 0.11) (k := 1.21) (gs := 0.602) h ha ha' hb b1 (by norm_num) hq hP R2 (by norm_num)
    (c8_w121 h ha ha' hb b1 q34) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (Or.inl ⟨by norm_num, by norm_num⟩) (by norm_num) (Or.inl (by norm_num))

lemma c8_row110_40 {a b P q u w M : ℝ} (h : Adm a b P q u w M) (ha : 0.85 ≤ a) (ha' : a ≤ 0.87) (hb : 0.118 ≤ b)
    (b1 : b ≤ 0.15) (hq : 0.4 ≤ q) (hP : P ≤ 0.11) :
    w ≤ 0.986 * P ∧ 0.73 * (1 - w) ≤ 1 - u ∧ 0.644 ≤ 1 - u := by
  have q34 : (0.34:ℝ) ≤ q := by linarith
  obtain ⟨w1116, _, _, M09⟩ := c8_start h ha ha' hb b1 q34 (by linarith)
  have M1 : M ≤ 1 := by linarith [M09 (by linarith)]
  have b0 : 0 ≤ b := by linarith
  have R0 : 2/3 * (1 - w) ≤ 1 - u := c8_Rstep (ql := 0.4) h (by norm_num) hq
    (rpow_le_one h.M0.le M1 (by linarith)) (by norm_num)
  have R1 : 0.722 * (1 - w) ≤ 1 - u := c8_iter (ql := 0.4) (P0 := 0.11) (s := 0.682) (y := 0.954) h ha ha' b0 hP w1116 M1
    (by norm_num) hq R0 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)
  have R2 : 0.73 * (1 - w) ≤ 1 - u := c8_iter (ql := 0.4) (P0 := 0.11) (s := 0.646) (y := 0.947) h ha ha' b0 hP w1116 M1
    (by norm_num) hq R1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)
  exact c8_fin (ql := 0.4) (P0 := 0.11) (k := 1.116) (gs := 0.64) h ha ha' hb b1 (by norm_num) hq hP R2 (by norm_num)
    w1116 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (Or.inr ⟨by norm_num, by norm_num⟩) (by norm_num) (Or.inr (by norm_num))

lemma c8_row150_34 {a b P q u w M : ℝ} (h : Adm a b P q u w M) (ha : 0.85 ≤ a) (ha' : a ≤ 0.87) (hb : 0.118 ≤ b)
    (b1 : b ≤ 0.15) (hq : 0.34 ≤ q) (hP : P ≤ 0.15) :
    w ≤ 1.1 * P ∧ 0.515 * (1 - w) ≤ 1 - u ∧ 0.42 ≤ 1 - u := by
  have q34 : (0.34:ℝ) ≤ q := by linarith
  obtain ⟨w1116, _, _, M09⟩ := c8_start h ha ha' hb b1 q34 (by linarith)
  have M1 : M ≤ 1 := by linarith [M09 (by linarith)]
  have b0 : 0 ≤ b := by linarith
  have R0 : 0.515 * (1 - w) ≤ 1 - u := c8_Rstep (ql := 0.34) h (by norm_num) hq
    (rpow_le_one h.M0.le M1 (by linarith)) (by norm_num)
  exact c8_fin (ql := 0.34) (P0 := 0.15) (k := 1.21) (gs := 0.42) h ha ha' hb b1 (by norm_num) hq hP R0 (by norm_num)
    (c8_w121 h ha ha' hb b1 q34) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (Or.inl ⟨by norm_num, by norm_num⟩) (by norm_num) (Or.inl (by norm_num))

lemma c8_row150_39 {a b P q u w M : ℝ} (h : Adm a b P q u w M) (ha : 0.85 ≤ a) (ha' : a ≤ 0.87) (hb : 0.118 ≤ b)
    (b1 : b ≤ 0.15) (hq : 0.39 ≤ q) (hP : P ≤ 0.15) :
    w ≤ 1.03 * P ∧ 0.66 * (1 - w) ≤ 1 - u ∧ 0.54 ≤ 1 - u := by
  have q34 : (0.34:ℝ) ≤ q := by linarith
  obtain ⟨w1116, _, _, M09⟩ := c8_start h ha ha' hb b1 q34 (by linarith)
  have M1 : M ≤ 1 := by linarith [M09 (by linarith)]
  have b0 : 0 ≤ b := by linarith
  have R0 : 0.639 * (1 - w) ≤ 1 - u := c8_Rstep (ql := 0.39) h (by norm_num) hq
    (rpow_le_one h.M0.le M1 (by linarith)) (by norm_num)
  have R1 : 0.66 * (1 - w) ≤ 1 - u := c8_iter (ql := 0.39) (P0 := 0.15) (s := 0.822) (y := 0.978) h ha ha' b0 hP w1116 M1
    (by norm_num) hq R0 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)
  exact c8_fin (ql := 0.39) (P0 := 0.15) (k := 1.21) (gs := 0.54) h ha ha' hb b1 (by norm_num) hq hP R1 (by norm_num)
    (c8_w121 h ha ha' hb b1 q34) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (Or.inl ⟨by norm_num, by norm_num⟩) (by norm_num) (Or.inl (by norm_num))

lemma c8_row150_41 {a b P q u w M : ℝ} (h : Adm a b P q u w M) (ha : 0.85 ≤ a) (ha' : a ≤ 0.87) (hb : 0.118 ≤ b)
    (b1 : b ≤ 0.15) (hq : 0.41 ≤ q) (hP : P ≤ 0.15) :
    w ≤ 1 * P ∧ 0.729 * (1 - w) ≤ 1 - u ∧ 0.615 ≤ 1 - u := by
  have q34 : (0.34:ℝ) ≤ q := by linarith
  obtain ⟨w1116, _, _, M09⟩ := c8_start h ha ha' hb b1 q34 (by linarith)
  have M1 : M ≤ 1 := by linarith [M09 (by linarith)]
  have b0 : 0 ≤ b := by linarith
  have R0 : 0.694 * (1 - w) ≤ 1 - u := c8_Rstep (ql := 0.41) h (by norm_num) hq
    (rpow_le_one h.M0.le M1 (by linarith)) (by norm_num)
  have R1 : 0.729 * (1 - w) ≤ 1 - u := c8_iter (ql := 0.41) (P0 := 0.15) (s := 0.794) (y := 0.972) h ha ha' b0 hP w1116 M1
    (by norm_num) hq R0 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)
  exact c8_fin (ql := 0.41) (P0 := 0.15) (k := 1.116) (gs := 0.606) h ha ha' hb b1 (by norm_num) hq hP R1 (by norm_num)
    w1116 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (Or.inr ⟨by norm_num, by norm_num⟩) (by norm_num) (Or.inr (by norm_num))

/-- the last two rows, `P ≤ .20` -/
lemma c8_row200 {a b P q u w M : ℝ} (h : Adm a b P q u w M) (ha : 0.85 ≤ a) (ha' : a ≤ 0.87) (hb : 0.118 ≤ b)
    (b1 : b ≤ 0.15) (hq : 0.34 ≤ q) (hP : P ≤ 0.20) :
    (w ≤ 1.11 * P ∧ 0.512 * (1 - w) ≤ 1 - u ∧ 0.398 ≤ 1 - u) ∧
    (0.39 ≤ q → w ≤ 1.05 * P ∧ 0.639 * (1 - w) ≤ 1 - u ∧ 0.500 ≤ 1 - u) := by
  obtain ⟨wc, _, M2, _⟩ := c8_start h ha ha' hb b1 hq hP
  have b0 : 0 ≤ b := by linarith
  have P0 := h.P0
  have Mb : max 1 M ^ b ≤ 1.00585 := c8_pow15 b0 b1 M2 (by norm_num) (by norm_num)
  have Mn : M ^ (1 - a) ≤ 1.00585 := (rpow_le_rpow h.M0.le (le_max_right 1 M) (by linarith)).trans
    (c8_pow15 (by linarith) (by linarith) M2 (by norm_num) (by norm_num))
  have M202 : ∀ R : ℝ, 0 ≤ R → R * (1 - w) ≤ 1 - u → M ≤ 1.202 - 0.35 * R := fun R R0 hR => by
    have e := c8_Mle (P0 := 0.20) h Mb wc hP (by norm_num) (by norm_num) (by norm_num) R0 hR
    norm_num at e; linarith
  constructor
  · have R1 : 0.51 * (1 - w) ≤ 1 - u := c8_Rstep (ql := 0.34) h (by norm_num) hq Mn (by norm_num)
    have M3 : M ≤ 1.024 := by linarith [M202 0.51 (by norm_num) R1]
    have R2 : 0.512 * (1 - w) ≤ 1 - u := c8_Rstep (ql := 0.34) (y := 1.0036) h (by norm_num) hq
      ((rpow_le_rpow h.M0.le (le_max_right 1 M) (by linarith)).trans
        (c8_pow15 (by linarith) (by linarith) M3 (by norm_num) (by norm_num))) (by norm_num)
    exact c8_fin (ql := 0.34) (P0 := 0.20) (k := 1.116) (gs := 0.397) h ha ha' hb b1 (by norm_num) hq hP R2
      (by norm_num) wc (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (Or.inl ⟨by norm_num, by norm_num⟩) (by norm_num) (Or.inr (by norm_num))
  · intro hq'
    have R1 : 0.63 * (1 - w) ≤ 1 - u := c8_Rstep (ql := 0.39) h (by norm_num) hq' Mn (by norm_num)
    have M3 : M ≤ 1 := by linarith [M202 0.63 (by norm_num) R1]
    have R2 : 0.639 * (1 - w) ≤ 1 - u := c8_Rstep (ql := 0.39) h (by norm_num) hq'
      (rpow_le_one h.M0.le M3 (by linarith)) (by norm_num)
    exact c8_fin (ql := 0.39) (P0 := 0.20) (k := 1.116) (gs := 0.496) h ha ha' hb b1 (by norm_num) hq' hP R2
      (by norm_num) wc (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (Or.inl ⟨by norm_num, by norm_num⟩) (by norm_num) (Or.inr (by norm_num))

end
end Smol1
