import Pos.R7P5
import Pos.R8
/-! R7, paper section 6: the comparison at zero slope (smaller gaps). -/
open Real Set
namespace Smol1
noncomputable section

/-- `T` of section 4 -/
def r7Tn (d n q : ℝ) : ℝ := n / (n + d) * exp (0.24 * d) * (q / 0.48) ^ (d / n)

lemma r7Tn_eq (a d q : ℝ) : r7T a d q = r7Tn d (1 - a) q := rfl

/-- replace `n` by a smaller `N` -/
lemma r7_TN {d n N q : ℝ} (d0 : 0 ≤ d) (N0 : 0 < N) (Nn : N ≤ n) (q0 : 0 < q) (q1 : q ≤ 0.48) :
    r7Tn d N q ≤ r7Tn d n q := by
  have n0 : 0 < n := N0.trans_le Nn
  have u : 0 < q / 0.48 := div_pos q0 (by norm_num)
  have u1 : q / 0.48 ≤ 1 := by rw [div_le_one (by norm_num)]; exact q1
  have h1 : N / (N + d) ≤ n / (n + d) := by
    rw [div_le_div_iff₀ (by linarith) (by linarith)]
    have := mul_le_mul_of_nonneg_right Nn d0
    linarith only [this]
  have h2 : (q / 0.48) ^ (d / N) ≤ (q / 0.48) ^ (d / n) :=
    rpow_le_rpow_of_exponent_ge u u1 (div_le_div_of_nonneg_left d0 N0 Nn)
  exact mul_le_mul (mul_le_mul_of_nonneg_right h1 (exp_pos _).le) h2 (rpow_nonneg u.le _)
    (mul_nonneg (div_nonneg n0.le (by linarith)) (exp_pos _).le)

lemma r7Tn_nonneg {d n q : ℝ} (d0 : 0 ≤ d) (n0 : 0 < n) (q0 : 0 ≤ q) : 0 ≤ r7Tn d n q :=
  mul_nonneg (mul_nonneg (div_nonneg n0.le (by linarith)) (exp_pos _).le)
    (rpow_nonneg (div_nonneg q0 (by norm_num)) _)

/-- the weighted AM-GM step: positivity of the logarithmic expression suffices -/
lemma r7_amgm {d N q E0 U D : ℝ} (d0 : 0 < d) (N0 : 0 < N) (q0 : 0 < q) (E00 : 0 < E0) (U0 : 0 < U) (D0 : 0 < D)
    (h : 0 < N * log (E0 / D) + 0.24 * N * d + d * log (U * d * (N + d) / (0.48 * D))) :
    D < E0 * r7Tn d N q + U * d ^ 2 / q := by
  have s : 0 < N + d := by linarith
  have u : 0 < q / 0.48 := div_pos q0 (by norm_num)
  obtain ⟨x, hx⟩ : ∃ x, x = E0 * exp (0.24 * d) * (q / 0.48) ^ (d / N) := ⟨_, rfl⟩
  obtain ⟨y, hy⟩ : ∃ y, y = U * d * (N + d) / q := ⟨_, rfl⟩
  have x0 : 0 < x := by rw [hx]; exact mul_pos (mul_pos E00 (exp_pos _)) (rpow_pos_of_pos u _)
  have y0 : 0 < y := by rw [hy]; exact div_pos (mul_pos (mul_pos U0 d0) s) q0
  have am := Real.geom_mean_le_arith_mean2_weighted (w₁ := N / (N + d)) (w₂ := d / (N + d)) (p₁ := x) (p₂ := y)
    (div_nonneg N0.le s.le) (div_nonneg d0.le s.le) x0.le y0.le (by rw [← add_div, div_self s.ne'])
  have e : N / (N + d) * x + d / (N + d) * y = E0 * r7Tn d N q + U * d ^ 2 / q := by
    rw [hx, hy]; unfold r7Tn; have := s.ne'; have := q0.ne'; field_simp
  rw [e] at am
  refine lt_of_lt_of_le ?_ am
  rw [rpow_def_of_pos x0, rpow_def_of_pos y0, ← exp_add]
  refine (log_lt_iff_lt_exp D0).1 ?_
  have lx : log x = log E0 + 0.24 * d + d / N * (log q - log 0.48) := by
    rw [hx, log_mul (mul_pos E00 (exp_pos _)).ne' (rpow_pos_of_pos u _).ne', log_mul E00.ne' (exp_pos _).ne', log_exp,
      log_rpow u, log_div q0.ne' (by norm_num)]
  have ly : log y = log U + log d + log (N + d) - log q := by
    rw [hy, log_div (mul_pos (mul_pos U0 d0) s).ne' q0.ne', log_mul (mul_pos U0 d0).ne' s.ne', log_mul U0.ne' d0.ne']
  have l1 : log (E0 / D) = log E0 - log D := log_div E00.ne' D0.ne'
  have l2 : log (U * d * (N + d) / (0.48 * D)) = log U + log d + log (N + d) - log 0.48 - log D := by
    rw [log_div (mul_pos (mul_pos U0 d0) s).ne' (mul_pos (by norm_num) D0).ne', log_mul (mul_pos U0 d0).ne' s.ne',
      log_mul U0.ne' d0.ne', log_mul (by norm_num) D0.ne']
    ring
  have key : log x * (N / (N + d)) + log y * (d / (N + d))
      = log D + (N * log (E0 / D) + 0.24 * N * d + d * log (U * d * (N + d) / (0.48 * D))) / (N + d) := by
    rw [lx, ly, l1, l2]; have := s.ne'; have := N0.ne'; field_simp; ring
  rw [key]
  have := div_pos h s
  linarith

/-- the tangent of `d log (d (N + d))` -/
lemma r7_dl {d d0 N : ℝ} (d00 : 0 < d0) (d1 : 0 < d) (N0 : 0 < N) :
    d0 * log (d0 * (N + d0)) + (log (d0 * (N + d0)) + 1 + d0 / (N + d0)) * (d - d0) ≤ d * log (d * (N + d)) := by
  have s : 0 < N + d := by linarith
  have s0 : 0 < N + d0 := by linarith
  rw [log_mul d00.ne' s0.ne', log_mul d1.ne' s.ne']
  have h1 : d * log d0 + d - d0 ≤ d * log d := by
    have := log_le_sub_one_of_pos (div_pos d00 d1)
    rw [log_div d00.ne' d1.ne'] at this
    have k := mul_le_mul_of_nonneg_left this d1.le
    have e : d * (d0 / d - 1) = d0 - d := by have := d1.ne'; field_simp
    linarith only [k, e]
  have h2 : d * log (N + d0) + d * (d - d0) / (N + d) ≤ d * log (N + d) := by
    have := log_le_sub_one_of_pos (div_pos s0 s)
    rw [log_div s0.ne' s.ne'] at this
    have k := mul_le_mul_of_nonneg_left this d1.le
    have e : d * ((N + d0) / (N + d) - 1) = -(d * (d - d0) / (N + d)) := by have := s.ne'; field_simp; ring
    linarith only [k, e]
  have h3 : d0 * (d - d0) / (N + d0) ≤ d * (d - d0) / (N + d) := by
    rw [div_le_div_iff₀ s0 s]
    have := mul_nonneg N0.le (sq_nonneg (d - d0))
    linarith only [this]
  have e : d0 / (N + d0) * (d - d0) = d0 * (d - d0) / (N + d0) := by ring
  linarith only [h1, h2, h3, e]

/-- convexity in `d`: the value and the slope at `d₀` suffice -/
lemma r7_conv {d d0 dm N E0 U D al bl bu σ : ℝ} (dm0 : 0 < dm) (dd : dm ≤ d) (dd0 : d ≤ d0) (N0 : 0 < N)
    (U0 : 0 < U) (D0 : 0 < D)
    (hA : al ≤ log (E0 / D)) (hB0 : bl ≤ log (0.48 * D / (U * d0 * (N + d0))))
    (hB1 : log (0.48 * D / (U * d0 * (N + d0))) ≤ bu)
    (σ0 : 0 ≤ σ) (hσ : 0.24 * N - bl + 1 + d0 / (N + d0) ≤ σ)
    (hv : 0 < N * al + 0.24 * N * d0 - d0 * bu - σ * (d0 - dm)) :
    0 < N * log (E0 / D) + 0.24 * N * d + d * log (U * d * (N + d) / (0.48 * D)) := by
  have d00 : 0 < d0 := dm0.trans_le (dd.trans dd0)
  have d1 : 0 < d := dm0.trans_le dd
  have e : ∀ x : ℝ, 0 < x → log (U * x * (N + x) / (0.48 * D)) = log U - log (0.48 * D) + log (x * (N + x)) := by
    intro x x0
    have p : 0 < x * (N + x) := mul_pos x0 (by linarith)
    have e1 : U * x * (N + x) = U * (x * (N + x)) := by ring
    rw [e1, log_div (mul_pos U0 p).ne' (mul_pos (by norm_num) D0).ne', log_mul U0.ne' p.ne']; ring
  have eB : log (0.48 * D / (U * d0 * (N + d0))) = -(log U - log (0.48 * D) + log (d0 * (N + d0))) := by
    rw [← e d0 d00, ← log_inv, inv_div]
  rw [e d d1]
  rw [eB] at hB0 hB1
  have t := r7_dl d00 d1 N0
  have A := mul_le_mul_of_nonneg_left hA N0.le
  have B := mul_le_mul_of_nonneg_left (show -bu ≤ log U - log (0.48 * D) + log (d0 * (N + d0)) by linarith) d00.le
  have S : 0.24 * N + (log U - log (0.48 * D) + log (d0 * (N + d0))) + 1 + d0 / (N + d0) ≤ σ := by linarith
  have C := mul_le_mul_of_nonneg_right S (sub_nonneg.2 dd0)
  have E := mul_le_mul_of_nonneg_left (show d0 - d ≤ d0 - dm by linarith) σ0
  linarith only [t, A, B, C, E, hv]

/-! ## the six rows of the table of section 6: `log` expression -/
lemma r7_row1 {d : ℝ} (d0 : 0.1 ≤ d) (d1 : d ≤ 1 / 7) : 0 < 3 / 7 * log (0.93 / 0.359) + 0.24 * (3 / 7) * d
    + d * log (0.15 * d * (3 / 7 + d) / (0.48 * 0.359)) :=
  r7_conv (dm := 0.1) (d0 := 1 / 7) (al := 0.95) (bl := 2.64) (bu := 2.65) (σ := 0) (by norm_num) d0 d1 (by norm_num)
    (by norm_num) (by norm_num)
    (r8_lg (r := 0.95) (by norm_num) 0 (by norm_num) (by norm_num) (by norm_num)
      (by norm_num [Finset.sum_range_succ, Nat.factorial]))
    (r8_lg (r := 0.64) (by norm_num) 2 (by norm_num) (by norm_num) (by norm_num)
      (by norm_num [Finset.sum_range_succ, Nat.factorial]))
    (r8_lg' (r := 0.65) (by norm_num) 2 (by norm_num) (by norm_num) (by norm_num [Finset.sum_range_succ, Nat.factorial]))
    le_rfl (by norm_num) (by norm_num)
lemma r7_row2 {d : ℝ} (d0 : 0.1 ≤ d) (d1 : d ≤ 1 / 7) : 0 < 3 / 7 * log (0.77 / 0.2) + 0.24 * (3 / 7) * d
    + d * log (0.15 * d * (3 / 7 + d) / (0.48 * 0.2)) :=
  r7_conv (dm := 0.1) (d0 := 1 / 7) (al := 1.34) (bl := 2.05) (bu := 2.07) (σ := 0) (by norm_num) d0 d1 (by norm_num)
    (by norm_num) (by norm_num)
    (r8_lg (r := 0.34) (by norm_num) 1 (by norm_num) (by norm_num) (by norm_num)
      (by norm_num [Finset.sum_range_succ, Nat.factorial]))
    (r8_lg (r := 0.05) (by norm_num) 2 (by norm_num) (by norm_num) (by norm_num)
      (by norm_num [Finset.sum_range_succ, Nat.factorial]))
    (r8_lg' (r := 0.07) (by norm_num) 2 (by norm_num) (by norm_num) (by norm_num [Finset.sum_range_succ, Nat.factorial]))
    le_rfl (by norm_num) (by norm_num)
lemma r7_row3 {d : ℝ} (d0 : 0.1375 ≤ d) (d1 : d ≤ 0.24) : 0 < 0.4 * log (0.94 / 0.412) + 0.24 * 0.4 * d
    + d * log (0.3 * d * (0.4 + d) / (0.48 * 0.412)) :=
  r7_conv (dm := 0.1375) (d0 := 0.24) (al := 0.8245) (bl := 1.455) (bu := 1.458) (σ := 0.02) (by norm_num) d0 d1
    (by norm_num) (by norm_num) (by norm_num)
    (r8_lg (r := 0.8245) (by norm_num) 0 (by norm_num) (by norm_num) (by norm_num)
      (by norm_num [Finset.sum_range_succ, Nat.factorial]))
    (r8_lg (r := 0.455) (by norm_num) 1 (by norm_num) (by norm_num) (by norm_num)
      (by norm_num [Finset.sum_range_succ, Nat.factorial]))
    (r8_lg' (r := 0.458) (by norm_num) 1 (by norm_num) (by norm_num) (by norm_num [Finset.sum_range_succ, Nat.factorial]))
    (by norm_num) (by norm_num) (by norm_num)
lemma r7_row4 {d : ℝ} (d0 : 0.1375 ≤ d) (d1 : d ≤ 0.24) : 0 < 0.4 * log (1.03 / 0.414) + 0.24 * 0.4 * d
    + d * log (0.28 * d * (0.4 + d) / (0.48 * 0.414)) :=
  r7_conv (dm := 0.1375) (d0 := 0.24) (al := 0.91) (bl := 1.52) (bu := 1.54) (σ := 0) (by norm_num) d0 d1
    (by norm_num) (by norm_num) (by norm_num)
    (r8_lg (r := 0.91) (by norm_num) 0 (by norm_num) (by norm_num) (by norm_num)
      (by norm_num [Finset.sum_range_succ, Nat.factorial]))
    (r8_lg (r := 0.52) (by norm_num) 1 (by norm_num) (by norm_num) (by norm_num)
      (by norm_num [Finset.sum_range_succ, Nat.factorial]))
    (r8_lg' (r := 0.54) (by norm_num) 1 (by norm_num) (by norm_num) (by norm_num [Finset.sum_range_succ, Nat.factorial]))
    le_rfl (by norm_num) (by norm_num)
lemma r7_row5 {d : ℝ} (d0 : 0.1375 ≤ d) (d1 : d ≤ 0.24) : 0 < 0.4 * log (0.77 / 0.293) + 0.24 * 0.4 * d
    + d * log (0.2 * d * (0.4 + d) / (0.48 * 0.293)) :=
  r7_conv (dm := 0.1375) (d0 := 0.24) (al := 0.96) (bl := 1.51) (bu := 1.53) (σ := 0) (by norm_num) d0 d1
    (by norm_num) (by norm_num) (by norm_num)
    (r8_lg (r := 0.96) (by norm_num) 0 (by norm_num) (by norm_num) (by norm_num)
      (by norm_num [Finset.sum_range_succ, Nat.factorial]))
    (r8_lg (r := 0.51) (by norm_num) 1 (by norm_num) (by norm_num) (by norm_num)
      (by norm_num [Finset.sum_range_succ, Nat.factorial]))
    (r8_lg' (r := 0.53) (by norm_num) 1 (by norm_num) (by norm_num) (by norm_num [Finset.sum_range_succ, Nat.factorial]))
    le_rfl (by norm_num) (by norm_num)
lemma r7_row6 {d : ℝ} (d0 : 0.1375 ≤ d) (d1 : d ≤ 0.24) : 0 < 0.4 * log (1.03 / 0.351) + 0.24 * 0.4 * d
    + d * log (0.24 * d * (0.4 + d) / (0.48 * 0.351)) :=
  r7_conv (dm := 0.1375) (d0 := 0.24) (al := 1.07) (bl := 1.5) (bu := 1.53) (σ := 0) (by norm_num) d0 d1
    (by norm_num) (by norm_num) (by norm_num)
    (r8_lg (r := 0.07) (by norm_num) 1 (by norm_num) (by norm_num) (by norm_num)
      (by norm_num [Finset.sum_range_succ, Nat.factorial]))
    (r8_lg (r := 0.5) (by norm_num) 1 (by norm_num) (by norm_num) (by norm_num)
      (by norm_num [Finset.sum_range_succ, Nat.factorial]))
    (r8_lg' (r := 0.53) (by norm_num) 1 (by norm_num) (by norm_num) (by norm_num [Finset.sum_range_succ, Nat.factorial]))
    le_rfl (by norm_num) (by norm_num)

/-- `R + P q ≥ U d² / q - V d` -/
lemma r7_disc {d q R P φ U V : ℝ} (d0 : 0 ≤ d) (q0 : 0 < q) (R0 : 0 ≤ R)
    (hR : 0.79 * q ≤ d → φ * (d - 0.79 * q) ^ 2 / q ≤ R) (Uφ : U < φ) (U0 : 0 ≤ U) (V0 : 0 ≤ V) (P0 : 0 ≤ P)
    (disc : (2 * 0.79 * φ - V) ^ 2 ≤ 4 * (φ - U) * (0.79 ^ 2 * φ + P)) (cv : 0.79 ^ 2 * U - 0.79 * V ≤ P) :
    U * d ^ 2 / q - V * d ≤ R + P * q := by
  rcases le_or_gt (0.79 * q) d with c | c
  · refine le_trans ?_ (add_le_add_left (hR c) _)
    have key : 0 ≤ (φ - U) * d ^ 2 - (2 * 0.79 * φ - V) * d * q + (0.79 ^ 2 * φ + P) * q ^ 2 := by
      have h4 : 0 < 4 * (φ - U) := by linarith
      refine nonneg_of_mul_nonneg_right (a := 4 * (φ - U)) ?_ h4
      have s := sq_nonneg (2 * (φ - U) * d - (2 * 0.79 * φ - V) * q)
      have m := mul_le_mul_of_nonneg_right disc (sq_nonneg q)
      linarith only [s, m]
    have e : φ * (d - 0.79 * q) ^ 2 / q + P * q - (U * d ^ 2 / q - V * d)
        = ((φ - U) * d ^ 2 - (2 * 0.79 * φ - V) * d * q + (0.79 ^ 2 * φ + P) * q ^ 2) / q := by
      have := q0.ne'; field_simp; ring
    have := div_nonneg key q0.le
    linarith only [e, this]
  · have e : U * d ^ 2 / q - V * d = d * (U * (d / q) - V) := by have := q0.ne'; field_simp
    have t : d / q ≤ 0.79 := by rw [div_le_iff₀ q0]; linarith
    rw [e]
    rcases le_total (U * (d / q) - V) 0 with k | k
    · exact (mul_nonpos_of_nonneg_of_nonpos d0 k).trans (add_nonneg R0 (mul_nonneg P0 q0.le))
    · have k2 : U * (d / q) - V ≤ U * 0.79 - V := by
        have := mul_le_mul_of_nonneg_left t U0; linarith
      have m := mul_le_mul c.le k2 k (mul_nonneg (by norm_num) q0.le)
      have m2 := mul_le_mul_of_nonneg_right cv q0.le
      linarith only [m, m2, R0]

/-- one row of the table: `R + P q + E T` exceeds the target -/
lemma r7_Zrow {d n N q R P P0 E E0 φ U V D tg : ℝ} (d00 : 0 < d) (N0 : 0 < N) (Nn : N ≤ n) (q0 : 0 < q)
    (q1 : q ≤ 0.48) (R0 : 0 ≤ R) (hR : 0.79 * q ≤ d → φ * (d - 0.79 * q) ^ 2 / q ≤ R)
    (E00 : 0 < E0) (EE : E0 ≤ E) (PP : P0 ≤ P) (Uφ : U < φ) (U0 : 0 < U) (V0 : 0 ≤ V) (P00 : 0 ≤ P0)
    (disc : (2 * 0.79 * φ - V) ^ 2 ≤ 4 * (φ - U) * (0.79 ^ 2 * φ + P0)) (cv : 0.79 ^ 2 * U - 0.79 * V ≤ P0)
    (D0 : 0 < D) (htg : tg + V * d ≤ D)
    (hl : 0 < N * log (E0 / D) + 0.24 * N * d + d * log (U * d * (N + d) / (0.48 * D))) :
    tg < R + P * q + E * r7Tn d n q := by
  have n0 : 0 < n := N0.trans_le Nn
  have am := r7_amgm (q := q) d00 N0 q0 E00 U0 D0 hl
  have dc := r7_disc d00.le q0 R0 hR Uφ U0.le V0 P00 disc cv
  have T := r7_TN d00.le N0 Nn q0 q1
  have T0 := r7Tn_nonneg d00.le n0 q0.le
  have E1 : E0 * r7Tn d N q ≤ E * r7Tn d n q := mul_le_mul EE T (r7Tn_nonneg d00.le N0 q0.le) (E00.le.trans EE)
  have P1 := mul_le_mul_of_nonneg_right PP q0.le
  linarith only [am, dc, E1, P1, htg]

/-! ## `q ≥ .16` -/
/-- range I: `T ≥ (3/4) (q/.48)^{1/3}`, and this is at least `.519` -/
lemma r7_TI {d n q : ℝ} (d0 : 0 ≤ d) (d1 : d ≤ 1 / 7) (n0 : 3 / 7 ≤ n) (q0 : 0.16 ≤ q) (q1 : q ≤ 0.48) :
    0.519 ≤ r7Tn d n q := by
  have np : 0 < n := by linarith
  have u : 0 < q / 0.48 := div_pos (by linarith) (by norm_num)
  have u1 : q / 0.48 ≤ 1 := by rw [div_le_one (by norm_num)]; exact q1
  have h1 : 0.75 ≤ n / (n + d) := by rw [le_div_iff₀ (by linarith)]; linarith
  have h2 : 1 ≤ exp (0.24 * d) := one_le_exp (by linarith)
  have h3 : 0.693 ≤ (q / 0.48) ^ (d / n) := by
    have k : d / n ≤ 1 / 3 := by rw [div_le_iff₀ np]; linarith
    refine le_trans ?_ (rpow_le_rpow_of_exponent_ge u u1 k)
    have v : (1 / 3 : ℝ) ≤ q / 0.48 := by rw [le_div_iff₀ (by norm_num)]; linarith
    refine le_trans ?_ (rpow_le_rpow (by norm_num) v (by norm_num))
    refine le_of_pow_le_pow_left₀ (n := 3) (by norm_num) (rpow_nonneg (by norm_num) _) ?_
    rw [← rpow_natCast ((1 / 3 : ℝ) ^ (1 / 3 : ℝ)), ← rpow_mul (by norm_num),
      show (1 / 3 : ℝ) * ((3:ℕ):ℝ) = 1 by norm_num, rpow_one]
    norm_num
  have := mul_le_mul (mul_le_mul h1 h2 zero_le_one (by linarith)) h3 (by norm_num)
    (mul_nonneg (by linarith) (exp_pos _).le)
  unfold r7Tn
  linarith only [this]

/-- range II: `T ≥ .625 e^{.0576} (q₀/.48)^{.60}` for `q ≥ q₀`, `q₀ ≤ .25` -/
lemma r7_TII {d n q q0 v : ℝ} (d0 : 0 ≤ d) (d1 : d ≤ 0.24) (n0 : 0.4 ≤ n) (a0 : 0 < q0) (a1 : q0 ≤ 0.25)
    (qq : q0 ≤ q) (q1 : q ≤ 0.48) (v0 : 0 ≤ v) (hv : v ^ 5 ≤ (q0 / 0.48) ^ 3) :
    0.625 * 1.059 * v ≤ r7Tn d n q := by
  have np : 0 < n := by linarith
  have u : 0 < q0 / 0.48 := div_pos a0 (by norm_num)
  have u1 : q0 / 0.48 ≤ 1 := by rw [div_le_one (by norm_num)]; linarith
  refine le_trans ?_ (r7_TN d0 (by norm_num : (0:ℝ) < 0.4) n0 (a0.trans_le qq) q1)
  have mono : r7Tn d 0.4 q0 ≤ r7Tn d 0.4 q := by
    unfold r7Tn
    exact mul_le_mul_of_nonneg_left (rpow_le_rpow u.le (div_le_div_of_nonneg_right qq (by norm_num))
      (div_nonneg d0 (by norm_num))) (mul_nonneg (div_nonneg (by norm_num) (by linarith)) (exp_pos _).le)
  refine le_trans ?_ mono
  have L : log (q0 / 0.48) ≤ -0.47 := by
    have h := log_le_sub_one_of_pos u
    have : q0 / 0.48 ≤ 0.53 := by rw [div_le_iff₀ (by norm_num)]; linarith
    linarith
  have h1 : 0.625 ≤ 0.4 / (0.4 + d) := by rw [le_div_iff₀ (by linarith)]; linarith
  have h2 : 1.059 * v ≤ exp (0.24 * d) * (q0 / 0.48) ^ (d / 0.4) := by
    have e1 : exp (0.24 * 0.24) * (q0 / 0.48) ^ (0.24 / 0.4 : ℝ) ≤ exp (0.24 * d) * (q0 / 0.48) ^ (d / 0.4) := by
      rw [rpow_def_of_pos u, rpow_def_of_pos u, ← exp_add, ← exp_add, exp_le_exp]
      have k : (0.24 - d) * (0.24 + 2.5 * log (q0 / 0.48)) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos (by linarith) (by linarith)
      have e : 0.24 * 0.24 + log (q0 / 0.48) * (0.24 / 0.4) - (0.24 * d + log (q0 / 0.48) * (d / 0.4))
          = (0.24 - d) * (0.24 + 2.5 * log (q0 / 0.48)) := by ring
      linarith only [k, e]
    refine le_trans ?_ e1
    have x : 1.059 ≤ exp (0.24 * 0.24) := by
      have := quadratic_le_exp_of_nonneg (x := 0.24 * 0.24) (by norm_num)
      norm_num at this ⊢; linarith
    have y : v ≤ (q0 / 0.48) ^ (0.24 / 0.4 : ℝ) := by
      refine le_of_pow_le_pow_left₀ (n := 5) (by norm_num) (rpow_nonneg u.le _) ?_
      rw [← rpow_natCast ((q0 / 0.48) ^ (0.24 / 0.4 : ℝ)), ← rpow_mul u.le,
        show (0.24 / 0.4 : ℝ) * ((5:ℕ):ℝ) = ((3:ℕ):ℝ) by norm_num, rpow_natCast]
      exact hv
    exact mul_le_mul x y v0 (exp_pos _).le
  have := mul_le_mul h1 h2 (mul_nonneg (by norm_num) v0) (div_nonneg (by norm_num) (by linarith))
  unfold r7Tn
  linarith only [this]

lemma r7_T16 {d n q : ℝ} (d0 : 0 ≤ d) (d1 : d ≤ 0.24) (n0 : 0.4 ≤ n) (qq : 0.16 ≤ q) (q1 : q ≤ 0.48) :
    0.341 ≤ r7Tn d n q :=
  le_trans (by norm_num) (r7_TII (q0 := 0.16) (v := 0.5172) d0 d1 n0 (by norm_num) (by norm_num) qq q1 (by norm_num)
    (by norm_num))
lemma r7_T20 {d n q : ℝ} (d0 : 0 ≤ d) (d1 : d ≤ 0.24) (n0 : 0.4 ≤ n) (qq : 0.2 ≤ q) (q1 : q ≤ 0.48) :
    0.391 ≤ r7Tn d n q :=
  le_trans (by norm_num) (r7_TII (q0 := 0.2) (v := 0.591) d0 d1 n0 (by norm_num) (by norm_num) qq q1 (by norm_num)
    (by norm_num))
lemma r7_T25 {d n q : ℝ} (d0 : 0 ≤ d) (d1 : d ≤ 0.24) (n0 : 0.4 ≤ n) (qq : 0.25 ≤ q) (q1 : q ≤ 0.48) :
    0.447 ≤ r7Tn d n q :=
  le_trans (by norm_num) (r7_TII (q0 := 0.25) (v := 0.6759) d0 d1 n0 (by norm_num) (by norm_num) qq q1 (by norm_num)
    (by norm_num))

/-- `ξ = .20`, `η = 0`, `.16 ≤ q ≤ .20` in range II -/
lemma r7_Zmid {d n q R : ℝ} (d0 : 0.1375 ≤ d) (d1 : d ≤ 0.24) (n0 : 0.4 ≤ n) (q0 : 0.16 ≤ q) (q1 : q ≤ 0.2)
    (R0 : 0 ≤ R) (hR : 0.79 * q ≤ d → 0.35 * (d - 0.79 * q) ^ 2 / q ≤ R) :
    0.21 + 0.56 * d < R + 0.104 * q + 0.895 * r7Tn d n q := by
  have qp : 0 < q := by linarith
  obtain ⟨σ, hσ⟩ : ∃ σ, σ = (q - 0.16) / 0.04 := ⟨_, rfl⟩
  have s0 : 0 ≤ σ := by rw [hσ]; exact div_nonneg (by linarith) (by norm_num)
  have s1 : σ ≤ 1 := by rw [hσ, div_le_one (by norm_num)]; linarith
  have eq : q = (1 - σ) * 0.16 + σ * 0.2 := by rw [hσ]; ring
  obtain ⟨v, hv⟩ : ∃ v, v = (1 - σ) * 0.5172 + σ * 0.591 := ⟨_, rfl⟩
  have v0 : 0 ≤ v := by rw [hv]; linarith
  have eq2 : q / 0.48 = (1 - σ) * (0.16 / 0.48) + σ * (0.2 / 0.48) := by rw [eq]; ring
  have vq : v ≤ (q / 0.48) ^ (0.6:ℝ) := by
    have k : ∀ x y : ℝ, 0 ≤ x → 0 ≤ y → y ^ 5 ≤ x ^ 3 → y ≤ x ^ (0.6:ℝ) := by
      intro x y x0 _ h
      refine le_of_pow_le_pow_left₀ (n := 5) (by norm_num) (rpow_nonneg x0 _) ?_
      rw [← rpow_natCast (x ^ (0.6:ℝ)), ← rpow_mul x0, show (0.6:ℝ) * ((5:ℕ):ℝ) = ((3:ℕ):ℝ) by norm_num,
        rpow_natCast]
      exact h
    rw [hv]
    exact r7_chordH (by norm_num) (by norm_num) (by norm_num) (by norm_num) s0 s1 eq2
      (k _ _ (by norm_num) (by norm_num) (by norm_num)) (k _ _ (by norm_num) (by norm_num) (by norm_num))
  have v5 : v ^ 5 ≤ (q / 0.48) ^ 3 := by
    have u : 0 ≤ q / 0.48 := div_nonneg qp.le (by norm_num)
    have := pow_le_pow_left₀ v0 vq 5
    rwa [← rpow_natCast ((q / 0.48) ^ (0.6:ℝ)), ← rpow_mul u, show (0.6:ℝ) * ((5:ℕ):ℝ) = ((3:ℕ):ℝ) by norm_num,
      rpow_natCast] at this
  -- at `d = .24`
  have np : 0 < n := by linarith
  have T : 0.625 * 1.059 * v ≤ r7Tn d n q := by
    have u : 0 < q / 0.48 := div_pos qp (by norm_num)
    exact r7_TII (q0 := q) (by linarith) d1 n0 qp (by linarith) le_rfl (by linarith) v0 v5
  have pos : 0.79 * q ≤ 0.24 := by linarith
  have R2 : 0.35 * ((0.24 - 0.79 * q) ^ 2 + 2 * (0.24 - 0.79 * q) * (d - 0.24)) / q ≤ R := by
    rcases le_or_gt (0.79 * q) d with c | c
    · refine le_trans ?_ (hR c)
      refine div_le_div_of_nonneg_right ?_ qp.le
      have := sq_nonneg (d - 0.24)
      linarith only [this]
    · refine le_trans (div_nonpos_of_nonpos_of_nonneg ?_ qp.le) R0
      have h1 : 0 ≤ 0.24 - 0.79 * q := by linarith
      have h2 : (0.24 - 0.79 * q) + 2 * (d - 0.24) ≤ 0 := by linarith
      have := mul_nonpos_of_nonneg_of_nonpos h1 h2
      linarith only [this]
  have at24 : 0.21 + 0.56 * 0.24 < 0.35 * (0.24 - 0.79 * q) ^ 2 / q + 0.104 * q + 0.895 * (0.625 * 1.059 * v) := by
    have e : v = 0.5172 + (q - 0.16) * 1.845 := by rw [hv, hσ]; ring
    rw [e]
    refine lt_of_mul_lt_mul_right ?_ qp.le
    have e2 : (0.35 * (0.24 - 0.79 * q) ^ 2 / q + 0.104 * q
        + 0.895 * (0.625 * 1.059 * (0.5172 + (q - 0.16) * 1.845))) * q
        = 0.35 * (0.24 - 0.79 * q) ^ 2 + 0.104 * q ^ 2
          + 0.895 * (0.625 * 1.059 * (0.5172 + (q - 0.16) * 1.845)) * q := by
      have := qp.ne'; field_simp
    rw [e2]
    nlinarith only [q0, q1, mul_nonneg (sub_nonneg.2 q0) (sub_nonneg.2 q1), sq_nonneg (q - 0.17)]
  have slope : 0 ≤ 0.35 * (2 * (0.24 - 0.79 * q) * (d - 0.24)) / q - 0.56 * (d - 0.24) := by
    have e : 0.35 * (2 * (0.24 - 0.79 * q) * (d - 0.24)) / q - 0.56 * (d - 0.24)
        = (0.24 - d) * (1.113 * q - 0.168) / q := by have := qp.ne'; field_simp; ring
    rw [e]
    exact div_nonneg (mul_nonneg (by linarith) (by linarith)) qp.le
  have split : 0.35 * ((0.24 - 0.79 * q) ^ 2 + 2 * (0.24 - 0.79 * q) * (d - 0.24)) / q
      = 0.35 * (0.24 - 0.79 * q) ^ 2 / q + 0.35 * (2 * (0.24 - 0.79 * q) * (d - 0.24)) / q := by ring
  have := mul_le_mul_of_nonneg_left T (show (0:ℝ) ≤ 0.895 by norm_num)
  linarith only [R2, at24, slope, split, this]

end
end Smol1
