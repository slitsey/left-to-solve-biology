import Pos.S05c1
import Pos.S05d
import Pos.Lower
/-! S05, END-TURN §3 and END-COMMON: the estimate after the switch (PAPER.md 8049-8132). `n = 1 - a`. -/
open MeasureTheory Set Filter Topology Real Bio.smoluchowski_self_similar_uniqueness
namespace Smol1
noncomputable section
set_option linter.unusedVariables false

lemma s05_quad {A B C x y i : ℝ} (hA : A ≤ 0) (h1 : 0 < A * x ^ 2 + B * x + C) (h2 : 0 < A * y ^ 2 + B * y + C)
    (xi : x ≤ i) (iy : i ≤ y) : 0 < A * i ^ 2 + B * i + C := by
  rcases eq_or_lt_of_le (xi.trans iy) with e | e
  · have : i = x := le_antisymm (by rw [e]; exact iy) xi
    rw [this]; exact h1
  have id : (y - x) * (A * i ^ 2 + B * i + C) = (y - i) * (A * x ^ 2 + B * x + C)
      + (i - x) * (A * y ^ 2 + B * y + C) + (-A) * ((i - x) * (y - i) * (y - x)) := by ring
  have t : 0 ≤ (-A) * ((i - x) * (y - i) * (y - x)) :=
    mul_nonneg (neg_nonneg.2 hA) (mul_nonneg (mul_nonneg (sub_nonneg.2 xi) (sub_nonneg.2 iy)) (by linarith))
  have p : 0 < (y - i) * (A * x ^ 2 + B * x + C) + (i - x) * (A * y ^ 2 + B * y + C) := by
    rcases eq_or_lt_of_le xi with c | c
    · rw [← c, sub_self, zero_mul, add_zero]
      exact mul_pos (sub_pos.2 e) h1
    · exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.2 iy) h1.le) (mul_pos (sub_pos.2 c) h2)
  have : 0 < (y - x) * (A * i ^ 2 + B * i + C) := by rw [id]; linarith
  exact pos_of_mul_pos_right this (by linarith)

/-- `f_N(q)` for `q ≤ Q` -/
lemma s05_fQ {n N q Q s : ℝ} (n0 : 0 < n) (n1 : n ≤ 0.05) (N9 : 0.9 ≤ N) (Ns : 1 + s * n ≤ 1 / N) (qQ : q ≤ Q)
    (Q0 : 0 ≤ Q) (Q1 : Q ≤ 0.442) : s05_f n N q ≤ Q * (3 + 1.16 * n - 5 * n ^ 2) - 2 * Q ^ 2 * (1 + s * n) := by
  have N0 : 0 < N := by linarith
  have slope : 0 ≤ 3 + 1.16 * n - 5 * n ^ 2 - 4 * Q / N := by
    have h : 4 * Q / N ≤ 2 := by rw [div_le_iff₀ N0]; linarith
    have := mul_le_mul_of_nonneg_left n1 n0.le
    linarith
  have m := s05_fm (n := n) (x := q) N0 qQ slope
  have e : s05_f n N Q = Q * (3 + 1.16 * n - 5 * n ^ 2) - 2 * Q ^ 2 * (1 / N) := by unfold s05_f; ring
  have := mul_le_mul_of_nonneg_left Ns (show 0 ≤ 2 * Q ^ 2 by positivity)
  linarith

lemma s05_fZ {n : ℝ} (n0 : 0 < n) (n1 : n ≤ 0.05) :
    (0.442 - 0.12 * n) * (3 + 1.16 * n - 5 * n ^ 2) - 2 * (0.442 - 0.12 * n) ^ 2 * (1 + -0.694 * n) < 0.962 ∧
    (0.442 - 0.12 * n) * (3 + 1.16 * n - 5 * n ^ 2) - 2 * (0.442 - 0.12 * n) ^ 2 * (1 + 0 * n) < 0.949 ∧
    (0.442 - 0.12 * n) * (3 + 1.16 * n - 5 * n ^ 2) - 2 * (0.442 - 0.12 * n) ^ 2 * (1 + 0.49 * n) < 0.940 := by
  have n2 := mul_pos n0 n0
  have n3 := mul_pos n2 n0
  have m2 := mul_le_mul_of_nonneg_left n1 n0.le
  have m3 := mul_le_mul_of_nonneg_left n1 n2.le
  refine ⟨?_, ?_, ?_⟩ <;> nlinarith

/-- `I ≥ q/N` when `M₁^n ≤ N` -/
lemma s05_IN {q u w Mn N : ℝ} (N0 : 0 < N) (u1 : u < 1) (wu : w ≤ u) (I1 : q * (2 - u - w) ≤ Mn * (1 - u))
    (MN : Mn ≤ N) : q / N ≤ (1 - u) / (2 - u - w) := by
  have d0 : 0 < 2 - u - w := by linarith
  rw [div_le_div_iff₀ N0 d0]
  have := mul_le_mul_of_nonneg_right MN (show 0 ≤ 1 - u by linarith)
  linarith

/-- `P ≥ p_*`, before the ceiling: `0.40 ≤ q`, `P < 0.10` -/
lemma s05_M1lt {a b : ℝ} {φ : ℝ → ℝ} (hb : 0 < b) (hab : b < a) (hs : a + b < 1) (ha : 0.95 ≤ a) (p : Pr a b φ)
    (t : ℝ) (q4 : 0.40 ≤ Qp a b (dens φ) t) (q2 : Qp a b (dens φ) t ≤ 0.442) (P1 : Pp a b (dens φ) t ≤ 0.10) :
    Mt (dens φ) 1 t < 1 ∧ (Pp a b (dens φ) t ≤ 0.066 → Mt (dens φ) 1 t ≤ 0.611) := by
  have A := adm hb hab hs p t
  have asc := (s05_ascent_end hb hab hs ha p t).2
  have b05 : b ≤ 0.05 := by linarith
  have P0 := A.P0
  have u1 := A.u1
  have wu := A.wu
  have w0 := A.w0
  have Mb : Mt (dens φ) b t ≤ 1.072 := by
    have h := ps_Mb_bd hb hab hs p t (by linarith)
    refine h.trans ?_
    have f4 : (4:ℝ) ^ b ≤ 1.072 := by
      refine (rpow_le_rpow_of_exponent_le (by norm_num) b05).trans ?_
      have e : (0.05:ℝ) = ((20:ℕ):ℝ)⁻¹ := by norm_num
      rw [e, rpow_inv_le_iff_of_pos (by norm_num) (by norm_num) (by norm_num), rpow_natCast]
      norm_num
    have f4' : 0 ≤ (4:ℝ) ^ b := rpow_nonneg (by norm_num) _
    have num : 1 + 4 ^ b * Pp a b (dens φ) t ≤ 1.1072 := by
      have := mul_le_mul f4 P1 P0.le (by norm_num)
      linarith
    have x2 : (1 + 4 ^ b * Pp a b (dens φ) t) / (1 - Qp a b (dens φ) t) ≤ 2 := by
      rw [div_le_iff₀ (by linarith)]; linarith
    have x0 : 0 ≤ (1 + 4 ^ b * Pp a b (dens φ) t) / (1 - Qp a b (dens φ) t) :=
      div_nonneg (by have := mul_nonneg f4' P0.le; linarith) (by linarith)
    refine (rpow_le_rpow x0 x2 hb.le).trans ((rpow_le_rpow_of_exponent_le one_le_two b05).trans ?_)
    have e : (0.05:ℝ) = ((20:ℕ):ℝ)⁻¹ := by norm_num
    rw [e, rpow_inv_le_iff_of_pos (by norm_num) (by norm_num) (by norm_num), rpow_natCast]
    norm_num
  have M := ps_M1_le hb hab hs p t
  simp only at M
  have I1 := A.I1
  have M0 := A.M0
  have M4 := A.M4
  have Mb0 : 0 ≤ Mt (dens φ) b t := by
    unfold Mt
    refine div_nonneg (integral_nonneg_of_ae ?_) (integral_nonneg_of_ae ?_)
    · filter_upwards [p.wp.pos] with x hx
      exact mul_nonneg (rpow_nonneg (mul_pos (exp_pos _) hx).le _) (mul_nonneg (sq_nonneg _) (exp_pos _).le)
    · filter_upwards with x
      exact mul_nonneg (sq_nonneg _) (exp_pos _).le
  obtain ⟨P, hP⟩ : ∃ z, z = Pp a b (dens φ) t := ⟨_, rfl⟩
  obtain ⟨q, hq⟩ : ∃ z, z = Qp a b (dens φ) t := ⟨_, rfl⟩
  obtain ⟨u, hu⟩ : ∃ z, z = sl a (dens φ) t := ⟨_, rfl⟩
  obtain ⟨w, hw⟩ : ∃ z, z = sl b (dens φ) t := ⟨_, rfl⟩
  obtain ⟨M1, hM⟩ : ∃ z, z = Mt (dens φ) 1 t := ⟨_, rfl⟩
  obtain ⟨Mv, hMb⟩ : ∃ z, z = Mt (dens φ) b t := ⟨_, rfl⟩
  rw [← hM]
  rw [← hP, ← hu, ← hw, ← hM, ← hMb] at M
  rw [← hq] at q4 q2
  rw [← hq, ← hu, ← hw, ← hM] at I1
  rw [← hP] at P0 P1 asc ⊢
  rw [← hw] at asc wu w0
  rw [← hu] at u1 wu
  rw [← hM] at M0 M4
  rw [← hMb] at Mb Mb0
  have l0 : 0 < 1 - w := by linarith
  have g0 : 0 ≤ 1 - u := by linarith
  have PM : P * Mv ≤ 1.072 * P := by
    have := mul_le_mul_of_nonneg_left Mb P0.le
    linarith
  have w117 : w ≤ 1.17 * P := asc
  obtain ⟨R, hR⟩ : ∃ z, z = (1 - u) / (1 - w) := ⟨_, rfl⟩
  rw [← hR] at M
  have eg : 1 - u = R * (1 - w) := by rw [hR, div_mul_cancel₀ _ l0.ne']
  have R0 : 0 ≤ R := hR ▸ div_nonneg g0 l0.le
  have key : ∀ c : ℝ, q * (2 - u - w) ≤ c * (1 - u) → q ≤ R * (c - q) := by
    intro c h
    have e : q * (2 - u - w) = q * (R * (1 - w) + (1 - w)) := by rw [← eg]; ring
    rw [e, eg] at h
    have h' : q * (R + 1) * (1 - w) ≤ c * R * (1 - w) := by linarith
    have := le_of_mul_le_mul_right h' l0
    linarith
  have Mn : M1 ^ (1 - a) ≤ 1.072 := by
    refine (rpow_le_rpow M0.le M4 (by linarith)).trans
      ((rpow_le_rpow_of_exponent_le (by norm_num) (show 1 - a ≤ 0.05 by linarith)).trans ?_)
    have e : (0.05:ℝ) = ((20:ℕ):ℝ)⁻¹ := by norm_num
    rw [e, rpow_inv_le_iff_of_pos (by norm_num) (by norm_num) (by norm_num), rpow_natCast]
    norm_num
  have R1 := key _ (I1.trans (mul_le_mul_of_nonneg_right Mn g0))
  have Rl : 0.595 ≤ R := by
    have := mul_le_mul_of_nonneg_left (show 1.072 - q ≤ 0.672 by linarith) R0
    linarith
  have neg : P * Mv + 2 * w - 1 ≤ -(1 - 1.072 * P - 2.34 * P) := by linarith
  have tm : ∀ r : ℝ, 0 ≤ r → r ≤ R → M1 ≤ 1 + 1.072 * P - (1 - 1.072 * P - 2.34 * P) * r := by
    intro r r0 rR
    have h1 := mul_le_mul_of_nonneg_right neg R0
    have h2 := mul_le_mul_of_nonneg_left rR (show 0 ≤ 1 - 1.072 * P - 2.34 * P by linarith)
    linarith
  have M11 : M1 < 1 := by
    have h := tm 0.595 (by norm_num) Rl
    linarith
  refine ⟨M11, fun c => ?_⟩
  have Mn1 : M1 ^ (1 - a) ≤ 1 := rpow_le_one M0.le M11.le (by linarith)
  have R2 := key _ (I1.trans (mul_le_mul_of_nonneg_right Mn1 g0))
  have Rl2 : 2 / 3 ≤ R := by
    have := mul_le_mul_of_nonneg_left (show 1 - q ≤ 0.6 by linarith) R0
    linarith
  have h := tm (2/3) (by norm_num) Rl2
  linarith

set_option maxHeartbeats 400000 in
/-- the ceiling step above contact, `0.35 ≤ q` -/
lemma s05_ceil {a b : ℝ} {φ : ℝ → ℝ} (hb : 0 < b) (hab : b < a) (hs : a + b < 1) (ha : 0.95 ≤ a) (p : Pr a b φ)
    {t₁ t n : ℝ} (h1 : Pp a b (dens φ) t₁ = (1 - a) / 1.17) (h2 : 1 - sl a (dens φ) t₁ ≤ b) (ht : t₁ ≤ t)
    (hn : n = 1 - a) (P606 : Pp a b (dens φ) t < 0.606) :
    0.35 ≤ Qp a b (dens φ) t → ∃ E, 0 ≤ E ∧ E ≤ 0.27 ∧
      (Pp a b (dens φ) t - 0.01) * (1 - 0.05 / 0.0896) - 0.05 * 0.5834 ≤ E ∧
      Qp a b (dens φ) t ≤ (0.442 - 0.12 * n) * exp (-E) := by
  intro q35
  have A := adm hb hab hs p t
  have asc := s05_ascent_end hb hab hs ha p t
  have qZ := fun r (hr : t₁ ≤ r) => s05_qZ hb hab hs ha p h1 h2 hr
  have qa := (s05_arrive hb hab hs ha p h1 h2).1
  have n0 : 0 < n := by linarith
  have n1 : n ≤ 0.05 := by linarith
  have bn : b < n := by linarith
  have P0 := A.P0
  rw [← hn] at asc h1 qZ
  have qt := qZ t ht
  obtain ⟨P, hPd⟩ : ∃ z, z = Pp a b (dens φ) t := ⟨_, rfl⟩
  rw [← hPd] at P606 P0 ⊢
  have wl := ps_wlow hb hab hs p t
  have w117 := asc.2
  rw [← hPd] at wl w117
  have zw : P - 0.2 * n ≤ sl b (dens φ) t := by
    have h : b / (2 * exp 1 * (1 - b)) ≤ 0.20 * n := by
      have e1 := exp_one_gt_d9
      have m : 5 ≤ 2 * exp 1 * (1 - b) := by
        have := mul_le_mul (show 5.4 ≤ 2 * exp 1 by linarith) (show 0.95 ≤ 1 - b by linarith) (by norm_num)
          (by positivity : (0:ℝ) ≤ 2 * exp 1)
        linarith
      rw [div_le_iff₀ (by linarith)]
      have := mul_le_mul_of_nonneg_left m (show (0:ℝ) ≤ 0.20 * n by positivity)
      linarith
    linarith
  have qa6 : Qp a b (dens φ) t₁ < 0.06 := by
    refine lt_of_le_of_lt qa ?_
    rw [div_lt_iff₀ (by linarith)]; linarith
  have dQ : ∀ r, HasDerivAt (Qp a b (dens φ)) (Qp a b (dens φ) r * (n - sl b (dens φ) r)) r :=
    fun r => by rw [hn]; exact (PQ_deriv hb hab hs p r).2.1
  have elapsed : 1.75 ≤ n * (t - t₁) := by
    have anti : Antitone fun r => log (Qp a b (dens φ) r) - n * r := by
      have d : ∀ r, HasDerivAt (fun r => log (Qp a b (dens φ) r) - n * r) (-sl b (dens φ) r) r := by
        intro r
        have Q0 := (adm hb hab hs p r).Q0
        refine (((dQ r).log Q0.ne').sub ((hasDerivAt_id r).const_mul n)).congr_deriv ?_
        have := Q0.ne'
        field_simp; ring
      exact antitone_of_hasDerivAt_nonpos d fun r => neg_nonpos.2 (adm hb hab hs p r).w0.le
    have h : log (Qp a b (dens φ) t) - n * t ≤ log (Qp a b (dens φ) t₁) - n * t₁ := anti ht
    have Qa0 := (adm hb hab hs p t₁).Q0
    have l1 := log_le_log Qa0 qa6.le
    have l2 := log_le_log (by norm_num) q35
    have l3 : 1.75 ≤ log 0.35 - log 0.06 := by
      rw [← log_div (by norm_num) (by norm_num), le_log_iff_exp_le (by norm_num)]
      have e : (1.75:ℝ) = (1:ℕ) * (1:ℝ) + 0.75 := by norm_num
      rw [e, exp_add, Nat.cast_one, one_mul]
      have b := exp_bound' (x := 0.75) (by norm_num) (by norm_num) (n := 6) (by norm_num)
      have b' : exp 0.75 ≤ 2.12 := by
        refine b.trans ?_
        norm_num [Finset.sum_range_succ, Nat.factorial]
      refine (mul_le_mul exp_one_lt_d9.le b' (exp_pos _).le (by norm_num)).trans ?_
      norm_num
    linarith
  obtain ⟨E0, hE⟩ : ∃ y, y = (P - 0.01) * (1 - 0.05 / 0.0896) - 0.05 * 0.5834 := ⟨_, rfl⟩
  have E27 : E0 ≤ 0.27 := by rw [hE]; norm_num; linarith
  rw [← hE]
  rcases le_or_gt E0 0 with c | c
  · refine ⟨0, le_rfl, by norm_num, c, ?_⟩
    rw [neg_zero, exp_zero, mul_one]; exact qt.le
  have z66 : 0.066 < P - 0.01 := by
    rw [hE] at c; norm_num at c; linarith
  have wn : n < sl b (dens φ) t := by linarith
  have w00 : 0 < sl b (dens φ) t := n0.trans wn
  have back : log (sl b (dens φ) t / n) ≤ t - t₁ := by
    have h := mul_le_mul_of_nonneg_left (log_le_sub_one_of_pos (div_pos w00 n0)) n0.le
    have e : n * (sl b (dens φ) t / n - 1) = sl b (dens φ) t - n := by field_simp
    have : n * log (sl b (dens φ) t / n) ≤ n * (t - t₁) := by linarith
    exact le_of_mul_le_mul_left this n0
  have cl := ps_ceiling (K := 0.442 - 0.12 * n) hb hab hs p t (by rw [← hn]; exact wn)
    (by rw [← hn]; exact (qZ _ (by linarith)).le)
  rw [← hn] at cl
  obtain ⟨w, hw⟩ : ∃ z, z = sl b (dens φ) t := ⟨_, rfl⟩
  rw [← hw] at cl wn w00 zw w117
  have D0 : 0 ≤ w - n - n * log (w / n) := by
    have h := mul_le_mul_of_nonneg_left (log_le_sub_one_of_pos (div_pos w00 n0)) n0.le
    have e : n * (w / n - 1) = w - n := by field_simp
    linarith
  have DE : E0 ≤ w - n - n * log (w / n) := by
    obtain ⟨z, hz⟩ : ∃ y, y = P - 0.01 := ⟨_, rfl⟩
    rw [← hz] at z66 hE
    have z0 : 0 < z := by linarith
    have zw' : z ≤ w := by linarith
    -- increasing in `w`
    have s1 : z - n - n * log (z / n) ≤ w - n - n * log (w / n) := by
      have l := mul_le_mul_of_nonneg_left (log_le_sub_one_of_pos (div_pos w00 z0)) n0.le
      have e1 : log (w / z) = log (w / n) - log (z / n) := by
        rw [log_div w00.ne' z0.ne', log_div w00.ne' n0.ne', log_div z0.ne' n0.ne']; ring
      have h3 : n * (w / z - 1) ≤ w - z := by
        have e : n * (w / z - 1) = n / z * (w - z) := by field_simp
        rw [e]
        exact mul_le_of_le_one_left (by linarith) ((div_le_one z0).2 (by linarith))
      rw [e1] at l
      linarith
    -- decreasing in `n`
    have s2 : z - 0.05 - 0.05 * log (z / 0.05) ≤ z - n - n * log (z / n) := by
      have e : log (z / n) = log (z / 0.05) + log (0.05 / n) := by
        rw [← log_mul (div_pos z0 (by norm_num)).ne' (div_pos (by norm_num) n0).ne']; congr 1; field_simp
      have l := mul_le_mul_of_nonneg_left (log_le_sub_one_of_pos (div_pos (show (0:ℝ) < 0.05 by norm_num) n0)) n0.le
      have e2 : n * (0.05 / n - 1) = 0.05 - n := by field_simp
      have l2 := mul_nonneg (sub_nonneg.2 n1) (log_nonneg (show 1 ≤ z / 0.05 by
        rw [le_div_iff₀ (by norm_num)]; linarith))
      rw [e]; linarith
    -- tangent at `.0896`
    have s3 : E0 ≤ z - 0.05 - 0.05 * log (z / 0.05) := by
      have e : log (z / 0.05) = log (z / 0.0896) + log 1.792 := by
        rw [← log_mul (div_pos z0 (by norm_num)).ne' (by norm_num)]; congr 1; ring
      have l := log_le_sub_one_of_pos (div_pos z0 (show (0:ℝ) < 0.0896 by norm_num))
      have l2 : log 1.792 ≤ 0.5834 := by
        rw [log_le_iff_le_exp (by norm_num)]
        have h := sum_le_exp_of_nonneg (x := 0.5834) (by norm_num) 8
        norm_num [Finset.sum_range_succ, Nat.factorial] at h ⊢; linarith
      rw [hE, e]
      have e3 : z * (1 - 0.05 / 0.0896) = z - 0.05 * (z / 0.0896) := by ring
      linarith
    linarith
  refine ⟨E0, c.le, E27, le_rfl, ?_⟩
  refine cl.trans (mul_le_mul_of_nonneg_left (exp_le_exp.2 (neg_le_neg DE)) (by linarith))

set_option maxHeartbeats 400000 in
/-- (3), `q ≤ .35` -/
lemma s05_hi_a {n q P T : ℝ} (n0 : 0 < n) (n1 : n ≤ 0.05) (P0 : 0 < P) (Q0 : 0 < q) (P606 : P < 0.606) (hP : n / 1.17 ≤ P) (c : q ≤ 0.35)
    (Th : T ≤ s05_f n (2 ^ n) q + 0.1855 * P) : T + 4.38 * n ^ 2 * q ^ 2 / P < 1 := by
  obtain ⟨N1, N2, N3⟩ := s05_2n n0 n1
  have f := s05_fQ (s := -0.694) (q := q) (Q := 0.35) (N := 2 ^ n) n0 n1 (by linarith) (by linarith) c
    (by norm_num) (by norm_num)
  have P117 : n ≤ 1.17 * P := by rw [div_le_iff₀ (by norm_num)] at hP; linarith
  have R : 4.38 * n ^ 2 * q ^ 2 / P ≤ 0.0314 := by
    rw [div_le_iff₀ P0]
    have h1 : n ^ 2 ≤ 0.05 * (1.17 * P) := by
      rw [sq]; exact mul_le_mul n1 P117 n0.le (by norm_num)
    have h2 : q ^ 2 ≤ 0.1225 := (pow_le_pow_left₀ Q0.le c 2).trans (by norm_num)
    have h3 := mul_le_mul h1 h2 (sq_nonneg _) (show (0:ℝ) ≤ 0.05 * (1.17 * P) by positivity)
    linarith
  have n2 := mul_le_mul_of_nonneg_left n1 n0.le
  have nn := mul_nonneg n0.le n0.le
  linarith

set_option maxHeartbeats 400000 in
/-- (3), `0.35 ≤ q ≤ 0.40`, `P ≤ .10` -/
lemma s05_hi_b {n q P T : ℝ} (n0 : 0 < n) (n1 : n ≤ 0.05) (P0 : 0 < P) (Q0 : 0 < q) (P1 : P ≤ 0.10) (hP : n / 1.17 ≤ P) (c : q ≤ 0.40)
    (Th : T ≤ s05_f n (2 ^ n) q + 0.1855 * P) : T + 4.38 * n ^ 2 * q ^ 2 / P < 1 := by
  obtain ⟨N1, N2, N3⟩ := s05_2n n0 n1
  have f := s05_fQ (s := -0.694) (q := q) (Q := 0.40) (N := 2 ^ n) n0 n1 (by linarith) (by linarith) c
    (by norm_num) (by norm_num)
  have P117 : n ≤ 1.17 * P := by rw [div_le_iff₀ (by norm_num)] at hP; linarith
  have R : 4.38 * n ^ 2 * q ^ 2 / P ≤ 0.041 := by
    rw [div_le_iff₀ P0]
    have h1 : n ^ 2 ≤ 0.05 * (1.17 * P) := by
      rw [sq]; exact mul_le_mul n1 P117 n0.le (by norm_num)
    have h2 : q ^ 2 ≤ 0.16 := (pow_le_pow_left₀ Q0.le c 2).trans (by norm_num)
    have h3 := mul_le_mul h1 h2 (sq_nonneg _) (show (0:ℝ) ≤ 0.05 * (1.17 * P) by positivity)
    linarith
  have n2 := mul_le_mul_of_nonneg_left n1 n0.le
  have nn := mul_nonneg n0.le n0.le
  linarith

set_option maxHeartbeats 400000 in
/-- (3), `q ≥ .35`, `P ≥ .10`: the ceiling -/
lemma s05_hi_c {n q P T : ℝ} (n0 : 0 < n) (n1 : n ≤ 0.05) (P0 : 0 < P) (Q0 : 0 < q) {E : ℝ} (P10 : 0.10 ≤ P) (qt : q ≤ 0.442 - 0.12 * n) (E0 : 0 ≤ E) (E27 : E ≤ 0.27)
    (ET : (P - 0.01) * (1 - 0.05 / 0.0896) - 0.05 * 0.5834 ≤ E) (qE : q ≤ (0.442 - 0.12 * n) * exp (-E))
    (Th : T ≤ s05_f n (2 ^ n) q + 0.1855 * P) : T + 4.38 * n ^ 2 * q ^ 2 / P < 1 := by
  obtain ⟨N1, N2, N3⟩ := s05_2n n0 n1
  have fz := (s05_fZ n0 n1).1
  obtain ⟨Z, hZ⟩ : ∃ y, y = 0.442 - 0.12 * n := ⟨_, rfl⟩
  rw [← hZ] at fz qE qt
  have Z4 : 0.436 ≤ Z := by linarith
  have Z2 : Z ≤ 0.442 := by linarith
  have f := s05_fQ (s := -0.694) (q := Z) (Q := Z) (N := 2 ^ n) n0 n1 (by linarith) (by linarith) le_rfl
    (by linarith) Z2
  have ex : 0.86 * E ≤ 1 - exp (-E) := by
    have h3 : exp (-E) ≤ 1 - E + E ^ 2 / 2 := by
      have qd := quadratic_le_exp_of_nonneg E0
      have p0 : 0 < 1 - E + E ^ 2 / 2 := by nlinarith
      rw [exp_neg, inv_le_comm₀ (exp_pos _) p0]
      refine le_trans ?_ qd
      rw [inv_eq_one_div, div_le_iff₀ p0]
      nlinarith [pow_nonneg E0 4]
    have := mul_le_mul_of_nonneg_left E27 E0
    linarith
  have drop : s05_f n (2 ^ n) q ≤ s05_f n (2 ^ n) Z - 0.42 * E := by
    have N0 : (0:ℝ) < 2 ^ n := by linarith
    have qe : Z * exp (-E) ≤ Z := mul_le_of_le_one_right (by linarith) (exp_le_one_iff.2 (by linarith))
    have slope : ∀ y, y ≤ Z → 1.23 ≤ 3 + 1.16 * n - 5 * n ^ 2 - 4 * y / 2 ^ n := by
      intro y yZ
      have h : 4 * y / 2 ^ n ≤ 4 * Z / 2 ^ n := div_le_div_of_nonneg_right (by linarith) N0.le
      have h' : 4 * Z / 2 ^ n ≤ 4 * Z := div_le_self (by linarith) N1
      have := mul_le_mul_of_nonneg_left n1 n0.le
      linarith
    have m1 := s05_fm (n := n) (x := q) (c := 0) N0 qE (le_trans (by norm_num) (slope _ qe))
    have m2 := s05_fm (n := n) (x := Z * exp (-E)) N0 qe (slope Z le_rfl)
    have h := mul_le_mul Z4 ex (by positivity) (by linarith : 0 ≤ Z)
    linarith
  have last : 0.1855 * P - 0.42 * E ≤ 0.0143 := by
    rcases le_or_gt P 0.0764 with c2 | c2
    · linarith
    · norm_num at ET
      linarith
  have R : 4.38 * n ^ 2 * q ^ 2 / P ≤ 0.0214 := by
    rw [div_le_iff₀ P0]
    have h1 : n ^ 2 ≤ 0.0025 := (pow_le_pow_left₀ n0.le n1 2).trans (by norm_num)
    have h2 : q ^ 2 ≤ 0.195364 := (pow_le_pow_left₀ Q0.le (qt.trans Z2) 2).trans (by norm_num)
    have := mul_le_mul h1 h2 (sq_nonneg _) (by norm_num)
    linarith
  linarith

lemma s05_N611 {n : ℝ} (n0 : 0 < n) (n1 : n ≤ 0.05) :
    0.9 ≤ (0.611:ℝ) ^ n ∧ 1 + 0.49 * n ≤ 1 / (0.611:ℝ) ^ n := by
  constructor
  · have h : (0.611:ℝ) ^ (0.05:ℝ) ≤ (0.611:ℝ) ^ n := rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num) n1
    refine le_trans ?_ h
    have e : (0.05:ℝ) = ((20:ℕ):ℝ)⁻¹ := by norm_num
    rw [e, le_rpow_inv_iff_of_pos (by norm_num) (by norm_num) (by norm_num), rpow_natCast]
    norm_num
  · have l : log 0.611 ≤ -0.49 := by
      rw [log_le_iff_le_exp (by norm_num), exp_neg, le_inv_comm₀ (by norm_num) (exp_pos _)]
      have b := exp_bound' (x := 0.49) (by norm_num) (by norm_num) (n := 6) (by norm_num)
      refine b.trans ?_
      norm_num [Finset.sum_range_succ, Nat.factorial]
    rw [one_div, ← rpow_neg (by norm_num), rpow_def_of_pos (by norm_num)]
    have h := mul_le_mul_of_nonneg_right l n0.le
    refine le_trans ?_ (add_one_le_exp _)
    linarith

set_option maxHeartbeats 400000 in
/-- (3), `q ≥ .40`, `P ≤ .066` -/
lemma s05_hi_d {n q P T : ℝ} (n0 : 0 < n) (n1 : n ≤ 0.05) (P0 : 0 < P) (Q0 : 0 < q) (P1 : P ≤ 0.066) (hP : n / 1.17 ≤ P) (qt : q ≤ 0.442 - 0.12 * n)
    (Th : T ≤ s05_f n ((0.611:ℝ) ^ n) q + 0.1855 * P) : T + 4.38 * n ^ 2 * q ^ 2 / P < 1 := by
  obtain ⟨N9, Ns⟩ := s05_N611 n0 n1
  have fz := (s05_fZ n0 n1).2.2
  obtain ⟨Z, hZ⟩ : ∃ y, y = 0.442 - 0.12 * n := ⟨_, rfl⟩
  rw [← hZ] at fz qt
  have Z2 : Z ≤ 0.442 := by linarith
  have f := s05_fQ (q := q) (Q := Z) n0 n1 N9 Ns qt (by linarith) Z2
  have P117 : n ≤ 1.17 * P := by rw [div_le_iff₀ (by norm_num)] at hP; linarith
  have h2 : q ^ 2 ≤ 0.195364 := (pow_le_pow_left₀ Q0.le (qt.trans Z2) 2).trans (by norm_num)
  obtain ⟨R, hR⟩ : ∃ y, y = 4.38 * n ^ 2 * q ^ 2 / P := ⟨_, rfl⟩
  have eR : R * P = 4.38 * n ^ 2 * q ^ 2 := by rw [hR, div_mul_cancel₀ _ P0.ne']
  rw [← hR]
  have Rs : 0.1855 * P + R ≤ 0.059 := by
    rcases le_total P 0.0427 with c4 | c4
    · have h : R * P ≤ (1.1714 * P) * P := by
        have h1 := pow_le_pow_left₀ n0.le P117 2
        have := mul_le_mul h1 h2 (sq_nonneg _) (sq_nonneg _)
        have := sq_nonneg P
        nlinarith
      have := le_of_mul_le_mul_right h P0
      linarith
    · have h : (0.1855 * P + R) * P ≤ 0.059 * P := by
        have h1 : n ^ 2 ≤ 0.0025 := (pow_le_pow_left₀ n0.le n1 2).trans (by norm_num)
        have := mul_le_mul h1 h2 (sq_nonneg _) (by norm_num)
        have := mul_nonneg (sub_nonneg.2 c4) (sub_nonneg.2 P1)
        nlinarith
      exact le_of_mul_le_mul_right h P0
  linarith

set_option maxHeartbeats 400000 in
/-- (3), `q ≥ .40`, `.066 ≤ P ≤ .10` -/
lemma s05_hi_e {n q P T : ℝ} (n0 : 0 < n) (n1 : n ≤ 0.05) (P0 : 0 < P) (Q0 : 0 < q) (P6 : 0.066 ≤ P) (P1 : P ≤ 0.10) (qt : q ≤ 0.442 - 0.12 * n)
    (Th : T ≤ s05_f n 1 q + 0.1855 * P) : T + 4.38 * n ^ 2 * q ^ 2 / P < 1 := by
  have fz := (s05_fZ n0 n1).2.1
  obtain ⟨Z, hZ⟩ : ∃ y, y = 0.442 - 0.12 * n := ⟨_, rfl⟩
  rw [← hZ] at fz qt
  have Z2 : Z ≤ 0.442 := by linarith
  have f := s05_fQ (s := 0) (q := q) (Q := Z) (N := 1) n0 n1 (by norm_num) (by norm_num) qt (by linarith) Z2
  have h2 : q ^ 2 ≤ 0.195364 := (pow_le_pow_left₀ Q0.le (qt.trans Z2) 2).trans (by norm_num)
  obtain ⟨R, hR⟩ : ∃ y, y = 4.38 * n ^ 2 * q ^ 2 / P := ⟨_, rfl⟩
  have eR : R * P = 4.38 * n ^ 2 * q ^ 2 := by rw [hR, div_mul_cancel₀ _ P0.ne']
  rw [← hR]
  have Rs : 0.1855 * P + R ≤ 0.05 := by
    have h : (0.1855 * P + R) * P ≤ 0.05 * P := by
      have h1 : n ^ 2 ≤ 0.0025 := (pow_le_pow_left₀ n0.le n1 2).trans (by norm_num)
      have := mul_le_mul h1 h2 (sq_nonneg _) (by norm_num)
      have := mul_nonneg (sub_nonneg.2 P6) (sub_nonneg.2 P1)
      nlinarith
    exact le_of_mul_le_mul_right h P0
  linarith

/-- the coefficient bound with `I ≥ q/N` -/
lemma s05_hiT {a b : ℝ} {φ : ℝ → ℝ} (hb : 0 < b) (hab : b < a) (hs : a + b < 1) (ha : 0.95 ≤ a) (p : Pr a b φ) (t N : ℝ) (N0 : 0 < N)
    (MN : Mt (dens φ) 1 t ^ (1 - a) ≤ N) :
    Qp a b (dens φ) t * Kj a (sl a (dens φ) t - sl b (dens φ) t) + Pp a b (dens φ) t * Kj b (-(a - b))
      ≤ s05_f (1 - a) N (Qp a b (dens φ) t) + (3.6 * (1 - a) - 1.6 * (1 - a) ^ 2) * Pp a b (dens φ) t := by
  have A := adm hb hab hs p t
  have hI := s05_IN N0 A.u1 A.wu A.I1 MN
  have z := s05_kz A.u1 A.wu A.w0.le hI
  exact s05_Th hb ha (by linarith) (by linarith) A.Q0 A.P0.le A.u1 A.wu A.w0 z

set_option maxHeartbeats 400000 in
/-- END-TURN §3: `P ≥ p_*` after the switch -/
lemma s05_hiP {a b : ℝ} {φ : ℝ → ℝ} (hb : 0 < b) (hab : b < a) (hs : a + b < 1) (ha : 0.95 ≤ a) (p : Pr a b φ)
    {t₁ t : ℝ} (h1 : Pp a b (dens φ) t₁ = (1 - a) / 1.17) (h2 : 1 - sl a (dens φ) t₁ ≤ b) (ht : t₁ ≤ t)
    (hP : (1 - a) / 1.17 ≤ Pp a b (dens φ) t) :
    Qp a b (dens φ) t * Kj a (sl a (dens φ) t - sl b (dens φ) t) + Pp a b (dens φ) t * Kj b (-(a - b))
      + 4.38 * (1 - a) ^ 2 * Qp a b (dens φ) t ^ 2 / Pp a b (dens φ) t < 1 := by
  have A := adm hb hab hs p t
  have asc := (s05_ascent_end hb hab hs ha p t).1
  have z2 := s05_I2 hb hab hs ha p t
  have qt := s05_qZ hb hab hs ha p h1 h2 ht
  have M1c := s05_M1lt hb hab hs ha p t
  have hT := s05_hiT hb hab hs ha p t
  have Th2 := s05_Th hb ha (by linarith : a < 1) (by linarith : b < 1 - a) A.Q0 A.P0.le A.u1 A.wu A.w0 z2
  have ceil := s05_ceil (n := 1 - a) hb hab hs ha p h1 h2 ht rfl
  obtain ⟨n, hn⟩ : ∃ y, y = 1 - a := ⟨_, rfl⟩
  have n0 : 0 < n := by linarith
  have n1 : n ≤ 0.05 := by linarith
  have M606 := (s05_M n0 n1 hb (by linarith)).2
  rw [← hn] at Th2 hP asc qt hT ceil ⊢
  have M0 := A.M0
  have P606 : Pp a b (dens φ) t < 0.606 := lt_of_lt_of_le asc (by linarith)
  replace ceil := ceil P606
  have Q0 := A.Q0
  have P0 := A.P0
  obtain ⟨P, hPd⟩ : ∃ z, z = Pp a b (dens φ) t := ⟨_, rfl⟩
  obtain ⟨q, hq⟩ : ∃ z, z = Qp a b (dens φ) t := ⟨_, rfl⟩
  obtain ⟨M1, hM⟩ : ∃ z, z = Mt (dens φ) 1 t := ⟨_, rfl⟩
  obtain ⟨T, hTd⟩ : ∃ z, z = Qp a b (dens φ) t * Kj a (sl a (dens φ) t - sl b (dens φ) t)
    + Pp a b (dens φ) t * Kj b (-(a - b)) := ⟨_, rfl⟩
  rw [← hTd] at Th2 hT ⊢
  rw [← hPd] at Th2 hT hP P606 P0 ceil M1c ⊢
  rw [← hq] at Th2 hT qt ceil M1c Q0 ⊢
  rw [← hM] at hT M1c M0
  have Kb : (3.6 * n - 1.6 * n ^ 2) * P ≤ 0.1855 * P :=
    mul_le_mul_of_nonneg_right (by nlinarith [sq_nonneg n]) P0.le
  have Th : T ≤ s05_f n (2 ^ n) q + 0.1855 * P := Th2.trans (add_le_add le_rfl Kb)
  have use : ∀ N : ℝ, 0 < N → M1 ^ n ≤ N → T ≤ s05_f n N q + 0.1855 * P := fun N N0 MN =>
    (hT N N0 MN).trans (add_le_add le_rfl Kb)
  rcases le_total q 0.35 with c | c
  · exact s05_hi_a n0 n1 P0 Q0 P606 hP c Th
  obtain ⟨E, E0, E27, ET, qE⟩ := ceil c
  rcases le_or_gt 0.10 P with c1 | c1
  · exact s05_hi_c n0 n1 P0 Q0 c1 qt.le E0 E27 ET qE Th
  rcases le_total q 0.40 with c2 | c2
  · exact s05_hi_b n0 n1 P0 Q0 c1.le hP c2 Th
  have q442 : q ≤ 0.442 := by linarith
  obtain ⟨M11, M66⟩ := M1c c2 q442 c1.le
  rcases le_total P 0.066 with c3 | c3
  · have N0 : (0:ℝ) < (0.611:ℝ) ^ n := rpow_pos_of_pos (by norm_num) _
    have MN : M1 ^ n ≤ (0.611:ℝ) ^ n := rpow_le_rpow M0.le (M66 c3) n0.le
    exact s05_hi_d n0 n1 P0 Q0 c3 hP qt.le (use _ N0 MN)
  · have MN : M1 ^ n ≤ 1 := rpow_le_one M0.le M11.le n0.le
    exact s05_hi_e n0 n1 P0 Q0 c3 c1.le qt.le (use 1 one_pos MN)

/-- `q < 0.30`, `P < p_*` -/
lemma s05_low30 {q I : ℝ} (q0 : 0 ≤ q) (q3 : q ≤ 0.30) (I0 : 0 ≤ I) (I4 : I ≤ 0.425) :
    0 < 0.992 - q * (2.046 + 1 * (1 - 2 * I)) ∧
    0.0982 * q / (0.992 - q * (2.046 + 1 * (1 - 2 * I))) < 0.4 * (1 - 2 * I) / (1 - I) := by
  have F0 : 0 < 0.992 - q * (2.046 + 1 * (1 - 2 * I)) := by
    have := mul_le_mul q3 (show 2.046 + 1 * (1 - 2 * I) ≤ 3.046 by linarith) (by linarith) (by norm_num)
    linarith
  refine ⟨F0, ?_⟩
  rw [div_lt_div_iff₀ F0 (by linarith)]
  have at3 : 0 < 0.4 * (1 - 2 * I) * (0.992 - 0.3 * (3.046 - 2 * I)) - 0.0982 * 0.3 * (1 - I) := by
    have h := s05_quad (A := -0.48) (B := 0.4 * (0.6 - 2 * 0.0782) + 0.02946) (C := 0.4 * 0.0782 - 0.02946)
      (x := 0) (y := 0.425) (i := I) (by norm_num) (by norm_num) (by norm_num) I0 I4
    linarith
  have at0 : 0 < 0.4 * (1 - 2 * I) * 0.992 := by
    have : 0 < 1 - 2 * I := by linarith
    positivity
  have lin : 0.3 * (0.4 * (1 - 2 * I) * (0.992 - q * (3.046 - 2 * I)) - 0.0982 * q * (1 - I))
      = (0.3 - q) * (0.4 * (1 - 2 * I) * 0.992)
        + q * (0.4 * (1 - 2 * I) * (0.992 - 0.3 * (3.046 - 2 * I)) - 0.0982 * 0.3 * (1 - I)) := by ring
  have p : 0 < (0.3 - q) * (0.4 * (1 - 2 * I) * 0.992)
        + q * (0.4 * (1 - 2 * I) * (0.992 - 0.3 * (3.046 - 2 * I)) - 0.0982 * 0.3 * (1 - I)) := by
    rcases eq_or_lt_of_le q0 with c | c
    · rw [← c]; linarith
    · exact add_pos_of_nonneg_of_pos (mul_nonneg (by linarith) at0.le) (mul_pos c at3)
  rw [← lin] at p
  have := pos_of_mul_pos_right p (by norm_num)
  linarith

/-- `0.30 ≤ q`: between `I = q` (`lower`) and `I = J` (`upper`) -/
lemma s05_mid {y q I J : ℝ} (y1 : 1 ≤ y) (q3 : 0.30 ≤ q) (q4 : q ≤ 0.442) (qI : q ≤ I) (IJ : I ≤ J) (J5 : J < 0.5)
    (hJ : J = (1.788 + 0.219 / min y 2) * q * (1 - q)) {E : ℝ} (E0 : 0 ≤ E)
    (hE : E = 0.22 * y ^ 2 / q ^ 2 * exp (-(y * (20 * (0.581 + log (1 - q)))))) :
    0 < 0.992 - q * (2.046 + 0.97 * (1 - 2 * I)) ∧
    0.0982 * q / (0.992 - q * (2.046 + 0.97 * (1 - 2 * I))) < y * (0.4 * (1 - 2 * I) / (1 - I)) + E := by
  have eF : ∀ i : ℝ, 0.992 - q * (2.046 + 0.97 * (1 - 2 * i)) = 0.992 - 3.016 * q + 1.94 * q * i := by
    intro i; ring
  have Fq : 0.037 < 0.992 - 3.016 * q + 1.94 * q * q := by nlinarith
  have Fm : ∀ i, q ≤ i → 0.037 < 0.992 - q * (2.046 + 0.97 * (1 - 2 * i)) := by
    intro i hi
    have := mul_le_mul_of_nonneg_left hi (show 0 ≤ 1.94 * q by linarith)
    rw [eF]; linarith
  -- numerator form
  have conv : ∀ i, q ≤ i → i < 1 →
      (0.0982 * q / (0.992 - q * (2.046 + 0.97 * (1 - 2 * i))) < y * (0.4 * (1 - 2 * i) / (1 - i)) + E ↔
      0 < (y * (0.4 * (1 - 2 * i)) + E * (1 - i)) * (0.992 - 3.016 * q + 1.94 * q * i) - 0.0982 * q * (1 - i)) := by
    intro i hi i1
    have F0 : 0 < 0.992 - q * (2.046 + 0.97 * (1 - 2 * i)) := by linarith [Fm i hi]
    have d : 0 < 1 - i := by linarith
    have e : y * (0.4 * (1 - 2 * i) / (1 - i)) + E = (y * (0.4 * (1 - 2 * i)) + E * (1 - i)) / (1 - i) := by
      field_simp
    rw [e, div_lt_div_iff₀ F0 d, eF, sub_pos]
  have I1 : I < 1 := by linarith
  refine ⟨by linarith [Fm I qI], (conv I qI I1).2 ?_⟩
  have atq : 0 < (y * (0.4 * (1 - 2 * q)) + E * (1 - q)) * (0.992 - 3.016 * q + 1.94 * q * q) - 0.0982 * q * (1 - q) := by
    refine (conv q le_rfl (by linarith)).1 ?_
    have h := lower y1 (le_trans (by norm_num) q3) q4
    rw [hE]
    have e : 0.992 - q * (2.046 + 0.97 * (1 - 2 * q)) = 0.992 - 3.016 * q + 1.94 * q ^ 2 := by ring
    rw [e]; exact h
  have atJ : 0 < (y * (0.4 * (1 - 2 * J)) + E * (1 - J)) * (0.992 - 3.016 * q + 1.94 * q * J) - 0.0982 * q * (1 - J) := by
    refine (conv J (qI.trans IJ) (by linarith)).1 ?_
    have h := s05_upper y1 (le_trans (by norm_num) q3) q4 hJ
    rw [hE]; exact h
  have exp : ∀ i : ℝ, (y * (0.4 * (1 - 2 * i)) + E * (1 - i)) * (0.992 - 3.016 * q + 1.94 * q * i) - 0.0982 * q * (1 - i)
      = (-((0.8 * y + E) * (1.94 * q))) * i ^ 2
        + ((0.4 * y + E) * (1.94 * q) - (0.8 * y + E) * (0.992 - 3.016 * q) + 0.0982 * q) * i
        + ((0.4 * y + E) * (0.992 - 3.016 * q) - 0.0982 * q) := by
    intro i; ring
  rw [exp] at atq atJ ⊢
  refine s05_quad ?_ atq atJ qI IJ
  have : 0 ≤ (0.8 * y + E) * (1.94 * q) := mul_nonneg (by linarith) (by linarith)
  linarith

/-- `exp .581 · 10^n ≤ 1.788 + .219/min(y,2)` for `n = .05/y` -/
lemma s05_J10 {n y : ℝ} (n0 : 0 < n) (n1 : n ≤ 0.05) (hy : y = 0.05 / n) :
    exp 0.581 * (10:ℝ) ^ n ≤ 1.788 + 0.219 / min y 2 := by
  have y1 : 1 ≤ y := by rw [hy, le_div_iff₀ n0]; linarith
  have m1 : 1 ≤ min y 2 := le_min y1 one_le_two
  have m2 : min y 2 ≤ 2 := min_le_right _ _
  obtain ⟨s, hs'⟩ : ∃ s, s = 1 / min y 2 := ⟨_, rfl⟩
  have s1 : s ≤ 1 := by rw [hs', div_le_one (by linarith)]; exact m1
  have s5 : 0.5 ≤ s := by rw [hs', le_div_iff₀ (by linarith)]; linarith
  have ns : n ≤ 0.05 * s := by
    have e : n = 0.05 / y := by rw [hy]; field_simp
    rw [e, hs', mul_one_div]
    exact div_le_div_of_nonneg_left (by norm_num) (by linarith) (min_le_left _ _)
  have l10 : log 10 ≤ 2.302586 := by
    rw [log_le_iff_le_exp (by norm_num)]
    have e : (2.302586:ℝ) = (2:ℕ) * (1:ℝ) + 0.302586 := by norm_num
    rw [e, exp_add, exp_nat_mul]
    have a : (2.7182818283:ℝ) ^ 2 ≤ exp 1 ^ 2 := pow_le_pow_left₀ (by norm_num) exp_one_gt_d9.le 2
    have b := sum_le_exp_of_nonneg (x := 0.302586) (by norm_num) 8
    have b' : 1.353353 ≤ exp 0.302586 := by
      refine le_trans ?_ b
      norm_num [Finset.sum_range_succ, Nat.factorial]
    refine le_trans ?_ (mul_le_mul a b' (by norm_num) (by positivity))
    norm_num
  have h1 : exp 0.581 * (10:ℝ) ^ n ≤ exp (0.581 + 0.1151293 * s) := by
    rw [rpow_def_of_pos (by norm_num), exp_add]
    refine mul_le_mul_of_nonneg_left (exp_le_exp.2 ?_) (exp_pos _).le
    have := mul_le_mul l10 ns n0.le (by norm_num : (0:ℝ) ≤ 2.302586)
    linarith
  have cv := convexOn_exp.2 (mem_univ (0.581 + 0.1151293 * 0.5 : ℝ)) (mem_univ (0.581 + 0.1151293 : ℝ))
    (show 0 ≤ 2 - 2 * s by linarith) (show 0 ≤ 2 * s - 1 by linarith) (by ring)
  simp only [smul_eq_mul] at cv
  have e : (2 - 2 * s) * (0.581 + 0.1151293 * 0.5) + (2 * s - 1) * (0.581 + 0.1151293) = 0.581 + 0.1151293 * s := by
    ring
  rw [e] at cv
  have hi : exp (0.581 + 0.1151293) ≤ 2.007 := by
    have b := exp_bound' (x := 0.6961293) (by norm_num) (by norm_num) (n := 9) (by norm_num)
    rw [show (0.581 + 0.1151293 : ℝ) = 0.6961293 by norm_num]
    refine b.trans ?_
    norm_num [Finset.sum_range_succ, Nat.factorial]
  have lo : exp (0.581 + 0.1151293 * 0.5) ≤ 1.8975 := by
    have b := exp_bound' (x := 0.63856465) (by norm_num) (by norm_num) (n := 9) (by norm_num)
    rw [show (0.581 + 0.1151293 * 0.5 : ℝ) = 0.63856465 by norm_num]
    refine b.trans ?_
    norm_num [Finset.sum_range_succ, Nat.factorial]
  have h2 := mul_le_mul_of_nonneg_left lo (show 0 ≤ 2 - 2 * s by linarith)
  have h3 := mul_le_mul_of_nonneg_left hi (show 0 ≤ 2 * s - 1 by linarith)
  have e2 : 0.219 / min y 2 = 0.219 * s := by rw [hs']; ring
  rw [e2]
  linarith

set_option maxHeartbeats 400000 in
/-- END-COMMON: `q < 0.30` -/
lemma s05_lo_s {n y q P I ρ u w K : ℝ} (n0 : 0 < n) (n1 : n ≤ 0.05) (hy : y = 0.05 / n) (y1 : 1 ≤ y) (Q0 : 0 < q) (q442 : q ≤ 0.442)
    (P0 : 0 < P) (I0 : 0 ≤ I) (Ih : I ≤ 0.5) (I1' : 0 < 1 - I) (hρ : ρ = (1 - 2 * I) / (1 - I))
    (ρ0 : 0 ≤ ρ) (ρ1 : ρ ≤ 1) (z : (u - w) / (2 - (u - w)) ≤ 1 - 2 * I) (k2 : u - w < 2)
    (c0 : 2 + 1.16 * n - 5 * n ^ 2 ≤ 2.046)
    (Ka : K ≤ 2 + 1.16 * n - 5 * n ^ 2 + (u - w) / (2 - (u - w)) ∧
      (u - w ≤ 4 / 7 → K ≤ 2 + 1.16 * n - 5 * n ^ 2 + (1 - 1.19 * n) * ((u - w) / (2 - (u - w))))) (c : q < 0.30) (I425 : I < 0.425) :
    ∃ c S : ℝ, K ≤ 2.046 + c * (1 - 2 * I) ∧ 0 < 0.992 - q * (2.046 + c * (1 - 2 * I)) ∧
      0.098196 * q / (0.992 - q * (2.046 + c * (1 - 2 * I))) < y * S ∧
      (ρ * n * q ≤ 0.019 → S ≤ 0.4 * ρ + 0.44 * P / (n * q)) ∧ S = 0.4 * ρ + 0.44 * P / (n * q) ∧ ρ * n * q ≤ 0.019 := by
  have drop : ∀ F : ℝ, 0 < F → 0.098196 * q / F ≤ 0.0982 * q / F := fun F F0 =>
    div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (by norm_num) Q0.le) F0.le
  obtain ⟨F0, h⟩ := s05_low30 Q0.le c.le I0 I425.le
  refine ⟨1, _, Ka.1.trans (by linarith), F0, ?_, fun _ => le_rfl, rfl, ?_⟩
  · have hC : 0.4 * (1 - 2 * I) / (1 - I) = 0.4 * ρ := by rw [hρ]; ring
    rw [hC] at h
    have e0 : 0 ≤ 0.44 * P / (n * q) := div_nonneg (by linarith) (mul_pos n0 Q0).le
    have := mul_le_mul_of_nonneg_right y1 (show 0 ≤ 0.4 * ρ + 0.44 * P / (n * q) by linarith)
    linarith [drop _ F0]
  · have := mul_le_mul ρ1 (mul_le_mul n1 c.le Q0.le (by norm_num)) (mul_pos n0 Q0).le zero_le_one
    linarith

set_option maxHeartbeats 400000 in
/-- END-COMMON: `0.30 ≤ q` -/
lemma s05_lo_l {n y q P I ρ u w K : ℝ} (n0 : 0 < n) (n1 : n ≤ 0.05) (hy : y = 0.05 / n) (y1 : 1 ≤ y) (Q0 : 0 < q) (q442 : q ≤ 0.442)
    (P0 : 0 < P) (I0 : 0 ≤ I) (Ih : I ≤ 0.5) (I1' : 0 < 1 - I) (hρ : ρ = (1 - 2 * I) / (1 - I))
    (ρ0 : 0 ≤ ρ) (ρ1 : ρ ≤ 1) (z : (u - w) / (2 - (u - w)) ≤ 1 - 2 * I) (k2 : u - w < 2)
    (c0 : 2 + 1.16 * n - 5 * n ^ 2 ≤ 2.046)
    (Ka : K ≤ 2 + 1.16 * n - 5 * n ^ 2 + (u - w) / (2 - (u - w)) ∧
      (u - w ≤ 4 / 7 → K ≤ 2 + 1.16 * n - 5 * n ^ 2 + (1 - 1.19 * n) * ((u - w) / (2 - (u - w))))) (c : 0.30 ≤ q) (qI : q ≤ I)
    (PL : exp (-(0.581 + log (1 - q)) / n) / (40 * q) ≤ P)
    (IJ0 : I ≤ exp 0.581 * (10 : ℝ) ^ n * q * (1 - q)) :
    ∃ c S : ℝ, K ≤ 2.046 + c * (1 - 2 * I) ∧ 0 < 0.992 - q * (2.046 + c * (1 - 2 * I)) ∧
      0.098196 * q / (0.992 - q * (2.046 + c * (1 - 2 * I))) < y * S ∧
      (ρ * n * q ≤ 0.019 → S ≤ 0.4 * ρ + 0.44 * P / (n * q)) ∧ S = 0.4 * ρ + 0.44 * P / (n * q) ∧ ρ * n * q ≤ 0.019 := by
  have drop : ∀ F : ℝ, 0 < F → 0.098196 * q / F ≤ 0.0982 * q / F := fun F F0 =>
    div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (by norm_num) Q0.le) F0.le
  have J10 := s05_J10 n0 n1 hy
  obtain ⟨J, hJ⟩ : ∃ J, J = (1.788 + 0.219 / min y 2) * q * (1 - q) := ⟨_, rfl⟩
  have q1q : 0 ≤ q * (1 - q) := mul_nonneg Q0.le (by linarith)
  have IJ : I ≤ J := by
    refine IJ0.trans ?_
    have := mul_le_mul_of_nonneg_right J10 q1q
    rw [hJ]
    linarith
  have J5 : J < 0.5 := by
    have m : 0.219 / min y 2 ≤ 0.219 := div_le_self (by norm_num) (le_min y1 one_le_two)
    have qq : q * (1 - q) ≤ 0.2467 := by nlinarith
    have := mul_le_mul (show 1.788 + 0.219 / min y 2 ≤ 2.007 by linarith) qq q1q (by norm_num)
    rw [hJ]
    linarith
  obtain ⟨E, hE⟩ : ∃ E, E = 0.22 * y ^ 2 / q ^ 2 * exp (-(y * (20 * (0.581 + log (1 - q))))) := ⟨_, rfl⟩
  have E0 : 0 ≤ E := by rw [hE]; positivity
  obtain ⟨F0, h⟩ := s05_mid y1 c q442 qI IJ J5 hJ E0 hE
  have z4 : (u - w) / (2 - (u - w)) ≤ 0.4 := by linarith
  have k47 : u - w ≤ 4 / 7 := by
    rw [div_le_iff₀ (by linarith)] at z4; linarith
  have Ka' : K ≤ 2.046 + 0.97 * (1 - 2 * I) := by
    refine (Ka.2 k47).trans ?_
    have c1 : 0 ≤ 1 - 1.19 * n := by linarith
    have h1 := mul_le_mul_of_nonneg_left z c1
    have W0 : 0 ≤ 1 - 2 * I := by linarith
    have W4 : 1 - 2 * I ≤ 0.4 := by linarith
    rcases le_total (1.19 * n) 0.03 with d | d
    · have := mul_le_mul_of_nonneg_left W4 (show 0 ≤ 0.03 - 1.19 * n by linarith)
      have : 2 + 1.16 * n - 5 * n ^ 2 + 0.4 * (0.03 - 1.19 * n) ≤ 2.046 := by nlinarith
      linarith
    · have := mul_nonneg (show 0 ≤ 1.19 * n - 0.03 by linarith) W0
      linarith
  have ρ47 : ρ ≤ 4 / 7 := by rw [hρ, div_le_iff₀ I1']; linarith
  refine ⟨0.97, _, Ka', F0, ?_, fun _ => le_rfl, rfl, ?_⟩
  · have hC : 0.4 * (1 - 2 * I) / (1 - I) = 0.4 * ρ := by rw [hρ]; ring
    rw [hC] at h
    have PE : E ≤ y * (0.44 * P / (n * q)) := by
      have e : y * (0.44 * P / (n * q)) = 8.8 * y ^ 2 / q * P := by
        have n' : n = 0.05 / y := by rw [hy]; field_simp
        have : y ≠ 0 := by linarith
        have := Q0.ne'
        rw [n']; field_simp; ring
      have eE : E = 8.8 * y ^ 2 / q * (exp (-(y * (20 * (0.581 + log (1 - q))))) / (40 * q)) := by
        rw [hE]
        have := Q0.ne'
        field_simp; ring
      have ex : -(0.581 + log (1 - q)) / n = -(y * (20 * (0.581 + log (1 - q)))) := by
        rw [hy]; have := n0.ne'; field_simp; ring
      rw [ex] at PL
      rw [e, eE]
      exact mul_le_mul_of_nonneg_left PL (div_nonneg (by positivity) Q0.le)
    have e2 : y * (0.4 * ρ + 0.44 * P / (n * q)) = y * (0.4 * ρ) + y * (0.44 * P / (n * q)) := by ring
    linarith [drop _ F0]
  · have := mul_le_mul ρ47 (mul_le_mul n1 q442 Q0.le (by norm_num)) (mul_pos n0 Q0).le (by norm_num : (0:ℝ) ≤ 4/7)
    linarith

set_option maxHeartbeats 400000 in
/-- END-COMMON: `P < p_*` after the switch -/
lemma s05_loP {a b : ℝ} {φ : ℝ → ℝ} (hb : 0 < b) (hab : b < a) (hs : a + b < 1) (ha : 0.95 ≤ a) (p : Pr a b φ)
    {t₁ t : ℝ} (h1 : Pp a b (dens φ) t₁ = (1 - a) / 1.17) (h2 : 1 - sl a (dens φ) t₁ ≤ b) (ht : t₁ ≤ t)
    (hP : Pp a b (dens φ) t < (1 - a) / 1.17) :
    ∃ F S : ℝ, 0 < F ∧ F ≤ 1 - Qp a b (dens φ) t * Kj a (sl a (dens φ) t - sl b (dens φ) t)
        - Pp a b (dens φ) t * Kj b (-(a - b)) ∧
      0.098196 * Qp a b (dens φ) t / F < 0.05 / (1 - a) * S ∧
      S ≤ 0.9 * Pp a b (dens φ) t / (2.004 * (1 - a) * Qp a b (dens φ) t)
        + 0.4 * (sl a (dens φ) t - sl b (dens φ) t) := by
  have A := adm hb hab hs p t
  have asc := (s05_ascent_end hb hab hs ha p t).2
  have q1 := s05_q1 hb hab hs ha p h1 h2 ht hP
  obtain ⟨τ, V⟩ := s05_visit hb hab hs p h1 h2 ht hP
  have T := s05_tilt hb hab hs ha p V
  obtain ⟨n, hn⟩ : ∃ y, y = 1 - a := ⟨_, rfl⟩
  have n0 : 0 < n := by linarith
  have n1 : n ≤ 0.05 := by linarith
  have bn : b < n := by linarith
  have ea : a = 1 - n := by linarith
  have u1 := A.u1
  have wu := A.wu
  have w0 := A.w0
  have Q0 := A.Q0
  have P0 := A.P0
  have Ka := s05_Ka2 (k := sl a (dens φ) t - sl b (dens φ) t) n0 n1 (by linarith) (by linarith)
  have Kb := ps_Kb_common (n := n) (b := b) hb (by linarith) (by linarith)
  rw [← ea] at Ka
  rw [show -(1 - n - b) = -(a - b) by rw [ea]] at Kb
  rw [← hn] at T q1 hP ⊢
  obtain ⟨P, hPd⟩ : ∃ z, z = Pp a b (dens φ) t := ⟨_, rfl⟩
  obtain ⟨q, hq⟩ : ∃ z, z = Qp a b (dens φ) t := ⟨_, rfl⟩
  obtain ⟨u, hu⟩ : ∃ z, z = sl a (dens φ) t := ⟨_, rfl⟩
  obtain ⟨w, hw⟩ : ∃ z, z = sl b (dens φ) t := ⟨_, rfl⟩
  rw [← hPd] at hP P0 asc ⊢
  rw [← hq] at T q1 Q0 ⊢
  rw [← hu] at u1 wu Ka T ⊢
  rw [← hw] at wu w0 Ka T asc ⊢
  obtain ⟨I, hI⟩ : ∃ z, z = (1 - u) / (2 - u - w) := ⟨_, rfl⟩
  rw [← hI] at T
  have d0 : 0 < 2 - u - w := by linarith
  have I0 : 0 ≤ I := hI ▸ div_nonneg (by linarith) d0.le
  have Ih : I ≤ 0.5 := by rw [hI, div_le_iff₀ d0]; linarith
  have z := s05_kz (x := I) u1 wu w0.le hI.le
  have zk0 : 0 ≤ (u - w) / (2 - (u - w)) := div_nonneg (by linarith) (by linarith)
  have p43 : P ≤ 0.0428 := by
    rw [lt_div_iff₀ (by norm_num)] at hP; linarith
  have KbP : P * Kj b (-(a - b)) ≤ 0.008 := by
    have h : Kj b (-(a - b)) ≤ 0.18 := Kb.trans (by nlinarith [sq_nonneg n])
    have := mul_le_mul_of_nonneg_left h P0.le
    linarith
  have Th : ∀ c : ℝ, Kj a (u - w) ≤ 2.046 + c * (1 - 2 * I) →
      0.992 - q * (2.046 + c * (1 - 2 * I)) ≤ 1 - q * Kj a (u - w) - P * Kj b (-(a - b)) := by
    intro c h
    have := mul_le_mul_of_nonneg_left h Q0.le
    linarith
  have c0 : 2 + 1.16 * n - 5 * n ^ 2 ≤ 2.046 := by nlinarith
  -- `ρ = (1-2I)/(1-I) = k/ℓ`
  obtain ⟨ρ, hρ⟩ : ∃ z, z = (1 - 2 * I) / (1 - I) := ⟨_, rfl⟩
  have I1' : 0 < 1 - I := by linarith
  have ρ0 : 0 ≤ ρ := hρ ▸ div_nonneg (by linarith) I1'.le
  have ρ1 : ρ ≤ 1 := by rw [hρ, div_le_one I1']; linarith
  have kρ : u - w = ρ * (1 - w) := by
    have l0 : 1 - w ≠ 0 := by linarith
    have e1 : 1 - I = (1 - w) / (2 - u - w) := by
      rw [hI]; have := d0.ne'; field_simp; ring
    have e2 : 1 - 2 * I = (u - w) / (2 - u - w) := by
      rw [hI]; have := d0.ne'; field_simp; ring
    rw [hρ, e1, e2]
    have := d0.ne'
    field_simp
  have Sb : ρ * n * q ≤ 0.019 →
      0.4 * ρ + 0.44 * P / (n * q) ≤ 0.9 * P / (2.004 * n * q) + 0.4 * (u - w) := by
    intro h
    have nq : 0 < n * q := mul_pos n0 Q0
    have k1 : ρ * (1 - 1.17 * P) ≤ u - w := by
      rw [kρ]; exact mul_le_mul_of_nonneg_left (by linarith) ρ0
    have main : 0.44 * P / (n * q) + 0.468 * P * ρ ≤ 0.9 * P / (2.004 * n * q) := by
      have e1 : 0.44 * P / (n * q) + 0.468 * P * ρ = P * (0.44 + 0.468 * (ρ * n * q)) / (n * q) := by
        have := n0.ne'
        have := Q0.ne'
        field_simp
      have e2 : 0.9 * P / (2.004 * n * q) = P * (0.9 / 2.004) / (n * q) := by ring
      rw [e1, e2]
      refine div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ P0.le) nq.le
      norm_num
      linarith
    linarith
  obtain ⟨y, hy⟩ : ∃ y, y = 0.05 / n := ⟨_, rfl⟩
  have y1 : 1 ≤ y := by rw [hy, le_div_iff₀ n0]; linarith
  rw [← hy]
  have q442 : q ≤ 0.442 := by linarith
  have c3 : ρ * n * q ≤ 0.019 →
      0.4 * ρ + 0.44 * P / (n * q) ≤ 0.9 * P / (2.004 * n * q) + 0.4 * (u - w) := Sb
  have res : ∃ c S : ℝ, Kj a (u - w) ≤ 2.046 + c * (1 - 2 * I) ∧ 0 < 0.992 - q * (2.046 + c * (1 - 2 * I)) ∧
      0.098196 * q / (0.992 - q * (2.046 + c * (1 - 2 * I))) < y * S ∧
      (ρ * n * q ≤ 0.019 → S ≤ 0.4 * ρ + 0.44 * P / (n * q)) ∧ S = 0.4 * ρ + 0.44 * P / (n * q) ∧ ρ * n * q ≤ 0.019 := by
    rcases lt_or_ge q 0.30 with c | c
    · exact s05_lo_s n0 n1 hy y1 Q0 q442 P0 I0 Ih I1' hρ ρ0 ρ1 z (by linarith) c0 Ka c (T.1 c.le)
    · have T2 := T.2.1 (by linarith)
      have PL := T2.2
      rw [max_eq_right c, ← hPd] at PL
      exact s05_lo_l n0 n1 hy y1 Q0 q442 P0 I0 Ih I1' hρ ρ0 ρ1 z (by linarith) c0 Ka c T2.1 PL (T.2.2 c)
  obtain ⟨c, S, hK, F0, FD, _, eS, h19⟩ := res
  exact ⟨_, S, F0, Th c hK, FD, eS ▸ c3 h19⟩

set_option maxHeartbeats 400000 in
/-- the estimate after the switch -/
lemma s05_after {a b : ℝ} {φ : ℝ → ℝ} (hb : 0 < b) (hab : b < a) (hs : a + b < 1) (ha : 0.95 ≤ a) (p : Pr a b φ)
    {t₁ t : ℝ} (h1 : Pp a b (dens φ) t₁ = (1 - a) / 1.17) (h2 : 1 - sl a (dens φ) t₁ ≤ b) (ht : t₁ ≤ t) :
    0 < 1 - Qp a b (dens φ) t * Kj a (sl a (dens φ) t - sl b (dens φ) t) - Pp a b (dens φ) t * Kj b (-(a - b)) ∧
    1.4 ^ 2 * ((1 - a ^ 2) * Qp a b (dens φ) t / Real.Gamma (2 - a)) ^ 2 <
      2 * (1 - Qp a b (dens φ) t * Kj a (sl a (dens φ) t - sl b (dens φ) t) - Pp a b (dens φ) t * Kj b (-(a - b))) *
        ((a - b) * ((1 - b ^ 2) * Pp a b (dens φ) t / Real.Gamma (2 - b)) +
          0.4 * (sl a (dens φ) t - sl b (dens φ) t) * ((1 - a ^ 2) * Qp a b (dens φ) t / Real.Gamma (2 - a))) := by
  have H := adm hb hab hs p t
  have a1 : a < 1 := by linarith
  have b05 : b ≤ 0.05 := by linarith
  have A := s05_A ha a1 H.Q0
  have B := s05_Bc hb b05 H.P0.le
  have hi := fun h => s05_hiP hb hab hs ha p h1 h2 ht h
  have lo := fun h => s05_loP hb hab hs ha p h1 h2 ht h
  have Q0 := H.Q0
  have P0 := H.P0
  have k0 : 0 ≤ sl a (dens φ) t - sl b (dens φ) t := by linarith [H.wu]
  obtain ⟨n, hn⟩ : ∃ y, y = 1 - a := ⟨_, rfl⟩
  have n0 : 0 < n := by linarith
  have n1 : n ≤ 0.05 := by linarith
  rw [← hn] at A hi lo
  obtain ⟨P, hPd⟩ : ∃ z, z = Pp a b (dens φ) t := ⟨_, rfl⟩
  obtain ⟨q, hq⟩ : ∃ z, z = Qp a b (dens φ) t := ⟨_, rfl⟩
  obtain ⟨k, hk⟩ : ∃ z, z = sl a (dens φ) t - sl b (dens φ) t := ⟨_, rfl⟩
  rw [← hPd] at B P0 hi lo ⊢
  rw [← hq] at A Q0 hi lo ⊢
  rw [← hk] at k0 hi lo ⊢
  obtain ⟨A0, Au⟩ := A
  obtain ⟨Aa, hA⟩ : ∃ z, z = (1 - a ^ 2) * q / Gamma (2 - a) := ⟨_, rfl⟩
  obtain ⟨Bb, hB⟩ : ∃ z, z = (1 - b ^ 2) * P / Gamma (2 - b) := ⟨_, rfl⟩
  rw [← hA] at A0 Au ⊢
  rw [← hB] at B ⊢
  have d9 : 0.9 ≤ a - b := by linarith
  have dB : 0.9 * P ≤ (a - b) * Bb := mul_le_mul d9 B P0.le (by linarith)
  have kA : 0 ≤ k * Aa := mul_nonneg k0 A0.le
  rcases le_or_gt (n / 1.17) P with c | c
  · have h := hi c
    obtain ⟨D, hD⟩ : ∃ y, y = 1 - q * Kj a k - P * Kj b (-(a - b)) := ⟨_, rfl⟩
    rw [← hD]
    have R0 : 0 < 4.38 * n ^ 2 * q ^ 2 / P := div_pos (by positivity) P0
    have RD : 4.38 * n ^ 2 * q ^ 2 / P < D := by linarith
    have D0 : 0 < D := R0.trans RD
    refine ⟨D0, ?_⟩
    rw [div_lt_iff₀ P0] at RD
    have A2 := pow_le_pow_left₀ A0.le Au 2
    have S : 0.9 * P ≤ (a - b) * Bb + 0.4 * k * Aa := by linarith
    have := mul_le_mul_of_nonneg_left S (show 0 ≤ 2 * D by linarith)
    have nq : 0 ≤ n ^ 2 * q ^ 2 := by positivity
    linarith
  · obtain ⟨F, S, F0, FD, h, Sle⟩ := lo c
    obtain ⟨D, hD⟩ : ∃ y, y = 1 - q * Kj a k - P * Kj b (-(a - b)) := ⟨_, rfl⟩
    rw [← hD] at FD ⊢
    have D0 : 0 < D := F0.trans_le FD
    refine ⟨D0, ?_⟩
    have nq : 0 < 2.004 * n * q := by positivity
    have S1 : Aa * S ≤ (a - b) * Bb + 0.4 * k * Aa := by
      have m := mul_le_mul_of_nonneg_left Sle A0.le
      have h2 : Aa * (0.9 * P / (2.004 * n * q)) ≤ 0.9 * P := by
        rw [mul_div_assoc', div_le_iff₀ nq]
        have := mul_le_mul_of_nonneg_right Au (show 0 ≤ 0.9 * P by linarith)
        linarith
      linarith
    have h' : 0.098196 * q / F * n < 0.05 * S := by
      have := mul_lt_mul_of_pos_right h n0
      have e : 0.05 / n * S * n = 0.05 * S := by field_simp
      linarith
    have S0 : 0 < S := by
      have : 0 < 0.098196 * q / F * n := mul_pos (div_pos (by positivity) F0) n0
      linarith
    have h'' : 0.098196 * q * n < 0.05 * S * F := by
      have := mul_lt_mul_of_pos_right h' F0
      have e : 0.098196 * q / F * n * F = 0.098196 * q * n := by field_simp
      linarith
    have SD : 0.098196 * q * n < 0.05 * S * D := lt_of_lt_of_le h'' (mul_le_mul_of_nonneg_left FD (by linarith))
    have key : 0.98 * Aa < S * D := by
      have := mul_le_mul_of_nonneg_left Au (show (0:ℝ) ≤ 0.98 by norm_num)
      have : 0 < q * n := mul_pos Q0 n0
      linarith
    have k1 := mul_lt_mul_of_pos_left key A0
    have k2 := mul_le_mul_of_nonneg_left S1 D0.le
    linarith
end
end Smol1
