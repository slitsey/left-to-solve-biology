import Pos.S15Ig
/-! S15 profile estimates, part n: RISE-TRANSFER, the derivative comparison (1). -/
open MeasureTheory Set Filter Topology Real Bio.smoluchowski_self_similar_uniqueness
namespace Smol1
noncomputable section

/-- `z < z1` from `z e^{-z} < z1 e^{-z1}` below `1` -/
lemma si_zmono {z z1 : ℝ} (h : z * exp (-z) < z1 * exp (-z1)) (z1' : z ≤ 1) (z10 : 0 ≤ z1) : z < z1 := by
  by_contra c
  push Not at c
  refine absurd h (not_lt.2 ?_)
  have h1 := add_one_le_exp (-(z - z1))
  have h2 : z1 ≤ z * (1 - (z - z1)) := by
    have := mul_le_of_le_one_left (sub_nonneg.2 c) z1'
    linarith
  have h3 := mul_le_mul_of_nonneg_left (show 1 - (z - z1) ≤ exp (-(z - z1)) by linarith) (z10.trans c)
  have h4 := mul_le_mul_of_nonneg_right (h2.trans h3) (exp_pos (-z1)).le
  have e : z * exp (-(z - z1)) * exp (-z1) = z * exp (-z) := by rw [mul_assoc, ← exp_add]; ring_nf
  rwa [e] at h4

/-- `(1+a h)/(1+a) ≤ h^{1/2}` while `a h ≤ 1` -/
lemma si_half {a h : ℝ} (a0 : 0 ≤ a) (h1 : 1 ≤ h) (ah : a * h ≤ 1) : 1 + a * h ≤ (1 + a) * h ^ (1 / 2 : ℝ) := by
  rw [← sqrt_eq_rpow]
  set s := sqrt h with hs
  have s1 : 1 ≤ s := by rw [hs]; exact le_sqrt_of_sq_le (by linarith)
  have e : h = s ^ 2 := (sq_sqrt (by linarith)).symm
  rw [e] at ah ⊢
  have as : a * s ≤ 1 := by
    have := mul_le_mul_of_nonneg_left (show s ≤ s ^ 2 by nlinarith only [s1]) a0
    linarith
  nlinarith only [mul_nonneg (show 0 ≤ s - 1 by linarith) (show 0 ≤ 1 - a * s by linarith)]

/-- the height bound: `P/n ≤ (1+R)^{4.8} (q/R)^{5.8}/.15` -/
lemma si_Pn {n b P q R : ℝ} (n0 : 0 < n) (n1 : n ≤ 0.15) (b0 : 0 ≤ b) (b13 : b ≤ 0.13) (P0 : 0 < P) (q0 : 0 < q)
    (R0 : 0 < R) (I : R * P ^ (n / (1 - b)) * (1 + R) ^ (n / (1 - b)) ≤ q * (1 + R))
    (base : q * (1 + R) / R ≤ 0.61) : P / n ≤ (1 + R) ^ (4.8:ℝ) * (q / R) ^ (5.8:ℝ) / 0.15 := by
  have m0 : 0 < 1 - b := by linarith
  set r := n / (1 - b) with hr
  have r0 : 0 < r := div_pos n0 m0
  have R1 : 0 < 1 + R := by linarith
  set B := q * (1 + R) / R with hB
  have B0 : 0 < B := div_pos (mul_pos q0 R1) R0
  have h1 : (P * (1 + R)) ^ r ≤ B := by
    rw [mul_rpow P0.le R1.le, hB, le_div_iff₀ R0]
    linear_combination I
  have h2 : P * (1 + R) ≤ B ^ (1 / r) := by
    have := rpow_le_rpow (rpow_nonneg (mul_nonneg P0.le R1.le) r) h1 (show 0 ≤ 1 / r by positivity)
    rwa [← rpow_mul (mul_nonneg P0.le R1.le), mul_one_div_cancel r0.ne', rpow_one] at this
  have lB : log B ≤ -0.45 := by
    have h1 : log B ≤ log 0.61 := log_le_log B0 base
    have h2 : log 0.61 ≤ -0.45 := by
      have e : log (0.61:ℝ) = -log (100 / 61) := by rw [← log_inv]; norm_num
      have : (0.45:ℝ) ≤ log (100 / 61) := si_llb (by norm_num) (by norm_num)
      rw [e]; linarith
    linarith
  have h3 : B ^ (1 / r) ≤ B ^ (0.87 / n) := by
    refine rpow_le_rpow_of_exponent_ge B0 (base.trans (by norm_num)) ?_
    rw [hr, one_div_div]
    exact div_le_div_of_nonneg_right (by linarith) n0.le
  have h4 : B ^ (0.87 / n) / n ≤ B ^ (5.8:ℝ) / 0.15 := by
    have e : B ^ (0.87 / n) = B ^ (5.8:ℝ) * exp (log B * (0.87 / n - 5.8)) := by
      rw [rpow_def_of_pos B0, rpow_def_of_pos B0, ← exp_add]; ring_nf
    have k : exp (log B * (0.87 / n - 5.8)) ≤ n / 0.15 := by
      have x0 : 0 < n / 0.15 := by positivity
      rw [← exp_log x0]
      refine exp_le_exp.2 ?_
      have e1 : (0.87:ℝ) / n - 5.8 = 0.87 / 0.15 * (0.15 / n - 1) := by field_simp; ring
      have e0 : 0 ≤ (0.87:ℝ) / n - 5.8 := by
        rw [sub_nonneg, le_div_iff₀ n0]; linarith
      have h5 := mul_le_mul_of_nonneg_right lB e0
      have h6 := one_sub_inv_le_log_of_pos x0
      rw [inv_div] at h6
      have h7 : 0 ≤ (0.15:ℝ) / n - 1 := by rw [sub_nonneg, le_div_iff₀ n0]; linarith
      rw [e1] at h5 ⊢
      linarith
    rw [e, div_le_div_iff₀ n0 (by norm_num)]
    have := mul_le_mul_of_nonneg_left k (rpow_nonneg B0.le (5.8:ℝ))
    have e2 : B ^ (5.8:ℝ) * (n / 0.15) * 0.15 = B ^ (5.8:ℝ) * n := by field_simp
    have := mul_le_mul_of_nonneg_right this (show (0:ℝ) ≤ 0.15 by norm_num)
    linarith
  have h5 : P * (1 + R) / n ≤ B ^ (5.8:ℝ) / 0.15 :=
    (div_le_div_of_nonneg_right (h2.trans h3) n0.le).trans h4
  have e : B ^ (5.8:ℝ) = (1 + R) ^ (5.8:ℝ) * (q / R) ^ (5.8:ℝ) := by
    rw [← mul_rpow R1.le (div_nonneg q0.le R0.le)]; congr 1; rw [hB]; ring
  have e2 : (1 + R) ^ (5.8:ℝ) = (1 + R) ^ (4.8:ℝ) * (1 + R) := by
    conv_rhs => rw [show (1 + R) ^ (4.8:ℝ) * (1 + R) = (1 + R) ^ (4.8:ℝ) * (1 + R) ^ (1:ℝ) by rw [rpow_one]]
    rw [← rpow_add R1]; norm_num
  rw [e, e2] at h5
  have e3 : P * (1 + R) / n = P / n * (1 + R) := by ring
  have e4 : (1 + R) ^ (4.8:ℝ) * (1 + R) * (q / R) ^ (5.8:ℝ) / 0.15
      = (1 + R) ^ (4.8:ℝ) * (q / R) ^ (5.8:ℝ) / 0.15 * (1 + R) := by ring
  rw [e3, e4] at h5
  exact le_of_mul_le_mul_right h5 R1

/-- the same with `R = a h`, `h ≥ 1`: `P/n ≤ (1+a)^{4.8} (q/a)^{5.8} h^{-3.4}/.15` -/
lemma si_Pnh {n b P q a h : ℝ} (n0 : 0 < n) (n1 : n ≤ 0.15) (b0 : 0 ≤ b) (b13 : b ≤ 0.13) (P0 : 0 < P) (q0 : 0 < q)
    (a0 : 0 < a) (h1 : 1 ≤ h) (ah : a * h ≤ 1)
    (I : a * h * P ^ (n / (1 - b)) * (1 + a * h) ^ (n / (1 - b)) ≤ q * (1 + a * h))
    (base : q * (1 + a) / a ≤ 0.61) :
    P / n ≤ (1 + a) ^ (4.8:ℝ) * (q / a) ^ (5.8:ℝ) / 0.15 * h ^ (-(3.4:ℝ)) := by
  have h0 : 0 < h := by linarith
  have R0 : 0 < a * h := mul_pos a0 h0
  have base' : q * (1 + a * h) / (a * h) ≤ 0.61 := by
    refine le_trans ?_ base
    rw [div_le_div_iff₀ R0 a0]
    have := mul_le_mul_of_nonneg_left h1 (mul_nonneg q0.le a0.le)
    nlinarith only [this]
  have k := si_Pn n0 n1 b0 b13 P0 q0 R0 I base'
  refine k.trans ?_
  have e1 : (1 + a * h) ^ (4.8:ℝ) ≤ (1 + a) ^ (4.8:ℝ) * h ^ (2.4:ℝ) := by
    have := rpow_le_rpow (by positivity) (si_half a0.le h1 ah) (show (0:ℝ) ≤ 4.8 by norm_num)
    rw [mul_rpow (by positivity) (rpow_nonneg h0.le _), ← rpow_mul h0.le] at this
    refine this.trans (le_of_eq ?_)
    norm_num
  have e2 : (q / (a * h)) ^ (5.8:ℝ) = (q / a) ^ (5.8:ℝ) * h ^ (-(5.8:ℝ)) := by
    rw [← div_div, div_rpow (div_nonneg q0.le a0.le) h0.le, rpow_neg h0.le]; ring
  have e3 : h ^ (2.4:ℝ) * h ^ (-(5.8:ℝ)) = h ^ (-(3.4:ℝ)) := by rw [← rpow_add h0]; norm_num
  have := mul_le_mul_of_nonneg_right e1 (show 0 ≤ (q / (a * h)) ^ (5.8:ℝ) by positivity)
  have := div_le_div_of_nonneg_right this (show (0:ℝ) ≤ 0.15 by norm_num)
  refine this.trans (le_of_eq ?_)
  rw [e2, ← e3]; ring

/-- `h - e ≤ m h^{3.4}` for all `h ≥ 1`, by the tangent at `1` -/
lemma si_hmax {e h m : ℝ} (h1 : 1 ≤ h) (v : 1 - e ≤ m) (s : 1 ≤ 3.4 * m) : h - e ≤ m * h ^ (3.4:ℝ) := by
  have b := one_add_mul_self_le_rpow_one_add (s := h - 1) (p := 3.4) (by linarith) (by norm_num)
  rw [add_sub_cancel] at b
  have k := mul_le_mul_of_nonneg_left b (show 0 ≤ m by linarith)
  have := mul_le_mul_of_nonneg_right s (sub_nonneg.2 h1)
  nlinarith only [k, this, v]

lemma si_hmax1 {h : ℝ} (h1 : 1 ≤ h) : h - 1 ≤ 0.16 * h ^ (3.4:ℝ) := by
  have h0 : (2.28:ℝ) ≤ (1.41:ℝ) ^ (2.4:ℝ) :=
    si_root (p := 12) (q := 5) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have b := one_add_mul_self_le_rpow_one_add (s := h / 1.41 - 1) (p := 3.4)
    (by have : 0 ≤ h / 1.41 := div_nonneg (by linarith) (by norm_num); linarith) (by norm_num)
  rw [add_sub_cancel, div_rpow (by linarith) (by norm_num), le_div_iff₀ (by positivity)] at b
  have e1 : (1.41:ℝ) ^ (3.4:ℝ) = (1.41:ℝ) ^ (2.4:ℝ) * 1.41 := by
    conv_rhs => rw [show (1.41:ℝ) ^ (2.4:ℝ) * 1.41 = (1.41:ℝ) ^ (2.4:ℝ) * (1.41:ℝ) ^ (1:ℝ) by rw [rpow_one]]
    rw [← rpow_add (by norm_num)]; norm_num
  rw [e1] at b
  set c := (1.41:ℝ) ^ (2.4:ℝ) with hc
  have e2 : (1 + 3.4 * (h / 1.41 - 1)) * (c * 1.41) = c * (1.41 - 3.4 * 0.41) + 3.4 * c * (h - 1) := by ring
  rw [e2] at b
  have := mul_le_mul_of_nonneg_right h0 (sub_nonneg.2 h1)
  nlinarith only [b, this, h0, h1]

/-- the exponent at `F ≥ F*`: reduce `F` to `F*` and `L` to `1.66` -/
lemma si_expo {b C F Fs L : ℝ} (b0 : 0 < b) (C0 : 0 < C) (Fs0 : 0 < Fs) (le : Fs ≤ F) (bC : F ≤ b * C) (L1 : 1.66 ≤ L) :
    b * (log (b / (L * F)) - 1) + F / C ≤ b * (log (b / (1.66 * Fs)) - 1) + Fs / C := by
  have F0 : 0 < F := Fs0.trans_le le
  have L0 : 0 < L := by linarith
  have e : log (b / (L * F)) = log b - log L - log F := by
    rw [log_div b0.ne' (mul_pos L0 F0).ne', log_mul L0.ne' F0.ne']; ring
  have e' : log (b / (1.66 * Fs)) = log b - log 1.66 - log Fs := by
    rw [log_div b0.ne' (by positivity), log_mul (by norm_num) Fs0.ne']; ring
  have l1 : log 1.66 ≤ log L := log_le_log (by norm_num) L1
  have l2 := one_sub_inv_le_log_of_pos (div_pos F0 Fs0)
  rw [log_div F0.ne' Fs0.ne', inv_div] at l2
  have h1 := mul_le_mul_of_nonneg_left l2 b0.le
  have h2 := mul_le_mul_of_nonneg_left l1 b0.le
  have h3 : (F - Fs) / C ≤ b * (1 - Fs / F) := by
    have e2 : b * (1 - Fs / F) = (b / F) * (F - Fs) := by field_simp
    have e3 : (F - Fs) / C = (1 / C) * (F - Fs) := by ring
    rw [e2, e3]
    refine mul_le_mul_of_nonneg_right ?_ (sub_nonneg.2 le)
    rw [div_le_div_iff₀ C0 F0]; linarith
  rw [sub_div] at h3
  rw [e, e']
  nlinarith only [h1, h2, h3]

/-- convexity in `b` on `[F*/C, .13]` -/
lemma si_expc {b C Fs v : ℝ} (C0 : 0 < C) (C1 : 1 ≤ C) (Fs0 : 0 < Fs) (bl : Fs / C ≤ b) (b13 : b ≤ 0.13) (v0 : 0 ≤ v)
    (h : 0.13 * (log (0.13 / (1.66 * Fs)) - 1) + Fs / C ≤ v) : b * (log (b / (1.66 * Fs)) - 1) + Fs / C ≤ v := by
  set x0 := Fs / C with hx0
  have x00 : 0 < x0 := div_pos Fs0 C0
  have cv : ConvexOn ℝ (Icc x0 0.13) (fun x => x * log x - (log (1.66 * Fs) + 1) * x + x0) := by
    have c1 : ConvexOn ℝ (Icc x0 0.13) (fun x => x * log x) :=
      convexOn_mul_log.subset (fun x hx => le_trans x00.le hx.1) (convex_Icc _ _)
    have c2 : ConcaveOn ℝ (Icc x0 0.13) (fun x => (log (1.66 * Fs) + 1) * x) :=
      ((LinearMap.mul ℝ ℝ (log (1.66 * Fs) + 1)).concaveOn (convex_Icc _ _))
    exact (c1.sub c2).add_const x0
  have e : ∀ x, 0 < x → x * log x - (log (1.66 * Fs) + 1) * x + x0 = x * (log (x / (1.66 * Fs)) - 1) + x0 := by
    intro x x0'
    rw [log_div x0'.ne' (by positivity)]; ring
  have k := cv.le_max_of_mem_Icc (left_mem_Icc.2 (bl.trans b13)) (right_mem_Icc.2 (bl.trans b13)) ⟨bl, b13⟩
  rw [e b (x00.trans_le bl), e x0 x00, e 0.13 (by norm_num)] at k
  refine k.trans (max_le ?_ h)
  have : log (x0 / (1.66 * Fs)) ≤ 0 := by
    refine log_nonpos (div_nonneg x00.le (by positivity)) ?_
    rw [div_le_one (by positivity), hx0, div_le_iff₀ C0]
    have := mul_le_mul_of_nonneg_left C1 (show 0 ≤ 1.66 * Fs by positivity)
    linarith
  have := mul_le_mul_of_nonneg_left this x00.le
  linarith

end
end Smol1
