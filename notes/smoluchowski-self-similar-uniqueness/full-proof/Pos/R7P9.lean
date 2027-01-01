import Pos.R7P8
import Pos.R8
/-! R7, paper section 5: the comparison at `w > 0` (smaller gaps). -/
open Real Set
namespace Smol1
noncomputable section

/-- `F(z)` of section 5 -/
def r7Fz (b t z : ℝ) : ℝ := b * (1 + z) * (t / (b * z)) ^ (z / (1 + z))

/-- `M_* ≥ F(z)`, by minimization -/
lemma r7_Fle {b t q z : ℝ} (b0 : 0 < b) (t0 : 0 < t) (q0 : 0 < q) (z0 : 0 < z) :
    r7Fz b t z ≤ b * q ^ (-z) + t * q := by
  have z1 : 0 < 1 + z := by linarith
  have u : 0 < t / (b * z) := div_pos t0 (mul_pos b0 z0)
  have P : 0 < (1 + z) * b := mul_pos z1 b0
  have Q : 0 < q ^ (-z) := rpow_pos_of_pos q0 _
  have h := Real.geom_mean_le_arith_mean2_weighted (w₁ := 1 / (1 + z)) (w₂ := z / (1 + z))
    (p₁ := (1 + z) * b * q ^ (-z)) (p₂ := (1 + z) * b * (t / (b * z)) * q)
    (by positivity) (by positivity) (mul_nonneg P.le Q.le) (mul_nonneg (mul_nonneg P.le u.le) q0.le)
    (by field_simp)
  have e1 : 1 / (1 + z) * ((1 + z) * b * q ^ (-z)) + z / (1 + z) * ((1 + z) * b * (t / (b * z)) * q)
      = b * q ^ (-z) + t * q := by
    have := z1.ne'; have := b0.ne'; have := z0.ne'; field_simp
  have e2 : ((1 + z) * b * q ^ (-z)) ^ (1 / (1 + z)) * ((1 + z) * b * (t / (b * z)) * q) ^ (z / (1 + z))
      = r7Fz b t z := by
    unfold r7Fz
    rw [mul_rpow P.le Q.le, mul_rpow (mul_nonneg P.le u.le) q0.le, mul_rpow P.le u.le, ← rpow_mul q0.le]
    have a1 : ((1 + z) * b) ^ (1 / (1 + z)) * ((1 + z) * b) ^ (z / (1 + z)) = b * (1 + z) := by
      rw [← rpow_add P, show 1 / (1 + z) + z / (1 + z) = 1 by field_simp, rpow_one]; ring
    have a2 : q ^ (-z * (1 / (1 + z))) * q ^ (z / (1 + z)) = 1 := by
      rw [← rpow_add q0, show -z * (1 / (1 + z)) + z / (1 + z) = 0 by ring, rpow_zero]
    calc _ = (((1 + z) * b) ^ (1 / (1 + z)) * ((1 + z) * b) ^ (z / (1 + z)))
          * (q ^ (-z * (1 / (1 + z))) * q ^ (z / (1 + z))) * (t / (b * z)) ^ (z / (1 + z)) := by ring
      _ = b * (1 + z) * (t / (b * z)) ^ (z / (1 + z)) := by rw [a1, a2, mul_one]
  rw [e1, e2] at h
  exact h

/-- endpoint values of `F` -/
lemma r7_Fend {b t z v : ℝ} (m n : ℕ) (n0 : n ≠ 0) (b0 : 0 < b) (t0 : 0 < t) (z0 : 0 < z)
    (e : z / (1 + z) = (m:ℝ) / n) (h : v ^ n ≤ (b * (1 + z)) ^ n * (t / (b * z)) ^ m) : v ≤ r7Fz b t z := by
  have u : 0 < t / (b * z) := div_pos t0 (mul_pos b0 z0)
  have F0 : 0 ≤ r7Fz b t z := mul_nonneg (mul_nonneg b0.le (by linarith)) (rpow_nonneg u.le _)
  refine le_of_pow_le_pow_left₀ n0 F0 (h.trans (le_of_eq ?_))
  unfold r7Fz
  rw [e, mul_pow (b * (1 + z)) ((t / (b * z)) ^ ((m:ℝ) / n)), ← rpow_natCast ((t / (b * z)) ^ ((m:ℝ) / n)), ← rpow_mul u.le,
    div_mul_cancel₀ _ (Nat.cast_ne_zero.2 n0), rpow_natCast]

def r7lF (b t z : ℝ) : ℝ := log b + log (1 + z) + z / (1 + z) * (log t - log b - log z)

lemma r7_lF {b t z : ℝ} (b0 : 0 < b) (t0 : 0 < t) (z0 : 0 < z) : r7Fz b t z = exp (r7lF b t z) := by
  have u : 0 < t / (b * z) := div_pos t0 (mul_pos b0 z0)
  unfold r7Fz r7lF
  rw [rpow_def_of_pos u, log_div t0.ne' (mul_pos b0 z0).ne', log_mul b0.ne' z0.ne', exp_add, exp_add,
    exp_log b0, exp_log (by linarith : (0:ℝ) < 1 + z)]
  congr 1
  congr 1; ring

lemma r7_lF_deriv {b t z : ℝ} (z0 : 0 < z) :
    HasDerivAt (r7lF b t) ((log t - log b - log z) / (1 + z) ^ 2) z := by
  have z1 : (0:ℝ) < 1 + z := by linarith
  have d1 : HasDerivAt (fun x : ℝ => 1 + x) 1 z := (hasDerivAt_id z).const_add 1
  have h1 := d1.log z1.ne'
  have h2 := (hasDerivAt_id z).div d1 z1.ne'
  have h3 := (hasDerivAt_log z0.ne').const_sub (log t - log b)
  have h := (h1.const_add (log b)).add (h2.mul h3)
  refine h.congr_deriv ?_
  simp only [id_eq, Pi.div_apply]
  have := z0.ne'; have := z1.ne'; field_simp; ring

lemma r7_lF_conc {b t z0 z1 : ℝ} (z00 : 0 < z0) (b0 : 0 < b) (hz : b * z1 ≤ t) :
    ConcaveOn ℝ (Icc z0 z1) (r7lF b t) := by
  refine AntitoneOn.concaveOn_of_deriv (convex_Icc _ _)
    (fun x hx => (r7_lF_deriv (z00.trans_le hx.1)).continuousAt.continuousWithinAt)
    (fun x hx => (r7_lF_deriv (z00.trans_le (interior_subset hx).1)).differentiableAt.differentiableWithinAt) ?_
  intro x hx y hy xy
  have hx' := interior_subset hx
  have hy' := interior_subset hy
  have x0 : 0 < x := z00.trans_le hx'.1
  have y0 : 0 < y := z00.trans_le hy'.1
  rw [(r7_lF_deriv x0).deriv, (r7_lF_deriv y0).deriv]
  have l : log x ≤ log y := log_le_log x0 xy
  have n : 0 ≤ log t - log b - log y := by
    have := log_le_log (mul_pos b0 y0) ((mul_le_mul_of_nonneg_left hy'.2 b0.le).trans hz)
    rw [log_mul b0.ne' y0.ne'] at this; linarith
  exact div_le_div₀ (by linarith) (by linarith) (pow_pos (by linarith) 2)
    (pow_le_pow_left₀ (by linarith) (by linarith) 2)

/-- the log chord and `e^x ≥ 1 + x` -/
lemma r7_Fchord {b t z0 z1 v0 v1 L z v : ℝ} (b0 : 0 < b) (t0 : 0 < t) (z00 : 0 < z0) (z01 : z0 ≤ z1)
    (hz : b * z1 ≤ t) (p0 : 0 < v0) (p1 : v0 ≤ v1) (h0 : v0 ≤ r7Fz b t z0) (h1 : v1 ≤ r7Fz b t z1)
    (hL : L * (v1 + v0) ≤ 2 * v0 * (v1 - v0)) (s0 : 0 ≤ v) (s1 : v ≤ 1) (e : z = (1 - v) * z0 + v * z1) :
    v0 + L * v ≤ r7Fz b t z := by
  have zz1 : 0 < z1 := z00.trans_le z01
  have zz : z0 ≤ z := by
    rw [e]; have := mul_le_mul_of_nonneg_left z01 s0; linarith
  have zp : 0 < z := z00.trans_le zz
  have c := (r7_lF_conc (z1 := z1) z00 b0 hz).2 (show z0 ∈ Icc z0 z1 from ⟨le_rfl, z01⟩)
    (show z1 ∈ Icc z0 z1 from ⟨z01, le_rfl⟩) (show 0 ≤ 1 - v by linarith) s0 (by ring)
  simp only [smul_eq_mul] at c
  rw [← e] at c
  rw [r7_lF b0 t0 z00] at h0
  rw [r7_lF b0 t0 zz1] at h1
  rw [r7_lF b0 t0 zp]
  have v1p : 0 < v1 := p0.trans_le p1
  have l0 : log v0 ≤ r7lF b t z0 := (log_le_iff_le_exp p0).2 h0
  have l1 : log v1 ≤ r7lF b t z1 := (log_le_iff_le_exp v1p).2 h1
  have x0 : 0 ≤ v1 / v0 - 1 := by rw [sub_nonneg, le_div_iff₀ p0]; linarith
  have lx : L / v0 ≤ log (v1 / v0) := by
    have k : L / v0 ≤ 2 * (v1 / v0 - 1) / ((v1 / v0 - 1) + 2) := by
      have e2 : 2 * (v1 / v0 - 1) / ((v1 / v0 - 1) + 2) = 2 * (v1 - v0) / (v1 + v0) := by
        have := p0.ne'
        have : (v1 + v0) ≠ 0 := by linarith
        field_simp; rw [div_eq_iff (by linarith : v1 - v0 + 2 * v0 ≠ 0)]; ring
      rw [e2, div_le_div_iff₀ p0 (by linarith)]; linarith
    rcases eq_or_lt_of_le x0 with h | h
    · rw [← h] at k
      have : v1 / v0 = 1 := by linarith
      rw [this, log_one]; simpa using k
    · have := (Real.lt_log_one_add_of_pos h).le
      rw [add_sub_cancel] at this
      exact k.trans this
  have key : log v0 + v * log (v1 / v0) ≤ r7lF b t z := by
    rw [log_div v1p.ne' p0.ne']
    have a := mul_le_mul_of_nonneg_left l0 (show 0 ≤ 1 - v by linarith)
    have b' := mul_le_mul_of_nonneg_left l1 s0
    linarith only [a, b', c]
  refine le_trans ?_ (exp_le_exp.2 key)
  rw [exp_add, exp_log p0]
  have := add_one_le_exp (v * log (v1 / v0))
  have k := mul_le_mul_of_nonneg_left this p0.le
  have k2 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left lx s0) p0.le
  have e3 : v0 * (v * (L / v0)) = L * v := by have := p0.ne'; field_simp
  linarith only [k, k2, e3]

/-! ## `ξ = .89`: the table of section 5 -/
lemma r7_FI {b t z : ℝ} (b0 : 0 < b) (t0 : 0 < t) (z0 : 2 / 11 ≤ z) (z1 : z ≤ 0.25) (hz : b * 0.25 ≤ t)
    (h0 : (1.177:ℝ) ≤ r7Fz b t (2 / 11)) (h1 : (1.31:ℝ) ≤ r7Fz b t 0.25) :
    1.177 + 0.12 * ((44 * z - 8) / 3) ≤ r7Fz b t z :=
  r7_Fchord (z0 := 2 / 11) (z1 := 0.25) (v1 := 1.31) b0 t0 (by norm_num) (by norm_num) hz (by norm_num)
    (by norm_num) h0 h1 (by norm_num) (by linarith) (by linarith) (by ring)

lemma r7_FII {b t z : ℝ} (b0 : 0 < b) (t0 : 0 < t) (z0 : 0.25 ≤ z) (z1 : z ≤ 0.4) (hz : b * 0.4 ≤ t)
    (h0 : (1.368:ℝ) ≤ r7Fz b t 0.25) (h1 : (1.62:ℝ) ≤ r7Fz b t 0.4) :
    1.368 + 0.22 * ((20 * z - 5) / 3) ≤ r7Fz b t z :=
  r7_Fchord (z0 := 0.25) (z1 := 0.4) (v1 := 1.62) b0 t0 (by norm_num) (by norm_num) hz (by norm_num)
    (by norm_num) h0 h1 (by norm_num) (by linarith) (by linarith) (by ring)

/-- rows `F(2/11) ≥ 1.177`, `F(.25) ≥ 1.31`, `η = 1` then `η = 0` -/
lemma r7_FI1 {z : ℝ} (z0 : 2 / 11 ≤ z) (z1 : z ≤ 0.25) :
    1.177 + 0.12 * ((44 * z - 8) / 3) ≤ r7Fz 0.675 1.5664 z :=
  r7_FI (by norm_num) (by norm_num) z0 z1 (by norm_num)
    (r7_Fend 2 13 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num))
    (r7_Fend 1 5 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num))
lemma r7_FI0 {z : ℝ} (z0 : 2 / 11 ≤ z) (z1 : z ≤ 0.25) :
    1.177 + 0.12 * ((44 * z - 8) / 3) ≤ r7Fz 0.93 0.7921 z :=
  r7_FI (by norm_num) (by norm_num) z0 z1 (by norm_num)
    (r7_Fend 2 13 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num))
    (r7_Fend 1 5 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num))
lemma r7_FII1 {z : ℝ} (z0 : 0.25 ≤ z) (z1 : z ≤ 0.4) :
    1.368 + 0.22 * ((20 * z - 5) / 3) ≤ r7Fz 0.7 1.6434 z :=
  r7_FII (by norm_num) (by norm_num) z0 z1 (by norm_num)
    (r7_Fend 1 5 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num))
    (r7_Fend 2 7 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num))
lemma r7_FII0 {z : ℝ} (z0 : 0.25 ≤ z) (z1 : z ≤ 0.4) :
    1.368 + 0.22 * ((20 * z - 5) / 3) ≤ r7Fz 0.93 0.8811 z :=
  r7_FII (by norm_num) (by norm_num) z0 z1 (by norm_num)
    (r7_Fend 1 5 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num))
    (r7_Fend 2 7 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num))

/-- `K + 1.25 Y` below the affine lower bound, I -/
lemma r7_KYI {a z : ℝ} (a1 : a ≤ 0.6) (az : a * (2 - z) ≤ 1) (z0 : 2 / 11 ≤ z) (z1 : z ≤ 0.25) :
    1.09 + 1.25 * (0.43 + 1.25 * a * z - 1.09 * (1 - a)) < 1.177 + 0.12 * ((44 * z - 8) / 3) := by
  have z2 : 0 < 2 - z := by linarith
  have h := mul_le_mul_of_nonneg_right az (show 0 ≤ 1.25 * z + 1.09 by linarith)
  refine lt_of_mul_lt_mul_right ?_ z2.le
  nlinarith only [h, z0, z1, mul_nonneg (sub_nonneg.2 z0) (sub_nonneg.2 z1)]
lemma r7_KYII {a z : ℝ} (a1 : a ≤ 0.6) (az : a * (2 - z) ≤ 1) (z0 : 0.25 ≤ z) (z1 : z ≤ 0.4) :
    1.24 + 1.25 * (0.43 + 1.25 * a * z - 1.24 * (1 - a)) < 1.368 + 0.22 * ((20 * z - 5) / 3) := by
  rcases le_total z (1 / 3) with c | c
  · have z2 : 0 < 2 - z := by linarith
    have h := mul_le_mul_of_nonneg_right az (show 0 ≤ 1.25 * z + 1.24 by linarith)
    refine lt_of_mul_lt_mul_right ?_ z2.le
    nlinarith only [h, z0, c, mul_nonneg (sub_nonneg.2 z0) (sub_nonneg.2 c)]
  · have h := mul_le_mul_of_nonneg_right a1 (show 0 ≤ 1.25 * z + 1.24 by linarith)
    linarith only [h, c, z1]

/-! ## `ξ = .20` -/
lemma r7_M20I {q z : ℝ} (q0 : 0 < q) (z0 : 2 / 11 ≤ z) (z1 : z ≤ 0.25) : (1.03:ℝ) ≤ 0.675 * q ^ (-z) + 0.7087 * q := by
  refine le_trans ?_ (r7_Fle (by norm_num) (by norm_num) q0 (by linarith))
  have h := r7_Fchord (b := 0.675) (t := 0.7087) (z0 := 2 / 11) (z1 := 0.25) (v0 := 1.03) (v1 := 1.03) (L := 0)
    (z := z) (v := (44 * z - 8) / 3) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    le_rfl (r7_Fend 2 13 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num))
    (r7_Fend 1 5 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num))
    (by norm_num) (by linarith) (by linarith) (by ring)
  linarith
lemma r7_M20II {q z : ℝ} (q0 : 0 < q) (z0 : 0.25 ≤ z) (z1 : z ≤ 0.4) : (1.11:ℝ) ≤ 0.7 * q ^ (-z) + 0.5984 * q := by
  refine le_trans ?_ (r7_Fle (by norm_num) (by norm_num) q0 (by linarith))
  have h := r7_Fchord (b := 0.7) (t := 0.5984) (z0 := 0.25) (z1 := 0.4) (v0 := 1.11) (v1 := 1.11) (L := 0)
    (z := z) (v := (20 * z - 5) / 3) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    le_rfl (r7_Fend 1 5 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num))
    (r7_Fend 2 7 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num))
    (by norm_num) (by linarith) (by linarith) (by ring)
  linarith

/-- `.93 · .48^{-z}` -/
lemma r7_M93 {q z z0 V : ℝ} (q0 : 0 < q) (q1 : q ≤ 0.48) (z00 : 0 ≤ z0) (zz : z0 ≤ z) (V0 : 0 ≤ V)
    (m n : ℕ) (n0 : n ≠ 0) (e : z0 = (m:ℝ) / n) (h : V ^ n * (0.48:ℝ) ^ m ≤ 1) : V ≤ q ^ (-z) := by
  have c : (0:ℝ) < 0.48 := by norm_num
  have h1 : V ≤ (0.48:ℝ) ^ (-z0) := by
    refine le_of_pow_le_pow_left₀ n0 (rpow_nonneg c.le _) ?_
    have e2 : ((0.48:ℝ) ^ (-z0)) ^ n = ((0.48:ℝ) ^ m)⁻¹ := by
      rw [← rpow_natCast ((0.48:ℝ) ^ (-z0)), ← rpow_mul c.le,
        show -z0 * (n:ℝ) = -(m:ℝ) by rw [e]; field_simp, rpow_neg c.le, rpow_natCast]
    rw [e2, ← one_div, le_div_iff₀ (pow_pos c m)]
    exact h
  refine h1.trans ((rpow_le_rpow_of_nonpos q0 q1 (by linarith)).trans ?_)
  exact rpow_le_rpow_of_exponent_ge q0 (by linarith) (by linarith)

/-! ## test (5) -/
/-- `pT ≤ e^{.24 d₀} (q/.48)^{d₀/.45}` -/
lemma r7_pT {q d n d0 : ℝ} (q0 : 0 < q) (q1 : q ≤ 0.25) (d00 : 0 ≤ d0) (dd : d0 ≤ d) (n0 : 0 < n) (n1 : n ≤ 0.45) :
    exp (0.24 * d) * (q / 0.48) ^ (d / n) ≤ exp (0.24 * d0) * (q / 0.48) ^ (d0 / 0.45) := by
  have u : 0 < q / 0.48 := div_pos q0 (by norm_num)
  have u1 : q / 0.48 ≤ 1 := by rw [div_le_one (by norm_num)]; linarith
  have L : log (q / 0.48) ≤ -0.47 := by
    have h := log_le_sub_one_of_pos u
    have : q / 0.48 ≤ 0.53 := by rw [div_le_iff₀ (by norm_num)]; linarith
    linarith
  have dn : d / 0.45 ≤ d / n := by
    rw [div_le_div_iff₀ (by norm_num) n0]; exact mul_le_mul_of_nonneg_left n1 (d00.trans dd)
  refine (mul_le_mul_of_nonneg_left (rpow_le_rpow_of_exponent_ge u u1 dn) (exp_pos _).le).trans ?_
  rw [rpow_def_of_pos u, rpow_def_of_pos u, ← exp_add, ← exp_add, exp_le_exp]
  have k : (d - d0) * (0.24 + log (q / 0.48) / 0.45) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos (by linarith) (by
      have : log (q / 0.48) / 0.45 ≤ -0.24 := by rw [div_le_iff₀ (by norm_num)]; linarith
      linarith)
  have e : log (q / 0.48) * (d / 0.45) + 0.24 * d - (log (q / 0.48) * (d0 / 0.45) + 0.24 * d0)
      = (d - d0) * (0.24 + log (q / 0.48) / 0.45) := by ring
  linarith only [k, e]

/-- `f [q^{-z} - (1-z) pT] + .2 Δ q`, bounded at the right end `Q` of a `q`-piece -/
lemma r7_br {q Q z z0 d d0 n f Δ Δ0 P V K : ℝ} (q0 : 0 < q) (qQ : q ≤ Q) (Q1 : Q ≤ 0.25)
    (z00 : 0 < z0) (zz : z0 ≤ z) (z1 : z ≤ 0.4) (d00 : 0 ≤ d0) (dd : d0 ≤ d) (n0 : 0 < n) (n1 : n ≤ 0.45)
    (f0 : 0 ≤ f) (Δ00 : 0 ≤ Δ0) (ΔΔ : Δ0 ≤ Δ) (hP : P ≤ Q ^ (-z0))
    (hV : exp (0.24 * d0) * (Q / 0.48) ^ (d0 / 0.45) ≤ V)
    (mono : 0.2 * Δ0 * Q ≤ f * z0 * P) (hK : K ≤ f * (P - (1 - z0) * V) + 0.2 * Δ0 * Q) :
    K ≤ f * (q ^ (-z) - (1 - z) * (exp (0.24 * d) * (q / 0.48) ^ (d / n))) + 0.2 * Δ * q := by
  have Q0 : 0 < Q := q0.trans_le qQ
  have p1 := r7_pT q0 (qQ.trans Q1) d00 dd n0 n1
  have p2 : exp (0.24 * d0) * (q / 0.48) ^ (d0 / 0.45) ≤ V := by
    refine le_trans (mul_le_mul_of_nonneg_left ?_ (exp_pos _).le) hV
    exact rpow_le_rpow (div_nonneg q0.le (by norm_num)) (div_le_div_of_nonneg_right qQ (by norm_num))
      (div_nonneg d00 (by norm_num))
  have pV := p1.trans p2
  have p0 : 0 ≤ exp (0.24 * d) * (q / 0.48) ^ (d / n) :=
    mul_nonneg (exp_pos _).le (rpow_nonneg (div_nonneg q0.le (by norm_num)) _)
  have V0 : 0 ≤ V := p0.trans pV
  have qz : q ^ (-z0) ≤ q ^ (-z) := rpow_le_rpow_of_exponent_ge q0 (by linarith) (by linarith)
  have tan : Q ^ (-z0) * (1 - z0 * (q - Q) / Q) ≤ q ^ (-z0) := by
    refine r7_tan q0 Q0 z00.le le_rfl ?_
    have : z0 * (q - Q) / Q ≤ 0 := div_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonneg_of_nonpos z00.le (by linarith)) Q0.le
    linarith
  have k1 : P * (1 + z0 * (Q - q) / Q) ≤ q ^ (-z) := by
    have e : 1 + z0 * (Q - q) / Q = 1 - z0 * (q - Q) / Q := by ring
    rw [e]
    have nn : 0 ≤ 1 - z0 * (q - Q) / Q := by
      have : z0 * (q - Q) / Q ≤ 0 := div_nonpos_of_nonpos_of_nonneg
        (mul_nonpos_of_nonneg_of_nonpos z00.le (by linarith)) Q0.le
      linarith
    exact (mul_le_mul_of_nonneg_right hP nn).trans (tan.trans qz)
  have k2 : (1 - z) * (exp (0.24 * d) * (q / 0.48) ^ (d / n)) ≤ (1 - z0) * V :=
    mul_le_mul (by linarith) pV p0 (by linarith)
  have k3 := mul_le_mul_of_nonneg_left (show P * (1 + z0 * (Q - q) / Q) - (1 - z0) * V
    ≤ q ^ (-z) - (1 - z) * (exp (0.24 * d) * (q / 0.48) ^ (d / n)) by linarith) f0
  have k4 : 0.2 * Δ0 * (Q - q) ≤ f * (P * (z0 * (Q - q) / Q)) := by
    have e : f * (P * (z0 * (Q - q) / Q)) = f * z0 * P * ((Q - q) / Q) := by ring
    rw [e]
    have := mul_le_mul_of_nonneg_right mono (div_nonneg (sub_nonneg.2 qQ) Q0.le)
    have e2 : 0.2 * Δ0 * Q * ((Q - q) / Q) = 0.2 * Δ0 * (Q - q) := by have := Q0.ne'; field_simp
    linarith only [this, e2]
  have k5 : 0.2 * Δ0 * q ≤ 0.2 * Δ * q := mul_le_mul_of_nonneg_right (by linarith) q0.le
  have e : f * (P * (1 + z0 * (Q - q) / Q) - (1 - z0) * V)
      = f * (P - (1 - z0) * V) + f * (P * (z0 * (Q - q) / Q)) := by ring
  linarith only [hK, k3, k4, k5, e]

/-- numeric lower bound for `Q^{-z₀}` -/
lemma r7_rl {Q V z0 : ℝ} (m n : ℕ) (n0 : n ≠ 0) (Q0 : 0 < Q) (e : z0 = (m:ℝ) / n) (h : V ^ n * Q ^ m ≤ 1) :
    V ≤ Q ^ (-z0) := by
  refine le_of_pow_le_pow_left₀ n0 (rpow_nonneg Q0.le _) ?_
  have e2 : (Q ^ (-z0)) ^ n = (Q ^ m)⁻¹ := by
    rw [← rpow_natCast (Q ^ (-z0)), ← rpow_mul Q0.le, show -z0 * (n:ℝ) = -(m:ℝ) by rw [e]; field_simp,
      rpow_neg Q0.le, rpow_natCast]
  rw [e2, ← one_div, le_div_iff₀ (pow_pos Q0 m)]
  exact h

/-- numeric upper bound for `V` -/
lemma r7_Vu {x y U V c r : ℝ} (m n : ℕ) (n0 : n ≠ 0) (x0 : 0 ≤ x) (x1 : x ≤ 1) (y0 : 0 < y)
    (e : r = (m:ℝ) / n) (hy : y ^ m ≤ U ^ n) (U0 : 0 ≤ U) (hc : c = 1 + x + x ^ 2) (h : c * U ≤ V) :
    exp x * y ^ r ≤ V := by
  have h1 : exp x ≤ c := by
    have := abs_exp_sub_one_sub_id_le (x := x) (by rw [abs_of_nonneg x0]; exact x1)
    have := le_abs_self (exp x - 1 - x)
    rw [hc]; linarith
  have h2 : y ^ r ≤ U := by
    refine le_of_pow_le_pow_left₀ n0 U0 ?_
    rw [← rpow_natCast (y ^ r), ← rpow_mul y0.le, show r * (n:ℝ) = (m:ℝ) by rw [e]; field_simp, rpow_natCast]
    exact hy
  exact (mul_le_mul h1 h2 (rpow_nonneg y0.le _) (le_trans (exp_pos _).le h1)).trans h

/-- (5), range I (`K = .40`) -/
lemma r7_test5I {q z d n Δ f : ℝ} (q0 : 0 < q) (q1 : q < 0.25) (z0 : 2 / 11 ≤ z) (z1 : z ≤ 0.25) (dd : 0.1 ≤ d)
    (n0 : 0 < n) (n1 : n ≤ 0.45) (ΔΔ : 0.24 ≤ Δ) (hf : (q ≤ 0.16 ∧ f = 0.56) ∨ (0.16 < q ∧ f = 0.75)) :
    0.4 ≤ f * (q ^ (-z) - (1 - z) * (exp (0.24 * d) * (q / 0.48) ^ (d / n))) + 0.2 * Δ * q := by
  rcases hf with ⟨c, rfl⟩ | ⟨_, rfl⟩
  · exact r7_br (Q := 0.16) (z0 := 2 / 11) (d0 := 0.1) (Δ0 := 0.24) (P := 1.395) (V := 0.6657 * (11 / 9))
      q0 c (by norm_num) (by norm_num) z0 (by linarith) (by norm_num) dd n0 n1 (by norm_num) (by norm_num) ΔΔ
      (r7_rl 2 11 (by norm_num) (by norm_num) (by norm_num) (by norm_num))
      (r7_Vu (U := 0.7841) (c := 1 + 0.024 + 0.024 ^ 2) 2 9 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num))
      (by norm_num) (by norm_num)
  · exact r7_br (Q := 0.25) (z0 := 2 / 11) (d0 := 0.1) (Δ0 := 0.24) (P := 1.286) (V := 0.736 * (11 / 9))
      q0 q1.le (by norm_num) (by norm_num) z0 (by linarith) (by norm_num) dd n0 n1 (by norm_num) (by norm_num) ΔΔ
      (r7_rl 2 11 (by norm_num) (by norm_num) (by norm_num) (by norm_num))
      (r7_Vu (U := 0.866) (c := 1 + 0.024 + 0.024 ^ 2) 2 9 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num))
      (by norm_num) (by norm_num)

/-- (5), range II (`K = .55`) -/
lemma r7_test5II {q z d n Δ f : ℝ} (q0 : 0 < q) (q1 : q < 0.25) (z0 : 0.25 ≤ z) (z1 : z ≤ 0.4) (dd : 0.1375 ≤ d)
    (n0 : 0 < n) (n1 : n ≤ 0.45) (ΔΔ : 0.42 ≤ Δ)
    (hf : (q ≤ 0.16 ∧ f = 0.53) ∨ (0.16 < q ∧ q ≤ 0.2 ∧ f = 0.66) ∨ (0.2 < q ∧ f = 0.74)) :
    0.55 ≤ f * (q ^ (-z) - (1 - z) * (exp (0.24 * d) * (q / 0.48) ^ (d / n))) + 0.2 * Δ * q := by
  rcases hf with ⟨c, rfl⟩ | ⟨_, c, rfl⟩ | ⟨_, rfl⟩
  · exact r7_br (Q := 0.16) (z0 := 0.25) (d0 := 0.1375) (Δ0 := 0.42) (P := 1.581) (V := 0.74)
      q0 c (by norm_num) (by norm_num) z0 z1 (by norm_num) dd n0 n1 (by norm_num) (by norm_num) ΔΔ
      (r7_rl 1 4 (by norm_num) (by norm_num) (by norm_num) (by norm_num))
      (r7_Vu (U := 0.715) (c := 1 + 0.033 + 0.033 ^ 2) 11 36 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num))
      (by norm_num) (by norm_num)
  · exact r7_br (Q := 0.2) (z0 := 0.25) (d0 := 0.1375) (Δ0 := 0.42) (P := 1.495) (V := 0.792)
      q0 c (by norm_num) (by norm_num) z0 z1 (by norm_num) dd n0 n1 (by norm_num) (by norm_num) ΔΔ
      (r7_rl 1 4 (by norm_num) (by norm_num) (by norm_num) (by norm_num))
      (r7_Vu (U := 0.7655) (c := 1 + 0.033 + 0.033 ^ 2) 11 36 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num))
      (by norm_num) (by norm_num)
  · exact r7_br (Q := 0.25) (z0 := 0.25) (d0 := 0.1375) (Δ0 := 0.42) (P := 1.414) (V := 0.848)
      q0 q1.le (by norm_num) (by norm_num) z0 z1 (by norm_num) dd n0 n1 (by norm_num) (by norm_num) ΔΔ
      (r7_rl 1 4 (by norm_num) (by norm_num) (by norm_num) (by norm_num))
      (r7_Vu (U := 0.8196) (c := 1 + 0.033 + 0.033 ^ 2) 11 36 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num))
      (by norm_num) (by norm_num)

end
end Smol1
