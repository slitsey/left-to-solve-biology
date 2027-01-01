import Pos.r67_Exp
import Pos.Adm
import Pos.r15_Num
/-! One profile at one point for `0 < b ≤ a ≤ 1/2`, in terms of `X = 4^a Q`, and the numbers used for it. -/
open Set Real Bio.smoluchowski_self_similar_uniqueness
namespace Smol1
noncomputable section

lemma r15_Gamma_ge' {a : ℝ} (a0 : 0 ≤ a) (a1 : a ≤ 1/2) : 1 - 0.447 * a ≤ Gamma (2 - a) := by
  have k := lG_diff_le (x := 2 - a) (d := a) (by linarith) a0 20
  rw [sub_add_cancel, show 2 - a + ((20:ℕ):ℝ) + a = 22 by push_cast; ring] at k
  have l : log 22 ≤ 3.092 := log_le_of (by norm_num) 3 0.092 (by norm_num) (by norm_num) rfl (by norm_num)
  have s : a * 2.6453 ≤ ∑ i ∈ Finset.range 20, 2 * a / (2 * (2 - a + (i:ℝ)) + a) := by
    have e : a * ∑ i ∈ Finset.range 20, 1 / (2 + (i:ℝ)) ≤ ∑ i ∈ Finset.range 20, 2 * a / (2 * (2 - a + (i:ℝ)) + a) := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun i _ => ?_
      have i0 := i.cast_nonneg (α := ℝ)
      rw [mul_one_div, div_le_div_iff₀ (by linarith) (by linarith)]
      nlinarith [mul_nonneg a0 a0]
    refine le_trans (mul_le_mul_of_nonneg_left ?_ a0) e
    norm_num [Finset.sum_range_succ]
  have z : lG 2 = 0 := by simp [lG]
  have m : -(0.447 * a) ≤ lG (2 - a) := by linarith [mul_le_mul_of_nonneg_left l a0]
  have := exp_le_exp.2 m
  rw [lG, exp_log (Gamma_pos_of_pos (by linarith))] at this
  linarith [one_sub_le_exp_neg (0.447 * a)]

lemma r15_Gamma_le {j : ℝ} (j0 : 0 ≤ j) (j1 : j ≤ 1/2) : Gamma (2 - j) ≤ 1 - 0.2274 * j := by
  have h := convexOn_Gamma.2 (x := 3/2) (show (0:ℝ) < 3/2 by norm_num) (y := 2) (show (0:ℝ) < 2 by norm_num)
    (show (0:ℝ) ≤ 2 * j by linarith) (show (0:ℝ) ≤ 1 - 2 * j by linarith) (by ring)
  simp only [smul_eq_mul, Gamma_two] at h
  rw [show 2 * j * (3/2) + (1 - 2 * j) * 2 = 2 - j by ring] at h
  linarith [mul_le_mul_of_nonneg_left Gamma32.2 j0]

lemma r15_four {d : ℝ} (d0 : 0 ≤ d) (d1 : d ≤ 1/2) : (4:ℝ) ^ (-d) ≤ 1 - d := by
  have h := rpow_one_add_le_one_add_mul_self (s := -(1/2)) (p := 2 * d) (by norm_num) (by linarith) (by linarith)
  rw [rpow_mul (by norm_num), show ((1:ℝ) + -(1/2)) ^ (2:ℝ) = 4⁻¹ by norm_num, inv_rpow (by norm_num),
    ← rpow_neg (by norm_num)] at h
  linarith

/-- the inputs about one profile; `X = 4^a Q` -/
structure R15 (a b P Q u w : ℝ) : Prop where
  P0 : 0 < P
  Q0 : 0 < Q
  w0 : 0 < w
  wu : w ≤ u
  u1 : u < 1
  X1 : 4 ^ a * Q ≤ 1
  wP : w ≤ (1 - (a - b)) * (P / Q)
  Pw : P * (2 * P) ^ (b / (1 - b)) ≤ w
  T : (1 - a) * (1 + 0.2274 * (a - b)) * (4 ^ a * Q) ^ ((a - b) / (1 - a)) ≤ (1 - b) * (P / Q)

lemma r15_val {a b P Q u w : ℝ} (hb : 0 < b) (hab : b ≤ a) (ha : a ≤ 1/2)
    (hs : a + b < 1) (V : Val a b P Q u w) : R15 a b P Q u w := by
  obtain ⟨φ, t, p, rfl, rfl, rfl, rfl⟩ := V
  have a0 : 0 < a := hb.trans_le hab
  have L0 : (0:ℝ) < 4 ^ a := by positivity
  have L2 : (4:ℝ) ^ a ≤ 2 := by
    refine (rpow_le_rpow_of_exponent_le (by norm_num) ha).trans (le_of_eq ?_)
    rw [show (4:ℝ) = 2 ^ (2:ℝ) by norm_num, ← rpow_mul (by norm_num)]; norm_num
  have hL : ∀ t, Qp a b (dens φ) t ≤ 1 / 4 ^ a := fun t => by
    have h := (adm_le hb hab hs p.wp t).Q2
    rwa [min_eq_left L2] at h
  have A := adm_le hb hab hs p.wp t
  have C := (chord_le hb hab hs p.wp L0 hL t).1
  have q := hL t
  obtain ⟨d, hd⟩ : ∃ d, d = a - b := ⟨_, rfl⟩
  have d0 : 0 ≤ d := by linarith
  obtain ⟨Q, hQ⟩ : ∃ Q, Q = Qp a b (dens φ) t := ⟨_, rfl⟩
  have Q0 := A.Q0
  rw [← hd] at C
  rw [← hQ] at A C q Q0
  refine ⟨A.P0, hQ ▸ Q0, A.w0, A.wu, A.u1, ?_, ?_, A.Pw, ?_⟩ <;> rw [← hQ]
  · rwa [le_div_iff₀ L0, mul_comm] at q
  · refine A.wP.trans ?_
    rw [← hd, mul_div_assoc', mul_comm _ (Pp a b _ t), mul_div_assoc]
    refine mul_le_mul_of_nonneg_left ?_ A.P0.le
    have e : (1 / Q) ^ (b / a) = Q ^ (d / a) / Q := by
      rw [one_div, inv_rpow Q0.le, ← rpow_neg Q0.le, ← rpow_sub_one Q0.ne']
      congr 1; rw [hd]; field_simp; ring
    refine (rpow_le_rpow (div_nonneg (A.w0.le.trans A.wu) Q0.le) (div_le_div_of_nonneg_right A.u1.le Q0.le) (by positivity)).trans ?_
    rw [e]
    refine div_le_div_of_nonneg_right ?_ Q0.le
    refine (rpow_le_rpow Q0.le q (by positivity)).trans (le_trans (le_of_eq ?_) (r15_four d0 (by linarith)))
    rw [one_div, ← rpow_neg (by norm_num), ← rpow_mul (by norm_num)]
    congr 1; field_simp
  · rw [← hd]
    have n0 : 0 < 1 - a := by linarith
    have m0 : 0 < 1 - b := by linarith
    have G0 : 0 < Gamma (2 - d) := Gamma_pos_of_pos (by linarith)
    have G1 := r15_Gamma_le d0 (by linarith)
    have r0 : 0 < (2 - a) ^ (d / (1 - a)) := rpow_pos_of_pos (by linarith) _
    have B : (2 - a) ^ (d / (1 - a)) ≤ 1 + d := by
      have h := rpow_one_add_le_one_add_mul_self (s := 1 - a) (p := d / (1 - a)) (by linarith) (by positivity)
        ((div_le_one n0).2 (by linarith))
      rwa [div_mul_cancel₀ _ n0.ne', show 1 + (1 - a) = 2 - a by ring] at h
    have K : 1 + 0.2274 * d ≤ (1 + d) * ((2 - a) ^ (d / (1 - a)))⁻¹ / Gamma (2 - d) := by
      rw [← div_eq_mul_inv, div_div, le_div_iff₀ (mul_pos r0 G0), mul_comm (_ ^ _), ← mul_assoc]
      have h : (1 + 0.2274 * d) * Gamma (2 - d) ≤ 1 :=
        (mul_le_mul_of_nonneg_left G1 (by positivity)).trans (by nlinarith [sq_nonneg d])
      exact (mul_le_mul h B r0.le zero_le_one).trans (one_mul _).le
    rw [rpow_neg (by linarith)] at C
    have h := mul_le_mul_of_nonneg_left C m0.le
    refine le_trans ?_ h
    have X0 : 0 ≤ (4 ^ a * Q) ^ (d / (1 - a)) := by positivity
    refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left K n0.le) X0).trans (le_of_eq ?_)
    field_simp

/-- lower bound of `w`, linear in `X` -/
lemma r15_w {a b P Q u w E : ℝ} (hb : 0 < b) (hab : b ≤ a) (ha : a ≤ 1/2) (F : R15 a b P Q u w) (E0 : 0 ≤ E)
    (hE : E ≤ exp (-(3/2 * b))) :
    E * (1 + 0.2274 * (a - b)) * (4 ^ a * Q - (a - b) / (1 - b)) / (4 ^ a * (1 - b)) - b * 0.2232 / (2 * (1 - b)) ≤ w := by
  have L0 : (0:ℝ) < 4 ^ a := by positivity
  have m0 : 0 < 1 - b := by linarith
  have n0 : 0 < 1 - a := by linarith
  have P2 : 0 < 2 * P := by linarith [F.P0]
  obtain ⟨X, hX⟩ : ∃ X, X = 4 ^ a * Q := ⟨_, rfl⟩
  have X0 : 0 < X := by rw [hX]; exact mul_pos L0 F.Q0
  have hT := F.T
  rw [← hX] at hT ⊢
  have hP : (1 + 0.2274 * (a - b)) * (X - (a - b) / (1 - b)) ≤ 4 ^ a * P := by
    have h := one_add_mul_self_le_rpow_one_add (s := X - 1) (p := (1 - b) / (1 - a)) (by linarith) ((one_le_div n0).2 (by linarith))
    have e : (1 - b) / (1 - a) = (a - b) / (1 - a) + 1 := by field_simp; ring
    rw [add_sub_cancel, e, rpow_add_one X0.ne', ← e] at h
    have k := mul_le_mul_of_nonneg_right hT X0.le
    have B0 : 0 ≤ 1 + 0.2274 * (a - b) := by linarith
    have h2 := mul_le_mul_of_nonneg_left h (mul_nonneg n0.le B0)
    have e1 : (1 - b) * (P / Q) * X = (1 - b) * (4 ^ a * P) := by rw [hX]; have := F.Q0.ne'; field_simp
    have e2 : (1 - a) * (1 + 0.2274 * (a - b)) * (1 + (1 - b) / (1 - a) * (X - 1))
        = (1 - b) * ((1 + 0.2274 * (a - b)) * (X - (a - b) / (1 - b))) := by field_simp; ring
    rw [e1] at k
    rw [e2] at h2
    exact le_of_mul_le_mul_left (h2.trans (le_trans (le_of_eq (by ring)) k)) m0
  have hw : 2 * P ≤ (2 * w) ^ (1 - b) := by
    have h := rpow_le_rpow (mul_pos P2 (rpow_pos_of_pos P2 (b / (1 - b)))).le
      (show 2 * P * (2 * P) ^ (b / (1 - b)) ≤ 2 * w by linarith [F.Pw]) m0.le
    rwa [mul_rpow P2.le (rpow_nonneg P2.le _), ← rpow_mul P2.le, div_mul_cancel₀ _ m0.ne', ← rpow_add P2,
      sub_add_cancel, rpow_one] at h
  have am := geom_mean_le_arith_mean2_weighted hb.le m0.le (exp_pos (-(3/2))).le (show 0 ≤ 2 * w by linarith [F.w0]) (by ring)
  rw [← exp_mul, show -(3/2) * b = -(3/2 * b) by ring] at am
  have e3 : exp (-(3/2)) ≤ 0.2232 := by
    rw [exp_neg, inv_le_comm₀ (exp_pos _) (by norm_num)]
    refine le_trans ?_ (sum_le_exp_of_nonneg (by norm_num) 9)
    norm_num [Finset.sum_range_succ, Nat.factorial]
  have k : E * (2 * P) ≤ b * 0.2232 + (1 - b) * (2 * w) :=
    (mul_le_mul hE hw P2.le (exp_pos _).le).trans (am.trans (by linarith [mul_le_mul_of_nonneg_left e3 hb.le]))
  have k2 := mul_le_mul_of_nonneg_left hP E0
  rw [sub_le_iff_le_add, div_le_iff₀ (mul_pos L0 m0)]
  have e4 : (w + b * 0.2232 / (2 * (1 - b))) * (4 ^ a * (1 - b)) = 4 ^ a * ((b * 0.2232 + (1 - b) * (2 * w)) / 2) := by
    field_simp; ring
  rw [e4, mul_assoc]
  linarith [mul_le_mul_of_nonneg_left k L0.le]

lemma r15_E {y : ℝ} (y0 : 0 ≤ y) (y1 : y ≤ 1) : 1 - y + y ^ 2 / 2 - y ^ 3 / 6 ≤ exp (-y) := by
  have h := exp_bound' y0 y1 (n := 4) (by norm_num)
  norm_num [Finset.sum_range_succ, Nat.factorial] at h
  rw [exp_neg, ← one_div, le_div_iff₀ (exp_pos y)]
  have p : 0 ≤ 1 - y + y ^ 2 / 2 - y ^ 3 / 6 := by nlinarith [pow_le_one₀ y0 y1 (n := 2), pow_nonneg y0 3, mul_nonneg y0 y0]
  refine (mul_le_mul_of_nonneg_left h p).trans ?_
  nlinarith [pow_nonneg y0 4, pow_nonneg y0 5, pow_nonneg y0 6, pow_nonneg y0 7, mul_nonneg (pow_nonneg y0 4) (sub_nonneg.2 y1)]

/-- lower bound of `P/Q`: tangent at `X = κ d`, tangent in `d` where `κ d = exp (-q)` -/
lemma r15_tau {a b P Q u w κ q r ε ρ : ℝ} (hb : 0 < b) (hab : b ≤ a) (ha : a ≤ 1/2) (F : R15 a b P Q u w) (κ0 : 0 < κ)
    (hε : exp (-q) ≤ ε) (ρ0 : 0 ≤ ρ) (hρ : ρ ≤ exp (-r))
    (V0 : 0 ≤ 1 + r - 2 * ε / κ + 2 * (1 - q) * (a - b)) :
    (1 + 0.2274 * (a - b)) * (ρ * (1 + r - 2 * ε / κ + 2 * (1 - q) * (a - b))) *
      (1 + 2 * (a - b) - 2 * κ * (a - b) ^ 2 / (4 ^ a * Q)) ≤ (1 + 2 * (a - b)) * (P / Q) := by
  have L0 : (0:ℝ) < 4 ^ a := by positivity
  have n0 : 0 < 1 - a := by linarith
  have hT := F.T
  have X1 := F.X1
  obtain ⟨X, hX⟩ : ∃ X, X = 4 ^ a * Q := ⟨_, rfl⟩
  have X0 : 0 < X := by rw [hX]; exact mul_pos L0 F.Q0
  obtain ⟨d, hd⟩ : ∃ d, d = a - b := ⟨_, rfl⟩
  have d0 : 0 ≤ d := by linarith
  rw [← hX] at hT X1 ⊢
  rw [← hd] at hT V0 ⊢
  have z : (1 + r - 2 * ε / κ + 2 * (1 - q) * d) - 1 - r + (1 + 2 * d - 2 * κ * d ^ 2 / X) - 1 ≤ log X * (2 * d) := by
    rcases d0.eq_or_lt with h0 | h0
    · rw [← h0]; ring_nf; linarith only [show 0 ≤ ε * κ⁻¹ from mul_nonneg ((exp_pos _).le.trans hε) (inv_pos.2 κ0).le]
    · have y0 : 0 < κ * d := mul_pos κ0 h0
      have l1 : 1 - κ * d / X ≤ log X - log (κ * d) := by
        have h := one_sub_inv_le_log_of_pos (div_pos X0 y0)
        rwa [inv_div, log_div X0.ne' y0.ne'] at h
      have l2 : 1 - ε / (κ * d) ≤ log (κ * d) + q := by
        have h := one_sub_inv_le_log_of_pos (mul_pos y0 (exp_pos q))
        rw [log_mul y0.ne' (exp_pos q).ne', log_exp, mul_inv, ← exp_neg] at h
        have h2 := mul_le_mul_of_nonneg_left hε (inv_pos.2 y0).le
        rw [div_eq_inv_mul]
        linarith
      have h := mul_le_mul_of_nonneg_left (add_le_add l1 l2) (show 0 ≤ 2 * d by linarith)
      have e1 : 2 * d * (ε / (κ * d)) = 2 * ε / κ := by field_simp
      have e2 : 2 * d * (κ * d / X) = 2 * κ * d ^ 2 / X := by ring
      linarith
  obtain ⟨V, hV⟩ : ∃ V, V = 1 + r - 2 * ε / κ + 2 * (1 - q) * d := ⟨_, rfl⟩
  obtain ⟨Z, hZ⟩ : ∃ Z, Z = 1 + 2 * d - 2 * κ * d ^ 2 / X := ⟨_, rfl⟩
  rw [← hV, ← hZ] at z ⊢
  rw [← hV] at V0
  have B0 : 0 < 1 + 0.2274 * d := by positivity
  have XV : ρ * V * Z ≤ X ^ (2 * d) := by
    rcases le_total Z 0 with h | h
    · exact (mul_nonpos_of_nonneg_of_nonpos (mul_nonneg ρ0 V0) h).trans (rpow_nonneg X0.le _)
    rw [rpow_def_of_pos X0]
    refine le_trans ?_ (exp_le_exp.2 z)
    rw [show V - 1 - r + Z - 1 = -r + (V - 1) + (Z - 1) by ring, exp_add, exp_add]
    exact mul_le_mul (mul_le_mul hρ (by linarith [add_one_le_exp (V - 1)]) V0 (exp_pos _).le)
      (by linarith [add_one_le_exp (Z - 1)]) h (by positivity)
  have X2 : X ^ (2 * d) ≤ X ^ (d / (1 - a)) := by
    refine rpow_le_rpow_of_exponent_ge X0 X1 ?_
    rw [div_le_iff₀ n0]
    nlinarith
  have Y0 : 0 ≤ (1 + 0.2274 * d) * X ^ (d / (1 - a)) := by positivity
  have R0 : 0 < P / Q := div_pos F.P0 F.Q0
  have nm : (1 + 0.2274 * d) * X ^ (d / (1 - a)) ≤ (1 + 2 * d) * (P / Q) := by
    have m0 : 0 < 1 - b := by linarith
    refine le_of_mul_le_mul_left ?_ n0
    have : (1 - b) * (P / Q) ≤ (1 - a) * (1 + 2 * d) * (P / Q) := mul_le_mul_of_nonneg_right (by nlinarith) R0.le
    linarith
  calc _ = (1 + 0.2274 * d) * (ρ * V * Z) := by ring
    _ ≤ (1 + 0.2274 * d) * X ^ (d / (1 - a)) := mul_le_mul_of_nonneg_left (XV.trans X2) B0.le
    _ ≤ _ := nm
end
end Smol1
