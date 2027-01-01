import Pos.S15Io0
/-! S15 profile estimates, part o1: RISE-TRANSFER, the real-number cases for larger `q`. -/
open MeasureTheory Set Filter Topology Real Bio.smoluchowski_self_similar_uniqueness
namespace Smol1
noncomputable section

set_option maxHeartbeats 400000 in
/-- `j ≤ 2.22 q` -/
lemma si_pure_lo {n b q P u w C F J Z z T D j R Mb M1 L : ℝ} (hb : 0 < b) (b13 : b ≤ 0.13) (L1 : 1.66 ≤ L) (n0 : 0.10 ≤ n)
    (n1 : n ≤ 0.15) (bn : b < n) (cq : 0.026 < q) (hq : q ≤ 0.150) (q0 : 0 < q) (P0 : 0 < P) (w0 : 0 < w) (wu : w ≤ u)
    (u1 : u < 1) (u0 : 0 ≤ u) (w1 : w < 1) (np : 0 < n) (P108 : P ≤ 0.108) (C1 : 1.08 ≤ C) (C2 : C ≤ 1.126) (C0 : 0 < C)
    (F0 : 0 < F) (hFd : F = q * (1 - w)) (hJd : J = P * Mb * (1 + (1 - u) / (1 - w))) (eT : T = q / (C - q))
    (Cq : 0.93 ≤ C - q) (T0 : 0 < T) (Tl : q / C ≤ T) (Tu : T ≤ q / 0.93) (D0 : 0 ≤ D) (Dq : D ≤ 1.57 * q)
    (eZ : Z = P * (u - D * w)) (ZP : Z ≤ P) (enz : n * z = 1.135 * Z) (z1 : z ≤ 1.135 * (P / n)) (z8 : z ≤ 1)
    (hF : F ≤ b * C) (hz : z * exp (-z) ≤ 0.095 * exp ((b * (log (b / (L * F)) - 1) + F / C) / n))
    (FbC : 0 ≤ b - F / C) (RHS0 : 0 < (n - 1.135 * Z) * F * T / C) (c0 : 0 < J - 1.135 * Z)
    (hR : R = (1 - u) / (1 - w)) (R0 : 0 ≤ R) (R1 : R ≤ 1) (eR : R * (1 - w) = 1 - u) (hj : j = max R D)
    (Rj : R ≤ j) (Dj : D ≤ j) (Zj : P * (1 - j) ≤ Z) (Mbp : 0 < Mb) (Mb12 : Mb ≤ 1.2) (Mb38 : Mb ≤ 1.038)
    (JM : ∀ M : ℝ, Mb ≤ M → J - 1.135 * Z ≤ P * (M * (1 + j) - 1.135 * (1 - j)))
    (wq : w ≤ P * q⁻¹ ^ ((13:ℝ) / 85)) (I : R * P ^ (n / (1 - b)) * (1 + R) ^ (n / (1 - b)) ≤ q * (1 + R))
    (s26 : (0.026:ℝ)⁻¹ ^ ((13:ℝ) / 85) ≤ 1.75)
    (M1le : M1 ≤ 1 + P * Mb + (P * Mb + 2 * w - 1) * R)
    (Mbm' : ∀ m μ : ℝ, M1 ≤ m → 1 ≤ m → m ^ (0.13:ℝ) ≤ μ → Mb ≤ μ)
    (cj : j ≤ 2.22 * q) :
    (b - F / C) * (J - 1.135 * Z) < (n - 1.135 * Z) * F * T / C := by
  have qi : q⁻¹ ^ ((13:ℝ) / 85) ≤ 1.75 :=
    (rpow_le_rpow (inv_nonneg.2 q0.le) (inv_anti₀ (by norm_num) cq.le) (by norm_num)).trans s26
  have w19 : w ≤ 0.19 := by
    have := mul_le_mul P108 qi (rpow_nonneg (inv_nonneg.2 q0.le) _) (by norm_num)
    linarith
  have F81 : 0.81 * q ≤ F := by
    have := mul_le_mul_of_nonneg_left (show 0.81 ≤ 1 - w by linarith) q0.le
    linarith
  have L0 : 0 < L := by linarith
  obtain ⟨z20', z145, z118⟩ := si_zz (b := b) (C := C) (F := F) (L := L) (n := n) (z := z) hb C0 C1 hF L1 b13 n0 np bn z8 hz
  have z20 : z < 0.2 := z20' (by linarith)
  have FT : ∀ c : ℝ, 0 ≤ c → c * q ≤ F → c * q ^ 2 / 1.2679 ≤ F * T / C := by
    intro c c0' h1
    have h2 := mul_le_mul h1 Tl (div_nonneg q0.le C0.le) F0.le
    have h3 := div_le_div_of_nonneg_right h2 C0.le
    refine le_trans ?_ h3
    have e : c * q * (q / C) / C = c * q ^ 2 / C ^ 2 := by ring
    rw [e]
    refine div_le_div_of_nonneg_left (by positivity) (by positivity) ?_
    exact (pow_le_pow_left₀ C0.le C2 2).trans (by norm_num)
  have RHS : ∀ c z1' : ℝ, 0 ≤ c → c * q ≤ F → z < z1' → z1' ≤ 1 →
      n * ((1 - z1') * (c * q ^ 2 / 1.2679)) ≤ (n - 1.135 * Z) * F * T / C := by
    intro c z1' c0' h1 hz1 z11
    have e : (n - 1.135 * Z) * F * T / C = (n * (1 - z)) * (F * T / C) := by rw [← enz]; ring
    have h2 : n * (1 - z1') ≤ n * (1 - z) := mul_le_mul_of_nonneg_left (by linarith) np.le
    have h3 := mul_le_mul h2 (FT c c0' h1) (by positivity) (mul_nonneg np.le (by linarith))
    rw [e, ← mul_assoc]; exact h3
  have PZ : ∀ z1' : ℝ, z < z1' → P * (1.135 * (1 - j)) ≤ n * z1' := by
    intro z1' h
    have h1 := mul_le_mul_of_nonneg_left h.le np.le
    linarith
  have j1 : j ≤ 0.333 := by linarith
  have P04 : P ≤ 0.04 := by
    have h1 := PZ 0.2 z20
    have h2 := mul_le_mul_of_nonneg_left (show 0.757 ≤ 1.135 * (1 - j) by linarith) P0.le
    linarith
  have w07 : w ≤ 0.07 := by
    have := mul_le_mul P04 qi (rpow_nonneg (inv_nonneg.2 q0.le) _) (by norm_num)
    linarith
  have F93 : 0.93 * q ≤ F := by
    have := mul_le_mul_of_nonneg_left (show 0.93 ≤ 1 - w by linarith) q0.le
    linarith
  have Mb07 : Mb ≤ 1.007 := by
    have h := M1le
    have PM : P * Mb ≤ 0.04 * 1.038 := mul_le_mul P04 Mb38 Mbp.le (by norm_num)
    have n1' : (P * Mb + 2 * w - 1) * R ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (by linarith) R0
    exact Mbm' 1.04152 1.007 (by linarith) (by norm_num)
      (si_pow (p := 13) (q := 100) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num))
  have J1 := JM 1.007 Mb07
  have j59 : 0.059 < j := by
    by_contra c
    push Not at c
    have : P * (1.007 * (1 + j) - 1.135 * (1 - j)) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos P0.le (by linarith)
    linarith
  have J2 : J - 1.135 * Z ≤ P * (2.142 * (j - 0.059)) := by
    refine J1.trans (mul_le_mul_of_nonneg_left ?_ P0.le)
    linarith
  have bF : b - F / C ≤ 0.13 - 0.825 * q := by
    have : 0.825 * q ≤ F / C := by
      rw [le_div_iff₀ C0]
      have := mul_le_mul_of_nonneg_left C2 (show 0 ≤ 0.825 * q by positivity)
      linarith
    linarith
  have bF0 : 0 ≤ 0.13 - 0.825 * q := FbC.trans bF
  have main : ∀ z1' : ℝ, z < z1' → 0 ≤ z1' → z1' ≤ 1 →
      (0.13 - 0.825 * q) * (2.142 * z1' * (2.22 * q - 0.059))
        < 1.135 * (1 - 2.22 * q) * ((1 - z1') * (0.93 * q ^ 2 / 1.2679)) →
      (b - F / C) * (J - 1.135 * Z) < (n - 1.135 * Z) * F * T / C := by
    intro z1' h z10 z11 num
    refine lt_of_lt_of_le ?_ (RHS 0.93 z1' (by norm_num) F93 h z11)
    have d : 0 < 1 - 2.22 * q := by linarith
    have dj : 0 < 1.135 * (1 - j) := by linarith
    have m : (j - 0.059) * (1 - 2.22 * q) ≤ (2.22 * q - 0.059) * (1 - j) := by nlinarith only [cj]
    have k1 : P * (j - 0.059) * (1.135 * (1 - 2.22 * q)) ≤ n * z1' * (2.22 * q - 0.059) := by
      have h1 := mul_le_mul_of_nonneg_left m (show 0 ≤ 1.135 * P by positivity)
      have h2 := mul_le_mul_of_nonneg_right (PZ z1' h) (show 0 ≤ 2.22 * q - 0.059 by linarith)
      linear_combination h1 + h2
    have h3 := mul_le_mul bF J2 c0.le bF0
    have h4 := mul_le_mul_of_nonneg_left k1 (show 0 ≤ (0.13 - 0.825 * q) * 2.142 by positivity)
    have h5 := mul_lt_mul_of_pos_left num np
    have dd : 0 < 1.135 * (1 - 2.22 * q) := by linarith
    refine lt_of_mul_lt_mul_right ?_ dd.le
    have h6 := mul_le_mul_of_nonneg_right h3 dd.le
    linear_combination h6 + h4 + h5
  rcases le_or_gt q 0.032 with c1 | c1
  · refine main 0.2 z20 (by norm_num) (by norm_num) ?_
    have d0 : 0 ≤ 0.032 - q := by linarith
    have h2 : 0 ≤ (0.032 - q) ^ 2 := sq_nonneg _
    have h3 : 0 ≤ (0.032 - q) ^ 3 := pow_nonneg d0 3
    ring_nf at h2 h3 d0 ⊢
    linarith only [h2, h3, d0]
  rcases le_or_gt q 0.040 with c2 | c2
  · refine main 0.145 (z145 (by linarith)) (by norm_num) (by norm_num) ?_
    have d0 : 0 ≤ 0.040 - q := by linarith
    have h2 : 0 ≤ (0.040 - q) ^ 2 := sq_nonneg _
    have h3 : 0 ≤ (0.040 - q) ^ 3 := pow_nonneg d0 3
    ring_nf at h2 h3 d0 ⊢
    linarith only [h2, h3, d0]
  · refine main 0.118 (z118 (by linarith)) (by norm_num) (by norm_num) ?_
    have d0 : 0 ≤ q - 0.040 := by linarith
    have d1 : 0 ≤ 0.15 - q := by linarith
    have h2 : 0 ≤ (q - 0.040) ^ 2 := sq_nonneg _
    have h3 : 0 ≤ (q - 0.040) ^ 2 * (0.15 - q) := mul_nonneg h2 d1
    ring_nf at h2 h3 d0 ⊢
    linarith only [h2, h3, d0]

set_option maxHeartbeats 400000 in
/-- larger `R`, `q ≤ .09` -/
lemma si_pure_hi1 {n b q P u w C F J Z z T D j R Mb M1 L : ℝ} (hb : 0 < b) (b13 : b ≤ 0.13) (L1 : 1.66 ≤ L) (n0 : 0.10 ≤ n)
    (n1 : n ≤ 0.15) (bn : b < n) (cq : 0.026 < q) (hq : q ≤ 0.150) (q0 : 0 < q) (P0 : 0 < P) (w0 : 0 < w) (wu : w ≤ u)
    (u1 : u < 1) (u0 : 0 ≤ u) (w1 : w < 1) (np : 0 < n) (P108 : P ≤ 0.108) (C1 : 1.08 ≤ C) (C2 : C ≤ 1.126) (C0 : 0 < C)
    (F0 : 0 < F) (hFd : F = q * (1 - w)) (hJd : J = P * Mb * (1 + (1 - u) / (1 - w))) (eT : T = q / (C - q))
    (Cq : 0.93 ≤ C - q) (T0 : 0 < T) (Tl : q / C ≤ T) (Tu : T ≤ q / 0.93) (D0 : 0 ≤ D) (Dq : D ≤ 1.57 * q)
    (eZ : Z = P * (u - D * w)) (ZP : Z ≤ P) (enz : n * z = 1.135 * Z) (z1 : z ≤ 1.135 * (P / n)) (z8 : z ≤ 1)
    (hF : F ≤ b * C) (hz : z * exp (-z) ≤ 0.095 * exp ((b * (log (b / (L * F)) - 1) + F / C) / n))
    (FbC : 0 ≤ b - F / C) (RHS0 : 0 < (n - 1.135 * Z) * F * T / C) (c0 : 0 < J - 1.135 * Z)
    (hR : R = (1 - u) / (1 - w)) (R0 : 0 ≤ R) (R1 : R ≤ 1) (eR : R * (1 - w) = 1 - u) (hj : j = max R D)
    (Rj : R ≤ j) (Dj : D ≤ j) (Zj : P * (1 - j) ≤ Z) (Mbp : 0 < Mb) (Mb12 : Mb ≤ 1.2) (Mb38 : Mb ≤ 1.038)
    (JM : ∀ M : ℝ, Mb ≤ M → J - 1.135 * Z ≤ P * (M * (1 + j) - 1.135 * (1 - j)))
    (wq : w ≤ P * q⁻¹ ^ ((13:ℝ) / 85)) (I : R * P ^ (n / (1 - b)) * (1 + R) ^ (n / (1 - b)) ≤ q * (1 + R))
    (s26 : (0.026:ℝ)⁻¹ ^ ((13:ℝ) / 85) ≤ 1.75)
    (M1le : M1 ≤ 1 + P * Mb + (P * Mb + 2 * w - 1) * R)
    (Mbm' : ∀ m μ : ℝ, M1 ≤ m → 1 ≤ m → m ^ (0.13:ℝ) ≤ μ → Mb ≤ μ)
    (cj : 2.22 * q < j) (c9 : q ≤ 0.09) :
    (b - F / C) * (J - 1.135 * Z) < (n - 1.135 * Z) * F * T / C := by
  have qi : q⁻¹ ^ ((13:ℝ) / 85) ≤ 1.75 :=
    (rpow_le_rpow (inv_nonneg.2 q0.le) (inv_anti₀ (by norm_num) cq.le) (by norm_num)).trans s26
  have w19 : w ≤ 0.19 := by
    have := mul_le_mul P108 qi (rpow_nonneg (inv_nonneg.2 q0.le) _) (by norm_num)
    linarith
  have F81 : 0.81 * q ≤ F := by
    have := mul_le_mul_of_nonneg_left (show 0.81 ≤ 1 - w by linarith) q0.le
    linarith
  have L0 : 0 < L := by linarith
  obtain ⟨z20', z145, z118⟩ := si_zz (b := b) (C := C) (F := F) (L := L) (n := n) (z := z) hb C0 C1 hF L1 b13 n0 np bn z8 hz
  have z20 : z < 0.2 := z20' (by linarith)
  have FT : ∀ c : ℝ, 0 ≤ c → c * q ≤ F → c * q ^ 2 / 1.2679 ≤ F * T / C := by
    intro c c0' h1
    have h2 := mul_le_mul h1 Tl (div_nonneg q0.le C0.le) F0.le
    have h3 := div_le_div_of_nonneg_right h2 C0.le
    refine le_trans ?_ h3
    have e : c * q * (q / C) / C = c * q ^ 2 / C ^ 2 := by ring
    rw [e]
    refine div_le_div_of_nonneg_left (by positivity) (by positivity) ?_
    exact (pow_le_pow_left₀ C0.le C2 2).trans (by norm_num)
  have RHS : ∀ c z1' : ℝ, 0 ≤ c → c * q ≤ F → z < z1' → z1' ≤ 1 →
      n * ((1 - z1') * (c * q ^ 2 / 1.2679)) ≤ (n - 1.135 * Z) * F * T / C := by
    intro c z1' c0' h1 hz1 z11
    have e : (n - 1.135 * Z) * F * T / C = (n * (1 - z)) * (F * T / C) := by rw [← enz]; ring
    have h2 : n * (1 - z1') ≤ n * (1 - z) := mul_le_mul_of_nonneg_left (by linarith) np.le
    have h3 := mul_le_mul h2 (FT c c0' h1) (by positivity) (mul_nonneg np.le (by linarith))
    rw [e, ← mul_assoc]; exact h3
  have jR : j = R := by
    rw [hj]; refine max_eq_left ?_
    by_contra c
    push Not at c
    have : j = D := by rw [hj]; exact max_eq_right c.le
    linarith
  have q2 : 0 < 2.22 * q := by linarith
  set h := R / (2.22 * q) with hh
  have h1 : 1 ≤ h := by rw [hh, one_le_div q2]; linarith
  have eh : 2.22 * q * h = R := by rw [hh]; field_simp
  have hn : 0 < h := by linarith
  have PN := si_Pnh (n := n) (b := b) (P := P) (q := q) (a := 2.22 * q) (h := h) np n1 hb.le b13 P0 q0 q2 h1
    (by linarith) (by rw [eh]; exact I) (by rw [div_le_iff₀ q2]; nlinarith only [hq, q0])
  set X := (1 + 2.22 * q) ^ (4.8:ℝ) with hX
  have X0 : 0 < X := rpow_pos_of_pos (by linarith) _
  have cst : X * (q / (2.22 * q)) ^ (5.8:ℝ) / 0.15 ≤ 0.066 * X := by
    have e : q / (2.22 * q) = 50 / 111 := by field_simp; ring
    have c2 : (50 / 111 : ℝ) ^ (5.8:ℝ) ≤ 0.0099 :=
      si_pow (p := 29) (q := 5) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    rw [e, div_le_iff₀ (by norm_num)]
    have := mul_le_mul_of_nonneg_left c2 X0.le
    linarith
  have hm34 : h ^ (-(3.4:ℝ)) ≤ 1 := rpow_le_one_of_one_le_of_nonpos h1 (by norm_num)
  have hm0 : 0 < h ^ (-(3.4:ℝ)) := rpow_pos_of_pos hn _
  have PN2 : P / n ≤ 0.066 * X * h ^ (-(3.4:ℝ)) := PN.trans (mul_le_mul_of_nonneg_right cst hm0.le)
  have P2 : P ≤ n * (0.066 * X * h ^ (-(3.4:ℝ))) := by
    have := (div_le_iff₀ np).1 PN2
    linarith
  have X24 : X ≤ 2.4 := si_X q0.le c9 (by norm_num) (by norm_num)
  have PN3 : P / n ≤ 0.1584 :=
    PN2.trans ((mul_le_of_le_one_right (by positivity) hm34).trans (by linarith))
  have P24 : P ≤ 0.0238 := by
    have := (div_le_iff₀ np).1 PN3
    linarith
  have w43 : w ≤ 0.043 := by
    have := mul_le_mul P24 qi (rpow_nonneg (inv_nonneg.2 q0.le) _) (by norm_num)
    linarith
  have z182 : z < 0.182 := lt_of_le_of_lt (z1.trans (mul_le_mul_of_nonneg_left PN3 (by norm_num))) (by norm_num)
  have F957 : 0.957 * q ≤ F := by
    have := mul_le_mul_of_nonneg_left (show 0.957 ≤ 1 - w by linarith) q0.le
    linarith
  have Mb07 : Mb ≤ 1.007 := by
    have h := M1le
    have PM : P * Mb ≤ 0.0238 * 1.038 := mul_le_mul P24 Mb38 Mbp.le (by norm_num)
    have n1' : (P * Mb + 2 * w - 1) * R ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (by linarith) R0
    exact Mbm' 1.0248 1.007 (by linarith) (by norm_num)
      (si_pow (p := 13) (q := 100) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num))
  have J1 := JM 1.007 Mb07
  have j59 : 0.059 < j := by
    by_contra c
    push Not at c
    have : P * (1.007 * (1 + j) - 1.135 * (1 - j)) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos P0.le (by linarith)
    linarith
  have J2 : J - 1.135 * Z ≤ P * (2.142 * (j - 0.059)) := by
    refine J1.trans (mul_le_mul_of_nonneg_left ?_ P0.le)
    linarith
  have bF : b - F / C ≤ 0.13 - 0.84 * q := by
    have : 0.84 * q ≤ F / C := by
      rw [le_div_iff₀ C0]
      have := mul_le_mul_of_nonneg_left C2 (show 0 ≤ 0.84 * q by positivity)
      linarith
    linarith
  have bF0 : 0 ≤ 0.13 - 0.84 * q := FbC.trans bF
  set e := 0.059 / (2.22 * q) with he
  have ej : j - 0.059 = 2.22 * q * (h - e) := by
    have : 2.22 * q * e = 0.059 := by rw [he]; field_simp
    rw [jR, ← eh]; linear_combination this
  have main : ∀ lo m Xh : ℝ, lo ≤ q → 0 ≤ m → 1 - e ≤ m → 1 ≤ 3.4 * m → X ≤ Xh →
      0.31385 * m * Xh * (0.13 - 0.84 * lo) < 0.6174 * lo →
      (b - F / C) * (J - 1.135 * Z) < (n - 1.135 * Z) * F * T / C := by
    intro lo m Xh lq m0' mv ms hX' num
    refine lt_of_lt_of_le ?_ (RHS 0.957 0.182 (by norm_num) F957 z182 (by norm_num))
    have hmx : (h - e) * h ^ (-(3.4:ℝ)) ≤ m := by
      rw [rpow_neg hn.le, ← div_eq_mul_inv, div_le_iff₀ (rpow_pos_of_pos hn _)]
      exact si_hmax h1 mv ms
    have he0 : 0 ≤ h - e := by
      have h1' : 0 < 2.22 * q * (h - e) := by rw [← ej]; linarith
      exact ((mul_pos_iff_of_pos_left q2).1 h1').le
    have Xh0 : 0 ≤ Xh := X0.le.trans hX'
    have PJ : P * (j - 0.059) ≤ n * (0.066 * Xh) * (2.22 * q) * m := by
      rw [ej]
      have h2 := mul_le_mul_of_nonneg_right P2 (show 0 ≤ 2.22 * q * (h - e) by positivity)
      have h3 := mul_le_mul_of_nonneg_left hmx (show 0 ≤ n * (0.066 * X) * (2.22 * q) by positivity)
      have h4 := mul_le_mul_of_nonneg_left hX' (show 0 ≤ n * 0.066 * (2.22 * q) * m by positivity)
      linear_combination h2 + h3 + h4
    have h5 := mul_le_mul bF J2 c0.le bF0
    have h6 := mul_le_mul_of_nonneg_left PJ (show 0 ≤ (0.13 - 0.84 * q) * 2.142 by positivity)
    have h7 : 0.31385 * m * Xh * (0.13 - 0.84 * q) < 0.6174 * q := by
      have := mul_le_mul_of_nonneg_left (show 0.13 - 0.84 * q ≤ 0.13 - 0.84 * lo by linarith)
        (show 0 ≤ 0.31385 * m * Xh by positivity)
      linarith
    have h8 := mul_lt_mul_of_pos_left h7 (mul_pos np q0)
    have h9 : (0.13 - 0.84 * q) * 2.142 * (n * (0.066 * Xh) * (2.22 * q) * m)
        ≤ n * q * (0.31385 * m * Xh * (0.13 - 0.84 * q)) := by
      have : 0 ≤ n * q * (m * Xh * (0.13 - 0.84 * q)) :=
        mul_nonneg (mul_nonneg np.le q0.le) (mul_nonneg (mul_nonneg m0' Xh0) bF0)
      nlinarith only [this]
    have h10 : n * q * (0.6174 * q) ≤ n * ((1 - 0.182) * (0.957 * q ^ 2 / 1.2679)) := by
      have : 0 ≤ n * q ^ 2 := mul_nonneg np.le (sq_nonneg q)
      have k := mul_le_mul_of_nonneg_left (show (0.6174:ℝ) ≤ (1 - 0.182) * 0.957 / 1.2679 by norm_num) this
      have e1 : n * q * (0.6174 * q) = n * q ^ 2 * 0.6174 := by ring
      have e2 : n * ((1 - 0.182) * (0.957 * q ^ 2 / 1.2679)) = n * q ^ 2 * ((1 - 0.182) * 0.957 / 1.2679) := by ring
      rw [e1, e2]; exact k
    calc (b - F / C) * (J - 1.135 * Z) ≤ (0.13 - 0.84 * q) * (P * (2.142 * (j - 0.059))) := h5
      _ = (0.13 - 0.84 * q) * 2.142 * (P * (j - 0.059)) := by ring
      _ ≤ _ := h6
      _ ≤ _ := h9
      _ < _ := h8
      _ ≤ _ := h10
  have eb : ∀ hi : ℝ, q ≤ hi → ∀ m : ℝ, 1 - 0.059 / (2.22 * hi) ≤ m → 1 - e ≤ m := by
    intro hi qh m h
    have : 0.059 / (2.22 * hi) ≤ e := by
      rw [he]; exact div_le_div_of_nonneg_left (by norm_num) q2 (by linarith)
    linarith
  rcases le_or_gt q 0.032 with c1 | c1
  · exact main 0.026 0.30 1.40 cq.le (by norm_num) (eb 0.032 c1 0.30 (by norm_num)) (by norm_num)
      (si_X q0.le c1 (by norm_num) (by norm_num)) (by norm_num)
  rcases le_or_gt q 0.040 with c2 | c2
  · exact main 0.032 0.336 1.51 c1.le (by norm_num) (eb 0.040 c2 0.336 (by norm_num)) (by norm_num)
      (si_X q0.le c2 (by norm_num) (by norm_num)) (by norm_num)
  rcases le_or_gt q 0.050 with c3 | c3
  · exact main 0.040 0.469 1.66 c2.le (by norm_num) (eb 0.050 c3 0.469 (by norm_num)) (by norm_num)
      (si_X q0.le c3 (by norm_num) (by norm_num)) (by norm_num)
  rcases le_or_gt q 0.060 with c4 | c4
  · exact main 0.050 0.558 1.83 c3.le (by norm_num) (eb 0.060 c4 0.558 (by norm_num)) (by norm_num)
      (si_X q0.le c4 (by norm_num) (by norm_num)) (by norm_num)
  rcases le_or_gt q 0.075 with c5 | c5
  · exact main 0.060 0.646 2.10 c4.le (by norm_num) (eb 0.075 c5 0.646 (by norm_num)) (by norm_num)
      (si_X q0.le c5 (by norm_num) (by norm_num)) (by norm_num)
  · exact main 0.075 0.706 2.40 c5.le (by norm_num) (eb 0.09 c9 0.706 (by norm_num)) (by norm_num)
      (si_X q0.le c9 (by norm_num) (by norm_num)) (by norm_num)

set_option maxHeartbeats 400000 in
/-- larger `R`, `q > .09` -/
lemma si_pure_hi2 {n b q P u w C F J Z z T D j R Mb M1 L : ℝ} (hb : 0 < b) (b13 : b ≤ 0.13) (L1 : 1.66 ≤ L) (n0 : 0.10 ≤ n)
    (n1 : n ≤ 0.15) (bn : b < n) (cq : 0.026 < q) (hq : q ≤ 0.150) (q0 : 0 < q) (P0 : 0 < P) (w0 : 0 < w) (wu : w ≤ u)
    (u1 : u < 1) (u0 : 0 ≤ u) (w1 : w < 1) (np : 0 < n) (P108 : P ≤ 0.108) (C1 : 1.08 ≤ C) (C2 : C ≤ 1.126) (C0 : 0 < C)
    (F0 : 0 < F) (hFd : F = q * (1 - w)) (hJd : J = P * Mb * (1 + (1 - u) / (1 - w))) (eT : T = q / (C - q))
    (Cq : 0.93 ≤ C - q) (T0 : 0 < T) (Tl : q / C ≤ T) (Tu : T ≤ q / 0.93) (D0 : 0 ≤ D) (Dq : D ≤ 1.57 * q)
    (eZ : Z = P * (u - D * w)) (ZP : Z ≤ P) (enz : n * z = 1.135 * Z) (z1 : z ≤ 1.135 * (P / n)) (z8 : z ≤ 1)
    (hF : F ≤ b * C) (hz : z * exp (-z) ≤ 0.095 * exp ((b * (log (b / (L * F)) - 1) + F / C) / n))
    (FbC : 0 ≤ b - F / C) (RHS0 : 0 < (n - 1.135 * Z) * F * T / C) (c0 : 0 < J - 1.135 * Z)
    (hR : R = (1 - u) / (1 - w)) (R0 : 0 ≤ R) (R1 : R ≤ 1) (eR : R * (1 - w) = 1 - u) (hj : j = max R D)
    (Rj : R ≤ j) (Dj : D ≤ j) (Zj : P * (1 - j) ≤ Z) (Mbp : 0 < Mb) (Mb12 : Mb ≤ 1.2) (Mb38 : Mb ≤ 1.038)
    (JM : ∀ M : ℝ, Mb ≤ M → J - 1.135 * Z ≤ P * (M * (1 + j) - 1.135 * (1 - j)))
    (wq : w ≤ P * q⁻¹ ^ ((13:ℝ) / 85)) (I : R * P ^ (n / (1 - b)) * (1 + R) ^ (n / (1 - b)) ≤ q * (1 + R))
    (s26 : (0.026:ℝ)⁻¹ ^ ((13:ℝ) / 85) ≤ 1.75)
    (M1le : M1 ≤ 1 + P * Mb + (P * Mb + 2 * w - 1) * R)
    (Mbm' : ∀ m μ : ℝ, M1 ≤ m → 1 ≤ m → m ^ (0.13:ℝ) ≤ μ → Mb ≤ μ)
    (cj : 2.22 * q < j) (c9 : 0.09 < q) :
    (b - F / C) * (J - 1.135 * Z) < (n - 1.135 * Z) * F * T / C := by
  have qi : q⁻¹ ^ ((13:ℝ) / 85) ≤ 1.75 :=
    (rpow_le_rpow (inv_nonneg.2 q0.le) (inv_anti₀ (by norm_num) cq.le) (by norm_num)).trans s26
  have w19 : w ≤ 0.19 := by
    have := mul_le_mul P108 qi (rpow_nonneg (inv_nonneg.2 q0.le) _) (by norm_num)
    linarith
  have F81 : 0.81 * q ≤ F := by
    have := mul_le_mul_of_nonneg_left (show 0.81 ≤ 1 - w by linarith) q0.le
    linarith
  have L0 : 0 < L := by linarith
  obtain ⟨z20', z145, z118⟩ := si_zz (b := b) (C := C) (F := F) (L := L) (n := n) (z := z) hb C0 C1 hF L1 b13 n0 np bn z8 hz
  have z20 : z < 0.2 := z20' (by linarith)
  have FT : ∀ c : ℝ, 0 ≤ c → c * q ≤ F → c * q ^ 2 / 1.2679 ≤ F * T / C := by
    intro c c0' h1
    have h2 := mul_le_mul h1 Tl (div_nonneg q0.le C0.le) F0.le
    have h3 := div_le_div_of_nonneg_right h2 C0.le
    refine le_trans ?_ h3
    have e : c * q * (q / C) / C = c * q ^ 2 / C ^ 2 := by ring
    rw [e]
    refine div_le_div_of_nonneg_left (by positivity) (by positivity) ?_
    exact (pow_le_pow_left₀ C0.le C2 2).trans (by norm_num)
  have RHS : ∀ c z1' : ℝ, 0 ≤ c → c * q ≤ F → z < z1' → z1' ≤ 1 →
      n * ((1 - z1') * (c * q ^ 2 / 1.2679)) ≤ (n - 1.135 * Z) * F * T / C := by
    intro c z1' c0' h1 hz1 z11
    have e : (n - 1.135 * Z) * F * T / C = (n * (1 - z)) * (F * T / C) := by rw [← enz]; ring
    have h2 : n * (1 - z1') ≤ n * (1 - z) := mul_le_mul_of_nonneg_left (by linarith) np.le
    have h3 := mul_le_mul h2 (FT c c0' h1) (by positivity) (mul_nonneg np.le (by linarith))
    rw [e, ← mul_assoc]; exact h3
  have jR : j = R := by
    rw [hj]; refine max_eq_left ?_
    by_contra c
    push Not at c
    have : j = D := by rw [hj]; exact max_eq_right c.le
    linarith
  have q2 : 0 < 2.22 * q := by linarith
  set h := R / (2.22 * q) with hh
  have h1 : 1 ≤ h := by rw [hh, one_le_div q2]; linarith
  have eh : 2.22 * q * h = R := by rw [hh]; field_simp
  have hn : 0 < h := by linarith
  have PN := si_Pnh (n := n) (b := b) (P := P) (q := q) (a := 2.22 * q) (h := h) np n1 hb.le b13 P0 q0 q2 h1
    (by linarith) (by rw [eh]; exact I) (by rw [div_le_iff₀ q2]; nlinarith only [hq, q0])
  set X := (1 + 2.22 * q) ^ (4.8:ℝ) with hX
  have X0 : 0 < X := rpow_pos_of_pos (by linarith) _
  have cst : X * (q / (2.22 * q)) ^ (5.8:ℝ) / 0.15 ≤ 0.066 * X := by
    have e : q / (2.22 * q) = 50 / 111 := by field_simp; ring
    have c2 : (50 / 111 : ℝ) ^ (5.8:ℝ) ≤ 0.0099 :=
      si_pow (p := 29) (q := 5) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    rw [e, div_le_iff₀ (by norm_num)]
    have := mul_le_mul_of_nonneg_left c2 X0.le
    linarith
  have hm34 : h ^ (-(3.4:ℝ)) ≤ 1 := rpow_le_one_of_one_le_of_nonpos h1 (by norm_num)
  have hm0 : 0 < h ^ (-(3.4:ℝ)) := rpow_pos_of_pos hn _
  have PN2 : P / n ≤ 0.066 * X * h ^ (-(3.4:ℝ)) := PN.trans (mul_le_mul_of_nonneg_right cst hm0.le)
  have P2 : P ≤ n * (0.066 * X * h ^ (-(3.4:ℝ))) := by
    have := (div_le_iff₀ np).1 PN2
    linarith
  have z118' := z118 (by linarith)
  have J1 := JM 1.038 Mb38
  have J2 : J - 1.135 * Z ≤ P * (2.173 * (2.22 * q * h)) := by
    refine J1.trans (mul_le_mul_of_nonneg_left ?_ P0.le)
    rw [eh, ← jR]
    have : j ≤ 1 := by rw [jR]; exact R1
    linarith
  have bF : b - F / C ≤ 0.13 - 0.719 * q := by
    have : 0.719 * q ≤ F / C := by
      rw [le_div_iff₀ C0]
      have := mul_le_mul_of_nonneg_left C2 (show 0 ≤ 0.719 * q by positivity)
      linarith
    linarith
  have bF0 : 0 ≤ 0.13 - 0.719 * q := FbC.trans bF
  have dec : X * (0.13 - 0.719 * q) ≤ 2.4 * (0.13 - 0.719 * 0.09) := by
    set d := q - 0.09 with hd
    have d0 : 0 ≤ d := by linarith
    have X9 : (1 + 2.22 * 0.09 : ℝ) ^ (4.8:ℝ) ≤ 2.4 :=
      si_X (q := 0.09) (hi := 0.09) (by norm_num) le_rfl (by norm_num) (by norm_num)
    have h1 : X ≤ 2.4 * exp (8.9 * d) := by
      have e1 : 1 + 2.22 * q ≤ (1 + 2.22 * 0.09) * exp (2.22 / 1.1998 * d) := by
        have := mul_le_mul_of_nonneg_left (add_one_le_exp (2.22 / 1.1998 * d)) (show (0:ℝ) ≤ 1 + 2.22 * 0.09 by norm_num)
        refine le_trans (le_of_eq ?_) this
        rw [hd]; ring
      have e2 := rpow_le_rpow (show 0 ≤ 1 + 2.22 * q by linarith) e1 (show (0:ℝ) ≤ 4.8 by norm_num)
      rw [mul_rpow (by norm_num) (exp_pos _).le, ← exp_mul] at e2
      refine e2.trans (mul_le_mul X9 (exp_le_exp.2 ?_) (exp_pos _).le (by norm_num))
      have : 2.22 / 1.1998 * d * 4.8 = d * (2.22 / 1.1998 * 4.8) := by ring
      rw [this, mul_comm (8.9:ℝ)]
      exact mul_le_mul_of_nonneg_left (by norm_num) d0
    have h2 : 0.13 - 0.719 * q ≤ (0.13 - 0.719 * 0.09) * exp (-(11 * d)) := by
      have := mul_le_mul_of_nonneg_left (add_one_le_exp (-(11 * d))) (show (0:ℝ) ≤ 0.13 - 0.719 * 0.09 by norm_num)
      refine le_trans ?_ this
      rw [hd] at d0 ⊢; linarith
    have h3 := mul_le_mul h1 h2 bF0 (by positivity)
    have h4 : exp (8.9 * d) * exp (-(11 * d)) ≤ 1 := by
      rw [← exp_add, exp_le_one_iff]; linarith
    have h5 := mul_le_mul_of_nonneg_left h4 (show (0:ℝ) ≤ 2.4 * (0.13 - 0.719 * 0.09) by norm_num)
    exact h3.trans (le_trans (le_of_eq (by ring)) (h5.trans (le_of_eq (mul_one _))))
  refine lt_of_lt_of_le ?_ (RHS 0.81 0.118 (by norm_num) F81 z118' (by norm_num))
  have hh1 : h * h ^ (-(3.4:ℝ)) ≤ 1 := by
    have e : h * h ^ (-(3.4:ℝ)) = h ^ (-(2.4:ℝ)) := by
      conv_lhs => rw [show h * h ^ (-(3.4:ℝ)) = h ^ (1:ℝ) * h ^ (-(3.4:ℝ)) by rw [rpow_one]]
      rw [← rpow_add hn]; norm_num
    rw [e]; exact rpow_le_one_of_one_le_of_nonpos h1 (by norm_num)
  have PJ : P * h ≤ n * (0.066 * X) := by
    have h2 := mul_le_mul_of_nonneg_right P2 hn.le
    have h3 := mul_le_mul_of_nonneg_left hh1 (show 0 ≤ n * (0.066 * X) by positivity)
    linear_combination h2 + h3
  have h5 := mul_le_mul bF J2 c0.le bF0
  have h6 := mul_le_mul_of_nonneg_left PJ (show 0 ≤ (0.13 - 0.719 * q) * (2.173 * (2.22 * q)) by positivity)
  have h7 := mul_le_mul_of_nonneg_left dec (show 0 ≤ n * q * (2.173 * 2.22 * 0.066) by positivity)
  have h8 : n * q * (2.173 * 2.22 * 0.066) * (2.4 * (0.13 - 0.719 * 0.09))
      < n * ((1 - 0.118) * (0.81 * q ^ 2 / 1.2679)) := by
    have h9 : (2.173 * 2.22 * 0.066 : ℝ) * (2.4 * (0.13 - 0.719 * 0.09)) < 0.5634 * 0.09 := by norm_num
    have h10 := mul_lt_mul_of_pos_left h9 (mul_pos np q0)
    have h11 := mul_le_mul_of_nonneg_left c9.le (show 0 ≤ n * q * 0.5634 by positivity)
    have : 0 ≤ n * q ^ 2 := mul_nonneg np.le (sq_nonneg q)
    have k := mul_le_mul_of_nonneg_left (show (0.5634:ℝ) ≤ (1 - 0.118) * 0.81 / 1.2679 by norm_num) this
    have e1 : n * q * 0.5634 * q = n * q ^ 2 * 0.5634 := by ring
    have e2 : n * ((1 - 0.118) * (0.81 * q ^ 2 / 1.2679)) = n * q ^ 2 * ((1 - 0.118) * 0.81 / 1.2679) := by ring
    have e3 : n * q * (2.173 * 2.22 * 0.066) * (2.4 * (0.13 - 0.719 * 0.09))
        = n * q * (2.173 * 2.22 * 0.066 * (2.4 * (0.13 - 0.719 * 0.09))) := by ring
    have e4 : n * q * 0.5634 * 0.09 = n * q * (0.5634 * 0.09) := by ring
    rw [e2, e3]; linarith only [h10, h11, k, e1, e4]
  calc (b - F / C) * (J - 1.135 * Z) ≤ (0.13 - 0.719 * q) * (P * (2.173 * (2.22 * q * h))) := h5
    _ = (0.13 - 0.719 * q) * (2.173 * (2.22 * q)) * (P * h) := by ring
    _ ≤ (0.13 - 0.719 * q) * (2.173 * (2.22 * q)) * (n * (0.066 * X)) := h6
    _ = n * q * (2.173 * 2.22 * 0.066) * (X * (0.13 - 0.719 * q)) := by ring
    _ ≤ _ := h7
    _ < _ := h8

end
end Smol1
