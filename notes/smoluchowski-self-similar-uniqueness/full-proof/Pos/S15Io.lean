import Pos.S15Io1
/-! S15 profile estimates, part o: RISE-TRANSFER, the sign (1) at a time on the visit. -/
open MeasureTheory Set Filter Topology Real Bio.smoluchowski_self_similar_uniqueness
namespace Smol1
noncomputable section

set_option maxHeartbeats 400000 in
lemma si_rise_big {a b L : ℝ} {φ : ℝ → ℝ} (hb : 0 < b) (hab : b < a) (hs : a + b < 1) (p : Pr a b φ)
    (n0 : 0.10 ≤ 1 - a) (n1 : 1 - a ≤ 0.15) (bn : b < 1 - a) (b13 : b ≤ 0.13) (L1 : 1.66 ≤ L) (t : ℝ) (cq : 0.026 < Qp a b (dens φ) t)
    (hP : Pp a b (dens φ) t ≤ 0.72 * (1 - a)) (hq : Qp a b (dens φ) t ≤ 0.150)
    (hF : Qp a b (dens φ) t * (1 - sl b (dens φ) t) ≤ b * (2.2:ℝ) ^ (1 - a))
    (hz : 1.135 * ps_Z a b (dens φ) t / (1 - a) * exp (-(1.135 * ps_Z a b (dens φ) t / (1 - a)))
      ≤ 0.095 * exp ((b * (log (b / (L * (Qp a b (dens φ) t * (1 - sl b (dens φ) t)))) - 1)
        + Qp a b (dens φ) t * (1 - sl b (dens φ) t) / (2.2:ℝ) ^ (1 - a)) / (1 - a))) :
    (b - Qp a b (dens φ) t * (1 - sl b (dens φ) t) / (2.2:ℝ) ^ (1 - a))
        * (Pp a b (dens φ) t * Mt (dens φ) b t * (1 + (1 - sl a (dens φ) t) / (1 - sl b (dens φ) t))
          - 1.135 * ps_Z a b (dens φ) t)
      < (1 - a - 1.135 * ps_Z a b (dens φ) t) * (Qp a b (dens φ) t * (1 - sl b (dens φ) t))
        * ps_Tq a (Qp a b (dens φ) t) / (2.2:ℝ) ^ (1 - a) := by
  set n := 1 - a with hnn
  set C := (2.2:ℝ) ^ n with hCd
  set F := Qp a b (dens φ) t * (1 - sl b (dens φ) t) with hFd
  set J := Pp a b (dens φ) t * Mt (dens φ) b t * (1 + (1 - sl a (dens φ) t) / (1 - sl b (dens φ) t)) with hJd
  set T := ps_Tq a (Qp a b (dens φ) t) with hTd
  set Z := ps_Z a b (dens φ) t with hZd
  set z := 1.135 * Z / n with hzd
  have H := adm hb hab hs p t
  set q := Qp a b (dens φ) t with hqd
  set P := Pp a b (dens φ) t with hPd
  set u := sl a (dens φ) t with hud
  set w := sl b (dens φ) t with hwd
  have q0 : 0 < q := H.Q0
  have P0 : 0 < P := H.P0
  have w0 : 0 < w := H.w0
  have wu : w ≤ u := H.wu
  have u1 : u < 1 := H.u1
  have u0 : 0 ≤ u := w0.le.trans wu
  have w1 : w < 1 := wu.trans_lt u1
  have a85 : (0.85:ℝ) ≤ a := by linarith
  have a0 : 0 < a := by linarith
  have np : 0 < n := by linarith
  have P108 : P ≤ 0.108 := by linarith
  have C1 : 1.08 ≤ C := by
    refine le_trans ?_ (rpow_le_rpow_of_exponent_le (x := 2.2) (by norm_num) n0)
    exact si_root (p := 1) (q := 10) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have C2 : C ≤ 1.126 := by
    have h := (ps_C (a := a) (by linarith) (by linarith)).2
    rwa [← hnn, ← hCd] at h
  have C0 : 0 < C := by linarith
  have F0 : 0 < F := mul_pos q0 (sub_pos.2 w1)
  have eT : T = q / (C - q) := rfl
  have Cq : 0.93 ≤ C - q := by linarith
  have T0 : 0 < T := by rw [eT]; exact div_pos q0 (by linarith)
  have Tl : q / C ≤ T := by rw [eT]; exact div_le_div_of_nonneg_left q0.le (by linarith) (by linarith)
  have Tu : T ≤ q / 0.93 := by rw [eT]; exact div_le_div_of_nonneg_left q0.le (by norm_num) Cq
  set D := (1.35 + 0.60 * T) * T with hD
  have D0 : 0 ≤ D := mul_nonneg (by linarith) T0.le
  have Dq : D ≤ 1.57 * q := by
    have h1 : 1.35 + 0.60 * T ≤ 1.45 := by
      have : q / 0.93 ≤ 0.1614 := by rw [div_le_iff₀ (by norm_num)]; linarith
      linarith
    have h2 := mul_le_mul h1 Tu T0.le (by norm_num : (0:ℝ) ≤ 1.45)
    have e : q / 0.93 = q * (100 / 93) := by ring
    rw [e] at h2
    rw [hD]; linarith
  have eZ : Z = P * (u - D * w) := rfl
  have ZP : Z ≤ P := by
    rw [eZ]
    refine mul_le_of_le_one_right P0.le ?_
    have := mul_nonneg D0 w0.le
    linarith
  have enz : n * z = 1.135 * Z := by rw [hzd]; field_simp
  have z1 : z ≤ 1.135 * (P / n) := by
    have e : 1.135 * (P / n) = 1.135 * P / n := by ring
    rw [e, hzd]; exact div_le_div_of_nonneg_right (by linarith) np.le
  have z8 : z ≤ 1 := by
    refine z1.trans ?_
    have : P / n ≤ 0.72 := by rw [div_le_iff₀ np]; linarith
    linarith
  have FbC : 0 ≤ b - F / C := by rw [sub_nonneg, div_le_iff₀ C0]; exact hF
  have RHS0 : 0 < (n - 1.135 * Z) * F * T / C := by
    have : 0 < n - 1.135 * Z := by linarith
    exact div_pos (mul_pos (mul_pos this F0) T0) C0
  rcases le_or_gt (J - 1.135 * Z) 0 with c0 | c0
  · exact lt_of_le_of_lt (mul_nonpos_of_nonneg_of_nonpos FbC c0) RHS0
  set R := (1 - u) / (1 - w) with hR
  have R0 : 0 ≤ R := div_nonneg (by linarith) (by linarith)
  have R1 : R ≤ 1 := by rw [hR, div_le_one (by linarith)]; linarith
  have eR : R * (1 - w) = 1 - u := by rw [hR]; exact div_mul_cancel₀ _ (by linarith : (1:ℝ) - w ≠ 0)
  set j := max R D with hj
  have Rj : R ≤ j := le_max_left _ _
  have Dj : D ≤ j := le_max_right _ _
  have Zj : P * (1 - j) ≤ Z := by
    rw [eZ]
    refine mul_le_mul_of_nonneg_left ?_ P0.le
    have h1 := mul_le_mul_of_nonneg_right Rj (show 0 ≤ 1 - w by linarith)
    have h2 := mul_le_mul_of_nonneg_right Dj w0.le
    nlinarith only [h1, h2, eR]
  have Mbp := ps_Mj_pos hb hab hs p t (j := b) (by linarith) (by linarith)
  have Mb12 : Mt (dens φ) b t ≤ 1.2 := (si_Mb4 hb hab hs p t).trans (si_4b hb.le b13)
  have hm1 := si_M1a (μ := 1.2) (Q := 0.15) (v := 0.108) hb hab hs p t P108 Mb12 (by linarith) (by norm_num) (by norm_num)
  have Mb38 := si_Mbm (B := 0.13) (μ := 1.038) hb hab hs p t b13 hm1 (by norm_num)
    (si_pow (p := 13) (q := 100) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num))
  have JM : ∀ M : ℝ, Mt (dens φ) b t ≤ M → J - 1.135 * Z ≤ P * (M * (1 + j) - 1.135 * (1 - j)) := by
    intro M hM
    have h1 : J ≤ P * M * (1 + j) :=
      mul_le_mul (mul_le_mul_of_nonneg_left hM P0.le) (by linarith) (by linarith)
        (mul_nonneg P0.le (Mbp.le.trans hM))
    nlinarith only [h1, Zj]
  have ba : b / a ≤ 13 / 85 := by rw [div_le_iff₀ a0]; linarith
  have ba0 : 0 ≤ b / a := div_nonneg hb.le a0.le
  have wq : w ≤ P * q⁻¹ ^ ((13:ℝ) / 85) := by
    refine H.wP.trans (mul_le_mul_of_nonneg_left ?_ P0.le)
    have qi : 1 ≤ q⁻¹ := (one_le_inv₀ q0).2 (by linarith)
    refine (rpow_le_rpow (div_nonneg u0 q0.le) ?_ ba0).trans (rpow_le_rpow_of_exponent_le qi ba)
    rw [div_eq_mul_inv]; exact mul_le_of_le_one_left (inv_nonneg.2 q0.le) u1.le
  have I : R * P ^ (n / (1 - b)) * (1 + R) ^ (n / (1 - b)) ≤ q * (1 + R) := by
    have h : (1 - u) / (2 - u - w) ≤ q * ((1 - w) / (2 - u - w) / P) ^ (n / (1 - b)) := H.I2
    have d : 0 < 2 - u - w := by linarith
    have l0 : 0 < 1 - w := by linarith
    have R1' : 0 < 1 + R := by linarith
    have e1 : (1 - u) / (2 - u - w) = R / (1 + R) := by
      rw [div_eq_div_iff d.ne' R1'.ne']; linear_combination (-1 : ℝ) * eR
    have e2 : (1 - w) / (2 - u - w) / P = (P * (1 + R))⁻¹ := by
      have : (1 - w) / (2 - u - w) = (1 + R)⁻¹ := by
        rw [inv_eq_one_div, div_eq_div_iff d.ne' R1'.ne']; linear_combination eR
      rw [this, mul_inv]; ring
    rw [e1, e2, inv_rpow (mul_nonneg P0.le R1'.le), mul_rpow P0.le R1'.le, div_le_iff₀ R1'] at h
    have k : 0 < P ^ (n / (1 - b)) * (1 + R) ^ (n / (1 - b)) :=
      mul_pos (rpow_pos_of_pos P0 _) (rpow_pos_of_pos R1' _)
    have h2 := mul_le_mul_of_nonneg_right h k.le
    have e3 : q * (P ^ (n / (1 - b)) * (1 + R) ^ (n / (1 - b)))⁻¹ * (1 + R) * (P ^ (n / (1 - b)) * (1 + R) ^ (n / (1 - b)))
        = q * (1 + R) := by field_simp
    rw [e3] at h2
    linear_combination h2
  have s26 : (0.026:ℝ)⁻¹ ^ ((13:ℝ) / 85) ≤ 1.75 :=
    si_pow (p := 13) (q := 85) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have M1le : Mt (dens φ) 1 t ≤ 1 + P * Mt (dens φ) b t + (P * Mt (dens φ) b t + 2 * w - 1) * R :=
    ps_M1_le hb hab hs p t
  have Mbm' : ∀ m μ : ℝ, Mt (dens φ) 1 t ≤ m → 1 ≤ m → m ^ (0.13:ℝ) ≤ μ → Mt (dens φ) b t ≤ μ :=
    fun m μ h1 h2 h3 => si_Mbm (B := 0.13) (m := m) (μ := μ) hb hab hs p t b13 h1 h2 h3
  generalize Mt (dens φ) b t = Mb at *
  generalize Mt (dens φ) 1 t = M1 at *
  clear_value z Z J F T C D j R q P u w n
  rcases le_or_gt j (2.22 * q) with cj | cj
  · exact si_pure_lo hb b13 L1 n0 n1 bn cq hq q0 P0 w0 wu u1 u0 w1 np P108 C1 C2 C0 F0 hFd (by rw [hJd, hR]) eT
      Cq T0 Tl Tu D0 Dq eZ ZP enz z1 z8 hF hz FbC RHS0 c0 hR R0 R1 eR hj Rj Dj Zj Mbp Mb12 Mb38 JM wq I s26 M1le Mbm' cj
  rcases le_or_gt q 0.09 with c9 | c9
  · exact si_pure_hi1 hb b13 L1 n0 n1 bn cq hq q0 P0 w0 wu u1 u0 w1 np P108 C1 C2 C0 F0 hFd (by rw [hJd, hR]) eT
      Cq T0 Tl Tu D0 Dq eZ ZP enz z1 z8 hF hz FbC RHS0 c0 hR R0 R1 eR hj Rj Dj Zj Mbp Mb12 Mb38 JM wq I s26 M1le Mbm' cj c9
  · exact si_pure_hi2 hb b13 L1 n0 n1 bn cq hq q0 P0 w0 wu u1 u0 w1 np P108 C1 C2 C0 F0 hFd (by rw [hJd, hR]) eT
      Cq T0 Tl Tu D0 Dq eZ ZP enz z1 z8 hF hz FbC RHS0 c0 hR R0 R1 eR hj Rj Dj Zj Mbp Mb12 Mb38 JM wq I s26 M1le Mbm' cj c9

/-- **RISE-TRANSFER (1)** -/
theorem si_rise {a b L : ℝ} {φ : ℝ → ℝ} (hb : 0 < b) (hab : b < a) (hs : a + b < 1) (p : Pr a b φ)
    (n0 : 0.10 ≤ 1 - a) (n1 : 1 - a ≤ 0.15) (bn : b < 1 - a) (b13 : b ≤ 0.13) (L1 : 1.66 ≤ L) (t : ℝ)
    (hP : Pp a b (dens φ) t ≤ 0.72 * (1 - a)) (hq : Qp a b (dens φ) t ≤ 0.150)
    (hF : Qp a b (dens φ) t * (1 - sl b (dens φ) t) ≤ b * (2.2:ℝ) ^ (1 - a))
    (hz : 1.135 * ps_Z a b (dens φ) t / (1 - a) * exp (-(1.135 * ps_Z a b (dens φ) t / (1 - a)))
      ≤ 0.095 * exp ((b * (log (b / (L * (Qp a b (dens φ) t * (1 - sl b (dens φ) t)))) - 1)
        + Qp a b (dens φ) t * (1 - sl b (dens φ) t) / (2.2:ℝ) ^ (1 - a)) / (1 - a))) :
    (b - Qp a b (dens φ) t * (1 - sl b (dens φ) t) / (2.2:ℝ) ^ (1 - a))
        * (Pp a b (dens φ) t * Mt (dens φ) b t * (1 + (1 - sl a (dens φ) t) / (1 - sl b (dens φ) t))
          - 1.135 * ps_Z a b (dens φ) t)
      < (1 - a - 1.135 * ps_Z a b (dens φ) t) * (Qp a b (dens φ) t * (1 - sl b (dens φ) t))
        * ps_Tq a (Qp a b (dens φ) t) / (2.2:ℝ) ^ (1 - a) := by
  rcases le_or_gt (Qp a b (dens φ) t) 0.026 with cq | cq
  · exact si_rise_small hb hab hs p n0 n1 bn b13 L1 t cq hP hq hF hz
  · exact si_rise_big hb hab hs p n0 n1 bn b13 L1 t cq hP hq hF hz

end
end Smol1
