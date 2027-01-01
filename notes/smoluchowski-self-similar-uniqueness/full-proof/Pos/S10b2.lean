import Pos.S10b2b
/-! S10, EXCURSION-ENTRY §2 (PAPER.md 6893-6950): the sign of the barrier at a contact, below `q₀`. -/
open MeasureTheory Set Filter Topology Real Bio.smoluchowski_self_similar_uniqueness
namespace Smol1
noncomputable section

set_option maxHeartbeats 400000 in
/-- contact sign, `q ≥ .030` -/
lemma s10_case3 {a b n u w P q C T D Z R M : ℝ} (c : s10_Ctx a b n u w P q C T D Z R M) (hq3 : 0.030 < q)
    (hΦ : s10_B n b ≤ n * (1.14 * Z / n - 1 - log (1.14 * Z / n)) - b * log (q*(1-w)) + q*(1-w) / C) :
    (b - q*(1-w)/C) * (P * M * (1+R) - 1.14*Z) - (n - 1.14*Z) * (q*(1-w) * T / C) ≤ 0 := by
  obtain ⟨hb, hs, ha, ha', hn, n0, n1, bn, w0, P0, hP, P13, q0, q9, C1, C2, T0, D1, D0, eT', eZ', Z0, ZP, R0, R1,
    Mb, Mb0, hw9, ug, l0, F0, bF, nZ, hF, J1, R5, hJ, I2⟩ := id c
  have Iq := s10_Iq c
  have R1' : 0 < 1 + R := by linarith
  have w115 : w ≤ 0.115 := by
    have h := hw9.trans (mul_le_mul P13 (s10_qm9 hq3.le) (rpow_nonneg q0.le _) (by norm_num))
    linarith only [h]
  have F265 : 0.02655 ≤ q*(1-w) := by
    have := mul_le_mul hq3.le (show 0.885 ≤ 1 - w by linarith) (by norm_num) q0.le
    linarith only [this]
  obtain ⟨z, hz⟩ : ∃ z, z = 1.14 * Z / n := ⟨_, rfl⟩
  rw [← hz] at hΦ
  have n00 : 0 < n := by linarith
  have z0 : 0 < z := by rw [hz]; exact div_pos (mul_pos (by norm_num) Z0) n00
  have z1 : z < 1 := by
    rw [hz, div_lt_one n00]
    have hP2 := hP
    rw [s10_p, ← hn] at hP2
    linarith only [hP2, ZP, n00]
  have zZ : z * n = 1.14 * Z := by rw [hz]; field_simp
  obtain ⟨F, hFF⟩ : ∃ F, F = q*(1-w) := ⟨_, rfl⟩
  rw [← hFF] at hΦ F265 hF
  have F00 : 0 < F := by linarith
  obtain ⟨X5, YX, M0, Y0⟩ := s10_XY n0 n1 hb bn
  have C0 : 0 < C := by linarith
  -- `z e^{-z}`
  have ze : z * exp (-z) ≤ s10_Y n b / n * exp (-(s10_X n b / n)) * exp (F/(n*C) - b/n * (1 + log (1.56*F/b))) := by
    have e1 : z * exp (-z) = exp (log z - z) := by rw [sub_eq_add_neg, exp_add, exp_log z0]
    have e2 : s10_Y n b / n * exp (-(s10_X n b / n)) * exp (F/(n*C) - b/n * (1 + log (1.56*F/b)))
        = exp (log (s10_Y n b / n) - s10_X n b / n + (F/(n*C) - b/n * (1 + log (1.56*F/b)))) := by
      rw [exp_add (log (s10_Y n b / n) - s10_X n b / n), sub_eq_add_neg (log (s10_Y n b / n)), exp_add,
        exp_log (div_pos Y0 n00)]
    rw [e1, e2, exp_le_exp]
    have e3 : log (1.56*F/b) = log (1.56/b) + log F := by
      rw [← log_mul (div_pos (by norm_num) hb).ne' F00.ne']; congr 1; ring
    unfold s10_B at hΦ
    refine le_of_mul_le_mul_left ?_ n00
    have e4 : n * (log (s10_Y n b / n) - s10_X n b / n + (F/(n*C) - b/n * (1 + log (1.56*F/b))))
        = n * log (s10_Y n b / n) - s10_X n b + F/C - b * (1 + log (1.56*F/b)) := by
      field_simp
      ring
    rw [e4, e3]
    linarith only [hΦ, n00]
  have f1 : s10_Y n b / n * exp (-(s10_X n b / n)) ≤ 0.033 := by
    obtain ⟨x, hx⟩ : ∃ x, x = s10_X n b / n := ⟨_, rfl⟩
    rw [← hx]
    have x5 : 5.09 ≤ x := by rw [hx, le_div_iff₀ n00]; exact X5
    have y1 : s10_Y n b / n ≤ 1.04 * x := by
      rw [hx, ← mul_div_assoc]; exact div_le_div_of_nonneg_right YX n00.le
    have m : x * exp (-x) ≤ 5.09 * exp (-5.09) := by
      have e : x * exp (-x) = exp (-5.09) * (x * exp (-(x - 5.09))) := by
        rw [show -x = -5.09 + -(x - 5.09) by ring, exp_add]; ring
      rw [e, mul_comm 5.09]
      refine mul_le_mul_of_nonneg_left ?_ (exp_pos _).le
      have h := add_one_le_exp (x - 5.09)
      rw [exp_neg, ← div_eq_mul_inv, div_le_iff₀ (exp_pos _)]
      have := mul_le_mul_of_nonneg_left h (show (0:ℝ) ≤ 5.09 by norm_num)
      linarith only [this, x5]
    have := mul_le_mul_of_nonneg_right y1 (exp_pos (-x)).le
    linarith only [this, m, s10_ze]
  have f2 : F/(n*C) - b/n * (1 + log (1.56*F/b)) ≤ 0.02655/0.07 := by
    have b1 : b ≤ 0.10 := by linarith
    have l1 : log (F/0.02655) ≥ (F - 0.02655)/F := by
      have h := one_sub_inv_le_log_of_pos (div_pos F00 (by norm_num : (0:ℝ) < 0.02655))
      rw [inv_div] at h
      have e : 1 - 0.02655/F = (F - 0.02655)/F := by field_simp
      rw [e] at h; exact h
    have e1 : log (1.56*F/b) = log (1.56*0.02655/b) + log (F/0.02655) := by
      rw [← log_mul (div_pos (by norm_num) hb).ne' (div_pos F00 (by norm_num)).ne']
      congr 1; field_simp
    have l2 : -1 ≤ log (1.56*0.02655/b) := by
      have h1 : exp (-1) ≤ 1.56*0.02655/b := by
        have : exp (-1) ≤ 0.4 := by
          rw [exp_neg]
          have := exp_one_gt_d9
          have h := inv_anti₀ (by norm_num : (0:ℝ) < 2.5) (show 2.5 ≤ exp 1 by linarith)
          exact h.trans (by norm_num)
        refine this.trans ?_
        rw [le_div_iff₀ hb]; linarith only [b1]
      have := log_le_log (exp_pos _) h1
      rwa [log_exp] at this
    have h3 : (F - 0.02655)/C ≤ b * ((F-0.02655)/F) := by
      rw [div_le_iff₀ C0]
      have e : b * ((F-0.02655)/F) * C = (F - 0.02655) * (b*C/F) := by ring
      rw [e]
      have : 1 ≤ b*C/F := by rw [le_div_iff₀ F00, one_mul]; exact hF
      exact le_mul_of_one_le_right (by linarith) this
    have h4 := mul_le_mul_of_nonneg_left l1 hb.le
    have h5 : F/C - b * (1 + log (1.56*F/b)) ≤ 0.02655 := by
      have e : (F - 0.02655)/C = F/C - 0.02655/C := by ring
      have h6 : 0.02655/C ≤ 0.02655 := div_le_self (by norm_num) (by linarith)
      have h7 := mul_nonneg hb.le (show 0 ≤ 1 + log (1.56*0.02655/b) by linarith)
      rw [e1]
      linarith only [h3, h4, h6, h7, e]
    have e : F/(n*C) - b/n * (1 + log (1.56*F/b)) = (F/C - b * (1 + log (1.56*F/b)))/n := by
      field_simp
    rw [e]
    exact (div_le_div_of_nonneg_right h5 n00.le).trans (div_le_div_of_nonneg_left (by norm_num) (by norm_num) n0)
  have z52 : z < 0.052 := by
    by_contra c
    have c' := not_lt.1 c
    have e2 : exp (0.02655/0.07) ≤ 1.47 := by
      have h := Real.exp_bound' (x := 0.02655/0.07) (by norm_num) (by norm_num) (n := 3) (by norm_num)
      norm_num [Finset.sum_range_succ, Nat.factorial] at h ⊢
      linarith only [h]
    have k1 := (ze.trans (mul_le_mul f1 (exp_le_exp.2 f2) (exp_pos _).le (by norm_num))).trans
      (mul_le_mul_of_nonneg_left e2 (by norm_num))
    -- `z e^{-z}` increases on `[0,1]`
    have mono : 0.052 * exp (-0.052) ≤ z * exp (-z) := by
      have e : 0.052 * exp (-0.052) = exp (-z) * (0.052 * exp (z - 0.052)) := by
        rw [show (-0.052:ℝ) = -z + (z - 0.052) by ring, exp_add]; ring
      rw [e, mul_comm z]
      refine mul_le_mul_of_nonneg_left ?_ (exp_pos _).le
      have h := abs_exp_sub_one_sub_id_le (x := z - 0.052) (by rw [abs_of_nonneg (by linarith)]; linarith)
      have h2 := (abs_le.1 h).2
      have h3 := mul_nonneg (show 0 ≤ z - 0.052 by linarith)
        (show 0 ≤ 1 - 0.052 - 0.052*(z - 0.052) by linarith)
      linarith only [h2, h3]
    have e3 : 0.9 ≤ exp (-0.052) := by
      have := add_one_le_exp (-0.052:ℝ); linarith
    have e4 : 0.949 ≤ exp (-0.052) := by
      have := add_one_le_exp (-0.052:ℝ); norm_num at this ⊢; linarith
    linarith only [k1, mono, e4]
  have Dq : D ≤ 3*q := by
    have h1 : T ≤ q/0.947 := by
      rw [eT']; exact div_le_div_of_nonneg_left q0.le (by norm_num) (by linarith)
    rw [le_div_iff₀ (by norm_num)] at h1
    linarith only [D1, h1, q0]
  have zn : 1.14 * Z ≤ 0.052 * n := by
    rw [← zZ]; exact mul_le_mul_of_nonneg_right z52.le n00.le
  have JZ : P * M * (1+R) - 1.14*Z ≤ n * (7*q^2) := by
    rcases le_or_gt R (3*q) with hR3 | hR3
    · have uD : 1 - 3*q ≤ u - D*w := by
        have h1 := mul_le_mul_of_nonneg_right hR3 l0.le
        have h2 := mul_le_mul_of_nonneg_right Dq w0.le
        linarith only [h1, h2, ug]
      have Z1 := mul_le_mul_of_nonneg_left uD P0.le
      rw [← eZ'] at Z1
      have h1 : P * M * (1+R) - 1.14*Z ≤ P * (2.161 * (3*q - 0.05)) := by
        have J2 := J1.trans (mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left (show 1+R ≤ 1+3*q by linarith) (by norm_num : (0:ℝ) ≤ 1.021)) P0.le)
        have e : P * (2.161 * (3*q - 0.05)) - (P * (1.021*(1+3*q)) - 1.14 * (P*(1-3*q))) = P * 0.01095 := by ring
        linarith only [J2, Z1, e, P0]
      have P1 : P * 0.76722 ≤ 0.052 * n := by
        have h673 : 0.673 ≤ 1 - 3*q := by linarith
        have := mul_le_mul_of_nonneg_left h673 P0.le
        linarith only [this, Z1, zn]
      have q7 : 0.147 * (3*q - 0.05) ≤ 7*q^2 := by nlinarith only [sq_nonneg (q - 0.0315)]
      have h2 := mul_le_mul_of_nonneg_right P1 (show 0 ≤ 2.161 * (3*q - 0.05) by linarith)
      have h3 := mul_le_mul_of_nonneg_left q7 n00.le
      have h4 := mul_nonneg n00.le (show 0 ≤ 3*q - 0.05 by linarith)
      linarith only [h1, h2, h3, h4]
    · obtain ⟨s, hs'⟩ : ∃ s, s = √(R/(3*q)) := ⟨_, rfl⟩
      have q3 : 0 < 3*q := by linarith
      have s1 : 1 ≤ s := by
        rw [hs', one_le_sqrt, le_div_iff₀ q3]; linarith
      have s2 : s^2 = R/(3*q) := by rw [hs']; exact sq_sqrt (div_nonneg R0 q3.le)
      have eR : R = 3*q * s^2 := by rw [s2]; field_simp
      have sp : 0 < s := by linarith
      have s3 : 3*q*s ≤ 1 := by
        have h1 : 3*q*s^2 ≤ 1 := by rw [← eR]; exact R1
        have h2 := mul_le_mul_of_nonneg_left (show s ≤ s^2 by nlinarith only [s1]) q3.le
        linarith only [h1, h2]
      have xI : s * (3*q/(1+3*q)) ≤ R/(1+R) := by
        rw [← mul_div_assoc, div_le_div_iff₀ (by linarith) R1', eR]
        have h := mul_nonneg (mul_nonneg sp.le q3.le)
          (mul_nonneg (show 0 ≤ s - 1 by linarith) (show 0 ≤ 1 - 3*q*s by linarith))
        linarith only [h]
      have LP : P ≤ (0.443/s)^9 := by
        refine Iq _ (s * (3*q/(1+3*q))) (by positivity) xI (by positivity) ?_ ?_
        · have e : q / (s * (3*q/(1+3*q))) = ((1+3*q)/3)/s := by
            have := q0.ne'
            have := sp.ne'
            have : 1 + 3*q ≠ 0 := by linarith
            field_simp
          rw [e]
          exact div_le_div_of_nonneg_right (by linarith) sp.le
        · rw [div_le_one sp]; linarith
      have DR : D ≤ R := by linarith
      have uD : 1 - R ≤ u - D*w := by
        have := mul_nonneg (show 0 ≤ R - D by linarith) w0.le
        linarith only [this, ug]
      have Z1 := mul_le_mul_of_nonneg_left uD P0.le
      rw [← eZ'] at Z1
      have h1 : P * M * (1+R) - 1.14*Z ≤ P * (2.161 * R) := by
        have e : P * (2.161 * R) - (P * (1.021*(1+R)) - 1.14 * (P*(1-R))) = P * 0.119 := by ring
        linarith only [J1, Z1, e, P0]
      have Ps : P * s^2 ≤ 0.00066 := by
        have h2 := mul_le_mul_of_nonneg_right LP (sq_nonneg s)
        have e : (0.443/s)^9 * s^2 = 0.443^9 / s^7 := by
          rw [div_pow]; field_simp
        rw [e] at h2
        exact h2.trans ((div_le_self (by positivity) (one_le_pow₀ s1)).trans (by norm_num))
      have h3 : P * (2.161 * R) = (P * s^2) * (2.161 * (3*q)) := by rw [eR]; ring
      have h4 := mul_le_mul_of_nonneg_right Ps (show 0 ≤ 2.161 * (3*q) by linarith)
      have h5 : 0.00066 * (2.161 * (3*q)) ≤ 0.07 * (7*q^2) := by
        have := mul_le_mul_of_nonneg_left hq3.le q0.le
        linarith only [this, q0]
      have h6 := mul_le_mul_of_nonneg_right n0 (show 0 ≤ 7*q^2 by positivity)
      linarith only [h1, h3, h4, h5, h6]
  have pos : (b - q*(1-w)/C) * (P * M * (1+R) - 1.14*Z) ≤ 0.1 * (n * (7*q^2)) :=
    mul_le_mul (by have := div_nonneg F0 C0.le; linarith) JZ (by linarith) (by norm_num)
  have neg : (0.948*n) * (0.885 * q^2 / 1.1729) ≤ (n - 1.14*Z) * (q*(1-w) * T / C) := by
    refine mul_le_mul (by linarith only [zn]) ?_ (div_nonneg (mul_nonneg (by norm_num) (sq_nonneg _)) (by norm_num)) nZ
    have e : q*(1-w) * T / C = q^2 * (1-w) / (C * (C-q)) := by
      rw [eT']; simp only [div_eq_mul_inv, mul_inv]; ring
    rw [e]
    have den : 0 < C * (C-q) := mul_pos C0 (by linarith)
    have h1 : C * (C-q) ≤ 1.1729 := by
      have := mul_le_mul C2 (show C - q ≤ 1.083 by linarith) (by linarith) (by norm_num : (0:ℝ) ≤ 1.083)
      linarith only [this]
    have h2 : 0.885 * q^2 ≤ q^2 * (1-w) := by
      have := mul_le_mul_of_nonneg_left (show 0.885 ≤ 1-w by linarith) (sq_nonneg q)
      linarith only [this]
    exact div_le_div₀ (mul_nonneg (sq_nonneg _) l0.le) h2 den h1
  have := mul_nonneg n00.le (sq_nonneg q)
  have e1 : (0.948*n) * (0.885 * q^2 / 1.1729) = (0.948*0.885/1.1729) * (n * q^2) := by ring
  have h7 := mul_le_mul_of_nonneg_right (show (0.7:ℝ) ≤ 0.948*0.885/1.1729 by norm_num) this
  linarith only [pos, neg, e1, h7]



set_option maxHeartbeats 400000 in
/-- at a point with `Φ ≥ B`, below `q₀` and with `F ≤ bC`, the barrier function does not increase -/
lemma s10_der {a b : ℝ} {φ : ℝ → ℝ} (hb : 0 < b) (hab : b < a) (hs : a + b < 1) (p : Pr a b φ)
    (ha : 0.90 ≤ a) (ha' : a ≤ 0.93) (t : ℝ) (hP : Pp a b (dens φ) t ≤ (1-a)/1.30)
    (hq : Qp a b (dens φ) t ≤ b * (2.2:ℝ)^(1-a) / (a+b))
    (hF : Qp a b (dens φ) t * (1 - sl b (dens φ) t) ≤ b * (2.2:ℝ)^(1-a))
    (hΦ : let F := Qp a b (dens φ) t * (1 - sl b (dens φ) t); let z := 1.14 * ps_Z a b (dens φ) t / (1-a)
      s10_B (1-a) b ≤ (1-a) * (z - 1 - log z) - b * log F + F / (2.2:ℝ)^(1-a)) :
    ∃ d ≤ 0, HasDerivAt (fun x => (1-a) * (1.14 * ps_Z a b (dens φ) x / (1-a) - 1
        - log (1.14 * ps_Z a b (dens φ) x / (1-a))) - b * log (Qp a b (dens φ) x * (1 - sl b (dens φ) x))
        + Qp a b (dens φ) x * (1 - sl b (dens φ) x) / (2.2:ℝ)^(1-a)) d t := by
  have H := adm hb hab hs p t
  have a0 : 0 < a := hb.trans hab
  obtain ⟨C1, C2⟩ := s10_C2 (n := 1-a) (by linarith) (by linarith)
  obtain ⟨T0, eT, T9, D1, D2, q9⟩ := s10_low1 hb hab hs p ha ha' t hq
  have Mb := s10_Mb hb hab hs p ha ha' t hP q9
  have Mb0 := ps_Mj_pos hb hab hs p t (j := b) (by linarith) (by linarith)
  have w0 : 0 < sl b (dens φ) t := H.w0
  have wu : sl b (dens φ) t ≤ sl a (dens φ) t := H.wu
  have u1 : sl a (dens φ) t < 1 := H.u1
  have P0 : 0 < Pp a b (dens φ) t := H.P0
  have q0 : 0 < Qp a b (dens φ) t := H.Q0
  have P13 : Pp a b (dens φ) t ≤ 1/13 := by rw [s10_p] at hP; linarith
  obtain ⟨R0, R1, _⟩ := ps_R hb hab hs p t
  have I1 := H.I1
  have I2 := H.I2
  have M1le := ps_M1_le hb hab hs p t
  have M10 := H.M0
  have hw9 := s10_wle9 hb hab hs p ha t (by linarith)
  -- `Z`
  have eZ : ps_Z a b (dens φ) t = Pp a b (dens φ) t * (sl a (dens φ) t
      - (1.35 + 0.60 * ps_Tq a (Qp a b (dens φ) t)) * ps_Tq a (Qp a b (dens φ) t) * sl b (dens φ) t) := rfl
  obtain ⟨n, hn⟩ : ∃ n, n = 1 - a := ⟨_, rfl⟩
  obtain ⟨u, hu⟩ : ∃ u, u = sl a (dens φ) t := ⟨_, rfl⟩
  obtain ⟨w, hw⟩ : ∃ w, w = sl b (dens φ) t := ⟨_, rfl⟩
  obtain ⟨P, hPP⟩ : ∃ P, P = Pp a b (dens φ) t := ⟨_, rfl⟩
  obtain ⟨q, hqq⟩ : ∃ q, q = Qp a b (dens φ) t := ⟨_, rfl⟩
  obtain ⟨C, hC⟩ : ∃ C, C = (2.2:ℝ)^(1-a) := ⟨_, rfl⟩
  obtain ⟨T, hT⟩ : ∃ T, T = ps_Tq a (Qp a b (dens φ) t) := ⟨_, rfl⟩
  obtain ⟨D, hD⟩ : ∃ D, D = (1.35 + 0.60 * T) * T := ⟨_, rfl⟩
  obtain ⟨Z, hZ⟩ : ∃ Z, Z = ps_Z a b (dens φ) t := ⟨_, rfl⟩
  have eZ' : Z = P * (u - D * w) := by rw [hZ, eZ, hD, hT, hu, hw, hPP]
  have n0 : 0.07 ≤ n := by linarith
  have n1 : n ≤ 0.10 := by linarith
  have en : a = 1 - n := by linarith
  have bn : b < n := by linarith
  rw [← hw] at w0 wu hw9
  rw [← hu] at wu u1
  rw [← hPP] at P0 P13 hw9 hP
  rw [← hqq] at q0 q9 hw9
  rw [← hC] at C1 C2
  rw [← hT] at T0 T9 D1 D2
  rw [← hD] at D1 D2
  have eT' : T = q / (C - q) := by rw [hT, hqq, hC]; exact eT
  have D0 : 0 ≤ D := by rw [hD]; exact mul_nonneg (by linarith) T0
  have Z0 : 0 < Z := by
    rw [eZ']
    have := mul_le_mul_of_nonneg_right D2 w0.le
    exact mul_pos P0 (by linarith)
  have ZP : Z ≤ P := by
    rw [eZ']
    have := mul_nonneg D0 w0.le
    calc P * (u - D*w) ≤ P * 1 := mul_le_mul_of_nonneg_left (by linarith) P0.le
      _ = P := mul_one P
  have cZn : 1.14 * Z ≤ 1 - a := by
    have : P ≤ (1-a)/1.30 := hP
    rw [s10_p] at this
    linarith only [this, ZP, ha', n1]
  have FE := (ps_FE5 (c := 1.14) hb hab hs p t (by linarith) (by linarith) (by linarith) (by rw [← hPP]; linarith)
    (by norm_num) (by rw [← hZ]; exact Z0) (by rw [← hZ]; exact cZn)).1
  obtain ⟨d, hd, le⟩ := FE
  refine ⟨d, le.trans ?_, hd⟩
  simp only []
  rw [← hZ, ← hT, ← hu, ← hw, ← hPP, ← hqq, ← hC, ← hn]
  rw [← hZ, ← hw, ← hqq, ← hC, ← hn] at hΦ
  rw [← hqq, ← hw, ← hC] at hF
  obtain ⟨R, hR⟩ : ∃ R, R = (1-u)/(1-w) := ⟨_, rfl⟩
  obtain ⟨M, hM⟩ : ∃ M, M = Mt (dens φ) b t := ⟨_, rfl⟩
  have l0 : 0 < 1 - w := by linarith
  have eg : 1 - u = R * (1-w) := by rw [hR]; field_simp
  rw [← hu, ← hw, ← hR] at R0 R1
  rw [← hM] at Mb Mb0
  rw [← hR, ← hM]
  have F0 : 0 ≤ q * (1-w) := (mul_pos q0 l0).le
  have bF : 0 ≤ b - q*(1-w)/C := by
    rw [sub_nonneg, div_le_iff₀ (by linarith)]; exact hF
  have FTC : 0 ≤ q*(1-w) * T / C := div_nonneg (mul_nonneg F0 T0) (by linarith)
  have nZ : 0 ≤ n - 1.14 * Z := by linarith
  have goal_eq : -(n - 1.14*Z) * (q*(1-w)) * T / C + (b - q*(1-w)/C) * (P * M * (1+R) - 1.14*Z)
      = (b - q*(1-w)/C) * (P * M * (1+R) - 1.14*Z) - (n - 1.14*Z) * (q*(1-w) * T / C) := by ring
  rw [goal_eq]
  rcases le_or_gt (P * M * (1+R)) (1.14*Z) with hJ | hJ
  · have h1 := mul_nonpos_of_nonneg_of_nonpos bF (sub_nonpos.2 hJ)
    have h2 := mul_nonneg nZ FTC
    linarith only [h1, h2]
  have ug : u = 1 - R*(1-w) := by linarith
  have eg2 : 2 - u - w = (1-w)*(1+R) := by rw [ug]; ring
  have R1' : 0 < 1 + R := by linarith
  -- `R ≤ .05` is impossible when `J > cZ`
  have R5 : 0.05 < R := by
    by_contra c
    have c' := not_lt.1 c
    have M1 : Mt (dens φ) 1 t ≤ 1.15 := by
      refine M1le.trans ?_
      show 1 + Pp a b (dens φ) t * Mt (dens φ) b t + (Pp a b (dens φ) t * Mt (dens φ) b t + 2 * sl b (dens φ) t - 1)
        * ((1 - sl a (dens φ) t) / (1 - sl b (dens φ) t)) ≤ 1.15
      rw [← hPP, ← hM, ← hu, ← hw, ← hR]
      have PM := mul_le_mul P13 Mb Mb0.le (by norm_num)
      have PM0 := mul_nonneg P0.le Mb0.le
      have k := mul_le_mul_of_nonneg_right (show P*M + 2*w - 1 ≤ 1.0786 by linarith only [PM, l0]) R0
      linarith only [k, c', PM]
    have Mn : Mt (dens φ) 1 t ^ (1-a) ≤ 1.015 := by
      refine (rpow_le_rpow M10.le M1 (by linarith)).trans ?_
      refine (rpow_le_rpow_of_exponent_le (by norm_num) (show 1-a ≤ 0.10 by linarith)).trans ?_
      have h : ((1.15:ℝ)^(0.10:ℝ))^(10:ℕ) ≤ (1.015:ℝ)^(10:ℕ) := by
        rw [← rpow_natCast ((1.15:ℝ)^(0.10:ℝ)), ← rpow_mul (by norm_num),
          show (0.10:ℝ) * ((10:ℕ):ℝ) = ((1:ℕ):ℝ) by norm_num, rpow_natCast]
        norm_num
      exact le_of_pow_le_pow_left₀ (by norm_num) (by norm_num) h
    rw [← hqq, ← hu, ← hw] at I1
    have I1' := I1.trans (mul_le_mul_of_nonneg_right Mn (by linarith))
    rw [eg2, eg] at I1'
    have k : q * (1+R) ≤ 1.015 * R := le_of_mul_le_mul_right (by linear_combination I1') l0
    have q05 : q ≤ 0.05 := by
      have h : q * (1+R) ≤ 0.05 * (1+R) := by linarith only [k, c']
      exact le_of_mul_le_mul_right h R1'
    have q89 := s10_q89 (y := 0.070) q0 q05 (by norm_num) (by norm_num)
    have Dw : D * w ≤ 0.008 := by
      have h1 := mul_le_mul D1 (hw9.trans (mul_le_mul_of_nonneg_right P13 (rpow_nonneg q0.le _))) w0.le
        (mul_nonneg (by norm_num) T0)
      have h2 : T * q^(-(1/9:ℝ)) ≤ 0.070 / 1.006 := by
        rw [eT', div_mul_eq_mul_div, div_le_div_iff₀ (by linarith) (by norm_num)]
        have := mul_le_mul_of_nonneg_left (show 1.006 ≤ C - q by linarith) (show (0:ℝ) ≤ 0.070 by norm_num)
        linarith only [this, q89]
      linarith only [h1, h2]
    have uD : 0.942 ≤ u - D*w := by
      have := mul_le_mul c' (show 1 - w ≤ 1 by linarith) l0.le (by norm_num)
      linarith only [this, ug, Dw]
    have J1 := mul_le_mul (mul_le_mul_of_nonneg_left Mb P0.le) (show 1 + R ≤ 1.05 by linarith) R1'.le
      (mul_nonneg P0.le (by norm_num))
    have Z1 := mul_le_mul_of_nonneg_left uD P0.le
    rw [← eZ'] at Z1
    linarith only [hJ, J1, Z1, P0]
  have J1 : P * M * (1+R) ≤ P * (1.021 * (1+R)) := by
    have := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left Mb P0.le) R1'.le
    linarith only [this]
  -- the bound `I ≤ q / P^r`
  have I2' : R/(1+R) ≤ q * (1/((1+R)*P))^((1-a)/(1-b)) := by
    rw [← hu, ← hw, ← hPP, ← hqq, eg2, eg] at I2
    have e1 : R * (1-w) / ((1-w)*(1+R)) = R/(1+R) := by field_simp
    have e2 : (1-w) / ((1-w)*(1+R)) / P = 1/((1+R)*P) := by field_simp
    rwa [e1, e2] at I2
  have ctx : s10_Ctx a b n u w P q C T D Z R M := by
    refine ⟨hb, hs, ha, ha', hn, n0, n1, bn, w0, P0, hP, P13, q0, q9, C1, C2, T0, D1, D0, eT', eZ', Z0, ZP, R0, R1,
      Mb, Mb0, hw9, ug, l0, F0, bF, nZ, hF, J1, R5, hJ, I2'⟩
  rcases le_or_gt q 0.030 with hq3 | hq3
  · exact s10_case2 ctx hq3
  · exact s10_case3 ctx hq3 hΦ

end
end Smol1
