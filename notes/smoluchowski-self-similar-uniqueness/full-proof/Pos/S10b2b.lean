import Pos.S10b2a
/-! S10, EXCURSION-ENTRY §2: the bounds for `X`, `Y`, and the contact sign for `q ≤ .030`. -/
open MeasureTheory Set Filter Topology Real Bio.smoluchowski_self_similar_uniqueness
namespace Smol1
noncomputable section

lemma s10_ze : 1.04 * 5.09 * exp (-5.09) ≤ 0.033 := by
  have h : (161:ℝ) ≤ exp 5.09 := by
    have e : exp 5.09 = exp 1 ^ 5 * exp 0.09 := by
      rw [← exp_nat_mul, ← exp_add]; norm_num
    have e1 := exp_one_gt_d9
    have h5 : (148.4:ℝ) ≤ exp 1 ^ 5 := le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num) e1.le 5)
    have h9 := add_one_le_exp (0.09:ℝ)
    rw [e]
    calc (161:ℝ) ≤ 148.4 * (0.09+1) := by norm_num
      _ ≤ exp 1 ^ 5 * exp 0.09 := mul_le_mul h5 h9 (by norm_num) (pow_nonneg (exp_pos 1).le 5)
  rw [exp_neg, ← div_eq_mul_inv, div_le_iff₀ (exp_pos _)]
  calc (1.04 * 5.09 : ℝ) ≤ 0.033 * 161 := by norm_num
    _ ≤ 0.033 * exp 5.09 := mul_le_mul_of_nonneg_left h (by norm_num)

/-- the lower bounds for `X` and the upper bound for `Y` -/
lemma s10_XY {n b : ℝ} (n0 : 0.07 ≤ n) (n1 : n ≤ 0.10) (b0 : 0 < b) (bn : b < n) :
    5.09*n ≤ s10_X n b ∧ s10_Y n b ≤ 1.04 * s10_X n b ∧ 0.479 ≤ s10_M n b ∧ 0 < s10_Y n b := by
  have M0 : 0.479 ≤ s10_M n b := by unfold s10_M; linarith
  have b1 : b ≤ 0.10 := by linarith
  have Xn : (1+n)*(0.554-0.75*n) - 0.17*n ≤ s10_X n b := by
    unfold s10_X s10_M
    have e : (1+b) * (0.479 + 1.89*(0.10-b) - 1.14*(0.10-n)) - 0.17*b - ((1+n)*(0.554-0.75*n) - 0.17*n)
        = (n-b) * (1.506 + 1.89*b + 0.75*n) := by ring
    have h := mul_nonneg (sub_nonneg.2 bn.le) (show 0 ≤ 1.506 + 1.89*b + 0.75*n by linarith only [b0, n0])
    rw [← e] at h
    exact sub_nonneg.1 h
  have X5 : 5.09*n ≤ (1+n)*(0.554-0.75*n) - 0.17*n := by
    nlinarith only [mul_nonneg (show 0 ≤ 0.10 - n by linarith) (show 0 ≤ n by linarith), n1, n0]
  have MX : s10_M n b ≤ s10_X n b := by
    unfold s10_X
    have := mul_nonneg b0.le (show 0 ≤ s10_M n b - 0.17 by linarith)
    linarith only [this]
  refine ⟨X5.trans Xn, ?_, M0, mul_pos (by linarith) (by linarith)⟩
  unfold s10_Y
  have := mul_le_mul_of_nonneg_right (show 1+0.36*b ≤ 1.04 by linarith) (show 0 ≤ s10_M n b by linarith)
  linarith only [this, MX]

set_option maxHeartbeats 400000 in
/-- contact sign, `q ≤ .030` -/
lemma s10_case2 {a b n u w P q C T D Z R M : ℝ} (c : s10_Ctx a b n u w P q C T D Z R M) (hq3 : q ≤ 0.030) :
    (b - q*(1-w)/C) * (P * M * (1+R) - 1.14*Z) - (n - 1.14*Z) * (q*(1-w) * T / C) ≤ 0 := by
  obtain ⟨hb, hs, ha, ha', hn, n0, n1, bn, w0, P0, hP, P13, q0, q9, C1, C2, T0, D1, D0, eT', eZ', Z0, ZP, R0, R1,
    Mb, Mb0, hw9, ug, l0, F0, bF, nZ, hF, J1, R5, hJ, I2⟩ := id c
  have Iq := s10_Iq c
  have R1' : 0 < 1 + R := by linarith
  obtain ⟨s, hs'⟩ : ∃ s, s = √(R/0.05) := ⟨_, rfl⟩
  have s1 : 1 ≤ s := by
    rw [hs', one_le_sqrt, le_div_iff₀ (by norm_num)]; linarith
  have s2 : s^2 = R/0.05 := by rw [hs']; exact sq_sqrt (div_nonneg R0 (by norm_num))
  have eR : R = 0.05 * s^2 := by rw [s2]; ring
  have s20 : s ≤ 20 := by
    have h1 : s^2 ≤ 20 := by
      rw [s2, div_le_iff₀ (by norm_num : (0:ℝ) < 0.05)]
      calc R ≤ 1 := R1
        _ = 20 * 0.05 := by norm_num
    exact (le_self_pow₀ s1 two_ne_zero).trans h1
  have sp : 0 < s := by linarith
  obtain ⟨v, hv⟩ : ∃ v, v = q/0.030 := ⟨_, rfl⟩
  have v0 : 0 < v := by rw [hv]; exact div_pos q0 (by norm_num)
  have v1 : v ≤ 1 := by rw [hv, div_le_one (by norm_num)]; exact hq3
  have eq' : q = 0.030 * v := by rw [hv]; ring
  have xI : s * (0.05/1.05) ≤ R/(1+R) := by
    rw [le_div_iff₀ R1']
    have k : s * (1 + 0.05*s^2) ≤ 1.05 * s^2 := by
      have := mul_nonneg sp.le (mul_nonneg (show 0 ≤ s - 1 by linarith) (show 0 ≤ 20 - s by linarith))
      linarith only [this]
    rw [eR]; linear_combination (0.05/1.05) * k
  have LP : P ≤ (0.63 * v / s)^9 := by
    refine Iq _ (s * (0.05/1.05)) (by positivity) xI (by positivity) (le_of_eq ?_) ?_
    · rw [eq']; field_simp; ring
    · rw [div_le_one sp]; linarith
  have e9 : (0.63 * v / s)^9 = 0.63^9 * v^9 / s^9 := by rw [div_pow, mul_pow]
  rw [e9] at LP
  have s9 : 0 < s^9 := pow_pos sp 9
  have v9 : v^9 ≤ v := by simpa using pow_le_pow_of_le_one v0.le v1 (show 1 ≤ 9 by norm_num)
  have LP1 : P ≤ 0.015635 * v^9 := by
    refine LP.trans ?_
    have h1 : 0.63^9 * v^9 / s^9 ≤ 0.63^9 * v^9 :=
      div_le_self (by positivity) (one_le_pow₀ s1)
    exact h1.trans (mul_le_mul_of_nonneg_right (by norm_num) (pow_nonneg v0.le 9))
  have w28 : w ≤ 0.028 := by
    have q89 := s10_q89 (y := 0.0444) q0 hq3 (by norm_num) (by norm_num)
    have h1 := hw9.trans (mul_le_mul_of_nonneg_right (LP1.trans (mul_le_mul_of_nonneg_left v9 (by norm_num)))
      (rpow_nonneg q0.le _))
    have e : 0.015635 * v * q^(-(1/9:ℝ)) = 0.015635/0.030 * (q * q^(-(1/9:ℝ))) := by rw [hv]; ring
    rw [e] at h1
    linarith only [h1, q89]
  have zP : 1.14 * Z ≤ 0.256 * n := by
    have v91 : v^9 ≤ 1 := pow_le_one₀ v0.le v1
    linarith only [ZP, LP1, v91, n0]
  have T3 : T ≤ 0.030 / 1.026 := by
    rw [eT', div_le_div_iff₀ (by linarith) (by norm_num)]; linarith only [hq3, C1]
  have DR : D ≤ R := by linarith only [D1, T3, R5]
  have uD : 1 - R ≤ u - D*w := by
    have := mul_nonneg (show 0 ≤ R - D by linarith) w0.le
    linarith only [this, ug]
  have Z1 := mul_le_mul_of_nonneg_left uD P0.le
  rw [← eZ'] at Z1
  have JZ : P * M * (1+R) - 1.14*Z ≤ 0.000171 * v^9 := by
    have h1 : P * M * (1+R) - 1.14*Z ≤ P * (2.161 * (0.05*(s^2-1))) := by
      have : P * (1.021*(1+R)) - 1.14 * (P*(1-R)) ≤ P * (2.161 * (0.05*(s^2-1))) := by
        have e : P * (2.161 * (0.05*(s^2-1))) - (P * (1.021*(1+R)) - 1.14 * (P*(1-R))) = P * 0.01095 := by
          rw [eR]; ring
        linarith only [e, P0]
      linarith only [this, J1, Z1]
    have s21 : 0 ≤ s^2 - 1 := by nlinarith only [s1]
    have h2 := mul_le_mul_of_nonneg_right LP (show 0 ≤ 2.161 * (0.05*(s^2-1)) by positivity)
    have h3 : 0.63^9 * v^9 / s^9 * (2.161 * (0.05*(s^2-1))) ≤ 0.000171 * v^9 := by
      have k : (s^2-1)/s^9 ≤ 0.1 := by
        rw [div_le_iff₀ s9]; have := s10_s9 s1; linarith only [this]
      have e : 0.63^9 * v^9 / s^9 * (2.161 * (0.05*(s^2-1))) = (0.63^9 * 2.161 * 0.05) * v^9 * ((s^2-1)/s^9) := by
        ring
      rw [e]
      refine (mul_le_mul_of_nonneg_left k (by positivity)).trans ?_
      have e2 : (0.63^9 * 2.161 * 0.05) * v^9 * 0.1 = (0.63^9 * 2.161 * 0.005) * v^9 := by ring
      rw [e2]
      exact mul_le_mul_of_nonneg_right (by norm_num) (pow_nonneg v0.le 9)
    exact h1.trans (h2.trans h3)
  have pos : (b - q*(1-w)/C) * (P * M * (1+R) - 1.14*Z) ≤ 0.1 * (0.000171 * v^9) :=
    mul_le_mul (by have := div_nonneg F0 (show 0 ≤ C by linarith); linarith) JZ (by linarith) (by norm_num)
  have neg : (0.744*0.07) * (0.972 * q^2 / 1.1729) ≤ (n - 1.14*Z) * (q*(1-w) * T / C) := by
    refine mul_le_mul (by linarith only [zP, n0]) ?_ (div_nonneg (mul_nonneg (by norm_num) (sq_nonneg _)) (by norm_num)) nZ
    have e : q*(1-w) * T / C = q^2 * (1-w) / (C * (C-q)) := by
      rw [eT', mul_div_assoc', div_div, mul_comm (C-q) C]
      congr 1
      ring
    rw [e]
    have den : 0 < C * (C-q) := mul_pos (by linarith) (by linarith)
    have h1 : C * (C-q) ≤ 1.1729 := by
      have := mul_le_mul C2 (show C - q ≤ 1.083 by linarith) (by linarith) (by norm_num : (0:ℝ) ≤ 1.083)
      linarith only [this]
    have h2 : 0.972 * q^2 ≤ q^2 * (1-w) := by
      have := mul_le_mul_of_nonneg_left (show 0.972 ≤ 1-w by linarith) (sq_nonneg q)
      linarith only [this]
    exact div_le_div₀ (mul_nonneg (sq_nonneg _) l0.le) h2 den h1
  have v29 : v^9 ≤ v^2 := pow_le_pow_of_le_one v0.le v1 (by norm_num)
  have eq2 : q^2 = 0.0009 * v^2 := by rw [eq']; ring
  have d9 : ∀ x : ℝ, x/1.1729 = x*(10000/11729) := fun x => by ring
  rw [eq2, d9] at neg
  linarith only [pos, neg, v29, sq_nonneg v]

end
end Smol1
