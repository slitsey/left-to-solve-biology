import Pos.S10b1
/-! S10, EXCURSION-ENTRY §2 (PAPER.md 6893-6950): elementary helpers and the data at a contact point. -/
open MeasureTheory Set Filter Topology Real Bio.smoluchowski_self_similar_uniqueness
namespace Smol1
noncomputable section

/-- the barrier level -/
def s10_B (n b : ℝ) : ℝ := s10_X n b - n - n * log (s10_Y n b / n) + 0.012*n + b*(1 + log (1.56/b))

lemma s10_rpow_le {q x y : ℝ} (q0 : 0 ≤ q) (qx : q ≤ x) (y0 : 0 ≤ y) (m k : ℕ) (k0 : k ≠ 0)
    (e : (m:ℝ)/k * k = m) (h : x^m ≤ y^k) : q^((m:ℝ)/k) ≤ y := by
  refine le_of_pow_le_pow_left₀ k0 y0 ?_
  rw [← rpow_natCast (q^((m:ℝ)/k)) k, ← rpow_mul q0, e, rpow_natCast]
  exact (pow_le_pow_left₀ q0 qx m).trans h

lemma s10_qm9 {q : ℝ} (q0 : 0.030 ≤ q) : q^(-(1/9:ℝ)) ≤ 1.48 := by
  refine (rpow_le_rpow_of_nonpos (by norm_num) q0 (by norm_num)).trans ?_
  refine le_of_pow_le_pow_left₀ (n := 9) (by norm_num) (by norm_num) ?_
  rw [← rpow_natCast ((0.030:ℝ)^(-(1/9:ℝ))) 9, ← rpow_mul (by norm_num),
    show (-(1/9:ℝ)) * ((9:ℕ):ℝ) = -1 by norm_num, rpow_neg_one]
  norm_num

/-- `q q^{-1/9} = q^{8/9}` bounded -/
lemma s10_q89 {q x y : ℝ} (q0 : 0 < q) (qx : q ≤ x) (y0 : 0 ≤ y) (h : x^8 ≤ y^9) : q * q^(-(1/9:ℝ)) ≤ y := by
  have e : q * q^(-(1/9:ℝ)) = q^(((8:ℕ):ℝ)/((9:ℕ):ℝ)) := by
    conv_lhs => lhs; rw [← rpow_one q]
    rw [← rpow_add q0]; norm_num
  rw [e]
  exact s10_rpow_le q0.le qx y0 8 9 (by norm_num) (by norm_num) h

lemma s10_tan9 {s c : ℝ} (s0 : 0 ≤ s) (c0 : 0 < c) : c^9 + 9*c^8*(s-c) ≤ s^9 := by
  have h := one_add_mul_le_pow (a := s/c - 1) (by have := div_nonneg s0 c0.le; linarith) 9
  rw [show (1:ℝ) + (s/c-1) = s/c by ring, div_pow, le_div_iff₀ (pow_pos c0 9)] at h
  have e : (1 + ((9:ℕ):ℝ) * (s/c - 1)) * c^9 = c^9 + 9*c^8*(s-c) := by
    have := c0.ne'
    push_cast; field_simp
  rwa [e] at h

/-- `max (h-1) h^{-4.5} < .10`, with `s = √h` -/
lemma s10_s9 {s : ℝ} (s1 : 1 ≤ s) : 10*(s^2-1) ≤ s^9 := by
  have s0 : 0 ≤ s := by linarith
  rcases le_total s 1.25 with h | h
  · have t := s10_tan9 s0 (show (0:ℝ) < 1.12 by norm_num)
    norm_num at t
    nlinarith only [t, mul_nonneg (show 0 ≤ s-1 by linarith) (show 0 ≤ 1.25 - s by linarith)]
  · rcases le_total s 1.45 with h' | h'
    · have t := s10_tan9 s0 (show (0:ℝ) < 1.3 by norm_num)
      norm_num at t
      nlinarith only [t, mul_nonneg (show 0 ≤ s-1.25 by linarith) (show 0 ≤ 1.45 - s by linarith)]
    · have h7 : (10:ℝ) ≤ s^7 := le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num) h' 7)
      have := mul_le_mul_of_nonneg_right h7 (sq_nonneg s)
      have e : s^7 * s^2 = s^9 := by ring
      nlinarith only [this, e]

/-- the data at a contact point, as real numbers -/
structure s10_Ctx (a b n u w P q C T D Z R M : ℝ) : Prop where
  hb : 0 < b
  hs : a + b < 1
  ha : 0.90 ≤ a
  ha' : a ≤ 0.93
  hn : n = 1 - a
  n0 : 0.07 ≤ n
  n1 : n ≤ 0.10
  bn : b < n
  w0 : 0 < w
  P0 : 0 < P
  hP : P ≤ (1-a)/1.30
  P13 : P ≤ 1/13
  q0 : 0 < q
  q9 : q ≤ 0.109
  C1 : 1.056 ≤ C
  C2 : C ≤ 1.083
  T0 : 0 ≤ T
  D1 : D ≤ 1.42 * T
  D0 : 0 ≤ D
  eT : T = q / (C - q)
  eZ : Z = P * (u - D * w)
  Z0 : 0 < Z
  ZP : Z ≤ P
  R0 : 0 ≤ R
  R1 : R ≤ 1
  Mb : M ≤ 1.021
  Mb0 : 0 < M
  hw9 : w ≤ P * q ^ (-(1/9:ℝ))
  ug : u = 1 - R*(1-w)
  l0 : 0 < 1 - w
  F0 : 0 ≤ q * (1-w)
  bF : 0 ≤ b - q*(1-w)/C
  nZ : 0 ≤ n - 1.14 * Z
  hF : q * (1-w) ≤ b * C
  J1 : P * M * (1+R) ≤ P * (1.021 * (1+R))
  R5 : 0.05 < R
  hJ : 1.14 * Z < P * M * (1+R)
  I2 : R/(1+R) ≤ q * (1/((1+R)*P))^((1-a)/(1-b))

/-- `P ≤ L^9` from `q/x ≤ L`, `x ≤ I` -/
lemma s10_Iq {a b n u w P q C T D Z R M : ℝ} (c : s10_Ctx a b n u w P q C T D Z R M)
    (L x : ℝ) (L0 : 0 < L) (xI : x ≤ R/(1+R)) (x0 : 0 < x) (qx : q/x ≤ L) (L1 : L ≤ 1) : P ≤ L^9 := by
  have hb := c.hb
  have hs := c.hs
  have ha := c.ha
  have ha' := c.ha'
  have P0 := c.P0
  have q0 := c.q0
  have R0 := c.R0
  have I2 := c.I2
  have r0 : 0 < (1-a)/(1-b) := div_pos (by linarith) (by linarith)
  have r9 : (1-a)/(1-b) ≤ 1/9 := by rw [div_le_iff₀ (by linarith)]; linarith
  obtain ⟨r, hr⟩ : ∃ r, r = (1-a)/(1-b) := ⟨_, rfl⟩
  rw [← hr] at r0 r9 I2
  have h2 : (1/((1+R)*P))^r ≤ (P^r)⁻¹ := by
    rw [← inv_rpow P0.le]
    have R1' : 0 < 1 + R := by linarith
    refine rpow_le_rpow (div_nonneg zero_le_one (mul_pos R1' P0).le) ?_ r0.le
    rw [one_div]
    exact inv_anti₀ P0 (le_mul_of_one_le_left P0.le (by linarith))
  have h3 := (xI.trans I2).trans (mul_le_mul_of_nonneg_left h2 q0.le)
  have Pr0 : 0 < P^r := rpow_pos_of_pos P0 _
  rw [← div_eq_mul_inv, le_div_iff₀ Pr0, mul_comm, ← le_div_iff₀ x0] at h3
  have h4 := h3.trans qx
  have e : P = (P^r)^(1/r) := by rw [← rpow_mul P0.le, mul_one_div_cancel r0.ne', rpow_one]
  rw [e]
  refine (rpow_le_rpow Pr0.le h4 (div_nonneg zero_le_one r0.le)).trans ?_
  have h9 : (9:ℝ) ≤ 1/r := by rw [le_div_iff₀ r0]; linarith
  refine (rpow_le_rpow_of_exponent_ge L0 L1 h9).trans (le_of_eq ?_)
  rw [show (9:ℝ) = ((9:ℕ):ℝ) by norm_num, rpow_natCast]

end
end Smol1
