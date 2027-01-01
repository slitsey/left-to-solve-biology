import Pos.R1a
/-! R1: one multiplier for a pair of profiles, `0 < b < a ≤ .45`. -/
open MeasureTheory Set Filter Topology Real Bio.smoluchowski_self_similar_uniqueness
namespace Smol1
noncomputable section

/-- the mean of two profiles -/
structure R1m (a b P Q u w : ℝ) : Prop where
  P0 : 0 < P
  P1 : P ≤ 1
  Q0 : 0 < Q
  Q4 : Q ≤ ((4:ℝ) ^ a)⁻¹
  w0 : 0 < w
  wu : w ≤ u
  u1 : u ≤ 1
  Qw : w ≤ (4:ℝ) ^ (-(a - b)) * (P / Q)
  w1 : 0.882 * Q ^ (1 / (1 - a)) ≤ w
  w2 : 0.33 ≤ b → Q ^ (1 / (1 - a)) ≤ w
  T : 0.55 / (0.55 + (a - b)) * exp (0.24 * (a - b)) * (4 ^ a * Q) ^ ((a - b) / 0.55) ≤ P / Q

lemma r1_mean {a b P1 Q1 u1 w1 P2 Q2 u2 w2 P Q u w : ℝ} (hb : 0 < b) (hab : b < a) (h : a ≤ 0.45)
    (F : Fc a b P1 Q1 u1 w1) (G : Fc a b P2 Q2 u2 w2) (eP : P = (P1 + P2) / 2) (eQ : Q = (Q1 + Q2) / 2)
    (eu : u = (P1 * u1 + P2 * u2) / (P1 + P2)) (ew : w = (Q1 * w1 + Q2 * w2) / (Q1 + Q2)) (wu : w ≤ u) :
    R1m a b P Q u w := by
  have n0 : 0 < 1 - a := by linarith
  have m0 : 0 < 1 - b := by linarith
  have d0 : 0 < a - b := by linarith
  have h4 : (0:ℝ) < 4 ^ a := by positivity
  have P0 : 0 < P := by rw [eP]; linarith [F.P0, G.P0]
  have Q0 : 0 < Q := by rw [eQ]; linarith [F.Q0, G.Q0]
  have Q4 : Q ≤ ((4:ℝ) ^ a)⁻¹ := by rw [eQ]; linarith [F.Q4, G.Q4]
  have wQ : w * Q = (Q1 * w1 + Q2 * w2) / 2 := by
    have : Q1 + Q2 ≠ 0 := (add_pos F.Q0 G.Q0).ne'
    rw [ew, eQ]; field_simp
  have w0 : 0 < w := by
    rw [ew]; exact div_pos (add_pos (mul_pos F.Q0 F.w0) (mul_pos G.Q0 G.w0)) (add_pos F.Q0 G.Q0)
  have U1 : u ≤ 1 := by
    rw [eu, div_le_one (add_pos F.P0 G.P0)]
    exact add_le_add (mul_le_of_le_one_right F.P0.le F.u1.le) (mul_le_of_le_one_right G.P0.le G.u1.le)
  have mean : ∀ c : ℝ, 0 < c → c * Q1 ^ (1 / (1 - a)) ≤ w1 → c * Q2 ^ (1 / (1 - a)) ≤ w2 → c * Q ^ (1 / (1 - a)) ≤ w := by
    intro c c0 h1 h2
    have p1 : 1 ≤ 1 / (1 - a) + 1 := le_add_of_nonneg_left (div_nonneg zero_le_one n0.le)
    have p0 : 1 / (1 - a) + 1 ≠ 0 := by positivity
    have k := r1_conv F.Q0.le G.Q0.le p1
    rw [← eQ, rpow_add_one Q0.ne', rpow_add_one F.Q0.ne', rpow_add_one G.Q0.ne'] at k
    have m1 := mul_le_mul_of_nonneg_left h1 F.Q0.le
    have m2 := mul_le_mul_of_nonneg_left h2 G.Q0.le
    refine le_of_mul_le_mul_right ?_ Q0
    rw [wQ]
    nlinarith [mul_le_mul_of_nonneg_left k c0.le]
  refine ⟨P0, by rw [eP]; linarith [F.P1, G.P1], Q0, Q4, w0, wu, U1, ?_, ?_, fun hb' => ?_, ?_⟩
  · rw [rpow_neg (by norm_num), mul_div_assoc', le_div_iff₀ Q0, wQ, eP]
    linarith [F.Qw, G.Qw, mul_comm Q1 w1, mul_comm Q2 w2]
  · exact mean _ (by norm_num) (r1_w1 hb hab h F) (r1_w1 hb hab h G)
  · have := mean 1 one_pos (by rw [one_mul]; exact r1_w2 hb' hab h F) (by rw [one_mul]; exact r1_w2 hb' hab h G)
    rwa [one_mul] at this
  · set d := a - b with hd
    set n := 1 - a with hn
    set p := (1 - b) / n with hp
    have p1 : 1 ≤ p := (one_le_div n0).2 (by rw [hn]; linarith)
    set K := n / (1 - b) * exp (0.24 * d) * (4 ^ a) ^ (d / n) with hK
    have K0 : 0 < K := mul_pos (mul_pos (div_pos n0 m0) (exp_pos _)) (rpow_pos_of_pos h4 _)
    have c1 : K * Q1 ^ p ≤ P1 := r1_chord hb hab h F
    have c2 : K * Q2 ^ p ≤ P2 := r1_chord hb hab h G
    have k := r1_conv F.Q0.le G.Q0.le p1
    rw [← eQ] at k
    have KP : K * Q ^ p ≤ P := by
      refine (mul_le_mul_of_nonneg_left k K0.le).trans ?_
      rw [eP]; linarith
    have ep : p = d / n + 1 := by rw [hp, show 1 - b = n + d by rw [hn, hd]; ring, add_div, div_self n0.ne', add_comm]
    have X0 : 0 < 4 ^ a * Q := mul_pos h4 Q0
    have X1 : 4 ^ a * Q ≤ 1 := by
      have := mul_le_mul_of_nonneg_left Q4 h4.le
      rwa [mul_inv_cancel₀ h4.ne'] at this
    have KQ : n / (1 - b) * exp (0.24 * d) * (4 ^ a * Q) ^ (d / n) ≤ P / Q := by
      rw [le_div_iff₀ Q0]
      refine le_trans (le_of_eq ?_) KP
      rw [hK, ep, rpow_add_one Q0.ne', mul_rpow h4.le Q0.le]; ring
    refine le_trans ?_ KQ
    have n55 : 0.55 ≤ n := by rw [hn]; linarith
    have m1 : 1 - b = n + d := by rw [hn, hd]; ring
    have r : 0.55 / (0.55 + d) ≤ n / (1 - b) := by
      rw [m1, div_le_div_iff₀ (by linarith) (by linarith)]
      nlinarith [mul_le_mul_of_nonneg_right n55 d0.le]
    have s : (4 ^ a * Q) ^ (d / 0.55) ≤ (4 ^ a * Q) ^ (d / n) :=
      rpow_le_rpow_of_exponent_ge X0 X1 (div_le_div_of_nonneg_left d0.le (by norm_num) n55)
    exact mul_le_mul (mul_le_mul_of_nonneg_right r (exp_pos _).le) s (rpow_nonneg X0.le _)
      (mul_nonneg (div_nonneg n0.le m0.le) (exp_pos _).le)

/-- `S/r - w` -/
lemma r1_gap {a Q w sr K q Q1 p B : ℝ} (hs : sr ≤ K * Q) (Q0 : 0 ≤ Q) (q0 : 0 < Q1) (p1 : 1 ≤ p) (hq : q = Q1 ^ p)
    {c : ℝ} (c0 : 0 ≤ c) (hw : c * Q ^ p ≤ w) (num : K * Q - c * (q * (1 + p * (Q / Q1 - 1))) ≤ B + 0.1 * a) :
    sr - w ≤ B + 0.1 * a := by
  have t := r1_tan (p := p) Q0 q0 p1
  rw [← hq] at t
  linarith [mul_le_mul_of_nonneg_left t c0]

lemma r1_S {a b P Q u w : ℝ} (hb : 0 < b) (hab : b < a) (h : a ≤ 0.45) (M : R1m a b P Q u w) :
    let sr := (1 - a ^ 2) * Q / Gamma (2 - a) / 0.9
    sr ≤ 2 * (1 - a) - 0.1 ∧ sr - w ≤ 0.3 + 0.1 * a ∧ (0.33 < b → sr - w ≤ 0.31) := by
  intro sr
  have a0 : 0 < a := hb.trans hab
  have n0 : 0 < 1 - a := by linarith
  have Q0 := M.Q0.le
  have h4 : (1:ℝ) ≤ 4 ^ a := one_le_rpow (by norm_num) a0.le
  have Q1 : Q ≤ 1 := M.Q4.trans (inv_le_one_of_one_le₀ h4)
  have powle : ∀ p : ℝ, 1 / (1 - a) ≤ p → ∀ c : ℝ, 0 ≤ c → c * Q ^ p ≤ c * Q ^ (1 / (1 - a)) := fun p hp c c0 =>
    mul_le_mul_of_nonneg_left (rpow_le_rpow_of_exponent_ge M.Q0 Q1 hp) c0
  have w10 : ∀ p : ℝ, 1 / (1 - a) ≤ p → 0.882 * Q ^ p ≤ w := fun p hp =>
    (powle p hp _ (by norm_num)).trans M.w1
  have big : 0.3 ≤ a → sr ≤ 1.145 * Q := fun a3 => by
    refine r1_Shi (C0 := 1.0305) h Q0 (r1_Cmono le_rfl a3 h (by norm_num) ?_) (by norm_num)
    have e : exp (0.4867 * 0.3 - 0.2558 * 0.3 ^ 2) ≤ 1.131 := by
      refine (r1_exp_hi (r := 0.122988) 0 (by norm_num) (by norm_num) (by norm_num)).trans ?_
      norm_num [Finset.sum_range_succ, Nat.factorial]
    exact (mul_le_mul_of_nonneg_left e (by norm_num)).trans (by norm_num)
  have Q66 : 0.3 ≤ a → Q ≤ 0.66 := fun a3 =>
    r1_4 a3 M.Q4 (by norm_num) (r1_4n 10 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num))
  refine ⟨?_, ?_, fun b3 => ?_⟩
  · rcases le_total a 0.3 with a3 | a3
    · have := r1_Shi (K := 1.17) h Q0 (r1_C105 a0.le h) (by norm_num)
      change sr ≤ 1.17 * Q at this
      linarith
    · linarith [big a3, Q66 a3]
  · rcases le_total a 0.3 with a3 | a3
    · have s := r1_Shi (K := 1.17) h Q0 (r1_C105 a0.le h) (by norm_num)
      change sr ≤ 1.17 * Q at s
      refine r1_gap (Q1 := 0.9756 ^ 7) (p := 10/7) (q := 0.9756 ^ 10) (c := 0.882) s Q0 (by norm_num) (by norm_num)
        (r1_pow7 (by norm_num) 7 10 (by norm_num)).symm (by norm_num)
        (w10 _ (by rw [div_le_iff₀ n0]; linarith)) ?_
      norm_num
      linarith
    rcases le_total a 0.375 with a4 | a4
    · have := Q66 a3
      refine r1_gap (Q1 := 0.9205 ^ 5) (p := 8/5) (q := 0.9205 ^ 8) (c := 0.882) (big a3) Q0 (by norm_num) (by norm_num)
        (r1_pow7 (by norm_num) 5 8 (by norm_num)).symm (by norm_num)
        (w10 _ (by rw [div_le_iff₀ n0]; linarith)) ?_
      norm_num
      linarith
    · have s : sr ≤ 1.107 * Q := by
        refine r1_Shi (C0 := 0.9963) h Q0 (r1_Cmono (a0 := 0.375) (by norm_num) a4 h (by norm_num) ?_) (by norm_num)
        have e : exp (0.4867 * 0.375 - 0.2558 * 0.375 ^ 2) ≤ 1.1579 := by
          refine (r1_exp_hi (r := 0.146540625) 0 (by norm_num) (by norm_num) (by norm_num)).trans ?_
          norm_num [Finset.sum_range_succ, Nat.factorial]
        exact (mul_le_mul_of_nonneg_left e (by norm_num)).trans (by norm_num)
      have : Q ≤ 0.595 :=
        r1_4 a4 M.Q4 (by norm_num) (r1_4n 8 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num))
      refine r1_gap (Q1 := 0.954 ^ 11) (p := 20/11) (q := 0.954 ^ 20) (c := 0.882) s Q0 (by norm_num) (by norm_num)
        (r1_pow7 (by norm_num) 11 20 (by norm_num)).symm (by norm_num)
        (w10 _ (by rw [div_le_iff₀ n0]; linarith)) ?_
      norm_num
      linarith
  · have a3 : 0.3 ≤ a := by linarith
    have := Q66 a3
    have hw : 1 * Q ^ (20/11 : ℝ) ≤ w :=
      (powle _ (by rw [div_le_iff₀ n0]; linarith) 1 zero_le_one).trans (by rw [one_mul]; exact M.w2 b3.le)
    have := r1_gap (a := 0) (B := 0.31) (Q1 := 0.95 ^ 11) (p := 20/11) (q := 0.95 ^ 20) (c := 1) (big a3) Q0 (by norm_num)
      (by norm_num) (r1_pow7 (by norm_num) 11 20 (by norm_num)).symm zero_le_one hw (by norm_num; linarith)
    linarith

/-- the two short coefficients at one point -/
lemma r1_coef {a b ha hb' : ℝ} (hb : 0 < b) (hab : b < a) (h : a ≤ 0.45) (ξ η θ L lb : ℝ)
    (row : (b ≤ 0.33 ∧ ξ = 0.54 ∧ η = 0.62 ∧ θ = 0.565 ∧ L = 0.61 + 0.31 * (a - b) ∧ lb = 0.94) ∨
      (0.33 < b ∧ ξ = 0.46 ∧ η = 0.38 ∧ θ = 0.66 ∧ L = 0.52 + 0.75 * (a - b) ∧ lb = 0.78))
    (ga0 : -0.225 + 0.45 * (a - b) ≤ a - b + ha / 2) (ga1 : a - b + ha / 2 ≤ 0.65)
    (gb0 : -0.2475 ≤ hb' / 2) (gba : hb' / 2 ≤ a - b + ha / 2) (gb1 : hb' / 2 ≤ 0.65)
    (r2 : 0.33 < b → -0.231 + 0.5 * (a - b) ≤ a - b + ha / 2 ∧ a - b + ha / 2 ≤ 0.49 ∧ -0.231 ≤ hb' / 2)
    (Da : 0.02 ≤ ξ * (1 - (a - b + ha / 2)) * (η * (1 + (a - b + ha / 2))) - (θ * (a - b + ha / 2)) ^ 2)
    (Db : 0.02 ≤ ξ * (1 - (0 + hb' / 2)) * (η * (1 + (0 + hb' / 2))) - (θ * (0 + hb' / 2)) ^ 2) :
    1 - a ^ 2 - a * (L + (if b ≤ 0.33 then 0.93 else 0.55) * max 0 (-ha)) ≤ Kpar a (a - b) ξ η θ ha ∧
      1 - b ^ 2 - b * lb ≤ Kpar b 0 ξ η θ hb' := by
  -- the coefficients
  set d := a - b with hd
  have a0 : 0 < a := hb.trans hab
  have d0 : 0 < d := by rw [hd]; linarith
  have J : ∀ j : ℝ, 0 < j → j ≤ 0.45 → 0.673 ≤ hc j 1 / j ∧ hc j 1 / j ≤ 1 ∧ (0.33 < j → hc j 1 / j ≤ 0.781) := by
    intro j j0 j1
    rw [hc_one j0.ne']
    have p := mul_nonneg j0.le (sub_nonneg.2 j1)
    refine ⟨by linarith only [p, j1], by nlinarith only [j0], fun j3 => ?_⟩
    nlinarith only [j3, mul_nonneg (sub_nonneg.2 j3.le) (show 0 ≤ j + 0.33 by linarith only [j0])]
  have b45 : b ≤ 0.45 := by linarith
  set hm := max 0 (-ha) with hhm
  have half : max 0 (-(ha / 2)) = hm / 2 := by
    rcases le_total (-ha) 0 with k | k
    · rw [hhm, max_eq_left k, max_eq_left (by linarith : -(ha / 2) ≤ 0), zero_div]
    · rw [hhm, max_eq_right k, max_eq_right (by linarith : (0:ℝ) ≤ -(ha / 2)), neg_div]
  set μ : ℝ := if b ≤ 0.33 then 0.93 else 0.55 with hμ
  have Ka : 1 - a ^ 2 - a * (L + μ * hm) ≤ Kpar a d ξ η θ ha := by
    have hm0 : 0 ≤ hm := le_max_left _ _
    obtain ⟨j0, j1, j2⟩ := J a a0 h
    rcases row with ⟨b3, x, y, z, eL, _⟩ | ⟨b3, x, y, z, eL, _⟩
    · have p := r1_A (J := hc a 1 / a) (t := d) (γ := d + ha / 2) j0 j1 d0.le (by linarith) ga0 ga1
      rw [show max 0 (2 * (d - (d + ha / 2))) = hm by rw [hhm]; congr 1; ring] at p
      rw [x, y, z] at Da ⊢
      have k := r1_K (h := ha) a0 (lt_of_lt_of_le (by norm_num) Da) p h (by linarith)
      rw [half] at k
      refine le_trans ?_ k
      rw [hμ, if_pos b3, eL]
      nlinarith only [mul_nonneg a0.le hm0]
    · have p := r1_C (J := hc a 1 / a) (t := d) (γ := d + ha / 2) j0 (j2 (by linarith)) d0.le (by linarith)
        (r2 b3).1 (r2 b3).2.1
      rw [x, y, z] at Da ⊢
      have k := r1_K (h := ha) a0 (lt_of_lt_of_le (by norm_num) Da) p h (by linarith)
      rw [half] at k
      refine le_trans (le_of_eq ?_) k
      rw [hμ, if_neg (not_le.2 b3), eL]; ring
  have Kb : 1 - b ^ 2 - b * lb ≤ Kpar b 0 ξ η θ hb' := by
    obtain ⟨j0, j1, j2⟩ := J b hb b45
    have g : -0.2475 ≤ 0 + hb' / 2 := by rw [zero_add]; exact gb0
    rcases row with ⟨b3, x, y, z, _, el⟩ | ⟨b3, x, y, z, _, el⟩
    · have p := r1_B (J := hc b 1 / b) (γ := 0 + hb' / 2) j0 j1 g (by rw [zero_add]; exact gb1)
      rw [x, y, z] at Db ⊢
      have k := r1_K (h := hb') hb (lt_of_lt_of_le (by norm_num) Db) p b45 g
      refine le_trans (le_of_eq ?_) k
      rw [el, zero_add]; ring
    · have p := r1_D (J := hc b 1 / b) (γ := 0 + hb' / 2) j0 (j2 b3) (by rw [zero_add]; exact (r2 b3).2.2)
        (by rw [zero_add]; exact gba.trans (r2 b3).2.1)
      rw [x, y, z] at Db ⊢
      have k := r1_K (h := hb') hb (lt_of_lt_of_le (by norm_num) Db) p b45 g
      refine le_trans (le_of_eq ?_) k
      rw [el, zero_add]; ring
  exact ⟨Ka, Kb⟩

set_option maxHeartbeats 400000 in
/-- the common inequality at `τ = T` -/
lemma r1_key {a b Q : ℝ} (hb : 0 < b) (hab : b < a) (h : a ≤ 0.45) (Q0 : 0 < Q) (X1 : 4 ^ a * Q ≤ 1) (L lb : ℝ)
    (row : (b ≤ 0.33 ∧ L = 0.61 + 0.31 * (a - b) ∧ lb = 0.94) ∨ (0.33 < b ∧ L = 0.52 + 0.75 * (a - b) ∧ lb = 0.78)) :
    a * (L + (if b ≤ 0.33 then 0.93 else 0.55) * (0.45 * max 0 (1 - (a - b) / 0.12))) + (1 - a ^ 2) / 9
      < Gamma (2 - a) / Gamma (2 - b) * (1 - b ^ 2 - b * lb) *
          (0.55 / (0.55 + (a - b)) * exp (0.24 * (a - b)) * (4 ^ a * Q) ^ ((a - b) / 0.55))
        + 0.1 * Gamma (2 - a) * (a - b) * 4 ^ a / (4 ^ a * Q) ∧
    a * (if b ≤ 0.33 then 0.93 else 0.55) ≤ Gamma (2 - a) / Gamma (2 - b) * (1 - b ^ 2 - b * lb) := by
  have a0 : 0 < a := hb.trans hab
  have h4 : (0:ℝ) < 4 ^ a := by positivity
  have X0 : 0 < 4 ^ a * Q := mul_pos h4 Q0
  set d := a - b with hd
  have d0 : 0 < d := by rw [hd]; linarith
  have d45 : d ≤ 0.45 := by rw [hd]; linarith
  set Ga := Gamma (2 - a) with hGa
  set Gb := Gamma (2 - b) with hGb
  have Ga0 : 0 < Ga := Gamma_pos_of_pos (by linarith)
  have Gb0 : 0 < Gb := Gamma_pos_of_pos (by linarith)
  have Gb1 : Gb ≤ 1 := Gamma_le_one (by linarith) (by linarith)
  have Ga87 : 0.87 ≤ Ga := r1_G_lo a0.le h
  set ρ := Ga / Gb with hρ
  have ρ87 : 0.87 ≤ ρ := by
    rw [hρ, le_div_iff₀ Gb0]
    exact (mul_le_of_le_one_right (by norm_num) Gb1).trans Ga87
  have ρe : exp (-(0.4867 * d)) ≤ ρ := by
    rw [hρ, le_div_iff₀ Gb0]; exact r1_G_ratio hb.le hab.le h
  have ρ0 : 0 < ρ := lt_of_lt_of_le (by norm_num) ρ87
  set cb := 1 - b ^ 2 - b * lb with hcb
  set B := ρ * cb with hB
  set T := 0.55 / (0.55 + d) * exp (0.24 * d) * (4 ^ a * Q) ^ (d / 0.55) with hT
  set z := max 0 (1 - d / 0.12) with hz
  have z0 : 0 ≤ z := le_max_left _ _
  set μ : ℝ := if b ≤ 0.33 then 0.93 else 0.55 with hμ
  have app : ∀ E V lB : ℝ, E = L + μ * (0.45 * z) → 0 < B → lB ≤ log B → 0.52 ≤ E → 0.45 * E + (1 - 0.45 ^ 2) / 9 ≤ V →
      V ≤ 0.552 → 0 < 0.55 * (lB + 0.24 * d) + (d * log (0.162 * (0.55 + d)) - (0.55 + d) * log V) →
      a * (L + μ * (0.45 * z)) + (1 - a ^ 2) / 9 < B * T + 0.1 * Ga * d * 4 ^ a / (4 ^ a * Q) := by
    intro E V lB eE B0 lb' E0 V1 V2 phi
    rw [← eE]
    exact r1_main a0.le h d0.le d45 X0 Ga87 B0 lb' E0 rfl V1 V2 phi
  rcases row with ⟨b3, eL, el⟩ | ⟨b3, eL, el⟩
  · have μe : μ = 0.93 := by rw [hμ, if_pos b3]
    have aμ : a * μ ≤ 0.45 * 0.93 := by rw [μe]; exact mul_le_mul_of_nonneg_right h (by norm_num)
    rcases le_total d 0.12 with d1 | d1
    · have zz : z = 1 - d / 0.12 := max_eq_right (by rw [sub_nonneg, div_le_one (by norm_num)]; exact d1)
      have c : 0.5809 ≤ cb := by rw [hcb, el]; nlinarith
      have B0 : 0 < B := mul_pos ρ0 (lt_of_lt_of_le (by norm_num) c)
      have BB : 0.87 * 0.5809 ≤ B := mul_le_mul ρ87 c (by norm_num) ρ0.le
      refine ⟨app _ (0.5515 - 1.4298 * d) (-0.5435 - 0.4867 * d) rfl B0 ?_ ?_ ?_ (by linarith)
        (r1_phi1 d0.le d1 (by linarith only [d1]) le_rfl), by linarith only [aμ, BB]⟩
      · rw [hB, log_mul ρ0.ne' (lt_of_lt_of_le (by norm_num) c).ne']
        have l1 := log_le_log (exp_pos _) ρe
        rw [log_exp] at l1
        have l2 := log_le_log (by norm_num) c
        have l3 : (-0.5435:ℝ) ≤ log 0.5809 :=
          r1_log_ge (c := 0.5435) (r := 0.5435) (by norm_num) 0 (by norm_num) (by norm_num)
            (by norm_num [Finset.sum_range_succ, Nat.factorial])
        linarith only [l1, l2, l3, d0]
      · rw [eL, μe, zz, show d / 0.12 = d * (25 / 3) by ring]; norm_num1; linarith only [d0, d1]
      · rw [eL, μe, zz, show d / 0.12 = d * (25 / 3) by ring]; norm_num1; linarith only [d0, d1]
    · have zz : z = 0 := max_eq_left (by rw [sub_nonpos, one_le_div (by norm_num)]; exact d1)
      have c : r1U d ≤ cb := by
        rw [hcb, el, r1U]
        have : b ≤ 0.45 - d := by linarith
        nlinarith [mul_nonneg (sub_nonneg.2 this) (show 0 ≤ 0.45 - d + b + 0.94 by linarith)]
      have U0 : 0.5809 ≤ r1U d := by unfold r1U; nlinarith
      have B1 : 0.87 * r1U d ≤ B := mul_le_mul ρ87 c (by linarith) ρ0.le
      have B0 : 0 < B := lt_of_lt_of_le (by linarith) B1
      refine ⟨app _ (0.3632 + 0.14 * d) (log (0.87 * r1U d)) rfl B0 (log_le_log (by linarith only [U0]) B1) ?_ ?_ (by linarith only [d45]) ?_,
        by linarith only [aμ, B1, U0]⟩
      · rw [eL, zz]; norm_num1; linarith only [d0]
      · rw [eL, zz]; norm_num1; linarith only [d0]
      · have := r1_phi3 d1 d45
        unfold r1F at this
        linarith
  · have μe : μ = 0.55 := by rw [hμ, if_neg (not_le.2 b3)]
    have aμ : a * μ ≤ 0.45 * 0.55 := by rw [μe]; exact mul_le_mul_of_nonneg_right h (by norm_num)
    have d1 : d ≤ 0.12 := by linarith
    have zz : z = 1 - d / 0.12 := max_eq_right (by rw [sub_nonneg, div_le_one (by norm_num)]; exact d1)
    have c : 0.4465 + 1.68 * d - d ^ 2 ≤ cb := by
      rw [hcb, el]
      have : b ≤ 0.45 - d := by linarith
      nlinarith [mul_nonneg (sub_nonneg.2 this) (show 0 ≤ 0.45 - d + b + 0.78 by linarith)]
    have q0 : 0.4465 ≤ 0.4465 + 1.68 * d - d ^ 2 := by nlinarith
    have c0 : 0 < cb := lt_of_lt_of_le (by linarith) c
    have B0 : 0 < B := mul_pos ρ0 c0
    have BB : 0.87 * 0.4465 ≤ B := mul_le_mul ρ87 (q0.trans c) (by norm_num) ρ0.le
    refine ⟨app _ (0.434 - 0.5906 * d) (-0.8064 + 2.35 * d) rfl B0 ?_ ?_ ?_ (by linarith)
      (r1_phi2 d0.le d1 (by linarith only [d1]) le_rfl), by linarith only [aμ, BB]⟩
    · rw [hB, log_mul ρ0.ne' c0.ne']
      have l1 := log_le_log (exp_pos _) ρe
      rw [log_exp] at l1
      have l2 : log 0.4465 + 2.84 * d ≤ log cb := by
        have s := le_log_one_add_of_nonneg (show (0:ℝ) ≤ 3.49 * d by positivity)
        have t : 2.84 * d ≤ 2 * (3.49 * d) / (3.49 * d + 2) := by
          rw [le_div_iff₀ (by positivity)]
          nlinarith [mul_nonneg d0.le (sub_nonneg.2 d1)]
        have v : 0.4465 * (1 + 3.49 * d) ≤ cb := by
          refine le_trans ?_ c
          nlinarith [mul_nonneg d0.le (sub_nonneg.2 d1)]
        have := log_le_log (by positivity) v
        rw [log_mul (by norm_num) (by positivity)] at this
        linarith only [this, s, t]
      have l3 : (-0.8064:ℝ) ≤ log 0.4465 :=
        r1_log_ge (c := 0.8064) (r := 0.8064) (by norm_num) 0 (by norm_num) (by norm_num)
          (by norm_num [Finset.sum_range_succ, Nat.factorial])
      linarith only [l1, l2, l3, d0]
    · rw [eL, μe, zz, show d / 0.12 = d * (25 / 3) by ring]; norm_num1; linarith only [d0, d1]
    · rw [eL, μe, zz, show d / 0.12 = d * (25 / 3) by ring]; norm_num1; linarith only [d0, d1]

set_option maxHeartbeats 400000 in
/-- the two short coefficients and the sign of the common integral, at one point -/
lemma r1_point {a b P Q u w : ℝ} (hb : 0 < b) (hab : b < a) (h : a ≤ 0.45) (M : R1m a b P Q u w) (ξ η θ L lb : ℝ)
    (row : (b ≤ 0.33 ∧ ξ = 0.54 ∧ η = 0.62 ∧ θ = 0.565 ∧ L = 0.61 + 0.31 * (a - b) ∧ lb = 0.94) ∨
      (0.33 < b ∧ ξ = 0.46 ∧ η = 0.38 ∧ θ = 0.66 ∧ L = 0.52 + 0.75 * (a - b) ∧ lb = 0.78)) :
    let sr := (1 - a ^ 2) * Q / Gamma (2 - a) / 0.9
    let W' := sr - 1.1 * (a - b)
    let ha := W' + (1 - a - w)
    let hb' := W' + (1 - b - u)
    |(a - b) + ha / 2| ≤ 1 - 0.3 ∧ |hb' / 2| ≤ 1 - 0.3 ∧
    (0.02 ≤ ξ * (1 - (a - b + ha / 2)) * (η * (1 + (a - b + ha / 2))) - (θ * (a - b + ha / 2)) ^ 2) ∧
    (0.02 ≤ ξ * (1 - (0 + hb' / 2)) * (η * (1 + (0 + hb' / 2))) - (θ * (0 + hb' / 2)) ^ 2) ∧
    0 < Kpar a (a - b) ξ η θ ha * Q / Gamma (2 - a) + Kpar b 0 ξ η θ hb' * P / Gamma (2 - b)
      + (a - b) - ((a - b) * 0.9 + (1 - a ^ 2) * Q / Gamma (2 - a) / 0.9) := by
  intro sr W' ha hb'
  have a0 : 0 < a := hb.trans hab
  have n0 : 0 < 1 - a := by linarith
  have d0 : 0 < a - b := by linarith
  obtain ⟨S1, S2, S3⟩ := r1_S hb hab h M
  change sr ≤ 2 * (1 - a) - 0.1 at S1
  change sr - w ≤ 0.3 + 0.1 * a at S2
  change 0.33 < b → sr - w ≤ 0.31 at S3
  have h4 : (0:ℝ) < 4 ^ a := by positivity
  have X0 : 0 < 4 ^ a * Q := mul_pos h4 M.Q0
  have X1 : 4 ^ a * Q ≤ 1 := by
    have := mul_le_mul_of_nonneg_left M.Q4 h4.le
    rwa [mul_inv_cancel₀ h4.ne'] at this
  have Slo : 0.52 * (4 ^ a * Q) ≤ sr := r1_Slo a0.le h M.Q0.le
  have sr0 : 0 ≤ sr := le_trans (by positivity) Slo
  have w1 : w ≤ 1 := M.wu.trans M.u1
  have eh : a - b + ha / 2 = ((1 - a) + 0.9 * (a - b) + sr - w) / 2 := by simp only [ha, W']; ring
  have ek : hb' / 2 = ((1 - a) - 0.1 * (a - b) + sr - u) / 2 := by simp only [hb', W']; ring
  have ga0 : -0.225 + 0.45 * (a - b) ≤ a - b + ha / 2 := by rw [eh]; linarith
  have ga1 : a - b + ha / 2 ≤ 0.65 := by rw [eh]; linarith
  have gb0 : -0.2475 ≤ hb' / 2 := by rw [ek]; linarith [M.u1]
  have gba : hb' / 2 ≤ a - b + ha / 2 := by rw [eh, ek]; linarith [M.wu]
  have gb1 : hb' / 2 ≤ 0.65 := gba.trans ga1
  have det : ∀ γ : ℝ, -0.2475 ≤ γ → γ ≤ 0.65 → (0.33 < b → -0.231 ≤ γ ∧ γ ≤ 0.49) →
      0.02 ≤ ξ * (1 - γ) * (η * (1 + γ)) - (θ * γ) ^ 2 := by
    intro γ g0 g1 g2
    rcases row with ⟨b3, x, y, z, _, _⟩ | ⟨b3, x, y, z, _, _⟩
    · subst x y z
      nlinarith only [mul_nonneg (sub_nonneg.2 g1) (show 0 ≤ 0.65 + γ by linarith only [g0])]
    · subst x y z
      obtain ⟨g3, g4⟩ := g2 b3
      nlinarith only [mul_nonneg (sub_nonneg.2 g4) (show 0 ≤ 0.49 + γ by linarith only [g3])]
  have r2 : 0.33 < b → -0.231 + 0.5 * (a - b) ≤ a - b + ha / 2 ∧ a - b + ha / 2 ≤ 0.49 ∧ -0.231 ≤ hb' / 2 := by
    intro b3
    have := S3 b3
    refine ⟨by linarith, by rw [eh]; linarith, by rw [ek]; linarith [M.u1]⟩
  have Da := det (a - b + ha / 2) (by linarith) ga1 fun b3 => ⟨by linarith [(r2 b3).1], (r2 b3).2.1⟩
  have Db := det (0 + hb' / 2) (by rw [zero_add]; exact gb0) (by rw [zero_add]; exact gb1)
    fun b3 => by rw [zero_add]; exact ⟨(r2 b3).2.2, gba.trans (r2 b3).2.1⟩
  refine ⟨abs_le.2 ⟨by linarith, by linarith⟩, abs_le.2 ⟨by linarith, by linarith⟩, Da, Db, ?_⟩
  set d := a - b with hd
  set μ : ℝ := if b ≤ 0.33 then 0.93 else 0.55 with hμ
  set hm := max 0 (-ha) with hhm
  obtain ⟨Ka, Kb⟩ := r1_coef (ha := ha) (hb' := hb') hb hab h ξ η θ L lb row ga0 ga1 gb0 gba gb1 r2 Da Db
  change 1 - a ^ 2 - a * (L + μ * hm) ≤ Kpar a d ξ η θ ha at Ka
  have row' : (b ≤ 0.33 ∧ L = 0.61 + 0.31 * d ∧ lb = 0.94) ∨ (0.33 < b ∧ L = 0.52 + 0.75 * d ∧ lb = 0.78) := by
    rcases row with ⟨x, _, _, _, y, z⟩ | ⟨x, _, _, _, y, z⟩
    · exact Or.inl ⟨x, y, z⟩
    · exact Or.inr ⟨x, y, z⟩
  have kk := r1_key hb hab h M.Q0 X1 L lb row'
  set Ga := Gamma (2 - a) with hGa
  set Gb := Gamma (2 - b) with hGb
  have Ga0 : 0 < Ga := Gamma_pos_of_pos (by linarith)
  have Gb0 : 0 < Gb := Gamma_pos_of_pos (by linarith)
  set ρ := Ga / Gb with hρ
  have ρ0 : 0 < ρ := div_pos Ga0 Gb0
  set cb := 1 - b ^ 2 - b * lb with hcb
  set B := ρ * cb with hB
  set T := 0.55 / (0.55 + d) * exp (0.24 * d) * (4 ^ a * Q) ^ (d / 0.55) with hT
  have TP : T ≤ P / Q := M.T
  set z := max 0 (1 - d / 0.12) with hz
  have z0 : 0 ≤ z := le_max_left _ _
  have d45 : d ≤ 0.45 := by linarith
  obtain ⟨key, Bμ⟩ := kk
  change a * (L + μ * (0.45 * z)) + (1 - a ^ 2) / 9 < B * T + 0.1 * Ga * d * 4 ^ a / (4 ^ a * Q) at key
  change a * μ ≤ B at Bμ
  -- the slope loss
  have F4 : (4:ℝ) ^ (-d) * T ≤ r1f (4 ^ a * Q) d := by
    have e4 : (4:ℝ) ^ (-d) ≤ exp (-(1.38 * d)) := by
      rw [rpow_def_of_pos (by norm_num)]
      refine exp_le_exp.2 ?_
      have : log 4 = 2 * log 2 := by rw [show (4:ℝ) = 2 ^ 2 by norm_num, log_pow]; norm_num
      rw [this]
      nlinarith only [mul_le_mul_of_nonneg_right log_two_gt_d9.le d0.le, d0]
    have q : (1 + d / 0.55) = (0.55 + d) / 0.55 := by field_simp
    have e : r1f (4 ^ a * Q) d = exp (-(1.14 * d)) * (0.55 / (0.55 + d)) * (4 ^ a * Q) ^ (d / 0.55) := by
      unfold r1f
      rw [sub_eq_add_neg, exp_add, exp_add, exp_neg (log _), exp_log (by positivity), q, inv_div,
        mul_comm (d / 0.55), ← rpow_def_of_pos X0, mul_right_comm]
    have m : exp (-(1.38 * d)) * exp (0.24 * d) = exp (-(1.14 * d)) := by rw [← exp_add]; congr 1; ring
    rw [e, ← m, hT]
    have nn : 0 ≤ 0.55 / (0.55 + d) * exp (0.24 * d) * (4 ^ a * Q) ^ (d / 0.55) :=
      mul_nonneg (mul_nonneg (div_nonneg (by norm_num) (by linarith)) (exp_pos _).le) (rpow_nonneg X0.le _)
    exact (mul_le_mul_of_nonneg_right e4 nn).trans_eq (by ring)
  have slope := r1_slope X0 X1 d0.le d45
  rw [← hz] at slope
  have f41 : (4:ℝ) ^ (-d) ≤ 1 := rpow_le_one_of_one_le_of_nonpos (by norm_num) (by linarith)
  have f40 : (0:ℝ) < 4 ^ (-d) := by positivity
  have hmle : hm ≤ 0.45 * z + 4 ^ (-d) * (P / Q - T) := by
    refine max_le (add_nonneg (mul_nonneg (by norm_num) z0) (mul_nonneg f40.le (sub_nonneg.2 TP))) ?_
    have e : -ha = w - (1 - a) + 1.1 * d - sr := by simp only [ha, W']; ring
    rw [e]
    have k4 : (4:ℝ) ^ (-d) * (P / Q) - 4 ^ (-d) * T = 4 ^ (-d) * (P / Q - T) := by ring
    linarith only [slope, M.Qw, Slo, k4, F4, h]
  have μ0 : 0 ≤ μ := by rw [hμ]; split <;> norm_num
  have aμ0 : 0 ≤ a * μ := mul_nonneg a0.le μ0
  have trade : a * μ * hm ≤ a * μ * (0.45 * z) + B * (P / Q - T) := by
    refine (mul_le_mul_of_nonneg_left hmle aμ0).trans ?_
    rw [mul_add]
    refine add_le_add le_rfl ?_
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right ((mul_le_of_le_one_right aμ0 f41).trans Bμ) (sub_nonneg.2 TP)
  have gq : 0.1 * Ga * d * 4 ^ a / (4 ^ a * Q) = 0.1 * Ga * d / Q := by
    rw [mul_comm (4 ^ a) Q, mul_div_mul_right _ _ h4.ne']
  rw [gq] at key
  have main : 0 < Kpar a d ξ η θ ha + Kpar b 0 ξ η θ hb' * ρ * (P / Q) + 0.1 * Ga * d / Q - (1 - a ^ 2) / 0.9 := by
    have kb : B * (P / Q) ≤ Kpar b 0 ξ η θ hb' * ρ * (P / Q) := by
      refine mul_le_mul_of_nonneg_right ?_ (div_nonneg M.P0.le M.Q0.le)
      rw [hB, mul_comm]
      exact mul_le_mul_of_nonneg_right Kb ρ0.le
    have e : (1 - a ^ 2) / 0.9 = (1 - a ^ 2) + (1 - a ^ 2) / 9 := by ring
    rw [e]
    linarith only [key, trade, kb, Ka]
  have fin : Kpar a d ξ η θ ha * Q / Ga + Kpar b 0 ξ η θ hb' * P / Gb + d
      - (d * 0.9 + (1 - a ^ 2) * Q / Ga / 0.9)
      = (Q / Ga) * (Kpar a d ξ η θ ha + Kpar b 0 ξ η θ hb' * ρ * (P / Q) + 0.1 * Ga * d / Q - (1 - a ^ 2) / 0.9) := by
    have := M.Q0.ne'
    have := Ga0.ne'
    have := Gb0.ne'
    rw [hρ]; field_simp; ring
  rw [fin]
  exact mul_pos (div_pos M.Q0 Ga0) main

theorem r1_matched {a b : ℝ} (hb : 0 < b) (hab : b < a) (h : a ≤ 0.45) {φ ψ : ℝ → ℝ}
    (m1 : Measurable φ) (nn1 : ∀ x, 0 ≤ φ x) (W1 : WP a b (dens φ))
    (m2 : Measurable ψ) (nn2 : ∀ x, 0 ≤ ψ x) (W2 : WP a b (dens ψ))
    (mat : Mom (dens φ) (1 + b) = Mom (dens ψ) (1 + b)) : dens φ = dens ψ := by
  have a0 : 0 < a := hb.trans hab
  have hs : a + b < 1 := by linarith
  have ha : a ≤ 1 / 2 := by linarith
  have F1 := fun t => pair_Fc hb hab ha hs m1 nn1 W1 t
  have F2 := fun t => pair_Fc hb hab ha hs m2 nn2 W2 t
  set P : ℝ → ℝ := fun t => (Pp a b (dens φ) t + Pp a b (dens ψ) t) / 2 with hP
  set Q : ℝ → ℝ := fun t => (Qp a b (dens φ) t + Qp a b (dens ψ) t) / 2 with hQ
  set u : ℝ → ℝ := fun t => (Pp a b (dens φ) t * sl a (dens φ) t + Pp a b (dens ψ) t * sl a (dens ψ) t)
    / (Pp a b (dens φ) t + Pp a b (dens ψ) t) with hu
  set w : ℝ → ℝ := fun t => (Qp a b (dens φ) t * sl b (dens φ) t + Qp a b (dens ψ) t * sl b (dens ψ) t)
    / (Qp a b (dens φ) t + Qp a b (dens ψ) t) with hw
  have M : ∀ t, R1m a b (P t) (Q t) (u t) (w t) := fun t =>
    r1_mean hb hab h (F1 t).1 (F2 t).1 rfl rfl rfl rfl (pair_slope hb hab hs W1 W2 t)
  have dP : ∀ t, HasDerivAt P (P t * (1 - u t - b)) t := fun t => by
    refine (((F1 t).2.1.add (F2 t).2.1).div_const 2).congr_deriv ?_
    have : Pp a b (dens φ) t + Pp a b (dens ψ) t ≠ 0 := (add_pos (F1 t).1.P0 (F2 t).1.P0).ne'
    simp only [hP, hu]; field_simp; ring
  have dQ : ∀ t, HasDerivAt Q (Q t * (1 - a - w t)) t := fun t => by
    refine (((F1 t).2.2.add (F2 t).2.2).div_const 2).congr_deriv ?_
    have : Qp a b (dens φ) t + Qp a b (dens ψ) t ≠ 0 := (add_pos (F1 t).1.Q0 (F2 t).1.Q0).ne'
    simp only [hQ, hw]; field_simp; ring
  have cQ : Continuous Q := continuous_iff_continuousAt.2 fun t => (dQ t).continuousAt
  obtain ⟨Y, CY, bY, bY', dY, inj⟩ := prim_pair hb hab ha hs m1 nn1 W1 m2 nn2 W2 mat P Q (fun _ => rfl) (fun _ => rfl)
  apply inj
  obtain ⟨ξ, η, θ, L, lb, ξ0, η0, row⟩ : ∃ ξ η θ : ℝ, ∃ L lb : ℝ, 0 < ξ ∧ 0 < η ∧
      ((b ≤ 0.33 ∧ ξ = 0.54 ∧ η = 0.62 ∧ θ = 0.565 ∧ L = 0.61 + 0.31 * (a - b) ∧ lb = 0.94) ∨
      (0.33 < b ∧ ξ = 0.46 ∧ η = 0.38 ∧ θ = 0.66 ∧ L = 0.52 + 0.75 * (a - b) ∧ lb = 0.78)) := by
    rcases le_or_gt b 0.33 with b3 | b3
    · exact ⟨0.54, 0.62, 0.565, _, _, by norm_num, by norm_num, Or.inl ⟨b3, rfl, rfl, rfl, rfl, rfl⟩⟩
    · exact ⟨0.46, 0.38, 0.66, _, _, by norm_num, by norm_num, Or.inr ⟨b3, rfl, rfl, rfl, rfl, rfl⟩⟩
  have pt := fun t => r1_point hb hab h (M t) ξ η θ L lb row
  have S := fun t => (r1_S hb hab h (M t)).1
  set sr : ℝ → ℝ := fun t => (1 - a ^ 2) * Q t / Gamma (2 - a) / 0.9 with hsr
  set W' : ℝ → ℝ := fun t => sr t - 1.1 * (a - b) with hW'
  have sr0 : ∀ t, 0 < sr t := fun t => by
    have := (M t).Q0
    have := Gamma_pos_of_pos (show 0 < 2 - a by linarith)
    have : 0 < 1 - a ^ 2 := by nlinarith
    simp only [hsr]; positivity
  have cW : Continuous W' := by simp only [hW', hsr]; fun_prop
  refine pair_future hb hab hs (u := u) (w := w) (fun t => (M t).P0) (fun t => (M t).Q0) (fun t => (M t).P1)
    (fun t => (M t).Q4.trans (inv_le_one_of_one_le₀ (one_le_rpow (by norm_num) a0.le))) dP dQ bY bY' dY ?_
  exact
    { r := fun _ => 0.9, r' := fun _ => 0, W' := W'
      Ka := fun t => Kpar a (a - b) ξ η θ (W' t + (1 - a - w t))
      Kb := fun t => Kpar b 0 ξ η θ (W' t + (1 - b - u t))
      C := 1, ε := 0.1, δ := 0.3
      ε0 := by norm_num
      δ0 := by norm_num
      cW := cW
      r0 := fun _ => ⟨by norm_num, by norm_num⟩
      dr := fun t => by simpa using hasDerivAt_const t (0.9:ℝ)
      br := fun _ => by norm_num
      Wlo := fun t => by have := sr0 t; simp only [hW']; linarith
      Whi := fun t => by
        have := S t
        change sr t ≤ 2 * (1 - a) - 0.1 at this
        simp only [hW']; linarith
      J0 := fun t => by have := sr0 t; simp only [hW']; linarith
      ga := fun t => (pt t).1
      gb := fun t => (pt t).2.1
      Ha := Or.inr ⟨ξ, η, θ, 0.02, ξ0, η0, by norm_num, fun t => (pt t).2.2.1, fun _ => rfl⟩
      Hb := Or.inr ⟨ξ, η, θ, 0.02, ξ0, η0, by norm_num, fun t => (pt t).2.2.2.1, fun _ => rfl⟩
      sign := fun t => by
        intro S' Js
        have e : 2 * (a - b) + W' t + 2 * 0 - Js = 0 := by simp only [Js, S', hW', hsr]; ring
        rw [e]
        have eJ : Js = (a - b) * 0.9 + (1 - a ^ 2) * Q t / Gamma (2 - a) / 0.9 := rfl
        rw [eJ]
        simpa using (pt t).2.2.2.2 }

/-- matching first moments (the mass) is enough, by dilation -/
lemma r1_dens {a b : ℝ} (hb : 0 < b) (hab : b < a) (h : a ≤ 0.45) {φ ψ : ℝ → ℝ}
    (m1 : Measurable φ) (nn1 : ∀ x, 0 ≤ φ x) (W1 : WP a b (dens φ))
    (m2 : Measurable ψ) (nn2 : ∀ x, 0 ≤ ψ x) (W2 : WP a b (dens ψ))
    (mass : Mom (dens φ) 1 = Mom (dens ψ) 1) (M0 : 0 < Mom (dens φ) 1) : dens φ = dens ψ := by
  have hs : a + b < 1 := by linarith
  have a1 : a < 1 := by linarith
  have pos : ∀ f : ℝ → ℝ, WP a b (dens f) → 0 < Mom (dens f) (1 + b) := fun f W => by
    have i : Integrable (fun x => x ^ (1 + b)) (dens f) := moments_pos hb hab.le hs W (by linarith) (by linarith)
    unfold Mom
    rw [integral_pos_iff_support_of_nonneg_ae (W.pos.mono fun x hx => rpow_nonneg hx.le _) i]
    refine pos_iff_ne_zero.2 fun h0 => W.ne (Measure.measure_univ_eq_zero.1 ?_)
    refine measure_mono_null (fun x _ => ?_) (measure_union_null h0 (ae_iff.1 W.pos))
    by_cases hx : 0 < x
    · exact Or.inl (rpow_pos_of_pos hx _).ne'
    · exact Or.inr hx
  have norm : ∀ f : ℝ → ℝ, Measurable f → (∀ x, 0 ≤ f x) → WP a b (dens f) → ∃ κ : ℝ, 0 < κ ∧ ∃ g : ℝ → ℝ,
      Measurable g ∧ (∀ x, 0 ≤ g x) ∧ WP a b (dens g) ∧ Mom (dens g) (1 + b) = 1 ∧ dil a b κ (dens f) = dens g := by
    intro f mf f0 W
    have p := pos f W
    set κ := Mom (dens f) (1 + b) ^ (1 - a)⁻¹ with hκ
    have κ0 : 0 < κ := rpow_pos_of_pos p _
    have e : dil a b κ (dens f) = dens (fun x => κ ^ (a + b + 1) * f (κ * x)) := pair_dil_dens κ0 mf
    refine ⟨κ, κ0, _, by fun_prop, fun x => mul_nonneg (rpow_nonneg κ0.le _) (f0 _), e ▸ dil_wp κ0 W, ?_, e⟩
    rw [← e, dil_mom κ0 W, show a + b - (1 + b) = -(1 - a) by ring, rpow_neg κ0.le, hκ,
      rpow_inv_rpow p.le (by linarith), inv_mul_cancel₀ p.ne']
  obtain ⟨κ, κ0, f, mf, f0, Wf, n1, e1⟩ := norm φ m1 nn1 W1
  obtain ⟨l, l0, g, mg, g0, Wg, n2, e2⟩ := norm ψ m2 nn2 W2
  have E : dil a b κ (dens φ) = dil a b l (dens ψ) := by
    rw [e1, e2]; exact r1_matched hb hab h mf f0 Wf mg g0 Wg (n1.trans n2.symm)
  have kl : κ = l := by
    have q := congrArg (fun ν => Mom ν 1) E
    simp only [dil_mom κ0 W1, dil_mom l0 W2, ← mass] at q
    exact (rpow_left_inj κ0.le l0.le (show a + b - 1 ≠ 0 by linarith)).1 (mul_right_cancel₀ M0.ne' q)
  have undo : ∀ ρ : Measure ℝ, dil a b κ⁻¹ (dil a b κ ρ) = ρ := fun ρ => by
    unfold dil
    rw [Measure.map_smul, Measure.map_map (by fun_prop) (by fun_prop),
      show (fun x : ℝ => x / κ⁻¹) ∘ (fun x => x / κ) = id from funext fun x => by simp [κ0.ne'], Measure.map_id, smul_smul,
      ← ENNReal.ofReal_mul (rpow_nonneg (inv_nonneg.2 κ0.le) _), ← mul_rpow (inv_nonneg.2 κ0.le) κ0.le,
      inv_mul_cancel₀ κ0.ne', one_rpow, ENNReal.ofReal_one, one_smul]
  rw [← undo (dens φ), ← undo (dens ψ), E, kl]

theorem R1 {a b : ℝ} (hb : 0 < b) (hab : b < a) (h : a ≤ 0.45) : UniqueAt a b := by
  intro M hM φ ψ p p'
  have hs : a + b < 1 := by linarith
  have hl : 0 < 1 - (a + b) := by linarith
  have rep : ∀ χ : ℝ → ℝ, IsProfile (kernel a b) (a + b) M χ → ∃ f : ℝ → ℝ, Measurable f ∧ (∀ x, 0 ≤ f x) ∧
      dens f = ENNReal.ofReal (1 - (a + b)) • dens χ ∧ WP a b (dens f) ∧ Mom (dens f) 1 = (1 - (a + b)) * M := by
    intro χ q
    obtain ⟨W, m⟩ := bridge hs hM q
    obtain ⟨g, mg, ge⟩ := bridge_exists_dens q.2.1
    have e : dens (fun x => (1 - (a + b)) * (g x).toReal) = ENNReal.ofReal (1 - (a + b)) • dens χ := by
      unfold dens
      rw [← withDensity_smul' _ _ ENNReal.ofReal_ne_top]
      refine withDensity_congr_ae (ge.mono fun x hx => ?_)
      simp only [Pi.smul_apply, smul_eq_mul]
      rw [ENNReal.ofReal_mul hl.le, ← hx, ENNReal.ofReal_toReal ENNReal.ofReal_ne_top]
    exact ⟨_, mg.ennreal_toReal.const_mul _, fun x => mul_nonneg hl.le ENNReal.toReal_nonneg, e, e ▸ W, e ▸ m⟩
  obtain ⟨f, mf, f0, ef, Wf, m1⟩ := rep φ p
  obtain ⟨g, mg, g0, eg, Wg, m2⟩ := rep ψ p'
  refine dens_inj hs p p' ?_
  rw [← ef, ← eg]
  exact r1_dens hb hab h mf f0 Wf mg g0 Wg (m1.trans m2.symm) (m1 ▸ mul_pos hl hM)

end
end Smol1
