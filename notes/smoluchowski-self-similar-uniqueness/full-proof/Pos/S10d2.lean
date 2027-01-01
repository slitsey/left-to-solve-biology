import Pos.S10d7
import Pos.S10s
/-! S10, EXCURSION-RISE §1-§3 (PAPER.md 7105-7195): the signs on the visits below `p` after arrival. -/
open MeasureTheory Real Set
namespace Smol1
noncomputable section

/-- the facts about one point of a visit -/
structure s10t_Pt (a b q P u w M Mb : ℝ) : Prop where
  ha : 0.90 ≤ a
  ha' : a ≤ 0.93
  b0 : 0 < b
  bn : b < 1 - a
  q0 : 0 < q
  q4 : q < 0.418
  P0 : 0 < P
  Pp : P ≤ (1-a)/1.30
  w0 : 0 < w
  wu : w ≤ u
  u1 : u < 1
  Pw : P * (2 * P) ^ (b / (1 - b)) ≤ w
  wP : w ≤ P * q ^ (-(1/9) : ℝ)
  M0 : 0 < M
  M4 : M ≤ 4
  Mb0 : 0 ≤ Mb
  Mbl : Mb ≤ M ^ b
  M2 : M ≤ 1 - 2 * (1 - u) * (1 - w) / (2 - u - w) + P * max 1 M ^ b + q * max 1 M ^ a
  I1 : q * (2 - u - w) ≤ M ^ (1 - a) * (1 - u)
  Ml : M ≤ 1 + P * Mb + (P * Mb + 2 * w - 1) * ((1 - u) / (1 - w))

/-! ### the tilted means -/

lemma s10t_Pmax {a b q P u w M Mb : ℝ} (H : s10t_Pt a b q P u w M Mb) : P ≤ 0.07693 := by
  refine H.Pp.trans ?_
  rw [div_le_iff₀ (by norm_num)]; have := H.ha; linarith

lemma s10t_b1 {a b q P u w M Mb : ℝ} (H : s10t_Pt a b q P u w M Mb) : b ≤ 0.10 := by
  have := H.bn; have := H.ha; linarith

lemma s10t_Mbl4 {a b q P u w M Mb : ℝ} (H : s10t_Pt a b q P u w M Mb) : (4:ℝ) ^ b ≤ 1.15 ∧ M ^ b ≤ 4 ^ b := by
  refine ⟨?_, rpow_le_rpow H.M0.le H.M4 H.b0.le⟩
  refine (rpow_le_rpow_of_exponent_le (by norm_num) (s10t_b1 H)).trans ?_
  refine s10t_pow_le (by norm_num) (by norm_num) ?_
  have e : log 4 = 2 * log 2 := by
    rw [show (4:ℝ) = 2^2 by norm_num, log_pow]; norm_num
  have h2 := log_two_lt_d9
  have l : (0.1390:ℝ) ≤ log 1.15 := s10t_le_log (by rw [abs_of_nonneg (by norm_num)]; norm_num)
    (by rw [abs_of_nonneg (by norm_num : (0:ℝ) ≤ 0.1390)]; norm_num)
  rw [e]; linarith

/-- `M^n ≤ N` from `M ≤ x` -/
lemma s10t_Mn {M n x N : ℝ} (M0 : 0 < M) (Mx : M ≤ x) (n0 : 0 ≤ n) (N0 : 0 < N) (h : n * log x ≤ log N) : M ^ n ≤ N :=
  (rpow_le_rpow M0.le Mx n0).trans (s10t_pow_le (lt_of_lt_of_le M0 Mx) N0 h)

/-- `M₁ⁿ ≤ 1.016` at every height -/
lemma s10t_M_all {a b q P u w M Mb : ℝ} (H : s10t_Pt a b q P u w M Mb) : M ^ (1 - a) ≤ 1.016 := by
  have n0 : 0.07 ≤ 1 - a := by have := H.ha'; linarith
  have n1 : 1 - a ≤ 0.10 := by have := H.ha; linarith
  have Pm := s10t_Pmax H
  have B := s10t_Mbl4 H
  have main : M ≤ 1.146 := by
    by_cases c : q ≤ 0.05
    · rcases le_or_gt M 1 with h | h
      · linarith
      have M1 : max (1:ℝ) M = M := max_eq_right h.le
      have h2 := H.M2
      rw [M1] at h2
      have Mb' : M ^ b ≤ 1.15 := B.2.trans B.1
      have Ma : M ^ a ≤ M := by
        conv_rhs => rw [← rpow_one M]
        exact rpow_le_rpow_of_exponent_le h.le (by have := H.ha'; linarith)
      have g : 0 ≤ 2 * (1 - u) * (1 - w) / (2 - u - w) := by
        have := H.u1; have := H.wu
        exact div_nonneg (mul_nonneg (mul_nonneg (by norm_num) (by linarith)) (by linarith)) (by linarith)
      have h3 := mul_le_mul Pm Mb' (rpow_nonneg H.M0.le _) (by norm_num)
      have h4 := mul_le_mul c Ma (rpow_nonneg H.M0.le _) (by norm_num)
      linarith
    · have c' := (not_le.1 c).le
      have wl : w ≤ 1.40 * P := by
        have r := s10t_rp H.q0 (by norm_num : (0:ℝ) < 1.40) (le_trans (by norm_num : (1:ℝ) ≤ 0.05 * 1.40^9)
          (mul_le_mul_of_nonneg_right c' (by norm_num)))
        have := mul_le_mul_of_nonneg_left r H.P0.le
        linarith [H.wP]
      have Mb' : Mb ≤ 1.15 := H.Mbl.trans (B.2.trans B.1)
      have h3 := mul_le_mul H.P0.le Mb' H.Mb0 H.P0.le
      have h4 : P * Mb ≤ 0.07693 * 1.15 := mul_le_mul Pm Mb' H.Mb0 (by norm_num)
      have R0 : 0 ≤ (1 - u) / (1 - w) := by
        have := H.u1; have := H.wu; exact div_nonneg (by linarith) (by linarith)
      have neg : P * Mb + 2 * w - 1 ≤ 0 := by linarith
      have := mul_nonpos_of_nonpos_of_nonneg neg R0
      linarith [H.Ml]
  refine s10t_Mn H.M0 main (by linarith) (by norm_num) ?_
  have l1 : log 1.146 ≤ (0.1366:ℝ) := s10t_log_le (by rw [abs_of_nonneg (by norm_num)]; norm_num) (by norm_num)
    (by rw [abs_of_nonneg (by norm_num : (0:ℝ) ≤ 0.1366)]; norm_num)
  have l2 : (0.0158:ℝ) ≤ log 1.016 := s10t_le_log (by rw [abs_of_nonneg (by norm_num)]; norm_num)
    (by rw [abs_of_nonneg (by norm_num : (0:ℝ) ≤ 0.0158)]; norm_num)
  have := mul_le_mul n1 l1 (log_nonneg (by norm_num)) (by norm_num)
  linarith

/-- `R = g/ℓ ≥ i/(1-i)` in the form `i (g+ℓ) ≤ g` -/
lemma s10t_I {a b q P u w M Mb i N : ℝ} (H : s10t_Pt a b q P u w M Mb) (N0 : 0 < N) (MN : M ^ (1 - a) ≤ N)
    (h : i * N ≤ q) : i * (2 - u - w) ≤ 1 - u := by
  have u1 := H.u1
  have wu := H.wu
  have s : 0 ≤ 2 - u - w := by linarith
  have h1 := mul_le_mul_of_nonneg_right h s
  have h2 := H.I1
  have h3 := mul_le_mul_of_nonneg_right MN (show 0 ≤ 1 - u by linarith)
  have : N * (i * (2 - u - w)) ≤ N * (1 - u) := by linarith
  exact le_of_mul_le_mul_left this N0

/-- `g/ℓ ≥ r` -/
lemma s10t_R {u w i r : ℝ} (u1 : u < 1) (wu : w ≤ u) (i1 : i < 1) (hI : i * (2 - u - w) ≤ 1 - u) (hr : r * (1 - i) ≤ i) :
    r * (1 - w) ≤ 1 - u := by
  have l0 : 0 ≤ 1 - w := by linarith
  have h := mul_le_mul_of_nonneg_right hr l0
  have k : (1 - i) * (r * (1 - w)) ≤ (1 - i) * (1 - u) := by nlinarith only [h, hI]
  exact le_of_mul_le_mul_left k (by linarith)

/-- `M₁ < 1`, hence the sharper (4), at `q ≥ .30` -/
lemma s10t_M30 {a b q P u w M Mb : ℝ} (H : s10t_Pt a b q P u w M Mb) (c : 0.30 ≤ q) :
    M ≤ 1 ∧ M ≤ 1 + P - (1 - 3.29 * P) * (q / (1 - q)) ∧
      ∀ r : ℝ, r * (1 - w) ≤ 1 - u → M ≤ 1 + P - (1 - 3.29 * P) * r := by
  have n0 : 0.07 ≤ 1 - a := by have := H.ha'; linarith
  have Pm := s10t_Pmax H
  have B := s10t_Mbl4 H
  have u1 := H.u1
  have wu := H.wu
  have l0 : 0 < 1 - w := by linarith
  have q1 : q < 1 := by have := H.q4; linarith
  have wl : w ≤ 1.144 * P := by
    have r := s10t_rp H.q0 (by norm_num : (0:ℝ) < 1.144) (le_trans (by norm_num : (1:ℝ) ≤ 0.30 * 1.144^9)
      (mul_le_mul_of_nonneg_right c (by norm_num)))
    have := mul_le_mul_of_nonneg_left r H.P0.le
    linarith [H.wP]
  set R := (1 - u) / (1 - w) with hR
  have Rl : ∀ i r : ℝ, i < 1 → i * (2 - u - w) ≤ 1 - u → r * (1 - i) ≤ i → r ≤ R := by
    intro i r i1 hI hr
    rw [hR, le_div_iff₀ l0]; exact s10t_R u1 wu i1 hI hr
  have I1 := s10t_I H (i := q/1.016) (by norm_num) (s10t_M_all H) (by norm_num)
  have R0 : 0.41 ≤ R := by
    refine Rl _ _ (by rw [div_lt_one (by norm_num)]; linarith) I1 ?_
    have e : q/1.016 = q * (125/127) := by ring
    rw [e]; linarith
  have Mbu : Mb ≤ 1.15 := H.Mbl.trans (B.2.trans B.1)
  have PMb : P * Mb ≤ 0.07693 * 1.15 := mul_le_mul Pm Mbu H.Mb0 (by norm_num)
  have M1 : M < 1 := by
    have neg : P * Mb + 2 * w - 1 ≤ -0.735 := by linarith
    have h1 := mul_le_mul_of_nonneg_right neg (show 0 ≤ R by linarith)
    have := H.Ml
    rw [← hR] at this
    linarith
  have Mb1 : Mb ≤ 1 := H.Mbl.trans (rpow_le_one H.M0.le M1.le H.b0.le)
  have I2 := s10t_I H (i := q) (N := 1) one_pos (rpow_le_one H.M0.le M1.le (by linarith)) (by linarith)
  have R1 : q/(1-q) ≤ R := by
    refine Rl q _ q1 I2 (le_of_eq ?_)
    have : 1 - q ≠ 0 := by linarith
    field_simp
  have gen : ∀ r : ℝ, r ≤ R → M ≤ 1 + P - (1 - 3.29 * P) * r := by
    intro r hr
    have P0 := H.P0
    have h2 : P * Mb ≤ P := by
      have := mul_le_mul_of_nonneg_left Mb1 H.P0.le; linarith
    have h3 : (P * Mb + 2 * w - 1) * R ≤ (3.29 * P - 1) * R := mul_le_mul_of_nonneg_right (by linarith) (by linarith)
    have h4 := mul_le_mul_of_nonneg_left hr (show 0 ≤ 1 - 3.29 * P by linarith)
    have := H.Ml
    rw [← hR] at this
    linarith
  refine ⟨M1.le, gen _ R1, fun r hr => gen r (by rw [hR, le_div_iff₀ l0]; exact hr)⟩
/-- `M₁ⁿ ≤ .986` at `q ≥ .30` -/
lemma s10t_M986 {a b q P u w M Mb : ℝ} (H : s10t_Pt a b q P u w M Mb) (c : 0.30 ≤ q) : M ^ (1 - a) ≤ 0.986 := by
  have n0 : 0.07 ≤ 1 - a := by have := H.ha'; linarith
  have Pm := s10t_Pmax H
  have h := (s10t_M30 H c).2.1
  have q1 : q < 1 := by have := H.q4; linarith
  have r : 3/7 ≤ q/(1-q) := by rw [le_div_iff₀ (by linarith)]; linarith
  have M1 : M ≤ 0.757 := by
    have := mul_le_mul_of_nonneg_left r (show 0 ≤ 1 - 3.29 * P by linarith)
    linarith
  refine (rpow_le_rpow_of_exponent_ge H.M0 (by linarith) n0).trans ?_
  refine s10t_Mn H.M0 M1 (by norm_num) (by norm_num) ?_
  have l1 : log 0.757 ≤ (-0.278:ℝ) := s10t_log_le (by rw [abs_neg, abs_of_nonneg (by norm_num)]; norm_num) (by norm_num)
    (by rw [abs_neg, abs_of_nonneg (by norm_num : (0:ℝ) ≤ 0.278)]; norm_num)
  have l2 : (-0.0142:ℝ) ≤ log 0.986 := s10t_le_log (by rw [abs_neg, abs_of_nonneg (by norm_num)]; norm_num)
    (by rw [abs_neg, abs_of_nonneg (by norm_num : (0:ℝ) ≤ 0.0142)]; norm_num)
  linarith

/-- `M₁ⁿ ≤ .966` at `q ≥ .38`, first `.968` from `R ≥ .38/.62`, then `R ≥ .38/(.968-.38)` -/
lemma s10t_M966 {a b q P u w M Mb : ℝ} (H : s10t_Pt a b q P u w M Mb) (c : 0.38 ≤ q) : M ^ (1 - a) ≤ 0.966 := by
  have n0 : 0.07 ≤ 1 - a := by have := H.ha'; linarith
  have Pm := s10t_Pmax H
  have h := s10t_M30 H (show 0.30 ≤ q by linarith)
  have q4 := H.q4
  have q1 : q < 1 := by linarith
  have r : 19/31 ≤ q/(1-q) := by rw [le_div_iff₀ (by linarith)]; linarith
  have M1 : M ≤ 0.62 := by
    have := mul_le_mul (show 0.746 ≤ 1 - 3.29 * P by linarith) r (by norm_num) (by linarith)
    have := h.2.1
    linarith
  have first : M ^ (1 - a) ≤ 0.968 := by
    refine (rpow_le_rpow_of_exponent_ge H.M0 h.1 n0).trans ?_
    refine s10t_Mn H.M0 M1 (by norm_num) (by norm_num) ?_
    have l1 : log 0.62 ≤ (-0.478:ℝ) := s10t_log_le (by rw [abs_neg, abs_of_nonneg (by norm_num)]; norm_num) (by norm_num)
      (by rw [abs_neg, abs_of_nonneg (by norm_num : (0:ℝ) ≤ 0.478)]; norm_num)
    have l2 : (-0.0326:ℝ) ≤ log 0.968 := s10t_le_log (by rw [abs_neg, abs_of_nonneg (by norm_num)]; norm_num)
      (by rw [abs_neg, abs_of_nonneg (by norm_num : (0:ℝ) ≤ 0.0326)]; norm_num)
    linarith
  have I := s10t_I H (i := q/0.968) (by norm_num) first (le_of_eq (by field_simp))
  have ei : q/0.968 = q * (125/121) := by ring
  have i1 : q/0.968 < 1 := by rw [ei]; linarith
  have R2 := s10t_R (r := 0.646) H.u1 H.wu i1 I (by rw [ei]; linarith)
  have M2 : M ≤ 0.595 := by
    have := h.2.2 _ R2
    linarith
  refine (rpow_le_rpow_of_exponent_ge H.M0 h.1 n0).trans ?_
  refine s10t_Mn H.M0 M2 (by norm_num) (by norm_num) ?_
  have l1 : log 0.595 ≤ (-0.519:ℝ) := s10t_log_le (by rw [abs_neg, abs_of_nonneg (by norm_num)]; norm_num) (by norm_num)
    (by rw [abs_neg, abs_of_nonneg (by norm_num : (0:ℝ) ≤ 0.519)]; norm_num)
  have l2 : (-0.0347:ℝ) ≤ log 0.966 := s10t_le_log (by rw [abs_neg, abs_of_nonneg (by norm_num)]; norm_num)
    (by rw [abs_neg, abs_of_nonneg (by norm_num : (0:ℝ) ≤ 0.0347)]; norm_num)
  linarith

/-- (5): `(1.12q - .030) M₁ⁿ ≤ q` at `P ≤ .04`, `q ≥ .30` -/
lemma s10t_M5 {a b q P u w M Mb : ℝ} (H : s10t_Pt a b q P u w M Mb) (c : 0.30 ≤ q) (P4 : P ≤ 0.04) :
    (1.12 * q - 0.030) * M ^ (1 - a) ≤ q := by
  have n0 : 0.07 ≤ 1 - a := by have := H.ha'; linarith
  have h := (s10t_M30 H c).2.1
  have q4 := H.q4
  have q1 : 0 < 1 - q := by linarith
  set Hq := 1.908 - 0.868/(1 - q) with hH
  have MH : M ≤ Hq := by
    have r : 0 ≤ q/(1-q) := div_nonneg H.q0.le q1.le
    have r1 : q/(1-q) ≤ 1 := by rw [div_le_one q1]; linarith
    have e : Hq = 1.04 - 0.868 * (q/(1-q)) := by rw [hH]; field_simp <;> ring
    have e2 : 1 + P - (1 - 3.29 * P) * (q/(1-q)) = 1 - q/(1-q) + P * (1 + 3.29 * (q/(1-q))) := by ring
    have := mul_le_mul_of_nonneg_right P4 (show 0 ≤ 1 + 3.29 * (q/(1-q)) by linarith)
    rw [e]; linarith
  have Hp : 0 < Hq := lt_of_lt_of_le H.M0 MH
  set H0 := (1.908 - 0.868/(1 - 0.35) : ℝ) with hH0
  set k := (0.868/(1 - 0.35)^2 / H0 : ℝ) with hk
  have H00 : 0 < H0 := by rw [hH0]; norm_num
  have tang : Hq ≤ H0 - 0.868/(1-0.35)^2 * (q - 0.35) := by
    have e : H0 - 0.868/(1-0.35)^2 * (q - 0.35) - Hq = 0.868 * (q - 0.35)^2 / ((1-0.35)^2 * (1-q)) := by
      have := q1.ne'
      rw [hH0, hH]; field_simp <;> ring
    have : 0 ≤ 0.868 * (q - 0.35)^2 / ((1-0.35)^2 * (1-q)) :=
      div_nonneg (mul_nonneg (by norm_num) (sq_nonneg _)) (mul_nonneg (sq_nonneg _) q1.le)
    linarith
  have lg : log Hq ≤ log H0 - k * (q - 0.35) := by
    have h1 := log_le_sub_one_of_pos (div_pos Hp H00)
    rw [log_div Hp.ne' H00.ne'] at h1
    have h2 : Hq / H0 - 1 ≤ - (k * (q - 0.35)) := by
      have e : Hq / H0 - 1 = (Hq - H0) / H0 := by
        rw [eq_div_iff H00.ne', sub_mul, one_mul, div_mul_cancel₀ _ H00.ne']
      have e2 : - (k * (q - 0.35)) = (-(0.868/(1-0.35)^2 * (q - 0.35))) / H0 := by rw [hk]; ring
      rw [e, e2]; exact div_le_div_of_nonneg_right (by linarith) H00.le
    linarith
  have l0 : log H0 ≤ (-0.5574:ℝ) := by
    have le : H0 ≤ 0.57262 := by rw [hH0]; norm_num
    refine (log_le_log H00 le).trans ?_
    exact s10t_log_le (by rw [abs_neg, abs_of_nonneg (by norm_num)]; norm_num) (by norm_num)
      (by rw [abs_neg, abs_of_nonneg (by norm_num : (0:ℝ) ≤ 0.5574)]; norm_num)
  have kb : 3.587 ≤ k ∧ k ≤ 3.589 := by rw [hk, hH0]; constructor <;> norm_num
  set x := 0.07 * (0.5574 + k * (q - 0.35)) with hx
  have x0 : 0 ≤ x := by
    have h2 : -(0.18:ℝ) ≤ k * (q - 0.35) := by
      have h6 := mul_le_mul_of_nonneg_left (show -0.05 ≤ q - 0.35 by linarith)
        (show 0 ≤ k from le_trans (by norm_num) kb.1)
      have h7 := mul_le_mul_of_nonneg_right kb.2 (show (0:ℝ) ≤ 0.05 by norm_num)
      linarith
    rw [hx]; exact mul_nonneg (by norm_num) (by linarith)
  have Mx : M ^ (1 - a) ≤ exp (-x) := by
    have M1 := (s10t_M30 H c).1
    refine (rpow_le_rpow_of_exponent_ge H.M0 M1 n0).trans ((rpow_le_rpow H.M0.le MH (by norm_num)).trans ?_)
    rw [rpow_def_of_pos Hp, exp_le_exp, hx]
    linarith
  have ex : exp (-x) ≤ 1/(1+x) := by
    rw [exp_neg, one_div]
    exact inv_anti₀ (by linarith) (by linarith [add_one_le_exp x])
  have i0 : 0 ≤ 1.12 * q - 0.030 := by linarith
  have poly : 1.12 * q - 0.030 ≤ q * (1 + x) := by
    have h1 : 0.07 * (0.5574 + 3.587 * (q - 0.35)) * q - 0.12 * q + 0.030 ≥ 0 := by
      nlinarith only [sq_nonneg (q - 0.34), c]
    have h2 : 0.07 * (0.5574 + k * (q - 0.35)) * q ≥ 0.07 * (0.5574 + 3.587 * (q - 0.35)) * q - 0.0001 * 0.07 * 0.05 * q * 40 := by
      rcases le_total 0.35 q with h | h
      · have := mul_le_mul_of_nonneg_right kb.1 (sub_nonneg.2 h)
        have := mul_le_mul_of_nonneg_right this H.q0.le
        have := H.q0
        linarith
      · have h3 := mul_le_mul_of_nonneg_right kb.2 (sub_nonneg.2 h)
        have h4 : k * (q - 0.35) ≥ 3.587 * (q - 0.35) - 0.002 * 0.05 := by linarith
        have := mul_le_mul_of_nonneg_right h4 H.q0.le
        have := H.q0
        linarith
    have h5 : 0.07 * (0.5574 + 3.587 * (q - 0.35)) * q - 0.12 * q + 0.030 - 0.0001 * 0.07 * 0.05 * q * 40 ≥ 0 := by
      nlinarith only [sq_nonneg (q - 0.34), c, q4]
    rw [hx]; linarith
  refine (mul_le_mul_of_nonneg_left (Mx.trans ex) i0).trans ?_
  rw [mul_one_div, div_le_iff₀ (by linarith)]; exact poly

/-! ### §1: the reduction -/

lemma s10t_core {a b q P u w v σ S α j F X G : ℝ} (ha : 0.90 ≤ a) (ha' : a ≤ 0.93) (b0 : 0 < b) (bn : b < 1 - a)
    (q0 : 0 < q) (P0 : 0 < P) (k0 : 0 ≤ u - w) (S0 : S = (1-a)*q) (F0 : 0 < F)
    (FD : F ≤ 1 - q * Kj a (u - w + v) - P * Kj b (v - (a - b)))
    (vA : v = σ * ((1 - a^2) * q / Real.Gamma (2 - a))) (σ1 : σ ≤ 0.88)
    (Ge : G = 1 - a + (1 - u) + v) (G0 : 0 < G)
    (h1 : 1.261 * S^2 / F < α*P + 0.12*S*X + j*S^2)
    (hm : ∀ A B : ℝ, 1.97 * S ≤ A → A ≤ 2.01 * S → P ≤ B → B ≤ 1.042 * P →
      α*P + 0.12*S*X + j*S^2 ≤ 0.4089*P + 0.12*S*(u-w) + (σ - σ^2/2)*A*S + (σ + 2*(0.88-σ)*(1-0.2/G))*B*S
        - (0.88-σ)^2/2*(1/G-1)*A*S + 2*S/A*(1-0.04/G)*B^2) :
    s10_sign a b q P u w 1.12 v True := by
  have AB := s10t_AB (q := q) (P := P) ha ha' b0 bn q0.le P0.le
  dsimp only at AB
  obtain ⟨A1, A2, B1, B2, dB⟩ := AB
  unfold s10_sign
  simp only [if_true]
  set A := (1 - a^2) * q / Real.Gamma (2 - a) with hA
  set B := (1 - b^2) * P / Real.Gamma (2 - b) with hB
  have n0 : 0 < 1 - a := by linarith
  have Sp : 0 < S := S0 ▸ mul_pos n0 q0
  have A1' : 1.97 * S ≤ A := by rw [S0]; linarith
  have A2' : A ≤ 2.01 * S := by rw [S0]; linarith
  have A0 : 0 < A := by linarith
  have B0 : 0 ≤ B := le_trans P0.le B1
  set D := 1 - q * Kj a (u - w + v) - P * Kj b (v - (a - b)) with hD
  have D0 : 0 < D := lt_of_lt_of_le F0 FD
  refine ⟨D0, ?_⟩
  have m := hm A B A1' A2' B1 B2
  set L := 0.4089*P + 0.12*S*(u-w) + (σ - σ^2/2)*A*S + (σ + 2*(0.88-σ)*(1-0.2/G))*B*S
        - (0.88-σ)^2/2*(1/G-1)*A*S + 2*S/A*(1-0.04/G)*B^2 with hL
  have Lb : 1.261 * S^2 / F < L := lt_of_lt_of_le h1 m
  have e1 : (2 - 1.12) * A + 2 * B - v = (0.88 - σ) * A + 2 * B := by rw [vA]; ring
  rw [← Ge, e1]
  have d2 : 0 ≤ 2 * (1 - (a - b)) * B ∧ 2 * (1 - (a - b)) * B ≤ 0.4 * B := by
    have h1 : 0 ≤ 1 - (a - b) := by linarith
    have h2 : 1 - (a - b) ≤ 0.2 := by linarith
    have h3 := mul_le_mul_of_nonneg_right h2 B0
    exact ⟨mul_nonneg (mul_nonneg (by norm_num) h1) B0, by linarith⟩
  have x0 : 0 ≤ (0.88 - σ) * A := mul_nonneg (by linarith) A0.le
  have sqb : ((0.88 - σ) * A + 2 * B - 2 * (a - b) * B)^2 ≤ ((0.88 - σ) * A + 0.4 * B)^2 := by
    have e : (0.88 - σ) * A + 2 * B - 2 * (a - b) * B = (0.88 - σ) * A + 2 * (1 - (a - b)) * B := by ring
    rw [e]
    exact pow_le_pow_left₀ (by linarith [d2.1]) (by linarith [d2.2]) 2
  have sq2 := div_le_div_of_nonneg_right sqb G0.le
  have idn : 2 * ((a - b) * B + (1.12 - 1) * (u - w) * A + v * (A + B) - v^2/2)
      + (((0.88 - σ) * A + 2 * B)^2 - ((0.88 - σ) * A + 0.4 * B)^2 / G)
      = 2 * A / S * L + (2 * ((a - b) * B) - 2 * A / S * (0.4089 * P)) := by
    rw [hL, vA]; have := A0.ne'; have := Sp.ne'; have := G0.ne'; field_simp <;> ring
  have rest : 0 ≤ 2 * ((a - b) * B) - 2 * A / S * (0.4089 * P) := by
    have h1 : 2 * A / S ≤ 4.02 := by rw [div_le_iff₀ Sp]; linarith
    have h2 := mul_le_mul_of_nonneg_right h1 (show 0 ≤ 0.4089 * P from mul_nonneg (by norm_num) P0.le)
    linarith
  have AS : 0 < 2 * A / S := div_pos (by linarith) Sp
  have big : 2 * A / S * (1.261 * S^2 / F) < 2 * A / S * L := mul_lt_mul_of_pos_left Lb AS
  have e2 : 2 * A / S * (1.261 * S^2 / F) = 2.522 * A * S / F := by
    have := Sp.ne'; have := F0.ne'; field_simp <;> ring
  have lhs : 1.12^2 * A^2 / D ≤ 2.522 * A * S / F := by
    have h1 : 1.12^2 * A^2 / D ≤ 1.12^2 * A^2 / F :=
      div_le_div_of_nonneg_left (mul_nonneg (by norm_num) (sq_nonneg _)) F0 FD
    refine h1.trans (div_le_div_of_nonneg_right ?_ F0.le)
    nlinarith only [mul_le_mul_of_nonneg_left A2' A0.le, mul_pos A0 Sp]
  have goal : 1.12^2 * A^2 / D < 2 * ((a - b) * B + (1.12 - 1) * (u - w) * A + v * (A + B) - v^2/2)
      + (((0.88 - σ) * A + 2 * B)^2 - ((0.88 - σ) * A + 2 * B - 2 * (a - b) * B)^2 / G) := by
    refine lhs.trans_lt ?_
    linarith
  exact goal

lemma s10t_main {P S A B σ G α j β γ κ X k : ℝ} (S0 : 0 ≤ S) (P0 : 0 ≤ P)
    (h1 : j * S ≤ ((σ - σ^2/2) - (0.88-σ)^2/2*(1/G-1)) * A)
    (h2 : β * P ≤ (σ + 2*(0.88-σ)*(1-0.2/G)) * B)
    (h3 : γ * P^2 ≤ 2*S/A*(1-0.04/G)*B^2)
    (h4 : 0.12 * S * (X - k) ≤ κ * P)
    (h5 : α + κ ≤ 0.4089 + β * S + γ * P) :
    α*P + 0.12*S*X + j*S^2 ≤ 0.4089*P + 0.12*S*k + (σ - σ^2/2)*A*S + (σ + 2*(0.88-σ)*(1-0.2/G))*B*S
        - (0.88-σ)^2/2*(1/G-1)*A*S + 2*S/A*(1-0.04/G)*B^2 := by
  have a := mul_le_mul_of_nonneg_right h1 S0
  have b := mul_le_mul_of_nonneg_right h2 S0
  have c := mul_le_mul_of_nonneg_right h5 P0
  nlinarith only [a, b, c, h3, h4]

/-! ### §2, §3 -/

/-- monotonicity of `j/(2-j)` with the value at `K + v` -/
lemma s10t_z {i v j : ℝ} (i0 : i ≤ 1/2) (i00 : 0 ≤ i) (v0 : 0 ≤ v) (d : v * (1 - i) < 1)
    (jl : j ≤ (1 - 2*i)/(1 - i) + v) (j2 : (1 - 2*i)/(1 - i) + v < 2) :
    max (j/(2-j)) 0 ≤ 1 - 2*i + 2*v*(1-i)^2/(1 - v*(1-i)) := by
  have i1 : 0 < 1 - i := by linarith
  have den : 0 < 1 - v*(1-i) := by linarith
  have c0 : 0 ≤ 2*v*(1-i)^2/(1 - v*(1-i)) :=
    div_nonneg (mul_nonneg (mul_nonneg (by norm_num) v0) (sq_nonneg _)) den.le
  refine max_le ?_ (by linarith)
  set y := (1 - 2*i)/(1 - i) + v with hy
  have h1 : j/(2-j) ≤ y/(2-y) := by
    rw [div_le_div_iff₀ (by linarith) (by linarith)]; linarith
  refine h1.trans (le_of_eq ?_)
  have e2 : 2 - y = (1 - v*(1-i))/(1-i) := by rw [hy]; field_simp <;> ring
  have e3 : y = (1 - 2*i + v*(1-i))/(1-i) := by rw [hy]; field_simp <;> ring
  rw [e2, e3, div_div_div_cancel_right₀ i1.ne']
  have := den.ne'
  field_simp <;> ring

/-- `X = u - D w ≤ K` -/
lemma s10t_X {u w i D : ℝ} (wu : w ≤ u) (u1 : u < 1) (w0 : 0 < w) (h : 0 ≤ i) (i1 : i < 1/2) (hI : i * (2 - u - w) ≤ 1 - u)
    (hD : i/(1-i) ≤ D) : u - D*w ≤ (1 - 2*i)/(1 - i) ∧ u - w ≤ (1 - 2*i)/(1 - i) := by
  have i1' : 0 < 1 - i := by linarith
  set r := i/(1-i) with hr
  have r1 : r ≤ 1 := by rw [hr, div_le_one i1']; linarith
  have e : (1 - 2*i)/(1 - i) = 1 - r := by rw [hr]; field_simp <;> ring
  have g := s10t_R u1 wu (by linarith : i < 1) hI (le_of_eq (by rw [hr]; field_simp) : r * (1 - i) ≤ i)
  have Dw := mul_le_mul_of_nonneg_right hD w0.le
  have rw' := mul_le_mul_of_nonneg_left (show w ≤ 1 by linarith) (show 0 ≤ 1 - r by linarith)
  rw [e]; constructor
  · linarith
  · have h2 := mul_nonneg (sub_nonneg.2 r1) w0.le
    linarith

end
end Smol1
