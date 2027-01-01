import Pos.R7P5
import Pos.R6h
import Pos.R6g
import Pos.R8
/-! R7: the profile facts used by the scalar comparisons (paper, the lines before section 1),
and the shift ranges of section 1. -/
open Real Set MeasureTheory
namespace Smol1
noncomputable section

/-- `Z*_a ≤ .48` on `[.55, .60]` -/
lemma r7_Z48 {a : ℝ} (h : 0.55 ≤ a) (h' : a ≤ 0.6) : r6Z a ≤ 0.48 := by
  obtain ⟨F, hF⟩ : ∃ F : ℝ → ℝ, F = fun a => a * log a + (1 - a) * log (1 - a) + (log 9 - a * log 16 - (1 - a) * log 5) :=
    ⟨_, rfl⟩
  have eZ : ∀ x : ℝ, 0 < x → x < 1 → r6Z x = exp (F x) := by
    intro x x0 x1
    have n0 : 0 < 1 - x := by linarith
    unfold r6Z
    rw [hF, rpow_def_of_pos (by positivity), rpow_def_of_pos (by positivity),
      log_div x0.ne' (by norm_num), log_div n0.ne' (by norm_num)]
    conv_lhs => rw [← exp_log (show (0:ℝ) < 9 by norm_num)]
    rw [← exp_add, ← exp_add]
    congr 1; ring
  have p : ∀ x : ℝ, x = 0.55 ∨ x = 0.6 → F x ≤ log 0.48 := by
    intro x hx
    have x0 : 0 < x := by rcases hx with rfl | rfl <;> norm_num
    have x1 : x < 1 := by rcases hx with rfl | rfl <;> norm_num
    rw [le_log_iff_exp_le (by norm_num), ← eZ x x0 x1]
    rcases hx with rfl | rfl
    · refine le_of_pow_le_pow_left₀ (n := 20) (by norm_num) (by norm_num) ?_
      unfold r6Z
      rw [mul_pow, mul_pow, ← rpow_mul_natCast (by norm_num), ← rpow_mul_natCast (by norm_num),
        show (0.55:ℝ) * ((20:ℕ):ℝ) = ((11:ℕ):ℝ) by norm_num, show (1 - 0.55:ℝ) * ((20:ℕ):ℝ) = ((9:ℕ):ℝ) by norm_num,
        rpow_natCast, rpow_natCast]
      norm_num
    · refine le_of_pow_le_pow_left₀ (n := 5) (by norm_num) (by norm_num) ?_
      unfold r6Z
      rw [mul_pow, mul_pow, ← rpow_mul_natCast (by norm_num), ← rpow_mul_natCast (by norm_num),
        show (0.6:ℝ) * ((5:ℕ):ℝ) = ((3:ℕ):ℝ) by norm_num, show (1 - 0.6:ℝ) * ((5:ℕ):ℝ) = ((2:ℕ):ℝ) by norm_num,
        rpow_natCast, rpow_natCast]
      norm_num
  have a0 : 0 < a := by linarith
  have a1 : a < 1 := by linarith
  rw [eZ a a0 a1, ← exp_log (show (0:ℝ) < 0.48 by norm_num), exp_le_exp]
  obtain ⟨s, hs⟩ : ∃ s : ℝ, s = (a - 0.55) / 0.05 := ⟨_, rfl⟩
  have s0 : 0 ≤ s := by rw [hs]; exact div_nonneg (by linarith) (by norm_num)
  have s1 : s ≤ 1 := by rw [hs, div_le_one (by norm_num)]; linarith
  have ea : a = (1 - s) * 0.55 + s * 0.6 := by rw [hs]; ring
  have en : 1 - a = (1 - s) * (1 - 0.55) + s * (1 - 0.6) := by rw [ea]; ring
  have c1 := Real.convexOn_mul_log.2 (show (0.55:ℝ) ∈ Ici 0 by norm_num) (show (0.6:ℝ) ∈ Ici 0 by norm_num)
    (sub_nonneg.2 s1) s0 (sub_add_cancel 1 s)
  have c2 := Real.convexOn_mul_log.2 (show (1 - 0.55:ℝ) ∈ Ici 0 by norm_num) (show (1 - 0.6:ℝ) ∈ Ici 0 by norm_num)
    (sub_nonneg.2 s1) s0 (sub_add_cancel 1 s)
  simp only [smul_eq_mul] at c1 c2
  rw [← ea] at c1
  rw [← en] at c2
  have p0 := mul_le_mul_of_nonneg_left (p 0.55 (Or.inl rfl)) (sub_nonneg.2 s1)
  have p1 := mul_le_mul_of_nonneg_left (p 0.6 (Or.inr rfl)) s0
  have lin : F a = a * log a + (1 - a) * log (1 - a) + (1 - s) * (F 0.55 - (0.55 * log 0.55 + (1 - 0.55) * log (1 - 0.55)))
      + s * (F 0.6 - (0.6 * log 0.6 + (1 - 0.6) * log (1 - 0.6))) := by
    simp only [hF]; rw [ea]; ring
  linarith only [lin, c1, c2, p0, p1]

/-- the ceiling `q < .48` -/
lemma r7_Q48 {a b : ℝ} {φ : ℝ → ℝ} (hb : 0 < b) (hab : b < a) (hs : a + b < 1) (p : Pr a b φ) (t : ℝ)
    (h : 0.55 ≤ a) (h' : a ≤ 0.6) : Qp a b (dens φ) t ≤ 0.48 := by
  have P := p.wp
  have := P.sfin
  have a0 : 0 < a := hb.trans hab
  have a1 : a < 1 := by linarith
  have ia : HasMom (dens φ) (1 + a) := ad_mom hb hab hs P (by linarith) (by linarith)
  have s0 := exp_pos t
  have A0 := ra_tr_pos P s0 ia
  have c := ad_ceil hb hab hs P s0 a0.le a1.le (fun v v0 => r6_ceil v0 a0 a1)
  have H : Tr (dens φ) b (exp t) ≤ r6Z a * exp t ^ a := by
    refine le_of_mul_le_mul_left ?_ A0
    linarith
  rw [ad_Qp, div_le_iff₀ (rpow_pos_of_pos s0 a)]
  exact H.trans (mul_le_mul_of_nonneg_right (r7_Z48 h h') (rpow_nonneg s0.le _))

/-- `Γ(2-b) ≥ .884` for `.1 ≤ b ≤ .45` -/
lemma r7_Gb {b : ℝ} (h : 0.1 ≤ b) (h' : b ≤ 0.45) : 0.884 ≤ Gamma (2 - b) := by
  rcases le_total 0.35 b with c | c
  · exact Gamma_ge (by linarith) (by linarith)
  rcases le_total 0.2 b with c2 | c2
  · refine le_trans ?_ (r6_Gb c2 (by linarith))
    have e : exp (-0.117) = exp (-0.0585) ^ 2 := by rw [sq, ← exp_add]; norm_num
    have := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 1 + -0.0585) (show (1:ℝ) + -0.0585 ≤ exp (-0.0585) by rw [add_comm]; exact add_one_le_exp _) 2
    rw [e]
    refine le_trans ?_ this
    norm_num
  · have x0 : (0:ℝ) < 2 - b := by linarith
    have G : 0 < Gamma (2 - b) := Gamma_pos_of_pos x0
    have e52 : Gamma (5 / 2) = 3 / 2 * Gamma (3 / 2) := by
      rw [show (5:ℝ) / 2 = 3 / 2 + 1 by norm_num, Gamma_add_one (by norm_num)]
    have G2 : lG 2 = 0 := by unfold lG; simp [Gamma_two]
    have G5 : lG (5 / 2) ≤ 0.2852 := by
      unfold lG
      rw [e52]
      have hi := Gamma32.2
      have p : 0 < Gamma (3 / 2) := Gamma_pos_of_pos (by norm_num)
      refine (log_le_log (mul_pos (by norm_num) p) (show 3 / 2 * Gamma (3 / 2) ≤ 1.32945 by linarith)).trans ?_
      exact r8_lg' (r := 0.2852) (by norm_num) 0 (by norm_num) (by norm_num)
        (by norm_num [Finset.sum_range_succ, Nat.factorial])
    have t : 0 ≤ 2 * b := by linarith
    have cv := lG_conv.2 (show (2 - b : ℝ) ∈ Ioi 0 from x0) (show (5 / 2 : ℝ) ∈ Ioi 0 by norm_num)
      (show 0 ≤ (1 / 2 : ℝ) / (1 / 2 + b) by positivity) (show 0 ≤ b / (1 / 2 + b) by
        exact div_nonneg (by linarith) (by linarith))
      (by field_simp)
    have e2 : (1 / 2 : ℝ) / (1 / 2 + b) * (2 - b) + b / (1 / 2 + b) * (5 / 2) = 2 := by
      have : (1 / 2 + b) ≠ 0 := by linarith
      field_simp; ring
    simp only [smul_eq_mul] at cv
    rw [e2, G2] at cv
    have L : -(2 * b * lG (5 / 2)) ≤ lG (2 - b) := by
      have s : (0:ℝ) < 1 / 2 + b := by linarith
      have m := mul_le_mul_of_nonneg_left cv s.le
      have e3 : (1 / 2 + b) * (1 / 2 / (1 / 2 + b) * lG (2 - b) + b / (1 / 2 + b) * lG (5 / 2))
          = 1 / 2 * lG (2 - b) + b * lG (5 / 2) := by field_simp
      rw [e3, mul_zero] at m
      linarith
    have L2 : -0.115 ≤ lG (2 - b) := by
      have := mul_le_mul_of_nonneg_left G5 t
      linarith
    have : exp (-0.115) ≤ Gamma (2 - b) := by
      rw [← exp_log G]; exact exp_le_exp.2 L2
    refine le_trans ?_ this
    have e : exp (-0.115) = exp (-0.0575) ^ 2 := by rw [sq, ← exp_add]; norm_num
    have := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 1 + -0.0575) (show (1:ℝ) + -0.0575 ≤ exp (-0.0575) by rw [add_comm]; exact add_one_le_exp _) 2
    rw [e]
    refine le_trans ?_ this
    norm_num

/-- `w ≥ q^{5/2}` -/
lemma r7_wq {a b q P w : ℝ} (ha : 0.55 ≤ a) (ha' : a ≤ 0.6) (hb : 0.1 ≤ b) (hab : b < a) (h2 : 2 * a - 1 ≤ b)
    (hs : a + b < 1) (q0 : 0 < q) (q1 : q ≤ 0.48) (P0 : 0 < P)
    (T : (1 - a) / (1 - b) * (q / 0.48) ^ ((a - b) / (1 - a)) * q ≤ P) (Pw : P * (2 * P) ^ (b / (1 - b)) ≤ w) :
    q ^ (2.5:ℝ) ≤ w := by
  have n0 : 0 < 1 - a := by linarith
  have m0 : 0 < 1 - b := by linarith
  obtain ⟨v, hv⟩ : ∃ v, v = (a - b) / (1 - a) := ⟨_, rfl⟩
  have v0 : 0 ≤ v := by rw [hv]; exact div_nonneg (by linarith) n0.le
  have v1 : v ≤ 1 := by rw [hv, div_le_one n0]; linarith
  have enm : (1 - a) / (1 - b) = (1 + v)⁻¹ := by
    have := n0.ne'; have := m0.ne'
    have e : 1 + v = (1 - b) / (1 - a) := by rw [hv]; field_simp; ring
    rw [e, inv_div]
  rw [← hv, enm] at T
  have em : 1 / (1 - b) + v / (1 - b) = 1 / (1 - a) := by
    rw [hv]; have := n0.ne'; have := m0.ne'; field_simp; ring
  -- `2^b (n/m) (1/.48)^v ≥ 1`
  have key : 1 ≤ (2:ℝ) ^ b * ((1 + v)⁻¹ * (0.48:ℝ) ^ (-v)) := by
    have h1 : 1.0716 ≤ (2:ℝ) ^ b := by
      refine le_trans ?_ (rpow_le_rpow_of_exponent_le one_le_two hb)
      refine le_of_pow_le_pow_left₀ (n := 10) (by norm_num) (rpow_nonneg (by norm_num) _) ?_
      rw [← rpow_natCast ((2:ℝ) ^ (0.1:ℝ)), ← rpow_mul (by norm_num), show (0.1:ℝ) * ((10:ℕ):ℝ) = 1 by norm_num,
        rpow_one]
      norm_num
    have L : 0.7339 ≤ -log (0.48:ℝ) := by
      have e : log (0.48:ℝ) = -log (25 / 12) := by rw [← log_inv]; norm_num
      have h : (0.7339:ℝ) ≤ log (25 / 12) :=
        r8_lg (r := 0.7339) (by norm_num) 0 (by norm_num) (by norm_num) (by norm_num)
          (by norm_num [Finset.sum_range_succ, Nat.factorial])
      linarith
    have h2 : 1 + 0.7339 * v + (0.7339 * v) ^ 2 / 2 ≤ (0.48:ℝ) ^ (-v) := by
      rw [rpow_def_of_pos (by norm_num)]
      refine (quadratic_le_exp_of_nonneg (by linarith)).trans (exp_le_exp.2 ?_)
      have := mul_le_mul_of_nonneg_right L v0
      linarith
    have p : 0 ≤ 1 + 0.7339 * v + (0.7339 * v) ^ 2 / 2 := by
      have := sq_nonneg (0.7339 * v); linarith
    have m := mul_le_mul h1 h2 p (rpow_nonneg (by norm_num) _)
    have poly : 1 + v ≤ 1.0716 * (1 + 0.7339 * v + (0.7339 * v) ^ 2 / 2) := by
      nlinarith only [sq_nonneg (v - 0.37)]
    have e : (2:ℝ) ^ b * ((1 + v)⁻¹ * (0.48:ℝ) ^ (-v)) = (2:ℝ) ^ b * (0.48:ℝ) ^ (-v) / (1 + v) := by ring
    rw [e, le_div_iff₀ (by linarith)]
    linarith only [poly, m]
  have c48 : (0:ℝ) < 0.48 := by norm_num
  have eT : (1 + v)⁻¹ * (q / 0.48) ^ v * q = ((1 + v)⁻¹ * (0.48:ℝ) ^ (-v)) * q ^ (1 + v) := by
    rw [div_rpow q0.le c48.le, rpow_neg c48.le, rpow_add q0, rpow_one]; ring
  rw [eT] at T
  obtain ⟨c, hc⟩ : ∃ c, c = (1 + v)⁻¹ * (0.48:ℝ) ^ (-v) := ⟨_, rfl⟩
  rw [← hc] at T key
  have c0 : 0 < c := by rw [hc]; exact mul_pos (inv_pos.2 (by linarith)) (rpow_pos_of_pos c48 _)
  have ew : P * (2 * P) ^ (b / (1 - b)) = (2:ℝ) ^ (b / (1 - b)) * P ^ (1 / (1 - b)) := by
    have e1 : 1 / (1 - b) = 1 + b / (1 - b) := by have := m0.ne'; field_simp; ring
    rw [mul_rpow (by norm_num) P0.le, e1, rpow_add P0, rpow_one]; ring
  rw [ew] at Pw
  have Q0 : 0 < c * q ^ (1 + v) := mul_pos c0 (rpow_pos_of_pos q0 _)
  have mono : (c * q ^ (1 + v)) ^ (1 / (1 - b)) ≤ P ^ (1 / (1 - b)) := rpow_le_rpow Q0.le T (by positivity)
  have e2 : (c * q ^ (1 + v)) ^ (1 / (1 - b)) = c ^ (1 / (1 - b)) * q ^ (1 / (1 - a)) := by
    rw [mul_rpow c0.le (rpow_nonneg q0.le _), ← rpow_mul q0.le, show (1 + v) * (1 / (1 - b)) = 1 / (1 - a) by
      rw [← em]; ring]
  have e3 : (2:ℝ) ^ (b / (1 - b)) * c ^ (1 / (1 - b)) = ((2:ℝ) ^ b * c) ^ (1 / (1 - b)) := by
    rw [mul_rpow (rpow_nonneg (by norm_num) _) c0.le, ← rpow_mul (by norm_num)]
    congr 2; ring
  have one : 1 ≤ ((2:ℝ) ^ b * c) ^ (1 / (1 - b)) := one_le_rpow key (by positivity)
  have qq : q ^ (2.5:ℝ) ≤ q ^ (1 / (1 - a)) := by
    refine rpow_le_rpow_of_exponent_ge q0 (by linarith) ?_
    rw [div_le_iff₀ n0]; linarith
  refine qq.trans ((le_mul_of_one_le_left (rpow_nonneg q0.le _) one).trans ?_)
  rw [← e3, mul_assoc, ← e2]
  exact (mul_le_mul_of_nonneg_left mono (rpow_nonneg (by norm_num) _)).trans Pw

/-- the profile facts of one point -/
lemma r7_facts {a b : ℝ} {φ : ℝ → ℝ} (ha : 0.55 ≤ a) (ha' : a ≤ 0.6) (hb : 0 < b) (hab : b < a) (hs : a + b < 1)
    (h2 : 2 * a - 1 ≤ b) (p : Pr a b φ) (t M : ℝ) :
    r7F a (a - b) (Qp a b (dens φ) t) ((1 - a ^ 2) * Qp a b (dens φ) t / Gamma (2 - a)) M (Gamma (2 - a))
        (Gamma (2 - a) / Gamma (2 - b)) (sl b (dens φ) t) (1 - sl a (dens φ) t)
        (Pp a b (dens φ) t / Qp a b (dens φ) t)
      ∧ Qp a b (dens φ) t ^ (2.5:ℝ) ≤ sl b (dens φ) t
      ∧ sl b (dens φ) t ≤ sl a (dens φ) t ∧ sl b (dens φ) t < 1 ∧ 0 < sl b (dens φ) t := by
  have A := adm hb hab hs p t
  have b1 : 0.1 ≤ b := by linarith
  have q1 := r7_Q48 hb hab hs p t ha ha'
  have C := chord hb hab hs p (L := 1 / 0.48) (by norm_num)
    (fun s => by rw [one_div_one_div]; exact r7_Q48 hb hab hs p s ha ha') t
  simp only at C
  obtain ⟨q, hq⟩ : ∃ q, q = Qp a b (dens φ) t := ⟨_, rfl⟩
  obtain ⟨P, hP⟩ : ∃ P, P = Pp a b (dens φ) t := ⟨_, rfl⟩
  obtain ⟨u, hu⟩ : ∃ u, u = sl a (dens φ) t := ⟨_, rfl⟩
  obtain ⟨w, hw⟩ : ∃ w, w = sl b (dens φ) t := ⟨_, rfl⟩
  have q0 : 0 < q := hq ▸ A.Q0
  have P0 : 0 < P := hP ▸ A.P0
  have w0 : 0 < w := hw ▸ A.w0
  have wu : w ≤ u := by rw [hw, hu]; exact A.wu
  have u1 : u < 1 := hu ▸ A.u1
  have Pw : P * (2 * P) ^ (b / (1 - b)) ≤ w := by rw [hP, hw]; exact A.Pw
  have wP : w ≤ P * (u / q) ^ (b / a) := by rw [hP, hw, hu, hq]; exact A.wP
  rw [← hq] at q1
  rw [← hq, ← hP, ← hu, ← hw] at C
  rw [← hq, ← hP, ← hu, ← hw]
  obtain ⟨C1, C2⟩ := C
  have a0 : 0 < a := by linarith
  have n0 : 0 < 1 - a := by linarith
  have m0 : 0 < 1 - b := by linarith
  have d0 : 0 < a - b := by linarith
  have Ga := r8_Ga ha ha'
  have Gb := r7_Gb b1 (by linarith : b ≤ 0.45)
  have Gd : 0 < Gamma (2 - (a - b)) := Gamma_pos_of_pos (by linarith)
  have eL : 1 / 0.48 * q = q / 0.48 := by ring
  rw [eL] at C1 C2
  have eb : 1 - b = 1 - a + (a - b) := by ring
  have u0 : 0 ≤ q / 0.48 := div_nonneg q0.le (by norm_num)
  have Bern : 1 ≤ (1 + (a - b)) * (2 - a) ^ (-((a - b) / (1 - a))) := by
    have e0 : 0 ≤ (a - b) / (1 - a) := div_nonneg d0.le n0.le
    have e1 : (a - b) / (1 - a) ≤ 1 := by rw [div_le_one n0]; linarith
    have h := rpow_one_add_le_one_add_mul_self (s := 1 - a) (p := (a - b) / (1 - a)) (by linarith) e0 e1
    rw [div_mul_cancel₀ _ n0.ne', show 1 + (1 - a) = 2 - a by ring] at h
    rw [rpow_neg (by linarith), ← div_eq_mul_inv, le_div_iff₀ (rpow_pos_of_pos (by linarith) _), one_mul]
    exact h
  have G : exp (0.24 * (a - b)) ≤ (Gamma (2 - (a - b)))⁻¹ := by
    have h := r1_G_hi (a := a - b) d0.le (by linarith)
    rw [exp_neg] at h
    exact (le_inv_comm₀ (exp_pos _) Gd).2 h
  obtain ⟨X, hX⟩ : ∃ X, X = (q / 0.48) ^ ((a - b) / (1 - a)) := ⟨_, rfl⟩
  have X0 : 0 ≤ X := hX ▸ rpow_nonneg u0 _
  have nm : 0 ≤ (1 - a) / (1 - b) := div_nonneg n0.le m0.le
  have T0le : r7T a (a - b) q ≤ (1 - a) / ((1 - b) * Gamma (2 - (a - b))) * (1 + (a - b))
      * (2 - a) ^ (-((a - b) / (1 - a))) * (q / 0.48) ^ ((a - b) / (1 - a)) := by
    unfold r7T
    rw [← eb, ← hX]
    have e : (1 - a) / ((1 - b) * Gamma (2 - (a - b))) * (1 + (a - b)) * (2 - a) ^ (-((a - b) / (1 - a))) * X
        = (1 - a) / (1 - b) * (Gamma (2 - (a - b)))⁻¹ * ((1 + (a - b)) * (2 - a) ^ (-((a - b) / (1 - a)))) * X := by
      rw [← div_div]; ring
    rw [e]
    refine mul_le_mul_of_nonneg_right ?_ X0
    refine le_trans ?_ (le_mul_of_one_le_right (mul_nonneg nm (inv_nonneg.2 Gd.le)) Bern)
    exact mul_le_mul_of_nonneg_left G nm
  have Tτ : r7T a (a - b) q ≤ P / q := T0le.trans C1
  have w1 : 0 ≤ 1 - w := by linarith
  have ez : 1 - (a - b) / a = b / a := by field_simp; ring
  have F : r7F a (a - b) q ((1 - a ^ 2) * q / Gamma (2 - a)) M (Gamma (2 - a)) (Gamma (2 - a) / Gamma (2 - b)) w
      (1 - u) (P / q) := by
    refine ⟨ha, ha', by linarith, by linarith, by linarith, q0, q1, Ga.1, Ga.2, ?_, ?_, rfl, w0.le, by linarith,
      by linarith, Tτ, ?_, ?_⟩
    · rw [div_le_iff₀ (by linarith)]; linarith [Ga.2]
    · exact r7_ratio ha ha' b1 hab hs
    · rw [← eb]
      exact (mul_le_mul_of_nonneg_right T0le (rpow_nonneg w1 _)).trans C2
    · have z0 : 0 ≤ (a - b) / a := div_nonneg d0.le a0.le
      have z1 : (a - b) / a ≤ 1 := by rw [div_le_one a0]; linarith
      have k := r6_wP (q := q) (P := P) (u := u) (w := w) (z := (a - b) / a) q0 P0.le (w0.le.trans wu) u1.le z0 z1
        (by rw [ez]; exact wP)
      linarith only [k]
  refine ⟨F, ?_, wu, by linarith, w0⟩
  refine r7_wq ha ha' b1 hab h2 hs q0 q1 P0 ?_ Pw
  have k : (1 - a) / (1 - b) * (q / 0.48) ^ ((a - b) / (1 - a)) ≤ r7T a (a - b) q := by
    unfold r7T
    rw [← eb]
    exact mul_le_mul_of_nonneg_right (le_mul_of_one_le_right nm (one_le_exp (by linarith))) (rpow_nonneg u0 _)
  have := mul_le_mul_of_nonneg_right (k.trans Tτ) q0.le
  rwa [div_mul_cancel₀ _ q0.ne'] at this

/-! ## section 1: the ranges of the shifts -/
/-- maximum of `A q - B q^{5/2}`, by the tangent at `q₀` -/
lemma r7_max {q q0 A B C : ℝ} (q00 : 0 < q0) (q1 : 0 ≤ q) (B0 : 0 ≤ B) (e : B * (2.5 * q0 ^ (1.5:ℝ)) = A)
    (hC : A * q0 - B * q0 ^ (2.5:ℝ) ≤ C) : A * q - B * q ^ (2.5:ℝ) ≤ C := by
  have t := one_add_mul_self_le_rpow_one_add (s := q / q0 - 1) (p := 2.5)
    (by have := div_nonneg q1 q00.le; linarith) (by norm_num)
  rw [show 1 + (q / q0 - 1) = q / q0 by ring, div_rpow q1 q00.le] at t
  have P : 0 < q0 ^ (2.5:ℝ) := rpow_pos_of_pos q00 _
  rw [le_div_iff₀ P] at t
  have e2 : q0 ^ (2.5:ℝ) = q0 ^ (1.5:ℝ) * q0 := by
    rw [show (2.5:ℝ) = 1.5 + 1 by norm_num, rpow_add q00, rpow_one]
  have e3 : (1 + 2.5 * (q / q0 - 1)) * q0 ^ (2.5:ℝ) = q0 ^ (2.5:ℝ) + 2.5 * q0 ^ (1.5:ℝ) * (q - q0) := by
    rw [e2]; have := q00.ne'; field_simp
  rw [e3] at t
  have m := mul_le_mul_of_nonneg_left t B0
  have e4 : B * (2.5 * q0 ^ (1.5:ℝ) * (q - q0)) = A * (q - q0) := by rw [← e]; ring
  linarith only [m, e4, hC]

