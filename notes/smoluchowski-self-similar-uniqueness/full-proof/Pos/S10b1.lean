import Pos.S10p
import Pos.Pass9
/-! S10, EXCURSION-ENTRY §2 (PAPER.md 6878-6950), first part: facts at one point with `P ≤ p`. -/
open MeasureTheory Set Filter Topology Real Bio.smoluchowski_self_similar_uniqueness
namespace Smol1
noncomputable section

lemma s10_p (x : ℝ) : x/1.30 = x*(10/13) := by ring_nf

def s10_M (n b : ℝ) : ℝ := 0.479 + 1.89*(0.10-b) - 1.14*(0.10-n)
def s10_X (n b : ℝ) : ℝ := (1+b) * s10_M n b - 0.17*b
def s10_Y (n b : ℝ) : ℝ := (1+0.36*b) * s10_M n b

lemma s10_C2 {n : ℝ} (n0 : 0.07 ≤ n) (n1 : n ≤ 0.10) : 1.056 ≤ (2.2:ℝ)^n ∧ (2.2:ℝ)^n ≤ 1.083 := by
  constructor
  · refine le_trans ?_ (rpow_le_rpow_of_exponent_le (by norm_num) n0)
    have h : (1.056:ℝ)^(100:ℕ) ≤ ((2.2:ℝ)^(0.07:ℝ))^(100:ℕ) := by
      rw [← rpow_natCast ((2.2:ℝ)^(0.07:ℝ)), ← rpow_mul (by norm_num),
        show (0.07:ℝ) * ((100:ℕ):ℝ) = ((7:ℕ):ℝ) by norm_num, rpow_natCast]
      norm_num
    exact le_of_pow_le_pow_left₀ (by norm_num) (rpow_nonneg (by norm_num) _) h
  · refine (rpow_le_rpow_of_exponent_le (by norm_num) n1).trans ?_
    have h : ((2.2:ℝ)^(0.10:ℝ))^(10:ℕ) ≤ (1.083:ℝ)^(10:ℕ) := by
      rw [← rpow_natCast ((2.2:ℝ)^(0.10:ℝ)), ← rpow_mul (by norm_num),
        show (0.10:ℝ) * ((10:ℕ):ℝ) = ((1:ℕ):ℝ) by norm_num, rpow_natCast]
      norm_num
    exact le_of_pow_le_pow_left₀ (by norm_num) (by norm_num) h

lemma s10_q5 {a b : ℝ} {φ : ℝ → ℝ} (hb : 0 < b) (hab : b < a) (hs : a + b < 1) (p : Pr a b φ) (ha : 0.90 ≤ a) (t : ℝ) :
    Qp a b (dens φ) t ≤ 0.5 := by
  have c2 := (adm hb hab hs p t).Q2
  have e : min ((4:ℝ)^a) 2 = 2 := by
    refine min_eq_right ?_
    have h1 : (4:ℝ)^((1:ℝ)/2) ≤ (4:ℝ)^a := rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
    have h2 : (4:ℝ)^((1:ℝ)/2) = 2 := by
      rw [show (4:ℝ) = 2^(2:ℕ) by norm_num, one_div]; exact pow_rpow_inv_natCast (by norm_num) (by norm_num)
    linarith
  rw [e] at c2
  exact c2.trans (by norm_num)

/-- the tilted mean bound -/
lemma s10_M1 {a b : ℝ} {φ : ℝ → ℝ} (hb : 0 < b) (hab : b < a) (hs : a + b < 1) (p : Pr a b φ)
    (ha : 0.90 ≤ a) (ha' : a ≤ 0.93) (t : ℝ) (hP : Pp a b (dens φ) t ≤ (1-a)/1.30) : Mt (dens φ) 1 t ≤ 2.2 := by
  have hP' := hP; rw [s10_p] at hP'
  obtain ⟨V, V0, V2, hM, _⟩ := ps_V22 hb hab hs p t (by linarith) (by linarith) (by linarith)
  have Ma := (ad_L3 hb hab hs p t).2.2.1
  have M0 := ps_Mj_pos hb hab hs p t (j := 1) (by norm_num) le_rfl
  by_contra c
  have c' : V < Mt (dens φ) 1 t := by linarith [not_le.1 c]
  have n0 : 0 < 1 - a := by linarith
  have h := rpow_lt_rpow V0.le c' n0
  have e : Mt (dens φ) 1 t = Mt (dens φ) 1 t ^ (1-a) * Mt (dens φ) 1 t ^ a := by
    rw [← rpow_add M0, show (1-a) + a = 1 by ring, rpow_one]
  have m1 := mul_lt_mul_of_pos_right h (rpow_pos_of_pos M0 a)
  have m2 := mul_le_mul_of_nonneg_left Ma (rpow_nonneg V0.le (1-a))
  linarith

/-- `w ≤ P q^{-b/a}` -/
lemma s10_wle {a b : ℝ} {φ : ℝ → ℝ} (hb : 0 < b) (hab : b < a) (hs : a + b < 1) (p : Pr a b φ) (t : ℝ) :
    sl b (dens φ) t ≤ Pp a b (dens φ) t * Qp a b (dens φ) t ^ (-(b/a)) := by
  have H := adm hb hab hs p t
  have a0 : 0 < a := hb.trans hab
  have u0 : 0 ≤ sl a (dens φ) t := H.w0.le.trans H.wu
  have h := H.wP
  rw [div_rpow u0 H.Q0.le] at h
  rw [rpow_neg H.Q0.le, ← div_eq_mul_inv]
  have h1 : sl a (dens φ) t ^ (b/a) ≤ 1 := rpow_le_one u0 H.u1.le (div_nonneg hb.le a0.le)
  have h2 : 0 < Qp a b (dens φ) t ^ (b/a) := rpow_pos_of_pos H.Q0 _
  refine h.trans ?_
  rw [mul_div_assoc', div_le_div_iff_of_pos_right h2]
  nlinarith only [h1, H.P0]

/-- `w ≤ p q^{-1/9}`, for `q ≤ 1` -/
lemma s10_wle9 {a b : ℝ} {φ : ℝ → ℝ} (hb : 0 < b) (hab : b < a) (hs : a + b < 1) (p : Pr a b φ)
    (ha : 0.90 ≤ a) (t : ℝ) (q1 : Qp a b (dens φ) t ≤ 1) :
    sl b (dens φ) t ≤ Pp a b (dens φ) t * Qp a b (dens φ) t ^ (-(1/9:ℝ)) := by
  have H := adm hb hab hs p t
  have a0 : 0 < a := hb.trans hab
  refine (s10_wle hb hab hs p t).trans (mul_le_mul_of_nonneg_left ?_ H.P0.le)
  refine rpow_le_rpow_of_exponent_ge H.Q0 q1 (neg_le_neg ?_)
  rw [div_le_iff₀ a0]; linarith

/-- `q₀ = bC/(a+b)` lies between `b` and `.109`, and `q₀ < nC` -/
lemma s10_q0 {a b : ℝ} (hb : 0 < b) (hs : a + b < 1) (ha : 0.90 ≤ a) (ha' : a ≤ 0.93) :
    b ≤ b * (2.2:ℝ)^(1-a) / (a+b) ∧ b * (2.2:ℝ)^(1-a) / (a+b) ≤ 0.109 ∧ b * (2.2:ℝ)^(1-a) / (a+b) ≤ (2.2:ℝ)^(1-a) * b/a := by
  obtain ⟨C1, C2⟩ := s10_C2 (n := 1-a) (by linarith) (by linarith)
  have ab : 0 < a + b := by linarith
  have a0 : 0 < a := by linarith
  refine ⟨?_, ?_, ?_⟩
  · rw [le_div_iff₀ ab]; exact mul_le_mul_of_nonneg_left (by linarith) hb.le
  · rw [div_le_iff₀ ab]
    have h1 := mul_le_mul_of_nonneg_left C2 hb.le
    nlinarith only [h1, hb, hs, ha, ha']
  · rw [mul_comm ((2.2:ℝ)^(1-a))]
    exact div_le_div_of_nonneg_left (mul_nonneg hb.le (rpow_nonneg (by norm_num) _)) a0 (by linarith)

/-- above `q₀` one has `w < n` -/
lemma s10_wn {a b : ℝ} {φ : ℝ → ℝ} (hb : 0 < b) (hab : b < a) (hs : a + b < 1) (p : Pr a b φ)
    (ha : 0.90 ≤ a) (ha' : a ≤ 0.93) (t : ℝ) (hP : Pp a b (dens φ) t ≤ (1-a)/1.30)
    (hq : b * (2.2:ℝ)^(1-a) / (a+b) ≤ Qp a b (dens φ) t) : sl b (dens φ) t < 1 - a := by
  have hP' := hP; rw [s10_p] at hP'
  have H := adm hb hab hs p t
  have a0 : 0 < a := hb.trans hab
  have bq : b ≤ Qp a b (dens φ) t := (s10_q0 hb hs ha ha').1.trans hq
  have b1 : b ≤ 0.10 := by linarith
  have h1 : Qp a b (dens φ) t ^ (-(b/a)) ≤ b ^ (-(b/a)) :=
    rpow_le_rpow_of_nonpos hb bq (neg_nonpos.2 (div_nonneg hb.le a0.le))
  have h2 : b ^ (-(b/a)) ≤ 1.2916 := by
    rw [rpow_def_of_pos hb]
    refine s10_exp_le (by norm_num) ?_
    -- `b log (1/b)` increases
    have l := log_le_sub_one_of_pos (show 0 < 0.1/b by positivity)
    rw [log_div (by norm_num) hb.ne'] at l
    have e : log 0.1 = -(log 10) := by rw [← log_inv]; norm_num
    have l10 : 2.302 ≤ log 10 ∧ log 10 ≤ 2.30260 := by
      have h := s10_logs.2.1
      constructor <;> linarith only [h.1, h.2, e]
    have key : -(b * log b) ≤ 0.1 * log 10 := by
      have m := mul_le_mul_of_nonneg_left l hb.le
      have e2 : b * (0.1/b - 1) = 0.1 - b := by field_simp
      rw [e2, e] at m
      nlinarith only [m, mul_nonneg (show 0 ≤ 0.1 - b by linarith) (show 0 ≤ log 10 - 1 by linarith only [l10.1])]
    have e3 : log b * -(b/a) = -(b * log b)/a := by ring
    rw [e3, div_le_iff₀ a0]
    have l9 : log 10 * (0.1/0.9) ≤ log 1.2916 := by
      have x := s10_log (y := 1.2916) (by norm_num)
      linarith only [x.1, l10.2]
    have m := mul_le_mul_of_nonneg_right ha (le_trans (mul_nonneg (by linarith only [l10.1]) (by norm_num)) l9)
    linarith only [key, m, l9]
  have h3 := (s10_wle hb hab hs p t).trans (mul_le_mul hP (h1.trans h2) (rpow_nonneg H.Q0.le _) (by rw [s10_p]; linarith))
  rw [s10_p] at h3
  linarith only [h3, ha']

/-- above `q₀` one has `g > b`, so `P` increases -/
lemma s10_gb {a b : ℝ} {φ : ℝ → ℝ} (hb : 0 < b) (hab : b < a) (hs : a + b < 1) (p : Pr a b φ)
    (ha : 0.90 ≤ a) (ha' : a ≤ 0.93) (t : ℝ) (hP : Pp a b (dens φ) t ≤ (1-a)/1.30)
    (hq : b * (2.2:ℝ)^(1-a) / (a+b) ≤ Qp a b (dens φ) t) : b < 1 - sl a (dens φ) t := by
  have H := adm hb hab hs p t
  have a0 : 0 < a := hb.trans hab
  have w := s10_wn hb hab hs p ha ha' t hP hq
  have M := s10_M1 hb hab hs p ha ha' t hP
  obtain ⟨C1, C2⟩ := s10_C2 (n := 1-a) (by linarith) (by linarith)
  have q5 := s10_q5 hb hab hs p ha t
  have I := H.I1
  obtain ⟨C, hC⟩ : ∃ C, C = (2.2:ℝ)^(1-a) := ⟨_, rfl⟩
  rw [← hC] at hq C1 C2
  have g0 : 0 < 1 - sl a (dens φ) t := by have := H.u1; linarith
  have MC : Mt (dens φ) 1 t ^ (1-a) ≤ C := hC ▸ rpow_le_rpow H.M0.le M (by linarith)
  have I' := I.trans (mul_le_mul_of_nonneg_right MC g0.le)
  have qa : b * C ≤ Qp a b (dens φ) t * (a + b) := (div_le_iff₀ (by linarith)).1 hq
  by_contra c
  have c' := not_lt.1 c
  -- `q l ≤ g (C - q)`
  have k : Qp a b (dens φ) t * (1 - sl b (dens φ) t) ≤ (1 - sl a (dens φ) t) * (C - Qp a b (dens φ) t) := by
    linear_combination I'
  have k2 := mul_le_mul_of_nonneg_right c' (show 0 ≤ C - Qp a b (dens φ) t by linarith)
  have k3 := mul_lt_mul_of_pos_left (show a < 1 - sl b (dens φ) t by linarith) H.Q0
  nlinarith only [k, k2, k3, qa]

/-- below `q₀`: `T ≤ b/a`, `D ≤ 1.42 T` and `D ≤ .158` -/
lemma s10_low1 {a b : ℝ} {φ : ℝ → ℝ} (hb : 0 < b) (hab : b < a) (hs : a + b < 1) (p : Pr a b φ)
    (ha : 0.90 ≤ a) (ha' : a ≤ 0.93) (t : ℝ) (hq : Qp a b (dens φ) t ≤ b * (2.2:ℝ)^(1-a) / (a+b)) :
    let q := Qp a b (dens φ) t; let T := ps_Tq a (Qp a b (dens φ) t)
    0 ≤ T ∧ T = q / ((2.2:ℝ)^(1-a) - q) ∧ T ≤ 1/9 ∧ (1.35 + 0.60*T)*T ≤ 1.42*T ∧ (1.35 + 0.60*T)*T ≤ 0.158 ∧ q ≤ 0.109 := by
  intro q T
  have H := adm hb hab hs p t
  have a0 : 0 < a := hb.trans hab
  obtain ⟨C1, C2⟩ := s10_C2 (n := 1-a) (by linarith) (by linarith)
  have q9 : q ≤ 0.109 := hq.trans (s10_q0 hb hs ha ha').2.1
  have q0 : 0 < q := H.Q0
  obtain ⟨C, hC⟩ : ∃ C, C = (2.2:ℝ)^(1-a) := ⟨_, rfl⟩
  have hq' : q ≤ b * C / (a+b) := hC ▸ hq
  rw [← hC] at C1 C2
  have eT : T = q / (C - q) := by rw [hC]; rfl
  have Cq : 0 < C - q := by linarith
  have T0 : 0 ≤ T := by rw [eT]; exact div_nonneg q0.le Cq.le
  have T9 : T ≤ 1/9 := by
    rw [eT, div_le_iff₀ Cq]
    have h : q * (a+b) ≤ b * C := (le_div_iff₀ (by linarith)).1 hq'
    have k : q * a ≤ b * (C - q) := by linear_combination h
    have k2 : b * (C - q) ≤ (1/9) * a * (C - q) := mul_le_mul_of_nonneg_right (by linarith) Cq.le
    have k3 : a * q ≤ a * ((1/9) * (C - q)) := by linear_combination k + k2
    exact le_of_mul_le_mul_left k3 a0
  have D1 : (1.35 + 0.60*T)*T ≤ 1.42*T := mul_le_mul_of_nonneg_right (by linarith) T0
  refine ⟨T0, by rw [← hC]; exact eT, T9, D1, by linarith, q9⟩

/-- `M_b ≤ 1.021` while `q ≤ .109` -/
lemma s10_Mb {a b : ℝ} {φ : ℝ → ℝ} (hb : 0 < b) (hab : b < a) (hs : a + b < 1) (p : Pr a b φ)
    (ha : 0.90 ≤ a) (ha' : a ≤ 0.93) (t : ℝ) (hP : Pp a b (dens φ) t ≤ (1-a)/1.30)
    (hq : Qp a b (dens φ) t ≤ 0.109) : Mt (dens φ) b t ≤ 1.021 := by
  have hP' := hP; rw [s10_p] at hP'
  have H := adm hb hab hs p t
  have b1 : b ≤ 0.10 := by linarith
  refine (ps_Mb_bd hb hab hs p t (by linarith)).trans ?_
  have h4 : (4:ℝ)^b ≤ 1.15 := by
    refine (rpow_le_rpow_of_exponent_le (by norm_num) b1).trans ?_
    have h : ((4:ℝ)^(0.10:ℝ))^(10:ℕ) ≤ (1.15:ℝ)^(10:ℕ) := by
      rw [← rpow_natCast ((4:ℝ)^(0.10:ℝ)), ← rpow_mul (by norm_num),
        show (0.10:ℝ) * ((10:ℕ):ℝ) = ((1:ℕ):ℝ) by norm_num, rpow_natCast]
      norm_num
    exact le_of_pow_le_pow_left₀ (by norm_num) (by norm_num) h
  have P13 : Pp a b (dens φ) t ≤ 1/13 := by linarith
  have num : 0 ≤ 1 + (4:ℝ)^b * Pp a b (dens φ) t := by
    have := mul_nonneg (rpow_nonneg (show (0:ℝ) ≤ 4 by norm_num) b) H.P0.le
    linarith
  have base : (1 + 4^b * Pp a b (dens φ) t) / (1 - Qp a b (dens φ) t) ≤ 1.2217 := by
    rw [div_le_iff₀ (by linarith)]
    have m := mul_le_mul h4 P13 H.P0.le (by norm_num : (0:ℝ) ≤ 1.15)
    linarith
  refine (rpow_le_rpow (div_nonneg num (by linarith)) base hb.le).trans ?_
  refine (rpow_le_rpow_of_exponent_le (by norm_num) b1).trans ?_
  have h : ((1.2217:ℝ)^(0.10:ℝ))^(10:ℕ) ≤ (1.021:ℝ)^(10:ℕ) := by
    rw [← rpow_natCast ((1.2217:ℝ)^(0.10:ℝ)), ← rpow_mul (by norm_num),
      show (0.10:ℝ) * ((10:ℕ):ℝ) = ((1:ℕ):ℝ) by norm_num, rpow_natCast]
    norm_num
  exact le_of_pow_le_pow_left₀ (by norm_num) (by norm_num) h

/-- `F` increases below `q₀`: `J ≤ n` -/
lemma s10_Jn {a b : ℝ} {φ : ℝ → ℝ} (hb : 0 < b) (hab : b < a) (hs : a + b < 1) (p : Pr a b φ)
    (ha : 0.90 ≤ a) (ha' : a ≤ 0.93) (t : ℝ) (hP : Pp a b (dens φ) t ≤ (1-a)/1.30)
    (hq : Qp a b (dens φ) t ≤ 0.109) :
    Pp a b (dens φ) t * Mt (dens φ) b t * (1 + (1 - sl a (dens φ) t) / (1 - sl b (dens φ) t)) ≤ 1 - a := by
  have hP' := hP; rw [s10_p] at hP'
  have H := adm hb hab hs p t
  have Mb := s10_Mb hb hab hs p ha ha' t hP hq
  have Mb0 := ps_Mj_pos hb hab hs p t (j := b) (by linarith) (by linarith)
  obtain ⟨R0, R1, RP⟩ := ps_R hb hab hs p t
  obtain ⟨R, hR⟩ : ∃ R, R = (1 - sl a (dens φ) t) / (1 - sl b (dens φ) t) := ⟨_, rfl⟩
  rw [← hR] at R0 R1 RP ⊢
  have P0 := H.P0
  have PM : Pp a b (dens φ) t * Mt (dens φ) b t ≤ Pp a b (dens φ) t * 1.021 := mul_le_mul_of_nonneg_left Mb P0.le
  rcases le_or_gt R 0.24 with h | h
  · have := mul_le_mul PM (show 1 + R ≤ 1.24 by linarith) (by linarith) (by linarith)
    linarith
  · have r9 : (1-a)/(1-b) ≤ 1/9 := by rw [div_le_iff₀ (by linarith)]; linarith
    have r0 : 0 < (1-a)/(1-b) := div_pos (by linarith) (by linarith)
    obtain ⟨r, hr⟩ : ∃ r, r = (1-a)/(1-b) := ⟨_, rfl⟩
    rw [← hr] at RP r9 r0
    have Pr0 : 0 < Pp a b (dens φ) t ^ r := rpow_pos_of_pos P0 _
    have k : Pp a b (dens φ) t ^ r ≤ 0.5632 := by
      have h1 : Qp a b (dens φ) t * (1 + (1-r)*R) ≤ 0.109 * (1+R) :=
        mul_le_mul hq (by nlinarith only [mul_nonneg r0.le R0]) (by nlinarith only [mul_nonneg (show 0 ≤ 1 - r by linarith) R0]) (by norm_num)
      have h2 : 0.109 * (1+R) ≤ R * 0.5632 := by linarith
      exact le_of_mul_le_mul_left (RP.trans (h1.trans h2)) (by linarith)
    have P1 : Pp a b (dens φ) t ≤ 0.006 := by
      have e : Pp a b (dens φ) t = (Pp a b (dens φ) t ^ r) ^ (1/r) := by
        rw [← rpow_mul P0.le, mul_one_div_cancel r0.ne', rpow_one]
      rw [e]
      have h9 : (9:ℝ) ≤ 1/r := by rw [le_div_iff₀ r0]; linarith
      refine (rpow_le_rpow Pr0.le k (by positivity)).trans ?_
      refine (rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num) h9).trans ?_
      rw [show (9:ℝ) = ((9:ℕ):ℝ) by norm_num, rpow_natCast]; norm_num
    have := mul_le_mul PM (show 1 + R ≤ 2 by linarith) (by linarith) (by linarith)
    linarith

end
end Smol1
