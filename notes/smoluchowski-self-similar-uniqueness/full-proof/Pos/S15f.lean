import Pos.S15c
import Pos.S15I
import Pos.S15a
import Pos.Pass
import Pos.S15g
import Pos.S15b

namespace Smol1
open Real MeasureTheory Set

/-! NEXT-LARGE §1, NEXT-CONTACT (through height `.30`) and the extra part of the turn: shift `v = A`. -/

/-- `z_v` at `v ≤ .091` -/
lemma s15_zv {k v z : ℝ} (v0 : 0 ≤ v) (v1 : v ≤ 0.091) (k0 : 0 ≤ k) (k1 : k < 1) (z1 : z ≤ 1)
    (hz : k / (2 - k) ≤ z) :
    (k + v) / (2 - (k + v)) ≤ (z + (1 + z) * 0.0455) / (1 - (1 + z) * 0.0455) := by
  have z0 : 0 ≤ z := le_trans (div_nonneg k0 (by linarith)) hz
  have d : 0 < 1 - (1 + z) * 0.0455 := by linarith
  have d2 : 0 < 2 - (k + v) := by linarith
  have h := (div_le_iff₀ (show 0 < 2 - k by linarith)).1 hz
  have kz : k * (1 + z) ≤ 2 * z := by linarith
  rw [div_le_div_iff₀ d2 d]
  nlinarith only [kz, mul_le_mul_of_nonneg_left v1 (show 0 ≤ 1 + z by linarith)]

/-- the sign with `v = A`: it suffices that `D > 0` is larger than `A²/(1.46 P)` -/
lemma s15_vA {n b P q u w M : ℝ} (n0 : 0.10 ≤ n) (n1 : n ≤ 0.15) (b0 : 0 < b) (bn : b < n) (b1 : b ≤ 0.13)
    (b2 : 0.13 < n → b ≤ 0.118) (H : Adm (1 - n) b P q u w M) (q3 : q ≤ 0.30) {z f : ℝ} (z1 : z ≤ 1)
    (hz : (u - w) / (2 - (u - w)) ≤ z)
    (hf : q * (2.066 + 0.92 * ((z + (1 + z) * 0.0455) / (1 - (1 + z) * 0.0455))) ≤ f)
    (num : f + 0.422 * P + 0.008281 / (1.46 * P) < 1) :
    s15_R n b P q u w ((1 - (1 - n) ^ 2) * q / Gamma (2 - (1 - n))) := by
  have P0 := H.P0
  have q0 := H.Q0
  have w0 := H.w0
  have wu := H.wu
  have u1 := H.u1
  have M0 := H.M0
  have M4 := H.M4
  have g0 : 0 < 1 - u := by linarith
  have l0 : 0 < 1 - w := by linarith
  have h0 : 0 < 2 - u - w := by linarith
  have k0 : 0 ≤ u - w := by linarith
  have k1 : u - w < 1 := by linarith
  have I1 : q * (2 - u - w) ≤ M ^ n * (1 - u) := by
    have := H.I1; rwa [show 1 - (1 - n) = n by ring] at this
  obtain ⟨A0', A1, _, dB, _, hB⟩ := ps_AB (n := n) (b := b) (q := q) (P := P) (by linarith) n1 b0 bn q0.le P0.le
  unfold s15_R
  set A := (1 - (1 - n) ^ 2) * q / Gamma (2 - (1 - n)) with hA
  set B := (1 - b ^ 2) * P / Gamma (2 - b) with hBd
  simp only
  have nq : n * q ≤ 0.15 * 0.30 := mul_le_mul n1 q3 q0.le (by norm_num)
  have A91 : A ≤ 0.091 := by
    refine A1.trans ?_; linarith
  have A0 : 0 ≤ A := le_trans (by have := mul_pos (show (0:ℝ) < n by linarith) q0; linarith) A0'
  have BP : P ≤ B := le_trans (le_mul_of_one_le_left P0.le (by linarith)) (hB b1).1
  have d732 : 0.732 ≤ 1 - n - b := by
    rcases le_or_gt n 0.13 with h | h
    · linarith
    · linarith [b2 h]
  have Mn : M ^ n ≤ 1.232 := by
    refine (rpow_le_rpow M0.le M4 (by linarith)).trans ?_
    refine (rpow_le_rpow_of_exponent_le (by norm_num) (show n ≤ (3:ℕ) / (20:ℕ) by push_cast; linarith)).trans ?_
    exact s15_rp_le (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  -- `k + v ≤ 1`
  have kv : u - w + A < 1 := by
    have I2 := I1.trans (mul_le_mul_of_nonneg_right Mn g0.le)
    have Aq : A ≤ 0.31 * q := by
      refine A1.trans ?_
      have := mul_le_mul_of_nonneg_right n1 q0.le
      linarith
    by_contra c
    push Not at c
    have g1 : 1 - u ≤ A := by linarith
    have : q * (1 - u) < q * (2 - u - w) := mul_lt_mul_of_pos_left (by linarith) q0
    have h3 : q * (2 - u - w) ≤ 1.232 * (0.31 * q) :=
      I2.trans (mul_le_mul_of_nonneg_left (g1.trans Aq) (by norm_num))
    have h4 : q * (2 - u - w) ≤ q * 0.382 := by linarith
    have h5 := le_of_mul_le_mul_left h4 q0
    linarith
  have zv := s15_zv A0 A91 k0 k1 z1 hz
  have z0 : 0 ≤ z := le_trans (div_nonneg k0 (by linarith)) hz
  have Z0 : 0 ≤ (z + (1 + z) * 0.0455) / (1 - (1 + z) * 0.0455) :=
    div_nonneg (by linarith) (by linarith)
  have hKa := (s15_Ka (n := n) (x := u - w + A) (by linarith) n1 (by linarith) Z0 zv).1 (by linarith)
  have hKb : Kj b (A - (1 - n - b)) ≤ 0.422 :=
    (ps_Kb_next (v := A) (B := 0.13) (r0 := 0.422) (r1 := 0.442) b0 bn (by linarith) n1
      (Or.inr (Or.inr ⟨rfl, rfl, rfl⟩)) b1 (by linarith)).1 A0
  have D : 0.008281 / (1.46 * P) < 1 - q * Kj (1 - n) (u - w + A) - P * Kj b (A - (1 - n - b)) := by
    have m1 := (mul_le_mul_of_nonneg_left hKa q0.le).trans hf
    have m2 := mul_le_mul_of_nonneg_left hKb P0.le
    linarith
  set D' := 1 - q * Kj (1 - n) (u - w + A) - P * Kj b (A - (1 - n - b)) with hD
  have P146 : 0 < 1.46 * P := by linarith
  have D0 : 0 < D' := lt_trans (div_pos (by norm_num) P146) D
  have J0 : 0 < n + (1 - u) + A := by linarith
  refine ⟨D0, J0, ?_⟩
  have A2 : A ^ 2 / D' < 1.46 * P := by
    rw [div_lt_iff₀ D0]
    rw [div_lt_iff₀ P146] at D
    have := pow_le_pow_left₀ A0 A91 2
    nlinarith only [this, D]
  have dB2 : 1.46 * P ≤ 2 * (1 - n - b) * B := by
    have := mul_le_mul d732 BP P0.le (by linarith)
    linarith
  have e : A + 2 * (1 - (1 - n - b)) * B - A = 2 * (n + b) * B := by ring
  rw [e]
  have sq : (n + b) ^ 2 ≤ n := by
    rcases le_or_gt n 0.13 with h | h
    · have := pow_le_pow_left₀ (show 0 ≤ n + b by linarith) (show n + b ≤ 2 * n by linarith) 2
      have m := mul_le_mul_of_nonneg_left h (show (0:ℝ) ≤ n by linarith)
      nlinarith only [this, m, n0]
    · have := pow_le_pow_left₀ (show 0 ≤ n + b by linarith) (show n + b ≤ n + 0.118 by linarith [b2 h]) 2
      nlinarith only [this, h, n1]
  have fr : (2 * (n + b) * B) ^ 2 / (n + (1 - u) + A) ≤ 4 * B ^ 2 := by
    rw [div_le_iff₀ J0]
    have h1 := mul_le_mul_of_nonneg_left (show (n + b) ^ 2 ≤ n + (1 - u) + A by linarith)
      (show 0 ≤ 4 * B ^ 2 by positivity)
    nlinarith only [h1]
  nlinarith only [A2, dB2, fr, sq_nonneg A, mul_nonneg A0 (le_trans P0.le BP)]

/-- `k/(2-k) ≤ .548 (1 - 2q/1.232)` when `w ≥ .452` -/
lemma s15_z548 {n q u w M : ℝ} (n0 : 0 ≤ n) (n1 : n ≤ 0.15) (q0 : 0 < q) (q1 : q ≤ 0.6) (wu : w ≤ u) (u1 : u < 1)
    (w4 : 0.452 ≤ w) (M0 : 0 < M) (M4 : M ≤ 4) (I1 : q * (2 - u - w) ≤ M ^ n * (1 - u)) :
    (u - w) / (2 - (u - w)) ≤ 0.548 * (1 - q / 0.616) := by
  have g0 : 0 < 1 - u := by linarith
  have h0 : 0 < 2 - u - w := by linarith
  have Mn : M ^ n ≤ 1.232 := by
    refine (rpow_le_rpow M0.le M4 n0).trans ?_
    refine (rpow_le_rpow_of_exponent_le (by norm_num) (show n ≤ (3:ℕ) / (20:ℕ) by push_cast; linarith)).trans ?_
    exact s15_rp_le (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have I2 := I1.trans (mul_le_mul_of_nonneg_right Mn g0.le)
  have d : 0 < 2 - (u - w) := by linarith
  have q2 : 0 ≤ 1 - q / 0.616 := by
    rw [sub_nonneg, div_le_one (by norm_num)]; linarith
  -- `z ≤ l (1 - 2I)`
  have h1 : (u - w) / (2 - (u - w)) ≤ (1 - w) * ((u - w) / (2 - u - w)) := by
    rw [← mul_div_assoc, div_le_div_iff₀ d h0]
    nlinarith only [mul_nonneg (mul_nonneg (show 0 ≤ u - w by linarith) (show 0 ≤ w by linarith)) (show 0 ≤ u - w by linarith)]
  have h2 : (u - w) / (2 - u - w) ≤ 1 - q / 0.616 := by
    rw [div_le_iff₀ h0]
    have e : (1 - q / 0.616) * (2 - u - w) = (2 - u - w) - q * (2 - u - w) / 0.616 := by ring
    rw [e]
    have : q * (2 - u - w) / 0.616 ≤ 2 * (1 - u) := by
      rw [div_le_iff₀ (by norm_num)]; linarith
    linarith
  exact h1.trans (mul_le_mul (by linarith) h2 (div_nonneg (by linarith) h0.le) (by norm_num))

lemma s15_w28 {a b : ℝ} {φ : ℝ → ℝ} (hb : 0 < b) (hab : b < a) (hs : a + b < 1) (p : Pr a b φ) (b1 : b ≤ 0.13)
    (t : ℝ) : Pp a b (dens φ) t - 0.028 ≤ sl b (dens φ) t := by
  have h1 := ps_wlow hb hab hs p t
  have e1 : b / (2 * exp 1 * (1 - b)) ≤ 0.028 := by
    have e := exp_one_gt_d9
    have m : (2 * 2.7182818 * 0.87 : ℝ) ≤ 2 * exp 1 * (1 - b) :=
      mul_le_mul (by linarith) (by linarith) (by norm_num) (by positivity)
    have p0 : 0 < 2 * exp 1 * (1 - b) := lt_of_lt_of_le (by norm_num) m
    rw [div_le_iff₀ p0]
    linarith
  linarith

lemma s15_f548 {q : ℝ} (q0 : 0 < q) (q3 : q ≤ 0.30) :
    q * (2.066 + 0.92 * ((0.548 * (1 - q / 0.616) + (1 + 0.548 * (1 - q / 0.616)) * 0.0455)
      / (1 - (1 + 0.548 * (1 - q / 0.616)) * 0.0455))) ≤ 0.72 := by
  have d : 0 < 1 - (1 + 0.548 * (1 - q / 0.616)) * 0.0455 := by
    have : 0 ≤ q / 0.616 := div_nonneg q0.le (by norm_num)
    linarith
  have h : (0.548 * (1 - q / 0.616) + (1 + 0.548 * (1 - q / 0.616)) * 0.0455)
      / (1 - (1 + 0.548 * (1 - q / 0.616)) * 0.0455) ≤ (0.72 / q - 2.066) / 0.92 := by
    rw [div_le_div_iff₀ d (by norm_num), ← sub_nonneg]
    have e : (0.72 / q - 2.066) * (1 - (1 + 0.548 * (1 - q / 0.616)) * 0.0455)
        - (0.548 * (1 - q / 0.616) + (1 + 0.548 * (1 - q / 0.616)) * 0.0455) * 0.92
        = ((0.72 - 2.066 * q) * (1 - (1 + 0.548 * (1 - q / 0.616)) * 0.0455)
          - q * (0.548 * (1 - q / 0.616) + (1 + 0.548 * (1 - q / 0.616)) * 0.0455) * 0.92) / q := by
      field_simp
    rw [e]
    refine div_nonneg ?_ q0.le
    have hz : q / 0.616 = 1000 / 616 * q := by ring
    rw [hz]
    nlinarith only [q3, q0, mul_nonneg (sub_nonneg.2 q3) (show 0 ≤ 2.2 - 0.772 * q by linarith)]
  have h2 := mul_le_mul_of_nonneg_left h (show (0:ℝ) ≤ 0.92 by norm_num)
  rw [mul_div_cancel₀ _ (by norm_num : (0.92:ℝ) ≠ 0)] at h2
  have h3 := mul_le_mul_of_nonneg_left (show 2.066 + 0.92 * ((0.548 * (1 - q / 0.616)
    + (1 + 0.548 * (1 - q / 0.616)) * 0.0455) / (1 - (1 + 0.548 * (1 - q / 0.616)) * 0.0455)) ≤ 0.72 / q by linarith) q0.le
  rwa [mul_div_cancel₀ _ q0.ne'] at h3

lemma s15_f548' {q : ℝ} (q0 : 0 < q) (q3 : q ≤ 0.28) :
    q * (2.066 + 0.92 * ((0.548 * (1 - q / 0.616) + (1 + 0.548 * (1 - q / 0.616)) * 0.0455)
      / (1 - (1 + 0.548 * (1 - q / 0.616)) * 0.0455))) ≤ 0.678 := by
  have d : 0 < 1 - (1 + 0.548 * (1 - q / 0.616)) * 0.0455 := by
    have : 0 ≤ q / 0.616 := div_nonneg q0.le (by norm_num)
    linarith
  have h : (0.548 * (1 - q / 0.616) + (1 + 0.548 * (1 - q / 0.616)) * 0.0455)
      / (1 - (1 + 0.548 * (1 - q / 0.616)) * 0.0455) ≤ (0.678 / q - 2.066) / 0.92 := by
    rw [div_le_div_iff₀ d (by norm_num), ← sub_nonneg]
    have e : (0.678 / q - 2.066) * (1 - (1 + 0.548 * (1 - q / 0.616)) * 0.0455)
        - (0.548 * (1 - q / 0.616) + (1 + 0.548 * (1 - q / 0.616)) * 0.0455) * 0.92
        = ((0.678 - 2.066 * q) * (1 - (1 + 0.548 * (1 - q / 0.616)) * 0.0455)
          - q * (0.548 * (1 - q / 0.616) + (1 + 0.548 * (1 - q / 0.616)) * 0.0455) * 0.92) / q := by
      field_simp
    rw [e]
    refine div_nonneg ?_ q0.le
    have hz : q / 0.616 = 1000 / 616 * q := by ring
    rw [hz]
    nlinarith only [q3, q0, mul_nonneg (sub_nonneg.2 q3) (show 0 ≤ 2.2 - 0.772 * q by linarith)]
  have h2 := mul_le_mul_of_nonneg_left h (show (0:ℝ) ≤ 0.92 by norm_num)
  rw [mul_div_cancel₀ _ (by norm_num : (0.92:ℝ) ≠ 0)] at h2
  have h3 := mul_le_mul_of_nonneg_left (show 2.066 + 0.92 * ((0.548 * (1 - q / 0.616)
    + (1 + 0.548 * (1 - q / 0.616)) * 0.0455) / (1 - (1 + 0.548 * (1 - q / 0.616)) * 0.0455)) ≤ 0.678 / q by linarith) q0.le
  rwa [mul_div_cancel₀ _ q0.ne'] at h3

/-- the extra part of the turn: `q < .28` from the height bound at `w ≥ .6` -/
lemma s15_q28 {a b : ℝ} {φ : ℝ → ℝ} (hb : 0 < b) (hab : b < a) (hs : a + b < 1) (p : Pr a b φ)
    (n0 : 0.10 ≤ 1 - a) (n1 : 1 - a ≤ 0.15) (t : ℝ) (w6 : 0.6 ≤ sl b (dens φ) t) :
    Qp a b (dens φ) t ≤ 0.28 := by
  have H := adm hb hab hs p t
  have w1 : sl b (dens φ) t < 1 := lt_of_le_of_lt H.wu H.u1
  have hq := s15_height hb hab hs p (by linarith) t (show 1 - a ≤ sl b (dens φ) t by linarith)
  generalize sl b (dens φ) t = w at w6 w1 hq
  generalize hn : 1 - a = n at n0 n1 hq
  have ht := s15_htan (n := n) (w := w) (w0 := 0.6) (by linarith) (by linarith) (by norm_num) (by norm_num)
    (by linarith) w1.le
  have H0 : (6 * 0.6 : ℝ) ^ n * (1 - 0.6) ^ (1 - n) ≤ 0.56 := by
    have e : (6 * 0.6 : ℝ) ^ n * (1 - 0.6) ^ (1 - n) = 0.4 * 9 ^ n := by
      rw [show (6 * 0.6 : ℝ) = 0.4 * 9 by norm_num, show (1 - 0.6 : ℝ) = 0.4 by norm_num,
        mul_rpow (by norm_num) (by norm_num), mul_right_comm, ← rpow_add (by norm_num), add_sub_cancel, rpow_one]
    have h9 : (9:ℝ) ^ n ≤ 1.4 := by
      refine (rpow_le_rpow_of_exponent_le (by norm_num) (show n ≤ (3:ℕ) / (20:ℕ) by push_cast; linarith)).trans ?_
      exact s15_rp_le (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    rw [e]; linarith
  have el : n * (w / 0.6) + (1 - n) * ((1 - w) / (1 - 0.6)) ≤ 1 := by
    have e : n * (w / 0.6) + (1 - n) * ((1 - w) / (1 - 0.6))
        = 1 - (w - 0.6) * ((1 - n) / 0.4 - n / 0.6) := by ring
    have : 0 ≤ (1 - n) / 0.4 - n / 0.6 := by
      have e2 : (1 - n) / 0.4 - n / 0.6 = (3 - 5 * n) / 1.2 := by ring
      rw [e2]; exact div_nonneg (by linarith) (by norm_num)
    rw [e]
    linarith [mul_nonneg (sub_nonneg.2 w6) this]
  have m := mul_le_mul_of_nonneg_left el
    (show 0 ≤ (6 * 0.6 : ℝ) ^ n * (1 - 0.6) ^ (1 - n) from
      mul_nonneg (rpow_nonneg (by norm_num) _) (rpow_nonneg (by norm_num) _))
  linarith

theorem s15_top {a b : ℝ} {φ : ℝ → ℝ} (hb : 0 < b) (hab : b < a) (hs : a + b < 1) (p : Pr a b φ)
    (n0 : 0.10 ≤ 1 - a) (n1 : 1 - a ≤ 0.15) (bn : b < 1 - a) (b1 : b ≤ 0.13) (b2 : 0.13 < 1 - a → b ≤ 0.118)
    {t₀ t : ℝ} (hP : Pp a b (dens φ) t₀ = 0.72 * (1 - a)) (hg : 1 - sl a (dens φ) t₀ ≤ b) (tt : t₀ ≤ t)
    (h1 : 0.602 < Pp a b (dens φ) t) :
    s15_R (1 - a) b (Pp a b (dens φ) t) (Qp a b (dens φ) t) (sl a (dens φ) t) (sl b (dens φ) t)
      ((1 - (1 - (1 - a)) ^ 2) * Qp a b (dens φ) t / Gamma (2 - (1 - (1 - a)))) := by
  have hq : Qp a b (dens φ) t < 0.411 := si_ceiling hb hab hs p n0 n1 bn b1 hP
    (s15_joining hb hab hs p n0 n1 bn b1 hP hg) tt
  have H := adm hb hab hs p t
  have H' : Adm (1 - (1 - a)) b (Pp a b (dens φ) t) (Qp a b (dens φ) t) (sl a (dens φ) t) (sl b (dens φ) t)
      (Mt (dens φ) 1 t) := by rwa [show 1 - (1 - a) = a by ring]
  have I1 : Qp a b (dens φ) t * (2 - sl a (dens φ) t - sl b (dens φ) t)
      ≤ Mt (dens φ) 1 t ^ (1 - a) * (1 - sl a (dens φ) t) := H.I1
  have P727 := si_peak727 hb hab hs p n0 n1 bn b1 t
  have P0 := H.P0
  have wP : Pp a b (dens φ) t ≤ sl b (dens φ) t := by
    refine le_trans (le_mul_of_one_le_right P0.le ?_) H.Pw
    exact one_le_rpow (by linarith) (div_nonneg hb.le (by linarith))
  have q28 : Qp a b (dens φ) t ≤ 0.28 := s15_q28 hb hab hs p n0 n1 t (by linarith)
  have zz := s15_z548 (n := 1 - a) (by linarith) n1 H.Q0 (by linarith) H.wu H.u1 (by linarith) H.M0 H.M4 I1
  refine s15_vA n0 n1 hb bn b1 b2 H' (by linarith) (z := 0.548 * (1 - Qp a b (dens φ) t / 0.616)) (f := 0.678)
    (by linarith [div_nonneg H.Q0.le (show (0:ℝ) ≤ 0.616 by norm_num)]) zz (s15_f548' H.Q0 q28) ?_
  have : 0.008281 / (1.46 * Pp a b (dens φ) t) ≤ 0.0095 := by
    rw [div_le_iff₀ (by linarith)]; linarith
  linarith

theorem s15_large1 {a b : ℝ} {φ : ℝ → ℝ} (hb : 0 < b) (hab : b < a) (hs : a + b < 1) (p : Pr a b φ)
    (n0 : 0.10 ≤ 1 - a) (n1 : 1 - a ≤ 0.15) (bn : b < 1 - a) (b1 : b ≤ 0.13) (b2 : 0.13 < 1 - a → b ≤ 0.118)
    {t₀ t : ℝ} (hP : Pp a b (dens φ) t₀ = 0.72 * (1 - a)) (hg : 1 - sl a (dens φ) t₀ ≤ b) (tt : t₀ ≤ t)
    (h1 : 0.15 ≤ Pp a b (dens φ) t) (h2 : Pp a b (dens φ) t ≤ 0.602) (h3 : Qp a b (dens φ) t ≤ 0.30) :
    s15_R (1 - a) b (Pp a b (dens φ) t) (Qp a b (dens φ) t) (sl a (dens φ) t) (sl b (dens φ) t)
      ((1 - (1 - (1 - a)) ^ 2) * Qp a b (dens φ) t / Gamma (2 - (1 - (1 - a)))) := by
  have hq : Qp a b (dens φ) t < 0.411 := si_ceiling hb hab hs p n0 n1 bn b1 hP
    (s15_joining hb hab hs p n0 n1 bn b1 hP hg) tt
  have H := adm hb hab hs p t
  have H' : Adm (1 - (1 - a)) b (Pp a b (dens φ) t) (Qp a b (dens φ) t) (sl a (dens φ) t) (sl b (dens φ) t)
      (Mt (dens φ) 1 t) := by rwa [show 1 - (1 - a) = a by ring]
  have I1 : Qp a b (dens φ) t * (2 - sl a (dens φ) t - sl b (dens φ) t)
      ≤ Mt (dens φ) 1 t ^ (1 - a) * (1 - sl a (dens φ) t) := H.I1
  have q43 : Qp a b (dens φ) t ≤ 0.4322 := by linarith
  have P727 := si_peak727 hb hab hs p n0 n1 bn b1 t
  have P0 := H.P0
  have w28 : Pp a b (dens φ) t - 0.028 ≤ sl b (dens φ) t := s15_w28 hb hab hs p (by linarith) t
  rcases le_total (Pp a b (dens φ) t) 0.48 with P48 | P48
  · have zz := s15_z (by linarith) n1 H.Q0 q43 H.wu H.w0 H.u1 H.M0 H.M1 I1
    have P72 : 0.072 ≤ Pp a b (dens φ) t := by linarith
    refine s15_vA n0 n1 hb bn b1 b2 H' h3 (z := 1 - 1.8 * Qp a b (dens φ) t) (f := 0.776)
      (by linarith [H.Q0]) zz ?_ ?_
    · have q0 := H.Q0
      generalize Qp a b (dens φ) t = q at h3 q0 ⊢
      have d : 0 < 1 - (1 + (1 - 1.8 * q)) * 0.0455 := by linarith
      have h : ∀ a c : ℝ, c ≠ 0 → q * (2.066 + 0.92 * (a / c)) = q * (2.066 * c + 0.92 * a) / c := fun a c c0 => by
        field_simp
      rw [h _ _ d.ne', div_le_iff₀ d]
      nlinarith only [h3, q0, mul_nonneg (sub_nonneg.2 h3) q0.le, mul_nonneg (sub_nonneg.2 h3) (sub_nonneg.2 h3), mul_nonneg q0.le q0.le]
    · generalize Pp a b (dens φ) t = P at P48 P72 ⊢
      have P0' : 0 < 1.46 * P := by linarith
      have : 0.008281 / (1.46 * P) < 1 - 0.776 - 0.422 * P := by
        rw [div_lt_iff₀ P0']
        nlinarith only [mul_nonneg (sub_nonneg.2 P48) (sub_nonneg.2 P72)]
      linarith
  · have zz := s15_z548 (n := 1 - a) (by linarith) n1 H.Q0 (by linarith) H.wu H.u1 (by linarith) H.M0 H.M4 I1
    refine s15_vA n0 n1 hb bn b1 b2 H' h3 (z := 0.548 * (1 - Qp a b (dens φ) t / 0.616)) (f := 0.72)
      (by linarith [div_nonneg H.Q0.le (show (0:ℝ) ≤ 0.616 by norm_num)]) zz (s15_f548 H.Q0 h3) ?_
    have P602 : Pp a b (dens φ) t ≤ 0.602 := by
      first | exact h2 | exact le_trans h2 (by norm_num)
    have : 0.008281 / (1.46 * Pp a b (dens φ) t) ≤ 0.012 := by
      rw [div_le_iff₀ (by linarith)]; linarith
    linarith

theorem s15_contact1 {a b : ℝ} {φ : ℝ → ℝ} (hb : 0 < b) (hab : b < a) (hs : a + b < 1) (p : Pr a b φ)
    (n0 : 0.10 ≤ 1 - a) (n1 : 1 - a ≤ 0.15) (bn : b < 1 - a) (b1 : b ≤ 0.13) (b2 : 0.13 < 1 - a → b ≤ 0.118)
    {t₀ t : ℝ} (hP : Pp a b (dens φ) t₀ = 0.72 * (1 - a)) (hg : 1 - sl a (dens φ) t₀ ≤ b) (tt : t₀ ≤ t)
    (h1 : 0.72 * (1 - a) ≤ Pp a b (dens φ) t) (h2 : Pp a b (dens φ) t ≤ 0.15) (h3 : Qp a b (dens φ) t ≤ 0.30) :
    s15_R (1 - a) b (Pp a b (dens φ) t) (Qp a b (dens φ) t) (sl a (dens φ) t) (sl b (dens φ) t)
      ((1 - (1 - (1 - a)) ^ 2) * Qp a b (dens φ) t / Gamma (2 - (1 - (1 - a)))) := by
  have hq : Qp a b (dens φ) t < 0.411 := si_ceiling hb hab hs p n0 n1 bn b1 hP
    (s15_joining hb hab hs p n0 n1 bn b1 hP hg) tt
  have H := adm hb hab hs p t
  have H' : Adm (1 - (1 - a)) b (Pp a b (dens φ) t) (Qp a b (dens φ) t) (sl a (dens φ) t) (sl b (dens φ) t)
      (Mt (dens φ) 1 t) := by rwa [show 1 - (1 - a) = a by ring]
  have I1 : Qp a b (dens φ) t * (2 - sl a (dens φ) t - sl b (dens φ) t)
      ≤ Mt (dens φ) 1 t ^ (1 - a) * (1 - sl a (dens φ) t) := H.I1
  have q43 : Qp a b (dens φ) t ≤ 0.4322 := by linarith
  have P727 := si_peak727 hb hab hs p n0 n1 bn b1 t
  have P0 := H.P0
  have w28 : Pp a b (dens φ) t - 0.028 ≤ sl b (dens φ) t := s15_w28 hb hab hs p (by linarith) t
  rcases le_total (Pp a b (dens φ) t) 0.48 with P48 | P48
  · have zz := s15_z (by linarith) n1 H.Q0 q43 H.wu H.w0 H.u1 H.M0 H.M1 I1
    have P72 : 0.072 ≤ Pp a b (dens φ) t := by linarith
    refine s15_vA n0 n1 hb bn b1 b2 H' h3 (z := 1 - 1.8 * Qp a b (dens φ) t) (f := 0.776)
      (by linarith [H.Q0]) zz ?_ ?_
    · have q0 := H.Q0
      generalize Qp a b (dens φ) t = q at h3 q0 ⊢
      have d : 0 < 1 - (1 + (1 - 1.8 * q)) * 0.0455 := by linarith
      have h : ∀ a c : ℝ, c ≠ 0 → q * (2.066 + 0.92 * (a / c)) = q * (2.066 * c + 0.92 * a) / c := fun a c c0 => by
        field_simp
      rw [h _ _ d.ne', div_le_iff₀ d]
      nlinarith only [h3, q0, mul_nonneg (sub_nonneg.2 h3) q0.le, mul_nonneg (sub_nonneg.2 h3) (sub_nonneg.2 h3), mul_nonneg q0.le q0.le]
    · generalize Pp a b (dens φ) t = P at P48 P72 ⊢
      have P0' : 0 < 1.46 * P := by linarith
      have : 0.008281 / (1.46 * P) < 1 - 0.776 - 0.422 * P := by
        rw [div_lt_iff₀ P0']
        nlinarith only [mul_nonneg (sub_nonneg.2 P48) (sub_nonneg.2 P72)]
      linarith
  · have zz := s15_z548 (n := 1 - a) (by linarith) n1 H.Q0 (by linarith) H.wu H.u1 (by linarith) H.M0 H.M4 I1
    refine s15_vA n0 n1 hb bn b1 b2 H' h3 (z := 0.548 * (1 - Qp a b (dens φ) t / 0.616)) (f := 0.72)
      (by linarith [div_nonneg H.Q0.le (show (0:ℝ) ≤ 0.616 by norm_num)]) zz (s15_f548 H.Q0 h3) ?_
    have P602 : Pp a b (dens φ) t ≤ 0.602 := by
      first | exact h2 | exact le_trans h2 (by norm_num)
    have : 0.008281 / (1.46 * Pp a b (dens φ) t) ≤ 0.012 := by
      rw [div_le_iff₀ (by linarith)]; linarith
    linarith

end Smol1
