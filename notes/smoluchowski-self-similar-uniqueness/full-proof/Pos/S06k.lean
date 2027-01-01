import Pos.S06i
import Pos.S06j
import Pos.Pass8
import Pos.Pass14
/-! S06, part k: ONE-STRIP §3. -/
open MeasureTheory Set Filter Topology Real Bio.smoluchowski_self_similar_uniqueness
namespace Smol1
noncomputable section

def s06_Phi (N q : ℝ) : ℝ := q * (1.991 + 0.909 * (1 - 2 * q / N)) / 0.968

lemma s06_Phi_mono {N y z : ℝ} (N0 : 0.968 ≤ N) (yz : y ≤ z) (z1 : z ≤ 0.432) (y0 : 0 ≤ y) :
    s06_Phi N y ≤ s06_Phi N z := by
  have n0 : 0 < N := by linarith
  have e : s06_Phi N z - s06_Phi N y = (z - y) * (2.9 - 1.818 * (z + y) / N) / 0.968 := by
    unfold s06_Phi; field_simp; ring
  have h : 1.818 * (z + y) / N ≤ 2.9 := by rw [div_le_iff₀ n0]; linarith
  have := mul_nonneg (sub_nonneg.2 yz) (sub_nonneg.2 h)
  have := div_nonneg this (show (0:ℝ) ≤ 0.968 by norm_num)
  linarith

lemma s06_Phi_slope {y z : ℝ} (yz : y ≤ z) (z1 : z ≤ 0.4485) :
    1.36 * (z - y) ≤ s06_Phi 1.043 z - s06_Phi 1.043 y := by
  have e : s06_Phi 1.043 z - s06_Phi 1.043 y = (z - y) * ((2.9 - 1.818 * (z + y) / 1.043) / 0.968) := by
    unfold s06_Phi; ring
  have h : 1.36 ≤ (2.9 - 1.818 * (z + y) / 1.043) / 0.968 := by
    rw [le_div_iff₀ (by norm_num)]
    have : 1.818 * (z + y) / 1.043 ≤ 1.575 := by rw [div_le_iff₀ (by norm_num)]; linarith
    linarith
  have := mul_le_mul_of_nonneg_left h (sub_nonneg.2 yz)
  linarith

/-- the ends in `P` -/
lemma s06_quad {x x0 x1 c B : ℝ} (x00 : 0 < x0) (h0 : x0 ≤ x) (h1 : x ≤ x1)
    (e0 : 0.21 * x0 + c / x0 ≤ B) (e1 : 0.21 * x1 + c / x1 ≤ B) : 0.21 * x + c / x ≤ B := by
  have x0' : 0 < x := by linarith
  have x1' : 0 < x1 := by linarith
  have key : ∀ y : ℝ, 0 < y → (0.21 * y + c / y ≤ B ↔ 0.21 * y ^ 2 + c ≤ B * y) := by
    intro y y0
    have e : 0.21 * y + c / y = (0.21 * y ^ 2 + c) / y := by field_simp
    rw [e, div_le_iff₀ y0]
  rw [key _ x00] at e0
  rw [key _ x1'] at e1
  rw [key _ x0']
  rcases eq_or_lt_of_le (h0.trans h1) with h | h
  · have : x = x0 := le_antisymm (by linarith) h0
    rw [this]; exact e0
  have d : 0 < x1 - x0 := by linarith
  have a1 := mul_le_mul_of_nonneg_left e0 (sub_nonneg.2 h1)
  have a2 := mul_le_mul_of_nonneg_left e1 (sub_nonneg.2 h0)
  have q := mul_nonneg (mul_nonneg (sub_nonneg.2 h0) (sub_nonneg.2 h1)) d.le
  have : (x1 - x0) * (0.21 * x ^ 2 + c) ≤ (x1 - x0) * (B * x) := by nlinarith only [a1, a2, q]
  exact le_of_mul_le_mul_left this d

lemma s06_tail {P R x1 c B : ℝ} (hp : 0.048 ≤ R * P) (R1 : 1 ≤ R) (P0 : 0 < P) (P1 : P ≤ x1)
    (c0 : 0 ≤ c) (e0 : 0.21 * 0.048 + c / 0.048 ≤ B) (e1 : 0.21 * x1 + c / x1 ≤ B) :
    0.21 * P + c / (R * P) ≤ B := by
  rcases le_total P 0.048 with h | h
  · have : c / (R * P) ≤ c / 0.048 := div_le_div_of_nonneg_left c0 (by norm_num) hp
    linarith
  · have : c / (R * P) ≤ c / P :=
      div_le_div_of_nonneg_left c0 P0 (le_mul_of_one_le_left P0.le R1)
    have := s06_quad (by norm_num : (0:ℝ) < 0.048) h P1 e0 e1
    linarith

/-- `Θ` with `c₁ = .909`, and the loss in `w` -/
lemma s06_Th9 {a b t : ℝ} {φ : ℝ → ℝ} (hb : 0 < b) (hab : b < a) (hs : a + b < 1) (p : Pr a b φ)
    (ha : 0.94 ≤ a) (ha' : a ≤ 0.95) (q35 : 0.35 ≤ Qp a b (dens φ) t) :
    let q := Qp a b (dens φ) t; let P := Pp a b (dens φ) t; let u := sl a (dens φ) t; let w := sl b (dens φ) t
    q * Kj a (u - w) + P * Kj b (-(a - b)) ≤ s06_Phi 1.043 q + 0.21 * P - 0.028 * w ∧
    (∀ N : ℝ, Mt (dens φ) 1 t ^ (1 - a) ≤ N → 0.96 ≤ N → N ≤ 1.043 →
      q * Kj a (u - w) + P * Kj b (-(a - b)) ≤ s06_Phi N q + 0.21 * P) := by
  intro q P u w
  have H := adm hb hab hs p t
  have n0 : 0.05 ≤ 1 - a := by linarith
  have n1 : 1 - a ≤ 0.06 := by linarith
  have b1 : b ≤ 0.06 := by linarith
  have q0 : 0 < q := H.Q0
  have P0 : 0 < P := H.P0
  have w0 : 0 < w := H.w0
  have wu : w ≤ u := H.wu
  have u1 : u < 1 := H.u1
  have q4 : q ≤ 0.4485 := by
    have := (s06_Kc hb hab hs p ha ha' t).1
    change q ≤ _ at this; linarith
  have q35' : 0.35 ≤ q := q35
  have x := s06_x (t := t) hb hab hs p ha ha'
  change (u - w) / (2 - (u - w)) ≤ 1 - 2 * q / 1.043 - (1 - 2 * (1 + (1 - a)) * q / 1.043) * w at x
  have k0 : 0 ≤ u - w := by linarith
  have co : 0.088 ≤ 1 - 2 * (1 + (1 - a)) * q / 1.043 := by
    have h1 : 2 * (1 + (1 - a)) * q ≤ 2 * 1.06 * 0.4485 :=
      mul_le_mul (by linarith) q4 q0.le (by norm_num)
    have h2 : 2 * (1 + (1 - a)) * q / 1.043 ≤ 0.912 := by rw [div_le_iff₀ (by norm_num)]; linarith
    linarith
  have m := mul_le_mul_of_nonneg_right co w0.le
  have x1 : (u - w) / (2 - (u - w)) ≤ 1 - 2 * q / 1.043 - 0.088 * w := by linarith
  have k51 : u - w ≤ 0.51 := by
    have h1 : 1 - 2 * q / 1.043 ≤ 0.33 := by
      have : 0.67 ≤ 2 * q / 1.043 := by rw [le_div_iff₀ (by norm_num)]; linarith
      linarith
    have h2 : (u - w) / (2 - (u - w)) ≤ 0.33 := by linarith
    rw [div_le_iff₀ (by linarith)] at h2
    linarith
  have Th : ∀ X : ℝ, (u - w) / (2 - (u - w)) ≤ X →
      q * Kj a (u - w) + P * Kj b (-(a - b)) ≤ q * (1.991 + 0.909 * X) / 0.968 + 0.21 * P := fun X hX =>
    s06_Th ha ha' hb b1 hs q0 P0.le k0 k51 (by norm_num) (by norm_num) (by norm_num) hX
  constructor
  · refine (Th _ x1).trans ?_
    have e : q * (1.991 + 0.909 * (1 - 2 * q / 1.043 - 0.088 * w)) / 0.968
        = s06_Phi 1.043 q - 0.909 * 0.088 / 0.968 * (q * w) := by unfold s06_Phi; ring
    have h : 0.35 * w ≤ q * w := mul_le_mul_of_nonneg_right q35' w0.le
    rw [e]; linarith
  · intro N hN N0 N1
    have g0 : 0 < 1 - u := by linarith
    have slope := (s06_slope (t := t) hb hab hs p).1
    have h : q * ((1 - u) + (1 - w)) ≤ N * (1 - u) := slope.trans (mul_le_mul_of_nonneg_right hN g0.le)
    obtain ⟨_, y, _⟩ := s06_I g0 (by linarith) (by linarith) q0 (by linarith) h
    have e : (1 - w) - (1 - u) = u - w := by ring
    rw [e] at y
    exact Th _ y

/-- `Θ < 1` with room, through `q ≤ .35` -/
lemma s06_Th35 {a b t : ℝ} {φ : ℝ → ℝ} (hb : 0 < b) (hab : b < a) (hs : a + b < 1) (p : Pr a b φ)
    (ha : 0.94 ≤ a) (ha' : a ≤ 0.95) (q35 : Qp a b (dens φ) t ≤ 0.35) :
    Qp a b (dens φ) t * Kj a (sl a (dens φ) t - sl b (dens φ) t) + Pp a b (dens φ) t * Kj b (-(a - b))
      ≤ 0.832 + 0.21 * Pp a b (dens φ) t := by
  have H := adm hb hab hs p t
  have x := s06_x (t := t) hb hab hs p ha ha'
  dsimp only at x
  set q := Qp a b (dens φ) t with hq
  set P := Pp a b (dens φ) t with hP
  set u := sl a (dens φ) t with hu
  set w := sl b (dens φ) t with hw
  have n1 : 1 - a ≤ 0.06 := by linarith
  have b1 : b ≤ 0.06 := by linarith
  have q0 : 0 < q := H.Q0
  have P0 : 0 < P := H.P0
  have w0 : 0 < w := H.w0
  have wu : w ≤ u := H.wu
  have u1 : u < 1 := H.u1
  have co : 0 ≤ 1 - 2 * (1 + (1 - a)) * q / 1.043 := by
    have h1 : 2 * (1 + (1 - a)) * q ≤ 2 * 1.06 * 0.35 := mul_le_mul (by linarith) q35 q0.le (by norm_num)
    have h2 : 2 * (1 + (1 - a)) * q / 1.043 ≤ 1 := by rw [div_le_one (by norm_num)]; linarith
    linarith
  have m := mul_nonneg co w0.le
  have x1 : (u - w) / (2 - (u - w)) ≤ 1 - 2 * q / 1.043 := by linarith
  have h := s06_Th (a := a) (b := b) (q := q) (P := P) (k := u - w) (c := 0.927) (K := 1)
    ha ha' hb b1 hs q0 P0.le (by linarith) (by linarith) (by norm_num) (by norm_num) (by norm_num) x1
  refine h.trans ?_
  have e : q * (1.991 + 0.927 * (1 - 2 * q / 1.043)) / 0.968 ≤ 0.832 := by
    rw [div_le_iff₀ (by norm_num)]
    have m1 := mul_nonneg (sub_nonneg.2 q35) (show 0 ≤ 2.918 - 1.854 / 1.043 * (q + 0.35) by
      have : 1.854 / 1.043 * (q + 0.35) ≤ 1.854 / 1.043 * 0.7 := mul_le_mul_of_nonneg_left (by linarith) (by norm_num)
      have n : (1.854:ℝ) / 1.043 * 0.7 ≤ 1.3 := by norm_num
      linarith)
    have e : q * (1.991 + 0.927 * (1 - 2 * q / 1.043)) = 2.918 * q - 1.854 / 1.043 * q ^ 2 := by ring
    rw [e]
    have n : (2.918:ℝ) * 0.35 - 1.854 / 1.043 * 0.35 ^ 2 ≤ 0.832 * 0.968 := by norm_num
    linarith
  linarith

/-- the backwards bound: `Θ ≤ Φ(Z) + .017` -/
lemma s06_ceil {a b t Z : ℝ} {φ : ℝ → ℝ} (hb : 0 < b) (hab : b < a) (hs : a + b < 1) (p : Pr a b φ)
    (ha : 0.94 ≤ a) (ha' : a ≤ 0.95) (q35 : 0.35 ≤ Qp a b (dens φ) t) (qZ : Qp a b (dens φ) t ≤ Z)
    (Z0 : 0.432 ≤ Z) (Z1 : Z ≤ 0.4485)
    (look : 1 - a < sl b (dens φ) t → Qp a b (dens φ) (t - log (sl b (dens φ) t / (1 - a))) ≤ Z) :
    Qp a b (dens φ) t * Kj a (sl a (dens φ) t - sl b (dens φ) t) + Pp a b (dens φ) t * Kj b (-(a - b))
      ≤ s06_Phi 1.043 Z + 0.017 := by
  have H := adm hb hab hs p t
  have th := (s06_Th9 hb hab hs p ha ha' q35).1
  have peak := s06_peak hb hab hs p ha ha' t
  have wl := ps_wlow hb hab hs p t
  have n0 : 0.05 ≤ 1 - a := by linarith
  have n1 : 1 - a ≤ 0.06 := by linarith
  have b1 : b ≤ 0.06 := by linarith
  set q := Qp a b (dens φ) t with hq
  set P := Pp a b (dens φ) t with hP
  set u := sl a (dens φ) t with hu
  set w := sl b (dens φ) t with hw
  have q0 : 0 < q := H.Q0
  have w0 : 0 < w := H.w0
  have P614 : P ≤ 0.614 := by linarith
  have w12 : P - 0.012 ≤ w := by
    have h : b / (2 * exp 1 * (1 - b)) ≤ 0.012 := by
      have e1 := Real.exp_one_gt_d9
      have d : 5.1 ≤ 2 * exp 1 * (1 - b) := by
        have := mul_le_mul (show 2 * 2.7182818283 ≤ 2 * exp 1 by linarith) (show 0.94 ≤ 1 - b by linarith)
          (by norm_num) (by positivity)
        linarith
      rw [div_le_iff₀ (by linarith)]; linarith
    linarith
  rcases le_or_gt P 0.072 with c | c
  ·
    have mq : s06_Phi 1.043 q ≤ s06_Phi 1.043 Z := by
      have := s06_Phi_slope qZ Z1
      linarith
    linarith
  -- the ceiling
  set n := 1 - a with hn
  have nn : 0 < n := by linarith
  set z := P - 0.012 with hz
  have z0 : 0.06 ≤ z := by rw [hz]; linarith
  have z1 : z ≤ 0.602 := by rw [hz]; linarith
  have zp : 0 < z := by linarith
  have wn : n < w := by linarith
  have ceil := ps_ceiling (K := Z) hb hab hs p t wn (look wn)
  rw [← hw, ← hq, ← hn] at ceil
  set D := z - 0.06 - 0.06 * log (z / 0.06) with hD
  have logd : ∀ x y : ℝ, 0 < x → 0 < y → log y - log x ≤ (y - x) / x := by
    intro x y x0 y0
    have h := log_le_sub_one_of_pos (div_pos y0 x0)
    rw [log_div y0.ne' x0.ne'] at h
    have e : y / x - 1 = (y - x) / x := by field_simp
    linarith
  have D0 : 0 ≤ D := by
    have h := logd 0.06 z (by norm_num) zp
    rw [hD, log_div zp.ne' (by norm_num)]
    have h2 := mul_le_mul_of_nonneg_left h (show (0:ℝ) ≤ 0.06 by norm_num)
    have e : 0.06 * ((z - 0.06) / 0.06) = z - 0.06 := by ring
    rw [e] at h2
    exact sub_nonneg.2 h2
  have Dloss : D ≤ w - n - n * log (w / n) := by
    have s1 : z - n - n * log (z / n) ≤ w - n - n * log (w / n) := by
      have h := logd z w zp w0
      have h2 := mul_le_mul_of_nonneg_left h nn.le
      have h3 : n * ((w - z) / z) ≤ w - z := by
        rw [← mul_div_assoc, div_le_iff₀ zp, mul_comm (w - z) z]
        exact mul_le_mul_of_nonneg_right (by linarith) (by linarith)
      rw [log_div w0.ne' nn.ne', log_div zp.ne' nn.ne']
      linarith
    have s2 : D ≤ z - n - n * log (z / n) := by
      have h := logd n 0.06 nn (by norm_num)
      have h2 := mul_le_mul_of_nonneg_left h nn.le
      have e : n * ((0.06 - n) / n) = 0.06 - n := by field_simp
      have L : 0 ≤ log z - log 0.06 := sub_nonneg.2 (log_le_log (by norm_num) z0)
      have h3 := mul_nonneg (show 0 ≤ 0.06 - n by linarith) L
      rw [hD, log_div zp.ne' (by norm_num), log_div zp.ne' nn.ne']
      linarith
    linarith
  have D41 : D ≤ 0.41 := by
    have mono : D ≤ 0.602 - 0.06 - 0.06 * log (0.602 / 0.06) := by
      have h := logd z 0.602 zp (by norm_num)
      have h3 : 0.06 * ((0.602 - z) / z) ≤ 0.602 - z := by
        rw [← mul_div_assoc, div_le_iff₀ zp, mul_comm (0.602 - z) z]
        exact mul_le_mul_of_nonneg_right z0 (by linarith)
      rw [hD, log_div zp.ne' (by norm_num), log_div (by norm_num) (by norm_num)]
      linarith
    have l10 : 2.3 ≤ log (0.602 / 0.06) := by
      have h1 : log (10:ℝ) ≤ log (0.602 / 0.06) := log_le_log (by norm_num) (by norm_num)
      have e : log (10:ℝ) = 3 * log 2 + log (5/4) := by
        rw [show (10:ℝ) = 2 ^ 3 * (5/4) by norm_num, log_mul (by norm_num) (by norm_num), log_pow]; norm_num
      have a := s06_lg (y := 5/4) (by norm_num)
      norm_num only at a
      have := Real.log_two_gt_d9
      linarith [a.1]
    linarith
  set y := Z * exp (-D) with hy
  have qy : q ≤ y := by
    refine ceil.trans (mul_le_mul_of_nonneg_left (exp_le_exp.2 (neg_le_neg Dloss)) (by linarith))
  have eD : exp (-D) ≤ 1 - 0.8 * D := by
    have h := Real.quadratic_le_exp_of_nonneg D0
    have p1 : 0 ≤ 1 - 0.8 * D := by linarith
    have h1 : 1 ≤ (1 - 0.8 * D) * (1 + D + D ^ 2 / 2) := by
      have m1 := mul_le_mul_of_nonneg_left D41 D0
      have m2 := mul_le_mul_of_nonneg_left m1 D0
      have e : (1 - 0.8 * D) * (1 + D + D ^ 2 / 2) = 1 + D * (0.2 - 0.3 * D - 0.4 * D ^ 2) := by ring
      have : 0 ≤ D * (0.2 - 0.3 * D - 0.4 * D ^ 2) := by
        refine mul_nonneg D0 ?_
        nlinarith only [D41, D0, m1]
      linarith
    have h2 := mul_le_mul_of_nonneg_left h p1
    have h3 := mul_le_mul_of_nonneg_right (h1.trans h2) (exp_pos (-D)).le
    rw [one_mul, mul_assoc, ← exp_add, add_neg_cancel, exp_zero, mul_one] at h3
    exact h3
  have yZ : y ≤ Z := by
    refine mul_le_of_le_one_right (by linarith) (exp_le_one_iff.2 (by linarith))
  have Zy : 0.3456 * D ≤ Z - y := by
    have h1 := mul_le_mul_of_nonneg_left eD (show 0 ≤ Z by linarith)
    have h2 := mul_le_mul_of_nonneg_right Z0 D0
    rw [hy]; linarith
  have m1 : s06_Phi 1.043 q ≤ s06_Phi 1.043 y := by
    have := s06_Phi_slope qy (yZ.trans Z1)
    linarith
  have m2 := s06_Phi_slope yZ Z1
  have gP : 0.182 * P + 0.000336 - 0.46 * D ≤ 0.017 := by
    have h := log_le_sub_one_of_pos (div_pos zp (by norm_num : (0:ℝ) < 0.1))
    rw [log_div zp.ne' (by norm_num)] at h
    have l53 : log (0.1:ℝ) - log 0.06 ≤ 0.5109 := by
      have e : log (0.1:ℝ) - log 0.06 = log (5/3) := by
        rw [← log_div (by norm_num) (by norm_num)]; norm_num
      have a := s06_lg (y := 5/3) (by norm_num)
      norm_num only at a
      linarith [a.2]
    have e : P = z + 0.012 := by rw [hz]; ring
    rw [hD, e, log_div zp.ne' (by norm_num)]
    have e1 : z / 0.1 - 1 = 10 * z - 1 := by ring
    rw [e1] at h
    have L : log z - log 0.06 ≤ 10 * z - 0.4891 := by linarith only [h, l53]
    have m := mul_le_mul_of_nonneg_left L (show (0:ℝ) ≤ 0.46 * 0.06 by norm_num)
    generalize log z - log 0.06 = E at m ⊢
    linarith only [m, z0]
  linarith
end
end Smol1
