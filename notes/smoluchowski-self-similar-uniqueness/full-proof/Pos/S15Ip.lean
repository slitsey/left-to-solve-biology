import Pos.S15Io
import Pos.S15Im
/-! S15 profile estimates, part p: the barrier on the visit and the price. -/
open MeasureTheory Set Filter Topology Real Bio.smoluchowski_self_similar_uniqueness
namespace Smol1
noncomputable section

/-- `S(M)` in closed form -/
lemma si_Sval {n p0 M v1 v2 v3 v4 v5 c1 c2 c3 c4 c5 c6 : ℝ} (n0 : 0 < n) (p00 : 0 < p0) (pv : p0 ≤ v1)
    (h1 : c1 * p0 ≤ n) (h1' : n ≤ c1 * v1) (v12 : v1 ≤ v2) (v23 : v2 ≤ v3) (v34 : v3 ≤ v4) (v45 : v4 ≤ v5) (v5M : v5 ≤ M)
    (h2 : n ≤ c2 * v1) (h3 : n ≤ c3 * v2) (h4 : n ≤ c4 * v3) (h5 : n ≤ c5 * v4) (h6 : n ≤ c6 * v5)
    (k1 : 0 < c1) (k2 : 0 ≤ c2) (k3 : 0 ≤ c3) (k4 : 0 ≤ c4) (k5 : 0 ≤ c5) (k6 : 0 ≤ c6) (hC : ∀ z, |si_c v1 v2 v3 v4 v5 c1 c2 c3 c4 c5 c6 z| ≤ 2) :
    si_S n p0 (si_c v1 v2 v3 v4 v5 c1 c2 c3 c4 c5 c6) M
      = c6 * M - n - n * log (c1 * M / n) - ((c2 - c1) * v1 + (c3 - c2) * v2 + (c4 - c3) * v3 + (c5 - c4) * v4
          + (c6 - c5) * v5) := by
  set c := si_c v1 v2 v3 v4 v5 c1 c2 c3 c4 c5 c6 with hc
  have v10 : 0 < v1 := p00.trans_le pv
  have I : ∀ x y : ℝ, p0 ≤ x → p0 ≤ y → IntervalIntegrable (si_intg n c) volume x y :=
    fun x y hx hy => si_intg_ii (si_c_meas ..) hC p00 hx hy
  have piece : ∀ l v k : ℝ, l ≤ v → (∀ x ∈ Ioc l v, c x = k) →
      ∫ x in l..v, si_intg n c x = ∫ x in l..v, (max n (k * x) - n) / x := by
    intro l v k lv h
    refine intervalIntegral.integral_congr_ae (Eventually.of_forall fun x hx => ?_)
    rw [uIoc_of_le lv] at hx
    unfold si_intg; rw [h x hx]
  have e1 : ∀ x ∈ Ioc p0 v1, c x = c1 := fun x hx => by
    simp only [hc, si_c, if_pos hx.2]
  have e2 : ∀ x ∈ Ioc v1 v2, c x = c2 := fun x hx => by
    simp only [hc, si_c, if_neg (not_le.2 hx.1), if_pos hx.2]
  have e3 : ∀ x ∈ Ioc v2 v3, c x = c3 := fun x hx => by
    have a1 : ¬ x ≤ v1 := not_le.2 (by linarith [hx.1])
    simp only [hc, si_c, if_neg a1, if_neg (not_le.2 hx.1), if_pos hx.2]
  have e4 : ∀ x ∈ Ioc v3 v4, c x = c4 := fun x hx => by
    have a1 : ¬ x ≤ v1 := not_le.2 (by linarith [hx.1])
    have a2 : ¬ x ≤ v2 := not_le.2 (by linarith [hx.1])
    simp only [hc, si_c, if_neg a1, if_neg a2, if_neg (not_le.2 hx.1), if_pos hx.2]
  have e5 : ∀ x ∈ Ioc v4 v5, c x = c5 := fun x hx => by
    have a1 : ¬ x ≤ v1 := not_le.2 (by linarith [hx.1])
    have a2 : ¬ x ≤ v2 := not_le.2 (by linarith [hx.1])
    have a3 : ¬ x ≤ v3 := not_le.2 (by linarith [hx.1])
    simp only [hc, si_c, if_neg a1, if_neg a2, if_neg a3, if_neg (not_le.2 hx.1), if_pos hx.2]
  have e6 : ∀ x ∈ Ioc v5 M, c x = c6 := fun x hx => by
    have a1 : ¬ x ≤ v1 := not_le.2 (by linarith [hx.1])
    have a2 : ¬ x ≤ v2 := not_le.2 (by linarith [hx.1])
    have a3 : ¬ x ≤ v3 := not_le.2 (by linarith [hx.1])
    have a4 : ¬ x ≤ v4 := not_le.2 (by linarith [hx.1])
    simp only [hc, si_c, if_neg a1, if_neg a2, if_neg a3, if_neg a4, if_neg (not_le.2 hx.1)]
  have p2 : p0 ≤ v2 := pv.trans v12
  have p3 : p0 ≤ v3 := p2.trans v23
  have p4 : p0 ≤ v4 := p3.trans v34
  have p5 : p0 ≤ v5 := p4.trans v45
  have pM : p0 ≤ M := p5.trans v5M
  have v20 : 0 < v2 := v10.trans_le v12
  have v30 : 0 < v3 := v20.trans_le v23
  have v40 : 0 < v4 := v30.trans_le v34
  have v50 : 0 < v5 := v40.trans_le v45
  have M0 : 0 < M := v50.trans_le v5M
  unfold si_S
  rw [← intervalIntegral.integral_add_adjacent_intervals (I p0 v5 le_rfl p5) (I v5 M p5 pM),
    ← intervalIntegral.integral_add_adjacent_intervals (I p0 v4 le_rfl p4) (I v4 v5 p4 p5),
    ← intervalIntegral.integral_add_adjacent_intervals (I p0 v3 le_rfl p3) (I v3 v4 p3 p4),
    ← intervalIntegral.integral_add_adjacent_intervals (I p0 v2 le_rfl p2) (I v2 v3 p2 p3),
    ← intervalIntegral.integral_add_adjacent_intervals (I p0 v1 le_rfl pv) (I v1 v2 pv p2),
    piece p0 v1 c1 pv e1, piece v1 v2 c2 v12 e2, piece v2 v3 c3 v23 e3, piece v3 v4 c4 v34 e4,
    piece v4 v5 c5 v45 e5, piece v5 M c6 v5M e6,
    si_I1 n0 p00 k1 h1 h1', si_I n0 v10 v12 h2 k2, si_I n0 v20 v23 h3 k3, si_I n0 v30 v34 h4 k4,
    si_I n0 v40 v45 h5 k5, si_I n0 v50 v5M h6 k6, log_div (mul_pos k1 v10).ne' n0.ne',
    log_div (mul_pos k1 M0).ne' n0.ne', log_mul k1.ne' v10.ne', log_mul k1.ne' M0.ne']
  ring

/-- the primitive value at the peak of band one -/
def si_HvA (n b M : ℝ) : ℝ := (1 + 1.17 * b) * M - 0.2614 * b - n - n * log ((1 + 0.50 * b) * M / n)
def si_HvB (n b M : ℝ) : ℝ := (1 + 1.45 * b) * M - 0.3952 * b - n - n * log ((1 + 0.50 * b) * M / n)

lemma si_cA12 {b : ℝ} (b0 : 0 < b) (b13 : b ≤ 0.13) :
    ∀ c ∈ [1 + 0.50 * b, 1 + 0.50 * b, 1 + 0.56 * b, 1 + 0.71 * b, 1 + 0.85 * b, 1 + 1.17 * b], 1 ≤ c ∧ c ≤ 2 := by
  intro c hc; simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with h | h | h | h | h | h <;> subst h <;> constructor <;> linarith

lemma si_SvalA {n b M : ℝ} (b0 : 0 < b) (b13 : b ≤ 0.13) (n0 : 0.10 ≤ n) (n1 : n ≤ 0.15) (M0 : 0.46 ≤ M) :
    si_S n (0.72 * n) (si_cA b) M = si_HvA n b M := by
  unfold si_cA si_HvA
  rw [si_Sval (by linarith) (by linarith) (by linarith) (by nlinarith only [b13, n0, b0]) (by nlinarith only [n1, b0])
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) M0 (by nlinarith only [n1, b0]) (by nlinarith only [n1, b0])
    (by nlinarith only [n1, b0]) (by nlinarith only [n1, b0]) (by nlinarith only [n1, b0]) (by linarith) (by linarith)
    (by linarith) (by linarith) (by linarith) (by linarith)
    (fun z => (si_c_ge (si_cA12 b0 b13)).2)]
  ring

lemma si_SvalB {n b M : ℝ} (b0 : 0 < b) (b13 : b ≤ 0.13) (n0 : 0.10 ≤ n) (n1 : n ≤ 0.15) (M0 : 0.48 ≤ M) :
    si_S n (0.72 * n) (si_cB b) M = si_HvB n b M := by
  unfold si_cB si_HvB
  rw [si_Sval (by linarith) (by linarith) (by linarith) (by nlinarith only [b13, n0, b0]) (by nlinarith only [n1, b0])
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) M0 (by nlinarith only [n1, b0]) (by nlinarith only [n1, b0])
    (by nlinarith only [n1, b0]) (by nlinarith only [n1, b0]) (by nlinarith only [n1, b0]) (by linarith) (by linarith)
    (by linarith) (by linarith) (by linarith) (by linarith)
    (fun z => (si_c_ge (si_cB12 b0 b13)).2)]
  ring

lemma si_HAlb {a b : ℝ} (b0 : 0 < b) (n0 : 0.10 ≤ 1 - a) (n1 : 1 - a ≤ 0.125) (bn : b < 1 - a) :
    1.33 * (1 - a) ≤ si_HvA (1 - a) b (si_MA a b) := by
  unfold si_HvA
  have M0 : 0 < si_MA a b := by unfold si_MA; linarith
  have e : (1 + 1.17 * b) * si_MA a b - 0.2614 * b - (1 - a) - (1 - a) * log ((1 + 0.50 * b) * si_MA a b / (1 - a))
      = ((1 + 1.17 * b) * si_MA a b - (1 - a) - (1 - a) * log ((1 + 0.50 * b) * si_MA a b / (1 - a))) - 0.2614 * b := by ring
  have l5 : log 5 ≤ 1.60944 := by
    have e5 : log (5:ℝ) = 2 * log 2 + log (5 / 4) := by
      rw [si_lg2 (x := 5) (y := 5 / 4) 2 (by norm_num) (by norm_num)]; norm_num
    have : log (5 / 4) ≤ 0.223144 := si_lub (by norm_num) (by norm_num)
    have := log_two_lt_d9
    linarith
  have n00 : 0 < 1 - a := by linarith
  have n00' : (1:ℝ) - a ≠ 0 := n00.ne'
  have ee : (1 - a) * (0.5 * b + log 5 + si_MA a b / (5 * (1 - a)) - 1)
      = (1 - a) * (0.5 * b + log 5 - 1) + si_MA a b / 5 := by field_simp; try ring
  have key : 1.33 * (1 - a) + 0.2614 * b ≤ (1 + 1.17 * b) * si_MA a b - (1 - a)
      - (1 - a) * (0.5 * b + log 5 + si_MA a b / (5 * (1 - a)) - 1) := by
    rw [ee]
    have := mul_le_mul_of_nonneg_left l5 n00.le
    have hk : 1.33 * (1 - a) + 0.2614 * b ≤ (0.8 + 1.17 * b) * si_MA a b - (1 - a) * (0.5 * b + 1.60944) := by
      unfold si_MA
      nlinarith only [b0, n0, n1, bn, mul_nonneg b0.le (sub_nonneg.2 bn.le), mul_nonneg b0.le (sub_nonneg.2 n1),
        mul_nonneg b0.le (sub_nonneg.2 n0)]
    linarith
  have h15 : (0:ℝ) < 1 + 0.50 * b := by linarith
  rw [ee] at key
  have e2 : log ((1 + 0.50 * b) * si_MA a b / (1 - a)) = log (1 + 0.50 * b) + log 5 + log (si_MA a b / (5 * (1 - a))) := by
    rw [← log_mul h15.ne' (by norm_num), ← log_mul (mul_pos h15 (by norm_num : (0:ℝ) < 5)).ne' (ne_of_gt (div_pos M0 (by linarith)))]
    congr 1; field_simp; try ring
  have h1 := log_le_sub_one_of_pos h15
  have h2 := log_le_sub_one_of_pos (div_pos M0 (show 0 < 5 * (1 - a) by linarith))
  have h3 := mul_le_mul_of_nonneg_left (show log ((1 + 0.50 * b) * si_MA a b / (1 - a))
    ≤ 0.5 * b + log 5 + si_MA a b / (5 * (1 - a)) - 1 by rw [e2]; linarith) n00.le
  rw [ee] at h3
  linarith

lemma si_HBlb {a b : ℝ} (b0 : 0 < b) (b13 : b ≤ 0.13) (n0 : 0.125 ≤ 1 - a) (n1 : 1 - a ≤ 0.15) :
    1.33 * (1 - a) ≤ si_HvB (1 - a) b (si_MB a b) := by
  unfold si_HvB
  have M0 : 0 < si_MB a b := by unfold si_MB; linarith
  have l5 : log 5 ≤ 1.60944 := by
    have e5 : log (5:ℝ) = 2 * log 2 + log (5 / 4) := by
      rw [si_lg2 (x := 5) (y := 5 / 4) 2 (by norm_num) (by norm_num)]; norm_num
    have : log (5 / 4) ≤ 0.223144 := si_lub (by norm_num) (by norm_num)
    have := log_two_lt_d9
    linarith
  have h15 : (0:ℝ) < 1 + 0.50 * b := by linarith
  have n00 : 0 < 1 - a := by linarith
  have n00' : (1:ℝ) - a ≠ 0 := n00.ne'
  have ee : (1 - a) * (0.5 * b + log 5 + si_MB a b / (5 * (1 - a)) - 1)
      = (1 - a) * (0.5 * b + log 5 - 1) + si_MB a b / 5 := by field_simp; try ring
  have hk : 1.33 * (1 - a) + 0.3952 * b ≤ (0.8 + 1.45 * b) * si_MB a b - (1 - a) * (0.5 * b + 1.60944) := by
    unfold si_MB
    nlinarith only [b0, b13, n0, n1, mul_nonneg b0.le (sub_nonneg.2 b13), mul_nonneg b0.le (sub_nonneg.2 n1),
      mul_nonneg b0.le (sub_nonneg.2 n0), mul_nonneg (sub_nonneg.2 b13) (sub_nonneg.2 n1)]
  have e2 : log ((1 + 0.50 * b) * si_MB a b / (1 - a)) = log (1 + 0.50 * b) + log 5 + log (si_MB a b / (5 * (1 - a))) := by
    rw [← log_mul h15.ne' (by norm_num), ← log_mul (mul_pos h15 (by norm_num : (0:ℝ) < 5)).ne' (ne_of_gt (div_pos M0 (by linarith)))]
    congr 1; field_simp; try ring
  have h1 := log_le_sub_one_of_pos h15
  have h2 := log_le_sub_one_of_pos (div_pos M0 (show 0 < 5 * (1 - a) by linarith))
  have h3 := mul_le_mul_of_nonneg_left (show log ((1 + 0.50 * b) * si_MB a b / (1 - a))
    ≤ 0.5 * b + log 5 + si_MB a b / (5 * (1 - a)) - 1 by rw [e2]; linarith) n00.le
  rw [ee] at h3
  have := mul_le_mul_of_nonneg_left l5 n00.le
  linarith

/-- `J < n` below the contact height -/
lemma si_J {a b : ℝ} {φ : ℝ → ℝ} (hb : 0 < b) (hab : b < a) (hs : a + b < 1) (p : Pr a b φ)
    (n0 : 0.10 ≤ 1 - a) (n1 : 1 - a ≤ 0.15) (bn : b < 1 - a) (b13 : b ≤ 0.13) (t : ℝ)
    (hP : Pp a b (dens φ) t ≤ 0.72 * (1 - a)) (hq : Qp a b (dens φ) t ≤ 0.150) :
    Pp a b (dens φ) t * Mt (dens φ) b t * (1 + (1 - sl a (dens φ) t) / (1 - sl b (dens φ) t)) ≤ 1 - a := by
  have H := adm hb hab hs p t
  have q0 := H.Q0
  have P0 := H.P0
  have wu := H.wu
  have u1 := H.u1
  have w1 : sl b (dens φ) t < 1 := wu.trans_lt u1
  have np : 0 < 1 - a := by linarith
  have P108 : Pp a b (dens φ) t ≤ 0.108 := by linarith
  have Mbp := ps_Mj_pos hb hab hs p t (j := b) (by linarith) (by linarith)
  have Mb12 : Mt (dens φ) b t ≤ 1.2 := (si_Mb4 hb hab hs p t).trans (si_4b hb.le b13)
  have hm1 := si_M1a (μ := 1.2) (Q := 0.15) (v := 0.108) hb hab hs p t P108 Mb12 (by linarith) (by norm_num) (by norm_num)
  have Mb38 := si_Mbm (B := 0.13) (μ := 1.038) hb hab hs p t b13 hm1 (by norm_num)
    (si_pow (p := 13) (q := 100) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num))
  have I2 : (1 - sl a (dens φ) t) / (2 - sl a (dens φ) t - sl b (dens φ) t) ≤ Qp a b (dens φ) t *
      ((1 - sl b (dens φ) t) / (2 - sl a (dens φ) t - sl b (dens φ) t) / Pp a b (dens φ) t) ^ ((1 - a) / (1 - b)) := H.I2
  set q := Qp a b (dens φ) t with hqd
  set P := Pp a b (dens φ) t with hPd
  set u := sl a (dens φ) t with hud
  set w := sl b (dens φ) t with hwd
  set R := (1 - u) / (1 - w) with hR
  have R0 : 0 ≤ R := div_nonneg (by linarith) (by linarith)
  have R1 : R ≤ 1 := by rw [hR, div_le_one (by linarith)]; linarith
  have eR : R * (1 - w) = 1 - u := by rw [hR]; exact div_mul_cancel₀ _ (by linarith : (1:ℝ) - w ≠ 0)
  have J1 : P * Mt (dens φ) b t * (1 + R) ≤ P * 1.038 * (1 + R) :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left Mb38 P0.le) (by linarith)
  refine J1.trans ?_
  rcases le_or_gt R 0.33 with c | c
  · have := mul_le_mul hP (show 1 + R ≤ 1.33 by linarith) (by linarith) (by linarith)
    linarith
  have Rp : 0 < R := by linarith
  have I : R * P ^ ((1 - a) / (1 - b)) * (1 + R) ^ ((1 - a) / (1 - b)) ≤ q * (1 + R) := by
    have h := I2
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
    have k : 0 < P ^ ((1 - a) / (1 - b)) * (1 + R) ^ ((1 - a) / (1 - b)) :=
      mul_pos (rpow_pos_of_pos P0 _) (rpow_pos_of_pos R1' _)
    have h2 := mul_le_mul_of_nonneg_right h k.le
    have e3 : q * (P ^ ((1 - a) / (1 - b)) * (1 + R) ^ ((1 - a) / (1 - b)))⁻¹ * (1 + R)
        * (P ^ ((1 - a) / (1 - b)) * (1 + R) ^ ((1 - a) / (1 - b))) = q * (1 + R) := by field_simp
    rw [e3] at h2
    linear_combination h2
  have base : q * (1 + R) / R ≤ 0.61 := by
    rw [div_le_iff₀ Rp]
    have := mul_le_mul_of_nonneg_right hq (show 0 ≤ 1 + R by linarith)
    linarith
  have PN := si_Pn (n := 1 - a) np n1 hb.le b13 P0 q0 Rp I base
  set X := q * (1 + R) / R with hX
  have X0 : 0 < X := div_pos (mul_pos q0 (by linarith)) Rp
  have e : (1 + R) ^ (4.8:ℝ) * (q / R) ^ (5.8:ℝ) * (1 + R) = X ^ (5.8:ℝ) := by
    have eX : X = (1 + R) * (q / R) := by rw [hX]; ring
    have e1 : (1 + R) ^ (4.8:ℝ) * (1 + R) = (1 + R) ^ (5.8:ℝ) := by
      conv_lhs => rw [show (1 + R) ^ (4.8:ℝ) * (1 + R) = (1 + R) ^ (4.8:ℝ) * (1 + R) ^ (1:ℝ) by rw [rpow_one]]
      rw [← rpow_add (by linarith)]; norm_num
    rw [eX, mul_rpow (by linarith) (div_nonneg q0.le R0), ← e1]; ring
  have X5 : X ^ (5.8:ℝ) ≤ 0.09 := by
    refine (rpow_le_rpow_of_exponent_ge X0 (by linarith) (show ((5:ℕ):ℝ) ≤ 5.8 by norm_num)).trans ?_
    rw [rpow_natCast]
    exact (pow_le_pow_left₀ X0.le base 5).trans (by norm_num)
  have h := mul_le_mul_of_nonneg_right ((div_le_iff₀ np).1 PN) (show 0 ≤ 1.038 * (1 + R) by linarith)
  have e2 : (1 + R) ^ (4.8:ℝ) * (q / R) ^ (5.8:ℝ) / 0.15 * (1 - a) * (1.038 * (1 + R))
      = (1 + R) ^ (4.8:ℝ) * (q / R) ^ (5.8:ℝ) * (1 + R) * ((1 - a) * (1.038 / 0.15)) := by ring
  rw [e2, e] at h
  have h2 := mul_le_mul_of_nonneg_right X5 (show 0 ≤ (1 - a) * (1.038 / 0.15) from mul_nonneg np.le (by norm_num))
  linarith

/-- the size of `T` and `D` while `q ≤ .15` -/
lemma si_D {a q : ℝ} (n0 : 0.10 ≤ 1 - a) (q0 : 0 < q) (hq : q ≤ 0.150) :
    0 ≤ (1.35 + 0.60 * ps_Tq a q) * ps_Tq a q ∧ (1.35 + 0.60 * ps_Tq a q) * ps_Tq a q ≤ 1.57 * q := by
  have C1 : 1.08 ≤ (2.2:ℝ) ^ (1 - a) := by
    refine le_trans ?_ (rpow_le_rpow_of_exponent_le (x := 2.2) (by norm_num) n0)
    exact si_root (p := 1) (q := 10) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have Cq : 0.93 ≤ (2.2:ℝ) ^ (1 - a) - q := by linarith
  have T0 : 0 < ps_Tq a q := div_pos q0 (by linarith)
  have Tu : ps_Tq a q ≤ q / 0.93 := div_le_div_of_nonneg_left q0.le (by norm_num) Cq
  refine ⟨mul_nonneg (by linarith) T0.le, ?_⟩
  have h1 : 1.35 + 0.60 * ps_Tq a q ≤ 1.45 := by
    have : q / 0.93 ≤ 0.1614 := by rw [div_le_iff₀ (by norm_num)]; linarith
    linarith
  have h2 := mul_le_mul h1 Tu T0.le (by norm_num : (0:ℝ) ≤ 1.45)
  have e : q / 0.93 = q * (100 / 93) := by ring
  rw [e] at h2
  linarith

/-- `Z` is positive while `q ≤ .15` -/
lemma si_Z {a b : ℝ} {φ : ℝ → ℝ} (hb : 0 < b) (hab : b < a) (hs : a + b < 1) (p : Pr a b φ)
    (n0 : 0.10 ≤ 1 - a) (t : ℝ) (hq : Qp a b (dens φ) t ≤ 0.150) : 0 < ps_Z a b (dens φ) t := by
  have H := adm hb hab hs p t
  obtain ⟨D0, D1⟩ := si_D n0 H.Q0 hq
  have w0 := H.w0
  have wu := H.wu
  unfold ps_Z
  refine mul_pos H.P0 (sub_pos.2 ?_)
  refine lt_of_lt_of_le ?_ wu
  have := mul_lt_mul_of_pos_right (show (1.35 + 0.60 * ps_Tq a (Qp a b (dens φ) t)) * ps_Tq a (Qp a b (dens φ) t) < 1 by
    linarith) w0
  linarith

/-- **RISE-TRANSFER, the barrier** on `q ≤ .15` -/
lemma si_bar {a b L H : ℝ} {φ : ℝ → ℝ} (hb : 0 < b) (hab : b < a) (hs : a + b < 1) (p : Pr a b φ)
    (n0 : 0.10 ≤ 1 - a) (n1 : 1 - a ≤ 0.15) (bn : b < 1 - a) (b13 : b ≤ 0.13) (L1 : 1.66 ≤ L) (hH : 1.33 * (1 - a) ≤ H)
    {t1 τ : ℝ} (h : t1 ≤ τ) (hP : ∀ s ∈ Icc t1 τ, Pp a b (dens φ) s ≤ 0.72 * (1 - a))
    (hq : ∀ s ∈ Icc t1 τ, Qp a b (dens φ) s ≤ 0.150)
    (init1 : Qp a b (dens φ) t1 * (1 - sl b (dens φ) t1) ≤ b * (2.2:ℝ) ^ (1 - a) →
      (1 - a) * (1.135 * ps_Z a b (dens φ) t1 / (1 - a) - 1 - log (1.135 * ps_Z a b (dens φ) t1 / (1 - a)))
        - b * log (Qp a b (dens φ) t1 * (1 - sl b (dens φ) t1))
        + Qp a b (dens φ) t1 * (1 - sl b (dens φ) t1) / (2.2:ℝ) ^ (1 - a) ≤ H + 0.024 * (1 - a) + b * (1 + log (L / b)))
    (init2 : b * (2.2:ℝ) ^ (1 - a) ≤ Qp a b (dens φ) t1 * (1 - sl b (dens φ) t1) →
      exp (-((H + (1 - a) + 0.024 * (1 - a) + b * log (L * (2.2:ℝ) ^ (1 - a))) / (1 - a)))
        ≤ 1.135 * ps_Z a b (dens φ) t1 / (1 - a)) :
    exp (-((H + (1 - a) + 0.024 * (1 - a) + b * log (L * (2.2:ℝ) ^ (1 - a))) / (1 - a)))
      ≤ 1.135 * ps_Z a b (dens φ) τ / (1 - a) := by
  set n := 1 - a with hnn
  set C := (2.2:ℝ) ^ n with hCd
  set F := fun x => Qp a b (dens φ) x * (1 - sl b (dens φ) x) with hFd
  set z := fun x => 1.135 * ps_Z a b (dens φ) x / n with hzd
  set K := H + 0.024 * n + b * (1 + log (L / b)) with hK
  set zs := exp (-((H + n + 0.024 * n + b * log (L * C)) / n)) with hzs
  set B := fun x => n * (z x - 1 - log (z x)) - b * log (F x) + F x / C with hBd
  have np : 0 < n := by linarith
  have L0 : 0 < L := by linarith
  have C0 : 0 < C := rpow_pos_of_pos (by norm_num) _
  have F0 : ∀ x, 0 < F x := fun x => by
    have H := adm hb hab hs p x
    exact mul_pos H.Q0 (sub_pos.2 (H.wu.trans_lt H.u1))
  have Z0 : ∀ x ∈ Icc t1 τ, 0 < ps_Z a b (dens φ) x := fun x hx => si_Z hb hab hs p n0 x (hq x hx)
  have z0 : ∀ x ∈ Icc t1 τ, 0 < z x := fun x hx => div_pos (mul_pos (by norm_num) (Z0 x hx)) np
  have ZP : ∀ x ∈ Icc t1 τ, 1.135 * ps_Z a b (dens φ) x ≤ n := fun x hx => by
    have H := adm hb hab hs p x
    have hZ : ps_Z a b (dens φ) x ≤ Pp a b (dens φ) x := by
      unfold ps_Z
      refine mul_le_of_le_one_right H.P0.le ?_
      have := mul_nonneg (si_D n0 H.Q0 (hq x hx)).1 H.w0.le
      have := H.u1
      linarith
    have := hP x hx
    linarith
  have dF : ∀ x, HasDerivAt F (F x * (n - Pp a b (dens φ) x * Mt (dens φ) b x
      * (1 + (1 - sl a (dens φ) x) / (1 - sl b (dens φ) x)))) x := fun x => ps_dF hb hab hs p x
  have Fmono : MonotoneOn F (Icc t1 τ) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc _ _)
      (fun x _ => (dF x).continuousAt.continuousWithinAt) (fun x _ => (dF x).hasDerivWithinAt) fun x hx => ?_
    have hx' := interior_subset hx
    exact mul_nonneg (F0 x).le (sub_nonneg.2 (si_J hb hab hs p n0 n1 bn b13 x (hP x hx') (hq x hx')))
  have FE : ∀ x ∈ Icc t1 τ, _ := fun x hx =>
    ps_FE5 (c := 1.135) hb hab hs p x (by linarith) n1 bn (by have := hP x hx; linarith) (by norm_num) (Z0 x hx) (ZP x hx)
  have key : ∀ σ ∈ Icc t1 τ, F σ ≤ b * C → zs ≤ z σ := by
    intro σ hσ hF
    have sub : Icc t1 σ ⊆ Icc t1 τ := Icc_subset_Icc le_rfl hσ.2
    have FbC : ∀ x ∈ Icc t1 σ, F x ≤ b * C := fun x hx => (Fmono (sub hx) hσ hx.2).trans hF
    have BK : B σ ≤ K := by
      have dB : ∀ x ∈ Icc t1 τ, _ := fun x hx => (FE x hx).1
      refine ps_barrier (f := B) (x := t1) (y := σ) (C := K) ?_ ?_ ?_ σ (right_mem_Icc.2 hσ.1)
      · intro x hx
        obtain ⟨d, hd, _⟩ := dB x (sub hx)
        exact hd.continuousAt.continuousWithinAt
      · exact init1 (FbC t1 (left_mem_Icc.2 hσ.1))
      · intro x hx hBx
        have hx' : x ∈ Icc t1 σ := Ico_subset_Icc_self hx
        obtain ⟨d, hd, le⟩ := dB x (sub hx')
        refine ⟨d, ?_, hd.hasDerivWithinAt⟩
        have hz : z x * exp (-(z x)) ≤ 0.095 * exp ((b * (log (b / (L * F x)) - 1) + F x / C) / n) := by
          set E := b * (log (b / (L * F x)) - 1) + F x / C with hE
          have eE : K + b * log (F x) - F x / C = H + 0.024 * n - E := by
            rw [hE, hK, log_div hb.ne' (mul_pos L0 (F0 x)).ne', log_mul L0.ne' (F0 x).ne', log_div L0.ne' hb.ne']
            ring
          have h1 : H + 0.024 * n - E < n * (z x - 1 - log (z x)) := by
            rw [← eE]
            change K < n * (z x - 1 - log (z x)) - b * log (F x) + F x / C at hBx
            linarith
          have h2 : log (z x) - z x ≤ E / n - 2.354 := by
            have h3 : (1.354:ℝ) * n ≤ H + 0.024 * n := by linarith
            have h4 : log (z x) - z x ≤ (E - (H + 0.024 * n)) / n - 1 := by
              rw [le_sub_iff_add_le, le_div_iff₀ np]; linear_combination h1.le
            have h5 : (E - (H + 0.024 * n)) / n ≤ E / n - 1.354 := by
              rw [div_le_iff₀ np]
              have := np.ne'
              have : (E / n - 1.354) * n = E - 1.354 * n := by field_simp; try ring
              linarith
            linarith
          have e1 : z x * exp (-(z x)) = exp (log (z x) - z x) := by
            rw [sub_eq_add_neg, exp_add, exp_log (z0 x (sub hx'))]
          have e2 : exp (-(2.354:ℝ)) ≤ 0.095 := by
            have : exp (-(2.354:ℝ)) ≤ exp (-log (200 / 19)) := by
              refine exp_le_exp.2 (neg_le_neg ?_)
              have e3 : log (200 / 19 : ℝ) = 3 * log 2 + log (25 / 19) := by
                rw [si_lg2 (x := 200 / 19) (y := 25 / 19) 3 (by norm_num) (by norm_num)]; norm_num
              have : log (25 / 19 : ℝ) ≤ 0.27444 := si_lub (by norm_num) (by norm_num)
              have := log_two_lt_d9
              linarith
            rw [exp_neg (log _), exp_log (by norm_num)] at this
            exact this.trans (by norm_num)
          rw [e1]
          refine (exp_le_exp.2 h2).trans ?_
          rw [sub_eq_add_neg, exp_add, mul_comm]
          exact mul_le_mul_of_nonneg_right e2 (exp_pos _).le
        have R := si_rise (L := L) hb hab hs p n0 n1 bn b13 L1 x (hP x (sub hx')) (hq x (sub hx')) (FbC x hx') hz
        refine le.trans ?_
        change -(n - 1.135 * ps_Z a b (dens φ) x) * F x * ps_Tq a (Qp a b (dens φ) x) / C
          + (b - F x / C) * (Pp a b (dens φ) x * Mt (dens φ) b x * (1 + (1 - sl a (dens φ) x) / (1 - sl b (dens φ) x))
            - 1.135 * ps_Z a b (dens φ) x) ≤ 0
        have e : -(n - 1.135 * ps_Z a b (dens φ) x) * F x * ps_Tq a (Qp a b (dens φ) x) / C
            = -((n - 1.135 * ps_Z a b (dens φ) x) * F x * ps_Tq a (Qp a b (dens φ) x) / C) := by ring
        rw [e]
        exact (neg_add_nonpos_iff.2 R.le)
    have zσ := z0 σ hσ
    have h1 : b * log (F σ) - F σ / C ≤ b * log (b * C) - b := by
      have h2 := log_le_sub_one_of_pos (div_pos (F0 σ) (mul_pos hb C0))
      rw [log_div (F0 σ).ne' (mul_pos hb C0).ne'] at h2
      have h3 := mul_le_mul_of_nonneg_left h2 hb.le
      have := hb.ne'
      have := C0.ne'
      have e : b * (F σ / (b * C) - 1) = F σ / C - b := by field_simp; try ring
      linarith
    have e : K + b * log (b * C) - b = H + 0.024 * n + b * log (L * C) := by
      rw [hK, log_mul hb.ne' C0.ne', log_mul L0.ne' C0.ne', log_div L0.ne' hb.ne']; ring
    have h4 : -(n * log (z σ)) ≤ H + n + 0.024 * n + b * log (L * C) := by
      change n * (z σ - 1 - log (z σ)) - b * log (F σ) + F σ / C ≤ K at BK
      have := mul_nonneg np.le zσ.le
      linarith
    rw [hzs, ← exp_log zσ, exp_le_exp, neg_le, le_div_iff₀ np]
    linear_combination h4
  have τm : τ ∈ Icc t1 τ := right_mem_Icc.2 h
  have t1m : t1 ∈ Icc t1 τ := left_mem_Icc.2 h
  change zs ≤ z τ
  rcases le_or_gt (F τ) (b * C) with c | c
  · exact key τ τm c
  have step : ∃ σ ∈ Icc t1 τ, zs ≤ z σ ∧ b * C ≤ F σ := by
    rcases le_or_gt (b * C) (F t1) with c1 | c1
    · exact ⟨t1, t1m, init2 c1, c1⟩
    · have cF : ContinuousOn F (Icc t1 τ) := fun x _ => (dF x).continuousAt.continuousWithinAt
      obtain ⟨σ, hσ, e⟩ := intermediate_value_Icc h cF ⟨c1.le, c.le⟩
      exact ⟨σ, hσ, key σ hσ e.le, e.ge⟩
  obtain ⟨σ, hσ, h1, h2⟩ := step
  have sub : Icc σ τ ⊆ Icc t1 τ := Icc_subset_Icc hσ.1 le_rfl
  have dZ : ∀ x ∈ Icc σ τ, ∃ d, HasDerivAt (ps_Z a b (dens φ)) d x ∧ 0 ≤ d := fun x hx =>
    (FE x (sub hx)).2 (h2.trans (Fmono hσ (sub hx) hx.1))
  have Zm : ps_Z a b (dens φ) σ ≤ ps_Z a b (dens φ) τ := by
    refine (?_ : MonotoneOn (ps_Z a b (dens φ)) (Icc σ τ)) (left_mem_Icc.2 hσ.2) (right_mem_Icc.2 hσ.2) hσ.2
    choose! d hd d0 using dZ
    refine monotoneOn_of_hasDerivWithinAt_nonneg (f' := d) (convex_Icc _ _)
      (fun x hx => (hd x hx).continuousAt.continuousWithinAt)
      (fun x hx => (hd x (interior_subset hx)).hasDerivWithinAt) fun x hx => d0 x (interior_subset hx)
  refine h1.trans ?_
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left Zm (by norm_num)) np.le

end
end Smol1
