import Pos.S15I
import Pos.S15Ia
import Pos.S15a

namespace Smol1
open Real

/-! NEXT-LOW (2): the endpoint comparisons with the price `L`, one lemma per row of the `N, e` table.
The endpoints in `n` come from the log convexity of `n²/L` in `1/n`; in the height, `L` is bounded below by its
value at the left end of the row times `1 + λ (q - q₁)`. -/

noncomputable def s15_L (n q : ℝ) : ℝ := if n ≤ 0.125 then si_LA n q else si_LB n q

def s15_num (n q N e : ℝ) : Prop :=
  (n * q) ^ 2 * ((N - 2 * q) / (N - q)) * (1 - (0.9949 - 2.986 * q + e * q ^ 2))
    < (0.371 + n * q) * (0.9949 - 2.986 * q + e * q ^ 2) * s15_L n q

lemma s15_w_C1 : (1.08:ℝ) ≤ 2.2 ^ (0.1:ℝ) ∧ (2.2:ℝ) ^ (0.1:ℝ) ≤ 1.0821 := by
  rw [show (0.1:ℝ) = ((1:ℕ):ℝ) / ((10:ℕ):ℝ) by norm_num]
  exact ⟨s15_le_rp (by norm_num) (by norm_num) (by norm_num) (by norm_num),
    s15_rp_le (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩
lemma s15_w_C2 : (1:ℝ) ≤ 2.2 ^ (0.125:ℝ) ∧ (2.2:ℝ) ^ (0.125:ℝ) ≤ 1.1036 := by
  refine ⟨one_le_rpow (by norm_num) (by norm_num), ?_⟩
  rw [show (0.125:ℝ) = ((1:ℕ):ℝ) / ((8:ℕ):ℝ) by norm_num]
  exact s15_rp_le (by norm_num) (by norm_num) (by norm_num) (by norm_num)
lemma s15_w_C3 : (1:ℝ) ≤ 2.2 ^ (0.15:ℝ) ∧ (2.2:ℝ) ^ (0.15:ℝ) ≤ 1.1257 := by
  refine ⟨one_le_rpow (by norm_num) (by norm_num), ?_⟩
  rw [show (0.15:ℝ) = ((3:ℕ):ℝ) / ((20:ℕ):ℝ) by norm_num]
  exact s15_rp_le (by norm_num) (by norm_num) (by norm_num) (by norm_num)

lemma s15_w_mu {e q Cu mu : ℝ} (C : (2.2:ℝ) ^ e ≤ Cu) (q0 : 0 ≤ q) (q1 : q < 1) (e0 : 0 ≤ e)
    (h : log (1 - q / Cu) ≤ mu) : log (1 - q / (2.2:ℝ) ^ e) ≤ mu := by
  have C1 : (1:ℝ) ≤ 2.2 ^ e := one_le_rpow (by norm_num) e0
  have C0 : (0:ℝ) < 2.2 ^ e := by linarith
  have a : q / (2.2:ℝ) ^ e < 1 := by rw [div_lt_one C0]; linarith
  have b : q / Cu ≤ q / (2.2:ℝ) ^ e := div_le_div_of_nonneg_left q0 C0 C
  exact (log_le_log (by linarith) (by linarith)).trans h

lemma s15_w_exp {ℓ c Y X : ℝ} {k : ℕ} (l0 : 0 < ℓ) (c0 : 0 < c) (h : log (ℓ * 2 ^ k / c) ≤ Y)
    (h2 : Y - k * 0.6931471803 ≤ X) : ℓ ≤ c * exp X := by
  have e : log (ℓ * 2 ^ k / c) = log (ℓ / c) + k * log 2 := by
    rw [mul_div_right_comm, log_mul (div_pos l0 c0).ne' (pow_ne_zero _ two_ne_zero), log_pow]
  have l2 := mul_le_mul_of_nonneg_left (show (0.6931471803:ℝ) ≤ log 2 from le_of_lt log_two_gt_d9)
    (Nat.cast_nonneg (α := ℝ) k)
  have h3 : log (ℓ / c) ≤ X := by linarith
  rw [log_le_iff_le_exp (div_pos l0 c0), div_le_iff₀ c0] at h3
  linarith

lemma s15_w_G18 : ps_G 0.18 = 0 := by unfold ps_G; exact intervalIntegral.integral_same

lemma s15_w_E0 {m : ℝ} (m0 : 0.18 ≤ m) (m1 : m ≤ 0.3) : 0 ≤ ps_E m := by
  have d : 0 < 2 - 2.67 * m := by linarith
  have y : 1.2 ≤ 2.2 * (1 - 0.89 * m) / (2 - 2.67 * m) := by
    rw [le_div_iff₀ d]; linarith
  have ly : (0.1:ℝ) ≤ log (2.2 * (1 - 0.89 * m) / (2 - 2.67 * m)) := by
    refine le_trans ?_ (log_le_log (by norm_num) y)
    have := one_sub_inv_le_log_of_pos (show (0:ℝ) < 1.2 by norm_num)
    refine le_trans (by norm_num) this
  have f : 0.006 / (2 - 2.67 * m) ≤ 0.1 := by
    rw [div_le_iff₀ d]; linarith
  unfold ps_E
  exact mul_nonneg (by positivity) (by linarith)

lemma s15_w_G0 {q : ℝ} (q1 : q ≤ 0.3) : 0 ≤ ps_G (max 0.18 q) := by
  have h1 : (0.18:ℝ) ≤ max 0.18 q := le_max_left _ _
  have h2 : max 0.18 q ≤ 0.3 := max_le (by norm_num) q1
  have G := ps_G_mid (x := 0.18) (y := max 0.18 q) le_rfl h1 (by linarith)
  have E := s15_w_E0 (m := (0.18 + max 0.18 q) / 2) (by linarith) (by linarith)
  have := mul_nonneg (sub_nonneg.2 h1) E
  rw [s15_w_G18] at G
  linarith

lemma s15_w_Gmono {q1 q : ℝ} (a : 0.18 ≤ q1) (b : q1 ≤ q) (c : q ≤ 0.3) : ps_G (max 0.18 q1) ≤ ps_G (max 0.18 q) := by
  rw [max_eq_right a, max_eq_right (a.trans b)]
  have G := ps_G_mid a b (show q ≤ 0.5 by linarith)
  have E := s15_w_E0 (m := (q1 + q) / 2) (by linarith) (by linarith)
  have := mul_nonneg (sub_nonneg.2 b) E
  linarith

lemma s15_w_Lge {e S n0 H q η g Hu lu mu ℓ : ℝ} (e0 : 0 < e) (n00 : 0 ≤ n0) (S0 : 0 < S)
    (hg : g ≤ ps_G (max 0.18 q)) (hH : H ≤ Hu) (hl : log (max 0.25 q / 0.40) ≤ lu)
    (hm : log (1 - q / (2.2:ℝ) ^ e) ≤ mu) (h : ℓ ≤ 1.038 * 1.063 * S * exp (g - (Hu + n0 * lu + mu) / e + η)) :
    ℓ ≤ 1.038 * 1.063 * si_U e S n0 H q * exp η := by
  have x : g - (Hu + n0 * lu + mu) / e + η
      ≤ ps_G (max 0.18 q) - (H + n0 * log (max 0.25 q / 0.40) + log (1 - q / (2.2:ℝ) ^ e)) / e + η := by
    have m := mul_le_mul_of_nonneg_left hl n00
    have d : (H + n0 * log (max 0.25 q / 0.40) + log (1 - q / (2.2:ℝ) ^ e)) / e ≤ (Hu + n0 * lu + mu) / e :=
      div_le_div_of_nonneg_right (by linarith) e0.le
    linarith
  refine h.trans ((mul_le_mul_of_nonneg_left (exp_le_exp.2 x) (by positivity)).trans (le_of_eq ?_))
  unfold si_U
  rw [exp_add]
  ring

/-- the step in the height: `L(q) ≥ L(q₁) (1 + λ (q - q₁))` -/
lemma s15_w_step {e S n0 H q1 q lam Cu κ : ℝ} (e0 : 0 < e) (n00 : 0 ≤ n0) (S0 : 0 < S) (a : 0.18 ≤ q1) (b : q1 ≤ q)
    (c : q ≤ 0.3) (C1 : (1:ℝ) ≤ 2.2 ^ e) (C : (2.2:ℝ) ^ e ≤ Cu)
    (hκ : log (max 0.25 q / 0.40) - log (max 0.25 q1 / 0.40) ≤ κ * (q - q1))
    (hlam : lam ≤ (1 / (Cu - q1) - n0 * κ) / e) (l0 : 0 ≤ lam) :
    si_U e S n0 H q1 * (1 + lam * (q - q1)) ≤ si_U e S n0 H q := by
  set Cr := (2.2:ℝ) ^ e with hC
  have C0 : 0 < Cr := by linarith
  have u1 : 0 < 1 - q1 / Cr := by rw [sub_pos, div_lt_one C0]; linarith
  have u : 0 < 1 - q / Cr := by rw [sub_pos, div_lt_one C0]; linarith
  have Cq : 0 < Cr - q1 := by linarith
  have lg : (q - q1) / (Cu - q1) ≤ log (1 - q1 / Cr) - log (1 - q / Cr) := by
    have h1 := one_sub_inv_le_log_of_pos (div_pos u1 u)
    rw [log_div u1.ne' u.ne', inv_div] at h1
    have h2 : 1 - (1 - q / Cr) / (1 - q1 / Cr) = (q - q1) / (Cr - q1) := by
      have e1 : 1 - q / Cr = (Cr - q) / Cr := by rw [sub_div, div_self C0.ne']
      have e2 : 1 - q1 / Cr = (Cr - q1) / Cr := by rw [sub_div, div_self C0.ne']
      rw [e1, e2, div_div_div_cancel_right₀ C0.ne', eq_div_iff Cq.ne', sub_mul, div_mul_cancel₀ _ Cq.ne']
      ring
    rw [h2] at h1
    refine le_trans ?_ h1
    exact div_le_div_of_nonneg_left (by linarith) Cq (by linarith)
  have G := s15_w_Gmono a b c
  have x : ps_G (max 0.18 q1) - (H + n0 * log (max 0.25 q1 / 0.40) + log (1 - q1 / Cr)) / e + lam * (q - q1)
      ≤ ps_G (max 0.18 q) - (H + n0 * log (max 0.25 q / 0.40) + log (1 - q / Cr)) / e := by
    have m1 := mul_le_mul_of_nonneg_right hlam (sub_nonneg.2 b)
    have m2 := mul_le_mul_of_nonneg_left hκ n00
    have e3 : (1 / (Cu - q1) - n0 * κ) / e * (q - q1) = ((q - q1) / (Cu - q1) - n0 * (κ * (q - q1))) / e := by
      ring
    rw [e3] at m1
    have m3 : ((q - q1) / (Cu - q1) - n0 * (κ * (q - q1))) / e
        ≤ (H + n0 * log (max 0.25 q1 / 0.40) + log (1 - q1 / Cr)) / e
          - (H + n0 * log (max 0.25 q / 0.40) + log (1 - q / Cr)) / e := by
      rw [← sub_div]
      exact div_le_div_of_nonneg_right (by linarith) e0.le
    linarith
  have ex := exp_le_exp.2 x
  rw [exp_add] at ex
  have le1 : 1 + lam * (q - q1) ≤ exp (lam * (q - q1)) := by
    have := add_one_le_exp (lam * (q - q1)); linarith
  unfold si_U
  rw [← hC, mul_assoc]
  exact mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_left le1 (exp_pos _).le).trans ex) S0.le

/-- the rows with `q ≤ .20`: `q²/L(q)` is largest at `q₀`, up to `1.001` -/
lemma s15_w_low0 {e S n0 H q η q0 Hu lu mu ℓ Cl Cu : ℝ} (e0 : 0 < e) (n00 : 0 ≤ n0) (S0 : 0 < S) (l0 : 0 < ℓ)
    (qp : 0 < q) (q2 : q ≤ 0.20) (a : 0.18 ≤ q0) (a' : q0 ≤ 0.20)
    (C1 : (1:ℝ) ≤ Cl) (Cl' : Cl ≤ 2.2 ^ e) (C : (2.2:ℝ) ^ e ≤ Cu) (hH : H ≤ Hu)
    (hl : log (max 0.25 q / 0.40) ≤ lu) (hm : log (1 - q0 / (2.2:ℝ) ^ e) ≤ mu)
    (D1 : 1 / (e * (Cl - q0)) ≤ 2 / q0) (D2 : (0.20 - q0) * (2 / q0 - 1 / (e * (Cu - q0))) ≤ 0.0009)
    (h : ℓ ≤ 1.038 * 1.063 * S * exp (0 - (Hu + n0 * lu + mu) / e + η)) :
    ℓ * q ^ 2 ≤ 1.001 * q0 ^ 2 * (1.038 * 1.063 * si_U e S n0 H q * exp η) := by
  set Cr := (2.2:ℝ) ^ e with hC
  have C0 : 0 < Cr := by linarith
  have q00 : 0 < q0 := by linarith
  have Cq : 0 < Cr - q0 := by linarith
  have u0 : 0 < 1 - q0 / Cr := by rw [sub_pos, div_lt_one C0]; linarith
  have u : 0 < 1 - q / Cr := by rw [sub_pos, div_lt_one C0]; linarith
  set D := 1 / (e * (Cr - q0)) with hD
  -- `log (1 - q/C)` under its tangent at `q₀`
  have lg : log (1 - q / Cr) ≤ log (1 - q0 / Cr) - (q - q0) / (Cr - q0) := by
    have h1 := log_le_sub_one_of_pos (div_pos u u0)
    rw [log_div u.ne' u0.ne'] at h1
    have h2 : (1 - q / Cr) / (1 - q0 / Cr) - 1 = -((q - q0) / (Cr - q0)) := by
      have e1 : 1 - q / Cr = (Cr - q) / Cr := by rw [sub_div, div_self C0.ne']
      have e2 : 1 - q0 / Cr = (Cr - q0) / Cr := by rw [sub_div, div_self C0.ne']
      rw [e1, e2, div_div_div_cancel_right₀ C0.ne', div_sub_one Cq.ne', ← neg_div]
      congr 1
      ring
    linarith
  -- `q²` against the exponential
  have qq : q ^ 2 ≤ 1.001 * q0 ^ 2 * exp ((q - q0) * D) := by
    have Du : D ≤ 2 / q0 := le_trans (one_div_le_one_div_of_le (mul_pos e0 (by linarith))
      (mul_le_mul_of_nonneg_left (by linarith) e0.le)) D1
    have Dl : 1 / (e * (Cu - q0)) ≤ D := one_div_le_one_div_of_le (mul_pos e0 Cq)
      (mul_le_mul_of_nonneg_left (by linarith) e0.le)
    have l1 : (0.0009:ℝ) ≤ log 1.001 := by
      have := one_sub_inv_le_log_of_pos (show (0:ℝ) < 1.001 by norm_num)
      refine le_trans (by norm_num) this
    have tq : log q - log q0 ≤ (q - q0) / q0 := by
      have h1 := log_le_sub_one_of_pos (div_pos qp q00)
      rw [log_div qp.ne' q00.ne', div_sub_one q00.ne'] at h1
      exact h1
    have key : (q - q0) * (2 / q0 - D) ≤ 0.0009 := by
      rcases le_total q q0 with c | c
      · exact le_trans (mul_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)) (by norm_num)
      · exact le_trans (mul_le_mul (by linarith) (by linarith) (by linarith) (by linarith)) D2
    have e4 : (q - q0) * (2 / q0 - D) = 2 * ((q - q0) / q0) - (q - q0) * D := by ring
    have R0 : 0 < 1.001 * q0 ^ 2 * exp ((q - q0) * D) := by positivity
    rw [← log_le_log_iff (pow_pos qp 2) R0, log_mul (by positivity) (exp_pos _).ne',
      log_mul (by norm_num) (pow_pos q00 2).ne', log_exp, log_pow, log_pow]
    push_cast
    linarith
  -- `L` from below
  have x : 0 - (Hu + n0 * lu + mu) / e + η + (q - q0) * D
      ≤ ps_G (max 0.18 q) - (H + n0 * log (max 0.25 q / 0.40) + log (1 - q / Cr)) / e + η := by
    have G := s15_w_G0 (q := q) (by linarith)
    have m := mul_le_mul_of_nonneg_left hl n00
    have e3 : (q - q0) * D = ((q - q0) / (Cr - q0)) / e := by
      rw [hD]
      field_simp
    have d : (H + n0 * log (max 0.25 q / 0.40) + log (1 - q / Cr)) / e
        ≤ (Hu + n0 * lu + mu) / e - (q - q0) / (Cr - q0) / e := by
      rw [← sub_div]
      exact div_le_div_of_nonneg_right (by linarith) e0.le
    linarith
  have ex := exp_le_exp.2 x
  rw [exp_add] at ex
  have c0 : (0:ℝ) < 1.038 * 1.063 * S := by positivity
  have L : ℓ * exp ((q - q0) * D) ≤ 1.038 * 1.063 * si_U e S n0 H q * exp η := by
    refine (mul_le_mul_of_nonneg_right h (exp_pos _).le).trans ?_
    rw [mul_assoc]
    refine (mul_le_mul_of_nonneg_left ex c0.le).trans (le_of_eq ?_)
    unfold si_U
    rw [← hC, exp_add]
    ring
  have m1 := mul_le_mul_of_nonneg_left qq l0.le
  have m2 := mul_le_mul_of_nonneg_left L (show 0 ≤ 1.001 * q0 ^ 2 by positivity)
  nlinarith only [m1, m2]

lemma s15_w_l25 {q : ℝ} (_q0 : 0 < q) (q1 : q ≤ 0.25) : log (max 0.25 q / 0.40) ≤ -0.46999 := by
  rw [max_eq_left q1]
  exact si_lub' (by norm_num) (si_llb (by norm_num) (by norm_num))
lemma s15_w_l26 {q : ℝ} (a : 0.25 ≤ q) (q1 : q ≤ 0.26) : log (max 0.25 q / 0.40) ≤ -0.43077 := by
  rw [max_eq_right a]
  have h : log (0.26 / 0.40 : ℝ) ≤ -0.43077 := si_lub' (by norm_num) (si_llb (by norm_num) (by norm_num))
  exact (log_le_log (by apply div_pos <;> linarith) (div_le_div_of_nonneg_right q1 (by norm_num))).trans h

lemma s15_w_lg4 {x y c : ℝ} (e : x = 4 * y) (hy : 1 ≤ y) (h : log y ≤ c) : log x ≤ 1.3862943616 + c := by
  have l4 : log (4:ℝ) = 2 * log 2 := by
    rw [show (4:ℝ) = 2 ^ 2 by norm_num, log_pow]; norm_num
  rw [e, log_mul (by norm_num) (by linarith), l4]
  have := log_two_lt_d9
  linarith

lemma s15_w_HA1 : si_HA 0.1 ≤ 0.84753 := by
  have h : log (0.664 / 0.1 : ℝ) ≤ 1.3862943616 + 0.50682 :=
    s15_w_lg4 (y := 1.66) (by norm_num) (by norm_num) (si_lub (by norm_num) (by norm_num))
  unfold si_HA; linarith
lemma s15_w_HA2 : si_HA 0.125 ≤ 0.89369 := by
  have h : log (0.664 / 0.125 : ℝ) ≤ 1.3862943616 + 0.28368 :=
    s15_w_lg4 (y := 1.328) (by norm_num) (by norm_num) (si_lub (by norm_num) (by norm_num))
  unfold si_HA; linarith
lemma s15_w_HB : log (1.78 * 1.005 * 0.40 / 0.13 : ℝ) ≤ 1.3862943616 + 0.31924 :=
  s15_w_lg4 (y := 1.78 * 1.005 * 0.40 / 0.13 / 4) (by ring) (by norm_num) (si_lub (by norm_num) (by norm_num))
lemma s15_w_HB1 : si_HB 0.125 ≤ 0.93068 := by
  have h := s15_w_HB
  unfold si_HB; linarith
lemma s15_w_HB2 : si_HB 0.15 ≤ 0.94993 := by
  have h := s15_w_HB
  unfold si_HB; linarith

lemma s15_w_mu18_10821 : log (1 - 0.18 / 1.0821 : ℝ) ≤ -0.18192 :=
  si_lub' (by norm_num) (si_llb (by norm_num) (by norm_num))

lemma s15_w_mu20_10821 : log (1 - 0.20 / 1.0821 : ℝ) ≤ -0.20434 :=
  si_lub' (by norm_num) (si_llb (by norm_num) (by norm_num))

lemma s15_w_mu22_10821 : log (1 - 0.22 / 1.0821 : ℝ) ≤ -0.22727 :=
  si_lub' (by norm_num) (si_llb (by norm_num) (by norm_num))

lemma s15_w_mu24_10821 : log (1 - 0.24 / 1.0821 : ℝ) ≤ -0.25075 :=
  si_lub' (by norm_num) (si_llb (by norm_num) (by norm_num))

lemma s15_w_mu25_10821 : log (1 - 0.25 / 1.0821 : ℝ) ≤ -0.26269 :=
  si_lub' (by norm_num) (si_llb (by norm_num) (by norm_num))

lemma s15_w_mu26_10821 : log (1 - 0.26 / 1.0821 : ℝ) ≤ -0.27478 :=
  si_lub' (by norm_num) (si_llb (by norm_num) (by norm_num))

lemma s15_w_mu18_11036 : log (1 - 0.18 / 1.1036 : ℝ) ≤ -0.17804 :=
  si_lub' (by norm_num) (si_llb (by norm_num) (by norm_num))

lemma s15_w_mu20_11036 : log (1 - 0.20 / 1.1036 : ℝ) ≤ -0.19993 :=
  si_lub' (by norm_num) (si_llb (by norm_num) (by norm_num))

lemma s15_w_mu22_11036 : log (1 - 0.22 / 1.1036 : ℝ) ≤ -0.22231 :=
  si_lub' (by norm_num) (si_llb (by norm_num) (by norm_num))

lemma s15_w_mu24_11036 : log (1 - 0.24 / 1.1036 : ℝ) ≤ -0.24521 :=
  si_lub' (by norm_num) (si_llb (by norm_num) (by norm_num))

lemma s15_w_mu25_11036 : log (1 - 0.25 / 1.1036 : ℝ) ≤ -0.25686 :=
  si_lub' (by norm_num) (si_llb (by norm_num) (by norm_num))

lemma s15_w_mu26_11036 : log (1 - 0.26 / 1.1036 : ℝ) ≤ -0.26864 :=
  si_lub' (by norm_num) (si_llb (by norm_num) (by norm_num))

lemma s15_w_mu18_11257 : log (1 - 0.18 / 1.1257 : ℝ) ≤ -0.17422 :=
  si_lub' (by norm_num) (si_llb (by norm_num) (by norm_num))

lemma s15_w_mu20_11257 : log (1 - 0.20 / 1.1257 : ℝ) ≤ -0.1956 :=
  si_lub' (by norm_num) (si_llb (by norm_num) (by norm_num))

lemma s15_w_mu22_11257 : log (1 - 0.22 / 1.1257 : ℝ) ≤ -0.21744 :=
  si_lub' (by norm_num) (si_llb (by norm_num) (by norm_num))

lemma s15_w_mu24_11257 : log (1 - 0.24 / 1.1257 : ℝ) ≤ -0.23977 :=
  si_lub' (by norm_num) (si_llb (by norm_num) (by norm_num))

lemma s15_w_mu25_11257 : log (1 - 0.25 / 1.1257 : ℝ) ≤ -0.25112 :=
  si_lub' (by norm_num) (si_llb (by norm_num) (by norm_num))

lemma s15_w_mu26_11257 : log (1 - 0.26 / 1.1257 : ℝ) ≤ -0.26261 :=
  si_lub' (by norm_num) (si_llb (by norm_num) (by norm_num))

lemma s15_w_g20 : (0.00509:ℝ) ≤ ps_G (max 0.18 0.20) := by
  have h : (0.202623:ℝ) ≤ log (2.2 * (1 - 0.89 * 0.190) / (2 - 2.67 * 0.190)) := si_llb (by norm_num) (by norm_num)
  have E : (0.25524:ℝ) ≤ ps_E 0.190 := by
    unfold ps_E
    have := mul_le_mul_of_nonneg_left (sub_le_sub_right h (0.006 / (2 - 2.67 * 0.190)))
      (show (0:ℝ) ≤ 1.126 / (1.126 - 0.190) ^ 2 by positivity)
    refine le_trans (by norm_num) this
  have G := ps_G_mid (x := 0.18) (y := 0.20) le_rfl (by norm_num) (by norm_num)
  rw [s15_w_G18, sub_zero, show ((0.18:ℝ) + 0.20) / 2 = 0.190 by norm_num] at G
  rw [max_eq_right (by norm_num : (0.18:ℝ) ≤ 0.20)]
  have := mul_le_mul_of_nonneg_left E (show (0:ℝ) ≤ 0.20 - 0.18 by norm_num)
  refine le_trans (by norm_num) (this.trans G)

lemma s15_w_g22 : (0.0108:ℝ) ≤ ps_G (max 0.18 0.22) := by
  have h : (0.209903:ℝ) ≤ log (2.2 * (1 - 0.89 * 0.200) / (2 - 2.67 * 0.200)) := si_llb (by norm_num) (by norm_num)
  have E : (0.27025:ℝ) ≤ ps_E 0.200 := by
    unfold ps_E
    have := mul_le_mul_of_nonneg_left (sub_le_sub_right h (0.006 / (2 - 2.67 * 0.200)))
      (show (0:ℝ) ≤ 1.126 / (1.126 - 0.200) ^ 2 by positivity)
    refine le_trans (by norm_num) this
  have G := ps_G_mid (x := 0.18) (y := 0.22) le_rfl (by norm_num) (by norm_num)
  rw [s15_w_G18, sub_zero, show ((0.18:ℝ) + 0.22) / 2 = 0.200 by norm_num] at G
  rw [max_eq_right (by norm_num : (0.18:ℝ) ≤ 0.22)]
  have := mul_le_mul_of_nonneg_left E (show (0:ℝ) ≤ 0.22 - 0.18 by norm_num)
  refine le_trans (by norm_num) (this.trans G)

lemma s15_w_g24 : (0.01715:ℝ) ≤ ps_G (max 0.18 0.24) := by
  have h : (0.217398:ℝ) ≤ log (2.2 * (1 - 0.89 * 0.210) / (2 - 2.67 * 0.210)) := si_llb (by norm_num) (by norm_num)
  have E : (0.28614:ℝ) ≤ ps_E 0.210 := by
    unfold ps_E
    have := mul_le_mul_of_nonneg_left (sub_le_sub_right h (0.006 / (2 - 2.67 * 0.210)))
      (show (0:ℝ) ≤ 1.126 / (1.126 - 0.210) ^ 2 by positivity)
    refine le_trans (by norm_num) this
  have G := ps_G_mid (x := 0.18) (y := 0.24) le_rfl (by norm_num) (by norm_num)
  rw [s15_w_G18, sub_zero, show ((0.18:ℝ) + 0.24) / 2 = 0.210 by norm_num] at G
  rw [max_eq_right (by norm_num : (0.18:ℝ) ≤ 0.24)]
  have := mul_le_mul_of_nonneg_left E (show (0:ℝ) ≤ 0.24 - 0.18 by norm_num)
  refine le_trans (by norm_num) (this.trans G)

lemma s15_w_g25 : (0.0206:ℝ) ≤ ps_G (max 0.18 0.25) := by
  have h : (0.221229:ℝ) ≤ log (2.2 * (1 - 0.89 * 0.215) / (2 - 2.67 * 0.215)) := si_llb (by norm_num) (by norm_num)
  have E : (0.29443:ℝ) ≤ ps_E 0.215 := by
    unfold ps_E
    have := mul_le_mul_of_nonneg_left (sub_le_sub_right h (0.006 / (2 - 2.67 * 0.215)))
      (show (0:ℝ) ≤ 1.126 / (1.126 - 0.215) ^ 2 by positivity)
    refine le_trans (by norm_num) this
  have G := ps_G_mid (x := 0.18) (y := 0.25) le_rfl (by norm_num) (by norm_num)
  rw [s15_w_G18, sub_zero, show ((0.18:ℝ) + 0.25) / 2 = 0.215 by norm_num] at G
  rw [max_eq_right (by norm_num : (0.18:ℝ) ≤ 0.25)]
  have := mul_le_mul_of_nonneg_left E (show (0:ℝ) ≤ 0.25 - 0.18 by norm_num)
  refine le_trans (by norm_num) (this.trans G)

lemma s15_w_g26 : (0.02422:ℝ) ≤ ps_G (max 0.18 0.26) := by
  have h : (0.225117:ℝ) ≤ log (2.2 * (1 - 0.89 * 0.220) / (2 - 2.67 * 0.220)) := si_llb (by norm_num) (by norm_num)
  have E : (0.30297:ℝ) ≤ ps_E 0.220 := by
    unfold ps_E
    have := mul_le_mul_of_nonneg_left (sub_le_sub_right h (0.006 / (2 - 2.67 * 0.220)))
      (show (0:ℝ) ≤ 1.126 / (1.126 - 0.220) ^ 2 by positivity)
    refine le_trans (by norm_num) this
  have G := ps_G_mid (x := 0.18) (y := 0.26) le_rfl (by norm_num) (by norm_num)
  rw [s15_w_G18, sub_zero, show ((0.18:ℝ) + 0.26) / 2 = 0.220 by norm_num] at G
  rw [max_eq_right (by norm_num : (0.18:ℝ) ≤ 0.26)]
  have := mul_le_mul_of_nonneg_left E (show (0:ℝ) ≤ 0.26 - 0.18 by norm_num)
  refine le_trans (by norm_num) (this.trans G)

lemma s15_w_A1_q0 : (0.001096:ℝ) ≤ 1.038 * 1.063 * 0.447 * exp (0 - (0.84753 + 0.1 * (-0.46999) + (-0.18192)) / 0.1 + (0.045 + 0.0034 / 0.1)) := by
  have h : log ((0.001096:ℝ) * 2 ^ 9 / (1.038 * 1.063 * 0.447)) ≤ 0.12906 := si_lub (by norm_num) (by norm_num)
  exact s15_w_exp (by norm_num) (by norm_num) h (by norm_num)

lemma s15_w_A1_20 : (0.001379:ℝ) ≤ 1.038 * 1.063 * 0.447 * exp (0.00509 - (0.84753 + 0.1 * (-0.46999) + (-0.20434)) / 0.1 + (0.045 + 0.0034 / 0.1)) := by
  have h : log ((0.001379:ℝ) * 2 ^ 9 / (1.038 * 1.063 * 0.447)) ≤ 0.35875 := si_lub (by norm_num) (by norm_num)
  exact s15_w_exp (by norm_num) (by norm_num) h (by norm_num)

lemma s15_w_LA1_20 : (0.001379:ℝ) ≤ si_LA 0.1 0.20 := by
  have h := s15_w_Lge (e := 0.1) (S := 0.447) (n0 := 0.1) (H := si_HA 0.1) (q := 0.20) (η := 0.045 + 0.0034 / 0.1)
    (g := 0.00509) (Hu := 0.84753) (lu := -0.46999) (mu := -0.20434) (ℓ := 0.001379) (by norm_num) (by norm_num) (by norm_num)
    (s15_w_g20) s15_w_HA1 (s15_w_l25 (by norm_num) (by norm_num))
    (s15_w_mu (e := 0.1) (Cu := 1.0821) s15_w_C1.2 (by norm_num) (by norm_num) (by norm_num) (s15_w_mu20_10821))
    s15_w_A1_20
  rw [si_LA, si_UA]
  exact h

lemma s15_w_A1_22 : (0.001744:ℝ) ≤ 1.038 * 1.063 * 0.447 * exp (0.0108 - (0.84753 + 0.1 * (-0.46999) + (-0.22727)) / 0.1 + (0.045 + 0.0034 / 0.1)) := by
  have h : log ((0.001744:ℝ) * 2 ^ 9 / (1.038 * 1.063 * 0.447)) ≤ 0.59357 := si_lub (by norm_num) (by norm_num)
  exact s15_w_exp (by norm_num) (by norm_num) h (by norm_num)

lemma s15_w_LA1_22 : (0.001744:ℝ) ≤ si_LA 0.1 0.22 := by
  have h := s15_w_Lge (e := 0.1) (S := 0.447) (n0 := 0.1) (H := si_HA 0.1) (q := 0.22) (η := 0.045 + 0.0034 / 0.1)
    (g := 0.0108) (Hu := 0.84753) (lu := -0.46999) (mu := -0.22727) (ℓ := 0.001744) (by norm_num) (by norm_num) (by norm_num)
    (s15_w_g22) s15_w_HA1 (s15_w_l25 (by norm_num) (by norm_num))
    (s15_w_mu (e := 0.1) (Cu := 1.0821) s15_w_C1.2 (by norm_num) (by norm_num) (by norm_num) (s15_w_mu22_10821))
    s15_w_A1_22
  rw [si_LA, si_UA]
  exact h

lemma s15_w_A1_24 : (0.00222:ℝ) ≤ 1.038 * 1.063 * 0.447 * exp (0.01715 - (0.84753 + 0.1 * (-0.46999) + (-0.25075)) / 0.1 + (0.045 + 0.0034 / 0.1)) := by
  have h : log ((0.00222:ℝ) * 2 ^ 8 / (1.038 * 1.063 * 0.447)) ≤ 0.14175 := si_lub (by norm_num) (by norm_num)
  exact s15_w_exp (by norm_num) (by norm_num) h (by norm_num)

lemma s15_w_LA1_24 : (0.00222:ℝ) ≤ si_LA 0.1 0.24 := by
  have h := s15_w_Lge (e := 0.1) (S := 0.447) (n0 := 0.1) (H := si_HA 0.1) (q := 0.24) (η := 0.045 + 0.0034 / 0.1)
    (g := 0.01715) (Hu := 0.84753) (lu := -0.46999) (mu := -0.25075) (ℓ := 0.00222) (by norm_num) (by norm_num) (by norm_num)
    (s15_w_g24) s15_w_HA1 (s15_w_l25 (by norm_num) (by norm_num))
    (s15_w_mu (e := 0.1) (Cu := 1.0821) s15_w_C1.2 (by norm_num) (by norm_num) (by norm_num) (s15_w_mu24_10821))
    s15_w_A1_24
  rw [si_LA, si_UA]
  exact h

lemma s15_w_A1_25 : (0.00251:ℝ) ≤ 1.038 * 1.063 * 0.447 * exp (0.0206 - (0.84753 + 0.1 * (-0.46999) + (-0.26269)) / 0.1 + (0.045 + 0.0034 / 0.1)) := by
  have h : log ((0.00251:ℝ) * 2 ^ 8 / (1.038 * 1.063 * 0.447)) ≤ 0.26453 := si_lub (by norm_num) (by norm_num)
  exact s15_w_exp (by norm_num) (by norm_num) h (by norm_num)

lemma s15_w_LA1_25 : (0.00251:ℝ) ≤ si_LA 0.1 0.25 := by
  have h := s15_w_Lge (e := 0.1) (S := 0.447) (n0 := 0.1) (H := si_HA 0.1) (q := 0.25) (η := 0.045 + 0.0034 / 0.1)
    (g := 0.0206) (Hu := 0.84753) (lu := -0.46999) (mu := -0.26269) (ℓ := 0.00251) (by norm_num) (by norm_num) (by norm_num)
    (s15_w_g25) s15_w_HA1 (s15_w_l25 (by norm_num) (by norm_num))
    (s15_w_mu (e := 0.1) (Cu := 1.0821) s15_w_C1.2 (by norm_num) (by norm_num) (by norm_num) (s15_w_mu25_10821))
    s15_w_A1_25
  rw [si_LA, si_UA]
  exact h

lemma s15_w_A1_26 : (0.002733:ℝ) ≤ 1.038 * 1.063 * 0.447 * exp (0.02422 - (0.84753 + 0.1 * (-0.43077) + (-0.27478)) / 0.1 + (0.045 + 0.0034 / 0.1)) := by
  have h : log ((0.002733:ℝ) * 2 ^ 8 / (1.038 * 1.063 * 0.447)) ≤ 0.34964 := si_lub (by norm_num) (by norm_num)
  exact s15_w_exp (by norm_num) (by norm_num) h (by norm_num)

lemma s15_w_LA1_26 : (0.002733:ℝ) ≤ si_LA 0.1 0.26 := by
  have h := s15_w_Lge (e := 0.1) (S := 0.447) (n0 := 0.1) (H := si_HA 0.1) (q := 0.26) (η := 0.045 + 0.0034 / 0.1)
    (g := 0.02422) (Hu := 0.84753) (lu := -0.43077) (mu := -0.27478) (ℓ := 0.002733) (by norm_num) (by norm_num) (by norm_num)
    (s15_w_g26) s15_w_HA1 (s15_w_l26 (by norm_num) (by norm_num))
    (s15_w_mu (e := 0.1) (Cu := 1.0821) s15_w_C1.2 (by norm_num) (by norm_num) (by norm_num) (s15_w_mu26_10821))
    s15_w_A1_26
  rw [si_LA, si_UA]
  exact h

lemma s15_w_A2_q0 : (0.003291:ℝ) ≤ 1.038 * 1.063 * 0.447 * exp (0 - (0.89369 + 0.125 * (-0.46999) + (-0.19993)) / 0.125 + (0.045 + 0.0034 / 0.125)) := by
  have h : log ((0.003291:ℝ) * 2 ^ 8 / (1.038 * 1.063 * 0.447)) ≤ 0.53543 := si_lub (by norm_num) (by norm_num)
  exact s15_w_exp (by norm_num) (by norm_num) h (by norm_num)

lemma s15_w_A2_20 : (0.003307:ℝ) ≤ 1.038 * 1.063 * 0.447 * exp (0.00509 - (0.89369 + 0.125 * (-0.46999) + (-0.19993)) / 0.125 + (0.045 + 0.0034 / 0.125)) := by
  have h : log ((0.003307:ℝ) * 2 ^ 8 / (1.038 * 1.063 * 0.447)) ≤ 0.54028 := si_lub (by norm_num) (by norm_num)
  exact s15_w_exp (by norm_num) (by norm_num) h (by norm_num)

lemma s15_w_LA2_20 : (0.003307:ℝ) ≤ si_LA 0.125 0.20 := by
  have h := s15_w_Lge (e := 0.125) (S := 0.447) (n0 := 0.125) (H := si_HA 0.125) (q := 0.20) (η := 0.045 + 0.0034 / 0.125)
    (g := 0.00509) (Hu := 0.89369) (lu := -0.46999) (mu := -0.19993) (ℓ := 0.003307) (by norm_num) (by norm_num) (by norm_num)
    (s15_w_g20) s15_w_HA2 (s15_w_l25 (by norm_num) (by norm_num))
    (s15_w_mu (e := 0.125) (Cu := 1.1036) s15_w_C2.2 (by norm_num) (by norm_num) (by norm_num) (s15_w_mu20_11036))
    s15_w_A2_20
  rw [si_LA, si_UA]
  exact h

lemma s15_w_A2_22 : (0.003978:ℝ) ≤ 1.038 * 1.063 * 0.447 * exp (0.0108 - (0.89369 + 0.125 * (-0.46999) + (-0.22231)) / 0.125 + (0.045 + 0.0034 / 0.125)) := by
  have h : log ((0.003978:ℝ) * 2 ^ 7 / (1.038 * 1.063 * 0.447)) ≤ 0.03187 := si_lub (by norm_num) (by norm_num)
  exact s15_w_exp (by norm_num) (by norm_num) h (by norm_num)

lemma s15_w_LA2_22 : (0.003978:ℝ) ≤ si_LA 0.125 0.22 := by
  have h := s15_w_Lge (e := 0.125) (S := 0.447) (n0 := 0.125) (H := si_HA 0.125) (q := 0.22) (η := 0.045 + 0.0034 / 0.125)
    (g := 0.0108) (Hu := 0.89369) (lu := -0.46999) (mu := -0.22231) (ℓ := 0.003978) (by norm_num) (by norm_num) (by norm_num)
    (s15_w_g22) s15_w_HA2 (s15_w_l25 (by norm_num) (by norm_num))
    (s15_w_mu (e := 0.125) (Cu := 1.1036) s15_w_C2.2 (by norm_num) (by norm_num) (by norm_num) (s15_w_mu22_11036))
    s15_w_A2_22
  rw [si_LA, si_UA]
  exact h

lemma s15_w_A2_24 : (0.004809:ℝ) ≤ 1.038 * 1.063 * 0.447 * exp (0.01715 - (0.89369 + 0.125 * (-0.46999) + (-0.24521)) / 0.125 + (0.045 + 0.0034 / 0.125)) := by
  have h : log ((0.004809:ℝ) * 2 ^ 7 / (1.038 * 1.063 * 0.447)) ≤ 0.22158 := si_lub (by norm_num) (by norm_num)
  exact s15_w_exp (by norm_num) (by norm_num) h (by norm_num)

lemma s15_w_LA2_24 : (0.004809:ℝ) ≤ si_LA 0.125 0.24 := by
  have h := s15_w_Lge (e := 0.125) (S := 0.447) (n0 := 0.125) (H := si_HA 0.125) (q := 0.24) (η := 0.045 + 0.0034 / 0.125)
    (g := 0.01715) (Hu := 0.89369) (lu := -0.46999) (mu := -0.24521) (ℓ := 0.004809) (by norm_num) (by norm_num) (by norm_num)
    (s15_w_g24) s15_w_HA2 (s15_w_l25 (by norm_num) (by norm_num))
    (s15_w_mu (e := 0.125) (Cu := 1.1036) s15_w_C2.2 (by norm_num) (by norm_num) (by norm_num) (s15_w_mu24_11036))
    s15_w_A2_24
  rw [si_LA, si_UA]
  exact h

lemma s15_w_A2_25 : (0.005297:ℝ) ≤ 1.038 * 1.063 * 0.447 * exp (0.0206 - (0.89369 + 0.125 * (-0.46999) + (-0.25686)) / 0.125 + (0.045 + 0.0034 / 0.125)) := by
  have h : log ((0.005297:ℝ) * 2 ^ 7 / (1.038 * 1.063 * 0.447)) ≤ 0.31824 := si_lub (by norm_num) (by norm_num)
  exact s15_w_exp (by norm_num) (by norm_num) h (by norm_num)

lemma s15_w_LA2_25 : (0.005297:ℝ) ≤ si_LA 0.125 0.25 := by
  have h := s15_w_Lge (e := 0.125) (S := 0.447) (n0 := 0.125) (H := si_HA 0.125) (q := 0.25) (η := 0.045 + 0.0034 / 0.125)
    (g := 0.0206) (Hu := 0.89369) (lu := -0.46999) (mu := -0.25686) (ℓ := 0.005297) (by norm_num) (by norm_num) (by norm_num)
    (s15_w_g25) s15_w_HA2 (s15_w_l25 (by norm_num) (by norm_num))
    (s15_w_mu (e := 0.125) (Cu := 1.1036) s15_w_C2.2 (by norm_num) (by norm_num) (by norm_num) (s15_w_mu25_11036))
    s15_w_A2_25
  rw [si_LA, si_UA]
  exact h

lemma s15_w_A2_26 : (0.005617:ℝ) ≤ 1.038 * 1.063 * 0.447 * exp (0.02422 - (0.89369 + 0.125 * (-0.43077) + (-0.26864)) / 0.125 + (0.045 + 0.0034 / 0.125)) := by
  have h : log ((0.005617:ℝ) * 2 ^ 7 / (1.038 * 1.063 * 0.447)) ≤ 0.37689 := si_lub (by norm_num) (by norm_num)
  exact s15_w_exp (by norm_num) (by norm_num) h (by norm_num)

lemma s15_w_LA2_26 : (0.005617:ℝ) ≤ si_LA 0.125 0.26 := by
  have h := s15_w_Lge (e := 0.125) (S := 0.447) (n0 := 0.125) (H := si_HA 0.125) (q := 0.26) (η := 0.045 + 0.0034 / 0.125)
    (g := 0.02422) (Hu := 0.89369) (lu := -0.43077) (mu := -0.26864) (ℓ := 0.005617) (by norm_num) (by norm_num) (by norm_num)
    (s15_w_g26) s15_w_HA2 (s15_w_l26 (by norm_num) (by norm_num))
    (s15_w_mu (e := 0.125) (Cu := 1.1036) s15_w_C2.2 (by norm_num) (by norm_num) (by norm_num) (s15_w_mu26_11036))
    s15_w_A2_26
  rw [si_LA, si_UA]
  exact h

lemma s15_w_B1_q0 : (0.002668:ℝ) ≤ 1.038 * 1.063 * 0.463 * exp (0 - (0.93068 + 0.13 * (-0.46999) + (-0.19993)) / 0.125 + ((0.00754 + 0.0055 + 0.04 * (0.125 - 0.125)) / 0.125)) := by
  have h : log ((0.002668:ℝ) * 2 ^ 8 / (1.038 * 1.063 * 0.463)) ≤ 0.2904 := si_lub (by norm_num) (by norm_num)
  exact s15_w_exp (by norm_num) (by norm_num) h (by norm_num)

lemma s15_w_B1_20 : (0.002681:ℝ) ≤ 1.038 * 1.063 * 0.463 * exp (0.00509 - (0.93068 + 0.13 * (-0.46999) + (-0.19993)) / 0.125 + ((0.00754 + 0.0055 + 0.04 * (0.125 - 0.125)) / 0.125)) := by
  have h : log ((0.002681:ℝ) * 2 ^ 8 / (1.038 * 1.063 * 0.463)) ≤ 0.29526 := si_lub (by norm_num) (by norm_num)
  exact s15_w_exp (by norm_num) (by norm_num) h (by norm_num)

lemma s15_w_LB1_20 : (0.002681:ℝ) ≤ si_LB 0.125 0.20 := by
  have h := s15_w_Lge (e := 0.125) (S := 0.463) (n0 := 0.13) (H := si_HB 0.125) (q := 0.20) (η := (0.00754 + 0.0055 + 0.04 * (0.125 - 0.125)) / 0.125)
    (g := 0.00509) (Hu := 0.93068) (lu := -0.46999) (mu := -0.19993) (ℓ := 0.002681) (by norm_num) (by norm_num) (by norm_num)
    (s15_w_g20) s15_w_HB1 (s15_w_l25 (by norm_num) (by norm_num))
    (s15_w_mu (e := 0.125) (Cu := 1.1036) s15_w_C2.2 (by norm_num) (by norm_num) (by norm_num) (s15_w_mu20_11036))
    s15_w_B1_20
  rw [si_LB, si_UB]
  exact h

lemma s15_w_B1_22 : (0.003225:ℝ) ≤ 1.038 * 1.063 * 0.463 * exp (0.0108 - (0.93068 + 0.13 * (-0.46999) + (-0.22231)) / 0.125 + ((0.00754 + 0.0055 + 0.04 * (0.125 - 0.125)) / 0.125)) := by
  have h : log ((0.003225:ℝ) * 2 ^ 8 / (1.038 * 1.063 * 0.463)) ≤ 0.48001 := si_lub (by norm_num) (by norm_num)
  exact s15_w_exp (by norm_num) (by norm_num) h (by norm_num)

lemma s15_w_LB1_22 : (0.003225:ℝ) ≤ si_LB 0.125 0.22 := by
  have h := s15_w_Lge (e := 0.125) (S := 0.463) (n0 := 0.13) (H := si_HB 0.125) (q := 0.22) (η := (0.00754 + 0.0055 + 0.04 * (0.125 - 0.125)) / 0.125)
    (g := 0.0108) (Hu := 0.93068) (lu := -0.46999) (mu := -0.22231) (ℓ := 0.003225) (by norm_num) (by norm_num) (by norm_num)
    (s15_w_g22) s15_w_HB1 (s15_w_l25 (by norm_num) (by norm_num))
    (s15_w_mu (e := 0.125) (Cu := 1.1036) s15_w_C2.2 (by norm_num) (by norm_num) (by norm_num) (s15_w_mu22_11036))
    s15_w_B1_22
  rw [si_LB, si_UB]
  exact h

lemma s15_w_B1_24 : (0.003899:ℝ) ≤ 1.038 * 1.063 * 0.463 * exp (0.01715 - (0.93068 + 0.13 * (-0.46999) + (-0.24521)) / 0.125 + ((0.00754 + 0.0055 + 0.04 * (0.125 - 0.125)) / 0.125)) := by
  have h : log ((0.003899:ℝ) * 2 ^ 8 / (1.038 * 1.063 * 0.463)) ≤ 0.66979 := si_lub (by norm_num) (by norm_num)
  exact s15_w_exp (by norm_num) (by norm_num) h (by norm_num)

lemma s15_w_LB1_24 : (0.003899:ℝ) ≤ si_LB 0.125 0.24 := by
  have h := s15_w_Lge (e := 0.125) (S := 0.463) (n0 := 0.13) (H := si_HB 0.125) (q := 0.24) (η := (0.00754 + 0.0055 + 0.04 * (0.125 - 0.125)) / 0.125)
    (g := 0.01715) (Hu := 0.93068) (lu := -0.46999) (mu := -0.24521) (ℓ := 0.003899) (by norm_num) (by norm_num) (by norm_num)
    (s15_w_g24) s15_w_HB1 (s15_w_l25 (by norm_num) (by norm_num))
    (s15_w_mu (e := 0.125) (Cu := 1.1036) s15_w_C2.2 (by norm_num) (by norm_num) (by norm_num) (s15_w_mu24_11036))
    s15_w_B1_24
  rw [si_LB, si_UB]
  exact h

lemma s15_w_B1_25 : (0.004294:ℝ) ≤ 1.038 * 1.063 * 0.463 * exp (0.0206 - (0.93068 + 0.13 * (-0.46999) + (-0.25686)) / 0.125 + ((0.00754 + 0.0055 + 0.04 * (0.125 - 0.125)) / 0.125)) := by
  have h : log ((0.004294:ℝ) * 2 ^ 7 / (1.038 * 1.063 * 0.463)) ≤ 0.07315 := si_lub (by norm_num) (by norm_num)
  exact s15_w_exp (by norm_num) (by norm_num) h (by norm_num)

lemma s15_w_LB1_25 : (0.004294:ℝ) ≤ si_LB 0.125 0.25 := by
  have h := s15_w_Lge (e := 0.125) (S := 0.463) (n0 := 0.13) (H := si_HB 0.125) (q := 0.25) (η := (0.00754 + 0.0055 + 0.04 * (0.125 - 0.125)) / 0.125)
    (g := 0.0206) (Hu := 0.93068) (lu := -0.46999) (mu := -0.25686) (ℓ := 0.004294) (by norm_num) (by norm_num) (by norm_num)
    (s15_w_g25) s15_w_HB1 (s15_w_l25 (by norm_num) (by norm_num))
    (s15_w_mu (e := 0.125) (Cu := 1.1036) s15_w_C2.2 (by norm_num) (by norm_num) (by norm_num) (s15_w_mu25_11036))
    s15_w_B1_25
  rw [si_LB, si_UB]
  exact h

lemma s15_w_B1_26 : (0.004546:ℝ) ≤ 1.038 * 1.063 * 0.463 * exp (0.02422 - (0.93068 + 0.13 * (-0.43077) + (-0.26864)) / 0.125 + ((0.00754 + 0.0055 + 0.04 * (0.125 - 0.125)) / 0.125)) := by
  have h : log ((0.004546:ℝ) * 2 ^ 7 / (1.038 * 1.063 * 0.463)) ≤ 0.13018 := si_lub (by norm_num) (by norm_num)
  exact s15_w_exp (by norm_num) (by norm_num) h (by norm_num)

lemma s15_w_LB1_26 : (0.004546:ℝ) ≤ si_LB 0.125 0.26 := by
  have h := s15_w_Lge (e := 0.125) (S := 0.463) (n0 := 0.13) (H := si_HB 0.125) (q := 0.26) (η := (0.00754 + 0.0055 + 0.04 * (0.125 - 0.125)) / 0.125)
    (g := 0.02422) (Hu := 0.93068) (lu := -0.43077) (mu := -0.26864) (ℓ := 0.004546) (by norm_num) (by norm_num) (by norm_num)
    (s15_w_g26) s15_w_HB1 (s15_w_l26 (by norm_num) (by norm_num))
    (s15_w_mu (e := 0.125) (Cu := 1.1036) s15_w_C2.2 (by norm_num) (by norm_num) (by norm_num) (s15_w_mu26_11036))
    s15_w_B1_26
  rw [si_LB, si_UB]
  exact h

lemma s15_w_B2_q0 : (0.005508:ℝ) ≤ 1.038 * 1.063 * 0.463 * exp (0 - (0.94993 + 0.13 * (-0.46999) + (-0.1956)) / 0.15 + ((0.00754 + 0.0055 + 0.04 * (0.15 - 0.125)) / 0.15)) := by
  have h : log ((0.005508:ℝ) * 2 ^ 7 / (1.038 * 1.063 * 0.463)) ≤ 0.32213 := si_lub (by norm_num) (by norm_num)
  exact s15_w_exp (by norm_num) (by norm_num) h (by norm_num)

lemma s15_w_B2_20 : (0.005536:ℝ) ≤ 1.038 * 1.063 * 0.463 * exp (0.00509 - (0.94993 + 0.13 * (-0.46999) + (-0.1956)) / 0.15 + ((0.00754 + 0.0055 + 0.04 * (0.15 - 0.125)) / 0.15)) := by
  have h : log ((0.005536:ℝ) * 2 ^ 7 / (1.038 * 1.063 * 0.463)) ≤ 0.3272 := si_lub (by norm_num) (by norm_num)
  exact s15_w_exp (by norm_num) (by norm_num) h (by norm_num)

lemma s15_w_LB2_20 : (0.005536:ℝ) ≤ si_LB 0.15 0.20 := by
  have h := s15_w_Lge (e := 0.15) (S := 0.463) (n0 := 0.13) (H := si_HB 0.15) (q := 0.20) (η := (0.00754 + 0.0055 + 0.04 * (0.15 - 0.125)) / 0.15)
    (g := 0.00509) (Hu := 0.94993) (lu := -0.46999) (mu := -0.1956) (ℓ := 0.005536) (by norm_num) (by norm_num) (by norm_num)
    (s15_w_g20) s15_w_HB2 (s15_w_l25 (by norm_num) (by norm_num))
    (s15_w_mu (e := 0.15) (Cu := 1.1257) s15_w_C3.2 (by norm_num) (by norm_num) (by norm_num) (s15_w_mu20_11257))
    s15_w_B2_20
  rw [si_LB, si_UB]
  exact h

lemma s15_w_B2_22 : (0.00644:ℝ) ≤ 1.038 * 1.063 * 0.463 * exp (0.0108 - (0.94993 + 0.13 * (-0.46999) + (-0.21744)) / 0.15 + ((0.00754 + 0.0055 + 0.04 * (0.15 - 0.125)) / 0.15)) := by
  have h : log ((0.00644:ℝ) * 2 ^ 7 / (1.038 * 1.063 * 0.463)) ≤ 0.47846 := si_lub (by norm_num) (by norm_num)
  exact s15_w_exp (by norm_num) (by norm_num) h (by norm_num)

lemma s15_w_LB2_22 : (0.00644:ℝ) ≤ si_LB 0.15 0.22 := by
  have h := s15_w_Lge (e := 0.15) (S := 0.463) (n0 := 0.13) (H := si_HB 0.15) (q := 0.22) (η := (0.00754 + 0.0055 + 0.04 * (0.15 - 0.125)) / 0.15)
    (g := 0.0108) (Hu := 0.94993) (lu := -0.46999) (mu := -0.21744) (ℓ := 0.00644) (by norm_num) (by norm_num) (by norm_num)
    (s15_w_g22) s15_w_HB2 (s15_w_l25 (by norm_num) (by norm_num))
    (s15_w_mu (e := 0.15) (Cu := 1.1257) s15_w_C3.2 (by norm_num) (by norm_num) (by norm_num) (s15_w_mu22_11257))
    s15_w_B2_22
  rw [si_LB, si_UB]
  exact h

lemma s15_w_B2_24 : (0.007522:ℝ) ≤ 1.038 * 1.063 * 0.463 * exp (0.01715 - (0.94993 + 0.13 * (-0.46999) + (-0.23977)) / 0.15 + ((0.00754 + 0.0055 + 0.04 * (0.15 - 0.125)) / 0.15)) := by
  have h : log ((0.007522:ℝ) * 2 ^ 7 / (1.038 * 1.063 * 0.463)) ≤ 0.63376 := si_lub (by norm_num) (by norm_num)
  exact s15_w_exp (by norm_num) (by norm_num) h (by norm_num)

lemma s15_w_LB2_24 : (0.007522:ℝ) ≤ si_LB 0.15 0.24 := by
  have h := s15_w_Lge (e := 0.15) (S := 0.463) (n0 := 0.13) (H := si_HB 0.15) (q := 0.24) (η := (0.00754 + 0.0055 + 0.04 * (0.15 - 0.125)) / 0.15)
    (g := 0.01715) (Hu := 0.94993) (lu := -0.46999) (mu := -0.23977) (ℓ := 0.007522) (by norm_num) (by norm_num) (by norm_num)
    (s15_w_g24) s15_w_HB2 (s15_w_l25 (by norm_num) (by norm_num))
    (s15_w_mu (e := 0.15) (Cu := 1.1257) s15_w_C3.2 (by norm_num) (by norm_num) (by norm_num) (s15_w_mu24_11257))
    s15_w_B2_24
  rw [si_LB, si_UB]
  exact h

lemma s15_w_B2_25 : (0.008141:ℝ) ≤ 1.038 * 1.063 * 0.463 * exp (0.0206 - (0.94993 + 0.13 * (-0.46999) + (-0.25112)) / 0.15 + ((0.00754 + 0.0055 + 0.04 * (0.15 - 0.125)) / 0.15)) := by
  have h : log ((0.008141:ℝ) * 2 ^ 6 / (1.038 * 1.063 * 0.463)) ≤ 0.01969 := si_lub (by norm_num) (by norm_num)
  exact s15_w_exp (by norm_num) (by norm_num) h (by norm_num)

lemma s15_w_LB2_25 : (0.008141:ℝ) ≤ si_LB 0.15 0.25 := by
  have h := s15_w_Lge (e := 0.15) (S := 0.463) (n0 := 0.13) (H := si_HB 0.15) (q := 0.25) (η := (0.00754 + 0.0055 + 0.04 * (0.15 - 0.125)) / 0.15)
    (g := 0.0206) (Hu := 0.94993) (lu := -0.46999) (mu := -0.25112) (ℓ := 0.008141) (by norm_num) (by norm_num) (by norm_num)
    (s15_w_g25) s15_w_HB2 (s15_w_l25 (by norm_num) (by norm_num))
    (s15_w_mu (e := 0.15) (Cu := 1.1257) s15_w_C3.2 (by norm_num) (by norm_num) (by norm_num) (s15_w_mu25_11257))
    s15_w_B2_25
  rw [si_LB, si_UB]
  exact h

lemma s15_w_B2_26 : (0.008526:ℝ) ≤ 1.038 * 1.063 * 0.463 * exp (0.02422 - (0.94993 + 0.13 * (-0.43077) + (-0.26261)) / 0.15 + ((0.00754 + 0.0055 + 0.04 * (0.15 - 0.125)) / 0.15)) := by
  have h : log ((0.008526:ℝ) * 2 ^ 6 / (1.038 * 1.063 * 0.463)) ≤ 0.0659 := si_lub (by norm_num) (by norm_num)
  exact s15_w_exp (by norm_num) (by norm_num) h (by norm_num)

lemma s15_w_LB2_26 : (0.008526:ℝ) ≤ si_LB 0.15 0.26 := by
  have h := s15_w_Lge (e := 0.15) (S := 0.463) (n0 := 0.13) (H := si_HB 0.15) (q := 0.26) (η := (0.00754 + 0.0055 + 0.04 * (0.15 - 0.125)) / 0.15)
    (g := 0.02422) (Hu := 0.94993) (lu := -0.43077) (mu := -0.26261) (ℓ := 0.008526) (by norm_num) (by norm_num) (by norm_num)
    (s15_w_g26) s15_w_HB2 (s15_w_l26 (by norm_num) (by norm_num))
    (s15_w_mu (e := 0.15) (Cu := 1.1257) s15_w_C3.2 (by norm_num) (by norm_num) (by norm_num) (s15_w_mu26_11257))
    s15_w_B2_26
  rw [si_LB, si_UB]
  exact h
lemma s15_w_PA1_low {q : ℝ} (qp : 0 < q) (q1 : q ≤ 0.20) :
    (0.1:ℝ) ^ 2 * q ^ 2 * (1.04 - 2 * q) * (1 - (0.9949 - 2.986 * q + 1.17 * q ^ 2))
      < 0.371 * (0.9949 - 2.986 * q + 1.17 * q ^ 2) * si_LA 0.1 q * (1.04 - q) := by
  have low : (0.001096:ℝ) * q ^ 2 ≤ 1.001 * 0.18 ^ 2 * si_LA 0.1 q := by
    have h := s15_w_low0 (e := 0.1) (S := 0.447) (n0 := 0.1) (H := si_HA 0.1) (q := q) (η := 0.045 + 0.0034 / 0.1) (q0 := 0.18)
      (Hu := 0.84753) (lu := -0.46999) (ℓ := 0.001096) (Cl := 1.08) (Cu := 1.0821) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) qp q1 (by norm_num) (by norm_num) (by norm_num) s15_w_C1.1 s15_w_C1.2 s15_w_HA1
      (s15_w_l25 qp (by linarith))
      (s15_w_mu (e := 0.1) (Cu := 1.0821) s15_w_C1.2 (by norm_num) (by norm_num) (by norm_num) s15_w_mu18_10821)
      (by norm_num) (by norm_num) s15_w_A1_q0
    rw [si_LA, si_UA]
    exact h
  have d : 0 ≤ 0.20 - q := by linarith
  have poly : (0.1:ℝ) ^ 2 * (1.04 - 2 * q) * (1 - (0.9949 - 2.986 * q + 1.17 * q ^ 2)) * (1.001 * 0.18 ^ 2)
      < 0.371 * (0.9949 - 2.986 * q + 1.17 * q ^ 2) * 0.001096 * (1.04 - q) := by
    nlinarith only [qp, d, pow_pos qp 3, mul_nonneg (pow_nonneg qp.le 2) d, mul_nonneg qp.le (pow_nonneg d 2),
      pow_nonneg d 3]
  have F0 : 0 ≤ 0.371 * (0.9949 - 2.986 * q + 1.17 * q ^ 2) * (1.04 - q) := by
    have : 0 ≤ 0.9949 - 2.986 * q + 1.17 * q ^ 2 := by
      have := sq_nonneg q
      linarith
    exact mul_nonneg (mul_nonneg (by norm_num) this) (by linarith)
  have m1 := mul_lt_mul_of_pos_right poly (pow_pos qp 2)
  have m2 := mul_le_mul_of_nonneg_left low F0
  have c : (0:ℝ) < 1.001 * 0.18 ^ 2 := by norm_num
  refine lt_of_mul_lt_mul_right ?_ c.le
  nlinarith only [m1, m2]

lemma s15_w_PA1_20 {q : ℝ} (a : 0.20 ≤ q) (c : q ≤ 0.22) :
    (0.1:ℝ) ^ 2 * q ^ 2 * (0.976 - 2 * q) * (1 - (0.9949 - 2.986 * q + 1.49 * q ^ 2))
      < (0.371 + 0.1 * q) * (0.9949 - 2.986 * q + 1.49 * q ^ 2) * si_LA 0.1 q * (0.976 - q) := by
  have low : (0.001379:ℝ) * (1 + 11.336 * (q - 0.20)) ≤ si_LA 0.1 q := by
    have step := s15_w_step (e := 0.1) (S := 0.447) (n0 := 0.1) (H := si_HA 0.1) (q1 := 0.20) (q := q) (lam := 11.336)
      (Cu := 1.0821) (κ := 0) (by norm_num) (by norm_num) (by norm_num) (by norm_num) a (by linarith)
      (one_le_rpow (by norm_num) (by norm_num)) s15_w_C1.2 (show log (max 0.25 q / 0.40) - log (max 0.25 0.20 / 0.40)
        ≤ 0 * (q - 0.20) from by
      rw [max_eq_left (show q ≤ 0.25 by linarith), max_eq_left (show (0.20:ℝ) ≤ 0.25 by norm_num), sub_self, zero_mul]) (by norm_num) (by norm_num)
    have L1 := s15_w_LA1_20
    rw [si_LA, si_UA] at L1 ⊢
    have m1 := mul_le_mul_of_nonneg_right L1 (show 0 ≤ 1 + 11.336 * (q - 0.20) by linarith)
    refine m1.trans ?_
    have m2 := mul_le_mul_of_nonneg_left step (show (0:ℝ) ≤ 1.038 * 1.063 by norm_num)
    have m3 := mul_le_mul_of_nonneg_right m2 (exp_pos (0.045 + 0.0034 / 0.1)).le
    refine le_trans (le_of_eq ?_) m3
    ring
  have t0 : 0 ≤ q - 0.20 := by linarith
  have t1 : 0 ≤ 0.22 - q := by linarith
  have poly : (0.1:ℝ) ^ 2 * q ^ 2 * (0.976 - 2 * q) * (1 - (0.9949 - 2.986 * q + 1.49 * q ^ 2))
      < (0.371 + 0.1 * q) * (0.9949 - 2.986 * q + 1.49 * q ^ 2) * (0.001379 * (1 + 11.336 * (q - 0.20))) * (0.976 - q) := by
    obtain ⟨t, rfl⟩ : ∃ t, q = 0.20 + 0.02 * t := ⟨(q - 0.20) / 0.02, by ring⟩
    have u0 : 0 ≤ t := by linarith
    have u1 : 0 ≤ 1 - t := by linarith
    nlinarith only [pow_nonneg u1 5, mul_nonneg u0 (pow_nonneg u1 4), mul_nonneg (pow_nonneg u0 2) (pow_nonneg u1 3),
      mul_nonneg (pow_nonneg u0 3) (pow_nonneg u1 2), mul_nonneg (pow_nonneg u0 4) u1, pow_nonneg u0 5]
  have F0 : 0 ≤ (0.371 + 0.1 * q) * (0.9949 - 2.986 * q + 1.49 * q ^ 2) * (0.976 - q) := by
    have : 0 ≤ 0.9949 - 2.986 * q + 1.49 * q ^ 2 := by
      have := sq_nonneg q
      linarith
    exact mul_nonneg (mul_nonneg (by linarith) this) (by linarith)
  have m := mul_le_mul_of_nonneg_left low F0
  refine lt_of_lt_of_le poly ?_
  nlinarith only [m]

lemma s15_w_PA1_22 {q : ℝ} (a : 0.22 ≤ q) (c : q ≤ 0.24) :
    (0.1:ℝ) ^ 2 * q ^ 2 * (0.976 - 2 * q) * (1 - (0.9949 - 2.986 * q + 1.49 * q ^ 2))
      < (0.371 + 0.1 * q) * (0.9949 - 2.986 * q + 1.49 * q ^ 2) * si_LA 0.1 q * (0.976 - q) := by
  have low : (0.001744:ℝ) * (1 + 11.599 * (q - 0.22)) ≤ si_LA 0.1 q := by
    have step := s15_w_step (e := 0.1) (S := 0.447) (n0 := 0.1) (H := si_HA 0.1) (q1 := 0.22) (q := q) (lam := 11.599)
      (Cu := 1.0821) (κ := 0) (by norm_num) (by norm_num) (by norm_num) (by norm_num) a (by linarith)
      (one_le_rpow (by norm_num) (by norm_num)) s15_w_C1.2 (show log (max 0.25 q / 0.40) - log (max 0.25 0.22 / 0.40)
        ≤ 0 * (q - 0.22) from by
      rw [max_eq_left (show q ≤ 0.25 by linarith), max_eq_left (show (0.22:ℝ) ≤ 0.25 by norm_num), sub_self, zero_mul]) (by norm_num) (by norm_num)
    have L1 := s15_w_LA1_22
    rw [si_LA, si_UA] at L1 ⊢
    have m1 := mul_le_mul_of_nonneg_right L1 (show 0 ≤ 1 + 11.599 * (q - 0.22) by linarith)
    refine m1.trans ?_
    have m2 := mul_le_mul_of_nonneg_left step (show (0:ℝ) ≤ 1.038 * 1.063 by norm_num)
    have m3 := mul_le_mul_of_nonneg_right m2 (exp_pos (0.045 + 0.0034 / 0.1)).le
    refine le_trans (le_of_eq ?_) m3
    ring
  have t0 : 0 ≤ q - 0.22 := by linarith
  have t1 : 0 ≤ 0.24 - q := by linarith
  have poly : (0.1:ℝ) ^ 2 * q ^ 2 * (0.976 - 2 * q) * (1 - (0.9949 - 2.986 * q + 1.49 * q ^ 2))
      < (0.371 + 0.1 * q) * (0.9949 - 2.986 * q + 1.49 * q ^ 2) * (0.001744 * (1 + 11.599 * (q - 0.22))) * (0.976 - q) := by
    obtain ⟨t, rfl⟩ : ∃ t, q = 0.22 + 0.02 * t := ⟨(q - 0.22) / 0.02, by ring⟩
    have u0 : 0 ≤ t := by linarith
    have u1 : 0 ≤ 1 - t := by linarith
    nlinarith only [pow_nonneg u1 5, mul_nonneg u0 (pow_nonneg u1 4), mul_nonneg (pow_nonneg u0 2) (pow_nonneg u1 3),
      mul_nonneg (pow_nonneg u0 3) (pow_nonneg u1 2), mul_nonneg (pow_nonneg u0 4) u1, pow_nonneg u0 5]
  have F0 : 0 ≤ (0.371 + 0.1 * q) * (0.9949 - 2.986 * q + 1.49 * q ^ 2) * (0.976 - q) := by
    have : 0 ≤ 0.9949 - 2.986 * q + 1.49 * q ^ 2 := by
      have := sq_nonneg q
      linarith
    exact mul_nonneg (mul_nonneg (by linarith) this) (by linarith)
  have m := mul_le_mul_of_nonneg_left low F0
  refine lt_of_lt_of_le poly ?_
  nlinarith only [m]

lemma s15_w_PA1_24 {q : ℝ} (a : 0.24 ≤ q) (c : q ≤ 0.25) :
    (0.1:ℝ) ^ 2 * q ^ 2 * (0.966 - 2 * q) * (1 - (0.9949 - 2.986 * q + 1.56 * q ^ 2))
      < (0.371 + 0.1 * q) * (0.9949 - 2.986 * q + 1.56 * q ^ 2) * si_LA 0.1 q * (0.966 - q) := by
  have low : (0.00222:ℝ) * (1 + 11.875 * (q - 0.24)) ≤ si_LA 0.1 q := by
    have step := s15_w_step (e := 0.1) (S := 0.447) (n0 := 0.1) (H := si_HA 0.1) (q1 := 0.24) (q := q) (lam := 11.875)
      (Cu := 1.0821) (κ := 0) (by norm_num) (by norm_num) (by norm_num) (by norm_num) a (by linarith)
      (one_le_rpow (by norm_num) (by norm_num)) s15_w_C1.2 (show log (max 0.25 q / 0.40) - log (max 0.25 0.24 / 0.40)
        ≤ 0 * (q - 0.24) from by
      rw [max_eq_left (show q ≤ 0.25 by linarith), max_eq_left (show (0.24:ℝ) ≤ 0.25 by norm_num), sub_self, zero_mul]) (by norm_num) (by norm_num)
    have L1 := s15_w_LA1_24
    rw [si_LA, si_UA] at L1 ⊢
    have m1 := mul_le_mul_of_nonneg_right L1 (show 0 ≤ 1 + 11.875 * (q - 0.24) by linarith)
    refine m1.trans ?_
    have m2 := mul_le_mul_of_nonneg_left step (show (0:ℝ) ≤ 1.038 * 1.063 by norm_num)
    have m3 := mul_le_mul_of_nonneg_right m2 (exp_pos (0.045 + 0.0034 / 0.1)).le
    refine le_trans (le_of_eq ?_) m3
    ring
  have t0 : 0 ≤ q - 0.24 := by linarith
  have t1 : 0 ≤ 0.25 - q := by linarith
  have poly : (0.1:ℝ) ^ 2 * q ^ 2 * (0.966 - 2 * q) * (1 - (0.9949 - 2.986 * q + 1.56 * q ^ 2))
      < (0.371 + 0.1 * q) * (0.9949 - 2.986 * q + 1.56 * q ^ 2) * (0.00222 * (1 + 11.875 * (q - 0.24))) * (0.966 - q) := by
    obtain ⟨t, rfl⟩ : ∃ t, q = 0.24 + 0.01 * t := ⟨(q - 0.24) / 0.01, by ring⟩
    have u0 : 0 ≤ t := by linarith
    have u1 : 0 ≤ 1 - t := by linarith
    nlinarith only [pow_nonneg u1 5, mul_nonneg u0 (pow_nonneg u1 4), mul_nonneg (pow_nonneg u0 2) (pow_nonneg u1 3),
      mul_nonneg (pow_nonneg u0 3) (pow_nonneg u1 2), mul_nonneg (pow_nonneg u0 4) u1, pow_nonneg u0 5]
  have F0 : 0 ≤ (0.371 + 0.1 * q) * (0.9949 - 2.986 * q + 1.56 * q ^ 2) * (0.966 - q) := by
    have : 0 ≤ 0.9949 - 2.986 * q + 1.56 * q ^ 2 := by
      have := sq_nonneg q
      linarith
    exact mul_nonneg (mul_nonneg (by linarith) this) (by linarith)
  have m := mul_le_mul_of_nonneg_left low F0
  refine lt_of_lt_of_le poly ?_
  nlinarith only [m]

lemma s15_w_PA1_25 {q : ℝ} (a : 0.25 ≤ q) (c : q ≤ 0.26) :
    (0.1:ℝ) ^ 2 * q ^ 2 * (0.966 - 2 * q) * (1 - (0.9949 - 2.986 * q + 1.56 * q ^ 2))
      < (0.371 + 0.1 * q) * (0.9949 - 2.986 * q + 1.56 * q ^ 2) * si_LA 0.1 q * (0.966 - q) := by
  have low : (0.00251:ℝ) * (1 + 8.017 * (q - 0.25)) ≤ si_LA 0.1 q := by
    have step := s15_w_step (e := 0.1) (S := 0.447) (n0 := 0.1) (H := si_HA 0.1) (q1 := 0.25) (q := q) (lam := 8.017)
      (Cu := 1.0821) (κ := 1 / 0.25) (by norm_num) (by norm_num) (by norm_num) (by norm_num) a (by linarith)
      (one_le_rpow (by norm_num) (by norm_num)) s15_w_C1.2 (show log (max 0.25 q / 0.40) - log (max 0.25 0.25 / 0.40)
        ≤ 1 / 0.25 * (q - 0.25) from by
      rw [max_eq_right (show 0.25 ≤ q by linarith), max_eq_right (show (0.25:ℝ) ≤ 0.25 by norm_num),
        log_div (by linarith : q ≠ 0) (by norm_num), log_div (by norm_num : (0.25:ℝ) ≠ 0) (by norm_num)]
      have h1 := log_le_sub_one_of_pos (div_pos (show 0 < q by linarith) (show (0:ℝ) < 0.25 by norm_num))
      rw [log_div (by linarith : q ≠ 0) (by norm_num)] at h1
      have e1 : q / 0.25 - 1 = 1 / 0.25 * (q - 0.25) := by ring
      linarith) (by norm_num) (by norm_num)
    have L1 := s15_w_LA1_25
    rw [si_LA, si_UA] at L1 ⊢
    have m1 := mul_le_mul_of_nonneg_right L1 (show 0 ≤ 1 + 8.017 * (q - 0.25) by linarith)
    refine m1.trans ?_
    have m2 := mul_le_mul_of_nonneg_left step (show (0:ℝ) ≤ 1.038 * 1.063 by norm_num)
    have m3 := mul_le_mul_of_nonneg_right m2 (exp_pos (0.045 + 0.0034 / 0.1)).le
    refine le_trans (le_of_eq ?_) m3
    ring
  have t0 : 0 ≤ q - 0.25 := by linarith
  have t1 : 0 ≤ 0.26 - q := by linarith
  have poly : (0.1:ℝ) ^ 2 * q ^ 2 * (0.966 - 2 * q) * (1 - (0.9949 - 2.986 * q + 1.56 * q ^ 2))
      < (0.371 + 0.1 * q) * (0.9949 - 2.986 * q + 1.56 * q ^ 2) * (0.00251 * (1 + 8.017 * (q - 0.25))) * (0.966 - q) := by
    obtain ⟨t, rfl⟩ : ∃ t, q = 0.25 + 0.01 * t := ⟨(q - 0.25) / 0.01, by ring⟩
    have u0 : 0 ≤ t := by linarith
    have u1 : 0 ≤ 1 - t := by linarith
    nlinarith only [pow_nonneg u1 5, mul_nonneg u0 (pow_nonneg u1 4), mul_nonneg (pow_nonneg u0 2) (pow_nonneg u1 3),
      mul_nonneg (pow_nonneg u0 3) (pow_nonneg u1 2), mul_nonneg (pow_nonneg u0 4) u1, pow_nonneg u0 5]
  have F0 : 0 ≤ (0.371 + 0.1 * q) * (0.9949 - 2.986 * q + 1.56 * q ^ 2) * (0.966 - q) := by
    have : 0 ≤ 0.9949 - 2.986 * q + 1.56 * q ^ 2 := by
      have := sq_nonneg q
      linarith
    exact mul_nonneg (mul_nonneg (by linarith) this) (by linarith)
  have m := mul_le_mul_of_nonneg_left low F0
  refine lt_of_lt_of_le poly ?_
  nlinarith only [m]

lemma s15_w_PA1_26 {q : ℝ} (a : 0.26 ≤ q) (c : q ≤ 0.28) :
    (0.1:ℝ) ^ 2 * q ^ 2 * (0.961 - 2 * q) * (1 - (0.9949 - 2.986 * q + 1.59 * q ^ 2))
      < (0.371 + 0.1 * q) * (0.9949 - 2.986 * q + 1.59 * q ^ 2) * si_LA 0.1 q * (0.961 - q) := by
  have low : (0.002733:ℝ) * (1 + 8.317 * (q - 0.26)) ≤ si_LA 0.1 q := by
    have step := s15_w_step (e := 0.1) (S := 0.447) (n0 := 0.1) (H := si_HA 0.1) (q1 := 0.26) (q := q) (lam := 8.317)
      (Cu := 1.0821) (κ := 1 / 0.26) (by norm_num) (by norm_num) (by norm_num) (by norm_num) a (by linarith)
      (one_le_rpow (by norm_num) (by norm_num)) s15_w_C1.2 (show log (max 0.25 q / 0.40) - log (max 0.25 0.26 / 0.40)
        ≤ 1 / 0.26 * (q - 0.26) from by
      rw [max_eq_right (show 0.25 ≤ q by linarith), max_eq_right (show (0.25:ℝ) ≤ 0.26 by norm_num),
        log_div (by linarith : q ≠ 0) (by norm_num), log_div (by norm_num : (0.26:ℝ) ≠ 0) (by norm_num)]
      have h1 := log_le_sub_one_of_pos (div_pos (show 0 < q by linarith) (show (0:ℝ) < 0.26 by norm_num))
      rw [log_div (by linarith : q ≠ 0) (by norm_num)] at h1
      have e1 : q / 0.26 - 1 = 1 / 0.26 * (q - 0.26) := by ring
      linarith) (by norm_num) (by norm_num)
    have L1 := s15_w_LA1_26
    rw [si_LA, si_UA] at L1 ⊢
    have m1 := mul_le_mul_of_nonneg_right L1 (show 0 ≤ 1 + 8.317 * (q - 0.26) by linarith)
    refine m1.trans ?_
    have m2 := mul_le_mul_of_nonneg_left step (show (0:ℝ) ≤ 1.038 * 1.063 by norm_num)
    have m3 := mul_le_mul_of_nonneg_right m2 (exp_pos (0.045 + 0.0034 / 0.1)).le
    refine le_trans (le_of_eq ?_) m3
    ring
  have t0 : 0 ≤ q - 0.26 := by linarith
  have t1 : 0 ≤ 0.28 - q := by linarith
  have poly : (0.1:ℝ) ^ 2 * q ^ 2 * (0.961 - 2 * q) * (1 - (0.9949 - 2.986 * q + 1.59 * q ^ 2))
      < (0.371 + 0.1 * q) * (0.9949 - 2.986 * q + 1.59 * q ^ 2) * (0.002733 * (1 + 8.317 * (q - 0.26))) * (0.961 - q) := by
    obtain ⟨t, rfl⟩ : ∃ t, q = 0.26 + 0.02 * t := ⟨(q - 0.26) / 0.02, by ring⟩
    have u0 : 0 ≤ t := by linarith
    have u1 : 0 ≤ 1 - t := by linarith
    nlinarith only [pow_nonneg u1 5, mul_nonneg u0 (pow_nonneg u1 4), mul_nonneg (pow_nonneg u0 2) (pow_nonneg u1 3),
      mul_nonneg (pow_nonneg u0 3) (pow_nonneg u1 2), mul_nonneg (pow_nonneg u0 4) u1, pow_nonneg u0 5]
  have F0 : 0 ≤ (0.371 + 0.1 * q) * (0.9949 - 2.986 * q + 1.59 * q ^ 2) * (0.961 - q) := by
    have : 0 ≤ 0.9949 - 2.986 * q + 1.59 * q ^ 2 := by
      have := sq_nonneg q
      linarith
    exact mul_nonneg (mul_nonneg (by linarith) this) (by linarith)
  have m := mul_le_mul_of_nonneg_left low F0
  refine lt_of_lt_of_le poly ?_
  nlinarith only [m]

lemma s15_w_PA2_low {q : ℝ} (qp : 0 < q) (q1 : q ≤ 0.20) :
    (0.125:ℝ) ^ 2 * q ^ 2 * (1.04 - 2 * q) * (1 - (0.9949 - 2.986 * q + 1.17 * q ^ 2))
      < 0.371 * (0.9949 - 2.986 * q + 1.17 * q ^ 2) * si_LA 0.125 q * (1.04 - q) := by
  have low : (0.003291:ℝ) * q ^ 2 ≤ 1.001 * 0.20 ^ 2 * si_LA 0.125 q := by
    have h := s15_w_low0 (e := 0.125) (S := 0.447) (n0 := 0.125) (H := si_HA 0.125) (q := q) (η := 0.045 + 0.0034 / 0.125) (q0 := 0.20)
      (Hu := 0.89369) (lu := -0.46999) (ℓ := 0.003291) (Cl := 1) (Cu := 1.1036) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) qp q1 (by norm_num) (by norm_num) (by norm_num) s15_w_C2.1 s15_w_C2.2 s15_w_HA2
      (s15_w_l25 qp (by linarith))
      (s15_w_mu (e := 0.125) (Cu := 1.1036) s15_w_C2.2 (by norm_num) (by norm_num) (by norm_num) s15_w_mu20_11036)
      (by norm_num) (by norm_num) s15_w_A2_q0
    rw [si_LA, si_UA]
    exact h
  have d : 0 ≤ 0.20 - q := by linarith
  have poly : (0.125:ℝ) ^ 2 * (1.04 - 2 * q) * (1 - (0.9949 - 2.986 * q + 1.17 * q ^ 2)) * (1.001 * 0.20 ^ 2)
      < 0.371 * (0.9949 - 2.986 * q + 1.17 * q ^ 2) * 0.003291 * (1.04 - q) := by
    nlinarith only [qp, d, pow_pos qp 3, mul_nonneg (pow_nonneg qp.le 2) d, mul_nonneg qp.le (pow_nonneg d 2),
      pow_nonneg d 3]
  have F0 : 0 ≤ 0.371 * (0.9949 - 2.986 * q + 1.17 * q ^ 2) * (1.04 - q) := by
    have : 0 ≤ 0.9949 - 2.986 * q + 1.17 * q ^ 2 := by
      have := sq_nonneg q
      linarith
    exact mul_nonneg (mul_nonneg (by norm_num) this) (by linarith)
  have m1 := mul_lt_mul_of_pos_right poly (pow_pos qp 2)
  have m2 := mul_le_mul_of_nonneg_left low F0
  have c : (0:ℝ) < 1.001 * 0.20 ^ 2 := by norm_num
  refine lt_of_mul_lt_mul_right ?_ c.le
  nlinarith only [m1, m2]

lemma s15_w_PA2_20 {q : ℝ} (a : 0.20 ≤ q) (c : q ≤ 0.22) :
    (0.125:ℝ) ^ 2 * q ^ 2 * (0.976 - 2 * q) * (1 - (0.9949 - 2.986 * q + 1.49 * q ^ 2))
      < (0.371 + 0.1 * q) * (0.9949 - 2.986 * q + 1.49 * q ^ 2) * si_LA 0.125 q * (0.976 - q) := by
  have low : (0.003307:ℝ) * (1 + 8.853 * (q - 0.20)) ≤ si_LA 0.125 q := by
    have step := s15_w_step (e := 0.125) (S := 0.447) (n0 := 0.125) (H := si_HA 0.125) (q1 := 0.20) (q := q) (lam := 8.853)
      (Cu := 1.1036) (κ := 0) (by norm_num) (by norm_num) (by norm_num) (by norm_num) a (by linarith)
      (one_le_rpow (by norm_num) (by norm_num)) s15_w_C2.2 (show log (max 0.25 q / 0.40) - log (max 0.25 0.20 / 0.40)
        ≤ 0 * (q - 0.20) from by
      rw [max_eq_left (show q ≤ 0.25 by linarith), max_eq_left (show (0.20:ℝ) ≤ 0.25 by norm_num), sub_self, zero_mul]) (by norm_num) (by norm_num)
    have L1 := s15_w_LA2_20
    rw [si_LA, si_UA] at L1 ⊢
    have m1 := mul_le_mul_of_nonneg_right L1 (show 0 ≤ 1 + 8.853 * (q - 0.20) by linarith)
    refine m1.trans ?_
    have m2 := mul_le_mul_of_nonneg_left step (show (0:ℝ) ≤ 1.038 * 1.063 by norm_num)
    have m3 := mul_le_mul_of_nonneg_right m2 (exp_pos (0.045 + 0.0034 / 0.125)).le
    refine le_trans (le_of_eq ?_) m3
    ring
  have t0 : 0 ≤ q - 0.20 := by linarith
  have t1 : 0 ≤ 0.22 - q := by linarith
  have poly : (0.125:ℝ) ^ 2 * q ^ 2 * (0.976 - 2 * q) * (1 - (0.9949 - 2.986 * q + 1.49 * q ^ 2))
      < (0.371 + 0.1 * q) * (0.9949 - 2.986 * q + 1.49 * q ^ 2) * (0.003307 * (1 + 8.853 * (q - 0.20))) * (0.976 - q) := by
    obtain ⟨t, rfl⟩ : ∃ t, q = 0.20 + 0.02 * t := ⟨(q - 0.20) / 0.02, by ring⟩
    have u0 : 0 ≤ t := by linarith
    have u1 : 0 ≤ 1 - t := by linarith
    nlinarith only [pow_nonneg u1 5, mul_nonneg u0 (pow_nonneg u1 4), mul_nonneg (pow_nonneg u0 2) (pow_nonneg u1 3),
      mul_nonneg (pow_nonneg u0 3) (pow_nonneg u1 2), mul_nonneg (pow_nonneg u0 4) u1, pow_nonneg u0 5]
  have F0 : 0 ≤ (0.371 + 0.1 * q) * (0.9949 - 2.986 * q + 1.49 * q ^ 2) * (0.976 - q) := by
    have : 0 ≤ 0.9949 - 2.986 * q + 1.49 * q ^ 2 := by
      have := sq_nonneg q
      linarith
    exact mul_nonneg (mul_nonneg (by linarith) this) (by linarith)
  have m := mul_le_mul_of_nonneg_left low F0
  refine lt_of_lt_of_le poly ?_
  nlinarith only [m]

lemma s15_w_PA2_22 {q : ℝ} (a : 0.22 ≤ q) (c : q ≤ 0.24) :
    (0.125:ℝ) ^ 2 * q ^ 2 * (0.976 - 2 * q) * (1 - (0.9949 - 2.986 * q + 1.49 * q ^ 2))
      < (0.371 + 0.1 * q) * (0.9949 - 2.986 * q + 1.49 * q ^ 2) * si_LA 0.125 q * (0.976 - q) := by
  have low : (0.003978:ℝ) * (1 + 9.053 * (q - 0.22)) ≤ si_LA 0.125 q := by
    have step := s15_w_step (e := 0.125) (S := 0.447) (n0 := 0.125) (H := si_HA 0.125) (q1 := 0.22) (q := q) (lam := 9.053)
      (Cu := 1.1036) (κ := 0) (by norm_num) (by norm_num) (by norm_num) (by norm_num) a (by linarith)
      (one_le_rpow (by norm_num) (by norm_num)) s15_w_C2.2 (show log (max 0.25 q / 0.40) - log (max 0.25 0.22 / 0.40)
        ≤ 0 * (q - 0.22) from by
      rw [max_eq_left (show q ≤ 0.25 by linarith), max_eq_left (show (0.22:ℝ) ≤ 0.25 by norm_num), sub_self, zero_mul]) (by norm_num) (by norm_num)
    have L1 := s15_w_LA2_22
    rw [si_LA, si_UA] at L1 ⊢
    have m1 := mul_le_mul_of_nonneg_right L1 (show 0 ≤ 1 + 9.053 * (q - 0.22) by linarith)
    refine m1.trans ?_
    have m2 := mul_le_mul_of_nonneg_left step (show (0:ℝ) ≤ 1.038 * 1.063 by norm_num)
    have m3 := mul_le_mul_of_nonneg_right m2 (exp_pos (0.045 + 0.0034 / 0.125)).le
    refine le_trans (le_of_eq ?_) m3
    ring
  have t0 : 0 ≤ q - 0.22 := by linarith
  have t1 : 0 ≤ 0.24 - q := by linarith
  have poly : (0.125:ℝ) ^ 2 * q ^ 2 * (0.976 - 2 * q) * (1 - (0.9949 - 2.986 * q + 1.49 * q ^ 2))
      < (0.371 + 0.1 * q) * (0.9949 - 2.986 * q + 1.49 * q ^ 2) * (0.003978 * (1 + 9.053 * (q - 0.22))) * (0.976 - q) := by
    obtain ⟨t, rfl⟩ : ∃ t, q = 0.22 + 0.02 * t := ⟨(q - 0.22) / 0.02, by ring⟩
    have u0 : 0 ≤ t := by linarith
    have u1 : 0 ≤ 1 - t := by linarith
    nlinarith only [pow_nonneg u1 5, mul_nonneg u0 (pow_nonneg u1 4), mul_nonneg (pow_nonneg u0 2) (pow_nonneg u1 3),
      mul_nonneg (pow_nonneg u0 3) (pow_nonneg u1 2), mul_nonneg (pow_nonneg u0 4) u1, pow_nonneg u0 5]
  have F0 : 0 ≤ (0.371 + 0.1 * q) * (0.9949 - 2.986 * q + 1.49 * q ^ 2) * (0.976 - q) := by
    have : 0 ≤ 0.9949 - 2.986 * q + 1.49 * q ^ 2 := by
      have := sq_nonneg q
      linarith
    exact mul_nonneg (mul_nonneg (by linarith) this) (by linarith)
  have m := mul_le_mul_of_nonneg_left low F0
  refine lt_of_lt_of_le poly ?_
  nlinarith only [m]

lemma s15_w_PA2_24 {q : ℝ} (a : 0.24 ≤ q) (c : q ≤ 0.25) :
    (0.125:ℝ) ^ 2 * q ^ 2 * (0.966 - 2 * q) * (1 - (0.9949 - 2.986 * q + 1.56 * q ^ 2))
      < (0.371 + 0.1 * q) * (0.9949 - 2.986 * q + 1.56 * q ^ 2) * si_LA 0.125 q * (0.966 - q) := by
  have low : (0.004809:ℝ) * (1 + 9.263 * (q - 0.24)) ≤ si_LA 0.125 q := by
    have step := s15_w_step (e := 0.125) (S := 0.447) (n0 := 0.125) (H := si_HA 0.125) (q1 := 0.24) (q := q) (lam := 9.263)
      (Cu := 1.1036) (κ := 0) (by norm_num) (by norm_num) (by norm_num) (by norm_num) a (by linarith)
      (one_le_rpow (by norm_num) (by norm_num)) s15_w_C2.2 (show log (max 0.25 q / 0.40) - log (max 0.25 0.24 / 0.40)
        ≤ 0 * (q - 0.24) from by
      rw [max_eq_left (show q ≤ 0.25 by linarith), max_eq_left (show (0.24:ℝ) ≤ 0.25 by norm_num), sub_self, zero_mul]) (by norm_num) (by norm_num)
    have L1 := s15_w_LA2_24
    rw [si_LA, si_UA] at L1 ⊢
    have m1 := mul_le_mul_of_nonneg_right L1 (show 0 ≤ 1 + 9.263 * (q - 0.24) by linarith)
    refine m1.trans ?_
    have m2 := mul_le_mul_of_nonneg_left step (show (0:ℝ) ≤ 1.038 * 1.063 by norm_num)
    have m3 := mul_le_mul_of_nonneg_right m2 (exp_pos (0.045 + 0.0034 / 0.125)).le
    refine le_trans (le_of_eq ?_) m3
    ring
  have t0 : 0 ≤ q - 0.24 := by linarith
  have t1 : 0 ≤ 0.25 - q := by linarith
  have poly : (0.125:ℝ) ^ 2 * q ^ 2 * (0.966 - 2 * q) * (1 - (0.9949 - 2.986 * q + 1.56 * q ^ 2))
      < (0.371 + 0.1 * q) * (0.9949 - 2.986 * q + 1.56 * q ^ 2) * (0.004809 * (1 + 9.263 * (q - 0.24))) * (0.966 - q) := by
    obtain ⟨t, rfl⟩ : ∃ t, q = 0.24 + 0.01 * t := ⟨(q - 0.24) / 0.01, by ring⟩
    have u0 : 0 ≤ t := by linarith
    have u1 : 0 ≤ 1 - t := by linarith
    nlinarith only [pow_nonneg u1 5, mul_nonneg u0 (pow_nonneg u1 4), mul_nonneg (pow_nonneg u0 2) (pow_nonneg u1 3),
      mul_nonneg (pow_nonneg u0 3) (pow_nonneg u1 2), mul_nonneg (pow_nonneg u0 4) u1, pow_nonneg u0 5]
  have F0 : 0 ≤ (0.371 + 0.1 * q) * (0.9949 - 2.986 * q + 1.56 * q ^ 2) * (0.966 - q) := by
    have : 0 ≤ 0.9949 - 2.986 * q + 1.56 * q ^ 2 := by
      have := sq_nonneg q
      linarith
    exact mul_nonneg (mul_nonneg (by linarith) this) (by linarith)
  have m := mul_le_mul_of_nonneg_left low F0
  refine lt_of_lt_of_le poly ?_
  nlinarith only [m]

lemma s15_w_PA2_25 {q : ℝ} (a : 0.25 ≤ q) (c : q ≤ 0.26) :
    (0.125:ℝ) ^ 2 * q ^ 2 * (0.966 - 2 * q) * (1 - (0.9949 - 2.986 * q + 1.56 * q ^ 2))
      < (0.371 + 0.1 * q) * (0.9949 - 2.986 * q + 1.56 * q ^ 2) * si_LA 0.125 q * (0.966 - q) := by
  have low : (0.005297:ℝ) * (1 + 5.372 * (q - 0.25)) ≤ si_LA 0.125 q := by
    have step := s15_w_step (e := 0.125) (S := 0.447) (n0 := 0.125) (H := si_HA 0.125) (q1 := 0.25) (q := q) (lam := 5.372)
      (Cu := 1.1036) (κ := 1 / 0.25) (by norm_num) (by norm_num) (by norm_num) (by norm_num) a (by linarith)
      (one_le_rpow (by norm_num) (by norm_num)) s15_w_C2.2 (show log (max 0.25 q / 0.40) - log (max 0.25 0.25 / 0.40)
        ≤ 1 / 0.25 * (q - 0.25) from by
      rw [max_eq_right (show 0.25 ≤ q by linarith), max_eq_right (show (0.25:ℝ) ≤ 0.25 by norm_num),
        log_div (by linarith : q ≠ 0) (by norm_num), log_div (by norm_num : (0.25:ℝ) ≠ 0) (by norm_num)]
      have h1 := log_le_sub_one_of_pos (div_pos (show 0 < q by linarith) (show (0:ℝ) < 0.25 by norm_num))
      rw [log_div (by linarith : q ≠ 0) (by norm_num)] at h1
      have e1 : q / 0.25 - 1 = 1 / 0.25 * (q - 0.25) := by ring
      linarith) (by norm_num) (by norm_num)
    have L1 := s15_w_LA2_25
    rw [si_LA, si_UA] at L1 ⊢
    have m1 := mul_le_mul_of_nonneg_right L1 (show 0 ≤ 1 + 5.372 * (q - 0.25) by linarith)
    refine m1.trans ?_
    have m2 := mul_le_mul_of_nonneg_left step (show (0:ℝ) ≤ 1.038 * 1.063 by norm_num)
    have m3 := mul_le_mul_of_nonneg_right m2 (exp_pos (0.045 + 0.0034 / 0.125)).le
    refine le_trans (le_of_eq ?_) m3
    ring
  have t0 : 0 ≤ q - 0.25 := by linarith
  have t1 : 0 ≤ 0.26 - q := by linarith
  have poly : (0.125:ℝ) ^ 2 * q ^ 2 * (0.966 - 2 * q) * (1 - (0.9949 - 2.986 * q + 1.56 * q ^ 2))
      < (0.371 + 0.1 * q) * (0.9949 - 2.986 * q + 1.56 * q ^ 2) * (0.005297 * (1 + 5.372 * (q - 0.25))) * (0.966 - q) := by
    obtain ⟨t, rfl⟩ : ∃ t, q = 0.25 + 0.01 * t := ⟨(q - 0.25) / 0.01, by ring⟩
    have u0 : 0 ≤ t := by linarith
    have u1 : 0 ≤ 1 - t := by linarith
    nlinarith only [pow_nonneg u1 5, mul_nonneg u0 (pow_nonneg u1 4), mul_nonneg (pow_nonneg u0 2) (pow_nonneg u1 3),
      mul_nonneg (pow_nonneg u0 3) (pow_nonneg u1 2), mul_nonneg (pow_nonneg u0 4) u1, pow_nonneg u0 5]
  have F0 : 0 ≤ (0.371 + 0.1 * q) * (0.9949 - 2.986 * q + 1.56 * q ^ 2) * (0.966 - q) := by
    have : 0 ≤ 0.9949 - 2.986 * q + 1.56 * q ^ 2 := by
      have := sq_nonneg q
      linarith
    exact mul_nonneg (mul_nonneg (by linarith) this) (by linarith)
  have m := mul_le_mul_of_nonneg_left low F0
  refine lt_of_lt_of_le poly ?_
  nlinarith only [m]

lemma s15_w_PA2_26 {q : ℝ} (a : 0.26 ≤ q) (c : q ≤ 0.28) :
    (0.125:ℝ) ^ 2 * q ^ 2 * (0.961 - 2 * q) * (1 - (0.9949 - 2.986 * q + 1.59 * q ^ 2))
      < (0.371 + 0.1 * q) * (0.9949 - 2.986 * q + 1.59 * q ^ 2) * si_LA 0.125 q * (0.961 - q) := by
  have low : (0.005617:ℝ) * (1 + 5.637 * (q - 0.26)) ≤ si_LA 0.125 q := by
    have step := s15_w_step (e := 0.125) (S := 0.447) (n0 := 0.125) (H := si_HA 0.125) (q1 := 0.26) (q := q) (lam := 5.637)
      (Cu := 1.1036) (κ := 1 / 0.26) (by norm_num) (by norm_num) (by norm_num) (by norm_num) a (by linarith)
      (one_le_rpow (by norm_num) (by norm_num)) s15_w_C2.2 (show log (max 0.25 q / 0.40) - log (max 0.25 0.26 / 0.40)
        ≤ 1 / 0.26 * (q - 0.26) from by
      rw [max_eq_right (show 0.25 ≤ q by linarith), max_eq_right (show (0.25:ℝ) ≤ 0.26 by norm_num),
        log_div (by linarith : q ≠ 0) (by norm_num), log_div (by norm_num : (0.26:ℝ) ≠ 0) (by norm_num)]
      have h1 := log_le_sub_one_of_pos (div_pos (show 0 < q by linarith) (show (0:ℝ) < 0.26 by norm_num))
      rw [log_div (by linarith : q ≠ 0) (by norm_num)] at h1
      have e1 : q / 0.26 - 1 = 1 / 0.26 * (q - 0.26) := by ring
      linarith) (by norm_num) (by norm_num)
    have L1 := s15_w_LA2_26
    rw [si_LA, si_UA] at L1 ⊢
    have m1 := mul_le_mul_of_nonneg_right L1 (show 0 ≤ 1 + 5.637 * (q - 0.26) by linarith)
    refine m1.trans ?_
    have m2 := mul_le_mul_of_nonneg_left step (show (0:ℝ) ≤ 1.038 * 1.063 by norm_num)
    have m3 := mul_le_mul_of_nonneg_right m2 (exp_pos (0.045 + 0.0034 / 0.125)).le
    refine le_trans (le_of_eq ?_) m3
    ring
  have t0 : 0 ≤ q - 0.26 := by linarith
  have t1 : 0 ≤ 0.28 - q := by linarith
  have poly : (0.125:ℝ) ^ 2 * q ^ 2 * (0.961 - 2 * q) * (1 - (0.9949 - 2.986 * q + 1.59 * q ^ 2))
      < (0.371 + 0.1 * q) * (0.9949 - 2.986 * q + 1.59 * q ^ 2) * (0.005617 * (1 + 5.637 * (q - 0.26))) * (0.961 - q) := by
    obtain ⟨t, rfl⟩ : ∃ t, q = 0.26 + 0.02 * t := ⟨(q - 0.26) / 0.02, by ring⟩
    have u0 : 0 ≤ t := by linarith
    have u1 : 0 ≤ 1 - t := by linarith
    nlinarith only [pow_nonneg u1 5, mul_nonneg u0 (pow_nonneg u1 4), mul_nonneg (pow_nonneg u0 2) (pow_nonneg u1 3),
      mul_nonneg (pow_nonneg u0 3) (pow_nonneg u1 2), mul_nonneg (pow_nonneg u0 4) u1, pow_nonneg u0 5]
  have F0 : 0 ≤ (0.371 + 0.1 * q) * (0.9949 - 2.986 * q + 1.59 * q ^ 2) * (0.961 - q) := by
    have : 0 ≤ 0.9949 - 2.986 * q + 1.59 * q ^ 2 := by
      have := sq_nonneg q
      linarith
    exact mul_nonneg (mul_nonneg (by linarith) this) (by linarith)
  have m := mul_le_mul_of_nonneg_left low F0
  refine lt_of_lt_of_le poly ?_
  nlinarith only [m]

lemma s15_w_PB1_low {q : ℝ} (qp : 0 < q) (q1 : q ≤ 0.20) :
    (0.125:ℝ) ^ 2 * q ^ 2 * (1.04 - 2 * q) * (1 - (0.9949 - 2.986 * q + 1.17 * q ^ 2))
      < 0.371 * (0.9949 - 2.986 * q + 1.17 * q ^ 2) * si_LB 0.125 q * (1.04 - q) := by
  have low : (0.002668:ℝ) * q ^ 2 ≤ 1.001 * 0.20 ^ 2 * si_LB 0.125 q := by
    have h := s15_w_low0 (e := 0.125) (S := 0.463) (n0 := 0.13) (H := si_HB 0.125) (q := q) (η := (0.00754 + 0.0055 + 0.04 * (0.125 - 0.125)) / 0.125) (q0 := 0.20)
      (Hu := 0.93068) (lu := -0.46999) (ℓ := 0.002668) (Cl := 1) (Cu := 1.1036) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) qp q1 (by norm_num) (by norm_num) (by norm_num) s15_w_C2.1 s15_w_C2.2 s15_w_HB1
      (s15_w_l25 qp (by linarith))
      (s15_w_mu (e := 0.125) (Cu := 1.1036) s15_w_C2.2 (by norm_num) (by norm_num) (by norm_num) s15_w_mu20_11036)
      (by norm_num) (by norm_num) s15_w_B1_q0
    rw [si_LB, si_UB]
    exact h
  have d : 0 ≤ 0.20 - q := by linarith
  have poly : (0.125:ℝ) ^ 2 * (1.04 - 2 * q) * (1 - (0.9949 - 2.986 * q + 1.17 * q ^ 2)) * (1.001 * 0.20 ^ 2)
      < 0.371 * (0.9949 - 2.986 * q + 1.17 * q ^ 2) * 0.002668 * (1.04 - q) := by
    nlinarith only [qp, d, pow_pos qp 3, mul_nonneg (pow_nonneg qp.le 2) d, mul_nonneg qp.le (pow_nonneg d 2),
      pow_nonneg d 3]
  have F0 : 0 ≤ 0.371 * (0.9949 - 2.986 * q + 1.17 * q ^ 2) * (1.04 - q) := by
    have : 0 ≤ 0.9949 - 2.986 * q + 1.17 * q ^ 2 := by
      have := sq_nonneg q
      linarith
    exact mul_nonneg (mul_nonneg (by norm_num) this) (by linarith)
  have m1 := mul_lt_mul_of_pos_right poly (pow_pos qp 2)
  have m2 := mul_le_mul_of_nonneg_left low F0
  have c : (0:ℝ) < 1.001 * 0.20 ^ 2 := by norm_num
  refine lt_of_mul_lt_mul_right ?_ c.le
  nlinarith only [m1, m2]

lemma s15_w_PB1_20 {q : ℝ} (a : 0.20 ≤ q) (c : q ≤ 0.22) :
    (0.125:ℝ) ^ 2 * q ^ 2 * (0.976 - 2 * q) * (1 - (0.9949 - 2.986 * q + 1.49 * q ^ 2))
      < (0.371 + 0.125 * q) * (0.9949 - 2.986 * q + 1.49 * q ^ 2) * si_LB 0.125 q * (0.976 - q) := by
  have low : (0.002681:ℝ) * (1 + 8.853 * (q - 0.20)) ≤ si_LB 0.125 q := by
    have step := s15_w_step (e := 0.125) (S := 0.463) (n0 := 0.13) (H := si_HB 0.125) (q1 := 0.20) (q := q) (lam := 8.853)
      (Cu := 1.1036) (κ := 0) (by norm_num) (by norm_num) (by norm_num) (by norm_num) a (by linarith)
      (one_le_rpow (by norm_num) (by norm_num)) s15_w_C2.2 (show log (max 0.25 q / 0.40) - log (max 0.25 0.20 / 0.40)
        ≤ 0 * (q - 0.20) from by
      rw [max_eq_left (show q ≤ 0.25 by linarith), max_eq_left (show (0.20:ℝ) ≤ 0.25 by norm_num), sub_self, zero_mul]) (by norm_num) (by norm_num)
    have L1 := s15_w_LB1_20
    rw [si_LB, si_UB] at L1 ⊢
    have m1 := mul_le_mul_of_nonneg_right L1 (show 0 ≤ 1 + 8.853 * (q - 0.20) by linarith)
    refine m1.trans ?_
    have m2 := mul_le_mul_of_nonneg_left step (show (0:ℝ) ≤ 1.038 * 1.063 by norm_num)
    have m3 := mul_le_mul_of_nonneg_right m2 (exp_pos ((0.00754 + 0.0055 + 0.04 * (0.125 - 0.125)) / 0.125)).le
    refine le_trans (le_of_eq ?_) m3
    ring
  have t0 : 0 ≤ q - 0.20 := by linarith
  have t1 : 0 ≤ 0.22 - q := by linarith
  have poly : (0.125:ℝ) ^ 2 * q ^ 2 * (0.976 - 2 * q) * (1 - (0.9949 - 2.986 * q + 1.49 * q ^ 2))
      < (0.371 + 0.125 * q) * (0.9949 - 2.986 * q + 1.49 * q ^ 2) * (0.002681 * (1 + 8.853 * (q - 0.20))) * (0.976 - q) := by
    obtain ⟨t, rfl⟩ : ∃ t, q = 0.20 + 0.02 * t := ⟨(q - 0.20) / 0.02, by ring⟩
    have u0 : 0 ≤ t := by linarith
    have u1 : 0 ≤ 1 - t := by linarith
    nlinarith only [pow_nonneg u1 5, mul_nonneg u0 (pow_nonneg u1 4), mul_nonneg (pow_nonneg u0 2) (pow_nonneg u1 3),
      mul_nonneg (pow_nonneg u0 3) (pow_nonneg u1 2), mul_nonneg (pow_nonneg u0 4) u1, pow_nonneg u0 5]
  have F0 : 0 ≤ (0.371 + 0.125 * q) * (0.9949 - 2.986 * q + 1.49 * q ^ 2) * (0.976 - q) := by
    have : 0 ≤ 0.9949 - 2.986 * q + 1.49 * q ^ 2 := by
      have := sq_nonneg q
      linarith
    exact mul_nonneg (mul_nonneg (by linarith) this) (by linarith)
  have m := mul_le_mul_of_nonneg_left low F0
  refine lt_of_lt_of_le poly ?_
  nlinarith only [m]

lemma s15_w_PB1_22 {q : ℝ} (a : 0.22 ≤ q) (c : q ≤ 0.24) :
    (0.125:ℝ) ^ 2 * q ^ 2 * (0.976 - 2 * q) * (1 - (0.9949 - 2.986 * q + 1.49 * q ^ 2))
      < (0.371 + 0.125 * q) * (0.9949 - 2.986 * q + 1.49 * q ^ 2) * si_LB 0.125 q * (0.976 - q) := by
  have low : (0.003225:ℝ) * (1 + 9.053 * (q - 0.22)) ≤ si_LB 0.125 q := by
    have step := s15_w_step (e := 0.125) (S := 0.463) (n0 := 0.13) (H := si_HB 0.125) (q1 := 0.22) (q := q) (lam := 9.053)
      (Cu := 1.1036) (κ := 0) (by norm_num) (by norm_num) (by norm_num) (by norm_num) a (by linarith)
      (one_le_rpow (by norm_num) (by norm_num)) s15_w_C2.2 (show log (max 0.25 q / 0.40) - log (max 0.25 0.22 / 0.40)
        ≤ 0 * (q - 0.22) from by
      rw [max_eq_left (show q ≤ 0.25 by linarith), max_eq_left (show (0.22:ℝ) ≤ 0.25 by norm_num), sub_self, zero_mul]) (by norm_num) (by norm_num)
    have L1 := s15_w_LB1_22
    rw [si_LB, si_UB] at L1 ⊢
    have m1 := mul_le_mul_of_nonneg_right L1 (show 0 ≤ 1 + 9.053 * (q - 0.22) by linarith)
    refine m1.trans ?_
    have m2 := mul_le_mul_of_nonneg_left step (show (0:ℝ) ≤ 1.038 * 1.063 by norm_num)
    have m3 := mul_le_mul_of_nonneg_right m2 (exp_pos ((0.00754 + 0.0055 + 0.04 * (0.125 - 0.125)) / 0.125)).le
    refine le_trans (le_of_eq ?_) m3
    ring
  have t0 : 0 ≤ q - 0.22 := by linarith
  have t1 : 0 ≤ 0.24 - q := by linarith
  have poly : (0.125:ℝ) ^ 2 * q ^ 2 * (0.976 - 2 * q) * (1 - (0.9949 - 2.986 * q + 1.49 * q ^ 2))
      < (0.371 + 0.125 * q) * (0.9949 - 2.986 * q + 1.49 * q ^ 2) * (0.003225 * (1 + 9.053 * (q - 0.22))) * (0.976 - q) := by
    obtain ⟨t, rfl⟩ : ∃ t, q = 0.22 + 0.02 * t := ⟨(q - 0.22) / 0.02, by ring⟩
    have u0 : 0 ≤ t := by linarith
    have u1 : 0 ≤ 1 - t := by linarith
    nlinarith only [pow_nonneg u1 5, mul_nonneg u0 (pow_nonneg u1 4), mul_nonneg (pow_nonneg u0 2) (pow_nonneg u1 3),
      mul_nonneg (pow_nonneg u0 3) (pow_nonneg u1 2), mul_nonneg (pow_nonneg u0 4) u1, pow_nonneg u0 5]
  have F0 : 0 ≤ (0.371 + 0.125 * q) * (0.9949 - 2.986 * q + 1.49 * q ^ 2) * (0.976 - q) := by
    have : 0 ≤ 0.9949 - 2.986 * q + 1.49 * q ^ 2 := by
      have := sq_nonneg q
      linarith
    exact mul_nonneg (mul_nonneg (by linarith) this) (by linarith)
  have m := mul_le_mul_of_nonneg_left low F0
  refine lt_of_lt_of_le poly ?_
  nlinarith only [m]

lemma s15_w_PB1_24 {q : ℝ} (a : 0.24 ≤ q) (c : q ≤ 0.25) :
    (0.125:ℝ) ^ 2 * q ^ 2 * (0.966 - 2 * q) * (1 - (0.9949 - 2.986 * q + 1.56 * q ^ 2))
      < (0.371 + 0.125 * q) * (0.9949 - 2.986 * q + 1.56 * q ^ 2) * si_LB 0.125 q * (0.966 - q) := by
  have low : (0.003899:ℝ) * (1 + 9.263 * (q - 0.24)) ≤ si_LB 0.125 q := by
    have step := s15_w_step (e := 0.125) (S := 0.463) (n0 := 0.13) (H := si_HB 0.125) (q1 := 0.24) (q := q) (lam := 9.263)
      (Cu := 1.1036) (κ := 0) (by norm_num) (by norm_num) (by norm_num) (by norm_num) a (by linarith)
      (one_le_rpow (by norm_num) (by norm_num)) s15_w_C2.2 (show log (max 0.25 q / 0.40) - log (max 0.25 0.24 / 0.40)
        ≤ 0 * (q - 0.24) from by
      rw [max_eq_left (show q ≤ 0.25 by linarith), max_eq_left (show (0.24:ℝ) ≤ 0.25 by norm_num), sub_self, zero_mul]) (by norm_num) (by norm_num)
    have L1 := s15_w_LB1_24
    rw [si_LB, si_UB] at L1 ⊢
    have m1 := mul_le_mul_of_nonneg_right L1 (show 0 ≤ 1 + 9.263 * (q - 0.24) by linarith)
    refine m1.trans ?_
    have m2 := mul_le_mul_of_nonneg_left step (show (0:ℝ) ≤ 1.038 * 1.063 by norm_num)
    have m3 := mul_le_mul_of_nonneg_right m2 (exp_pos ((0.00754 + 0.0055 + 0.04 * (0.125 - 0.125)) / 0.125)).le
    refine le_trans (le_of_eq ?_) m3
    ring
  have t0 : 0 ≤ q - 0.24 := by linarith
  have t1 : 0 ≤ 0.25 - q := by linarith
  have poly : (0.125:ℝ) ^ 2 * q ^ 2 * (0.966 - 2 * q) * (1 - (0.9949 - 2.986 * q + 1.56 * q ^ 2))
      < (0.371 + 0.125 * q) * (0.9949 - 2.986 * q + 1.56 * q ^ 2) * (0.003899 * (1 + 9.263 * (q - 0.24))) * (0.966 - q) := by
    obtain ⟨t, rfl⟩ : ∃ t, q = 0.24 + 0.01 * t := ⟨(q - 0.24) / 0.01, by ring⟩
    have u0 : 0 ≤ t := by linarith
    have u1 : 0 ≤ 1 - t := by linarith
    nlinarith only [pow_nonneg u1 5, mul_nonneg u0 (pow_nonneg u1 4), mul_nonneg (pow_nonneg u0 2) (pow_nonneg u1 3),
      mul_nonneg (pow_nonneg u0 3) (pow_nonneg u1 2), mul_nonneg (pow_nonneg u0 4) u1, pow_nonneg u0 5]
  have F0 : 0 ≤ (0.371 + 0.125 * q) * (0.9949 - 2.986 * q + 1.56 * q ^ 2) * (0.966 - q) := by
    have : 0 ≤ 0.9949 - 2.986 * q + 1.56 * q ^ 2 := by
      have := sq_nonneg q
      linarith
    exact mul_nonneg (mul_nonneg (by linarith) this) (by linarith)
  have m := mul_le_mul_of_nonneg_left low F0
  refine lt_of_lt_of_le poly ?_
  nlinarith only [m]

lemma s15_w_PB1_25 {q : ℝ} (a : 0.25 ≤ q) (c : q ≤ 0.26) :
    (0.125:ℝ) ^ 2 * q ^ 2 * (0.966 - 2 * q) * (1 - (0.9949 - 2.986 * q + 1.56 * q ^ 2))
      < (0.371 + 0.125 * q) * (0.9949 - 2.986 * q + 1.56 * q ^ 2) * si_LB 0.125 q * (0.966 - q) := by
  have low : (0.004294:ℝ) * (1 + 5.212 * (q - 0.25)) ≤ si_LB 0.125 q := by
    have step := s15_w_step (e := 0.125) (S := 0.463) (n0 := 0.13) (H := si_HB 0.125) (q1 := 0.25) (q := q) (lam := 5.212)
      (Cu := 1.1036) (κ := 1 / 0.25) (by norm_num) (by norm_num) (by norm_num) (by norm_num) a (by linarith)
      (one_le_rpow (by norm_num) (by norm_num)) s15_w_C2.2 (show log (max 0.25 q / 0.40) - log (max 0.25 0.25 / 0.40)
        ≤ 1 / 0.25 * (q - 0.25) from by
      rw [max_eq_right (show 0.25 ≤ q by linarith), max_eq_right (show (0.25:ℝ) ≤ 0.25 by norm_num),
        log_div (by linarith : q ≠ 0) (by norm_num), log_div (by norm_num : (0.25:ℝ) ≠ 0) (by norm_num)]
      have h1 := log_le_sub_one_of_pos (div_pos (show 0 < q by linarith) (show (0:ℝ) < 0.25 by norm_num))
      rw [log_div (by linarith : q ≠ 0) (by norm_num)] at h1
      have e1 : q / 0.25 - 1 = 1 / 0.25 * (q - 0.25) := by ring
      linarith) (by norm_num) (by norm_num)
    have L1 := s15_w_LB1_25
    rw [si_LB, si_UB] at L1 ⊢
    have m1 := mul_le_mul_of_nonneg_right L1 (show 0 ≤ 1 + 5.212 * (q - 0.25) by linarith)
    refine m1.trans ?_
    have m2 := mul_le_mul_of_nonneg_left step (show (0:ℝ) ≤ 1.038 * 1.063 by norm_num)
    have m3 := mul_le_mul_of_nonneg_right m2 (exp_pos ((0.00754 + 0.0055 + 0.04 * (0.125 - 0.125)) / 0.125)).le
    refine le_trans (le_of_eq ?_) m3
    ring
  have t0 : 0 ≤ q - 0.25 := by linarith
  have t1 : 0 ≤ 0.26 - q := by linarith
  have poly : (0.125:ℝ) ^ 2 * q ^ 2 * (0.966 - 2 * q) * (1 - (0.9949 - 2.986 * q + 1.56 * q ^ 2))
      < (0.371 + 0.125 * q) * (0.9949 - 2.986 * q + 1.56 * q ^ 2) * (0.004294 * (1 + 5.212 * (q - 0.25))) * (0.966 - q) := by
    obtain ⟨t, rfl⟩ : ∃ t, q = 0.25 + 0.01 * t := ⟨(q - 0.25) / 0.01, by ring⟩
    have u0 : 0 ≤ t := by linarith
    have u1 : 0 ≤ 1 - t := by linarith
    nlinarith only [pow_nonneg u1 5, mul_nonneg u0 (pow_nonneg u1 4), mul_nonneg (pow_nonneg u0 2) (pow_nonneg u1 3),
      mul_nonneg (pow_nonneg u0 3) (pow_nonneg u1 2), mul_nonneg (pow_nonneg u0 4) u1, pow_nonneg u0 5]
  have F0 : 0 ≤ (0.371 + 0.125 * q) * (0.9949 - 2.986 * q + 1.56 * q ^ 2) * (0.966 - q) := by
    have : 0 ≤ 0.9949 - 2.986 * q + 1.56 * q ^ 2 := by
      have := sq_nonneg q
      linarith
    exact mul_nonneg (mul_nonneg (by linarith) this) (by linarith)
  have m := mul_le_mul_of_nonneg_left low F0
  refine lt_of_lt_of_le poly ?_
  nlinarith only [m]

lemma s15_w_PB1_26 {q : ℝ} (a : 0.26 ≤ q) (c : q ≤ 0.28) :
    (0.125:ℝ) ^ 2 * q ^ 2 * (0.961 - 2 * q) * (1 - (0.9949 - 2.986 * q + 1.59 * q ^ 2))
      < (0.371 + 0.125 * q) * (0.9949 - 2.986 * q + 1.59 * q ^ 2) * si_LB 0.125 q * (0.961 - q) := by
  have low : (0.004546:ℝ) * (1 + 5.483 * (q - 0.26)) ≤ si_LB 0.125 q := by
    have step := s15_w_step (e := 0.125) (S := 0.463) (n0 := 0.13) (H := si_HB 0.125) (q1 := 0.26) (q := q) (lam := 5.483)
      (Cu := 1.1036) (κ := 1 / 0.26) (by norm_num) (by norm_num) (by norm_num) (by norm_num) a (by linarith)
      (one_le_rpow (by norm_num) (by norm_num)) s15_w_C2.2 (show log (max 0.25 q / 0.40) - log (max 0.25 0.26 / 0.40)
        ≤ 1 / 0.26 * (q - 0.26) from by
      rw [max_eq_right (show 0.25 ≤ q by linarith), max_eq_right (show (0.25:ℝ) ≤ 0.26 by norm_num),
        log_div (by linarith : q ≠ 0) (by norm_num), log_div (by norm_num : (0.26:ℝ) ≠ 0) (by norm_num)]
      have h1 := log_le_sub_one_of_pos (div_pos (show 0 < q by linarith) (show (0:ℝ) < 0.26 by norm_num))
      rw [log_div (by linarith : q ≠ 0) (by norm_num)] at h1
      have e1 : q / 0.26 - 1 = 1 / 0.26 * (q - 0.26) := by ring
      linarith) (by norm_num) (by norm_num)
    have L1 := s15_w_LB1_26
    rw [si_LB, si_UB] at L1 ⊢
    have m1 := mul_le_mul_of_nonneg_right L1 (show 0 ≤ 1 + 5.483 * (q - 0.26) by linarith)
    refine m1.trans ?_
    have m2 := mul_le_mul_of_nonneg_left step (show (0:ℝ) ≤ 1.038 * 1.063 by norm_num)
    have m3 := mul_le_mul_of_nonneg_right m2 (exp_pos ((0.00754 + 0.0055 + 0.04 * (0.125 - 0.125)) / 0.125)).le
    refine le_trans (le_of_eq ?_) m3
    ring
  have t0 : 0 ≤ q - 0.26 := by linarith
  have t1 : 0 ≤ 0.28 - q := by linarith
  have poly : (0.125:ℝ) ^ 2 * q ^ 2 * (0.961 - 2 * q) * (1 - (0.9949 - 2.986 * q + 1.59 * q ^ 2))
      < (0.371 + 0.125 * q) * (0.9949 - 2.986 * q + 1.59 * q ^ 2) * (0.004546 * (1 + 5.483 * (q - 0.26))) * (0.961 - q) := by
    obtain ⟨t, rfl⟩ : ∃ t, q = 0.26 + 0.02 * t := ⟨(q - 0.26) / 0.02, by ring⟩
    have u0 : 0 ≤ t := by linarith
    have u1 : 0 ≤ 1 - t := by linarith
    nlinarith only [pow_nonneg u1 5, mul_nonneg u0 (pow_nonneg u1 4), mul_nonneg (pow_nonneg u0 2) (pow_nonneg u1 3),
      mul_nonneg (pow_nonneg u0 3) (pow_nonneg u1 2), mul_nonneg (pow_nonneg u0 4) u1, pow_nonneg u0 5]
  have F0 : 0 ≤ (0.371 + 0.125 * q) * (0.9949 - 2.986 * q + 1.59 * q ^ 2) * (0.961 - q) := by
    have : 0 ≤ 0.9949 - 2.986 * q + 1.59 * q ^ 2 := by
      have := sq_nonneg q
      linarith
    exact mul_nonneg (mul_nonneg (by linarith) this) (by linarith)
  have m := mul_le_mul_of_nonneg_left low F0
  refine lt_of_lt_of_le poly ?_
  nlinarith only [m]

lemma s15_w_PB2_low {q : ℝ} (qp : 0 < q) (q1 : q ≤ 0.20) :
    (0.15:ℝ) ^ 2 * q ^ 2 * (1.04 - 2 * q) * (1 - (0.9949 - 2.986 * q + 1.17 * q ^ 2))
      < 0.371 * (0.9949 - 2.986 * q + 1.17 * q ^ 2) * si_LB 0.15 q * (1.04 - q) := by
  have low : (0.005508:ℝ) * q ^ 2 ≤ 1.001 * 0.20 ^ 2 * si_LB 0.15 q := by
    have h := s15_w_low0 (e := 0.15) (S := 0.463) (n0 := 0.13) (H := si_HB 0.15) (q := q) (η := (0.00754 + 0.0055 + 0.04 * (0.15 - 0.125)) / 0.15) (q0 := 0.20)
      (Hu := 0.94993) (lu := -0.46999) (ℓ := 0.005508) (Cl := 1) (Cu := 1.1257) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) qp q1 (by norm_num) (by norm_num) (by norm_num) s15_w_C3.1 s15_w_C3.2 s15_w_HB2
      (s15_w_l25 qp (by linarith))
      (s15_w_mu (e := 0.15) (Cu := 1.1257) s15_w_C3.2 (by norm_num) (by norm_num) (by norm_num) s15_w_mu20_11257)
      (by norm_num) (by norm_num) s15_w_B2_q0
    rw [si_LB, si_UB]
    exact h
  have d : 0 ≤ 0.20 - q := by linarith
  have poly : (0.15:ℝ) ^ 2 * (1.04 - 2 * q) * (1 - (0.9949 - 2.986 * q + 1.17 * q ^ 2)) * (1.001 * 0.20 ^ 2)
      < 0.371 * (0.9949 - 2.986 * q + 1.17 * q ^ 2) * 0.005508 * (1.04 - q) := by
    nlinarith only [qp, d, pow_pos qp 3, mul_nonneg (pow_nonneg qp.le 2) d, mul_nonneg qp.le (pow_nonneg d 2),
      pow_nonneg d 3]
  have F0 : 0 ≤ 0.371 * (0.9949 - 2.986 * q + 1.17 * q ^ 2) * (1.04 - q) := by
    have : 0 ≤ 0.9949 - 2.986 * q + 1.17 * q ^ 2 := by
      have := sq_nonneg q
      linarith
    exact mul_nonneg (mul_nonneg (by norm_num) this) (by linarith)
  have m1 := mul_lt_mul_of_pos_right poly (pow_pos qp 2)
  have m2 := mul_le_mul_of_nonneg_left low F0
  have c : (0:ℝ) < 1.001 * 0.20 ^ 2 := by norm_num
  refine lt_of_mul_lt_mul_right ?_ c.le
  nlinarith only [m1, m2]

lemma s15_w_PB2_20 {q : ℝ} (a : 0.20 ≤ q) (c : q ≤ 0.22) :
    (0.15:ℝ) ^ 2 * q ^ 2 * (0.976 - 2 * q) * (1 - (0.9949 - 2.986 * q + 1.49 * q ^ 2))
      < (0.371 + 0.125 * q) * (0.9949 - 2.986 * q + 1.49 * q ^ 2) * si_LB 0.15 q * (0.976 - q) := by
  have low : (0.005536:ℝ) * (1 + 7.201 * (q - 0.20)) ≤ si_LB 0.15 q := by
    have step := s15_w_step (e := 0.15) (S := 0.463) (n0 := 0.13) (H := si_HB 0.15) (q1 := 0.20) (q := q) (lam := 7.201)
      (Cu := 1.1257) (κ := 0) (by norm_num) (by norm_num) (by norm_num) (by norm_num) a (by linarith)
      (one_le_rpow (by norm_num) (by norm_num)) s15_w_C3.2 (show log (max 0.25 q / 0.40) - log (max 0.25 0.20 / 0.40)
        ≤ 0 * (q - 0.20) from by
      rw [max_eq_left (show q ≤ 0.25 by linarith), max_eq_left (show (0.20:ℝ) ≤ 0.25 by norm_num), sub_self, zero_mul]) (by norm_num) (by norm_num)
    have L1 := s15_w_LB2_20
    rw [si_LB, si_UB] at L1 ⊢
    have m1 := mul_le_mul_of_nonneg_right L1 (show 0 ≤ 1 + 7.201 * (q - 0.20) by linarith)
    refine m1.trans ?_
    have m2 := mul_le_mul_of_nonneg_left step (show (0:ℝ) ≤ 1.038 * 1.063 by norm_num)
    have m3 := mul_le_mul_of_nonneg_right m2 (exp_pos ((0.00754 + 0.0055 + 0.04 * (0.15 - 0.125)) / 0.15)).le
    refine le_trans (le_of_eq ?_) m3
    ring
  have t0 : 0 ≤ q - 0.20 := by linarith
  have t1 : 0 ≤ 0.22 - q := by linarith
  have poly : (0.15:ℝ) ^ 2 * q ^ 2 * (0.976 - 2 * q) * (1 - (0.9949 - 2.986 * q + 1.49 * q ^ 2))
      < (0.371 + 0.125 * q) * (0.9949 - 2.986 * q + 1.49 * q ^ 2) * (0.005536 * (1 + 7.201 * (q - 0.20))) * (0.976 - q) := by
    obtain ⟨t, rfl⟩ : ∃ t, q = 0.20 + 0.02 * t := ⟨(q - 0.20) / 0.02, by ring⟩
    have u0 : 0 ≤ t := by linarith
    have u1 : 0 ≤ 1 - t := by linarith
    nlinarith only [pow_nonneg u1 5, mul_nonneg u0 (pow_nonneg u1 4), mul_nonneg (pow_nonneg u0 2) (pow_nonneg u1 3),
      mul_nonneg (pow_nonneg u0 3) (pow_nonneg u1 2), mul_nonneg (pow_nonneg u0 4) u1, pow_nonneg u0 5]
  have F0 : 0 ≤ (0.371 + 0.125 * q) * (0.9949 - 2.986 * q + 1.49 * q ^ 2) * (0.976 - q) := by
    have : 0 ≤ 0.9949 - 2.986 * q + 1.49 * q ^ 2 := by
      have := sq_nonneg q
      linarith
    exact mul_nonneg (mul_nonneg (by linarith) this) (by linarith)
  have m := mul_le_mul_of_nonneg_left low F0
  refine lt_of_lt_of_le poly ?_
  nlinarith only [m]

lemma s15_w_PB2_22 {q : ℝ} (a : 0.22 ≤ q) (c : q ≤ 0.24) :
    (0.15:ℝ) ^ 2 * q ^ 2 * (0.976 - 2 * q) * (1 - (0.9949 - 2.986 * q + 1.49 * q ^ 2))
      < (0.371 + 0.125 * q) * (0.9949 - 2.986 * q + 1.49 * q ^ 2) * si_LB 0.15 q * (0.976 - q) := by
  have low : (0.00644:ℝ) * (1 + 7.360 * (q - 0.22)) ≤ si_LB 0.15 q := by
    have step := s15_w_step (e := 0.15) (S := 0.463) (n0 := 0.13) (H := si_HB 0.15) (q1 := 0.22) (q := q) (lam := 7.360)
      (Cu := 1.1257) (κ := 0) (by norm_num) (by norm_num) (by norm_num) (by norm_num) a (by linarith)
      (one_le_rpow (by norm_num) (by norm_num)) s15_w_C3.2 (show log (max 0.25 q / 0.40) - log (max 0.25 0.22 / 0.40)
        ≤ 0 * (q - 0.22) from by
      rw [max_eq_left (show q ≤ 0.25 by linarith), max_eq_left (show (0.22:ℝ) ≤ 0.25 by norm_num), sub_self, zero_mul]) (by norm_num) (by norm_num)
    have L1 := s15_w_LB2_22
    rw [si_LB, si_UB] at L1 ⊢
    have m1 := mul_le_mul_of_nonneg_right L1 (show 0 ≤ 1 + 7.360 * (q - 0.22) by linarith)
    refine m1.trans ?_
    have m2 := mul_le_mul_of_nonneg_left step (show (0:ℝ) ≤ 1.038 * 1.063 by norm_num)
    have m3 := mul_le_mul_of_nonneg_right m2 (exp_pos ((0.00754 + 0.0055 + 0.04 * (0.15 - 0.125)) / 0.15)).le
    refine le_trans (le_of_eq ?_) m3
    ring
  have t0 : 0 ≤ q - 0.22 := by linarith
  have t1 : 0 ≤ 0.24 - q := by linarith
  have poly : (0.15:ℝ) ^ 2 * q ^ 2 * (0.976 - 2 * q) * (1 - (0.9949 - 2.986 * q + 1.49 * q ^ 2))
      < (0.371 + 0.125 * q) * (0.9949 - 2.986 * q + 1.49 * q ^ 2) * (0.00644 * (1 + 7.360 * (q - 0.22))) * (0.976 - q) := by
    obtain ⟨t, rfl⟩ : ∃ t, q = 0.22 + 0.02 * t := ⟨(q - 0.22) / 0.02, by ring⟩
    have u0 : 0 ≤ t := by linarith
    have u1 : 0 ≤ 1 - t := by linarith
    nlinarith only [pow_nonneg u1 5, mul_nonneg u0 (pow_nonneg u1 4), mul_nonneg (pow_nonneg u0 2) (pow_nonneg u1 3),
      mul_nonneg (pow_nonneg u0 3) (pow_nonneg u1 2), mul_nonneg (pow_nonneg u0 4) u1, pow_nonneg u0 5]
  have F0 : 0 ≤ (0.371 + 0.125 * q) * (0.9949 - 2.986 * q + 1.49 * q ^ 2) * (0.976 - q) := by
    have : 0 ≤ 0.9949 - 2.986 * q + 1.49 * q ^ 2 := by
      have := sq_nonneg q
      linarith
    exact mul_nonneg (mul_nonneg (by linarith) this) (by linarith)
  have m := mul_le_mul_of_nonneg_left low F0
  refine lt_of_lt_of_le poly ?_
  nlinarith only [m]

lemma s15_w_PB2_24 {q : ℝ} (a : 0.24 ≤ q) (c : q ≤ 0.25) :
    (0.15:ℝ) ^ 2 * q ^ 2 * (0.966 - 2 * q) * (1 - (0.9949 - 2.986 * q + 1.56 * q ^ 2))
      < (0.371 + 0.125 * q) * (0.9949 - 2.986 * q + 1.56 * q ^ 2) * si_LB 0.15 q * (0.966 - q) := by
  have low : (0.007522:ℝ) * (1 + 7.527 * (q - 0.24)) ≤ si_LB 0.15 q := by
    have step := s15_w_step (e := 0.15) (S := 0.463) (n0 := 0.13) (H := si_HB 0.15) (q1 := 0.24) (q := q) (lam := 7.527)
      (Cu := 1.1257) (κ := 0) (by norm_num) (by norm_num) (by norm_num) (by norm_num) a (by linarith)
      (one_le_rpow (by norm_num) (by norm_num)) s15_w_C3.2 (show log (max 0.25 q / 0.40) - log (max 0.25 0.24 / 0.40)
        ≤ 0 * (q - 0.24) from by
      rw [max_eq_left (show q ≤ 0.25 by linarith), max_eq_left (show (0.24:ℝ) ≤ 0.25 by norm_num), sub_self, zero_mul]) (by norm_num) (by norm_num)
    have L1 := s15_w_LB2_24
    rw [si_LB, si_UB] at L1 ⊢
    have m1 := mul_le_mul_of_nonneg_right L1 (show 0 ≤ 1 + 7.527 * (q - 0.24) by linarith)
    refine m1.trans ?_
    have m2 := mul_le_mul_of_nonneg_left step (show (0:ℝ) ≤ 1.038 * 1.063 by norm_num)
    have m3 := mul_le_mul_of_nonneg_right m2 (exp_pos ((0.00754 + 0.0055 + 0.04 * (0.15 - 0.125)) / 0.15)).le
    refine le_trans (le_of_eq ?_) m3
    ring
  have t0 : 0 ≤ q - 0.24 := by linarith
  have t1 : 0 ≤ 0.25 - q := by linarith
  have poly : (0.15:ℝ) ^ 2 * q ^ 2 * (0.966 - 2 * q) * (1 - (0.9949 - 2.986 * q + 1.56 * q ^ 2))
      < (0.371 + 0.125 * q) * (0.9949 - 2.986 * q + 1.56 * q ^ 2) * (0.007522 * (1 + 7.527 * (q - 0.24))) * (0.966 - q) := by
    obtain ⟨t, rfl⟩ : ∃ t, q = 0.24 + 0.01 * t := ⟨(q - 0.24) / 0.01, by ring⟩
    have u0 : 0 ≤ t := by linarith
    have u1 : 0 ≤ 1 - t := by linarith
    nlinarith only [pow_nonneg u1 5, mul_nonneg u0 (pow_nonneg u1 4), mul_nonneg (pow_nonneg u0 2) (pow_nonneg u1 3),
      mul_nonneg (pow_nonneg u0 3) (pow_nonneg u1 2), mul_nonneg (pow_nonneg u0 4) u1, pow_nonneg u0 5]
  have F0 : 0 ≤ (0.371 + 0.125 * q) * (0.9949 - 2.986 * q + 1.56 * q ^ 2) * (0.966 - q) := by
    have : 0 ≤ 0.9949 - 2.986 * q + 1.56 * q ^ 2 := by
      have := sq_nonneg q
      linarith
    exact mul_nonneg (mul_nonneg (by linarith) this) (by linarith)
  have m := mul_le_mul_of_nonneg_left low F0
  refine lt_of_lt_of_le poly ?_
  nlinarith only [m]

lemma s15_w_PB2_25 {q : ℝ} (a : 0.25 ≤ q) (c : q ≤ 0.26) :
    (0.15:ℝ) ^ 2 * q ^ 2 * (0.966 - 2 * q) * (1 - (0.9949 - 2.986 * q + 1.56 * q ^ 2))
      < (0.371 + 0.125 * q) * (0.9949 - 2.986 * q + 1.56 * q ^ 2) * si_LB 0.15 q * (0.966 - q) := by
  have low : (0.008141:ℝ) * (1 + 4.146 * (q - 0.25)) ≤ si_LB 0.15 q := by
    have step := s15_w_step (e := 0.15) (S := 0.463) (n0 := 0.13) (H := si_HB 0.15) (q1 := 0.25) (q := q) (lam := 4.146)
      (Cu := 1.1257) (κ := 1 / 0.25) (by norm_num) (by norm_num) (by norm_num) (by norm_num) a (by linarith)
      (one_le_rpow (by norm_num) (by norm_num)) s15_w_C3.2 (show log (max 0.25 q / 0.40) - log (max 0.25 0.25 / 0.40)
        ≤ 1 / 0.25 * (q - 0.25) from by
      rw [max_eq_right (show 0.25 ≤ q by linarith), max_eq_right (show (0.25:ℝ) ≤ 0.25 by norm_num),
        log_div (by linarith : q ≠ 0) (by norm_num), log_div (by norm_num : (0.25:ℝ) ≠ 0) (by norm_num)]
      have h1 := log_le_sub_one_of_pos (div_pos (show 0 < q by linarith) (show (0:ℝ) < 0.25 by norm_num))
      rw [log_div (by linarith : q ≠ 0) (by norm_num)] at h1
      have e1 : q / 0.25 - 1 = 1 / 0.25 * (q - 0.25) := by ring
      linarith) (by norm_num) (by norm_num)
    have L1 := s15_w_LB2_25
    rw [si_LB, si_UB] at L1 ⊢
    have m1 := mul_le_mul_of_nonneg_right L1 (show 0 ≤ 1 + 4.146 * (q - 0.25) by linarith)
    refine m1.trans ?_
    have m2 := mul_le_mul_of_nonneg_left step (show (0:ℝ) ≤ 1.038 * 1.063 by norm_num)
    have m3 := mul_le_mul_of_nonneg_right m2 (exp_pos ((0.00754 + 0.0055 + 0.04 * (0.15 - 0.125)) / 0.15)).le
    refine le_trans (le_of_eq ?_) m3
    ring
  have t0 : 0 ≤ q - 0.25 := by linarith
  have t1 : 0 ≤ 0.26 - q := by linarith
  have poly : (0.15:ℝ) ^ 2 * q ^ 2 * (0.966 - 2 * q) * (1 - (0.9949 - 2.986 * q + 1.56 * q ^ 2))
      < (0.371 + 0.125 * q) * (0.9949 - 2.986 * q + 1.56 * q ^ 2) * (0.008141 * (1 + 4.146 * (q - 0.25))) * (0.966 - q) := by
    obtain ⟨t, rfl⟩ : ∃ t, q = 0.25 + 0.01 * t := ⟨(q - 0.25) / 0.01, by ring⟩
    have u0 : 0 ≤ t := by linarith
    have u1 : 0 ≤ 1 - t := by linarith
    nlinarith only [pow_nonneg u1 5, mul_nonneg u0 (pow_nonneg u1 4), mul_nonneg (pow_nonneg u0 2) (pow_nonneg u1 3),
      mul_nonneg (pow_nonneg u0 3) (pow_nonneg u1 2), mul_nonneg (pow_nonneg u0 4) u1, pow_nonneg u0 5]
  have F0 : 0 ≤ (0.371 + 0.125 * q) * (0.9949 - 2.986 * q + 1.56 * q ^ 2) * (0.966 - q) := by
    have : 0 ≤ 0.9949 - 2.986 * q + 1.56 * q ^ 2 := by
      have := sq_nonneg q
      linarith
    exact mul_nonneg (mul_nonneg (by linarith) this) (by linarith)
  have m := mul_le_mul_of_nonneg_left low F0
  refine lt_of_lt_of_le poly ?_
  nlinarith only [m]

lemma s15_w_PB2_26 {q : ℝ} (a : 0.26 ≤ q) (c : q ≤ 0.28) :
    (0.15:ℝ) ^ 2 * q ^ 2 * (0.961 - 2 * q) * (1 - (0.9949 - 2.986 * q + 1.59 * q ^ 2))
      < (0.371 + 0.125 * q) * (0.9949 - 2.986 * q + 1.59 * q ^ 2) * si_LB 0.15 q * (0.961 - q) := by
  have low : (0.008526:ℝ) * (1 + 4.367 * (q - 0.26)) ≤ si_LB 0.15 q := by
    have step := s15_w_step (e := 0.15) (S := 0.463) (n0 := 0.13) (H := si_HB 0.15) (q1 := 0.26) (q := q) (lam := 4.367)
      (Cu := 1.1257) (κ := 1 / 0.26) (by norm_num) (by norm_num) (by norm_num) (by norm_num) a (by linarith)
      (one_le_rpow (by norm_num) (by norm_num)) s15_w_C3.2 (show log (max 0.25 q / 0.40) - log (max 0.25 0.26 / 0.40)
        ≤ 1 / 0.26 * (q - 0.26) from by
      rw [max_eq_right (show 0.25 ≤ q by linarith), max_eq_right (show (0.25:ℝ) ≤ 0.26 by norm_num),
        log_div (by linarith : q ≠ 0) (by norm_num), log_div (by norm_num : (0.26:ℝ) ≠ 0) (by norm_num)]
      have h1 := log_le_sub_one_of_pos (div_pos (show 0 < q by linarith) (show (0:ℝ) < 0.26 by norm_num))
      rw [log_div (by linarith : q ≠ 0) (by norm_num)] at h1
      have e1 : q / 0.26 - 1 = 1 / 0.26 * (q - 0.26) := by ring
      linarith) (by norm_num) (by norm_num)
    have L1 := s15_w_LB2_26
    rw [si_LB, si_UB] at L1 ⊢
    have m1 := mul_le_mul_of_nonneg_right L1 (show 0 ≤ 1 + 4.367 * (q - 0.26) by linarith)
    refine m1.trans ?_
    have m2 := mul_le_mul_of_nonneg_left step (show (0:ℝ) ≤ 1.038 * 1.063 by norm_num)
    have m3 := mul_le_mul_of_nonneg_right m2 (exp_pos ((0.00754 + 0.0055 + 0.04 * (0.15 - 0.125)) / 0.15)).le
    refine le_trans (le_of_eq ?_) m3
    ring
  have t0 : 0 ≤ q - 0.26 := by linarith
  have t1 : 0 ≤ 0.28 - q := by linarith
  have poly : (0.15:ℝ) ^ 2 * q ^ 2 * (0.961 - 2 * q) * (1 - (0.9949 - 2.986 * q + 1.59 * q ^ 2))
      < (0.371 + 0.125 * q) * (0.9949 - 2.986 * q + 1.59 * q ^ 2) * (0.008526 * (1 + 4.367 * (q - 0.26))) * (0.961 - q) := by
    obtain ⟨t, rfl⟩ : ∃ t, q = 0.26 + 0.02 * t := ⟨(q - 0.26) / 0.02, by ring⟩
    have u0 : 0 ≤ t := by linarith
    have u1 : 0 ≤ 1 - t := by linarith
    nlinarith only [pow_nonneg u1 5, mul_nonneg u0 (pow_nonneg u1 4), mul_nonneg (pow_nonneg u0 2) (pow_nonneg u1 3),
      mul_nonneg (pow_nonneg u0 3) (pow_nonneg u1 2), mul_nonneg (pow_nonneg u0 4) u1, pow_nonneg u0 5]
  have F0 : 0 ≤ (0.371 + 0.125 * q) * (0.9949 - 2.986 * q + 1.59 * q ^ 2) * (0.961 - q) := by
    have : 0 ≤ 0.9949 - 2.986 * q + 1.59 * q ^ 2 := by
      have := sq_nonneg q
      linarith
    exact mul_nonneg (mul_nonneg (by linarith) this) (by linarith)
  have m := mul_le_mul_of_nonneg_left low F0
  refine lt_of_lt_of_le poly ?_
  nlinarith only [m]

/-- from the two endpoints in `n` to the band, by log convexity of `n²/L` in `1/n` -/
lemma s15_w_conv {L : ℝ → ℝ} {yl yr n X Y : ℝ} (Lp : ∀ m, 0 < L m)
    (cv : ConvexOn ℝ (Set.Icc yl yr) (fun y => log ((1 / y) ^ 2 / L (1 / y)))) (yl0 : 0 < yl)
    (n0 : 0 < n) (a : yl ≤ 1 / n) (b : 1 / n ≤ yr) (X0 : 0 ≤ X)
    (h1 : (1 / yl) ^ 2 * X < Y * L (1 / yl)) (h2 : (1 / yr) ^ 2 * X < Y * L (1 / yr)) : n ^ 2 * X < Y * L n := by
  have yr0 : 0 < yr := lt_of_lt_of_le yl0 (a.trans b)
  have h := cv.le_max_of_mem_Icc (Set.left_mem_Icc.2 (a.trans b)) (Set.right_mem_Icc.2 (a.trans b))
    (show 1 / n ∈ Set.Icc yl yr from ⟨a, b⟩)
  simp only [one_div_one_div] at h
  have key : ∀ e : ℝ, 0 < e → e ^ 2 * X < Y * L e → log (n ^ 2 / L n) ≤ log (e ^ 2 / L e) → n ^ 2 * X < Y * L n := by
    intro e e0 he hle
    have r := (log_le_log_iff (div_pos (pow_pos n0 2) (Lp n)) (div_pos (pow_pos e0 2) (Lp e))).1 hle
    rw [div_le_div_iff₀ (Lp n) (Lp e)] at r
    have m1 := mul_le_mul_of_nonneg_right r X0
    have m2 := mul_lt_mul_of_pos_right he (Lp n)
    refine lt_of_mul_lt_mul_right ?_ (Lp e).le
    nlinarith only [m1, m2]
  rcases le_max_iff.1 h with c | c
  · exact key (1 / yl) (by positivity) h1 c
  · exact key (1 / yr) (by positivity) h2 c

/-- a row of the table: endpoint inequalities give `s15_num` -/
lemma s15_w_row {n q N e : ℝ} (n0 : 0.10 ≤ n) (n1 : n ≤ 0.15) (q0 : 0 < q) (q1 : q ≤ 0.28) (Nq : 0 < N - 2 * q)
    (F0 : 0 < 0.9949 - 2.986 * q + e * q ^ 2) (F1 : 0.9949 - 2.986 * q + e * q ^ 2 ≤ 1)
    (A1 : (0.1:ℝ) ^ 2 * q ^ 2 * (N - 2 * q) * (1 - (0.9949 - 2.986 * q + e * q ^ 2))
      < (0.371 + 0.1 * q) * (0.9949 - 2.986 * q + e * q ^ 2) * si_LA 0.1 q * (N - q))
    (A2 : (0.125:ℝ) ^ 2 * q ^ 2 * (N - 2 * q) * (1 - (0.9949 - 2.986 * q + e * q ^ 2))
      < (0.371 + 0.1 * q) * (0.9949 - 2.986 * q + e * q ^ 2) * si_LA 0.125 q * (N - q))
    (B1 : (0.125:ℝ) ^ 2 * q ^ 2 * (N - 2 * q) * (1 - (0.9949 - 2.986 * q + e * q ^ 2))
      < (0.371 + 0.125 * q) * (0.9949 - 2.986 * q + e * q ^ 2) * si_LB 0.125 q * (N - q))
    (B2 : (0.15:ℝ) ^ 2 * q ^ 2 * (N - 2 * q) * (1 - (0.9949 - 2.986 * q + e * q ^ 2))
      < (0.371 + 0.125 * q) * (0.9949 - 2.986 * q + e * q ^ 2) * si_LB 0.15 q * (N - q)) : s15_num n q N e := by
  unfold s15_num
  set F := 0.9949 - 2.986 * q + e * q ^ 2 with hF
  have Nq' : 0 < N - q := by linarith
  set X := q ^ 2 * (N - 2 * q) * (1 - F) / (N - q) with hX
  have X0 : 0 ≤ X := div_nonneg (mul_nonneg (mul_nonneg (sq_nonneg q) Nq.le) (by linarith)) Nq'.le
  have conv : ∀ m lo L : ℝ, m ^ 2 * q ^ 2 * (N - 2 * q) * (1 - F) < (0.371 + lo * q) * F * L * (N - q) →
      m ^ 2 * X < (0.371 + lo * q) * F * L := by
    intro m lo L h
    rw [hX, mul_div_assoc', div_lt_iff₀ Nq']
    linarith
  -- the coefficient `α + n q` is at least its value at the left end of the band
  have main : n ^ 2 * X < (0.371 + n * q) * F * s15_L n q := by
    have up : ∀ lo : ℝ, lo ≤ n → (0.371 + lo * q) * F * s15_L n q ≤ (0.371 + n * q) * F * s15_L n q := by
      intro lo h
      have Lp : 0 ≤ s15_L n q := by
        unfold s15_L
        split_ifs
        · exact (si_LA_pos _ _).le
        · exact (si_LB_pos _ _).le
      have := mul_le_mul_of_nonneg_right h q0.le
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith) F0.le) Lp
    have np : 0 < n := by linarith
    rcases le_or_gt n 0.125 with c | c
    · refine lt_of_lt_of_le ?_ (up 0.1 (by linarith))
      have e1 : s15_L n q = si_LA n q := by unfold s15_L; rw [if_pos c]
      rw [e1]
      refine s15_w_conv (L := fun m => si_LA m q) (yl := 8) (yr := 10) (fun m => si_LA_pos m q)
        (si_convA q0.le (by linarith)) (by norm_num) np ?_ ?_ X0 ?_ ?_
      · rw [le_div_iff₀ np]; linarith
      · rw [div_le_iff₀ np]; linarith
      · rw [show (1:ℝ) / 8 = 0.125 by norm_num]; exact conv _ _ _ A2
      · rw [show (1:ℝ) / 10 = 0.1 by norm_num]; exact conv _ _ _ A1
    · refine lt_of_lt_of_le ?_ (up 0.125 c.le)
      have e1 : s15_L n q = si_LB n q := by unfold s15_L; rw [if_neg (not_le.2 c)]
      rw [e1]
      refine s15_w_conv (L := fun m => si_LB m q) (yl := 20 / 3) (yr := 8) (fun m => si_LB_pos m q)
        (si_convB q0.le (by linarith)) (by norm_num) np ?_ ?_ X0 ?_ ?_
      · rw [le_div_iff₀ np]; linarith
      · rw [div_le_iff₀ np]; linarith
      · rw [show (1:ℝ) / (20 / 3) = 0.15 by norm_num]; exact conv _ _ _ B2
      · rw [show (1:ℝ) / 8 = 0.125 by norm_num]; exact conv _ _ _ B1
  have e2 : (n * q) ^ 2 * ((N - 2 * q) / (N - q)) * (1 - F) = n ^ 2 * X := by rw [hX]; ring
  rw [e2]
  exact main

lemma s15_low_num1 {n q : ℝ} (n0 : 0.10 ≤ n) (n1 : n ≤ 0.15) (q0 : 0 < q) (q1 : q ≤ 0.20) :
    s15_num n q 1.04 1.17 := by
  have qp : 0 < q := by linarith
  have F0 : 0 < 0.9949 - 2.986 * q + 1.17 * q ^ 2 := by
    have := sq_nonneg q
    linarith
  have F1 : 0.9949 - 2.986 * q + 1.17 * q ^ 2 ≤ 1 := by
    have := mul_le_mul_of_nonneg_left (show q ≤ 0.28 by linarith) qp.le
    nlinarith only [this, qp]
  have half : ∀ m lo L : ℝ, 0 ≤ lo → 0 ≤ L → m ^ 2 * q ^ 2 * (1.04 - 2 * q) * (1 - (0.9949 - 2.986 * q + 1.17 * q ^ 2))
        < 0.371 * (0.9949 - 2.986 * q + 1.17 * q ^ 2) * L * (1.04 - q) →
      m ^ 2 * q ^ 2 * (1.04 - 2 * q) * (1 - (0.9949 - 2.986 * q + 1.17 * q ^ 2))
        < (0.371 + lo * q) * (0.9949 - 2.986 * q + 1.17 * q ^ 2) * L * (1.04 - q) := by
    intro m lo L l0 L0 h
    refine h.trans_le (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ F0.le) L0)
      (by linarith))
    have := mul_nonneg l0 qp.le
    linarith
  exact s15_w_row n0 n1 qp (by linarith) (by linarith) F0 F1
    (half _ _ _ (by norm_num) (si_LA_pos _ _).le (s15_w_PA1_low qp q1))
    (half _ _ _ (by norm_num) (si_LA_pos _ _).le (s15_w_PA2_low qp q1))
    (half _ _ _ (by norm_num) (si_LB_pos _ _).le (s15_w_PB1_low qp q1))
    (half _ _ _ (by norm_num) (si_LB_pos _ _).le (s15_w_PB2_low qp q1))

lemma s15_low_num2 {n q : ℝ} (n0 : 0.10 ≤ n) (n1 : n ≤ 0.15) (q0 : 0.20 ≤ q) (q1 : q ≤ 0.24) :
    s15_num n q 0.976 1.49 := by
  have qp : 0 < q := by linarith
  have F0 : 0 < 0.9949 - 2.986 * q + 1.49 * q ^ 2 := by
    have := sq_nonneg q
    linarith
  have F1 : 0.9949 - 2.986 * q + 1.49 * q ^ 2 ≤ 1 := by
    have := mul_le_mul_of_nonneg_left (show q ≤ 0.28 by linarith) qp.le
    nlinarith only [this, qp]
  rcases le_total q 0.22 with m | m
  · have a : 0.20 ≤ q := q0
    have c : q ≤ 0.22 := m
    exact s15_w_row n0 n1 qp (by linarith) (by linarith) F0 F1 (s15_w_PA1_20 a c) (s15_w_PA2_20 a c) (s15_w_PB1_20 a c) (s15_w_PB2_20 a c)
  · have a : 0.22 ≤ q := m
    have c : q ≤ 0.24 := q1
    exact s15_w_row n0 n1 qp (by linarith) (by linarith) F0 F1 (s15_w_PA1_22 a c) (s15_w_PA2_22 a c) (s15_w_PB1_22 a c) (s15_w_PB2_22 a c)

lemma s15_low_num3 {n q : ℝ} (n0 : 0.10 ≤ n) (n1 : n ≤ 0.15) (q0 : 0.24 ≤ q) (q1 : q ≤ 0.26) :
    s15_num n q 0.966 1.56 := by
  have qp : 0 < q := by linarith
  have F0 : 0 < 0.9949 - 2.986 * q + 1.56 * q ^ 2 := by
    have := sq_nonneg q
    linarith
  have F1 : 0.9949 - 2.986 * q + 1.56 * q ^ 2 ≤ 1 := by
    have := mul_le_mul_of_nonneg_left (show q ≤ 0.28 by linarith) qp.le
    nlinarith only [this, qp]
  rcases le_total q 0.25 with m | m
  · have a : 0.24 ≤ q := q0
    have c : q ≤ 0.25 := m
    exact s15_w_row n0 n1 qp (by linarith) (by linarith) F0 F1 (s15_w_PA1_24 a c) (s15_w_PA2_24 a c) (s15_w_PB1_24 a c) (s15_w_PB2_24 a c)
  · have a : 0.25 ≤ q := m
    have c : q ≤ 0.26 := q1
    exact s15_w_row n0 n1 qp (by linarith) (by linarith) F0 F1 (s15_w_PA1_25 a c) (s15_w_PA2_25 a c) (s15_w_PB1_25 a c) (s15_w_PB2_25 a c)

lemma s15_low_num4 {n q : ℝ} (n0 : 0.10 ≤ n) (n1 : n ≤ 0.15) (q0 : 0.26 ≤ q) (q1 : q ≤ 0.28) :
    s15_num n q 0.961 1.59 := by
  have qp : 0 < q := by linarith
  have F0 : 0 < 0.9949 - 2.986 * q + 1.59 * q ^ 2 := by
    have := sq_nonneg q
    linarith
  have F1 : 0.9949 - 2.986 * q + 1.59 * q ^ 2 ≤ 1 := by
    have := mul_le_mul_of_nonneg_left (show q ≤ 0.28 by linarith) qp.le
    nlinarith only [this, qp]
  have a : 0.26 ≤ q := q0
  have c : q ≤ 0.28 := q1
  exact s15_w_row n0 n1 qp (by linarith) (by linarith) F0 F1 (s15_w_PA1_26 a c) (s15_w_PA2_26 a c) (s15_w_PB1_26 a c) (s15_w_PB2_26 a c)

end Smol1
