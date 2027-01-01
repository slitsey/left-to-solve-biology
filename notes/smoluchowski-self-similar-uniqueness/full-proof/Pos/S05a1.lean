import Pos.S05a
/-! S05, ASCENT-END row one: second passage and the past comparison (PAPER.md 6737-6791). -/
open MeasureTheory Set Filter Topology Real Bio.smoluchowski_self_similar_uniqueness
namespace Smol1
noncomputable section

/-! ## §2 the peak -/
lemma s05_blog {b : ℝ} (b0 : 0 < b) : b * log (0.106 / b) ≤ 0.039 := by
  have h := log_le_sub_one_of_pos (show 0 < 0.106 / b / exp 1 by positivity)
  rw [log_div (by positivity) (exp_pos 1).ne', log_exp] at h
  have := mul_le_mul_of_nonneg_left h b0.le
  have e : b * (0.106 / b / exp 1 - 1) = 0.106 / exp 1 - b := by field_simp
  have h2 : 0.106 / exp 1 ≤ 0.039 := by
    rw [div_le_iff₀ (exp_pos 1)]; linarith [exp_one_gt_d9]
  linarith

lemma s05_l212 : 0.7514 ≤ log (0.106 / 0.05) ∧ log (0.106 / 0.05) ≤ 0.7515 := by
  have e : log (0.106 / 0.05) = log (1 - 0.47 / 0.5 + 1) + 0 ∨ True := Or.inr trivial
  have e1 : log (0.106 / 0.05) = log 2 - log (1 - 0.06 / 1.06) := by
    rw [← log_div (by norm_num) (by norm_num)]; norm_num
  have h := s05_lg (x := 0.06 / 1.06) (by norm_num) (by norm_num) 5
  norm_num [Finset.sum_range_succ] at h e1
  obtain ⟨a, c⟩ := s05_l2
  constructor <;> linarith [h.1, h.2]

lemma s05_M {n b : ℝ} (n0 : 0 < n) (n1 : n ≤ 0.05) (b0 : 0 < b) (bn : b ≤ n) :
    0.48 < Mx n b ∧ Mx n b ≤ 0.606 - 2.38 * b := by
  have l := s05_l212
  have b1 : b ≤ 0.05 := by linarith
  have lb : log (0.106 / 0.05) ≤ log (0.106 / b) :=
    log_le_log (by norm_num) (div_le_div_of_nonneg_left (by norm_num) b0 b1)
  have ln : log (0.106 / 0.05) ≤ log (0.106 / n) :=
    log_le_log (by norm_num) (div_le_div_of_nonneg_left (by norm_num) n0 n1)
  have eb : log (0.106 / b) = log (0.106 / n) + log (n / b) := by
    rw [← log_mul (by positivity) (by positivity)]; congr 1; field_simp
  have en : log (0.106 / n) = log (0.106 / 0.05) + log (0.05 / n) := by
    rw [← log_mul (by norm_num) (by positivity)]; congr 1; field_simp
  unfold Mx
  constructor
  · have h1 := log_le_sub_one_of_pos (div_pos n0 b0)
    have h2 := log_le_sub_one_of_pos (div_pos (show (0:ℝ) < 0.05 by norm_num) n0)
    have m1 := mul_le_mul_of_nonneg_left h1 b0.le
    have m2 := mul_le_mul_of_nonneg_left h2 n0.le
    have e1 : b * (n / b - 1) = n - b := by field_simp
    have e2 : n * (0.05 / n - 1) = 0.05 - n := by field_simp
    -- `M(n,b) ≥ M(n,n) ≥ M(.05,.05)`
    have s1 : 0 ≤ (n - b) * (log (0.106 / n) + 0.63) :=
      mul_nonneg (by linarith) (by linarith [l.1])
    have s2 : 0 ≤ (0.05 - n) * (log (0.106 / 0.05) + 0.11) :=
      mul_nonneg (by linarith) (by linarith [l.1])
    have nL : n * log (0.106 / n) ≤ n * log (0.106 / 0.05) + (0.05 - n) := by
      rw [en]; linarith
    rw [eb]
    linarith [l.2]
  · have := mul_le_mul_of_nonneg_left (le_trans l.1 lb) b0.le
    linarith

set_option maxHeartbeats 400000 in
/-- the function `H - L < 0`, row one -/
lemma s05_peak_num {n b M Q μ : ℝ} (n0 : 0 < n) (n1 : n ≤ 0.05) (b0 : 0 < b) (bn : b < n)
    (hM : M = Mx n b) (hQ : Q = 0.258 + 0.37 * (0.05 - b) - 0.45 * (0.05 - n)) (hμ : μ = 1.65 * b) :
    1 / 0.948 * log (0.952 / ((1 + 0.948 * μ) * (0.952 - 0.948 * Q))) - μ * log (Q * (1 + 0.948 * μ) / (μ * 0.952))
      < (1 - n) * log ((1 - 0.4) / (1 - M)) - n * log (M / 0.4) - 0.0015 := by
  have b1 : b ≤ 0.05 := by linarith
  have t0 : 0 ≤ 0.05 - n := by linarith
  obtain ⟨M0, M1⟩ := s05_M n0 n1 b0 bn.le
  rw [← hM] at M0 M1
  have bl := s05_blog b0
  have lg0 : 0 ≤ log (0.106 / b) := log_nonneg (by rw [le_div_iff₀ b0]; linarith)
  have μ0 : 0 < μ := by rw [hμ]; positivity
  have Q254 : 0.254 ≤ Q := by rw [hQ]; linarith
  have Qu : Q ≤ 0.2765 := by rw [hQ]; linarith
  have eQ : 0.2765 - Q = 0.37 * b + 0.45 * (0.05 - n) := by rw [hQ]; ring
  have TQ : 0 < 0.952 - 0.948 * Q := by linarith
  have y0 : 0 < 1 + 0.948 * μ := by linarith
  have M1' : 0 < 1 - M := by linarith
  -- the first term of `H`
  have f1 : 1 / 0.948 * log (0.952 / (0.952 - 0.948 * Q)) ≤ 0.340 - (0.2765 - Q) / (0.952 - 0.948 * 0.254) := by
    have A0 : (0:ℝ) < 0.952 - 0.948 * 0.2765 := by norm_num
    have val : log (0.952 / (0.952 - 0.948 * 0.2765)) ≤ 0.340 * 0.948 := by
      rw [log_div (by norm_num) A0.ne']
      have h1 := (s05_lg (x := 0.048) (by norm_num) (by norm_num) 4).2
      have h2 := (s05_lg (x := 0.310122) (by norm_num) (by norm_num) 10).1
      norm_num [Finset.sum_range_succ] at h1 h2 ⊢
      linarith
    have e1 : log (0.952 / (0.952 - 0.948 * Q)) = log (0.952 / (0.952 - 0.948 * 0.2765))
        - log ((0.952 - 0.948 * Q) / (0.952 - 0.948 * 0.2765)) := by
      rw [log_div (by norm_num) TQ.ne', log_div (by norm_num) A0.ne', log_div TQ.ne' A0.ne']; ring
    have h := one_sub_inv_le_log_of_pos (div_pos TQ A0)
    have e2 : 1 - ((0.952 - 0.948 * Q) / (0.952 - 0.948 * 0.2765))⁻¹
        = 0.948 * (0.2765 - Q) / (0.952 - 0.948 * Q) := by
      rw [inv_div]; field_simp; ring
    have h3 : 0.948 * (0.2765 - Q) / (0.952 - 0.948 * 0.254) ≤ 0.948 * (0.2765 - Q) / (0.952 - 0.948 * Q) :=
      div_le_div_of_nonneg_left (by linarith) TQ (by linarith)
    have e3 : 0.948 * (0.2765 - Q) / (0.952 - 0.948 * 0.254)
        = 0.948 * ((0.2765 - Q) / (0.952 - 0.948 * 0.254)) := by ring
    rw [e1]; linarith
  have f2 : μ ≤ (1 / 0.948 + μ) * log (1 + 0.948 * μ) := by
    have h := one_sub_inv_le_log_of_pos y0
    have m := mul_le_mul_of_nonneg_left h (show 0 ≤ (1 + 0.948 * μ) / 0.948 by positivity)
    have e1 : (1 + 0.948 * μ) / 0.948 * (1 - (1 + 0.948 * μ)⁻¹) = μ := by field_simp; ring
    have e2 : (1 + 0.948 * μ) / 0.948 = 1 / 0.948 + μ := by ring
    rw [e1, e2] at m; exact m
  have f3 : 0.69 * b + 1.65 * b * log (0.106 / b) ≤ μ * log (Q / (μ * 0.952)) := by
    have e1 : log (Q / (μ * 0.952)) = log (Q / (1.65 * 0.106 * 0.952)) + log (0.106 / b) := by
      rw [← log_mul (by positivity) (by positivity), hμ]; congr 1; field_simp
    have h : 0.69 / 1.65 ≤ log (Q / (1.65 * 0.106 * 0.952)) := by
      have h1 : (1.52547:ℝ) ≤ Q / (1.65 * 0.106 * 0.952) := by
        rw [le_div_iff₀ (by norm_num)]; linarith
      have h2 : (0.4182:ℝ) ≤ log 1.52547 := by
        have e2 : log (1.52547:ℝ) = -log (1 - 0.344464) + log (1.52547 * (1 - 0.344464)) := by
          rw [log_mul (by norm_num) (by norm_num)]; ring
        have h3 := (s05_lg (x := 0.344464) (by norm_num) (by norm_num) 8).2
        have h4 : -0.0001 ≤ log (1.52547 * (1 - 0.344464)) := by
          have h5 := one_sub_inv_le_log_of_pos (show (0:ℝ) < 1.52547 * (1 - 0.344464) by norm_num)
          refine le_trans ?_ h5; norm_num
        norm_num [Finset.sum_range_succ] at h3 h4 e2 ⊢; linarith
      refine le_trans ?_ (h2.trans (log_le_log (by norm_num) h1))
      norm_num
    rw [e1, hμ]
    have := mul_le_mul_of_nonneg_left h (show 0 ≤ 1.65 * b by positivity)
    rw [← hμ] at this ⊢
    have e3 : μ * (0.69 / 1.65) = 0.69 * b := by rw [hμ]; ring
    linear_combination this - e3
  -- `H`
  have eH : 1 / 0.948 * log (0.952 / ((1 + 0.948 * μ) * (0.952 - 0.948 * Q))) - μ * log (Q * (1 + 0.948 * μ) / (μ * 0.952))
      = 1 / 0.948 * log (0.952 / (0.952 - 0.948 * Q)) - (1 / 0.948 + μ) * log (1 + 0.948 * μ)
        - μ * log (Q / (μ * 0.952)) := by
    have Q0 : Q ≠ 0 := by linarith
    have c : μ * 0.952 ≠ 0 := (mul_pos μ0 (by norm_num)).ne'
    rw [log_div (by norm_num : (0.952:ℝ) ≠ 0) (mul_ne_zero y0.ne' TQ.ne'), log_mul y0.ne' TQ.ne',
      log_div (mul_ne_zero Q0 y0.ne') c, log_mul Q0 y0.ne', log_div (by norm_num : (0.952:ℝ) ≠ 0) TQ.ne', log_div Q0 c]
    ring
  have Hb : 1 / 0.948 * log (0.952 / ((1 + 0.948 * μ) * (0.952 - 0.948 * Q))) - μ * log (Q * (1 + 0.948 * μ) / (μ * 0.952))
      ≤ 0.340 - 0.519 * b - 0.632 * (0.05 - n) - 1.65 * b - 0.69 * b - 1.65 * b * log (0.106 / b) := by
    have d : 0.519 * b + 0.632 * (0.05 - n) ≤ (0.2765 - Q) / (0.952 - 0.948 * 0.254) := by
      rw [le_div_iff₀ (by norm_num), eQ]; linarith
    rw [eH]; rw [hμ] at f2 f3 ⊢; linarith
  -- `L`
  have l12 : 0.18232 ≤ log 1.2 ∧ log 1.25 ≤ 0.223144 := by
    have e1 : log (1.2:ℝ) = -log (1 - 1 / 6) := by rw [← log_inv]; norm_num
    have e2 : log (1.25:ℝ) = -log 0.8 := by rw [← log_inv]; norm_num
    have h := (s05_lg (x := 1/6) (by norm_num) (by norm_num) 8).2
    norm_num [Finset.sum_range_succ] at h e1
    exact ⟨by linarith, by linarith [s05_l08.1]⟩
  have lt32 : 0.32 ≤ log ((1 - 0.4) / (1 - M)) + log (M / 0.4) := by
    rw [← log_mul (div_ne_zero (by norm_num) M1'.ne') (div_ne_zero (by linarith) (by norm_num))]
    have h : (1.38:ℝ) ≤ (1 - 0.4) / (1 - M) * (M / 0.4) := by
      rw [div_mul_div_comm, le_div_iff₀ (mul_pos M1' (by norm_num))]; linarith
    have h2 : (0.32:ℝ) ≤ log 1.38 := by
      have e1 : log (1.38:ℝ) = log 2 + log (1 - 0.31) := by
        rw [← log_mul (by norm_num) (by norm_num)]; norm_num
      have h3 := (s05_lg (x := 0.31) (by norm_num) (by norm_num) 8).1
      norm_num [Finset.sum_range_succ] at h3 e1
      linarith [s05_l2.1]
    exact h2.trans (log_le_log (by norm_num) h)
  have c1 : 2 * (M - 0.5) + log 1.2 ≤ log ((1 - 0.4) / (1 - M)) := by
    have e1 : log ((1 - 0.4) / (1 - M)) = log 1.2 - log (2 * (1 - M)) := by
      rw [← log_div (by norm_num) (by positivity)]; congr 1; field_simp; ring
    have := log_le_sub_one_of_pos (show 0 < 2 * (1 - M) by linarith)
    rw [e1]; linarith
  have c2 : log (M / 0.4) ≤ log 1.25 + (2 * M - 1) := by
    have e1 : log (M / 0.4) = log 1.25 + log (2 * M) := by
      rw [← log_mul (by norm_num) (by linarith : (2 * M) ≠ 0)]; congr 1; ring
    have := log_le_sub_one_of_pos (show 0 < 2 * M by linarith)
    rw [e1]; linarith
  have Lb : 0.3513 - 2.934 * b - 1.80 * b * log (0.106 / b) - 0.616 * (0.05 - n)
      ≤ (1 - n) * log ((1 - 0.4) / (1 - M)) - n * log (M / 0.4) - 0.0015 := by
    have e1 : (1 - n) * log ((1 - 0.4) / (1 - M)) - n * log (M / 0.4)
        = 0.95 * log ((1 - 0.4) / (1 - M)) - 0.05 * log (M / 0.4)
          + (0.05 - n) * (log ((1 - 0.4) / (1 - M)) + log (M / 0.4)) := by ring
    have m := mul_le_mul_of_nonneg_left lt32 t0
    have eM : M - 0.5 = 0.106 - 1.63 * b - b * log (0.106 / b) - 0.52 * (0.05 - n) := by rw [hM]; unfold Mx; ring
    rw [e1]; linarith [l12.1, l12.2]
  have := mul_nonneg b0.le lg0
  linarith

/-- ASCENT-END §2, row one -/
theorem s05_peak {a b : ℝ} {φ : ℝ → ℝ} (hb : 0 < b) (hab : b < a) (hs : a + b < 1) (ha : 0.95 ≤ a) (p : Pr a b φ) :
    ∀ t, Pp a b (dens φ) t < Mx (1 - a) b := by
  have hQ := s05_first hb hab hs ha p
  obtain ⟨n, hn⟩ : ∃ y, y = 1 - a := ⟨_, rfl⟩
  have n0 : 0 < n := by linarith
  have n1 : n ≤ 0.05 := by linarith
  have bn : b < n := by linarith
  have b1 : b ≤ 0.05 := by linarith
  have m0 : 0 < 1 - b := by linarith
  rw [← hn] at hQ ⊢
  obtain ⟨M0, M1⟩ := s05_M n0 n1 hb bn.le
  obtain ⟨W1, W2⟩ := s05_W4 hb.le b1
  set Q := 0.258 + 0.37 * (0.05 - b) - 0.45 * (0.05 - n) with eQ
  have Q254 : 0.254 ≤ Q := by rw [eQ]; linarith
  have Qu : Q ≤ 0.2765 := by rw [eQ]; linarith
  have rr : n / (1 - b) ≤ 1 / 19 := by rw [div_le_iff₀ m0]; linarith
  have r0 : 0 ≤ n / (1 - b) := div_nonneg n0.le m0.le
  have main := ps_peak hb hab hs p (v := 0.4) (M := Mx n b) (P1 := 0.435) (P2 := 0.44) (ρ := 0.0045)
    (μ := 1.65 * b) (T := 0.952) (α := 0.948) (Q := Q) (w1 := 0.3953) (e1 := 1 / 19) (loss := 0.0015)
  simp only [] at main
  rw [← hn] at main
  refine main (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by linarith) (by linarith) (by linarith)
    (by norm_num) (by linarith) (by norm_num) W1 (by norm_num) ?_ ?_ (by positivity) ?_ (by norm_num) (by norm_num)
    (by linarith) ?_ ?_ (by norm_num) hQ ?_
  · rw [div_le_iff₀ m0]; linarith
  · have hx : (0.92:ℝ) ≤ 2 * 0.4 / (1 - 0.3953 / 3) := by norm_num
    have h1 : (0.92:ℝ) ^ (1 / 19 : ℝ) ≤ (2 * 0.4 / (1 - 0.3953 / 3)) ^ (1 / 19 : ℝ) :=
      rpow_le_rpow (by norm_num) hx (by norm_num)
    have h2 : 0.99 ≤ (0.92:ℝ) ^ (1 / 19 : ℝ) := by
      rw [rpow_def_of_pos (by norm_num)]
      have h3 := one_sub_inv_le_log_of_pos (show (0:ℝ) < 0.92 by norm_num)
      have h4 := add_one_le_exp (log (0.92:ℝ) * (1 / 19))
      have h5 : (-0.09 : ℝ) ≤ log 0.92 := le_trans (by norm_num) h3
      linarith
    linarith
  · rw [le_div_iff₀ (by norm_num)]; linarith
  · rw [div_le_iff₀ (by positivity)]
    have : 0.258 ≤ Q ∨ Q < 0.258 := le_or_gt _ _
    have := mul_le_mul_of_nonneg_left Q254 (show 0 ≤ 1 + 0.948 * (1.65 * b) by positivity)
    nlinarith
  · intro x hx
    obtain ⟨x0, x1⟩ := hx
    have xQ : x ≤ 0.2765 := x1.trans Qu
    have vR : 0.952 ≤ (0.4:ℝ) ^ (1 / 19 : ℝ) := by
      rw [rpow_def_of_pos (by norm_num), ← log_le_iff_le_exp (by norm_num)]
      have h := (s05_lg (x := 0.048) (by norm_num) (by norm_num) 4).2
      norm_num [Finset.sum_range_succ] at h
      have : log (0.952:ℝ) ≤ -0.049 := by rw [show (0.952:ℝ) = 119/125 by norm_num]; linarith
      linarith [s05_l04.1]
    have e1 : (0.4:ℝ) ^ (n / (1 - b)) = (0.4:ℝ) ^ (1 / 19 : ℝ) * exp (-log 0.4 * (1 / 19 - n / (1 - b))) := by
      rw [rpow_def_of_pos (by norm_num), rpow_def_of_pos (by norm_num), ← exp_add]; congr 1; ring
    have h2 := add_one_le_exp (-log 0.4 * (1 / 19 - n / (1 - b)))
    have h3 := mul_le_mul_of_nonneg_left h2 (rpow_pos_of_pos (show (0:ℝ) < 0.4 by norm_num) (1 / 19)).le
    have h4 : x ≤ (0.4:ℝ) ^ (1 / 19 : ℝ) * -log 0.4 := by
      have := mul_le_mul vR (show 0.9 ≤ -log 0.4 by linarith [s05_l04.2]) (by norm_num) (by positivity)
      linarith
    have h5 := mul_le_mul_of_nonneg_right h4 (sub_nonneg.2 rr)
    rw [e1]
    have : (1 - n / (1 - b)) * x = 18 / 19 * x + (1 / 19 - n / (1 - b)) * x := by ring
    linear_combination h3 + h5 + vR + 0.948 * 0 + (mul_le_mul_of_nonneg_right (show (18/19:ℝ) ≤ 0.948 by norm_num) x0) - this
  · exact s05_peak_num n0 n1 hb bn rfl eQ rfl

/-! ## §3 the past comparison -/
/-- `w = ∫ x^b ed(sx) / p_b`-form, and `H = p_a p_b s²` is `∫ ed(sx)` -/
lemma s05_w {a b : ℝ} {φ : ℝ → ℝ} (hb : 0 < b) (hab : b < a) (hs : a + b < 1) (p : Pr a b φ) (t : ℝ) :
    Integrable (fun x => ed (exp t * x) * x ^ b) (dens φ) ∧
    sl b (dens φ) t * Tr (dens φ) b (exp t) = ∫ x, ed (exp t * x) * x ^ b ∂(dens φ) ∧
    (∫ x, ed (exp t * x) ∂(dens φ)) = Tr (dens φ) a (exp t) * Tr (dens φ) b (exp t) ∧
    0 < Tr (dens φ) a (exp t) ∧ 0 < Tr (dens φ) b (exp t) := by
  have P := p.wp
  have m : ∀ q, 1 ≤ q → q ≤ 3 → HasMom (dens φ) q := fun q => ad_mom hb hab hs P
  have a0 : 0 < a := hb.trans hab
  have ia := m (1 + a) (by linarith) (by linarith)
  have ib := m (1 + b) (by linarith) (by linarith)
  have s0 := exp_pos t
  have A0 := ra_tr_pos P s0 ia
  have B0 := ra_tr_pos P s0 ib
  have h := ed_int P.pos s0 ib
  refine ⟨h.1, ?_, transform_eq P ia ib s0, A0, B0⟩
  rw [h.2, ad_sl b]
  change (1 - exp t * Td (dens φ) b (exp t) / Tr (dens φ) b (exp t)) * Tr (dens φ) b (exp t) = _
  field_simp

/-- `w → 0` on the far left -/
lemma s05_wlim {a b c : ℝ} {φ : ℝ → ℝ} (hb : 0 < b) (hab : b < a) (hs : a + b < 1) (p : Pr a b φ) (c0 : 0 < c) :
    ∃ s0, ∀ r ≤ s0, sl b (dens φ) r < c := by
  have P := p.wp
  have m : ∀ q, 1 ≤ q → q ≤ 3 → HasMom (dens φ) q := fun q => ad_mom hb hab hs P
  have a0 : 0 < a := hb.trans hab
  have ib := m (1 + b) (by linarith) (by linarith)
  have lim : Tendsto (fun s => ∫ x, ed (s * x) * x ^ b / s ∂(dens φ)) (𝓝[>] 0) (𝓝 (∫ _x, (0:ℝ) ∂(dens φ))) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun x => x ^ (1 + b)) ?_ ?_ ib ?_
    · exact Eventually.of_forall fun s => (by unfold ed; fun_prop : Measurable fun x : ℝ => ed (s * x) * x ^ b / s).aestronglyMeasurable
    · refine eventually_nhdsWithin_of_forall fun s (s0 : 0 < s) => P.pos.mono fun x x0 => ?_
      have h := ed_le (mul_pos s0 x0)
      have xb := rpow_pos_of_pos x0 b
      rw [Real.norm_of_nonneg (div_nonneg (mul_nonneg h.1 xb.le) s0.le), div_le_iff₀ s0, rpow_add x0, rpow_one]
      have := mul_le_mul_of_nonneg_right h.2.1 xb.le
      linear_combination this
    · refine P.pos.mono fun x x0 => ?_
      have xb := rpow_pos_of_pos x0 b
      have up : Tendsto (fun s : ℝ => s * (x ^ 2 * x ^ b)) (𝓝[>] 0) (𝓝 0) := by
        have : Tendsto (fun s : ℝ => s * (x ^ 2 * x ^ b)) (𝓝 0) (𝓝 (0 * (x ^ 2 * x ^ b))) :=
          tendsto_id.mul_const _
        rw [zero_mul] at this
        exact this.mono_left nhdsWithin_le_nhds
      refine squeeze_zero' (eventually_nhdsWithin_of_forall fun s (s0 : 0 < s) => ?_)
        (eventually_nhdsWithin_of_forall fun s (s0 : 0 < s) => ?_) up
      · exact div_nonneg (mul_nonneg (ed_le (mul_pos s0 x0)).1 xb.le) s0.le
      · have sx := mul_pos s0 x0
        have h : ed (s * x) ≤ (s * x) ^ 2 := by
          have h1 := add_one_le_exp (-(s * x))
          have h2 := mul_le_mul_of_nonneg_left h1 (show 0 ≤ 1 + s * x by linarith)
          unfold ed; nlinarith
        rw [div_le_iff₀ s0]
        have := mul_le_mul_of_nonneg_right h xb.le
        linear_combination this
  rw [integral_zero] at lim
  have D0 : 0 < Td (dens φ) b 1 := Tm_pos P zero_le_one ib
  have ev := lim.eventually (gt_mem_nhds (mul_pos c0 D0))
  have ev1 : ∀ᶠ s in 𝓝[>] (0:ℝ), s < 1 := nhdsWithin_le_nhds (gt_mem_nhds zero_lt_one)
  have le0 : Tendsto (fun r : ℝ => exp r) atBot (𝓝[>] 0) := tendsto_exp_atBot_nhdsGT
  have both := le0.eventually (ev.and ev1)
  obtain ⟨s0, h⟩ := eventually_atBot.1 both
  refine ⟨s0, fun r hr => ?_⟩
  obtain ⟨h1, h2⟩ := h r hr
  have es := exp_pos r
  obtain ⟨_, ew, _, _, B0⟩ := s05_w hb hab hs p r
  rw [integral_div, ← ew, div_lt_iff₀ es] at h1
  have mono : exp r * Td (dens φ) b 1 ≤ Tr (dens φ) b (exp r) := by
    have e1 := (ed_int P.pos es ib).2
    have nn : 0 ≤ ∫ x, ed (exp r * x) * x ^ b ∂(dens φ) :=
      integral_nonneg_of_ae (P.pos.mono fun x x0 => mul_nonneg (ed_le (mul_pos es x0)).1 (rpow_pos_of_pos x0 _).le)
    have hd : Td (dens φ) b 1 ≤ Td (dens φ) b (exp r) := by
      have i1 : ∀ s : ℝ, 0 ≤ s → Integrable (fun x => x ^ (1 + b) * exp (-(s * x))) (dens φ) := fun s s0 =>
        int_le P.pos (by fun_prop) ib fun x x0 => ⟨mul_nonneg (rpow_pos_of_pos x0 _).le (exp_pos _).le,
          mul_le_of_le_one_right (rpow_pos_of_pos x0 _).le (exp_le_one_iff.2 (neg_nonpos.2 (mul_nonneg s0 x0.le)))⟩
      refine integral_mono_ae (i1 1 zero_le_one) (i1 _ es.le) (P.pos.mono fun x x0 => ?_)
      refine mul_le_mul_of_nonneg_left (exp_le_exp.2 (neg_le_neg ?_)) (rpow_pos_of_pos x0 _).le
      exact mul_le_mul_of_nonneg_right h2.le x0.le
    have := mul_le_mul_of_nonneg_left hd es.le
    linarith
  have := mul_le_mul_of_nonneg_left mono c0.le
  have h3 : sl b (dens φ) r * Tr (dens φ) b (exp r) < c * Tr (dens φ) b (exp r) := by nlinarith
  exact lt_of_mul_lt_mul_right h3 B0.le

/-- the fraction of the gamma integral of order `2-b` through `v` is at least `ed v` -/
lemma s05_frac {b v : ℝ} (b0 : 0 ≤ b) (b1 : b < 1) (v0 : 0 < v) :
    Gamma (2 - b) * ed v ≤ ∫ r in Ioc 0 v, r ^ (1 - b) * exp (-r) := by
  have g1 : IntegrableOn (fun r => r ^ (1 - b) * exp (-r)) (Ioi 0) := by
    refine (GammaIntegral_convergent (s := 2 - b) (by linarith)).congr_fun (fun r _ => ?_) measurableSet_Ioi
    simp only [show 2 - b - 1 = 1 - b by ring]; ring
  have g2 : IntegrableOn (fun r : ℝ => r * exp (-r)) (Ioi 0) := by
    refine (GammaIntegral_convergent (s := 2) (by norm_num)).congr_fun (fun r _ => ?_) measurableSet_Ioi
    simp only [show (2:ℝ) - 1 = 1 by norm_num, rpow_one]; ring
  have G1 : Gamma (2 - b) = ∫ r in Ioi 0, r ^ (1 - b) * exp (-r) := by
    rw [Gamma_eq_integral (by linarith)]
    refine setIntegral_congr_fun measurableSet_Ioi fun r _ => ?_
    simp only [show 2 - b - 1 = 1 - b by ring]; ring
  have G2 : (1:ℝ) = ∫ r in Ioi 0, r * exp (-r) := by
    have h := Gamma_eq_integral (s := 2) (by norm_num)
    rw [Gamma_two] at h
    rw [h]
    refine setIntegral_congr_fun measurableSet_Ioi fun r _ => ?_
    simp only [show (2:ℝ) - 1 = 1 by norm_num, rpow_one]; ring
  have E : ed v = ∫ r in Ioc 0 v, r * exp (-r) := by
    rw [← intervalIntegral.integral_of_le v0.le]
    have d : ∀ r : ℝ, HasDerivAt ed (r * exp (-r)) r := fun r => by
      have h := ((hasDerivAt_id r).const_add 1).mul ((hasDerivAt_neg r).exp)
      have h' := h.const_sub 1
      refine h'.congr_deriv ?_
      simp only [id]; ring
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (f := ed) (fun r _ => d r)
      ((by fun_prop : Continuous fun r : ℝ => r * exp (-r)).intervalIntegrable _ _)]
    simp [ed]
  have u : Ioc 0 v ∪ Ioi v = Ioi (0:ℝ) := Ioc_union_Ioi_eq_Ioi v0.le
  have sp : ∀ f : ℝ → ℝ, IntegrableOn f (Ioi 0) →
      ∫ r in Ioi 0, f r = (∫ r in Ioc 0 v, f r) + ∫ r in Ioi v, f r := fun f i => by
    rw [← u]
    exact setIntegral_union (Ioc_disjoint_Ioi le_rfl) measurableSet_Ioi (i.mono_set Ioc_subset_Ioi_self)
      (i.mono_set (Ioi_subset_Ioi v0.le))
  rw [sp _ g1] at G1
  rw [sp _ g2, ← E] at G2
  set A1 := ∫ r in Ioc 0 v, r ^ (1 - b) * exp (-r) with hA1
  set A2 := ∫ r in Ioi v, r ^ (1 - b) * exp (-r) with hA2
  set B2 := ∫ r in Ioi v, r * exp (-r) with hB2
  have key : ∀ r : ℝ, 0 < r → r ^ (1 - b) = r * r ^ (-b) := fun r r0 => by
    rw [sub_eq_add_neg, rpow_add r0, rpow_one]
  have h1 : v ^ (-b) * ed v ≤ A1 := by
    rw [E, ← integral_const_mul, hA1]
    refine setIntegral_mono_on ((g2.mono_set Ioc_subset_Ioi_self).const_mul _) (g1.mono_set Ioc_subset_Ioi_self)
      measurableSet_Ioc fun r hr => ?_
    rw [key r hr.1]
    have := rpow_le_rpow_of_nonpos hr.1 hr.2 (neg_nonpos.2 b0)
    have := mul_le_mul_of_nonneg_right this (mul_nonneg hr.1.le (exp_pos (-r)).le)
    linear_combination this
  have h2 : A2 ≤ v ^ (-b) * B2 := by
    rw [hA2, hB2, ← integral_const_mul]
    refine setIntegral_mono_on (g1.mono_set (Ioi_subset_Ioi v0.le)) ((g2.mono_set (Ioi_subset_Ioi v0.le)).const_mul _)
      measurableSet_Ioi fun r (hr : v < r) => ?_
    have r0 := v0.trans hr
    rw [key r r0]
    have := rpow_le_rpow_of_nonpos v0 hr.le (neg_nonpos.2 b0)
    have := mul_le_mul_of_nonneg_right this (mul_nonneg r0.le (exp_pos (-r)).le)
    linear_combination this
  have ev : 0 ≤ ed v := (ed_pos v0).le
  have B20 : 0 ≤ B2 := setIntegral_nonneg measurableSet_Ioi fun r (hr : v < r) =>
    mul_nonneg (v0.trans hr).le (exp_pos _).le
  have c1 := mul_le_mul_of_nonneg_right h1 B20
  have c2 := mul_le_mul_of_nonneg_left h2 ev
  have c3 : ed v * A2 ≤ A1 * B2 := by linear_combination c1 + c2
  have e1 : A1 = A1 * (ed v + B2) := by rw [← G2, mul_one]
  rw [G1]
  nlinarith

/-- `b ∫_0^∞ e^{bτ} ed(v e^{-τ}) dτ ≥ Γ(2-b) v^b ed(v) - ed(v)` -/
lemma s05_parts {b v : ℝ} (b0 : 0 < b) (b1 : b < 1) (v0 : 0 < v) :
    IntegrableOn (fun τ => exp (b * τ) * ed (v * exp (-τ))) (Ioi 0) ∧
    Gamma (2 - b) * v ^ b * ed v ≤ b * (∫ τ in Ioi 0, exp (b * τ) * ed (v * exp (-τ))) + ed v := by
  have pos : ∀ τ : ℝ, 0 < v * exp (-τ) := fun τ => mul_pos v0 (exp_pos _)
  have bd : ∀ τ : ℝ, ed (v * exp (-τ)) ≤ (v * exp (-τ)) ^ 2 := fun τ => by
    have y0 := pos τ
    have h1 := add_one_le_exp (-(v * exp (-τ)))
    have h2 := mul_le_mul_of_nonneg_left h1 (show 0 ≤ 1 + v * exp (-τ) by linarith)
    unfold ed; nlinarith
  have e2 : ∀ τ : ℝ, exp (b * τ) * (v * exp (-τ)) ^ 2 = v ^ 2 * exp (-((2 - b) * τ)) := fun τ => by
    have : exp (b * τ) * (exp (-τ) * exp (-τ)) = exp (-((2 - b) * τ)) := by
      rw [← exp_add, ← exp_add]; congr 1; ring
    linear_combination v ^ 2 * this
  have gi : IntegrableOn (fun τ => v ^ 2 * exp (-((2 - b) * τ))) (Ioi 0) := by
    have := (exp_neg_integrableOn_Ioi 0 (show 0 < 2 - b by linarith)).const_mul (v ^ 2)
    simp only [neg_mul] at this ⊢; exact this
  have le1 : ∀ τ : ℝ, exp (b * τ) * ed (v * exp (-τ)) ≤ v ^ 2 * exp (-((2 - b) * τ)) := fun τ => by
    rw [← e2]; exact mul_le_mul_of_nonneg_left (bd τ) (exp_pos _).le
  have nn : ∀ τ : ℝ, 0 ≤ exp (b * τ) * ed (v * exp (-τ)) := fun τ => mul_nonneg (exp_pos _).le (ed_pos (pos τ)).le
  have cF : Continuous fun τ => exp (b * τ) * ed (v * exp (-τ)) := by unfold ed; fun_prop
  have iF : IntegrableOn (fun τ => exp (b * τ) * ed (v * exp (-τ))) (Ioi 0) :=
    gi.mono' cF.aestronglyMeasurable (Eventually.of_forall fun τ => by
      rw [Real.norm_of_nonneg (nn τ)]; exact le1 τ)
  refine ⟨iF, ?_⟩
  have cJ : Continuous fun τ => exp (b * τ) * ((v * exp (-τ)) ^ 2 * exp (-(v * exp (-τ)))) := by fun_prop
  have iJ : IntegrableOn (fun τ => exp (b * τ) * ((v * exp (-τ)) ^ 2 * exp (-(v * exp (-τ))))) (Ioi 0) := by
    refine gi.mono' cJ.aestronglyMeasurable (Eventually.of_forall fun τ => ?_)
    rw [Real.norm_of_nonneg (mul_nonneg (exp_pos _).le (mul_nonneg (sq_nonneg _) (exp_pos _).le)), ← e2]
    exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_right (sq_nonneg _)
      (exp_le_one_iff.2 (neg_nonpos.2 (pos τ).le))) (exp_pos _).le
  -- derivative of `e^{bτ} ed(v e^{-τ})`
  have d : ∀ τ : ℝ, HasDerivAt (fun τ => exp (b * τ) * ed (v * exp (-τ)))
      (b * (exp (b * τ) * ed (v * exp (-τ))) - exp (b * τ) * ((v * exp (-τ)) ^ 2 * exp (-(v * exp (-τ))))) τ := fun τ => by
    have hy : HasDerivAt (fun τ => v * exp (-τ)) (-(v * exp (-τ))) τ := by
      refine ((hasDerivAt_neg τ).exp.const_mul v).congr_deriv (by ring)
    have he : HasDerivAt ed (v * exp (-τ) * exp (-(v * exp (-τ)))) (v * exp (-τ)) := by
      have h := ((hasDerivAt_id (v * exp (-τ))).const_add 1).mul ((hasDerivAt_neg (v * exp (-τ))).exp)
      refine (h.const_sub 1).congr_deriv ?_
      simp only [id]; ring
    have h1 := ((hasDerivAt_id τ).const_mul b).exp
    have h := h1.mul (he.comp τ hy)
    refine h.congr_deriv ?_
    simp only [id, Function.comp]; ring
  have lim : Tendsto (fun τ => exp (b * τ) * ed (v * exp (-τ))) atTop (𝓝 0) := by
    refine squeeze_zero nn le1 ?_
    have h : Tendsto (fun τ : ℝ => exp (-((2 - b) * τ))) atTop (𝓝 0) :=
      tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_id.const_mul_atTop (show 0 < 2 - b by linarith))
    simpa using h.const_mul (v ^ 2)
  have ftc := integral_Ioi_of_hasDerivAt_of_tendsto' (f := fun τ => exp (b * τ) * ed (v * exp (-τ)))
    (a := 0) (fun τ _ => d τ) ((iF.const_mul b).sub iJ) lim
  rw [integral_sub (iF.const_mul b) iJ, integral_const_mul] at ftc
  simp only [mul_zero, exp_zero, one_mul, neg_zero, mul_one, zero_sub] at ftc
  -- substitution `r = v e^{-τ}`
  have im : (fun τ => v * exp (-τ)) '' Ioi 0 = Ioo 0 v := by
    ext r; constructor
    · rintro ⟨τ, hτ, rfl⟩
      exact ⟨pos τ, mul_lt_of_lt_one_right v0 (exp_lt_one_iff.2 (neg_lt_zero.2 hτ))⟩
    · rintro ⟨r0, rv⟩
      refine ⟨-log (r / v), ?_, ?_⟩
      · exact neg_pos.2 (log_neg (div_pos r0 v0) ((div_lt_one v0).2 rv))
      · change v * exp (- -log (r / v)) = r
        rw [neg_neg, exp_log (div_pos r0 v0), mul_div_cancel₀ _ v0.ne']
  have sub := integral_image_eq_integral_abs_deriv_smul (s := Ioi (0:ℝ)) (f := fun τ => v * exp (-τ))
    (f' := fun τ => -(v * exp (-τ))) measurableSet_Ioi
    (fun τ _ => (((hasDerivAt_neg τ).exp.const_mul v).congr_deriv (by ring)).hasDerivWithinAt)
    (fun x _ y _ h => neg_injective (exp_injective (mul_left_cancel₀ v0.ne' h)))
    (fun r => v ^ b * (r ^ (1 - b) * exp (-r)))
  rw [im] at sub
  have eJ : (∫ τ in Ioi 0, exp (b * τ) * ((v * exp (-τ)) ^ 2 * exp (-(v * exp (-τ)))))
      = v ^ b * ∫ r in Ioc 0 v, r ^ (1 - b) * exp (-r) := by
    rw [← integral_const_mul, integral_Ioc_eq_integral_Ioo, sub]
    refine setIntegral_congr_fun measurableSet_Ioi fun τ _ => ?_
    have y0 := pos τ
    simp only [smul_eq_mul, abs_neg, abs_of_pos y0]
    have key : v ^ b * (v * exp (-τ)) ^ (1 - b) = exp (b * τ) * (v * exp (-τ)) := by
      rw [rpow_sub y0, rpow_one, mul_rpow v0.le (exp_pos _).le, ← exp_mul]
      have e3 : exp (b * τ) = (exp (-τ * b))⁻¹ := by rw [← exp_neg]; ring_nf
      rw [e3]
      have := (rpow_pos_of_pos v0 b).ne'
      have := (exp_pos (-τ * b)).ne'
      field_simp
    linear_combination (-(v * exp (-τ)) * exp (-(v * exp (-τ)))) * key
  rw [eJ] at ftc
  have fr := mul_le_mul_of_nonneg_left (s05_frac b0.le b1 v0) (rpow_pos_of_pos v0 b).le
  have e4 : ed (v * 1) = ed v := by rw [mul_one]
  linarith

/-- if `w ≤ c < 1-b` on the whole preceding half line then `w/P ≤ 1/((1 - b/(1-c)) Γ(2-b))` -/
theorem s05_past {a b c : ℝ} {φ : ℝ → ℝ} (hb : 0 < b) (hab : b < a) (hs : a + b < 1) (p : Pr a b φ) (t : ℝ)
    (cb : c < 1 - b) (h : ∀ r ≤ t, sl b (dens φ) r ≤ c) :
    sl b (dens φ) t * Gamma (2 - b) * (1 - c - b) ≤ (1 - c) * Pp a b (dens φ) t := by
  have P := p.wp
  have := P.sfin
  have a0 : 0 < a := hb.trans hab
  have b1 : b < 1 := by linarith
  have cb0 : 0 < 1 - c - b := by linarith
  set ν := dens φ with hν
  obtain ⟨iw, ew, eH, A0, B0⟩ := s05_w hb hab hs p t
  rw [← hν] at iw ew eH A0 B0
  set H := Tr ν a (exp t) * Tr ν b (exp t) with hH
  have H0 : 0 < H := mul_pos A0 B0
  have s0 := exp_pos t
  -- decay of `H` to the past
  have dec : ∀ τ : ℝ, 0 ≤ τ → ∫ x, ed (exp (t - τ) * x) ∂ν ≤ H * exp (-((1 - c) * τ)) := by
    intro τ τ0
    obtain ⟨_, _, eH', A0', B0'⟩ := s05_w hb hab hs p (t - τ)
    rw [← hν] at eH' A0' B0'
    rw [eH']
    have m : ∀ q, 1 ≤ q → q ≤ 3 → HasMom ν q := fun q => ad_mom hb hab hs P
    have ia := m (1 + a) (by linarith) (by linarith)
    have ib := m (1 + b) (by linarith) (by linarith)
    set f : ℝ → ℝ := fun r => log (Tr ν a (exp r)) + log (Tr ν b (exp r)) - (1 - c) * r with hf
    have df : ∀ r, HasDerivAt f ((1 - sl a ν r) + (1 - sl b ν r) - (1 - c)) r := fun r => by
      have er := exp_pos r
      have Ar := ra_tr_pos P er ia
      have Br := ra_tr_pos P er ib
      have dA := ((tr_deriv P.pos er ia).comp r (hasDerivAt_exp r)).log Ar.ne'
      have dB := ((tr_deriv P.pos er ib).comp r (hasDerivAt_exp r)).log Br.ne'
      refine ((dA.add dB).sub ((hasDerivAt_id r).const_mul (1 - c))).congr_deriv ?_
      have e : ∀ j, (1:ℝ) - sl j ν r = Td ν j (exp r) * exp r / Tr ν j (exp r) := fun j => by
        rw [ad_sl j, sub_sub_cancel, mul_comm]; rfl
      rw [e a, e b]; simp only [Function.comp, mul_one]
    have mono : MonotoneOn f (Iic t) := by
      refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Iic t)
        (fun r _ => (df r).continuousAt.continuousWithinAt) (fun r _ => (df r).hasDerivWithinAt) fun r hr => ?_
      rw [interior_Iic] at hr
      have hw := h r (le_of_lt hr)
      have u1 := (adm hb hab hs p r).u1
      rw [← hν] at u1
      linarith
    have hm := mono (show t - τ ∈ Iic t from by simpa using τ0) (show t ∈ Iic t from le_rfl (a := t)) (by linarith)
    have e1 : ∀ r, log (Tr ν a (exp r) * Tr ν b (exp r)) = f r + (1 - c) * r := fun r => by
      have er := exp_pos r
      rw [log_mul (ra_tr_pos P er ia).ne' (ra_tr_pos P er ib).ne', hf]; ring
    have key : log (Tr ν a (exp (t - τ)) * Tr ν b (exp (t - τ))) ≤ log H + -((1 - c) * τ) := by
      rw [hH, e1, e1]; linarith
    have := exp_le_exp.2 key
    rwa [exp_log (mul_pos A0' B0'), exp_add, exp_log H0] at this
  -- Fubini
  have edm : Measurable fun z : ℝ × ℝ => exp (b * z.1) * ed (exp (t - z.1) * z.2) := by unfold ed; fun_prop
  have swap : (∫⁻ τ in Ioi (0:ℝ), ∫⁻ x, ENNReal.ofReal (exp (b * τ) * ed (exp (t - τ) * x)) ∂ν)
      = ∫⁻ x, (∫⁻ τ in Ioi (0:ℝ), ENNReal.ofReal (exp (b * τ) * ed (exp (t - τ) * x))) ∂ν :=
    lintegral_lintegral_swap edm.ennreal_ofReal.aemeasurable
  have left : (∫⁻ τ in Ioi (0:ℝ), ∫⁻ x, ENNReal.ofReal (exp (b * τ) * ed (exp (t - τ) * x)) ∂ν)
      ≤ ENNReal.ofReal (H / (1 - c - b)) := by
    have i0 : IntegrableOn (fun τ => H * exp (-((1 - c - b) * τ))) (Ioi 0) := by
      have := (exp_neg_integrableOn_Ioi 0 cb0).const_mul H
      simp only [neg_mul] at this ⊢; exact this
    have v : ∫ τ in Ioi (0:ℝ), H * exp (-((1 - c - b) * τ)) = H / (1 - c - b) := by
      rw [integral_const_mul]
      have := integral_exp_mul_Ioi (a := -(1 - c - b)) (by linarith) 0
      simp only [neg_mul, mul_zero, neg_zero, exp_zero] at this
      rw [this]; field_simp
    rw [← v, ofReal_integral_eq_lintegral_ofReal i0 (Eventually.of_forall fun τ => (mul_pos H0 (exp_pos _)).le)]
    refine lintegral_mono_ae ((ae_restrict_mem measurableSet_Ioi).mono fun τ (τ0 : 0 < τ) => ?_)
    have es := exp_pos (t - τ)
    have m : ∀ q, 1 ≤ q → q ≤ 3 → HasMom ν q := fun q => ad_mom hb hab hs P
    have i1 : Integrable (fun x => x) ν := by simpa only [HasMom, rpow_one] using P.i1
    have ie : Integrable (fun x => ed (exp (t - τ) * x)) ν :=
      int_le P.pos (by unfold ed; fun_prop) (i1.const_mul (exp (t - τ))) fun x x0 =>
        ⟨(ed_le (mul_pos es x0)).1, (ed_le (mul_pos es x0)).2.1⟩
    rw [← ofReal_integral_eq_lintegral_ofReal (ie.const_mul _)
      (P.pos.mono fun x x0 => mul_nonneg (exp_pos _).le (ed_le (mul_pos es x0)).1), integral_const_mul]
    refine ENNReal.ofReal_le_ofReal ?_
    have := mul_le_mul_of_nonneg_left (dec τ τ0.le) (exp_pos (b * τ)).le
    have e : exp (b * τ) * (H * exp (-((1 - c) * τ))) = H * exp (-((1 - c - b) * τ)) := by
      rw [show -((1 - c - b) * τ) = b * τ + -((1 - c) * τ) by ring, exp_add]; ring
    linarith
  -- pointwise
  have i1 : Integrable (fun x => x) ν := by simpa only [HasMom, rpow_one] using P.i1
  have ie : Integrable (fun x => ed (exp t * x)) ν :=
    int_le P.pos (by unfold ed; fun_prop) (i1.const_mul (exp t)) fun x x0 =>
      ⟨(ed_le (mul_pos s0 x0)).1, (ed_le (mul_pos s0 x0)).2.1⟩
  have pt : ∀ᵐ x ∂ν, ENNReal.ofReal (Gamma (2 - b) * exp t ^ b * (ed (exp t * x) * x ^ b))
      ≤ ENNReal.ofReal b * (∫⁻ τ in Ioi (0:ℝ), ENNReal.ofReal (exp (b * τ) * ed (exp (t - τ) * x)))
        + ENNReal.ofReal (ed (exp t * x)) := by
    refine P.pos.mono fun x x0 => ?_
    have v0 := mul_pos s0 x0
    obtain ⟨iF, ineq⟩ := s05_parts hb b1 v0
    have e1 : ∀ τ : ℝ, exp (t - τ) * x = exp t * x * exp (-τ) := fun τ => by
      rw [sub_eq_add_neg, exp_add]; ring
    simp only [e1]
    have nn : ∀ τ : ℝ, 0 ≤ exp (b * τ) * ed (exp t * x * exp (-τ)) := fun τ =>
      mul_nonneg (exp_pos _).le (ed_pos (mul_pos v0 (exp_pos _))).le
    rw [← ofReal_integral_eq_lintegral_ofReal iF (Eventually.of_forall nn), ← ENNReal.ofReal_mul hb.le,
      ← ENNReal.ofReal_add (mul_nonneg hb.le (integral_nonneg nn)) (ed_pos v0).le]
    refine ENNReal.ofReal_le_ofReal (le_trans (le_of_eq ?_) ineq)
    rw [mul_rpow s0.le x0.le]; ring
  have int := lintegral_mono_ae pt
  have m2 : Measurable fun x : ℝ => ∫⁻ τ in Ioi (0:ℝ), ENNReal.ofReal (exp (b * τ) * ed (exp (t - τ) * x)) :=
    Measurable.lintegral_prod_left' edm.ennreal_ofReal
  have me : Measurable fun x : ℝ => ENNReal.ofReal (ed (exp t * x)) := by unfold ed; fun_prop
  rw [lintegral_add_right _ me, lintegral_const_mul _ m2, ← swap] at int
  have G0 : 0 < Gamma (2 - b) := Gamma_pos_of_pos (by linarith)
  have c0 : 0 ≤ Gamma (2 - b) * exp t ^ b := mul_nonneg G0.le (rpow_pos_of_pos s0 _).le
  rw [← ofReal_integral_eq_lintegral_ofReal (iw.const_mul _)
      (P.pos.mono fun x x0 => mul_nonneg c0 (mul_nonneg (ed_le (mul_pos s0 x0)).1 (rpow_pos_of_pos x0 _).le)),
    ← ofReal_integral_eq_lintegral_ofReal ie (P.pos.mono fun x x0 => (ed_le (mul_pos s0 x0)).1),
    integral_const_mul, ← ew, eH] at int
  have tot : Gamma (2 - b) * exp t ^ b * (sl b ν t * Tr ν b (exp t)) ≤ b * (H / (1 - c - b)) + H := by
    have h2 := int.trans (add_le_add (mul_le_mul' le_rfl left) le_rfl)
    have q0 : 0 ≤ H / (1 - c - b) := (div_pos H0 cb0).le
    rw [← ENNReal.ofReal_mul hb.le, ← ENNReal.ofReal_add (mul_nonneg hb.le q0) H0.le] at h2
    exact (ENNReal.ofReal_le_ofReal_iff (add_nonneg (mul_nonneg hb.le q0) H0.le)).1 h2
  have eP : Pp a b ν t = Tr ν a (exp t) / exp t ^ b := ad_Pp a b ν t
  have sb := rpow_pos_of_pos s0 b
  have e2 : b * (H / (1 - c - b)) + H = H * (1 - c) / (1 - c - b) := by field_simp; ring
  rw [e2, le_div_iff₀ cb0] at tot
  have e3 : (1 - c) * Pp a b ν t = (1 - c) * H / (exp t ^ b * Tr ν b (exp t)) := by
    rw [eP, hH]; field_simp
  rw [e3, le_div_iff₀ (mul_pos sb B0)]
  linear_combination tot

/-- ASCENT-END §3: `w ≤ 1.17 P` -/
theorem s05_past117 {a b : ℝ} {φ : ℝ → ℝ} (hb : 0 < b) (hab : b < a) (hs : a + b < 1) (ha : 0.95 ≤ a) (p : Pr a b φ)
    (hM : ∀ t, Pp a b (dens φ) t < Mx (1 - a) b) : ∀ t, sl b (dens φ) t ≤ 1.17 * Pp a b (dens φ) t := by
  obtain ⟨n, hn⟩ : ∃ y, y = 1 - a := ⟨_, rfl⟩
  have n0 : 0 < n := by linarith
  have n1 : n ≤ 0.05 := by linarith
  have bn : b < n := by linarith
  have b1 : b ≤ 0.05 := by linarith
  rw [← hn] at hM
  obtain ⟨M0, M1⟩ := s05_M n0 n1 hb bn.le
  set M := Mx n b with hMx
  set c := 1.17 * M with hc
  have c0 : 0 < c := by rw [hc]; linarith
  have c1 : c < 0.72 := by rw [hc]; linarith
  have cb : c < 1 - b := by linarith
  have G : 1 - b / 2 ≤ Gamma (2 - b) := by
    have h := (ps_Gb hb.le (by linarith)).2
    rw [lG] at h
    have h2 := add_one_le_exp (-(0.423 * b))
    have h3 : -(0.423 * b) ≤ log (Gamma (2 - b)) := by linarith
    have h4 := (le_log_iff_exp_le (Gamma_pos_of_pos (by linarith))).1 h3
    linarith
  -- `(1 - b/(1-θM))(1-b/2) > 1/θ`
  have key : 1 - c < 1.17 * ((1 - b / 2) * (1 - c - b)) := by
    have hc' : c ≤ 1.17 * (0.606 - 2.38 * b) := by rw [hc]; linarith
    nlinarith [mul_le_mul_of_nonneg_left hc' (show 0 ≤ 1.17 * (1 - b / 2) - 1 by linarith)]
  have past : ∀ t, (∀ r ≤ t, sl b (dens φ) r ≤ c) → sl b (dens φ) t * ((1 - b / 2) * (1 - c - b)) ≤ (1 - c) * Pp a b (dens φ) t := by
    intro t h
    have := s05_past hb hab hs p t cb h
    have w0 := (adm hb hab hs p t).w0
    have m := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right G (show 0 ≤ 1 - c - b by linarith)) w0.le
    linarith
  have cw : Continuous (sl b (dens φ)) :=
    continuous_iff_continuousAt.2 fun t => (PQ_deriv hb hab hs p t).2.2.continuousAt
  have all : ∀ r, sl b (dens φ) r < c := by
    intro r
    by_contra hr
    push Not at hr
    obtain ⟨s0, hs0⟩ := s05_wlim hb hab hs p c0
    have s0r : s0 ≤ r := by
      rcases le_total s0 r with h | h
      · exact h
      · exact absurd (hs0 r h) (not_lt.2 hr)
    obtain ⟨τ, hτ, eτ, le⟩ := ps_first cw s0r (hs0 s0 le_rfl).le hr
    have hist : ∀ x ≤ τ, sl b (dens φ) x ≤ c := fun x hx => by
      rcases le_total s0 x with h | h
      · exact le x ⟨h, hx⟩
      · exact (hs0 x h).le
    have h1 := past τ hist
    rw [eτ] at h1
    have h2 := mul_le_mul_of_nonneg_left (hM τ).le (show 0 ≤ 1 - c by linarith)
    have h3 := mul_lt_mul_of_pos_left key (show 0 < M by linarith)
    have e : M * (1.17 * ((1 - b / 2) * (1 - c - b))) = c * ((1 - b / 2) * (1 - c - b)) := by rw [hc]; ring
    linarith
  intro t
  have h1 := past t fun r _ => (all r).le
  have h2 := mul_lt_mul_of_pos_left key (adm hb hab hs p t).P0
  have P0 := (adm hb hab hs p t).P0
  have d0 : 0 < (1 - b / 2) * (1 - c - b) := mul_pos (by linarith) (by linarith)
  refine le_of_mul_le_mul_right ?_ d0
  linarith

theorem s05_ascent_end {a b : ℝ} {φ : ℝ → ℝ} (hb : 0 < b) (hab : b < a) (hs : a + b < 1) (ha : 0.95 ≤ a) (p : Pr a b φ) :
    ∀ t, Pp a b (dens φ) t < Mx (1 - a) b ∧ sl b (dens φ) t ≤ 1.17 * Pp a b (dens φ) t := by
  intro t
  have hM := s05_peak hb hab hs ha p
  exact ⟨hM t, s05_past117 hb hab hs ha p hM t⟩
end
end Smol1
