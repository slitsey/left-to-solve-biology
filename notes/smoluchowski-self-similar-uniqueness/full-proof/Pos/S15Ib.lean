import Pos.S15Ia
/-! S15 profile estimates, part b: ASCENT-LOWER, first passage (`q ≤ Q` above `.40`). -/
open MeasureTheory Set Filter Topology Real Bio.smoluchowski_self_similar_uniqueness
namespace Smol1
noncomputable section

/-- the first passage from the three table bounds (1): the ASCENT application -/
lemma si_first {a b Q K ds As Cs cs : ℝ} {φ : ℝ → ℝ} (hb : 0 < b) (hab : b < a) (hs : a + b < 1) (p : Pr a b φ)
    (n0 : 0.10 ≤ 1 - a) (n1 : 1 - a ≤ 0.15) (b13 : b ≤ 0.13) (bn : b < 1 - a)
    (hK : ∀ t, Qp a b (dens φ) t ≤ K) (K1 : K ≤ 0.429) (Q0 : 0.318 ≤ Q) (QK : Q ≤ K)
    (dl : ds ≤ ps_D (1 - a) b 0.40) (ds0 : 0 < ds)
    (Al : As ≤ exp ((1 - a) / (1 - b) * (0.635 * log 0.40 + (1 - 0.635) * log ((1 - a) * (2 * (1 - a)) ^ (-b)))))
    (Cu : 1 - (1 - a) / (1 - b) + 1.80 * b ≤ Cs) (cu : (1 - 1.5 * b) ^ 2 + 0.008 ≤ cs)
    (X : 0 ≤ As - Cs * (K + Q) / 2)
    (num : (K - Q) * cs < ds * (As - Cs * (K + Q) / 2)) :
    ∀ t, 0.40 ≤ Pp a b (dens φ) t → Qp a b (dens φ) t ≤ Q := by
  set n := 1 - a with hn
  have b0 := hb.le
  have m0 : 0 < 1 - b := by linarith
  have W0 : 0.386 ≤ ps_Wf b 0.40 := si_Wf_lb b0 (by linarith) (β := 0.15)
    (by rw [div_le_iff₀ m0]; linarith) (by norm_num)
  have W1 := si_Wf_ub b0 (show b < 1 by linarith)
  obtain ⟨zn, z1, zpos⟩ := si_z n0 n1 b0 b13
  set d := ps_D n b 0.40 with hd
  set c := (1 - 1.5 * b) ^ 2 with hc
  set C := 1 - n / (1 - b) + 2.25 * b * (1 - 0.20) with hC
  set h := C * d / c with hh
  have Ce : C = 1 - n / (1 - b) + 1.80 * b := by rw [hC]; ring
  have du : d ≤ 0.227 := si_d_ub n0 n1 b0 b13
  have d0 : 0 < d := ds0.trans_le dl
  have r0 : 0.1 ≤ n / (1 - b) := by rw [le_div_iff₀ m0]; linarith
  have r1 : n / (1 - b) ≤ 0.18 := by rw [div_le_iff₀ m0]; linarith
  have C0 : 0 ≤ C := by rw [Ce]; linarith
  have C1 : C ≤ 1.14 := by rw [Ce]; linarith
  have c648 : 0.648 ≤ c := by rw [hc]; nlinarith only [b13, b0]
  have c0 : 0 < c := by linarith
  have C09 : C ≤ 1.09 := by
    rw [Ce]
    have : 1.80 * b - n / (1 - b) ≤ 0.09 := by
      rw [sub_le_iff_le_add, ← sub_le_iff_le_add', le_div_iff₀ m0]
      nlinarith only [bn, n0, b13, b0, mul_nonneg (show 0 ≤ 0.13 - b by linarith) (show 0 ≤ 0.656 - 1.8 * b by linarith)]
    linarith
  have h1 : h ≤ 0.39 := by
    rw [hh, div_le_iff₀ c0]
    have := mul_le_mul C09 du d0.le (by norm_num : (0:ℝ) ≤ 1.09)
    linarith
  have Cd : C ^ 2 * d ^ 2 / (12 * c) ≤ 0.008 := by
    rw [div_le_iff₀ (by positivity), ← mul_pow]
    have h2 : C * d ≤ 0.2475 := by
      have := mul_le_mul C09 du d0.le (by norm_num : (0:ℝ) ≤ 1.09)
      linarith
    have h3 := pow_le_pow_left₀ (mul_nonneg C0 d0.le) h2 2
    nlinarith only [h3, c648]
  have Q00 : 0 < Q := by linarith
  have herr := si_err (K := K) (Q := Q) (h := h) (by linarith) (by linarith) Q00 h1
  have key := ps_ascent_frozen hb hab hs p (v := 0.40) (Q := Q) (K := K) (μ := 0.635) (ω := 0.20) (ω0 := 0.10)
    (w1 := 0.386)
  dsimp only at key
  rw [← hn] at key
  refine key (by linarith) (by linarith) (by norm_num) (by linarith) Q00 QK (by linarith) (by norm_num)
    (by linarith) (by norm_num) (by norm_num) (by norm_num) W0 (by norm_num) hK ?_ herr
    (ps_mean44 (by rw [← hd, ← hC, ← hc, ← hh]; linarith)) ?_
  · have : (1 - n / (1 - b) + 2.25 * b) * K ≤ (1 - n / (1 - b) + 2.25 * b) * 0.429 :=
      mul_le_mul_of_nonneg_left K1 (by linarith)
    exact this.trans_lt zpos
  · rw [← hd, ← hC, ← hc]
    have e1 : (K - Q) * (c + C ^ 2 * d ^ 2 / (12 * c)) ≤ (K - Q) * cs :=
      mul_le_mul_of_nonneg_left (by linarith) (by linarith)
    have e2 : C * (K + Q) / 2 ≤ Cs * (K + Q) / 2 := by
      have : C ≤ Cs := Ce ▸ Cu
      have := mul_le_mul_of_nonneg_right this (show 0 ≤ K + Q by linarith)
      linarith
    have e3 : ds * (As - Cs * (K + Q) / 2) ≤
        d * (exp (n / (1 - b) * (0.635 * log 0.40 + (1 - 0.635) * log (n * (2 * n) ^ (-b)))) - C * (K + Q) / 2) :=
      mul_le_mul dl (by linarith) X d0.le
    linarith

set_option maxHeartbeats 400000 in
/-- `q ≤ Q` above `.40`, band A -/
theorem si_qA_pf {a b : ℝ} {φ : ℝ → ℝ} (hb : 0 < b) (hab : b < a) (hs : a + b < 1) (p : Pr a b φ)
    (n0 : 0.10 ≤ 1 - a) (n1 : 1 - a ≤ 0.125) (bn : b < 1 - a) (t : ℝ) (hP : 0.40 ≤ Pp a b (dens φ) t) :
    Qp a b (dens φ) t ≤ 0.333 + 0.18 * (0.125 - b) - 0.58 * (0.125 - (1 - a)) := by
  set n := 1 - a with hn
  have b0 := hb.le
  have m0 : 0 < 1 - b := by linarith
  set x := 0.125 - b with hx
  set τ := 0.125 - n with hτ
  have τ0 : 0 ≤ τ := by linarith
  have τ1 : τ ≤ 0.025 := by linarith
  have τx : τ ≤ x := by linarith
  have x1 : x ≤ 0.125 := by linarith
  have be : b = 0.125 - x := by linarith
  have ne : n = 0.125 - τ := by linarith
  -- d
  have dl : 0.1515 + 1.24 * τ + 0.11 * x ≤ ps_D n b 0.40 := by
    have hW : 0.38744 ≤ ps_Wf 0.125 0.40 := by
      rw [si_Wf40]
      have e : (0.125:ℝ) / (1 - 0.125) = 1 / 7 := by norm_num
      have h1 : (0.96860:ℝ) ≤ exp (1 / 7 * log 0.8) := by
        have e2 : exp (1 / 7 * log (0.8:ℝ)) = (0.8:ℝ) ^ ((1:ℝ) / 7) := by
          rw [rpow_def_of_pos (by norm_num), mul_comm]
        rw [e2]
        refine (pow_le_pow_iff_left₀ (by norm_num) (rpow_nonneg (by norm_num) _) (by norm_num : (7:ℕ) ≠ 0)).1 ?_
        have e3 : ((0.8:ℝ) ^ ((1:ℝ) / 7)) ^ 7 = 0.8 := by
          rw [← rpow_natCast, ← rpow_mul (by norm_num)]; norm_num
        rw [e3]; norm_num
      rw [e]; linarith
    have D : 0.1485 ≤ (1 - 0.125) * si_Psi 0.125 0.38744 := by
      unfold si_Psi
      have e1 : log (0.125 / 0.38744 : ℝ) = -log (38744/12500) := by rw [← log_inv]; norm_num
      have e2 : ((1 - 0.125) / (1 - 0.38744) : ℝ) = 87500/61256 := by norm_num
      have h1 : log (38744/12500 : ℝ) ≤ 1.13128 := by
        have e : (38744/12500 : ℝ) = 2 * (38744/25000) := by norm_num
        rw [e, log_mul (by norm_num) (by norm_num)]
        have h2 := log_two_lt_d9
        have h3 : log (38744/25000 : ℝ) ≤ 0.43812 := si_lub (by norm_num) (by norm_num)
        linarith
      have h4 : (0.35657:ℝ) ≤ log (87500/61256) := si_llb (by norm_num) (by norm_num)
      rw [e1, e2]; linarith
    have h := si_d_lb (n := n) (b := b) (N := 0.125) (B := 0.125) (W0 := 0.38744) (D00 := 0.1485) (ct := 1.28)
      n0 n1 (by norm_num) b0 (by linarith) (by norm_num) (by norm_num) hW D (by norm_num) (by norm_num) ?_
    · refine le_trans ?_ h
      rw [← hτ, ← hx]
      norm_num
      linarith
    · intro W W0 W1
      have h1 : (1.478:ℝ) ≤ log ((1 - 0.125) / (1 - W)) - log (0.125 / W) := by
        rw [← log_div (div_pos (by norm_num) (by linarith)).ne' (div_pos (by norm_num) (by linarith)).ne']
        have m : (4.39:ℝ) ≤ (1 - 0.125) / (1 - W) / (0.125 / W) := by
          have e : (1 - 0.125) / (1 - W) / (0.125 / W) = 7 * W / (1 - W) := by
            have : W ≠ 0 := by linarith
            field_simp; ring
          rw [e, le_div_iff₀ (by linarith)]; linarith
        have h2 : (1.478:ℝ) ≤ log 4.39 := by
          have e : (4.39:ℝ) = 2 * 2 * 1.0975 := by norm_num
          rw [e, log_mul (by norm_num) (by norm_num), log_mul (by norm_num) (by norm_num)]
          have h3 := log_two_gt_d9
          have h4 : (0.09300:ℝ) ≤ log 1.0975 := si_llb (by norm_num) (by norm_num)
          linarith
        exact h2.trans (log_le_log (by norm_num) m)
      have := mul_le_mul (show 0.875 ≤ 1 - b by linarith) h1 (by norm_num) m0.le
      linarith
  -- A_*
  have Al : 0.832 + 0.68 * τ ≤
      exp (n / (1 - b) * (0.635 * log 0.40 + (1 - 0.635) * log (n * (2 * n) ^ (-b)))) := by
    have l2 := log_two_gt_d9
    have l2' := log_two_lt_d9
    have l4 : log (0.4:ℝ) = -log 2.5 := by rw [← log_inv]; norm_num
    have l25a : (0.91628:ℝ) ≤ log 2.5 := by
      have e : (2.5:ℝ) = 2 * 1.25 := by norm_num
      rw [e, log_mul (by norm_num) (by norm_num)]
      have h : (0.22314:ℝ) ≤ log 1.25 := si_llb (by norm_num) (by norm_num)
      linarith
    have l25b : log (2.5:ℝ) ≤ 0.91630 := by
      have e : (2.5:ℝ) = 2 * 1.25 := by norm_num
      rw [e, log_mul (by norm_num) (by norm_num)]
      have h : log (1.25:ℝ) ≤ 0.22315 := si_lub (by norm_num) (by norm_num)
      linarith
    have l8 : log (0.125:ℝ) = -(3 * log 2) := by
      have e : (0.125:ℝ) = (2 ^ 3)⁻¹ := by norm_num
      rw [e, log_inv, log_pow]; norm_num
    have h := si_Astar (n := n) (b := b) (N := 0.125) (B := 0.125) (A0 := 0.833) n0 n1 (by norm_num) b0
      (by linarith) (by norm_num) ?_ ?_ (by norm_num)
    · refine le_trans ?_ h
      rw [← hτ]; linarith
    · rw [l4, l8]
      rw [div_add' _ _ _ (by norm_num), div_add' _ _ _ (by norm_num), div_le_iff₀ (by norm_num)]
      linarith
    · rw [l4, l8]
      have h8 : log (0.833:ℝ) ≤ -0.18272 := by
        have e : log (0.833:ℝ) = -log (1000/833) := by rw [← log_inv]; norm_num
        have : (0.18272:ℝ) ≤ log (1000/833) := si_llb (by norm_num) (by norm_num)
        linarith
      refine h8.trans ?_
      ring_nf
      linarith
  -- C, c, and the polynomial
  have Cu : 1 - n / (1 - b) + 1.80 * b ≤ 1.083 + 1.15 * τ - 1.63 * x := by
    have : n / (1 - b) ≥ 1 + 1.80 * b - (1.083 + 1.15 * τ - 1.63 * x) := by
      rw [ge_iff_le, le_div_iff₀ m0, ne, be]
      nlinarith only [τ0, τ1, τx, x1, mul_nonneg τ0 (show 0 ≤ x by linarith), sq_nonneg x]
    linarith
  have cu : (1 - 1.5 * b) ^ 2 + 0.008 ≤ 0.669 + 2.72 * x := by
    rw [be]
    nlinarith only [mul_nonneg (show 0 ≤ x by linarith) (show 0 ≤ 0.125 - x by linarith)]
  have x0 : 0 ≤ x := by linarith
  have prod : 0.421 + 0.45 * τ + 0.50 * x ≤ (0.832 + 0.68 * τ) -
      (1.083 + 1.15 * τ - 1.63 * x) * ((0.4245 + 0.18 * τ) + (0.333 + 0.18 * x - 0.58 * τ)) / 2 := by
    nlinarith only [τ0, τ1, x0, x1, mul_nonneg τ0 (show 0 ≤ 0.025 - τ by linarith),
      mul_nonneg x0 (show 0 ≤ 0.125 - x by linarith), mul_nonneg τ0 x0, sq_nonneg x]
  have res := si_first (Q := 0.333 + 0.18 * x - 0.58 * τ) (K := 0.4245 + 0.18 * τ)
    (ds := 0.1515 + 1.24 * τ + 0.11 * x) (As := 0.832 + 0.68 * τ) (Cs := 1.083 + 1.15 * τ - 1.63 * x)
    (cs := 0.669 + 2.72 * x) hb hab hs p (by linarith) (by linarith) (by linarith) (by linarith)
    (fun t => si_KA hb hab hs p (by linarith) (by linarith) t) (by linarith) (by linarith) (by linarith)
    dl (by linarith) Al Cu cu (le_trans (by linarith) prod) ?_
  · exact res t hP
  · refine lt_of_lt_of_le (b := (0.1515 + 1.24 * τ + 0.11 * x) * (0.421 + 0.45 * τ + 0.50 * x)) ?_
      (mul_le_mul_of_nonneg_left prod (by linarith))
    have e : 0.4245 + 0.18 * τ - (0.333 + 0.18 * x - 0.58 * τ) = 0.0915 + 0.76 * τ - 0.18 * x := by ring
    rw [e]
    nlinarith only [τ0, τ1, τx, x0, x1, sq_nonneg (τ - x), sq_nonneg (x - 1.4 * τ), mul_nonneg τ0 x0,
      mul_nonneg τ0 (show 0 ≤ 0.025 - τ by linarith)]

set_option maxHeartbeats 400000 in
/-- `q ≤ Q` above `.40`, band B -/
theorem si_qB_pf {a b : ℝ} {φ : ℝ → ℝ} (hb : 0 < b) (hab : b < a) (hs : a + b < 1) (p : Pr a b φ)
    (n0 : 0.125 ≤ 1 - a) (n1 : 1 - a ≤ 0.15) (bn : b < 1 - a) (b13 : b ≤ 0.13) (t : ℝ)
    (hP : 0.40 ≤ Pp a b (dens φ) t) :
    Qp a b (dens φ) t ≤ 0.354 + 0.17 * (0.13 - b) - 0.53 * (0.15 - (1 - a)) := by
  set n := 1 - a with hn
  have b0 := hb.le
  have m0 : 0 < 1 - b := by linarith
  set x := 0.13 - b with hx
  set τ := 0.15 - n with hτ
  have τ0 : 0 ≤ τ := by linarith
  have τ1 : τ ≤ 0.025 := by linarith
  have τx : τ - 0.02 ≤ x := by linarith
  have x0 : 0 ≤ x := by linarith
  have x1 : x ≤ 0.13 := by linarith
  have be : b = 0.13 - x := by linarith
  have ne : n = 0.15 - τ := by linarith
  have dl : 0.1205 + 1.06 * τ + 0.11 * x ≤ ps_D n b 0.40 := by
    have hW : 0.38687 ≤ ps_Wf 0.13 0.40 := by
      rw [si_Wf40]
      have e : (0.13:ℝ) / (1 - 0.13) = 13 / 87 := by norm_num
      have h1 : (0.96718:ℝ) ≤ exp (13 / 87 * log 0.8) := by
        have h2 : -(0.033364:ℝ) ≤ 13 / 87 * log 0.8 := by
          have := si_log08.1
          linarith
        have h3 := exp_le_exp.2 h2
        have h4 : (0.96718:ℝ) ≤ exp (-0.033364) := by
          have h5 : log (0.96718:ℝ) ≤ -0.033364 := by
            have e : log (0.96718:ℝ) = -log (100000/96718) := by rw [← log_inv]; norm_num
            have : (0.033364:ℝ) ≤ log (100000/96718) := si_llb (by norm_num) (by norm_num)
            linarith
          exact (exp_log (by norm_num : (0:ℝ) < 0.96718)).symm.trans_le (exp_le_exp.2 h5)
        exact h4.trans h3
      rw [e]; linarith
    have D : 0.1172 ≤ (1 - 0.13) * si_Psi 0.15 0.38687 := by
      unfold si_Psi
      have e1 : log (0.15 / 0.38687 : ℝ) = -log (38687/15000) := by rw [← log_inv]; norm_num
      have e2 : ((1 - 0.15) / (1 - 0.38687) : ℝ) = 85000/61313 := by norm_num
      have h1 : log (38687/15000 : ℝ) ≤ 0.94747 := by
        have e : (38687/15000 : ℝ) = 2 * (38687/30000) := by norm_num
        rw [e, log_mul (by norm_num) (by norm_num)]
        have h2 := log_two_lt_d9
        have h3 : log (38687/30000 : ℝ) ≤ 0.25432 := si_lub (by norm_num) (by norm_num)
        linarith
      have h4 : (0.32665:ℝ) ≤ log (85000/61313) := si_llb (by norm_num) (by norm_num)
      rw [e1, e2]; linarith
    have h := si_d_lb (n := n) (b := b) (N := 0.15) (B := 0.13) (W0 := 0.38687) (D00 := 0.1172) (ct := 1.10)
      (by linarith) n1 (by norm_num) b0 (by linarith) (by norm_num) (by norm_num) hW D (by norm_num) (by norm_num) ?_
    · refine le_trans ?_ h
      rw [← hτ, ← hx]
      norm_num
      linarith
    · intro W W0 W1
      have h1 : (1.265:ℝ) ≤ log ((1 - 0.15) / (1 - W)) - log (0.15 / W) := by
        rw [← log_div (div_pos (by norm_num) (by linarith)).ne' (div_pos (by norm_num) (by linarith)).ne']
        have m : (3.55:ℝ) ≤ (1 - 0.15) / (1 - W) / (0.15 / W) := by
          have e : (1 - 0.15) / (1 - W) / (0.15 / W) = 17 / 3 * W / (1 - W) := by
            have : W ≠ 0 := by linarith
            field_simp; ring
          rw [e, le_div_iff₀ (by linarith)]; linarith
        have h2 : (1.265:ℝ) ≤ log 3.55 := by
          have e : (3.55:ℝ) = 2 * 1.775 := by norm_num
          rw [e, log_mul (by norm_num) (by norm_num)]
          have h3 := log_two_gt_d9
          have h4 : (0.5737:ℝ) ≤ log 1.775 := si_llb (by norm_num) (by norm_num)
          linarith
        exact h2.trans (log_le_log (by norm_num) m)
      have := mul_le_mul (show 0.87 ≤ 1 - b by linarith) h1 (by norm_num) m0.le
      linarith
  have Al : 0.810 + 0.68 * τ ≤
      exp (n / (1 - b) * (0.635 * log 0.40 + (1 - 0.635) * log (n * (2 * n) ^ (-b)))) := by
    have l2 := log_two_gt_d9
    have l2' := log_two_lt_d9
    have l4 : log (0.4:ℝ) = -log 2.5 := by rw [← log_inv]; norm_num
    have l25a : (0.91628:ℝ) ≤ log 2.5 := by
      have e : (2.5:ℝ) = 2 * 1.25 := by norm_num
      rw [e, log_mul (by norm_num) (by norm_num)]
      have h : (0.22314:ℝ) ≤ log 1.25 := si_llb (by norm_num) (by norm_num)
      linarith
    have l25b : log (2.5:ℝ) ≤ 0.91630 := by
      have e : (2.5:ℝ) = 2 * 1.25 := by norm_num
      rw [e, log_mul (by norm_num) (by norm_num)]
      have h : log (1.25:ℝ) ≤ 0.22315 := si_lub (by norm_num) (by norm_num)
      linarith
    have l15a : -(1.89713:ℝ) ≤ log 0.15 ∧ log (0.15:ℝ) ≤ -1.89711 := by
      have e : log (0.15:ℝ) = -(2 * log 2 + log (5/3)) := by
        have e2 : (0.15:ℝ) = (2 ^ 2 * (5/3))⁻¹ := by norm_num
        rw [e2, log_inv, log_mul (by norm_num) (by norm_num), log_pow]; norm_num
      have h1 : (0.510824:ℝ) ≤ log (5/3) := si_llb (by norm_num) (by norm_num)
      have h2 : log (5/3 : ℝ) ≤ 0.510827 := si_lub (by norm_num) (by norm_num)
      constructor <;> linarith
    have h := si_Astar (n := n) (b := b) (N := 0.15) (B := 0.13) (A0 := 0.8106) (by linarith) n1 (by norm_num) b0
      (by linarith) (by norm_num) ?_ ?_ (by norm_num)
    · refine le_trans ?_ h
      rw [← hτ]; linarith
    · rw [l4]
      rw [div_add' _ _ _ (by norm_num), div_add' _ _ _ (by norm_num), div_le_iff₀ (by norm_num)]
      linarith [l15a.2]
    · rw [l4]
      have h8 : log (0.8106:ℝ) ≤ -0.20998 := by
        have e : log (0.8106:ℝ) = -log (10000/8106) := by rw [← log_inv]; norm_num
        have : (0.20998:ℝ) ≤ log (10000/8106) := si_llb (by norm_num) (by norm_num)
        linarith
      refine h8.trans ?_
      ring_nf
      linarith [l15a.1]
  have Cu : 1 - n / (1 - b) + 1.80 * b ≤ 1.062 + 1.15 * τ - 1.60 * x := by
    have : n / (1 - b) ≥ 1 + 1.80 * b - (1.062 + 1.15 * τ - 1.60 * x) := by
      rw [ge_iff_le, le_div_iff₀ m0, ne, be]
      nlinarith only [τ0, τ1, x0, x1, mul_nonneg τ0 x0, sq_nonneg x]
    linarith
  have cu : (1 - 1.5 * b) ^ 2 + 0.008 ≤ 0.657 + 2.71 * x := by
    rw [be]
    nlinarith only [mul_nonneg x0 (show 0 ≤ 0.13 - x by linarith)]
  have prod : 0.398 + 0.43 * τ + 0.51 * x ≤ (0.810 + 0.68 * τ) -
      (1.062 + 1.15 * τ - 1.60 * x) * ((0.421 + 0.14 * τ) + (0.354 + 0.17 * x - 0.53 * τ)) / 2 := by
    nlinarith only [τ0, τ1, x0, x1, mul_nonneg τ0 (show 0 ≤ 0.025 - τ by linarith),
      mul_nonneg x0 (show 0 ≤ 0.13 - x by linarith), mul_nonneg τ0 x0, sq_nonneg x]
  have res := si_first (Q := 0.354 + 0.17 * x - 0.53 * τ) (K := 0.421 + 0.14 * τ)
    (ds := 0.1205 + 1.06 * τ + 0.11 * x) (As := 0.810 + 0.68 * τ) (Cs := 1.062 + 1.15 * τ - 1.60 * x)
    (cs := 0.657 + 2.71 * x) hb hab hs p (by linarith) (by linarith) b13 (by linarith)
    (fun t => si_KB hb hab hs p (by linarith) (by linarith) t) (by linarith) (by linarith) (by linarith)
    dl (by linarith) Al Cu cu (le_trans (by linarith) prod) ?_
  · exact res t hP
  · refine lt_of_lt_of_le (b := (0.1205 + 1.06 * τ + 0.11 * x) * (0.398 + 0.43 * τ + 0.51 * x)) ?_
      (mul_le_mul_of_nonneg_left prod (by linarith))
    have e : 0.421 + 0.14 * τ - (0.354 + 0.17 * x - 0.53 * τ) = 0.067 + 0.67 * τ - 0.17 * x := by ring
    rw [e]
    nlinarith only [τ0, τ1, τx, x0, x1, sq_nonneg (τ - x), sq_nonneg (x - 1.4 * τ), mul_nonneg τ0 x0,
      mul_nonneg τ0 (show 0 ≤ 0.025 - τ by linarith)]

end
end Smol1
