import Pos.S15In
import Pos.S15Ih
/-! S15 profile estimates, part o0: RISE-TRANSFER, small `q`. -/
open MeasureTheory Set Filter Topology Real Bio.smoluchowski_self_similar_uniqueness
namespace Smol1
noncomputable section

/-- `z e^{-z} ≤ .095 e^{E}` with `E ≤ k` gives `z < z1` -/
lemma si_zb {z e k z1 M N : ℝ} (hz : z * exp (-z) ≤ 0.095 * exp e) (ek : e ≤ k) (hM : exp k ≤ M) (hN : exp z1 ≤ N)
    (N0 : 0 < N) (num : 0.095 * M * N < z1) (z1' : z ≤ 1) (z10 : 0 ≤ z1) : z < z1 := by
  refine si_zmono ?_ z1' z10
  have h1 : 0.095 * exp e ≤ 0.095 * M := mul_le_mul_of_nonneg_left ((exp_le_exp.2 ek).trans hM) (by norm_num)
  have h2 : z1 * N⁻¹ ≤ z1 * exp (-z1) := by
    rw [exp_neg]
    exact mul_le_mul_of_nonneg_left (inv_anti₀ (exp_pos _) hN) z10
  refine lt_of_le_of_lt (hz.trans h1) (lt_of_lt_of_le ?_ h2)
  rw [← div_eq_mul_inv, lt_div_iff₀ N0]; exact num

lemma si_expl {x y : ℝ} (y0 : 0 < y) (h : x ≤ log y) : exp x ≤ y := (le_log_iff_exp_le y0).1 h

/-- `X = (1+2.22 q)^{4.8}` at the right end of an interval -/
lemma si_X {q hi X : ℝ} (q0 : 0 ≤ q) (qh : q ≤ hi) (X0 : 0 ≤ X) (h : (1 + 2.22 * hi) ^ 24 ≤ X ^ 5) :
    (1 + 2.22 * q) ^ (4.8:ℝ) ≤ X :=
  (rpow_le_rpow (by linarith) (by linarith) (by norm_num)).trans
    (si_pow (p := 24) (q := 5) (by linarith) X0 (by norm_num) h (by norm_num))

/-- the bounds for `z` at the three sizes of `F` -/
lemma si_zz {b C F L n z : ℝ} (hb : 0 < b) (C0 : 0 < C) (C1 : 1.08 ≤ C) (hF : F ≤ b * C) (L1 : 1.66 ≤ L)
    (b13 : b ≤ 0.13) (n0 : 0.10 ≤ n) (np : 0 < n) (bn : b < n) (z8 : z ≤ 1)
    (hz : z * exp (-z) ≤ 0.095 * exp ((b * (log (b / (L * F)) - 1) + F / C) / n)) :
    (0.02106 ≤ F → z < 0.2) ∧ (0.02976 ≤ F → z < 0.145) ∧ (0.0372 ≤ F → z < 0.118) := by
  have bl : ∀ Fs : ℝ, Fs ≤ F → Fs / C ≤ b := fun Fs h => by
    rw [div_le_iff₀ C0]; exact h.trans hF
  have z20 : 0.02106 ≤ F → z < 0.2 := fun Fs => by
    have e1 := si_expo hb C0 (by norm_num : (0:ℝ) < 0.02106) Fs hF L1
    have l : log (b / (1.66 * 0.02106)) ≤ 1.315 := by
      have h1 : log (b / (1.66 * 0.02106)) ≤ log (0.13 / (1.66 * 0.02106)) :=
        log_le_log (div_pos hb (by norm_num)) (div_le_div_of_nonneg_right b13 (by norm_num))
      have h2 : log (0.13 / (1.66 * 0.02106)) = log 2 + log (0.13 / (1.66 * 0.02106) / 2) := by
        rw [← log_mul two_ne_zero (by norm_num)]; congr 1; ring
      have h3 : log (0.13 / (1.66 * 0.02106) / 2) ≤ 0.6205 := si_lub (by norm_num) (by norm_num)
      have := log_two_lt_d9
      linarith
    have e2 : (b * (log (b / (L * F)) - 1) + F / C) / n ≤ 0.52 := by
      rw [div_le_iff₀ np]
      have h1 := mul_le_mul_of_nonneg_left (show log (b / (1.66 * 0.02106)) - 1 ≤ 0.315 by linarith) hb.le
      have h2 : 0.02106 / C ≤ 0.0196 := by rw [div_le_iff₀ C0]; linarith
      linarith
    exact si_zb (k := 0.52) (z1 := 0.2) (M := 1.683) (N := 1.2215) hz e2
      (si_expl (by norm_num) (si_llb (by norm_num) (by norm_num)))
      (si_expl (by norm_num) (si_llb (by norm_num) (by norm_num))) (by norm_num) (by norm_num) z8 (by norm_num)
  have zz : ∀ Fs lg k z1' M N : ℝ, 0 < Fs → Fs ≤ F → 0 ≤ k → log (0.13 / (1.66 * Fs)) ≤ lg →
      0.13 * (lg - 1) + Fs / 1.08 ≤ k * 0.1 → exp k ≤ M → exp z1' ≤ N → 0 < N → 0.095 * M * N < z1' → 0 ≤ z1' →
      z < z1' := by
    intro Fs lg k z1' M N Fs0 FsF k0 hl num hM hN N0 hv z10
    have e1 := si_expo hb C0 Fs0 FsF hF L1
    have e2 := si_expc (v := k * 0.1) C0 (by linarith) Fs0 (bl Fs FsF) b13 (by positivity) (by
      have h1 : Fs / C ≤ Fs / 1.08 := div_le_div_of_nonneg_left Fs0.le (by norm_num) C1
      linarith)
    have e3 : (b * (log (b / (L * F)) - 1) + F / C) / n ≤ k := by
      rw [div_le_iff₀ np]
      have := mul_le_mul_of_nonneg_left n0 k0
      linarith
    exact si_zb hz e3 hM hN N0 hv z8 z10
  have z145 : 0.02976 ≤ F → z < 0.145 := fun h => by
    have l : log (0.13 / (1.66 * 0.02976)) ≤ 0.9677 := by
      have h2 : log (0.13 / (1.66 * 0.02976)) = log 2 + log (0.13 / (1.66 * 0.02976) / 2) := by
        rw [← log_mul two_ne_zero (by norm_num)]; congr 1; ring
      have h3 : log (0.13 / (1.66 * 0.02976) / 2) ≤ 0.2745 := si_lub (by norm_num) (by norm_num)
      have := log_two_lt_d9
      linarith
    exact zz 0.02976 0.9677 0.24 0.145 1.2713 1.1561 (by norm_num) h (by norm_num) l (by norm_num)
      (si_expl (by norm_num) (si_llb (by norm_num) (by norm_num)))
      (si_expl (by norm_num) (si_llb (by norm_num) (by norm_num))) (by norm_num) (by norm_num) (by norm_num)
  have z118 : 0.0372 ≤ F → z < 0.118 := fun h => by
    have l : log (0.13 / (1.66 * 0.0372)) ≤ 0.7450 := by
      have h2 : log (0.13 / (1.66 * 0.0372)) = log 2 + log (0.13 / (1.66 * 0.0372) / 2) := by
        rw [← log_mul two_ne_zero (by norm_num)]; congr 1; ring
      have h3 : log (0.13 / (1.66 * 0.0372) / 2) ≤ 0.0515 := si_lub (by norm_num) (by norm_num)
      have := log_two_lt_d9
      linarith
    exact zz 0.0372 0.7450 0.03 0.118 1.03046 1.12525 (by norm_num) h (by norm_num) l (by norm_num)
      (si_expl (by norm_num) (si_llb (by norm_num) (by norm_num)))
      (si_expl (by norm_num) (si_llb (by norm_num) (by norm_num))) (by norm_num) (by norm_num) (by norm_num)
  exact ⟨z20, z145, z118⟩

set_option maxHeartbeats 400000 in
/-- `q ≤ .026` -/
lemma si_rise_small {a b L : ℝ} {φ : ℝ → ℝ} (hb : 0 < b) (hab : b < a) (hs : a + b < 1) (p : Pr a b φ)
    (n0 : 0.10 ≤ 1 - a) (n1 : 1 - a ≤ 0.15) (bn : b < 1 - a) (b13 : b ≤ 0.13) (L1 : 1.66 ≤ L) (t : ℝ) (cq : Qp a b (dens φ) t ≤ 0.026)
    (hP : Pp a b (dens φ) t ≤ 0.72 * (1 - a)) (hq : Qp a b (dens φ) t ≤ 0.150)
    (hF : Qp a b (dens φ) t * (1 - sl b (dens φ) t) ≤ b * (2.2:ℝ) ^ (1 - a))
    (hz : 1.135 * ps_Z a b (dens φ) t / (1 - a) * exp (-(1.135 * ps_Z a b (dens φ) t / (1 - a)))
      ≤ 0.095 * exp ((b * (log (b / (L * (Qp a b (dens φ) t * (1 - sl b (dens φ) t)))) - 1)
        + Qp a b (dens φ) t * (1 - sl b (dens φ) t) / (2.2:ℝ) ^ (1 - a)) / (1 - a))) :
    (b - Qp a b (dens φ) t * (1 - sl b (dens φ) t) / (2.2:ℝ) ^ (1 - a))
        * (Pp a b (dens φ) t * Mt (dens φ) b t * (1 + (1 - sl a (dens φ) t) / (1 - sl b (dens φ) t))
          - 1.135 * ps_Z a b (dens φ) t)
      < (1 - a - 1.135 * ps_Z a b (dens φ) t) * (Qp a b (dens φ) t * (1 - sl b (dens φ) t))
        * ps_Tq a (Qp a b (dens φ) t) / (2.2:ℝ) ^ (1 - a) := by
  set n := 1 - a with hnn
  set C := (2.2:ℝ) ^ n with hCd
  set F := Qp a b (dens φ) t * (1 - sl b (dens φ) t) with hFd
  set J := Pp a b (dens φ) t * Mt (dens φ) b t * (1 + (1 - sl a (dens φ) t) / (1 - sl b (dens φ) t)) with hJd
  set T := ps_Tq a (Qp a b (dens φ) t) with hTd
  set Z := ps_Z a b (dens φ) t with hZd
  set z := 1.135 * Z / n with hzd
  have H := adm hb hab hs p t
  set q := Qp a b (dens φ) t with hqd
  set P := Pp a b (dens φ) t with hPd
  set u := sl a (dens φ) t with hud
  set w := sl b (dens φ) t with hwd
  have q0 : 0 < q := H.Q0
  have P0 : 0 < P := H.P0
  have w0 : 0 < w := H.w0
  have wu : w ≤ u := H.wu
  have u1 : u < 1 := H.u1
  have u0 : 0 ≤ u := w0.le.trans wu
  have w1 : w < 1 := wu.trans_lt u1
  have a85 : (0.85:ℝ) ≤ a := by linarith
  have a0 : 0 < a := by linarith
  have np : 0 < n := by linarith
  have P108 : P ≤ 0.108 := by linarith
  have C1 : 1.08 ≤ C := by
    refine le_trans ?_ (rpow_le_rpow_of_exponent_le (x := 2.2) (by norm_num) n0)
    exact si_root (p := 1) (q := 10) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have C2 : C ≤ 1.126 := by
    have h := (ps_C (a := a) (by linarith) (by linarith)).2
    rwa [← hnn, ← hCd] at h
  have C0 : 0 < C := by linarith
  have F0 : 0 < F := mul_pos q0 (sub_pos.2 w1)
  have eT : T = q / (C - q) := rfl
  have Cq : 0.93 ≤ C - q := by linarith
  have T0 : 0 < T := by rw [eT]; exact div_pos q0 (by linarith)
  have Tl : q / C ≤ T := by rw [eT]; exact div_le_div_of_nonneg_left q0.le (by linarith) (by linarith)
  have Tu : T ≤ q / 0.93 := by rw [eT]; exact div_le_div_of_nonneg_left q0.le (by norm_num) Cq
  set D := (1.35 + 0.60 * T) * T with hD
  have D0 : 0 ≤ D := mul_nonneg (by linarith) T0.le
  have Dq : D ≤ 1.57 * q := by
    have h1 : 1.35 + 0.60 * T ≤ 1.45 := by
      have : q / 0.93 ≤ 0.1614 := by rw [div_le_iff₀ (by norm_num)]; linarith
      linarith
    have h2 := mul_le_mul h1 Tu T0.le (by norm_num : (0:ℝ) ≤ 1.45)
    have e : q / 0.93 = q * (100 / 93) := by ring
    rw [e] at h2
    rw [hD]; linarith
  have eZ : Z = P * (u - D * w) := rfl
  have ZP : Z ≤ P := by
    rw [eZ]
    refine mul_le_of_le_one_right P0.le ?_
    have := mul_nonneg D0 w0.le
    linarith
  have enz : n * z = 1.135 * Z := by rw [hzd]; field_simp
  have z1 : z ≤ 1.135 * (P / n) := by
    have e : 1.135 * (P / n) = 1.135 * P / n := by ring
    rw [e, hzd]; exact div_le_div_of_nonneg_right (by linarith) np.le
  have z8 : z ≤ 1 := by
    refine z1.trans ?_
    have : P / n ≤ 0.72 := by rw [div_le_iff₀ np]; linarith
    linarith
  have FbC : 0 ≤ b - F / C := by rw [sub_nonneg, div_le_iff₀ C0]; exact hF
  have RHS0 : 0 < (n - 1.135 * Z) * F * T / C := by
    have : 0 < n - 1.135 * Z := by linarith
    exact div_pos (mul_pos (mul_pos this F0) T0) C0
  rcases le_or_gt (J - 1.135 * Z) 0 with c0 | c0
  · exact lt_of_le_of_lt (mul_nonpos_of_nonneg_of_nonpos FbC c0) RHS0
  set R := (1 - u) / (1 - w) with hR
  have R0 : 0 ≤ R := div_nonneg (by linarith) (by linarith)
  have R1 : R ≤ 1 := by rw [hR, div_le_one (by linarith)]; linarith
  have eR : R * (1 - w) = 1 - u := by rw [hR]; exact div_mul_cancel₀ _ (by linarith : (1:ℝ) - w ≠ 0)
  set j := max R D with hj
  have Rj : R ≤ j := le_max_left _ _
  have Dj : D ≤ j := le_max_right _ _
  have Zj : P * (1 - j) ≤ Z := by
    rw [eZ]
    refine mul_le_mul_of_nonneg_left ?_ P0.le
    have h1 := mul_le_mul_of_nonneg_right Rj (show 0 ≤ 1 - w by linarith)
    have h2 := mul_le_mul_of_nonneg_right Dj w0.le
    nlinarith only [h1, h2, eR]
  have Mbp := ps_Mj_pos hb hab hs p t (j := b) (by linarith) (by linarith)
  have Mb12 : Mt (dens φ) b t ≤ 1.2 := (si_Mb4 hb hab hs p t).trans (si_4b hb.le b13)
  have hm1 := si_M1a (μ := 1.2) (Q := 0.15) (v := 0.108) hb hab hs p t P108 Mb12 (by linarith) (by norm_num) (by norm_num)
  have Mb38 := si_Mbm (B := 0.13) (μ := 1.038) hb hab hs p t b13 hm1 (by norm_num)
    (si_pow (p := 13) (q := 100) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num))
  have JM : ∀ M : ℝ, Mt (dens φ) b t ≤ M → J - 1.135 * Z ≤ P * (M * (1 + j) - 1.135 * (1 - j)) := by
    intro M hM
    have h1 : J ≤ P * M * (1 + j) :=
      mul_le_mul (mul_le_mul_of_nonneg_left hM P0.le) (by linarith) (by linarith)
        (mul_nonneg P0.le (Mbp.le.trans hM))
    nlinarith only [h1, Zj]
  have ba : b / a ≤ 13 / 85 := by rw [div_le_iff₀ a0]; linarith
  have ba0 : 0 ≤ b / a := div_nonneg hb.le a0.le
  have wq : w ≤ P * q⁻¹ ^ ((13:ℝ) / 85) := by
    refine H.wP.trans (mul_le_mul_of_nonneg_left ?_ P0.le)
    have qi : 1 ≤ q⁻¹ := (one_le_inv₀ q0).2 (by linarith)
    refine (rpow_le_rpow (div_nonneg u0 q0.le) ?_ ba0).trans (rpow_le_rpow_of_exponent_le qi ba)
    rw [div_eq_mul_inv]; exact mul_le_of_le_one_left (inv_nonneg.2 q0.le) u1.le
  have I : R * P ^ (n / (1 - b)) * (1 + R) ^ (n / (1 - b)) ≤ q * (1 + R) := by
    have h : (1 - u) / (2 - u - w) ≤ q * ((1 - w) / (2 - u - w) / P) ^ (n / (1 - b)) := H.I2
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
    have k : 0 < P ^ (n / (1 - b)) * (1 + R) ^ (n / (1 - b)) :=
      mul_pos (rpow_pos_of_pos P0 _) (rpow_pos_of_pos R1' _)
    have h2 := mul_le_mul_of_nonneg_right h k.le
    have e3 : q * (P ^ (n / (1 - b)) * (1 + R) ^ (n / (1 - b)))⁻¹ * (1 + R) * (P ^ (n / (1 - b)) * (1 + R) ^ (n / (1 - b)))
        = q * (1 + R) := by field_simp
    rw [e3] at h2
    linear_combination h2
  have s26 : (0.026:ℝ)⁻¹ ^ ((13:ℝ) / 85) ≤ 1.75 :=
    si_pow (p := 13) (q := 85) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hm := si_M1a (μ := 1.038) (Q := 0.026) (v := 0.108) hb hab hs p t P108 Mb38 cq (by norm_num) (by norm_num)
  have Mb18 := si_Mbm (B := 0.13) (μ := 1.018) hb hab hs p t b13 hm (by norm_num)
    (si_pow (p := 13) (q := 100) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num))
  have J1 := JM 1.018 Mb18
  have j54 : 0.054 < j := by
    by_contra c
    push Not at c
    have : P * (1.018 * (1 + j) - 1.135 * (1 - j)) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos P0.le (by linarith)
    linarith
  have jR : j = R := by
    rw [hj]; refine max_eq_left ?_
    by_contra c
    push Not at c
    have : j = D := by rw [hj]; exact max_eq_right c.le
    linarith
  set h := R / 0.054 with hh
  have h1 : 1 ≤ h := by rw [hh, one_le_div (by norm_num)]; linarith
  have eh : 0.054 * h = R := by rw [hh]; ring
  have PN := si_Pnh (n := n) (b := b) (P := P) (q := q) (a := 0.054) (h := h) np n1 hb.le b13 P0 q0 (by norm_num) h1
    (by linarith) (by rw [eh]; exact I) (by rw [div_le_iff₀ (by norm_num)]; linarith)
  set k := (q / 0.026) ^ (5.8:ℝ) with hk
  have x0 : 0 < q / 0.026 := div_pos q0 (by norm_num)
  have x1 : q / 0.026 ≤ 1 := by rw [div_le_one (by norm_num)]; exact cq
  have k0 : 0 < k := rpow_pos_of_pos x0 _
  have k1 : k ≤ 1 := rpow_le_one x0.le x1 (by norm_num)
  have cst : (1 + 0.054) ^ (4.8:ℝ) * (q / 0.054) ^ (5.8:ℝ) / 0.15 ≤ 0.14 * k := by
    have e : q / 0.054 = q / 0.026 * (13 / 27) := by ring
    have c1 : (1 + 0.054 : ℝ) ^ (4.8:ℝ) ≤ 1.301 := by
      refine (rpow_le_rpow_of_exponent_le (by norm_num) (show (4.8:ℝ) ≤ (5:ℕ) by norm_num)).trans ?_
      rw [rpow_natCast]; norm_num
    have c2 : (13 / 27 : ℝ) ^ (5.8:ℝ) ≤ 0.01444 :=
      si_pow (p := 29) (q := 5) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    rw [e, mul_rpow x0.le (by norm_num), ← hk, div_le_iff₀ (by norm_num)]
    have h3 := mul_le_mul c1 c2 (by positivity) (by norm_num)
    have h4 := mul_le_mul_of_nonneg_left h3 k0.le
    nlinarith only [h4, k0]
  have hn : 0 < h := by linarith
  have hm34 : h ^ (-(3.4:ℝ)) ≤ 1 := rpow_le_one_of_one_le_of_nonpos h1 (by norm_num)
  have hm0 : 0 < h ^ (-(3.4:ℝ)) := rpow_pos_of_pos hn _
  have PN2 : P / n ≤ 0.14 * k * h ^ (-(3.4:ℝ)) := PN.trans (mul_le_mul_of_nonneg_right cst hm0.le)
  have PN3 : P / n ≤ 0.14 * k := PN2.trans (mul_le_of_le_one_right (by positivity) hm34)
  have z16 : z ≤ 0.16 := z1.trans (by linarith)
  have w37 : w ≤ 0.037 := by
    have P1 : P ≤ 0.021 * k := by
      have h1 := (div_le_iff₀ np).1 PN3
      have h2 := mul_le_mul_of_nonneg_left n1 (show 0 ≤ 0.14 * k by positivity)
      linarith
    have kx : k ≤ (q / 0.026) ^ ((13:ℝ) / 85) := rpow_le_rpow_of_exponent_ge x0 x1 (by norm_num)
    have e : (q / 0.026) ^ ((13:ℝ) / 85) * q⁻¹ ^ ((13:ℝ) / 85) = (0.026:ℝ)⁻¹ ^ ((13:ℝ) / 85) := by
      rw [← mul_rpow x0.le (inv_nonneg.2 q0.le)]
      congr 1
      field_simp
    have qq : 0 ≤ q⁻¹ ^ ((13:ℝ) / 85) := rpow_nonneg (inv_nonneg.2 q0.le) _
    have h1 := mul_le_mul_of_nonneg_right (P1.trans (mul_le_mul_of_nonneg_left kx (by norm_num))) qq
    rw [mul_assoc, e] at h1
    linarith
  have FT : 0.7595 * q ^ 2 ≤ F * T / C := by
    have h1 : q * 0.963 ≤ F := mul_le_mul_of_nonneg_left (by linarith) q0.le
    have h2 := mul_le_mul h1 Tl (div_nonneg q0.le C0.le) F0.le
    have h3 := div_le_div_of_nonneg_right h2 C0.le
    refine le_trans ?_ h3
    have e : q * 0.963 * (q / C) / C = 0.963 * q ^ 2 / C ^ 2 := by ring
    rw [e, le_div_iff₀ (by positivity)]
    have := pow_le_pow_left₀ C0.le C2 2
    have := mul_le_mul_of_nonneg_left this (show 0 ≤ 0.7595 * q ^ 2 by positivity)
    nlinarith only [this, sq_nonneg q]
  have RHS : n * (0.637 * q ^ 2) ≤ (n - 1.135 * Z) * F * T / C := by
    have e : (n - 1.135 * Z) * F * T / C = (n * (1 - z)) * (F * T / C) := by rw [← enz]; ring
    have h1 : n * 0.84 ≤ n * (1 - z) := mul_le_mul_of_nonneg_left (by linarith) np.le
    have h2 := mul_le_mul h1 FT (by positivity) (mul_nonneg np.le (by linarith))
    rw [e]; refine le_trans ?_ h2
    have := mul_nonneg np.le (sq_nonneg q)
    nlinarith only [this]
  have LHS : (b - F / C) * (J - 1.135 * Z) ≤ n * (0.51 * q ^ 2) := by
    have J2 : J - 1.135 * Z ≤ P * (2.153 * (0.054 * (h - 1))) := by
      refine J1.trans (mul_le_mul_of_nonneg_left ?_ P0.le)
      linarith
    have hmx : (h - 1) * h ^ (-(3.4:ℝ)) ≤ 0.16 := by
      rw [rpow_neg hn.le, ← div_eq_mul_inv, div_le_iff₀ (rpow_pos_of_pos hn _)]
      exact si_hmax1 h1
    have kq : k ≤ (q / 0.026) ^ 2 := by
      rw [← rpow_natCast]
      exact rpow_le_rpow_of_exponent_ge x0 x1 (by norm_num)
    have P2 : P ≤ n * (0.14 * k * h ^ (-(3.4:ℝ))) := by
      have := (div_le_iff₀ np).1 PN2
      linarith
    have h2 : (b - F / C) ≤ 0.13 := by
      have := div_nonneg F0.le C0.le
      linarith
    have h3 := mul_le_mul h2 J2 c0.le (by norm_num : (0:ℝ) ≤ 0.13)
    have h4 := mul_le_mul_of_nonneg_right P2 (show 0 ≤ 2.153 * (0.054 * (h - 1)) by
      have := sub_nonneg.2 h1; positivity)
    have h5 := mul_le_mul_of_nonneg_left hmx (show 0 ≤ 0.13 * (n * (0.14 * k) * (2.153 * 0.054)) by positivity)
    have h6 := mul_le_mul_of_nonneg_left kq (show 0 ≤ 0.13 * (n * 0.14 * (2.153 * 0.054)) * 0.16 by positivity)
    have h7 := mul_le_mul_of_nonneg_left h4 (show (0:ℝ) ≤ 0.13 by norm_num)
    have e : (q / 0.026) ^ 2 = q ^ 2 * (250000 / 169) := by ring
    rw [e] at h6
    have := mul_nonneg np.le (sq_nonneg q)
    nlinarith only [h3, h5, h6, h7, this]
  have := mul_pos np (pow_pos q0 2)
  nlinarith only [LHS, RHS, this]

end
end Smol1
