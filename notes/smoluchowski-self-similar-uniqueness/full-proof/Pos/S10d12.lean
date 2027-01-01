import Pos.S10d11
import Pos.S10d8
import Pos.S10c
import Pos.Adm
import Pos.Pass4
import Pos.Shared7
import Pos.S10p
/-! S10, EXCURSION-TURN (PAPER.md 6951-7100): `s10_before` and `s10_high`. -/
open MeasureTheory Set Filter Topology Real Bio.smoluchowski_self_similar_uniqueness
namespace Smol1
noncomputable section

/-- `Ψ_n` decreases in `n` up to `.10` -/
lemma s10t_Psi_n {n W : ℝ} (n0 : 0 < n) (n1 : n ≤ 0.10) (W0 : 0.10 ≤ W) (W1 : W < 1) :
    s06_Psi 0.10 W ≤ s06_Psi n W := by
  have d : ∀ y ∈ Icc n 0.10, HasDerivAt (fun y => s06_Psi y W) (log (y * (1 - W) / (W * (1 - y)))) y := fun y hy =>
    s06_Psi_dn (by linarith [hy.1]) (by linarith [hy.2]) (by linarith) W1
  have an : AntitoneOn (fun y => s06_Psi y W) (Icc n 0.10) := by
    refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc _ _)
      (fun y hy => (d y hy).continuousAt.continuousWithinAt) (fun y hy => (d y (interior_subset hy)).hasDerivWithinAt)
      (fun y hy => ?_)
    have h := interior_subset hy
    have W0' : 0 < W := by linarith
    have y1 : y < 1 := by linarith [h.2]
    refine log_nonpos (div_nonneg (mul_nonneg (by linarith [h.1]) (by linarith)) (mul_nonneg W0'.le (by linarith))) ?_
    rw [div_le_one (mul_pos W0' (by linarith))]
    have e1 : y * (1 - W) = y - y * W := by ring
    have e2 : W * (1 - y) = W - y * W := by ring
    linarith [h.2]
  exact an ⟨le_rfl, n1⟩ ⟨n1, le_rfl⟩ n1

/-- the facts at every point -/
lemma s10t_Tp_of {a b : ℝ} {φ : ℝ → ℝ} (hb : 0 < b) (hab : b < a) (hs : a + b < 1) (p : Pr a b φ)
    (ha : 0.90 ≤ a) (ha' : a ≤ 0.93) (t : ℝ) :
    s10t_Tp a b (Qp a b (dens φ) t) (Pp a b (dens φ) t) (sl a (dens φ) t) (sl b (dens φ) t) (Mt (dens φ) 1 t)
      (Mt (dens φ) b t) := by
  have A := adm hb hab hs p t
  have L3 := (ad_L3 hb hab hs p t).2.2.2
  have n0 : 0.07 ≤ 1 - a := by linarith
  have n1 : 1 - a ≤ 0.10 := by linarith
  have bn : b < 1 - a := by linarith
  have b1 : b ≤ 0.10 := by linarith
  have u0 : 0 < sl a (dens φ) t := lt_of_lt_of_le A.w0 A.wu
  have q44 : ∀ x, Qp a b (dens φ) x ≤ 0.442 := fun x => by
    have := ps_K90 hb hab hs p n0 n1 x
    linarith
  have far : ∀ x : ℝ, ∃ s ≤ x, ps_Wf b (Pp a b (dens φ) s) ≤ 1 - a := by
    intro x
    obtain ⟨s, sx, hs'⟩ := (ps_left hb hab hs p).2 0.05 (by norm_num) x
    refine ⟨s, sx, ?_⟩
    have P0 := (adm hb hab hs p s).P0
    have h1 := rpow_le_one (x := 2 * Pp a b (dens φ) s) (z := b/(1-b)) (by linarith) (by linarith)
      (div_nonneg hb.le (by linarith))
    have h2 := mul_le_mul_of_nonneg_left h1 P0.le
    unfold ps_Wf; linarith
  have ceil : 1 - a < ps_Wf b (Pp a b (dens φ) t) →
      Qp a b (dens φ) t ≤ 0.442 * exp (- s06_Psi (1-a) (ps_Wf b (Pp a b (dens φ) t))) := by
    intro h
    obtain ⟨s, sx, hs'⟩ := far t
    exact s10t_ceil3 hb hab hs p (by linarith) (by linarith) sx hs' h (fun x _ => q44 x)
  refine
    { ha := ha, ha' := ha', b0 := hb, bn := bn, q0 := A.Q0, q44 := q44 t, P0 := A.P0, P68 := ?_
      w0 := A.w0, wu := A.wu, u1 := A.u1
      wP := s10t_wP ha hb b1 A.P0 A.Q0 (le_trans (q44 t) (by norm_num)) u0 A.u1.le A.wP
      wl := s10t_wlow hb hab hs p b1 t
      M0 := A.M0, M4 := A.M4, Mb0 := (ps_Mj_pos hb hab hs p t (j := b) (by linarith) (by linarith)).le
      Mbl := L3, I1 := A.I1, L4 := ad_L4 hb hab hs p t, Ml := ps_M1_le hb hab hs p t
      q34 := fun h => ?_, q31 := fun h => ?_, Qb := fun h1 h2 => ?_ }
  · have := s10_peak hb hab hs p ha ha' t
    linarith
  · have := s10_ascent hb hab hs p ha ha' t h
    linarith
  · have P0 := A.P0
    have We : Pp a b (dens φ) t ≤ ps_Wf b (Pp a b (dens φ) t) := by
      unfold ps_Wf
      have h1 := one_le_rpow (x := 2 * Pp a b (dens φ) t) (z := b/(1-b)) (by linarith) (div_nonneg hb.le (by linarith))
      have := mul_le_mul_of_nonneg_left h1 P0.le
      linarith
    have W5 : 0.50 ≤ ps_Wf b (Pp a b (dens φ) t) := h.trans We
    have W1 : ps_Wf b (Pp a b (dens φ) t) < 1 := lt_of_le_of_lt A.Pw (lt_of_le_of_lt A.wu A.u1)
    have c := ceil (by linarith)
    have Ψ : (0.365:ℝ) ≤ s06_Psi (1-a) (ps_Wf b (Pp a b (dens φ) t)) := by
      refine le_trans ?_ (s10t_Psi_n (by linarith) n1 (by linarith) W1)
      refine le_trans ?_ (s06_Psi_mono (by norm_num) (by norm_num) (by norm_num : (0.10:ℝ) ≤ 0.50) W5 W1)
      unfold s06_Psi
      have l2 := log_two_lt_d9
      have e5 : log (0.10/0.50) = -(2 * log 2 + log 1.25) := by
        have e4 : log 4 = 2 * log 2 := by rw [show (4:ℝ) = 2^2 by norm_num, log_pow]; norm_num
        rw [← e4, ← log_mul (by norm_num) (by norm_num), ← log_inv]; norm_num
      have a' : log 1.25 ≤ (0.22315:ℝ) := s10t_log_le (by rw [abs_of_nonneg (by norm_num)]; norm_num) (by norm_num)
        (by rw [abs_of_nonneg (by norm_num : (0:ℝ) ≤ 0.22315)]; norm_num)
      have b' : (0.5877:ℝ) ≤ log ((1-0.10)/(1-0.50)) := s10t_le_log (by rw [abs_of_nonneg (by norm_num)]; norm_num)
        (by rw [abs_of_nonneg (by norm_num : (0:ℝ) ≤ 0.5877)]; norm_num)
      rw [e5]; linarith
    refine c.trans ?_
    have e : exp (- s06_Psi (1-a) (ps_Wf b (Pp a b (dens φ) t))) ≤ 0.6945 := by
      refine (exp_le_exp.2 (neg_le_neg Ψ)).trans ?_
      have h := (abs_le.1 (s10t_exp_sum (a := -0.365) (by rw [abs_neg, abs_of_nonneg (by norm_num)]; norm_num))).2
      rw [abs_neg, abs_of_nonneg (by norm_num : (0:ℝ) ≤ 0.365)] at h
      norm_num at h ⊢
      linarith
    have := mul_le_mul_of_nonneg_left e (show (0:ℝ) ≤ 0.442 by norm_num)
    linarith
  · have Q := s10t_ceilQ (n := 1-a) (b := b) (K := 0.442) (P := Pp a b (dens φ) t) (q := Qp a b (dens φ) t) h1 h2 n0 n1 hb bn
      (fun _ h => ceil h) (by norm_num)
    exact Q.2.trans (s10t_Qlin h1 h2).1

/-- the start: `k ≤ 2.25 P` through `.44` and `P(.44) > .13` -/
lemma s10t_start44 {a b : ℝ} {φ : ℝ → ℝ} (hb : 0 < b) (hab : b < a) (hs : a + b < 1) (p : Pr a b φ)
    (ha : 0.90 ≤ a) (ha' : a ≤ 0.93) :
    ∃ τ : ℝ, 0.13 < Pp a b (dens φ) (τ + log 0.44) ∧ ∀ t ≤ τ + log 0.44,
      sl a (dens φ) t - sl b (dens φ) t ≤ 2.25 * Pp a b (dens φ) t := by
  obtain ⟨τ, hτ⟩ := s10t_start hb hab hs p
  have b1 : b ≤ 0.10 := by linarith
  set K := (6:ℝ) ^ (1 / (1 - b)) with hK
  have K6 : 6 ≤ K := by
    have h := rpow_le_rpow_of_exponent_le (x := (6:ℝ)) (by norm_num) (show (1:ℝ) ≤ 1/(1-b) by
      rw [le_div_iff₀ (by linarith)]; linarith)
    rwa [rpow_one] at h
  have l6 : log 6 ≤ (1.791761:ℝ) := by
    have e : log 6 = 2 * log 2 + log 1.5 := by
      have e4 : log 4 = 2 * log 2 := by rw [show (4:ℝ) = 2^2 by norm_num, log_pow]; norm_num
      rw [← e4, ← log_mul (by norm_num) (by norm_num)]; norm_num
    have a' : log 1.5 ≤ (0.405466:ℝ) := s10t_log_le (by rw [abs_of_nonneg (by norm_num)]; norm_num) (by norm_num)
      (by rw [abs_of_nonneg (by norm_num : (0:ℝ) ≤ 0.405466)]; norm_num)
    have := log_two_lt_d9
    linarith
  have K7 : K ≤ 7.33 := by
    refine (rpow_le_rpow_of_exponent_le (by norm_num) (show 1/(1-b) ≤ (10/9:ℝ) by
      rw [div_le_iff₀ (by linarith)]; linarith)).trans ?_
    refine s10t_pow_le (by norm_num) (by norm_num) ?_
    have e : log 7.33 = 3 * log 2 + log 0.91625 := by
      have e8 : log 8 = 3 * log 2 := by rw [show (8:ℝ) = 2^3 by norm_num, log_pow]; norm_num
      rw [← e8, ← log_mul (by norm_num) (by norm_num)]; norm_num
    have a' : (-0.0875:ℝ) ≤ log 0.91625 := s10t_le_log (by rw [abs_neg, abs_of_nonneg (by norm_num)]; norm_num)
      (by rw [abs_neg, abs_of_nonneg (by norm_num : (0:ℝ) ≤ 0.0875)]; norm_num)
    have := log_two_gt_d9
    rw [e]; linarith
  have K0 : 0 < K := by linarith
  have l44 : log 0.44 ≤ 0 := log_nonpos (by norm_num) (by norm_num)
  refine ⟨τ, ?_, fun t ht => ?_⟩
  · have h := (hτ (τ + log 0.44)).1
    rw [show τ + log 0.44 - τ = log 0.44 by ring, exp_log (by norm_num)] at h
    have P0 := (adm hb hab hs p (τ + log 0.44)).P0
    have e1 : exp (b * log 0.44) ≤ 1 := by
      rw [exp_le_one_iff]; exact mul_nonpos_of_nonneg_of_nonpos hb.le l44
    have h1 : 1 - exp (-(0.44 * K)) ≤ Pp a b (dens φ) (τ + log 0.44) * K := by
      refine h.trans (mul_le_mul_of_nonneg_right ?_ K0.le)
      have := mul_le_mul_of_nonneg_left e1 P0.le
      linarith
    have e25 : exp (-3.2252) ≤ 0.04 := by
      rw [exp_neg, inv_le_comm₀ (exp_pos _) (by norm_num), show (3.2252:ℝ) = 1 + 1 + 1 + 0.2252 by norm_num,
        exp_add, exp_add, exp_add]
      have e := exp_one_gt_d9
      have q := quadratic_le_exp_of_nonneg (by norm_num : (0:ℝ) ≤ 0.2252)
      have m := mul_le_mul e.le e.le (by norm_num) (exp_pos _).le
      have m2 := mul_le_mul m e.le (by norm_num) (mul_pos (exp_pos _) (exp_pos _)).le
      have m3 := mul_le_mul m2 q (by norm_num) (mul_pos (mul_pos (exp_pos _) (exp_pos _)) (exp_pos _)).le
      refine le_trans (by norm_num) m3
    -- concavity: `1 - e^{-x}` above its chord
    set lam := 0.44 * K / 3.2252 with hlam
    have lam0 : 0 ≤ lam := by rw [hlam]; exact div_nonneg (mul_nonneg (by norm_num) K0.le) (by norm_num)
    have lam1 : lam ≤ 1 := by rw [hlam, div_le_one (by norm_num)]; linarith
    have cv := convexOn_exp.2 (mem_univ (-3.2252:ℝ)) (mem_univ (0:ℝ)) lam0
      (show 0 ≤ 1 - lam by linarith) (show lam + (1 - lam) = 1 by ring)
    simp only [smul_eq_mul, mul_zero, add_zero, exp_zero, mul_one] at cv
    have e2 : lam * (-3.2252) = -(0.44 * K) := by rw [hlam]; field_simp <;> ring
    rw [e2] at cv
    have h2 := mul_le_mul_of_nonneg_left e25 lam0
    have h3 : 0.96 * lam ≤ 1 - exp (-(0.44 * K)) := by linarith
    have h4 : 0.13 * K < 0.96 * lam := by
      have e : 0.96 * lam = (0.96 * 0.44 / 3.2252) * K := by rw [hlam]; ring
      rw [e]; exact mul_lt_mul_of_pos_right (by norm_num) K0
    have h5 : 0.13 * K < Pp a b (dens φ) (τ + log 0.44) * K := lt_of_lt_of_le h4 (h3.trans h1)
    exact lt_of_mul_lt_mul_right h5 K0.le
  · have h := (hτ t).2
    have A := adm hb hab hs p t
    have w0 := A.w0
    have P0 := A.P0
    have E : (6:ℝ) ^ (b / (1 - b)) * exp (b * (t - τ)) ≤ 1.125 := by
      have e1 : (6:ℝ) ^ (b / (1 - b)) = K ^ b := by
        rw [hK, ← rpow_mul (by norm_num)]; congr 1; ring
      have e2 : exp (b * (t - τ)) ≤ (0.44:ℝ) ^ b := by
        rw [rpow_def_of_pos (by norm_num), exp_le_exp, mul_comm (log 0.44)]
        exact mul_le_mul_of_nonneg_left (by linarith) hb.le
      rw [e1]
      refine (mul_le_mul_of_nonneg_left e2 (rpow_nonneg K0.le _)).trans ?_
      rw [← mul_rpow K0.le (by norm_num)]
      refine (rpow_le_rpow (mul_nonneg K0.le (by norm_num)) (show K * 0.44 ≤ 3.2252 by linarith) hb.le).trans ?_
      refine (rpow_le_rpow_of_exponent_le (by norm_num) b1).trans ?_
      refine s10t_pow_le (by norm_num) (by norm_num) ?_
      have l1 : log 3.2252 ≤ (1.1712:ℝ) := by
        have e : log 3.2252 = 2 * log 2 + log (3.2252/4) := by
          have e4 : log 4 = 2 * log 2 := by rw [show (4:ℝ) = 2^2 by norm_num, log_pow]; norm_num
          rw [← e4, ← log_mul (by norm_num) (by norm_num)]; norm_num
        have a' : log (3.2252/4) ≤ (-0.2152:ℝ) := s10t_log_le (by rw [abs_neg, abs_of_nonneg (by norm_num)]; norm_num)
          (by norm_num) (by rw [abs_neg, abs_of_nonneg (by norm_num : (0:ℝ) ≤ 0.2152)]; norm_num)
        have := log_two_lt_d9
        rw [e]; linarith
      have l2 : (0.11773:ℝ) ≤ log 1.125 := s10t_le_log (by rw [abs_of_nonneg (by norm_num)]; norm_num)
        (by rw [abs_of_nonneg (by norm_num : (0:ℝ) ≤ 0.11773)]; norm_num)
      linarith
    have w1 : 0 ≤ 1 - sl b (dens φ) t := by linarith [A.wu, A.u1]
    have h1 := mul_le_mul_of_nonneg_right E P0.le
    have h2 : 0 ≤ 6 ^ (b / (1 - b)) * exp (b * (t - τ)) * Pp a b (dens φ) t :=
      mul_nonneg (mul_nonneg (rpow_nonneg (by norm_num) _) (exp_pos _).le) P0.le
    have h3 := mul_le_mul_of_nonneg_right (show 2 * (1 - sl b (dens φ) t) ≤ 2 by linarith) h2
    linarith

/-- EXCURSION-TURN, before the arrival: `h = 0`, `v = -.12` at `P ≥ .13` -/
theorem s10_before {a b : ℝ} {φ : ℝ → ℝ} (hb : 0 < b) (hab : b < a) (hs : a + b < 1) (p : Pr a b φ)
    (ha : 0.90 ≤ a) (ha' : a ≤ 0.93) {τ : ℝ} (start : ∀ t ≤ τ + log 0.44,
      sl a (dens φ) t - sl b (dens φ) t ≤ 2.25 * Pp a b (dens φ) t) (t : ℝ)
    (before : ∀ r, τ + log 0.44 ≤ r → r ≤ t → (1-a)/1.30 < Pp a b (dens φ) r) :
    s10_sign a b (Qp a b (dens φ) t) (Pp a b (dens φ) t) (sl a (dens φ) t) (sl b (dens φ) t) 0
      (if 0.13 ≤ Pp a b (dens φ) t then -0.12 else 0) False := by
  have H := s10t_Tp_of hb hab hs p ha ha' t
  have D := s10t_before_D H
  have AB := s10t_AB (q := Qp a b (dens φ) t) (P := Pp a b (dens φ) t) ha ha' H.b0 H.bn H.q0.le H.P0.le
  dsimp only at AB
  obtain ⟨A1, A2, -, -, -⟩ := AB
  have n0 : 0.07 ≤ 1 - a := by linarith
  have n1 : 1 - a ≤ 0.10 := by linarith
  have q0 := H.q0
  have A0 : 0 ≤ (1 - a^2) * Qp a b (dens φ) t / Real.Gamma (2 - a) :=
    le_trans (mul_nonneg (mul_nonneg (by norm_num) (by linarith)) q0.le) A1
  have k0 : 0 ≤ sl a (dens φ) t - sl b (dens φ) t := by linarith [H.wu]
  have kA : (sl a (dens φ) t - sl b (dens φ) t) * ((1 - a^2) * Qp a b (dens φ) t / Real.Gamma (2 - a))
        ≤ 0.2 * Pp a b (dens φ) t ∨
      ((sl a (dens φ) t - sl b (dens φ) t) * ((1 - a^2) * Qp a b (dens φ) t / Real.Gamma (2 - a)) ≤ 0.54 * (1 - a)
        ∧ (1-a)/1.30 < Pp a b (dens φ) t) := by
    rcases le_or_gt t (τ + log 0.44) with c | c
    · left
      have k := start t c
      have A9 : (1 - a^2) * Qp a b (dens φ) t / Real.Gamma (2 - a) ≤ 0.08885 := by
        refine A2.trans ?_
        have := mul_le_mul n1 H.q44 q0.le (by norm_num : (0:ℝ) ≤ 0.10)
        linarith
      have := mul_le_mul k A9 A0 (show 0 ≤ 2.25 * Pp a b (dens φ) t by linarith [H.P0])
      have := H.P0
      linarith
    · right
      refine ⟨?_, before t c.le le_rfl⟩
      have k := (s10t_z18 H).2
      have h1 := mul_le_mul k A2 A0 (le_trans k0 k)
      have qk : (1 - Qp a b (dens φ) t/1.072) * Qp a b (dens φ) t ≤ 0.268 := by
        have e : Qp a b (dens φ) t/1.072 = Qp a b (dens φ) t * (125/134) := by ring
        rw [e]
        nlinarith only [sq_nonneg (Qp a b (dens φ) t - 0.536)]
      have h2 := mul_le_mul_of_nonneg_left qk (show 0 ≤ 2.01 * (1-a) by linarith)
      linarith
  have core := s10t_before_core H D kA
  dsimp only at core
  obtain ⟨D0, sg⟩ := core
  unfold s10_sign
  simp only [if_false, add_zero]
  refine ⟨D0, ?_⟩
  rw [zero_pow two_ne_zero, zero_mul, zero_div]
  linarith

/-- EXCURSION-TURN, returns to `P ≥ p` after the arrival: `h = 1.12`, `v = 0` -/
theorem s10_high {a b : ℝ} {φ : ℝ → ℝ} (hb : 0 < b) (hab : b < a) (hs : a + b < 1) (p : Pr a b φ)
    (ha : 0.90 ≤ a) (ha' : a ≤ 0.93) {τ t₀ t : ℝ} (hτ : 0.13 < Pp a b (dens φ) (τ + log 0.44))
    (h0 : τ + log 0.44 ≤ t₀) (hP : Pp a b (dens φ) t₀ ≤ (1-a)/1.30)
    (ht : t₀ ≤ t) (high : (1-a)/1.30 ≤ Pp a b (dens φ) t) :
    s10_sign a b (Qp a b (dens φ) t) (Pp a b (dens φ) t) (sl a (dens φ) t) (sl b (dens φ) t) 1.12 0 True := by
  have n0 : 0.07 ≤ 1 - a := by linarith
  have n1 : 1 - a ≤ 0.10 := by linarith
  have H := s10t_Tp_of hb hab hs p ha ha' t
  have q4 : ∀ x, t₀ ≤ x → Qp a b (dens φ) x ≤ 0.418 := fun x hx =>
    (s10t_height hb hab hs p ha ha' hτ h0 hP hx).le
  refine s10t_high { tos10t_Tp := H, q4 := q4 t ht, pP := high, Qa := fun h1 h2 => ?_ }
  have Q := s10t_ceilQ (n := 1-a) (b := b) (K := 0.418) (P := Pp a b (dens φ) t) (q := Qp a b (dens φ) t) h1 h2 n0 n1 hb H.bn
    (fun _ h => by
      have low : ps_Wf b (Pp a b (dens φ) t₀) ≤ 1 - a := by
        have P0 := (adm hb hab hs p t₀).P0
        have pp : (1-a)/1.30 ≤ 0.08 := by rw [div_le_iff₀ (by norm_num)]; linarith
        have h1 := rpow_le_one (x := 2 * Pp a b (dens φ) t₀) (z := b/(1-b)) (by linarith) (by linarith)
          (div_nonneg hb.le (by linarith))
        have h2 := mul_le_mul_of_nonneg_left h1 P0.le
        have h3 : (1-a)/1.30 ≤ 1 - a := div_le_self (by linarith) (by norm_num)
        unfold ps_Wf; linarith
      exact s10t_ceil3 hb hab hs p (by linarith) (by linarith) ht low h (fun x hx => q4 x hx.1)) (by norm_num)
  exact Q.2.trans (s10t_Qlin h1 h2).2

end
end Smol1
