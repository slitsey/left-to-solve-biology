import Pos.S15z3r0
import Pos.S15z3r1
import Pos.S15z3r2
import Pos.S15z3r3
import Pos.S15z5

namespace Smol1
open Real MeasureTheory Set

/-! FOUR-RISE: the assembly of the rows. -/

/-- `D ≥ q/(N-q) + δ` from the polynomial form, `D = (1.35 + .60 T) T` -/
lemma s15_Dlow {q N C δ : ℝ} (q0 : 0 < q) (q1 : q ≤ 0.411) (C1 : 1 ≤ C) (C2 : C ≤ 1.126) (Nq : 0 < N - q)
    (key : (q + δ * (N - q)) * (1.126 - q) ^ 2 ≤ (1.35 * (1.126 - q) + 0.60 * q) * q * (N - q)) :
    q / (N - q) + δ ≤ (1.35 + 0.60 * (q / (C - q))) * (q / (C - q)) := by
  have c0 : 0 < 1.126 - q := by linarith
  have Cq : 0 < C - q := by linarith
  obtain ⟨z, hz⟩ : ∃ z : ℝ, z * (1.126 - q) = q := ⟨_, div_mul_cancel₀ _ c0.ne'⟩
  have z0 : 0 ≤ z := by
    by_contra h
    have := mul_neg_of_neg_of_pos (not_le.1 h) c0
    linarith
  have zT : z ≤ q / (C - q) := by
    rw [le_div_iff₀ Cq]
    have := mul_le_mul_of_nonneg_left (show C - q ≤ 1.126 - q by linarith) z0
    linarith
  have m : (1.35 + 0.60 * z) * z ≤ (1.35 + 0.60 * (q / (C - q))) * (q / (C - q)) :=
    mul_le_mul (by linarith) zT z0 (by linarith)
  refine le_trans ?_ m
  obtain ⟨k, hk⟩ : ∃ k : ℝ, k * (N - q) = q := ⟨_, div_mul_cancel₀ _ Nq.ne'⟩
  have ek : q / (N - q) = k := by rw [div_eq_iff Nq.ne', hk]
  rw [ek]
  refine le_of_mul_le_mul_right ?_ (mul_pos (pow_pos c0 2) Nq)
  have e1 : (k + δ) * ((1.126 - q) ^ 2 * (N - q)) = (q + δ * (N - q)) * (1.126 - q) ^ 2 := by
    linear_combination ((1.126 - q) ^ 2) * hk
  have e2 : (1.35 + 0.60 * z) * z * ((1.126 - q) ^ 2 * (N - q))
      = (1.35 * (1.126 - q) + 0.60 * (z * (1.126 - q))) * (z * (1.126 - q)) * (N - q) := by ring
  rw [e1, e2, hz]
  exact key

set_option maxHeartbeats 400000 in
/-- row 0 -/
theorem s15_frow0 {a b : ℝ} {φ : ℝ → ℝ} (hb : 0 < b) (hab : b < a) (hs : a + b < 1) (p : Pr a b φ)
    (n0 : 0.10 ≤ 1 - a) (n1 : 1 - a ≤ 0.15) (bn : b < 1 - a) (b1 : b ≤ 0.13) (b2 : 0.13 < 1 - a → b ≤ 0.118)
    {t₀ t : ℝ} (hP : Pp a b (dens φ) t₀ = 0.72 * (1 - a)) (tt : t₀ ≤ t)
    (h1 : Pp a b (dens φ) t < 0.72 * (1 - a)) (qx : 0.28 ≤ Qp a b (dens φ) t) (qQ : Qp a b (dens φ) t ≤ 0.32) :
    s15_R (1 - a) b (Pp a b (dens φ) t) (Qp a b (dens φ) t) (sl a (dens φ) t) (sl b (dens φ) t)
      (0.65 * ((1 - (1 - (1 - a)) ^ 2) * Qp a b (dens φ) t / Gamma (2 - (1 - (1 - a))))) := by
  have H := adm hb hab hs p t
  have H' : Adm (1 - (1 - a)) b (Pp a b (dens φ) t) (Qp a b (dens φ) t) (sl a (dens φ) t) (sl b (dens φ) t)
      (Mt (dens φ) 1 t) := by rwa [show 1 - (1 - a) = a by ring]
  have P0 := H.P0
  have q0 := H.Q0
  have w0 := H.w0
  have wu := H.wu
  have u1 := H.u1
  have M0 := H.M0
  have u0 : 0 ≤ sl a (dens φ) t := le_trans w0.le wu
  have P108 : Pp a b (dens φ) t ≤ 0.108 := by linarith
  have hM : Mt (dens φ) 1 t ≤ 1 + sl b (dens φ) t
      + (3 * sl b (dens φ) t - 1) * ((1 - sl a (dens φ) t) / (1 - sl b (dens φ) t)) := by
    have m1 := ps_M1_le hb hab hs p t
    have m2 := ps_Mb_le hb hab hs p t
    simp only at m1
    have R0 : 0 ≤ (1 - sl a (dens φ) t) / (1 - sl b (dens φ) t) :=
      div_nonneg (by linarith) (by linarith)
    have m := mul_le_mul_of_nonneg_right (show Pp a b (dens φ) t * Mt (dens φ) b t + 2 * sl b (dens φ) t - 1
      ≤ 3 * sl b (dens φ) t - 1 by linarith) R0
    linarith
  have e : b / a ≤ ((13:ℕ):ℝ) / ((85:ℕ):ℝ) := by
    rw [div_le_iff₀ (by linarith)]
    push_cast
    linarith
  have e0 : 0 ≤ b / a := div_nonneg hb.le (by linarith)
  have I1 : Qp a b (dens φ) t * (2 - sl a (dens φ) t - sl b (dens φ) t)
      ≤ Mt (dens φ) 1 t ^ (1 - a) * (1 - sl a (dens φ) t) := H.I1
  have wr_of : ∀ um ρ : ℝ, sl a (dens φ) t / Qp a b (dens φ) t ≤ um → 1 ≤ um → um ^ (((13:ℕ):ℝ) / ((85:ℕ):ℝ)) ≤ ρ →
      sl b (dens φ) t ≤ ρ * Pp a b (dens φ) t := by
    intro um ρ h h1um hr
    have u0q : 0 ≤ sl a (dens φ) t / Qp a b (dens φ) t := div_nonneg u0 q0.le
    have h5 : (sl a (dens φ) t / Qp a b (dens φ) t) ^ (b / a) ≤ ρ :=
      (rpow_le_rpow u0q h e0).trans ((rpow_le_rpow_of_exponent_le h1um e).trans hr)
    have := H.wP.trans (mul_le_mul_of_nonneg_left h5 P0.le)
    linarith
  have wr : sl b (dens φ) t ≤ 1.22 * Pp a b (dens φ) t := by
    refine wr_of 3.58 1.22 ?_ (by norm_num) (s15_rp_le (by norm_num) (by norm_num) (by norm_num) (by norm_num))
    rw [div_le_iff₀ q0]; linarith
  obtain ⟨n, hn⟩ : ∃ n : ℝ, n = 1 - a := ⟨_, rfl⟩
  rw [← hn] at H' n0 n1 bn b2 h1 I1 ⊢
  have np : 0 < n := by linarith
  rcases le_total n 0.125 with d | d
  · have l0' : 0.1 ≤ n := le_trans (by norm_num) n0
    have r0' : n ≤ 0.125 := d
    rcases le_total (Pp a b (dens φ) t) (1.06 * n ^ 2) with c | c
    swap
    · exact s15_dir0A l0' r0' hb bn b1 b2 H' qx qQ wr c h1.le hM
    obtain ⟨t₁, _, v⟩ := ps_visit hb hab hs p tt hP.ge (by rw [← hn]; exact h1)
    have bna : b < 1 - a := by rw [← hn]; exact bn
    have Lz : si_LA n (Qp a b (dens φ) t) ≤ (Pp a b (dens φ) t) * ((sl a (dens φ) t) - (1.35 + 0.60 * ((Qp a b (dens φ) t) / ((2.2:ℝ) ^ n - (Qp a b (dens φ) t)))) * ((Qp a b (dens φ) t) / ((2.2:ℝ) ^ n - (Qp a b (dens φ) t))) * (sl b (dens φ) t)) := by
      have h : si_LA (1 - a) (Qp a b (dens φ) t) ≤ ps_Z a b (dens φ) t := si_priceA hb hab hs p (by rw [← hn]; exact n0) (by rw [← hn]; exact r0') bna v
      rw [hn]
      unfold ps_Z ps_Tq at h
      exact h
    have Lp := si_LA_pos n (Qp a b (dens φ) t)
    have Cn : 1 ≤ (2.2:ℝ) ^ n ∧ (2.2:ℝ) ^ n ≤ 1.126 := by
      rw [hn]
      exact ps_C (a := a) (by rw [← hn]; linarith) (by rw [← hn]; exact n1)
    obtain ⟨tK, num⟩ := s15_pc0A l0' r0' qx qQ
    have Nq : 0 < (0.954 - 0.28 * (Qp a b (dens φ) t - 0.28)) - (Qp a b (dens φ) t) := by linarith
    refine s15_small0A (Tp := n ^ 2 / si_LA n (Qp a b (dens φ) t)) (L := si_LA n (Qp a b (dens φ) t)) (lam := 0) (h := 0)
      l0' r0' hb bn b1 b2 H' qx qQ wr c hM ?_ (div_pos (pow_pos np 2) Lp) (by norm_num) ?_ tK num
    · rw [div_mul_cancel₀ _ Lp.ne']
      linarith
    · intro mu
      have I1n : (Qp a b (dens φ) t) * (2 - (sl a (dens φ) t) - (sl b (dens φ) t)) ≤ (0.954 - 0.28 * (Qp a b (dens φ) t - 0.28)) * (1 - (sl a (dens φ) t)) :=
        I1.trans (mul_le_mul_of_nonneg_right mu.le (by linarith))
      obtain ⟨_, Rμ⟩ := s15_RI u1 wu q0 I1n
      have l1 : 0 < 1 - (sl b (dens φ) t) := by linarith
      have eR : (1 - (sl a (dens φ) t)) / (1 - (sl b (dens φ) t)) * (1 - (sl b (dens φ) t)) = 1 - (sl a (dens φ) t) := div_mul_cancel₀ _ l1.ne'
      have DD : (Qp a b (dens φ) t) / ((0.954 - 0.28 * (Qp a b (dens φ) t - 0.28)) - (Qp a b (dens φ) t)) + 0 ≤ (1.35 + 0.60 * ((Qp a b (dens φ) t) / ((2.2:ℝ) ^ n - (Qp a b (dens φ) t)))) * ((Qp a b (dens φ) t) / ((2.2:ℝ) ^ n - (Qp a b (dens φ) t))) := by
        refine s15_Dlow q0 (qQ.trans (by norm_num)) Cn.1 Cn.2 Nq ?_
        have p1 := mul_nonneg (sub_nonneg.2 qx) (sub_nonneg.2 qQ)
        have p2 := mul_nonneg p1 q0.le
        nlinarith only [qx, qQ, p1, p2]
      have dw := mul_le_mul_of_nonneg_right DD w0.le
      have eK : ((0.954 - 0.28 * (Qp a b (dens φ) t - 0.28)) - 2 * Qp a b (dens φ) t - 0 * 0 * ((0.954 - 0.28 * (Qp a b (dens φ) t - 0.28)) - Qp a b (dens φ) t)) / ((0.954 - 0.28 * (Qp a b (dens φ) t - 0.28)) - (Qp a b (dens φ) t)) = 1 - (Qp a b (dens φ) t) / ((0.954 - 0.28 * (Qp a b (dens φ) t - 0.28)) - (Qp a b (dens φ) t)) := by
        rw [div_eq_iff Nq.ne', sub_mul, div_mul_cancel₀ _ Nq.ne']
        ring
      rw [eK]
      refine Lz.trans (mul_le_mul_of_nonneg_left ?_ P0.le)
      have m := mul_le_mul_of_nonneg_right Rμ (show (0:ℝ) ≤ 1 - (sl b (dens φ) t) by linarith)
      rw [eR] at m
      linarith
  · have l0' : 0.125 ≤ n := d
    have r0' : n ≤ 0.15 := n1
    rcases le_total (Pp a b (dens φ) t) (1.06 * n ^ 2) with c | c
    swap
    · exact s15_dir0B l0' r0' hb bn b1 b2 H' qx qQ wr c h1.le hM
    obtain ⟨t₁, _, v⟩ := ps_visit hb hab hs p tt hP.ge (by rw [← hn]; exact h1)
    have bna : b < 1 - a := by rw [← hn]; exact bn
    have Lz : si_LB n (Qp a b (dens φ) t) ≤ (Pp a b (dens φ) t) * ((sl a (dens φ) t) - (1.35 + 0.60 * ((Qp a b (dens φ) t) / ((2.2:ℝ) ^ n - (Qp a b (dens φ) t)))) * ((Qp a b (dens φ) t) / ((2.2:ℝ) ^ n - (Qp a b (dens φ) t))) * (sl b (dens φ) t)) := by
      have h : si_LB (1 - a) (Qp a b (dens φ) t) ≤ ps_Z a b (dens φ) t := si_priceB hb hab hs p (by rw [← hn]; exact l0') (by rw [← hn]; exact n1) bna b1 v
      rw [hn]
      unfold ps_Z ps_Tq at h
      exact h
    have Lp := si_LB_pos n (Qp a b (dens φ) t)
    have Cn : 1 ≤ (2.2:ℝ) ^ n ∧ (2.2:ℝ) ^ n ≤ 1.126 := by
      rw [hn]
      exact ps_C (a := a) (by rw [← hn]; linarith) (by rw [← hn]; exact n1)
    obtain ⟨tK, num⟩ := s15_pc0B l0' r0' qx qQ
    have Nq : 0 < (0.942 - 0.38 * (Qp a b (dens φ) t - 0.28)) - (Qp a b (dens φ) t) := by linarith
    refine s15_small0B (Tp := n ^ 2 / si_LB n (Qp a b (dens φ) t)) (L := si_LB n (Qp a b (dens φ) t)) (lam := 0) (h := 0)
      l0' r0' hb bn b1 b2 H' qx qQ wr c hM ?_ (div_pos (pow_pos np 2) Lp) (by norm_num) ?_ tK num
    · rw [div_mul_cancel₀ _ Lp.ne']
      linarith
    · intro mu
      have I1n : (Qp a b (dens φ) t) * (2 - (sl a (dens φ) t) - (sl b (dens φ) t)) ≤ (0.942 - 0.38 * (Qp a b (dens φ) t - 0.28)) * (1 - (sl a (dens φ) t)) :=
        I1.trans (mul_le_mul_of_nonneg_right mu.le (by linarith))
      obtain ⟨_, Rμ⟩ := s15_RI u1 wu q0 I1n
      have l1 : 0 < 1 - (sl b (dens φ) t) := by linarith
      have eR : (1 - (sl a (dens φ) t)) / (1 - (sl b (dens φ) t)) * (1 - (sl b (dens φ) t)) = 1 - (sl a (dens φ) t) := div_mul_cancel₀ _ l1.ne'
      have DD : (Qp a b (dens φ) t) / ((0.942 - 0.38 * (Qp a b (dens φ) t - 0.28)) - (Qp a b (dens φ) t)) + 0 ≤ (1.35 + 0.60 * ((Qp a b (dens φ) t) / ((2.2:ℝ) ^ n - (Qp a b (dens φ) t)))) * ((Qp a b (dens φ) t) / ((2.2:ℝ) ^ n - (Qp a b (dens φ) t))) := by
        refine s15_Dlow q0 (qQ.trans (by norm_num)) Cn.1 Cn.2 Nq ?_
        have p1 := mul_nonneg (sub_nonneg.2 qx) (sub_nonneg.2 qQ)
        have p2 := mul_nonneg p1 q0.le
        nlinarith only [qx, qQ, p1, p2]
      have dw := mul_le_mul_of_nonneg_right DD w0.le
      have eK : ((0.942 - 0.38 * (Qp a b (dens φ) t - 0.28)) - 2 * Qp a b (dens φ) t - 0 * 0 * ((0.942 - 0.38 * (Qp a b (dens φ) t - 0.28)) - Qp a b (dens φ) t)) / ((0.942 - 0.38 * (Qp a b (dens φ) t - 0.28)) - (Qp a b (dens φ) t)) = 1 - (Qp a b (dens φ) t) / ((0.942 - 0.38 * (Qp a b (dens φ) t - 0.28)) - (Qp a b (dens φ) t)) := by
        rw [div_eq_iff Nq.ne', sub_mul, div_mul_cancel₀ _ Nq.ne']
        ring
      rw [eK]
      refine Lz.trans (mul_le_mul_of_nonneg_left ?_ P0.le)
      have m := mul_le_mul_of_nonneg_right Rμ (show (0:ℝ) ≤ 1 - (sl b (dens φ) t) by linarith)
      rw [eR] at m
      linarith

set_option maxHeartbeats 400000 in
/-- row 1 -/
theorem s15_frow1 {a b : ℝ} {φ : ℝ → ℝ} (hb : 0 < b) (hab : b < a) (hs : a + b < 1) (p : Pr a b φ)
    (n0 : 0.10 ≤ 1 - a) (n1 : 1 - a ≤ 0.15) (bn : b < 1 - a) (b1 : b ≤ 0.13) (b2 : 0.13 < 1 - a → b ≤ 0.118)
    {t₀ t : ℝ} (hP : Pp a b (dens φ) t₀ = 0.72 * (1 - a)) (tt : t₀ ≤ t)
    (h1 : Pp a b (dens φ) t < 0.72 * (1 - a)) (qx : 0.32 ≤ Qp a b (dens φ) t) (qQ : Qp a b (dens φ) t ≤ 0.37) :
    s15_R (1 - a) b (Pp a b (dens φ) t) (Qp a b (dens φ) t) (sl a (dens φ) t) (sl b (dens φ) t)
      (0.55 * ((1 - (1 - (1 - a)) ^ 2) * Qp a b (dens φ) t / Gamma (2 - (1 - (1 - a))))) := by
  have H := adm hb hab hs p t
  have H' : Adm (1 - (1 - a)) b (Pp a b (dens φ) t) (Qp a b (dens φ) t) (sl a (dens φ) t) (sl b (dens φ) t)
      (Mt (dens φ) 1 t) := by rwa [show 1 - (1 - a) = a by ring]
  have P0 := H.P0
  have q0 := H.Q0
  have w0 := H.w0
  have wu := H.wu
  have u1 := H.u1
  have M0 := H.M0
  have u0 : 0 ≤ sl a (dens φ) t := le_trans w0.le wu
  have P108 : Pp a b (dens φ) t ≤ 0.108 := by linarith
  have hM : Mt (dens φ) 1 t ≤ 1 + sl b (dens φ) t
      + (3 * sl b (dens φ) t - 1) * ((1 - sl a (dens φ) t) / (1 - sl b (dens φ) t)) := by
    have m1 := ps_M1_le hb hab hs p t
    have m2 := ps_Mb_le hb hab hs p t
    simp only at m1
    have R0 : 0 ≤ (1 - sl a (dens φ) t) / (1 - sl b (dens φ) t) :=
      div_nonneg (by linarith) (by linarith)
    have m := mul_le_mul_of_nonneg_right (show Pp a b (dens φ) t * Mt (dens φ) b t + 2 * sl b (dens φ) t - 1
      ≤ 3 * sl b (dens φ) t - 1 by linarith) R0
    linarith
  have e : b / a ≤ ((13:ℕ):ℝ) / ((85:ℕ):ℝ) := by
    rw [div_le_iff₀ (by linarith)]
    push_cast
    linarith
  have e0 : 0 ≤ b / a := div_nonneg hb.le (by linarith)
  have I1 : Qp a b (dens φ) t * (2 - sl a (dens φ) t - sl b (dens φ) t)
      ≤ Mt (dens φ) 1 t ^ (1 - a) * (1 - sl a (dens φ) t) := H.I1
  have wr_of : ∀ um ρ : ℝ, sl a (dens φ) t / Qp a b (dens φ) t ≤ um → 1 ≤ um → um ^ (((13:ℕ):ℝ) / ((85:ℕ):ℝ)) ≤ ρ →
      sl b (dens φ) t ≤ ρ * Pp a b (dens φ) t := by
    intro um ρ h h1um hr
    have u0q : 0 ≤ sl a (dens φ) t / Qp a b (dens φ) t := div_nonneg u0 q0.le
    have h5 : (sl a (dens φ) t / Qp a b (dens φ) t) ^ (b / a) ≤ ρ :=
      (rpow_le_rpow u0q h e0).trans ((rpow_le_rpow_of_exponent_le h1um e).trans hr)
    have := H.wP.trans (mul_le_mul_of_nonneg_left h5 P0.le)
    linarith
  have wr : sl b (dens φ) t ≤ 1.22 * Pp a b (dens φ) t := by
    refine wr_of 3.58 1.22 ?_ (by norm_num) (s15_rp_le (by norm_num) (by norm_num) (by norm_num) (by norm_num))
    rw [div_le_iff₀ q0]; linarith
  obtain ⟨n, hn⟩ : ∃ n : ℝ, n = 1 - a := ⟨_, rfl⟩
  rw [← hn] at H' n0 n1 bn b2 h1 I1 ⊢
  have np : 0 < n := by linarith
  rcases le_total n 0.125 with d | d
  · have l0' : 0.1 ≤ n := le_trans (by norm_num) n0
    have r0' : n ≤ 0.125 := d
    rcases le_total (Pp a b (dens φ) t) (2.05 * n ^ 2) with c | c
    swap
    · exact s15_dir1A l0' r0' hb bn b1 b2 H' qx qQ wr c h1.le hM
    obtain ⟨t₁, _, v⟩ := ps_visit hb hab hs p tt hP.ge (by rw [← hn]; exact h1)
    have bna : b < 1 - a := by rw [← hn]; exact bn
    have Lz : si_LA n (Qp a b (dens φ) t) ≤ (Pp a b (dens φ) t) * ((sl a (dens φ) t) - (1.35 + 0.60 * ((Qp a b (dens φ) t) / ((2.2:ℝ) ^ n - (Qp a b (dens φ) t)))) * ((Qp a b (dens φ) t) / ((2.2:ℝ) ^ n - (Qp a b (dens φ) t))) * (sl b (dens φ) t)) := by
      have h : si_LA (1 - a) (Qp a b (dens φ) t) ≤ ps_Z a b (dens φ) t := si_priceA hb hab hs p (by rw [← hn]; exact n0) (by rw [← hn]; exact r0') bna v
      rw [hn]
      unfold ps_Z ps_Tq at h
      exact h
    have Lp := si_LA_pos n (Qp a b (dens φ) t)
    have Cn : 1 ≤ (2.2:ℝ) ^ n ∧ (2.2:ℝ) ^ n ≤ 1.126 := by
      rw [hn]
      exact ps_C (a := a) (by rw [← hn]; linarith) (by rw [← hn]; exact n1)
    obtain ⟨tK, num⟩ := s15_pc1A l0' r0' qx qQ
    have Nq : 0 < (0.945 - 0.32 * (Qp a b (dens φ) t - 0.32)) - (Qp a b (dens φ) t) := by linarith
    refine s15_small1A (Tp := n ^ 2 / si_LA n (Qp a b (dens φ) t)) (L := si_LA n (Qp a b (dens φ) t)) (lam := 0) (h := 0)
      l0' r0' hb bn b1 b2 H' qx qQ wr c hM ?_ (div_pos (pow_pos np 2) Lp) (by norm_num) ?_ tK num
    · rw [div_mul_cancel₀ _ Lp.ne']
      linarith
    · intro mu
      have I1n : (Qp a b (dens φ) t) * (2 - (sl a (dens φ) t) - (sl b (dens φ) t)) ≤ (0.945 - 0.32 * (Qp a b (dens φ) t - 0.32)) * (1 - (sl a (dens φ) t)) :=
        I1.trans (mul_le_mul_of_nonneg_right mu.le (by linarith))
      obtain ⟨_, Rμ⟩ := s15_RI u1 wu q0 I1n
      have l1 : 0 < 1 - (sl b (dens φ) t) := by linarith
      have eR : (1 - (sl a (dens φ) t)) / (1 - (sl b (dens φ) t)) * (1 - (sl b (dens φ) t)) = 1 - (sl a (dens φ) t) := div_mul_cancel₀ _ l1.ne'
      have DD : (Qp a b (dens φ) t) / ((0.945 - 0.32 * (Qp a b (dens φ) t - 0.32)) - (Qp a b (dens φ) t)) + 0 ≤ (1.35 + 0.60 * ((Qp a b (dens φ) t) / ((2.2:ℝ) ^ n - (Qp a b (dens φ) t)))) * ((Qp a b (dens φ) t) / ((2.2:ℝ) ^ n - (Qp a b (dens φ) t))) := by
        refine s15_Dlow q0 (qQ.trans (by norm_num)) Cn.1 Cn.2 Nq ?_
        have p1 := mul_nonneg (sub_nonneg.2 qx) (sub_nonneg.2 qQ)
        have p2 := mul_nonneg p1 q0.le
        nlinarith only [qx, qQ, p1, p2]
      have dw := mul_le_mul_of_nonneg_right DD w0.le
      have eK : ((0.945 - 0.32 * (Qp a b (dens φ) t - 0.32)) - 2 * Qp a b (dens φ) t - 0 * 0 * ((0.945 - 0.32 * (Qp a b (dens φ) t - 0.32)) - Qp a b (dens φ) t)) / ((0.945 - 0.32 * (Qp a b (dens φ) t - 0.32)) - (Qp a b (dens φ) t)) = 1 - (Qp a b (dens φ) t) / ((0.945 - 0.32 * (Qp a b (dens φ) t - 0.32)) - (Qp a b (dens φ) t)) := by
        rw [div_eq_iff Nq.ne', sub_mul, div_mul_cancel₀ _ Nq.ne']
        ring
      rw [eK]
      refine Lz.trans (mul_le_mul_of_nonneg_left ?_ P0.le)
      have m := mul_le_mul_of_nonneg_right Rμ (show (0:ℝ) ≤ 1 - (sl b (dens φ) t) by linarith)
      rw [eR] at m
      linarith
  · have l0' : 0.125 ≤ n := d
    have r0' : n ≤ 0.15 := n1
    rcases le_total (Pp a b (dens φ) t) (2.05 * n ^ 2) with c | c
    swap
    · exact s15_dir1B l0' r0' hb bn b1 b2 H' qx qQ wr c h1.le hM
    obtain ⟨t₁, _, v⟩ := ps_visit hb hab hs p tt hP.ge (by rw [← hn]; exact h1)
    have bna : b < 1 - a := by rw [← hn]; exact bn
    have Lz : si_LB n (Qp a b (dens φ) t) ≤ (Pp a b (dens φ) t) * ((sl a (dens φ) t) - (1.35 + 0.60 * ((Qp a b (dens φ) t) / ((2.2:ℝ) ^ n - (Qp a b (dens φ) t)))) * ((Qp a b (dens φ) t) / ((2.2:ℝ) ^ n - (Qp a b (dens φ) t))) * (sl b (dens φ) t)) := by
      have h : si_LB (1 - a) (Qp a b (dens φ) t) ≤ ps_Z a b (dens φ) t := si_priceB hb hab hs p (by rw [← hn]; exact l0') (by rw [← hn]; exact n1) bna b1 v
      rw [hn]
      unfold ps_Z ps_Tq at h
      exact h
    have Lp := si_LB_pos n (Qp a b (dens φ) t)
    have Cn : 1 ≤ (2.2:ℝ) ^ n ∧ (2.2:ℝ) ^ n ≤ 1.126 := by
      rw [hn]
      exact ps_C (a := a) (by rw [← hn]; linarith) (by rw [← hn]; exact n1)
    obtain ⟨tK, num⟩ := s15_pc1B l0' r0' qx qQ
    have Nq : 0 < (0.932 - 0.49 * (Qp a b (dens φ) t - 0.32)) - (Qp a b (dens φ) t) := by linarith
    refine s15_small1B (Tp := n ^ 2 / si_LB n (Qp a b (dens φ) t)) (L := si_LB n (Qp a b (dens φ) t)) (lam := 0) (h := 0)
      l0' r0' hb bn b1 b2 H' qx qQ wr c hM ?_ (div_pos (pow_pos np 2) Lp) (by norm_num) ?_ tK num
    · rw [div_mul_cancel₀ _ Lp.ne']
      linarith
    · intro mu
      have I1n : (Qp a b (dens φ) t) * (2 - (sl a (dens φ) t) - (sl b (dens φ) t)) ≤ (0.932 - 0.49 * (Qp a b (dens φ) t - 0.32)) * (1 - (sl a (dens φ) t)) :=
        I1.trans (mul_le_mul_of_nonneg_right mu.le (by linarith))
      obtain ⟨_, Rμ⟩ := s15_RI u1 wu q0 I1n
      have l1 : 0 < 1 - (sl b (dens φ) t) := by linarith
      have eR : (1 - (sl a (dens φ) t)) / (1 - (sl b (dens φ) t)) * (1 - (sl b (dens φ) t)) = 1 - (sl a (dens φ) t) := div_mul_cancel₀ _ l1.ne'
      have DD : (Qp a b (dens φ) t) / ((0.932 - 0.49 * (Qp a b (dens φ) t - 0.32)) - (Qp a b (dens φ) t)) + 0 ≤ (1.35 + 0.60 * ((Qp a b (dens φ) t) / ((2.2:ℝ) ^ n - (Qp a b (dens φ) t)))) * ((Qp a b (dens φ) t) / ((2.2:ℝ) ^ n - (Qp a b (dens φ) t))) := by
        refine s15_Dlow q0 (qQ.trans (by norm_num)) Cn.1 Cn.2 Nq ?_
        have p1 := mul_nonneg (sub_nonneg.2 qx) (sub_nonneg.2 qQ)
        have p2 := mul_nonneg p1 q0.le
        nlinarith only [qx, qQ, p1, p2]
      have dw := mul_le_mul_of_nonneg_right DD w0.le
      have eK : ((0.932 - 0.49 * (Qp a b (dens φ) t - 0.32)) - 2 * Qp a b (dens φ) t - 0 * 0 * ((0.932 - 0.49 * (Qp a b (dens φ) t - 0.32)) - Qp a b (dens φ) t)) / ((0.932 - 0.49 * (Qp a b (dens φ) t - 0.32)) - (Qp a b (dens φ) t)) = 1 - (Qp a b (dens φ) t) / ((0.932 - 0.49 * (Qp a b (dens φ) t - 0.32)) - (Qp a b (dens φ) t)) := by
        rw [div_eq_iff Nq.ne', sub_mul, div_mul_cancel₀ _ Nq.ne']
        ring
      rw [eK]
      refine Lz.trans (mul_le_mul_of_nonneg_left ?_ P0.le)
      have m := mul_le_mul_of_nonneg_right Rμ (show (0:ℝ) ≤ 1 - (sl b (dens φ) t) by linarith)
      rw [eR] at m
      linarith

set_option maxHeartbeats 400000 in
/-- row 2, band A -/
theorem s15_frow2A {a b : ℝ} {φ : ℝ → ℝ} (hb : 0 < b) (hab : b < a) (hs : a + b < 1) (p : Pr a b φ)
    {t₀ t : ℝ} (hP : Pp a b (dens φ) t₀ = 0.72 * (1 - a)) (tt : t₀ ≤ t)
    (qx : 0.37 ≤ Qp a b (dens φ) t) (qQ : Qp a b (dens φ) t ≤ 0.395)
    {n : ℝ} (hn : n = 1 - a) (h1 : Pp a b (dens φ) t < 0.72 * n) (n0 : 0.10 ≤ n) (n1 : n ≤ 0.15) (bn : b < n)
    (b1 : b ≤ 0.13) (b2 : 0.13 < n → b ≤ 0.118)
    (H' : Adm (1 - n) b (Pp a b (dens φ) t) (Qp a b (dens φ) t) (sl a (dens φ) t) (sl b (dens φ) t) (Mt (dens φ) 1 t))
    (wr : sl b (dens φ) t ≤ 1.05 * Pp a b (dens φ) t)
    (hM : Mt (dens φ) 1 t ≤ 1 + sl b (dens φ) t
      + (3 * sl b (dens φ) t - 1) * ((1 - sl a (dens φ) t) / (1 - sl b (dens φ) t)))
    (I1 : Qp a b (dens φ) t * (2 - sl a (dens φ) t - sl b (dens φ) t)
      ≤ Mt (dens φ) 1 t ^ n * (1 - sl a (dens φ) t))
    (d : n ≤ 0.125) :
    s15_R n b (Pp a b (dens φ) t) (Qp a b (dens φ) t) (sl a (dens φ) t) (sl b (dens φ) t)
      (0 * ((1 - (1 - n) ^ 2) * Qp a b (dens φ) t / Gamma (2 - (1 - n)))) := by
  have H := H'
  have P0 := H'.P0
  have q0 := H'.Q0
  have w0 := H'.w0
  have wu := H'.wu
  have u1 := H'.u1
  have np : 0 < n := by linarith
  have l0' : 0.1 ≤ n := le_trans (by norm_num) n0
  have r0' : n ≤ 0.125 := d
  rcases le_total (Pp a b (dens φ) t) (3.12 * n ^ 2) with c | c
  swap
  · exact s15_dir2A l0' r0' hb bn b1 b2 H' qx qQ wr c h1.le hM
  obtain ⟨t₁, _, v⟩ := ps_visit hb hab hs p tt hP.ge (by rw [← hn]; exact h1)
  have bna : b < 1 - a := by rw [← hn]; exact bn
  have Lz : si_LA n (Qp a b (dens φ) t) ≤ (Pp a b (dens φ) t) * ((sl a (dens φ) t) - (1.35 + 0.60 * ((Qp a b (dens φ) t) / ((2.2:ℝ) ^ n - (Qp a b (dens φ) t)))) * ((Qp a b (dens φ) t) / ((2.2:ℝ) ^ n - (Qp a b (dens φ) t))) * (sl b (dens φ) t)) := by
    have h : si_LA (1 - a) (Qp a b (dens φ) t) ≤ ps_Z a b (dens φ) t := si_priceA hb hab hs p (by rw [← hn]; exact n0) (by rw [← hn]; exact r0') bna v
    rw [hn]
    unfold ps_Z ps_Tq at h
    exact h
  have Lp := si_LA_pos n (Qp a b (dens φ) t)
  have Cn : 1 ≤ (2.2:ℝ) ^ n ∧ (2.2:ℝ) ^ n ≤ 1.126 := by
    rw [hn]
    exact ps_C (a := a) (by rw [← hn]; linarith) (by rw [← hn]; exact n1)
  obtain ⟨tK, num⟩ := s15_pc2A l0' r0' qx qQ
  have Nq : 0 < (0.922 - 0 * (Qp a b (dens φ) t - 0.37)) - (Qp a b (dens φ) t) := by linarith
  refine s15_small2A (Tp := n ^ 2 / si_LA n (Qp a b (dens φ) t)) (L := si_LA n (Qp a b (dens φ) t)) (lam := 0) (h := 0)
    l0' r0' hb bn b1 b2 H' qx qQ wr c hM ?_ (div_pos (pow_pos np 2) Lp) (by norm_num) ?_ tK num
  · rw [div_mul_cancel₀ _ Lp.ne']
    linarith
  · intro mu
    have I1n : (Qp a b (dens φ) t) * (2 - (sl a (dens φ) t) - (sl b (dens φ) t)) ≤ (0.922 - 0 * (Qp a b (dens φ) t - 0.37)) * (1 - (sl a (dens φ) t)) :=
      I1.trans (mul_le_mul_of_nonneg_right mu.le (by linarith))
    obtain ⟨_, Rμ⟩ := s15_RI u1 wu q0 I1n
    have l1 : 0 < 1 - (sl b (dens φ) t) := by linarith
    have eR : (1 - (sl a (dens φ) t)) / (1 - (sl b (dens φ) t)) * (1 - (sl b (dens φ) t)) = 1 - (sl a (dens φ) t) := div_mul_cancel₀ _ l1.ne'
    have DD : (Qp a b (dens φ) t) / ((0.922 - 0 * (Qp a b (dens φ) t - 0.37)) - (Qp a b (dens φ) t)) + 0.1 ≤ (1.35 + 0.60 * ((Qp a b (dens φ) t) / ((2.2:ℝ) ^ n - (Qp a b (dens φ) t)))) * ((Qp a b (dens φ) t) / ((2.2:ℝ) ^ n - (Qp a b (dens φ) t))) := by
      refine s15_Dlow q0 (qQ.trans (by norm_num)) Cn.1 Cn.2 Nq ?_
      have p1 := mul_nonneg (sub_nonneg.2 qx) (sub_nonneg.2 qQ)
      have p2 := mul_nonneg p1 q0.le
      nlinarith only [qx, qQ, p1, p2]
    have dw := mul_le_mul_of_nonneg_right DD w0.le
    have m := mul_le_mul_of_nonneg_right Rμ (show (0:ℝ) ≤ 1 - (sl b (dens φ) t) by linarith)
    rw [eR] at m
    have UD : (sl a (dens φ) t) - (1.35 + 0.60 * ((Qp a b (dens φ) t) / ((2.2:ℝ) ^ n - (Qp a b (dens φ) t)))) * ((Qp a b (dens φ) t) / ((2.2:ℝ) ^ n - (Qp a b (dens φ) t))) * (sl b (dens φ) t)
        ≤ 1 - (Qp a b (dens φ) t) / ((0.922 - 0 * (Qp a b (dens φ) t - 0.37)) - (Qp a b (dens φ) t)) - 0.1 * (sl b (dens φ) t) := by linarith
    have LZ := Lz.trans (mul_le_mul_of_nonneg_left UD P0.le)
    have kx : 0.37 / (0.922 - 0.37) ≤ (Qp a b (dens φ) t) / ((0.922 - 0 * (Qp a b (dens φ) t - 0.37)) - (Qp a b (dens φ) t)) :=
      div_le_div₀ q0.le qx Nq (by linarith)
    have Lx : 0.766 * n ^ 2 ≤ si_LA n 0.37 := (si_tabLA n0 r0').2.2.2.2.2.2.1
    have mono := si_monoA n0 r0' (show 0.37 ∈ Set.Icc (0.28:ℝ) 0.429 by constructor <;> norm_num)
      (show (Qp a b (dens φ) t) ∈ Set.Icc (0.28:ℝ) 0.429 from ⟨le_trans (by norm_num) qx, qQ.trans (by norm_num)⟩) qx
    have Pt : 2 * n ^ 2 ≤ (Pp a b (dens φ) t) := by
      by_contra hc
      rw [not_le] at hc
      have K1 : 2 * (1 - (Qp a b (dens φ) t) / ((0.922 - 0 * (Qp a b (dens φ) t - 0.37)) - (Qp a b (dens φ) t))) ≤ 0.766 := by
        have h : (2:ℝ) * (1 - 0.37 / (0.922 - 0.37)) ≤ 0.766 := by norm_num
        linarith
      have K0 : 0 < 1 - (Qp a b (dens φ) t) / ((0.922 - 0 * (Qp a b (dens φ) t - 0.37)) - (Qp a b (dens φ) t)) := by
        rw [sub_pos, div_lt_one Nq]; linarith
      have le : (Pp a b (dens φ) t) * (1 - (Qp a b (dens φ) t) / ((0.922 - 0 * (Qp a b (dens φ) t - 0.37)) - (Qp a b (dens φ) t)) - 0.1 * (sl b (dens φ) t)) ≤ (Pp a b (dens φ) t) * (1 - (Qp a b (dens φ) t) / ((0.922 - 0 * (Qp a b (dens φ) t - 0.37)) - (Qp a b (dens φ) t))) :=
        mul_le_mul_of_nonneg_left (by linarith) P0.le
      have lt := mul_lt_mul_of_pos_right hc K0
      have m1 := mul_le_mul_of_nonneg_left K1 (sq_nonneg n)
      linarith
    have Ww : 0.012 ≤ (sl b (dens φ) t) := by
      have Pl : 2 * 0.1 ^ 2 ≤ (Pp a b (dens φ) t) :=
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by norm_num) l0' 2) (by norm_num)).trans Pt
      have := s15_wW (c := 0.04) (ω := 0.6) P0 hb b1 H.Pw (by norm_num) (by linarith) (by norm_num)
        (s15_le_rp (by norm_num) (by norm_num) (by norm_num) (by norm_num))
      linarith
    have eK : ((0.922 - 0 * (Qp a b (dens φ) t - 0.37)) - 2 * Qp a b (dens φ) t - 0.1 * 0.012 * ((0.922 - 0 * (Qp a b (dens φ) t - 0.37)) - Qp a b (dens φ) t)) / ((0.922 - 0 * (Qp a b (dens φ) t - 0.37)) - (Qp a b (dens φ) t)) = 1 - (Qp a b (dens φ) t) / ((0.922 - 0 * (Qp a b (dens φ) t - 0.37)) - (Qp a b (dens φ) t)) - 0.1 * 0.012 := by
      rw [div_eq_iff Nq.ne', sub_mul, sub_mul, one_mul, div_mul_cancel₀ _ Nq.ne']
      ring
    rw [eK]
    exact LZ.trans (mul_le_mul_of_nonneg_left (by linarith) P0.le)

set_option maxHeartbeats 400000 in
/-- row 2, band B -/
theorem s15_frow2B {a b : ℝ} {φ : ℝ → ℝ} (hb : 0 < b) (hab : b < a) (hs : a + b < 1) (p : Pr a b φ)
    {t₀ t : ℝ} (hP : Pp a b (dens φ) t₀ = 0.72 * (1 - a)) (tt : t₀ ≤ t)
    (qx : 0.37 ≤ Qp a b (dens φ) t) (qQ : Qp a b (dens φ) t ≤ 0.395)
    {n : ℝ} (hn : n = 1 - a) (h1 : Pp a b (dens φ) t < 0.72 * n) (n0 : 0.10 ≤ n) (n1 : n ≤ 0.15) (bn : b < n)
    (b1 : b ≤ 0.13) (b2 : 0.13 < n → b ≤ 0.118)
    (H' : Adm (1 - n) b (Pp a b (dens φ) t) (Qp a b (dens φ) t) (sl a (dens φ) t) (sl b (dens φ) t) (Mt (dens φ) 1 t))
    (wr : sl b (dens φ) t ≤ 1.05 * Pp a b (dens φ) t)
    (hM : Mt (dens φ) 1 t ≤ 1 + sl b (dens φ) t
      + (3 * sl b (dens φ) t - 1) * ((1 - sl a (dens φ) t) / (1 - sl b (dens φ) t)))
    (I1 : Qp a b (dens φ) t * (2 - sl a (dens φ) t - sl b (dens φ) t)
      ≤ Mt (dens φ) 1 t ^ n * (1 - sl a (dens φ) t))
    (d : 0.125 ≤ n) :
    s15_R n b (Pp a b (dens φ) t) (Qp a b (dens φ) t) (sl a (dens φ) t) (sl b (dens φ) t)
      (0 * ((1 - (1 - n) ^ 2) * Qp a b (dens φ) t / Gamma (2 - (1 - n)))) := by
  have H := H'
  have P0 := H'.P0
  have q0 := H'.Q0
  have w0 := H'.w0
  have wu := H'.wu
  have u1 := H'.u1
  have np : 0 < n := by linarith
  have l0' : 0.125 ≤ n := d
  have r0' : n ≤ 0.15 := n1
  rcases le_total (Pp a b (dens φ) t) (3.12 * n ^ 2) with c | c
  swap
  · exact s15_dir2B l0' r0' hb bn b1 b2 H' qx qQ wr c h1.le hM
  obtain ⟨t₁, _, v⟩ := ps_visit hb hab hs p tt hP.ge (by rw [← hn]; exact h1)
  have bna : b < 1 - a := by rw [← hn]; exact bn
  have Lz : si_LB n (Qp a b (dens φ) t) ≤ (Pp a b (dens φ) t) * ((sl a (dens φ) t) - (1.35 + 0.60 * ((Qp a b (dens φ) t) / ((2.2:ℝ) ^ n - (Qp a b (dens φ) t)))) * ((Qp a b (dens φ) t) / ((2.2:ℝ) ^ n - (Qp a b (dens φ) t))) * (sl b (dens φ) t)) := by
    have h : si_LB (1 - a) (Qp a b (dens φ) t) ≤ ps_Z a b (dens φ) t := si_priceB hb hab hs p (by rw [← hn]; exact l0') (by rw [← hn]; exact n1) bna b1 v
    rw [hn]
    unfold ps_Z ps_Tq at h
    exact h
  have Lp := si_LB_pos n (Qp a b (dens φ) t)
  have Cn : 1 ≤ (2.2:ℝ) ^ n ∧ (2.2:ℝ) ^ n ≤ 1.126 := by
    rw [hn]
    exact ps_C (a := a) (by rw [← hn]; linarith) (by rw [← hn]; exact n1)
  obtain ⟨tK, num⟩ := s15_pc2B l0' r0' qx qQ
  have Nq : 0 < (0.911 - 0 * (Qp a b (dens φ) t - 0.37)) - (Qp a b (dens φ) t) := by linarith
  refine s15_small2B (Tp := n ^ 2 / si_LB n (Qp a b (dens φ) t)) (L := si_LB n (Qp a b (dens φ) t)) (lam := 0) (h := 0)
    l0' r0' hb bn b1 b2 H' qx qQ wr c hM ?_ (div_pos (pow_pos np 2) Lp) (by norm_num) ?_ tK num
  · rw [div_mul_cancel₀ _ Lp.ne']
    linarith
  · intro mu
    have I1n : (Qp a b (dens φ) t) * (2 - (sl a (dens φ) t) - (sl b (dens φ) t)) ≤ (0.911 - 0 * (Qp a b (dens φ) t - 0.37)) * (1 - (sl a (dens φ) t)) :=
      I1.trans (mul_le_mul_of_nonneg_right mu.le (by linarith))
    obtain ⟨_, Rμ⟩ := s15_RI u1 wu q0 I1n
    have l1 : 0 < 1 - (sl b (dens φ) t) := by linarith
    have eR : (1 - (sl a (dens φ) t)) / (1 - (sl b (dens φ) t)) * (1 - (sl b (dens φ) t)) = 1 - (sl a (dens φ) t) := div_mul_cancel₀ _ l1.ne'
    have DD : (Qp a b (dens φ) t) / ((0.911 - 0 * (Qp a b (dens φ) t - 0.37)) - (Qp a b (dens φ) t)) + 0.1 ≤ (1.35 + 0.60 * ((Qp a b (dens φ) t) / ((2.2:ℝ) ^ n - (Qp a b (dens φ) t)))) * ((Qp a b (dens φ) t) / ((2.2:ℝ) ^ n - (Qp a b (dens φ) t))) := by
      refine s15_Dlow q0 (qQ.trans (by norm_num)) Cn.1 Cn.2 Nq ?_
      have p1 := mul_nonneg (sub_nonneg.2 qx) (sub_nonneg.2 qQ)
      have p2 := mul_nonneg p1 q0.le
      nlinarith only [qx, qQ, p1, p2]
    have dw := mul_le_mul_of_nonneg_right DD w0.le
    have m := mul_le_mul_of_nonneg_right Rμ (show (0:ℝ) ≤ 1 - (sl b (dens φ) t) by linarith)
    rw [eR] at m
    have UD : (sl a (dens φ) t) - (1.35 + 0.60 * ((Qp a b (dens φ) t) / ((2.2:ℝ) ^ n - (Qp a b (dens φ) t)))) * ((Qp a b (dens φ) t) / ((2.2:ℝ) ^ n - (Qp a b (dens φ) t))) * (sl b (dens φ) t)
        ≤ 1 - (Qp a b (dens φ) t) / ((0.911 - 0 * (Qp a b (dens φ) t - 0.37)) - (Qp a b (dens φ) t)) - 0.1 * (sl b (dens φ) t) := by linarith
    have LZ := Lz.trans (mul_le_mul_of_nonneg_left UD P0.le)
    have kx : 0.37 / (0.911 - 0.37) ≤ (Qp a b (dens φ) t) / ((0.911 - 0 * (Qp a b (dens φ) t - 0.37)) - (Qp a b (dens φ) t)) :=
      div_le_div₀ q0.le qx Nq (by linarith)
    have Lx : 0.640 * n ^ 2 ≤ si_LB n 0.37 := (si_tabLB l0' r0').2.2.2.2.2.2.1
    have mono := si_monoB l0' r0' (show 0.37 ∈ Set.Icc (0.28:ℝ) 0.429 by constructor <;> norm_num)
      (show (Qp a b (dens φ) t) ∈ Set.Icc (0.28:ℝ) 0.429 from ⟨le_trans (by norm_num) qx, qQ.trans (by norm_num)⟩) qx
    have Pt : 2 * n ^ 2 ≤ (Pp a b (dens φ) t) := by
      by_contra hc
      rw [not_le] at hc
      have K1 : 2 * (1 - (Qp a b (dens φ) t) / ((0.911 - 0 * (Qp a b (dens φ) t - 0.37)) - (Qp a b (dens φ) t))) ≤ 0.640 := by
        have h : (2:ℝ) * (1 - 0.37 / (0.911 - 0.37)) ≤ 0.640 := by norm_num
        linarith
      have K0 : 0 < 1 - (Qp a b (dens φ) t) / ((0.911 - 0 * (Qp a b (dens φ) t - 0.37)) - (Qp a b (dens φ) t)) := by
        rw [sub_pos, div_lt_one Nq]; linarith
      have le : (Pp a b (dens φ) t) * (1 - (Qp a b (dens φ) t) / ((0.911 - 0 * (Qp a b (dens φ) t - 0.37)) - (Qp a b (dens φ) t)) - 0.1 * (sl b (dens φ) t)) ≤ (Pp a b (dens φ) t) * (1 - (Qp a b (dens φ) t) / ((0.911 - 0 * (Qp a b (dens φ) t - 0.37)) - (Qp a b (dens φ) t))) :=
        mul_le_mul_of_nonneg_left (by linarith) P0.le
      have lt := mul_lt_mul_of_pos_right hc K0
      have m1 := mul_le_mul_of_nonneg_left K1 (sq_nonneg n)
      linarith
    have Ww : 0.01875 ≤ (sl b (dens φ) t) := by
      have Pl : 2 * 0.125 ^ 2 ≤ (Pp a b (dens φ) t) :=
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by norm_num) l0' 2) (by norm_num)).trans Pt
      have := s15_wW (c := 0.04) (ω := 0.6) P0 hb b1 H.Pw (by norm_num) (by linarith) (by norm_num)
        (s15_le_rp (by norm_num) (by norm_num) (by norm_num) (by norm_num))
      linarith
    have eK : ((0.911 - 0 * (Qp a b (dens φ) t - 0.37)) - 2 * Qp a b (dens φ) t - 0.1 * 0.01875 * ((0.911 - 0 * (Qp a b (dens φ) t - 0.37)) - Qp a b (dens φ) t)) / ((0.911 - 0 * (Qp a b (dens φ) t - 0.37)) - (Qp a b (dens φ) t)) = 1 - (Qp a b (dens φ) t) / ((0.911 - 0 * (Qp a b (dens φ) t - 0.37)) - (Qp a b (dens φ) t)) - 0.1 * 0.01875 := by
      rw [div_eq_iff Nq.ne', sub_mul, sub_mul, one_mul, div_mul_cancel₀ _ Nq.ne']
      ring
    rw [eK]
    exact LZ.trans (mul_le_mul_of_nonneg_left (by linarith) P0.le)

set_option maxHeartbeats 400000 in
/-- row 2 -/
theorem s15_frow2 {a b : ℝ} {φ : ℝ → ℝ} (hb : 0 < b) (hab : b < a) (hs : a + b < 1) (p : Pr a b φ)
    (n0 : 0.10 ≤ 1 - a) (n1 : 1 - a ≤ 0.15) (bn : b < 1 - a) (b1 : b ≤ 0.13) (b2 : 0.13 < 1 - a → b ≤ 0.118)
    {t₀ t : ℝ} (hP : Pp a b (dens φ) t₀ = 0.72 * (1 - a)) (tt : t₀ ≤ t)
    (h1 : Pp a b (dens φ) t < 0.72 * (1 - a)) (qx : 0.37 ≤ Qp a b (dens φ) t) (qQ : Qp a b (dens φ) t ≤ 0.395) :
    s15_R (1 - a) b (Pp a b (dens φ) t) (Qp a b (dens φ) t) (sl a (dens φ) t) (sl b (dens φ) t)
      (0 * ((1 - (1 - (1 - a)) ^ 2) * Qp a b (dens φ) t / Gamma (2 - (1 - (1 - a))))) := by
  have H := adm hb hab hs p t
  have H' : Adm (1 - (1 - a)) b (Pp a b (dens φ) t) (Qp a b (dens φ) t) (sl a (dens φ) t) (sl b (dens φ) t)
      (Mt (dens φ) 1 t) := by rwa [show 1 - (1 - a) = a by ring]
  have P0 := H.P0
  have q0 := H.Q0
  have w0 := H.w0
  have wu := H.wu
  have u1 := H.u1
  have M0 := H.M0
  have u0 : 0 ≤ sl a (dens φ) t := le_trans w0.le wu
  have P108 : Pp a b (dens φ) t ≤ 0.108 := by linarith
  have hM : Mt (dens φ) 1 t ≤ 1 + sl b (dens φ) t
      + (3 * sl b (dens φ) t - 1) * ((1 - sl a (dens φ) t) / (1 - sl b (dens φ) t)) := by
    have m1 := ps_M1_le hb hab hs p t
    have m2 := ps_Mb_le hb hab hs p t
    simp only at m1
    have R0 : 0 ≤ (1 - sl a (dens φ) t) / (1 - sl b (dens φ) t) :=
      div_nonneg (by linarith) (by linarith)
    have m := mul_le_mul_of_nonneg_right (show Pp a b (dens φ) t * Mt (dens φ) b t + 2 * sl b (dens φ) t - 1
      ≤ 3 * sl b (dens φ) t - 1 by linarith) R0
    linarith
  have e : b / a ≤ ((13:ℕ):ℝ) / ((85:ℕ):ℝ) := by
    rw [div_le_iff₀ (by linarith)]
    push_cast
    linarith
  have e0 : 0 ≤ b / a := div_nonneg hb.le (by linarith)
  have I1 : Qp a b (dens φ) t * (2 - sl a (dens φ) t - sl b (dens φ) t)
      ≤ Mt (dens φ) 1 t ^ (1 - a) * (1 - sl a (dens φ) t) := H.I1
  have wr_of : ∀ um ρ : ℝ, sl a (dens φ) t / Qp a b (dens φ) t ≤ um → 1 ≤ um → um ^ (((13:ℕ):ℝ) / ((85:ℕ):ℝ)) ≤ ρ →
      sl b (dens φ) t ≤ ρ * Pp a b (dens φ) t := by
    intro um ρ h h1um hr
    have u0q : 0 ≤ sl a (dens φ) t / Qp a b (dens φ) t := div_nonneg u0 q0.le
    have h5 : (sl a (dens φ) t / Qp a b (dens φ) t) ^ (b / a) ≤ ρ :=
      (rpow_le_rpow u0q h e0).trans ((rpow_le_rpow_of_exponent_le h1um e).trans hr)
    have := H.wP.trans (mul_le_mul_of_nonneg_left h5 P0.le)
    linarith
  have wr1 : sl b (dens φ) t ≤ 1.165 * Pp a b (dens φ) t := by
    refine wr_of 2.71 1.165 ?_ (by norm_num) (s15_rp_le (by norm_num) (by norm_num) (by norm_num) (by norm_num))
    rw [div_le_iff₀ q0]; linarith
  have H'' : Adm (1 - (1 - a)) b (Pp a b (dens φ) t) (Qp a b (dens φ) t) (sl a (dens φ) t) (sl b (dens φ) t)
      (Mt (dens φ) 1 t) := H'
  obtain ⟨M1, hm⟩ := s15_rmean (p := 0.108) (ρ := 1.165) (le_trans (by norm_num) n0) n1 H'' (le_trans (by norm_num) qx) P108
    (by norm_num) (by norm_num) (by norm_num) wr1 hM
  have μ1 : Mt (dens φ) 1 t ^ (1 - a) ≤ 1 := rpow_le_one M0.le M1 (by linarith)
  obtain ⟨μq, Rμ⟩ := s15_RI u1 wu q0 I1
  have R1 : 0.37 / (1 - 0.37) ≤ (1 - sl a (dens φ) t) / (1 - sl b (dens φ) t) :=
    (div_le_div₀ q0.le qx μq (by linarith)).trans Rμ
  have M737 : Mt (dens φ) 1 t ≤ 0.737 := by
    have m := mul_le_mul_of_nonneg_left R1 (show (0:ℝ) ≤ 1 - (1 + 2 * 1.165) * 0.108 by norm_num)
    norm_num at m hm
    linarith
  have μ97 : Mt (dens φ) 1 t ^ (1 - a) ≤ 0.97 := by
    refine (rpow_le_rpow_of_exponent_ge M0 M1 (show ((1:ℕ):ℝ) / ((10:ℕ):ℝ) ≤ 1 - a by push_cast; linarith)).trans ?_
    refine (rpow_le_rpow M0.le M737 (by positivity)).trans ?_
    exact s15_rp_le (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have R2 : 0.37 / (0.97 - 0.37) ≤ (1 - sl a (dens φ) t) / (1 - sl b (dens φ) t) :=
    (div_le_div₀ q0.le qx μq (by linarith)).trans Rμ
  have um : sl a (dens φ) t ≤ 0.462 := by
    have w13 : sl b (dens φ) t ≤ 1.165 * 0.108 := wr1.trans (mul_le_mul_of_nonneg_left P108 (by norm_num))
    have l1 : 0 < 1 - sl b (dens φ) t := by linarith
    have eR : (1 - sl a (dens φ) t) / (1 - sl b (dens φ) t) * (1 - sl b (dens φ) t) = 1 - sl a (dens φ) t :=
      div_mul_cancel₀ _ l1.ne'
    have m := mul_le_mul R2 (show 1 - 1.165 * 0.108 ≤ 1 - sl b (dens φ) t by linarith) (by norm_num)
      (le_trans (by norm_num) R2)
    rw [eR] at m
    norm_num at m
    linarith
  have wr : sl b (dens φ) t ≤ 1.05 * Pp a b (dens φ) t := by
    refine wr_of (0.462 / 0.37) 1.05 ?_ (by norm_num) (s15_rp_le (by norm_num) (by norm_num) (by norm_num) (by norm_num))
    exact div_le_div₀ (by norm_num) um (by norm_num) qx
  obtain ⟨n, hn⟩ : ∃ n : ℝ, n = 1 - a := ⟨_, rfl⟩
  rw [← hn] at H' n0 n1 bn b2 h1 I1 ⊢
  have np : 0 < n := by linarith
  rcases le_total n 0.125 with d | d
  · exact s15_frow2A hb hab hs p hP tt qx qQ hn h1 n0 n1 bn b1 b2 H' wr hM I1 d
  · exact s15_frow2B hb hab hs p hP tt qx qQ hn h1 n0 n1 bn b1 b2 H' wr hM I1 d

set_option maxHeartbeats 400000 in
/-- row 3, band A -/
theorem s15_frow3A {a b : ℝ} {φ : ℝ → ℝ} (hb : 0 < b) (hab : b < a) (hs : a + b < 1) (p : Pr a b φ)
    {t₀ t : ℝ} (hP : Pp a b (dens φ) t₀ = 0.72 * (1 - a)) (tt : t₀ ≤ t)
    (qx : 0.395 ≤ Qp a b (dens φ) t) (qQ : Qp a b (dens φ) t ≤ 0.411)
    {n : ℝ} (hn : n = 1 - a) (h1 : Pp a b (dens φ) t < 0.72 * n) (n0 : 0.10 ≤ n) (n1 : n ≤ 0.15) (bn : b < n)
    (b1 : b ≤ 0.13) (b2 : 0.13 < n → b ≤ 0.118)
    (H' : Adm (1 - n) b (Pp a b (dens φ) t) (Qp a b (dens φ) t) (sl a (dens φ) t) (sl b (dens φ) t) (Mt (dens φ) 1 t))
    (wr : sl b (dens φ) t ≤ 1.02 * Pp a b (dens φ) t)
    (hM : Mt (dens φ) 1 t ≤ 1 + sl b (dens φ) t
      + (3 * sl b (dens φ) t - 1) * ((1 - sl a (dens φ) t) / (1 - sl b (dens φ) t)))
    (I1 : Qp a b (dens φ) t * (2 - sl a (dens φ) t - sl b (dens φ) t)
      ≤ Mt (dens φ) 1 t ^ n * (1 - sl a (dens φ) t))
    (d : n ≤ 0.125) :
    s15_R n b (Pp a b (dens φ) t) (Qp a b (dens φ) t) (sl a (dens φ) t) (sl b (dens φ) t)
      (0 * ((1 - (1 - n) ^ 2) * Qp a b (dens φ) t / Gamma (2 - (1 - n)))) := by
  have H := H'
  have P0 := H'.P0
  have q0 := H'.Q0
  have w0 := H'.w0
  have wu := H'.wu
  have u1 := H'.u1
  have np : 0 < n := by linarith
  have l0' : 0.1 ≤ n := le_trans (by norm_num) n0
  have r0' : n ≤ 0.125 := d
  rcases le_total (Pp a b (dens φ) t) (4.55 * n ^ 2) with c | c
  swap
  · exact s15_dir3A l0' r0' hb bn b1 b2 H' qx qQ wr c h1.le hM
  obtain ⟨t₁, _, v⟩ := ps_visit hb hab hs p tt hP.ge (by rw [← hn]; exact h1)
  have bna : b < 1 - a := by rw [← hn]; exact bn
  have Lz : si_LA n (Qp a b (dens φ) t) ≤ (Pp a b (dens φ) t) * ((sl a (dens φ) t) - (1.35 + 0.60 * ((Qp a b (dens φ) t) / ((2.2:ℝ) ^ n - (Qp a b (dens φ) t)))) * ((Qp a b (dens φ) t) / ((2.2:ℝ) ^ n - (Qp a b (dens φ) t))) * (sl b (dens φ) t)) := by
    have h : si_LA (1 - a) (Qp a b (dens φ) t) ≤ ps_Z a b (dens φ) t := si_priceA hb hab hs p (by rw [← hn]; exact n0) (by rw [← hn]; exact r0') bna v
    rw [hn]
    unfold ps_Z ps_Tq at h
    exact h
  have Lp := si_LA_pos n (Qp a b (dens φ) t)
  have Cn : 1 ≤ (2.2:ℝ) ^ n ∧ (2.2:ℝ) ^ n ≤ 1.126 := by
    rw [hn]
    exact ps_C (a := a) (by rw [← hn]; linarith) (by rw [← hn]; exact n1)
  obtain ⟨tK, num⟩ := s15_pc3A l0' r0' qx qQ
  have Nq : 0 < (0.922 - 0 * (Qp a b (dens φ) t - 0.395)) - (Qp a b (dens φ) t) := by linarith
  refine s15_small3A (Tp := n ^ 2 / si_LA n (Qp a b (dens φ) t)) (L := si_LA n (Qp a b (dens φ) t)) (lam := 0) (h := 0)
    l0' r0' hb bn b1 b2 H' qx qQ wr c hM ?_ (div_pos (pow_pos np 2) Lp) (by norm_num) ?_ tK num
  · rw [div_mul_cancel₀ _ Lp.ne']
    linarith
  · intro mu
    have I1n : (Qp a b (dens φ) t) * (2 - (sl a (dens φ) t) - (sl b (dens φ) t)) ≤ (0.922 - 0 * (Qp a b (dens φ) t - 0.395)) * (1 - (sl a (dens φ) t)) :=
      I1.trans (mul_le_mul_of_nonneg_right mu.le (by linarith))
    obtain ⟨_, Rμ⟩ := s15_RI u1 wu q0 I1n
    have l1 : 0 < 1 - (sl b (dens φ) t) := by linarith
    have eR : (1 - (sl a (dens φ) t)) / (1 - (sl b (dens φ) t)) * (1 - (sl b (dens φ) t)) = 1 - (sl a (dens φ) t) := div_mul_cancel₀ _ l1.ne'
    have DD : (Qp a b (dens φ) t) / ((0.922 - 0 * (Qp a b (dens φ) t - 0.395)) - (Qp a b (dens φ) t)) + 0.15 ≤ (1.35 + 0.60 * ((Qp a b (dens φ) t) / ((2.2:ℝ) ^ n - (Qp a b (dens φ) t)))) * ((Qp a b (dens φ) t) / ((2.2:ℝ) ^ n - (Qp a b (dens φ) t))) := by
      refine s15_Dlow q0 (qQ.trans (by norm_num)) Cn.1 Cn.2 Nq ?_
      have p1 := mul_nonneg (sub_nonneg.2 qx) (sub_nonneg.2 qQ)
      have p2 := mul_nonneg p1 q0.le
      nlinarith only [qx, qQ, p1, p2]
    have dw := mul_le_mul_of_nonneg_right DD w0.le
    have m := mul_le_mul_of_nonneg_right Rμ (show (0:ℝ) ≤ 1 - (sl b (dens φ) t) by linarith)
    rw [eR] at m
    have UD : (sl a (dens φ) t) - (1.35 + 0.60 * ((Qp a b (dens φ) t) / ((2.2:ℝ) ^ n - (Qp a b (dens φ) t)))) * ((Qp a b (dens φ) t) / ((2.2:ℝ) ^ n - (Qp a b (dens φ) t))) * (sl b (dens φ) t)
        ≤ 1 - (Qp a b (dens φ) t) / ((0.922 - 0 * (Qp a b (dens φ) t - 0.395)) - (Qp a b (dens φ) t)) - 0.15 * (sl b (dens φ) t) := by linarith
    have LZ := Lz.trans (mul_le_mul_of_nonneg_left UD P0.le)
    have kx : 0.395 / (0.922 - 0.395) ≤ (Qp a b (dens φ) t) / ((0.922 - 0 * (Qp a b (dens φ) t - 0.395)) - (Qp a b (dens φ) t)) :=
      div_le_div₀ q0.le qx Nq (by linarith)
    have Lx : 0.950 * n ^ 2 ≤ si_LA n 0.395 := (si_tabLA n0 r0').2.2.2.2.2.2.2
    have mono := si_monoA n0 r0' (show 0.395 ∈ Set.Icc (0.28:ℝ) 0.429 by constructor <;> norm_num)
      (show (Qp a b (dens φ) t) ∈ Set.Icc (0.28:ℝ) 0.429 from ⟨le_trans (by norm_num) qx, qQ.trans (by norm_num)⟩) qx
    have Pt : 3.1 * n ^ 2 ≤ (Pp a b (dens φ) t) := by
      by_contra hc
      rw [not_le] at hc
      have K1 : 3.1 * (1 - (Qp a b (dens φ) t) / ((0.922 - 0 * (Qp a b (dens φ) t - 0.395)) - (Qp a b (dens φ) t))) ≤ 0.950 := by
        have h : (3.1:ℝ) * (1 - 0.395 / (0.922 - 0.395)) ≤ 0.950 := by norm_num
        linarith
      have K0 : 0 < 1 - (Qp a b (dens φ) t) / ((0.922 - 0 * (Qp a b (dens φ) t - 0.395)) - (Qp a b (dens φ) t)) := by
        rw [sub_pos, div_lt_one Nq]; linarith
      have le : (Pp a b (dens φ) t) * (1 - (Qp a b (dens φ) t) / ((0.922 - 0 * (Qp a b (dens φ) t - 0.395)) - (Qp a b (dens φ) t)) - 0.15 * (sl b (dens φ) t)) ≤ (Pp a b (dens φ) t) * (1 - (Qp a b (dens φ) t) / ((0.922 - 0 * (Qp a b (dens φ) t - 0.395)) - (Qp a b (dens φ) t))) :=
        mul_le_mul_of_nonneg_left (by linarith) P0.le
      have lt := mul_lt_mul_of_pos_right hc K0
      have m1 := mul_le_mul_of_nonneg_left K1 (sq_nonneg n)
      linarith
    have Ww : 0.0186 ≤ (sl b (dens φ) t) := by
      have Pl : 3.1 * 0.1 ^ 2 ≤ (Pp a b (dens φ) t) :=
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by norm_num) l0' 2) (by norm_num)).trans Pt
      have := s15_wW (c := 0.04) (ω := 0.6) P0 hb b1 H.Pw (by norm_num) (by linarith) (by norm_num)
        (s15_le_rp (by norm_num) (by norm_num) (by norm_num) (by norm_num))
      linarith
    have eK : ((0.922 - 0 * (Qp a b (dens φ) t - 0.395)) - 2 * Qp a b (dens φ) t - 0.15 * 0.0186 * ((0.922 - 0 * (Qp a b (dens φ) t - 0.395)) - Qp a b (dens φ) t)) / ((0.922 - 0 * (Qp a b (dens φ) t - 0.395)) - (Qp a b (dens φ) t)) = 1 - (Qp a b (dens φ) t) / ((0.922 - 0 * (Qp a b (dens φ) t - 0.395)) - (Qp a b (dens φ) t)) - 0.15 * 0.0186 := by
      rw [div_eq_iff Nq.ne', sub_mul, sub_mul, one_mul, div_mul_cancel₀ _ Nq.ne']
      ring
    rw [eK]
    exact LZ.trans (mul_le_mul_of_nonneg_left (by linarith) P0.le)

set_option maxHeartbeats 400000 in
/-- row 3, band B -/
theorem s15_frow3B {a b : ℝ} {φ : ℝ → ℝ} (hb : 0 < b) (hab : b < a) (hs : a + b < 1) (p : Pr a b φ)
    {t₀ t : ℝ} (hP : Pp a b (dens φ) t₀ = 0.72 * (1 - a)) (tt : t₀ ≤ t)
    (qx : 0.395 ≤ Qp a b (dens φ) t) (qQ : Qp a b (dens φ) t ≤ 0.411)
    {n : ℝ} (hn : n = 1 - a) (h1 : Pp a b (dens φ) t < 0.72 * n) (n0 : 0.10 ≤ n) (n1 : n ≤ 0.15) (bn : b < n)
    (b1 : b ≤ 0.13) (b2 : 0.13 < n → b ≤ 0.118)
    (H' : Adm (1 - n) b (Pp a b (dens φ) t) (Qp a b (dens φ) t) (sl a (dens φ) t) (sl b (dens φ) t) (Mt (dens φ) 1 t))
    (wr : sl b (dens φ) t ≤ 1.02 * Pp a b (dens φ) t)
    (hM : Mt (dens φ) 1 t ≤ 1 + sl b (dens φ) t
      + (3 * sl b (dens φ) t - 1) * ((1 - sl a (dens φ) t) / (1 - sl b (dens φ) t)))
    (I1 : Qp a b (dens φ) t * (2 - sl a (dens φ) t - sl b (dens φ) t)
      ≤ Mt (dens φ) 1 t ^ n * (1 - sl a (dens φ) t))
    (d : 0.125 ≤ n) :
    s15_R n b (Pp a b (dens φ) t) (Qp a b (dens φ) t) (sl a (dens φ) t) (sl b (dens φ) t)
      (0 * ((1 - (1 - n) ^ 2) * Qp a b (dens φ) t / Gamma (2 - (1 - n)))) := by
  have H := H'
  have P0 := H'.P0
  have q0 := H'.Q0
  have w0 := H'.w0
  have wu := H'.wu
  have u1 := H'.u1
  have np : 0 < n := by linarith
  have l0' : 0.125 ≤ n := d
  have r0' : n ≤ 0.15 := n1
  rcases le_total (Pp a b (dens φ) t) (4.55 * n ^ 2) with c | c
  swap
  · exact s15_dir3B l0' r0' hb bn b1 b2 H' qx qQ wr c h1.le hM
  obtain ⟨t₁, _, v⟩ := ps_visit hb hab hs p tt hP.ge (by rw [← hn]; exact h1)
  have bna : b < 1 - a := by rw [← hn]; exact bn
  have Lz : si_LB n (Qp a b (dens φ) t) ≤ (Pp a b (dens φ) t) * ((sl a (dens φ) t) - (1.35 + 0.60 * ((Qp a b (dens φ) t) / ((2.2:ℝ) ^ n - (Qp a b (dens φ) t)))) * ((Qp a b (dens φ) t) / ((2.2:ℝ) ^ n - (Qp a b (dens φ) t))) * (sl b (dens φ) t)) := by
    have h : si_LB (1 - a) (Qp a b (dens φ) t) ≤ ps_Z a b (dens φ) t := si_priceB hb hab hs p (by rw [← hn]; exact l0') (by rw [← hn]; exact n1) bna b1 v
    rw [hn]
    unfold ps_Z ps_Tq at h
    exact h
  have Lp := si_LB_pos n (Qp a b (dens φ) t)
  have Cn : 1 ≤ (2.2:ℝ) ^ n ∧ (2.2:ℝ) ^ n ≤ 1.126 := by
    rw [hn]
    exact ps_C (a := a) (by rw [← hn]; linarith) (by rw [← hn]; exact n1)
  obtain ⟨tK, num⟩ := s15_pc3B l0' r0' qx qQ
  have Nq : 0 < (0.924 - 0 * (Qp a b (dens φ) t - 0.395)) - (Qp a b (dens φ) t) := by linarith
  refine s15_small3B (Tp := n ^ 2 / si_LB n (Qp a b (dens φ) t)) (L := si_LB n (Qp a b (dens φ) t)) (lam := 0) (h := 0)
    l0' r0' hb bn b1 b2 H' qx qQ wr c hM ?_ (div_pos (pow_pos np 2) Lp) (by norm_num) ?_ tK num
  · rw [div_mul_cancel₀ _ Lp.ne']
    linarith
  · intro mu
    have I1n : (Qp a b (dens φ) t) * (2 - (sl a (dens φ) t) - (sl b (dens φ) t)) ≤ (0.924 - 0 * (Qp a b (dens φ) t - 0.395)) * (1 - (sl a (dens φ) t)) :=
      I1.trans (mul_le_mul_of_nonneg_right mu.le (by linarith))
    obtain ⟨_, Rμ⟩ := s15_RI u1 wu q0 I1n
    have l1 : 0 < 1 - (sl b (dens φ) t) := by linarith
    have eR : (1 - (sl a (dens φ) t)) / (1 - (sl b (dens φ) t)) * (1 - (sl b (dens φ) t)) = 1 - (sl a (dens φ) t) := div_mul_cancel₀ _ l1.ne'
    have DD : (Qp a b (dens φ) t) / ((0.924 - 0 * (Qp a b (dens φ) t - 0.395)) - (Qp a b (dens φ) t)) + 0.15 ≤ (1.35 + 0.60 * ((Qp a b (dens φ) t) / ((2.2:ℝ) ^ n - (Qp a b (dens φ) t)))) * ((Qp a b (dens φ) t) / ((2.2:ℝ) ^ n - (Qp a b (dens φ) t))) := by
      refine s15_Dlow q0 (qQ.trans (by norm_num)) Cn.1 Cn.2 Nq ?_
      have p1 := mul_nonneg (sub_nonneg.2 qx) (sub_nonneg.2 qQ)
      have p2 := mul_nonneg p1 q0.le
      nlinarith only [qx, qQ, p1, p2]
    have dw := mul_le_mul_of_nonneg_right DD w0.le
    have m := mul_le_mul_of_nonneg_right Rμ (show (0:ℝ) ≤ 1 - (sl b (dens φ) t) by linarith)
    rw [eR] at m
    have UD : (sl a (dens φ) t) - (1.35 + 0.60 * ((Qp a b (dens φ) t) / ((2.2:ℝ) ^ n - (Qp a b (dens φ) t)))) * ((Qp a b (dens φ) t) / ((2.2:ℝ) ^ n - (Qp a b (dens φ) t))) * (sl b (dens φ) t)
        ≤ 1 - (Qp a b (dens φ) t) / ((0.924 - 0 * (Qp a b (dens φ) t - 0.395)) - (Qp a b (dens φ) t)) - 0.15 * (sl b (dens φ) t) := by linarith
    have LZ := Lz.trans (mul_le_mul_of_nonneg_left UD P0.le)
    have kx : 0.395 / (0.924 - 0.395) ≤ (Qp a b (dens φ) t) / ((0.924 - 0 * (Qp a b (dens φ) t - 0.395)) - (Qp a b (dens φ) t)) :=
      div_le_div₀ q0.le qx Nq (by linarith)
    have Lx : 0.795 * n ^ 2 ≤ si_LB n 0.395 := (si_tabLB l0' r0').2.2.2.2.2.2.2
    have mono := si_monoB l0' r0' (show 0.395 ∈ Set.Icc (0.28:ℝ) 0.429 by constructor <;> norm_num)
      (show (Qp a b (dens φ) t) ∈ Set.Icc (0.28:ℝ) 0.429 from ⟨le_trans (by norm_num) qx, qQ.trans (by norm_num)⟩) qx
    have Pt : 3.1 * n ^ 2 ≤ (Pp a b (dens φ) t) := by
      by_contra hc
      rw [not_le] at hc
      have K1 : 3.1 * (1 - (Qp a b (dens φ) t) / ((0.924 - 0 * (Qp a b (dens φ) t - 0.395)) - (Qp a b (dens φ) t))) ≤ 0.795 := by
        have h : (3.1:ℝ) * (1 - 0.395 / (0.924 - 0.395)) ≤ 0.795 := by norm_num
        linarith
      have K0 : 0 < 1 - (Qp a b (dens φ) t) / ((0.924 - 0 * (Qp a b (dens φ) t - 0.395)) - (Qp a b (dens φ) t)) := by
        rw [sub_pos, div_lt_one Nq]; linarith
      have le : (Pp a b (dens φ) t) * (1 - (Qp a b (dens φ) t) / ((0.924 - 0 * (Qp a b (dens φ) t - 0.395)) - (Qp a b (dens φ) t)) - 0.15 * (sl b (dens φ) t)) ≤ (Pp a b (dens φ) t) * (1 - (Qp a b (dens φ) t) / ((0.924 - 0 * (Qp a b (dens φ) t - 0.395)) - (Qp a b (dens φ) t))) :=
        mul_le_mul_of_nonneg_left (by linarith) P0.le
      have lt := mul_lt_mul_of_pos_right hc K0
      have m1 := mul_le_mul_of_nonneg_left K1 (sq_nonneg n)
      linarith
    have Ww : 0.029062 ≤ (sl b (dens φ) t) := by
      have Pl : 3.1 * 0.125 ^ 2 ≤ (Pp a b (dens φ) t) :=
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by norm_num) l0' 2) (by norm_num)).trans Pt
      have := s15_wW (c := 0.04) (ω := 0.6) P0 hb b1 H.Pw (by norm_num) (by linarith) (by norm_num)
        (s15_le_rp (by norm_num) (by norm_num) (by norm_num) (by norm_num))
      linarith
    have eK : ((0.924 - 0 * (Qp a b (dens φ) t - 0.395)) - 2 * Qp a b (dens φ) t - 0.15 * 0.029062 * ((0.924 - 0 * (Qp a b (dens φ) t - 0.395)) - Qp a b (dens φ) t)) / ((0.924 - 0 * (Qp a b (dens φ) t - 0.395)) - (Qp a b (dens φ) t)) = 1 - (Qp a b (dens φ) t) / ((0.924 - 0 * (Qp a b (dens φ) t - 0.395)) - (Qp a b (dens φ) t)) - 0.15 * 0.029062 := by
      rw [div_eq_iff Nq.ne', sub_mul, sub_mul, one_mul, div_mul_cancel₀ _ Nq.ne']
      ring
    rw [eK]
    exact LZ.trans (mul_le_mul_of_nonneg_left (by linarith) P0.le)

set_option maxHeartbeats 400000 in
/-- row 3 -/
theorem s15_frow3 {a b : ℝ} {φ : ℝ → ℝ} (hb : 0 < b) (hab : b < a) (hs : a + b < 1) (p : Pr a b φ)
    (n0 : 0.10 ≤ 1 - a) (n1 : 1 - a ≤ 0.15) (bn : b < 1 - a) (b1 : b ≤ 0.13) (b2 : 0.13 < 1 - a → b ≤ 0.118)
    {t₀ t : ℝ} (hP : Pp a b (dens φ) t₀ = 0.72 * (1 - a)) (tt : t₀ ≤ t)
    (h1 : Pp a b (dens φ) t < 0.72 * (1 - a)) (qx : 0.395 ≤ Qp a b (dens φ) t) (qQ : Qp a b (dens φ) t ≤ 0.411) :
    s15_R (1 - a) b (Pp a b (dens φ) t) (Qp a b (dens φ) t) (sl a (dens φ) t) (sl b (dens φ) t)
      (0 * ((1 - (1 - (1 - a)) ^ 2) * Qp a b (dens φ) t / Gamma (2 - (1 - (1 - a))))) := by
  have H := adm hb hab hs p t
  have H' : Adm (1 - (1 - a)) b (Pp a b (dens φ) t) (Qp a b (dens φ) t) (sl a (dens φ) t) (sl b (dens φ) t)
      (Mt (dens φ) 1 t) := by rwa [show 1 - (1 - a) = a by ring]
  have P0 := H.P0
  have q0 := H.Q0
  have w0 := H.w0
  have wu := H.wu
  have u1 := H.u1
  have M0 := H.M0
  have u0 : 0 ≤ sl a (dens φ) t := le_trans w0.le wu
  have P108 : Pp a b (dens φ) t ≤ 0.108 := by linarith
  have hM : Mt (dens φ) 1 t ≤ 1 + sl b (dens φ) t
      + (3 * sl b (dens φ) t - 1) * ((1 - sl a (dens φ) t) / (1 - sl b (dens φ) t)) := by
    have m1 := ps_M1_le hb hab hs p t
    have m2 := ps_Mb_le hb hab hs p t
    simp only at m1
    have R0 : 0 ≤ (1 - sl a (dens φ) t) / (1 - sl b (dens φ) t) :=
      div_nonneg (by linarith) (by linarith)
    have m := mul_le_mul_of_nonneg_right (show Pp a b (dens φ) t * Mt (dens φ) b t + 2 * sl b (dens φ) t - 1
      ≤ 3 * sl b (dens φ) t - 1 by linarith) R0
    linarith
  have e : b / a ≤ ((13:ℕ):ℝ) / ((85:ℕ):ℝ) := by
    rw [div_le_iff₀ (by linarith)]
    push_cast
    linarith
  have e0 : 0 ≤ b / a := div_nonneg hb.le (by linarith)
  have I1 : Qp a b (dens φ) t * (2 - sl a (dens φ) t - sl b (dens φ) t)
      ≤ Mt (dens φ) 1 t ^ (1 - a) * (1 - sl a (dens φ) t) := H.I1
  have wr_of : ∀ um ρ : ℝ, sl a (dens φ) t / Qp a b (dens φ) t ≤ um → 1 ≤ um → um ^ (((13:ℕ):ℝ) / ((85:ℕ):ℝ)) ≤ ρ →
      sl b (dens φ) t ≤ ρ * Pp a b (dens φ) t := by
    intro um ρ h h1um hr
    have u0q : 0 ≤ sl a (dens φ) t / Qp a b (dens φ) t := div_nonneg u0 q0.le
    have h5 : (sl a (dens φ) t / Qp a b (dens φ) t) ^ (b / a) ≤ ρ :=
      (rpow_le_rpow u0q h e0).trans ((rpow_le_rpow_of_exponent_le h1um e).trans hr)
    have := H.wP.trans (mul_le_mul_of_nonneg_left h5 P0.le)
    linarith
  have wr1 : sl b (dens φ) t ≤ 1.165 * Pp a b (dens φ) t := by
    refine wr_of 2.71 1.165 ?_ (by norm_num) (s15_rp_le (by norm_num) (by norm_num) (by norm_num) (by norm_num))
    rw [div_le_iff₀ q0]; linarith
  have H'' : Adm (1 - (1 - a)) b (Pp a b (dens φ) t) (Qp a b (dens φ) t) (sl a (dens φ) t) (sl b (dens φ) t)
      (Mt (dens φ) 1 t) := H'
  obtain ⟨M1, hm⟩ := s15_rmean (p := 0.108) (ρ := 1.165) (le_trans (by norm_num) n0) n1 H'' (le_trans (by norm_num) qx) P108
    (by norm_num) (by norm_num) (by norm_num) wr1 hM
  have μ1 : Mt (dens φ) 1 t ^ (1 - a) ≤ 1 := rpow_le_one M0.le M1 (by linarith)
  obtain ⟨μq, Rμ⟩ := s15_RI u1 wu q0 I1
  have R1 : 0.395 / (1 - 0.395) ≤ (1 - sl a (dens φ) t) / (1 - sl b (dens φ) t) :=
    (div_le_div₀ q0.le qx μq (by linarith)).trans Rμ
  have M737 : Mt (dens φ) 1 t ≤ 0.737 := by
    have m := mul_le_mul_of_nonneg_left R1 (show (0:ℝ) ≤ 1 - (1 + 2 * 1.165) * 0.108 by norm_num)
    norm_num at m hm
    linarith
  have μ97 : Mt (dens φ) 1 t ^ (1 - a) ≤ 0.97 := by
    refine (rpow_le_rpow_of_exponent_ge M0 M1 (show ((1:ℕ):ℝ) / ((10:ℕ):ℝ) ≤ 1 - a by push_cast; linarith)).trans ?_
    refine (rpow_le_rpow M0.le M737 (by positivity)).trans ?_
    exact s15_rp_le (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have R2 : 0.395 / (0.97 - 0.395) ≤ (1 - sl a (dens φ) t) / (1 - sl b (dens φ) t) :=
    (div_le_div₀ q0.le qx μq (by linarith)).trans Rμ
  have um : sl a (dens φ) t ≤ 0.40 := by
    have w13 : sl b (dens φ) t ≤ 1.165 * 0.108 := wr1.trans (mul_le_mul_of_nonneg_left P108 (by norm_num))
    have l1 : 0 < 1 - sl b (dens φ) t := by linarith
    have eR : (1 - sl a (dens φ) t) / (1 - sl b (dens φ) t) * (1 - sl b (dens φ) t) = 1 - sl a (dens φ) t :=
      div_mul_cancel₀ _ l1.ne'
    have m := mul_le_mul R2 (show 1 - 1.165 * 0.108 ≤ 1 - sl b (dens φ) t by linarith) (by norm_num)
      (le_trans (by norm_num) R2)
    rw [eR] at m
    norm_num at m
    linarith
  have wr : sl b (dens φ) t ≤ 1.02 * Pp a b (dens φ) t := by
    refine wr_of (0.40 / 0.395) 1.02 ?_ (by norm_num) (s15_rp_le (by norm_num) (by norm_num) (by norm_num) (by norm_num))
    exact div_le_div₀ (by norm_num) um (by norm_num) qx
  obtain ⟨n, hn⟩ : ∃ n : ℝ, n = 1 - a := ⟨_, rfl⟩
  rw [← hn] at H' n0 n1 bn b2 h1 I1 ⊢
  have np : 0 < n := by linarith
  rcases le_total n 0.125 with d | d
  · exact s15_frow3A hb hab hs p hP tt qx qQ hn h1 n0 n1 bn b1 b2 H' wr hM I1 d
  · exact s15_frow3B hb hab hs p hP tt qx qQ hn h1 n0 n1 bn b1 b2 H' wr hM I1 d

end Smol1
