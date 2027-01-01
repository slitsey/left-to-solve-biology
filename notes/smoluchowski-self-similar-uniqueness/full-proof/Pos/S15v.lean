import Pos.S15u
import Pos.S15w

namespace Smol1
open Real MeasureTheory Set

/-! NEXT-LOW: the mean comparisons (LOWER-MEAN) and the assembly. -/

/-- LOWER-MEAN at `p₁ = .012`, `l = .10`: the derivative gap extends the comparison at `N` -/
lemma s15_low_mean {μ N x M : ℝ} (N0 : 0.96 ≤ N) (Nμ : N ≤ μ) (μ1 : μ ≤ 1) (x0 : 0 ≤ x) (x1 : x ≤ 0.26)
    (h1 : μ ^ 10 ≤ M) (h2 : M ≤ 1.01536 - 0.95392 * (x / (μ - x)))
    (num : 1.01536 < N ^ 10 + 0.95392 * (x / (N - x))) : False := by
  have Nx : 0 < N - x := by linarith
  have μx : 0 < μ - x := by linarith
  have pw : N ^ 10 + 10 * N ^ 9 * (μ - N) ≤ μ ^ 10 := by
    have N00 : 0 < N := by linarith
    have d0 : 0 ≤ (μ - N) / N := div_nonneg (by linarith) N00.le
    have B := one_add_mul_le_pow (show (-2:ℝ) ≤ (μ - N) / N by linarith) 10
    have e : 1 + (μ - N) / N = μ / N := by
      rw [sub_div, div_self N00.ne']
      ring
    rw [e, div_pow, le_div_iff₀ (pow_pos N00 10)] at B
    have hd : (μ - N) / N * N = μ - N := div_mul_cancel₀ _ N00.ne'
    have e2 : (1 + (10:ℕ) * ((μ - N) / N)) * N ^ 10 = N ^ 10 + 10 * N ^ 9 * (μ - N) := by
      calc _ = N ^ 10 + 10 * ((μ - N) / N * N) * N ^ 9 := by push_cast; ring
        _ = _ := by rw [hd]; ring
    linarith
  have N9 : 0.69 ≤ N ^ 9 := le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num) N0 9)
  have fr : x / (N - x) - x / (μ - x) ≤ 0.6 * (μ - N) := by
    rw [div_sub_div _ _ Nx.ne' μx.ne', div_le_iff₀ (mul_pos Nx μx)]
    have m : 0.7 * 0.7 ≤ (N - x) * (μ - x) := mul_le_mul (by linarith) (by linarith) (by norm_num) Nx.le
    have m2 := mul_le_mul_of_nonneg_left m (show 0 ≤ 0.6 * (μ - N) by linarith)
    have m3 := mul_le_mul_of_nonneg_right x1 (show 0 ≤ μ - N by linarith)
    nlinarith only [m2, m3, Nμ]
  have m4 := mul_le_mul_of_nonneg_right N9 (show 0 ≤ μ - N by linarith)
  nlinarith only [pw, fr, m4, h1, h2, num, Nμ]

theorem s15_low_proof {a b : ℝ} {φ : ℝ → ℝ} (hb : 0 < b) (hab : b < a) (hs : a + b < 1) (p : Pr a b φ)
    (n0 : 0.10 ≤ 1 - a) (n1 : 1 - a ≤ 0.15) (bn : b < 1 - a) (b1 : b ≤ 0.13) (b2 : 0.13 < 1 - a → b ≤ 0.118)
    {t₀ t : ℝ} (hP : Pp a b (dens φ) t₀ = 0.72 * (1 - a)) (tt : t₀ ≤ t)
    (h1 : Pp a b (dens φ) t < 0.72 * (1 - a)) (h2 : Qp a b (dens φ) t ≤ 0.28) :
    s15_R (1 - a) b (Pp a b (dens φ) t) (Qp a b (dens φ) t) (sl a (dens φ) t) (sl b (dens φ) t)
      ((1 - (1 - (1 - a)) ^ 2) * Qp a b (dens φ) t / Gamma (2 - (1 - (1 - a)))) := by
  have H := adm hb hab hs p t
  have H' : Adm (1 - (1 - a)) b (Pp a b (dens φ) t) (Qp a b (dens φ) t) (sl a (dens φ) t) (sl b (dens φ) t)
      (Mt (dens φ) 1 t) := by rwa [show 1 - (1 - a) = a by ring]
  have P0 := H.P0
  have q0 := H.Q0
  have w0 := H.w0
  have wu := H.wu
  have u1 := H.u1
  have M0 := H.M0
  have M4 := H.M4
  have I1 : Qp a b (dens φ) t * (2 - sl a (dens φ) t - sl b (dens φ) t)
      ≤ Mt (dens φ) 1 t ^ (1 - a) * (1 - sl a (dens φ) t) := H.I1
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
  rcases le_total 0.012 (Pp a b (dens φ) t) with c | c
  · exact s15_low_direct n0 n1 hb bn b1 b2 H' h2 c P108 hM
  -- the price on the current visit
  obtain ⟨t₁, _, v⟩ := ps_visit hb hab hs p tt hP.ge h1
  have price : (if 1 - a ≤ 0.125 then si_LA (1 - a) (Qp a b (dens φ) t) else si_LB (1 - a) (Qp a b (dens φ) t))
      ≤ ps_Z a b (dens φ) t := by
    split_ifs with d
    · exact si_priceA hb hab hs p n0 d bn v
    · exact si_priceB hb hab hs p (le_of_lt (not_le.1 d)) n1 bn b1 v
  have entry : ∀ N e ql vmax : ℝ, 0.961 ≤ N → N ≤ 1.04 → Mt (dens φ) 1 t ^ (1 - a) ≤ N → 0 ≤ ql →
      ql ≤ Qp a b (dens φ) t →
      (1 - (1 - (1 - a)) ^ 2) * Qp a b (dens φ) t / Gamma (2 - (1 - (1 - a))) ≤ vmax → vmax ≤ 0.1 →
      1.17 ≤ e → e ≤ 1.59 →
      e ≤ 1.84 / N - 0.92 * 4.02 * 0.15 * (1 - ql / N) ^ 2 / (1 - vmax * (1 - ql / N)) →
      s15_num (1 - a) (Qp a b (dens φ) t) N e →
      s15_R (1 - a) b (Pp a b (dens φ) t) (Qp a b (dens φ) t) (sl a (dens φ) t) (sl b (dens φ) t)
        ((1 - (1 - (1 - a)) ^ 2) * Qp a b (dens φ) t / Gamma (2 - (1 - (1 - a)))) := by
    intro N e ql vmax N0 N1 MN l0 lq vm vm1 e0 e9 he num
    refine s15_low_entry (U := s15_L (1 - a) (Qp a b (dens φ) t)) n0 n1 hb bn b1 b2 H' h2 c N0 N1 MN l0 lq vm vm1
      e0 e9 he ?_ num
    refine price.trans (le_of_eq ?_)
    unfold ps_Z ps_Tq
    rfl
  obtain ⟨_, A1, _⟩ := ps_AB (n := 1 - a) (b := b) (q := Qp a b (dens φ) t) (P := Pp a b (dens φ) t)
    (by linarith) n1 hb bn q0.le P0.le
  have nq : (1 - a) * Qp a b (dens φ) t ≤ 0.15 * Qp a b (dens φ) t := mul_le_mul_of_nonneg_right n1 q0.le
  rcases le_or_gt (Qp a b (dens φ) t) 0.20 with c1 | c1
  · refine entry 1.04 1.17 0 0.061 (by norm_num) le_rfl ?_ le_rfl q0.le (by linarith) (by norm_num) le_rfl
      (by norm_num) (by norm_num) (s15_low_num1 n0 n1 q0 c1)
    rcases le_total (Mt (dens φ) 1 t) 1 with m | m
    · exact (rpow_le_one M0.le m (by linarith)).trans (by norm_num)
    have Ma : Mt (dens φ) 1 t ^ a ≤ Mt (dens φ) 1 t := by
      refine (rpow_le_rpow_of_exponent_le m (show a ≤ 1 by linarith)).trans ?_
      rw [rpow_one]
    have Mb : Mt (dens φ) 1 t ^ b ≤ 1.2 := by
      refine (rpow_le_rpow M0.le M4 hb.le).trans ?_
      refine (rpow_le_rpow_of_exponent_le (by norm_num) (show b ≤ (13:ℕ) / (100:ℕ) by push_cast; linarith)).trans ?_
      exact s15_rp_le (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have M2 := H.M2
    rw [max_eq_right m] at M2
    have frac : 0 ≤ 2 * (1 - sl a (dens φ) t) * (1 - sl b (dens φ) t)
        / (2 - sl a (dens φ) t - sl b (dens φ) t) :=
      div_nonneg (mul_nonneg (by linarith) (by linarith)) (by linarith)
    have t1 := mul_le_mul_of_nonneg_left Mb P0.le
    have t2 := mul_le_mul_of_nonneg_left Ma q0.le
    have M127 : Mt (dens φ) 1 t ≤ 1.268 := by
      have t3 := mul_le_mul_of_nonneg_left c1 M0.le
      linarith
    refine (rpow_le_rpow M0.le M127 (by linarith)).trans ?_
    refine (rpow_le_rpow_of_exponent_le (by norm_num) (show 1 - a ≤ (3:ℕ) / (20:ℕ) by push_cast; linarith)).trans ?_
    exact s15_rp_le (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  -- from `.20`: `w ≤ 1.28 P`, `M₁ ≤ 1` and LOWER-MEAN
  have w13 : sl b (dens φ) t ≤ 0.01536 := by
    have uq : sl a (dens φ) t / Qp a b (dens φ) t ≤ 5 := by rw [div_le_iff₀ q0]; linarith
    have u0 : 0 ≤ sl a (dens φ) t / Qp a b (dens φ) t := div_nonneg (by linarith) q0.le
    have e : b / a ≤ (13:ℕ) / (85:ℕ) := by
      rw [div_le_iff₀ (by linarith)]
      push_cast
      linarith
    have h5 : (sl a (dens φ) t / Qp a b (dens φ) t) ^ (b / a) ≤ 1.28 := by
      refine (rpow_le_rpow u0 uq (div_nonneg hb.le (by linarith))).trans ?_
      refine (rpow_le_rpow_of_exponent_le (by norm_num) e).trans ?_
      exact s15_rp_le (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have := H.wP.trans (mul_le_mul_of_nonneg_left h5 P0.le)
    linarith
  have M1 : Mt (dens φ) 1 t ≤ 1 :=
    s15_low_M1 (n := 1 - a) (by linarith) n1 c1.le wu u1 w0 (by linarith) M0 M4 I1 hM
  have far : ∀ N x : ℝ, 0.961 ≤ N → N ≤ 1 → 0 ≤ x → x ≤ 0.26 → x ≤ Qp a b (dens φ) t →
      1.01536 < N ^ 10 + 0.95392 * (x / (N - x)) → Mt (dens φ) 1 t ^ (1 - a) ≤ N := by
    intro N x N0 N1 x0 x1 xq num
    by_contra hc
    push Not at hc
    set μ := Mt (dens φ) 1 t ^ (1 - a) with hμ
    have μ1 : μ ≤ 1 := rpow_le_one M0.le M1 (by linarith)
    have p10 : μ ^ 10 ≤ Mt (dens φ) 1 t := by
      rw [hμ, ← rpow_natCast, ← rpow_mul M0.le]
      refine (rpow_le_rpow_of_exponent_ge M0 M1 (show (1:ℝ) ≤ (1 - a) * (10:ℕ) by push_cast; linarith)).trans ?_
      rw [rpow_one]
    have μx : 0 < μ - x := by linarith
    have l0 : 0 < 1 - sl b (dens φ) t := by linarith
    have R : x / (μ - x) ≤ (1 - sl a (dens φ) t) / (1 - sl b (dens φ) t) := by
      rw [div_le_div_iff₀ μx l0]
      have := mul_le_mul_of_nonneg_right xq (show 0 ≤ 2 - sl a (dens φ) t - sl b (dens φ) t by linarith)
      linarith
    have r0 : 0 ≤ x / (μ - x) := div_nonneg x0 μx.le
    have h2' : Mt (dens φ) 1 t ≤ 1.01536 - 0.95392 * (x / (μ - x)) := by
      have m1 := mul_le_mul_of_nonneg_left R (show 0 ≤ 1 - 3 * sl b (dens φ) t by linarith)
      have m2 := mul_le_mul_of_nonneg_right (show 0.95392 ≤ 1 - 3 * sl b (dens φ) t by linarith) r0
      linarith
    exact s15_low_mean (by linarith) hc.le μ1 x0 x1 p10 h2' num
  have vm : (1 - (1 - (1 - a)) ^ 2) * Qp a b (dens φ) t / Gamma (2 - (1 - (1 - a))) ≤ 0.085 := by linarith
  rcases le_total (Qp a b (dens φ) t) 0.24 with c2 | c2
  · exact entry 0.976 1.49 0.20 0.085 (by norm_num) (by norm_num)
      (far 0.976 0.20 (by norm_num) (by norm_num) (by norm_num) (by norm_num) c1.le (by norm_num))
      (by norm_num) c1.le vm (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (s15_low_num2 n0 n1 c1.le c2)
  rcases le_total (Qp a b (dens φ) t) 0.26 with c3 | c3
  · exact entry 0.966 1.56 0.24 0.085 (by norm_num) (by norm_num)
      (far 0.966 0.24 (by norm_num) (by norm_num) (by norm_num) (by norm_num) c2 (by norm_num))
      (by norm_num) c2 vm (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (s15_low_num3 n0 n1 c2 c3)
  · exact entry 0.961 1.59 0.26 0.085 (by norm_num) (by norm_num)
      (far 0.961 0.26 (by norm_num) (by norm_num) (by norm_num) le_rfl c3 (by norm_num))
      (by norm_num) c3 vm (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (s15_low_num4 n0 n1 c3 h2)

end Smol1
