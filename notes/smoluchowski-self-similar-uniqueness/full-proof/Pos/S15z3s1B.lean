import Pos.S15z3k

namespace Smol1
open Real

/-! FOUR-RISE, test row. -/

set_option maxHeartbeats 400000 in
/-- smaller side, row 1, band B -/
lemma s15_small1B {n b P q u w M L Tp lam h : ℝ} (l0' : 0.125 ≤ n) (r0' : n ≤ 0.15) (b0 : 0 < b) (bn : b < n)
    (b1 : b ≤ 0.13) (b2 : 0.13 < n → b ≤ 0.118) (H : Adm (1 - n) b P q u w M) (qx : 0.32 ≤ q) (qQ : q ≤ 0.37)
    (wr : w ≤ 1.22 * P) (PT : P ≤ 2.05 * n ^ 2)
    (hM : M ≤ 1 + w + (3 * w - 1) * ((1 - u) / (1 - w)))
    (price : n ^ 2 * (1 + lam * h) ≤ Tp * L) (Tp0 : 0 < Tp) (lh : 0 ≤ lam * h)
    (Lp : M ^ n < (0.932 - 0.49 * (q - 0.32)) → L ≤ P * (((0.932 - 0.49 * (q - 0.32)) - 2 * q - 0 * 0 * ((0.932 - 0.49 * (q - 0.32)) - q)) / ((0.932 - 0.49 * (q - 0.32)) - q)))
    (tK : Tp * 0.85 * (((0.932 - 0.49 * (q - 0.32)) - 2 * q - 0 * 0 * ((0.932 - 0.49 * (q - 0.32)) - q)) / ((0.932 - 0.49 * (q - 0.32)) - q)) ≤ 1)
    (num : Tp * q ^ 2 * ((0.932 - 0.49 * (q - 0.32)) - 2 * q - 0 * 0 * ((0.932 - 0.49 * (q - 0.32)) - q)) * ((0.932 - 0.49 * (q - 0.32)) - (1 - (1 - 0.55) ^ 2 / (0.125 + (1 - 1.22 * 2.05 * 0.15 ^ 2) * (0.32 / (0.932 - 0.32)) + 1.97 * 0.55 * 0.125 * 0.32)) * ((1 - 0.422 * 2.05 * n ^ 2) * (0.932 - 0.49 * (q - 0.32)) - q * (2.064 * (0.932 - 0.49 * (q - 0.32)) + (1 - 1.57 * n) * ((1 - 0) * ((0.932 - 0.49 * (q - 0.32)) - 2 * q) + 0.9934 * n * q * (0.932 - 0.49 * (q - 0.32))))))
      < (0.375 + (2 - 0.55 - 2 * 0.268 * (1 - 0.55) / (0.125 + (1 - 1.22 * 2.05 * 0.15 ^ 2) * (0.32 / (0.932 - 0.32)) + 1.97 * 0.55 * 0.125 * 0.32)) * (n * 0.32) + (1 - 0.268 ^ 2 / (0.125 + (1 - 1.22 * 2.05 * 0.15 ^ 2) * (0.32 / (0.932 - 0.32)) + 1.97 * 0.55 * 0.125 * 0.32)) * (0.85 * n ^ 2)) * ((1 - 0.422 * 2.05 * n ^ 2) * (0.932 - 0.49 * (q - 0.32)) - q * (2.064 * (0.932 - 0.49 * (q - 0.32)) + (1 - 1.57 * n) * ((1 - 0) * ((0.932 - 0.49 * (q - 0.32)) - 2 * q) + 0.9934 * n * q * (0.932 - 0.49 * (q - 0.32))))) * (1 + lam * h) * ((0.932 - 0.49 * (q - 0.32)) - q)) :
    s15_R n b P q u w (0.55 * ((1 - (1 - n) ^ 2) * q / Gamma (2 - (1 - n)))) := by
  have n0' : 0.10 ≤ n := le_trans (by norm_num) l0'
  have n1' : n ≤ 0.15 := r0'.trans (by norm_num)
  have np : 0 < n := by linarith only [n0']
  have P0 := H.P0
  have w0 := H.w0
  have wu := H.wu
  have u1 := H.u1
  have q0 : 0 < q := H.Q0
  have I1 : q * (2 - u - w) ≤ M ^ n * (1 - u) := by
    have := H.I1
    rwa [show 1 - (1 - n) = n by ring] at this
  obtain ⟨N, hN⟩ : ∃ N : ℝ, N = 0.932 - 0.49 * (q - 0.32) := ⟨_, rfl⟩
  rw [← hN] at Lp tK num
  obtain ⟨y, hy⟩ : ∃ y : ℝ, y = 0.32 / (0.932 - 0.32) := ⟨_, rfl⟩
  have y0 : 0 < y := by rw [hy]; norm_num
  have y1 : y < 1 := by rw [hy]; norm_num
  have Nl : 0.9 ≤ N := by linarith only [hN, qx, qQ]
  have NN : N ≤ 0.932 := by linarith only [hN, qx]
  have Nq : 0 < N - q := by linarith only [hN, qx, qQ]
  have N2 : 2 * q ≤ N := by linarith only [hN, qx, qQ]
  have Np : 0 < N := by linarith only [Nl]
  obtain ⟨M1, mu⟩ := s15_bMean (N := N) (N0 := 0.932) (sl := 0.49) (x := 0.32) (y := y) (T := 2.05) (ρ := 1.22)
    (l := 0.125) (r := 0.15) n0' n1' H (by norm_num) qx (qQ.trans (by norm_num)) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) wr PT hM (by norm_num) l0' r0' hy y0 y1 (by norm_num) (by norm_num) hN Nl
    (by
      rw [hy]
      have e : (0.125:ℝ) = ((1:ℕ):ℝ) / ((8:ℕ):ℝ) := by norm_num
      refine le_of_eq_of_le (congrArg (fun z : ℝ => ((1 - (0.32 / (0.932 - 0.32))) + (2.05 * (1 + (1 + 2 * 1.22) * (0.32 / (0.932 - 0.32)))) * 0.125 ^ 2) ^ z) e) ?_
      exact s15_rp_le (by norm_num) (by norm_num) (by norm_num) (by norm_num))
    (by
      rw [hy]
      have e : (0.15:ℝ) = ((3:ℕ):ℝ) / ((20:ℕ):ℝ) := by norm_num
      refine le_of_eq_of_le (congrArg (fun z : ℝ => ((1 - (0.32 / (0.932 - 0.32))) + (2.05 * (1 + (1 + 2 * 1.22) * (0.32 / (0.932 - 0.32)))) * 0.15 ^ 2) ^ z) e) ?_
      exact s15_rp_le (by norm_num) (by norm_num) (by norm_num) (by norm_num))
    (by
      have p := mul_nonneg (sub_nonneg.2 l0') (sub_nonneg.2 r0')
      have p' := mul_nonneg p np.le
      have n2 : n ^ 2 ≤ 0.15 ^ 2 := pow_le_pow_left₀ np.le r0' 2
      have l2 : 0.125 ^ 2 ≤ n ^ 2 := pow_le_pow_left₀ (by norm_num) l0' 2
      norm_num
      nlinarith only [l0', r0', p, p', n2, l2])
  obtain ⟨yq, IN, RI⟩ := s15_bR (sl := 0.49) (x := 0.32) (N0 := 0.932) (y := y) (by norm_num) qx u1 wu (by norm_num)
    hN Nq hy mu I1
  have Kp : 0 < N - 2 * q - 0 * 0 * (N - q) := by
    rw [hN]
    norm_num
    linarith only [qx, qQ]
  have Pt : 0.85 * n ^ 2 ≤ P := s15_bPt Kp Nq price (Lp mu) tK Tp0 lh
  have Ww : 0 ≤ w := le_trans (by norm_num) w0.le
  obtain ⟨A0, A1, _⟩ := ps_AB (n := n) (b := b) (q := q) (P := P) (by linarith only [n0']) n1' b0 bn q0.le P0.le
  obtain ⟨A, hA⟩ : ∃ A : ℝ, A = (1 - (1 - n) ^ 2) * q / Gamma (2 - (1 - n)) := ⟨_, rfl⟩
  have A0' : 1.97 * n * q ≤ A := by rw [hA]; exact A0
  have A1' : A ≤ 2.01 * n * q := by rw [hA]; exact A1
  have nql : 0.125 * 0.32 ≤ n * q := mul_le_mul l0' qx (by norm_num) np.le
  have nqr : n * q ≤ 0.15 * 0.37 := mul_le_mul r0' qQ q0.le (by norm_num)
  have hlA : 1.97 * (0.125 * 0.32) ≤ A := by linarith only [A0', nql]
  have A2 : A ≤ 2.01 * (n * q) := by linarith only [A1']
  have v0 : 0 ≤ 0.55 * A := mul_nonneg (by norm_num) (le_trans (by norm_num) hlA)
  have vm : 0.55 * A ≤ 0.55 * (2.01 * (n * q)) := mul_le_mul_of_nonneg_left A2 (by norm_num)
  have vmV : 0.55 * (2.01 * (n * q)) ≤ (0.55 * (2.01 * (0.15 * 0.37))) :=
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left nqr (by norm_num)) (by norm_num)
  obtain ⟨G, hG⟩ : ∃ G : ℝ, G = (0.125 + (1 - 1.22 * 2.05 * 0.15 ^ 2) * (0.32 / (0.932 - 0.32)) + 1.97 * 0.55 * 0.125 * 0.32) := ⟨_, rfl⟩
  have GJ : G ≤ n + (1 - u) + 0.55 * A := by
    refine s15_bGJ (l := 0.125) (x := 0.32) (y := y) (Wm := 1.22 * 2.05 * 0.15 ^ 2) l0' ?_ (by norm_num) y0.le
      (yq.trans RI) (by norm_num) hlA (le_of_eq (by rw [hG, hy]))
    have := mul_le_mul_of_nonneg_left
      (PT.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ np.le r0' 2) (by norm_num)))
      (show (0:ℝ) ≤ 1.22 by norm_num)
    linarith only [wr, this]
  obtain ⟨z0, zm, kq, hz⟩ := s15_bhz (N := N) (N0 := 0.932) (W := 0) (x := 0.32) (v := 0.55 * A)
    (vm := 0.55 * (2.01 * (n * q))) (V := (0.55 * (2.01 * (0.15 * 0.37)))) (B := 0.9934 / (0.55 * 2.01)) (y2 := 2 * (1 - 0.32 / 0.932))
    (y := y) (E := 0.9934 * n * q) q0 u1 wu (by norm_num) (by norm_num) Ww N2 Np NN qx Nq IN yq v0 vm vmV (by norm_num)
    rfl (by norm_num) (by norm_num) (by norm_num) (le_of_eq (by ring)) y0
  have vm0 : 0.55 * A ≤ (0.55 * (2.01 * (0.15 * 0.37))) := vm.trans vmV
  have kK : u - w + 0.55 * A ≤ 0.54 := by
    refine s15_bkv (q := q) (N := N) (vq := 0.55 * (2.01 * (0.15 * q))) w0.le wu u1 Nq RI
      (by linarith only [hN, qx, qQ]) ?_ ?_
    · rw [le_div_iff₀ Nq, hN]
      nlinarith only [qx, qQ, sq_nonneg (q - 0.32)]
    · exact vm.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right r0' q0.le)
        (by norm_num)) (by norm_num))
  obtain ⟨F, hF⟩ : ∃ F : ℝ, F = 1 - 0.422 * 2.05 * n ^ 2
      - q * (2.064 + (1 - 1.57 * n) * ((1 - 0) * (1 - 2 * q / N) + 0.9934 * n * q)) := ⟨_, rfl⟩
  have FD : F ≤ 1 - q * Kj (1 - n) (u - w + 0.55 * A) - P * Kj b (0.55 * A - (1 - n - b)) :=
    s15_bFD (H := 2.064) (D := 1.57) (K := 0.54) (β := 0.422) (T := 2.05)
      (z := (1 - 0) * (1 - 2 * q / N)) (E := 0.9934 * n * q)
      (s15_K0B l0' n1') (by linarith only [n0']) n1' b0 bn b1 q0.le P0.le v0 (le_trans vm0 (by norm_num))
      (by linarith only [wu]) kK (by norm_num) (by norm_num [s15_c10]) (by norm_num) (by norm_num) hz (Or.inr ⟨l0', rfl⟩) PT
      (by norm_num) hF
  have F0 : 0 < F :=
    s15_bF0 (T := 2.05) (r := 0.15) (l := 0.125) (Q := 0.37) (β := 0.422) (H := 2.064) (D := 1.57)
      (z := (1 - 0) * (1 - 2 * q / N)) (zm := 1 - 2 * 0.32 / 0.932) (E := 0.9934 * n * q)
      (Em := 0.9934 * (0.15 * 0.37)) q0.le qQ np.le l0' r0' (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) z0 zm (mul_nonneg (mul_nonneg (by norm_num) np.le) q0.le)
      (by
        have := mul_le_mul_of_nonneg_left nqr (show (0:ℝ) ≤ 0.9934 by norm_num)
        linarith only [this])
      (by norm_num) hF
  have eF : F * N = (1 - 0.422 * 2.05 * n ^ 2) * N - q * (2.064 * N + (1 - 1.57 * n) * ((1 - 0) * (N - 2 * q) + 0.9934 * n * q * N)) := by
    have e : 2 * q / N * N = 2 * q := div_mul_cancel₀ _ Np.ne'
    rw [hF]
    linear_combination (q * (1 - 1.57 * n) * (1 - 0)) * e
  obtain ⟨c1, hc1⟩ : ∃ c : ℝ, c = 2 - 0.55 - 2 * 0.268 * (1 - 0.55) / G := ⟨_, rfl⟩
  obtain ⟨c2, hc2⟩ : ∃ c : ℝ, c = 1 - 0.268 ^ 2 / G := ⟨_, rfl⟩
  have c1p : 0 ≤ c1 := by rw [hc1, hG]; norm_num
  have c2p : 0 ≤ c2 := by rw [hc2, hG]; norm_num
  have G0 : 0 < G := by rw [hG]; norm_num
  have hα := s15_alpha (P := P) (q := q) (α := 0.375) (c1 := c1) (c2 := c2) n0' n1' b0 bn b1 b2 (Or.inr ⟨l0', rfl⟩) c1p c2p q0.le P0.le
  obtain ⟨J, hJ⟩ : ∃ J : ℝ, J = 0.375 + c1 * (n * 0.32) + c2 * (0.85 * n ^ 2) := ⟨_, rfl⟩
  have J0 : 0 ≤ J := by
    rw [hJ]
    exact add_nonneg (add_nonneg (by norm_num) (mul_nonneg c1p (mul_nonneg np.le (by norm_num))))
      (mul_nonneg c2p (mul_nonneg (by norm_num) (sq_nonneg n)))
  have Jle : P ≥ 0.85 * n ^ 2 → J ≤ 0.375 + c1 * (n * q) + c2 * P := fun c => by
    rw [hJ]
    exact add_le_add (add_le_add le_rfl (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left qx np.le) c1p))
      (mul_le_mul_of_nonneg_left c c2p)
  have num' : Tp * q ^ 2 * (N - 2 * q - 0 * 0 * (N - q)) * (N - (1 - (1 - 0.55) ^ 2 / G) * (F * N))
      < J * (F * N) * (1 + lam * h) * (N - q) := by
    rw [eF, hJ, hc1, hc2, hG]
    exact num
  subst hc1 hc2 hA
  exact s15_small (σ := 0.55) (G := G) (ε := 0.268) (α := 0.375) (F := F) (J := J) (N := N)
    (Wk := 0) (δ := 0) (Tp := Tp) (t := 0.85) (L := L) (lam := lam) (h := h)
    n0' n1' b0 bn b1 q0 P0 u1 (by norm_num) (by norm_num) (by norm_num)
    (by rcases le_or_gt n 0.13 with c | c <;> [linarith only [c, b1, r0']; linarith only [b2 c, r0']])
    G0 GJ F0 FD c1p c2p hα J0 Jle Np Nq Kp (Lp mu) price Tp0 lh (by norm_num) tK num'

end Smol1
