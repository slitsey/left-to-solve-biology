import Pos.S15z3k

namespace Smol1
open Real

/-! FOUR-RISE, row 2, both sides and both bands. -/

set_option maxHeartbeats 400000 in
/-- smaller side, row 2, band A -/
lemma s15_small2A {n b P q u w M L Tp lam h : ℝ} (l0' : 0.1 ≤ n) (r0' : n ≤ 0.125) (b0 : 0 < b) (bn : b < n)
    (b1 : b ≤ 0.13) (b2 : 0.13 < n → b ≤ 0.118) (H : Adm (1 - n) b P q u w M) (qx : 0.37 ≤ q) (qQ : q ≤ 0.395)
    (wr : w ≤ 1.05 * P) (PT : P ≤ 3.12 * n ^ 2)
    (hM : M ≤ 1 + w + (3 * w - 1) * ((1 - u) / (1 - w)))
    (price : n ^ 2 * (1 + lam * h) ≤ Tp * L) (Tp0 : 0 < Tp) (lh : 0 ≤ lam * h)
    (Lp : M ^ n < (0.922 - 0 * (q - 0.37)) → L ≤ P * (((0.922 - 0 * (q - 0.37)) - 2 * q - 0.1 * 0.012 * ((0.922 - 0 * (q - 0.37)) - q)) / ((0.922 - 0 * (q - 0.37)) - q)))
    (tK : Tp * 2 * (((0.922 - 0 * (q - 0.37)) - 2 * q - 0.1 * 0.012 * ((0.922 - 0 * (q - 0.37)) - q)) / ((0.922 - 0 * (q - 0.37)) - q)) ≤ 1)
    (num : Tp * q ^ 2 * ((0.922 - 0 * (q - 0.37)) - 2 * q - 0.1 * 0.012 * ((0.922 - 0 * (q - 0.37)) - q)) * ((0.922 - 0 * (q - 0.37)) - (1 - (1 - 0) ^ 2 / (0.1 + (1 - 1.05 * 3.12 * 0.125 ^ 2) * (0.37 / (0.922 - 0.37)) + 1.97 * 0 * 0.1 * 0.37)) * ((1 - 0.406 * 3.12 * n ^ 2) * (0.922 - 0 * (q - 0.37)) - q * (2.066 * (0.922 - 0 * (q - 0.37)) + (1 - 1.74 * n) * ((1 - 0.012) * ((0.922 - 0 * (q - 0.37)) - 2 * q) + 0 * n * q * (0.922 - 0 * (q - 0.37))))))
      < (0.385 + (2 - 0 - 2 * 0.25 * (1 - 0) / (0.1 + (1 - 1.05 * 3.12 * 0.125 ^ 2) * (0.37 / (0.922 - 0.37)) + 1.97 * 0 * 0.1 * 0.37)) * (n * 0.37) + (1 - 0.25 ^ 2 / (0.1 + (1 - 1.05 * 3.12 * 0.125 ^ 2) * (0.37 / (0.922 - 0.37)) + 1.97 * 0 * 0.1 * 0.37)) * (2 * n ^ 2)) * ((1 - 0.406 * 3.12 * n ^ 2) * (0.922 - 0 * (q - 0.37)) - q * (2.066 * (0.922 - 0 * (q - 0.37)) + (1 - 1.74 * n) * ((1 - 0.012) * ((0.922 - 0 * (q - 0.37)) - 2 * q) + 0 * n * q * (0.922 - 0 * (q - 0.37))))) * (1 + lam * h) * ((0.922 - 0 * (q - 0.37)) - q)) :
    s15_R n b P q u w (0 * ((1 - (1 - n) ^ 2) * q / Gamma (2 - (1 - n)))) := by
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
  obtain ⟨N, hN⟩ : ∃ N : ℝ, N = 0.922 - 0 * (q - 0.37) := ⟨_, rfl⟩
  rw [← hN] at Lp tK num
  obtain ⟨y, hy⟩ : ∃ y : ℝ, y = 0.37 / (0.922 - 0.37) := ⟨_, rfl⟩
  have y0 : 0 < y := by rw [hy]; norm_num
  have y1 : y < 1 := by rw [hy]; norm_num
  have Nl : 0.9 ≤ N := by linarith only [hN, qx, qQ]
  have NN : N ≤ 0.922 := by linarith only [hN, qx]
  have Nq : 0 < N - q := by linarith only [hN, qx, qQ]
  have N2 : 2 * q ≤ N := by linarith only [hN, qx, qQ]
  have Np : 0 < N := by linarith only [Nl]
  obtain ⟨M1, mu⟩ := s15_bMean (N := N) (N0 := 0.922) (sl := 0) (x := 0.37) (y := y) (T := 3.12) (ρ := 1.05)
    (l := 0.1) (r := 0.125) n0' n1' H (by norm_num) qx (qQ.trans (by norm_num)) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) wr PT hM (by norm_num) l0' r0' hy y0 y1 (by norm_num) (by norm_num) hN Nl
    (by
      rw [hy]
      have e : (0.1:ℝ) = ((1:ℕ):ℝ) / ((10:ℕ):ℝ) := by norm_num
      refine le_of_eq_of_le (congrArg (fun z : ℝ => ((1 - (0.37 / (0.922 - 0.37))) + (3.12 * (1 + (1 + 2 * 1.05) * (0.37 / (0.922 - 0.37)))) * 0.1 ^ 2) ^ z) e) ?_
      exact s15_rp_le (by norm_num) (by norm_num) (by norm_num) (by norm_num))
    (by
      rw [hy]
      have e : (0.125:ℝ) = ((1:ℕ):ℝ) / ((8:ℕ):ℝ) := by norm_num
      refine le_of_eq_of_le (congrArg (fun z : ℝ => ((1 - (0.37 / (0.922 - 0.37))) + (3.12 * (1 + (1 + 2 * 1.05) * (0.37 / (0.922 - 0.37)))) * 0.125 ^ 2) ^ z) e) ?_
      exact s15_rp_le (by norm_num) (by norm_num) (by norm_num) (by norm_num))
    (by
      have p := mul_nonneg (sub_nonneg.2 l0') (sub_nonneg.2 r0')
      have p' := mul_nonneg p np.le
      have n2 : n ^ 2 ≤ 0.125 ^ 2 := pow_le_pow_left₀ np.le r0' 2
      have l2 : 0.1 ^ 2 ≤ n ^ 2 := pow_le_pow_left₀ (by norm_num) l0' 2
      norm_num
      nlinarith only [l0', r0', p, p', n2, l2])
  obtain ⟨yq, IN, RI⟩ := s15_bR (sl := 0) (x := 0.37) (N0 := 0.922) (y := y) (by norm_num) qx u1 wu (by norm_num)
    hN Nq hy mu I1
  have Kp : 0 < N - 2 * q - 0.1 * 0.012 * (N - q) := by
    rw [hN]
    norm_num
    linarith only [qx, qQ]
  have Pt : 2 * n ^ 2 ≤ P := s15_bPt Kp Nq price (Lp mu) tK Tp0 lh
  have Ww : 0.012 ≤ w := by
    have Pl : 2 * 0.1 ^ 2 ≤ P :=
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by norm_num) l0' 2) (by norm_num)).trans Pt
    have := s15_wW (c := 0.04) (ω := 0.6) P0 b0 b1 H.Pw (by norm_num) (by linarith only [Pl]) (by norm_num)
      (s15_le_rp (by norm_num) (by norm_num) (by norm_num) (by norm_num))
    linarith only [this, Pl]
  obtain ⟨A0, A1, _⟩ := ps_AB (n := n) (b := b) (q := q) (P := P) (by linarith only [n0']) n1' b0 bn q0.le P0.le
  obtain ⟨A, hA⟩ : ∃ A : ℝ, A = (1 - (1 - n) ^ 2) * q / Gamma (2 - (1 - n)) := ⟨_, rfl⟩
  have A0' : 1.97 * n * q ≤ A := by rw [hA]; exact A0
  have A1' : A ≤ 2.01 * n * q := by rw [hA]; exact A1
  have nql : 0.1 * 0.37 ≤ n * q := mul_le_mul l0' qx (by norm_num) np.le
  have nqr : n * q ≤ 0.125 * 0.395 := mul_le_mul r0' qQ q0.le (by norm_num)
  have hlA : 1.97 * (0.1 * 0.37) ≤ A := by linarith only [A0', nql]
  have A2 : A ≤ 2.01 * (n * q) := by linarith only [A1']
  have v0 : 0 ≤ 0 * A := mul_nonneg (by norm_num) (le_trans (by norm_num) hlA)
  have vm : 0 * A ≤ 0 * (2.01 * (n * q)) := mul_le_mul_of_nonneg_left A2 (by norm_num)
  have vmV : 0 * (2.01 * (n * q)) ≤ (0 * (2.01 * (0.125 * 0.395))) :=
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left nqr (by norm_num)) (by norm_num)
  obtain ⟨G, hG⟩ : ∃ G : ℝ, G = (0.1 + (1 - 1.05 * 3.12 * 0.125 ^ 2) * (0.37 / (0.922 - 0.37)) + 1.97 * 0 * 0.1 * 0.37) := ⟨_, rfl⟩
  have GJ : G ≤ n + (1 - u) + 0 * A := by
    refine s15_bGJ (l := 0.1) (x := 0.37) (y := y) (Wm := 1.05 * 3.12 * 0.125 ^ 2) l0' ?_ (by norm_num) y0.le
      (yq.trans RI) (by norm_num) hlA (le_of_eq (by rw [hG, hy]))
    have := mul_le_mul_of_nonneg_left
      (PT.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ np.le r0' 2) (by norm_num)))
      (show (0:ℝ) ≤ 1.05 by norm_num)
    linarith only [wr, this]
  obtain ⟨z0, zm, kq, hz⟩ := s15_bhz (N := N) (N0 := 0.922) (W := 0.012) (x := 0.37) (v := 0 * A)
    (vm := 0) (V := 0) (B := (2 * (1 - 0.37 / 0.922)) ^ 2 / 2) (y2 := 2 * (1 - 0.37 / 0.922))
    (y := y) (E := 0 * n * q) q0 u1 wu (by norm_num) (by norm_num) Ww N2 Np NN qx Nq IN yq v0 (le_of_eq (by ring))
    le_rfl (by norm_num) rfl (by norm_num) (le_of_eq (by ring)) (by positivity) (le_of_eq (by ring)) y0
  have vm0 : 0 * A ≤ (0 * (2.01 * (0.125 * 0.395))) := vm.trans vmV
  have kK : u - w + 0 * A ≤ 0.4 := by
    have h : 1 - y + (0 * (2.01 * (0.125 * 0.395))) ≤ 0.4 := by rw [hy]; norm_num
    linarith only [h, kq, vm0]
  obtain ⟨F, hF⟩ : ∃ F : ℝ, F = 1 - 0.406 * 3.12 * n ^ 2
      - q * (2.066 + (1 - 1.74 * n) * ((1 - 0.012) * (1 - 2 * q / N) + 0 * n * q)) := ⟨_, rfl⟩
  have FD : F ≤ 1 - q * Kj (1 - n) (u - w + 0 * A) - P * Kj b (0 * A - (1 - n - b)) :=
    s15_bFD (H := 2.066) (D := 1.74) (K := 0.4) (β := 0.406) (T := 3.12)
      (z := (1 - 0.012) * (1 - 2 * q / N)) (E := 0 * n * q)
      (ps_GK0 (by linarith only [n0'] : 0.06 ≤ n) n1').2 (by linarith only [n0']) n1' b0 bn b1 q0.le P0.le v0 (le_trans vm0 (by norm_num))
      (by linarith only [wu]) kK (by norm_num) (by norm_num [s15_c10]) (by norm_num) (by norm_num) hz (Or.inl ⟨r0', rfl⟩) PT
      (by norm_num) hF
  have F0 : 0 < F :=
    s15_bF0 (T := 3.12) (r := 0.125) (l := 0.1) (Q := 0.395) (β := 0.406) (H := 2.066) (D := 1.74)
      (z := (1 - 0.012) * (1 - 2 * q / N)) (zm := 1 - 2 * 0.37 / 0.922) (E := 0 * n * q)
      (Em := 0 * (0.125 * 0.395)) q0.le qQ np.le l0' r0' (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) z0 zm (mul_nonneg (mul_nonneg (by norm_num) np.le) q0.le)
      (by
        have := mul_le_mul_of_nonneg_left nqr (show (0:ℝ) ≤ 0 by norm_num)
        linarith only [this])
      (by norm_num) hF
  have eF : F * N = (1 - 0.406 * 3.12 * n ^ 2) * N - q * (2.066 * N + (1 - 1.74 * n) * ((1 - 0.012) * (N - 2 * q) + 0 * n * q * N)) := by
    have e : 2 * q / N * N = 2 * q := div_mul_cancel₀ _ Np.ne'
    rw [hF]
    linear_combination (q * (1 - 1.74 * n) * (1 - 0.012)) * e
  obtain ⟨c1, hc1⟩ : ∃ c : ℝ, c = 2 - 0 - 2 * 0.25 * (1 - 0) / G := ⟨_, rfl⟩
  obtain ⟨c2, hc2⟩ : ∃ c : ℝ, c = 1 - 0.25 ^ 2 / G := ⟨_, rfl⟩
  have c1p : 0 ≤ c1 := by rw [hc1, hG]; norm_num
  have c2p : 0 ≤ c2 := by rw [hc2, hG]; norm_num
  have G0 : 0 < G := by rw [hG]; norm_num
  have hα := s15_alpha (P := P) (q := q) (α := 0.385) (c1 := c1) (c2 := c2) n0' n1' b0 bn b1 b2 (Or.inl ⟨r0', rfl⟩) c1p c2p q0.le P0.le
  obtain ⟨J, hJ⟩ : ∃ J : ℝ, J = 0.385 + c1 * (n * 0.37) + c2 * (2 * n ^ 2) := ⟨_, rfl⟩
  have J0 : 0 ≤ J := by
    rw [hJ]
    exact add_nonneg (add_nonneg (by norm_num) (mul_nonneg c1p (mul_nonneg np.le (by norm_num))))
      (mul_nonneg c2p (mul_nonneg (by norm_num) (sq_nonneg n)))
  have Jle : P ≥ 2 * n ^ 2 → J ≤ 0.385 + c1 * (n * q) + c2 * P := fun c => by
    rw [hJ]
    exact add_le_add (add_le_add le_rfl (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left qx np.le) c1p))
      (mul_le_mul_of_nonneg_left c c2p)
  have num' : Tp * q ^ 2 * (N - 2 * q - 0.1 * 0.012 * (N - q)) * (N - (1 - (1 - 0) ^ 2 / G) * (F * N))
      < J * (F * N) * (1 + lam * h) * (N - q) := by
    rw [eF, hJ, hc1, hc2, hG]
    exact num
  subst hc1 hc2 hA
  exact s15_small (σ := 0) (G := G) (ε := 0.25) (α := 0.385) (F := F) (J := J) (N := N)
    (Wk := 0.012) (δ := 0.1) (Tp := Tp) (t := 2) (L := L) (lam := lam) (h := h)
    n0' n1' b0 bn b1 q0 P0 u1 (by norm_num) (by norm_num) (by norm_num)
    (by linarith only [bn, r0'])
    G0 GJ F0 FD c1p c2p hα J0 Jle Np Nq Kp (Lp mu) price Tp0 lh (by norm_num) tK num'

set_option maxHeartbeats 400000 in
/-- direct side, row 2, band A -/
lemma s15_dir2A {n b P q u w M : ℝ} (l0' : 0.1 ≤ n) (r0' : n ≤ 0.125) (b0 : 0 < b) (bn : b < n)
    (b1 : b ≤ 0.13) (b2 : 0.13 < n → b ≤ 0.118) (H : Adm (1 - n) b P q u w M) (qx : 0.37 ≤ q) (qQ : q ≤ 0.395)
    (wr : w ≤ 1.05 * P) (PT : 3.12 * n ^ 2 ≤ P) (Pp : P ≤ 0.72 * n)
    (hM : M ≤ 1 + w + (3 * w - 1) * ((1 - u) / (1 - w))) :
    s15_R n b P q u w (0 * ((1 - (1 - n) ^ 2) * q / Gamma (2 - (1 - n)))) := by
  have n0' : 0.10 ≤ n := le_trans (by norm_num) l0'
  have n1' : n ≤ 0.15 := r0'.trans (by norm_num)
  have np : 0 < n := by linarith only [n0']
  have P0 := H.P0
  have w0 := H.w0
  have wu := H.wu
  have u1 := H.u1
  have q0 : 0 < q := H.Q0
  have Pp1 : P ≤ 0.09 := by linarith only [Pp, r0']
  have Pl : 3.12 * 0.1 ^ 2 ≤ P :=
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by norm_num) l0' 2) (by norm_num)).trans PT
  obtain ⟨Ns, hNs⟩ : ∃ Ns : ℝ, Ns = 0.37 + 0.37 / 0.63 := ⟨_, rfl⟩
  obtain ⟨M1, Rsq, Mm, cP⟩ := s15_bdMean (x := 0.37) (ρ := 1.05) (p := 0.09) (Rs := 0.63) (Ns := Ns)
    (e := ((10:ℕ):ℝ)) n0' n1' H (by norm_num) (by norm_num) qx (by norm_num) (by norm_num) (by norm_num) Pp1 wr hM
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by push_cast; linarith only [l0']) (by norm_num) hNs
    (by rw [hNs]; norm_num) (by rw [rpow_natCast, hNs]; norm_num)
  have I1 : q * (2 - u - w) ≤ M ^ n * (1 - u) := by
    have := H.I1
    rwa [show 1 - (1 - n) = n by ring] at this
  obtain ⟨Nv, hNv⟩ : ∃ Nv : ℝ, Nv = (0.93561 * (1 + 0.1 * ((1 + P - (1 - (1 + 2 * 1.05) * P) * 0.63) / 0.51395875 - 1))) := ⟨_, rfl⟩
  have Nμ : M ^ n ≤ Nv :=
    s15_bdtan (mP := (1 + P - (1 - (1 + 2 * 1.05) * P) * 0.63)) (m0 := 0.51395875) (u0 := 0.93561) (l := 0.1) H.M0 M1 (by norm_num) (by norm_num) l0' Mm
      (by norm_num)
      (by
        have e : (0.1:ℝ) = ((1:ℕ):ℝ) / ((10:ℕ):ℝ) := by norm_num
        refine le_of_eq_of_le (congrArg (fun z : ℝ => (0.51395875:ℝ) ^ z) e) ?_
        exact s15_rp_le (by norm_num) (by norm_num) (by norm_num) (by norm_num))
      hNv
  have Nl : 0.9 ≤ Nv := by
    rw [hNv]
    norm_num
    linarith only [P0, Pl, Pp1]
  have N2 : 2 * 0.395 ≤ Nv := by
    rw [hNv]
    norm_num
    linarith only [P0, Pl, Pp1]
  have Np : 0 < Nv := by linarith only [Nl]
  have Ww : 0.01872 ≤ w := by
    have := s15_wW (c := 2 * 3.12 * 0.1 ^ 2) (ω := 0.6) P0 b0 b1 H.Pw (by norm_num) (by linarith only [Pl])
      (by norm_num) (s15_le_rp (by norm_num) (by norm_num) (by norm_num) (by norm_num))
    linarith only [this, Pl]
  have IN : q * (2 - u - w) ≤ Nv * (1 - u) := I1.trans (mul_le_mul_of_nonneg_right Nμ (by linarith only [u1]))
  obtain ⟨A0, A1, _⟩ := ps_AB (n := n) (b := b) (q := q) (P := P) (by linarith only [n0']) n1' b0 bn q0.le P0.le
  obtain ⟨A, hA⟩ : ∃ A : ℝ, A = (1 - (1 - n) ^ 2) * q / Gamma (2 - (1 - n)) := ⟨_, rfl⟩
  have A0' : 1.97 * n * q ≤ A := by rw [hA]; exact A0
  have A1' : A ≤ 2.01 * n * q := by rw [hA]; exact A1
  have nql : 0.1 * 0.37 ≤ n * q := mul_le_mul l0' qx (by norm_num) np.le
  have nqr : n * q ≤ 0.125 * 0.395 := mul_le_mul r0' qQ q0.le (by norm_num)
  have hlA : 1.97 * (0.1 * 0.37) ≤ A := by linarith only [A0', nql]
  have v0 : 0 ≤ 0 * A := mul_nonneg (by norm_num) (le_trans (by norm_num) hlA)
  have vV : 0 * A ≤ 0 :=
    (mul_le_mul_of_nonneg_left (show A ≤ 2.01 * (0.125 * 0.395) by linarith only [A1', nqr]) (by norm_num)).trans
      (by norm_num)
  obtain ⟨kq, hz, g0⟩ := s15_bdz (N := Nv) (W := 0.01872) (Rs := 0.63) (v := 0 * A) (V := 0) q0 u1 wu w0.le
    (by norm_num) (by norm_num) Ww (by linarith only [N2, qQ]) Np IN Rsq (by norm_num) (by norm_num) v0 vV (by norm_num)
  obtain ⟨G, hG⟩ : ∃ G : ℝ, G = (0.1 + (1 - 1.05 * 0.09) * 0.63 + 1.97 * 0 * 0.1 * 0.37) := ⟨_, rfl⟩
  have GJ : G ≤ n + (1 - u) + 0 * A :=
    s15_bGJ (l := 0.1) (x := 0.37) (y := 0.63) (Wm := 1.05 * 0.09) l0'
      (wr.trans (mul_le_mul_of_nonneg_left Pp1 (by norm_num))) (by norm_num) (by norm_num) Rsq (by norm_num) hlA
      (le_of_eq (by rw [hG]))
  have FD : 0.11429 - 0.562 * (P - 0.04875) ≤ 1 - q * Kj (1 - n) (u - w + 0 * A) - P * Kj b (0 * A - (1 - n - b)) := by
    refine s15_bdFD (H := 2.066) (Dd := 1.74) (K := 0.4) (β := 0.406) (E := 0.826) (V := 0)
      (W := 0.01872) (N := Nv) (Q := 0.395)
      (ps_GK0 (by linarith only [n0'] : 0.06 ≤ n) n1').2 (by linarith only [n0']) n1' b0 bn b1 q0.le P0.le v0 (le_trans vV (by norm_num)) (by linarith only [wu])
      (by linarith only [kq, vV]) (by norm_num) (by norm_num [s15_c10]) (by norm_num) (by norm_num) hz (Or.inl ⟨r0', rfl⟩)
      (by linarith only [l0']) qQ (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) Nl N2 g0 ?_
    have e : ((1 - 0.01872) * (1 - 2 * 0.395 / Nv)) = (1 - 0.01872) * (Nv - 2 * 0.395) / Nv := by
      rw [mul_div_assoc (1 - 0.01872), sub_div, div_self Np.ne']
    rw [e]
    have a1 : (1 - 0.01872) * (Nv - 2 * 0.395) ≤ Nv := by
      have := mul_le_of_le_one_left (show 0 ≤ Nv - 2 * 0.395 by linarith only [N2]) (show (1:ℝ) - 0.01872 ≤ 1 by norm_num)
      linarith only [this]
    refine s15_gF Np ?_ ?_
    · have t1 := mul_le_mul_of_nonneg_right
        (show (Nv + (1 - 0.01872) * (Nv - 2 * 0.395)) / 2 ≤ Nv by linarith only [a1]) (show (0:ℝ) ≤ 0 by norm_num)
      have t2 := mul_lt_mul_of_pos_left (show (0:ℝ) < 1 by norm_num) Np
      linarith only [t1, t2]
    · have p := mul_nonneg (sub_nonneg.2 Pl) (sub_nonneg.2 Pp1)
      have p' := sq_nonneg (P - 0.04875)
      rw [hNv]
      norm_num
      nlinarith only [p, p', Pl, Pp1]
  obtain ⟨c1, hc1⟩ : ∃ c : ℝ, c = 2 - 0 - 2 * 0.25 * (1 - 0) / G := ⟨_, rfl⟩
  obtain ⟨c2, hc2⟩ : ∃ c : ℝ, c = 1 - 0.25 ^ 2 / G := ⟨_, rfl⟩
  have c1p : 0 ≤ c1 := by rw [hc1, hG]; norm_num
  have c2p : 0 ≤ c2 := by rw [hc2, hG]; norm_num
  have G0 : 0 < G := by rw [hG]; norm_num
  have hα := s15_alpha (P := P) (q := q) (α := 0.385) (c1 := c1) (c2 := c2) n0' n1' b0 bn b1 b2 (Or.inl ⟨r0', rfl⟩) c1p c2p q0.le P0.le
  subst hc1 hc2 hA
  refine s15_direct (σ := 0) (G := G) (ε := 0.25) (α := 0.385) (F0 := 0.11429) (D := 0.562)
    (T := 3.12) (l := 0.1) (r := 0.125) (P0 := 0.04875) (p1 := 0.09) (Q := 0.395)
    n0' n1' b0 bn b1 q0 qQ u1 (by norm_num) (by norm_num) (by norm_num)
    (by linarith only [bn, r0'])
    G0 GJ FD c1p c2p hα (by norm_num) (by norm_num) (by norm_num) l0' r0' PT Pp1 (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) ?_ ?_
  · intro ν h1 h2
    have p := mul_nonneg (sub_nonneg.2 h1) (sub_nonneg.2 h2)
    have ν0 : 0 ≤ ν := le_trans (by norm_num) h1
    have p' := mul_nonneg p ν0
    have p'' := sq_nonneg (ν - 0.125)
    rw [hG]
    norm_num
    nlinarith only [h1, h2, p, p', p'', ν0]
  · rw [hG]
    norm_num

set_option maxHeartbeats 400000 in
/-- smaller side, row 2, band B -/
lemma s15_small2B {n b P q u w M L Tp lam h : ℝ} (l0' : 0.125 ≤ n) (r0' : n ≤ 0.15) (b0 : 0 < b) (bn : b < n)
    (b1 : b ≤ 0.13) (b2 : 0.13 < n → b ≤ 0.118) (H : Adm (1 - n) b P q u w M) (qx : 0.37 ≤ q) (qQ : q ≤ 0.395)
    (wr : w ≤ 1.05 * P) (PT : P ≤ 3.12 * n ^ 2)
    (hM : M ≤ 1 + w + (3 * w - 1) * ((1 - u) / (1 - w)))
    (price : n ^ 2 * (1 + lam * h) ≤ Tp * L) (Tp0 : 0 < Tp) (lh : 0 ≤ lam * h)
    (Lp : M ^ n < (0.911 - 0 * (q - 0.37)) → L ≤ P * (((0.911 - 0 * (q - 0.37)) - 2 * q - 0.1 * 0.01875 * ((0.911 - 0 * (q - 0.37)) - q)) / ((0.911 - 0 * (q - 0.37)) - q)))
    (tK : Tp * 2 * (((0.911 - 0 * (q - 0.37)) - 2 * q - 0.1 * 0.01875 * ((0.911 - 0 * (q - 0.37)) - q)) / ((0.911 - 0 * (q - 0.37)) - q)) ≤ 1)
    (num : Tp * q ^ 2 * ((0.911 - 0 * (q - 0.37)) - 2 * q - 0.1 * 0.01875 * ((0.911 - 0 * (q - 0.37)) - q)) * ((0.911 - 0 * (q - 0.37)) - (1 - (1 - 0) ^ 2 / (0.125 + (1 - 1.05 * 3.12 * 0.15 ^ 2) * (0.37 / (0.911 - 0.37)) + 1.97 * 0 * 0.125 * 0.37)) * ((1 - 0.422 * 3.12 * n ^ 2) * (0.911 - 0 * (q - 0.37)) - q * (2.064 * (0.911 - 0 * (q - 0.37)) + (1 - 1.74 * n) * ((1 - 0.01875) * ((0.911 - 0 * (q - 0.37)) - 2 * q) + 0 * n * q * (0.911 - 0 * (q - 0.37))))))
      < (0.375 + (2 - 0 - 2 * 0.268 * (1 - 0) / (0.125 + (1 - 1.05 * 3.12 * 0.15 ^ 2) * (0.37 / (0.911 - 0.37)) + 1.97 * 0 * 0.125 * 0.37)) * (n * 0.37) + (1 - 0.268 ^ 2 / (0.125 + (1 - 1.05 * 3.12 * 0.15 ^ 2) * (0.37 / (0.911 - 0.37)) + 1.97 * 0 * 0.125 * 0.37)) * (2 * n ^ 2)) * ((1 - 0.422 * 3.12 * n ^ 2) * (0.911 - 0 * (q - 0.37)) - q * (2.064 * (0.911 - 0 * (q - 0.37)) + (1 - 1.74 * n) * ((1 - 0.01875) * ((0.911 - 0 * (q - 0.37)) - 2 * q) + 0 * n * q * (0.911 - 0 * (q - 0.37))))) * (1 + lam * h) * ((0.911 - 0 * (q - 0.37)) - q)) :
    s15_R n b P q u w (0 * ((1 - (1 - n) ^ 2) * q / Gamma (2 - (1 - n)))) := by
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
  obtain ⟨N, hN⟩ : ∃ N : ℝ, N = 0.911 - 0 * (q - 0.37) := ⟨_, rfl⟩
  rw [← hN] at Lp tK num
  obtain ⟨y, hy⟩ : ∃ y : ℝ, y = 0.37 / (0.911 - 0.37) := ⟨_, rfl⟩
  have y0 : 0 < y := by rw [hy]; norm_num
  have y1 : y < 1 := by rw [hy]; norm_num
  have Nl : 0.9 ≤ N := by linarith only [hN, qx, qQ]
  have NN : N ≤ 0.911 := by linarith only [hN, qx]
  have Nq : 0 < N - q := by linarith only [hN, qx, qQ]
  have N2 : 2 * q ≤ N := by linarith only [hN, qx, qQ]
  have Np : 0 < N := by linarith only [Nl]
  obtain ⟨M1, mu⟩ := s15_bMean (N := N) (N0 := 0.911) (sl := 0) (x := 0.37) (y := y) (T := 3.12) (ρ := 1.05)
    (l := 0.125) (r := 0.15) n0' n1' H (by norm_num) qx (qQ.trans (by norm_num)) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) wr PT hM (by norm_num) l0' r0' hy y0 y1 (by norm_num) (by norm_num) hN Nl
    (by
      rw [hy]
      have e : (0.125:ℝ) = ((1:ℕ):ℝ) / ((8:ℕ):ℝ) := by norm_num
      refine le_of_eq_of_le (congrArg (fun z : ℝ => ((1 - (0.37 / (0.911 - 0.37))) + (3.12 * (1 + (1 + 2 * 1.05) * (0.37 / (0.911 - 0.37)))) * 0.125 ^ 2) ^ z) e) ?_
      exact s15_rp_le (by norm_num) (by norm_num) (by norm_num) (by norm_num))
    (by
      rw [hy]
      have e : (0.15:ℝ) = ((3:ℕ):ℝ) / ((20:ℕ):ℝ) := by norm_num
      refine le_of_eq_of_le (congrArg (fun z : ℝ => ((1 - (0.37 / (0.911 - 0.37))) + (3.12 * (1 + (1 + 2 * 1.05) * (0.37 / (0.911 - 0.37)))) * 0.15 ^ 2) ^ z) e) ?_
      exact s15_rp_le (by norm_num) (by norm_num) (by norm_num) (by norm_num))
    (by
      have p := mul_nonneg (sub_nonneg.2 l0') (sub_nonneg.2 r0')
      have p' := mul_nonneg p np.le
      have n2 : n ^ 2 ≤ 0.15 ^ 2 := pow_le_pow_left₀ np.le r0' 2
      have l2 : 0.125 ^ 2 ≤ n ^ 2 := pow_le_pow_left₀ (by norm_num) l0' 2
      norm_num
      nlinarith only [l0', r0', p, p', n2, l2])
  obtain ⟨yq, IN, RI⟩ := s15_bR (sl := 0) (x := 0.37) (N0 := 0.911) (y := y) (by norm_num) qx u1 wu (by norm_num)
    hN Nq hy mu I1
  have Kp : 0 < N - 2 * q - 0.1 * 0.01875 * (N - q) := by
    rw [hN]
    norm_num
    linarith only [qx, qQ]
  have Pt : 2 * n ^ 2 ≤ P := s15_bPt Kp Nq price (Lp mu) tK Tp0 lh
  have Ww : 0.01875 ≤ w := by
    have Pl : 2 * 0.125 ^ 2 ≤ P :=
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by norm_num) l0' 2) (by norm_num)).trans Pt
    have := s15_wW (c := 0.04) (ω := 0.6) P0 b0 b1 H.Pw (by norm_num) (by linarith only [Pl]) (by norm_num)
      (s15_le_rp (by norm_num) (by norm_num) (by norm_num) (by norm_num))
    linarith only [this, Pl]
  obtain ⟨A0, A1, _⟩ := ps_AB (n := n) (b := b) (q := q) (P := P) (by linarith only [n0']) n1' b0 bn q0.le P0.le
  obtain ⟨A, hA⟩ : ∃ A : ℝ, A = (1 - (1 - n) ^ 2) * q / Gamma (2 - (1 - n)) := ⟨_, rfl⟩
  have A0' : 1.97 * n * q ≤ A := by rw [hA]; exact A0
  have A1' : A ≤ 2.01 * n * q := by rw [hA]; exact A1
  have nql : 0.125 * 0.37 ≤ n * q := mul_le_mul l0' qx (by norm_num) np.le
  have nqr : n * q ≤ 0.15 * 0.395 := mul_le_mul r0' qQ q0.le (by norm_num)
  have hlA : 1.97 * (0.125 * 0.37) ≤ A := by linarith only [A0', nql]
  have A2 : A ≤ 2.01 * (n * q) := by linarith only [A1']
  have v0 : 0 ≤ 0 * A := mul_nonneg (by norm_num) (le_trans (by norm_num) hlA)
  have vm : 0 * A ≤ 0 * (2.01 * (n * q)) := mul_le_mul_of_nonneg_left A2 (by norm_num)
  have vmV : 0 * (2.01 * (n * q)) ≤ (0 * (2.01 * (0.15 * 0.395))) :=
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left nqr (by norm_num)) (by norm_num)
  obtain ⟨G, hG⟩ : ∃ G : ℝ, G = (0.125 + (1 - 1.05 * 3.12 * 0.15 ^ 2) * (0.37 / (0.911 - 0.37)) + 1.97 * 0 * 0.125 * 0.37) := ⟨_, rfl⟩
  have GJ : G ≤ n + (1 - u) + 0 * A := by
    refine s15_bGJ (l := 0.125) (x := 0.37) (y := y) (Wm := 1.05 * 3.12 * 0.15 ^ 2) l0' ?_ (by norm_num) y0.le
      (yq.trans RI) (by norm_num) hlA (le_of_eq (by rw [hG, hy]))
    have := mul_le_mul_of_nonneg_left
      (PT.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ np.le r0' 2) (by norm_num)))
      (show (0:ℝ) ≤ 1.05 by norm_num)
    linarith only [wr, this]
  obtain ⟨z0, zm, kq, hz⟩ := s15_bhz (N := N) (N0 := 0.911) (W := 0.01875) (x := 0.37) (v := 0 * A)
    (vm := 0) (V := 0) (B := (2 * (1 - 0.37 / 0.911)) ^ 2 / 2) (y2 := 2 * (1 - 0.37 / 0.911))
    (y := y) (E := 0 * n * q) q0 u1 wu (by norm_num) (by norm_num) Ww N2 Np NN qx Nq IN yq v0 (le_of_eq (by ring))
    le_rfl (by norm_num) rfl (by norm_num) (le_of_eq (by ring)) (by positivity) (le_of_eq (by ring)) y0
  have vm0 : 0 * A ≤ (0 * (2.01 * (0.15 * 0.395))) := vm.trans vmV
  have kK : u - w + 0 * A ≤ 0.4 := by
    have h : 1 - y + (0 * (2.01 * (0.15 * 0.395))) ≤ 0.4 := by rw [hy]; norm_num
    linarith only [h, kq, vm0]
  obtain ⟨F, hF⟩ : ∃ F : ℝ, F = 1 - 0.422 * 3.12 * n ^ 2
      - q * (2.064 + (1 - 1.74 * n) * ((1 - 0.01875) * (1 - 2 * q / N) + 0 * n * q)) := ⟨_, rfl⟩
  have FD : F ≤ 1 - q * Kj (1 - n) (u - w + 0 * A) - P * Kj b (0 * A - (1 - n - b)) :=
    s15_bFD (H := 2.064) (D := 1.74) (K := 0.4) (β := 0.422) (T := 3.12)
      (z := (1 - 0.01875) * (1 - 2 * q / N)) (E := 0 * n * q)
      (s15_K0B l0' n1') (by linarith only [n0']) n1' b0 bn b1 q0.le P0.le v0 (le_trans vm0 (by norm_num))
      (by linarith only [wu]) kK (by norm_num) (by norm_num [s15_c10]) (by norm_num) (by norm_num) hz (Or.inr ⟨l0', rfl⟩) PT
      (by norm_num) hF
  have F0 : 0 < F :=
    s15_bF0 (T := 3.12) (r := 0.15) (l := 0.125) (Q := 0.395) (β := 0.422) (H := 2.064) (D := 1.74)
      (z := (1 - 0.01875) * (1 - 2 * q / N)) (zm := 1 - 2 * 0.37 / 0.911) (E := 0 * n * q)
      (Em := 0 * (0.15 * 0.395)) q0.le qQ np.le l0' r0' (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) z0 zm (mul_nonneg (mul_nonneg (by norm_num) np.le) q0.le)
      (by
        have := mul_le_mul_of_nonneg_left nqr (show (0:ℝ) ≤ 0 by norm_num)
        linarith only [this])
      (by norm_num) hF
  have eF : F * N = (1 - 0.422 * 3.12 * n ^ 2) * N - q * (2.064 * N + (1 - 1.74 * n) * ((1 - 0.01875) * (N - 2 * q) + 0 * n * q * N)) := by
    have e : 2 * q / N * N = 2 * q := div_mul_cancel₀ _ Np.ne'
    rw [hF]
    linear_combination (q * (1 - 1.74 * n) * (1 - 0.01875)) * e
  obtain ⟨c1, hc1⟩ : ∃ c : ℝ, c = 2 - 0 - 2 * 0.268 * (1 - 0) / G := ⟨_, rfl⟩
  obtain ⟨c2, hc2⟩ : ∃ c : ℝ, c = 1 - 0.268 ^ 2 / G := ⟨_, rfl⟩
  have c1p : 0 ≤ c1 := by rw [hc1, hG]; norm_num
  have c2p : 0 ≤ c2 := by rw [hc2, hG]; norm_num
  have G0 : 0 < G := by rw [hG]; norm_num
  have hα := s15_alpha (P := P) (q := q) (α := 0.375) (c1 := c1) (c2 := c2) n0' n1' b0 bn b1 b2 (Or.inr ⟨l0', rfl⟩) c1p c2p q0.le P0.le
  obtain ⟨J, hJ⟩ : ∃ J : ℝ, J = 0.375 + c1 * (n * 0.37) + c2 * (2 * n ^ 2) := ⟨_, rfl⟩
  have J0 : 0 ≤ J := by
    rw [hJ]
    exact add_nonneg (add_nonneg (by norm_num) (mul_nonneg c1p (mul_nonneg np.le (by norm_num))))
      (mul_nonneg c2p (mul_nonneg (by norm_num) (sq_nonneg n)))
  have Jle : P ≥ 2 * n ^ 2 → J ≤ 0.375 + c1 * (n * q) + c2 * P := fun c => by
    rw [hJ]
    exact add_le_add (add_le_add le_rfl (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left qx np.le) c1p))
      (mul_le_mul_of_nonneg_left c c2p)
  have num' : Tp * q ^ 2 * (N - 2 * q - 0.1 * 0.01875 * (N - q)) * (N - (1 - (1 - 0) ^ 2 / G) * (F * N))
      < J * (F * N) * (1 + lam * h) * (N - q) := by
    rw [eF, hJ, hc1, hc2, hG]
    exact num
  subst hc1 hc2 hA
  exact s15_small (σ := 0) (G := G) (ε := 0.268) (α := 0.375) (F := F) (J := J) (N := N)
    (Wk := 0.01875) (δ := 0.1) (Tp := Tp) (t := 2) (L := L) (lam := lam) (h := h)
    n0' n1' b0 bn b1 q0 P0 u1 (by norm_num) (by norm_num) (by norm_num)
    (by rcases le_or_gt n 0.13 with c | c <;> [linarith only [c, b1, r0']; linarith only [b2 c, r0']])
    G0 GJ F0 FD c1p c2p hα J0 Jle Np Nq Kp (Lp mu) price Tp0 lh (by norm_num) tK num'

set_option maxHeartbeats 400000 in
/-- direct side, row 2, band B -/
lemma s15_dir2B {n b P q u w M : ℝ} (l0' : 0.125 ≤ n) (r0' : n ≤ 0.15) (b0 : 0 < b) (bn : b < n)
    (b1 : b ≤ 0.13) (b2 : 0.13 < n → b ≤ 0.118) (H : Adm (1 - n) b P q u w M) (qx : 0.37 ≤ q) (qQ : q ≤ 0.395)
    (wr : w ≤ 1.05 * P) (PT : 3.12 * n ^ 2 ≤ P) (Pp : P ≤ 0.72 * n)
    (hM : M ≤ 1 + w + (3 * w - 1) * ((1 - u) / (1 - w))) :
    s15_R n b P q u w (0 * ((1 - (1 - n) ^ 2) * q / Gamma (2 - (1 - n)))) := by
  have n0' : 0.10 ≤ n := le_trans (by norm_num) l0'
  have n1' : n ≤ 0.15 := r0'.trans (by norm_num)
  have np : 0 < n := by linarith only [n0']
  have P0 := H.P0
  have w0 := H.w0
  have wu := H.wu
  have u1 := H.u1
  have q0 : 0 < q := H.Q0
  have Pp1 : P ≤ 0.108 := by linarith only [Pp, r0']
  have Pl : 3.12 * 0.125 ^ 2 ≤ P :=
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by norm_num) l0' 2) (by norm_num)).trans PT
  obtain ⟨Ns, hNs⟩ : ∃ Ns : ℝ, Ns = 0.37 + 0.37 / 0.63 := ⟨_, rfl⟩
  obtain ⟨M1, Rsq, Mm, cP⟩ := s15_bdMean (x := 0.37) (ρ := 1.05) (p := 0.108) (Rs := 0.63) (Ns := Ns)
    (e := ((8:ℕ):ℝ)) n0' n1' H (by norm_num) (by norm_num) qx (by norm_num) (by norm_num) (by norm_num) Pp1 wr hM
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by push_cast; linarith only [l0']) (by norm_num) hNs
    (by rw [hNs]; norm_num) (by rw [rpow_natCast, hNs]; norm_num)
  have I1 : q * (2 - u - w) ≤ M ^ n * (1 - u) := by
    have := H.I1
    rwa [show 1 - (1 - n) = n by ring] at this
  obtain ⟨Nv, hNv⟩ : ∃ Nv : ℝ, Nv = (0.93364 * (1 + 0.125 * ((1 + P - (1 - (1 + 2 * 1.05) * P) * 0.63) / 0.5773006 - 1))) := ⟨_, rfl⟩
  have Nμ : M ^ n ≤ Nv :=
    s15_bdtan (mP := (1 + P - (1 - (1 + 2 * 1.05) * P) * 0.63)) (m0 := 0.5773006) (u0 := 0.93364) (l := 0.125) H.M0 M1 (by norm_num) (by norm_num) l0' Mm
      (by norm_num)
      (by
        have e : (0.125:ℝ) = ((1:ℕ):ℝ) / ((8:ℕ):ℝ) := by norm_num
        refine le_of_eq_of_le (congrArg (fun z : ℝ => (0.5773006:ℝ) ^ z) e) ?_
        exact s15_rp_le (by norm_num) (by norm_num) (by norm_num) (by norm_num))
      hNv
  have Nl : 0.9 ≤ Nv := by
    rw [hNv]
    norm_num
    linarith only [P0, Pl, Pp1]
  have N2 : 2 * 0.395 ≤ Nv := by
    rw [hNv]
    norm_num
    linarith only [P0, Pl, Pp1]
  have Np : 0 < Nv := by linarith only [Nl]
  have Ww : 0.02925 ≤ w := by
    have := s15_wW (c := 2 * 3.12 * 0.125 ^ 2) (ω := 0.6) P0 b0 b1 H.Pw (by norm_num) (by linarith only [Pl])
      (by norm_num) (s15_le_rp (by norm_num) (by norm_num) (by norm_num) (by norm_num))
    linarith only [this, Pl]
  have IN : q * (2 - u - w) ≤ Nv * (1 - u) := I1.trans (mul_le_mul_of_nonneg_right Nμ (by linarith only [u1]))
  obtain ⟨A0, A1, _⟩ := ps_AB (n := n) (b := b) (q := q) (P := P) (by linarith only [n0']) n1' b0 bn q0.le P0.le
  obtain ⟨A, hA⟩ : ∃ A : ℝ, A = (1 - (1 - n) ^ 2) * q / Gamma (2 - (1 - n)) := ⟨_, rfl⟩
  have A0' : 1.97 * n * q ≤ A := by rw [hA]; exact A0
  have A1' : A ≤ 2.01 * n * q := by rw [hA]; exact A1
  have nql : 0.125 * 0.37 ≤ n * q := mul_le_mul l0' qx (by norm_num) np.le
  have nqr : n * q ≤ 0.15 * 0.395 := mul_le_mul r0' qQ q0.le (by norm_num)
  have hlA : 1.97 * (0.125 * 0.37) ≤ A := by linarith only [A0', nql]
  have v0 : 0 ≤ 0 * A := mul_nonneg (by norm_num) (le_trans (by norm_num) hlA)
  have vV : 0 * A ≤ 0 :=
    (mul_le_mul_of_nonneg_left (show A ≤ 2.01 * (0.15 * 0.395) by linarith only [A1', nqr]) (by norm_num)).trans
      (by norm_num)
  obtain ⟨kq, hz, g0⟩ := s15_bdz (N := Nv) (W := 0.02925) (Rs := 0.63) (v := 0 * A) (V := 0) q0 u1 wu w0.le
    (by norm_num) (by norm_num) Ww (by linarith only [N2, qQ]) Np IN Rsq (by norm_num) (by norm_num) v0 vV (by norm_num)
  obtain ⟨G, hG⟩ : ∃ G : ℝ, G = (0.125 + (1 - 1.05 * 0.108) * 0.63 + 1.97 * 0 * 0.125 * 0.37) := ⟨_, rfl⟩
  have GJ : G ≤ n + (1 - u) + 0 * A :=
    s15_bGJ (l := 0.125) (x := 0.37) (y := 0.63) (Wm := 1.05 * 0.108) l0'
      (wr.trans (mul_le_mul_of_nonneg_left Pp1 (by norm_num))) (by norm_num) (by norm_num) Rsq (by norm_num) hlA
      (le_of_eq (by rw [hG]))
  have FD : 0.10891 - 0.585 * (P - 0.0702) ≤ 1 - q * Kj (1 - n) (u - w + 0 * A) - P * Kj b (0 * A - (1 - n - b)) := by
    refine s15_bdFD (H := 2.064) (Dd := 1.74) (K := 0.4) (β := 0.422) (E := 0.7825) (V := 0)
      (W := 0.02925) (N := Nv) (Q := 0.395)
      (s15_K0B l0' n1') (by linarith only [n0']) n1' b0 bn b1 q0.le P0.le v0 (le_trans vV (by norm_num)) (by linarith only [wu])
      (by linarith only [kq, vV]) (by norm_num) (by norm_num [s15_c10]) (by norm_num) (by norm_num) hz (Or.inr ⟨l0', rfl⟩)
      (by linarith only [l0']) qQ (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) Nl N2 g0 ?_
    have e : ((1 - 0.02925) * (1 - 2 * 0.395 / Nv)) = (1 - 0.02925) * (Nv - 2 * 0.395) / Nv := by
      rw [mul_div_assoc (1 - 0.02925), sub_div, div_self Np.ne']
    rw [e]
    have a1 : (1 - 0.02925) * (Nv - 2 * 0.395) ≤ Nv := by
      have := mul_le_of_le_one_left (show 0 ≤ Nv - 2 * 0.395 by linarith only [N2]) (show (1:ℝ) - 0.02925 ≤ 1 by norm_num)
      linarith only [this]
    refine s15_gF Np ?_ ?_
    · have t1 := mul_le_mul_of_nonneg_right
        (show (Nv + (1 - 0.02925) * (Nv - 2 * 0.395)) / 2 ≤ Nv by linarith only [a1]) (show (0:ℝ) ≤ 0 by norm_num)
      have t2 := mul_lt_mul_of_pos_left (show (0:ℝ) < 1 by norm_num) Np
      linarith only [t1, t2]
    · have p := mul_nonneg (sub_nonneg.2 Pl) (sub_nonneg.2 Pp1)
      have p' := sq_nonneg (P - 0.0702)
      rw [hNv]
      norm_num
      nlinarith only [p, p', Pl, Pp1]
  obtain ⟨c1, hc1⟩ : ∃ c : ℝ, c = 2 - 0 - 2 * 0.268 * (1 - 0) / G := ⟨_, rfl⟩
  obtain ⟨c2, hc2⟩ : ∃ c : ℝ, c = 1 - 0.268 ^ 2 / G := ⟨_, rfl⟩
  have c1p : 0 ≤ c1 := by rw [hc1, hG]; norm_num
  have c2p : 0 ≤ c2 := by rw [hc2, hG]; norm_num
  have G0 : 0 < G := by rw [hG]; norm_num
  have hα := s15_alpha (P := P) (q := q) (α := 0.375) (c1 := c1) (c2 := c2) n0' n1' b0 bn b1 b2 (Or.inr ⟨l0', rfl⟩) c1p c2p q0.le P0.le
  subst hc1 hc2 hA
  refine s15_direct (σ := 0) (G := G) (ε := 0.268) (α := 0.375) (F0 := 0.10891) (D := 0.585)
    (T := 3.12) (l := 0.125) (r := 0.15) (P0 := 0.0702) (p1 := 0.108) (Q := 0.395)
    n0' n1' b0 bn b1 q0 qQ u1 (by norm_num) (by norm_num) (by norm_num)
    (by rcases le_or_gt n 0.13 with c | c <;> [linarith only [c, b1, r0']; linarith only [b2 c, r0']])
    G0 GJ FD c1p c2p hα (by norm_num) (by norm_num) (by norm_num) l0' r0' PT Pp1 (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) ?_ ?_
  · intro ν h1 h2
    have p := mul_nonneg (sub_nonneg.2 h1) (sub_nonneg.2 h2)
    have ν0 : 0 ≤ ν := le_trans (by norm_num) h1
    have p' := mul_nonneg p ν0
    have p'' := sq_nonneg (ν - 0.15)
    rw [hG]
    norm_num
    nlinarith only [h1, h2, p, p', p'', ν0]
  · rw [hG]
    norm_num

end Smol1
