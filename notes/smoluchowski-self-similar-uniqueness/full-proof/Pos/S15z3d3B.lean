import Pos.S15z3k

namespace Smol1
open Real

/-! FOUR-RISE, test row. -/

set_option maxHeartbeats 400000 in
/-- direct side, row 3, band B -/
lemma s15_dir3B {n b P q u w M : ℝ} (l0' : 0.125 ≤ n) (r0' : n ≤ 0.15) (b0 : 0 < b) (bn : b < n)
    (b1 : b ≤ 0.13) (b2 : 0.13 < n → b ≤ 0.118) (H : Adm (1 - n) b P q u w M) (qx : 0.395 ≤ q) (qQ : q ≤ 0.411)
    (wr : w ≤ 1.02 * P) (PT : 4.55 * n ^ 2 ≤ P) (Pp : P ≤ 0.72 * n)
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
  have Pl : 4.55 * 0.125 ^ 2 ≤ P :=
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by norm_num) l0' 2) (by norm_num)).trans PT
  obtain ⟨Ns, hNs⟩ : ∃ Ns : ℝ, Ns = 0.395 + 0.395 / 0.715 := ⟨_, rfl⟩
  obtain ⟨M1, Rsq, Mm, cP⟩ := s15_bdMean (x := 0.395) (ρ := 1.02) (p := 0.108) (Rs := 0.715) (Ns := Ns)
    (e := ((8:ℕ):ℝ)) n0' n1' H (by norm_num) (by norm_num) qx (by norm_num) (by norm_num) (by norm_num) Pp1 wr hM
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by push_cast; linarith only [l0']) (by norm_num) hNs
    (by rw [hNs]; norm_num) (by rw [rpow_natCast, hNs]; norm_num)
  have I1 : q * (2 - u - w) ≤ M ^ n * (1 - u) := by
    have := H.I1
    rwa [show 1 - (1 - n) = n by ring] at this
  obtain ⟨Nv, hNv⟩ : ∃ Nv : ℝ, Nv = (0.94007 * (1 + 0.125 * ((1 + P - (1 - (1 + 2 * 1.02) * P) * 0.715) / 0.6098973 - 1))) := ⟨_, rfl⟩
  have Nμ : M ^ n ≤ Nv :=
    s15_bdtan (mP := (1 + P - (1 - (1 + 2 * 1.02) * P) * 0.715)) (m0 := 0.6098973) (u0 := 0.94007) (l := 0.125) H.M0 M1 (by norm_num) (by norm_num) l0' Mm
      (by norm_num)
      (by
        have e : (0.125:ℝ) = ((1:ℕ):ℝ) / ((8:ℕ):ℝ) := by norm_num
        refine le_of_eq_of_le (congrArg (fun z : ℝ => (0.6098973:ℝ) ^ z) e) ?_
        exact s15_rp_le (by norm_num) (by norm_num) (by norm_num) (by norm_num))
      hNv
  have Nl : 0.9 ≤ Nv := by
    rw [hNv]
    norm_num
    linarith only [P0, Pl, Pp1]
  have N2 : 2 * 0.411 ≤ Nv := by
    rw [hNv]
    norm_num
    linarith only [P0, Pl, Pp1]
  have Np : 0 < Nv := by linarith only [Nl]
  have Ww : 0.0490546875 ≤ w := by
    have := s15_wW (c := 2 * 4.55 * 0.125 ^ 2) (ω := 0.69) P0 b0 b1 H.Pw (by norm_num) (by linarith only [Pl])
      (by norm_num) (s15_le_rp (by norm_num) (by norm_num) (by norm_num) (by norm_num))
    linarith only [this, Pl]
  have IN : q * (2 - u - w) ≤ Nv * (1 - u) := I1.trans (mul_le_mul_of_nonneg_right Nμ (by linarith only [u1]))
  obtain ⟨A0, A1, _⟩ := ps_AB (n := n) (b := b) (q := q) (P := P) (by linarith only [n0']) n1' b0 bn q0.le P0.le
  obtain ⟨A, hA⟩ : ∃ A : ℝ, A = (1 - (1 - n) ^ 2) * q / Gamma (2 - (1 - n)) := ⟨_, rfl⟩
  have A0' : 1.97 * n * q ≤ A := by rw [hA]; exact A0
  have A1' : A ≤ 2.01 * n * q := by rw [hA]; exact A1
  have nql : 0.125 * 0.395 ≤ n * q := mul_le_mul l0' qx (by norm_num) np.le
  have nqr : n * q ≤ 0.15 * 0.411 := mul_le_mul r0' qQ q0.le (by norm_num)
  have hlA : 1.97 * (0.125 * 0.395) ≤ A := by linarith only [A0', nql]
  have v0 : 0 ≤ 0 * A := mul_nonneg (by norm_num) (le_trans (by norm_num) hlA)
  have vV : 0 * A ≤ 0 :=
    (mul_le_mul_of_nonneg_left (show A ≤ 2.01 * (0.15 * 0.411) by linarith only [A1', nqr]) (by norm_num)).trans
      (by norm_num)
  obtain ⟨kq, hz, g0⟩ := s15_bdz (N := Nv) (W := 0.0490546875) (Rs := 0.715) (v := 0 * A) (V := 0) q0 u1 wu w0.le
    (by norm_num) (by norm_num) Ww (by linarith only [N2, qQ]) Np IN Rsq (by norm_num) (by norm_num) v0 vV (by norm_num)
  obtain ⟨G, hG⟩ : ∃ G : ℝ, G = (0.125 + (1 - 1.02 * 0.108) * 0.715 + 1.97 * 0 * 0.125 * 0.395) := ⟨_, rfl⟩
  have GJ : G ≤ n + (1 - u) + 0 * A :=
    s15_bGJ (l := 0.125) (x := 0.395) (y := 0.715) (Wm := 1.02 * 0.108) l0'
      (wr.trans (mul_le_mul_of_nonneg_left Pp1 (by norm_num))) (by norm_num) (by norm_num) Rsq (by norm_num) hlA
      (le_of_eq (by rw [hG]))
  have FD : 0.07006 - 0.596 * (P - 0.102375) ≤ 1 - q * Kj (1 - n) (u - w + 0 * A) - P * Kj b (0 * A - (1 - n - b)) := by
    refine s15_bdFD (H := 2.064) (Dd := 1.74) (K := 0.4) (β := 0.422) (E := 0.7825) (V := 0)
      (W := 0.0490546875) (N := Nv) (Q := 0.411)
      (s15_K0B l0' n1') (by linarith only [n0']) n1' b0 bn b1 q0.le P0.le v0 (le_trans vV (by norm_num)) (by linarith only [wu])
      (by linarith only [kq, vV]) (by norm_num) (by norm_num [s15_c10]) (by norm_num) (by norm_num) hz (Or.inr ⟨l0', rfl⟩)
      (by linarith only [l0']) qQ (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) Nl N2 g0 ?_
    have e : ((1 - 0.0490546875) * (1 - 2 * 0.411 / Nv)) = (1 - 0.0490546875) * (Nv - 2 * 0.411) / Nv := by
      rw [mul_div_assoc (1 - 0.0490546875), sub_div, div_self Np.ne']
    rw [e]
    have a1 : (1 - 0.0490546875) * (Nv - 2 * 0.411) ≤ Nv := by
      have := mul_le_of_le_one_left (show 0 ≤ Nv - 2 * 0.411 by linarith only [N2]) (show (1:ℝ) - 0.0490546875 ≤ 1 by norm_num)
      linarith only [this]
    refine s15_gF Np ?_ ?_
    · have t1 := mul_le_mul_of_nonneg_right
        (show (Nv + (1 - 0.0490546875) * (Nv - 2 * 0.411)) / 2 ≤ Nv by linarith only [a1]) (show (0:ℝ) ≤ 0 by norm_num)
      have t2 := mul_lt_mul_of_pos_left (show (0:ℝ) < 1 by norm_num) Np
      linarith only [t1, t2]
    · have p := mul_nonneg (sub_nonneg.2 Pl) (sub_nonneg.2 Pp1)
      have p' := sq_nonneg (P - 0.102375)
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
  refine s15_direct (σ := 0) (G := G) (ε := 0.268) (α := 0.375) (F0 := 0.07006) (D := 0.596)
    (T := 4.55) (l := 0.125) (r := 0.15) (P0 := 0.102375) (p1 := 0.108) (Q := 0.411)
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
