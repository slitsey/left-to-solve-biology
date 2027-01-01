import Pos.S15z4

namespace Smol1
open Real Set

/-! FOUR-RISE: the two ends of each row, and the chord estimate on the row. -/

/-- `F` of a row and its two derivatives, `N = N₀ - s q` -/
noncomputable def s15_Fr (A H κ μ N0 s q : ℝ) : ℝ := A - H * q - κ * (q * (1 - 2 * q / (N0 - s * q))) - μ * q ^ 2

lemma s15_piece {L : ℝ → ℝ} {n n0 K q a c A H κ μ N0 s e c0 J MF M ρ E0 Fac Ya Yc C l n0b κm μm v F1b Fm Fu : ℝ}
    (n00 : 0.10 ≤ n) (n1 : n ≤ 0.15) (nn : 0 ≤ n0) (l0 : 0 < l) (ln : l ≤ n) (n0n : n0 / n ≤ n0b)
    (a0 : 0.28 ≤ a) (ac : a < c) (c1 : c ≤ 0.414) (aq : a ≤ q) (qc : q ≤ c)
    (L0 : ∀ x, 0 < L x)
    (hL : ∀ x, 0.28 ≤ x → x ≤ 0.429 → log (L x) = K + ps_G x - (n0 * log x + log (1 - x / (2.2:ℝ) ^ n)) / n)
    (s0 : 0 ≤ s) (H0 : 0 ≤ H) (k0 : 0 ≤ κ) (kk : κ ≤ κm) (m0 : 0 ≤ μ) (mm : μ ≤ μm)
    (e1 : e ≤ 1) (Nc : 0 < N0 - s * c) (Nc2 : 2 * c ≤ N0 - s * c) (gN : N0 - s * c ≤ 4 * c)
    (Fl : 0 < A - H * c - κm * (c * (1 - 2 * a / (N0 - s * a))) - μm * c ^ 2)
    (Fub : A - H * a ≤ Fu) (F1u : F1b ≤ H - κm * (4 * c / (N0 - s * c) + 2 * s * c ^ 2 / (N0 - s * c) ^ 2 - 1))
    (F1p : 0 ≤ F1b) (F2u : 4 * κm * N0 ^ 2 / (N0 - s * c) ^ 3 ≤ Fm) (mF : 2 * μm ≤ Fm)
    (v0 : 0 ≤ v) (v1 : v < 1 / 2) (cv : c0 * Fu ≤ v) (MF0 : 0 ≤ MF) (hF : Fm ^ 2 ≤ 4 * (1 - 2 * v) * F1b ^ 2 * MF)
    (Bc : 0 < N0 * (1 - e) - (s * (1 - e) + 2 - e) * c)
    (C0 : C ≤ (2.2:ℝ) ^ n) (cC : c < C)
    (M0 : 0 ≤ M) (hM : 7.5 + (2 + n0b) / a ^ 2 + 1 / (l * (C - c) ^ 2) + MF ≤ M)
    (hρ : log (N0 * (1 - e) - (s * (1 - e) + 2 - e) * a) - log (N0 * (1 - e) - (s * (1 - e) + 2 - e) * c) ≤ ρ)
    (hFac : M * (c - a) ^ 2 / 8 + ρ ^ 2 / 8 - E0 ≤ log Fac) (Fac0 : 0 < Fac) (J0 : 0 < J)
    (Yga : exp E0 * n ^ 2 * a ^ 2 / L a ≤ Ya) (Ygc : exp E0 * n ^ 2 * c ^ 2 / L c ≤ Yc)
    (ea : Ya * ((N0 * (1 - e) - (s * (1 - e) + 2 - e) * a) / (N0 - (s + 1) * a)) * (1 - c0 * s15_Fr A H κ μ N0 s a) * Fac
      < J * s15_Fr A H κ μ N0 s a)
    (ec : Yc * ((N0 * (1 - e) - (s * (1 - e) + 2 - e) * c) / (N0 - (s + 1) * c)) * (1 - c0 * s15_Fr A H κ μ N0 s c) * Fac
      < J * s15_Fr A H κ μ N0 s c) :
    0 < s15_Fr A H κ μ N0 s q ∧
      n ^ 2 * q ^ 2 / L q * ((N0 * (1 - e) - (s * (1 - e) + 2 - e) * q) / (N0 - (s + 1) * q))
        * (1 - c0 * s15_Fr A H κ μ N0 s q) < J * s15_Fr A H κ μ N0 s q := by
  have np : 0 < n := by linarith
  have κm0 : 0 ≤ κm := k0.trans kk
  have μm0 : 0 ≤ μm := m0.trans mm
  have a00 : 0 < a := by linarith
  have c00 : 0 < c := by linarith
  have Nx : ∀ x ∈ Icc a c, N0 - s * c ≤ N0 - s * x ∧ 0 < N0 - s * x ∧ 2 * x ≤ N0 - s * x := fun x hx => by
    have := mul_le_mul_of_nonneg_left hx.2 s0
    refine ⟨by linarith, by linarith, by linarith [hx.2]⟩
  have am : a ∈ Icc a c := left_mem_Icc.2 ac.le
  have Na : 0 < N0 - s * a := (Nx a am).2.1
  have kb : ∀ x ∈ Icc a c, 0 ≤ 1 - 2 * x / (N0 - s * x) ∧ 1 - 2 * x / (N0 - s * x) ≤ 1 - 2 * a / (N0 - s * a) := by
    intro x hx
    obtain ⟨_, Np, N2⟩ := Nx x hx
    refine ⟨by rw [sub_nonneg, div_le_one Np]; exact N2, sub_le_sub_left ?_ 1⟩
    have := mul_le_mul_of_nonneg_left hx.1 s0
    exact div_le_div₀ (by linarith [hx.1]) (by linarith [hx.1]) Np (by linarith)
  have Fb : ∀ x ∈ Icc a c, 0 < s15_Fr A H κ μ N0 s x ∧ s15_Fr A H κ μ N0 s x ≤ Fu := by
    intro x hx
    obtain ⟨k1, k2⟩ := kb x hx
    have x0 : 0 ≤ x := by linarith [hx.1]
    have t1 : κ * (x * (1 - 2 * x / (N0 - s * x))) ≤ κm * (c * (1 - 2 * a / (N0 - s * a))) :=
      mul_le_mul kk (mul_le_mul hx.2 k2 k1 c00.le) (mul_nonneg x0 k1) κm0
    have t2 : μ * x ^ 2 ≤ μm * c ^ 2 := mul_le_mul mm (pow_le_pow_left₀ x0 hx.2 2) (sq_nonneg _) μm0
    have t3 := mul_le_mul_of_nonneg_left hx.2 H0
    have t4 := mul_le_mul_of_nonneg_left hx.1 H0
    have t5 := mul_nonneg k0 (mul_nonneg x0 k1)
    have t6 := mul_nonneg m0 (sq_nonneg x)
    unfold s15_Fr
    exact ⟨by linarith, by linarith⟩
  set F1 : ℝ → ℝ := fun x => -H - κ * (1 - 2 * (2 * x * (N0 - s * x) + s * x ^ 2) / (N0 - s * x) ^ 2) - μ * (2 * x)
    with hF1
  set F2 : ℝ → ℝ := fun x => 4 * κ * N0 ^ 2 / (N0 - s * x) ^ 3 - 2 * μ with hF2
  have d1 : ∀ x ∈ Icc a c, HasDerivAt (s15_Fr A H κ μ N0 s) (F1 x) x := by
    intro x hx
    obtain ⟨_, Np, _⟩ := Nx x hx
    have hN := ((hasDerivAt_id x).const_mul s).const_sub N0
    have h1 := ((hasDerivAt_id x).const_mul 2).div hN Np.ne'
    have h2 := ((hasDerivAt_id x).mul (h1.const_sub 1)).const_mul κ
    have h3 := (((hasDerivAt_id x).const_mul H).const_sub A).sub h2
    have h4 := h3.sub ((hasDerivAt_pow 2 x).const_mul μ)
    refine h4.congr_deriv ?_
    simp only [hF1, id_eq, Pi.sub_apply, Pi.mul_apply, Pi.div_apply, Nat.cast_ofNat, Nat.add_one_sub_one, pow_one]
    obtain ⟨D, hD⟩ : ∃ D, D = N0 - s * x := ⟨_, rfl⟩
    have D0 : D ≠ 0 := hD ▸ Np.ne'
    rw [← hD]
    field_simp
    ring
  have d2 : ∀ x ∈ Icc a c, HasDerivAt F1 (F2 x) x := by
    intro x hx
    obtain ⟨_, Np, _⟩ := Nx x hx
    have hN := ((hasDerivAt_id x).const_mul s).const_sub N0
    have hu := (((hasDerivAt_id x).const_mul 2).mul hN).add ((hasDerivAt_pow 2 x).const_mul s)
    have h1 := (hu.const_mul 2).div (hN.pow 2) (pow_ne_zero 2 Np.ne')
    have h2 := (h1.const_sub 1).const_mul κ
    have h3 := (h2.const_sub (-H)).sub (((hasDerivAt_id x).const_mul 2).const_mul μ)
    refine h3.congr_deriv ?_
    simp only [hF2, id_eq, Pi.add_apply, Pi.mul_apply, Pi.pow_apply, Nat.cast_ofNat, Nat.add_one_sub_one, pow_one]
    obtain ⟨D, hD⟩ : ∃ D, D = N0 - s * x := ⟨_, rfl⟩
    have D0 : D ≠ 0 := hD ▸ Np.ne'
    have eN : N0 = D + s * x := by rw [hD]; ring
    rw [← hD, eN]
    field_simp
    ring
  have hF' : ∀ x ∈ Icc a c, -MF ≤ -F2 x / (s15_Fr A H κ μ N0 s x * (1 - c0 * s15_Fr A H κ μ N0 s x))
      + F1 x ^ 2 * (1 - 2 * c0 * s15_Fr A H κ μ N0 s x)
        / (s15_Fr A H κ μ N0 s x * (1 - c0 * s15_Fr A H κ μ N0 s x)) ^ 2
      ∧ 0 < 1 - c0 * s15_Fr A H κ μ N0 s x := by
    intro x hx
    obtain ⟨Fp, Fx⟩ := Fb x hx
    obtain ⟨Ncx, Np, N2⟩ := Nx x hx
    have x0 : 0 ≤ x := by linarith [hx.1]
    have cF : c0 * s15_Fr A H κ μ N0 s x ≤ v := by
      rcases le_total 0 c0 with h | h
      · exact (mul_le_mul_of_nonneg_left Fx h).trans cv
      · exact (mul_nonpos_of_nonpos_of_nonneg h Fp.le).trans v0
    have f1 : F1 x ≤ -F1b := by
      have e : 2 * (2 * x * (N0 - s * x) + s * x ^ 2) / (N0 - s * x) ^ 2
          = 4 * (x / (N0 - s * x)) + 2 * s * (x / (N0 - s * x)) ^ 2 := by
        have := Np.ne'
        field_simp
        ring
      have ec : 4 * c / (N0 - s * c) + 2 * s * c ^ 2 / (N0 - s * c) ^ 2
          = 4 * (c / (N0 - s * c)) + 2 * s * (c / (N0 - s * c)) ^ 2 := by
        rw [div_pow]; ring
      have r : x / (N0 - s * x) ≤ c / (N0 - s * c) := div_le_div₀ c00.le hx.2 Nc Ncx
      have r0 : 0 ≤ x / (N0 - s * x) := div_nonneg x0 Np.le
      have r2 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ r0 r 2) (show (0:ℝ) ≤ 2 * s by linarith)
      have g1 : 2 * (2 * x * (N0 - s * x) + s * x ^ 2) / (N0 - s * x) ^ 2 - 1
          ≤ 4 * c / (N0 - s * c) + 2 * s * c ^ 2 / (N0 - s * c) ^ 2 - 1 := by
        rw [e, ec]; linarith
      have gc : 0 ≤ 4 * c / (N0 - s * c) + 2 * s * c ^ 2 / (N0 - s * c) ^ 2 - 1 := by
        have a1 : 1 ≤ 4 * c / (N0 - s * c) := by
          rw [le_div_iff₀ Nc]; linarith
        have a3 : 0 ≤ 2 * s * c ^ 2 / (N0 - s * c) ^ 2 :=
          div_nonneg (mul_nonneg (by linarith) (sq_nonneg _)) (sq_nonneg _)
        linarith
      have t1 := (mul_le_mul_of_nonneg_left g1 k0).trans (mul_le_mul_of_nonneg_right kk gc)
      have t2 := mul_nonneg m0 (show (0:ℝ) ≤ 2 * x by linarith)
      simp only [hF1]
      linarith
    have f12 : F1b ^ 2 ≤ F1 x ^ 2 := by
      have := pow_le_pow_left₀ F1p (show F1b ≤ -F1 x by linarith) 2
      rwa [neg_sq] at this
    have f2u : F2 x ≤ Fm := by
      have p := pow_le_pow_left₀ Nc.le Ncx 3
      have t : 4 * κ * N0 ^ 2 / (N0 - s * x) ^ 3 ≤ 4 * κm * N0 ^ 2 / (N0 - s * c) ^ 3 := by
        refine div_le_div₀ (mul_nonneg (by linarith) (sq_nonneg _)) ?_ (pow_pos Nc 3) p
        exact mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)
      simp only [hF2]
      linarith
    have f2l : -Fm ≤ F2 x := by
      have t : 0 ≤ 4 * κ * N0 ^ 2 / (N0 - s * x) ^ 3 :=
        div_nonneg (mul_nonneg (by linarith) (sq_nonneg _)) (pow_pos Np 3).le
      simp only [hF2]
      linarith
    have f22 : F2 x ^ 2 ≤ Fm ^ 2 := sq_le_sq' f2l f2u
    have a2 : 0 < 1 - 2 * c0 * s15_Fr A H κ μ N0 s x := by linarith
    have a1 : 0 < 1 - c0 * s15_Fr A H κ μ N0 s x := by linarith
    refine ⟨s15_lF Fp a1 a2 MF0 (f22.trans (hF.trans ?_)), a1⟩
    have m : (1 - 2 * v) * F1b ^ 2 ≤ (1 - 2 * c0 * s15_Fr A H κ μ N0 s x) * F1 x ^ 2 :=
      mul_le_mul (by linarith) f12 (sq_nonneg _) a2.le
    have := mul_le_mul_of_nonneg_right m MF0
    linarith
  refine ⟨(Fb q ⟨aq, qc⟩).1, ?_⟩
  refine s15_interp (L := L) (F := s15_Fr A H κ μ N0 s) (F1 := F1) (F2 := F2) (B0 := N0 * (1 - e))
    (Bs := s * (1 - e) + 2 - e) (D0 := N0) (Ds := s + 1) (ρ := ρ) (E0 := E0) (Fac := Fac) (Ya := Ya) (Yc := Yc)
    (C := C) (MF := MF) (M := M) (n0 := n0) (K := K) (a := a) (c := c)
    n00 n1 nn a0 ac c1 aq qc L0 hL d1 d2 (fun x hx => (Fb x hx).1) (fun x hx => (hF' x hx).2)
    (fun x hx => (hF' x hx).1) ?_ Bc ?_ C0 cC M0 ?_ hρ hFac Fac0 J0 Yga Ygc ea ec
  · intro x hx
    have h := (Nx x hx).2.2
    have := hx.1
    linarith
  · have := mul_nonneg s0 (show (0:ℝ) ≤ 1 - e by linarith)
    linarith
  · have t1 : (2 + n0 / n) / a ^ 2 ≤ (2 + n0b) / a ^ 2 :=
      div_le_div_of_nonneg_right (by linarith) (sq_nonneg _)
    have Cc : 0 < C - c := by linarith
    have t2 : 1 / (n * (C - c) ^ 2) ≤ 1 / (l * (C - c) ^ 2) :=
      one_div_le_one_div_of_le (mul_pos l0 (pow_pos Cc 2)) (mul_le_mul_of_nonneg_right ln (sq_nonneg _))
    linarith

set_option maxHeartbeats 400000 in
/-- row 0, band A: the price test and the comparison on the smaller side -/
lemma s15_pc0A {n q : ℝ} (l0' : 0.1 ≤ n) (r0' : n ≤ 0.125) (qx : 0.28 ≤ q) (qQ : q ≤ 0.32) :
    n ^ 2 / si_LA n q * 0.5 * (((0.954 - 0.28 * (q - 0.28)) - 2 * q - 0 * 0 * ((0.954 - 0.28 * (q - 0.28)) - q)) / ((0.954 - 0.28 * (q - 0.28)) - q)) ≤ 1 ∧
    n ^ 2 / si_LA n q * q ^ 2 * ((0.954 - 0.28 * (q - 0.28)) - 2 * q - 0 * 0 * ((0.954 - 0.28 * (q - 0.28)) - q)) * ((0.954 - 0.28 * (q - 0.28)) - (1 - (1 - 0.65) ^ 2 / (0.1 + (1 - 1.22 * 1.06 * 0.125 ^ 2) * (0.28 / (0.954 - 0.28)) + 1.97 * 0.65 * 0.1 * 0.28)) * ((1 - 0.406 * 1.06 * n ^ 2) * (0.954 - 0.28 * (q - 0.28)) - q * (2.066 * (0.954 - 0.28 * (q - 0.28)) + (1 - 1.46 * n) * ((1 - 0) * ((0.954 - 0.28 * (q - 0.28)) - 2 * q) + 1.3543 * n * q * (0.954 - 0.28 * (q - 0.28))))))
      < (0.385 + (2 - 0.65 - 2 * 0.25 * (1 - 0.65) / (0.1 + (1 - 1.22 * 1.06 * 0.125 ^ 2) * (0.28 / (0.954 - 0.28)) + 1.97 * 0.65 * 0.1 * 0.28)) * (n * 0.28) + (1 - 0.25 ^ 2 / (0.1 + (1 - 1.22 * 1.06 * 0.125 ^ 2) * (0.28 / (0.954 - 0.28)) + 1.97 * 0.65 * 0.1 * 0.28)) * (0.5 * n ^ 2)) * ((1 - 0.406 * 1.06 * n ^ 2) * (0.954 - 0.28 * (q - 0.28)) - q * (2.066 * (0.954 - 0.28 * (q - 0.28)) + (1 - 1.46 * n) * ((1 - 0) * ((0.954 - 0.28 * (q - 0.28)) - 2 * q) + 1.3543 * n * q * (0.954 - 0.28 * (q - 0.28))))) * (1 + 0 * 0) * ((0.954 - 0.28 * (q - 0.28)) - q) := by
  have n0' : 0.10 ≤ n := le_trans (by norm_num) l0'
  have n1' : n ≤ 0.15 := r0'.trans (by norm_num)
  have np : 0 < n := by linarith
  have q0 : 0 < q := lt_of_lt_of_le (by norm_num) qx
  have eN : (0.954 - 0.28 * (q - 0.28)) = 1.0324 - 0.28 * q := by ring
  have Np : 0 < (0.954 - 0.28 * (q - 0.28)) := by linarith
  have Nq : 0 < (0.954 - 0.28 * (q - 0.28)) - q := by linarith
  have kq : 0 ≤ 1 - 2 * q / (1.0324 - 0.28 * q) := by
    rw [← eN, sub_nonneg, div_le_one Np]; linarith
  have Yga : exp 0.013 * n ^ 2 * 0.28 ^ 2 / si_LA n 0.28 ≤ 0.248 := (si_tabYA n0' r0').1
  have Ygc : exp 0.013 * n ^ 2 * 0.32 ^ 2 / si_LA n 0.32 ≤ 0.221 := (si_tabYA n0' r0').2.2.1
  have Lx : 0.28 ^ 2 / 0.248 * n ^ 2 ≤ si_LA n 0.28 := by
    have h := Yga
    rw [div_le_iff₀ (si_LA_pos _ _)] at h
    have e1 : (1:ℝ) ≤ exp 0.013 := one_le_exp (by norm_num)
    have m := mul_le_mul_of_nonneg_right e1 (show (0:ℝ) ≤ n ^ 2 * 0.28 ^ 2 from mul_nonneg (sq_nonneg _) (sq_nonneg _))
    rw [div_mul_eq_mul_div, div_le_iff₀ (by norm_num)]
    linarith
  obtain ⟨K, hK⟩ := s15_logA np
  have J0 : (0:ℝ) < (0.385 + (2 - 0.65 - 2 * 0.25 * (1 - 0.65) / (0.1 + (1 - 1.22 * 1.06 * 0.125 ^ 2) * (0.28 / (0.954 - 0.28)) + 1.97 * 0.65 * 0.1 * 0.28)) * (0.1 * 0.28) + (1 - 0.25 ^ 2 / (0.1 + (1 - 1.22 * 1.06 * 0.125 ^ 2) * (0.28 / (0.954 - 0.28)) + 1.97 * 0.65 * 0.1 * 0.28)) * (0.5 * 0.1 ^ 2)) := by
    have c1p : (0:ℝ) ≤ (2 - 0.65 - 2 * 0.25 * (1 - 0.65) / (0.1 + (1 - 1.22 * 1.06 * 0.125 ^ 2) * (0.28 / (0.954 - 0.28)) + 1.97 * 0.65 * 0.1 * 0.28)) := by norm_num
    have c2p : (0:ℝ) ≤ (1 - 0.25 ^ 2 / (0.1 + (1 - 1.22 * 1.06 * 0.125 ^ 2) * (0.28 / (0.954 - 0.28)) + 1.97 * 0.65 * 0.1 * 0.28)) := by norm_num
    have t1 := mul_nonneg c1p (show (0:ℝ) ≤ 0.1 * 0.28 from mul_nonneg (by norm_num) (by norm_num))
    have t2 := mul_nonneg c2p (show (0:ℝ) ≤ 0.5 * 0.1 ^ 2 from mul_nonneg (by norm_num) (sq_nonneg _))
    linarith
  have A' : (1 - 0.406 * 1.06 * 0.125 ^ 2) ≤ 1 - 0.406 * 1.06 * n ^ 2 := by
    have := pow_le_pow_left₀ np.le r0' 2
    linarith
  have k' : (1 - 1.46 * n) * (1 - 0) ≤ (1 - 0.1 * 1.46) := by linarith
  have m' : (1 - 1.46 * n) * 1.3543 * n ≤ ((1 - 0.1 * 1.46) * 1.3543 * 0.125) := by
    have D1 : 1 - 1.46 * n ≤ 1 - 0.1 * 1.46 := by linarith
    have := mul_le_mul (mul_le_mul_of_nonneg_right D1 (show (0:ℝ) ≤ 1.3543 by norm_num)) r0' np.le (by norm_num)
    linarith
  have k1 : 0 ≤ q * (1 - 2 * q / ((1.0324) - 0.28 * q)) := mul_nonneg q0.le kq
  have Fle : s15_Fr (1 - 0.406 * 1.06 * 0.125 ^ 2) 2.066 (1 - 0.1 * 1.46) ((1 - 0.1 * 1.46) * 1.3543 * 0.125) 1.0324 0.28 q ≤ (1 - 0.406 * 1.06 * n ^ 2 - q * (2.066 + (1 - 1.46 * n) * ((1 - 0) * (1 - 2 * q / (0.954 - 0.28 * (q - 0.28))) + 1.3543 * n * q))) := by
    have t1 := mul_le_mul_of_nonneg_right k' k1
    have t2 := mul_le_mul_of_nonneg_right m' (sq_nonneg q)
    rw [eN]
    unfold s15_Fr
    linarith
  have Jle : (0.385 + (2 - 0.65 - 2 * 0.25 * (1 - 0.65) / (0.1 + (1 - 1.22 * 1.06 * 0.125 ^ 2) * (0.28 / (0.954 - 0.28)) + 1.97 * 0.65 * 0.1 * 0.28)) * (0.1 * 0.28) + (1 - 0.25 ^ 2 / (0.1 + (1 - 1.22 * 1.06 * 0.125 ^ 2) * (0.28 / (0.954 - 0.28)) + 1.97 * 0.65 * 0.1 * 0.28)) * (0.5 * 0.1 ^ 2)) ≤ (0.385 + (2 - 0.65 - 2 * 0.25 * (1 - 0.65) / (0.1 + (1 - 1.22 * 1.06 * 0.125 ^ 2) * (0.28 / (0.954 - 0.28)) + 1.97 * 0.65 * 0.1 * 0.28)) * (n * 0.28) + (1 - 0.25 ^ 2 / (0.1 + (1 - 1.22 * 1.06 * 0.125 ^ 2) * (0.28 / (0.954 - 0.28)) + 1.97 * 0.65 * 0.1 * 0.28)) * (0.5 * n ^ 2)) := by
    have a1 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right l0' (show (0:ℝ) ≤ 0.28 by norm_num))
      (show (0:ℝ) ≤ (2 - 0.65 - 2 * 0.25 * (1 - 0.65) / (0.1 + (1 - 1.22 * 1.06 * 0.125 ^ 2) * (0.28 / (0.954 - 0.28)) + 1.97 * 0.65 * 0.1 * 0.28)) by norm_num)
    have a2 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by norm_num) l0' 2)
      (show (0:ℝ) ≤ 0.5 by norm_num)) (show (0:ℝ) ≤ (1 - 0.25 ^ 2 / (0.1 + (1 - 1.22 * 1.06 * 0.125 ^ 2) * (0.28 / (0.954 - 0.28)) + 1.97 * 0.65 * 0.1 * 0.28)) by norm_num)
    linarith

  have ea : 0.248 * ((1.0324 * (1 - 0) - (0.28 * (1 - 0) + 2 - 0) * 0.28) / (1.0324 - (0.28 + 1) * 0.28))
      * (1 - (1 - (1 - 0.65) ^ 2 / (0.1 + (1 - 1.22 * 1.06 * 0.125 ^ 2) * (0.28 / (0.954 - 0.28)) + 1.97 * 0.65 * 0.1 * 0.28)) * s15_Fr (1 - 0.406 * 1.06 * 0.125 ^ 2) 2.066 (1 - 0.1 * 1.46) ((1 - 0.1 * 1.46) * 1.3543 * 0.125) 1.0324 0.28 0.28) * 1.020
      < (0.385 + (2 - 0.65 - 2 * 0.25 * (1 - 0.65) / (0.1 + (1 - 1.22 * 1.06 * 0.125 ^ 2) * (0.28 / (0.954 - 0.28)) + 1.97 * 0.65 * 0.1 * 0.28)) * (0.1 * 0.28) + (1 - 0.25 ^ 2 / (0.1 + (1 - 1.22 * 1.06 * 0.125 ^ 2) * (0.28 / (0.954 - 0.28)) + 1.97 * 0.65 * 0.1 * 0.28)) * (0.5 * 0.1 ^ 2)) * s15_Fr (1 - 0.406 * 1.06 * 0.125 ^ 2) 2.066 (1 - 0.1 * 1.46) ((1 - 0.1 * 1.46) * 1.3543 * 0.125) 1.0324 0.28 0.28 := by
    unfold s15_Fr; norm_num
  have ec : 0.221 * ((1.0324 * (1 - 0) - (0.28 * (1 - 0) + 2 - 0) * 0.32) / (1.0324 - (0.28 + 1) * 0.32))
      * (1 - (1 - (1 - 0.65) ^ 2 / (0.1 + (1 - 1.22 * 1.06 * 0.125 ^ 2) * (0.28 / (0.954 - 0.28)) + 1.97 * 0.65 * 0.1 * 0.28)) * s15_Fr (1 - 0.406 * 1.06 * 0.125 ^ 2) 2.066 (1 - 0.1 * 1.46) ((1 - 0.1 * 1.46) * 1.3543 * 0.125) 1.0324 0.28 0.32) * 1.020
      < (0.385 + (2 - 0.65 - 2 * 0.25 * (1 - 0.65) / (0.1 + (1 - 1.22 * 1.06 * 0.125 ^ 2) * (0.28 / (0.954 - 0.28)) + 1.97 * 0.65 * 0.1 * 0.28)) * (0.1 * 0.28) + (1 - 0.25 ^ 2 / (0.1 + (1 - 1.22 * 1.06 * 0.125 ^ 2) * (0.28 / (0.954 - 0.28)) + 1.97 * 0.65 * 0.1 * 0.28)) * (0.5 * 0.1 ^ 2)) * s15_Fr (1 - 0.406 * 1.06 * 0.125 ^ 2) 2.066 (1 - 0.1 * 1.46) ((1 - 0.1 * 1.46) * 1.3543 * 0.125) 1.0324 0.28 0.32 := by
    unfold s15_Fr; norm_num
  have C0 : (1.082:ℝ) ≤ (2.2:ℝ) ^ n := by
    have h : (1.082:ℝ) ≤ (2.2:ℝ) ^ (((1:ℕ):ℝ) / (10:ℕ)) :=
      s15_le_rp (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    refine h.trans (rpow_le_rpow_of_exponent_le (by norm_num) ?_)
    refine le_trans (le_of_eq (by norm_num)) l0'
  have main := s15_piece (L := si_LA n) (n := n) (n0 := n) (K := K) (q := q) (a := 0.28) (c := 0.32)
    (A := (1 - 0.406 * 1.06 * 0.125 ^ 2)) (H := 2.066) (κ := (1 - 0.1 * 1.46)) (μ := ((1 - 0.1 * 1.46) * 1.3543 * 0.125)) (N0 := 1.0324) (s := 0.28) (e := 0) (c0 := (1 - (1 - 0.65) ^ 2 / (0.1 + (1 - 1.22 * 1.06 * 0.125 ^ 2) * (0.28 / (0.954 - 0.28)) + 1.97 * 0.65 * 0.1 * 0.28)))
    (J := (0.385 + (2 - 0.65 - 2 * 0.25 * (1 - 0.65) / (0.1 + (1 - 1.22 * 1.06 * 0.125 ^ 2) * (0.28 / (0.954 - 0.28)) + 1.97 * 0.65 * 0.1 * 0.28)) * (0.1 * 0.28) + (1 - 0.25 ^ 2 / (0.1 + (1 - 1.22 * 1.06 * 0.125 ^ 2) * (0.28 / (0.954 - 0.28)) + 1.97 * 0.65 * 0.1 * 0.28)) * (0.5 * 0.1 ^ 2))) (MF := 16) (M := 86) (ρ := 0.29) (E0 := 0.013) (Fac := 1.020) (Ya := 0.248) (Yc := 0.221)
    (C := 1.082) (l := 0.1) (n0b := 1) (κm := 0.854) (μm := 0.144572) (v := 0.322) (F1b := 1.7) (Fm := 4.35)
    (Fu := 0.415)
    n0' n1' np.le (by norm_num) l0' (le_of_eq (div_self np.ne')) (by norm_num) (by norm_num) (by norm_num) qx
    (qQ.trans (by norm_num)) (fun x => si_LA_pos _ _) hK (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num)
    (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) C0 (by norm_num) (by norm_num) (by norm_num)
    (by
      have h : log 1.30119 ≤ 0.29 := si_lub (by norm_num) (by norm_num)
      rw [← log_div (by norm_num) (by norm_num)]
      exact (log_le_log (by norm_num) (by norm_num)).trans h)
    (by
      have h : (0.01472 : ℝ) ≤ log 1.020 := si_llb (by norm_num) (by norm_num)
      exact le_trans (by norm_num) h)
    (by norm_num) J0 Yga Ygc ea ec
  obtain ⟨Fp, ineq⟩ := main
  have eB : 1.0324 * (1 - 0) - (0.28 * (1 - 0) + 2 - 0) * q = ((0.954 - 0.28 * (q - 0.28)) - 2 * q - 0 * 0 * ((0.954 - 0.28 * (q - 0.28)) - q)) := by ring
  have eD : 1.0324 - (0.28 + 1) * q = (0.954 - 0.28 * (q - 0.28)) - q := by ring
  rw [eB, eD] at ineq
  have Lp := si_LA_pos n q
  have mono := si_monoA n0' r0' (show 0.28 ∈ Set.Icc (0.28:ℝ) 0.429 by constructor <;> norm_num)
    (show q ∈ Set.Icc (0.28:ℝ) 0.429 from ⟨le_trans (by norm_num) qx, qQ.trans (by norm_num)⟩) qx
  have Kp : 0 < ((0.954 - 0.28 * (q - 0.28)) - 2 * q - 0 * 0 * ((0.954 - 0.28 * (q - 0.28)) - q)) := by
    rw [← eB]
    have := mul_le_mul_of_nonneg_left qQ (show (0:ℝ) ≤ 0.28 * (1 - 0) + 2 - 0 by norm_num)
    norm_num at this ⊢
    linarith
  constructor
  · have K1 : 0.5 * (((0.954 - 0.28 * (q - 0.28)) - 2 * q - 0 * 0 * ((0.954 - 0.28 * (q - 0.28)) - q)) / ((0.954 - 0.28 * (q - 0.28)) - q)) ≤ 0.28 ^ 2 / 0.248 := by
      rw [← mul_div_assoc, div_le_iff₀ Nq]
      norm_num
      linarith
    have m := mul_le_mul_of_nonneg_left K1 (sq_nonneg n)
    have e1 : n ^ 2 / si_LA n q * 0.5 * (((0.954 - 0.28 * (q - 0.28)) - 2 * q - 0 * 0 * ((0.954 - 0.28 * (q - 0.28)) - q)) / ((0.954 - 0.28 * (q - 0.28)) - q))
        = n ^ 2 * (0.5 * (((0.954 - 0.28 * (q - 0.28)) - 2 * q - 0 * 0 * ((0.954 - 0.28 * (q - 0.28)) - q)) / ((0.954 - 0.28 * (q - 0.28)) - q))) / si_LA n q := by ring
    rw [e1, div_le_one Lp]
    linarith
  · have Fn : 0 < (1 - 0.406 * 1.06 * n ^ 2 - q * (2.066 + (1 - 1.46 * n) * ((1 - 0) * (1 - 2 * q / (0.954 - 0.28 * (q - 0.28))) + 1.3543 * n * q))) := lt_of_lt_of_le Fp Fle
    have J1 := mul_le_mul Jle Fle Fp.le (le_trans J0.le Jle)
    have Lc : 1 - (1 - (1 - 0.65) ^ 2 / (0.1 + (1 - 1.22 * 1.06 * 0.125 ^ 2) * (0.28 / (0.954 - 0.28)) + 1.97 * 0.65 * 0.1 * 0.28)) * (1 - 0.406 * 1.06 * n ^ 2 - q * (2.066 + (1 - 1.46 * n) * ((1 - 0) * (1 - 2 * q / (0.954 - 0.28 * (q - 0.28))) + 1.3543 * n * q))) ≤ 1 - (1 - (1 - 0.65) ^ 2 / (0.1 + (1 - 1.22 * 1.06 * 0.125 ^ 2) * (0.28 / (0.954 - 0.28)) + 1.97 * 0.65 * 0.1 * 0.28)) * s15_Fr (1 - 0.406 * 1.06 * 0.125 ^ 2) 2.066 (1 - 0.1 * 1.46) ((1 - 0.1 * 1.46) * 1.3543 * 0.125) 1.0324 0.28 q := sub_le_sub_left (mul_le_mul_of_nonneg_left Fle (by norm_num : (0:ℝ) ≤ (1 - (1 - 0.65) ^ 2 / (0.1 + (1 - 1.22 * 1.06 * 0.125 ^ 2) * (0.28 / (0.954 - 0.28)) + 1.97 * 0.65 * 0.1 * 0.28)))) 1
    have XB : 0 ≤ n ^ 2 * q ^ 2 / si_LA n q * (((0.954 - 0.28 * (q - 0.28)) - 2 * q - 0 * 0 * ((0.954 - 0.28 * (q - 0.28)) - q)) / ((0.954 - 0.28 * (q - 0.28)) - q)) :=
      mul_nonneg (div_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _)) Lp.le) (div_nonneg Kp.le Nq.le)
    have main := ((mul_le_mul_of_nonneg_left Lc XB).trans_lt ineq).trans_le J1
    have eF : (1 - 0.406 * 1.06 * n ^ 2 - q * (2.066 + (1 - 1.46 * n) * ((1 - 0) * (1 - 2 * q / (0.954 - 0.28 * (q - 0.28))) + 1.3543 * n * q))) * (0.954 - 0.28 * (q - 0.28)) = ((1 - 0.406 * 1.06 * n ^ 2) * (0.954 - 0.28 * (q - 0.28)) - q * (2.066 * (0.954 - 0.28 * (q - 0.28)) + (1 - 1.46 * n) * ((1 - 0) * ((0.954 - 0.28 * (q - 0.28)) - 2 * q) + 1.3543 * n * q * (0.954 - 0.28 * (q - 0.28))))) := by
      have e : 2 * q / (0.954 - 0.28 * (q - 0.28)) * (0.954 - 0.28 * (q - 0.28)) = 2 * q := div_mul_cancel₀ _ Np.ne'
      linear_combination (-(q * (1 - 1.46 * n) * (1 - 0))) * (-e)
    rw [← eF]
    have m := mul_lt_mul_of_pos_right main (mul_pos Np Nq)
    have e1 : n ^ 2 * q ^ 2 / si_LA n q * (((0.954 - 0.28 * (q - 0.28)) - 2 * q - 0 * 0 * ((0.954 - 0.28 * (q - 0.28)) - q)) / ((0.954 - 0.28 * (q - 0.28)) - q)) * (1 - (1 - (1 - 0.65) ^ 2 / (0.1 + (1 - 1.22 * 1.06 * 0.125 ^ 2) * (0.28 / (0.954 - 0.28)) + 1.97 * 0.65 * 0.1 * 0.28)) * (1 - 0.406 * 1.06 * n ^ 2 - q * (2.066 + (1 - 1.46 * n) * ((1 - 0) * (1 - 2 * q / (0.954 - 0.28 * (q - 0.28))) + 1.3543 * n * q)))) * ((0.954 - 0.28 * (q - 0.28)) * ((0.954 - 0.28 * (q - 0.28)) - q))
        = n ^ 2 / si_LA n q * q ^ 2 * ((0.954 - 0.28 * (q - 0.28)) - 2 * q - 0 * 0 * ((0.954 - 0.28 * (q - 0.28)) - q)) * ((0.954 - 0.28 * (q - 0.28)) - (1 - (1 - 0.65) ^ 2 / (0.1 + (1 - 1.22 * 1.06 * 0.125 ^ 2) * (0.28 / (0.954 - 0.28)) + 1.97 * 0.65 * 0.1 * 0.28)) * ((1 - 0.406 * 1.06 * n ^ 2 - q * (2.066 + (1 - 1.46 * n) * ((1 - 0) * (1 - 2 * q / (0.954 - 0.28 * (q - 0.28))) + 1.3543 * n * q))) * (0.954 - 0.28 * (q - 0.28)))) := by
      have alg : ∀ X B D c F M : ℝ, D ≠ 0 → X * (B / D) * (1 - c * F) * (M * D) = X * B * (M - c * (F * M)) := by
        intro X B D c F M hD
        have e : B / D * D = B := div_mul_cancel₀ _ hD
        linear_combination (X * (1 - c * F) * M) * e
      rw [alg _ _ _ _ _ _ Nq.ne']
      ring
    have e2 : (0.385 + (2 - 0.65 - 2 * 0.25 * (1 - 0.65) / (0.1 + (1 - 1.22 * 1.06 * 0.125 ^ 2) * (0.28 / (0.954 - 0.28)) + 1.97 * 0.65 * 0.1 * 0.28)) * (n * 0.28) + (1 - 0.25 ^ 2 / (0.1 + (1 - 1.22 * 1.06 * 0.125 ^ 2) * (0.28 / (0.954 - 0.28)) + 1.97 * 0.65 * 0.1 * 0.28)) * (0.5 * n ^ 2)) * (1 - 0.406 * 1.06 * n ^ 2 - q * (2.066 + (1 - 1.46 * n) * ((1 - 0) * (1 - 2 * q / (0.954 - 0.28 * (q - 0.28))) + 1.3543 * n * q))) * ((0.954 - 0.28 * (q - 0.28)) * ((0.954 - 0.28 * (q - 0.28)) - q)) = (0.385 + (2 - 0.65 - 2 * 0.25 * (1 - 0.65) / (0.1 + (1 - 1.22 * 1.06 * 0.125 ^ 2) * (0.28 / (0.954 - 0.28)) + 1.97 * 0.65 * 0.1 * 0.28)) * (n * 0.28) + (1 - 0.25 ^ 2 / (0.1 + (1 - 1.22 * 1.06 * 0.125 ^ 2) * (0.28 / (0.954 - 0.28)) + 1.97 * 0.65 * 0.1 * 0.28)) * (0.5 * n ^ 2)) * ((1 - 0.406 * 1.06 * n ^ 2 - q * (2.066 + (1 - 1.46 * n) * ((1 - 0) * (1 - 2 * q / (0.954 - 0.28 * (q - 0.28))) + 1.3543 * n * q))) * (0.954 - 0.28 * (q - 0.28))) * (1 + 0 * 0) * ((0.954 - 0.28 * (q - 0.28)) - q) := by ring
    linarith

set_option maxHeartbeats 400000 in
/-- row 0, band B: the price test and the comparison on the smaller side -/
lemma s15_pc0B {n q : ℝ} (l0' : 0.125 ≤ n) (r0' : n ≤ 0.15) (qx : 0.28 ≤ q) (qQ : q ≤ 0.32) :
    n ^ 2 / si_LB n q * 0.5 * (((0.942 - 0.38 * (q - 0.28)) - 2 * q - 0 * 0 * ((0.942 - 0.38 * (q - 0.28)) - q)) / ((0.942 - 0.38 * (q - 0.28)) - q)) ≤ 1 ∧
    n ^ 2 / si_LB n q * q ^ 2 * ((0.942 - 0.38 * (q - 0.28)) - 2 * q - 0 * 0 * ((0.942 - 0.38 * (q - 0.28)) - q)) * ((0.942 - 0.38 * (q - 0.28)) - (1 - (1 - 0.65) ^ 2 / (0.125 + (1 - 1.22 * 1.06 * 0.15 ^ 2) * (0.28 / (0.942 - 0.28)) + 1.97 * 0.65 * 0.125 * 0.28)) * ((1 - 0.422 * 1.06 * n ^ 2) * (0.942 - 0.38 * (q - 0.28)) - q * (2.064 * (0.942 - 0.38 * (q - 0.28)) + (1 - 1.46 * n) * ((1 - 0) * ((0.942 - 0.38 * (q - 0.28)) - 2 * q) + 1.35 * n * q * (0.942 - 0.38 * (q - 0.28))))))
      < (0.375 + (2 - 0.65 - 2 * 0.268 * (1 - 0.65) / (0.125 + (1 - 1.22 * 1.06 * 0.15 ^ 2) * (0.28 / (0.942 - 0.28)) + 1.97 * 0.65 * 0.125 * 0.28)) * (n * 0.28) + (1 - 0.268 ^ 2 / (0.125 + (1 - 1.22 * 1.06 * 0.15 ^ 2) * (0.28 / (0.942 - 0.28)) + 1.97 * 0.65 * 0.125 * 0.28)) * (0.5 * n ^ 2)) * ((1 - 0.422 * 1.06 * n ^ 2) * (0.942 - 0.38 * (q - 0.28)) - q * (2.064 * (0.942 - 0.38 * (q - 0.28)) + (1 - 1.46 * n) * ((1 - 0) * ((0.942 - 0.38 * (q - 0.28)) - 2 * q) + 1.35 * n * q * (0.942 - 0.38 * (q - 0.28))))) * (1 + 0 * 0) * ((0.942 - 0.38 * (q - 0.28)) - q) := by
  have n0' : 0.10 ≤ n := le_trans (by norm_num) l0'
  have n1' : n ≤ 0.15 := r0'.trans (by norm_num)
  have np : 0 < n := by linarith
  have q0 : 0 < q := lt_of_lt_of_le (by norm_num) qx
  have eN : (0.942 - 0.38 * (q - 0.28)) = 1.0484 - 0.38 * q := by ring
  have Np : 0 < (0.942 - 0.38 * (q - 0.28)) := by linarith
  have Nq : 0 < (0.942 - 0.38 * (q - 0.28)) - q := by linarith
  have kq : 0 ≤ 1 - 2 * q / (1.0484 - 0.38 * q) := by
    rw [← eN, sub_nonneg, div_le_one Np]; linarith
  have Yga : exp 0.013 * n ^ 2 * 0.28 ^ 2 / si_LB n 0.28 ≤ 0.245 := (si_tabYB l0' r0').1
  have Ygc : exp 0.013 * n ^ 2 * 0.32 ^ 2 / si_LB n 0.32 ≤ 0.240 := (si_tabYB l0' r0').2.2.1
  have Lx : 0.28 ^ 2 / 0.245 * n ^ 2 ≤ si_LB n 0.28 := by
    have h := Yga
    rw [div_le_iff₀ (si_LB_pos _ _)] at h
    have e1 : (1:ℝ) ≤ exp 0.013 := one_le_exp (by norm_num)
    have m := mul_le_mul_of_nonneg_right e1 (show (0:ℝ) ≤ n ^ 2 * 0.28 ^ 2 from mul_nonneg (sq_nonneg _) (sq_nonneg _))
    rw [div_mul_eq_mul_div, div_le_iff₀ (by norm_num)]
    linarith
  obtain ⟨K, hK⟩ := s15_logB np
  have J0 : (0:ℝ) < (0.375 + (2 - 0.65 - 2 * 0.268 * (1 - 0.65) / (0.125 + (1 - 1.22 * 1.06 * 0.15 ^ 2) * (0.28 / (0.942 - 0.28)) + 1.97 * 0.65 * 0.125 * 0.28)) * (0.125 * 0.28) + (1 - 0.268 ^ 2 / (0.125 + (1 - 1.22 * 1.06 * 0.15 ^ 2) * (0.28 / (0.942 - 0.28)) + 1.97 * 0.65 * 0.125 * 0.28)) * (0.5 * 0.125 ^ 2)) := by
    have c1p : (0:ℝ) ≤ (2 - 0.65 - 2 * 0.268 * (1 - 0.65) / (0.125 + (1 - 1.22 * 1.06 * 0.15 ^ 2) * (0.28 / (0.942 - 0.28)) + 1.97 * 0.65 * 0.125 * 0.28)) := by norm_num
    have c2p : (0:ℝ) ≤ (1 - 0.268 ^ 2 / (0.125 + (1 - 1.22 * 1.06 * 0.15 ^ 2) * (0.28 / (0.942 - 0.28)) + 1.97 * 0.65 * 0.125 * 0.28)) := by norm_num
    have t1 := mul_nonneg c1p (show (0:ℝ) ≤ 0.125 * 0.28 from mul_nonneg (by norm_num) (by norm_num))
    have t2 := mul_nonneg c2p (show (0:ℝ) ≤ 0.5 * 0.125 ^ 2 from mul_nonneg (by norm_num) (sq_nonneg _))
    linarith
  have A' : (1 - 0.422 * 1.06 * 0.15 ^ 2) ≤ 1 - 0.422 * 1.06 * n ^ 2 := by
    have := pow_le_pow_left₀ np.le r0' 2
    linarith
  have k' : (1 - 1.46 * n) * (1 - 0) ≤ (1 - 0.125 * 1.46) := by linarith
  have m' : (1 - 1.46 * n) * 1.35 * n ≤ ((1 - 0.125 * 1.46) * 1.35 * 0.15) := by
    have D1 : 1 - 1.46 * n ≤ 1 - 0.125 * 1.46 := by linarith
    have := mul_le_mul (mul_le_mul_of_nonneg_right D1 (show (0:ℝ) ≤ 1.35 by norm_num)) r0' np.le (by norm_num)
    linarith
  have k1 : 0 ≤ q * (1 - 2 * q / ((1.0484) - 0.38 * q)) := mul_nonneg q0.le kq
  have Fle : s15_Fr (1 - 0.422 * 1.06 * 0.15 ^ 2) 2.064 (1 - 0.125 * 1.46) ((1 - 0.125 * 1.46) * 1.35 * 0.15) 1.0484 0.38 q ≤ (1 - 0.422 * 1.06 * n ^ 2 - q * (2.064 + (1 - 1.46 * n) * ((1 - 0) * (1 - 2 * q / (0.942 - 0.38 * (q - 0.28))) + 1.35 * n * q))) := by
    have t1 := mul_le_mul_of_nonneg_right k' k1
    have t2 := mul_le_mul_of_nonneg_right m' (sq_nonneg q)
    rw [eN]
    unfold s15_Fr
    linarith
  have Jle : (0.375 + (2 - 0.65 - 2 * 0.268 * (1 - 0.65) / (0.125 + (1 - 1.22 * 1.06 * 0.15 ^ 2) * (0.28 / (0.942 - 0.28)) + 1.97 * 0.65 * 0.125 * 0.28)) * (0.125 * 0.28) + (1 - 0.268 ^ 2 / (0.125 + (1 - 1.22 * 1.06 * 0.15 ^ 2) * (0.28 / (0.942 - 0.28)) + 1.97 * 0.65 * 0.125 * 0.28)) * (0.5 * 0.125 ^ 2)) ≤ (0.375 + (2 - 0.65 - 2 * 0.268 * (1 - 0.65) / (0.125 + (1 - 1.22 * 1.06 * 0.15 ^ 2) * (0.28 / (0.942 - 0.28)) + 1.97 * 0.65 * 0.125 * 0.28)) * (n * 0.28) + (1 - 0.268 ^ 2 / (0.125 + (1 - 1.22 * 1.06 * 0.15 ^ 2) * (0.28 / (0.942 - 0.28)) + 1.97 * 0.65 * 0.125 * 0.28)) * (0.5 * n ^ 2)) := by
    have a1 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right l0' (show (0:ℝ) ≤ 0.28 by norm_num))
      (show (0:ℝ) ≤ (2 - 0.65 - 2 * 0.268 * (1 - 0.65) / (0.125 + (1 - 1.22 * 1.06 * 0.15 ^ 2) * (0.28 / (0.942 - 0.28)) + 1.97 * 0.65 * 0.125 * 0.28)) by norm_num)
    have a2 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by norm_num) l0' 2)
      (show (0:ℝ) ≤ 0.5 by norm_num)) (show (0:ℝ) ≤ (1 - 0.268 ^ 2 / (0.125 + (1 - 1.22 * 1.06 * 0.15 ^ 2) * (0.28 / (0.942 - 0.28)) + 1.97 * 0.65 * 0.125 * 0.28)) by norm_num)
    linarith

  have ea : 0.245 * ((1.0484 * (1 - 0) - (0.38 * (1 - 0) + 2 - 0) * 0.28) / (1.0484 - (0.38 + 1) * 0.28))
      * (1 - (1 - (1 - 0.65) ^ 2 / (0.125 + (1 - 1.22 * 1.06 * 0.15 ^ 2) * (0.28 / (0.942 - 0.28)) + 1.97 * 0.65 * 0.125 * 0.28)) * s15_Fr (1 - 0.422 * 1.06 * 0.15 ^ 2) 2.064 (1 - 0.125 * 1.46) ((1 - 0.125 * 1.46) * 1.35 * 0.15) 1.0484 0.38 0.28) * 1.020
      < (0.375 + (2 - 0.65 - 2 * 0.268 * (1 - 0.65) / (0.125 + (1 - 1.22 * 1.06 * 0.15 ^ 2) * (0.28 / (0.942 - 0.28)) + 1.97 * 0.65 * 0.125 * 0.28)) * (0.125 * 0.28) + (1 - 0.268 ^ 2 / (0.125 + (1 - 1.22 * 1.06 * 0.15 ^ 2) * (0.28 / (0.942 - 0.28)) + 1.97 * 0.65 * 0.125 * 0.28)) * (0.5 * 0.125 ^ 2)) * s15_Fr (1 - 0.422 * 1.06 * 0.15 ^ 2) 2.064 (1 - 0.125 * 1.46) ((1 - 0.125 * 1.46) * 1.35 * 0.15) 1.0484 0.38 0.28 := by
    unfold s15_Fr; norm_num
  have ec : 0.240 * ((1.0484 * (1 - 0) - (0.38 * (1 - 0) + 2 - 0) * 0.32) / (1.0484 - (0.38 + 1) * 0.32))
      * (1 - (1 - (1 - 0.65) ^ 2 / (0.125 + (1 - 1.22 * 1.06 * 0.15 ^ 2) * (0.28 / (0.942 - 0.28)) + 1.97 * 0.65 * 0.125 * 0.28)) * s15_Fr (1 - 0.422 * 1.06 * 0.15 ^ 2) 2.064 (1 - 0.125 * 1.46) ((1 - 0.125 * 1.46) * 1.35 * 0.15) 1.0484 0.38 0.32) * 1.020
      < (0.375 + (2 - 0.65 - 2 * 0.268 * (1 - 0.65) / (0.125 + (1 - 1.22 * 1.06 * 0.15 ^ 2) * (0.28 / (0.942 - 0.28)) + 1.97 * 0.65 * 0.125 * 0.28)) * (0.125 * 0.28) + (1 - 0.268 ^ 2 / (0.125 + (1 - 1.22 * 1.06 * 0.15 ^ 2) * (0.28 / (0.942 - 0.28)) + 1.97 * 0.65 * 0.125 * 0.28)) * (0.5 * 0.125 ^ 2)) * s15_Fr (1 - 0.422 * 1.06 * 0.15 ^ 2) 2.064 (1 - 0.125 * 1.46) ((1 - 0.125 * 1.46) * 1.35 * 0.15) 1.0484 0.38 0.32 := by
    unfold s15_Fr; norm_num
  have C0 : (1.103:ℝ) ≤ (2.2:ℝ) ^ n := by
    have h : (1.103:ℝ) ≤ (2.2:ℝ) ^ (((1:ℕ):ℝ) / (8:ℕ)) :=
      s15_le_rp (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    refine h.trans (rpow_le_rpow_of_exponent_le (by norm_num) ?_)
    refine le_trans (le_of_eq (by norm_num)) l0'
  have main := s15_piece (L := si_LB n) (n := n) (n0 := 0.13) (K := K) (q := q) (a := 0.28) (c := 0.32)
    (A := (1 - 0.422 * 1.06 * 0.15 ^ 2)) (H := 2.064) (κ := (1 - 0.125 * 1.46)) (μ := ((1 - 0.125 * 1.46) * 1.35 * 0.15)) (N0 := 1.0484) (s := 0.38) (e := 0) (c0 := (1 - (1 - 0.65) ^ 2 / (0.125 + (1 - 1.22 * 1.06 * 0.15 ^ 2) * (0.28 / (0.942 - 0.28)) + 1.97 * 0.65 * 0.125 * 0.28)))
    (J := (0.375 + (2 - 0.65 - 2 * 0.268 * (1 - 0.65) / (0.125 + (1 - 1.22 * 1.06 * 0.15 ^ 2) * (0.28 / (0.942 - 0.28)) + 1.97 * 0.65 * 0.125 * 0.28)) * (0.125 * 0.28) + (1 - 0.268 ^ 2 / (0.125 + (1 - 1.22 * 1.06 * 0.15 ^ 2) * (0.28 / (0.942 - 0.28)) + 1.97 * 0.65 * 0.125 * 0.28)) * (0.5 * 0.125 ^ 2))) (MF := 16) (M := 86) (ρ := 0.29) (E0 := 0.013) (Fac := 1.020) (Ya := 0.245) (Yc := 0.240)
    (C := 1.103) (l := 0.125) (n0b := 1.04) (κm := 0.8175) (μm := 0.165544) (v := 0.326) (F1b := 1.67) (Fm := 4.52)
    (Fu := 0.413)
    n0' n1' (by norm_num) (by norm_num) l0' (by rw [div_le_iff₀ np]; linarith) (by norm_num) (by norm_num) (by norm_num) qx
    (qQ.trans (by norm_num)) (fun x => si_LB_pos _ _) hK (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num)
    (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) C0 (by norm_num) (by norm_num) (by norm_num)
    (by
      have h : log 1.33194 ≤ 0.29 := si_lub (by norm_num) (by norm_num)
      rw [← log_div (by norm_num) (by norm_num)]
      exact (log_le_log (by norm_num) (by norm_num)).trans h)
    (by
      have h : (0.01472 : ℝ) ≤ log 1.020 := si_llb (by norm_num) (by norm_num)
      exact le_trans (by norm_num) h)
    (by norm_num) J0 Yga Ygc ea ec
  obtain ⟨Fp, ineq⟩ := main
  have eB : 1.0484 * (1 - 0) - (0.38 * (1 - 0) + 2 - 0) * q = ((0.942 - 0.38 * (q - 0.28)) - 2 * q - 0 * 0 * ((0.942 - 0.38 * (q - 0.28)) - q)) := by ring
  have eD : 1.0484 - (0.38 + 1) * q = (0.942 - 0.38 * (q - 0.28)) - q := by ring
  rw [eB, eD] at ineq
  have Lp := si_LB_pos n q
  have mono := si_monoB l0' r0' (show 0.28 ∈ Set.Icc (0.28:ℝ) 0.429 by constructor <;> norm_num)
    (show q ∈ Set.Icc (0.28:ℝ) 0.429 from ⟨le_trans (by norm_num) qx, qQ.trans (by norm_num)⟩) qx
  have Kp : 0 < ((0.942 - 0.38 * (q - 0.28)) - 2 * q - 0 * 0 * ((0.942 - 0.38 * (q - 0.28)) - q)) := by
    rw [← eB]
    have := mul_le_mul_of_nonneg_left qQ (show (0:ℝ) ≤ 0.38 * (1 - 0) + 2 - 0 by norm_num)
    norm_num at this ⊢
    linarith
  constructor
  · have K1 : 0.5 * (((0.942 - 0.38 * (q - 0.28)) - 2 * q - 0 * 0 * ((0.942 - 0.38 * (q - 0.28)) - q)) / ((0.942 - 0.38 * (q - 0.28)) - q)) ≤ 0.28 ^ 2 / 0.245 := by
      rw [← mul_div_assoc, div_le_iff₀ Nq]
      norm_num
      linarith
    have m := mul_le_mul_of_nonneg_left K1 (sq_nonneg n)
    have e1 : n ^ 2 / si_LB n q * 0.5 * (((0.942 - 0.38 * (q - 0.28)) - 2 * q - 0 * 0 * ((0.942 - 0.38 * (q - 0.28)) - q)) / ((0.942 - 0.38 * (q - 0.28)) - q))
        = n ^ 2 * (0.5 * (((0.942 - 0.38 * (q - 0.28)) - 2 * q - 0 * 0 * ((0.942 - 0.38 * (q - 0.28)) - q)) / ((0.942 - 0.38 * (q - 0.28)) - q))) / si_LB n q := by ring
    rw [e1, div_le_one Lp]
    linarith
  · have Fn : 0 < (1 - 0.422 * 1.06 * n ^ 2 - q * (2.064 + (1 - 1.46 * n) * ((1 - 0) * (1 - 2 * q / (0.942 - 0.38 * (q - 0.28))) + 1.35 * n * q))) := lt_of_lt_of_le Fp Fle
    have J1 := mul_le_mul Jle Fle Fp.le (le_trans J0.le Jle)
    have Lc : 1 - (1 - (1 - 0.65) ^ 2 / (0.125 + (1 - 1.22 * 1.06 * 0.15 ^ 2) * (0.28 / (0.942 - 0.28)) + 1.97 * 0.65 * 0.125 * 0.28)) * (1 - 0.422 * 1.06 * n ^ 2 - q * (2.064 + (1 - 1.46 * n) * ((1 - 0) * (1 - 2 * q / (0.942 - 0.38 * (q - 0.28))) + 1.35 * n * q))) ≤ 1 - (1 - (1 - 0.65) ^ 2 / (0.125 + (1 - 1.22 * 1.06 * 0.15 ^ 2) * (0.28 / (0.942 - 0.28)) + 1.97 * 0.65 * 0.125 * 0.28)) * s15_Fr (1 - 0.422 * 1.06 * 0.15 ^ 2) 2.064 (1 - 0.125 * 1.46) ((1 - 0.125 * 1.46) * 1.35 * 0.15) 1.0484 0.38 q := sub_le_sub_left (mul_le_mul_of_nonneg_left Fle (by norm_num : (0:ℝ) ≤ (1 - (1 - 0.65) ^ 2 / (0.125 + (1 - 1.22 * 1.06 * 0.15 ^ 2) * (0.28 / (0.942 - 0.28)) + 1.97 * 0.65 * 0.125 * 0.28)))) 1
    have XB : 0 ≤ n ^ 2 * q ^ 2 / si_LB n q * (((0.942 - 0.38 * (q - 0.28)) - 2 * q - 0 * 0 * ((0.942 - 0.38 * (q - 0.28)) - q)) / ((0.942 - 0.38 * (q - 0.28)) - q)) :=
      mul_nonneg (div_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _)) Lp.le) (div_nonneg Kp.le Nq.le)
    have main := ((mul_le_mul_of_nonneg_left Lc XB).trans_lt ineq).trans_le J1
    have eF : (1 - 0.422 * 1.06 * n ^ 2 - q * (2.064 + (1 - 1.46 * n) * ((1 - 0) * (1 - 2 * q / (0.942 - 0.38 * (q - 0.28))) + 1.35 * n * q))) * (0.942 - 0.38 * (q - 0.28)) = ((1 - 0.422 * 1.06 * n ^ 2) * (0.942 - 0.38 * (q - 0.28)) - q * (2.064 * (0.942 - 0.38 * (q - 0.28)) + (1 - 1.46 * n) * ((1 - 0) * ((0.942 - 0.38 * (q - 0.28)) - 2 * q) + 1.35 * n * q * (0.942 - 0.38 * (q - 0.28))))) := by
      have e : 2 * q / (0.942 - 0.38 * (q - 0.28)) * (0.942 - 0.38 * (q - 0.28)) = 2 * q := div_mul_cancel₀ _ Np.ne'
      linear_combination (-(q * (1 - 1.46 * n) * (1 - 0))) * (-e)
    rw [← eF]
    have m := mul_lt_mul_of_pos_right main (mul_pos Np Nq)
    have e1 : n ^ 2 * q ^ 2 / si_LB n q * (((0.942 - 0.38 * (q - 0.28)) - 2 * q - 0 * 0 * ((0.942 - 0.38 * (q - 0.28)) - q)) / ((0.942 - 0.38 * (q - 0.28)) - q)) * (1 - (1 - (1 - 0.65) ^ 2 / (0.125 + (1 - 1.22 * 1.06 * 0.15 ^ 2) * (0.28 / (0.942 - 0.28)) + 1.97 * 0.65 * 0.125 * 0.28)) * (1 - 0.422 * 1.06 * n ^ 2 - q * (2.064 + (1 - 1.46 * n) * ((1 - 0) * (1 - 2 * q / (0.942 - 0.38 * (q - 0.28))) + 1.35 * n * q)))) * ((0.942 - 0.38 * (q - 0.28)) * ((0.942 - 0.38 * (q - 0.28)) - q))
        = n ^ 2 / si_LB n q * q ^ 2 * ((0.942 - 0.38 * (q - 0.28)) - 2 * q - 0 * 0 * ((0.942 - 0.38 * (q - 0.28)) - q)) * ((0.942 - 0.38 * (q - 0.28)) - (1 - (1 - 0.65) ^ 2 / (0.125 + (1 - 1.22 * 1.06 * 0.15 ^ 2) * (0.28 / (0.942 - 0.28)) + 1.97 * 0.65 * 0.125 * 0.28)) * ((1 - 0.422 * 1.06 * n ^ 2 - q * (2.064 + (1 - 1.46 * n) * ((1 - 0) * (1 - 2 * q / (0.942 - 0.38 * (q - 0.28))) + 1.35 * n * q))) * (0.942 - 0.38 * (q - 0.28)))) := by
      have alg : ∀ X B D c F M : ℝ, D ≠ 0 → X * (B / D) * (1 - c * F) * (M * D) = X * B * (M - c * (F * M)) := by
        intro X B D c F M hD
        have e : B / D * D = B := div_mul_cancel₀ _ hD
        linear_combination (X * (1 - c * F) * M) * e
      rw [alg _ _ _ _ _ _ Nq.ne']
      ring
    have e2 : (0.375 + (2 - 0.65 - 2 * 0.268 * (1 - 0.65) / (0.125 + (1 - 1.22 * 1.06 * 0.15 ^ 2) * (0.28 / (0.942 - 0.28)) + 1.97 * 0.65 * 0.125 * 0.28)) * (n * 0.28) + (1 - 0.268 ^ 2 / (0.125 + (1 - 1.22 * 1.06 * 0.15 ^ 2) * (0.28 / (0.942 - 0.28)) + 1.97 * 0.65 * 0.125 * 0.28)) * (0.5 * n ^ 2)) * (1 - 0.422 * 1.06 * n ^ 2 - q * (2.064 + (1 - 1.46 * n) * ((1 - 0) * (1 - 2 * q / (0.942 - 0.38 * (q - 0.28))) + 1.35 * n * q))) * ((0.942 - 0.38 * (q - 0.28)) * ((0.942 - 0.38 * (q - 0.28)) - q)) = (0.375 + (2 - 0.65 - 2 * 0.268 * (1 - 0.65) / (0.125 + (1 - 1.22 * 1.06 * 0.15 ^ 2) * (0.28 / (0.942 - 0.28)) + 1.97 * 0.65 * 0.125 * 0.28)) * (n * 0.28) + (1 - 0.268 ^ 2 / (0.125 + (1 - 1.22 * 1.06 * 0.15 ^ 2) * (0.28 / (0.942 - 0.28)) + 1.97 * 0.65 * 0.125 * 0.28)) * (0.5 * n ^ 2)) * ((1 - 0.422 * 1.06 * n ^ 2 - q * (2.064 + (1 - 1.46 * n) * ((1 - 0) * (1 - 2 * q / (0.942 - 0.38 * (q - 0.28))) + 1.35 * n * q))) * (0.942 - 0.38 * (q - 0.28))) * (1 + 0 * 0) * ((0.942 - 0.38 * (q - 0.28)) - q) := by ring
    linarith

set_option maxHeartbeats 400000 in
/-- row 1, band A: the price test and the comparison on the smaller side -/
lemma s15_pc1A {n q : ℝ} (l0' : 0.1 ≤ n) (r0' : n ≤ 0.125) (qx : 0.32 ≤ q) (qQ : q ≤ 0.37) :
    n ^ 2 / si_LA n q * 0.85 * (((0.945 - 0.32 * (q - 0.32)) - 2 * q - 0 * 0 * ((0.945 - 0.32 * (q - 0.32)) - q)) / ((0.945 - 0.32 * (q - 0.32)) - q)) ≤ 1 ∧
    n ^ 2 / si_LA n q * q ^ 2 * ((0.945 - 0.32 * (q - 0.32)) - 2 * q - 0 * 0 * ((0.945 - 0.32 * (q - 0.32)) - q)) * ((0.945 - 0.32 * (q - 0.32)) - (1 - (1 - 0.55) ^ 2 / (0.1 + (1 - 1.22 * 2.05 * 0.125 ^ 2) * (0.32 / (0.945 - 0.32)) + 1.97 * 0.55 * 0.1 * 0.32)) * ((1 - 0.406 * 2.05 * n ^ 2) * (0.945 - 0.32 * (q - 0.32)) - q * (2.066 * (0.945 - 0.32 * (q - 0.32)) + (1 - 1.57 * n) * ((1 - 0) * ((0.945 - 0.32 * (q - 0.32)) - 2 * q) + 1.001 * n * q * (0.945 - 0.32 * (q - 0.32))))))
      < (0.385 + (2 - 0.55 - 2 * 0.25 * (1 - 0.55) / (0.1 + (1 - 1.22 * 2.05 * 0.125 ^ 2) * (0.32 / (0.945 - 0.32)) + 1.97 * 0.55 * 0.1 * 0.32)) * (n * 0.32) + (1 - 0.25 ^ 2 / (0.1 + (1 - 1.22 * 2.05 * 0.125 ^ 2) * (0.32 / (0.945 - 0.32)) + 1.97 * 0.55 * 0.1 * 0.32)) * (0.85 * n ^ 2)) * ((1 - 0.406 * 2.05 * n ^ 2) * (0.945 - 0.32 * (q - 0.32)) - q * (2.066 * (0.945 - 0.32 * (q - 0.32)) + (1 - 1.57 * n) * ((1 - 0) * ((0.945 - 0.32 * (q - 0.32)) - 2 * q) + 1.001 * n * q * (0.945 - 0.32 * (q - 0.32))))) * (1 + 0 * 0) * ((0.945 - 0.32 * (q - 0.32)) - q) := by
  have n0' : 0.10 ≤ n := le_trans (by norm_num) l0'
  have n1' : n ≤ 0.15 := r0'.trans (by norm_num)
  have np : 0 < n := by linarith
  have q0 : 0 < q := lt_of_lt_of_le (by norm_num) qx
  have eN : (0.945 - 0.32 * (q - 0.32)) = 1.0474 - 0.32 * q := by ring
  have Np : 0 < (0.945 - 0.32 * (q - 0.32)) := by linarith
  have Nq : 0 < (0.945 - 0.32 * (q - 0.32)) - q := by linarith
  have kq : 0 ≤ 1 - 2 * q / (1.0474 - 0.32 * q) := by
    rw [← eN, sub_nonneg, div_le_one Np]; linarith
  have Yga : exp 0.013 * n ^ 2 * 0.32 ^ 2 / si_LA n 0.32 ≤ 0.221 := (si_tabYA n0' r0').2.2.1
  have Ygc : exp 0.013 * n ^ 2 * 0.37 ^ 2 / si_LA n 0.37 ≤ 0.176 := (si_tabYA n0' r0').2.2.2.2.2.2
  have Lx : 0.32 ^ 2 / 0.221 * n ^ 2 ≤ si_LA n 0.32 := by
    have h := Yga
    rw [div_le_iff₀ (si_LA_pos _ _)] at h
    have e1 : (1:ℝ) ≤ exp 0.013 := one_le_exp (by norm_num)
    have m := mul_le_mul_of_nonneg_right e1 (show (0:ℝ) ≤ n ^ 2 * 0.32 ^ 2 from mul_nonneg (sq_nonneg _) (sq_nonneg _))
    rw [div_mul_eq_mul_div, div_le_iff₀ (by norm_num)]
    linarith
  obtain ⟨K, hK⟩ := s15_logA np
  have J0 : (0:ℝ) < (0.385 + (2 - 0.55 - 2 * 0.25 * (1 - 0.55) / (0.1 + (1 - 1.22 * 2.05 * 0.125 ^ 2) * (0.32 / (0.945 - 0.32)) + 1.97 * 0.55 * 0.1 * 0.32)) * (n * 0.32) + (1 - 0.25 ^ 2 / (0.1 + (1 - 1.22 * 2.05 * 0.125 ^ 2) * (0.32 / (0.945 - 0.32)) + 1.97 * 0.55 * 0.1 * 0.32)) * (0.85 * n ^ 2)) := by
    have c1p : (0:ℝ) ≤ (2 - 0.55 - 2 * 0.25 * (1 - 0.55) / (0.1 + (1 - 1.22 * 2.05 * 0.125 ^ 2) * (0.32 / (0.945 - 0.32)) + 1.97 * 0.55 * 0.1 * 0.32)) := by norm_num
    have c2p : (0:ℝ) ≤ (1 - 0.25 ^ 2 / (0.1 + (1 - 1.22 * 2.05 * 0.125 ^ 2) * (0.32 / (0.945 - 0.32)) + 1.97 * 0.55 * 0.1 * 0.32)) := by norm_num
    have t1 := mul_nonneg c1p (show (0:ℝ) ≤ n * 0.32 from mul_nonneg np.le (by norm_num))
    have t2 := mul_nonneg c2p (show (0:ℝ) ≤ 0.85 * n ^ 2 from mul_nonneg (by norm_num) (sq_nonneg _))
    linarith
  have Feq : s15_Fr (1 - 0.406 * 2.05 * n ^ 2) 2.066 ((1 - 1.57 * n) * (1 - 0)) ((1 - 1.57 * n) * 1.001 * n) 1.0474 0.32 q = (1 - 0.406 * 2.05 * n ^ 2 - q * (2.066 + (1 - 1.57 * n) * ((1 - 0) * (1 - 2 * q / (0.945 - 0.32 * (q - 0.32))) + 1.001 * n * q))) := by
    rw [eN]
    unfold s15_Fr
    ring
  have Fle := Feq.le
  have Jle : (0.385 + (2 - 0.55 - 2 * 0.25 * (1 - 0.55) / (0.1 + (1 - 1.22 * 2.05 * 0.125 ^ 2) * (0.32 / (0.945 - 0.32)) + 1.97 * 0.55 * 0.1 * 0.32)) * (n * 0.32) + (1 - 0.25 ^ 2 / (0.1 + (1 - 1.22 * 2.05 * 0.125 ^ 2) * (0.32 / (0.945 - 0.32)) + 1.97 * 0.55 * 0.1 * 0.32)) * (0.85 * n ^ 2)) ≤ (0.385 + (2 - 0.55 - 2 * 0.25 * (1 - 0.55) / (0.1 + (1 - 1.22 * 2.05 * 0.125 ^ 2) * (0.32 / (0.945 - 0.32)) + 1.97 * 0.55 * 0.1 * 0.32)) * (n * 0.32) + (1 - 0.25 ^ 2 / (0.1 + (1 - 1.22 * 2.05 * 0.125 ^ 2) * (0.32 / (0.945 - 0.32)) + 1.97 * 0.55 * 0.1 * 0.32)) * (0.85 * n ^ 2)) := le_rfl
  have D1 : 0 ≤ 1 - 1.57 * n := by linarith
  have kk : ((1 - 1.57 * n) * (1 - 0)) ≤ 0.843 := by linarith
  have k0 : 0 ≤ ((1 - 1.57 * n) * (1 - 0)) := mul_nonneg D1 (by norm_num)
  have m0 : 0 ≤ ((1 - 1.57 * n) * 1.001 * n) := mul_nonneg (mul_nonneg D1 (by norm_num)) np.le
  have mm : ((1 - 1.57 * n) * 1.001 * n) ≤ 0.10057 := by
    have p := mul_nonneg (sub_nonneg.2 l0') (sub_nonneg.2 r0')
    have := sq_nonneg (n - 0.1)
    have := sq_nonneg (n - 0.125)
    nlinarith only [l0', r0', p]
  have ea : 0.221 * ((1.0474 * (1 - 0) - (0.32 * (1 - 0) + 2 - 0) * 0.32) / (1.0474 - (0.32 + 1) * 0.32))
      * (1 - (1 - (1 - 0.55) ^ 2 / (0.1 + (1 - 1.22 * 2.05 * 0.125 ^ 2) * (0.32 / (0.945 - 0.32)) + 1.97 * 0.55 * 0.1 * 0.32)) * s15_Fr (1 - 0.406 * 2.05 * n ^ 2) 2.066 ((1 - 1.57 * n) * (1 - 0)) ((1 - 1.57 * n) * 1.001 * n) 1.0474 0.32 0.32) * 1.050
      < (0.385 + (2 - 0.55 - 2 * 0.25 * (1 - 0.55) / (0.1 + (1 - 1.22 * 2.05 * 0.125 ^ 2) * (0.32 / (0.945 - 0.32)) + 1.97 * 0.55 * 0.1 * 0.32)) * (n * 0.32) + (1 - 0.25 ^ 2 / (0.1 + (1 - 1.22 * 2.05 * 0.125 ^ 2) * (0.32 / (0.945 - 0.32)) + 1.97 * 0.55 * 0.1 * 0.32)) * (0.85 * n ^ 2)) * s15_Fr (1 - 0.406 * 2.05 * n ^ 2) 2.066 ((1 - 1.57 * n) * (1 - 0)) ((1 - 1.57 * n) * 1.001 * n) 1.0474 0.32 0.32 := by
    have p := mul_nonneg (sub_nonneg.2 l0') (sub_nonneg.2 r0')
    have p1 := mul_nonneg p np.le
    have p2 := mul_nonneg p (sq_nonneg n)
    unfold s15_Fr
    norm_num
    nlinarith only [l0', r0', p, p1, p2]
  have ec : 0.176 * ((1.0474 * (1 - 0) - (0.32 * (1 - 0) + 2 - 0) * 0.37) / (1.0474 - (0.32 + 1) * 0.37))
      * (1 - (1 - (1 - 0.55) ^ 2 / (0.1 + (1 - 1.22 * 2.05 * 0.125 ^ 2) * (0.32 / (0.945 - 0.32)) + 1.97 * 0.55 * 0.1 * 0.32)) * s15_Fr (1 - 0.406 * 2.05 * n ^ 2) 2.066 ((1 - 1.57 * n) * (1 - 0)) ((1 - 1.57 * n) * 1.001 * n) 1.0474 0.32 0.37) * 1.050
      < (0.385 + (2 - 0.55 - 2 * 0.25 * (1 - 0.55) / (0.1 + (1 - 1.22 * 2.05 * 0.125 ^ 2) * (0.32 / (0.945 - 0.32)) + 1.97 * 0.55 * 0.1 * 0.32)) * (n * 0.32) + (1 - 0.25 ^ 2 / (0.1 + (1 - 1.22 * 2.05 * 0.125 ^ 2) * (0.32 / (0.945 - 0.32)) + 1.97 * 0.55 * 0.1 * 0.32)) * (0.85 * n ^ 2)) * s15_Fr (1 - 0.406 * 2.05 * n ^ 2) 2.066 ((1 - 1.57 * n) * (1 - 0)) ((1 - 1.57 * n) * 1.001 * n) 1.0474 0.32 0.37 := by
    have p := mul_nonneg (sub_nonneg.2 l0') (sub_nonneg.2 r0')
    have p1 := mul_nonneg p np.le
    have p2 := mul_nonneg p (sq_nonneg n)
    unfold s15_Fr
    norm_num
    nlinarith only [l0', r0', p, p1, p2]
  have C0 : (1.082:ℝ) ≤ (2.2:ℝ) ^ n := by
    have h : (1.082:ℝ) ≤ (2.2:ℝ) ^ (((1:ℕ):ℝ) / (10:ℕ)) :=
      s15_le_rp (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    refine h.trans (rpow_le_rpow_of_exponent_le (by norm_num) ?_)
    refine le_trans (le_of_eq (by norm_num)) l0'
  have main := s15_piece (L := si_LA n) (n := n) (n0 := n) (K := K) (q := q) (a := 0.32) (c := 0.37)
    (A := (1 - 0.406 * 2.05 * n ^ 2)) (H := 2.066) (κ := ((1 - 1.57 * n) * (1 - 0))) (μ := ((1 - 1.57 * n) * 1.001 * n)) (N0 := 1.0474) (s := 0.32) (e := 0) (c0 := (1 - (1 - 0.55) ^ 2 / (0.1 + (1 - 1.22 * 2.05 * 0.125 ^ 2) * (0.32 / (0.945 - 0.32)) + 1.97 * 0.55 * 0.1 * 0.32)))
    (J := (0.385 + (2 - 0.55 - 2 * 0.25 * (1 - 0.55) / (0.1 + (1 - 1.22 * 2.05 * 0.125 ^ 2) * (0.32 / (0.945 - 0.32)) + 1.97 * 0.55 * 0.1 * 0.32)) * (n * 0.32) + (1 - 0.25 ^ 2 / (0.1 + (1 - 1.22 * 2.05 * 0.125 ^ 2) * (0.32 / (0.945 - 0.32)) + 1.97 * 0.55 * 0.1 * 0.32)) * (0.85 * n ^ 2))) (MF := 9) (M := 72) (ρ := 0.56) (E0 := 0.013) (Fac := 1.050) (Ya := 0.221) (Yc := 0.176)
    (C := 1.082) (l := 0.1) (n0b := 1) (κm := 0.843) (μm := 0.10057) (v := 0.225) (F1b := 1.48) (Fm := 4.62)
    (Fu := 0.331)
    n0' n1' np.le (by norm_num) l0' (le_of_eq (div_self np.ne')) (by norm_num) (by norm_num) (by norm_num) qx
    (qQ.trans (by norm_num)) (fun x => si_LA_pos _ _) hK (by norm_num) (by norm_num) k0 kk m0 mm
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by have := pow_le_pow_left₀ np.le r0' 2; norm_num at this ⊢; linarith)
    (by have := pow_le_pow_left₀ (by norm_num) l0' 2; norm_num at this ⊢; linarith)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) C0 (by norm_num) (by norm_num) (by norm_num)
    (by
      have h : log 1.61376 ≤ 0.56 := si_lub (by norm_num) (by norm_num)
      rw [← log_div (by norm_num) (by norm_num)]
      exact (log_le_log (by norm_num) (by norm_num)).trans h)
    (by
      have h : (0.0487 : ℝ) ≤ log 1.050 := si_llb (by norm_num) (by norm_num)
      exact le_trans (by norm_num) h)
    (by norm_num) J0 Yga Ygc ea ec
  obtain ⟨Fp, ineq⟩ := main
  have eB : 1.0474 * (1 - 0) - (0.32 * (1 - 0) + 2 - 0) * q = ((0.945 - 0.32 * (q - 0.32)) - 2 * q - 0 * 0 * ((0.945 - 0.32 * (q - 0.32)) - q)) := by ring
  have eD : 1.0474 - (0.32 + 1) * q = (0.945 - 0.32 * (q - 0.32)) - q := by ring
  rw [eB, eD] at ineq
  have Lp := si_LA_pos n q
  have mono := si_monoA n0' r0' (show 0.32 ∈ Set.Icc (0.28:ℝ) 0.429 by constructor <;> norm_num)
    (show q ∈ Set.Icc (0.28:ℝ) 0.429 from ⟨le_trans (by norm_num) qx, qQ.trans (by norm_num)⟩) qx
  have Kp : 0 < ((0.945 - 0.32 * (q - 0.32)) - 2 * q - 0 * 0 * ((0.945 - 0.32 * (q - 0.32)) - q)) := by
    rw [← eB]
    have := mul_le_mul_of_nonneg_left qQ (show (0:ℝ) ≤ 0.32 * (1 - 0) + 2 - 0 by norm_num)
    norm_num at this ⊢
    linarith
  constructor
  · have K1 : 0.85 * (((0.945 - 0.32 * (q - 0.32)) - 2 * q - 0 * 0 * ((0.945 - 0.32 * (q - 0.32)) - q)) / ((0.945 - 0.32 * (q - 0.32)) - q)) ≤ 0.32 ^ 2 / 0.221 := by
      rw [← mul_div_assoc, div_le_iff₀ Nq]
      norm_num
      linarith
    have m := mul_le_mul_of_nonneg_left K1 (sq_nonneg n)
    have e1 : n ^ 2 / si_LA n q * 0.85 * (((0.945 - 0.32 * (q - 0.32)) - 2 * q - 0 * 0 * ((0.945 - 0.32 * (q - 0.32)) - q)) / ((0.945 - 0.32 * (q - 0.32)) - q))
        = n ^ 2 * (0.85 * (((0.945 - 0.32 * (q - 0.32)) - 2 * q - 0 * 0 * ((0.945 - 0.32 * (q - 0.32)) - q)) / ((0.945 - 0.32 * (q - 0.32)) - q))) / si_LA n q := by ring
    rw [e1, div_le_one Lp]
    linarith
  · have Fn : 0 < (1 - 0.406 * 2.05 * n ^ 2 - q * (2.066 + (1 - 1.57 * n) * ((1 - 0) * (1 - 2 * q / (0.945 - 0.32 * (q - 0.32))) + 1.001 * n * q))) := lt_of_lt_of_le Fp Fle
    have J1 := mul_le_mul Jle Fle Fp.le (le_trans J0.le Jle)
    have Lc : 1 - (1 - (1 - 0.55) ^ 2 / (0.1 + (1 - 1.22 * 2.05 * 0.125 ^ 2) * (0.32 / (0.945 - 0.32)) + 1.97 * 0.55 * 0.1 * 0.32)) * (1 - 0.406 * 2.05 * n ^ 2 - q * (2.066 + (1 - 1.57 * n) * ((1 - 0) * (1 - 2 * q / (0.945 - 0.32 * (q - 0.32))) + 1.001 * n * q))) ≤ 1 - (1 - (1 - 0.55) ^ 2 / (0.1 + (1 - 1.22 * 2.05 * 0.125 ^ 2) * (0.32 / (0.945 - 0.32)) + 1.97 * 0.55 * 0.1 * 0.32)) * s15_Fr (1 - 0.406 * 2.05 * n ^ 2) 2.066 ((1 - 1.57 * n) * (1 - 0)) ((1 - 1.57 * n) * 1.001 * n) 1.0474 0.32 q := le_of_eq (by rw [Feq])
    have XB : 0 ≤ n ^ 2 * q ^ 2 / si_LA n q * (((0.945 - 0.32 * (q - 0.32)) - 2 * q - 0 * 0 * ((0.945 - 0.32 * (q - 0.32)) - q)) / ((0.945 - 0.32 * (q - 0.32)) - q)) :=
      mul_nonneg (div_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _)) Lp.le) (div_nonneg Kp.le Nq.le)
    have main := ((mul_le_mul_of_nonneg_left Lc XB).trans_lt ineq).trans_le J1
    have eF : (1 - 0.406 * 2.05 * n ^ 2 - q * (2.066 + (1 - 1.57 * n) * ((1 - 0) * (1 - 2 * q / (0.945 - 0.32 * (q - 0.32))) + 1.001 * n * q))) * (0.945 - 0.32 * (q - 0.32)) = ((1 - 0.406 * 2.05 * n ^ 2) * (0.945 - 0.32 * (q - 0.32)) - q * (2.066 * (0.945 - 0.32 * (q - 0.32)) + (1 - 1.57 * n) * ((1 - 0) * ((0.945 - 0.32 * (q - 0.32)) - 2 * q) + 1.001 * n * q * (0.945 - 0.32 * (q - 0.32))))) := by
      have e : 2 * q / (0.945 - 0.32 * (q - 0.32)) * (0.945 - 0.32 * (q - 0.32)) = 2 * q := div_mul_cancel₀ _ Np.ne'
      linear_combination (-(q * (1 - 1.57 * n) * (1 - 0))) * (-e)
    rw [← eF]
    have m := mul_lt_mul_of_pos_right main (mul_pos Np Nq)
    have e1 : n ^ 2 * q ^ 2 / si_LA n q * (((0.945 - 0.32 * (q - 0.32)) - 2 * q - 0 * 0 * ((0.945 - 0.32 * (q - 0.32)) - q)) / ((0.945 - 0.32 * (q - 0.32)) - q)) * (1 - (1 - (1 - 0.55) ^ 2 / (0.1 + (1 - 1.22 * 2.05 * 0.125 ^ 2) * (0.32 / (0.945 - 0.32)) + 1.97 * 0.55 * 0.1 * 0.32)) * (1 - 0.406 * 2.05 * n ^ 2 - q * (2.066 + (1 - 1.57 * n) * ((1 - 0) * (1 - 2 * q / (0.945 - 0.32 * (q - 0.32))) + 1.001 * n * q)))) * ((0.945 - 0.32 * (q - 0.32)) * ((0.945 - 0.32 * (q - 0.32)) - q))
        = n ^ 2 / si_LA n q * q ^ 2 * ((0.945 - 0.32 * (q - 0.32)) - 2 * q - 0 * 0 * ((0.945 - 0.32 * (q - 0.32)) - q)) * ((0.945 - 0.32 * (q - 0.32)) - (1 - (1 - 0.55) ^ 2 / (0.1 + (1 - 1.22 * 2.05 * 0.125 ^ 2) * (0.32 / (0.945 - 0.32)) + 1.97 * 0.55 * 0.1 * 0.32)) * ((1 - 0.406 * 2.05 * n ^ 2 - q * (2.066 + (1 - 1.57 * n) * ((1 - 0) * (1 - 2 * q / (0.945 - 0.32 * (q - 0.32))) + 1.001 * n * q))) * (0.945 - 0.32 * (q - 0.32)))) := by
      have alg : ∀ X B D c F M : ℝ, D ≠ 0 → X * (B / D) * (1 - c * F) * (M * D) = X * B * (M - c * (F * M)) := by
        intro X B D c F M hD
        have e : B / D * D = B := div_mul_cancel₀ _ hD
        linear_combination (X * (1 - c * F) * M) * e
      rw [alg _ _ _ _ _ _ Nq.ne']
      ring
    have e2 : (0.385 + (2 - 0.55 - 2 * 0.25 * (1 - 0.55) / (0.1 + (1 - 1.22 * 2.05 * 0.125 ^ 2) * (0.32 / (0.945 - 0.32)) + 1.97 * 0.55 * 0.1 * 0.32)) * (n * 0.32) + (1 - 0.25 ^ 2 / (0.1 + (1 - 1.22 * 2.05 * 0.125 ^ 2) * (0.32 / (0.945 - 0.32)) + 1.97 * 0.55 * 0.1 * 0.32)) * (0.85 * n ^ 2)) * (1 - 0.406 * 2.05 * n ^ 2 - q * (2.066 + (1 - 1.57 * n) * ((1 - 0) * (1 - 2 * q / (0.945 - 0.32 * (q - 0.32))) + 1.001 * n * q))) * ((0.945 - 0.32 * (q - 0.32)) * ((0.945 - 0.32 * (q - 0.32)) - q)) = (0.385 + (2 - 0.55 - 2 * 0.25 * (1 - 0.55) / (0.1 + (1 - 1.22 * 2.05 * 0.125 ^ 2) * (0.32 / (0.945 - 0.32)) + 1.97 * 0.55 * 0.1 * 0.32)) * (n * 0.32) + (1 - 0.25 ^ 2 / (0.1 + (1 - 1.22 * 2.05 * 0.125 ^ 2) * (0.32 / (0.945 - 0.32)) + 1.97 * 0.55 * 0.1 * 0.32)) * (0.85 * n ^ 2)) * ((1 - 0.406 * 2.05 * n ^ 2 - q * (2.066 + (1 - 1.57 * n) * ((1 - 0) * (1 - 2 * q / (0.945 - 0.32 * (q - 0.32))) + 1.001 * n * q))) * (0.945 - 0.32 * (q - 0.32))) * (1 + 0 * 0) * ((0.945 - 0.32 * (q - 0.32)) - q) := by ring
    linarith

set_option maxHeartbeats 400000 in
/-- row 1, band B: the price test and the comparison on the smaller side -/
lemma s15_pc1B {n q : ℝ} (l0' : 0.125 ≤ n) (r0' : n ≤ 0.15) (qx : 0.32 ≤ q) (qQ : q ≤ 0.37) :
    n ^ 2 / si_LB n q * 0.85 * (((0.932 - 0.49 * (q - 0.32)) - 2 * q - 0 * 0 * ((0.932 - 0.49 * (q - 0.32)) - q)) / ((0.932 - 0.49 * (q - 0.32)) - q)) ≤ 1 ∧
    n ^ 2 / si_LB n q * q ^ 2 * ((0.932 - 0.49 * (q - 0.32)) - 2 * q - 0 * 0 * ((0.932 - 0.49 * (q - 0.32)) - q)) * ((0.932 - 0.49 * (q - 0.32)) - (1 - (1 - 0.55) ^ 2 / (0.125 + (1 - 1.22 * 2.05 * 0.15 ^ 2) * (0.32 / (0.932 - 0.32)) + 1.97 * 0.55 * 0.125 * 0.32)) * ((1 - 0.422 * 2.05 * n ^ 2) * (0.932 - 0.49 * (q - 0.32)) - q * (2.064 * (0.932 - 0.49 * (q - 0.32)) + (1 - 1.57 * n) * ((1 - 0) * ((0.932 - 0.49 * (q - 0.32)) - 2 * q) + 0.9934 * n * q * (0.932 - 0.49 * (q - 0.32))))))
      < (0.375 + (2 - 0.55 - 2 * 0.268 * (1 - 0.55) / (0.125 + (1 - 1.22 * 2.05 * 0.15 ^ 2) * (0.32 / (0.932 - 0.32)) + 1.97 * 0.55 * 0.125 * 0.32)) * (n * 0.32) + (1 - 0.268 ^ 2 / (0.125 + (1 - 1.22 * 2.05 * 0.15 ^ 2) * (0.32 / (0.932 - 0.32)) + 1.97 * 0.55 * 0.125 * 0.32)) * (0.85 * n ^ 2)) * ((1 - 0.422 * 2.05 * n ^ 2) * (0.932 - 0.49 * (q - 0.32)) - q * (2.064 * (0.932 - 0.49 * (q - 0.32)) + (1 - 1.57 * n) * ((1 - 0) * ((0.932 - 0.49 * (q - 0.32)) - 2 * q) + 0.9934 * n * q * (0.932 - 0.49 * (q - 0.32))))) * (1 + 0 * 0) * ((0.932 - 0.49 * (q - 0.32)) - q) := by
  have n0' : 0.10 ≤ n := le_trans (by norm_num) l0'
  have n1' : n ≤ 0.15 := r0'.trans (by norm_num)
  have np : 0 < n := by linarith
  have q0 : 0 < q := lt_of_lt_of_le (by norm_num) qx
  have eN : (0.932 - 0.49 * (q - 0.32)) = 1.0888 - 0.49 * q := by ring
  have Np : 0 < (0.932 - 0.49 * (q - 0.32)) := by linarith
  have Nq : 0 < (0.932 - 0.49 * (q - 0.32)) - q := by linarith
  have kq : 0 ≤ 1 - 2 * q / (1.0888 - 0.49 * q) := by
    rw [← eN, sub_nonneg, div_le_one Np]; linarith
  have Yga : exp 0.013 * n ^ 2 * 0.32 ^ 2 / si_LB n 0.32 ≤ 0.240 := (si_tabYB l0' r0').2.2.1
  have Ygc : exp 0.013 * n ^ 2 * 0.37 ^ 2 / si_LB n 0.37 ≤ 0.214 := (si_tabYB l0' r0').2.2.2.2.2.2
  have Lx : 0.32 ^ 2 / 0.240 * n ^ 2 ≤ si_LB n 0.32 := by
    have h := Yga
    rw [div_le_iff₀ (si_LB_pos _ _)] at h
    have e1 : (1:ℝ) ≤ exp 0.013 := one_le_exp (by norm_num)
    have m := mul_le_mul_of_nonneg_right e1 (show (0:ℝ) ≤ n ^ 2 * 0.32 ^ 2 from mul_nonneg (sq_nonneg _) (sq_nonneg _))
    rw [div_mul_eq_mul_div, div_le_iff₀ (by norm_num)]
    linarith
  obtain ⟨K, hK⟩ := s15_logB np
  have J0 : (0:ℝ) < (0.375 + (2 - 0.55 - 2 * 0.268 * (1 - 0.55) / (0.125 + (1 - 1.22 * 2.05 * 0.15 ^ 2) * (0.32 / (0.932 - 0.32)) + 1.97 * 0.55 * 0.125 * 0.32)) * (n * 0.32) + (1 - 0.268 ^ 2 / (0.125 + (1 - 1.22 * 2.05 * 0.15 ^ 2) * (0.32 / (0.932 - 0.32)) + 1.97 * 0.55 * 0.125 * 0.32)) * (0.85 * n ^ 2)) := by
    have c1p : (0:ℝ) ≤ (2 - 0.55 - 2 * 0.268 * (1 - 0.55) / (0.125 + (1 - 1.22 * 2.05 * 0.15 ^ 2) * (0.32 / (0.932 - 0.32)) + 1.97 * 0.55 * 0.125 * 0.32)) := by norm_num
    have c2p : (0:ℝ) ≤ (1 - 0.268 ^ 2 / (0.125 + (1 - 1.22 * 2.05 * 0.15 ^ 2) * (0.32 / (0.932 - 0.32)) + 1.97 * 0.55 * 0.125 * 0.32)) := by norm_num
    have t1 := mul_nonneg c1p (show (0:ℝ) ≤ n * 0.32 from mul_nonneg np.le (by norm_num))
    have t2 := mul_nonneg c2p (show (0:ℝ) ≤ 0.85 * n ^ 2 from mul_nonneg (by norm_num) (sq_nonneg _))
    linarith
  have Feq : s15_Fr (1 - 0.422 * 2.05 * n ^ 2) 2.064 ((1 - 1.57 * n) * (1 - 0)) ((1 - 1.57 * n) * 0.9934 * n) 1.0888 0.49 q = (1 - 0.422 * 2.05 * n ^ 2 - q * (2.064 + (1 - 1.57 * n) * ((1 - 0) * (1 - 2 * q / (0.932 - 0.49 * (q - 0.32))) + 0.9934 * n * q))) := by
    rw [eN]
    unfold s15_Fr
    ring
  have Fle := Feq.le
  have Jle : (0.375 + (2 - 0.55 - 2 * 0.268 * (1 - 0.55) / (0.125 + (1 - 1.22 * 2.05 * 0.15 ^ 2) * (0.32 / (0.932 - 0.32)) + 1.97 * 0.55 * 0.125 * 0.32)) * (n * 0.32) + (1 - 0.268 ^ 2 / (0.125 + (1 - 1.22 * 2.05 * 0.15 ^ 2) * (0.32 / (0.932 - 0.32)) + 1.97 * 0.55 * 0.125 * 0.32)) * (0.85 * n ^ 2)) ≤ (0.375 + (2 - 0.55 - 2 * 0.268 * (1 - 0.55) / (0.125 + (1 - 1.22 * 2.05 * 0.15 ^ 2) * (0.32 / (0.932 - 0.32)) + 1.97 * 0.55 * 0.125 * 0.32)) * (n * 0.32) + (1 - 0.268 ^ 2 / (0.125 + (1 - 1.22 * 2.05 * 0.15 ^ 2) * (0.32 / (0.932 - 0.32)) + 1.97 * 0.55 * 0.125 * 0.32)) * (0.85 * n ^ 2)) := le_rfl
  have D1 : 0 ≤ 1 - 1.57 * n := by linarith
  have kk : ((1 - 1.57 * n) * (1 - 0)) ≤ 0.80375 := by linarith
  have k0 : 0 ≤ ((1 - 1.57 * n) * (1 - 0)) := mul_nonneg D1 (by norm_num)
  have m0 : 0 ≤ ((1 - 1.57 * n) * 0.9934 * n) := mul_nonneg (mul_nonneg D1 (by norm_num)) np.le
  have mm : ((1 - 1.57 * n) * 0.9934 * n) ≤ 0.113919 := by
    have p := mul_nonneg (sub_nonneg.2 l0') (sub_nonneg.2 r0')
    have := sq_nonneg (n - 0.125)
    have := sq_nonneg (n - 0.15)
    nlinarith only [l0', r0', p]
  have ea : 0.240 * ((1.0888 * (1 - 0) - (0.49 * (1 - 0) + 2 - 0) * 0.32) / (1.0888 - (0.49 + 1) * 0.32))
      * (1 - (1 - (1 - 0.55) ^ 2 / (0.125 + (1 - 1.22 * 2.05 * 0.15 ^ 2) * (0.32 / (0.932 - 0.32)) + 1.97 * 0.55 * 0.125 * 0.32)) * s15_Fr (1 - 0.422 * 2.05 * n ^ 2) 2.064 ((1 - 1.57 * n) * (1 - 0)) ((1 - 1.57 * n) * 0.9934 * n) 1.0888 0.49 0.32) * 1.050
      < (0.375 + (2 - 0.55 - 2 * 0.268 * (1 - 0.55) / (0.125 + (1 - 1.22 * 2.05 * 0.15 ^ 2) * (0.32 / (0.932 - 0.32)) + 1.97 * 0.55 * 0.125 * 0.32)) * (n * 0.32) + (1 - 0.268 ^ 2 / (0.125 + (1 - 1.22 * 2.05 * 0.15 ^ 2) * (0.32 / (0.932 - 0.32)) + 1.97 * 0.55 * 0.125 * 0.32)) * (0.85 * n ^ 2)) * s15_Fr (1 - 0.422 * 2.05 * n ^ 2) 2.064 ((1 - 1.57 * n) * (1 - 0)) ((1 - 1.57 * n) * 0.9934 * n) 1.0888 0.49 0.32 := by
    have p := mul_nonneg (sub_nonneg.2 l0') (sub_nonneg.2 r0')
    have p1 := mul_nonneg p np.le
    have p2 := mul_nonneg p (sq_nonneg n)
    unfold s15_Fr
    norm_num
    nlinarith only [l0', r0', p, p1, p2]
  have ec : 0.214 * ((1.0888 * (1 - 0) - (0.49 * (1 - 0) + 2 - 0) * 0.37) / (1.0888 - (0.49 + 1) * 0.37))
      * (1 - (1 - (1 - 0.55) ^ 2 / (0.125 + (1 - 1.22 * 2.05 * 0.15 ^ 2) * (0.32 / (0.932 - 0.32)) + 1.97 * 0.55 * 0.125 * 0.32)) * s15_Fr (1 - 0.422 * 2.05 * n ^ 2) 2.064 ((1 - 1.57 * n) * (1 - 0)) ((1 - 1.57 * n) * 0.9934 * n) 1.0888 0.49 0.37) * 1.050
      < (0.375 + (2 - 0.55 - 2 * 0.268 * (1 - 0.55) / (0.125 + (1 - 1.22 * 2.05 * 0.15 ^ 2) * (0.32 / (0.932 - 0.32)) + 1.97 * 0.55 * 0.125 * 0.32)) * (n * 0.32) + (1 - 0.268 ^ 2 / (0.125 + (1 - 1.22 * 2.05 * 0.15 ^ 2) * (0.32 / (0.932 - 0.32)) + 1.97 * 0.55 * 0.125 * 0.32)) * (0.85 * n ^ 2)) * s15_Fr (1 - 0.422 * 2.05 * n ^ 2) 2.064 ((1 - 1.57 * n) * (1 - 0)) ((1 - 1.57 * n) * 0.9934 * n) 1.0888 0.49 0.37 := by
    have p := mul_nonneg (sub_nonneg.2 l0') (sub_nonneg.2 r0')
    have p1 := mul_nonneg p np.le
    have p2 := mul_nonneg p (sq_nonneg n)
    unfold s15_Fr
    norm_num
    nlinarith only [l0', r0', p, p1, p2]
  have C0 : (1.103:ℝ) ≤ (2.2:ℝ) ^ n := by
    have h : (1.103:ℝ) ≤ (2.2:ℝ) ^ (((1:ℕ):ℝ) / (8:ℕ)) :=
      s15_le_rp (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    refine h.trans (rpow_le_rpow_of_exponent_le (by norm_num) ?_)
    refine le_trans (le_of_eq (by norm_num)) l0'
  have main := s15_piece (L := si_LB n) (n := n) (n0 := 0.13) (K := K) (q := q) (a := 0.32) (c := 0.37)
    (A := (1 - 0.422 * 2.05 * n ^ 2)) (H := 2.064) (κ := ((1 - 1.57 * n) * (1 - 0))) (μ := ((1 - 1.57 * n) * 0.9934 * n)) (N0 := 1.0888) (s := 0.49) (e := 0) (c0 := (1 - (1 - 0.55) ^ 2 / (0.125 + (1 - 1.22 * 2.05 * 0.15 ^ 2) * (0.32 / (0.932 - 0.32)) + 1.97 * 0.55 * 0.125 * 0.32)))
    (J := (0.375 + (2 - 0.55 - 2 * 0.268 * (1 - 0.55) / (0.125 + (1 - 1.22 * 2.05 * 0.15 ^ 2) * (0.32 / (0.932 - 0.32)) + 1.97 * 0.55 * 0.125 * 0.32)) * (n * 0.32) + (1 - 0.268 ^ 2 / (0.125 + (1 - 1.22 * 2.05 * 0.15 ^ 2) * (0.32 / (0.932 - 0.32)) + 1.97 * 0.55 * 0.125 * 0.32)) * (0.85 * n ^ 2))) (MF := 9) (M := 72) (ρ := 0.56) (E0 := 0.013) (Fac := 1.050) (Ya := 0.240) (Yc := 0.214)
    (C := 1.103) (l := 0.125) (n0b := 1.04) (κm := 0.80375) (μm := 0.113919) (v := 0.227) (F1b := 1.42) (Fm := 5.1)
    (Fu := 0.327)
    n0' n1' (by norm_num) (by norm_num) l0' (by rw [div_le_iff₀ np]; linarith) (by norm_num) (by norm_num) (by norm_num) qx
    (qQ.trans (by norm_num)) (fun x => si_LB_pos _ _) hK (by norm_num) (by norm_num) k0 kk m0 mm
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by have := pow_le_pow_left₀ np.le r0' 2; norm_num at this ⊢; linarith)
    (by have := pow_le_pow_left₀ (by norm_num) l0' 2; norm_num at this ⊢; linarith)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) C0 (by norm_num) (by norm_num) (by norm_num)
    (by
      have h : log 1.74329 ≤ 0.56 := si_lub (by norm_num) (by norm_num)
      rw [← log_div (by norm_num) (by norm_num)]
      exact (log_le_log (by norm_num) (by norm_num)).trans h)
    (by
      have h : (0.0487 : ℝ) ≤ log 1.050 := si_llb (by norm_num) (by norm_num)
      exact le_trans (by norm_num) h)
    (by norm_num) J0 Yga Ygc ea ec
  obtain ⟨Fp, ineq⟩ := main
  have eB : 1.0888 * (1 - 0) - (0.49 * (1 - 0) + 2 - 0) * q = ((0.932 - 0.49 * (q - 0.32)) - 2 * q - 0 * 0 * ((0.932 - 0.49 * (q - 0.32)) - q)) := by ring
  have eD : 1.0888 - (0.49 + 1) * q = (0.932 - 0.49 * (q - 0.32)) - q := by ring
  rw [eB, eD] at ineq
  have Lp := si_LB_pos n q
  have mono := si_monoB l0' r0' (show 0.32 ∈ Set.Icc (0.28:ℝ) 0.429 by constructor <;> norm_num)
    (show q ∈ Set.Icc (0.28:ℝ) 0.429 from ⟨le_trans (by norm_num) qx, qQ.trans (by norm_num)⟩) qx
  have Kp : 0 < ((0.932 - 0.49 * (q - 0.32)) - 2 * q - 0 * 0 * ((0.932 - 0.49 * (q - 0.32)) - q)) := by
    rw [← eB]
    have := mul_le_mul_of_nonneg_left qQ (show (0:ℝ) ≤ 0.49 * (1 - 0) + 2 - 0 by norm_num)
    norm_num at this ⊢
    linarith
  constructor
  · have K1 : 0.85 * (((0.932 - 0.49 * (q - 0.32)) - 2 * q - 0 * 0 * ((0.932 - 0.49 * (q - 0.32)) - q)) / ((0.932 - 0.49 * (q - 0.32)) - q)) ≤ 0.32 ^ 2 / 0.240 := by
      rw [← mul_div_assoc, div_le_iff₀ Nq]
      norm_num
      linarith
    have m := mul_le_mul_of_nonneg_left K1 (sq_nonneg n)
    have e1 : n ^ 2 / si_LB n q * 0.85 * (((0.932 - 0.49 * (q - 0.32)) - 2 * q - 0 * 0 * ((0.932 - 0.49 * (q - 0.32)) - q)) / ((0.932 - 0.49 * (q - 0.32)) - q))
        = n ^ 2 * (0.85 * (((0.932 - 0.49 * (q - 0.32)) - 2 * q - 0 * 0 * ((0.932 - 0.49 * (q - 0.32)) - q)) / ((0.932 - 0.49 * (q - 0.32)) - q))) / si_LB n q := by ring
    rw [e1, div_le_one Lp]
    linarith
  · have Fn : 0 < (1 - 0.422 * 2.05 * n ^ 2 - q * (2.064 + (1 - 1.57 * n) * ((1 - 0) * (1 - 2 * q / (0.932 - 0.49 * (q - 0.32))) + 0.9934 * n * q))) := lt_of_lt_of_le Fp Fle
    have J1 := mul_le_mul Jle Fle Fp.le (le_trans J0.le Jle)
    have Lc : 1 - (1 - (1 - 0.55) ^ 2 / (0.125 + (1 - 1.22 * 2.05 * 0.15 ^ 2) * (0.32 / (0.932 - 0.32)) + 1.97 * 0.55 * 0.125 * 0.32)) * (1 - 0.422 * 2.05 * n ^ 2 - q * (2.064 + (1 - 1.57 * n) * ((1 - 0) * (1 - 2 * q / (0.932 - 0.49 * (q - 0.32))) + 0.9934 * n * q))) ≤ 1 - (1 - (1 - 0.55) ^ 2 / (0.125 + (1 - 1.22 * 2.05 * 0.15 ^ 2) * (0.32 / (0.932 - 0.32)) + 1.97 * 0.55 * 0.125 * 0.32)) * s15_Fr (1 - 0.422 * 2.05 * n ^ 2) 2.064 ((1 - 1.57 * n) * (1 - 0)) ((1 - 1.57 * n) * 0.9934 * n) 1.0888 0.49 q := le_of_eq (by rw [Feq])
    have XB : 0 ≤ n ^ 2 * q ^ 2 / si_LB n q * (((0.932 - 0.49 * (q - 0.32)) - 2 * q - 0 * 0 * ((0.932 - 0.49 * (q - 0.32)) - q)) / ((0.932 - 0.49 * (q - 0.32)) - q)) :=
      mul_nonneg (div_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _)) Lp.le) (div_nonneg Kp.le Nq.le)
    have main := ((mul_le_mul_of_nonneg_left Lc XB).trans_lt ineq).trans_le J1
    have eF : (1 - 0.422 * 2.05 * n ^ 2 - q * (2.064 + (1 - 1.57 * n) * ((1 - 0) * (1 - 2 * q / (0.932 - 0.49 * (q - 0.32))) + 0.9934 * n * q))) * (0.932 - 0.49 * (q - 0.32)) = ((1 - 0.422 * 2.05 * n ^ 2) * (0.932 - 0.49 * (q - 0.32)) - q * (2.064 * (0.932 - 0.49 * (q - 0.32)) + (1 - 1.57 * n) * ((1 - 0) * ((0.932 - 0.49 * (q - 0.32)) - 2 * q) + 0.9934 * n * q * (0.932 - 0.49 * (q - 0.32))))) := by
      have e : 2 * q / (0.932 - 0.49 * (q - 0.32)) * (0.932 - 0.49 * (q - 0.32)) = 2 * q := div_mul_cancel₀ _ Np.ne'
      linear_combination (-(q * (1 - 1.57 * n) * (1 - 0))) * (-e)
    rw [← eF]
    have m := mul_lt_mul_of_pos_right main (mul_pos Np Nq)
    have e1 : n ^ 2 * q ^ 2 / si_LB n q * (((0.932 - 0.49 * (q - 0.32)) - 2 * q - 0 * 0 * ((0.932 - 0.49 * (q - 0.32)) - q)) / ((0.932 - 0.49 * (q - 0.32)) - q)) * (1 - (1 - (1 - 0.55) ^ 2 / (0.125 + (1 - 1.22 * 2.05 * 0.15 ^ 2) * (0.32 / (0.932 - 0.32)) + 1.97 * 0.55 * 0.125 * 0.32)) * (1 - 0.422 * 2.05 * n ^ 2 - q * (2.064 + (1 - 1.57 * n) * ((1 - 0) * (1 - 2 * q / (0.932 - 0.49 * (q - 0.32))) + 0.9934 * n * q)))) * ((0.932 - 0.49 * (q - 0.32)) * ((0.932 - 0.49 * (q - 0.32)) - q))
        = n ^ 2 / si_LB n q * q ^ 2 * ((0.932 - 0.49 * (q - 0.32)) - 2 * q - 0 * 0 * ((0.932 - 0.49 * (q - 0.32)) - q)) * ((0.932 - 0.49 * (q - 0.32)) - (1 - (1 - 0.55) ^ 2 / (0.125 + (1 - 1.22 * 2.05 * 0.15 ^ 2) * (0.32 / (0.932 - 0.32)) + 1.97 * 0.55 * 0.125 * 0.32)) * ((1 - 0.422 * 2.05 * n ^ 2 - q * (2.064 + (1 - 1.57 * n) * ((1 - 0) * (1 - 2 * q / (0.932 - 0.49 * (q - 0.32))) + 0.9934 * n * q))) * (0.932 - 0.49 * (q - 0.32)))) := by
      have alg : ∀ X B D c F M : ℝ, D ≠ 0 → X * (B / D) * (1 - c * F) * (M * D) = X * B * (M - c * (F * M)) := by
        intro X B D c F M hD
        have e : B / D * D = B := div_mul_cancel₀ _ hD
        linear_combination (X * (1 - c * F) * M) * e
      rw [alg _ _ _ _ _ _ Nq.ne']
      ring
    have e2 : (0.375 + (2 - 0.55 - 2 * 0.268 * (1 - 0.55) / (0.125 + (1 - 1.22 * 2.05 * 0.15 ^ 2) * (0.32 / (0.932 - 0.32)) + 1.97 * 0.55 * 0.125 * 0.32)) * (n * 0.32) + (1 - 0.268 ^ 2 / (0.125 + (1 - 1.22 * 2.05 * 0.15 ^ 2) * (0.32 / (0.932 - 0.32)) + 1.97 * 0.55 * 0.125 * 0.32)) * (0.85 * n ^ 2)) * (1 - 0.422 * 2.05 * n ^ 2 - q * (2.064 + (1 - 1.57 * n) * ((1 - 0) * (1 - 2 * q / (0.932 - 0.49 * (q - 0.32))) + 0.9934 * n * q))) * ((0.932 - 0.49 * (q - 0.32)) * ((0.932 - 0.49 * (q - 0.32)) - q)) = (0.375 + (2 - 0.55 - 2 * 0.268 * (1 - 0.55) / (0.125 + (1 - 1.22 * 2.05 * 0.15 ^ 2) * (0.32 / (0.932 - 0.32)) + 1.97 * 0.55 * 0.125 * 0.32)) * (n * 0.32) + (1 - 0.268 ^ 2 / (0.125 + (1 - 1.22 * 2.05 * 0.15 ^ 2) * (0.32 / (0.932 - 0.32)) + 1.97 * 0.55 * 0.125 * 0.32)) * (0.85 * n ^ 2)) * ((1 - 0.422 * 2.05 * n ^ 2 - q * (2.064 + (1 - 1.57 * n) * ((1 - 0) * (1 - 2 * q / (0.932 - 0.49 * (q - 0.32))) + 0.9934 * n * q))) * (0.932 - 0.49 * (q - 0.32))) * (1 + 0 * 0) * ((0.932 - 0.49 * (q - 0.32)) - q) := by ring
    linarith

set_option maxHeartbeats 400000 in
/-- row 2, band A: the price test and the comparison on the smaller side -/
lemma s15_pc2A {n q : ℝ} (l0' : 0.1 ≤ n) (r0' : n ≤ 0.125) (qx : 0.37 ≤ q) (qQ : q ≤ 0.395) :
    n ^ 2 / si_LA n q * 2 * (((0.922 - 0 * (q - 0.37)) - 2 * q - 0.1 * 0.012 * ((0.922 - 0 * (q - 0.37)) - q)) / ((0.922 - 0 * (q - 0.37)) - q)) ≤ 1 ∧
    n ^ 2 / si_LA n q * q ^ 2 * ((0.922 - 0 * (q - 0.37)) - 2 * q - 0.1 * 0.012 * ((0.922 - 0 * (q - 0.37)) - q)) * ((0.922 - 0 * (q - 0.37)) - (1 - (1 - 0) ^ 2 / (0.1 + (1 - 1.05 * 3.12 * 0.125 ^ 2) * (0.37 / (0.922 - 0.37)) + 1.97 * 0 * 0.1 * 0.37)) * ((1 - 0.406 * 3.12 * n ^ 2) * (0.922 - 0 * (q - 0.37)) - q * (2.066 * (0.922 - 0 * (q - 0.37)) + (1 - 1.74 * n) * ((1 - 0.012) * ((0.922 - 0 * (q - 0.37)) - 2 * q) + 0 * n * q * (0.922 - 0 * (q - 0.37))))))
      < (0.385 + (2 - 0 - 2 * 0.25 * (1 - 0) / (0.1 + (1 - 1.05 * 3.12 * 0.125 ^ 2) * (0.37 / (0.922 - 0.37)) + 1.97 * 0 * 0.1 * 0.37)) * (n * 0.37) + (1 - 0.25 ^ 2 / (0.1 + (1 - 1.05 * 3.12 * 0.125 ^ 2) * (0.37 / (0.922 - 0.37)) + 1.97 * 0 * 0.1 * 0.37)) * (2 * n ^ 2)) * ((1 - 0.406 * 3.12 * n ^ 2) * (0.922 - 0 * (q - 0.37)) - q * (2.066 * (0.922 - 0 * (q - 0.37)) + (1 - 1.74 * n) * ((1 - 0.012) * ((0.922 - 0 * (q - 0.37)) - 2 * q) + 0 * n * q * (0.922 - 0 * (q - 0.37))))) * (1 + 0 * 0) * ((0.922 - 0 * (q - 0.37)) - q) := by
  have n0' : 0.10 ≤ n := le_trans (by norm_num) l0'
  have n1' : n ≤ 0.15 := r0'.trans (by norm_num)
  have np : 0 < n := by linarith
  have q0 : 0 < q := lt_of_lt_of_le (by norm_num) qx
  have eN : (0.922 - 0 * (q - 0.37)) = 0.922 - 0 * q := by ring
  have Np : 0 < (0.922 - 0 * (q - 0.37)) := by linarith
  have Nq : 0 < (0.922 - 0 * (q - 0.37)) - q := by linarith
  have kq : 0 ≤ 1 - 2 * q / (0.922 - 0 * q) := by
    rw [← eN, sub_nonneg, div_le_one Np]; linarith
  have La : 0.766 * n ^ 2 ≤ si_LA n 0.37 := (si_tabLA n0' r0').2.2.2.2.2.2.1
  have Yga : exp 0 * n ^ 2 * 0.37 ^ 2 / si_LA n 0.37 ≤ 0.37 ^ 2 / (0.766) := by
    rw [exp_zero, one_mul, div_le_div_iff₀ (si_LA_pos _ _) (by norm_num)]
    have := mul_le_mul_of_nonneg_left La (sq_nonneg (0.37:ℝ))
    linarith
  have Lc : 0.950 * n ^ 2 ≤ si_LA n 0.395 := (si_tabLA n0' r0').2.2.2.2.2.2.2
  have Ygc : exp 0 * n ^ 2 * 0.395 ^ 2 / si_LA n 0.395 ≤ 0.395 ^ 2 / (0.950) := by
    rw [exp_zero, one_mul, div_le_div_iff₀ (si_LA_pos _ _) (by norm_num)]
    have := mul_le_mul_of_nonneg_left Lc (sq_nonneg (0.395:ℝ))
    linarith
  have Lx : 0.766 * n ^ 2 ≤ si_LA n 0.37 := La
  obtain ⟨K, hK⟩ := s15_logA np
  have J0 : (0:ℝ) < (0.385 + (2 - 0 - 2 * 0.25 * (1 - 0) / (0.1 + (1 - 1.05 * 3.12 * 0.125 ^ 2) * (0.37 / (0.922 - 0.37)) + 1.97 * 0 * 0.1 * 0.37)) * (n * 0.37) + (1 - 0.25 ^ 2 / (0.1 + (1 - 1.05 * 3.12 * 0.125 ^ 2) * (0.37 / (0.922 - 0.37)) + 1.97 * 0 * 0.1 * 0.37)) * (2 * n ^ 2)) := by
    have c1p : (0:ℝ) ≤ (2 - 0 - 2 * 0.25 * (1 - 0) / (0.1 + (1 - 1.05 * 3.12 * 0.125 ^ 2) * (0.37 / (0.922 - 0.37)) + 1.97 * 0 * 0.1 * 0.37)) := by norm_num
    have c2p : (0:ℝ) ≤ (1 - 0.25 ^ 2 / (0.1 + (1 - 1.05 * 3.12 * 0.125 ^ 2) * (0.37 / (0.922 - 0.37)) + 1.97 * 0 * 0.1 * 0.37)) := by norm_num
    have t1 := mul_nonneg c1p (show (0:ℝ) ≤ n * 0.37 from mul_nonneg np.le (by norm_num))
    have t2 := mul_nonneg c2p (show (0:ℝ) ≤ 2 * n ^ 2 from mul_nonneg (by norm_num) (sq_nonneg _))
    linarith
  have Feq : s15_Fr (1 - 0.406 * 3.12 * n ^ 2) 2.066 ((1 - 1.74 * n) * (1 - 0.012)) ((1 - 1.74 * n) * 0 * n) 0.922 0 q = (1 - 0.406 * 3.12 * n ^ 2 - q * (2.066 + (1 - 1.74 * n) * ((1 - 0.012) * (1 - 2 * q / (0.922 - 0 * (q - 0.37))) + 0 * n * q))) := by
    rw [eN]
    unfold s15_Fr
    ring
  have Fle := Feq.le
  have Jle : (0.385 + (2 - 0 - 2 * 0.25 * (1 - 0) / (0.1 + (1 - 1.05 * 3.12 * 0.125 ^ 2) * (0.37 / (0.922 - 0.37)) + 1.97 * 0 * 0.1 * 0.37)) * (n * 0.37) + (1 - 0.25 ^ 2 / (0.1 + (1 - 1.05 * 3.12 * 0.125 ^ 2) * (0.37 / (0.922 - 0.37)) + 1.97 * 0 * 0.1 * 0.37)) * (2 * n ^ 2)) ≤ (0.385 + (2 - 0 - 2 * 0.25 * (1 - 0) / (0.1 + (1 - 1.05 * 3.12 * 0.125 ^ 2) * (0.37 / (0.922 - 0.37)) + 1.97 * 0 * 0.1 * 0.37)) * (n * 0.37) + (1 - 0.25 ^ 2 / (0.1 + (1 - 1.05 * 3.12 * 0.125 ^ 2) * (0.37 / (0.922 - 0.37)) + 1.97 * 0 * 0.1 * 0.37)) * (2 * n ^ 2)) := le_rfl
  have D1 : 0 ≤ 1 - 1.74 * n := by linarith
  have kk : ((1 - 1.74 * n) * (1 - 0.012)) ≤ 0.816088 := by linarith
  have k0 : 0 ≤ ((1 - 1.74 * n) * (1 - 0.012)) := mul_nonneg D1 (by norm_num)
  have m0 : 0 ≤ ((1 - 1.74 * n) * 0 * n) := mul_nonneg (mul_nonneg D1 (by norm_num)) np.le
  have mm : ((1 - 1.74 * n) * 0 * n) ≤ 0 := by
    have p := mul_nonneg (sub_nonneg.2 l0') (sub_nonneg.2 r0')
    have := sq_nonneg (n - 0.1)
    have := sq_nonneg (n - 0.125)
    nlinarith only [l0', r0', p]
  have ea : (0.37 ^ 2 / (0.766)) * ((0.922 * (1 - 0.0012) - (0 * (1 - 0.0012) + 2 - 0.0012) * 0.37) / (0.922 - (0 + 1) * 0.37))
      * (1 - (1 - (1 - 0) ^ 2 / (0.1 + (1 - 1.05 * 3.12 * 0.125 ^ 2) * (0.37 / (0.922 - 0.37)) + 1.97 * 0 * 0.1 * 0.37)) * s15_Fr (1 - 0.406 * 3.12 * n ^ 2) 2.066 ((1 - 1.74 * n) * (1 - 0.012)) ((1 - 1.74 * n) * 0 * n) 0.922 0 0.37) * 1.028
      < (0.385 + (2 - 0 - 2 * 0.25 * (1 - 0) / (0.1 + (1 - 1.05 * 3.12 * 0.125 ^ 2) * (0.37 / (0.922 - 0.37)) + 1.97 * 0 * 0.1 * 0.37)) * (n * 0.37) + (1 - 0.25 ^ 2 / (0.1 + (1 - 1.05 * 3.12 * 0.125 ^ 2) * (0.37 / (0.922 - 0.37)) + 1.97 * 0 * 0.1 * 0.37)) * (2 * n ^ 2)) * s15_Fr (1 - 0.406 * 3.12 * n ^ 2) 2.066 ((1 - 1.74 * n) * (1 - 0.012)) ((1 - 1.74 * n) * 0 * n) 0.922 0 0.37 := by
    have p := mul_nonneg (sub_nonneg.2 l0') (sub_nonneg.2 r0')
    have p1 := mul_nonneg p np.le
    have p2 := mul_nonneg p (sq_nonneg n)
    unfold s15_Fr
    norm_num
    nlinarith only [l0', r0', p, p1, p2]
  have ec : (0.395 ^ 2 / (0.950)) * ((0.922 * (1 - 0.0012) - (0 * (1 - 0.0012) + 2 - 0.0012) * 0.395) / (0.922 - (0 + 1) * 0.395))
      * (1 - (1 - (1 - 0) ^ 2 / (0.1 + (1 - 1.05 * 3.12 * 0.125 ^ 2) * (0.37 / (0.922 - 0.37)) + 1.97 * 0 * 0.1 * 0.37)) * s15_Fr (1 - 0.406 * 3.12 * n ^ 2) 2.066 ((1 - 1.74 * n) * (1 - 0.012)) ((1 - 1.74 * n) * 0 * n) 0.922 0 0.395) * 1.028
      < (0.385 + (2 - 0 - 2 * 0.25 * (1 - 0) / (0.1 + (1 - 1.05 * 3.12 * 0.125 ^ 2) * (0.37 / (0.922 - 0.37)) + 1.97 * 0 * 0.1 * 0.37)) * (n * 0.37) + (1 - 0.25 ^ 2 / (0.1 + (1 - 1.05 * 3.12 * 0.125 ^ 2) * (0.37 / (0.922 - 0.37)) + 1.97 * 0 * 0.1 * 0.37)) * (2 * n ^ 2)) * s15_Fr (1 - 0.406 * 3.12 * n ^ 2) 2.066 ((1 - 1.74 * n) * (1 - 0.012)) ((1 - 1.74 * n) * 0 * n) 0.922 0 0.395 := by
    have p := mul_nonneg (sub_nonneg.2 l0') (sub_nonneg.2 r0')
    have p1 := mul_nonneg p np.le
    have p2 := mul_nonneg p (sq_nonneg n)
    unfold s15_Fr
    norm_num
    nlinarith only [l0', r0', p, p1, p2]
  have C0 : (1.082:ℝ) ≤ (2.2:ℝ) ^ n := by
    have h : (1.082:ℝ) ≤ (2.2:ℝ) ^ (((1:ℕ):ℝ) / (10:ℕ)) :=
      s15_le_rp (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    refine h.trans (rpow_le_rpow_of_exponent_le (by norm_num) ?_)
    refine le_trans (le_of_eq (by norm_num)) l0'
  have main := s15_piece (L := si_LA n) (n := n) (n0 := n) (K := K) (q := q) (a := 0.37) (c := 0.395)
    (A := (1 - 0.406 * 3.12 * n ^ 2)) (H := 2.066) (κ := ((1 - 1.74 * n) * (1 - 0.012))) (μ := ((1 - 1.74 * n) * 0 * n)) (N0 := 0.922) (s := 0) (e := 0.0012) (c0 := (1 - (1 - 0) ^ 2 / (0.1 + (1 - 1.05 * 3.12 * 0.125 ^ 2) * (0.37 / (0.922 - 0.37)) + 1.97 * 0 * 0.1 * 0.37)))
    (J := (0.385 + (2 - 0 - 2 * 0.25 * (1 - 0) / (0.1 + (1 - 1.05 * 3.12 * 0.125 ^ 2) * (0.37 / (0.922 - 0.37)) + 1.97 * 0 * 0.1 * 0.37)) * (n * 0.37) + (1 - 0.25 ^ 2 / (0.1 + (1 - 1.05 * 3.12 * 0.125 ^ 2) * (0.37 / (0.922 - 0.37)) + 1.97 * 0 * 0.1 * 0.37)) * (2 * n ^ 2))) (MF := 3) (M := 56) (ρ := 0.36) (E0 := 0) (Fac := 1.028) (Ya := (0.37 ^ 2 / (0.766))) (Yc := (0.395 ^ 2 / (0.950)))
    (C := 1.082) (l := 0.1) (n0b := 1) (κm := 0.816088) (μm := 0) (v := 0) (F1b := 1.48) (Fm := 3.55)
    (Fu := 0.223)
    n0' n1' np.le (by norm_num) l0' (le_of_eq (div_self np.ne')) (by norm_num) (by norm_num) (by norm_num) qx
    (qQ.trans (by norm_num)) (fun x => si_LA_pos _ _) hK (by norm_num) (by norm_num) k0 kk m0 mm
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by have := pow_le_pow_left₀ np.le r0' 2; norm_num at this ⊢; linarith)
    (by have := pow_le_pow_left₀ (by norm_num) l0' 2; norm_num at this ⊢; linarith)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) C0 (by norm_num) (by norm_num) (by norm_num)
    (by
      have h : log 1.38039 ≤ 0.36 := si_lub (by norm_num) (by norm_num)
      rw [← log_div (by norm_num) (by norm_num)]
      exact (log_le_log (by norm_num) (by norm_num)).trans h)
    (by
      have h : (0.02058 : ℝ) ≤ log 1.028 := si_llb (by norm_num) (by norm_num)
      exact le_trans (by norm_num) h)
    (by norm_num) J0 Yga Ygc ea ec
  obtain ⟨Fp, ineq⟩ := main
  have eB : 0.922 * (1 - 0.0012) - (0 * (1 - 0.0012) + 2 - 0.0012) * q = ((0.922 - 0 * (q - 0.37)) - 2 * q - 0.1 * 0.012 * ((0.922 - 0 * (q - 0.37)) - q)) := by ring
  have eD : 0.922 - (0 + 1) * q = (0.922 - 0 * (q - 0.37)) - q := by ring
  rw [eB, eD] at ineq
  have Lp := si_LA_pos n q
  have mono := si_monoA n0' r0' (show 0.37 ∈ Set.Icc (0.28:ℝ) 0.429 by constructor <;> norm_num)
    (show q ∈ Set.Icc (0.28:ℝ) 0.429 from ⟨le_trans (by norm_num) qx, qQ.trans (by norm_num)⟩) qx
  have Kp : 0 < ((0.922 - 0 * (q - 0.37)) - 2 * q - 0.1 * 0.012 * ((0.922 - 0 * (q - 0.37)) - q)) := by
    rw [← eB]
    have := mul_le_mul_of_nonneg_left qQ (show (0:ℝ) ≤ 0 * (1 - 0.0012) + 2 - 0.0012 by norm_num)
    norm_num at this ⊢
    linarith
  constructor
  · have K1 : 2 * (((0.922 - 0 * (q - 0.37)) - 2 * q - 0.1 * 0.012 * ((0.922 - 0 * (q - 0.37)) - q)) / ((0.922 - 0 * (q - 0.37)) - q)) ≤ 0.766 := by
      rw [← mul_div_assoc, div_le_iff₀ Nq]
      norm_num
      linarith
    have m := mul_le_mul_of_nonneg_left K1 (sq_nonneg n)
    have e1 : n ^ 2 / si_LA n q * 2 * (((0.922 - 0 * (q - 0.37)) - 2 * q - 0.1 * 0.012 * ((0.922 - 0 * (q - 0.37)) - q)) / ((0.922 - 0 * (q - 0.37)) - q))
        = n ^ 2 * (2 * (((0.922 - 0 * (q - 0.37)) - 2 * q - 0.1 * 0.012 * ((0.922 - 0 * (q - 0.37)) - q)) / ((0.922 - 0 * (q - 0.37)) - q))) / si_LA n q := by ring
    rw [e1, div_le_one Lp]
    linarith
  · have Fn : 0 < (1 - 0.406 * 3.12 * n ^ 2 - q * (2.066 + (1 - 1.74 * n) * ((1 - 0.012) * (1 - 2 * q / (0.922 - 0 * (q - 0.37))) + 0 * n * q))) := lt_of_lt_of_le Fp Fle
    have J1 := mul_le_mul Jle Fle Fp.le (le_trans J0.le Jle)
    have Lc : 1 - (1 - (1 - 0) ^ 2 / (0.1 + (1 - 1.05 * 3.12 * 0.125 ^ 2) * (0.37 / (0.922 - 0.37)) + 1.97 * 0 * 0.1 * 0.37)) * (1 - 0.406 * 3.12 * n ^ 2 - q * (2.066 + (1 - 1.74 * n) * ((1 - 0.012) * (1 - 2 * q / (0.922 - 0 * (q - 0.37))) + 0 * n * q))) ≤ 1 - (1 - (1 - 0) ^ 2 / (0.1 + (1 - 1.05 * 3.12 * 0.125 ^ 2) * (0.37 / (0.922 - 0.37)) + 1.97 * 0 * 0.1 * 0.37)) * s15_Fr (1 - 0.406 * 3.12 * n ^ 2) 2.066 ((1 - 1.74 * n) * (1 - 0.012)) ((1 - 1.74 * n) * 0 * n) 0.922 0 q := le_of_eq (by rw [Feq])
    have XB : 0 ≤ n ^ 2 * q ^ 2 / si_LA n q * (((0.922 - 0 * (q - 0.37)) - 2 * q - 0.1 * 0.012 * ((0.922 - 0 * (q - 0.37)) - q)) / ((0.922 - 0 * (q - 0.37)) - q)) :=
      mul_nonneg (div_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _)) Lp.le) (div_nonneg Kp.le Nq.le)
    have main := ((mul_le_mul_of_nonneg_left Lc XB).trans_lt ineq).trans_le J1
    have eF : (1 - 0.406 * 3.12 * n ^ 2 - q * (2.066 + (1 - 1.74 * n) * ((1 - 0.012) * (1 - 2 * q / (0.922 - 0 * (q - 0.37))) + 0 * n * q))) * (0.922 - 0 * (q - 0.37)) = ((1 - 0.406 * 3.12 * n ^ 2) * (0.922 - 0 * (q - 0.37)) - q * (2.066 * (0.922 - 0 * (q - 0.37)) + (1 - 1.74 * n) * ((1 - 0.012) * ((0.922 - 0 * (q - 0.37)) - 2 * q) + 0 * n * q * (0.922 - 0 * (q - 0.37))))) := by
      have e : 2 * q / (0.922 - 0 * (q - 0.37)) * (0.922 - 0 * (q - 0.37)) = 2 * q := div_mul_cancel₀ _ Np.ne'
      linear_combination (-(q * (1 - 1.74 * n) * (1 - 0.012))) * (-e)
    rw [← eF]
    have m := mul_lt_mul_of_pos_right main (mul_pos Np Nq)
    have e1 : n ^ 2 * q ^ 2 / si_LA n q * (((0.922 - 0 * (q - 0.37)) - 2 * q - 0.1 * 0.012 * ((0.922 - 0 * (q - 0.37)) - q)) / ((0.922 - 0 * (q - 0.37)) - q)) * (1 - (1 - (1 - 0) ^ 2 / (0.1 + (1 - 1.05 * 3.12 * 0.125 ^ 2) * (0.37 / (0.922 - 0.37)) + 1.97 * 0 * 0.1 * 0.37)) * (1 - 0.406 * 3.12 * n ^ 2 - q * (2.066 + (1 - 1.74 * n) * ((1 - 0.012) * (1 - 2 * q / (0.922 - 0 * (q - 0.37))) + 0 * n * q)))) * ((0.922 - 0 * (q - 0.37)) * ((0.922 - 0 * (q - 0.37)) - q))
        = n ^ 2 / si_LA n q * q ^ 2 * ((0.922 - 0 * (q - 0.37)) - 2 * q - 0.1 * 0.012 * ((0.922 - 0 * (q - 0.37)) - q)) * ((0.922 - 0 * (q - 0.37)) - (1 - (1 - 0) ^ 2 / (0.1 + (1 - 1.05 * 3.12 * 0.125 ^ 2) * (0.37 / (0.922 - 0.37)) + 1.97 * 0 * 0.1 * 0.37)) * ((1 - 0.406 * 3.12 * n ^ 2 - q * (2.066 + (1 - 1.74 * n) * ((1 - 0.012) * (1 - 2 * q / (0.922 - 0 * (q - 0.37))) + 0 * n * q))) * (0.922 - 0 * (q - 0.37)))) := by
      have alg : ∀ X B D c F M : ℝ, D ≠ 0 → X * (B / D) * (1 - c * F) * (M * D) = X * B * (M - c * (F * M)) := by
        intro X B D c F M hD
        have e : B / D * D = B := div_mul_cancel₀ _ hD
        linear_combination (X * (1 - c * F) * M) * e
      rw [alg _ _ _ _ _ _ Nq.ne']
      ring
    have e2 : (0.385 + (2 - 0 - 2 * 0.25 * (1 - 0) / (0.1 + (1 - 1.05 * 3.12 * 0.125 ^ 2) * (0.37 / (0.922 - 0.37)) + 1.97 * 0 * 0.1 * 0.37)) * (n * 0.37) + (1 - 0.25 ^ 2 / (0.1 + (1 - 1.05 * 3.12 * 0.125 ^ 2) * (0.37 / (0.922 - 0.37)) + 1.97 * 0 * 0.1 * 0.37)) * (2 * n ^ 2)) * (1 - 0.406 * 3.12 * n ^ 2 - q * (2.066 + (1 - 1.74 * n) * ((1 - 0.012) * (1 - 2 * q / (0.922 - 0 * (q - 0.37))) + 0 * n * q))) * ((0.922 - 0 * (q - 0.37)) * ((0.922 - 0 * (q - 0.37)) - q)) = (0.385 + (2 - 0 - 2 * 0.25 * (1 - 0) / (0.1 + (1 - 1.05 * 3.12 * 0.125 ^ 2) * (0.37 / (0.922 - 0.37)) + 1.97 * 0 * 0.1 * 0.37)) * (n * 0.37) + (1 - 0.25 ^ 2 / (0.1 + (1 - 1.05 * 3.12 * 0.125 ^ 2) * (0.37 / (0.922 - 0.37)) + 1.97 * 0 * 0.1 * 0.37)) * (2 * n ^ 2)) * ((1 - 0.406 * 3.12 * n ^ 2 - q * (2.066 + (1 - 1.74 * n) * ((1 - 0.012) * (1 - 2 * q / (0.922 - 0 * (q - 0.37))) + 0 * n * q))) * (0.922 - 0 * (q - 0.37))) * (1 + 0 * 0) * ((0.922 - 0 * (q - 0.37)) - q) := by ring
    linarith

set_option maxHeartbeats 400000 in
/-- row 2, band B: the price test and the comparison on the smaller side -/
lemma s15_pc2B {n q : ℝ} (l0' : 0.125 ≤ n) (r0' : n ≤ 0.15) (qx : 0.37 ≤ q) (qQ : q ≤ 0.395) :
    n ^ 2 / si_LB n q * 2 * (((0.911 - 0 * (q - 0.37)) - 2 * q - 0.1 * 0.01875 * ((0.911 - 0 * (q - 0.37)) - q)) / ((0.911 - 0 * (q - 0.37)) - q)) ≤ 1 ∧
    n ^ 2 / si_LB n q * q ^ 2 * ((0.911 - 0 * (q - 0.37)) - 2 * q - 0.1 * 0.01875 * ((0.911 - 0 * (q - 0.37)) - q)) * ((0.911 - 0 * (q - 0.37)) - (1 - (1 - 0) ^ 2 / (0.125 + (1 - 1.05 * 3.12 * 0.15 ^ 2) * (0.37 / (0.911 - 0.37)) + 1.97 * 0 * 0.125 * 0.37)) * ((1 - 0.422 * 3.12 * n ^ 2) * (0.911 - 0 * (q - 0.37)) - q * (2.064 * (0.911 - 0 * (q - 0.37)) + (1 - 1.74 * n) * ((1 - 0.01875) * ((0.911 - 0 * (q - 0.37)) - 2 * q) + 0 * n * q * (0.911 - 0 * (q - 0.37))))))
      < (0.375 + (2 - 0 - 2 * 0.268 * (1 - 0) / (0.125 + (1 - 1.05 * 3.12 * 0.15 ^ 2) * (0.37 / (0.911 - 0.37)) + 1.97 * 0 * 0.125 * 0.37)) * (n * 0.37) + (1 - 0.268 ^ 2 / (0.125 + (1 - 1.05 * 3.12 * 0.15 ^ 2) * (0.37 / (0.911 - 0.37)) + 1.97 * 0 * 0.125 * 0.37)) * (2 * n ^ 2)) * ((1 - 0.422 * 3.12 * n ^ 2) * (0.911 - 0 * (q - 0.37)) - q * (2.064 * (0.911 - 0 * (q - 0.37)) + (1 - 1.74 * n) * ((1 - 0.01875) * ((0.911 - 0 * (q - 0.37)) - 2 * q) + 0 * n * q * (0.911 - 0 * (q - 0.37))))) * (1 + 0 * 0) * ((0.911 - 0 * (q - 0.37)) - q) := by
  have n0' : 0.10 ≤ n := le_trans (by norm_num) l0'
  have n1' : n ≤ 0.15 := r0'.trans (by norm_num)
  have np : 0 < n := by linarith
  have q0 : 0 < q := lt_of_lt_of_le (by norm_num) qx
  have eN : (0.911 - 0 * (q - 0.37)) = 0.911 - 0 * q := by ring
  have Np : 0 < (0.911 - 0 * (q - 0.37)) := by linarith
  have Nq : 0 < (0.911 - 0 * (q - 0.37)) - q := by linarith
  have kq : 0 ≤ 1 - 2 * q / (0.911 - 0 * q) := by
    rw [← eN, sub_nonneg, div_le_one Np]; linarith
  have La : 0.640 * n ^ 2 ≤ si_LB n 0.37 := (si_tabLB l0' r0').2.2.2.2.2.2.1
  have Yga : exp 0 * n ^ 2 * 0.37 ^ 2 / si_LB n 0.37 ≤ 0.37 ^ 2 / (0.640) := by
    rw [exp_zero, one_mul, div_le_div_iff₀ (si_LB_pos _ _) (by norm_num)]
    have := mul_le_mul_of_nonneg_left La (sq_nonneg (0.37:ℝ))
    linarith
  have Lc : 0.795 * n ^ 2 ≤ si_LB n 0.395 := (si_tabLB l0' r0').2.2.2.2.2.2.2
  have Ygc : exp 0 * n ^ 2 * 0.395 ^ 2 / si_LB n 0.395 ≤ 0.395 ^ 2 / (0.795) := by
    rw [exp_zero, one_mul, div_le_div_iff₀ (si_LB_pos _ _) (by norm_num)]
    have := mul_le_mul_of_nonneg_left Lc (sq_nonneg (0.395:ℝ))
    linarith
  have Lx : 0.640 * n ^ 2 ≤ si_LB n 0.37 := La
  obtain ⟨K, hK⟩ := s15_logB np
  have J0 : (0:ℝ) < (0.375 + (2 - 0 - 2 * 0.268 * (1 - 0) / (0.125 + (1 - 1.05 * 3.12 * 0.15 ^ 2) * (0.37 / (0.911 - 0.37)) + 1.97 * 0 * 0.125 * 0.37)) * (n * 0.37) + (1 - 0.268 ^ 2 / (0.125 + (1 - 1.05 * 3.12 * 0.15 ^ 2) * (0.37 / (0.911 - 0.37)) + 1.97 * 0 * 0.125 * 0.37)) * (2 * n ^ 2)) := by
    have c1p : (0:ℝ) ≤ (2 - 0 - 2 * 0.268 * (1 - 0) / (0.125 + (1 - 1.05 * 3.12 * 0.15 ^ 2) * (0.37 / (0.911 - 0.37)) + 1.97 * 0 * 0.125 * 0.37)) := by norm_num
    have c2p : (0:ℝ) ≤ (1 - 0.268 ^ 2 / (0.125 + (1 - 1.05 * 3.12 * 0.15 ^ 2) * (0.37 / (0.911 - 0.37)) + 1.97 * 0 * 0.125 * 0.37)) := by norm_num
    have t1 := mul_nonneg c1p (show (0:ℝ) ≤ n * 0.37 from mul_nonneg np.le (by norm_num))
    have t2 := mul_nonneg c2p (show (0:ℝ) ≤ 2 * n ^ 2 from mul_nonneg (by norm_num) (sq_nonneg _))
    linarith
  have Feq : s15_Fr (1 - 0.422 * 3.12 * n ^ 2) 2.064 ((1 - 1.74 * n) * (1 - 0.01875)) ((1 - 1.74 * n) * 0 * n) 0.911 0 q = (1 - 0.422 * 3.12 * n ^ 2 - q * (2.064 + (1 - 1.74 * n) * ((1 - 0.01875) * (1 - 2 * q / (0.911 - 0 * (q - 0.37))) + 0 * n * q))) := by
    rw [eN]
    unfold s15_Fr
    ring
  have Fle := Feq.le
  have Jle : (0.375 + (2 - 0 - 2 * 0.268 * (1 - 0) / (0.125 + (1 - 1.05 * 3.12 * 0.15 ^ 2) * (0.37 / (0.911 - 0.37)) + 1.97 * 0 * 0.125 * 0.37)) * (n * 0.37) + (1 - 0.268 ^ 2 / (0.125 + (1 - 1.05 * 3.12 * 0.15 ^ 2) * (0.37 / (0.911 - 0.37)) + 1.97 * 0 * 0.125 * 0.37)) * (2 * n ^ 2)) ≤ (0.375 + (2 - 0 - 2 * 0.268 * (1 - 0) / (0.125 + (1 - 1.05 * 3.12 * 0.15 ^ 2) * (0.37 / (0.911 - 0.37)) + 1.97 * 0 * 0.125 * 0.37)) * (n * 0.37) + (1 - 0.268 ^ 2 / (0.125 + (1 - 1.05 * 3.12 * 0.15 ^ 2) * (0.37 / (0.911 - 0.37)) + 1.97 * 0 * 0.125 * 0.37)) * (2 * n ^ 2)) := le_rfl
  have D1 : 0 ≤ 1 - 1.74 * n := by linarith
  have kk : ((1 - 1.74 * n) * (1 - 0.01875)) ≤ 0.767829 := by linarith
  have k0 : 0 ≤ ((1 - 1.74 * n) * (1 - 0.01875)) := mul_nonneg D1 (by norm_num)
  have m0 : 0 ≤ ((1 - 1.74 * n) * 0 * n) := mul_nonneg (mul_nonneg D1 (by norm_num)) np.le
  have mm : ((1 - 1.74 * n) * 0 * n) ≤ 0 := by
    have p := mul_nonneg (sub_nonneg.2 l0') (sub_nonneg.2 r0')
    have := sq_nonneg (n - 0.125)
    have := sq_nonneg (n - 0.15)
    nlinarith only [l0', r0', p]
  have ea : (0.37 ^ 2 / (0.640)) * ((0.911 * (1 - 0.001875) - (0 * (1 - 0.001875) + 2 - 0.001875) * 0.37) / (0.911 - (0 + 1) * 0.37))
      * (1 - (1 - (1 - 0) ^ 2 / (0.125 + (1 - 1.05 * 3.12 * 0.15 ^ 2) * (0.37 / (0.911 - 0.37)) + 1.97 * 0 * 0.125 * 0.37)) * s15_Fr (1 - 0.422 * 3.12 * n ^ 2) 2.064 ((1 - 1.74 * n) * (1 - 0.01875)) ((1 - 1.74 * n) * 0 * n) 0.911 0 0.37) * 1.028
      < (0.375 + (2 - 0 - 2 * 0.268 * (1 - 0) / (0.125 + (1 - 1.05 * 3.12 * 0.15 ^ 2) * (0.37 / (0.911 - 0.37)) + 1.97 * 0 * 0.125 * 0.37)) * (n * 0.37) + (1 - 0.268 ^ 2 / (0.125 + (1 - 1.05 * 3.12 * 0.15 ^ 2) * (0.37 / (0.911 - 0.37)) + 1.97 * 0 * 0.125 * 0.37)) * (2 * n ^ 2)) * s15_Fr (1 - 0.422 * 3.12 * n ^ 2) 2.064 ((1 - 1.74 * n) * (1 - 0.01875)) ((1 - 1.74 * n) * 0 * n) 0.911 0 0.37 := by
    have p := mul_nonneg (sub_nonneg.2 l0') (sub_nonneg.2 r0')
    have p1 := mul_nonneg p np.le
    have p2 := mul_nonneg p (sq_nonneg n)
    unfold s15_Fr
    norm_num
    nlinarith only [l0', r0', p, p1, p2]
  have ec : (0.395 ^ 2 / (0.795)) * ((0.911 * (1 - 0.001875) - (0 * (1 - 0.001875) + 2 - 0.001875) * 0.395) / (0.911 - (0 + 1) * 0.395))
      * (1 - (1 - (1 - 0) ^ 2 / (0.125 + (1 - 1.05 * 3.12 * 0.15 ^ 2) * (0.37 / (0.911 - 0.37)) + 1.97 * 0 * 0.125 * 0.37)) * s15_Fr (1 - 0.422 * 3.12 * n ^ 2) 2.064 ((1 - 1.74 * n) * (1 - 0.01875)) ((1 - 1.74 * n) * 0 * n) 0.911 0 0.395) * 1.028
      < (0.375 + (2 - 0 - 2 * 0.268 * (1 - 0) / (0.125 + (1 - 1.05 * 3.12 * 0.15 ^ 2) * (0.37 / (0.911 - 0.37)) + 1.97 * 0 * 0.125 * 0.37)) * (n * 0.37) + (1 - 0.268 ^ 2 / (0.125 + (1 - 1.05 * 3.12 * 0.15 ^ 2) * (0.37 / (0.911 - 0.37)) + 1.97 * 0 * 0.125 * 0.37)) * (2 * n ^ 2)) * s15_Fr (1 - 0.422 * 3.12 * n ^ 2) 2.064 ((1 - 1.74 * n) * (1 - 0.01875)) ((1 - 1.74 * n) * 0 * n) 0.911 0 0.395 := by
    have p := mul_nonneg (sub_nonneg.2 l0') (sub_nonneg.2 r0')
    have p1 := mul_nonneg p np.le
    have p2 := mul_nonneg p (sq_nonneg n)
    unfold s15_Fr
    norm_num
    nlinarith only [l0', r0', p, p1, p2]
  have C0 : (1.103:ℝ) ≤ (2.2:ℝ) ^ n := by
    have h : (1.103:ℝ) ≤ (2.2:ℝ) ^ (((1:ℕ):ℝ) / (8:ℕ)) :=
      s15_le_rp (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    refine h.trans (rpow_le_rpow_of_exponent_le (by norm_num) ?_)
    refine le_trans (le_of_eq (by norm_num)) l0'
  have main := s15_piece (L := si_LB n) (n := n) (n0 := 0.13) (K := K) (q := q) (a := 0.37) (c := 0.395)
    (A := (1 - 0.422 * 3.12 * n ^ 2)) (H := 2.064) (κ := ((1 - 1.74 * n) * (1 - 0.01875))) (μ := ((1 - 1.74 * n) * 0 * n)) (N0 := 0.911) (s := 0) (e := 0.001875) (c0 := (1 - (1 - 0) ^ 2 / (0.125 + (1 - 1.05 * 3.12 * 0.15 ^ 2) * (0.37 / (0.911 - 0.37)) + 1.97 * 0 * 0.125 * 0.37)))
    (J := (0.375 + (2 - 0 - 2 * 0.268 * (1 - 0) / (0.125 + (1 - 1.05 * 3.12 * 0.15 ^ 2) * (0.37 / (0.911 - 0.37)) + 1.97 * 0 * 0.125 * 0.37)) * (n * 0.37) + (1 - 0.268 ^ 2 / (0.125 + (1 - 1.05 * 3.12 * 0.15 ^ 2) * (0.37 / (0.911 - 0.37)) + 1.97 * 0 * 0.125 * 0.37)) * (2 * n ^ 2))) (MF := 3) (M := 56) (ρ := 0.36) (E0 := 0) (Fac := 1.028) (Ya := (0.37 ^ 2 / (0.640))) (Yc := (0.395 ^ 2 / (0.795)))
    (C := 1.103) (l := 0.125) (n0b := 1.04) (κm := 0.767829) (μm := 0) (v := 0) (F1b := 1.5) (Fm := 3.38)
    (Fu := 0.216)
    n0' n1' (by norm_num) (by norm_num) l0' (by rw [div_le_iff₀ np]; linarith) (by norm_num) (by norm_num) (by norm_num) qx
    (qQ.trans (by norm_num)) (fun x => si_LB_pos _ _) hK (by norm_num) (by norm_num) k0 kk m0 mm
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by have := pow_le_pow_left₀ np.le r0' 2; norm_num at this ⊢; linarith)
    (by have := pow_le_pow_left₀ (by norm_num) l0' 2; norm_num at this ⊢; linarith)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) C0 (by norm_num) (by norm_num) (by norm_num)
    (by
      have h : log 1.41617 ≤ 0.36 := si_lub (by norm_num) (by norm_num)
      rw [← log_div (by norm_num) (by norm_num)]
      exact (log_le_log (by norm_num) (by norm_num)).trans h)
    (by
      have h : (0.02058 : ℝ) ≤ log 1.028 := si_llb (by norm_num) (by norm_num)
      exact le_trans (by norm_num) h)
    (by norm_num) J0 Yga Ygc ea ec
  obtain ⟨Fp, ineq⟩ := main
  have eB : 0.911 * (1 - 0.001875) - (0 * (1 - 0.001875) + 2 - 0.001875) * q = ((0.911 - 0 * (q - 0.37)) - 2 * q - 0.1 * 0.01875 * ((0.911 - 0 * (q - 0.37)) - q)) := by ring
  have eD : 0.911 - (0 + 1) * q = (0.911 - 0 * (q - 0.37)) - q := by ring
  rw [eB, eD] at ineq
  have Lp := si_LB_pos n q
  have mono := si_monoB l0' r0' (show 0.37 ∈ Set.Icc (0.28:ℝ) 0.429 by constructor <;> norm_num)
    (show q ∈ Set.Icc (0.28:ℝ) 0.429 from ⟨le_trans (by norm_num) qx, qQ.trans (by norm_num)⟩) qx
  have Kp : 0 < ((0.911 - 0 * (q - 0.37)) - 2 * q - 0.1 * 0.01875 * ((0.911 - 0 * (q - 0.37)) - q)) := by
    rw [← eB]
    have := mul_le_mul_of_nonneg_left qQ (show (0:ℝ) ≤ 0 * (1 - 0.001875) + 2 - 0.001875 by norm_num)
    norm_num at this ⊢
    linarith
  constructor
  · have K1 : 2 * (((0.911 - 0 * (q - 0.37)) - 2 * q - 0.1 * 0.01875 * ((0.911 - 0 * (q - 0.37)) - q)) / ((0.911 - 0 * (q - 0.37)) - q)) ≤ 0.640 := by
      rw [← mul_div_assoc, div_le_iff₀ Nq]
      norm_num
      linarith
    have m := mul_le_mul_of_nonneg_left K1 (sq_nonneg n)
    have e1 : n ^ 2 / si_LB n q * 2 * (((0.911 - 0 * (q - 0.37)) - 2 * q - 0.1 * 0.01875 * ((0.911 - 0 * (q - 0.37)) - q)) / ((0.911 - 0 * (q - 0.37)) - q))
        = n ^ 2 * (2 * (((0.911 - 0 * (q - 0.37)) - 2 * q - 0.1 * 0.01875 * ((0.911 - 0 * (q - 0.37)) - q)) / ((0.911 - 0 * (q - 0.37)) - q))) / si_LB n q := by ring
    rw [e1, div_le_one Lp]
    linarith
  · have Fn : 0 < (1 - 0.422 * 3.12 * n ^ 2 - q * (2.064 + (1 - 1.74 * n) * ((1 - 0.01875) * (1 - 2 * q / (0.911 - 0 * (q - 0.37))) + 0 * n * q))) := lt_of_lt_of_le Fp Fle
    have J1 := mul_le_mul Jle Fle Fp.le (le_trans J0.le Jle)
    have Lc : 1 - (1 - (1 - 0) ^ 2 / (0.125 + (1 - 1.05 * 3.12 * 0.15 ^ 2) * (0.37 / (0.911 - 0.37)) + 1.97 * 0 * 0.125 * 0.37)) * (1 - 0.422 * 3.12 * n ^ 2 - q * (2.064 + (1 - 1.74 * n) * ((1 - 0.01875) * (1 - 2 * q / (0.911 - 0 * (q - 0.37))) + 0 * n * q))) ≤ 1 - (1 - (1 - 0) ^ 2 / (0.125 + (1 - 1.05 * 3.12 * 0.15 ^ 2) * (0.37 / (0.911 - 0.37)) + 1.97 * 0 * 0.125 * 0.37)) * s15_Fr (1 - 0.422 * 3.12 * n ^ 2) 2.064 ((1 - 1.74 * n) * (1 - 0.01875)) ((1 - 1.74 * n) * 0 * n) 0.911 0 q := le_of_eq (by rw [Feq])
    have XB : 0 ≤ n ^ 2 * q ^ 2 / si_LB n q * (((0.911 - 0 * (q - 0.37)) - 2 * q - 0.1 * 0.01875 * ((0.911 - 0 * (q - 0.37)) - q)) / ((0.911 - 0 * (q - 0.37)) - q)) :=
      mul_nonneg (div_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _)) Lp.le) (div_nonneg Kp.le Nq.le)
    have main := ((mul_le_mul_of_nonneg_left Lc XB).trans_lt ineq).trans_le J1
    have eF : (1 - 0.422 * 3.12 * n ^ 2 - q * (2.064 + (1 - 1.74 * n) * ((1 - 0.01875) * (1 - 2 * q / (0.911 - 0 * (q - 0.37))) + 0 * n * q))) * (0.911 - 0 * (q - 0.37)) = ((1 - 0.422 * 3.12 * n ^ 2) * (0.911 - 0 * (q - 0.37)) - q * (2.064 * (0.911 - 0 * (q - 0.37)) + (1 - 1.74 * n) * ((1 - 0.01875) * ((0.911 - 0 * (q - 0.37)) - 2 * q) + 0 * n * q * (0.911 - 0 * (q - 0.37))))) := by
      have e : 2 * q / (0.911 - 0 * (q - 0.37)) * (0.911 - 0 * (q - 0.37)) = 2 * q := div_mul_cancel₀ _ Np.ne'
      linear_combination (-(q * (1 - 1.74 * n) * (1 - 0.01875))) * (-e)
    rw [← eF]
    have m := mul_lt_mul_of_pos_right main (mul_pos Np Nq)
    have e1 : n ^ 2 * q ^ 2 / si_LB n q * (((0.911 - 0 * (q - 0.37)) - 2 * q - 0.1 * 0.01875 * ((0.911 - 0 * (q - 0.37)) - q)) / ((0.911 - 0 * (q - 0.37)) - q)) * (1 - (1 - (1 - 0) ^ 2 / (0.125 + (1 - 1.05 * 3.12 * 0.15 ^ 2) * (0.37 / (0.911 - 0.37)) + 1.97 * 0 * 0.125 * 0.37)) * (1 - 0.422 * 3.12 * n ^ 2 - q * (2.064 + (1 - 1.74 * n) * ((1 - 0.01875) * (1 - 2 * q / (0.911 - 0 * (q - 0.37))) + 0 * n * q)))) * ((0.911 - 0 * (q - 0.37)) * ((0.911 - 0 * (q - 0.37)) - q))
        = n ^ 2 / si_LB n q * q ^ 2 * ((0.911 - 0 * (q - 0.37)) - 2 * q - 0.1 * 0.01875 * ((0.911 - 0 * (q - 0.37)) - q)) * ((0.911 - 0 * (q - 0.37)) - (1 - (1 - 0) ^ 2 / (0.125 + (1 - 1.05 * 3.12 * 0.15 ^ 2) * (0.37 / (0.911 - 0.37)) + 1.97 * 0 * 0.125 * 0.37)) * ((1 - 0.422 * 3.12 * n ^ 2 - q * (2.064 + (1 - 1.74 * n) * ((1 - 0.01875) * (1 - 2 * q / (0.911 - 0 * (q - 0.37))) + 0 * n * q))) * (0.911 - 0 * (q - 0.37)))) := by
      have alg : ∀ X B D c F M : ℝ, D ≠ 0 → X * (B / D) * (1 - c * F) * (M * D) = X * B * (M - c * (F * M)) := by
        intro X B D c F M hD
        have e : B / D * D = B := div_mul_cancel₀ _ hD
        linear_combination (X * (1 - c * F) * M) * e
      rw [alg _ _ _ _ _ _ Nq.ne']
      ring
    have e2 : (0.375 + (2 - 0 - 2 * 0.268 * (1 - 0) / (0.125 + (1 - 1.05 * 3.12 * 0.15 ^ 2) * (0.37 / (0.911 - 0.37)) + 1.97 * 0 * 0.125 * 0.37)) * (n * 0.37) + (1 - 0.268 ^ 2 / (0.125 + (1 - 1.05 * 3.12 * 0.15 ^ 2) * (0.37 / (0.911 - 0.37)) + 1.97 * 0 * 0.125 * 0.37)) * (2 * n ^ 2)) * (1 - 0.422 * 3.12 * n ^ 2 - q * (2.064 + (1 - 1.74 * n) * ((1 - 0.01875) * (1 - 2 * q / (0.911 - 0 * (q - 0.37))) + 0 * n * q))) * ((0.911 - 0 * (q - 0.37)) * ((0.911 - 0 * (q - 0.37)) - q)) = (0.375 + (2 - 0 - 2 * 0.268 * (1 - 0) / (0.125 + (1 - 1.05 * 3.12 * 0.15 ^ 2) * (0.37 / (0.911 - 0.37)) + 1.97 * 0 * 0.125 * 0.37)) * (n * 0.37) + (1 - 0.268 ^ 2 / (0.125 + (1 - 1.05 * 3.12 * 0.15 ^ 2) * (0.37 / (0.911 - 0.37)) + 1.97 * 0 * 0.125 * 0.37)) * (2 * n ^ 2)) * ((1 - 0.422 * 3.12 * n ^ 2 - q * (2.064 + (1 - 1.74 * n) * ((1 - 0.01875) * (1 - 2 * q / (0.911 - 0 * (q - 0.37))) + 0 * n * q))) * (0.911 - 0 * (q - 0.37))) * (1 + 0 * 0) * ((0.911 - 0 * (q - 0.37)) - q) := by ring
    linarith

set_option maxHeartbeats 400000 in
/-- row 3, band A: the price test and the comparison on the smaller side -/
lemma s15_pc3A {n q : ℝ} (l0' : 0.1 ≤ n) (r0' : n ≤ 0.125) (qx : 0.395 ≤ q) (qQ : q ≤ 0.411) :
    n ^ 2 / si_LA n q * 3.1 * (((0.922 - 0 * (q - 0.395)) - 2 * q - 0.15 * 0.0186 * ((0.922 - 0 * (q - 0.395)) - q)) / ((0.922 - 0 * (q - 0.395)) - q)) ≤ 1 ∧
    n ^ 2 / si_LA n q * q ^ 2 * ((0.922 - 0 * (q - 0.395)) - 2 * q - 0.15 * 0.0186 * ((0.922 - 0 * (q - 0.395)) - q)) * ((0.922 - 0 * (q - 0.395)) - (1 - (1 - 0) ^ 2 / (0.1 + (1 - 1.02 * 4.55 * 0.125 ^ 2) * (0.395 / (0.922 - 0.395)) + 1.97 * 0 * 0.1 * 0.395)) * ((1 - 0.406 * 4.55 * n ^ 2) * (0.922 - 0 * (q - 0.395)) - q * (2.066 * (0.922 - 0 * (q - 0.395)) + (1 - 1.74 * n) * ((1 - 0.0186) * ((0.922 - 0 * (q - 0.395)) - 2 * q) + 0 * n * q * (0.922 - 0 * (q - 0.395))))))
      < (0.385 + (2 - 0 - 2 * 0.25 * (1 - 0) / (0.1 + (1 - 1.02 * 4.55 * 0.125 ^ 2) * (0.395 / (0.922 - 0.395)) + 1.97 * 0 * 0.1 * 0.395)) * (n * 0.395) + (1 - 0.25 ^ 2 / (0.1 + (1 - 1.02 * 4.55 * 0.125 ^ 2) * (0.395 / (0.922 - 0.395)) + 1.97 * 0 * 0.1 * 0.395)) * (3.1 * n ^ 2)) * ((1 - 0.406 * 4.55 * n ^ 2) * (0.922 - 0 * (q - 0.395)) - q * (2.066 * (0.922 - 0 * (q - 0.395)) + (1 - 1.74 * n) * ((1 - 0.0186) * ((0.922 - 0 * (q - 0.395)) - 2 * q) + 0 * n * q * (0.922 - 0 * (q - 0.395))))) * (1 + 0 * 0) * ((0.922 - 0 * (q - 0.395)) - q) := by
  have n0' : 0.10 ≤ n := le_trans (by norm_num) l0'
  have n1' : n ≤ 0.15 := r0'.trans (by norm_num)
  have np : 0 < n := by linarith
  have q0 : 0 < q := lt_of_lt_of_le (by norm_num) qx
  have eN : (0.922 - 0 * (q - 0.395)) = 0.922 - 0 * q := by ring
  have Np : 0 < (0.922 - 0 * (q - 0.395)) := by linarith
  have Nq : 0 < (0.922 - 0 * (q - 0.395)) - q := by linarith
  have kq : 0 ≤ 1 - 2 * q / (0.922 - 0 * q) := by
    rw [← eN, sub_nonneg, div_le_one Np]; linarith
  have La : 0.950 * n ^ 2 ≤ si_LA n 0.395 := (si_tabLA n0' r0').2.2.2.2.2.2.2
  have Yga : exp 0 * n ^ 2 * 0.395 ^ 2 / si_LA n 0.395 ≤ 0.395 ^ 2 / (0.950) := by
    rw [exp_zero, one_mul, div_le_div_iff₀ (si_LA_pos _ _) (by norm_num)]
    have := mul_le_mul_of_nonneg_left La (sq_nonneg (0.395:ℝ))
    linarith
  have Lc : 0.97 * 1.208 * n ^ 2 ≤ si_LA n 0.414 := (si_tabLA n0' r0').2.2.2.2.2.1
  have Ygc : exp 0 * n ^ 2 * 0.414 ^ 2 / si_LA n 0.414 ≤ 0.414 ^ 2 / (0.97 * 1.208) := by
    rw [exp_zero, one_mul, div_le_div_iff₀ (si_LA_pos _ _) (by norm_num)]
    have := mul_le_mul_of_nonneg_left Lc (sq_nonneg (0.414:ℝ))
    linarith
  have Lx : 0.950 * n ^ 2 ≤ si_LA n 0.395 := La
  obtain ⟨K, hK⟩ := s15_logA np
  have J0 : (0:ℝ) < (0.385 + (2 - 0 - 2 * 0.25 * (1 - 0) / (0.1 + (1 - 1.02 * 4.55 * 0.125 ^ 2) * (0.395 / (0.922 - 0.395)) + 1.97 * 0 * 0.1 * 0.395)) * (n * 0.395) + (1 - 0.25 ^ 2 / (0.1 + (1 - 1.02 * 4.55 * 0.125 ^ 2) * (0.395 / (0.922 - 0.395)) + 1.97 * 0 * 0.1 * 0.395)) * (3.1 * n ^ 2)) := by
    have c1p : (0:ℝ) ≤ (2 - 0 - 2 * 0.25 * (1 - 0) / (0.1 + (1 - 1.02 * 4.55 * 0.125 ^ 2) * (0.395 / (0.922 - 0.395)) + 1.97 * 0 * 0.1 * 0.395)) := by norm_num
    have c2p : (0:ℝ) ≤ (1 - 0.25 ^ 2 / (0.1 + (1 - 1.02 * 4.55 * 0.125 ^ 2) * (0.395 / (0.922 - 0.395)) + 1.97 * 0 * 0.1 * 0.395)) := by norm_num
    have t1 := mul_nonneg c1p (show (0:ℝ) ≤ n * 0.395 from mul_nonneg np.le (by norm_num))
    have t2 := mul_nonneg c2p (show (0:ℝ) ≤ 3.1 * n ^ 2 from mul_nonneg (by norm_num) (sq_nonneg _))
    linarith
  have Feq : s15_Fr (1 - 0.406 * 4.55 * n ^ 2) 2.066 ((1 - 1.74 * n) * (1 - 0.0186)) ((1 - 1.74 * n) * 0 * n) 0.922 0 q = (1 - 0.406 * 4.55 * n ^ 2 - q * (2.066 + (1 - 1.74 * n) * ((1 - 0.0186) * (1 - 2 * q / (0.922 - 0 * (q - 0.395))) + 0 * n * q))) := by
    rw [eN]
    unfold s15_Fr
    ring
  have Fle := Feq.le
  have Jle : (0.385 + (2 - 0 - 2 * 0.25 * (1 - 0) / (0.1 + (1 - 1.02 * 4.55 * 0.125 ^ 2) * (0.395 / (0.922 - 0.395)) + 1.97 * 0 * 0.1 * 0.395)) * (n * 0.395) + (1 - 0.25 ^ 2 / (0.1 + (1 - 1.02 * 4.55 * 0.125 ^ 2) * (0.395 / (0.922 - 0.395)) + 1.97 * 0 * 0.1 * 0.395)) * (3.1 * n ^ 2)) ≤ (0.385 + (2 - 0 - 2 * 0.25 * (1 - 0) / (0.1 + (1 - 1.02 * 4.55 * 0.125 ^ 2) * (0.395 / (0.922 - 0.395)) + 1.97 * 0 * 0.1 * 0.395)) * (n * 0.395) + (1 - 0.25 ^ 2 / (0.1 + (1 - 1.02 * 4.55 * 0.125 ^ 2) * (0.395 / (0.922 - 0.395)) + 1.97 * 0 * 0.1 * 0.395)) * (3.1 * n ^ 2)) := le_rfl
  have D1 : 0 ≤ 1 - 1.74 * n := by linarith
  have kk : ((1 - 1.74 * n) * (1 - 0.0186)) ≤ 0.810637 := by linarith
  have k0 : 0 ≤ ((1 - 1.74 * n) * (1 - 0.0186)) := mul_nonneg D1 (by norm_num)
  have m0 : 0 ≤ ((1 - 1.74 * n) * 0 * n) := mul_nonneg (mul_nonneg D1 (by norm_num)) np.le
  have mm : ((1 - 1.74 * n) * 0 * n) ≤ 0 := by
    have p := mul_nonneg (sub_nonneg.2 l0') (sub_nonneg.2 r0')
    have := sq_nonneg (n - 0.1)
    have := sq_nonneg (n - 0.125)
    nlinarith only [l0', r0', p]
  have ea : (0.395 ^ 2 / (0.950)) * ((0.922 * (1 - 0.00279) - (0 * (1 - 0.00279) + 2 - 0.00279) * 0.395) / (0.922 - (0 + 1) * 0.395))
      * (1 - (1 - (1 - 0) ^ 2 / (0.1 + (1 - 1.02 * 4.55 * 0.125 ^ 2) * (0.395 / (0.922 - 0.395)) + 1.97 * 0 * 0.1 * 0.395)) * s15_Fr (1 - 0.406 * 4.55 * n ^ 2) 2.066 ((1 - 1.74 * n) * (1 - 0.0186)) ((1 - 1.74 * n) * 0 * n) 0.922 0 0.395) * 1.025
      < (0.385 + (2 - 0 - 2 * 0.25 * (1 - 0) / (0.1 + (1 - 1.02 * 4.55 * 0.125 ^ 2) * (0.395 / (0.922 - 0.395)) + 1.97 * 0 * 0.1 * 0.395)) * (n * 0.395) + (1 - 0.25 ^ 2 / (0.1 + (1 - 1.02 * 4.55 * 0.125 ^ 2) * (0.395 / (0.922 - 0.395)) + 1.97 * 0 * 0.1 * 0.395)) * (3.1 * n ^ 2)) * s15_Fr (1 - 0.406 * 4.55 * n ^ 2) 2.066 ((1 - 1.74 * n) * (1 - 0.0186)) ((1 - 1.74 * n) * 0 * n) 0.922 0 0.395 := by
    have p := mul_nonneg (sub_nonneg.2 l0') (sub_nonneg.2 r0')
    have p1 := mul_nonneg p np.le
    have p2 := mul_nonneg p (sq_nonneg n)
    unfold s15_Fr
    norm_num
    nlinarith only [l0', r0', p, p1, p2]
  have ec : (0.414 ^ 2 / (0.97 * 1.208)) * ((0.922 * (1 - 0.00279) - (0 * (1 - 0.00279) + 2 - 0.00279) * 0.414) / (0.922 - (0 + 1) * 0.414))
      * (1 - (1 - (1 - 0) ^ 2 / (0.1 + (1 - 1.02 * 4.55 * 0.125 ^ 2) * (0.395 / (0.922 - 0.395)) + 1.97 * 0 * 0.1 * 0.395)) * s15_Fr (1 - 0.406 * 4.55 * n ^ 2) 2.066 ((1 - 1.74 * n) * (1 - 0.0186)) ((1 - 1.74 * n) * 0 * n) 0.922 0 0.414) * 1.025
      < (0.385 + (2 - 0 - 2 * 0.25 * (1 - 0) / (0.1 + (1 - 1.02 * 4.55 * 0.125 ^ 2) * (0.395 / (0.922 - 0.395)) + 1.97 * 0 * 0.1 * 0.395)) * (n * 0.395) + (1 - 0.25 ^ 2 / (0.1 + (1 - 1.02 * 4.55 * 0.125 ^ 2) * (0.395 / (0.922 - 0.395)) + 1.97 * 0 * 0.1 * 0.395)) * (3.1 * n ^ 2)) * s15_Fr (1 - 0.406 * 4.55 * n ^ 2) 2.066 ((1 - 1.74 * n) * (1 - 0.0186)) ((1 - 1.74 * n) * 0 * n) 0.922 0 0.414 := by
    have p := mul_nonneg (sub_nonneg.2 l0') (sub_nonneg.2 r0')
    have p1 := mul_nonneg p np.le
    have p2 := mul_nonneg p (sq_nonneg n)
    unfold s15_Fr
    norm_num
    nlinarith only [l0', r0', p, p1, p2]
  have C0 : (1.082:ℝ) ≤ (2.2:ℝ) ^ n := by
    have h : (1.082:ℝ) ≤ (2.2:ℝ) ^ (((1:ℕ):ℝ) / (10:ℕ)) :=
      s15_le_rp (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    refine h.trans (rpow_le_rpow_of_exponent_le (by norm_num) ?_)
    refine le_trans (le_of_eq (by norm_num)) l0'
  have main := s15_piece (L := si_LA n) (n := n) (n0 := n) (K := K) (q := q) (a := 0.395) (c := 0.414)
    (A := (1 - 0.406 * 4.55 * n ^ 2)) (H := 2.066) (κ := ((1 - 1.74 * n) * (1 - 0.0186))) (μ := ((1 - 1.74 * n) * 0 * n)) (N0 := 0.922) (s := 0) (e := 0.00279) (c0 := (1 - (1 - 0) ^ 2 / (0.1 + (1 - 1.02 * 4.55 * 0.125 ^ 2) * (0.395 / (0.922 - 0.395)) + 1.97 * 0 * 0.1 * 0.395)))
    (J := (0.385 + (2 - 0 - 2 * 0.25 * (1 - 0) / (0.1 + (1 - 1.02 * 4.55 * 0.125 ^ 2) * (0.395 / (0.922 - 0.395)) + 1.97 * 0 * 0.1 * 0.395)) * (n * 0.395) + (1 - 0.25 ^ 2 / (0.1 + (1 - 1.02 * 4.55 * 0.125 ^ 2) * (0.395 / (0.922 - 0.395)) + 1.97 * 0 * 0.1 * 0.395)) * (3.1 * n ^ 2))) (MF := 3) (M := 56) (ρ := 0.36) (E0 := 0) (Fac := 1.025) (Ya := (0.395 ^ 2 / (0.950))) (Yc := (0.414 ^ 2 / (0.97 * 1.208)))
    (C := 1.082) (l := 0.1) (n0b := 1) (κm := 0.810637) (μm := 0) (v := 0) (F1b := 1.42) (Fm := 3.52)
    (Fu := 0.166)
    n0' n1' np.le (by norm_num) l0' (le_of_eq (div_self np.ne')) (by norm_num) (by norm_num) (by norm_num) qx
    (qQ.trans (by norm_num)) (fun x => si_LA_pos _ _) hK (by norm_num) (by norm_num) k0 kk m0 mm
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by have := pow_le_pow_left₀ np.le r0' 2; norm_num at this ⊢; linarith)
    (by have := pow_le_pow_left₀ (by norm_num) l0' 2; norm_num at this ⊢; linarith)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) C0 (by norm_num) (by norm_num) (by norm_num)
    (by
      have h : log 1.40988 ≤ 0.36 := si_lub (by norm_num) (by norm_num)
      rw [← log_div (by norm_num) (by norm_num)]
      exact (log_le_log (by norm_num) (by norm_num)).trans h)
    (by
      have h : (0.01873 : ℝ) ≤ log 1.025 := si_llb (by norm_num) (by norm_num)
      exact le_trans (by norm_num) h)
    (by norm_num) J0 Yga Ygc ea ec
  obtain ⟨Fp, ineq⟩ := main
  have eB : 0.922 * (1 - 0.00279) - (0 * (1 - 0.00279) + 2 - 0.00279) * q = ((0.922 - 0 * (q - 0.395)) - 2 * q - 0.15 * 0.0186 * ((0.922 - 0 * (q - 0.395)) - q)) := by ring
  have eD : 0.922 - (0 + 1) * q = (0.922 - 0 * (q - 0.395)) - q := by ring
  rw [eB, eD] at ineq
  have Lp := si_LA_pos n q
  have mono := si_monoA n0' r0' (show 0.395 ∈ Set.Icc (0.28:ℝ) 0.429 by constructor <;> norm_num)
    (show q ∈ Set.Icc (0.28:ℝ) 0.429 from ⟨le_trans (by norm_num) qx, qQ.trans (by norm_num)⟩) qx
  have Kp : 0 < ((0.922 - 0 * (q - 0.395)) - 2 * q - 0.15 * 0.0186 * ((0.922 - 0 * (q - 0.395)) - q)) := by
    rw [← eB]
    have := mul_le_mul_of_nonneg_left qQ (show (0:ℝ) ≤ 0 * (1 - 0.00279) + 2 - 0.00279 by norm_num)
    norm_num at this ⊢
    linarith
  constructor
  · have K1 : 3.1 * (((0.922 - 0 * (q - 0.395)) - 2 * q - 0.15 * 0.0186 * ((0.922 - 0 * (q - 0.395)) - q)) / ((0.922 - 0 * (q - 0.395)) - q)) ≤ 0.950 := by
      rw [← mul_div_assoc, div_le_iff₀ Nq]
      norm_num
      linarith
    have m := mul_le_mul_of_nonneg_left K1 (sq_nonneg n)
    have e1 : n ^ 2 / si_LA n q * 3.1 * (((0.922 - 0 * (q - 0.395)) - 2 * q - 0.15 * 0.0186 * ((0.922 - 0 * (q - 0.395)) - q)) / ((0.922 - 0 * (q - 0.395)) - q))
        = n ^ 2 * (3.1 * (((0.922 - 0 * (q - 0.395)) - 2 * q - 0.15 * 0.0186 * ((0.922 - 0 * (q - 0.395)) - q)) / ((0.922 - 0 * (q - 0.395)) - q))) / si_LA n q := by ring
    rw [e1, div_le_one Lp]
    linarith
  · have Fn : 0 < (1 - 0.406 * 4.55 * n ^ 2 - q * (2.066 + (1 - 1.74 * n) * ((1 - 0.0186) * (1 - 2 * q / (0.922 - 0 * (q - 0.395))) + 0 * n * q))) := lt_of_lt_of_le Fp Fle
    have J1 := mul_le_mul Jle Fle Fp.le (le_trans J0.le Jle)
    have Lc : 1 - (1 - (1 - 0) ^ 2 / (0.1 + (1 - 1.02 * 4.55 * 0.125 ^ 2) * (0.395 / (0.922 - 0.395)) + 1.97 * 0 * 0.1 * 0.395)) * (1 - 0.406 * 4.55 * n ^ 2 - q * (2.066 + (1 - 1.74 * n) * ((1 - 0.0186) * (1 - 2 * q / (0.922 - 0 * (q - 0.395))) + 0 * n * q))) ≤ 1 - (1 - (1 - 0) ^ 2 / (0.1 + (1 - 1.02 * 4.55 * 0.125 ^ 2) * (0.395 / (0.922 - 0.395)) + 1.97 * 0 * 0.1 * 0.395)) * s15_Fr (1 - 0.406 * 4.55 * n ^ 2) 2.066 ((1 - 1.74 * n) * (1 - 0.0186)) ((1 - 1.74 * n) * 0 * n) 0.922 0 q := le_of_eq (by rw [Feq])
    have XB : 0 ≤ n ^ 2 * q ^ 2 / si_LA n q * (((0.922 - 0 * (q - 0.395)) - 2 * q - 0.15 * 0.0186 * ((0.922 - 0 * (q - 0.395)) - q)) / ((0.922 - 0 * (q - 0.395)) - q)) :=
      mul_nonneg (div_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _)) Lp.le) (div_nonneg Kp.le Nq.le)
    have main := ((mul_le_mul_of_nonneg_left Lc XB).trans_lt ineq).trans_le J1
    have eF : (1 - 0.406 * 4.55 * n ^ 2 - q * (2.066 + (1 - 1.74 * n) * ((1 - 0.0186) * (1 - 2 * q / (0.922 - 0 * (q - 0.395))) + 0 * n * q))) * (0.922 - 0 * (q - 0.395)) = ((1 - 0.406 * 4.55 * n ^ 2) * (0.922 - 0 * (q - 0.395)) - q * (2.066 * (0.922 - 0 * (q - 0.395)) + (1 - 1.74 * n) * ((1 - 0.0186) * ((0.922 - 0 * (q - 0.395)) - 2 * q) + 0 * n * q * (0.922 - 0 * (q - 0.395))))) := by
      have e : 2 * q / (0.922 - 0 * (q - 0.395)) * (0.922 - 0 * (q - 0.395)) = 2 * q := div_mul_cancel₀ _ Np.ne'
      linear_combination (-(q * (1 - 1.74 * n) * (1 - 0.0186))) * (-e)
    rw [← eF]
    have m := mul_lt_mul_of_pos_right main (mul_pos Np Nq)
    have e1 : n ^ 2 * q ^ 2 / si_LA n q * (((0.922 - 0 * (q - 0.395)) - 2 * q - 0.15 * 0.0186 * ((0.922 - 0 * (q - 0.395)) - q)) / ((0.922 - 0 * (q - 0.395)) - q)) * (1 - (1 - (1 - 0) ^ 2 / (0.1 + (1 - 1.02 * 4.55 * 0.125 ^ 2) * (0.395 / (0.922 - 0.395)) + 1.97 * 0 * 0.1 * 0.395)) * (1 - 0.406 * 4.55 * n ^ 2 - q * (2.066 + (1 - 1.74 * n) * ((1 - 0.0186) * (1 - 2 * q / (0.922 - 0 * (q - 0.395))) + 0 * n * q)))) * ((0.922 - 0 * (q - 0.395)) * ((0.922 - 0 * (q - 0.395)) - q))
        = n ^ 2 / si_LA n q * q ^ 2 * ((0.922 - 0 * (q - 0.395)) - 2 * q - 0.15 * 0.0186 * ((0.922 - 0 * (q - 0.395)) - q)) * ((0.922 - 0 * (q - 0.395)) - (1 - (1 - 0) ^ 2 / (0.1 + (1 - 1.02 * 4.55 * 0.125 ^ 2) * (0.395 / (0.922 - 0.395)) + 1.97 * 0 * 0.1 * 0.395)) * ((1 - 0.406 * 4.55 * n ^ 2 - q * (2.066 + (1 - 1.74 * n) * ((1 - 0.0186) * (1 - 2 * q / (0.922 - 0 * (q - 0.395))) + 0 * n * q))) * (0.922 - 0 * (q - 0.395)))) := by
      have alg : ∀ X B D c F M : ℝ, D ≠ 0 → X * (B / D) * (1 - c * F) * (M * D) = X * B * (M - c * (F * M)) := by
        intro X B D c F M hD
        have e : B / D * D = B := div_mul_cancel₀ _ hD
        linear_combination (X * (1 - c * F) * M) * e
      rw [alg _ _ _ _ _ _ Nq.ne']
      ring
    have e2 : (0.385 + (2 - 0 - 2 * 0.25 * (1 - 0) / (0.1 + (1 - 1.02 * 4.55 * 0.125 ^ 2) * (0.395 / (0.922 - 0.395)) + 1.97 * 0 * 0.1 * 0.395)) * (n * 0.395) + (1 - 0.25 ^ 2 / (0.1 + (1 - 1.02 * 4.55 * 0.125 ^ 2) * (0.395 / (0.922 - 0.395)) + 1.97 * 0 * 0.1 * 0.395)) * (3.1 * n ^ 2)) * (1 - 0.406 * 4.55 * n ^ 2 - q * (2.066 + (1 - 1.74 * n) * ((1 - 0.0186) * (1 - 2 * q / (0.922 - 0 * (q - 0.395))) + 0 * n * q))) * ((0.922 - 0 * (q - 0.395)) * ((0.922 - 0 * (q - 0.395)) - q)) = (0.385 + (2 - 0 - 2 * 0.25 * (1 - 0) / (0.1 + (1 - 1.02 * 4.55 * 0.125 ^ 2) * (0.395 / (0.922 - 0.395)) + 1.97 * 0 * 0.1 * 0.395)) * (n * 0.395) + (1 - 0.25 ^ 2 / (0.1 + (1 - 1.02 * 4.55 * 0.125 ^ 2) * (0.395 / (0.922 - 0.395)) + 1.97 * 0 * 0.1 * 0.395)) * (3.1 * n ^ 2)) * ((1 - 0.406 * 4.55 * n ^ 2 - q * (2.066 + (1 - 1.74 * n) * ((1 - 0.0186) * (1 - 2 * q / (0.922 - 0 * (q - 0.395))) + 0 * n * q))) * (0.922 - 0 * (q - 0.395))) * (1 + 0 * 0) * ((0.922 - 0 * (q - 0.395)) - q) := by ring
    linarith

set_option maxHeartbeats 400000 in
/-- row 3, band B: the price test and the comparison on the smaller side -/
lemma s15_pc3B {n q : ℝ} (l0' : 0.125 ≤ n) (r0' : n ≤ 0.15) (qx : 0.395 ≤ q) (qQ : q ≤ 0.411) :
    n ^ 2 / si_LB n q * 3.1 * (((0.924 - 0 * (q - 0.395)) - 2 * q - 0.15 * 0.029062 * ((0.924 - 0 * (q - 0.395)) - q)) / ((0.924 - 0 * (q - 0.395)) - q)) ≤ 1 ∧
    n ^ 2 / si_LB n q * q ^ 2 * ((0.924 - 0 * (q - 0.395)) - 2 * q - 0.15 * 0.029062 * ((0.924 - 0 * (q - 0.395)) - q)) * ((0.924 - 0 * (q - 0.395)) - (1 - (1 - 0) ^ 2 / (0.125 + (1 - 1.02 * 4.55 * 0.15 ^ 2) * (0.395 / (0.924 - 0.395)) + 1.97 * 0 * 0.125 * 0.395)) * ((1 - 0.422 * 4.55 * n ^ 2) * (0.924 - 0 * (q - 0.395)) - q * (2.064 * (0.924 - 0 * (q - 0.395)) + (1 - 1.74 * n) * ((1 - 0.029062) * ((0.924 - 0 * (q - 0.395)) - 2 * q) + 0 * n * q * (0.924 - 0 * (q - 0.395))))))
      < (0.375 + (2 - 0 - 2 * 0.268 * (1 - 0) / (0.125 + (1 - 1.02 * 4.55 * 0.15 ^ 2) * (0.395 / (0.924 - 0.395)) + 1.97 * 0 * 0.125 * 0.395)) * (n * 0.395) + (1 - 0.268 ^ 2 / (0.125 + (1 - 1.02 * 4.55 * 0.15 ^ 2) * (0.395 / (0.924 - 0.395)) + 1.97 * 0 * 0.125 * 0.395)) * (3.1 * n ^ 2)) * ((1 - 0.422 * 4.55 * n ^ 2) * (0.924 - 0 * (q - 0.395)) - q * (2.064 * (0.924 - 0 * (q - 0.395)) + (1 - 1.74 * n) * ((1 - 0.029062) * ((0.924 - 0 * (q - 0.395)) - 2 * q) + 0 * n * q * (0.924 - 0 * (q - 0.395))))) * (1 + 0 * 0) * ((0.924 - 0 * (q - 0.395)) - q) := by
  have n0' : 0.10 ≤ n := le_trans (by norm_num) l0'
  have n1' : n ≤ 0.15 := r0'.trans (by norm_num)
  have np : 0 < n := by linarith
  have q0 : 0 < q := lt_of_lt_of_le (by norm_num) qx
  have eN : (0.924 - 0 * (q - 0.395)) = 0.924 - 0 * q := by ring
  have Np : 0 < (0.924 - 0 * (q - 0.395)) := by linarith
  have Nq : 0 < (0.924 - 0 * (q - 0.395)) - q := by linarith
  have kq : 0 ≤ 1 - 2 * q / (0.924 - 0 * q) := by
    rw [← eN, sub_nonneg, div_le_one Np]; linarith
  have La : 0.795 * n ^ 2 ≤ si_LB n 0.395 := (si_tabLB l0' r0').2.2.2.2.2.2.2
  have Yga : exp 0 * n ^ 2 * 0.395 ^ 2 / si_LB n 0.395 ≤ 0.395 ^ 2 / (0.795) := by
    rw [exp_zero, one_mul, div_le_div_iff₀ (si_LB_pos _ _) (by norm_num)]
    have := mul_le_mul_of_nonneg_left La (sq_nonneg (0.395:ℝ))
    linarith
  have Lc : 0.937 * n ^ 2 ≤ si_LB n 0.413 := (si_tabLB l0' r0').2.2.2.2.2.1
  have Ygc : exp 0 * n ^ 2 * 0.413 ^ 2 / si_LB n 0.413 ≤ 0.413 ^ 2 / (0.937) := by
    rw [exp_zero, one_mul, div_le_div_iff₀ (si_LB_pos _ _) (by norm_num)]
    have := mul_le_mul_of_nonneg_left Lc (sq_nonneg (0.413:ℝ))
    linarith
  have Lx : 0.795 * n ^ 2 ≤ si_LB n 0.395 := La
  obtain ⟨K, hK⟩ := s15_logB np
  have J0 : (0:ℝ) < (0.375 + (2 - 0 - 2 * 0.268 * (1 - 0) / (0.125 + (1 - 1.02 * 4.55 * 0.15 ^ 2) * (0.395 / (0.924 - 0.395)) + 1.97 * 0 * 0.125 * 0.395)) * (n * 0.395) + (1 - 0.268 ^ 2 / (0.125 + (1 - 1.02 * 4.55 * 0.15 ^ 2) * (0.395 / (0.924 - 0.395)) + 1.97 * 0 * 0.125 * 0.395)) * (3.1 * n ^ 2)) := by
    have c1p : (0:ℝ) ≤ (2 - 0 - 2 * 0.268 * (1 - 0) / (0.125 + (1 - 1.02 * 4.55 * 0.15 ^ 2) * (0.395 / (0.924 - 0.395)) + 1.97 * 0 * 0.125 * 0.395)) := by norm_num
    have c2p : (0:ℝ) ≤ (1 - 0.268 ^ 2 / (0.125 + (1 - 1.02 * 4.55 * 0.15 ^ 2) * (0.395 / (0.924 - 0.395)) + 1.97 * 0 * 0.125 * 0.395)) := by norm_num
    have t1 := mul_nonneg c1p (show (0:ℝ) ≤ n * 0.395 from mul_nonneg np.le (by norm_num))
    have t2 := mul_nonneg c2p (show (0:ℝ) ≤ 3.1 * n ^ 2 from mul_nonneg (by norm_num) (sq_nonneg _))
    linarith
  have Feq : s15_Fr (1 - 0.422 * 4.55 * n ^ 2) 2.064 ((1 - 1.74 * n) * (1 - 0.029062)) ((1 - 1.74 * n) * 0 * n) 0.924 0 q = (1 - 0.422 * 4.55 * n ^ 2 - q * (2.064 + (1 - 1.74 * n) * ((1 - 0.029062) * (1 - 2 * q / (0.924 - 0 * (q - 0.395))) + 0 * n * q))) := by
    rw [eN]
    unfold s15_Fr
    ring
  have Fle := Feq.le
  have Jle : (0.375 + (2 - 0 - 2 * 0.268 * (1 - 0) / (0.125 + (1 - 1.02 * 4.55 * 0.15 ^ 2) * (0.395 / (0.924 - 0.395)) + 1.97 * 0 * 0.125 * 0.395)) * (n * 0.395) + (1 - 0.268 ^ 2 / (0.125 + (1 - 1.02 * 4.55 * 0.15 ^ 2) * (0.395 / (0.924 - 0.395)) + 1.97 * 0 * 0.125 * 0.395)) * (3.1 * n ^ 2)) ≤ (0.375 + (2 - 0 - 2 * 0.268 * (1 - 0) / (0.125 + (1 - 1.02 * 4.55 * 0.15 ^ 2) * (0.395 / (0.924 - 0.395)) + 1.97 * 0 * 0.125 * 0.395)) * (n * 0.395) + (1 - 0.268 ^ 2 / (0.125 + (1 - 1.02 * 4.55 * 0.15 ^ 2) * (0.395 / (0.924 - 0.395)) + 1.97 * 0 * 0.125 * 0.395)) * (3.1 * n ^ 2)) := le_rfl
  have D1 : 0 ≤ 1 - 1.74 * n := by linarith
  have kk : ((1 - 1.74 * n) * (1 - 0.029062)) ≤ 0.759759 := by linarith
  have k0 : 0 ≤ ((1 - 1.74 * n) * (1 - 0.029062)) := mul_nonneg D1 (by norm_num)
  have m0 : 0 ≤ ((1 - 1.74 * n) * 0 * n) := mul_nonneg (mul_nonneg D1 (by norm_num)) np.le
  have mm : ((1 - 1.74 * n) * 0 * n) ≤ 0 := by
    have p := mul_nonneg (sub_nonneg.2 l0') (sub_nonneg.2 r0')
    have := sq_nonneg (n - 0.125)
    have := sq_nonneg (n - 0.15)
    nlinarith only [l0', r0', p]
  have ea : (0.395 ^ 2 / (0.795)) * ((0.924 * (1 - 0.0043593) - (0 * (1 - 0.0043593) + 2 - 0.0043593) * 0.395) / (0.924 - (0 + 1) * 0.395))
      * (1 - (1 - (1 - 0) ^ 2 / (0.125 + (1 - 1.02 * 4.55 * 0.15 ^ 2) * (0.395 / (0.924 - 0.395)) + 1.97 * 0 * 0.125 * 0.395)) * s15_Fr (1 - 0.422 * 4.55 * n ^ 2) 2.064 ((1 - 1.74 * n) * (1 - 0.029062)) ((1 - 1.74 * n) * 0 * n) 0.924 0 0.395) * 1.025
      < (0.375 + (2 - 0 - 2 * 0.268 * (1 - 0) / (0.125 + (1 - 1.02 * 4.55 * 0.15 ^ 2) * (0.395 / (0.924 - 0.395)) + 1.97 * 0 * 0.125 * 0.395)) * (n * 0.395) + (1 - 0.268 ^ 2 / (0.125 + (1 - 1.02 * 4.55 * 0.15 ^ 2) * (0.395 / (0.924 - 0.395)) + 1.97 * 0 * 0.125 * 0.395)) * (3.1 * n ^ 2)) * s15_Fr (1 - 0.422 * 4.55 * n ^ 2) 2.064 ((1 - 1.74 * n) * (1 - 0.029062)) ((1 - 1.74 * n) * 0 * n) 0.924 0 0.395 := by
    have p := mul_nonneg (sub_nonneg.2 l0') (sub_nonneg.2 r0')
    have p1 := mul_nonneg p np.le
    have p2 := mul_nonneg p (sq_nonneg n)
    unfold s15_Fr
    norm_num
    nlinarith only [l0', r0', p, p1, p2]
  have ec : (0.413 ^ 2 / (0.937)) * ((0.924 * (1 - 0.0043593) - (0 * (1 - 0.0043593) + 2 - 0.0043593) * 0.413) / (0.924 - (0 + 1) * 0.413))
      * (1 - (1 - (1 - 0) ^ 2 / (0.125 + (1 - 1.02 * 4.55 * 0.15 ^ 2) * (0.395 / (0.924 - 0.395)) + 1.97 * 0 * 0.125 * 0.395)) * s15_Fr (1 - 0.422 * 4.55 * n ^ 2) 2.064 ((1 - 1.74 * n) * (1 - 0.029062)) ((1 - 1.74 * n) * 0 * n) 0.924 0 0.413) * 1.025
      < (0.375 + (2 - 0 - 2 * 0.268 * (1 - 0) / (0.125 + (1 - 1.02 * 4.55 * 0.15 ^ 2) * (0.395 / (0.924 - 0.395)) + 1.97 * 0 * 0.125 * 0.395)) * (n * 0.395) + (1 - 0.268 ^ 2 / (0.125 + (1 - 1.02 * 4.55 * 0.15 ^ 2) * (0.395 / (0.924 - 0.395)) + 1.97 * 0 * 0.125 * 0.395)) * (3.1 * n ^ 2)) * s15_Fr (1 - 0.422 * 4.55 * n ^ 2) 2.064 ((1 - 1.74 * n) * (1 - 0.029062)) ((1 - 1.74 * n) * 0 * n) 0.924 0 0.413 := by
    have p := mul_nonneg (sub_nonneg.2 l0') (sub_nonneg.2 r0')
    have p1 := mul_nonneg p np.le
    have p2 := mul_nonneg p (sq_nonneg n)
    unfold s15_Fr
    norm_num
    nlinarith only [l0', r0', p, p1, p2]
  have C0 : (1.103:ℝ) ≤ (2.2:ℝ) ^ n := by
    have h : (1.103:ℝ) ≤ (2.2:ℝ) ^ (((1:ℕ):ℝ) / (8:ℕ)) :=
      s15_le_rp (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    refine h.trans (rpow_le_rpow_of_exponent_le (by norm_num) ?_)
    refine le_trans (le_of_eq (by norm_num)) l0'
  have main := s15_piece (L := si_LB n) (n := n) (n0 := 0.13) (K := K) (q := q) (a := 0.395) (c := 0.413)
    (A := (1 - 0.422 * 4.55 * n ^ 2)) (H := 2.064) (κ := ((1 - 1.74 * n) * (1 - 0.029062))) (μ := ((1 - 1.74 * n) * 0 * n)) (N0 := 0.924) (s := 0) (e := 0.0043593) (c0 := (1 - (1 - 0) ^ 2 / (0.125 + (1 - 1.02 * 4.55 * 0.15 ^ 2) * (0.395 / (0.924 - 0.395)) + 1.97 * 0 * 0.125 * 0.395)))
    (J := (0.375 + (2 - 0 - 2 * 0.268 * (1 - 0) / (0.125 + (1 - 1.02 * 4.55 * 0.15 ^ 2) * (0.395 / (0.924 - 0.395)) + 1.97 * 0 * 0.125 * 0.395)) * (n * 0.395) + (1 - 0.268 ^ 2 / (0.125 + (1 - 1.02 * 4.55 * 0.15 ^ 2) * (0.395 / (0.924 - 0.395)) + 1.97 * 0 * 0.125 * 0.395)) * (3.1 * n ^ 2))) (MF := 3) (M := 56) (ρ := 0.36) (E0 := 0) (Fac := 1.025) (Ya := (0.395 ^ 2 / (0.795))) (Yc := (0.413 ^ 2 / (0.937)))
    (C := 1.103) (l := 0.125) (n0b := 1.04) (κm := 0.759759) (μm := 0) (v := 0) (F1b := 1.46) (Fm := 3.29)
    (Fu := 0.155)
    n0' n1' (by norm_num) (by norm_num) l0' (by rw [div_le_iff₀ np]; linarith) (by norm_num) (by norm_num) (by norm_num) qx
    (qQ.trans (by norm_num)) (fun x => si_LB_pos _ _) hK (by norm_num) (by norm_num) k0 kk m0 mm
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by have := pow_le_pow_left₀ np.le r0' 2; norm_num at this ⊢; linarith)
    (by have := pow_le_pow_left₀ (by norm_num) l0' 2; norm_num at this ⊢; linarith)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) C0 (by norm_num) (by norm_num) (by norm_num)
    (by
      have h : log 1.37508 ≤ 0.36 := si_lub (by norm_num) (by norm_num)
      rw [← log_div (by norm_num) (by norm_num)]
      exact (log_le_log (by norm_num) (by norm_num)).trans h)
    (by
      have h : (0.01847 : ℝ) ≤ log 1.025 := si_llb (by norm_num) (by norm_num)
      exact le_trans (by norm_num) h)
    (by norm_num) J0 Yga Ygc ea ec
  obtain ⟨Fp, ineq⟩ := main
  have eB : 0.924 * (1 - 0.0043593) - (0 * (1 - 0.0043593) + 2 - 0.0043593) * q = ((0.924 - 0 * (q - 0.395)) - 2 * q - 0.15 * 0.029062 * ((0.924 - 0 * (q - 0.395)) - q)) := by ring
  have eD : 0.924 - (0 + 1) * q = (0.924 - 0 * (q - 0.395)) - q := by ring
  rw [eB, eD] at ineq
  have Lp := si_LB_pos n q
  have mono := si_monoB l0' r0' (show 0.395 ∈ Set.Icc (0.28:ℝ) 0.429 by constructor <;> norm_num)
    (show q ∈ Set.Icc (0.28:ℝ) 0.429 from ⟨le_trans (by norm_num) qx, qQ.trans (by norm_num)⟩) qx
  have Kp : 0 < ((0.924 - 0 * (q - 0.395)) - 2 * q - 0.15 * 0.029062 * ((0.924 - 0 * (q - 0.395)) - q)) := by
    rw [← eB]
    have := mul_le_mul_of_nonneg_left qQ (show (0:ℝ) ≤ 0 * (1 - 0.0043593) + 2 - 0.0043593 by norm_num)
    norm_num at this ⊢
    linarith
  constructor
  · have K1 : 3.1 * (((0.924 - 0 * (q - 0.395)) - 2 * q - 0.15 * 0.029062 * ((0.924 - 0 * (q - 0.395)) - q)) / ((0.924 - 0 * (q - 0.395)) - q)) ≤ 0.795 := by
      rw [← mul_div_assoc, div_le_iff₀ Nq]
      norm_num
      linarith
    have m := mul_le_mul_of_nonneg_left K1 (sq_nonneg n)
    have e1 : n ^ 2 / si_LB n q * 3.1 * (((0.924 - 0 * (q - 0.395)) - 2 * q - 0.15 * 0.029062 * ((0.924 - 0 * (q - 0.395)) - q)) / ((0.924 - 0 * (q - 0.395)) - q))
        = n ^ 2 * (3.1 * (((0.924 - 0 * (q - 0.395)) - 2 * q - 0.15 * 0.029062 * ((0.924 - 0 * (q - 0.395)) - q)) / ((0.924 - 0 * (q - 0.395)) - q))) / si_LB n q := by ring
    rw [e1, div_le_one Lp]
    linarith
  · have Fn : 0 < (1 - 0.422 * 4.55 * n ^ 2 - q * (2.064 + (1 - 1.74 * n) * ((1 - 0.029062) * (1 - 2 * q / (0.924 - 0 * (q - 0.395))) + 0 * n * q))) := lt_of_lt_of_le Fp Fle
    have J1 := mul_le_mul Jle Fle Fp.le (le_trans J0.le Jle)
    have Lc : 1 - (1 - (1 - 0) ^ 2 / (0.125 + (1 - 1.02 * 4.55 * 0.15 ^ 2) * (0.395 / (0.924 - 0.395)) + 1.97 * 0 * 0.125 * 0.395)) * (1 - 0.422 * 4.55 * n ^ 2 - q * (2.064 + (1 - 1.74 * n) * ((1 - 0.029062) * (1 - 2 * q / (0.924 - 0 * (q - 0.395))) + 0 * n * q))) ≤ 1 - (1 - (1 - 0) ^ 2 / (0.125 + (1 - 1.02 * 4.55 * 0.15 ^ 2) * (0.395 / (0.924 - 0.395)) + 1.97 * 0 * 0.125 * 0.395)) * s15_Fr (1 - 0.422 * 4.55 * n ^ 2) 2.064 ((1 - 1.74 * n) * (1 - 0.029062)) ((1 - 1.74 * n) * 0 * n) 0.924 0 q := le_of_eq (by rw [Feq])
    have XB : 0 ≤ n ^ 2 * q ^ 2 / si_LB n q * (((0.924 - 0 * (q - 0.395)) - 2 * q - 0.15 * 0.029062 * ((0.924 - 0 * (q - 0.395)) - q)) / ((0.924 - 0 * (q - 0.395)) - q)) :=
      mul_nonneg (div_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _)) Lp.le) (div_nonneg Kp.le Nq.le)
    have main := ((mul_le_mul_of_nonneg_left Lc XB).trans_lt ineq).trans_le J1
    have eF : (1 - 0.422 * 4.55 * n ^ 2 - q * (2.064 + (1 - 1.74 * n) * ((1 - 0.029062) * (1 - 2 * q / (0.924 - 0 * (q - 0.395))) + 0 * n * q))) * (0.924 - 0 * (q - 0.395)) = ((1 - 0.422 * 4.55 * n ^ 2) * (0.924 - 0 * (q - 0.395)) - q * (2.064 * (0.924 - 0 * (q - 0.395)) + (1 - 1.74 * n) * ((1 - 0.029062) * ((0.924 - 0 * (q - 0.395)) - 2 * q) + 0 * n * q * (0.924 - 0 * (q - 0.395))))) := by
      have e : 2 * q / (0.924 - 0 * (q - 0.395)) * (0.924 - 0 * (q - 0.395)) = 2 * q := div_mul_cancel₀ _ Np.ne'
      linear_combination (-(q * (1 - 1.74 * n) * (1 - 0.029062))) * (-e)
    rw [← eF]
    have m := mul_lt_mul_of_pos_right main (mul_pos Np Nq)
    have e1 : n ^ 2 * q ^ 2 / si_LB n q * (((0.924 - 0 * (q - 0.395)) - 2 * q - 0.15 * 0.029062 * ((0.924 - 0 * (q - 0.395)) - q)) / ((0.924 - 0 * (q - 0.395)) - q)) * (1 - (1 - (1 - 0) ^ 2 / (0.125 + (1 - 1.02 * 4.55 * 0.15 ^ 2) * (0.395 / (0.924 - 0.395)) + 1.97 * 0 * 0.125 * 0.395)) * (1 - 0.422 * 4.55 * n ^ 2 - q * (2.064 + (1 - 1.74 * n) * ((1 - 0.029062) * (1 - 2 * q / (0.924 - 0 * (q - 0.395))) + 0 * n * q)))) * ((0.924 - 0 * (q - 0.395)) * ((0.924 - 0 * (q - 0.395)) - q))
        = n ^ 2 / si_LB n q * q ^ 2 * ((0.924 - 0 * (q - 0.395)) - 2 * q - 0.15 * 0.029062 * ((0.924 - 0 * (q - 0.395)) - q)) * ((0.924 - 0 * (q - 0.395)) - (1 - (1 - 0) ^ 2 / (0.125 + (1 - 1.02 * 4.55 * 0.15 ^ 2) * (0.395 / (0.924 - 0.395)) + 1.97 * 0 * 0.125 * 0.395)) * ((1 - 0.422 * 4.55 * n ^ 2 - q * (2.064 + (1 - 1.74 * n) * ((1 - 0.029062) * (1 - 2 * q / (0.924 - 0 * (q - 0.395))) + 0 * n * q))) * (0.924 - 0 * (q - 0.395)))) := by
      have alg : ∀ X B D c F M : ℝ, D ≠ 0 → X * (B / D) * (1 - c * F) * (M * D) = X * B * (M - c * (F * M)) := by
        intro X B D c F M hD
        have e : B / D * D = B := div_mul_cancel₀ _ hD
        linear_combination (X * (1 - c * F) * M) * e
      rw [alg _ _ _ _ _ _ Nq.ne']
      ring
    have e2 : (0.375 + (2 - 0 - 2 * 0.268 * (1 - 0) / (0.125 + (1 - 1.02 * 4.55 * 0.15 ^ 2) * (0.395 / (0.924 - 0.395)) + 1.97 * 0 * 0.125 * 0.395)) * (n * 0.395) + (1 - 0.268 ^ 2 / (0.125 + (1 - 1.02 * 4.55 * 0.15 ^ 2) * (0.395 / (0.924 - 0.395)) + 1.97 * 0 * 0.125 * 0.395)) * (3.1 * n ^ 2)) * (1 - 0.422 * 4.55 * n ^ 2 - q * (2.064 + (1 - 1.74 * n) * ((1 - 0.029062) * (1 - 2 * q / (0.924 - 0 * (q - 0.395))) + 0 * n * q))) * ((0.924 - 0 * (q - 0.395)) * ((0.924 - 0 * (q - 0.395)) - q)) = (0.375 + (2 - 0 - 2 * 0.268 * (1 - 0) / (0.125 + (1 - 1.02 * 4.55 * 0.15 ^ 2) * (0.395 / (0.924 - 0.395)) + 1.97 * 0 * 0.125 * 0.395)) * (n * 0.395) + (1 - 0.268 ^ 2 / (0.125 + (1 - 1.02 * 4.55 * 0.15 ^ 2) * (0.395 / (0.924 - 0.395)) + 1.97 * 0 * 0.125 * 0.395)) * (3.1 * n ^ 2)) * ((1 - 0.422 * 4.55 * n ^ 2 - q * (2.064 + (1 - 1.74 * n) * ((1 - 0.029062) * (1 - 2 * q / (0.924 - 0 * (q - 0.395))) + 0 * n * q))) * (0.924 - 0 * (q - 0.395))) * (1 + 0 * 0) * ((0.924 - 0 * (q - 0.395)) - q) := by ring
    linarith

end Smol1
