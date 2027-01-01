import Pos.S10d10
/-! S10, EXCURSION-TURN §3-§4: the checks of (3) after the arrival. -/
open MeasureTheory Real Set
namespace Smol1
noncomputable section

lemma s10t_mono3 {q Q α β e : ℝ} (qQ : q ≤ Q) (q0 : 0 ≤ q) (β0 : 0 ≤ β) (βα : β ≤ α) (e0 : 0 ≤ e) (eQ : e * Q ≤ 1) :
    q * (α + β * (1 - e * q)) ≤ Q * (α + β * (1 - e * Q)) := by
  have h1 : e * (q + Q) ≤ 2 := by
    have := mul_le_mul_of_nonneg_left qQ e0
    linarith
  have m := mul_nonneg (sub_nonneg.2 qQ) (show 0 ≤ α + β - β * (e * (q + Q)) by
    have := mul_le_mul_of_nonneg_left h1 β0
    linarith)
  have id : Q * (α + β * (1 - e * Q)) - q * (α + β * (1 - e * q)) = (Q - q) * (α + β - β * (e * (q + Q))) := by ring
  linarith

/-- `z ≤ ℓ (1 - 2q/N)` -/
lemma s10t_zj {a b q P u w M Mb N : ℝ} (H : s10t_Tp a b q P u w M Mb) (N1 : 0.9 ≤ N) (MN : M ^ (1 - a) ≤ N) :
    (u - w)/(2 - (u - w)) ≤ (1 - w) * (1 - 2 * (q/N)) := by
  have u1 := H.u1
  have wu := H.wu
  have w0 := H.w0
  have q0 := H.q0
  have N0 : 0 < N := by linarith
  have k := s10t_kN H N0 MN
  set i := q/N with hi
  have i0 : 0 ≤ i := div_nonneg q0.le N0.le
  have i5 : i ≤ 1/2 := by
    rw [hi, div_le_iff₀ N0]; linarith [H.q44]
  have j : 0 ≤ 1 - 2 * i := by linarith
  have l0 : 0 ≤ 1 - w := by linarith
  have k0 : 0 ≤ u - w := by linarith
  have m : (1 - w) * (1 - 2 * i) ≤ 1 - 2 * i := mul_le_of_le_one_left j (by linarith)
  rw [div_le_iff₀ (by linarith)]
  set y := (1 - w) * (1 - 2 * i) with hy
  have key : (u - w) * (1 + y) ≤ 2 * y := by
    have h1 : (u - w) * (1 + y) ≤ (u - w) * (2 - 2 * i) := mul_le_mul_of_nonneg_left (by linarith) k0
    have e : (u - w) * (2 - 2 * i) = 2 * ((u - w) * (1 - i)) := by ring
    linarith
  linarith

/-- `D ≥ F` from a bound on `K_a` and on `z` -/
lemma s10t_FDa {a b q P u w M Mb E c e Q z : ℝ} (H : s10t_Ta a b q P u w M Mb)
    (ka : Kj a (u - w) ≤ 2.066 + E * z) (hz : z ≤ c * (1 - e * q)) (E0 : 0 ≤ E) (c0 : 0 ≤ c) (Ec : E * c ≤ 2)
    (qQ : q ≤ Q) (e0 : 0 ≤ e) (eQ : e * Q ≤ 1) :
    1 - Q * (2.066 + E * c * (1 - e * Q)) - 0.329 * P ≤ 1 - q * Kj a (u - w) - P * Kj b (0 - (a - b)) := by
  obtain ⟨n0, n1, -⟩ := s10t_n H.tos10t_Tp
  have kb := (s10t_Kb (n := 1 - a) (v := 0) H.b0 H.bn n1 (by norm_num)).1 le_rfl
  rw [show (1:ℝ) - (1 - a) - b = a - b by ring] at kb
  have h1 := mul_le_mul_of_nonneg_left hz E0
  have h2 : Kj a (u - w) ≤ 2.066 + E * c * (1 - e * q) := by
    refine ka.trans ?_
    linarith
  have h3 := mul_le_mul_of_nonneg_left h2 H.q0.le
  have h4 := s10t_mono3 (α := 2.066) (β := E * c) qQ H.q0.le (mul_nonneg E0 c0) (by linarith) e0 eQ
  have h5 := mul_le_mul_of_nonneg_left kb H.P0.le
  linarith

lemma s10t_Ka941 {a b q P u w M Mb : ℝ} (H : s10t_Tp a b q P u w M Mb) :
    Kj a (u - w) ≤ 2.066 + 0.941 * ((u - w)/(2 - (u - w))) := by
  obtain ⟨n0, n1, -⟩ := s10t_n H
  have u1 := H.u1
  have wu := H.wu
  have w0 := H.w0
  have k0 : 0 ≤ u - w := by linarith
  have z0 : 0 ≤ (u - w)/(2 - (u - w)) := div_nonneg k0 (by linarith)
  have k := s10t_Ka1 (n := 1 - a) (j := u - w) n0 n1 (by linarith) (by linarith)
  rw [show (1:ℝ) - (1-a) = a by ring, max_eq_left z0] at k
  exact k.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_right (by linarith) z0))

lemma s10t_Ka916 {a b q P u w M Mb : ℝ} (H : s10t_Tp a b q P u w M Mb) (c : 0.39 ≤ q) :
    Kj a (u - w) ≤ 2.066 + 0.916 * ((u - w)/(2 - (u - w))) := by
  obtain ⟨n0, n1, -⟩ := s10t_n H
  have u1 := H.u1
  have wu := H.wu
  have w0 := H.w0
  have k0 : 0 ≤ u - w := by linarith
  have z0 : 0 ≤ (u - w)/(2 - (u - w)) := div_nonneg k0 (by linarith)
  have z := (s10t_z18 H).1
  have k5 : u - w ≤ 0.501 := by
    have h : (u - w)/(2 - (u - w)) ≤ 0.298 := z.trans (by linarith)
    rw [div_le_iff₀ (by linarith)] at h
    linarith
  have k := s10t_Ka (n := 1 - a) (j := u - w) (k0 := 0.501) (E := 1.2) n0 n1 k0 k5 (by norm_num) (by norm_num [ps_c])
  rw [show (1:ℝ) - (1-a) = a by ring] at k
  exact k.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_right (by linarith) z0))

set_option maxHeartbeats 400000 in
/-- the lower heights -/
lemma s10t_high_low {a b q P u w M Mb : ℝ} (H : s10t_Ta a b q P u w M Mb) (c : q ≤ 0.35) :
    s10_sign a b q P u w 1.12 0 True := by
  have Hp := H.tos10t_Tp
  obtain ⟨n0, n1, -⟩ := s10t_n Hp
  have q0 := H.q0
  have P0 := H.P0
  have nP : 1 - a ≤ 1.30 * P := by
    have := H.pP; rw [div_le_iff₀ (by norm_num)] at this; linarith
  have np : 0 < 1 - a := by linarith
  have R : ∀ A B : ℝ, A ≤ 2.01 * (1-a) * q → 1.97 * (1-a) * q ≤ A → P ≤ B → B ≤ 1.042 * P → 0.822 * P ≤ (a - b) * B →
      1.644 * (P * 1) ≤ 2 * ((a - b) * B) + ((0.88 * A + 2 * B)^2
        - (0.88 * A + 2 * B - 2 * (a - b) * B)^2 / (1 - a + (1 - u))) := by
    intro A B A2 A1 B1 _ dB
    have := s10t_squares H c A2 A1 B1
    linarith
  have fin : ∀ F : ℝ, 0 < F → F ≤ 1 - q * Kj a (u - w) - P * Kj b (0 - (a - b)) → 3.09 * ((1-a)*q)^2 < F * (P * 1) →
      s10_sign a b q P u w 1.12 0 True := fun F F0 FD h3 => s10t_after_core H F0 FD one_pos h3 R
  rcases le_or_gt P 0.40 with c4 | c4
  · have z := (s10t_z18 Hp).1
    have FD := s10t_FDa H (s10t_Ka941 Hp) (c := 1) (e := 1.8) (Q := 0.35) (by rw [one_mul]; exact z) (by norm_num)
      (by norm_num) (by norm_num) c (by norm_num) (by norm_num)
    set F := 1 - 0.35 * (2.066 + 0.941 * 1 * (1 - 1.8 * 0.35)) - 0.329 * P with hF
    have Fv : 0.155 - 0.329 * P ≤ F ∧ F ≤ 0.1552 - 0.329 * P := by rw [hF]; constructor <;> norm_num <;> linarith
    have F0 : 0 < F := by linarith [Fv.1]
    have q2 : q^2 ≤ 0.1225 := by
      have := pow_le_pow_left₀ q0.le c 2; norm_num at this ⊢; linarith
    refine fin F F0 FD ?_
    have go : ∀ t : ℝ, 0 ≤ t → (1-a)^2 ≤ t * P → 3.09 * 0.1225 * t < F → 3.09 * ((1-a)*q)^2 < F * (P * 1) := by
      intro t t0 ht h
      refine s10t_T3 P0 one_pos ht ?_
      have := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left q2 (show (0:ℝ) ≤ 3.09 by norm_num)) t0
      rw [mul_one]; linarith
    rcases le_or_gt P 0.0769 with c5 | c5
    · refine go (1.69 * P) (by linarith) ?_ (by linarith [Fv.1])
      have := pow_le_pow_left₀ np.le nP 2
      rw [mul_pow] at this
      have e : 1.69 * P * P = 1.30^2 * P^2 := by ring
      linarith
    · refine go (0.01 / P) (div_nonneg (by norm_num) P0.le) ?_ ?_
      · rw [div_mul_cancel₀ _ P0.ne']
        have := pow_le_pow_left₀ np.le n1 2
        norm_num at this ⊢; linarith
      · rw [mul_div_assoc', div_lt_iff₀ P0]
        have h := mul_le_mul_of_nonneg_right Fv.1 P0.le
        nlinarith only [h, c4, c5, mul_nonneg (sub_nonneg.2 c4) (sub_nonneg.2 c5.le)]
  · have q34 := H.q34 c4.le
    have z := s10t_zj Hp (N := 1.15) (by norm_num) (s10t_M115 Hp).1
    have lw : 1 - w ≤ 1.021 - P := by linarith [H.wl]
    have e2 : 2 * (q/1.15) = (2/1.15) * q := by ring
    rw [e2] at z
    have np2 : (1-a)^2 ≤ 0.025 * P := by
      have := pow_le_pow_left₀ np.le n1 2
      norm_num at this ⊢; linarith
    have go : ∀ Q cc : ℝ, q ≤ Q → (2/1.15) * Q ≤ 1 → 0 ≤ cc → cc ≤ 1 → 1.021 - P ≤ cc →
        3.09 * Q^2 * 0.025 < 1 - Q * (2.066 + 0.941 * cc * (1 - (2/1.15) * Q)) - 0.329 * P →
        s10_sign a b q P u w 1.12 0 True := by
      intro Q cc qQ eQ c0 c1 lc h
      have eq1 : (2/1.15) * q ≤ 1 := (mul_le_mul_of_nonneg_left qQ (by norm_num)).trans eQ
      have FD := s10t_FDa H (s10t_Ka941 Hp) (c := cc) (e := 2/1.15) (Q := Q)
        (z.trans (mul_le_mul_of_nonneg_right (lw.trans lc) (by linarith))) (by norm_num) c0 (by linarith) qQ
        (by norm_num) eQ
      have q2 : q^2 ≤ Q^2 := pow_le_pow_left₀ q0.le qQ 2
      have Q2 : 0 ≤ 3.09 * Q^2 * 0.025 := mul_nonneg (mul_nonneg (by norm_num) (sq_nonneg _)) (by norm_num)
      refine fin _ (lt_of_le_of_lt Q2 h) FD ?_
      refine s10t_T3 P0 one_pos np2 ?_
      have := mul_le_mul_of_nonneg_left q2 (show (0:ℝ) ≤ 3.09 * 0.025 by norm_num)
      rw [mul_one]; linarith
    rcases le_or_gt 0.50 P with c5 | c5
    · refine go 0.307 0.521 (H.q31 c5) (by norm_num) (by norm_num) (by norm_num) (by linarith) ?_
      have := H.P68; norm_num; linarith
    · refine go 0.334 0.621 q34 (by norm_num) (by norm_num) (by norm_num) (by linarith) ?_
      norm_num; linarith

set_option maxHeartbeats 400000 in
/-- `P < .11`, `q > .40`: `M₁ < .68` -/
lemma s10t_M68 {a b q P u w M Mb : ℝ} (H : s10t_Tp a b q P u w M Mb) (c : 0.35 < q) (c40 : 0.40 < q) (c16 : P ≤ 0.16)
    (c11 : P < 0.11) (M1 : M ^ (1 - a) ≤ 1) : M ≤ 0.68 := by
  have Hp := H
  have q0 := H.q0
  have P0 := H.P0
  have u1 := H.u1
  have wu := H.wu
  have l0 : 0 < 1 - w := by linarith
  have M1' : M ≤ 1 := (s10t_MR Hp c.le).2.1 c16
  have Mb1 : Mb ≤ 1 := H.Mbl.trans (rpow_le_one H.M0.le M1' H.b0.le)
  have wl : w ≤ 1.11 * P := by
    have r := s10t_rp q0 (by norm_num : (0:ℝ) < 1.11) (le_trans (by norm_num : (1:ℝ) ≤ 0.40 * 1.11^9)
      (mul_le_mul_of_nonneg_right c40.le (by norm_num)))
    have := mul_le_mul_of_nonneg_left r P0.le
    linarith [H.wP]
  set Rr := (1 - u)/(1 - w) with hR
  have R0 : 0 ≤ Rr := div_nonneg (by linarith) l0.le
  have R2 : 2/3 ≤ Rr := by
    have k := s10t_kN Hp (N := 1) one_pos M1
    rw [div_one, show u - w = (1 - w) - (1 - u) by ring] at k
    rw [hR, le_div_iff₀ l0]
    have h1 : (1 - w) * q ≤ (1 - u) * (1 - q) := by linarith
    have h2 := mul_le_mul_of_nonneg_left c40.le l0.le
    have h3 := mul_le_mul_of_nonneg_left (show 1 - q ≤ 0.6 by linarith) (show 0 ≤ 1 - u by linarith)
    linarith
  have PMb : P * Mb ≤ P := by
    have := mul_le_mul_of_nonneg_left Mb1 P0.le; linarith
  have h1 := mul_le_mul_of_nonneg_right (show P * Mb + 2 * w - 1 ≤ 3.22 * P - 1 by linarith) R0
  have h2 := mul_le_mul_of_nonpos_left R2 (show 3.22 * P - 1 ≤ 0 by linarith)
  have := H.Ml
  rw [← hR] at this
  linarith

set_option maxHeartbeats 400000 in
/-- (3) at `n* = min (1.3 P) .10` -/
lemma s10t_star {P ns : ℝ} (P5 : 0.0538 ≤ P) (c11 : P < 0.11) (hns : ns = min (1.3 * P) 0.10) (f : ℝ → ℝ)
    (hf : f = fun m => 1 - 0.418 * (2.066 + 0.916 * (1.021 - P) * (0.164 - 0.32 * m)) - 0.329 * P) :
    3.09 * 0.418^2 * ns^2 < f ns * (P * (1 + 2.1 * P)) := by
  have P0 : 0 < P := by linarith
  rcases le_or_gt (1.3 * P) 0.10 with c5' | c5'
  · have c5 : P ≤ 0.07693 := by linarith
    have e : ns = 1.3 * P := hns.trans (min_eq_left c5')
    have h : 3.09 * 0.418^2 * 1.69 * P < f (1.3 * P) * (1 + 2.1 * P) := by
      simp only [hf]
      nlinarith only [P5, c5, mul_nonneg (sub_nonneg.2 P5) (sub_nonneg.2 c5),
        mul_nonneg (mul_nonneg (sub_nonneg.2 P5) (sub_nonneg.2 c5)) P0.le]
    rw [e]
    have := mul_lt_mul_of_pos_right h P0
    have e1 : 3.09 * 0.418^2 * (1.3 * P)^2 = 3.09 * 0.418^2 * 1.69 * P * P := by ring
    have e2 : f (1.3 * P) * (P * (1 + 2.1 * P)) = f (1.3 * P) * (1 + 2.1 * P) * P := by ring
    linarith
  · have c5 : 0.0769 < P := by linarith
    have e : ns = 0.10 := hns.trans (min_eq_right c5'.le)
    rw [e]; simp only [hf]
    nlinarith only [c5, c11, mul_nonneg (sub_nonneg.2 c5.le) (sub_nonneg.2 c11.le),
      mul_nonneg (mul_nonneg (sub_nonneg.2 c5.le) (sub_nonneg.2 c11.le)) P0.le]

set_option maxHeartbeats 400000 in
/-- the upper heights through `P = .16` -/
lemma s10t_high_up1 {a b q P u w M Mb : ℝ} (H : s10t_Ta a b q P u w M Mb) (c : 0.35 < q) (c16 : P ≤ 0.16) :
    s10_sign a b q P u w 1.12 0 True := by
  have Hp := H.tos10t_Tp
  obtain ⟨n0, n1, -⟩ := s10t_n Hp
  have q0 := H.q0
  have q4 := H.q4
  have P0 := H.P0
  have nP : 1 - a ≤ 1.30 * P := by
    have := H.pP; rw [div_le_iff₀ (by norm_num)] at this; linarith
  have np : 0 < 1 - a := by linarith
  have P5 : 0.0538 ≤ P := by linarith
  have ξ0 : (0:ℝ) < 1 + 2.1 * P := by linarith
  have R : ∀ A B : ℝ, A ≤ 2.01 * (1-a) * q → 1.97 * (1-a) * q ≤ A → P ≤ B → B ≤ 1.042 * P → 0.822 * P ≤ (a - b) * B →
      1.644 * (P * (1 + 2.1 * P)) ≤ 2 * ((a - b) * B) + ((0.88 * A + 2 * B)^2
        - (0.88 * A + 2 * B - 2 * (a - b) * B)^2 / (1 - a + (1 - u))) := by
    intro A B A2 A1 B1 _ dB
    have := s10t_squares2 H c (by linarith) A2 A1 B1
    have := sq_nonneg P
    linarith
  have fin : ∀ F : ℝ, 0 < F → F ≤ 1 - q * Kj a (u - w) - P * Kj b (0 - (a - b)) →
      3.09 * ((1-a)*q)^2 < F * (P * (1 + 2.1 * P)) → s10_sign a b q P u w 1.12 0 True :=
    fun F F0 FD h3 => s10t_after_core H F0 FD ξ0 h3 R
  have lw : 1 - w ≤ 1.021 - P := by linarith [H.wl]
  have M1 := (s10t_M2 Hp c.le).1 c16
  have nn2 : (1-a)^2 ≤ 1.69 * P * P := by
    have := pow_le_pow_left₀ np.le nP 2
    rw [mul_pow] at this
    have e : 1.69 * P * P = 1.30^2 * P^2 := by ring
    linarith
  have nn1 : (1-a)^2 ≤ 0.01 / P * P := by
    rw [div_mul_cancel₀ _ P0.ne']
    have := pow_le_pow_left₀ np.le n1 2
    norm_num at this ⊢; linarith
  have t1 : 0 ≤ 0.01 / P := div_nonneg (by norm_num) P0.le
  -- from `F` bounded below by a linear function
  have go : ∀ F Q : ℝ, q ≤ Q → F ≤ 1 - q * Kj a (u - w) - P * Kj b (0 - (a - b)) → 0 < F →
      (P ≤ 0.0769 → 3.09 * Q^2 * (1.69 * P) < F * (1 + 2.1 * P)) →
      (0.0769 < P → 3.09 * Q^2 * 0.01 < F * (P * (1 + 2.1 * P))) → s10_sign a b q P u w 1.12 0 True := by
    intro F Q qQ FD F0 h1 h2
    have q2 : q^2 ≤ Q^2 := pow_le_pow_left₀ q0.le qQ 2
    refine fin F F0 FD ?_
    rcases le_or_gt P 0.0769 with c5 | c5
    · refine s10t_T3 P0 ξ0 nn2 ?_
      have := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left q2 (show (0:ℝ) ≤ 3.09 by norm_num))
        (show 0 ≤ 1.69 * P by linarith)
      exact lt_of_le_of_lt this (h1 c5)
    · refine s10t_T3 P0 ξ0 nn1 ?_
      have := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left q2 (show (0:ℝ) ≤ 3.09 by norm_num)) t1
      refine lt_of_le_of_lt this ?_
      rw [mul_div_assoc', div_lt_iff₀ P0]
      have := h2 c5
      linarith
  rcases le_or_gt q 0.40 with c40 | c40
  · have z := s10t_zj Hp (N := 1) (by norm_num) M1
    rw [div_one] at z
    have FD := s10t_FDa H (s10t_Ka941 Hp) (c := 1.021 - P) (e := 2) (Q := 0.40)
      (z.trans (mul_le_mul_of_nonneg_right lw (by linarith))) (by norm_num) (by linarith) (by linarith) c40
      (by norm_num) (by norm_num)
    set F := 1 - 0.40 * (2.066 + 0.941 * (1.021 - P) * (1 - 2 * 0.40)) - 0.329 * P with hF
    have Fv : 0.0967 - 0.2538 * P ≤ F := by rw [hF]; norm_num; linarith
    have Fv' : 0 < 0.0967 - 0.2538 * P := by linarith
    refine go F 0.40 c40 FD (lt_of_lt_of_le Fv' Fv) (fun h => ?_) (fun h => ?_)
    · have := mul_le_mul_of_nonneg_right Fv ξ0.le
      norm_num
      nlinarith only [this, h, P0, mul_nonneg P0.le (sub_nonneg.2 h)]
    · have := mul_le_mul_of_nonneg_right Fv (mul_pos P0 ξ0).le
      norm_num
      nlinarith only [this, h, c16, mul_nonneg (sub_nonneg.2 h.le) (sub_nonneg.2 c16),
        mul_nonneg (mul_nonneg (sub_nonneg.2 h.le) (sub_nonneg.2 c16)) P0.le]
  have ka := s10t_Ka916 Hp (by linarith)
  rcases le_or_gt 0.11 P with c11 | c11
  · have z := s10t_zj Hp (N := 1) (by norm_num) M1
    rw [div_one] at z
    have FD := s10t_FDa H ka (c := 1.021 - P) (e := 2) (Q := 0.418)
      (z.trans (mul_le_mul_of_nonneg_right lw (by linarith))) (by norm_num) (by linarith) (by linarith) q4
      (by norm_num) (by norm_num)
    set F := 1 - 0.418 * (2.066 + 0.916 * (1.021 - P) * (1 - 2 * 0.418)) - 0.329 * P with hF
    have Fv : 0.0722 - 0.26621 * P ≤ F := by rw [hF]; norm_num; linarith
    have Fv' : 0 < 0.0722 - 0.26621 * P := by linarith
    refine go F 0.418 q4 FD (lt_of_lt_of_le Fv' Fv) (fun h => by linarith) (fun h => ?_)
    have := mul_le_mul_of_nonneg_right Fv (mul_pos P0 ξ0).le
    norm_num
    nlinarith only [this, c11, c16, mul_nonneg (sub_nonneg.2 c11) (sub_nonneg.2 c16),
      mul_nonneg (mul_nonneg (sub_nonneg.2 c11) (sub_nonneg.2 c16)) P0.le]
  -- `P < .11`, `q > .40`: `M₁ < .68`
  have M68 : M ≤ 0.68 := s10t_M68 Hp c c40 c16 c11 M1
  set n := 1 - a with hn
  set N := (0.68:ℝ)^n with hN
  have MN : M ^ n ≤ N := rpow_le_rpow H.M0.le M68 np.le
  have N0 : 0 < N := rpow_pos_of_pos (by norm_num) _
  have l68 : (0.38566:ℝ) ≤ -log 0.68 := by
    have : log 0.68 ≤ (-0.38566:ℝ) := s10t_log_le (by rw [abs_neg, abs_of_nonneg (by norm_num)]; norm_num) (by norm_num)
      (by rw [abs_neg, abs_of_nonneg (by norm_num : (0:ℝ) ≤ 0.38566)]; norm_num)
    linarith
  have Ni : 1 + 0.38566 * n ≤ N⁻¹ := by
    rw [hN, rpow_def_of_pos (by norm_num), ← exp_neg]
    refine le_trans ?_ (add_one_le_exp _)
    have := mul_le_mul_of_nonneg_right l68 np.le
    linarith
  have N96 : 0.96 ≤ N := by
    refine le_trans ?_ (rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num) n1)
    have k : (0.96:ℝ)^10 ≤ 0.68 := by norm_num
    have m := rpow_le_rpow (by positivity) k (by norm_num : (0:ℝ) ≤ 0.10)
    rwa [show (0.10:ℝ) = ((10:ℕ):ℝ)⁻¹ by norm_num, pow_rpow_inv_natCast (by norm_num) (by norm_num),
      show ((10:ℕ):ℝ)⁻¹ = (0.10:ℝ) by norm_num] at m
  have z := s10t_zj Hp (N := N) (by linarith) MN
  have e2 : 2 * (q/N) = (2/N) * q := by ring
  rw [e2] at z
  have eN : (2/N) * 0.418 = 0.836 * N⁻¹ := by rw [div_eq_mul_inv]; ring
  have eQ : (2/N) * 0.418 ≤ 1 := by
    rw [div_mul_eq_mul_div, div_le_one N0]; linarith
  have j : 1 - (2/N) * 0.418 ≤ 0.164 - 0.32 * n := by rw [eN]; linarith
  have eq1 : (2/N) * q ≤ 1 := (mul_le_mul_of_nonneg_left q4 (div_nonneg (by norm_num) N0.le)).trans eQ
  have FD := s10t_FDa H ka (c := 1.021 - P) (e := 2/N) (Q := 0.418)
    (z.trans (mul_le_mul_of_nonneg_right lw (by linarith))) (by norm_num) (by linarith) (by linarith) q4
    (div_nonneg (by norm_num) N0.le) eQ
  set f : ℝ → ℝ := fun m => 1 - 0.418 * (2.066 + 0.916 * (1.021 - P) * (0.164 - 0.32 * m)) - 0.329 * P with hf
  have FD' : f n ≤ 1 - q * Kj a (u - w) - P * Kj b (0 - (a - b)) := by
    refine le_trans ?_ FD
    simp only [hf]
    have := mul_le_mul_of_nonneg_left j (show 0 ≤ 0.418 * (0.916 * (1.021 - P)) by
      exact mul_nonneg (by norm_num) (mul_nonneg (by norm_num) (by linarith)))
    linarith
  set ns := min (1.3 * P) 0.10 with hns
  have nns : n ≤ ns := le_min (by linarith) n1
  have ns7 : 0.07 ≤ ns := n0.trans nns
  have ns1 : ns ≤ 0.10 := min_le_right _ _
  have fpos : 0 < f n := by
    simp only [hf]
    have := mul_le_mul_of_nonneg_left (show 0.164 - 0.32 * n ≤ 0.1416 by linarith)
      (show 0 ≤ 0.916 * (1.021 - P) by exact mul_nonneg (by norm_num) (by linarith))
    linarith
  -- at `n* = min (1.3 P) .10`
  have star : 3.09 * 0.418^2 * ns^2 < f ns * (P * (1 + 2.1 * P)) := s10t_star P5 c11 hns f hf
  have main : 3.09 * 0.418^2 * n^2 < f n * (P * (1 + 2.1 * P)) := by
    have id : (f n * (P * (1 + 2.1 * P)) - 3.09 * 0.418^2 * n^2) - (f ns * (P * (1 + 2.1 * P)) - 3.09 * 0.418^2 * ns^2)
        = (ns - n) * (3.09 * 0.418^2 * (ns + n) - 0.418 * 0.916 * 0.32 * (1.021 - P) * (P * (1 + 2.1 * P))) := by
      simp only [hf]; ring
    have h1 : 0.07 ≤ 3.09 * 0.418^2 * (ns + n) := by
      have := mul_le_mul_of_nonneg_left (show 0.14 ≤ ns + n by linarith) (show (0:ℝ) ≤ 3.09 * 0.418^2 by norm_num)
      norm_num at this ⊢; linarith
    have h2 : 0.418 * 0.916 * 0.32 * (1.021 - P) * (P * (1 + 2.1 * P)) ≤ 0.07 := by
      have h3 : P * (1 + 2.1 * P) ≤ 0.11 * (1 + 2.1 * 0.11) :=
        mul_le_mul c11.le (by linarith) ξ0.le (by norm_num)
      have h4 := mul_le_mul (show 1.021 - P ≤ 1 by linarith) h3 (mul_pos P0 ξ0).le (by norm_num : (0:ℝ) ≤ 1)
      have := mul_le_mul_of_nonneg_left h4 (show (0:ℝ) ≤ 0.418 * 0.916 * 0.32 by norm_num)
      norm_num at this ⊢; linarith
    have := mul_nonneg (sub_nonneg.2 nns) (show 0 ≤ 3.09 * 0.418^2 * (ns + n)
        - 0.418 * 0.916 * 0.32 * (1.021 - P) * (P * (1 + 2.1 * P)) by linarith)
    linarith
  refine fin (f n) fpos FD' (lt_of_le_of_lt ?_ main)
  change 3.09 * (n * q)^2 ≤ 3.09 * 0.418^2 * n^2
  have := pow_le_pow_left₀ q0.le q4 2
  have := mul_le_mul_of_nonneg_left this (show 0 ≤ 3.09 * n^2 from mul_nonneg (by norm_num) (sq_nonneg _))
  have e : 3.09 * (n * q)^2 = 3.09 * n^2 * q^2 := by ring
  linarith

set_option maxHeartbeats 400000 in
/-- the middle row of `.16 < P ≤ .30`: `M₁ⁿ ≤ .945 + .305 P` -/
lemma s10t_up2_MN {a b q P u w M Mb N : ℝ} (H : s10t_Tp a b q P u w M Mb) (c : 0.35 < q) (c39 : 0.39 < q)
    (c16 : 0.16 < P) (c30 : P ≤ 0.30) (hN : N = 0.945 + 0.305 * P) : M ^ (1 - a) ≤ N := by
  have Hp := H
  obtain ⟨n0, n1, -⟩ := s10t_n H
  have P0 := H.P0
  have np : 0 < 1 - a := by linarith
  rcases le_or_gt P 0.294 with c29 | c29
  · set T := 1 + 1.15 * P + (3.40 * P - 1) * (0.39/0.643) with hT
    have MT : M ≤ T := by
      have u1 := H.u1
      have wu := H.wu
      have l0 : 0 < 1 - w := by linarith
      have R := s10t_MR Hp c.le
      have Mbu : Mb ≤ 1.15 := H.Mbl.trans (s10t_M115 Hp).2
      set Rr := (1 - u)/(1 - w) with hR
      have R0 : 0 ≤ Rr := div_nonneg (by linarith) l0.le
      have Rl : 0.39/0.643 ≤ Rr := by
        have k := s10t_kN Hp (N := 1.033) (by norm_num) ((s10t_M2 Hp c.le).2.1 c30)
        have eq : q/1.033 = q * (1000/1033) := by ring
        rw [eq, show u - w = (1 - w) - (1 - u) by ring] at k
        rw [hR, le_div_iff₀ l0]
        have h1 : (1 - w) * (q * (1000/1033)) ≤ (1 - u) * (1 - q * (1000/1033)) := by linarith
        have h2 := mul_le_mul_of_nonneg_left (show 0.39 * (1000/1033) ≤ q * (1000/1033) by linarith) l0.le
        have h3 := mul_le_mul_of_nonneg_left (show 1 - q * (1000/1033) ≤ 1 - 0.39 * (1000/1033) by linarith)
          (show 0 ≤ 1 - u by linarith)
        have e : (0.39:ℝ)/0.643 * (1 - w) = (1 - w) * (0.39 * (1000/1033)) / (1 - 0.39 * (1000/1033)) := by
          ring
        rw [e, div_le_iff₀ (by norm_num)]
        linarith
      have PMb : P * Mb ≤ 1.15 * P := by
        have := mul_le_mul_of_nonneg_left Mbu P0.le; linarith
      have h1 := mul_le_mul_of_nonneg_right (show P * Mb + 2 * w - 1 ≤ 3.40 * P - 1 by linarith [R.1]) R0
      have h2 := mul_le_mul_of_nonpos_left Rl (show 3.40 * P - 1 ≤ 0 by linarith)
      have := H.Ml
      rw [← hR] at this
      rw [hT]; linarith
    have T0 : 0 < T := lt_of_lt_of_le H.M0 MT
    refine (rpow_le_rpow H.M0.le MT np.le).trans ?_
    have bern := rpow_one_add_le_one_add_mul_self (s := T - 1) (by linarith) (p := 1 - a) np.le (by linarith)
    rw [show 1 + (T - 1) = T by ring] at bern
    refine bern.trans ?_
    have eT : T - 1 = (1.15 + 3.40 * (0.39/0.643)) * P - 0.39/0.643 := by rw [hT]; ring
    have l : -0.094 ≤ T - 1 := by rw [eT]; norm_num; linarith
    rcases le_total 0 (T - 1) with s | s
    · have h1 := mul_le_mul_of_nonneg_right n1 s
      have h2 : 0.10 * (T - 1) ≤ N - 1 := by rw [eT, hN]; norm_num; linarith
      linarith
    · have h1 := mul_le_mul_of_nonpos_right n0 s
      have h2 : 0.07 * (T - 1) ≤ N - 1 := by rw [eT, hN]; norm_num; linarith
      linarith
  · exact ((s10t_M2 Hp c.le).2.1 c30).trans (by rw [hN]; linarith)

set_option maxHeartbeats 400000 in
lemma s10t_key1 {P N Q : ℝ} (c16 : 0.16 < P) (c30 : P ≤ 0.30) (hN : N = 0.945 + 0.305 * P)
    (hQ : Q = 0.408 - 0.222 * (P - 0.20)) : N * (Q * (2.066 + 0.916 * (1.021 - P)) + 0.329 * P + 0.1446 * Q^2)
      - 2 * 0.916 * (1.021 - P) * Q^2 < N := by
  rw [hN, hQ]
  have a1 := sub_nonneg.2 c16.le
  have a2 := sub_nonneg.2 c30
  nlinarith only [c16, c30, mul_nonneg a1 a2, mul_nonneg (mul_nonneg a1 a2) a1,
    mul_nonneg (mul_nonneg a1 a2) a2]

set_option maxHeartbeats 400000 in
lemma s10t_key2 {P Q : ℝ} (c30 : 0.30 < P) (P4 : P ≤ 0.40) (hQ : Q = 0.408 - 0.222 * (P - 0.20)) :
    Q * (2.066 + 0.941 * (1.021 - P) * (1 - 2 / 1.079 * Q)) + 0.329 * P + 0.0632 * Q^2 < 1 := by
  rw [hQ]
  have a1 := sub_nonneg.2 c30.le
  have a2 := sub_nonneg.2 P4
  norm_num
  nlinarith only [c30, P4, mul_nonneg a1 a2, mul_nonneg (mul_nonneg a1 a2) a1]

set_option maxHeartbeats 400000 in
/-- the upper heights past `P = .16` -/
lemma s10t_high_up2 {a b q P u w M Mb : ℝ} (H : s10t_Ta a b q P u w M Mb) (c : 0.35 < q) (c16 : 0.16 < P) :
    s10_sign a b q P u w 1.12 0 True := by
  have Hp := H.tos10t_Tp
  obtain ⟨n0, n1, -⟩ := s10t_n Hp
  have q0 := H.q0
  have q4 := H.q4
  have P0 := H.P0
  have np : 0 < 1 - a := by linarith
  have P4 : P ≤ 0.40 := by
    by_contra h
    have := H.q34 (not_le.1 h).le
    linarith
  have ξ0 : (0:ℝ) < 1 + 2.1 * P := by linarith
  have R : ∀ A B : ℝ, A ≤ 2.01 * (1-a) * q → 1.97 * (1-a) * q ≤ A → P ≤ B → B ≤ 1.042 * P → 0.822 * P ≤ (a - b) * B →
      1.644 * (P * (1 + 2.1 * P)) ≤ 2 * ((a - b) * B) + ((0.88 * A + 2 * B)^2
        - (0.88 * A + 2 * B - 2 * (a - b) * B)^2 / (1 - a + (1 - u))) := by
    intro A B A2 A1 B1 _ dB
    have := s10t_squares2 H c P4 A2 A1 B1
    have := sq_nonneg P
    linarith
  have lw : 1 - w ≤ 1.021 - P := by linarith [H.wl]
  have nn1 : (1-a)^2 ≤ 0.01 / P * P := by
    rw [div_mul_cancel₀ _ P0.ne']
    have := pow_le_pow_left₀ np.le n1 2
    norm_num at this ⊢; linarith
  -- one polynomial inequality per row
  have go : ∀ E N Q T : ℝ, Kj a (u - w) ≤ 2.066 + E * ((u - w)/(2 - (u - w))) → 0 ≤ E → E ≤ 0.941 → 0.9 ≤ N →
      M ^ (1 - a) ≤ N → q ≤ Q → (2/N) * Q ≤ 1 → 0 ≤ T → 0.0309 ≤ T * (P * (1 + 2.1 * P)) →
      Q * (2.066 + E * (1.021 - P) * (1 - (2/N) * Q)) + 0.329 * P + T * Q^2 < 1 →
      s10_sign a b q P u w 1.12 0 True := by
    intro E N Q T ka E0 E1 N1 MN qQ eQ T0 hT h
    have N0 : 0 < N := by linarith
    have z := s10t_zj Hp N1 MN
    have e2 : 2 * (q/N) = (2/N) * q := by ring
    rw [e2] at z
    have e0 : (0:ℝ) ≤ 2/N := div_nonneg (by norm_num) N0.le
    have eq1 : (2/N) * q ≤ 1 := (mul_le_mul_of_nonneg_left qQ e0).trans eQ
    have c0 : (0:ℝ) ≤ 1.021 - P := by linarith
    have FD := s10t_FDa H ka (c := 1.021 - P) (e := 2/N) (Q := Q)
      (z.trans (mul_le_mul_of_nonneg_right lw (by linarith))) E0 c0
      ((mul_le_mul E1 (show 1.021 - P ≤ 1 by linarith) c0 (by norm_num)).trans (by norm_num)) qQ e0 eQ
    have TQ : 0 ≤ T * Q^2 := mul_nonneg T0 (sq_nonneg _)
    set F := 1 - Q * (2.066 + E * (1.021 - P) * (1 - (2/N) * Q)) - 0.329 * P with hF
    have F0 : 0 < F := by rw [hF]; linarith
    refine s10t_after_core H F0 FD ξ0 ?_ R
    refine s10t_T3 P0 ξ0 nn1 ?_
    have q2 : q^2 ≤ Q^2 := pow_le_pow_left₀ q0.le qQ 2
    have t1 : 0 ≤ 0.01 / P := div_nonneg (by norm_num) P0.le
    have h1 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left q2 (show (0:ℝ) ≤ 3.09 by norm_num)) t1
    refine lt_of_le_of_lt h1 ?_
    rw [mul_div_assoc', div_lt_iff₀ P0]
    have h2 := mul_le_mul_of_nonneg_right hT (sq_nonneg Q)
    have h3 : T * Q^2 < F := by rw [hF]; linarith
    have h4 := mul_lt_mul_of_pos_right h3 (mul_pos P0 ξ0)
    linarith
  have Ka := s10t_Ka941 Hp
  rcases le_or_gt P 0.30 with c30 | c30
  · rcases le_or_gt q 0.39 with c39 | c39
    · refine go 0.941 1.033 0.39 0.1446 Ka (by norm_num) le_rfl (by norm_num) ((s10t_M2 Hp c.le).2.1 c30) c39
        (by norm_num) (by norm_num) ?_ ?_
      · have := mul_le_mul c16.le (show 1 + 2.1 * 0.16 ≤ 1 + 2.1 * P by linarith) (by norm_num) P0.le
        norm_num at this ⊢; linarith
      · norm_num; linarith
    · have Qa := H.Qa (by linarith) P4
      set N := 0.945 + 0.305 * P with hN
      have N1 : 0.99 ≤ N := by rw [hN]; linarith
      have N0 : 0 < N := by linarith
      have MN : M ^ (1 - a) ≤ N := s10t_up2_MN Hp c c39 c16 c30 hN
      set Q := 0.408 - 0.222 * (P - 0.20) with hQ
      have Q0 : 0.38 ≤ Q := by rw [hQ]; linarith
      have Q1 : Q ≤ 0.4169 := by rw [hQ]; linarith
      refine go 0.916 N Q 0.1446 (s10t_Ka916 Hp c39.le) (by norm_num) (by norm_num) (by linarith) MN Qa ?_
        (by norm_num) ?_ ?_
      · rw [div_mul_eq_mul_div, div_le_one N0]; linarith
      · have := mul_le_mul c16.le (show 1 + 2.1 * 0.16 ≤ 1 + 2.1 * P by linarith) (by norm_num) P0.le
        norm_num at this ⊢; linarith
      · have key := s10t_key1 c16 c30 hN hQ
        have e : Q * (2.066 + 0.916 * (1.021 - P) * (1 - 2 / N * Q)) + 0.329 * P + 0.1446 * Q^2
            = (N * (Q * (2.066 + 0.916 * (1.021 - P)) + 0.329 * P + 0.1446 * Q^2)
              - 2 * 0.916 * (1.021 - P) * Q^2) / N := by
          have := N0.ne'; field_simp <;> ring
        rw [e, div_lt_one N0]; exact key
  · have Qa := H.Qa (by linarith) P4
    set Q := 0.408 - 0.222 * (P - 0.20) with hQ
    have Q0 : 0.36 ≤ Q := by rw [hQ]; linarith
    have Q1 : Q ≤ 0.3859 := by rw [hQ]; linarith
    refine go 0.941 1.079 Q 0.0632 Ka (by norm_num) le_rfl (by norm_num) ((s10t_M2 Hp c.le).2.2 P4) Qa ?_
      (by norm_num) ?_ ?_
    · rw [div_mul_eq_mul_div, div_le_one (by norm_num)]; linarith
    · have := mul_le_mul c30.le (show 1 + 2.1 * 0.30 ≤ 1 + 2.1 * P by linarith) (by norm_num) P0.le
      norm_num at this ⊢; linarith
    · exact s10t_key2 c30 P4 hQ

lemma s10t_high {a b q P u w M Mb : ℝ} (H : s10t_Ta a b q P u w M Mb) : s10_sign a b q P u w 1.12 0 True := by
  rcases le_or_gt q 0.35 with c | c
  · exact s10t_high_low H c
  rcases le_or_gt P 0.16 with c1 | c1
  · exact s10t_high_up1 H c c1
  · exact s10t_high_up2 H c c1

end
end Smol1
