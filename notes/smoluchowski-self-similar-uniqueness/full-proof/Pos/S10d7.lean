import Pos.S10d6
/-! S10, EXCURSION-RISE §4: test (7) on rows three and four (PAPER.md 7226-7249). -/
open Real Set
namespace Smol1
noncomputable section

lemma s10t_Row3 : s10t_Row 1.12 0.03 0.9868 3.076 2.068 0.74 0.33 where
  lo3 := le_rfl
  F0 q hq := by nlinarith only [hq.1, hq.2, mul_nonneg (sub_nonneg.2 hq.2) (show (0:ℝ) ≤ 3.076 - 2.068*(q+0.418) by linarith [hq.2])]
  F1 q hq := by
    have := mul_nonneg (sub_nonneg.2 hq.1) (show (0:ℝ) ≤ 3.076 - 2.068*(q+0.33) by linarith [hq.2])
    nlinarith only [this]
  d0 q hq := by linarith [hq.1]
  d1 q hq := by linarith [hq.2]
  f20 := by norm_num
  f21 := le_rfl
  i10 := by norm_num
  i11 := le_rfl
  v0 q hq := by linarith [hq.2]
  K0 q hq := by
    rw [s10t_K, le_div_iff₀ (by linarith [hq.2])]; linarith [hq.2]
  K1 q hq := by
    rw [s10t_K, div_le_iff₀ (by linarith [hq.2])]; linarith [hq.1]
  j0 := by norm_num
  j1 := le_rfl

lemma s10t_Row4 : s10t_Row (1/0.966) 0 0.9746 2.956 1.840 (-0.47) 0.38 where
  lo3 := by norm_num
  F0 q hq := by nlinarith only [hq.1, hq.2, mul_nonneg (sub_nonneg.2 hq.2) (show (0:ℝ) ≤ 2.956 - 1.84*(q+0.418) by linarith [hq.2])]
  F1 q hq := by
    have := mul_nonneg (sub_nonneg.2 hq.1) (show (0:ℝ) ≤ 2.956 - 1.84*(q+0.38) by linarith [hq.2])
    nlinarith only [this]
  d0 q hq := by linarith [hq.1]
  d1 q hq := by linarith [hq.2]
  f20 := by norm_num
  f21 := by norm_num
  i10 := by norm_num
  i11 := by norm_num
  v0 q hq := by
    have e : 1/0.966 * q = q/0.966 := by ring
    have : q/0.966 ≤ 0.44 := by rw [div_le_iff₀ (by norm_num)]; linarith [hq.2]
    rw [e]; linarith
  K0 q hq := by
    have e : 1/0.966 * q = q/0.966 := by ring
    have h : q/0.966 ≤ 0.4328 := by rw [div_le_iff₀ (by norm_num)]; linarith [hq.2]
    rw [s10t_K, e, sub_zero, le_div_iff₀ (by linarith)]; linarith
  K1 q hq := by
    have e : 1/0.966 * q = q/0.966 := by ring
    have h : q/0.966 ≤ 0.4328 := by rw [div_le_iff₀ (by norm_num)]; linarith [hq.2]
    have h' : 0.39 ≤ q/0.966 := by rw [le_div_iff₀ (by norm_num)]; linarith [hq.1]
    rw [s10t_K, e, sub_zero, div_le_iff₀ (by linarith)]; linarith
  j0 := le_rfl
  j1 := by norm_num

/-- from the two ends in `n` to every `n`, then to the product with `U` -/
lemma s10t_v {i1 i0 f0 f1 f2 j lo α n q : ℝ} (R : s10t_Row i1 i0 f0 f1 f2 j lo) (α0 : 0 < α) (n0 : 0.07 ≤ n) (n1 : n ≤ 0.10)
    (hq : q ∈ Icc lo 0.418) (h7 : s10t_Pn i1 i0 f0 f1 f2 j α 0.07 q < 1) (h10 : s10t_Pn i1 i0 f0 f1 f2 j α 0.10 q < 1) :
    1.261 * (n*q)^2 * s10t_K i1 i0 q * (1 - j*(f0 - f1*q + f2*q^2)/1.261
        - 0.095 * s10t_K i1 i0 q * (f0 - f1*q + f2*q^2) / (n*q))
      < α * (f0 - f1*q + f2*q^2) * s10_U n q := by
  have n00 : 0 < n := by linarith
  have q3 : 0.33 ≤ q := R.lo3.trans hq.1
  have q0 : 0 < q := by linarith
  have F0 := R.F0 q hq
  have K0 : 0 < s10t_K i1 i0 q := lt_of_lt_of_le (by norm_num) (R.K0 q hq)
  obtain ⟨-, j2, j3⟩ := s10t_Jpos R n0 hq
  set F := f0 - f1*q + f2*q^2 with hF
  set K := s10t_K i1 i0 q with hK
  set c0 := 1 - j*F/1.261 with hc0
  set c1 := 0.095 * K * F / q with hc1
  set κ := 1.261 * q^2 * K * q / (α * F * 0.429 * 0.430) with hκ
  have κ0 : 0 < κ := div_pos (mul_pos (mul_pos (mul_pos (by norm_num) (pow_pos q0 2)) K0) q0)
    (mul_pos (mul_pos (mul_pos α0 F0) (by norm_num)) (by norm_num))
  have eP : ∀ m : ℝ, s10t_Pn i1 i0 f0 f1 f2 j α m q = m^2 * κ * (c0 - c1/m) * exp (s10t_Phi m q - s10t_gex q) := by
    intro m; simp only [s10t_Pn, s10t_J, ← hF, ← hK, hκ, hc0, hc1]
  have key : ∀ m β : ℝ, s10t_Pn i1 i0 f0 f1 f2 j α m q ≤ β ↔
      m^2 * exp (s10t_Phi m q) * (c0 - c1/m) ≤ β * exp (s10t_gex q) / κ := by
    intro m β
    rw [eP, le_div_iff₀ κ0, exp_sub, ← div_le_iff₀ (exp_pos _)]
    constructor <;> intro h <;> refine le_trans (le_of_eq (by ring)) h
  set β := max (s10t_Pn i1 i0 f0 f1 f2 j α 0.07 q) (s10t_Pn i1 i0 f0 f1 f2 j α 0.10 q) with hβ
  have β1 : β < 1 := max_lt h7 h10
  have β0 : 0 < β := by
    refine lt_of_lt_of_le ?_ (le_max_left _ _)
    rw [eP]
    have : 0 < c0 - c1/0.07 := by
      have : c1/0.07 = c1 * (100/7) := by ring
      linarith
    exact mul_pos (mul_pos (mul_pos (by norm_num) κ0) this) (exp_pos _)
  have c1z : 0 ≤ c1 := div_nonneg (mul_nonneg (mul_nonneg (by norm_num) K0.le) F0.le) q0.le
  have main := s10t_nconv (c0 := c0) (c1 := c1) (β := β * exp (s10t_gex q) / κ) 2 le_rfl q0 hq.2 c1z (by linarith)
    (by linarith) (div_pos (mul_pos β0 (exp_pos _)) κ0) n0 n1 ((key _ _).1 (le_max_left _ _)) ((key _ _).1 (le_max_right _ _))
  have P : s10t_Pn i1 i0 f0 f1 f2 j α n q < 1 := lt_of_le_of_lt ((key _ _).2 main) β1
  rw [eP] at P
  have eJ : 1 - j*F/1.261 - 0.095 * K * F / (n*q) = c0 - c1/n := by
    rw [hc0, hc1]; have := q0.ne'; have := n00.ne'; field_simp <;> ring
  have q18 : 0.18 ≤ q := by linarith
  have m : max (0.24:ℝ) q = q := max_eq_right (by linarith)
  rw [eJ, s10t_U_eq n00 q18, m]
  set E := exp (s10t_Phi n q - s10t_gex q) with hE
  have E0 : 0 < E := exp_pos _
  have Ei : exp (s10t_gex q - s10t_Phi n q) = E⁻¹ := by rw [hE, ← exp_neg, neg_sub]
  rw [Ei]
  have e1 : 1.261 * (n*q)^2 * K * (c0 - c1/n)
      = (n^2 * κ * (c0 - c1/n) * E) * (α * F * 0.429 * 0.430 / (q * E)) := by
    have := α0.ne'; have := F0.ne'; have := q0.ne'; have := E0.ne'
    rw [hκ]; field_simp <;> ring
  have e2 : α * F * (0.429 * (0.430 / q) * E⁻¹) = α * F * 0.429 * 0.430 / (q * E) := by
    have := q0.ne'; have := E0.ne'; field_simp <;> ring
  rw [e1, e2]
  have p : 0 < α * F * 0.429 * 0.430 / (q * E) :=
    div_pos (mul_pos (mul_pos (mul_pos α0 F0) (by norm_num)) (by norm_num)) (mul_pos q0 E0)
  have := mul_lt_mul_of_pos_right P p
  rwa [one_mul] at this

lemma s10t_small3 : (0.94:ℝ) * exp (125 * 0.022^2) < 1 := by
  have h := (abs_le.1 (s10t_exp_sum (a := 125 * 0.022^2) (by rw [abs_of_nonneg (by norm_num)]; norm_num))).2
  rw [abs_of_nonneg (by norm_num : (0:ℝ) ≤ 125 * 0.022^2)] at h
  norm_num at h ⊢
  linarith

lemma s10t_small4 : (0.95:ℝ) * exp (125 * 0.019^2) < 1 := by
  have h := (abs_le.1 (s10t_exp_sum (a := 125 * 0.019^2) (by rw [abs_of_nonneg (by norm_num)]; norm_num))).2
  rw [abs_of_nonneg (by norm_num : (0:ℝ) ≤ 125 * 0.019^2)] at h
  norm_num at h ⊢
  linarith

lemma s10t_p3_33_07 : s10t_Pn 1.12 0.03 0.9868 3.076 2.068 0.74 0.426 0.07 0.33 ≤ 0.94 := by
  have h := s10t_n3_33_07
  unfold s10t_Pn s10t_J s10t_K
  norm_num at h ⊢
  exact h

lemma s10t_p3_352_07 : s10t_Pn 1.12 0.03 0.9868 3.076 2.068 0.74 0.426 0.07 0.352 ≤ 0.94 := by
  have h := s10t_n3_352_07
  unfold s10t_Pn s10t_J s10t_K
  norm_num at h ⊢
  exact h

lemma s10t_p3_374_07 : s10t_Pn 1.12 0.03 0.9868 3.076 2.068 0.74 0.426 0.07 0.374 ≤ 0.94 := by
  have h := s10t_n3_374_07
  unfold s10t_Pn s10t_J s10t_K
  norm_num at h ⊢
  exact h

lemma s10t_p3_396_07 : s10t_Pn 1.12 0.03 0.9868 3.076 2.068 0.74 0.426 0.07 0.396 ≤ 0.94 := by
  have h := s10t_n3_396_07
  unfold s10t_Pn s10t_J s10t_K
  norm_num at h ⊢
  exact h

lemma s10t_p3_418_07 : s10t_Pn 1.12 0.03 0.9868 3.076 2.068 0.74 0.426 0.07 0.418 ≤ 0.94 := by
  have h := s10t_n3_418_07
  unfold s10t_Pn s10t_J s10t_K
  norm_num at h ⊢
  exact h

lemma s10t_i3_07 {q : ℝ} (hq : q ∈ Icc 0.33 0.418) : s10t_Pn 1.12 0.03 0.9868 3.076 2.068 0.74 0.426 0.07 q < 1 := by
  have go : ∀ x0 x1 : ℝ, 0.33 ≤ x0 → q ∈ Icc x0 x1 → x1 ≤ 0.418 → x1 - x0 ≤ 0.022 →
      s10t_Pn 1.12 0.03 0.9868 3.076 2.068 0.74 0.426 0.07 x0 ≤ 0.94 → s10t_Pn 1.12 0.03 0.9868 3.076 2.068 0.74 0.426 0.07 x1 ≤ 0.94 →
      s10t_Pn 1.12 0.03 0.9868 3.076 2.068 0.74 0.426 0.07 q < 1 := fun x0 x1 h0 h h1 xh P0 P1 =>
    s10t_interp (α := 0.426) (n := 0.07) (β := 0.94) s10t_Row3 (by norm_num) (by norm_num) (by norm_num) h0 h h1 xh (by norm_num) P0 P1 s10t_small3
  rcases le_or_gt q 0.352 with c1 | c1
  · exact go 0.33 0.352 (by norm_num) ⟨hq.1, c1⟩ (by norm_num) (by norm_num) s10t_p3_33_07 s10t_p3_352_07
  rcases le_or_gt q 0.374 with c2 | c2
  · exact go 0.352 0.374 (by norm_num) ⟨c1.le, c2⟩ (by norm_num) (by norm_num) s10t_p3_352_07 s10t_p3_374_07
  rcases le_or_gt q 0.396 with c3 | c3
  · exact go 0.374 0.396 (by norm_num) ⟨c2.le, c3⟩ (by norm_num) (by norm_num) s10t_p3_374_07 s10t_p3_396_07
  exact go 0.396 0.418 (by norm_num) ⟨c3.le, hq.2⟩ (by norm_num) (by norm_num) s10t_p3_396_07 s10t_p3_418_07

lemma s10t_p3_33_10 : s10t_Pn 1.12 0.03 0.9868 3.076 2.068 0.74 0.426 0.10 0.33 ≤ 0.94 := by
  have h := s10t_n3_33_10
  unfold s10t_Pn s10t_J s10t_K
  norm_num at h ⊢
  exact h

lemma s10t_p3_352_10 : s10t_Pn 1.12 0.03 0.9868 3.076 2.068 0.74 0.426 0.10 0.352 ≤ 0.94 := by
  have h := s10t_n3_352_10
  unfold s10t_Pn s10t_J s10t_K
  norm_num at h ⊢
  exact h

lemma s10t_p3_374_10 : s10t_Pn 1.12 0.03 0.9868 3.076 2.068 0.74 0.426 0.10 0.374 ≤ 0.94 := by
  have h := s10t_n3_374_10
  unfold s10t_Pn s10t_J s10t_K
  norm_num at h ⊢
  exact h

lemma s10t_p3_396_10 : s10t_Pn 1.12 0.03 0.9868 3.076 2.068 0.74 0.426 0.10 0.396 ≤ 0.94 := by
  have h := s10t_n3_396_10
  unfold s10t_Pn s10t_J s10t_K
  norm_num at h ⊢
  exact h

lemma s10t_p3_418_10 : s10t_Pn 1.12 0.03 0.9868 3.076 2.068 0.74 0.426 0.10 0.418 ≤ 0.94 := by
  have h := s10t_n3_418_10
  unfold s10t_Pn s10t_J s10t_K
  norm_num at h ⊢
  exact h

lemma s10t_i3_10 {q : ℝ} (hq : q ∈ Icc 0.33 0.418) : s10t_Pn 1.12 0.03 0.9868 3.076 2.068 0.74 0.426 0.10 q < 1 := by
  have go : ∀ x0 x1 : ℝ, 0.33 ≤ x0 → q ∈ Icc x0 x1 → x1 ≤ 0.418 → x1 - x0 ≤ 0.022 →
      s10t_Pn 1.12 0.03 0.9868 3.076 2.068 0.74 0.426 0.10 x0 ≤ 0.94 → s10t_Pn 1.12 0.03 0.9868 3.076 2.068 0.74 0.426 0.10 x1 ≤ 0.94 →
      s10t_Pn 1.12 0.03 0.9868 3.076 2.068 0.74 0.426 0.10 q < 1 := fun x0 x1 h0 h h1 xh P0 P1 =>
    s10t_interp (α := 0.426) (n := 0.10) (β := 0.94) s10t_Row3 (by norm_num) (by norm_num) (by norm_num) h0 h h1 xh (by norm_num) P0 P1 s10t_small3
  rcases le_or_gt q 0.352 with c1 | c1
  · exact go 0.33 0.352 (by norm_num) ⟨hq.1, c1⟩ (by norm_num) (by norm_num) s10t_p3_33_10 s10t_p3_352_10
  rcases le_or_gt q 0.374 with c2 | c2
  · exact go 0.352 0.374 (by norm_num) ⟨c1.le, c2⟩ (by norm_num) (by norm_num) s10t_p3_352_10 s10t_p3_374_10
  rcases le_or_gt q 0.396 with c3 | c3
  · exact go 0.374 0.396 (by norm_num) ⟨c2.le, c3⟩ (by norm_num) (by norm_num) s10t_p3_374_10 s10t_p3_396_10
  exact go 0.396 0.418 (by norm_num) ⟨c3.le, hq.2⟩ (by norm_num) (by norm_num) s10t_p3_396_10 s10t_p3_418_10

lemma s10t_v3 {n q : ℝ} (n0 : 0.07 ≤ n) (n1 : n ≤ 0.10) (hq : q ∈ Icc 0.33 0.418) :
    1.261 * (n*q)^2 * s10t_K 1.12 0.03 q * (1 - 0.74*(s10t_F3 q)/1.261
        - 0.095 * s10t_K 1.12 0.03 q * (s10t_F3 q) / (n*q))
      < 0.426 * (s10t_F3 q) * s10_U n q :=
  s10t_v s10t_Row3 (by norm_num) n0 n1 hq (s10t_i3_07 hq) (s10t_i3_10 hq)

lemma s10t_p4_38_07 : s10t_Pn (1/0.966) 0 0.9746 2.956 1.840 (-0.47) 0.474 0.07 0.38 ≤ 0.95 := by
  have h := s10t_n4_38_07
  unfold s10t_Pn s10t_J s10t_K
  norm_num at h ⊢
  exact h

lemma s10t_p4_399_07 : s10t_Pn (1/0.966) 0 0.9746 2.956 1.840 (-0.47) 0.474 0.07 0.399 ≤ 0.95 := by
  have h := s10t_n4_399_07
  unfold s10t_Pn s10t_J s10t_K
  norm_num at h ⊢
  exact h

lemma s10t_p4_418_07 : s10t_Pn (1/0.966) 0 0.9746 2.956 1.840 (-0.47) 0.474 0.07 0.418 ≤ 0.95 := by
  have h := s10t_n4_418_07
  unfold s10t_Pn s10t_J s10t_K
  norm_num at h ⊢
  exact h

lemma s10t_i4_07 {q : ℝ} (hq : q ∈ Icc 0.38 0.418) : s10t_Pn (1/0.966) 0 0.9746 2.956 1.840 (-0.47) 0.474 0.07 q < 1 := by
  have go : ∀ x0 x1 : ℝ, 0.38 ≤ x0 → q ∈ Icc x0 x1 → x1 ≤ 0.418 → x1 - x0 ≤ 0.019 →
      s10t_Pn (1/0.966) 0 0.9746 2.956 1.840 (-0.47) 0.474 0.07 x0 ≤ 0.95 → s10t_Pn (1/0.966) 0 0.9746 2.956 1.840 (-0.47) 0.474 0.07 x1 ≤ 0.95 →
      s10t_Pn (1/0.966) 0 0.9746 2.956 1.840 (-0.47) 0.474 0.07 q < 1 := fun x0 x1 h0 h h1 xh P0 P1 =>
    s10t_interp (α := 0.474) (n := 0.07) (β := 0.95) s10t_Row4 (by norm_num) (by norm_num) (by norm_num) h0 h h1 xh (by norm_num) P0 P1 s10t_small4
  rcases le_or_gt q 0.399 with c1 | c1
  · exact go 0.38 0.399 (by norm_num) ⟨hq.1, c1⟩ (by norm_num) (by norm_num) s10t_p4_38_07 s10t_p4_399_07
  exact go 0.399 0.418 (by norm_num) ⟨c1.le, hq.2⟩ (by norm_num) (by norm_num) s10t_p4_399_07 s10t_p4_418_07

lemma s10t_p4_38_10 : s10t_Pn (1/0.966) 0 0.9746 2.956 1.840 (-0.47) 0.474 0.10 0.38 ≤ 0.95 := by
  have h := s10t_n4_38_10
  unfold s10t_Pn s10t_J s10t_K
  norm_num at h ⊢
  exact h

lemma s10t_p4_399_10 : s10t_Pn (1/0.966) 0 0.9746 2.956 1.840 (-0.47) 0.474 0.10 0.399 ≤ 0.95 := by
  have h := s10t_n4_399_10
  unfold s10t_Pn s10t_J s10t_K
  norm_num at h ⊢
  exact h

lemma s10t_p4_418_10 : s10t_Pn (1/0.966) 0 0.9746 2.956 1.840 (-0.47) 0.474 0.10 0.418 ≤ 0.95 := by
  have h := s10t_n4_418_10
  unfold s10t_Pn s10t_J s10t_K
  norm_num at h ⊢
  exact h

lemma s10t_i4_10 {q : ℝ} (hq : q ∈ Icc 0.38 0.418) : s10t_Pn (1/0.966) 0 0.9746 2.956 1.840 (-0.47) 0.474 0.10 q < 1 := by
  have go : ∀ x0 x1 : ℝ, 0.38 ≤ x0 → q ∈ Icc x0 x1 → x1 ≤ 0.418 → x1 - x0 ≤ 0.019 →
      s10t_Pn (1/0.966) 0 0.9746 2.956 1.840 (-0.47) 0.474 0.10 x0 ≤ 0.95 → s10t_Pn (1/0.966) 0 0.9746 2.956 1.840 (-0.47) 0.474 0.10 x1 ≤ 0.95 →
      s10t_Pn (1/0.966) 0 0.9746 2.956 1.840 (-0.47) 0.474 0.10 q < 1 := fun x0 x1 h0 h h1 xh P0 P1 =>
    s10t_interp (α := 0.474) (n := 0.10) (β := 0.95) s10t_Row4 (by norm_num) (by norm_num) (by norm_num) h0 h h1 xh (by norm_num) P0 P1 s10t_small4
  rcases le_or_gt q 0.399 with c1 | c1
  · exact go 0.38 0.399 (by norm_num) ⟨hq.1, c1⟩ (by norm_num) (by norm_num) s10t_p4_38_10 s10t_p4_399_10
  exact go 0.399 0.418 (by norm_num) ⟨c1.le, hq.2⟩ (by norm_num) (by norm_num) s10t_p4_399_10 s10t_p4_418_10

lemma s10t_v4 {n q : ℝ} (n0 : 0.07 ≤ n) (n1 : n ≤ 0.10) (hq : q ∈ Icc 0.38 0.418) :
    1.261 * (n*q)^2 * s10t_K (1/0.966) 0 q * (1 - (-0.47)*(s10t_F4 q)/1.261
        - 0.095 * s10t_K (1/0.966) 0 q * (s10t_F4 q) / (n*q))
      < 0.474 * (s10t_F4 q) * s10_U n q :=
  s10t_v s10t_Row4 (by norm_num) n0 n1 hq (s10t_i4_07 hq) (s10t_i4_10 hq)

end
end Smol1
