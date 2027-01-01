import Pos.Pass

namespace Smol1
open Real

/-! BLOCK-SERIES: the sharper `K_a` bounds, ten terms of the series. -/

lemma s15_hc_lb {n : ℝ} (n0 : 0.1 ≤ n) (n1 : n ≤ 0.15) (i : ℕ) (c : ℝ)
    (h : c ≤ (1 + 0.85 / ((i:ℝ) + 1)) * pf 0.85 i) : c * n ≤ hc (1 - n) i := by
  have pm : pf 0.85 i ≤ pf (1 - n) i := by
    unfold pf
    refine Finset.prod_le_prod (fun j _ => by positivity) (fun j _ => ?_)
    have := Nat.cast_nonneg (α := ℝ) j
    exact div_le_div_of_nonneg_right (by linarith) (by positivity)
  have p0 : 0 ≤ pf 0.85 i := (pf_pos (by norm_num) i).le
  have f : 1 + 0.85 / ((i:ℝ) + 1) ≤ 1 + (1 - n) / ((i:ℝ) + 1) := by
    have : 0.85 / ((i:ℝ) + 1) ≤ (1 - n) / ((i:ℝ) + 1) := div_le_div_of_nonneg_right (by linarith) (by positivity)
    linarith
  have f0 : (0:ℝ) ≤ 1 + 0.85 / ((i:ℝ) + 1) := by positivity
  have m := h.trans (mul_le_mul f pm p0 (f0.trans f))
  rw [hc_eq, show 1 - (1 - n) = n by ring, mul_assoc, mul_comm c]
  exact mul_le_mul_of_nonneg_left m (by linarith)

noncomputable def s15_c10 (k : ℝ) : ℝ :=
  1.2109 / (1 * (2 * 1 + k)) + 1.002 / (2 * (2 * 2 + k)) + 0.897 / (3 * (2 * 3 + k)) + 0.677 / (4 * (2 * 4 + k))
    + 0.677 / (5 * (2 * 5 + k)) + 0.677 / (6 * (2 * 6 + k)) + 0.677 / (7 * (2 * 7 + k)) + 0.677 / (8 * (2 * 8 + k))
    + 0.677 / (9 * (2 * 9 + k)) + 0.677 / (10 * (2 * 10 + k))

lemma s15_Ka_ten {n k E : ℝ} (n0 : 0.1 ≤ n) (n1 : n ≤ 0.15) (k0 : 0 ≤ k) (k1 : k < 2)
    (hE : E ≤ 0.42 + 1.04 * n + 1.048 * ((2 - k) * s15_c10 k)) :
    Kj (1 - n) k ≤ 2.066 + (1 - E * n) * (k / (2 - k)) := by
  have l0 : 0 < 1 - n := by linarith
  have l1 : 1 - n < 1 := by linarith
  have G := (ps_Ga (by linarith : 0 ≤ n) n1).2
  have Glo := (ps_Ga (by linarith : 0 ≤ n) n1).1
  have G0 : 0 < Gamma (1 + n) := Gamma_pos_of_pos (by linarith)
  have G1 : Gamma (1 + n) ≤ 1 := Gamma_le_one (by linarith) (by linarith)
  have K0 := (ps_GK0 (by linarith : 0.06 ≤ n) n1).2
  have s0 := ps_Tsum l0 l1 (x := 0) (by norm_num)
  have sk := ps_Tsum l0 l1 (x := k) (by linarith)
  set z := k / (2 - k) with hz
  have z0 : 0 ≤ z := div_nonneg k0 (by linarith)
  have d := s0.sub sk
  have dterm : ∀ i : ℕ, hc (1 - n) (i + 1) / (i + 1 + 0 / 2) - hc (1 - n) (i + 1) / (i + 1 + k / 2)
      = z * ((2 - k) * (hc (1 - n) (i + 1) / (((i:ℝ) + 1) * (2 * ((i:ℝ) + 1) + k)))) := by
    intro i
    have i1 : (0:ℝ) < (i:ℝ) + 1 := by positivity
    rw [hz]
    generalize (i:ℝ) + 1 = m at i1 ⊢
    have a : 2 * m + k ≠ 0 := by linarith
    have b : m + k / 2 ≠ 0 := by linarith
    have c : 2 - k ≠ 0 := by linarith
    have := i1.ne'
    rw [zero_div, add_zero]; field_simp; ring
  have ten := d.sum_le_tsum (Finset.range 10) (fun i _ => by
    rw [dterm]
    have i0 := Nat.cast_nonneg (α := ℝ) i
    refine mul_nonneg z0 (mul_nonneg (by linarith) (div_nonneg (hc_nonneg l0 l1.le _) (mul_nonneg (by linarith) (by linarith))))
    )
  rw [s0.tsum_sub sk] at ten
  simp only [dterm, Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.cast_zero, Nat.cast_one,
    Nat.cast_ofNat] at ten
  change _ ≤ ps_T (1 - n) 0 - ps_T (1 - n) k at ten
  have H : ∀ i : ℕ, ∀ c : ℝ, c ≤ (1 + 0.85 / ((i:ℝ) + 1)) * pf 0.85 i → c * n ≤ hc (1 - n) i :=
    fun i c h => s15_hc_lb n0 n1 i c h
  have c10 : n * s15_c10 k ≤ hc (1 - n) 1 / (1 * (2 * 1 + k)) + hc (1 - n) 2 / ((1 + 1) * (2 * (1 + 1) + k))
      + hc (1 - n) 3 / ((2 + 1) * (2 * (2 + 1) + k)) + hc (1 - n) 4 / ((3 + 1) * (2 * (3 + 1) + k))
      + hc (1 - n) 5 / ((4 + 1) * (2 * (4 + 1) + k)) + hc (1 - n) 6 / ((5 + 1) * (2 * (5 + 1) + k))
      + hc (1 - n) 7 / ((6 + 1) * (2 * (6 + 1) + k)) + hc (1 - n) 8 / ((7 + 1) * (2 * (7 + 1) + k))
      + hc (1 - n) 9 / ((8 + 1) * (2 * (8 + 1) + k)) + hc (1 - n) 10 / ((9 + 1) * (2 * (9 + 1) + k)) := by
    have T : ∀ (i : ℕ) (c m : ℝ), c ≤ (1 + 0.85 / ((i:ℝ) + 1)) * pf 0.85 i → 0 < m →
        n * (c / m) ≤ hc (1 - n) i / m := by
      intro i c m h m0
      rw [mul_div_assoc', mul_comm]
      exact div_le_div_of_nonneg_right (H i c h) m0.le
    refine (le_of_eq (show n * s15_c10 k = n * (1.2109 / (1 * (2 * 1 + k))) + n * (1.002 / (2 * (2 * 2 + k))) + n * (0.897 / (3 * (2 * 3 + k))) + n * (0.677 / (4 * (2 * 4 + k))) + n * (0.677 / (5 * (2 * 5 + k))) + n * (0.677 / (6 * (2 * 6 + k))) + n * (0.677 / (7 * (2 * 7 + k))) + n * (0.677 / (8 * (2 * 8 + k))) + n * (0.677 / (9 * (2 * 9 + k))) + n * (0.677 / (10 * (2 * 10 + k)))
        by unfold s15_c10; ring)).trans ?_
    refine add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add
      (add_le_add ?_ ?_) ?_) ?_) ?_) ?_) ?_) ?_) ?_) ?_
    · have h := T 1 1.2109 (1 * (2 * 1 + k)) (by norm_num [pf, Finset.prod_range_succ]) (mul_pos (by norm_num) (by linarith))
      refine h.trans_eq ?_
      ring
    · have h := T 2 1.002 (2 * (2 * 2 + k)) (by norm_num [pf, Finset.prod_range_succ]) (mul_pos (by norm_num) (by linarith))
      refine h.trans_eq ?_
      ring
    · have h := T 3 0.897 (3 * (2 * 3 + k)) (by norm_num [pf, Finset.prod_range_succ]) (mul_pos (by norm_num) (by linarith))
      refine h.trans_eq ?_
      ring
    · have h := T 4 0.677 (4 * (2 * 4 + k)) (by norm_num [pf, Finset.prod_range_succ]) (mul_pos (by norm_num) (by linarith))
      refine h.trans_eq ?_
      ring
    · have h := T 5 0.677 (5 * (2 * 5 + k)) (by norm_num [pf, Finset.prod_range_succ]) (mul_pos (by norm_num) (by linarith))
      refine h.trans_eq ?_
      ring
    · have h := T 6 0.677 (6 * (2 * 6 + k)) (by norm_num [pf, Finset.prod_range_succ]) (mul_pos (by norm_num) (by linarith))
      refine h.trans_eq ?_
      ring
    · have h := T 7 0.677 (7 * (2 * 7 + k)) (by norm_num [pf, Finset.prod_range_succ]) (mul_pos (by norm_num) (by linarith))
      refine h.trans_eq ?_
      ring
    · have h := T 8 0.677 (8 * (2 * 8 + k)) (by norm_num [pf, Finset.prod_range_succ]) (mul_pos (by norm_num) (by linarith))
      refine h.trans_eq ?_
      ring
    · have h := T 9 0.677 (9 * (2 * 9 + k)) (by norm_num [pf, Finset.prod_range_succ]) (mul_pos (by norm_num) (by linarith))
      refine h.trans_eq ?_
      ring
    · have h := T 10 0.677 (10 * (2 * 10 + k)) (by norm_num [pf, Finset.prod_range_succ]) (mul_pos (by norm_num) (by linarith))
      refine h.trans_eq ?_
      ring
  have main : ps_T (1 - n) k ≤ ps_T (1 - n) 0 - z * ((2 - k) * (n * s15_c10 k)) := by
    have := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left c10 (by linarith : (0:ℝ) ≤ 2 - k)) z0
    linarith
  have ez : (1 - n) / (1 - k / 2) = (1 - n) + (1 - n) * z := by
    have : 2 - k ≠ 0 := by linarith
    have : 1 - k / 2 ≠ 0 := by linarith
    rw [hz]; field_simp; ring
  have aG : (1 - n) / Gamma (1 + n) ≤ 1 - 0.42 * n - 1.04 * n ^ 2 := by
    rw [div_eq_mul_one_div]
    refine (mul_le_mul_of_nonneg_left G l0.le).trans ?_
    nlinarith only [n0, n1, mul_nonneg (sq_nonneg n) (sub_nonneg.2 n1)]
  have G48 : 1.048 ≤ 1 / Gamma (1 + n) := by
    refine le_trans ?_ Glo
    have := mul_nonneg (sub_nonneg.2 n0) (sub_nonneg.2 n1)
    nlinarith only [this, n0, n1]
  set C := (2 - k) * s15_c10 k with hC
  have C0 : 0 ≤ C := by
    refine mul_nonneg (by linarith) ?_
    unfold s15_c10
    have p : ∀ a m : ℝ, 0 ≤ a → 0 ≤ m → 0 ≤ a / (m * (2 * m + k)) := fun a m a0 m0 =>
      div_nonneg a0 (mul_nonneg m0 (by linarith))
    repeat' apply add_nonneg
    all_goals exact p _ _ (by norm_num) (by norm_num)
  have nC : 1.048 * (n * C) ≤ n * C / Gamma (1 + n) := by
    have := mul_le_mul_of_nonneg_left G48 (mul_nonneg (show 0 ≤ n by linarith) C0)
    rw [mul_one_div] at this
    linarith
  have eK : Kj (1 - n) k = ((1 - n) / (1 - k / 2) + ps_T (1 - n) k) / Gamma (1 + n) := by
    rw [Kj, show 2 - (1 - n) = 1 + n by ring]; rfl
  have le : Kj (1 - n) k ≤ (1 - n + ps_T (1 - n) 0) / Gamma (1 + n)
      + z * ((1 - n) / Gamma (1 + n) - n * C / Gamma (1 + n)) := by
    rw [eK, ez]
    have e : (1 - n + ps_T (1 - n) 0) / Gamma (1 + n) + z * ((1 - n) / Gamma (1 + n) - n * C / Gamma (1 + n))
        = (1 - n + ps_T (1 - n) 0 + z * (1 - n - n * C)) / Gamma (1 + n) := by ring
    rw [e]
    refine div_le_div_of_nonneg_right ?_ G0.le
    have : z * ((2 - k) * (n * s15_c10 k)) = z * (n * C) := by rw [hC]; ring
    linarith
  refine le.trans (add_le_add K0 ?_)
  rw [mul_comm (1 - E * n)]
  refine mul_le_mul_of_nonneg_left ?_ z0
  have := mul_le_mul_of_nonneg_left hE (by linarith : 0 ≤ n)
  linarith

/-- BLOCK-SERIES (`H = 2.066` in both bands here) -/
lemma s15_Ka_block {n k : ℝ} (n0 : 0.1 ≤ n) (n1 : n ≤ 0.15) (k0 : 0 ≤ k) :
    (k ≤ 0.40 → Kj (1 - n) k ≤ 2.066 + (1 - 1.74 * n) * (k / (2 - k))) ∧
    (k ≤ 0.50 → Kj (1 - n) k ≤ 2.066 + (1 - 1.62 * n) * (k / (2 - k))) ∧
    (k ≤ 0.54 → Kj (1 - n) k ≤ 2.066 + (1 - 1.57 * n) * (k / (2 - k))) ∧
    (k ≤ 0.66 → Kj (1 - n) k ≤ 2.066 + (1 - 1.46 * n) * (k / (2 - k))) := by
  have mono : ∀ K : ℝ, k ≤ K → K < 2 → (2 - K) * s15_c10 K ≤ (2 - k) * s15_c10 k := by
    intro K kK K2
    have t' : ∀ a m : ℝ, 0 ≤ a → 1 ≤ m → a / (m * (2 * m + K)) ≤ a / (m * (2 * m + k)) := fun a m a0 m1 =>
      div_le_div_of_nonneg_left a0 (mul_pos (by linarith) (by linarith))
        (mul_le_mul_of_nonneg_left (by linarith) (by linarith))
    have p : ∀ a m : ℝ, 0 ≤ a → 1 ≤ m → 0 ≤ a / (m * (2 * m + K)) := fun a m a0 m1 =>
      div_nonneg a0 (mul_nonneg (by linarith) (by linarith))
    have c : s15_c10 K ≤ s15_c10 k := by
      unfold s15_c10
      repeat' apply add_le_add
      all_goals exact t' _ _ (by norm_num) (by norm_num)
    have c0 : 0 ≤ s15_c10 K := by
      unfold s15_c10
      repeat' apply add_nonneg
      all_goals exact p _ _ (by norm_num) (by norm_num)
    exact mul_le_mul (by linarith) c c0 (by linarith)
  have h : ∀ D K : ℝ, k ≤ K → K < 2 → D ≤ 0.524 + 1.048 * ((2 - K) * s15_c10 K) →
      Kj (1 - n) k ≤ 2.066 + (1 - D * n) * (k / (2 - k)) := fun D K kK K2 hD =>
    s15_Ka_ten (E := D) n0 n1 k0 (by linarith) (by linarith [mono K kK K2])
  exact ⟨fun c => h _ 0.40 c (by norm_num) (by norm_num [s15_c10]),
    fun c => h _ 0.50 c (by norm_num) (by norm_num [s15_c10]),
    fun c => h _ 0.54 c (by norm_num) (by norm_num [s15_c10]),
    fun c => h _ 0.66 c (by norm_num) (by norm_num [s15_c10])⟩

end Smol1
