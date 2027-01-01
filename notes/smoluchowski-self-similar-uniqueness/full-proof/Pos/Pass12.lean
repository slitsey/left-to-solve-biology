import Pos.Pass11

namespace Smol1
open Real Set

lemma ps_hc1 (l : ℝ) : hc l 1 = (1 - l) * (1 + l / 2) * l := by
  rw [hc_eq, pf_succ, pf_zero]; push_cast; ring

lemma ps_hc_anti {l : ℝ} (l0 : 0 < l) (l1 : l ≤ 1) (i : ℕ) : hc l (i + 1) ≤ hc l 1 := by
  have a : Antitone (fun n => hc l n) := by
    refine antitone_nat_of_succ_le fun n => ?_
    have n0 := Nat.cast_nonneg (α := ℝ) n
    have h1 : 0 ≤ 1 - l := by linarith
    have p := (pf_pos l0 n).le
    rw [hc_eq, hc_eq, pf_succ]
    refine mul_le_mul (mul_le_mul_of_nonneg_left ?_ h1) (mul_le_of_le_one_right p ?_)
      (mul_nonneg p (by positivity)) (mul_nonneg h1 (by positivity))
    · have : l / (((n + 1 : ℕ) : ℝ) + 1) ≤ l / ((n:ℝ) + 1) :=
        div_le_div_of_nonneg_left l0.le (by positivity) (by push_cast; linarith)
      linarith
    · rw [div_le_one (by positivity)]; linarith
  exact a (Nat.le_add_left 1 i)

/-- `Σ h_i(l)/(i+x/2)` -/
noncomputable def ps_T (l x : ℝ) : ℝ := ∑' i : ℕ, hc l (i + 1) / (i + 1 + x / 2)

lemma ps_Tsum {l x : ℝ} (l0 : 0 < l) (l1 : l < 1) (x2 : -2 < x) :
    Summable fun i : ℕ => hc l (i + 1) / (i + 1 + x / 2) := by
  have c : (0:ℝ) < min 1 (1 + x / 2) := lt_min one_pos (by linarith)
  refine Summable.of_nonneg_of_le (fun i => ?_) (fun i => ?_) ((summable_hc_div l0 l1).mul_left (1 / min 1 (1 + x / 2)))
  · have i0 := Nat.cast_nonneg (α := ℝ) i
    exact div_nonneg (hc_nonneg l0 l1.le _) (by linarith)
  · have i0 := Nat.cast_nonneg (α := ℝ) i
    have h : min 1 (1 + x / 2) * ((i:ℝ) + 1) ≤ i + 1 + x / 2 := by
      have a := mul_le_mul_of_nonneg_right (min_le_left (1:ℝ) (1 + x / 2)) i0
      linarith [min_le_right (1:ℝ) (1 + x / 2)]
    rw [div_mul_div_comm, one_mul]
    exact div_le_div_of_nonneg_left (hc_nonneg l0 l1.le _) (mul_pos c (by positivity)) h

lemma ps_T0 {l : ℝ} (l0 : 0 < l) (l1 : l < 1) : ps_T l 0 = 1 + l - l ^ 2 - (1 + l) * (1 - l) ^ 2 * Sl l := by
  have s := ps_Tsum l0 l1 (x := 0) (by norm_num)
  have e : ∑' i : ℕ, hc l (i + 1 + 1) / (((i + 1 : ℕ) : ℝ) + 1 + 0 / 2) = S2 l := by
    refine tsum_congr fun i => ?_
    push_cast; ring_nf
  rw [ps_T, s.tsum_eq_zero_add, e, S2_eq l0 l1, zero_add, ps_hc1]; push_cast; ring

lemma ps_Sl_ge {n : ℝ} (n0 : 0 < n) (n1 : n < 1) : 1.6449 - 1.203 * n ≤ Sl (1 - n) := by
  obtain ⟨z, hz, _, z1⟩ := ps_z3
  have s := Sl_summable (l := 1 - n) (by linarith) (by linarith)
  have h := hasSum_le (fun i : ℕ => ?_) (ps_z2.sub (hz.mul_left n)) s.hasSum
  · have := mul_le_mul_of_nonneg_left z1 n0.le
    have e : Sl (1 - n) = ∑' k : ℕ, 1 / (((k:ℝ) + 1) * (k + 2 - (1 - n))) := rfl
    rw [e]; linarith [ps_pi2.1]
  have i0 := Nat.cast_nonneg (α := ℝ) i
  have e : (i:ℝ) + 2 - (1 - n) = ((i:ℝ) + 1) + n := by ring
  rw [e]
  have k1 : (0:ℝ) < (i:ℝ) + 1 := by positivity
  generalize (i:ℝ) + 1 = k at k1 ⊢
  have e2 : 1 / (k * (k + n)) - (1 / k ^ 2 - n * (1 / k ^ 3)) = n ^ 2 / (k ^ 3 * (k + n)) := by
    have : k + n ≠ 0 := by linarith
    have := k1.ne'
    field_simp; ring
  have : 0 ≤ n ^ 2 / (k ^ 3 * (k + n)) := div_nonneg (sq_nonneg n) (mul_nonneg (pow_nonneg k1.le _) (by linarith))
  linarith

/-- the weight of the first three coefficients -/
noncomputable def ps_c (k : ℝ) : ℝ := 1.21 / (2 + k) + 1 / (2 * (4 + k)) + 0.87 / (3 * (6 + k))

lemma ps_GK0 {n : ℝ} (n0 : 0.06 ≤ n) (n1 : n ≤ 0.15) :
    1 - n + ps_T (1 - n) 0 = 2 - n ^ 2 * (1 + (2 - n) * Sl (1 - n)) ∧
      (1 - n + ps_T (1 - n) 0) / Gamma (1 + n) ≤ 2.066 := by
  have e : 1 - n + ps_T (1 - n) 0 = 2 - n ^ 2 * (1 + (2 - n) * Sl (1 - n)) := by
    rw [ps_T0 (by linarith) (by linarith)]; ring
  refine ⟨e, ?_⟩
  have G := (ps_Ga (by linarith : 0 ≤ n) n1).2
  have G0 : 0 < Gamma (1 + n) := Gamma_pos_of_pos (by linarith)
  have S := ps_Sl_ge (by linarith : 0 < n) (by linarith)
  have le : 1 - n + ps_T (1 - n) 0 ≤ 2 - n ^ 2 * (1 + (2 - n) * (1.64 - 1.23 * n)) := by
    rw [e]
    have := mul_le_mul_of_nonneg_left (show 1.64 - 1.23 * n ≤ Sl (1 - n) by linarith)
      (mul_nonneg (sq_nonneg n) (by linarith : 0 ≤ 2 - n))
    linarith
  have pos : 0 ≤ 2 - n ^ 2 * (1 + (2 - n) * (1.64 - 1.23 * n)) := by
    have a : (2 - n) * (1.64 - 1.23 * n) ≤ 2 * 1.64 :=
      mul_le_mul (by linarith) (by linarith) (by linarith) (by norm_num)
    have b : n ^ 2 ≤ 0.15 ^ 2 := pow_le_pow_left₀ (by linarith) n1 2
    have c := mul_le_mul b (show 1 + (2 - n) * (1.64 - 1.23 * n) ≤ 5 by linarith)
      (add_nonneg zero_le_one (mul_nonneg (by linarith) (by linarith))) (by norm_num)
    linarith
  rw [div_eq_mul_one_div]
  refine (mul_le_mul le G (one_div_nonneg.2 G0.le) pos).trans ?_
  have h1 := mul_nonneg (sub_nonneg.2 n0) (sub_nonneg.2 n1)
  nlinarith only [h1, n0, n1, mul_nonneg h1 (sq_nonneg (n - 0.115)), sq_nonneg (n - 0.115), mul_nonneg h1 h1,
    mul_nonneg (mul_nonneg h1 (by linarith : 0 ≤ n)) (by linarith : 0 ≤ n),
    mul_nonneg (sq_nonneg (n - 0.115)) (by linarith : 0 ≤ n)]

/-- the `K_a` bound of COMMON-TURN and NEXT-SIGN, `n = 1 - a`. -/
theorem ps_Ka {n k E : ℝ} (n0 : 0.06 ≤ n) (n1 : n ≤ 0.15) (k0 : 0 ≤ k) (k1 : k < 2)
    (hE : E ≤ 0.42 + 1.04 * n + (2 - k) * ps_c k) :
    Kj (1 - n) k ≤ 2.066 + (1 - E * n) * (k / (2 - k)) := by
  have l0 : 0 < 1 - n := by linarith
  have l1 : 1 - n < 1 := by linarith
  have G := (ps_Ga (by linarith : 0 ≤ n) n1).2
  have G0 : 0 < Gamma (1 + n) := Gamma_pos_of_pos (by linarith)
  have G1 : Gamma (1 + n) ≤ 1 := Gamma_le_one (by linarith) (by linarith)
  have K0 := (ps_GK0 n0 n1).2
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
  have three := d.sum_le_tsum (Finset.range 3) (fun i _ => by
    rw [dterm]
    have i0 := Nat.cast_nonneg (α := ℝ) i
    refine mul_nonneg z0 (mul_nonneg (by linarith) (div_nonneg (hc_nonneg l0 l1.le _) (mul_nonneg (by linarith) (by linarith))))
    )
  rw [s0.tsum_sub sk] at three
  simp only [dterm, Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.cast_zero, Nat.cast_one,
    Nat.cast_ofNat] at three
  change _ ≤ ps_T (1 - n) 0 - ps_T (1 - n) k at three
  have h2 : hc (1 - n) 2 = n * (1 + (1 - n) / 3) * ((1 - n) * (2 - n) / 2) := by
    rw [hc_eq, pf_succ, pf_succ, pf_zero]; push_cast; ring
  have h3 : hc (1 - n) 3 = n * (1 + (1 - n) / 4) * ((1 - n) * (2 - n) * (3 - n) / 6) := by
    rw [hc_eq, pf_succ, pf_succ, pf_succ, pf_zero]; push_cast; ring
  have b1 : 1.21 * n ≤ hc (1 - n) 1 := by
    rw [ps_hc1]
    have : 1.21 ≤ (1 - n) * (1 + (1 - n) / 2) := by
      have := mul_le_mul (show 0.85 ≤ 1 - n by linarith) (show 1.425 ≤ 1 + (1 - n) / 2 by linarith)
        (by norm_num) l0.le
      linarith
    have := mul_le_mul_of_nonneg_left this (by linarith : 0 ≤ n)
    linarith
  have b2 : n ≤ hc (1 - n) 2 := by
    rw [h2]
    have p : 1.57 ≤ (1 - n) * (2 - n) := by
      have := mul_le_mul (show 0.85 ≤ 1 - n by linarith) (show 1.85 ≤ 2 - n by linarith) (by norm_num) l0.le
      linarith
    have : 1 ≤ (1 + (1 - n) / 3) * ((1 - n) * (2 - n) / 2) := by
      have := mul_le_mul (show 1.28 ≤ 1 + (1 - n) / 3 by linarith) (show 0.785 ≤ (1 - n) * (2 - n) / 2 by linarith)
        (by norm_num) (by linarith)
      linarith
    have := mul_le_mul_of_nonneg_left this (by linarith : 0 ≤ n)
    linarith
  have b3 : 0.87 * n ≤ hc (1 - n) 3 := by
    rw [h3]
    have p : 4.47 ≤ (1 - n) * (2 - n) * (3 - n) := by
      have a := mul_le_mul (show 0.85 ≤ 1 - n by linarith) (show 1.85 ≤ 2 - n by linarith) (by norm_num) l0.le
      have := mul_le_mul a (show 2.85 ≤ 3 - n by linarith) (by norm_num) (mul_nonneg l0.le (by linarith))
      linarith
    have : 0.87 ≤ (1 + (1 - n) / 4) * ((1 - n) * (2 - n) * (3 - n) / 6) := by
      have := mul_le_mul (show 1.21 ≤ 1 + (1 - n) / 4 by linarith)
        (show 0.745 ≤ (1 - n) * (2 - n) * (3 - n) / 6 by linarith) (by norm_num) (by linarith)
      linarith
    have := mul_le_mul_of_nonneg_left this (by linarith : 0 ≤ n)
    linarith
  have c3 : n * ps_c k ≤ hc (1 - n) 1 / (1 * (2 * 1 + k)) + hc (1 - n) 2 / ((1 + 1) * (2 * (1 + 1) + k))
      + hc (1 - n) 3 / ((2 + 1) * (2 * (2 + 1) + k)) := by
    have e : n * ps_c k = 1.21 * n / (1 * (2 * 1 + k)) + n / ((1 + 1) * (2 * (1 + 1) + k))
        + 0.87 * n / ((2 + 1) * (2 * (2 + 1) + k)) := by
      have a : 2 + k ≠ 0 := by linarith
      have b : 4 + k ≠ 0 := by linarith
      have c : 6 + k ≠ 0 := by linarith
      rw [ps_c, show 1 * (2 * 1 + k) = 2 + k by ring, show (1 + 1) * (2 * (1 + 1) + k) = 2 * (4 + k) by ring,
        show (2 + 1) * (2 * (2 + 1) + k) = 3 * (6 + k) by ring]
      ring
    rw [e]
    exact add_le_add (add_le_add (div_le_div_of_nonneg_right b1 (by linarith))
      (div_le_div_of_nonneg_right b2 (by linarith))) (div_le_div_of_nonneg_right b3 (by linarith))
  have main : ps_T (1 - n) k ≤ ps_T (1 - n) 0 - z * ((2 - k) * (n * ps_c k)) := by
    have := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left c3 (by linarith : (0:ℝ) ≤ 2 - k)) z0
    linarith
  have ez : (1 - n) / (1 - k / 2) = (1 - n) + (1 - n) * z := by
    have : 2 - k ≠ 0 := by linarith
    have : 1 - k / 2 ≠ 0 := by linarith
    rw [hz]; field_simp; ring
  have aG : (1 - n) / Gamma (1 + n) ≤ 1 - 0.42 * n - 1.04 * n ^ 2 := by
    rw [div_eq_mul_one_div]
    refine (mul_le_mul_of_nonneg_left G l0.le).trans ?_
    nlinarith only [n0, n1, mul_nonneg (sq_nonneg n) (sub_nonneg.2 n1)]
  set C := (2 - k) * ps_c k with hC
  have C0 : 0 ≤ C := by
    refine mul_nonneg (by linarith) ?_
    unfold ps_c
    exact add_nonneg (add_nonneg (div_nonneg (by norm_num) (by linarith)) (div_nonneg (by norm_num) (by linarith)))
      (div_nonneg (by norm_num) (by linarith))
  have nC : n * C ≤ n * C / Gamma (1 + n) :=
    le_div_self (mul_nonneg (by linarith) C0) G0 G1
  have eK : Kj (1 - n) k = ((1 - n) / (1 - k / 2) + ps_T (1 - n) k) / Gamma (1 + n) := by
    rw [Kj, show 2 - (1 - n) = 1 + n by ring]; rfl
  have le : Kj (1 - n) k ≤ (1 - n + ps_T (1 - n) 0) / Gamma (1 + n)
      + z * ((1 - n) / Gamma (1 + n) - n * C / Gamma (1 + n)) := by
    rw [eK, ez]
    have e : (1 - n + ps_T (1 - n) 0) / Gamma (1 + n) + z * ((1 - n) / Gamma (1 + n) - n * C / Gamma (1 + n))
        = (1 - n + ps_T (1 - n) 0 + z * (1 - n - n * C)) / Gamma (1 + n) := by ring
    rw [e]
    refine div_le_div_of_nonneg_right ?_ G0.le
    have : z * ((2 - k) * (n * ps_c k)) = z * (n * C) := by rw [hC]; ring
    linarith
  refine le.trans (add_le_add K0 ?_)
  rw [mul_comm (1 - E * n)]
  refine mul_le_mul_of_nonneg_left ?_ z0
  have := mul_le_mul_of_nonneg_left hE (by linarith : 0 ≤ n)
  linarith

/-- `(2-k) c(k)` is decreasing. -/
lemma ps_Cmono {k K : ℝ} (k0 : 0 ≤ k) (kK : k ≤ K) (K2 : K < 2) : (2 - K) * ps_c K ≤ (2 - k) * ps_c k := by
  have c : ps_c K ≤ ps_c k :=
    add_le_add (add_le_add (div_le_div_of_nonneg_left (by norm_num) (by linarith) (by linarith))
      (div_le_div_of_nonneg_left (by norm_num) (by linarith) (by linarith)))
      (div_le_div_of_nonneg_left (by norm_num) (by linarith) (by linarith))
  have c0 : 0 ≤ ps_c K :=
    add_nonneg (add_nonneg (div_nonneg (by norm_num) (by linarith)) (div_nonneg (by norm_num) (by linarith)))
      (div_nonneg (by norm_num) (by linarith))
  exact mul_le_mul (by linarith) c c0 (by linarith)

/-- COMMON-TURN (1), `K_a`. -/
theorem ps_Ka_common {n k : ℝ} (n0 : 0.06 ≤ n) (n1 : n ≤ 0.15) (k0 : 0 ≤ k) (k1 : k ≤ 1.05) :
    Kj (1 - n) k ≤ 2.070 + (1 - 0.85 * n) * (k / (2 - k)) ∧
    (k ≤ 0.501 → Kj (1 - n) k ≤ 2.070 + (1 - 1.20 * n) * (k / (2 - k))) := by
  have h : ∀ E K : ℝ, k ≤ K → K < 2 → E ≤ 0.482 + (2 - K) * ps_c K →
      Kj (1 - n) k ≤ 2.070 + (1 - E * n) * (k / (2 - k)) := by
    intro E K kK K2 hE
    have := ps_Ka (E := E) n0 n1 k0 (by linarith) (by linarith [ps_Cmono k0 kK K2])
    linarith
  exact ⟨h _ 1.05 k1 (by norm_num) (by norm_num [ps_c]), fun k5 => h _ 0.501 k5 (by norm_num) (by norm_num [ps_c])⟩

/-- NEXT-SIGN (1). -/
theorem ps_Ka_next {n k : ℝ} (n0 : 0.1 ≤ n) (n1 : n ≤ 0.15) (k0 : 0 ≤ k) :
    (k ≤ 0.40 → Kj (1 - n) k ≤ 2.066 + (1 - 1.55 * n) * (k / (2 - k))) ∧
    (k ≤ 0.50 → Kj (1 - n) k ≤ 2.066 + (1 - 1.45 * n) * (k / (2 - k))) ∧
    (k ≤ 0.66 → Kj (1 - n) k ≤ 2.066 + (1 - 1.30 * n) * (k / (2 - k))) ∧
    (k ≤ 1.05 → Kj (1 - n) k ≤ 2.066 + (1 - 0.80 * n) * (k / (2 - k))) := by
  have h : ∀ E K : ℝ, k ≤ K → K < 2 → E ≤ 0.524 + (2 - K) * ps_c K →
      Kj (1 - n) k ≤ 2.066 + (1 - E * n) * (k / (2 - k)) := fun E K kK K2 hE =>
    ps_Ka (E := E) (by linarith) n1 k0 (by linarith) (by linarith [ps_Cmono k0 kK K2])
  exact ⟨fun c => h _ 0.40 c (by norm_num) (by norm_num [ps_c]), fun c => h _ 0.50 c (by norm_num) (by norm_num [ps_c]),
    fun c => h _ 0.66 c (by norm_num) (by norm_num [ps_c]), fun c => h _ 1.05 c (by norm_num) (by norm_num [ps_c])⟩

/-- negative arguments of `K_a`. -/
theorem ps_Ka_neg {n k : ℝ} (n0 : 0.06 ≤ n) (n1 : n ≤ 0.15) (k0 : -0.12 ≤ k) (k1 : k ≤ 0) :
    Kj (1 - n) k ≤ Kj (1 - n) 0 ∧ Kj (1 - n) 0 ≤ 2.066 := by
  have l0 : 0 < 1 - n := by linarith
  have l1 : 1 - n < 1 := by linarith
  have G0 : 0 < Gamma (1 + n) := Gamma_pos_of_pos (by linarith)
  have eK : ∀ x, Kj (1 - n) x = ((1 - n) / (1 - x / 2) + ps_T (1 - n) x) / Gamma (1 + n) := by
    intro x; rw [Kj, show 2 - (1 - n) = 1 + n by ring]; rfl
  refine ⟨?_, ?_⟩
  swap
  · rw [eK, zero_div, sub_zero, div_one]; exact (ps_GK0 n0 n1).2
  rw [eK, eK, zero_div, sub_zero, div_one]
  refine div_le_div_of_nonneg_right ?_ G0.le
  set y := -(k / 2) with hy
  have y0 : 0 ≤ y := by rw [hy]; linarith
  have y1 : y ≤ 0.06 := by rw [hy]; linarith
  have s0 := ps_Tsum l0 l1 (x := 0) (by norm_num)
  have sk := ps_Tsum l0 l1 (x := k) (by linarith)
  have h := hasSum_le (fun i : ℕ => ?_) (sk.hasSum.sub s0.hasSum) (ps_z2.mul_left (hc (1 - n) 1 * y / 0.94))
  swap
  · have i0 := Nat.cast_nonneg (α := ℝ) i
    have e : (i:ℝ) + 1 + k / 2 = ((i:ℝ) + 1) - y := by rw [hy]; ring
    rw [e, zero_div, add_zero]
    have i1 : (1:ℝ) ≤ (i:ℝ) + 1 := by linarith
    have c := hc_nonneg l0 l1.le (i + 1)
    have ca := ps_hc_anti l0 l1.le i
    generalize (i:ℝ) + 1 = m at i1 ⊢
    have m0 : 0 < m := by linarith
    have my : 0 < m - y := by linarith
    have e2 : hc (1 - n) (i + 1) / (m - y) - hc (1 - n) (i + 1) / m = hc (1 - n) (i + 1) * y / (m * (m - y)) := by
      have := my.ne'; have := m0.ne'
      field_simp; ring
    have e3 : hc (1 - n) 1 * y / 0.94 * (1 / m ^ 2) = hc (1 - n) 1 * y / (0.94 * m ^ 2) := by ring
    rw [e2, e3]
    refine div_le_div₀ (mul_nonneg (c.trans ca) y0) (mul_le_mul_of_nonneg_right ca y0) (by positivity) ?_
    have : 0.94 * m ≤ m - y := by linarith
    have := mul_le_mul_of_nonneg_left this m0.le
    linarith
  change ps_T (1 - n) k - ps_T (1 - n) 0 ≤ _ at h
  have h1 : hc (1 - n) 1 ≤ 0.225 * (1 - n) := by
    rw [ps_hc1, show 1 - (1 - n) = n by ring]
    exact mul_le_mul_of_nonneg_right ((mul_le_mul n1 (show 1 + (1 - n) / 2 ≤ 1.5 by linarith) (by linarith)
      (by norm_num)).trans (by norm_num)) l0.le
  have e1 : (1 - n) / (1 - k / 2) = (1 - n) / (1 + y) := by rw [hy]; ring
  have e2 : (1 - n) / (1 + y) = (1 - n) - (1 - n) * y / (1 + y) := by
    have : 1 + y ≠ 0 := by linarith
    field_simp; ring
  have b : hc (1 - n) 1 * y / 0.94 * (π ^ 2 / 6) ≤ (1 - n) * y / (1 + y) := by
    have a : hc (1 - n) 1 * y / 0.94 * (π ^ 2 / 6) ≤ 0.225 * (1 - n) * y / 0.94 * 1.64495 :=
      mul_le_mul (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right h1 y0) (by norm_num)) ps_pi2.2
        (by positivity) (div_nonneg (mul_nonneg (by linarith) y0) (by norm_num))
    refine a.trans ?_
    rw [le_div_iff₀ (by linarith)]
    have h := mul_le_mul_of_nonneg_left (show 1 + y ≤ 1.06 by linarith) (mul_nonneg l0.le y0)
    have h0 := mul_nonneg l0.le y0
    have h00 := mul_nonneg h0 (by linarith : (0:ℝ) ≤ 1 + y)
    generalize hA : (1 - n) * y = A at h h0 h00 ⊢
    have e : 0.225 * (1 - n) * y / 0.94 * 1.64495 * (1 + y) = (0.225 / 0.94 * 1.64495) * (A * (1 + y)) := by
      rw [← hA]; ring
    rw [e]
    have c : (0.225 / 0.94 * 1.64495 : ℝ) ≤ 0.4 := by norm_num
    have := mul_le_mul_of_nonneg_right c h00
    linarith only [this, h, h0]
  rw [e1, e2]; linarith

/-- `Σ h_i(b)/i + b ≤ 2.664 b`. -/
lemma ps_S_b {b : ℝ} (b0 : 0 < b) (b1 : b ≤ 0.15) :
    b + ps_T b 0 ≤ b * (2.665) ∧ (b ≤ 0.13 → b + ps_T b 0 ≤ b * 2.664) := by
  obtain ⟨z, hz, _, z1⟩ := ps_z3
  have s := Sl_summable (l := b) b0.le (by linarith)
  have h1 := tel_hasSum (a := 1) one_pos
  rw [div_one] at h1
  have z2' := (hasSum_nat_add_iff' 1).2 ps_z2
  have z3' := (hasSum_nat_add_iff' 1).2 hz
  simp only [Finset.sum_range_one, Nat.cast_zero, zero_add, one_pow, div_one] at z2' z3'
  have h2 := h1.sub z2'
  have h3 := h2.sub z3'
  have h := hasSum_le (fun i : ℕ => ?_) ((h1.add (h2.mul_left b)).add (h3.mul_left (b ^ 2))) s.hasSum
  swap
  · have i0 := Nat.cast_nonneg (α := ℝ) i
    have e : (i:ℝ) + 2 - b = ((i:ℝ) + 1 + 1) - b := by ring
    have c : ((i + 1 : ℕ) : ℝ) + 1 = (i:ℝ) + 1 + 1 := by push_cast; ring
    rw [e, c]
    have i1 : (1:ℝ) ≤ (i:ℝ) + 1 := by linarith
    generalize (i:ℝ) + 1 = m at i1 ⊢
    have m0 : 0 < m := by linarith
    have p : 0 < m + 1 := by linarith
    have q : 0 < m + 1 - b := by linarith
    have e2 : 1 / (m * (m + 1 - b)) - (1 / m - 1 / (m + 1) + b * (1 / m - 1 / (m + 1) - 1 / (m + 1) ^ 2)
        + b ^ 2 * (1 / m - 1 / (m + 1) - 1 / (m + 1) ^ 2 - 1 / (m + 1) ^ 3))
        = b ^ 3 / (m * (m + 1) ^ 3 * (m + 1 - b)) := by
      have := m0.ne'; have := p.ne'; have := q.ne'
      field_simp; ring
    have : 0 ≤ b ^ 3 / (m * (m + 1) ^ 3 * (m + 1 - b)) :=
      div_nonneg (pow_nonneg b0.le _) (mul_nonneg (mul_nonneg m0.le (pow_nonneg p.le _)) q.le)
    linarith
  have p2 := ps_pi2
  have S : 1 + 0.355 * b + 0.151 * b ^ 2 ≤ Sl b := by
    have a := mul_le_mul_of_nonneg_left (show 0.355 ≤ 1 - (π ^ 2 / 6 - 1) by linarith [p2.2]) b0.le
    have c := mul_le_mul_of_nonneg_left (show 0.151 ≤ 1 - (π ^ 2 / 6 - 1) - (z - 1) by linarith [p2.2]) (sq_nonneg b)
    have e : Sl b = ∑' k : ℕ, 1 / (((k:ℝ) + 1) * (k + 2 - b)) := rfl
    rw [e]; linarith
  have m := mul_le_mul_of_nonneg_left S (mul_nonneg (by linarith : 0 ≤ 1 + b) (sq_nonneg (1 - b)))
  have le : b + ps_T b 0 ≤ b + (1 + b - b ^ 2 - (1 + b) * (1 - b) ^ 2 * (1 + 0.355 * b + 0.151 * b ^ 2)) := by
    rw [ps_T0 b0 (by linarith)]; linarith
  have b2 := sq_nonneg b
  have b3 := pow_nonneg b0.le 3
  have b4 := pow_nonneg b0.le 4
  have b5 := pow_nonneg b0.le 5
  have l : b + ps_T b 0 ≤ 2.645 * b + 0.204 * b ^ 2 - 0.493 * b ^ 3 := by
    refine le.trans ?_
    have c : b ^ 4 * (0.204 + 0.151 * b) ≤ b ^ 3 * 0.035 := by
      have := mul_le_mul_of_nonneg_left (show b * (0.204 + 0.151 * b) ≤ 0.035 by
        have := mul_le_mul b1 (show 0.204 + 0.151 * b ≤ 0.227 by linarith) (by linarith) (by norm_num)
        linarith) b3
      linarith
    nlinarith only [b2, b3, b4, b5, c]
  constructor
  · refine l.trans ?_
    have : b * (0.204 * b - 0.493 * b ^ 2) ≤ b * 0.02 := by
      refine mul_le_mul_of_nonneg_left ?_ b0.le
      nlinarith only [b1, b0]
    nlinarith only [this, b0]
  · intro b13
    refine l.trans ?_
    have : b * (0.204 * b - 0.493 * b ^ 2) ≤ b * 0.019 := by
      refine mul_le_mul_of_nonneg_left ?_ b0.le
      nlinarith only [b13, b0]
    nlinarith only [this, b0]

/-- split off `h_1` and bound the rest by `1/(2 - d/2)`. -/
lemma ps_T_le1 {b d : ℝ} (b0 : 0 < b) (b1 : b < 1) (d0 : 0 ≤ d) (d1 : d ≤ 1) :
    ps_T b (-d) ≤ hc b 1 / (1 - d / 2) + (ps_T b 0 - hc b 1) / (1 - d / 4) := by
  have s := ps_Tsum b0 b1 (x := -d) (by linarith)
  have s0 := ps_Tsum b0 b1 (x := 0) (by norm_num)
  have a := (hasSum_nat_add_iff' 1).2 s.hasSum
  have c := (hasSum_nat_add_iff' 1).2 s0.hasSum
  simp only [Finset.sum_range_one, Nat.cast_zero, zero_add] at a c
  have h := hasSum_le (fun i : ℕ => ?_) a (c.div_const (1 - d / 4))
  · change ps_T b (-d) - hc b 1 / (1 + -d / 2) ≤ (ps_T b 0 - hc b 1 / (1 + 0 / 2)) / (1 - d / 4) at h
    rw [show 1 + -d / 2 = 1 - d / 2 by ring, show (1:ℝ) + 0 / 2 = 1 by norm_num, div_one] at h
    linarith
  have i0 := Nat.cast_nonneg (α := ℝ) i
  have c0 := hc_nonneg b0 b1.le (i + 1 + 1)
  have m2 : (2:ℝ) ≤ ((i + 1 : ℕ) : ℝ) + 1 := by push_cast; linarith
  generalize ((i + 1 : ℕ) : ℝ) + 1 = m at m2 ⊢
  rw [zero_div, add_zero, div_div]
  refine div_le_div_of_nonneg_left c0 (mul_pos (by linarith) (by linarith)) ?_
  have := mul_le_mul_of_nonneg_right m2 d0
  linarith

/-- COMMON-TURN (1), `K_b(-d) ≤ Λ`. -/
theorem ps_Kb_common {n b : ℝ} (b0 : 0 < b) (bn : b < n) (n1 : n ≤ 0.15) :
    Kj b (-(1 - n - b)) ≤ 3.60 * n - 1.60 * n ^ 2 := by
  have b1 : b ≤ 0.15 := by linarith
  set d := 1 - n - b with hd
  have d7 : 0.7 ≤ d := by rw [hd]; linarith
  have dD : d ≤ 1 - 2 * b := by rw [hd]; linarith
  have d1 : d ≤ 1 := by linarith
  have T := ps_T_le1 b0 (by linarith) (by linarith) d1
  have S := (ps_S_b b0 b1).1
  have h1 : hc b 1 = b * (1 - b / 2 - b ^ 2 / 2) := by rw [ps_hc1]; ring
  have h1lo : 0.85 * b ≤ hc b 1 := by
    rw [h1, mul_comm (0.85:ℝ)]
    refine mul_le_mul_of_nonneg_left ?_ b0.le
    nlinarith only [b0, b1]
  have h1hi : hc b 1 ≤ b * (1 - b / 2) := by
    rw [h1]; exact mul_le_mul_of_nonneg_left (by linarith [sq_nonneg b]) b0.le
  have S2 : ps_T b 0 - hc b 1 ≤ b * (0.70 + b / 2) := by
    have : b * b ^ 2 ≤ b * 0.07 := mul_le_mul_of_nonneg_left (by nlinarith only [b0, b1]) b0.le
    rw [h1]; linarith
  have u : (ps_T b 0 - hc b 1) / (1 - d / 4) ≤ b * (0.70 + b / 2) / (0.75 + b / 2) :=
    div_le_div₀ (by positivity) S2 (by linarith) (by linarith)
  have mono : b / (1 + d / 2) + hc b 1 / (1 - d / 2)
      ≤ b / (1.5 - b) + b * (1 - b / 2) / (0.5 + b) := by
    set D := 1 - 2 * b with hD
    have D1 : D ≤ 1 := by linarith
    have e1 : (1.5:ℝ) - b = 1 + D / 2 := by rw [hD]; ring
    have e2 : (0.5:ℝ) + b = 1 - D / 2 := by rw [hD]; ring
    rw [e1, e2]
    have p1 : 0 < 1 + d / 2 := by linarith
    have p2 : 0 < 1 + D / 2 := by linarith
    have p3 : 0 < 1 - d / 2 := by linarith
    have p4 : 0 < 1 - D / 2 := by linarith
    have step : b / (1 + d / 2) + hc b 1 / (1 - d / 2) ≤ b / (1 + D / 2) + hc b 1 / (1 - D / 2) := by
      have e : b / (1 + D / 2) + hc b 1 / (1 - D / 2) - (b / (1 + d / 2) + hc b 1 / (1 - d / 2))
          = (D - d) / 2 * (hc b 1 / ((1 - d / 2) * (1 - D / 2)) - b / ((1 + d / 2) * (1 + D / 2))) := by
        have E : ∀ h δ p q : ℝ, p ≠ 0 → q ≠ 0 → p + δ ≠ 0 → q - δ ≠ 0 →
            b / (p + δ) + h / (q - δ) - (b / p + h / q) = δ * (h / (q * (q - δ)) - b / (p * (p + δ))) := by
          intro h δ p q a1 a2 a3 a4
          field_simp; ring
        have u : 1 + D / 2 = (1 + d / 2) + (D - d) / 2 := by ring
        have v : 1 - D / 2 = (1 - d / 2) - (D - d) / 2 := by ring
        rw [u, v]
        exact E _ _ _ _ p1.ne' p3.ne' (by rw [← u]; exact p2.ne') (by rw [← v]; exact p4.ne')
      have c : b / ((1 + d / 2) * (1 + D / 2)) ≤ hc b 1 / ((1 - d / 2) * (1 - D / 2)) := by
        rw [div_le_div_iff₀ (mul_pos p1 p2) (mul_pos p3 p4)]
        have q : (1 - d / 2) * (1 - D / 2) ≤ 0.85 * ((1 + d / 2) * (1 + D / 2)) := by
          have x := mul_le_mul (show 1 - d / 2 ≤ 0.65 by linarith) (show 1 - D / 2 ≤ 0.65 by linarith) p4.le (by norm_num)
          have y := mul_le_mul (show 1.35 ≤ 1 + d / 2 by linarith) (show 1.35 ≤ 1 + D / 2 by linarith)
            (by norm_num) p1.le
          linarith
        have := mul_le_mul_of_nonneg_left q b0.le
        have := mul_le_mul_of_nonneg_right h1lo (mul_pos p1 p2).le
        linarith
      have := mul_nonneg (show 0 ≤ (D - d) / 2 by linarith) (sub_nonneg.2 c)
      linarith
    exact step.trans (add_le_add le_rfl (div_le_div_of_nonneg_right h1hi p4.le))
  set F := 1 / (1.5 - b) + (1 - b / 2) / (0.5 + b) + (0.70 + b / 2) / (0.75 + b / 2) with hF
  have num : b / (1 + d / 2) + ps_T b (-d) ≤ b * F := by
    have e : b * F = b / (1.5 - b) + b * (1 - b / 2) / (0.5 + b) + b * (0.70 + b / 2) / (0.75 + b / 2) := by
      rw [hF]; ring
    rw [e]; linarith
  have a1 : (0:ℝ) < 1.5 - b := by linarith
  have a2 : (0:ℝ) < 0.5 + b := by linarith
  have a3 : (0:ℝ) < 0.75 + b / 2 := by linarith
  have F0 : 0 ≤ F := by
    rw [hF]
    exact add_nonneg (add_nonneg (div_nonneg zero_le_one a1.le) (div_nonneg (by linarith) a2.le))
      (div_nonneg (by linarith) a3.le)
  have poly : F * (1 + 0.423 * b) ≤ (3.6 - 1.6 * b) * (1 - 0.0) := by
    have D0 := mul_pos (mul_pos a1 a2) a3
    have e : F = (1 * (0.5 + b) * (0.75 + b / 2) + (1 - b / 2) * (1.5 - b) * (0.75 + b / 2)
        + (0.70 + b / 2) * (1.5 - b) * (0.5 + b)) / ((1.5 - b) * (0.5 + b) * (0.75 + b / 2)) := by
      have := a1.ne'; have := a2.ne'; have := a3.ne'
      rw [hF]; field_simp; try ring
    rw [e, div_mul_eq_mul_div, div_le_iff₀ D0]
    have x := mul_nonneg b0.le (sub_nonneg.2 b1)
    nlinarith only [b0, b1, x, mul_nonneg x b0.le, mul_nonneg (mul_nonneg x b0.le) b0.le, mul_nonneg b0.le b0.le]
  have G := (ps_Gb b0.le b1).2
  have G0 : 0 < Gamma (2 - b) := Gamma_pos_of_pos (by linarith)
  have iG : 1 / Gamma (2 - b) ≤ exp (0.423 * b) := by
    have : 1 / Gamma (2 - b) = exp (-lG (2 - b)) := by rw [lG, exp_neg, exp_log G0, one_div]
    rw [this]; exact exp_le_exp.2 G
  have iG2 : exp (0.423 * b) ≤ 1 / (1 - 0.423 * b) :=
    exp_bound_div_one_sub_of_interval (by positivity) (by linarith)
  have eK : Kj b (-d) = (b / (1 + d / 2) + ps_T b (-d)) * (1 / Gamma (2 - b)) := by
    rw [Kj, show 1 - -d / 2 = 1 + d / 2 by ring, div_eq_mul_one_div]; rfl
  have q : (0:ℝ) < 1 - 0.423 * b := by linarith
  have poly2 : F * (1 / (1 - 0.423 * b)) ≤ 3.6 - 1.6 * b := by
    rw [mul_one_div, div_le_iff₀ q]
    have D0 := mul_pos (mul_pos a1 a2) a3
    have e : F = (1 * (0.5 + b) * (0.75 + b / 2) + (1 - b / 2) * (1.5 - b) * (0.75 + b / 2)
        + (0.70 + b / 2) * (1.5 - b) * (0.5 + b)) / ((1.5 - b) * (0.5 + b) * (0.75 + b / 2)) := by
      have := a1.ne'; have := a2.ne'; have := a3.ne'
      rw [hF]; field_simp; try ring
    rw [e, div_le_iff₀ D0]
    have x := mul_nonneg b0.le (sub_nonneg.2 b1)
    nlinarith only [b0, b1, x, mul_nonneg x b0.le, mul_nonneg (mul_nonneg x b0.le) b0.le, mul_nonneg b0.le b0.le]
  rw [eK]
  refine (mul_le_mul num (iG.trans iG2) (one_div_nonneg.2 G0.le) (mul_nonneg b0.le F0)).trans ?_
  rw [mul_assoc]
  refine (mul_le_mul_of_nonneg_left poly2 b0.le).trans ?_
  nlinarith only [mul_nonneg (sub_nonneg.2 bn.le) (show 0 ≤ 3.6 - 1.6 * (n + b) by linarith)]

/-- the majorant of NEXT-SIGN (2) with `t = c - b`. -/
noncomputable def ps_M2 (c b : ℝ) : ℝ := b / (1 + c - b) + b * (1 - b / 2) / (1 - c + b)
  + 0.26 * b / (1 - (c - b) / 2) + b * (0.404 + b / 2) / (1 - (c - b) / 3)

lemma ps_M2_mono {b B c : ℝ} (b0 : 0 ≤ b) (bB : b ≤ B) (B1 : B ≤ 0.15) (c0 : 0.5 ≤ c) (c1 : c ≤ 0.56) :
    ps_M2 c b * (1 + 0.423 * b) ≤ ps_M2 c B * (1 + 0.423 * B) := by
  have B0 : 0 ≤ B := b0.trans bB
  have frac : ∀ p q : ℝ, 0 < p → 0 ≤ q → b / (p + q * b) ≤ B / (p + q * B) := by
    intro p q p0 q0
    have x := mul_nonneg q0 b0
    have y := mul_nonneg q0 B0
    rw [div_le_div_iff₀ (by linarith) (by linarith)]
    have := mul_le_mul_of_nonneg_right bB p0.le
    linarith
  have t1 : b / (1 + c - b) ≤ B / (1 + c - B) := by
    refine div_le_div₀ B0 bB (by linarith) (by linarith)
  have t2 : b * (1 - b / 2) / (1 - c + b) ≤ B * (1 - B / 2) / (1 - c + B) := by
    rw [div_le_div_iff₀ (by linarith) (by linarith)]
    have h : 0 ≤ (1 - c) - (1 - c) * (B + b) / 2 - B * b / 2 := by
      have x := mul_le_mul_of_nonneg_left (show (B + b) / 2 ≤ 0.15 by linarith) (show 0 ≤ 1 - c by linarith)
      have y := mul_le_mul B1 (bB.trans B1) b0 (by norm_num)
      linarith
    nlinarith only [mul_nonneg (sub_nonneg.2 bB) h]
  have t3 : 0.26 * b / (1 - (c - b) / 2) ≤ 0.26 * B / (1 - (c - B) / 2) := by
    have h := mul_le_mul_of_nonneg_left (frac (1 - c / 2) (1 / 2) (by linarith) (by norm_num)) (by norm_num : (0:ℝ) ≤ 0.26)
    rw [show 1 - (c - b) / 2 = 1 - c / 2 + 1 / 2 * b by ring, show 1 - (c - B) / 2 = 1 - c / 2 + 1 / 2 * B by ring,
      mul_div_assoc, mul_div_assoc]
    exact h
  have t4 : b * (0.404 + b / 2) / (1 - (c - b) / 3) ≤ B * (0.404 + B / 2) / (1 - (c - B) / 3) := by
    have h := mul_le_mul (frac (1 - c / 3) (1 / 3) (by linarith) (by norm_num))
      (show 0.404 + b / 2 ≤ 0.404 + B / 2 by linarith) (by linarith) (div_nonneg B0 (by linarith))
    rw [show 1 - (c - b) / 3 = 1 - c / 3 + 1 / 3 * b by ring, show 1 - (c - B) / 3 = 1 - c / 3 + 1 / 3 * B by ring]
    calc b * (0.404 + b / 2) / (1 - c / 3 + 1 / 3 * b) = b / (1 - c / 3 + 1 / 3 * b) * (0.404 + b / 2) := by ring
      _ ≤ _ := h
      _ = _ := by ring
  have pos : 0 ≤ ps_M2 c B := by
    unfold ps_M2
    refine add_nonneg (add_nonneg (add_nonneg (div_nonneg B0 (by linarith)) ?_) (div_nonneg (by positivity) (by linarith)))
      (div_nonneg (mul_nonneg B0 (by linarith)) (by linarith))
    exact div_nonneg (mul_nonneg B0 (by linarith)) (by linarith)
  exact mul_le_mul (add_le_add (add_le_add (add_le_add t1 t2) t3) t4) (by linarith) (by positivity) pos

lemma ps_exp3 {y : ℝ} (y0 : 0 ≤ y) (y1 : y ≤ 1) : exp y ≤ 1 + y + y ^ 2 / 2 + y ^ 3 * (2 / 9) := by
  have eb := exp_bound' y0 y1 (n := 3) (by norm_num)
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial] at eb
  push_cast at eb
  linarith

lemma ps_iGb {b : ℝ} (b0 : 0 < b) (b1 : b ≤ 0.13) : 1 / Gamma (2 - b) ≤ 1 + 0.423 * b := by
  have G0 : 0 < Gamma (2 - b) := Gamma_pos_of_pos (by linarith)
  have e : 1 / Gamma (2 - b) = exp (-lG (2 - b)) := by rw [lG, exp_neg, exp_log G0, one_div]
  have g := ps_gauss (s := -b) (by linarith) (by linarith)
  have el : lG (2 - b) = lG (1 + -b) + log (1 - b) := by
    rw [show 2 - b = (1 + -b) + 1 by ring, lG_succ (by linarith), ← sub_eq_add_neg]
  have tl := (hasSum_nat_add_iff' 1).2 g
  simp only [Finset.sum_range_one, Nat.cast_zero, zero_add, div_one] at tl
  have g1 : ps_g (-b) = -b - log (1 - b) := by rw [ps_g, ← sub_eq_add_neg]
  have s2 := (hasSum_nat_add_iff' 1).2 ps_z2
  simp only [Finset.sum_range_one, Nat.cast_zero, zero_add, one_pow, div_one] at s2
  have low := hasSum_le (fun i : ℕ => ?_) (s2.mul_left (b ^ 2 / 2)) tl
  swap
  · have i0 := Nat.cast_nonneg (α := ℝ) i
    have m2 : (2:ℝ) ≤ ((i + 1 : ℕ) : ℝ) + 1 := by push_cast; linarith
    generalize ((i + 1 : ℕ) : ℝ) + 1 = m at m2 ⊢
    have y0 : 0 ≤ b / m := div_nonneg b0.le (by linarith)
    have y1 : b / m ≤ b / 2 := div_le_div_of_nonneg_left b0.le (by norm_num) m2
    have h := (ps_g_neg y0 y1 (by linarith)).1
    rw [neg_div]
    refine le_trans ?_ h
    have : b ^ 2 / 2 * (1 / m ^ 2) = (b / m) ^ 2 / 2 := by ring
    have := pow_nonneg y0 3
    linarith
  have gm := ps_gamma
  have p2 := ps_pi2
  have q := mul_le_mul_of_nonneg_left (show 0.6449 ≤ π ^ 2 / 6 - 1 by linarith [p2.1]) (by positivity : 0 ≤ b ^ 2 / 2)
  have gb := mul_le_mul_of_nonneg_right gm.1 b0.le
  have up : -lG (2 - b) ≤ 0.423 * b - 0.3 * b ^ 2 := by
    have := sq_nonneg b
    linarith
  have low0 : 0 ≤ -lG (2 - b) := by
    have := Gamma_le_one (x := 2 - b) (by linarith) (by linarith)
    have := log_nonpos G0.le this
    unfold lG; linarith
  rw [e]
  have y0 : 0 ≤ 0.423 * b - 0.3 * b ^ 2 := low0.trans up
  refine (exp_le_exp.2 up).trans ?_
  have y1 : 0.423 * b - 0.3 * b ^ 2 ≤ 0.423 * b := by linarith [sq_nonneg b]
  have eb := ps_exp3 y0 (by linarith)
  have s2' := pow_le_pow_left₀ y0 y1 2
  have s3 : (0.423 * b - 0.3 * b ^ 2) ^ 3 ≤ (0.423 * b - 0.3 * b ^ 2) ^ 2 * 0.06 := by
    rw [pow_succ _ 2]; exact mul_le_mul_of_nonneg_left (by linarith) (sq_nonneg _)
  have := sq_nonneg b
  linarith

/-- NEXT-SIGN (2): `K_b(v-d) ≤ M` with `d = 1-n-b`, `t = (d-v)/2 ∈ [1/4, c-b]`. -/
lemma ps_Kb_gen {b d v c : ℝ} (b0 : 0 < b) (b1 : b ≤ 0.13) (c0 : 0.5 ≤ c) (c1 : c ≤ 0.56)
    (t0 : 0.25 ≤ (d - v) / 2) (t1 : (d - v) / 2 ≤ c - b) : Kj b (v - d) ≤ ps_M2 c b * (1 + 0.423 * b) := by
  set t := (d - v) / 2 with ht
  have tT : c - b < 0.6 := by linarith
  have x0 : v - d = -(2 * t) := by rw [ht]; ring
  have s := ps_Tsum (l := b) (x := -(2 * t)) b0 (by linarith) (by linarith)
  have s0 := ps_Tsum (l := b) b0 (by linarith) (x := 0) (by norm_num)
  have a := (hasSum_nat_add_iff' 2).2 s.hasSum
  have a' := (hasSum_nat_add_iff' 2).2 s0.hasSum
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.cast_zero, Nat.cast_one] at a a'
  have h := hasSum_le (fun i : ℕ => ?_) a (a'.div_const (1 - t / 3))
  swap
  · have i0 := Nat.cast_nonneg (α := ℝ) i
    have cc := hc_nonneg b0 (by linarith : b ≤ 1) (i + 2 + 1)
    have m3 : (3:ℝ) ≤ ((i + 2 : ℕ) : ℝ) + 1 := by push_cast; linarith
    generalize ((i + 2 : ℕ) : ℝ) + 1 = m at m3 ⊢
    rw [zero_div, add_zero, div_div]
    refine div_le_div_of_nonneg_left cc (mul_pos (by linarith) (by linarith)) ?_
    have := mul_le_mul_of_nonneg_right m3 (by linarith : 0 ≤ t)
    linarith
  change ps_T b (-(2 * t)) - (hc b 1 / (1 + -(2 * t) / 2) + hc b 2 / (1 + 1 + -(2 * t) / 2))
      ≤ (ps_T b 0 - (hc b 1 / (1 + 0 / 2) + hc b 2 / (1 + 1 + 0 / 2))) / (1 - t / 3) at h
  rw [show 1 + -(2 * t) / 2 = 1 - t by ring, show 1 + 1 + -(2 * t) / 2 = 2 * (1 - t / 2) by ring,
    show (1:ℝ) + 0 / 2 = 1 by norm_num, show (1:ℝ) + 1 + 0 / 2 = 2 by norm_num, div_one] at h
  have S := (ps_S_b b0 (by linarith)).2 b1
  have h1 : hc b 1 ≤ b * (1 - b / 2) := by
    rw [ps_hc1, show (1 - b) * (1 + b / 2) * b = b * (1 - b / 2 - b ^ 2 / 2) by ring]
    exact mul_le_mul_of_nonneg_left (by linarith [sq_nonneg b]) b0.le
  have e2 : hc b 2 = (1 - b) * (1 + b / 3) * (b * (b + 1) / 2) := by
    rw [hc_eq, pf_succ, pf_succ, pf_zero]; push_cast; ring
  have c2 := hc_nonneg b0 (by linarith : b ≤ 1) 2
  have h2 : hc b 2 / 2 ≤ 0.26 * b := by
    have : (1 - b) * (1 + b / 3) * (b + 1) ≤ 1.04 := by
      have e : (1 - b) * (1 + b / 3) * (b + 1) = 1 + b / 3 - b ^ 2 - b ^ 3 / 3 := by ring
      have := pow_nonneg b0.le 3
      rw [e]; nlinarith only [this, sq_nonneg (b - 1/6)]
    have := mul_le_mul_of_nonneg_left this b0.le
    rw [e2]; linarith
  have w1 : 0 < 1 - t := by linarith
  have w2 : 0 < 1 - t / 2 := by linarith
  have w3 : 0 < 1 - t / 3 := by linarith
  have w13 : 1 / (1 - t / 3) ≤ 1 / (1 - t) := one_div_le_one_div_of_le w1 (by linarith)
  have w23 : 1 / (1 - t / 3) ≤ 1 / (1 - t / 2) := one_div_le_one_div_of_le w2 (by linarith)
  have sum : b / (1 + t) + ps_T b (-(2 * t)) ≤ b / (1 + t) + b * (1 - b / 2) / (1 - t)
      + 0.26 * b / (1 - t / 2) + b * (0.404 + b / 2) / (1 - t / 3) := by
    have m1 := mul_le_mul_of_nonneg_right h1 (sub_nonneg.2 w13)
    have m2 := mul_le_mul_of_nonneg_right h2 (sub_nonneg.2 w23)
    have m3 := mul_le_mul_of_nonneg_right (show ps_T b 0 ≤ b * 1.664 by linarith)
      (one_div_nonneg.2 w3.le)
    have e : hc b 2 / (2 * (1 - t / 2)) = hc b 2 / 2 * (1 / (1 - t / 2)) := (div_div _ _ _).symm.trans (mul_one_div _ _).symm
    rw [e] at h
    simp only [div_eq_mul_one_div (b * (1 - b / 2)), div_eq_mul_one_div (0.26 * b),
      div_eq_mul_one_div (b * (0.404 + b / 2))]
    rw [div_eq_mul_one_div (hc b 1), div_eq_mul_one_div (ps_T b 0 - _)] at h
    linarith
  have mono : b / (1 + t) + b * (1 - b / 2) / (1 - t) ≤ b / (1 + c - b) + b * (1 - b / 2) / (1 - c + b) := by
    set T := c - b with hT
    have e1 : 1 + c - b = 1 + T := by rw [hT]; ring
    have e2 : 1 - c + b = 1 - T := by rw [hT]; ring
    rw [e1, e2]
    have p1 : 0 < 1 + t := by linarith
    have p2 : 0 < 1 + T := by linarith
    have p4 : 0 < 1 - T := by linarith
    have e : b / (1 + T) + b * (1 - b / 2) / (1 - T) - (b / (1 + t) + b * (1 - b / 2) / (1 - t))
        = (T - t) * b * ((1 - b / 2) / ((1 - t) * (1 - T)) - 1 / ((1 + t) * (1 + T))) := by
      have := p1.ne'; have := p2.ne'; have := w1.ne'; have := p4.ne'
      generalize 1 - b / 2 = g
      field_simp; ring
    have c : 1 / ((1 + t) * (1 + T)) ≤ (1 - b / 2) / ((1 - t) * (1 - T)) := by
      rw [div_le_div_iff₀ (mul_pos p1 p2) (mul_pos w1 p4), one_mul]
      have x := mul_le_mul (show 1 - t ≤ 0.75 by linarith) (show 1 - T ≤ 0.75 by linarith) p4.le (by norm_num)
      have y := mul_le_mul (show 1.25 ≤ 1 + t by linarith) (show 1.25 ≤ 1 + T by linarith) (by norm_num) p1.le
      have z := mul_le_mul (show 0.9 ≤ 1 - b / 2 by linarith) y (by norm_num) (by linarith)
      linarith
    have := mul_nonneg (mul_nonneg (show 0 ≤ T - t by linarith) b0.le) (sub_nonneg.2 c)
    linarith
  have m2 : 0.26 * b / (1 - t / 2) ≤ 0.26 * b / (1 - (c - b) / 2) :=
    div_le_div_of_nonneg_left (by positivity) (by linarith) (by linarith)
  have m3 : b * (0.404 + b / 2) / (1 - t / 3) ≤ b * (0.404 + b / 2) / (1 - (c - b) / 3) :=
    div_le_div_of_nonneg_left (mul_nonneg b0.le (by linarith)) (by linarith) (by linarith)
  have num : b / (1 + t) + ps_T b (-(2 * t)) ≤ ps_M2 c b := by unfold ps_M2; linarith
  have G0 : 0 < Gamma (2 - b) := Gamma_pos_of_pos (by linarith)
  have iG := ps_iGb b0 b1
  have eK : Kj b (v - d) = (b / (1 + t) + ps_T b (-(2 * t))) * (1 / Gamma (2 - b)) := by
    rw [Kj, x0, show 1 - -(2 * t) / 2 = 1 + t by ring, div_eq_mul_one_div]; rfl
  rw [eK]
  have T0 : 0 ≤ ps_T b (-(2 * t)) := tsum_nonneg fun i => by
    have i0 := Nat.cast_nonneg (α := ℝ) i
    exact div_nonneg (hc_nonneg b0 (by linarith) _) (by linarith)
  have n0 : 0 ≤ b / (1 + t) + ps_T b (-(2 * t)) := add_nonneg (div_nonneg b0.le (by linarith)) T0
  exact mul_le_mul num iG (one_div_nonneg.2 G0.le) (n0.trans num)

/-- NEXT-SIGN (2), the table: rows `b ≤ .118, .125, .13`, columns `v ≥ 0` and `v ≥ -.12`. -/
theorem ps_Kb_next {n b v B r0 r1 : ℝ} (b0 : 0 < b) (bn : b < n) (n1 : 0.1 ≤ n) (n2 : n ≤ 0.15)
    (row : (B = 0.118 ∧ r0 = 0.385 ∧ r1 = 0.405) ∨ (B = 0.125 ∧ r0 = 0.406 ∧ r1 = 0.427) ∨
      (B = 0.13 ∧ r0 = 0.422 ∧ r1 = 0.442))
    (bB : b ≤ B) (v2 : v ≤ 0.2) :
    (0 ≤ v → Kj b (v - (1 - n - b)) ≤ r0) ∧ (-0.12 ≤ v → Kj b (v - (1 - n - b)) ≤ r1) := by
  have B1 : B ≤ 0.13 := by rcases row with ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ <;> rw [h] <;> norm_num
  have t0 : 0.25 ≤ (1 - n - b - v) / 2 := by linarith
  have go : ∀ c r : ℝ, 0.5 ≤ c → c ≤ 0.56 → (1 - n - b - v) / 2 ≤ c - b → ps_M2 c B * (1 + 0.423 * B) ≤ r →
      Kj b (v - (1 - n - b)) ≤ r := fun c r c0 c1 t1 h =>
    (ps_Kb_gen b0 (bB.trans B1) c0 c1 t0 t1).trans
      ((ps_M2_mono b0.le bB (by linarith) c0 c1).trans h)
  constructor
  · intro v0
    refine go 0.5 r0 le_rfl (by norm_num) (by linarith) ?_
    rcases row with ⟨h, h', _⟩ | ⟨h, h', _⟩ | ⟨h, h', _⟩ <;> rw [h, h'] <;> norm_num [ps_M2]
  · intro v0
    refine go 0.56 r1 (by norm_num) le_rfl (by linarith) ?_
    rcases row with ⟨h, _, h'⟩ | ⟨h, _, h'⟩ | ⟨h, _, h'⟩ <;> rw [h, h'] <;> norm_num [ps_M2]

/-- COMMON-TURN (1) / NEXT-SIGN: the elementary facts on `A`, `B`, `η`, with `a = 1-n`. -/
theorem ps_AB {n b q P : ℝ} (n0 : 0.06 ≤ n) (n1 : n ≤ 0.15) (b0 : 0 < b) (bn : b < n) (q0 : 0 ≤ q) (P0 : 0 ≤ P) :
    let A := (1 - (1 - n) ^ 2) * q / Gamma (2 - (1 - n)); let B := (1 - b ^ 2) * P / Gamma (2 - b)
    1.97 * n * q ≤ A ∧ A ≤ 2.01 * n * q ∧ (1 - (1 - n) ^ 2) / (1 - n) ≤ 2.177 * n ∧ 0.721 * P ≤ (1 - n - b) * B ∧
      (1 + 0.2 * b) * P ≤ B ∧ (b ≤ 0.13 → (1 + 0.22 * b) * P ≤ B ∧ B ≤ 1.042 * P) := by
  intro A B
  have b1 : b ≤ 0.15 := by linarith
  have G := ps_Ga (by linarith : 0 ≤ n) n1
  have G0 : 0 < Gamma (2 - b) := Gamma_pos_of_pos (by linarith)
  have eA : A = n * q * ((2 - n) * (1 / Gamma (1 + n))) := by
    show (1 - (1 - n) ^ 2) * q / Gamma (2 - (1 - n)) = _
    rw [show 2 - (1 - n) = 1 + n by ring]; ring
  have lo : 1.97 ≤ (2 - n) * (1 / Gamma (1 + n)) := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left G.1 (by linarith : 0 ≤ 2 - n))
    nlinarith only [n0, n1, mul_nonneg (sub_nonneg.2 n0) (sub_nonneg.2 n1), mul_nonneg (sq_nonneg n) (sub_nonneg.2 n1)]
  have hi : (2 - n) * (1 / Gamma (1 + n)) ≤ 2.01 := by
    refine (mul_le_mul_of_nonneg_left G.2 (by linarith : 0 ≤ 2 - n)).trans ?_
    nlinarith only [n0, n1, sq_nonneg (n - 0.08), mul_nonneg (sq_nonneg n) (sub_nonneg.2 n1),
      mul_nonneg (sq_nonneg (n - 0.08)) (by linarith : 0 ≤ n)]
  have nq : 0 ≤ n * q := mul_nonneg (by linarith) q0
  have gb := (ps_Gb b0.le b1).1
  have iG : 1 / Gamma (2 - b) = exp (-lG (2 - b)) := by rw [lG, exp_neg, exp_log G0, one_div]
  have eB : B = P * ((1 - b ^ 2) * (1 / Gamma (2 - b))) := by
    show (1 - b ^ 2) * P / Gamma (2 - b) = _
    ring
  have q1 : 0 ≤ 1 - b ^ 2 := by nlinarith only [b0, b1]
  have y0 : 0 ≤ 0.42 * b - 0.371 * b ^ 2 := by nlinarith only [b0, b1]
  have gl : 1 + (0.42 * b - 0.371 * b ^ 2) ≤ 1 / Gamma (2 - b) := by
    rw [iG, add_comm]; exact (add_one_le_exp _).trans (exp_le_exp.2 gb)
  have low := mul_le_mul_of_nonneg_left gl q1
  have B20 : 1 + 0.2 * b ≤ (1 - b ^ 2) * (1 / Gamma (2 - b)) := by
    refine le_trans ?_ low
    have : 0 ≤ b * (0.22 - 1.371 * b - 0.42 * b ^ 2 + 0.371 * b ^ 3) := by
      refine mul_nonneg b0.le ?_
      have := pow_nonneg b0.le 3
      nlinarith only [this, b0, b1]
    linarith
  refine ⟨?_, ?_, ?_, ?_, ?_, fun b13 => ⟨?_, ?_⟩⟩
  · rw [eA]; have := mul_le_mul_of_nonneg_left lo nq; linarith
  · rw [eA]; have := mul_le_mul_of_nonneg_left hi nq; linarith
  · rw [div_le_iff₀ (by linarith)]
    nlinarith only [mul_nonneg (by linarith : 0 ≤ n) (sub_nonneg.2 n1), n0]
  · rw [eB]
    have c : 0.721 ≤ (1 - n - b) * (1 + 0.2 * b) := by
      have h := mul_nonneg (sub_nonneg.2 bn.le) (show 0 ≤ 1 - 0.2 * (1 - n - b - n) by linarith)
      have h2 := mul_nonneg (sub_nonneg.2 n1) (show 0 ≤ 1.8 + 0.4 * (n - 0.15) - 0.06 + 0.0 by linarith)
      nlinarith only [h, h2, n0, n1, bn, b0]
    have := mul_le_mul_of_nonneg_left B20 (show 0 ≤ 1 - n - b by linarith)
    have := mul_le_mul_of_nonneg_left (c.trans this) P0
    linarith
  · rw [eB, mul_comm]; exact mul_le_mul_of_nonneg_left B20 P0
  · rw [eB, mul_comm]
    refine mul_le_mul_of_nonneg_left (le_trans ?_ low) P0
    have : 0 ≤ b * (0.2 - 1.371 * b - 0.42 * b ^ 2 + 0.371 * b ^ 3) := by
      refine mul_nonneg b0.le ?_
      have := pow_nonneg b0.le 3
      nlinarith only [this, b0, b13]
    linarith
  · rw [eB, mul_comm (1.042:ℝ)]
    refine mul_le_mul_of_nonneg_left ?_ P0
    have gu : 1 / Gamma (2 - b) ≤ exp (0.423 * b) := by rw [iG]; exact exp_le_exp.2 (ps_Gb b0.le b1).2
    refine (mul_le_mul_of_nonneg_left gu q1).trans ?_
    have eb := ps_exp3 (y := 0.423 * b) (by positivity) (by linarith)
    refine (mul_le_mul_of_nonneg_left eb q1).trans ?_
    have b2 := sq_nonneg b
    have b3 := pow_nonneg b0.le 3
    have s3 : b ^ 3 ≤ b ^ 2 * 0.13 := by rw [pow_succ]; exact mul_le_mul_of_nonneg_left b13 b2
    nlinarith only [b0, b13, b2, b3, s3, pow_nonneg b0.le 4, pow_nonneg b0.le 5]

end Smol1
