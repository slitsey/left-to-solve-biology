import Pos.Pass11
import Pos.Pass12
/-! S06, part g: ONE-STRIP §1, the common coefficients. -/
open MeasureTheory Set Filter Topology Real Bio.smoluchowski_self_similar_uniqueness
namespace Smol1
noncomputable section

lemma s06_Ga {a : ℝ} (ha : 0.94 ≤ a) (ha' : a ≤ 0.95) :
    0.968 < Gamma (2 - a) ∧ (1 - a ^ 2) / Gamma (2 - a) ≤ (1 - a) * (2 - (1 - a)) * (1 + 0.578 * (1 - a) - 0.575 * (1 - a) ^ 2) := by
  have n0 : 0.05 ≤ 1 - a := by linarith
  have n1 : 1 - a ≤ 0.06 := by linarith
  have e : 2 - a = 1 + (1 - a) := by ring
  have h := (ps_Ga (n := 1 - a) (by linarith) (by linarith)).2
  rw [← e] at h
  have G0 : 0 < Gamma (2 - a) := Gamma_pos_of_pos (by linarith)
  constructor
  · have u : 1 / Gamma (2 - a) ≤ 1.0327 := by
      refine h.trans ?_
      nlinarith only [n0, n1]
    rw [div_le_iff₀ G0] at u
    linarith
  · have e2 : (1 - a ^ 2) / Gamma (2 - a) = (1 - a) * (2 - (1 - a)) * (1 / Gamma (2 - a)) := by ring
    rw [e2]
    exact mul_le_mul_of_nonneg_left h (mul_nonneg (by linarith) (by linarith))

/-- `ρ A < .12025 q` and `B ≥ P` -/
lemma s06_AB {a b q P : ℝ} (ha : 0.94 ≤ a) (ha' : a ≤ 0.95) (hb : 0 < b) (b1 : b ≤ 0.06) (q0 : 0 < q) (P0 : 0 ≤ P) :
    0 < (1 - a ^ 2) * q / Gamma (2 - a) ∧
    0.06 / (1 - a) * ((1 - a ^ 2) * q / Gamma (2 - a)) ≤ 0.12025 * q ∧
    P ≤ (1 - b ^ 2) * P / Gamma (2 - b) := by
  have n0 : 0.05 ≤ 1 - a := by linarith
  have n1 : 1 - a ≤ 0.06 := by linarith
  obtain ⟨g1, g2⟩ := s06_Ga ha ha'
  have G0 : 0 < Gamma (2 - a) := by linarith
  have a2 : 0 < 1 - a ^ 2 := by nlinarith only [ha, ha']
  refine ⟨div_pos (mul_pos a2 q0) G0, ?_, ?_⟩
  · have e : 0.06 / (1 - a) * ((1 - a ^ 2) * q / Gamma (2 - a))
        = 0.06 / (1 - a) * ((1 - a ^ 2) / Gamma (2 - a)) * q := by ring
    rw [e]
    refine mul_le_mul_of_nonneg_right ?_ q0.le
    have nn : 0 < 1 - a := by linarith
    refine (mul_le_mul_of_nonneg_left g2 (div_nonneg (by norm_num) nn.le)).trans ?_
    have e2 : 0.06 / (1 - a) * ((1 - a) * (2 - (1 - a)) * (1 + 0.578 * (1 - a) - 0.575 * (1 - a) ^ 2))
        = 0.06 * ((2 - (1 - a)) * (1 + 0.578 * (1 - a) - 0.575 * (1 - a) ^ 2)) := by
      field_simp
    rw [e2]
    have h : (2 - (1 - a)) * (1 + 0.578 * (1 - a) - 0.575 * (1 - a) ^ 2) ≤ 2.0040 := by
      set n := 1 - a
      nlinarith only [n0, n1, mul_nonneg (sub_nonneg.2 n0) (sub_nonneg.2 n1), sq_nonneg (n - 0.05)]
    linarith
  · have G1 : 0 < Gamma (2 - b) := Gamma_pos_of_pos (by linarith)
    have h := (ps_Gb (b := b) hb.le (by linarith)).1
    have l : lG (2 - b) ≤ log (1 - b ^ 2) := by
      have b2 : 0 < 1 - b ^ 2 := by nlinarith only [hb, b1]
      have h1 := one_sub_inv_le_log_of_pos b2
      have h2 : -(0.42 * b - 0.371 * b ^ 2) ≤ 1 - (1 - b ^ 2)⁻¹ := by
        have e : 1 - (1 - b ^ 2)⁻¹ = -(b ^ 2 / (1 - b ^ 2)) := by field_simp; ring
        rw [e, neg_le_neg_iff, div_le_iff₀ b2]
        nlinarith only [hb, b1, mul_nonneg hb.le (sub_nonneg.2 b1)]
      linarith
    have G2 : Gamma (2 - b) ≤ 1 - b ^ 2 := by
      have b2 : 0 < 1 - b ^ 2 := by nlinarith only [hb, b1]
      have := exp_le_exp.2 l
      rwa [lG, exp_log G1, exp_log b2] at this
    rw [le_div_iff₀ G1, mul_comm]
    exact mul_le_mul_of_nonneg_right G2 P0

/-- `G_a K_a(k) ≤ 2 - 3.9 n² + c k/(2-k)` with `c = .95 - .069825 (2-k)/(2+k)` -/
lemma s06_Ka {a k : ℝ} (ha : 0.94 ≤ a) (ha' : a ≤ 0.95) (k0 : 0 ≤ k) (k2 : k < 2) :
    Gamma (2 - a) * Kj a k ≤ 2 - 3.9 * (1 - a) ^ 2 + k / (2 - k) * (0.95 - 0.069825 * ((2 - k) / (2 + k))) := by
  have a0 : 0 < a := by linarith
  have a1 : a < 1 := by linarith
  have n0 : 0.05 ≤ 1 - a := by linarith
  have n1 : 1 - a ≤ 0.06 := by linarith
  have G0 : 0 < Gamma (2 - a) := Gamma_pos_of_pos (by linarith)
  have e : Gamma (2 - a) * Kj a k = a / (1 - k / 2) + ps_T a k := by
    unfold Kj ps_T; field_simp
  have s0 := ps_Tsum a0 a1 (x := 0) (by norm_num)
  have sk := ps_Tsum a0 a1 (x := k) (by linarith)
  have K0 : a + ps_T a 0 ≤ 2 - 3.9 * (1 - a) ^ 2 := by
    rw [ps_T0 a0 a1]
    have S := ps_Sl_ge (n := 1 - a) (by linarith) (by linarith)
    rw [show 1 - (1 - a) = a by ring] at S
    have h1 : 3.9 ≤ 1 + (1 + a) * Sl a := by
      have := mul_le_mul_of_nonneg_left S (show (0:ℝ) ≤ 1 + a by linarith)
      nlinarith only [this, n0, n1, ha, ha']
    have h2 := mul_le_mul_of_nonneg_left h1 (sq_nonneg (1 - a))
    linarith only [h2]
  -- the first future term
  have h1 : 0.069825 ≤ hc a 1 := by
    have e : hc a 1 = (1 - a) * (1 + a / 2) * a := by
      unfold hc; rw [Finset.prod_range_one]; push_cast; ring
    rw [e]; nlinarith only [ha, ha', mul_nonneg (sub_nonneg.2 ha) (sub_nonneg.2 ha')]
  have hpos : ∀ i, 0 ≤ hc a (i + 1) := by
    intro i
    unfold hc
    refine mul_nonneg (mul_nonneg (by linarith) (by positivity)) (Finset.prod_nonneg fun j _ => ?_)
    exact div_nonneg (add_nonneg (Nat.cast_nonneg _) a0.le) (by positivity)
  have diff : ps_T a k ≤ ps_T a 0 - hc a 1 * (1 - 1 / (1 + k / 2)) := by
    unfold ps_T
    have s := s0.sub sk
    have le := s.sum_le_tsum (Finset.range 1) (fun i _ => by
      refine sub_nonneg.2 ?_
      refine div_le_div_of_nonneg_left (hpos i) ?_ (by linarith)
      positivity)
    rw [s0.tsum_sub sk] at le
    simp only [Finset.sum_range_one, Nat.cast_zero, zero_add, zero_div, add_zero, div_one] at le
    have e : hc a 1 * (1 - 1 / (1 + k / 2)) = hc a 1 - hc a 1 / (1 + k / 2) := by ring
    simp only [zero_div, add_zero] at le ⊢
    linarith
  have e2 : a / (1 - k / 2) = a + a * (k / (2 - k)) := by
    have : 2 - k ≠ 0 := by linarith
    have : 1 - k / 2 ≠ 0 := by intro h; linarith
    field_simp; ring
  have e3 : hc a 1 * (1 - 1 / (1 + k / 2)) = k / (2 - k) * (hc a 1 * ((2 - k) / (2 + k))) := by
    have : 2 - k ≠ 0 := by linarith
    have : 2 + k ≠ 0 := by linarith
    have : 1 + k / 2 ≠ 0 := by intro h; linarith
    field_simp; ring
  have K : 0 ≤ k / (2 - k) := div_nonneg k0 (by linarith)
  have f : 0 ≤ (2 - k) / (2 + k) := div_nonneg (by linarith) (by linarith)
  have m1 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h1 f) K
  have m2 := mul_le_mul_of_nonneg_right ha' K
  rw [e, e2]
  rw [e3] at diff
  linarith

lemma s06_Kb {a b : ℝ} (ha : 0.94 ≤ a) (ha' : a ≤ 0.95) (hb : 0 < b) (b1 : b ≤ 0.06) (hs : a + b < 1) :
    Kj b (-(a - b)) ≤ 0.21 := by
  have b11 : b < 1 := by linarith
  set d := a - b with hd
  have d0 : 0.88 ≤ d := by linarith
  have d1 : d ≤ 0.95 - b := by linarith
  have G1 : 0 < Gamma (2 - b) := Gamma_pos_of_pos (by linarith)
  have G : 0.974 < Gamma (2 - b) := by
    have h := (ps_Gb (b := b) hb.le (by linarith)).2
    have e : exp (lG (2 - b)) = Gamma (2 - b) := exp_log G1
    have h1 := add_one_le_exp (lG (2 - b))
    rw [e] at h1
    linarith
  have s0 := ps_Tsum hb b11 (x := 0) (by norm_num)
  have sd := ps_Tsum hb b11 (x := -d) (by linarith)
  have S := (ps_S_b hb (by linarith)).1
  have h1 : hc b 1 ≤ b := by
    have e : hc b 1 = (1 - b) * (1 + b / 2) * b := by
      unfold hc; rw [Finset.prod_range_one]; push_cast; ring
    rw [e]
    refine mul_le_of_le_one_left hb.le ?_
    nlinarith only [hb]
  have hpos : ∀ i, 0 ≤ hc b (i + 1) := by
    intro i
    unfold hc
    refine mul_nonneg (mul_nonneg (by linarith) (by positivity)) (Finset.prod_nonneg fun j _ => ?_)
    exact div_nonneg (add_nonneg (Nat.cast_nonneg _) hb.le) (by positivity)
  set x : ℝ := 1 / (1 - d / 2) with hx
  set y : ℝ := 1 / (1 - d / 4) with hy
  have xy : y ≤ x := one_div_le_one_div_of_le (by linarith) (by linarith)
  have y0 : 0 ≤ y := by rw [hy]; exact div_nonneg zero_le_one (by linarith)
  have T : ps_T b (-d) ≤ y * ps_T b 0 + hc b 1 * (x - y) := by
    unfold ps_T
    have s := (s0.mul_left y).sub sd
    have key : ∀ i : ℕ, 1 ≤ i → hc b (i + 1) / (i + 1 + -d / 2) ≤ y * (hc b (i + 1) / (i + 1 + 0 / 2)) := by
      intro i hi
      have i1 : (1:ℝ) ≤ i := by exact_mod_cast hi
      have e : y * (hc b (i + 1) / (i + 1 + 0 / 2)) = hc b (i + 1) / ((i + 1) * (1 - d / 4)) := by
        rw [hy]; simp only [zero_div, add_zero]; field_simp
      rw [e]
      refine div_le_div_of_nonneg_left (hpos i) (mul_pos (by linarith) (by linarith)) ?_
      have := mul_nonneg (show (0:ℝ) ≤ i - 1 by linarith) (show (0:ℝ) ≤ d / 4 by linarith)
      linarith
    have tail : ∑' i : ℕ, hc b (i + 1 + 1) / (((i + 1 : ℕ) : ℝ) + 1 + -d / 2)
        ≤ ∑' i : ℕ, y * (hc b (i + 1 + 1) / (((i + 1 : ℕ) : ℝ) + 1 + 0 / 2)) :=
      Summable.tsum_le_tsum (fun i => key (i + 1) (by omega)) ((summable_nat_add_iff 1).2 sd)
        ((summable_nat_add_iff 1).2 (s0.mul_left y))
    rw [← sd.sum_add_tsum_nat_add 1, ← s0.sum_add_tsum_nat_add 1, mul_add]
    rw [tsum_mul_left] at tail
    simp only [Finset.sum_range_one, Nat.cast_zero, zero_add, zero_div, add_zero] at tail ⊢
    have e1 : hc b 1 / (1 + -d / 2) = hc b 1 * x := by
      rw [hx, neg_div, ← sub_eq_add_neg]; ring
    have e2 : y * (hc b 1 / 1) = hc b 1 * y := by ring
    rw [e1, e2]
    linarith
  have e : Gamma (2 - b) * Kj b (-d) = b / (1 + d / 2) + ps_T b (-d) := by
    have : 1 - -d / 2 = 1 + d / 2 := by ring
    unfold Kj ps_T; rw [this]; field_simp
  have Sb : ps_T b 0 ≤ 1.70 * b := by linarith
  have bound : b / (1 + d / 2) + ps_T b (-d) ≤ 0.204 := by
    have t1 := mul_le_mul_of_nonneg_left Sb y0
    have t2 := mul_le_mul_of_nonneg_right h1 (sub_nonneg.2 xy)
    have A : b / (1 + d / 2) ≤ 0.06 / 1.44 := div_le_div₀ (by norm_num) b1 (by norm_num) (by linarith)
    have B : b * x ≤ 0.06 / 0.555 := by
      rw [hx, mul_one_div, div_le_div_iff₀ (by linarith) (by norm_num)]
      linarith
    have C : b * y ≤ 0.06 / 0.7775 := by
      rw [hy, mul_one_div, div_le_div_iff₀ (by linarith) (by norm_num)]
      linarith
    have : (0.06:ℝ) / 1.44 + 0.06 / 0.555 + 0.70 * (0.06 / 0.7775) ≤ 0.204 := by norm_num
    linarith
  have h := e.trans_le bound
  rw [mul_comm, ← le_div_iff₀ G1] at h
  refine h.trans ?_
  rw [div_le_iff₀ G1]; linarith
end
end Smol1
