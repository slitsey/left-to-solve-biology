import Pos.R8a
import Pos.Region
import Pos.Gam
import Pos.r15_Num
/-! R8: `0.55 ≤ a ≤ 0.60`, `b ≤ 2a - 1` (PAPER.md 2334-2503), with the paired coefficients. -/
open MeasureTheory Set Filter Topology Real Bio.smoluchowski_self_similar_uniqueness
namespace Smol1
noncomputable section

/-! ### gamma -/
lemma r8_lg {y c r : ℝ} (y0 : 0 < y) (n : ℕ) (hc : c = n + r) (r0 : 0 ≤ r) (r1 : r ≤ 1)
    (h : 2.7182818286 ^ n * (∑ i ∈ Finset.range 8, r ^ i / (Nat.factorial i) + r ^ 8 * 9 / (40320 * 8)) ≤ y) :
    c ≤ log y := by
  have := r1_log_le (y := y⁻¹) (inv_pos.2 y0) n hc r0 r1 (by rw [inv_mul_le_iff₀ y0, mul_one]; exact h)
  rw [log_inv] at this; linarith
lemma r8_lg' {y c r : ℝ} (y0 : 0 < y) (n : ℕ) (hc : c = n + r) (r0 : 0 ≤ r)
    (h : y ≤ 2.7182818283 ^ n * (∑ i ∈ Finset.range 8, r ^ i / (Nat.factorial i))) : log y ≤ c := by
  have := r1_log_ge (y := y⁻¹) (inv_pos.2 y0) n hc r0 (by rw [le_inv_mul_iff₀ y0, mul_one]; exact h)
  rw [log_inv] at this; linarith
lemma r8_of_lG {x B c : ℝ} (x0 : 0 < x) (h : lG x - lG (3/2) ≤ c) (hB : 0.8863 * exp c ≤ B) : Gamma x ≤ B := by
  have G := Gamma32
  have p : 0 < Gamma (3/2) := Gamma_pos_of_pos (by norm_num)
  have e : Gamma x = Gamma (3/2) * exp (lG x - lG (3/2)) := by
    unfold lG
    rw [exp_sub, exp_log (Gamma_pos_of_pos x0), exp_log p]; field_simp
  rw [e]
  exact (mul_le_mul G.2 (exp_le_exp.2 h) (exp_pos _).le (by norm_num)).trans hB
lemma r8_G14 : Gamma 1.4 ≤ 0.891 := by
  have h := le_lG_diff (x := 1.4) (d := 0.05) (by norm_num) (by norm_num) 40 (by norm_num)
  have h' := le_lG_diff (x := 1.45) (d := 0.05) (by norm_num) (by norm_num) 40 (by norm_num)
  have l : (3.6985:ℝ) ≤ log 40.4 := r8_lg (r := 0.6985) (by norm_num) 3 (by norm_num) (by norm_num) (by norm_num)
    (by norm_num [Finset.sum_range_succ, Nat.factorial])
  have l' : (3.6999:ℝ) ≤ log 40.45 := r8_lg (r := 0.6999) (by norm_num) 3 (by norm_num) (by norm_num) (by norm_num)
    (by norm_num [Finset.sum_range_succ, Nat.factorial])
  rw [show (1.4:ℝ) + ((40:ℕ):ℝ) - 1 = 40.4 by norm_num, show (1.4:ℝ) + 0.05 = 1.45 by norm_num] at h
  rw [show (1.45:ℝ) + ((40:ℕ):ℝ) - 1 = 40.45 by norm_num, show (1.45:ℝ) + 0.05 = 3/2 by norm_num] at h'
  have s : ∑ i ∈ Finset.range 40, (0.05:ℝ) / (1.4 + (i:ℝ)) ≤ 0.18867 := by norm_num [Finset.sum_range_succ]
  have s' : ∑ i ∈ Finset.range 40, (0.05:ℝ) / (1.45 + (i:ℝ)) ≤ 0.18627 := by norm_num [Finset.sum_range_succ]
  refine r8_of_lG (c := 0.0051) (by norm_num) (by linarith) ?_
  have e := exp_bound' (x := 0.0051) (by norm_num) (by norm_num) (n := 3) (by norm_num)
  refine (mul_le_mul_of_nonneg_left e (by norm_num)).trans ?_
  norm_num [Finset.sum_range_succ, Nat.factorial]
lemma r8_G16 : Gamma 1.6 ≤ 0.90 := by
  have h := lG_diff_le (x := 3/2) (d := 0.1) (by norm_num) (by norm_num) 20
  have l : log ((3/2:ℝ) + ((20:ℕ):ℝ) + 0.1) ≤ 3.0728 := by
    rw [show (3/2:ℝ) + ((20:ℕ):ℝ) + 0.1 = 21.6 by norm_num]
    exact r8_lg' (r := 0.0728) (by norm_num) 3 (by norm_num) (by norm_num)
      (by norm_num [Finset.sum_range_succ, Nat.factorial])
  have s : (0.292:ℝ) ≤ ∑ i ∈ Finset.range 20, 2 * (0.1:ℝ) / (2 * (3/2 + (i:ℝ)) + 0.1) := by
    norm_num [Finset.sum_range_succ]
  rw [show (3/2:ℝ) + 0.1 = 1.6 by norm_num] at h
  refine r8_of_lG (c := 0.0153) (by norm_num) (by linarith) ?_
  have e := exp_bound' (x := 0.0153) (by norm_num) (by norm_num) (n := 3) (by norm_num)
  refine (mul_le_mul_of_nonneg_left e (by norm_num)).trans ?_
  norm_num [Finset.sum_range_succ, Nat.factorial]
lemma r8_Glow {x : ℝ} (h1 : 1.4 ≤ x) (h2 : x ≤ 1.45) : 0.884 ≤ Gamma x := by
  have G := Gamma32
  have x0 : 0 < x := by linarith
  have h := lG_diff_le (x := x) (d := 3/2 - x) x0 (by linarith) 60
  rw [add_sub_cancel] at h
  have l : log (x + ((60:ℕ):ℝ) + (3/2 - x)) ≤ 4.1191 := by
    rw [show x + ((60:ℕ):ℝ) + (3/2 - x) = 61.5 by push_cast; ring]
    exact r8_lg' (r := 0.1191) (by norm_num) 4 (by norm_num) (by norm_num)
      (by norm_num [Finset.sum_range_succ, Nat.factorial])
  have s : (3/2 - x) * 4.095 ≤ ∑ i ∈ Finset.range 60, 2 * (3/2 - x) / (2 * (x + (i:ℝ)) + (3/2 - x)) := by
    have e : (3/2 - x) * ∑ i ∈ Finset.range 60, 1 / (1.475 + (i:ℝ))
        = ∑ i ∈ Finset.range 60, (3/2 - x) / (1.475 + (i:ℝ)) := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by ring
    have c : (4.095:ℝ) ≤ ∑ i ∈ Finset.range 60, 1 / (1.475 + (i:ℝ)) := by norm_num [Finset.sum_range_succ]
    refine (mul_le_mul_of_nonneg_left c (by linarith)).trans (e.le.trans (Finset.sum_le_sum fun i _ => ?_))
    have i0 : (0:ℝ) ≤ i := Nat.cast_nonneg i
    rw [div_le_div_iff₀ (by linarith) (by linarith)]
    nlinarith [mul_nonneg (show 0 ≤ 3/2 - x by linarith) (show 0 ≤ 1.45 - x by linarith)]
  have key : -0.0025 ≤ lG x - lG (3/2) := by
    nlinarith [mul_le_mul_of_nonneg_left l (show (0:ℝ) ≤ 3/2 - x by linarith)]
  have p : 0 < Gamma (3/2) := Gamma_pos_of_pos (by norm_num)
  have e : Gamma x = Gamma (3/2) * exp (lG x - lG (3/2)) := by
    unfold lG
    rw [exp_sub, exp_log (Gamma_pos_of_pos x0), exp_log p]; field_simp
  rw [e]
  have q : 1 + -0.0025 ≤ exp (lG x - lG (3/2)) := by
    have := add_one_le_exp (-0.0025:ℝ)
    have := exp_le_exp.2 key
    linarith
  exact le_trans (by norm_num) (mul_le_mul G.1 q (by norm_num) p.le)
lemma r8_Gcv {x p q P Q : ℝ} (p0 : 0 < p) (pq : p < q) (h1 : p ≤ x) (h2 : x ≤ q) (hp : Gamma p ≤ P) (hq : Gamma q ≤ Q) :
    Gamma x ≤ P + (Q - P) * ((x - p) / (q - p)) := by
  set s := (x - p) / (q - p) with hs
  have d : 0 < q - p := by linarith
  have s0 : 0 ≤ s := div_nonneg (by linarith) d.le
  have s1 : s ≤ 1 := (div_le_one d).2 (by linarith)
  have e : x = (1 - s) * p + s * q := by rw [hs]; field_simp; ring
  have h := convexOn_Gamma.2 (x := p) p0 (y := q) (p0.trans pq) (show (0:ℝ) ≤ 1 - s by linarith) s0 (by ring)
  simp only [smul_eq_mul] at h
  rw [← e] at h
  nlinarith [mul_le_mul_of_nonneg_left hp (show (0:ℝ) ≤ 1 - s by linarith), mul_le_mul_of_nonneg_left hq s0]
lemma r8_Ga {a : ℝ} (h1 : 0.55 ≤ a) (h2 : a ≤ 0.6) : 0.884 ≤ Gamma (2 - a) ∧ Gamma (2 - a) ≤ 0.891 := by
  have G32 : Gamma 1.5 ≤ 0.891 := by
    rw [show (1.5:ℝ) = 3/2 by norm_num]; exact Gamma32.2.trans (by norm_num)
  have u := r8_Gcv (x := 2 - a) (p := 1.4) (q := 1.5) (by norm_num) (by norm_num) (by linarith) (by linarith) r8_G14 G32
  refine ⟨?_, by simpa using u⟩
  rcases le_total (2 - a) 1.45 with h | h
  · exact r8_Glow (by linarith) h
  · exact Gamma_ge h (by linarith)

/-! ### series -/
lemma r8_Sa {a : ℝ} (h1 : 0.55 ≤ a) (h2 : a ≤ 0.6) : S2 a ≤ 1.015 * a ∧
    hc a 2 / 2 / (1 - 0.18 / 2) + (S2 a - hc a 2 / 2) / (1 - 0.18 / 3) ≤ 1.086 * a := by
  have a0 : 0 < a := by linarith
  have a1 : a < 1 := by linarith
  have h := (S2_bounds a0 a1).2
  have p : 0 ≤ (a - 0.55) * (0.6 - a) := mul_nonneg (by linarith) (by linarith)
  have u : S2 a ≤ 1.015 * a := by
    refine h.trans ?_
    have : 1 + a - a ^ 2 - (1 - a) * (1 + a / 2) * a - 1.015 * a ≤ (1 + a) * (1 - a) ^ 2 / (1 - a / 3) := by
      rw [le_div_iff₀ (by linarith)]
      nlinarith [mul_nonneg p a0.le]
    linarith
  refine ⟨u, ?_⟩
  have key : hc a 2 / 2 * (1 / (91/100) - 1 / (47/50)) + (1 + a - a ^ 2 - (1 + a) * (1 - a) ^ 2 / (1 - a / 3)
      - (1 - a) * (1 + a / 2) * a) / (47/50) ≤ 1.086 * a := by
    rw [hc_two]
    have e : 1 - a / 3 ≠ 0 := by linarith
    have e' : 1 + a - a ^ 2 - (1 + a) * (1 - a) ^ 2 / (1 - a / 3) - (1 - a) * (1 + a / 2) * a
        = ((1 + a - a ^ 2 - (1 - a) * (1 + a / 2) * a) * (1 - a / 3) - (1 + a) * (1 - a) ^ 2) / (1 - a / 3) := by
      rw [eq_div_iff e, sub_mul, sub_mul, sub_mul, div_mul_cancel₀ _ e]; ring
    rw [e', div_div]
    have d : 0 < (1 - a / 3) * (47/50) := by linarith
    have : (1 - a) * (1 + a / 3) * (a * (1 + a) / 2) / 2 * (1 / (91/100) - 1 / (47/50))
        + ((1 + a - a ^ 2 - (1 - a) * (1 + a / 2) * a) * (1 - a / 3) - (1 + a) * (1 - a) ^ 2) / ((1 - a / 3) * (47/50))
        ≤ 1.086 * a := by
      rw [← le_sub_iff_add_le', div_le_iff₀ d]
      nlinarith [mul_nonneg p a0.le, mul_nonneg (mul_nonneg p a0.le) a0.le, mul_nonneg (mul_nonneg p a0.le) (sq_nonneg a)]
    linarith
  have e : hc a 2 / 2 / (1 - 0.18 / 2) + (S2 a - hc a 2 / 2) / (1 - 0.18 / 3)
      = hc a 2 / 2 * (1 / (91/100) - 1 / (47/50)) + S2 a / (47/50) := by ring
  have m := div_le_div_of_nonneg_right h (show (0:ℝ) ≤ 47/50 by norm_num)
  rw [e]; linarith
lemma r8_Sb {b : ℝ} (b0 : 0 < b) (h : b ≤ 0.2) : 0.4995 * b ≤ S2 b ∧
    hc b 2 / 2 / (1 - 0.46 / 2) + (S2 b - hc b 2 / 2) / (1 - 0.46 / 3) ≤ 0.982 * b := by
  have b1 : b < 1 := by linarith
  have hh := S2_bounds b0 b1
  have p : 0 ≤ b * (0.2 - b) := mul_nonneg b0.le (by linarith)
  refine ⟨le_trans ?_ hh.1, ?_⟩
  · have : (1 + b) * (1 - b) ^ 2 / (1 - b / 2) ≤ 1 + b - b ^ 2 - (1 - b) * (1 + b / 2) * b - 0.4995 * b := by
      rw [div_le_iff₀ (by linarith)]
      nlinarith [mul_nonneg p b0.le, mul_nonneg (mul_nonneg p b0.le) b0.le]
    linarith
  · have key : hc b 2 / 2 * (1 / (77/100) - 1 / (127/150)) + (1 + b - b ^ 2 - (1 + b) * (1 - b) ^ 2 / (1 - b / 3)
        - (1 - b) * (1 + b / 2) * b) / (127/150) ≤ 0.982 * b := by
      rw [hc_two]
      have e : 1 - b / 3 ≠ 0 := by linarith
      have e' : 1 + b - b ^ 2 - (1 + b) * (1 - b) ^ 2 / (1 - b / 3) - (1 - b) * (1 + b / 2) * b
          = ((1 + b - b ^ 2 - (1 - b) * (1 + b / 2) * b) * (1 - b / 3) - (1 + b) * (1 - b) ^ 2) / (1 - b / 3) := by
        rw [eq_div_iff e, sub_mul, sub_mul, sub_mul, div_mul_cancel₀ _ e]; ring
      rw [e', div_div]
      have d : 0 < (1 - b / 3) * (127/150) := by linarith
      rw [← le_sub_iff_add_le', div_le_iff₀ d]
      nlinarith [mul_nonneg p b0.le, mul_nonneg (mul_nonneg p b0.le) b0.le, mul_nonneg (mul_nonneg p b0.le) (sq_nonneg b)]
    have e : hc b 2 / 2 / (1 - 0.46 / 2) + (S2 b - hc b 2 / 2) / (1 - 0.46 / 3)
        = hc b 2 / 2 * (1 / (77/100) - 1 / (127/150)) + S2 b / (127/150) := by ring
    have m := div_le_div_of_nonneg_right hh.2 (show (0:ℝ) ≤ 127/150 by norm_num)
    rw [e]; linarith

/-! ### the paired losses -/
lemma r8_seg {ξ η θ g g' U U' V V' L L' s0 s1 s : ℝ} (h01 : s0 < s1) (h0 : s0 ≤ s) (h1 : s ≤ s1)
    (p0 : PSD ξ η θ (g + g' * s0) (U + U' * s0) (V + V' * s0) (L + L' * s0))
    (p1 : PSD ξ η θ (g + g' * s1) (U + U' * s1) (V + V' * s1) (L + L' * s1)) :
    PSD ξ η θ (g + g' * s) (U + U' * s) (V + V' * s) (L + L' * s) := by
  have d : 0 < s1 - s0 := by linarith
  have e : ∀ z z' : ℝ, z + z' * s = (1 - (s - s0) / (s1 - s0)) * (z + z' * s0) + (s - s0) / (s1 - s0) * (z + z' * s1) :=
    fun z z' => by field_simp; ring
  exact PSD_seg (t := (s - s0) / (s1 - s0)) (div_nonneg (by linarith) d.le) ((div_le_one d).2 (by linarith)) p0 p1
    (e _ _) (e _ _) (e _ _) (e _ _)

/-- the `a` channel data at `(d, g)` with series constant `H` -/
def r8PA (J H d g : ℝ) : Prop := PSD 0.298 0.403 0.53 g ((1 - d - 0.298 - 0.53) / 2) ((-(J * (1 + d)) - 0.403 + 0.53) / 2)
  (0.486 + 0.395 * d - (1 - J) + (d - g) * (1.74 - H))
lemma r8_segd {J H d g g' d0 d1 : ℝ} (h01 : d0 < d1) (h0 : d0 ≤ d) (h1 : d ≤ d1)
    (p0 : r8PA J H d0 (g + g' * d0)) (p1 : r8PA J H d1 (g + g' * d1)) : r8PA J H d (g + g' * d) := by
  have E : ∀ x : ℝ, r8PA J H x (g + g' * x) = PSD 0.298 0.403 0.53 (g + g' * x)
      ((1 - 0.298 - 0.53) / 2 + (-(1/2)) * x) ((-J - 0.403 + 0.53) / 2 + (-J / 2) * x)
      ((0.486 - (1 - J) - g * (1.74 - H)) + (0.395 + (1 - g') * (1.74 - H)) * x) := fun x => by
    unfold r8PA; congr 1 <;> ring
  rw [E] at p0 p1 ⊢
  exact r8_seg h01 h0 h1 p0 p1
lemma r8_segg {J H d g g0 g1 : ℝ} (h01 : g0 < g1) (h0 : g0 ≤ g) (h1 : g ≤ g1)
    (p0 : r8PA J H d g0) (p1 : r8PA J H d g1) : r8PA J H d g := by
  have E : ∀ x : ℝ, r8PA J H d x = PSD 0.298 0.403 0.53 (0 + 1 * x)
      ((1 - d - 0.298 - 0.53) / 2 + 0 * x) ((-(J * (1 + d)) - 0.403 + 0.53) / 2 + 0 * x)
      ((0.486 + 0.395 * d - (1 - J) + d * (1.74 - H)) + (-(1.74 - H)) * x) := fun x => by
    unfold r8PA; congr 1 <;> ring
  rw [E] at p0 p1 ⊢
  exact r8_seg h01 h0 h1 p0 p1
lemma r8_neg {J d g : ℝ} (hJ : J = 0.52 ∨ J = 0.57375) (d0 : 0.4 ≤ d) (d1 : d ≤ 0.6) (g0 : -0.18 ≤ g) (g1 : g ≤ 0) :
    r8PA J 1.086 d g := by
  refine r8_segg (by norm_num : (-0.18:ℝ) < 0) g0 g1 ?_ ?_
  · have h := r8_segd (J := J) (H := 1.086) (d := d) (g := -0.18) (g' := 0) (by norm_num : (0.4:ℝ) < 0.6) d0 d1
    simp only [zero_mul, add_zero] at h
    apply h <;> rcases hJ with rfl | rfl <;> refine PSD_of_num ?_ ?_ ?_ <;> norm_num
  · have h := r8_segd (J := J) (H := 1.086) (d := d) (g := 0) (g' := 0) (by norm_num : (0.4:ℝ) < 0.6) d0 d1
    simp only [zero_mul, add_zero] at h
    apply h <;> rcases hJ with rfl | rfl <;> refine PSD_of_num ?_ ?_ ?_ <;> norm_num
lemma r8_pos {J d g : ℝ} (hJ : J = 0.52 ∨ J = 0.57375) (d0 : 0.4 ≤ d) (d1 : d ≤ 0.6) (g0 : 0 ≤ g) (g1 : g ≤ d)
    (g2 : g ≤ 0.5) : r8PA J 1.015 d g := by
  have z : r8PA J 1.015 d 0 := by
    have h := r8_segd (J := J) (H := 1.015) (d := d) (g := 0) (g' := 0) (by norm_num : (0.4:ℝ) < 0.6) d0 d1
    simp only [zero_mul, add_zero] at h
    apply h <;> rcases hJ with rfl | rfl <;> refine PSD_of_num ?_ ?_ ?_ <;> norm_num
  rcases le_total d 0.5 with hd | hd
  · refine r8_segg (by linarith : (0:ℝ) < d) g0 g1 z ?_
    have h := r8_segd (J := J) (H := 1.015) (d := d) (g := 0) (g' := 1) (by norm_num : (0.4:ℝ) < 0.5) d0 hd
    simp only [one_mul, zero_add] at h
    apply h <;> rcases hJ with rfl | rfl <;> refine PSD_of_num ?_ ?_ ?_ <;> norm_num
  · refine r8_segg (by norm_num : (0:ℝ) < 0.5) g0 g2 z ?_
    have h := r8_segd (J := J) (H := 1.015) (d := d) (g := 0.5) (g' := 0) (by norm_num : (0.5:ℝ) < 0.6) hd d1
    simp only [zero_mul, add_zero] at h
    apply h <;> rcases hJ with rfl | rfl <;> refine PSD_of_num ?_ ?_ ?_ <;> norm_num
lemma r8_J {J H d g : ℝ} (j0 : 0.52 ≤ J) (j1 : J ≤ 0.57375) (p0 : r8PA 0.52 H d g) (p1 : r8PA 0.57375 H d g) :
    r8PA J H d g := by
  have E : ∀ x : ℝ, r8PA x H d g = PSD 0.298 0.403 0.53 (g + 0 * x)
      ((1 - d - 0.298 - 0.53) / 2 + 0 * x) ((-0.403 + 0.53) / 2 + (-(1 + d) / 2) * x)
      ((0.486 + 0.395 * d - 1 + (d - g) * (1.74 - H)) + 1 * x) := fun x => by
    unfold r8PA; congr 1 <;> ring
  rw [E] at p0 p1 ⊢
  exact r8_seg (by norm_num : (0.52:ℝ) < 0.57375) j0 j1 p0 p1

lemma r8_chanA {a d h : ℝ} (ha : 0.55 ≤ a) (ha' : a ≤ 0.6) (d0 : 0.4 ≤ d) (d1 : d ≤ 0.6)
    (g0 : -0.18 ≤ d + h / 2) (g1 : h ≤ 0) (g2 : d + h / 2 ≤ 0.5) :
    0.01 ≤ 0.298 * (1 - (d + h / 2)) * (0.403 * (1 + (d + h / 2))) - (0.53 * (d + h / 2)) ^ 2 ∧
    1 - a ^ 2 - Kpar a d 0.298 0.403 0.53 h ≤ a * (0.486 + 0.395 * d - 0.87 * h) := by
  have a0 : 0 < a := by linarith
  have a1 : a < 1 := by linarith
  have det : 0.01 ≤ 0.298 * (1 - (d + h / 2)) * (0.403 * (1 + (d + h / 2))) - (0.53 * (d + h / 2)) ^ 2 := by
    have : (d + h / 2) ^ 2 ≤ 0.25 := by
      have := mul_nonneg (show 0 ≤ 0.5 - (d + h / 2) by linarith) (show 0 ≤ 0.5 + (d + h / 2) by linarith)
      nlinarith only [this]
    nlinarith only [this]
  refine ⟨det, ?_⟩
  set J := 1 - (a + a ^ 2) / 2 with hJ
  have eJ : hc a 1 / a = J := hc_one a0.ne'
  have J0 : 0.52 ≤ J := by
    have := pow_le_pow_left₀ a0.le ha' 2
    rw [hJ]; nlinarith only [this, ha']
  have J1 : J ≤ 0.57375 := by
    have := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 0.55) ha 2
    rw [hJ]; nlinarith only [this, ha]
  have S := r8_Sa ha ha'
  have key : ∃ H : ℝ, r8PA J H d (d + h / 2) ∧ H * a * (h / 2) ≤ ∑' i : ℕ, hc a (i + 2) * (h / 2) / (i + 2 + d + h / 2) := by
    have e : (∑' i : ℕ, hc a (i + 2) * (h / 2) / (i + 2 + d + h / 2))
        = ∑' i : ℕ, hc a (i + 2) * (h / 2) / (i + 2 + (d + h / 2)) := tsum_congr fun i => by rw [← add_assoc]
    rw [e]
    rcases le_total (d + h / 2) 0 with hg | hg
    · refine ⟨1.086, r8_J J0 J1 (r8_neg (Or.inl rfl) d0 d1 g0 hg) (r8_neg (Or.inr rfl) d0 d1 g0 hg), ?_⟩
      refine le_trans ?_ (T2_neg (g := 0.18) a0 a1 (by linarith) (by norm_num) (by norm_num) g0)
      exact mul_le_mul_of_nonpos_right S.2 (by linarith)
    · have g3 : d + h / 2 ≤ d := by linarith
      refine ⟨1.015, r8_J J0 J1 (r8_pos (Or.inl rfl) d0 d1 hg g3 g2) (r8_pos (Or.inr rfl) d0 d1 hg g3 g2), ?_⟩
      have t := T2_neg (g := 0) (γ := d + h / 2) a0 a1 (show h / 2 ≤ 0 by linarith) le_rfl (by norm_num) (by linarith)
      have e0 : hc a 2 / 2 / (1 - 0 / 2) + (S2 a - hc a 2 / 2) / (1 - 0 / 3) = S2 a := by ring
      rw [e0] at t
      exact (mul_le_mul_of_nonpos_right S.1 (by linarith)).trans t
  obtain ⟨H, P, T⟩ := key
  have l := loss_le (j := a) (τ := d) (γ := d + h / 2) (ξ := 0.298) (η := 0.403) (θ := 0.53)
    (L := 0.486 + 0.395 * d - (1 - J) + (d - (d + h / 2)) * (1.74 - H)) (by linarith only [det]) (by rw [eJ]; exact P)
  have m := mul_le_mul_of_nonneg_left l a0.le
  unfold Kpar
  rw [eJ]
  nlinarith only [m, T]

/-- the `b` channel data at `g` with series constant `k` and bound `Λ` -/
lemma r8_segb {J k g g0 g1 Λ0 Λ1 Λ : ℝ} (h01 : g0 < g1) (h0 : g0 ≤ g) (h1 : g ≤ g1)
    (eΛ : Λ * (g1 - g0) = (g1 - g) * Λ0 + (g - g0) * Λ1)
    (p0 : PSD 0.71 0.766 0.632 g0 ((1 - 0.71 - 0.632) / 2) ((-J - 0.766 + 0.632) / 2) (Λ0 - (1 - J) + g0 * k))
    (p1 : PSD 0.71 0.766 0.632 g1 ((1 - 0.71 - 0.632) / 2) ((-J - 0.766 + 0.632) / 2) (Λ1 - (1 - J) + g1 * k)) :
    PSD 0.71 0.766 0.632 g ((1 - 0.71 - 0.632) / 2) ((-J - 0.766 + 0.632) / 2) (Λ - (1 - J) + g * k) := by
  have d : 0 < g1 - g0 := by linarith
  have eΛ' : Λ = (1 - (g - g0) / (g1 - g0)) * Λ0 + (g - g0) / (g1 - g0) * Λ1 := by
    field_simp; linear_combination eΛ
  refine PSD_seg (t := (g - g0) / (g1 - g0)) (div_nonneg (by linarith) d.le) ((div_le_one d).2 (by linarith)) p0 p1
    ?_ (by ring) (by ring) ?_
  · field_simp; ring
  · rw [eΛ']; field_simp; ring

lemma r8_JB {J g k Λ : ℝ} (j0 : 0.88 ≤ J) (j1 : J ≤ 1)
    (p0 : PSD 0.71 0.766 0.632 g ((1 - 0.71 - 0.632) / 2) ((-0.88 - 0.766 + 0.632) / 2) (Λ - (1 - 0.88) + g * k))
    (p1 : PSD 0.71 0.766 0.632 g ((1 - 0.71 - 0.632) / 2) ((-1 - 0.766 + 0.632) / 2) (Λ - (1 - 1) + g * k)) :
    PSD 0.71 0.766 0.632 g ((1 - 0.71 - 0.632) / 2) ((-J - 0.766 + 0.632) / 2) (Λ - (1 - J) + g * k) := by
  refine PSD_seg (t := (J - 0.88) / 0.12) (div_nonneg (by linarith) (by norm_num)) ((div_le_one (by norm_num)).2 (by linarith))
    p0 p1 (by ring) (by ring) (by ring) (by ring)

lemma r8_chanB {b h M : ℝ} (b0 : 0 < b) (hb : b ≤ 0.2) (M0 : 0 ≤ M) (M1 : M ≤ 0.32)
    (g0 : -h ≤ 0.6 + M) (g1 : h / 2 ≤ 0.25) :
    0.01 ≤ 0.71 * (1 - (0 + h / 2)) * (0.766 * (1 + (0 + h / 2))) - (0.632 * (0 + h / 2)) ^ 2 ∧
    1 - b ^ 2 - Kpar b 0 0.71 0.766 0.632 h ≤ b * (1.08 + 1.75 * M) := by
  have b1 : b < 1 := by linarith
  have gl : -0.46 ≤ h / 2 := by linarith
  have det : 0.01 ≤ 0.71 * (1 - (0 + h / 2)) * (0.766 * (1 + (0 + h / 2))) - (0.632 * (0 + h / 2)) ^ 2 := by
    have : (h / 2) ^ 2 ≤ 0.22 := by
      have := mul_nonneg (show 0 ≤ 0.46 - h / 2 by linarith) (show 0 ≤ 0.46 + h / 2 by linarith)
      nlinarith only [this]
    rw [zero_add]; nlinarith only [this]
  refine ⟨det, ?_⟩
  set J := 1 - (b + b ^ 2) / 2 with hJ
  have eJ : hc b 1 / b = J := hc_one b0.ne'
  have J0 : 0.88 ≤ J := by
    have := pow_le_pow_left₀ b0.le hb 2
    rw [hJ]; nlinarith only [this, hb]
  have J1 : J ≤ 1 := by rw [hJ]; nlinarith only [sq_nonneg b, b0]
  have S := r8_Sb b0 hb
  have key : ∃ k : ℝ, k * b * (h / 2) ≤ (∑' i : ℕ, hc b (i + 2) * (h / 2) / (i + 2 + 0 + h / 2)) ∧
      ∃ Λ : ℝ, Λ ≤ 1.08 + 1.75 * M ∧
      PSD 0.71 0.766 0.632 (h / 2) ((1 - 0.71 - 0.632) / 2) ((-J - 0.766 + 0.632) / 2) (Λ - (1 - J) + (h / 2) * k) := by
    have e : (∑' i : ℕ, hc b (i + 2) * (h / 2) / (i + 2 + 0 + h / 2))
        = ∑' i : ℕ, hc b (i + 2) * (h / 2) / (i + 2 + h / 2) := tsum_congr fun i => by rw [add_zero]
    rw [e]
    rcases le_total (h / 2) 0 with hg | hg
    · refine ⟨0.982, ?_, ?_⟩
      · have t := T2_neg (g := 0.46) (j := b) (x := h / 2) (γ := h / 2) b0 b1 hg (by norm_num) (by norm_num) gl
        exact le_trans (mul_le_mul_of_nonpos_right S.2 hg) t
      rcases le_total (-0.3) (h / 2) with hh | hh
      · refine ⟨1.08, by linarith, r8_JB J0 J1 ?_ ?_⟩ <;>
          refine r8_segb (by norm_num : (-0.3:ℝ) < 0) hh hg (Λ0 := 1.08) (Λ1 := 1.08) (by ring) ?_ ?_ <;>
          refine PSD_of_num ?_ ?_ ?_ <;> norm_num
      · refine ⟨1.08 + 3.5 * (-0.3 - h / 2), by linarith, r8_JB J0 J1 ?_ ?_⟩ <;>
          refine r8_segb (by norm_num : (-0.46:ℝ) < -0.3) gl hh (Λ0 := 1.64) (Λ1 := 1.08) (by ring) ?_ ?_ <;>
          refine PSD_of_num ?_ ?_ ?_ <;> norm_num
    · refine ⟨0.444, ?_, 1.08, by linarith, r8_JB J0 J1 ?_ ?_⟩
      · have t := T2_pos (j := b) (x := h / 2) (γ := h / 2) (g := 0.25) b0 b1 hg (by norm_num) g1 (by linarith)
        refine le_trans ?_ t
        rw [le_div_iff₀ (by norm_num)]
        have := mul_le_mul_of_nonneg_right (show 0.444 * b * (1 + 0.25 / 2) ≤ S2 b by linarith only [S.1, b0]) hg
        nlinarith only [this]
      all_goals
        refine r8_segb (by norm_num : (0:ℝ) < 0.25) hg g1 (Λ0 := 1.08) (Λ1 := 1.08) (by ring) ?_ ?_ <;>
          refine PSD_of_num ?_ ?_ ?_ <;> norm_num
  obtain ⟨k, T, Λ, L1, P⟩ := key
  have l := loss_le (j := b) (τ := 0) (γ := h / 2) (ξ := 0.71) (η := 0.766) (θ := 0.632)
    (L := Λ - (1 - J) + (h / 2) * k) (by rw [zero_add] at det; linarith only [det]) (by
      rw [eJ, add_zero, mul_one, sub_zero]; exact P)
  have m := mul_le_mul_of_nonneg_left l b0.le
  have n := mul_le_mul_of_nonneg_left L1 b0.le
  unfold Kpar
  rw [eJ, zero_add]
  nlinarith only [m, T, n]

/-! ### the sign -/
lemma r8_qz {a d q t v : ℝ} (a0 : 0 < a) (ha' : a ≤ 0.6) (d0 : 0.4 ≤ d) (d1 : d ≤ 0.6) (q0 : 0 < q) (q5 : q ≤ 1/2)
    (t0 : 0 < t) (t1 : t ≤ 1) (t6 : t ^ 6 = 2 * q) (hv : v = 5 * (d - 0.4)) :
    0 ≤ 0.63 * t ^ 4 * ((1 - 0.2062 * v) * (1 - v + v * t ^ 2)) ∧ 0.63 * t ^ 4 * ((1 - 0.2062 * v) * (1 - v + v * t ^ 2)) ≤ 0.63 ∧ q ^ (d / a) ≤ 0.63 * t ^ 4 * ((1 - 0.2062 * v) * (1 - v + v * t ^ 2)) := by
  have v0 : 0 ≤ v := by linarith
  have v1 : v ≤ 1 := by linarith
  obtain ⟨qz, hqz⟩ : ∃ z, z = 0.63 * t ^ 4 * ((1 - 0.2062 * v) * (1 - v + v * t ^ 2)) := ⟨_, rfl⟩
  rw [← hqz]
  have t2 : t ^ 2 ≤ 1 := pow_le_one₀ t0.le t1
  have u1 : 0 ≤ 1 - 0.2062 * v := by linarith
  have u2 : 0 ≤ 1 - v + v * t ^ 2 := by
    have := mul_nonneg v0 (sq_nonneg t); linarith
  have qz0 : 0 ≤ qz := by
    rw [hqz]; exact mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg t0.le 4)) (mul_nonneg u1 u2)
  have qz1 : qz ≤ 0.63 := by
    have h1 : t ^ 4 ≤ 1 := pow_le_one₀ t0.le t1
    have h2 : (1 - 0.2062 * v) ≤ 1 := by linarith
    have h3 : 1 - v + v * t ^ 2 ≤ 1 := by
      have := mul_le_mul_of_nonneg_left t2 v0; linarith
    have h4 : (1 - 0.2062 * v) * (1 - v + v * t ^ 2) ≤ 1 := mul_le_one₀ h2 u2 h3
    have h5 := mul_le_mul h1 h4 (mul_nonneg u1 u2) zero_le_one
    rw [hqz]; nlinarith only [h5]
  have qpow : q ^ (d / a) ≤ qz := by
    have h1 : q ^ (d / a) ≤ q ^ (d / 0.6) :=
      rpow_le_rpow_of_exponent_ge q0 (by linarith) (div_le_div_of_nonneg_left (by linarith) a0 ha')
    have e : d / 0.6 = 2/3 + v/3 := by rw [hv]; ring
    have h2 : q ^ (d / 0.6) = ((1:ℝ)/2) ^ ((2:ℝ)/3) * ((1:ℝ)/2) ^ (v/3) * t ^ 4 * (t ^ 2) ^ v := by
      have eq' : q = (1/2) * t ^ (6:ℝ) := by
        rw [show (6:ℝ) = ((6:ℕ):ℝ) by norm_num, rpow_natCast, t6]; ring
      rw [e]
      conv_lhs => rw [eq']
      rw [mul_rpow (by norm_num) (rpow_nonneg t0.le _), ← rpow_mul t0.le,
        show (6:ℝ) * (2/3 + v/3) = ((4:ℕ):ℝ) + ((2:ℕ):ℝ) * v by push_cast; ring,
        rpow_add t0, rpow_natCast, rpow_mul t0.le, rpow_natCast, rpow_add (by norm_num : (0:ℝ) < 1/2)]
      ring
    have c1 : ((1:ℝ)/2) ^ ((2:ℝ)/3) ≤ 0.63 := by
      have h := r1_root (x := 1/4) (v := 0.63) (p := (1:ℝ)/3) (by norm_num) (by norm_num) 3 1 (by norm_num) (by norm_num)
        (by norm_num)
      rw [show ((1:ℝ)/2) ^ ((2:ℝ)/3) = ((1:ℝ)/4) ^ ((1:ℝ)/3) by
        rw [show (1:ℝ)/4 = (1/2) ^ ((2:ℕ):ℝ) by norm_num, ← rpow_mul (by norm_num)]; norm_num]
      exact h
    have c2 : ((1:ℝ)/2) ^ (v/3) ≤ 1 - 0.2062 * v := by
      have h := r1_root (x := 1/2) (v := 0.7938) (p := (1:ℝ)/3) (by norm_num) (by norm_num) 3 1 (by norm_num) (by norm_num)
        (by norm_num)
      rw [show v/3 = (1:ℝ)/3 * v by ring, rpow_mul (by norm_num)]
      refine (rpow_le_rpow (rpow_nonneg (by norm_num) _) h v0).trans ?_
      have := rpow_one_add_le_one_add_mul_self (s := -0.2062) (by norm_num) v0 v1
      have e1 : (0.7938:ℝ) ^ v ≤ (1 + -0.2062) ^ v := rpow_le_rpow (by norm_num) (by norm_num) v0
      linarith
    have c3 : (t ^ 2) ^ v ≤ 1 - v + v * t ^ 2 := by
      have := rpow_one_add_le_one_add_mul_self (s := t ^ 2 - 1) (by nlinarith only [sq_nonneg t]) v0 v1
      rw [add_sub_cancel] at this
      linarith
    refine h1.trans (h2.le.trans ?_)
    have m1 := mul_le_mul c1 c2 (rpow_nonneg (by norm_num) _) (by norm_num)
    have m2 := mul_le_mul_of_nonneg_right m1 (pow_nonneg t0.le 4)
    have m3 := mul_le_mul m2 c3 (rpow_nonneg (sq_nonneg t) _)
      (mul_nonneg (mul_nonneg (by norm_num) u1) (pow_nonneg t0.le 4))
    exact m3.trans (le_of_eq (by rw [hqz]; ring))
  exact ⟨qz0, qz1, qpow⟩

set_option maxHeartbeats 400000 in
lemma r8_const {a b d q t v qz Ga Gb M : ℝ} (ha : 0.55 ≤ a) (ha' : a ≤ 0.6) (b0 : 0 < b) (hb : b ≤ 2 * a - 1)
    (ed : d = a - b) (d0 : 0.4 ≤ d) (q0 : 0 < q) (q5 : q ≤ 1/2) (t0 : 0 < t) (t1 : t ≤ 1) (eq : q = 0.5 * t ^ 6)
    (v0 : 0 ≤ v) (v1 : v ≤ 1) (G1 : 0.884 ≤ Ga) (G2 : Ga ≤ 0.891) (H1 : 0.87 ≤ Gb) (H2 : Gb ≤ exp (-(0.24 * b)))
    (M0 : 0 ≤ M) (M1 : M ≤ 0.32) (qz0 : 0 ≤ qz) (qz1 : qz ≤ 0.63) (qpow : q ^ (d / a) ≤ qz)
    (hqz : qz = 0.63 * t ^ 4 * ((1 - 0.2062 * v) * (1 - v + v * t ^ 2))) :
    1.473 * (1 - 1.08 * (0.6 - d) - (0.6 - d) ^ 2) * (1 + 0.24 * (0.6 - d)) - (2.2034 - 1.55 * q) * qz - 2.02 * (0.6 - a) * qz ≤ ((1 - b ^ 2 - 1.08 * b) * Ga / (Gb * a) - ((1 + a) / (2 * a) + 0.87 - 0.87 * ((1 + a) * q / Ga)) * q ^ (d / a)) ∧
    0 ≤ ((1 - b ^ 2 - 1.08 * b) * Ga / (Gb * a) - ((1 + a) / (2 * a) + 0.87 - 0.87 * ((1 + a) * q / Ga)) * q ^ (d / a)) - (1.75 * b * Ga / (Gb * a)) * M ∧ 0 ≤ (1.75 * b * Ga / (Gb * a)) ∧ (1.75 * b * Ga / (Gb * a)) ≤ 0.6 ∧ 0 ≤ (1 + a) / (2 * a) + 0.87 - 0.87 * ((1 + a) * q / Ga) := by
  have a0 : 0 < a := by linarith
  have d1 : d ≤ 0.6 := by linarith
  have Ga0 : 0 < Ga := by linarith
  have Gb0 : 0 < Gb := by linarith
  have b2 : b ≤ 0.2 := by linarith
  have t2 : t ^ 2 ≤ 1 := pow_le_one₀ t0.le t1
  have u2 : 0 ≤ 1 - v + v * t ^ 2 := by
    have := mul_nonneg v0 (sq_nonneg t); linarith
  obtain ⟨k, hk⟩ : ∃ z, z = (1 + a) / (2 * a) := ⟨_, rfl⟩
  obtain ⟨X, hX⟩ : ∃ z, z = (1 + a) * q / Ga := ⟨_, rfl⟩
  obtain ⟨B, hB⟩ : ∃ z, z = (1 - b ^ 2 - 1.08 * b) * Ga / (Gb * a) := ⟨_, rfl⟩
  obtain ⟨C, hC⟩ : ∃ z, z = 1.75 * b * Ga / (Gb * a) := ⟨_, rfl⟩
  have k0 : 0 < k := by rw [hk]; exact div_pos (show (0:ℝ) < 1 + a by linarith) (show (0:ℝ) < 2 * a by linarith)
  have X1 : X ≤ 1 := by
    rw [hX, div_le_one Ga0]
    nlinarith only [mul_le_mul (show 1 + a ≤ 1.6 by linarith) q5 q0.le (by norm_num), G1]
  have XL : 1.55 * q - (0.6 - a) * q ≤ 0.87 * X := by
    rw [hX, ← mul_div_assoc, le_div_iff₀ Ga0]
    have h1 := mul_le_mul_of_nonneg_left G2 (show 0 ≤ (1.55 - (0.6 - a)) * q from mul_nonneg (by linarith) q0.le)
    have h2 : (1.55 - (0.6 - a)) * 0.891 ≤ 0.87 * (1 + a) := by linarith
    nlinarith only [h1, mul_le_mul_of_nonneg_right h2 q0.le]
  obtain ⟨L, hL⟩ : ∃ z, z = B - (k + 0.87 - 0.87 * X) * q ^ (d / a) := ⟨_, rfl⟩
  obtain ⟨b6, hb6⟩ : ∃ z, z = 0.6 - d := ⟨_, rfl⟩
  obtain ⟨L6, hL6⟩ : ∃ z, z = 1.473 * (1 - 1.08 * b6 - b6 ^ 2) * (1 + 0.24 * b6) - (2.2034 - 1.55 * q) * qz := ⟨_, rfl⟩
  have bb : b ≤ b6 := by rw [hb6, ed]; linarith
  have b62 : b6 ≤ 0.2 := by linarith
  have nb6 : 0 ≤ 1 - 1.08 * b6 - b6 ^ 2 := by
    nlinarith only [b62, mul_le_mul b62 b62 (show 0 ≤ b6 by linarith) (by norm_num : (0:ℝ) ≤ 0.2)]
  have B6 : 1.473 * (1 - 1.08 * b6 - b6 ^ 2) * (1 + 0.24 * b6) ≤ B := by
    have mono : (1 - 1.08 * b6 - b6 ^ 2) * (1 + 0.24 * b6) ≤ (1 - b ^ 2 - 1.08 * b) * (1 + 0.24 * b) := by
      have h0 : 0 ≤ (b6 - b) * (0.84 + (1.2592 * (b6 + b)) + 0.24 * (b6 ^ 2 + b6 * b + b ^ 2)) :=
        mul_nonneg (by linarith) (by
          have := mul_nonneg (show 0 ≤ b6 by linarith) b0.le
          nlinarith only [this, bb, b0, sq_nonneg b, sq_nonneg b6])
      nlinarith only [h0]
    have nb : 0 ≤ 1 - b ^ 2 - 1.08 * b := by
      nlinarith only [b2, mul_le_mul b2 b2 b0.le (by norm_num : (0:ℝ) ≤ 0.2)]
    have G : 1.473 * (1 + 0.24 * b) ≤ Ga / (Gb * a) := by
      rw [le_div_iff₀ (mul_pos Gb0 a0)]
      have e1 : Gb * (1 + 0.24 * b) ≤ 1 := by
        have h1 := add_one_le_exp (0.24 * b)
        have h2 := mul_le_mul H2 h1 (by linarith) (exp_pos _).le
        rw [← exp_add, neg_add_cancel, exp_zero] at h2
        linarith only [h2]
      have h3 := mul_le_mul e1 ha' a0.le zero_le_one
      nlinarith only [h3, G1]
    have := mul_le_mul_of_nonneg_left G nb
    rw [hB, mul_div_assoc]
    nlinarith only [this, mono]
  have loss : L6 - 2.02 * (0.6 - a) * qz ≤ L := by
    have k1 : k + 0.87 - 0.87 * X ≤ 2.2034 - 1.55 * q + 2.02 * (0.6 - a) := by
      have h1 : k ≤ 1.33334 + 1.52 * (0.6 - a) := by
        rw [hk, div_le_iff₀ (by linarith)]
        nlinarith only [mul_nonneg (show 0 ≤ 0.6 - a by linarith) (show 0 ≤ a - 0.55 by linarith), ha, ha']
      have h2 := mul_le_mul_of_nonneg_left q5 (show 0 ≤ 0.6 - a by linarith)
      linarith only [h1, h2, XL, ha']
    have k2 : 0 ≤ k + 0.87 - 0.87 * X := by linarith
    have := mul_le_mul k1 qpow (rpow_nonneg q0.le _) (k2.trans k1)
    have e : (2.2034 - 1.55 * q + 2.02 * (0.6 - a)) * qz = (2.2034 - 1.55 * q) * qz + 2.02 * (0.6 - a) * qz := by ring
    rw [hL, hL6]; linarith only [this, e, B6]
  have C0 : 0 ≤ C := by rw [hC]; exact div_nonneg (mul_nonneg (show (0:ℝ) ≤ 1.75 * b by linarith) Ga0.le) (mul_pos Gb0 a0).le
  have C1 : C ≤ 3.3 * b := by
    rw [hC, div_le_iff₀ (mul_pos Gb0 a0)]
    have h1 := mul_le_mul H1 ha (by norm_num : (0:ℝ) ≤ 0.55) Gb0.le
    nlinarith only [mul_le_mul_of_nonneg_left G2 b0.le, mul_le_mul_of_nonneg_left h1 b0.le, b0]
  have C2 : C ≤ 0.6 := by
    rw [hC, div_le_iff₀ (mul_pos Gb0 a0)]
    have h1 : b ≤ a / 3 := by linarith
    have h2 := mul_le_mul h1 G2 Ga0.le (by linarith)
    have h3 := mul_le_mul_of_nonneg_right H1 a0.le
    nlinarith only [h2, h3, a0]
  have L60 : 0.24 ≤ L6 := by
    have h1 : 1.473 * (1 - 1.08 * 0.2 - 0.2 ^ 2) * (1 + 0.24 * 0.2) ≤
        1.473 * (1 - 1.08 * b6 - b6 ^ 2) * (1 + 0.24 * b6) := by
      have h0 : 0 ≤ (0.2 - b6) * (0.84 + (1.2592 * (0.2 + b6)) + 0.24 * (0.2 ^ 2 + 0.2 * b6 + b6 ^ 2)) :=
        mul_nonneg (by linarith) (by
          have : 0 ≤ b6 := by linarith
          nlinarith only [this, sq_nonneg b6])
      nlinarith only [h0]
    have h2 : (2.2034 - 1.55 * q) * qz ≤ (2.2034 - 1.55 * q) * (0.63 * t ^ 4) := by
      refine mul_le_mul_of_nonneg_left ?_ (by linarith)
      have h3 : 1 - v + v * t ^ 2 ≤ 1 := by
        have := mul_le_mul_of_nonneg_left t2 v0; linarith
      have h4 : (1 - 0.2062 * v) * (1 - v + v * t ^ 2) ≤ 1 := mul_le_one₀ (by linarith) u2 h3
      rw [hqz]
      exact mul_le_of_le_one_right (mul_nonneg (by norm_num) (pow_nonneg t0.le 4)) h4
    have h5 : (2.2034 - 1.55 * q) * (0.63 * t ^ 4) ≤ 0.9 := by
      obtain ⟨u, hu⟩ : ∃ u, u = t ^ 2 := ⟨_, rfl⟩
      have u0 : 0 ≤ u := by rw [hu]; exact sq_nonneg t
      have u1' : u ≤ 1 := by rw [hu]; exact t2
      have p2 : u ^ 2 ≤ u := by
        have := mul_le_mul_of_nonneg_left u1' u0; rwa [mul_one, ← sq] at this
      have p3 : u ^ 3 ≤ u := (pow_le_pow_of_le_one u0 u1' (by norm_num : 2 ≤ 3)).trans p2
      have p4 : u ^ 4 ≤ u := (pow_le_pow_of_le_one u0 u1' (by norm_num : 2 ≤ 4)).trans p2
      have s4 : 0 ≤ (1 - u) * (1.4284 + 1.4284 * u - 0.775 * u ^ 2 - 0.775 * u ^ 3 - 0.775 * u ^ 4) :=
        mul_nonneg (by linarith only [u1']) (by linarith only [p2, p3, p4, u0, u1'])
      have e : (2.2034 - 1.55 * q) * (0.63 * t ^ 4) = 0.63 * (2.2034 * u ^ 2 - 0.775 * u ^ 5) := by
        rw [eq, hu]; ring
      rw [e]; nlinarith only [s4]
    rw [hL6]; nlinarith only [h1, h2, h5]
  have LC : 0 ≤ L - C * M := by
    have h1 : C * M ≤ C * 0.32 := mul_le_mul_of_nonneg_left M1 C0
    have h2 : 2.02 * (0.6 - a) * qz ≤ 2.02 * (0.6 - a) * 0.63 := mul_le_mul_of_nonneg_left qz1 (by linarith)
    have h3 : 0.6 - a ≤ (0.2 - b) / 2 := by linarith
    linarith only [h1, h2, h3, C1, loss, L60, b2]
  have k3 : 0 ≤ k + 0.87 - 0.87 * X := by linarith only [k0, X1]
  rw [hL, hB, hk, hX] at loss LC
  rw [hL6, hb6] at loss
  rw [hC] at LC C0 C2
  rw [hk, hX] at k3
  exact ⟨loss, LC, C0, C2, k3⟩

set_option maxHeartbeats 400000 in
lemma r8_scalar {a b d q M w τ Ga Gb : ℝ} (ha : 0.55 ≤ a) (ha' : a ≤ 0.6) (b0 : 0 < b) (hb : b ≤ 2 * a - 1)
    (ed : d = a - b) (d0 : 0.4 ≤ d) (q0 : 0 < q) (q5 : q ≤ 1/2) (w0 : 0 ≤ w)
    (G1 : 0.884 ≤ Ga) (G2 : Ga ≤ 0.891) (H1 : 0.87 ≤ Gb) (H2 : Gb ≤ exp (-(0.24 * b)))
    (M0 : 0 ≤ M) (M1 : M ≤ 0.32) (MW : 0.48 * (d - (1 - a ^ 2) / 0.884 * q) ^ 2 ≤ M)
    (Md : 0 ≤ d - (1 - a ^ 2) / 0.884 * q)
    (tau : ∀ t : ℝ, 0 ≤ t → t ^ 6 = 2 * q → (0.545 - 0.115 * (5 * (d - 0.4))) * t ^ 9 ≤ τ)
    (wq : w ≤ τ * q ^ (d / a)) :
    0 < M * Ga / (a * q) + (1 + a) / (2 * a) * (1 - a - w)
      - (0.486 + 0.395 * d - 0.87 * (-d - M + (1 - a) - w * (1 - (1 + a) * q / Ga)))
      + (1 - b ^ 2 - b * (1.08 + 1.75 * M)) * Ga / (Gb * a) * τ := by
  have a0 : 0 < a := by linarith
  have d1 : d ≤ 0.6 := by linarith
  have Ga0 : 0 < Ga := by linarith
  have Gb0 : 0 < Gb := by linarith
  have b2 : b ≤ 0.2 := by linarith
  obtain ⟨t, ht⟩ : ∃ z, z = (2 * q) ^ ((1:ℝ)/6) := ⟨_, rfl⟩
  have t0 : 0 < t := by rw [ht]; exact rpow_pos_of_pos (show (0:ℝ) < 2 * q by linarith) _
  have t6 : t ^ 6 = 2 * q := by
    rw [ht, ← rpow_natCast, ← rpow_mul (show (0:ℝ) ≤ 2 * q by linarith)]; norm_num
  have t1 : t ≤ 1 := by rw [ht]; exact rpow_le_one (show (0:ℝ) ≤ 2 * q by linarith) (show 2 * q ≤ 1 by linarith) (by norm_num)
  obtain ⟨v, hv⟩ : ∃ z, z = 5 * (d - 0.4) := ⟨_, rfl⟩
  have v0 : 0 ≤ v := by linarith
  have v1 : v ≤ 1 := by linarith
  have eq : q = 0.5 * t ^ 6 := by rw [t6]; ring
  have ed' : d = 0.4 + 0.2 * v := by rw [hv]; ring
  have T := tau t t0.le t6
  rw [← hv] at T
  obtain ⟨qz, hqz⟩ : ∃ z, z = 0.63 * t ^ 4 * ((1 - 0.2062 * v) * (1 - v + v * t ^ 2)) := ⟨_, rfl⟩
  obtain ⟨qz0, qz1, qpow⟩ : 0 ≤ qz ∧ qz ≤ 0.63 ∧ q ^ (d / a) ≤ qz := by
    rw [hqz]; exact r8_qz a0 ha' d0 d1 q0 q5 t0 t1 t6 hv
  obtain ⟨k, hk⟩ : ∃ z, z = (1 + a) / (2 * a) := ⟨_, rfl⟩
  obtain ⟨X, hX⟩ : ∃ z, z = (1 + a) * q / Ga := ⟨_, rfl⟩
  obtain ⟨B, hB⟩ : ∃ z, z = (1 - b ^ 2 - 1.08 * b) * Ga / (Gb * a) := ⟨_, rfl⟩
  obtain ⟨C, hC⟩ : ∃ z, z = 1.75 * b * Ga / (Gb * a) := ⟨_, rfl⟩
  obtain ⟨L, hL⟩ : ∃ z, z = B - (k + 0.87 - 0.87 * X) * q ^ (d / a) := ⟨_, rfl⟩
  obtain ⟨b6, hb6⟩ : ∃ z, z = 0.6 - d := ⟨_, rfl⟩
  obtain ⟨L6, hL6⟩ : ∃ z, z = 1.473 * (1 - 1.08 * b6 - b6 ^ 2) * (1 + 0.24 * b6) - (2.2034 - 1.55 * q) * qz := ⟨_, rfl⟩
  obtain ⟨loss, LC, C0, C2, k3⟩ : L6 - 2.02 * (0.6 - a) * qz ≤ L ∧ 0 ≤ L - C * M ∧ 0 ≤ C ∧ C ≤ 0.6 ∧
      0 ≤ k + 0.87 - 0.87 * X := by
    rw [hL6, hL, hb6, hB, hC, hk, hX]
    exact r8_const ha ha' b0 hb ed d0 q0 q5 t0 t1 eq v0 v1 G1 G2 H1 H2 M0 M1 qz0 qz1 qpow hqz
  -- assembly
  set T' := (0.545 - 0.115 * v) * t ^ 9 with hT
  have T0 : 0 ≤ T' := by rw [hT]; exact mul_nonneg (show (0:ℝ) ≤ 0.545 - 0.115 * v by linarith) (pow_nonneg t0.le 9)
  have T5 : T' ≤ 0.545 := by
    have h1 : t ^ 9 ≤ 1 := pow_le_one₀ t0.le t1
    have := mul_le_mul (show 0.545 - 0.115 * v ≤ 0.545 by linarith) h1 (pow_nonneg t0.le 9) (by norm_num)
    rw [hT]; linarith only [this]
  have tau0 : 0 ≤ τ := T0.trans T
  obtain ⟨w6, hw6⟩ : ∃ z, z = d - 0.724 * q := ⟨_, rfl⟩
  obtain ⟨wa, hwa⟩ : ∃ z, z = d - (1 - a ^ 2) / 0.884 * q := ⟨_, rfl⟩
  have s1 : 0.7239 ≤ (1 - a ^ 2) / 0.884 := by
    rw [le_div_iff₀ (by norm_num)]
    have := pow_le_pow_left₀ a0.le ha' 2; linarith
  have s2 : (1 - a ^ 2) / 0.884 ≤ 0.724 + 1.36 * (0.6 - a) := by
    rw [div_le_iff₀ (by norm_num)]
    nlinarith only [mul_nonneg (show 0 ≤ 0.6 - a by linarith) (show 0 ≤ a - 0.55 by linarith), ha, ha']
  have w60 : 0 ≤ w6 := by
    rw [hw6]; linarith only [d0, q5]
  have w61 : w6 ≤ 0.6 := by rw [hw6]; linarith
  have dw : w6 - wa ≤ 1.36 * (0.6 - a) * q := by
    have := mul_le_mul_of_nonneg_right s2 q0.le
    rw [hw6, hwa]; nlinarith only [this]
  obtain ⟨f6, hf6⟩ : ∃ z, z = 1.473 / q - 1.2 := ⟨_, rfl⟩
  obtain ⟨fa, hfa⟩ : ∃ z, z = Ga / (a * q) - 0.87 - C * T' := ⟨_, rfl⟩
  have CT : C * T' ≤ 0.33 := (mul_le_mul C2 T5 T0 (by norm_num)).trans (by norm_num)
  have f60 : 0 ≤ f6 := by
    rw [hf6, sub_nonneg, le_div_iff₀ q0]; linarith
  have ff : f6 ≤ fa := by
    have : 1.473 / q ≤ Ga / (a * q) := by
      rw [div_le_div_iff₀ q0 (mul_pos a0 q0)]
      have := mul_le_mul_of_nonneg_right (show 1.473 * a ≤ Ga by linarith) q0.le
      linarith only [this]
    rw [hf6, hfa]; linarith only [this, CT]
  obtain ⟨g, hg⟩ : ∃ z, z = 0.884 / (a * q) - 1.2 := ⟨_, rfl⟩
  have g0 : f6 ≤ g := by
    have : 1.473 / q ≤ 0.884 / (a * q) := by
      rw [div_le_div_iff₀ q0 (mul_pos a0 q0)]
      have := mul_le_mul_of_nonneg_right (show 1.473 * a ≤ 0.884 by linarith) q0.le
      linarith only [this]
    rw [hf6, hg]; linarith only [this]
  have g1 : g ≤ fa := by
    have : 0.884 / (a * q) ≤ Ga / (a * q) := div_le_div_of_nonneg_right G1 (mul_pos a0 q0).le
    rw [hg, hfa]; linarith only [this, CT]
  have gq : g * q ≤ 1.61 := by
    have e : g * q = 0.884 / a - 1.2 * q := by rw [hg]; field_simp
    have : 0.884 / a ≤ 1.61 := by rw [div_le_iff₀ a0]; linarith
    linarith
  have Mterm : 0.48 * w6 ^ 2 * f6 - 1.27 * (0.6 - a) ≤ M * fa := by
    rw [← hwa] at MW
    have h1 : 0.48 * wa ^ 2 * g ≤ M * fa := mul_le_mul MW g1 (f60.trans g0) M0
    have h2 : w6 ^ 2 - 2 * w6 * (w6 - wa) ≤ wa ^ 2 := by nlinarith only [sq_nonneg (w6 - wa)]
    have h3 := mul_le_mul_of_nonneg_right h2 (f60.trans g0)
    have h4 : w6 ^ 2 * f6 ≤ w6 ^ 2 * g := mul_le_mul_of_nonneg_left g0 (sq_nonneg _)
    have h5 : w6 * ((w6 - wa) * g) ≤ 0.6 * (1.36 * (0.6 - a) * 1.61) := by
      have h6 : (w6 - wa) * g ≤ 1.36 * (0.6 - a) * 1.61 := by
        have := mul_le_mul_of_nonneg_right dw (f60.trans g0)
        have e := mul_le_mul_of_nonneg_left gq (show 0 ≤ 1.36 * (0.6 - a) by linarith)
        nlinarith only [this, e]
      exact (mul_le_mul_of_nonneg_left h6 w60).trans (mul_le_mul_of_nonneg_right w61 (by
        have : 0 ≤ 0.6 - a := by linarith
        positivity))
    linarith only [h1, h3, h4, h5, ha']
  have LT : L6 * T' - 0.70 * (0.6 - a) ≤ L * T' := by
    have h1 := mul_le_mul_of_nonneg_right loss T0
    have h2 : qz * T' ≤ 0.63 * 0.545 := mul_le_mul qz1 T5 T0 (by norm_num)
    have h3 := mul_le_mul_of_nonneg_left h2 (show 0 ≤ 2.02 * (0.6 - a) by linarith)
    linarith only [h1, h3, ha']
  obtain ⟨R6, hR⟩ : ∃ z, z = 1.265 * d - 0.395 := ⟨_, rfl⟩
  have RR : 0.486 + 0.395 * d + 0.87 * (d - (1 - a)) - (1 - a ^ 2) / (2 * a) ≤ R6 - 0.0003 - 2.7 * (0.6 - a) := by
    have h1 : 0.5333 + 1.88 * (0.6 - a) ≤ (1 - a ^ 2) / (2 * a) := by
      rw [le_div_iff₀ (by linarith)]
      nlinarith only [sq_nonneg (a - 0.6), ha, ha']
    rw [hR]; linarith only [h1, ha']
  have F6 : 0 ≤ 0.48 * w6 ^ 2 * f6 + L6 * T' - R6 := by
    have e : 0.48 * w6 ^ 2 * f6 + L6 * T' - R6 = (0.48 * (0.4 + 0.2 * v - 0.724 * (0.5 * t ^ 6)) ^ 2 * (2.946 - 1.2 * t ^ 6)
        + (1.473 * (1 - 1.08 * (0.6 - (0.4 + 0.2 * v)) - (0.6 - (0.4 + 0.2 * v)) ^ 2) * (1 + 0.24 * (0.6 - (0.4 + 0.2 * v)))
          - (2.2034 - 1.55 * (0.5 * t ^ 6)) * (0.63 * t ^ 4 * ((1 - 0.2062 * v) * (1 - v + v * t ^ 2)))) * (0.545 - 0.115 * v) * t ^ 15
        - (1.265 * (0.4 + 0.2 * v) - 0.395) * t ^ 6) / t ^ 6 := by
      have tn : t ≠ 0 := t0.ne'
      rw [hf6, hw6, hR, hL6, hb6, hT, hqz, ed', eq]
      field_simp
      ring
    rw [e]; exact div_nonneg (r8_poly t v t0.le t1 v0 v1) (pow_nonneg t0.le 6)
  have total : 0 < M * fa + L * T' - (0.486 + 0.395 * d + 0.87 * (d - (1 - a)) - (1 - a ^ 2) / (2 * a)) := by
    linarith only [Mterm, LT, RR, F6, ha']
  have tt : (L - C * M) * T' ≤ (L - C * M) * τ := mul_le_mul_of_nonneg_left T LC
  have ww : (k + 0.87 - 0.87 * X) * w ≤ (k + 0.87 - 0.87 * X) * (τ * q ^ (d / a)) := mul_le_mul_of_nonneg_left wq k3
  have kn : k * (1 - a) = (1 - a ^ 2) / (2 * a) := by rw [hk]; field_simp; ring
  have eB : (1 - b ^ 2 - b * (1.08 + 1.75 * M)) * Ga / (Gb * a) = B - C * M := by rw [hB, hC]; ring
  have eM : M * Ga / (a * q) = M * (Ga / (a * q)) := by ring
  rw [eB, eM]
  have key : M * (Ga / (a * q)) + k * (1 - a - w) - (0.486 + 0.395 * d - 0.87 * (-d - M + (1 - a) - w * (1 - X)))
        + (B - C * M) * τ
      = (M * fa + L * T' - (0.486 + 0.395 * d + 0.87 * (d - (1 - a)) - (1 - a ^ 2) / (2 * a)))
        + ((L - C * M) * τ - (L - C * M) * T')
        + ((k + 0.87 - 0.87 * X) * (τ * q ^ (d / a)) - (k + 0.87 - 0.87 * X) * w) := by
    rw [← kn, hfa, hL]; ring
  rw [← hk, ← hX, key]; linarith only [total, tt, ww]
end
end Smol1
