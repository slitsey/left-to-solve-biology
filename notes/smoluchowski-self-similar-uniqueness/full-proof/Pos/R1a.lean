import Pos.Pair
/-! Scalar estimates for R1. -/
open MeasureTheory Set Filter Topology Real Bio.smoluchowski_self_similar_uniqueness
namespace Smol1
noncomputable section

/-! ### logarithms -/
lemma r1_exp_lo {c r : ℝ} (n : ℕ) (hc : c = n + r) (r0 : 0 ≤ r) :
    2.7182818283 ^ n * (∑ i ∈ Finset.range 8, r ^ i / (Nat.factorial i)) ≤ exp c := by
  rw [hc, exp_add, ← mul_one (n:ℝ), exp_nat_mul]
  exact mul_le_mul (pow_le_pow_left₀ (by norm_num) exp_one_gt_d9.le n) (sum_le_exp_of_nonneg r0 8)
    (Finset.sum_nonneg fun i _ => by positivity) (by positivity)
lemma r1_exp_hi {c r : ℝ} (n : ℕ) (hc : c = n + r) (r0 : 0 ≤ r) (r1 : r ≤ 1) :
    exp c ≤ 2.7182818286 ^ n * (∑ i ∈ Finset.range 8, r ^ i / (Nat.factorial i) + r ^ 8 * 9 / (40320 * 8)) := by
  rw [hc, exp_add, ← mul_one (n:ℝ), exp_nat_mul]
  refine mul_le_mul (pow_le_pow_left₀ (exp_pos _).le exp_one_lt_d9.le n) ?_ (exp_pos _).le (by positivity)
  refine (exp_bound' r0 r1 (n := 8) (by norm_num)).trans_eq ?_
  norm_num [Nat.factorial]
/-- `-c ≤ log y` -/
lemma r1_log_ge {y c r : ℝ} (y0 : 0 < y) (n : ℕ) (hc : c = n + r) (r0 : 0 ≤ r)
    (h : 1 ≤ y * (2.7182818283 ^ n * (∑ i ∈ Finset.range 8, r ^ i / (Nat.factorial i)))) : -c ≤ log y := by
  rw [le_log_iff_exp_le y0, exp_neg, inv_le_iff_one_le_mul₀ (exp_pos _)]
  exact h.trans (mul_le_mul_of_nonneg_left (r1_exp_lo n hc r0) y0.le)
/-- `log y ≤ -c` -/
lemma r1_log_le {y c r : ℝ} (y0 : 0 < y) (n : ℕ) (hc : c = n + r) (r0 : 0 ≤ r) (r1 : r ≤ 1)
    (h : y * (2.7182818286 ^ n * (∑ i ∈ Finset.range 8, r ^ i / (Nat.factorial i) + r ^ 8 * 9 / (40320 * 8))) ≤ 1) :
    log y ≤ -c := by
  rw [log_le_iff_le_exp y0, exp_neg, ← one_div, le_div_iff₀ (exp_pos _)]
  exact (mul_le_mul_of_nonneg_left (r1_exp_hi n hc r0 r1) y0.le).trans h

/-! ### gamma factors -/
lemma r1_G_hi {a : ℝ} (a0 : 0 ≤ a) (a1 : a ≤ 1 / 2) : Gamma (2 - a) ≤ exp (-(0.24 * a)) := by
  have g : 0 < Gamma (2 - a) := Gamma_pos_of_pos (by linarith)
  have h := lG_conv.2 (show (2:ℝ) ∈ Ioi 0 by norm_num) (show (3/2:ℝ) ∈ Ioi 0 by norm_num)
    (show 0 ≤ 1 - 2 * a by linarith) (show 0 ≤ 2 * a by linarith) (by ring)
  simp only [smul_eq_mul] at h
  rw [show (1 - 2 * a) * 2 + 2 * a * (3/2) = 2 - a by ring] at h
  have h2 : lG 2 = 0 := by simp [lG, Gamma_two]
  have h3 : lG (3/2) ≤ -0.12 := by
    refine (log_le_log (Gamma_pos_of_pos (by norm_num)) Gamma32.2).trans ?_
    refine r1_log_le (y := 0.8863) (c := 0.12) (r := 0.12) (by norm_num) 0 (by norm_num) (by norm_num) (by norm_num) ?_
    norm_num [Finset.sum_range_succ, Nat.factorial]
  rw [h2, mul_zero, zero_add] at h
  refine (log_le_iff_le_exp g).1 (h.trans ?_)
  nlinarith [mul_le_mul_of_nonneg_left h3 (show 0 ≤ 2 * a by linarith)]
/-- `lG (2-b) - lG (2-a)` through six recurrences -/
lemma r1_G_diff {a b : ℝ} (b0 : 0 ≤ b) (ba : b ≤ a) (a1 : a ≤ 0.45) :
    lG (2 - b) - lG (2 - a) ≤ 0.4867 * (a - b) - ((a - b) * (a + b) / 2) * 0.5117 := by
  have d0 : 0 ≤ a - b := by linarith
  have h := lG_diff_le (x := 2 - a) (d := a - b) (by linarith) d0 6
  rw [show 2 - a + (a - b) = 2 - b by ring] at h
  refine h.trans ?_
  have l8 : log (2 - a + ((6:ℕ):ℝ) + (a - b)) ≤ 2.07944155 := by
    refine (log_le_log (by push_cast; linarith) (show _ ≤ (2:ℝ) ^ 3 by push_cast; linarith)).trans ?_
    rw [log_pow]; push_cast; linarith [log_two_lt_d9]
  have key : ∀ k : ℝ, 2 ≤ k → (a - b) * (1 / k + (a + b) / 2 / k ^ 2) ≤ 2 * (a - b) / (2 * (2 - a + (k - 2)) + (a - b)) := by
    intro k hk
    have den : 2 * (2 - a + (k - 2)) + (a - b) = 2 * (k - (a + b) / 2) := by ring
    have p : 0 < k - (a + b) / 2 := by linarith
    rw [den, mul_div_mul_left _ _ two_ne_zero, div_eq_mul_one_div (a - b) (k - _)]
    refine mul_le_mul_of_nonneg_left ?_ d0
    have k0 : 0 < k := by linarith
    rw [div_add_div _ _ k0.ne' (pow_pos k0 2).ne', div_le_div_iff₀ (mul_pos k0 (pow_pos k0 2)) p]
    nlinarith [mul_nonneg k0.le (sq_nonneg ((a + b) / 2))]
  have s : ∑ i ∈ Finset.range 6, (a - b) * (1 / ((i:ℝ) + 2) + (a + b) / 2 / ((i:ℝ) + 2) ^ 2)
      ≤ ∑ i ∈ Finset.range 6, 2 * (a - b) / (2 * (2 - a + (i:ℝ)) + (a - b)) := by
    refine Finset.sum_le_sum fun i _ => ?_
    have := key ((i:ℝ) + 2) (by linarith [i.cast_nonneg (α := ℝ)])
    rwa [add_sub_cancel_right] at this
  have e : ∑ i ∈ Finset.range 6, (a - b) * (1 / ((i:ℝ) + 2) + (a + b) / 2 / ((i:ℝ) + 2) ^ 2)
      = (a - b) * (223 / 140 + (a + b) / 2 * (90281 / 176400)) := by
    norm_num [Finset.sum_range_succ]; ring
  have m := mul_le_mul_of_nonneg_left l8 d0
  have ab : 0 ≤ (a - b) * (a + b) := mul_nonneg d0 (by linarith)
  nlinarith
lemma r1_G_quad {a : ℝ} (a0 : 0 ≤ a) (a1 : a ≤ 0.45) : -(0.4867 * a) + 0.2558 * a ^ 2 ≤ lG (2 - a) := by
  have h := r1_G_diff le_rfl a0 a1
  have h2 : lG 2 = 0 := by simp [lG, Gamma_two]
  rw [sub_zero, sub_zero, add_zero, h2] at h
  nlinarith [sq_nonneg a]
lemma r1_G_lo {a : ℝ} (a0 : 0 ≤ a) (a1 : a ≤ 0.45) : 0.87 ≤ Gamma (2 - a) := by
  rcases le_total a 0.35 with h | h
  · have g : 0 < Gamma (2 - a) := Gamma_pos_of_pos (by linarith)
    have q := r1_G_quad a0 a1
    have l : log 0.87 ≤ -0.1391 := by
      refine r1_log_le (y := 0.87) (c := 0.1391) (r := 0.1391) (by norm_num) 0 (by norm_num) (by norm_num) (by norm_num) ?_
      norm_num [Finset.sum_range_succ, Nat.factorial]
    refine (log_le_log_iff (by norm_num) g).1 (l.trans (le_trans ?_ q))
    nlinarith [mul_nonneg (sub_nonneg.2 h) a0]
  · exact le_trans (by norm_num) (Gamma_ge (x := 2 - a) (by linarith) (by linarith))
lemma r1_G_ratio {a b : ℝ} (b0 : 0 ≤ b) (ba : b ≤ a) (a1 : a ≤ 0.45) :
    exp (-(0.4867 * (a - b))) * Gamma (2 - b) ≤ Gamma (2 - a) := by
  have g1 : 0 < Gamma (2 - a) := Gamma_pos_of_pos (by linarith)
  have g2 : 0 < Gamma (2 - b) := Gamma_pos_of_pos (by linarith)
  have h := r1_G_diff b0 ba a1
  have : 0 ≤ (a - b) * (a + b) := mul_nonneg (by linarith) (by linarith)
  refine (log_le_log_iff (mul_pos (exp_pos _) g2) g1).1 ?_
  rw [log_mul (exp_pos _).ne' g2.ne', log_exp]
  unfold lG at h
  linarith

/-! ### the paired loss on the two rows -/
def r1P (ξ η θ J t γ L : ℝ) : Prop := PSD ξ η θ γ ((1 - t - ξ - θ) / 2) ((-(J * (1 + t)) - η + θ) / 2) (L - 1 + J)
lemma r1_seg {ξ η θ J0 J1 t0 t1 g0 g1 L0 L1 J t γ L s : ℝ} (h0 : r1P ξ η θ J0 t0 g0 L0) (h1 : r1P ξ η θ J1 t1 g1 L1)
    (s0 : 0 ≤ s) (s1 : s ≤ 1) (af : J0 = J1 ∨ t0 = t1) (eJ : J = (1 - s) * J0 + s * J1) (et : t = (1 - s) * t0 + s * t1)
    (eg : γ = (1 - s) * g0 + s * g1) (eL : L = (1 - s) * L0 + s * L1) : r1P ξ η θ J t γ L := by
  refine PSD_seg s0 s1 h0 h1 eg (by rw [et]; ring) ?_ (by rw [eJ, eL]; ring)
  rcases af with h | h
  · rw [eJ, et, h]; ring
  · rw [eJ, et, h]; ring
/-- interpolate between two points along a parameter `x ∈ [x0, x1]` -/
lemma r1_par {x x0 x1 : ℝ} (h : x0 < x1) (l : x0 ≤ x) (r : x ≤ x1) :
    ∃ s, 0 ≤ s ∧ s ≤ 1 ∧ x = (1 - s) * x0 + s * x1 := by
  have d : 0 < x1 - x0 := by linarith
  refine ⟨(x - x0) / (x1 - x0), div_nonneg (by linarith) d.le, (div_le_one d).2 (by linarith), ?_⟩
  field_simp
  ring
lemma r1_btw {x x0 x1 : ℝ} (l : x0 ≤ x) (r : x ≤ x1) : ∃ s, 0 ≤ s ∧ s ≤ 1 ∧ x = (1 - s) * x0 + s * x1 := by
  rcases (l.trans r).eq_or_lt with h | h
  · exact ⟨0, le_rfl, zero_le_one, by linarith⟩
  · exact r1_par h l r
/-- from the two ends of the `J₁` range -/
lemma r1_J {ξ η θ J0 J1 J t γ L : ℝ} (h0 : r1P ξ η θ J0 t γ L) (h1 : r1P ξ η θ J1 t γ L) (l : J0 ≤ J) (r : J ≤ J1) :
    r1P ξ η θ J t γ L := by
  obtain ⟨s, s0, s1, e⟩ := r1_btw l r
  exact r1_seg h0 h1 s0 s1 (Or.inr rfl) e (by ring) (by ring) (by ring)

/-- vertex check -/
lemma r1_v {ξ η θ J t γ L : ℝ} (A : 0 < ξ * (1 - γ)) (D : 0 < ξ * (1 - γ) * (η * (1 + γ)) - (θ * γ) ^ 2)
    (N : η * (1 + γ) * ((1 - t - ξ - θ) / 2) ^ 2 + ξ * (1 - γ) * ((-(J * (1 + t)) - η + θ) / 2) ^ 2
      - 2 * (θ * γ) * ((1 - t - ξ - θ) / 2) * ((-(J * (1 + t)) - η + θ) / 2)
      ≤ (L - 1 + J) * (ξ * (1 - γ) * (η * (1 + γ)) - (θ * γ) ^ 2)) : r1P ξ η θ J t γ L :=
  PSD_of_num A D N

lemma r1_A {J t γ : ℝ} (j0 : 0.673 ≤ J) (j1 : J ≤ 1) (t0 : 0 ≤ t) (t1 : t ≤ 0.45) (g0 : -0.225 + 0.45 * t ≤ γ)
    (g1 : γ ≤ 0.65) : r1P 0.54 0.62 0.565 J t γ (0.61 + 0.31 * t + 0.375 * max 0 (2 * (t - γ))) := by
  obtain ⟨s, s0, s1, es⟩ := r1_btw (x := t) (x0 := 0) (x1 := 0.45) t0 t1
  have mid : ∀ J, J = 0.673 ∨ J = 1 → r1P 0.54 0.62 0.565 J t t (0.61 + 0.31 * t) := fun J hJ => by
    have v0 : r1P 0.54 0.62 0.565 J 0 0 0.61 := by
      rcases hJ with h | h <;> subst h <;> exact r1_v (by norm_num) (by norm_num) (by norm_num)
    have v1 : r1P 0.54 0.62 0.565 J 0.45 0.45 0.7495 := by
      rcases hJ with h | h <;> subst h <;> exact r1_v (by norm_num) (by norm_num) (by norm_num)
    exact r1_seg v0 v1 s0 s1 (Or.inl rfl) (by ring) es es (by rw [es]; ring)
  have top : ∀ J, J = 0.673 ∨ J = 1 → r1P 0.54 0.62 0.565 J t 0.65 (0.61 + 0.31 * t) := fun J hJ => by
    have v0 : r1P 0.54 0.62 0.565 J 0 0.65 0.61 := by
      rcases hJ with h | h <;> subst h <;> exact r1_v (by norm_num) (by norm_num) (by norm_num)
    have v1 : r1P 0.54 0.62 0.565 J 0.45 0.65 0.7495 := by
      rcases hJ with h | h <;> subst h <;> exact r1_v (by norm_num) (by norm_num) (by norm_num)
    exact r1_seg v0 v1 s0 s1 (Or.inl rfl) (by ring) es (by ring) (by rw [es]; ring)
  have bot : ∀ J, J = 0.673 ∨ J = 1 → r1P 0.54 0.62 0.565 J t (-0.225 + 0.45 * t) (0.77875 + 0.7225 * t) := fun J hJ => by
    have v0 : r1P 0.54 0.62 0.565 J 0 (-0.225) 0.77875 := by
      rcases hJ with h | h <;> subst h <;> exact r1_v (by norm_num) (by norm_num) (by norm_num)
    have v1 : r1P 0.54 0.62 0.565 J 0.45 (-0.0225) 1.103875 := by
      rcases hJ with h | h <;> subst h <;> exact r1_v (by norm_num) (by norm_num) (by norm_num)
    exact r1_seg v0 v1 s0 s1 (Or.inl rfl) (by ring) es (by rw [es]; ring) (by rw [es]; ring)
  have all : ∀ J, J = 0.673 ∨ J = 1 → r1P 0.54 0.62 0.565 J t γ (0.61 + 0.31 * t + 0.375 * max 0 (2 * (t - γ))) := by
    intro J hJ
    rcases le_total t γ with h | h
    · rw [max_eq_left (by linarith), mul_zero, add_zero]
      obtain ⟨s, s0, s1, e⟩ := r1_btw h g1
      exact r1_seg (mid J hJ) (top J hJ) s0 s1 (Or.inl rfl) (by ring) (by ring) e (by ring)
    · rw [max_eq_right (by linarith)]
      obtain ⟨s, s0, s1, e⟩ := r1_btw g0 h
      exact r1_seg (bot J hJ) (mid J hJ) s0 s1 (Or.inl rfl) (by ring) (by ring) e (by rw [e]; ring)
  exact r1_J (all _ (Or.inl rfl)) (all _ (Or.inr rfl)) j0 j1

lemma r1_B {J γ : ℝ} (j0 : 0.673 ≤ J) (j1 : J ≤ 1) (g0 : -0.2475 ≤ γ) (g1 : γ ≤ 0.65) :
    r1P 0.54 0.62 0.565 J 0 γ (0.94 - 1.1 * max 0 (-γ)) := by
  have all : ∀ J, J = 0.673 ∨ J = 1 → r1P 0.54 0.62 0.565 J 0 γ (0.94 - 1.1 * max 0 (-γ)) := by
    intro J hJ
    have v0 : r1P 0.54 0.62 0.565 J 0 (-0.2475) 0.66775 := by
      rcases hJ with h | h <;> subst h <;> exact r1_v (by norm_num) (by norm_num) (by norm_num)
    have v1 : r1P 0.54 0.62 0.565 J 0 0 0.94 := by
      rcases hJ with h | h <;> subst h <;> exact r1_v (by norm_num) (by norm_num) (by norm_num)
    have v2 : r1P 0.54 0.62 0.565 J 0 0.65 0.94 := by
      rcases hJ with h | h <;> subst h <;> exact r1_v (by norm_num) (by norm_num) (by norm_num)
    rcases le_total γ 0 with h | h
    · rw [max_eq_right (by linarith)]
      obtain ⟨s, s0, s1, e⟩ := r1_btw g0 h
      exact r1_seg v0 v1 s0 s1 (Or.inl rfl) (by ring) (by ring) e (by rw [e]; ring)
    · rw [max_eq_left (by linarith), mul_zero, sub_zero]
      obtain ⟨s, s0, s1, e⟩ := r1_btw h g1
      exact r1_seg v1 v2 s0 s1 (Or.inl rfl) (by ring) (by ring) e (by ring)
  exact r1_J (all _ (Or.inl rfl)) (all _ (Or.inr rfl)) j0 j1

lemma r1_C {J t γ : ℝ} (j0 : 0.673 ≤ J) (j1 : J ≤ 0.781) (t0 : 0 ≤ t) (t1 : t ≤ 0.12) (g0 : -0.231 + 0.5 * t ≤ γ)
    (g1 : γ ≤ 0.49) : r1P 0.46 0.38 0.66 J t γ (0.52 + 0.75 * t) := by
  obtain ⟨s, s0, s1, es⟩ := r1_btw (x := t) (x0 := 0) (x1 := 0.12) t0 t1
  have all : ∀ J, J = 0.673 ∨ J = 0.781 → r1P 0.46 0.38 0.66 J t γ (0.52 + 0.75 * t) := by
    intro J hJ
    have v0 : r1P 0.46 0.38 0.66 J 0 (-0.231) 0.52 := by
      rcases hJ with h | h <;> subst h <;> exact r1_v (by norm_num) (by norm_num) (by norm_num)
    have v1 : r1P 0.46 0.38 0.66 J 0.12 (-0.171) 0.61 := by
      rcases hJ with h | h <;> subst h <;> exact r1_v (by norm_num) (by norm_num) (by norm_num)
    have w0 : r1P 0.46 0.38 0.66 J 0 0.49 0.52 := by
      rcases hJ with h | h <;> subst h <;> exact r1_v (by norm_num) (by norm_num) (by norm_num)
    have w1 : r1P 0.46 0.38 0.66 J 0.12 0.49 0.61 := by
      rcases hJ with h | h <;> subst h <;> exact r1_v (by norm_num) (by norm_num) (by norm_num)
    have bot : r1P 0.46 0.38 0.66 J t (-0.231 + 0.5 * t) (0.52 + 0.75 * t) :=
      r1_seg v0 v1 s0 s1 (Or.inl rfl) (by ring) es (by rw [es]; ring) (by rw [es]; ring)
    have top : r1P 0.46 0.38 0.66 J t 0.49 (0.52 + 0.75 * t) :=
      r1_seg w0 w1 s0 s1 (Or.inl rfl) (by ring) es (by ring) (by rw [es]; ring)
    obtain ⟨s, s0, s1, e⟩ := r1_btw g0 g1
    exact r1_seg bot top s0 s1 (Or.inl rfl) (by ring) (by ring) e (by ring)
  exact r1_J (all _ (Or.inl rfl)) (all _ (Or.inr rfl)) j0 j1

lemma r1_D {J γ : ℝ} (j0 : 0.673 ≤ J) (j1 : J ≤ 0.781) (g0 : -0.231 ≤ γ) (g1 : γ ≤ 0.49) :
    r1P 0.46 0.38 0.66 J 0 γ (0.78 - 1.1 * max 0 (-γ)) := by
  have all : ∀ J, J = 0.673 ∨ J = 0.781 → r1P 0.46 0.38 0.66 J 0 γ (0.78 - 1.1 * max 0 (-γ)) := by
    intro J hJ
    have v0 : r1P 0.46 0.38 0.66 J 0 (-0.231) 0.5259 := by
      rcases hJ with h | h <;> subst h <;> exact r1_v (by norm_num) (by norm_num) (by norm_num)
    have v1 : r1P 0.46 0.38 0.66 J 0 0 0.78 := by
      rcases hJ with h | h <;> subst h <;> exact r1_v (by norm_num) (by norm_num) (by norm_num)
    have v2 : r1P 0.46 0.38 0.66 J 0 0.49 0.78 := by
      rcases hJ with h | h <;> subst h <;> exact r1_v (by norm_num) (by norm_num) (by norm_num)
    rcases le_total γ 0 with h | h
    · rw [max_eq_right (by linarith)]
      obtain ⟨s, s0, s1, e⟩ := r1_btw g0 h
      exact r1_seg v0 v1 s0 s1 (Or.inl rfl) (by ring) (by ring) e (by rw [e]; ring)
    · rw [max_eq_left (by linarith), mul_zero, sub_zero]
      obtain ⟨s, s0, s1, e⟩ := r1_btw h g1
      exact r1_seg v1 v2 s0 s1 (Or.inl rfl) (by ring) (by ring) e (by ring)
  exact r1_J (all _ (Or.inl rfl)) (all _ (Or.inr rfl)) j0 j1

/-! ### from the loss to the short coefficient -/
lemma r1_tail {j x γ : ℝ} (j0 : 0 < j) (j1 : j ≤ 0.45) (g : -0.2475 ≤ γ) :
    -(1.1 * j * max 0 (-x)) ≤ ∑' i : ℕ, hc j (i + 2) * x / (i + 2 + γ) := by
  have j1' : j < 1 := by linarith
  rcases le_total 0 x with h | h
  · rw [max_eq_left (by linarith), mul_zero, neg_zero]
    refine tsum_nonneg fun i => ?_
    have := hc_nonneg j0 j1'.le (i+2)
    have : (0:ℝ) < i + 2 + γ := by linarith [i.cast_nonneg (α := ℝ)]
    positivity
  rw [max_eq_right (by linarith)]
  have T := T2_neg (g := 0.2475) j0 j1' h (by norm_num) (by norm_num) g
  refine le_trans ?_ T
  have S := (S2_bounds j0 j1').2
  have h0 := hc_nonneg j0 j1'.le 2
  have S' : S2 j ≤ 0.96 * j := by
    refine S.trans ?_
    have d : 0 < 1 - j / 3 := by linarith
    have : (1 + j - j ^ 2 - (1 - j) * (1 + j / 2) * j - 0.96 * j) * (1 - j / 3) ≤ (1 + j) * (1 - j) ^ 2 := by
      nlinarith [mul_nonneg j0.le (sub_nonneg.2 j1), mul_nonneg (mul_nonneg j0.le j0.le) (sub_nonneg.2 j1),
        mul_nonneg (mul_nonneg j0.le j0.le) j0.le]
    have := (le_div_iff₀ d).2 this
    linarith
  have S0 : 0 ≤ S2 j := tsum_nonneg fun i => by
    have := hc_nonneg j0 j1'.le (i+2); positivity
  have h2 : hc j 2 / 2 ≤ S2 j := by
    have := (S2_summable j0 j1').le_tsum 0 fun i _ => by
      have := hc_nonneg j0 j1'.le (i+2); positivity
    simpa [S2] using this
  have A : hc j 2 / 2 / (1 - 0.2475 / 2) + (S2 j - hc j 2 / 2) / (1 - 0.2475 / 3) ≤ 1.1 * j := by
    have e : (S2 j - hc j 2 / 2) / (1 - 0.2475 / 3) ≤ (S2 j - hc j 2 / 2) / (1 - 0.2475 / 2) :=
      div_le_div_of_nonneg_left (by linarith) (by norm_num) (by norm_num)
    refine (add_le_add le_rfl e).trans ?_
    rw [← add_div, add_sub_cancel, div_le_iff₀ (by norm_num)]
    linarith
  have := mul_le_mul_of_nonpos_right A h
  linarith
/-- the data of one paired channel -/
lemma r1_K {j τ ξ η θ h L : ℝ} (j0 : 0 < j) (D : 0 < ξ * (1 - (τ + h / 2)) * (η * (1 + (τ + h / 2))) - (θ * (τ + h / 2)) ^ 2)
    (p : r1P ξ η θ (hc j 1 / j) τ (τ + h / 2) L) (j1 : j ≤ 0.45) (g : -0.2475 ≤ τ + h / 2) :
    1 - j ^ 2 - j * (L + 1.1 * max 0 (-(h / 2))) ≤ Kpar j τ ξ η θ h := by
  have l := loss_le D p
  have t := r1_tail (x := h / 2) j0 j1 g
  have e : ∑' i : ℕ, hc j (i + 2) * (h / 2) / (i + 2 + τ + h / 2)
      = ∑' i : ℕ, hc j (i + 2) * (h / 2) / (i + 2 + (τ + h / 2)) := tsum_congr fun i => by rw [add_assoc]
  unfold Kpar
  rw [e]
  nlinarith [mul_le_mul_of_nonneg_left l j0.le]

/-! ### one height and slope estimate -/
/-- the chord bound `q` and the ceiling on one profile -/
lemma r1_chord {a b P Q u w : ℝ} (hb : 0 < b) (hab : b < a) (h : a ≤ 0.45) (F : Fc a b P Q u w) :
    (1 - a) / (1 - b) * exp (0.24 * (a - b)) * (4 ^ a) ^ ((a - b) / (1 - a)) * Q ^ ((1 - b) / (1 - a)) ≤ P := by
  have n0 : 0 < 1 - a := by linarith
  have m0 : 0 < 1 - b := by linarith
  have d0 : 0 < a - b := by linarith
  have h4 : (0:ℝ) < 4 ^ a := by positivity
  have G0 : 0 < Gamma (2 - (a - b)) := Gamma_pos_of_pos (by linarith)
  have G1 := r1_G_hi (a := a - b) d0.le (by linarith)
  have B : (2 - a) ^ ((a - b) / (1 - a)) ≤ 1 + (a - b) := by
    have := rpow_one_add_le_one_add_mul_self (s := 1 - a) (by linarith) (p := (a - b) / (1 - a))
      (div_nonneg d0.le n0.le) ((div_le_one n0).2 (by linarith))
    rwa [show 1 + (1 - a) = 2 - a by ring, div_mul_cancel₀ _ n0.ne'] at this
  have B1 : 1 ≤ (1 + (a - b)) * (2 - a) ^ (-((a - b) / (1 - a))) := by
    have p : 0 < (2 - a) ^ ((a - b) / (1 - a)) := rpow_pos_of_pos (by linarith) _
    rw [rpow_neg (by linarith), ← div_eq_mul_inv, le_div_iff₀ p, one_mul]; exact B
  have E : (4 ^ a * Q) ^ ((a - b) / (1 - a)) * Q = (4 ^ a) ^ ((a - b) / (1 - a)) * Q ^ ((1 - b) / (1 - a)) := by
    rw [mul_rpow h4.le F.Q0.le, mul_assoc, ← rpow_add_one F.Q0.ne',
      show (a - b) / (1 - a) + 1 = (1 - b) / (1 - a) by field_simp; ring]
  refine le_trans ?_ F.ch
  rw [mul_assoc (_ / _ * _ * _), E, mul_assoc (_ * exp _)]
  refine mul_le_mul_of_nonneg_right ?_ (mul_nonneg (rpow_nonneg h4.le _) (rpow_nonneg F.Q0.le _))
  have e1 : exp (0.24 * (a - b)) ≤ (Gamma (2 - (a - b)))⁻¹ := by
    rw [show 0.24 * (a - b) = -(-(0.24 * (a - b))) by ring, exp_neg]
    exact inv_anti₀ G0 G1
  have e2 : (1 - a) / (1 - b) * exp (0.24 * (a - b)) ≤ (1 - a) / ((1 - b) * Gamma (2 - (a - b))) := by
    rw [← div_div, div_eq_mul_inv ((1 - a) / (1 - b))]
    exact mul_le_mul_of_nonneg_left e1 (div_nonneg n0.le m0.le)
  refine e2.trans ?_
  rw [mul_assoc ((1 - a) / _)]
  exact le_mul_of_one_le_right (div_nonneg n0.le (mul_pos m0 G0).le) B1

lemma r1_w {a b P Q u w c : ℝ} (hb : 0 < b) (hab : b < a) (h : a ≤ 0.45) (F : Fc a b P Q u w) (c0 : 0 < c)
    (L : (1 - b) * log c ≤ b * log 2 + log ((1 - a) / (1 - b)) + 0.24 * (a - b) + (a - b) / (1 - a) * (a * log 4)) :
    c * Q ^ (1 / (1 - a)) ≤ w := by
  have n0 : 0 < 1 - a := by linarith
  have m0 : 0 < 1 - b := by linarith
  have ch := r1_chord hb hab h F
  have q : 0 < (1 - a) / (1 - b) := div_pos n0 m0
  have h4 : (0:ℝ) < 4 ^ a := by positivity
  have p0 : 0 < c * Q ^ (1 / (1 - a)) := mul_pos c0 (rpow_pos_of_pos F.Q0 _)
  refine (rpow_le_rpow_iff p0.le F.w0.le m0).1 (le_trans ?_ F.Pw)
  refine le_trans ?_ (mul_le_mul_of_nonneg_right ch (rpow_nonneg zero_le_two _))
  have x : 0 < (4 ^ a : ℝ) ^ ((a - b) / (1 - a)) := rpow_pos_of_pos h4 _
  have y : 0 < Q ^ ((1 - b) / (1 - a)) := rpow_pos_of_pos F.Q0 _
  have z : (0:ℝ) < 2 ^ b := by positivity
  have s : 0 < (1 - a) / (1 - b) * exp (0.24 * (a - b)) := mul_pos q (exp_pos _)
  refine (log_le_log_iff (rpow_pos_of_pos p0 _) (mul_pos (mul_pos (mul_pos s x) y) z)).1 ?_
  rw [log_rpow p0, log_mul c0.ne' (rpow_pos_of_pos F.Q0 _).ne', log_rpow F.Q0,
    log_mul (mul_pos (mul_pos s x) y).ne' z.ne', log_mul (mul_pos s x).ne' y.ne', log_mul s.ne' x.ne',
    log_mul q.ne' (exp_pos _).ne', log_exp, log_rpow h4, log_rpow (by norm_num : (0:ℝ) < 4),
    log_rpow F.Q0, log_rpow two_pos]
  have e : (1 - b) * (1 / (1 - a) * log Q) = (1 - b) / (1 - a) * log Q := by ring
  rw [mul_add, e]
  linarith

lemma r1_Lc {a b : ℝ} (hb : 0 < b) (hab : b < a) (h : a ≤ 0.45) :
    0.69 * b + (a - b) / (1 - a) * (-0.76 + 1.14 * a + (a - b) / 2)
      ≤ b * log 2 + log ((1 - a) / (1 - b)) + 0.24 * (a - b) + (a - b) / (1 - a) * (a * log 4) := by
  have n0 : 0 < 1 - a := by linarith
  have m0 : 0 < 1 - b := by linarith
  set z := (a - b) / (1 - a) with hz
  have z0 : 0 ≤ z := div_nonneg (by linarith) n0.le
  have ez : 1 + z = (1 - b) / (1 - a) := by rw [hz]; field_simp; ring
  have e1 : (1 - a) / (1 - b) = (1 + z)⁻¹ := by rw [ez, inv_div]
  have l1 : log (1 + z) ≤ z - z ^ 2 / (2 * (1 + z)) := by
    have y : 0 < 1 + z := by linarith
    have s := self_le_sinh_iff.2 (log_nonneg (show 1 ≤ 1 + z by linarith))
    rw [sinh_log y] at s
    refine s.trans_eq ?_
    field_simp; ring
  have l2 : z * (a - b) / 2 ≤ z ^ 2 / (2 * (1 + z)) := by
    have e : z ^ 2 / (2 * (1 + z)) = z * ((a - b) / (1 - b)) / 2 := by
      have : z / (1 + z) = (a - b) / (1 - b) := by rw [ez, hz]; field_simp
      rw [← this]; field_simp
    rw [e]
    have : a - b ≤ (a - b) / (1 - b) := by
      rw [le_div_iff₀ m0]; nlinarith [mul_nonneg (sub_nonneg.2 hab.le) hb.le]
    linarith [mul_le_mul_of_nonneg_left this z0]
  have e2 : a - b = z * (1 - a) := by rw [hz, div_mul_cancel₀ _ n0.ne']
  have l4 : log 4 = 2 * log 2 := by
    rw [show (4:ℝ) = 2 ^ 2 by norm_num, log_pow]; norm_num
  have l2' := log_two_gt_d9
  rw [e1, log_inv, l4]
  nlinarith [mul_nonneg z0 (show 0 ≤ a by linarith), mul_le_mul_of_nonneg_left l2'.le hb.le,
    mul_le_mul_of_nonneg_left l2'.le (mul_nonneg z0 (show 0 ≤ a by linarith))]

lemma r1_w1 {a b P Q u w : ℝ} (hb : 0 < b) (hab : b < a) (h : a ≤ 0.45) (F : Fc a b P Q u w) :
    0.882 * Q ^ (1 / (1 - a)) ≤ w := by
  have n0 : 0 < 1 - a := by linarith
  have m0 : 0 < 1 - b := by linarith
  refine r1_w hb hab h F (by norm_num) (le_trans ?_ (r1_Lc hb hab h))
  have l : log 0.882 ≤ -0.125 := by
    refine r1_log_le (y := 0.882) (c := 0.125) (r := 0.125) (by norm_num) 0 (by norm_num) (by norm_num) (by norm_num) ?_
    norm_num [Finset.sum_range_succ, Nat.factorial]
  refine (mul_le_mul_of_nonneg_left l m0.le).trans ?_
  set d := a - b with hd
  have d0 : 0 ≤ d := by rw [hd]; linarith
  have eb : b = a - d := by rw [hd]; ring
  have da : d ≤ a := by linarith
  have key : 0 ≤ (1 - a) * (0.69 * (a - d) + 0.125 * (1 - a + d)) + d * (-0.76 + 1.14 * a + d / 2) := by
    have br : 0 ≤ 0.565 * (1 - a) + 0.76 - 1.14 * a - (a + d) / 2 := by linarith
    have qa : 0 ≤ 0.125 - 0.885 * a + 1.64 * a ^ 2 := by nlinarith [sq_nonneg (a - 0.27)]
    nlinarith [mul_nonneg (sub_nonneg.2 da) br]
  have : d / (1 - a) * (-0.76 + 1.14 * a + d / 2) = d * (-0.76 + 1.14 * a + d / 2) / (1 - a) := by ring
  rw [this, eb, ← sub_nonneg]
  have e : 0.69 * (a - d) + d * (-0.76 + 1.14 * a + d / 2) / (1 - a) - (1 - (a - d)) * -0.125
      = ((1 - a) * (0.69 * (a - d) + 0.125 * (1 - a + d)) + d * (-0.76 + 1.14 * a + d / 2)) / (1 - a) := by
    field_simp; ring
  rw [e]; exact div_nonneg key n0.le

lemma r1_w2 {a b P Q u w : ℝ} (hb : 0.33 ≤ b) (hab : b < a) (h : a ≤ 0.45) (F : Fc a b P Q u w) :
    Q ^ (1 / (1 - a)) ≤ w := by
  have n0 : 0 < 1 - a := by linarith
  have b0 : 0 < b := by linarith
  have := r1_w (c := 1) b0 hab h F one_pos (le_trans ?_ (r1_Lc b0 hab h))
  · rwa [one_mul] at this
  rw [log_one, mul_zero]
  have d0 : 0 ≤ a - b := by linarith
  have key : 0 ≤ (1 - a) * (0.69 * b) + (a - b) * (-0.76 + 1.14 * a + (a - b) / 2) := by
    have h1 : 0.55 * (0.69 * 0.33) ≤ (1 - a) * (0.69 * b) :=
      mul_le_mul (by linarith) (by linarith) (by norm_num) n0.le
    have h2 : (a - b) * (-0.76) ≤ (a - b) * (-0.76 + 1.14 * a + (a - b) / 2) :=
      mul_le_mul_of_nonneg_left (by linarith) d0
    linarith
  have e : 0.69 * b + (a - b) / (1 - a) * (-0.76 + 1.14 * a + (a - b) / 2)
      = ((1 - a) * (0.69 * b) + (a - b) * (-0.76 + 1.14 * a + (a - b) / 2)) / (1 - a) := by
    field_simp
  rw [e]; exact div_nonneg key n0.le

/-- convexity for the arithmetic mean -/
lemma r1_conv {x y p : ℝ} (x0 : 0 ≤ x) (y0 : 0 ≤ y) (p1 : 1 ≤ p) : ((x + y) / 2) ^ p ≤ (x ^ p + y ^ p) / 2 := by
  have h := (convexOn_rpow p1).2 (mem_Ici.2 x0) (mem_Ici.2 y0) (show (0:ℝ) ≤ 1/2 by norm_num)
    (show (0:ℝ) ≤ 1/2 by norm_num) (by norm_num)
  simp only [smul_eq_mul] at h
  rw [show (x + y) / 2 = 1/2 * x + 1/2 * y by ring]
  linarith

/-! ### `S / r` -/
lemma r1_C105 {a : ℝ} (a0 : 0 ≤ a) (a1 : a ≤ 0.45) : (1 - a ^ 2) ≤ 1.05 * Gamma (2 - a) := by
  have g : 0 < Gamma (2 - a) := Gamma_pos_of_pos (by linarith)
  have n : 0 < 1 - a ^ 2 := by nlinarith
  have q := r1_G_quad a0 a1
  unfold lG at q
  have l : (0.0487:ℝ) ≤ log 1.05 := by
    have := r1_log_le (y := (1.05:ℝ)⁻¹) (c := 0.0487) (r := 0.0487) (by norm_num) 0 (by norm_num) (by norm_num) (by norm_num)
      (by norm_num [Finset.sum_range_succ, Nat.factorial])
    rw [log_inv] at this; linarith
  refine (log_le_log_iff n (mul_pos (by norm_num) g)).1 ?_
  rw [log_mul (by norm_num) g.ne']
  have := log_le_sub_one_of_pos n
  nlinarith [sq_nonneg (a - 0.19)]
lemma r1_Cmono {a a0 C0 : ℝ} (h0 : 0.3 ≤ a0) (h : a0 ≤ a) (a1 : a ≤ 0.45) (C00 : 0 < C0)
    (num : (1 - a0 ^ 2) * exp (0.4867 * a0 - 0.2558 * a0 ^ 2) ≤ C0) : (1 - a ^ 2) ≤ C0 * Gamma (2 - a) := by
  have g : 0 < Gamma (2 - a) := Gamma_pos_of_pos (by linarith)
  have n : 0 < 1 - a ^ 2 := by nlinarith
  have n' : 0 < 1 - a0 ^ 2 := by nlinarith
  have q := r1_G_quad (a := a) (by linarith) a1
  unfold lG at q
  have l := log_le_log (mul_pos n' (exp_pos _)) num
  rw [log_mul n'.ne' (exp_pos _).ne', log_exp] at l
  refine (log_le_log_iff n (mul_pos C00 g)).1 ?_
  rw [log_mul C00.ne' g.ne']
  have m : log (1 - a ^ 2) - log (1 - a0 ^ 2) ≤ -(a ^ 2 - a0 ^ 2) := by
    rw [← log_div n.ne' n'.ne']
    refine (log_le_sub_one_of_pos (div_pos n n')).trans ?_
    rw [div_sub_one n'.ne', div_le_iff₀ n']
    nlinarith [mul_nonneg (show 0 ≤ a ^ 2 - a0 ^ 2 by nlinarith) (sq_nonneg a0)]
  have : (a - a0) * (0.4867 - 0.2558 * (a + a0) - (a + a0)) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos (by linarith) (by linarith)
  nlinarith
/-- `.52 X ≤ S/r` -/
lemma r1_Slo {a Q : ℝ} (a0 : 0 ≤ a) (a1 : a ≤ 0.45) (Q0 : 0 ≤ Q) :
    0.52 * (4 ^ a * Q) ≤ (1 - a ^ 2) * Q / Gamma (2 - a) / 0.9 := by
  have g : 0 < Gamma (2 - a) := Gamma_pos_of_pos (by linarith)
  have G := r1_G_hi a0 (by linarith : a ≤ 1/2)
  have key : 0.468 * (4 ^ a * Gamma (2 - a)) ≤ 1 - a ^ 2 := by
    have h1 : (4:ℝ) ^ a * Gamma (2 - a) ≤ exp (1.1463 * a) := by
      refine (mul_le_mul_of_nonneg_left G (by positivity)).trans ?_
      rw [rpow_def_of_pos (by norm_num), ← exp_add]
      refine exp_le_exp.2 ?_
      have l4 : log 4 = 2 * log 2 := by rw [show (4:ℝ) = 2 ^ 2 by norm_num, log_pow]; norm_num
      rw [l4]
      nlinarith [mul_le_mul_of_nonneg_left log_two_lt_d9.le a0]
    have h2 : exp (1.1463 * a) ≤ 1 + 1.51 * a := by
      have c := convexOn_exp.2 (mem_univ (0:ℝ)) (mem_univ (0.515835:ℝ))
        (show (0:ℝ) ≤ 1 - a / 0.45 by rw [sub_nonneg, div_le_one (by norm_num)]; exact a1)
        (show (0:ℝ) ≤ a / 0.45 by positivity) (by ring)
      simp only [smul_eq_mul, mul_zero, zero_add, exp_zero, mul_one] at c
      rw [show a / 0.45 * 0.515835 = 1.1463 * a by ring] at c
      have e : exp 0.515835 ≤ 1.676 := by
        refine (r1_exp_hi (c := 0.515835) (r := 0.515835) 0 (by norm_num) (by norm_num) (by norm_num)).trans ?_
        norm_num [Finset.sum_range_succ, Nat.factorial]
      refine c.trans ?_
      have := mul_le_mul_of_nonneg_left e (show (0:ℝ) ≤ a / 0.45 by positivity)
      have k : a / 0.45 = a * (20 / 9) := by ring
      rw [k] at this ⊢
      linarith
    nlinarith [mul_nonneg a0 (sub_nonneg.2 a1)]
  rw [div_div, le_div_iff₀ (mul_pos g (by norm_num))]
  nlinarith [mul_le_mul_of_nonneg_right key Q0]
lemma r1_Shi {a Q C0 K : ℝ} (a1 : a ≤ 0.45) (Q0 : 0 ≤ Q) (C : (1 - a ^ 2) ≤ C0 * Gamma (2 - a)) (k : C0 ≤ 0.9 * K) :
    (1 - a ^ 2) * Q / Gamma (2 - a) / 0.9 ≤ K * Q := by
  have g : 0 < Gamma (2 - a) := Gamma_pos_of_pos (by linarith)
  rw [div_div, div_le_iff₀ (mul_pos g (by norm_num))]
  nlinarith [mul_le_mul_of_nonneg_right (C.trans (mul_le_mul_of_nonneg_right k g.le)) Q0]

/-- tangent line of `Q ^ p` -/
lemma r1_tan {Q Q1 p : ℝ} (Q0 : 0 ≤ Q) (q0 : 0 < Q1) (p1 : 1 ≤ p) : Q1 ^ p * (1 + p * (Q / Q1 - 1)) ≤ Q ^ p := by
  have h := one_add_mul_self_le_rpow_one_add (s := Q / Q1 - 1) (by have := div_nonneg Q0 q0.le; linarith) p1
  rw [show 1 + (Q / Q1 - 1) = Q / Q1 by ring] at h
  have := mul_le_mul_of_nonneg_left h (rpow_nonneg q0.le p)
  rwa [← mul_rpow q0.le (div_nonneg Q0 q0.le), mul_div_cancel₀ _ q0.ne'] at this
lemma r1_pow7 {y : ℝ} (y0 : 0 ≤ y) (k l : ℕ) (k0 : k ≠ 0) : (y ^ k) ^ ((l:ℝ) / k) = y ^ l := by
  rw [← rpow_natCast y k, ← rpow_mul y0, mul_div_cancel₀ _ (Nat.cast_ne_zero.2 k0), rpow_natCast]
lemma r1_4 {a c Q q : ℝ} (h : c ≤ a) (Q4 : Q ≤ ((4:ℝ) ^ a)⁻¹) (q0 : 0 < q) (num : q⁻¹ ≤ (4:ℝ) ^ c) : Q ≤ q := by
  refine Q4.trans (inv_le_of_inv_le₀ q0 (num.trans ?_))
  exact rpow_le_rpow_of_exponent_le (by norm_num) h
lemma r1_4n {c x : ℝ} (k l : ℕ) (k0 : k ≠ 0) (hc : c = l / k) (x0 : 0 ≤ x) (h : x ^ k ≤ 4 ^ l) : x ≤ (4:ℝ) ^ c := by
  refine le_of_pow_le_pow_left₀ k0 (by positivity) (h.trans_eq ?_)
  rw [hc, ← rpow_natCast ((4:ℝ) ^ _), ← rpow_mul (by norm_num), div_mul_cancel₀ _ (Nat.cast_ne_zero.2 k0), rpow_natCast]

/-! ### the slope loss -/
def r1f (X d : ℝ) : ℝ := exp (-(1.14 * d) + d / 0.55 * log X - log (1 + d / 0.55))
lemma r1_f_conv {X d d0 d1 : ℝ} (e0 : 0 ≤ d0) (l : d0 < d1) (h0 : d0 ≤ d) (h1 : d ≤ d1) {A0 A1 : ℝ}
    (f0 : r1f X d0 ≤ A0) (f1 : r1f X d1 ≤ A1) : r1f X d ≤ A0 + (A1 - A0) * ((d - d0) / (d1 - d0)) := by
  obtain ⟨s, s0, s1, e⟩ := r1_par l h0 h1
  have es : (d - d0) / (d1 - d0) = s := by
    rw [div_eq_iff (by linarith), e]; ring
  rw [es]
  have c := strictConcaveOn_log_Ioi.concaveOn.2 (show (0:ℝ) < 1 + d0 / 0.55 by positivity)
    (show (0:ℝ) < 1 + d1 / 0.55 by have : 0 ≤ d1 := by linarith
                                   positivity) (show (0:ℝ) ≤ 1 - s by linarith) s0 (by ring)
  simp only [smul_eq_mul] at c
  rw [show (1 - s) * (1 + d0 / 0.55) + s * (1 + d1 / 0.55) = 1 + d / 0.55 by rw [e]; ring] at c
  have c2 := convexOn_exp.2 (mem_univ (-(1.14 * d0) + d0 / 0.55 * log X - log (1 + d0 / 0.55)))
    (mem_univ (-(1.14 * d1) + d1 / 0.55 * log X - log (1 + d1 / 0.55))) (show (0:ℝ) ≤ 1 - s by linarith) s0 (by ring)
  simp only [smul_eq_mul] at c2
  have m1 := mul_le_mul_of_nonneg_left f0 (show (0:ℝ) ≤ 1 - s by linarith)
  have m2 := mul_le_mul_of_nonneg_left f1 s0
  unfold r1f at m1 m2 ⊢
  refine le_trans (exp_le_exp.2 ?_) (c2.trans (by linarith))
  have : d = (1 - s) * d0 + s * d1 := e
  have k : -(1.14 * d) + d / 0.55 * log X = (1 - s) * (-(1.14 * d0) + d0 / 0.55 * log X)
      + s * (-(1.14 * d1) + d1 / 0.55 * log X) := by rw [this]; ring
  linarith
lemma r1_f_val {X d p e q : ℝ} (X0 : 0 < X) (hp : p = d / 0.55) (he : exp (-(1.14 * d)) ≤ e) (hq : (1 + d / 0.55)⁻¹ = q)
    (d0 : 0 ≤ d) : r1f X d ≤ e * q * X ^ p := by
  have p0 : 0 < 1 + d / 0.55 := by positivity
  have q0 : 0 ≤ q := by rw [← hq]; positivity
  unfold r1f
  rw [sub_eq_add_neg, exp_add, exp_add, exp_neg (log _), exp_log p0, hq, mul_comm (d / 0.55),
    ← rpow_def_of_pos X0, ← hp, mul_right_comm]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right he q0) (rpow_nonneg X0.le _)
/-- `X ^ p` under its tangent at `X0` -/
lemma r1_tan' {X X0 p v : ℝ} (hX : 0 ≤ X) (x0 : 0 < X0) (p0 : 0 ≤ p) (p1 : p ≤ 1) (hv : X0 ^ p ≤ v) :
    X ^ p ≤ v * (1 - p) + v * p / X0 * X := by
  have h := rpow_one_add_le_one_add_mul_self (s := X / X0 - 1) (by have := div_nonneg hX x0.le; linarith) p0 p1
  rw [show 1 + (X / X0 - 1) = X / X0 by ring, div_rpow hX x0.le, div_le_iff₀ (rpow_pos_of_pos x0 _)] at h
  have n : 0 ≤ 1 + p * (X / X0 - 1) := le_trans (by positivity) (le_of_mul_le_mul_right
    (show 0 * X0 ^ p ≤ (1 + p * (X / X0 - 1)) * X0 ^ p by
      rw [zero_mul]; exact (rpow_nonneg hX _).trans h) (rpow_pos_of_pos x0 _))
  refine h.trans ((mul_le_mul_of_nonneg_left hv n).trans_eq ?_)
  ring
lemma r1_root {x v p : ℝ} (x0 : 0 ≤ x) (v0 : 0 ≤ v) (k l : ℕ) (k0 : k ≠ 0) (hp : p = l / k) (h : x ^ l ≤ v ^ k) :
    x ^ p ≤ v := by
  refine le_of_pow_le_pow_left₀ k0 v0 (le_trans (le_of_eq ?_) h)
  rw [hp, ← rpow_natCast (x ^ _), ← rpow_mul x0, div_mul_cancel₀ _ (Nat.cast_ne_zero.2 k0), rpow_natCast]

lemma r1_slope {X d : ℝ} (X0 : 0 < X) (X1 : X ≤ 1) (d0 : 0 ≤ d) (d1 : d ≤ 0.45) :
    r1f X d ≤ 0.55 - 1.1 * d + 0.52 * X + 0.45 * max 0 (1 - d / 0.12) := by
  have z : r1f X 0 ≤ 1 := by simp [r1f]
  have m : r1f X 0.12 ≤ 0.418 + 0.52 * X := by
    have e : exp (-(1.14 * 0.12)) ≤ 0.8722 := by
      rw [exp_neg, inv_le_comm₀ (exp_pos _) (by norm_num)]
      refine le_trans ?_ (r1_exp_lo (c := 1.14 * 0.12) (r := 0.1368) 0 (by norm_num) (by norm_num))
      norm_num [Finset.sum_range_succ, Nat.factorial]
    refine (r1_f_val (p := 12/55) (q := 55/67) X0 (by norm_num) e (by norm_num) (by norm_num)).trans ?_
    have t := r1_tan' (X := X) (X0 := 0.22) (p := 12/55) (v := 0.719) X0.le (by norm_num) (by norm_num) (by norm_num)
      (r1_root (by norm_num) (by norm_num) 55 12 (by norm_num) (by norm_num) (by norm_num))
    refine (mul_le_mul_of_nonneg_left t (by norm_num)).trans ?_
    linarith
  have r : r1f X 0.45 ≤ 0.055 + 0.52 * X := by
    have e : exp (-(1.14 * 0.45)) ≤ 0.599 := by
      rw [exp_neg, inv_le_comm₀ (exp_pos _) (by norm_num)]
      refine le_trans ?_ (r1_exp_lo (c := 1.14 * 0.45) (r := 0.513) 0 (by norm_num) (by norm_num))
      norm_num [Finset.sum_range_succ, Nat.factorial]
    refine (r1_f_val (p := 9/11) (q := 11/20) X0 (by norm_num) e (by norm_num) (by norm_num)).trans ?_
    have t := r1_tan' (X := X) (X0 := 0.1) (p := 9/11) (v := 0.153) X0.le (by norm_num) (by norm_num) (by norm_num)
      (r1_root (by norm_num) (by norm_num) 11 9 (by norm_num) (by norm_num) (by norm_num))
    refine (mul_le_mul_of_nonneg_left t (by norm_num)).trans ?_
    linarith
  rcases le_total d 0.12 with h | h
  · have := r1_f_conv (d := d) le_rfl (by norm_num : (0:ℝ) < 0.12) d0 h z m
    have q : 0 ≤ 1 - d / 0.12 := by rw [sub_nonneg, div_le_one (by norm_num)]; exact h
    rw [max_eq_right q]
    have qX := mul_nonneg X0.le q
    have k : d / 0.12 = d * (25 / 3) := by ring
    rw [sub_zero, sub_zero, k] at this
    rw [k] at qX ⊢
    linarith
  · have := r1_f_conv (d := d) (by norm_num) (by norm_num : (0.12:ℝ) < 0.45) h d1 m r
    have q : 1 - d / 0.12 ≤ 0 := by rw [sub_nonpos, one_le_div (by norm_num)]; exact h
    rw [max_eq_left q]
    refine this.trans (le_of_eq ?_); ring

/-! ### the common inequality -/
/-- tangent bounds for the two logarithms, small gap -/
lemma r1_low {d d0 V V0 σ c1 c2 : ℝ} (d1 : 0 ≤ d) (e0 : 0 ≤ d0) (V1 : 0 < V) (hV : V ≤ V0 - σ * d) (v0 : 0 < V0 - σ * d0)
    (h1 : c1 ≤ log (0.162 * (0.55 + d0))) (h2 : log (V0 - σ * d0) ≤ c2) :
    d * (c1 + (d - d0) / (0.55 + d0) - (d - d0) ^ 2 / ((0.55 + d0) * 0.55)) - (0.55 + d) * (c2 - σ * (d - d0) / (V0 - σ * d0))
      ≤ d * log (0.162 * (0.55 + d)) - (0.55 + d) * log V := by
  have y : 0 < 0.55 + d0 := by positivity
  have x : 0 < 0.55 + d := by positivity
  have a1 : c1 + (d - d0) / (0.55 + d) ≤ log (0.162 * (0.55 + d)) := by
    have h := one_sub_inv_le_log_of_pos (div_pos x y)
    rw [log_div x.ne' y.ne', inv_div, one_sub_div x.ne'] at h
    rw [show 0.55 + d - (0.55 + d0) = d - d0 by ring] at h
    rw [log_mul (by norm_num) y.ne'] at h1
    rw [log_mul (by norm_num) x.ne']
    linarith
  have a2 : (d - d0) / (0.55 + d0) - (d - d0) ^ 2 / ((0.55 + d0) * 0.55) ≤ (d - d0) / (0.55 + d) := by
    have e : (d - d0) / (0.55 + d) = (d - d0) / (0.55 + d0) - (d - d0) ^ 2 / ((0.55 + d0) * (0.55 + d)) := by
      field_simp; ring
    rw [e]
    refine sub_le_sub_left (div_le_div_of_nonneg_left (sq_nonneg _) (mul_pos y (by norm_num)) ?_) _
    exact mul_le_mul_of_nonneg_left (by linarith) y.le
  have a3 : log V ≤ c2 - σ * (d - d0) / (V0 - σ * d0) := by
    have h := log_le_sub_one_of_pos (div_pos V1 v0)
    rw [log_div V1.ne' v0.ne', div_sub_one v0.ne'] at h
    have : (V - (V0 - σ * d0)) / (V0 - σ * d0) ≤ -(σ * (d - d0)) / (V0 - σ * d0) :=
      div_le_div_of_nonneg_right (by linarith) v0.le
    rw [neg_div] at this
    linarith
  exact sub_le_sub (mul_le_mul_of_nonneg_left (by linarith) d1) (mul_le_mul_of_nonneg_left a3 x.le)

lemma r1_phi1 {d V : ℝ} (d0 : 0 ≤ d) (d1 : d ≤ 0.12) (V0 : 0 < V) (hV : V ≤ 0.5515 - 1.4298 * d) :
    0 < 0.55 * (-0.5435 - 0.4867 * d + 0.24 * d) + (d * log (0.162 * (0.55 + d)) - (0.55 + d) * log V) := by
  have c1 : (-2.348:ℝ) ≤ log (0.162 * (0.55 + 0.04)) :=
    r1_log_ge (c := 2.348) (r := 0.348) (by norm_num) 2 (by norm_num) (by norm_num)
      (by norm_num [Finset.sum_range_succ, Nat.factorial])
  have c2 : log (0.5515 - 1.4298 * 0.04) ≤ -0.7045 :=
    r1_log_le (c := 0.7045) (r := 0.7045) (by norm_num) 0 (by norm_num) (by norm_num) (by norm_num)
      (by norm_num [Finset.sum_range_succ, Nat.factorial])
  have h := r1_low (d0 := 0.04) d0 (by norm_num) V0 hV (by norm_num) c1 c2
  refine lt_of_lt_of_le ?_ (add_le_add le_rfl h)
  norm_num
  nlinarith [sq_nonneg (d - 0.04), mul_nonneg d0 (sub_nonneg.2 d1), mul_nonneg d0 (sq_nonneg (d - 0.04))]
lemma r1_phi2 {d V : ℝ} (d0 : 0 ≤ d) (d1 : d ≤ 0.12) (V0 : 0 < V) (hV : V ≤ 0.434 - 0.5906 * d) :
    0 < 0.55 * (-0.8064 + 2.35 * d + 0.24 * d) + (d * log (0.162 * (0.55 + d)) - (0.55 + d) * log V) := by
  have c1 : (-2.4001:ℝ) ≤ log (0.162 * (0.55 + 0.01)) :=
    r1_log_ge (c := 2.4001) (r := 0.4001) (by norm_num) 2 (by norm_num) (by norm_num)
      (by norm_num [Finset.sum_range_succ, Nat.factorial])
  have c2 : log (0.434 - 0.5906 * 0.01) ≤ -0.8483 :=
    r1_log_le (c := 0.8483) (r := 0.8483) (by norm_num) 0 (by norm_num) (by norm_num) (by norm_num)
      (by norm_num [Finset.sum_range_succ, Nat.factorial])
  have h := r1_low (d0 := 0.01) d0 (by norm_num) V0 hV (by norm_num) c1 c2
  refine lt_of_lt_of_le ?_ (add_le_add le_rfl h)
  norm_num
  nlinarith [sq_nonneg (d - 0.01), mul_nonneg d0 (sub_nonneg.2 d1), mul_nonneg d0 (sq_nonneg (d - 0.01))]

def r1U (d : ℝ) : ℝ := 0.3745 + 1.84 * d - d ^ 2
def r1F (d : ℝ) : ℝ := 0.55 * log (0.87 * r1U d) + 0.55 * 0.24 * d + d * log (0.162 * (0.55 + d))
  - (0.55 + d) * log (0.3632 + 0.14 * d)
lemma r1_phi3 {d : ℝ} (d0 : 0.12 ≤ d) (d1 : d ≤ 0.45) : 0 < r1F d := by
  have U0 : ∀ x ∈ Icc (0.12:ℝ) 0.45, 0 < r1U x ∧ r1U x ≤ 1 := fun x hx => by
    obtain ⟨h1, h2⟩ := hx
    unfold r1U; constructor <;> nlinarith
  have D : ∀ x ∈ Icc (0.12:ℝ) 0.45, HasDerivAt r1F (0.55 * ((1.84 - 2 * x) / r1U x) + 0.55 * 0.24
      + log (0.162 * (0.55 + x)) + x / (0.55 + x) - log (0.3632 + 0.14 * x) - (0.55 + x) * 0.14 / (0.3632 + 0.14 * x)) x := by
    intro x hx
    have u := (U0 x hx).1
    have x0 : 0 < 0.55 + x := by linarith [hx.1]
    have v : 0 < 0.3632 + 0.14 * x := by linarith [hx.1]
    have dU : HasDerivAt r1U (1.84 - 2 * x) x := by
      refine ((((hasDerivAt_id x).const_mul 1.84).const_add 0.3745).sub (hasDerivAt_pow 2 x)).congr_deriv ?_
      norm_num
    have d1 := ((dU.const_mul 0.87).log (mul_pos (by norm_num) u).ne').const_mul 0.55
    have d2 := (hasDerivAt_id x).const_mul (0.55 * 0.24)
    have d3 := (hasDerivAt_id x).mul ((((hasDerivAt_id x).const_add 0.55).const_mul 0.162).log (mul_pos (by norm_num) x0).ne')
    have d4 := ((hasDerivAt_id x).const_add 0.55).mul ((((hasDerivAt_id x).const_mul 0.14).const_add 0.3632).log v.ne')
    refine (((d1.add d2).add d3).sub d4).congr_deriv ?_
    have := u.ne'; have := x0.ne'; have := v.ne'
    simp only [id]
    field_simp
    ring
  have D2 : ∀ x ∈ Icc (0.12:ℝ) 0.45, HasDerivAt (fun x => 0.55 * ((1.84 - 2 * x) / r1U x) + 0.55 * 0.24
      + log (0.162 * (0.55 + x)) + x / (0.55 + x) - log (0.3632 + 0.14 * x) - (0.55 + x) * 0.14 / (0.3632 + 0.14 * x))
      (-(0.55 * (2 * r1U x + (1.84 - 2 * x) ^ 2) / r1U x ^ 2) + 1 / (0.55 + x) + 0.55 / (0.55 + x) ^ 2
        - 0.14 / (0.3632 + 0.14 * x) * (2 - (0.55 + x) * 0.14 / (0.3632 + 0.14 * x))) x := by
    intro x hx
    have u := (U0 x hx).1
    have x0 : 0 < 0.55 + x := by linarith [hx.1]
    have v : 0 < 0.3632 + 0.14 * x := by linarith [hx.1]
    have dU : HasDerivAt r1U (1.84 - 2 * x) x := by
      refine ((((hasDerivAt_id x).const_mul 1.84).const_add 0.3745).sub (hasDerivAt_pow 2 x)).congr_deriv ?_
      norm_num
    have dx := (hasDerivAt_id x).const_add (0.55:ℝ)
    have dv := ((hasDerivAt_id x).const_mul (0.14:ℝ)).const_add 0.3632
    have d1 := ((((hasDerivAt_id x).const_mul (2:ℝ)).const_sub 1.84).div dU u.ne').const_mul 0.55
    have d3 := (dx.const_mul 0.162).log (mul_pos (by norm_num) x0).ne'
    have d4 := (hasDerivAt_id x).div dx x0.ne'
    have d5 := dv.log v.ne'
    have d6 := (dx.mul_const 0.14).div dv v.ne'
    refine ((((d1.add_const (0.55 * 0.24)).add d3).add d4).sub d5 |>.sub d6).congr_deriv ?_
    have n1 := u.ne'; have n2 := x0.ne'; have n3 := v.ne'
    simp only [id, Pi.div_apply]
    rw [show 1 * (0.55 + x) - x * 1 = 0.55 by ring]
    generalize 0.3632 + 0.14 * x = V at n3 ⊢
    generalize 0.55 + x = y at n2 ⊢
    generalize r1U x = U at n1 ⊢
    field_simp
    ring
  have conc : ConcaveOn ℝ (Icc (0.12:ℝ) 0.45) r1F := by
    refine concaveOn_of_hasDerivWithinAt2_nonpos (convex_Icc _ _)
      (fun x hx => (D x hx).continuousAt.continuousWithinAt)
      (fun x hx => (D x (interior_subset hx)).hasDerivWithinAt)
      (fun x hx => (D2 x (interior_subset hx)).hasDerivWithinAt) fun x hx => ?_
    have hx' := interior_subset hx
    obtain ⟨u0, u1⟩ := U0 x hx'
    obtain ⟨h1, h2⟩ := hx'
    have x0 : 0 < 0.55 + x := by linarith
    have v : 0 < 0.3632 + 0.14 * x := by linarith
    have last : 0 ≤ 0.14 / (0.3632 + 0.14 * x) * (2 - (0.55 + x) * 0.14 / (0.3632 + 0.14 * x)) := by
      refine mul_nonneg (by positivity) (sub_nonneg.2 ?_)
      rw [div_le_iff₀ v]; linarith
    have main : 1 / (0.55 + x) + 0.55 / (0.55 + x) ^ 2 ≤ 0.55 * (2 * r1U x + (1.84 - 2 * x) ^ 2) / r1U x ^ 2 := by
      have e : 1 / (0.55 + x) + 0.55 / (0.55 + x) ^ 2 = (1.1 + x) / (0.55 + x) ^ 2 := by field_simp; ring
      rw [e, div_le_div_iff₀ (pow_pos x0 2) (pow_pos u0 2)]
      unfold r1U
      have p := mul_nonneg (sub_nonneg.2 h1) (sub_nonneg.2 h2)
      nlinarith [mul_nonneg p (sq_nonneg x), mul_nonneg p (show 0 ≤ x by linarith), p, sq_nonneg (x - 0.45),
        mul_nonneg (sub_nonneg.2 h2) (sq_nonneg (x - 0.3))]
    linarith
  have e1 : 0 < r1F 0.12 := by
    unfold r1F r1U
    have a1 : (-0.6825:ℝ) ≤ log (0.87 * (0.3745 + 1.84 * 0.12 - 0.12 ^ 2)) :=
      r1_log_ge (c := 0.6825) (r := 0.6825) (by norm_num) 0 (by norm_num) (by norm_num)
        (by norm_num [Finset.sum_range_succ, Nat.factorial])
    have a2 : (-2.2207:ℝ) ≤ log (0.162 * (0.55 + 0.12)) :=
      r1_log_ge (c := 2.2207) (r := 0.2207) (by norm_num) 2 (by norm_num) (by norm_num)
        (by norm_num [Finset.sum_range_succ, Nat.factorial])
    have a3 : log (0.3632 + 0.14 * 0.12) ≤ -0.9675 :=
      r1_log_le (c := 0.9675) (r := 0.9675) (by norm_num) 0 (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [Finset.sum_range_succ, Nat.factorial])
    linarith
  have e2 : 0 < r1F 0.45 := by
    unfold r1F r1U
    have a1 : (-0.1393:ℝ) ≤ log (0.87 * (0.3745 + 1.84 * 0.45 - 0.45 ^ 2)) :=
      r1_log_ge (c := 0.1393) (r := 0.1393) (by norm_num) 0 (by norm_num) (by norm_num)
        (by norm_num [Finset.sum_range_succ, Nat.factorial])
    have a2 : (-1.8202:ℝ) ≤ log (0.162 * (0.55 + 0.45)) :=
      r1_log_ge (c := 1.8202) (r := 0.8202) (by norm_num) 1 (by norm_num) (by norm_num)
        (by norm_num [Finset.sum_range_succ, Nat.factorial])
    have a3 : log (0.3632 + 0.14 * 0.45) ≤ -0.8528 :=
      r1_log_le (c := 0.8528) (r := 0.8528) (by norm_num) 0 (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [Finset.sum_range_succ, Nat.factorial])
    linarith
  have m := conc.ge_on_segment (x := 0.12) (y := 0.45) (z := d) (by norm_num) (by norm_num)
    (by rw [segment_eq_Icc (by norm_num)]; exact ⟨d0, d1⟩)
  exact lt_of_lt_of_le (lt_min e1 e2) m

set_option maxHeartbeats 400000 in
/-- weighted AM–GM and the reduction to the endpoint `a = .45` -/
lemma r1_main {a d B G X R V E lB : ℝ} (a0 : 0 ≤ a) (a1 : a ≤ 0.45) (d0 : 0 ≤ d) (d1 : d ≤ 0.45) (X0 : 0 < X)
    (G0 : 0.87 ≤ G) (B0 : 0 < B) (lb : lB ≤ log B) (E0 : 0.52 ≤ E) (hR : R = a * E + (1 - a ^ 2) / 9)
    (V1 : 0.45 * E + (1 - 0.45 ^ 2) / 9 ≤ V) (V2 : V ≤ 0.552)
    (phi : 0 < 0.55 * (lB + 0.24 * d) + (d * log (0.162 * (0.55 + d)) - (0.55 + d) * log V)) :
    R < B * (0.55 / (0.55 + d) * exp (0.24 * d) * X ^ (d / 0.55)) + 0.1 * G * d * 4 ^ a / X := by
  have n : 0 < 0.55 + d := by linarith
  have h4 : (0:ℝ) < 4 ^ a := by positivity
  have G00 : 0 < G := by linarith
  set p1 := B * exp (0.24 * d) * X ^ (d / 0.55) with hp1
  set p2 := 0.1 * G * 4 ^ a * (0.55 + d) / X with hp2
  have p10 : 0 < p1 := mul_pos (mul_pos B0 (exp_pos _)) (rpow_pos_of_pos X0 _)
  have p20 : 0 < p2 := div_pos (mul_pos (mul_pos (mul_pos (by norm_num) G00) h4) n) X0
  have am := geom_mean_le_arith_mean2_weighted (w₁ := 0.55 / (0.55 + d)) (w₂ := d / (0.55 + d)) (p₁ := p1) (p₂ := p2)
    (by positivity) (div_nonneg d0 n.le) p10.le p20.le (by field_simp)
  have rhs : 0.55 / (0.55 + d) * p1 + d / (0.55 + d) * p2
      = B * (0.55 / (0.55 + d) * exp (0.24 * d) * X ^ (d / 0.55)) + 0.1 * G * d * 4 ^ a / X := by
    rw [hp1, hp2]; field_simp
  rw [← rhs]
  refine lt_of_lt_of_le ?_ am
  have R0 : 0 < R := by
    rw [hR]
    have := mul_nonneg a0 (show 0 ≤ E by linarith)
    have : 0 < 1 - a ^ 2 := by nlinarith
    positivity
  rw [rpow_def_of_pos p10, rpow_def_of_pos p20, ← exp_add, ← log_lt_iff_lt_exp R0]
  have e : log p1 * (0.55 / (0.55 + d)) + log p2 * (d / (0.55 + d)) = (0.55 * log p1 + d * log p2) / (0.55 + d) := by
    field_simp
  rw [e, lt_div_iff₀ n]
  have l1 : log p1 = log B + 0.24 * d + d / 0.55 * log X := by
    rw [hp1, log_mul (mul_pos B0 (exp_pos _)).ne' (rpow_pos_of_pos X0 _).ne', log_mul B0.ne' (exp_pos _).ne', log_exp,
      log_rpow X0]
  have l2 : log (0.162 * (0.55 + d)) - (0.45 - a) * log 4 - log X ≤ log p2 := by
    have q : 0.162 * (0.55 + d) * 4 ^ (-(0.45 - a)) / X ≤ p2 := by
      rw [hp2]
      refine div_le_div_of_nonneg_right ?_ X0.le
      have c : (0.162:ℝ) * 4 ^ (-(0.45 - a)) ≤ 0.1 * G * 4 ^ a := by
        rw [show -(0.45 - a) = a + (-0.45) by ring, rpow_add (by norm_num : (0:ℝ) < 4), rpow_neg (by norm_num)]
        have k : (0.162:ℝ) * ((4:ℝ) ^ (0.45:ℝ))⁻¹ ≤ 0.087 := by
          rw [← div_eq_mul_inv, div_le_iff₀ (by positivity)]
          have : (1.8621:ℝ) ≤ 4 ^ (0.45:ℝ) :=
            r1_4n 20 9 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
          linarith
        have := mul_le_mul_of_nonneg_left (k.trans (show (0.087:ℝ) ≤ 0.1 * G by linarith)) h4.le
        linarith
      nlinarith [mul_le_mul_of_nonneg_right c n.le]
    have pos : 0 < 0.162 * (0.55 + d) * 4 ^ (-(0.45 - a)) := mul_pos (mul_pos (by norm_num) n) (by positivity)
    have := log_le_log (div_pos pos X0) q
    rw [log_div pos.ne' X0.ne', log_mul (mul_pos (by norm_num) n).ne' (by positivity), log_rpow (by norm_num)] at this
    linarith
  have l3 : log R ≤ log V - 0.76 * (0.45 - a) := by
    set R4 := 0.45 * E + (1 - 0.45 ^ 2) / 9 with hR4
    have diff : 0.42 * (0.45 - a) ≤ R4 - R := by
      have e : R4 - R = (0.45 - a) * (E - (0.45 + a) / 9) := by rw [hR4, hR]; ring
      rw [e, mul_comm (0.42:ℝ)]
      exact mul_le_mul_of_nonneg_left (by linarith) (by linarith)
    have R40 : 0 < R4 := lt_of_lt_of_le R0 (by linarith)
    have m := log_le_log R40 V1
    have s := log_le_sub_one_of_pos (div_pos R0 R40)
    rw [log_div R0.ne' R40.ne', div_sub_one R40.ne'] at s
    have t : (R - R4) / R4 ≤ -(0.76 * (0.45 - a)) := by
      rw [div_le_iff₀ R40]
      nlinarith [mul_le_mul_of_nonneg_left (V1.trans V2) (show 0 ≤ 0.76 * (0.45 - a) by linarith)]
    linarith
  have l4 : log 4 ≤ 1.3863 := by
    rw [show (4:ℝ) = 2 ^ 2 by norm_num, log_pow]; push_cast; linarith [log_two_lt_d9]
  have l40 : 0 ≤ log 4 := log_nonneg (by norm_num)
  have m1 := mul_le_mul_of_nonneg_left l2 d0
  have m2 := mul_le_mul_of_nonneg_left l3 n.le
  have m3 := mul_le_mul_of_nonneg_left lb (show (0:ℝ) ≤ 0.55 by norm_num)
  have m4 := mul_le_mul_of_nonneg_left l4 (mul_nonneg d0 (show 0 ≤ 0.45 - a by linarith))
  have m5 : 0 ≤ (0.45 - a) * (0.76 * (0.55 + d) - 1.3863 * d) := mul_nonneg (by linarith) (by linarith)
  have e2 : 0.55 * log p1 + d * log p2 = 0.55 * (log B + 0.24 * d) + d * (log p2 + log X) := by
    rw [l1]; ring
  rw [e2]
  have m6 : d * (log (0.162 * (0.55 + d)) - (0.45 - a) * log 4) ≤ d * (log p2 + log X) :=
    mul_le_mul_of_nonneg_left (by linarith) d0
  nlinarith

end
end Smol1
