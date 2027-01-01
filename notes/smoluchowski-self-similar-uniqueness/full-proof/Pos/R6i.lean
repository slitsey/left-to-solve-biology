import Pos.R6g

/-! Point facts of `R6`: the fields of `r6P` that come from the gamma bounds. -/

open Real

namespace Smol1

/-- geometry of the parameter triangle -/
lemma r6_geo {a b : ℝ} (ha : 0.6 ≤ a) (ha' : a ≤ 2 / 3) (h2 : 2 * a - 1 ≤ b) (hab : b < a) (hs : a + b < 1) :
    0.2 ≤ b ∧ b ≤ 0.4 ∧ 0.2 ≤ a - b ∧ a - b ≤ 0.4 ∧ a - b ≤ 1 - a ∧
      max (0.5 - (a - b) / a) 0 ≤ 1 / 6 ∧ max ((a - b) / a - 0.5) 0 ≤ 1 / 6 ∧
      max (0.5 - (a - b) / a) 0 ≤ 2.5 * (2 / 3 - a) := by
  have a0 : (0:ℝ) < a := by linarith
  have z0 : 2 - 1 / a ≤ (a - b) / a := by
    rw [le_div_iff₀ a0, sub_mul, one_div_mul_cancel a0.ne']; linarith
  have z1 : (a - b) / a ≤ 2 / 3 := by rw [div_le_iff₀ a0]; linarith
  have i1 : 1 / a ≤ 5 / 3 := by rw [div_le_iff₀ a0]; linarith
  have i2 : 1 / a - 1.5 ≤ 2.5 * (2 / 3 - a) := by
    rw [sub_le_iff_le_add, div_le_iff₀ a0]
    nlinarith only [mul_nonneg (sub_nonneg.2 ha) (sub_nonneg.2 ha')]
  refine ⟨by linarith, by linarith, by linarith, by linarith, by linarith, max_le (by linarith) (by norm_num),
    max_le (by linarith) (by norm_num), max_le (by linarith) (by linarith)⟩

/-- `S = (1-a²) q / Γ(2-a)` -/
lemma r6_S {a q : ℝ} (ha : 0.6 ≤ a) (ha' : a ≤ 2 / 3) (q0 : 0 ≤ q) :
    0 ≤ (1 - a ^ 2) * q / Gamma (2 - a) ∧ (1 - a ^ 2) * q / Gamma (2 - a) ≤ 0.73 * q ∧
      (1 - a ^ 2) * q / Gamma (2 - a) ≤ (0.633 + 1.51 * (2 / 3 - a)) * q := by
  have G := (r6_Ga ha ha').1
  have G0 : 0 < Gamma (2 - a) := lt_of_lt_of_le (by norm_num) G
  have s0 : 0 ≤ 1 - a ^ 2 := by nlinarith only [ha, ha']
  have k : ∀ c, 0 ≤ c → 1 - a ^ 2 ≤ c * 0.878 → (1 - a ^ 2) * q / Gamma (2 - a) ≤ c * q := by
    intro c c0 h
    rw [div_le_iff₀ G0]
    calc (1 - a ^ 2) * q ≤ (c * 0.878) * q := mul_le_mul_of_nonneg_right h q0
      _ = c * q * 0.878 := by ring
      _ ≤ c * q * Gamma (2 - a) := mul_le_mul_of_nonneg_left G (mul_nonneg c0 q0)
  refine ⟨div_nonneg (mul_nonneg s0 q0) G0.le, k _ (by norm_num) ?_, k _ (by linarith) ?_⟩
  · nlinarith only [ha]
  · nlinarith only [sq_nonneg (a - 0.66293)]

/-- the gamma ratio is at most `1.038` -/
lemma r6_r1 {a b : ℝ} (ha : 0.6 ≤ a) (ha' : a ≤ 2 / 3) (hb : 0.2 ≤ b) (hb' : b ≤ 0.4) :
    Gamma (2 - a) / Gamma (2 - b) ≤ 1.038 := by
  have A := (r6_Ga ha ha').2
  have B := r6_Gb hb hb'
  have B0 : 0 < Gamma (2 - b) := lt_of_lt_of_le (exp_pos _) B
  rw [div_le_iff₀ B0]
  refine A.trans (le_trans ?_ (mul_le_mul_of_nonneg_left B (by norm_num)))
  have h1 : exp (-(0.2413 * (1 - a))) ≤ exp (0.037 + -0.117) := exp_le_exp.2 (by linarith)
  rw [exp_add] at h1
  exact h1.trans (mul_le_mul_of_nonneg_right ((le_of_lt (by
    have := exp_bound' (x := 0.037) (by norm_num) (by norm_num) (n := 3) (by norm_num)
    refine lt_of_le_of_lt this ?_
    norm_num [Finset.sum_range_succ, Nat.factorial]))) (exp_pos _).le)

/-- the coefficient `L` of `q` in `h_a` -/
lemma r6_L {a w : ℝ} (ha : 0.6 ≤ a) (ha' : a ≤ 2 / 3) (w0 : 0 ≤ w) (w1 : w ≤ 1) :
    0.2407 + 1.055 * w ≤ ((1 - a) * (1 - a / 2) + 1.5 * a * w) / Gamma (2 - a) := by
  have G := r6_Ga ha ha'
  have G0 : 0 < Gamma (2 - a) := lt_of_lt_of_le (by norm_num) G.1
  rw [le_div_iff₀ G0]
  obtain ⟨t, ht⟩ : ∃ t, t = 0.2413 * (1 - a) := ⟨_, rfl⟩
  have t0 : 0 ≤ t := by rw [ht]; linarith
  have E : Gamma (2 - a) * (1 + t + t ^ 2 / 2) ≤ 1 := by
    have h1 : Gamma (2 - a) ≤ exp (-t) := by rw [ht]; exact G.2
    refine (mul_le_mul h1 (quadratic_le_exp_of_nonneg t0) (by nlinarith only [t0, sq_nonneg t]) (exp_pos _).le).trans ?_
    rw [← exp_add, neg_add_cancel, exp_zero]
  have P0 : 0 < 1 + t + t ^ 2 / 2 := by nlinarith only [t0, sq_nonneg t]
  have key : 0.2407 + 1.055 * w ≤ ((1 - a) * (1 - a / 2) + 1.5 * a * w) * (1 + t + t ^ 2 / 2) := by
    have k0 : 0.2407 ≤ (1 - a) * (1 - a / 2) * (1 + t + t ^ 2 / 2) := by
      have m : (1 - a) * (1 - a / 2) * (1 + 0.2413 * (1 - a) + (0.2413 * (1 / 3)) ^ 2 / 2)
          ≤ (1 - a) * (1 - a / 2) * (1 + t + t ^ 2 / 2) := by
        refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg (by linarith) (by linarith))
        have : (0.2413 * (1 / 3)) ^ 2 ≤ t ^ 2 := pow_le_pow_left₀ (by norm_num) (by rw [ht]; linarith) 2
        linarith only [this, ht]
      refine le_trans ?_ m
      nlinarith only [ha, ha', mul_nonneg (sub_nonneg.2 ha) (sub_nonneg.2 ha'), sq_nonneg (a - 2 / 3)]
    have k1 : 0.2407 + 1.055 ≤ ((1 - a) * (1 - a / 2) + 1.5 * a) * (1 + t + t ^ 2 / 2) := by
      have m : ((1 - a) * (1 - a / 2) + 1.5 * a) * (1 + 0.2413 * (1 - a) + (0.2413 * (1 / 3)) ^ 2 / 2)
          ≤ ((1 - a) * (1 - a / 2) + 1.5 * a) * (1 + t + t ^ 2 / 2) := by
        refine mul_le_mul_of_nonneg_left ?_ (by nlinarith only [ha, ha'])
        have : (0.2413 * (1 / 3)) ^ 2 ≤ t ^ 2 := pow_le_pow_left₀ (by norm_num) (by rw [ht]; linarith) 2
        linarith only [this, ht]
      refine le_trans ?_ m
      nlinarith only [ha, ha', mul_nonneg (sub_nonneg.2 ha) (sub_nonneg.2 ha'), sq_nonneg (a - 2 / 3)]
    nlinarith only [mul_le_mul_of_nonneg_right k1 w0, mul_le_mul_of_nonneg_right k0 (sub_nonneg.2 w1)]
  have h3 := mul_le_mul_of_nonneg_left E (show 0 ≤ 0.2407 + 1.055 * w by linarith)
  refine le_of_mul_le_mul_right ?_ P0
  linarith only [h3, key]

/-- the square term: bounds for `M = d + S - J*` -/
lemma r6_Mf {a d q S ρ : ℝ} (ha : 0.6 ≤ a) (ha' : a ≤ 2 / 3) (d0 : 0.2 ≤ d) (d1 : d ≤ 0.4)
    (q1 : q ≤ 0.46) (S0 : 0 ≤ S) (S1 : S ≤ 0.73 * q) (hρ : ρ = 0.75 * a / (1 - a ^ 2)) :
    d + S - (d * exp (ρ * (S - d)) + S / exp (ρ * (S - d))) ≤ 0.144 ∧
      0.7 * (1 - 0.35 * (0.4 + 0.73 * q)) * (d - S) ^ 2
        ≤ d + S - (d * exp (ρ * (S - d)) + S / exp (ρ * (S - d))) := by
  have s0 : 0 < 1 - a ^ 2 := by nlinarith only [ha, ha']
  have r0 : 0.7 ≤ ρ := by rw [hρ, le_div_iff₀ s0]; nlinarith only [ha]
  have r1 : ρ ≤ 0.9 := by rw [hρ, div_le_iff₀ s0]; nlinarith only [ha, ha']
  have S2 : S ≤ 0.34 := by linarith
  have k : ρ * (S + d) ≤ 1 :=
    (mul_le_mul r1 (show S + d ≤ 0.74 by linarith) (by linarith) (by norm_num)).trans (by norm_num)
  have M := r6_M (d := d) (S := S) (ρ := ρ) (by linarith) S0 (by linarith) k
  constructor
  · have sq : (d - S) ^ 2 ≤ 0.4 ^ 2 := sq_le_sq' (by linarith) (by linarith)
    exact M.2.trans ((mul_le_mul r1 sq (sq_nonneg _) (by norm_num)).trans (by norm_num))
  · refine le_trans (mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)) M.1
    have e : ρ * (1 - ρ * (S + d) / 2) - 0.7 * (1 - 0.35 * (S + d))
        = (ρ - 0.7) * (1 - (ρ + 0.7) * (S + d) / 2) := by ring
    have p : 0 ≤ (ρ - 0.7) * (1 - (ρ + 0.7) * (S + d) / 2) := by
      have : (ρ + 0.7) * (S + d) ≤ 1.6 * 0.74 :=
        mul_le_mul (by linarith) (by linarith) (by linarith) (by norm_num)
      exact mul_nonneg (by linarith) (by linarith)
    linarith only [e, p, show S + d ≤ 0.4 + 0.73 * q by linarith]

end Smol1
