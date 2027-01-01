import Pos.S15c
import Pos.Pass

namespace Smol1
open Real

/-! RISE-DIRECT (1): the reduction of the sign with `v = σ A` after contact, below the level `p`. -/

lemma s15_A2 {n q : ℝ} (n0 : 0.10 ≤ n) (n1 : n ≤ 0.15) (q0 : 0 ≤ q) :
    (1 - (1 - n) ^ 2) * q / Gamma (2 - (1 - n)) ≤ 2 * (n * q) := by
  have G := (ps_Ga (by linarith : 0 ≤ n) n1).2
  have e : (1 - (1 - n) ^ 2) * q / Gamma (2 - (1 - n)) = n * q * ((2 - n) * (1 / Gamma (1 + n))) := by
    rw [show 2 - (1 - n) = 1 + n by ring]; ring
  have n2 : n ^ 2 ≤ 0.15 * n := by
    have := mul_le_mul_of_nonneg_right n1 (show 0 ≤ n by linarith)
    linarith
  have k : (2 - n) * (1 + 0.578 * n - 0.575 * n ^ 2) ≤ 2 := by
    have t := mul_nonneg (show 0 ≤ n by linarith) (show 0 ≤ 1.728 * n - 0.156 - 0.575 * n ^ 2 by linarith)
    linarith
  have m := (mul_le_mul_of_nonneg_left G (show 0 ≤ 2 - n by linarith)).trans k
  rw [e]
  have := mul_le_mul_of_nonneg_left m (mul_nonneg (show 0 ≤ n by linarith) q0)
  linarith

lemma s15_riseR {n b P q u w σ G ε α F : ℝ} (n0 : 0.10 ≤ n) (n1 : n ≤ 0.15) (b0 : 0 < b) (bn : b < n) (b1 : b ≤ 0.13)
    (q0 : 0 < q) (P0 : 0 < P) (u1 : u < 1) (σ0 : 0 ≤ σ) (σ1 : σ ≤ 1) (ε0 : 0 ≤ ε) (be : n + b ≤ ε)
    (G0 : 0 < G) (GJ : G ≤ n + (1 - u) + σ * ((1 - (1 - n) ^ 2) * q / Gamma (2 - (1 - n))))
    (F0 : 0 < F)
    (FD : F ≤ 1 - q * Kj (1 - n) (u - w + σ * ((1 - (1 - n) ^ 2) * q / Gamma (2 - (1 - n))))
      - P * Kj b (σ * ((1 - (1 - n) ^ 2) * q / Gamma (2 - (1 - n))) - (1 - n - b)))
    (c10 : 0 ≤ 2 - σ - 2 * ε * (1 - σ) / G) (c20 : 0 ≤ 1 - ε ^ 2 / G)
    (hα : (α + (2 - σ - 2 * ε * (1 - σ) / G) * (n * q) + (1 - ε ^ 2 / G) * P) * P
      ≤ 2 * (1 - n - b) * ((1 + 0.22 * b) * P) / 4
        + (2 - σ - 2 * ε * (1 - σ) / G) * (2 * (1 + 0.22 * b) * P * (n * q)) / 2
        + (1 - ε ^ 2 / G) * (4 * ((1 + 0.22 * b) * P) ^ 2) / 4)
    (h1 : 1 < F * ((1 - (1 - σ) ^ 2 / G)
      + (α + (2 - σ - 2 * ε * (1 - σ) / G) * (n * q) + (1 - ε ^ 2 / G) * P) * (P / (n * q) ^ 2))) :
    s15_R n b P q u w (σ * ((1 - (1 - n) ^ 2) * q / Gamma (2 - (1 - n)))) := by
  obtain ⟨A0', A1, _, _, _, hB⟩ := ps_AB (n := n) (b := b) (q := q) (P := P) (by linarith) n1 b0 bn q0.le P0.le
  unfold s15_R
  set A := (1 - (1 - n) ^ 2) * q / Gamma (2 - (1 - n)) with hA
  set B := (1 - b ^ 2) * P / Gamma (2 - b) with hBd
  simp only
  have nq0 : 0 < n * q := mul_pos (by linarith) q0
  have A0 : 0 < A := lt_of_lt_of_le (by linarith) A0'
  have BP : (1 + 0.22 * b) * P ≤ B := (hB b1).1
  have d0 : 0 < 1 - n - b := by linarith
  have b22 : 0 ≤ (1 + 0.22 * b) * P := mul_nonneg (by linarith) P0.le
  have B0 : 0 ≤ B := b22.trans BP
  have J0 : 0 < n + (1 - u) + σ * A := lt_of_lt_of_le G0 GJ
  set D := 1 - q * Kj (1 - n) (u - w + σ * A) - P * Kj b (σ * A - (1 - n - b)) with hD
  have D0 : 0 < D := lt_of_lt_of_le F0 FD
  refine ⟨D0, J0, ?_⟩
  set c0 := 1 - (1 - σ) ^ 2 / G with hc0
  set c1 := 2 - σ - 2 * ε * (1 - σ) / G with hc1
  set c2 := 1 - ε ^ 2 / G with hc2
  set e := n + b with he
  have e0 : 0 ≤ e := by linarith
  have eq1 : A + 2 * (1 - (1 - n - b)) * B - σ * A = (1 - σ) * A + 2 * e * B := by rw [he]; ring
  rw [eq1]
  -- the square over `J` is at most the square over `G`, and `e ≤ ε`
  have N0 : 0 ≤ (1 - σ) * A + 2 * e * B :=
    add_nonneg (mul_nonneg (by linarith) A0.le) (mul_nonneg (mul_nonneg (by norm_num) e0) B0)
  have fr : ((1 - σ) * A + 2 * e * B) ^ 2 / (n + (1 - u) + σ * A)
      ≤ ((1 - σ) ^ 2 * A ^ 2 + 4 * ε * (1 - σ) * (A * B) + 4 * ε ^ 2 * B ^ 2) / G := by
    refine (div_le_div_of_nonneg_left (sq_nonneg _) G0 GJ).trans (div_le_div_of_nonneg_right ?_ G0.le)
    have m1 : (1 - σ) * A + 2 * e * B ≤ (1 - σ) * A + 2 * ε * B := by
      have := mul_le_mul_of_nonneg_right be B0
      linarith
    refine (pow_le_pow_left₀ N0 m1 2).trans (le_of_eq ?_)
    ring
  have split : ((1 - σ) ^ 2 * A ^ 2 + 4 * ε * (1 - σ) * (A * B) + 4 * ε ^ 2 * B ^ 2) / G
      = (1 - c0) * A ^ 2 + 2 * (2 - σ - c1) * (A * B) + 4 * (1 - c2) * B ^ 2 := by
    rw [hc0, hc1, hc2]
    field_simp
    ring
  set X := α + c1 * (n * q) + c2 * P with hX
  have key : A ^ 2 / D < c0 * A ^ 2 + 2 * c1 * (A * B) + 4 * c2 * B ^ 2 + 2 * (1 - n - b) * B := by
    set s := 2 * (n * q) with hs
    have s0 : 0 < s := by positivity
    have As : A ≤ s := by rw [hs, hA]; exact s15_A2 n0 n1 q0.le
    have As2 : A ^ 2 ≤ s ^ 2 := pow_le_pow_left₀ A0.le As 2
    -- `X P/(nq)²` is below the terms in `B` divided by `A²`
    have t : X * P * A ^ 2 ≤ (n * q) ^ 2 * (2 * c1 * (A * B) + 4 * c2 * B ^ 2 + 2 * (1 - n - b) * B) := by
      have Y0 : 0 ≤ 2 * (1 - n - b) * ((1 + 0.22 * b) * P) / 4 :=
        div_nonneg (mul_nonneg (by linarith) b22) (by norm_num)
      have m0 := mul_le_mul_of_nonneg_right hα (sq_nonneg A)
      have a1 : 2 * (1 - n - b) * ((1 + 0.22 * b) * P) / 4 * A ^ 2 ≤ (n * q) ^ 2 * (2 * (1 - n - b) * B) := by
        have m := mul_le_mul_of_nonneg_left As2 Y0
        have m' := mul_le_mul_of_nonneg_left BP (show 0 ≤ (n * q) ^ 2 * (2 * (1 - n - b)) from mul_nonneg (sq_nonneg _) (by linarith))
        have e1 : 2 * (1 - n - b) * ((1 + 0.22 * b) * P) / 4 * s ^ 2
            = (n * q) ^ 2 * (2 * (1 - n - b)) * ((1 + 0.22 * b) * P) := by rw [hs]; ring
        linarith
      have a2 : c1 * (2 * (1 + 0.22 * b) * P * (n * q)) / 2 * A ^ 2 ≤ (n * q) ^ 2 * (2 * c1 * (A * B)) := by
        have m1 : (1 + 0.22 * b) * P * A ≤ B * s := mul_le_mul BP As A0.le B0
        have m2 := mul_le_mul_of_nonneg_left m1
          (show 0 ≤ c1 * (2 * (n * q)) / 2 * A from mul_nonneg (div_nonneg (mul_nonneg c10 (by linarith))
            (by norm_num)) A0.le)
        have e1 : c1 * (2 * (n * q)) / 2 * A * (B * s) = (n * q) ^ 2 * (2 * c1 * (A * B)) := by rw [hs]; ring
        have e2 : c1 * (2 * (n * q)) / 2 * A * ((1 + 0.22 * b) * P * A)
            = c1 * (2 * (1 + 0.22 * b) * P * (n * q)) / 2 * A ^ 2 := by ring
        linarith
      have a3 : c2 * (4 * ((1 + 0.22 * b) * P) ^ 2) / 4 * A ^ 2 ≤ (n * q) ^ 2 * (4 * c2 * B ^ 2) := by
        have m1 : ((1 + 0.22 * b) * P) ^ 2 * A ^ 2 ≤ B ^ 2 * s ^ 2 :=
          mul_le_mul (pow_le_pow_left₀ b22 BP 2) As2 (sq_nonneg _) (sq_nonneg _)
        have m2 := mul_le_mul_of_nonneg_left m1 (show 0 ≤ c2 * 4 / 4 from
          div_nonneg (mul_nonneg c20 (by norm_num)) (by norm_num))
        have e1 : c2 * 4 / 4 * (B ^ 2 * s ^ 2) = (n * q) ^ 2 * (4 * c2 * B ^ 2) := by rw [hs]; ring
        have e2 : c2 * 4 / 4 * (((1 + 0.22 * b) * P) ^ 2 * A ^ 2)
            = c2 * (4 * ((1 + 0.22 * b) * P) ^ 2) / 4 * A ^ 2 := by ring
        linarith
      linarith
    have h2 : 1 < D * (c0 + X * (P / (n * q) ^ 2)) := by
      have pos : 0 < c0 + X * (P / (n * q) ^ 2) := by
        by_contra c
        have := mul_nonpos_of_nonneg_of_nonpos F0.le (not_lt.1 c)
        linarith
      exact lt_of_lt_of_le h1 (mul_le_mul_of_nonneg_right FD pos.le)
    have nq2 : 0 < (n * q) ^ 2 := pow_pos nq0 2
    rw [div_lt_iff₀ D0]
    have h3 : (n * q) ^ 2 < D * (c0 * (n * q) ^ 2 + X * P) := by
      have m := mul_lt_mul_of_pos_right h2 nq2
      have e1 : D * (c0 + X * (P / (n * q) ^ 2)) * (n * q) ^ 2 = D * (c0 * (n * q) ^ 2 + X * P) := by
        rw [mul_assoc, add_mul, mul_assoc X, div_mul_cancel₀ _ nq2.ne']
      linarith
    have h4 := mul_lt_mul_of_pos_right h3 (pow_pos A0 2)
    have m5 := mul_le_mul_of_nonneg_left t D0.le
    refine lt_of_mul_lt_mul_left ?_ nq2.le
    nlinarith only [h4, m5]
  have e2 : A ^ 2 + 4 * A * B + 4 * B ^ 2 = (A + 2 * B) ^ 2 := by ring
  have e3 : 2 * (σ * A) * B = 2 * σ * (A * B) := by ring
  nlinarith only [key, fr, split, e2, e3]

end Smol1
