import Pos.S10d9
import Pos.S10s
/-! S10, EXCURSION-TURN §2-§4: the signs on returns to `P ≥ p` after the arrival. -/
open MeasureTheory Real Set
namespace Smol1
noncomputable section

structure s10t_Ta (a b q P u w M Mb : ℝ) : Prop extends s10t_Tp a b q P u w M Mb where
  q4 : q ≤ 0.418
  pP : (1-a)/1.30 ≤ P
  Qa : 0.13 ≤ P → P ≤ 0.40 → q ≤ 0.408 - 0.222 * (P - 0.20)

/-- the signed comparison from (3) -/
lemma s10t_after_core {a b q P u w M Mb F ξ : ℝ} (H : s10t_Ta a b q P u w M Mb) (F0 : 0 < F)
    (FD : F ≤ 1 - q * Kj a (u - w) - P * Kj b (0 - (a - b))) (ξ0 : 0 < ξ)
    (h3 : 3.09 * ((1-a)*q)^2 < F * (P * ξ))
    (R : ∀ A B : ℝ, A ≤ 2.01 * (1-a) * q → 1.97 * (1-a) * q ≤ A → P ≤ B → B ≤ 1.042 * P → 0.822 * P ≤ (a - b) * B →
      1.644 * (P * ξ) ≤ 2 * ((a - b) * B) + ((0.88 * A + 2 * B)^2
        - (0.88 * A + 2 * B - 2 * (a - b) * B)^2 / (1 - a + (1 - u)))) :
    s10_sign a b q P u w 1.12 0 True := by
  have AB := s10t_AB (q := q) (P := P) H.ha H.ha' H.b0 H.bn H.q0.le H.P0.le
  dsimp only at AB
  obtain ⟨A1, A2, B1, B2, dB⟩ := AB
  obtain ⟨n0, -, -⟩ := s10t_n H.tos10t_Tp
  unfold s10_sign
  simp only [if_true]
  set A := (1 - a^2) * q / Real.Gamma (2 - a) with hA
  set B := (1 - b^2) * P / Real.Gamma (2 - b) with hB
  have k0 : 0 ≤ u - w := by linarith [H.wu]
  have A0 : 0 ≤ A := le_trans (mul_nonneg (mul_nonneg (by norm_num) (by linarith)) H.q0.le) A1
  simp only [add_zero]
  set D := 1 - q * Kj a (u - w) - P * Kj b (0 - (a - b)) with hD
  have D0 : 0 < D := lt_of_lt_of_le F0 FD
  refine ⟨D0, ?_⟩
  have r := R A B A2 A1 B1 B2 dB
  have e1 : (2 - 1.12) * A + 2 * B - 0 = 0.88 * A + 2 * B := by ring
  rw [e1]
  have lhs : 1.12^2 * A^2 / D < 1.644 * (P * ξ) := by
    have h1 : A^2 ≤ (2.01 * (1-a) * q)^2 := pow_le_pow_left₀ A0 A2 2
    have h2 : 1.12^2 * A^2 ≤ 1.644 * 3.09 * ((1-a)*q)^2 := by
      have e : (2.01 * (1-a) * q)^2 = 2.01^2 * ((1-a)*q)^2 := by ring
      rw [e] at h1
      have := sq_nonneg ((1-a)*q)
      have h3' := mul_le_mul_of_nonneg_left h1 (sq_nonneg (1.12:ℝ))
      norm_num at h3' ⊢; linarith
    rw [div_lt_iff₀ D0]
    have Pξ : 0 < P * ξ := mul_pos H.P0 ξ0
    have h4 := mul_le_mul_of_nonneg_left FD (mul_nonneg (by norm_num : (0:ℝ) ≤ 1.644) Pξ.le)
    have h5 := mul_lt_mul_of_pos_left h3 (show (0:ℝ) < 1.644 by norm_num)
    linarith
  have k1 : 0 ≤ (1.12 - 1) * (u - w) * A := mul_nonneg (mul_nonneg (by norm_num) k0) A0
  linarith

/-- the two squares at the lower heights -/
lemma s10t_squares {a b q P u w M Mb A B : ℝ} (H : s10t_Ta a b q P u w M Mb) (c : q ≤ 0.35)
    (A2 : A ≤ 2.01 * (1-a) * q) (A1 : 1.97 * (1-a) * q ≤ A) (B1 : P ≤ B) :
    0 ≤ (0.88 * A + 2 * B)^2 - (0.88 * A + 2 * B - 2 * (a - b) * B)^2 / (1 - a + (1 - u)) := by
  have Hp := H.tos10t_Tp
  obtain ⟨n0, n1, b1⟩ := s10t_n Hp
  set n := 1 - a with hn
  have u1 := H.u1
  have wu := H.wu
  have q0 := H.q0
  have P0 := H.P0
  have bn := H.bn
  rw [← hn] at bn
  have b0 := H.b0
  set G := n + (1 - u) with hG
  have G0 : 0 < G := by linarith
  have Gn : n ≤ G := by linarith
  have A0 : 0 ≤ A := le_trans (mul_nonneg (mul_nonneg (by norm_num) (by linarith)) q0.le) A1
  have B0 : 0 < B := lt_of_lt_of_le P0 B1
  have nP : n ≤ 1.30 * P := by
    have := H.pP; rw [← hn, div_le_iff₀ (by norm_num)] at this; linarith
  have AqB : A ≤ 2.613 * q * B := by
    refine A2.trans ?_
    have h1 := mul_le_mul_of_nonneg_right (nP.trans (show 1.30 * P ≤ 1.30 * B by linarith)) q0.le
    linarith
  have d : 1 - (a - b) = n + b := by rw [hn]; ring
  have e : 0.88 * A + 2 * B - 2 * (a - b) * B = 0.88 * A + 2 * (n + b) * B := by rw [← d]; ring
  rw [e, sub_nonneg, div_le_iff₀ G0]
  have y0 : 0 ≤ 0.88 * A + 2 * (n + b) * B := by
    have := mul_nonneg (show 0 ≤ 2 * (n + b) by linarith) B0.le
    linarith
  -- it suffices that `y ≤ ρ x` with `ρ² ≤ G`
  have fin : ∀ ρ : ℝ, 0 ≤ ρ → ρ^2 ≤ G → 0.88 * A + 2 * (n + b) * B ≤ ρ * (0.88 * A + 2 * B) →
      (0.88 * A + 2 * (n + b) * B)^2 ≤ (0.88 * A + 2 * B)^2 * G := by
    intro ρ ρ0 ρG h
    refine (pow_le_pow_left₀ y0 h 2).trans ?_
    rw [mul_pow, mul_comm (ρ^2)]
    exact mul_le_mul_of_nonneg_left ρG (sq_nonneg _)
  -- from the numbers `x ≥ A/B`, `z ≥ 2(1-d)`
  have ratio : ∀ x z ρ : ℝ, A ≤ x * B → 2 * (n + b) ≤ z → 0 ≤ ρ → ρ ≤ 1 → 0.88 * x + z ≤ ρ * (0.88 * x + 2) →
      0.88 * A + 2 * (n + b) * B ≤ ρ * (0.88 * A + 2 * B) := by
    intro x z ρ Ax hz ρ0 ρ1 h
    have h1 := mul_le_mul_of_nonneg_right h B0.le
    have h2 := mul_le_mul_of_nonneg_right hz B0.le
    have h3 := mul_le_mul_of_nonneg_left Ax (show 0 ≤ 0.88 * (1 - ρ) by linarith)
    linarith
  rcases le_or_gt q 0.10 with c1 | c1
  · set ρ := (4 * n + 0.230) / 2.230 with hρ
    have ρ0 : 0 ≤ ρ := div_nonneg (by linarith) (by norm_num)
    have ρ1 : ρ ≤ 1 := by rw [hρ, div_le_one (by norm_num)]; linarith
    refine fin ρ ρ0 (le_trans ?_ Gn) (ratio 0.2613 (4*n) ρ ?_ (by linarith) ρ0 ρ1 ?_)
    · rw [hρ, div_pow, div_le_iff₀ (by norm_num)]
      nlinarith only [n0, n1, mul_nonneg (sub_nonneg.2 n0) (sub_nonneg.2 n1)]
    · exact AqB.trans (mul_le_mul_of_nonneg_right (by linarith) B0.le)
    · have h1 : ρ * 2.230 = 4*n + 0.230 := by rw [hρ]; exact div_mul_cancel₀ _ (by norm_num)
      linarith
  rcases le_or_gt 0.40 P with c2 | c2
  · have x : A ≤ 0.176 * B := by
      refine A2.trans ?_
      have h1 := mul_le_mul n1 c q0.le (by norm_num : (0:ℝ) ≤ 0.10)
      linarith
    refine fin 0.2576 (by norm_num) (le_trans (by norm_num) (n0.trans Gn))
      (ratio 0.176 0.40 0.2576 x (by linarith) (by norm_num) (by norm_num) (by norm_num))
  · have wl : w ≤ 1.2916 * P := by
      have r := s10t_rp q0 (by norm_num : (0:ℝ) < 1.2916) (le_trans (by norm_num : (1:ℝ) ≤ 0.10 * 1.2916^9)
        (mul_le_mul_of_nonneg_right c1.le (by norm_num)))
      have := mul_le_mul_of_nonneg_left r P0.le
      linarith [H.wP]
    have l : 0.482 ≤ 1 - w := by linarith
    have k := s10t_kN Hp (N := 1.15) (by norm_num) (s10t_M115 Hp).1
    have g : 0.419 * q ≤ 1 - u := by
      have eq : q/1.15 = q * (20/23) := by ring
      rw [eq, show u - w = (1 - w) - (1 - u) by ring] at k
      have h1 : (1 - w) * (q * (20/23)) ≤ (1 - u) * (1 - q * (20/23)) := by linarith
      have h2 := mul_le_mul_of_nonneg_right l (show 0 ≤ q * (20/23) by linarith)
      have h3 := mul_le_mul_of_nonneg_left (show 1 - q * (20/23) ≤ 1 by linarith) (show 0 ≤ 1 - u by linarith)
      linarith
    set ρ := (0.40 + 2.30 * q) / (2 + 2.30 * q) with hρ
    have den : 0 < 2 + 2.30 * q := by linarith
    have ρ0 : 0 ≤ ρ := div_nonneg (by linarith) den.le
    have ρ1 : ρ ≤ 1 := by rw [hρ, div_le_one den]; linarith
    refine fin ρ ρ0 ?_ (ratio (2.613*q) 0.40 ρ AqB (by linarith) ρ0 ρ1 ?_)
    · have h1 : ρ^2 ≤ 0.04 + 0.46 * q := by
        rw [hρ, div_pow, div_le_iff₀ (pow_pos den 2)]
        nlinarith only [c1, c, mul_nonneg (sub_nonneg.2 c1.le) (sub_nonneg.2 c), mul_nonneg q0.le q0.le,
          mul_nonneg (mul_nonneg q0.le q0.le) (sub_nonneg.2 c1.le)]
      linarith
    · have h1 : ρ * (2 + 2.30 * q) = 0.40 + 2.30 * q := by rw [hρ]; exact div_mul_cancel₀ _ den.ne'
      have h2 := mul_le_mul_of_nonneg_left ρ1 q0.le
      linarith

/-- the squares at `q ≥ .35` -/
lemma s10t_squares2 {a b q P u w M Mb A B : ℝ} (H : s10t_Ta a b q P u w M Mb) (c : 0.35 < q) (P4 : P ≤ 0.40)
    (A2 : A ≤ 2.01 * (1-a) * q) (A1 : 1.97 * (1-a) * q ≤ A) (B1 : P ≤ B) :
    3.46 * P^2 ≤ (0.88 * A + 2 * B)^2 - (0.88 * A + 2 * B - 2 * (a - b) * B)^2 / (1 - a + (1 - u)) := by
  have Hp := H.tos10t_Tp
  obtain ⟨n0, n1, b1⟩ := s10t_n Hp
  set n := 1 - a with hn
  have u1 := H.u1
  have wu := H.wu
  have q0 := H.q0
  have q4 := H.q4
  have P0 := H.P0
  have bn := H.bn
  rw [← hn] at bn
  have b0 := H.b0
  set G := n + (1 - u) with hG
  have G0 : 0 < G := by linarith
  have A0 : 0 ≤ A := le_trans (mul_nonneg (mul_nonneg (by norm_num) (by linarith)) q0.le) A1
  have B0 : 0 < B := lt_of_lt_of_le P0 B1
  have nP : n ≤ 1.30 * P := by
    have := H.pP; rw [← hn, div_le_iff₀ (by norm_num)] at this; linarith
  have R := s10t_MR Hp c.le
  have M2h := (s10t_M2 Hp c.le).2.2 P4
  have k := s10t_kN Hp (N := 1.079) (by norm_num) M2h
  have g : (1 - 1.125 * P) * 0.48 ≤ 1 - u := by
    have eq : q/1.079 = q * (1000/1079) := by ring
    rw [eq, show u - w = (1 - w) - (1 - u) by ring] at k
    have h1 : (1 - w) * (q * (1000/1079)) ≤ (1 - u) * (1 - q * (1000/1079)) := by linarith
    have l : 1 - 1.125 * P ≤ 1 - w := by linarith [R.1]
    have h2 := mul_le_mul_of_nonneg_right l (show 0 ≤ q * (1000/1079) by linarith)
    have h3 : (1 - u) * (1 - q * (1000/1079)) ≤ (1 - u) * 0.67563 :=
      mul_le_mul_of_nonneg_left (by linarith) (by linarith)
    have h4 := mul_le_mul_of_nonneg_left (show 0.32437 ≤ q * (1000/1079) by linarith) (show 0 ≤ 1 - 1.125 * P by linarith)
    linarith
  have d : 1 - (a - b) = n + b := by rw [hn]; ring
  have e : 0.88 * A + 2 * B - 2 * (a - b) * B = 0.88 * A + 2 * (n + b) * B := by rw [← d]; ring
  rw [e]
  have y0 : 0 ≤ 0.88 * A + 2 * (n + b) * B := by
    have := mul_nonneg (show 0 ≤ 2 * (n + b) by linarith) B0.le
    linarith
  have y1 : 0.88 * A + 2 * (n + b) * B ≤ 0.88 * A + 0.40 * B := by
    have := mul_le_mul_of_nonneg_right (show 2 * (n + b) ≤ 0.40 by linarith) B0.le
    linarith
  -- `x = A / B`
  set x := A / B with hx
  have x0 : 0 ≤ x := div_nonneg A0 B0.le
  have Ax : A = x * B := by rw [hx, div_mul_cancel₀ _ B0.ne']
  have final : ∀ G0' X : ℝ, 0 < G0' → G0' ≤ G → x ≤ X →
      3.46 ≤ (2 + 0.88 * x)^2 - (0.40 + 0.88 * x)^2 / G0' →
      3.46 * P^2 ≤ (0.88 * A + 2 * B)^2 - (0.88 * A + 2 * (n + b) * B)^2 / G := by
    intro G0' X g0 gG _ h
    have s1 : (0.88 * A + 2 * (n + b) * B)^2 / G ≤ (0.88 * A + 0.40 * B)^2 / G0' :=
      div_le_div₀ (sq_nonneg _) (pow_le_pow_left₀ y0 y1 2) g0 gG
    have e2 : (0.88 * A + 2 * B)^2 - (0.88 * A + 0.40 * B)^2 / G0'
        = B^2 * ((2 + 0.88 * x)^2 - (0.40 + 0.88 * x)^2 / G0') := by
      rw [Ax]; ring
    have s2 := mul_le_mul_of_nonneg_left h (sq_nonneg B)
    have s3 : P^2 ≤ B^2 := pow_le_pow_left₀ P0.le B1 2
    linarith
  have conc : ∀ G0' X : ℝ, 0 < G0' → G0' ≤ 1 → x ≤ X →
      3.46 ≤ 4 - 0.16 / G0' → 3.46 ≤ (2 + 0.88 * X)^2 - (0.40 + 0.88 * X)^2 / G0' →
      3.46 ≤ (2 + 0.88 * x)^2 - (0.40 + 0.88 * x)^2 / G0' := by
    intro G0' X g0 g1 xX h0 hX
    have E : ∀ y : ℝ, (2 + 0.88 * y)^2 - (0.40 + 0.88 * y)^2 / G0' - 3.46
        = ((2 + 0.88 * y)^2 * G0' - (0.40 + 0.88 * y)^2 - 3.46 * G0') / G0' := by
      intro y; have := g0.ne'; field_simp <;> ring
    have E0 : 4 - 0.16 / G0' - 3.46 = (4 * G0' - 0.16 - 3.46 * G0') / G0' := by have := g0.ne'; field_simp <;> ring
    have a0 : 0 ≤ 4 * G0' - 0.16 - 3.46 * G0' := by
      have : 0 ≤ (4 * G0' - 0.16 - 3.46 * G0') / G0' := by rw [← E0]; linarith
      exact (div_nonneg_iff.1 this).elim (fun h => h.1) (fun h => absurd h.2 (not_le.2 g0))
    have aX : 0 ≤ (2 + 0.88 * X)^2 * G0' - (0.40 + 0.88 * X)^2 - 3.46 * G0' := by
      have : 0 ≤ ((2 + 0.88 * X)^2 * G0' - (0.40 + 0.88 * X)^2 - 3.46 * G0') / G0' := by rw [← E]; linarith
      exact (div_nonneg_iff.1 this).elim (fun h => h.1) (fun h => absurd h.2 (not_le.2 g0))
    have ax : 0 ≤ (2 + 0.88 * x)^2 * G0' - (0.40 + 0.88 * x)^2 - 3.46 * G0' := by
      rcases eq_or_lt_of_le (x0.trans xX) with h | h
      · have : x = 0 := le_antisymm (by linarith) x0
        rw [this]; norm_num; linarith
      have key : X * ((2 + 0.88 * x)^2 * G0' - (0.40 + 0.88 * x)^2 - 3.46 * G0')
          = (X - x) * (4 * G0' - 0.16 - 3.46 * G0')
            + x * ((2 + 0.88 * X)^2 * G0' - (0.40 + 0.88 * X)^2 - 3.46 * G0')
            + 0.88^2 * (1 - G0') * x * X * (X - x) := by ring
      have t1 := mul_nonneg (sub_nonneg.2 xX) a0
      have t2 := mul_nonneg x0 aX
      have t3 : 0 ≤ 0.88^2 * (1 - G0') * x * X * (X - x) :=
        mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (by linarith)) x0) h.le) (sub_nonneg.2 xX)
      exact nonneg_of_mul_nonneg_right (by linarith) h
    have : 0 ≤ (2 + 0.88 * x)^2 - (0.40 + 0.88 * x)^2 / G0' - 3.46 := by
      rw [E]; exact div_nonneg ax g0.le
    linarith
  rcases le_or_gt P 0.20 with c2 | c2
  · have G4 : 0.44 ≤ G := by linarith
    have X : x ≤ 1.093 := by
      rw [hx, div_le_iff₀ B0]
      refine A2.trans ?_
      have h1 := mul_le_mul nP q4 q0.le (by linarith : (0:ℝ) ≤ 1.30 * P)
      linarith
    exact final 0.44 1.093 (by norm_num) G4 X (conc 0.44 1.093 (by norm_num) (by norm_num) X (by norm_num) (by norm_num))
  · have G3 : 0.334 ≤ G := by linarith
    have X : x ≤ 0.421 := by
      rw [hx, div_le_iff₀ B0]
      refine A2.trans ?_
      have h1 := mul_le_mul n1 q4 q0.le (by norm_num : (0:ℝ) ≤ 0.10)
      linarith
    exact final 0.334 0.421 (by norm_num) G3 X (conc 0.334 0.421 (by norm_num) (by norm_num) X (by norm_num) (by norm_num))

/-- (3) from the numbers: `t` bounds `n²/P` -/
lemma s10t_T3 {n q P F ξ t : ℝ} (P0 : 0 < P) (ξ0 : 0 < ξ) (ht : n^2 ≤ t * P) (h : 3.09 * q^2 * t < F * ξ) :
    3.09 * (n*q)^2 < F * (P * ξ) := by
  have h1 := mul_le_mul_of_nonneg_left ht (show 0 ≤ 3.09 * q^2 from mul_nonneg (by norm_num) (sq_nonneg _))
  have h2 := mul_lt_mul_of_pos_right h P0
  have e1 : 3.09 * (n*q)^2 = 3.09 * q^2 * n^2 := by ring
  have e2 : F * (P * ξ) = F * ξ * P := by ring
  have e3 : 3.09 * q^2 * (t * P) = 3.09 * q^2 * t * P := by ring
  linarith

end
end Smol1
