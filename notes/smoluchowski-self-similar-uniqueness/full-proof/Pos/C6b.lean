import Pos.C67
/-! C6, the upper part of the weight: (6) suffices (PAPER.md 4004-4042). -/
open MeasureTheory Set Filter Topology Real Bio.smoluchowski_self_similar_uniqueness
namespace Smol1
noncomputable section

/-- `J_i(a) ≤ J_1(a) ≤ .254`, and `-H_a' < .26` on `[.45, .5]` -/
lemma c6_Hdiff {a σ : ℝ} (al : 0.82 ≤ a) (au : a ≤ 0.85) (sl : 0.45 ≤ σ) (su : σ ≤ 0.5) :
    Hs a σ / a ≤ Hs a 0.5 / a + 0.26 * (0.5 - σ) := by
  have a0 : 0 < a := by linarith only [al]
  have a1 : a < 1 := by linarith only [au]
  have J1 : Jc a 1 ≤ 0.254 := by
    rw [Jc_succ a a0.ne' 0]
    norm_num
    nlinarith only [al, au]
  have Jm : ∀ i : ℕ, hc a (i + 1) ≤ 0.254 * a := by
    intro i
    have h : Jc a (i + 1) ≤ Jc a 1 := by
      induction i with
      | zero => exact le_rfl
      | succ n ih => exact (Jc_succ_le a0 a1 (n + 1)).trans ih
    have := h.trans J1
    unfold Jc at this
    rwa [div_le_iff₀ a0] at this
  have D0 : 0 ≤ 0.5 - σ := by linarith only [su]
  have sum : ∀ n : ℕ, ∑ i ∈ Finset.range (n + 1), 1 / ((i:ℝ) + 1.45) ^ 2
      ≤ 1 / 1.45 ^ 2 + 1 / 1.95 - 1 / ((n:ℝ) + 1.95) := by
    intro n
    induction n with
    | zero => norm_num
    | succ n ih =>
      rw [Finset.sum_range_succ]
      have n0 := n.cast_nonneg (α := ℝ)
      have p1 : (0:ℝ) < n + 1.95 := by linarith only [n0]
      have p2 : (0:ℝ) < n + 1 + 1.95 := by linarith only [n0]
      have step : 1 / (((n+1:ℕ):ℝ) + 1.45) ^ 2 ≤ 1 / ((n:ℝ) + 1.95) - 1 / ((n:ℝ) + 1 + 1.95) := by
        have e : 1 / ((n:ℝ) + 1.95) - 1 / ((n:ℝ) + 1 + 1.95) = 1 / (((n:ℝ) + 1.95) * ((n:ℝ) + 1 + 1.95)) := by
          have := p1.ne'
          have := p2.ne'
          field_simp; ring
        rw [e]
        refine one_div_le_one_div_of_le (mul_pos p1 p2) ?_
        push_cast
        linarith only [n0]
      have e : (((n+1:ℕ):ℝ) + 1.95) = (n:ℝ) + 1 + 1.95 := by push_cast; ring
      rw [e]
      linarith only [ih, step]
  have main : Hs a σ - Hs a 0.5 ≤ 0.254 * a * (0.5 - σ) * 0.99 := by
    have s1 := Hs_summable a0 a1 (y := σ) (by linarith only [sl])
    have s2 := Hs_summable a0 a1 (y := 0.5) (by norm_num)
    unfold Hs
    rw [← s1.tsum_sub s2]
    refine Real.tsum_le_of_sum_range_le (fun i => ?_) (fun n => ?_)
    · have i0 := i.cast_nonneg (α := ℝ)
      have h := (hc_pos a0 a1 (i + 1)).le
      refine sub_nonneg.2 (div_le_div_of_nonneg_left h (by linarith only [i0, sl]) (by linarith only [su]))
    have term : ∀ i ∈ Finset.range n, hc a (i + 1) / (i + 1 + σ) - hc a (i + 1) / (i + 1 + 0.5)
        ≤ 0.254 * a * (0.5 - σ) * (1 / ((i:ℝ) + 1.45) ^ 2) := by
      intro i _
      have i0 := i.cast_nonneg (α := ℝ)
      have p1 : (0:ℝ) < i + 1 + σ := by linarith only [i0, sl]
      have p2 : (0:ℝ) < i + 1 + 0.5 := by linarith only [i0]
      have p3 : (0:ℝ) < i + 1.45 := by linarith only [i0]
      have e : hc a (i + 1) / (i + 1 + σ) - hc a (i + 1) / (i + 1 + 0.5)
          = hc a (i + 1) * (0.5 - σ) * (1 / ((i + 1 + σ) * (i + 1 + 0.5))) := by
        have := p1.ne'
        have := p2.ne'
        field_simp; ring
      rw [e]
      refine mul_le_mul (mul_le_mul_of_nonneg_right (Jm i) D0) ?_ (by positivity)
        (mul_nonneg (mul_nonneg (by norm_num) a0.le) D0)
      refine one_div_le_one_div_of_le (pow_pos p3 2) ?_
      rw [sq]
      exact mul_le_mul (by linarith only [sl]) (by linarith only []) p3.le p1.le
    refine (Finset.sum_le_sum term).trans ?_
    rw [← Finset.mul_sum]
    refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg (mul_nonneg (by norm_num) a0.le) D0)
    have mono : ∑ i ∈ Finset.range n, 1 / ((i:ℝ) + 1.45) ^ 2 ≤ ∑ i ∈ Finset.range (n + 1), 1 / ((i:ℝ) + 1.45) ^ 2 :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (Nat.le_succ n)) (fun i _ _ => by positivity)
    have n0 := n.cast_nonneg (α := ℝ)
    have : 0 ≤ 1 / ((n:ℝ) + 1.95) := one_div_nonneg.2 (by linarith only [n0])
    refine mono.trans ((sum n).trans ?_)
    have c : (1:ℝ) / 1.45 ^ 2 + 1 / 1.95 ≤ 0.99 := by norm_num
    linarith only [this, c]
  have : Hs a σ / a - Hs a 0.5 / a ≤ 0.26 * (0.5 - σ) := by
    rw [← sub_div, div_le_iff₀ a0]
    have p := mul_nonneg D0 a0.le
    linarith only [main, p]
  linarith only [this]

/-- the case `J ≥ 0` -/
lemma c6_pos {b E q t H C1 S AA J : ℝ} (bl : 0.09 ≤ b) (bu : b ≤ 0.13) (E0 : 0 ≤ E) (E1 : E ≤ 0.03)
    (ql : 0.37 ≤ q) (qu : q ≤ 0.4204) (tu : t ≤ 0.674 - 2.38 * E) (H1 : H ≤ 1.154 + 1.50 * E)
    (C11 : C1 ≤ 2 * J + 0.001) (Ju : 2 * J ≤ 0.255 + 1.40 * E - 2.652 * b) (S1 : 0.90 * q - 0.333 ≤ S)
    (A1 : 1.096 ≤ AA) :
    q * C1 < AA * (0.35 - E - b + (0.15 + E) / 2 + S) - q * (t + (0.35 - E - b) * H) := by
  have q0 : 0 ≤ q := by linarith only [ql]
  have D0 : 0 ≤ 0.35 - E - b := by linarith only [E1, bu]
  have DH := mul_le_mul_of_nonneg_left H1 D0
  have cost : t + (0.35 - E - b) * H + C1
      ≤ 0.674 - 2.38 * E + (0.35 - b - E) * (1.154 + 1.50 * E) + 0.255 + 1.40 * E - 2.652 * b + 0.001 := by
    linarith only [tu, DH, C11, Ju]
  have m := mul_le_mul_of_nonneg_left cost q0
  have X0 : 0 ≤ 0.425 - E / 2 - b + (0.90 * q - 0.333) := by linarith only [ql, E1, bu]
  have X1 : 0.425 - E / 2 - b + (0.90 * q - 0.333) ≤ 0.35 - E - b + (0.15 + E) / 2 + S := by linarith only [S1]
  have mA := mul_le_mul A1 X1 X0 (le_trans (by norm_num) A1)
  have mono : 0 ≤ (b - 0.09) * (q * (1.154 + 1.50 * E + 2.652) - 1.096) := by
    refine mul_nonneg (sub_nonneg.2 bl) ?_
    have := mul_le_mul ql (show 3.806 ≤ 1.154 + 1.50 * E + 2.652 by linarith only [E0]) (by norm_num) q0
    linarith only [this]
  have at09 : q * (0.99136 - 1.744 * E) < 1.096 * (0.002 + 0.90 * q - 0.50 * E) := by
    have k := mul_nonneg E0 (show 0 ≤ 1.744 * q - 0.548 by linarith only [ql])
    linarith only [k, qu]
  have sq0 : 0 ≤ q * E ^ 2 := mul_nonneg q0 (sq_nonneg _)
  linear_combination m + mA + mono + at09 + 1.5 * sq0

/-- the case `J ≤ 0` -/
lemma c6_neg {E q t H C1 S AA D Δ : ℝ} (E0 : 0 ≤ E) (E1 : E ≤ 0.03) (Δ0 : 0 ≤ Δ)
    (ql : 0.37 ≤ q) (qu : q ≤ 0.4204) (tu : t ≤ 0.674 - 2.38 * E) (H1 : H ≤ 1.154 + 1.50 * E + 0.26 * Δ)
    (C11 : C1 ≤ 0.001) (S1 : 0.90 * q - 0.333 ≤ S) (A1 : 1.096 ≤ AA)
    (D1 : 0.2522 - 1.70 * E + 0.18 * Δ ≤ D) (D2 : D ≤ 0.31) :
    q * C1 < AA * (D + (0.15 + E) / 2 + S) - q * (t + D * H) := by
  have q0 : 0 ≤ q := by linarith only [ql]
  have D0 : 0 ≤ D := by linarith only [D1, E1, Δ0]
  have DH := mul_le_mul_of_nonneg_left H1 D0
  have cost : t + D * H + C1 ≤ 0.674 - 2.38 * E + D * (1.154 + 1.50 * E + 0.26 * Δ) + 0.001 := by
    linarith only [tu, DH, C11]
  have m := mul_le_mul_of_nonneg_left cost q0
  have X0 : 0 ≤ D + (0.075 + E / 2) + (0.90 * q - 0.333) := by linarith only [D0, ql, E0]
  have X1 : D + (0.075 + E / 2) + (0.90 * q - 0.333) ≤ D + (0.15 + E) / 2 + S := by linarith only [S1]
  have mA := mul_le_mul A1 X1 X0 (le_trans (by norm_num) A1)
  -- the coefficient of `D` exceeds `.59`
  have coef : 0.59 ≤ 1.096 - q * (1.154 + 1.50 * E) := by
    have := mul_le_mul qu (show 1.154 + 1.50 * E ≤ 1.199 by linarith only [E1]) (by linarith only [E0]) (by norm_num)
    linarith only [this]
  have extra : q * (0.26 * Δ * D) ≤ 0.59 * (0.18 * Δ) := by
    have h1 := mul_le_mul qu D2 D0 (by norm_num)
    have h2 := mul_le_mul_of_nonneg_left h1 (show 0 ≤ 0.26 * Δ by linarith only [Δ0])
    linarith only [h2, Δ0]
  have grow : (0.2522 - 1.70 * E + 0.18 * Δ - D) * (1.096 - q * (1.154 + 1.50 * E)) ≤ 0 :=
    mul_nonpos_of_nonpos_of_nonneg (by linarith only [D1]) (by linarith only [coef])
  have g2 : 0.59 * (0.18 * Δ) ≤ (1.096 - q * (1.154 + 1.50 * E)) * (0.18 * Δ) :=
    mul_le_mul_of_nonneg_right coef (by linarith only [Δ0])
  have final : q * (0.9661 - 3.96 * E) < 1.096 * (-0.0058 + 0.90 * q - 1.20 * E) := by
    have k := mul_nonneg (sub_nonneg.2 ql) (show 0 ≤ 0.9864 - 0.9661 + 3.96 * E by linarith only [E0])
    linarith only [k, E0, E1]
  have low : q * (0.674 - 2.38 * E + (0.2522 - 1.70 * E) * (1.154 + 1.50 * E) + 0.001) ≤ q * (0.9661 - 3.96 * E) := by
    refine mul_le_mul_of_nonneg_left ?_ q0
    have : 0 ≤ E ^ 2 := sq_nonneg _
    linarith only [this, E0]
  linear_combination m + mA + grow + g2 + extra + low + final

/-- `D` on the half shift with `-.002 ≤ J` -/
lemma c6_Dhalf {a d z k : ℝ} (al : 0.82 ≤ a) (au : a ≤ 0.85) (hk : k = 1 - d) (hz : z = d * (1 - a ^ 2) / a)
    (J : -0.002 ≤ z - k) : 0.2522 - 1.70 * (0.85 - a) ≤ d - 0.5 := by
  have a0 : 0 < a := by linarith only [al]
  have al0 := mul_nonneg (sub_nonneg.2 al) (sub_nonneg.2 au)
  have e : z - k = (d * (a + 1 - a ^ 2) - a) / a := by rw [hz, hk]; field_simp; ring
  rw [e, le_div_iff₀ a0] at J
  have key : (0.7522 - 1.70 * (0.85 - a)) * (a + 1 - a ^ 2) ≤ 0.998 * a := by
    nlinarith only [al, au, al0, mul_nonneg al0 a0.le]
  have c0 : 0 < a + 1 - a ^ 2 := by nlinarith only [al, au]
  have : 0.7522 - 1.70 * (0.85 - a) ≤ d := by
    refine le_of_mul_le_mul_right ?_ c0
    linarith only [J, key]
  linarith only [this]

/-- `D` for the rank-one choice: the chord at `t = .6735` -/
lemma c6_Drank {a t σ D : ℝ} (al : 0.82 ≤ a) (au : a ≤ 0.85) (ht : t = 1 - (1 / a - a)) (tl : 0.60 ≤ t)
    (tu : t ≤ 0.674) (sl : 0.45 ≤ σ) (su : σ ≤ 0.5) (hD : D * (1 - t * (1 - σ)) = t * σ * (1 - σ)) :
    0.2522 - 1.70 * (0.85 - a) + 0.18 * (0.5 - σ) ≤ D := by
  have a0 : 0 < a := by linarith only [al]
  have al0 := mul_nonneg (sub_nonneg.2 al) (sub_nonneg.2 au)
  have drop : 0.6735 - t ≤ 2.50 * (0.85 - a) := by
    have i : 2.50 * (0.85 - a) - (0.6735 - t) = (a * (2.50 * (0.85 - a) - 0.6735 + 1 + a) - 1) / a := by
      rw [ht]; field_simp; ring
    have : 0 ≤ (a * (2.50 * (0.85 - a) - 0.6735 + 1 + a) - 1) / a := by
      refine div_nonneg ?_ a0.le
      nlinarith only [al, au, al0]
    linarith only [i, this]
  have den : ∀ τ : ℝ, 0 ≤ τ → τ ≤ 0.674 → 0.629 ≤ 1 - τ * (1 - σ) := by
    intro τ τ0 τ1
    have := mul_le_mul τ1 (show 1 - σ ≤ 0.55 by linarith only [sl]) (by linarith only [su]) (by norm_num)
    linarith only [this]
  have d1 := den t (by linarith only [tl]) tu
  have d2 := den 0.6735 (by norm_num) (by norm_num)
  obtain ⟨D0, hD0⟩ : ∃ x, x = 0.6735 * σ * (1 - σ) / (1 - 0.6735 * (1 - σ)) := ⟨_, rfl⟩
  have eD0 : D0 * (1 - 0.6735 * (1 - σ)) = 0.6735 * σ * (1 - σ) := by
    rw [hD0, div_mul_cancel₀]; linarith only [d2]
  have chord : 0.2537 + 0.18 * (0.5 - σ) ≤ D0 := by
    refine le_of_mul_le_mul_right ?_ (show 0 < 1 - 0.6735 * (1 - σ) by linarith only [d2])
    rw [eD0]
    have := mul_nonneg (sub_nonneg.2 sl) (sub_nonneg.2 su)
    nlinarith only [this, sl, su]
  -- `∂_t D ≤ .25 / .629²`
  have cost : D0 - D ≤ 1.70 * (0.85 - a) := by
    have s4 : σ * (1 - σ) ≤ 0.25 := by nlinarith only [sq_nonneg (σ - 0.5)]
    have s0 : 0 ≤ σ * (1 - σ) := mul_nonneg (by linarith only [sl]) (by linarith only [su])
    have key : (D0 - D) * ((1 - 0.6735 * (1 - σ)) * (1 - t * (1 - σ))) = σ * (1 - σ) * (0.6735 - t) := by
      linear_combination (1 - t * (1 - σ)) * eD0 - (1 - 0.6735 * (1 - σ)) * hD
    have prod : 0.3956 ≤ (1 - 0.6735 * (1 - σ)) * (1 - t * (1 - σ)) := by
      have := mul_le_mul d2 d1 (by norm_num) (by linarith only [d2])
      linarith only [this]
    have E0 : 0 ≤ 0.85 - a := by linarith only [au]
    have rhs : σ * (1 - σ) * (0.6735 - t) ≤ 0.25 * (2.50 * (0.85 - a)) :=
      (mul_le_mul_of_nonneg_left drop s0).trans (mul_le_mul_of_nonneg_right s4 (by linarith only [E0]))
    rcases le_or_gt (D0 - D) 0 with h | h
    · linarith only [h, E0]
    have := mul_le_mul_of_nonneg_left prod h.le
    linarith only [this, key, rhs, E0]
  linarith only [chord, cost]

end
end Smol1
