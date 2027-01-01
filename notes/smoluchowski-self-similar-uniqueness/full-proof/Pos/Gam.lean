import Pos.Gam1
/-! Gamma bounds and the paired-loss lemmas (PAPER.md 681-795). -/
open MeasureTheory Set Filter Topology Real Bio.smoluchowski_self_similar_uniqueness
namespace Smol1
noncomputable section

/-! ### Gamma -/
def lG (x : ℝ) : ℝ := log (Gamma x)
lemma lG_conv : ConvexOn ℝ (Ioi 0) lG := Real.convexOn_log_Gamma
lemma lG_succ {x : ℝ} (x0 : 0 < x) : lG (x + 1) = lG x + log x := by
  rw [lG, lG, Gamma_add_one x0.ne', log_mul x0.ne' (Gamma_pos_of_pos x0).ne', add_comm]
lemma lG_step_le {p d : ℝ} (p0 : 0 < p) (d0 : 0 ≤ d) : lG (p + d) - lG p ≤ d * log (p + d) := by
  rcases d0.eq_or_lt with h | d0
  · simp [← h]
  have h := lG_conv.slope_mono_adjacent (x := p) (y := p + d) (z := p + d + 1) p0 (show 0 < p + d + 1 by linarith)
    (by linarith) (by linarith)
  rw [lG_succ (by linarith : 0 < p + d)] at h
  rw [show p + d - p = d by ring, show p + d + 1 - (p + d) = 1 by ring, div_one, add_sub_cancel_left,
    div_le_iff₀ d0] at h
  linarith
lemma le_lG_step {p d : ℝ} (p1 : 1 < p) (d0 : 0 ≤ d) : d * log (p - 1) ≤ lG (p + d) - lG p := by
  rcases d0.eq_or_lt with h | d0
  · simp [← h]
  have h := lG_conv.slope_mono_adjacent (x := p - 1) (y := p) (z := p + d) (show 0 < p - 1 by linarith)
    (show 0 < p + d by linarith) (by linarith) (by linarith)
  have e := lG_succ (show 0 < p - 1 by linarith)
  rw [sub_add_cancel] at e
  rw [show p - (p - 1) = 1 by ring, div_one, e, add_sub_cancel_left, show p + d - p = d by ring,
    le_div_iff₀ d0] at h
  linarith
lemma lG_shift {x d : ℝ} (x0 : 0 < x) (d0 : 0 ≤ d) (n : ℕ) :
    lG (x + n + d) - lG (x + n) = lG (x + d) - lG x + ∑ i ∈ Finset.range n, log (1 + d / (x + i)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have p : 0 < x + n := by positivity
    have e : log (1 + d / (x + n)) = log (x + n + d) - log (x + n) := by
      rw [← log_div (by positivity) p.ne', add_div, div_self p.ne']
    rw [Finset.sum_range_succ, e, Nat.cast_succ, show x + ((n:ℝ) + 1) + d = (x + n + d) + 1 by ring,
      show x + ((n:ℝ) + 1) = (x + n) + 1 by ring, lG_succ p, lG_succ (by positivity)]
    linarith
/-- upper slope of `log Γ`, after `n` recurrences -/
lemma lG_diff_le {x d : ℝ} (x0 : 0 < x) (d0 : 0 ≤ d) (n : ℕ) :
    lG (x + d) - lG x ≤ d * log (x + n + d) - ∑ i ∈ Finset.range n, 2 * d / (2 * (x + i) + d) := by
  have h := lG_step_le (p := x + n) (by positivity) d0
  rw [lG_shift x0 d0] at h
  have : ∑ i ∈ Finset.range n, 2 * d / (2 * (x + i) + d) ≤ ∑ i ∈ Finset.range n, log (1 + d / (x + i)) := by
    refine Finset.sum_le_sum fun i _ => ?_
    have p : 0 < x + i := by positivity
    refine le_trans (le_of_eq ?_) (le_log_one_add_of_nonneg (div_nonneg d0 p.le))
    rw [eq_comm]; field_simp; ring
  linarith
lemma le_lG_diff {x d : ℝ} (x0 : 0 < x) (d0 : 0 ≤ d) (n : ℕ) (h1 : 1 < x + n) :
    d * log (x + n - 1) - ∑ i ∈ Finset.range n, d / (x + i) ≤ lG (x + d) - lG x := by
  have h := le_lG_step h1 d0
  rw [lG_shift x0 d0] at h
  have : ∑ i ∈ Finset.range n, log (1 + d / (x + i)) ≤ ∑ i ∈ Finset.range n, d / (x + i) := by
    refine Finset.sum_le_sum fun i _ => ?_
    have p : 0 < x + i := by positivity
    have := log_le_sub_one_of_pos (show 0 < 1 + d / (x + i) by positivity)
    linarith
  linarith
lemma Gamma_le_one {x : ℝ} (h1 : 1 ≤ x) (h2 : x ≤ 2) : Gamma x ≤ 1 := by
  have h := convexOn_Gamma.2 (show (1:ℝ) ∈ Ioi 0 by norm_num) (show (2:ℝ) ∈ Ioi 0 by norm_num)
    (show (0:ℝ) ≤ 2 - x by linarith) (show (0:ℝ) ≤ x - 1 by linarith) (by ring)
  simp only [smul_eq_mul, Gamma_one, Gamma_two, mul_one] at h
  rw [show 2 - x + (x - 1) * 2 = x by ring] at h
  linarith
lemma Gamma32 : 0.886225 ≤ Gamma (3/2) ∧ Gamma (3/2) ≤ 0.8863 := by
  have e : Gamma (3/2) = √π / 2 := by
    rw [show (3/2 : ℝ) = 1/2 + 1 by norm_num, Gamma_add_one (by norm_num), Gamma_one_half_eq]; ring
  have h1 : (1.77245:ℝ) ≤ √π := by
    rw [le_sqrt (by norm_num) pi_pos.le]; nlinarith [pi_gt_d6]
  have h2 : √π ≤ 1.7726 := by
    rw [sqrt_le_left (by norm_num)]; linarith [pi_lt_d4]
  rw [e]; constructor <;> linarith
lemma log_le_of {y c k : ℝ} (y0 : 0 < y) (n : ℕ) (r : ℝ) (hc : c = n + r) (r0 : 0 ≤ r)
    (hk : k = 2.7182818283 ^ n * (1 + r + r ^ 2 / 2 + r ^ 3 / 6 + r ^ 4 / 24)) (h : y ≤ k) : log y ≤ c := by
  rw [log_le_iff_le_exp y0, hc, exp_add, ← mul_one (n:ℝ), exp_nat_mul]
  refine h.trans (hk.le.trans (mul_le_mul ?_ (le_trans (le_of_eq ?_) (sum_le_exp_of_nonneg r0 5)) (by positivity) (by positivity)))
  · exact pow_le_pow_left₀ (by norm_num) exp_one_gt_d9.le n
  · norm_num [Finset.sum_range_succ, Nat.factorial]
lemma Gamma_ge {x : ℝ} (h1 : 1.45 ≤ x) (h2 : x ≤ 1.65) : 0.884 ≤ Gamma x := by
  have G := Gamma32
  have x0 : 0 < x := by linarith
  have key : -0.0025 ≤ lG x - lG (3/2) := by
    rcases le_total (3/2) x with h | h
    · have := le_lG_diff (x := 3/2) (d := x - 3/2) (by norm_num) (by linarith) 20 (by norm_num)
      rw [add_sub_cancel] at this
      have l : (3.015:ℝ) ≤ log 20.5 := by
        rw [le_log_iff_exp_le (by norm_num), show (3.015:ℝ) = (3:ℕ) * 1 + 0.015 by norm_num, exp_add, exp_nat_mul]
        have a : exp 1 ^ 3 ≤ 2.7182818286 ^ 3 := pow_le_pow_left₀ (exp_pos 1).le exp_one_lt_d9.le 3
        have b : exp 0.015 ≤ 1.01512 := by
          have := exp_bound' (x := 0.015) (by norm_num) (by norm_num) (n := 3) (by norm_num)
          refine this.trans ?_
          norm_num [Finset.sum_range_succ, Nat.factorial]
        exact (mul_le_mul a b (exp_pos _).le (by norm_num)).trans (by norm_num)
      have s : ∑ i ∈ Finset.range 20, (x - 3/2) / (3/2 + (i:ℝ)) ≤ (x - 3/2) * 3.0085 := by
        have e : ∑ i ∈ Finset.range 20, (x - 3/2) / (3/2 + (i:ℝ))
            = (x - 3/2) * ∑ i ∈ Finset.range 20, 1 / (3/2 + (i:ℝ)) := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by ring
        rw [e]; refine mul_le_mul_of_nonneg_left ?_ (by linarith)
        norm_num [Finset.sum_range_succ]
      have c : (3/2 : ℝ) + ((20:ℕ):ℝ) - 1 = 20.5 := by norm_num
      rw [c] at this
      nlinarith [mul_le_mul_of_nonneg_left l (show (0:ℝ) ≤ x - 3/2 by linarith)]
    · have := lG_diff_le (x := x) (d := 3/2 - x) x0 (by linarith) 40
      rw [add_sub_cancel] at this
      have l : log (x + ((40:ℕ):ℝ) + (3/2 - x)) ≤ 3.7267 := by
        rw [show x + ((40:ℕ):ℝ) + (3/2 - x) = 41.5 by push_cast; ring]
        exact log_le_of (by norm_num) 3 0.7267 (by norm_num) (by norm_num) rfl (by norm_num)
      have s : (3/2 - x) * 3.677 ≤ ∑ i ∈ Finset.range 40, 2 * (3/2 - x) / (2 * (x + (i:ℝ)) + (3/2 - x)) := by
        have e : (3/2 - x) * ∑ i ∈ Finset.range 40, 1 / (3/2 + (i:ℝ))
            ≤ ∑ i ∈ Finset.range 40, 2 * (3/2 - x) / (2 * (x + (i:ℝ)) + (3/2 - x)) := by
          rw [Finset.mul_sum]
          refine Finset.sum_le_sum fun i _ => ?_
          have i0 := i.cast_nonneg (α := ℝ)
          have d0 : (0:ℝ) ≤ 3/2 - x := by linarith
          rw [mul_one_div, div_le_div_iff₀ (by linarith) (by linarith)]
          nlinarith [mul_nonneg d0 d0]
        refine le_trans (mul_le_mul_of_nonneg_left ?_ (by linarith)) e
        norm_num [Finset.sum_range_succ]
      nlinarith [mul_le_mul_of_nonneg_left l (show (0:ℝ) ≤ 3/2 - x by linarith)]
  have p := Gamma_pos_of_pos x0
  have e : Gamma x = Gamma (3/2) * exp (lG x - lG (3/2)) := by
    rw [lG, lG, exp_sub, exp_log p, exp_log (Gamma_pos_of_pos (by norm_num))]
    field_simp
  rw [e]
  have : 0.9975 ≤ exp (lG x - lG (3/2)) := by
    have := add_one_le_exp (lG x - lG (3/2)); linarith
  nlinarith [G.1]
lemma Gamma_le90 {x : ℝ} (h1 : 1.45 ≤ x) (h2 : x ≤ 1.55) : Gamma x ≤ 0.9 := by
  have G := Gamma32
  have key : lG x ≤ 0.9 * lG (3/2) := by
    have one : lG 1 = 0 := by simp [lG]
    have two : lG 2 = 0 := by simp [lG, Gamma_two]
    rcases le_total (3/2) x with h | h
    · have c := lG_conv.2 (show (3/2:ℝ) ∈ Ioi 0 by norm_num) (show (2:ℝ) ∈ Ioi 0 by norm_num)
        (show (0:ℝ) ≤ 4 - 2 * x by linarith) (show (0:ℝ) ≤ 2 * x - 3 by linarith) (by ring)
      simp only [smul_eq_mul, two, mul_zero, add_zero] at c
      rw [show (4 - 2 * x) * (3/2) + (2 * x - 3) * 2 = x by ring] at c
      have : lG (3/2) ≤ 0 := log_nonpos (by linarith [G.1]) (by linarith [G.2])
      nlinarith
    · have c := lG_conv.2 (show (1:ℝ) ∈ Ioi 0 by norm_num) (show (3/2:ℝ) ∈ Ioi 0 by norm_num)
        (show (0:ℝ) ≤ 3 - 2 * x by linarith) (show (0:ℝ) ≤ 2 * x - 2 by linarith) (by ring)
      simp only [smul_eq_mul, one, mul_zero, zero_add] at c
      rw [show (3 - 2 * x) * 1 + (2 * x - 2) * (3/2) = x by ring] at c
      have : lG (3/2) ≤ 0 := log_nonpos (by linarith [G.1]) (by linarith [G.2])
      nlinarith
  have p := Gamma_pos_of_pos (show 0 < x by linarith)
  have l : lG (3/2) ≤ -0.1205 := by
    refine (log_le_log (Gamma_pos_of_pos (by norm_num)) G.2).trans ?_
    rw [log_le_iff_le_exp (by norm_num), show (-0.1205:ℝ) = -(0.1205) by norm_num, exp_neg,
      le_inv_comm₀ (by norm_num) (exp_pos _)]
    have := exp_bound' (x := 0.1205) (by norm_num) (by norm_num) (n := 3) (by norm_num)
    refine this.trans ?_
    norm_num [Finset.sum_range_succ, Nat.factorial]
  rw [← exp_log p]
  refine (exp_le_exp.2 (key.trans (show 0.9 * lG (3/2) ≤ -0.108 by linarith))).trans ?_
  rw [show (-0.108:ℝ) = -(0.108) by norm_num, exp_neg, inv_le_comm₀ (exp_pos _) (by norm_num)]
  refine le_trans ?_ (quadratic_le_exp_of_nonneg (by norm_num : (0:ℝ) ≤ 0.108))
  norm_num

/-! ### the paired loss: a supremum of affine functions -/
/-- the quadratic form behind `loss`, at shift `γ`, linear terms `U, V`, level `L` -/
def PSD (ξ η θ γ U V L : ℝ) : Prop :=
  ∀ x y : ℝ, 0 ≤ ξ * (1 - γ) * x ^ 2 + 2 * (θ * γ) * x * y + η * (1 + γ) * y ^ 2 + 2 * (U * x + V * y) + L
lemma PSD_seg {ξ η θ γ U V L γ0 U0 V0 L0 γ1 U1 V1 L1 t : ℝ} (t0 : 0 ≤ t) (t1 : t ≤ 1)
    (h0 : PSD ξ η θ γ0 U0 V0 L0) (h1 : PSD ξ η θ γ1 U1 V1 L1) (e1 : γ = (1 - t) * γ0 + t * γ1)
    (e2 : U = (1 - t) * U0 + t * U1) (e3 : V = (1 - t) * V0 + t * V1) (e4 : L = (1 - t) * L0 + t * L1) :
    PSD ξ η θ γ U V L := fun x y => by
  have a := mul_nonneg (sub_nonneg.2 t1) (h0 x y)
  have b := mul_nonneg t0 (h1 x y)
  rw [e1, e2, e3, e4]; linear_combination a + b
/-- interpolation in one real parameter `s ∈ [s0, s1]` for data affine in `s` -/
lemma PSD_between {ξ η θ : ℝ} {g U V L : ℝ → ℝ} {s0 s1 s : ℝ} (h01 : s0 < s1) (hs0 : s0 ≤ s) (hs1 : s ≤ s1)
    (h0 : PSD ξ η θ (g s0) (U s0) (V s0) (L s0)) (h1 : PSD ξ η θ (g s1) (U s1) (V s1) (L s1))
    (af : ∀ f ∈ [g, U, V, L], ∀ t, f ((1 - t) * s0 + t * s1) = (1 - t) * f s0 + t * f s1) :
    PSD ξ η θ (g s) (U s) (V s) (L s) := by
  have d : 0 < s1 - s0 := by linarith
  set t := (s - s0) / (s1 - s0) with ht
  have es : s = (1 - t) * s0 + t * s1 := by
    rw [ht]; field_simp; ring
  refine PSD_seg (t := t) (div_nonneg (by linarith) d.le) ((div_le_one d).2 (by linarith)) h0 h1 ?_ ?_ ?_ ?_ <;>
  · conv_lhs => rw [es]
    exact af _ (by simp) t
/-- vertex check -/
lemma PSD_of_num {ξ η θ γ U V L : ℝ} (A0 : 0 < ξ * (1 - γ)) (D : 0 < ξ * (1 - γ) * (η * (1 + γ)) - (θ * γ) ^ 2)
    (N : η * (1 + γ) * U ^ 2 + ξ * (1 - γ) * V ^ 2 - 2 * (θ * γ) * U * V
      ≤ L * (ξ * (1 - γ) * (η * (1 + γ)) - (θ * γ) ^ 2)) : PSD ξ η θ γ U V L := by
  intro x y
  set A := ξ * (1 - γ)
  set B := η * (1 + γ)
  set C := θ * γ
  have key : 0 ≤ A * (A * B - C ^ 2) * (A * x ^ 2 + 2 * C * x * y + B * y ^ 2 + 2 * (U * x + V * y) + L) := by
    have e : A * (A * B - C ^ 2) * (A * x ^ 2 + 2 * C * x * y + B * y ^ 2 + 2 * (U * x + V * y) + L)
        = (A * B - C ^ 2) * (A * x + C * y + U) ^ 2 + ((A * B - C ^ 2) * y + (A * V - C * U)) ^ 2
          + A * (L * (A * B - C ^ 2) - (B * U ^ 2 + A * V ^ 2 - 2 * C * U * V)) := by ring
    rw [e]
    have := mul_nonneg D.le (sq_nonneg (A * x + C * y + U))
    have := mul_nonneg A0.le (sub_nonneg.2 N)
    positivity
  exact nonneg_of_mul_nonneg_right key (mul_pos A0 D)
lemma loss_le {j τ γ ξ η θ L : ℝ}
    (D : 0 < ξ * (1 - γ) * (η * (1 + γ)) - (θ * γ) ^ 2)
    (h : PSD ξ η θ γ ((1 - τ - ξ - θ) / 2) ((-(hc j 1 / j * (1 + τ)) - η + θ) / 2) L) : loss j τ γ ξ η θ ≤ L := by
  set U := (1 - τ - ξ - θ) / 2 with hU
  set V := (-(hc j 1 / j * (1 + τ)) - η + θ) / 2 with hV
  have e : loss j τ γ ξ η θ = (η * (1 + γ) * U ^ 2 + ξ * (1 - γ) * V ^ 2 - 2 * (θ * γ) * U * V)
      / (ξ * (1 - γ) * (η * (1 + γ)) - (θ * γ) ^ 2) := rfl
  set A := ξ * (1 - γ) with hA
  set B := η * (1 + γ) with hB
  set C := θ * γ with hC
  have hh := h ((C * V - B * U) / (A * B - C ^ 2)) ((C * U - A * V) / (A * B - C ^ 2))
  rw [← hA, ← hB, ← hC] at hh
  rw [e]
  have D' := D.ne'
  have e2 : A * ((C * V - B * U) / (A * B - C ^ 2)) ^ 2 + 2 * C * ((C * V - B * U) / (A * B - C ^ 2)) * ((C * U - A * V) / (A * B - C ^ 2))
      + B * ((C * U - A * V) / (A * B - C ^ 2)) ^ 2 + 2 * (U * ((C * V - B * U) / (A * B - C ^ 2)) + V * ((C * U - A * V) / (A * B - C ^ 2))) + L
      = L - (B * U ^ 2 + A * V ^ 2 - 2 * C * U * V) / (A * B - C ^ 2) := by
    field_simp; ring
  rw [e2] at hh
  linarith
lemma hc_one {j : ℝ} (j0 : j ≠ 0) : hc j 1 / j = 1 - (j + j ^ 2) / 2 := by
  rw [hc_eq, pf_succ, pf_zero]; push_cast; field_simp; ring
lemma hc_two {j : ℝ} : hc j 2 = (1 - j) * (1 + j / 3) * (j * (1 + j) / 2) := by
  rw [hc_eq, pf_succ, pf_succ, pf_zero]; push_cast; ring
end
end Smol1
