import Pos.R9P3b
/-! R9.5: the tangent at `q = .38`, the polynomials (13) and (12). -/
open Set Real
namespace Smol1
noncomputable section

/-- `c` at `q = .38` -/
def r9c38 (x : ℝ) : ℝ := (0.25 + 0.06 * x) * (19/22) ^ 3

lemma r9p_c38 (x : ℝ) : (0.25 + 0.06 * x) * (0.38 / 0.44) ^ 3 = r9c38 x := by
  unfold r9c38; norm_num

/-- `H = (2+x) T(x)` at `q = .38` is at least `.989 - .114 x` -/
lemma r9p_H {x : ℝ} (x0 : 0 ≤ x) (x1 : x ≤ 1) : 0.989 - 0.114 * x ≤ (2 + x) * r9Tx 0.38 x := by
  set p : ℝ := 19/22 with hp
  have p0 : (0:ℝ) < p := by norm_num [hp]
  have c1 : ∀ t, 0 ≤ t → t ≤ 1 → 0.80 ≤ 1 - r9c38 t ∧ 1 - r9c38 t ≤ 0.839 := by
    intro t t0 t1
    unfold r9c38
    constructor
    · nlinarith only [t1]
    · nlinarith only [t0]
  set f : ℝ → ℝ := fun t => log (1 - 0.04 * t) - log 0.925 + (1 + t) * log p - (1 + t) / 3 * log (1 - r9c38 t) with hf
  have ex : ∀ t, 0 ≤ t → t ≤ 1 → (2 + t) * r9Tx 0.38 t = exp (f t) := by
    intro t t0 t1
    have h1 := (c1 t t0 t1).1
    unfold r9Tx
    rw [r9p_c38, show (0.38:ℝ) / 0.44 = p by norm_num [hp], rpow_def_of_pos p0,
      rpow_def_of_pos (by linarith : 0 < 1 - r9c38 t), hf]
    have e : (2 + t) * ((1 - 0.04 * t) / (0.925 * (2 + t))) = exp (log (1 - 0.04 * t) - log 0.925) := by
      rw [exp_sub, exp_log (by linarith), exp_log (by norm_num)]
      have : 2 + t ≠ 0 := by linarith
      field_simp
    rw [← mul_assoc, ← mul_assoc, e, ← exp_add, ← exp_add]
    congr 1; ring
  have lp : -0.1467 ≤ log p := by
    rw [le_log_iff_exp_le p0, show (-0.1467:ℝ) = -(0.1467) by norm_num, exp_neg,
      inv_le_comm₀ (exp_pos _) p0]
    have := sum_le_exp_of_nonneg (show (0:ℝ) ≤ 0.1467 by norm_num) 5
    refine le_trans ?_ this
    norm_num [Finset.sum_range_succ, Nat.factorial, hp]
  have l175 : log 0.839 ≤ -0.175 := by
    rw [log_le_iff_le_exp (by norm_num), show (-0.175:ℝ) = -(0.175) by norm_num, exp_neg,
      le_inv_comm₀ (by norm_num) (exp_pos _)]
    have := exp_bound' (x := 0.175) (by norm_num) (by norm_num) (n := 5) (by norm_num)
    refine this.trans ?_
    norm_num [Finset.sum_range_succ, Nat.factorial]
  have mono : MonotoneOn (fun t => f t + 0.115 * t) (Icc 0 1) := by
    have der : ∀ t ∈ Icc (0:ℝ) 1, HasDerivAt (fun t => f t + 0.115 * t) (-0.04 / (1 - 0.04 * t) + log p
        - (1 / 3 * log (1 - r9c38 t) + (1 + t) / 3 * (-(0.06 * (19/22) ^ 3) / (1 - r9c38 t))) + 0.115) t := by
      intro t ht
      have h1 := (c1 t ht.1 ht.2).1
      have t1 := ht.2
      have a1 : HasDerivAt (fun t : ℝ => 1 - 0.04 * t) (-0.04) t := by
        simpa using ((hasDerivAt_id t).const_mul (0.04:ℝ)).const_sub 1
      have a3 : HasDerivAt (fun t : ℝ => 1 - r9c38 t) (-(0.06 * (19/22) ^ 3)) t := by
        unfold r9c38
        simpa using ((((hasDerivAt_id t).const_mul (0.06:ℝ)).const_add 0.25).mul_const ((19/22:ℝ) ^ 3)).const_sub 1
      have a4 : HasDerivAt (fun t : ℝ => (1 + t) / 3) (1 / 3) t := by
        simpa using ((hasDerivAt_id t).const_add (1:ℝ)).div_const 3
      have a5 : HasDerivAt (fun t : ℝ => (1 + t) * log p) (log p) t := by
        simpa using ((hasDerivAt_id t).const_add (1:ℝ)).mul_const (log p)
      have a6 : HasDerivAt (fun t : ℝ => 0.115 * t) 0.115 t := by
        simpa using (hasDerivAt_id t).const_mul (0.115:ℝ)
      have l1 := a1.log (by linarith : (1:ℝ) - 0.04 * t ≠ 0)
      have l3 := a3.log (by linarith : (1:ℝ) - r9c38 t ≠ 0)
      exact (((l1.sub_const (log 0.925)).add a5).sub (a4.mul l3)).add a6
    refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc 0 1)
      (fun t ht => (der t ht).continuousAt.continuousWithinAt)
      (fun t ht => (der t (interior_subset ht)).hasDerivWithinAt) fun t ht => ?_
    have ht' := interior_subset (s := Icc (0:ℝ) 1) ht
    have t0 := ht'.1
    have t1 := ht'.2
    obtain ⟨h1, h2⟩ := c1 t t0 t1
    have d1 : -0.0417 ≤ -0.04 / (1 - 0.04 * t) := by
      rw [le_div_iff₀ (by linarith)]; linarith
    have l3 : log (1 - r9c38 t) ≤ -0.175 := (log_le_log (by linarith) h2).trans l175
    have d3 : 0.0153 ≤ -((1 + t) / 3 * (-(0.06 * (19/22) ^ 3) / (1 - r9c38 t))) := by
      have e : -((1 + t) / 3 * (-(0.06 * (19/22) ^ 3) / (1 - r9c38 t)))
          = (1 + t) / 3 * (0.06 * (19/22) ^ 3) / (1 - r9c38 t) := by ring
      rw [e, le_div_iff₀ (by linarith)]
      norm_num
      linarith
    linarith
  have h0 : log 0.989 ≤ f 0 := by
    rw [← exp_le_exp, exp_log (by norm_num), ← ex 0 le_rfl zero_le_one]
    have e : (2 + 0) * r9Tx 0.38 0 = 1 / 0.925 * (19/22) * (1 - 0.25 * (19/22) ^ 3) ^ (-(1/3) : ℝ) := by
      unfold r9Tx
      rw [r9p_c38, show (0.38:ℝ) / 0.44 = 19/22 by norm_num, show (1:ℝ) + 0 = 1 by norm_num, rpow_one]
      unfold r9c38
      norm_num
      ring
    have k : 1.0601 ≤ (1 - 0.25 * (19/22) ^ 3 : ℝ) ^ (-(1/3) : ℝ) := by
      refine le_of_pow_le_pow_left₀ (n := 3) (by norm_num) (rpow_nonneg (by norm_num) _) ?_
      rw [← rpow_mul_natCast (by norm_num), show (-(1/3) : ℝ) * ((3:ℕ):ℝ) = -1 by norm_num, rpow_neg_one]
      norm_num
    rw [e]
    exact le_trans (by norm_num) (mul_le_mul_of_nonneg_left k (by norm_num))
  have m := mono (show (0:ℝ) ∈ Icc (0:ℝ) 1 by norm_num) ⟨x0, x1⟩ x0
  simp only [mul_zero, add_zero] at m
  rw [ex x x0 x1]
  have h1 : 0.989 * exp (-(0.115 * x)) ≤ exp (f x) := by
    rw [← exp_log (show (0:ℝ) < 0.989 by norm_num), ← exp_add, exp_le_exp]
    linarith
  have h2 := add_one_le_exp (-(0.115 * x))
  linarith

/-- the two lines for `1/[.38(1-c)]` -/
lemma r9p_rec {x : ℝ} (x0 : 0 ≤ x) (x1 : x ≤ 1) :
    3.13 + 0.14 * x ≤ 1 / (0.38 * (1 - r9c38 x)) ∧ 1 / (0.38 * (1 - r9c38 x)) ≤ 3.14 + 0.16 * x := by
  have d : 0 < 0.38 * (1 - r9c38 x) := by
    unfold r9c38; nlinarith only [x1]
  rw [le_div_iff₀ d, div_le_iff₀ d]
  have p := mul_nonneg x0 (show 0 ≤ 1 - x by linarith)
  unfold r9c38
  constructor
  · nlinarith only [p, x0, x1]
  · nlinarith only [p, x0, x1]

/-- `L(q,x)` of (6) -/
def r9L (q x : ℝ) : ℝ := (0.70 * q - 0.07) * (1 - x) + (1.326 - (1.99 - 1.365 * q) * q) * x + 0.10 * x * (1 - x)

set_option maxHeartbeats 400000 in
/-- `L T` is convex in `q`: it lies above its tangent at `.38` -/
lemma r9p_tan {q x : ℝ} (q1 : 0.30 ≤ q) (q2 : q ≤ 0.46) (x0 : 0 ≤ x) (x1 : x ≤ 1) :
    r9Tx 0.38 x * ((0.196 + 0.670906 * x - 0.10 * x ^ 2) + (q - 0.38) * ((0.70 - 1.6526 * x)
        + (1 + x) * (1 / (0.38 * (1 - r9c38 x))) * (0.196 + 0.670906 * x - 0.10 * x ^ 2)))
      ≤ r9L q x * r9Tx q x := by
  set p : ℝ := 1 + x with hp
  clear_value p
  have p1 : 1 ≤ p := by linarith
  set C : ℝ := (0.25 + 0.06 * x) / 0.44 ^ 3 with hC
  clear_value C
  have C0 : 0 < C := by rw [hC]; exact div_pos (by linarith) (by norm_num)
  have C1 : C ≤ 0.31 / 0.44 ^ 3 := by rw [hC]; exact div_le_div_of_nonneg_right (by linarith) (by norm_num)
  have eC : ∀ s : ℝ, (0.25 + 0.06 * x) * (s / 0.44) ^ 3 = C * s ^ 3 := fun s => by
    rw [hC, div_pow]; ring
  have cube : ∀ s ∈ Icc (0.30:ℝ) 0.46, 0.64 ≤ 1 - C * s ^ 3 := by
    intro s hs
    have h3 := pow_le_pow_left₀ (by linarith [hs.1] : 0 ≤ s) hs.2 3
    have := mul_le_mul C1 h3 (pow_nonneg (by linarith [hs.1]) 3) (by norm_num)
    have e : (0.31 / 0.44 ^ 3 : ℝ) * 0.46 ^ 3 ≤ 0.36 := by norm_num
    linarith
  set F : ℝ → ℝ := fun s => r9L s x * s ^ p * (1 - C * s ^ 3) ^ (-(p / 3)) with hF
  set K : ℝ := (1 - 0.04 * x) / (0.925 * (2 + x)) * (1 / 0.44) ^ p with hK
  clear_value K
  have K0 : 0 ≤ K := by rw [hK]; exact mul_nonneg (div_nonneg (by linarith) (by linarith)) (rpow_nonneg (by norm_num) _)
  have eT : ∀ s, 0 ≤ s → r9Tx s x = K * s ^ p * (1 - C * s ^ 3) ^ (-(p / 3)) := by
    intro s s0
    unfold r9Tx
    rw [eC, hK, ← hp, show s / 0.44 = (1 / 0.44) * s by ring, mul_rpow (by norm_num) s0]
    ring
  have eLT : ∀ s, 0 ≤ s → r9L s x * r9Tx s x = K * F s := by
    intro s s0
    rw [eT s s0, hF]; ring
  set Lf : ℝ → ℝ := fun s => 0.70 * (1 - x) + (-1.99 + 2.73 * s) * x with hLf
  have dL : ∀ s, HasDerivAt (fun s => r9L s x) (Lf s) s := by
    intro s
    unfold r9L
    have h1 := (((hasDerivAt_id s).const_mul (0.70:ℝ)).sub_const 0.07).mul_const (1 - x)
    have h2 := ((((hasDerivAt_id s).const_mul (1.365:ℝ)).const_sub 1.99).mul (hasDerivAt_id s)).const_sub 1.326
    refine ((h1.add (h2.mul_const x)).add_const (0.10 * x * (1 - x))).congr_deriv ?_
    simp only [hLf, id]; ring
  have dLf : ∀ s, HasDerivAt Lf (2.73 * x) s := by
    intro s
    refine (((((hasDerivAt_id s).const_mul (2.73:ℝ)).const_add (-1.99)).mul_const x).const_add
      (0.70 * (1 - x))).congr_deriv ?_
    simp
  -- the factor in `q^p` and the factor in `1 - c q³`
  set G : ℝ → ℝ := fun s => Lf s * s ^ p + r9L s x * (p * s ^ (p - 1)) with hG
  set G' : ℝ → ℝ := fun s => 2.73 * x * s ^ p + 2 * (Lf s * (p * s ^ (p - 1)))
    + r9L s x * (p * ((p - 1) * s ^ (p - 2))) with hG'
  set E : ℝ → ℝ := fun s => (1 - C * s ^ 3) ^ (-(p / 3)) with hE
  set E' : ℝ → ℝ := fun s => C * p * s ^ 2 * (1 - C * s ^ 3) ^ (-(p / 3) - 1) with hE'
  set E'' : ℝ → ℝ := fun s => C * p * (2 * s) * (1 - C * s ^ 3) ^ (-(p / 3) - 1)
    + C * p * s ^ 2 * (C * s ^ 2 * (p + 3) * (1 - C * s ^ 3) ^ (-(p / 3) - 1 - 1)) with hE''
  have pos : ∀ s ∈ Icc (0.30:ℝ) 0.46, 0 < s := fun s hs => by linarith [hs.1]
  have da : ∀ s ∈ Icc (0.30:ℝ) 0.46, HasDerivAt (fun s => r9L s x * s ^ p) (G s) s := by
    intro s hs
    have := (dL s).mul (hasDerivAt_rpow_const (p := p) (Or.inl (pos s hs).ne'))
    exact this
  have dG : ∀ s ∈ Icc (0.30:ℝ) 0.46, HasDerivAt G (G' s) s := by
    intro s hs
    have h1 := (dLf s).mul (hasDerivAt_rpow_const (p := p) (x := s) (Or.inl (pos s hs).ne'))
    have h2 := (dL s).mul ((hasDerivAt_rpow_const (p := p - 1) (x := s) (Or.inl (pos s hs).ne')).const_mul p)
    refine (h1.add h2).congr_deriv ?_
    simp only [hG', show p - 1 - 1 = p - 2 by ring]
    ring
  have dbase : ∀ s : ℝ, HasDerivAt (fun s => 1 - C * s ^ 3) (-(C * (3 * s ^ 2))) s := by
    intro s
    refine (((hasDerivAt_pow 3 s).const_mul C).const_sub 1).congr_deriv ?_
    push_cast; ring
  have dE : ∀ s ∈ Icc (0.30:ℝ) 0.46, HasDerivAt E (E' s) s := by
    intro s hs
    have b0 : 0 < 1 - C * s ^ 3 := by linarith [cube s hs]
    refine ((dbase s).rpow_const (p := -(p / 3)) (Or.inl b0.ne')).congr_deriv ?_
    simp only [hE']; ring
  have dE' : ∀ s ∈ Icc (0.30:ℝ) 0.46, HasDerivAt E' (E'' s) s := by
    intro s hs
    have b0 : 0 < 1 - C * s ^ 3 := by linarith [cube s hs]
    have h1 := (hasDerivAt_pow 2 s).const_mul (C * p)
    have h2 := (dbase s).rpow_const (p := -(p / 3) - 1) (Or.inl b0.ne')
    refine (h1.mul h2).congr_deriv ?_
    simp only [hE'']
    push_cast; ring
  have dF : ∀ s ∈ Icc (0.30:ℝ) 0.46, HasDerivAt F (G s * E s + r9L s x * s ^ p * E' s) s := by
    intro s hs
    exact (da s hs).mul (dE s hs)
  have dF2 : ∀ s ∈ Icc (0.30:ℝ) 0.46, HasDerivAt (fun s => G s * E s + r9L s x * s ^ p * E' s)
      (G' s * E s + G s * E' s + (G s * E' s + r9L s x * s ^ p * E'' s)) s := by
    intro s hs
    exact ((dG s hs).mul (dE s hs)).add ((da s hs).mul (dE' s hs))
  have convex : ConvexOn ℝ (Icc 0.30 0.46) F := by
    refine convexOn_of_hasDerivWithinAt2_nonneg (convex_Icc _ _)
      (fun s hs => (dF s hs).continuousAt.continuousWithinAt)
      (fun s hs => (dF s (interior_subset hs)).hasDerivWithinAt)
      (fun s hs => (dF2 s (interior_subset hs)).hasDerivWithinAt) fun s hs => ?_
    have hs' := interior_subset (s := Icc (0.30:ℝ) 0.46) hs
    have s0 := pos s hs'
    have s1 := hs'.1
    have s2 := hs'.2
    have b0 : 0 < 1 - C * s ^ 3 := by linarith [cube s hs']
    -- signs of the first factor
    have R0 : 0.69 ≤ 1.326 - (1.99 - 1.365 * s) * s := by
      nlinarith only [s1, s2, mul_nonneg (show 0 ≤ s - 0.30 by linarith) (show 0 ≤ 0.46 - s by linarith)]
    have L0 : 0 ≤ r9L s x := by
      unfold r9L
      have := mul_nonneg (show 0 ≤ 0.70 * s - 0.07 by linarith) (show 0 ≤ 1 - x by linarith)
      have := mul_nonneg (show 0 ≤ 1.326 - (1.99 - 1.365 * s) * s by linarith) x0
      have := mul_nonneg x0 (show 0 ≤ 1 - x by linarith)
      linarith
    have qR : -0.363 ≤ s * (-1.99 + 2.73 * s) := by
      nlinarith only [s1, s2, sq_nonneg (s - 0.3645)]
    -- `p R + q R' > 0` and the second derivative
    have e1 : s ^ (p - 1) = s ^ (p - 2) * s := by
      rw [show p - 1 = (p - 2) + 1 by ring, rpow_add s0, rpow_one]
    have e0 : s ^ p = s ^ (p - 2) * s ^ 2 := by
      rw [show p = (p - 2) + 2 by ring, rpow_add s0, show p - 2 + 2 - 2 = p - 2 by ring, rpow_two]
    have A0 : 0 ≤ p * r9L s x + s * Lf s := by
      have h1 : r9L s x ≤ p * r9L s x := le_mul_of_one_le_left L0 p1
      have h2 : 0 ≤ r9L s x + s * Lf s := by
        have e : r9L s x + s * Lf s = (1 - x) * (1.40 * s - 0.07)
            + x * ((1.326 - (1.99 - 1.365 * s) * s) + s * (-1.99 + 2.73 * s)) + 0.10 * x * (1 - x) := by
          simp only [hLf, r9L]; ring
        rw [e]
        have h3 := mul_nonneg (show 0 ≤ 1 - x by linarith) (show 0 ≤ 1.40 * s - 0.07 by linarith)
        have h4 := mul_nonneg x0 (show 0 ≤ (1.326 - (1.99 - 1.365 * s) * s) + s * (-1.99 + 2.73 * s) by linarith)
        have := mul_nonneg x0 (show 0 ≤ 1 - x by linarith)
        linarith
      linarith
    have A1 : 0 ≤ 2.73 * x * s ^ 2 + 2 * p * (s * Lf s) + p * (p - 1) * r9L s x := by
      have e : 2.73 * x * s ^ 2 + 2 * p * (s * Lf s) + p * (p - 1) * r9L s x
          = p * (1.40 * s * (1 - x) + x * (2 * (s * (-1.99 + 2.73 * s)) + (1.326 - (1.99 - 1.365 * s) * s) * x
            + (0.70 * s - 0.07) * (1 - x) + 0.10 * x * (1 - x)) + 2.73 * x * s ^ 2 / p) := by
        have pne : p ≠ 0 := by linarith
        simp only [hLf, r9L]
        field_simp
        rw [hp]; ring
      rw [e]
      refine mul_nonneg (by linarith) ?_
      have h2 : 0.122 ≤ 2.73 * s ^ 2 / p := by
        rw [le_div_iff₀ (by linarith)]
        have := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 0.30) s1 2
        linarith
      have h3 := mul_le_mul_of_nonneg_left h2 x0
      have e3 : x * (2.73 * s ^ 2 / p) = 2.73 * x * s ^ 2 / p := by ring
      rw [e3] at h3
      have h4 : 0.42 * (1 - x) ≤ 1.40 * s * (1 - x) :=
        mul_le_mul_of_nonneg_right (by linarith) (by linarith)
      have h5 : x * (0.69 * x - 0.726) ≤ x * (2 * (s * (-1.99 + 2.73 * s)) + (1.326 - (1.99 - 1.365 * s) * s) * x
            + (0.70 * s - 0.07) * (1 - x) + 0.10 * x * (1 - x)) := by
        refine mul_le_mul_of_nonneg_left ?_ x0
        have k1 := mul_le_mul_of_nonneg_right R0 x0
        have k2 := mul_nonneg (show 0 ≤ 0.70 * s - 0.07 by linarith) (show 0 ≤ 1 - x by linarith)
        have k3 := mul_nonneg x0 (show 0 ≤ 1 - x by linarith)
        linarith
      have disc : 0 ≤ 0.42 * (1 - x) + x * (0.69 * x - 0.726) + x * 0.122 := by
        nlinarith only [sq_nonneg (x - 0.742)]
      linarith
    have G'0 : 0 ≤ G' s := by
      have e : G' s = s ^ (p - 2) * (2.73 * x * s ^ 2 + 2 * p * (s * Lf s) + p * (p - 1) * r9L s x) := by
        simp only [hG']; rw [e1, e0]; ring
      rw [e]; exact mul_nonneg (rpow_nonneg s0.le _) A1
    have G0' : 0 ≤ G s := by
      have e : G s = s ^ (p - 2) * s * (p * r9L s x + s * Lf s) := by
        simp only [hG]; rw [e1, e0]; ring
      rw [e]; exact mul_nonneg (mul_nonneg (rpow_nonneg s0.le _) s0.le) A0
    have p0 : 0 ≤ p := by linarith
    have E0 : 0 ≤ E s := rpow_nonneg b0.le _
    have E'0 : 0 ≤ E' s :=
      mul_nonneg (mul_nonneg (mul_nonneg C0.le p0) (sq_nonneg _)) (rpow_nonneg b0.le _)
    have E''0 : 0 ≤ E'' s := by
      refine add_nonneg (mul_nonneg (mul_nonneg (mul_nonneg C0.le p0) (by linarith)) (rpow_nonneg b0.le _))
        (mul_nonneg (mul_nonneg (mul_nonneg C0.le p0) (sq_nonneg _))
          (mul_nonneg (mul_nonneg (mul_nonneg C0.le (sq_nonneg _)) (by linarith)) (rpow_nonneg b0.le _)))
    have a0 : 0 ≤ r9L s x * s ^ p := mul_nonneg L0 (rpow_nonneg s0.le _)
    exact add_nonneg (add_nonneg (mul_nonneg G'0 E0) (mul_nonneg G0' E'0))
      (add_nonneg (mul_nonneg G0' E'0) (mul_nonneg a0 E''0))
  -- the tangent line
  have m38 : (0.38:ℝ) ∈ Icc (0.30:ℝ) 0.46 := by norm_num
  have tan : F 0.38 + (G 0.38 * E 0.38 + r9L 0.38 x * 0.38 ^ p * E' 0.38) * (q - 0.38) ≤ F q := by
    have d := dF 0.38 m38
    have hq : q ∈ Icc (0.30:ℝ) 0.46 := ⟨q1, q2⟩
    rcases lt_trichotomy q 0.38 with h | h | h
    · have s := convex.slope_le_of_hasDerivAt hq m38 h d
      rw [slope_def_field, div_le_iff₀ (by linarith)] at s
      linarith
    · rw [h]; linarith
    · have s := convex.le_slope_of_hasDerivAt m38 hq h d
      rw [slope_def_field, le_div_iff₀ (by linarith)] at s
      linarith
  have b38 : 0 < 1 - C * 0.38 ^ 3 := by linarith [cube 0.38 m38]
  have ec : C * 0.38 ^ 3 = r9c38 x := by rw [← eC, r9p_c38]
  have c38 : 0 < 1 - r9c38 x := by rw [← ec]; exact b38
  have eL : r9L 0.38 x = 0.196 + 0.670906 * x - 0.10 * x ^ 2 := by unfold r9L; ring
  have eLf : Lf 0.38 = 0.70 - 1.6526 * x := by simp only [hLf]; ring
  have eD : G 0.38 * E 0.38 + r9L 0.38 x * 0.38 ^ p * E' 0.38
      = 0.38 ^ p * E 0.38 * (Lf 0.38 + p * (1 / (0.38 * (1 - r9c38 x))) * r9L 0.38 x) := by
    have h1 : (0.38:ℝ) ^ (p - 1) = 0.38 ^ p / 0.38 := by rw [rpow_sub (by norm_num), rpow_one]
    have h2 : E' 0.38 = C * p * 0.38 ^ 2 * (E 0.38 / (1 - r9c38 x)) := by
      simp only [hE', hE]
      rw [rpow_sub b38, rpow_one, ec]
    have h3 : C = r9c38 x / 0.38 ^ 3 := by rw [← ec]; field_simp
    simp only [hG]
    rw [h1, h2, h3]
    have := c38.ne'
    field_simp
    ring
  have goal := mul_le_mul_of_nonneg_left tan K0
  rw [← eLT q (by linarith)] at goal
  refine le_trans (le_of_eq ?_) goal
  rw [eT 0.38 (by norm_num), eD, eLf, eL]
  simp only [hF, eL, hE]
  ring

set_option maxHeartbeats 400000 in
/-- the two polynomials (13), with the change at `.32` -/
lemma r9p_twelve {q x : ℝ} (q1 : 0.30 ≤ q) (q2 : q ≤ 0.46) (x0 : 0 ≤ x) (x1 : x ≤ 1) :
    0 < (0.42 + 0.40 * x) * (0.5 - 0.943 * q + 0.474 * x - 0.06 * x ^ 2)
      - (0.92 * q - 0.072) * (0.42 + 0.40 * x) ^ 2 + 5/12 - min (0.505 + 0.25 * x) (0.54 + 0.14 * x)
      - 0.74 * x / 3 + 0.10 * q * x + r9L q x * r9Tx q x := by
  set l := min (0.505 + 0.25 * x) (0.54 + 0.14 * x) with hl
  clear_value l
  set L : ℝ := 0.196 + 0.670906 * x - 0.10 * x ^ 2 with hL
  clear_value L
  set L' : ℝ := 0.70 - 1.6526 * x with hL'
  clear_value L'
  set j : ℝ := 1 / (0.38 * (1 - r9c38 x)) with hj
  clear_value j
  set T : ℝ := r9Tx 0.38 x with hT
  clear_value T
  have L0 : 0 ≤ L := by
    rw [hL]
    have := mul_nonneg x0 (show 0 ≤ 1 - x by linarith)
    nlinarith only [this, x0]
  have tan := r9p_tan q1 q2 x0 x1
  rw [← hL, ← hL', ← hj, ← hT] at tan
  have H := r9p_H x0 x1
  rw [← hT] at H
  obtain ⟨jl, ju⟩ := r9p_rec x0 x1
  rw [← hj] at jl ju
  -- the brackets with the rounded lines
  set b30 : ℝ := L - 0.08 * (L' + (1 + x) * (3.14 + 0.16 * x) * L) with hb30
  clear_value b30
  set b46 : ℝ := L + 0.08 * (L' + (1 + x) * (3.13 + 0.14 * x) * L) with hb46
  clear_value b46
  set R : ℝ → ℝ := fun s => (0.42 + 0.40 * x) * (0.5 - 0.943 * s + 0.474 * x - 0.06 * x ^ 2)
    - (0.92 * s - 0.072) * (0.42 + 0.40 * x) ^ 2 + 5/12 - l - 0.74 * x / 3 + 0.10 * s * x with hR
  have x2 := pow_le_one₀ (n := 2) x0 x1
  have p := mul_nonneg x0 (show 0 ≤ 1 - x by linarith)
  have p2 := mul_nonneg p x0
  have p3 := mul_nonneg p2 x0
  have p4 := mul_nonneg p3 x0
  have q3 := mul_nonneg p (show 0 ≤ 1 - x by linarith)
  -- positivity of the brackets
  have b30p : 0 ≤ b30 := by
    rw [hb30, hL, hL']
    nlinarith only [p, p2, p3, q3, x0, x1]
  have b46p : 0 ≤ b46 := by
    rw [hb46, hL, hL']
    nlinarith only [p, p2, p3, q3, x0, x1]
  have x20 : (0:ℝ) < 2 + x := by linarith
  -- (13) and the change at `.32`
  have poly : ∀ e : ℝ, e = 0.30 ∨ e = 0.46 → 0 < (2 + x) * R e + (0.989 - 0.114 * x) * (if e = 0.30 then b30 else b46) := by
    have l1 : l ≤ 0.505 + 0.25 * x := by rw [hl]; exact min_le_left _ _
    have l2 : l ≤ 0.54 + 0.14 * x := by rw [hl]; exact min_le_right _ _
    rintro e (rfl | rfl)
    · rw [if_pos rfl]
      have key : 0.022 + 0.032 * x - 0.307 * x ^ 2 + 0.10 * x ^ 3 ≤
          (2 + x) * ((0.42 + 0.40 * x) * (0.5 - 0.943 * 0.30 + 0.474 * x - 0.06 * x ^ 2)
            - (0.92 * 0.30 - 0.072) * (0.42 + 0.40 * x) ^ 2 + 5/12 - (0.505 + 0.25 * x) - 0.74 * x / 3 + 0.10 * 0.30 * x)
          + (0.989 - 0.114 * x) * b30 := by
        rw [hb30, hL, hL']
        nlinarith only [p, p2, p3, p4, q3, x0, x1]
      rcases le_or_gt x 0.32 with c | c
      · have pos : 0 < 0.022 + 0.032 * x - 0.307 * x ^ 2 + 0.10 * x ^ 3 := by
          have h1 := pow_le_pow_left₀ x0 c 2
          have h2 := pow_nonneg x0 3
          nlinarith only [h1, h2, x0, c, mul_nonneg x0 (show 0 ≤ 0.32 - x by linarith)]
        have := mul_le_mul_of_nonneg_left l1 x20.le
        simp only [hR]
        linarith only [this, pos, key]
      · have pos : 0 < 0.022 + 0.032 * x - 0.307 * x ^ 2 + 0.10 * x ^ 3 + (-0.035 + 0.11 * x) * (2 + x) := by
          have h2 := pow_nonneg x0 3
          nlinarith only [h2, x0, x1, c, mul_nonneg (show 0 ≤ x - 0.32 by linarith) (show 0 ≤ 1 - x by linarith)]
        have := mul_le_mul_of_nonneg_left l2 x20.le
        simp only [hR]
        linarith only [this, pos, key]
    · rw [if_neg (by norm_num)]
      have key : 0.051 - 0.095 * x - 0.163 * x ^ 2 + 0.010 * x ^ 3 ≤
          (2 + x) * ((0.42 + 0.40 * x) * (0.5 - 0.943 * 0.46 + 0.474 * x - 0.06 * x ^ 2)
            - (0.92 * 0.46 - 0.072) * (0.42 + 0.40 * x) ^ 2 + 5/12 - (0.505 + 0.25 * x) - 0.74 * x / 3 + 0.10 * 0.46 * x)
          + (0.989 - 0.114 * x) * b46 := by
        rw [hb46, hL, hL']
        nlinarith only [p, p2, p3, p4, q3, x0, x1]
      rcases le_or_gt x 0.32 with c | c
      · have pos : 0 < 0.051 - 0.095 * x - 0.163 * x ^ 2 + 0.010 * x ^ 3 := by
          have h1 := pow_le_pow_left₀ x0 c 2
          have h2 := pow_nonneg x0 3
          nlinarith only [h1, h2, c]
        have := mul_le_mul_of_nonneg_left l1 x20.le
        simp only [hR]
        linarith only [this, pos, key]
      · have pos : 0 < 0.051 - 0.095 * x - 0.163 * x ^ 2 + 0.010 * x ^ 3 + (-0.035 + 0.11 * x) * (2 + x) := by
          have h2 := pow_nonneg x0 3
          nlinarith only [h2, x0, x1, c, mul_nonneg (show 0 ≤ x - 0.32 by linarith) (show 0 ≤ 1 - x by linarith)]
        have := mul_le_mul_of_nonneg_left l2 x20.le
        simp only [hR]
        linarith only [this, pos, key]
  have T0 : (0.989 - 0.114 * x) / (2 + x) ≤ T := by
    rw [div_le_iff₀ x20]; linarith only [H]
  have end30 : 0 < R 0.30 + T * b30 := by
    have h := poly 0.30 (Or.inl rfl)
    rw [if_pos rfl] at h
    have m := mul_le_mul_of_nonneg_right H b30p
    have : 0 < (2 + x) * (R 0.30 + T * b30) := by linarith only [h, m]
    exact pos_of_mul_pos_right this x20.le
  have end46 : 0 < R 0.46 + T * b46 := by
    have h := poly 0.46 (Or.inr rfl)
    rw [if_neg (by norm_num)] at h
    have m := mul_le_mul_of_nonneg_right H b46p
    have : 0 < (2 + x) * (R 0.46 + T * b46) := by linarith only [h, m]
    exact pos_of_mul_pos_right this x20.le
  have T00 : 0 ≤ T := le_trans (div_nonneg (by linarith) x20.le) T0
  -- the tangent with the exact `j` is above the rounded ones
  have A30 : b30 ≤ L + (0.30 - 0.38) * (L' + (1 + x) * j * L) := by
    have := mul_le_mul_of_nonneg_left ju (mul_nonneg (show 0 ≤ 1 + x by linarith) L0)
    rw [hb30]; linarith only [this]
  have A46 : b46 ≤ L + (0.46 - 0.38) * (L' + (1 + x) * j * L) := by
    have := mul_le_mul_of_nonneg_left jl (mul_nonneg (show 0 ≤ 1 + x by linarith) L0)
    rw [hb46]; linarith only [this]
  have e30 := end30.trans_le (add_le_add le_rfl (mul_le_mul_of_nonneg_left A30 T00))
  have e46 := end46.trans_le (add_le_add le_rfl (mul_le_mul_of_nonneg_left A46 T00))
  -- affine in `q`
  have aff : 0 < R q + T * (L + (q - 0.38) * (L' + (1 + x) * j * L)) := by
    set s := (q - 0.30) / 0.16 with hs
    have s0 : 0 ≤ s := div_nonneg (by linarith) (by norm_num)
    have s1 : 0 ≤ 1 - s := by
      rw [sub_nonneg, hs, div_le_one (by norm_num)]; linarith
    have eq : q = 0.30 + 0.16 * s := by rw [hs]; ring
    have e : R q + T * (L + (q - 0.38) * (L' + (1 + x) * j * L))
        = (1 - s) * (R 0.30 + T * (L + (0.30 - 0.38) * (L' + (1 + x) * j * L)))
          + s * (R 0.46 + T * (L + (0.46 - 0.38) * (L' + (1 + x) * j * L))) := by
      simp only [hR]; rw [eq]; ring
    rw [e]
    rcases s0.eq_or_lt with h | h
    · rw [← h]; simpa using e30
    · exact add_pos_of_nonneg_of_pos (mul_nonneg s1 e30.le) (mul_pos h e46)
  have := add_le_add_left tan (R q)
  have fin : 0 < R q + r9L q x * r9Tx q x := lt_of_lt_of_le aff (by linarith)
  simpa only [hR] using fin

end
end Smol1
