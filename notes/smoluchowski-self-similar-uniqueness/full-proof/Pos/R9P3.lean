import Pos.R9P2
/-! R9.4: the second channel, display (6), and the pieces (7), (8) shared with R9.6. -/
open Set Real
namespace Smol1
noncomputable section

/-- the expression for `T` with `v`, `d` replaced by `x`, `(1+x)/3` -/
def r9Tx (q x : ℝ) : ℝ := (1 - 0.04 * x) / (0.925 * (2 + x)) * (q / 0.44) ^ (1 + x) *
  (1 - (0.25 + 0.06 * x) * (q / 0.44) ^ 3) ^ (-((1 + x) / 3))

lemma r9p_T1Tx (a b q : ℝ) : r9T1 a b q = r9Tx q (3 * (a - b) - 1) := by
  unfold r9T1 r9Tx r9T0
  rw [show 1 - 0.04 * (3 * (a - b) - 1) = 1.04 - 0.12 * (a - b) by ring,
    show 2 + (3 * (a - b) - 1) = 1 + 3 * (a - b) by ring,
    show 1 + (3 * (a - b) - 1) = 3 * (a - b) by ring,
    show 3 * (a - b) / 3 = a - b by ring]

lemma r9p_cube {q : ℝ} (q0 : 0 ≤ q) (q1 : q ≤ 0.46) : (q / 0.44) ^ 3 ≤ 1.1427 := by
  have : q / 0.44 ≤ 0.46 / 0.44 := div_le_div_of_nonneg_right q1 (by norm_num)
  refine (pow_le_pow_left₀ (div_nonneg q0 (by norm_num)) this 3).trans (by norm_num)

lemma r9p_Tx_pos {q x : ℝ} (q0 : 0 < q) (q1 : q ≤ 0.46) (x0 : 0 ≤ x) (x1 : x ≤ 1) : 0 < r9Tx q x := by
  have c := r9p_cube q0.le q1
  have k0 : 0 ≤ (q / 0.44) ^ 3 := pow_nonneg (div_nonneg q0.le (by norm_num)) 3
  have : (0.25 + 0.06 * x) * (q / 0.44) ^ 3 ≤ 0.31 * 1.1427 := mul_le_mul (by linarith) c k0 (by norm_num)
  have h1 : 0 < 1 - (0.25 + 0.06 * x) * (q / 0.44) ^ 3 := by linarith
  unfold r9Tx
  exact mul_pos (mul_pos (div_pos (by linarith) (by linarith)) (rpow_pos_of_pos (div_pos q0 (by norm_num)) _))
    (rpow_pos_of_pos h1 _)

/-- `T(x)` decreases -/
lemma r9p_Tx_anti {q x y : ℝ} (q0 : 0 < q) (q1 : q ≤ 0.46) (x0 : 0 ≤ x) (xy : x ≤ y) (y1 : y ≤ 1) :
    r9Tx q y ≤ r9Tx q x := by
  set p : ℝ := q / 0.44 with hp
  set K : ℝ := p ^ 3 with hK
  have p0 : 0 < p := div_pos q0 (by norm_num)
  have K0 : 0 ≤ K := pow_nonneg p0.le 3
  have K1 : K ≤ 1.1427 := r9p_cube q0.le q1
  have lp : log p ≤ 0.0455 := by
    have h := log_le_sub_one_of_pos p0
    have : p ≤ 0.46 / 0.44 := div_le_div_of_nonneg_right q1 (by norm_num)
    have e : (0.46 : ℝ) / 0.44 - 1 ≤ 0.0455 := by norm_num
    linarith
  set f : ℝ → ℝ := fun t => log (1 - 0.04 * t) - log (0.925 * (2 + t)) + (1 + t) * log p
    - (1 + t) / 3 * log (1 - (0.25 + 0.06 * t) * K) with hf
  have c1 : ∀ t, 0 ≤ t → t ≤ 1 → 0.64 ≤ 1 - (0.25 + 0.06 * t) * K := by
    intro t t0 t1
    have : (0.25 + 0.06 * t) * K ≤ 0.31 * 1.1427 := mul_le_mul (by linarith) K1 K0 (by norm_num)
    linarith
  have ex : ∀ t, 0 ≤ t → t ≤ 1 → r9Tx q t = exp (f t) := by
    intro t t0 t1
    have h1 := c1 t t0 t1
    unfold r9Tx
    rw [← hp, ← hK, rpow_def_of_pos p0, rpow_def_of_pos (by linarith : 0 < 1 - (0.25 + 0.06 * t) * K), hf]
    have e : (1 - 0.04 * t) / (0.925 * (2 + t)) = exp (log (1 - 0.04 * t) - log (0.925 * (2 + t))) := by
      rw [exp_sub, exp_log (by linarith), exp_log (by linarith)]
    rw [e, ← exp_add, ← exp_add]
    congr 1; ring
  have anti : AntitoneOn f (Icc 0 1) := by
    have der : ∀ t ∈ Icc (0:ℝ) 1, HasDerivAt f (-0.04 / (1 - 0.04 * t) - 0.925 / (0.925 * (2 + t)) + log p
        - (1 / 3 * log (1 - (0.25 + 0.06 * t) * K) + (1 + t) / 3 * (-(0.06 * K) / (1 - (0.25 + 0.06 * t) * K)))) t := by
      intro t ht
      have h1 := c1 t ht.1 ht.2
      have t1 := ht.2
      have t0 := ht.1
      have a1 : HasDerivAt (fun t : ℝ => 1 - 0.04 * t) (-0.04) t := by
        simpa using ((hasDerivAt_id t).const_mul (0.04:ℝ)).const_sub 1
      have a2 : HasDerivAt (fun t : ℝ => 0.925 * (2 + t)) 0.925 t := by
        simpa using ((hasDerivAt_id t).const_add (2:ℝ)).const_mul 0.925
      have a3 : HasDerivAt (fun t : ℝ => 1 - (0.25 + 0.06 * t) * K) (-(0.06 * K)) t := by
        simpa using ((((hasDerivAt_id t).const_mul (0.06:ℝ)).const_add 0.25).mul_const K).const_sub 1
      have a4 : HasDerivAt (fun t : ℝ => (1 + t) / 3) (1 / 3) t := by
        simpa using ((hasDerivAt_id t).const_add (1:ℝ)).div_const 3
      have a5 : HasDerivAt (fun t : ℝ => (1 + t) * log p) (log p) t := by
        simpa using ((hasDerivAt_id t).const_add (1:ℝ)).mul_const (log p)
      have l1 := a1.log (by linarith : (1:ℝ) - 0.04 * t ≠ 0)
      have l2 := a2.log (by linarith : (0.925:ℝ) * (2 + t) ≠ 0)
      have l3 := a3.log (by linarith : (1:ℝ) - (0.25 + 0.06 * t) * K ≠ 0)
      exact ((l1.sub l2).add a5).sub (a4.mul l3)
    refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc 0 1)
      (fun t ht => (der t ht).continuousAt.continuousWithinAt)
      (fun t ht => (der t (interior_subset ht)).hasDerivWithinAt) fun t ht => ?_
    have ht' := interior_subset (s := Icc (0:ℝ) 1) ht
    have t0 := ht'.1
    have t1 := ht'.2
    have h1 := c1 t t0 t1
    have d1 : -0.04 / (1 - 0.04 * t) ≤ -0.04 := by
      rw [div_le_iff₀ (by linarith)]; linarith
    have d2 : (1:ℝ)/3 ≤ 0.925 / (0.925 * (2 + t)) := by
      rw [le_div_iff₀ (by linarith)]; linarith
    have l64 : -0.4463 ≤ log (1 - (0.25 + 0.06 * t) * K) := by
      refine le_trans ?_ (log_le_log (by norm_num : (0:ℝ) < 0.64) h1)
      rw [le_log_iff_exp_le (by norm_num), show (-0.4463:ℝ) = -0.4463 from rfl, exp_neg,
        inv_le_comm₀ (exp_pos _) (by norm_num)]
      have := sum_le_exp_of_nonneg (show (0:ℝ) ≤ 0.4463 by norm_num) 8
      refine le_trans ?_ this
      norm_num [Finset.sum_range_succ, Nat.factorial]
    have d3 : -((1 + t) / 3 * (-(0.06 * K) / (1 - (0.25 + 0.06 * t) * K))) ≤ 0.08 := by
      have e : -((1 + t) / 3 * (-(0.06 * K) / (1 - (0.25 + 0.06 * t) * K)))
          = (1 + t) / 3 * (0.06 * K) / (1 - (0.25 + 0.06 * t) * K) := by ring
      rw [e, div_le_iff₀ (by linarith)]
      have : (1 + t) / 3 * (0.06 * K) ≤ 2 / 3 * (0.06 * 1.1427) :=
        mul_le_mul (by linarith) (by linarith) (by linarith) (by norm_num)
      linarith
    linarith
  rw [ex y (x0.trans xy) y1, ex x x0 (xy.trans y1), exp_le_exp]
  exact anti ⟨x0, xy.trans y1⟩ ⟨x0.trans xy, y1⟩ xy

/-- `T(x) < .65` -/
lemma r9p_Tx_65 {q x : ℝ} (q0 : 0 < q) (q1 : q ≤ 0.46) (x0 : 0 ≤ x) (x1 : x ≤ 1) : r9Tx q x ≤ 0.65 := by
  refine (r9p_Tx_anti q0 q1 le_rfl x0 x1).trans ?_
  have c := r9p_cube q0.le q1
  have k0 : 0 ≤ (q / 0.44) ^ 3 := pow_nonneg (div_nonneg q0.le (by norm_num)) 3
  have h1 : 0.714 ≤ 1 - (0.25 + 0.06 * 0) * (q / 0.44) ^ 3 := by linarith
  unfold r9Tx
  have e1 : (q / 0.44) ^ (1 + (0:ℝ)) ≤ 0.46 / 0.44 := by
    rw [add_zero, rpow_one]; exact div_le_div_of_nonneg_right q1 (by norm_num)
  have e2 : (1 - (0.25 + 0.06 * 0) * (q / 0.44) ^ 3) ^ (-((1 + (0:ℝ)) / 3)) ≤ 1.1189 := by
    refine (rpow_le_rpow_of_nonpos (by norm_num) h1 (by norm_num)).trans ?_
    refine le_of_pow_le_pow_left₀ (n := 3) (by norm_num) (by norm_num) ?_
    rw [← rpow_mul_natCast (by norm_num),
      show -((1 + (0:ℝ)) / 3) * ((3:ℕ):ℝ) = -1 by norm_num, rpow_neg_one]
    norm_num
  have m := mul_le_mul e1 e2 (rpow_nonneg (by linarith) _) (by norm_num)
  have := mul_le_mul_of_nonneg_left m (show (0:ℝ) ≤ (1 - 0.04 * 0) / (0.925 * (2 + 0)) by norm_num)
  rw [mul_assoc]
  exact this.trans (by norm_num)

/-- `3.2^n ≤ 1.49 + 1.56 e`, `n = 1/3 + e` -/
lemma r9p_32 {e : ℝ} (e0 : 0 ≤ e) (e1 : e ≤ 1/15) : (3.2:ℝ) ^ (1/3 + e) ≤ 1.49 + 1.56 * e := by
  have h13 : (3.2:ℝ) ^ (1/3 : ℝ) ≤ 1.474 := by
    refine le_of_pow_le_pow_left₀ (n := 3) (by norm_num) (by norm_num) ?_
    rw [← rpow_mul_natCast (by norm_num)]; norm_num
  have h25 : (3.2:ℝ) ^ (2/5 : ℝ) ≤ 1.594 := by
    refine le_of_pow_le_pow_left₀ (n := 5) (by norm_num) (by norm_num) ?_
    rw [← rpow_mul_natCast (by norm_num), show (2/5:ℝ) * ((5:ℕ):ℝ) = ((2:ℕ):ℝ) by norm_num, rpow_natCast]
    norm_num
  have s0 : 0 ≤ 15 * e := by linarith
  have s1 : 0 ≤ 1 - 15 * e := by linarith
  have c := (convexOn_rpow_left (b := 3.2) (by norm_num)).2 (mem_univ (1/3 : ℝ)) (mem_univ (2/5 : ℝ)) s1 s0 (by ring)
  simp only [smul_eq_mul] at c
  rw [show (1 - 15 * e) * (1/3) + 15 * e * (2/5) = 1/3 + e by ring] at c
  have m1 := mul_le_mul_of_nonneg_left h13 s1
  have m2 := mul_le_mul_of_nonneg_left h25 s0
  linarith

/-- the moment estimate: `g ≥ (g0 - .68 e)(1-w)` if `q ≤ .46`, and with `.34` if `q ≤ .30` -/
lemma r9p_g0 {a q g w K : ℝ} (ha : 0.6 ≤ a) (ha' : a ≤ 2/3) (q0 : 0 < q) (q1 : q ≤ 0.46) (w1 : w ≤ 1)
    (hg : q / ((3.2:ℝ) ^ (1 - a) - q) * (1 - w) ≤ g) (hK : 1.56 * q ≤ K * (1.49 - q) ^ 2) :
    (q / (1.49 - q) - K * (2/3 - a)) * (1 - w) ≤ g := by
  refine le_trans (mul_le_mul_of_nonneg_right ?_ (by linarith)) hg
  obtain ⟨e, he⟩ : ∃ e, e = 2/3 - a := ⟨_, rfl⟩
  have e0 : 0 ≤ e := by linarith
  have e1 : e ≤ 1/15 := by linarith
  have h := r9p_32 e0 e1
  rw [show 1/3 + e = 1 - a by rw [he]; ring] at h
  have p1 : (1:ℝ) ≤ (3.2:ℝ) ^ (1 - a) := one_le_rpow (by norm_num) (by linarith)
  have d : 0 < (3.2:ℝ) ^ (1 - a) - q := by linarith
  have d0 : 0 < 1.49 - q := by linarith
  have d2 : 0 < 1.49 + 1.56 * e - q := by linarith
  refine le_trans ?_ (div_le_div_of_nonneg_left q0.le d (by linarith : (3.2:ℝ) ^ (1 - a) - q ≤ 1.49 + 1.56 * e - q))
  rw [← he, le_div_iff₀ d2]
  have K0 : 0 ≤ K := by
    by_contra c
    have := mul_nonpos_of_nonpos_of_nonneg (le_of_lt (not_le.1 c)) (sq_nonneg (1.49 - q))
    linarith
  have e3 : (q / (1.49 - q) - K * e) * (1.49 + 1.56 * e - q)
      = q - (K * e * (1.49 - q) ^ 2 - 1.56 * q * e) / (1.49 - q) - 1.56 * K * e ^ 2 := by
    field_simp; ring
  rw [e3]
  have h1 : 0 ≤ (K * e * (1.49 - q) ^ 2 - 1.56 * q * e) / (1.49 - q) := by
    refine div_nonneg ?_ d0.le
    have := mul_le_mul_of_nonneg_right hK e0
    linarith only [this]
  have h2 : 0 ≤ 1.56 * K * e ^ 2 := by positivity
  linarith

/-- `S ≥ .617 q`, `X ≥ 1.85 q - 1.12 q e`, `k ≤ 1.25 + 1.25 e` -/
lemma r9p_SX {a q : ℝ} (ha : 0.6 ≤ a) (ha' : a ≤ 2/3) (q0 : 0 < q) :
    0.617 * q ≤ r9S a q ∧ 1.85 * q - 1.12 * q * (2/3 - a) ≤ r9X a q ∧ (1 + a) / (2 * a) ≤ 1.25 + 1.25 * (2/3 - a) := by
  have G : Gamma (2 - a) ≤ 0.90 := by
    have := r9_Gch (d := a) (by linarith) ha'
    linarith
  have G0 : 0 < Gamma (2 - a) := Gamma_pos_of_pos (by linarith)
  refine ⟨?_, ?_, ?_⟩
  · unfold r9S
    rw [le_div_iff₀ G0]
    have h1 : 5/9 ≤ 1 - a ^ 2 := by
      have := pow_le_pow_left₀ (by linarith : 0 ≤ a) ha' 2
      linarith
    have m := mul_le_mul_of_nonneg_left G (show 0 ≤ 0.617 * q by linarith)
    have m2 := mul_le_mul_of_nonneg_right h1 q0.le
    linarith only [m, m2, q0]
  · have eX : r9X a q = (1 + a) * q / Gamma (2 - a) := by
      unfold r9X r9S
      have : 1 - a ≠ 0 := by linarith
      have := G0.ne'
      field_simp; ring
    rw [eX, le_div_iff₀ G0]
    have c : 0 ≤ 1.85 * q - 1.12 * q * (2/3 - a) := by
      have := mul_le_mul_of_nonneg_left (show 2/3 - a ≤ 1/15 by linarith) (show 0 ≤ 1.12 * q by linarith)
      linarith
    have m := mul_le_mul_of_nonneg_left G c
    have m2 := mul_nonneg q0.le (show 0 ≤ 2/3 - a by linarith)
    nlinarith only [m, m2, q0, ha, ha']
  · rw [div_le_iff₀ (by linarith)]
    have := mul_nonneg (show 0 ≤ a - 0.6 by linarith) (show 0 ≤ 2/3 - a by linarith)
    linarith only [this, ha']

/-- (7): `M - Delta ≤ M0 + N x + 1.2 q e` -/
lemma r9p_seven {a b q x : ℝ} (ha : 0.6 ≤ a) (ha' : a ≤ 2/3) (b0 : 0 < b) (hb : b ≤ 2 * a - 1) (q0 : 0 < q)
    (q1 : q ≤ 0.46) (hx : x = 2 * ((a - b) / a) - 1) :
    (a - b) + r9S a q - r9Js a b q - r9D2 a b q
      ≤ (sqrt (1/3) - sqrt (0.617 * q)) ^ 2 + (0.334 - 0.375 * sqrt q - 0.20 * q) * x + 1.2 * q * (2/3 - a) := by
  have a0 : 0 < a := by linarith
  have n0 : 0 < 1 - a := by linarith
  have d0 : 0 < a - b := by linarith
  have F := r9_facts ha ha' b0 hb q0 q1
  obtain ⟨X0, X1, eS, r0, r1, Js0, J1, M0, DM, Ma, D0, D1⟩ := F
  obtain ⟨S617, _, _⟩ := r9p_SX ha ha' q0
  have S0 : 0 ≤ r9S a q := le_trans (by linarith) S617
  have Sn : r9S a q ≤ 1 - a := by
    rw [eS]; exact mul_le_of_le_one_left n0.le (by linarith)
  have z1 : (a - b) / a ≤ 1 := (div_le_one a0).2 (by linarith)
  have za : a * ((a - b) / a) = a - b := mul_div_cancel₀ _ a0.ne'
  have z2 : 1/2 ≤ (a - b) / a := by rw [le_div_iff₀ a0]; linarith
  have x0 : 0 ≤ x := by rw [hx]; linarith
  have x1 : x ≤ 1 := by rw [hx]; linarith
  have du : a - b ≤ (1 + x) / 3 := by
    have := mul_le_mul_of_nonneg_right ha' (show 0 ≤ (a - b) / a from div_nonneg d0.le a0.le)
    rw [hx]; linarith
  have dn : a - b - (1 - a) = x / 3 - (1 + (a - b) / a) * (2/3 - a) := by
    rw [hx]
    field_simp
    ring
  -- `M ≤ (√d - √S)²`
  have rJ : 2 * (sqrt (a - b) * sqrt (r9S a q)) ≤ r9Js a b q := by
    unfold r9Js
    have e : (a - b) * r9r a b q + r9S a q / r9r a b q - 2 * (sqrt (a - b) * sqrt (r9S a q))
        = (sqrt (a - b) * r9r a b q - sqrt (r9S a q)) ^ 2 / r9r a b q := by
      have h1 := sq_sqrt d0.le
      have h2 := sq_sqrt S0
      have := r0.ne'
      field_simp
      linear_combination (-(r9r a b q ^ 2)) * h1 - h2
    have : 0 ≤ (sqrt (a - b) * r9r a b q - sqrt (r9S a q)) ^ 2 / r9r a b q := div_nonneg (sq_nonneg _) r0.le
    linarith
  set s := sqrt (0.617 * q) with hs
  have s0 : 0 ≤ s := sqrt_nonneg _
  have sS : s ≤ sqrt (r9S a q) := sqrt_le_sqrt S617
  have Sd : sqrt (r9S a q) ≤ sqrt (a - b) := sqrt_le_sqrt (Sn.trans (by linarith))
  have M1 : (a - b) + r9S a q - r9Js a b q ≤ (sqrt (a - b) - s) ^ 2 := by
    have h1 := sq_sqrt d0.le
    have h2 := sq_sqrt S0
    have : (sqrt (a - b) - sqrt (r9S a q)) ^ 2 ≤ (sqrt (a - b) - s) ^ 2 :=
      pow_le_pow_left₀ (by linarith) (by linarith) 2
    have e : (sqrt (a - b) - sqrt (r9S a q)) ^ 2
        = (a - b) + r9S a q - 2 * (sqrt (a - b) * sqrt (r9S a q)) := by
      linear_combination h1 + h2
    linarith
  have t13 : s ≤ sqrt (1/3) := sqrt_le_sqrt (by linarith)
  have M2 : (sqrt (a - b) - s) ^ 2 ≤ (sqrt ((1 + x) / 3) - s) ^ 2 :=
    pow_le_pow_left₀ (by linarith) (by linarith [sqrt_le_sqrt du]) 2
  -- convexity in `x`
  have chordx : (sqrt ((1 + x) / 3) - s) ^ 2
      ≤ (1 - x) * (sqrt (1/3) - s) ^ 2 + x * (sqrt (2/3) - s) ^ 2 := by
    have h1 := sq_sqrt (show (0:ℝ) ≤ (1 + x) / 3 by linarith)
    have h2 := sq_sqrt (show (0:ℝ) ≤ 1/3 by norm_num)
    have h3 := sq_sqrt (show (0:ℝ) ≤ 2/3 by norm_num)
    have conc : (1 - x) * sqrt (1/3) + x * sqrt (2/3) ≤ sqrt ((1 + x) / 3) := by
      have c := strictConcaveOn_sqrt.concaveOn.2 (show (1/3:ℝ) ∈ Ici (0:ℝ) by norm_num)
        (show (2/3:ℝ) ∈ Ici (0:ℝ) by norm_num) (show 0 ≤ 1 - x by linarith) x0 (by ring)
      simp only [smul_eq_mul] at c
      rwa [show (1 - x) * (1/3) + x * (2/3) = (1 + x) / 3 by ring] at c
    have m := mul_le_mul_of_nonneg_left conc s0
    linear_combination h1 + (x - 1) * h2 - x * h3 + 2 * m
  have slope : (sqrt (2/3) - s) ^ 2 - (sqrt (1/3) - s) ^ 2 ≤ 0.334 - 0.375 * sqrt q := by
    have h2 := sq_sqrt (show (0:ℝ) ≤ 1/3 by norm_num)
    have h3 := sq_sqrt (show (0:ℝ) ≤ 2/3 by norm_num)
    have l1 : sqrt (1/3) ≤ 0.57736 := by rw [sqrt_le_left (by norm_num)]; norm_num
    have l2 : 0.81649 ≤ sqrt (2/3) := le_sqrt_of_sq_le (by norm_num)
    have l3 : 0.7854 * sqrt q ≤ s := by
      rw [hs, show (0.617 * q : ℝ) = 0.617 * q from rfl, sqrt_mul (by norm_num)]
      exact mul_le_mul_of_nonneg_right (le_sqrt_of_sq_le (by norm_num)) (sqrt_nonneg _)
    have m : 0.375 * sqrt q ≤ 2 * s * (sqrt (2/3) - sqrt (1/3)) := by
      have := mul_le_mul (mul_le_mul_of_nonneg_left l3 (by norm_num : (0:ℝ) ≤ 2))
        (show 0.23913 ≤ sqrt (2/3) - sqrt (1/3) by linarith) (by norm_num) (by linarith)
      linarith [sqrt_nonneg q]
    have e : (sqrt (2/3) - s) ^ 2 - (sqrt (1/3) - s) ^ 2 = 1/3 - 2 * s * (sqrt (2/3) - sqrt (1/3)) := by
      linear_combination h3 - h2
    rw [e]; linarith
  have eD : r9D2 a b q = 0.6 * q * (x / 3 - (1 + (a - b) / a) * (2/3 - a)) := by
    unfold r9D2; rw [← dn]; ring
  have ze : 0.6 * q * ((1 + (a - b) / a) * (2/3 - a)) ≤ 1.2 * q * (2/3 - a) := by
    have := mul_le_mul_of_nonneg_right (show 1 + (a - b) / a ≤ 2 by linarith) (show 0 ≤ 2/3 - a by linarith)
    have := mul_le_mul_of_nonneg_left this (show 0 ≤ 0.6 * q by linarith)
    linarith only [this]
  have sl := mul_le_mul_of_nonneg_left slope x0
  rw [eD]
  linarith only [M1, M2, chordx, sl, ze]

/-- `M0 ≤ .022`, `.461 M0 ≤ .026 - .052 q` on `[.30, .46]` -/
lemma r9p_M0 {q : ℝ} (q1 : 0.30 ≤ q) (q2 : q ≤ 0.46) :
    (sqrt (1/3) - sqrt (0.617 * q)) ^ 2 ≤ 0.022 ∧ 0.461 * (sqrt (1/3) - sqrt (0.617 * q)) ^ 2 ≤ 0.026 - 0.052 * q := by
  have q0 : 0 ≤ q := by linarith
  set t := sqrt q with ht
  have t2 : t ^ 2 = q := sq_sqrt q0
  have t0 : 0.5477 ≤ t := le_sqrt_of_sq_le (by nlinarith only [q1])
  have t1 : t ≤ 0.67824 := by rw [ht, sqrt_le_left (by norm_num)]; nlinarith only [q2]
  have es : sqrt (0.617 * q) = sqrt 0.617 * t := sqrt_mul (by norm_num) _
  have l1 : sqrt (1/3) ≤ 0.577351 := by rw [sqrt_le_left (by norm_num)]; norm_num
  have l2 : 0.57735 ≤ sqrt (1/3) := le_sqrt_of_sq_le (by norm_num)
  have l3 : 0.785493 ≤ sqrt 0.617 := le_sqrt_of_sq_le (by norm_num)
  have l4 : sqrt 0.617 ≤ 0.785494 := by rw [sqrt_le_left (by norm_num)]; norm_num
  have u1 : 0.785493 * t ≤ sqrt 0.617 * t := mul_le_mul_of_nonneg_right l3 (by linarith)
  have u2 : sqrt 0.617 * t ≤ 0.785494 * t := mul_le_mul_of_nonneg_right l4 (by linarith)
  have D0 : 0 ≤ sqrt (1/3) - sqrt (0.617 * q) := by rw [es]; linarith
  have D1 : sqrt (1/3) - sqrt (0.617 * q) ≤ 0.577351 - 0.785493 * t := by rw [es]; linarith
  have h := pow_le_pow_left₀ D0 D1 2
  have p : 0 ≤ (t - 0.5477) * (0.67824 - t) := mul_nonneg (by linarith) (by linarith)
  constructor
  · refine h.trans ?_
    have : 0.577351 - 0.785493 * t ≤ 0.1472 := by linarith
    have := pow_le_pow_left₀ (D0.trans D1) this 2
    exact this.trans (by norm_num)
  · have m := mul_le_mul_of_nonneg_left h (show (0:ℝ) ≤ 0.461 by norm_num)
    refine m.trans ?_
    rw [← t2]
    nlinarith only [p, t0, t1]

/-- `G_a ≥ .884` -/
lemma r9p_Gl {x : ℝ} (h1 : 1.33 ≤ x) (h2 : x ≤ 1.40) : 0.884 ≤ Gamma x := by
  have G := Gamma32
  have x0 : 0 < x := by linarith
  have d0 : (0:ℝ) ≤ 3/2 - x := by linarith
  have l : log (x + ((40:ℕ):ℝ) + (3/2 - x)) ≤ 3.7267 := by
    rw [show x + ((40:ℕ):ℝ) + (3/2 - x) = 41.5 by push_cast; ring]
    exact log_le_of (by norm_num) 3 0.7267 (by norm_num) (by norm_num) rfl (by norm_num)
  have dif := lG_diff_le (x := x) (d := 3/2 - x) x0 d0 40
  rw [add_sub_cancel] at dif
  have s : (3/2 - x) * 3.72 ≤ ∑ i ∈ Finset.range 40, 2 * (3/2 - x) / (2 * (x + (i:ℝ)) + (3/2 - x)) := by
    have hs : (3.72:ℝ) ≤ ∑ i ∈ Finset.range 40, 2 / (2.9 + 2 * (i:ℝ)) := by norm_num [Finset.sum_range_succ]
    refine le_trans (mul_le_mul_of_nonneg_left hs d0) ?_
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    have i0 := i.cast_nonneg (α := ℝ)
    rw [mul_div_assoc', mul_comm (3/2 - x) 2]
    refine div_le_div_of_nonneg_left (by linarith only [d0]) (by linarith only [i0, x0]) (by linarith only [h2])
  have key : -0.0025 ≤ lG x - lG (3/2) := by
    have m := mul_le_mul_of_nonneg_left l d0
    linarith
  have p := Gamma_pos_of_pos x0
  have e : Gamma x = Gamma (3/2) * exp (lG x - lG (3/2)) := by
    rw [lG, lG, exp_sub, exp_log p, exp_log (Gamma_pos_of_pos (by norm_num))]
    field_simp
  rw [e]
  have : 0.9975 ≤ exp (lG x - lG (3/2)) := by
    have := add_one_le_exp (lG x - lG (3/2)); linarith
  have := mul_le_mul G.1 this (by norm_num) (Gamma_pos_of_pos (by norm_num : (0:ℝ) < 3/2)).le
  linarith

/-- (8): `B ≥ (1+1.5e) B0 - .461 y P`, and the same with the third loss `.776 y (P-.54)_+` -/
lemma r9p_eight {a b P : ℝ} (ha : 0.6 ≤ a) (ha' : a ≤ 2/3) (b0 : 0 < b) (hb : b ≤ 2 * a - 1)
    (P0 : 0 ≤ P) (P1 : P ≤ 1.06) :
    (1 + 1.5 * (2/3 - a)) * (1.108 * (1 - (2 * ((a - b) / a) - 1)) + 1.326 * (2 * ((a - b) / a) - 1)
        + 0.177 * (2 * ((a - b) / a) - 1) * (1 - (2 * ((a - b) / a) - 1)))
      - 0.461 * (1 - (2 * ((a - b) / a) - 1)) * P - 0.776 * (1 - (2 * ((a - b) / a) - 1)) * max (P - 0.54) 0
      ≤ Gamma (2 - a) / a * (1 - b ^ 2 - b * (0.38 + 0.95 * P + 1.60 * max (P - 0.54) 0)) / Gamma (2 - b) := by
  have a0 : 0 < a := by linarith
  have b3 : b ≤ 1/3 := by linarith
  set y := 1 - (2 * ((a - b) / a) - 1) with hy
  have eb : b = a * y / 2 := by rw [hy]; field_simp; ring
  have x_eq : 2 * ((a - b) / a) - 1 = 1 - y := by rw [hy]; ring
  rw [x_eq]
  have y0 : 0 ≤ y := by
    have : y = 2 * b / a := by rw [hy]; field_simp; ring
    rw [this]; positivity
  have y1 : y ≤ 1 := by
    have : y = 2 * b / a := by rw [hy]; field_simp; ring
    rw [this, div_le_one a0]; linarith
  set Q := max (P - 0.54) 0 with hQ
  have Q0 : 0 ≤ Q := le_max_right _ _
  have Q1 : Q ≤ 0.52 := max_le (by linarith) (by norm_num)
  have G : 0.884 ≤ Gamma (2 - a) := r9p_Gl (by linarith) (by linarith)
  have Gb0 : 0 < Gamma (2 - b) := Gamma_pos_of_pos (by linarith)
  have Gb := r9_Gb b0.le b3
  set br := 1 - b ^ 2 - b * (0.38 + 0.95 * P + 1.60 * Q) with hbr
  have br0 : 0 ≤ br := by
    have h1 : 0.38 + 0.95 * P + 1.60 * Q ≤ 2.22 := by linarith
    have h2 := mul_le_mul b3 h1 (by linarith : 0 ≤ 0.38 + 0.95 * P + 1.60 * Q) (by norm_num)
    have h3 := pow_le_pow_left₀ b0.le b3 2
    rw [hbr]; nlinarith only [h2, h3]
  have low : 0.884 / a * (1 + 0.29 * b) * br ≤ Gamma (2 - a) / a * br / Gamma (2 - b) := by
    have h1 : 1 + 0.29 * b ≤ (Gamma (2 - b))⁻¹ := by
      rw [le_inv_comm₀ (by linarith) Gb0, ← one_div, le_div_iff₀ (by linarith)]
      exact Gb
    rw [div_eq_mul_inv (Gamma (2 - a) / a * br)]
    have h2 : 0.884 / a ≤ Gamma (2 - a) / a := div_le_div_of_nonneg_right G a0.le
    have := mul_le_mul (mul_le_mul_of_nonneg_right h2 br0) h1 (by linarith)
      (mul_nonneg (div_nonneg (by linarith) a0.le) br0)
    linarith only [this]
  refine le_trans ?_ low
  have split : 0.884 / a * (1 + 0.29 * b) * br
      = 0.884 / a * ((1 - b ^ 2 - 0.38 * b) * (1 + 0.29 * b))
        - 0.884 * (b / a) * (1 + 0.29 * b) * (0.95 * P + 1.60 * Q) := by
    rw [hbr]; ring
  rw [split]
  have C1 : 1.326 * (1 + 1.5 * (2/3 - a)) ≤ 0.884 / a := by
    rw [le_div_iff₀ a0]
    have := mul_nonneg (show 0 ≤ 2/3 - a by linarith) (show 0 ≤ 2/3 - a by linarith)
    nlinarith only [this]
  have C2 : 1.108 * y + 1.326 * (1 - y) + 0.177 * (1 - y) * y
      ≤ 1.326 * ((1 - b ^ 2 - 0.38 * b) * (1 + 0.29 * b)) := by
    have by3 : b ≤ y / 3 := by
      rw [eb]
      have := mul_le_mul_of_nonneg_right ha' y0
      linarith
    have mono : (1 - (y/3) ^ 2 - 0.38 * (y/3)) * (1 + 0.29 * (y/3))
        ≤ (1 - b ^ 2 - 0.38 * b) * (1 + 0.29 * b) := by
      have e : (1 - b ^ 2 - 0.38 * b) * (1 + 0.29 * b) - (1 - (y/3) ^ 2 - 0.38 * (y/3)) * (1 + 0.29 * (y/3))
          = (y/3 - b) * (0.09 + 1.1102 * (b + y/3) + 0.29 * (b ^ 2 + b * (y/3) + (y/3) ^ 2)) := by ring
      have : 0 ≤ (y/3 - b) * (0.09 + 1.1102 * (b + y/3) + 0.29 * (b ^ 2 + b * (y/3) + (y/3) ^ 2)) :=
        mul_nonneg (by linarith) (by
          have : 0 ≤ b * (y/3) := mul_nonneg b0.le (by linarith)
          nlinarith only [this, b0, y0, sq_nonneg b, sq_nonneg (y/3)])
      linarith
    refine le_trans ?_ (mul_le_mul_of_nonneg_left mono (by norm_num))
    have h1 := mul_nonneg y0 (show 0 ≤ 1 - y by linarith)
    have h2 := mul_nonneg h1 y0
    nlinarith only [h1, h2, y0, y1]
  have B00 : 0 ≤ 1.108 * y + 1.326 * (1 - y) + 0.177 * (1 - y) * y := by
    have h1 := mul_nonneg y0 (show 0 ≤ 1 - y by linarith)
    linarith
  have main : (1 + 1.5 * (2/3 - a)) * (1.108 * y + 1.326 * (1 - y) + 0.177 * (1 - y) * y)
      ≤ 0.884 / a * ((1 - b ^ 2 - 0.38 * b) * (1 + 0.29 * b)) := by
    have p : 0 ≤ (1 - b ^ 2 - 0.38 * b) * (1 + 0.29 * b) := by
      have := le_trans B00 C2
      linarith
    have h1 := mul_le_mul_of_nonneg_left C2 (show 0 ≤ 1 + 1.5 * (2/3 - a) by linarith)
    have h2 := mul_le_mul_of_nonneg_right C1 p
    linarith only [h1, h2]
  have loss : 0.884 * (b / a) * (1 + 0.29 * b) * (0.95 * P + 1.60 * Q) ≤ 0.461 * y * P + 0.776 * y * Q := by
    have e : b / a = y / 2 := by rw [eb]; field_simp
    rw [e]
    have h1 : 1 + 0.29 * b ≤ 1 + 0.29 / 3 := by linarith
    have h2 : 0 ≤ 0.95 * P + 1.60 * Q := by linarith
    have := mul_le_mul_of_nonneg_left h1 (show 0 ≤ 0.884 * (y / 2) * (0.95 * P + 1.60 * Q) from
      mul_nonneg (by linarith) h2)
    have yP := mul_nonneg y0 P0
    have yQ := mul_nonneg y0 Q0
    nlinarith only [this, yP, yQ]
  linarith only [main, loss]

end
end Smol1
