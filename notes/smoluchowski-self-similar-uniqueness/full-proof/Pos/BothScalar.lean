import Pos.BothScalar1
/-! C1, the common scalar estimates of C2-C8, and the cost bound (K) of C0.
Also imported: `Jc_table`, `Aa_table`, `Aa_line`, `Gb29`, `Gb36` (BothScalar1); `tan2`, `tan65`, `tan45` (BothProf). -/
open MeasureTheory Set Filter Topology Real Bio.smoluchowski_self_similar_uniqueness
namespace Smol1
noncomputable section

/-! ## `H_a(y) = Hs a y / a` -/
lemma Hs_summable {j y : ℝ} (j0 : 0 < j) (j1 : j < 1) (y0 : -0.5 ≤ y) :
    Summable fun i : ℕ => hc j (i + 1) / (i + 1 + y) := by
  refine Summable.of_nonneg_of_le (fun i => ?_) (fun i => ?_) ((summable_hc_div j0 j1).mul_left 2)
  all_goals
    have h := (hc_pos j0 j1 (i+1)).le
    have i0 := i.cast_nonneg (α := ℝ)
    have p : (0:ℝ) < i + 1 + y := by linarith
  · positivity
  · rw [mul_div_assoc', div_le_div_iff₀ p (by positivity)]
    nlinarith [mul_nonneg h (show (0:ℝ) ≤ i + 1 + 2 * y by linarith)]

lemma Hs_zero {a : ℝ} (a0 : 0 < a) (a1 : a < 1) : Hs a 0 = 1 + a - a ^ 2 - (1 + a) * (1 - a) ^ 2 * Sl a := by
  have h := (Hs_summable a0 a1 (y := 0) (by norm_num)).tsum_eq_zero_add
  have e : ∑' i : ℕ, hc a (i + 1 + 1) / (((i + 1 : ℕ) : ℝ) + 1 + 0) = S2 a := by
    unfold S2; refine tsum_congr fun i => ?_; push_cast; ring_nf
  have c1 : hc a 1 = (1 - a) * (1 + a / 2) * a := by
    rw [hc_eq, pf_succ, pf_zero]; push_cast; ring
  rw [e, S2_eq a0 a1] at h
  unfold Hs; rw [h, c1]; simp

/-- partial sums and a telescoping tail -/
lemma Sl_ge {a : ℝ} (a0 : 0 ≤ a) (a1 : a < 1) (N : ℕ) :
    ∑ k ∈ Finset.range N, 1 / (((k:ℝ) + 1) * (k + 2 - a)) + 1 / (N + 1) ≤ Sl a := by
  have s := Sl_summable a0 a1
  unfold Sl
  rw [← s.sum_add_tsum_nat_add N]
  refine add_le_add le_rfl ?_
  have t := tel_hasSum (a := (N:ℝ) + 1) (by positivity)
  refine hasSum_le (fun k => ?_) t ((summable_nat_add_iff N).2 s).hasSum
  have k0 := k.cast_nonneg (α := ℝ)
  have N0 := N.cast_nonneg (α := ℝ)
  have p : (0:ℝ) < k + (N + 1) := by positivity
  push_cast
  rw [show (k:ℝ) + 1 + (N + 1) = k + (N+1) + 1 by ring, div_sub_div _ _ p.ne' (by positivity),
    show 1 * ((k:ℝ) + (N+1) + 1) - (k + (N+1)) * 1 = 1 by ring]
  refine one_div_le_one_div_of_le (mul_pos (by positivity) (by linarith)) ?_
  refine mul_le_mul (by linarith) (by linarith) (by linarith) p.le

lemma Sl_low {a c : ℝ} (a0 : 0 ≤ a) (ac : a ≤ c) (c1 : c < 1) (a1 : a ≤ c) :
    Sl a ≤ Sl c := by
  refine Summable.tsum_le_tsum (fun k => ?_) (Sl_summable a0 (ac.trans_lt c1)) (Sl_summable (a0.trans ac) c1)
  have k0 := k.cast_nonneg (α := ℝ)
  exact one_div_le_one_div_of_le (mul_pos (by positivity) (by linarith))
    (mul_le_mul_of_nonneg_left (by linarith) (by positivity))

lemma Sl133 {a : ℝ} (a0 : 2 / 3 ≤ a) (a1 : a < 1) : 1.33 ≤ Sl a := by
  refine le_trans ?_ (Sl_low (a := 2/3) (by norm_num) a0 a1 a0)
  refine le_trans ?_ (Sl_ge (by norm_num) (by norm_num) 8)
  simp only [Finset.sum_range_succ, Finset.sum_range_zero]; norm_num
lemma Sl141 {a : ℝ} (a0 : 0.82 ≤ a) (a1 : a < 1) : 1.41 ≤ Sl a := by
  refine le_trans ?_ (Sl_low (a := 0.82) (by norm_num) a0 a1 a0)
  refine le_trans ?_ (Sl_ge (by norm_num) (by norm_num) 8)
  simp only [Finset.sum_range_succ, Finset.sum_range_zero]; norm_num
/-- `S_n ≥ ζ(2) - n ζ(3)` -/
lemma Sl_zeta {a : ℝ} (a0 : 0 ≤ a) (a1 : a < 1) : 1.64 - 1.23 * (1 - a) ≤ Sl a := by
  have z2 : HasSum (fun k : ℕ => 1 / ((k:ℝ) + 1) ^ 2) (π ^ 2 / 6) := by
    have h := (hasSum_nat_add_iff' 1).2 hasSum_zeta_two
    simpa using h
  have s3 : Summable fun k : ℕ => 1 / ((k:ℝ) + 1) ^ 3 := by
    have := (summable_nat_add_iff 1).2 (Real.summable_one_div_nat_pow.2 (show 1 < 3 by norm_num))
    simpa using this
  have z3 : ∑' k : ℕ, 1 / ((k:ℝ) + 1) ^ 3 ≤ 1.23 := by
    rw [← s3.sum_add_tsum_nat_add 3]
    have t : HasSum (fun k : ℕ => (1 / (((k:ℝ) + 3) * (k + 4))) / 2 - (1 / (((k:ℝ) + 4) * (k + 5))) / 2) (1 / 24) := by
      have h := ((tel_hasSum (a := 3) (by norm_num)).sub (tel_hasSum (a := 4) (by norm_num))).div_const 2
      rw [show ((1:ℝ) / 3 - 1 / 4) / 2 = 1 / 24 by norm_num] at h
      refine h.congr_fun fun k => ?_
      have k0 := k.cast_nonneg (α := ℝ)
      have : (k:ℝ) + 3 ≠ 0 := by positivity
      have : (k:ℝ) + 4 ≠ 0 := by positivity
      have : (k:ℝ) + 5 ≠ 0 := by positivity
      rw [show (k:ℝ) + 1 + 3 = k + 4 by ring, show (k:ℝ) + 1 + 4 = k + 5 by ring]
      field_simp; ring
    have le : ∑' k : ℕ, 1 / ((((k + 3 : ℕ)) : ℝ) + 1) ^ 3 ≤ 1 / 24 := by
      refine hasSum_le (fun k => ?_) ((summable_nat_add_iff 3).2 s3).hasSum t
      have k0 := k.cast_nonneg (α := ℝ)
      have e : (1 / (((k:ℝ) + 3) * (k + 4))) / 2 - (1 / (((k:ℝ) + 4) * (k + 5))) / 2
          = 1 / (((k:ℝ) + 3) * (k + 4) * (k + 5)) := by field_simp; ring
      rw [e]; push_cast
      refine one_div_le_one_div_of_le (by positivity) ?_
      nlinarith [mul_nonneg k0 k0]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero]
    norm_num at le ⊢; linarith
  have h := z2.sub (s3.hasSum.mul_left (1 - a))
  have le : π ^ 2 / 6 - (1 - a) * ∑' k : ℕ, 1 / ((k:ℝ) + 1) ^ 3 ≤ Sl a := by
    refine hasSum_le (fun k => ?_) h (Sl_summable a0 a1).hasSum
    have k0 := k.cast_nonneg (α := ℝ)
    set x := (k:ℝ) + 1 with hx
    have x0 : 0 < x := by positivity
    have n0 : 0 < 1 - a := by linarith
    rw [show (k:ℝ) + 2 - a = x + (1 - a) by rw [hx]; ring]
    have e : 1 / (x * (x + (1 - a))) - (1 / x ^ 2 - (1 - a) * (1 / x ^ 3)) = (1 - a)^2 / (x^3 * (x + (1 - a))) := by
      field_simp; ring
    have : 0 ≤ (1 - a)^2 / (x^3 * (x + (1 - a))) := by positivity
    linarith
  have p : 1.64 ≤ π ^ 2 / 6 := by nlinarith [pi_gt_d4]
  have := mul_le_mul_of_nonneg_left z3 (show 0 ≤ 1 - a by linarith)
  linarith

/-- `H_a(0) ≤ (2 - a - n²(1+(1+a)S))/a` for any lower bound `S` of `S_n` -/
lemma Ha0_le {a S : ℝ} (a0 : 0 < a) (a1 : a < 1) (h : S ≤ Sl a) :
    Hs a 0 / a ≤ (2 - a - (1 - a) ^ 2 * (1 + (1 + a) * S)) / a := by
  refine div_le_div_of_nonneg_right ?_ a0.le
  rw [Hs_zero a0 a1]
  have := mul_le_mul_of_nonneg_left h (show 0 ≤ (1 + a) * (1 - a) ^ 2 by have := sq_nonneg (1 - a); positivity)
  nlinarith

theorem Ha0_table {a : ℝ} (a0 : 2 / 3 ≤ a) (a1 : a ≤ 0.85) :
    (a ≤ 0.70 → Hs a 0 / a ≤ 1.464) ∧ (0.70 ≤ a → a ≤ 0.75 → Hs a 0 / a ≤ 1.44) ∧
    (0.75 ≤ a → a ≤ 0.80 → Hs a 0 / a ≤ 1.331 + 1.30 * (0.80 - a)) ∧ (a ≤ 0.80 → Hs a 0 / a ≤ 1.47) ∧
    (0.80 ≤ a → Hs a 0 / a ≤ 1.262 + 1.50 * (0.85 - a)) := by
  have a00 : 0 < a := by linarith
  have h := Ha0_le a00 (by linarith) (Sl133 a0 (by linarith))
  refine ⟨fun u => h.trans ?_, fun l u => h.trans ?_, fun l u => h.trans ?_, fun u => h.trans ?_, fun l => h.trans ?_⟩
  all_goals rw [div_le_iff₀ a00]
  · nlinarith [mul_nonneg (sub_nonneg.2 a0) (sub_nonneg.2 u), mul_nonneg (mul_nonneg (sub_nonneg.2 a0) (sub_nonneg.2 u)) a00.le]
  · nlinarith [mul_nonneg (sub_nonneg.2 l) (sub_nonneg.2 u), mul_nonneg (mul_nonneg (sub_nonneg.2 l) (sub_nonneg.2 u)) a00.le]
  · nlinarith [mul_nonneg (sub_nonneg.2 l) (sub_nonneg.2 u), mul_nonneg (mul_nonneg (sub_nonneg.2 l) (sub_nonneg.2 u)) a00.le]
  · nlinarith [mul_nonneg (sub_nonneg.2 a0) (sub_nonneg.2 u), mul_nonneg (mul_nonneg (sub_nonneg.2 a0) (sub_nonneg.2 u)) a00.le]
  · nlinarith [mul_nonneg (sub_nonneg.2 l) (sub_nonneg.2 a1), mul_nonneg (mul_nonneg (sub_nonneg.2 l) (sub_nonneg.2 a1)) a00.le]

/-- `H_a(0) - H_a(y) ≥ Σ_{i≤m} L_i y/(i(i+y))` -/
lemma Ha_le {a y : ℝ} (a0 : 0 < a) (a1 : a < 1) (y0 : 0 ≤ y) (m : ℕ) (L : ℕ → ℝ) (h : ∀ i < m, L i ≤ Jc a (i + 1)) :
    Hs a y / a ≤ Hs a 0 / a - ∑ i ∈ Finset.range m, L i * y / ((i + 1) * (i + 1 + y)) := by
  have s0 := (Hs_summable a0 a1 (y := 0) (by norm_num)).hasSum
  have sy := (Hs_summable a0 a1 (y := y) (by linarith)).hasSum
  have d := (s0.sub sy).div_const a
  have e : ∀ i : ℕ, (hc a (i + 1) / (i + 1 + 0) - hc a (i + 1) / (i + 1 + y)) / a
      = Jc a (i + 1) * y / ((i + 1) * (i + 1 + y)) := fun i => by
    have : (0:ℝ) < i + 1 + y := by positivity
    unfold Jc; field_simp; ring
  simp only [e] at d
  have le := sum_le_hasSum (Finset.range m) (fun i _ => by
    have : 0 ≤ Jc a (i + 1) := div_nonneg (hc_pos a0 a1 _).le a0.le
    positivity) d
  have : ∑ i ∈ Finset.range m, L i * y / ((i + 1) * (i + 1 + y))
      ≤ ∑ i ∈ Finset.range m, Jc a (i + 1) * y / ((i + 1) * (i + 1 + y)) :=
    Finset.sum_le_sum fun i hi => div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right (h i (Finset.mem_range.1 hi)) y0) (by positivity)
  have := this.trans le
  rw [sub_div] at this
  unfold Hs; linarith

/-- `H_ν` decreases -/
lemma Hs_anti {a y y' : ℝ} (a0 : 0 < a) (a1 : a < 1) (y0 : -0.5 ≤ y) (yy : y ≤ y') : Hs a y' ≤ Hs a y := by
  refine Summable.tsum_le_tsum (fun i => ?_) (Hs_summable a0 a1 (y0.trans yy)) (Hs_summable a0 a1 y0)
  have i0 := i.cast_nonneg (α := ℝ)
  exact div_le_div_of_nonneg_left (hc_pos a0 a1 _).le (by linarith) (by linarith)

theorem Ha_half {a : ℝ} (a0 : 2 / 3 ≤ a) :
    (a ≤ 0.80 → Hs a 0.50 / a ≤ min 1.28 (1.20 + 1.60 * (0.80 - a))) ∧
    (0.82 ≤ a → a ≤ 0.85 → Hs a 0.50 / a ≤ 1.154 + 1.50 * (0.85 - a)) := by
  have a00 : 0 < a := by linarith
  have J := fun n => Jc_table a0 (n := n)
  refine ⟨fun u => ?_, fun l u => ?_⟩
  · have a1 : a < 1 := by linarith
    have T := Ha0_table a0 (by linarith)
    have at47 : Hs a 0.50 / a ≤ Hs a 0.47 / a :=
      div_le_div_of_nonneg_right (Hs_anti a00 a1 (by norm_num) (by norm_num)) a00.le
    rcases le_total a 0.70 with h1 | h1
    · have b := Ha_le a00 a1 (y := 0.47) (by norm_num) 7 (fun i => L70.getD i 0) (fun i hi => (J i).1 hi h1)
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, L70, List.getD_cons_zero, List.getD_cons_succ] at b
      norm_num only at b
      have t := T.1 h1
      refine le_min ?_ ?_ <;> norm_num only at at47 b t ⊢ <;> linarith
    rcases le_total a 0.75 with h2 | h2
    · have b := Ha_le a00 a1 (y := 0.50) (by norm_num) 5 (fun i => L75.getD i 0) (fun i hi => (J i).2.1 hi h2)
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, L75, List.getD_cons_zero, List.getD_cons_succ] at b
      have t := T.2.1 h1 h2
      refine le_min ?_ ?_ <;> norm_num only at b t h2 ⊢ <;> linarith
    · have b := Ha_le a00 a1 (y := 0.50) (by norm_num) 5 (fun i => L80.getD i 0) (fun i hi => (J i).2.2.1 hi u)
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, L80, List.getD_cons_zero, List.getD_cons_succ] at b
      have t := T.2.2.1 h2 u
      refine le_min ?_ ?_ <;> norm_num only at b t h2 ⊢ <;> linarith
  · have a1 : a < 1 := by linarith
    have t : Hs a 0 / a ≤ 1.258 + 1.50 * (0.85 - a) := by
      refine (Ha0_le a00 a1 (Sl141 l a1)).trans ?_
      rw [div_le_iff₀ a00]
      nlinarith [mul_nonneg (sub_nonneg.2 l) (sub_nonneg.2 u), mul_nonneg (mul_nonneg (sub_nonneg.2 l) (sub_nonneg.2 u)) a00.le]
    have b := Ha_le a00 a1 (y := 0.50) (by norm_num) 6 (fun i => L85.getD i 0) (fun i hi => (J i).2.2.2.1 hi u)
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, L85, List.getD_cons_zero, List.getD_cons_succ] at b
    norm_num only at b t ⊢; linarith

/-! ## The ceilings for `q` -/
/-- the tangent ceiling as a function of `a` -/
def Kt (c0 c1 a : ℝ) : ℝ := (a / c0) ^ a * ((1 - a) / c1) ^ (1 - a)

lemma Kt_le {c0 c1 a1 a2 a Z : ℝ} (c00 : 0 < c0) (c10 : 0 < c1) (p1 : 0 < a1) (p2 : a2 < 1) (l : a1 ≤ a) (u : a ≤ a2)
    (h1 : Kt c0 c1 a1 ≤ Z) (h2 : Kt c0 c1 a2 ≤ Z) : Kt c0 c1 a ≤ Z := by
  have pos : ∀ x : ℝ, 0 < x → x < 1 → 0 < Kt c0 c1 x := fun x x0 x1 =>
    mul_pos (rpow_pos_of_pos (div_pos x0 c00) _) (rpow_pos_of_pos (div_pos (by linarith) c10) _)
  set g : ℝ → ℝ := fun x => x * log x + (1 - x) * log (1 - x) - x * log c0 - (1 - x) * log c1 with hg
  have e : ∀ x : ℝ, 0 < x → x < 1 → log (Kt c0 c1 x) = g x := fun x x0 x1 => by
    have m : 0 < 1 - x := by linarith
    rw [Kt, log_mul (rpow_pos_of_pos (div_pos x0 c00) _).ne' (rpow_pos_of_pos (div_pos m c10) _).ne',
      log_rpow (div_pos x0 c00), log_rpow (div_pos m c10), log_div x0.ne' c00.ne', log_div m.ne' c10.ne']
    simp only [hg]; ring
  have cv : ConvexOn ℝ (Icc 0 1) g := by
    have A : ConvexOn ℝ (Icc (0:ℝ) 1) (fun x => x * log x) :=
      Real.convexOn_mul_log.subset (fun x hx => hx.1) (convex_Icc _ _)
    have B : ConvexOn ℝ (Icc (0:ℝ) 1) (fun x => (1 - x) * log (1 - x)) := by
      refine ⟨convex_Icc _ _, fun x hx y hy s t s0 t0 st => ?_⟩
      have h := Real.convexOn_mul_log.2 (show 1 - x ∈ Ici (0:ℝ) by simpa using hx.2)
        (show 1 - y ∈ Ici (0:ℝ) by simpa using hy.2) s0 t0 st
      simp only [smul_eq_mul] at h ⊢
      have e : s * (1 - x) + t * (1 - y) = 1 - (s * x + t * y) := by linear_combination st
      rwa [e] at h
    refine ⟨convex_Icc _ _, fun x hx y hy s t s0 t0 st => ?_⟩
    have a := A.2 hx hy s0 t0 st
    have b := B.2 hx hy s0 t0 st
    simp only [smul_eq_mul] at a b ⊢
    have e : t = 1 - s := by linarith
    simp only [hg]; subst e; nlinarith
  have a0 : 0 < a := p1.trans_le l
  have a1' : a < 1 := u.trans_lt p2
  have q1 : a1 < 1 := l.trans_lt a1'
  have q2 : 0 < a2 := a0.trans_le u
  have m := cv.le_max_of_mem_Icc (show a1 ∈ Icc (0:ℝ) 1 from ⟨p1.le, q1.le⟩)
    (show a2 ∈ Icc (0:ℝ) 1 from ⟨q2.le, p2.le⟩) ⟨l, u⟩
  have Z0 : 0 < Z := (pos a1 p1 q1).trans_le h1
  rw [← log_le_log_iff (pos a a0 a1') Z0, e a a0 a1']
  refine m.trans (max_le ?_ ?_)
  · rw [← e a1 p1 q1]; exact log_le_log (pos a1 p1 q1) h1
  · rw [← e a2 q2 p2]; exact log_le_log (pos a2 q2 p2) h2

/-- endpoint values by rational arithmetic, `a = k/m` -/
lemma Kt_check {c0 c1 a Z : ℝ} (k j m : ℕ) (m0 : 0 < m) (e : a * m = k) (e' : (1 - a) * m = j) (c00 : 0 < c0)
    (c10 : 0 < c1) (a0 : 0 ≤ a) (a1 : a ≤ 1) (Z0 : 0 ≤ Z) (h : (a / c0) ^ k * ((1 - a) / c1) ^ j ≤ Z ^ m) :
    Kt c0 c1 a ≤ Z := by
  have x : 0 ≤ a / c0 := div_nonneg a0 c00.le
  have y : 0 ≤ (1 - a) / c1 := div_nonneg (by linarith) c10.le
  refine le_of_pow_le_pow_left₀ m0.ne' Z0 (le_trans (le_of_eq ?_) h)
  rw [Kt, mul_pow, ← rpow_natCast ((a / c0) ^ a) m, ← rpow_mul x, e, rpow_natCast,
    ← rpow_natCast (((1 - a) / c1) ^ (1 - a)) m, ← rpow_mul y, e', rpow_natCast]

/-- `q ≤ Z` and (W), from a tangent and the two ends of an `a` interval -/
lemma ceil_of {a b P q u w M c0 c1 a1 a2 Z : ℝ} (pt : Pt a b P q u w M) (c00 : 0 < c0) (c10 : 0 < c1)
    (tan : ∀ v : ℝ, 0 < v → (c0 + c1 * v) * ed v ≤ v * k0 v) (p1 : 0 < a1) (p2 : a2 < 1) (l : a1 ≤ a) (h : a ≤ a2)
    (h1 : Kt c0 c1 a1 ≤ Z) (h2 : Kt c0 c1 a2 ≤ Z) :
    q ≤ Z ∧ q ≤ Z * (w / (1 - a)) ^ (1 - a) * exp (1 - a - w) := by
  have k := Kt_le c00 c10 p1 p2 l h h1 h2
  have c := pt.ceil c0 c1 c00 c10 tan
  have n0 : 0 < 1 - a := by linarith
  refine ⟨c.1.trans k, c.2.trans ?_⟩
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right k
    (rpow_nonneg (div_nonneg pt.adm.w0.le n0.le) _)) (exp_pos _).le

theorem q_table {a b P q u w M : ℝ} (pt : Pt a b P q u w M) :
    (2/3 ≤ a → a ≤ 0.70 → q ≤ 0.439 ∧ q ≤ 0.439 * (w / (1 - a)) ^ (1 - a) * exp (1 - a - w)) ∧
    (0.70 ≤ a → a ≤ 0.75 → q ≤ 0.434 ∧ q ≤ 0.434 * (w / (1 - a)) ^ (1 - a) * exp (1 - a - w)) ∧
    (0.75 ≤ a → a ≤ 0.85 → q ≤ 0.424 ∧ q ≤ 0.424 * (w / (1 - a)) ^ (1 - a) * exp (1 - a - w)) ∧
    (0.82 ≤ a → a ≤ 0.87 → q ≤ 0.423 ∧ q ≤ 0.423 * (w / (1 - a)) ^ (1 - a) * exp (1 - a - w)) ∧
    (0.82 ≤ a → a ≤ 0.85 → q ≤ 0.4204 ∧ q ≤ 0.4204 * (w / (1 - a)) ^ (1 - a) * exp (1 - a - w)) := by
  refine ⟨fun l h => ?_, fun l h => ?_, fun l h => ?_, fun l h => ?_, fun l h => ?_⟩
  · refine ceil_of (c0 := 16/9) (c1 := 5/9) pt (by norm_num) (by norm_num) (fun v v0 => tan2 v0)
      (by norm_num) (by norm_num) l h ?_ ?_
    · refine Kt_check 2 1 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num) (by norm_num)
    · refine Kt_check 7 3 10 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num) (by norm_num)
  · refine ceil_of (c0 := 16/9) (c1 := 5/9) pt (by norm_num) (by norm_num) (fun v v0 => tan2 v0)
      (by norm_num) (by norm_num) l h ?_ ?_
    · refine Kt_check 7 3 10 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num) (by norm_num)
    · refine Kt_check 3 1 4 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num) (by norm_num)
  · refine ceil_of (c0 := 48/25) (c1 := 7/15) pt (by norm_num) (by norm_num) (fun v v0 => tan65 v0)
      (by norm_num) (by norm_num) l h ?_ ?_
    · refine Kt_check 3 1 4 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num) (by norm_num)
    · refine Kt_check 17 3 20 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num) (by norm_num)
  · refine ceil_of (c0 := 442/225) (c1 := 19/45) pt (by norm_num) (by norm_num) (fun v v0 => tan45 v0)
      (by norm_num) (by norm_num) l h ?_ ?_
    · refine Kt_check 41 9 50 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num) (by norm_num)
    · refine Kt_check 87 13 100 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num) (by norm_num)
  · refine ceil_of (c0 := 442/225) (c1 := 19/45) pt (by norm_num) (by norm_num) (fun v v0 => tan45 v0)
      (by norm_num) (by norm_num) l h ?_ ?_
    · refine Kt_check 41 9 50 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num) (by norm_num)
    · refine Kt_check 17 3 20 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num) (by norm_num)

/-- for `w ≤ n' ≤ n` the right side of (W) increases when `n` is lowered -/
lemma W_mono {w m n : ℝ} (w0 : 0 < w) (wm : w ≤ m) (mn : m ≤ n) :
    (w / n) ^ n * exp (n - w) ≤ (w / m) ^ m * exp (m - w) := by
  have m0 : 0 < m := w0.trans_le wm
  have n0 : 0 < n := m0.trans_le mn
  rw [rpow_def_of_pos (div_pos w0 n0), rpow_def_of_pos (div_pos w0 m0), ← exp_add, ← exp_add]
  refine exp_le_exp.2 ?_
  have e : log (w / n) = log (w / m) - log (n / m) := by
    rw [log_div w0.ne' n0.ne', log_div w0.ne' m0.ne', log_div n0.ne' m0.ne']; ring
  have h1 : log (w / m) ≤ 0 := log_nonpos (div_pos w0 m0).le ((div_le_one m0).2 wm)
  have h2 : n - m ≤ n * log (n / m) := by
    have h := one_sub_inv_le_log_of_pos (div_pos n0 m0)
    rw [inv_div] at h
    have := mul_le_mul_of_nonneg_left h n0.le
    rwa [mul_sub, mul_one, mul_div_cancel₀ _ n0.ne'] at this
  rw [e]
  nlinarith [mul_nonpos_of_nonpos_of_nonneg h1 (sub_nonneg.2 mn)]

/-! ## (T) -/
lemma P_le {a b P q u w M : ℝ} (h : Adm a b P q u w M) (b0 : 0 < b) (b1 : b < 1) : P ≤ 2 ^ (-b) := by
  by_contra c
  have c' := not_le.1 c
  have m : 0 < 1 - b := by linarith
  have l : (2:ℝ) ^ (1 - b) ≤ 2 * P := by
    rw [show 1 - b = 1 + -b by ring, rpow_add two_pos, rpow_one]; linarith
  have r : (2:ℝ) ^ b ≤ (2 * P) ^ (b / (1 - b)) := by
    refine le_trans (le_of_eq ?_) (rpow_le_rpow (rpow_nonneg zero_le_two _) l (div_nonneg b0.le m.le))
    rw [← rpow_mul zero_le_two]; congr 1; field_simp
  have one : (2:ℝ) ^ (-b) * 2 ^ b = 1 := by rw [← rpow_add two_pos, neg_add_cancel, rpow_zero]
  have := mul_lt_mul c' r (rpow_pos_of_pos two_pos _) h.P0.le
  rw [one] at this
  linarith [h.Pw, h.wu, h.u1]
lemma P_ge {a b P q u w M : ℝ} (h : Adm a b P q u w M) (b0 : 0 < b) (a0 : 0 < a) : w * q ^ (b / a) ≤ P := by
  have u0 : 0 < u := h.w0.trans_le h.wu
  have e : 0 ≤ b / a := div_nonneg b0.le a0.le
  have x : (u / q) ^ (b / a) * q ^ (b / a) ≤ 1 := by
    rw [← mul_rpow (div_nonneg u0.le h.Q0.le) h.Q0.le, div_mul_cancel₀ _ h.Q0.ne']
    exact rpow_le_one u0.le h.u1.le e
  refine (mul_le_mul_of_nonneg_right h.wP (rpow_nonneg h.Q0.le _)).trans ?_
  rw [mul_assoc]; exact mul_le_of_le_one_right h.P0.le x
/-- `R = g/(1-w) ≥ q/(M^n - q)` -/
lemma R_ge {a b P q u w M : ℝ} (h : Adm a b P q u w M) : q * (1 - w) ≤ (M ^ (1 - a) - q) * (1 - u) := by
  have := h.I1
  nlinarith
/-- a proposed ceiling `M0` for the tilted mean -/
lemma M_le {a b P q u w M M0 : ℝ} (h : Adm a b P q u w M) (b0 : 0 ≤ b) (b1 : b ≤ 1) (a0 : 0 ≤ a) (a1 : a ≤ 1)
    (m1 : 1 ≤ M0) (c : 1 + P * M0 ^ b + q * M0 ^ a ≤ M0) : M ≤ M0 := by
  by_contra x
  have x' := not_le.1 x
  have M00 : 0 < M0 := by linarith
  have r1 : 1 < M / M0 := (one_lt_div M00).2 x'
  have pw : ∀ e : ℝ, 0 ≤ e → e ≤ 1 → M ^ e ≤ (M / M0) * M0 ^ e := fun e e0 e1 => by
    have : M ^ e = (M / M0) ^ e * M0 ^ e := by
      rw [← mul_rpow (by linarith) M00.le, div_mul_cancel₀ _ M00.ne']
    rw [this]
    refine mul_le_mul_of_nonneg_right ?_ (rpow_nonneg M00.le _)
    exact (rpow_le_rpow_of_exponent_le r1.le e1).trans_eq (rpow_one _)
  have m2 := h.M2
  rw [max_eq_right (show 1 ≤ M by linarith)] at m2
  have nn : 0 ≤ 2 * (1 - u) * (1 - w) / (2 - u - w) := by
    have g : 0 < 1 - u := by linarith [h.u1]
    have l : 0 < 1 - w := by linarith [h.u1, h.wu]
    have : 0 < 2 - u - w := by linarith
    positivity
  have p := mul_le_mul_of_nonneg_left (pw b b0 b1) h.P0.le
  have q' := mul_le_mul_of_nonneg_left (pw a a0 a1) h.Q0.le
  have key := mul_le_mul_of_nonneg_left c (show 0 ≤ M / M0 by linarith)
  rw [div_mul_cancel₀ _ M00.ne'] at key
  nlinarith

/-! ## (K): the cost when `B = 0` -/
lemma log_bound {x : ℝ} (x0 : 0 ≤ x) (x1 : x < 1) : -log (1 - x) - x ≤ x ^ 2 / (2 * (1 - x) ^ (2/3 : ℝ)) := by
  set g : ℝ → ℝ := fun x => x ^ 2 / 2 * (1 - x) ^ (-(2/3) : ℝ) + x + log (1 - x) with hg
  have d : ∀ y : ℝ, y < 1 → HasDerivAt g (y * (1 - y) ^ (-(2/3) : ℝ) + y ^ 2 / 3 * (1 - y) ^ (-(5/3) : ℝ) + 1
      - 1 / (1 - y)) y := fun y y1 => by
    have m : (1:ℝ) - y ≠ 0 := by linarith
    have i : HasDerivAt (fun y : ℝ => 1 - y) (-1) y := by simpa using (hasDerivAt_id y).const_sub 1
    have h := ((((hasDerivAt_pow 2 y).div_const 2).mul (i.rpow_const (p := -(2/3)) (Or.inl m))).add (hasDerivAt_id y)).add
      (i.log m)
    refine h.congr_deriv ?_
    rw [show (-(2/3) : ℝ) - 1 = -(5/3) by norm_num]
    push_cast; ring
  have m : MonotoneOn g (Ico 0 1) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ico _ _) (fun y hy => (d y hy.2).continuousAt.continuousWithinAt)
      (fun y hy => ?_) fun y hy => ?_
    all_goals rw [interior_Ico] at hy
    · exact (d y hy.2).differentiableAt.differentiableWithinAt
    rw [(d y hy.2).deriv]
    have p : 0 < 1 - y := by linarith [hy.2]
    set r := (1 - y) ^ (-(5/3) : ℝ) with hr
    have r0 : 0 < r := rpow_pos_of_pos p _
    have e1 : (1 - y) ^ (-(2/3) : ℝ) = r * (1 - y) := by
      rw [hr, show (-(2/3) : ℝ) = -(5/3) + 1 by norm_num, rpow_add p, rpow_one]
    have e2 : 1 / (1 - y) = r * (1 - y) ^ (2/3 : ℝ) := by
      rw [hr, ← rpow_add p, show (-(5/3) : ℝ) + 2/3 = -1 by norm_num, rpow_neg_one, one_div]
    have e3 : (1:ℝ) = r * (1 - y) ^ (5/3 : ℝ) := by
      rw [hr, ← rpow_add p, show (-(5/3) : ℝ) + 5/3 = 0 by norm_num, rpow_zero]
    have e4 : (1 - y) ^ (5/3 : ℝ) = (1 - y) ^ (2/3 : ℝ) * (1 - y) := by
      rw [show (5/3 : ℝ) = 2/3 + 1 by norm_num, rpow_add p, rpow_one]
    have bern : (1 - y) ^ (2/3 : ℝ) ≤ 1 - 2 * y / 3 := by
      have h := rpow_one_add_le_one_add_mul_self (s := -y) (by linarith [hy.2]) (p := 2/3) (by norm_num) (by norm_num)
      rw [← sub_eq_add_neg] at h; linarith
    set s := (1 - y) ^ (2/3 : ℝ) with hs
    rw [e1, e2]
    rw [e4] at e3
    have e5 : y * (r * (1 - y)) + y ^ 2 / 3 * r + 1 - r * s = y * r * (1 - 2 * y / 3 - s) := by
      linear_combination e3
    rw [e5]
    exact mul_nonneg (mul_nonneg hy.1.le r0.le) (by linarith)
  have h := m (show (0:ℝ) ∈ Ico (0:ℝ) 1 by simp) ⟨x0, x1⟩ x0
  have g0 : g 0 = 0 := by simp [hg]
  rw [g0] at h
  have p : 0 < 1 - x := by linarith
  have e : x ^ 2 / (2 * (1 - x) ^ (2/3 : ℝ)) = x ^ 2 / 2 * (1 - x) ^ (-(2/3) : ℝ) := by
    rw [rpow_neg p.le]; field_simp
  rw [e]; simp only [hg] at h; linarith

/-- the first bound of (K), in `x = 1 - f` -/
lemma K_third {p x : ℝ} (p2 : 2 ≤ p) (x0 : 0 ≤ x) (x1 : x ≤ 1) : p * (exp (-(p * x)) - (1 - x) ^ p) ≤ 1 / 3 := by
  have p0 : 0 < p := by linarith
  set g : ℝ → ℝ := fun x => p * (exp (-(p * x)) - (1 - x) ^ p) with hg
  have cg : Continuous g := by
    have : Continuous fun x : ℝ => (1 - x) ^ p := (continuous_const.sub continuous_id).rpow_const fun _ => Or.inr p0.le
    rw [hg]; fun_prop
  obtain ⟨y, hy, mx⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.2 zero_le_one) cg.continuousOn
  refine (mx (show x ∈ Icc (0:ℝ) 1 from ⟨x0, x1⟩)).trans ?_
  have e1 : (2.7182818283:ℝ) < exp 1 := Real.exp_one_gt_d9
  rcases eq_or_lt_of_le hy.1 with h0 | h0
  · simp only [hg, ← h0, mul_zero, neg_zero, exp_zero, sub_zero, one_rpow, sub_self]; norm_num
  rcases eq_or_lt_of_le hy.2 with h1 | h1
  · have e : g y = p * exp (-p) := by
      simp only [hg, h1, sub_self, zero_rpow p0.ne', sub_zero, mul_one]
    rw [e]
    have a : p * exp (-p) ≤ 2 * exp (-2) := by
      have h := add_one_le_exp (p - 2)
      have : p ≤ 2 * exp (p - 2) := by linarith
      refine (mul_le_mul_of_nonneg_right this (exp_pos _).le).trans_eq ?_
      rw [mul_assoc, ← exp_add]; ring_nf
    have b : exp (-2) ≤ 1 / 6 := by
      rw [exp_neg, one_div]
      refine inv_anti₀ (by norm_num) ?_
      rw [show (2:ℝ) = 1 + 1 by norm_num, exp_add]; nlinarith
    linarith
  -- interior maximum
  have d : HasDerivAt g (p * (exp (-(p * y)) * -p - -1 * p * (1 - y) ^ (p - 1))) y := by
    have i : HasDerivAt (fun y : ℝ => 1 - y) (-1) y := by simpa using (hasDerivAt_id y).const_sub 1
    have a : HasDerivAt (fun y : ℝ => exp (-(p * y))) (exp (-(p * y)) * -p) y := by
      simpa using (((hasDerivAt_id y).const_mul p).neg).exp
    exact (a.sub (i.rpow_const (p := p) (Or.inl (by linarith)))).const_mul p
  have z := (mx.isLocalMax (Icc_mem_nhds h0 h1)).hasDerivAt_eq_zero d
  have crit : exp (-(p * y)) = (1 - y) ^ (p - 1) := by
    have : p * p * (exp (-(p * y)) - (1 - y) ^ (p - 1)) = 0 := by linear_combination (-1:ℝ) * z
    have := (mul_eq_zero.1 this).resolve_left (by positivity)
    linarith
  have m : 0 < 1 - y := by linarith
  have val : g y = p * y * exp (-(p * y)) := by
    have e : (1 - y) ^ p = (1 - y) ^ (p - 1) * (1 - y) := by
      conv_lhs => rw [show p = (p - 1) + 1 by ring]
      rw [rpow_add m, rpow_one]
    simp only [hg]; rw [e, ← crit]; ring
  have py : 1.55 ≤ p * y := by
    rcases le_total y 0.775 with c | c
    · -- `-log(1-y) ≤ y/(1-y/1.55)`
      have lg : -log (1 - y) ≤ y / (1 - y / 1.55) := by
        set h : ℝ → ℝ := fun u => u / (1 - u / 1.55) + log (1 - u) with hh
        have dh : ∀ u : ℝ, 0 ≤ u → u ≤ 0.775 → HasDerivAt h (1 / (1 - u / 1.55) ^ 2 - 1 / (1 - u)) u := fun u u0 u1 => by
          have a : (1:ℝ) - u / 1.55 ≠ 0 := by
            have : u / 1.55 ≤ 1 / 2 := by rw [div_le_iff₀ (by norm_num)]; linarith
            linarith
          have b : (1:ℝ) - u ≠ 0 := by linarith
          have i : HasDerivAt (fun u : ℝ => 1 - u) (-1) u := by simpa using (hasDerivAt_id u).const_sub 1
          have j := ((hasDerivAt_id u).div_const 1.55).const_sub 1
          refine (((hasDerivAt_id u).div j a).add (i.log b)).congr_deriv ?_
          simp only [id]; field_simp; ring
        have sgn : ∀ u : ℝ, 0 ≤ u → u ≤ 0.775 →
            1 / (1 - u / 1.55) ^ 2 - 1 / (1 - u) = u * ((2 / 1.55 - 1) - u / 1.55 ^ 2) / ((1 - u / 1.55) ^ 2 * (1 - u)) := by
          intro u u0 u1
          have a : (1:ℝ) - u / 1.55 ≠ 0 := by
            have : u / 1.55 ≤ 1 / 2 := by rw [div_le_iff₀ (by norm_num)]; linarith
            linarith
          have b : (1:ℝ) - u ≠ 0 := by linarith
          rw [div_sub_div _ _ (pow_ne_zero 2 a) b]; congr 1; ring
        have h00 : h 0 = 0 := by simp [hh]
        have cont : ∀ u : ℝ, 0 ≤ u → u ≤ 0.775 → ContinuousAt h u := fun u u0 u1 => (dh u u0 u1).continuousAt
        have key : 0 ≤ h y := by
          rcases le_total y 0.6975 with c1 | c1
          · have mono : MonotoneOn h (Icc 0 0.6975) := by
              refine monotoneOn_of_deriv_nonneg (convex_Icc _ _)
                (fun u hu => (cont u hu.1 (hu.2.trans (by norm_num))).continuousWithinAt)
                (fun u hu => ?_) fun u hu => ?_
              all_goals rw [interior_Icc] at hu
              · exact (dh u hu.1.le (hu.2.le.trans (by norm_num))).differentiableAt.differentiableWithinAt
              rw [(dh u hu.1.le (hu.2.le.trans (by norm_num))).deriv, sgn u hu.1.le (hu.2.le.trans (by norm_num))]
              have : (0:ℝ) ≤ 1 - u := by linarith [hu.2]
              refine div_nonneg (mul_nonneg hu.1.le ?_) (mul_nonneg (sq_nonneg _) this)
              have : u / 1.55 ^ 2 ≤ 2 / 1.55 - 1 := by
                rw [div_le_iff₀ (by norm_num)]; norm_num; linarith [hu.2]
              linarith
            have := mono (show (0:ℝ) ∈ Icc (0:ℝ) 0.6975 by norm_num) ⟨h0.le, c1⟩ h0.le
            rwa [h00] at this
          · have anti : AntitoneOn h (Icc 0.6975 0.775) := by
              refine antitoneOn_of_deriv_nonpos (convex_Icc _ _)
                (fun u hu => (cont u (le_trans (by norm_num) hu.1) hu.2).continuousWithinAt)
                (fun u hu => ?_) fun u hu => ?_
              all_goals
                rw [interior_Icc] at hu
                have u0 : (0:ℝ) ≤ u := le_trans (by norm_num) hu.1.le
              · exact (dh u u0 hu.2.le).differentiableAt.differentiableWithinAt
              rw [(dh u u0 hu.2.le).deriv, sgn u u0 hu.2.le]
              have : (0:ℝ) ≤ 1 - u := by linarith [hu.2]
              refine div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos u0 ?_) (mul_nonneg (sq_nonneg _) this)
              have : 2 / 1.55 - 1 ≤ u / 1.55 ^ 2 := by
                rw [le_div_iff₀ (by norm_num)]; norm_num; linarith [hu.1]
              linarith
            have m := anti ⟨c1, c⟩ (show (0.775:ℝ) ∈ Icc (0.6975:ℝ) 0.775 by norm_num) c
            refine le_trans ?_ m
            have w : -(1.55:ℝ) ≤ log 0.225 := by
              rw [le_log_iff_exp_le (by norm_num), exp_neg, inv_le_comm₀ (exp_pos _) (by norm_num)]
              have := Real.sum_le_exp_of_nonneg (x := 1.55) (by norm_num) 8
              simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial] at this
              push_cast at this
              refine le_trans ?_ this; norm_num
            have v : (0.775:ℝ) / (1 - 0.775 / 1.55) = 1.55 := by norm_num
            simp only [hh]
            rw [v, show (1:ℝ) - 0.775 = 0.225 by norm_num]; linarith
        simp only [hh] at key; linarith
      have e : p * y = (p - 1) * -log (1 - y) := by
        have h := congrArg log crit
        rw [log_exp, log_rpow m] at h
        linear_combination (-1:ℝ) * h
      have dy : (0:ℝ) < 1 - y / 1.55 := by
        have : y / 1.55 ≤ 1 / 2 := by rw [div_le_iff₀ (by norm_num)]; linarith
        linarith
      have h := mul_le_mul_of_nonneg_left lg (show 0 ≤ p - 1 by linarith)
      rw [← e, mul_div_assoc', le_div_iff₀ dy] at h
      have : p * (1 - y / 1.55) ≤ p - 1 := by
        refine le_of_mul_le_mul_right ?_ h0
        nlinarith
      have e2 : p * (1 - y / 1.55) = p - p * y / 1.55 := by ring
      rw [e2] at this
      have : 1 ≤ p * y / 1.55 := by linarith
      rwa [le_div_iff₀ (by norm_num), one_mul] at this
    · nlinarith
  rw [val]
  have a : p * y * exp (-(p * y)) ≤ 1.55 * exp (-1.55) := by
    set t := p * y with ht
    have h := add_one_le_exp (t - 1.55)
    have : t ≤ 1.55 * exp (t - 1.55) := by linarith
    refine (mul_le_mul_of_nonneg_right this (exp_pos _).le).trans_eq ?_
    rw [mul_assoc, ← exp_add]; ring_nf
  have b : exp (-1.55) ≤ 0.215 := by
    rw [exp_neg, inv_le_comm₀ (exp_pos _) (by norm_num)]
    have := Real.sum_le_exp_of_nonneg (x := 1.55) (by norm_num) 8
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial] at this
    push_cast at this
    refine le_trans ?_ this; norm_num
  linarith
lemma K_D {x y : ℝ} (x0 : 0 ≤ x) (c : x ≤ 2/3) (y0 : 0 ≤ y) :
    y ^ 3 * exp (-y) * 2 ≤ (2 * (1 - x) ^ (2/3 : ℝ) + y * x / 2) ^ 2 := by
  have m : 0 < 1 - x := by linarith
  set s := (1 - x) ^ (2/3 : ℝ) with hs
  have low : 1 - x ≤ s := by
    have h := rpow_le_rpow_of_exponent_ge m (by linarith) (show (2/3:ℝ) ≤ 1 by norm_num)
    rwa [rpow_one] at h
  set D := 2 * s + y * x / 2 with hD
  have yx := mul_nonneg y0 x0
  have D1 : min 2 (0.96 + y / 3) ≤ D := by
    have c3 : (0.48:ℝ) ≤ (1/3 : ℝ) ^ (2/3 : ℝ) := by
      refine le_of_pow_le_pow_left₀ (n := 3) (by norm_num) (rpow_nonneg (by norm_num) _) ?_
      rw [← rpow_natCast ((1/3:ℝ) ^ (2/3:ℝ)) 3, ← rpow_mul (by norm_num),
        show (2/3:ℝ) * ((3:ℕ):ℝ) = ((2:ℕ):ℝ) by norm_num, rpow_natCast]
      norm_num
    have conc : (1 - 3 * x / 2) * 1 + (3 * x / 2) * (1/3 : ℝ) ^ (2/3 : ℝ) ≤ s := by
      have h := (Real.concaveOn_rpow (p := 2/3) (by norm_num) (by norm_num)).2 (show (1:ℝ) ∈ Ici 0 by norm_num)
        (show (1/3:ℝ) ∈ Ici 0 by norm_num) (show 0 ≤ 1 - 3 * x / 2 by linarith) (show 0 ≤ 3 * x / 2 by linarith) (by ring)
      simp only [smul_eq_mul, one_rpow] at h
      rwa [show (1 - 3 * x / 2) * 1 + 3 * x / 2 * (1 / 3) = 1 - x by ring] at h
    have := mul_le_mul_of_nonneg_left c3 (show 0 ≤ 3 * x / 2 by linarith)
    have a := mul_le_mul_of_nonneg_left (min_le_left (2:ℝ) (0.96 + y / 3)) (show 0 ≤ 1 - 3 * x / 2 by linarith)
    have b := mul_le_mul_of_nonneg_left (min_le_right (2:ℝ) (0.96 + y / 3)) (show 0 ≤ 3 * x / 2 by linarith)
    rw [hD]; linarith
  have D2 : min 4 (1.28 * y) ≤ D ^ 2 := by
    rcases le_or_gt 2 D with c1 | c1
    · exact (min_le_left _ _).trans (by nlinarith)
    · refine (min_le_right _ _).trans ?_
      have h : 0.96 + y / 3 ≤ D := by
        rcases le_total 2 (0.96 + y / 3) with c2 | c2
        · rw [min_eq_left c2] at D1; exact absurd D1 (not_le.2 c1)
        · rwa [min_eq_right c2] at D1
      have := pow_le_pow_left₀ (by linarith : (0:ℝ) ≤ 0.96 + y / 3) h 2
      nlinarith [sq_nonneg (0.96 - y / 3)]
  have pw : ∀ n : ℕ, 0 < n → (y / n) ^ n * exp 1 ^ n ≤ exp y := by
    intro n n0
    have n0' : (0:ℝ) < n := by exact_mod_cast n0
    have h : y / n * exp 1 ≤ exp (y / n) := by
      have a := mul_le_mul_of_nonneg_right (add_one_le_exp (y / n - 1)) (exp_pos 1).le
      rwa [sub_add_cancel, ← exp_add, sub_add_cancel] at a
    have b := pow_le_pow_left₀ (mul_nonneg (div_nonneg y0 n0'.le) (exp_pos 1).le) h n
    have e : exp (y / n) ^ n = exp y := by rw [← exp_nat_mul, mul_div_cancel₀ _ n0'.ne']
    rwa [mul_pow, e] at b
  have e1 : (2.718:ℝ) ≤ exp 1 := by linarith [Real.exp_one_gt_d9]
  refine le_trans (le_min ?_ ?_) D2
  all_goals rw [exp_neg, mul_right_comm, ← div_eq_mul_inv, div_le_iff₀ (exp_pos _)]
  · have h := pw 3 (by norm_num)
    have k : (2.718:ℝ) ^ 3 ≤ exp 1 ^ 3 := pow_le_pow_left₀ (by norm_num) e1 3
    have := mul_le_mul_of_nonneg_left k (show 0 ≤ (y / 3) ^ 3 by positivity)
    norm_num at h this ⊢
    nlinarith [pow_nonneg y0 3]
  · have h := pw 2 (by norm_num)
    have k : (2.718:ℝ) ^ 2 ≤ exp 1 ^ 2 := pow_le_pow_left₀ (by norm_num) e1 2
    have := mul_le_mul_of_nonneg_left k (show 0 ≤ (y / 2) ^ 2 by positivity)
    norm_num at h this ⊢
    nlinarith [mul_le_mul_of_nonneg_left (this.trans h) y0, pow_nonneg y0 3]

/-- the second bound of (K) -/
lemma K_half {p x : ℝ} (p2 : 2 ≤ p) (x0 : 0 ≤ x) (x1 : x < 1) :
    p * exp (-(p * x)) * (1 - ((1 - x) * exp x) ^ p) ^ 2 ≤ x / 2 := by
  have p0 : 0 < p := by linarith
  have m : 0 < 1 - x := by linarith
  set ρ := ((1 - x) * exp x) ^ p with hρ
  have b0 : 0 < (1 - x) * exp x := mul_pos m (exp_pos _)
  have ρ0 : 0 < ρ := rpow_pos_of_pos b0 _
  have le1 : (1 - x) * exp x ≤ 1 := by
    have h := mul_le_mul_of_nonneg_right (show 1 - x ≤ exp (-x) by linarith [add_one_le_exp (-x)]) (exp_pos x).le
    rwa [← exp_add, neg_add_cancel, exp_zero] at h
  have ρ1 : ρ ≤ 1 := rpow_le_one b0.le le1 p0.le
  have lr : log ρ = -(p * (-log (1 - x) - x)) := by
    rw [hρ, log_rpow b0, log_mul m.ne' (exp_pos _).ne', log_exp]; ring
  rcases le_total (2/3) x with c | c
  · have third := K_third p2 x0 x1.le
    have e : p * exp (-(p * x)) * (1 - ρ) = p * (exp (-(p * x)) - (1 - x) ^ p) := by
      have : exp (-(p * x)) * ρ = (1 - x) ^ p := by
        rw [hρ, mul_rpow m.le (exp_pos _).le, ← exp_mul, mul_left_comm, ← exp_add,
          show -(p * x) + x * p = 0 by ring, exp_zero, mul_one]
      linear_combination (-p) * this
    have nn : 0 ≤ p * exp (-(p * x)) * (1 - ρ) :=
      mul_nonneg (mul_nonneg p0.le (exp_pos _).le) (by linarith)
    have : p * exp (-(p * x)) * (1 - ρ) ^ 2 ≤ p * exp (-(p * x)) * (1 - ρ) := by
      rw [sq, ← mul_assoc]; exact mul_le_of_le_one_right nn (by linarith)
    linarith
  set y := p * x with hy
  have y0 : 0 ≤ y := mul_nonneg p0.le x0
  set z := p * (-log (1 - x) - x) with hz
  have z0 : 0 ≤ z := mul_nonneg p0.le (by linarith [log_le_sub_one_of_pos m])
  set s := (1 - x) ^ (2/3 : ℝ) with hs
  have s0 : 0 < s := rpow_pos_of_pos m _
  have bern : s ≤ 1 - 2 * x / 3 := by
    have h := rpow_one_add_le_one_add_mul_self (s := -x) (by linarith) (p := 2/3) (by norm_num) (by norm_num)
    rw [← sub_eq_add_neg] at h; linarith
  have slow : 1/3 ≤ s := by
    have h := rpow_le_rpow_of_exponent_ge m (by linarith) (show (2/3:ℝ) ≤ 1 by norm_num)
    rw [rpow_one] at h; linarith
  have zb : z * (2 * s) ≤ y * x := by
    have h := mul_le_mul_of_nonneg_left (log_bound x0 x1) p0.le
    rw [← hz, ← hs, mul_div_assoc', le_div_iff₀ (by positivity)] at h
    refine h.trans_eq ?_
    rw [hy]; ring
  have r1 : (1 - ρ) * (1 + z / 2) ≤ z := by
    set g : ℝ → ℝ := fun z => (1 + z / 2) * exp (-z) - 1 + z / 2 with hg
    have d : ∀ u, HasDerivAt g (1/2 - (1 + u) / 2 * exp (-u)) u := fun u => by
      have h := (((((hasDerivAt_id u).div_const 2).const_add 1).mul (hasDerivAt_id u).neg.exp).sub_const 1).add
        ((hasDerivAt_id u).div_const 2)
      refine h.congr_deriv ?_
      simp only [id, Pi.neg_apply]; ring
    have mono : Monotone g := monotone_of_hasDerivAt_nonneg d fun u => by
      have h := mul_le_mul_of_nonneg_right (add_one_le_exp u) (exp_pos (-u)).le
      rw [← exp_add, add_neg_cancel, exp_zero] at h
      show (0:ℝ) ≤ 1/2 - (1 + u) / 2 * exp (-u)
      linarith
    have h := mono z0
    have e : ρ = exp (-z) := by rw [← lr, exp_log ρ0]
    simp only [hg, zero_div, add_zero, neg_zero, exp_zero, mul_one, sub_self] at h
    rw [← e] at h; linarith
  set D := 2 * s + y * x / 2 with hD
  have D0 : 0 < D := by have := mul_nonneg y0 x0; positivity
  have r2 : (1 - ρ) * D ≤ y * x := by
    have h := mul_le_mul_of_nonneg_left zb (show 0 ≤ 1 + z / 2 by linarith)
    have h2 : (1 - ρ) * D * (1 + z / 2) ≤ y * x * (1 + z / 2) := by
      have a := mul_le_mul_of_nonneg_right r1 D0.le
      have e1 : (1 - ρ) * D * (1 + z/2) = (1 - ρ) * (1 + z / 2) * D := by ring
      rw [e1]
      refine a.trans ?_
      have : z * D = z * (2 * s) + z * (y * x) / 2 := by rw [hD]; ring
      have e2 : y * x * (1 + z / 2) = y * x + z * (y * x) / 2 := by ring
      rw [this, e2]; linarith
    exact le_of_mul_le_mul_right h2 (by linarith)
  have sq : y ^ 3 * exp (-y) * 2 ≤ D ^ 2 := by
    rw [hD, hs]; exact K_D x0 (by linarith) y0
  -- assemble
  have key : (p * (1 - ρ)) ^ 2 * D ^ 2 ≤ y ^ 4 := by
    have h := mul_le_mul_of_nonneg_left r2 p0.le
    have h' : p * (1 - ρ) * D ≤ y ^ 2 := by
      refine le_trans (le_of_eq (by ring)) (h.trans_eq ?_)
      rw [hy]; ring
    have := pow_le_pow_left₀ (mul_nonneg (mul_nonneg p0.le (by linarith)) D0.le) h' 2
    nlinarith
  have k2 : (p * (1 - ρ)) ^ 2 * (y ^ 3 * exp (-y) * 2) ≤ y ^ 4 :=
    (mul_le_mul_of_nonneg_left sq (sq_nonneg _)).trans key
  rcases eq_or_lt_of_le y0 with c0 | c0
  · have : x = 0 := by
      rcases mul_eq_zero.1 (hy.symm.trans c0.symm) with h | h
      · exact absurd h p0.ne'
      · exact h
    have r : ρ = 1 := by rw [hρ, this]; simp
    rw [r, this]; simp
  have k3 : (p * (1 - ρ)) ^ 2 * exp (-y) * 2 ≤ y := by
    refine le_of_mul_le_mul_left ?_ (pow_pos c0 3)
    nlinarith
  have e : x = y / p := by rw [hy]; field_simp
  have e2 : x / 2 = y / (2 * p) := by rw [e]; field_simp
  rw [e2, le_div_iff₀ (by positivity)]
  nlinarith

/-- (K) as used: `p = a/b`, `q_c = F^{-p}`, `x = 1 - f` -/
theorem K_cost {a b F q : ℝ} (b0 : 0 < b) (ab : 2 * b ≤ a) (F0 : 0 < F) (q0 : 0 < q) :
    0 ≤ Qst a b F q - q ∧ Qst a b F q - q ≤ F ^ (-(a / b)) / (3 * (a / b)) ∧
    Qst a b F q * (1 - q / Qst a b F q) ^ 2
      ≤ F ^ (-(a / b)) * min (1 / 3) ((1 - fQ a b F q) / 2) / (a / b) := by
  have a0 : 0 < a := by linarith
  set p := a / b with hp
  have p2 : 2 ≤ p := by rw [hp, le_div_iff₀ b0]; linarith
  have p0 : 0 < p := by linarith
  set qc := F ^ (-p) with hqc
  have qc0 : 0 < qc := rpow_pos_of_pos F0 _
  have e1 : b / a = p⁻¹ := by rw [hp, inv_div]
  by_cases h : q < qc
  swap
  · have e : Qst a b F q = q := by unfold Qst; rw [← hp, ← hqc, if_neg h]
    have f1 : fQ a b F q = 1 := by
      unfold fQ
      refine min_eq_left ?_
      have m := rpow_le_rpow qc0.le (not_lt.1 h) (show 0 ≤ p⁻¹ by positivity)
      rw [hqc, ← rpow_mul F0.le, neg_mul, mul_inv_cancel₀ p0.ne', rpow_neg_one] at m
      rw [e1]
      have := mul_le_mul_of_nonneg_left m F0.le
      rwa [mul_inv_cancel₀ F0.ne'] at this
    rw [e, f1, div_self q0.ne']
    simp only [sub_self, sub_zero, zero_div]
    norm_num
    positivity
  set f := F * q ^ (b / a) with hf
  have f0 : 0 < f := mul_pos F0 (rpow_pos_of_pos q0 _)
  have fp : f ^ p = F ^ p * q := by
    rw [hf, mul_rpow F0.le (rpow_nonneg q0.le _), e1, rpow_inv_rpow q0.le p0.ne']
  have qq : q = qc * f ^ p := by
    rw [fp, ← mul_assoc, hqc, ← rpow_add F0, neg_add_cancel, rpow_zero, one_mul]
  have f1 : f < 1 := by
    by_contra c
    have := one_le_rpow (not_lt.1 c) p0.le
    have := le_mul_of_one_le_right qc0.le this
    rw [← qq] at this; linarith
  set x := 1 - f with hx
  have x0 : 0 ≤ x := by linarith
  have x1 : x < 1 := by linarith
  have eQ : Qst a b F q = qc * exp (-(p * x)) := by unfold Qst; rw [← hp, ← hqc, if_pos h]
  have fq : fQ a b F q = f := by unfold fQ; rw [← hf, min_eq_right f1.le]
  have efx : f = 1 - x := by rw [hx]; ring
  have q' : q = qc * (1 - x) ^ p := by rw [← efx]; exact qq
  have d : Qst a b F q - q = qc * (exp (-(p * x)) - (1 - x) ^ p) := by
    rw [eQ]; linear_combination (-1:ℝ) * q'
  have T := K_third p2 x0 x1.le
  have pw : (1 - x) ^ p ≤ exp (-(p * x)) := by
    have := rpow_le_rpow (by linarith) (show 1 - x ≤ exp (-x) by linarith [add_one_le_exp (-x)]) p0.le
    rw [← exp_mul] at this; convert this using 2; ring
  have ρ : q / Qst a b F q = ((1 - x) * exp x) ^ p := by
    rw [eQ, mul_rpow (by linarith) (exp_pos _).le, ← exp_mul, show x * p = -(-(p * x)) by ring, exp_neg (-(p * x))]
    conv_lhs => rw [q']
    have := qc0.ne'
    field_simp
  refine ⟨by rw [d]; exact mul_nonneg qc0.le (by linarith), ?_, ?_⟩
  · rw [d, le_div_iff₀ (by positivity)]
    have := mul_le_mul_of_nonneg_left T (show 0 ≤ qc * 3 by positivity)
    linarith
  rw [fq, show 1 - f = x from hx.symm]
  rw [ρ, eQ, le_div_iff₀ p0, mul_min_of_nonneg _ _ qc0.le]
  have H := K_half p2 x0 x1
  set r := ((1 - x) * exp x) ^ p with hr
  refine le_min ?_ ?_
  · have er : exp (-(p * x)) * r = (1 - x) ^ p := by
      rw [hr, mul_rpow (by linarith) (exp_pos _).le, ← exp_mul, mul_left_comm, ← exp_add,
        show -(p * x) + x * p = 0 by ring, exp_zero, mul_one]
    have r0 : 0 ≤ r := rpow_nonneg (mul_nonneg (by linarith) (exp_pos _).le) _
    have r1 : r ≤ 1 := by
      refine le_of_mul_le_mul_left ?_ (exp_pos (-(p * x)))
      rw [er, mul_one]; exact pw
    have s : p * exp (-(p * x)) * (1 - r) ^ 2 ≤ 1 / 3 := by
      have e : p * exp (-(p * x)) * (1 - r) = p * (exp (-(p * x)) - (1 - x) ^ p) := by
        linear_combination (-p) * er
      rw [sq, ← mul_assoc]
      refine (mul_le_of_le_one_right ?_ (by linarith)).trans (e.le.trans T)
      exact mul_nonneg (mul_nonneg p0.le (exp_pos _).le) (by linarith)
    have := mul_le_mul_of_nonneg_left s qc0.le
    linarith
  · have := mul_le_mul_of_nonneg_left H qc0.le
    linarith

/-- (H): convexity of the half-shift cost -/
lemma H_convex {α β γ δ v l q Q : ℝ} (v0 : 0 < v) (l0 : 0 < l) (q0 : 0 ≤ q) (qQ : q ≤ Q) (Q0 : 0 < Q) :
    let C := fun ρ : ℝ => (ρ * α - β) ^ 2 / (2 * v) + (γ - ρ * δ) ^ 2 / (2 * l)
    Q * C (q / Q) ≤ q * C 1 + (Q - q) * C 0 := by
  intro C
  have e : q * C 1 + (Q - q) * C 0 - Q * C (q / Q) = q * (Q - q) / Q * (α ^ 2 / (2 * v) + δ ^ 2 / (2 * l)) := by
    have := Q0.ne'
    have := v0.ne'
    have := l0.ne'
    simp only [C]; field_simp; ring
  have : 0 ≤ q * (Q - q) / Q * (α ^ 2 / (2 * v) + δ ^ 2 / (2 * l)) :=
    mul_nonneg (div_nonneg (mul_nonneg q0 (by linarith)) Q0.le) (by positivity)
  linarith

/-- splitting the cost when `B ≠ 0` -/
lemma B_split {q Q B : ℝ} (Q0 : 0 < Q) :
    Q * exp B * (1 - q / (Q * exp B)) ^ 2
      ≤ 2 * exp B * (Q - q) ^ 2 / Q + 2 * (q ^ 2 / Q) * (2 * cosh B - 2) := by
  have E := exp_pos B
  have e : Q * exp B * (1 - q / (Q * exp B)) ^ 2 = (exp B * (Q - q) + q * (exp B - 1)) ^ 2 / (Q * exp B) := by
    have := Q0.ne'
    have := E.ne'
    field_simp; ring
  have c : 2 * cosh B - 2 = (exp B - 1) ^ 2 / exp B := by
    rw [cosh_eq, exp_neg]
    have := E.ne'
    field_simp; ring
  have r : 2 * exp B * (Q - q) ^ 2 / Q + 2 * (q ^ 2 / Q) * ((exp B - 1) ^ 2 / exp B)
      = (2 * (exp B * (Q - q)) ^ 2 + 2 * (q * (exp B - 1)) ^ 2) / (Q * exp B) := by
    have := Q0.ne'
    have := E.ne'
    field_simp
  rw [e, c, r]
  refine div_le_div_of_nonneg_right ?_ (mul_pos Q0 E).le
  nlinarith [sq_nonneg (exp B * (Q - q) - q * (exp B - 1))]

/-! ## (F) -/
def Mv (y : ℝ) : ℝ := -(0.77 * (y / (1 + y))) - 0.49 * (y / (2 + y)) - (1 / 3) * (y / (3 + y))
  - Dtri y + Xtri y ^ 2 / Etri y
def Gq (y A B0 B1 B2 : ℝ) : ℝ := (1 - y) / 2 * A ^ 2 + 0.44 * (1 + y) * B0 ^ 2 + 0.56 * (2 + y) * B1 ^ 2
  + 0.72 * (3 + y) * B2 ^ 2 + 2 * 0.33 * y * A * B0 + 2 * 0.42 * (1 / 2 + y) * A * B1 + 2 * 0.28 * (1 + y) * A * B2
  - 2 * (0.44 * B0 + 0.56 * B1 + 0.72 * B2) + (0.5 - 1.03) * A + (0.77 + 0.49 + 1 / 3)

lemma Mv_convex {y0 y1 s : ℝ} (h0 : -0.43 ≤ y0) (h1 : y1 ≤ 0.40) (h01 : y0 ≤ y1) (s0 : 0 ≤ s) (s1 : s ≤ 1) :
    Mv ((1 - s) * y0 + s * y1) ≤ (1 - s) * Mv y0 + s * Mv y1 := by
  set y := (1 - s) * y0 + s * y1 with hy
  have yl : y0 ≤ y := by rw [hy]; nlinarith [mul_nonneg s0 (sub_nonneg.2 h01)]
  have yu : y ≤ y1 := by rw [hy]; nlinarith [mul_nonneg (sub_nonneg.2 s1) (sub_nonneg.2 h01)]
  have low : ∀ z A B0 B1 B2 : ℝ, -0.43 ≤ z → z ≤ 0.40 → 0 ≤ Gq z A B0 B1 B2 + Mv z := fun z A B0 B1 B2 a b => by
    refine (tri_pt (Y := 1) (A := A) (B0 := B0) (B1 := B1) (B2 := B2) a b).trans_eq ?_
    unfold Gq Mv; ring
  have a : (0:ℝ) < 1 + y := by linarith
  have b : (0:ℝ) < 2 + y := by linarith
  have c : (0:ℝ) < 3 + y := by linarith
  have E := Etri_pos (y := y) (by linarith) (by linarith)
  set A := -Xtri y / Etri y with hA
  set B0 := -(0.33 * y * A - 0.44) / (0.44 * (1 + y)) with hB0
  set B1 := -(0.42 * (1 / 2 + y) * A - 0.56) / (0.56 * (2 + y)) with hB1
  set B2 := -(0.28 * (1 + y) * A - 0.72) / (0.72 * (3 + y)) with hB2
  have att : Gq y A B0 B1 B2 + Mv y = 0 := by
    have e : Gq y A B0 B1 B2 + Mv y = Etri y * (A + Xtri y / Etri y) ^ 2 := by
      have e1 : Etri y * (A + Xtri y / Etri y) ^ 2
          = Etri y * A ^ 2 + 2 * Xtri y * A + Xtri y ^ 2 / Etri y := by
        have := E.ne'
        field_simp; ring
      rw [e1]
      unfold Gq Mv
      generalize Xtri y ^ 2 / Etri y = w
      simp only [hB0, hB1, hB2]
      unfold Etri Xtri Dtri
      field_simp
      ring
    rw [e, hA]
    have : -Xtri y / Etri y + Xtri y / Etri y = 0 := by ring
    rw [this]; ring
  have aff : Gq y A B0 B1 B2 = (1 - s) * Gq y0 A B0 B1 B2 + s * Gq y1 A B0 B1 B2 := by
    unfold Gq; rw [hy]; ring
  have l0 := low y0 A B0 B1 B2 h0 (h01.trans h1)
  have l1 := low y1 A B0 B1 B2 (h0.trans h01) h1
  have := mul_nonneg (sub_nonneg.2 s1) l0
  have := mul_nonneg s0 l1
  nlinarith

lemma frac_concave {k y0 y1 s : ℝ} (k0 : 0 ≤ k) (a0 : 0 < k + y0) (a1 : 0 < k + y1) (s0 : 0 ≤ s) (s1 : s ≤ 1) :
    (1 - s) * (y0 / (k + y0)) + s * (y1 / (k + y1)) ≤ ((1 - s) * y0 + s * y1) / (k + ((1 - s) * y0 + s * y1)) := by
  have a : 0 < k + ((1 - s) * y0 + s * y1) := by
    have e : k + ((1 - s) * y0 + s * y1) = (1 - s) * (k + y0) + s * (k + y1) := by ring
    rw [e]
    rcases eq_or_lt_of_le s0 with h | h
    · rw [← h]; simpa using a0
    exact add_pos_of_nonneg_of_pos (mul_nonneg (by linarith) a0.le) (mul_pos h a1)
  have e : ((1 - s) * y0 + s * y1) / (k + ((1 - s) * y0 + s * y1)) - ((1 - s) * (y0 / (k + y0)) + s * (y1 / (k + y1)))
      = k * s * (1 - s) * (y1 - y0) ^ 2 / ((k + y0) * (k + y1) * (k + ((1 - s) * y0 + s * y1))) := by
    have := a0.ne'
    have := a1.ne'
    have := a.ne'
    field_simp; ring
  have : 0 ≤ k * s * (1 - s) * (y1 - y0) ^ 2 / ((k + y0) * (k + y1) * (k + ((1 - s) * y0 + s * y1))) := by
    have : 0 ≤ 1 - s := by linarith
    positivity
  linarith

def ftri (i : ℕ) : ℝ := if i = 0 then 0.77 else if i = 1 then 0.49 else if i = 2 then 1 / 3 else 0

/-- `L_b` is convex -/
lemma Ltri_convex {b y0 y1 s : ℝ} (b0 : 0 < b) (b1 : b ≤ 1 / 3) (h0 : -0.43 ≤ y0) (h1 : y1 ≤ 0.40) (h01 : y0 ≤ y1)
    (s0 : 0 ≤ s) (s1 : s ≤ 1) : Ltri b ((1 - s) * y0 + s * y1) ≤ (1 - s) * Ltri b y0 + s * Ltri b y1 := by
  have b1' : b < 1 := by linarith
  set R : ℝ → ℝ := fun y => ∑' i : ℕ, (Jc b (i + 1) - ftri i) * (y / (i + 1 + y)) with hR
  have sR : ∀ y : ℝ, -0.43 ≤ y → Summable (fun i : ℕ => (Jc b (i + 1) - ftri i) * (y / (i + 1 + y))) ∧
      R y = y * Hs b y / b - 0.77 * (y / (1 + y)) - 0.49 * (y / (2 + y)) - (1 / 3) * (y / (3 + y)) := by
    intro y yl
    have s := (Hs_summable b0 b1' (y := y) (by linarith)).hasSum.mul_left (y / b)
    have f : HasSum (fun i : ℕ => ftri i * (y / (i + 1 + y))) (∑ i ∈ Finset.range 3, ftri i * (y / (i + 1 + y))) :=
      hasSum_sum_of_ne_finset_zero fun i hi => by
        have h3 : 3 ≤ i := by simpa using hi
        have : ftri i = 0 := by
          unfold ftri; rw [if_neg (by omega), if_neg (by omega), if_neg (by omega)]
        rw [this, zero_mul]
    have d := s.sub f
    have e : ∀ i : ℕ, y / b * (hc b (i + 1) / (i + 1 + y)) - ftri i * (y / (i + 1 + y))
        = (Jc b (i + 1) - ftri i) * (y / (i + 1 + y)) := fun i => by unfold Jc; ring
    simp only [e] at d
    refine ⟨d.summable, ?_⟩
    simp only [hR]
    rw [d.tsum_eq]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, ftri, Hs]
    norm_num
    ring
  have coef : ∀ i : ℕ, 0 ≤ Jc b (i + 1) - ftri i := fun i => by
    obtain ⟨t1, t2, t3⟩ := hc_tri b0.le b1
    have J : ∀ (c : ℝ) (n : ℕ), c * b ≤ hc b n → 0 ≤ Jc b n - c := fun c n h => by
      unfold Jc; rw [sub_nonneg, le_div_iff₀ b0]; exact h
    unfold ftri
    split_ifs with a c d
    · subst a; exact J _ _ t1
    · subst c; exact J _ _ t2
    · subst d; exact J _ _ t3
    · rw [sub_zero]; exact div_nonneg (hc_pos b0 b1' _).le b0.le
  set y := (1 - s) * y0 + s * y1 with hy
  have yl : y0 ≤ y := by rw [hy]; nlinarith [mul_nonneg s0 (sub_nonneg.2 h01)]
  have conc : (1 - s) * R y0 + s * R y1 ≤ R y := by
    have h := (((sR y0 h0).1.hasSum).mul_left (1 - s)).add (((sR y1 (h0.trans h01)).1.hasSum).mul_left s)
    refine hasSum_le (fun i => ?_) h (sR y (h0.trans yl)).1.hasSum
    have i0 := i.cast_nonneg (α := ℝ)
    have f := frac_concave (k := (i:ℝ) + 1) (y0 := y0) (y1 := y1) (by positivity) (by linarith) (by linarith) s0 s1
    rw [← hy] at f
    have := mul_le_mul_of_nonneg_left f (coef i)
    linarith
  have eL : ∀ z : ℝ, -0.43 ≤ z → Ltri b z = 1 + Mv z - R z := fun z zl => by
    rw [(sR z zl).2]; unfold Ltri Mv; ring
  have m := Mv_convex h0 h1 h01 s0 s1
  rw [← hy] at m
  rw [eL y (h0.trans yl), eL y0 h0, eL y1 (h0.trans h01)]
  linarith

/-- the five vertices of (F) -/
lemma Ltri_vertex {b : ℝ} (b0 : 0 < b) (b1 : b ≤ 1 / 3) :
    Ltri b (-0.43) ≤ 1.682 ∧ Ltri b (-0.40) ≤ 1.54 ∧ Ltri b (-0.27) ≤ 0.9238 ∧ Ltri b 0 ≤ 0.40 ∧ Ltri b 0.40 ≤ 0.40 := by
  have b1' : b < 1 := by linarith
  have c1 : hc b 1 = b * ((1 - b) * (1 + b / 2)) := by rw [hc_eq, pf_succ, pf_zero]; push_cast; ring
  have split : ∀ y : ℝ, -0.5 ≤ y → Hs b y = hc b 1 / (1 + y) + ∑' i : ℕ, hc b (i + 2) / (i + 2 + y) ∧
      Summable (fun i : ℕ => hc b (i + 2) / (i + 2 + y)) := fun y yl => by
    have s := Hs_summable b0 b1' yl
    have e : (fun i : ℕ => hc b (i + 1 + 1) / (((i + 1 : ℕ) : ℝ) + 1 + y)) = fun i : ℕ => hc b (i + 2) / (i + 2 + y) := by
      funext i; push_cast; ring_nf
    refine ⟨?_, e ▸ (summable_nat_add_iff 1).2 s⟩
    unfold Hs; rw [s.tsum_eq_zero_add, e]; simp
  have S2b := S2_bounds b0 b1'
  have s2 := (S2_summable b0 b1').hasSum
  -- upper bound at negative shifts
  have up : ∀ y : ℝ, -0.5 ≤ y → y ≤ 0 → Hs b y / b ≤ 1 / (1 + y) + 0.69 / (1 + y / 2) := by
    intro y yl yu
    have d1 : (0:ℝ) < 1 + y := by linarith
    have d2 : (0:ℝ) < 1 + y / 2 := by linarith
    have h0 : hc b 1 + S2 b ≤ 1.69 * b := by
      have z := Hs_zero b0 b1'
      have e := (split 0 (by norm_num)).1
      have S2e : ∑' i : ℕ, hc b (i + 2) / (i + 2 + 0) = S2 b := by
        unfold S2; exact tsum_congr fun i => by rw [add_zero]
      rw [S2e, add_zero, div_one] at e
      rw [← e, z]
      have le := le_Sl b0.le b1'
      have p : 0 ≤ (1 + b) * (1 - b) ^ 2 := mul_nonneg (by linarith) (sq_nonneg _)
      have m := mul_le_mul_of_nonneg_left le p
      have b3 : (0:ℝ) < 3 - b := by linarith
      have key : 1 + b - b ^ 2 - (1 + b) * (1 - b) ^ 2 * (1 / (1 - b / 3)) ≤ 1.69 * b := by
        rw [show 1 / (1 - b / 3) = 3 / (3 - b) by field_simp]
        rw [sub_le_iff_le_add, ← sub_le_iff_le_add', mul_div_assoc', le_div_iff₀ b3]
        nlinarith [mul_nonneg b0.le (show 0 ≤ 2 * b^2 - 0.69 * b + 0.07 by nlinarith [sq_nonneg (b - 0.1725)]),
          mul_nonneg b0.le b0.le]
      linarith
    have tail : ∑' i : ℕ, hc b (i + 2) / (i + 2 + y) ≤ S2 b / (1 + y / 2) := by
      refine hasSum_le (fun i => ?_) (split y yl).2.hasSum (s2.div_const _)
      have i0 := i.cast_nonneg (α := ℝ)
      rw [div_div]
      refine div_le_div_of_nonneg_left (hc_pos b0 b1' _).le (mul_pos (by positivity) d2) ?_
      nlinarith [mul_nonneg (show (0:ℝ) ≤ i by positivity) (show 0 ≤ -y by linarith)]
    rw [(split y yl).1, div_le_iff₀ b0]
    have j1 : hc b 1 ≤ b := by
      rw [c1]; exact mul_le_of_le_one_right b0.le (by nlinarith)
    have gap : 0 ≤ 1 / (1 + y) - 1 / (1 + y / 2) :=
      sub_nonneg.2 (one_div_le_one_div_of_le d1 (by linarith))
    have a := mul_le_mul_of_nonneg_right j1 gap
    have c := div_le_div_of_nonneg_right h0 d2.le
    have e1 : hc b 1 / (1 + y) + S2 b / (1 + y / 2)
        = hc b 1 * (1 / (1 + y) - 1 / (1 + y / 2)) + (hc b 1 + S2 b) / (1 + y / 2) := by ring
    have e2 : (1 / (1 + y) + 0.69 / (1 + y / 2)) * b
        = b * (1 / (1 + y) - 1 / (1 + y / 2)) + 1.69 * b / (1 + y / 2) := by ring
    linarith
  have low : 0.9 ≤ Hs b 0.40 / b := by
    have t : S2 b / 1.2 ≤ ∑' i : ℕ, hc b (i + 2) / (i + 2 + 0.40) := by
      refine hasSum_le (fun i => ?_) (s2.div_const _) (split 0.40 (by norm_num)).2.hasSum
      have i0 := i.cast_nonneg (α := ℝ)
      rw [div_div]
      refine div_le_div_of_nonneg_left (hc_pos b0 b1' _).le (by positivity) ?_
      linarith
    have s2l : 0.5 * b ≤ S2 b := by
      refine le_trans ?_ S2b.1
      have h2 : (0:ℝ) < 2 - b := by linarith
      rw [show (1 + b) * (1 - b) ^ 2 / (1 - b / 2) = 2 * ((1 + b) * (1 - b) ^ 2) / (2 - b) by field_simp]
      have key : 2 * ((1 + b) * (1 - b) ^ 2) / (2 - b) ≤ 1 + b - b ^ 2 - (1 - b) * (1 + b / 2) * b - 0.5 * b := by
        rw [div_le_iff₀ h2]
        nlinarith [mul_nonneg b0.le (show 0 ≤ 1/3 - b by linarith), mul_nonneg (mul_nonneg b0.le b0.le) (show 0 ≤ 1/3 - b by linarith),
          mul_nonneg b0.le b0.le]
      linarith
    have j1 : 0.77 * b ≤ hc b 1 := (hc_tri b0.le b1).1
    rw [(split 0.40 (by norm_num)).1, le_div_iff₀ b0]
    have a := div_le_div_of_nonneg_right j1 (show (0:ℝ) ≤ 1 + 0.40 by norm_num)
    have c := div_le_div_of_nonneg_right s2l (show (0:ℝ) ≤ 1.2 by norm_num)
    norm_num at a c t ⊢; linarith
  have eL : ∀ y : ℝ, Ltri b y = 1 - Dtri y + Xtri y ^ 2 / Etri y - y * (Hs b y / b) := fun y => by
    unfold Ltri; ring
  have neg : ∀ y : ℝ, -0.5 ≤ y → y ≤ 0 → Ltri b y
      ≤ 1 - Dtri y + Xtri y ^ 2 / Etri y - y * (1 / (1 + y) + 0.69 / (1 + y / 2)) := fun y yl yu => by
    rw [eL]
    have := mul_le_mul_of_nonpos_left (up y yl yu) yu
    linarith
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · refine (neg _ (by norm_num) (by norm_num)).trans ?_; unfold Dtri Xtri Etri Dtri; norm_num
  · refine (neg _ (by norm_num) (by norm_num)).trans ?_; unfold Dtri Xtri Etri Dtri; norm_num
  · refine (neg _ (by norm_num) (by norm_num)).trans ?_; unfold Dtri Xtri Etri Dtri; norm_num
  · rw [eL, zero_mul, sub_zero]; unfold Dtri Xtri Etri Dtri; norm_num
  · rw [eL]
    have := mul_le_mul_of_nonneg_left low (show (0:ℝ) ≤ 0.40 by norm_num)
    have v : 1 - Dtri 0.40 + Xtri 0.40 ^ 2 / Etri 0.40 ≤ 0.612 := by unfold Dtri Xtri Etri Dtri; norm_num
    linarith

/-- (F) -/
theorem F_bound {b y : ℝ} (b0 : 0 < b) (b1 : b ≤ 1 / 3) (yl : -0.43 ≤ y) (yu : y ≤ 0.40) :
    let H := max (-2 * y) 0
    Ltri b y ≤ 0.40 + 0.97 * H + 1.40 * max (H - 0.54) 0 ∧
    1 - b ^ 2 - b * (0.40 + 0.97 * H + 1.40 * max (H - 0.54) 0) ≤ Ktri b y := by
  intro H
  have main : Ltri b y ≤ 0.40 + 0.97 * H + 1.40 * max (H - 0.54) 0 := by
    have seg : ∀ u v U V : ℝ, -0.43 ≤ u → v ≤ 0.40 → u < v → u ≤ y → y ≤ v → Ltri b u ≤ U → Ltri b v ≤ V →
        Ltri b y ≤ U + (y - u) / (v - u) * (V - U) := by
      intro u v U V hu hv uv a c hU hV
      set s := (y - u) / (v - u) with hs
      have d : 0 < v - u := by linarith
      have s0 : 0 ≤ s := div_nonneg (by linarith) d.le
      have s1 : s ≤ 1 := (div_le_one d).2 (by linarith)
      have e : (1 - s) * u + s * v = y := by rw [hs]; field_simp; ring
      have h := Ltri_convex b0 b1 hu hv uv.le s0 s1
      rw [e] at h
      have := mul_le_mul_of_nonneg_left hU (sub_nonneg.2 s1)
      have := mul_le_mul_of_nonneg_left hV s0
      linarith
    obtain ⟨v1, v2, v3, v4, v5⟩ := Ltri_vertex b0 b1
    rcases le_total y 0 with c | c
    swap
    · have e : H = 0 := max_eq_right (by linarith)
      have h := seg 0 0.40 _ _ (by norm_num) le_rfl (by norm_num) c yu v4 v5
      rw [e, max_eq_right (show (0:ℝ) - 0.54 ≤ 0 by norm_num)]
      simp only [sub_self, mul_zero, add_zero] at h ⊢; linarith
    have e : H = -2 * y := max_eq_left (by linarith)
    rcases le_total y (-0.27) with c1 | c1
    swap
    · have h := seg (-0.27) 0 _ _ (by norm_num) (by norm_num) (by norm_num) c1 c v3 v4
      rw [e, max_eq_right (show -2 * y - 0.54 ≤ 0 by linarith)]
      norm_num at h ⊢; linarith
    rw [e, max_eq_left (show 0 ≤ -2 * y - 0.54 by linarith)]
    rcases le_total y (-0.40) with c2 | c2
    · have h := seg (-0.43) (-0.40) _ _ le_rfl (by norm_num) (by norm_num) yl c2 v1 v2
      norm_num at h ⊢; linarith
    · have h := seg (-0.40) (-0.27) _ _ (by norm_num) (by norm_num) (by norm_num) c2 c1 v2 v3
      norm_num at h ⊢; linarith
  refine ⟨main, ?_⟩
  unfold Ktri
  have := mul_le_mul_of_nonneg_left main b0.le
  linarith

/-! ## The remaining facts of C1 -/
/-- `J_i` decreases in `i` -/
lemma Jc_succ_le {a : ℝ} (a0 : 0 < a) (a1 : a < 1) (n : ℕ) : Jc a (n + 1) ≤ Jc a n := by
  refine div_le_div_of_nonneg_right ?_ a0.le
  have h : pf a (n + 1) ≤ pf a n := by
    rw [pf_succ]
    refine mul_le_of_le_one_right (pf_pos a0 n).le ?_
    rw [div_le_one (by positivity)]; linarith
  rw [hc_eq, hc_eq]
  refine mul_le_mul (mul_le_mul_of_nonneg_left (add_le_add le_rfl ?_) (by linarith)) h (pf_pos a0 _).le ?_
  · push_cast; exact div_le_div_of_nonneg_left a0.le (by positivity) (by linarith)
  · have : (0:ℝ) ≤ a / (n + 1) := by positivity
    exact mul_nonneg (by linarith) (by linarith)
/-- `J_i` is log concave in `a` -/
lemma Jc_logconcave (n : ℕ) : ConcaveOn ℝ (Ioo (0:ℝ) 1) (fun a => log (Jc a (n + 1))) := by
  have one : ∀ c d : ℝ, (∀ a ∈ Ioo (0:ℝ) 1, 0 < c * a + d) → ConcaveOn ℝ (Ioo (0:ℝ) 1) (fun a => log (c * a + d)) := by
    intro c d h
    refine ⟨convex_Ioo _ _, fun x hx y hy s t s0 t0 st => ?_⟩
    have k := strictConcaveOn_log_Ioi.concaveOn.2 (show c * x + d ∈ Ioi (0:ℝ) from h x hx)
      (show c * y + d ∈ Ioi (0:ℝ) from h y hy) s0 t0 st
    simp only [smul_eq_mul] at k ⊢
    have e : s * (c * x + d) + t * (c * y + d) = c * (s * x + t * y) + d := by linear_combination d * st
    rwa [e] at k
  have A := one (-1) 1 fun a ha => by linarith [ha.2]
  have B := one (1 / (n + 2)) 1 fun a ha => by have := ha.1; positivity
  have S : ∀ m : ℕ, ConcaveOn ℝ (Ioo (0:ℝ) 1) (fun a => ∑ j ∈ Finset.range m, log (1 / (j + 1) * a + 1)) := by
    intro m
    induction m with
    | zero => simpa using concaveOn_const (0:ℝ) (convex_Ioo (0:ℝ) 1)
    | succ m ih =>
      simp only [Finset.sum_range_succ]
      exact ih.add (one _ _ fun a ha => by have := ha.1; positivity)
  refine (((A.add B).add (S n)).add_const (-log (n + 1))).congr fun a ha => ?_
  have a0 := ha.1
  have m : 0 < 1 - a := by linarith [ha.2]
  have q : (0:ℝ) < ∏ j ∈ Finset.range n, (1 + a / (j + 1)) := Finset.prod_pos fun i _ => by positivity
  simp only [Pi.add_apply]
  rw [Jc_succ a a0.ne', log_mul (mul_pos m (by positivity)).ne' (div_pos q (by positivity)).ne',
    log_mul m.ne' (by positivity), log_div q.ne' (by positivity), log_prod fun i _ => by positivity]
  have e1 : -1 * a + 1 = 1 - a := by ring
  have e2 : 1 / ((n:ℝ) + 2) * a + 1 = 1 + a / (n + 2) := by ring
  have e3 : ∑ j ∈ Finset.range n, log (1 / ((j:ℝ) + 1) * a + 1) = ∑ j ∈ Finset.range n, log (1 + a / (j + 1)) :=
    Finset.sum_congr rfl fun j _ => by congr 1; ring
  rw [e1, e2, e3]; ring
/-- `H_ν` is convex in its argument -/
lemma Hs_convex {a : ℝ} (a0 : 0 < a) (a1 : a < 1) : ConvexOn ℝ (Ici (-0.5 : ℝ)) (Hs a) := by
  refine ⟨convex_Ici _, fun x hx y hy s t s0 t0 st => ?_⟩
  simp only [mem_Ici] at hx hy
  have m : -0.5 ≤ s * x + t * y := by
    have := mul_le_mul_of_nonneg_left hx s0
    have := mul_le_mul_of_nonneg_left hy t0
    have e : s * (-0.5:ℝ) + t * (-0.5) = -0.5 := by linear_combination (-0.5:ℝ) * st
    linarith
  simp only [smul_eq_mul, Hs]
  have h := (((Hs_summable a0 a1 hx).hasSum.mul_left s).add ((Hs_summable a0 a1 hy).hasSum.mul_left t))
  refine hasSum_le (fun i => ?_) (Hs_summable a0 a1 m).hasSum h
  have i0 := i.cast_nonneg (α := ℝ)
  have cv := (convexOn_zpow (-1)).2 (show (i:ℝ) + 1 + x ∈ Ioi (0:ℝ) by simp; linarith)
    (show (i:ℝ) + 1 + y ∈ Ioi (0:ℝ) by simp; linarith) s0 t0 st
  simp only [smul_eq_mul, zpow_neg_one] at cv
  have e : s * ((i:ℝ) + 1 + x) + t * (i + 1 + y) = i + 1 + (s * x + t * y) := by linear_combination ((i:ℝ) + 1) * st
  rw [e] at cv
  have := mul_le_mul_of_nonneg_left cv (hc_pos a0 a1 (i+1)).le
  simp only [div_eq_mul_inv]
  linarith

/-- the mean for `.80 ≤ a ≤ .85` -/
lemma M_34 {a b P q u w M : ℝ} (h : Adm a b P q u w M) (b0 : 0 < b) (ab : a + b < 1) (a0 : 0.80 ≤ a) (a1 : a ≤ 0.85)
    (hq : q ≤ 0.424) : M ≤ 3.4 ∧ M ^ (1 - a) ≤ 1.28 ∧ M ^ b ≤ 1.32 := by
  have rt : ∀ (x e c : ℝ) (k m : ℕ), 0 ≤ x → 0 < m → e * m = k → 0 ≤ c → x ^ k ≤ c ^ m → x ^ e ≤ c := by
    intro x e c k m x0 m0 em c0 le
    refine le_of_pow_le_pow_left₀ m0.ne' c0 (le_trans (le_of_eq ?_) le)
    rw [← rpow_natCast (x ^ e) m, ← rpow_mul x0, em, rpow_natCast]
  have b2 : b ≤ 0.20 := by linarith
  have P2 : P * 3.4 ^ b ≤ 1.7 ^ (0.20 : ℝ) := by
    have h1 := mul_le_mul_of_nonneg_right (P_le h b0 (by linarith)) (rpow_nonneg (show (0:ℝ) ≤ 3.4 by norm_num) b)
    refine h1.trans ?_
    rw [rpow_neg zero_le_two, ← div_eq_inv_mul, ← div_rpow (by norm_num) zero_le_two,
      show (3.4:ℝ) / 2 = 1.7 by norm_num]
    exact rpow_le_rpow_of_exponent_le (by norm_num) b2
  have c1 : (1.7:ℝ) ^ (0.20 : ℝ) ≤ 1.112 := rt _ _ _ 1 5 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have c2 : (3.4:ℝ) ^ (0.85 : ℝ) ≤ 2.83 := rt _ _ _ 17 20 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have c3 : q * 3.4 ^ a ≤ 0.424 * 2.83 :=
    mul_le_mul hq ((rpow_le_rpow_of_exponent_le (by norm_num) a1).trans c2) (rpow_nonneg (by norm_num) _) (by norm_num)
  have M3 : M ≤ 3.4 := M_le h b0.le (by linarith) (by linarith) (by linarith) (by norm_num) (by linarith)
  refine ⟨M3, ?_, ?_⟩
  · refine (rpow_le_rpow h.M0.le M3 (by linarith)).trans ?_
    refine (rpow_le_rpow_of_exponent_le (by norm_num) (show 1 - a ≤ 0.20 by linarith)).trans ?_
    exact rt _ _ _ 1 5 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · refine (rpow_le_rpow h.M0.le M3 b0.le).trans ?_
    refine (rpow_le_rpow_of_exponent_le (by norm_num) b2).trans ?_
    exact rt _ _ _ 1 5 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
/-! ## Conveniences for C2-C8 -/
/-- `η ≥ G (1 - b² - b·(F))` with `G = 1 + g b ≤ 1/G_b` (`Gb29`, `Gb36`) -/
lemma etaB_ge {b y G : ℝ} (b0 : 0 < b) (b1 : b ≤ 1 / 3) (yl : -0.43 ≤ y) (yu : y ≤ 0.40) (G0 : 0 ≤ G)
    (hG : G ≤ 1 / Real.Gamma (2 - b))
    (pos : 0 ≤ 1 - b ^ 2 - b * (0.40 + 0.97 * max (-2 * y) 0 + 1.40 * max (max (-2 * y) 0 - 0.54) 0)) :
    G * (1 - b ^ 2 - b * (0.40 + 0.97 * max (-2 * y) 0 + 1.40 * max (max (-2 * y) 0 - 0.54) 0)) ≤ etaB b y := by
  have h := (F_bound b0 b1 yl yu).2
  refine (mul_le_mul hG h pos (G0.trans hG)).trans_eq ?_
  unfold etaB; ring
/-- the identities of the rank-one choice: `k + z = 1 - dt`, `D = t d k / (1 - dt)` -/
lemma D_rank {a b : ℝ} (a0 : 0 < a) (h : 1 - (a - b) + (a - b) * (1 - a ^ 2) / a ≠ 0) :
    let d := a - b; let k := 1 - d; let z := d * (1 - a ^ 2) / a; let t := 1 - (1 / a - a)
    k + z = 1 - d * t ∧ d - z / (k + z) = t * d * k / (1 - d * t) := by
  intro d k z t
  have ez : z = d * (1 - t) := by simp only [z, t]; field_simp; ring
  have e : k + z = 1 - d * t := by rw [ez]; simp only [k]; ring
  refine ⟨e, ?_⟩
  have h' : k + z ≠ 0 := h
  rw [← e, eq_div_iff h', sub_mul, div_mul_cancel₀ _ h', ez]
  simp only [k]; ring
lemma Qtl_zero (a b F P q : ℝ) : Qtl a b F Corr.zero P q = Qst a b F q := by simp [Qtl, Corr.zero]
lemma dlt_zero (b P u : ℝ) : dlt b Corr.zero P u = 0 := by simp [dlt, Corr.zero]

/-- one clipped ramp `y ↦ c · max u (min v y)` -/
def Corr.ramp (c u v : ℝ) (uv : u ≤ v) : Corr where
  B := fun y => c * max u (min v y)
  β := fun y => if u < y ∧ y < v then c else 0
  K := {u, v}
  Bb := |c| * (|u| + |v| + 1)
  cK := (countable_singleton v).insert u
  bB := fun y => by
    rw [abs_mul]
    refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
    have h1 : u ≤ max u (min v y) := le_max_left _ _
    have h2 : max u (min v y) ≤ v := max_le uv (min_le_left _ _)
    rw [abs_le]
    constructor <;> linarith [neg_abs_le u, le_abs_self v, abs_nonneg u, abs_nonneg v]
  lip := fun x y => by
    rw [← mul_sub, abs_mul, mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
    have h : |max u (min v x) - max u (min v y)| ≤ |x - y| := by
      refine (abs_max_sub_max_le_max _ _ _ _).trans (max_le (by simp) ?_)
      exact (abs_min_sub_min_le_max _ _ _ _).trans (max_le (by simp) le_rfl)
    exact h.trans (le_mul_of_one_le_left (abs_nonneg _) (by linarith [abs_nonneg u, abs_nonneg v]))
  mβ := Measurable.ite (measurableSet_Ioo (a := u) (b := v)) measurable_const measurable_const
  bβ := fun y => by
    have : |c| ≤ |c| * (|u| + |v| + 1) := le_mul_of_one_le_right (abs_nonneg _) (by linarith [abs_nonneg u, abs_nonneg v])
    split_ifs
    · exact this
    · rw [abs_zero]; exact (abs_nonneg _).trans this
  dB := fun y hy => by
    simp only [mem_insert_iff, mem_singleton_iff, not_or] at hy
    rcases lt_or_gt_of_ne hy.1 with h1 | h1
    · rw [if_neg fun h => absurd h.1 (not_lt.2 h1.le)]
      refine (hasDerivAt_const y (c * u)).congr_of_eventuallyEq ?_
      filter_upwards [Iio_mem_nhds h1] with x hx
      rw [max_eq_left ((min_le_right _ _).trans (le_of_lt hx))]
    rcases lt_or_gt_of_ne hy.2 with h2 | h2
    · rw [if_pos ⟨h1, h2⟩]
      have d : HasDerivAt (fun x => c * x) c y := by simpa using (hasDerivAt_id y).const_mul c
      refine d.congr_of_eventuallyEq ?_
      filter_upwards [Ioo_mem_nhds h1 h2] with x hx
      rw [min_eq_right hx.2.le, max_eq_right hx.1.le]
    · rw [if_neg fun h => absurd h.2 (not_lt.2 h2.le)]
      refine (hasDerivAt_const y (c * v)).congr_of_eventuallyEq ?_
      filter_upwards [Ioi_mem_nhds h2] with x hx
      rw [min_eq_left (le_of_lt hx), max_eq_right uv]

/-- sums and scalar multiples give every piecewise affine `B` -/
def Corr.add (c d : Corr) : Corr where
  B := fun y => c.B y + d.B y
  β := fun y => c.β y + d.β y
  K := c.K ∪ d.K
  Bb := c.Bb + d.Bb
  cK := c.cK.union d.cK
  bB := fun y => (abs_add_le _ _).trans (add_le_add (c.bB y) (d.bB y))
  lip := fun x y => by
    rw [show c.B x + d.B x - (c.B y + d.B y) = (c.B x - c.B y) + (d.B x - d.B y) by ring, add_mul]
    exact (abs_add_le _ _).trans (add_le_add (c.lip x y) (d.lip x y))
  mβ := c.mβ.add d.mβ
  bβ := fun y => (abs_add_le _ _).trans (add_le_add (c.bβ y) (d.bβ y))
  dB := fun y hy => by
    rw [mem_union, not_or] at hy
    exact (c.dB y hy.1).add (d.dB y hy.2)
end
end Smol1
