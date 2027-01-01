import Pos.Gam

namespace Smol1
open Real Set Filter Topology

lemma ps_gexp {f f' : ℝ → ℝ} {c x : ℝ} (d : ∀ y, 0 ≤ y → y ≤ c → HasDerivAt f (f' y) y) (f0 : f 0 = 0)
    (h : ∀ y, 0 ≤ y → y ≤ c → 0 ≤ f' y) (x0 : 0 ≤ x) (xc : x ≤ c) : 0 ≤ f x := by
  have m : MonotoneOn f (Icc 0 c) :=
    monotoneOn_of_hasDerivWithinAt_nonneg (f' := f') (convex_Icc 0 c)
      (fun y hy => (d y hy.1 hy.2).continuousAt.continuousWithinAt)
      (fun y hy => by rw [interior_Icc] at hy; exact (d y hy.1.le hy.2.le).hasDerivWithinAt)
      (fun y hy => by rw [interior_Icc] at hy; exact h y hy.1.le hy.2.le)
  have := m (left_mem_Icc.2 (x0.trans xc)) ⟨x0, xc⟩ x0
  rwa [f0] at this

noncomputable def ps_g (x : ℝ) : ℝ := x - log (1 + x)

lemma ps_g_pos {x : ℝ} (hx : x ≤ 1) (h : -1 < x) : 0 ≤ ps_g x := by
  have := log_le_sub_one_of_pos (show 0 < 1 + x by linarith)
  unfold ps_g; linarith

lemma ps_g_bd {x : ℝ} (x0 : 0 ≤ x) :
    x ^ 2 / 2 - x ^ 3 / 3 ≤ ps_g x ∧ ps_g x ≤ x ^ 2 / 2 - x ^ 3 / 3 + x ^ 4 / 4 := by
  have d : ∀ y : ℝ, 0 ≤ y → HasDerivAt ps_g (1 - 1 / (1 + y)) y := fun y y0 => by
    exact (hasDerivAt_id y).sub (((hasDerivAt_id y).const_add 1).log (by simp; linarith))
  have p : ∀ (n : ℕ) (c y : ℝ), HasDerivAt (fun z => z ^ n / c) ((n:ℝ) * y ^ (n - 1) / c) y := fun n c y =>
    (hasDerivAt_pow n y).div_const c
  constructor
  · have h := ps_gexp (f := fun y => ps_g y - (y ^ 2 / 2 - y ^ 3 / 3)) (f' := fun y => y ^ 3 / (1 + y)) (c := x)
      (fun y y0 _ => by
        refine ((d y y0).sub ((p 2 2 y).sub (p 3 3 y))).congr_deriv ?_
        have : (1:ℝ) + y ≠ 0 := by linarith
        push_cast; field_simp; ring)
      (by simp [ps_g]) (fun y y0 _ => div_nonneg (pow_nonneg y0 _) (by linarith)) x0 le_rfl
    linarith
  · have h := ps_gexp (f := fun y => y ^ 2 / 2 - y ^ 3 / 3 + y ^ 4 / 4 - ps_g y) (f' := fun y => y ^ 4 / (1 + y)) (c := x)
      (fun y y0 _ => by
        refine ((((p 2 2 y).sub (p 3 3 y)).add (p 4 4 y)).sub (d y y0)).congr_deriv ?_
        have : (1:ℝ) + y ≠ 0 := by linarith
        push_cast; field_simp; ring)
      (by simp [ps_g]) (fun y y0 _ => div_nonneg (pow_nonneg y0 _) (by linarith)) x0 le_rfl
    linarith

lemma ps_g_neg {y c : ℝ} (y0 : 0 ≤ y) (yc : y ≤ c) (c1 : c < 1) :
    y ^ 2 / 2 + y ^ 3 / 3 ≤ ps_g (-y) ∧ ps_g (-y) ≤ y ^ 2 / 2 + y ^ 3 / (3 * (1 - c)) := by
  have y1 : y < 1 := lt_of_le_of_lt yc c1
  have d : ∀ z : ℝ, z < 1 → HasDerivAt (fun w => ps_g (-w)) (z / (1 - z)) z := fun z z1 => by
    have h := (hasDerivAt_neg z).sub (((hasDerivAt_neg z).const_add 1).log (show 1 + -z ≠ 0 by linarith))
    refine h.congr_deriv ?_
    have a : (1:ℝ) - z ≠ 0 := by linarith
    rw [← sub_eq_add_neg]; field_simp; ring
  have p : ∀ (n : ℕ) (k z : ℝ), HasDerivAt (fun w => w ^ n / k) ((n:ℝ) * z ^ (n - 1) / k) z := fun n k z =>
    (hasDerivAt_pow n z).div_const k
  constructor
  · have h := ps_gexp (f := fun z => ps_g (-z) - (z ^ 2 / 2 + z ^ 3 / 3)) (f' := fun z => z ^ 3 / (1 - z)) (c := y)
      (fun z _ zy => by
        refine ((d z (lt_of_le_of_lt zy y1)).sub ((p 2 2 z).add (p 3 3 z))).congr_deriv ?_
        have : (1:ℝ) - z ≠ 0 := by linarith
        push_cast; field_simp; ring)
      (by simp [ps_g]) (fun z z0 zy => div_nonneg (pow_nonneg z0 _) (by linarith)) y0 le_rfl
    linarith
  · have h := ps_gexp (f := fun z => z ^ 2 / 2 + z ^ 3 / (3 * (1 - z)) - ps_g (-z))
      (f' := fun z => z ^ 3 / (3 * (1 - z) ^ 2)) (c := y)
      (fun z _ zy => by
        have a : (1:ℝ) - z ≠ 0 := by linarith
        have q := ((hasDerivAt_pow 3 z).div (((hasDerivAt_id z).const_sub 1).const_mul 3) (by simpa using a))
        refine (((p 2 2 z).add q).sub (d z (lt_of_le_of_lt zy y1))).congr_deriv ?_
        simp only [id]; push_cast; field_simp; ring)
      (by simp [ps_g]) (fun z z0 zy => div_nonneg (pow_nonneg z0 _) (by positivity)) y0 le_rfl
    have : y ^ 3 / (3 * (1 - y)) ≤ y ^ 3 / (3 * (1 - c)) :=
      div_le_div_of_nonneg_left (pow_nonneg y0 _) (by linarith) (by linarith)
    linarith

noncomputable def ps_H (n : ℕ) : ℝ := ∑ i ∈ Finset.range n, 1 / ((i:ℝ) + 1)

lemma ps_harm (n : ℕ) : (harmonic n : ℝ) = ps_H n := by
  simp [harmonic, ps_H]

lemma ps_loglim (c : ℝ) : Tendsto (fun n : ℕ => log ((n:ℝ) + c) - log n) atTop (𝓝 0) := by
  have h : Tendsto (fun n : ℕ => 1 + c / (n:ℝ)) atTop (𝓝 1) := by
    simpa using (tendsto_const_div_atTop_nhds_zero_nat c).const_add 1
  have := h.log one_ne_zero
  rw [log_one] at this
  refine this.congr' ?_
  filter_upwards [eventually_gt_atTop 0, h.eventually_ne one_ne_zero] with n n0 ne
  have m : (n:ℝ) ≠ 0 := by positivity
  have e : 1 + c / (n:ℝ) = ((n:ℝ) + c) / n := by field_simp
  rw [e] at ne ⊢
  rw [log_div (fun h => ne (by rw [h, zero_div])) m]

lemma ps_gauss {s : ℝ} (s0 : -1 < s) (s1 : s ≤ 1) :
    HasSum (fun i : ℕ => ps_g (s / ((i:ℝ) + 1))) (lG (1 + s) + eulerMascheroniConstant * s) := by
  have nn : ∀ i : ℕ, 0 ≤ ps_g (s / ((i:ℝ) + 1)) := fun i => by
    have h1 : (1:ℝ) ≤ (i:ℝ) + 1 := by have := Nat.cast_nonneg (α := ℝ) i; linarith
    refine ps_g_pos ?_ ?_
    · rw [div_le_iff₀ (by linarith)]; linarith
    · rw [lt_div_iff₀ (by linarith)]; linarith
  rw [hasSum_iff_tendsto_nat_of_nonneg nn]
  have e : ∀ n : ℕ, ∑ i ∈ Finset.range n, ps_g (s / ((i:ℝ) + 1))
      = BohrMollerup.logGammaSeq (1 + s) n + s * ((harmonic n : ℝ) - log n) + (log ((n:ℝ) + (1 + s)) - log n) := by
    intro n
    have t : ∀ i : ℕ, ps_g (s / ((i:ℝ) + 1)) = s * (1 / ((i:ℝ) + 1)) - (log (1 + s + i) - log ((i:ℝ) + 1)) := by
      intro i
      have h1 : (0:ℝ) < (i:ℝ) + 1 := by positivity
      have h2 : (0:ℝ) < 1 + s + i := by have := Nat.cast_nonneg (α := ℝ) i; linarith
      rw [ps_g, ← log_div h2.ne' h1.ne', mul_one_div]
      congr 2; field_simp; ring
    have f : ∑ i ∈ Finset.range n, log ((i:ℝ) + 1) = log (n.factorial) := by
      induction n with
      | zero => simp
      | succ n ih =>
        rw [Finset.sum_range_succ, ih, Nat.factorial_succ, Nat.cast_mul,
          log_mul (by positivity) (by positivity), add_comm]
        push_cast; ring
    rw [Finset.sum_congr rfl (fun i _ => t i), Finset.sum_sub_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, f,
      ps_harm, ps_H, BohrMollerup.logGammaSeq, Finset.sum_range_succ]
    rw [show 1 + s + (n:ℝ) = (n:ℝ) + (1 + s) by ring]; ring
  have h := ((BohrMollerup.tendsto_log_gamma (show 0 < 1 + s by linarith)).add
    (tendsto_harmonic_sub_log.const_mul s)).add (ps_loglim (1 + s))
  rw [add_zero, mul_comm s] at h
  exact h.congr fun n => (e n).symm

lemma ps_logz {z : ℝ} (z0 : 0 ≤ z) (z1 : z < 1) :
    2 * z ≤ log (1 + z) - log (1 - z) ∧ log (1 + z) - log (1 - z) ≤ 2 * z + 2 / 3 * z ^ 3 / (1 - z ^ 2) := by
  have h := hasSum_log_sub_log_of_abs_lt_one (show |z| < 1 by rwa [abs_of_nonneg z0])
  have z2 : z ^ 2 < 1 := by nlinarith only [z0, z1]
  constructor
  · have := le_hasSum h 0 (fun k _ => by positivity)
    simpa using this
  · have t := (hasSum_nat_add_iff' 1).2 h
    have g := (hasSum_geometric_of_lt_one (sq_nonneg z) z2).mul_left (2 / 3 * z ^ 3)
    have := hasSum_le (fun k => ?_) t g
    · simp at this; rw [div_eq_mul_inv]; linarith
    have e : z ^ (2 * (k + 1) + 1) = z ^ 3 * (z ^ 2) ^ k := by rw [← pow_mul, ← pow_add]; ring_nf
    have c : 2 * (1 / (2 * ((k + 1 : ℕ) : ℝ) + 1)) ≤ 2 / 3 := by
      have k0 := Nat.cast_nonneg (α := ℝ) k
      rw [mul_one_div, div_le_iff₀ (by positivity)]; push_cast; linarith
    rw [e, mul_assoc (2 / 3 : ℝ)]
    exact mul_le_mul_of_nonneg_right c (mul_nonneg (pow_nonneg z0 _) (pow_nonneg (sq_nonneg z) _))

/-- sharp enclosure of the Euler constant. -/
lemma ps_gamma : 0.5772 ≤ eulerMascheroniConstant ∧ eulerMascheroniConstant ≤ 0.57732 := by
  set c : ℕ → ℝ := fun m => ps_H m - log ((m:ℝ) + 1/2) with hc
  set d : ℕ → ℝ := fun m => c m - 1 / (24 * ((m:ℝ) + 1/2) ^ 2) with hd
  have step : ∀ m : ℕ, c (m+1) ≤ c m ∧ d m ≤ d (m+1) := by
    intro m
    have m0 := Nat.cast_nonneg (α := ℝ) m
    set M : ℝ := (m:ℝ) + 1 with hM
    have M1 : 1 ≤ M := by linarith
    have z1 : 1 / (2 * M) < 1 := by rw [div_lt_one (by positivity)]; linarith
    have h := ps_logz (z := 1 / (2 * M)) (by positivity) z1
    have p : (0:ℝ) < (m:ℝ) + 1/2 := by positivity
    have e : log (1 + 1 / (2 * M)) - log (1 - 1 / (2 * M)) = log (M + 1/2) - log ((m:ℝ) + 1/2) := by
      have a : 1 + 1 / (2 * M) = (M + 1/2) / M := by field_simp; try ring
      have b : 1 - 1 / (2 * M) = ((m:ℝ) + 1/2) / M := by rw [hM]; field_simp; ring
      rw [a, b, log_div (by positivity) (by positivity), log_div p.ne' (by positivity)]; ring
    rw [e, show 2 * (1 / (2 * M)) = 1 / M by field_simp] at h
    have dc : c (m+1) - c m = 1 / M - (log (M + 1/2) - log ((m:ℝ) + 1/2)) := by
      simp only [hc, ps_H, Finset.sum_range_succ]; push_cast; rw [hM]; ring
    refine ⟨by linarith [h.1], ?_⟩
    have q : (0:ℝ) < 4 * M ^ 2 - 1 := by nlinarith only [M1]
    have r : 2 / 3 * (1 / (2 * M)) ^ 3 / (1 - (1 / (2 * M)) ^ 2) = 1 / (3 * M * (4 * M ^ 2 - 1)) := by
      have M0 : M ≠ 0 := by positivity
      have : (2 * M) ^ 2 - 1 ≠ 0 := by rw [show (2*M)^2 - 1 = 4 * M ^ 2 - 1 by ring]; exact q.ne'
      have q' := q.ne'
      have e : 1 - (1 / (2 * M)) ^ 2 = (4 * M ^ 2 - 1) / (4 * M ^ 2) := by field_simp; ring
      rw [e]; field_simp; ring
    have s : (m:ℝ) + 1/2 = M - 1/2 := by rw [hM]; ring
    have s' : ((m+1 : ℕ) : ℝ) + 1/2 = M + 1/2 := by push_cast; rw [hM]
    have key : 1 / (3 * M * (4 * M ^ 2 - 1)) ≤ 1 / (24 * (M - 1/2) ^ 2) - 1 / (24 * (M + 1/2) ^ 2) := by
      have a : (0:ℝ) < M - 1/2 := by linarith
      have b : (0:ℝ) < M + 1/2 := by linarith
      have e : 1 / (24 * (M - 1/2) ^ 2) - 1 / (24 * (M + 1/2) ^ 2) = M / (12 * ((M - 1/2) * (M + 1/2)) ^ 2) := by
        have E : ∀ p q : ℝ, 0 < p → q = p + 1 → 1 / (24 * p ^ 2) - 1 / (24 * q ^ 2) = ((p + q) / 2) / (12 * (p * q) ^ 2) := by
          intro p q p0 hq
          have q0 : q ≠ 0 := by rw [hq]; linarith
          have p0' := p0.ne'
          field_simp; rw [hq]; ring
        rw [E _ _ a (by ring)]; ring
      rw [e, div_le_div_iff₀ (mul_pos (by positivity) q) (by have := mul_pos a b; positivity)]
      nlinarith only [M1, pow_two_nonneg M, mul_le_mul M1 M1 zero_le_one (by positivity : 0 ≤ M)]
    have u := h.2
    rw [r] at u
    have : d (m+1) - d m = (c (m+1) - c m) + (1 / (24 * (M - 1/2) ^ 2) - 1 / (24 * (M + 1/2) ^ 2)) := by
      simp only [hd]; rw [s', s]; ring
    linarith
  have lc : Tendsto c atTop (𝓝 eulerMascheroniConstant) := by
    have h := tendsto_harmonic_sub_log.sub (ps_loglim (1/2))
    rw [sub_zero] at h
    exact h.congr fun n => by simp only [hc, ps_harm]; ring
  have ld : Tendsto d atTop (𝓝 eulerMascheroniConstant) := by
    have t : Tendsto (fun m : ℕ => 1 / (24 * ((m:ℝ) + 1/2) ^ 2)) atTop (𝓝 0) := by
      have : Tendsto (fun m : ℕ => 24 * ((m:ℝ) + 1/2) ^ 2) atTop atTop :=
        ((tendsto_pow_atTop two_ne_zero).comp
          (tendsto_natCast_atTop_atTop.atTop_add (tendsto_const_nhds (x := (1/2:ℝ))))).const_mul_atTop (by norm_num)
      exact (this.inv_tendsto_atTop).congr fun m => by simp [Pi.inv_apply, one_div]
    have := lc.sub t
    rwa [sub_zero] at this
  have U : eulerMascheroniConstant ≤ c 20 := (antitone_nat_of_succ_le fun m => (step m).1).le_of_tendsto lc 20
  have L : d 20 ≤ eulerMascheroniConstant := (monotone_nat_of_le_succ fun m => (step m).2).ge_of_tendsto ld 20
  have H : (3.597739 : ℝ) ≤ ps_H 20 ∧ ps_H 20 ≤ 3.597740 := by
    norm_num [ps_H, Finset.sum_range_succ]
  have ex : ∀ r : ℝ, |r| ≤ 1 → exp (3 + r) = exp 1 ^ 3 * exp r := fun r _ => by
    rw [exp_add, ← exp_nat_mul]; norm_num
  have l1 : (3.020424 : ℝ) ≤ log 20.5 := by
    rw [le_log_iff_exp_le (by norm_num), show (3.020424:ℝ) = 3 + 0.020424 by norm_num,
      ex _ (by rw [abs_le]; constructor <;> norm_num)]
    have a : exp 1 ^ 3 ≤ 2.7182818286 ^ 3 := pow_le_pow_left₀ (exp_pos 1).le (exp_one_lt_d9.le.trans (by norm_num)) 3
    have b : exp 0.020424 ≤ 1.02063401 := by
      have := exp_bound' (x := 0.020424) (by norm_num) (by norm_num) (n := 4) (by norm_num)
      refine this.trans ?_
      norm_num [Finset.sum_range_succ, Nat.factorial]
    exact (mul_le_mul a b (exp_pos _).le (by norm_num)).trans (by norm_num)
  have l2 : log 20.5 ≤ 3.020426 := by
    rw [log_le_iff_le_exp (by norm_num), show (3.020426:ℝ) = 3 + 0.020426 by norm_num,
      ex _ (by rw [abs_le]; constructor <;> norm_num)]
    have a : (2.7182818283 : ℝ) ^ 3 ≤ exp 1 ^ 3 := pow_le_pow_left₀ (by norm_num) exp_one_gt_d9.le 3
    have b : (1.02063602 : ℝ) ≤ exp 0.020426 := by
      refine le_trans ?_ (sum_le_exp_of_nonneg (by norm_num) 4)
      norm_num [Finset.sum_range_succ, Nat.factorial]
    exact le_trans (by norm_num) (mul_le_mul a b (by norm_num) (by positivity))
  have e20 : ((20:ℕ):ℝ) + 1/2 = 20.5 := by norm_num
  simp only [hd, hc, e20] at U L
  norm_num only at U L l1 l2
  constructor <;> linarith [H.1, H.2]

lemma ps_z3 : ∃ z : ℝ, HasSum (fun i : ℕ => 1 / ((i:ℝ) + 1) ^ 3) z ∧ 1.2 ≤ z ∧ z ≤ 1.203 := by
  have s : Summable (fun i : ℕ => 1 / ((i:ℝ) + 1) ^ 3) := by
    have := (summable_nat_add_iff 1).2 (Real.summable_one_div_nat_pow.2 (show 1 < 3 by norm_num))
    simpa using this
  refine ⟨_, s.hasSum, ?_, ?_⟩
  · refine le_trans ?_ (s.sum_le_tsum (Finset.range 40) (fun i _ => by positivity))
    norm_num [Finset.sum_range_succ]
  · have tel : HasSum (fun k : ℕ => 1 / (2 * ((k:ℝ) + 10.5) ^ 2) - 1 / (2 * (((k + 1 : ℕ) : ℝ) + 10.5) ^ 2))
        (1 / (2 * (10.5:ℝ) ^ 2)) := by
      rw [hasSum_iff_tendsto_nat_of_nonneg]
      · have e : ∀ n : ℕ, ∑ k ∈ Finset.range n, (1 / (2 * ((k:ℝ) + 10.5) ^ 2) - 1 / (2 * (((k + 1 : ℕ) : ℝ) + 10.5) ^ 2))
            = 1 / (2 * (10.5:ℝ) ^ 2) - 1 / (2 * ((n:ℝ) + 10.5) ^ 2) := fun n => by
          rw [Finset.sum_range_sub' (fun k : ℕ => 1 / (2 * ((k:ℝ) + 10.5) ^ 2))]; simp
        simp only [e]
        have : Tendsto (fun m : ℕ => 2 * ((m:ℝ) + 10.5) ^ 2) atTop atTop :=
          ((tendsto_pow_atTop two_ne_zero).comp
            (tendsto_natCast_atTop_atTop.atTop_add (tendsto_const_nhds (x := (10.5:ℝ))))).const_mul_atTop (by norm_num)
        have t := this.inv_tendsto_atTop.const_sub (1 / (2 * (10.5:ℝ) ^ 2))
        rw [sub_zero] at t
        exact t.congr fun n => by simp only [Pi.inv_apply, one_div]
      · intro k
        have k0 := Nat.cast_nonneg (α := ℝ) k
        refine sub_nonneg.2 (one_div_le_one_div_of_le (by positivity) ?_)
        push_cast; nlinarith only [k0]
    have t := hasSum_le (fun k => ?_) ((hasSum_nat_add_iff' 10).2 s.hasSum) tel
    · have h : ∑ i ∈ Finset.range 10, 1 / ((i:ℝ) + 1) ^ 3 + 1 / (2 * (10.5:ℝ) ^ 2) ≤ 1.203 := by
        norm_num [Finset.sum_range_succ]
      linarith
    have k0 := Nat.cast_nonneg (α := ℝ) k
    set x : ℝ := (k:ℝ) + 11 with hx
    have e1 : ((k + 10 : ℕ) : ℝ) + 1 = x := by push_cast; rw [hx]; ring
    have e2 : (k:ℝ) + 10.5 = x - 1/2 := by rw [hx]; ring
    have e3 : ((k + 1 : ℕ) : ℝ) + 10.5 = x + 1/2 := by push_cast; rw [hx]; ring
    have x1 : 11 ≤ x := by linarith
    rw [e1, e2, e3]
    have a : (0:ℝ) < x - 1/2 := by linarith
    have b : (0:ℝ) < x + 1/2 := by linarith
    have e : 1 / (2 * (x - 1/2) ^ 2) - 1 / (2 * (x + 1/2) ^ 2) = x / ((x - 1/2) * (x + 1/2)) ^ 2 := by
      have E : ∀ p q : ℝ, 0 < p → q = p + 1 → 1 / (2 * p ^ 2) - 1 / (2 * q ^ 2) = ((p + q) / 2) / (p * q) ^ 2 := by
        intro p q p0 hq
        have q0 : q ≠ 0 := by rw [hq]; linarith
        have p0' := p0.ne'
        field_simp; rw [hq]; ring
      rw [E _ _ a (by ring)]; ring
    have m := mul_pos a b
    rw [e, div_le_div_iff₀ (by positivity) (by positivity), one_mul]
    have : (x - 1/2) * (x + 1/2) ≤ x ^ 2 := by nlinarith only []
    refine (pow_le_pow_left₀ m.le this 2).trans_eq (by ring)

lemma ps_z2 : HasSum (fun i : ℕ => 1 / ((i:ℝ) + 1) ^ 2) (π ^ 2 / 6) := by
  have := (hasSum_nat_add_iff' 1).2 hasSum_zeta_two
  simpa using this

lemma ps_z4 : HasSum (fun i : ℕ => 1 / ((i:ℝ) + 1) ^ 4) (π ^ 4 / 90) := by
  have := (hasSum_nat_add_iff' 1).2 hasSum_zeta_four
  simpa using this

lemma ps_pi2 : 1.6449 ≤ π ^ 2 / 6 ∧ π ^ 2 / 6 ≤ 1.64495 := by
  have a := pow_le_pow_left₀ (by norm_num) pi_gt_d6.le 2
  have b := pow_le_pow_left₀ pi_pos.le pi_lt_d6.le 2
  norm_num at a b
  constructor <;> linarith

/-- `-log Γ(1+n)` enclosure on `[0, .15]`. -/
lemma ps_lG1 {n : ℝ} (n0 : 0 ≤ n) (n1 : n ≤ 0.15) :
    0.5772 * n - 0.82248 * n ^ 2 + 0.4 * n ^ 3 - 0.271 * n ^ 4 ≤ -lG (1 + n) ∧
    -lG (1 + n) ≤ 0.57732 * n - 0.82245 * n ^ 2 + 0.401 * n ^ 3 := by
  have h := ps_gauss (s := n) (by linarith) (by linarith)
  obtain ⟨z, hz, z0, z1⟩ := ps_z3
  have lo := hasSum_le (fun i : ℕ => ?_) ((ps_z2.mul_left (n ^ 2 / 2)).sub (hz.mul_left (n ^ 3 / 3))) h
  have hi := hasSum_le (fun i : ℕ => ?_) h (((ps_z2.mul_left (n ^ 2 / 2)).sub (hz.mul_left (n ^ 3 / 3))).add
    (ps_z4.mul_left (n ^ 4 / 4)))
  rotate_left
  · have := (ps_g_bd (x := n / ((i:ℝ) + 1)) (by positivity)).2
    generalize (i:ℝ) + 1 = k at this ⊢
    exact this.trans_eq (by ring)
  · have := (ps_g_bd (x := n / ((i:ℝ) + 1)) (by positivity)).1
    generalize (i:ℝ) + 1 = k at this ⊢
    exact le_trans (le_of_eq (by ring)) this
  have g := ps_gamma
  have p2 := ps_pi2
  have p4 : π ^ 4 / 90 ≤ 1.083 := by
    have := pow_le_pow_left₀ pi_pos.le pi_lt_d6.le 4
    norm_num at this; linarith
  have n2 := sq_nonneg n
  have n3 := pow_nonneg n0 3
  have n4 := pow_nonneg n0 4
  have a := mul_le_mul_of_nonneg_left p2.1 n2
  have a' := mul_le_mul_of_nonneg_left p2.2 n2
  have b := mul_le_mul_of_nonneg_left z0 n3
  have b' := mul_le_mul_of_nonneg_left z1 n3
  have c := mul_le_mul_of_nonneg_left p4 n4
  have d := mul_le_mul_of_nonneg_right g.1 n0
  have d' := mul_le_mul_of_nonneg_right g.2 n0
  constructor <;> linarith

/-- `1/Γ(2-a)` with `n = 1 - a`. -/
theorem ps_Ga {n : ℝ} (n0 : 0 ≤ n) (n1 : n ≤ 0.15) :
    1 + 0.57 * n - 0.834 * n ^ 2 ≤ 1 / Gamma (1 + n) ∧ 1 / Gamma (1 + n) ≤ 1 + 0.578 * n - 0.575 * n ^ 2 := by
  have h := ps_lG1 n0 n1
  have e : 1 / Gamma (1 + n) = exp (-lG (1 + n)) := by
    rw [lG, exp_neg, exp_log (Gamma_pos_of_pos (by linarith)), one_div]
  have nn := mul_nonneg n0 (sub_nonneg.2 n1)
  rw [e]
  constructor
  · set y := 0.577 * n - 0.82248 * n ^ 2 + 0.355 * n ^ 3 with hy
    have y0 : 0 ≤ y := by rw [hy]; nlinarith only [nn, n0, pow_nonneg n0 3]
    have yle : y ≤ -lG (1 + n) := by
      refine le_trans ?_ h.1
      rw [hy]; nlinarith only [n0, mul_nonneg (pow_nonneg n0 3) (sub_nonneg.2 n1)]
    refine le_trans ?_ ((quadratic_le_exp_of_nonneg y0).trans (exp_le_exp.2 yle))
    have yl : 0.577 * n - 0.82248 * n ^ 2 ≤ y := by rw [hy]; have := pow_nonneg n0 3; linarith
    have q0 : 0 ≤ 0.577 * n - 0.82248 * n ^ 2 := by nlinarith only [nn, n0]
    have sq := pow_le_pow_left₀ q0 yl 2
    have := pow_nonneg n0 3
    nlinarith only [sq, yl, nn, n0, this, mul_nonneg (mul_nonneg n0 n0) (sub_nonneg.2 n1), pow_nonneg n0 4]
  · set y := 0.57732 * n - 0.76 * n ^ 2 with hy
    have xle : -lG (1 + n) ≤ y := by
      refine h.2.trans ?_
      rw [hy]; nlinarith only [mul_nonneg (mul_nonneg n0 n0) (sub_nonneg.2 n1)]
    have y0 : 0 ≤ y := by rw [hy]; nlinarith only [nn, n0]
    have y1 : y ≤ 0.57732 * n := by rw [hy]; have := sq_nonneg n; linarith
    refine (exp_le_exp.2 xle).trans ?_
    have eb := exp_bound' y0 (by linarith : y ≤ 1) (n := 3) (by norm_num)
    norm_num [Finset.sum_range_succ, Nat.factorial] at eb
    have s2 := pow_le_pow_left₀ y0 y1 2
    have s3 : y ^ 3 ≤ y ^ 2 * 0.09 := by
      rw [pow_succ]; exact mul_le_mul_of_nonneg_left (by linarith) (sq_nonneg y)
    have := sq_nonneg n
    nlinarith only [eb, s2, s3, hy, n0, this]

/-- `-log Γ(2-b)` on `[0, .15]`. -/
theorem ps_Gb {b : ℝ} (b0 : 0 ≤ b) (b1 : b ≤ 0.15) :
    0.42 * b - 0.371 * b ^ 2 ≤ -lG (2 - b) ∧ -lG (2 - b) ≤ 0.423 * b := by
  have h := ps_gauss (s := -b) (by linarith) (by linarith)
  have e : lG (2 - b) = lG (1 + -b) + log (1 - b) := by
    rw [show 2 - b = (1 + -b) + 1 by ring, lG_succ (by linarith), ← sub_eq_add_neg]
  have t := (hasSum_nat_add_iff' 1).2 h
  simp only [Finset.sum_range_one, Nat.cast_zero, zero_add, div_one] at t
  have g1 : ps_g (-b) = -b - log (1 - b) := by rw [ps_g, ← sub_eq_add_neg]
  have nn : ∀ i : ℕ, 0 ≤ b / (((i+1 : ℕ):ℝ) + 1) ∧ b / (((i+1 : ℕ):ℝ) + 1) ≤ b / 2 := fun i => by
    refine ⟨by positivity, div_le_div_of_nonneg_left b0 (by norm_num) ?_⟩
    have := Nat.cast_nonneg (α := ℝ) i; push_cast; linarith
  have s2 := (hasSum_nat_add_iff' 1).2 ps_z2
  simp only [Finset.sum_range_one, Nat.cast_zero, zero_add, one_pow, div_one] at s2
  have T0 : 0 ≤ lG (1 + -b) + eulerMascheroniConstant * -b - ps_g (-b) := by
    refine t.nonneg fun i => ?_
    have := ps_g_neg (nn i).1 (nn i).2 (by linarith : b / 2 < 1)
    rw [neg_div]
    have h1 := (nn i).1
    exact le_trans (by positivity) this.1
  have T1 := hasSum_le (fun i : ℕ => ?_) t (s2.mul_left (b ^ 2 / 2 + b ^ 3 * (20 / 111)))
  swap
  · have := (ps_g_neg (nn i).1 (nn i).2 (by linarith : b / 2 < 1)).2
    rw [neg_div]
    refine this.trans ?_
    have c : (b / (((i+1 : ℕ):ℝ) + 1)) ^ 3 ≤ (b / (((i+1 : ℕ):ℝ) + 1)) ^ 2 * (b / 2) := by
      rw [pow_succ]; exact mul_le_mul_of_nonneg_left (nn i).2 (sq_nonneg _)
    have d : (b / (((i+1 : ℕ):ℝ) + 1)) ^ 3 / (3 * (1 - b / 2))
        ≤ (b / (((i+1 : ℕ):ℝ) + 1)) ^ 2 * (b / 2) / (3 * (1 - 0.075)) :=
      div_le_div₀ (by have := (nn i).1; positivity) c (by norm_num) (by linarith)
    refine (add_le_add le_rfl d).trans_eq ?_
    rw [div_pow]; ring
  have g := ps_gamma
  have p2 := ps_pi2
  have a := mul_le_mul_of_nonneg_right g.1 b0
  have a' := mul_le_mul_of_nonneg_right g.2 b0
  have w0 : 0 ≤ b ^ 2 / 2 + b ^ 3 * (20 / 111) := by positivity
  have m := mul_le_mul_of_nonneg_left (show π ^ 2 / 6 - 1 ≤ 0.64495 by linarith [p2.2]) w0
  have b3 : b ^ 3 ≤ b ^ 2 * 0.15 := by rw [pow_succ]; exact mul_le_mul_of_nonneg_left b1 (sq_nonneg b)
  have b2 := sq_nonneg b
  constructor <;> linarith

end Smol1
