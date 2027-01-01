import Pos.Both
/-! C1: the Gamma bounds, the coefficients `J_i`, and `H_a`. -/
open MeasureTheory Set Filter Topology Real Bio.smoluchowski_self_similar_uniqueness
namespace Smol1
noncomputable section

/-! ## Gamma -/
lemma art {d x : ℝ} (d0 : 0 ≤ d) (d1 : d ≤ 1) (x0 : 0 ≤ x) (x1 : x < 1) :
    log (1 + d * x) - log (1 - d * x) ≤ d * (log (1 + x) - log (1 - x)) := by
  have dx : d * x < 1 := (mul_le_of_le_one_left x0 d1).trans_lt x1
  have A := hasSum_log_sub_log_of_abs_lt_one (x := d * x) (by rwa [abs_of_nonneg (mul_nonneg d0 x0)])
  have B := hasSum_log_sub_log_of_abs_lt_one (x := x) (by rwa [abs_of_nonneg x0])
  refine hasSum_le (fun k => ?_) A (B.mul_left d)
  rw [mul_pow]
  have h : d ^ (2 * k + 1) ≤ d := pow_le_of_le_one d0 d1 (by omega)
  have : 0 ≤ (2 : ℝ) * (1 / (2 * (k:ℝ) + 1)) := by positivity
  nlinarith [mul_le_mul_of_nonneg_right h (mul_nonneg this (pow_nonneg x0 (2 * k + 1)))]

/-- second-order lower bound for a step of `log Γ` -/
lemma lG_mid {p d : ℝ} (p1 : 1 < p) (d0 : 0 ≤ d) (d1 : d ≤ 1) :
    d * log (p + d / 2 - 1 / 2) ≤ lG (p + d) - lG p := by
  set g : ℕ → ℝ := fun n => lG (p + n + d) - lG (p + n) - d * log (p + n + d / 2 - 1 / 2) with hg
  have anti : Antitone g := antitone_nat_of_succ_le fun n => by
    set x := p + (n:ℝ) with hx
    have x1 : 1 < x := by rw [hx]; linarith [n.cast_nonneg (α := ℝ)]
    set m := x + d / 2 with hm
    have m1 : 1 < m := by linarith
    have m0 : 0 < m := by linarith
    have e : g (n + 1) - g n = (log (x + d) - log x) - d * (log (m + 1 / 2) - log (m - 1 / 2)) := by
      have a := lG_succ (x := x + d) (by linarith)
      have b := lG_succ (x := x) (by linarith)
      simp only [hg, Nat.cast_add, Nat.cast_one]
      rw [show p + ((n:ℝ) + 1) + d = x + d + 1 by rw [hx]; ring, show p + ((n:ℝ) + 1) = x + 1 by rw [hx]; ring,
        show x + 1 + d / 2 - 1 / 2 = m + 1 / 2 by rw [hm]; ring, show p + (n:ℝ) + d = x + d by rw [hx],
        show x + d / 2 - 1 / 2 = m - 1 / 2 by rw [hm], a, b]
      ring
    have h := art (x := 1 / (2 * m)) d0 d1 (by positivity) (by rw [div_lt_one (by positivity)]; linarith)
    have l1 : log (1 + d * (1 / (2 * m))) - log (1 - d * (1 / (2 * m))) = log (x + d) - log x := by
      have c1 : 1 + d * (1 / (2 * m)) = (x + d) / m := by rw [hm] at m0 ⊢; field_simp; ring
      have c2 : 1 - d * (1 / (2 * m)) = x / m := by rw [hm] at m0 ⊢; field_simp; ring
      rw [c1, c2, log_div (by linarith) m0.ne', log_div (by linarith) m0.ne']; ring
    have l2 : log (1 + 1 / (2 * m)) - log (1 - 1 / (2 * m)) = log (m + 1 / 2) - log (m - 1 / 2) := by
      have c1 : 1 + 1 / (2 * m) = (m + 1 / 2) / m := by field_simp
      have c2 : 1 - 1 / (2 * m) = (m - 1 / 2) / m := by field_simp
      rw [c1, c2, log_div (by linarith) m0.ne', log_div (by linarith) m0.ne']; ring
    rw [l1, l2] at h
    linarith
  have lim : Tendsto g atTop (𝓝 0) := by
    have T : ∀ c e : ℝ, Tendsto (fun n : ℕ => log ((n:ℝ) + c) - log ((n:ℝ) + e)) atTop (𝓝 0) := fun c e => by
      have t : ∀ c : ℝ, Tendsto (fun n : ℕ => log ((n:ℝ) + c) - log n) atTop (𝓝 0) := fun c =>
        (Real.tendsto_log_comp_add_sub_log c).comp tendsto_natCast_atTop_atTop
      simpa using ((t c).sub (t e)).congr fun n => by ring
    have low : ∀ n : ℕ, d * (log ((n:ℝ) + (p - 1)) - log ((n:ℝ) + (p + d / 2 - 1 / 2))) ≤ g n := fun n => by
      have h := le_lG_step (p := p + n) (by linarith [n.cast_nonneg (α := ℝ)]) d0
      simp only [hg]
      rw [show (n:ℝ) + (p - 1) = p + n - 1 by ring, show (n:ℝ) + (p + d / 2 - 1 / 2) = p + n + d / 2 - 1 / 2 by ring]
      linarith
    have up : ∀ n : ℕ, g n ≤ d * (log ((n:ℝ) + (p + d)) - log ((n:ℝ) + (p + d / 2 - 1 / 2))) := fun n => by
      have h := lG_step_le (p := p + n) (by linarith [n.cast_nonneg (α := ℝ)]) d0
      simp only [hg]
      rw [show (n:ℝ) + (p + d) = p + n + d by ring, show (n:ℝ) + (p + d / 2 - 1 / 2) = p + n + d / 2 - 1 / 2 by ring]
      linarith
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le (by simpa using (T _ _).const_mul d)
      (by simpa using (T _ _).const_mul d) low up
  have := anti.le_of_tendsto lim 0
  simp only [hg, Nat.cast_zero, add_zero] at this
  linarith

lemma lG_prod {d : ℝ} (d0 : 0 ≤ d) (n : ℕ) :
    lG (1 + n + d) - lG (1 + n) = lG (1 + d) + log (∏ i ∈ Finset.range n, (1 + d / (1 + i))) := by
  have h := lG_shift (x := 1) one_pos d0 n
  have z : lG 1 = 0 := by simp [lG]
  rw [z, sub_zero] at h
  rw [h, log_prod fun i _ => ?_]
  have : (0:ℝ) < 1 + d / (1 + i) := by positivity
  exact this.ne'

theorem Gamma_lb {d : ℝ} (d0 : 0 ≤ d) (d1 : d ≤ 1) (n : ℕ) (n0 : 0 < n) :
    (n + d / 2 + 1 / 2) ^ d / ∏ i ∈ Finset.range n, (1 + d / (1 + i)) ≤ Gamma (1 + d) := by
  have n1 : (1:ℝ) ≤ n := by exact_mod_cast n0
  have P : (0:ℝ) < ∏ i ∈ Finset.range n, (1 + d / (1 + i)) := Finset.prod_pos fun i _ => by positivity
  have h := lG_mid (p := 1 + n) (by linarith) d0 d1
  rw [lG_prod d0, show (1:ℝ) + n + d / 2 - 1 / 2 = n + d / 2 + 1 / 2 by ring] at h
  have x0 : (0:ℝ) < n + d / 2 + 1 / 2 := by positivity
  have G := Gamma_pos_of_pos (show (0:ℝ) < 1 + d by linarith)
  rw [← log_le_log_iff (div_pos (rpow_pos_of_pos x0 _) P) G, log_div (rpow_pos_of_pos x0 _).ne' P.ne', log_rpow x0]
  unfold lG at h; linarith

theorem Gamma_ub {d : ℝ} (d0 : 0 ≤ d) (d1 : d ≤ 1) (n : ℕ) (n0 : 0 < n) :
    Gamma (1 + d) ≤ (n + 1) / ((n + 1 + d / 2) ^ (1 - d) * ∏ i ∈ Finset.range n, (1 + d / (1 + i))) := by
  have n1 : (1:ℝ) ≤ n := by exact_mod_cast n0
  have P : (0:ℝ) < ∏ i ∈ Finset.range n, (1 + d / (1 + i)) := Finset.prod_pos fun i _ => by positivity
  have h := lG_mid (p := 1 + n + d) (d := 1 - d) (by linarith) (by linarith) (by linarith)
  rw [show (1:ℝ) + n + d + (1 - d) = (1 + n) + 1 by ring,
    show (1:ℝ) + n + d + (1 - d) / 2 - 1 / 2 = n + 1 + d / 2 by ring, lG_succ (by positivity)] at h
  have e := lG_prod d0 n
  have x0 : (0:ℝ) < n + 1 + d / 2 := by positivity
  have y0 := rpow_pos_of_pos x0 (1 - d)
  have G := Gamma_pos_of_pos (show (0:ℝ) < 1 + d by linarith)
  rw [← log_le_log_iff G (div_pos (by positivity) (mul_pos y0 P)), log_div (by positivity) (mul_pos y0 P).ne',
    log_mul y0.ne' P.ne', log_rpow x0, show (n:ℝ) + 1 = 1 + n by ring]
  rw [show (1:ℝ) + n + d / 2 = n + 1 + d / 2 by ring]
  unfold lG at h e; linarith

/-- check `c ≤ Γ(1+k/m)` by rational arithmetic -/
lemma Gamma_check {c d : ℝ} (k m n : ℕ) (d0 : 0 ≤ d) (d1 : d ≤ 1) (n0 : 0 < n) (m0 : 0 < m) (e : d * m = k) (c0 : 0 ≤ c)
    (h : (c * ∏ i ∈ Finset.range n, (1 + d / (1 + i))) ^ m ≤ (n + d / 2 + 1 / 2) ^ k) : c ≤ Gamma (1 + d) := by
  have P : (0:ℝ) < ∏ i ∈ Finset.range n, (1 + d / (1 + i)) := Finset.prod_pos fun i _ => by positivity
  refine le_trans ?_ (Gamma_lb d0 d1 n n0)
  have x0 : (0:ℝ) ≤ n + d / 2 + 1 / 2 := by positivity
  rw [le_div_iff₀ P]
  refine le_of_pow_le_pow_left₀ m0.ne' (rpow_nonneg x0 _) (h.trans_eq ?_)
  rw [← rpow_natCast (( _ : ℝ) ^ d) m, ← rpow_mul x0, e, rpow_natCast]

/-- `A = G_a/a` -/
def Aa (a : ℝ) : ℝ := Gamma (2 - a) / a

lemma Gamma_dlog {x y : ℝ} (x1 : 1.15 ≤ x) (xy : x ≤ y) (y1 : y ≤ x + 1) :
    -(0.43 * (y - x)) ≤ lG y - lG x := by
  have h := le_lG_diff (x := x) (d := y - x) (by linarith) (by linarith) 8 (by push_cast; linarith)
  rw [show x + (y - x) = y by ring] at h
  refine le_trans ?_ h
  have s : ∑ i ∈ Finset.range 8, (y - x) / (x + i) ≤ (y - x) * ∑ i ∈ Finset.range 8, 1 / (1.15 + (i:ℝ)) := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [mul_one_div]
    exact div_le_div_of_nonneg_left (by linarith) (by positivity) (by linarith)
  have l : (2.098:ℝ) ≤ log (x + (8:ℕ) - 1) := by
    have h0 : (2.098:ℝ) ≤ log 8.15 := by
      have e : (8.15:ℝ) = 2^3 * (1 + 0.15/8) := by norm_num
      have a := le_log_one_add_of_nonneg (show (0:ℝ) ≤ 0.15/8 by norm_num)
      rw [e, log_mul (by norm_num) (by norm_num), log_pow]
      have := Real.log_two_gt_d9
      norm_num at a ⊢; linarith
    refine h0.trans (log_le_log (by norm_num) ?_)
    push_cast; linarith
  have v : ∑ i ∈ Finset.range 8, 1 / (1.15 + (i:ℝ)) ≤ 2.52 := by
    simp only [Finset.sum_range_succ, Finset.sum_range_zero]; norm_num
  have := mul_le_mul_of_nonneg_left l (show 0 ≤ y - x by linarith)
  have := mul_le_mul_of_nonneg_left v (show 0 ≤ y - x by linarith)
  linarith

/-- `-(log A)' ≥ 1/a' - .43` -/
lemma Aa_step {a a' : ℝ} (a0 : 0 < a) (aa : a ≤ a') (a1 : a' ≤ 0.85) (a2 : a' ≤ a + 1) :
    Aa a' * (1 + (1 / a' - 0.43) * (a' - a)) ≤ Aa a := by
  have a0' : 0 < a' := a0.trans_le aa
  have G : ∀ b : ℝ, b ≤ 0.85 → 0 < Gamma (2 - b) := fun b h => Gamma_pos_of_pos (by linarith)
  have h := Gamma_dlog (x := 2 - a') (y := 2 - a) (by linarith) (by linarith) (by linarith)
  have l : (a' - a) / a' ≤ log a' - log a := by
    have := log_le_sub_one_of_pos (div_pos a0 a0')
    rw [log_div a0.ne' a0'.ne'] at this
    rw [sub_div, div_self a0'.ne']; linarith
  have A0 : ∀ b : ℝ, 0 < b → b ≤ 0.85 → 0 < Aa b := fun b h0 h1 => div_pos (G b h1) h0
  have key : (1 / a' - 0.43) * (a' - a) ≤ log (Aa a) - log (Aa a') := by
    unfold Aa
    rw [log_div (G a (aa.trans a1)).ne' a0.ne', log_div (G a' a1).ne' a0'.ne']
    unfold lG at h
    have e : (1 / a' - 0.43) * (a' - a) = (a' - a) / a' - 0.43 * (a' - a) := by ring
    rw [show (2 - a) - (2 - a') = a' - a by ring] at h
    linarith
  have m := (add_one_le_exp ((1 / a' - 0.43) * (a' - a))).trans (exp_le_exp.2 key)
  rw [exp_sub, exp_log (A0 a a0 (aa.trans a1)), exp_log (A0 a' a0' a1), add_comm] at m
  rw [le_div_iff₀ (A0 a' a0' a1)] at m
  linarith

lemma Aa_anti {a a' : ℝ} (a0 : 0.1 ≤ a) (aa : a ≤ a') (a1 : a' ≤ 0.85) : Aa a' ≤ Aa a := by
  have a0' : 0 < a' := by linarith
  have h := Aa_step (by linarith) aa a1 (by linarith)
  refine le_trans (le_mul_of_one_le_right (div_pos (Gamma_pos_of_pos (by linarith)) a0').le ?_) h
  have : (0.43:ℝ) ≤ 1 / a' := by rw [le_div_iff₀ a0']; linarith
  have := mul_nonneg (show 0 ≤ 1 / a' - 0.43 by linarith) (sub_nonneg.2 aa)
  linarith

lemma Aa_at {c a : ℝ} (a0 : 0 < a) (h : c * a ≤ Gamma (1 + (1 - a))) : c ≤ Aa a := by
  rw [Aa, le_div_iff₀ a0, show (2:ℝ) - a = 1 + (1 - a) by ring]; exact h

/-- the table of lower bounds for `A` -/
theorem Aa_table {a : ℝ} (a0 : 0.1 ≤ a) :
    (a ≤ 0.70 → 1.27 ≤ Aa a) ∧ (a ≤ 0.75 → 1.19 ≤ Aa a) ∧ (a ≤ 0.80 → 1.145 ≤ Aa a) ∧
    (a ≤ 0.82 → 1.125 ≤ Aa a) ∧ (a ≤ 0.85 → 1.096 ≤ Aa a) := by
  have go : ∀ (c u : ℝ), a ≤ u → u ≤ 0.85 → 0 < u → c * u ≤ Gamma (1 + (1 - u)) → c ≤ Aa a := fun c u h1 h2 h3 h =>
    (Aa_at h3 h).trans (Aa_anti a0 h1 h2)
  refine ⟨fun h => go _ _ h (by norm_num) (by norm_num) ?_, fun h => go _ _ h (by norm_num) (by norm_num) ?_,
    fun h => go _ _ h (by norm_num) (by norm_num) ?_, fun h => go _ _ h (by norm_num) (by norm_num) ?_,
    fun h => go _ _ h (by norm_num) (by norm_num) ?_⟩
  · refine Gamma_check 3 10 5 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) ?_
    simp only [Finset.prod_range_succ, Finset.prod_range_zero]; norm_num
  · refine Gamma_check 1 4 5 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) ?_
    simp only [Finset.prod_range_succ, Finset.prod_range_zero]; norm_num
  · refine Gamma_check 1 5 6 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) ?_
    simp only [Finset.prod_range_succ, Finset.prod_range_zero]; norm_num
  · refine Gamma_check 9 50 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) ?_
    simp only [Finset.prod_range_succ, Finset.prod_range_zero]; norm_num
  · refine Gamma_check 3 20 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) ?_
    simp only [Finset.prod_range_succ, Finset.prod_range_zero]; norm_num

theorem Aa_line {a : ℝ} (a0 : 0.80 ≤ a) (a1 : a ≤ 0.85) : 1.096 + 0.80 * (0.85 - a) ≤ Aa a := by
  have h := Aa_step (a := a) (a' := 0.85) (by linarith) a1 le_rfl (by linarith)
  have b := (Aa_table (a := 0.85) (by norm_num)).2.2.2.2 le_rfl
  refine le_trans ?_ h
  have : 0 ≤ (1 / 0.85 - 0.43) * (0.85 - a) := mul_nonneg (by norm_num) (by linarith)
  refine le_trans ?_ (mul_le_mul_of_nonneg_right b (by linarith))
  norm_num; linarith

lemma lG_two : lG 2 = 0 := by simp [lG, Gamma_two]
lemma Gb_gen {b x c d : ℝ} (b0 : 0 < b) (bx : b ≤ x) (x1 : x ≤ 1) (c0 : 0 ≤ c) (ed : d = 1 - x) (cx1 : c * x ≤ 1)
    (k m n : ℕ) (n0 : 0 < n) (m0 : 0 < m) (e : (1 - d) * m = k)
    (h : ((n + 1) / ((1 / (1 + c * x + (c * x)^2 / 2 + (c * x)^3 / 4)) * ∏ i ∈ Finset.range n, (1 + d / (1 + i)))) ^ m
      ≤ (n + 1 + d / 2) ^ k) : 1 + c * b ≤ 1 / Gamma (2 - b) := by
  have x0 : 0 < x := b0.trans_le bx
  have d0 : 0 ≤ d := by linarith
  have d1 : d ≤ 1 := by linarith
  set z := c * x with hz
  have z0 : 0 ≤ z := mul_nonneg c0 x0.le
  set V := 1 / (1 + z + z^2 / 2 + z^3 / 4) with hV
  have V0 : 0 < V := by positivity
  have G : 0 < Gamma (2 - b) := Gamma_pos_of_pos (by linarith)
  have Gx : 0 < Gamma (2 - x) := Gamma_pos_of_pos (by linarith)
  have cb : 0 < 1 + c * b := by positivity
  have P : (0:ℝ) < ∏ i ∈ Finset.range n, (1 + d / (1 + i)) := Finset.prod_pos fun i _ => by positivity
  have x00 : (0:ℝ) ≤ n + 1 + d / 2 := by positivity
  have U : Gamma (2 - x) ≤ V := by
    rw [show 2 - x = 1 + d by rw [ed]; ring]
    refine (Gamma_ub d0 d1 n n0).trans ?_
    have r := le_of_pow_le_pow_left₀ m0.ne' (rpow_nonneg x00 (1 - d)) (h.trans_eq (by
      rw [← rpow_natCast ((_ : ℝ) ^ (1 - d)) m, ← rpow_mul x00, e, rpow_natCast]))
    have y0 : (0:ℝ) < (n + 1 + d / 2) ^ (1 - d) := rpow_pos_of_pos (by positivity) _
    rw [div_le_iff₀ (mul_pos V0 P)] at r
    rw [div_le_iff₀ (mul_pos y0 P)]
    exact r.trans_eq (by ring)
  have ex : exp z ≤ 1 + z + z^2 / 2 + z^3 / 4 := by
    have h := Real.exp_bound' z0 cx1 (n := 3) (by norm_num)
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial] at h
    push_cast at h
    have := pow_nonneg z0 3
    linarith
  have l1 : lG (2 - x) ≤ -z := by
    have h1 : Gamma (2 - x) ≤ exp (-z) := by
      refine U.trans ?_
      rw [exp_neg, hV, one_div]
      exact inv_anti₀ (exp_pos _) ex
    have := log_le_log Gx h1
    rwa [log_exp] at this
  have l2 : lG (2 - b) ≤ -(c * b) := by
    have conv := lG_conv.2 (show (2 - x) ∈ Ioi (0:ℝ) by simp; linarith) (show (2:ℝ) ∈ Ioi (0:ℝ) by simp)
      (div_nonneg b0.le x0.le) (show 0 ≤ 1 - b / x by rw [sub_nonneg, div_le_one x0]; exact bx) (by ring)
    have e2 : b / x * (2 - x) + (1 - b / x) * 2 = 2 - b := by field_simp; ring
    simp only [smul_eq_mul, e2, lG_two, mul_zero, add_zero] at conv
    refine conv.trans ((mul_le_mul_of_nonneg_left l1 (div_nonneg b0.le x0.le)).trans_eq (by rw [hz]; field_simp))
  have le1 : (1 + c * b) * Gamma (2 - b) ≤ 1 := by
    have h1 : Gamma (2 - b) ≤ exp (-(c * b)) := by
      rw [← exp_log G]; exact exp_le_exp.2 l2
    have h2 : 1 + c * b ≤ exp (c * b) := by linarith [add_one_le_exp (c * b)]
    refine (mul_le_mul h2 h1 G.le (exp_pos _).le).trans_eq ?_
    rw [← exp_add, add_neg_cancel, exp_zero]
  rw [le_div_iff₀ G]; exact le1

/-- `1/G_b ≥ 1 + .29 b` -/
theorem Gb29 {b : ℝ} (b0 : 0 < b) (b1 : b ≤ 1 / 3) : 1 + 0.29 * b ≤ 1 / Gamma (2 - b) := by
  refine Gb_gen (x := 1/3) (d := 2/3) b0 b1 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    1 3 4 (by norm_num) (by norm_num) (by norm_num) ?_
  simp only [Finset.prod_range_succ, Finset.prod_range_zero]; norm_num
/-- `1/G_b ≥ 1 + .36 b` -/
theorem Gb36 {b : ℝ} (b0 : 0 < b) (b1 : b ≤ 0.15) : 1 + 0.36 * b ≤ 1 / Gamma (2 - b) := by
  refine Gb_gen (x := 0.15) (d := 0.85) b0 b1 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    3 20 6 (by norm_num) (by norm_num) (by norm_num) ?_
  simp only [Finset.prod_range_succ, Finset.prod_range_zero]; norm_num

/-! ## `J_i` and `H_a` -/
/-- `J_i(a) = h_i(a)/a` -/
def Jc (a : ℝ) (i : ℕ) : ℝ := hc a i / a

lemma Jc_succ (a : ℝ) (a0 : a ≠ 0) (n : ℕ) :
    Jc a (n + 1) = (1 - a) * (1 + a / (n + 2)) * ((∏ j ∈ Finset.range n, (1 + a / (j + 1))) / (n + 1)) := by
  have e : ∀ n : ℕ, pf a (n + 1) = a * (∏ j ∈ Finset.range n, (1 + a / (j + 1))) / (n + 1) := by
    intro n
    induction n with
    | zero => simp [pf_succ, pf_zero]
    | succ n ih =>
      rw [pf_succ, ih, Finset.prod_range_succ]
      have : (n:ℝ) + 1 ≠ 0 := by positivity
      have : (n:ℝ) + 2 ≠ 0 := by positivity
      push_cast; field_simp
  rw [Jc, hc_eq, e]
  rw [show (((n+1:ℕ):ℝ) + 1) = (n:ℝ) + 2 by push_cast; ring]
  field_simp

/-- `J_i` decreases in `a` on `[2/3,1)`, for `i ≤ 7` -/
lemma Jc_anti {a a' : ℝ} (a0 : 2 / 3 ≤ a) (aa : a ≤ a') (a1 : a' < 1) {n : ℕ} (hn : n ≤ 6) :
    Jc a' (n + 1) ≤ Jc a (n + 1) := by
  have a00 : 0 < a := by linarith
  have a0' : 0 < a' := by linarith
  have p : ∀ x : ℝ, 0 < x → x < 1 → 0 < Jc x (n + 1) := fun x x0 x1 => div_pos (hc_pos x0 x1 _) x0
  have l : ∀ c : ℝ, 0 < c → log (1 + a' / c) - log (1 + a / c) ≤ (a' - a) / (c + a) := by
    intro c c0
    have h := log_le_sub_one_of_pos (show 0 < (1 + a' / c) / (1 + a / c) by positivity)
    rw [log_div (by positivity) (by positivity)] at h
    refine h.trans_eq ?_
    have : c + a ≠ 0 := by positivity
    field_simp; ring
  have l1 : log (1 - a') - log (1 - a) ≤ -((a' - a) * 3) := by
    have h := log_le_sub_one_of_pos (show 0 < (1 - a') / (1 - a) from div_pos (by linarith) (by linarith))
    rw [log_div (by linarith) (by linarith)] at h
    refine h.trans ?_
    have m : 0 < 1 - a := by linarith
    rw [div_sub_one m.ne', div_le_iff₀ m]
    nlinarith [mul_nonneg (sub_nonneg.2 aa) (show 0 ≤ 3 * a - 2 by linarith)]
  have s : 1 / ((n:ℝ) + 2 + a) + ∑ j ∈ Finset.range n, 1 / ((j:ℝ) + 1 + a) ≤ 3 := by
    have t : ∑ j ∈ Finset.range n, 1 / ((j:ℝ) + 1 + a) ≤ ∑ j ∈ Finset.range 6, 1 / ((j:ℝ) + 1 + 2/3) := by
      refine (Finset.sum_le_sum fun j _ => ?_).trans (Finset.sum_le_sum_of_subset_of_nonneg
        (Finset.range_subset_range.2 hn) fun j _ _ => by positivity)
      exact one_div_le_one_div_of_le (by positivity) (by linarith)
    have v : ∑ j ∈ Finset.range 6, 1 / ((j:ℝ) + 1 + 2/3) ≤ 2 := by
      simp only [Finset.sum_range_succ, Finset.sum_range_zero]; norm_num
    have u : 1 / ((n:ℝ) + 2 + a) ≤ 1 := by
      rw [div_le_one (by positivity)]; linarith [n.cast_nonneg (α := ℝ)]
    linarith
  have key : log (Jc a' (n + 1)) ≤ log (Jc a (n + 1)) := by
    have e : ∀ x : ℝ, 0 < x → x < 1 → log (Jc x (n + 1)) = log (1 - x) + log (1 + x / (n + 2))
        + (∑ j ∈ Finset.range n, log (1 + x / (j + 1))) - log (n + 1) := by
      intro x x0 x1
      have q : (0:ℝ) < ∏ j ∈ Finset.range n, (1 + x / (j + 1)) := Finset.prod_pos fun i _ => by positivity
      have m : 0 < 1 - x := by linarith
      rw [Jc_succ x x0.ne', log_mul (by positivity) (by positivity), log_mul m.ne' (by positivity),
        log_div q.ne' (by positivity), log_prod fun i _ => by positivity]
      ring
    rw [e a' a0' a1, e a a00 (aa.trans_lt a1)]
    have t : ∑ j ∈ Finset.range n, (log (1 + a' / (j + 1)) - log (1 + a / (j + 1)))
        ≤ (a' - a) * ∑ j ∈ Finset.range n, 1 / ((j:ℝ) + 1 + a) := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun j _ => ?_
      rw [mul_one_div]; exact l _ (by positivity)
    rw [Finset.sum_sub_distrib] at t
    have u := (l ((n:ℝ) + 2) (by positivity)).trans_eq (mul_one_div _ _).symm
    have := mul_le_mul_of_nonneg_left s (sub_nonneg.2 aa)
    linarith
  exact (log_le_log_iff (p a' a0' a1) (p a a00 (aa.trans_lt a1))).1 key

/-- the table of lower bounds for `J_i(a)`, at the right ends; use `Jc_anti` for smaller `a` -/
lemma Jc_tab {a u : ℝ} (a0 : 2 / 3 ≤ a) (au : a ≤ u) (u1 : u < 1) {n : ℕ} (hn : n ≤ 6) {c : ℝ}
    (h : c ≤ Jc u (n + 1)) : c ≤ Jc a (n + 1) := h.trans (Jc_anti a0 au u1 hn)

def L70 : List ℝ := [0.405, 0.314, 0.269, 0.241, 0.222, 0.208, 0.197]
def L75 : List ℝ := [0.343, 0.273, 0.237, 0.215, 0.198]
def L80 : List ℝ := [0.28, 0.228, 0.201, 0.184, 0.17]
def L85 : List ℝ := [0.213, 0.177, 0.159, 0.148, 0.140, 0.130]
def L87 : List ℝ := [0.184, 0.154, 0.139, 0.130, 0.123, 0.117]

lemma Jc_vals {n : ℕ} :
    (n < 7 → L70.getD n 0 ≤ Jc 0.70 (n + 1)) ∧ (n < 5 → L75.getD n 0 ≤ Jc 0.75 (n + 1)) ∧
    (n < 5 → L80.getD n 0 ≤ Jc 0.80 (n + 1)) ∧ (n < 6 → L85.getD n 0 ≤ Jc 0.85 (n + 1)) ∧
    (n < 6 → L87.getD n 0 ≤ Jc 0.87 (n + 1)) := by
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_⟩
  all_goals
    interval_cases n <;> rw [Jc_succ _ (by norm_num)] <;>
      simp only [L70, L75, L80, L85, L87, List.getD_cons_zero, List.getD_cons_succ, Finset.prod_range_succ,
        Finset.prod_range_zero] <;> norm_num

/-- the table of C1: `J_{n+1}(a)` on each row -/
theorem Jc_table {a : ℝ} (a0 : 2 / 3 ≤ a) {n : ℕ} :
    (n < 7 → a ≤ 0.70 → L70.getD n 0 ≤ Jc a (n + 1)) ∧ (n < 5 → a ≤ 0.75 → L75.getD n 0 ≤ Jc a (n + 1)) ∧
    (n < 5 → a ≤ 0.80 → L80.getD n 0 ≤ Jc a (n + 1)) ∧ (n < 6 → a ≤ 0.85 → L85.getD n 0 ≤ Jc a (n + 1)) ∧
    (n < 6 → a ≤ 0.87 → L87.getD n 0 ≤ Jc a (n + 1)) := by
  have v := Jc_vals (n := n)
  exact ⟨fun h au => Jc_tab a0 au (by norm_num) (by omega) (v.1 h),
    fun h au => Jc_tab a0 au (by norm_num) (by omega) (v.2.1 h),
    fun h au => Jc_tab a0 au (by norm_num) (by omega) (v.2.2.1 h),
    fun h au => Jc_tab a0 au (by norm_num) (by omega) (v.2.2.2.1 h),
    fun h au => Jc_tab a0 au (by norm_num) (by omega) (v.2.2.2.2 h)⟩
end
end Smol1
