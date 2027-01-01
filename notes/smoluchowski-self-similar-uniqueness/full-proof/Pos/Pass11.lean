import Pos.Gam
/-! Sharp bounds for `log Γ` from finite products, and the numerical constants near `a = 1` and `b = 0`. -/
open MeasureTheory Set Filter Topology Real Bio.smoluchowski_self_similar_uniqueness
namespace Smol1
noncomputable section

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

lemma ps_gexp {f f' : ℝ → ℝ} {c x : ℝ} (d : ∀ y, 0 ≤ y → y ≤ c → HasDerivAt f (f' y) y) (f0 : f 0 = 0)
    (h : ∀ y, 0 ≤ y → y ≤ c → 0 ≤ f' y) (x0 : 0 ≤ x) (xc : x ≤ c) : 0 ≤ f x := by
  have m : MonotoneOn f (Icc 0 c) :=
    monotoneOn_of_hasDerivWithinAt_nonneg (f' := f') (convex_Icc 0 c)
      (fun y hy => (d y hy.1 hy.2).continuousAt.continuousWithinAt)
      (fun y hy => by rw [interior_Icc] at hy; exact (d y hy.1.le hy.2.le).hasDerivWithinAt)
      (fun y hy => by rw [interior_Icc] at hy; exact h y hy.1.le hy.2.le)
  have := m (left_mem_Icc.2 (x0.trans xc)) ⟨x0, xc⟩ x0
  rwa [f0] at this

def ps_g (x : ℝ) : ℝ := x - log (1 + x)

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

/-! ### `Γ` near `1` and `2`: shift by 31 steps, where `log Γ` is a midpoint rule and `log 32 = 5 log 2` -/
lemma lG_one : lG 1 = 0 := by simp [lG]
lemma lG_two : lG 2 = 0 := by rw [show (2:ℝ) = 1 + 1 by norm_num, lG_succ one_pos, lG_one]; simp
lemma log_sub_le {x y : ℝ} (x0 : 0 < x) (y0 : 0 < y) : log x - log y ≤ x / y - 1 := by
  rw [← log_div x0.ne' y0.ne']; exact log_le_sub_one_of_pos (div_pos x0 y0)
lemma log32 : 3.465735 ≤ log 32 ∧ log 32 ≤ 3.465737 := by
  rw [show (32:ℝ) = 2 ^ 5 by norm_num, log_pow]
  have := log_two_gt_d9; have := log_two_lt_d9
  push_cast; constructor <;> linarith
lemma sum31 : (4.02724 ≤ ∑ i ∈ Finset.range 31, 1 / (1 + (i:ℝ)) ∧ ∑ i ∈ Finset.range 31, 1 / (1 + (i:ℝ)) ≤ 4.02725) ∧
    (1.61318 ≤ ∑ i ∈ Finset.range 31, 1 / (1 + (i:ℝ)) ^ 2 ∧ ∑ i ∈ Finset.range 31, 1 / (1 + (i:ℝ)) ^ 2 ≤ 1.6132) ∧
    ∑ i ∈ Finset.range 31, 1 / (1 + (i:ℝ)) ^ 3 ≤ 1.2016 := by
  simp only [Finset.sum_range_succ, Finset.sum_range_zero]; norm_num
lemma sum32 : (3.058495 ≤ ∑ i ∈ Finset.range 31, 1 / (2 + (i:ℝ)) ∧ ∑ i ∈ Finset.range 31, 1 / (2 + (i:ℝ)) ≤ 3.058496) ∧
    ∑ i ∈ Finset.range 31, 1 / (2 + (i:ℝ)) ^ 2 ≤ 0.6142 ∧ 0.6 ≤ ∑ i ∈ Finset.range 31, 1 / (2 + (i:ℝ)) ^ 2 := by
  simp only [Finset.sum_range_succ, Finset.sum_range_zero]; norm_num

/-- `1/Γ(2-a)` with `n = 1 - a`. -/
theorem ps_Ga {n : ℝ} (n0 : 0 ≤ n) (n1 : n ≤ 0.15) :
    1 + 0.57 * n - 0.834 * n ^ 2 ≤ 1 / Gamma (1 + n) ∧ 1 / Gamma (1 + n) ≤ 1 + 0.578 * n - 0.575 * n ^ 2 := by
  have sh := lG_shift (x := 1) one_pos n0 31
  rw [lG_one, sub_zero] at sh
  obtain ⟨⟨a1, a2⟩, ⟨b1, b2⟩, c⟩ := sum31
  have l := log32
  have n2 := sq_nonneg n
  have n3 := pow_nonneg n0 3
  have e : 1 / Gamma (1 + n) = exp (-lG (1 + n)) := by
    rw [lG, exp_neg, exp_log (Gamma_pos_of_pos (by linarith)), one_div]
  have g := fun i : ℕ => ps_g_bd (x := n / (1 + (i:ℝ))) (by positivity)
  have ge : ∀ i : ℕ, n / (1 + (i:ℝ)) = n * (1 / (1 + i)) := fun i => by rw [mul_one_div]
  unfold ps_g at g
  rw [e]
  constructor
  · have M := lG_mid (p := 1 + ((31:ℕ):ℝ) + n) (d := 1 - n) (by push_cast; linarith) (by linarith) (by linarith)
    rw [show 1 + ((31:ℕ):ℝ) + n + (1 - n) = 1 + ((31:ℕ):ℝ) + 1 by ring, lG_succ (by positivity),
      show 1 + ((31:ℕ):ℝ) + n + (1 - n) / 2 - 1 / 2 = 32 + n / 2 by push_cast; ring,
      show log (1 + ((31:ℕ):ℝ)) = log 32 by norm_num] at M
    have L := log_sub_le (show (0:ℝ) < 32 by norm_num) (show 0 < 32 + n / 2 by linarith)
    have L' : 32 / (32 + n / 2) ≤ 1 - 0.0155 * n := by
      rw [div_le_iff₀ (by linarith)]; nlinarith only [mul_nonneg n0 (sub_nonneg.2 n1), n0]
    have S : n * ∑ i ∈ Finset.range 31, 1 / (1 + (i:ℝ)) - n ^ 2 / 2 * ∑ i ∈ Finset.range 31, 1 / (1 + (i:ℝ)) ^ 2
        ≤ ∑ i ∈ Finset.range 31, log (1 + n / (1 + (i:ℝ))) := by
      simp only [Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_le_sum fun i _ => ?_
      have h := (g i).2
      have y0 : 0 ≤ n / (1 + (i:ℝ)) := by positivity
      have y1 : n / (1 + (i:ℝ)) ≤ 1 := by rw [div_le_one (by positivity)]; linarith [(Nat.cast_nonneg i : (0:ℝ) ≤ i)]
      have h4 := mul_nonneg (pow_nonneg y0 3) (sub_nonneg.2 y1)
      have h3 := pow_nonneg y0 3
      have e2 : n ^ 2 / 2 * (1 / (1 + (i:ℝ)) ^ 2) = (n / (1 + (i:ℝ))) ^ 2 / 2 := by rw [div_pow]; ring
      rw [e2, ← ge i]; linarith
    have m := mul_le_mul_of_nonneg_left (show log 32 + 0.0155 * n ≤ log (32 + n / 2) by linarith) (show 0 ≤ 1 - n by linarith)
    have := mul_le_mul_of_nonneg_left a1 n0
    have := mul_le_mul_of_nonneg_left b2 n2
    have := mul_le_mul_of_nonneg_left l.2 n0
    linarith [add_one_le_exp (-lG (1 + n))]
  · have M := lG_mid (p := 1 + ((31:ℕ):ℝ)) (d := n) (by push_cast; linarith) n0 (by linarith)
    rw [show 1 + ((31:ℕ):ℝ) + n / 2 - 1 / 2 = 31.5 + n / 2 by push_cast; ring] at M
    have L := log_sub_le (show (0:ℝ) < 32 by norm_num) (show 0 < 31.5 + n / 2 by linarith)
    have L' : 32 / (31.5 + n / 2) ≤ 32 / 31.5 := div_le_div_of_nonneg_left (by norm_num) (by norm_num) (by linarith)
    have S : ∑ i ∈ Finset.range 31, log (1 + n / (1 + (i:ℝ))) ≤ n * ∑ i ∈ Finset.range 31, 1 / (1 + (i:ℝ))
        - n ^ 2 / 2 * ∑ i ∈ Finset.range 31, 1 / (1 + (i:ℝ)) ^ 2 + n ^ 3 / 3 * ∑ i ∈ Finset.range 31, 1 / (1 + (i:ℝ)) ^ 3 := by
      simp only [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun i _ => ?_
      have h := (g i).1
      have e2 : n ^ 2 / 2 * (1 / (1 + (i:ℝ)) ^ 2) = (n / (1 + (i:ℝ))) ^ 2 / 2 := by rw [div_pow]; ring
      have e3 : n ^ 3 / 3 * (1 / (1 + (i:ℝ)) ^ 3) = (n / (1 + (i:ℝ))) ^ 3 / 3 := by rw [div_pow]; ring
      rw [e2, e3, ← ge i]; linarith
    have m := mul_le_mul_of_nonneg_left (show 3.44986 ≤ log (31.5 + n / 2) by linarith [show (32:ℝ) / 31.5 ≤ 1.015874 by norm_num]) n0
    have := mul_le_mul_of_nonneg_left a2 n0
    have := mul_le_mul_of_nonneg_left b1 n2
    have := mul_le_mul_of_nonneg_left c n3
    have n4 := mul_le_mul_of_nonneg_left n1 n2
    set y := 0.5774 * n - 0.746 * n ^ 2 with hy
    have xle : -lG (1 + n) ≤ y := by
      rw [hy]; linarith [show n ^ 3 = n ^ 2 * n by ring]
    have y0 : 0 ≤ y := by rw [hy]; nlinarith only [mul_nonneg n0 (sub_nonneg.2 n1), n0]
    have y1 : y ≤ 0.5774 * n := by rw [hy]; linarith
    refine (exp_le_exp.2 xle).trans ?_
    have eb := exp_bound' y0 (by linarith : y ≤ 1) (n := 3) (by norm_num)
    norm_num [Finset.sum_range_succ, Nat.factorial] at eb
    have s2 := pow_le_pow_left₀ y0 y1 2
    have s3 : y ^ 3 ≤ y ^ 2 * 0.0867 := by
      rw [pow_succ]; exact mul_le_mul_of_nonneg_left (by linarith) (sq_nonneg y)
    nlinarith only [eb, s2, s3, hy, n0, n4, mul_nonneg n0 (sub_nonneg.2 n1)]

lemma ps_inv {b : ℝ} (b1 : b ≤ 0.15) (i : ℕ) : 0 < 2 + (i:ℝ) ∧ 0 < 2 - b + (i:ℝ) ∧
    1 + b / (2 - b + (i:ℝ)) = (1 - b / (2 + (i:ℝ)))⁻¹ := by
  have p : 0 < 2 + (i:ℝ) ∧ 0 < 2 - b + (i:ℝ) := by
    constructor <;> linarith [(Nat.cast_nonneg i : (0:ℝ) ≤ i)]
  refine ⟨p.1, p.2, ?_⟩
  have h1 := p.1.ne'; have h2 := p.2.ne'
  rw [show 1 - b / (2 + (i:ℝ)) = (2 - b + i) / (2 + i) by field_simp; ring, inv_div]; field_simp; ring

/-- the upper bound of `-log Γ(2-b)` with its square term -/
lemma ps_Gb_up {b : ℝ} (b0 : 0 ≤ b) (b1 : b ≤ 0.15) : -lG (2 - b) ≤ 0.423 * b - 0.3 * b ^ 2 := by
  have sh := lG_shift (x := 2 - b) (by linarith) b0 31
  rw [show 2 - b + b = 2 by ring, lG_two, zero_sub] at sh
  obtain ⟨⟨a1, _⟩, _, c⟩ := sum32
  have l := log32
  have bi : ∀ i : ℕ, 0 < 2 + (i:ℝ) ∧ 0 < 2 - b + (i:ℝ) := fun i => ⟨(ps_inv b1 i).1, (ps_inv b1 i).2.1⟩
  have inv := fun i => (ps_inv b1 i).2.2
  have M := lG_mid (p := 1 + ((31:ℕ):ℝ)) (d := 1 - b) (by push_cast; linarith) (by linarith) (by linarith)
  have Q := lG_succ (x := 1 + ((31:ℕ):ℝ)) (by positivity)
  rw [show 1 + ((31:ℕ):ℝ) + 1 = 2 - b + ((31:ℕ):ℝ) + b by ring, show log (1 + ((31:ℕ):ℝ)) = log 32 by norm_num] at Q
  rw [show 1 + ((31:ℕ):ℝ) + (1 - b) / 2 - 1 / 2 = 32 - b / 2 by push_cast; ring,
    show 1 + ((31:ℕ):ℝ) + (1 - b) = 2 - b + ((31:ℕ):ℝ) by ring] at M
  have L := log_sub_le (show (0:ℝ) < 32 by norm_num) (show 0 < 32 - b / 2 by linarith)
  have L' : 32 / (32 - b / 2) ≤ 1 + 0.0157 * b := by
    rw [div_le_iff₀ (by linarith)]; nlinarith only [mul_nonneg b0 (sub_nonneg.2 b1), b0]
  have S : b * ∑ i ∈ Finset.range 31, 1 / (2 + (i:ℝ)) + b ^ 2 / 2 * ∑ i ∈ Finset.range 31, 1 / (2 + (i:ℝ)) ^ 2
      ≤ ∑ i ∈ Finset.range 31, log (1 + b / (2 - b + (i:ℝ))) := by
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun i _ => ?_
    have y0 : 0 ≤ b / (2 + (i:ℝ)) := div_nonneg b0 (bi i).1.le
    have y1 : b / (2 + (i:ℝ)) ≤ 0.075 := by
      rw [div_le_iff₀ (bi i).1]; linarith [(Nat.cast_nonneg i : (0:ℝ) ≤ i)]
    have h := (ps_g_neg y0 y1 (by norm_num)).1
    rw [inv i, log_inv, mul_one_div, show b ^ 2 / 2 * (1 / (2 + (i:ℝ)) ^ 2) = (b / (2 + (i:ℝ))) ^ 2 / 2 by rw [div_pow]; ring]
    unfold ps_g at h
    rw [← sub_eq_add_neg] at h
    linarith [pow_nonneg y0 3]
  have m := mul_le_mul_of_nonneg_left (show log 32 - 0.0157 * b ≤ log (32 - b / 2) by linarith) (show 0 ≤ 1 - b by linarith)
  have t := mul_le_mul_of_nonneg_left a1 b0
  have u := mul_le_mul_of_nonneg_left l.2 b0
  have v := mul_le_mul_of_nonneg_left (show 0.5686 ≤ ∑ i ∈ Finset.range 31, 1 / (2 + (i:ℝ)) ^ 2 by linarith) (sq_nonneg b)
  linear_combination -sh + Q + M + m + S + t + u + (1 / 2) * v + 0.000058 * b0

/-- `-log Γ(2-b)` on `[0, .15]`. -/
theorem ps_Gb {b : ℝ} (b0 : 0 ≤ b) (b1 : b ≤ 0.15) :
    0.42 * b - 0.371 * b ^ 2 ≤ -lG (2 - b) ∧ -lG (2 - b) ≤ 0.423 * b := by
  refine ⟨?_, (ps_Gb_up b0 b1).trans (by linarith [sq_nonneg b])⟩
  have sh := lG_shift (x := 2 - b) (by linarith) b0 31
  rw [show 2 - b + b = 2 by ring, lG_two, zero_sub] at sh
  obtain ⟨⟨_, a2⟩, c, _⟩ := sum32
  have l := log32
  have b2 := sq_nonneg b
  have bi : ∀ i : ℕ, 0 < 2 + (i:ℝ) ∧ 0 < 2 - b + (i:ℝ) := fun i => ⟨(ps_inv b1 i).1, (ps_inv b1 i).2.1⟩
  have inv := fun i => (ps_inv b1 i).2.2
  have M := lG_mid (p := 2 - b + ((31:ℕ):ℝ)) (d := b) (by push_cast; linarith) b0 (by linarith)
  rw [show 2 - b + ((31:ℕ):ℝ) + b / 2 - 1 / 2 = 32.5 - b / 2 by push_cast; ring] at M
  have L := log_sub_le (show (0:ℝ) < 32 by norm_num) (show 0 < 32.5 - b / 2 by linarith)
  have L' : 32 / (32.5 - b / 2) ≤ 32 / 32.425 := div_le_div_of_nonneg_left (by norm_num) (by norm_num) (by linarith)
  have S : ∑ i ∈ Finset.range 31, log (1 + b / (2 - b + (i:ℝ))) ≤ b * ∑ i ∈ Finset.range 31, 1 / (2 + (i:ℝ))
      + 0.53 * b ^ 2 * ∑ i ∈ Finset.range 31, 1 / (2 + (i:ℝ)) ^ 2 := by
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun i _ => ?_
    have y0 : 0 ≤ b / (2 + (i:ℝ)) := div_nonneg b0 (bi i).1.le
    have y1 : b / (2 + (i:ℝ)) ≤ 0.075 := by
      rw [div_le_iff₀ (bi i).1]; linarith [(Nat.cast_nonneg i : (0:ℝ) ≤ i)]
    have h := (ps_g_neg y0 y1 (by norm_num)).2
    rw [inv i, log_inv, mul_one_div, show 0.53 * b ^ 2 * (1 / (2 + (i:ℝ)) ^ 2) = 0.53 * (b / (2 + (i:ℝ))) ^ 2 by rw [div_pow]; ring]
    unfold ps_g at h
    rw [← sub_eq_add_neg] at h
    have h3 := mul_le_mul_of_nonneg_left y1 (sq_nonneg (b / (2 + (i:ℝ))))
    have e : (b / (2 + (i:ℝ))) ^ 3 / (3 * (1 - 0.075)) = (b / (2 + (i:ℝ))) ^ 2 * (b / (2 + (i:ℝ))) * (1 / 2.775) := by
      rw [pow_succ, show (3:ℝ) * (1 - 0.075) = 2.775 by norm_num, mul_one_div]
    rw [e] at h
    linarith [sq_nonneg (b / (2 + (i:ℝ))), mul_le_mul_of_nonneg_right h3 (show (0:ℝ) ≤ 1 / 2.775 by norm_num)]
  have m := mul_le_mul_of_nonneg_left (show 3.478835 ≤ log (32.5 - b / 2) by linarith [show (32:ℝ) / 32.425 ≤ 0.9869 by norm_num]) b0
  have := mul_le_mul_of_nonneg_left a2 b0
  have := mul_le_mul_of_nonneg_left c b2
  linarith

/-! ### `Σ 1/k²`, `Σ 1/k³` -/
lemma ps_z2 : HasSum (fun i : ℕ => 1 / ((i:ℝ) + 1) ^ 2) (π ^ 2 / 6) := by
  simpa using (hasSum_nat_add_iff' 1).2 hasSum_zeta_two
lemma ps_pi2 : 1.6449 ≤ π ^ 2 / 6 ∧ π ^ 2 / 6 ≤ 1.64495 := by
  have a := pow_le_pow_left₀ (by norm_num) pi_gt_d6.le 2
  have b := pow_le_pow_left₀ pi_pos.le pi_lt_d6.le 2
  norm_num at a b
  constructor <;> linarith
lemma ps_z3 : ∃ z : ℝ, HasSum (fun i : ℕ => 1 / ((i:ℝ) + 1) ^ 3) z ∧ z ≤ 1.203 := by
  have s : Summable (fun i : ℕ => 1 / ((i:ℝ) + 1) ^ 3) := by
    simpa using (summable_nat_add_iff 1).2 (Real.summable_one_div_nat_pow.2 (show 1 < 3 by norm_num))
  refine ⟨_, s.hasSum, ?_⟩
  have p : ∀ k : ℕ, (0:ℝ) < k + 5 ∧ (0:ℝ) < k + 6 ∧ (0:ℝ) < k + 7 := fun k => ⟨by positivity, by positivity, by positivity⟩
  have t := tel (u := fun k : ℕ => 1 / ((k:ℝ) + 5) * (1 / ((k:ℝ) + 6)) / 2) (d := fun k : ℕ => 1 / (((k:ℝ) + 5) * (k + 6) * (k + 7)))
    (fun k => by positivity) (fun k => by
      obtain ⟨a, b, c⟩ := p k
      have := a.ne'; have := b.ne'; have := c.ne'
      push_cast
      rw [show (k:ℝ) + 1 + 5 = k + 6 by ring, show (k:ℝ) + 1 + 6 = k + 7 by ring]; field_simp; ring)
    (by simpa using ((inv_lim 5).mul (inv_lim 6)).div_const 2)
  have h := hasSum_le (fun k => ?_) ((hasSum_nat_add_iff' 5).2 s.hasSum) t
  · have v : ∑ i ∈ Finset.range 5, 1 / ((i:ℝ) + 1) ^ 3 + 1 / (((0:ℕ):ℝ) + 5) * (1 / (((0:ℕ):ℝ) + 6)) / 2 ≤ 1.203 := by
      norm_num [Finset.sum_range_succ]
    linarith
  obtain ⟨a, b, c⟩ := p k
  refine one_div_le_one_div_of_le (by positivity) ?_
  push_cast
  nlinarith only [a, b, c]
/-- `S_n ≥ ζ(2) - n ζ(3)` -/
lemma ps_Sl_ge {n : ℝ} (n0 : 0 < n) (n1 : n ≤ 1) : 1.6449 - 1.203 * n ≤ Sl (1 - n) := by
  obtain ⟨z, hz, z1⟩ := ps_z3
  have h := hasSum_le (fun i : ℕ => ?_) (ps_z2.sub (hz.mul_left n)) (Sl_summable (l := 1 - n) (by linarith) (by linarith)).hasSum
  · have := mul_le_mul_of_nonneg_left z1 n0.le
    change _ ≤ Sl (1 - n) at h
    linarith [ps_pi2.1]
  have k1 : (0:ℝ) < (i:ℝ) + 1 := by positivity
  rw [show (i:ℝ) + 2 - (1 - n) = ((i:ℝ) + 1) + n by ring]
  generalize (i:ℝ) + 1 = k at k1 ⊢
  have e2 : 1 / (k * (k + n)) - (1 / k ^ 2 - n * (1 / k ^ 3)) = n ^ 2 / (k ^ 3 * (k + n)) := by field_simp <;> ring
  have : 0 ≤ n ^ 2 / (k ^ 3 * (k + n)) := by positivity
  linarith
end
end Smol1
