import Pos.Pass
import Pos.BothScalar
/-! S15 profile estimates, part a: logarithms, the global ceiling `K`, and ASCENT-LOWER first passage. -/
open MeasureTheory Set Filter Topology Real Bio.smoluchowski_self_similar_uniqueness
namespace Smol1
noncomputable section

/-- the odd series of Part II through degree nine, for `y ≥ 1` -/
lemma si_lg {y : ℝ} (hy : 1 ≤ y) :
    2 * ((y - 1) / (y + 1) + ((y - 1) / (y + 1)) ^ 3 / 3 + ((y - 1) / (y + 1)) ^ 5 / 5 + ((y - 1) / (y + 1)) ^ 7 / 7
      + ((y - 1) / (y + 1)) ^ 9 / 9) ≤ log y ∧
    log y ≤ 2 * ((y - 1) / (y + 1) + ((y - 1) / (y + 1)) ^ 3 / 3 + ((y - 1) / (y + 1)) ^ 5 / 5 + ((y - 1) / (y + 1)) ^ 7 / 7
      + ((y - 1) / (y + 1)) ^ 9 / 9 + ((y - 1) / (y + 1)) ^ 11 / (1 - ((y - 1) / (y + 1)) ^ 2)) := by
  have p : 0 < y + 1 := by linarith
  have x0 : 0 ≤ (y - 1) / (y + 1) := div_nonneg (by linarith) p.le
  have x1 : (y - 1) / (y + 1) < 1 := by rw [div_lt_one p]; linarith
  have e : (1 + (y - 1) / (y + 1)) / (1 - (y - 1) / (y + 1)) = y := by
    rw [div_eq_iff (by linarith)]; field_simp; ring
  have h1 := Real.sum_range_le_log_div x0 x1 5
  have h2 := Real.log_div_le_sum_range_add x0 x1 5
  rw [e] at h1 h2
  simp only [Finset.sum_range_succ, Finset.sum_range_zero] at h1 h2
  norm_num at h1 h2
  constructor <;> linarith

/-- `c ≤ log y` by the series -/
lemma si_llb {y c : ℝ} (hy : 1 ≤ y)
    (h : c ≤ 2 * ((y - 1) / (y + 1) + ((y - 1) / (y + 1)) ^ 3 / 3 + ((y - 1) / (y + 1)) ^ 5 / 5 + ((y - 1) / (y + 1)) ^ 7 / 7
      + ((y - 1) / (y + 1)) ^ 9 / 9)) : c ≤ log y := h.trans (si_lg hy).1
lemma si_lub {y c : ℝ} (hy : 1 ≤ y)
    (h : 2 * ((y - 1) / (y + 1) + ((y - 1) / (y + 1)) ^ 3 / 3 + ((y - 1) / (y + 1)) ^ 5 / 5 + ((y - 1) / (y + 1)) ^ 7 / 7
      + ((y - 1) / (y + 1)) ^ 9 / 9 + ((y - 1) / (y + 1)) ^ 11 / (1 - ((y - 1) / (y + 1)) ^ 2)) ≤ c) : log y ≤ c :=
  (si_lg hy).2.trans h
/-- the same for `0 < y ≤ 1` -/
lemma si_llb' {y c : ℝ} (y0 : 0 < y) (h : log y⁻¹ ≤ -c) : c ≤ log y := by rw [log_inv] at h; linarith
lemma si_lub' {y c : ℝ} (y0 : 0 < y) (h : -c ≤ log y⁻¹) : log y ≤ c := by rw [log_inv] at h; linarith

/-! ### the global ceiling `K` by convexity -/
lemma si_Kt_conv {c0 c1 : ℝ} (c00 : 0 < c0) (c10 : 0 < c1) : ConvexOn ℝ (Ioo 0 1) (Kt c0 c1) := by
  set g : ℝ → ℝ := fun x => x * log x + (1 - x) * log (1 - x) + (-(x * log c0) - (1 - x) * log c1) with hg
  have e : ∀ x ∈ Ioo (0:ℝ) 1, Kt c0 c1 x = exp (g x) := fun x hx => by
    have x0 : 0 < x := hx.1
    have m : 0 < 1 - x := sub_pos.2 hx.2
    rw [Kt, rpow_def_of_pos (div_pos x0 c00), rpow_def_of_pos (div_pos m c10), ← exp_add,
      log_div x0.ne' c00.ne', log_div m.ne' c10.ne']
    simp only [hg]; ring_nf
  have c1' : ConvexOn ℝ (Ioo (0:ℝ) 1) (fun x => x * log x) :=
    Real.convexOn_mul_log.subset (fun x hx => mem_Ici.2 hx.1.le) (convex_Ioo _ _)
  have c2 : ConvexOn ℝ (Ioo (0:ℝ) 1) (fun x => (1 - x) * log (1 - x)) := by
    refine ⟨convex_Ioo _ _, fun x hx y hy s t s0 t0 st => ?_⟩
    have h := Real.convexOn_mul_log.2 (x := 1 - x) (y := 1 - y)
      (mem_Ici.2 (sub_pos.2 hx.2).le) (mem_Ici.2 (sub_pos.2 hy.2).le) s0 t0 st
    simp only [smul_eq_mul] at h ⊢
    have e : s * (1 - x) + t * (1 - y) = 1 - (s * x + t * y) := by linear_combination st
    rwa [e] at h
  have c3 : ConvexOn ℝ (Ioo (0:ℝ) 1) (fun x => -(x * log c0) - (1 - x) * log c1) := by
    refine ⟨convex_Ioo _ _, fun x _ y _ s t _ _ st => le_of_eq ?_⟩
    simp only [smul_eq_mul]
    linear_combination (log c1) * st
  have cv : ConvexOn ℝ (Ioo (0:ℝ) 1) g := (c1'.add c2).add c3
  refine ⟨convex_Ioo _ _, fun x hx y hy s t s0 t0 st => ?_⟩
  have m : s • x + t • y ∈ Ioo (0:ℝ) 1 := convex_Ioo (0:ℝ) 1 hx hy s0 t0 st
  rw [e _ m, e _ hx, e _ hy]
  refine (exp_le_exp.2 (cv.2 hx hy s0 t0 st)).trans ?_
  exact convexOn_exp.2 (mem_univ _) (mem_univ _) s0 t0 st

/-- a convex function lies below its chord -/
lemma si_chord {f : ℝ → ℝ} {S : Set ℝ} (cv : ConvexOn ℝ S f) {x1 x2 x y1 y2 : ℝ} (m1 : x1 ∈ S) (m2 : x2 ∈ S)
    (l : x1 ≤ x) (u : x ≤ x2) (h : x1 < x2) (h1 : f x1 ≤ y1) (h2 : f x2 ≤ y2) :
    f x ≤ ((x2 - x) * y1 + (x - x1) * y2) / (x2 - x1) := by
  have d : 0 < x2 - x1 := sub_pos.2 h
  have s0 : 0 ≤ (x2 - x) / (x2 - x1) := div_nonneg (sub_nonneg.2 u) d.le
  have t0 : 0 ≤ (x - x1) / (x2 - x1) := div_nonneg (sub_nonneg.2 l) d.le
  have st : (x2 - x) / (x2 - x1) + (x - x1) / (x2 - x1) = 1 := by field_simp; ring
  have c := cv.2 m1 m2 s0 t0 st
  have e : (x2 - x) / (x2 - x1) * x1 + (x - x1) / (x2 - x1) * x2 = x := by
    rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, div_eq_iff d.ne']; ring
  simp only [smul_eq_mul] at c
  rw [e] at c
  refine c.trans ?_
  rw [add_div, mul_div_right_comm, mul_div_right_comm]
  exact add_le_add (mul_le_mul_of_nonneg_left h1 s0) (mul_le_mul_of_nonneg_left h2 t0)

/-- `K(n) ≤ .4245 + .18 t` on band A -/
lemma si_KA {a b : ℝ} {φ : ℝ → ℝ} (hb : 0 < b) (hab : b < a) (hs : a + b < 1) (p : Pr a b φ)
    (n0 : 0.10 ≤ 1 - a) (n1 : 1 - a ≤ 0.125) (t : ℝ) :
    Qp a b (dens φ) t ≤ 0.4245 + 0.18 * (0.125 - (1 - a)) := by
  refine (ceil_tan hb hab hs p (c0 := 442/225) (c1 := 19/45) (by norm_num) (by norm_num) (fun v v0 => tan45 v0) t).trans ?_
  have e1 : Kt (442/225) (19/45) 0.875 ≤ 0.4245 := by
    refine Kt_check 7 1 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num)
  have e2 : Kt (442/225) (19/45) 0.9 ≤ 0.429 := by
    refine Kt_check 9 1 10 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num)
  have h := si_chord (si_Kt_conv (c0 := 442/225) (c1 := 19/45) (by norm_num) (by norm_num)) (x := a)
    (x1 := 0.875) (x2 := 0.9) ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩
    (by linarith) (by linarith) (by norm_num) e1 e2
  refine h.trans_eq ?_
  ring
/-- `K(n) ≤ .421 + .14 t` on band B -/
lemma si_KB {a b : ℝ} {φ : ℝ → ℝ} (hb : 0 < b) (hab : b < a) (hs : a + b < 1) (p : Pr a b φ)
    (n0 : 0.125 ≤ 1 - a) (n1 : 1 - a ≤ 0.15) (t : ℝ) :
    Qp a b (dens φ) t ≤ 0.421 + 0.14 * (0.15 - (1 - a)) := by
  refine (ceil_tan hb hab hs p (c0 := 442/225) (c1 := 19/45) (by norm_num) (by norm_num) (fun v v0 => tan45 v0) t).trans ?_
  have e1 : Kt (442/225) (19/45) 0.85 ≤ 0.421 := by
    refine Kt_check 17 3 20 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num)
  have e2 : Kt (442/225) (19/45) 0.875 ≤ 0.4245 := by
    refine Kt_check 7 1 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num)
  have h := si_chord (si_Kt_conv (c0 := 442/225) (c1 := 19/45) (by norm_num) (by norm_num)) (x := a)
    (x1 := 0.85) (x2 := 0.875) ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩
    (by linarith) (by linarith) (by norm_num) e1 e2
  refine h.trans_eq ?_
  ring

/-! ### `Ψ_n(W)` -/
def si_Psi (n W : ℝ) : ℝ := n * log (n / W) + (1 - n) * log ((1 - n) / (1 - W))

/-- `Ψ` is convex in `n` (tangent at `m`) -/
lemma si_Psi_tan {n m W : ℝ} (n0 : 0 < n) (n1 : n < 1) (m0 : 0 < m) (m1 : m < 1) (W0 : 0 < W) (W1 : W < 1) :
    si_Psi m W + (n - m) * (log (m / W) - log ((1 - m) / (1 - W))) ≤ si_Psi n W := by
  have nm : 0 < 1 - n := sub_pos.2 n1
  have mm : 0 < 1 - m := sub_pos.2 m1
  have wm : 0 < 1 - W := sub_pos.2 W1
  have h1 := one_sub_inv_le_log_of_pos (div_pos n0 m0)
  have h2 := one_sub_inv_le_log_of_pos (div_pos nm mm)
  rw [inv_div, log_div n0.ne' m0.ne'] at h1
  rw [inv_div, log_div nm.ne' mm.ne'] at h2
  have k1 := mul_le_mul_of_nonneg_left h1 n0.le
  have k2 := mul_le_mul_of_nonneg_left h2 nm.le
  have z : n * (1 - m / n) + (1 - n) * (1 - (1 - m) / (1 - n)) = 0 := by field_simp; ring
  unfold si_Psi
  rw [log_div n0.ne' W0.ne', log_div nm.ne' wm.ne', log_div m0.ne' W0.ne', log_div mm.ne' wm.ne']
  nlinarith only [k1, k2, z]

/-- `Ψ` increases with `W ≥ n` -/
lemma si_Psi_monoW {n W V : ℝ} (n0 : 0 < n) (n1 : n < 1) (nW : n ≤ W) (WV : W ≤ V) (V1 : V < 1) :
    si_Psi n W ≤ si_Psi n V := by
  have W0 : 0 < W := n0.trans_le nW
  have V0 : 0 < V := W0.trans_le WV
  have wm : 0 < 1 - W := by linarith
  have vm : 0 < 1 - V := by linarith
  have nm : 0 < 1 - n := sub_pos.2 n1
  have h1 := log_le_sub_one_of_pos (div_pos V0 W0)
  have h2 := one_sub_inv_le_log_of_pos (div_pos wm vm)
  rw [log_div V0.ne' W0.ne'] at h1
  rw [inv_div, log_div wm.ne' vm.ne'] at h2
  have k1 := mul_le_mul_of_nonneg_left h1 n0.le
  have k2 := mul_le_mul_of_nonneg_left h2 nm.le
  have z : n * (V / W - 1) ≤ (1 - n) * (1 - (1 - V) / (1 - W)) := by
    have e : (1 - n) * (1 - (1 - V) / (1 - W)) - n * (V / W - 1) = (V - W) * (W - n) / (W * (1 - W)) := by
      field_simp; ring
    have : 0 ≤ (V - W) * (W - n) / (W * (1 - W)) :=
      div_nonneg (mul_nonneg (by linarith) (by linarith)) (mul_pos W0 wm).le
    linarith
  unfold si_Psi
  rw [log_div n0.ne' W0.ne', log_div nm.ne' wm.ne', log_div n0.ne' V0.ne', log_div nm.ne' vm.ne']
  nlinarith only [k1, k2, z]

lemma si_D_eq (n b v : ℝ) : ps_D n b v = (1 - b + 4 * b * n / 3) * si_Psi n (ps_Wf b v) := rfl

/-! ### `W(.40)`, `z` -/
lemma si_log08 : -0.22315 ≤ log (0.8:ℝ) ∧ log (0.8:ℝ) ≤ -0.22314 := by
  have e : log (0.8:ℝ) = -log 1.25 := by rw [← log_inv]; norm_num
  have h1 : (0.22314:ℝ) ≤ log 1.25 := si_llb (by norm_num) (by norm_num)
  have h2 : log (1.25:ℝ) ≤ 0.22315 := si_lub (by norm_num) (by norm_num)
  constructor <;> linarith

lemma si_Wf40 (b : ℝ) : ps_Wf b 0.40 = 0.4 * exp (b / (1 - b) * log 0.8) := by
  unfold ps_Wf
  rw [rpow_def_of_pos (by norm_num)]
  norm_num [mul_comm]

/-- `W(.40) ≥ .4 e^{-.22315 β}` when `b/(1-b) ≤ β` -/
lemma si_Wf_lb {b β c : ℝ} (b0 : 0 ≤ b) (b1 : b < 1) (h : b / (1 - b) ≤ β) (hc : c ≤ 0.4 * (1 - 0.22315 * β)) :
    c ≤ ps_Wf b 0.40 := by
  rw [si_Wf40]
  have e0 : 0 ≤ b / (1 - b) := div_nonneg b0 (by linarith)
  have l := si_log08
  have h1 : -(0.22315 * β) ≤ b / (1 - b) * log 0.8 := by
    have m1 := mul_le_mul_of_nonneg_left l.1 e0
    nlinarith only [m1, h]
  have h2 := add_one_le_exp (-(0.22315 * β))
  have h3 := exp_le_exp.2 h1
  nlinarith only [hc, h2, h3]

lemma si_Wf_ub {b : ℝ} (b0 : 0 ≤ b) (b1 : b < 1) : ps_Wf b 0.40 ≤ 0.4 := by
  rw [si_Wf40]
  have e0 : 0 ≤ b / (1 - b) := div_nonneg b0 (by linarith)
  have h : b / (1 - b) * log 0.8 ≤ 0 := mul_nonpos_of_nonneg_of_nonpos e0 (by linarith [si_log08.2])
  have := exp_le_one_iff.2 h
  linarith

/-- `z = n (2n)^{-b}`: `n ≤ z ≤ .19` and the positivity of the square comparison -/
lemma si_z {n b : ℝ} (n0 : 0.10 ≤ n) (n1 : n ≤ 0.15) (b0 : 0 ≤ b) (b1 : b ≤ 0.13) :
    let z := n * (2 * n) ^ (-b)
    n ≤ z ∧ z ≤ 0.19 ∧ (1 - n / (1 - b) + 2.25 * b) * 0.429 < z ^ (n / (1 - b)) := by
  intro z
  have n2 : 0 < 2 * n := by linarith
  have nn : 0 < n := by linarith
  have h1 : 1 ≤ (2 * n) ^ (-b) := Real.one_le_rpow_of_pos_of_le_one_of_nonpos n2 (by linarith) (by linarith)
  have nz : n ≤ z := le_mul_of_one_le_right nn.le h1
  have z0 : 0 < z := nn.trans_le nz
  have h2 : (2 * n) ^ (-b) ≤ 1.25 := by
    have l : log (5:ℝ) ≤ 1.6095 := by
      have e : (5:ℝ) = 2 * 2 * 1.25 := by norm_num
      rw [e, log_mul (by norm_num) (by norm_num), log_mul (by norm_num) (by norm_num)]
      have h2 := log_two_lt_d9
      have h3 : log (1.25:ℝ) ≤ 0.22315 := si_lub (by norm_num) (by norm_num)
      linarith
    have l2 : -1.6095 ≤ log (2 * n) := by
      have h3 : log (0.2:ℝ) ≤ log (2 * n) := log_le_log (by norm_num) (by linarith)
      have e : log (0.2:ℝ) = -log 5 := by rw [← log_inv]; norm_num
      linarith
    have l3 : log (2 * n) ≤ 0 := log_nonpos n2.le (by linarith)
    rw [rpow_def_of_pos n2]
    have h4 : log (2 * n) * -b ≤ 0.2093 := by nlinarith only [l2, l3, b0, b1]
    refine (exp_le_exp.2 h4).trans ?_
    have h5 : (0.2093:ℝ) ≤ log 1.25 := le_trans (by norm_num) (si_llb (c := 0.22314) (by norm_num) (by norm_num))
    exact (exp_le_exp.2 h5).trans_eq (exp_log (by norm_num))
  have z1 : z ≤ 0.19 := by
    have := mul_le_mul n1 h2 (by positivity) (by norm_num : (0:ℝ) ≤ 0.15)
    exact this.trans (by norm_num)
  refine ⟨nz, z1, ?_⟩
  have m : 0 < 1 - b := by linarith
  have r0 : 0.1 ≤ n / (1 - b) := by rw [le_div_iff₀ m]; linarith
  have r1 : n / (1 - b) ≤ 0.18 := by rw [div_le_iff₀ m]; linarith
  have lz : -2.303 ≤ log z := by
    have h3 : log (0.1:ℝ) ≤ log z := log_le_log (by norm_num) (by linarith)
    have e : log (0.1:ℝ) = -(log 2 + log 5) := by
      rw [← log_mul (by norm_num) (by norm_num), ← log_inv]; norm_num
    have h5 : log (5:ℝ) ≤ 1.6095 := by
      have e : (5:ℝ) = 2 * 2 * 1.25 := by norm_num
      rw [e, log_mul (by norm_num) (by norm_num), log_mul (by norm_num) (by norm_num)]
      have h2 := log_two_lt_d9
      have h3 : log (1.25:ℝ) ≤ 0.22315 := si_lub (by norm_num) (by norm_num)
      linarith
    have := log_two_lt_d9
    linarith
  have lz1 : log z ≤ 0 := log_nonpos z0.le (by linarith)
  have h6 : 1 + log z * (n / (1 - b)) ≤ z ^ (n / (1 - b)) := by
    rw [rpow_def_of_pos z0, add_comm]; exact add_one_le_exp _
  have h7 : -0.415 ≤ log z * (n / (1 - b)) := by
    have := mul_le_mul_of_nonneg_left r1 (show 0 ≤ -log z by linarith)
    nlinarith only [this, lz]
  have h8 : (1 - n / (1 - b) + 2.25 * b) * 0.429 < 0.585 := by nlinarith only [r0, b1]
  linarith

/-! ### ASCENT-LOWER, first passage: the scalars -/
/-- the integrals of the frozen value `.20` -/
lemma si_Ip : let l := log ((0.386:ℝ) / 0.10); let lω := log ((0.20:ℝ) / 0.10)
    let Ip := (0.20 * lω ^ 2 - 2 * (0.20 * (lω - 1) + 0.10)) / l ^ 2
    let I1 := 2 * 0.10 * (exp l * (l - 1) + 1) / l ^ 2 - 0.20
    0 ≤ Ip ∧ Ip ≤ 0.019 ∧ 0.035 ≤ I1 := by
  intro l lω Ip I1
  have e1 : lω = log 2 := by simp only [lω]; norm_num
  have e2 : exp l = 3.86 := by
    simp only [l]; rw [exp_log (by norm_num)]; norm_num
  have e3 : l = log 2 + log 1.93 := by
    simp only [l]; rw [← log_mul (by norm_num) (by norm_num)]; norm_num
  have a := log_two_gt_d9
  have b := log_two_lt_d9
  have c : (0.6575:ℝ) ≤ log 1.93 := si_llb (by norm_num) (by norm_num)
  have d : log (1.93:ℝ) ≤ 0.6577 := si_lub (by norm_num) (by norm_num)
  have l0 : 1.3506 ≤ l := by linarith
  have l1 : l ≤ 1.3509 := by linarith
  have q0 : 0 < l ^ 2 := by positivity
  have q1 : 1.824 ≤ l ^ 2 := by nlinarith only [l0]
  have q2 : l ^ 2 ≤ 1.825 := by nlinarith only [l0, l1]
  have num : 0 ≤ 0.20 * lω ^ 2 - 2 * (0.20 * (lω - 1) + 0.10) ∧ 0.20 * lω ^ 2 - 2 * (0.20 * (lω - 1) + 0.10) ≤ 0.0189 := by
    rw [e1]
    have s1 : 0.48045 ≤ log 2 ^ 2 := by nlinarith only [a]
    have s2 : log 2 ^ 2 ≤ 0.480454 := by nlinarith only [a, b]
    constructor <;> linarith
  refine ⟨div_nonneg num.1 q0.le, ?_, ?_⟩
  · simp only [Ip]; rw [div_le_iff₀ q0]; linarith [num.2]
  · simp only [I1]; rw [e2, le_sub_iff_add_le, le_div_iff₀ q0]; linarith

/-- the error term (3) keeps its sign -/
lemma si_err {K Q h : ℝ} (K0 : 0 ≤ K) (KQ : K ≤ 1.36 * Q) (Q0 : 0 < Q) (h1 : h ≤ 0.39) :
    let l := log ((0.386:ℝ) / 0.10); let lω := log ((0.20:ℝ) / 0.10)
    let Ip := (0.20 * lω ^ 2 - 2 * (0.20 * (lω - 1) + 0.10)) / l ^ 2
    let I1 := 2 * 0.10 * (exp l * (l - 1) + 1) / l ^ 2 - 0.20
    K * Ip ≤ Q * exp (-h) * (Ip + I1) := by
  intro l lω Ip I1
  obtain ⟨i0, i1, i2⟩ := si_Ip
  change 0 ≤ Ip at i0
  change Ip ≤ 0.019 at i1
  change 0.035 ≤ I1 at i2
  have e : exp h ≤ 1.5 := by
    have h5 : (0.39:ℝ) ≤ log 1.5 := si_llb (by norm_num) (by norm_num)
    exact (exp_le_exp.2 (h1.trans h5)).trans_eq (exp_log (by norm_num))
  have e' : 1 / 1.5 ≤ exp (-h) := by
    rw [exp_neg, one_div]; exact inv_anti₀ (exp_pos _) e
  have A : K * Ip ≤ 1.36 * Q * Ip := mul_le_mul_of_nonneg_right KQ i0
  have B : Q * (1 / 1.5) * (Ip + 0.035) ≤ Q * exp (-h) * (Ip + I1) :=
    mul_le_mul (mul_le_mul_of_nonneg_left e' Q0.le) (by linarith) (by linarith)
      (mul_nonneg Q0.le (exp_pos _).le)
  have C : 1.36 * Q * Ip ≤ Q * (1 / 1.5) * (Ip + 0.035) := by
    have : 0 ≤ Q * (0.035 - 1.04 * Ip) := mul_nonneg Q0.le (by linarith)
    nlinarith only [this]
  linarith

/-- `d ≤ Ψ_{.10}(.40) < .227` -/
lemma si_d_ub {n b : ℝ} (n0 : 0.10 ≤ n) (n1 : n ≤ 0.15) (b0 : 0 ≤ b) (b1 : b ≤ 0.13) :
    ps_D n b 0.40 ≤ 0.227 := by
  have W0 : 0.386 ≤ ps_Wf b 0.40 := si_Wf_lb b0 (by linarith) (β := 0.15)
    (by rw [div_le_iff₀ (by linarith)]; linarith) (by norm_num)
  have W1 := si_Wf_ub b0 (show b < 1 by linarith)
  have P1 : si_Psi n (ps_Wf b 0.40) ≤ si_Psi n 0.40 :=
    si_Psi_monoW (by linarith) (by linarith) (by linarith) (by linarith : ps_Wf b 0.40 ≤ 0.40) (by norm_num)
  have P2 : si_Psi n 0.40 ≤ si_Psi 0.10 0.40 := by
    have t := si_Psi_tan (n := 0.10) (m := n) (W := 0.40) (by norm_num) (by norm_num) (by linarith) (by linarith)
      (by norm_num) (by norm_num)
    have s : log (n / 0.40) - log ((1 - n) / (1 - 0.40)) ≤ 0 := by
      have h1 : log (n / 0.40) ≤ 0 := log_nonpos (by linarith [div_nonneg (show 0 ≤ n by linarith) (show (0:ℝ) ≤ 0.40 by norm_num)]) (by rw [div_le_one (by norm_num)]; linarith)
      have h2 : 0 ≤ log ((1 - n) / (1 - 0.40)) := log_nonneg (by rw [le_div_iff₀ (by norm_num)]; linarith)
      linarith
    have : 0 ≤ (0.10 - n) * (log (n / 0.40) - log ((1 - n) / (1 - 0.40))) := mul_nonneg_of_nonpos_of_nonpos (by linarith) s
    linarith
  have P3 : si_Psi 0.10 0.40 ≤ 0.227 := by
    unfold si_Psi
    have h1 : log (0.10 / 0.40 : ℝ) = -(log 2 + log 2) := by
      rw [← log_mul (by norm_num) (by norm_num), ← log_inv]; norm_num
    have h2 : ((1 - 0.10) / (1 - 0.40) : ℝ) = 1.5 := by norm_num
    have h3 : log (1.5:ℝ) ≤ 0.4055 := si_lub (by norm_num) (by norm_num)
    have := log_two_gt_d9
    rw [h1, h2]; linarith
  have P0 : 0 ≤ si_Psi n (ps_Wf b 0.40) := by
    have h := si_Psi_monoW (n := n) (W := n) (V := ps_Wf b 0.40) (by linarith) (by linarith) le_rfl (by linarith) (by linarith)
    have e : si_Psi n n = 0 := by
      unfold si_Psi
      rw [div_self (by linarith), div_self (by linarith : (1 - n) ≠ 0), log_one]; ring
    linarith
  have f : 1 - b + 4 * b * n / 3 ≤ 1 := by nlinarith only [b0, n1]
  rw [si_D_eq]
  refine (mul_le_of_le_one_left P0 f).trans ?_
  linarith

/-- the `x` derivative of `D₀` at `n = N` exceeds `.15` -/
lemma si_D0x {N b B : ℝ} (n0 : 0.10 ≤ N) (n1 : N ≤ 0.15) (b0 : 0 ≤ b) (bB : b ≤ B) (B1 : B ≤ 0.13) :
    (1 - B) * si_Psi N (ps_Wf B 0.40) + 0.15 * (B - b) ≤ (1 - b) * si_Psi N (ps_Wf b 0.40) := by
  set w : ℝ → ℝ := fun x => 0.4 * exp (x / (1 - x) * log 0.8) with hw
  set f : ℝ → ℝ := fun x => (1 - x) * si_Psi N (w x) + 0.15 * x with hf
  have wb : ∀ x ∈ Icc b B, 0.386 ≤ w x ∧ w x ≤ 0.4 := by
    intro x hx
    have x0 : 0 ≤ x := b0.trans hx.1
    have x1 : x ≤ 0.13 := hx.2.trans B1
    have e : w x = ps_Wf x 0.40 := (si_Wf40 x).symm
    rw [e]
    exact ⟨si_Wf_lb x0 (by linarith) (β := 0.15) (by rw [div_le_iff₀ (by linarith)]; linarith) (by norm_num),
      si_Wf_ub x0 (by linarith)⟩
  have dw : ∀ x ∈ Icc b B, HasDerivAt w (w x * (log 0.8 / (1 - x) ^ 2)) x := by
    intro x hx
    have m : 1 - x ≠ 0 := by have := hx.2; exact ne_of_gt (by linarith)
    have d1 : HasDerivAt (fun y : ℝ => y / (1 - y)) (1 / (1 - x) ^ 2) x := by
      have := (hasDerivAt_id x).div ((hasDerivAt_id x).const_sub 1) m
      refine this.congr_deriv ?_
      simp only [id]; ring
    have := ((d1.mul_const (log 0.8)).exp).const_mul 0.4
    refine this.congr_deriv ?_
    simp only [hw]; ring
  have df : ∀ x ∈ Icc b B, HasDerivAt f
      (-si_Psi N (w x) + (w x - N) * (log 0.8 / ((1 - x) * (1 - w x))) + 0.15) x := by
    intro x hx
    have W := wb x hx
    have m : 1 - x ≠ 0 := by have := hx.2; exact ne_of_gt (by linarith)
    have w0 : w x ≠ 0 := ne_of_gt (by linarith [W.1])
    have w1 : 1 - w x ≠ 0 := ne_of_gt (by linarith [W.2])
    have N0 : N ≠ 0 := ne_of_gt (by linarith)
    have N1 : 1 - N ≠ 0 := ne_of_gt (by linarith)
    have d1 : HasDerivAt (fun y => si_Psi N (w y)) ((w x - N) / (w x * (1 - w x)) * (w x * (log 0.8 / (1 - x) ^ 2))) x := by
      have e : (fun y => si_Psi N (w y)) =ᶠ[𝓝 x]
          fun y => N * (log N - log (w y)) + (1 - N) * (log (1 - N) - log (1 - w y)) := by
        have c1 := (dw x hx).continuousAt
        filter_upwards [c1.eventually_ne w0, (c1.const_sub 1).eventually_ne w1] with y h1 h2
        unfold si_Psi
        rw [log_div N0 h1, log_div N1 h2]
      refine HasDerivAt.congr_of_eventuallyEq ?_ e
      have := ((((dw x hx).log w0).const_sub (log N)).const_mul N).add
        (((((dw x hx).const_sub 1).log w1).const_sub (log (1 - N))).const_mul (1 - N))
      refine this.congr_deriv ?_
      field_simp; ring
    have := (((hasDerivAt_id x).const_sub 1).mul d1).add ((hasDerivAt_id x).const_mul 0.15)
    refine this.congr_deriv ?_
    simp only [id]
    field_simp
  have anti : AntitoneOn f (Icc b B) := by
    refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc _ _)
      (fun x hx => (df x hx).continuousAt.continuousWithinAt)
      (fun x hx => (df x (interior_subset hx)).hasDerivWithinAt) (fun x hx => ?_)
    have hx' := interior_subset hx
    have W := wb x hx'
    have x0 : 0 ≤ x := b0.trans hx'.1
    have x1 : x ≤ 0.13 := hx'.2.trans B1
    have P1 : si_Psi N 0.386 ≤ si_Psi N (w x) :=
      si_Psi_monoW (by linarith) (by linarith) (by linarith) W.1 (by linarith [W.2])
    have P2 : 0.13 ≤ si_Psi N 0.386 := by
      have t := si_Psi_tan (n := N) (m := 0.15) (W := 0.386) (by linarith) (by linarith) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num)
      have s : log (0.15 / 0.386 : ℝ) - log ((1 - 0.15) / (1 - 0.386)) ≤ 0 := by
        have h1 : log (0.15 / 0.386 : ℝ) ≤ 0 := log_nonpos (by norm_num) (by norm_num)
        have h2 : 0 ≤ log ((1 - 0.15) / (1 - 0.386) : ℝ) := log_nonneg (by norm_num)
        linarith
      have : 0 ≤ (N - 0.15) * (log (0.15 / 0.386 : ℝ) - log ((1 - 0.15) / (1 - 0.386))) :=
        mul_nonneg_of_nonpos_of_nonpos (by linarith) s
      have v : 0.13 ≤ si_Psi 0.15 0.386 := by
        unfold si_Psi
        have e1 : log (0.15 / 0.386 : ℝ) = -log (193/75) := by rw [← log_inv]; norm_num
        have e2 : ((1 - 0.15) / (1 - 0.386) : ℝ) = 425/307 := by norm_num
        have h1 : log (193/75 : ℝ) ≤ 0.946 := by
          have e : (193/75 : ℝ) = 2 * (193/150) := by norm_num
          rw [e, log_mul (by norm_num) (by norm_num)]
          have h2 := log_two_lt_d9
          have h3 : log (193/150 : ℝ) ≤ 0.2521 := si_lub (by norm_num) (by norm_num)
          linarith
        have h4 : (0.325:ℝ) ≤ log (425/307) := si_llb (by norm_num) (by norm_num)
        rw [e1, e2]; linarith
      linarith
    have m : 0 < (1 - x) * (1 - w x) := mul_pos (by linarith) (by linarith [W.2])
    have q : log 0.8 / ((1 - x) * (1 - w x)) ≤ -0.22314 / 0.62 := by
      rw [div_le_iff₀ m]
      have h1 : (1 - x) * (1 - w x) ≤ 0.62 := by
        have := mul_le_mul (show 1 - x ≤ 1 by linarith) (show 1 - w x ≤ 0.614 by linarith [W.1])
          (by linarith [W.2]) (by norm_num : (0:ℝ) ≤ 1)
        linarith
      have := mul_le_mul_of_nonneg_left h1 (show (0:ℝ) ≤ 0.22314 / 0.62 by norm_num)
      have l := si_log08.2
      have e : (0.22314 / 0.62 : ℝ) * 0.62 = 0.22314 := by norm_num
      have e' : (-0.22314 / 0.62 : ℝ) = -(0.22314 / 0.62) := by ring
      rw [e', neg_mul]; linarith
    have r : (w x - N) * (log 0.8 / ((1 - x) * (1 - w x))) ≤ -0.02 := by
      have h1 := mul_le_mul_of_nonneg_left q (show 0 ≤ w x - N by linarith [W.1])
      have e' : (-0.22314 / 0.62 : ℝ) ≤ -0.1 := by norm_num
      have h2 := mul_le_mul_of_nonneg_left e' (show 0 ≤ w x - N by linarith [W.1])
      nlinarith only [h1, h2, W.1, n1]
    linarith
  have h := anti (left_mem_Icc.2 bB) (right_mem_Icc.2 bB) bB
  simp only [hf] at h
  rw [si_Wf40, si_Wf40]
  simp only [hw] at h
  linarith

/-- `d ≥ d_*` from the value `D₀₀` and the two derivatives -/
lemma si_d_lb {n b N B W0 D00 ct : ℝ} (n0 : 0.10 ≤ n) (nN : n ≤ N) (N1 : N ≤ 0.15) (b0 : 0 ≤ b) (bB : b ≤ B)
    (B1 : B ≤ 0.13) (NW : N ≤ W0) (WB : W0 ≤ ps_Wf B 0.40) (D : D00 ≤ (1 - B) * si_Psi N W0)
    (D0 : 0 ≤ D00) (ct0 : 0 ≤ ct)
    (hct : ∀ W, 0.386 ≤ W → W ≤ 0.4 → ct ≤ (1 - b) * (log ((1 - N) / (1 - W)) - log (N / W))) :
    D00 * (1 + (4 * B * N / (3 * (1 - B)) - 0.20 * (N - n) - 0.265 * (B - b))) + ct * (N - n) + 0.15 * (B - b)
      ≤ ps_D n b 0.40 := by
  have W1 := si_Wf_ub b0 (show b < 1 by linarith)
  have W2 : 0.386 ≤ ps_Wf b 0.40 := si_Wf_lb b0 (by linarith) (β := 0.15)
    (by rw [div_le_iff₀ (by linarith)]; linarith) (by norm_num)
  have WB1 := si_Wf_ub (b := B) (b0.trans bB) (by linarith)
  set W := ps_Wf b 0.40 with hW
  have t := si_Psi_tan (n := n) (m := N) (W := W) (by linarith) (by linarith) (by linarith) (by linarith)
    (by linarith) (by linarith)
  have c := hct W W2 W1
  have m0 : 0 < 1 - b := by linarith
  have e1 : (1 - b) * si_Psi N W + ct * (N - n) ≤ (1 - b) * si_Psi n W := by
    have h1 := mul_le_mul_of_nonneg_left t m0.le
    have h2 := mul_le_mul_of_nonneg_right c (show 0 ≤ N - n by linarith)
    nlinarith only [h1, h2]
  have e2 := si_D0x (N := N) (by linarith) N1 b0 bB B1
  have e3 : (1 - B) * si_Psi N W0 ≤ (1 - B) * si_Psi N (ps_Wf B 0.40) :=
    mul_le_mul_of_nonneg_left (si_Psi_monoW (by linarith) (by linarith) NW WB (by linarith)) (by linarith)
  rw [← hW] at e2
  have e4 : D00 + ct * (N - n) + 0.15 * (B - b) ≤ (1 - b) * si_Psi n W := by linarith
  set κ := 4 * b * n / (3 * (1 - b)) with hκ
  have κ0 : 0 ≤ κ := div_nonneg (by have : 0 ≤ n := by linarith
                                    positivity) (by linarith)
  have eD : ps_D n b 0.40 = (1 + κ) * ((1 - b) * si_Psi n W) := by
    rw [si_D_eq, ← hW, hκ]
    field_simp
  have κ1 : 4 * B * N / (3 * (1 - B)) - 0.20 * (N - n) - 0.265 * (B - b) ≤ κ := by
    have mB : 0 < 1 - B := by linarith
    have h1 : 4 * B * N / (3 * (1 - B)) - 4 * b * n / (3 * (1 - b))
        = 4 * (b * (1 - B) * (N - n) + N * (B - b)) / (3 * (1 - B) * (1 - b)) := by
      field_simp; ring
    have h2 : 4 * (b * (1 - B) * (N - n) + N * (B - b)) / (3 * (1 - B) * (1 - b))
        ≤ 0.20 * (N - n) + 0.265 * (B - b) := by
      rw [div_le_iff₀ (mul_pos (mul_pos three_pos mB) m0)]
      have u : 0.756 ≤ (1 - B) * (1 - b) := by
        have := mul_le_mul (show 0.87 ≤ 1 - B by linarith) (show 0.87 ≤ 1 - b by linarith) (by norm_num) mB.le
        linarith
      have r1 : 4 * b * (1 - B) * (N - n) ≤ 0.6 * ((1 - B) * (1 - b)) * (N - n) := by
        refine mul_le_mul_of_nonneg_right ?_ (by linarith)
        have := mul_le_mul_of_nonneg_left (show 4 * b ≤ 0.6 * (1 - b) by linarith) mB.le
        linarith
      have r2 : 4 * N * (B - b) ≤ 0.795 * ((1 - B) * (1 - b)) * (B - b) :=
        mul_le_mul_of_nonneg_right (by linarith) (by linarith)
      nlinarith only [r1, r2]
    linarith
  rw [eD]
  have i0 : 0 ≤ ct * (N - n) + 0.15 * (B - b) := by
    have := mul_nonneg ct0 (show 0 ≤ N - n by linarith)
    linarith
  have f1 : (1 + κ) * (D00 + ct * (N - n) + 0.15 * (B - b)) ≤ (1 + κ) * ((1 - b) * si_Psi n W) :=
    mul_le_mul_of_nonneg_left e4 (by linarith)
  have f2 := mul_le_mul_of_nonneg_left κ1 D0
  have f3 := mul_nonneg κ0 i0
  nlinarith only [f1, f2, f3]

/-- `A_* ≥` its value at `(N, B)` times `1 + .84 t` -/
lemma si_Astar {n b N B A0 : ℝ} (n0 : 0.10 ≤ n) (nN : n ≤ N) (N1 : N ≤ 0.15) (b0 : 0 ≤ b) (bB : b ≤ B)
    (B1 : B ≤ 0.13)
    (hG : (0.635 * log 0.4 - 0.365 * B * log 2) / (1 - B) + 0.365 * log N + 0.365 ≤ -0.84)
    (hA : log A0 ≤ N / (1 - B) * (0.635 * log 0.4 - 0.365 * B * log 2) + 0.365 * N * log N) (A00 : 0 < A0) :
    A0 * (1 + 0.84 * (N - n)) ≤
      exp (n / (1 - b) * (0.635 * log 0.40 + (1 - 0.635) * log (n * (2 * n) ^ (-b)))) := by
  have nn : 0 < n := by linarith
  have N0 : 0 < N := by linarith
  have m0 : 0 < 1 - b := by linarith
  have mB : 0 < 1 - B := by linarith
  have l2 := log_two_gt_d9
  have l4 : log (0.4:ℝ) ≤ -0.9 := by
    have e : log (0.4:ℝ) = -log 2.5 := by rw [← log_inv]; norm_num
    have : (0.9:ℝ) ≤ log 2.5 := by
      have e : (2.5:ℝ) = 2 * 1.25 := by norm_num
      rw [e, log_mul (by norm_num) (by norm_num)]
      have h : (0.22314:ℝ) ≤ log 1.25 := si_llb (by norm_num) (by norm_num)
      linarith
    linarith
  set G : ℝ → ℝ := fun y => (0.635 * log 0.4 - 0.365 * y * log 2) / (1 - y) with hGd
  have eq : n / (1 - b) * (0.635 * log 0.40 + (1 - 0.635) * log (n * (2 * n) ^ (-b)))
      = n * G b + 0.365 * n * log n := by
    have e4 : (0.40:ℝ) = 0.4 := by norm_num
    rw [log_mul nn.ne' (rpow_pos_of_pos (by linarith) _).ne', log_rpow (by linarith),
      log_mul two_ne_zero nn.ne', e4]
    simp only [hGd]
    field_simp
    ring
  have Gm : G B ≤ G b := by
    have e : G b - G B = (B - b) * (0.365 * log 2 - 0.635 * log 0.4) / ((1 - b) * (1 - B)) := by
      simp only [hGd]; field_simp; ring
    have : 0 ≤ (B - b) * (0.365 * log 2 - 0.635 * log 0.4) / ((1 - b) * (1 - B)) :=
      div_nonneg (mul_nonneg (by linarith) (by linarith)) (mul_pos m0 mB).le
    linarith
  have tan : N * log N + (log N + 1) * (n - N) ≤ n * log n := by
    have h := one_sub_inv_le_log_of_pos (div_pos nn N0)
    rw [inv_div, log_div nn.ne' N0.ne'] at h
    have k := mul_le_mul_of_nonneg_left h nn.le
    have e : n * (1 - N / n) = n - N := by field_simp
    nlinarith only [k, e]
  have main : log A0 + 0.84 * (N - n) ≤ n * G b + 0.365 * n * log n := by
    have h1 := mul_le_mul_of_nonneg_left Gm nn.le
    have h2 := mul_le_mul_of_nonneg_left hG (show 0 ≤ N - n by linarith)
    have h3 : N / (1 - B) * (0.635 * log 0.4 - 0.365 * B * log 2) = N * G B := by
      simp only [hGd]; ring
    rw [h3] at hA
    have h4 : (0.635 * log 0.4 - 0.365 * B * log 2) / (1 - B) = G B := rfl
    rw [h4] at h2
    linear_combination h1 + h2 + hA + 0.365 * tan
  rw [eq]
  refine le_trans ?_ (exp_le_exp.2 main)
  rw [exp_add, exp_log A00]
  exact mul_le_mul_of_nonneg_left (by rw [add_comm]; exact add_one_le_exp _) A00.le

end
end Smol1
