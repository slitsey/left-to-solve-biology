import Piece1.E2Defs

/-! The scalar inequalities of Section 5: Gamma function, `x/(e^x-1)`, and the bracket. -/
open MeasureTheory Set Filter Topology Real Bio.smoluchowski_self_similar_uniqueness
open scoped ENNReal
namespace Smol1
noncomputable section

/-! ### The Gamma function -/

/-- `log Γ` lies above its tangents. -/
lemma lg_tan {d x y : ℝ} (hx : 0 < x) (hy : 0 < y) (hd : HasDerivAt (fun x => log (Gamma x)) d x) :
  log (Gamma x) + d * (y - x) ≤ log (Gamma y) := by
 rcases lt_trichotomy x y with h | rfl | h
 · have := convexOn_log_Gamma.le_slope_of_hasDerivAt (mem_Ioi.2 hx) (mem_Ioi.2 hy) h hd
   rw [slope_def_field, le_div_iff₀ (sub_pos.2 h)] at this
   simp only [Function.comp_apply] at this; linarith
 · simp
 · have := convexOn_log_Gamma.slope_le_of_hasDerivAt (mem_Ioi.2 hy) (mem_Ioi.2 hx) h hd
   rw [slope_def_field, div_le_iff₀ (sub_pos.2 h)] at this
   simp only [Function.comp_apply] at this; linarith

lemma lg_succ {u d : ℝ} (u0 : 0 < u) (hd : HasDerivAt (fun x => log (Gamma x)) d u) :
  log (Gamma (u + 1)) = log u + log (Gamma u) ∧ HasDerivAt (fun x => log (Gamma x)) (u⁻¹ + d) (u + 1) := by
 have r : ∀ x : ℝ, 0 < x → log (Gamma (x + 1)) = log x + log (Gamma x) := fun x h => by
  rw [Gamma_add_one h.ne', log_mul h.ne' (Gamma_pos_of_pos h).ne']
 have h : HasDerivAt (fun x => log (Gamma (x - 1 + 1))) (u⁻¹ + d) (u + 1) :=
  HasDerivAt.comp_sub_const (f := fun x => log (Gamma (x + 1))) (u + 1) 1 (by
   rw [add_sub_cancel_right]
   exact ((hasDerivAt_log u0.ne').add hd).congr_of_eventuallyEq (by filter_upwards [lt_mem_nhds u0] with x hx using r x hx))
 simp only [sub_add_cancel] at h
 exact ⟨r u u0, h⟩

lemma log_cub {x : ℝ} (h : -1 < x) : log (1 + x) ≤ x - x ^ 2 / 2 + x ^ 3 / 3 := by
 have d : ∀ y, -1 < y → HasDerivAt (fun y => y - y ^ 2 / 2 + y ^ 3 / 3 - log (1 + y)) (y ^ 3 / (1 + y)) y := fun y hy => by
  have p : 1 + y ≠ 0 := by linarith
  refine ((((hasDerivAt_id y).sub ((hasDerivAt_pow 2 y).div_const 2)).add ((hasDerivAt_pow 3 y).div_const 3)).sub
   (((hasDerivAt_id y).const_add 1).log p)).congr_deriv ?_
  simp only [id]; field_simp; ring
 have c : ∀ s : Set ℝ, s ⊆ Ioi (-1) → ContinuousOn (fun y => y - y ^ 2 / 2 + y ^ 3 / 3 - log (1 + y)) s :=
  fun s hs y hy => (d y (hs hy)).continuousAt.continuousWithinAt
 rcases le_total 0 x with x0 | x0
 · have := monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici 0) (c _ fun y (hy : 0 ≤ y) => by simp only [mem_Ioi]; linarith)
    (fun y hy => (d y (by have : 0 ≤ y := interior_subset hy; linarith)).hasDerivWithinAt) (fun y hy => by
     have : 0 ≤ y := interior_subset hy; positivity) self_mem_Ici x0 x0
   norm_num at this; linarith
 · have := antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ioc (-1) 0) (c _ fun y hy => hy.1)
    (fun y hy => (d y (interior_subset hy).1).hasDerivWithinAt) (fun y hy => by
     have := interior_subset hy
     exact div_nonpos_of_nonpos_of_nonneg (by linarith [mul_nonpos_of_nonneg_of_nonpos (sq_nonneg y) this.2]) (by linarith [this.1]))
    ⟨h, x0⟩ ⟨by norm_num, le_rfl⟩ x0
   norm_num at this; linarith

/-- Recurrence plus the tangent at `u + N`. -/
lemma lg_rec (N : ℕ) : ∀ u t d : ℝ, 0 < u → 0 < u + t → HasDerivAt (fun x => log (Gamma x)) d u →
  log (Gamma u) + d * t + t ^ 2 * (∑ j ∈ Finset.range N, 1 / (2 * (u + j) ^ 2))
   - t ^ 3 * (∑ j ∈ Finset.range N, 1 / (3 * (u + j) ^ 3)) ≤ log (Gamma (u + t)) := by
 induction N with
 | zero => intro u t d u0 ut hd; simpa using lg_tan u0 ut hd
 | succ N ih =>
  intro u t d u0 ut hd
  obtain ⟨e, h⟩ := lg_succ u0 hd
  have h := ih (u + 1) t _ (by linarith) (by linarith) h
  rw [e, show u + 1 + t = u + t + 1 by ring, Gamma_add_one ut.ne', log_mul ut.ne' (Gamma_pos_of_pos ut).ne'] at h
  have k := log_cub (x := t / u) (by rw [lt_div_iff₀ u0]; linarith)
  rw [show 1 + t / u = (u + t) / u by field_simp, log_div ut.ne' u0.ne'] at k
  rw [Finset.sum_range_succ', Finset.sum_range_succ']
  simp only [Nat.cast_add, Nat.cast_one, Nat.cast_zero, add_zero, add_right_comm u _ (1:ℝ), ← add_assoc]
  have e1 : t ^ 2 * (1 / (2 * u ^ 2)) = (t / u) ^ 2 / 2 := by field_simp
  have e2 : t ^ 3 * (1 / (3 * u ^ 3)) = (t / u) ^ 3 / 3 := by field_simp
  rw [mul_add, mul_add, e1, e2]
  linear_combination h + k + t * (inv_eq_one_div u)

lemma euler_bd : 0.574 < eulerMascheroniConstant ∧ eulerMascheroniConstant < 0.58 := by
 have a := eulerMascheroniSeq_lt_eulerMascheroniConstant 255
 have b := eulerMascheroniConstant_lt_eulerMascheroniSeq' 256
 have h1 : ((153/25 : ℚ) : ℝ) < harmonic 255 := Rat.cast_lt.2 (by unfold harmonic; decide +kernel)
 have h2 : (harmonic 256 : ℝ) < ((49/8 : ℚ) : ℝ) := Rat.cast_lt.2 (by unfold harmonic; decide +kernel)
 have e : log 256 = 8 * log 2 := by rw [show (256:ℝ) = 2 ^ 8 by norm_num, log_pow]; norm_num
 rw [eulerMascheroniSeq] at a
 rw [eulerMascheroniSeq', if_neg (by norm_num)] at b
 push_cast at a b h1 h2
 rw [show (255:ℝ) + 1 = 256 by norm_num] at a
 rw [e] at a b
 have := log_two_gt_d9
 have := log_two_lt_d9
 constructor <;> linarith

lemma lg_one : HasDerivAt (fun x => log (Gamma x)) (-eulerMascheroniConstant) 1 := by
 simpa using hasDerivAt_Gamma_one.log (by rw [Gamma_one]; norm_num)

/-- `log Γ` at `1 + n`. -/
lemma gamma_one {n : ℝ} (h : 0 ≤ n) : -0.58 * n + 0.797 * n ^ 2 - 0.4005 * n ^ 3 ≤ log (Gamma (1 + n)) := by
 have a := lg_rec 20 1 n _ one_pos (by linarith) lg_one
 rw [Gamma_one, log_one] at a
 have b : 0.797 ≤ ∑ j ∈ Finset.range 20, 1 / (2 * (1 + (j:ℝ)) ^ 2) := by norm_num [Finset.sum_range_succ]
 have c : ∑ j ∈ Finset.range 20, 1 / (3 * (1 + (j:ℝ)) ^ 3) ≤ 0.4005 := by norm_num [Finset.sum_range_succ]
 linear_combination a + n ^ 2 * b + n ^ 3 * c + mul_le_mul_of_nonneg_right euler_bd.2.le h

/-- `Γ` near `3/2`; `d` is the derivative of `log Γ`. -/
lemma gamma_mid : ∃ d : ℝ, 0.03 ≤ d ∧ d ≤ 0.04 ∧ ∀ t, -(1 / 2) ≤ t → t ≤ 1 / 2 → 0.8862 * (1 + d * t + 0.24 * t ^ 2) ≤ Gamma (3 / 2 + t) := by
 have d : HasDerivAt (fun x => log (Gamma x)) (2 - eulerMascheroniConstant - 2 * log 2) (3 / 2) := by
  have p : √π ≠ 0 := (sqrt_pos.2 pi_pos).ne'
  have h := (lg_succ one_half_pos (hasDerivAt_Gamma_one_half.log (by rw [Gamma_one_half_eq]; exact p))).2
  rw [show (1:ℝ) / 2 + 1 = 3 / 2 by norm_num] at h
  refine h.congr_deriv ?_
  rw [Gamma_one_half_eq]; field_simp; ring
 have := euler_bd
 have := log_two_gt_d9
 have := log_two_lt_d9
 have d0 : 0.03 ≤ 2 - eulerMascheroniConstant - 2 * log 2 := by linarith
 have d1 : 2 - eulerMascheroniConstant - 2 * log 2 ≤ 0.04 := by linarith
 generalize 2 - eulerMascheroniConstant - 2 * log 2 = d' at d d0 d1
 refine ⟨d', d0, d1, fun t h1 h2 => ?_⟩
 have a := lg_rec 2 (3 / 2) t _ (by norm_num) (by linarith) d
 have G0 : Gamma (3 / 2) = √π / 2 := by
  rw [show (3:ℝ) / 2 = 1 / 2 + 1 by norm_num, Gamma_add_one (by norm_num), Gamma_one_half_eq]; ring
 have s : 1.7724 < √π := by rw [lt_sqrt (by norm_num)]; linarith [pi_gt_d4]
 have G := Gamma_pos_of_pos (show 0 < 3 / 2 + t by linarith)
 rw [G0] at a
 norm_num [Finset.sum_range_succ] at a
 have t3 := mul_nonneg (sq_nonneg t) (sub_nonneg.2 h2)
 have t2 := sq_nonneg t
 have b := exp_le_exp.2 (show log (√π / 2) + (d' * t + 0.24 * t ^ 2) ≤ log (Gamma (3 / 2 + t)) by linarith)
 rw [exp_add, exp_log (by positivity), exp_log G] at b
 refine (mul_le_mul (by linarith) (by linarith [add_one_le_exp (d' * t + 0.24 * t ^ 2)]) ?_ (by positivity)).trans b
 linarith [mul_nonneg (sub_nonneg.2 d0) (show 0 ≤ t + 1 / 2 by linarith)]

theorem gamma_low {u : ℝ} (h1 : 1 ≤ u) (h2 : u ≤ 2) : 221/250 ≤ Gamma u := by
 obtain ⟨d, d0, d1, a⟩ := gamma_mid
 have a := a (u - 3 / 2) (by linarith) (by linarith)
 rw [add_sub_cancel] at a
 linarith [sq_nonneg (u - 3 / 2 + 25 / 12 * d), mul_nonneg (sub_nonneg.2 d0) (sub_nonneg.2 d1)]

lemma gamma_cub {n : ℝ} (n0 : 0 ≤ n) (n1 : n ≤ 0.3) : 1 - 0.58 * n + 0.93 * n ^ 2 - 0.7 * n ^ 3 ≤ Gamma (1 + n) := by
 have G := exp_le_exp.2 (gamma_one n0)
 rw [exp_log (Gamma_pos_of_pos (by linarith))] at G
 refine le_trans ?_ G
 obtain ⟨w, hw⟩ : ∃ w, w = 0.58 - 0.797 * n + 0.4005 * n ^ 2 := ⟨_, rfl⟩
 rw [show -0.58 * n + 0.797 * n ^ 2 - 0.4005 * n ^ 3 = -(n * w) by rw [hw]; ring]
 have w0 : 0 ≤ w := by rw [hw]; nlinarith
 have w1 : n * w ≤ 0.12 := by rw [hw]; nlinarith [mul_nonneg n0 (sub_nonneg.2 n1), pow_nonneg n0 3]
 have z0 := mul_nonneg n0 w0
 have b := (abs_le.1 (exp_bound (x := -(n * w)) (by rw [abs_neg, abs_of_nonneg z0]; linarith) (n := 3) (by norm_num))).1
 rw [abs_neg, abs_of_nonneg z0] at b
 norm_num [Finset.sum_range_succ, Nat.factorial] at b
 have c := mul_le_mul_of_nonneg_left w1 (sq_nonneg (n * w))
 have d := mul_nonneg (sq_nonneg n) (show 0 ≤ 0.47 * (w - 0.25) - (0.133 - 0.2995 * n) by rw [hw]; nlinarith [sq_nonneg (n - 0.2)])
 have e := mul_nonneg (sq_nonneg n) (sq_nonneg (w - 0.5))
 have f : 1 - 0.58 * n + 0.93 * n ^ 2 - 0.7 * n ^ 3 = 1 - n * w + n ^ 2 * (0.133 - 0.2995 * n) := by rw [hw]; ring
 rw [f]; linarith [sq_nonneg (n * w)]

lemma gamma_lin {n : ℝ} (n0 : 0 ≤ n) (n1 : n ≤ 1) : 1 - 0.58 * n ≤ Gamma (1 + n) := by
 have := log_le_sub_one_of_pos (Gamma_pos_of_pos (show 0 < 1 + n by linarith))
 have := mul_le_mul_of_nonneg_left n1 (sq_nonneg n)
 linarith [gamma_one n0, sq_nonneg n]

/-! ### `D(x) = 1 - x/(e^x-1)` -/

def coD (X : ℝ) : ℝ := 1 - X / (exp X - 1)

lemma coD_bd {X : ℝ} (hX : 0 < X) : 0 ≤ coD X ∧ coD X ≤ 1 ∧ coD X = (exp X - 1 - X) / (exp X - 1) ∧ 0 < exp X - 1 := by
 have h : 0 < exp X - 1 := sub_pos.2 (one_lt_exp_iff.2 hX)
 have e : coD X = (exp X - 1 - X) / (exp X - 1) := by unfold coD; rw [sub_div, div_self h.ne']
 exact ⟨e ▸ div_nonneg (by linarith [add_one_le_exp X]) h.le, sub_le_self _ (div_nonneg hX.le h.le), e, h⟩

/-- `x/D(x) ≥ 2 + x/3 + x^2/18` for `x < 6`. -/
lemma co_quad {x : ℝ} (x0 : 0 ≤ x) (x6 : x < 6) : (2 + x / 3 + x ^ 2 / 18) * (exp x - 1 - x) ≤ x * (exp x - 1) := by
 have P0 : ∀ y : ℝ, 0 ≤ y → 0 < 36 + 24 * y + 7 * y ^ 2 + y ^ 3 := fun y y0 => by positivity
 have d : ∀ y ∈ Ico (0:ℝ) 6, HasDerivAt (fun y => log (36 + 24 * y + 7 * y ^ 2 + y ^ 3) - 2 * log (6 - y) - y)
   (y ^ 4 / ((36 + 24 * y + 7 * y ^ 2 + y ^ 3) * (6 - y))) y := fun y hy => by
  have p := (P0 y hy.1).ne'
  have q : 6 - y ≠ 0 := by linarith [hy.2]
  refine ((((((((hasDerivAt_id y).const_mul 24).const_add 36).add ((hasDerivAt_pow 2 y).const_mul 7)).add
   (hasDerivAt_pow 3 y)).log p).sub ((((hasDerivAt_id y).const_sub 6).log q).const_mul 2)).sub (hasDerivAt_id y)).congr_deriv ?_
  simp only [id_eq, Pi.add_apply]; push_cast; field_simp; ring
 have h := monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ico 0 6) (fun y hy => (d y hy).continuousAt.continuousWithinAt)
  (fun y hy => (d y (interior_subset hy)).hasDerivWithinAt) (fun y hy => by
   have h := interior_subset hy
   exact div_nonneg (pow_nonneg h.1 4) (mul_nonneg (P0 y h.1).le (sub_nonneg.2 h.2.le)))
  (left_mem_Ico.2 (by norm_num)) ⟨x0, x6⟩ x0
 have l : log 36 = 2 * log 6 := by rw [show (36:ℝ) = 6 ^ 2 by norm_num, log_pow]; norm_num
 norm_num [l] at h
 have e := exp_le_exp.2 (show x + (log (6 - x) + log (6 - x)) ≤ log (36 + 24 * x + 7 * x ^ 2 + x ^ 3) by linarith)
 rw [exp_log (P0 x x0), exp_add, exp_add, exp_log (sub_pos.2 x6)] at e
 linarith

/-- The tangent `C_t + L_t x` is below `x/D(x)`. -/
lemma co_env {X t : ℝ} (X0 : 0 < X) (t0 : 0 ≤ t) (t6 : t ≤ 6) : (2 - t ^ 2 / 18 + (1 / 3 + t / 9) * X) * coD X ≤ X := by
 obtain ⟨-, D1, e, e0⟩ := coD_bd X0
 rcases le_or_gt 6 X with h | h
 · have := mul_nonneg (sub_nonneg.2 t6) (sub_nonneg.2 h)
   have := mul_nonneg t0 (sub_nonneg.2 t6)
   have := mul_nonneg t0 X0.le
   refine (mul_le_of_le_one_right (by linarith) D1).trans ?_
   linarith [sq_nonneg (t - 6)]
 · rw [e, mul_div_assoc', div_le_iff₀ e0]
   exact (mul_le_mul_of_nonneg_right (by linarith [sq_nonneg (X - t)]) (by linarith [add_one_le_exp X])).trans (co_quad X0.le h)

theorem sqrt_bound {X : ℝ} (hX : 0 < X) : 1 - X / (exp X - 1) ≤ √X / 2 := by
 have h := co_env hX (t := 3) (by norm_num) (by norm_num)
 have s := sqrt_pos.2 hX
 have e := sq_sqrt hX.le
 have := mul_le_mul_of_nonneg_right (show 2 * √X ≤ 2 - 3 ^ 2 / 18 + (1 / 3 + 3 / 9) * X by linarith [sq_nonneg (√X - 3 / 2)]) (coD_bd hX).1
 change coD X ≤ _
 nlinarith

/-! ### `D_*` and `F_a` -/

lemma Dst_low {α β r : ℝ} (hb : -1 < β) (h0 : β ≤ 0) (hr : r = (α - β) / 2) (r0 : 0 < r) (r1 : r < 1) :
  (1 + β) * r + -β * (r ^ 2 / (2 * (1 + r)) + 1 / 2 * min (1 - r) (r ^ 2 / (1 - r))) ≤ Dst α β := by
 have b0 : 0 ≤ -β := by linarith
 have a := div_le_div_of_nonneg_left (mul_nonneg b0 (sq_nonneg r)) (mul_pos (show 0 < 1 - β by linarith) (show 0 < 1 + r by linarith))
  (mul_le_mul_of_nonneg_right (show 1 - β ≤ 2 by linarith) (by linarith))
 have b := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (show 1 / 2 ≤ 1 + β / 2 by linarith) b0)
  (le_min (sub_nonneg.2 r1.le) (div_nonneg (sq_nonneg r) (sub_nonneg.2 r1.le)))
 unfold Dst
 rw [← hr]
 linear_combination a + b

theorem Dst_pos {α β : ℝ} (hb : -1 < β) (h0 : β ≤ 0) (h1 : α < 1) (h3 : 1 / 2 < α - β) : 0 < Dst α β := by
 obtain ⟨r, hr⟩ : ∃ r, r = (α - β) / 2 := ⟨_, rfl⟩
 have r0 : 0 < r := by linarith
 have r1 : 0 < 1 - r := by linarith
 have b0 : 0 ≤ -β := by linarith
 have := mul_pos (show 0 < 1 + β by linarith) r0
 have := le_min r1.le (div_nonneg (sq_nonneg r) r1.le)
 exact lt_of_lt_of_le (by positivity) (Dst_low hb h0 hr r0 (by linarith))

/-- Case `α - β < 1`. -/
lemma Dst_one {α β : ℝ} (hb : -1 < β) (h0 : β ≤ 0) (h1 : α < 1) (h3 : 1 / 2 < α - β) (h4 : α - β < 1) :
  (19 / 30 + 11 * α / 15) * (1 + 0.9 * (α - β - 1 / 2)) ≤ 4 * Dst α β := by
 obtain ⟨r, hr⟩ : ∃ r, r = (α - β) / 2 := ⟨_, rfl⟩
 have low := Dst_low hb h0 hr (by linarith) (by linarith)
 rw [min_eq_right (by rw [div_le_iff₀ (by linarith)]; nlinarith)] at low
 have c : -β * (16 / 15 * r ^ 2) ≤ -β * (r ^ 2 / (2 * (1 + r)) + 1 / 2 * (r ^ 2 / (1 - r))) := by
  have p : 0 < 1 - r ^ 2 := by nlinarith
  rw [show r ^ 2 / (2 * (1 + r)) + 1 / 2 * (r ^ 2 / (1 - r)) = r ^ 2 / (1 - r ^ 2) by
   have : 1 + r ≠ 0 := by linarith
   have : 1 - r ≠ 0 := by linarith
   have := p.ne'
   field_simp; ring]
  refine mul_le_mul_of_nonneg_left ?_ (by linarith)
  rw [le_div_iff₀ p]; nlinarith [mul_nonneg (sq_nonneg r) (show 0 ≤ r ^ 2 - 1 / 16 by nlinarith)]
 have d : (19 / 30 + 11 * α / 15) * (1 + 0.9 * (α - β - 1 / 2)) ≤ 4 * ((1 + β) * r + -β * (16 / 15 * r ^ 2)) := by
  obtain ⟨x, hx⟩ : ∃ x, x = α - β - 1 / 2 := ⟨_, rfl⟩
  have x0 : 0 ≤ x := by linarith
  have x1 : 0 ≤ 1 / 2 - x := by linarith
  have b0 : 0 ≤ -β := by linarith
  have b1 : 0 ≤ 1 + β := by linarith
  have a1 : 0 ≤ 1 / 2 - x - β := by linarith
  rw [hr, show α = x + 1 / 2 + β by linarith, show x + 1 / 2 + β - β = x + 1 / 2 by ring]
  nlinarith [mul_nonneg x0 x1, mul_nonneg x0 b0, mul_nonneg x0 b1, mul_nonneg (mul_nonneg x0 x1) b0, mul_nonneg (mul_nonneg x0 x0) b0,
   mul_nonneg (mul_nonneg x0 x1) b1, mul_nonneg x0 a1, mul_nonneg x1 a1]
 linarith

lemma R0_le {α β J : ℝ} (hb : -1 < β) (h0 : β ≤ 0) (ha : 0 ≤ α) (h1 : α < 1) (h3 : 1 / 2 < α - β)
  (j1 : 1.7725 ≤ J * (19 / 30 + 11 * α / 15)) (j2 : 3 / 5 * (3 + α) ≤ J) (j3 : (1 - 8 / 5 * (1 - α)) * (3 + α) ≤ J) :
  0 < J ∧ R0 α β ≤ J * Dst α β := by
 have J0 : 0 < J := by linarith
 refine ⟨J0, ?_⟩
 unfold R0
 split_ifs with c
 · have G := gamma_lin (n := α - β - 1 / 2) (by linarith) (by linarith)
   rw [show 1 + (α - β - 1 / 2) = α - β + 1 / 2 by ring] at G
   have D := Dst_one hb h0 h1 h3 c
   obtain ⟨x, hx⟩ : ∃ x, x = α - β - 1 / 2 := ⟨_, rfl⟩
   rw [← hx] at G D
   have x0 : 0 ≤ x := by linarith
   have x1 : 0 ≤ 1 / 2 - x := by linarith
   have p := mul_le_mul D G (by linarith) (by linarith [Dst_pos hb h0 h1 h3])
   have q := mul_le_mul_of_nonneg_left (show 1 ≤ (1 + 0.9 * x) * (1 - 0.58 * x) by linarith [mul_nonneg x0 x1]) (show 0 ≤ J * (19 / 30 + 11 * α / 15) by linarith)
   have s : √π ≤ 1.7725 := by rw [sqrt_le_left (by norm_num)]; linarith [pi_lt_d4]
   rw [div_le_iff₀ (by linarith)]
   linarith [mul_le_mul_of_nonneg_left p J0.le]
 · have a3 : 0 < 3 + α := by linarith
   have D : 1 ≤ (3 + α) * Dst α β := by
    obtain ⟨r, hr⟩ : ∃ r, r = (α - β) / 2 := ⟨_, rfl⟩
    have r1 : 0 < 1 + r := by linarith
    have w := Dst_low hb h0 hr (by linarith) (by linarith)
    rw [min_eq_left (by rw [le_div_iff₀ (by linarith)]; nlinarith),
     show r ^ 2 / (2 * (1 + r)) + 1 / 2 * (1 - r) = 1 / (2 * (1 + r)) by field_simp; ring] at w
    have i : 1 ≤ (3 + α) * (1 / (2 * (1 + r))) := by rw [mul_one_div, one_le_div (by linarith)]; linarith
    have := mul_le_mul_of_nonneg_left i (show 0 ≤ -β by linarith)
    have := mul_le_mul_of_nonneg_left (show 1 ≤ (3 + α) * r by nlinarith) (show 0 ≤ 1 + β by linarith)
    linarith [mul_le_mul_of_nonneg_left w a3.le]
   have m : max (3 / 5) (1 - 8 / 5 * (1 - α)) * (3 + α) ≤ J := by rw [max_mul_of_nonneg _ _ a3.le]; exact max_le j2 j3
   have m0 : 0 ≤ max (3 / 5) (1 - 8 / 5 * (1 - α)) := le_max_of_le_left (by norm_num)
   linarith [mul_le_mul_of_nonneg_left D m0, mul_le_mul_of_nonneg_right m (Dst_pos hb h0 h1 h3).le]

theorem scalar_neg {α β : ℝ} (hb : -1 < β) (ha : α < 0) (h3 : 1 / 2 < α - β) :
    137/250 * (1 - α ^ 2) ^ 2 < 4 * Gamma (2 - α) * Dst α β := by
 have D := Dst_one hb (by linarith) (by linarith) h3 (by linarith)
 have G := lg_tan two_pos (show 0 < 2 - α by linarith) (by simpa [one_add_one_eq_two] using (lg_succ one_pos lg_one).2)
 rw [Gamma_two, log_one] at G
 have := log_le_sub_one_of_pos (Gamma_pos_of_pos (show 0 < 2 - α by linarith))
 obtain ⟨δ, rfl⟩ : ∃ δ, α = -δ := ⟨-α, by ring⟩
 have δ0 : 0 < δ := by linarith
 have δ1 : δ < 1 / 2 := by linarith
 have G : 1 + 0.42 * δ ≤ Gamma (2 - -δ) := by nlinarith [euler_bd.2]
 have p : 137/250 * (1 - (-δ) ^ 2) ^ 2 < (1 + 0.42 * δ) * (19 / 30 + 11 * -δ / 15) := by
  have := mul_le_mul_of_nonneg_left (show δ ^ 2 ≤ 1 / 4 by nlinarith) (sq_nonneg δ)
  nlinarith [sq_nonneg (δ - 0.36)]
 have q := le_mul_of_one_le_right (show 0 ≤ 19 / 30 + 11 * -δ / 15 by linarith) (show 1 ≤ 1 + 0.9 * (-δ - β - 1 / 2) by linarith)
 linarith [mul_le_mul G (q.trans D) (by linarith) (by linarith)]

theorem Fa_nonneg {α : ℝ} (h0 : 0 ≤ α) : 0 ≤ Fa α := mul_nonneg h0 (by nlinarith)

/-- `B` of Section 5. -/
def coB (α β : ℝ) : ℝ := K1 α + (1 - α ^ 2) ^ 2 * Rp α β / (4 * Gamma (2 - α) * Dst α β)

/-! ### The knot table for `1/Z_a` -/

/-- A knot `u = m/k`: `J D(X) ≤ X^u`, from the tangent at `t`. -/
def Kn (J u : ℝ) : Prop := ∀ X, 0 < X → J * coD X ≤ X ^ u

lemma knot {J u : ℝ} (t : ℝ) (m k : ℕ) (h : 0 ≤ t ∧ t ≤ 6 ∧ 0 ≤ J ∧ m ≤ k ∧ k ≠ 0 ∧ u * k = m ∧ 0 < u ∧ 0 < 1 - u ∧ 0 < 2 - t ^ 2 / 18 ∧
  J ^ k * u ^ m * (1 - u) ^ (k - m) ≤ (2 - t ^ 2 / 18) ^ m * (1 / 3 + t / 9) ^ (k - m)) : Kn J u := fun X X0 => by
 obtain ⟨t0, t6, J0, mk, hk, hu, u0, v0, C0, h⟩ := h
 have env := co_env X0 t0 t6
 have L0 : 0 < 1 / 3 + t / 9 := by linarith
 generalize 2 - t ^ 2 / 18 = C at C0 h env
 generalize 1 / 3 + t / 9 = L at L0 h env
 have cu := (div_pos C0 u0).le
 have lv := (div_pos L0 v0).le
 have am := geom_mean_le_arith_mean2_weighted u0.le v0.le cu (div_pos (mul_pos L0 X0) v0).le (by ring)
 rw [mul_div_cancel₀ _ u0.ne', mul_div_cancel₀ _ v0.ne', mul_div_right_comm, mul_rpow lv X0.le, ← mul_assoc] at am
 have JP : J ≤ (C / u) ^ u * (L / (1 - u)) ^ (1 - u) := by
  refine (pow_le_pow_iff_left₀ J0 (by positivity) hk).1 ?_
  rw [mul_pow, ← rpow_mul_natCast cu, ← rpow_mul_natCast lv, hu, show (1 - u) * (k:ℝ) = ((k - m : ℕ) : ℝ) by
   rw [Nat.cast_sub mk, ← hu]; ring, rpow_natCast, rpow_natCast, div_pow, div_pow, div_mul_div_comm, le_div_iff₀ (by positivity), ← mul_assoc]
  exact h
 have Xv : 0 < X ^ (1 - u) := rpow_pos_of_pos X0 _
 refine le_of_mul_le_mul_right ?_ Xv
 rw [← rpow_add X0, add_sub_cancel, rpow_one, mul_right_comm]
 exact (mul_le_mul_of_nonneg_right ((mul_le_mul_of_nonneg_right JP Xv.le).trans am) (coD_bd X0).1).trans env

/-- The numerator of `g/Z - B - E` between two knots. -/
def coP (g J E u v Ju Jv a : ℝ) : ℝ :=
  (v - u) * Ju * Jv * (4 * g * (3 - a)) * g - ((v - a) * Jv + (a - u) * Ju) *
    (4 * g * (2 * (3 - a) - (1 - a) ^ 2 * (6 + 2 * a)) + (1 - a ^ 2) ^ 2 * (1 + 2 / 25 * (1 - a) ^ 2) * J * (3 - a) + 4 * g * (3 - a) * E)

/-- `P` follows from the signs of the Bernstein products of degree 10. -/
def Brn (x y : ℝ) (P : Prop) : Prop := 0 ≤ y ^ 10 → 0 ≤ x * y ^ 9 → 0 ≤ x ^ 2 * y ^ 8 → 0 ≤ x ^ 3 * y ^ 7 →
 0 ≤ x ^ 4 * y ^ 6 → 0 ≤ x ^ 5 * y ^ 5 → 0 ≤ x ^ 6 * y ^ 4 → 0 ≤ x ^ 7 * y ^ 3 → 0 ≤ x ^ 8 * y ^ 2 → 0 ≤ x ^ 9 * y → 0 ≤ x ^ 10 → P

lemma bern {a b x : ℝ} {P : Prop} (hx : a ≤ x) (hy : x ≤ b) (h : Brn (x - a) (b - x) P) : P := by
 have := sub_nonneg.2 hx
 have := sub_nonneg.2 hy
 apply h <;> positivity

/-- Interpolation between two knots, and the polynomial check, give `B + E < G/Z`. -/
lemma row {u v Ju Jv α β g J E : ℝ} (h : 0 < Ju ∧ 0 < Jv ∧ u < v) (hu : Kn Ju u) (hv : Kn Jv v) (ha : u ≤ α) (hb : α ≤ v) (g0 : 0 < g) (gG : g ≤ Gamma (2 - α)) (α1 : α < 1)
  (D : 0 < Dst α β) (R : 0 < J ∧ R0 α β ≤ J * Dst α β) (p : Brn (α - u) (v - α) (0 < coP g J E u v Ju Jv α)) :
  ∃ Z : ℝ, 0 < Z ∧ (∀ X, 0 < X → coD X ≤ Z * X ^ α) ∧ coB α β + E < Gamma (2 - α) / Z := by
 have p := bern ha hb p
 obtain ⟨Ju0, Jv0, uv⟩ := h
 have vu := sub_pos.2 uv
 have a := inv_pos.2 Ju0
 have b := inv_pos.2 Jv0
 obtain ⟨l, hl⟩ : ∃ l, l = (α - u) / (v - u) := ⟨_, rfl⟩
 have l0 : 0 ≤ l := by rw [hl]; exact div_nonneg (by linarith) vu.le
 have l1 : 0 ≤ 1 - l := by rw [hl, sub_nonneg, div_le_one vu]; linarith
 obtain ⟨Z, hZ⟩ : ∃ Z, Z = (1 - l) * Ju⁻¹ + l * Jv⁻¹ := ⟨_, rfl⟩
 have Z0 : 0 < Z := by
  rcases l0.lt_or_eq with h | h
  · rw [hZ]; positivity
  · rw [hZ, ← h]; simpa using a
 refine ⟨Z, Z0, fun X X0 => ?_, ?_⟩
 · have D0 := (coD_bd X0).1
   have xu := rpow_nonneg X0.le u
   have h := mul_le_mul (rpow_le_rpow D0 ((le_inv_mul_iff₀ Ju0).2 (hu X X0)) l1) (rpow_le_rpow D0 ((le_inv_mul_iff₀ Jv0).2 (hv X X0)) l0)
    (rpow_nonneg D0 _) (by positivity)
   rw [← rpow_add' D0 (by norm_num), sub_add_cancel, rpow_one, mul_rpow a.le xu, mul_rpow b.le (rpow_nonneg X0.le _), mul_mul_mul_comm,
    ← rpow_mul X0.le, ← rpow_mul X0.le, ← rpow_add X0, show u * (1 - l) + v * l = α by rw [hl]; field_simp; ring] at h
   rw [hZ]
   exact h.trans (mul_le_mul_of_nonneg_right (geom_mean_le_arith_mean2_weighted l1 l0 a.le b.le (by ring)) (rpow_nonneg X0.le _))
 · obtain ⟨N, hN⟩ : ∃ N, N = (1 - α ^ 2) ^ 2 * (1 + 2 / 25 * (1 - α) ^ 2) := ⟨_, rfl⟩
   have N0 : 0 ≤ N := by rw [hN]; positivity
   have d : 0 < 3 - α := by linarith
   have m : coB α β ≤ K1 α + N * J / (4 * g) := by
    unfold coB Rp
    refine add_le_add le_rfl ?_
    rw [← mul_assoc, ← hN, div_le_div_iff₀ (mul_pos (by linarith) D) (by linarith)]
    linarith [mul_le_mul_of_nonneg_left (mul_le_mul R.2 gG g0.le (mul_pos R.1 D).le) N0]
   have key : (K1 α + N * J / (4 * g) + E) * Z < g := by
    have e : g - (K1 α + N * J / (4 * g) + E) * Z = coP g J E u v Ju Jv α / ((v - u) * Ju * Jv * (4 * g * (3 - α))) := by
     rw [hZ, hl, hN]
     unfold coP K1
     field_simp
     ring
    have := div_pos p (show 0 < (v - u) * Ju * Jv * (4 * g * (3 - α)) by positivity)
    linarith
   rw [lt_div_iff₀ Z0]
   exact (mul_le_mul_of_nonneg_right (by linarith) Z0.le).trans_lt (key.trans_le gG)

/-- (17). -/
lemma rows {α β : ℝ} (hb : -1 < β) (h0 : β ≤ 0) (ha : 0 ≤ α) (h1 : α ≤ 0.9) (h3 : 1 / 2 < α - β) :
  ∃ Z : ℝ, 0 < Z ∧ (∀ X, 0 < X → coD X ≤ Z * X ^ α) ∧ coB α β + (if α ≤ 0.8 then Fa α / 3 else 0.2175) < Gamma (2 - α) / Z := by
 have a1 : α < 1 := by linarith
 have D := Dst_pos hb h0 a1 h3
 have R := fun J => R0_le (J := J) hb h0 ha a1 h3
 have g1 := gamma_low (u := 2 - α) (by linarith) (by linarith)
 have g2 : α ≤ 0.4 → 0.8862 * (1 + 0.03 * (1 / 2 - α) + 0.24 * (1 / 2 - α) ^ 2) ≤ Gamma (2 - α) := fun h => by
  obtain ⟨d, d0, d1, a⟩ := gamma_mid
  have a := a (1 / 2 - α) (by linarith) (by linarith)
  rw [show 3 / 2 + (1 / 2 - α) = 2 - α by ring] at a
  nlinarith
 have g3 : 0.7 ≤ α → 1 - 0.58 * (1 - α) + 0.93 * (1 - α) ^ 2 - 0.7 * (1 - α) ^ 3 ≤ Gamma (2 - α) := fun h => by
  have := gamma_cub (n := 1 - α) (by linarith) (by linarith)
  rwa [show 1 + (1 - α) = 2 - α by ring] at this
 have k0 : Kn 1 0 := fun X X0 => by rw [rpow_zero, one_mul]; exact (coD_bd X0).2.1
 have k2 : Kn 1.388 0.2 := knot 4.375 1 5 (by norm_num)
 have k4 : Kn 1.809 0.4 := knot 3.125 2 5 (by norm_num)
 have k6 : Kn 2.188 0.6 := knot 2.125 3 5 (by norm_num)
 have k7 : Kn 2.323 0.7 := knot 1.625 7 10 (by norm_num)
 have k8 : Kn 2.387 0.8 := knot 1.125 4 5 (by norm_num)
 have k9 : Kn 2.335 0.9 := knot 0.5 9 10 (by norm_num)
 rcases le_or_gt α 0.8 with c | c
 · rw [if_pos c]
   rcases le_total α 0.2 with d | d
   · exact row (by norm_num) k0 k2 ha d (by nlinarith) (g2 (by linarith)) a1 D (R (2.8 - 2.6 * α) (by nlinarith) (by linarith) (by nlinarith))
      (by unfold Brn coP Fa; intros; linarith)
   rcases le_total α 0.4 with e | e
   · exact row (by norm_num) k2 k4 d e (by nlinarith) (g2 e) a1 D (R (2.56 - 1.3 * α) (by nlinarith) (by linarith) (by nlinarith))
      (by unfold Brn coP Fa; intros; linarith)
   rcases le_total α 0.6 with d | d
   · exact row (by norm_num) k4 k6 e d (by norm_num) g1 a1 D (R (3 / 5 * (3 + α)) (by nlinarith) (by linarith) (by nlinarith))
      (by unfold Brn coP Fa; intros; linarith)
   rcases le_total α 0.7 with e | e
   · exact row (by norm_num) k6 k7 d e (by norm_num) g1 a1 D (R (3 / 5 * (3 + α)) (by nlinarith) (by linarith) (by nlinarith))
      (by unfold Brn coP Fa; intros; linarith)
   · exact row (by norm_num) k7 k8 e c (by nlinarith) (g3 e) a1 D (R (3.7 * α - 0.37) (by nlinarith) (by linarith) (by nlinarith))
      (by unfold Brn coP Fa; intros; linarith)
 · rw [if_neg c.not_ge]
   have j : 2.58 ≤ (1 - 8 / 5 * (1 - α)) * (3 + α) := by nlinarith
   exact row (by norm_num) k8 k9 c.le h1 (by nlinarith) (g3 (by linarith)) a1 D
    (R ((1 - 8 / 5 * (1 - α)) * (3 + α)) (by nlinarith) (by nlinarith) le_rfl)
    (by unfold Brn coP; intros; linarith)

lemma coB_two {α β : ℝ} (hb : -1 < β) (h0 : β ≤ 0) (ha : 0.8 < α) (h1 : α < 1) (h3 : 1 / 2 < α - β) : coB α β ≤ 2 := by
 have D := Dst_pos hb h0 h1 h3
 have j : 2.58 ≤ (1 - 8 / 5 * (1 - α)) * (3 + α) := by nlinarith
 have R := (R0_le (J := (1 - 8 / 5 * (1 - α)) * (3 + α)) hb h0 (by linarith) h1 h3 (by nlinarith) (by nlinarith) le_rfl).2
 have G := gamma_lin (n := 1 - α) (by linarith) (by linarith)
 rw [show 1 + (1 - α) = 2 - α by ring] at G
 have G0 : 0 < Gamma (2 - α) := by linarith
 have d : 0 < 3 - α := by linarith
 have n0 : 0 < 1 - α := by linarith
 have a3 : 0 < 3 + α := by linarith
 have q : (1 + α) ^ 2 * (1 + 2 / 25 * (1 - α) ^ 2) * (1 - 8 / 5 * (1 - α)) * (3 - α) ≤ 8 * Gamma (2 - α) := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_left G (by norm_num))
  exact bern ha.le h1.le (by unfold Brn; intros; linarith)
 have r := mul_le_mul_of_nonneg_left R (show 0 ≤ (1 - α) ^ 2 * ((1 + α) ^ 2 * (1 + 2 / 25 * (1 - α) ^ 2) * (3 - α)) by positivity)
 have s := mul_le_mul_of_nonneg_left q (show 0 ≤ (1 - α) ^ 2 * (3 + α) * Dst α β by positivity)
 unfold coB K1 Rp
 rw [sub_add_eq_add_sub, add_sub_assoc, add_le_iff_nonpos_right, sub_nonpos, div_le_div_iff₀ (by positivity) d]
 linarith

/-! ### Use of the ratio bound -/

lemma lip {Q K e : ℝ} (q : Q ≤ 1 / 2) (k : K ≤ 1 / 2) (e0 : 0 ≤ e) (h : Q ≤ K + e) : Q / (2 - Q) ≤ K / (2 - K) + 8 / 9 * e := by
 obtain ⟨c, hc⟩ : ∃ c, c = K / (2 - K) := ⟨_, rfl⟩
 have c1 : c ≤ 1 / 3 := by rw [hc, div_le_iff₀ (by linarith)]; linarith
 have e1 : c * (2 - K) = K := by rw [hc]; exact div_mul_cancel₀ _ (by linarith)
 rw [← hc, div_le_iff₀ (by linarith)]
 nlinarith [mul_nonneg e0 (sub_nonneg.2 c1), mul_nonneg e0 (sub_nonneg.2 q)]

/-- `x/(1+x)^2` on `[0,1]`. -/
lemma co_f {x y : ℝ} (x0 : 0 ≤ x) (h : x ≤ y) (y1 : y ≤ 1) :
  x / (1 + x) ^ 2 ≤ y / (1 + y) ^ 2 ∧ y / (1 + y) ^ 2 ≤ x / (1 + x) ^ 2 + (y - x) ∧ y / (1 + y) ^ 2 ≤ 1 / 4 := by
 have y0 := x0.trans h
 have e : y / (1 + y) ^ 2 - x / (1 + x) ^ 2 = (y - x) * ((1 - x * y) / ((1 + x) * (1 + y)) ^ 2) := by field_simp; ring
 have xy := mul_le_one₀ (h.trans y1) y0 y1
 have q0 : 0 ≤ (1 - x * y) / ((1 + x) * (1 + y)) ^ 2 := div_nonneg (by linarith) (sq_nonneg _)
 have q1 : (1 - x * y) / ((1 + x) * (1 + y)) ^ 2 ≤ 1 := by
  rw [div_le_one (by positivity)]
  have := mul_nonneg x0 y0
  exact le_trans (by linarith) (one_le_pow₀ (show 1 ≤ (1 + x) * (1 + y) by linarith))
 refine ⟨?_, ?_, ?_⟩
 · linarith [mul_nonneg (sub_nonneg.2 h) q0]
 · linarith [mul_le_of_le_one_right (sub_nonneg.2 h) q1]
 · rw [div_le_iff₀ (by positivity)]; linarith [sq_nonneg (1 - y)]

lemma l235 (a b c : ℤ) (x X : ℝ) (h : x = 2 ^ a * 3 ^ b * 5 ^ c ∧
  a * 0.69314718 + b * 1.09861228 + c * 1.60943791 + (|(a:ℝ)| + |(b:ℝ)| + |(c:ℝ)|) / 10 ^ 8 ≤ X) : 0 < x ∧ log x ≤ X := by
 obtain ⟨e, h⟩ := h
 have f : ∀ (n : ℤ) (l r : ℝ), |l - r| ≤ 1 / 10 ^ 8 → n * l ≤ n * r + |(n:ℝ)| / 10 ^ 8 := fun n l r h => by
  have := mul_le_mul_of_nonneg_left h (abs_nonneg (n:ℝ))
  rw [← abs_mul] at this
  linarith [le_abs_self (n * (l - r))]
 rw [e]
 refine ⟨by positivity, ?_⟩
 rw [log_mul (by positivity) (by positivity), log_mul (by positivity) (by positivity), log_zpow, log_zpow, log_zpow]
 have := f a (log 2) 0.69314718 (by rw [abs_le]; constructor <;> linarith [log_two_gt_d9, log_two_lt_d9])
 have := f b (log 3) 1.09861228 (by rw [abs_le]; constructor <;> linarith [log_three_gt_d9, log_three_lt_d9])
 have := f c (log 5) 1.60943791 (by rw [abs_le]; constructor <;> linarith [log_five_gt_d9, log_five_lt_d9])
 linarith

lemma log_tan {x y X : ℝ} (h : 0 < x ∧ log x ≤ X) (hy : 0 < y) : log y ≤ X + y / x - 1 := by
 have := log_le_sub_one_of_pos (div_pos hy h.1)
 rw [log_div hy.ne' h.1.ne'] at this
 linarith [h.2]


/-- `α` between `a₁` and `a₂`: for `h ≤ k` the bound `1/Z` suffices, for `h ≥ k` the logarithms are replaced by tangents. -/
lemma mid {a₁ a₂ k x y X Y α h Q : ℝ} (hx : 0 < x ∧ log x ≤ X) (hy : 0 < y ∧ log y ≤ Y) (c : 0 ≤ k ∧ k ≤ 1 ∧ 0.8 ≤ a₁ ∧ a₂ < 1 ∧
   Fa a₂ * ((k / (1 + k) ^ 2 + 1 / 4) / (2 - (k / (1 + k) ^ 2 + 1 / 4))) ≤ 0.2175) (h1 : a₁ ≤ α) (h2 : α ≤ a₂)
  (f : ∀ n h, 0 ≤ (n - (1 - a₂)) * (h - k) → 0 ≤ (n - (1 - a₂)) * (1 - h) → 0 ≤ (1 - a₁ - n) * (h - k) → 0 ≤ (1 - a₁ - n) * (1 - h) → 0.2175 + 0.9 * (h - k) < 2 * (-0.58 * n +
   0.71 * ((2 - a₁ - a₂) * n - ((2 - a₁ - a₂) / 2) ^ 2) - n * (X + 6 * h / x - 1) - (1 - 2 * n) * (Y + (1 - h) / y - 1)))
  (p : 0 < h) (q : h < 1) (hQ : Q ≤ h / (1 + h) ^ 2 + 1 / 4) : Fa α * (Q / (2 - Q)) ≤ 0.2175 ∨
   Fa α * (Q / (2 - Q)) < 2 * (log (Gamma (1 + (1 - α))) - (1 - α) * log (6 * h) - (1 - 2 * (1 - α)) * log (1 - h)) := by
 obtain ⟨k0, k1, c1, c2, hF⟩ := c
 have α0 : 0 ≤ α := by linarith
 have : 0 ≤ a₂ := by linarith
 have F2 : Fa α ≤ Fa a₂ := by
  have := mul_nonneg (sub_nonneg.2 h2) (show 0 ≤ 0.4 + 0.3 * (a₂ + α) + 0.3 * (a₂ ^ 2 + a₂ * α + α ^ 2) by positivity)
  unfold Fa; linarith
 have F1 : Fa α ≤ 1 := by
  have := mul_nonneg (mul_nonneg α0 (show 0 ≤ 1 - α by linarith)) (show 0 ≤ 1 + α / 2 by linarith)
  unfold Fa; linarith
 have F0 := Fa_nonneg α0
 have q4 := (co_f p.le q.le le_rfl).1
 have k4 := (co_f k0 k1 le_rfl).1
 have K0 : 0 ≤ k / (1 + k) ^ 2 := by positivity
 norm_num at q4 k4
 have M := mul_le_mul_of_nonneg_right F2 (div_nonneg (show 0 ≤ k / (1 + k) ^ 2 + 1 / 4 by linarith) (show 0 ≤ 2 - (k / (1 + k) ^ 2 + 1 / 4) by linarith))
 rcases le_total h k with s | s
 · have := mul_le_mul_of_nonneg_left (lip (by linarith) (by linarith) le_rfl (by linarith [(co_f p.le s k1).1] : Q ≤ k / (1 + k) ^ 2 + 1 / 4 + 0)) F0
   left; linarith
 · right
   have := mul_le_mul_of_nonneg_left (lip (by linarith) (by linarith) (sub_nonneg.2 s)
    (by linarith [(co_f k0 s q.le).2.1] : Q ≤ k / (1 + k) ^ 2 + 1 / 4 + (h - k))) F0
   have := mul_le_mul_of_nonneg_right F1 (sub_nonneg.2 s)
   have n1 : 0 ≤ 1 - α - (1 - a₂) := by linarith
   have n2 : 0 ≤ 1 - a₁ - (1 - α) := by linarith
   have s' := sub_nonneg.2 s
   have q' := sub_nonneg.2 q.le
   have := f (1 - α) h (mul_nonneg n1 s') (mul_nonneg n1 q') (mul_nonneg n2 s') (mul_nonneg n2 q')
   have := mul_le_mul_of_nonneg_left (log_tan hx (show 0 < 6 * h by linarith)) (show 0 ≤ 1 - α by linarith)
   have := mul_le_mul_of_nonneg_left (log_tan hy (sub_pos.2 q)) (show 0 ≤ 1 - 2 * (1 - α) by linarith)
   have := gamma_one (show 0 ≤ 1 - α by linarith)
   have := mul_nonneg (sq_nonneg (1 - α)) (show 0 ≤ α - 0.8 by linarith)
   linarith [sq_nonneg (1 - α - (2 - a₁ - a₂) / 2), sq_nonneg (1 - α)]

lemma top_A {h h' Q : ℝ} (p : 0 < h) (q : h < 1) (p' : 0 < h') (q' : h' < 1) (hu : h' ≤ 7 * h / (4 * (1 - h) ^ 2))
  (hQ : Q ≤ h / (1 + h) ^ 2 + h' / (1 + h') ^ 2) : Q / (2 - Q) ≤ 2 * h ∧ Q / (2 - Q) ≤ 0.067 + 0.875 * h := by
 have q3 := sub_pos.2 q
 have a := (co_f p.le q.le le_rfl).2.2
 have a' := (co_f le_rfl p'.le q'.le).2.2
 have a := (co_f le_rfl p.le q.le).2.2
 rw [div_le_iff₀ (by linarith), div_le_iff₀ (by linarith)]
 rcases le_total h 0.2 with s | s
 · have d : 0 < 4 - h + 4 * h ^ 2 := by nlinarith
   have f := (co_f p'.le hu (by rw [div_le_one (by positivity)]; nlinarith)).1
   rw [show 7 * h / (4 * (1 - h) ^ 2) / (1 + 7 * h / (4 * (1 - h) ^ 2)) ^ 2 = 7 / 4 * h * (4 * (1 - h) / (4 - h + 4 * h ^ 2)) ^ 2 by
    have : 4 * (1 - h) ^ 2 + 7 * h ≠ 0 := by positivity
    rw [show 4 - h + 4 * h ^ 2 = 4 * (1 - h) ^ 2 + 7 * h by ring]
    field_simp] at f
   have h2 := mul_nonneg (sq_nonneg h) (sub_nonneg.2 s)
   have h3 := pow_nonneg p.le 3
   have z : 4 * (1 - h) / (4 - h + 4 * h ^ 2) ≤ 1 - 3 / 4 * h - h ^ 2 := by
    rw [div_le_iff₀ d]; nlinarith
   have z := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (div_nonneg (by linarith) d.le) z 2) (show 0 ≤ 7 / 4 * h by linarith)
   have g : h / (1 + h) ^ 2 ≤ h - 2 * h ^ 2 + 3 * h ^ 3 := by
    rw [div_le_iff₀ (by positivity)]; linarith [pow_nonneg p.le 4, pow_nonneg p.le 5]
   have b := (hQ.trans (add_le_add g (f.trans z)))
   have g1 : Q ≤ 2.75 * h := b.trans (bern p.le s (by unfold Brn; intros; linarith))
   have g2 : Q ≤ 0.115 + 1.35 * h := b.trans (bern p.le s (by unfold Brn; intros; linarith))
   constructor
   · linarith [mul_le_mul_of_nonneg_right g1 (show 0 ≤ 1 + 2 * h by linarith), mul_nonneg p.le (sub_nonneg.2 s)]
   · linarith [mul_le_mul_of_nonneg_right g2 (show 0 ≤ 1.067 + 0.875 * h by linarith), mul_nonneg p.le (sub_nonneg.2 s)]
 · have f := (co_f (by norm_num) s q.le).2.1
   norm_num at f
   have m := mul_le_mul_of_nonneg_right (show Q ≤ 1 / 2 by linarith) (show 0 ≤ 1.067 + 0.875 * h by linarith)
   constructor
   · nlinarith
   · rcases le_total h 0.31 with t | t
     · linarith [mul_le_mul_of_nonneg_right (show Q ≤ 7 / 18 + (h - 1 / 5) by linarith) (show 0 ≤ 1.067 + 0.875 * h by linarith),
        mul_nonneg (sub_nonneg.2 s) (sub_nonneg.2 t)]
     · linarith

lemma top {α h h' Q : ℝ} (c : 0.9 < α) (h1 : α < 1) (p : 0 < h) (q : h < 1) (p' : 0 < h') (q' : h' < 1) (hu : h' ≤ 7 * h / (4 * (1 - h) ^ 2))
  (Q0 : 0 ≤ Q) (hQ : Q ≤ h / (1 + h) ^ 2 + h' / (1 + h') ^ 2) :
  Fa α * (Q / (2 - Q)) < 2 * (-0.58 * (1 - α) - (1 - α) * log (6 * h) - (1 - 2 * (1 - α)) * log (1 - h)) := by
 have q3 := sub_pos.2 q
 have a := (co_f p.le q.le le_rfl).1
 have a' := (co_f p'.le q'.le le_rfl).1
 norm_num at a a'
 obtain ⟨A1, A2⟩ := top_A p q p' q' hu hQ
 have T0 := log_le_sub_one_of_pos q3
 have T1 : 0.02755 + 0.36 * h ≤ -0.058 - 0.1 * log (6 * h) - 0.8 * log (1 - h) := by
  have x := log_le_sub_one_of_pos (show 0 < 6 * h by linarith)
  have y := log_tan (l235 (-1) (-1) 1 (5 / 6) (-0.1823) (by norm_num)) q3
  linarith
 have F1 : Fa α ≤ 1 - 1.78 * (1 - α) := by unfold Fa; nlinarith [mul_nonneg (sub_nonneg.2 c.le) (sub_nonneg.2 h1.le)]
 refine (mul_le_mul_of_nonneg_right F1 (div_nonneg Q0 (by linarith))).trans_lt ?_
 generalize Q / (2 - Q) = A at *
 linarith [mul_le_mul_of_nonneg_left (show A ≤ 2 * -log (1 - h) by linarith) (show 0 ≤ 1 - 10 * (1 - α) by linarith),
  mul_lt_mul_of_pos_left (show 0.822 * A < 2 * (-0.058 - 0.1 * log (6 * h) - 0.8 * log (1 - h)) by linarith) (show 0 < 10 * (1 - α) by linarith)]

theorem scalar_pos {α β : ℝ} (hb : -1 < β) (h0 : β ≤ 0) (ha : 0 ≤ α) (h1 : α < 1) (h3 : 1 / 2 < α - β) :
    ∃ Z : ℝ, 0 < Z ∧ (∀ X, 0 < X → 1 - X / (exp X - 1) ≤ Z * X ^ α) ∧
      ∀ S h h' l l' : ℝ, 0 < S → S ≤ Z → 0 < h → h < 1 → 0 < h' → h' < 1 →
        S ≤ (6 * h) ^ (1 - α) * (1 - h) ^ (1 - 2 * (1 - α)) / 2 → h' ≤ 7 * h / (4 * (1 - h) ^ 2) →
        0 ≤ l → l ≤ 2 * h / (1 + h) ^ 2 → 0 ≤ l' → l' ≤ 2 * h' / (1 + h') ^ 2 →
        K1 α + (1 - α ^ 2) ^ 2 * Rp α β / (4 * Gamma (2 - α) * Dst α β)
          + Fa α * (((l + l') / 2) / (2 - (l + l') / 2)) < Gamma (2 - α) / S := by
 have G0 : 0 < Gamma (2 - α) := Gamma_pos_of_pos (by linarith)
 have A : ∀ {h h' l l' : ℝ}, 0 < h → h < 1 → 0 < h' → h' < 1 → 0 ≤ l → l ≤ 2 * h / (1 + h) ^ 2 → 0 ≤ l' → l' ≤ 2 * h' / (1 + h') ^ 2 →
   0 ≤ (l + l') / 2 ∧ (l + l') / 2 ≤ h / (1 + h) ^ 2 + h' / (1 + h') ^ 2 ∧ h / (1 + h) ^ 2 ≤ 1 / 4 ∧ h' / (1 + h') ^ 2 ≤ 1 / 4 := by
  intro h h' l l' p q p' q' l0 ll l0' ll'
  rw [mul_div_assoc] at ll ll'
  exact ⟨by linarith, by linarith, (co_f le_rfl p.le q.le).2.2, (co_f le_rfl p'.le q'.le).2.2⟩
 -- the bound of `S` by `h`
 have hard : ∀ {S h F : ℝ}, 0.8 < α → 0 < S → 0 < h → h < 1 → S ≤ (6 * h) ^ (1 - α) * (1 - h) ^ (1 - 2 * (1 - α)) / 2 →
   F < 2 * (log (Gamma (1 + (1 - α))) - (1 - α) * log (6 * h) - (1 - 2 * (1 - α)) * log (1 - h)) → coB α β + F < Gamma (2 - α) / S := by
  intro S h F c S0 p q hS lt
  have q := sub_pos.2 q
  rw [show 1 + (1 - α) = 2 - α by ring] at lt
  have a := log_le_log (show 0 < 2 * S by linarith) (show 2 * S ≤ (6 * h) ^ (1 - α) * (1 - h) ^ (1 - 2 * (1 - α)) by linarith)
  rw [log_mul two_ne_zero S0.ne', log_mul (by positivity) (by positivity), log_rpow (by linarith), log_rpow q] at a
  have b := log_le_sub_one_of_pos (show 0 < Gamma (2 - α) / (2 * S) by positivity)
  rw [log_div G0.ne' (by positivity), log_mul two_ne_zero S0.ne', mul_comm 2 S, ← div_div] at b
  linarith [coB_two hb h0 c h1 h3]
 rcases le_or_gt α 0.9 with e | e
 · obtain ⟨Z, Z0, hD, lt⟩ := rows hb h0 ha e h3
   refine ⟨Z, Z0, hD, fun S h h' l l' S0 SZ p q p' q' hS _ l0 ll l0' ll' => ?_⟩
   obtain ⟨m0, m1, a, a'⟩ := A p q p' q' l0 ll l0' ll'
   generalize (l + l') / 2 = Q at m0 m1 ⊢
   have easy : Fa α * (Q / (2 - Q)) ≤ (if α ≤ 0.8 then Fa α / 3 else 0.2175) → coB α β + Fa α * (Q / (2 - Q)) < Gamma (2 - α) / S := fun h => by
    linarith [div_le_div_of_nonneg_left G0.le S0 SZ]
   rcases le_or_gt α 0.8 with c | c
   · refine easy ?_
     rw [if_pos c]
     have := mul_le_mul_of_nonneg_left (lip (Q := Q) (by linarith) le_rfl le_rfl (by linarith)) (Fa_nonneg ha)
     linarith
   rw [if_neg c.not_ge] at easy
   suffices Fa α * (Q / (2 - Q)) ≤ 0.2175 ∨ Fa α * (Q / (2 - Q)) <
     2 * (log (Gamma (1 + (1 - α))) - (1 - α) * log (6 * h) - (1 - 2 * (1 - α)) * log (1 - h)) from this.elim easy (hard c S0 p q hS)
   have m : Q ≤ h / (1 + h) ^ 2 + 1 / 4 := by linarith
   rcases le_total α 0.82 with d | d
   · exact mid (a₁ := 0.8) (k := 0.52) (l235 (-3) 0 2 (25 / 8) 1.13945 (by norm_num))
      (l235 2 1 (-2) (12 / 25) (-0.73395) (by norm_num)) (by norm_num [Fa]) c.le d (by intros; linarith) p q m
   rcases le_total α 0.838 with c | c
   · exact mid (k := 0.44) (l235 3 (-1) 0 (8 / 3) 0.98084 (by norm_num))
      (l235 (-4) 2 0 (9 / 16) (-0.57535) (by norm_num)) (by norm_num [Fa]) d c (by intros; linarith) p q m
   rcases le_total α 0.8555 with d | d
   · exact mid (k := 0.375) (l235 (-2) 2 0 (9 / 4) 0.81095 (by norm_num))
      (l235 (-3) 0 1 (5 / 8) (-0.46999) (by norm_num)) (by norm_num [Fa]) c d (by intros; linarith) p q m
   rcases le_total α 0.875 with c | c
   · exact mid (k := 0.32) (l235 4 1 (-2) (48 / 25) 0.65234 (by norm_num))
      (l235 (-3) 3 (-1) (27 / 40) (-0.39303) (by norm_num)) (by norm_num [Fa]) d c (by intros; linarith) p q m
   · exact mid (k := 0.265) (l235 3 0 (-1) (8 / 5) 0.47002 (by norm_num))
      (l235 (-3) 6 (-3) (729 / 1000) (-0.31607) (by norm_num)) (by norm_num [Fa]) c e (by intros; linarith) p q m
 · refine ⟨1, one_pos, fun X X0 => ?_, fun S h h' l l' S0 _ p q p' q' hS hu l0 ll l0' ll' => ?_⟩
   · rw [one_mul]
     change coD X ≤ _
     rcases le_total 1 X with x | x
     · exact (coD_bd X0).2.1.trans (one_le_rpow x ha)
     · have v := co_env X0 (t := 0) le_rfl (by norm_num)
       have y := rpow_le_rpow_of_exponent_ge X0 x h1.le
       rw [rpow_one] at y
       linarith [mul_nonneg X0.le (coD_bd X0).1, (coD_bd X0).1]
   obtain ⟨m0, m1, a, a'⟩ := A p q p' q' l0 ll l0' ll'
   refine hard (by linarith) S0 p q hS ((top e h1 p q p' q' hu m0 m1).trans_le ?_)
   have := gamma_one (show 0 ≤ 1 - α by linarith)
   linarith [mul_nonneg (sq_nonneg (1 - α)) (show 0 ≤ α - 0.8 by linarith), sq_nonneg (1 - α)]

end
end Smol1
