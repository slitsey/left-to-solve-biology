import Pos.S06v
/-! S06, part h: ONE-STRIP §2, the single height function. -/
open MeasureTheory Set Filter Topology Real
namespace Smol1
noncomputable section

/-- `r_q = .982/(1.045 - q)` -/
def s06_r (q : ℝ) : ℝ := 0.982 / (1.045 - q)

lemma s06_const : 1.8025e-6 ≤ 0.616896 * exp (-12.742) := by
  have h1 : exp 12.742 ≤ 0.616896 / 1.8025e-6 := by
    have e : exp 12.742 = exp 1 ^ (12:ℕ) * exp 0.742 := by
      rw [← exp_nat_mul, ← exp_add]; norm_num
    have a := Real.exp_one_lt_d9
    have b : exp 0.742 ≤ 2.10014 := by
      have h := Real.exp_bound' (x := 0.742) (by norm_num) (by norm_num) (n := 8) (by norm_num)
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial] at h
      refine h.trans ?_
      norm_num
    have a' : exp 1 ^ (12:ℕ) ≤ 2.7182818286 ^ (12:ℕ) := pow_le_pow_left₀ (exp_pos _).le a.le _
    rw [e]
    refine (mul_le_mul a' b (exp_pos _).le (by positivity)).trans ?_
    norm_num
  rw [exp_neg, ← div_eq_mul_inv, le_div_iff₀ (exp_pos _)]
  rw [le_div_iff₀ (by norm_num)] at h1
  linarith

/-- the table function is below `V = V_{.05}` -/
lemma s06_VW {q : ℝ} (q0 : 0 < q) (q4 : q ≤ 0.428) :
    1.8025e-6 * s06_r (max q 0.063) ^ 20 * min 1 (0.37 / q) ≤ s06_V 0.05 q := by
  have m4 : max q 0.063 ≤ 0.428 := max_le q4 (by norm_num)
  have den : 0 < 1.045 - max q 0.063 := by linarith
  have r0 : 0 < s06_r (max q 0.063) := div_pos (by norm_num) den
  have e : s06_V 0.05 q = 0.616896 * exp (-12.742) * s06_r (max q 0.063) ^ 20 * min 1 (0.37 / q) := by
    have e1 : exp ((log (0.982 / (1.045 - max q 0.063)) - 0.6371) / 0.05)
        = exp (-12.742) * s06_r (max q 0.063) ^ 20 := by
      have e2 : (log (0.982 / (1.045 - max q 0.063)) - 0.6371) / 0.05
          = -12.742 + (20:ℕ) * log (s06_r (max q 0.063)) := by unfold s06_r; push_cast; ring
      rw [e2, exp_add, exp_nat_mul, exp_log r0]
    rw [s06_V, e1, show (0.357:ℝ) * (0.06 / 0.05) ^ 3 = 0.616896 by norm_num]
    ring
  rw [e]
  have m0 : 0 ≤ min 1 (0.37 / q) := le_min zero_le_one (div_nonneg (by norm_num) q0.le)
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right s06_const (pow_nonneg r0.le _)) m0

/-- the bound is smallest at `n = .05` (the log is concave in `1/n`) -/
lemma s06_Vn {n q : ℝ} (n0 : 0.05 ≤ n) (n1 : n ≤ 0.06) (q4 : q ≤ 0.428) (q0 : 0 < q) :
    s06_V 0.05 q ≤ s06_V n q := by
  have nn : 0 < n := by linarith
  have m4 : max q 0.063 ≤ 0.428 := max_le q4 (by norm_num)
  have den : 0 < 1.045 - max q 0.063 := by linarith
  set L := log (0.982 / (1.045 - max q 0.063)) with hL
  have Lu : L ≤ 0.466 := by
    have h : L ≤ log (0.982 / 0.617) :=
      log_le_log (div_pos (by norm_num) den) (div_le_div_of_nonneg_left (by norm_num) (by norm_num) (by linarith))
    have a := s06_lg (y := 0.982 / 0.617) (by norm_num)
    norm_num only at a
    have e : log (0.982 / 0.617 : ℝ) = log (982 / 617) := by norm_num
    linarith [a.2]
  have l12 : log (1.2:ℝ) ≤ 0.18233 := by
    have e : log (1.2:ℝ) = log (6/5) := by norm_num
    have a := s06_lg (y := 6/5) (by norm_num)
    norm_num only at a
    linarith [a.2]
  have m0 : 0 ≤ min 1 (0.37 / q) := le_min zero_le_one (div_nonneg (by norm_num) q0.le)
  have key : 3 * log (0.06 / 0.05) + (L - 0.6371) / 0.05 ≤ 3 * log (0.06 / n) + (L - 0.6371) / n := by
    set y := 1 / n with hy
    have y0 : 50 / 3 ≤ y := by rw [hy, le_div_iff₀ nn]; linarith
    have y1 : y ≤ 20 := by rw [hy, div_le_iff₀ nn]; linarith
    have ypos : 0 < y := by linarith
    have e1 : (0.06:ℝ) / n = 0.06 * y := by rw [hy]; ring
    have e2 : (L - 0.6371) / n = (L - 0.6371) * y := by rw [hy]; ring
    have e3 : (L - 0.6371) / 0.05 = (L - 0.6371) * 20 := by ring
    have e4 : (0.06:ℝ) / 0.05 = 1.2 := by norm_num
    rw [e1, e2, e3, e4]
    -- `log` is above its chord on `[1, 1.2]`
    have t0 : 0 ≤ (20 - y) / (20 - 50/3) := div_nonneg (by linarith) (by norm_num)
    have t1 : 0 ≤ (y - 50/3) / (20 - 50/3) := div_nonneg (by linarith) (by norm_num)
    have h := strictConcaveOn_log_Ioi.concaveOn.2 (x := 1) (y := 1.2) (by norm_num : (1:ℝ) ∈ Ioi 0)
      (by norm_num : (1.2:ℝ) ∈ Ioi 0) t0 t1 (by ring)
    have e5 : (20 - y) / (20 - 50/3) * 1 + (y - 50/3) / (20 - 50/3) * 1.2 = 0.06 * y := by ring
    simp only [smul_eq_mul, e5, log_one, mul_zero, zero_add] at h
    have hz : (20 - y) / (20 - 50/3) * (10 / 3 * (0.6371 - L)) ≥
        (20 - y) / (20 - 50/3) * (3 * log 1.2) :=
      mul_le_mul_of_nonneg_left (by linarith) t0
    have e6 : (20 - y) / (20 - 50/3) * (10 / 3 * (0.6371 - L)) = (20 - y) * (0.6371 - L) := by ring
    have e7 : (y - 50/3) / (20 - 50/3) * log 1.2 = log 1.2 - (20 - y) / (20 - 50/3) * log 1.2 := by ring
    linarith
  rw [s06_V, s06_V, ← hL]
  refine mul_le_mul_of_nonneg_right ?_ m0
  have p1 : (0:ℝ) < (0.06 / 0.05) ^ 3 := by norm_num
  have p2 : 0 < (0.06 / n) ^ 3 := pow_pos (div_pos (by norm_num) nn) _
  have h := exp_le_exp.2 key
  have e : ∀ x z : ℝ, 0 < x → exp (3 * log x + z) = x ^ 3 * exp z := by
    intro x z x0
    rw [exp_add, show (3:ℝ) = ((3:ℕ):ℝ) by norm_num, exp_nat_mul, exp_log x0]
  rw [e _ _ (by norm_num), e _ _ (div_pos (by norm_num) nn)] at h
  rw [mul_assoc, mul_assoc]
  exact mul_le_mul_of_nonneg_left h (by norm_num)

/-- a function whose derivative has the sign of a concave `J` is above its ends once `J ≥ 0` at the left -/
lemma s06_concmin {g J D : ℝ → ℝ} {x y z : ℝ} (hg : ∀ t ∈ Icc x y, HasDerivAt g (J t / D t) t)
    (hD : ∀ t ∈ Icc x y, 0 < D t) (cv : ConcaveOn ℝ (Icc x y) J) (Jx : 0 ≤ J x) (hz : z ∈ Icc x y) :
    min (g x) (g y) ≤ g z := by
  have xy : x ≤ y := hz.1.trans hz.2
  have xm : x ∈ Icc x y := left_mem_Icc.2 xy
  have ym : y ∈ Icc x y := right_mem_Icc.2 xy
  have cg : ContinuousOn g (Icc x y) := fun t ht => (hg t ht).continuousAt.continuousWithinAt
  rcases le_or_gt 0 (J z) with h | h
  · refine (min_le_left _ _).trans ?_
    have sub : Icc x z ⊆ Icc x y := Icc_subset_Icc_right hz.2
    have m : MonotoneOn g (Icc x z) := by
      refine monotoneOn_of_deriv_nonneg (convex_Icc _ _) (cg.mono sub)
        (fun t ht => (hg t (sub (interior_subset ht))).differentiableAt.differentiableWithinAt) (fun t ht => ?_)
      have ht' := interior_subset ht
      rw [(hg t (sub ht')).deriv]
      refine div_nonneg ?_ (hD t (sub ht')).le
      refine le_trans (le_min Jx h) (cv.ge_on_segment xm hz ?_)
      rwa [segment_eq_Icc hz.1]
    exact m (left_mem_Icc.2 hz.1) (right_mem_Icc.2 hz.1) hz.1
  · refine (min_le_right _ _).trans ?_
    have sub : Icc z y ⊆ Icc x y := Icc_subset_Icc_left hz.1
    have m : AntitoneOn g (Icc z y) := by
      refine antitoneOn_of_deriv_nonpos (convex_Icc _ _) (cg.mono sub)
        (fun t ht => (hg t (sub (interior_subset ht))).differentiableAt.differentiableWithinAt) (fun t ht => ?_)
      have ht' := interior_subset ht
      rw [(hg t (sub ht')).deriv]
      refine div_nonpos_of_nonpos_of_nonneg ?_ (hD t (sub ht')).le
      by_contra hc
      push Not at hc
      have tm := sub ht'
      have zs : z ∈ segment ℝ x t := by
        rw [segment_eq_Icc (hz.1.trans ht'.1)]
        exact ⟨hz.1, ht'.1⟩
      have := cv.ge_on_segment xm tm zs
      have : 0 ≤ J z := le_trans (le_min Jx hc.le) this
      linarith
    exact m (left_mem_Icc.2 hz.2) (right_mem_Icc.2 hz.2) hz.2

/-- concavity of a cubic -/
lemma s06_cubic {c0 c1 c2 c3 x y : ℝ} (h : ∀ t ∈ Icc x y, 2 * c2 + 6 * c3 * t ≤ 0) :
    ConcaveOn ℝ (Icc x y) (fun t => c0 + c1 * t + c2 * t ^ 2 + c3 * t ^ 3) := by
  have d1 : ∀ t : ℝ, HasDerivAt (fun t => c0 + c1 * t + c2 * t ^ 2 + c3 * t ^ 3)
      (c1 + 2 * c2 * t + 3 * c3 * t ^ 2) t := by
    intro t
    have h := ((((hasDerivAt_id t).const_mul c1).const_add c0).add ((hasDerivAt_pow 2 t).const_mul c2)).add
      ((hasDerivAt_pow 3 t).const_mul c3)
    refine h.congr_deriv ?_
    norm_num; ring
  have d2 : ∀ t : ℝ, HasDerivAt (fun t => c1 + 2 * c2 * t + 3 * c3 * t ^ 2) (2 * c2 + 6 * c3 * t) t := by
    intro t
    have h := (((hasDerivAt_id t).const_mul (2 * c2)).const_add c1).add ((hasDerivAt_pow 2 t).const_mul (3 * c3))
    refine h.congr_deriv ?_
    norm_num; ring
  exact concaveOn_of_hasDerivWithinAt2_nonpos (convex_Icc _ _)
    (fun t _ => (d1 t).continuousAt.continuousWithinAt)
    (fun t _ => (d1 t).hasDerivWithinAt) (fun t _ => (d2 t).hasDerivWithinAt)
    (fun t ht => h t (interior_subset ht))

/-- `g = log H + 10 log r - j log q` and the numerator of its derivative -/
def s06_g (α β γ j q : ℝ) : ℝ := log (α - β * q + γ * q ^ 2) + 10 * log (0.982 / (1.045 - q)) - j * log q
def s06_J (α β γ j q : ℝ) : ℝ :=
  -j * α * 1.045 + ((j - 1) * β * 1.045 + (j + 10) * α) * q + ((2 - j) * γ * 1.045 - (j + 9) * β) * q ^ 2
    + (8 + j) * γ * q ^ 3

lemma s06_g_deriv {α β γ j q : ℝ} (q0 : 0 < q) (q1 : q < 1) (H0 : 0 < α - β * q + γ * q ^ 2) :
    HasDerivAt (s06_g α β γ j) (s06_J α β γ j q / (q * (1.045 - q) * (α - β * q + γ * q ^ 2))) q := by
  have Cq : 0 < 1.045 - q := by linarith
  have dH : HasDerivAt (fun q => α - β * q + γ * q ^ 2) (-β + 2 * γ * q) q := by
    have h := (((hasDerivAt_id q).const_mul β).const_sub α).add ((hasDerivAt_pow 2 q).const_mul γ)
    refine h.congr_deriv ?_
    norm_num; ring
  have dr : HasDerivAt (fun q => log (0.982 / (1.045 - q))) (1 / (1.045 - q)) q := by
    have h := ((hasDerivAt_const q (0.982:ℝ)).div ((hasDerivAt_id q).const_sub 1.045) (by simpa using Cq.ne')).log
      (by simpa using (div_pos (by norm_num : (0:ℝ) < 0.982) Cq).ne')
    refine h.congr_deriv ?_
    simp only [id, Pi.div_apply]
    have := Cq.ne'
    field_simp
    ring
  have h := ((dH.log H0.ne').add (dr.const_mul 10)).sub ((hasDerivAt_log q0.ne').const_mul j)
  refine h.congr_deriv ?_
  have := H0.ne'
  have := Cq.ne'
  have := q0.ne'
  unfold s06_J
  field_simp
  ring

/-- the value of `(H/q)² r^20` through `exp (2 g)` -/
lemma s06_gexp {α β γ q : ℝ} (j : ℕ) (q0 : 0 < q) (q1 : q < 1) (H0 : 0 < α - β * q + γ * q ^ 2) :
    exp (2 * s06_g α β γ (j / 2) q) = (α - β * q + γ * q ^ 2) ^ 2 * s06_r q ^ 20 / q ^ j := by
  have Cq : 0 < 1.045 - q := by linarith
  have r0 : 0 < s06_r q := div_pos (by norm_num) Cq
  have e : 2 * s06_g α β γ (j / 2) q = (2:ℕ) * log (α - β * q + γ * q ^ 2) + (20:ℕ) * log (s06_r q)
      - (j:ℕ) * log q := by
    unfold s06_g s06_r; push_cast; ring
  rw [e, exp_sub, exp_add, exp_nat_mul, exp_nat_mul, exp_nat_mul, exp_log H0, exp_log r0, exp_log q0]

/-- row one, `[.07, .325]` -/
lemma s06_row1 {q : ℝ} (q0 : 0.07 ≤ q) (q1 : q ≤ 0.325) :
    0.335 < ((16.45 - 39 * q) / q) ^ 2 * (1.8025e-6 * s06_r q ^ 20 / q) := by
  set g := s06_g 16.45 39 0 (3/2) with hg
  have H0 : ∀ t : ℝ, 0 < t → t ≤ 0.325 → 0 < 16.45 - 39 * t + 0 * t ^ 2 := by
    intro t _ h; linarith
  have dg : ∀ t : ℝ, 0 < t → t ≤ 0.325 → HasDerivAt g
      (s06_J 16.45 39 0 (3/2) t / (t * (1.045 - t) * (16.45 - 39 * t + 0 * t ^ 2))) t :=
    fun t t0 t1 => s06_g_deriv t0 (by linarith) (H0 t t0 t1)
  have Dp : ∀ t : ℝ, 0 < t → t ≤ 0.325 → 0 < t * (1.045 - t) * (16.45 - 39 * t + 0 * t ^ 2) :=
    fun t t0 t1 => mul_pos (mul_pos t0 (by linarith)) (H0 t t0 t1)
  have Je : ∀ t : ℝ, s06_J 16.45 39 0 (3/2) t = -25.785375 + 209.5525 * t + -409.5 * t ^ 2 + 0 * t ^ 3 := by
    intro t; unfold s06_J; ring
  have cv : ConcaveOn ℝ (Icc 0.07 0.325) (s06_J 16.45 39 0 (3/2)) := by
    rw [funext Je]
    exact s06_cubic (fun t _ => by norm_num)
  have cg : ∀ t ∈ Icc (0.07:ℝ) 0.325, ContinuousAt g t := fun t ht =>
    (dg t (by linarith [ht.1]) ht.2).continuousAt
  have g1 : ∀ z ∈ Icc (0.07:ℝ) 0.2, g 0.2 ≤ g z := by
    intro z hz
    have m : AntitoneOn g (Icc 0.07 0.2) := by
      refine antitoneOn_of_deriv_nonpos (convex_Icc _ _)
        (fun t ht => (cg t ⟨ht.1, by linarith [ht.2]⟩).continuousWithinAt)
        (fun t ht => by
          have h := interior_subset ht
          exact (dg t (by linarith [h.1]) (by linarith [h.2])).differentiableAt.differentiableWithinAt)
        (fun t ht => ?_)
      have h := interior_subset ht
      have t0 : 0 < t := by linarith [h.1]
      rw [(dg t t0 (by linarith [h.2])).deriv]
      refine div_nonpos_of_nonpos_of_nonneg ?_ (Dp t t0 (by linarith [h.2])).le
      rw [Je]
      nlinarith only [h.2, t0]
    exact m hz (right_mem_Icc.2 (by norm_num)) hz.2
  have g2 : ∀ z ∈ Icc (0.2:ℝ) 0.207, g 0.2 - 0.0014 ≤ g z := by
    intro z hz
    have m : MonotoneOn (fun t => g t + 0.2 * t) (Icc 0.2 0.207) := by
      have d : ∀ t ∈ Icc (0.2:ℝ) 0.207, HasDerivAt (fun t => g t + 0.2 * t)
          (s06_J 16.45 39 0 (3/2) t / (t * (1.045 - t) * (16.45 - 39 * t + 0 * t ^ 2)) + 0.2 * 1) t := by
        intro t ht
        exact (dg t (by linarith [ht.1]) (by linarith [ht.2])).add ((hasDerivAt_id t).const_mul 0.2)
      refine monotoneOn_of_deriv_nonneg (convex_Icc _ _)
        (fun t ht => (d t ht).continuousAt.continuousWithinAt)
        (fun t ht => (d t (interior_subset ht)).differentiableAt.differentiableWithinAt) (fun t ht => ?_)
      have h := interior_subset ht
      have t0 : 0 < t := by linarith [h.1]
      rw [(d t h).deriv]
      have D1 : 1.3 ≤ t * (1.045 - t) * (16.45 - 39 * t + 0 * t ^ 2) := by
        have a1 : 0.169 ≤ t * (1.045 - t) := by nlinarith only [h.1, h.2]
        have a2 : 8.3 ≤ 16.45 - 39 * t + 0 * t ^ 2 := by linarith [h.2]
        exact le_trans (by norm_num) (mul_le_mul a1 a2 (by norm_num) (le_trans (by norm_num) a1))
      have J1 : -0.26 ≤ s06_J 16.45 39 0 (3/2) t := by
        rw [Je]; nlinarith only [h.1, h.2]
      have : -0.2 ≤ s06_J 16.45 39 0 (3/2) t / (t * (1.045 - t) * (16.45 - 39 * t + 0 * t ^ 2)) := by
        rw [le_div_iff₀ (lt_of_lt_of_le (by norm_num) D1)]
        linarith
      linarith
    have h := m (left_mem_Icc.2 (by norm_num)) hz hz.1
    simp only at h
    linarith [hz.2]
  have g3 : ∀ z ∈ Icc (0.207:ℝ) 0.325, min (g 0.207) (g 0.325) ≤ g z := by
    intro z hz
    refine s06_concmin (J := s06_J 16.45 39 0 (3/2))
      (D := fun t => t * (1.045 - t) * (16.45 - 39 * t + 0 * t ^ 2))
      (fun t ht => dg t (by linarith [ht.1]) ht.2) (fun t ht => Dp t (by linarith [ht.1]) ht.2)
      (cv.subset (Icc_subset_Icc_left (by norm_num)) (convex_Icc _ _)) (by rw [Je]; norm_num) hz
  have gz : min (g 0.2 - 0.0014) (g 0.325) ≤ g q := by
    rcases le_total q 0.2 with h | h
    · exact (min_le_left _ _).trans (le_trans (by linarith) (g1 q ⟨q0, h⟩))
    rcases le_total q 0.207 with h' | h'
    · exact (min_le_left _ _).trans (g2 q ⟨h, h'⟩)
    · exact le_trans (min_le_min (g2 0.207 ⟨by norm_num, le_rfl⟩) le_rfl) (g3 q ⟨h', q1⟩)
  -- values
  have val : ∀ t : ℝ, 0 < t → t ≤ 0.325 → exp (2 * g t) = (16.45 - 39 * t) ^ 2 * s06_r t ^ 20 / t ^ 3 := by
    intro t t0 t1
    have h := s06_gexp (α := 16.45) (β := 39) (γ := 0) 3 t0 (by linarith) (H0 t t0 t1)
    rw [zero_mul, add_zero] at h
    rw [hg]
    exact_mod_cast h
  have fin : ∀ t : ℝ, 0 < t → t ≤ 0.325 → ((16.45 - 39 * t) / t) ^ 2 * (1.8025e-6 * s06_r t ^ 20 / t)
      = 1.8025e-6 * exp (2 * g t) := by
    intro t t0 t1
    rw [val t t0 t1]
    have := t0.ne'
    field_simp
  rw [fin q (by linarith) q1]
  have e2 : 0.335 < 1.8025e-6 * exp (2 * (g 0.2 - 0.0014)) := by
    have h := add_one_le_exp (-0.0028)
    have e : exp (2 * (g 0.2 - 0.0014)) = exp (2 * g 0.2) * exp (-0.0028) := by
      rw [← exp_add]; ring_nf
    have v := fin 0.2 (by norm_num) (by norm_num)
    have n : 0.336 < ((16.45 - 39 * 0.2) / 0.2) ^ 2 * (1.8025e-6 * s06_r 0.2 ^ 20 / 0.2) := by
      unfold s06_r; norm_num
    rw [v] at n
    rw [e]
    have := mul_le_mul_of_nonneg_left (show 0.9972 ≤ exp (-0.0028) by linarith)
      (show 0 ≤ 1.8025e-6 * exp (2 * g 0.2) by positivity)
    nlinarith only [this, n]
  have e3 : 0.335 < 1.8025e-6 * exp (2 * g 0.325) := by
    rw [← fin 0.325 (by norm_num) le_rfl]
    unfold s06_r; norm_num
  have h : min (1.8025e-6 * exp (2 * (g 0.2 - 0.0014))) (1.8025e-6 * exp (2 * g 0.325)) ≤ 1.8025e-6 * exp (2 * g q) := by
    rcases min_le_iff.1 gz with h | h
    · exact (min_le_left _ _).trans (mul_le_mul_of_nonneg_left (exp_le_exp.2 (by linarith)) (by norm_num))
    · exact (min_le_right _ _).trans (mul_le_mul_of_nonneg_left (exp_le_exp.2 (by linarith)) (by norm_num))
  exact lt_of_lt_of_le (lt_min e2 e3) h

/-- row two, `[.325, .37]` -/
lemma s06_row2 {q : ℝ} (q0 : 0.325 ≤ q) (q1 : q ≤ 0.37) :
    0.335 < ((16.45 - 49.75 * q + 31.87 * q ^ 2) / q) ^ 2 * (1.8025e-6 * s06_r q ^ 20 / q) := by
  set g := s06_g 16.45 49.75 31.87 (3/2) with hg
  have H0 : ∀ t ∈ Icc (0.325:ℝ) 0.37, 0 < 16.45 - 49.75 * t + 31.87 * t ^ 2 := by
    intro t ht
    nlinarith only [ht.1, ht.2]
  have dg : ∀ t ∈ Icc (0.325:ℝ) 0.37, HasDerivAt g
      (s06_J 16.45 49.75 31.87 (3/2) t / (t * (1.045 - t) * (16.45 - 49.75 * t + 31.87 * t ^ 2))) t :=
    fun t ht => s06_g_deriv (by linarith [ht.1]) (by linarith [ht.2]) (H0 t ht)
  have cv : ConcaveOn ℝ (Icc 0.325 0.37) (s06_J 16.45 49.75 31.87 (3/2)) := by
    refine s06_cubic (fun t ht => ?_)
    have := ht.2
    linarith
  have gz : min (g 0.325) (g 0.37) ≤ g q := by
    refine s06_concmin (J := s06_J 16.45 49.75 31.87 (3/2))
      (D := fun t => t * (1.045 - t) * (16.45 - 49.75 * t + 31.87 * t ^ 2)) dg
      (fun t ht => mul_pos (mul_pos (by linarith [ht.1]) (by linarith [ht.2])) (H0 t ht)) cv
      (by unfold s06_J; norm_num) ⟨q0, q1⟩
  have fin : ∀ t ∈ Icc (0.325:ℝ) 0.37, ((16.45 - 49.75 * t + 31.87 * t ^ 2) / t) ^ 2 * (1.8025e-6 * s06_r t ^ 20 / t)
      = 1.8025e-6 * exp (2 * g t) := by
    intro t ht
    have t0 : 0 < t := by linarith [ht.1]
    have h := s06_gexp (α := 16.45) (β := 49.75) (γ := 31.87) 3 t0 (by linarith [ht.2]) (H0 t ht)
    have e : exp (2 * g t) = (16.45 - 49.75 * t + 31.87 * t ^ 2) ^ 2 * s06_r t ^ 20 / t ^ 3 := by
      rw [hg]; exact_mod_cast h
    rw [e]
    have := t0.ne'
    field_simp
  have m1 : (0.325:ℝ) ∈ Icc (0.325:ℝ) 0.37 := by constructor <;> norm_num
  have m2 : (0.37:ℝ) ∈ Icc (0.325:ℝ) 0.37 := by constructor <;> norm_num
  rw [fin q ⟨q0, q1⟩]
  have e2 : 0.335 < 1.8025e-6 * exp (2 * g 0.325) := by
    rw [← fin _ m1]; unfold s06_r; norm_num
  have e3 : 0.335 < 1.8025e-6 * exp (2 * g 0.37) := by
    rw [← fin _ m2]; unfold s06_r; norm_num
  have h : min (1.8025e-6 * exp (2 * g 0.325)) (1.8025e-6 * exp (2 * g 0.37)) ≤ 1.8025e-6 * exp (2 * g q) := by
    rcases min_le_iff.1 gz with h | h
    · exact (min_le_left _ _).trans (mul_le_mul_of_nonneg_left (exp_le_exp.2 (by linarith)) (by norm_num))
    · exact (min_le_right _ _).trans (mul_le_mul_of_nonneg_left (exp_le_exp.2 (by linarith)) (by norm_num))
  exact lt_of_lt_of_le (lt_min e2 e3) h

/-- row three, `[.37, .40]` -/
lemma s06_row3 {q : ℝ} (q0 : 0.37 ≤ q) (q1 : q ≤ 0.40) :
    0.335 < ((16.45 - 49.65 * q + 32 * q ^ 2) / q) ^ 2 * (1.8025e-6 * s06_r q ^ 20 * (0.37 / q) / q) := by
  set g := s06_g 16.45 49.65 32 2 with hg
  have H0 : ∀ t ∈ Icc (0.37:ℝ) 0.40, 0 < 16.45 - 49.65 * t + 32 * t ^ 2 := by
    intro t ht
    nlinarith only [ht.1, ht.2]
  have dg : ∀ t ∈ Icc (0.37:ℝ) 0.40, HasDerivAt g
      (s06_J 16.45 49.65 32 2 t / (t * (1.045 - t) * (16.45 - 49.65 * t + 32 * t ^ 2))) t :=
    fun t ht => s06_g_deriv (by linarith [ht.1]) (by linarith [ht.2]) (H0 t ht)
  have m : AntitoneOn g (Icc 0.37 0.40) := by
    refine antitoneOn_of_deriv_nonpos (convex_Icc _ _)
      (fun t ht => (dg t ht).continuousAt.continuousWithinAt)
      (fun t ht => (dg t (interior_subset ht)).differentiableAt.differentiableWithinAt) (fun t ht => ?_)
    have h := interior_subset ht
    rw [(dg t h).deriv]
    refine div_nonpos_of_nonpos_of_nonneg ?_
      (mul_pos (mul_pos (by linarith [h.1]) (by linarith [h.2])) (H0 t h)).le
    unfold s06_J
    nlinarith only [h.1, h.2, mul_nonneg (sub_nonneg.2 h.1) (sub_nonneg.2 h.2),
      mul_nonneg (mul_nonneg (sub_nonneg.2 h.1) (sub_nonneg.2 h.1)) (sub_nonneg.2 h.2)]
  have gz : g 0.40 ≤ g q := m ⟨q0, q1⟩ (right_mem_Icc.2 (by norm_num)) q1
  have fin : ∀ t ∈ Icc (0.37:ℝ) 0.40,
      ((16.45 - 49.65 * t + 32 * t ^ 2) / t) ^ 2 * (1.8025e-6 * s06_r t ^ 20 * (0.37 / t) / t)
      = 1.8025e-6 * 0.37 * exp (2 * g t) := by
    intro t ht
    have t0 : 0 < t := by linarith [ht.1]
    have h := s06_gexp (α := 16.45) (β := 49.65) (γ := 32) 4 t0 (by linarith [ht.2]) (H0 t ht)
    have e : exp (2 * g t) = (16.45 - 49.65 * t + 32 * t ^ 2) ^ 2 * s06_r t ^ 20 / t ^ 4 := by
      rw [hg]
      rw [show ((4:ℕ):ℝ) / 2 = 2 by norm_num] at h
      exact h
    rw [e]
    have := t0.ne'
    field_simp
  have m1 : (0.40:ℝ) ∈ Icc (0.37:ℝ) 0.40 := by constructor <;> norm_num
  rw [fin q ⟨q0, q1⟩]
  have e2 : 0.335 < 1.8025e-6 * 0.37 * exp (2 * g 0.40) := by
    rw [← fin _ m1]; unfold s06_r; norm_num
  exact lt_of_lt_of_le e2 (mul_le_mul_of_nonneg_left (exp_le_exp.2 (by linarith)) (by norm_num))

/-- (3) and AM-GM: through `.40` it suffices that `S² V/q > .335` -/
lemma s06_amgm {S V q X Y : ℝ} (S0 : 0 < S) (q0 : 0 < q) (V0 : 0 < V) (X0 : 0 < X)
    (hY : 7.1 * X / q + V / (3 * X) ≤ Y) (h : 0.335 < S ^ 2 * (V / q)) : 16 / 9 < S * Y := by
  have a0 : 0 < 7.1 * X / q := div_pos (by linarith) q0
  have b0 : 0 < V / (3 * X) := div_pos V0 (by linarith)
  have Y0 : 0 < Y := by linarith
  have e : 4 * (7.1 * X / q) * (V / (3 * X)) = 28.4 / 3 * (V / q) := by
    have := X0.ne'
    have := q0.ne'
    field_simp
    ring
  have h1 : 28.4 / 3 * (V / q) ≤ Y ^ 2 := by
    rw [← e]
    have h2 : (7.1 * X / q + V / (3 * X)) ^ 2 ≤ Y ^ 2 := pow_le_pow_left₀ (by linarith) hY 2
    nlinarith only [h2, sq_nonneg (7.1 * X / q - V / (3 * X))]
  have h3 := mul_le_mul_of_nonneg_left h1 (sq_nonneg S)
  have h4 : (16 / 9 : ℝ) ^ 2 < (S * Y) ^ 2 := by
    rw [mul_pow]
    nlinarith only [h3, h]
  exact lt_of_pow_lt_pow_left₀ 2 (mul_pos S0 Y0).le h4

set_option maxHeartbeats 400000 in
/-- from `.40` up: the last step -/
lemma s06_top {q V Y : ℝ} (q0 : 0.40 ≤ q) (q1 : q ≤ 0.428)
    (V0 : 1.8025e-6 * s06_r q ^ 20 * (0.37 / q) ≤ V)
    {X : ℝ} (XV : V / 0.396 ≤ X) (hY : 7.1 * X / q + V / (3 * X) ≤ Y) :
    16 / 9 < (16.45 / q - 49.65 + 32.29 * q) * Y ∧ 0 < 16.45 / q - 49.65 + 32.29 * q := by
  have qp : 0 < q := by linarith
  set x : ℝ := q - 0.4 with hx
  have x0 : 0 ≤ x := by linarith
  have Sp : ∀ t ∈ Icc (0.40:ℝ) 0.428, 2.59 ≤ 16.45 / t - 49.65 + 32.29 * t ∧ 16.45 / t - 49.65 + 32.29 * t ≤ 4.4 := by
    intro t ht
    have t0 : 0 < t := by linarith [ht.1]
    have e : 16.45 / t - 49.65 + 32.29 * t = (16.45 - 49.65 * t + 32.29 * t ^ 2) / t := by field_simp
    rw [e, le_div_iff₀ t0, div_le_iff₀ t0]
    constructor <;> nlinarith only [ht.1, ht.2]
  have Spos := (Sp q ⟨q0, q1⟩).1
  refine ⟨?_, by linarith⟩
  -- `D₁ = 7.1 V/(.396 q)` is above `.332 e^{26 x}`
  set E : ℝ → ℝ := fun t => 7.1 / 0.396 * (1.8025e-6 * s06_r t ^ 20 * (0.37 / t) / t) with hE
  have rp : ∀ t : ℝ, t ≤ 0.428 → 0 < s06_r t := fun t h => div_pos (by norm_num) (by linarith)
  have El : ∀ t ∈ Icc (0.40:ℝ) 0.428, log (E t)
      = log (7.1 / 0.396 * 1.8025e-6 * 0.37) + 20 * log (0.982 / (1.045 - t)) - 2 * log t := by
    intro t ht
    have t0 : 0 < t := by linarith [ht.1]
    have r0 := rp t ht.2
    have e : E t = (7.1 / 0.396 * 1.8025e-6 * 0.37) * s06_r t ^ 20 / t ^ 2 := by
      rw [hE]
      have := t0.ne'
      simp only
      field_simp
    rw [e, log_div (mul_ne_zero (by norm_num) (pow_ne_zero _ r0.ne')) (pow_ne_zero _ t0.ne'),
      log_mul (by norm_num) (pow_ne_zero _ r0.ne'), log_pow, log_pow]
    unfold s06_r; norm_num
  have Ep : ∀ t ∈ Icc (0.40:ℝ) 0.428, 0 < E t := by
    intro t ht
    have t0 : 0 < t := by linarith [ht.1]
    have r0 := rp t ht.2
    rw [hE]
    positivity
  have mono : log (E 0.4) + 26 * x ≤ log (E q) := by
    set f : ℝ → ℝ := fun t => 20 * log (0.982 / (1.045 - t)) - 2 * log t - 26 * t with hf
    have df : ∀ t ∈ Icc (0.40:ℝ) 0.428, HasDerivAt f (20 / (1.045 - t) - 2 / t - 26) t := by
      intro t ht
      have t0 : 0 < t := by linarith [ht.1]
      have Cq : 0 < 1.045 - t := by linarith [ht.2]
      have dr : HasDerivAt (fun q => log (0.982 / (1.045 - q))) (1 / (1.045 - t)) t := by
        have h := ((hasDerivAt_const t (0.982:ℝ)).div ((hasDerivAt_id t).const_sub 1.045) (by simpa using Cq.ne')).log
          (by simpa using (div_pos (by norm_num : (0:ℝ) < 0.982) Cq).ne')
        refine h.congr_deriv ?_
        simp only [id, Pi.div_apply]
        have := Cq.ne'
        field_simp
        ring
      have h := ((dr.const_mul 20).sub ((hasDerivAt_log t0.ne').const_mul 2)).sub ((hasDerivAt_id t).const_mul 26)
      refine h.congr_deriv ?_
      ring
    have m : MonotoneOn f (Icc 0.40 0.428) := by
      refine monotoneOn_of_deriv_nonneg (convex_Icc _ _)
        (fun t ht => (df t ht).continuousAt.continuousWithinAt)
        (fun t ht => (df t (interior_subset ht)).differentiableAt.differentiableWithinAt) (fun t ht => ?_)
      have h := interior_subset ht
      rw [(df t h).deriv]
      have t0 : 0 < t := by linarith [h.1]
      have Cq : 0 < 1.045 - t := by linarith [h.2]
      have a1 : 31 ≤ 20 / (1.045 - t) := by rw [le_div_iff₀ Cq]; linarith [h.1]
      have a2 : 2 / t ≤ 5 := by rw [div_le_iff₀ t0]; linarith [h.1]
      linarith
    have h := m (left_mem_Icc.2 (by norm_num)) ⟨q0, q1⟩ q0
    rw [El q ⟨q0, q1⟩, El 0.4 (by constructor <;> norm_num)]
    simp only [hf] at h
    have e : (0.40:ℝ) = 0.4 := by norm_num
    rw [e] at h
    linarith
  have E04 : 0.332 ≤ E 0.4 := by
    rw [hE]; unfold s06_r; norm_num
  have Eq : 0.332 * exp (26 * x) ≤ E q := by
    have h := exp_le_exp.2 mono
    rw [exp_add, exp_log (Ep 0.4 (by constructor <;> norm_num)), exp_log (Ep q ⟨q0, q1⟩)] at h
    exact (mul_le_mul_of_nonneg_right E04 (exp_pos _).le).trans h
  have Vp : 0 < V := by
    refine lt_of_lt_of_le ?_ V0
    have := rp q q1
    positivity
  have DE : E q ≤ 7.1 * V / (0.396 * q) := by
    have e : 7.1 * V / (0.396 * q) = 7.1 / 0.396 * (V / q) := by ring
    rw [e, hE]
    exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right V0 qp.le) (by norm_num)
  have D332 : 0.332 ≤ 7.1 * V / (0.396 * q) := by
    refine le_trans ?_ (Eq.trans DE)
    have := add_one_le_exp (26 * x)
    nlinarith only [this, x0]
  -- the middle expression increases above `V/.396`
  have step : 7.1 * V / (0.396 * q) + 0.132 ≤ 7.1 * X / q + V / (3 * X) := by
    set X0 : ℝ := V / 0.396 with hX0
    have X00 : 0 < X0 := div_pos Vp (by norm_num)
    have Xp : 0 < X := lt_of_lt_of_le X00 XV
    have e0 : 7.1 * V / (0.396 * q) + 0.132 = 7.1 * X0 / q + V / (3 * X0) := by
      rw [hX0]
      have := qp.ne'
      have := Vp.ne'
      field_simp
      ring
    rw [e0]
    have diff : 7.1 * X / q + V / (3 * X) - (7.1 * X0 / q + V / (3 * X0))
        = (X - X0) * (7.1 / q - V / (3 * X * X0)) := by
      have := qp.ne'
      have := Xp.ne'
      have := X00.ne'
      field_simp
      ring
    have pos : V / (3 * X * X0) ≤ 7.1 / q := by
      have h1 : V / (3 * X * X0) ≤ V / (3 * X0 * X0) :=
        div_le_div_of_nonneg_left Vp.le (by positivity)
          (mul_le_mul_of_nonneg_right (by linarith) X00.le)
      have h2 : V / (3 * X0 * X0) = 0.396 ^ 2 / (3 * V) := by
        rw [hX0]
        have := Vp.ne'
        field_simp
      have h3 : 0.396 ^ 2 / (3 * V) ≤ 7.1 / q := by
        rw [div_le_div_iff₀ (by linarith) qp]
        rw [le_div_iff₀ (by positivity)] at D332
        linarith
      linarith
    have := mul_nonneg (sub_nonneg.2 XV) (sub_nonneg.2 pos)
    linarith
  have Yb : 0.46 * exp (18 * x) ≤ Y := by
    have c := convexOn_exp.2 (mem_univ (26 * x)) (mem_univ (0:ℝ)) (show (0:ℝ) ≤ 332 / 464 by norm_num)
      (show (0:ℝ) ≤ 132 / 464 by norm_num) (by norm_num)
    simp only [smul_eq_mul, mul_zero, add_zero, exp_zero, mul_one] at c
    have c2 : exp (18 * x) ≤ exp (332 / 464 * (26 * x)) := exp_le_exp.2 (by linarith)
    have := exp_pos (18 * x)
    linarith
  -- `log S* + 18 x` is concave
  have main : 16 / 9 < (16.45 / q - 49.65 + 32.29 * q) * (0.46 * exp (18 * x)) := by
    set h : ℝ → ℝ := fun t => log (16.45 / t - 49.65 + 32.29 * t) + 18 * (t - 0.4) with hh
    have d1 : ∀ t ∈ Icc (0.40:ℝ) 0.428, HasDerivAt h
        ((-16.45 / t ^ 2 + 32.29) / (16.45 / t - 49.65 + 32.29 * t) + 18) t := by
      intro t ht
      have t0 : 0 < t := by linarith [ht.1]
      have S0 : 0 < 16.45 / t - 49.65 + 32.29 * t := by linarith [(Sp t ht).1]
      have dS : HasDerivAt (fun t => 16.45 / t - 49.65 + 32.29 * t) (-16.45 / t ^ 2 + 32.29) t := by
        have h := (((hasDerivAt_const t (16.45:ℝ)).div (hasDerivAt_id t) t0.ne').sub_const 49.65).add
          ((hasDerivAt_id t).const_mul 32.29)
        refine h.congr_deriv ?_
        simp only [id]; ring
      have h := (dS.log S0.ne').add (((hasDerivAt_id t).sub_const 0.4).const_mul 18)
      refine h.congr_deriv ?_
      ring
    have d2 : ∀ t ∈ Icc (0.40:ℝ) 0.428, HasDerivAt
        (fun t => (-16.45 / t ^ 2 + 32.29) / (16.45 / t - 49.65 + 32.29 * t) + 18)
        (((32.9 / t ^ 3) * (16.45 / t - 49.65 + 32.29 * t) - (-16.45 / t ^ 2 + 32.29) * (-16.45 / t ^ 2 + 32.29))
          / (16.45 / t - 49.65 + 32.29 * t) ^ 2) t := by
      intro t ht
      have t0 : 0 < t := by linarith [ht.1]
      have S0 : 0 < 16.45 / t - 49.65 + 32.29 * t := by linarith [(Sp t ht).1]
      have dS : HasDerivAt (fun t => 16.45 / t - 49.65 + 32.29 * t) (-16.45 / t ^ 2 + 32.29) t := by
        have h := (((hasDerivAt_const t (16.45:ℝ)).div (hasDerivAt_id t) t0.ne').sub_const 49.65).add
          ((hasDerivAt_id t).const_mul 32.29)
        refine h.congr_deriv ?_
        simp only [id]; ring
      have dS' : HasDerivAt (fun t => -16.45 / t ^ 2 + 32.29) (32.9 / t ^ 3) t := by
        have h := ((hasDerivAt_const t (-16.45:ℝ)).div (hasDerivAt_pow 2 t) (pow_ne_zero _ t0.ne')).add_const 32.29
        refine h.congr_deriv ?_
        have := t0.ne'
        norm_num; field_simp; ring
      exact (dS'.div dS S0.ne').add_const 18
    have cv : ConcaveOn ℝ (Icc 0.40 0.428) h := by
      refine concaveOn_of_hasDerivWithinAt2_nonpos (convex_Icc _ _)
        (fun t ht => (d1 t ht).continuousAt.continuousWithinAt)
        (fun t ht => (d1 t (interior_subset ht)).hasDerivWithinAt)
        (fun t ht => (d2 t (interior_subset ht)).hasDerivWithinAt) (fun t ht => ?_)
      have m := interior_subset ht
      have t0 : 0 < t := by linarith [m.1]
      obtain ⟨S1, S2⟩ := Sp t m
      refine div_nonpos_of_nonpos_of_nonneg ?_ (sq_nonneg _)
      have a1 : 32.9 / t ^ 3 ≤ 515 := by
        rw [div_le_iff₀ (pow_pos t0 _)]
        have := pow_le_pow_left₀ (by norm_num) m.1 3
        norm_num at this ⊢
        linarith
      have a2 : -16.45 / t ^ 2 + 32.29 ≤ -57 := by
        have : 89.29 ≤ 16.45 / t ^ 2 := by
          rw [le_div_iff₀ (pow_pos t0 _)]
          have := pow_le_pow_left₀ t0.le m.2 2
          norm_num at this ⊢
          linarith
        have e : -16.45 / t ^ 2 = -(16.45 / t ^ 2) := by ring
        linarith
      have a3 : 32.9 / t ^ 3 * (16.45 / t - 49.65 + 32.29 * t) ≤ 515 * 4.4 :=
        mul_le_mul a1 S2 (by linarith) (by norm_num)
      have a4 : 57 * 57 ≤ (-16.45 / t ^ 2 + 32.29) * (-16.45 / t ^ 2 + 32.29) := by
        have := mul_le_mul (show 57 ≤ -(-16.45 / t ^ 2 + 32.29) by linarith)
          (show 57 ≤ -(-16.45 / t ^ 2 + 32.29) by linarith) (by norm_num) (by linarith)
        linarith
      linarith
    -- the ends
    have lk : log (16 / 9) < log 0.46 + min (h 0.40) (h 0.428) := by
      have e1 : log (16 / 9) < log 0.46 + h 0.40 := by
        have v : h 0.40 = log (16.45 / 0.40 - 49.65 + 32.29 * 0.40) := by
          rw [hh]; norm_num
        rw [v, ← log_mul (by norm_num) (by norm_num)]
        exact log_lt_log (by norm_num) (by norm_num)
      have e2 : log (16 / 9) < log 0.46 + h 0.428 := by
        have v : h 0.428 = log (16.45 / 0.428 - 49.65 + 32.29 * 0.428) + 0.504 := by
          rw [hh]; norm_num
        rw [v, ← add_assoc, ← log_mul (by norm_num) (by norm_num)]
        have e4 : log (16 / 9) < log (0.46 * (16.45 / 0.428 - 49.65 + 32.29 * 0.428) * 1.65) := by
          exact log_lt_log (by norm_num) (by norm_num)
        have e5 : log (1.65:ℝ) ≤ 0.504 := by
          have e : log (1.65:ℝ) = log (33/20) := by norm_num
          have a := s06_lg (y := 33/20) (by norm_num)
          norm_num only at a
          linarith [a.2]
        rw [log_mul (by norm_num) (by norm_num : (1.65:ℝ) ≠ 0)] at e4
        linarith
      rcases min_choice (h 0.40) (h 0.428) with c | c <;> rw [c] <;> assumption
    have hq : min (h 0.40) (h 0.428) ≤ h q := by
      refine cv.ge_on_segment (left_mem_Icc.2 (by norm_num)) (right_mem_Icc.2 (by norm_num)) ?_
      rw [segment_eq_Icc (by norm_num)]; exact ⟨q0, q1⟩
    have Sq : 0 < 16.45 / q - 49.65 + 32.29 * q := by linarith
    have e : log ((16.45 / q - 49.65 + 32.29 * q) * (0.46 * exp (18 * x))) = log 0.46 + h q := by
      rw [log_mul Sq.ne' (mul_ne_zero (by norm_num) (exp_pos _).ne'), log_mul (by norm_num) (exp_pos _).ne',
        log_exp, hh, hx]
      ring
    have := exp_lt_exp.2 (lk.trans_le (by linarith : log 0.46 + min (h 0.40) (h 0.428) ≤ log 0.46 + h q))
    rw [← e, exp_log (by norm_num), exp_log (mul_pos Sq (mul_pos (by norm_num) (exp_pos _)))] at this
    exact this
  exact main.trans_le (mul_le_mul_of_nonneg_left Yb (by linarith))
end
end Smol1
