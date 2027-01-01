import Pos.S05a1
import Piece1.Scalar
/-! S05, UPPER-TILT (PAPER.md 7854-7986): helpers, the primitive H, the rows of §1. -/
open MeasureTheory Set Filter Topology Real Bio.smoluchowski_self_similar_uniqueness
namespace Smol1
noncomputable section

/-- minimum of two differentiable functions, each nonincreasing where it is the smaller -/
lemma s05_min_anti {f g f' g' : ℝ → ℝ} {x y : ℝ} (xy : x ≤ y) (df : ∀ t ∈ Icc x y, HasDerivAt f (f' t) t)
    (dg : ∀ t ∈ Icc x y, HasDerivAt g (g' t) t) (hf : ∀ t ∈ Ico x y, f t ≤ g t → f' t ≤ 0)
    (hg : ∀ t ∈ Ico x y, g t ≤ f t → g' t ≤ 0) : min (f y) (g y) ≤ min (f x) (g x) := by
  have key : ∀ t ∈ Icc x y, min (f t) (g t) ≤ min (f x) (g x) := by
    refine image_le_of_liminf_slope_right_le_deriv_boundary (f := fun t => min (f t) (g t))
      (B := fun _ => min (f x) (g x)) (B' := fun _ => 0) (a := x) (b := y) ?_ le_rfl continuousOn_const
      (fun t _ => hasDerivWithinAt_const _ _ _) ?_
    · exact fun t ht => (df t ht).continuousAt.continuousWithinAt.min (dg t ht).continuousAt.continuousWithinAt
    · intro t ht r r0
      have hm := Ico_subset_Icc_self ht
      have one : ∀ (F : ℝ → ℝ) (d : ℝ), HasDerivAt F d t → d ≤ 0 → min (f t) (g t) = F t →
          (∀ z, min (f z) (g z) ≤ F z) → ∃ᶠ z in 𝓝[>] t, slope (fun t => min (f t) (g t)) t z < r := by
        intro F d hF d0 e le
        have h1 := (hasDerivAt_iff_tendsto_slope.1 hF).mono_left
          (nhdsWithin_mono t (fun z (hz : t < z) => ne_of_gt hz))
        have h2 : ∀ᶠ z in 𝓝[>] t, slope F t z < r := h1.eventually (gt_mem_nhds (lt_of_le_of_lt d0 r0))
        refine (h2.and self_mem_nhdsWithin).frequently.mono fun z hz => ?_
        obtain ⟨hz1, hz2⟩ := hz
        have tz : 0 < z - t := sub_pos.2 hz2
        refine lt_of_le_of_lt ?_ hz1
        rw [slope_def_field, slope_def_field, e]
        exact div_le_div_of_nonneg_right (sub_le_sub_right (le z) _) tz.le
      rcases le_total (f t) (g t) with c | c
      · exact one f (f' t) (df t hm) (hf t ht c) (min_eq_left c) fun z => min_le_left _ _
      · exact one g (g' t) (dg t hm) (hg t ht c) (min_eq_right c) fun z => min_le_right _ _
  exact key y ⟨xy, le_rfl⟩

/-! ## the primitive `H` of `(Z - n)/P` -/
def s05_Hlo (n b z : ℝ) : ℝ := ∫ v in (n / 1.17)..z, (max n ((1 + 1.21 * b) * v) - n) / v
def s05_H2 (n b z : ℝ) : ℝ := s05_Hlo n b 0.1 + ((1 + 0.54 * b) * z - n * log z) - ((1 + 0.54 * b) * 0.1 - n * log 0.1)

lemma s05_Hint {n b x y : ℝ} (x0 : 0 < x) (y0 : 0 < y) :
    IntervalIntegrable (fun v => (max n ((1 + 1.21 * b) * v) - n) / v) volume x y := by
  refine ContinuousOn.intervalIntegrable (ContinuousOn.div (by fun_prop) continuousOn_id fun v hv => ?_)
  exact (lt_of_lt_of_le (lt_min x0 y0) hv.1).ne'

lemma s05_dHlo {n b z : ℝ} (n0 : 0 < n) (z0 : 0 < z) :
    HasDerivAt (s05_Hlo n b) ((max n ((1 + 1.21 * b) * z) - n) / z) z := by
  have p0 : 0 < n / 1.17 := by positivity
  have co : ContinuousOn (fun v => (max n ((1 + 1.21 * b) * v) - n) / v) (Ioi 0) :=
    ContinuousOn.div (by fun_prop) continuousOn_id fun v (hv : 0 < v) => hv.ne'
  exact intervalIntegral.integral_hasDerivAt_right (s05_Hint p0 z0)
    (co.stronglyMeasurableAtFilter isOpen_Ioi z z0) (co.continuousAt (Ioi_mem_nhds z0))

lemma s05_dH2 {n b z : ℝ} (z0 : 0 < z) : HasDerivAt (s05_H2 n b) (1 + 0.54 * b - n / z) z := by
  have h := (((hasDerivAt_id z).const_mul (1 + 0.54 * b)).sub ((hasDerivAt_log z0.ne').const_mul n))
  refine ((h.const_add (s05_Hlo n b 0.1)).sub_const ((1 + 0.54 * b) * 0.1 - n * log 0.1)).congr_deriv ?_
  rw [mul_one, div_eq_mul_inv]

lemma s05_Hlo0 (n b : ℝ) : s05_Hlo n b (n / 1.17) = 0 := intervalIntegral.integral_same

lemma s05_Hdiff {n b x y : ℝ} (n0 : 0 < n) (b0 : 0 < b) (x0 : 0 < x) (xy : x < y) :
    s05_Hlo n b x - s05_H2 n b x < s05_Hlo n b y - s05_H2 n b y := by
  have d : ∀ z, 0 < z → HasDerivAt (fun z => s05_Hlo n b z - s05_H2 n b z)
      ((max n ((1 + 1.21 * b) * z) - n) / z - (1 + 0.54 * b - n / z)) z := fun z z0 =>
    (s05_dHlo n0 z0).sub (s05_dH2 z0)
  have m : StrictMonoOn (fun z => s05_Hlo n b z - s05_H2 n b z) (Ioi 0) := by
    refine strictMonoOn_of_hasDerivWithinAt_pos (convex_Ioi 0) (fun z hz => (d z hz).continuousAt.continuousWithinAt)
      (fun z hz => (d z (by rw [interior_Ioi] at hz; exact hz)).hasDerivWithinAt) fun z hz => ?_
    rw [interior_Ioi] at hz
    have z0 : 0 < z := hz
    have e : (max n ((1 + 1.21 * b) * z) - n) / z - (1 + 0.54 * b - n / z)
        = (max n ((1 + 1.21 * b) * z) - (1 + 0.54 * b) * z) / z := by field_simp; ring
    rw [e]
    refine div_pos ?_ z0
    have := le_max_right n ((1 + 1.21 * b) * z)
    nlinarith [mul_pos b0 z0]
  exact m x0 (x0.trans xy) xy

lemma s05_Hmono {n b x y : ℝ} (n0 : 0 < n) (x0 : 0 < x) (xy : x ≤ y) : s05_Hlo n b x ≤ s05_Hlo n b y := by
  have m : MonotoneOn (s05_Hlo n b) (Ioi 0) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ioi 0)
      (fun z hz => (s05_dHlo n0 hz).continuousAt.continuousWithinAt)
      (fun z hz => (s05_dHlo n0 (by rw [interior_Ioi] at hz; exact hz)).hasDerivWithinAt) fun z hz => ?_
    rw [interior_Ioi] at hz
    exact div_nonneg (sub_nonneg.2 (le_max_left _ _)) (le_of_lt hz)
  exact m x0 (x0.trans_le xy) xy

lemma s05_H2mono {n b x y : ℝ} (n0 : 0 ≤ n) (n1 : n ≤ 0.05) (b0 : 0 ≤ b) (x0 : 0.1 ≤ x) (xy : x ≤ y) :
    s05_H2 n b x ≤ s05_H2 n b y := by
  have m : MonotoneOn (s05_H2 n b) (Ici 0.1) := by
    have p : ∀ z : ℝ, z ∈ Ici (0.1:ℝ) → 0 < z := fun z (hz : 0.1 ≤ z) => by linarith
    refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici _)
      (fun z hz => (s05_dH2 (p z hz)).continuousAt.continuousWithinAt)
      (fun z hz => (s05_dH2 (p z (interior_subset hz))).hasDerivWithinAt) fun z hz => ?_
    have hz' : (0.1:ℝ) ≤ z := interior_subset hz
    have : n / z ≤ 1 := (div_le_one (p z hz')).2 (by linarith)
    linarith
  exact m x0 (x0.trans xy) xy

/-- closed form of `H(M)` -/
lemma s05_Hval {n b M : ℝ} (n0 : 0 < n) (n1 : n ≤ 0.05) (b0 : 0 < b) (b1 : b ≤ 0.05) (M0 : 0 < M) :
    s05_H2 n b M + n - n * log (n / 1.17)
      = M * (1 + 0.54 * b) + 0.067 * b - n * log M + n * log (1.17 / (1 + 1.21 * b)) := by
  obtain ⟨k, hk⟩ : ∃ y, y = 1 + 1.21 * b := ⟨_, rfl⟩
  have k1 : 1 < k := by linarith
  have k2 : k ≤ 1.0605 := by linarith
  have k0 : 0 < k := by linarith
  have v0 : 0 < n / k := div_pos n0 k0
  have pv : n / 1.17 ≤ n / k := div_le_div_of_nonneg_left n0.le k0 (by linarith)
  have v1 : n / k ≤ 0.1 := by rw [div_le_iff₀ k0]; linarith
  have p0 : 0 < n / 1.17 := by positivity
  have e : s05_Hlo n b 0.1 = k * (0.1 - n / k) - n * (log 0.1 - log (n / k)) := by
    unfold s05_Hlo
    rw [← intervalIntegral.integral_add_adjacent_intervals (s05_Hint p0 v0) (s05_Hint v0 (by norm_num))]
    have z : ∫ v in (n / 1.17)..(n / k), (max n ((1 + 1.21 * b) * v) - n) / v = 0 := by
      rw [intervalIntegral.integral_congr (g := fun _ => (0:ℝ)) fun v hv => ?_, intervalIntegral.integral_zero]
      rw [uIcc_of_le pv] at hv
      have h := (le_div_iff₀ k0).1 hv.2
      simp only []
      rw [max_eq_left (by rw [← hk]; linarith), sub_self, zero_div]
    have z2 : ∫ v in (n / k)..(0.1:ℝ), (max n ((1 + 1.21 * b) * v) - n) / v = ∫ v in (n / k)..(0.1:ℝ), (k - n * v⁻¹) := by
      refine intervalIntegral.integral_congr fun v hv => ?_
      rw [uIcc_of_le v1] at hv
      have h := (div_le_iff₀ k0).1 hv.1
      have vp : 0 < v := v0.trans_le hv.1
      beta_reduce
      rw [max_eq_right (by rw [← hk]; linarith), ← hk]
      field_simp
    have ii : IntervalIntegrable (fun v : ℝ => n * v⁻¹) volume (n / k) 0.1 := by
      refine (ContinuousOn.intervalIntegrable (ContinuousOn.mul continuousOn_const
        (continuousOn_inv₀.mono fun v hv => ?_)))
      exact (lt_of_lt_of_le (lt_min v0 (by norm_num)) hv.1).ne'
    rw [z, z2, zero_add, intervalIntegral.integral_sub intervalIntegrable_const ii,
      intervalIntegral.integral_const, intervalIntegral.integral_const_mul,
      integral_inv_of_pos v0 (by norm_num), log_div (by norm_num) v0.ne', smul_eq_mul]
    ring
  unfold s05_H2
  rw [e, ← hk, log_div n0.ne' k0.ne', log_div n0.ne' (by norm_num), log_div (by norm_num) k0.ne']
  have : k * (0.1 - n / k) = k * 0.1 - n := by field_simp
  rw [this, hk]; ring

/-! ## profile bounds used on the fall -/
lemma s05_pn {n r P : ℝ} (n0 : 0 < n) (n1 : n ≤ 0.05) (r0 : 0 ≤ r) (r1 : r ≤ n / (1 - n)) (hP : n / 1.17 ≤ P) :
    0.847 ≤ P ^ r := by
  have p0 : 0 < n / 1.17 := by positivity
  have h1 : (n / 1.17) ^ (n / (1 - n)) ≤ (n / 1.17) ^ r :=
    rpow_le_rpow_of_exponent_ge p0 (by rw [div_le_one (by norm_num)]; linarith) r1
  have h2 : (n / 1.17) ^ r ≤ P ^ r := rpow_le_rpow p0.le hP r0
  have h3 : 0.847 ≤ (n / 1.17) ^ (n / (1 - n)) := by
    rw [rpow_def_of_pos p0, ← log_le_iff_le_exp (by norm_num)]
    have l1 : log (0.847:ℝ) ≤ -0.16604 := by
      have e : log (0.847:ℝ) = log (1 - 0.153) := by norm_num
      have h := (s05_lg (x := 0.153) (by norm_num) (by norm_num) 6).2
      norm_num [Finset.sum_range_succ] at h e ⊢; linarith
    have l2 : -3.153 ≤ log (0.05 / 1.17) := by
      have e : log (0.05 / 1.17 : ℝ) = log 0.05 - log (1 - -0.17) := by
        rw [log_div (by norm_num) (by norm_num)]; norm_num
      have h : log (1.17:ℝ) ≤ 0.1571 := by
        have e2 : log (1.17:ℝ) = -log (1 - 17 / 117) := by rw [← log_inv]; norm_num
        have h := (s05_lg (x := 17/117) (by norm_num) (by norm_num) 6).1
        norm_num [Finset.sum_range_succ] at h e2; linarith
      rw [log_div (by norm_num) (by norm_num)]; linarith [s05_l005.1]
    have l3 : 0.05 * log (0.05 / 1.17) ≤ n * log (n / 1.17) := by
      have t := s05_xlog (x := n) (y := 0.05) n0 (by norm_num)
      have hl : log n ≤ log 0.05 := log_le_log n0 n1
      have e1 : log (n / 1.17) = log n - log 1.17 := log_div n0.ne' (by norm_num)
      have e2 : log (0.05 / 1.17 : ℝ) = log 0.05 - log 1.17 := log_div (by norm_num) (by norm_num)
      have l17 : 0 ≤ log (1.17:ℝ) := log_nonneg (by norm_num)
      have neg : log (0.05:ℝ) - log 1.17 + 1 ≤ 0 := by linarith [s05_l005.2]
      have := mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.2 n1) neg
      rw [e1, e2]; linarith
    have e : log (n / 1.17) * (n / (1 - n)) = n * log (n / 1.17) / (1 - n) := by ring
    rw [e, le_div_iff₀ (by linarith)]
    have h4 : -0.15765 ≤ n * log (n / 1.17) := by linarith
    have h5 : log (0.847:ℝ) * (1 - n) ≤ -0.16604 * 0.95 :=
      (mul_le_mul_of_nonneg_right l1 (by linarith)).trans (by linarith)
    linarith
  linarith

lemma s05_Pr {P r r1 L : ℝ} (P0 : 0 < P) (P1 : P ≤ 1) (r0 : r ≤ r1) (h : L ≤ P ^ r1) : L ≤ P ^ r :=
  h.trans (rpow_le_rpow_of_exponent_ge P0 P1 r0)

lemma s05_root {x c : ℝ} (x0 : 0 ≤ x) (c0 : 0 ≤ c) (h : c ^ 19 ≤ x) : c ≤ x ^ (1 / 19 : ℝ) := by
  have := rpow_le_rpow (pow_nonneg c0 19) h (show (0:ℝ) ≤ 1 / 19 by norm_num)
  rwa [show (1 / 19 : ℝ) = ((19:ℕ):ℝ)⁻¹ by norm_num, pow_rpow_inv_natCast c0 (by norm_num),
    ← show (1 / 19 : ℝ) = ((19:ℕ):ℝ)⁻¹ by norm_num] at this

lemma s05_Mb {x b y : ℝ} (x0 : 0 < x) (b0 : 0 ≤ b) (hx : log x ≤ y) (y0 : 0 ≤ y) (yb : y * b ≤ 1) :
    x ^ b ≤ 1 + y * b + (y * b) ^ 2 := by
  rw [rpow_def_of_pos x0]
  have h1 : exp (log x * b) ≤ exp (y * b) := exp_le_exp.2 (mul_le_mul_of_nonneg_right hx b0)
  have h2 := abs_exp_sub_one_sub_id_le (x := y * b) (by rw [abs_of_nonneg (mul_nonneg y0 b0)]; exact yb)
  have := (le_abs_self _).trans h2
  linarith

/-- the scalar facts of the three rows of §1: `y < 1.36` and `F'` sign -/
structure s05_Row (n b P q w J g Z : ℝ) : Prop where
  Zn : n ≤ Z
  gF : g < 1.36 * (q * (1 - w))
  der : (Z - n) * (g - 1.36 * (q * (1 - w))) + (b - 1.36 * (q * (1 - w))) * (J - Z) ≤ 0

set_option maxHeartbeats 400000 in
lemma s05_row1 {n b P q w g R y J Mb : ℝ} (n0 : 0 < n) (n1 : n ≤ 0.05) (b0 : 0 < b) (bn : b < n)
    (hP : n / 1.17 ≤ P) (PM : P ≤ 0.606 - 2.38 * b) (q0 : 0 < q) (w0 : 0 < w) (wP : w ≤ 1.17 * P) (g0 : 0 ≤ g)
    (hF : q * (1 - w) ≤ b / 1.36) (hw1 : w < 1) (hg : g = R * (1 - w)) (hR : R = y * q) (hJ : J = P * Mb * (1 + R))
    (hy : ∀ c, 0 < c → c ≤ P ^ (n / (1 - b)) - q → y ≤ 1 / c)
    (hMb : q < 1 → Mb ≤ ((1 + 1.072 * P) / (1 - q)) ^ b) (y0 : 0 ≤ y) (Mb0 : 0 ≤ Mb) 
    (P10 : P ≤ 0.1) :
    s05_Row n b P q w J g (max n ((1 + 1.21 * b) * P)) := by
  have b1 : b ≤ 0.05 := by linarith
  have m0 : 0 < 1 - b := by linarith
  have P0 : 0 < P := lt_of_lt_of_le (by positivity) hP
  have P1 : P ≤ 1 := by linarith
  have r0 : 0 ≤ n / (1 - b) := div_nonneg n0.le m0.le
  have r19 : n / (1 - b) ≤ 1 / 19 := by rw [div_le_iff₀ m0]; linarith
  have rn : n / (1 - b) ≤ n / (1 - n) := div_le_div_of_nonneg_left n0.le (by linarith) (by linarith)
  obtain ⟨F, hFd⟩ : ∃ z, z = q * (1 - w) := ⟨_, rfl⟩
  rw [← hFd] at hF
  rw [le_div_iff₀ (by norm_num)] at hF
  have F0 : 0 < F := hFd ▸ mul_pos q0 (by linarith)
  have gy : g = y * F := by rw [hg, hR, hFd]; ring
  have FF : F ≤ 0.03677 := by linarith
  -- common end of rows with `F` bounded
  have bF : 1.36 * F ≤ b := by linarith
  have yq : 0 ≤ y * q := mul_nonneg y0 q0.le
  have fin : ∀ Z k : ℝ, y ≤ k → k < 1.36 → n ≤ Z → J ≤ Z → s05_Row n b P q w J g Z := by
    intro Z k yk k1 Zn JZ
    have gF : g < 1.36 * F := by rw [gy]; exact mul_lt_mul_of_pos_right (by linarith) F0
    refine ⟨Zn, hFd ▸ gF, ?_⟩
    rw [← hFd]
    have a1 := mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.2 Zn) (show g - 1.36 * F ≤ 0 by linarith)
    have a2 := mul_nonpos_of_nonneg_of_nonpos (show 0 ≤ b - 1.36 * F by linarith) (show J - Z ≤ 0 by linarith)
    linarith
  have Jb : ∀ M : ℝ, Mb ≤ M → J ≤ P * (M * (1 + y * q)) := by
    intro M h
    rw [hJ, hR, mul_assoc]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h (by linarith)) P0.le
  have q42 : q ≤ 0.042 := by
    have h : q * 0.883 ≤ F := hFd ▸ mul_le_mul_of_nonneg_left (by linarith) q0.le
    linarith
  have Pr847 : 0.847 ≤ P ^ (n / (1 - b)) := s05_pn n0 n1 r0 rn hP
  have y1 : y ≤ 1.245 := by
    have := hy 0.805 (by norm_num) (by linarith)
    exact this.trans (by norm_num)
  have M1 : Mb ≤ 1 + 0.15 * b := by
    refine (hMb (by linarith)).trans ?_
    have x0 : 0 < (1 + 1.072 * P) / (1 - q) := div_pos (by linarith) (by linarith)
    have xu : (1 + 1.072 * P) / (1 - q) ≤ 1.156 := by rw [div_le_iff₀ (by linarith)]; linarith
    have lx : log ((1 + 1.072 * P) / (1 - q)) ≤ 0.146 := by
      refine (log_le_log x0 xu).trans ?_
      have e : log (1.156:ℝ) = -log (1 - 39 / 289) := by rw [← log_inv]; norm_num
      have h := (s05_lg (x := 39/289) (by norm_num) (by norm_num) 5).1
      norm_num [Finset.sum_range_succ] at h e ⊢; linarith
    refine (s05_Mb x0 b0.le lx (by norm_num) (by linarith)).trans ?_
    nlinarith
  refine fin _ 1.245 y1 (by norm_num) (le_max_left _ _) ?_
  refine le_trans ?_ (le_max_right _ _)
  refine (Jb _ M1).trans ?_
  rw [mul_comm (1 + 1.21 * b) P]
  refine mul_le_mul_of_nonneg_left ?_ P0.le
  have qb : q ≤ 0.8328 * b := by
    have h : q * 0.883 ≤ F := hFd ▸ mul_le_mul_of_nonneg_left (by linarith) q0.le
    linarith
  have h : y * q ≤ 1.037 * b := (mul_le_mul y1 qb q0.le (by norm_num)).trans (by linarith)
  have := mul_le_mul_of_nonneg_left h (show 0 ≤ 1 + 0.15 * b by linarith)
  nlinarith
set_option maxHeartbeats 400000 in
lemma s05_row2 {n b P q w g R y J Mb : ℝ} (n0 : 0 < n) (n1 : n ≤ 0.05) (b0 : 0 < b) (bn : b < n)
    (hP : n / 1.17 ≤ P) (PM : P ≤ 0.606 - 2.38 * b) (q0 : 0 < q) (w0 : 0 < w) (wP : w ≤ 1.17 * P) (g0 : 0 ≤ g)
    (hF : q * (1 - w) ≤ b / 1.36) (hw1 : w < 1) (hg : g = R * (1 - w)) (hR : R = y * q) (hJ : J = P * Mb * (1 + R))
    (hy : ∀ c, 0 < c → c ≤ P ^ (n / (1 - b)) - q → y ≤ 1 / c)
    (hMb : q < 1 → Mb ≤ ((1 + 1.072 * P) / (1 - q)) ^ b) (y0 : 0 ≤ y) (Mb0 : 0 ≤ Mb) 
    (P10 : 0.1 ≤ P) (P3 : P ≤ 0.3) :
    s05_Row n b P q w J g ((1 + 0.54 * b) * P) := by
  have b1 : b ≤ 0.05 := by linarith
  have m0 : 0 < 1 - b := by linarith
  have P0 : 0 < P := lt_of_lt_of_le (by positivity) hP
  have P1 : P ≤ 1 := by linarith
  have r0 : 0 ≤ n / (1 - b) := div_nonneg n0.le m0.le
  have r19 : n / (1 - b) ≤ 1 / 19 := by rw [div_le_iff₀ m0]; linarith
  have rn : n / (1 - b) ≤ n / (1 - n) := div_le_div_of_nonneg_left n0.le (by linarith) (by linarith)
  obtain ⟨F, hFd⟩ : ∃ z, z = q * (1 - w) := ⟨_, rfl⟩
  rw [← hFd] at hF
  rw [le_div_iff₀ (by norm_num)] at hF
  have F0 : 0 < F := hFd ▸ mul_pos q0 (by linarith)
  have gy : g = y * F := by rw [hg, hR, hFd]; ring
  have FF : F ≤ 0.03677 := by linarith
  -- common end of rows with `F` bounded
  have bF : 1.36 * F ≤ b := by linarith
  have yq : 0 ≤ y * q := mul_nonneg y0 q0.le
  have fin : ∀ Z k : ℝ, y ≤ k → k < 1.36 → n ≤ Z → J ≤ Z → s05_Row n b P q w J g Z := by
    intro Z k yk k1 Zn JZ
    have gF : g < 1.36 * F := by rw [gy]; exact mul_lt_mul_of_pos_right (by linarith) F0
    refine ⟨Zn, hFd ▸ gF, ?_⟩
    rw [← hFd]
    have a1 := mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.2 Zn) (show g - 1.36 * F ≤ 0 by linarith)
    have a2 := mul_nonpos_of_nonneg_of_nonpos (show 0 ≤ b - 1.36 * F by linarith) (show J - Z ≤ 0 by linarith)
    linarith
  have Jb : ∀ M : ℝ, Mb ≤ M → J ≤ P * (M * (1 + y * q)) := by
    intro M h
    rw [hJ, hR, mul_assoc]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h (by linarith)) P0.le
  have Zn : n ≤ (1 + 0.54 * b) * P := by nlinarith [mul_nonneg b0.le P0.le]
  have qF : q * 0.649 ≤ F := hFd ▸ mul_le_mul_of_nonneg_left (by linarith) q0.le
  have q57 : q ≤ 0.057 := by linarith
  have Pr885 : 0.885 ≤ P ^ (n / (1 - b)) :=
    s05_Pr P0 P1 r19 (s05_root P0.le (by norm_num) (le_trans (by norm_num) P10))
  have y1 : y ≤ 1.21 := by
    have := hy 0.828 (by norm_num) (by linarith)
    exact this.trans (by norm_num)
  have M1 : Mb ≤ 1 + 0.36 * b := by
    refine (hMb (by linarith)).trans ?_
    have x0 : 0 < (1 + 1.072 * P) / (1 - q) := div_pos (by linarith) (by linarith)
    have xu : (1 + 1.072 * P) / (1 - q) ≤ 1.402 := by rw [div_le_iff₀ (by linarith)]; linarith
    have lx : log ((1 + 1.072 * P) / (1 - q)) ≤ 0.34 := by
      refine (log_le_log x0 xu).trans ?_
      have e : log (1.402:ℝ) = -log (1 - 201 / 701) := by rw [← log_inv]; norm_num
      have h := (s05_lg (x := 201/701) (by norm_num) (by norm_num) 8).1
      norm_num [Finset.sum_range_succ] at h e ⊢; linarith
    refine (s05_Mb x0 b0.le lx (by norm_num) (by linarith)).trans ?_
    nlinarith
  have gF : g < 1.36 * F := by rw [gy]; exact mul_lt_mul_of_pos_right (by linarith) F0
  refine ⟨Zn, hFd ▸ gF, ?_⟩
  rw [← hFd]
  have yqF : y * q ≤ 1.8645 * F := by
    have := mul_le_mul y1 (show q ≤ 1.5409 * F by linarith only [qF, F0]) q0.le (by norm_num : (0:ℝ) ≤ 1.21)
    linarith
  have JZ : J - (1 + 0.54 * b) * P ≤ P * (1.91 * F - 0.18 * b) := by
    have h1 := Jb _ M1
    have h2 := mul_le_mul_of_nonneg_left yqF (show 0 ≤ 1 + 0.36 * b by linarith)
    have h3 : (1 + 0.36 * b) * (1 + y * q) ≤ 1 + 0.36 * b + 1.91 * F := by
      nlinarith [mul_le_mul_of_nonneg_right b1 F0.le]
    have := mul_le_mul_of_nonneg_left h3 P0.le
    linarith
  have c0 : 0 ≤ b - 1.36 * F := by linarith
  have a2 := mul_le_mul_of_nonneg_left JZ c0
  have sq : (b - 1.36 * F) * (1.91 * F - 0.18 * b) ≤ 0.8 * b * F := by
    nlinarith [sq_nonneg (F - 0.26076 * b), sq_nonneg b]
  have a3 := mul_le_mul_of_nonneg_left sq P0.le
  have a4 : (1 + 0.54 * b) * P - n ≥ 0.5 * P := by nlinarith [mul_nonneg b0.le P0.le]
  have a5 : g - 1.36 * F ≤ -(0.15 * F) := by
    rw [gy]
    have := mul_le_mul_of_nonneg_right y1 F0.le
    linarith
  have a6 := mul_le_mul_of_nonneg_left a5 (sub_nonneg.2 Zn)
  have a7 := mul_le_mul_of_nonneg_right a4 (show 0 ≤ 0.15 * F by positivity)
  have PF := mul_pos P0 F0
  have := mul_le_mul_of_nonneg_right (show 0.8 * b ≤ 0.04 by linarith) PF.le
  linarith
set_option maxHeartbeats 400000 in
lemma s05_row3 {n b P q w g R y J Mb : ℝ} (n0 : 0 < n) (n1 : n ≤ 0.05) (b0 : 0 < b) (bn : b < n)
    (hP : n / 1.17 ≤ P) (PM : P ≤ 0.606 - 2.38 * b) (q0 : 0 < q) (w0 : 0 < w) (wP : w ≤ 1.17 * P) (g0 : 0 ≤ g)
    (hF : q * (1 - w) ≤ b / 1.36) (hw1 : w < 1) (hg : g = R * (1 - w)) (hR : R = y * q) (hJ : J = P * Mb * (1 + R))
    (hy : ∀ c, 0 < c → c ≤ P ^ (n / (1 - b)) - q → y ≤ 1 / c)
    (hMb : q < 1 → Mb ≤ ((1 + 1.072 * P) / (1 - q)) ^ b) (y0 : 0 ≤ y) (Mb0 : 0 ≤ Mb) 
    (P10 : 0.1 ≤ P) (P3 : 0.3 ≤ P) :
    s05_Row n b P q w J g ((1 + 0.54 * b) * P) := by
  have b1 : b ≤ 0.05 := by linarith
  have m0 : 0 < 1 - b := by linarith
  have P0 : 0 < P := lt_of_lt_of_le (by positivity) hP
  have P1 : P ≤ 1 := by linarith
  have r0 : 0 ≤ n / (1 - b) := div_nonneg n0.le m0.le
  have r19 : n / (1 - b) ≤ 1 / 19 := by rw [div_le_iff₀ m0]; linarith
  have rn : n / (1 - b) ≤ n / (1 - n) := div_le_div_of_nonneg_left n0.le (by linarith) (by linarith)
  obtain ⟨F, hFd⟩ : ∃ z, z = q * (1 - w) := ⟨_, rfl⟩
  rw [← hFd] at hF
  rw [le_div_iff₀ (by norm_num)] at hF
  have F0 : 0 < F := hFd ▸ mul_pos q0 (by linarith)
  have gy : g = y * F := by rw [hg, hR, hFd]; ring
  have FF : F ≤ 0.03677 := by linarith
  -- common end of rows with `F` bounded
  have bF : 1.36 * F ≤ b := by linarith
  have yq : 0 ≤ y * q := mul_nonneg y0 q0.le
  have fin : ∀ Z k : ℝ, y ≤ k → k < 1.36 → n ≤ Z → J ≤ Z → s05_Row n b P q w J g Z := by
    intro Z k yk k1 Zn JZ
    have gF : g < 1.36 * F := by rw [gy]; exact mul_lt_mul_of_pos_right (by linarith) F0
    refine ⟨Zn, hFd ▸ gF, ?_⟩
    rw [← hFd]
    have a1 := mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.2 Zn) (show g - 1.36 * F ≤ 0 by linarith)
    have a2 := mul_nonpos_of_nonneg_of_nonpos (show 0 ≤ b - 1.36 * F by linarith) (show J - Z ≤ 0 by linarith)
    linarith
  have Jb : ∀ M : ℝ, Mb ≤ M → J ≤ P * (M * (1 + y * q)) := by
    intro M h
    rw [hJ, hR, mul_assoc]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h (by linarith)) P0.le
  have Zn : n ≤ (1 + 0.54 * b) * P := by nlinarith [mul_nonneg b0.le P0.le]
  obtain ⟨c, hc⟩ : ∃ z, z = 0.29098 + 2.7846 * b := ⟨_, rfl⟩
  have cl : 0.29 ≤ c := by linarith
  have c0 : 0 < c := by linarith
  have wc : c ≤ 1 - w := by linarith
  have qF : q * c ≤ F := hFd ▸ mul_le_mul_of_nonneg_left wc q0.le
  have bc : b ≤ 0.11623 * c := by linarith
  have q86 : q ≤ 0.086 := by
    have h : q * c ≤ 0.086 * c := by linarith
    exact le_of_mul_le_mul_right h c0
  have Pr938 : 0.938 ≤ P ^ (n / (1 - b)) :=
    s05_Pr P0 P1 r19 (s05_root P0.le (by norm_num) (le_trans (by norm_num) P3))
  have y1 : y ≤ 1.175 := by
    have := hy 0.852 (by norm_num) (by linarith)
    exact this.trans (by norm_num)
  have M1 : Mb ≤ 1 + 0.54 * b := by
    refine (hMb (by linarith)).trans ?_
    have x0 : 0 < (1 + 1.072 * P) / (1 - q) := div_pos (by linarith) (by linarith)
    have qc : q * (1.36 * c) ≤ b := by linarith
    have xu : (1 + 1.072 * P) / (1 - q) ≤ 1.68 := by
      rw [div_le_iff₀ (by linarith)]
      have h1 : 1 + 1.072 * P ≤ 1.649632 - 2.55136 * b := by linarith
      have h2 : (1.649632 - 2.55136 * b) * (1.36 * c) ≤ 1.68 * (1.36 * c - b) := by
        rw [hc]; nlinarith [sq_nonneg (b - 0.02874)]
      have h3 : 1.68 * (1.36 * c - b) ≤ 1.68 * (1 - q) * (1.36 * c) := by linarith
      have := le_of_mul_le_mul_right (h2.trans h3) (show 0 < 1.36 * c by linarith)
      linarith
    have lx : log ((1 + 1.072 * P) / (1 - q)) ≤ 0.519 := by
      refine (log_le_log x0 xu).trans ?_
      have e : log (1.68:ℝ) = -log (1 - 17 / 42) := by rw [← log_inv]; norm_num
      have h := (s05_lg (x := 17/42) (by norm_num) (by norm_num) 12).1
      norm_num [Finset.sum_range_succ] at h e ⊢; linarith
    refine (s05_Mb x0 b0.le lx (by norm_num) (by linarith)).trans ?_
    nlinarith
  have gF : g < 1.36 * F := by rw [gy]; exact mul_lt_mul_of_pos_right (by linarith) F0
  refine ⟨Zn, hFd ▸ gF, ?_⟩
  rw [← hFd]
  have yqF : y * q * c ≤ 1.175 * F := by
    have := mul_le_mul y1 qF (mul_nonneg q0.le c0.le) (by norm_num : (0:ℝ) ≤ 1.175)
    linarith
  have JZ : (J - (1 + 0.54 * b) * P) * c ≤ P * (1.21 * F) := by
    have h1 := Jb _ M1
    have h3 : (1 + 0.54 * b) * (y * q * c) ≤ 1.21 * F := by
      have := mul_le_mul (show 1 + 0.54 * b ≤ 1.027 by linarith) yqF (mul_nonneg yq c0.le) (by norm_num : (0:ℝ) ≤ 1.027)
      linarith
    have h4 := mul_le_mul_of_nonneg_left h3 P0.le
    have h5 := mul_le_mul_of_nonneg_right h1 c0.le
    linarith
  have c1 : 0 ≤ b - 1.36 * F := by linarith
  have a2 : (b - 1.36 * F) * (J - (1 + 0.54 * b) * P) ≤ b * (P * (1.21 * F)) / c := by
    rw [le_div_iff₀ c0]
    have h := mul_le_mul_of_nonneg_left JZ c1
    have h2 := mul_le_mul_of_nonneg_right (show b - 1.36 * F ≤ b by linarith)
      (show 0 ≤ P * (1.21 * F) by positivity)
    linarith
  have a2' : b * (P * (1.21 * F)) / c ≤ 0.141 * (P * F) := by
    rw [div_le_iff₀ c0]
    have := mul_le_mul_of_nonneg_right bc (mul_pos P0 F0).le
    have := mul_nonneg (mul_pos P0 F0).le c0.le
    linarith
  have a4 : (1 + 0.54 * b) * P - n ≥ 0.83 * P := by nlinarith [mul_nonneg b0.le P0.le]
  have a5 : g - 1.36 * F ≤ -(0.185 * F) := by
    rw [gy]
    have := mul_le_mul_of_nonneg_right y1 F0.le
    linarith
  have a6 := mul_le_mul_of_nonneg_left a5 (sub_nonneg.2 Zn)
  have a7 := mul_le_mul_of_nonneg_right a4 (show 0 ≤ 0.185 * F by positivity)
  have PF := mul_pos P0 F0
  linarith
/-- §1, the three rows of (3) -/
lemma s05_rows {n b P q w g R y J Mb : ℝ} (n0 : 0 < n) (n1 : n ≤ 0.05) (b0 : 0 < b) (bn : b < n)
    (hP : n / 1.17 ≤ P) (PM : P ≤ 0.606 - 2.38 * b) (q0 : 0 < q) (w0 : 0 < w) (wP : w ≤ 1.17 * P) (g0 : 0 ≤ g)
    (hF : q * (1 - w) ≤ b / 1.36) (hw1 : w < 1) (hg : g = R * (1 - w)) (hR : R = y * q) (hJ : J = P * Mb * (1 + R))
    (hy : ∀ c, 0 < c → c ≤ P ^ (n / (1 - b)) - q → y ≤ 1 / c)
    (hMb : q < 1 → Mb ≤ ((1 + 1.072 * P) / (1 - q)) ^ b) (y0 : 0 ≤ y) (Mb0 : 0 ≤ Mb) :
    (P ≤ 0.1 → s05_Row n b P q w J g (max n ((1 + 1.21 * b) * P))) ∧
    (0.1 ≤ P → s05_Row n b P q w J g ((1 + 0.54 * b) * P)) := by
  refine ⟨fun P10 => s05_row1 n0 n1 b0 bn hP PM q0 w0 wP g0 hF hw1 hg hR hJ hy hMb y0 Mb0 P10, fun P10 => ?_⟩
  rcases le_total P 0.3 with P3 | P3
  · exact s05_row2 n0 n1 b0 bn hP PM q0 w0 wP g0 hF hw1 hg hR hJ hy hMb y0 Mb0 P10 P3
  · exact s05_row3 n0 n1 b0 bn hP PM q0 w0 wP g0 hF hw1 hg hR hJ hy hMb y0 Mb0 P10 P3
end
end Smol1
