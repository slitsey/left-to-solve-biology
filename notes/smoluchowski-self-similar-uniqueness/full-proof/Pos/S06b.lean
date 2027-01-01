import Pos.S06a
/-! S06, part b: ASCENT-END row two, both passages and the past bound. -/
open MeasureTheory Set Filter Topology Real Bio.smoluchowski_self_similar_uniqueness
namespace Smol1
noncomputable section

/-- `Ψ_n(W)` -/
def s06_Psi (n W : ℝ) : ℝ := n * log (n / W) + (1 - n) * log ((1 - n) / (1 - W))

lemma s06_Psi_dW {n W : ℝ} (n0 : 0 < n) (n1 : n < 1) (W0 : 0 < W) (W1 : W < 1) :
    HasDerivAt (s06_Psi n) ((W - n) / (W * (1 - W))) W := by
  have e : ∀ y, 0 < y → y < 1 → s06_Psi n y = n * (log n - log y) + (1 - n) * (log (1 - n) - log (1 - y)) := by
    intro y y0 y1
    rw [s06_Psi, log_div n0.ne' y0.ne', log_div (by linarith) (by linarith)]
  have h := (((hasDerivAt_log W0.ne').const_sub (log n)).const_mul n).add
    (((((hasDerivAt_id W).const_sub 1).log (by simpa using (by linarith : (1 - W) ≠ 0))).const_sub (log (1 - n))).const_mul (1 - n))
  refine (h.congr_of_eventuallyEq ?_).congr_deriv ?_
  · filter_upwards [Ioo_mem_nhds W0 W1] with y hy
    exact e y hy.1 hy.2
  · have : (1 - W) ≠ 0 := by linarith
    simp only [id]; field_simp; ring

lemma s06_Psi_mono {n x y : ℝ} (n0 : 0 < n) (n1 : n < 1) (nx : n ≤ x) (xy : x ≤ y) (y1 : y < 1) :
    s06_Psi n x ≤ s06_Psi n y := by
  have d : ∀ z ∈ Icc x y, HasDerivAt (s06_Psi n) ((z - n) / (z * (1 - z))) z := fun z hz =>
    s06_Psi_dW n0 n1 (by linarith [hz.1]) (by linarith [hz.2])
  have m : MonotoneOn (s06_Psi n) (Icc x y) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc _ _)
      (fun z hz => (d z hz).continuousAt.continuousWithinAt)
      (fun z hz => (d z (interior_subset hz)).differentiableAt.differentiableWithinAt) (fun z hz => ?_)
    have hz' := interior_subset hz
    rw [(d z hz').deriv]
    exact div_nonneg (by linarith [hz'.1]) (mul_nonneg (by linarith [hz'.1]) (by linarith [hz'.2]))
  exact m (left_mem_Icc.2 xy) (right_mem_Icc.2 xy) xy

lemma s06_Psi_dn {n W : ℝ} (n0 : 0 < n) (n1 : n < 1) (W0 : 0 < W) (W1 : W < 1) :
    HasDerivAt (fun n => s06_Psi n W) (log (n * (1 - W) / (W * (1 - n)))) n := by
  have e : ∀ y, 0 < y → y < 1 → s06_Psi y W = y * log y - y * log W + (1 - y) * log (1 - y) - (1 - y) * log (1 - W) := by
    intro y y0 y1
    rw [s06_Psi, log_div y0.ne' W0.ne', log_div (by linarith) (by linarith)]; ring
  have i := hasDerivAt_id n
  have h := (((i.mul (hasDerivAt_log n0.ne')).sub (i.mul_const (log W))).add
    ((i.const_sub 1).mul ((i.const_sub 1).log (by simpa using (by linarith : (1 - n) ≠ 0))))).sub
    ((i.const_sub 1).mul_const (log (1 - W)))
  refine (h.congr_of_eventuallyEq ?_).congr_deriv ?_
  · filter_upwards [Ioo_mem_nhds n0 n1] with y hy
    exact e y hy.1 hy.2
  · have h1 : (1 - n) ≠ 0 := by linarith
    have h2 : (1 - W) ≠ 0 := by linarith
    rw [log_div (mul_ne_zero n0.ne' h2) (mul_ne_zero W0.ne' h1), log_mul n0.ne' h2, log_mul W0.ne' h1]
    simp only [id]; field_simp; ring

/-- `W(.40)` -/
lemma s06_W40 {b : ℝ} (b0 : 0 ≤ b) (b1 : b ≤ 0.06) : 0.3943 ≤ ps_Wf b 0.4 ∧ ps_Wf b 0.4 ≤ 0.4 := by
  have m : 0 < 1 - b := by linarith
  have e : ps_Wf b 0.4 = exp (log 0.4 + b / (1 - b) * log 0.8) := by
    rw [ps_Wf, rpow_def_of_pos (by norm_num), exp_add, exp_log (by norm_num)]
    norm_num [mul_comm]
  have l8 : log (0.8:ℝ) = -log 1.25 := by
    rw [← log_inv]; norm_num
  have a1 := s06_lg (y := 1.25) (by norm_num)
  have a2 := s06_lg (y := 4000/3943) (by norm_num)
  norm_num at a1 a2
  have q0 : 0 ≤ b / (1 - b) := div_nonneg b0 m.le
  have q1 : b / (1 - b) ≤ 6/94 := by rw [div_le_iff₀ m]; linarith
  have e54 : log (1.25:ℝ) = log (5/4) := by norm_num
  have p : 0 ≤ log (1.25:ℝ) := log_nonneg (by norm_num)
  have u : log (1.25:ℝ) ≤ 0.22315 := by rw [e54]; linarith [a1.2]
  rw [e]
  constructor
  · rw [← exp_log (show (0:ℝ) < 0.3943 by norm_num)]
    refine exp_le_exp.2 ?_
    have l3 : log (0.3943:ℝ) = log 0.4 - log (4000/3943) := by
      rw [← log_div (by norm_num) (by norm_num)]; norm_num
    have h := mul_le_mul q1 u p (by norm_num)
    rw [l3, l8]
    nlinarith only [h, a2.1]
  · have h : b / (1 - b) * log 0.8 ≤ 0 := by
      rw [l8]; nlinarith only [q0, p]
    have := exp_le_exp.2 (show log 0.4 + b / (1 - b) * log 0.8 ≤ log 0.4 by linarith only [h])
    rwa [exp_log (by norm_num : (0:ℝ) < 0.4)] at this

lemma s06_Psi06 {W : ℝ} (W0 : 0.3943 ≤ W) (W1 : W < 1) : 0.281 / 0.94 ≤ s06_Psi 0.06 W := by
  refine le_trans ?_ (s06_Psi_mono (by norm_num) (by norm_num) (by norm_num) W0 W1)
  have e1 : log (0.06 / 0.3943 : ℝ) = -(2 * log 2 + log (1.6429166666666668 : ℝ)) - 0 ∨ True := Or.inr trivial
  have l1 : log (0.06 / 0.3943 : ℝ) = log (3943/600 : ℝ) * (-1) := by
    rw [mul_neg_one, ← log_inv]; norm_num
  have l2 : log (3943/600 : ℝ) = 2 * log 2 + log (3943/2400) := by
    have e : (3943/600 : ℝ) = 2 ^ 2 * (3943/2400) := by norm_num
    rw [e, log_mul (by norm_num) (by norm_num), log_pow]; norm_num
  have l3 : log ((1 - 0.06) / (1 - 0.3943) : ℝ) = log (9400/6057) := by norm_num
  have a1 := s06_lg (y := 3943/2400) (by norm_num)
  have a2 := s06_lg (y := 9400/6057) (by norm_num)
  norm_num at a1 a2
  have l2b := Real.log_two_lt_d9
  rw [s06_Psi, l1, l2, l3]
  linarith only [a1.2, a2.1, l2b]

/-- `D₀(.06, b) ≥ .281 + .22 (.06 - b)` -/
lemma s06_D0x {b : ℝ} (b0 : 0 ≤ b) (b1 : b ≤ 0.06) :
    0.281 + 0.22 * (0.06 - b) ≤ (1 - b) * s06_Psi 0.06 (ps_Wf b 0.4) := by
  set F : ℝ → ℝ := fun y => (1 - y) * s06_Psi 0.06 (ps_Wf y 0.4) + 0.22 * y with hF
  have dW : ∀ y, y < 1 → HasDerivAt (fun y => ps_Wf y 0.4) (ps_Wf y 0.4 * (log 0.8 / (1 - y) ^ 2)) y := by
    intro y y1
    have m : (1 - y) ≠ 0 := by linarith
    have h := (((hasDerivAt_id y).div ((hasDerivAt_id y).const_sub 1) (by simpa using m)).const_rpow (a := (0.8:ℝ)) (by norm_num)).const_mul 0.4
    have e : ∀ z : ℝ, ps_Wf z 0.4 = 0.4 * (0.8:ℝ) ^ (z / (1 - z)) := by
      intro z; unfold ps_Wf; norm_num
    refine (h.congr_of_eventuallyEq (.of_forall fun z => e z)).congr_deriv ?_
    rw [e]; simp only [Pi.div_apply, id]; field_simp; ring
  have dF : ∀ y ∈ Icc (0:ℝ) 0.06, ∃ d, HasDerivAt F d y ∧ d ≤ 0 := by
    intro y hy
    have y1 : y < 1 := by linarith [hy.2]
    have m : 0 < 1 - y := by linarith
    have Wb := s06_W40 hy.1 hy.2
    set W := ps_Wf y 0.4 with hW
    have W0 : 0 < W := by linarith [Wb.1]
    have W1 : W < 1 := by linarith [Wb.2]
    have h := ((((hasDerivAt_id y).const_sub 1).mul ((s06_Psi_dW (n := 0.06) (by norm_num) (by norm_num) W0 W1).comp y (dW y y1))).add
      ((hasDerivAt_id y).const_mul 0.22))
    refine ⟨_, h, ?_⟩
    have P := s06_Psi06 Wb.1 W1
    simp only [Function.comp, id]
    rw [← hW]
    have e : (1 - y) * ((W - 0.06) / (W * (1 - W)) * (W * (log 0.8 / (1 - y) ^ 2)))
        = (W - 0.06) / (1 - W) * log 0.8 / (1 - y) := by
      have : (1 - W) ≠ 0 := by linarith
      have := m.ne'; have := W0.ne'
      field_simp
    have l0 : log (0.8:ℝ) ≤ 0 := log_nonpos (by norm_num) (by norm_num)
    have q : 0 ≤ (W - 0.06) / (1 - W) := div_nonneg (by linarith [Wb.1]) (by linarith)
    have neg : (W - 0.06) / (1 - W) * log 0.8 / (1 - y) ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos q l0) m.le
    rw [e]; linarith only [neg, P]
  have an : AntitoneOn F (Icc 0 0.06) := by
    refine antitoneOn_of_deriv_nonpos (convex_Icc _ _)
      (fun y hy => by obtain ⟨d, hd, _⟩ := dF y hy; exact hd.continuousAt.continuousWithinAt)
      (fun y hy => by
        obtain ⟨d, hd, _⟩ := dF y (interior_subset hy); exact hd.differentiableAt.differentiableWithinAt)
      (fun y hy => ?_)
    obtain ⟨d, hd, d0⟩ := dF y (interior_subset hy)
    rw [hd.deriv]; exact d0
  have h := an ⟨b0, b1⟩ (right_mem_Icc.2 (by norm_num)) b1
  have W6 := s06_W40 (b := 0.06) (by norm_num) le_rfl
  have P := s06_Psi06 W6.1 (by linarith [W6.2])
  simp only [hF] at h
  linarith only [h, P]

/-- bounds for `d = D(.40)` -/
lemma s06_d {n b : ℝ} (n0 : 0.05 ≤ n) (n1 : n ≤ 0.06) (b0 : 0 < b) (bn : b < n) :
    0.282 + 1.22 * (0.06 - n) + 0.18 * (0.06 - b) ≤ ps_D n b 0.4 ∧ ps_D n b 0.4 ≤ 0.334 := by
  have b1 : b ≤ 0.06 := by linarith
  have m : 0 < 1 - b := by linarith
  have nn : 0 < n := by linarith
  have Wb := s06_W40 b0.le b1
  set W := ps_Wf b 0.4 with hW
  have W0 : 0 < W := by linarith [Wb.1]
  have W1 : W < 1 := by linarith [Wb.2]
  have eD : ps_D n b 0.4 = (1 - b + 4 * b * n / 3) * s06_Psi n W := by
    rw [ps_D, s06_Psi, ← hW]
  -- lowering `n`
  have low : s06_Psi 0.06 W + 1.26 / 0.94 * (0.06 - n) ≤ s06_Psi n W := by
    have d : ∀ y ∈ Icc n 0.06, HasDerivAt (fun y => s06_Psi y W + 1.26 / 0.94 * y) (log (y * (1 - W) / (W * (1 - y))) + 1.26 / 0.94 * 1) y := by
      intro y hy
      exact (s06_Psi_dn (by linarith [hy.1]) (by linarith [hy.2]) W0 W1).add ((hasDerivAt_id y).const_mul _)
    have an : AntitoneOn (fun y => s06_Psi y W + 1.26 / 0.94 * y) (Icc n 0.06) := by
      refine antitoneOn_of_deriv_nonpos (convex_Icc _ _)
        (fun y hy => (d y hy).continuousAt.continuousWithinAt)
        (fun y hy => (d y (interior_subset hy)).differentiableAt.differentiableWithinAt) (fun y hy => ?_)
      have hy' := interior_subset hy
      rw [(d y hy').deriv]
      have y0 : 0 < y := by linarith [hy'.1]
      have y1 : 0 < 1 - y := by linarith [hy'.2]
      have den : 0 < W * (1 - y) := mul_pos W0 y1
      have le : y * (1 - W) / (W * (1 - y)) ≤ 0.1 := by
        rw [div_le_iff₀ den]
        nlinarith only [hy'.2, hy'.1, Wb.1, Wb.2]
      have pos : 0 < y * (1 - W) / (W * (1 - y)) := div_pos (mul_pos y0 (by linarith)) den
      have l := log_le_log pos le
      have l1 : log (0.1:ℝ) = -(3 * log 2 + log 1.25) := by
        have e : (0.1:ℝ) = (2 ^ 3 * 1.25)⁻¹ := by norm_num
        rw [e, log_inv, log_mul (by norm_num) (by norm_num), log_pow]; norm_num
      have l2 := Real.log_two_gt_d9
      have l3 : 0 ≤ log (1.25:ℝ) := log_nonneg (by norm_num)
      linarith only [l, l1, l2, l3]
    have h := an (left_mem_Icc.2 n1) (right_mem_Icc.2 n1) n1
    linarith only [h]
  have D0 : 0.281 + 0.22 * (0.06 - b) + 1.26 * (0.06 - n) ≤ (1 - b) * s06_Psi n W := by
    have h1 := s06_D0x b0.le b1
    have h2 := mul_le_mul_of_nonneg_left low m.le
    have h3 : 1.26 * (0.06 - n) ≤ (1 - b) * (1.26 / 0.94 * (0.06 - n)) := by
      have : (0:ℝ) ≤ 0.06 - n := by linarith
      nlinarith only [this, b1]
    rw [← hW] at h1
    linarith only [h1, h2, h3]
  have P0 : 0 ≤ s06_Psi n W := by
    have h : 0 ≤ (1 - b) * s06_Psi n W := by linarith only [D0, b1, n1]
    exact nonneg_of_mul_nonneg_right h m
  constructor
  · have D1 : 0.281 ≤ (1 - b) * s06_Psi n W := by linarith only [D0, b1, n1]
    have f : 0.0051063 - 0.091 * ((0.06 - b) + (0.06 - n)) ≤ 4 * b * n / (3 * (1 - b)) := by
      rw [le_div_iff₀ (by linarith)]
      nlinarith only [b0, b1, n0, n1, mul_nonneg (sub_nonneg.2 b1) (sub_nonneg.2 n1),
        mul_nonneg (sub_nonneg.2 b1) (sub_nonneg.2 b1), mul_nonneg b0.le (sub_nonneg.2 n1)]
    have g0 : 0 ≤ 4 * b * n / (3 * (1 - b)) := div_nonneg (by have := mul_nonneg b0.le nn.le; linarith) (by linarith)
    have e : ps_D n b 0.4 = (1 - b) * s06_Psi n W + 4 * b * n / (3 * (1 - b)) * ((1 - b) * s06_Psi n W) := by
      rw [eD]; field_simp [m.ne']
    have h := mul_le_mul_of_nonneg_left D1 g0
    rw [e]
    nlinarith only [D0, h, f, b1, n1]
  · have h1 : ps_D n b 0.4 ≤ s06_Psi n W := by
      rw [eD]
      refine mul_le_of_le_one_left P0 ?_
      nlinarith only [b0, n1]
    have h2 : s06_Psi n W ≤ s06_Psi n 0.4 :=
      s06_Psi_mono nn (by linarith) (by linarith [Wb.1]) Wb.2 (by norm_num)
    have h3 : s06_Psi n 0.4 ≤ s06_Psi 0.05 0.4 := by
      have d : ∀ y ∈ Icc (0.05:ℝ) n, HasDerivAt (fun y => s06_Psi y 0.4) (log (y * (1 - 0.4) / (0.4 * (1 - y)))) y := by
        intro y hy
        exact s06_Psi_dn (by linarith [hy.1]) (by linarith [hy.2]) (by norm_num) (by norm_num)
      have an : AntitoneOn (fun y => s06_Psi y 0.4) (Icc 0.05 n) := by
        refine antitoneOn_of_deriv_nonpos (convex_Icc _ _)
          (fun y hy => (d y hy).continuousAt.continuousWithinAt)
          (fun y hy => (d y (interior_subset hy)).differentiableAt.differentiableWithinAt) (fun y hy => ?_)
        have hy' := interior_subset hy
        rw [(d y hy').deriv]
        have y0 : 0 < y := by linarith [hy'.1]
        have y1 : 0 < 1 - y := by linarith [hy'.2]
        refine log_nonpos (div_nonneg (mul_nonneg y0.le (by norm_num)) (by linarith)) ?_
        rw [div_le_one (by linarith)]
        linarith only [hy'.2, n1]
      exact an (left_mem_Icc.2 n0) (right_mem_Icc.2 n0) n0
    have h4 : s06_Psi 0.05 0.4 ≤ 0.334 := by
      have l1 : log (0.05 / 0.4 : ℝ) = -(3 * log 2) := by
        have e : (0.05 / 0.4 : ℝ) = (2 ^ 3)⁻¹ := by norm_num
        rw [e, log_inv, log_pow]; norm_num
      have l2 : log ((1 - 0.05) / (1 - 0.4) : ℝ) = log (19/12) := by norm_num
      have a := s06_lg (y := 19/12) (by norm_num)
      norm_num at a
      have l3 := Real.log_two_gt_d9
      rw [s06_Psi, l1, l2]
      linarith only [a.2, l3]
    linarith

/-- `A_* ≥ .904 + 1.02 t` -/
lemma s06_As {n b : ℝ} (n0 : 0.05 ≤ n) (n1 : n ≤ 0.06) (b0 : 0 < b) (bn : b < n) :
    0.904 + 1.02 * (0.06 - n) ≤ exp (n / (1 - b) * (0.635 * log 0.4 + (1 - 0.635) * log (n * (2 * n) ^ (-b)))) := by
  have b1 : b ≤ 0.06 := by linarith
  have m : 0 < 1 - b := by linarith
  have nn : 0 < n := by linarith
  have l4 : log (0.4:ℝ) = -(log 2 + log 1.25) := by
    have e : (0.4:ℝ) = (2 * 1.25)⁻¹ := by norm_num
    rw [e, log_inv, log_mul (by norm_num) (by norm_num)]
  have a1 := s06_lg (y := 1.25) (by norm_num)
  norm_num only at a1
  have l2a := Real.log_two_gt_d9
  have l2b := Real.log_two_lt_d9
  have l125 : log (1.25:ℝ) ≤ 0.223144 ∧ 0.223143 ≤ log (1.25:ℝ) := by
    constructor <;> linarith [a1.1, a1.2]
  set c0 : ℝ := 0.635 * log 0.4 with hc0
  set c1 : ℝ := 0.365 * log 2 with hc1
  have c0v : -0.58185 ≤ c0 ∧ c0 ≤ -0.58184 := by
    rw [hc0, l4]; constructor <;> linarith [l125.1, l125.2]
  have c1v : 0.25299 ≤ c1 ∧ c1 ≤ 0.25301 := by
    rw [hc1]; constructor <;> linarith
  have ez : n / (1 - b) * (c0 + (1 - 0.635) * log (n * (2 * n) ^ (-b)))
      = 0.365 * (n * log n) + n * ((c0 - c1 * b) / (1 - b)) := by
    have e : log (n * (2 * n) ^ (-b)) = (1 - b) * log n - b * log 2 := by
      rw [log_mul nn.ne' (rpow_pos_of_pos (by linarith) _).ne', log_rpow (by linarith),
        log_mul two_ne_zero nn.ne']; ring
    rw [e, hc1]; field_simp; ring
  set K : ℝ := (c0 - c1 * 0.06) / 0.94 with hK
  have s1 : K ≤ (c0 - c1 * b) / (1 - b) := by
    rw [hK, div_le_div_iff₀ (by norm_num) m]
    have : c0 - c1 ≤ 0 := by linarith [c0v.2, c1v.1]
    nlinarith only [this, b1]
  have Kv : K ≤ -0.635 := by
    rw [hK, div_le_iff₀ (by norm_num)]; linarith [c0v.2, c1v.1]
  have Kl : -0.6352 ≤ K := by
    rw [hK, le_div_iff₀ (by norm_num)]; linarith [c0v.1, c1v.2]
  have l06 : log (0.06:ℝ) = -(4 * log 2 + log (25/24)) := by
    have e : (0.06:ℝ) = (2 ^ 4 * (25/24) : ℝ)⁻¹ * 1 := by norm_num
    rw [e, mul_one, log_inv, log_mul (by norm_num) (by norm_num), log_pow]; norm_num
  have a2 := s06_lg (y := 25/24) (by norm_num)
  norm_num only at a2
  have l06v : -2.81342 ≤ log (0.06:ℝ) ∧ log (0.06:ℝ) ≤ -2.81341 := by
    rw [l06]; constructor <;> linarith [a2.1, a2.2]
  have g : 0.365 * (0.06 * log 0.06) + 0.06 * K + 1.17 * (0.06 - n) ≤ 0.365 * (n * log n) + n * K := by
    have d : ∀ y ∈ Icc n 0.06, HasDerivAt (fun y => 0.365 * (y * log y) + y * K + 1.17 * y)
        (0.365 * (log y + 1) + 1 * K + 1.17 * 1) y := by
      intro y hy
      have y0 : y ≠ 0 := by linarith [hy.1]
      exact (((hasDerivAt_mul_log y0).const_mul _).add ((hasDerivAt_id y).mul_const K)).add ((hasDerivAt_id y).const_mul _)
    have an : AntitoneOn (fun y => 0.365 * (y * log y) + y * K + 1.17 * y) (Icc n 0.06) := by
      refine antitoneOn_of_deriv_nonpos (convex_Icc _ _)
        (fun y hy => (d y hy).continuousAt.continuousWithinAt)
        (fun y hy => (d y (interior_subset hy)).differentiableAt.differentiableWithinAt) (fun y hy => ?_)
      have hy' := interior_subset hy
      rw [(d y hy').deriv]
      have y0 : 0 < y := by linarith [hy'.1]
      have := log_le_log y0 hy'.2
      linarith only [this, l06v.2, Kv]
    have h := an (left_mem_Icc.2 n1) (right_mem_Icc.2 n1) n1
    linarith only [h]
  have v6 : -0.10093 + 0.0012 / 2 ≤ 0.365 * (0.06 * log 0.06) + 0.06 * K := by
    linarith only [l06v.1, Kl]
  have l904 : log (0.904:ℝ) ≤ -0.10033 := by
    have e : log (0.904:ℝ) = -log (125/113) := by
      rw [← log_inv]; norm_num
    have a := s06_lg (y := 125/113) (by norm_num)
    norm_num only at a
    rw [e]; linarith [a.1]
  have tot : log 0.904 + 1.17 * (0.06 - n) ≤ n / (1 - b) * (c0 + (1 - 0.635) * log (n * (2 * n) ^ (-b))) := by
    have h := mul_le_mul_of_nonneg_left s1 nn.le
    rw [ez]; linarith only [g, v6, l904, h]
  have h := exp_le_exp.2 tot
  rw [exp_add, exp_log (by norm_num : (0:ℝ) < 0.904)] at h
  refine le_trans ?_ h
  have e := add_one_le_exp (1.17 * (0.06 - n))
  have t0 : 0 ≤ 0.06 - n := by linarith
  nlinarith only [e, t0]

/-- the polynomial contradiction of row two -/
lemma s06_poly {x t c C d L : ℝ} (t0 : 0 ≤ t) (t1 : t ≤ 0.01) (tx : t < x) (x1 : x ≤ 0.06)
    (ec : c = (0.91 + 1.5 * x) ^ 2) (C0 : 0 ≤ C) (C1 : C ≤ 1.072 + 1.07 * t - 2.18 * x)
    (d0 : 0.282 + 1.22 * t + 0.18 * x ≤ d) (d1 : d ≤ 0.334) (L0 : 0.521 + 0.59 * x + 0.63 * t ≤ L) :
    (0.444 + 0.45 * t - (0.270 + 0.32 * x - 0.45 * t)) * (c + C ^ 2 * d ^ 2 / (12 * c)) < d * L := by
  have x0 : 0 < x := by linarith
  have c0 : 0.8281 ≤ c := by rw [ec]; nlinarith only [x0]
  have cu : c ≤ 0.8281 + 2.865 * x := by rw [ec]; nlinarith only [x0, x1]
  have cp : 0 < 12 * c := by linarith
  set ds : ℝ := 0.282 + 1.22 * t + 0.18 * x with hds
  have ds0 : 0.282 ≤ ds := by rw [hds]; linarith
  have ds1 : ds ≤ 0.306 := by rw [hds]; linarith
  have Cu : C ≤ 1.072 := by linarith
  have C2 : C ^ 2 ≤ 1.1492 := le_trans (pow_le_pow_left₀ C0 Cu 2) (by norm_num)
  have ds2 : ds ^ 2 ≤ 0.079524 + 0.588 * (ds - 0.282) := by nlinarith only [ds0, ds1]
  have R : c + C ^ 2 * ds ^ 2 / (12 * c) ≤ 0.838 + 2.89 * x + 0.10 * t := by
    have h1 : C ^ 2 * ds ^ 2 / (12 * c) ≤ 1.1492 * (0.079524 + 0.588 * (ds - 0.282)) / (12 * 0.8281) :=
      div_le_div₀ (mul_nonneg (by norm_num) (le_trans (sq_nonneg _) ds2)) (mul_le_mul C2 ds2 (sq_nonneg _) (by norm_num))
        (by norm_num) (by linarith)
    have h2 : 1.1492 * (0.079524 + 0.588 * (ds - 0.282)) / (12 * 0.8281) ≤ 0.009198 + 0.083 * t + 0.01225 * x := by
      rw [div_le_iff₀ (by norm_num), hds]; linarith only [x0, t0]
    generalize C ^ 2 * ds ^ 2 / (12 * c) = T at h1 ⊢
    linarith only [h1, h2, cu, x0, t0]
  have KQ : 0.444 + 0.45 * t - (0.270 + 0.32 * x - 0.45 * t) = 0.174 + 0.9 * t - 0.32 * x := by ring
  have KQ0 : 0 ≤ 0.174 + 0.9 * t - 0.32 * x := by linarith
  have main : (0.174 + 0.9 * t - 0.32 * x) * (0.838 + 2.89 * x + 0.10 * t) < ds * (0.521 + 0.59 * x + 0.63 * t) := by
    rw [hds]
    nlinarith only [x0, t0, t1, x1, tx, mul_nonneg x0.le t0, mul_nonneg x0.le x0.le, mul_nonneg t0 t0,
      mul_le_mul_of_nonneg_left t1 x0.le]
  have low : (0.174 + 0.9 * t - 0.32 * x) * (c + C ^ 2 * ds ^ 2 / (12 * c)) < ds * L := by
    have h1 := mul_le_mul_of_nonneg_left R KQ0
    have h2 := mul_le_mul_of_nonneg_left L0 (le_trans (by norm_num) ds0)
    linarith only [h1, h2, main]
  have slope : (0.174 + 0.9 * t - 0.32 * x) * (C ^ 2 * (d + ds) / (12 * c)) ≤ L := by
    have h0 : 0 ≤ d + ds := by linarith
    have h1 : C ^ 2 * (d + ds) / (12 * c) ≤ 1.1492 * 0.64 / (12 * 0.8281) :=
      div_le_div₀ (by norm_num) (mul_le_mul C2 (by linarith) h0 (by norm_num)) (by norm_num) (by linarith)
    have h2 : 0.174 + 0.9 * t - 0.32 * x ≤ 0.183 := by linarith
    have h3 := mul_le_mul h2 h1 (div_nonneg (mul_nonneg (sq_nonneg _) h0) cp.le) (by norm_num)
    linarith only [h3, L0, x0, t0]
  have h := mul_le_mul_of_nonneg_left slope (sub_nonneg.2 d0)
  have e : (0.174 + 0.9 * t - 0.32 * x) * (c + C ^ 2 * d ^ 2 / (12 * c))
      = (0.174 + 0.9 * t - 0.32 * x) * (c + C ^ 2 * ds ^ 2 / (12 * c))
        + (d - ds) * ((0.174 + 0.9 * t - 0.32 * x) * (C ^ 2 * (d + ds) / (12 * c))) := by ring
  rw [KQ, e]
  linarith only [h, low]

set_option maxHeartbeats 400000 in
/-- ASCENT-END §1, second row -/
lemma s06_height {a b : ℝ} {φ : ℝ → ℝ} (hb : 0 < b) (hab : b < a) (hs : a + b < 1) (p : Pr a b φ)
    (ha : 0.94 ≤ a) (ha' : a ≤ 0.95) (t : ℝ) (hP : 0.4 ≤ Pp a b (dens φ) t) :
    Qp a b (dens φ) t ≤ 0.270 + 0.32 * (0.06 - b) - 0.45 * (0.06 - (1 - a)) := by
  have n0 : 0.05 ≤ 1 - a := by linarith
  have n1 : 1 - a ≤ 0.06 := by linarith
  have bn : b < 1 - a := by linarith
  have b1 : b ≤ 0.06 := by linarith
  have nn : 0 < 1 - a := by linarith
  have m : 0 < 1 - b := by linarith
  have dd := s06_d n0 n1 hb bn
  have As := s06_As n0 n1 hb bn
  have Wb := s06_W40 hb.le b1
  set K : ℝ := 0.444 + 0.45 * (0.06 - (1 - a)) with hK
  set Q : ℝ := 0.270 + 0.32 * (0.06 - b) - 0.45 * (0.06 - (1 - a)) with hQ
  have Q0 : 0 < Q := by rw [hQ]; linarith
  have QK : Q ≤ K := by rw [hQ, hK]; linarith
  set r : ℝ := (1 - a) / (1 - b) with hr
  have r0 : 0 ≤ r := div_nonneg nn.le m.le
  have r1 : r ≤ 6/94 := by rw [hr, div_le_iff₀ m]; linarith
  set C : ℝ := 1 - r + 2.25 * b with hC
  have Cu : C ≤ 1.072 + 1.07 * (0.06 - (1 - a)) - 2.18 * (0.06 - b) := by
    have e : (1 - a) / 0.94 - (1 - a) * (0.06 - b) / 0.94 ^ 2 ≤ r := by
      have h : 1 / 0.94 - (0.06 - b) / 0.94 ^ 2 ≤ 1 / (1 - b) := by
        rw [le_div_iff₀ m]
        have e : (1 / 0.94 - (0.06 - b) / 0.94 ^ 2) * (1 - b) = 1 - (0.06 - b) ^ 2 / 0.94 ^ 2 := by
          norm_num; ring
        have : 0 ≤ (0.06 - b) ^ 2 / 0.94 ^ 2 := div_nonneg (sq_nonneg _) (sq_nonneg _)
        linarith only [e, this]
      have := mul_le_mul_of_nonneg_left h nn.le
      rw [hr]
      refine le_of_eq_of_le (by ring) (this.trans_eq (by ring))
    have h2 : (1 - a) * (0.06 - b) ≤ 0.06 * (0.06 - b) :=
      mul_le_mul_of_nonneg_right n1 (by linarith)
    have e' : (1 - a) / 0.94 - (1 - a) * (0.06 - b) / 0.94 ^ 2
        = (1 - a) / 0.94 - ((1 - a) * (0.06 - b)) / 0.94 ^ 2 := by ring
    rw [hC]
    norm_num at e h2 ⊢
    linarith only [e, h2, n0, n1, b1]
  have C0 : 0 < C := by rw [hC]; linarith only [r1, hb]
  have z0 : 0 < (1 - a) * (2 * (1 - a)) ^ (-b) := mul_pos nn (rpow_pos_of_pos (by linarith) _)
  have zlo : 1 - a ≤ (1 - a) * (2 * (1 - a)) ^ (-b) := by
    refine le_mul_of_one_le_right nn.le ?_
    exact one_le_rpow_of_pos_of_le_one_of_nonpos (by linarith) (by linarith) (by linarith)
  have zhi : (1 - a) * (2 * (1 - a)) ^ (-b) < 0.4 := by
    have h1 : (2 * (1 - a)) ^ (-b) ≤ ((1:ℝ)/16) ^ (-b) :=
      rpow_le_rpow_of_nonpos (by norm_num) (by linarith) (by linarith)
    have h2 : ((1:ℝ)/16) ^ (-b) ≤ ((1:ℝ)/16) ^ (-(1/4) : ℝ) :=
      rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num) (by linarith)
    have h3 : ((1:ℝ)/16) ^ (-(1/4) : ℝ) = 2 := by
      have e : (1:ℝ)/16 = 2 ^ (-4 : ℝ) := by
        rw [rpow_neg (by norm_num)]; norm_num
      rw [e, ← rpow_mul (by norm_num)]; norm_num
    have := mul_le_mul_of_nonneg_left (h1.trans (h2.trans_eq h3)) nn.le
    linarith
  have hKv : ∀ t, Qp a b (dens φ) t ≤ K := fun t => (s06_Kc hb hab hs p ha ha' t).1
  have pos : (1 - r + 2.25 * b) * K < ((1 - a) * (2 * (1 - a)) ^ (-b)) ^ r := by
    have h1 : C * K ≤ 0.49 := by
      have : C ≤ 1.08 := by linarith only [Cu, bn, n1]
      have : K ≤ 0.449 := by rw [hK]; linarith
      have : 0 ≤ K := Q0.le.trans QK
      nlinarith
    have h2 : 0.49 < ((1 - a) * (2 * (1 - a)) ^ (-b)) ^ r := by
      rw [rpow_def_of_pos z0]
      have l : -(5 : ℝ) ≤ log ((1 - a) * (2 * (1 - a)) ^ (-b)) := by
        have l1 := log_le_log (by norm_num : (0:ℝ) < 0.05) (n0.trans zlo)
        have l2 : log (0.05:ℝ) = -log 20 := by rw [← log_inv]; norm_num
        have l3 : log (20:ℝ) ≤ log (2 ^ 5) := log_le_log (by norm_num) (by norm_num)
        rw [log_pow] at l3
        have l4 := Real.log_two_lt_d9
        norm_num at l3
        linarith
      have l' : -(0.33 : ℝ) ≤ log ((1 - a) * (2 * (1 - a)) ^ (-b)) * r := by
        nlinarith only [l, r0, r1]
      have e := add_one_le_exp (log ((1 - a) * (2 * (1 - a)) ^ (-b)) * r)
      linarith
    exact h1.trans_lt h2
  have main := ps_ascent hb hab hs p (v := 0.4) (Q := Q) (K := K) (C := C) (k := 0) (Ip := 0) (μ := 0.635)
    (f := fun _ => 0) (H := fun _ => 0)
  have hd0 : 0 ≤ ps_D (1 - a) b 0.4 := le_trans (by linarith) dd.1
  have cpos : (0.8281:ℝ) ≤ (1 - 1.5 * b) ^ 2 := by nlinarith only [b1, hb]
  have hh : C * ps_D (1 - a) b 0.4 / (1 - 1.5 * b) ^ 2 ≤ 0.44 := by
    rw [div_le_iff₀ (lt_of_lt_of_le (by norm_num) cpos)]
    have Cm : C ≤ 1.072 := by linarith only [Cu, bn, n1]
    have := mul_le_mul Cm dd.2 hd0 (by norm_num)
    linarith
  have hW : ∀ x ∈ Icc ((1 - a) * (2 * (1 - a)) ^ (-b)) (0.4:ℝ),
      1 - r + 2.25 * b * (1 - ps_Wf b x) ≤ C + 0 * 0 ∧ C + 0 * 0 ≤ 1 - r + 2.25 * b := by
    intro x hx
    have x0 : 0 < x := z0.trans_le hx.1
    have W0 : 0 ≤ ps_Wf b x := mul_nonneg x0.le (rpow_nonneg (by linarith) _)
    have := mul_nonneg hb.le W0
    rw [hC]
    constructor
    · nlinarith only [this]
    · linarith
  have hμ : 0 ≤ ∫ s in (0:ℝ)..1, (√s - 0.635) * exp (-(C * ps_D (1 - a) b 0.4 / (1 - 1.5 * b) ^ 2 * s)) :=
    ps_mean44 hh
  have num : (K - Q) * ((1 - 1.5 * b) ^ 2 + C ^ 2 * ps_D (1 - a) b 0.4 ^ 2 / (12 * (1 - 1.5 * b) ^ 2)) <
      ps_D (1 - a) b 0.4 * (exp (r * (0.635 * log 0.4 + (1 - 0.635) * log ((1 - a) * (2 * (1 - a)) ^ (-b)))) - C * (K + Q) / 2) := by
    have ec : (1 - 1.5 * b) ^ 2 = (0.91 + 1.5 * (0.06 - b)) ^ 2 := by ring
    have L : 0.521 + 0.59 * (0.06 - b) + 0.63 * (0.06 - (1 - a)) ≤
        exp (r * (0.635 * log 0.4 + (1 - 0.635) * log ((1 - a) * (2 * (1 - a)) ^ (-b)))) - C * (K + Q) / 2 := by
      have e : (K + Q) / 2 = 0.357 + 0.16 * (0.06 - b) := by rw [hK, hQ]; ring
      have h := mul_le_mul_of_nonneg_right Cu (show 0 ≤ 0.357 + 0.16 * (0.06 - b) by linarith)
      have e' : C * (K + Q) / 2 = C * ((K + Q) / 2) := by ring
      rw [e', e]
      have x0 : 0 ≤ 0.06 - b := by linarith
      have t0 : 0 ≤ 0.06 - (1 - a) := by linarith
      have t1 : 0.06 - (1 - a) ≤ 0.01 := by linarith
      nlinarith only [h, As, x0, t0, mul_le_mul_of_nonneg_right t1 x0, mul_nonneg x0 x0]
    have := s06_poly (x := 0.06 - b) (t := 0.06 - (1 - a)) (by linarith) (by linarith) (by linarith) (by linarith)
      ec C0.le Cu dd.1 dd.2 L
    have e : K - Q = 0.444 + 0.45 * (0.06 - (1 - a)) - (0.270 + 0.32 * (0.06 - b) - 0.45 * (0.06 - (1 - a))) := by
      rw [hK, hQ]
    rw [e]; exact this
  dsimp only at main
  exact main (by linarith) zhi (by norm_num) (by linarith [Wb.2]) Q0 QK C0 (by linarith) le_rfl hKv pos
    hW rfl (fun x _ => (hasDerivAt_const x (0:ℝ)).congr_deriv (by rw [zero_mul, zero_mul])) (fun _ _ => le_rfl)
    (fun _ _ _ _ _ => le_of_eq (zero_mul _))
    hμ num t hP
end
end Smol1
