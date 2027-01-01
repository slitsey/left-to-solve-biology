import Pos.S15I0
import Pos.S15Iq
import Pos.S15Id
/-! S15 profile estimates, part r: the fixed prefactor (ASCENT-LOWER-FALL 2) and NEXT-PRICE with the savings of LOWER-PRICE. -/
open MeasureTheory Set Filter Topology Real Bio.smoluchowski_self_similar_uniqueness
namespace Smol1
noncomputable section

lemma si_logle {y : ℝ} (y1 : 1 ≤ y) : log y ≤ (y - y⁻¹) / 2 := by
  have y0 : 0 < y := by linarith
  have := self_le_sinh_iff.2 (log_nonneg y1)
  rwa [sinh_log y0] at this

def si_MfA (n x : ℝ) : ℝ := 0.490 + 1.73 * (0.125 - x) - 1.27 * (0.125 - n)

def si_FA (n q' x : ℝ) : ℝ := (1 + 1.17 * x) * si_MfA n x - 0.2614 * x + n * (log 0.575 - log (1 + 0.50 * x) - log (si_MfA n x))
    + x * (log (1.66 * q') + log (1 - n + x) - log x) + (log (1 - n + x) - log (1 - n))

set_option maxHeartbeats 400000 in
/-- the increase of `X` to the edge -/
lemma si_FAmono {b n q' : ℝ} (b0 : 0 < b) (bn : b < n) (n0 : 0.10 ≤ n) (n1 : n ≤ 0.125) (q0 : 0.25 ≤ q') :
    si_FA n q' b ≤ si_FA n q' n := by
  have np : 0 < n := by linarith
  have q'0 : 0 < q' := by linarith
  have n9 : 0 < 1 - n := by linarith
  have Mlb : ∀ x ∈ Icc b n, 0.49 ≤ si_MfA n x := fun x hx => by
    unfold si_MfA; have := hx.2; linarith
  have dF : ∀ x ∈ Icc b n, ∃ d, HasDerivAt (si_FA n q') d x ∧ 0 ≤ d := by
    intro x hx
    unfold si_FA
    have x0 : 0 < x := b0.trans_le hx.1
    have x1 : x ≤ 0.125 := hx.2.trans n1
    have Mx := Mlb x hx
    have Mp : 0 < si_MfA n x := by linarith
    have s0 : 0 < 1 - n + x := by linarith
    have c0 : 0 < 1 + 0.50 * x := by linarith
    have := s0.ne'
    have := x0.ne'
    have := Mp.ne'
    have dM : HasDerivAt (si_MfA n) (-1.73) x := by
      show HasDerivAt (fun x => 0.490 + 1.73 * (0.125 - x) - 1.27 * (0.125 - n)) (-1.73) x
      have := ((((hasDerivAt_id x).const_sub 0.125).const_mul 1.73).const_add 0.490).sub_const (1.27 * (0.125 - n))
      exact this.congr_deriv (by ring)
    have dc : HasDerivAt (fun x => 1 + 0.50 * x) 0.50 x := by
      simpa using ((hasDerivAt_id x).const_mul 0.50).const_add 1
    have dl : HasDerivAt (fun x => log (1 - n + x)) (1 / (1 - n + x)) x :=
      ((hasDerivAt_id x).const_add (1 - n)).log s0.ne'
    have h1 := (((hasDerivAt_id x).const_mul 1.17).const_add 1).mul dM
    have h2 := (hasDerivAt_id x).const_mul 0.2614
    have h3 := (((dc.log c0.ne').const_sub (log 0.575)).sub (dM.log Mp.ne')).const_mul n
    have h4 := (hasDerivAt_id x).mul ((dl.const_add (log (1.66 * q'))).sub (hasDerivAt_log x0.ne'))
    have h5 := dl.sub_const (log (1 - n))
    refine ⟨_, (((h1.sub h2).add h3).add h4).add h5, ?_⟩
    simp only [id_eq, Pi.sub_apply]
    have e : x * (1 / (1 - n + x) - x⁻¹) + 1 / (1 - n + x) = (x + 1) / (1 - n + x) - 1 := by field_simp; try ring
    have e2 : (x + 1) / (1 - n + x) - 1 = n / (1 - n + x) := by field_simp; try ring
    -- `X'` bounded below at the peak `.49`
    have p1 : 1.17 * 0.49 + n * (1.73 / 0.49) ≤ 1.17 * si_MfA n x + n * (1.73 / si_MfA n x) := by
      have h : n * (1.73 / 0.49) - n * (1.73 / si_MfA n x) ≤ 1.17 * (si_MfA n x - 0.49) := by
        have e3 : n * (1.73 / 0.49) - n * (1.73 / si_MfA n x) = (n * 1.73 / (0.49 * si_MfA n x)) * (si_MfA n x - 0.49) := by
          field_simp
          try ring
        rw [e3]
        refine mul_le_mul_of_nonneg_right ?_ (by linarith)
        rw [div_le_iff₀ (mul_pos (by norm_num) Mp)]
        have := mul_le_mul_of_nonneg_left Mx (show (0:ℝ) ≤ 1.17 * 0.49 by norm_num)
        linarith
      linarith
    have p2 : n * (0.50 / (1 + 0.50 * x)) ≤ n * 0.50 := by
      refine mul_le_mul_of_nonneg_left ?_ np.le
      rw [div_le_iff₀ c0]; linarith
    have p3 : n ≤ n / (1 - n + x) := by
      rw [le_div_iff₀ s0]
      exact mul_le_of_le_one_right np.le (by linarith [hx.2])
    have p4 : x ≤ n := hx.2
    -- the logarithm
    have p5 : 1.17 - 7 * (0.125 - x) + 0.249 ≥ 0 := by linarith
    have p6 : log 3.32 + (0.875 - 7 * x) / (0.875 + x) ≤ log (1.66 * q') + log (1 - n + x) - log x := by
      have h1 : log (3.32 * ((0.875 + x) / (8 * x))) ≤ log (1.66 * q' * (1 - n + x) / x) := by
        refine log_le_log (mul_pos (by norm_num) (div_pos (by linarith) (mul_pos (by norm_num) x0))) ?_
        have e4 : 3.32 * ((0.875 + x) / (8 * x)) = 0.415 * (0.875 + x) / x := by field_simp; try ring
        rw [e4]
        refine div_le_div_of_nonneg_right ?_ x0.le
        have := mul_le_mul (show 0.415 ≤ 1.66 * q' by linarith) (show 0.875 + x ≤ 1 - n + x by linarith)
          (by linarith) (show (0:ℝ) ≤ 1.66 * q' by linarith)
        linarith
      rw [log_mul (by norm_num) (ne_of_gt (div_pos (by linarith) (mul_pos (by norm_num) x0))),
        log_div (mul_pos (mul_pos (by norm_num) q'0) s0).ne' x0.ne', log_mul (mul_pos (by norm_num) q'0).ne' s0.ne'] at h1
      have h2 := one_sub_inv_le_log_of_pos (show 0 < (0.875 + x) / (8 * x) from div_pos (by linarith) (mul_pos (by norm_num) x0))
      rw [inv_div] at h2
      have e5 : 1 - 8 * x / (0.875 + x) = (0.875 - 7 * x) / (0.875 + x) := by
        have : (0:ℝ) < 0.875 + x := by linarith
        field_simp; ring
      linarith
    have p7 : 7 * (0.125 - x) ≤ (0.875 - 7 * x) / (0.875 + x) := by
      rw [le_div_iff₀ (by linarith)]
      have := mul_nonneg x0.le (sub_nonneg.2 x1)
      nlinarith only [this, x1, sq_nonneg (x - 0.125)]
    have p8 : 1.1999 ≤ log 3.32 := by
      have e6 : log (3.32:ℝ) = log 2 + log (166 / 100) := by rw [← log_mul two_ne_zero (by norm_num)]; norm_num
      have : 0.5068 ≤ log (166 / 100 : ℝ) := si_llb (by norm_num) (by norm_num)
      have := log_two_gt_d9
      linarith
    have q1 : n * (1.73 / si_MfA n x - 0.50 / (1 + 0.50 * x))
        = n * (1.73 / si_MfA n x) - n * (0.50 / (1 + 0.50 * x)) := by ring
    have goal : 0 ≤ (1.17 * si_MfA n x - 1.73 * (1 + 1.17 * x) - 0.2614 + n * (1.73 / si_MfA n x - 0.50 / (1 + 0.50 * x)))
        + (log (1.66 * q') + log (1 - n + x) - log x) + n / (1 - n + x) := by
      rw [q1]
      have := mul_le_mul_of_nonneg_right p4 (show (0:ℝ) ≤ 1.73 / 0.49 - 0.5 + 1 by norm_num)
      have c1 : n * (1.73 / 0.49) = n * (173 / 49) := by norm_num
      have c2 : x * (1.73 / 0.49 - 0.5 + 1) ≤ n * (1.73 / 0.49) - n * 0.50 + n := by linarith
      have c3 : x * (1.73 / 0.49 - 0.5 + 1) = x * (395 / 98) := by norm_num
      linarith
    refine le_trans goal (le_of_eq ?_)
    rw [← e2, ← e]; ring
  have mono : MonotoneOn (si_FA n q') (Icc b n) := by
    choose! d hd d0 using dF
    exact monotoneOn_of_hasDerivWithinAt_nonneg (f' := d) (convex_Icc _ _)
      (fun x hx => (hd x hx).continuousAt.continuousWithinAt)
      (fun x hx => (hd x (interior_subset hx)).hasDerivWithinAt) (fun x hx => d0 x (interior_subset hx))
  exact mono (left_mem_Icc.2 bn.le) (right_mem_Icc.2 bn.le) bn.le

/-- the value of `X` at the edge -/
lemma si_FAedge {n q' : ℝ} (n0 : 0.10 ≤ n) (n1 : n ≤ 0.125) (q0 : 0.25 ≤ q') :
    si_FA n q' n
      ≤ si_HA n + n * log (q' / 0.40) - 0.045 * n - 0.0034 := by
  have np : 0 < n := by linarith
  have q'0 : 0 < q' := by linarith
  have n9 : 0 < 1 - n := by linarith
  -- the edge `b = n`
  set m := (1 + 0.50 * n) * (0.5475 - 0.46 * n) with hm
  have Mn : si_MfA n n = 0.5475 - 0.46 * n := by unfold si_MfA; ring
  have m0 : 0 < m := mul_pos (by linarith) (by linarith)
  have m5 : m ≤ 0.575 := by
    rw [hm]; nlinarith only [n0, n1, sq_nonneg n]
  have D : log 0.575 - log (1 + 0.50 * n) - log (si_MfA n n) ≤ (0.575 / m - m / 0.575) / 2 := by
    have c0 : (0:ℝ) < 1 + 0.50 * n := by linarith
    have c1 : (0:ℝ) < 0.5475 - 0.46 * n := by linarith
    have e : log 0.575 - log (1 + 0.50 * n) - log (si_MfA n n) = log (0.575 / m) := by
      rw [Mn, hm, log_div (by norm_num) (mul_pos c0 c1).ne', log_mul c0.ne' c1.ne']; ring
    rw [e]
    refine (si_logle ((one_le_div m0).2 m5)).trans (le_of_eq ?_)
    rw [inv_div]
  have poly : (1 + 1.17 * n) * (0.5475 - 0.46 * n) - 0.2614 * n + n * ((0.575 / m - m / 0.575) / 2)
      ≤ 0.5479 - 0.045 * n := by
    have k : n * (0.575 ^ 2 - m ^ 2) ≤ 2 * 0.575 * m *
        (0.5479 - 0.045 * n - ((1 + 1.17 * n) * (0.5475 - 0.46 * n) - 0.2614 * n)) := by
      have a1 : 0 ≤ n - 0.10 := by linarith
      have a2 : 0 ≤ 0.125 - n := by linarith
      rw [hm]
      nlinarith only [a1, pow_nonneg a1 2, mul_nonneg a2 (pow_nonneg a1 2), mul_nonneg a2 (pow_nonneg a1 3), pow_nonneg a1 5]
    have := m0.ne'
    have e : n * ((0.575 / m - m / 0.575) / 2) = n * (0.575 ^ 2 - m ^ 2) / (2 * 0.575 * m) := by field_simp; try ring
    have := (div_le_iff₀' (show (0:ℝ) < 2 * 0.575 * m from mul_pos (by norm_num) m0)).2 k
    rw [← e] at this
    linarith
  have l664 : log (0.664 / n) = log 1.66 + log 0.40 - log n := by
    rw [← log_mul (by norm_num) (by norm_num), log_div (by norm_num) np.ne']; norm_num
  have lq : log (q' / 0.40) = log q' - log 0.40 := log_div q'0.ne' (by norm_num)
  have ln9 : -log (1 - n) ≤ 1.069 * n := by
    have h := abs_log_sub_add_sum_range_le (x := n) (by rw [abs_of_pos np]; linarith) 4
    rw [abs_of_pos np] at h
    have h1 := (abs_le.1 h).1
    simp only [Finset.sum_range_succ, Finset.sum_range_zero] at h1
    norm_num at h1
    have h5 : n ^ 5 / (1 - n) ≤ 0.00004 := by
      rw [div_le_iff₀ n9]
      have := pow_le_pow_left₀ np.le n1 5
      norm_num at this
      linarith
    have k2 := mul_le_mul_of_nonneg_right n1 np.le
    have k3 := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ np.le n1 2) np.le
    have k4 := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ np.le n1 3) np.le
    linarith only [h1, h5, k2, k3, k4, n0, np]
  have eFn : si_FA n q' n = (1 + 1.17 * n) * (0.5475 - 0.46 * n) - 0.2614 * n + n * (log 0.575 - log (1 + 0.50 * n) - log (si_MfA n n))
      + n * (log 1.66 + log q' - log n) - log (1 - n) := by
    have e1 : (1:ℝ) - n + n = 1 := by ring
    have e2 : log (1.66 * q') = log 1.66 + log q' := log_mul (by norm_num) q'0.ne'
    simp only [si_FA, e1, e2, log_one]
    rw [Mn]; ring
  -- `1.66 q' ≥ .415`
  have D' := mul_le_mul_of_nonneg_left D np.le
  rw [eFn, si_HA, l664, lq]
  linarith

/-- band one: `X` increased to the edge `b = n` is below the first envelope -/
lemma si_KAp {b n q' : ℝ} (b0 : 0 < b) (bn : b < n) (n0 : 0.10 ≤ n) (n1 : n ≤ 0.125) (q0 : 0.25 ≤ q') :
    let M := 0.490 + 1.73 * (0.125 - b) - 1.27 * (0.125 - n)
    (1 + 1.17 * b) * M - 0.2614 * b + n * log (0.575 / ((1 + 0.50 * b) * M))
        + b * log (1.66 * (1 - n + b) * q' / b) + log (1 + b / (1 - n))
      ≤ si_HA n + n * log (q' / 0.40) - 0.045 * n - 0.0034 := by
  intro M
  have np : 0 < n := by linarith
  have q'0 : 0 < q' := by linarith
  have n9 : 0 < 1 - n := by linarith
  have Mb : 0 < M := by
    change 0 < 0.490 + 1.73 * (0.125 - b) - 1.27 * (0.125 - n)
    linarith
  have eF : (1 + 1.17 * b) * M - 0.2614 * b + n * log (0.575 / ((1 + 0.50 * b) * M))
        + b * log (1.66 * (1 - n + b) * q' / b) + log (1 + b / (1 - n)) = si_FA n q' b := by
    have c0 : 0 < 1 + 0.50 * b := by linarith
    have s0 : 0 < 1 - n + b := by linarith
    have := n9.ne'
    have e1 : 1 + b / (1 - n) = (1 - n + b) / (1 - n) := by field_simp; try ring
    have e2 : 1.66 * (1 - n + b) * q' / b = 1.66 * q' * (1 - n + b) / b := by ring
    rw [e1, e2, log_div s0.ne' n9.ne', log_div (mul_pos (mul_pos (by norm_num) q'0) s0).ne' b0.ne',
      log_mul (mul_pos (by norm_num) q'0).ne' s0.ne', log_div (by norm_num) (mul_pos c0 Mb).ne', log_mul c0.ne' Mb.ne']
    have em : si_MfA n b = M := rfl
    simp only [si_FA, em]; ring
  rw [eF]
  exact (si_FAmono b0 bn n0 n1 q0).trans (si_FAedge n0 n1 q0)

def si_MfB (n x : ℝ) : ℝ := 0.516 + 1.60 * (0.13 - x) - 0.65 * (0.15 - n)

def si_FB (n q' x : ℝ) : ℝ := (1 + 1.45 * x) * si_MfB n x - 0.3952 * x + n * (log 0.595 - log (1 + 0.50 * x) - log (si_MfB n x))
    + x * (log (1.78 * q') + log (1 - n + x) - log x) + (log (1 - n + x) - log (1 - n))

set_option maxHeartbeats 400000 in
/-- the increase of `X` to the edge -/
lemma si_FBmono {b n q' : ℝ} (b0 : 0 < b) (b13 : b ≤ 0.13) (bn : b < n) (n0 : 0.125 ≤ n) (n1 : n ≤ 0.15) (q0 : 0.25 ≤ q') :
    si_FB n q' b ≤ si_FB n q' 0.13 := by
  have np : 0 < n := by linarith
  have q'0 : 0 < q' := by linarith
  have n9 : 0 < 1 - n := by linarith
  have Mlb : ∀ x ∈ Icc b 0.13, 0.499 ≤ si_MfB n x := fun x hx => by
    unfold si_MfB; have := hx.2; linarith
  have dF : ∀ x ∈ Icc b 0.13, ∃ d, HasDerivAt (si_FB n q') d x ∧ 0 ≤ d := by
    intro x hx
    unfold si_FB
    have x0 : 0 < x := b0.trans_le hx.1
    have x1 : x ≤ 0.13 := hx.2
    have Mx := Mlb x hx
    have Mp : 0 < si_MfB n x := by linarith
    have s0 : 0 < 1 - n + x := by linarith
    have c0 : 0 < 1 + 0.50 * x := by linarith
    have := s0.ne'
    have := x0.ne'
    have := Mp.ne'
    have dM : HasDerivAt (si_MfB n) (-1.60) x := by
      show HasDerivAt (fun x => 0.516 + 1.60 * (0.13 - x) - 0.65 * (0.15 - n)) (-1.60) x
      have := ((((hasDerivAt_id x).const_sub 0.13).const_mul 1.60).const_add 0.516).sub_const (0.65 * (0.15 - n))
      exact this.congr_deriv (by ring)
    have dc : HasDerivAt (fun x => 1 + 0.50 * x) 0.50 x := by
      simpa using ((hasDerivAt_id x).const_mul 0.50).const_add 1
    have dl : HasDerivAt (fun x => log (1 - n + x)) (1 / (1 - n + x)) x :=
      ((hasDerivAt_id x).const_add (1 - n)).log s0.ne'
    have h1 := (((hasDerivAt_id x).const_mul 1.45).const_add 1).mul dM
    have h2 := (hasDerivAt_id x).const_mul 0.3952
    have h3 := (((dc.log c0.ne').const_sub (log 0.595)).sub (dM.log Mp.ne')).const_mul n
    have h4 := (hasDerivAt_id x).mul ((dl.const_add (log (1.78 * q'))).sub (hasDerivAt_log x0.ne'))
    have h5 := dl.sub_const (log (1 - n))
    refine ⟨_, (((h1.sub h2).add h3).add h4).add h5, ?_⟩
    simp only [id_eq, Pi.sub_apply]
    have e : x * (1 / (1 - n + x) - x⁻¹) + 1 / (1 - n + x) = (x + 1) / (1 - n + x) - 1 := by field_simp; try ring
    have e2 : (x + 1) / (1 - n + x) - 1 = n / (1 - n + x) := by field_simp; try ring
    have p1 : 1.45 * 0.499 + n * (1.60 / 0.499) ≤ 1.45 * si_MfB n x + n * (1.60 / si_MfB n x) := by
      have h : n * (1.60 / 0.499) - n * (1.60 / si_MfB n x) ≤ 1.45 * (si_MfB n x - 0.499) := by
        have e3 : n * (1.60 / 0.499) - n * (1.60 / si_MfB n x) = (n * 1.60 / (0.499 * si_MfB n x)) * (si_MfB n x - 0.499) := by
          field_simp
          try ring
        rw [e3]
        refine mul_le_mul_of_nonneg_right ?_ (by linarith)
        rw [div_le_iff₀ (mul_pos (by norm_num) Mp)]
        have := mul_le_mul_of_nonneg_left Mx (show (0:ℝ) ≤ 1.45 * 0.499 by norm_num)
        linarith
      linarith
    have p2 : n * (0.50 / (1 + 0.50 * x)) ≤ n * 0.50 := by
      refine mul_le_mul_of_nonneg_left ?_ np.le
      rw [div_le_iff₀ c0]; linarith
    have p3 : n * 0.995 ≤ n / (1 - n + x) := by
      rw [le_div_iff₀ s0, mul_assoc]
      refine mul_le_of_le_one_right np.le ?_
      linarith
    have p4 : 0.96 * x ≤ n := by linarith
    have p6 : log 3.354 + (0.1105 - 0.85 * x) / (0.13 * (0.85 + x)) ≤ log (1.78 * q') + log (1 - n + x) - log x := by
      have h1 : log (3.354 * ((0.85 + x) * 0.13 / (0.98 * x))) ≤ log (1.78 * q' * (1 - n + x) / x) := by
        refine log_le_log (mul_pos (by norm_num) (div_pos (by nlinarith only [x0]) (mul_pos (by norm_num) x0))) ?_
        have e4 : 3.354 * ((0.85 + x) * 0.13 / (0.98 * x)) = (3.354 * 0.13 / 0.98) * (0.85 + x) / x := by
          field_simp
        rw [e4]
        refine div_le_div_of_nonneg_right ?_ x0.le
        have := mul_le_mul (show (3.354 * 0.13 / 0.98 : ℝ) ≤ 1.78 * q' by
            refine le_trans (show (3.354 * 0.13 / 0.98 : ℝ) ≤ 1.78 * 0.25 by norm_num) (by linarith))
          (show 0.85 + x ≤ 1 - n + x by linarith) (by linarith) (show (0:ℝ) ≤ 1.78 * q' by linarith)
        linarith
      rw [log_mul (by norm_num) (ne_of_gt (div_pos (by nlinarith only [x0]) (mul_pos (by norm_num) x0))),
        log_div (mul_pos (mul_pos (by norm_num) q'0) s0).ne' x0.ne', log_mul (mul_pos (by norm_num) q'0).ne' s0.ne'] at h1
      have h2 := one_sub_inv_le_log_of_pos (show 0 < (0.85 + x) * 0.13 / (0.98 * x) from
        div_pos (by nlinarith only [x0]) (mul_pos (by norm_num) x0))
      rw [inv_div] at h2
      have e5 : (0.1105 - 0.85 * x) / (0.13 * (0.85 + x)) ≤ 1 - 0.98 * x / ((0.85 + x) * 0.13) := by
        have d : (0:ℝ) < 0.13 * (0.85 + x) := by nlinarith only [x0]
        have e6 : 1 - 0.98 * x / ((0.85 + x) * 0.13) = (0.13 * (0.85 + x) - 0.98 * x) / (0.13 * (0.85 + x)) := by
          rw [mul_comm (0.85 + x)]; have := d.ne'; field_simp; try ring
        rw [e6]
        exact div_le_div_of_nonneg_right (by linarith) d.le
      linarith
    have p7 : 6.6 * (0.13 - x) ≤ (0.1105 - 0.85 * x) / (0.13 * (0.85 + x)) := by
      rw [le_div_iff₀ (by nlinarith only [x0])]
      have := mul_nonneg x0.le (sub_nonneg.2 x1)
      nlinarith only [this, x1, sq_nonneg (x - 0.13)]
    have p8 : 1.2101 ≤ log 3.354 := by
      have e6 : log (3.354:ℝ) = log 2 + log (3354 / 2000) := by rw [← log_mul two_ne_zero (by norm_num)]; norm_num
      have : 0.5170 ≤ log (3354 / 2000 : ℝ) := si_llb (by norm_num) (by norm_num)
      have := log_two_gt_d9
      linarith
    have q1 : n * (1.60 / si_MfB n x - 0.50 / (1 + 0.50 * x))
        = n * (1.60 / si_MfB n x) - n * (0.50 / (1 + 0.50 * x)) := by ring
    have goal : 0 ≤ (1.45 * si_MfB n x - 1.60 * (1 + 1.45 * x) - 0.3952 + n * (1.60 / si_MfB n x - 0.50 / (1 + 0.50 * x)))
        + (log (1.78 * q') + log (1 - n + x) - log x) + n / (1 - n + x) := by
      rw [q1]
      have c1 : n * (1.60 / 0.499) = n * (1600 / 499) := by norm_num
      have c2 : 0.96 * x * (1600 / 499 - 0.5 + 0.995) ≤ n * (1600 / 499 - 0.5 + 0.995) :=
        mul_le_mul_of_nonneg_right p4 (by norm_num)
      linarith
    refine le_trans goal (le_of_eq ?_)
    rw [← e2, ← e]; ring
  have mono : MonotoneOn (si_FB n q') (Icc b 0.13) := by
    choose! d hd d0 using dF
    exact monotoneOn_of_hasDerivWithinAt_nonneg (f' := d) (convex_Icc _ _)
      (fun x hx => (hd x hx).continuousAt.continuousWithinAt)
      (fun x hx => (hd x (interior_subset hx)).hasDerivWithinAt) (fun x hx => d0 x (interior_subset hx))
  exact mono (left_mem_Icc.2 b13) (right_mem_Icc.2 b13) b13

/-- the value of `X` at the edge -/
lemma si_FBedge {n q' : ℝ} (n0 : 0.125 ≤ n) (n1 : n ≤ 0.15) (q0 : 0.25 ≤ q') :
    si_FB n q' 0.13
      ≤ si_HB n + 0.13 * log (q' / 0.40) - 0.00754 - (0.0055 + 0.04 * (n - 0.125)) := by
  have np : 0 < n := by linarith
  have q'0 : 0 < q' := by linarith
  have n9 : 0 < 1 - n := by linarith
  set m := 1.065 * (0.4185 + 0.65 * n) with hm
  have Mn : si_MfB n 0.13 = 0.4185 + 0.65 * n := by unfold si_MfB; ring
  have m0 : 0 < m := mul_pos (by norm_num) (by linarith)
  have m5 : m ≤ 0.595 := by rw [hm]; linarith
  have D : log 0.595 - log (1 + 0.50 * 0.13) - log (si_MfB n 0.13) ≤ (0.595 / m - m / 0.595) / 2 := by
    have c1 : (0:ℝ) < 0.4185 + 0.65 * n := by linarith
    have e : log 0.595 - log (1 + 0.50 * 0.13) - log (si_MfB n 0.13) = log (0.595 / m) := by
      rw [Mn, hm, show (1 + 0.50 * 0.13 : ℝ) = 1.065 by norm_num,
        log_div (by norm_num) (mul_pos (by norm_num) c1).ne', log_mul (by norm_num) c1.ne']
      ring
    rw [e]
    refine (si_logle ((one_le_div m0).2 m5)).trans (le_of_eq ?_)
    rw [inv_div]
  have poly : (1 + 1.45 * 0.13) * (0.4185 + 0.65 * n) - 0.3952 * 0.13 + n * ((0.595 / m - m / 0.595) / 2)
      ≤ 0.46546 + 0.73 * n := by
    have k : n * (0.595 ^ 2 - m ^ 2) ≤ 2 * 0.595 * m *
        (0.46546 + 0.73 * n - ((1 + 1.45 * 0.13) * (0.4185 + 0.65 * n) - 0.3952 * 0.13)) := by
      have a1 : 0 ≤ n - 0.125 := by linarith
      have a2 : 0 ≤ 0.15 - n := by linarith
      rw [hm]
      nlinarith only [a1, pow_nonneg a1 2, pow_nonneg a1 3]
    have := m0.ne'
    have e : n * ((0.595 / m - m / 0.595) / 2) = n * (0.595 ^ 2 - m ^ 2) / (2 * 0.595 * m) := by field_simp; try ring
    have := (div_le_iff₀' (show (0:ℝ) < 2 * 0.595 * m from mul_pos (by norm_num) m0)).2 k
    rw [← e] at this
    linarith
  have corr : 0.13 * log ((1.13 - n) / 1.005) + (log (1.13 - n) - log (1 - n)) ≤ 0.1392 := by
    set g : ℝ → ℝ := fun y => 0.13 * (log (1.13 - y) - log 1.005) + (log (1.13 - y) - log (1 - y)) with hg
    have dg : ∀ y ∈ Icc n 0.15, ∃ d, HasDerivAt g d y ∧ 0 ≤ d := by
      intro y hy
      have s1 : 0 < 1.13 - y := by linarith [hy.2]
      have s2 : 0 < 1 - y := by linarith [hy.2]
      have d1 : HasDerivAt (fun x => log (1.13 - x)) (-1 / (1.13 - y)) y :=
        ((hasDerivAt_id y).const_sub 1.13).log s1.ne'
      have d2 : HasDerivAt (fun x => log (1 - x)) (-1 / (1 - y)) y := ((hasDerivAt_id y).const_sub 1).log s2.ne'
      refine ⟨_, ((d1.sub_const (log 1.005)).const_mul 0.13).add (d1.sub d2), ?_⟩
      have e : 0.13 * (-1 / (1.13 - y)) + (-1 / (1.13 - y) - -1 / (1 - y)) = 0.13 * y / ((1.13 - y) * (1 - y)) := by
        have := s1.ne'
        have := s2.ne'
        field_simp
        try ring
      rw [e]
      exact div_nonneg (by have := hy.1; linarith) (mul_pos s1 s2).le
    have mg : MonotoneOn g (Icc n 0.15) := by
      choose! d hd d0 using dg
      exact monotoneOn_of_hasDerivWithinAt_nonneg (f' := d) (convex_Icc _ _)
        (fun x hx => (hd x hx).continuousAt.continuousWithinAt)
        (fun x hx => (hd x (interior_subset hx)).hasDerivWithinAt) (fun x hx => d0 x (interior_subset hx))
    have h := mg (left_mem_Icc.2 n1) (right_mem_Icc.2 n1) n1
    have e1 : log (1.13 - 0.15) - log 1.005 = -log (201 / 196) := by
      rw [← log_inv, ← log_div (by norm_num) (by norm_num)]; congr 1; norm_num
    have e2 : log (1.13 - 0.15) - log (1 - 0.15) = log (98 / 85) := by
      rw [← log_div (by norm_num) (by norm_num)]; congr 1; norm_num
    have l1 : 0.0248 ≤ log (201 / 196 : ℝ) := si_llb (by norm_num) (by norm_num)
    have l2 : log (98 / 85 : ℝ) ≤ 0.14236 := si_lub (by norm_num) (by norm_num)
    simp only [hg] at h
    rw [e1, e2] at h
    rw [log_div (by linarith) (by norm_num)]
    linarith
  have eF13 : si_FB n q' 0.13 = (1 + 1.45 * 0.13) * (0.4185 + 0.65 * n) - 0.3952 * 0.13
      + n * (log 0.595 - log (1 + 0.50 * 0.13) - log (si_MfB n 0.13))
      + 0.13 * (log (1.78 * q') + log (1.13 - n) - log 0.13) + (log (1.13 - n) - log (1 - n)) := by
    have e1 : 1 - n + 0.13 = 1.13 - n := by ring
    simp only [si_FB, e1]
    rw [Mn]
  have D' := mul_le_mul_of_nonneg_left D np.le
  have l1 : log (1.78 * q') = log 1.78 + log q' := log_mul (by norm_num) q'0.ne'
  have l2 : log (1.78 * 1.005 * 0.40 / 0.13) = log 1.78 + log 1.005 + log 0.40 - log 0.13 := by
    rw [log_div (by norm_num) (by norm_num), log_mul (by norm_num) (by norm_num), log_mul (by norm_num) (by norm_num)]
  have l3 : log ((1.13 - n) / 1.005) = log (1.13 - n) - log 1.005 := log_div (by linarith) (by norm_num)
  have lq : log (q' / 0.40) = log q' - log 0.40 := log_div q'0.ne' (by norm_num)
  rw [eF13, si_HB, l1, l2, lq]
  rw [l3] at corr
  linarith

/-- band two: the same at the edge `b = .13` -/
lemma si_KBp {b n q' : ℝ} (b0 : 0 < b) (b13 : b ≤ 0.13) (bn : b < n) (n0 : 0.125 ≤ n) (n1 : n ≤ 0.15) (q0 : 0.25 ≤ q') :
    let M := 0.516 + 1.60 * (0.13 - b) - 0.65 * (0.15 - n)
    (1 + 1.45 * b) * M - 0.3952 * b + n * log (0.595 / ((1 + 0.50 * b) * M))
        + b * log (1.78 * (1 - n + b) * q' / b) + log (1 + b / (1 - n))
      ≤ si_HB n + 0.13 * log (q' / 0.40) - 0.00754 - (0.0055 + 0.04 * (n - 0.125)) := by
  intro M
  have np : 0 < n := by linarith
  have q'0 : 0 < q' := by linarith
  have n9 : 0 < 1 - n := by linarith
  have Mb : 0 < M := by
    change 0 < 0.516 + 1.60 * (0.13 - b) - 0.65 * (0.15 - n)
    linarith
  have eF : (1 + 1.45 * b) * M - 0.3952 * b + n * log (0.595 / ((1 + 0.50 * b) * M))
        + b * log (1.78 * (1 - n + b) * q' / b) + log (1 + b / (1 - n)) = si_FB n q' b := by
    have c0 : 0 < 1 + 0.50 * b := by linarith
    have s0 : 0 < 1 - n + b := by linarith
    have := n9.ne'
    have e1 : 1 + b / (1 - n) = (1 - n + b) / (1 - n) := by field_simp; try ring
    have e2 : 1.78 * (1 - n + b) * q' / b = 1.78 * q' * (1 - n + b) / b := by ring
    rw [e1, e2, log_div s0.ne' n9.ne', log_div (mul_pos (mul_pos (by norm_num) q'0) s0).ne' b0.ne',
      log_mul (mul_pos (by norm_num) q'0).ne' s0.ne', log_div (by norm_num) (mul_pos c0 Mb).ne', log_mul c0.ne' Mb.ne']
    have em : si_MfB n b = M := rfl
    simp only [si_FB, em]; ring
  rw [eF]
  exact (si_FBmono b0 b13 bn n0 n1 q0).trans (si_FBedge n0 n1 q0)

/-- from the price inequality to `LOWER-PRICE` -/
lemma si_fin {a b q Z S Y L Hp n0 ex : ℝ} (n00 : 0 < 1 - a) (S0 : 0 < S) (Z0 : 0 < Z) (q0 : 0 < q)
    (qC : 0 < 1 - q / (2.2:ℝ) ^ (1 - a)) {G M X : ℝ}
    (hXs : X = M + (1 - a) * log (Y / (1 - a)))
    (h0 : (1 - a) * log ((1 - a) / 1.135) - M - 0.024 * (1 - a) - b * log L
        + b * log (b / ((a + b) * max q 0.25)) - log (1 + b / a)
        - log (1 - q / (2.2:ℝ) ^ (1 - a)) + (1 - a) * G ≤ (1 - a) * log Z)
    (Y0 : 0 < Y) (SY : log (1.038 * 1.063 * S) ≤ log (Y / 1.135) - 0.024)
    (K : b ≠ 0 → X + b * log (L * (a + b) * max q 0.25 / b) + log (1 + b / a)
      ≤ Hp + n0 * log (max q 0.25 / 0.40) - (1 - a) * ex) (b0 : 0 < b) (a0 : 0 < a) (L0 : 0 < L) :
    1.038 * 1.063 * (S * exp (G - (Hp + n0 * log (max 0.25 q / 0.40) + log (1 - q / (2.2:ℝ) ^ (1 - a))) / (1 - a)))
      * exp ex ≤ Z := by
  have q'0 : 0 < max q 0.25 := lt_of_lt_of_le (by norm_num) (le_max_right _ _)
  have K := K b0.ne'
  set n := 1 - a with hn
  rw [max_comm 0.25 q]
  set lc := log (1 - q / (2.2:ℝ) ^ n) with hlc
  set q' := max q 0.25 with hq'
  have ab : 0 < a + b := by linarith
  have e : 1.038 * 1.063 * (S * exp (G - (Hp + n0 * log (q' / 0.40) + lc) / n)) * exp ex
      = exp (log (1.038 * 1.063 * S) + (G - (Hp + n0 * log (q' / 0.40) + lc) / n) + ex) := by
    rw [exp_add, exp_add, exp_log (mul_pos (mul_pos (by norm_num) (by norm_num)) S0)]; ring
  rw [e, ← exp_log Z0, exp_le_exp]
  have l1 : log (b / ((a + b) * q')) = log b - log (a + b) - log q' := by
    rw [log_div b0.ne' (mul_pos ab q'0).ne', log_mul ab.ne' q'0.ne']; ring
  have l2 : log (L * (a + b) * q' / b) = log L + log (a + b) + log q' - log b := by
    rw [log_div (mul_pos (mul_pos L0 ab) q'0).ne' b0.ne', log_mul (mul_pos L0 ab).ne' q'0.ne', log_mul L0.ne' ab.ne']
  have l3 : log (Y / n) = log Y - log n := log_div Y0.ne' n00.ne'
  have l4 : log (n / 1.135) = log n - log 1.135 := log_div n00.ne' (by norm_num)
  have l5 : log (Y / 1.135) = log Y - log 1.135 := log_div Y0.ne' (by norm_num)
  rw [l1, l4] at h0
  rw [l2] at K
  rw [l3] at hXs
  rw [l5] at SY
  refine le_of_mul_le_mul_left ?_ n00
  have e2 : n * (log (1.038 * 1.063 * S) + (G - (Hp + n0 * log (q' / 0.40) + lc) / n) + ex)
      = n * log (1.038 * 1.063 * S) + n * G - (Hp + n0 * log (q' / 0.40) + lc) + n * ex := by
    have := n00.ne'
    field_simp
    try ring
  rw [e2]
  have := mul_le_mul_of_nonneg_left SY n00.le
  linear_combination this + h0 + K - hXs

lemma si_SYA : log (1.038 * 1.063 * 0.447) ≤ log (0.575 / 1.135) - 0.024 := by
  have h : exp 0.024 ≤ (1 - 0.024)⁻¹ := by
    have := exp_bound_div_one_sub_of_interval (x := 0.024) (by norm_num) (by norm_num)
    rwa [one_div] at this
  have h2 := log_le_log (by positivity : (0:ℝ) < 1.038 * 1.063 * 0.447 * exp 0.024)
    (show 1.038 * 1.063 * 0.447 * exp 0.024 ≤ 0.575 / 1.135 from
      (mul_le_mul_of_nonneg_left h (by norm_num)).trans (by norm_num))
  rw [log_mul (by norm_num) (exp_pos _).ne', log_exp] at h2
  linarith
lemma si_SYB : log (1.038 * 1.063 * 0.463) ≤ log (0.595 / 1.135) - 0.024 := by
  have h : exp 0.024 ≤ (1 - 0.024)⁻¹ := by
    have := exp_bound_div_one_sub_of_interval (x := 0.024) (by norm_num) (by norm_num)
    rwa [one_div] at this
  have h2 := log_le_log (by positivity : (0:ℝ) < 1.038 * 1.063 * 0.463 * exp 0.024)
    (show 1.038 * 1.063 * 0.463 * exp 0.024 ≤ 0.595 / 1.135 from
      (mul_le_mul_of_nonneg_left h (by norm_num)).trans (by norm_num))
  rw [log_mul (by norm_num) (exp_pos _).ne', log_exp] at h2
  linarith

/-- **NEXT-PRICE with the savings of LOWER-PRICE**, band one -/
theorem si_priceA_pf {a b t₁ t : ℝ} {φ : ℝ → ℝ} (hb : 0 < b) (hab : b < a) (hs : a + b < 1) (p : Pr a b φ)
    (n0 : 0.10 ≤ 1 - a) (n1 : 1 - a ≤ 0.125) (bn : b < 1 - a)
    (v : Visit a b φ (0.72 * (1 - a)) t₁ t) :
    si_LA (1 - a) (Qp a b (dens φ) t) ≤ ps_Z a b (dens φ) t := by
  have b13 : b ≤ 0.13 := by linarith
  have a0 : 0 < a := hb.trans hab
  have np : 0 < 1 - a := by linarith
  set M := si_MA a b with hM
  have M46 : 0.46 ≤ M := by rw [hM]; unfold si_MA; linarith
  have eS := si_SvalA hb b13 n0 (by linarith) M46
  have hc : Qp a b (dens φ) t₁ * (1 - sl b (dens φ) t₁) < b / 1.66 →
      - b * log (Qp a b (dens φ) t₁ * (1 - sl b (dens φ) t₁)) + 1.66 * (Qp a b (dens φ) t₁ * (1 - sl b (dens φ) t₁))
        ≤ si_HvA (1 - a) b M + b * (1 + log (1.66 / b)) := by
    intro hF
    have h := si_compA hb hab hs p n0 n1 bn
      (fun s => le_of_lt (si_peakA_pf hb hab hs p n0 n1 bn s)) v.2.1 hF
    rwa [← hM, eS] at h
  have hH := si_HAlb hb n0 n1 bn
  rw [← hM] at hH
  obtain ⟨Z0, h0⟩ := si_price0 (L := 1.66) (H := si_HvA (1 - a) b M) hb hab hs p n0 (by linarith) bn b13 le_rfl hH v hc
  have H := adm hb hab hs p t
  have C1 : 1.08 ≤ (2.2:ℝ) ^ (1 - a) := by
    refine le_trans ?_ (rpow_le_rpow_of_exponent_le (x := 2.2) (by norm_num) n0)
    exact si_root (p := 1) (q := 10) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have q5 : Qp a b (dens φ) t ≤ 0.5 := by
    have h2 := H.Q2
    have h4 : (2:ℝ) ≤ 4 ^ a := by
      have h5 : (4:ℝ) ^ (0.5:ℝ) ≤ 4 ^ a := rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
      have h6 : (4:ℝ) ^ (0.5:ℝ) = 2 := by
        rw [show (4:ℝ) = 2 ^ (2:ℝ) by norm_num, ← rpow_mul (by norm_num)]; norm_num
      linarith
    rw [min_eq_right h4] at h2; linarith
  have qC : 0 < 1 - Qp a b (dens φ) t / (2.2:ℝ) ^ (1 - a) := by
    rw [sub_pos, div_lt_one (by linarith)]; linarith
  set q := Qp a b (dens φ) t with hq
  have e : si_LA (1 - a) q = 1.038 * 1.063 * (0.447 * exp (ps_G (max 0.18 q) - (si_HA (1 - a)
      + (1 - a) * log (max 0.25 q / 0.40) + log (1 - q / (2.2:ℝ) ^ (1 - a))) / (1 - a)))
      * exp (0.045 + 0.0034 / (1 - a)) := rfl
  rw [e]
  refine si_fin (b := b) (L := 1.66) (M := si_HvA (1 - a) b M + (1 - a)) (Y := 0.575)
    (X := (1 + 1.17 * b) * M - 0.2614 * b + (1 - a) * log (0.575 / ((1 + 0.50 * b) * M))) np (by norm_num) Z0 H.Q0 qC
    ?_ (by linear_combination h0) (by norm_num) si_SYA (fun _ => ?_) hb a0 (by norm_num)
  · unfold si_HvA
    have Mp : 0 < M := by linarith
    have c0 : 0 < 1 + 0.50 * b := by linarith
    rw [log_div (by norm_num) (mul_pos c0 Mp).ne', log_div (mul_pos c0 Mp).ne' np.ne',
      log_div (by norm_num) np.ne']
    ring
  · have h := si_KAp (q' := max q 0.25) hb bn n0 n1 (le_max_right _ _)
    have eM : 0.490 + 1.73 * (0.125 - b) - 1.27 * (0.125 - (1 - a)) = M := rfl
    dsimp only at h
    rw [eM, show 1 - (1 - a) + b = a + b by ring, show 1 - (1 - a) = a by ring] at h
    have e2 : (1 - a) * (0.045 + 0.0034 / (1 - a)) = 0.045 * (1 - a) + 0.0034 := by have := np.ne'; field_simp; try ring
    rw [e2]
    linarith

/-- band two -/
theorem si_priceB_pf {a b t₁ t : ℝ} {φ : ℝ → ℝ} (hb : 0 < b) (hab : b < a) (hs : a + b < 1) (p : Pr a b φ)
    (n0 : 0.125 ≤ 1 - a) (n1 : 1 - a ≤ 0.15) (bn : b < 1 - a) (b13 : b ≤ 0.13)
    (v : Visit a b φ (0.72 * (1 - a)) t₁ t) :
    si_LB (1 - a) (Qp a b (dens φ) t) ≤ ps_Z a b (dens φ) t := by
  have a0 : 0 < a := hb.trans hab
  have np : 0 < 1 - a := by linarith
  set M := si_MB a b with hM
  have M48 : 0.48 ≤ M := by rw [hM]; unfold si_MB; linarith
  have eS := si_SvalB hb b13 (by linarith) n1 M48
  have hc : Qp a b (dens φ) t₁ * (1 - sl b (dens φ) t₁) < b / 1.78 →
      - b * log (Qp a b (dens φ) t₁ * (1 - sl b (dens φ) t₁)) + 1.78 * (Qp a b (dens φ) t₁ * (1 - sl b (dens φ) t₁))
        ≤ si_HvB (1 - a) b M + b * (1 + log (1.78 / b)) := by
    intro hF
    have h := si_compB hb hab hs p n0 n1 bn b13
      (fun s => le_of_lt (si_peakB_pf hb hab hs p n0 n1 bn b13 s)) v.2.1 hF
    rwa [← hM, eS] at h
  have hH := si_HBlb hb b13 n0 n1
  rw [← hM] at hH
  obtain ⟨Z0, h0⟩ := si_price0 (L := 1.78) (H := si_HvB (1 - a) b M) hb hab hs p (by linarith) n1 bn b13
    (by norm_num) hH v hc
  have H := adm hb hab hs p t
  have C1 : 1.08 ≤ (2.2:ℝ) ^ (1 - a) := by
    refine le_trans ?_ (rpow_le_rpow_of_exponent_le (x := 2.2) (by norm_num) (show 0.10 ≤ 1 - a by linarith))
    exact si_root (p := 1) (q := 10) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have q5 : Qp a b (dens φ) t ≤ 0.5 := by
    have h2 := H.Q2
    have h4 : (2:ℝ) ≤ 4 ^ a := by
      have h5 : (4:ℝ) ^ (0.5:ℝ) ≤ 4 ^ a := rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
      have h6 : (4:ℝ) ^ (0.5:ℝ) = 2 := by
        rw [show (4:ℝ) = 2 ^ (2:ℝ) by norm_num, ← rpow_mul (by norm_num)]; norm_num
      linarith
    rw [min_eq_right h4] at h2; linarith
  have qC : 0 < 1 - Qp a b (dens φ) t / (2.2:ℝ) ^ (1 - a) := by
    rw [sub_pos, div_lt_one (by linarith)]; linarith
  set q := Qp a b (dens φ) t with hq
  have e : si_LB (1 - a) q = 1.038 * 1.063 * (0.463 * exp (ps_G (max 0.18 q) - (si_HB (1 - a)
      + 0.13 * log (max 0.25 q / 0.40) + log (1 - q / (2.2:ℝ) ^ (1 - a))) / (1 - a)))
      * exp ((0.00754 + 0.0055 + 0.04 * (1 - a - 0.125)) / (1 - a)) := rfl
  rw [e]
  refine si_fin (b := b) (L := 1.78) (M := si_HvB (1 - a) b M + (1 - a)) (Y := 0.595)
    (X := (1 + 1.45 * b) * M - 0.3952 * b + (1 - a) * log (0.595 / ((1 + 0.50 * b) * M))) np (by norm_num) Z0 H.Q0 qC
    ?_ (by linear_combination h0) (by norm_num) si_SYB (fun _ => ?_) hb a0 (by norm_num)
  · unfold si_HvB
    have Mp : 0 < M := by linarith
    have c0 : 0 < 1 + 0.50 * b := by linarith
    rw [log_div (by norm_num) (mul_pos c0 Mp).ne', log_div (mul_pos c0 Mp).ne' np.ne',
      log_div (by norm_num) np.ne']
    ring
  · have h := si_KBp (q' := max q 0.25) hb b13 bn n0 n1 (le_max_right _ _)
    have eM : 0.516 + 1.60 * (0.13 - b) - 0.65 * (0.15 - (1 - a)) = M := rfl
    dsimp only at h
    rw [eM, show 1 - (1 - a) + b = a + b by ring, show 1 - (1 - a) = a by ring] at h
    have e2 : (1 - a) * ((0.00754 + 0.0055 + 0.04 * (1 - a - 0.125)) / (1 - a))
        = 0.00754 + (0.0055 + 0.04 * (1 - a - 0.125)) := by have := np.ne'; field_simp; try ring
    rw [e2]
    linarith

end
end Smol1
