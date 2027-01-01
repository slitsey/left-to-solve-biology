import Pos.S10a
/-! S10, EXCURSION-ENTRY §3 (PAPER.md 6952-6975): removing the peak parameters, inequality (4). -/
open Set Real
namespace Smol1
noncomputable section

/-- the concave scalar limit `b = n` -/
lemma s10_tail {n : ℝ} (n0 : 0.07 ≤ n) (n1 : n ≤ 0.10) :
    (0.554 - 0.75*n)*(1+n) - 0.17*n + n * log (0.6708/n) - log (1-n) ≤ 0.784 + 1.66*(n-0.085) := by
  set g : ℝ → ℝ := fun m => 0.784 + 1.66*(m-0.085) - ((0.554 - 0.75*m)*(1+m) - 0.17*m + m * (log 0.6708 - log m) - log (1-m)) with hg
  set g' : ℝ → ℝ := fun m => 1.66 - (-0.75*(1+m) + (0.554 - 0.75*m) - 0.17 + (log 0.6708 - log m) - 1 + 1/(1-m)) with hg'
  have d : ∀ m ∈ Icc (0.07:ℝ) 0.10, HasDerivAt g (g' m) m := by
    intro m hm
    have m0 : 0 < m := by linarith only [hm.1]
    have m1 : (1-m) ≠ 0 := by have := hm.2; intro h; linarith
    have i := hasDerivAt_id m
    have A := ((i.const_mul 0.75).const_sub 0.554).mul (i.const_add 1)
    have B := i.mul ((i.log m0.ne').const_sub (log 0.6708))
    have C := (i.const_sub 1).log m1
    have E := ((i.sub_const 0.085).const_mul 1.66).const_add 0.784
    have F := E.sub (((A.sub (i.const_mul 0.17)).add B).sub C)
    refine F.congr_deriv ?_
    simp only [hg', id_eq]
    have := m0.ne'
    field_simp
    ring
  have mono : ∀ x ∈ Icc (0.07:ℝ) 0.10, ∀ y ∈ Icc (0.07:ℝ) 0.10, x ≤ y → g' x ≤ g' y := by
    intro x hx y hy xy
    have x0 : 0 < x := by linarith only [hx.1]
    have y0 : 0 < y := by linarith only [hy.1]
    have l := log_le_sub_one_of_pos (div_pos x0 y0)
    rw [log_div x0.ne' y0.ne'] at l
    have l' := one_sub_inv_le_log_of_pos (div_pos y0 x0)
    rw [log_div y0.ne' x0.ne', inv_div] at l'
    have h1 : 0.9*(y-x) ≤ 1 - x/y := by
      have e : 1 - x/y = (y-x)/y := by field_simp
      rw [e, le_div_iff₀ y0]
      nlinarith only [mul_nonneg (show 0 ≤ y - x by linarith) (show 0 ≤ 1 - 0.9*y by linarith only [hy.2])]
    have h2 : 1/(1-y) - 1/(1-x) ≤ 1.3*(y-x) := by
      have a1 : 0 < 1 - x := by linarith only [hx.2]
      have a2 : 0 < 1 - y := by linarith only [hy.2]
      have e : 1/(1-y) - 1/(1-x) = (y-x)/((1-y)*(1-x)) := by field_simp; ring
      rw [e, div_le_iff₀ (mul_pos a2 a1)]
      have := mul_le_mul (show 0.9 ≤ 1 - y by linarith only [hy.2]) (show 0.9 ≤ 1 - x by linarith only [hx.2])
        (by norm_num) a2.le
      nlinarith only [mul_le_mul_of_nonneg_left this (show 0 ≤ y - x by linarith), xy]
    simp only [hg']
    linarith only [l', h1, h2, xy]
  have key : ∀ m ∈ Icc (0.07:ℝ) 0.10, g 0.085 + g' 0.085 * (m - 0.085) ≤ g m := by
    have c : ConvexOn ℝ (Icc (0.07:ℝ) 0.10) g := by
      refine MonotoneOn.convexOn_of_deriv (convex_Icc _ _)
        (fun m hm => (d m hm).continuousAt.continuousWithinAt)
        (fun m hm => (d m (interior_subset hm)).differentiableAt.differentiableWithinAt) ?_
      intro x hx y hy xy
      rw [(d x (interior_subset hx)).deriv, (d y (interior_subset hy)).deriv]
      exact mono x (interior_subset hx) y (interior_subset hy) xy
    intro m hm
    have hc : (0.085:ℝ) ∈ Icc (0.07:ℝ) 0.10 := by constructor <;> norm_num
    have dc := d _ hc
    rcases lt_trichotomy m 0.085 with h | h | h
    · have s := c.slope_le_of_hasDerivAt hm hc h dc
      rw [slope_def_field, div_le_iff₀ (by linarith)] at s
      linarith only [s]
    · subst h; simp
    · have s := c.le_slope_of_hasDerivAt hc hm h dc
      rw [slope_def_field, le_div_iff₀ (by linarith)] at s
      linarith only [s]
  have k := key n ⟨n0, n1⟩
  have a1 := s10_log (y := 0.6708/0.085) (by norm_num)
  -- `log (.6708/.085) = 3 log 2 - log (8/7.89..)`
  have l8 : log (0.6708/0.085) = 3 * log 2 - log (8/(0.6708/0.085)) := by
    rw [log_div (x := (8:ℝ)) (by norm_num) (by norm_num), show (8:ℝ) = 2^3 by norm_num, log_pow]; ring
  have a2 := s10_log (y := 8/(0.6708/0.085)) (by norm_num)
  have a3 := s10_log (y := 1/0.915) (by norm_num)
  rw [one_div, log_inv] at a3
  have l2 := log_two_gt_d9
  have l2' := log_two_lt_d9
  have e1 : log 0.6708 - log 0.085 = log (0.6708/0.085) := (log_div (by norm_num) (by norm_num)).symm
  have e2 : log (1-0.085) = log 0.915 := by norm_num
  norm_num at a2 a3
  have g0 : 0.0018 ≤ g 0.085 := by
    simp only [hg]
    rw [e1, e2, l8]
    norm_num
    linarith only [a2.1, a2.2, a3.1, a3.2, l2, l2']
  have g1 : -0.01 ≤ g' 0.085 ∧ g' 0.085 ≤ 0.01 := by
    simp only [hg']
    rw [e1, l8]
    norm_num
    constructor <;> linarith only [a2.1, a2.2, l2, l2']
  have f : -0.00015 ≤ g' 0.085 * (n - 0.085) := by
    rcases le_total 0.085 n with h | h
    · have := mul_le_mul_of_nonneg_right g1.1 (show 0 ≤ n - 0.085 by linarith)
      linarith only [this, n1]
    · have := mul_le_mul_of_nonpos_right g1.2 (show n - 0.085 ≤ 0 by linarith)
      linarith only [this, n0]
  have z : 0 ≤ g n := by linarith only [k, g0, f]
  have e3 : log (0.6708/n) = log 0.6708 - log n := log_div (by norm_num) (by linarith)
  simp only [hg] at z
  rw [e3]; linarith only [z]

/-- EXCURSION-ENTRY (4) -/
lemma s10_four {n b q : ℝ} (n0 : 0.07 ≤ n) (n1 : n ≤ 0.10) (b0 : 0 < b) (bn : b < n) (q4 : q ≤ 0.44) :
    let M := 0.479 + 1.89*(0.10-b) - 1.14*(0.10-n)
    let q' := max 0.24 q
    (1+b)*M - 0.17*b + b * log (1.56*((1-n)+b)*q'/b) + log (1 + b/(1-n)) - n * log ((1+0.36*b)*M/0.496)
      - n * log (q'/0.430) ≤ 0.784 + 1.66*(n-0.085) := by
  intro M q'
  have n00 : 0 < n := by linarith
  have q'0 : 0.24 ≤ q' := le_max_left _ _
  have qp : 0 < q' := by linarith
  -- the worst cutoff is `.24`
  set F : ℝ → ℝ := fun c => (1+c)*(0.479 + 1.89*(0.10-c) - 1.14*(0.10-n)) - 0.17*c
      + c * (log (0.3744*((1-n)+c)) - log c) + log ((1-n)+c) - log (1-n)
      - n * (log (1+0.36*c) + log (0.479 + 1.89*(0.10-c) - 1.14*(0.10-n)) - log 0.496) - n * log (0.24/0.430) with hF
  have Mp : ∀ c, c ≤ n → 0.479 ≤ 0.479 + 1.89*(0.10-c) - 1.14*(0.10-n) := fun c hc => by linarith
  have d : ∀ c ∈ Icc b n, ∃ D, HasDerivAt F D c ∧ 0 ≤ D := by
    intro c hc
    have c0 : 0 < c := lt_of_lt_of_le b0 hc.1
    have c1 : c ≤ 0.10 := hc.2.trans n1
    obtain ⟨m, hm⟩ : ∃ m, m = 0.479 + 1.89*(0.10-c) - 1.14*(0.10-n) := ⟨_, rfl⟩
    have m1 : 0.479 ≤ m := hm ▸ Mp c hc.2
    have m0 : 0 < m := by linarith
    have s0 : 0 < (1-n)+c := by linarith
    have s1 : (1-n)+c ≤ 1 := by linarith only [hc.2]
    have i := hasDerivAt_id c
    have hM : HasDerivAt (fun c : ℝ => 0.479 + 1.89*(0.10-c) - 1.14*(0.10-n)) (-1.89) c := by
      simpa using (((i.const_sub 0.10).const_mul 1.89).const_add 0.479).sub_const (1.14*(0.10-n))
    have hS : HasDerivAt (fun c : ℝ => (1-n)+c) 1 c := by simpa using i.const_add (1-n)
    have A := (i.const_add 1).mul hM
    have B := i.mul (((hS.const_mul 0.3744).log (mul_pos (by norm_num) s0).ne').sub (i.log c0.ne'))
    have C := hS.log s0.ne'
    have E := (((i.const_mul 0.36).const_add 1).log (show 1 + 0.36*id c ≠ 0 by simp only [id_eq]; positivity)).add
      (hM.log (hm ▸ m0.ne'))
    have D := (((((A.sub (i.const_mul 0.17)).add B).add C).sub_const (log (1-n))).sub
      ((E.sub_const (log 0.496)).const_mul n)).sub_const (n * log (0.24/0.430))
    refine ⟨_, D, ?_⟩
    simp only [id_eq, Pi.sub_apply, Pi.add_apply]
    rw [← hm]
    have e : 1 * m + (1+c) * -1.89 - 0.17 * 1
        + (1 * (log (0.3744*((1-n)+c)) - log c) + c * (0.3744 * 1/(0.3744*((1-n)+c)) - 1/c)) + 1/((1-n)+c)
        - n * (0.36 * 1/(1+0.36*c) + -1.89/m)
        = m - 1.89*(1+c) - 0.17 + (log (0.3744*((1-n)+c)) - log c) + n/((1-n)+c) + n * (1.89/m - 0.36/(1+0.36*c)) := by
      have h1 := m0.ne'
      have h2 := s0.ne'
      have h3 := c0.ne'
      have h4 : (1+0.36*c) ≠ 0 := by positivity
      have h5 : c/((1-n)+c) + 1/((1-n)+c) - 1 = n/((1-n)+c) := by field_simp; ring
      have h6 : c * (0.3744 * 1/(0.3744*((1-n)+c)) - 1/c) = c/((1-n)+c) - 1 := by field_simp
      rw [h6, ← h5]; ring
    rw [e]
    -- the logarithm
    have lg : log (0.3744*(0.9+c)/c) ≤ log (0.3744*((1-n)+c)) - log c := by
      rw [← log_div (mul_pos (by norm_num) s0).ne' c0.ne']
      refine log_le_log (div_pos (mul_pos (by norm_num) (by linarith)) c0) ?_
      exact div_le_div_of_nonneg_right (by linarith) c0.le
    have low : 1.581 - 2.69*c ≤ log (0.3744*(0.9+c)/c) := by
      have h1 : log (0.3744*(0.9+c)/c) = log (0.3744*(0.9+c)/(c*10)) + log 10 := by
        rw [← log_mul (div_pos (mul_pos (by norm_num) (by linarith)) (by positivity)).ne' (by norm_num)]
        congr 1; field_simp
      have h2 : log 3.744 ≤ log (0.3744*(0.9+c)/c) - (1 - c*10/(0.9+c))*0 := by
        rw [mul_zero, sub_zero]
        refine log_le_log (by norm_num) ?_
        rw [le_div_iff₀ c0]; linarith only [c1]
      have h3 : log (3.744/(0.3744*(0.9+c)/c)) ≤ 3.744/(0.3744*(0.9+c)/c) - 1 :=
        log_le_sub_one_of_pos (div_pos (by norm_num) (div_pos (mul_pos (by norm_num) (by linarith)) c0))
      have h4 : 3.744/(0.3744*(0.9+c)/c) = 10*c/(0.9+c) := by
        have : 0.9 + c ≠ 0 := by positivity
        have := c0.ne'
        field_simp; ring
      rw [log_div (by norm_num) (div_pos (mul_pos (by norm_num) (by linarith)) c0).ne', h4] at h3
      have h5 : 1 - 10*c/(0.9+c) ≥ 2.69*(0.1-c) + 0 := by
        have e : 1 - 10*c/(0.9+c) = 9*(0.1-c)/(0.9+c) := by
          have : 0.9 + c ≠ 0 := by positivity
          field_simp; ring
        rw [e, add_zero, ge_iff_le, le_div_iff₀ (by positivity)]
        nlinarith only [mul_nonneg (show 0 ≤ 0.1 - c by linarith) (show 0 ≤ 6.579 - 2.69*c by linarith)]
      have a := s10_log (y := 3.744/2) (by norm_num)
      rw [log_div (x := (3.744:ℝ)) (by norm_num) (by norm_num)] at a
      norm_num at a
      have l2 := log_two_gt_d9
      have e9 : log 3.744 = log (468/125) := by norm_num
      linarith only [h3, h5, a.1, e9, l2]
    have q1 : 0.479 + 1.89*c/0.479 ≤ m + 1.89*c/m := by
      have e : m + 1.89*c/m - (0.479 + 1.89*c/0.479) = (m - 0.479) * (1 - 1.89*c/(0.479*m)) := by
        have := m0.ne'
        field_simp; ring
      have h1 : 1.89*c/(0.479*m) ≤ 1 := by
        rw [div_le_one (mul_pos (by norm_num) m0)]; linarith only [c1, m1]
      have := mul_nonneg (show 0 ≤ m - 0.479 by linarith) (show 0 ≤ 1 - 1.89*c/(0.479*m) by linarith)
      linarith only [e, this]
    have q2 : c * (1 + 1.89/m - 0.36) ≤ n/((1-n)+c) + n * (1.89/m - 0.36/(1+0.36*c)) := by
      have h1 : n ≤ n/((1-n)+c) := by rw [le_div_iff₀ s0]; nlinarith only [n00, s1]
      have h2 : 0.36/(1+0.36*c) ≤ 0.36 := by rw [div_le_iff₀ (by positivity)]; linarith only [c0]
      have h3 : 0.36 ≤ 1.89/m := by
        rw [le_div_iff₀ m0]
        have : m ≤ 0.7 := by rw [hm]; linarith only [c0, n1]
        linarith only [this]
      have h4 := mul_le_mul_of_nonneg_left h2 n00.le
      have h5 := mul_le_mul_of_nonneg_right hc.2 (show 0 ≤ 1 + 1.89/m - 0.36 by linarith only [h3])
      linarith only [h1, h4, h5]
    have q3 : c * (1.89/m) = 1.89*c/m := by ring
    have s1 : 0.479 + 3.9457*c ≤ m + 1.89*c/m := by
      have : 1.89*c/0.479 = (1.89/0.479)*c := by ring
      have h2 : 3.9457*c ≤ (1.89/0.479)*c := mul_le_mul_of_nonneg_right (by norm_num) c0.le
      linarith only [q1, this, h2]
    have s2 := low.trans lg
    have s3 : c * (1 + 1.89/m - 0.36) = c + 1.89*c/m - 0.36*c := by ring
    rw [s3] at q2
    obtain ⟨X, hX⟩ : ∃ X, X = log (0.3744*((1-n)+c)) - log c := ⟨_, rfl⟩
    obtain ⟨Y, hY⟩ : ∃ Y, Y = n/((1-n)+c) := ⟨_, rfl⟩
    obtain ⟨Z, hZ⟩ : ∃ Z, Z = n * (1.89/m - 0.36/(1+0.36*c)) := ⟨_, rfl⟩
    obtain ⟨V, hV⟩ : ∃ V, V = 1.89*c/m := ⟨_, rfl⟩
    rw [← hX, ← hY, ← hZ]
    rw [← hY, ← hZ, ← hV] at q2
    rw [← hX] at s2
    rw [← hV] at s1
    linarith only [s1, s2, q2, c0]
  have mono : MonotoneOn F (Icc b n) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc _ _) ?_ ?_ ?_
    · intro c hc
      obtain ⟨D, h, _⟩ := d c hc
      exact h.continuousAt.continuousWithinAt
    · intro c hc
      obtain ⟨D, h, _⟩ := d c (interior_subset hc)
      exact h.differentiableAt.differentiableWithinAt
    · intro c hc
      obtain ⟨D, h, h0⟩ := d c (interior_subset hc)
      rw [h.deriv]; exact h0
  have le := mono ⟨le_rfl, bn.le⟩ ⟨bn.le, le_rfl⟩ bn.le
  have Fn : F n ≤ 0.784 + 1.66*(n-0.085) := by
    have t := s10_tail n0 n1
    have em : 0.479 + 1.89*(0.10-n) - 1.14*(0.10-n) = 0.554 - 0.75*n := by ring
    have es : (1-n)+n = 1 := by ring
    have Y : 0.496 ≤ (1+0.36*n)*(0.554 - 0.75*n) := by
      nlinarith only [mul_nonneg (show 0 ≤ n - 0.07 by linarith) (show 0 ≤ 0.10 - n by linarith), n1]
    have m0 : 0 < 0.554 - 0.75*n := by linarith only [n1]
    have a0 : 0 < 1 + 0.36*n := by positivity
    have lY : log 0.496 ≤ log (1+0.36*n) + log (0.554 - 0.75*n) := by
      rw [← log_mul a0.ne' m0.ne']; exact log_le_log (by norm_num) Y
    have e6 : log (0.6708/n) = log (0.3744 * 1) - log n - log (0.24/0.430) := by
      rw [mul_one, ← log_div (by norm_num) (by linarith), ← log_div (div_pos (by norm_num) n00).ne' (by norm_num)]
      congr 1; field_simp; ring
    have F1 : F n = (1+n)*(0.554 - 0.75*n) - 0.17*n + n * (log (0.3744 * 1) - log n - log (0.24/0.430)) - log (1-n)
        - n * (log (1+0.36*n) + log (0.554 - 0.75*n) - log 0.496) := by
      simp only [hF, em, es, log_one]; ring
    rw [F1, ← e6]
    have := mul_le_mul_of_nonneg_left lY n00.le
    linarith only [t, this]
  refine le_trans ?_ (le.trans Fn)
  have m0 : 0 < M := lt_of_lt_of_le (by norm_num) (Mp b bn.le)
  have s0 : 0 < (1-n)+b := by linarith
  have e1 : log (1.56*((1-n)+b)*q'/b) = log (0.3744*((1-n)+b)) - log b + log (q'/0.24) := by
    rw [← log_div (mul_pos (by norm_num) s0).ne' b0.ne', ← log_mul (div_pos (mul_pos (by norm_num) s0) b0).ne'
      (div_pos qp (by norm_num)).ne']
    congr 1; have := b0.ne'; field_simp; ring
  have e2 : log (1 + b/(1-n)) = log ((1-n)+b) - log (1-n) := by
    have : (1:ℝ)-n ≠ 0 := by intro h; linarith
    rw [← log_div s0.ne' this]; congr 1; field_simp
  have e3 : log ((1+0.36*b)*M/0.496) = log (1+0.36*b) + log M - log 0.496 := by
    have a0 : 0 < 1 + 0.36*b := by positivity
    rw [log_div (mul_pos a0 m0).ne' (by norm_num), log_mul a0.ne' m0.ne']
  have e4 : log (q'/0.430) = log (q'/0.24) + log (0.24/0.430) := by
    rw [← log_mul (div_pos qp (by norm_num)).ne' (by norm_num)]; congr 1; field_simp
  have lq : 0 ≤ log (q'/0.24) := log_nonneg (by rw [le_div_iff₀ (by norm_num)]; linarith only [q'0])
  have := mul_nonneg (show 0 ≤ n - b by linarith) lq
  rw [e1, e2, e3, e4]
  simp only [hF]
  have eM : M = 0.479 + 1.89*(0.10-b) - 1.14*(0.10-n) := rfl
  rw [← eM]
  nlinarith only [this]

end
end Smol1
