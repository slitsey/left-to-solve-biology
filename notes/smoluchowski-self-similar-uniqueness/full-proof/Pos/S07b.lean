import Pos.S07a

/-! ASCENT-94 (1): the peak (PAPER.md 6669-6690), by the functions `H`, `L` of ASCENT-PEAK. -/
set_option linter.unusedSimpArgs false
set_option pp.maxSteps 400
namespace Smol1
open Real Set MeasureTheory

noncomputable section

/-- `H` with `mu = m`, `Q = q` -/
def s07_H (m q : ℝ) : ℝ :=
  (1 / 0.925) * (log 0.933 - log (1 + 0.925 * m) - log (0.933 - 0.925 * q))
    - (m * (log q + log (1 + 0.925 * m) - log 0.933) - m * log m)

/-- `L` with `n`, `M` -/
def s07_L (n M : ℝ) : ℝ := (1 - n) * (log 0.6 - log (1 - M)) - n * (log M - log 0.4)

/-- derivative of `H` along `mu = 1.65 (c - s)`, `Q = q0 + q1 s` -/
lemma s07_dH {c q0 q1 s : ℝ} (m0 : 0 < 1.65 * (c - s)) (q : 0 < q0 + q1 * s) (T : 0 < 0.933 - 0.925 * (q0 + q1 * s)) :
    HasDerivAt (fun y => s07_H (1.65 * (c - y)) (q0 + q1 * y))
      (q1 / (0.933 - 0.925 * (q0 + q1 * s)) - 1.65 * (c - s) * (q1 / (q0 + q1 * s))
        + 1.65 * (log (q0 + q1 * s) + log (1 + 0.925 * (1.65 * (c - s))) - log 0.933 - log (1.65 * (c - s)))) s := by
  have a : 0 < 1 + 0.925 * (1.65 * (c - s)) := by linarith
  have hm : HasDerivAt (fun y => 1.65 * (c - y)) (-1.65) s := by
    simpa using ((hasDerivAt_id s).const_sub c).const_mul 1.65
  have hq : HasDerivAt (fun y => q0 + q1 * y) q1 s := by
    simpa using ((hasDerivAt_id s).const_mul q1).const_add q0
  have h1 : HasDerivAt (fun y => log (1 + 0.925 * (1.65 * (c - y)))) (0.925 * (-1.65) / (1 + 0.925 * (1.65 * (c - s)))) s :=
    ((hm.const_mul 0.925).const_add 1).log a.ne'
  have h2 : HasDerivAt (fun y => log (0.933 - 0.925 * (q0 + q1 * y))) (-(0.925 * q1) / (0.933 - 0.925 * (q0 + q1 * s))) s :=
    ((hq.const_mul 0.925).const_sub 0.933).log T.ne'
  have h3 : HasDerivAt (fun y => log (q0 + q1 * y)) (q1 / (q0 + q1 * s)) s := hq.log q.ne'
  have h4 : HasDerivAt (fun y => log (1.65 * (c - y))) (-1.65 / (1.65 * (c - s))) s := hm.log m0.ne'
  have A := ((h1.const_sub (log 0.933)).sub h2).const_mul (1 / 0.925)
  have B := (hm.mul ((h3.add h1).sub_const (log 0.933))).sub (hm.mul h4)
  have e : (fun y => s07_H (1.65 * (c - y)) (q0 + q1 * y)) = _ := rfl
  refine (A.sub B).congr_deriv ?_
  have e1 : 1.65 * (c - s) * (-1.65 / (1.65 * (c - s))) = -1.65 := by
    rw [mul_div_assoc']; rw [div_eq_iff m0.ne']; ring
  have a' := a.ne'
  have T' := T.ne'
  have e2 : (1 / 0.925) * (-(0.925 * (-1.65) / (1 + 0.925 * (1.65 * (c - s))))
        - -(0.925 * q1) / (0.933 - 0.925 * (q0 + q1 * s)))
      = 1.65 / (1 + 0.925 * (1.65 * (c - s))) + q1 / (0.933 - 0.925 * (q0 + q1 * s)) := by
    field_simp; ring
  have e3 : 1.65 / (1 + 0.925 * (1.65 * (c - s))) - 1.65
      = 1.65 * (c - s) * (0.925 * (-1.65) / (1 + 0.925 * (1.65 * (c - s)))) := by
    generalize 1.65 * (c - s) = m at a' ⊢
    rw [div_sub' a', mul_div_assoc']
    congr 1; ring
  simp only [Pi.add_apply, Pi.sub_apply]
  rw [e2, e1]
  linear_combination e3

set_option maxHeartbeats 400000 in
/-- the convexity of `H - L` in `x` -/
lemma s07_conv {t : ℝ} (t0 : 0 ≤ t) (t1 : t ≤ 0.01) :
    ConvexOn ℝ (Icc t 0.07) (fun x => s07_H (1.65 * (0.07 - x)) (0.282 - 0.45 * t + 0.35 * x)
      - s07_L (0.07 - t) (0.487 - 0.49 * t + 1.96 * x)) := by
  set q0 := 0.282 - 0.45 * t with hq0
  set n := 0.07 - t with hn
  set M0 := 0.487 - 0.49 * t with hM0
  have B : ∀ x ∈ Icc t 0.07, 0 ≤ 1.65 * (0.07 - x) ∧ 0 < q0 + 0.35 * x ∧ 0 < 0.933 - 0.925 * (q0 + 0.35 * x) ∧
      0 < M0 + 1.96 * x ∧ 0 < 1 - (M0 + 1.96 * x) := by
    intro x hx
    obtain ⟨h1, h2⟩ := hx
    rw [hq0, hM0]
    refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> linarith
  have e : (fun x => s07_H (1.65 * (0.07 - x)) (q0 + 0.35 * x) - s07_L n (M0 + 1.96 * x)) = fun x =>
      ((1 / 0.925) * (log 0.933 - log (1 + 0.925 * (1.65 * (0.07 - x))) - log (0.933 - 0.925 * (q0 + 0.35 * x)))
        - (1.65 * (0.07 - x) * (log (q0 + 0.35 * x) + log (1 + 0.925 * (1.65 * (0.07 - x))) - log 0.933)
          - 1.65 * (0.07 - x) * log (1.65 * (0.07 - x))))
        - s07_L n (M0 + 1.96 * x) := rfl
  have c : ContinuousOn (fun x => s07_H (1.65 * (0.07 - x)) (q0 + 0.35 * x) - s07_L n (M0 + 1.96 * x)) (Icc t 0.07) := by
    rw [e]
    have p1 : ∀ x ∈ Icc t 0.07, 1 + 0.925 * (1.65 * (0.07 - x)) ≠ 0 := fun x hx => by
      have := (B x hx).1; positivity
    have c1 : ContinuousOn (fun x => log (1 + 0.925 * (1.65 * (0.07 - x)))) (Icc t 0.07) :=
      (Continuous.continuousOn (by fun_prop)).log p1
    have c2 : ContinuousOn (fun x => log (0.933 - 0.925 * (q0 + 0.35 * x))) (Icc t 0.07) :=
      (Continuous.continuousOn (by fun_prop)).log fun x hx => (B x hx).2.2.1.ne'
    have c3 : ContinuousOn (fun x => log (q0 + 0.35 * x)) (Icc t 0.07) :=
      (Continuous.continuousOn (by fun_prop)).log fun x hx => (B x hx).2.1.ne'
    have c4 : Continuous (fun x : ℝ => 1.65 * (0.07 - x) * log (1.65 * (0.07 - x))) :=
      continuous_mul_log.comp (f := fun x : ℝ => 1.65 * (0.07 - x)) (by fun_prop)
    have c5 : ContinuousOn (fun x => s07_L n (M0 + 1.96 * x)) (Icc t 0.07) := by
      unfold s07_L
      have d1 : ContinuousOn (fun x => log (1 - (M0 + 1.96 * x))) (Icc t 0.07) :=
        (Continuous.continuousOn (by fun_prop)).log fun x hx => (B x hx).2.2.2.2.ne'
      have d2 : ContinuousOn (fun x => log (M0 + 1.96 * x)) (Icc t 0.07) :=
        (Continuous.continuousOn (by fun_prop)).log fun x hx => (B x hx).2.2.2.1.ne'
      exact (continuousOn_const.mul (continuousOn_const.sub d1)).sub
        (continuousOn_const.mul (d2.sub continuousOn_const))
    have cm : Continuous (fun x : ℝ => 1.65 * (0.07 - x)) := by fun_prop
    exact ((continuousOn_const.mul ((continuousOn_const.sub c1).sub c2)).sub
      ((cm.continuousOn.mul ((c3.add c1).sub continuousOn_const)).sub c4.continuousOn)).sub c5
  have key : ∀ x ∈ Ioo t 0.07,
      HasDerivAt (fun x => s07_H (1.65 * (0.07 - x)) (q0 + 0.35 * x) - s07_L n (M0 + 1.96 * x))
        (0.35 / (0.933 - 0.925 * (q0 + 0.35 * x)) - 1.65 * (0.07 - x) * (0.35 / (q0 + 0.35 * x))
          + 1.65 * (log (q0 + 0.35 * x) + log (1 + 0.925 * (1.65 * (0.07 - x))) - log 0.933 - log (1.65 * (0.07 - x)))
          - ((1 - n) * (1.96 / (1 - (M0 + 1.96 * x))) - n * (1.96 / (M0 + 1.96 * x)))) x ∧
      HasDerivAt (fun x => 0.35 / (0.933 - 0.925 * (q0 + 0.35 * x)) - 1.65 * (0.07 - x) * (0.35 / (q0 + 0.35 * x))
          + 1.65 * (log (q0 + 0.35 * x) + log (1 + 0.925 * (1.65 * (0.07 - x))) - log 0.933 - log (1.65 * (0.07 - x)))
          - ((1 - n) * (1.96 / (1 - (M0 + 1.96 * x))) - n * (1.96 / (M0 + 1.96 * x))))
        (0.925 * 0.35 ^ 2 / (0.933 - 0.925 * (q0 + 0.35 * x)) ^ 2 + 2 * 1.65 * (0.35 / (q0 + 0.35 * x))
          + 1.65 * (0.07 - x) * (0.35 / (q0 + 0.35 * x)) ^ 2
          + 1.65 ^ 2 / (1.65 * (0.07 - x) * (1 + 0.925 * (1.65 * (0.07 - x))))
          - 1.96 ^ 2 * ((1 - n) / (1 - (M0 + 1.96 * x)) ^ 2 + n / (M0 + 1.96 * x) ^ 2)) x := by
    intro x hx
    obtain ⟨_, q, T, M, M1⟩ := B x (Ioo_subset_Icc_self hx)
    have m0 : 0 < 1.65 * (0.07 - x) := by have := hx.2; linarith
    have a : 0 < 1 + 0.925 * (1.65 * (0.07 - x)) := by linarith
    have hm : HasDerivAt (fun y : ℝ => 1.65 * (0.07 - y)) (-1.65) x := by
      simpa using ((hasDerivAt_id x).const_sub 0.07).const_mul 1.65
    have hq : HasDerivAt (fun y => q0 + 0.35 * y) 0.35 x := by
      simpa using ((hasDerivAt_id x).const_mul 0.35).const_add q0
    have hM : HasDerivAt (fun y => M0 + 1.96 * y) 1.96 x := by
      simpa using ((hasDerivAt_id x).const_mul 1.96).const_add M0
    have hM1 : HasDerivAt (fun y => 1 - (M0 + 1.96 * y)) (-1.96) x := hM.const_sub 1
    have hT : HasDerivAt (fun y => 0.933 - 0.925 * (q0 + 0.35 * y)) (-(0.925 * 0.35)) x :=
      (hq.const_mul 0.925).const_sub 0.933
    constructor
    · have A := s07_dH m0 q T
      have Lm : HasDerivAt (fun y => s07_L n (M0 + 1.96 * y))
          ((1 - n) * (1.96 / (1 - (M0 + 1.96 * x))) - n * (1.96 / (M0 + 1.96 * x))) x := by
        have := (((hM1.log M1.ne').const_sub (log 0.6)).const_mul (1 - n)).sub
          (((hM.log M.ne').sub_const (log 0.4)).const_mul n)
        refine this.congr_deriv ?_
        ring
      exact A.sub Lm
    · have a1 := (hasDerivAt_const x (0.35:ℝ)).div hT T.ne'
      have a2 := hm.mul ((hasDerivAt_const x (0.35:ℝ)).div hq q.ne')
      have a3 := ((((hq.log q.ne').add (((hm.const_mul 0.925).const_add 1).log a.ne')).sub_const (log 0.933)).sub
        (hm.log m0.ne')).const_mul 1.65
      have a4 := (((hasDerivAt_const x (1.96:ℝ)).div hM1 M1.ne').const_mul (1 - n)).sub
        (((hasDerivAt_const x (1.96:ℝ)).div hM M.ne').const_mul n)
      have := ((a1.sub a2).add a3).sub a4
      refine this.congr_deriv ?_
      have m' : (0:ℝ) < 0.07 - x := by have := hx.2; linarith
      simp only [Pi.sub_apply, Pi.add_apply, Pi.mul_apply, Pi.div_apply]
      generalize q0 + 0.35 * x = Qv at q T ⊢
      generalize 0.933 - 0.925 * Qv = D1 at T ⊢
      generalize 1 - (M0 + 1.96 * x) = Av at M1 ⊢
      generalize M0 + 1.96 * x = Mv at M ⊢
      generalize 0.07 - x = bv at m' ⊢
      have B0 : (0:ℝ) < 1 + 0.925 * (1.65 * bv) := by linarith
      obtain ⟨B, hB⟩ : ∃ B, B = 1 + 0.925 * (1.65 * bv) := ⟨_, rfl⟩
      rw [← hB]; rw [← hB] at B0
      have key : 1.65 * (-1.65 * 0.925 / B - -1.65 / (1.65 * bv)) = 1.65 ^ 2 / (1.65 * bv * B) := by
        have := B0.ne'
        have := m'.ne'
        have hB0 : (1:ℝ) + 0.925 * (1.65 * bv) ≠ 0 := hB ▸ B0.ne'
        rw [hB]
        field_simp
        ring
      have q' := q.ne'
      have T' := T.ne'
      have M' := M.ne'
      have M1' := M1.ne'
      rw [← key]
      field_simp
      ring
  refine convexOn_of_hasDerivWithinAt2_nonneg (convex_Icc _ _) c
    (f' := fun x => 0.35 / (0.933 - 0.925 * (q0 + 0.35 * x)) - 1.65 * (0.07 - x) * (0.35 / (q0 + 0.35 * x))
          + 1.65 * (log (q0 + 0.35 * x) + log (1 + 0.925 * (1.65 * (0.07 - x))) - log 0.933 - log (1.65 * (0.07 - x)))
          - ((1 - n) * (1.96 / (1 - (M0 + 1.96 * x))) - n * (1.96 / (M0 + 1.96 * x))))
    (f'' := fun x => 0.925 * 0.35 ^ 2 / (0.933 - 0.925 * (q0 + 0.35 * x)) ^ 2 + 2 * 1.65 * (0.35 / (q0 + 0.35 * x))
          + 1.65 * (0.07 - x) * (0.35 / (q0 + 0.35 * x)) ^ 2
          + 1.65 ^ 2 / (1.65 * (0.07 - x) * (1 + 0.925 * (1.65 * (0.07 - x))))
          - 1.96 ^ 2 * ((1 - n) / (1 - (M0 + 1.96 * x)) ^ 2 + n / (M0 + 1.96 * x) ^ 2))
    (fun x hx => by rw [interior_Icc] at hx; exact (key x hx).1.hasDerivWithinAt)
    (fun x hx => by rw [interior_Icc] at hx; exact (key x hx).2.hasDerivWithinAt) (fun x hx => ?_)
  rw [interior_Icc] at hx
  obtain ⟨_, q, T, M, M1⟩ := B x (Ioo_subset_Icc_self hx)
  set b := 0.07 - x with hb
  have b0 : 0 < b := by have := hx.2; linarith
  have b7 : b ≤ 0.07 := by have := hx.1; linarith
  have eM : 1 - (M0 + 1.96 * x) = 0.3758 + 1.96 * b + 0.49 * t := by rw [hM0, hb]; ring
  have Mlo : 0.487 ≤ M0 + 1.96 * x := by have := hx.1; rw [hM0]; linarith
  have d0 : 0 < 0.3758 + 1.96 * b := by linarith
  -- `L'' ≤ 1.65 / (b (1 + .925 · 1.65 b))`
  have L1 : (1 - n) / (1 - (M0 + 1.96 * x)) ^ 2 ≤ 0.94 / (0.3758 + 1.96 * b) ^ 2 :=
    div_le_div₀ (by norm_num) (by rw [hn]; linarith) (pow_pos d0 2)
      (pow_le_pow_left₀ d0.le (by rw [eM]; linarith) 2)
  have L2 : n / (M0 + 1.96 * x) ^ 2 ≤ 0.07 / 0.487 ^ 2 :=
    div_le_div₀ (by norm_num) (by rw [hn]; linarith) (by norm_num) (pow_le_pow_left₀ (by norm_num) Mlo 2)
  have A : b / (0.3758 + 1.96 * b) ^ 2 ≤ 0.26601 := by
    rw [div_le_iff₀ (pow_pos d0 2)]
    nlinarith only [b0, b7, mul_nonneg b0.le (sub_nonneg.2 b7)]
  have K : 1.96 ^ 2 * (0.94 / (0.3758 + 1.96 * b) ^ 2 + 0.07 / 0.487 ^ 2) ≤ 1.65 ^ 2 / (1.65 * b * (1 + 0.925 * (1.65 * b))) := by
    rw [le_div_iff₀ (by positivity)]
    have e : 1.96 ^ 2 * (0.94 / (0.3758 + 1.96 * b) ^ 2 + 0.07 / 0.487 ^ 2) * (1.65 * b * (1 + 0.925 * (1.65 * b)))
        = 1.96 ^ 2 * 1.65 * (1 + 0.925 * (1.65 * b)) * (0.94 * (b / (0.3758 + 1.96 * b) ^ 2) + 0.07 / 0.487 ^ 2 * b) := by
      ring
    rw [e]
    have u : 1 + 0.925 * (1.65 * b) ≤ 1.1069 := by linarith
    have v : 0.94 * (b / (0.3758 + 1.96 * b) ^ 2) + 0.07 / 0.487 ^ 2 * b ≤ 0.2708 := by
      have : (0.07:ℝ) / 0.487 ^ 2 * b ≤ 0.07 / 0.487 ^ 2 * 0.07 := mul_le_mul_of_nonneg_left b7 (by norm_num)
      norm_num at this ⊢; linarith
    have v0 : 0 ≤ 0.94 * (b / (0.3758 + 1.96 * b) ^ 2) + 0.07 / 0.487 ^ 2 * b := by positivity
    have := mul_le_mul u v v0 (by norm_num : (0:ℝ) ≤ 1.1069)
    have := mul_le_mul_of_nonneg_left this (show (0:ℝ) ≤ 1.96 ^ 2 * 1.65 by norm_num)
    norm_num at this ⊢; linarith
  have Ls := (mul_le_mul_of_nonneg_left (add_le_add L1 L2) (by norm_num : (0:ℝ) ≤ 1.96 ^ 2)).trans K
  have p1 : 0 ≤ 0.925 * 0.35 ^ 2 / (0.933 - 0.925 * (q0 + 0.35 * x)) ^ 2 := by positivity
  have p2 : 0 ≤ 2 * 1.65 * (0.35 / (q0 + 0.35 * x)) := by have := q.le; positivity
  have p3 : 0 ≤ 1.65 * b * (0.35 / (q0 + 0.35 * x)) ^ 2 := by have := b0.le; positivity
  linarith

/-- the edge `x = t` -/
lemma s07_edge1 : AntitoneOn (fun t => s07_H (1.65 * (0.07 - t)) (0.282 + -0.10 * t)
    - s07_L (0.07 - t) (0.487 + 1.47 * t)) (Icc 0 0.01) := by
  have key : ∀ t ∈ Icc (0:ℝ) 0.01, ∃ d, HasDerivAt (fun t => s07_H (1.65 * (0.07 - t)) (0.282 + -0.10 * t)
      - s07_L (0.07 - t) (0.487 + 1.47 * t)) d t ∧ d ≤ 0 := by
    intro t ⟨t0, t1⟩
    have m0 : 0 < 1.65 * (0.07 - t) := by linarith
    have q : (0:ℝ) < 0.282 + -0.10 * t := by linarith
    have T : (0:ℝ) < 0.933 - 0.925 * (0.282 + -0.10 * t) := by linarith
    have M : (0:ℝ) < 0.487 + 1.47 * t := by linarith
    have M1 : (0:ℝ) < 1 - (0.487 + 1.47 * t) := by linarith
    have hM : HasDerivAt (fun y => 0.487 + 1.47 * y) 1.47 t := by
      simpa using ((hasDerivAt_id t).const_mul 1.47).const_add 0.487
    have hM1 : HasDerivAt (fun y => 1 - (0.487 + 1.47 * y)) (-1.47) t := hM.const_sub 1
    have hn : HasDerivAt (fun y : ℝ => 0.07 - y) (-1) t := (hasDerivAt_id t).const_sub 0.07
    have hn1 : HasDerivAt (fun y : ℝ => 1 - (0.07 - y)) 1 t := by simpa using hn.const_sub 1
    have A := s07_dH m0 q T
    have Lm := (hn1.mul ((hM1.log M1.ne').const_sub (log 0.6))).sub (hn.mul ((hM.log M.ne').sub_const (log 0.4)))
    refine ⟨_, A.sub Lm, ?_⟩
    have H1 : -0.10 / (0.933 - 0.925 * (0.282 + -0.10 * t)) - 1.65 * (0.07 - t) * (-0.10 / (0.282 + -0.10 * t)) ≤ 0 := by
      have e : -0.10 / (0.933 - 0.925 * (0.282 + -0.10 * t)) - 1.65 * (0.07 - t) * (-0.10 / (0.282 + -0.10 * t))
          = -0.10 * (1 / (0.933 - 0.925 * (0.282 + -0.10 * t)) - 1.65 * (0.07 - t) / (0.282 + -0.10 * t)) := by ring
      have a : 1 ≤ 1 / (0.933 - 0.925 * (0.282 + -0.10 * t)) := by rw [le_div_iff₀ T]; linarith
      have b' : 1.65 * (0.07 - t) / (0.282 + -0.10 * t) ≤ 1 := by rw [div_le_one q]; linarith
      rw [e]; linarith
    have Λ : log (0.282 + -0.10 * t) + log (1 + 0.925 * (1.65 * (0.07 - t))) - log 0.933 - log (1.65 * (0.07 - t))
        ≤ 1.26 := by
      have a : 0 < 1 + 0.925 * (1.65 * (0.07 - t)) := by linarith
      rw [← log_mul q.ne' a.ne', ← log_div (mul_pos q a).ne' (by norm_num),
        ← log_div (div_pos (mul_pos q a) (by norm_num)).ne' m0.ne']
      have le : (0.282 + -0.10 * t) * (1 + 0.925 * (1.65 * (0.07 - t))) / 0.933 / (1.65 * (0.07 - t)) ≤ 3.5 := by
        rw [div_le_iff₀ m0, div_le_iff₀ (by norm_num)]
        nlinarith only [t0, t1, mul_nonneg t0 (sub_nonneg.2 t1)]
      refine (log_le_log (div_pos (div_pos (mul_pos q a) (by norm_num)) m0) le).trans ?_
      have e : log 3.5 = log (1 - 0.125) + 2 * log 2 := by
        have : (3.5:ℝ) = (1 - 0.125) * 2 ^ 2 := by norm_num
        rw [this, log_mul (by norm_num) (by norm_num), log_pow]; push_cast; ring
      have h := (s07_log (x := 0.125) (by norm_num [abs_of_nonneg]) 5).2
      have := log_two_lt_d9
      norm_num [Finset.sum_range_succ, abs_of_nonneg] at h e ⊢; linarith
    have L0 : 0 ≤ (log 0.6 - log (1 - (0.487 + 1.47 * t))) + (log (0.487 + 1.47 * t) - log 0.4) := by
      have a : log (1 - (0.487 + 1.47 * t)) ≤ log 0.6 := log_le_log M1 (by linarith)
      have b' : log 0.4 ≤ log (0.487 + 1.47 * t) := log_le_log (by norm_num) (by linarith)
      linarith
    have L1 : 2.4 ≤ (1 - (0.07 - t)) * (1.47 / (1 - (0.487 + 1.47 * t))) - (0.07 - t) * (1.47 / (0.487 + 1.47 * t)) := by
      have a : 0.93 / 0.513 ≤ (1 - (0.07 - t)) / (1 - (0.487 + 1.47 * t)) :=
        div_le_div₀ (by linarith) (by linarith) M1 (by linarith)
      have b' : (0.07 - t) / (0.487 + 1.47 * t) ≤ 0.07 / 0.487 :=
        div_le_div₀ (by norm_num) (by linarith) (by norm_num) (by linarith)
      have e : (1 - (0.07 - t)) * (1.47 / (1 - (0.487 + 1.47 * t))) - (0.07 - t) * (1.47 / (0.487 + 1.47 * t))
          = 1.47 * ((1 - (0.07 - t)) / (1 - (0.487 + 1.47 * t)) - (0.07 - t) / (0.487 + 1.47 * t)) := by ring
      rw [e]
      norm_num at a b' ⊢
      linarith
    have eL : 1 * (log 0.6 - log (1 - (0.487 + 1.47 * t))) + (1 - (0.07 - t)) * -(-1.47 / (1 - (0.487 + 1.47 * t)))
        - (-1 * (log (0.487 + 1.47 * t) - log 0.4) + (0.07 - t) * (1.47 / (0.487 + 1.47 * t)))
        = (log 0.6 - log (1 - (0.487 + 1.47 * t))) + (log (0.487 + 1.47 * t) - log 0.4)
          + ((1 - (0.07 - t)) * (1.47 / (1 - (0.487 + 1.47 * t))) - (0.07 - t) * (1.47 / (0.487 + 1.47 * t))) := by ring
    rw [eL]
    linarith
  refine antitoneOn_of_deriv_nonpos (convex_Icc _ _) (fun t ht => ?_) (fun t ht => ?_) (fun t ht => ?_)
  · obtain ⟨d, h, _⟩ := key t ht; exact h.continuousAt.continuousWithinAt
  · obtain ⟨d, h, _⟩ := key t (interior_subset ht); exact h.differentiableAt.differentiableWithinAt
  · obtain ⟨d, h, h0⟩ := key t (interior_subset ht); rw [h.deriv]; exact h0

/-- the edge `x = .07` (`b = 0`) -/
lemma s07_edge2 : AntitoneOn (fun t => s07_H 0 (0.3065 + -0.45 * t) - s07_L (0.07 - t) (0.6242 + -0.49 * t)) (Icc 0 0.01) := by
  have key : ∀ t ∈ Icc (0:ℝ) 0.01, ∃ d, HasDerivAt (fun t => s07_H 0 (0.3065 + -0.45 * t)
      - s07_L (0.07 - t) (0.6242 + -0.49 * t)) d t ∧ d ≤ 0 := by
    intro t ⟨t0, t1⟩
    have T : (0:ℝ) < 0.933 - 0.925 * (0.3065 + -0.45 * t) := by linarith
    have M : (0:ℝ) < 0.6242 + -0.49 * t := by linarith
    have M1 : (0:ℝ) < 1 - (0.6242 + -0.49 * t) := by linarith
    have hq : HasDerivAt (fun y => 0.3065 + -0.45 * y) (-0.45) t := by
      simpa using ((hasDerivAt_id t).const_mul (-0.45)).const_add 0.3065
    have hM : HasDerivAt (fun y => 0.6242 + -0.49 * y) (-0.49) t := by
      simpa using ((hasDerivAt_id t).const_mul (-0.49)).const_add 0.6242
    have hM1 : HasDerivAt (fun y => 1 - (0.6242 + -0.49 * y)) (0.49) t := by simpa using hM.const_sub 1
    have hn : HasDerivAt (fun y : ℝ => 0.07 - y) (-1) t := (hasDerivAt_id t).const_sub 0.07
    have hn1 : HasDerivAt (fun y : ℝ => 1 - (0.07 - y)) 1 t := by simpa using hn.const_sub 1
    have e : (fun t => s07_H 0 (0.3065 + -0.45 * t) - s07_L (0.07 - t) (0.6242 + -0.49 * t)) = fun t =>
        (1 / 0.925) * (log 0.933 - log (0.933 - 0.925 * (0.3065 + -0.45 * t))) - s07_L (0.07 - t) (0.6242 + -0.49 * t) := by
      funext y; simp [s07_H]
    rw [e]
    have A := ((((hq.const_mul 0.925).const_sub 0.933).log T.ne').const_sub (log 0.933)).const_mul (1 / 0.925)
    have Lm := (hn1.mul ((hM1.log M1.ne').const_sub (log 0.6))).sub (hn.mul ((hM.log M.ne').sub_const (log 0.4)))
    refine ⟨_, A.sub Lm, ?_⟩
    have H1 : 1 / 0.925 * -(-(0.925 * -0.45) / (0.933 - 0.925 * (0.3065 + -0.45 * t))) ≤ -0.65 := by
      have e : 1 / 0.925 * -(-(0.925 * -0.45) / (0.933 - 0.925 * (0.3065 + -0.45 * t)))
          = -(0.45 / (0.933 - 0.925 * (0.3065 + -0.45 * t))) := by ring
      have a : 0.65 ≤ 0.45 / (0.933 - 0.925 * (0.3065 + -0.45 * t)) := by rw [le_div_iff₀ T]; linarith
      rw [e]; linarith
    have L0 : 0.89 ≤ (log 0.6 - log (1 - (0.6242 + -0.49 * t))) + (log (0.6242 + -0.49 * t) - log 0.4) := by
      have le : 2.44 ≤ 0.6 * (0.6242 + -0.49 * t) / (0.4 * (1 - (0.6242 + -0.49 * t))) := by
        rw [le_div_iff₀ (by linarith)]; linarith
      have l := log_le_log (by norm_num) le
      rw [log_div (mul_pos (by norm_num) M).ne' (mul_pos (by norm_num) M1).ne',
        log_mul (by norm_num) M.ne', log_mul (by norm_num) M1.ne'] at l
      have : 0.89 ≤ log 2.44 := by
        have e : log 2.44 = log (1 - 0.39) + 2 * log 2 := by
          have : (2.44:ℝ) = (1 - 0.39) * 2 ^ 2 := by norm_num
          rw [this, log_mul (by norm_num) (by norm_num), log_pow]; push_cast; ring
        have h := (s07_log (x := 0.39) (by norm_num [abs_of_nonneg]) 10).1
        have := log_two_gt_d9
        norm_num [Finset.sum_range_succ, abs_of_nonneg] at h e ⊢; linarith
      linarith
    have L1 : (1 - (0.07 - t)) * (0.49 / (1 - (0.6242 + -0.49 * t))) - (0.07 - t) * (0.49 / (0.6242 + -0.49 * t)) ≤ 1.23 := by
      have a : (1 - (0.07 - t)) / (1 - (0.6242 + -0.49 * t)) ≤ 0.94 / 0.3758 :=
        div_le_div₀ (by norm_num) (by linarith) (by norm_num) (by linarith)
      have b' : 0 ≤ (0.07 - t) * (0.49 / (0.6242 + -0.49 * t)) := mul_nonneg (by linarith) (div_nonneg (by norm_num) M.le)
      have e : (1 - (0.07 - t)) * (0.49 / (1 - (0.6242 + -0.49 * t)))
          = 0.49 * ((1 - (0.07 - t)) / (1 - (0.6242 + -0.49 * t))) := by ring
      rw [e]
      norm_num at a b' ⊢
      linarith
    have eL : 1 * (log 0.6 - log (1 - (0.6242 + -0.49 * t))) + (1 - (0.07 - t)) * -(0.49 / (1 - (0.6242 + -0.49 * t)))
        - (-1 * (log (0.6242 + -0.49 * t) - log 0.4) + (0.07 - t) * (-0.49 / (0.6242 + -0.49 * t)))
        = (log 0.6 - log (1 - (0.6242 + -0.49 * t))) + (log (0.6242 + -0.49 * t) - log 0.4)
          - ((1 - (0.07 - t)) * (0.49 / (1 - (0.6242 + -0.49 * t))) - (0.07 - t) * (0.49 / (0.6242 + -0.49 * t))) := by ring
    rw [eL]
    linarith
  refine antitoneOn_of_deriv_nonpos (convex_Icc _ _) (fun t ht => ?_) (fun t ht => ?_) (fun t ht => ?_)
  · obtain ⟨d, h, _⟩ := key t ht; exact h.continuousAt.continuousWithinAt
  · obtain ⟨d, h, _⟩ := key t (interior_subset ht); exact h.differentiableAt.differentiableWithinAt
  · obtain ⟨d, h, h0⟩ := key t (interior_subset ht); rw [h.deriv]; exact h0

lemma s07_vert1 : s07_H (1.65 * 0.07) 0.282 - s07_L 0.07 0.487 < -0.0015 := by
  have l2 := log_two_lt_d9
  have l2' := log_two_gt_d9
  have key : ∀ (y x : ℝ) (k : ℕ), y * 2 ^ k = 1 - x → 0 < y → log y = log (1 - x) - k * log 2 := by
    intro y x k e y0
    rw [← e, log_mul y0.ne' (by positivity), log_pow]; ring
  have a1 := key 0.933 0.067 0 (by norm_num) (by norm_num)
  have a2 := key (1 + 0.925 * (1.65 * 0.07)) (1 - (1 + 0.925 * (1.65 * 0.07))) 0 (by ring) (by norm_num)
  have a3 := key (0.933 - 0.925 * 0.282) (1 - (0.933 - 0.925 * 0.282) * 2) 1 (by ring) (by norm_num)
  have a4 := key 0.282 (1 - 0.282 * 4) 2 (by ring) (by norm_num)
  have a5 := key (1.65 * 0.07) (1 - (1.65 * 0.07) * 8) 3 (by ring) (by norm_num)
  have a6 := key 0.6 (-0.2) 1 (by norm_num) (by norm_num)
  have a7 := key (1 - 0.487) (1 - (1 - 0.487) * 2) 1 (by ring) (by norm_num)
  have a8 := key 0.487 (1 - 0.487 * 2) 1 (by ring) (by norm_num)
  have a9 := key 0.4 0.2 1 (by norm_num) (by norm_num)
  have b1 := s07_log (x := 0.067) (by norm_num [abs_of_nonneg]) 5
  have b2 := s07_log (x := 1 - (1 + 0.925 * (1.65 * 0.07))) (by norm_num [abs_of_nonpos]) 5
  have b3 := s07_log (x := 1 - (0.933 - 0.925 * 0.282) * 2) (by norm_num [abs_of_nonpos]) 10
  have b4 := s07_log (x := 1 - 0.282 * 4) (by norm_num [abs_of_nonpos]) 7
  have b5 := s07_log (x := 1 - (1.65 * 0.07) * 8) (by norm_num [abs_of_nonneg]) 5
  have b6 := s07_log (x := -0.2) (by norm_num [abs_of_nonpos]) 8
  have b7 := s07_log (x := 1 - (1 - 0.487) * 2) (by norm_num [abs_of_nonpos]) 4
  have b8 := s07_log (x := 1 - 0.487 * 2) (by norm_num [abs_of_nonneg]) 4
  have b9 := s07_log (x := 0.2) (by norm_num [abs_of_nonneg]) 8
  unfold s07_H s07_L
  norm_num [Finset.sum_range_succ, abs_of_nonneg, abs_of_nonpos] at a1 a2 a3 a4 a5 a6 a7 a8 a9 b1 b2 b3 b4 b5 b6 b7 b8 b9 ⊢
  linarith [b1.1, b1.2, b2.1, b2.2, b3.1, b3.2, b4.1, b4.2, b5.1, b5.2, b6.1, b6.2, b7.1, b7.2, b8.1, b8.2, b9.1, b9.2]

lemma s07_vert2 : s07_H 0 0.3065 - s07_L 0.07 0.6242 < -0.0015 := by
  have l2 := log_two_lt_d9
  have l2' := log_two_gt_d9
  have key : ∀ (y x : ℝ) (k : ℕ), y * 2 ^ k = 1 - x → 0 < y → log y = log (1 - x) - k * log 2 := by
    intro y x k e y0
    rw [← e, log_mul y0.ne' (by positivity), log_pow]; ring
  have a1 := key 0.933 0.067 0 (by norm_num) (by norm_num)
  have a3 := key (0.933 - 0.925 * 0.3065) (1 - (0.933 - 0.925 * 0.3065) * 2) 1 (by ring) (by norm_num)
  have a6 := key 0.6 (-0.2) 1 (by norm_num) (by norm_num)
  have a7 := key (1 - 0.6242) (1 - (1 - 0.6242) * 2) 1 (by ring) (by norm_num)
  have a8 := key 0.6242 (1 - 0.6242 * 2) 1 (by ring) (by norm_num)
  have a9 := key 0.4 0.2 1 (by norm_num) (by norm_num)
  have b1 := s07_log (x := 0.067) (by norm_num [abs_of_nonneg]) 5
  have b3 := s07_log (x := 1 - (0.933 - 0.925 * 0.3065) * 2) (by norm_num [abs_of_nonpos]) 8
  have b6 := s07_log (x := -0.2) (by norm_num [abs_of_nonpos]) 8
  have b7 := s07_log (x := 1 - (1 - 0.6242) * 2) (by norm_num [abs_of_nonneg]) 7
  have b8 := s07_log (x := 1 - 0.6242 * 2) (by norm_num [abs_of_nonpos]) 7
  have b9 := s07_log (x := 0.2) (by norm_num [abs_of_nonneg]) 8
  unfold s07_H s07_L
  norm_num [Finset.sum_range_succ, abs_of_nonneg, abs_of_nonpos] at a1 a3 a6 a7 a8 a9 b1 b3 b6 b7 b8 b9 ⊢
  linarith [b1.1, b1.2, b3.1, b3.2, b6.1, b6.2, b7.1, b7.2, b8.1, b8.2, b9.1, b9.2]

/-- `H < L - .0015` on the whole band -/
lemma s07_HL {x t : ℝ} (t0 : 0 ≤ t) (t1 : t ≤ 0.01) (tx : t ≤ x) (x7 : x ≤ 0.07) :
    s07_H (1.65 * (0.07 - x)) (0.282 - 0.45 * t + 0.35 * x)
      - s07_L (0.07 - t) (0.487 - 0.49 * t + 1.96 * x) < -0.0015 := by
  have c := s07_conv t0 t1
  have le := c.le_max_of_mem_Icc (left_mem_Icc.2 (tx.trans x7)) (right_mem_Icc.2 (tx.trans x7)) ⟨tx, x7⟩
  refine lt_of_le_of_lt le (max_lt ?_ ?_)
  · have e := s07_edge1 (left_mem_Icc.2 (by norm_num : (0:ℝ) ≤ 0.01)) ⟨t0, t1⟩ t0
    simp only at e
    have e1 : 0.282 - 0.45 * t + 0.35 * t = 0.282 + -0.10 * t := by ring
    have e2 : 0.487 - 0.49 * t + 1.96 * t = 0.487 + 1.47 * t := by ring
    simp only [e1, e2]
    refine lt_of_le_of_lt e ?_
    have := s07_vert1
    norm_num at this ⊢; linarith
  · have e := s07_edge2 (left_mem_Icc.2 (by norm_num : (0:ℝ) ≤ 0.01)) ⟨t0, t1⟩ t0
    simp only at e
    have e1 : 0.282 - 0.45 * t + 0.35 * 0.07 = 0.3065 + -0.45 * t := by ring
    have e2 : 0.487 - 0.49 * t + 1.96 * 0.07 = 0.6242 + -0.49 * t := by ring
    have e3 : (1.65:ℝ) * (0.07 - 0.07) = 0 := by norm_num
    simp only [e1, e2, e3]
    refine lt_of_le_of_lt e ?_
    have := s07_vert2
    norm_num at this ⊢; linarith

set_option maxHeartbeats 400000 in
/-- ASCENT-94 (1), the peak -/
theorem s07_peak {a b : ℝ} {φ : ℝ → ℝ} (hb : 0 < b) (hab : b < a) (hs : a + b < 1) (h : 0.93 ≤ a) (h' : a ≤ 0.94)
    (p : Pr a b φ) : ∀ t, Pp a b (dens φ) t < s07_M a b := by
  have hn : 0.06 ≤ 1 - a := by linarith
  have hn1 : 1 - a ≤ 0.07 := by linarith
  have b7 : b < 0.07 := by linarith
  have m : 0 < 1 - b := by linarith
  have W := s07_W4 hb b7
  have t0 : 0 ≤ 0.07 - (1 - a) := by linarith
  have tx : 0.07 - (1 - a) ≤ 0.07 - b := by linarith
  have M0 : 0.487 ≤ s07_M a b := by rw [s07_M]; linarith
  have M1 : s07_M a b ≤ 0.6242 := by rw [s07_M]; linarith
  have Q0 : 0.2775 ≤ s07_Q a b := by rw [s07_Q]; linarith
  have Q1 : s07_Q a b ≤ 0.3065 := by rw [s07_Q]; linarith
  have β0 : 0 ≤ b / (1 - b) := div_nonneg hb.le m.le
  have β1 : b / (1 - b) ≤ 7 / 93 := by rw [div_le_iff₀ m]; linarith
  have r0 : 0.06 ≤ (1 - a) / (1 - b) := by rw [le_div_iff₀ m]; linarith
  have r1 : (1 - a) / (1 - b) ≤ 7 / 93 := by rw [div_le_iff₀ m]; linarith
  have w395 : ∀ t, 0.4 ≤ Pp a b (dens φ) t → 0.395 ≤ sl b (dens φ) t := by
    intro t ht
    refine le_trans ?_ (ps_crossW_ge hb hab hs p (by norm_num : (0:ℝ) < 0.4) t ht)
    have lw : 0.4 * (1 - 0.2232 * (b / (1 - b))) ≤ ps_Wf b 0.4 := by
      have l : -(0.2232:ℝ) ≤ log 0.8 := by
        have := (s07_log (x := 0.2) (by norm_num [abs_of_nonneg]) 7).1
        norm_num [Finset.sum_range_succ, abs_of_nonneg] at this ⊢; linarith
      have w : ps_Wf b 0.4 = 0.4 * exp (log 0.8 * (b / (1 - b))) := by
        rw [ps_Wf, show (2:ℝ) * 0.4 = 0.8 by norm_num, rpow_def_of_pos (by norm_num)]
      have q := add_one_le_exp (log 0.8 * (b / (1 - b)))
      have := mul_le_mul_of_nonneg_right l β0
      rw [w]; linarith
    set β := b / (1 - b)
    have W0 : 0.393 ≤ ps_Wf b 0.4 := by linarith [W.1]
    have e : ps_Wf b 0.4 * (1 + β * 0.393 / 3) ≤ ps_Wf b 0.4 * (1 + β * ps_Wf b 0.4 / 3) := by
      have := mul_le_mul_of_nonneg_left W0 β0
      exact mul_le_mul_of_nonneg_left (by linarith) (by linarith)
    refine le_trans ?_ e
    have f : 0.4 * (1 - 0.2232 * β) * (1 + β * 0.393 / 3) ≤ ps_Wf b 0.4 * (1 + β * 0.393 / 3) :=
      mul_le_mul_of_nonneg_right lw (by positivity)
    refine le_trans ?_ f
    nlinarith only [β0, β1, mul_nonneg β0 (sub_nonneg.2 β1)]
  have pk := ps_peak_w hb hab hs p (v := 0.4) (M := s07_M a b) (P1 := 0.436) (P2 := 0.44) (ρ := 0.0045)
    (μ := 1.65 * b) (T := 0.933) (α := 0.925) (Q := s07_Q a b) (w1 := 0.395) (e1 := 1 / 9) (loss := 0.0015)
  simp only at pk
  refine pk (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by linarith) (by linarith) (by linarith)
    (by norm_num) (by linarith) (by norm_num) w395 (by norm_num) (by linarith) ?_ (by linarith) ?_ (by norm_num)
    (by norm_num) (by linarith) ?_ ?_ (by norm_num) (s07_height hb hab hs h h' p) ?_
  · have q : (0.99:ℝ) ≤ (2 * 0.4 / (1 - 0.395 / 3)) ^ ((1:ℝ) / 9) := by
      have h1 : ((0.99:ℝ) ^ (9:ℕ)) ^ ((1:ℝ) / 9) = 0.99 := by
        rw [← rpow_natCast, ← rpow_mul (by norm_num)]; norm_num
      rw [← h1]
      exact rpow_le_rpow (by norm_num) (by norm_num) (by norm_num)
    linarith
  · rw [le_div_iff₀ (by norm_num)]; linarith
  · rw [div_le_iff₀ (by linarith)]
    have := mul_le_mul_of_nonneg_left Q0 (show 0 ≤ 1 + 0.925 * (1.65 * b) by linarith)
    have := mul_nonneg hb.le (show (0:ℝ) ≤ 0.2775 by norm_num)
    linarith
  · intro x ⟨x0, x1⟩
    set r := (1 - a) / (1 - b)
    have la : log 0.4 ≤ -0.9162 := by linarith [s07_logs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1]
    have la' : -0.91630 ≤ log 0.4 := s07_logs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    have v0 : (0.933:ℝ) ≤ (0.4:ℝ) ^ ((7:ℝ) / 93) := by
      have l : log 0.933 ≤ log 0.4 * (7 / 93) := by
        have := (s07_log (x := 0.067) (by norm_num [abs_of_nonneg]) 5).2
        norm_num [Finset.sum_range_succ, abs_of_nonneg] at this ⊢
        norm_num at la'; linarith
      rw [rpow_def_of_pos (by norm_num)]
      have := exp_le_exp.2 l
      rwa [exp_log (by norm_num)] at this
    have tan : (0.4:ℝ) ^ ((7:ℝ) / 93) * (1 + log 0.4 * (r - 7 / 93)) ≤ (0.4:ℝ) ^ r := by
      have e : (0.4:ℝ) ^ r = (0.4:ℝ) ^ ((7:ℝ) / 93) * exp (log 0.4 * (r - 7 / 93)) := by
        rw [rpow_def_of_pos (by norm_num), rpow_def_of_pos (by norm_num), ← exp_add]; congr 1; ring
      rw [e]
      exact mul_le_mul_of_nonneg_left (by linarith [add_one_le_exp (log 0.4 * (r - 7 / 93))]) (rpow_pos_of_pos (by norm_num) _).le
    have d0 : 0 ≤ 7 / 93 - r := by linarith
    have k : 0.9162 * (7 / 93 - r) ≤ log 0.4 * (r - 7 / 93) := by
      have := mul_le_mul_of_nonneg_right (show 0.9162 ≤ -log 0.4 by linarith) d0
      linarith
    have k0 : 0 ≤ log 0.4 * (r - 7 / 93) := le_trans (mul_nonneg (by norm_num) d0) k
    have m1 := mul_le_mul_of_nonneg_right v0 (show 0 ≤ 1 + log 0.4 * (r - 7 / 93) by linarith)
    have low : 0.933 + 0.854 * (7 / 93 - r) ≤ (0.4:ℝ) ^ r := by
      refine le_trans ?_ (m1.trans tan)
      linarith
    have x3 : x ≤ 0.3065 := x1.trans Q1
    have : (0.075 - r) * x ≤ 0.854 * (7 / 93 - r) := by
      rcases le_total r 0.075 with c | c
      · have := mul_le_mul_of_nonneg_left x3 (show 0 ≤ 0.075 - r by linarith)
        linarith
      · have := mul_nonpos_of_nonpos_of_nonneg (show 0.075 - r ≤ 0 by linarith) x0
        linarith
    linarith
  · have hl := s07_HL t0 (by linarith : 0.07 - (1 - a) ≤ 0.01) tx (by linarith : 0.07 - b ≤ 0.07)
    have e1 : 1.65 * (0.07 - (0.07 - b)) = 1.65 * b := by ring
    have e2 : 0.282 - 0.45 * (0.07 - (1 - a)) + 0.35 * (0.07 - b) = s07_Q a b := by rw [s07_Q]; ring
    have e3 : 0.07 - (0.07 - (1 - a)) = 1 - a := by ring
    have e4 : 0.487 - 0.49 * (0.07 - (1 - a)) + 1.96 * (0.07 - b) = s07_M a b := by rw [s07_M]; ring
    rw [e1, e2, e3, e4] at hl
    have μ0 : 0 < 1.65 * b := by linarith
    have a1 : 0 < 1 + 0.925 * (1.65 * b) := by linarith
    have T1 : 0 < 0.933 - 0.925 * s07_Q a b := by linarith
    have q0 : 0 < s07_Q a b := by linarith
    have M2 : 0 < 1 - s07_M a b := by linarith
    have M3 : 0 < s07_M a b := by linarith
    have E1 : log (0.933 / ((1 + 0.925 * (1.65 * b)) * (0.933 - 0.925 * s07_Q a b)))
        = log 0.933 - log (1 + 0.925 * (1.65 * b)) - log (0.933 - 0.925 * s07_Q a b) := by
      rw [log_div (by norm_num) (mul_pos a1 T1).ne', log_mul a1.ne' T1.ne']; ring
    have E2 : log (s07_Q a b * (1 + 0.925 * (1.65 * b)) / (1.65 * b * 0.933))
        = log (s07_Q a b) + log (1 + 0.925 * (1.65 * b)) - log 0.933 - log (1.65 * b) := by
      rw [log_div (mul_pos q0 a1).ne' (mul_pos μ0 (by norm_num)).ne', log_mul q0.ne' a1.ne',
        log_mul μ0.ne' (by norm_num)]; ring
    have E3 : log ((1 - 0.4) / (1 - s07_M a b)) = log 0.6 - log (1 - s07_M a b) := by
      rw [show (1:ℝ) - 0.4 = 0.6 by norm_num, log_div (by norm_num) M2.ne']
    have E4 : log (s07_M a b / 0.4) = log (s07_M a b) - log 0.4 := log_div M3.ne' (by norm_num)
    rw [E1, E2, E3, E4]
    unfold s07_H s07_L at hl
    linarith

end
end Smol1
