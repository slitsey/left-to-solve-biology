import Pos.S10a
/-! S10, ASCENT-PEAK (PAPER.md 6586-6626), with the printed constants. -/
open MeasureTheory Set Filter Topology Real Bio.smoluchowski_self_similar_uniqueness
namespace Smol1
noncomputable section

/-- `H - L` of the second passage, written so that it is continuous at `μ = 0` -/
def s10_g (n μ Q M : ℝ) : ℝ :=
  9/8 * (log 0.903 - log (1 + 8/9*μ) - log (0.903 - 8/9*Q)) - μ * (log Q + log (1 + 8/9*μ) - log 0.903) + μ * log μ
    - (1-n) * (log 0.6 - log (1-M)) + n * (log M - log 0.4) + 0.0015

/-- derivative of `s10_g` along a line; `n' μ' Q' M'` are the slopes -/
lemma s10_g_deriv {n μ Q M : ℝ → ℝ} {n' μ' Q' M' x : ℝ} (hn : HasDerivAt n n' x) (hμ : HasDerivAt μ μ' x)
    (hQ : HasDerivAt Q Q' x) (hM : HasDerivAt M M' x) (μ0 : 0 < μ x) (Q0 : 0 < Q x) (TQ : 0 < 0.903 - 8/9*Q x)
    (M0 : 0 < M x) (M1 : M x < 1) :
    HasDerivAt (fun y => s10_g (n y) (μ y) (Q y) (M y))
      (Q' / (0.903 - 8/9*Q x) - μ' * (log (Q x) + log (1 + 8/9*μ x) - log 0.903 - log (μ x)) - μ x * Q' / Q x
        - (1 - n x) * M' / (1 - M x) + n x * M' / M x + n' * (log 0.6 - log (1 - M x)) + n' * (log (M x) - log 0.4)) x := by
  have a1 : 0 < 1 + 8/9*μ x := by linarith
  have d1 := (hμ.const_mul (8/9)).const_add 1
  have dl1 := d1.log a1.ne'
  have dl2 := ((hQ.const_mul (8/9)).const_sub 0.903).log TQ.ne'
  have dl3 := hQ.log Q0.ne'
  have dl4 := hμ.log μ0.ne'
  have dl5 := (hM.const_sub 1).log (show (1 - M x) ≠ 0 by linarith)
  have dl6 := hM.log M0.ne'
  have A := ((dl1.const_sub (log 0.903)).sub dl2).const_mul (9/8)
  have B := hμ.mul ((dl3.add dl1).sub_const (log 0.903))
  have C := hμ.mul dl4
  have D := (hn.const_sub 1).mul (dl5.const_sub (log 0.6))
  have E := hn.mul (dl6.sub_const (log 0.4))
  have F := ((((A.sub B).add C).sub D).add E).add_const 0.0015
  refine (F.congr_deriv ?_)
  have h1 : 1 - M x ≠ 0 := by linarith
  have h2 : 9027 - 8000*μ x + 8000*μ x ≠ 0 := by norm_num
  have h3 := a1.ne'
  have h4 := TQ.ne'
  have h5 := Q0.ne'
  have h6 := μ0.ne'
  have h7 := M0.ne'
  simp only [Pi.add_apply, Pi.sub_apply]
  field_simp
  ring

lemma s10_g_cont {n μ Q M : ℝ → ℝ} {s : Set ℝ} (hn : Continuous n) (hμ : Continuous μ) (hQ : Continuous Q) (hM : Continuous M)
    (μ0 : ∀ x ∈ s, 0 ≤ μ x) (Q0 : ∀ x ∈ s, 0 < Q x) (TQ : ∀ x ∈ s, 0 < 0.903 - 8/9*Q x)
    (M0 : ∀ x ∈ s, 0 < M x) (M1 : ∀ x ∈ s, M x < 1) : ContinuousOn (fun y => s10_g (n y) (μ y) (Q y) (M y)) s := by
  have a : ContinuousOn (fun y => log (1 + 8/9*μ y)) s :=
    (by fun_prop : ContinuousOn (fun y => 1 + 8/9*μ y) s).log fun x hx => by have := μ0 x hx; positivity
  have b : ContinuousOn (fun y => log (0.903 - 8/9*Q y)) s :=
    (by fun_prop : ContinuousOn (fun y => 0.903 - 8/9*Q y) s).log fun x hx => (TQ x hx).ne'
  have c : ContinuousOn (fun y => log (Q y)) s := hQ.continuousOn.log fun x hx => (Q0 x hx).ne'
  have d : ContinuousOn (fun y => μ y * log (μ y)) s := (Real.continuous_mul_log.comp hμ).continuousOn
  have e : ContinuousOn (fun y => log (1 - M y)) s :=
    (by fun_prop : ContinuousOn (fun y => 1 - M y) s).log fun x hx => by have := M1 x hx; exact (by linarith : (0:ℝ) < 1 - M x).ne'
  have f : ContinuousOn (fun y => log (M y)) s := hM.continuousOn.log fun x hx => (M0 x hx).ne'
  unfold s10_g
  fun_prop

/-- convexity from a second derivative, as a bound by the ends -/
lemma s10_convex_ends {f f' f'' : ℝ → ℝ} {u v x : ℝ} (cf : ContinuousOn f (Icc u v))
    (d1 : ∀ y ∈ Ioo u v, HasDerivAt f (f' y) y) (d2 : ∀ y ∈ Ioo u v, HasDerivAt f' (f'' y) y)
    (p : ∀ y ∈ Ioo u v, 0 ≤ f'' y) (hx : x ∈ Icc u v) : f x ≤ max (f u) (f v) := by
  have c : ConvexOn ℝ (Icc u v) f := by
    refine convexOn_of_hasDerivWithinAt2_nonneg (f' := f') (f'' := f'') (convex_Icc u v) cf ?_ ?_ ?_
    · intro y hy; rw [interior_Icc] at hy ⊢; exact (d1 y hy).hasDerivWithinAt
    · intro y hy; rw [interior_Icc] at hy ⊢; exact (d2 y hy).hasDerivWithinAt
    · intro y hy; rw [interior_Icc] at hy; exact p y hy
  have uv : u ≤ v := hx.1.trans hx.2
  exact c.le_max_of_mem_Icc (left_mem_Icc.2 uv) (right_mem_Icc.2 uv) hx

/-- the three vertices `(0,0)`, `(.10,.03)`, `(.03,.03)` -/
lemma s10_v1 : s10_g 0.1 0.165 0.304 0.479 < 0 := by
  have e : s10_g 0.1 0.165 0.304 0.479 = 9/8 * log (0.903/((1 + 8/9*0.165) * (0.903 - 8/9*0.304)))
      - 0.165 * log (0.304 * (1 + 8/9*0.165) / (0.903*0.165)) - 0.9 * log (0.6/(1-0.479)) + 0.1 * log (0.479/0.4) + 0.0015 := by
    unfold s10_g
    rw [log_div (by norm_num) (by norm_num), log_mul (by norm_num) (by norm_num),
      log_div (x := 0.304 * (1 + 8/9*0.165)) (by norm_num) (by norm_num), log_mul (x := (0.304:ℝ)) (by norm_num) (by norm_num),
      log_mul (x := (0.903:ℝ)) (y := 0.165) (by norm_num) (by norm_num), log_div (x := (0.6:ℝ)) (by norm_num) (by norm_num),
      log_div (x := (0.479:ℝ)) (by norm_num) (by norm_num)]
    ring
  rw [e]
  have a1 := (s10_log (y := 0.903/((1 + 8/9*0.165) * (0.903 - 8/9*0.304))) (by norm_num)).2
  have a2 := (s10_log (y := 0.304 * (1 + 8/9*0.165) / (0.903*0.165)) (by norm_num)).1
  have a3 := (s10_log (y := 0.6/(1-0.479)) (by norm_num)).1
  have a4 := (s10_log (y := 0.479/0.4) (by norm_num)).2
  norm_num at a1 a2 a3 a4 ⊢
  linarith only [a1, a2, a3, a4]

lemma s10_v2 : s10_g 0.07 0 0.316 0.6338 < 0 := by
  have e : s10_g 0.07 0 0.316 0.6338 = 9/8 * log (0.903/(0.903 - 8/9*0.316)) - 0.93 * log (0.6/(1-0.6338))
      + 0.07 * log (0.6338/0.4) + 0.0015 := by
    unfold s10_g
    rw [log_div (x := (0.903:ℝ)) (by norm_num) (by norm_num), log_div (x := (0.6:ℝ)) (by norm_num) (by norm_num),
      log_div (x := (0.6338:ℝ)) (by norm_num) (by norm_num)]
    norm_num
  rw [e]
  have a1 := (s10_log (y := 0.903/(0.903 - 8/9*0.316)) (by norm_num)).2
  have a3 := (s10_log (y := 0.6/(1-0.6338)) (by norm_num)).1
  have a4 := (s10_log (y := 0.6338/0.4) (by norm_num)).2
  norm_num at a1 a3 a4 ⊢
  linarith only [a1, a3, a4]

lemma s10_v3 : s10_g 0.07 0.1155 0.295 0.5015 < 0 := by
  have e : s10_g 0.07 0.1155 0.295 0.5015 = 9/8 * log (0.903/((1 + 8/9*0.1155) * (0.903 - 8/9*0.295)))
      - 0.1155 * log (0.295 * (1 + 8/9*0.1155) / (0.903*0.1155)) - 0.93 * log (0.6/(1-0.5015)) + 0.07 * log (0.5015/0.4) + 0.0015 := by
    unfold s10_g
    rw [log_div (by norm_num) (by norm_num), log_mul (by norm_num) (by norm_num),
      log_div (x := 0.295 * (1 + 8/9*0.1155)) (by norm_num) (by norm_num), log_mul (x := (0.295:ℝ)) (by norm_num) (by norm_num),
      log_mul (x := (0.903:ℝ)) (y := 0.1155) (by norm_num) (by norm_num), log_div (x := (0.6:ℝ)) (by norm_num) (by norm_num),
      log_div (x := (0.5015:ℝ)) (by norm_num) (by norm_num)]
    ring
  rw [e]
  have a1 := (s10_log (y := 0.903/((1 + 8/9*0.1155) * (0.903 - 8/9*0.295))) (by norm_num)).2
  have a2 := (s10_log (y := 0.295 * (1 + 8/9*0.1155) / (0.903*0.1155)) (by norm_num)).1
  have a3 := (s10_log (y := 0.6/(1-0.5015)) (by norm_num)).1
  have a4 := (s10_log (y := 0.5015/0.4) (by norm_num)).2
  norm_num at a1 a2 a3 a4 ⊢
  linarith only [a1, a2, a3, a4]

/-- the edge `x = t` is convex -/
lemma s10_edge {t : ℝ} (t0 : 0 ≤ t) (t1 : t ≤ 0.03) :
    s10_g (0.1 - t) (1.65*(0.1-t)) (0.304 - 0.30*t) (0.479 + 0.75*t) < 0 := by
  set f : ℝ → ℝ := fun y => s10_g (0.1 - y) (1.65*(0.1-y)) (0.304 - 0.30*y) (0.479 + 0.75*y) with hf
  set f' : ℝ → ℝ := fun y => (-0.30) / (0.903 - 8/9*(0.304 - 0.30*y))
    - (-1.65) * (log (0.304 - 0.30*y) + log (1 + 8/9*(1.65*(0.1-y))) - log 0.903 - log (1.65*(0.1-y)))
    - (1.65*(0.1-y)) * (-0.30) / (0.304 - 0.30*y)
    - (1 - (0.1-y)) * 0.75 / (1 - (0.479 + 0.75*y)) + (0.1-y) * 0.75 / (0.479 + 0.75*y)
    + (-1) * (log 0.6 - log (1 - (0.479 + 0.75*y))) + (-1) * (log (0.479 + 0.75*y) - log 0.4) with hf'
  have cont : ContinuousOn f (Icc 0 0.03) := by
    refine s10_g_cont (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop) ?_ ?_ ?_ ?_ ?_ <;>
      intro y hy <;> linarith only [hy.1, hy.2]
  have d1 : ∀ y ∈ Ioo (0:ℝ) 0.03, HasDerivAt f (f' y) y := by
    intro y hy
    have i := hasDerivAt_id y
    have hn : HasDerivAt (fun y : ℝ => 0.1 - y) (-1) y := by simpa using i.const_sub 0.1
    have hμ : HasDerivAt (fun y : ℝ => 1.65*(0.1-y)) (-1.65) y := by simpa using hn.const_mul 1.65
    have hQ : HasDerivAt (fun y : ℝ => 0.304 - 0.30*y) (-0.30) y := by simpa using (i.const_mul 0.30).const_sub 0.304
    have hM : HasDerivAt (fun y : ℝ => 0.479 + 0.75*y) 0.75 y := by simpa using (i.const_mul 0.75).const_add 0.479
    exact s10_g_deriv hn hμ hQ hM (by linarith only [hy.2]) (by linarith only [hy.2]) (by linarith only [hy.1])
      (by linarith only [hy.1]) (by linarith only [hy.2])
  have d2 : ∀ y ∈ Ioo (0:ℝ) 0.03, ∃ d, HasDerivAt f' d y ∧ 0 ≤ d := by
    intro y hy
    have i := hasDerivAt_id y
    have hn : HasDerivAt (fun y : ℝ => 0.1 - y) (-1) y := by simpa using i.const_sub 0.1
    have hμ : HasDerivAt (fun y : ℝ => 1.65*(0.1-y)) (-1.65) y := by simpa using hn.const_mul 1.65
    have hQ : HasDerivAt (fun y : ℝ => 0.304 - 0.30*y) (-0.30) y := by simpa using (i.const_mul 0.30).const_sub 0.304
    have hM : HasDerivAt (fun y : ℝ => 0.479 + 0.75*y) 0.75 y := by simpa using (i.const_mul 0.75).const_add 0.479
    have μ0 : 0 < 1.65*(0.1-y) := by linarith only [hy.2]
    have Q0 : 0.295 ≤ 0.304 - 0.30*y := by linarith only [hy.2]
    have TQ : 0 < 0.903 - 8/9*(0.304 - 0.30*y) := by linarith only [hy.1]
    have A0 : 0 < 1 + 8/9*(1.65*(0.1-y)) := by linarith only [μ0]
    have M0 : 0.479 ≤ 0.479 + 0.75*y := by linarith only [hy.1]
    have M1 : 0.4985 ≤ 1 - (0.479 + 0.75*y) := by linarith only [hy.2]
    have Q0' : 0 < 0.304 - 0.30*y := by linarith only [Q0]
    have M0' : 0 < 0.479 + 0.75*y := by linarith only [M0]
    have M1' : 0 < 1 - (0.479 + 0.75*y) := by linarith only [M1]
    have dTQ := (hQ.const_mul (8/9)).const_sub 0.903
    have t1 := (hasDerivAt_const y (-0.30:ℝ)).div dTQ TQ.ne'
    have l1 := hQ.log Q0'.ne'
    have l2 := ((hμ.const_mul (8/9)).const_add 1).log A0.ne'
    have l3 := hμ.log μ0.ne'
    have t2 := (((l1.add l2).sub_const (log 0.903)).sub l3).const_mul (-1.65)
    have t3 := (hμ.mul_const (-0.30)).div hQ Q0'.ne'
    have t4 := ((hn.const_sub 1).mul_const 0.75).div (hM.const_sub 1) M1'.ne'
    have t5 := (hn.mul_const 0.75).div hM M0'.ne'
    have l4 := (hM.const_sub 1).log M1'.ne'
    have l5 := hM.log M0'.ne'
    have t6 := (l4.const_sub (log 0.6)).const_mul (-1)
    have t7 := (l5.sub_const (log 0.4)).const_mul (-1)
    have D := ((((((t1.sub t2).sub t3).sub t4).add t5).add t6).add t7)
    refine ⟨_, D, ?_⟩
    have e : ∀ Q μ M n : ℝ, 0 < Q → 0 < μ → 0 < M → 0 < 1-M → 0 < 0.903 - 8/9*Q → 0 < 1 + 8/9*μ →
        (0 * (0.903 - 8/9*Q) - (-0.30) * -(8/9*(-0.30))) / (0.903 - 8/9*Q)^2
        - (-1.65) * ((-0.30)/Q + (8/9*(-1.65))/(1 + 8/9*μ) - (-1.65)/μ)
        - (((-1.65) * (-0.30)) * Q - (μ * (-0.30)) * (-0.30)) / Q^2
        - ((-(-1) * 0.75) * (1-M) - ((1-n) * 0.75) * -0.75) / (1-M)^2
        + (((-1) * 0.75) * M - (n * 0.75) * 0.75) / M^2
        + (-1) * -(-0.75/(1-M)) + (-1) * (0.75/M)
        = 8/9*0.09/(0.903 - 8/9*Q)^2 + 1.65^2/(μ*(1 + 8/9*μ)) - 2*1.65*0.30/Q + μ*0.09/Q^2
          - 0.75^2 * ((1-n)/(1-M)^2 + n/M^2) - 2*0.75/(1-M) - 2*0.75/M := by
      intro Q μ M n q0 m0 M0 M1 tq a0
      have h1 := q0.ne'
      have h2 := m0.ne'
      have h3 := M0.ne'
      have h4 := M1.ne'
      have h5 := tq.ne'
      have h6 := a0.ne'
      field_simp
      ring
    rw [e _ _ _ _ Q0' μ0 M0' M1' TQ A0]
    have p1 : 0 ≤ 8/9*0.09/(0.903 - 8/9*(0.304 - 0.30*y))^2 := by positivity
    have p2 : 14 ≤ 1.65^2/((1.65*(0.1-y))*(1 + 8/9*(1.65*(0.1-y)))) := by
      rw [le_div_iff₀ (mul_pos μ0 A0)]
      have h1 : 1.65*(0.1-y) ≤ 0.165 := by linarith only [hy.1]
      have := mul_le_mul h1 (show 1 + 8/9*(1.65*(0.1-y)) ≤ 1.14667 by linarith only [h1]) A0.le (by norm_num)
      linarith only [this]
    have p3 : 2*1.65*0.30/(0.304 - 0.30*y) ≤ 3.36 := by
      rw [div_le_iff₀ Q0']; linarith only [Q0]
    have p4 : 0 ≤ (1.65*(0.1-y))*0.09/(0.304 - 0.30*y)^2 := div_nonneg (by positivity) (sq_nonneg _)
    have p5 : (1-(0.1-y))/(1-(0.479 + 0.75*y))^2 ≤ 3.75 := by
      rw [div_le_iff₀ (by positivity)]
      have := pow_le_pow_left₀ (by norm_num) M1 2
      linarith only [this, hy.2]
    have p6 : (0.1-y)/(0.479 + 0.75*y)^2 ≤ 0.44 := by
      rw [div_le_iff₀ (by positivity)]
      have := pow_le_pow_left₀ (by norm_num) M0 2
      linarith only [this, hy.1]
    have p7 : 2*0.75/(1-(0.479 + 0.75*y)) ≤ 3.02 := by rw [div_le_iff₀ M1']; linarith only [M1]
    have p8 : 2*0.75/(0.479 + 0.75*y) ≤ 3.14 := by rw [div_le_iff₀ M0']; linarith only [M0]
    linarith only [p1, p2, p3, p4, p5, p6, p7, p8]
  choose! f'' h2 h3 using d2
  have key := s10_convex_ends (x := t) cont d1 h2 h3 ⟨t0, t1⟩
  have e0 : f 0 < 0 := by
    have : f 0 = s10_g 0.1 0.165 0.304 0.479 := by simp only [hf]; norm_num
    rw [this]; exact s10_v1
  have e1 : f 0.03 < 0 := by
    have : f 0.03 = s10_g 0.07 0.1155 0.295 0.5015 := by simp only [hf]; norm_num
    rw [this]; exact s10_v3
  exact key.trans_lt (max_lt e0 e1)

/-- the edge `x = .10` (`b = 0`) increases in `t` -/
lemma s10_edge0 {t : ℝ} (t0 : 0 ≤ t) (t1 : t ≤ 0.03) :
    s10_g (0.1 - t) 0 (0.334 - 0.60*t) (0.668 - 1.14*t) < 0 := by
  set f : ℝ → ℝ := fun y => s10_g (0.1 - y) 0 (0.334 - 0.60*y) (0.668 - 1.14*y) with hf
  have cont : ContinuousOn f (Icc t 0.03) := by
    refine s10_g_cont (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop) ?_ ?_ ?_ ?_ ?_ <;>
      intro y hy <;> linarith only [hy.1, hy.2, t0]
  have mono : MonotoneOn f (Icc t 0.03) := by
    have dd : ∀ y ∈ Ioo t 0.03, ∃ d, HasDerivAt f d y ∧ 0 ≤ d := by
      intro y hy
      have y0 : 0 ≤ y := by linarith only [hy.1, t0]
      have i := hasDerivAt_id y
      have hn : HasDerivAt (fun y : ℝ => 0.1 - y) (-1) y := by simpa using i.const_sub 0.1
      have hQ : HasDerivAt (fun y : ℝ => 0.334 - 0.60*y) (-0.60) y := by simpa using (i.const_mul 0.60).const_sub 0.334
      have hM : HasDerivAt (fun y : ℝ => 0.668 - 1.14*y) (-1.14) y := by simpa using (i.const_mul 1.14).const_sub 0.668
      have TQ : 0.606 ≤ 0.903 - 8/9*(0.334 - 0.60*y) := by linarith only [y0]
      have TQ' : 0 < 0.903 - 8/9*(0.334 - 0.60*y) := by linarith only [TQ]
      have M0 : 0.6338 ≤ 0.668 - 1.14*y := by linarith only [hy.2]
      have M1 : 0.332 ≤ 1 - (0.668 - 1.14*y) := by linarith only [y0]
      have M0' : 0 < 0.668 - 1.14*y := by linarith only [M0]
      have M1' : 0 < 1 - (0.668 - 1.14*y) := by linarith only [M1]
      have dl2 := ((hQ.const_mul (8/9)).const_sub 0.903).log TQ'.ne'
      have dl5 := (hM.const_sub 1).log M1'.ne'
      have dl6 := hM.log M0'.ne'
      have A := (dl2.const_sub (log 0.903)).const_mul (9/8)
      have D := (hn.const_sub 1).mul (dl5.const_sub (log 0.6))
      have E := hn.mul (dl6.sub_const (log 0.4))
      have F := ((A.sub D).add E).add_const 0.0015
      have e : f = fun y => 9/8 * (log 0.903 - log (0.903 - 8/9*(0.334 - 0.60*y)))
          - (1 - (0.1-y)) * (log 0.6 - log (1-(0.668 - 1.14*y))) + (0.1-y) * (log (0.668 - 1.14*y) - log 0.4) + 0.0015 := by
        funext y; simp only [hf, s10_g]; norm_num
      rw [e]
      refine ⟨_, F, ?_⟩
      have key : ∀ Q M n : ℝ, 0 < M → 0 < 1-M → 0 < 0.903 - 8/9*Q →
          9/8 * -(-(8/9*(-0.60))/(0.903 - 8/9*Q))
            - (-(-1) * (log 0.6 - log (1-M)) + (1-n) * -(-(-1.14)/(1-M)))
            + ((-1) * (log M - log 0.4) + n * ((-1.14)/M))
          = (-0.60)/(0.903 - 8/9*Q) - (log 0.6 - log (1-M)) - (log M - log 0.4) + 1.14*(1-n)/(1-M) - 1.14*n/M := by
        intro Q M n m0 m1 tq
        have h1 := m0.ne'
        have h2 := m1.ne'
        have h3 := tq.ne'
        field_simp
        ring
      rw [key _ _ _ M0' M1' TQ']
      have p1 : -0.991 ≤ (-0.60)/(0.903 - 8/9*(0.334 - 0.60*y)) := by
        rw [le_div_iff₀ TQ']; linarith only [TQ]
      have p2 : (log 0.6 - log (1-(0.668 - 1.14*y))) + (log (0.668 - 1.14*y) - log 0.4) ≤ 1.108 := by
        have e : (log 0.6 - log (1-(0.668 - 1.14*y))) + (log (0.668 - 1.14*y) - log 0.4)
            = log (0.6 * (0.668 - 1.14*y) / ((1-(0.668 - 1.14*y)) * 0.4)) := by
          rw [log_div (mul_pos (by norm_num) M0').ne' (mul_pos M1' (by norm_num)).ne',
            log_mul (by norm_num) M0'.ne', log_mul M1'.ne' (by norm_num)]
          ring
        have le : 0.6 * (0.668 - 1.14*y) / ((1-(0.668 - 1.14*y)) * 0.4) ≤ 3.0263 := by
          rw [div_le_iff₀ (mul_pos M1' (by norm_num))]; linarith only [y0]
        have l := log_le_log (div_pos (mul_pos (by norm_num) M0') (mul_pos M1' (by norm_num))) le
        have a1 := (s10_log (y := 3.0263/2) (by norm_num)).2
        rw [log_div (by norm_num) (by norm_num)] at a1
        norm_num at a1
        have e2 : log (30263/10000) = log 3.0263 := by norm_num
        have l2 := log_two_lt_d9
        linarith only [e, l, a1, e2, l2]
      have p3 : 2.45 ≤ (1-(0.1-y))/(1-(0.668 - 1.14*y)) := by
        rw [le_div_iff₀ M1']; linarith only [y0, hy.2]
      have p4 : (0.1-y)/(0.668 - 1.14*y) ≤ 0.1585 := by
        rw [div_le_iff₀ M0']; linarith only [y0, hy.2]
      have e3 : 1.14*(1-(0.1-y))/(1-(0.668 - 1.14*y)) = 1.14 * ((1-(0.1-y))/(1-(0.668 - 1.14*y))) := by ring
      have e4 : 1.14*(0.1-y)/(0.668 - 1.14*y) = 1.14 * ((0.1-y)/(0.668 - 1.14*y)) := by ring
      linarith only [p1, p2, p3, p4, e3, e4]
    refine monotoneOn_of_deriv_nonneg (convex_Icc _ _) cont ?_ ?_
    · intro y hy; rw [interior_Icc] at hy
      obtain ⟨d, hd, _⟩ := dd y hy
      exact hd.differentiableAt.differentiableWithinAt
    · intro y hy; rw [interior_Icc] at hy
      obtain ⟨d, hd, h0⟩ := dd y hy
      rw [hd.deriv]; exact h0
  have h := mono ⟨le_rfl, t1⟩ ⟨t1, le_rfl⟩ t1
  have e1 : f 0.03 = s10_g 0.07 0 0.316 0.6338 := by simp only [hf]; norm_num
  have := s10_v2
  exact lt_of_le_of_lt h (by rw [e1]; exact this)

/-- `H < L` on the whole triangle `t ≤ x ≤ .10` -/
lemma s10_tri {t x : ℝ} (t0 : 0 ≤ t) (t1 : t ≤ 0.03) (tx : t ≤ x) (x1 : x ≤ 0.10) :
    s10_g (0.1 - t) (1.65*(0.1-x)) (0.304 + 0.30*x - 0.60*t) (0.479 + 1.89*x - 1.14*t) < 0 := by
  set f : ℝ → ℝ := fun y => s10_g (0.1 - t) (1.65*(0.1-y)) (0.304 + 0.30*y - 0.60*t) (0.479 + 1.89*y - 1.14*t) with hf
  set f' : ℝ → ℝ := fun y => 0.30 / (0.903 - 8/9*(0.304 + 0.30*y - 0.60*t))
    - (-1.65) * (log (0.304 + 0.30*y - 0.60*t) + log (1 + 8/9*(1.65*(0.1-y))) - log 0.903 - log (1.65*(0.1-y)))
    - (1.65*(0.1-y)) * 0.30 / (0.304 + 0.30*y - 0.60*t)
    - (1 - (0.1-t)) * 1.89 / (1 - (0.479 + 1.89*y - 1.14*t)) + (0.1-t) * 1.89 / (0.479 + 1.89*y - 1.14*t)
    + 0 * (log 0.6 - log (1 - (0.479 + 1.89*y - 1.14*t))) + 0 * (log (0.479 + 1.89*y - 1.14*t) - log 0.4) with hf'
  have cont : ContinuousOn f (Icc t 0.10) := by
    refine s10_g_cont (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop) ?_ ?_ ?_ ?_ ?_ <;>
      intro y hy <;> linarith only [hy.1, hy.2, t0, t1]
  have hn : ∀ y : ℝ, HasDerivAt (fun _ : ℝ => 0.1 - t) 0 y := fun y => hasDerivAt_const _ _
  have hμ : ∀ y : ℝ, HasDerivAt (fun y : ℝ => 1.65*(0.1-y)) (-1.65) y := fun y => by
    simpa using ((hasDerivAt_id y).const_sub 0.1).const_mul 1.65
  have hQ : ∀ y : ℝ, HasDerivAt (fun y : ℝ => 0.304 + 0.30*y - 0.60*t) 0.30 y := fun y => by
    simpa using (((hasDerivAt_id y).const_mul 0.30).const_add 0.304).sub_const (0.60*t)
  have hM : ∀ y : ℝ, HasDerivAt (fun y : ℝ => 0.479 + 1.89*y - 1.14*t) 1.89 y := fun y => by
    simpa using (((hasDerivAt_id y).const_mul 1.89).const_add 0.479).sub_const (1.14*t)
  have d1 : ∀ y ∈ Ioo t 0.10, HasDerivAt f (f' y) y := by
    intro y hy
    exact s10_g_deriv (hn y) (hμ y) (hQ y) (hM y) (by linarith only [hy.2]) (by linarith only [hy.1, t1, t0])
      (by linarith only [hy.2, t0]) (by linarith only [hy.1, t1, t0]) (by linarith only [hy.2, t0])
  have d2 : ∀ y ∈ Ioo t 0.10, ∃ d, HasDerivAt f' d y ∧ 0 ≤ d := by
    intro y hy
    have μ0 : 0 < 1.65*(0.1-y) := by linarith only [hy.2]
    have Q0' : 0 < 0.304 + 0.30*y - 0.60*t := by linarith only [hy.1, t1, t0]
    have TQ : 0 < 0.903 - 8/9*(0.304 + 0.30*y - 0.60*t) := by linarith only [hy.2, t0]
    have A0 : 0 < 1 + 8/9*(1.65*(0.1-y)) := by linarith only [μ0]
    have M0 : 0.479 ≤ 0.479 + 1.89*y - 1.14*t := by linarith only [hy.1, t0]
    have b0 : 0 < 0.1 - y := by linarith only [hy.2]
    have M1 : 0.332 + 1.89*(0.1-y) ≤ 1 - (0.479 + 1.89*y - 1.14*t) := by linarith only [t0]
    have M0' : 0 < 0.479 + 1.89*y - 1.14*t := by linarith only [M0]
    have M1' : 0 < 1 - (0.479 + 1.89*y - 1.14*t) := by linarith only [M1, b0]
    have dTQ := ((hQ y).const_mul (8/9)).const_sub 0.903
    have u1 := (hasDerivAt_const y (0.30:ℝ)).div dTQ TQ.ne'
    have l1 := (hQ y).log Q0'.ne'
    have l2 := (((hμ y).const_mul (8/9)).const_add 1).log A0.ne'
    have l3 := (hμ y).log μ0.ne'
    have u2 := (((l1.add l2).sub_const (log 0.903)).sub l3).const_mul (-1.65)
    have u3 := ((hμ y).mul_const 0.30).div (hQ y) Q0'.ne'
    have u4 := (hasDerivAt_const y ((1 - (0.1-t)) * 1.89)).div ((hM y).const_sub 1) M1'.ne'
    have u5 := (hasDerivAt_const y ((0.1-t) * 1.89)).div (hM y) M0'.ne'
    have l4 := ((hM y).const_sub 1).log M1'.ne'
    have l5 := (hM y).log M0'.ne'
    have u6 := (l4.const_sub (log 0.6)).const_mul 0
    have u7 := (l5.sub_const (log 0.4)).const_mul 0
    have D := ((((((u1.sub u2).sub u3).sub u4).add u5).add u6).add u7)
    refine ⟨_, D, ?_⟩
    have e : ∀ Q μ M n : ℝ, 0 < Q → 0 < μ → 0 < M → 0 < 1-M → 0 < 0.903 - 8/9*Q → 0 < 1 + 8/9*μ →
        (0 * (0.903 - 8/9*Q) - 0.30 * -(8/9*0.30)) / (0.903 - 8/9*Q)^2
        - (-1.65) * (0.30/Q + (8/9*(-1.65))/(1 + 8/9*μ) - (-1.65)/μ)
        - (((-1.65) * 0.30) * Q - (μ * 0.30) * 0.30) / Q^2
        - (0 * (1-M) - ((1-(0.1-t)) * 1.89) * -1.89) / (1-M)^2
        + (0 * M - ((0.1-t) * 1.89) * 1.89) / M^2
        + 0 * -(-1.89/(1-M)) + 0 * (1.89/M)
        = 8/9*0.09/(0.903 - 8/9*Q)^2 + 1.65^2/(μ*(1 + 8/9*μ)) + 2*1.65*0.30/Q + μ*0.09/Q^2
          - 1.89^2 * ((1-(0.1-t))/(1-M)^2 + (0.1-t)/M^2) := by
      intro Q μ M n q0 m0 M0 M1 tq a0
      have h1 := q0.ne'
      have h2 := m0.ne'
      have h3 := M0.ne'
      have h4 := M1.ne'
      have h5 := tq.ne'
      have h6 := a0.ne'
      field_simp
      ring
    rw [e _ _ _ 0 Q0' μ0 M0' M1' TQ A0]
    have p1 : 0 ≤ 8/9*0.09/(0.903 - 8/9*(0.304 + 0.30*y - 0.60*t))^2 := by positivity
    have p3 : 0 ≤ 2*1.65*0.30/(0.304 + 0.30*y - 0.60*t) := div_nonneg (by norm_num) Q0'.le
    have p4 : 0 ≤ (1.65*(0.1-y))*0.09/(0.304 + 0.30*y - 0.60*t)^2 := div_nonneg (by positivity) (sq_nonneg _)
    have p2 : 1.89^2 * ((1-(0.1-t))/(1 - (0.479 + 1.89*y - 1.14*t))^2 + (0.1-t)/(0.479 + 1.89*y - 1.14*t)^2)
        ≤ 1.65^2/((1.65*(0.1-y))*(1 + 8/9*(1.65*(0.1-y)))) := by
      obtain ⟨c, hc⟩ : ∃ c, c = 0.1 - y := ⟨_, rfl⟩
      have c0 : 0 < c := by linarith
      have c1 : c ≤ 0.1 := by linarith only [hc, hy.1, t0]
      rw [← hc] at M1 A0 μ0 ⊢
      have h1 : (1-(0.1-t))/(1 - (0.479 + 1.89*y - 1.14*t))^2 ≤ 0.93/(0.332 + 1.89*c)^2 :=
        div_le_div₀ (by norm_num) (by linarith only [t1]) (pow_pos (by linarith only [c0]) 2)
          (pow_le_pow_left₀ (by linarith only [c0]) M1 2)
      have h2 : (0.1-t)/(0.479 + 1.89*y - 1.14*t)^2 ≤ 0.1/0.479^2 :=
        div_le_div₀ (by norm_num) (by linarith only [t0]) (by norm_num) (pow_le_pow_left₀ (by norm_num) M0 2)
      refine le_trans (mul_le_mul_of_nonneg_left (add_le_add h1 h2) (by norm_num)) ?_
      have s0 : 0 < (0.332 + 1.89*c)^2 := pow_pos (by linarith only [c0]) 2
      rw [div_add_div _ _ s0.ne' (by norm_num), mul_div_assoc', div_le_div_iff₀ (mul_pos s0 (by norm_num)) (mul_pos μ0 A0)]
      nlinarith only [c0, c1, mul_nonneg c0.le (show 0 ≤ 0.1 - c by linarith),
        mul_nonneg (mul_nonneg c0.le c0.le) (show 0 ≤ 0.1 - c by linarith), pow_pos c0 3, pow_pos c0 4]
    linarith only [p1, p2, p3, p4]
  choose! f'' h2 h3 using d2
  have key := s10_convex_ends (x := x) cont d1 h2 h3 ⟨tx, x1⟩
  have e0 : f t < 0 := by
    have : f t = s10_g (0.1 - t) (1.65*(0.1-t)) (0.304 - 0.30*t) (0.479 + 0.75*t) := by
      simp only [hf]; congr 1 <;> ring
    rw [this]; exact s10_edge t0 t1
  have e1 : f 0.10 < 0 := by
    have : f 0.10 = s10_g (0.1 - t) 0 (0.334 - 0.60*t) (0.668 - 1.14*t) := by
      simp only [hf]; congr 1 <;> ring
    rw [this]; exact s10_edge0 t0 t1
  exact key.trans_lt (max_lt e0 e1)

/-- ASCENT-PEAK -/
theorem s10_peak {a b : ℝ} {φ : ℝ → ℝ} (hb : 0 < b) (hab : b < a) (hs : a + b < 1) (p : Pr a b φ)
    (ha : 0.90 ≤ a) (ha' : a ≤ 0.93) (t : ℝ) :
    Pp a b (dens φ) t < 0.479 + 1.89*(0.10-b) - 1.14*(0.10-(1-a)) := by
  obtain ⟨n, hn⟩ : ∃ n, n = 1 - a := ⟨_, rfl⟩
  obtain ⟨t', ht'⟩ : ∃ t', t' = 0.10 - n := ⟨_, rfl⟩
  obtain ⟨x, hx⟩ : ∃ x, x = 0.10 - b := ⟨_, rfl⟩
  have t0 : 0 ≤ t' := by linarith
  have t1 : t' ≤ 0.03 := by linarith
  have tx : t' < x := by linarith
  have x1 : x < 0.10 := by linarith
  have n0 : 0.07 ≤ n := by linarith
  have n1 : n ≤ 0.10 := by linarith
  have b1 : b ≤ 0.10 := by linarith
  have np : 0 < n := by linarith
  have en : n = 0.1 - t' := by linarith
  have eb : b = 0.1 - x := by linarith
  set M := 0.479 + 1.89*(0.10-b) - 1.14*(0.10-(1-a)) with hM
  set Q := 0.304 + 0.30*(0.10-b) - 0.60*(0.10-(1-a)) with hQ
  have Me : M = 0.479 + 1.89*x - 1.14*t' := by rw [hM, hx, ht', hn]
  have Qe : Q = 0.304 + 0.30*x - 0.60*t' := by rw [hQ, hx, ht', hn]
  have M0 : 0.47 ≤ M := by linarith only [Me, tx, t0]
  have M1 : M < 1 := by linarith only [Me, x1, t0]
  have Q0 : 0.286 ≤ Q := by linarith only [Qe, t1, tx, t0]
  have Q1 : Q ≤ 0.334 := by linarith only [Qe, x1, t0]
  obtain ⟨W1, W4⟩ := s10_W hb b1
  set r := n/(1-b) with hr
  have m0 : 0 < 1 - b := by linarith
  have r9 : r ≤ 1/9 := by rw [hr, div_le_iff₀ m0]; linarith only [n1, b1]
  have r0 : 0 ≤ r := div_nonneg np.le m0.le
  have v9 : (0.903:ℝ) ≤ (0.40:ℝ)^((1:ℝ)/9) := by
    rw [rpow_def_of_pos (by norm_num)]
    refine s10_le_exp (by norm_num) ?_
    have a1 := (s10_log (y := 1/0.903) (by norm_num)).1
    rw [one_div, log_inv] at a1
    norm_num at a1
    have ⟨⟨L4, L4'⟩, _⟩ := s10_logs
    have e1 : log (903/1000) = log 0.903 := by norm_num
    have e2 : log (0.40:ℝ) = log 0.4 := by norm_num
    linarith only [a1, e1, e2, L4]
  have slope : ∀ y ∈ Icc 0 Q, 0.903 - 8/9*y ≤ (0.40:ℝ)^r - (1-r)*y := by
    intro y hy
    have y1 : y ≤ 0.334 := hy.2.trans Q1
    have h1 : (0.40:ℝ)^r = (0.40:ℝ)^((1:ℝ)/9) * (0.40:ℝ)^(r - 1/9) := by
      rw [← rpow_add (by norm_num)]; congr 1; ring
    have h2 : 1 + 0.9 * (1/9 - r) ≤ (0.40:ℝ)^(r - 1/9) := by
      rw [rpow_def_of_pos (by norm_num)]
      have h3 := add_one_le_exp (log 0.40 * (r - 1/9))
      have ⟨⟨L4, L4'⟩, _⟩ := s10_logs
      have e2 : log (0.40:ℝ) = log 0.4 := by norm_num
      have h4 : 0.9 * (1/9 - r) ≤ log 0.40 * (r - 1/9) := by
        have := mul_le_mul_of_nonneg_right (show (0.9:ℝ) ≤ -log 0.40 by linarith only [e2, L4']) (show 0 ≤ 1/9 - r by linarith only [r9])
        linarith only [this]
      linarith only [h3, h4]
    have h5 := mul_le_mul v9 h2 (by linarith only [r9]) (le_trans (by norm_num) v9)
    rw [← h1] at h5
    have h6 := mul_le_mul_of_nonneg_left y1 (show 0 ≤ 1/9 - r by linarith only [r9])
    have h7 := hy.1
    nlinarith only [h5, h6, r9]
  have gain : (0.44:ℝ) * (1 - (2 * 0.40 / (1 - 0.394 / 3)) ^ ((1:ℝ)/9)) ≤ 0.0045 := by
    have h1 : (0.9898:ℝ) ≤ (2 * 0.40 / (1 - 0.394 / 3) : ℝ) ^ ((1:ℝ)/9) := by
      rw [rpow_def_of_pos (by norm_num)]
      refine s10_le_exp (by norm_num) ?_
      have a1 := (s10_log (y := 1/0.9898) (by norm_num)).1
      have a2 := (s10_log (y := 1/(2 * 0.40 / (1 - 0.394 / 3))) (by norm_num)).2
      rw [one_div, log_inv] at a1 a2
      norm_num at a1 a2 ⊢
      linarith only [a1, a2]
    linarith only [h1]
  have wlow : ∀ s, 0.40 ≤ Pp a b (dens φ) s → 0.394 ≤ sl b (dens φ) s := by
    intro s hP
    refine le_trans ?_ (ps_crossW_ge hb hab hs p (by norm_num) s hP)
    obtain ⟨z, hz⟩ : ∃ z, z = b/(1-b) := ⟨_, rfl⟩
    have z0 : 0 ≤ z := hz ▸ div_nonneg hb.le m0.le
    have z9 : z ≤ 1/9 := by rw [hz, div_le_iff₀ m0]; linarith only [b1]
    have Wl : 0.4 - 0.089258*z ≤ ps_Wf b 0.40 := by
      have e : ps_Wf b 0.40 = 0.40 * (0.8:ℝ)^z := by rw [hz]; unfold ps_Wf; norm_num
      have h1 : 1 - 0.223145*z ≤ (0.8:ℝ)^z := by
        rw [rpow_def_of_pos (by norm_num)]
        have := add_one_le_exp (log 0.8 * z)
        have a1 := s10_log (y := 1.25) (by norm_num)
        norm_num at a1
        have e8 : log 0.8 = - log (5/4) := by rw [← log_inv]; norm_num
        have h2 : -0.223145*z ≤ log 0.8 * z := mul_le_mul_of_nonneg_right (by linarith only [a1.2, e8]) z0
        linarith only [this, h2]
      rw [e]; norm_num; norm_num at h1; linarith only [h1]
    rw [← hz]
    have h3 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by norm_num) W1 2) (show 0 ≤ z/3 by linarith only [z0])
    nlinarith only [h3, Wl, z0, z9]
  have E := ps_peak_w hb hab hs p (v := 0.40) (M := M) (P1 := 0.44) (P2 := 0.441) (ρ := 0.0045) (μ := 1.65*b)
    (T := 0.903) (α := 8/9) (Q := Q) (w1 := 0.394) (e1 := 1/9) (loss := 0.0015)
  simp only [← hn] at E
  refine E (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by linarith only [M0]) M1 (by linarith only [Q0])
    (by norm_num) (by linarith only [n1]) (by norm_num) wlow (by norm_num) ?_ gain (by linarith only [hb]) ?_
    (by norm_num) (by norm_num) (by linarith only [Q1]) ?_ slope (by norm_num) ?_ ?_ t
  · rw [div_le_iff₀ m0]; linarith only [b1]
  · rw [le_div_iff₀ (by norm_num)]; linarith only [hb]
  · rw [div_le_iff₀ (by positivity)]
    have := mul_le_mul_of_nonneg_right Q0 (show 0 ≤ 1 + 8/9*(1.65*b) by positivity)
    nlinarith only [this, b1, hb]
  · intro s hP
    exact s10_ascent hb hab hs p ha ha' s hP
  · have G := s10_tri t0 t1 tx.le x1.le
    rw [← en, ← eb, ← Me, ← Qe] at G
    unfold s10_g at G
    have μ0 : 0 < 1.65*b := by linarith only [hb]
    have A0 : 0 < 1 + 8/9*(1.65*b) := by linarith only [μ0]
    have TQ : 0 < 0.903 - 8/9*Q := by linarith only [Q1]
    have Qp : 0 < Q := by linarith only [Q0]
    have Mp : 0 < M := by linarith only [M0]
    have M1' : 0 < 1 - M := by linarith only [M1]
    have e1 : log (0.903 / ((1 + 8/9 * (1.65*b)) * (0.903 - 8/9 * Q))) = log 0.903 - log (1 + 8/9*(1.65*b)) - log (0.903 - 8/9*Q) := by
      rw [log_div (by norm_num) (mul_pos A0 TQ).ne', log_mul A0.ne' TQ.ne']; ring
    have e2 : log (Q * (1 + 8/9 * (1.65*b)) / (1.65*b * 0.903)) = log Q + log (1 + 8/9*(1.65*b)) - log 0.903 - log (1.65*b) := by
      rw [log_div (mul_pos Qp A0).ne' (mul_pos μ0 (by norm_num)).ne', log_mul Qp.ne' A0.ne', log_mul μ0.ne' (by norm_num)]; ring
    have e3 : log ((1 - 0.40) / (1 - M)) = log 0.6 - log (1-M) := by
      rw [show (1:ℝ) - 0.40 = 0.6 by norm_num, log_div (by norm_num) M1'.ne']
    have e4 : log (M / 0.40) = log M - log 0.4 := by
      rw [show (0.40:ℝ) = 0.4 by norm_num, log_div Mp.ne' (by norm_num)]
    rw [e1, e2, e3, e4]
    linarith only [G]

end
end Smol1
