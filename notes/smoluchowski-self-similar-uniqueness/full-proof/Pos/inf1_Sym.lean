import Pos.LeftLimit7
/-! The positive quantity behind the symbol of the linear equation: the differentiated flux of `1 - cos` and `sin`. -/
open MeasureTheory Set Filter Topology Real
namespace Smol1
noncomputable section

/-- the integral over `(0,1/2)` left by the two oscillating profiles is positive -/
lemma osc_pos {q : ℝ × ℝ} (h : 0 < q.2 ∧ q.2 ≤ q.1 ∧ q.1 + q.2 < 1) {ξ : ℝ} (ξ0 : ξ ≠ 0) {g : ℝ → ℝ}
    (hg : ∀ u ∈ Ioo (0:ℝ) (1/2), g u = Lk q u * ((1 - cos (ξ * log u)) + (1 - cos (ξ * log (1 - u)))
      - (1 - cos (ξ * (log u - log (1 - u)))))) (ig : IntegrableOn g (Ioo 0 (1/2))) : 0 < ∫ u in Ioo 0 (1/2), g u := by
  have a1 : q.1 < 1 := by linarith only [h.1, h.2.2]
  have a0 := h.1.trans_le h.2.1
  have c1 : ∀ x : ℝ, 0 ≤ 1 - cos x := fun x => sub_nonneg.2 (cos_le_one x)
  have c2 : ∀ x : ℝ, 1 - cos x ≤ 2 := fun x => by linarith only [neg_one_le_cos x]
  set k : ℝ → ℝ := fun w => LN q w * (1 - cos (ξ * log w)) with hk
  set P : ℝ → ℝ := fun u => (Lk q u - LN q u) * (1 - cos (ξ * log u)) with hP
  set R : ℝ → ℝ := fun u => (Lk q u - LN q (1 - u)) * (1 - cos (ξ * log (1 - u))) with hR
  have n0 : ∀ w, 0 < w → 0 ≤ LN q w := fun w w0 => by unfold LN; positivity
  have iP : IntegrableOn P (Ioo 0 (1/2)) := (head_int a1 32).mono' (by unfold P Lk LN; fun_prop : Measurable P).aestronglyMeasurable
    (ae_restrict_of_forall_mem measurableSet_Ioo fun u hu => by
      have F := Lk_facts h hu.1 hu.2
      rw [Real.norm_of_nonneg (mul_nonneg F.2.1.le (c1 _))]
      exact (mul_le_mul F.2.2.1 (c2 _) (c1 _) (F.2.1.le.trans F.2.2.1)).trans_eq (by ring))
  have q2 : ∀ u ∈ Ioo (0:ℝ) (1/2), LN q (1 - u) ≤ Lk q u := fun u hu => by
    have F := Lk_facts h hu.1 hu.2
    have e : Lk q (1 - u) = Lk q u := by unfold Lk; rw [sub_sub_cancel]; ring
    have := F.2.2.2.2.1
    rwa [Lq, e, mul_div_cancel₀ _ F.1.ne'] at this
  have iR : IntegrableOn R (Ioo 0 (1/2)) := (head_int a1 (|ξ| * 16)).mono' (by unfold R Lk LN; fun_prop : Measurable R).aestronglyMeasurable
    (ae_restrict_of_forall_mem measurableSet_Ioo fun u hu => by
      have F := Lk_facts h hu.1 hu.2
      have l := Lk_log h hu
      have n := n0 (1 - u) (by linarith only [hu.2])
      have c : 1 - cos (ξ * log (1 - u)) ≤ |ξ| * |log (1 - u)| := by
        have := abs_cos_sub_cos_le (x := 0) (y := ξ * log (1 - u))
        rw [cos_zero, zero_sub, abs_neg, abs_mul] at this
        exact (le_abs_self _).trans this
      rw [Real.norm_of_nonneg (mul_nonneg (sub_nonneg.2 (q2 u hu)) (c1 _))]
      refine (mul_le_mul (sub_le_self _ n) c (c1 _) F.1.le).trans ?_
      rw [abs_mul, abs_of_pos F.1] at l
      linarith only [mul_le_mul_of_nonneg_left l (abs_nonneg ξ)])
  have pt : ∀ u ∈ Ioo (0:ℝ) (1/2), k u + k (1 - u) - ((1 - u) ^ 2)⁻¹ * k (u / (1 - u)) = g u - P u - R u := fun u hu => by
    have r0 : 1 - u ≠ 0 := by linarith only [hu.2]
    simp only [hk, hP, hR]
    rw [← mul_assoc, LN_tr q hu.1 (by linarith only [hu.2]), log_div hu.1.ne' r0, hg u hu]; ring
  have ch : ContinuousOn k (Ioi 0) := fun w (w0 : 0 < w) => ContinuousAt.continuousWithinAt (by
    have r : ∀ {g : ℝ → ℝ} (c : ℝ), ContinuousAt g w → g w ≠ 0 → ContinuousAt (fun x => g x ^ c) w :=
      fun c h n => h.rpow_const (Or.inl n)
    exact ((r _ (by fun_prop) (by positivity)).mul ((r _ continuousAt_id w0.ne').add (r _ continuousAt_id w0.ne'))).mul
      (continuousAt_const.sub (continuous_cos.continuousAt.comp (continuousAt_const.mul (continuousAt_log w0.ne')))))
  have bh : ∀ w, 0 < w → w ≤ 1 → |k w| ≤ 8 * w ^ (-1 - q.1) := fun w w0 w1 => by
    rw [hk, abs_of_nonneg (mul_nonneg (n0 w w0) (c1 _))]
    exact (mul_le_mul (LN_le h w0 w1) (c2 _) (c1 _) (by positivity)).trans_eq (by ring)
  have i1 : IntegrableOn (fun u => g u - P u) (Ioo 0 (1/2)) := ig.sub iP
  have i2 : IntegrableOn (fun u => g u - P u - R u) (Ioo 0 (1/2)) := i1.sub iR
  have z := halves a0 a1 ch bh (i2.congr_fun (fun u hu => (pt u hu).symm) measurableSet_Ioo)
  rw [setIntegral_congr_fun measurableSet_Ioo pt, integral_sub i1 iR, integral_sub ig iP] at z
  have R0 : 0 ≤ ∫ u in Ioo 0 (1/2), R u := setIntegral_nonneg measurableSet_Ioo fun u hu => mul_nonneg (sub_nonneg.2 (q2 u hu)) (c1 _)
  have P0 : ∀ u ∈ Ioo (0:ℝ) (1/2), 0 ≤ P u := fun u hu => mul_nonneg (Lk_facts h hu.1 hu.2).2.1.le (c1 _)
  suffices 0 < ∫ u in Ioo 0 (1/2), P u by linarith only [z, R0, this]
  refine (setIntegral_nonneg measurableSet_Ioo P0).lt_of_ne fun e => ?_
  have ae := (setIntegral_eq_zero_iff_of_nonneg_ae (ae_restrict_of_forall_mem measurableSet_Ioo P0) iP).1 e.symm
  have cP : ContinuousOn P (Ioo 0 (1/2)) := fun w hw => ContinuousAt.continuousWithinAt (by
    have w0 : w ≠ 0 := hw.1.ne'
    have w1 : 1 - w ≠ 0 := by linarith only [hw.2]
    have w2 : 1 + w ≠ 0 := by linarith only [hw.1]
    have r : ∀ {g : ℝ → ℝ} (c : ℝ), ContinuousAt g w → g w ≠ 0 → ContinuousAt (fun x => g x ^ c) w :=
      fun c h n => h.rpow_const (Or.inl n)
    have s1 : ContinuousAt (fun u : ℝ => 1 - u) w := by fun_prop
    have s2 : ContinuousAt (fun u : ℝ => 1 + u) w := by fun_prop
    exact ((((r _ continuousAt_id w0).mul (r _ s1 w1)).add ((r _ continuousAt_id w0).mul (r _ s1 w1))).sub
      ((r _ s2 w2).mul ((r _ continuousAt_id w0).add (r _ continuousAt_id w0)))).mul
      (continuousAt_const.sub (continuous_cos.continuousAt.comp (continuousAt_const.mul (continuousAt_log w0)))))
  have all := Measure.eqOn_open_of_ae_eq ae isOpen_Ioo cP continuousOn_const
  have x0 := abs_pos.2 ξ0
  obtain ⟨n, hn⟩ := exists_nat_gt (|ξ|)
  set y := (n * (2 * π) + π) / |ξ| with hy
  have y1 : 1 < y := by
    rw [hy, lt_div_iff₀ x0]
    have : (0:ℝ) ≤ n := Nat.cast_nonneg n
    nlinarith only [hn, pi_gt_three, this]
  have m : exp (-y) ∈ Ioo (0:ℝ) (1/2) := ⟨exp_pos _, by
    have := add_one_le_exp y
    rw [exp_neg, inv_eq_one_div, div_lt_div_iff_of_pos_left one_pos (exp_pos y) two_pos]; linarith only [this, y1]⟩
  have v := all m
  have F := (Lk_facts h m.1 m.2).2.1
  have cy : cos (ξ * log (exp (-y))) = -1 := by
    rw [log_exp, ← cos_abs, abs_mul, abs_neg, abs_of_pos (show 0 < y by linarith only [y1]), hy, mul_div_cancel₀ _ x0.ne',
      cos_nat_mul_two_pi_add_pi]
  simp only [hP, cy, Pi.zero_apply] at v
  linarith only [v, F]

/-- the lower bound for the symbol, in real form -/
lemma sym_pos {q : ℝ × ℝ} (h : 0 < q.2 ∧ q.2 ≤ q.1 ∧ q.1 + q.2 < 1) {ξ : ℝ} (ξ0 : ξ ≠ 0) :
    (1 - (q.1 + q.2)) * ∫ p in LS, Lwt q p * (1 + cos (ξ * log p.1 - ξ * log p.2)) <
      (1 - (q.1 + q.2)) * (∫ p in LS, Lwt q p * (cos (ξ * log p.1) + cos (ξ * log p.2)))
        - ξ * ∫ p in LS, Lwt q p * (sin (ξ * log p.1) + sin (ξ * log p.2)) := by
  have iW : IntegrableOn (Lwt q) LS := by
    obtain ⟨b0, ba, hl⟩ := h
    exact (Lm_int (by linarith) (by linarith) b0 (by linarith)).add (Lm_int b0.le (by linarith) (by linarith) (by linarith))
  have bd : ∀ {k : ℝ × ℝ → ℝ} {C : ℝ}, Measurable k → (∀ p, |k p| ≤ C) → IntegrableOn (fun p => Lwt q p * k p) LS :=
    fun m b => iW.mul_bdd m.aestronglyMeasurable (ae_of_all _ b)
  have cc := abs_cos_le_one
  have ss := abs_sin_le_one
  set C : NNReal := 2 * ‖ξ‖₊ + 2 with hC
  have Cv : (C:ℝ) = 2 * |ξ| + 2 := by simp [hC]
  have b1 : ∀ x : ℝ, |1 - cos (ξ * x)| ≤ C := fun x => by
    rw [Cv, abs_of_nonneg (sub_nonneg.2 (cos_le_one _))]; linarith only [neg_one_le_cos (ξ * x), abs_nonneg ξ]
  have b2 : ∀ x : ℝ, |sin (ξ * x)| ≤ C := fun x => by rw [Cv]; linarith only [ss (ξ * x), abs_nonneg ξ]
  have l1 : LipschitzWith C fun x => 1 - cos (ξ * x) := .of_dist_le_mul fun x y => by
    have := abs_cos_sub_cos_le (x := ξ * y) (y := ξ * x)
    rw [← mul_sub, abs_mul, abs_sub_comm y] at this
    rw [Real.dist_eq, Real.dist_eq, sub_sub_sub_cancel_left, Cv]
    nlinarith only [this, abs_nonneg ξ, abs_nonneg (x - y), mul_nonneg (abs_nonneg ξ) (abs_nonneg (x - y))]
  have l2 : LipschitzWith C fun x => sin (ξ * x) := .of_dist_le_mul fun x y => by
    have := abs_sin_sub_sin_le (x := ξ * x) (y := ξ * y)
    rw [← mul_sub, abs_mul] at this
    rw [Real.dist_eq, Real.dist_eq, Cv]
    nlinarith only [this, abs_nonneg ξ, abs_nonneg (x - y), mul_nonneg (abs_nonneg ξ) (abs_nonneg (x - y))]
  set c0 := ∫ p in LS, Lwt q p * (1 + cos (ξ * log p.1 - ξ * log p.2)) with hc0
  set K := ∫ p in LS, Lwt q p * (cos (ξ * log p.1) + cos (ξ * log p.2)) with hK
  set S := ∫ p in LS, Lwt q p * (sin (ξ * log p.1) + sin (ξ * log p.2)) with hS
  have i0 := bd (k := fun p : ℝ × ℝ => 1 + cos (ξ * log p.1 - ξ * log p.2)) (C := 1 + 1) (by fun_prop) fun p =>
    (abs_add_le _ _).trans (add_le_add abs_one.le (cc _))
  have iK := bd (k := fun p : ℝ × ℝ => cos (ξ * log p.1) + cos (ξ * log p.2)) (C := 1 + 1) (by fun_prop) fun p =>
    (abs_add_le _ _).trans (add_le_add (cc _) (cc _))
  have iS := bd (k := fun p : ℝ × ℝ => sin (ξ * log p.1) + sin (ξ * log p.2)) (C := 1 + 1) (by fun_prop) fun p =>
    (abs_add_le _ _).trans (add_le_add (ss _) (ss _))
  have L : ∀ v, LB q (fun x => 1 - cos (ξ * x)) v + LB q (fun x => sin (ξ * x)) v
      = c0 - cos (ξ * v) * K + sin (ξ * v) * S := fun v => by
    have j : IntegrableOn (fun p => Lwt q p * (1 + cos (ξ * log p.1 - ξ * log p.2)) -
        cos (ξ * v) * (Lwt q p * (cos (ξ * log p.1) + cos (ξ * log p.2)))) LS := i0.sub (iK.const_mul _)
    rw [LB, LB, hc0, hK, hS, ← integral_const_mul, ← integral_const_mul, ← integral_sub i0 (iK.const_mul _),
      ← integral_add j (iS.const_mul _), ← integral_add]
    · refine integral_congr_ae (ae_of_all _ fun p => ?_)
      simp only [mul_add, cos_add, sin_add, cos_sub]
      linear_combination (Lwt q p * (cos (ξ * log p.1) * cos (ξ * log p.2) + sin (ξ * log p.1) * sin (ξ * log p.2))) *
        sin_sq_add_cos_sq (ξ * v)
    · refine bd (k := fun p => (1 - cos (ξ * (v + log p.1))) * (1 - cos (ξ * (v + log p.2)))) (C := C * C) (by fun_prop) fun p => ?_
      rw [abs_mul]; exact mul_le_mul (b1 _) (b1 _) (abs_nonneg _) C.2
    · refine bd (k := fun p => sin (ξ * (v + log p.1)) * sin (ξ * (v + log p.2))) (C := C * C) (by fun_prop) fun p => ?_
      rw [abs_mul]; exact mul_le_mul (b2 _) (b2 _) (abs_nonneg _) C.2
  have d1 := ((LB_deriv h l1 b1).2 0).add ((LB_deriv h l2 b2).2 0)
  have d2 : HasDerivAt (fun v => c0 - cos (ξ * v) * K + sin (ξ * v) * S) (ξ * S) 0 := by
    have m := (hasDerivAt_id' (0:ℝ)).const_mul ξ
    exact (((m.cos.mul_const K).const_sub c0).add (m.sin.mul_const S)).congr_deriv (by simp)
  have e := d1.unique (d2.congr_of_eventuallyEq (Eventually.of_forall L))
  have L0 := L 0
  simp only [mul_zero, cos_zero, sin_zero, one_mul, zero_mul, add_zero, zero_add] at e L0
  have i1 := RTk_int h l1 b1
  have i2 := RTk_int h l2 b2
  have pos := osc_pos h ξ0 (g := fun u => -(RTk q (fun x => 1 - cos (ξ * x)) u + RTk q (fun x => sin (ξ * x)) u))
    (fun u hu => by
      simp only [RTk, indicator_of_mem hu, mul_zero, cos_zero, sin_zero, sub_self, zero_mul, zero_sub, mul_sub, cos_sub]; ring)
    ((i1.add i2).neg.mono_set Ioo_subset_Ioi_self)
  have cut : ∫ u in Ioi 0, -(RTk q (fun x => 1 - cos (ξ * x)) u + RTk q (fun x => sin (ξ * x)) u)
      = ∫ u in Ioo 0 (1/2), -(RTk q (fun x => 1 - cos (ξ * x)) u + RTk q (fun x => sin (ξ * x)) u) :=
    setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioi Ioo_subset_Ioi_self fun u hu => by
      simp only [RTk, indicator_of_notMem hu.2, mul_zero, cos_zero, sin_zero, sub_self, zero_mul, neg_zero, add_zero]
  rw [← cut, integral_neg, integral_add i1 i2] at pos
  change 0 < -(RT q _ + RT q _) at pos
  nlinarith only [e, L0, pos, congrArg (fun x => (1 - (q.1 + q.2)) * x) L0]

end
end Smol1
