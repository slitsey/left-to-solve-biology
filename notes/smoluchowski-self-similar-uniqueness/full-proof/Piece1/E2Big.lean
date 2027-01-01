import Piece1.E2Prof

/-! The ratio `W = B/A` for `α - β ≥ 1`: `(W - H)² ≤ W s^{α-β} R₀`. -/
open MeasureTheory Set Filter Topology Real Bio.smoluchowski_self_similar_uniqueness
open scoped ENNReal
namespace Smol1
noncomputable section

private lemma ra_sc {t d n F : ℝ} (t0 : 0 < t) (n0 : 0 < n) (d1 : 1 ≤ d) (d2 : n ≤ 2 - d)
  (F1 : 1 ≤ F) (a : F ≤ 1 + t) (b : 1 ≤ t → F ≤ 2 * √t) :
  (F - 1) ^ 2 ≤ F * t ^ d * max (3/5) (1 - 8/5 * n) := by
 set R := max (3/5 : ℝ) (1 - 8/5 * n) with hR
 have R0 : 3/5 ≤ R := le_max_left _ _
 have R1 : 1 - 8/5 * n ≤ R := le_max_right _ _
 have td : 0 < t ^ d := rpow_pos_of_pos t0 _
 have key : ∀ G : ℝ, F ≤ G → (G - 1) ^ 2 ≤ G * t ^ d * R → (F - 1) ^ 2 ≤ F * t ^ d * R := by
  intro G FG h
  have G0 : 0 < G := by linarith
  refine le_of_mul_le_mul_right ?_ G0
  have := mul_nonneg (sub_nonneg.2 FG) (show 0 ≤ F * G - 1 by nlinarith)
  linear_combination this + mul_le_mul_of_nonneg_right h (zero_le_one.trans F1)
 rcases le_total t 1 with ht | ht
 · refine key (1 + t) a ?_
   have e : t ^ d * t ^ (2 - d) = t ^ 2 := by rw [← rpow_add t0, add_sub_cancel, rpow_two]
   have m : t ^ n ≤ R * (1 + t) := by
    set y := t ^ (1/4 : ℝ) with hy
    have y0 : 0 ≤ y := rpow_nonneg t0.le _
    have y4 : y ^ 4 = t := by rw [hy, ← rpow_natCast, ← rpow_mul t0.le]; norm_num
    have q : y ≤ 3/5 * (1 + t) := by
     rw [← y4]
     nlinarith [sq_nonneg (y - 3/4), sq_nonneg (y + 3/4), sq_nonneg (y^2 - 9/16)]
    rcases le_total (1/4) n with h | h
    · exact (rpow_le_rpow_of_exponent_ge t0 ht h).trans (q.trans (mul_le_mul_of_nonneg_right R0 (by linarith)))
    · have g := geom_mean_le_arith_mean2_weighted (w₁ := 4 * n) (w₂ := 1 - 4 * n) (p₁ := y) (p₂ := 1)
       (by linarith) (by linarith) y0 zero_le_one (by ring)
      rw [one_rpow, mul_one, mul_one, hy, ← rpow_mul t0.le, show 1 / 4 * (4 * n) = n by ring, ← hy] at g
      linear_combination g + 4 * n * q + (1 + t) * R1 + mul_nonneg (show 0 ≤ 1 - 4 * n by linarith) t0.le
   linear_combination t ^ d * (rpow_le_rpow_of_exponent_ge t0 ht d2).trans m - e
 · refine key (2 * √t) (b ht) ?_
   set x := √t with hx
   have x1 : 1 ≤ x := one_le_sqrt.2 ht
   have xx : x ^ 2 = t := sq_sqrt t0.le
   have p : x ^ 2 ≤ t ^ d := by
    rw [xx]; simpa only [rpow_one] using rpow_le_rpow_of_exponent_le ht d1
   have c : (2 * x - 1) ^ 2 ≤ 6/5 * x ^ 3 := by
    have := mul_nonneg (sq_nonneg (2 * x - 3)) (show 0 ≤ 8 * x - 3 by linarith)
    have := pow_nonneg (zero_le_one.trans x1) 3
    nlinarith
   linear_combination c + 2 * x * mul_le_mul p R0 (by norm_num) td.le

lemma NP.big {α β s : ℝ} {μ : Measure ℝ} (N : NP α β μ) (d1 : 1 ≤ α - β) (hs : 0 < s) :
  (Tr μ β s / Tr μ α s - Mom μ (1 + β)) ^ 2
   ≤ Tr μ β s / Tr μ α s * (s ^ (α - β) * max (3/5) (1 - 8/5 * (1 - α))) := by
 have H0 := N.H0
 have K0 := N.K0
 obtain ⟨L, low⟩ := N.low
 set H := Mom μ (1 + β) with hH
 set m := Mom μ (2 + β) / H with hm
 have m0 : 0 < m := div_pos K0 H0
 set w := fun t => Tr μ β t / Tr μ α t with hw
 have w0 : ∀ t, 0 < t → 0 < w t := fun t ht => H0.trans_le (low t ht)
 set l := fun t => Dl μ α t - Dl μ β t with hl
 have ell : ∀ t, 0 < t → l t ≤ 1 / 2 ∧ l t * (1 + t * m) ≤ t * m := by
  intro t ht
  obtain ⟨hp, _, _, th⟩ := N.h ht
  obtain ⟨_, lb⟩ := N.slope_bound ht
  change l t ≤ _ at lb
  set h := hd β μ t
  have p : 0 < (1 + h) ^ 2 := by positivity
  have h2 := mul_nonneg hp.le (sq_nonneg h)
  rw [le_div_iff₀ p] at lb
  refine ⟨le_of_mul_le_mul_right ?_ p, le_of_mul_le_mul_right ?_ p⟩
  · linear_combination lb + sq_nonneg (1 - h) / 2
  · have := mul_le_mul_of_nonneg_left (show 1 ≤ 1 + h ^ 2 by linarith [sq_nonneg h]) (mul_pos ht m0).le
    linear_combination (1 + t * m) * lb + th + this
 -- `w/c` decreases when `c` grows faster than `w`
 have anti : ∀ c c' : ℝ → ℝ, (∀ t, 0 < t → HasDerivAt c (c' t) t ∧ 0 < c t ∧ l t * c t ≤ t * c' t) →
   ∀ u t, 0 < u → u ≤ t → w t / c t ≤ w u / c u := by
  intro c c' h u t u0 ut
  have := mono_of (f := fun t => -(w t / c t)) (fun t ht => ((N.slope ht).div (h t ht).1 (h t ht).2.1.ne').neg)
   (fun t ht => by
    rw [neg_nonneg]
    refine div_nonpos_of_nonpos_of_nonneg ?_ (sq_nonneg _)
    have := mul_nonneg (div_pos (w0 t ht) ht).le (sub_nonneg.2 (h t ht).2.2)
    have e : w t / t * (t * c' t) = w t * c' t := by field_simp
    change w t * l t / t * c t - w t * c' t ≤ 0
    linear_combination this + e) u0 (u0.trans_le ut) ut
  exact neg_le_neg_iff.1 this
 have B1 : ∀ s, 0 < s → w s ≤ H * (1 + s * m) := by
  intro s hs
  have a := anti (fun t => 1 + t * m) (fun _ => m) fun t ht =>
   ⟨(((hasDerivAt_id t).mul_const m).const_add 1).congr_deriv (one_mul m), by positivity, (ell t ht).2⟩
  have c := (by fun_prop : Continuous fun t : ℝ => 1 + t * m).tendsto 0
  rw [zero_mul, add_zero] at c
  have c := L.div (c.mono_left nhdsWithin_le_nhds) one_ne_zero
  rw [div_one] at c
  rw [← div_le_iff₀ (by positivity)]
  refine ge_of_tendsto c ?_
  filter_upwards [Ioo_mem_nhdsGT hs] with t ht using a t s ht.1 ht.2.le
 have B2 : 1 ≤ s * m → w s ≤ H * (2 * √(s * m)) := by
  intro sm
  have u0 : 0 < 1 / m := one_div_pos.2 m0
  have a := anti (fun t => √t) (fun t => 1 / (2 * √t)) (fun t ht =>
   ⟨hasDerivAt_sqrt ht.ne', sqrt_pos.2 ht, by
    have r := sqrt_pos.2 ht
    have : t * (1 / (2 * √t)) = 1 / 2 * √t := by
     nth_rewrite 1 [← sq_sqrt ht.le]; field_simp
    rw [this]
    exact mul_le_mul_of_nonneg_right (ell t ht).1 r.le⟩) (1 / m) s u0 (by rwa [div_le_iff₀ m0])
  have b := B1 _ u0
  rw [one_div_mul_cancel m0.ne', one_add_one_eq_two] at b
  have c := (div_le_iff₀ (sqrt_pos.2 hs)).1 (a.trans (div_le_div_of_nonneg_right b (sqrt_nonneg _)))
  rw [sqrt_mul hs.le]
  refine c.trans_eq ?_
  rw [sqrt_div zero_le_one, sqrt_one]
  field_simp
 have Hm : H ≤ m ^ (-(α - β)) := by
  have := mom_log N.P (p := 1 + β) (r := 2 + β) (q := 1 + α) (by linarith) (by linarith) N.iH N.iA
  rw [N.n, log_one] at this
  rw [← log_le_log_iff H0 (rpow_pos_of_pos m0 _), log_rpow m0, hm, log_div K0.ne' H0.ne']
  linear_combination this
 change (w s - H) ^ 2 ≤ w s * (s ^ (α - β) * _)
 set F := w s / H with hF
 have eF : w s = H * F := by rw [hF]; field_simp
 have F1 : 1 ≤ F := (one_le_div H0).2 (low s hs)
 have c := ra_sc (mul_pos hs m0) (sub_pos.2 N.a1) d1 (by linarith [N.b]) F1
  ((div_le_iff₀' H0).2 (B1 s hs)) fun h => (div_le_iff₀' H0).2 (B2 h)
 set R := max (3/5 : ℝ) (1 - 8/5 * (1 - α))
 have R0 : 0 ≤ R := le_trans (by norm_num) (le_max_left _ _)
 have Hm' : H * (s * m) ^ (α - β) ≤ s ^ (α - β) := by
  rw [mul_rpow hs.le m0.le]
  have := mul_le_mul_of_nonneg_right Hm (rpow_nonneg m0.le (α - β))
  rw [← rpow_add m0, neg_add_cancel, rpow_zero] at this
  linear_combination s ^ (α - β) * this
 rw [eF]
 linear_combination H ^ 2 * c + H * F * R * Hm'

end
end Smol1
