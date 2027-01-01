import Pos.inf1_Slope
import Pos.LeftLimit7
import Pos.LeftLimit8
/-! CONTINUATION-SHORT 2-3: the only regular solution bounded away from zero is `1`. -/
open MeasureTheory Set Filter Topology Real Bio.smoluchowski_self_similar_uniqueness
namespace Smol1
noncomputable section

/-- positivity of the entropy integrand, from the slope bound -/
lemma LSol.ent_low {q : ℝ × ℝ} {f : ℝ → ℝ} {δ : ℝ} {C : NNReal} (S : LSol q f δ C) (v : ℝ) {u : ℝ} (hu : u ∈ Ioo (0:ℝ) (1/2)) :
    0 ≤ (Lk q u - LN q u) * f v * Le (f (v + log u) / f v) ∧
      0.02 * ((Lk q u - LN q u) * f v * Le (f (v + log u) / f v)) ≤ Lig q f v u := by
  obtain ⟨u0, u1⟩ := hu
  have r0 : 0 < 1 - u := by linarith only [u1]
  have fv := S.pos v
  obtain ⟨k0, kN, -⟩ := Lk_facts S.h u0 u1
  set m := 1 + (q.1 + q.2) / 4 with hm
  have um := rpow_pos_of_pos u0 m
  have rm := rpow_pos_of_pos r0 m
  have y1 : u ^ m ≤ f (v + log u) / f v := by
    have := S.slope (v + log u) (-log u) (by linarith only [log_nonpos u0.le (by linarith only [u1] : u ≤ 1)])
    rw [add_neg_cancel_right, mul_neg, exp_neg, mul_comm _ (log u), ← rpow_def_of_pos u0, ← div_eq_mul_inv, le_div_iff₀ um] at this
    rw [le_div_iff₀ fv]; linarith only [this]
  have y2 : u ^ m * (f (v + log (1 - u)) / f v / (1 - u) ^ m) ≤ f (v + log u) / f v := by
    have := S.slope (v + log u) (log (1 - u) - log u) (by linarith only [log_le_log u0 (by linarith only [u1] : u ≤ 1 - u)])
    rw [show v + log u + (log (1 - u) - log u) = v + log (1 - u) by ring, mul_sub, exp_sub, mul_comm _ (log u),
      mul_comm _ (log (1 - u)), ← rpow_def_of_pos u0, ← rpow_def_of_pos r0, ← mul_div_assoc, le_div_iff₀ um] at this
    rw [← mul_div_assoc, div_le_iff₀ rm, ← mul_div_assoc, div_mul_eq_mul_div, div_le_div_iff_of_pos_right fv]
    linarith only [this]
  have e : Lk q u * (1 - Lq q u) = Lk q u - LN q u := by unfold Lq; rw [mul_sub, mul_one, mul_div_cancel₀ _ k0.ne']
  refine ⟨mul_nonneg (mul_pos kN fv).le (Le_nn (div_pos (S.pos _) fv)), ?_⟩
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left (left_entropy S.h u0 u1 (div_pos (S.pos _) fv) y1 y2) (mul_pos k0 fv).le)
  rw [← e]; ring

/-- a continuous function with vanishing primitive vanishes -/
lemma zero_of_prim {E : ℝ → ℝ} (c : Continuous E) (h : ∀ x, ∫ y in (0:ℝ)..x, E y = 0) (x : ℝ) : E x = 0 :=
  ((c.integral_hasStrictDerivAt 0 x).hasDerivAt.congr_of_eventuallyEq (.of_forall fun x => (h x).symm)).unique
    (hasDerivAt_const x 0)

/-- zero entropy forces the solution `1` -/
lemma LSol.of_zero {q : ℝ × ℝ} {f : ℝ → ℝ} {δ : ℝ} {C : NNReal} (S : LSol q f δ C) (z : ∀ v, LEn q f v = 0) (v : ℝ) : f v = 1 := by
  obtain ⟨A, hA⟩ := Lig_abs S.h C S.d0
  have per : ∀ v, ∀ t < v + log (1/2), f t = f v := fun v t ht => by
    have i : IntegrableOn (Lig q f v) (Ioo 0 (1/2)) := (head_int (by linarith only [S.h.1, S.h.2.2]) A).mono'
      (((Lig_meas q S.cont.measurable).comp measurable_prodMk_left).aestronglyMeasurable)
      (ae_restrict_of_forall_mem measurableSet_Ioo (hA f S.lf S.b v))
    have h0 := (setIntegral_eq_zero_iff_of_nonneg_ae (ae_restrict_of_forall_mem measurableSet_Ioo fun u hu => by
      have := S.ent_low v hu
      show 0 ≤ Lig q f v u
      linarith only [this.1, this.2]) i).1 (z v)
    have eqv : (fun u => f (v + log u)) =ᵐ[volume.restrict (Ioo (0:ℝ) (1/2))] fun _ => f v := by
      filter_upwards [h0, ae_restrict_mem measurableSet_Ioo] with u e hu
      obtain ⟨l0, l⟩ := S.ent_low v hu
      rw [e, Pi.zero_apply] at l
      have := Le_zero (div_pos (S.pos _) (S.pos v)) ((mul_eq_zero.1 (le_antisymm (by linarith only [l]) l0)).resolve_left
        (mul_pos (Lk_facts S.h hu.1 hu.2).2.1 (S.pos v)).ne')
      rwa [div_eq_one_iff_eq (S.pos v).ne'] at this
    have := Measure.eqOn_open_of_ae_eq eqv isOpen_Ioo (S.cont.comp_continuousOn (continuousOn_const.add
      (continuousOn_log.mono fun u hu => hu.1.ne'))) continuousOn_const (show exp (t - v) ∈ Ioo (0:ℝ) (1/2) from
      ⟨exp_pos _, by rw [← lt_log_iff_exp_lt (by norm_num)]; linarith only [ht]⟩)
    simpa [log_exp] using this
  have const : f = fun _ => f v := funext fun s => by
    have h := fun x (hx : x ≤ max s v) => per (max s v - log (1/2) + 1) x (by linarith only [hx])
    rw [h s (le_max_left _ _), h v (le_max_right _ _)]
  have e := S.eq v
  have l : LB q f v = f v ^ 2 * LB q (fun _ => 1) 0 := by
    conv_lhs => rw [const]
    unfold LB
    rw [← integral_const_mul]
    congr 1; funext p; ring
  rw [l] at e
  have c1 : Lc q * LB q (fun _ => 1) 0 = 1 := inv_mul_cancel₀ (LB_one_pos S.h).ne'
  exact mul_left_cancel₀ (S.pos v).ne' (by linear_combination -e - (f v ^ 2) * c1)

/-- at an end where the integral of the entropy converges the solution tends to `1` -/
lemma LSol.ends {q : ℝ × ℝ} {f : ℝ → ℝ} {δ : ℝ} {C : NNReal} (S : LSol q f δ C) {l : Filter ℝ} [l.IsCountablyGenerated]
    (tr : ∀ x : ℝ, Tendsto (fun v => v + x) l l) {c : ℝ} (hc : Tendsto (fun x => ∫ y in (0:ℝ)..x, LEn q f y) l (𝓝 c)) :
    Tendsto f l (𝓝 1) := by
  refine tendsto_of_subseq_tendsto fun w hw => ?_
  obtain ⟨σ, F, σm, SF, tF⟩ := S.limit w
  refine ⟨σ, ?_⟩
  obtain ⟨A, hA⟩ := Lig_abs S.h C S.d0
  have maj := head_int (show q.1 < 1 by linarith only [S.h.1, S.h.2.2]) A
  have cE := S.left_identity.1
  have bd : ∀ {g : ℝ → ℝ}, LSol q g δ C → ∀ v, ∀ᵐ u ∂volume.restrict (Ioo (0:ℝ) (1/2)), ‖Lig q g v u‖ ≤ A * u ^ (-q.1) := fun Sg v =>
    ae_restrict_of_forall_mem measurableSet_Ioo (hA _ Sg.lf Sg.b v)
  have Et : ∀ x, Tendsto (fun n => LEn q f (w (σ n) + x)) atTop (𝓝 (LEn q F x)) := fun x => by
    have e : ∀ n, LEn q f (w (σ n) + x) = LEn q (fun y => f (w (σ n) + y)) x := fun n => by simp only [LEn, add_assoc]
    simp only [e]
    refine tendsto_integral_of_dominated_convergence (fun u => A * u ^ (-q.1)) (fun n => ((Lig_meas q
      (S.shift _).cont.measurable).comp measurable_prodMk_left).aestronglyMeasurable) maj (fun n => bd (S.shift _) x)
      (ae_of_all _ fun u => ?_)
    have y0 : ∀ s, F s / F x ≠ 0 := fun s => div_ne_zero (SF.pos s).ne' (SF.pos x).ne'
    have ty := (tF (x + log u)).div (tF x) (SF.pos x).ne'
    have tz := (tF (x + log (1 - u))).div (tF x) (SF.pos x).ne'
    have Te : ∀ {t : ℕ → ℝ} {a : ℝ}, Tendsto t atTop (𝓝 a) → a ≠ 0 → Tendsto (fun n => Le (t n)) atTop (𝓝 (Le a)) := fun ht ha =>
      ((ht.mul (ht.log ha)).sub ht).add_const 1
    exact ((tF x).const_mul _).mul ((((Te ty (y0 _)).const_mul _).add (ty.mul ((tz.sub_const 1).sub (tz.log (y0 _))))).sub
      ((Te tz (y0 _)).const_mul _))
  have F1 := SF.of_zero (zero_of_prim SF.left_identity.1 fun x => by
    have t1 : Tendsto (fun n => ∫ y in (0:ℝ)..x, LEn q f (w (σ n) + y)) atTop (𝓝 (∫ y in (0:ℝ)..x, LEn q F y)) :=
      intervalIntegral.tendsto_integral_filter_of_dominated_convergence (fun _ => ∫ u in Ioo (0:ℝ) (1/2), A * u ^ (-q.1))
        (.of_forall fun n => (cE.comp (continuous_const_add _)).aestronglyMeasurable)
        (.of_forall fun n => ae_of_all _ fun y _ => norm_integral_le_of_norm_le maj (bd S _)) intervalIntegrable_const
        (ae_of_all _ fun y _ => Et y)
    have ws := hw.comp σm.tendsto_atTop
    have t2 := (hc.comp ((tr x).comp ws)).sub (hc.comp ws)
    rw [sub_self] at t2
    refine tendsto_nhds_unique t1 (t2.congr fun n => ?_)
    have i : ∀ a b, IntervalIntegrable (LEn q f) volume a b := fun a b => cE.intervalIntegrable a b
    simp only [Function.comp_apply]
    rw [intervalIntegral.integral_interval_sub_left (i _ _) (i _ _), intervalIntegral.integral_comp_add_left, add_zero]) 0
  simpa only [F1, add_zero] using tF 0

lemma LSol.rigid {q : ℝ × ℝ} {f : ℝ → ℝ} {δ : ℝ} {C : NNReal} (S : LSol q f δ C) : ∀ v, f v = 1 := by
  obtain ⟨cE, G, ⟨⟨M, hM⟩, lim⟩, hG⟩ := S.left_identity
  have E0 : ∀ v, 0 ≤ LEn q f v := fun v => setIntegral_nonneg measurableSet_Ioo fun u hu => by
    have := S.ent_low v hu
    show 0 ≤ Lig q f v u
    linarith only [this.1, this.2]
  set I : ℝ → ℝ := fun x => ∫ y in (0:ℝ)..x, LEn q f y with hI
  have sb : ∀ x y, I y - I x = ∫ v in x..y, LEn q f v := fun x y =>
    intervalIntegral.integral_interval_sub_left (cE.intervalIntegrable _ _) (cE.intervalIntegrable _ _)
  have mono : Monotone I := fun x y xy => by
    rw [← sub_nonneg, sb]; exact intervalIntegral.integral_nonneg xy fun _ _ => E0 _
  have I0 : I 0 = 0 := intervalIntegral.integral_same
  have B : ∀ N, 0 ≤ N → I N - I (-N) ≤ G N := fun N n => by rw [sb]; exact hG N n
  have up : ∀ x, I x ≤ M := fun x => by
    have n := abs_nonneg x
    have h1 := mono (le_abs_self x)
    have h2 := mono (neg_nonpos.2 n)
    linarith only [h1, h2, I0, B _ n, (le_abs_self _).trans (hM _ n)]
  have dn : ∀ x, -M ≤ I x := fun x => by
    have n := abs_nonneg x
    have h1 := mono (neg_abs_le x)
    have h2 := mono n
    linarith only [h1, h2, I0, B _ n, (le_abs_self _).trans (hM _ n)]
  have top := S.ends (l := atTop) (fun x => tendsto_atTop_add_const_right _ x tendsto_id)
    (tendsto_atTop_ciSup mono ⟨M, by rintro _ ⟨x, rfl⟩; exact up x⟩)
  have bot := S.ends (l := atBot) (fun x => tendsto_atBot_add_const_right _ x tendsto_id)
    (tendsto_atBot_ciInf mono ⟨-M, by rintro _ ⟨x, rfl⟩; exact dn x⟩)
  refine S.of_zero (zero_of_prim cE fun x => ?_)
  have z : ∀ N, |x| ≤ N → |I x| ≤ G N := fun N hN => by
    have n := (abs_nonneg x).trans hN
    have h1 := mono ((le_abs_self x).trans hN)
    have h2 := mono ((neg_le_neg hN).trans (neg_abs_le x))
    have h3 := mono n
    have h4 := mono (neg_nonpos.2 n)
    exact abs_le.2 ⟨by linarith only [h2, h3, I0, B _ n], by linarith only [h1, h4, I0, B _ n]⟩
  exact abs_nonpos_iff.1 (ge_of_tendsto (lim top bot) ((eventually_ge_atTop |x|).mono z))

end
end Smol1
