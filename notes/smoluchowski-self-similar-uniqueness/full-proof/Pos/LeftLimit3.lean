import Pos.LeftLimit6
import Pos.LeftLimit7
import Pos.LeftLimit8
import Pos.LeftLimit19
/-! CONTINUATION-SHORT 2-3: the only regular solution bounded away from zero is `1`. -/
open MeasureTheory Set Filter Topology Real Bio.smoluchowski_self_similar_uniqueness
namespace Smol1
noncomputable section

/-- the integrand of `E(f)(v)` -/
def Lig (q : ℝ × ℝ) (f : ℝ → ℝ) (v u : ℝ) : ℝ :=
  Lk q u * f v * Lbrk q u (f (v + log u) / f v) (f (v + log (1 - u)) / f v)

/-- integrable majorant and positivity of the integrand -/
lemma Lig_bounds {q : ℝ × ℝ} (h : 0 < q.2 ∧ q.2 < q.1 ∧ q.1 + q.2 < 1) {C : NNReal} {δ : ℝ} (δ0 : 0 < δ) :
    ∃ A : ℝ, ∀ f : ℝ → ℝ, LipschitzWith C f → (∀ v, δ ≤ f v ∧ f v ≤ C) →
      (∀ v t : ℝ, 0 ≤ t → f (v + t) ≤ f v * exp ((1 + (q.1 + q.2) / 4) * t)) →
      ∀ v u : ℝ, 0 < u → u < 1/2 → |Lig q f v u| ≤ A * u ^ (-q.1) ∧
        0.02 * (Lk q u - LN q u) * f v * Le (f (v + log u) / f v) ≤ Lig q f v u := by
  set W : ℝ := C / δ with hW
  set Z : ℝ := 2 * C / δ with hZ
  refine ⟨C * (16 * (W + 1) ^ 2 + 8 * W * (Z ^ 2 * W) + 8 * Z ^ 2), fun f lf bf sl v u u0 u1 => ?_⟩
  set m := 1 + (q.1 + q.2) / 4 with hm
  have r0 : 0 < 1 - u := by linarith
  have fp : ∀ x, 0 < f x := fun x => δ0.trans_le (bf x).1
  have C0 : (0:ℝ) ≤ C := C.2
  set y := f (v + log u) / f v with hy
  set z := f (v + log (1 - u)) / f v with hz
  have y0 : 0 < y := div_pos (fp _) (fp _)
  have z0 : 0 < z := div_pos (fp _) (fp _)
  have ratio : ∀ a b : ℝ, f a / f b ≤ W := fun a b => div_le_div₀ C0 (bf a).2 δ0 (bf b).1
  have yW : y ≤ W := ratio _ _
  have zW : z ≤ W := ratio _ _
  have zW' : z⁻¹ ≤ W := by rw [hz, inv_div]; exact ratio _ _
  have W0 : 0 ≤ W := y0.le.trans yW
  have zu : |z - 1| ≤ Z * u := by
    have l := lf.dist_le_mul (v + log (1 - u)) v
    rw [Real.dist_eq, Real.dist_eq, add_sub_cancel_left] at l
    have lg : |log (1 - u)| ≤ 2 * u := by
      rw [abs_of_nonpos (log_nonpos r0.le (by linarith))]
      have := log_le_sub_one_of_pos (inv_pos.2 r0)
      rw [log_inv] at this
      have : (1 - u)⁻¹ ≤ 1 + 2 * u := by
        rw [inv_le_iff_one_le_mul₀ r0]; nlinarith
      linarith
    have e : z - 1 = (f (v + log (1 - u)) - f v) / f v := by
      rw [hz, sub_div, div_self (fp v).ne']
    rw [e, abs_div, abs_of_pos (fp v), div_le_iff₀ (fp v)]
    refine l.trans ((mul_le_mul_of_nonneg_left lg C0).trans ?_)
    have : Z * δ = 2 * C := by rw [hZ]; field_simp
    have Z0 : 0 ≤ Z := by rw [hZ]; positivity
    nlinarith [mul_le_mul_of_nonneg_left (bf v).1 (mul_nonneg Z0 u0.le)]
  have z2 : (z - 1) ^ 2 ≤ Z ^ 2 * u ^ 2 := by
    rw [← mul_pow, ← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) zu 2
  obtain ⟨k0, kN, kN', k8, kq⟩ := Lk_facts h u0 u1
  have y1 : u ^ m ≤ y := by
    have := sl (v + log u) (-log u) (by linarith [log_nonpos u0.le (by linarith : u ≤ 1)])
    rw [add_neg_cancel_right] at this
    rw [hy, le_div_iff₀ (fp v), rpow_def_of_pos u0]
    have e : exp (m * -log u) = (exp (log u * m))⁻¹ := by rw [← exp_neg]; ring_nf
    rw [e, le_mul_inv_iff₀ (exp_pos _)] at this
    linarith
  have y2 : u ^ m * (z / (1 - u) ^ m) ≤ y := by
    have le : log u ≤ log (1 - u) := log_le_log u0 (by linarith)
    have := sl (v + log u) (log (1 - u) - log u) (by linarith)
    rw [show v + log u + (log (1 - u) - log u) = v + log (1 - u) by ring] at this
    have e : exp (m * (log (1 - u) - log u)) = (1 - u) ^ m / u ^ m := by
      rw [rpow_def_of_pos r0, rpow_def_of_pos u0, ← exp_sub]; ring_nf
    rw [e] at this
    have um := rpow_pos_of_pos u0 m
    have rm := rpow_pos_of_pos r0 m
    rw [hy, hz]
    rw [show u ^ m * (f (v + log (1 - u)) / f v / (1 - u) ^ m)
        = (f (v + log (1 - u)) * (u ^ m / (1 - u) ^ m)) / f v by field_simp]
    refine div_le_div_of_nonneg_right ?_ (fp v).le
    rw [← mul_div_assoc, div_le_iff₀ rm]
    rw [← mul_div_assoc, le_div_iff₀ um] at this
    linarith
  have ent := left_entropy h u0 u1 z0 y1 y2
  have kq' : Lk q u * (1 - Lq q u) = Lk q u - LN q u := by
    unfold Lq; rw [mul_sub, mul_one, mul_div_cancel₀ _ k0.ne']
  have Ey := Le_nn y0
  have Ez := Le_nn z0
  have Dz := Ld_nn z0
  have q1 : 0 ≤ Lq q (1 - u) := Lq_nn r0.le (by linarith)
  have qle : Lq q (1 - u) ≤ 1 := le_of_mul_le_mul_left (by rw [mul_one]; exact kq) k0
  have low : 0.02 * (Lk q u - LN q u) * f v * Le y ≤ Lig q f v u := by
    have := mul_le_mul_of_nonneg_left ent (mul_pos k0 (fp v)).le
    refine le_trans (le_of_eq ?_) this
    rw [← kq']; ring
  refine ⟨?_, low⟩
  have nn : 0 ≤ Lig q f v u := le_trans (by have := fp v; positivity) low
  rw [abs_of_nonneg nn]
  have E1 : Le y ≤ (W + 1) ^ 2 := (Le_le y0).trans (sq_le_sq' (by linarith) (by linarith))
  have D1 : Ld z ≤ Z ^ 2 * W * u ^ 2 := by
    refine (Ld_le z0).trans ?_
    rw [div_eq_mul_inv]
    have := mul_le_mul z2 zW' (inv_nonneg.2 z0.le) (by positivity)
    nlinarith
  have uu : u ^ (-1 - q.1) * u ^ 2 ≤ u ^ (-q.1) := by
    rw [← rpow_natCast u 2, ← rpow_add u0]
    exact rpow_le_rpow_of_exponent_ge u0 (by linarith) (by push_cast; linarith)
  have P := rpow_pos_of_pos u0 (-q.1)
  have k2 : Lk q u * u ^ 2 ≤ 8 * u ^ (-q.1) := by
    have := mul_le_mul_of_nonneg_right k8 (sq_nonneg u)
    nlinarith
  have T1 : Lk q u * ((1 - Lq q u) * Le y) ≤ 16 * u ^ (-q.1) * (W + 1) ^ 2 := by
    rw [← mul_assoc, kq']
    exact mul_le_mul kN' E1 Ey (by positivity)
  have T2 : Lk q u * (y * Ld z) ≤ 8 * u ^ (-q.1) * (W * (Z ^ 2 * W)) := by
    have h1 := mul_le_mul_of_nonneg_left (mul_le_mul yW D1 Dz W0) k0.le
    have h2 := mul_le_mul_of_nonneg_right k2 (show 0 ≤ W * (Z ^ 2 * W) by positivity)
    exact h1.trans (le_of_eq_of_le (by ring) h2)
  have T3 : 0 ≤ Lk q u * (Lq q (1 - u) * Le z) := by positivity
  have br : Lk q u * Lbrk q u y z ≤ u ^ (-q.1) * (16 * (W + 1) ^ 2 + 8 * W * (Z ^ 2 * W) + 8 * Z ^ 2) := by
    unfold Lbrk
    have : 0 ≤ u ^ (-q.1) * (8 * Z ^ 2) := by positivity
    rw [mul_sub, mul_add]
    linarith only [T1, T2, T3, this]
  have B0 : 0 ≤ Lk q u * Lbrk q u y z := by
    have : 0 ≤ (Lk q u * Lbrk q u y z) * f v := by
      have e : Lig q f v u = (Lk q u * Lbrk q u y z) * f v := by unfold Lig; rw [← hy, ← hz]; ring
      rwa [e] at nn
    exact nonneg_of_mul_nonneg_left this (fp v)
  have := mul_le_mul br (bf v).2 (fp v).le (le_trans B0 br)
  have e : Lig q f v u = (Lk q u * Lbrk q u y z) * f v := by unfold Lig; rw [← hy, ← hz]; ring
  rw [e]; refine this.trans_eq ?_; ring

lemma left_rigid {q : ℝ × ℝ} (h : 0 < q.2 ∧ q.2 < q.1 ∧ q.1 + q.2 < 1) {C : NNReal} {δ : ℝ} (δ0 : 0 < δ)
    {f : ℝ → ℝ} (lf : LipschitzWith C f) (bf : ∀ v, δ ≤ f v ∧ f v ≤ C)
    (eq : ∀ v, f v = Lc q * LB q f v) : ∀ v, f v = 1 := by
  have a1 : q.1 < 1 := by linarith [h.1, h.2.2]
  have sl := left_slope h δ0 lf bf eq
  obtain ⟨A, hA⟩ := Lig_bounds h (C := C) δ0
  have C0 : (0:ℝ) ≤ C := C.2
  -- integrability in `u`
  have maj : IntegrableOn (fun u : ℝ => A * u ^ (-q.1)) (Ioo 0 (1/2)) :=
    ((intervalIntegral.integrableOn_Ioo_rpow_iff (by norm_num)).2 (by linarith)).const_mul _
  have mL : ∀ g : ℝ → ℝ, Measurable g → Measurable (fun p : ℝ × ℝ => Lig q g p.1 p.2) := by
    intro g mg
    unfold Lig Lbrk Le Ld Lq LN Lk
    fun_prop
  have bd : ∀ g : ℝ → ℝ, LipschitzWith C g → (∀ v, δ ≤ g v ∧ g v ≤ C) →
      (∀ v t : ℝ, 0 ≤ t → g (v + t) ≤ g v * exp ((1 + (q.1 + q.2) / 4) * t)) → ∀ v,
      ∀ᵐ u ∂volume.restrict (Ioo (0:ℝ) (1/2)), ‖Lig q g v u‖ ≤ A * u ^ (-q.1) := fun g a b c v =>
    (ae_restrict_iff' measurableSet_Ioo).2 (ae_of_all _ fun u hu => (hA g a b c v u hu.1 hu.2).1)
  have iu : ∀ g : ℝ → ℝ, LipschitzWith C g → (∀ v, δ ≤ g v ∧ g v ≤ C) →
      (∀ v t : ℝ, 0 ≤ t → g (v + t) ≤ g v * exp ((1 + (q.1 + q.2) / 4) * t)) → ∀ v,
      IntegrableOn (Lig q g v) (Ioo 0 (1/2)) := fun g a b c v =>
    maj.mono' (((mL g a.continuous.measurable).comp measurable_prodMk_left).aestronglyMeasurable) (bd g a b c v)
  have pos : ∀ g : ℝ → ℝ, LipschitzWith C g → (∀ v, δ ≤ g v ∧ g v ≤ C) →
      (∀ v t : ℝ, 0 ≤ t → g (v + t) ≤ g v * exp ((1 + (q.1 + q.2) / 4) * t)) → ∀ v,
      ∀ u ∈ Ioo (0:ℝ) (1/2), 0 ≤ Lig q g v u := by
    intro g a b c v u hu
    refine le_trans ?_ (hA g a b c v u hu.1 hu.2).2
    have g0 : ∀ x, 0 < g x := fun x => δ0.trans_le (b x).1
    have := (Lk_facts h hu.1 hu.2).2.1
    have := g0 v
    have := Le_nn (div_pos (g0 (v + log u)) (g0 v))
    positivity
  have En0 : ∀ g : ℝ → ℝ, LipschitzWith C g → (∀ v, δ ≤ g v ∧ g v ≤ C) →
      (∀ v t : ℝ, 0 ≤ t → g (v + t) ≤ g v * exp ((1 + (q.1 + q.2) / 4) * t)) → ∀ v,
      0 ≤ LEn q g v := fun g a b c v => setIntegral_nonneg measurableSet_Ioo (pos g a b c v)
  have Enb : ∀ g : ℝ → ℝ, LipschitzWith C g → (∀ v, δ ≤ g v ∧ g v ≤ C) →
      (∀ v t : ℝ, 0 ≤ t → g (v + t) ≤ g v * exp ((1 + (q.1 + q.2) / 4) * t)) → ∀ v,
      ‖LEn q g v‖ ≤ ∫ u in Ioo (0:ℝ) (1/2), A * u ^ (-q.1) := fun g a b c v =>
    norm_integral_le_of_norm_le maj (bd g a b c v)
  have Enm : ∀ g : ℝ → ℝ, Measurable g → StronglyMeasurable (LEn q g) := fun g mg =>
    StronglyMeasurable.integral_prod_right (ν := volume.restrict (Ioo (0:ℝ) (1/2)))
      (mL g mg).stronglyMeasurable
  -- zero entropy forces the solution `1`
  have zero : ∀ g : ℝ → ℝ, LipschitzWith C g → (∀ v, δ ≤ g v ∧ g v ≤ C) →
      (∀ v t : ℝ, 0 ≤ t → g (v + t) ≤ g v * exp ((1 + (q.1 + q.2) / 4) * t)) →
      (∀ v, g v = Lc q * LB q g v) → (∀ᵐ v, LEn q g v = 0) → ∀ v, g v = 1 := by
    intro g a b c geq z
    have g0 : ∀ x, 0 < g x := fun x => δ0.trans_le (b x).1
    have per : ∀ v, LEn q g v = 0 → ∀ t < v + log (1/2), g t = g v := by
      intro v hv t ht
      have h0 := (setIntegral_eq_zero_iff_of_nonneg_ae ((ae_restrict_iff' measurableSet_Ioo).2
        (ae_of_all _ (pos g a b c v))) (iu g a b c v)).1 hv
      have eqv : (fun u => g (v + log u)) =ᵐ[volume.restrict (Ioo (0:ℝ) (1/2))] (fun _ => g v) := by
        filter_upwards [h0, ae_restrict_mem measurableSet_Ioo] with u e hu
        have l := (hA g a b c v u hu.1 hu.2).2
        rw [e] at l
        have y0 := div_pos (g0 (v + log u)) (g0 v)
        have p : 0 < 0.02 * (Lk q u - LN q u) * g v := by
          have := (Lk_facts h hu.1 hu.2).2.1
          have := g0 v
          positivity
        have : Le (g (v + log u) / g v) = 0 := by
          refine le_antisymm ?_ (Le_nn y0)
          exact nonpos_of_mul_nonpos_right l p
        have := Le_zero y0 this
        rwa [div_eq_one_iff_eq (g0 v).ne'] at this
      have cont : ContinuousOn (fun u => g (v + log u)) (Ioo (0:ℝ) (1/2)) :=
        a.continuous.comp_continuousOn (continuousOn_const.add
          (continuousOn_log.mono fun u hu => hu.1.ne'))
      have eon := Measure.eqOn_open_of_ae_eq eqv isOpen_Ioo cont continuousOn_const
      have hu : exp (t - v) ∈ Ioo (0:ℝ) (1/2) := by
        refine ⟨exp_pos _, ?_⟩
        have := exp_lt_exp.2 (show t - v < log (1/2) by linarith)
        rwa [exp_log (by norm_num : (0:ℝ) < 1/2)] at this
      have := eon hu
      simpa [log_exp] using this
    have far : ∀ T : ℝ, ∃ v > T, LEn q g v = 0 := by
      intro T
      by_contra hc
      push Not at hc
      have : volume (Ioi T) = 0 := measure_mono_null (fun v hv => hc v hv) (ae_iff.1 z)
      simp at this
    have const : ∀ s t, g s = g t := by
      intro s t
      obtain ⟨v, hv, e⟩ := far (max s t - log (1/2))
      rw [per v e s (by linarith [le_max_left s t]), per v e t (by linarith [le_max_right s t])]
    intro v
    have e := geq v
    have gc : g = fun _ => g v := funext fun x => const x v
    have l : LB q g v = g v ^ 2 * LB q (fun _ => 1) 0 := by
      conv_lhs => rw [gc]
      unfold LB
      rw [← integral_const_mul]
      congr 1; funext p; ring
    rw [l] at e
    have c1 : Lc q * LB q (fun _ => 1) 0 = 1 := inv_mul_cancel₀ (LB_one_pos h).ne'
    have : g v * (g v - 1) = 0 := by linear_combination -e - (g v ^ 2) * c1
    rcases mul_eq_zero.1 this with x | x
    · exact absurd x (g0 v).ne'
    · linarith
  obtain ⟨⟨M, hM⟩, hlim⟩ := left_identity h δ0 lf bf eq
  have mf := lf.continuous.measurable
  have En_int : Integrable (LEn q f) := by
    have ii : ∀ n : ℕ, IntegrableOn (LEn q f) (Ioc (-(n:ℝ)) n) := fun n =>
      IntegrableOn.of_bound measure_Ioc_lt_top (Enm f mf).aestronglyMeasurable _
        (ae_of_all _ (Enb f lf bf sl))
    refine integrable_of_intervalIntegral_norm_bounded (μ := volume) (l := atTop) M
      (a := fun n : ℕ => -(n:ℝ)) (b := fun n : ℕ => (n:ℝ)) ii
      (tendsto_neg_atTop_atBot.comp tendsto_natCast_atTop_atTop) tendsto_natCast_atTop_atTop
      (Eventually.of_forall fun n => ?_)
    have : (fun x => ‖LEn q f x‖) = LEn q f := funext fun x => Real.norm_of_nonneg (En0 f lf bf sl x)
    rw [this]
    exact hM n (Nat.cast_nonneg n)
  -- every sequence of translates going to an end tends to `1` along a subsequence
  have ends : ∀ w : ℕ → ℝ, Tendsto (fun n => |w n|) atTop atTop →
      ∃ σ : ℕ → ℕ, Tendsto (fun n => f (w (σ n))) atTop (𝓝 1) := by
    intro w hw
    set g : ℕ → ℝ → ℝ := fun n x => f (x + w n) with hg
    have lg : ∀ n, LipschitzWith C (g n) := fun n => LipschitzWith.of_dist_le_mul fun x y => by
      simpa [hg, dist_add_right] using lf.dist_le_mul (x + w n) (y + w n)
    have cpt : IsCompact (univ.pi fun _ : ℚ => Icc (0:ℝ) C) := isCompact_univ_pi fun _ => isCompact_Icc
    obtain ⟨G, _, σ, σm, tσ⟩ := cpt.tendsto_subseq (x := fun n => fun r : ℚ => g n r)
      (fun n r _ => ⟨δ0.le.trans (bf _).1, (bf _).2⟩)
    have tr : ∀ r : ℚ, Tendsto (fun n => g (σ n) r) atTop (𝓝 (G r)) := fun r =>
      ((continuous_apply r).tendsto _).comp tσ
    have cau : ∀ x : ℝ, CauchySeq (fun n => g (σ n) x) := by
      intro x
      refine Metric.cauchySeq_iff.2 fun e e0 => ?_
      have C1 : (0:ℝ) < C + 1 := by positivity
      obtain ⟨r, r1, r2⟩ := exists_rat_btwn (show x < x + e / (4 * (C + 1)) by
        have : 0 < e / (4 * (C + 1)) := by positivity
        linarith)
      obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.1 (tr r).cauchySeq (e / 2) (by positivity)
      have near : ∀ n, dist (g n x) (g n r) ≤ e / 4 := fun n => by
        refine ((lg n).dist_le_mul _ _).trans ?_
        have d : dist x (r:ℝ) ≤ e / (4 * (C + 1)) := by
          rw [Real.dist_eq, abs_sub_comm, abs_of_nonneg (by linarith)]; linarith
        refine (mul_le_mul (show (C:ℝ) ≤ C + 1 by linarith) d dist_nonneg C1.le).trans_eq ?_
        field_simp
      refine ⟨N, fun m hm n hn => ?_⟩
      have t := dist_triangle4_right (g (σ m) x) (g (σ n) x) (g (σ m) r) (g (σ n) r)
      linarith [hN m hm n hn, near (σ m), near (σ n)]
    choose F tF using fun x => cauchySeq_tendsto_of_complete (cau x)
    have lF : LipschitzWith C F := LipschitzWith.of_dist_le_mul fun x y =>
      le_of_tendsto ((tF x).dist (tF y)) (Eventually.of_forall fun n => (lg _).dist_le_mul x y)
    have bF : ∀ x, δ ≤ F x ∧ F x ≤ C := fun x =>
      ⟨ge_of_tendsto (tF x) (Eventually.of_forall fun n => (bf _).1),
        le_of_tendsto (tF x) (Eventually.of_forall fun n => (bf _).2)⟩
    have slF : ∀ v t : ℝ, 0 ≤ t → F (v + t) ≤ F v * exp ((1 + (q.1 + q.2) / 4) * t) := fun v t t0 =>
      le_of_tendsto_of_tendsto' (tF (v + t)) ((tF v).mul_const _) fun n => by
        simpa only [hg, add_right_comm] using sl (v + w (σ n)) t t0
    have geq : ∀ n x, g n x = Lc q * LB q (g n) x := by
      intro n x
      simp only [hg]
      rw [eq (x + w n)]
      unfold LB
      simp only [add_right_comm]
    have eF : ∀ x, F x = Lc q * LB q F x := by
      intro x
      have : Tendsto (fun n => LB q (g (σ n)) x) atTop (𝓝 (LB q F x)) :=
        LB_tendsto (C := C) (l := q.2) (u := q.1) h.1 h.2.1.le a1 (q := fun _ => q)
          (fun _ => ⟨h.2.1.le, le_rfl, le_rfl, h.2.1.le⟩) tendsto_const_nhds (fun n => (lg _).continuous)
          (fun n y => by
            rw [abs_of_nonneg (show 0 ≤ g (σ n) y from δ0.le.trans (bf _).1)]; exact (bf _).2) tF x
      exact tendsto_nhds_unique (tF x) ((this.const_mul _).congr fun n => (geq _ x).symm)
    have Et : ∀ x, Tendsto (fun n => LEn q f (x + w (σ n))) atTop (𝓝 (LEn q F x)) := by
      intro x
      have e : ∀ n, LEn q f (x + w (σ n)) = LEn q (g (σ n)) x := fun n => by
        simp only [LEn, hg, add_right_comm]
      simp only [e]
      refine tendsto_integral_of_dominated_convergence (fun u => A * u ^ (-q.1))
        (fun n => ((mL _ (lg _).continuous.measurable).comp measurable_prodMk_left).aestronglyMeasurable)
        maj (fun n => bd _ (lg _) (fun v => bf _) (fun v t t0 => by
          simpa only [hg, add_right_comm] using sl (v + w (σ n)) t t0) x) (ae_of_all _ fun u => ?_)
      have F0 : F x ≠ 0 := (δ0.trans_le (bF x).1).ne'
      have y0 : ∀ s, F s / F x ≠ 0 := fun s => div_ne_zero (δ0.trans_le (bF s).1).ne' F0
      have ty := (tF (x + log u)).div (tF x) F0
      have tz := (tF (x + log (1 - u))).div (tF x) F0
      have Te : ∀ {t : ℕ → ℝ} {a : ℝ}, Tendsto t atTop (𝓝 a) → a ≠ 0 →
          Tendsto (fun n => Le (t n)) atTop (𝓝 (Le a)) := fun ht ha =>
        ((ht.mul (ht.log ha)).sub ht).add_const 1
      exact ((tF x).const_mul _).mul
        ((((Te ty (y0 _)).const_mul _).add (ty.mul ((tz.sub_const 1).sub (tz.log (y0 _))))).sub
          ((Te tz (y0 _)).const_mul _))
    have zF : ∀ᵐ x, LEn q F x = 0 := by
      have zT : ∀ T : ℝ, 0 ≤ T → ∀ᵐ x ∂volume.restrict (Ioc (-T) T), LEn q F x = 0 := by
        intro T T0
        have lim : Tendsto (fun n => ∫ x in Ioc (-T) T, LEn q f (x + w (σ n))) atTop
            (𝓝 (∫ x in Ioc (-T) T, LEn q F x)) := by
          refine tendsto_integral_of_dominated_convergence
            (fun _ => ∫ u in Ioo (0:ℝ) (1/2), A * u ^ (-q.1))
            (fun n => ((Enm f mf).comp_measurable (measurable_add_const _)).aestronglyMeasurable)
            (integrableOn_const measure_Ioc_lt_top.ne) (fun n => ae_of_all _ fun x => Enb f lf bf sl _)
            (ae_of_all _ Et)
        have lim0 : Tendsto (fun n => ∫ x in Ioc (-T) T, LEn q f (x + w (σ n))) atTop (𝓝 0) := by
          -- the tail of an integrable function
          have tail : Tendsto (fun n => ∫ x, {y : ℝ | |w (σ n)| - T ≤ |y|}.indicator (LEn q f) x) atTop (𝓝 0) := by
            have z0 : ∫ _ : ℝ, (0:ℝ) = 0 := integral_zero _ _
            rw [show 𝓝 (0:ℝ) = 𝓝 (∫ _ : ℝ, (0:ℝ)) by rw [z0]]
            refine tendsto_integral_of_dominated_convergence (LEn q f)
              (fun n => (Enm f mf).aestronglyMeasurable.indicator
                (measurableSet_le measurable_const measurable_id.abs)) En_int
              (fun n => ae_of_all _ fun x => ?_) (ae_of_all _ fun x => ?_)
            · exact (norm_indicator_le_norm_self _ _).trans_eq (Real.norm_of_nonneg (En0 f lf bf sl x))
            · refine tendsto_const_nhds.congr' ?_
              filter_upwards [(hw.comp σm.tendsto_atTop).eventually_gt_atTop (|x| + T)] with n hn
              refine (indicator_of_notMem (fun c => ?_) _).symm
              have c' : |w (σ n)| - T ≤ |x| := c
              have hn' : |x| + T < |w (σ n)| := hn
              linarith
          refine squeeze_zero (fun n => integral_nonneg fun x => En0 f lf bf sl _) (fun n => ?_) tail
          have m : MeasurableSet {y : ℝ | |w (σ n)| - T ≤ |y|} :=
            measurableSet_le measurable_const measurable_id.abs
          rw [← integral_indicator measurableSet_Ioc,
            ← integral_add_right_eq_self (fun x => {y : ℝ | |w (σ n)| - T ≤ |y|}.indicator (LEn q f) x) (w (σ n))]
          refine integral_mono_of_nonneg (ae_of_all _ fun x => indicator_nonneg (fun y _ => En0 f lf bf sl _) _)
            ((En_int.indicator m).comp_add_right _) (ae_of_all _ fun x => ?_)
          by_cases hx : x ∈ Ioc (-T) T
          · have mem : x + w (σ n) ∈ {y : ℝ | |w (σ n)| - T ≤ |y|} := by
              show |w (σ n)| - T ≤ |x + w (σ n)|
              have : |x| ≤ T := abs_le.2 ⟨hx.1.le, hx.2⟩
              have := abs_sub_abs_le_abs_add (w (σ n)) x
              rw [add_comm x]; linarith
            simp only [indicator_of_mem hx, indicator_of_mem mem, le_refl]
          · simp only [indicator_of_notMem hx]
            exact indicator_nonneg (fun y _ => En0 f lf bf sl _) _
        have e := tendsto_nhds_unique lim lim0
        have i : IntegrableOn (LEn q F) (Ioc (-T) T) :=
          IntegrableOn.of_bound measure_Ioc_lt_top (Enm F lF.continuous.measurable).aestronglyMeasurable _
            (ae_of_all _ (Enb F lF bF slF))
        exact (integral_eq_zero_iff_of_nonneg (fun x => En0 F lF bF slF x) i).1 e
      have all : ∀ n : ℕ, ∀ᵐ x, x ∈ Ioc (-(n:ℝ)) n → LEn q F x = 0 := fun n =>
        (ae_restrict_iff' measurableSet_Ioc).1 (zT n (Nat.cast_nonneg n))
      filter_upwards [ae_all_iff.2 all] with x hx
      obtain ⟨n, hn⟩ := exists_nat_gt |x|
      have := abs_lt.1 hn
      exact hx n ⟨this.1, this.2.le⟩
    have F1 := zero F lF bF slF eF zF
    refine ⟨σ, ?_⟩
    have := tF 0
    rw [F1 0] at this
    simpa [hg] using this
  have lim1 : ∀ l : Filter ℝ, l.IsCountablyGenerated → Tendsto (fun x : ℝ => |x|) l atTop → Tendsto f l (𝓝 1) := by
    intro l _ hl
    refine tendsto_of_seq_tendsto fun w hw => ?_
    refine tendsto_of_subseq_tendsto fun ns hns => ?_
    exact ends _ (hl.comp (hw.comp hns))
  have top := lim1 atTop inferInstance tendsto_abs_atTop_atTop
  have bot := lim1 atBot inferInstance tendsto_abs_atBot_atTop
  have I0 : ∫ x, LEn q f x ≤ 0 := by
    refine le_of_forall_pos_le_add fun η η0 => ?_
    rw [zero_add]
    refine le_of_tendsto (intervalIntegral_tendsto_integral En_int tendsto_neg_atTop_atBot tendsto_id)
      (hlim top bot η η0)
  have I1 : ∫ x, LEn q f x = 0 := le_antisymm I0 (integral_nonneg (En0 f lf bf sl))
  exact zero f lf bf sl eq ((integral_eq_zero_iff_of_nonneg (En0 f lf bf sl) En_int).1 I1)

end
end Smol1
