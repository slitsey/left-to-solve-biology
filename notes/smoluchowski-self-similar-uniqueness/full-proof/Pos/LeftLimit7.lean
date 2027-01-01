import Pos.LeftLimit17
/-! The entropy identity (CONTINUATION-SHORT 2): the entropy density is a multiple of `f - 1`, up to a logarithmic
derivative and two averages of translation differences. -/
open MeasureTheory Set Filter Topology Real Bio.smoluchowski_self_similar_uniqueness
namespace Smol1
noncomputable section

/-! ### weights -/
lemma Lk_log {q : ℝ × ℝ} (h : 0 < q.2 ∧ q.2 ≤ q.1 ∧ q.1 + q.2 < 1) {u : ℝ} (hu : u ∈ Ioo (0:ℝ) (1/2)) :
    |Lk q u * log (1 - u)| ≤ 16 * u ^ (-q.1) := by
  have k := Lk_facts h hu.1 hu.2
  have l := (qb h.1 (by linarith only [h.1, h.2.1, h.2.2]) hu.1 hu.2.le).2.2.2
  rw [abs_mul, abs_of_pos k.1, ← rpow_drop hu.1]
  refine (mul_le_mul k.2.2.2.1 l (abs_nonneg _) (by have := hu.1; positivity)).trans_eq (by ring)

lemma head_int {i : ℝ} (i1 : i < 1) (c : ℝ) : IntegrableOn (fun u : ℝ => c * u ^ (-i)) (Ioo 0 (1/2)) :=
  ((intervalIntegral.integrableOn_Ioo_rpow_iff (by norm_num)).2 (by linarith)).const_mul _

/-- the differentiated kernel of the constant solution integrates the logarithm -/
lemma RTk_log {q : ℝ × ℝ} (h : 0 < q.2 ∧ q.2 ≤ q.1 ∧ q.1 + q.2 < 1) :
    IntegrableOn (fun u => RTk q (fun _ => 1) u * log u) (Ioi 0) := by
  obtain ⟨b0, ba, hl⟩ := h
  have a1 : q.1 < 1 := by linarith
  have m : Measurable (fun u => RTk q (fun _ => 1) u * log u) := (RTk_meas q measurable_const).mul measurable_log
  rw [← Ioc_union_Ioi_eq_Ioi zero_le_one]
  refine IntegrableOn.union ?_ ?_
  · set e := (1 - q.1) / 2 with he
    have e0 : 0 < e := by rw [he]; linarith
    refine Integrable.mono' (g := fun u => 16 / e * u ^ (-q.1 - e)) (((intervalIntegral.integrableOn_Ioo_rpow_iff
      one_pos).2 (by rw [he]; linarith)).congr_set_ae Ioo_ae_eq_Ioc.symm |>.const_mul _) m.aestronglyMeasurable
      (ae_restrict_of_forall_mem measurableSet_Ioc fun u hu => ?_)
    have u0 := hu.1
    have P := rpow_pos_of_pos u0 (-q.1)
    have K : |RTk q (fun _ => 1) u| ≤ 16 * u ^ (-q.1) := by
      rcases lt_or_ge u (1/2) with c | c
      · simpa only [RTk, indicator_of_mem (show u ∈ Ioo (0:ℝ) (1/2) from ⟨u0, c⟩), mul_one] using
          (Lk_facts ⟨b0, ba, hl⟩ u0 c).2.2.2.2.2
      · simp only [RTk, indicator_of_notMem (show u ∉ Ioo (0:ℝ) (1/2) from fun h => not_lt.2 c h.2), mul_one, sub_zero]
        have h2 := rpow_le_rpow_of_exponent_ge u0 hu.2 (show -1 - q.1 ≤ -1 - q.2 by linarith)
        have P' := rpow_pos_of_pos u0 (-1 - q.1)
        have := mul_le_mul_of_nonneg_left c P'.le
        rw [rpow_drop u0] at this
        rw [Lka, abs_of_pos (by positivity)]
        linarith
    have L := (abs_log_mul_self_rpow_lt u e u0 hu.2 e0).le
    have s : u ^ (-q.1) = u ^ (-q.1 - e) * u ^ e := by rw [← rpow_add u0]; ring_nf
    have R := rpow_pos_of_pos u0 (-q.1 - e)
    rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]
    refine (mul_le_mul_of_nonneg_right K (abs_nonneg _)).trans ?_
    rw [abs_mul, abs_of_pos (rpow_pos_of_pos u0 e)] at L
    rw [s]
    calc _ = 16 * u ^ (-q.1 - e) * (|log u| * u ^ e) := by ring
      _ ≤ 16 * u ^ (-q.1 - e) * (1 / e) := mul_le_mul_of_nonneg_left L (by positivity)
      _ = _ := by ring
  · have c0 : 0 < q.2 / 2 := by positivity
    refine ((integrableOn_Ioi_rpow_of_lt (show -1 - q.2 / 2 < -1 by linarith) one_pos).const_mul (4 / q.2)).mono'
      m.aestronglyMeasurable (ae_restrict_of_forall_mem measurableSet_Ioi fun u hu => ?_)
    have u1 : 1 < u := hu
    have u0 : 0 < u := by linarith
    have L := log_le_rpow_div u0.le c0
    have h2 := rpow_le_rpow_of_exponent_le u1.le (show -1 - q.1 ≤ -1 - q.2 by linarith)
    have P := rpow_pos_of_pos u0 (-1 - q.2)
    have P' := rpow_pos_of_pos u0 (-1 - q.1)
    have s : u ^ (-1 - q.2 / 2) = u ^ (-1 - q.2) * u ^ (q.2 / 2) := by rw [← rpow_add u0]; ring_nf
    simp only [RTk, indicator_of_notMem (show u ∉ Ioo (0:ℝ) (1/2) from fun h => by linarith [h.2]), mul_one, sub_zero, Lka]
    rw [Real.norm_of_nonneg (mul_nonneg (by positivity) (log_nonneg u1.le)), s]
    refine (mul_le_mul (show _ ≤ 2 * u ^ (-1 - q.2) by linarith) L (log_nonneg u1.le) (by positivity)).trans_eq ?_
    field_simp; ring

lemma LN_tr (q : ℝ × ℝ) {u : ℝ} (u0 : 0 < u) (u1 : u < 1) : ((1 - u) ^ 2)⁻¹ * LN q (u / (1 - u)) = Lk q u := by
  have r0 : 0 < 1 - u := by linarith
  have e : 1 + u / (1 - u) = (1 - u)⁻¹ := by field_simp; ring
  have T : ∀ i j, i + j = q.1 + q.2 → ((1 - u) ^ (q.1 + q.2))⁻¹ * ((1 - u) ^ (-1 - i))⁻¹ = (1 - u) ^ 2 * (1 - u) ^ (-1 - j) :=
    fun i j ij => by
      rw [← rpow_neg r0.le, ← rpow_neg r0.le, ← rpow_natCast, ← rpow_add r0, ← rpow_add r0, ← ij]
      congr 1; push_cast; ring
  rw [inv_mul_eq_iff_eq_mul₀ (by positivity), LN, Lk, e, inv_rpow r0.le, div_rpow u0.le r0.le, div_rpow u0.le r0.le]
  linear_combination u ^ (-1 - q.1) * T q.1 q.2 rfl + u ^ (-1 - q.2) * T q.2 q.1 (add_comm _ _)

lemma LN_le {q : ℝ × ℝ} (h : 0 < q.2 ∧ q.2 ≤ q.1 ∧ q.1 + q.2 < 1) {w : ℝ} (w0 : 0 < w) (w1 : w ≤ 1) :
    LN q w ≤ 4 * w ^ (-1 - q.1) := by
  have P := rpow_pos_of_pos w0 (-1 - q.1)
  have P2 := rpow_pos_of_pos w0 (-1 - q.2)
  have P3 := rpow_le_rpow_of_exponent_ge w0 w1 (show -1 - q.1 ≤ -1 - q.2 by linarith only [h.2.1])
  have p1 : (1 + w) ^ (q.1 + q.2) ≤ 2 := by
    have := rpow_le_rpow_of_exponent_le (show 1 ≤ 1 + w by linarith) h.2.2.le
    rw [rpow_one] at this; linarith
  exact (mul_le_mul p1 (show _ ≤ 2 * w ^ (-1 - q.1) by linarith) (by positivity) zero_le_two).trans_eq (by ring)

/-- a density on `(0,1)` is unchanged when `(0,1)` is halved and the halves are mapped back by `u/(1-u)` -/
lemma halves {h : ℝ → ℝ} {M a : ℝ} (a0 : 0 < a) (a1 : a < 1) (ch : ContinuousOn h (Ioi 0))
    (bh : ∀ w, 0 < w → w ≤ 1 → |h w| ≤ M * w ^ (-1 - a))
    (i : IntegrableOn (fun u => h u + h (1 - u) - ((1 - u) ^ 2)⁻¹ * h (u / (1 - u))) (Ioo 0 (1/2))) :
    ∫ u in Ioo (0:ℝ) (1/2), (h u + h (1 - u) - ((1 - u) ^ 2)⁻¹ * h (u / (1 - u))) = 0 := by
  have M0 : 0 ≤ M := by simpa using (abs_nonneg _).trans (bh 1 one_pos le_rfl)
  have half : (0:ℝ) < 1/2 := by norm_num
  have ii : ∀ x y : ℝ, 0 < x → 0 < y → IntervalIntegrable h volume x y := fun x y x0 y0 =>
    (ch.mono fun t ht => (lt_min x0 y0).trans_le ht.1).intervalIntegrable
  set H : ℝ → ℝ := fun x => ∫ t in (1/2)..x, h t with hH
  have dH : ∀ x, 0 < x → HasDerivAt H (h x) x := fun x x0 =>
    intervalIntegral.integral_hasDerivAt_right (ii _ _ half x0) (ch.stronglyMeasurableAtFilter isOpen_Ioi _ x0)
      (ch.continuousAt (Ioi_mem_nhds x0))
  have dr : ∀ u : ℝ, HasDerivAt (fun u : ℝ => 1 - u) (-1) u := fun u => by simpa using (hasDerivAt_id' u).const_sub 1
  have D : ∀ u, 0 < u → u < 1 → HasDerivAt (fun u => H u - H (1 - u) - H (u / (1 - u)))
      (h u + h (1 - u) - ((1 - u) ^ 2)⁻¹ * h (u / (1 - u))) u := fun u u0 u1 => by
    have r0 : 0 < 1 - u := by linarith
    have d3 := (dH _ (div_pos u0 r0)).comp u ((hasDerivAt_id' u).div (dr u) r0.ne')
    refine (((dH u u0).sub ((dH _ r0).comp u (dr u))).sub d3).congr_deriv ?_
    field_simp; ring
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le half.le,
    intervalIntegral.integral_eq_sub_of_hasDerivAt_of_tendsto half (fun u hu => D u hu.1 (by linarith [hu.2]))
      ((intervalIntegrable_iff_integrableOn_Ioo_of_le half.le).2 i) (fa := 0 - H 1) (fb := 0 - H 1) ?_ ?_, sub_self]
  · have near : Tendsto (fun u => H u - H (u / (1 - u))) (𝓝[>] 0) (𝓝 0) := by
      have p : Tendsto (fun u : ℝ => 2 * M * u ^ (1 - a)) (𝓝[>] 0) (𝓝 0) := by
        have c : Continuous fun u : ℝ => 2 * M * u ^ (1 - a) :=
          continuous_const.mul (continuous_id.rpow_const fun _ => Or.inr (by linarith))
        have this : Tendsto (fun u : ℝ => 2 * M * u ^ (1 - a)) (𝓝 0) (𝓝 (2 * M * (0:ℝ) ^ (1 - a))) := c.tendsto 0
        rw [zero_rpow (sub_pos.2 a1).ne', mul_zero] at this
        exact this.mono_left nhdsWithin_le_nhds
      refine squeeze_zero_norm' ?_ p
      filter_upwards [Ioo_mem_nhdsGT half] with u hu
      obtain ⟨u0, u1⟩ := hu
      have r0 : 0 < 1 - u := by linarith
      have le : u ≤ u / (1 - u) := by rw [le_div_iff₀ r0]; nlinarith only [u0]
      have w1 : u / (1 - u) ≤ 1 := (div_le_one r0).2 (by linarith)
      have len : u / (1 - u) - u ≤ 2 * u ^ 2 := by
        have e : u / (1 - u) - u = u ^ 2 / (1 - u) := by field_simp; ring
        rw [e, div_le_iff₀ r0]; nlinarith only [u1, sq_nonneg u]
      have B := intervalIntegral.norm_integral_le_of_norm_le_const (a := u) (b := u / (1 - u)) (f := h)
        (C := M * u ^ (-1 - a)) fun w hw => by
          rw [uIoc_of_le le] at hw
          have w0 := u0.trans hw.1
          refine (bh w w0 (hw.2.trans w1)).trans (mul_le_mul_of_nonneg_left
            (rpow_le_rpow_of_nonpos u0 hw.1.le (by linarith)) M0)
      have e : H u - H (u / (1 - u)) = -∫ w in u..(u / (1 - u)), h w := by
        simp only [hH]
        rw [← intervalIntegral.integral_add_adjacent_intervals (ii _ u half u0) (ii u _ u0 (div_pos u0 r0))]; ring
      rw [abs_of_nonneg (sub_nonneg.2 le)] at B
      rw [e, norm_neg]
      refine B.trans ((mul_le_mul_of_nonneg_left len (by positivity)).trans_eq ?_)
      have : u ^ (1 - a) = u ^ (-1 - a) * u ^ 2 := by rw [← rpow_natCast, ← rpow_add u0]; push_cast; ring_nf
      rw [this]; ring
    have far : Tendsto (fun u => H (1 - u)) (𝓝[>] 0) (𝓝 (H 1)) := by
      have c : ContinuousAt (fun u => H (1 - u)) 0 := by
        have := (dH 1 one_pos).continuousAt
        exact ContinuousAt.comp (g := H) (by rwa [sub_zero]) (by fun_prop)
      simpa using c.tendsto.mono_left nhdsWithin_le_nhds
    exact (near.sub far).congr fun u => by ring
  · have c := (D (1/2) half (by norm_num)).continuousAt.tendsto
    have e : H (1/2) - H (1 - 1/2) - H (1/2 / (1 - 1/2)) = 0 - H 1 := by norm_num
    rw [e] at c
    exact c.mono_left nhdsWithin_le_nhds

/-! ### the entropy of a pair of translates -/
/-- `f v * e (f (v + log w) / f v) - f v` -/
def gE (f : ℝ → ℝ) (w v : ℝ) : ℝ := f (v + log w) * (log (f (v + log w)) - log (f v)) - f (v + log w)

lemma log_lip {δ x y : ℝ} (δ0 : 0 < δ) (hx : δ ≤ x) (hy : δ ≤ y) : |log x - log y| ≤ |x - y| / δ := by
  have key : ∀ x y : ℝ, δ ≤ x → δ ≤ y → log x - log y ≤ |x - y| / δ := fun x y hx hy => by
    have x0 := δ0.trans_le hx
    have y0 := δ0.trans_le hy
    have h := log_le_sub_one_of_pos (div_pos x0 y0)
    rw [log_div x0.ne' y0.ne', ← div_self y0.ne', ← sub_div] at h
    exact h.trans ((div_le_div_of_nonneg_right (le_abs_self _) y0.le).trans (div_le_div_of_nonneg_left (abs_nonneg _) δ0 hy))
  exact abs_le.2 ⟨by linarith only [key y x hy hx, abs_sub_comm x y ▸ key y x hy hx], key x y hx hy⟩

lemma gE_lip {C : NNReal} {δ : ℝ} (δ0 : 0 < δ) {f : ℝ → ℝ} (lf : LipschitzWith C f) (bf : ∀ v, δ ≤ f v ∧ f v ≤ C)
    (w x t : ℝ) : |gE f w (x + t) - gE f w x| ≤ C * (log C - log δ + 2 * C / δ + 1) * |t| ∧
      |gE f w x| ≤ C * (log C - log δ + 2 * C / δ + 1) := by
  have C0 : (0:ℝ) ≤ C := C.2
  have l : ∀ y, |f (y + t) - f y| ≤ C * |t| := fun y => by
    have := lf.dist_le_mul (y + t) y
    rwa [Real.dist_eq, Real.dist_eq, add_sub_cancel_left] at this
  have ll : ∀ y, |log (f (y + t)) - log (f y)| ≤ C * |t| / δ := fun y =>
    (log_lip δ0 (bf _).1 (bf _).1).trans (div_le_div_of_nonneg_right (l y) δ0.le)
  have o : ∀ y z, |log (f y) - log (f z)| ≤ log C - log δ := fun y z => log_osc δ0 (bf _).1 (bf _).2 (bf _).1 (bf _).2
  have a : ∀ y, |f y| ≤ C := fun y => by rw [abs_of_pos (δ0.trans_le (bf y).1)]; exact (bf y).2
  have L0 := (abs_nonneg _).trans (o x x)
  have q0 : 0 ≤ 2 * C / δ := by positivity
  constructor
  · have e : gE f w (x + t) - gE f w x = (f (x + log w + t) - f (x + log w)) * (log (f (x + log w + t)) - log (f (x + t)))
        + f (x + log w) * ((log (f (x + log w + t)) - log (f (x + log w))) - (log (f (x + t)) - log (f x)))
        - (f (x + log w + t) - f (x + log w)) := by
      unfold gE; rw [add_right_comm x t]; ring
    have h1 := mul_le_mul (l (x + log w)) (o (x + log w + t) (x + t)) (abs_nonneg _) (by positivity)
    have h2 := mul_le_mul (a (x + log w)) ((abs_sub _ _).trans (add_le_add (ll (x + log w)) (ll x))) (abs_nonneg _) C0
    rw [← abs_mul] at h1 h2
    rw [e]
    refine (abs_sub _ _).trans ((add_le_add ((abs_add_le _ _).trans (add_le_add h1 h2)) (l (x + log w))).trans_eq ?_)
    field_simp; ring
  · have h1 := mul_le_mul (a (x + log w)) (o (x + log w) x) (abs_nonneg _) C0
    rw [← abs_mul] at h1
    refine (abs_sub _ _).trans ((add_le_add h1 (a (x + log w))).trans ?_)
    nlinarith only [mul_nonneg C0 q0]

lemma gE_lim {f : ℝ → ℝ} {F : Filter ℝ} (w : ℝ) (tr : Tendsto (fun v => v + log w) F F) (t : Tendsto f F (𝓝 1)) :
    Tendsto (gE f w) F (𝓝 (-1)) := by
  have a := t.comp tr
  have := (a.mul ((a.log one_ne_zero).sub (t.log one_ne_zero))).sub a
  unfold gE
  simpa using this

/-- the integrand of `E(f)(v)` -/
def Lig (q : ℝ × ℝ) (f : ℝ → ℝ) (v u : ℝ) : ℝ :=
  Lk q u * f v * Lbrk q u (f (v + log u) / f v) (f (v + log (1 - u)) / f v)

/-- an integrable majorant of the entropy integrand -/
lemma Lig_abs {q : ℝ × ℝ} (h : 0 < q.2 ∧ q.2 ≤ q.1 ∧ q.1 + q.2 < 1) (C : NNReal) {δ : ℝ} (δ0 : 0 < δ) :
    ∃ A : ℝ, ∀ f : ℝ → ℝ, LipschitzWith C f → (∀ v, δ ≤ f v ∧ f v ≤ C) →
      ∀ v, ∀ u ∈ Ioo (0:ℝ) (1/2), ‖Lig q f v u‖ ≤ A * u ^ (-q.1) := by
  set W : ℝ := C / δ with hW
  set Z : ℝ := 2 * C / δ with hZ
  refine ⟨C * (16 * (W + 1) ^ 2 + 8 * W * (Z ^ 2 * W) + 8 * Z ^ 2), fun f lf bf v u hu => ?_⟩
  obtain ⟨u0, u1⟩ := hu
  have r0 : 0 < 1 - u := by linarith
  have fp : ∀ x, 0 < f x := fun x => δ0.trans_le (bf x).1
  have C0 : (0:ℝ) ≤ C := C.2
  have W0 : 0 ≤ W := by positivity
  have ratio : ∀ a b : ℝ, f a / f b ≤ W := fun a b => div_le_div₀ C0 (bf a).2 δ0 (bf b).1
  have zu : |f (v + log (1 - u)) / f v - 1| ≤ Z * u := by
    have l := lf.dist_le_mul (v + log (1 - u)) v
    rw [Real.dist_eq, Real.dist_eq, add_sub_cancel_left] at l
    have lg := (qb h.1 (by linarith only [h.1, h.2.1, h.2.2]) u0 u1.le).2.2.2
    rw [show f (v + log (1 - u)) / f v - 1 = (f (v + log (1 - u)) - f v) / f v by rw [sub_div, div_self (fp v).ne'],
      abs_div, abs_of_pos (fp v)]
    exact (div_le_div₀ (by positivity) (l.trans (mul_le_mul_of_nonneg_left lg C0)) δ0 (bf v).1).trans_eq (show (C:ℝ) * (2 * u) / δ = Z * u by rw [hZ]; ring)
  have yW := ratio (v + log u) v
  have zW : (f (v + log (1 - u)) / f v)⁻¹ ≤ W := by rw [inv_div]; exact ratio _ _
  have y0 : 0 < f (v + log u) / f v := div_pos (fp _) (fp _)
  have z0 : 0 < f (v + log (1 - u)) / f v := div_pos (fp _) (fp _)
  unfold Lig
  generalize f (v + log u) / f v = y at yW y0 ⊢
  generalize f (v + log (1 - u)) / f v = z at zu zW z0 ⊢
  have z2 : (z - 1) ^ 2 ≤ Z ^ 2 * u ^ 2 := by
    rw [← mul_pow, ← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) zu 2
  obtain ⟨k0, kN, kN', k8, kq, -⟩ := Lk_facts h u0 u1
  have Ey := Le_nn y0
  have Dz := Ld_nn z0
  have E1 : Le y ≤ (W + 1) ^ 2 := (Le_le y0).trans (sq_le_sq' (by linarith) (by linarith))
  have D1 : Ld z ≤ Z ^ 2 * W * u ^ 2 := by
    refine (Ld_le z0).trans ((mul_le_mul z2 zW (inv_nonneg.2 z0.le) (by positivity)).trans_eq (by ring))
  have P := rpow_pos_of_pos u0 (-q.1)
  have k2 : Lk q u * u ^ 2 ≤ 8 * u ^ (-q.1) := by
    have := mul_le_mul_of_nonneg_right k8 (sq_nonneg u)
    refine this.trans ?_
    rw [← rpow_drop u0]
    have := mul_nonneg (rpow_nonneg u0.le (-1 - q.1)) (mul_nonneg u0.le (show 0 ≤ 1 - u by linarith))
    linarith only [this]
  have kq' : Lk q u * (1 - Lq q u) = Lk q u - LN q u := by
    unfold Lq; rw [mul_sub, mul_one, mul_div_cancel₀ _ k0.ne']
  have T1 : Lk q u * ((1 - Lq q u) * Le y) ≤ 16 * u ^ (-q.1) * (W + 1) ^ 2 := by
    rw [← mul_assoc, kq']
    exact mul_le_mul kN' E1 Ey (by positivity)
  have T1' : 0 ≤ Lk q u * ((1 - Lq q u) * Le y) := by rw [← mul_assoc, kq']; exact mul_nonneg kN.le Ey
  have T2 : Lk q u * (y * Ld z) ≤ 8 * u ^ (-q.1) * (W * (Z ^ 2 * W)) := by
    have h1 := mul_le_mul_of_nonneg_left (mul_le_mul yW D1 Dz W0) k0.le
    have h2 := mul_le_mul_of_nonneg_right k2 (show 0 ≤ W * (Z ^ 2 * W) by positivity)
    linarith only [h1, h2]
  have T2' : 0 ≤ Lk q u * (y * Ld z) := by positivity
  have q1 : 0 ≤ Lq q (1 - u) := Lq_nn r0.le (by linarith)
  have T3' : 0 ≤ Lk q u * (Lq q (1 - u) * Le z) := mul_nonneg k0.le (mul_nonneg q1 (Le_nn z0))
  have T3 : Lk q u * (Lq q (1 - u) * Le z) ≤ 8 * u ^ (-q.1) * Z ^ 2 := by
    have h1 := mul_le_mul kq ((Le_le z0).trans z2) (Le_nn z0) k0.le
    have h2 := mul_le_mul_of_nonneg_right k2 (sq_nonneg Z)
    linarith only [h1, h2]
  have br : |Lk q u * Lbrk q u y z| ≤ u ^ (-q.1) * (16 * (W + 1) ^ 2 + 8 * W * (Z ^ 2 * W) + 8 * Z ^ 2) := by
    unfold Lbrk
    rw [mul_sub, mul_add]
    exact abs_le.2 ⟨by linarith only [T1, T1', T2, T2', T3], by linarith only [T1, T2, T3', T3]⟩
  rw [show Lk q u * f v * Lbrk q u y z = f v * (Lk q u * Lbrk q u y z) by ring, norm_mul, Real.norm_of_nonneg (fp v).le]
  exact (mul_le_mul (bf v).2 br (abs_nonneg _) C0).trans_eq (by ring)

lemma Lig_meas (q : ℝ × ℝ) {f : ℝ → ℝ} (mf : Measurable f) : Measurable (fun p : ℝ × ℝ => Lig q f p.1 p.2) := by
  unfold Lig Lbrk Le Ld Lq LN Lk
  fun_prop

/-- the two families of translation differences -/
def Sw (q : ℝ × ℝ) (f : ℝ → ℝ) (v : ℝ) : ℝ :=
  (∫ u in Ioi 0, RTk q (fun _ => 1) u * (f (v + log u) - f v))
    + ∫ u in Ioo 0 (1/2), Lk q u * (gE f (u / (1 - u)) (v + log (1 - u)) - gE f (u / (1 - u)) v)

lemma LSol.Sw_good {q : ℝ × ℝ} {f : ℝ → ℝ} {δ : ℝ} {C : NNReal} (s : LSol q f δ C) :
    Continuous (Sw q f) ∧ GoodL f (fun N => ∫ v in (-N)..N, Sw q f v) := by
  have mf := s.cont.measurable
  obtain ⟨c1, g1⟩ := GoodL.swap (f := f) measurableSet_Ioi (L := fun _ => 1) (g := fun _ => f) (M := C)
    (RTk_meas q measurable_const) measurable_log (mf.comp measurable_snd) (fun _ _ x t => by
      simpa [Real.dist_eq] using s.lf.dist_le_mul (x + t) x) (fun _ _ => s.abs) (RTk_log s.h) (fun a b _ _ => ⟨a, b⟩)
  obtain ⟨c2, g2⟩ := GoodL.swap (f := f) measurableSet_Ioo (L := fun _ => -1) (g := fun u => gE f (u / (1 - u)))
    (w := Lk q) (l := fun u => log (1 - u)) (by unfold Lk; fun_prop) (by fun_prop) (by unfold gE; fun_prop)
    (fun u _ x t => (gE_lip s.d0 s.lf s.b _ x t).1) (fun u _ x => (gE_lip s.d0 s.lf s.b _ x 0).2)
    ((head_int (by linarith only [s.h.1, s.h.2.2]) 16).mono' (by unfold Lk; fun_prop : Measurable _).aestronglyMeasurable
      (ae_restrict_of_forall_mem measurableSet_Ioo fun u hu => Lk_log s.h hu))
    (fun a b u _ => ⟨gE_lim _ (tendsto_atTop_add_const_right _ _ tendsto_id) a,
      gE_lim _ (tendsto_atBot_add_const_right _ _ tendsto_id) b⟩)
  refine ⟨c1.add c2, ?_⟩
  convert g1.add g2 using 2 with N
  exact intervalIntegral.integral_add (c1.intervalIntegrable _ _) (c2.intervalIntegrable _ _)

/-- the pointwise entropy identity -/
lemma LSol.entropy {q : ℝ × ℝ} {f : ℝ → ℝ} {δ : ℝ} {C : NNReal} (s : LSol q f δ C) (v : ℝ) :
    LEn q f v = Sw q f v + (1 - (q.1 + q.2)) / Lc q * (f v - 1)
      - (Lc q * RT q (fun x => f (v + x)) - (1 - (q.1 + q.2)) * f v) / f v / Lc q := by
  obtain ⟨A, hA⟩ := Lig_abs s.h C s.d0
  have a1 : q.1 < 1 := by linarith only [s.h.1, s.h.2.2]
  have mf := s.cont.measurable
  have c0 := (Lc_pos s.h).ne'
  have F0 := (s.pos v).ne'
  -- the constant solution
  have one : RT q (fun _ => 1) = (1 - (q.1 + q.2)) / Lc q := by
    have := ((s.one.deriv).2 0).unique (hasDerivAt_const 0 1)
    rw [eq_div_iff c0]; linarith only [this]
  have i0 : IntegrableOn (RTk q fun _ => 1) (Ioi 0) := RTk_int s.h s.one.lf s.one.abs
  have iT := RTk_int s.h (lip_add s.lf v) (fun _ => s.abs _)
  have i1 : IntegrableOn (fun u => RTk q (fun _ => 1) u * (f (v + log u) - f v)) (Ioi 0) :=
    i0.mul_bdd (c := 2 * C) (Measurable.aestronglyMeasurable (by fun_prop)) (ae_of_all _ fun u =>
      (abs_sub _ _).trans (by linarith only [s.abs (v + log u), s.abs v]))
  have iE : IntegrableOn (Lig q f v) (Ioo 0 (1/2)) := (head_int a1 A).mono'
    ((Lig_meas q mf).comp measurable_prodMk_left).aestronglyMeasurable
    (ae_restrict_of_forall_mem measurableSet_Ioo (hA f s.lf s.b v))
  set D : ℝ → ℝ := fun u => Lk q u * (gE f (u / (1 - u)) (v + log (1 - u)) - gE f (u / (1 - u)) v) with hD
  have iD : IntegrableOn D (Ioo 0 (1/2)) := by
    refine ((head_int a1 16).const_mul (C * (log C - log δ + 2 * C / δ + 1))).mono'
      (by simp only [hD, Lk, gE]; fun_prop : Measurable D).aestronglyMeasurable
      (ae_restrict_of_forall_mem measurableSet_Ioo fun u hu => ?_)
    have h1 := (gE_lip s.d0 s.lf s.b (u / (1 - u)) v (log (1 - u))).1
    have h2 := mul_le_mul_of_nonneg_left (Lk_log s.h hu) ((abs_nonneg _).trans (gE_lip s.d0 s.lf s.b 1 v 0).2)
    have k := (Lk_facts s.h hu.1 hu.2).1
    rw [abs_mul, abs_of_pos k] at h2
    rw [hD, norm_mul, Real.norm_of_nonneg k.le]
    refine (mul_le_mul_of_nonneg_left h1 k.le).trans ((le_of_eq (by ring)).trans h2)
  -- the part that vanishes above `1/2`
  set R : ℝ → ℝ := fun u => RTk q (fun _ => 1) u * (f (v + log u) - f v) + (f v - 1) * RTk q (fun _ => 1) u
    - ((f v)⁻¹ * RTk q (fun x => f (v + x)) u - RTk q (fun _ => 1) u) with hR
  have i2 : IntegrableOn (fun u => RTk q (fun _ => 1) u * (f (v + log u) - f v) + (f v - 1) * RTk q (fun _ => 1) u) (Ioi 0) :=
    i1.add (i0.const_mul (f v - 1))
  have i3 : IntegrableOn (fun u => (f v)⁻¹ * RTk q (fun x => f (v + x)) u - RTk q (fun _ => 1) u) (Ioi 0) :=
    (iT.const_mul (f v)⁻¹).sub i0
  have iR : IntegrableOn R (Ioi 0) := i2.sub i3
  have vR : ∫ u in Ioi 0, R u = (∫ u in Ioi 0, RTk q (fun _ => 1) u * (f (v + log u) - f v))
      + (f v - 1) * RT q (fun _ => 1) - ((f v)⁻¹ * RT q (fun x => f (v + x)) - RT q (fun _ => 1)) := by
    simp only [hR, RT]
    rw [integral_sub i2 i3, integral_add i1 (i0.const_mul _), integral_sub (iT.const_mul _) i0, integral_const_mul,
      integral_const_mul]
  have cut : ∫ u in Ioi 0, R u = ∫ u in Ioo 0 (1/2), R u :=
    setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioi Ioo_subset_Ioi_self fun u hu => by
      simp only [hR, RTk, indicator_of_notMem hu.2, add_zero]; field_simp; ring
  -- the halves
  set h : ℝ → ℝ := fun w => LN q w * (gE f w v + f v) with hh
  have pt : ∀ u ∈ Ioo (0:ℝ) (1/2), h u + h (1 - u) - ((1 - u) ^ 2)⁻¹ * h (u / (1 - u)) = D u + R u - Lig q f v u := by
    intro u hu
    have u1 : u < 1 := by linarith only [hu.2]
    have r0 : 0 < 1 - u := by linarith only [u1]
    have k0 := (Lk_facts s.h hu.1 hu.2).1.ne'
    have k0' : Lk q (1 - u) = Lk q u := by unfold Lk; rw [sub_sub_cancel]; ring
    have q1 : Lk q u * Lq q u = LN q u := mul_div_cancel₀ _ k0
    have q2 : Lk q u * Lq q (1 - u) = LN q (1 - u) := by rw [Lq, k0']; exact mul_div_cancel₀ _ k0
    have tr := LN_tr q hu.1 u1
    have e : v + log (1 - u) + log (u / (1 - u)) = v + log u := by rw [log_div hu.1.ne' r0.ne']; ring
    simp only [hh, hD, hR, Lig, Lbrk, Le, Ld, RTk, indicator_of_mem hu, gE, e, mul_one, add_zero]
    rw [← mul_assoc, tr, log_div (s.pos _).ne' F0, log_div (s.pos _).ne' F0, ← q1, ← q2]
    field_simp; ring
  have ch : ContinuousOn h (Ioi 0) := fun w (w0 : 0 < w) => ContinuousAt.continuousWithinAt (by
    have r : ∀ {g : ℝ → ℝ} (c : ℝ), ContinuousAt g w → g w ≠ 0 → ContinuousAt (fun x => g x ^ c) w :=
      fun c h n => h.rpow_const (Or.inl n)
    have B : ContinuousAt (fun w => f (v + log w)) w :=
      ContinuousAt.comp (g := f) s.cont.continuousAt (continuousAt_const.add (continuousAt_log w0.ne'))
    exact ((r _ (by fun_prop) (by positivity)).mul ((r _ continuousAt_id w0.ne').add (r _ continuousAt_id w0.ne'))).mul
      (((B.mul ((B.log (s.pos _).ne').sub continuousAt_const)).sub B).add continuousAt_const))
  set M := C * (log C - log δ + 2 * C / δ + 1) with hM
  have bh : ∀ w, 0 < w → w ≤ 1 → |h w| ≤ 4 * (M + C) * w ^ (-1 - q.1) := fun w w0 w1 => by
    have P := rpow_pos_of_pos w0 (-1 - q.1)
    have n0 : 0 ≤ LN q w := by unfold LN; positivity
    have n1 := LN_le s.h w0 w1
    rw [hh, abs_mul, abs_of_nonneg n0]
    exact (mul_le_mul n1 ((abs_add_le _ _).trans (add_le_add (gE_lip s.d0 s.lf s.b w v 0).2 (s.abs v))) (abs_nonneg _)
      (by positivity)).trans_eq (by ring)
  have iR' : IntegrableOn R (Ioo 0 (1/2)) := iR.mono_set Ioo_subset_Ioi_self
  have i1 : IntegrableOn (fun u => D u + R u) (Ioo 0 (1/2)) := iD.add iR'
  have i2 : IntegrableOn (fun u => D u + R u - Lig q f v u) (Ioo 0 (1/2)) := i1.sub iE
  have z := halves (s.h.1.trans_le s.h.2.1) a1 ch bh (i2.congr_fun (fun u hu => (pt u hu).symm) measurableSet_Ioo)
  rw [setIntegral_congr_fun measurableSet_Ioo pt, integral_sub i1 iE, integral_add iD iR', ← cut, vR, one] at z
  show ∫ u in Ioo (0:ℝ) (1/2), Lig q f v u = _
  unfold Sw
  rw [← hD]
  field_simp at z ⊢
  linear_combination -z

/-- the integrated identity -/
lemma LSol.left_identity {q : ℝ × ℝ} {f : ℝ → ℝ} {δ : ℝ} {C : NNReal} (s : LSol q f δ C) :
    Continuous (LEn q f) ∧ ∃ G : ℝ → ℝ, GoodL f G ∧ ∀ N, 0 ≤ N → ∫ v in (-N)..N, LEn q f v ≤ G N := by
  obtain ⟨cS, gS⟩ := s.Sw_good
  obtain ⟨cR, dR⟩ := s.deriv
  obtain ⟨G0, g0, h0⟩ := s.excess
  have c0 := Lc_pos s.h
  have cf := s.cont
  have f0 := fun v => (s.pos v).ne'
  set k := (1 - (q.1 + q.2)) / Lc q with hk
  have k0 : 0 ≤ k := div_nonneg (by linarith only [s.h.2.2]) c0.le
  set r : ℝ → ℝ := fun v => (Lc q * RT q (fun x => f (v + x)) - (1 - (q.1 + q.2)) * f v) / f v with hr
  have cr : Continuous r := ((continuous_const.mul cR).sub (continuous_const.mul cf)).div cf f0
  have e : LEn q f = fun v => Sw q f v + k * (f v - 1) - r v / Lc q := funext s.entropy
  have gl : GoodL f (fun N => log (f N) - log (f (-N))) := by
    refine ⟨⟨_, fun N _ => log_osc s.d0 (s.b _).1 (s.b _).2 (s.b _).1 (s.b _).2⟩, fun t1 t2 => ?_⟩
    simpa using (t1.log one_ne_zero).sub ((t2.comp tendsto_neg_atTop_atBot).log one_ne_zero)
  have c1 : Continuous fun v => k * (f v - 1) := by fun_prop
  refine ⟨by rw [e]; exact (cS.add c1).sub (cr.div_const _), _, (gS.add (g0.mul k)).add (gl.mul (-(Lc q)⁻¹)), fun N N0 => ?_⟩
  have l : ∫ v in (-N)..N, r v = log (f N) - log (f (-N)) :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun v _ => (dR v).log (f0 v)) (cr.intervalIntegrable _ _)
  have c2 : Continuous fun v => Sw q f v + k * (f v - 1) := cS.add c1
  have c3 : Continuous fun v => r v / Lc q := cr.div_const _
  simp only [e]
  rw [intervalIntegral.integral_sub (c2.intervalIntegrable _ _) (c3.intervalIntegrable _ _),
    intervalIntegral.integral_add (cS.intervalIntegrable _ _) (c1.intervalIntegrable _ _),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_div, l]
  have := mul_le_mul_of_nonneg_left (h0 N N0) k0
  rw [div_eq_inv_mul]
  linarith only [this]

end
end Smol1
