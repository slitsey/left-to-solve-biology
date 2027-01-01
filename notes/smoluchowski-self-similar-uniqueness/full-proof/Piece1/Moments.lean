import Piece1.Bridge

/-! Moment bounds for a weak profile (UNIQUENESS.md, Lemma 1.1) and the second moment identity. -/
open MeasureTheory Set Filter Topology Real Bio.smoluchowski_self_similar_uniqueness
open scoped ENNReal
namespace Smol1
noncomputable section

/-- the integrand of the right-hand side of the weak form -/
noncomputable def momT (α β : ℝ) (h : ℝ → ℝ≥0∞) (y z : ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal (y * kernel α β y z) * ∫⁻ t in Ioo y (y + z), h t

theorem mom_measT {α β : ℝ} {h : ℝ → ℝ≥0∞} (hh : Measurable h) :
    Measurable (fun p : ℝ × ℝ => momT α β h p.1 p.2) := by
  refine Measurable.mul ?_ (bridge_measH hh)
  unfold kernel
  fun_prop

private lemma mom_nn {α β : ℝ} {ν : Measure ℝ} (P : WP α β ν) (p : ℝ) : ∀ᵐ x ∂ν, 0 ≤ x ^ p :=
  P.pos.mono fun _ hx => Real.rpow_nonneg hx.le _

theorem mom_int_iff {α β : ℝ} {ν : Measure ℝ} (P : WP α β ν) (p : ℝ) :
    HasMom ν p ↔ ∫⁻ x, ENNReal.ofReal (x ^ p) ∂ν ≠ ⊤ :=
  (lintegral_ofReal_ne_top_iff_integrable
    (measurable_id.pow_const p).aestronglyMeasurable (mom_nn P p)).symm

theorem mom_between {α β : ℝ} {ν : Measure ℝ} (P : WP α β ν) {a b p : ℝ}
    (ia : HasMom ν a) (ib : HasMom ν b) (h1 : a ≤ p)
    (h2 : p ≤ b) : HasMom ν p := by
  refine Integrable.mono' (ia.add ib) (measurable_id.pow_const p).aestronglyMeasurable
    (P.pos.mono fun x hx => ?_)
  rw [Real.norm_of_nonneg (Real.rpow_nonneg hx.le _), Pi.add_apply]
  rcases le_total x 1 with h | h
  · exact (Real.rpow_le_rpow_of_exponent_ge hx h h1).trans
      (le_add_of_nonneg_right (Real.rpow_nonneg hx.le b))
  · exact (Real.rpow_le_rpow_of_exponent_le h h2).trans
      (le_add_of_nonneg_left (Real.rpow_nonneg hx.le a))

/-- `∫_a^b t^(p-2)` -/
theorem mom_ftc {a b p : ℝ} (ha : 0 < a) (hab : a ≤ b) (hp : p ≠ 1) :
    (∫⁻ t in Ioo a b, ENNReal.ofReal (t ^ (p - 2))) =
      ENNReal.ofReal ((b ^ (p - 1) - a ^ (p - 1)) / (p - 1)) := by
  have h0 : (0:ℝ) ∉ uIcc a b := by
    rw [uIcc_of_le hab]
    exact fun h => ha.not_ge h.1
  have v : (∫ t in a..b, t ^ (p - 2)) = (b ^ (p - 1) - a ^ (p - 1)) / (p - 1) := by
    rw [integral_rpow (Or.inr ⟨fun h => hp (by linarith), h0⟩), show p - 2 + 1 = p - 1 by ring]
  rw [← v, intervalIntegral.integral_of_le hab, setLIntegral_congr Ioo_ae_eq_Ioc,
    ofReal_integral_eq_lintegral_ofReal]
  · exact (intervalIntegrable_iff_integrableOn_Ioc_of_le hab).mp
      (intervalIntegral.intervalIntegrable_rpow (Or.inr h0))
  · exact (ae_restrict_iff' measurableSet_Ioc).2
      (.of_forall fun t ht => Real.rpow_nonneg (ha.trans ht.1).le _)

theorem mom_prod {ν : Measure ℝ} [SFinite ν] {f g : ℝ → ℝ≥0∞} (mf : Measurable f)
    (mg : Measurable g) : (∫⁻ y, ∫⁻ z, (f y * g z + g y * f z) ∂ν ∂ν) =
      2 * ((∫⁻ x, f x ∂ν) * ∫⁻ x, g x ∂ν) := by
  simp only [lintegral_add_left (mg.const_mul _), lintegral_const_mul _ mg,
    lintegral_const_mul _ mf]
  rw [lintegral_add_left (mf.mul_const _), lintegral_mul_const _ mf, lintegral_mul_const _ mg,
    two_mul, mul_comm (∫⁻ x, g x ∂ν)]

/-- the test function `t^(p-2)` above `ε` -/
private noncomputable def momh (p ε : ℝ) : ℝ → ℝ≥0∞ :=
  (Ioi ε).indicator fun t => ENNReal.ofReal (t ^ (p - 2))

private lemma momh_meas (p ε : ℝ) : Measurable (momh p ε) :=
  ((measurable_id.pow_const _).ennreal_ofReal).indicator measurableSet_Ioi

private lemma momh_int {p ε y z : ℝ} (hy : ε < y) :
    (∫⁻ t in Ioo y (y + z), momh p ε t) = ∫⁻ t in Ioo y (y + z), ENNReal.ofReal (t ^ (p - 2)) :=
  setLIntegral_congr_fun measurableSet_Ioo
    fun _ ht => indicator_of_mem (show _ ∈ Ioi ε from hy.trans ht.1) _

/-- the weak form for the test function `t^(p-2)` above `ε` -/
private lemma mom_weak {α β : ℝ} {ν : Measure ℝ} (P : WP α β ν) {p ε : ℝ} (hε : 0 ≤ ε) :
    (∫⁻ x in Ioi ε, ENNReal.ofReal (x ^ p) ∂ν) = ∫⁻ y, ∫⁻ z, momT α β (momh p ε) y z ∂ν ∂ν := by
  unfold momT
  rw [← P.weak _ (momh_meas p ε), ← lintegral_indicator measurableSet_Ioi]
  refine lintegral_congr fun x => ?_
  unfold momh
  by_cases hx : x ∈ Ioi ε
  · have hx0 : 0 < x := hε.trans_lt hx
    rw [indicator_of_mem hx, indicator_of_mem hx, ← ENNReal.ofReal_mul (sq_nonneg x),
      ← Real.rpow_two, ← Real.rpow_add hx0, show 2 + (p - 2) = p by ring]
  · rw [indicator_of_notMem hx, indicator_of_notMem hx, mul_zero]

/-- For `y ≤ z` one term of the kernel and half of the interval suffice. -/
private lemma mom_low {α β p ε y z : ℝ} (hp : p ≤ 2) (hε : 0 < ε) (hy : ε < y) (h : y ≤ z) :
    ENNReal.ofReal (2 ^ (p - 2) * y ^ (p + β)) * ENNReal.ofReal (z ^ α) ≤ momT α β (momh p ε) y z := by
  have y0 := hε.trans hy
  have z0 := y0.trans_le h
  have I : ENNReal.ofReal ((2 * y) ^ (p - 2)) * ENNReal.ofReal y ≤ ∫⁻ t in Ioo y (y + z), momh p ε t := by
    rw [momh_int hy, show ENNReal.ofReal y = volume (Ioo y (y + y)) by rw [Real.volume_Ioo, add_sub_cancel_left],
      ← setLIntegral_const]
    exact (setLIntegral_mono' measurableSet_Ioo fun t ht => ENNReal.ofReal_le_ofReal
      (Real.rpow_le_rpow_of_nonpos (y0.trans ht.1) (by linarith [ht.2]) (by linarith))).trans
      (lintegral_mono_set (Ioo_subset_Ioo_right (by linarith)))
  refine le_trans (le_of_eq ?_) (mul_le_mul' (ENNReal.ofReal_le_ofReal
    (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (by positivity) : y ^ β * z ^ α ≤ kernel α β y z) y0.le)) I)
  rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
    Real.mul_rpow zero_le_two y0.le, show p + β = p - 2 + β + 1 + 1 by ring, Real.rpow_add_one y0.ne',
    Real.rpow_add_one y0.ne', Real.rpow_add y0]
  congr 1
  ring

private lemma mom_tail_ne_top {α β : ℝ} {ν : Measure ℝ} (P : WP α β ν) {p ε : ℝ} (hp : p ≤ 1)
    (hε : 0 < ε) : (∫⁻ x in Ioi ε, ENNReal.ofReal (x ^ p) ∂ν) ≠ ⊤ := by
  refine ne_top_of_le_ne_top (ENNReal.mul_ne_top (ENNReal.ofReal_ne_top (r := ε ^ (p - 1)))
    (by simpa only [Real.rpow_one] using (mom_int_iff P 1).1 P.i1)) ?_
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine (setLIntegral_mono (by fun_prop) fun x (hx : ε < x) => ?_).trans
    (setLIntegral_le_lintegral _ _)
  have hx0 := hε.trans hx
  rw [← ENNReal.ofReal_mul (Real.rpow_nonneg hε.le _)]
  refine ENNReal.ofReal_le_ofReal (le_of_eq_of_le ?_ (mul_le_mul_of_nonneg_right
    (Real.rpow_le_rpow_of_nonpos hε hx.le (by linarith : p - 1 ≤ 0)) hx0.le))
  rw [Real.rpow_sub_one hx0.ne']
  field_simp

/-- a uniform bound above every small `ε` bounds the integral -/
private lemma mom_of_tails {α β : ℝ} {ν : Measure ℝ} (P : WP α β ν) {f : ℝ → ℝ≥0∞} {C : ℝ≥0∞}
    {δ : ℝ} (hδ : 0 < δ) (H : ∀ ε, 0 < ε → ε < δ → (∫⁻ x in Ioi ε, f x ∂ν) ≤ C) :
    (∫⁻ x, f x ∂ν) ≤ C := by
  have U : (⋃ n : ℕ, Ioi (δ / (n + 2))) = Ioi (0:ℝ) := by
    refine Subset.antisymm (iUnion_subset fun n => Ioi_subset_Ioi (by positivity)) fun x hx => ?_
    obtain ⟨n, hn⟩ := exists_nat_gt (δ / x)
    refine mem_iUnion.2 ⟨n, (div_lt_iff₀ (by positivity : (0:ℝ) < n + 2)).2 ?_⟩
    rw [div_lt_iff₀ hx] at hn
    linarith [show x * (n + 2) = n * x + 2 * x by ring, show (0:ℝ) < x from hx]
  have mono : Monotone (fun n : ℕ => Ioi (δ / (n + 2))) := fun a b hab =>
    Ioi_subset_Ioi (div_le_div_of_nonneg_left hδ.le (by positivity) (by gcongr))
  rw [← Measure.restrict_eq_self_of_ae_mem (s := Ioi (0:ℝ)) P.pos, ← U,
    setLIntegral_iUnion_of_directed f mono.directed_le]
  refine iSup_le fun n => H _ (by positivity) (div_lt_self hδ ?_)
  linarith [(n.cast_nonneg : (0:ℝ) ≤ n)]

/-- small exponents, `β < 0` -/
private lemma mom_small {α β : ℝ} {ν : Measure ℝ} (P : WP α β ν) (h0 : β < 0) {p : ℝ} (hp : p < 1) :
    HasMom ν p := by
  rw [mom_int_iff P]
  obtain ⟨a, a0, ha⟩ : ∃ a, 0 < a ∧ ∫⁻ z in Ioi a, ENNReal.ofReal (z ^ α) ∂ν ≠ 0 := by
    by_contra! h
    have z := mom_of_tails P one_pos (C := 0) (f := fun z => ENNReal.ofReal (z ^ α)) fun ε e _ => (h ε e).le
    rw [nonpos_iff_eq_zero, lintegral_eq_zero_iff (by fun_prop)] at z
    refine P.ne (ae_eq_bot.1 (eventually_false_iff_eq_bot.1 ((z.and P.pos).mono fun x hx => ?_)))
    exact (ENNReal.ofReal_pos.2 (Real.rpow_pos_of_pos hx.2 α)).ne' hx.1
  obtain ⟨i, i0, hi⟩ := ENNReal.lt_iff_exists_nnreal_btwn.1 (pos_iff_ne_zero.2 ha)
  set c := (2:ℝ) ^ (p - 2) * i with hc
  have c0 : 0 < c := mul_pos (by positivity) (by exact_mod_cast i0)
  set η := min a ((c / 2) ^ (-β)⁻¹) with hη
  have η0 : 0 < η := lt_min a0 (by positivity)
  set R := ∫⁻ x in Ici η, ENNReal.ofReal (x ^ p) ∂ν
  have Rt : R ≠ ⊤ := ne_top_of_le_ne_top (mom_tail_ne_top P hp.le (half_pos η0))
    (lintegral_mono_set (Ici_subset_Ioi.mpr (half_lt_self η0)))
  refine ne_top_of_le_ne_top (ENNReal.add_ne_top.mpr ⟨Rt, Rt⟩) (mom_of_tails P η0 fun ε hε hεη => ?_)
  have pt : ∀ s ∈ Ioo ε η, 2 * ENNReal.ofReal (s ^ p) ≤ ∫⁻ w, momT α β (momh p ε) s w ∂ν := fun s hs => by
    have s0 : 0 < s := hε.trans hs.1
    have big : 2 ≤ c * s ^ β := by
      have h := Real.rpow_le_rpow s0.le (hs.2.le.trans (min_le_right _ _)) (by linarith : (0:ℝ) ≤ -β)
      rw [Real.rpow_inv_rpow (by linarith) (by linarith), Real.rpow_neg s0.le,
        inv_le_iff_one_le_mul₀ (Real.rpow_pos_of_pos s0 _)] at h
      linarith
    refine (?_ : _ ≤ ENNReal.ofReal (2 ^ (p - 2) * s ^ (p + β)) * i).trans ((mul_le_mul_right hi.le _).trans ?_)
    · rw [← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul (by positivity), show (2:ℝ≥0∞) = ENNReal.ofReal 2 by simp,
        ← ENNReal.ofReal_mul zero_le_two, Real.rpow_add s0]
      exact ENNReal.ofReal_le_ofReal (by linarith [mul_le_mul_of_nonneg_right big (Real.rpow_nonneg s0.le p)])
    · rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      exact (setLIntegral_mono' measurableSet_Ioi fun w hw => mom_low (by linarith) hε hs.1
        ((hs.2.le.trans (min_le_left _ _)).trans (le_of_lt hw))).trans (setLIntegral_le_lintegral _ _)
  have key := (setLIntegral_mono' (μ := ν) measurableSet_Ioo pt).trans (setLIntegral_le_lintegral _ _)
  have Nt := mom_tail_ne_top P hp.le hε
  rw [← mom_weak P hε.le, lintegral_const_mul' _ _ ENNReal.ofNat_ne_top] at key
  rw [← Ioo_union_Ici_eq_Ioi hεη, lintegral_union measurableSet_Ici
    (Set.disjoint_left.mpr fun x h1 h2 => not_le.mpr h1.2 h2)] at key Nt ⊢
  rw [two_mul, ENNReal.add_le_add_iff_left (ENNReal.add_ne_top.1 Nt).1] at key
  exact add_le_add key le_rfl

/-- the exponent `α`, `β = 0` -/
private lemma mom_alpha_zero {α : ℝ} {ν : Measure ℝ} (ha : α < 1) (P : WP α 0 ν) : HasMom ν α := by
  have := P.sfin
  rw [mom_int_iff P]
  have k0 : ENNReal.ofReal (2 ^ (α - 2)) ≠ 0 := (ENNReal.ofReal_pos.2 (by positivity)).ne'
  refine ne_top_of_le_ne_top (ENNReal.div_ne_top ENNReal.ofNat_ne_top k0 : (2:ℝ≥0∞) / _ ≠ ⊤)
    (mom_of_tails P one_pos fun ε hε _ => ?_)
  set N := ∫⁻ x in Ioi ε, ENNReal.ofReal (x ^ α) ∂ν with hN
  have mT := mom_measT (α := α) (β := 0) (momh_meas α ε)
  have pt : ∀ y ∈ Ioi ε, ∀ z ∈ Ioi ε, ENNReal.ofReal (2 ^ (α - 2)) * ENNReal.ofReal (y ^ α) * ENNReal.ofReal (z ^ α)
      ≤ momT α 0 (momh α ε) y z + momT α 0 (momh α ε) z y := fun y hy z hz => by
    have l := fun u v (hu : ε < u) => mom_low (α := α) (β := 0) (p := α) (z := v) (by linarith) hε hu
    simp only [add_zero, ENNReal.ofReal_mul (Real.rpow_nonneg zero_le_two (α - 2))] at l
    rcases le_total y z with q | q
    · exact (l y z hy q).trans le_self_add
    · rw [mul_right_comm]
      exact (l z y hz q).trans le_add_self
  have low : ENNReal.ofReal (2 ^ (α - 2)) * N * N ≤ N + N := by
    have h := (setLIntegral_mono' (μ := ν) measurableSet_Ioi fun y hy => (setLIntegral_mono' (μ := ν) measurableSet_Ioi (pt y hy)).trans
      (setLIntegral_le_lintegral _ _)).trans (setLIntegral_le_lintegral _ _)
    have e : ∀ y, ∫⁻ z, (momT α 0 (momh α ε) y z + momT α 0 (momh α ε) z y) ∂ν = _ := fun y =>
      lintegral_add_left (show Measurable fun z => momT α 0 (momh α ε) y z from mT.comp measurable_prodMk_left) _
    simp only [e] at h
    rw [lintegral_add_left mT.lintegral_prod_right', lintegral_lintegral_swap (f := fun y z => momT α 0 (momh α ε) z y)
      (mT.comp measurable_swap).aemeasurable, ← mom_weak P hε.le] at h
    simpa (disch := fun_prop) only [lintegral_const_mul, lintegral_mul_const] using h
  rcases eq_or_ne N 0 with q | q
  · rw [q]; exact zero_le
  rw [ENNReal.le_div_iff_mul_le (Or.inl k0) (Or.inl ENNReal.ofReal_ne_top), mul_comm]
  exact (ENNReal.mul_le_mul_iff_left q (mom_tail_ne_top P ha.le hε)).1 (low.trans_eq (two_mul N).symm)

/-- One step towards higher moments, `M_p ≤ C M_{p-1+α+τ} M_{1+β-τ}`, `τ ≥ 0`. -/
private lemma mom_step {α β : ℝ} {ν : Measure ℝ} (P : WP α β ν) (hab : β ≤ α) {p τ : ℝ} (p1 : 1 < p) (p3 : p ≤ 3)
    (τ0 : 0 ≤ τ) (ir : HasMom ν (p - 1 + α + τ)) (ib : HasMom ν (1 + β - τ)) :
    HasMom ν p := by
  have := P.sfin
  rw [mom_int_iff P, ← Measure.restrict_eq_self_of_ae_mem (s := Ioi (0:ℝ)) P.pos, mom_weak P le_rfl]
  set C := 8 / (p - 1) with hC
  have C4 : 4 ≤ C := by rw [hC, le_div_iff₀ (by linarith)]; linarith
  set f : ℝ → ℝ≥0∞ := fun x => ENNReal.ofReal (x ^ (p - 1 + α + τ)) with hf
  set g : ℝ → ℝ≥0∞ := fun x => ENNReal.ofReal (x ^ (1 + β - τ)) with hg
  have bound : ∀ y z : ℝ, 0 < y → 0 < z → momT α β (momh p 0) y z ≤ ENNReal.ofReal C * (f y * g z + g y * f z) := by
    intro y z y0 z0
    have K0 : 0 ≤ y * kernel α β y z := by unfold kernel; positivity
    set I := ((y + z) ^ (p - 1) - y ^ (p - 1)) / (p - 1) with hI
    have H : (∫⁻ t in Ioo y (y + z), momh p 0 t) = ENNReal.ofReal I := by
      rw [momh_int y0, mom_ftc y0 (by linarith) p1.ne']
    have I0 : 0 ≤ I :=
      div_nonneg (sub_nonneg.2 (Real.rpow_le_rpow y0.le (by linarith) (by linarith))) (by linarith)
    have key : ∀ M m : ℝ, 0 < m → m ≤ M → y * z = M * m → kernel α β y z = M ^ α * m ^ β + m ^ α * M ^ β →
        I ≤ C / 2 * z * M ^ (p - 2) → y * kernel α β y z * I ≤ C * (M ^ (p - 1 + α + τ) * m ^ (1 + β - τ)) := by
      intro M m m0 mM e k hI'
      have M0 := m0.trans_le mM
      have order : m ^ α * M ^ β ≤ M ^ α * m ^ β := by
        rw [← sub_add_cancel α β, Real.rpow_add m0, Real.rpow_add M0, mul_right_comm (M ^ (α - β))]
        gcongr
      have shift : M ^ α * m ^ β ≤ M ^ (α + τ) * m ^ (β - τ) := by
        nth_rewrite 1 [← sub_add_cancel β τ]
        rw [Real.rpow_add m0, Real.rpow_add M0, mul_assoc, mul_comm (M ^ τ)]
        gcongr
      refine ((mul_le_mul (mul_le_mul_of_nonneg_left (by linarith :
        kernel α β y z ≤ 2 * (M ^ (α + τ) * m ^ (β - τ))) y0.le) hI' I0 (by positivity))).trans_eq ?_
      rw [show p - 1 + α + τ = 1 + (α + τ) + (p - 2) by ring, Real.rpow_add M0 (1 + (α + τ)),
        Real.rpow_add M0 1, Real.rpow_one, show 1 + β - τ = 1 + (β - τ) by ring, Real.rpow_add m0 1, Real.rpow_one]
      linear_combination (C * M ^ (α + τ) * m ^ (β - τ) * M ^ (p - 2)) * e
    rw [momT, H, ← ENNReal.ofReal_mul K0]
    simp only [hf, hg]
    rw [← ENNReal.ofReal_mul (Real.rpow_nonneg y0.le _), ← ENNReal.ofReal_mul (Real.rpow_nonneg y0.le _),
      ← ENNReal.ofReal_add (by positivity) (by positivity), ← ENNReal.ofReal_mul (by linarith)]
    refine ENNReal.ofReal_le_ofReal ?_
    have C0 : 0 ≤ C := by linarith
    have two : ∀ q n : ℝ, q ≤ n → (2:ℝ) ^ q ≤ 2 ^ n := fun q n h => Real.rpow_le_rpow_of_exponent_le one_le_two h
    rcases le_total z y with zy | zy
    · refine (key y z z0 zy rfl (by unfold kernel; ring) ?_).trans
        (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (by positivity)) C0)
      have q0 := Real.rpow_nonneg y0.le (p - 2)
      have le : ENNReal.ofReal I ≤ ENNReal.ofReal (2 * y ^ (p - 2) * z) := by
        rw [← H, momh_int y0, ENNReal.ofReal_mul (by positivity)]
        refine (setLIntegral_mono measurable_const fun t ht => ENNReal.ofReal_le_ofReal ?_).trans_eq
          (by rw [setLIntegral_const, Real.volume_Ioo, add_sub_cancel_left])
        rcases le_total p 2 with q | q
        · exact (Real.rpow_le_rpow_of_nonpos y0 ht.1.le (by linarith)).trans (by linarith)
        · refine (Real.rpow_le_rpow (y0.trans ht.1).le (by linarith [ht.2] : t ≤ 2 * y) (by linarith)).trans ?_
          rw [Real.mul_rpow zero_le_two y0.le]
          exact mul_le_mul_of_nonneg_right (by simpa using two (p - 2) 1 (by linarith)) q0
      rw [ENNReal.ofReal_le_ofReal_iff (by positivity)] at le
      linarith [mul_le_mul_of_nonneg_right C4 (mul_nonneg q0 z0.le)]
    · refine (key z y y0 zy (mul_comm _ _) (by unfold kernel; ring) ?_).trans
        (mul_le_mul_of_nonneg_left ((mul_comm _ _).trans_le (le_add_of_nonneg_left (by positivity))) C0)
      have h1 : (y + z) ^ (p - 1) ≤ 4 * z ^ (p - 1) := by
        refine (Real.rpow_le_rpow (by linarith) (by linarith : y + z ≤ 2 * z) (by linarith)).trans ?_
        rw [Real.mul_rpow zero_le_two z0.le]
        exact mul_le_mul_of_nonneg_right ((two (p - 1) 2 (by linarith)).trans_eq (by norm_num))
          (Real.rpow_nonneg z0.le _)
      have e : C / 2 * z * z ^ (p - 2) = 4 * z ^ (p - 1) / (p - 1) := by
        rw [hC, show p - 1 = 1 + (p - 2) by ring, Real.rpow_add z0, Real.rpow_one]; ring
      rw [e]
      exact div_le_div_of_nonneg_right (by linarith [Real.rpow_nonneg y0.le (p - 1)]) (by linarith)
  refine ne_top_of_le_ne_top ?_ (lintegral_mono_ae (P.pos.mono fun y hy =>
    lintegral_mono_ae (P.pos.mono fun z hz => bound y z hy hz)))
  simp only [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  rw [mom_prod (by fun_prop) (by fun_prop)]
  exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ENNReal.mul_ne_top ENNReal.ofNat_ne_top
    (ENNReal.mul_ne_top ((mom_int_iff P _).1 ir) ((mom_int_iff P _).1 ib)))

/-- Steps of a fixed length `δ` reach the third moment. -/
private lemma mom_iter {α β δ : ℝ} {ν : Measure ℝ} (P : WP α β ν) (δ0 : 0 < δ) (δ2 : δ ≤ 2)
    (st : ∀ q p : ℝ, HasMom ν q → 1 + δ ≤ p → p ≤ 3 → p ≤ q + δ → HasMom ν p)
    {p : ℝ} (h1 : 1 ≤ p) (h3 : p ≤ 3) : HasMom ν p := by
  have key : ∀ n : ℕ, HasMom ν (min 3 (1 + n * δ)) := by
    intro n
    induction n with
    | zero => simpa using P.i1
    | succ n ih =>
      have nd : 0 ≤ (n:ℝ) * δ := mul_nonneg (Nat.cast_nonneg n) δ0.le
      push_cast
      refine st _ _ ih (le_min (by linarith) (by linarith)) (min_le_left _ _) ?_
      rw [← min_add_add_right]
      exact le_min ((min_le_left _ _).trans (by linarith)) ((min_le_right _ _).trans (by linarith))
  obtain ⟨n, hn⟩ := exists_nat_gt (2 / δ)
  rw [div_lt_iff₀ δ0] at hn
  have k := key n
  rw [min_eq_left (by linarith)] at k
  exact mom_between P P.i1 k h1 h3

/-- The moments up to the third for `β ≤ 0`. -/
theorem moments_np {α β : ℝ} {ν : Measure ℝ} (hb : -1 < β) (h0 : β ≤ 0) (hab : β ≤ α) (ha : α < 1)
    (P : WP α β ν) {p : ℝ} (h1 : β < 0 ∨ α ≤ p) (h3 : p ≤ 3) : HasMom ν p := by
  have big : HasMom ν α → HasMom ν (1 + β) → 1 ≤ p →
      HasMom ν p := fun ia ib h => mom_iter P (sub_pos.2 ha) (by linarith)
    (fun q p iq p1 p3 pq => mom_step P hab (τ := 0) (by linarith) p3 le_rfl
      (mom_between P ia iq (by linarith) (by linarith)) (by rwa [sub_zero])) h h3
  rcases h0.lt_or_eq with h | rfl
  · rcases lt_or_ge p 1 with q | q
    · exact mom_small P h q
    · exact big (mom_small P h ha) (mom_small P h (by linarith)) q
  have ia := mom_alpha_zero ha P
  rcases le_total p 1 with q | q
  · exact mom_between P ia P.i1 (h1.resolve_left (lt_irrefl 0)) q
  · exact big ia (by simpa using P.i1) q

/-- The moments up to the third for `β > 0`, from the first moment only. -/
theorem moments_pos {α β : ℝ} {ν : Measure ℝ} (h0 : 0 < β) (hab : β ≤ α) (hs : α + β < 1) (P : WP α β ν)
    {p : ℝ} (h1 : 1 ≤ p) (h3 : p ≤ 3) : HasMom ν p :=
  mom_iter P (δ := 1 - (α + β)) (by linarith) (by linarith) (fun q p iq p1 p3 pq =>
    mom_step P hab (τ := β) (by linarith) p3 h0.le (mom_between P P.i1 iq (by linarith) (by linarith))
      (by simpa using P.i1)) h1 h3

lemma ra_int_pos {α β : ℝ} {μ : Measure ℝ} (P : WP α β μ) {f : ℝ → ℝ} (i : Integrable f μ)
    (h : ∀ x, 0 < x → 0 < f x) : 0 < ∫ x, f x ∂μ := by
  rw [integral_pos_iff_support_of_nonneg_ae (P.pos.mono fun x hx => (h x hx).le) i,
    measure_congr (eventuallyEq_univ.2 (P.pos.mono fun x hx => (h x hx).ne') : Function.support f =ᵐ[μ] (univ : Set ℝ))]
  exact Measure.measure_univ_pos.2 P.ne

theorem mom_pos {α β : ℝ} {ν : Measure ℝ} (P : WP α β ν) {p : ℝ}
    (i : HasMom ν p) : 0 < Mom ν p := ra_int_pos P i fun _ hx => Real.rpow_pos_of_pos hx p

end
end Smol1
