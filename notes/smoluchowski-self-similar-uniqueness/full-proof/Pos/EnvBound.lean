import Pos.EnvBound4

/-! CONTINUATION-SHORT 1: the uniform weighted bound, the uniform moment bounds and the positivity bounds. -/
open MeasureTheory Set Filter Topology Real Bio.smoluchowski_self_similar_uniqueness
open scoped ENNReal
namespace Smol1
noncomputable section

/-- a compact set of admissible exponents stays a fixed distance inside the triangle -/
theorem env_delta {K : Set (ℝ × ℝ)} (hK : IsCompact K) (h : ∀ q ∈ K, 0 < q.2 ∧ q.2 < q.1 ∧ q.1 + q.2 < 1) :
    ∃ δ > 0, ∀ q ∈ K, δ ≤ q.2 ∧ q.2 ≤ q.1 ∧ q.1 + q.2 ≤ 1 - δ := by
  rcases K.eq_empty_or_nonempty with rfl | ne
  · exact ⟨1, one_pos, fun q hq => absurd hq (notMem_empty q)⟩
  have c : ContinuousOn (fun q : ℝ × ℝ => min q.2 (1 - q.1 - q.2)) K := by fun_prop
  obtain ⟨m, hm, hmin⟩ := hK.exists_isMinOn ne c
  obtain ⟨h1, _, h3⟩ := h m hm
  refine ⟨min m.2 (1 - m.1 - m.2), lt_min h1 (by linarith), fun q hq => ?_⟩
  have le : min m.2 (1 - m.1 - m.2) ≤ min q.2 (1 - q.1 - q.2) := hmin hq
  exact ⟨le.trans (min_le_left _ _), (h q hq).2.1.le, by linarith [le.trans (min_le_right _ _)]⟩

theorem env_G_real {a b C t : ℝ} {φ : ℝ → ℝ} (C0 : 0 ≤ C) (t0 : 0 < t) (h : GqE a b φ t ≤ ENNReal.ofReal C) :
    φ t ≤ C * t ^ (-1 - a - b) * (1 + t) ^ (-3 : ℝ) := by
  rw [GqE, gq, ← ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_le_ofReal_iff C0] at h
  have w : (0:ℝ) < (1 + t) ^ 3 := by positivity
  have p := rpow_pos_of_pos t0 (1 + a + b)
  rw [show -1 - a - b = -(1 + a + b) by ring, rpow_neg t0.le, rpow_neg (by linarith : (0:ℝ) ≤ 1 + t),
    show (1 + t) ^ (3:ℝ) = (1 + t) ^ 3 by exact_mod_cast rpow_natCast (1 + t) 3, mul_assoc, ← mul_inv,
    ← div_eq_mul_inv, le_div_iff₀ (mul_pos p w)]
  linarith [show (1 + t) ^ 3 * (t ^ (1 + a + b) * φ t) = φ t * (t ^ (1 + a + b) * (1 + t) ^ 3) by ring]

/-- uniform weighted bound (CONTINUATION-SHORT 1) -/
theorem env_bound {K : Set (ℝ × ℝ)} (hK : IsCompact K) (h : ∀ q ∈ K, 0 < q.2 ∧ q.2 < q.1 ∧ q.1 + q.2 < 1) :
    ∃ C, ∀ q ∈ K, ∀ φ, Pr q.1 q.2 φ → ∀ᵐ x ∂volume.restrict (Ioi 0), φ x ≤ C * x ^ (-1 - q.1 - q.2) * (1 + x) ^ (-3 : ℝ) := by
  obtain ⟨δ, δ0, hδ⟩ := env_delta hK h
  obtain ⟨C, C0, hC⟩ := env_G_bound δ0
  refine ⟨C, fun q hq φ p => ?_⟩
  obtain ⟨h1, h2, h3⟩ := hδ q hq
  filter_upwards [hC q.1 q.2 h1 h2 h3 φ p, ae_restrict_mem measurableSet_Ioi] with t ht (t0 : 0 < t)
  exact env_G_real C0.le t0 ht

/-- uniform moment bounds of every order `p ≥ 1` -/
theorem env_moments {K : Set (ℝ × ℝ)} (hK : IsCompact K) (h : ∀ q ∈ K, 0 < q.2 ∧ q.2 < q.1 ∧ q.1 + q.2 < 1)
    (N : ℝ) : ∃ D, ∀ q ∈ K, ∀ φ, Pr q.1 q.2 φ → ∀ p, 1 ≤ p → p ≤ N → HasMom (dens φ) p ∧ Mom (dens φ) p ≤ D := by
  obtain ⟨δ, δ0, hδ⟩ := env_delta hK h
  obtain ⟨D, D0, hD⟩ := env_mom δ0 N
  refine ⟨D, fun q hq φ hφ p p1 pN => ?_⟩
  obtain ⟨h1, h2, h3⟩ := hδ q hq
  have le := hD q.1 q.2 h1 h2 h3 φ hφ p p1 pN
  refine ⟨(mom_int_iff hφ.wp p).2 (ne_top_of_le_ne_top ENNReal.ofReal_ne_top le), ?_⟩
  unfold Mom
  rw [integral_eq_lintegral_of_nonneg_ae (hφ.wp.pos.mono fun x hx => rpow_nonneg hx.le _)
    (measurable_id.pow_const p).aestronglyMeasurable]
  exact ENNReal.toReal_le_of_le_ofReal D0 le

/-- uniform bound on dyadic intervals at small sizes -/
theorem env_dyadic {K : Set (ℝ × ℝ)} (hK : IsCompact K) (h : ∀ q ∈ K, 0 < q.2 ∧ q.2 < q.1 ∧ q.1 + q.2 < 1) :
    ∀ q ∈ K, ∀ φ, Pr q.1 q.2 φ → ∀ R > 0,
      ∫⁻ x in Ioc R (2 * R), ENNReal.ofReal (φ x) ≤ ENNReal.ofReal (2 * R ^ (-q.1 - q.2)) := by
  intro q hq φ p R R0
  obtain ⟨δ, δ0, hδ⟩ := env_delta hK h
  obtain ⟨h1, h2, h3⟩ := hδ q hq
  obtain ⟨D, hD⟩ := env_moments hK h 2
  exact env_phi_shell δ0 h1 h2 h3 p (hD q hq φ p _ (by linarith) (by linarith)).1
    (hD q hq φ p _ (by linarith) (by linarith)).1 R0

/-- a profile gives a bounded solution of `g = Bq g g`, with a uniform bound -/
theorem env_sol {δ : ℝ} (δ0 : 0 < δ) : ∃ C, 0 < C ∧ ∀ a b : ℝ, δ ≤ b → b ≤ a → a + b ≤ 1 - δ →
    ∀ φ, Pr a b φ → Sol a b C (gq a b φ) ∧ ¬ (∀ᵐ t ∂volume.restrict (Ioi 0), gq a b φ t = 0) := by
  obtain ⟨C, C0, hC⟩ := env_G_bound δ0
  refine ⟨C, C0, fun a b h1 h2 h3 φ p => ⟨⟨env_gq_meas p.meas, ?_, env_eq p⟩, fun z => ?_⟩⟩
  · filter_upwards [hC a b h1 h2 h3 φ p, ae_restrict_mem measurableSet_Ioi] with t ht (t0 : 0 < t)
    refine le_trans (le_mul_of_one_le_left zero_le ?_) ht
    rw [← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal (one_le_pow₀ (by linarith))
  · have m := env_mom_one p
    rw [env_dens_lint p.meas (by fun_prop)] at m
    have : ∫⁻ x in Ioi 0, ENNReal.ofReal (φ x) * ENNReal.ofReal (x ^ (1:ℝ)) = 0 := by
      rw [← lintegral_zero (μ := volume.restrict (Ioi (0:ℝ)))]
      refine lintegral_congr_ae ?_
      filter_upwards [z, ae_restrict_mem measurableSet_Ioi] with t ht (t0 : 0 < t)
      rw [gq, ENNReal.ofReal_eq_zero] at ht
      have : φ t ≤ 0 := by
        by_contra c
        exact absurd ht (not_le.2 (mul_pos (rpow_pos_of_pos t0 _) (not_le.1 c)))
      rw [ENNReal.ofReal_of_nonpos this, zero_mul]
    rw [this] at m
    exact zero_ne_one m

/-- every profile is positive almost everywhere -/
theorem env_positive {a b : ℝ} {φ : ℝ → ℝ} (b0 : 0 < b) (hab : b < a) (hs : a + b < 1) (p : Pr a b φ) :
    ∀ᵐ x ∂volume.restrict (Ioi 0), 0 < φ x := by
  set δ := min b (1 - a - b) with hδ
  have δ0 : 0 < δ := lt_min b0 (by linarith)
  obtain ⟨C, _, hC⟩ := env_sol δ0
  obtain ⟨S, ne⟩ := hC a b (min_le_left _ _) hab.le (by linarith [min_le_right b (1 - a - b)]) φ p
  filter_upwards [env_sol_pos S b0 hab.le hs ne, ae_restrict_mem measurableSet_Ioi] with t ht (t0 : 0 < t)
  refine (p.nn t).lt_of_ne fun e => ht ?_
  rw [gq, ← e, mul_zero, ENNReal.ofReal_zero]

/-- no profile stays below a uniform level near zero -/
theorem env_left {K : Set (ℝ × ℝ)} (hK : IsCompact K) (h : ∀ q ∈ K, 0 < q.2 ∧ q.2 < q.1 ∧ q.1 + q.2 < 1) :
    ∃ ε > 0, ∀ q ∈ K, ∀ φ, Pr q.1 q.2 φ → ∀ X > 0,
      ¬ ∀ᵐ x ∂volume.restrict (Ioo 0 X), x ^ (1 + q.1 + q.2) * φ x ≤ ε := by
  obtain ⟨δ, δ0, hδ⟩ := env_delta hK h
  obtain ⟨C, _, hC⟩ := env_sol δ0
  obtain ⟨ε, ε0, hε⟩ := env_sol_small (C := C) δ0
  refine ⟨ε, ε0, fun q hq φ p X X0 small => ?_⟩
  obtain ⟨h1, h2, h3⟩ := hδ q hq
  obtain ⟨S, ne⟩ := hC q.1 q.2 h1 h2 h3 φ p
  exact ne (hε q.1 q.2 h1 h2 h3 _ S X X0 (small.mono fun x hx => ENNReal.ofReal_le_ofReal hx))

theorem env_int_head {l X : ℝ} (l1 : l < 1) (X0 : 0 < X) :
    ∫⁻ x in Ioc 0 X, ENNReal.ofReal (x ^ (-l)) = ENNReal.ofReal (X ^ (1 - l) / (1 - l)) := by
  have i : IntervalIntegrable (fun x : ℝ => x ^ (-l)) volume 0 X := intervalIntegral.intervalIntegrable_rpow' (by linarith)
  rw [← ofReal_integral_eq_lintegral_ofReal ((intervalIntegrable_iff_integrableOn_Ioc_of_le X0.le).1 i)
    ((ae_restrict_mem measurableSet_Ioc).mono fun s hs => rpow_nonneg hs.1.le _),
    ← intervalIntegral.integral_of_le X0.le, integral_rpow (Or.inl (by linarith)),
    show -l + 1 = 1 - l by ring, zero_rpow (by linarith), sub_zero]

/-- normalised profiles reach a common level in a fixed compact interval -/
theorem env_reach {K : Set (ℝ × ℝ)} (hK : IsCompact K) (h : ∀ q ∈ K, 0 < q.2 ∧ q.2 < q.1 ∧ q.1 + q.2 < 1) :
    ∃ ε > 0, ∃ x₀ > 0, ∃ x₁, x₀ < x₁ ∧ ∀ q ∈ K, ∀ φ, Pr q.1 q.2 φ →
      ¬ ∀ᵐ x ∂volume.restrict (Ioo x₀ x₁), x ^ (1 + q.1 + q.2) * φ x ≤ ε := by
  obtain ⟨δ, δ0, hδ⟩ := env_delta hK h
  obtain ⟨C, C0, hC⟩ := env_G_bound δ0
  obtain ⟨D, D0, hD⟩ := env_mom δ0 2
  set x1 := 4 * (D + 1) with hx1
  have x11 : 1 ≤ x1 := by linarith
  set x0 := min (1 / 2) ((δ / (4 * C)) ^ δ⁻¹) with hx0
  have x00 : 0 < x0 := lt_min (by norm_num) (by positivity)
  have x0h : x0 ≤ 1 / 2 := min_le_left _ _
  have x0δ : x0 ^ δ ≤ δ / (4 * C) := by
    refine (rpow_le_rpow x00.le (min_le_right _ _) δ0.le).trans_eq ?_
    rw [rpow_inv_rpow (by positivity) δ0.ne']
  set ε := δ / (4 * x1) with hε
  have ε0 : 0 < ε := by positivity
  refine ⟨ε, ε0, x0, x00, x1, by linarith, fun q hq φ p small => ?_⟩
  obtain ⟨h1, h2, h3⟩ := hδ q hq
  set l := q.1 + q.2 with hl
  have l0 : 0 ≤ l := by linarith
  have l1 : l < 1 := by linarith
  have dl : δ ≤ 1 - l := by linarith
  have m1 := env_mom_one p
  rw [env_dens_lint p.meas (by fun_prop)] at m1
  have m2 := hD q.1 q.2 h1 h2 h3 φ p 2 one_le_two le_rfl
  rw [env_dens_lint p.meas (by fun_prop)] at m2
  have U : Ioi (0:ℝ) ⊆ (Ioc 0 x0 ∪ Ioo x0 x1) ∪ Ici x1 := fun x (hx : 0 < x) => by
    rcases le_or_gt x x0 with c | c
    · exact Or.inl (Or.inl ⟨hx, c⟩)
    rcases lt_or_ge x x1 with d | d
    exacts [Or.inl (Or.inr ⟨c, d⟩), Or.inr d]
  -- `x φ ≤ B x^(-l)` turns a level bound `B` for `x^(1+l) φ` into an integrable majorant
  have conv : ∀ x B : ℝ, 0 < x → 0 ≤ B → x ^ (1 + q.1 + q.2) * φ x ≤ B →
      ENNReal.ofReal (φ x) * ENNReal.ofReal (x ^ (1:ℝ)) ≤ ENNReal.ofReal B * ENNReal.ofReal (x ^ (-l)) := by
    intro x B x0' B0 hx
    rw [← ENNReal.ofReal_mul (p.nn x), ← ENNReal.ofReal_mul B0, rpow_one]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [rpow_neg x0'.le, ← div_eq_mul_inv, le_div_iff₀ (rpow_pos_of_pos x0' _)]
    refine le_of_eq_of_le ?_ hx
    rw [show 1 + q.1 + q.2 = l + 1 by rw [hl]; ring, rpow_add_one x0'.ne']
    ring
  have I1 : ∫⁻ x in Ioc 0 x0, ENNReal.ofReal (φ x) * ENNReal.ofReal (x ^ (1:ℝ)) ≤ ENNReal.ofReal (1 / 4) := by
    have le : ∀ᵐ x ∂volume.restrict (Ioc 0 x0), ENNReal.ofReal (φ x) * ENNReal.ofReal (x ^ (1:ℝ))
        ≤ ENNReal.ofReal C * ENNReal.ofReal (x ^ (-l)) := by
      have G := ae_restrict_of_ae_restrict_of_subset (show Ioc 0 x0 ⊆ Ioi 0 from Ioc_subset_Ioi_self)
        (hC q.1 q.2 h1 h2 h3 φ p)
      filter_upwards [G, ae_restrict_mem measurableSet_Ioc] with x hx hm
      refine conv x C hm.1 C0.le ?_
      rw [GqE, gq, ← ENNReal.ofReal_mul (by have := hm.1; positivity), ENNReal.ofReal_le_ofReal_iff C0.le] at hx
      have n : 0 ≤ x ^ (1 + q.1 + q.2) * φ x := mul_nonneg (rpow_nonneg hm.1.le _) (p.nn x)
      exact (le_mul_of_one_le_left n (one_le_pow₀ (by linarith [hm.1]))).trans hx
    refine (lintegral_mono_ae le).trans ?_
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, env_int_head l1 x00, ← ENNReal.ofReal_mul C0.le]
    refine ENNReal.ofReal_le_ofReal ?_
    have b : x0 ^ (1 - l) / (1 - l) ≤ (δ / (4 * C)) / δ :=
      div_le_div₀ (by positivity) ((rpow_le_rpow_of_exponent_ge x00 (by linarith) dl).trans x0δ) δ0 dl
    refine (mul_le_mul_of_nonneg_left b C0.le).trans_eq ?_
    field_simp
  have I2 : ∫⁻ x in Ioo x0 x1, ENNReal.ofReal (φ x) * ENNReal.ofReal (x ^ (1:ℝ)) ≤ ENNReal.ofReal (1 / 4) := by
    have le : ∀ᵐ x ∂volume.restrict (Ioo x0 x1), ENNReal.ofReal (φ x) * ENNReal.ofReal (x ^ (1:ℝ))
        ≤ ENNReal.ofReal ε * ENNReal.ofReal (x ^ (-l)) := by
      filter_upwards [small, ae_restrict_mem measurableSet_Ioo] with x hx hm
      exact conv x ε (x00.trans hm.1) ε0.le hx
    refine (lintegral_mono_ae le).trans ?_
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine (mul_le_mul' le_rfl (lintegral_mono_set (show Ioo x0 x1 ⊆ Ioc 0 x1 from
      fun x hx => ⟨x00.trans hx.1, hx.2.le⟩))).trans ?_
    rw [env_int_head l1 (by linarith), ← ENNReal.ofReal_mul ε0.le]
    refine ENNReal.ofReal_le_ofReal ?_
    have b : x1 ^ (1 - l) / (1 - l) ≤ x1 / δ :=
      div_le_div₀ (by linarith) ((rpow_le_rpow_of_exponent_le x11 (by linarith)).trans_eq (rpow_one _)) δ0 dl
    refine (mul_le_mul_of_nonneg_left b ε0.le).trans_eq ?_
    have : x1 ≠ 0 := by linarith
    rw [hε]; field_simp
  have I3 : ∫⁻ x in Ici x1, ENNReal.ofReal (φ x) * ENNReal.ofReal (x ^ (1:ℝ)) ≤ ENNReal.ofReal (1 / 4) := by
    have le : ∀ x ∈ Ici x1, ENNReal.ofReal (φ x) * ENNReal.ofReal (x ^ (1:ℝ))
        ≤ ENNReal.ofReal x1⁻¹ * (ENNReal.ofReal (φ x) * ENNReal.ofReal (x ^ (2:ℝ))) := fun x (hx : x1 ≤ x) => by
      have xp : 0 < x := by linarith
      rw [mul_left_comm, ← ENNReal.ofReal_mul (inv_nonneg.2 (by linarith : (0:ℝ) ≤ x1))]
      refine mul_le_mul' le_rfl (ENNReal.ofReal_le_ofReal ?_)
      rw [rpow_one, rpow_two, inv_mul_eq_div, le_div_iff₀ (by linarith), sq]
      exact mul_le_mul_of_nonneg_left hx xp.le
    refine (setLIntegral_mono' measurableSet_Ici le).trans ?_
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine (mul_le_mul' le_rfl ((lintegral_mono_set (show Ici x1 ⊆ Ioi 0 from
      fun x (hx : x1 ≤ x) => show (0:ℝ) < x by linarith)).trans m2)).trans ?_
    rw [← ENNReal.ofReal_mul (inv_nonneg.2 (by linarith : (0:ℝ) ≤ x1))]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [inv_mul_eq_div, div_le_iff₀ (by linarith)]
    linarith
  have total := (lintegral_mono_set (μ := volume) (f := fun x => ENNReal.ofReal (φ x) * ENNReal.ofReal (x ^ (1:ℝ))) U).trans
    ((lintegral_union_le _ _ _).trans (add_le_add ((lintegral_union_le _ _ _).trans (add_le_add I1 I2)) I3))
  rw [m1, ← ENNReal.ofReal_add (by norm_num) (by norm_num), ← ENNReal.ofReal_add (by norm_num) (by norm_num),
    ← ENNReal.ofReal_one, ENNReal.ofReal_le_ofReal_iff (by norm_num)] at total
  norm_num at total

end
end Smol1
