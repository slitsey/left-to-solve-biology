import Pos.inf2_Test
/-! The uniform weighted bound: fifth moment, tails from `P, Q ≤ 1`, the flux equation almost everywhere, and one
absorption argument in `L¹` (`schur`). -/
open MeasureTheory Set Filter Topology Real Bio.smoluchowski_self_similar_uniqueness
open scoped ENNReal
namespace Smol1
noncomputable section

lemma env_dens_lint {φ : ℝ → ℝ} (mφ : Measurable φ) {F : ℝ → ℝ≥0∞} (mF : Measurable F) :
    ∫⁻ x, F x ∂(dens φ) = ∫⁻ x in Ioi 0, ENNReal.ofReal (φ x) * F x := by
  rw [dens, lintegral_withDensity_eq_lintegral_mul _ (by fun_prop) mF]
  rfl

lemma env_mom_one {a b : ℝ} {φ : ℝ → ℝ} (p : Pr a b φ) : ∫⁻ x, ENNReal.ofReal x ∂(dens φ) = 1 := by
  have h := ofReal_integral_eq_lintegral_ofReal p.wp.i1 (p.wp.pos.mono fun x hx => rpow_nonneg hx.le _)
  have m : ∫ x, x ^ (1:ℝ) ∂(dens φ) = 1 := p.mass
  rw [m, ENNReal.ofReal_one] at h
  simpa only [rpow_one] using h.symm

theorem env_ae_scale {t : ℝ} (t0 : 0 < t) {Q : ℝ → Prop} (h : ∀ᵐ x, Q x) : ∀ᵐ s, Q (t * s) := by
  refine (show Measure.QuasiMeasurePreserving (fun s => t * s) volume volume from
    ⟨measurable_const_mul t, ?_⟩).ae h
  rw [Real.map_volume_mul_left t0.ne']
  exact Measure.smul_absolutelyContinuous

/-- absorption: an `L¹` function with `f ≤ C + T f`, where `T` has row and column sums at most `1/2`, is at most `2 C` -/
lemma schur {μ : Measure ℝ} [SFinite μ] {k : ℝ → ℝ → ℝ≥0∞} (mk : Measurable (Function.uncurry k)) {f : ℝ → ℝ≥0∞}
    (mf : Measurable f) {C : ℝ≥0∞} (r : ∀ᵐ t ∂μ, ∫⁻ y, k t y ∂μ ≤ 2⁻¹) (c : ∀ᵐ y ∂μ, ∫⁻ t, k t y ∂μ ≤ 2⁻¹)
    (h : ∀ᵐ t ∂μ, f t ≤ C + ∫⁻ y, k t y * f y ∂μ) (fin : ∫⁻ t, f t ∂μ ≠ ⊤) : ∀ᵐ t ∂μ, f t ≤ 2 * C := by
  set g : ℝ → ℝ≥0∞ := fun t => f t - 2 * C with hg
  have mg : Measurable g := mf.sub_const _
  have half : (2:ℝ≥0∞)⁻¹ * (2 * C) = C := by
    rw [← mul_assoc, ENNReal.inv_mul_cancel two_ne_zero ENNReal.ofNat_ne_top, one_mul]
  have mkt : ∀ t, Measurable (k t) := fun t => mk.comp measurable_prodMk_left
  have le : ∀ᵐ t ∂μ, g t ≤ ∫⁻ y, k t y * g y ∂μ := by
    filter_upwards [r, h] with t rt ht
    refine tsub_le_iff_right.2 (ht.trans ?_)
    have s : ∫⁻ y, k t y * f y ∂μ ≤ ∫⁻ y, k t y * g y ∂μ + C := by
      refine (lintegral_mono (g := fun y => k t y * g y + k t y * (2 * C)) fun y => ?_).trans
        ((lintegral_add_left ((mkt t).mul mg) _).trans_le (add_le_add le_rfl
          ((lintegral_mul_const _ (mkt t)).trans_le ((mul_le_mul' rt le_rfl).trans_eq half))))
      exact (mul_le_mul' le_rfl le_tsub_add).trans_eq (mul_add _ _ _)
    exact (add_le_add le_rfl s).trans_eq (by ring)
  have I : ∫⁻ t, g t ∂μ ≤ 2⁻¹ * ∫⁻ t, g t ∂μ := by
    refine (lintegral_mono_ae le).trans ?_
    rw [lintegral_lintegral_swap (f := fun t y => k t y * g y) (mk.mul (mg.comp measurable_snd)).aemeasurable,
      ← lintegral_const_mul _ mg]
    refine lintegral_mono_ae (c.mono fun y hy => ?_)
    exact (lintegral_mul_const _ (mk.comp measurable_prodMk_right)).trans_le (mul_le_mul' hy le_rfl)
  have ft : ∫⁻ t, g t ∂μ ≠ ⊤ := ne_top_of_le_ne_top fin (lintegral_mono fun t => tsub_le_self)
  have z : ∫⁻ t, g t ∂μ = 0 := by
    by_contra n
    refine absurd I (not_le.2 ?_)
    rw [mul_comm, ← div_eq_mul_inv]; exact ENNReal.half_lt_self n ft
  filter_upwards [(lintegral_eq_zero_iff mg).1 z] with t ht
  exact tsub_eq_zero_iff_le.1 ht

/-! ### the fifth moment -/
lemma en_solve {A : ℝ} (A0 : 0 ≤ A) {Ω : ℝ≥0∞} (t : Ω ≠ ⊤) (h : Ω ≤ 2 * (ENNReal.ofReal A + ENNReal.ofReal (1 / 8) * Ω)) :
    Ω ≤ ENNReal.ofReal (4 * A) := by
  rw [← ENNReal.ofReal_toReal t] at h ⊢
  have w := ENNReal.toReal_nonneg (a := Ω)
  rw [show (2:ℝ≥0∞) = ENNReal.ofReal 2 by simp, ← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_add A0 (by positivity),
    ← ENNReal.ofReal_mul zero_le_two, ENNReal.ofReal_le_ofReal_iff (by positivity)] at h
  exact ENNReal.ofReal_le_ofReal (by linarith)

/-- the kernel against the test function `min(t,R)^3` -/
lemma en_cube {a b X R y z : ℝ} (a0 : 0 ≤ a) (b0 : 0 ≤ b) (s : a + b ≤ 1) (X1 : 1 ≤ X) (Xδ : X ^ (a + b - 1) ≤ 1 / 128)
    (R0 : 0 < R) (y0 : 0 < y) (z0 : 0 < z) : y * kernel a b y z * (8 * min (max y z) R ^ 3 * z) ≤
      (16 * X ^ 4 * y + 1 / 8 * (y ^ 2 * min y R ^ 3)) * z + y * (16 * X ^ 4 * z + 1 / 8 * (z ^ 2 * min z R ^ 3)) := by
  have X0 : 0 < X := by linarith
  have key : ∀ M m, 0 < m → m ≤ M → (M ^ a * m ^ b + m ^ a * M ^ b) * (8 * min M R ^ 3) ≤ 16 * X ^ 4 + 1 / 8 * (M * min M R ^ 3) := by
    intro M m m0 mM
    have M0 := m0.trans_le mM
    have u0 : 0 ≤ min M R := le_min M0.le R0.le
    have k : M ^ a * m ^ b + m ^ a * M ^ b ≤ 2 * M ^ (a + b) := by
      rw [rpow_add M0]
      have h1 := mul_le_mul_of_nonneg_left (rpow_le_rpow m0.le mM b0) (rpow_nonneg M0.le a)
      have h2 := mul_le_mul_of_nonneg_right (rpow_le_rpow m0.le mM a0) (rpow_nonneg M0.le b)
      linarith
    have u3 := pow_nonneg u0 3
    have k' := mul_le_mul_of_nonneg_right k (by positivity : 0 ≤ 8 * min M R ^ 3)
    rcases le_total M X with c | c
    · have h1 : M ^ (a + b) ≤ X := (rpow_le_rpow M0.le c (by linarith)).trans
        ((rpow_le_rpow_of_exponent_le X1 s).trans_eq (rpow_one X))
      have h2 := mul_le_mul h1 (pow_le_pow_left₀ u0 ((min_le_left M R).trans c) 3) u3 X0.le
      have h3 := mul_nonneg M0.le u3
      linarith [show X * X ^ 3 = X ^ 4 by ring]
    · have h1 : M ^ (a + b) ≤ M / 128 := by
        have h := (rpow_le_rpow_of_nonpos X0 c (by linarith : a + b - 1 ≤ 0)).trans Xδ
        rw [rpow_sub_one M0.ne', div_le_iff₀ M0] at h
        linarith
      have h2 := mul_le_mul_of_nonneg_right h1 u3
      have h3 := pow_nonneg X0.le 4
      linarith
  have yz := mul_pos y0 z0
  have p : ∀ x, 0 < x → 0 ≤ min x R := fun x x0 => le_min x0.le R0.le
  have n1 : 0 ≤ 16 * X ^ 4 + 1 / 8 * (y * min y R ^ 3) := by have := p y y0; positivity
  have n2 : 0 ≤ 16 * X ^ 4 + 1 / 8 * (z * min z R ^ 3) := by have := p z z0; positivity
  have n1 := mul_nonneg yz.le n1
  have n2 := mul_nonneg yz.le n2
  unfold kernel
  rcases le_total z y with c | c
  · have h := mul_le_mul_of_nonneg_left (key y z z0 c) yz.le
    rw [max_eq_left c]; linarith
  · have h := mul_le_mul_of_nonneg_left (key z y y0 c) yz.le
    rw [max_eq_right c]; linarith

lemma en_five {δ a b : ℝ} {φ : ℝ → ℝ} (δ0 : 0 < δ) (h1 : δ ≤ b) (h2 : b ≤ a) (h3 : a + b ≤ 1 - δ) (p : Pr a b φ) :
    ∫⁻ x, ENNReal.ofReal (x ^ 5) ∂(dens φ) ≤ ENNReal.ofReal (64 * (128 ^ δ⁻¹) ^ 4) := by
  have := p.wp.sfin
  have pos := p.wp.pos
  set X : ℝ := 128 ^ δ⁻¹ with hX
  have X1 : 1 ≤ X := one_le_rpow (by norm_num) (inv_nonneg.2 δ0.le)
  have Xδ : X ^ (a + b - 1) ≤ 1 / 128 := by
    refine (rpow_le_rpow_of_exponent_le X1 (by linarith : a + b - 1 ≤ -δ)).trans_eq ?_
    rw [hX, ← rpow_mul (by norm_num), mul_neg, inv_mul_cancel₀ δ0.ne', rpow_neg_one]; norm_num
  have bd : ∀ R : ℝ, 0 < R → ∫⁻ x, ENNReal.ofReal (x ^ 2) * ENNReal.ofReal (min x R ^ 3) ∂(dens φ)
      ≤ ENNReal.ofReal (64 * X ^ 4) := by
    intro R R0
    set ω : ℝ → ℝ≥0∞ := fun x => ENNReal.ofReal (x ^ 2) * ENNReal.ofReal (min x R ^ 3) with hω
    have mω : Measurable ω := by fun_prop
    have fin : ∫⁻ x, ω x ∂(dens φ) ≠ ⊤ := by
      refine ne_top_of_le_ne_top (ENNReal.mul_ne_top ((mom_int_iff p.wp 2).1 (moments_pos (δ0.trans_le h1) h2
        (by linarith) p.wp one_le_two (by norm_num))) (ENNReal.ofReal_ne_top (r := R ^ 3))) ?_
      rw [← lintegral_mul_const' _ _ ENNReal.ofReal_ne_top]
      refine lintegral_mono_ae (pos.mono fun x hx => ?_)
      simp only [hω, rpow_two]
      exact mul_le_mul' le_rfl (ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (le_min hx.le R0.le) (min_le_right _ _) 3))
    set F : ℝ → ℝ≥0∞ := fun x => ENNReal.ofReal (16 * X ^ 4) * ENNReal.ofReal x + ENNReal.ofReal (1 / 8) * ω x with hF
    have mF : Measurable F := by fun_prop
    have Fe : ∀ x, 0 < x → F x = ENNReal.ofReal (16 * X ^ 4 * x + 1 / 8 * (x ^ 2 * min x R ^ 3)) := fun x x0 => by
      have := le_min x0.le R0.le
      simp only [hF, hω]
      rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
        ← ENNReal.ofReal_add (by positivity) (by positivity)]
    have W := p.wp.weak (fun t => ENNReal.ofReal (min t R ^ 3)) (by fun_prop)
    have le : ∫⁻ x, ω x ∂(dens φ) ≤ ∫⁻ y, ∫⁻ z, (F y * ENNReal.ofReal z + ENNReal.ofReal y * F z) ∂(dens φ) ∂(dens φ) := by
      refine W.trans_le (lintegral_mono_ae (pos.mono fun y y0 => lintegral_mono_ae (pos.mono fun z z0 => ?_)))
      have I : ∫⁻ t in Ioo y (y + z), ENNReal.ofReal (min t R ^ 3) ≤ ENNReal.ofReal (8 * min (max y z) R ^ 3 * z) := by
        refine (setLIntegral_mono' (g := fun _ => ENNReal.ofReal (8 * min (max y z) R ^ 3)) measurableSet_Ioo
          fun t ht => ENNReal.ofReal_le_ofReal ?_).trans_eq ?_
        · have u : min t R ≤ 2 * min (max y z) R := by
            rw [mul_min_of_nonneg _ _ zero_le_two]
            exact min_le_min (by linarith [ht.2, le_max_left y z, le_max_right y z]) (by linarith)
          exact (pow_le_pow_left₀ (le_min (y0.trans ht.1).le R0.le) u 3).trans_eq (by ring)
        · rw [setLIntegral_const, Real.volume_Ioo, add_sub_cancel_left, ← ENNReal.ofReal_mul]
          have : 0 ≤ min (max y z) R := le_min (y0.le.trans (le_max_left _ _)) R0.le
          positivity
      have mn : ∀ x, 0 < x → 0 ≤ min x R := fun x x0 => le_min x0.le R0.le
      have n1 := mn y y0
      have n2 := mn z z0
      have K0 : 0 ≤ y * kernel a b y z := by unfold kernel; positivity
      refine (mul_le_mul' le_rfl I).trans ?_
      rw [Fe y y0, Fe z z0, ← ENNReal.ofReal_mul K0, ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul y0.le,
        ← ENNReal.ofReal_add (by positivity) (by positivity)]
      exact ENNReal.ofReal_le_ofReal (en_cube (by linarith) (by linarith) (by linarith) X1 Xδ R0 y0 z0)
    replace le := le.trans_eq (mom_prod mF (g := fun x => ENNReal.ofReal x) (by fun_prop))
    simp only [hF] at le
    rw [env_mom_one p, mul_one, lintegral_add_left (by fun_prop),
      lintegral_const_mul _ (by fun_prop), lintegral_const_mul _ mω, env_mom_one p, mul_one] at le
    exact (en_solve (by positivity) fin le).trans_eq (by ring_nf)
  refine le_of_tendsto' (lintegral_tendsto_of_tendsto_of_monotone
    (f := fun (n : ℕ) x => ENNReal.ofReal (x ^ 2) * ENNReal.ofReal (min x (n + 1) ^ 3)) (fun n => by fun_prop)
    (pos.mono fun x hx n m nm => ?_) (pos.mono fun x hx => ?_)) fun n => bd (n + 1) (by positivity)
  · exact mul_le_mul' le_rfl (ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (le_min hx.le (by positivity))
      (min_le_min le_rfl (add_le_add (Nat.cast_le.2 nm) le_rfl)) 3))
  · refine tendsto_atTop_of_eventually_const (i₀ := ⌈x⌉₊) fun n hn => ?_
    have := Nat.ceil_le.1 hn
    rw [min_eq_left (by linarith), ← ENNReal.ofReal_mul (sq_nonneg x)]
    congr 1; ring

lemma en_mom {δ a b : ℝ} {φ : ℝ → ℝ} (δ0 : 0 < δ) (h1 : δ ≤ b) (h2 : b ≤ a) (h3 : a + b ≤ 1 - δ) (p : Pr a b φ) {q : ℝ}
    (q1 : 1 ≤ q) (q5 : q ≤ 5) : ∫⁻ x, ENNReal.ofReal (x ^ q) ∂(dens φ) ≤ ENNReal.ofReal (1 + 64 * (128 ^ δ⁻¹) ^ 4) := by
  rw [ENNReal.ofReal_add zero_le_one (by positivity), ENNReal.ofReal_one, ← env_mom_one p]
  refine le_trans ?_ (add_le_add le_rfl (en_five δ0 h1 h2 h3 p))
  rw [← lintegral_add_left (by fun_prop)]
  refine lintegral_mono_ae (p.wp.pos.mono fun x hx => ?_)
  rw [← ENNReal.ofReal_add hx.le (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  have h5 := pow_nonneg hx.le 5
  rcases le_total x 1 with c | c
  · have := rpow_le_rpow_of_exponent_ge hx c q1
    rw [rpow_one] at this; linarith
  · have := rpow_le_rpow_of_exponent_le c q5
    rw [show x ^ (5:ℝ) = x ^ 5 by exact_mod_cast rpow_natCast x 5] at this; linarith

/-! ### small and large sizes, from `P ≤ 1` and `Q ≤ 1` -/
lemma en_min {a b i j X : ℝ} {ν : Measure ℝ} (hb : 0 < b) (hab : b ≤ a) (hs : a + b < 1) (P : WP a b ν)
    (h : (i = b ∧ j = a) ∨ (i = a ∧ j = b)) (X0 : 0 < X) :
    ∫⁻ x, ENNReal.ofReal (min (x / X) 1 * x ^ j) ∂ν ≤ ENNReal.ofReal (2 * X ^ (-i)) := by
  have s : exp (-log X) = X⁻¹ := by rw [exp_neg, exp_log X0]
  have L := (adm_le hb hab hs P (-log X)).le_one hb (by linarith) (hb.trans_le hab)
  have T : Tr ν j (exp (-log X)) ≤ X ^ (-i) := by
    have g : ∀ k T, exp (-(k * -log X)) * T ≤ 1 → T ≤ X ^ (-k) := fun k T h => by
      have h := mul_le_mul_of_nonneg_left h (exp_pos (k * -log X)).le
      rw [← mul_assoc, ← exp_add, add_neg_cancel, exp_zero, one_mul, mul_one] at h
      rwa [rpow_def_of_pos X0, show log X * -k = k * -log X by ring]
    rcases h with ⟨e, e'⟩ | ⟨e, e'⟩ <;> rw [e, e']
    exacts [g _ _ L.1, g _ _ L.2]
  have ij : HasMom ν (1 + j) := by
    rcases h with ⟨-, e⟩ | ⟨-, e⟩ <;> rw [e] <;> exact moments_pos hb hab hs P (by linarith) (by linarith)
  have I := ra_tr_int P.pos (exp_pos (-log X)).le ij
  refine (lintegral_mono_ae (g := fun x => ENNReal.ofReal (2 * (k0 (exp (-log X) * x) * x ^ j))) (P.pos.mono fun x hx =>
    ENNReal.ofReal_le_ofReal ?_)).trans ?_
  · rw [s, inv_mul_eq_div, ← mul_assoc]
    refine mul_le_mul_of_nonneg_right ?_ (rpow_nonneg hx.le _)
    have v0 : 0 < x / X := div_pos hx X0
    set v := x / X
    have E : exp (-v) ≤ 1 / (1 + v) := by
      rw [exp_neg, ← one_div]
      exact one_div_le_one_div_of_le (by linarith) (by linarith [add_one_le_exp v])
    unfold k0
    rcases le_total v 1 with c | c
    · have : 1 / (1 + v) ≤ 1 - v / 2 := by
        rw [div_le_iff₀ (by linarith)]; nlinarith [mul_nonneg v0.le (sub_nonneg.2 c)]
      linarith [min_le_left v 1]
    · have : 1 / (1 + v) ≤ 1 / 2 := one_div_le_one_div_of_le two_pos (by linarith)
      linarith [min_le_right v 1]
  · rw [← ofReal_integral_eq_lintegral_ofReal (I.const_mul 2) (P.pos.mono fun x hx =>
      mul_nonneg zero_le_two (mul_nonneg (k0_nonneg (mul_nonneg (exp_pos _).le hx.le)) (rpow_nonneg hx.le _))), integral_const_mul]
    exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left T zero_le_two)

/-- what the absorption argument uses about one ordered pair of exponents -/
structure Tails (i j W : ℝ) (ν : Measure ℝ) : Prop where
  lo : ∀ X, 0 < X → ∫⁻ x in Iic X, ENNReal.ofReal (x ^ (1 + j)) ∂ν ≤ ENNReal.ofReal (2 * X ^ (1 - i))
  hi : ∀ X, 0 < X → ∫⁻ x in Ioi X, ENNReal.ofReal (x ^ j * (1 + x) ^ 3) ∂ν ≤ ENNReal.ofReal (W * X ^ (-i))

lemma en_tails {i j D : ℝ} {ν : Measure ℝ} (pos : ∀ᵐ x ∂ν, 0 < x) (i0 : 0 ≤ i) (D0 : 0 ≤ D)
    (h : ∀ X, 0 < X → ∫⁻ x, ENNReal.ofReal (min (x / X) 1 * x ^ j) ∂ν ≤ ENNReal.ofReal (2 * X ^ (-i)))
    (m : ∫⁻ x, ENNReal.ofReal (x ^ (3 + j + i)) ∂ν ≤ ENNReal.ofReal D) : Tails i j (8 + 4 * D) ν := by
  refine ⟨fun X X0 => ?_, fun X X0 => ?_⟩
  · have e : ENNReal.ofReal X * ENNReal.ofReal (2 * X ^ (-i)) = ENNReal.ofReal (2 * X ^ (1 - i)) := by
      rw [← ENNReal.ofReal_mul X0.le, show 1 - i = 1 + -i by ring, rpow_add X0, rpow_one]; congr 1; ring
    refine le_trans ?_ ((mul_le_mul' le_rfl (h X X0)).trans_eq e)
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine (lintegral_mono_ae ((ae_restrict_iff' measurableSet_Iic).2 (pos.mono fun x hx hm => ?_))).trans
      (setLIntegral_le_lintegral _ _)
    rw [← ENNReal.ofReal_mul X0.le, min_eq_left ((div_le_one X0).2 hm), rpow_add hx, rpow_one]
    exact ENNReal.ofReal_le_ofReal (le_of_eq (by field_simp))
  · have q := rpow_nonneg X0.le (-i)
    have e : ENNReal.ofReal 4 * ENNReal.ofReal (2 * X ^ (-i)) + ENNReal.ofReal (4 * X ^ (-i)) * ENNReal.ofReal D
        = ENNReal.ofReal ((8 + 4 * D) * X ^ (-i)) := by
      rw [← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_add (by positivity)
        (by positivity)]
      congr 1; ring
    refine le_trans ?_ ((add_le_add (mul_le_mul' le_rfl (h X X0)) (mul_le_mul' le_rfl m)).trans_eq e)
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
      ← lintegral_add_left (by fun_prop)]
    refine (lintegral_mono_ae ((ae_restrict_iff' measurableSet_Ioi).2 (pos.mono fun x hx hm => ?_))).trans
      (setLIntegral_le_lintegral _ _)
    have hm : X < x := hm
    have xj := rpow_nonneg hx.le j
    have xi := rpow_nonneg hx.le i
    rw [min_eq_right ((one_le_div X0).2 hm.le), one_mul, rpow_add hx, rpow_add hx, ← ENNReal.ofReal_mul (by positivity),
      ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_add (by positivity) (by positivity),
      show x ^ (3:ℝ) = x ^ 3 by exact_mod_cast rpow_natCast x 3]
    refine ENNReal.ofReal_le_ofReal ?_
    have o : 1 ≤ X ^ (-i) * x ^ i := by
      rw [rpow_neg X0.le, inv_mul_eq_div, one_le_div (rpow_pos_of_pos X0 _)]; exact rpow_le_rpow X0.le hm.le i0
    have c : (1 + x) ^ 3 ≤ 4 * (1 + x ^ 3) := by
      linarith [mul_nonneg (sq_nonneg (1 - x)) (by linarith : 0 ≤ 1 + x),
        show 4 * (1 + x ^ 3) - (1 + x) ^ 3 = 3 * ((1 - x) ^ 2 * (1 + x)) by ring]
    have h1 := mul_le_mul_of_nonneg_left c xj
    have h2 := mul_le_mul_of_nonneg_left o (mul_nonneg xj (pow_nonneg hx.le 3))
    linarith

/-! ### the flux equation almost everywhere -/
lemma en_ite {α : Type} [MeasurableSpace α] {f g h : α → ℝ} {F : α → ℝ≥0∞} (mf : Measurable f) (mg : Measurable g)
    (mh : Measurable h) (mF : Measurable F) : Measurable fun q => if f q < g q ∧ g q < h q then F q else 0 :=
  Measurable.ite ((measurableSet_lt mf mg).inter (measurableSet_lt mg mh)) mF measurable_const

lemma en_ite' {α : Type} [MeasurableSpace α] {f g h u v : α → ℝ} {F : α → ℝ≥0∞} (mf : Measurable f) (mg : Measurable g)
    (mh : Measurable h) (mu : Measurable u) (mv : Measurable v) (mF : Measurable F) :
    Measurable fun q => if (f q < g q ∧ g q < h q) ∧ u q ≤ v q then F q else 0 :=
  Measurable.ite (((measurableSet_lt mf mg).inter (measurableSet_lt mg mh)).inter (measurableSet_le mu mv)) mF measurable_const

lemma en_flux {a b : ℝ} {φ : ℝ → ℝ} (p : Pr a b φ) : ∀ᵐ t ∂volume.restrict (Ioi 0),
    ENNReal.ofReal (t ^ 2) * ENNReal.ofReal (φ t) = ∫⁻ y, ∫⁻ z,
      (if y < t ∧ t < y + z then ENNReal.ofReal (y * kernel a b y z) else 0) ∂(dens φ) ∂(dens φ) := by
  have := p.wp.sfin
  have mφ := p.meas
  set ν := dens φ with hν
  set V : ℝ → ℝ × ℝ → ℝ≥0∞ := fun t q => if q.1 < t ∧ t < q.1 + q.2 then ENNReal.ofReal (q.1 * kernel a b q.1 q.2) else 0 with hV
  have mV : Measurable (Function.uncurry V) := show Measurable fun q : ℝ × ℝ × ℝ =>
      if q.2.1 < q.1 ∧ q.1 < q.2.1 + q.2.2 then ENNReal.ofReal (q.2.1 * kernel a b q.2.1 q.2.2) else 0 from
    en_ite measurable_snd.fst measurable_fst (measurable_snd.fst.add measurable_snd.snd) (by unfold kernel; fun_prop)
  have e : ∀ t, ∫⁻ q, V t q ∂(ν.prod ν) = ∫⁻ y, ∫⁻ z, V t (y, z) ∂ν ∂ν := fun t =>
    lintegral_prod _ (mV.comp measurable_prodMk_left).aemeasurable
  have mG : Measurable fun t => ∫⁻ y, ∫⁻ z, V t (y, z) ∂ν ∂ν := by
    simp only [← e]; exact mV.lintegral_prod_right'
  refine ae_eq_of_forall_setLIntegral_eq_of_sigmaFinite (by fun_prop) mG fun S mS _ => ?_
  rw [Measure.restrict_restrict mS]
  have mA : MeasurableSet (S ∩ Ioi (0:ℝ)) := mS.inter measurableSet_Ioi
  set A := S ∩ Ioi (0:ℝ) with hA
  have W := p.wp.weak (A.indicator fun _ => 1) (measurable_const.indicator mA)
  have L : ∫⁻ x, ENNReal.ofReal (x ^ 2) * A.indicator (fun _ => 1) x ∂ν
      = ∫⁻ t in A, ENNReal.ofReal (t ^ 2) * ENNReal.ofReal (φ t) := by
    have s := setLIntegral_indicator (μ := volume) (t := Ioi (0:ℝ)) mA fun t => ENNReal.ofReal (t ^ 2) * ENNReal.ofReal (φ t)
    rw [inter_eq_left.2 (inter_subset_right : A ⊆ Ioi 0)] at s
    refine ((env_dens_lint mφ (F := fun x => ENNReal.ofReal (x ^ 2) * A.indicator (fun _ => 1) x)
      ((by fun_prop : Measurable fun x : ℝ => ENNReal.ofReal (x ^ 2)).mul (measurable_const.indicator mA))).trans
      (lintegral_congr fun x => ?_)).trans s
    by_cases h : x ∈ A
    · rw [indicator_of_mem h, indicator_of_mem h, mul_one, mul_comm]
    · rw [indicator_of_notMem h, indicator_of_notMem h, mul_zero, mul_zero]
  refine L.symm.trans (W.trans ?_)
  have R : ∫⁻ t in A, (∫⁻ y, ∫⁻ z, V t (y, z) ∂ν ∂ν) = ∫⁻ y, ∫⁻ z, (∫⁻ t in A, V t (y, z)) ∂ν ∂ν := by
    simp only [← e]
    exact (lintegral_lintegral_swap (μ := volume.restrict A) (ν := ν.prod ν) (f := V) mV.aemeasurable).trans
      (lintegral_prod (fun q => ∫⁻ t in A, V t q) (Measurable.lintegral_prod_left' mV).aemeasurable)
  refine Eq.trans ?_ R.symm
  refine lintegral_congr fun y => lintegral_congr fun z => ?_
  have v : (fun t => V t (y, z)) = (Ioo y (y + z)).indicator fun _ => ENNReal.ofReal (y * kernel a b y z) := funext fun t => by
    by_cases h : y < t ∧ t < y + z
    · rw [indicator_of_mem (show t ∈ Ioo y (y + z) from h)]; exact if_pos h
    · rw [indicator_of_notMem (show t ∉ Ioo y (y + z) from h)]; exact if_neg h
  rw [v, setLIntegral_indicator measurableSet_Ioo, setLIntegral_indicator mA, setLIntegral_const, setLIntegral_const, one_mul,
    inter_comm]

/-! ### the near part of the flux as an operator with small row and column sums -/
def ek (i j θ t y z : ℝ) : ℝ≥0∞ :=
  if (y < t ∧ t < y + z) ∧ 2 * z ≤ θ * t then ENNReal.ofReal (16 * (t ^ (i - 1) * z ^ j)) else 0

lemma ek_meas (i j θ : ℝ) : Measurable fun q : (ℝ × ℝ) × ℝ => ek i j θ q.1.1 q.1.2 q.2 :=
  en_ite' (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop)

lemma en_sum {i j θ W x : ℝ} {ν : Measure ℝ} [SFinite ν] (pos : ∀ᵐ x ∂ν, 0 < x) (T : Tails i j W ν) (x0 : 0 < x) (θ0 : 0 < θ)
    (hθ : 32 * θ ^ (1 - i) ≤ 1 / 4) {c : ℝ → ℝ} (mc : Measurable c) {k : ℝ → ℝ → ℝ≥0∞}
    (hk : ∀ s > 0, ∀ z > 0, k s z ≤ if (c z < s ∧ s < c z + z) ∧ z ≤ θ * x then ENNReal.ofReal (16 * (x ^ (i - 1) * z ^ j)) else 0) :
    ∫⁻ s in Ioi 0, ∫⁻ z, k s z ∂ν ≤ ENNReal.ofReal (1 / 4) := by
  refine (setLIntegral_mono' measurableSet_Ioi fun s hs => lintegral_mono_ae (pos.mono fun z hz => hk s hs z hz)).trans
    ((setLIntegral_le_lintegral _ _).trans ?_)
  rw [lintegral_lintegral_swap (f := fun s z => if (c z < s ∧ s < c z + z) ∧ z ≤ θ * x then
      ENNReal.ofReal (16 * (x ^ (i - 1) * z ^ j)) else 0) (Measurable.aemeasurable (show Measurable fun q : ℝ × ℝ =>
      if (c q.2 < q.1 ∧ q.1 < c q.2 + q.2) ∧ q.2 ≤ θ * x then ENNReal.ofReal (16 * (x ^ (i - 1) * q.2 ^ j)) else 0 from
    en_ite' (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop)))]
  have xi := rpow_nonneg x0.le (i - 1)
  have e : ENNReal.ofReal (16 * x ^ (i - 1)) * ENNReal.ofReal (2 * (θ * x) ^ (1 - i)) ≤ ENNReal.ofReal (1 / 4) := by
    rw [← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal (le_of_eq_of_le ?_ hθ)
    have : x ^ (i - 1) * x ^ (1 - i) = 1 := by rw [← rpow_add x0, show i - 1 + (1 - i) = 0 by ring, rpow_zero]
    rw [mul_rpow θ0.le x0.le]; linear_combination 32 * θ ^ (1 - i) * this
  refine le_trans ?_ ((mul_le_mul' le_rfl (T.lo _ (mul_pos θ0 x0))).trans e)
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, ← lintegral_indicator measurableSet_Iic]
  refine lintegral_mono_ae (pos.mono fun z hz => ?_)
  by_cases h : z ≤ θ * x
  · rw [indicator_of_mem (show z ∈ Iic (θ * x) from h)]
    have v : (fun s => if (c z < s ∧ s < c z + z) ∧ z ≤ θ * x then ENNReal.ofReal (16 * (x ^ (i - 1) * z ^ j)) else 0)
        = (Ioo (c z) (c z + z)).indicator fun _ => ENNReal.ofReal (16 * (x ^ (i - 1) * z ^ j)) := funext fun s => by
      by_cases q : c z < s ∧ s < c z + z
      · rw [if_pos ⟨q, h⟩, indicator_of_mem (show s ∈ Ioo _ _ from q)]
      · rw [if_neg fun l => q l.1, indicator_of_notMem (show s ∉ Ioo _ _ from q)]
    have zj := rpow_nonneg hz.le j
    rw [v, lintegral_indicator_const measurableSet_Ioo, Real.volume_Ioo, add_sub_cancel_left, ← ENNReal.ofReal_mul (by positivity),
      ← ENNReal.ofReal_mul (by positivity), rpow_add hz, rpow_one]
    exact ENNReal.ofReal_le_ofReal (le_of_eq (by ring))
  · simp [h]

lemma ek_row {i j θ W t : ℝ} {ν : Measure ℝ} [SFinite ν] (pos : ∀ᵐ x ∂ν, 0 < x) (T : Tails i j W ν) (t0 : 0 < t) (θ0 : 0 < θ)
    (hθ : 32 * θ ^ (1 - i) ≤ 1 / 4) : ∫⁻ y in Ioi 0, ∫⁻ z, ek i j θ t y z ∂ν ≤ ENNReal.ofReal (1 / 4) := by
  refine en_sum pos T t0 θ0 hθ (c := fun z => t - z) (by fun_prop) fun y _ z _ => ?_
  have := mul_pos θ0 t0
  unfold ek
  split_ifs with h h'
  · exact le_rfl
  · exact absurd ⟨⟨by linarith [h.1.2], by linarith [h.1.1]⟩, by linarith [h.2]⟩ h'
  · exact zero_le
  · exact le_rfl

lemma ek_col {i j θ W y : ℝ} {ν : Measure ℝ} [SFinite ν] (pos : ∀ᵐ x ∂ν, 0 < x) (T : Tails i j W ν) (y0 : 0 < y) (θ0 : 0 < θ)
    (θ1 : θ ≤ 1) (i1 : i ≤ 1) (hθ : 32 * θ ^ (1 - i) ≤ 1 / 4) :
    ∫⁻ t in Ioi 0, ∫⁻ z, ek i j θ t y z ∂ν ≤ ENNReal.ofReal (1 / 4) := by
  refine en_sum pos T y0 θ0 hθ (c := fun _ => y) (by fun_prop) fun t t0 z z0 => ?_
  unfold ek
  split_ifs with h h'
  · exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
      (rpow_le_rpow_of_nonpos y0 h.1.1.le (by linarith)) (rpow_nonneg z0.le _)) (by norm_num))
  · have h1 := mul_le_mul_of_nonneg_right θ1 (show (0:ℝ) ≤ t from le_of_lt t0)
    have h2 := mul_le_mul_of_nonneg_left (show t ≤ 2 * y by linarith [h.1.2, h.2]) θ0.le
    exact absurd ⟨h.1, by linarith [h.2]⟩ h'
  · exact zero_le
  · exact le_rfl

lemma en_piece {i j θ W t : ℝ} {ν : Measure ℝ} (pos : ∀ᵐ x ∂ν, 0 < x) (T : Tails i j W ν) (T' : Tails j i W ν) (W0 : 0 ≤ W)
    (i0 : 0 ≤ i) (i1 : i ≤ 1) (j0 : 0 ≤ j) (j1 : j ≤ 1) (t0 : 0 < t) (θ0 : 0 < θ) (θ1 : θ ≤ 1) :
    ENNReal.ofReal (t ^ (i + j - 1) * (1 + t) ^ 3) * ∫⁻ y, ∫⁻ z,
        (if y < t ∧ t < y + z then ENNReal.ofReal (y ^ (1 + i) * z ^ j) else 0) ∂ν ∂ν
      ≤ ENNReal.ofReal (2 * W * (2 / θ) ^ 4)
        + ∫⁻ y, (∫⁻ z, ek i j θ t y z ∂ν) * ENNReal.ofReal (y ^ (1 + (i + j)) * (1 + y) ^ 3) ∂ν := by
  have tl := rpow_nonneg t0.le (i + j - 1)
  have θ2 : 1 ≤ 2 / θ := (one_le_div θ0).2 (by linarith)
  set A : ℝ → ℝ≥0∞ := (Iic t).indicator fun y => ENNReal.ofReal (y ^ (1 + i)) with hA
  set B : ℝ → ℝ≥0∞ := (Ioi (θ * t / 2)).indicator fun z =>
    ENNReal.ofReal (t ^ (i + j - 1) * (2 / θ) ^ 3) * ENNReal.ofReal (z ^ j * (1 + z) ^ 3) with hB
  have mA : Measurable A := Measurable.indicator (by fun_prop) measurableSet_Iic
  have mB : Measurable B := Measurable.indicator (by fun_prop) measurableSet_Ioi
  have pt : ∀ y z : ℝ, 0 < y → 0 < z → ENNReal.ofReal (t ^ (i + j - 1) * (1 + t) ^ 3) *
      (if y < t ∧ t < y + z then ENNReal.ofReal (y ^ (1 + i) * z ^ j) else 0)
      ≤ A y * B z + ek i j θ t y z * ENNReal.ofReal (y ^ (1 + (i + j)) * (1 + y) ^ 3) := by
    intro y z y0 z0
    by_cases h : y < t ∧ t < y + z
    swap
    · rw [if_neg h, mul_zero]; exact zero_le
    have yi := rpow_nonneg y0.le (1 + i)
    have zj := rpow_nonneg z0.le j
    rw [if_pos h, ← ENNReal.ofReal_mul (by positivity)]
    by_cases q : 2 * z ≤ θ * t
    · refine le_trans ?_ le_add_self
      have ti := rpow_nonneg t0.le (i - 1)
      have ty : t ≤ 2 * y := by linarith [h.2, mul_le_mul_of_nonneg_right θ1 t0.le]
      rw [ek, if_pos ⟨h, q⟩, ← ENNReal.ofReal_mul (by positivity)]
      refine ENNReal.ofReal_le_ofReal ?_
      have c1 : t ^ j ≤ 2 * y ^ j := by
        refine (rpow_le_rpow t0.le ty j0).trans ?_
        rw [mul_rpow zero_le_two y0.le]
        exact mul_le_mul_of_nonneg_right ((rpow_le_rpow_of_exponent_le one_le_two j1).trans_eq (rpow_one 2)) (rpow_nonneg y0.le _)
      have c2 := pow_le_pow_left₀ (by linarith : 0 ≤ 1 + t) (by linarith : 1 + t ≤ 2 * (1 + y)) 3
      have m := mul_le_mul_of_nonneg_left (mul_le_mul c1 c2 (by positivity) (by positivity))
        (mul_nonneg (mul_nonneg ti yi) zj)
      rw [show i + j - 1 = i - 1 + j by ring, rpow_add t0, ← add_assoc, rpow_add y0 (1 + i)]
      refine (le_of_eq (by ring)).trans (m.trans_eq (by ring))
    · refine le_trans ?_ le_self_add
      have q' := not_le.1 q
      rw [hA, hB, indicator_of_mem (show y ∈ Iic t from h.1.le), indicator_of_mem (show z ∈ Ioi (θ * t / 2) from
        show θ * t / 2 < z by linarith), ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
      refine ENNReal.ofReal_le_ofReal ?_
      have c : 1 + t ≤ 2 / θ * (1 + z) := by rw [div_mul_eq_mul_div, le_div_iff₀ θ0]; linarith
      have m := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by linarith : 0 ≤ 1 + t) c 3) (mul_nonneg (mul_nonneg tl yi) zj)
      refine (le_of_eq (by ring)).trans (m.trans_eq (by ring))
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  have e2 : ∀ y, ∫⁻ z, (A y * B z + ek i j θ t y z * ENNReal.ofReal (y ^ (1 + (i + j)) * (1 + y) ^ 3)) ∂ν
      = A y * (∫⁻ z, B z ∂ν) + (∫⁻ z, ek i j θ t y z ∂ν) * ENNReal.ofReal (y ^ (1 + (i + j)) * (1 + y) ^ 3) := fun y => by
    rw [lintegral_add_left (mB.const_mul _), lintegral_const_mul _ mB, lintegral_mul_const' _ _ ENNReal.ofReal_ne_top]
  refine (lintegral_mono_ae (g := fun y => A y * (∫⁻ z, B z ∂ν) + (∫⁻ z, ek i j θ t y z ∂ν) *
    ENNReal.ofReal (y ^ (1 + (i + j)) * (1 + y) ^ 3)) (pos.mono fun y y0 => ?_)).trans (le_of_eq_of_le (lintegral_add_left (mA.mul_const _) _) ?_)
  · refine le_of_le_of_eq ?_ (e2 y)
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    exact lintegral_mono_ae (pos.mono fun z z0 => pt y z y0 z0)
  refine add_le_add ?_ le_rfl
  rw [lintegral_mul_const _ mA, hA, hB, lintegral_indicator measurableSet_Iic, lintegral_indicator measurableSet_Ioi,
    lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine (mul_le_mul' (T'.lo t t0) (mul_le_mul' le_rfl (T.hi _ (by positivity)))).trans ?_
  rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  have t1 : t ^ (1 - j) * (t ^ (i + j - 1) * t ^ (-i)) = 1 := by
    rw [← rpow_add t0, ← rpow_add t0, show 1 - j + (i + j - 1 + -i) = 0 by ring, rpow_zero]
  have S : (θ * t / 2) ^ (-i) = (2 / θ) ^ i * t ^ (-i) := by
    rw [show θ * t / 2 = (2 / θ)⁻¹ * t by field_simp, mul_rpow (by positivity) t0.le, rpow_neg (by positivity),
      inv_rpow (by positivity), inv_inv]
  have U : (2 / θ) ^ i ≤ 2 / θ := (rpow_le_rpow_of_exponent_le θ2 i1).trans_eq (rpow_one _)
  have m := mul_le_mul_of_nonneg_left U (by positivity : 0 ≤ 2 * W * (2 / θ) ^ 3)
  rw [S]
  refine le_of_eq_of_le ?_ (m.trans_eq (by ring))
  linear_combination (2 * W * (2 / θ) ^ 3 * (2 / θ) ^ i) * t1

/-- one constant bounds `t^(1+a+b) (1+t)^3 φ(t)` for all profiles with exponents `δ`-inside the triangle -/
theorem env_uni {δ : ℝ} (δ0 : 0 < δ) : ∃ C, 0 ≤ C ∧ ∀ a b : ℝ, δ ≤ b → b ≤ a → a + b ≤ 1 - δ →
    ∀ φ, Pr a b φ → ∀ᵐ t ∂volume.restrict (Ioi 0), t ^ (1 + (a + b)) * (1 + t) ^ 3 * φ t ≤ C := by
  set X : ℝ := 128 ^ δ⁻¹ with hX
  have X1 : 1 ≤ X := one_le_rpow (by norm_num) (inv_nonneg.2 δ0.le)
  have X0 : 0 < X := by linarith
  set D := 1 + 64 * X ^ 4 with hD
  have D0 : 0 ≤ D := by positivity
  set W := 8 + 4 * D with hW
  have W0 : 0 ≤ W := by positivity
  set θ := X⁻¹ with hθ
  have θ0 : 0 < θ := inv_pos.2 X0
  have θ1 : θ ≤ 1 := inv_le_one_of_one_le₀ X1
  set C0 := 2 * W * (2 / θ) ^ 4 with hC0
  have C00 : 0 ≤ C0 := by positivity
  refine ⟨2 * (C0 + C0), by positivity, fun a b h1 h2 h3 φ p => ?_⟩
  have b0 : 0 < b := by linarith
  have := p.wp.sfin
  have pos := p.wp.pos
  have mφ := p.meas
  have M := fun q q1 q5 => en_mom δ0 h1 h2 h3 p (q := q) q1 q5
  have Ta : Tails a b W (dens φ) := en_tails pos (by linarith) D0 (fun Y Y0 => en_min b0 h2 (by linarith) p.wp (.inr ⟨rfl, rfl⟩) Y0)
    (M _ (by linarith) (by linarith))
  have Tb : Tails b a W (dens φ) := en_tails pos b0.le D0 (fun Y Y0 => en_min b0 h2 (by linarith) p.wp (.inl ⟨rfl, rfl⟩) Y0)
    (M _ (by linarith) (by linarith))
  have small : ∀ i, i ≤ 1 - δ → 32 * θ ^ (1 - i) ≤ 1 / 4 := fun i hi => by
    have h := rpow_le_rpow_of_exponent_ge θ0 θ1 (by linarith : δ ≤ 1 - i)
    have e : θ ^ δ = 1 / 128 := by
      rw [hθ, inv_rpow X0.le, hX, ← rpow_mul (by norm_num), inv_mul_cancel₀ δ0.ne', rpow_one, one_div]
    linarith
  have sa := small a (by linarith)
  have sb := small b (by linarith)
  have quarter : ENNReal.ofReal (1 / 4) + ENNReal.ofReal (1 / 4) = 2⁻¹ := by
    rw [← ENNReal.ofReal_add (by norm_num) (by norm_num), show (1:ℝ) / 4 + 1 / 4 = 2⁻¹ by norm_num,
      ENNReal.ofReal_inv_of_pos two_pos, ENNReal.ofReal_ofNat]
  set Ka : ℝ → ℝ → ℝ≥0∞ := fun t y => ∫⁻ z, ek a b θ t y z ∂(dens φ) with hKa
  set Kb : ℝ → ℝ → ℝ≥0∞ := fun t y => ∫⁻ z, ek b a θ t y z ∂(dens φ) with hKb
  have mKa : Measurable (Function.uncurry Ka) := (ek_meas a b θ).lintegral_prod_right'
  have mKb : Measurable (Function.uncurry Kb) := (ek_meas b a θ).lintegral_prod_right'
  set w : ℝ → ℝ≥0∞ := fun t => ENNReal.ofReal (t ^ (1 + (a + b)) * (1 + t) ^ 3) with hw
  have mw : Measurable w := by fun_prop
  have mf : Measurable fun t => ENNReal.ofReal (φ t) * w t := by fun_prop
  have back : ∀ K : ℝ → ℝ≥0∞, Measurable K → ∫⁻ y, K y * w y ∂(dens φ) = ∫⁻ y in Ioi 0, K y * (ENNReal.ofReal (φ y) * w y) :=
    fun K mK => (env_dens_lint mφ (F := fun y => K y * w y) (mK.mul mw)).trans (lintegral_congr fun y => mul_left_comm _ _ _)
  have main := schur (μ := volume.restrict (Ioi 0)) (k := fun t y => Ka t y + Kb t y) (f := fun t => ENNReal.ofReal (φ t) * w t)
    (C := ENNReal.ofReal C0 + ENNReal.ofReal C0) (mKa.add mKb) mf ?_ ?_ ?_ ?_
  · filter_upwards [main, ae_restrict_mem measurableSet_Ioi] with t ht (t0 : 0 < t)
    simp only [hw] at ht
    rw [← ENNReal.ofReal_add C00 C00, ← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_mul zero_le_two,
      ← ENNReal.ofReal_mul (p.nn t), ENNReal.ofReal_le_ofReal_iff (by positivity)] at ht
    linarith
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t (t0 : 0 < t)
    refine (lintegral_add_left (mKa.comp measurable_prodMk_left) _).trans_le ?_
    rw [← quarter]
    exact add_le_add (ek_row pos Ta t0 θ0 sa) (ek_row pos Tb t0 θ0 sb)
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with y (y0 : 0 < y)
    refine (lintegral_add_left (mKa.comp measurable_prodMk_right) _).trans_le ?_
    rw [← quarter]
    exact add_le_add (ek_col pos Ta y0 θ0 θ1 (by linarith) sa) (ek_col pos Tb y0 θ0 θ1 (by linarith) sb)
  · filter_upwards [en_flux p, ae_restrict_mem measurableSet_Ioi] with t ht (t0 : 0 < t)
    have A := en_piece pos Ta Tb W0 (by linarith) (by linarith) b0.le (by linarith) t0 θ0 θ1
    have B := en_piece pos Tb Ta W0 b0.le (by linarith) (by linarith) (by linarith) t0 θ0 θ1
    rw [add_comm b a] at B
    have tl := rpow_nonneg t0.le (a + b - 1)
    have e : ENNReal.ofReal (φ t) * w t = ENNReal.ofReal (t ^ (a + b - 1) * (1 + t) ^ 3) * (ENNReal.ofReal (t ^ 2) * ENNReal.ofReal (φ t)) := by
      simp only [hw]
      rw [← mul_assoc, ← ENNReal.ofReal_mul (p := t ^ (a + b - 1) * (1 + t) ^ 3) (by positivity), mul_comm (ENNReal.ofReal (φ t))]
      congr 2
      rw [show 1 + (a + b) = a + b - 1 + 2 by ring, rpow_add t0, rpow_two]; ring
    have s : ∫⁻ y, ∫⁻ z, (if y < t ∧ t < y + z then ENNReal.ofReal (y * kernel a b y z) else 0) ∂(dens φ) ∂(dens φ)
        = ∫⁻ y, ∫⁻ z, (if y < t ∧ t < y + z then ENNReal.ofReal (y ^ (1 + a) * z ^ b) else 0) ∂(dens φ) ∂(dens φ)
          + ∫⁻ y, ∫⁻ z, (if y < t ∧ t < y + z then ENNReal.ofReal (y ^ (1 + b) * z ^ a) else 0) ∂(dens φ) ∂(dens φ) := by
      have m : ∀ i j : ℝ, Measurable fun q : ℝ × ℝ => if q.1 < t ∧ t < q.1 + q.2 then ENNReal.ofReal (q.1 ^ (1 + i) * q.2 ^ j) else 0 :=
        fun i j => en_ite (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop)
      refine Eq.trans ?_ (lintegral_add_left (m a b).lintegral_prod_right' _)
      refine lintegral_congr_ae (pos.mono fun y y0 => ?_)
      refine Eq.trans ?_ (lintegral_add_left ((m a b).comp measurable_prodMk_left) _)
      refine lintegral_congr_ae (pos.mono fun z z0 => ?_)
      show (if y < t ∧ t < y + z then ENNReal.ofReal (y * kernel a b y z) else 0)
        = (if y < t ∧ t < y + z then ENNReal.ofReal (y ^ (1 + a) * z ^ b) else 0)
          + if y < t ∧ t < y + z then ENNReal.ofReal (y ^ (1 + b) * z ^ a) else 0
      split_ifs
      · rw [← ENNReal.ofReal_add (by positivity) (by positivity), kernel, rpow_add y0, rpow_add y0, rpow_one]
        congr 1; ring
      · rw [add_zero]
    rw [e, ht, s, mul_add]
    refine (add_le_add A B).trans_eq ?_
    simp only [add_mul]
    have a1 := (lintegral_add_left (μ := volume.restrict (Ioi 0)) (f := fun y => Ka t y * (ENNReal.ofReal (φ y) * w y))
      ((mKa.comp measurable_prodMk_left).mul mf) fun y => Kb t y * (ENNReal.ofReal (φ y) * w y)).trans
      (congrArg₂ (· + ·) (back (Ka t) (mKa.comp measurable_prodMk_left)).symm (back (Kb t) (mKb.comp measurable_prodMk_left)).symm)
    exact (add_add_add_comm _ _ _ _).trans (congrArg (ENNReal.ofReal C0 + ENNReal.ofReal C0 + ·) a1.symm)
  · have e := back (fun _ => 1) measurable_const
    simp only [one_mul] at e
    refine e ▸ ne_top_of_le_ne_top (ENNReal.mul_ne_top (ENNReal.ofReal_ne_top (r := 4)) (ENNReal.add_ne_top.2
      ⟨ne_top_of_le_ne_top ENNReal.ofReal_ne_top (M (1 + (a + b)) (by linarith) (by linarith)),
      ne_top_of_le_ne_top ENNReal.ofReal_ne_top (M (1 + (a + b) + 3) (by linarith) (by linarith))⟩)) ?_
    rw [← lintegral_add_left (by fun_prop), ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine lintegral_mono_ae (pos.mono fun x hx => ?_)
    have q := rpow_nonneg hx.le (1 + (a + b))
    simp only [hw]
    rw [rpow_add hx (1 + (a + b)) 3, show x ^ (3:ℝ) = x ^ 3 by exact_mod_cast rpow_natCast x 3,
      ← ENNReal.ofReal_add q (by positivity), ← ENNReal.ofReal_mul (by norm_num)]
    refine ENNReal.ofReal_le_ofReal ?_
    have h := mul_le_mul_of_nonneg_left (show (1 + x) ^ 3 ≤ 4 * (1 + x ^ 3) by
      linarith [mul_nonneg (sq_nonneg (1 - x)) (by linarith : 0 ≤ 1 + x),
        show 4 * (1 + x ^ 3) - (1 + x) ^ 3 = 3 * ((1 - x) ^ 2 * (1 + x)) by ring]) q
    linarith
end
end Smol1
