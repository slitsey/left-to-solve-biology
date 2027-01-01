import Pos.EnvBound1

/-! Shell bounds and the weighted bound `G ≤ C`. -/
open MeasureTheory Set Filter Topology Real Bio.smoluchowski_self_similar_uniqueness
open scoped ENNReal
namespace Smol1
noncomputable section

/-! ### integrals of powers -/
theorem env_int_tail {j d : ℝ} (j0 : 0 < j) (d0 : 0 < d) :
    ∫⁻ r in Ioi d, ENNReal.ofReal (r ^ (-1 - j)) = ENNReal.ofReal (d ^ (-j) / j) := by
  rw [← ofReal_integral_eq_lintegral_ofReal (integrableOn_Ioi_rpow_of_lt (by linarith) d0)
    ((ae_restrict_mem measurableSet_Ioi).mono fun r (hr : d < r) => rpow_nonneg (d0.trans hr).le _),
    integral_Ioi_rpow_of_lt (by linarith) d0, show -1 - j + 1 = -j by ring, neg_div_neg_eq]

theorem env_int_end {a η : ℝ} (a1 : a < 1) (η0 : 0 < η) :
    ∫⁻ s in Ioo (1 - η) 1, ENNReal.ofReal ((1 - s) ^ (-a)) = ENNReal.ofReal (η ^ (1 - a) / (1 - a)) := by
  have i0 : IntervalIntegrable (fun x : ℝ => x ^ (-a)) volume 0 η :=
    intervalIntegral.intervalIntegrable_rpow' (by linarith)
  have i1 : IntervalIntegrable (fun s : ℝ => (1 - s) ^ (-a)) volume (1 - η) 1 := by
    simpa using (i0.comp_sub_left 1).symm
  have v : (∫ s in (1 - η)..1, (1 - s) ^ (-a)) = η ^ (1 - a) / (1 - a) := by
    rw [intervalIntegral.integral_comp_sub_left (fun x : ℝ => x ^ (-a)), sub_self, sub_sub_cancel,
      integral_rpow (Or.inl (by linarith)), show -a + 1 = 1 - a by ring, zero_rpow (by linarith), sub_zero]
  rw [← v, intervalIntegral.integral_of_le (by linarith), setLIntegral_congr Ioo_ae_eq_Ioc,
    ← ofReal_integral_eq_lintegral_ofReal ((intervalIntegrable_iff_integrableOn_Ioc_of_le (by linarith)).1 i1)
      ((ae_restrict_mem measurableSet_Ioc).mono fun s hs => rpow_nonneg (by linarith [hs.2]) _)]

/-- the dyadic constant -/
def Sd (δ : ℝ) : ℝ := (1 - (2:ℝ) ^ (-δ))⁻¹

theorem env_Sd {δ : ℝ} (δ0 : 0 < δ) : 0 < Sd δ ∧
    ∑' k : ℕ, ENNReal.ofReal (((2:ℝ) ^ (-δ)) ^ k) = ENNReal.ofReal (Sd δ) := by
  have h1 : (2:ℝ) ^ (-δ) < 1 := rpow_lt_one_of_one_lt_of_neg one_lt_two (by linarith)
  have h0 : (0:ℝ) ≤ 2 ^ (-δ) := (rpow_pos_of_pos two_pos _).le
  refine ⟨inv_pos.2 (by linarith), ?_⟩
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun k => pow_nonneg h0 k) (summable_geometric_of_lt_one h0 h1),
    tsum_geometric_of_lt_one h0 h1, Sd]

/-- `∫_X^{2X} g ≤ A X` for every `X > 0` -/
def Shell (A : ℝ) (g : ℝ → ℝ≥0∞) : Prop := ∀ X, 0 < X → ∫⁻ x in Ioc X (2 * X), g x ≤ ENNReal.ofReal (A * X)

theorem env_dyad {A δ t Y : ℝ} {g : ℝ → ℝ≥0∞} (mg : Measurable g) (sh : Shell A g) (t0 : 0 < t) (Y0 : 0 < Y) :
    ∫⁻ r in Ioc Y (2 * Y), g (t * r) ≤ ENNReal.ofReal (A * Y) := by
  have e : (fun r => t * r) ⁻¹' Ioc (t * Y) (2 * (t * Y)) = Ioc Y (2 * Y) := by
    ext r
    simp only [mem_preimage, mem_Ioc]
    rw [mul_lt_mul_iff_right₀ t0, show 2 * (t * Y) = t * (2 * Y) by ring, mul_le_mul_iff_right₀ t0]
  have h := sh (t * Y) (mul_pos t0 Y0)
  rw [env_scale t0 _ g mg measurableSet_Ioc, e, show A * (t * Y) = t * (A * Y) by ring,
    ENNReal.ofReal_mul t0.le] at h
  exact (ENNReal.mul_le_mul_iff_right (ENNReal.ofReal_pos.2 t0).ne' ENNReal.ofReal_ne_top).1 h

theorem env_tail {A δ j t d : ℝ} {g : ℝ → ℝ≥0∞} (mg : Measurable g) (sh : Shell A g) (A0 : 0 ≤ A) (δ0 : 0 < δ)
    (δj : δ ≤ j) (t0 : 0 < t) (d0 : 0 < d) :
    ∫⁻ r in Ioi d, ENNReal.ofReal (r ^ (-1 - j)) * g (t * r) ≤ ENNReal.ofReal (A * d ^ (-j) * Sd δ) := by
  have U : Ioi d ⊆ ⋃ k : ℕ, Ioc (2 ^ k * d) (2 * (2 ^ k * d)) := fun r (hr : d < r) => by
    obtain ⟨n, hn1, hn2⟩ := exists_mem_Ioc_zpow (x := r / d) (y := (2:ℝ)) (div_pos (d0.trans hr) d0) one_lt_two
    have n0 : 0 ≤ n := by
      by_contra hc
      have : (2:ℝ) ^ (n + 1) ≤ 2 ^ (0:ℤ) := zpow_le_zpow_right₀ one_le_two (by omega)
      rw [zpow_zero] at this
      exact absurd (hn2.trans this) (not_le.2 ((one_lt_div d0).2 hr))
    obtain ⟨k, rfl⟩ := Int.eq_ofNat_of_zero_le n0
    refine mem_iUnion.2 ⟨k, ?_, ?_⟩
    · rw [zpow_natCast, lt_div_iff₀ d0] at hn1; exact hn1
    · rw [zpow_add_one₀ two_ne_zero, zpow_natCast, div_le_iff₀ d0] at hn2; linarith
  refine (lintegral_mono_set U).trans ((lintegral_iUnion_le _ _).trans ?_)
  have C0 : 0 ≤ A * d ^ (-j) := mul_nonneg A0 (rpow_nonneg d0.le _)
  rw [ENNReal.ofReal_mul C0, ← (env_Sd δ0).2, ← ENNReal.tsum_mul_left]
  refine ENNReal.tsum_le_tsum fun k => ?_
  set Y := 2 ^ k * d with hY
  have Y0 : 0 < Y := by positivity
  have h1 : ∫⁻ r in Ioc Y (2 * Y), ENNReal.ofReal (r ^ (-1 - j)) * g (t * r)
      ≤ ENNReal.ofReal (Y ^ (-1 - j)) * ENNReal.ofReal (A * Y) := by
    refine le_trans ?_ (mul_le_mul' le_rfl (env_dyad (δ := δ) mg sh t0 Y0))
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    exact setLIntegral_mono' measurableSet_Ioc fun r hr => mul_le_mul'
      (ENNReal.ofReal_le_ofReal (rpow_le_rpow_of_nonpos Y0 hr.1.le (by linarith))) le_rfl
  refine h1.trans ?_
  rw [← ENNReal.ofReal_mul (rpow_nonneg Y0.le _), ← ENNReal.ofReal_mul C0]
  refine ENNReal.ofReal_le_ofReal ?_
  have e : Y ^ (-1 - j) * (A * Y) = A * d ^ (-j) * ((2:ℝ) ^ (-j)) ^ k := by
    have : Y ^ (-1 - j) * Y = Y ^ (-j) := by
      rw [← rpow_add_one Y0.ne']; ring_nf
    rw [mul_left_comm, this, hY, mul_rpow (by positivity) d0.le, ← rpow_natCast (2:ℝ) k,
      ← rpow_natCast ((2:ℝ) ^ (-j)) k, ← rpow_mul zero_le_two, ← rpow_mul zero_le_two, mul_comm (-j)]
    ring
  rw [e]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (rpow_nonneg zero_le_two _)
    (rpow_le_rpow_of_exponent_le one_le_two (by linarith)) k) C0

theorem env_head {A δ a t : ℝ} {g : ℝ → ℝ≥0∞} (mg : Measurable g) (sh : Shell A g) (A0 : 0 ≤ A) (δ0 : 0 < δ)
    (a0 : 0 ≤ a) (δa : δ ≤ 1 - a) (t0 : 0 < t) :
    ∫⁻ s in Ioo 0 1, ENNReal.ofReal (s ^ (-a)) * g (t * s) ≤ ENNReal.ofReal (A * Sd δ) := by
  have U : Ioo (0:ℝ) 1 ⊆ ⋃ k : ℕ, Ioc ((1 / 2) ^ (k + 1)) (2 * (1 / 2) ^ (k + 1)) := fun s hs => by
    obtain ⟨k, hk1, hk2⟩ := exists_nat_pow_near_of_lt_one hs.1 hs.2.le (by norm_num : (0:ℝ) < 1 / 2) (by norm_num)
    exact mem_iUnion.2 ⟨k, hk1, hk2.trans_eq (by rw [pow_succ]; ring)⟩
  refine (lintegral_mono_set U).trans ((lintegral_iUnion_le _ _).trans ?_)
  rw [ENNReal.ofReal_mul A0, ← (env_Sd δ0).2, ← ENNReal.tsum_mul_left]
  refine ENNReal.tsum_le_tsum fun k => ?_
  set Y : ℝ := (1 / 2) ^ (k + 1) with hY
  have Y0 : 0 < Y := by positivity
  have h1 : ∫⁻ s in Ioc Y (2 * Y), ENNReal.ofReal (s ^ (-a)) * g (t * s)
      ≤ ENNReal.ofReal (Y ^ (-a)) * ENNReal.ofReal (A * Y) := by
    refine le_trans ?_ (mul_le_mul' le_rfl (env_dyad (δ := δ) mg sh t0 Y0))
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    exact setLIntegral_mono' measurableSet_Ioc fun r hr => mul_le_mul'
      (ENNReal.ofReal_le_ofReal (rpow_le_rpow_of_nonpos Y0 hr.1.le (by linarith))) le_rfl
  refine h1.trans ?_
  rw [← ENNReal.ofReal_mul (rpow_nonneg Y0.le _), ← ENNReal.ofReal_mul A0]
  refine ENNReal.ofReal_le_ofReal ?_
  have e : Y ^ (-a) * (A * Y) = A * Y ^ (1 - a) := by
    rw [show (1:ℝ) - a = -a + 1 by ring, rpow_add_one Y0.ne']; ring
  rw [e]
  refine mul_le_mul_of_nonneg_left ?_ A0
  have half : (1 / 2 : ℝ) = 2 ^ (-1 : ℝ) := by rw [rpow_neg_one]; norm_num
  rw [hY, ← rpow_natCast (1 / 2 : ℝ) (k + 1), ← rpow_natCast ((2:ℝ) ^ (-δ)) k, half, ← rpow_mul zero_le_two,
    ← rpow_mul zero_le_two, ← rpow_mul zero_le_two]
  refine rpow_le_rpow_of_exponent_le one_le_two ?_
  push_cast
  have k0 : (0:ℝ) ≤ k := Nat.cast_nonneg k
  nlinarith [mul_le_mul_of_nonneg_right δa (show (0:ℝ) ≤ k + 1 by positivity)]

/-! ### shells of the weighted profile -/
def GqE (a b : ℝ) (φ : ℝ → ℝ) (t : ℝ) : ℝ≥0∞ := ENNReal.ofReal ((1 + t) ^ 3) * gq a b φ t

theorem env_Gq_meas {a b : ℝ} {φ : ℝ → ℝ} (m : Measurable φ) : Measurable (GqE a b φ) := by
  unfold GqE gq; fun_prop

/-- `∫_R^{2R} φ ≤ 2 R^{-a-b}`, from the product identity -/
theorem env_phi_shell {δ a b : ℝ} {φ : ℝ → ℝ} (δ0 : 0 < δ) (h1 : δ ≤ b) (h2 : b ≤ a) (h3 : a + b ≤ 1 - δ)
    (p : Pr a b φ) (ia : HasMom (dens φ) (1 + a)) (ib : HasMom (dens φ) (1 + b)) {R : ℝ} (R0 : 0 < R) :
    ∫⁻ x in Ioc R (2 * R), ENNReal.ofReal (φ x) ≤ ENNReal.ofReal (2 * R ^ (-a - b)) := by
  set ν := dens φ with hν
  have P := p.wp
  have a0 : 0 < a := by linarith
  have b0 : 0 < b := by linarith
  set s := R⁻¹ with hs
  have s0 : 0 < s := inv_pos.2 R0
  have ex : ∀ x, 0 < x → 0 < 1 - exp (-(s * x)) ∧ 1 - exp (-(s * x)) ≤ s * x ∧ 1 - exp (-(s * x)) ≤ 1 := by
    intro x x0
    have sx := mul_pos s0 x0
    refine ⟨by linarith [exp_lt_one_iff.2 (neg_neg_of_pos sx)], by linarith [add_one_le_exp (-(s * x))],
      by linarith [exp_pos (-(s * x))]⟩
  have iTr : ∀ j, HasMom ν (1 + j) → Integrable (fun x => (1 - exp (-(s * x))) * x ^ j) ν := by
    intro j ij
    refine Integrable.mono' (ij.const_mul s) (by fun_prop) (P.pos.mono fun x hx => ?_)
    have e := ex x hx
    rw [norm_of_nonneg (mul_nonneg e.1.le (rpow_nonneg hx.le _)), rpow_add hx, rpow_one, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right e.2.1 (rpow_nonneg hx.le _)
  have J : ∀ x, 0 < x → 0 ≤ 1 - (1 + s * x) * exp (-(s * x)) ∧
      1 - (1 + s * x) * exp (-(s * x)) ≤ s ^ a * ((1 - exp (-(s * x))) * x ^ a) := by
    intro x x0
    have sx := mul_pos s0 x0
    have e := ex x x0
    have n : 0 ≤ 1 - (1 + s * x) * exp (-(s * x)) := by
      have h := mul_le_mul_of_nonneg_right (add_one_le_exp (s * x)) (exp_pos (-(s * x))).le
      rw [← exp_add, add_neg_cancel, exp_zero, add_comm] at h
      linarith
    have le1 : 1 - (1 + s * x) * exp (-(s * x)) ≤ 1 - exp (-(s * x)) := by
      nlinarith [mul_pos sx (exp_pos (-(s * x)))]
    have le2 : 1 - (1 + s * x) * exp (-(s * x)) ≤ (s * x) * (1 - exp (-(s * x))) := by
      nlinarith [e.2.1]
    refine ⟨n, ?_⟩
    rw [show s ^ a * ((1 - exp (-(s * x))) * x ^ a) = (1 - exp (-(s * x))) * (s * x) ^ a by
      rw [mul_rpow s0.le x0.le]; ring]
    rcases le_total (s * x) 1 with q | q
    · have : s * x ≤ (s * x) ^ a := by
        simpa using rpow_le_rpow_of_exponent_ge sx q (show a ≤ 1 by linarith)
      exact le2.trans (mul_le_mul_of_nonneg_right this e.1.le) |>.trans_eq (mul_comm _ _)
    · exact le1.trans (le_mul_of_one_le_left e.1.le (one_le_rpow q a0.le)) |>.trans_eq (mul_comm _ _)
  have iE : Integrable (fun x => 1 - (1 + s * x) * exp (-(s * x))) ν := by
    have i1 : Integrable (fun x => x) ν := by simpa only [HasMom, rpow_one] using P.i1
    refine Integrable.mono' (i1.const_mul s) (by fun_prop) (P.pos.mono fun x hx => ?_)
    rw [norm_of_nonneg (J x hx).1]
    have e := ex x hx
    have : 0 ≤ (s * x) * exp (-(s * x)) := mul_nonneg (mul_pos s0 hx).le (exp_pos _).le
    nlinarith [e.2.1]
  have T : Tr ν a s * Tr ν b s ≤ s ^ a * Tr ν a s := by
    rw [← transform_eq P ia ib s0, Ef, Tr, ← integral_const_mul]
    exact integral_mono_ae iE ((iTr a ia).const_mul _) (P.pos.mono fun x hx => (J x hx).2)
  have Ta : 0 < Tr ν a s :=
    ra_int_pos P (iTr a ia) fun x hx => mul_pos (ex x hx).1 (rpow_pos_of_pos hx _)
  have Tb : Tr ν b s ≤ s ^ a := le_of_mul_le_mul_left (T.trans_eq (mul_comm _ _)) Ta
  have c0 : 0 < R ^ b / 2 := by positivity
  have low : ENNReal.ofReal (R ^ b / 2) * ∫⁻ x in Ioc R (2 * R), ENNReal.ofReal (φ x)
      ≤ ENNReal.ofReal (Tr ν b s) := by
    rw [Tr, ofReal_integral_eq_lintegral_ofReal (iTr b ib)
      (P.pos.mono fun x hx => mul_nonneg (ex x hx).1.le (rpow_nonneg hx.le _)),
      hν, env_dens_lint p.meas (by fun_prop), ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine (setLIntegral_mono' measurableSet_Ioc fun x hx => ?_).trans (lintegral_mono_set
      (show Ioc R (2 * R) ⊆ Ioi 0 from fun x hx => R0.trans hx.1))
    rw [mul_comm]
    refine mul_le_mul' le_rfl (ENNReal.ofReal_le_ofReal ?_)
    have sx : 1 ≤ s * x := by rw [hs, inv_mul_eq_div, one_le_div R0]; exact hx.1.le
    have half : 1 / 2 ≤ 1 - exp (-(s * x)) := by
      have : exp (-(s * x)) ≤ exp (-1) := exp_le_exp.2 (by linarith)
      linarith [exp_neg_one_lt_half]
    calc R ^ b / 2 = 1 / 2 * R ^ b := by ring
      _ ≤ (1 - exp (-(s * x))) * x ^ b :=
        mul_le_mul half (rpow_le_rpow R0.le hx.1.le b0.le) (rpow_nonneg R0.le _) (by linarith)
  have h := low.trans (ENNReal.ofReal_le_ofReal Tb)
  have e : s ^ a = R ^ b / 2 * (2 * R ^ (-a - b)) := by
    rw [hs, inv_rpow R0.le, ← rpow_neg R0.le, show -a = b + (-a - b) by ring, rpow_add R0]; ring
  rw [e, ENNReal.ofReal_mul c0.le] at h
  exact (ENNReal.mul_le_mul_iff_right (ENNReal.ofReal_pos.2 c0).ne' ENNReal.ofReal_ne_top).1 h

/-- uniform shell bound for `G = (1+x)^3 x^(1+a+b) φ` -/
theorem env_shell {δ : ℝ} (δ0 : 0 < δ) : ∃ A, 0 < A ∧ ∀ a b : ℝ, δ ≤ b → b ≤ a → a + b ≤ 1 - δ →
    ∀ φ, Pr a b φ → Shell A (GqE a b φ) := by
  obtain ⟨D, D0, hD⟩ := env_mom δ0 4
  refine ⟨216 + 16 * D, by positivity, fun a b h1 h2 h3 φ p X X0 => ?_⟩
  have P := p.wp
  have a0 : 0 ≤ a := by linarith
  have mom : ∀ q, 1 ≤ q → q ≤ 4 → HasMom (dens φ) q := fun q q1 q4 => by
    rw [mom_int_iff P]
    exact ne_top_of_le_ne_top ENNReal.ofReal_ne_top (hD a b h1 h2 h3 φ p q q1 q4)
  unfold GqE gq
  have pos : ∀ x ∈ Ioc X (2 * X), 0 < x := fun x hx => X0.trans hx.1
  have split : ∀ x ∈ Ioc X (2 * X), ENNReal.ofReal ((1 + x) ^ 3) * ENNReal.ofReal (x ^ (1 + a + b) * φ x)
      = ENNReal.ofReal ((1 + x) ^ 3 * x ^ (1 + a + b)) * ENNReal.ofReal (φ x) := fun x hx => by
    have x0 := pos x hx
    rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity), mul_assoc]
  rw [setLIntegral_congr_fun measurableSet_Ioc split]
  rcases le_total X 1 with q | q
  · have sh := env_phi_shell δ0 h1 h2 h3 p (mom _ (by linarith) (by linarith)) (mom _ (by linarith) (by linarith)) X0
    have le : ∀ x ∈ Ioc X (2 * X), ENNReal.ofReal ((1 + x) ^ 3 * x ^ (1 + a + b)) * ENNReal.ofReal (φ x)
        ≤ ENNReal.ofReal (27 * (4 * X ^ (1 + a + b))) * ENNReal.ofReal (φ x) := fun x hx => by
      have x0 := pos x hx
      refine mul_le_mul' (ENNReal.ofReal_le_ofReal ?_) le_rfl
      refine mul_le_mul ?_ ?_ (rpow_nonneg x0.le _) (by norm_num)
      · exact (pow_le_pow_left₀ (by linarith) (show 1 + x ≤ 3 by linarith [hx.2]) 3).trans_eq (by norm_num)
      · refine (rpow_le_rpow x0.le hx.2 (by linarith)).trans ?_
        rw [mul_rpow zero_le_two X0.le]
        refine mul_le_mul_of_nonneg_right ?_ (rpow_nonneg X0.le _)
        exact (rpow_le_rpow_of_exponent_le one_le_two (show 1 + a + b ≤ 2 by linarith)).trans_eq (by norm_num)
    refine (setLIntegral_mono' measurableSet_Ioc le).trans ?_
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine (mul_le_mul' le_rfl sh).trans ?_
    rw [← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    have e : X ^ (1 + a + b) * X ^ (-a - b) = X := by
      rw [← rpow_add X0, show 1 + a + b + (-a - b) = 1 by ring, rpow_one]
    calc 27 * (4 * X ^ (1 + a + b)) * (2 * X ^ (-a - b)) = 216 * (X ^ (1 + a + b) * X ^ (-a - b)) := by ring
      _ = 216 * X := by rw [e]
      _ ≤ (216 + 16 * D) * X := by nlinarith
  · have le : ∀ x ∈ Ioc X (2 * X), ENNReal.ofReal ((1 + x) ^ 3 * x ^ (1 + a + b)) * ENNReal.ofReal (φ x)
        ≤ ENNReal.ofReal (16 * X) * (ENNReal.ofReal (φ x) * ENNReal.ofReal (x ^ (4:ℝ))) := fun x hx => by
      have x0 := pos x hx
      have x1 : 1 ≤ x := q.trans hx.1.le
      rw [mul_comm (ENNReal.ofReal (φ x)), ← mul_assoc, ← ENNReal.ofReal_mul (show (0:ℝ) ≤ 16 * X by positivity)]
      refine mul_le_mul' (ENNReal.ofReal_le_ofReal ?_) le_rfl
      have c : (1 + x) ^ 3 ≤ 8 * x ^ 3 := by
        refine (pow_le_pow_left₀ (by linarith) (show 1 + x ≤ 2 * x by linarith) 3).trans_eq (by ring)
      have e : x ^ (1 + a + b) ≤ x ^ 2 := by
        rw [← rpow_natCast x 2]
        exact rpow_le_rpow_of_exponent_le x1 (by push_cast; linarith)
      have f : x ^ (4:ℝ) = x ^ 4 := by rw [← rpow_natCast x 4]; norm_num
      rw [f]
      refine (mul_le_mul c e (rpow_nonneg x0.le _) (by positivity)).trans ?_
      calc 8 * x ^ 3 * x ^ 2 = 8 * x * x ^ 4 := by ring
        _ ≤ 16 * X * x ^ 4 := mul_le_mul_of_nonneg_right (by linarith [hx.2]) (by positivity)
    refine (setLIntegral_mono' measurableSet_Ioc le).trans ?_
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    have m4 := hD a b h1 h2 h3 φ p 4 (by norm_num) le_rfl
    rw [env_dens_lint p.meas (by fun_prop)] at m4
    refine (mul_le_mul' le_rfl ((lintegral_mono_set (show Ioc X (2 * X) ⊆ Ioi 0 from pos)).trans m4)).trans ?_
    rw [← ENNReal.ofReal_mul (by positivity)]
    exact ENNReal.ofReal_le_ofReal (by nlinarith)

end
end Smol1
