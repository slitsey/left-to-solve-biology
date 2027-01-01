import Pos.Continuation2
/-! Nonvanishing of the symbol of the linear equations. -/
open MeasureTheory Set Filter Topology Real Complex
namespace Smol1
noncomputable section

lemma cn_coef0 {k : ℝ} (k0 : 0 < k) (i : ℕ) : 0 ≤ Ring.choose (k + i - 1) i := by
  have h := Ring.factorial_nsmul_multichoose_eq_ascPochhammer k i
  rw [Ring.multichoose_eq, Polynomial.ascPochhammer_smeval_eq_eval, nsmul_eq_mul] at h
  have p := ascPochhammer_pos i k k0
  rw [← h] at p
  exact (pos_of_mul_pos_right p (Nat.cast_nonneg _)).le

lemma cn_coef {k x : ℝ} (x0 : 0 < x) (x1 : x < 1) :
    HasSum (fun i : ℕ => Ring.choose (k + i - 1) i * x ^ i) ((1 - x) ^ (-k)) := by
  have h := (one_div_one_sub_rpow_hasFPowerSeriesOnBall_zero k).hasSum (y := x)
    (by rw [Metric.mem_eball, edist_dist, Real.dist_eq, sub_zero, abs_of_pos x0, ← ENNReal.ofReal_one]
        exact (ENNReal.ofReal_lt_ofReal_iff one_pos).2 x1)
  rw [zero_add, one_div, ← rpow_neg (by linarith : 0 ≤ 1 - x)] at h
  have h' : HasSum (fun i : ℕ => x ^ i * Ring.choose (k + i - 1) i) ((1 - x) ^ (-k)) := by
    simpa [FormalMultilinearSeries.ofScalars_apply_eq, smul_eq_mul] using h
  exact h'.congr_fun fun i => mul_comm _ _

lemma cn_series {j k : ℝ} (j1 : j < 1) (k0 : 0 < k) (k1 : k < 1) (z : ℂ) (z0 : z.re = 0) :
    HasSum (fun i : ℕ => ((Ring.choose (k + i - 1) i : ℝ) : ℂ) / (((1 - j + i : ℝ)) + z))
      (betaIntegral ((1 - j : ℝ) + z) (1 - k : ℝ)) := by
  set c : ℕ → ℝ := fun i => Ring.choose (k + i - 1) i with hc
  have c0 : ∀ i, 0 ≤ c i := fun i => cn_coef0 k0 i
  set μ := volume.restrict (Ioo (0:ℝ) 1) with hμ
  set F : ℕ → ℝ → ℂ := fun i x => (c i : ℂ) * (x:ℂ) ^ ((i:ℂ) - j + z) with hF
  have re : ∀ i : ℕ, ((i:ℂ) - j + z).re = i - j := fun i => by simp [z0]
  have gt : ∀ i : ℕ, -1 < ((i:ℂ) - j + z).re := fun i => by
    rw [re]; have : (0:ℝ) ≤ i := Nat.cast_nonneg _; linarith
  have ii : ∀ (r : ℂ), -1 < r.re → IntegrableOn (fun x : ℝ => (x:ℂ) ^ r) (Ioo 0 1) := fun r hr => by
    have := intervalIntegral.intervalIntegrable_cpow' (a := 0) (b := 1) hr
    exact ((intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).1 this).mono_set Ioo_subset_Ioc_self
  have Fi : ∀ i, Integrable (F i) μ := fun i => (ii _ (gt i)).const_mul _
  have val : ∀ i, ∫ x, F i x ∂μ = (c i : ℂ) / (((1 - j + i : ℝ)) + z) := fun i => by
    simp only [hF, hμ]
    rw [integral_const_mul, ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le zero_le_one,
      integral_cpow (Or.inl (gt i))]
    have : (i:ℂ) - j + z + 1 ≠ 0 := fun e => by
      have := congrArg Complex.re e; rw [add_re, re] at this; simp at this
      have : (0:ℝ) ≤ i := Nat.cast_nonneg _; linarith
    rw [ofReal_one, one_cpow, ofReal_zero, zero_cpow this, sub_zero, mul_one_div]
    push_cast; ring
  have nF : ∀ i, ∀ x ∈ Ioo (0:ℝ) 1, ‖F i x‖ = c i * x ^ ((i:ℝ) - j) := fun i x hx => by
    simp only [hF]
    rw [norm_mul, norm_cpow_eq_rpow_re_of_pos hx.1, re, Complex.norm_of_nonneg (c0 i)]
  have ri : ∀ i : ℕ, IntegrableOn (fun x : ℝ => c i * x ^ ((i:ℝ) - j)) (Ioo 0 1) := fun i =>
    ((Fi i).norm).congr ((ae_restrict_mem measurableSet_Ioo).mono fun x hx => nF i x hx)
  have sum : ∀ x ∈ Ioo (0:ℝ) 1, HasSum (fun i : ℕ => c i * x ^ ((i:ℝ) - j)) (x ^ (-j) * (1 - x) ^ (-k)) := by
    intro x hx
    refine ((cn_coef (k := k) hx.1 hx.2).mul_left (x ^ (-j))).congr_fun fun i => ?_
    rw [sub_eq_neg_add, rpow_add hx.1, rpow_natCast]; simp only [hc]; ring
  have maj : IntegrableOn (fun x : ℝ => x ^ (-j) * (1 - x) ^ (-k)) (Ioo 0 1) := by
    have := (betaIntegral_convergent (u := ((1 - j : ℝ):ℂ)) (v := ((1 - k : ℝ):ℂ)) (by simp; linarith) (by simp; linarith)).norm
    refine (((intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).1 this).mono_set Ioo_subset_Ioc_self).congr
      ((ae_restrict_mem measurableSet_Ioo).mono fun x hx => ?_)
    have y : 0 < 1 - x := by linarith [hx.2]
    try dsimp only
    rw [show (1:ℂ) - x = ((1 - x : ℝ):ℂ) by push_cast; ring, norm_mul, norm_cpow_eq_rpow_re_of_pos hx.1,
      norm_cpow_eq_rpow_re_of_pos y]
    congr 1 <;> congr 1 <;> simp
  have summ : Summable (fun i => ∫ x, ‖F i x‖ ∂μ) := by
    refine summable_of_sum_range_le (c := ∫ x in Ioo (0:ℝ) 1, x ^ (-j) * (1 - x) ^ (-k))
      (fun i => integral_nonneg fun _ => norm_nonneg _) (fun n => ?_)
    rw [← integral_finsetSum _ (fun i _ => (Fi i).norm)]
    refine integral_mono_ae (integrable_finsetSum _ (fun i _ => (Fi i).norm)) maj
      ((ae_restrict_mem measurableSet_Ioo).mono fun x hx => ?_)
    try dsimp only
    rw [Finset.sum_congr rfl fun i _ => nF i x hx]
    exact sum_le_hasSum _ (fun i _ => mul_nonneg (c0 i) (rpow_nonneg hx.1.le _)) (sum x hx)
  have H := hasSum_integral_of_summable_integral_norm Fi summ
  simp only [val] at H
  have e : ∫ x, ∑' i, F i x ∂μ = betaIntegral ((1 - j : ℝ) + z) (1 - k : ℝ) := by
    unfold betaIntegral
    rw [intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo, hμ]
    refine setIntegral_congr_fun measurableSet_Ioo fun x hx => ?_
    have y : 0 < 1 - x := by linarith [hx.2]
    have X : (x:ℂ) ≠ 0 := ofReal_ne_zero.2 hx.1.ne'
    have s : HasSum (fun i => F i x) ((x:ℂ) ^ (z - j) * (((1 - x) ^ (-k) : ℝ) : ℂ)) := by
      refine (((cn_coef (k := k) hx.1 hx.2).mapL ofRealCLM).mul_left ((x:ℂ) ^ (z - j))).congr_fun fun i => ?_
      simp only [hF, hc, ofRealCLM_apply]
      rw [show (i:ℂ) - j + z = (z - j) + i by ring, cpow_add _ _ X, cpow_natCast]
      push_cast; ring
    try dsimp only
    rw [s.tsum_eq, ofReal_cpow y.le]
    congr 1
    · congr 1; push_cast; ring
    · push_cast; congr 1; ring
  rwa [e] at H

lemma cn_Z_norm {l : ℝ} (l0 : 0 < l) (l1 : l < 1) (z : ℂ) (z0 : z.re = 0) : ‖cZ l z‖ ≤ 1 := by
  have re : (2 - (l:ℂ) + z).re = 2 - l := by simp [z0]
  have G : ‖Complex.Gamma (2 - l + z)‖ ≤ Real.Gamma (2 - l) := by
    rw [Complex.Gamma_eq_integral (by rw [re]; linarith), Real.Gamma_eq_integral (by linarith)]
    unfold Complex.GammaIntegral
    refine (norm_integral_le_integral_norm _).trans_eq (setIntegral_congr_fun measurableSet_Ioi fun x (hx : 0 < x) => ?_)
    try dsimp only
    rw [norm_mul, Complex.norm_of_nonneg (Real.exp_pos _).le, norm_cpow_eq_rpow_re_of_pos hx, sub_re, re, one_re]
  have d : l ≤ ‖(l:ℂ) - z‖ := by
    have := Complex.re_le_norm ((l:ℂ) - z)
    simpa [z0] using this
  have Gp : 0 < Real.Gamma (2 - l) := Real.Gamma_pos_of_pos (by linarith)
  have e : ‖Complex.Gamma (2 - l)‖ = Real.Gamma (2 - l) := by
    rw [show (2:ℂ) - l = ((2 - l : ℝ):ℂ) by push_cast; ring, Complex.Gamma_ofReal, Complex.norm_of_nonneg Gp.le]
  unfold cZ
  rw [norm_div, norm_mul, norm_mul, e, Complex.norm_of_nonneg l0.le]
  refine div_le_one_of_le₀ ?_ (mul_nonneg (norm_nonneg _) Gp.le)
  exact mul_le_mul d G (norm_nonneg _) (norm_nonneg _)

lemma cZ_ne {l : ℝ} (l0 : 0 < l) (l1 : l < 1) (z : ℂ) (z0 : z.re = 0) : cZ l z ≠ 0 := by
  have g1 := cn_gne (s := 2 - l) (by linarith) z z0
  have g2 := cn_gne (s := 2 - l) (by linarith) 0 rfl
  push_cast at g1 g2
  rw [add_zero] at g2
  exact div_ne_zero (mul_ne_zero (ofReal_ne_zero.2 l0.ne') g1) (mul_ne_zero (cn_ne l0 z z0).1 g2)

lemma cn_half {r : ℝ} (r0 : 0 < r) (z : ℂ) (z0 : z.re = 0) : ‖(r:ℂ) / (r + z) - 1/2‖ ≤ 1/2 := by
  have n := (cn_ne r0 z z0).2
  have e : (r:ℂ) / (r + z) - 1/2 = (r - z) / (r + z) / 2 := by field_simp; ring
  have m : ‖(r:ℂ) - z‖ = ‖(r:ℂ) + z‖ := by
    have : (starRingEnd ℂ) ((r:ℂ) + z) = r - z := by apply Complex.ext <;> simp [z0]
    rw [← this, RCLike.norm_conj]
  rw [e, norm_div, norm_div, m, div_self (norm_ne_zero_iff.2 n)]
  norm_num

lemma cn_disk {j k : ℝ} (j0 : 0 < j) (k0 : 0 < k) (h : j + k < 1) (z : ℂ) (z0 : z.re = 0) :
    ‖cP j z / cZ (j + k) z - 1/2‖ ≤ 1/2 := by
  have j1 : j < 1 := by linarith
  have k1 : k < 1 := by linarith
  set l := j + k with hl
  have l0 : 0 < l := by positivity
  set c : ℕ → ℝ := fun i => Ring.choose (k + i - 1) i with hc
  have c0 : ∀ i, 0 ≤ c i := fun i => cn_coef0 k0 i
  set I0 := Real.Gamma (1 - j) * Real.Gamma (1 - k) / Real.Gamma (2 - l) with hI
  have g1 := Real.Gamma_pos_of_pos (show 0 < 1 - j by linarith)
  have g2 := Real.Gamma_pos_of_pos (show 0 < 1 - k by linarith)
  have g3 := Real.Gamma_pos_of_pos (show 0 < 2 - l by linarith)
  have I00 : 0 < I0 := by positivity
  set K := j / (l * I0) with hK
  have K0 : 0 < K := by positivity
  set r : ℕ → ℝ := fun i => 1 - j + i with hr
  have r0 : ∀ i, 0 < r i := fun i => by
    have : (0:ℝ) ≤ i := Nat.cast_nonneg _
    simp only [hr]; linarith
  have beta : ∀ w : ℂ, w.re = 0 → betaIntegral ((1 - j : ℝ) + w) (1 - k : ℝ)
      = Complex.Gamma ((1 - j : ℝ) + w) * Complex.Gamma (1 - k : ℝ) / Complex.Gamma ((2 - l : ℝ) + w) := fun w w0 => by
    have := cn_beta (s := 1 - j) (t := 1 - k) (by linarith) (by linarith) w 0 w0 rfl
    rw [add_zero] at this
    rw [this]
    congr 2
    simp only [hl]; push_cast; ring
  have S0 : HasSum (fun i => c i / r i) I0 := by
    have := cn_series (j := j) j1 k0 k1 0 rfl
    rw [beta 0 rfl] at this
    simp only [add_zero, Complex.Gamma_ofReal, ← ofReal_mul, ← ofReal_div, ← hI] at this
    exact_mod_cast this
  have S1 : HasSum (fun i => K * c i * (l / (j * r i))) 1 := by
    have := S0.mul_left (K * l / j)
    have e : K * l / j * I0 = 1 := by
      simp only [hK]; field_simp
    rw [e] at this
    exact this.congr_fun fun i => by
      have := (r0 i).ne'
      field_simp
  set w := cP j z / cZ l z with hw
  have n1 := (cn_ne j0 z z0).1
  have n2 := (cn_ne l0 z z0).1
  have e : w = K * ((l - z) / (j - z)) * betaIntegral ((1 - j : ℝ) + z) (1 - k : ℝ) := by
    have a1 := cn_gne (s := 1 - j) (by linarith) z z0
    have a2 := cn_gne (s := 2 - l) (by linarith) z z0
    rw [beta z z0, hw]
    unfold cP cZ
    simp only [hK, hI]
    have b1 : (Real.Gamma (1 - j) : ℂ) ≠ 0 := ofReal_ne_zero.2 g1.ne'
    have b2 : (Real.Gamma (1 - k) : ℂ) ≠ 0 := ofReal_ne_zero.2 g2.ne'
    have b3 : (Real.Gamma (2 - l) : ℂ) ≠ 0 := ofReal_ne_zero.2 g3.ne'
    rw [show (1:ℂ) - j = ((1 - j : ℝ):ℂ) by push_cast; ring,
      show (2:ℂ) - l = ((2 - l : ℝ):ℂ) by push_cast; ring]
    simp only [Complex.Gamma_ofReal]
    have : (j:ℂ) ≠ 0 := ofReal_ne_zero.2 j0.ne'
    have : (l:ℂ) ≠ 0 := ofReal_ne_zero.2 l0.ne'
    push_cast at a1 a2 ⊢
    field_simp
  have S2 : HasSum (fun i => (K:ℂ) * ((l - z) / (j - z)) * ((c i : ℂ) / ((r i : ℂ) + z))) w := by
    rw [e]
    exact (cn_series (j := j) j1 k0 k1 z z0).mul_left _
  have S3 := S2.sub ((ofRealCLM.hasSum S1).div_const 2)
  simp only [ofRealCLM_apply, ofReal_one] at S3
  rw [← S3.tsum_eq]
  refine tsum_of_norm_bounded (S1.div_const 2) fun i => ?_
  have ri := r0 i
  have i1 : (0:ℝ) < 1 + i := by positivity
  have n3 := (cn_ne ri z z0).2
  set α := k / (1 + i) with hα
  set γ := (1 + k + i) / (1 + i) with hγ
  have sum : α / j + γ / r i = l / (j * r i) := by
    have : 1 - j + (i:ℝ) ≠ 0 := by simpa only [hr] using ri.ne'
    simp only [hα, hγ, hr, hl]; field_simp; ring
  have pf : (l - z) / (j - z) / ((r i : ℂ) + z) = α / (j - z) + γ / ((r i : ℂ) + z) := by
    have : (1:ℂ) + i ≠ 0 := by exact_mod_cast i1.ne'
    rw [div_div, div_add_div _ _ n1 n3, eq_div_iff (mul_ne_zero n1 n3), div_mul_cancel₀ _ (mul_ne_zero n1 n3)]
    simp only [hα, hγ, hr, hl]
    push_cast
    field_simp
    ring
  have split : (K:ℂ) * ((l - z) / (j - z)) * ((c i : ℂ) / ((r i : ℂ) + z)) - ((K * c i * (l / (j * r i)) : ℝ) : ℂ) / 2
      = (K * c i : ℝ) * ((α / j : ℝ) * ((j:ℂ) / (j - z) - 1/2) + (γ / r i : ℝ) * ((r i : ℂ) / (r i + z) - 1/2)) := by
    have : (j:ℂ) ≠ 0 := ofReal_ne_zero.2 j0.ne'
    have : (r i : ℂ) ≠ 0 := ofReal_ne_zero.2 ri.ne'
    rw [← sum]
    have : (K:ℂ) * ((l - z) / (j - z)) * ((c i : ℂ) / ((r i : ℂ) + z))
        = (K * c i : ℝ) * ((l - z) / (j - z) / ((r i : ℂ) + z)) := by push_cast; ring
    rw [this, pf]
    push_cast
    field_simp
    ring
  have hj : ‖(j:ℂ) / (j - z) - 1/2‖ ≤ 1/2 := by
    have := cn_half j0 (-z) (by simp [z0])
    rwa [← sub_eq_add_neg] at this
  have α0 : 0 ≤ α / j := by positivity
  have γ0 : 0 ≤ γ / r i := by positivity
  rw [split, norm_mul, Complex.norm_of_nonneg (mul_nonneg K0.le (c0 i)), ← sum,
    show K * c i * (α / j + γ / r i) / 2 = K * c i * (α / j * (1/2) + γ / r i * (1/2)) by ring]
  refine mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans ?_) (mul_nonneg K0.le (c0 i))
  rw [norm_mul, norm_mul, Complex.norm_of_nonneg α0, Complex.norm_of_nonneg γ0]
  exact add_le_add (mul_le_mul_of_nonneg_left hj α0) (mul_le_mul_of_nonneg_left (cn_half ri z z0) γ0)

set_option maxHeartbeats 400000 in
/-- the strict positivity of the increment form -/
lemma cn_E {a b : ℝ} (a0 : 0 < a) (b0 : 0 < b) (h : a + b < 1) {ξ : ℝ} (ξ0 : ξ ≠ 0) :
    0 < ((1 - (a + b) + ξ * I) * (cBhat a b (ξ * I) 0 + cBhat a b 0 (ξ * I) - cBhat a b 0 0)
      - (1 - (a + b)) * cBhat a b (ξ * I) (-(ξ * I))).re := by
  have a1 : a < 1 := by linarith
  have b1 : b < 1 := by linarith
  set z : ℂ := ξ * I with hz
  have z0 : z.re = 0 := by simp [hz]
  have mz : (-z).re = 0 := by simp [z0]
  set hh := 1 - (a + b) with hhh
  -- the flux identity
  set G : ℂ → ℂ → ℂ := fun x y => cBc (x - a) (y - b) + cBc (x - b) (y - a) with hG
  have Fs : ∀ x y : ℂ, x.re = 0 → y.re = 0 →
      (1 - (a + b) + x + y) * (cBhat a b x y + cBhat a b y x) = -G x y := by
    intro x y x0 y0
    have ne : ∀ (w : ℂ) (s : ℝ), w.re = 0 → 0 < s → w - s ≠ 0 := fun w s w0 s0 e => by
      have := congrArg Complex.re e; simp [w0] at this; linarith
    have n3 : ∀ s : ℝ, 0 < s → x + y - s ≠ 0 := fun s s0 => ne _ s (by simp [x0, y0]) s0
    have e1 := cn_flux (a := a) (b := b) x y (ne x a x0 a0) (ne y b y0 b0)
      (by rw [← ofReal_add]; exact n3 _ (by positivity)) (by rw [x0]; linarith) (by rw [y0]; linarith)
    have e2 := cn_flux (a := b) (b := a) x y (ne x b x0 b0) (ne y a y0 a0)
      (by rw [← ofReal_add]; exact n3 _ (by positivity)) (by rw [x0]; linarith) (by rw [y0]; linarith)
    rw [add_comm (b:ℂ)] at e2
    simp only [hG, cBhat]
    linear_combination e1 + e2
  have conj2 : ∀ x y : ℂ, x.re = 0 → y.re = 0 → (starRingEnd ℂ) (cBhat a b x y) = cBhat a b (-x) (-y) := by
    intro x y x0 y0
    simp only [cBhat, map_add, cn_conj_Bh a1 b1 x y x0 y0, cn_conj_Bh b1 a1 x y x0 y0]
  set N := ((1 - (a + b) + z) * (cBhat a b z 0 + cBhat a b 0 z - cBhat a b 0 0)
      - (1 - (a + b)) * cBhat a b z (-z)).re with hN
  have hhc : (hh : ℂ) = 1 - (a + b) := by simp [hhh]
  have N2 : N = -(1/2) * (G z 0 + G (-z) 0 - G 0 0 - G z (-z)).re := by
    have f1 := Fs z 0 z0 rfl
    have f2 := Fs (-z) 0 mz rfl
    have f3 := Fs 0 0 rfl rfl
    have f4 := Fs z (-z) z0 mz
    have c1 : ((1 - (a + b) + -z) * (cBhat a b (-z) 0 + cBhat a b 0 (-z))).re
        = ((1 - (a + b) + z) * (cBhat a b z 0 + cBhat a b 0 z)).re := by
      refine cn_re_of_conj ?_
      rw [map_mul, map_add (starRingEnd ℂ) (cBhat a b z 0), conj2 z 0 z0 rfl, conj2 0 z rfl z0, neg_zero]
      congr 1
      apply Complex.ext <;> simp [z0]
    have c2 : (cBhat a b (-z) z).re = (cBhat a b z (-z)).re := by
      refine cn_re_of_conj ?_
      rw [conj2 z (-z) z0 mz, neg_neg]
    have r1 := congrArg Complex.re f1
    have r2 := congrArg Complex.re f2
    have r3 := congrArg Complex.re f3
    have r4 := congrArg Complex.re f4
    simp only [add_zero] at r1 r2 r3
    rw [add_neg_cancel_right, ← hhc] at r4
    rw [c1] at r2
    rw [neg_re, ← hhc] at r1 r2 r3
    rw [neg_re] at r4
    rw [re_ofReal_mul, add_re, c2] at r4
    rw [re_ofReal_mul, add_re] at r3
    simp only [hN, ← hhc, sub_re, add_re]
    have im0 : (cBhat a b 0 0).im = 0 := by
      have := congrArg Complex.im (conj2 0 0 rfl rfl)
      rw [neg_zero, conj_im] at this
      linarith
    have r0 : (((hh:ℂ) + z) * cBhat a b 0 0).re = hh * (cBhat a b 0 0).re := by
      rw [mul_re, im0, mul_zero, sub_zero, add_re, ofReal_re, z0, add_zero]
    rw [mul_sub, sub_re, r0, re_ofReal_mul]
    linarith
  -- cut-off integrals
  set S : ℝ → ℂ := fun u =>
      cM (z - a) (0 - b) u + cM (z - b) (0 - a) u + (cM (-z - a) (0 - b) u + cM (-z - b) (0 - a) u)
      - (cM (0 - a) (0 - b) u + cM (0 - b) (0 - a) u) - (cM (z - a) (-z - b) u + cM (z - b) (-z - a) u) with hS
  have cut : ∀ (x y : ℂ) (i j : ℝ), x.re = 0 → y.re = 0 → 0 < i → i < 1 → 0 < j → j < 1 →
      Tendsto (fun d : ℝ => (∫ u in d..(1 - d), cM (x - i) (y - j) u) + (d:ℂ) ^ (x - i) / (x - i)
        + (d:ℂ) ^ (y - j) / (y - j)) (𝓝[>] 0) (𝓝 (cBc (x - i) (y - j))) := by
    intro x y i j x0 y0 i0 i1 j0 j1
    refine cn_cut (fun e => ?_) (fun e => ?_) (by simp [x0]; linarith) (by simp [y0]; linarith)
    · have := congrArg Complex.re e; simp [x0] at this; linarith
    · have := congrArg Complex.re e; simp [y0] at this; linarith
  have lim : Tendsto (fun d : ℝ => ∫ u in d..(1 - d), S u) (𝓝[>] 0) (𝓝 (G z 0 + G (-z) 0 - G 0 0 - G z (-z))) := by
    have t := ((((cut z 0 a b z0 rfl a0 a1 b0 b1).add (cut z 0 b a z0 rfl b0 b1 a0 a1)).add
      ((cut (-z) 0 a b mz rfl a0 a1 b0 b1).add (cut (-z) 0 b a mz rfl b0 b1 a0 a1))).sub
      ((cut 0 0 a b rfl rfl a0 a1 b0 b1).add (cut 0 0 b a rfl rfl b0 b1 a0 a1))).sub
      ((cut z (-z) a b z0 mz a0 a1 b0 b1).add (cut z (-z) b a z0 mz b0 b1 a0 a1))
    refine t.congr' ?_
    filter_upwards [Ioo_mem_nhdsGT (show (0:ℝ) < 1/2 by norm_num)] with d hd
    have ii : ∀ α β : ℂ, IntervalIntegrable (cM α β) volume d (1 - d) := fun α β =>
      cn_M_int α β hd.1 (by linarith [hd.2]) (by linarith [hd.2]) (by linarith [hd.1])
    have e : ∫ u in d..(1 - d), S u = (∫ u in d..(1 - d), cM (z - a) (0 - b) u) + (∫ u in d..(1 - d), cM (z - b) (0 - a) u)
        + ((∫ u in d..(1 - d), cM (-z - a) (0 - b) u) + ∫ u in d..(1 - d), cM (-z - b) (0 - a) u)
        - ((∫ u in d..(1 - d), cM (0 - a) (0 - b) u) + ∫ u in d..(1 - d), cM (0 - b) (0 - a) u)
        - ((∫ u in d..(1 - d), cM (z - a) (-z - b) u) + ∫ u in d..(1 - d), cM (z - b) (-z - a) u) := by
      simp only [hS]
      rw [intervalIntegral.integral_sub, intervalIntegral.integral_sub, intervalIntegral.integral_add,
        intervalIntegral.integral_add, intervalIntegral.integral_add, intervalIntegral.integral_add,
        intervalIntegral.integral_add]
      all_goals repeat' first | apply IntervalIntegrable.sub | apply IntervalIntegrable.add | exact ii _ _
    rw [e]; ring
  -- real form
  set k : ℝ → ℝ := fun u => u ^ (-a - 1) * (1 - u) ^ (-b - 1) + u ^ (-b - 1) * (1 - u) ^ (-a - 1) with hk
  set f1 : ℝ → ℝ := fun u => k u * (1 - Real.cos (ξ * Real.log u)) with hf1
  set f3 : ℝ → ℝ := fun u => k u * (1 - Real.cos (ξ * (Real.log u - Real.log (1 - u)))) with hf3
  set f2 : ℝ → ℝ := fun t => (1 + t) ^ (a + b) * (t ^ (-a - 1) + t ^ (-b - 1)) * (1 - Real.cos (ξ * Real.log t)) with hf2
  have reM : ∀ (s t i j : ℝ), ∀ u ∈ Ioo (0:ℝ) 1, (cM (s * I - i) (t * I - j) u).re
      = u ^ (-i - 1) * (1 - u) ^ (-j - 1) * Real.cos (s * Real.log u + t * Real.log (1 - u)) := by
    intro s t i j u hu
    have v0 : 0 < 1 - u := by linarith [hu.2]
    have one : ∀ (s i x : ℝ), 0 < x → (x:ℂ) ^ (s * I - i - 1) = (x ^ (-i - 1) : ℝ) * Complex.exp ((s * Real.log x : ℝ) * I) := by
      intro s i x x0
      rw [cpow_def_of_ne_zero (ofReal_ne_zero.2 x0.ne'), rpow_def_of_pos x0, ofReal_exp, ← Complex.exp_add,
        ← ofReal_log x0.le]
      congr 1; push_cast; ring
    unfold cM
    rw [one s i u hu.1, one t j (1 - u) v0, mul_mul_mul_comm, ← Complex.exp_add, ← add_mul, ← ofReal_mul,
      ← ofReal_add, re_ofReal_mul, exp_ofReal_mul_I_re]
  have reS : ∀ u ∈ Ioo (0:ℝ) 1, (S u).re = -2 * f1 u + f3 u := by
    intro u hu
    have q1 : (0:ℂ) = ((0:ℝ):ℂ) * I := by simp
    have q2 : -z = ((-ξ : ℝ):ℂ) * I := by rw [hz]; push_cast; ring
    simp only [hS, add_re, sub_re]
    rw [q2, q1, hz]
    simp only [reM _ _ _ _ u hu, zero_mul, add_zero]
    rw [show -ξ * Real.log u = -(ξ * Real.log u) by ring, Real.cos_neg, Real.cos_zero,
      show ξ * Real.log u + -ξ * Real.log (1 - u) = ξ * (Real.log u - Real.log (1 - u)) by ring]
    simp only [hf1, hf3, hk]; ring
  -- integrability and symmetry
  have pw : ∀ e : ℝ, ContinuousOn (fun u : ℝ => u ^ e) (Ioo 0 1) := fun e =>
    continuousOn_id.rpow_const fun u hu => Or.inl hu.1.ne'
  have qw : ∀ e : ℝ, ContinuousOn (fun u : ℝ => (1 - u) ^ e) (Ioo 0 1) := fun e =>
    (continuousOn_const.sub continuousOn_id).rpow_const fun u hu => Or.inl (sub_ne_zero.2 (ne_of_gt hu.2))
  have ck : ContinuousOn k (Ioo 0 1) := ((pw _).mul (qw _)).add ((pw _).mul (qw _))
  have c1 : ContinuousOn f1 (Ioo 0 1) := ck.mul (continuousOn_const.sub (Real.continuous_cos.comp_continuousOn
    (continuousOn_const.mul (Real.continuousOn_log.mono fun u hu => hu.1.ne'))))
  have c3 : ContinuousOn f3 (Ioo 0 1) := ck.mul (continuousOn_const.sub (Real.continuous_cos.comp_continuousOn
    (continuousOn_const.mul ((Real.continuousOn_log.mono fun u hu => hu.1.ne').sub
      ((continuousOn_const.sub continuousOn_id).log fun u hu => ne_of_gt (sub_pos.2 hu.2))))))
  have c2 : ContinuousOn f2 (Ioi 0) := by
    have p : ∀ e : ℝ, ContinuousOn (fun u : ℝ => u ^ e) (Ioi 0) := fun e =>
      continuousOn_id.rpow_const fun u (hu : 0 < u) => Or.inl hu.ne'
    have q : ContinuousOn (fun u : ℝ => (1 + u) ^ (a + b)) (Ioi 0) :=
      (continuousOn_const.add continuousOn_id).rpow_const fun u (hu : 0 < u) => Or.inl (show (1:ℝ) + u ≠ 0 by linarith)
    exact (q.mul ((p _).add (p _))).mul (continuousOn_const.sub (Real.continuous_cos.comp_continuousOn
      (continuousOn_const.mul (Real.continuousOn_log.mono fun u (hu : 0 < u) => hu.ne'))))
  have ii : ∀ (f : ℝ → ℝ), ContinuousOn f (Ioo 0 1) → ∀ x y : ℝ, 0 < x → x < 1 → 0 < y → y < 1 →
      IntervalIntegrable f volume x y := fun f c x y x0 x1 y0 y1 =>
    (c.mono fun u hu => ⟨(lt_min x0 y0).trans_le hu.1, hu.2.trans_lt (max_lt x1 y1)⟩).intervalIntegrable
  have i2 : ∀ x y : ℝ, 0 < x → 0 < y → IntervalIntegrable f2 volume x y := fun x y x0 y0 =>
    (c2.mono fun u hu => (lt_min x0 y0).trans_le hu.1).intervalIntegrable
  have f20 : ∀ t, 0 < t → 0 ≤ f2 t := fun t t0 => by
    have := Real.cos_le_one (ξ * Real.log t)
    exact mul_nonneg (by positivity) (by linarith)
  have le : ∀ u ∈ Ioo (0:ℝ) 1, f2 u ≤ f1 u := by
    intro u hu
    have v0 : 0 < 1 - u := by linarith [hu.2]
    have cl := Real.cos_le_one (ξ * Real.log u)
    refine mul_le_mul_of_nonneg_right ?_ (by linarith)
    have key : ∀ j : ℝ, 0 ≤ j → (1 + u) ^ (a + b) ≤ (1 - u) ^ (-j - 1) := by
      intro j j0
      refine (rpow_le_rpow_of_exponent_le (by linarith [hu.1]) h.le).trans ?_
      rw [rpow_one]
      refine le_trans ?_ (rpow_le_rpow_of_exponent_ge v0 (by linarith [hu.1]) (show -j - 1 ≤ -1 by linarith))
      rw [rpow_neg_one, ← one_div, le_div_iff₀ v0]; nlinarith [sq_nonneg u]
    rw [mul_add]
    simp only [hk]
    refine add_le_add ?_ ?_ <;>
    · rw [mul_comm]
      exact mul_le_mul_of_nonneg_left (key _ (by linarith)) (rpow_nonneg hu.1.le _)
  have f10 : ∀ u ∈ Ioo (0:ℝ) 1, 0 ≤ f1 u := fun u hu => (f20 u hu.1).trans (le u hu)
  -- a fixed interval carrying positive mass
  set u1 := Real.exp (-(1 / |ξ|)) with hu1
  have ax : 0 < |ξ| := abs_pos.2 ξ0
  have u10 : 0 < u1 := Real.exp_pos _
  have u11 : u1 < 1 := Real.exp_lt_one_iff.2 (by
    have : 0 < 1 / |ξ| := by positivity
    linarith)
  set u2 := (1 + u1) / 2 with hu2
  have u12 : u1 < u2 := by linarith
  have u21 : u2 < 1 := by linarith
  have cdiff : ContinuousOn (fun u => f1 u - f2 u) (Ioo 0 1) := c1.sub (c2.mono fun u hu => hu.1)
  set m := ∫ u in u1..u2, (f1 u - f2 u) with hm
  have m0 : 0 < m := by
    have sub : Icc u1 u2 ⊆ Ioo 0 1 := fun u hu => ⟨u10.trans_le hu.1, hu.2.trans_lt u21⟩
    refine intervalIntegral.integral_pos u12 (cdiff.mono sub)
      (fun u hu => sub_nonneg.2 (le u (sub ⟨hu.1.le, hu.2⟩))) ⟨u1, left_mem_Icc.2 u12.le, ?_⟩
    have v0 : 0 < 1 - u1 := by linarith
    have cosl : Real.cos (ξ * Real.log u1) < 1 := by
      have e : Real.cos (ξ * Real.log u1) = Real.cos 1 := by
        rw [hu1, Real.log_exp, ← Real.cos_abs, abs_mul, abs_neg, abs_of_pos (by positivity : 0 < 1 / |ξ|),
          mul_one_div, div_self ax.ne']
      rw [e]
      have := Real.cos_one_le
      linarith
    have key : ∀ j : ℝ, 0 < j → (1 + u1) ^ (a + b) < (1 - u1) ^ (-j - 1) := by
      intro j j0
      refine (rpow_le_rpow_of_exponent_le (by linarith) h.le).trans_lt ?_
      rw [rpow_one]
      refine lt_of_lt_of_le ?_ (rpow_le_rpow_of_exponent_ge v0 (by linarith) (show -j - 1 ≤ -1 by linarith))
      rw [rpow_neg_one, ← one_div, lt_div_iff₀ v0]; nlinarith [mul_pos u10 u10]
    rw [sub_pos]
    refine mul_lt_mul_of_pos_right ?_ (by linarith)
    rw [mul_add]
    simp only [hk]
    refine add_lt_add ?_ ?_ <;>
    · rw [mul_comm]
      exact mul_lt_mul_of_pos_left (key _ (by assumption)) (rpow_pos_of_pos u10 _)
  have f2b : ∀ t ∈ Icc (1/2 : ℝ) 1, f2 t ≤ 32 := by
    intro t ht
    have t0 : 0 < t := lt_of_lt_of_le (by norm_num) ht.1
    have p1 : (1 + t) ^ (a + b) ≤ 2 := by
      refine (rpow_le_rpow_of_exponent_le (by linarith) h.le).trans ?_
      rw [rpow_one]; linarith [ht.2]
    have p2 : ∀ j : ℝ, 0 < j → j < 1 → t ^ (-j - 1) ≤ 4 := by
      intro j j0 j1
      refine (rpow_le_rpow_of_exponent_ge t0 ht.2 (show (-2:ℝ) ≤ -j - 1 by linarith)).trans ?_
      rw [rpow_neg t0.le, rpow_two, inv_le_comm₀ (by positivity) (by norm_num)]
      nlinarith [ht.1]
    have q := Real.neg_one_le_cos (ξ * Real.log t)
    have q' := Real.cos_le_one (ξ * Real.log t)
    have : (1 + t) ^ (a + b) * (t ^ (-a - 1) + t ^ (-b - 1)) ≤ 2 * 8 :=
      mul_le_mul p1 (by linarith [p2 a a0 a1, p2 b b0 b1])
        (add_nonneg (rpow_nonneg t0.le _) (rpow_nonneg t0.le _)) (by norm_num)
    have := mul_le_mul this (show 1 - Real.cos (ξ * Real.log t) ≤ 2 by linarith) (by linarith) (by norm_num)
    simp only [hf2]; linarith
  -- lower bound of the cut-off form
  have low : ∀ d : ℝ, 0 < d → d < 1/4 → d < u1 / 2 → d < 1 - u2 →
      m - 32 * d ≤ -(1/2) * (∫ u in d..(1 - d), S u).re := by
    intro d d0 d4 dl dr
    set e := d / (1 - d) with he
    have d1 : 0 < 1 - d := by linarith
    have e0 : 0 < e := by positivity
    have de : d ≤ e := by
      rw [he, le_div_iff₀ d1]; nlinarith only [mul_nonneg d0.le d0.le]
    have eu : e ≤ u1 := by
      rw [he, div_le_iff₀ d1]; nlinarith only [mul_le_mul_of_nonneg_left d4.le u10.le, dl, u10]
    have e1 : e < 1 := eu.trans_lt u11
    have i1 := ii f1 c1
    have i3 := ii f3 c3
    have SI : IntervalIntegrable S volume d (1 - d) := by
      have i : ∀ α β : ℂ, IntervalIntegrable (cM α β) volume d (1 - d) := fun α β =>
        cn_M_int α β d0 (by linarith) d1 (by linarith)
      simp only [hS]
      repeat' first | apply IntervalIntegrable.sub | apply IntervalIntegrable.add | exact i _ _
    have R : (∫ u in d..(1 - d), S u).re = -2 * (∫ u in d..(1 - d), f1 u) + ∫ u in d..(1 - d), f3 u := by
      have := reCLM.intervalIntegral_comp_comm SI
      simp only [reCLM_apply] at this
      rw [← this, ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_add
        ((i1 d (1 - d) d0 (by linarith) d1 (by linarith)).const_mul _) (i3 d (1 - d) d0 (by linarith) d1 (by linarith))]
      refine intervalIntegral.integral_congr fun u hu => reS u ?_
      rw [uIcc_of_le (by linarith)] at hu
      exact ⟨d0.trans_le hu.1, hu.2.trans_lt (by linarith)⟩
    have sym : ∫ u in d..(1 - d), f3 u = 2 * ∫ u in d..(1/2), f3 u := by
      rw [← intervalIntegral.integral_add_adjacent_intervals (i3 d (1/2) d0 (by linarith) (by norm_num) (by norm_num))
        (i3 (1/2) (1 - d) (by norm_num) (by norm_num) d1 (by linarith)), two_mul]
      congr 1
      have := intervalIntegral.integral_comp_sub_left f3 (a := d) (b := 1/2) 1
      rw [show (1:ℝ) - 1/2 = 1/2 by norm_num] at this
      rw [← this]
      refine intervalIntegral.integral_congr fun u _ => ?_
      simp only [hf3, hk, sub_sub_cancel]
      rw [show ξ * (Real.log (1 - u) - Real.log u) = -(ξ * (Real.log u - Real.log (1 - u))) by ring, Real.cos_neg]
      ring
    have sub : ∫ u in d..(1/2), f3 u = ∫ t in e..1, f2 t := by
      have t1 : ∀ t ∈ uIcc e 1, 0 < t := fun t ht => by
        rw [uIcc_of_le e1.le] at ht; exact e0.trans_le ht.1
      have D : ∀ t ∈ uIcc e 1, HasDerivAt (fun t : ℝ => t / (1 + t)) (1 / (1 + t) ^ 2) t := fun t ht => by
        have : 1 + t ≠ 0 := by linarith [t1 t ht]
        have := (hasDerivAt_id t).div ((hasDerivAt_id t).const_add 1) this
        refine this.congr_deriv ?_
        simp only [id]; ring
      have cD : ContinuousOn (fun t : ℝ => 1 / (1 + t) ^ 2) (uIcc e 1) := fun t ht => by
        have : (1 + t) ^ 2 ≠ 0 := by have := t1 t ht; positivity
        refine ContinuousAt.continuousWithinAt ?_
        fun_prop (disch := assumption)
      have img : (fun t : ℝ => t / (1 + t)) '' uIcc e 1 ⊆ Ioo 0 1 := by
        rintro _ ⟨t, ht, rfl⟩
        have := t1 t ht
        exact ⟨by positivity, by rw [div_lt_one (by positivity)]; linarith⟩
      have cv := intervalIntegral.integral_comp_mul_deriv' (g := f3) D cD (c3.mono img)
      have q1 : e / (1 + e) = d := by rw [he]; field_simp; ring
      have q2 : (1:ℝ) / (1 + 1) = 1/2 := by norm_num
      rw [q1, q2] at cv
      rw [← cv]
      refine intervalIntegral.integral_congr fun t ht => ?_
      have t0 := t1 t ht
      have s0 : (0:ℝ) < 1 + t := by linarith
      have v : 1 - t / (1 + t) = (1 + t)⁻¹ := by field_simp; ring
      have P : ∀ i j : ℝ, i + j = a + b →
          (t / (1 + t)) ^ (-i - 1) * ((1 + t)⁻¹) ^ (-j - 1) * (1 / (1 + t) ^ 2) = (1 + t) ^ (a + b) * t ^ (-i - 1) := by
        intro i j ij
        rw [div_rpow t0.le s0.le, inv_rpow s0.le, ← rpow_neg s0.le, show (1:ℝ) / (1 + t) ^ 2 = (1 + t) ^ (-2 : ℝ) by
          rw [rpow_neg s0.le, rpow_two, one_div], div_eq_mul_inv, ← rpow_neg s0.le, mul_assoc, mul_assoc,
          ← rpow_add s0, ← rpow_add s0, mul_comm]
        congr 2
        rw [← ij]; ring
      simp only [Function.comp, hf3, hf2, hk]
      rw [v, Real.log_div t0.ne' s0.ne', Real.log_inv, sub_neg_eq_add, sub_add_cancel]
      linear_combination (1 - Real.cos (ξ * Real.log t)) * P a b rfl
        + (1 - Real.cos (ξ * Real.log t)) * P b a (add_comm _ _)
    have half : (d:ℝ) ≤ 1 - d := by linarith
    have A : ∫ u in e..(1 - d), f1 u ≤ ∫ u in d..(1 - d), f1 u := by
      rw [← intervalIntegral.integral_add_adjacent_intervals (i1 d e d0 (by linarith) e0 e1)
        (i1 e (1 - d) e0 e1 d1 (by linarith))]
      have : 0 ≤ ∫ u in d..e, f1 u := intervalIntegral.integral_nonneg de fun u hu =>
        f10 u ⟨d0.trans_le hu.1, hu.2.trans_lt e1⟩
      linarith
    have B : m ≤ ∫ u in e..(1 - d), (f1 u - f2 u) := by
      refine intervalIntegral.integral_mono_interval eu u12.le (by linarith) ?_
        ((i1 e (1 - d) e0 e1 d1 (by linarith)).sub (i2 e (1 - d) e0 d1))
      refine (ae_restrict_mem measurableSet_Ioc).mono fun u hu => ?_
      exact sub_nonneg.2 (le u ⟨e0.trans hu.1, hu.2.trans_lt (by linarith)⟩)
    rw [intervalIntegral.integral_sub (i1 e (1 - d) e0 e1 d1 (by linarith)) (i2 e (1 - d) e0 d1)] at B
    have C : ∫ u in (1 - d)..1, f2 u ≤ 32 * d := by
      have := intervalIntegral.integral_mono_on (by linarith : 1 - d ≤ 1) (i2 (1 - d) 1 d1 one_pos)
        (intervalIntegrable_const (c := (32:ℝ))) (fun t ht => f2b t ⟨by linarith [ht.1], ht.2⟩)
      rw [intervalIntegral.integral_const, smul_eq_mul] at this
      linarith
    have J := intervalIntegral.integral_add_adjacent_intervals (i2 e (1 - d) e0 d1) (i2 (1 - d) 1 d1 one_pos)
    rw [R, sym, sub]
    linarith
  have t1 : Tendsto (fun d : ℝ => m - 32 * d) (𝓝[>] 0) (𝓝 m) := by
    have : Continuous (fun d : ℝ => m - 32 * d) := by fun_prop
    exact (this.tendsto' 0 m (by simp)).mono_left nhdsWithin_le_nhds
  have t2 := ((Complex.continuous_re.tendsto _).comp lim).const_mul (-(1/2) : ℝ)
  have fin : m ≤ N := by
    rw [N2]
    refine le_of_tendsto_of_tendsto t1 t2 ?_
    have p : 0 < min (min (1/4) (u1 / 2)) (1 - u2) := lt_min (lt_min (by norm_num) (by positivity)) (by linarith)
    filter_upwards [Ioo_mem_nhdsGT p] with d hd
    have h3 := hd.2
    simp only [lt_min_iff] at h3
    exact low d hd.1 h3.1.1 h3.1.2 h3.2
  exact m0.trans_le fin

theorem cn_symbol {a b : ℝ} (a0 : 0 < a) (b0 : 0 < b) (h : a + b < 1) {t : ℝ} (t0 : 0 ≤ t) (t1 : t ≤ 1) (ξ : ℝ) :
    (t:ℂ) * cmu a b (ξ * I) + (1 - t) * (2 * (1 - (a + b)) / ((1 - (a + b)) + ξ * I)) ≠ 1 := by
  intro eq
  set z : ℂ := ξ * I with hz
  have z0 : z.re = 0 := by simp [hz]
  have a1 : a < 1 := by linarith
  have b1 : b < 1 := by linarith
  have l0 : 0 < a + b := by linarith
  set l := a + b with hl
  set hh := 1 - l with hhh
  have h0 : 0 < hh := by linarith
  have ec : (1:ℂ) - (a + b) = (hh:ℂ) := by simp [hhh, hl]
  have ec' : (1:ℂ) - l = (hh:ℂ) := by simp [hhh]
  rw [ec] at eq
  have n := (cn_ne h0 z z0).2
  rcases t0.eq_or_lt with e | tp
  · rw [← e] at eq
    simp only [ofReal_zero, zero_mul, zero_add, sub_zero, one_mul, div_eq_one_iff_eq n] at eq
    have := congrArg Complex.re eq
    simp [z0] at this
    linarith
  set β := (1 - t) / t with hβ
  have β0 : 0 ≤ β := div_nonneg (by linarith) t0
  set θ := (z - hh) / (z + hh) with hθ
  have n' : z + hh ≠ 0 := by rwa [add_comm]
  have mu1 : cmu a b z - 1 = β * θ := by
    have T : (t:ℂ) ≠ 0 := ofReal_ne_zero.2 tp.ne'
    rw [add_comm (hh:ℂ)] at eq
    rw [hβ, hθ]; push_cast
    field_simp at eq ⊢
    linear_combination eq
  have nθ : ‖θ‖ = 1 := by
    have m : ‖z - hh‖ = ‖z + hh‖ := by
      have : (starRingEnd ℂ) (z + hh) = -(z - hh) := by apply Complex.ext <;> simp [z0]
      rw [← norm_neg (z - hh), ← this, RCLike.norm_conj]
    rw [hθ, norm_div, m, div_self (norm_ne_zero_iff.2 n')]
  have nz := cZ_ne l0 (by linarith) z z0
  have mz : cmu a b z = (cP a z + cP b z) / cZ l z := cn_mu a0 b0 h z z0
  rcases eq_or_ne ξ 0 with x0 | x0
  · have zz : z = 0 := by simp [hz, x0]
    have m2 : cmu a b z = 2 := by
      rw [zz]; unfold cmu
      have : cBhat a b 0 0 ≠ 0 := by
        rw [cn_B00 a0 b0 a1 b1]
        have g1 := cn_gne (s := 1 - a) (by linarith) 0 rfl
        have g2 := cn_gne (s := 1 - b) (by linarith) 0 rfl
        have g3 := cn_gne (s := 2 - (a + b)) (by linarith) 0 rfl
        push_cast at g1 g2 g3
        simp only [add_zero] at g1 g2 g3
        refine mul_ne_zero (div_ne_zero (mul_ne_zero g1 g2) g3) (div_ne_zero ?_ (mul_ne_zero ?_ ?_))
        · exact_mod_cast l0.ne'
        · exact_mod_cast a0.ne'
        · exact_mod_cast b0.ne'
      rw [div_eq_iff this]; ring
    have th : θ = -1 := by
      rw [hθ, zz]
      have : (hh:ℂ) ≠ 0 := ofReal_ne_zero.2 h0.ne'
      rw [zero_sub, zero_add, neg_div, div_self this]
    rw [m2, th] at mu1
    have := congrArg Complex.re mu1
    norm_num at this
    linarith
  -- the sign contradiction
  set p := cP a z with hp
  set q := cP b z with hq
  set Z := cZ l z with hZ
  have Zn : ‖Z‖ ≤ 1 := cn_Z_norm l0 (by linarith) z z0
  have disk := cn_disk a0 b0 h z z0
  rw [← hl, ← hp, ← hZ] at disk
  set w := p / Z with hw
  have pw : p = w * Z := (div_mul_cancel₀ p nz).symm
  have wd : normSq w ≤ w.re := by
    have := pow_le_pow_left₀ (norm_nonneg _) disk 2
    rw [Complex.sq_norm, normSq_apply] at this
    rw [normSq_apply]
    simp at this
    nlinarith
  have w1 : ‖w‖ ≤ 1 := by
    have := norm_le_insert' w (1/2)
    have h2 : ‖(1/2 : ℂ)‖ = 1/2 := by norm_num
    linarith
  have Gpos : normSq p ≤ ((starRingEnd ℂ) p * Z).re := by
    have e : (starRingEnd ℂ) p * Z = (starRingEnd ℂ) w * (normSq Z : ℂ) := by
      rw [pw, map_mul, mul_assoc, ← normSq_eq_conj_mul_self]
    rw [e, mul_comm, re_ofReal_mul, conj_re, pw, map_mul, mul_comm (normSq w)]
    exact mul_le_mul_of_nonneg_left wd (normSq_nonneg _)
  have pn : ‖p‖ ≤ 1 := by
    rw [pw, norm_mul]; exact mul_le_one₀ w1 (norm_nonneg _) Zn
  have E := cn_E a0 b0 h x0
  rw [← hz] at E
  have B0 : 0 < (cBhat a b 0 0).re ∧ cBhat a b 0 0 = ((cBhat a b 0 0).re : ℂ) := by
    have e : cBhat a b 0 0 = ((Real.Gamma (1 - a) * Real.Gamma (1 - b) / Real.Gamma (2 - (a + b)) * ((a + b) / (a * b)) : ℝ) : ℂ) := by
      rw [cn_B00 a0 b0 a1 b1]
      push_cast [← Complex.Gamma_ofReal]; ring
    have g1 := Real.Gamma_pos_of_pos (show 0 < 1 - a by linarith)
    have g2 := Real.Gamma_pos_of_pos (show 0 < 1 - b by linarith)
    have g3 := Real.Gamma_pos_of_pos (show 0 < 2 - (a + b) by linarith)
    rw [e, ofReal_re]
    exact ⟨by rw [← hl] at g3 ⊢; positivity, rfl⟩
  obtain ⟨c0, cr⟩ := B0
  set c := (cBhat a b 0 0).re with hc
  have cne : (c:ℂ) ≠ 0 := ofReal_ne_zero.2 c0.ne'
  have PP : ((starRingEnd ℂ) p * q).re = (cBhat a b z (-z) / cBhat a b 0 0).re := cn_PP a0 b0 h z z0
  rw [cr, div_ofReal_re] at PP
  have sum : cBhat a b z 0 + cBhat a b 0 z = c * cmu a b z := by
    unfold cmu; rw [cr]; field_simp
  rw [ec, sum, cr, show (hh + z) * ((c:ℂ) * cmu a b z - c) = (c:ℂ) * ((hh + z) * (cmu a b z - 1)) by ring,
    sub_re, re_ofReal_mul, re_ofReal_mul] at E
  have E' : hh * ((starRingEnd ℂ) p * q).re < ((hh + z) * (cmu a b z - 1)).re := by
    have : (cBhat a b z (-z)).re = c * ((starRingEnd ℂ) p * q).re := by
      rw [PP]; field_simp
    rw [this] at E
    refine lt_of_mul_lt_mul_left (a := c) ?_ c0.le
    linarith
  have L : ((hh + z) * (cmu a b z - 1)).re = -(hh * β) := by
    rw [mu1, show (hh + z) * ((β:ℂ) * θ) = β * (z - hh) by rw [hθ, add_comm (hh:ℂ)]; field_simp,
      re_ofReal_mul, sub_re, z0, ofReal_re]
    ring
  have q' : q = Z * (cmu a b z) - p := by rw [mz]; field_simp; ring
  have mm : cmu a b z = 1 + β * θ := by rw [← mu1]; ring
  have Q : ((starRingEnd ℂ) p * q).re = ((starRingEnd ℂ) p * Z).re - normSq p + β * ((starRingEnd ℂ) p * Z * θ).re := by
    rw [q', mm, show (starRingEnd ℂ) p * (Z * (1 + β * θ) - p)
        = (starRingEnd ℂ) p * Z - (starRingEnd ℂ) p * p + β * ((starRingEnd ℂ) p * Z * θ) by ring,
      add_re, sub_re, re_ofReal_mul, ← normSq_eq_conj_mul_self, ofReal_re]
  have bnd : -1 ≤ ((starRingEnd ℂ) p * Z * θ).re := by
    have n1 : ‖(starRingEnd ℂ) p * Z * θ‖ ≤ 1 := by
      rw [norm_mul, norm_mul, RCLike.norm_conj, nθ, mul_one]
      exact mul_le_one₀ pn (norm_nonneg _) Zn
    have := (abs_le.1 (Complex.abs_re_le_norm ((starRingEnd ℂ) p * Z * θ))).1
    linarith
  rw [L, Q] at E'
  have k1 : 0 ≤ hh * (((starRingEnd ℂ) p * Z).re - normSq p) := mul_nonneg h0.le (by linarith)
  have k2 : 0 ≤ (hh * β) * (((starRingEnd ℂ) p * Z * θ).re + 1) := mul_nonneg (mul_nonneg h0.le β0) (by linarith)
  nlinarith

end
end Smol1
