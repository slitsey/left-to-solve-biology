import Pos.Defs
/-! Past and future filters, the two channel lists, and the filter identity on a finite interval. -/
open MeasureTheory Set Filter Topology Real Bio.smoluchowski_self_similar_uniqueness
namespace Smol1.Sec
noncomputable section

lemma shift_Ioi (g : ℝ → ℝ) (t : ℝ) : ∫ y in Ioi 0, g (t + y) = ∫ u in Ioi t, g u := by
  have h := (measurePreserving_add_left volume t).setIntegral_preimage_emb
    (Homeomorph.addLeft t).measurableEmbedding g (Ioi t)
  rwa [preimage_const_add_Ioi, sub_self] at h

lemma Rf_rep (i : ℝ) (f : ℝ → ℝ) (t : ℝ) : Rf i f t = exp (i * t) * ∫ u in Ioi t, exp (-(i * u)) * f u := by
  rw [← shift_Ioi (fun u => exp (-(i * u)) * f u) t, ← integral_const_mul]
  refine integral_congr_ae (.of_forall fun y => ?_)
  show exp (-(i * y)) * f (t + y) = exp (i * t) * (exp (-(i * (t + y))) * f (t + y))
  rw [← mul_assoc, ← exp_add]; ring_nf

lemma Lf_rep (i : ℝ) (f : ℝ → ℝ) (t : ℝ) : Lf i f t = exp (-(i * t)) * ∫ u in Iic t, exp (i * u) * f u := by
  have h1 := integral_comp_neg_Ioi (-t) (fun u => exp (i * u) * f u)
  rw [neg_neg] at h1
  rw [← h1, ← shift_Ioi (fun y => exp (i * -y) * f (-y)) (-t), ← integral_const_mul]
  refine integral_congr_ae (.of_forall fun y => ?_)
  show exp (-(i * y)) * f (t - y) = exp (-(i * t)) * (exp (i * -(-t + y)) * f (-(-t + y)))
  rw [← mul_assoc, ← exp_add, show -(-t + y) = t - y by ring]; ring_nf

lemma R_int {i ρ C : ℝ} {f : ℝ → ℝ} (cf : Continuous f) (bf : ∀ u, |f u| ≤ C * exp (ρ * u)) (h : ρ < i) (t : ℝ) :
    IntegrableOn (fun u => exp (-(i * u)) * f u) (Ioi t) := by
  refine Integrable.mono' ((integrableOn_exp_mul_Ioi (a := ρ - i) (by linarith) t).const_mul C)
    (by fun_prop) (.of_forall fun u => ?_)
  rw [norm_mul, Real.norm_of_nonneg (exp_pos _).le, Real.norm_eq_abs]
  calc exp (-(i * u)) * |f u| ≤ exp (-(i * u)) * (C * exp (ρ * u)) := by gcongr; exact bf u
    _ = C * exp ((ρ - i) * u) := by rw [mul_left_comm, ← exp_add]; ring_nf

lemma L_int {i ρ C : ℝ} {f : ℝ → ℝ} (cf : Continuous f) (bf : ∀ u, |f u| ≤ C * exp (ρ * u)) (h : 0 < i + ρ) (t : ℝ) :
    IntegrableOn (fun u => exp (i * u) * f u) (Iic t) := by
  refine Integrable.mono' ((integrableOn_exp_mul_Iic (a := i + ρ) h t).const_mul C) (by fun_prop) (.of_forall fun u => ?_)
  rw [norm_mul, Real.norm_of_nonneg (exp_pos _).le, Real.norm_eq_abs]
  calc exp (i * u) * |f u| ≤ exp (i * u) * (C * exp (ρ * u)) := by gcongr; exact bf u
    _ = C * exp ((i + ρ) * u) := by rw [mul_left_comm, ← exp_add]; ring_nf

lemma R_bd {i ρ C : ℝ} {f : ℝ → ℝ} (cf : Continuous f) (bf : ∀ u, |f u| ≤ C * exp (ρ * u)) (h : ρ < i) (t : ℝ) :
    |Rf i f t| ≤ C * exp (ρ * t) / (i - ρ) := by
  have hb : |∫ u in Ioi t, exp (-(i * u)) * f u| ≤ ∫ u in Ioi t, C * exp ((ρ - i) * u) := by
    rw [← Real.norm_eq_abs]
    refine norm_integral_le_of_norm_le ((integrableOn_exp_mul_Ioi (a := ρ - i) (by linarith) t).const_mul C)
      (.of_forall fun u => ?_)
    rw [norm_mul, Real.norm_of_nonneg (exp_pos _).le, Real.norm_eq_abs]
    calc exp (-(i * u)) * |f u| ≤ exp (-(i * u)) * (C * exp (ρ * u)) := by gcongr; exact bf u
      _ = C * exp ((ρ - i) * u) := by rw [mul_left_comm, ← exp_add]; ring_nf
  rw [integral_const_mul, integral_exp_mul_Ioi (by linarith)] at hb
  rw [Rf_rep, abs_mul, abs_of_pos (exp_pos _)]
  refine (mul_le_mul_of_nonneg_left hb (exp_pos _).le).trans (le_of_eq ?_)
  have e : exp (i * t) * exp ((ρ - i) * t) = exp (ρ * t) := by rw [← exp_add]; ring_nf
  have h1 : i - ρ ≠ 0 := by intro; linarith
  have h2 : ρ - i ≠ 0 := by intro; linarith
  rw [← e]; field_simp; ring

lemma L_bd {i ρ C : ℝ} {f : ℝ → ℝ} (cf : Continuous f) (bf : ∀ u, |f u| ≤ C * exp (ρ * u)) (h : 0 < i + ρ) (t : ℝ) :
    |Lf i f t| ≤ C * exp (ρ * t) / (i + ρ) := by
  have hb : |∫ u in Iic t, exp (i * u) * f u| ≤ ∫ u in Iic t, C * exp ((i + ρ) * u) := by
    rw [← Real.norm_eq_abs]
    refine norm_integral_le_of_norm_le ((integrableOn_exp_mul_Iic (a := i + ρ) h t).const_mul C)
      (.of_forall fun u => ?_)
    rw [norm_mul, Real.norm_of_nonneg (exp_pos _).le, Real.norm_eq_abs]
    calc exp (i * u) * |f u| ≤ exp (i * u) * (C * exp (ρ * u)) := by gcongr; exact bf u
      _ = C * exp ((i + ρ) * u) := by rw [mul_left_comm, ← exp_add]; ring_nf
  rw [integral_const_mul, integral_exp_mul_Iic h] at hb
  rw [Lf_rep, abs_mul, abs_of_pos (exp_pos _)]
  refine (mul_le_mul_of_nonneg_left hb (exp_pos _).le).trans (le_of_eq ?_)
  have e : exp (-(i * t)) * exp ((i + ρ) * t) = exp (ρ * t) := by rw [← exp_add]; ring_nf
  rw [← e]; ring

lemma R_deriv {i ρ C : ℝ} {f : ℝ → ℝ} (cf : Continuous f) (bf : ∀ u, |f u| ≤ C * exp (ρ * u)) (h : ρ < i) (t : ℝ) :
    HasDerivAt (Rf i f) (i * Rf i f t - f t) t := by
  have hg : Continuous fun u => exp (-(i * u)) * f u := by fun_prop
  have e : Rf i f = fun s => exp (i * s) *
      ((∫ u in Ioi 0, exp (-(i * u)) * f u) - ∫ u in (0:ℝ)..s, exp (-(i * u)) * f u) := by
    funext s
    rw [Rf_rep, ← intervalIntegral.integral_Ioi_sub_Ioi' (R_int cf bf h 0) (R_int cf bf h s), sub_sub_cancel]
  have d := (((hasDerivAt_id t).const_mul i).exp).mul
    ((hg.integral_hasStrictDerivAt 0 t).hasDerivAt.const_sub (∫ u in Ioi 0, exp (-(i * u)) * f u))
  rw [e]
  refine d.congr_deriv ?_
  have c : exp (i * t) * exp (-(i * t)) = 1 := by rw [← exp_add]; simp
  simp only [id, mul_one]
  linear_combination (-(f t)) * c

lemma L_deriv {i ρ C : ℝ} {f : ℝ → ℝ} (cf : Continuous f) (bf : ∀ u, |f u| ≤ C * exp (ρ * u)) (h : 0 < i + ρ) (t : ℝ) :
    HasDerivAt (Lf i f) (f t - i * Lf i f t) t := by
  have hg : Continuous fun u => exp (i * u) * f u := by fun_prop
  have e : Lf i f = fun s => exp (-(i * s)) *
      ((∫ u in Iic 0, exp (i * u) * f u) + ∫ u in (0:ℝ)..s, exp (i * u) * f u) := by
    funext s
    rw [Lf_rep, ← intervalIntegral.integral_Iic_sub_Iic (L_int cf bf h 0) (L_int cf bf h s), add_sub_cancel]
  have d := (((hasDerivAt_id t).const_mul i).neg.exp).mul
    ((hg.integral_hasStrictDerivAt 0 t).hasDerivAt.const_add (∫ u in Iic 0, exp (i * u) * f u))
  rw [e]
  refine d.congr_deriv ?_
  have c : exp (-(i * t)) * exp (i * t) = 1 := by rw [← exp_add]; simp
  simp only [id, mul_one, Pi.neg_apply]
  linear_combination (f t) * c

lemma tend0 {f : ℝ → ℝ} {l : Filter ℝ} {K γ : ℝ} (h : ∀ᶠ t in l, |f t| ≤ K * exp (γ * t))
    (g : Tendsto (fun t => γ * t) l atBot) : Tendsto f l (𝓝 0) := by
  refine squeeze_zero_norm' (a := fun t => K * exp (γ * t)) h ?_
  simpa using (tendsto_exp_atBot.comp g).const_mul K

/-! ## The coefficients -/
lemma hc_nonneg {j : ℝ} (j0 : 0 < j) (j1 : j < 1) (i : ℕ) : 0 ≤ hc j i := by
  unfold hc
  have : 0 ≤ 1 - j := by linarith
  have : 0 ≤ ∏ k ∈ Finset.range i, ((k:ℝ) + j) / (k + 1) := Finset.prod_nonneg fun k _ => by positivity
  positivity

lemma hc_sum {j : ℝ} (j0 : 0 < j) (j1 : j < 1) : Summable fun i : ℕ => hc j (i + 1) / (i + 1) := by
  set p : ℕ → ℝ := fun n => ∏ k ∈ Finset.range n, ((k:ℝ) + j) / (k + 1) with hp
  have p0 : ∀ n, 0 ≤ p n := fun n => Finset.prod_nonneg fun k _ => by positivity
  have ps : ∀ n, p (n + 1) = p n * (((n:ℝ) + j) / (n + 1)) := fun n => Finset.prod_range_succ _ _
  have dif : ∀ n, p n - p (n + 1) = (1 - j) * (p n / (n + 1)) := fun n => by
    rw [ps]; field_simp; ring
  have s1 : Summable fun n : ℕ => p n / (n + 1) := by
    refine summable_of_sum_range_le (c := 1 / (1 - j)) (fun n => div_nonneg (p0 n) (by positivity)) fun n => ?_
    have : 0 < 1 - j := by linarith
    rw [le_div_iff₀' this, Finset.mul_sum, ← Finset.sum_congr rfl fun k _ => dif k, Finset.sum_range_sub']
    have : p 0 = 1 := by simp [hp]
    linarith [p0 n]
  refine Summable.of_nonneg_of_le (fun i => div_nonneg (hc_nonneg j0 j1 _) (by positivity)) (fun i => ?_) (s1.mul_left 2)
  have e : hc j (i + 1) = (1 - j) * (1 + j / (((i + 1 : ℕ) : ℝ) + 1)) * p (i + 1) := rfl
  have a1 : j / (((i + 1 : ℕ) : ℝ) + 1) ≤ 1 := by
    rw [div_le_one (by positivity)]; push_cast; linarith [i.cast_nonneg (α := ℝ)]
  have a2 : p (i + 1) ≤ p i := by
    rw [ps]; refine mul_le_of_le_one_right (p0 i) ?_
    rw [div_le_one (by positivity)]; linarith
  have a3 : (1 - j) * (1 + j / (((i + 1 : ℕ) : ℝ) + 1)) ≤ 2 := by
    have : 0 ≤ j / (((i + 1 : ℕ) : ℝ) + 1) := by positivity
    nlinarith
  have a4 : hc j (i + 1) ≤ 2 * p i := by
    rw [e]; exact mul_le_mul a3 a2 (p0 _) (by norm_num)
  rw [← mul_div_assoc]
  gcongr

/-! ## The two channel lists -/
/-- `S`, `Sq` for one list (without the weight `R/Γ`) -/
def Ss (j τ : ℝ) (T : ℝ → ℝ) (t : ℝ) : ℝ := j * Lf (1 - τ) T t + ∑' i : ℕ, hc j (i + 1) * Rf (i + 1 + τ) T t
def Sq (j τ : ℝ) (x T : ℝ → ℝ) (t : ℝ) : ℝ := j * (1 - x t / 2) * Lf (1 - τ) T t ^ 2
  + ∑' i : ℕ, hc j (i + 1) * (i + 1 + x t / 2) * Rf (i + 1 + τ) T t ^ 2
/-- the boundary quadratic of one list -/
def Gq (j τ : ℝ) (T : ℝ → ℝ) (t : ℝ) : ℝ := j * Lf (1 - τ) T t ^ 2 - ∑' i : ℕ, hc j (i + 1) * Rf (i + 1 + τ) T t ^ 2

lemma fut_bd {τ ρ δ C : ℝ} {T : ℝ → ℝ} (cT : Continuous T) (bT : ∀ u, |T u| ≤ C * exp (ρ * u)) (τ0 : 0 ≤ τ)
    (δ0 : 0 < δ) (δ1 : δ ≤ 1) (hρ : ρ ≤ 1 - δ) (i : ℕ) (t : ℝ) :
    |Rf (i + 1 + τ) T t| ≤ C * exp (ρ * t) / δ / (i + 1) := by
  have C0 : 0 ≤ C := by have := (abs_nonneg _).trans (bT 0); simpa using this
  have : (0:ℝ) ≤ i := i.cast_nonneg
  refine (R_bd cT bT (by linarith) t).trans ?_
  rw [div_div]
  exact div_le_div_of_nonneg_left (by positivity) (by positivity) (by nlinarith)

/-- summability of all the series, uniformly on bounded sets of times -/
lemma term_le {j a c M : ℝ} (j0 : 0 < j) (j1 : j < 1) (i : ℕ) (h : |a| ≤ M / (i + 1)) (hc0 : 0 ≤ c) (hc3 : c ≤ 3 * (i + 1)) :
    hc j (i + 1) * |a| ≤ M * (hc j (i + 1) / (i + 1)) ∧
    hc j (i + 1) * c * a ^ 2 ≤ 3 * M ^ 2 * (hc j (i + 1) / (i + 1)) := by
  have h0 := hc_nonneg j0 j1 (i + 1)
  have p : (0:ℝ) < i + 1 := by positivity
  refine ⟨?_, ?_⟩
  · refine (mul_le_mul_of_nonneg_left h h0).trans (le_of_eq (by ring))
  have h2 : a ^ 2 ≤ (M / (i + 1)) ^ 2 := by
    rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) h 2
  calc hc j (i + 1) * c * a ^ 2 ≤ hc j (i + 1) * (3 * (i + 1)) * (M / (i + 1)) ^ 2 := by gcongr
    _ = 3 * M ^ 2 * (hc j (i + 1) / (i + 1)) := by field_simp

/-- Cauchy–Schwarz over one list, in linear form -/
lemma list_cs {j τ ρ C : ℝ} {T x : ℝ → ℝ} (j0 : 0 < j) (j1 : j < 1) (cT : Continuous T)
    (bT : ∀ u, |T u| ≤ C * exp (ρ * u)) (τ0 : 0 ≤ τ) (hρ : ρ < 1) (t : ℝ) (x0 : -2 < x t) (x1 : x t < 2) (l : ℝ) :
    2 * l * Ss j τ T t ≤ Sq j τ x T t + l ^ 2 * (Kj j (x t) * Real.Gamma (2 - j)) := by
  have G : (0:ℝ) < Real.Gamma (2 - j) := Real.Gamma_pos_of_pos (by linarith)
  obtain ⟨δ, δ0, δ1, hδ⟩ : ∃ δ, 0 < δ ∧ δ ≤ 1 ∧ ρ ≤ 1 - δ :=
    ⟨min 1 (1 - ρ), lt_min one_pos (by linarith), min_le_left _ _, by linarith [min_le_right 1 (1 - ρ)]⟩
  set M := C * exp (ρ * t) / δ with hM
  have bY := fun i => fut_bd cT bT τ0 δ0 δ1 hδ i t
  have c0 : ∀ i : ℕ, 0 ≤ (i:ℝ) + 1 + x t / 2 := fun i => by linarith [i.cast_nonneg (α := ℝ)]
  have c3 : ∀ i : ℕ, (i:ℝ) + 1 + x t / 2 ≤ 3 * (i + 1) := fun i => by linarith [i.cast_nonneg (α := ℝ)]
  have s1 : Summable fun i : ℕ => hc j (i + 1) * Rf (i + 1 + τ) T t := by
    refine Summable.of_norm_bounded ((hc_sum j0 j1).mul_left M) fun i => ?_
    rw [norm_mul, Real.norm_of_nonneg (hc_nonneg j0 j1 _), Real.norm_eq_abs]
    exact (term_le j0 j1 i (bY i) (c0 i) (c3 i)).1
  have s2 : Summable fun i : ℕ => hc j (i + 1) * (i + 1 + x t / 2) * Rf (i + 1 + τ) T t ^ 2 :=
    Summable.of_nonneg_of_le (fun i => mul_nonneg (mul_nonneg (hc_nonneg j0 j1 _) (c0 i)) (sq_nonneg _))
      (fun i => (term_le j0 j1 i (bY i) (c0 i) (c3 i)).2) ((hc_sum j0 j1).mul_left _)
  have s3 : Summable fun i : ℕ => hc j (i + 1) / (i + 1 + x t / 2) := by
    set m := min 1 (1 + x t / 2) with hm
    have m0 : 0 < m := lt_min one_pos (by linarith)
    refine Summable.of_nonneg_of_le (fun i => div_nonneg (hc_nonneg j0 j1 _) (by linarith [i.cast_nonneg (α := ℝ)]))
      (fun i => ?_) ((hc_sum j0 j1).div_const m)
    have i0 : (0:ℝ) ≤ i := i.cast_nonneg
    rw [div_div]
    refine div_le_div_of_nonneg_left (hc_nonneg j0 j1 _) (by positivity) ?_
    nlinarith [mul_le_mul_of_nonneg_left (min_le_right 1 (1 + x t / 2)) i0, min_le_right 1 (1 + x t / 2),
      mul_le_mul_of_nonneg_left (min_le_left 1 (1 + x t / 2)) i0, min_le_left 1 (1 + x t / 2)]
  have key : ∀ (h c y : ℝ), 0 ≤ h → 0 < c → 2 * l * (h * y) ≤ h * c * y ^ 2 + l ^ 2 * (h / c) := fun h c y h0 c1 => by
    have e : h * c * y ^ 2 + l ^ 2 * (h / c) - 2 * l * (h * y) = h / c * (c * y - l) ^ 2 := by field_simp; ring
    nlinarith [mul_nonneg (div_nonneg h0 c1.le) (sq_nonneg (c * y - l))]
  have tail : 2 * l * (∑' i : ℕ, hc j (i + 1) * Rf (i + 1 + τ) T t) ≤
      (∑' i : ℕ, hc j (i + 1) * (i + 1 + x t / 2) * Rf (i + 1 + τ) T t ^ 2)
      + l ^ 2 * ∑' i : ℕ, hc j (i + 1) / (i + 1 + x t / 2) := by
    rw [← tsum_mul_left, ← tsum_mul_left, ← s2.tsum_add (s3.mul_left _)]
    exact (s1.mul_left _).tsum_le_tsum (fun i => key _ _ _ (hc_nonneg j0 j1 _)
      (by linarith [i.cast_nonneg (α := ℝ)])) (s2.add (s3.mul_left _))
  have head := key j (1 - x t / 2) (Lf (1 - τ) T t) j0.le (by linarith)
  have eK : Kj j (x t) * Real.Gamma (2 - j) = j / (1 - x t / 2) + ∑' i : ℕ, hc j (i + 1) / (i + 1 + x t / 2) := by
    unfold Kj; rw [div_mul_cancel₀ _ G.ne']
  unfold Ss Sq
  rw [eK]
  linear_combination head + tail

/-! ## The filter identity -/
lemma ac_of_lip {f : ℝ → ℝ} (h : LocallyLipschitz f) (l r : ℝ) : AbsolutelyContinuousOnInterval f l r := by
  obtain ⟨K, hK⟩ := h.locallyLipschitzOn.exists_lipschitzOnWith_of_compact (isCompact_uIcc (a := l) (b := r))
  exact hK.absolutelyContinuousOnInterval

lemma ac_of_C1 {f g : ℝ → ℝ} (d : ∀ t, HasDerivAt f (g t) t) (c : Continuous g) (l r : ℝ) :
    AbsolutelyContinuousOnInterval f l r := by
  have : ContDiff ℝ 1 f := contDiff_one_iff_deriv.2
    ⟨fun t => (d t).differentiableAt, by rwa [show deriv f = g from funext fun t => (d t).deriv]⟩
  exact ac_of_lip this.locallyLipschitz l r

/-- FTC with an a.e. derivative -/
lemma ftc_ae {F F' : ℝ → ℝ} {l r : ℝ} (ac : AbsolutelyContinuousOnInterval F l r)
    (d : ∀ᵐ t, HasDerivAt F (F' t) t) : ∫ t in l..r, F' t = F r - F l := by
  rw [← ac.integral_deriv_eq_sub]
  exact intervalIntegral.integral_congr_ae (d.mono fun t h _ => h.deriv.symm)

/-- one channel: `∫ N T Y = ∫ N r Y² + ε [N Y² / 2]` -/
lemma chan {N y Y Y' T rt : ℝ → ℝ} {τ ε l r : ℝ} (acN : AbsolutelyContinuousOnInterval N l r)
    (dN : ∀ᵐ t, HasDerivAt N (N t * (y t - 2 * τ)) t) (dY : ∀ t, HasDerivAt Y (Y' t) t) (cY' : Continuous Y')
    (cN : Continuous N) (cT : Continuous T)
    (alg : ∀ t, T t * Y t - rt t * Y t ^ 2 = ε * ((y t - 2 * τ) * Y t ^ 2 / 2 + Y t * Y' t))
    (ir : IntervalIntegrable (fun t => N t * (rt t * Y t ^ 2)) volume l r) :
    ∫ t in l..r, N t * (T t * Y t) = (∫ t in l..r, N t * (rt t * Y t ^ 2))
      + ε * (N r * Y r ^ 2 / 2 - N l * Y l ^ 2 / 2) := by
  have cY : Continuous Y := continuous_iff_continuousAt.2 fun t => (dY t).continuousAt
  have acF : AbsolutelyContinuousOnInterval (fun t => ε / 2 * (N t * Y t * Y t)) l r :=
    ((acN.mul (ac_of_C1 dY cY' l r)).mul (ac_of_C1 dY cY' l r)).const_mul _
  have i1 : IntervalIntegrable (fun t => N t * (T t * Y t)) volume l r := (cN.mul (cT.mul cY)).intervalIntegrable _ _
  have h : ∫ t in l..r, (N t * (T t * Y t) - N t * (rt t * Y t ^ 2))
      = ε / 2 * (N r * Y r * Y r) - ε / 2 * (N l * Y l * Y l) := by
    refine ftc_ae acF (dN.mono fun t ht => ?_)
    refine (((ht.mul (dY t)).mul (dY t)).const_mul (ε / 2)).congr_deriv ?_
    simp only [Pi.mul_apply]
    linear_combination (-(N t)) * alg t
  rw [intervalIntegral.integral_sub i1 ir] at h
  linear_combination h

lemma tsum_cont {f : ℕ → ℝ → ℝ} {M : ℝ → ℝ} {u : ℕ → ℝ} (cf : ∀ i, Continuous (f i)) (cM : Continuous M)
    (su : Summable u) (u0 : ∀ i, 0 ≤ u i) (h : ∀ i t, ‖f i t‖ ≤ M t * u i) : Continuous fun t => ∑' i, f i t := by
  refine continuous_iff_continuousAt.2 fun t => ?_
  obtain ⟨K, hK⟩ := (isCompact_Icc (a := t - 1) (b := t + 1)).exists_bound_of_continuousOn cM.continuousOn
  have h1 : ContinuousOn (fun s => ∑' i, f i s) (Icc (t - 1) (t + 1)) :=
    continuousOn_tsum (u := fun i => K * u i) (fun i => (cf i).continuousOn) (su.mul_left K) fun i s hs =>
      (h i s).trans (mul_le_mul_of_nonneg_right ((le_abs_self _).trans (hK s hs)) (u0 i))
  exact h1.continuousAt (Icc_mem_nhds (by linarith) (by linarith))

/-- swapping a dominated series with an interval integral -/
lemma swap_sum {F : ℕ → ℝ → ℝ} {g G : ℝ → ℝ} {u : ℕ → ℝ} {l r : ℝ}
    (mF : ∀ i, AEStronglyMeasurable (F i) (volume.restrict (uIoc l r)))
    (su : Summable u) (cg : Continuous g) (h : ∀ i t, ‖F i t‖ ≤ g t * u i)
    (hF : ∀ t, HasSum (fun i => F i t) (G t)) :
    HasSum (fun i => ∫ t in l..r, F i t) (∫ t in l..r, G t) := by
  refine intervalIntegral.hasSum_integral_of_dominated_convergence (fun i t => g t * u i) mF
    (fun i => .of_forall fun t _ => h i t) (.of_forall fun t _ => su.mul_left _) ?_ (.of_forall fun t _ => hF t)
  simp only [tsum_mul_left]
  exact (cg.mul continuous_const).intervalIntegrable _ _

lemma list_id {j τ ρ C l r : ℝ} {N x T : ℝ → ℝ} (j0 : 0 < j) (j1 : j < 1) (cT : Continuous T)
    (bT : ∀ u, |T u| ≤ C * exp (ρ * u)) (τ0 : 0 ≤ τ) (hρ : ρ < 1) (hρ' : 0 < 1 - τ + ρ)
    (cN : Continuous N) (acN : AbsolutelyContinuousOnInterval N l r)
    (mx : Measurable x) (bx : ∀ t, -2 < x t ∧ x t < 2) (dN : ∀ᵐ t, HasDerivAt N (N t * (x t - 2 * τ)) t) :
    IntervalIntegrable (fun t => N t * Sq j τ x T t) volume l r ∧
    Continuous (Ss j τ T) ∧
    ∫ t in l..r, N t * (T t * Ss j τ T t) = (∫ t in l..r, N t * Sq j τ x T t)
      + (N r * Gq j τ T r - N l * Gq j τ T l) / 2 := by
  obtain ⟨δ, δ0, δ1, hδ⟩ : ∃ δ, 0 < δ ∧ δ ≤ 1 ∧ ρ ≤ 1 - δ :=
    ⟨min 1 (1 - ρ), lt_min one_pos (by linarith), min_le_left _ _, by linarith [min_le_right 1 (1 - ρ)]⟩
  set M : ℝ → ℝ := fun t => C * exp (ρ * t) / δ with hM
  have cM : Continuous M := by rw [hM]; fun_prop
  set u : ℕ → ℝ := fun i => hc j (i + 1) / (i + 1) with hu
  have su : Summable u := hc_sum j0 j1
  have u0 : ∀ i, 0 ≤ u i := fun i => div_nonneg (hc_nonneg j0 j1 _) (by positivity)
  set Y : ℕ → ℝ → ℝ := fun i => Rf (i + 1 + τ) T with hY
  set L := Lf (1 - τ) T with hL
  have bY : ∀ i t, |Y i t| ≤ M t / (i + 1) := fun i t => fut_bd cT bT τ0 δ0 δ1 hδ i t
  have i0 : ∀ i : ℕ, (0:ℝ) ≤ i := fun i => i.cast_nonneg
  have dY : ∀ i t, HasDerivAt (Y i) ((i + 1 + τ) * Y i t - T t) t := fun i t =>
    R_deriv cT bT (by linarith [i0 i]) t
  have cY : ∀ i, Continuous (Y i) := fun i => continuous_iff_continuousAt.2 fun t => (dY i t).continuousAt
  have dL : ∀ t, HasDerivAt L (T t - (1 - τ) * L t) t := fun t => L_deriv cT bT hρ' t
  have cL : Continuous L := continuous_iff_continuousAt.2 fun t => (dL t).continuousAt
  have c0 : ∀ (i : ℕ) t, 0 ≤ (i:ℝ) + 1 + x t / 2 := fun i t => by linarith [i0 i, (bx t).1]
  have c3 : ∀ (i : ℕ) t, (i:ℝ) + 1 + x t / 2 ≤ 3 * (i + 1) := fun i t => by linarith [i0 i, (bx t).2]
  have tl := fun (i : ℕ) t => term_le j0 j1 i (bY i t) (c0 i t) (c3 i t)
  have s1 : ∀ t, Summable fun i => hc j (i + 1) * Y i t := fun t => by
    refine Summable.of_norm_bounded (su.mul_left (M t)) fun i => ?_
    rw [norm_mul, Real.norm_of_nonneg (hc_nonneg j0 j1 _), Real.norm_eq_abs]; exact (tl i t).1
  have s2 : ∀ t, Summable fun i => hc j (i + 1) * (i + 1 + x t / 2) * Y i t ^ 2 := fun t =>
    Summable.of_nonneg_of_le (fun i => mul_nonneg (mul_nonneg (hc_nonneg j0 j1 _) (c0 i t)) (sq_nonneg _))
      (fun i => (tl i t).2) (su.mul_left _)
  have t0 := fun (i : ℕ) t => term_le j0 j1 i (bY i t) zero_le_one (show (1:ℝ) ≤ 3 * (i + 1) by linarith [i0 i])
  have s0 : ∀ t, Summable fun i => hc j (i + 1) * Y i t ^ 2 := fun t =>
    Summable.of_nonneg_of_le (fun i => mul_nonneg (hc_nonneg j0 j1 _) (sq_nonneg _))
      (fun i => by simpa using (t0 i t).2) (su.mul_left _)
  have cS : Continuous (Ss j τ T) := by
    refine (continuous_const.mul cL).add (tsum_cont (M := M) (u := u) (fun i => continuous_const.mul (cY i)) cM su u0
      fun i t => ?_)
    rw [norm_mul, Real.norm_of_nonneg (hc_nonneg j0 j1 _), Real.norm_eq_abs]; exact (tl i t).1
  -- the future part of Sq
  have mx' : Measurable fun t => x t / 2 := mx.div_const 2
  have mF : ∀ i : ℕ, Measurable fun t => N t * (hc j (i + 1) * (i + 1 + x t / 2) * Y i t ^ 2) := fun i =>
    cN.measurable.mul (((mx'.const_add _).const_mul _).mul ((cY i).measurable.pow_const 2))
  have bF : ∀ (i : ℕ) t, ‖N t * (hc j (i + 1) * (i + 1 + x t / 2) * Y i t ^ 2)‖ ≤ (|N t| * (3 * M t ^ 2)) * u i := by
    intro i t
    rw [norm_mul, Real.norm_eq_abs, Real.norm_of_nonneg
      (mul_nonneg (mul_nonneg (hc_nonneg j0 j1 _) (c0 i t)) (sq_nonneg _)), mul_assoc |N t|]
    exact mul_le_mul_of_nonneg_left (tl i t).2 (abs_nonneg _)
  have cg : Continuous fun t => |N t| * (3 * M t ^ 2) := cN.abs.mul (continuous_const.mul (cM.pow 2))
  have H2 : HasSum (fun i : ℕ => ∫ t in l..r, N t * (hc j (i + 1) * (i + 1 + x t / 2) * Y i t ^ 2))
      (∫ t in l..r, N t * ∑' i : ℕ, hc j (i + 1) * (i + 1 + x t / 2) * Y i t ^ 2) :=
    swap_sum (fun i => (mF i).aestronglyMeasurable) su cg bF fun t => (s2 t).hasSum.mul_left _
  have iF : IntervalIntegrable (fun t => N t * ∑' i : ℕ, hc j (i + 1) * (i + 1 + x t / 2) * Y i t ^ 2) volume l r := by
    refine (intervalIntegrable_iff).2 (Integrable.mono' (g := fun t => (|N t| * (3 * M t ^ 2)) * ∑' i, u i)
      (intervalIntegrable_iff.1 ((cg.mul continuous_const).intervalIntegrable l r)) ?_ (.of_forall fun t => ?_))
    · refine (cN.measurable.mul ?_).aestronglyMeasurable
      refine measurable_of_tendsto_metrizable (f := fun n t => ∑ i ∈ Finset.range n,
        hc j (i + 1) * (i + 1 + x t / 2) * Y i t ^ 2) (fun n => Finset.measurable_sum _ fun i _ =>
        ((mx'.const_add _).const_mul _).mul ((cY i).measurable.pow_const 2))
        (tendsto_pi_nhds.2 fun t => (s2 t).hasSum.tendsto_sum_nat)
    · have h : HasSum (fun i => N t * (hc j (i + 1) * (i + 1 + x t / 2) * Y i t ^ 2))
          (N t * ∑' i : ℕ, hc j (i + 1) * (i + 1 + x t / 2) * Y i t ^ 2) := (s2 t).hasSum.mul_left _
      rw [← h.tsum_eq, ← tsum_mul_left]
      exact tsum_of_norm_bounded (su.mul_left _).hasSum fun i => bF i t
  have mL : Measurable fun t => N t * ((1 - x t / 2) * L t ^ 2) :=
    cN.measurable.mul ((mx'.const_sub 1).mul (cL.measurable.pow_const 2))
  have iL : IntervalIntegrable (fun t => N t * ((1 - x t / 2) * L t ^ 2)) volume l r := by
    have cb : Continuous fun t => |N t| * (2 * L t ^ 2) := cN.abs.mul (continuous_const.mul (cL.pow 2))
    refine (intervalIntegrable_iff).2 (Integrable.mono' (intervalIntegrable_iff.1 (cb.intervalIntegrable l r))
      mL.aestronglyMeasurable (.of_forall fun t => ?_))
    rw [norm_mul, norm_mul, Real.norm_eq_abs, Real.norm_of_nonneg (sq_nonneg (L t))]
    refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)) (abs_nonneg _)
    rw [Real.norm_eq_abs, abs_le]; constructor <;> linarith [(bx t).1, (bx t).2]
  have eSq : (fun t => N t * Sq j τ x T t) = fun t => j * (N t * ((1 - x t / 2) * L t ^ 2))
      + N t * ∑' i : ℕ, hc j (i + 1) * (i + 1 + x t / 2) * Y i t ^ 2 := by
    funext t; unfold Sq; rw [← hL]; simp only [hY]; ring
  have iSq : IntervalIntegrable (fun t => N t * Sq j τ x T t) volume l r := by
    rw [eSq]; exact (iL.const_mul j).add iF
  refine ⟨iSq, cS, ?_⟩
  -- channels
  have past := chan (rt := fun t => 1 - x t / 2) (ε := 1) (τ := τ) acN dN dL
    (cT.sub (continuous_const.mul cL)) cN cT (fun t => by ring) iL
  have fut : ∀ i : ℕ, ∫ t in l..r, N t * (T t * (hc j (i + 1) * Y i t))
      = (∫ t in l..r, N t * (hc j (i + 1) * (i + 1 + x t / 2) * Y i t ^ 2))
        - (N r * (hc j (i + 1) * Y i r ^ 2) - N l * (hc j (i + 1) * Y i l ^ 2)) / 2 := by
    intro i
    have ir : IntervalIntegrable (fun t => N t * ((i + 1 + x t / 2) * Y i t ^ 2)) volume l r := by
      have cb : Continuous fun t => |N t| * (3 * (i + 1) * Y i t ^ 2) :=
        cN.abs.mul (continuous_const.mul ((cY i).pow 2))
      refine (intervalIntegrable_iff).2 (Integrable.mono' (intervalIntegrable_iff.1 (cb.intervalIntegrable l r))
        (cN.measurable.mul ((mx'.const_add _).mul ((cY i).measurable.pow_const 2))).aestronglyMeasurable
        (.of_forall fun t => ?_))
      rw [norm_mul, norm_mul, Real.norm_eq_abs, Real.norm_of_nonneg (c0 i t),
        Real.norm_of_nonneg (sq_nonneg (Y i t))]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (c3 i t) (sq_nonneg _)) (abs_nonneg _)
    have h := chan (rt := fun t => i + 1 + x t / 2) (ε := -1) (τ := τ) acN dN (dY i)
      ((continuous_const.mul (cY i)).sub cT) cN cT (fun t => by ring) ir
    have e1 : (fun t => N t * (T t * (hc j (i + 1) * Y i t))) = fun t => hc j (i + 1) * (N t * (T t * Y i t)) := by
      funext t; ring
    have e2 : (fun t => N t * (hc j (i + 1) * (i + 1 + x t / 2) * Y i t ^ 2))
        = fun t => hc j (i + 1) * (N t * ((i + 1 + x t / 2) * Y i t ^ 2)) := by funext t; ring
    rw [e1, e2, intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, h]; ring
  have H1 : HasSum (fun i : ℕ => ∫ t in l..r, N t * (T t * (hc j (i + 1) * Y i t)))
      (∫ t in l..r, N t * (T t * ∑' i : ℕ, hc j (i + 1) * Y i t)) := by
    refine swap_sum (g := fun t => |N t| * (|T t| * M t)) (u := u)
      (fun i => (cN.mul (cT.mul (continuous_const.mul (cY i)))).aestronglyMeasurable) su
      (cN.abs.mul (cT.abs.mul cM)) (fun i t => ?_) fun t => ((s1 t).hasSum.mul_left _).mul_left _
    rw [norm_mul, norm_mul, norm_mul, Real.norm_of_nonneg (hc_nonneg j0 j1 _), Real.norm_eq_abs, Real.norm_eq_abs,
      Real.norm_eq_abs, mul_assoc, mul_assoc]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (tl i t).1 (abs_nonneg _)) (abs_nonneg _)
  have HB : ∀ t, HasSum (fun i => N t * (hc j (i + 1) * Y i t ^ 2)) (N t * ∑' i : ℕ, hc j (i + 1) * Y i t ^ 2) :=
    fun t => (s0 t).hasSum.mul_left _
  have key := H1.unique ((H2.sub (((HB r).sub (HB l)).div_const 2)).congr_fun fut)
  have eS : (fun t => N t * (T t * Ss j τ T t)) = fun t => j * (N t * (T t * L t))
      + N t * (T t * ∑' i : ℕ, hc j (i + 1) * Y i t) := by
    funext t; unfold Ss; rw [← hL]; simp only [hY]; ring
  have i1 : IntervalIntegrable (fun t => j * (N t * (T t * L t))) volume l r :=
    (continuous_const.mul (cN.mul (cT.mul cL))).intervalIntegrable _ _
  have i2 : IntervalIntegrable (fun t => N t * (T t * ∑' i : ℕ, hc j (i + 1) * Y i t)) volume l r := by
    have e : (fun t => N t * (T t * ∑' i : ℕ, hc j (i + 1) * Y i t))
        = fun t => N t * (T t * (Ss j τ T t - j * L t)) := by
      funext t; unfold Ss; rw [← hL]; simp only [hY]; ring
    rw [e]; exact (cN.mul (cT.mul (cS.sub (continuous_const.mul cL)))).intervalIntegrable _ _
  rw [eS, eSq, intervalIntegral.integral_add i1 i2, intervalIntegral.integral_add (iL.const_mul j) iF,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, past, key]
  unfold Gq
  rw [← hL]
  simp only [hY]
  ring
end
end Smol1.Sec
