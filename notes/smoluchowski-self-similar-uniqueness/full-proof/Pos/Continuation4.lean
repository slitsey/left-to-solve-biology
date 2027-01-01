import Mathlib
/-! Bounded solutions of `H = ν * H` vanish if the symbol of `ν` is never `1`. -/
open MeasureTheory Set Filter Topology Real Complex FourierTransform
open scoped SchwartzMap ContDiff
namespace Smol1
noncomputable section

theorem cn_wiener {ν : Measure ℝ} [IsFiniteMeasure ν] (mom : ∀ k : ℕ, MemLp id k ν) (ne : ∀ ξ, charFun ν ξ ≠ 1)
    {H : ℝ → ℝ} (cH : Continuous H) {M : ℝ} (bH : ∀ v, |H v| ≤ M) (eq : ∀ v, H v = ∫ y, H (v + y) ∂ν) : ∀ v, H v = 0 := by
  have M0 : 0 ≤ M := (abs_nonneg _).trans (bH 0)
  set h : ℝ → ℂ := fun x => (H x : ℂ) with hh
  have ch : Continuous h := continuous_ofReal.comp cH
  have bh : ∀ v, ‖h v‖ ≤ M := fun v => by simpa [hh] using bH v
  have eqh : ∀ v, h v = ∫ y, h (v + y) ∂ν := fun v => by
    simp only [hh]; rw [integral_complex_ofReal, ← eq v]
  have cs : ContDiff ℝ ∞ (fun ξ : ℝ => charFun ν (-(2 * π) * ξ)) :=
    (contDiff_charFun' (n := ⊤) mom).comp (by fun_prop)
  -- orthogonality to all inverse transforms of test functions
  have orth : ∀ θ : ℝ → ℂ, ContDiff ℝ ∞ θ → HasCompactSupport θ → ∫ x, 𝓕⁻ θ x * h x = 0 := by
    intro θ sθ kθ
    set m : ℝ → ℂ := fun ξ => θ ξ * (1 - charFun ν (-(2 * π) * ξ))⁻¹ with hm
    have sm : ContDiff ℝ ∞ m := sθ.mul ((contDiff_const.sub cs).inv fun ξ => sub_ne_zero.2 (ne _).symm)
    have km : HasCompactSupport m := kθ.mul_right
    set ms := km.toSchwartzMap sm with hms
    set χ : 𝓢(ℝ, ℂ) := 𝓕⁻ ms with hχ
    have χv : ∀ x, χ x = ∫ ξ, Complex.exp ((2 * π * (ξ * x) : ℝ) * I) * m ξ := fun x => by
      rw [hχ, SchwartzMap.fourierInv_coe, Real.fourierInv_eq']
      refine integral_congr_ae (Eventually.of_forall fun ξ => ?_)
      simp [hms, mul_comm]
    have mi : Integrable m := sm.continuous.integrable_of_hasCompactSupport km
    have id1 : ∀ x, 𝓕⁻ θ x = χ x - ∫ y, χ (x - y) ∂ν := by
      intro x
      have F : Integrable (Function.uncurry fun (ξ y : ℝ) =>
          Complex.exp ((2 * π * (ξ * (x - y)) : ℝ) * I) * m ξ) (volume.prod ν) := by
        refine (mi.norm.mul_prod (integrable_const (1:ℝ))).mono' ?_ (Eventually.of_forall fun p => ?_)
        · have : Continuous (Function.uncurry fun (ξ y : ℝ) =>
              Complex.exp ((2 * π * (ξ * (x - y)) : ℝ) * I) * m ξ) := by
            have := sm.continuous
            unfold Function.uncurry; fun_prop
          exact this.aestronglyMeasurable
        · simp only [Function.uncurry, norm_mul, norm_exp_ofReal_mul_I, one_mul, mul_one, le_refl]
      have e1 : ∫ y, χ (x - y) ∂ν = ∫ ξ, Complex.exp ((2 * π * (ξ * x) : ℝ) * I) * m ξ * charFun ν (-(2 * π) * ξ) := by
        simp only [χv]
        rw [← integral_integral_swap F]
        refine integral_congr_ae (Eventually.of_forall fun ξ => ?_)
        simp only
        rw [charFun_apply_real, ← integral_const_mul]
        refine integral_congr_ae (Eventually.of_forall fun y => ?_)
        simp only
        rw [mul_right_comm (Complex.exp _) (m ξ), ← Complex.exp_add]
        congr 2
        push_cast; ring
      have i1 : Integrable (fun ξ => Complex.exp ((2 * π * (ξ * x) : ℝ) * I) * m ξ) := by
        refine mi.norm.mono' ?_ (Eventually.of_forall fun ξ => le_of_eq (by rw [norm_mul, norm_exp_ofReal_mul_I, one_mul]))
        have := sm.continuous
        exact (by fun_prop : Continuous fun ξ : ℝ => Complex.exp ((2 * π * (ξ * x) : ℝ) * I) * m ξ).aestronglyMeasurable
      have i2 : Integrable (fun ξ => Complex.exp ((2 * π * (ξ * x) : ℝ) * I) * m ξ * charFun ν (-(2 * π) * ξ)) := by
        refine i1.mul_bdd (c := ν.real univ) cs.continuous.aestronglyMeasurable (Eventually.of_forall fun ξ => ?_)
        exact norm_charFun_le _
      rw [e1, χv, ← integral_sub i1 i2, Real.fourierInv_eq']
      refine integral_congr_ae (Eventually.of_forall fun ξ => ?_)
      have n : 1 - charFun ν (-(2 * π) * ξ) ≠ 0 := sub_ne_zero.2 (ne _).symm
      have e : θ ξ = m ξ * (1 - charFun ν (-(2 * π) * ξ)) := by
        simp only [hm]; rw [inv_mul_cancel_right₀ n]
      simp only [RCLike.inner_apply, conj_trivial, smul_eq_mul]
      rw [e, mul_comm x ξ]; ring
    have χi : Integrable (fun x => χ x) := χ.integrable
    have P : Integrable (fun p : ℝ × ℝ => χ (p.1 - p.2) * h p.1) (volume.prod ν) := by
      have q : Integrable (fun p : ℝ × ℝ => ‖χ (p.1 - p.2)‖) (volume.prod ν) := by
        have cont : Continuous (fun p : ℝ × ℝ => ‖χ (p.1 - p.2)‖) :=
          (χ.continuous.comp (continuous_fst.sub continuous_snd)).norm
        rw [integrable_prod_iff' cont.aestronglyMeasurable]
        refine ⟨Eventually.of_forall fun y => (χi.comp_sub_right y).norm, ?_⟩
        have : ∀ y : ℝ, (∫ x, ‖(‖χ (x - y)‖)‖) = ∫ x, ‖χ x‖ := fun y => by
          simp only [norm_norm]
          exact integral_sub_right_eq_self (fun x => ‖χ x‖) y
        simp only [this]
        exact integrable_const _
      refine (q.mul_const M).mono' ?_ (Eventually.of_forall fun p => ?_)
      · exact ((χ.continuous.comp (continuous_fst.sub continuous_snd)).mul
          (ch.comp continuous_fst)).aestronglyMeasurable
      · rw [norm_mul]; exact mul_le_mul_of_nonneg_left (bh _) (norm_nonneg _)
    have Q : Integrable (fun p : ℝ × ℝ => χ p.1 * h (p.1 + p.2)) (volume.prod ν) := by
      refine (χi.norm.mul_prod (integrable_const M)).mono' ?_ (Eventually.of_forall fun p => ?_)
      · exact ((χ.continuous.comp continuous_fst).mul
          (ch.comp (continuous_fst.add continuous_snd))).aestronglyMeasurable
      · rw [norm_mul]; exact mul_le_mul_of_nonneg_left (bh _) (norm_nonneg _)
    have i3 : Integrable (fun x => χ x * h x) := χi.mul_bdd ch.aestronglyMeasurable (Eventually.of_forall bh)
    have i4 : Integrable (fun x => (∫ y, χ (x - y) ∂ν) * h x) := by
      refine P.integral_prod_left.congr (Eventually.of_forall fun x => ?_)
      simp only
      rw [integral_mul_const]
    have sw : ∫ x, (∫ y, χ (x - y) ∂ν) * h x = ∫ x, χ x * h x := by
      calc ∫ x, (∫ y, χ (x - y) ∂ν) * h x = ∫ x, ∫ y, χ (x - y) * h x ∂ν := by simp only [integral_mul_const]
        _ = ∫ y, (∫ x, χ (x - y) * h x) ∂ν := integral_integral_swap P
        _ = ∫ y, (∫ x, χ x * h (x + y)) ∂ν := by
            refine integral_congr_ae (Eventually.of_forall fun y => ?_)
            have := integral_add_right_eq_self (μ := volume) (fun x => χ (x - y) * h x) y
            simp only [add_sub_cancel_right] at this
            exact this.symm
        _ = ∫ x, ∫ y, χ x * h (x + y) ∂ν := (integral_integral_swap Q).symm
        _ = ∫ x, χ x * h x := by
            refine integral_congr_ae (Eventually.of_forall fun x => ?_)
            simp only
            rw [integral_const_mul, ← eqh]
    calc ∫ x, 𝓕⁻ θ x * h x = ∫ x, (χ x * h x - (∫ y, χ (x - y) ∂ν) * h x) := by
          refine integral_congr_ae (Eventually.of_forall fun x => ?_)
          simp only
          rw [id1, sub_mul]
      _ = 0 := by rw [integral_sub i3 i4, sw, sub_self]
  -- approximate identity
  intro v
  set b : ContDiffBump (0:ℝ) := ⟨1, 2, one_pos, one_lt_two⟩ with hb
  set θ0 : ℝ → ℂ := fun ξ => (b ξ : ℂ) with hθ
  have s0 : ContDiff ℝ ∞ θ0 := ofRealCLM.contDiff.comp b.contDiff
  have k0 : HasCompactSupport θ0 := b.hasCompactSupport.comp_left ofReal_zero
  set S := k0.toSchwartzMap s0 with hS
  set ψ : 𝓢(ℝ, ℂ) := 𝓕⁻ S with hψ
  have ψv : ∀ x, ψ x = 𝓕⁻ θ0 x := fun x => by
    rw [hψ, SchwartzMap.fourierInv_coe]; rfl
  have one : ∫ x, ψ x = 1 := by
    have e : 𝓕 ψ = S := by rw [hψ]; exact FourierTransform.fourier_fourierInv_eq S
    have := congrArg (fun f : 𝓢(ℝ, ℂ) => f 0) e
    simp only [SchwartzMap.fourier_coe, Real.fourier_eq', inner_zero_right, mul_zero, ofReal_zero, zero_mul,
      Complex.exp_zero, one_smul] at this
    rw [this]
    have : b 0 = 1 := b.one_of_mem_closedBall (Metric.mem_closedBall_self b.rIn_pos.le)
    show θ0 0 = 1
    simp [hθ, this]
  have key : ∀ R : ℝ, 0 < R → ∫ u, ψ u * h (v + u / R) = 0 := by
    intro R R0
    set θ : ℝ → ℂ := fun ξ => Complex.exp ((-(2 * π * (ξ * v)) : ℝ) * I) * θ0 (ξ / R) with hθR
    have sθ : ContDiff ℝ ∞ θ := by
      refine ContDiff.mul ?_ (s0.comp (contDiff_id.div_const R))
      exact ((ofRealCLM.contDiff.comp (by fun_prop : ContDiff ℝ ∞ fun ξ : ℝ => -(2 * π * (ξ * v)))).mul contDiff_const).cexp
    have kθ : HasCompactSupport θ := by
      refine HasCompactSupport.mul_left ?_
      have := k0.comp_homeomorph (Homeomorph.mulRight₀ R⁻¹ (inv_ne_zero R0.ne'))
      exact this
    have val : ∀ x, 𝓕⁻ θ x = R * ψ (R * (x - v)) := by
      intro x
      rw [ψv, Real.fourierInv_eq', Real.fourierInv_eq']
      have := Measure.integral_comp_div (fun η : ℝ => Complex.exp ((2 * π * inner ℝ η (R * (x - v)) : ℝ) * I) • θ0 η) R
      rw [abs_of_pos R0, Complex.real_smul] at this
      rw [← this]
      refine integral_congr_ae (Eventually.of_forall fun ξ => ?_)
      simp only [RCLike.inner_apply, conj_trivial, smul_eq_mul, hθR]
      rw [← mul_assoc, ← Complex.exp_add, ← add_mul, ← ofReal_add]
      congr 4
      field_simp
      ring
    have z := orth θ sθ kθ
    simp only [val, mul_assoc] at z
    rw [integral_const_mul] at z
    have z' := (mul_eq_zero.1 z).resolve_left (ofReal_ne_zero.2 R0.ne')
    have c1 := integral_sub_right_eq_self (μ := volume) (fun u => ψ (R * u) * h (v + u)) v
    simp only [add_sub_cancel] at c1
    rw [c1] at z'
    have c2 := Measure.integral_comp_mul_left (fun u => ψ u * h (v + u / R)) R
    have e : (fun x => ψ (R * x) * h (v + R * x / R)) = fun x => ψ (R * x) * h (v + x) := by
      funext x; rw [mul_div_cancel_left₀ _ R0.ne']
    rw [e, z'] at c2
    exact (smul_eq_zero.1 c2.symm).resolve_left (abs_ne_zero.2 (inv_ne_zero R0.ne'))
  have lim : Tendsto (fun n : ℕ => ∫ u, ψ u * h (v + u / (n + 1))) atTop (𝓝 (∫ u, ψ u * h v)) := by
    refine tendsto_integral_of_dominated_convergence (fun u => ‖ψ u‖ * M) (fun n => ?_)
      (ψ.integrable.norm.mul_const M) (fun n => Eventually.of_forall fun u => ?_) (Eventually.of_forall fun u => ?_)
    · exact (ψ.continuous.mul (ch.comp (by fun_prop))).aestronglyMeasurable
    · rw [norm_mul]; exact mul_le_mul_of_nonneg_left (bh _) (norm_nonneg _)
    · refine Tendsto.const_mul _ ((ch.tendsto _).comp ?_)
      have := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul u
      rw [mul_zero] at this
      have := this.const_add v
      rw [add_zero] at this
      exact this.congr fun n => by ring
  have zero : (fun n : ℕ => ∫ u, ψ u * h (v + u / (n + 1))) = fun _ => 0 := by
    funext n; exact key _ (by positivity)
  rw [zero, integral_mul_const, one, one_mul] at lim
  have : (0:ℂ) = h v := tendsto_nhds_unique tendsto_const_nhds lim
  exact ofReal_eq_zero.1 this.symm

end
end Smol1
