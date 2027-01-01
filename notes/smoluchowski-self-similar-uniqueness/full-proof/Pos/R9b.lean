import Pos.R9a
import Pos.Gam1
/-! The pairing of the past with `N` futures, and the multiplier structure with arbitrary short coefficients. -/
open MeasureTheory Set Filter Topology Real Bio.smoluchowski_self_similar_uniqueness
namespace Smol1
noncomputable section

/-- positivity of the arrow-shaped quadratic form left after pairing `N` futures -/
def r9Q (N : ℕ) (f η θ : ℕ → ℝ) (v τ γ D : ℝ) : Prop := ∀ (a y : ℝ) (b : ℕ → ℝ),
  0 ≤ v * (1 - γ) * a ^ 2
    + ∑ i ∈ Finset.range N, (η i * (i + 1 + γ) * b i ^ 2 + 2 * (θ i * (i / 2 + γ)) * a * b i
        + y * b i * (-(f i * (i + 1 + τ)) - η i + θ i))
    + y * a * (1 - τ - v - ∑ i ∈ Finset.range N, θ i) + ((∑ i ∈ Finset.range N, f i) + D - 1) * y ^ 2

lemma r9Q_mono {N : ℕ} {f η θ : ℕ → ℝ} {v τ γ D D' : ℝ} (h : r9Q N f η θ v τ γ D) (hD : D ≤ D') : r9Q N f η θ v τ γ D' := by
  intro a y b
  refine (h a y b).trans ?_
  have := mul_le_mul_of_nonneg_right hD (sq_nonneg y)
  linarith

lemma r9Q_of {N : ℕ} {f η θ : ℕ → ℝ} {v τ γ D E F G : ℝ} (r0 : ∀ i ∈ Finset.range N, 0 < η i * (i + 1 + γ))
    (hE : E = v * (1 - γ) - ∑ i ∈ Finset.range N, (θ i * (i / 2 + γ)) ^ 2 / (η i * (i + 1 + γ)))
    (hF : F = (1 - τ - v - ∑ i ∈ Finset.range N, θ i) / 2
      - ∑ i ∈ Finset.range N, (θ i * (i / 2 + γ)) * (-(f i * (i + 1 + τ)) - η i + θ i) / (2 * (η i * (i + 1 + γ))))
    (hG : G = (∑ i ∈ Finset.range N, f i) + D - 1
      - ∑ i ∈ Finset.range N, (-(f i * (i + 1 + τ)) - η i + θ i) ^ 2 / (4 * (η i * (i + 1 + γ))))
    (E0 : 0 < E) (det : F ^ 2 ≤ E * G) : r9Q N f η θ v τ γ D := by
  intro a y b
  set r : ℕ → ℝ := fun i => η i * (i + 1 + γ) with hr
  set u : ℕ → ℝ := fun i => θ i * (i / 2 + γ) with hu
  set c : ℕ → ℝ := fun i => -(f i * (i + 1 + τ)) - η i + θ i with hcc
  have key : ∑ i ∈ Finset.range N, (r i * b i ^ 2 + 2 * u i * a * b i + y * b i * c i)
      = ∑ i ∈ Finset.range N, r i * (b i + (u i * a + c i * y / 2) / r i) ^ 2
        - (∑ i ∈ Finset.range N, u i ^ 2 / r i) * a ^ 2 - 2 * (∑ i ∈ Finset.range N, u i * c i / (2 * r i)) * a * y
        - (∑ i ∈ Finset.range N, c i ^ 2 / (4 * r i)) * y ^ 2 := by
    simp only [Finset.mul_sum, Finset.sum_mul, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i hi => ?_
    have : r i ≠ 0 := (r0 i hi).ne'
    field_simp
    ring
  have sq : 0 ≤ ∑ i ∈ Finset.range N, r i * (b i + (u i * a + c i * y / 2) / r i) ^ 2 :=
    Finset.sum_nonneg fun i hi => mul_nonneg (r0 i hi).le (sq_nonneg _)
  have q : 0 ≤ E * a ^ 2 + 2 * F * a * y + G * y ^ 2 := by
    have : 0 ≤ E * (E * a ^ 2 + 2 * F * a * y + G * y ^ 2) := by
      have e : E * (E * a ^ 2 + 2 * F * a * y + G * y ^ 2) = (E * a + F * y) ^ 2 + (E * G - F ^ 2) * y ^ 2 := by ring
      rw [e]; exact add_nonneg (sq_nonneg _) (mul_nonneg (sub_nonneg.2 det) (sq_nonneg _))
    exact nonneg_of_mul_nonneg_right this E0
  change 0 ≤ v * (1 - γ) * a ^ 2 + ∑ i ∈ Finset.range N, (r i * b i ^ 2 + 2 * u i * a * b i + y * b i * c i)
    + y * a * (1 - τ - v - ∑ i ∈ Finset.range N, θ i) + ((∑ i ∈ Finset.range N, f i) + D - 1) * y ^ 2
  change E = v * (1 - γ) - ∑ i ∈ Finset.range N, u i ^ 2 / r i at hE
  change F = (1 - τ - v - ∑ i ∈ Finset.range N, θ i) / 2 - ∑ i ∈ Finset.range N, u i * c i / (2 * r i) at hF
  change G = (∑ i ∈ Finset.range N, f i) + D - 1 - ∑ i ∈ Finset.range N, c i ^ 2 / (4 * r i) at hG
  rw [key]
  rw [hE, hF, hG] at q
  linarith

lemma r9_short {j τ : ℝ} (j0 : 0 < j) (j1 : j < 1) (τ0 : 0 ≤ τ) (τ1 : τ < 1) {M M' Y Y' K : ℝ → ℝ} {δ CK : ℝ} (δ0 : 0 < δ)
    (M0 : ∀ t, 0 < M t) (dM : ∀ t, HasDerivAt M (M t * M' t) t) (dY : ∀ t, HasDerivAt Y (Y' t) t)
    (g1 : ∀ t, δ ≤ 1 - τ - M' t / 2) (g2 : ∀ t, δ ≤ 1 + τ + M' t / 2)
    (i1 : Integrable fun t => M t * Y t ^ 2) (i2 : Integrable fun t => M t * Y' t ^ 2)
    (mK : Measurable K) (bK : ∀ t, |K t| ≤ CK) (N : ℕ) (f η θ : ℕ → ℝ) (v : ℝ) (hf : ∀ i ∈ Finset.range N, f i ≤ hc j (i + 1) / j)
    (psd : ∀ t, r9Q N f η θ v τ (τ + M' t / 2) ((1 - j ^ 2 - K t) / j + M' t / 2 *
      ((∑' i : ℕ, hc j (i + 1) / j / (i + 1 + (τ + M' t / 2))) - ∑ i ∈ Finset.range N, f i / (i + 1 + (τ + M' t / 2))))) :
    ShortLB j τ M K Y := by
  obtain ⟨mM', ⟨iA, iYA, dA, eqA⟩, FB, iS, FN⟩ := r9_pr_short j0 j1 τ0 τ1 δ0 M0 dM dY g1 g2 i1 i2
  obtain ⟨iT, le⟩ := FN N
  have cM : Continuous M := continuous_iff_continuousAt.2 fun t => (dM t).continuousAt
  have cY : Continuous Y := continuous_iff_continuousAt.2 fun t => (dY t).continuousAt
  have mM := cM.measurable
  have mY := cY.measurable
  set A := Lf (1 - τ) Y with hA
  set B : ℕ → ℝ → ℝ := fun i => Rf (i + 1 + τ) Y with hB
  have dB : ∀ (i : ℕ) t, HasDerivAt (B i) ((i + 1 + τ) * B i t - Y t) t := fun i => (FB i).2.2.1
  have iB : ∀ i, Integrable fun t => M t * B i t ^ 2 := fun i => (FB i).1
  have iYB : ∀ i, Integrable fun t => M t * Y t * B i t := fun i => (FB i).2.1
  have mA : Measurable A := (continuous_iff_continuousAt.2 fun t => (dA t).continuousAt).measurable
  have mB : ∀ i, Measurable (B i) := fun i => (continuous_iff_continuousAt.2 fun t => (dB i t).continuousAt).measurable
  have iAB : ∀ i, Integrable fun t => M t * A t * B i t := fun i => (pr_pair one_pos mM M0 mA (mB i) iA (iB i)).1
  set γ : ℝ → ℝ := fun t => τ + M' t / 2 with hγ
  have mγ : Measurable γ := by simp only [hγ]; fun_prop
  have gb : ∀ t, |γ t| ≤ 1 := fun t => abs_le.2 ⟨by simp only [hγ]; linarith [g2 t], by simp only [hγ]; linarith [g1 t]⟩
  have gl : ∀ (i : ℕ) t, δ ≤ i + 1 + γ t := fun i t => by
    have : (0:ℝ) ≤ i := Nat.cast_nonneg i
    simp only [hγ]; linarith [g2 t]
  have gp : ∀ (i : ℕ) t, (0:ℝ) < i + 1 + γ t := fun i t => δ0.trans_le (gl i t)
  have wb : ∀ (i : ℕ) t, |M' t / 2 / (i + 1 + γ t)| ≤ 2 / δ := fun i t => by
    rw [abs_div, abs_of_pos (gp i t)]
    refine div_le_div₀ zero_le_two ?_ δ0 (gl i t)
    exact abs_le.2 ⟨by linarith [g2 t], by linarith [g1 t]⟩
  -- integrability of the weighted pieces
  have bm : ∀ (g u : ℝ → ℝ) (C : ℝ), Measurable g → (∀ t, |g t| ≤ C) → Integrable u → Integrable fun t => g t * u t :=
    fun g u C mg bg iu => iu.bdd_mul mg.aestronglyMeasurable (.of_forall bg)
  have iw : ∀ i : ℕ, Integrable fun t => M t * Y t ^ 2 * (M' t / 2 / (i + 1 + γ t)) := fun i =>
    (bm _ _ (2 / δ) (by fun_prop) (wb i) i1).congr (.of_forall fun t => by ring)
  set T : ℝ → ℝ := fun t => M t * Y t ^ 2 * ∑' i : ℕ, hc j (i + N + 1) * (M' t / 2) / (((i + N : ℕ) : ℝ) + 1 + τ + M' t / 2)
    with hT
  set L : ℝ → ℝ := fun t => (1 - j ^ 2 - K t) / j with hL
  have iL : Integrable fun t => M t * Y t ^ 2 * L t := by
    refine (bm L _ ((|1 - j ^ 2| + CK) / j) (by simp only [hL]; fun_prop) (fun t => ?_) i1).congr (.of_forall fun t => by ring)
    simp only [hL]; rw [abs_div, abs_of_pos j0]
    exact div_le_div_of_nonneg_right ((abs_sub _ _).trans (add_le_add le_rfl (bK t))) j0.le
  set D : ℝ → ℝ := fun t => L t + M' t / 2 *
      ((∑' i : ℕ, hc j (i + 1) / j / (i + 1 + γ t)) - ∑ i ∈ Finset.range N, f i / (i + 1 + γ t)) with hD
  -- the tail identity
  have hsm : ∀ t, Summable fun i : ℕ => hc j (i + 1) / j / (i + 1 + γ t) := fun t => by
    have s1 : Summable fun i : ℕ => hc j (i + 1) / (i + 1) / (j * δ) * 1 :=
      ((summable_hc_div j0 j1).div_const _).mul_right 1
    refine Summable.of_nonneg_of_le (fun i => div_nonneg (div_nonneg (hc_nonneg j0 j1.le _) j0.le) (gp i t).le) (fun i => ?_) s1
    have c0 := hc_nonneg j0 j1.le (i + 1)
    have i0 : (0:ℝ) ≤ i := Nat.cast_nonneg i
    have d1 : δ ≤ 1 := by
      have := g1 0; have := g2 0; linarith
    have h : δ * (i + 1) ≤ i + 1 + γ t := by
      have h1 := gl 0 t
      rw [Nat.cast_zero, zero_add] at h1
      nlinarith [mul_le_mul_of_nonneg_right d1 i0]
    rw [mul_one, div_div, div_div]
    refine div_le_div_of_nonneg_left c0 (by positivity) ?_
    have := mul_le_mul_of_nonneg_left h j0.le
    linarith
  have tail : ∀ t, T t = j * (M t * Y t ^ 2 * (D t - L t))
      - ∑ i ∈ Finset.range N, (hc j (i + 1) - j * f i) * (M t * Y t ^ 2 * (M' t / 2 / (i + 1 + γ t))) := fun t => by
    have e := (hsm t).sum_add_tsum_nat_add N
    have e1 : (∑' i : ℕ, hc j (i + N + 1) * (M' t / 2) / (((i + N : ℕ) : ℝ) + 1 + τ + M' t / 2))
        = j * (M' t / 2) * ∑' i : ℕ, hc j (i + N + 1) / j / (((i + N : ℕ) : ℝ) + 1 + γ t) := by
      rw [← tsum_mul_left]; congr 1; funext i
      have := j0.ne'
      simp only [hγ, ← add_assoc]; field_simp
    have e2 : ∑ i ∈ Finset.range N, (hc j (i + 1) - j * f i) * (M t * Y t ^ 2 * (M' t / 2 / (i + 1 + γ t)))
        = j * (M t * Y t ^ 2) * (M' t / 2) * ((∑ i ∈ Finset.range N, hc j (i + 1) / j / (i + 1 + γ t))
          - ∑ i ∈ Finset.range N, f i / (i + 1 + γ t)) := by
      rw [← Finset.sum_sub_distrib, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      have := j0.ne'
      field_simp
    simp only [hT, hD]
    rw [e1, e2, ← e]
    ring
  have iD : Integrable fun t => M t * Y t ^ 2 * D t := by
    have s : Integrable fun t => ∑ i ∈ Finset.range N, (hc j (i + 1) - j * f i) * (M t * Y t ^ 2 * (M' t / 2 / (i + 1 + γ t))) :=
      integrable_finsetSum _ fun i _ => (iw i).const_mul _
    refine (((iT.add s).div_const j).add iL).congr (.of_forall fun t => ?_)
    have := j0.ne'
    simp only [Pi.add_apply]
    rw [tail t]
    generalize (∑ i ∈ Finset.range N, (hc j (i + 1) - j * f i) * (M t * Y t ^ 2 * (M' t / 2 / (i + 1 + γ t)))) = z
    field_simp; ring
  -- the quadratic identity
  set g : ℝ → ℝ := fun t => M t * (-v * A t ^ 2 / 2 + ∑ i ∈ Finset.range N, (η i * B i t ^ 2 / 2 + θ i * A t * B i t)) with hg
  set g' : ℝ → ℝ := fun t => (v * (1 - γ t)) * (M t * A t ^ 2)
      + ∑ i ∈ Finset.range N, ((η i * (i + 1 + γ t)) * (M t * B i t ^ 2) + (2 * (θ i * (i / 2 + γ t))) * (M t * A t * B i t)
          + (θ i - η i) * (M t * Y t * B i t))
      + (-v - ∑ i ∈ Finset.range N, θ i) * (M t * Y t * A t) with hg'
  have dg : ∀ t, HasDerivAt g (g' t) t := fun t => by
    have s := HasDerivAt.fun_sum (u := Finset.range N) fun i (_ : i ∈ Finset.range N) =>
      ((((dB i t).pow 2).const_mul (η i)).div_const 2).add (((dA t).const_mul (θ i)).mul (dB i t))
    have h := (dM t).mul (((((dA t).pow 2).const_mul (-v)).div_const 2).add s)
    refine h.congr_deriv ?_
    simp only [hg', Pi.add_apply, Pi.pow_apply, Pi.mul_apply]
    have e1 : (-∑ i ∈ Finset.range N, θ i) * (M t * Y t * A t) = ∑ i ∈ Finset.range N, -(θ i) * (M t * Y t * A t) := by
      rw [← Finset.sum_neg_distrib, Finset.sum_mul]
    have e2 : M t * M' t * (-v * A t ^ 2 / 2 + ∑ i ∈ Finset.range N, (η i * B i t ^ 2 / 2 + θ i * A t * B i t))
        + M t * (-v * (((2:ℕ):ℝ) * A t ^ (2 - 1) * (Y t - (1 - τ) * A t)) / 2
          + ∑ i ∈ Finset.range N, (η i * (((2:ℕ):ℝ) * B i t ^ (2 - 1) * ((i + 1 + τ) * B i t - Y t)) / 2
            + (θ i * (Y t - (1 - τ) * A t) * B i t + θ i * A t * ((i + 1 + τ) * B i t - Y t))))
        = v * (1 - γ t) * (M t * A t ^ 2) + (-v) * (M t * Y t * A t)
          + ∑ i ∈ Finset.range N, ((η i * (i + 1 + γ t)) * (M t * B i t ^ 2) + (2 * (θ i * (i / 2 + γ t))) * (M t * A t * B i t)
            + (θ i - η i) * (M t * Y t * B i t) + -(θ i) * (M t * Y t * A t)) := by
      rw [mul_add, mul_add, Finset.mul_sum, Finset.mul_sum]
      have e3 : ∑ i ∈ Finset.range N, ((η i * (i + 1 + γ t)) * (M t * B i t ^ 2) + (2 * (θ i * (i / 2 + γ t))) * (M t * A t * B i t)
            + (θ i - η i) * (M t * Y t * B i t) + -(θ i) * (M t * Y t * A t))
          = ∑ i ∈ Finset.range N, M t * M' t * (η i * B i t ^ 2 / 2 + θ i * A t * B i t)
            + ∑ i ∈ Finset.range N, M t * (η i * (((2:ℕ):ℝ) * B i t ^ (2 - 1) * ((i + 1 + τ) * B i t - Y t)) / 2
              + (θ i * (Y t - (1 - τ) * A t) * B i t + θ i * A t * ((i + 1 + τ) * B i t - Y t))) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ => ?_
        simp only [hγ]; push_cast; ring
      rw [e3]
      simp only [hγ]; push_cast; ring
    rw [e2, Finset.sum_add_distrib, ← e1]
    ring
  have ig : Integrable g := by
    have s : Integrable fun t => ∑ i ∈ Finset.range N, (η i / 2 * (M t * B i t ^ 2) + θ i * (M t * A t * B i t)) :=
      integrable_finsetSum _ fun i _ => ((iB i).const_mul _).add ((iAB i).const_mul _)
    refine ((iA.const_mul (-v / 2)).add s).congr (.of_forall fun t => ?_)
    simp only [hg, Pi.add_apply]
    rw [mul_add, Finset.mul_sum]
    congr 1
    · ring
    · exact Finset.sum_congr rfl fun i _ => by ring
  have ig' : Integrable g' := by
    have c1 : Integrable fun t => (v * (1 - γ t)) * (M t * A t ^ 2) := by
      refine bm _ _ (|v| * 2) (by fun_prop) (fun t => ?_) iA
      have h := abs_le.1 (gb t)
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left (abs_le.2 ⟨by linarith, by linarith⟩) (abs_nonneg _)
    have s : Integrable fun t => ∑ i ∈ Finset.range N, ((η i * (i + 1 + γ t)) * (M t * B i t ^ 2)
        + (2 * (θ i * (i / 2 + γ t))) * (M t * A t * B i t) + (θ i - η i) * (M t * Y t * B i t)) := by
      refine integrable_finsetSum _ fun i _ => (Integrable.add ?_ ?_).add ((iYB i).const_mul _)
      · refine bm _ _ (|η i| * (i + 2)) (by fun_prop) (fun t => ?_) (iB i)
        have h := abs_le.1 (gb t)
        have i0 : (0:ℝ) ≤ i := Nat.cast_nonneg i
        rw [abs_mul]
        exact mul_le_mul_of_nonneg_left (abs_le.2 ⟨by linarith, by linarith⟩) (abs_nonneg _)
      · refine bm _ _ (2 * (|θ i| * (i + 1))) (by fun_prop) (fun t => ?_) (iAB i)
        have h := abs_le.1 (gb t)
        have i0 : (0:ℝ) ≤ i := Nat.cast_nonneg i
        rw [abs_mul, abs_two, abs_mul]
        exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (abs_le.2 ⟨by linarith, by linarith⟩) (abs_nonneg _)) zero_le_two
    exact (c1.add s).add (iYA.const_mul _)
  have z := integral_eq_zero_of_hasDerivAt_of_integrable dg ig' ig
  -- assembly
  have le1 : ∀ i ∈ Finset.range N, j * f i * (∫ t, M t * Y t * (Y t - (i + 1 + τ) * B i t))
      + (hc j (i + 1) - j * f i) * (∫ t, M t * Y t ^ 2 * (M' t / 2 / (i + 1 + γ t)))
      ≤ ∫ t, hc j (i + 1) * (M t * Y t * (Y t - (i + 1 + τ) * B i t)) := fun i hi => by
    have h := (FB i).2.2.2
    have e : (fun t => M t * Y t ^ 2 * (hc j (i + 1) * (M' t / 2) / (i + 1 + τ + M' t / 2)))
        = fun t => hc j (i + 1) * (M t * Y t ^ 2 * (M' t / 2 / (i + 1 + γ t))) := by
      funext t; simp only [hγ, ← add_assoc]; ring
    rw [e, integral_const_mul, integral_const_mul] at h
    have cp : 0 < hc j (i + 1) := by
      rw [hc_eq]
      have := pf_pos j0 (i + 1)
      have : (0:ℝ) < 1 + j / (((i + 1 : ℕ) : ℝ) + 1) := by positivity
      have : 0 < 1 - j := by linarith
      positivity
    have h' := le_of_mul_le_mul_left h cp
    have c : 0 ≤ hc j (i + 1) - j * f i := by
      have := (le_div_iff₀ j0).1 (hf i hi); linarith
    have := mul_le_mul_of_nonneg_left h' c
    rw [integral_const_mul]
    change _ ≤ hc j (i + 1) * ∫ t, M t * Y t * (Y t - (i + 1 + τ) * Rf (i + 1 + τ) Y t)
    linarith
  have sum1 := Finset.sum_le_sum le1
  have iG : ∀ i, Integrable fun t => M t * Y t * (Y t - (i + 1 + τ) * B i t) := fun i => by
    refine (i1.sub ((iYB i).const_mul (i + 1 + τ))).congr (.of_forall fun t => ?_)
    simp only [Pi.sub_apply]; ring
  set P : ℝ → ℝ := fun t => (1 - τ) * (M t * Y t * A t)
      + (∑ i ∈ Finset.range N, f i * (M t * Y t * (Y t - (i + 1 + τ) * B i t)))
      + (M t * Y t ^ 2 * D t - M t * Y t ^ 2) + g' t with hP
  have P0 : 0 ≤ ∫ t, P t := integral_nonneg fun t => by
    have h := mul_nonneg (M0 t).le (psd t (A t) (Y t) (fun i => B i t))
    refine h.trans_eq ?_
    have e : ∑ i ∈ Finset.range N, f i * (M t * Y t * (Y t - (i + 1 + τ) * B i t))
        + ∑ i ∈ Finset.range N, ((η i * (i + 1 + γ t)) * (M t * B i t ^ 2) + (2 * (θ i * (i / 2 + γ t))) * (M t * A t * B i t)
          + (θ i - η i) * (M t * Y t * B i t))
        = M t * ∑ i ∈ Finset.range N, (η i * (i + 1 + γ t) * B i t ^ 2 + 2 * (θ i * (i / 2 + γ t)) * A t * B i t
            + Y t * B i t * (-(f i * (i + 1 + τ)) - η i + θ i))
          + M t * Y t ^ 2 * ∑ i ∈ Finset.range N, f i := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ => by ring
    change M t * (v * (1 - γ t) * A t ^ 2
      + (∑ i ∈ Finset.range N, (η i * (i + 1 + γ t) * B i t ^ 2 + 2 * (θ i * (i / 2 + γ t)) * A t * B i t
          + Y t * B i t * (-(f i * (i + 1 + τ)) - η i + θ i)))
      + Y t * A t * (1 - τ - v - ∑ i ∈ Finset.range N, θ i) + ((∑ i ∈ Finset.range N, f i) + D t - 1) * Y t ^ 2) = P t
    simp only [hP, hg']
    linear_combination -e
  have sF : Integrable fun t => ∑ i ∈ Finset.range N, f i * (M t * Y t * (Y t - (i + 1 + τ) * B i t)) :=
    integrable_finsetSum _ fun i _ => (iG i).const_mul _
  have a1 := iYA.const_mul (1 - τ)
  have iDD := iD.sub i1
  have eP : ∫ t, P t = (1 - τ) * (∫ t, M t * Y t * A t)
      + (∑ i ∈ Finset.range N, f i * ∫ t, M t * Y t * (Y t - (i + 1 + τ) * B i t))
      + ((∫ t, M t * Y t ^ 2 * D t) - ∫ t, M t * Y t ^ 2) := by
    have h1 : ∫ t, P t = (∫ t, ((1 - τ) * (M t * Y t * A t)
        + (∑ i ∈ Finset.range N, f i * (M t * Y t * (Y t - (i + 1 + τ) * B i t)))
        + (M t * Y t ^ 2 * D t - M t * Y t ^ 2))) + ∫ t, g' t :=
      integral_add ((a1.add sF).add iDD) ig'
    have h2 : (∫ t, ((1 - τ) * (M t * Y t * A t)
        + (∑ i ∈ Finset.range N, f i * (M t * Y t * (Y t - (i + 1 + τ) * B i t)))
        + (M t * Y t ^ 2 * D t - M t * Y t ^ 2)))
        = (∫ t, (1 - τ) * (M t * Y t * A t)
          + ∑ i ∈ Finset.range N, f i * (M t * Y t * (Y t - (i + 1 + τ) * B i t)))
          + ∫ t, (M t * Y t ^ 2 * D t - M t * Y t ^ 2) := integral_add (a1.add sF) iDD
    have h3 : (∫ t, (1 - τ) * (M t * Y t * A t)
          + ∑ i ∈ Finset.range N, f i * (M t * Y t * (Y t - (i + 1 + τ) * B i t)))
        = (∫ t, (1 - τ) * (M t * Y t * A t))
          + ∫ t, ∑ i ∈ Finset.range N, f i * (M t * Y t * (Y t - (i + 1 + τ) * B i t)) := integral_add a1 sF
    rw [h1, z, add_zero, h2, h3, integral_sub iD i1, integral_const_mul,
      integral_finsetSum _ fun i _ => (iG i).const_mul _]
    simp only [integral_const_mul]
  -- the tail
  have eT : ∫ t, T t = j * ((∫ t, M t * Y t ^ 2 * D t) - ∫ t, M t * Y t ^ 2 * L t)
      - ∑ i ∈ Finset.range N, (hc j (i + 1) - j * f i) * ∫ t, M t * Y t ^ 2 * (M' t / 2 / (i + 1 + γ t)) := by
    have s : Integrable fun t => ∑ i ∈ Finset.range N, (hc j (i + 1) - j * f i) * (M t * Y t ^ 2 * (M' t / 2 / (i + 1 + γ t))) :=
      integrable_finsetSum _ fun i _ => (iw i).const_mul _
    have dl := (iD.sub iL).const_mul j
    have e : T = fun t => j * (M t * Y t ^ 2 * D t - M t * Y t ^ 2 * L t)
        - ∑ i ∈ Finset.range N, (hc j (i + 1) - j * f i) * (M t * Y t ^ 2 * (M' t / 2 / (i + 1 + γ t))) := by
      funext t; rw [tail t]; ring
    have h1 : ∫ t, T t = (∫ t, j * (M t * Y t ^ 2 * D t - M t * Y t ^ 2 * L t))
        - ∫ t, ∑ i ∈ Finset.range N, (hc j (i + 1) - j * f i) * (M t * Y t ^ 2 * (M' t / 2 / (i + 1 + γ t))) := by
      rw [e]; exact integral_sub dl s
    rw [h1, integral_const_mul, integral_sub iD iL, integral_finsetSum _ fun i _ => (iw i).const_mul _]
    simp only [integral_const_mul]
  have eK : ∫ t, M t * K t * Y t ^ 2 = (1 - j ^ 2) * (∫ t, M t * Y t ^ 2) - j * ∫ t, M t * Y t ^ 2 * L t := by
    rw [← integral_const_mul, ← integral_const_mul, ← integral_sub (i1.const_mul _) (iL.const_mul _)]
    congr 1; funext t
    have := j0.ne'
    simp only [hL]; field_simp; ring
  unfold ShortLB
  have r : ∫ t, M t * Y t * ((1 - j ^ 2 - j) * Y t + j * (1 - τ) * Lf (1 - τ) Y t
        + ∑' i : ℕ, hc j (i + 1) * (Y t - (i + 1 + τ) * Rf (i + 1 + τ) Y t))
      = (1 - j ^ 2 - j) * (∫ t, M t * Y t ^ 2) + j * (1 - τ) * (∫ t, M t * Y t * A t)
        + ∫ t, M t * Y t * ∑' i : ℕ, hc j (i + 1) * (Y t - (i + 1 + τ) * Rf (i + 1 + τ) Y t) := by
    rw [← integral_const_mul, ← integral_const_mul]
    have a := i1.const_mul (1 - j ^ 2 - j)
    have b := iYA.const_mul (j * (1 - τ))
    have ab := a.add b
    erw [← integral_add a b, ← integral_add ab iS]
    congr 1; funext t; simp only [Pi.add_apply, hA]; ring
  rw [r, eK]
  change _ + ∫ t, T t ≤ _ at le
  rw [eT] at le
  rw [eP] at P0
  have P1 := mul_nonneg j0.le P0
  rw [Finset.sum_add_distrib] at sum1
  have q : ∑ i ∈ Finset.range N, j * f i * (∫ t, M t * Y t * (Y t - (i + 1 + τ) * B i t))
      = j * ∑ i ∈ Finset.range N, f i * ∫ t, M t * Y t * (Y t - (i + 1 + τ) * B i t) := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by ring
  have le' : (∑ i ∈ Finset.range N, ∫ t, hc j (i + 1) * (M t * Y t * (Y t - (i + 1 + τ) * B i t)))
      + (j * ((∫ t, M t * Y t ^ 2 * D t) - ∫ t, M t * Y t ^ 2 * L t)
        - ∑ i ∈ Finset.range N, (hc j (i + 1) - j * f i) * ∫ t, M t * Y t ^ 2 * (M' t / 2 / (i + 1 + γ t)))
      ≤ ∫ t, M t * Y t * ∑' i : ℕ, hc j (i + 1) * (Y t - (i + 1 + τ) * Rf (i + 1 + τ) Y t) := le
  rw [q] at sum1
  linarith
end
end Smol1
