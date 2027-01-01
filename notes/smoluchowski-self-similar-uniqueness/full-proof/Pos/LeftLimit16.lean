import Pos.LeftLimit15
import Pos.Prim1
/-! The mixture representation (CONTINUATION-SHORT 2): the kernel identity of Part III, averaged against `f`. -/
open MeasureTheory Set Filter Topology Real Bio.smoluchowski_self_similar_uniqueness
namespace Smol1
noncomputable section

/-- rates, sides and masses of the one-sided exponential averages -/
def rr (b : ℝ) : ℕ → ℝ
  | 0 => b
  | k + 1 => k + 1 - b
def sg : ℕ → ℝ
  | 0 => 1
  | _ => -1
def mm (a : ℝ) : ℕ → ℝ
  | 0 => a
  | 1 => 1 - a ^ 2
  | k + 2 => hc a (k + 1)

lemma rr_le {b : ℝ} (b2 : b < 1 / 2) (n : ℕ) : b ≤ rr b n := by
  rcases n with _ | k
  · exact le_rfl
  · simp only [rr]; linarith only [b2, Nat.cast_nonneg (α := ℝ) k]
lemma sg_or (n : ℕ) : sg n = 1 ∨ sg n = -1 := by
  rcases n with _ | k
  exacts [Or.inl rfl, Or.inr rfl]
lemma mm_nn {a : ℝ} (a0 : 0 < a) (a1 : a < 1) : ∀ n, 0 ≤ mm a n
  | 0 => a0.le
  | 1 => by simp only [mm]; nlinarith only [a0, a1]
  | k + 2 => (pr_hc a0 a1 one_pos).1 k

/-- the one-sided exponential kernel -/
def ru (r σ u : ℝ) : ℝ := (Ioi 0).indicator (fun y => exp (-(r * y))) (σ * u)

lemma ru_int {σ : ℝ} (s : σ = 1 ∨ σ = -1) (r : ℝ) (g : ℝ → ℝ) :
    ∫ u, ru r σ u * g u = ∫ y in Ioi 0, exp (-(r * y)) * g (σ * y) := by
  have e : ∀ u, ru r σ u * g u = (Ioi 0).indicator (fun y => exp (-(r * y)) * g (σ * y)) (σ * u) := fun u => by
    have : σ * (σ * u) = u := by rcases s with rfl | rfl <;> ring
    unfold ru
    by_cases h : σ * u ∈ Ioi 0
    · rw [indicator_of_mem h, indicator_of_mem h, this]
    · rw [indicator_of_notMem h, indicator_of_notMem h, zero_mul]
  simp only [e]
  rw [← integral_indicator measurableSet_Ioi]
  rcases s with rfl | rfl
  · simp only [one_mul]
  · simp only [neg_one_mul]; exact integral_neg_eq_self (fun u => (Ioi 0).indicator (fun y => exp (-(r * y)) * g (-y)) u) _

lemma ru_ker {r σ : ℝ} (r0 : 0 < r) (s : σ = 1 ∨ σ = -1) : ∫ u, ru r σ u = r⁻¹ ∧ Ker (ru r σ) := by
  have I : ∫ u, ru r σ u = r⁻¹ := by simpa [(pr_eint r0).2] using ru_int s r fun _ => 1
  refine ⟨I, .of r0 ((Measurable.indicator (by fun_prop) measurableSet_Ioi).comp (measurable_const_mul σ))
    (fun u => indicator_nonneg (fun _ _ => (exp_pos _).le) _) (fun u => ?_) (by rw [I]; exact inv_pos.2 r0)⟩
  unfold ru
  by_cases h : 0 < σ * u
  · have a : |u| = σ * u := by
      rw [← abs_of_pos h, abs_mul]; rcases s with rfl | rfl <;> simp
    rw [indicator_of_mem (show σ * u ∈ Ioi 0 from h), a]
  · rw [indicator_of_notMem (show σ * u ∉ Ioi 0 from h)]; exact (exp_pos _).le

/-- an exponential average solves a first-order equation -/
lemma ru_deriv {r σ : ℝ} (r0 : 0 < r) (s : σ = 1 ∨ σ = -1) {Z : ℝ → ℝ} (cZ : Continuous Z) {M : ℝ}
    (bZ : ∀ x, |Z x| ≤ M) (v : ℝ) : HasDerivAt (Av (ru r σ) Z) (σ * r * (Av (ru r σ) Z v - Z v)) v := by
  have i : ∀ g : ℝ → ℝ, Continuous g → (∀ x, |g x| ≤ M) → ∀ t, IntegrableOn (fun y => exp (-(r * y)) * g y) (Ioi t) :=
    fun g c b t => by
      have := exp_neg_integrableOn_Ioi t r0
      simp only [neg_mul] at this
      exact this.mul_bdd (c := M) c.aestronglyMeasurable (ae_of_all _ fun x => b x)
  have e : ∀ v, Av (ru r σ) Z v = r * ∫ y in Ioi 0, exp (-(r * y)) * Z (v + σ * y) := fun v => by
    rw [Av, ru_int s r fun u => Z (v + u), (ru_ker r0 s).1, div_inv_eq_mul, mul_comm]
  rcases s with rfl | rfl
  · have e' : Av (ru r 1) Z = fun v => r * Rf r Z v := funext fun v => by rw [e]; simp only [Rf, one_mul]
    rw [e']
    exact ((pr_Rf_deriv cZ (i Z cZ bZ) v).const_mul r).congr_deriv (by ring)
  · have e' : Av (ru r (-1)) Z = fun v => r * Lf r Z v := funext fun v => by
      rw [e]; simp only [Lf, neg_one_mul, sub_eq_add_neg]
    rw [e']
    exact ((pr_Lf_deriv cZ (i _ (cZ.comp continuous_neg) fun x => bZ _) v).const_mul r).congr_deriv (by ring)

/-- averaging against a convolution is averaging twice -/
lemma Av_conv {H K f : ℝ → ℝ} (h : Ker H) (k : Ker K) (cK : Continuous K) (cf : Continuous f) {C : ℝ}
    (bf : ∀ x, 0 ≤ f x ∧ f x ≤ C) (v : ℝ) : Integrable (fun z => (∫ u, H u * K (z - u)) * f (v + z)) ∧
    ∫ z, (∫ u, H u * K (z - u)) * f (v + z) = (∫ u, H u) * (∫ u, K u) * Av H (Av K f) v := by
  have ab : ∀ x, |f x| ≤ C := fun x => by rw [abs_of_nonneg (bf x).1]; exact (bf x).2
  obtain ⟨cA, bA⟩ := Av_bounds k cf le_rfl bf
  set F : ℝ → ℝ → ℝ := fun u z => H u * (K (z - u) * f (v + z)) with hF
  have e1 : ∀ u z, K (z - u) * f (v + z) = (fun w => K w * f (v + u + w)) (z - u) := fun u z => by
    simp only; congr 2; ring
  have A : ∀ u, ∫ z, F u z = (∫ u, K u) * (H u * Av K f (v + u)) := fun u => by
    simp only [hF, integral_const_mul, e1]
    rw [integral_sub_right_eq_self (fun w => K w * f (v + u + w)) u, Av]
    have := k.pos.ne'
    field_simp
  have I : Integrable (Function.uncurry F) (volume.prod volume) := by
    have m : AEStronglyMeasurable (Function.uncurry F) (volume.prod volume) :=
      ((h.m.comp measurable_fst).mul (Continuous.measurable (by fun_prop))).aestronglyMeasurable
    refine (integrable_prod_iff m).2 ⟨ae_of_all _ fun u => ?_, ?_⟩
    · simp only [Function.uncurry, hF, e1]
      exact ((Av_int k cf ab (v + u)).comp_sub_right u).const_mul _
    · refine ((Av_int h cA (fun x => (abs_of_nonneg (bA x).1).le.trans (bA x).2) v).const_mul (∫ u, K u)).congr
        (ae_of_all _ fun u => ?_)
      simp only [← A]
      exact integral_congr_ae (ae_of_all _ fun z =>
        (Real.norm_of_nonneg (mul_nonneg (h.nn u) (mul_nonneg (k.nn _) (bf _).1))).symm)
  have e : ∀ z, (∫ u, H u * K (z - u)) * f (v + z) = ∫ u, F u z := fun z => by
    rw [← integral_mul_const]; simp only [hF, mul_assoc]
  simp only [e]
  refine ⟨I.integral_prod_right, ?_⟩
  rw [← integral_integral_swap I]
  simp only [A]
  rw [integral_const_mul, Av]
  have := h.pos.ne'
  field_simp

/-- the kernel identity, as a mixture of one-sided exponential averages of the kernel of `Z` -/
lemma kernel_mix {a b : ℝ} (a0 : 0 < a) (a1 : a < 1) (z : ℝ) :
    HasSum (fun n => mm a n * ∫ u, ru (rr b n) (sg n) u * kg (a + b) Jf (z - u)) (Gamma (2 - a) * kg b G0 z) := by
  obtain ⟨S, E⟩ := kernel_id a0 a1 z
  have key : ∀ (r σ i : ℝ), (σ = 1 ∨ σ = -1) → i - σ * (1 - b) = r →
      ∫ u, ru r σ u * kg (a + b) Jf (z - u) = exp ((1 - b) * z) * ∫ y in Ioi 0, exp (-(i * y)) * Uf (1 - a) (z - σ * y) := by
    intro r σ i s hr
    rw [ru_int s r fun u => kg (a + b) Jf (z - u), ← integral_const_mul]
    congr 1; funext y
    have : exp (-(r * y)) * exp (-((a + b) * (z - σ * y)))
        = exp ((1 - b) * z) * (exp (-(i * y)) * exp ((1 - a - 2) * (z - σ * y))) := by
      rw [← exp_add, ← exp_add, ← exp_add, ← hr]; ring_nf
    simp only [kg, Uf]
    linear_combination (Jf (exp (z - σ * y))) * this
  have k0 := key b 1 1 (Or.inl rfl) (by ring)
  have k1 := fun k : ℕ => key (k + 1 - b) (-1) k (Or.inr rfl) (by ring)
  simp only [one_mul] at k0
  simp only [neg_one_mul, sub_neg_eq_add] at k1
  have V : Gamma (2 - a) * kg b G0 z - ∑ n ∈ Finset.range 2, mm a n * ∫ u, ru (rr b n) (sg n) u * kg (a + b) Jf (z - u) =
      exp ((1 - b) * z) * ∑' k : ℕ, hc a (k + 1) * Rf (k + 1) (Uf (1 - a)) z := by
    have e : kg b G0 z = exp ((1 - b) * z) * Fr z := by
      have : exp (-(b * z)) = exp ((1 - b) * z) * exp (-z) := by rw [← exp_add]; ring_nf
      unfold kg G0 Fr; rw [this]; ring
    have k2 := k1 0
    simp only [Nat.cast_zero, zero_add] at k2
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, mm, rr, sg, Nat.cast_zero]
    have E' : Gamma (2 - a) * (exp ((1 - b) * z) * Fr z) = exp ((1 - b) * z) * Cv a (Uf (1 - a)) z := by rw [← E]; ring
    rw [k0, k2, e, E']
    unfold Cv Lf Rf
    simp only [one_mul]
    ring
  refine (hasSum_nat_add_iff' 2).1 ?_
  rw [V]
  refine (S.hasSum.mul_left _).congr_fun fun k => ?_
  simp only [mm, rr, sg, Rf]
  rw [k1 (k + 1)]; push_cast; ring

def ww (a b : ℝ) (n : ℕ) : ℝ :=
  mm a n * ((∫ u, ru (rr b n) (sg n) u) * ∫ u, kg (a + b) Jf u) / (Gamma (2 - a) * ∫ u, kg b G0 u)

/-- the mixture representation -/
lemma mixture {a b : ℝ} (b0 : 0 < b) (ba : b ≤ a) (hl : a + b < 1) {f : ℝ → ℝ} (cf : Continuous f) {C : ℝ}
    (bf : ∀ x, 0 ≤ f x ∧ f x ≤ C) (v : ℝ) :
    HasSum (fun n => ww a b n * Av (ru (rr b n) (sg n)) (Av (kg (a + b) Jf) f) v) (Av (kg b G0) f v) := by
  have a0 := b0.trans_le ba
  have a1 : a < 1 := by linarith
  obtain ⟨cZ, Z⟩ := kZ (show 0 < a + b by linarith) (by linarith)
  obtain ⟨-, P⟩ := kP b0 (by linarith)
  have ru0 := fun n => (ru_ker (b0.trans_le (rr_le (b := b) (by linarith) n)) (sg_or n)).2
  have W := fun n => Av_conv (ru0 n) Z cZ cf bf v
  set T : ℕ → ℝ → ℝ := fun n z => mm a n * ((∫ u, ru (rr b n) (sg n) u * kg (a + b) Jf (z - u)) * f (v + z)) with hT
  have T0 : ∀ n z, 0 ≤ T n z := fun n z => mul_nonneg (mm_nn a0 a1 n)
    (mul_nonneg (integral_nonneg fun u => mul_nonneg ((ru0 n).nn u) (Z.nn _)) (bf _).1)
  have S : ∀ z, HasSum (fun n => T n z) (Gamma (2 - a) * (kg b G0 z * f (v + z))) := fun z => by
    simpa only [hT, mul_assoc] using (kernel_mix (b := b) a0 a1 z).mul_right (f (v + z))
  have iT : ∀ n, Integrable (T n) := fun n => (W n).1.const_mul _
  have H := hasSum_integral_of_dominated_convergence T (fun n => (iT n).aestronglyMeasurable)
    (fun n => ae_of_all _ fun z => (Real.norm_of_nonneg (T0 n z)).le) (ae_of_all _ fun z => (S z).summable)
    (((Av_int P cf (fun x => (abs_of_nonneg (bf x).1).le.trans (bf x).2) v).const_mul (Gamma (2 - a))).congr
      (ae_of_all _ fun z => (S z).tsum_eq.symm)) (ae_of_all _ S)
  have H := H.div_const (Gamma (2 - a) * ∫ u, kg b G0 u)
  have G : Gamma (2 - a) ≠ 0 := (Gamma_pos_of_pos (by linarith)).ne'
  have V : Av (kg b G0) f v = (∫ z, Gamma (2 - a) * (kg b G0 z * f (v + z))) / (Gamma (2 - a) * ∫ u, kg b G0 u) := by
    rw [integral_const_mul, mul_div_mul_left _ _ G]; rfl
  rw [V]
  refine H.congr_fun fun n => ?_
  simp only [hT, integral_const_mul, (W n).2, ww]; ring

end
end Smol1
