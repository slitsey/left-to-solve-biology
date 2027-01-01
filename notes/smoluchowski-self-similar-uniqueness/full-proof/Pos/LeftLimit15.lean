import Pos.LeftLimit14
/-! The product identity and the mixture representation (CONTINUATION-SHORT 2). -/
open MeasureTheory Set Filter Topology Real Bio.smoluchowski_self_similar_uniqueness
open scoped ENNReal
namespace Smol1
noncomputable section

def Lkk (i u : ℝ) : ℝ := exp (-(i * u)) * (1 - exp (-exp u))
def LKZ (l u : ℝ) : ℝ := exp (-(l * u)) * (1 - (1 + exp u) * exp (-exp u))

lemma k0_b {x : ℝ} (x0 : 0 < x) : 0 < 1 - exp (-x) ∧ 1 - exp (-x) ≤ 1 ∧ 1 - exp (-x) ≤ x := by
  refine ⟨sub_pos.2 (exp_lt_one_iff.2 (neg_neg_of_pos x0)), by linarith only [exp_pos (-x)], ?_⟩
  linarith only [add_one_le_exp (-x)]

lemma J_b {x : ℝ} (x0 : 0 < x) : 0 < 1 - (1 + x) * exp (-x) ∧ 1 - (1 + x) * exp (-x) ≤ 1 ∧
    1 - (1 + x) * exp (-x) ≤ x ^ 2 := by
  have E := exp_pos (-x)
  refine ⟨?_, by nlinarith only [E, x0], ?_⟩
  · have h : x + 1 < exp x := add_one_lt_exp x0.ne'
    have := mul_lt_mul_of_pos_right h E
    rw [← exp_add, add_neg_cancel, exp_zero] at this
    linarith only [this]
  · have := (k0_b x0).2.2
    have := mul_le_mul_of_nonneg_left this x0.le
    nlinarith only [this, (k0_b x0).2.2]

lemma Lkk_ker {i p : ℝ} (pi : p ≤ i) (p1 : p + i ≤ 1) : Ker p (Lkk i) := by
  refine ⟨by unfold Lkk; fun_prop, fun u => mul_pos (exp_pos _) (k0_b (exp_pos u)).1, fun u => ?_⟩
  obtain ⟨_, h1, h2⟩ := k0_b (exp_pos u)
  unfold Lkk
  rcases le_total 0 u with c | c
  · rw [abs_of_nonneg c]
    refine (mul_le_of_le_one_right (exp_pos _).le h1).trans (exp_le_exp.2 ?_)
    nlinarith only [mul_nonneg (sub_nonneg.2 pi) c]
  · rw [abs_of_nonpos c]
    refine (mul_le_mul_of_nonneg_left h2 (exp_pos _).le).trans ?_
    rw [← exp_add]
    refine exp_le_exp.2 ?_
    nlinarith only [mul_nonneg (show 0 ≤ 1 - i - p by linarith only [p1]) (neg_nonneg.2 c)]

lemma LKZ_ker {l p : ℝ} (pl : p ≤ l) (p2 : p + l ≤ 2) : Ker p (LKZ l) := by
  refine ⟨by unfold LKZ; fun_prop, fun u => mul_pos (exp_pos _) (J_b (exp_pos u)).1, fun u => ?_⟩
  obtain ⟨_, h1, h2⟩ := J_b (exp_pos u)
  unfold LKZ
  rcases le_total 0 u with c | c
  · rw [abs_of_nonneg c]
    refine (mul_le_of_le_one_right (exp_pos _).le h1).trans (exp_le_exp.2 ?_)
    nlinarith only [mul_nonneg (sub_nonneg.2 pl) c]
  · rw [abs_of_nonpos c]
    refine (mul_le_mul_of_nonneg_left h2 (exp_pos _).le).trans ?_
    rw [← exp_nat_mul, ← exp_add]
    refine exp_le_exp.2 ?_
    push_cast
    nlinarith only [mul_nonneg (show 0 ≤ 2 - l - p by linarith only [p2]) (neg_nonneg.2 c)]

/-- the profile with log-density `f` -/
def Lph (q : ℝ × ℝ) (f : ℝ → ℝ) (x : ℝ) : ℝ := Lc q * f (log x) * x ^ (-1 - (q.1 + q.2))

/-- a solution, with its bounds -/
structure LSol (q : ℝ × ℝ) (f : ℝ → ℝ) (δ C : ℝ) : Prop where
  h : 0 < q.2 ∧ q.2 < q.1 ∧ q.1 + q.2 < 1
  cont : Continuous f
  d0 : 0 < δ
  b : ∀ v, δ ≤ f v ∧ f v ≤ C
  eq : ∀ v, f v = Lc q * LB q f v

lemma LSol.pos {q : ℝ × ℝ} {f : ℝ → ℝ} {δ C : ℝ} (s : LSol q f δ C) (v : ℝ) : 0 < f v := s.d0.trans_le (s.b v).1
lemma LSol.abs {q : ℝ × ℝ} {f : ℝ → ℝ} {δ C : ℝ} (s : LSol q f δ C) (v : ℝ) : |f v| ≤ C := by
  rw [abs_of_pos (s.pos v)]; exact (s.b v).2

lemma LSol.one {q : ℝ × ℝ} {f : ℝ → ℝ} {δ C : ℝ} (s : LSol q f δ C) : LSol q (fun _ => 1) 1 1 := by
  refine ⟨s.h, continuous_const, one_pos, fun _ => ⟨le_rfl, le_rfl⟩, fun v => ?_⟩
  have e : LB q (fun _ => (1:ℝ)) v = LB q (fun _ => (1:ℝ)) 0 := rfl
  rw [e]
  exact (inv_mul_cancel₀ (LB_one_pos s.h).ne').symm

/-- the flux identity -/
lemma LSol.flux {q : ℝ × ℝ} {f : ℝ → ℝ} {δ C : ℝ} (s : LSol q f δ C) {x : ℝ} (x0 : 0 < x) :
    (∫ y in Ioo 0 x, Lc q * f (log y) * y ^ (-q.2) * Ltail (fun z => Lc q * f (log z) * z ^ (-1 - q.1)) (x - y))
    + (∫ y in Ioo 0 x, Lc q * f (log y) * y ^ (-q.1) * Ltail (fun z => Lc q * f (log z) * z ^ (-1 - q.2)) (x - y))
    = Lc q * f (log x) * x ^ (1 - (q.1 + q.2)) := by
  obtain ⟨b0, ba, hl⟩ := s.h
  have a0 : 0 < q.1 := b0.trans ba
  have a1 : q.1 < 1 := by linarith only [hl, b0]
  have b1 : q.2 < 1 := by linarith only [hl, a0]
  have C0 : 0 ≤ C := (abs_nonneg _).trans (s.abs 0)
  have mf := s.cont.measurable
  rw [Lterm a0 a1 b0 b1 mf s.abs x0, Lterm b0 b1 a0 a1 mf s.abs x0]
  have iL : ∀ i j : ℝ, 0 ≤ i → i < 1 → 0 < j → j < 1 →
      IntegrableOn (fun p => Lm i j p * (f (log x + log p.1) * f (log x + log p.2))) LS := by
    intro i j i0 i1 j0 j1
    refine Integrable.mul_bdd (c := C * C) (Lm_int i0 i1 j0 j1)
      (Measurable.aestronglyMeasurable (by fun_prop)) (ae_of_all _ fun p => ?_)
    rw [norm_mul]; exact mul_le_mul (s.abs _) (s.abs _) (norm_nonneg _) C0
  have sum : (∫ p in LS, Lm q.2 q.1 p * (f (log x + log p.1) * f (log x + log p.2)))
      + (∫ p in LS, Lm q.1 q.2 p * (f (log x + log p.1) * f (log x + log p.2))) = LB q f (log x) := by
    rw [← integral_add (iL q.2 q.1 b0.le b1 a0 a1) (iL q.1 q.2 a0.le a1 b0 b1)]
    unfold LB
    congr 1; funext p
    unfold Lwt Lm
    ring
  have E := s.eq (log x)
  rw [show (1 - q.2 - q.1) = 1 - (q.1 + q.2) by ring, show (1 - q.1 - q.2) = 1 - (q.1 + q.2) by ring,
    ← mul_add, sum]
  linear_combination (-(Lc q * x ^ (1 - (q.1 + q.2)))) * E

/-- Tonelli for the flux -/
lemma tonelli_flux {m η τ : ℝ → ℝ≥0∞} (mm : Measurable m) (mη : Measurable η) (mτ : Measurable τ) :
    ∫⁻ x in Ioi 0, m x * ∫⁻ y in Ioo 0 x, η y * ∫⁻ z in Ioi (x - y), τ z
      = ∫⁻ y in Ioi 0, η y * ∫⁻ z in Ioi 0, τ z * ∫⁻ x in Ioo y (y + z), m x := by
  set F : ℝ → ℝ → ℝ → ℝ≥0∞ := fun x y z => {w : ℝ × ℝ × ℝ | w.2.1 < w.1 ∧ w.1 < w.2.1 + w.2.2}.indicator
    (fun w => m w.1 * η w.2.1 * τ w.2.2) (x, y, z) with hF
  have mF : Measurable (fun w : ℝ × ℝ × ℝ => F w.1 w.2.1 w.2.2) := by
    refine Measurable.indicator (by fun_prop) ?_
    exact (measurableSet_lt (by fun_prop) measurable_fst).inter (measurableSet_lt measurable_fst (by fun_prop))
  have m3 : ∀ x y, Measurable (fun z => F x y z) := fun x y =>
    mF.comp (measurable_const.prodMk (measurable_const.prodMk measurable_id))
  have m23 : ∀ x, Measurable (fun p : ℝ × ℝ => F x p.1 p.2) := fun x =>
    mF.comp (measurable_const.prodMk measurable_id)
  have mG : Measurable (fun p : ℝ × ℝ => ∫⁻ z in Ioi 0, F p.1 p.2 z) := by
    refine Measurable.lintegral_prod_right' (ν := volume.restrict (Ioi (0:ℝ)))
      (f := fun w : (ℝ × ℝ) × ℝ => F w.1.1 w.1.2 w.2) ?_
    exact mF.comp (measurable_fst.fst.prodMk (measurable_fst.snd.prodMk measurable_snd))
  have L : ∀ x ∈ Ioi (0:ℝ), m x * (∫⁻ y in Ioo 0 x, η y * ∫⁻ z in Ioi (x - y), τ z)
      = ∫⁻ y in Ioi 0, ∫⁻ z in Ioi 0, F x y z := by
    intro x _
    have inner : ∀ y ∈ Ioi (0:ℝ), ∫⁻ z in Ioi 0, F x y z
        = (Iio x).indicator (fun y => m x * (η y * ∫⁻ z in Ioi (x - y), τ z)) y := by
      intro y hy
      by_cases c : y < x
      · rw [indicator_of_mem (show y ∈ Iio x from c)]
        have e : ∀ z, F x y z = (Ioi (x - y)).indicator (fun z => m x * η y * τ z) z := by
          intro z
          by_cases d : x - y < z
          · have k : (x, y, z) ∈ {w : ℝ × ℝ × ℝ | w.2.1 < w.1 ∧ w.1 < w.2.1 + w.2.2} :=
              ⟨c, show x < y + z by linarith only [d]⟩
            simp only [hF, indicator_of_mem k, indicator_of_mem (show z ∈ Ioi (x - y) from d)]
          · have k : (x, y, z) ∉ {w : ℝ × ℝ × ℝ | w.2.1 < w.1 ∧ w.1 < w.2.1 + w.2.2} :=
              fun k => d (by have : x < y + z := k.2
                             linarith only [this])
            simp only [hF, indicator_of_notMem k, indicator_of_notMem (show z ∉ Ioi (x - y) from d)]
        simp only [e]
        rw [setLIntegral_indicator measurableSet_Ioi,
          inter_eq_left.2 (Ioi_subset_Ioi (sub_nonneg.2 c.le)), lintegral_const_mul _ mτ, mul_assoc]
      · rw [indicator_of_notMem (show y ∉ Iio x from c)]
        have e : ∀ z, F x y z = 0 := fun z => indicator_of_notMem (fun k => c k.1) _
        simp only [e, lintegral_zero]
    rw [setLIntegral_congr_fun measurableSet_Ioi inner, setLIntegral_indicator measurableSet_Iio, inter_comm,
      Ioi_inter_Iio]
    refine (lintegral_const_mul'' _ ?_).symm
    have : Measurable (fun y => ∫⁻ z in Ioi (x - y), τ z) := by
      have h : Monotone (fun y => ∫⁻ z in Ioi (x - y), τ z) := fun y y' h =>
        lintegral_mono_set (Ioi_subset_Ioi (by linarith only [h]))
      exact h.measurable
    exact (mη.mul this).aemeasurable
  have R : ∀ y ∈ Ioi (0:ℝ), η y * (∫⁻ z in Ioi 0, τ z * ∫⁻ x in Ioo y (y + z), m x)
      = ∫⁻ z in Ioi 0, ∫⁻ x in Ioi 0, F x y z := by
    intro y hy
    have y0 : (0:ℝ) < y := hy
    have inner : ∀ z, ∫⁻ x in Ioi 0, F x y z = η y * (τ z * ∫⁻ x in Ioo y (y + z), m x) := by
      intro z
      have e : ∀ x, F x y z = (Ioo y (y + z)).indicator (fun x => m x * (η y * τ z)) x := by
        intro x
        by_cases d : x ∈ Ioo y (y + z)
        · have k : (x, y, z) ∈ {w : ℝ × ℝ × ℝ | w.2.1 < w.1 ∧ w.1 < w.2.1 + w.2.2} := d
          simp only [hF, indicator_of_mem k, indicator_of_mem d, mul_assoc]
        · have k : (x, y, z) ∉ {w : ℝ × ℝ × ℝ | w.2.1 < w.1 ∧ w.1 < w.2.1 + w.2.2} := d
          simp only [hF, indicator_of_notMem k, indicator_of_notMem d]
      simp only [e]
      rw [setLIntegral_indicator measurableSet_Ioo,
        inter_eq_left.2 (show Ioo y (y + z) ⊆ Ioi 0 from fun x hx => y0.trans hx.1), lintegral_mul_const _ mm]
      ring
    simp only [inner]
    refine (lintegral_const_mul'' _ ?_).symm
    have h : Monotone (fun z => ∫⁻ x in Ioo y (y + z), m x) := fun z z' h =>
      lintegral_mono_set (Ioo_subset_Ioo_right (by linarith only [h]))
    exact (mτ.mul h.measurable).aemeasurable
  rw [setLIntegral_congr_fun measurableSet_Ioi L, setLIntegral_congr_fun measurableSet_Ioi R,
    lintegral_lintegral_swap (f := fun x y => ∫⁻ z in Ioi 0, F x y z)
      (show AEMeasurable (Function.uncurry fun x y => ∫⁻ z in Ioi 0, F x y z)
        ((volume.restrict (Ioi 0)).prod (volume.restrict (Ioi 0))) from mG.aemeasurable)]
  refine lintegral_congr fun y => ?_
  refine lintegral_lintegral_swap (f := fun x z => F x y z) ?_
  exact (mF.comp (measurable_fst.prodMk (measurable_const.prodMk measurable_snd))).aemeasurable

/-- the log-scale form of an integral against the profile -/
lemma log_sub (g : ℝ → ℝ) (v : ℝ) : ∫ x in Ioi 0, g x = ∫ u, exp (u + v) * g (exp (u + v)) := by
  have h := integral_image_eq_integral_abs_deriv_smul (s := univ) (f := exp) (f' := exp) MeasurableSet.univ
    (fun x _ => (hasDerivAt_exp x).hasDerivWithinAt) exp_injective.injOn g
  rw [image_univ, range_exp, setIntegral_univ] at h
  rw [h]
  simp only [abs_of_pos (exp_pos _), smul_eq_mul]
  exact (integral_add_right_eq_self (fun t => exp t * g (exp t)) v).symm

lemma Lph_log (q : ℝ × ℝ) (f : ℝ → ℝ) (v u e : ℝ) :
    exp (u + v) * (exp (u + v) ^ e * Lph q f (exp (u + v)))
      = Lc q * exp ((e - (q.1 + q.2)) * v) * (exp ((e - (q.1 + q.2)) * u) * f (v + u)) := by
  unfold Lph
  rw [log_exp, ← exp_mul, ← exp_mul, add_comm v u]
  have : exp (u + v) * (exp ((u + v) * e) * exp ((u + v) * (-1 - (q.1 + q.2))))
      = exp ((e - (q.1 + q.2)) * v) * exp ((e - (q.1 + q.2)) * u) := by
    rw [← exp_add, ← exp_add, ← exp_add]; ring_nf
  linear_combination (Lc q * f (u + v)) * this

lemma tr_k (q : ℝ × ℝ) (f : ℝ → ℝ) (v : ℝ) {i j : ℝ} (ij : i + j = q.1 + q.2) :
    ∫ x in Ioi 0, x ^ j * (1 - exp (-(exp (-v) * x))) * Lph q f x
      = Lc q * exp (-(i * v)) * ∫ u, Lkk i u * f (v + u) := by
  rw [log_sub _ v, ← integral_const_mul]
  congr 1; funext u
  have e : exp (-v) * exp (u + v) = exp u := by rw [← exp_add]; ring_nf
  have h := Lph_log q f v u j
  rw [← ij, show j - (i + j) = -i by ring, neg_mul, neg_mul] at h
  unfold Lkk
  rw [e]
  linear_combination (1 - exp (-exp u)) * h

lemma tr_Z (q : ℝ × ℝ) (f : ℝ → ℝ) (v : ℝ) :
    ∫ x in Ioi 0, (1 - (1 + exp (-v) * x) * exp (-(exp (-v) * x))) * Lph q f x
      = Lc q * exp (-((q.1 + q.2) * v)) * ∫ u, LKZ (q.1 + q.2) u * f (v + u) := by
  rw [log_sub _ v, ← integral_const_mul]
  congr 1; funext u
  have e : exp (-v) * exp (u + v) = exp u := by rw [← exp_add]; ring_nf
  have h := Lph_log q f v u 0
  rw [rpow_zero, one_mul, zero_sub, neg_mul, neg_mul] at h
  unfold LKZ
  rw [e]
  linear_combination (1 - (1 + exp u) * exp (-exp u)) * h

lemma log_int (g : ℝ → ℝ) (v : ℝ) : IntegrableOn g (Ioi 0) ↔ Integrable (fun u => exp (u + v) * g (exp (u + v))) := by
  have h := integrableOn_image_iff_integrableOn_abs_deriv_smul (s := univ) (f := exp) (f' := exp) MeasurableSet.univ
    (fun x _ => (hasDerivAt_exp x).hasDerivWithinAt) exp_injective.injOn g
  rw [image_univ, range_exp, integrableOn_univ] at h
  rw [h]
  simp only [abs_of_pos (exp_pos _), smul_eq_mul]
  refine ⟨fun k => k.comp_add_right v, fun k => ?_⟩
  refine (k.comp_add_right (-v)).congr (ae_of_all _ fun u => ?_)
  simp only [neg_add_cancel_right]

lemma LSol.Kint {q : ℝ × ℝ} {f : ℝ → ℝ} {δ C : ℝ} (s : LSol q f δ C) {p : ℝ} {K : ℝ → ℝ} (k : Ker p K) (p0 : 0 < p)
    (v : ℝ) : Integrable (fun u => K u * f (v + u)) :=
  (k.int p0).1.mul_bdd (c := C) (s.cont.comp (continuous_const_add v)).aestronglyMeasurable
    (ae_of_all _ fun u => by rw [Real.norm_eq_abs]; exact s.abs _)

lemma LSol.int_k {q : ℝ × ℝ} {f : ℝ → ℝ} {δ C : ℝ} (s : LSol q f δ C) (v : ℝ) {i j : ℝ} (ij : i + j = q.1 + q.2)
    (i0 : 0 < i) (j0 : 0 < j) (pi : q.2 ≤ i) (ia : i ≤ q.1) : IntegrableOn (fun x => x ^ j * (1 - exp (-(exp (-v) * x))) * Lph q f x) (Ioi 0) := by
  obtain ⟨b0, ba, hl⟩ := s.h
  have k := Lkk_ker (i := i) (p := q.2) pi (by linarith only [ia, hl])
  rw [log_int _ v]
  refine ((s.Kint k b0 v).const_mul (Lc q * exp (-(i * v)))).congr (ae_of_all _ fun u => ?_)
  have e : exp (-v) * exp (u + v) = exp u := by rw [← exp_add]; ring_nf
  have h := Lph_log q f v u j
  rw [← ij, show j - (i + j) = -i by ring, neg_mul, neg_mul] at h
  unfold Lkk
  dsimp only
  rw [e]
  linear_combination (-(1 - exp (-exp u))) * h

lemma LSol.int_Z {q : ℝ × ℝ} {f : ℝ → ℝ} {δ C : ℝ} (s : LSol q f δ C) (v : ℝ) :
    IntegrableOn (fun x => (1 - (1 + exp (-v) * x) * exp (-(exp (-v) * x))) * Lph q f x) (Ioi 0) := by
  obtain ⟨b0, ba, hl⟩ := s.h
  have k := LKZ_ker (l := q.1 + q.2) (p := q.2) (by linarith only [b0, ba]) (by linarith only [hl, ba])
  rw [log_int _ v]
  refine ((s.Kint k b0 v).const_mul (Lc q * exp (-((q.1 + q.2) * v)))).congr (ae_of_all _ fun u => ?_)
  have e : exp (-v) * exp (u + v) = exp u := by rw [← exp_add]; ring_nf
  have h := Lph_log q f v u 0
  rw [rpow_zero, one_mul, zero_sub, neg_mul, neg_mul] at h
  unfold LKZ
  dsimp only
  rw [e]
  linear_combination (-(1 - (1 + exp u) * exp (-exp u))) * h

/-- the product identity -/
lemma LSol.product {q : ℝ × ℝ} {f : ℝ → ℝ} {δ C : ℝ} (s : LSol q f δ C) (v : ℝ) :
    Lc q * (∫ u, Lkk q.2 u * f (v + u)) * (∫ u, Lkk q.1 u * f (v + u)) = ∫ u, LKZ (q.1 + q.2) u * f (v + u) := by
  obtain ⟨b0, ba, hl⟩ := s.h
  have a0 : 0 < q.1 := b0.trans ba
  have a1 : q.1 < 1 := by linarith only [hl, b0]
  have b1 : q.2 < 1 := by linarith only [hl, a0]
  have c0 := Lc_pos s.h
  set c := Lc q with hc
  set a := q.1 with ha
  set b := q.2 with hb
  set t := exp (-v) with ht
  have t0 : 0 < t := exp_pos _
  have mf := s.cont.measurable
  have C0 : 0 ≤ C := (abs_nonneg _).trans (s.abs 0)
  set φ := Lph q f with hφ
  have mφ : Measurable φ := by rw [hφ]; unfold Lph; fun_prop
  have φ0 : ∀ x, 0 < x → 0 ≤ φ x := fun x x0 =>
    mul_nonneg (mul_nonneg c0.le (s.pos _).le) (rpow_nonneg x0.le _)
  set η : ℝ → ℝ → ℝ := fun j y => c * f (log y) * y ^ (-j) with hη
  set τ : ℝ → ℝ → ℝ := fun i z => c * f (log z) * z ^ (-1 - i) with hτ
  have mη : ∀ j, Measurable (η j) := fun j => by simp only [hη]; fun_prop
  have mτ : ∀ i, Measurable (τ i) := fun i => by simp only [hτ]; fun_prop
  have η0 : ∀ j y : ℝ, 0 < y → 0 ≤ η j y := fun j y y0 =>
    mul_nonneg (mul_nonneg c0.le (s.pos _).le) (rpow_nonneg y0.le _)
  have τ0 : ∀ i z : ℝ, 0 < z → 0 ≤ τ i z := fun i z z0 =>
    mul_nonneg (mul_nonneg c0.le (s.pos _).le) (rpow_nonneg z0.le _)
  have bτ : ∀ i z : ℝ, 0 < z → |τ i z| ≤ c * C * z ^ (-1 - i) := fun i z z0 => by
    rw [abs_of_nonneg (τ0 i z z0)]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (s.b _).2 c0.le) (rpow_nonneg z0.le _)
  have bη : ∀ j y : ℝ, 0 < y → |η j y| ≤ c * C * y ^ (-j) := fun j y y0 => by
    rw [abs_of_nonneg (η0 j y y0)]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (s.b _).2 c0.le) (rpow_nonneg y0.le _)
  set m : ℝ → ℝ≥0∞ := fun x => ENNReal.ofReal ((1 - (1 + t * x) * exp (-(t * x))) / x ^ 2) with hm
  set g : ℝ → ℝ := fun x => (1 - exp (-(t * x))) / x with hg
  have mm : Measurable m := by simp only [hm]; fun_prop
  -- the inner integral of `m`
  have inner : ∀ y z : ℝ, 0 < y → 0 < z → ∫⁻ x in Ioo y (y + z), m x = ENNReal.ofReal (g y - g (y + z)) ∧
      0 ≤ g y - g (y + z) := by
    intro y z y0 z0
    have le : y ≤ y + z := by linarith only [z0]
    have D : ∀ x ∈ uIcc y (y + z), HasDerivAt (fun x => -g x) ((1 - (1 + t * x) * exp (-(t * x))) / x ^ 2) x := by
      intro x hx
      rw [uIcc_of_le le] at hx
      have x0 : x ≠ 0 := (lt_of_lt_of_le y0 hx.1).ne'
      have A := ((((hasDerivAt_id x).const_mul t).neg.exp).const_sub 1).div (hasDerivAt_id x) x0
      refine A.neg.congr_deriv ?_
      simp only [id_eq, Pi.neg_apply]
      field_simp
      ring
    have cont : ContinuousOn (fun x => (1 - (1 + t * x) * exp (-(t * x))) / x ^ 2) (uIcc y (y + z)) := by
      refine ContinuousOn.div (Continuous.continuousOn (by fun_prop)) (continuousOn_pow 2) fun x hx => ?_
      rw [uIcc_of_le le] at hx
      exact pow_ne_zero 2 (lt_of_lt_of_le y0 hx.1).ne'
    have nn : ∀ x ∈ Ioc y (y + z), 0 ≤ (1 - (1 + t * x) * exp (-(t * x))) / x ^ 2 := fun x hx =>
      div_nonneg (J_b (mul_pos t0 (y0.trans hx.1))).1.le (sq_nonneg _)
    have F := intervalIntegral.integral_eq_sub_of_hasDerivAt D cont.intervalIntegrable
    have F' : ∫ x in Ioc y (y + z), (1 - (1 + t * x) * exp (-(t * x))) / x ^ 2 = g y - g (y + z) := by
      rw [← intervalIntegral.integral_of_le le, F]; ring
    have i : IntegrableOn (fun x => (1 - (1 + t * x) * exp (-(t * x))) / x ^ 2) (Ioc y (y + z)) :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le le).1 cont.intervalIntegrable
    refine ⟨?_, ?_⟩
    · rw [setLIntegral_congr Ioo_ae_eq_Ioc, ← F',
        ofReal_integral_eq_lintegral_ofReal i ((ae_restrict_iff' measurableSet_Ioc).2 (ae_of_all _ nn))]
    · rw [← F']; exact setIntegral_nonneg measurableSet_Ioc nn
  -- one channel
  have chan : ∀ i j : ℝ, 0 < i → i < 1 → 0 < j → j < 1 → ∀ x : ℝ, 0 < x →
      ENNReal.ofReal (∫ y in Ioo 0 x, η j y * Ltail (τ i) (x - y))
        = ∫⁻ y in Ioo 0 x, ENNReal.ofReal (η j y) * ∫⁻ z in Ioi (x - y), ENNReal.ofReal (τ i z) := by
    intro i j i0 i1 j0 j1 x x0
    obtain ⟨I, ti⟩ := Lterm_int i0 i1 j0 j1 x0 (mη j) (mτ i) (bη j) (bτ i)
    have nn : ∀ y ∈ Ioo 0 x, 0 ≤ η j y * Ltail (τ i) (x - y) := fun y hy => by
      have w0 : 0 < x - y := by linarith only [hy.2]
      exact mul_nonneg (η0 j y hy.1) (setIntegral_nonneg measurableSet_Ioi fun z hz => τ0 i z (w0.trans hz))
    rw [ofReal_integral_eq_lintegral_ofReal I ((ae_restrict_iff' measurableSet_Ioo).2 (ae_of_all _ nn))]
    refine setLIntegral_congr_fun measurableSet_Ioo fun y hy => ?_
    have w0 : 0 < x - y := by linarith only [hy.2]
    rw [ENNReal.ofReal_mul (η0 j y hy.1)]
    unfold Ltail
    rw [ofReal_integral_eq_lintegral_ofReal (ti _ w0)
      ((ae_restrict_iff' measurableSet_Ioi).2 (ae_of_all _ fun z hz => τ0 i z (w0.trans hz)))]
  set L : ℝ → ℝ → ℝ≥0∞ := fun i j => ∫⁻ y in Ioi 0, ENNReal.ofReal (η j y) *
    ∫⁻ z in Ioi 0, ENNReal.ofReal (τ i z) * ∫⁻ x in Ioo y (y + z), m x with hL
  have lhs : ∫⁻ x in Ioi 0, ENNReal.ofReal ((1 - (1 + t * x) * exp (-(t * x))) * φ x) = L a b + L b a := by
    have T := fun i j => tonelli_flux mm (mη j).ennreal_ofReal (mτ i).ennreal_ofReal
    simp only [hL]
    rw [← T a b, ← T b a]
    have mt : ∀ i j : ℝ, Measurable (fun x => m x * ∫⁻ y in Ioo 0 x, ENNReal.ofReal (η j y) *
        ∫⁻ z in Ioi (x - y), ENNReal.ofReal (τ i z)) := by
      intro i j
      refine mm.mul ?_
      have mT : Measurable (fun w => ∫⁻ z in Ioi w, ENNReal.ofReal (τ i z)) := by
        have h : Antitone (fun w => ∫⁻ z in Ioi w, ENNReal.ofReal (τ i z)) := fun w w' h =>
          lintegral_mono_set (Ioi_subset_Ioi h)
        exact h.measurable
      have mK : Measurable (fun p : ℝ × ℝ => {p : ℝ × ℝ | 0 < p.2 ∧ p.2 < p.1}.indicator
          (fun p => ENNReal.ofReal (η j p.2) * ∫⁻ z in Ioi (p.1 - p.2), ENNReal.ofReal (τ i z)) p) := by
        refine Measurable.indicator ?_ ?_
        · exact (((mη j).comp measurable_snd).ennreal_ofReal).mul (mT.comp (measurable_fst.sub measurable_snd))
        · exact (measurableSet_lt measurable_const measurable_snd).inter
            (measurableSet_lt measurable_snd measurable_fst)
      have e : (fun x => ∫⁻ y in Ioo 0 x, ENNReal.ofReal (η j y) * ∫⁻ z in Ioi (x - y), ENNReal.ofReal (τ i z))
          = fun x => ∫⁻ y, {p : ℝ × ℝ | 0 < p.2 ∧ p.2 < p.1}.indicator
            (fun p => ENNReal.ofReal (η j p.2) * ∫⁻ z in Ioi (p.1 - p.2), ENNReal.ofReal (τ i z)) (x, y) := by
        funext x
        rw [← lintegral_indicator measurableSet_Ioo]
        rfl
      rw [e]
      exact mK.lintegral_prod_right' (ν := volume)
    rw [← lintegral_add_left (mt a b)]
    refine setLIntegral_congr_fun measurableSet_Ioi fun x hx => ?_
    have x0 : (0:ℝ) < x := hx
    try dsimp only
    rw [← mul_add, ← chan a b a0 a1 b0 b1 x x0, ← chan b a b0 b1 a0 a1 x x0]
    have F : (∫ y in Ioo 0 x, η b y * Ltail (τ a) (x - y)) + (∫ y in Ioo 0 x, η a y * Ltail (τ b) (x - y))
        = c * f (log x) * x ^ (1 - (a + b)) := s.flux x0
    have nn : ∀ i j : ℝ, 0 ≤ ∫ y in Ioo 0 x, η j y * Ltail (τ i) (x - y) := fun i j =>
      setIntegral_nonneg measurableSet_Ioo fun y hy => by
        have w0 : 0 < x - y := by linarith only [hy.2]
        exact mul_nonneg (η0 j y hy.1) (setIntegral_nonneg measurableSet_Ioi fun z hz => τ0 i z (w0.trans hz))
    rw [← ENNReal.ofReal_add (nn a b) (nn b a), F]
    simp only [hm]
    rw [← ENNReal.ofReal_mul (div_nonneg (J_b (mul_pos t0 x0)).1.le (sq_nonneg _))]
    congr 1
    have : x ^ (1 - (a + b)) = x ^ 2 * x ^ (-1 - (a + b)) := by
      rw [← rpow_natCast x 2, ← rpow_add x0]; push_cast; ring_nf
    have x2 := x0.ne'
    simp only [hφ, Lph, ← ha, ← hb, ← hc, this]
    field_simp
  -- symmetrise
  set A : ℝ → ℝ≥0∞ := fun y => ENNReal.ofReal (y ^ a * (1 - exp (-(t * y))) * φ y) with hA
  set B : ℝ → ℝ≥0∞ := fun y => ENNReal.ofReal (y ^ b * (1 - exp (-(t * y))) * φ y) with hB
  have mA : Measurable A := by simp only [hA]; fun_prop
  have mB : Measurable B := by simp only [hB]; fun_prop
  set K : ℝ → ℝ → ℝ → ℝ → ℝ≥0∞ := fun i j y z =>
    ENNReal.ofReal (η j y) * (ENNReal.ofReal (τ i z) * ENNReal.ofReal (g y - g (y + z))) with hK
  have mK : ∀ i j, Measurable (fun p : ℝ × ℝ => K i j p.1 p.2) := fun i j => by
    have := mη j; have := mτ i; simp only [hK, hg]; fun_prop
  have L' : ∀ i j : ℝ, L i j = ∫⁻ y in Ioi 0, ∫⁻ z in Ioi 0, K i j y z := by
    intro i j
    refine setLIntegral_congr_fun measurableSet_Ioi fun y hy => ?_
    try dsimp only
    rw [← lintegral_const_mul'' _ (by
      have := mτ i
      refine Measurable.aemeasurable (Measurable.mul this.ennreal_ofReal ?_)
      have h : Monotone (fun z => ∫⁻ x in Ioo y (y + z), m x) := fun z z' h =>
        lintegral_mono_set (Ioo_subset_Ioo_right (by linarith only [h]))
      exact h.measurable)]
    refine setLIntegral_congr_fun measurableSet_Ioi fun z hz => ?_
    simp only [hK, (inner y z hy hz).1]
  have pt : ∀ y ∈ Ioi (0:ℝ), ∀ z ∈ Ioi (0:ℝ), K a b y z + K b a z y = A y * B z := by
    intro y hy z hz
    have y0 : (0:ℝ) < y := hy
    have z0 : (0:ℝ) < z := hz
    have n1 := (inner y z y0 z0).2
    have n2 := (inner z y z0 y0).2
    have pa := φ0 y y0
    have pz := φ0 z z0
    have k1 := (k0_b (mul_pos t0 y0)).1.le
    have k2 := (k0_b (mul_pos t0 z0)).1.le
    have r1 := rpow_nonneg y0.le a
    have r2 := rpow_nonneg z0.le b
    have e1 : η b y = y * y ^ a * φ y := by
      have : y ^ (-b) = y * y ^ a * y ^ (-1 - (a + b)) := by
        conv_rhs => arg 1; arg 1; rw [← rpow_one y]
        rw [← rpow_add y0, ← rpow_add y0]; ring_nf
      simp only [hη, hφ, Lph, ← ha, ← hb, ← hc, this]; ring
    have e2 : τ a z = z ^ b * φ z := by
      have : z ^ (-1 - a) = z ^ b * z ^ (-1 - (a + b)) := by rw [← rpow_add z0]; ring_nf
      simp only [hτ, hφ, Lph, ← ha, ← hb, ← hc, this]; ring
    have e3 : η a z = z * z ^ b * φ z := by
      have : z ^ (-a) = z * z ^ b * z ^ (-1 - (a + b)) := by
        conv_rhs => arg 1; arg 1; rw [← rpow_one z]
        rw [← rpow_add z0, ← rpow_add z0]; ring_nf
      simp only [hη, hφ, Lph, ← ha, ← hb, ← hc, this]; ring
    have e4 : τ b y = y ^ a * φ y := by
      have : y ^ (-1 - b) = y ^ a * y ^ (-1 - (a + b)) := by rw [← rpow_add y0]; ring_nf
      simp only [hτ, hφ, Lph, ← ha, ← hb, ← hc, this]; ring
    have h1 := η0 b y y0
    have h2 := τ0 a z z0
    have h3 := η0 a z z0
    have h4 := τ0 b y y0
    simp only [hK, hA, hB]
    rw [← ENNReal.ofReal_mul h2, ← ENNReal.ofReal_mul h1, ← ENNReal.ofReal_mul h4, ← ENNReal.ofReal_mul h3,
      ← ENNReal.ofReal_add (mul_nonneg h1 (mul_nonneg h2 n1)) (mul_nonneg h3 (mul_nonneg h4 n2)),
      ← ENNReal.ofReal_mul (mul_nonneg (mul_nonneg r1 k1) pa)]
    congr 1
    rw [e1, e2, e3, e4, add_comm z y]
    have y1 := y0.ne'
    have z1 := z0.ne'
    have yz : y + z ≠ 0 := by positivity
    have ex : exp (-(t * (y + z))) = exp (-(t * y)) * exp (-(t * z)) := by rw [← exp_add]; ring_nf
    simp only [hg, ex]
    field_simp
    ring
  have sym : L a b + L b a = (∫⁻ y in Ioi 0, A y) * ∫⁻ z in Ioi 0, B z := by
    have sw : L b a = ∫⁻ y in Ioi 0, ∫⁻ z in Ioi 0, K b a z y := by
      rw [L' b a]
      exact lintegral_lintegral_swap (f := fun y z => K b a y z) (mK b a).aemeasurable
    have m1 : Measurable (fun y => ∫⁻ z in Ioi 0, K a b y z) :=
      Measurable.lintegral_prod_right' (ν := volume.restrict (Ioi (0:ℝ))) (mK a b)
    rw [L' a b, sw, ← lintegral_add_left m1, ← lintegral_mul_const _ mA]
    refine setLIntegral_congr_fun measurableSet_Ioi fun y hy => ?_
    try dsimp only
    have m2 : Measurable (fun z => K a b y z) := (mK a b).comp measurable_prodMk_left
    rw [← lintegral_add_left m2, ← lintegral_const_mul _ mB]
    exact setLIntegral_congr_fun measurableSet_Ioi fun z hz => pt y hy z hz
  -- back to real integrals
  have toR : ∀ g : ℝ → ℝ, IntegrableOn g (Ioi 0) → (∀ x ∈ Ioi (0:ℝ), 0 ≤ g x) →
      ∫⁻ x in Ioi 0, ENNReal.ofReal (g x) = ENNReal.ofReal (∫ x in Ioi 0, g x) := fun g i n =>
    (ofReal_integral_eq_lintegral_ofReal i ((ae_restrict_iff' measurableSet_Ioi).2 (ae_of_all _ n))).symm
  have eqL := lhs.trans sym
  have n1 : ∀ x ∈ Ioi (0:ℝ), 0 ≤ (1 - (1 + t * x) * exp (-(t * x))) * φ x := fun x hx =>
    mul_nonneg (J_b (mul_pos t0 hx)).1.le (φ0 x hx)
  have n2 : ∀ j : ℝ, ∀ x ∈ Ioi (0:ℝ), 0 ≤ x ^ j * (1 - exp (-(t * x))) * φ x := fun j x hx =>
    mul_nonneg (mul_nonneg (rpow_nonneg (le_of_lt hx) _) (k0_b (mul_pos t0 hx)).1.le) (φ0 x hx)
  have iA : IntegrableOn (fun x => x ^ a * (1 - exp (-(t * x))) * φ x) (Ioi 0) :=
    s.int_k v (i := b) (j := a) (by rw [← ha, ← hb]; ring) b0 a0 le_rfl ba.le
  have iB : IntegrableOn (fun x => x ^ b * (1 - exp (-(t * x))) * φ x) (Ioi 0) :=
    s.int_k v (i := a) (j := b) (by rw [← ha, ← hb]) a0 b0 ba.le le_rfl
  simp only [hA, hB] at eqL
  rw [toR _ (s.int_Z v) n1, toR _ iA (n2 a), toR _ iB (n2 b),
    ← ENNReal.ofReal_mul (setIntegral_nonneg measurableSet_Ioi (n2 a))] at eqL
  have E := (ENNReal.ofReal_eq_ofReal_iff (setIntegral_nonneg measurableSet_Ioi n1)
    (mul_nonneg (setIntegral_nonneg measurableSet_Ioi (n2 a)) (setIntegral_nonneg measurableSet_Ioi (n2 b)))).1 eqL
  simp only [hφ, ht] at E
  rw [tr_Z q f v, tr_k q f v (i := b) (j := a) (by rw [← ha, ← hb]; ring),
    tr_k q f v (i := a) (j := b) (by rw [← ha, ← hb]), ← ha, ← hb, ← hc] at E
  have ex : exp (-((a + b) * v)) = exp (-(b * v)) * exp (-(a * v)) := by rw [← exp_add]; ring_nf
  rw [ex] at E
  have ne : c * (exp (-(b * v)) * exp (-(a * v))) ≠ 0 := by have := c0.ne'; positivity
  exact mul_left_cancel₀ ne (by linear_combination -E)

end
end Smol1
