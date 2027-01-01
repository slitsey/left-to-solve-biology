import Pos.Input
import Pos.LeftLimit15
/-! The mixture representation and the Jensen bound (CONTINUATION-SHORT 2). -/
open MeasureTheory Set Filter Topology Real Bio.smoluchowski_self_similar_uniqueness
namespace Smol1
noncomputable section

def Nk (i : ℝ) : ℝ := ∫ u, Lkk i u
def NZ (l : ℝ) : ℝ := ∫ u, LKZ l u
def rr (b : ℝ) : ℕ → ℝ
  | 0 => b
  | 1 => 1 - b
  | (k+2) => (k:ℝ) + 2 - b
def sg : ℕ → ℝ
  | 0 => 1
  | _ => -1
def mm (a : ℝ) : ℕ → ℝ
  | 0 => a
  | 1 => 1 - a ^ 2
  | (k+2) => hc a (k + 1)
def ww (q : ℝ × ℝ) (n : ℕ) : ℝ := mm q.1 n * NZ (q.1 + q.2) / (Gamma (2 - q.1) * Nk q.2 * rr q.2 n)
def UU (r σ : ℝ) (Z : ℝ → ℝ) (v : ℝ) : ℝ := r * ∫ y in Ioi 0, exp (-(r * y)) * Z (v + σ * y)

lemma exp_r {r : ℝ} (r0 : 0 < r) : IntegrableOn (fun y => exp (-(r * y))) (Ioi 0) ∧
    ∫ y in Ioi 0, exp (-(r * y)) = r⁻¹ := by
  refine ⟨by simpa only [neg_mul] using exp_neg_integrableOn_Ioi 0 r0, ?_⟩
  have h := integral_exp_mul_Ioi (neg_neg_of_pos r0) 0
  simp only [neg_mul, mul_zero, neg_zero, exp_zero] at h
  rw [h]; field_simp

lemma exp_rint {r : ℝ} (r0 : 0 < r) {g : ℝ → ℝ} (cg : Continuous g) {M : ℝ} (bg : ∀ x, |g x| ≤ M) :
    IntegrableOn (fun y => exp (-(r * y)) * g y) (Ioi 0) :=
  (exp_r r0).1.mul_bdd (c := M) cg.aestronglyMeasurable (ae_of_all _ fun x => by rw [Real.norm_eq_abs]; exact bg x)

lemma UU_bounds {r σ : ℝ} (r0 : 0 < r) {Z : ℝ → ℝ} (cZ : Continuous Z) {l u : ℝ} (l0 : 0 ≤ l)
    (b : ∀ x, l ≤ Z x ∧ Z x ≤ u) (v : ℝ) : l ≤ UU r σ Z v ∧ UU r σ Z v ≤ u := by
  have i := exp_rint (g := fun y => Z (v + σ * y)) r0 (by fun_prop) (M := u) fun x => by
    rw [abs_of_nonneg (l0.trans (b _).1)]; exact (b _).2
  have c : ∀ m : ℝ, IntegrableOn (fun y => exp (-(r * y)) * m) (Ioi 0) := fun m => (exp_r r0).1.mul_const m
  have e : ∀ m : ℝ, r * ∫ y in Ioi 0, exp (-(r * y)) * m = m := fun m => by
    rw [integral_mul_const, (exp_r r0).2]; field_simp
  unfold UU
  constructor
  · conv_lhs => rw [← e l]
    exact mul_le_mul_of_nonneg_left (integral_mono (c l) i fun y =>
      mul_le_mul_of_nonneg_left (b _).1 (exp_pos _).le) r0.le
  · conv_rhs => rw [← e u]
    exact mul_le_mul_of_nonneg_left (integral_mono i (c u) fun y =>
      mul_le_mul_of_nonneg_left (b _).2 (exp_pos _).le) r0.le

set_option maxHeartbeats 400000 in
lemma UU_deriv {r σ : ℝ} (r0 : 0 < r) (s : σ = 1 ∨ σ = -1) {Z : ℝ → ℝ} (cZ : Continuous Z) {M : ℝ}
    (bZ : ∀ x, |Z x| ≤ M) (v : ℝ) : HasDerivAt (UU r σ Z) (σ * r * (UU r σ Z v - Z v)) v := by
  have key : ∃ A : ℝ, ∀ v, UU r σ Z v = r * (exp (σ * r * v) * (A - σ * ∫ t in (0:ℝ)..v, exp (-(σ * r * t)) * Z t)) := by
    rcases s with rfl | rfl
    · set g : ℝ → ℝ := fun t => exp (-(r * t)) * Z t with hg
      have cg : Continuous g := by simp only [hg]; fun_prop
      have ig : IntegrableOn g (Ioi 0) := exp_rint r0 cZ bZ
      refine ⟨∫ t in Ioi 0, g t, fun v => ?_⟩
      have igv : IntegrableOn g (Ioi v) := by
        have i1 : IntegrableOn g (Ioc v 0) := cg.integrableOn_Ioc
        refine (i1.union ig).mono_set fun x (hx : v < x) => ?_
        rcases le_or_gt x 0 with c | c
        exacts [Or.inl ⟨hx, c⟩, Or.inr c]
      have T : ∫ y in Ioi 0, g (y + v) = ∫ t in Ioi v, g t := by
        have B := (measurePreserving_add_right volume v).setIntegral_preimage_emb
          (MeasurableEquiv.addRight v).measurableEmbedding g (Ioi v)
        have P : (fun x => x + v) ⁻¹' Ioi v = Ioi 0 := by
          ext x; simp only [mem_preimage, mem_Ioi, lt_add_iff_pos_left]
        rwa [P] at B
      have S := intervalIntegral.integral_interval_add_Ioi ig igv
      have e : ∫ y in Ioi 0, exp (-(r * y)) * Z (v + 1 * y) = exp (r * v) * ∫ y in Ioi 0, g (y + v) := by
        rw [← integral_const_mul]
        congr 1; funext y
        have : exp (r * v) * exp (-(r * (y + v))) = exp (-(r * y)) := by rw [← exp_add]; ring_nf
        simp only [hg, one_mul, add_comm v y]
        linear_combination (-(Z (y + v))) * this
      unfold UU
      rw [e, T]
      simp only [one_mul, ← hg]
      have : (fun t => exp (-(r * t)) * Z t) = g := rfl
      rw [this]
      congr 2
      linear_combination S
    · set h : ℝ → ℝ := fun t => exp (r * t) * Z t with hh
      have ch : Continuous h := by simp only [hh]; fun_prop
      have ih : ∀ v, IntegrableOn h (Iic v) := by
        intro v
        have i0 : IntegrableOn (fun x => h (-x)) (Ioi 0) := by
          refine (exp_rint (g := fun y => Z (-y)) r0 (by fun_prop) (fun x => bZ _)).congr (ae_of_all _ fun y => ?_)
          simp only [hh, mul_neg]
        have i1 : IntegrableOn h (Iic 0) := by
          have i2 : IntegrableOn (fun x => h (-x)) (Ici (-0)) := by
            rw [neg_zero, integrableOn_Ici_iff_integrableOn_Ioi]; exact i0
          have i3 := IntegrableOn.comp_neg_Iic (c := (0:ℝ)) (f := fun x => h (-x)) i2
          simpa only [neg_neg] using i3
        refine (i1.union (ch.integrableOn_Ioc (a := 0) (b := v))).mono_set fun x (hx : x ≤ v) => ?_
        rcases le_or_gt x 0 with c | c
        exacts [Or.inl c, Or.inr ⟨c, hx⟩]
      refine ⟨∫ t in Iic 0, h t, fun v => ?_⟩
      have T : ∫ y in Ioi 0, h (v - y) = ∫ t in Iic v, h t := by
        have A := integral_comp_neg_Ioi 0 (fun x => h (x + v))
        rw [neg_zero] at A
        have e1 : (fun y => h (v - y)) = fun y => h (-y + v) := by funext y; ring_nf
        rw [e1, A]
        have B := (measurePreserving_add_right volume v).setIntegral_preimage_emb
          (MeasurableEquiv.addRight v).measurableEmbedding h (Iic v)
        have P : (fun x => x + v) ⁻¹' Iic v = Iic 0 := by
          ext x; simp only [mem_preimage, mem_Iic, add_le_iff_nonpos_left]
        rwa [P] at B
      have S := intervalIntegral.integral_Iic_sub_Iic (ih 0) (ih v)
      have e : ∫ y in Ioi 0, exp (-(r * y)) * Z (v + -1 * y) = exp (-(r * v)) * ∫ y in Ioi 0, h (v - y) := by
        rw [← integral_const_mul]
        congr 1; funext y
        have : exp (-(r * v)) * exp (r * (v - y)) = exp (-(r * y)) := by rw [← exp_add]; ring_nf
        have e2 : v + -1 * y = v - y := by ring
        simp only [hh, e2]
        linear_combination (-(Z (v - y))) * this
      unfold UU
      rw [e, T]
      have e3 : (fun t => exp (-(-1 * r * t)) * Z t) = h := by funext t; simp only [hh]; ring_nf
      have e4 : -1 * r * v = -(r * v) := by ring
      rw [e3, e4]
      congr 2
      linear_combination S
  obtain ⟨A, K⟩ := key
  have cf : Continuous (fun t => exp (-(σ * r * t)) * Z t) := by fun_prop
  have F := (intervalIntegral.integral_hasDerivAt_right (cf.intervalIntegrable 0 v)
    cf.aestronglyMeasurable.stronglyMeasurableAtFilter cf.continuousAt)
  have D := ((((hasDerivAt_id v).const_mul (σ * r)).exp).mul ((F.const_mul σ).const_sub A)).const_mul r
  have s2 : σ * σ = 1 := by rcases s with rfl | rfl <;> norm_num
  have E : exp (σ * r * v) * exp (-(σ * r * v)) = 1 := by rw [← exp_add, add_neg_cancel, exp_zero]
  refine (D.congr_of_eventuallyEq (Eventually.of_forall fun x => by simp only [Pi.mul_apply, id_eq]; exact K x)).congr_deriv ?_
  rw [K v]
  simp only [id_eq]
  linear_combination (-(r * σ * Z v)) * E

/-- `∫ (Z/U - 1)` over a symmetric interval -/
lemma UU_ratio {r σ : ℝ} (r0 : 0 < r) (s : σ = 1 ∨ σ = -1) {Z : ℝ → ℝ} (cZ : Continuous Z) {l u : ℝ} (l0 : 0 < l)
    (b : ∀ x, l ≤ Z x ∧ Z x ≤ u) (N : ℝ) :
    ∫ v in (-N)..N, (Z v / UU r σ Z v - 1) = -(σ / r) * (log (UU r σ Z N) - log (UU r σ Z (-N))) := by
  have bZ : ∀ x, |Z x| ≤ u := fun x => by rw [abs_of_pos (l0.trans_le (b x).1)]; exact (b x).2
  have D := UU_deriv r0 s cZ bZ
  have pos : ∀ v, 0 < UU r σ Z v := fun v => l0.trans_le (UU_bounds r0 cZ l0.le b v).1
  have cU : Continuous (UU r σ Z) := continuous_iff_continuousAt.2 fun v => (D v).continuousAt
  have s2 : σ * σ = 1 := by rcases s with rfl | rfl <;> norm_num
  have F : ∀ v, HasDerivAt (fun v => -(σ / r) * log (UU r σ Z v)) (Z v / UU r σ Z v - 1) v := by
    intro v
    have := (pos v).ne'
    have r1 := r0.ne'
    refine (((D v).log this).const_mul (-(σ / r))).congr_deriv ?_
    field_simp
    linear_combination (Z v - UU r σ Z v) * s2
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun v _ => F v)
    (((cZ.div cU fun v => (pos v).ne').sub continuous_const).intervalIntegrable _ _)]
  ring

/-- `U → 1` along a filter preserved by translation -/
lemma UU_lim {r σ : ℝ} (r0 : 0 < r) {Z : ℝ → ℝ} (cZ : Continuous Z) {M : ℝ} (bZ : ∀ x, |Z x| ≤ M)
    {F : Filter ℝ} [F.IsCountablyGenerated] (t : ∀ c : ℝ, Tendsto (fun v => Z (v + c)) F (𝓝 1)) :
    Tendsto (UU r σ Z) F (𝓝 1) := by
  have h : Tendsto (fun v => ∫ y in Ioi 0, exp (-(r * y)) * Z (v + σ * y)) F (𝓝 (∫ y in Ioi 0, exp (-(r * y)) * 1)) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun y => exp (-(r * y)) * M)
      (Eventually.of_forall fun v => (Continuous.aestronglyMeasurable (by fun_prop)))
      (Eventually.of_forall fun v => ae_of_all _ fun y => ?_) ((exp_r r0).1.mul_const M)
      (ae_of_all _ fun y => (t (σ * y)).const_mul _)
    rw [norm_mul, Real.norm_of_nonneg (exp_pos _).le]
    exact mul_le_mul_of_nonneg_left (bZ _) (exp_pos _).le
  simp only [mul_one, (exp_r r0).2] at h
  have h := h.const_mul r
  rwa [mul_inv_cancel₀ r0.ne'] at h

lemma Nk_pos {p : ℝ} {K : ℝ → ℝ} (k : Ker p K) (p0 : 0 < p) : 0 < ∫ u, K u :=
  integral_pos_of_integrable_nonneg_nonzero (x := 0) k.cont (k.int p0).1 (fun u => (k.pos u).le) (k.pos 0).ne'

/-- the transforms of the profile truncated to `(0,n)` -/
lemma trunc_tend {g : ℝ → ℝ} (ig : IntegrableOn g (Ioi 0)) (φ : ℝ → ℝ) (w : ℝ → ℝ) (e : g = fun x => w x * φ x) :
    Tendsto (fun n : ℕ => ∫ x in Ioi 0, w x * (Iio (n:ℝ)).indicator φ x) atTop (𝓝 (∫ x in Ioi 0, g x)) := by
  have E : (fun n : ℕ => ∫ x in Ioi 0, w x * (Iio (n:ℝ)).indicator φ x)
      = fun n : ℕ => ∫ x in Ioi 0, (Iio (n:ℝ)).indicator g x := by
    funext n; congr 1; funext x
    rw [e]
    by_cases h : x ∈ Iio (n:ℝ) <;> simp [h]
  rw [E]
  refine tendsto_integral_of_dominated_convergence (fun x => ‖g x‖)
    (fun n => (ig.indicator measurableSet_Iio).aestronglyMeasurable) ig.norm
    (fun n => ae_of_all _ fun x => norm_indicator_le_norm_self _ _) (ae_of_all _ fun x => ?_)
  refine tendsto_const_nhds.congr' ?_
  obtain ⟨n0, h⟩ := exists_nat_gt x
  filter_upwards [eventually_ge_atTop n0] with n hn
  rw [indicator_of_mem (show x ∈ Iio (n:ℝ) from h.trans_le (Nat.cast_le.2 hn))]

/-- the mixture representation -/
lemma LSol.mixture {q : ℝ × ℝ} {f : ℝ → ℝ} {δ C : ℝ} (s : LSol q f δ C) (v : ℝ) :
    HasSum (fun n => ww q n * UU (rr q.2 n) (sg n) (Av (LKZ (q.1 + q.2)) f) v) (Av (Lkk q.2) f v) := by
  obtain ⟨b0, ba, hl⟩ := s.h
  have a0 : 0 < q.1 := b0.trans ba
  have a1 : q.1 < 1 := by linarith only [hl, b0]
  have b1 : q.2 < 1 := by linarith only [hl, a0]
  have c0 := Lc_pos s.h
  have kP := Lkk_ker (i := q.2) (p := q.2) le_rfl (by linarith only [hl, ba])
  have kZ := LKZ_ker (l := q.1 + q.2) (p := q.2) (by linarith only [a0]) (by linarith only [hl, ba])
  have NP0 : 0 < Nk q.2 := Nk_pos kP b0
  have NZ0 : 0 < NZ (q.1 + q.2) := Nk_pos kZ b0
  set c := Lc q with hcq
  set a := q.1 with ha
  set b := q.2 with hb
  set Z := Av (LKZ (a + b)) f with hZ
  obtain ⟨cZ, bZ⟩ := Av_bounds kZ b0 s.cont s.d0.le s.b
  rw [← hZ] at cZ bZ
  have C0 : 0 ≤ C := (abs_nonneg _).trans (s.abs 0)
  have r0 : ∀ n, 0 < rr b n := by
    intro n
    match n with
    | 0 => exact b0
    | 1 => simp only [rr]; linarith only [b1]
    | (k+2) => simp only [rr]; have : (0:ℝ) ≤ k := Nat.cast_nonneg _; linarith only [b1, this]
  have m0 : ∀ n, 0 ≤ mm a n := by
    intro n
    match n with
    | 0 => exact a0.le
    | 1 => simp only [mm]; nlinarith only [a0, a1]
    | (k+2) =>
      simp only [mm, hc]
      refine mul_nonneg (mul_nonneg (by linarith only [a1]) ?_) (Finset.prod_nonneg fun i _ => ?_)
      · exact add_nonneg zero_le_one (div_nonneg a0.le (by positivity))
      · exact div_nonneg (add_nonneg (Nat.cast_nonneg _) a0.le) (by positivity)
  set φ := Lph q f with hφ
  have mφ : Measurable φ := by have := s.cont.measurable; rw [hφ]; unfold Lph; fun_prop
  have φ0 : ∀ x, 0 < x → 0 ≤ φ x := fun x x0 =>
    mul_nonneg (mul_nonneg c0.le (s.pos _).le) (rpow_nonneg x0.le _)
  set ξ : ℕ → ℝ → ℝ := fun n => (Iio (n:ℝ)).indicator φ with hξ
  have ξ0 : ∀ n x, 0 < x → 0 ≤ ξ n x ∧ ξ n x ≤ φ x := fun n x x0 =>
    by
      simp only [hξ]
      by_cases h : x ∈ Iio (n:ℝ) <;> simp [h, φ0 x x0]
  have mξ : ∀ n, Measurable (ξ n) := fun n => mφ.indicator measurableSet_Iio
  have iξ : ∀ n, IntegrableOn (fun x => x ^ (1 + a) * ξ n x) (Ioi 0) := by
    intro n
    have e : (fun x => x ^ (1 + a) * ξ n x) = (Iio (n:ℝ)).indicator (fun x => x ^ (1 + a) * φ x) := by
      funext x
      by_cases h : x ∈ Iio (n:ℝ) <;> simp [hξ, h]
    rw [e, IntegrableOn, integrable_indicator_iff measurableSet_Iio, IntegrableOn,
      Measure.restrict_restrict measurableSet_Iio, inter_comm, Ioi_inter_Iio]
    have I : IntegrableOn (fun x : ℝ => c * C * x ^ (-b)) (Ioo 0 (n:ℝ)) := by
      rcases (Nat.cast_nonneg n : (0:ℝ) ≤ n).eq_or_lt with h | h
      · rw [← h, Ioo_self]; exact integrableOn_empty
      · exact ((intervalIntegral.integrableOn_Ioo_rpow_iff h).2 (by linarith only [b1])).const_mul _
    refine I.mono' (Measurable.aestronglyMeasurable (by fun_prop))
      ((ae_restrict_iff' measurableSet_Ioo).2 (ae_of_all _ fun x hx => ?_))
    have x0 : 0 < x := hx.1
    rw [Real.norm_of_nonneg (mul_nonneg (rpow_nonneg x0.le _) (φ0 x x0))]
    have e2 : x ^ (-b) = x ^ (1 + a) * x ^ (-1 - (a + b)) := by rw [← rpow_add x0]; ring_nf
    have : x ^ (1 + a) * φ x = c * f (log x) * x ^ (-b) := by
      rw [e2]; simp only [hφ, Lph, ← ha, ← hb, ← hcq]; ring
    rw [this]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (s.b _).2 c0.le) (rpow_nonneg x0.le _)
  -- the transforms of `φ` and of the truncations
  set t := -v with ht
  set IZ : ℝ → ℝ := fun w => ∫ u, LKZ (a + b) u * f (w + u) with hIZ
  set T : ℝ → ℝ := Tx (1 - a) φ with hT
  set Tn : ℕ → ℝ → ℝ := fun n => Tx (1 - a) (ξ n) with hTn
  have TZ : ∀ w, IZ w = NZ (a + b) * Z w := fun w => by
    simp only [hIZ, hZ, Av, NZ]
    rw [mul_div_cancel₀]; exact NZ0.ne'
  have Tval : ∀ w, T w = c * exp ((1 - b) * -w) * (NZ (a + b) * Z (-w)) := by
    intro w
    have h := tr_Z q f (-w)
    rw [← ha, ← hb, ← hcq, neg_neg, ← hφ] at h
    simp only [hT, Tx]
    rw [h, ← TZ]
    have : exp ((1 - a - 2) * w) * exp (-((a + b) * -w)) = exp ((1 - b) * -w) := by
      rw [← exp_add]; ring_nf
    simp only [hIZ]
    linear_combination (c * ∫ u, LKZ (a + b) u * f (-w + u)) * this
  have Tt : ∀ w, Tendsto (fun n => Tn n w) atTop (𝓝 (T w)) := by
    intro w
    simp only [hTn, hT, Tx]
    have i := s.int_Z (-w)
    rw [neg_neg, ← hφ] at i
    exact Tendsto.const_mul _ (trunc_tend i φ _ rfl)
  have J0 : ∀ w x : ℝ, 0 < x → 0 ≤ 1 - (1 + exp w * x) * exp (-(exp w * x)) := fun w x x0 =>
    (J_b (mul_pos (exp_pos w) x0)).1.le
  have Tle : ∀ n w, 0 ≤ Tn n w ∧ Tn n w ≤ T w := by
    intro n w
    have i := s.int_Z (-w)
    rw [neg_neg, ← hφ] at i
    simp only [hTn, hT, Tx]
    refine ⟨mul_nonneg (exp_pos _).le (setIntegral_nonneg measurableSet_Ioi fun x hx =>
      mul_nonneg (J0 w x hx) (ξ0 n x hx).1), mul_le_mul_of_nonneg_left ?_ (exp_pos _).le⟩
    refine integral_mono_of_nonneg ((ae_restrict_iff' measurableSet_Ioi).2 (ae_of_all _ fun x hx =>
      mul_nonneg (J0 w x hx) (ξ0 n x hx).1)) i ((ae_restrict_iff' measurableSet_Ioi).2 (ae_of_all _ fun x hx => ?_))
    exact mul_le_mul_of_nonneg_left (ξ0 n x hx).2 (J0 w x hx)
  have mTn : ∀ n, Measurable (Tn n) := by
    intro n
    have h : StronglyMeasurable (fun w => ∫ x in Ioi 0, (1 - (1 + exp w * x) * exp (-(exp w * x))) * ξ n x) := by
      have m : StronglyMeasurable (fun p : ℝ × ℝ => (1 - (1 + exp p.1 * p.2) * exp (-(exp p.1 * p.2))) * ξ n p.2) := by
        have := mξ n
        exact Measurable.stronglyMeasurable (by fun_prop)
      exact m.integral_prod_right'
    have := h.measurable
    simp only [hTn]
    unfold Tx
    fun_prop
  -- one past and one future filter
  set c1 : ℝ := c * exp ((1 - b) * v) * NZ (a + b) with hc1
  have c10 : 0 < c1 := by have := exp_pos ((1 - b) * v); simp only [hc1]; positivity
  set V : ℕ → ℝ := fun n => c1 * (UU (rr b n) (sg n) Z v / rr b n) with hV
  have filt : ∀ (r σ i : ℝ), 0 < r → i - σ * (1 - b) = r → ∀ (G : ℝ → ℝ),
      (∀ y, G y = T (t - σ * y)) →
      IntegrableOn (fun y => exp (-(i * y)) * G y) (Ioi 0) ∧
      ∫ y in Ioi 0, exp (-(i * y)) * G y = c1 * (UU r σ Z v / r) := by
    intro r σ i rp ir G hG
    have e : (fun y => exp (-(i * y)) * G y) = fun y => c1 * (exp (-(r * y)) * Z (v + σ * y)) := by
      funext y
      rw [hG, Tval]
      have w : -(t - σ * y) = v + σ * y := by rw [ht]; ring
      have : exp (-(i * y)) * exp ((1 - b) * (v + σ * y)) = exp ((1 - b) * v) * exp (-(r * y)) := by
        rw [← exp_add, ← exp_add, ← ir]; ring_nf
      rw [w]
      simp only [hc1]
      linear_combination (c * NZ (a + b) * Z (v + σ * y)) * this
    have I := exp_rint (g := fun y => Z (v + σ * y)) rp (by fun_prop) (M := C) fun x => by
      rw [abs_of_nonneg (s.d0.le.trans (bZ _).1)]; exact (bZ _).2
    rw [e]
    refine ⟨I.const_mul c1, ?_⟩
    rw [integral_const_mul]
    unfold UU
    rw [mul_div_cancel_left₀ _ rp.ne']
  have lim : ∀ i σ : ℝ, ∀ G : ℕ → ℝ → ℝ, ∀ H : ℝ → ℝ, (∀ n y, G n y = Tn n (t - σ * y)) →
      (∀ y, H y = T (t - σ * y)) → IntegrableOn (fun y => exp (-(i * y)) * H y) (Ioi 0) →
      Tendsto (fun n => ∫ y in Ioi 0, exp (-(i * y)) * G n y) atTop (𝓝 (∫ y in Ioi 0, exp (-(i * y)) * H y)) ∧
      ∀ n, 0 ≤ ∫ y in Ioi 0, exp (-(i * y)) * G n y ∧
        ∫ y in Ioi 0, exp (-(i * y)) * G n y ≤ ∫ y in Ioi 0, exp (-(i * y)) * H y := by
    intro i σ G H hG hH iH
    have bd : ∀ n y, 0 ≤ exp (-(i * y)) * G n y ∧ exp (-(i * y)) * G n y ≤ exp (-(i * y)) * H y := by
      intro n y
      rw [hG, hH]
      exact ⟨mul_nonneg (exp_pos _).le (Tle n _).1, mul_le_mul_of_nonneg_left (Tle n _).2 (exp_pos _).le⟩
    have mG : ∀ n, Measurable (fun y => exp (-(i * y)) * G n y) := by
      intro n
      have e : G n = fun y => Tn n (t - σ * y) := funext (hG n)
      rw [e]
      have := mTn n
      fun_prop
    refine ⟨tendsto_integral_of_dominated_convergence (fun y => exp (-(i * y)) * H y)
      (fun n => (mG n).aestronglyMeasurable) iH (fun n => ae_of_all _ fun y => ?_) (ae_of_all _ fun y => ?_),
      fun n => ⟨integral_nonneg fun y => (bd n y).1,
        integral_mono_of_nonneg (ae_of_all _ fun y => (bd n y).1) iH (ae_of_all _ fun y => (bd n y).2)⟩⟩
    · rw [Real.norm_of_nonneg (bd n y).1]; exact (bd n y).2
    · simp only [hG, hH]
      exact (Tt _).const_mul _
  -- the three kinds of term
  set An : ℕ → ℕ → ℝ := fun n m => match m with
    | 0 => Lf 1 (Tn n) t
    | 1 => Rf 0 (Tn n) t
    | (k+2) => Rf (k + 1) (Tn n) t with hAn
  have term : ∀ m, Tendsto (fun n => mm a m * An n m) atTop (𝓝 (mm a m * V m)) ∧
      ∀ n, 0 ≤ mm a m * An n m ∧ mm a m * An n m ≤ mm a m * V m := by
    intro m
    have main : Tendsto (fun n => An n m) atTop (𝓝 (V m)) ∧ ∀ n, 0 ≤ An n m ∧ An n m ≤ V m := by
      match m with
      | 0 =>
        have F := filt (rr b 0) 1 1 (r0 0) (by simp only [rr]; push_cast; ring) (fun y => T (t - y)) (fun y => by rw [one_mul])
        have L := lim 1 1 (fun n y => Tn n (t - y)) (fun y => T (t - y)) (fun n y => by rw [one_mul])
          (fun y => by rw [one_mul]) F.1
        rw [F.2] at L
        exact L
      | 1 =>
        have F := filt (rr b 1) (-1) 0 (r0 1) (by simp only [rr]; push_cast; ring) (fun y => T (t + y))
          (fun y => by rw [neg_one_mul, sub_neg_eq_add])
        have L := lim 0 (-1) (fun n y => Tn n (t + y)) (fun y => T (t + y))
          (fun n y => by rw [neg_one_mul, sub_neg_eq_add]) (fun y => by rw [neg_one_mul, sub_neg_eq_add]) F.1
        rw [F.2] at L
        exact L
      | (k+2) =>
        have F := filt (rr b (k+2)) (-1) (k + 1) (r0 _) (by simp only [rr]; push_cast; ring) (fun y => T (t + y))
          (fun y => by rw [neg_one_mul, sub_neg_eq_add])
        have L := lim (k+1) (-1) (fun n y => Tn n (t + y)) (fun y => T (t + y))
          (fun n y => by rw [neg_one_mul, sub_neg_eq_add]) (fun y => by rw [neg_one_mul, sub_neg_eq_add]) F.1
        rw [F.2] at L
        exact L
    exact ⟨main.1.const_mul _, fun n => ⟨mul_nonneg (m0 m) (main.2 n).1,
      mul_le_mul_of_nonneg_left (main.2 n).2 (m0 m)⟩⟩
  -- the left side
  set IP : ℝ := ∫ u, Lkk b u * f (v + u) with hIP
  set E : ℝ := Gamma (2 - a) * (c * exp ((1 - b) * v) * IP) with hE
  set En : ℕ → ℝ := fun n => Gamma (2 - a) * Ex 0 a (ξ n) t with hEn
  have G0 : 0 < Gamma (2 - a) := Gamma_pos_of_pos (by linarith only [a1])
  have Eval : Ex 0 a φ t = c * exp ((1 - b) * v) * IP := by
    have h := tr_k q f v (i := b) (j := a) (by rw [← ha, ← hb]; ring)
    rw [← hcq, ← hφ, ← ht, ← hIP] at h
    have e : (fun x => (1 - exp (-(exp t * x))) / exp t * x ^ a * φ x)
        = fun x => exp (-t) * (x ^ a * (1 - exp (-(exp t * x))) * φ x) := by
      funext x; rw [div_eq_mul_inv, ← exp_neg]; ring
    unfold Ex
    rw [zero_mul, exp_zero, one_mul, e, integral_const_mul, h, ht, neg_neg]
    have : exp v * exp (-(b * v)) = exp ((1 - b) * v) := by rw [← exp_add]; ring_nf
    linear_combination (c * IP) * this
  have Et : Tendsto En atTop (𝓝 E) := by
    simp only [hEn, hE, ← Eval]
    refine Tendsto.const_mul _ ?_
    unfold Ex
    refine Tendsto.const_mul _ (trunc_tend ?_ φ _ rfl)
    have i := s.int_k v (i := b) (j := a) (by rw [← ha, ← hb]; ring) b0 a0 le_rfl ba.le
    rw [← hφ, ← ht] at i
    have e : (fun x => (1 - exp (-(exp t * x))) / exp t * x ^ a * φ x)
        = fun x => (exp t)⁻¹ * (x ^ a * (1 - exp (-(exp t * x))) * φ x) := by
      funext x; ring
    rw [e]; exact i.const_mul _
  have Ele : ∀ n, En n ≤ E := by
    intro n
    simp only [hEn, hE, ← Eval]
    refine mul_le_mul_of_nonneg_left ?_ G0.le
    unfold Ex
    refine mul_le_mul_of_nonneg_left ?_ (exp_pos _).le
    have k1 : ∀ x : ℝ, 0 < x → 0 ≤ (1 - exp (-(exp t * x))) / exp t * x ^ a := fun x x0 =>
      mul_nonneg (div_nonneg (k0_b (mul_pos (exp_pos t) x0)).1.le (exp_pos _).le) (rpow_nonneg x0.le _)
    have i := s.int_k v (i := b) (j := a) (by rw [← ha, ← hb]; ring) b0 a0 le_rfl ba.le
    rw [← hφ, ← ht] at i
    have i' : IntegrableOn (fun x => (1 - exp (-(exp t * x))) / exp t * x ^ a * φ x) (Ioi 0) := by
      have e : (fun x => (1 - exp (-(exp t * x))) / exp t * x ^ a * φ x)
          = fun x => (exp t)⁻¹ * (x ^ a * (1 - exp (-(exp t * x))) * φ x) := by
        funext x; ring
      rw [e]; exact i.const_mul _
    exact integral_mono_of_nonneg ((ae_restrict_iff' measurableSet_Ioi).2 (ae_of_all _ fun x hx =>
      mul_nonneg (k1 x hx) (ξ0 n x hx).1)) i' ((ae_restrict_iff' measurableSet_Ioi).2 (ae_of_all _ fun x hx =>
      mul_le_mul_of_nonneg_left (ξ0 n x hx).2 (k1 x hx)))
  -- recovery
  have R : ∀ n, HasSum (fun m => mm a m * An n m) (En n) := by
    intro n
    obtain ⟨S, Q⟩ := _root_.Smol1.recovery a0 a1 (mξ n) (iξ n) t
    have H : HasSum (fun k => mm a (k+2) * An n (k+2)) (∑' k : ℕ, hc a (k+1) * Rf (k+1) (Tn n) t) := S.hasSum
    have H := (hasSum_nat_add_iff (f := fun m => mm a m * An n m) 2).1 H
    have e : En n = (∑' k : ℕ, hc a (k+1) * Rf (k+1) (Tn n) t)
        + ∑ i ∈ Finset.range 2, mm a i * An n i := by
      simp only [hEn, Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
      rw [Q]
      simp only [mm, hAn, hTn]
      ring
    rwa [e]
  have P : ∀ K : ℕ, ∑ m ∈ Finset.range K, mm a m * V m ≤ E := by
    intro K
    refine le_of_tendsto_of_tendsto' (tendsto_finsetSum _ fun m _ => (term m).1) tendsto_const_nhds fun n => ?_
    exact (sum_le_hasSum _ (fun m _ => ((term m).2 n).1) (R n)).trans (Ele n)
  have nnV : ∀ m, 0 ≤ mm a m * V m := fun m => ((term m).2 0).1.trans ((term m).2 0).2
  have SV : Summable (fun m => mm a m * V m) := summable_of_sum_range_le nnV P
  have T2 : Tendsto (fun n => ∑' m, mm a m * An n m) atTop (𝓝 (∑' m, mm a m * V m)) := by
    refine tendsto_tsum_of_dominated_convergence SV (fun m => (term m).1) (Eventually.of_forall fun n m => ?_)
    rw [Real.norm_of_nonneg ((term m).2 n).1]; exact ((term m).2 n).2
  have T3 : (fun n => ∑' m, mm a m * An n m) = En := funext fun n => (R n).tsum_eq
  rw [T3] at T2
  have Q : HasSum (fun m => mm a m * V m) E := by
    rw [tendsto_nhds_unique Et T2]; exact SV.hasSum
  set K : ℝ := (Gamma (2 - a) * c * exp ((1 - b) * v) * Nk b)⁻¹ with hK
  have Q' := Q.mul_left K
  have e1 : (fun m => K * (mm a m * V m)) = fun m => ww q m * UU (rr b m) (sg m) Z v := by
    funext m
    have := (r0 m).ne'
    have := c0.ne'
    have := NP0.ne'
    have := G0.ne'
    have := (exp_pos ((1 - b) * v)).ne'
    simp only [hK, hV, hc1, ww, ← ha, ← hb]
    field_simp
  have e2 : K * E = Av (Lkk b) f v := by
    have := c0.ne'
    have := NP0.ne'
    have := G0.ne'
    have := (exp_pos ((1 - b) * v)).ne'
    have e3 : Av (Lkk b) f v = IP / Nk b := rfl
    rw [e3]
    simp only [hK, hE]
    field_simp
  rwa [e1, e2] at Q'

end
end Smol1
