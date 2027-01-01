import Piece1.E2Prof
import Piece1.Scalar

/-! The ratio `W = B/A` for `α - β < 1`: comparison with the law `x^{-3/2} e^{-x/4κ}`. -/
open MeasureTheory Set Filter Topology Real Bio.smoluchowski_self_similar_uniqueness
open scoped ENNReal
namespace Smol1
noncomputable section

private def gl (ρ : Measure ℝ) (u : ℝ) : ℝ := ∫ x, k0 (u * x) ∂ρ

/-- A measure on `(0,∞)` with first moment one and moments of orders `d` and `1 + d`. -/
private structure Law (ρ : Measure ℝ) (d : ℝ) : Prop where
 fin : SFinite ρ
 pos : ∀ᵐ x ∂ρ, 0 < x
 j1 : HasMom ρ (1:ℝ)
 jd : HasMom ρ d
 jD : HasMom ρ (1 + d)
 m1 : ∫ x, x ^ (1:ℝ) ∂ρ = 1

private lemma law_int {ρ : Measure ℝ} {d s : ℝ} (d0 : 0 < d) (d1 : d < 1) (hs : 0 < s) (L : Law ρ d) :
  IntegrableOn (fun u => gl ρ u * u ^ (-1 - d)) (Ioi 0) ∧
  IntegrableOn (fun u => (gl ρ u - gl ρ (s + u) + gl ρ s) * u ^ (-1 - d)) (Ioi 0) ∧
  ∫ u in Ioi 0, (gl ρ u - gl ρ (s + u) + gl ρ s) * u ^ (-1 - d) = C0 d * ∫ x, k0 (s * x) * x ^ d ∂ρ ∧
  IntegrableOn (fun u => (u - gl ρ u) * u ^ (-1 - (1 + d))) (Ioi 0) ∧
  ∫ u in Ioi 0, (u - gl ρ u) * u ^ (-1 - (1 + d)) = C1 (1 + d) * ∫ x, x ^ (1 + d) ∂ρ := by
 have := L.fin
 have k : ∀ u, 0 ≤ u → Integrable (fun x => k0 (u * x)) ρ := fun u hu =>
  int_le L.pos (by unfold k0; fun_prop) (L.j1.const_mul u) fun x hx =>
   ⟨k0_nonneg (mul_nonneg hu hx.le), by rw [rpow_one]; exact k0_le_self _⟩
 have F0 := frac_pos (w := fun _ => 1) (hasK_k0 d0 d1) continuous_k0 (fun _ => k0_nonneg) L.pos measurable_const
  (fun _ _ => zero_le_one) (by simpa only [one_mul] using L.jd)
 have F1 := frac_pos (w := fun _ => 1) (hasK_k1 (p := 1 + d) (by linarith) (by linarith)) continuous_k1
  (fun v _ => k1_nonneg v) L.pos measurable_const (fun _ _ => zero_le_one) (by simpa only [one_mul] using L.jD)
 have Fs := frac_pos (w := fun x => k0 (s * x)) (hasK_k0 d0 d1) continuous_k0 (fun _ => k0_nonneg) L.pos
  (by unfold k0; fun_prop) (fun x hx => k0_nonneg (mul_pos hs hx).le)
  (int_le L.pos (by unfold k0; fun_prop) L.jd fun x hx => ⟨mul_nonneg (k0_nonneg (mul_pos hs hx).le) (by positivity),
   mul_le_of_le_one_left (by positivity) (k0_le_one _)⟩)
 simp only [mul_one, one_mul] at F0 F1
 have es : EqOn (fun u => (∫ x, k0 (u * x) * k0 (s * x) ∂ρ) * u ^ (-1 - d))
   (fun u => (gl ρ u - gl ρ (s + u) + gl ρ s) * u ^ (-1 - d)) (Ioi 0) := fun u (hu : 0 < u) => by
  simp only [gl]
  rw [← integral_sub (k u hu.le) (k _ (add_pos hs hu).le), ← integral_add (f := fun x => k0 (u * x) - k0 ((s + u) * x)) ((k u hu.le).sub (k _ (add_pos hs hu).le)) (k s hs.le)]
  congr 2 with x
  simp only [k0]; rw [add_mul, neg_add, exp_add]; ring
 have e1 : EqOn (fun u => (∫ x, k1 (u * x) ∂ρ) * u ^ (-1 - (1 + d)))
   (fun u => (u - gl ρ u) * u ^ (-1 - (1 + d))) (Ioi 0) := fun u (hu : 0 < u) => by
  simp only [gl]
  congr 1
  nth_rewrite 2 [← mul_one u]
  rw [← L.m1, ← integral_const_mul, ← integral_sub (L.j1.const_mul u) (k u hu.le)]
  congr 1 with x
  rw [rpow_one]; unfold k0 k1; ring
 exact ⟨F0.1, Fs.1.congr_fun es measurableSet_Ioi, (setIntegral_congr_fun measurableSet_Ioi es).symm.trans Fs.2,
  F1.1.congr_fun e1 measurableSet_Ioi, (setIntegral_congr_fun measurableSet_Ioi e1).symm.trans F1.2⟩

/-- Two laws whose transforms cross once, at `s`. -/
private lemma law_cmp {ρ σ : Measure ℝ} {d s : ℝ} (d0 : 0 < d) (d1 : d < 1) (hs : 0 < s) (L : Law ρ d)
  (K : Law σ d) (e : gl ρ s = gl σ s) (lo : ∀ u, 0 < u → u ≤ s → gl σ u ≤ gl ρ u)
  (hi : ∀ u, s ≤ u → gl ρ u ≤ gl σ u) :
  ∫ x, k0 (s * x) * x ^ d ∂σ ≤ ∫ x, k0 (s * x) * x ^ d ∂ρ ∧
  s * ((∫ x, x ^ (1 + d) ∂ρ) - ∫ x, x ^ (1 + d) ∂σ)
    ≤ (∫ x, k0 (s * x) * x ^ d ∂ρ) - ∫ x, k0 (s * x) * x ^ d ∂σ := by
 obtain ⟨a1, b1, c1, p1, q1⟩ := law_int d0 d1 hs L
 obtain ⟨a2, b2, c2, p2, q2⟩ := law_int d0 d1 hs K
 set P := ∫ x, k0 (s * x) * x ^ d ∂ρ
 set Q := ∫ x, k0 (s * x) * x ^ d ∂σ
 set M := ∫ x, x ^ (1 + d) ∂ρ
 set N := ∫ x, x ^ (1 + d) ∂σ
 set g := fun u => gl ρ u - gl σ u with hg
 have iF : IntegrableOn (fun u => g u * u ^ (-1 - d)) (Ioi 0) :=
  (a1.sub a2).congr (.of_forall fun u => by simp only [hg, Pi.sub_apply]; ring)
 have ih : IntegrableOn (fun u => g (s + u) * u ^ (-1 - d)) (Ioi 0) :=
  (iF.sub (b1.sub b2)).congr (.of_forall fun u => by simp only [hg, Pi.sub_apply, e]; ring)
 have iG : IntegrableOn (fun u => g u * u ^ (-1 - (1 + d))) (Ioi 0) :=
  (p2.sub p1).congr (.of_forall fun u => by simp only [hg, Pi.sub_apply]; ring)
 have vG : ∫ u in Ioi 0, g u * u ^ (-1 - (1 + d)) = C1 (1 + d) * (N - M) := by
  rw [mul_sub, ← q1, ← q2, ← integral_sub p2 p1]
  congr 1 with u; ring
 have vF : (∫ u in Ioi 0, g u * u ^ (-1 - d)) - ∫ u in Ioi 0, g (s + u) * u ^ (-1 - d) = C0 d * (P - Q) := by
  rw [mul_sub, ← c1, ← c2, ← integral_sub b1 b2, ← integral_sub iF ih]
  congr 1 with u; simp only [hg, e]; ring
 have hk : ∀ u, g (s + u) * u ^ (-1 - d) = g (s + u) * (s + u - s) ^ (-1 - d) := fun u => by rw [add_sub_cancel_left]
 simp only [hk] at ih vF
 have ik := int_shift' (h := fun y => g y * (y - s) ^ (-1 - d)) ih
 rw [int_shift (fun y => g y * (y - s) ^ (-1 - d)), ← intervalIntegral.integral_interval_add_Ioi iF
  (iF.mono_set (Ioi_subset_Ioi hs.le)), intervalIntegral.integral_of_le hs.le] at vF
 rw [← intervalIntegral.integral_interval_add_Ioi iG (iG.mono_set (Ioi_subset_Ioi hs.le)),
  intervalIntegral.integral_of_le hs.le] at vG
 have low : ∀ r : ℝ, 0 ≤ ∫ u in Ioc 0 s, g u * u ^ r := fun r => setIntegral_nonneg measurableSet_Ioc fun u hu =>
  mul_nonneg (sub_nonneg.2 (lo u hu.1 hu.2)) (rpow_nonneg hu.1.le _)
 have G2 : ∫ u in Ioi s, g u * u ^ (-1 - (1 + d)) ≤ 0 := setIntegral_nonpos measurableSet_Ioi fun u hu =>
  mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.2 (hi u (le_of_lt hu))) (rpow_nonneg (hs.trans hu).le _)
 have main := setIntegral_mono_on (ik.sub (iF.mono_set (Ioi_subset_Ioi hs.le)))
  ((iG.mono_set (Ioi_subset_Ioi hs.le)).const_mul ((1 + d) * s)) measurableSet_Ioi fun y (hy : s < y) => by
  have y0 : 0 < y := hs.trans hy
  have sy : 0 < 1 - s / y := sub_pos.2 ((div_lt_one y0).2 hy)
  have a : (y - s) ^ (-1 - d) = y ^ (-1 - d) * (1 - s / y) ^ (-1 - d) := by
   rw [← mul_rpow y0.le sy.le]; congr 1; field_simp
  have b : 1 + (1 + d) * (s / y) ≤ (1 - s / y) ^ (-1 - d) := by
   rw [rpow_def_of_pos sy]
   have := mul_le_mul_of_nonneg_left (log_le_sub_one_of_pos sy) (show 0 ≤ 1 + d by linarith)
   linear_combination this + add_one_le_exp (log (1 - s / y) * (-1 - d))
  have p : y ^ (-1 - (1 + d)) = y ^ (-1 - d) / y := by
   rw [show -1 - (1 + d) = (-1 - d) - 1 by ring, rpow_sub y0, rpow_one]
  have := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left b (rpow_nonneg y0.le (-1 - d)))
   (neg_nonneg.2 (sub_nonpos.2 (hi y hy.le)))
  simp only [Pi.sub_apply]
  rw [a, p]
  linear_combination this
 simp only [Pi.sub_apply] at main
 rw [integral_const_mul, integral_sub ik (iF.mono_set (Ioi_subset_Ioi hs.le))] at main
 have C00 := C0_pos d0 d1
 have sd : 0 < (1 + d) * s := mul_pos (by linarith) hs
 refine ⟨sub_nonneg.1 (nonneg_of_mul_nonneg_right (a := C0 d) ?_ C00), le_of_mul_le_mul_left ?_ C00⟩
 · linear_combination main + low (-1 - d) + (1 + d) * s * G2 + vF
 · have c : C0 d = C1 (1 + d) * (1 + d) := by
    unfold C1; rw [add_sub_cancel_left, div_mul_cancel₀ _ (by linarith)]
   linear_combination main + low (-1 - d) + (1 + d) * s * low (-1 - (1 + d)) + vF + (1 + d) * s * vG + s * (M - N) * c

/-- The law `x^β dμ / H` of a profile. -/
private lemma law_prof {α β : ℝ} {μ : Measure ℝ} (N : NP α β μ) :
  ∃ ρ, Law ρ (α - β) ∧ (∀ t, gl ρ t = Tr μ β t / Mom μ (1 + β)) ∧
   (∀ s, ∫ x, k0 (s * x) * x ^ (α - β) ∂ρ = Tr μ α s / Mom μ (1 + β)) ∧
   ∫ x, x ^ (1 + (α - β)) ∂ρ = 1 / Mom μ (1 + β) := by
 have H0 := N.H0
 have := N.P.sfin
 have b := N.b0
 have a := N.a1
 have g := N.gap
 set H := Mom μ (1 + β) with hH
 have w := int_wd (μ := μ) (φ := fun x => x ^ β / H) (by fun_prop) (N.pos.mono fun x hx => by positivity)
 have V : ∀ e : ℝ, HasMom μ (β + e) →
   Integrable (fun x => x ^ e) (μ.withDensity fun x => ENNReal.ofReal (x ^ β / H)) ∧
   ∫ x, x ^ e ∂(μ.withDensity fun x => ENNReal.ofReal (x ^ β / H)) = Mom μ (β + e) / H := by
  intro e i
  have ev : (fun x => x ^ β / H * x ^ e) =ᵐ[μ] fun x => x ^ (β + e) / H :=
   N.pos.mono fun x hx => by simp only [rpow_add hx, div_mul_eq_mul_div]
  exact ⟨(w _).2.2 ((i.div_const H).congr ev.symm), by rw [(w _).1, integral_congr_ae ev, integral_div]; rfl⟩
 have e1 : β + (1 + (α - β)) = 1 + α := by ring
 have v1 := V 1 (by rw [add_comm]; exact N.iH)
 have vD := V (1 + (α - β)) (by rw [e1]; exact N.iA)
 rw [add_comm β 1, ← hH, div_self H0.ne'] at v1
 rw [e1, N.n] at vD
 refine ⟨_, ⟨inferInstance, (withDensity_absolutelyContinuous μ _).ae_le N.pos, v1.1,
  (V _ (N.int (.inr (by linarith)) (by linarith))).1, vD.1, v1.2⟩, fun t => ?_, fun s => ?_, vD.2⟩
 · unfold gl Tr
   rw [(w _).1, ← integral_div]
   congr 1 with x; unfold k0; ring
 · rw [(w _).1]
   unfold Tr
   rw [← integral_div]
   refine integral_congr_ae (N.pos.mono fun x hx => ?_)
   simp only [k0]
   rw [← add_sub_cancel β α, rpow_add hx, add_sub_cancel]; ring

/-- The comparison law. -/
private lemma law_gam {d κ s : ℝ} (hκ : 0 < κ) (d0 : 1 / 2 < d) (hs : 0 < s) :
  ∃ σ : Measure ℝ, Law σ d ∧ (∀ t, 0 < t → gl σ t = (√(1 + 4 * κ * t) - 1) / (2 * κ)) ∧
   ∫ x, x ^ (1 + d) ∂σ = (4 * κ) ^ d * Gamma (d + 1 / 2) / √π ∧
   ∫ x, k0 (s * x) * x ^ d ∂σ = s * ((1 - (1 + 4 * (κ * s)) ^ (-(d - 1 / 2)))
     / (4 * (κ * s) * (d - 1 / 2))) * ((4 * κ) ^ d * Gamma (d + 1 / 2) / √π) := by
 set a := 4 * κ with ha
 have a0 : 0 < a := by positivity
 have sa := sqrt_pos.2 a0
 have sp := sqrt_pos.2 pi_pos
 have half : a ^ ((1:ℝ) / 2) = √a := (sqrt_eq_rpow a).symm
 set φ : ℝ → ℝ := fun z => z ^ (-(3/2) : ℝ) * exp (-(z / a)) / (√π * √a) with hφ
 have pos0 : ∀ᵐ x ∂(volume.restrict (Ioi (0:ℝ))), 0 < x := ae_restrict_mem measurableSet_Ioi
 have w := int_wd (μ := volume.restrict (Ioi (0:ℝ))) (φ := φ) (by fun_prop) (pos0.mono fun x hx => by positivity)
 set σ := (volume.restrict (Ioi (0:ℝ))).withDensity fun x => ENNReal.ofReal (φ x)
 have G : ∀ e u : ℝ, 1 / 2 < e → 0 ≤ u → Integrable (fun x => x ^ e * exp (-(u * x))) σ ∧
   ∫ x, x ^ e * exp (-(u * x)) ∂σ = Gamma (e - 1 / 2) * (1 / (u + 1 / a)) ^ (e - 1 / 2) / (√π * √a) := by
  intro e u he hu
  have g := Gamma_pos_of_pos (sub_pos.2 he)
  have v : ∫ x, x ^ e * exp (-(u * x)) ∂σ
    = Gamma (e - 1 / 2) * (1 / (u + 1 / a)) ^ (e - 1 / 2) / (√π * √a) := by
   rw [(w _).1, mul_comm (Gamma _),
    ← integral_rpow_mul_exp_neg_mul_Ioi (sub_pos.2 he) (by positivity : 0 < u + 1 / a), ← integral_div]
   refine integral_congr_ae (pos0.mono fun x hx => ?_)
   simp only [hφ]
   rw [show x ^ (e - 1 / 2 - 1) = x ^ (-(3/2) : ℝ) * x ^ e by rw [← rpow_add hx]; congr 1; ring,
    show -((u + 1 / a) * x) = -(x / a) + -(u * x) by ring, exp_add]
   ring
  exact ⟨.of_integral_ne_zero (by rw [v]; positivity), v⟩
 have G0 : ∀ e : ℝ, 1 / 2 < e → HasMom σ e ∧
   ∫ x, x ^ e ∂σ = Gamma (e - 1 / 2) * a ^ (e - 1 / 2) / (√π * √a) := fun e he => by
  simpa only [zero_mul, neg_zero, exp_zero, mul_one, zero_add, one_div_one_div] using G e 0 he le_rfl
 have v1 := G0 1 (by norm_num)
 refine ⟨σ, ⟨inferInstance, (withDensity_absolutelyContinuous _ _).ae_le pos0, v1.1, (G0 d d0).1,
  (G0 _ (by linarith)).1, ?_⟩, fun t ht => ?_, ?_, ?_⟩
 · rw [v1.2, show (1:ℝ) - 1 / 2 = 1 / 2 by norm_num, Gamma_one_half_eq, half, div_self (by positivity)]
 · have K := hasK_k0 (p := 1/2) (by norm_num) (by norm_num)
   have A := hasK_scale K (show 0 < t + 1 / a by positivity)
   have B := hasK_scale K (show 0 < 1 / a by positivity)
   have e : gl σ t = ((t + 1 / a) ^ ((1:ℝ)/2) * C0 (1/2) - (1 / a) ^ ((1:ℝ)/2) * C0 (1/2)) / (√π * √a) := by
    rw [← A.2, ← B.2, ← integral_sub A.1 B.1, ← integral_div]
    unfold gl
    rw [(w _).1]
    congr 1 with x
    have p : exp (-(x / a)) * k0 (t * x) = k0 (x * (t + 1 / a)) - k0 (x * (1 / a)) := by
     unfold k0
     rw [show -(x * (t + 1 / a)) = -(x / a) + -(t * x) by ring, exp_add, mul_one_div]
     ring
    simp only [hφ]
    rw [show (-1 - 1 / 2 : ℝ) = -(3/2) by norm_num, ← sub_mul, ← p]; ring
   have g : C0 (1/2) = 2 * √π := by unfold C0; norm_num [Gamma_one_half_eq]; ring
   rw [e, g, ← sqrt_eq_rpow, ← sqrt_eq_rpow, show t + 1 / a = (1 + a * t) / a by field_simp; ring,
    sqrt_div (by positivity), sqrt_div zero_le_one, sqrt_one]
   field_simp
   rw [sq_sqrt a0.le, ha]; ring
 · rw [(G0 _ (by linarith)).2, show 1 + d - 1 / 2 = d + 1 / 2 by ring, rpow_add a0, half]
   field_simp
 · have i := G0 d d0
   have j := G d s d0 hs.le
   have e : ∫ x, k0 (s * x) * x ^ d ∂σ = (∫ x, x ^ d ∂σ) - ∫ x, x ^ d * exp (-(s * x)) ∂σ := by
    rw [← integral_sub i.1 j.1]
    congr 1 with x; unfold k0; ring
   have y : 4 * (κ * s) = a * s := by rw [ha]; ring
   have y0 : 0 < 1 + a * s := by positivity
   have d2 := sub_pos.2 d0
   have g : Gamma (d + 1 / 2) = (d - 1 / 2) * Gamma (d - 1 / 2) := by
    rw [← Gamma_add_one d2.ne']; congr 1; ring
   have q : a ^ d = a ^ (d - 1 / 2) * √a := by rw [← half, ← rpow_add a0, sub_add_cancel]
   rw [e, i.2, j.2, show 1 / (s + 1 / a) = a * (1 + a * s)⁻¹ by field_simp; ring,
    mul_rpow a0.le (inv_nonneg.2 y0.le), inv_rpow y0.le, ← rpow_neg y0.le, g, q, y]
   generalize d - 1 / 2 = c at d2 ⊢
   field_simp
   rw [sq_sqrt a0.le]
/-- `sinh` is convex on `(0,∞)`. -/
lemma sinh_conv {c x : ℝ} (c0 : 0 ≤ c) (c1 : c ≤ 1) (x0 : 0 ≤ x) : sinh (c * x) ≤ c * sinh x := by
 have cv : ConvexOn ℝ (Ici 0) sinh := by
  refine MonotoneOn.convexOn_of_deriv (convex_Ici 0) (by fun_prop) (by fun_prop) ?_
  rw [Real.deriv_sinh, interior_Ici]
  exact fun a (ha : 0 < a) b (hb : 0 < b) h => cosh_le_cosh.2 (by rwa [abs_of_pos ha, abs_of_pos hb])
 simpa using cv.2 (mem_Ici.2 x0) self_mem_Ici c0 (sub_nonneg.2 c1) (add_sub_cancel _ _)

private lemma exp_F {d t : ℝ} (d0 : 1 / 2 < d) (t0 : 0 < t) :
  (2 * d - 1) * (exp t - 1) / (1 - exp (-((2 * d - 1) * t))) ≤ (exp (2 * d * t) - 1) / (2 * d * t) := by
 set h := 2 * d - 1 with hh
 have h0 : 0 < h := by linarith
 have S : ∀ v : ℝ, exp (2 * v) - 1 = 2 * exp v * sinh v := fun v => by
  rw [sinh_eq, two_mul, exp_add, exp_neg]; field_simp
 have a1 : exp t - 1 = 2 * exp (t / 2) * sinh (t / 2) := by rw [← S, mul_div_cancel₀ t two_ne_zero]
 have a2 : 1 - exp (-(h * t)) = 2 * exp (-(h * t / 2)) * sinh (h * t / 2) := by
  have := S (-(h * t / 2))
  rw [sinh_neg, mul_neg, mul_div_cancel₀ _ two_ne_zero] at this
  linarith
 have a3 : exp (2 * d * t) - 1 = 2 * exp (d * t) * sinh (d * t) := by rw [← S, mul_assoc]
 have a4 : exp (d * t) = exp (t / 2) * (exp (-(h * t / 2)))⁻¹ := by
  rw [← exp_neg, ← exp_add]; congr 1; rw [hh]; ring
 have s0 : 0 < sinh (h * t / 2) := sinh_pos_iff.2 (by positivity)
 have dt : 0 < d * t := mul_pos (by linarith) t0
 have s2 := sinh_conv (c := 1 / (2 * d)) (div_nonneg zero_le_one (by linarith)) ((div_le_one (by linarith)).2 (by linarith))
  dt.le
 have ed : 1 / (2 * d) * (d * t) = t / 2 := by
  have : d ≠ 0 := by linarith
  field_simp
 rw [ed, div_mul_eq_mul_div, one_mul, le_div_iff₀ (by linarith)] at s2
 have key : h * t * (sinh (t / 2) * (2 * d)) ≤ 2 * sinh (h * t / 2) * sinh (d * t) := by
  refine mul_le_mul (by linarith [self_le_sinh_iff.2 (show 0 ≤ h * t / 2 by positivity)]) s2 ?_ (by positivity)
  exact mul_nonneg (sinh_nonneg_iff.2 (half_pos t0).le) (by linarith)
 rw [div_le_div_iff₀ (by rw [a2]; positivity) (by linarith), a1, a2, a3, a4]
 have := mul_le_mul_of_nonneg_left key (show 0 ≤ 2 * exp (t / 2) by positivity)
 refine le_trans (le_of_eq (by ring)) (this.trans_eq ?_)
 field_simp

lemma NP.small {α β s : ℝ} {μ : Measure ℝ} (N : NP α β μ) (d1 : α - β < 1) (hs : 0 < s) :
  (Tr μ β s / Tr μ α s - Mom μ (1 + β)) ^ 2
    ≤ Tr μ β s / Tr μ α s * (s ^ (α - β) * (√π / (4 * Gamma (α - β + 1 / 2)))) := by
 have H0 := N.H0
 have A0 := N.A0 hs
 have Hw := N.low.2 s hs
 have d0 := N.gap
 obtain ⟨ρ, L, gρ, Pρ, Mρ⟩ := law_prof N
 set H := Mom μ (1 + β) with hH
 set d := α - β with hd
 set f := fun t => (t * H - Tr μ β t) / Tr μ β t ^ 2 with hf
 have κ0 : 0 < H * f s := by
  obtain ⟨p, _, e, _⟩ := N.h hs
  refine mul_pos H0 (div_pos ?_ (pow_pos (N.B0 hs) 2))
  rw [e]; linarith [mul_pos (mul_pos hs H0) p]
 set κ := H * f s with hκ
 obtain ⟨σ, K, gσ, Mσ, Pσ⟩ := law_gam κ0 d0 hs
 have cur : ∀ u, 0 < u → 0 ≤ gl ρ u ∧ 0 ≤ gl σ u ∧ u - gl ρ u = H * f u * gl ρ u ^ 2 ∧ u - gl σ u = κ * gl σ u ^ 2 := by
  intro u hu
  have B := N.B0 hu
  have rr := sq_sqrt (show 0 ≤ 1 + 4 * κ * u by positivity)
  have r1 : 1 ≤ √(1 + 4 * κ * u) := one_le_sqrt.2 (le_add_of_nonneg_right (by positivity))
  rw [gρ, gσ u hu]
  refine ⟨by positivity, div_nonneg (sub_nonneg.2 r1) (by positivity), by simp only [hf]; field_simp, ?_⟩
  have e : √(1 + 4 * κ * u) = 1 + 2 * κ * ((√(1 + 4 * κ * u) - 1) / (2 * κ)) := by field_simp; ring
  rw [e] at rr
  refine mul_left_cancel₀ κ0.ne' ?_
  linear_combination -rr / 4
 have sc : ∀ f g a b : ℝ, 0 < g → 0 ≤ a → f ≤ g → a + f * a ^ 2 = b + g * b ^ 2 → b ≤ a := by
  intro f g a b g0 a0 fg e
  refine not_lt.1 fun h => ?_
  have := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ a0 h.le 2) g0.le
  have := mul_le_mul_of_nonneg_right fg (sq_nonneg a)
  linarith
 have lo : ∀ u, 0 < u → u ≤ s → gl σ u ≤ gl ρ u := fun u hu us => by
  obtain ⟨y0, _, ey, ez⟩ := cur u hu
  exact sc _ κ _ _ κ0 y0 (mul_le_mul_of_nonneg_left (N.mono hu hs us) H0.le) (by linarith)
 have hi : ∀ u, s ≤ u → gl ρ u ≤ gl σ u := fun u su => by
  obtain ⟨_, z0, ey, ez⟩ := cur u (hs.trans_le su)
  have k := mul_le_mul_of_nonneg_left (N.mono hs (hs.trans_le su) su) H0.le
  exact sc κ _ _ _ (κ0.trans_le k) z0 k (by linarith)
 have es := le_antisymm (hi s le_rfl) (lo s hs le_rfl)
 have cmp := law_cmp (by linarith) d1 hs L K es lo hi
 rw [Pρ, Pσ, Mρ, Mσ] at cmp
 set y := κ * s with hy
 have y0 : 0 < y := mul_pos κ0 hs
 have e4 : 1 + 4 * κ * s = 1 + 4 * y := by rw [hy]; ring
 set r := √(1 + 4 * y) with hr
 have rr : r ^ 2 = 1 + 4 * y := sq_sqrt (by positivity)
 have r1 : 1 < r := by rw [hr, lt_sqrt zero_le_one]; linarith
 have r0 : 0 < r := by linarith
 have eB : Tr μ β s * (1 + r) = H * (2 * s) := by
  rw [gρ, gσ s hs, e4, ← hr, div_eq_div_iff H0.ne' (by positivity)] at es
  refine mul_left_cancel₀ κ0.ne' ?_
  linear_combination (1 + r) / 2 * es + H / 2 * rr
 set t := log r with ht
 have t0 : 0 < t := log_pos r1
 have er : exp t = r := exp_log r0
 set h := 2 * d - 1 with hh
 have h0 : 0 < h := by linarith
 set T := (1 - (1 + 4 * y) ^ (-(d - 1 / 2))) / (4 * y * (d - 1 / 2)) with hT
 have G0 : 0 < Gamma (d + 1 / 2) := Gamma_pos_of_pos (by linarith)
 set M := (4 * κ) ^ d * Gamma (d + 1 / 2) / √π with hM
 have M0 : 0 < M := by positivity
 have dn : 0 < 1 - exp (-(h * t)) := sub_pos.2 (exp_lt_one_iff.2 (neg_lt_zero.2 (mul_pos h0 t0)))
 have eT : T * (2 * y * h) = 1 - exp (-(h * t)) := by
  have pw : (1 + 4 * y) ^ (-(d - 1 / 2)) = exp (-(h * t)) := by
   rw [← rr, ← er, ← exp_nat_mul, ← exp_mul]; congr 1; rw [hh]; push_cast; ring
  rw [hT, pw, show 2 * y * h = 4 * y * (d - 1 / 2) by rw [hh]; ring,
   div_mul_cancel₀ _ (mul_pos (mul_pos four_pos y0) (sub_pos.2 d0)).ne']
 have T0 : 0 < T := pos_of_mul_pos_left (by rw [eT]; exact dn) (by positivity)
 have T1 : T ≤ 1 := by
  rw [hT, div_le_one (mul_pos (by positivity) (by linarith)), rpow_def_of_pos (by positivity)]
  have b := mul_le_mul_of_nonneg_right (log_le_sub_one_of_pos (show 0 < 1 + 4 * y by positivity))
   (show 0 ≤ d - 1 / 2 by linarith)
  linear_combination add_one_le_exp (log (1 + 4 * y) * -(d - 1 / 2)) + b
 have AT : s * T ≤ Tr μ α s := by
  refine (div_le_div_iff_of_pos_right H0).1 ?_
  rcases le_total M (1 / H) with n | n
  · have := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left T1 (sub_nonneg.2 n)) hs.le
    linear_combination cmp.2 + this
  · exact le_trans (le_of_eq (by ring)) ((mul_le_mul_of_nonneg_left n (mul_pos hs T0).le).trans cmp.1)
 set w := Tr μ β s / Tr μ α s with hw
 have w0 : 0 < w := H0.trans_le Hw
 have ew : w * Tr μ α s = Tr μ β s := div_mul_cancel₀ _ A0.ne'
 set X := 2 * d * t with hX
 have X0 : 0 < X := mul_pos (by linarith) t0
 have E0 : 0 < exp X - 1 := sub_pos.2 (one_lt_exp_iff.2 X0)
 -- `(r+1) T ≥ 2X/(e^X-1)`
 have FG : 2 * X ≤ (1 + r) * T * (exp X - 1) := by
  have := exp_F d0 t0
  rw [← hh, ← hX, er, div_le_div_iff₀ dn X0, ← eT] at this
  refine le_of_mul_le_mul_left ?_ (mul_pos h0 (sub_pos.2 r1))
  linear_combination 2 * this - h * T * (exp X - 1) * rr
 have u1 : w * X ≤ H * (exp X - 1) := by
  have := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left AT w0.le) (show 0 ≤ 1 + r by linarith)
  rw [ew, mul_comm (1 + r) (Tr μ β s), eB] at this
  refine le_of_mul_le_mul_left ?_ (mul_pos two_pos hs)
  linear_combination (exp X - 1) * this + w * s * FG
 have u4 : w * X * M ≤ exp X - 1 := by
  have := mul_le_mul_of_nonneg_left ((le_div_iff₀ H0).1 cmp.1) (show 0 ≤ (1 + r) * w by positivity)
  refine le_of_mul_le_mul_left ?_ (mul_pos (mul_pos two_pos hs) H0)
  linear_combination (exp X - 1) * this + w * s * M * H * FG + (exp X - 1) * (1 + r) * ew + (exp X - 1) * eB
 have big : (exp X - 1) * Gamma (d + 1 / 2) / √π ≤ M * s ^ d := by
  have e2 : exp X = (1 + 4 * y) ^ d := by
   rw [← rr, ← er, ← exp_nat_mul, ← exp_mul]; congr 1; rw [hX]; push_cast; ring
  have := rpow_add_le_add_rpow (a := 1) (b := 4 * y) zero_le_one (by positivity) (by linarith : 0 ≤ d) d1.le
  rw [one_rpow, ← e2] at this
  rw [hM, show (4 * κ) ^ d * Gamma (d + 1 / 2) / √π * s ^ d = (4 * κ) ^ d * s ^ d * Gamma (d + 1 / 2) / √π by ring,
   ← mul_rpow (by positivity) hs.le, mul_assoc, ← hy]
  gcongr
  linarith
 have u2 : w - H ≤ w * (√X / 2) := by
  have b : w * (X / (exp X - 1)) ≤ H := by rwa [← mul_div_assoc, div_le_iff₀ E0]
  linear_combination w * sqrt_bound X0 + b
 have u3 := pow_le_pow_left₀ (sub_nonneg.2 Hw) u2 2
 rw [mul_pow, div_pow (√X), sq_sqrt X0.le] at u3
 have u5 : w * X ≤ s ^ d * (√π / Gamma (d + 1 / 2)) := by
  refine le_of_mul_le_mul_right (u4.trans ?_) M0
  rw [div_le_iff₀ (sqrt_pos.2 pi_pos), ← le_div_iff₀ G0] at big
  exact big.trans_eq (by ring)
 refine u3.trans ?_
 rw [mul_comm 4, ← div_div]
 linear_combination w / 4 * u5

end
end Smol1
