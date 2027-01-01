import Pos.Second3
/-! The scalar second-moment argument: a transform `T` solving the signed equation vanishes. -/
open MeasureTheory Set Filter Topology Real Bio.smoluchowski_self_similar_uniqueness
namespace Smol1.Sec
noncomputable section

lemma ac_of_logd {f g : ℝ → ℝ} (cf : Continuous f) (d : ∀ t, HasDerivAt f (f t * g t) t) (bg : ∀ t, |g t| ≤ 2)
    (l r : ℝ) : AbsolutelyContinuousOnInterval f l r := by
  obtain ⟨K, hK⟩ := (isCompact_uIcc (a := l) (b := r)).exists_bound_of_continuousOn cf.continuousOn
  refine (Convex.lipschitzOnWith_of_nnnorm_hasDerivWithin_le (C := (2 * K).toNNReal) (convex_uIcc l r)
    (fun t _ => (d t).hasDerivWithinAt) fun t ht => ?_).absolutelyContinuousOnInterval
  have h := hK t ht
  rw [← NNReal.coe_le_coe, coe_nnnorm, Real.coe_toNNReal _ (by linarith [(norm_nonneg (f t)).trans h]), norm_mul]
  calc ‖f t‖ * ‖g t‖ ≤ K * 2 := mul_le_mul h (bg t) (norm_nonneg _) ((norm_nonneg _).trans h)
    _ = 2 * K := by ring

/-- pointwise algebra: filters first, then `T₀`, then `V` -/
lemma alg_point {T S Sq Z X A B h v k d n u D θ : ℝ} (D0 : 0 < D) (D1 : D < 1) (cs : ∀ l, 2 * l * S ≤ Sq + l ^ 2 * (1 - D))
    (eq : T = A * Z + B * X + S) (hθ : θ = 0 ∨ θ = 1) (J0 : θ = 1 → 0 < n + (1 - u) + v)
    (sign : h ^ 2 * A ^ 2 / D < 2 * (d * B + (h - 1) * k * A + v * (A + B) - v ^ 2 / 2)
      + θ * (((2 - h) * A + 2 * B - v) ^ 2 - ((2 - h) * A + 2 * B - v - 2 * d * B) ^ 2 / (n + (1 - u) + v))) :
    ∃ q, 0 < q ∧ q * Z ^ 2 ≤ 2 * (T - v * Z / 2) ^ 2 - 4 * (T - v * Z / 2) * S + 2 * Sq - 2 * h * A * (T - v * Z / 2) * Z
      + (d * B + (h - 1) * k * A + v * (A + B) - v ^ 2 / 2) * Z ^ 2
      + 2 * θ * (B ^ 2 * ((n - u + v) * (X - Z) ^ 2 - 2 * d * (X - Z) * Z)) := by
  set R := d * B + (h - 1) * k * A + v * (A + B) - v ^ 2 / 2 with hR
  set E := (2 - h) * A + 2 * B - v with hE
  set J := n + (1 - u) + v with hJ
  refine ⟨R - h ^ 2 * A ^ 2 / (2 * D) + θ * (E ^ 2 - (E - 2 * d * B) ^ 2 / J) / 2, ?_, ?_⟩
  · have : h ^ 2 * A ^ 2 / (2 * D) = h ^ 2 * A ^ 2 / D / 2 := by ring
    linarith
  have Θ0 : 0 < 1 - D := by linarith
  set V := B * (X - Z) with hV
  have eV : T - v * Z / 2 - S - h * A * Z / 2 = V + E * Z / 2 := by rw [hV, hE, eq]; ring
  have f : -(h ^ 2 * A ^ 2 * Z ^ 2 * (1 - D) / (2 * D)) ≤ 2 * Sq - 2 * S ^ 2 - 2 * h * A * S * Z := by
    have h1 := cs (S / (1 - D))
    have h2 : 2 * (S / (1 - D)) * S - (S / (1 - D)) ^ 2 * (1 - D) = S ^ 2 / (1 - D) := by field_simp; ring
    have h3 : 2 * (S ^ 2 / (1 - D)) - 2 * S ^ 2 - 2 * h * A * S * Z + h ^ 2 * A ^ 2 * Z ^ 2 * (1 - D) / (2 * D)
        = 2 * D / (1 - D) * (S - h * A * Z * (1 - D) / (2 * D)) ^ 2 := by
      field_simp; ring
    have h4 : 0 ≤ 2 * D / (1 - D) * (S - h * A * Z * (1 - D) / (2 * D)) ^ 2 :=
      mul_nonneg (div_nonneg (by linarith) Θ0.le) (sq_nonneg _)
    linarith
  have main : 2 * (V + E * Z / 2) ^ 2 + (R - h ^ 2 * A ^ 2 / (2 * D)) * Z ^ 2 ≤
      2 * (T - v * Z / 2) ^ 2 - 4 * (T - v * Z / 2) * S + 2 * Sq - 2 * h * A * (T - v * Z / 2) * Z + R * Z ^ 2 := by
    rw [← eV]
    have e : h ^ 2 * A ^ 2 * Z ^ 2 * (1 - D) / (2 * D) + h ^ 2 * A ^ 2 * Z ^ 2 / 2 = h ^ 2 * A ^ 2 / (2 * D) * Z ^ 2 := by
      field_simp; ring
    nlinarith [f, e]
  have eB : B ^ 2 * ((n - u + v) * (X - Z) ^ 2 - 2 * d * (X - Z) * Z) = (J - 1) * V ^ 2 - 2 * d * B * V * Z := by
    rw [hV, hJ]; ring
  rw [eB]
  rcases hθ with rfl | rfl
  · simp only [zero_mul, mul_zero, zero_div, add_zero]
    exact le_trans (le_add_of_nonneg_left (mul_nonneg zero_le_two (sq_nonneg _))) main
  · simp only [one_mul, mul_one]
    have J1 := J0 rfl
    have sq : 2 * (V + E * Z / 2) ^ 2 + 2 * ((J - 1) * V ^ 2 - 2 * d * B * V * Z)
        = 2 * J * (V + (E - 2 * d * B) * Z / (2 * J)) ^ 2 + (E ^ 2 - (E - 2 * d * B) ^ 2 / J) / 2 * Z ^ 2 := by
      field_simp; ring
    have pos : 0 ≤ 2 * J * (V + (E - 2 * d * B) * Z / (2 * J)) ^ 2 := mul_nonneg (by linarith) (sq_nonneg _)
    calc (R - h ^ 2 * A ^ 2 / (2 * D) + (E ^ 2 - (E - 2 * d * B) ^ 2 / J) / 2) * Z ^ 2
        = (R - h ^ 2 * A ^ 2 / (2 * D)) * Z ^ 2 + (E ^ 2 - (E - 2 * d * B) ^ 2 / J) / 2 * Z ^ 2 := add_mul _ _ _
      _ ≤ (R - h ^ 2 * A ^ 2 / (2 * D)) * Z ^ 2
          + (2 * (V + E * Z / 2) ^ 2 + 2 * ((J - 1) * V ^ 2 - 2 * d * B * V * Z)) :=
        add_le_add le_rfl (sq ▸ le_add_of_nonneg_left pos)
      _ = (2 * (V + E * Z / 2) ^ 2 + (R - h ^ 2 * A ^ 2 / (2 * D)) * Z ^ 2)
          + 2 * ((J - 1) * V ^ 2 - 2 * d * B * V * Z) := by ac_rfl
      _ ≤ _ := add_le_add main le_rfl

set_option maxHeartbeats 400000 in
theorem core {a b c C p₀ q₀ : ℝ} (hb : 0 < b) (hab : b < a) (hs : a + b < 1) (hn : 0.85 ≤ a)
    {P Q u w v T : ℝ → ℝ} {t₀ h₁ : ℝ} (th : Prop) [Decidable th] (h1 : 0 ≤ h₁)
    (P0 : ∀ t, 0 < P t) (Q0 : ∀ t, 0 < Q t) (w0 : ∀ t, 0 < w t) (wu : ∀ t, w t ≤ u t) (u1 : ∀ t, u t < 1)
    (dP : ∀ t, HasDerivAt P (P t * (1 - u t - b)) t) (dQ : ∀ t, HasDerivAt Q (Q t * (1 - a - w t)) t)
    (bP : ∀ t, P t ≤ C) (bQ : ∀ t, Q t ≤ C) (c0 : 0 < c) (lP : ∀ t, 0 ≤ t → c ≤ P t)
    (p00 : 0 < p₀) (q00 : 0 < q₀) (limP : Tendsto (fun t => exp (-((1 - b) * t)) * P t) atBot (𝓝 p₀))
    (limQ : Tendsto (fun t => exp (-((1 - a) * t)) * Q t) atBot (𝓝 q₀))
    (mv : Measurable v) (bv : ∀ t, -0.12 ≤ v t ∧ v t ≤ 0.15) (lv : ∃ t₁, ∀ t ≤ t₁, v t = 0)
    (cT : Continuous T) (bT1 : ∀ t, |T t| ≤ C * exp ((2 - b) * t)) (bT2 : ∀ t, |T t| ≤ C * exp (-(1 - a) * t))
    (eqn : ∀ t, T t = (1 - a ^ 2) * Q t / Real.Gamma (2 - a) * Rf (a - b) T t
      + (1 - b ^ 2) * P t / Real.Gamma (2 - b) * Rf 0 T t
      + (Q t / Real.Gamma (2 - a) * Ss a (a - b) T t + P t / Real.Gamma (2 - b) * Ss b 0 T t))
    (D0 : ∀ᵐ t, 0 < 1 - Q t * Kj a (u t - w t + v t) - P t * Kj b (v t - (a - b)))
    (sign : ∀ᵐ t, let A := (1 - a ^ 2) * Q t / Real.Gamma (2 - a); let B := (1 - b ^ 2) * P t / Real.Gamma (2 - b)
      let k := u t - w t; let h := if t < t₀ then 0 else h₁; let E := (2 - h) * A + 2 * B - v t
      let D := 1 - Q t * Kj a (k + v t) - P t * Kj b (v t - (a - b))
      h ^ 2 * A ^ 2 / D < 2 * ((a - b) * B + (h - 1) * k * A + v t * (A + B) - v t ^ 2 / 2)
        + (if th ∧ t₀ ≤ t then E ^ 2 - (E - 2 * (a - b) * B) ^ 2 / (1 - a + (1 - u t) + v t) else 0))
    (J0 : ∀ t, t₀ ≤ t → th → 0 < 1 - a + (1 - u t) + v t) : ∀ t, T t = 0 := by
  have a1 : a < 1 := by linarith
  have b1 : b < 1 := by linarith
  have a0 : 0 < a := by linarith
  set d := a - b with hd
  have d0 : 0 < d := by linarith
  have d1 : d < 1 := by linarith
  have Ga : 0 < Real.Gamma (2 - a) := Real.Gamma_pos_of_pos (by linarith)
  have Gb : 0 < Real.Gamma (2 - b) := Real.Gamma_pos_of_pos (by linarith)
  set Ga' := Real.Gamma (2 - a)
  set Gb' := Real.Gamma (2 - b)
  have a2 : 0 < 1 - a ^ 2 := by nlinarith
  have b2 : 0 < 1 - b ^ 2 := by nlinarith
  have C0 : 0 ≤ C := (P0 0).le.trans (bP 0)
  -- bounds on T
  have bTr : ∀ ρ, -(1 - a) ≤ ρ → ρ ≤ 2 - b → ∀ t, |T t| ≤ C * exp (ρ * t) := by
    intro ρ r1 r2 t
    rcases le_total t 0 with ht | ht
    · exact (bT1 t).trans (mul_le_mul_of_nonneg_left (exp_le_exp.2 (mul_le_mul_of_nonpos_right r2 ht)) C0)
    · exact (bT2 t).trans (mul_le_mul_of_nonneg_left (exp_le_exp.2 (mul_le_mul_of_nonneg_right r1 ht)) C0)
  have T0 := bTr 0 (by linarith) (by linarith)
  set ρ := (1 + d) / 2 with hρ
  have Tρ := bTr ρ (by rw [hρ]; linarith) (by rw [hρ]; linarith)
  have Tn := bTr (-(1 - a)) le_rfl (by linarith)
  set X := Rf 0 T with hX
  set Z := Rf d T with hZ
  have dX : ∀ t, HasDerivAt X (-T t) t := fun t =>
    (R_deriv cT Tn (i := 0) (by linarith) t).congr_deriv (by ring)
  have dZ : ∀ t, HasDerivAt Z (d * Z t - T t) t := fun t => R_deriv cT T0 d0 t
  have cX : Continuous X := continuous_iff_continuousAt.2 fun t => (dX t).continuousAt
  have cZ : Continuous Z := continuous_iff_continuousAt.2 fun t => (dZ t).continuousAt
  -- weights
  have cP : Continuous P := continuous_iff_continuousAt.2 fun t => (dP t).continuousAt
  have cQ : Continuous Q := continuous_iff_continuousAt.2 fun t => (dQ t).continuousAt
  have mu : Measurable u := by
    have e : u = fun t => 1 - b - deriv P t / P t := by
      funext t; rw [(dP t).deriv, mul_div_cancel_left₀ _ (P0 t).ne']; ring
    rw [e]; exact ((measurable_deriv P).div cP.measurable).const_sub _
  have mw : Measurable w := by
    have e : w = fun t => 1 - a - deriv Q t / Q t := by
      funext t; rw [(dQ t).deriv, mul_div_cancel_left₀ _ (Q0 t).ne']; ring
    rw [e]; exact ((measurable_deriv Q).div cQ.measurable).const_sub _
  set q : ℝ → ℝ := fun t => Q t / P t with hq
  have cq : Continuous q := cQ.div cP fun t => (P0 t).ne'
  have q0' : ∀ t, 0 < q t := fun t => div_pos (Q0 t) (P0 t)
  have dq : ∀ t, HasDerivAt q (q t * (u t - w t - d)) t := fun t => by
    refine ((dQ t).div (dP t) (P0 t).ne').congr_deriv ?_
    have := (P0 t).ne'
    simp only [hq, hd]; field_simp; ring
  obtain ⟨t₁, ht₁⟩ := lv
  have vi : ∀ p r : ℝ, IntervalIntegrable v volume p r := fun p r => by
    refine (intervalIntegrable_const (c := (1:ℝ))).mono_fun' mv.aestronglyMeasurable (.of_forall fun t => ?_)
    show ‖v t‖ ≤ 1
    rw [Real.norm_eq_abs, abs_le]; constructor <;> linarith [(bv t).1, (bv t).2]
  set W : ℝ → ℝ := fun t => ∫ s in t₁..t, v s with hW
  have lW : LipschitzWith 1 W := by
    refine LipschitzWith.of_dist_le_mul fun x y => ?_
    rw [NNReal.coe_one, one_mul, Real.dist_eq, Real.dist_eq, hW]
    simp only
    rw [intervalIntegral.integral_interval_sub_left (vi _ _) (vi _ _), ← Real.norm_eq_abs]
    refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := 1) fun t _ => ?_).trans_eq (one_mul _)
    rw [Real.norm_eq_abs, abs_le]; constructor <;> linarith [(bv t).1, (bv t).2]
  have dW : ∀ᵐ t, HasDerivAt W (v t) t := by
    have h : ∀ m : ℕ, ∀ᵐ t, t ∈ uIcc (-(m:ℝ)) m → HasDerivAt W (v t) t := fun m => by
      filter_upwards [(vi (-(m:ℝ)) m).ae_hasDerivAt_integral] with t ht hm
      have h := (ht hm 0 (by
        rw [uIcc_of_le (neg_le_self m.cast_nonneg)]; exact ⟨neg_nonpos.2 m.cast_nonneg, m.cast_nonneg⟩)).const_add (W 0)
      have e : (fun x => W 0 + ∫ s in (0:ℝ)..x, v s) = W := funext fun x =>
        intervalIntegral.integral_add_adjacent_intervals (vi _ _) (vi _ _)
      rwa [e] at h
    filter_upwards [ae_all_iff.2 h] with t ht
    obtain ⟨m, hm⟩ := exists_nat_ge |t|
    exact ht m (by rw [uIcc_of_le (neg_le_self m.cast_nonneg)]; exact abs_le.1 hm)
  set β : ℝ → ℝ := fun t => exp (W t - d * t) with hβ
  have β0 : ∀ t, 0 < β t := fun t => exp_pos _
  have cW : Continuous W := lW.continuous
  have cβ : Continuous β := by rw [hβ]; fun_prop
  have dβ : ∀ᵐ t, HasDerivAt β (β t * (v t - d)) t := dW.mono fun t h =>
    (h.sub (((hasDerivAt_id t).const_mul d).congr_deriv (mul_one d))).exp
  have acβ : ∀ l r, AbsolutelyContinuousOnInterval β l r := fun l r => by
    have h2 : LocallyLipschitz fun t : ℝ => d * t := (contDiff_const.mul contDiff_id (𝕜 := ℝ) (n := 1)).locallyLipschitz
    have h3 : LocallyLipschitz fun t : ℝ => W t - d * t := lW.locallyLipschitz.sub h2
    exact ac_of_lip ((Real.contDiff_exp (n := 1)).locallyLipschitz.comp h3) l r
  have acq : ∀ l r, AbsolutelyContinuousOnInterval q l r := ac_of_logd cq dq fun t => by
    rw [abs_le]; constructor <;> linarith [w0 t, wu t, u1 t]
  -- the list weights
  set kb : ℝ := 1 / (1 - b ^ 2) with hkb
  set ka : ℝ := Gb' / ((1 - b ^ 2) * Ga') with hka
  have kb0 : 0 < kb := by positivity
  have ka0 : 0 < ka := by positivity
  set Na : ℝ → ℝ := fun t => ka * (β t * q t) with hNa
  set Nb : ℝ → ℝ := fun t => kb * β t with hNb
  set M : ℝ → ℝ := fun t => β t * Gb' / ((1 - b ^ 2) * P t) with hM
  set A : ℝ → ℝ := fun t => (1 - a ^ 2) * Q t / Ga' with hA
  set B : ℝ → ℝ := fun t => (1 - b ^ 2) * P t / Gb' with hB
  have M0 : ∀ t, 0 < M t := fun t => by
    have := P0 t; have := β0 t; simp only [hM]; positivity
  have eNa : ∀ t, M t * (Q t / Ga') = Na t := fun t => by
    have := (P0 t).ne'; simp only [hM, hNa, hq, hka]; field_simp
  have eNb : ∀ t, M t * (P t / Gb') = Nb t := fun t => by
    have := (P0 t).ne'; simp only [hM, hNb, hkb]; field_simp
  have eMA : ∀ t, M t * A t = (1 - a ^ 2) * Na t := fun t => by
    rw [← eNa]; simp only [hA]; ring
  have eMB : ∀ t, M t * B t = β t := fun t => by
    have := (P0 t).ne'; simp only [hM, hB]; field_simp
  have cNa : Continuous Na := continuous_const.mul (cβ.mul cq)
  have cNb : Continuous Nb := continuous_const.mul cβ
  have cM : Continuous M := (cβ.mul continuous_const).div (continuous_const.mul cP) fun t =>
    (mul_pos b2 (P0 t)).ne'
  have cA : Continuous A := (continuous_const.mul cQ).div_const _
  have cB : Continuous B := (continuous_const.mul cP).div_const _
  have acNa : ∀ l r, AbsolutelyContinuousOnInterval Na l r := fun l r => ((acβ l r).mul (acq l r)).const_mul ka
  have acNb : ∀ l r, AbsolutelyContinuousOnInterval Nb l r := fun l r => (acβ l r).const_mul kb
  set xa : ℝ → ℝ := fun t => u t - w t + v t with hxa
  set xb : ℝ → ℝ := fun t => v t - d with hxb
  have mxa : Measurable xa := (mu.sub mw).add mv
  have mxb : Measurable xb := mv.sub_const _
  have bxa : ∀ t, -2 < xa t ∧ xa t < 2 := fun t => by
    simp only [hxa]; constructor <;> linarith [w0 t, wu t, u1 t, (bv t).1, (bv t).2]
  have bxb : ∀ t, -2 < xb t ∧ xb t < 2 := fun t => by
    simp only [hxb]; constructor <;> linarith [(bv t).1, (bv t).2]
  have dNa : ∀ᵐ t, HasDerivAt Na (Na t * (xa t - 2 * d)) t := dβ.mono fun t h =>
    ((h.mul (dq t)).const_mul ka).congr_deriv (by simp only [hNa, hxa]; ring)
  have dNb : ∀ᵐ t, HasDerivAt Nb (Nb t * (xb t - 2 * 0)) t := dβ.mono fun t h =>
    (h.const_mul kb).congr_deriv (by simp only [hNb, hxb]; ring)
  have LA := fun l r => list_id (l := l) (r := r) (j := a) (τ := d) a0 a1 cT T0 d0.le (by norm_num) (by linarith) cNa (acNa l r)
    mxa bxa dNa
  have LB := fun l r => list_id (l := l) (r := r) (j := b) (τ := 0) hb b1 cT T0 le_rfl (by norm_num) (by norm_num) cNb (acNb l r)
    mxb bxb dNb
  have cSa : Continuous (Ss a d T) := (LA 0 0).2.1
  have cSb : Continuous (Ss b 0 T) := (LB 0 0).2.1
  set S : ℝ → ℝ := fun t => Q t / Ga' * Ss a d T t + P t / Gb' * Ss b 0 T t with hS
  set MS : ℝ → ℝ := fun t => Na t * Sq a d xa T t + Nb t * Sq b 0 xb T t with hMS
  set GM : ℝ → ℝ := fun t => Na t * Gq a d T t + Nb t * Gq b 0 T t with hGM
  have eMS : ∀ t, M t * S t = Na t * Ss a d T t + Nb t * Ss b 0 T t := fun t => by
    rw [← eNa, ← eNb]; simp only [hS]; ring
  have cS : Continuous S := ((cQ.div_const _).mul cSa).add ((cP.div_const _).mul cSb)
  have iMS : ∀ l r, IntervalIntegrable MS volume l r := fun l r => (LA l r).1.add (LB l r).1
  have filt : ∀ l r, ∫ t in l..r, M t * (T t * S t) = (∫ t in l..r, MS t) + (GM r - GM l) / 2 := by
    intro l r
    have e : (fun t => M t * (T t * S t))
        = fun t => Na t * (T t * Ss a d T t) + Nb t * (T t * Ss b 0 T t) := by
      funext t
      rw [mul_left_comm, eMS]; ring
    have ha : IntervalIntegrable (fun t => Na t * (T t * Ss a d T t)) volume l r :=
      (cNa.mul (cT.mul cSa)).intervalIntegrable l r
    have hb' : IntervalIntegrable (fun t => Nb t * (T t * Ss b 0 T t)) volume l r :=
      (cNb.mul (cT.mul cSb)).intervalIntegrable l r
    have hm : ∫ t in l..r, MS t = (∫ t in l..r, Na t * Sq a d xa T t) + ∫ t in l..r, Nb t * Sq b 0 xb T t :=
      intervalIntegral.integral_add (LA l r).1 (LB l r).1
    rw [e, intervalIntegral.integral_add ha hb', (LA l r).2.2, (LB l r).2.2, hm]
    simp only [hGM]; ring
  -- the quantity Φ
  set D1 : ℝ → ℝ := fun t => ((1 - a ^ 2) * Na t - β t) * Z t ^ 2 + 2 * β t * X t * Z t with hD1
  set D2 : ℝ → ℝ := fun t => (1 - a ^ 2) * Na t * Z t ^ 2 with hD2
  set D3 : ℝ → ℝ := fun t => 2 * (β t * B t * (X t - Z t) ^ 2) with hD3
  set Φ : ℝ → ℝ → ℝ → ℝ := fun h θ t => M t * (2 * (T t - v t * Z t / 2) ^ 2 - 4 * (T t - v t * Z t / 2) * S t
      - 2 * h * A t * (T t - v t * Z t / 2) * Z t
      + (d * B t + (h - 1) * (u t - w t) * A t + v t * (A t + B t) - v t ^ 2 / 2) * Z t ^ 2
      + 2 * θ * (B t ^ 2 * ((1 - a - u t + v t) * (X t - Z t) ^ 2 - 2 * d * (X t - Z t) * Z t))) + 2 * MS t with hΦ
  have seg : ∀ h θ p r : ℝ, IntervalIntegrable (Φ h θ) volume p r ∧
      ∫ t in p..r, Φ h θ t = (h * D2 r + θ * D3 r - D1 r - GM r) - (h * D2 p + θ * D3 p - D1 p - GM p) := by
    intro h θ p r
    have acZ := ac_of_C1 dZ ((continuous_const.mul cZ).sub cT) p r
    have acX := ac_of_C1 dX cT.neg p r
    have acB : AbsolutelyContinuousOnInterval B p r := by
      have h := ac_of_logd cP dP (fun t => by rw [abs_le]; constructor <;> linarith [w0 t, wu t, u1 t]) p r
      have e : B = fun t => ((1 - b ^ 2) / Gb') * P t := by funext t; simp only [hB]; ring
      rw [e]; exact h.const_mul _
    have acNaa := (acNa p r).const_mul (1 - a ^ 2)
    have acD1 : AbsolutelyContinuousOnInterval D1 p r := by
      have h1 := (acNaa.sub (acβ p r)).mul (acZ.mul acZ)
      have h2 := (((acβ p r).const_mul 2).mul acX).mul acZ
      have e : D1 = fun t => ((1 - a ^ 2) * Na t - β t) * (Z t * Z t) + 2 * β t * X t * Z t := by
        funext t; simp only [hD1]; ring
      rw [e]; exact h1.add h2
    have acD2 : AbsolutelyContinuousOnInterval D2 p r := by
      have e : D2 = fun t => (1 - a ^ 2) * Na t * (Z t * Z t) := by funext t; simp only [hD2]; ring
      rw [e]; exact acNaa.mul (acZ.mul acZ)
    have acD3 : AbsolutelyContinuousOnInterval D3 p r := by
      have e : D3 = fun t => 2 * (β t * B t * ((X t - Z t) * (X t - Z t))) := by funext t; simp only [hD3]; ring
      rw [e]; exact (((acβ p r).mul acB).mul ((acX.sub acZ).mul (acX.sub acZ))).const_mul 2
    set F : ℝ → ℝ := fun t => h * D2 t + θ * D3 t - D1 t with hF
    have acF : AbsolutelyContinuousOnInterval F p r := ((acD2.const_mul h).add (acD3.const_mul θ)).sub acD1
    have dF : ∀ᵐ t, HasDerivAt F (Φ h θ t + 2 * (M t * (T t * S t) - MS t)) t := by
      filter_upwards [dβ, dNa] with t hβt hNt
      have hz := dZ t
      have hx := dX t
      have hBt : HasDerivAt B (B t * (1 - u t - b)) t :=
        (((dP t).const_mul (1 - b ^ 2)).div_const Gb').congr_deriv (by simp only [hB]; ring)
      have d1 := (((hNt.const_mul (1 - a ^ 2)).sub hβt).mul (hz.pow 2)).add (((hβt.const_mul 2).mul hx).mul hz)
      have d2 := (hNt.const_mul (1 - a ^ 2)).mul (hz.pow 2)
      have d3 := ((hβt.mul hBt).mul ((hx.sub hz).pow 2)).const_mul 2
      refine (((d2.const_mul h).add (d3.const_mul θ)).sub d1).congr_deriv ?_
      have eq' : S t = T t - A t * Z t - B t * X t := by
        have h := eqn t; simp only [hS, hA, hB]; linear_combination -h
      have e1 : Na t = M t * A t / (1 - a ^ 2) := by rw [eMA, mul_div_cancel_left₀ _ a2.ne']
      have e2 : β t = M t * B t := (eMB t).symm
      simp only [hΦ, Pi.sub_apply, Pi.pow_apply, Pi.mul_apply, hxa]
      rw [eq', e1, e2, hd]
      have := a2.ne'
      field_simp
      ring
    have cTS : Continuous fun t => M t * (T t * S t) := cM.mul (cT.mul cS)
    have iF : IntervalIntegrable (fun t => Φ h θ t + 2 * (M t * (T t * S t) - MS t)) volume p r := by
      have h := acF.intervalIntegrable_deriv
      refine h.congr_ae (ae_restrict_of_ae (dF.mono fun t ht => ht.deriv))
    have i2 : IntervalIntegrable (fun t => 2 * (M t * (T t * S t) - MS t)) volume p r :=
      ((cTS.intervalIntegrable p r).sub (iMS p r)).const_mul 2
    have iΦ : IntervalIntegrable (Φ h θ) volume p r := by
      have h' := iF.sub i2
      simpa using h'
    refine ⟨iΦ, ?_⟩
    have h1 := ftc_ae acF dF
    rw [intervalIntegral.integral_add iΦ i2, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_sub (cTS.intervalIntegrable p r) (iMS p r), filt] at h1
    simp only [hF] at h1
    linear_combination h1
  have Kpos : ∀ j x : ℝ, 0 < j → j < 1 → -2 < x → x < 2 → 0 < Kj j x := fun j x j0 j1 x0 x1 => by
    refine div_pos (add_pos_of_pos_of_nonneg (div_pos j0 (by linarith)) (tsum_nonneg fun i => ?_))
      (Real.Gamma_pos_of_pos (by linarith))
    exact div_nonneg (hc_nonneg j0 j1 _) (by linarith [i.cast_nonneg (α := ℝ)])
  set θ₁ : ℝ := if th then 1 else 0 with hθ₁
  have θ0 : 0 ≤ θ₁ := by rw [hθ₁]; split_ifs <;> norm_num
  set Φ' : ℝ → ℝ := fun t => if t < t₀ then Φ 0 0 t else Φ h₁ θ₁ t with hΦ'
  have pos : ∀ᵐ t, 0 ≤ Φ' t ∧ (Z t ≠ 0 → 0 < Φ' t) := by
    filter_upwards [D0, sign] with t hD hsg
    set h : ℝ := if t < t₀ then 0 else h₁ with hh
    set θ : ℝ := if th ∧ t₀ ≤ t then 1 else 0 with hθ
    have eΦ : Φ' t = Φ h θ t := by
      by_cases c : t < t₀
      · have c' : ¬ (th ∧ t₀ ≤ t) := fun x => absurd x.2 (not_le.2 c)
        simp only [hΦ', hh, hθ, if_pos c, if_neg c']
      · have e : θ = θ₁ := by
          rw [hθ, hθ₁]; exact if_congr (and_iff_left (not_lt.1 c)) rfl rfl
        simp only [hΦ', hh, if_neg c, e]
    have hsg' : h ^ 2 * A t ^ 2 / (1 - Q t * Kj a (xa t) - P t * Kj b (xb t))
        < 2 * (d * B t + (h - 1) * (u t - w t) * A t + v t * (A t + B t) - v t ^ 2 / 2)
          + θ * (((2 - h) * A t + 2 * B t - v t) ^ 2
            - ((2 - h) * A t + 2 * B t - v t - 2 * d * B t) ^ 2 / (1 - a + (1 - u t) + v t)) := by
      have e : ∀ E : ℝ, (if th ∧ t₀ ≤ t then E else 0) = θ * E := fun E => by
        rw [hθ, ite_mul, one_mul, zero_mul]
      rw [← e]; exact hsg
    have Θ0 : 0 < Q t * Kj a (xa t) + P t * Kj b (xb t) :=
      add_pos (mul_pos (Q0 t) (Kpos _ _ a0 a1 (bxa t).1 (bxa t).2))
        (mul_pos (P0 t) (Kpos _ _ hb b1 (bxb t).1 (bxb t).2))
    have cs : ∀ l, 2 * l * S t ≤ MS t / M t + l ^ 2 * (1 - (1 - Q t * Kj a (xa t) - P t * Kj b (xb t))) := by
      intro l
      have h1 := list_cs (x := xa) (j := a) (τ := d) a0 a1 cT T0 d0.le (by norm_num) t (bxa t).1 (bxa t).2 l
      have h2 := list_cs (x := xb) (j := b) (τ := 0) hb b1 cT T0 le_rfl (by norm_num) t (bxb t).1 (bxb t).2 l
      have e : MS t / M t = Q t / Ga' * Sq a d xa T t + P t / Gb' * Sq b 0 xb T t := by
        rw [div_eq_iff (M0 t).ne']; simp only [hMS]; rw [← eNa, ← eNb]; ring
      have h3 := mul_le_mul_of_nonneg_left h1 (div_pos (Q0 t) Ga).le
      have h4 := mul_le_mul_of_nonneg_left h2 (div_pos (P0 t) Gb).le
      have e3 : Q t / Ga' * (Sq a d xa T t + l ^ 2 * (Kj a (xa t) * Real.Gamma (2 - a)))
          = Q t / Ga' * Sq a d xa T t + l ^ 2 * (Q t * Kj a (xa t)) := by
        change Q t / Ga' * (Sq a d xa T t + l ^ 2 * (Kj a (xa t) * Ga')) = _
        have := Ga.ne'; field_simp
      have e4 : P t / Gb' * (Sq b 0 xb T t + l ^ 2 * (Kj b (xb t) * Real.Gamma (2 - b)))
          = P t / Gb' * Sq b 0 xb T t + l ^ 2 * (P t * Kj b (xb t)) := by
        change P t / Gb' * (Sq b 0 xb T t + l ^ 2 * (Kj b (xb t) * Gb')) = _
        have := Gb.ne'; field_simp
      rw [e3] at h3; rw [e4] at h4
      rw [e]; simp only [hS]; linear_combination h3 + h4
    obtain ⟨k, k0, hk⟩ := alg_point (T := T t) (Z := Z t) (X := X t) (k := u t - w t) (n := 1 - a) (u := u t)
      (θ := θ) (Sq := MS t / M t) (S := S t) (h := h) (v := v t) (d := d) (A := A t) (B := B t)
      hD (by linarith) cs (by simp only [hA, hB, hS]; exact eqn t)
      (by rw [hθ]; split_ifs <;> simp)
      (fun e => by
        by_cases c : th ∧ t₀ ≤ t
        · exact J0 t c.2 c.1
        · rw [hθ, if_neg c] at e; exact absurd e (by norm_num)) hsg'
    have key : M t * (k * Z t ^ 2) ≤ Φ h θ t := by
      refine (mul_le_mul_of_nonneg_left hk (M0 t).le).trans (le_of_eq ?_)
      have := (M0 t).ne'
      simp only [hΦ]; field_simp; ring
    rw [eΦ]
    refine ⟨le_trans (mul_nonneg (M0 t).le (mul_nonneg k0.le (sq_nonneg _))) key, fun z => lt_of_lt_of_le ?_ key⟩
    exact mul_pos (M0 t) (mul_pos k0 (by positivity))
  have iΦ' : ∀ l r, l ≤ t₀ → t₀ ≤ r → IntervalIntegrable Φ' volume l r ∧
      ∫ t in l..r, Φ' t ≤ (h₁ * D2 r + θ₁ * D3 r - D1 r - GM r) + (D1 l + GM l) := by
    intro l r hl hr
    have e0 : ∀ᵐ t, t ∈ uIoc l t₀ → Φ 0 0 t = Φ' t := by
      filter_upwards [Measure.ae_ne volume t₀] with t ne ht
      rw [uIoc_of_le hl] at ht
      simp only [hΦ', if_pos (lt_of_le_of_ne ht.2 ne)]
    have e1 : ∀ t ∈ uIoc t₀ r, Φ h₁ θ₁ t = Φ' t := fun t ht => by
      rw [uIoc_of_le hr] at ht
      simp only [hΦ', if_neg (not_lt.2 ht.1.le)]
    have i0 : IntervalIntegrable Φ' volume l t₀ :=
      (seg 0 0 l t₀).1.congr_ae ((ae_restrict_iff' measurableSet_uIoc).2 e0)
    have i1 : IntervalIntegrable Φ' volume t₀ r := (seg h₁ θ₁ t₀ r).1.congr e1
    refine ⟨i0.trans i1, ?_⟩
    rw [← intervalIntegral.integral_add_adjacent_intervals i0 i1,
      ← intervalIntegral.integral_congr_ae e0, ← intervalIntegral.integral_congr_ae (.of_forall e1),
      (seg 0 0 l t₀).2, (seg h₁ θ₁ t₀ r).2]
    have p2 : 0 ≤ h₁ * D2 t₀ := by
      have : 0 ≤ Na t₀ := mul_nonneg ka0.le (mul_nonneg (β0 _).le (q0' _).le)
      exact mul_nonneg h1 (mul_nonneg (mul_nonneg a2.le this) (sq_nonneg _))
    have p3 : 0 ≤ θ₁ * D3 t₀ := by
      have : 0 ≤ B t₀ := div_nonneg (mul_nonneg b2.le (P0 _).le) Gb.le
      exact mul_nonneg θ0 (mul_nonneg zero_le_two (mul_nonneg (mul_nonneg (β0 _).le this) (sq_nonneg _)))
    linarith
  have Zz : ∀ t, Z t = 0 := by
    by_contra hne
    obtain ⟨ts, hts⟩ := not_forall.1 hne
    obtain ⟨ε, ε0, hε⟩ := Metric.eventually_nhds_iff.1 (cZ.continuousAt.eventually_ne hts)
    set p := ts - ε / 2 with hp
    set r := ts + ε / 2 with hr
    have pr : p < r := by rw [hp, hr]; linarith
    set l0 := min p t₀
    set r0 := max r t₀
    have I0 := (iΦ' l0 r0 (min_le_right _ _) (le_max_right _ _)).1
    have nn : ∀ (s : Set ℝ), 0 ≤ᵐ[volume.restrict s] Φ' := fun s => ae_restrict_of_ae (pos.mono fun t h => h.1)
    have Ip : IntervalIntegrable Φ' volume p r := by
      refine I0.mono_set ?_
      rw [uIcc_of_le pr.le, uIcc_of_le ((min_le_left p t₀).trans (pr.le.trans (le_max_left _ _)))]
      exact Icc_subset_Icc (min_le_left _ _) (le_max_left _ _)
    set δ := ∫ t in p..r, Φ' t with hδ
    have δ0 : 0 < δ := by
      refine (intervalIntegral.integral_pos_iff_support_of_nonneg_ae' (nn _) Ip).2 ⟨pr, ?_⟩
      have h : volume (Ioc p r) ≤ volume (Function.support Φ' ∩ Ioc p r) := by
        refine measure_mono_ae ?_
        filter_upwards [pos] with t ht hm
        have z : Z t ≠ 0 := hε (by
          rw [Real.dist_eq, abs_lt]; constructor <;> linarith [hm.1, hm.2])
        exact ⟨(ht.2 z).ne', hm⟩
      refine lt_of_lt_of_le ?_ h
      rw [Real.volume_Ioc]; exact ENNReal.ofReal_pos.2 (by linarith)
    have main : ∀ l ≤ l0, ∀ R ≥ r0, δ ≤ (h₁ * D2 R + θ₁ * D3 R - D1 R - GM R) + (D1 l + GM l) := by
      intro l hl R hR
      have h := iΦ' l R (hl.trans (min_le_right _ _)) ((le_max_right _ _).trans hR)
      exact (intervalIntegral.integral_mono_interval (hl.trans (min_le_left _ _)) pr.le
        ((le_max_left _ _).trans hR) (nn _) h.1).trans h.2
    have βl : ∀ t ≤ t₁, β t = exp (-((a - b) * t)) := fun t ht => by
      have : W t = 0 := by
        rw [hW]; simp only
        rw [intervalIntegral.integral_congr (g := fun _ => (0:ℝ)) fun s hs => ?_]
        · simp
        rw [uIcc_of_ge ht] at hs; exact ht₁ s hs.2
      simp only [hβ, this, zero_sub, hd]
    have bβ : ∀ t, t₁ ≤ t → β t ≤ exp (-(0.15 * t₁)) * exp ((0.15 - (a - b)) * t) := fun t tt => by
      have h : W t ≤ 0.15 * (t - t₁) := by
        have h := intervalIntegral.integral_mono_on tt (vi _ _) intervalIntegrable_const fun s _ => (bv s).2
        rw [intervalIntegral.integral_const, smul_eq_mul, mul_comm] at h
        exact h
      show exp (W t - d * t) ≤ _
      rw [← exp_add, ← hd]; exact exp_le_exp.2 (by linarith)
    have right : Tendsto (fun R => h₁ * D2 R + θ₁ * D3 R - D1 R - GM R) atTop (𝓝 0) :=
      right_lim (t₁ := t₁) (Na := Na) (Nb := Nb) (β := β) (X := X) (Z := Z) (T := T) (P := P) (Q := Q) hb hab hs hn
        P0 Q0 bP bQ C0 c0 lP cT Tn hX (by rw [hZ, hd]) β0 bβ rfl rfl h1 θ0
    obtain ⟨e, e₀, eneg, te, le⟩ : ∃ (e : ℝ → ℝ) (e₀ : ℝ), e₀ ≤ 0 ∧ Tendsto e atBot (𝓝 e₀) ∧
        ∀ᶠ t in atBot, D1 t + GM t ≤ e t :=
      left_lim (t₁ := t₁) (Na := Na) (Nb := Nb) (β := β) (X := X) (Z := Z) (T := T) (P := P) (Q := Q) (C := C) hb hab hs hn
        P0 Q0 p00 q00 limP limQ C0 cT bT1 (by rw [← hd]; exact Tρ) Tn hX (by rw [hZ, hd]) (by rw [← hd]; exact eqn)
        β0 βl rfl rfl
    have h1' : ∀ᶠ l in atBot, δ ≤ e l := by
      filter_upwards [le, eventually_le_atBot l0] with l h2 hl
      have h3 : δ ≤ 0 + (D1 l + GM l) :=
        ge_of_tendsto (right.add_const _) ((eventually_ge_atTop r0).mono fun R hR => main l hl R hR)
      linarith
    exact absurd (ge_of_tendsto te h1') (not_le.2 (lt_of_le_of_lt eneg δ0))
  intro t
  have h := dZ t
  have e : Z = fun _ => 0 := funext Zz
  rw [e] at h
  have := h.unique (hasDerivAt_const t (0:ℝ))
  linarith [this]
end
end Smol1.Sec
