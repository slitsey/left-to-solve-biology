import Pos.inf2_Test
/-! The second-moment test for the tangent `T` itself: the series of `M T (A R_d T + B R_0 T + S - T) = 0` are exact
derivatives on the whole line, the rest is one energy inequality. -/
open MeasureTheory Set Filter Topology Real Bio.smoluchowski_self_similar_uniqueness
namespace Smol1
noncomputable section

/-- the past and the series of one list, and its square -/
def Ss (j τ : ℝ) (T : ℝ → ℝ) (t : ℝ) : ℝ := j * Lf (1 - τ) T t + ∑' i : ℕ, hc j (i + 1) * Rf (i + 1 + τ) T t
def Sq (j τ x : ℝ) (T : ℝ → ℝ) (t : ℝ) : ℝ := j * (1 - x / 2) * Lf (1 - τ) T t ^ 2
  + ∑' i : ℕ, hc j (i + 1) * ((i + 1 + x / 2) * Rf (i + 1 + τ) T t ^ 2)

lemma Rf_bd {τ C : ℝ} {T : ℝ → ℝ} (τ0 : 0 ≤ τ) (bT : ∀ u, |T u| ≤ C) (i : ℕ) (t : ℝ) : |Rf (i + 1 + τ) T t| ≤ C / (i + 1) := by
  have i0 : (0:ℝ) < i + 1 := by positivity
  have h := pr_Rbd (ρ := i + 1 + τ) (κ := 0) (C := C) (by linarith) (fun t => by simpa using bT t) t
  rw [sub_zero, zero_mul, exp_zero, mul_one] at h
  exact h.trans (div_le_div_of_nonneg_left ((abs_nonneg _).trans (bT 0)) i0 (by linarith))

lemma ser2 {j τ x C : ℝ} {T : ℝ → ℝ} (j0 : 0 < j) (j1 : j < 1) (τ0 : 0 ≤ τ) (bT : ∀ u, |T u| ≤ C) (x0 : -2 < x) (x1 : x < 2)
    (t : ℝ) : (Summable fun i : ℕ => hc j (i + 1) * Rf (i + 1 + τ) T t) ∧
      Summable fun i : ℕ => hc j (i + 1) * ((i + 1 + x / 2) * Rf (i + 1 + τ) T t ^ 2) := by
  obtain ⟨h0, hs⟩ := pr_hc j0 j1 one_pos
  have b := fun i : ℕ => Rf_bd τ0 bT i t
  refine ⟨.of_norm_bounded (hs.mul_right C) fun i => ?_, Summable.of_nonneg_of_le (fun i => ?_) (fun i => ?_) (hs.mul_right (2 * C ^ 2))⟩
  · rw [norm_mul, norm_of_nonneg (h0 i)]
    exact (mul_le_mul_of_nonneg_left (b i) (h0 i)).trans_eq (by ring)
  · exact mul_nonneg (h0 i) (mul_nonneg (by linarith [i.cast_nonneg (α := ℝ)]) (sq_nonneg _))
  · rw [div_mul_eq_mul_div, mul_div_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (h0 i)
    have i0 : (0:ℝ) < i + 1 := by positivity
    have h := pow_le_pow_left₀ (abs_nonneg _) (b i) 2
    rw [sq_abs] at h
    refine (mul_le_mul (by linarith [i.cast_nonneg (α := ℝ)] : (i:ℝ) + 1 + x / 2 ≤ 2 * (i + 1)) h (sq_nonneg _)
      (by positivity)).trans_eq ?_
    field_simp

/-- Cauchy–Schwarz over one list, in linear form -/
lemma list_cs {j τ x C : ℝ} {T : ℝ → ℝ} (j0 : 0 < j) (j1 : j < 1) (τ0 : 0 ≤ τ) (bT : ∀ u, |T u| ≤ C) (x0 : -2 < x) (x1 : x < 2)
    (t l : ℝ) : 2 * l * Ss j τ T t ≤ Sq j τ x T t + l ^ 2 * (Kj j x * Gamma (2 - j)) := by
  obtain ⟨s1, s2⟩ := ser2 j0 j1 τ0 bT x0 x1 t
  obtain ⟨h0, s3⟩ := pr_hc j0 j1 (show 0 < 1 + x / 2 by linarith)
  have key : ∀ h c y : ℝ, 0 ≤ h → 0 < c → 2 * l * (h * y) ≤ h * (c * y ^ 2) + l ^ 2 * (h / c) := fun h c y hh c0 => by
    have e : h * (c * y ^ 2) + l ^ 2 * (h / c) - 2 * l * (h * y) = h / c * (c * y - l) ^ 2 := by field_simp; ring
    linarith [mul_nonneg (div_nonneg hh c0.le) (sq_nonneg (c * y - l))]
  have tail := (s1.mul_left (2 * l)).tsum_le_tsum (fun i => key (hc j (i + 1)) (i + 1 + x / 2) (Rf (i + 1 + τ) T t) (h0 i)
    (by linarith [i.cast_nonneg (α := ℝ)])) (s2.add ((s3.congr fun i => by rw [← add_assoc]).mul_left (l ^ 2)))
  rw [Summable.tsum_add s2 ((s3.congr fun i => by rw [← add_assoc]).mul_left (l ^ 2)), tsum_mul_left, tsum_mul_left] at tail
  have head := key j (1 - x / 2) (Lf (1 - τ) T t) j0.le (by linarith)
  rw [Kj, div_mul_cancel₀ _ (Gamma_pos_of_pos (by linarith : 0 < 2 - j)).ne', Ss, Sq]
  linarith

lemma Ss_bd {j τ κ C : ℝ} {T : ℝ → ℝ} (j0 : 0 < j) (j1 : j < 1) (h1 : 0 < 1 - τ + κ) (h2 : 0 < 1 + τ - κ)
    (b : ∀ u, |T u| ≤ C * exp (κ * u)) : ∃ K, ∀ t, |Ss j τ T t| ≤ K * exp (κ * t) := by
  obtain ⟨h0, hs⟩ := pr_hc j0 j1 h2
  refine ⟨j * (C / (1 - τ + κ)) + (∑' i : ℕ, hc j (i + 1) / (i + (1 + τ - κ))) * C, fun t => ?_⟩
  rw [add_mul]
  refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [abs_mul, abs_of_pos j0, mul_assoc]; exact mul_le_mul_of_nonneg_left (pr_Lbd h1 b t) j0.le
  · rw [mul_assoc, ← Real.norm_eq_abs]
    refine tsum_of_norm_bounded (hs.hasSum.mul_right (C * exp (κ * t))) fun i => ?_
    rw [norm_mul, norm_of_nonneg (h0 i)]
    refine (mul_le_mul_of_nonneg_left (pr_Rbd (by linarith [i.cast_nonneg (α := ℝ)]) b t) (h0 i)).trans_eq ?_
    rw [show (i:ℝ) + 1 + τ - κ = i + (1 + τ - κ) by ring]; ring

/-- for a weight on the admissible range, `M (T S - Sq)` is an exact derivative -/
lemma list_zero {j τ δ C : ℝ} {M h T : ℝ → ℝ} (j0 : 0 < j) (j1 : j < 1) (τ0 : 0 ≤ τ) (δ0 : 0 < δ) (w : Wgt M h)
    (g : ∀ t, |τ + h t / 2| ≤ 1 - δ) (cT : Continuous T) (bT : ∀ t, |T t| ≤ C) (i1 : Integrable fun t => M t * T t ^ 2) :
    HasInt (fun t => M t * (T t * Ss j τ T t - Sq j τ (h t + 2 * τ) T t)) 0 := by
  obtain ⟨h0, hs⟩ := pr_hc j0 j1 δ0
  obtain ⟨F, P⟩ := list_av δ0 w g
  obtain ⟨iL, dL⟩ := P T cT i1
  have g' := fun t => abs_le.1 (g t)
  have δ1 : δ ≤ 1 := by linarith [(abs_nonneg _).trans (g 0)]
  have bh : ∀ t, |h t| ≤ 2 * (1 + τ) := fun t => abs_le.2 ⟨by linarith [(g' t).1], by linarith [(g' t).2]⟩
  set I := ∫ t, M t * T t ^ 2 with hI
  have R : ∀ i : ℕ, HasInt (fun t => hc j (i + 1) * (M t * (T t * Rf (i + 1 + τ) T t
      - (i + 1 + (h t + 2 * τ) / 2) * Rf (i + 1 + τ) T t ^ 2))) 0 ∧
      ∫ t, ‖hc j (i + 1) * (M t * (T t * Rf (i + 1 + τ) T t - (i + 1 + (h t + 2 * τ) / 2) * Rf (i + 1 + τ) T t ^ 2))‖
        ≤ hc j (i + 1) / (i + δ) * ((1 + 2 / δ) * I) := fun i => by
    obtain ⟨iR, i2, b2⟩ := F i T cT.measurable i1
    have i0 : (0:ℝ) ≤ i := i.cast_nonneg
    have c0 : (0:ℝ) < i + δ := by linarith
    obtain ⟨i3, b3⟩ := pr_pair c0 w.c.measurable w.pos cT.measurable (pr_Rf_meas (i + 1 + τ) cT.measurable) i1 i2
    have dR : ∀ t, HasDerivAt (Rf (i + 1 + τ) T) ((i + 1 + τ) * Rf (i + 1 + τ) T t + -1 * T t) t := fun t =>
      (pr_Rf_deriv cT iR t).congr_deriv (by ring)
    have H := ((bil w bh cT i1 i2 i2 dR dR).mul (-(hc j (i + 1) / 2))).eq (g := fun t => hc j (i + 1) * (M t *
      (T t * Rf (i + 1 + τ) T t - (i + 1 + (h t + 2 * τ) / 2) * Rf (i + 1 + τ) T t ^ 2))) fun t => by ring
    rw [mul_zero] at H
    have i5 : Integrable fun t => ‖M t * T t * Rf (i + 1 + τ) T t‖ + (i + 2) * (M t * Rf (i + 1 + τ) T t ^ 2) :=
      i3.norm.add (i2.const_mul (i + 2))
    refine ⟨H, (integral_mono H.1.norm (i5.const_mul (hc j (i + 1))) fun t => ?_).trans ?_⟩
    · have m0 := (w.pos t).le
      beta_reduce
      rw [norm_mul, norm_of_nonneg (h0 i), mul_sub]
      refine mul_le_mul_of_nonneg_left ((norm_sub_le _ _).trans (add_le_add (le_of_eq (by rw [mul_assoc])) ?_)) (h0 i)
      rw [norm_of_nonneg (mul_nonneg m0 (mul_nonneg (by linarith [(g' t).1]) (sq_nonneg _))), mul_left_comm]
      exact mul_le_mul_of_nonneg_right (by linarith [(g' t).2]) (mul_nonneg m0 (sq_nonneg _))
    · rw [integral_const_mul, integral_add i3.norm (i2.const_mul _), integral_const_mul, div_mul_eq_mul_div, mul_div_assoc]
      refine mul_le_mul_of_nonneg_left ?_ (h0 i)
      have I0 : 0 ≤ I := integral_nonneg fun t => mul_nonneg (w.pos t).le (sq_nonneg _)
      have e : I / (i + δ) ^ 2 * (i + δ) = I / (i + δ) := by field_simp
      have h1 := mul_le_mul_of_nonneg_right b2 c0.le
      have h2 := mul_le_mul_of_nonneg_left b2 (by linarith : (0:ℝ) ≤ i + 2)
      have h3 : ((i:ℝ) + 2) * (I / (i + δ) ^ 2) ≤ 2 / δ * (I / (i + δ)) := by
        have k : (i:ℝ) + 2 ≤ 2 / δ * (i + δ) := by
          rw [div_mul_eq_mul_div, le_div_iff₀ δ0]
          linarith [mul_nonneg (Nat.cast_nonneg i : (0:ℝ) ≤ i) (by linarith : 0 ≤ 2 - δ)]
        rw [← e]
        exact (le_of_eq (mul_comm _ _)).trans ((mul_le_mul_of_nonneg_left k (div_nonneg I0 (sq_nonneg _))).trans_eq (by ring))
      rw [e] at h1
      have h4 : (1 + 2 / δ) * I / (i + δ) = I / (i + δ) + 2 / δ * (I / (i + δ)) := by ring
      rw [h4]; linarith
  obtain ⟨iS, sS⟩ := pr_tsum (fun i => (R i).1.1) _ (hs.mul_right _) fun i => (R i).2
  have zS : ∫ t, ∑' i : ℕ, hc j (i + 1) * (M t * (T t * Rf (i + 1 + τ) T t
      - (i + 1 + (h t + 2 * τ) / 2) * Rf (i + 1 + τ) T t ^ 2)) = 0 :=
    (funext (fun i => (R i).1.2) ▸ sS).unique hasSum_zero
  have tot := ((bil w bh cT i1 iL iL dL dL).mul (j / 2)).add ⟨iS, zS⟩
  rw [mul_zero, zero_add] at tot
  refine tot.eq fun t => ?_
  obtain ⟨s1, s2⟩ := ser2 j0 j1 τ0 bT (by linarith [(g' t).1] : -2 < h t + 2 * τ) (by linarith [(g' t).2]) t
  have e : ∑' i : ℕ, hc j (i + 1) * (M t * (T t * Rf (i + 1 + τ) T t - (i + 1 + (h t + 2 * τ) / 2) * Rf (i + 1 + τ) T t ^ 2))
      = M t * T t * (∑' i : ℕ, hc j (i + 1) * Rf (i + 1 + τ) T t)
        - M t * ∑' i : ℕ, hc j (i + 1) * ((i + 1 + (h t + 2 * τ) / 2) * Rf (i + 1 + τ) T t ^ 2) := by
    rw [← tsum_mul_left, ← tsum_mul_left, ← (s1.mul_left _).tsum_sub (s2.mul_left _)]
    exact tsum_congr fun i => by ring
  rw [e, Ss, Sq]; ring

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

lemma Kj_pos {j x : ℝ} (j0 : 0 < j) (j1 : j < 1) (x0 : -2 < x) (x1 : x < 2) : 0 < Kj j x :=
  div_pos (add_pos_of_pos_of_nonneg (div_pos j0 (by linarith)) (tsum_nonneg fun i => div_nonneg ((pr_hc j0 j1 one_pos).1 i)
    (by linarith [i.cast_nonneg (α := ℝ)]))) (Gamma_pos_of_pos (by linarith))

set_option maxHeartbeats 400000 in
/-- The second-moment energy test. With `X = R_0 T`, `Z = R_d T` and `M = β/B` the function
`h (1-a²) N_a Z² + 2θ β B (X-Z)² - ((1-a²) N_a - β) Z² - 2 β X Z` has derivative `Φ + 2 M T S`, and `Φ > 0` unless `Z = 0`. -/
theorem core {a b C : ℝ} (hb : 0 < b) (hab : b < a) (hs : a + b < 1) (hn : 0.85 ≤ a) {P Q u w v T : ℝ → ℝ} {t₀ h₁ : ℝ}
    (th : Prop) [Decidable th] (h1 : 0 ≤ h₁) (P0 : ∀ t, 0 < P t) (Q0 : ∀ t, 0 < Q t) (P1 : ∀ t, P t ≤ 1) (w0 : ∀ t, 0 < w t)
    (wu : ∀ t, w t ≤ u t) (u1 : ∀ t, u t < 1) (dP : ∀ t, HasDerivAt P (P t * (1 - u t - b)) t)
    (dQ : ∀ t, HasDerivAt Q (Q t * (1 - a - w t)) t) (mv : Measurable v) (bv : ∀ t, -0.12 ≤ v t ∧ v t ≤ 0.15)
    (lv : ∃ t₁, ∀ t ≤ t₁, v t = 0) (cT : Continuous T)
    (bT : ∀ t, |T t| ≤ C * min (exp ((1 - b) * t)) (exp (-((1 - a) * t))))
    (lT : Tendsto (fun t => exp (-((1 - b) * t)) * T t) atBot (𝓝 0))
    (eqn : ∀ t, T t = (1 - a ^ 2) * Q t / Gamma (2 - a) * Rf (a - b) T t + (1 - b ^ 2) * P t / Gamma (2 - b) * Rf 0 T t
      + (Q t / Gamma (2 - a) * Ss a (a - b) T t + P t / Gamma (2 - b) * Ss b 0 T t))
    (D0 : ∀ᵐ t, 0 < 1 - Q t * Kj a (u t - w t + v t) - P t * Kj b (v t - (a - b)))
    (sign : ∀ᵐ t, let A := (1 - a ^ 2) * Q t / Gamma (2 - a); let B := (1 - b ^ 2) * P t / Gamma (2 - b)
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
  have Ga := Gamma_pos_of_pos (show 0 < 2 - a by linarith)
  have Gb := Gamma_pos_of_pos (show 0 < 2 - b by linarith)
  set Ga' := Gamma (2 - a)
  set Gb' := Gamma (2 - b)
  have a2 : 0 < 1 - a ^ 2 := by nlinarith
  have b2 : 0 < 1 - b ^ 2 := by nlinarith
  obtain ⟨C0, TB⟩ := pr_min bT
  have T1 : ∀ t, |T t| ≤ C * exp ((1 - b) * t) := fun t => (bT t).trans (mul_le_mul_of_nonneg_left (min_le_left _ _) C0)
  have Tb := pr_bdd (sub_pos.2 b1).le (sub_pos.2 a1).le bT
  obtain ⟨⟨KX, XB⟩, dX⟩ := pr_R cT bT le_rfl (sub_pos.2 b1) (sub_pos.2 a1)
  obtain ⟨⟨KZ, ZB⟩, dZ⟩ := pr_R (τ := d) cT bT d0.le (by linarith) (sub_pos.2 a1)
  set X := Rf 0 T
  set Z := Rf d T
  have cX : Continuous X := continuous_iff_continuousAt.2 fun t => (dX t).continuousAt
  have cZ : Continuous Z := continuous_iff_continuousAt.2 fun t => (dZ t).continuousAt
  -- the weights
  obtain ⟨t₁, ht₁⟩ := lv
  set t₂ := min t₁ 0
  have wβ := Wgt.int (mv.sub_const d) (C := 2) (fun t => abs_le.2 ⟨by linarith [(bv t).1], by linarith [(bv t).2]⟩) t₂
  set β : ℝ → ℝ := fun t => exp (∫ s in t₂..t, (v s - d)) with hβ
  obtain ⟨Kβ, βB⟩ : ∃ K, PrB β K (-d) (d - 0.15) := by
    obtain ⟨K, hK⟩ := (isCompact_Icc (a := t₂) (b := 0)).exists_bound_of_continuousOn (f := fun t => β t * exp (d * t))
      (wβ.c.mul (by fun_prop)).continuousOn
    have L := (wβ.prB (m := -0.12 - d) (n := d - 0.15) (fun t => by linarith [(bv t).1]) fun t => by linarith [(bv t).2]).2
    refine ⟨max K (β 0), fun t ht => ?_, fun t ht => (L t ht).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (exp_pos _).le)⟩
    have h : |β t * exp (d * t)| ≤ K := by
      rcases le_total t₂ t with c | c
      · exact hK t ⟨c, ht⟩
      · have i : ∫ s in t₂..t, (v s - d) = -(d * (t - t₂)) := by
          rw [intervalIntegral.integral_congr (g := fun _ => -d) fun s hs => ?_, intervalIntegral.integral_const, smul_eq_mul]
          · ring
          · rw [uIcc_of_ge c] at hs
            simp only [ht₁ s (hs.2.trans (min_le_left _ _)), zero_sub]
        have e : β t * exp (d * t) = β t₂ * exp (d * t₂) := by
          simp only [hβ, i, intervalIntegral.integral_same, exp_zero, one_mul]
          rw [← exp_add]; congr 1; ring
        rw [e]; exact hK t₂ ⟨le_rfl, min_le_right _ _⟩
    rw [abs_mul, abs_of_pos (exp_pos (d * t))] at h
    have := mul_le_mul_of_nonneg_right (h.trans (le_max_left K (β 0))) (exp_pos (-d * t)).le
    rwa [mul_assoc, ← exp_add, show d * t + -d * t = 0 by ring, exp_zero, mul_one] at this
  set q : ℝ → ℝ := fun t => Q t / P t with hq
  have wq : Wgt q fun t => u t - w t - d := .of (C := 2)
    (fun t => abs_le.2 ⟨by linarith [wu t], by linarith [w0 t, u1 t]⟩) (fun t => div_pos (Q0 t) (P0 t)) fun t => by
      refine ((dQ t).fun_div (dP t) (P0 t).ne').congr_deriv ?_
      have := (P0 t).ne'
      simp only [hq, hd]; field_simp; ring
  have wP : Wgt P fun t => 1 - u t - b := .of (C := 1)
    (fun t => abs_le.2 ⟨by linarith [u1 t], by linarith [w0 t, wu t]⟩) P0 dP
  set B : ℝ → ℝ := fun t => (1 - b ^ 2) * P t / Gb' with hB
  have B0 : ∀ t, 0 < B t := fun t => div_pos (mul_pos b2 (P0 t)) Gb
  have dB : ∀ t, HasDerivAt B (B t * (1 - u t - b)) t := fun t =>
    (((dP t).const_mul (1 - b ^ 2)).div_const Gb').congr_deriv (by simp only [hB]; ring)
  have wB : Wgt B fun t => 1 - u t - b := .of (C := 1)
    (fun t => abs_le.2 ⟨by linarith [u1 t], by linarith [w0 t, wu t]⟩) B0 dB
  set A : ℝ → ℝ := fun t => (1 - a ^ 2) * Q t / Ga' with hA
  have ka0 : 0 < Gb' / ((1 - b ^ 2) * Ga') := by positivity
  have kb0 : 0 < 1 / (1 - b ^ 2) := by positivity
  set Na : ℝ → ℝ := fun t => Gb' / ((1 - b ^ 2) * Ga') * (β t * q t) with hNa
  set Nb : ℝ → ℝ := fun t => 1 / (1 - b ^ 2) * β t with hNb
  have wa : Wgt Na fun t => v t - d + (u t - w t - d) := (wβ.mul wq).smul ka0
  have wb : Wgt Nb fun t => v t - d := wβ.smul kb0
  have NaB := pr_smul (Gb' / ((1 - b ^ 2) * Ga')) (pr_prod βB (wq.prB (m := -d) (n := d - 1)
    (fun t => by linarith [wu t]) fun t => by linarith [w0 t, u1 t]) le_rfl le_rfl)
  have NbB := pr_smul (1 / (1 - b ^ 2)) βB
  have sq : ∀ {N : ℝ → ℝ} {K m n : ℝ}, Continuous N → PrB N K m n → 0 < m + (1 - b + (1 - b)) → 0 < n + (1 - a + (1 - a)) →
      Integrable fun t => N t * T t ^ 2 := fun {N K m n} cN h m0 n0 =>
    (pr_exp m0 n0 (by fun_prop) (pr_prod h (pr_prod TB TB le_rfl le_rfl) le_rfl le_rfl)).congr
      (.of_forall fun t => by simp only; ring)
  -- the series
  have La := list_zero (j := a) (τ := d) (δ := 0.4) a0 a1 d0.le (by norm_num) wa
    (fun t => abs_le.2 ⟨by linarith [wu t, (bv t).1], by linarith [w0 t, u1 t, (bv t).2]⟩) cT Tb
    (sq wa.c NaB (by linarith) (by linarith))
  have Lb := list_zero (j := b) (τ := 0) (δ := 0.4) hb b1 le_rfl (by norm_num) wb
    (fun t => abs_le.2 ⟨by linarith [(bv t).1], by linarith [(bv t).2]⟩) cT Tb (sq wb.c NbB (by linarith) (by linarith))
  have I := (La.add Lb).mul (-2)
  set S : ℝ → ℝ := fun t => Q t / Ga' * Ss a d T t + P t / Gb' * Ss b 0 T t with hS
  set M : ℝ → ℝ := fun t => β t / B t with hM
  have M0 : ∀ t, 0 < M t := fun t => div_pos (wβ.pos t) (B0 t)
  have eB : ∀ t, M t * B t = β t := fun t => div_mul_cancel₀ _ (B0 t).ne'
  have eNa : ∀ t, M t * (Q t / Ga') = Na t := fun t => by
    have := (P0 t).ne'; simp only [hM, hB, hNa, hq]; field_simp
  have eNb : ∀ t, M t * (P t / Gb') = Nb t := fun t => by
    have := (P0 t).ne'; simp only [hM, hB, hNb]; field_simp
  have eA : ∀ t, M t * A t = (1 - a ^ 2) * Na t := fun t => by rw [← eNa]; simp only [hA]; ring
  have eS : ∀ t, T t - S t = A t * Z t + B t * X t := fun t => by linear_combination eqn t
  -- the boundary quadratic
  set G : ℝ → ℝ → ℝ → ℝ := fun h θ t => h * ((1 - a ^ 2) * Na t * (Z t * Z t))
    + θ * (2 * (β t * B t * ((X t - Z t) * (X t - Z t))))
    - (((1 - a ^ 2) * Na t - β t) * (Z t * Z t) + 2 * β t * X t * Z t) with hG
  have ac : ∀ h θ l r, AbsolutelyContinuousOnInterval (G h θ) l r := fun h θ l r => by
    have z := ac_C1 dZ (by fun_prop) l r
    have x := ac_C1 dX (by fun_prop) l r
    have n := (wa.ac l r).const_mul (1 - a ^ 2)
    have y := wβ.ac l r
    exact (((n.mul (z.mul z)).const_mul h).add ((((y.mul (wB.ac l r)).mul ((x.sub z).mul (x.sub z))).const_mul 2).const_mul θ)).sub
      (((n.sub y).mul (z.mul z)).add (((y.const_mul 2).mul x).mul z))
  have dG : ∀ h θ, ∀ᵐ t, HasDerivAt (G h θ) (M t * (2 * (T t - v t * Z t / 2) ^ 2 - 4 * (T t - v t * Z t / 2) * S t
      - 2 * h * A t * (T t - v t * Z t / 2) * Z t
      + (d * B t + (h - 1) * (u t - w t) * A t + v t * (A t + B t) - v t ^ 2 / 2) * Z t ^ 2
      + 2 * θ * (B t ^ 2 * ((1 - a - u t + v t) * (X t - Z t) ^ 2 - 2 * d * (X t - Z t) * Z t))) + 2 * (M t * (T t * S t))) t := by
    intro h θ
    filter_upwards [wa.d, wβ.d] with t n y
    have n' := n.const_mul (1 - a ^ 2)
    have z := dZ t
    have x := dX t
    have zz := z.fun_mul z
    have xz := x.fun_sub z
    refine ((((n'.fun_mul zz).const_mul h).fun_add ((((y.fun_mul (dB t)).fun_mul (xz.fun_mul xz)).const_mul 2).const_mul θ)).fun_sub
      (((n'.fun_sub y).fun_mul zz).fun_add (((y.const_mul 2).fun_mul x).fun_mul z))).congr_deriv ?_
    have e : S t = T t - A t * Z t - B t * X t := by linear_combination -(eS t)
    have e1 : Na t = M t * A t / (1 - a ^ 2) := by rw [eA, mul_div_cancel_left₀ _ a2.ne']
    rw [e, e1, ← eB t, hd]
    have := a2.ne'
    field_simp
    ring
  set θ₁ : ℝ := if th then 1 else 0 with hθ₁
  have θ0 : 0 ≤ θ₁ := by rw [hθ₁]; split_ifs <;> norm_num
  -- its limits
  have PB : PrB P 1 0 0 := ⟨fun t _ => by rw [abs_of_pos (P0 t)]; simpa using P1 t, fun t _ => by rw [abs_of_pos (P0 t)]; simpa using P1 t⟩
  have lim : ∀ {f g : ℝ → ℝ} {K L m n : ℝ}, PrB f K m (1 - a) → PrB g L n (1 - a) →
      Tendsto (fun t => β t * (f t * g t)) atTop (𝓝 0) ∧ Tendsto (fun t => β t * P t * (f t * g t)) atTop (𝓝 0) ∧
      Tendsto (fun t => Na t * (f t * g t)) atTop (𝓝 0) := fun hf hg => by
    have fg := pr_prod hf hg le_rfl le_rfl
    exact ⟨pr_top (by linarith) (pr_prod βB fg le_rfl le_rfl),
      pr_top (by linarith) (pr_prod (pr_prod βB PB le_rfl le_rfl) fg le_rfl le_rfl),
      pr_top (by linarith) (pr_prod NaB fg le_rfl le_rfl)⟩
  have top : Tendsto (G h₁ θ₁) atTop (𝓝 0) := by
    have zz := lim ZB ZB
    have xz := lim XB ZB
    have h := ((zz.2.2.const_mul (h₁ * (1 - a ^ 2) - (1 - a ^ 2))).add ((((lim XB XB).2.1.sub (xz.2.1.const_mul 2)).add
      zz.2.1).const_mul (θ₁ * 2 * ((1 - b ^ 2) / Gb')))).add (zz.1.sub (xz.1.const_mul 2))
    simp only [mul_zero, add_zero, sub_zero] at h
    exact h.congr fun t => by simp only [hG, hB]; ring
  have bot : Tendsto (fun t => min (G 0 0 t) 0) atBot (𝓝 0) := by
    have t1 : Tendsto (fun t => β t * Z t * (T t / P t)) atBot (𝓝 0) := by
      have l := lT.abs.const_mul (Kβ * KZ / P 0)
      rw [abs_zero, mul_zero] at l
      refine squeeze_zero_norm' ((eventually_le_atBot 0).mono fun t ht => ?_) l
      have h1 := (pr_prod βB ZB (κ := 0) (by linarith) le_rfl).1 t ht
      rw [zero_mul, exp_zero, mul_one] at h1
      have h2 := wP.dn (k := 1 - b) (fun s => by linarith [w0 s, wu s]) (t := 0) (y := -t) (by linarith)
      rw [show (0:ℝ) - -t = t by ring, show (1 - b) * -t = -((1 - b) * t) by ring] at h2
      have h3 : |T t| / P t ≤ |exp (-((1 - b) * t)) * T t| / P 0 := by
        rw [abs_mul, abs_of_pos (exp_pos _), div_le_div_iff₀ (P0 t) (P0 0)]
        exact (mul_le_mul_of_nonneg_left h2 (abs_nonneg _)).trans_eq (by ring)
      rw [norm_mul, norm_div, norm_of_nonneg (P0 t).le]
      exact (mul_le_mul h1 h3 (div_nonneg (abs_nonneg _) (P0 t).le) ((abs_nonneg _).trans h1)).trans_eq (by ring)
    have sb : ∀ {j τ : ℝ}, 0 < j → j < 1 → 0 < 1 - τ + (1 - b) → 0 < 1 + τ - (1 - b) → ∃ K, PrB (Ss j τ T) K (1 - b) (-(1 - b)) :=
      fun j0 j1 h1 h2 => (Ss_bd j0 j1 h1 h2 T1).imp fun K h => pr_of h fun t => by rw [← neg_mul, neg_neg]; exact h t
    obtain ⟨_, Sa⟩ := sb (τ := d) a0 a1 (by linarith) (by linarith)
    obtain ⟨_, Sb⟩ := sb (τ := 0) hb b1 (by linarith) (by linarith)
    have tE := ((t1.const_mul (Gb' / (1 - b ^ 2))).sub (pr_bot (by linarith) (pr_prod NaB (pr_prod ZB Sa le_rfl le_rfl) le_rfl
      le_rfl))).sub (pr_bot (by linarith) (pr_prod NbB (pr_prod ZB Sb le_rfl le_rfl) le_rfl le_rfl))
    simp only [mul_zero, sub_zero] at tE
    replace tE := (tE.congr (f₂ := fun t => Z t * (M t * (T t - S t))) fun t => by
      have e : Z t * (M t * (T t - S t)) = M t * (Z t * T t) - Z t * (M t * (Q t / Ga') * Ss a d T t
        + M t * (P t / Gb') * Ss b 0 T t) := by simp only [hS]; ring
      have := (P0 t).ne'
      have e2 : M t * (Z t * T t) = Gb' / (1 - b ^ 2) * (β t * Z t * (T t / P t)) := by
        simp only [hM, hB]; field_simp
      rw [e, e2, eNa, eNb]; ring).abs
    rw [abs_zero] at tE
    have t2 := (tE.const_mul 2).neg
    rw [mul_zero, neg_zero] at t2
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le t2 tendsto_const_nhds
      (fun t => le_min ?_ (neg_nonpos.2 (mul_nonneg zero_le_two (abs_nonneg _)))) fun t => min_le_right _ _
    have h := le_abs_self (Z t * (M t * (T t - S t)))
    have e : G 0 0 t = (1 - a ^ 2) * Na t * Z t ^ 2 + β t * Z t ^ 2 - 2 * (Z t * (M t * (T t - S t))) := by
      have h5 : M t * (T t - S t) = (1 - a ^ 2) * Na t * Z t + β t * X t := by
        linear_combination (M t) * eS t + Z t * eA t + X t * eB t
      rw [h5]; simp only [hG]; ring
    have := mul_nonneg (mul_nonneg a2.le (wa.pos t).le) (sq_nonneg (Z t))
    have := mul_nonneg (wβ.pos t).le (sq_nonneg (Z t))
    rw [e]; linarith
  have Z0 : Z = 0 := by
    refine energy (F := G 0 0) (F₁ := G h₁ θ₁) (F' := fun t => if t < t₀ then deriv (G 0 0) t else deriv (G h₁ θ₁) t)
      I.1 (by rw [I.2]; norm_num) (Measurable.ite measurableSet_Iio (measurable_deriv _) (measurable_deriv _)).aestronglyMeasurable
      ?_ top bot ?_ cZ
    · filter_upwards [eventually_ge_atTop |t₀|] with R hR φ iφ hφ
      have r1 : -R ≤ t₀ := by linarith [neg_abs_le t₀]
      have r2 : t₀ ≤ R := (le_abs_self _).trans hR
      have i0 := iφ.mono_set (show uIcc (-R) t₀ ⊆ uIcc (-R) R by
        rw [uIcc_of_le r1, uIcc_of_le (r1.trans r2)]; exact Icc_subset_Icc le_rfl r2)
      have i1 := iφ.mono_set (show uIcc t₀ R ⊆ uIcc (-R) R by
        rw [uIcc_of_le r2, uIcc_of_le (r1.trans r2)]; exact Icc_subset_Icc r1 le_rfl)
      rw [← intervalIntegral.integral_add_adjacent_intervals i0 i1]
      have h0 := inc_ac (ac 0 0 _ _) r1 i0 (hφ.mono fun t h ht => h.trans_eq (if_pos ht.2))
      have h2 := inc_ac (ac h₁ θ₁ _ _) r2 i1 (hφ.mono fun t h ht => h.trans_eq (if_neg (not_lt.2 ht.1.le)))
      have p1 := mul_nonneg h1 (mul_nonneg (mul_nonneg a2.le (wa.pos t₀).le) (mul_self_nonneg (Z t₀)))
      have p2 := mul_nonneg θ0 (mul_nonneg zero_le_two (mul_nonneg (mul_pos (wβ.pos t₀) (B0 t₀)).le (mul_self_nonneg (X t₀ - Z t₀))))
      have e : G h₁ θ₁ t₀ = G 0 0 t₀ + h₁ * ((1 - a ^ 2) * Na t₀ * (Z t₀ * Z t₀))
        + θ₁ * (2 * (β t₀ * B t₀ * ((X t₀ - Z t₀) * (X t₀ - Z t₀)))) := by simp only [hG]; ring
      linarith
    filter_upwards [D0, sign, dG 0 0, dG h₁ θ₁] with t hD hsg g0 g1
    set h : ℝ := if t < t₀ then 0 else h₁ with hh
    set θ : ℝ := if th ∧ t₀ ≤ t then 1 else 0 with hθ
    have xa : v t - d + (u t - w t - d) + 2 * d = u t - w t + v t := by ring
    have xb : v t - d + 2 * 0 = v t - d := by ring
    have ra : -2 < u t - w t + v t ∧ u t - w t + v t < 2 := by constructor <;> linarith [w0 t, wu t, u1 t, (bv t).1, (bv t).2]
    have rb : -2 < v t - d ∧ v t - d < 2 := by constructor <;> linarith [(bv t).1, (bv t).2]
    set MS := Na t * Sq a d (u t - w t + v t) T t + Nb t * Sq b 0 (v t - d) T t with hMS
    have cs : ∀ l, 2 * l * S t ≤ MS / M t + l ^ 2 * (1 - (1 - Q t * Kj a (u t - w t + v t) - P t * Kj b (v t - d))) := by
      intro l
      have h3 := mul_le_mul_of_nonneg_left (list_cs (τ := d) a0 a1 d0.le Tb ra.1 ra.2 t l) (div_pos (Q0 t) Ga).le
      have h4 := mul_le_mul_of_nonneg_left (list_cs (τ := 0) hb b1 le_rfl Tb rb.1 rb.2 t l) (div_pos (P0 t) Gb).le
      have e : MS / M t = Q t / Ga' * Sq a d (u t - w t + v t) T t + P t / Gb' * Sq b 0 (v t - d) T t := by
        rw [div_eq_iff (M0 t).ne', hMS, ← eNa, ← eNb]; ring
      have e3 : Q t / Ga' * (l ^ 2 * (Kj a (u t - w t + v t) * Ga')) = l ^ 2 * (Q t * Kj a (u t - w t + v t)) := by field_simp
      have e4 : P t / Gb' * (l ^ 2 * (Kj b (v t - d) * Gb')) = l ^ 2 * (P t * Kj b (v t - d)) := by field_simp
      rw [mul_add, e3] at h3
      rw [mul_add, e4] at h4
      rw [e]; simp only [hS]; linarith
    obtain ⟨k, k0, hk⟩ := alg_point (T := T t) (Z := Z t) (X := X t) (k := u t - w t) (n := 1 - a) (u := u t)
      (θ := θ) (Sq := MS / M t) (S := S t) (h := h) (v := v t) (d := d) (A := A t) (B := B t) hD
      (by linarith [mul_pos (Q0 t) (Kj_pos a0 a1 ra.1 ra.2), mul_pos (P0 t) (Kj_pos hb b1 rb.1 rb.2)]) cs
      (by linear_combination eS t) (by rw [hθ]; split_ifs <;> simp)
      (fun e => by
        by_cases c : th ∧ t₀ ≤ t
        · exact J0 t c.2 c.1
        · rw [hθ, if_neg c] at e; exact absurd e zero_ne_one)
      (by
        have e : ∀ E : ℝ, (if th ∧ t₀ ≤ t then E else 0) = θ * E := fun E => by rw [hθ, ite_mul, one_mul, zero_mul]
        rw [← e]; exact hsg)
    refine ⟨M t * k, mul_pos (M0 t) k0, ?_⟩
    have key := mul_le_mul_of_nonneg_left hk (M0 t).le
    have eM : M t * (MS / M t) = MS := mul_div_cancel₀ _ (M0 t).ne'
    have e5 : M t * (T t * S t) = Na t * (T t * Ss a d T t) + Nb t * (T t * Ss b 0 T t) := by
      rw [← eNa, ← eNb]; simp only [hS]; ring
    rw [xa, xb]
    by_cases c : t < t₀
    · have c' : ¬ (th ∧ t₀ ≤ t) := fun x => absurd x.2 (not_le.2 c)
      rw [if_pos c, g0.deriv]
      rw [hh, hθ, if_pos c, if_neg c'] at key
      linarith
    · have e : θ = θ₁ := if_congr (and_iff_left (not_lt.1 c)) rfl rfl
      rw [if_neg c, g1.deriv]
      rw [e, hh, if_neg c] at key
      linarith
  intro t
  have h := dZ t
  rw [Z0] at h
  have := h.unique (hasDerivAt_const t (0:ℝ))
  simp only [Pi.zero_apply, mul_zero] at this
  linarith
end
end Smol1
