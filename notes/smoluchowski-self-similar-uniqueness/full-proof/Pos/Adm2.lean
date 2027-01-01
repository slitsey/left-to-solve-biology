import Pos.Adm1
/-! Identities for the profile transforms, and the chord estimate. -/
open MeasureTheory Set Filter Topology Real Bio.smoluchowski_self_similar_uniqueness
namespace Smol1
noncomputable section

def Tm (ν : Measure ℝ) (p s : ℝ) : ℝ := ∫ x, x ^ p * exp (-(s * x)) ∂ν
def Ej (ν : Measure ℝ) (p s : ℝ) : ℝ := ∫ x, ed (s * x) * x ^ p ∂ν

lemma ad_mom {a b p : ℝ} {ν : Measure ℝ} (hb : 0 < b) (hab : b < a) (hs : a + b < 1) (P : WP a b ν)
    (h1 : 1 ≤ p) (h3 : p ≤ 3) : HasMom ν p := moments_pos hb hab.le hs P h1 h3

lemma Tm_pos {a b p s : ℝ} {ν : Measure ℝ} (P : WP a b ν) (s0 : 0 ≤ s) (i : HasMom ν p) : 0 < Tm ν p s :=
  ra_int_pos P (exp_int P.pos s0 i) fun _ hx => mul_pos (rpow_pos_of_pos hx _) (exp_pos _)

lemma Tm_deriv {ν : Measure ℝ} (pos : ∀ᵐ x ∂ν, 0 < x) {p s : ℝ} (s0 : 0 < s) (i : HasMom ν p)
    (j : HasMom ν (p + 1)) : HasDerivAt (Tm ν p) (-Tm ν (p + 1) s) s := by
  have h := (hasDerivAt_integral_of_dominated_loc_of_deriv_le (bound := fun x => x ^ (p + 1))
    (F := fun t x => x ^ p * exp (-(t * x))) (F' := fun t x => -(x ^ (p + 1) * exp (-(t * x))))
    (Ioi_mem_nhds s0) (.of_forall fun t => (by fun_prop)) (exp_int pos s0.le i)
    (by fun_prop) (pos.mono fun x hx t (ht : 0 < t) => by
      rw [norm_neg, Real.norm_of_nonneg (by positivity)]
      exact mul_le_of_le_one_right (by positivity) (exp_le_one_iff.2 (neg_nonpos.2 (mul_pos ht hx).le))) j
    (pos.mono fun x hx t _ => by
      refine (((hasDerivAt_id t).mul_const x).neg.exp.const_mul (x ^ p)).congr_deriv ?_
      simp only [id, Pi.neg_apply]
      rw [rpow_add hx, rpow_one]; ring)).2
  exact h.congr_deriv (integral_neg _)

lemma Ej_int {ν : Measure ℝ} (pos : ∀ᵐ x ∂ν, 0 < x) {p s : ℝ} (s0 : 0 < s) (i : HasMom ν (1 + p)) :
    Integrable (fun x => ed (s * x) * x ^ p) ν ∧ Ej ν p s = Tr ν p s - s * Tm ν (1 + p) s := ed_int pos s0 i

lemma Tr_int {ν : Measure ℝ} (pos : ∀ᵐ x ∂ν, 0 < x) {p s : ℝ} (s0 : 0 < s) (i : HasMom ν (1 + p)) :
    Integrable (fun x => k0 (s * x) * x ^ p) ν := ra_tr_int pos s0.le i

lemma Ej_pos {a b p s : ℝ} {ν : Measure ℝ} (P : WP a b ν) (s0 : 0 < s) (i : HasMom ν (1 + p)) : 0 < Ej ν p s :=
  ra_int_pos P (Ej_int P.pos s0 i).1 fun _ hx => mul_pos (ed_pos (mul_pos s0 hx)) (rpow_pos_of_pos hx _)

/-- the product law and the derivative of it -/
lemma ad_prod_le {a b s : ℝ} {ν : Measure ℝ} (hb : 0 < b) (hab : b ≤ a) (hs : a + b < 1) (P : WP a b ν) (s0 : 0 < s) :
    s * Tm ν 2 s = Tm ν (1 + a) s * Tr ν b s + Tm ν (1 + b) s * Tr ν a s := by
  have h := weak_exp P (moments_pos hb hab hs P (by linarith) (by linarith))
    (moments_pos hb hab hs P (by linarith) (by linarith)) s0
  change _ = Tm ν (1 + a) s * Tr ν b s + Tm ν (1 + b) s * Tr ν a s at h
  rw [← h, Tm, ← integral_const_mul]
  refine integral_congr_ae (.of_forall fun x => ?_)
  simp only [rpow_two]; ring

lemma ad_prod'_le {a b s : ℝ} {ν : Measure ℝ} (hb : 0 < b) (hab : b ≤ a) (hs : a + b < 1) (P : WP a b ν) (s0 : 0 < s) :
    s * Tm ν 3 s = Tm ν 2 s + Tm ν (2 + a) s * Tr ν b s + Tm ν (2 + b) s * Tr ν a s
      - 2 * (Tm ν (1 + a) s * Tm ν (1 + b) s) := by
  have m : ∀ p, 1 ≤ p → p ≤ 3 → HasMom ν p := fun p => moments_pos hb hab hs P
  have d : ∀ p, 1 ≤ p → p ≤ 2 → HasDerivAt (Tm ν p) (-Tm ν (p + 1) s) s := fun p h1 h2 =>
    Tm_deriv P.pos s0 (m p h1 (by linarith)) (m _ (by linarith) (by linarith))
  have L := (hasDerivAt_id s).mul (d 2 (by norm_num) le_rfl)
  have R := ((d (1 + a) (by linarith) (by linarith)).mul (tr_deriv P.pos s0 (m (1 + b) (by linarith) (by linarith)))).add
    ((d (1 + b) (by linarith) (by linarith)).mul (tr_deriv P.pos s0 (m (1 + a) (by linarith) (by linarith))))
  have R' := R.congr_of_eventuallyEq (show (fun s => id s * Tm ν 2 s) =ᶠ[𝓝 s] _ from
    Filter.eventuallyEq_of_mem (Ioi_mem_nhds s0) fun r (hr : 0 < r) => ad_prod_le hb hab hs P hr)
  have e := L.unique R'
  change _ = -Tm ν (1 + a + 1) s * Tr ν b s + Tm ν (1 + a) s * Tm ν (1 + b) s +
    (-Tm ν (1 + b + 1) s * Tr ν a s + Tm ν (1 + b) s * Tm ν (1 + a) s) at e
  rw [show 1 + a + 1 = 2 + a by ring, show 1 + b + 1 = 2 + b by ring, show (2:ℝ) + 1 = 3 by norm_num] at e
  simp only [id] at e
  linear_combination -e

/-- log-convexity (Chebyshev) for the moments of the weight `e^{-sx}` -/
lemma ad_cheb {a b p q d s : ℝ} {ν : Measure ℝ} (P : WP a b ν) (s0 : 0 ≤ s) (pq : p ≤ q) (d0 : 0 ≤ d)
    (h1 : HasMom ν (p + d)) (h2 : HasMom ν q) (h3 : HasMom ν p) (h4 : HasMom ν (q + d)) :
    Tm ν (p + d) s * Tm ν q s ≤ Tm ν p s * Tm ν (q + d) s := by
  have := P.sfin
  have h := cheb (ν := ν) P.pos (f := fun x => -(x ^ (q + d) * exp (-(s * x))))
    (w := fun x => x ^ p * exp (-(s * x))) (a := fun x => x ^ (p + d) * exp (-(s * x)))
    (b := fun x => -(x ^ q * exp (-(s * x)))) (u := fun x => x ^ d) (v := fun x => -x ^ (q - p))
    (exp_int P.pos s0 h4).neg (exp_int P.pos s0 h3) (exp_int P.pos s0 h1) (exp_int P.pos s0 h2).neg
    (fun x hx => by
      have e1 : x ^ q = x ^ p * x ^ (q - p) := by rw [← rpow_add hx]; ring_nf
      have e2 : x ^ (q + d) = x ^ p * (x ^ d * x ^ (q - p)) := by
        rw [← rpow_add hx, ← rpow_add hx]; ring_nf
      refine ⟨by positivity, by rw [rpow_add hx]; ring, by rw [e1]; ring, by rw [e2]; ring⟩)
    (fun x y hx hxy => ⟨rpow_le_rpow hx.le hxy d0, neg_le_neg (rpow_le_rpow hx.le hxy (by linarith))⟩)
  rw [integral_neg, integral_neg] at h
  change -Tm ν (q + d) s * Tm ν p s ≤ Tm ν (p + d) s * -Tm ν q s at h
  linarith

/-- slopes increase with the size bias -/
lemma ad_slope {a b p q s : ℝ} {ν : Measure ℝ} (P : WP a b ν) (s0 : 0 < s) (p0 : 0 ≤ p) (pq : p ≤ q)
    (i : HasMom ν (1 + p)) (j : HasMom ν (1 + q)) : Ej ν p s * Tr ν q s ≤ Ej ν q s * Tr ν p s := by
  have := P.sfin
  have h := cheb (ν := ν) P.pos (f := fun x => -(ed (s * x) * x ^ q))
    (w := fun x => k0 (s * x) * x ^ p) (a := fun x => k0 (s * x) * x ^ q)
    (b := fun x => -(ed (s * x) * x ^ p)) (u := fun x => x ^ (q - p)) (v := fun x => -(ed (s * x) / k0 (s * x)))
    (Ej_int P.pos s0 j).1.neg (Tr_int P.pos s0 i) (Tr_int P.pos s0 j) (Ej_int P.pos s0 i).1.neg
    (fun x hx => by
      have k := ad_k0_pos (mul_pos s0 hx)
      have e1 : x ^ q = x ^ p * x ^ (q - p) := by rw [← rpow_add hx]; ring_nf
      refine ⟨by positivity, by rw [e1]; ring, by field_simp, by rw [e1]; field_simp⟩)
    (fun x y hx hxy => by
      refine ⟨rpow_le_rpow hx.le hxy (by linarith), neg_le_neg ?_⟩
      have m := mul_le_mul_of_nonneg_left hxy s0.le
      rw [div_le_div_iff₀ (ad_k0_pos (mul_pos s0 hx)) (ad_k0_pos (mul_pos s0 (hx.trans_le hxy)))]
      exact ad_kap (mul_pos s0 hx) m)
  rw [integral_neg, integral_neg] at h
  change -Ej ν q s * Tr ν p s ≤ Tr ν q s * -Ej ν p s at h
  linarith

/-- a pointwise ceiling for `κ v^{-j}` passes to the transforms -/
lemma ad_ceil_le {a b j s K : ℝ} {ν : Measure ℝ} (hb : 0 < b) (hab : b ≤ a) (hs : a + b < 1) (P : WP a b ν)
    (s0 : 0 < s) (j0 : 0 ≤ j) (j1 : j ≤ 1) (h : ∀ v, 0 < v → ed v ≤ K * v ^ j * k0 v) :
    Tr ν a s * Tr ν b s ≤ K * s ^ j * Tr ν j s := by
  have ij := moments_pos hb hab hs P (p := 1 + j) (by linarith) (by linarith)
  have e := transform_eq P (moments_pos hb hab hs P (p := 1 + a) (by linarith) (by linarith))
    (moments_pos hb hab hs P (p := 1 + b) (by linarith) (by linarith)) s0
  have i1 : Integrable (fun x => ed (s * x)) ν :=
    (Ej_int P.pos s0 (p := 0) (by simpa using P.i1)).1.congr (.of_forall fun x => by simp)
  rw [← e]
  change (∫ x, ed (s * x) ∂ν) ≤ K * s ^ j * ∫ x, k0 (s * x) * x ^ j ∂ν
  rw [← integral_const_mul]
  refine integral_mono_ae i1 ((Tr_int P.pos s0 ij).const_mul _) (P.pos.mono fun x hx => ?_)
  refine (h _ (mul_pos s0 hx)).trans_eq ?_
  rw [mul_rpow s0.le hx.le]; ring

lemma ad_prod {a b s : ℝ} {ν : Measure ℝ} (hb : 0 < b) (hab : b < a) (hs : a + b < 1) (P : WP a b ν) (s0 : 0 < s) :
    s * Tm ν 2 s = Tm ν (1 + a) s * Tr ν b s + Tm ν (1 + b) s * Tr ν a s := ad_prod_le hb hab.le hs P s0

lemma ad_prod' {a b s : ℝ} {ν : Measure ℝ} (hb : 0 < b) (hab : b < a) (hs : a + b < 1) (P : WP a b ν) (s0 : 0 < s) :
    s * Tm ν 3 s = Tm ν 2 s + Tm ν (2 + a) s * Tr ν b s + Tm ν (2 + b) s * Tr ν a s
      - 2 * (Tm ν (1 + a) s * Tm ν (1 + b) s) := ad_prod'_le hb hab.le hs P s0

lemma ad_ceil {a b j s K : ℝ} {ν : Measure ℝ} (hb : 0 < b) (hab : b < a) (hs : a + b < 1) (P : WP a b ν)
    (s0 : 0 < s) (j0 : 0 ≤ j) (j1 : j ≤ 1) (h : ∀ v, 0 < v → ed v ≤ K * v ^ j * k0 v) :
    Tr ν a s * Tr ν b s ≤ K * s ^ j * Tr ν j s := ad_ceil_le hb hab.le hs P s0 j0 j1 h

/-- the chord estimate, for one weight `ρ ≤ j(sx) x^b` -/
lemma ad_chord {a b s L A : ℝ} {ν : Measure ℝ} {ρ : ℝ → ℝ} (hb : 0 < b) (hab : b ≤ a) (hs : a + b < 1)
    (P : WP a b ν) (s0 : 0 < s) (L0 : 0 < L) (hL : ∀ u, 0 < u → Tr ν b u ≤ u ^ a / L) (mρ : Measurable ρ)
    (hρ : ∀ x, 0 < x → 0 ≤ ρ x ∧ ρ x ≤ k0 (s * x) * x ^ b) (iρ : Integrable ρ ν) (hA : ∫ x, ρ x ∂ν = A)
    (A0 : 0 < A) (iρd : Integrable (fun x => ρ x * x ^ (a - b)) ν) :
    (1 - a) * (1 + (a - b)) / ((1 - b) * Gamma (2 - (a - b))) * A * (A * L / ((2 - a) * s)) ^ ((a - b) / (1 - a))
      ≤ ∫ x, ρ x * x ^ (a - b) ∂ν := by
  have := P.sfin
  rcases hab.eq_or_lt with rfl | hab'
  · have n1 : 1 - b ≠ 0 := by linarith
    simp [hA, n1]
  set d := a - b with hd
  set n := 1 - a with hn
  have d0 : 0 < d := by linarith
  have d1 : d < 1 := by linarith
  have n0 : 0 < n := by linarith
  have m1 : 1 - b = n + d := by rw [hn, hd]; ring
  have n2 : 2 - a = 1 + n := by rw [hn]; ring
  rw [m1, n2]
  set T : ℝ := ((1 + n) * (s / L) / A) ^ (1 / n) with hT
  have T0 : 0 < T := by rw [hT]; have := div_pos s0 L0; positivity
  have Tn : T ^ (-n) = A / ((1 + n) * (s / L)) := by
    rw [hT, ← rpow_mul (by have := div_pos s0 L0; positivity), show 1 / n * -n = -1 by field_simp,
      rpow_neg_one, inv_div]
  have Td : T ^ (-d) = (A * L / ((1 + n) * s)) ^ (d / n) := by
    rw [show -d = -n * (d / n) by field_simp, rpow_mul T0.le, Tn]
    congr 1
    field_simp
  set w : ℝ → ℝ := fun x => ρ x / x with hw
  have ew : (fun x => w x * x ^ (1 + d)) =ᵐ[ν] fun x => ρ x * x ^ d :=
    P.pos.mono fun x hx => by
      simp only [hw, rpow_add hx, rpow_one]; field_simp
  have F := frac_pos (ρ := ν) (w := w) (hasK_k1 (p := 1 + d) (by linarith) (by linarith)) continuous_k1
    (fun v _ => k1_nonneg v) P.pos (mρ.div measurable_id) (fun x hx => div_nonneg (hρ x hx).1 hx.le)
    (iρd.congr ew.symm)
  rw [integral_congr_ae ew] at F
  set G : ℝ → ℝ := fun u => ∫ x, k1 (u * x) * w x ∂ν with hG
  have Gint : ∀ u, 0 < u → Integrable (fun x => k1 (u * x) * w x) ν ∧ (∀ᵐ x ∂ν, 0 ≤ k1 (u * x) * w x) := by
    intro u u0
    have nn : ∀ x, 0 < x → 0 ≤ k1 (u * x) * w x := fun x hx =>
      mul_nonneg (k1_nonneg _) (div_nonneg (hρ x hx).1 hx.le)
    refine ⟨int_le P.pos (((continuous_k1.measurable).comp (measurable_const_mul u)).mul (mρ.div measurable_id))
      (iρ.const_mul u) fun x hx => ⟨nn x hx, ?_⟩, P.pos.mono nn⟩
    have h : k1 (u * x) ≤ u * x := by
      have := exp_le_one_iff.2 (neg_nonpos.2 (mul_pos u0 hx).le)
      unfold k1; linarith
    refine (mul_le_mul_of_nonneg_right h (div_nonneg (hρ x hx).1 hx.le)).trans_eq ?_
    change u * x * (ρ x / x) = u * ρ x
    field_simp
  have low : ∀ u, 0 < u → A - s / L * u ^ (-n) ≤ G u / u := by
    intro u u0
    have ik := Tr_int P.pos u0 (p := b) (moments_pos hb hab hs P (by linarith) (by linarith))
    have h : ∫ x, (ρ x - s / u * (k0 (u * x) * x ^ b)) ∂ν ≤ ∫ x, k1 (u * x) * w x / u ∂ν := by
      refine integral_mono_ae (iρ.sub (ik.const_mul _)) ((Gint u u0).1.div_const _) (P.pos.mono fun x hx => ?_)
      have ux := mul_pos u0 hx
      have e : k1 (u * x) * w x / u = ρ x - ρ x * k0 (u * x) / (u * x) := by
        simp only [hw, k1, k0]; field_simp; ring
      have : ρ x * k0 (u * x) / (u * x) ≤ s / u * (k0 (u * x) * x ^ b) := by
        rw [div_le_iff₀ ux]
        have h1 : ρ x ≤ s * x * x ^ b := (hρ x hx).2.trans
          (mul_le_mul_of_nonneg_right (k0_le_self _) (rpow_nonneg hx.le _))
        refine (mul_le_mul_of_nonneg_right h1 (k0_nonneg ux.le)).trans_eq ?_
        field_simp
      simp only
      rw [e]; linarith
    rw [integral_sub iρ (ik.const_mul _), integral_const_mul, integral_div, hA] at h
    refine le_trans ?_ h
    have h2 : s / u * Tr ν b u ≤ s / L * u ^ (-n) := by
      refine (mul_le_mul_of_nonneg_left (hL u u0) (div_pos s0 u0).le).trans_eq ?_
      rw [show -n = a - 1 by rw [hn]; ring, rpow_sub u0, rpow_one]
      field_simp
    change A - s / L * u ^ (-n) ≤ A - s / u * Tr ν b u
    linarith
  set c : ℝ := A * n / (1 + n) with hc
  have cT : c ≤ G T / T := by
    refine le_trans (le_of_eq ?_) (low T T0)
    rw [Tn, hc]; field_simp; ring
  have chordT : ∀ u, 0 < u → u ≤ T → c / T * u ≤ G u / u := by
    intro u u0 uT
    have h : ∫ x, u / T * (k1 (T * x) * w x / T) ∂ν ≤ ∫ x, k1 (u * x) * w x / u ∂ν := by
      refine integral_mono_ae (((Gint T T0).1.div_const _).const_mul _) ((Gint u u0).1.div_const _)
        (P.pos.mono fun x hx => ?_)
      have k := ad_k1 (mul_pos u0 hx) (mul_le_mul_of_nonneg_right uT hx.le)
      have p := mul_le_mul_of_nonneg_left k (mul_nonneg (mul_nonneg u0.le (sq_nonneg x)) (div_nonneg (hρ x hx).1 hx.le))
      have e1 : u * x ^ 2 * (ρ x / x) * (k1 (T * x) / (T * x) ^ 2) = u / T * (k1 (T * x) * w x / T) := by
        simp only [hw]; field_simp
      have e2 : u * x ^ 2 * (ρ x / x) * (k1 (u * x) / (u * x) ^ 2) = k1 (u * x) * w x / u := by
        simp only [hw]; field_simp
      rwa [e1, e2] at p
    rw [integral_const_mul, integral_div, integral_div] at h
    change u / T * (G T / T) ≤ G u / u at h
    refine le_trans (le_of_eq ?_) ((mul_le_mul_of_nonneg_left cT (div_pos u0 T0).le).trans h)
    ring
  have iF : IntegrableOn (fun u => G u * u ^ (-1 - (1 + d))) (Ioi 0) := F.1
  have e1 : ∫ u in Ioc 0 T, c / T * u ^ (-d) = c * T ^ (-d) / (1 - d) := by
    rw [integral_const_mul, ← intervalIntegral.integral_of_le T0.le, integral_rpow (Or.inl (by linarith)),
      zero_rpow (by linarith), sub_zero, show -d + 1 = 1 - d by ring, rpow_sub T0, rpow_one, rpow_neg T0.le]
    field_simp
  have p1 : c * T ^ (-d) / (1 - d) ≤ ∫ u in Ioc 0 T, G u * u ^ (-1 - (1 + d)) := by
    rw [← e1]
    refine setIntegral_mono_on ?_ (iF.mono_set Ioc_subset_Ioi_self) measurableSet_Ioc fun u hu => ?_
    · exact ((intervalIntegrable_iff_integrableOn_Ioc_of_le T0.le).1
        (intervalIntegral.intervalIntegrable_rpow' (by linarith))).const_mul _
    have u0 : 0 < u := hu.1
    have h := mul_le_mul_of_nonneg_right (chordT u u0 hu.2) (rpow_pos_of_pos u0 (-1 - d)).le
    have a1 : c / T * u * u ^ (-1 - d) = c / T * u ^ (-d) := by
      rw [show -d = 1 + (-1 - d) by ring, rpow_add u0, rpow_one]; ring
    have a2 : G u / u * u ^ (-1 - d) = G u * u ^ (-1 - (1 + d)) := by
      rw [show -1 - (1 + d) = (-1 - d) - 1 by ring, rpow_sub u0 (-1 - d), rpow_one]; ring
    rwa [a1, a2] at h
  have i2 : IntegrableOn (fun u : ℝ => A * u ^ (-1 - d)) (Ioi T) :=
    (integrableOn_Ioi_rpow_of_lt (by linarith) T0).const_mul _
  have i3 : IntegrableOn (fun u : ℝ => s / L * u ^ (-1 - (n + d))) (Ioi T) :=
    (integrableOn_Ioi_rpow_of_lt (by linarith) T0).const_mul _
  have p2 : A * T ^ (-d) / d - s / L * T ^ (-(n + d)) / (n + d)
      ≤ ∫ u in Ioi T, G u * u ^ (-1 - (1 + d)) := by
    have e2 : ∫ u in Ioi T, (A * u ^ (-1 - d) - s / L * u ^ (-1 - (n + d)))
        = A * T ^ (-d) / d - s / L * T ^ (-(n + d)) / (n + d) := by
      rw [integral_sub i2 i3, integral_const_mul, integral_const_mul,
        integral_Ioi_rpow_of_lt (by linarith) T0, integral_Ioi_rpow_of_lt (by linarith) T0,
        show -1 - d + 1 = -d by ring, show -1 - (n + d) + 1 = -(n + d) by ring]
      field_simp
    rw [← e2]
    refine setIntegral_mono_on (i2.sub i3) (iF.mono_set (Ioi_subset_Ioi T0.le)) measurableSet_Ioi fun u hu => ?_
    have u0 : 0 < u := T0.trans hu
    have h := mul_le_mul_of_nonneg_right (low u u0) (rpow_pos_of_pos u0 (-1 - d)).le
    have a1 : (A - s / L * u ^ (-n)) * u ^ (-1 - d) = A * u ^ (-1 - d) - s / L * u ^ (-1 - (n + d)) := by
      rw [show -1 - (n + d) = -n + (-1 - d) by ring, rpow_add u0]; ring
    have a2 : G u / u * u ^ (-1 - d) = G u * u ^ (-1 - (1 + d)) := by
      rw [show -1 - (1 + d) = (-1 - d) - 1 by ring, rpow_sub u0 (-1 - d), rpow_one]; ring
    rwa [a1, a2] at h
  have split : ∫ u in Ioi 0, G u * u ^ (-1 - (1 + d)) =
      (∫ u in Ioc 0 T, G u * u ^ (-1 - (1 + d))) + ∫ u in Ioi T, G u * u ^ (-1 - (1 + d)) := by
    rw [← Ioc_union_Ioi_eq_Ioi T0.le, setIntegral_union (Ioc_disjoint_Ioi le_rfl) measurableSet_Ioi
      (iF.mono_set Ioc_subset_Ioi_self) (iF.mono_set (Ioi_subset_Ioi T0.le))]
  have total : A * n * T ^ (-d) / (d * (n + d) * (1 - d)) ≤ C1 (1 + d) * ∫ x, ρ x * x ^ d ∂ν := by
    rw [← F.2]
    change _ ≤ ∫ u in Ioi 0, G u * u ^ (-1 - (1 + d))
    rw [split]
    refine le_trans (le_of_eq ?_) (add_le_add p1 p2)
    have e : s / L * T ^ (-(n + d)) = A / (1 + n) * T ^ (-d) := by
      rw [show -(n + d) = -n + -d by ring, rpow_add T0, Tn]
      field_simp
    have h1 : (1 - d) ≠ 0 := by linarith
    have h2 : n + d ≠ 0 := by linarith
    have h3 : 1 + n ≠ 0 := by linarith
    rw [e, hc]
    field_simp
    ring
  have C : C1 (1 + d) = Gamma (1 - d) / d / (1 + d) := by
    unfold C1 C0
    rw [show 1 + d - 1 = d by ring]
  have G2 : Gamma (2 - d) = (1 - d) * Gamma (1 - d) := by
    rw [show 2 - d = (1 - d) + 1 by ring, Gamma_add_one (by linarith)]
  have g0 : 0 < Gamma (1 - d) := Gamma_pos_of_pos (by linarith)
  rw [← Td, G2]
  rw [C] at total
  have h1 : 0 < 1 - d := by linarith
  have h2 : 0 < n + d := by linarith
  have h3 : 0 < 1 + d := by linarith
  have := mul_le_mul_of_nonneg_left total (show 0 ≤ d * (1 + d) / Gamma (1 - d) by positivity)
  refine le_trans (le_of_eq ?_) (this.trans_eq ?_)
  · field_simp
  · field_simp

end
end Smol1
