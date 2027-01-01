import Pos.R9j
/-! R9.1 of the paper: the stronger bound at the current scale, displays (1) and (2). -/
open MeasureTheory Set Filter Topology Real Bio.smoluchowski_self_similar_uniqueness
namespace Smol1
noncomputable section

/-- `chi(p) chi(r) ≤ chi(p+r)`, `chi(v) = (1-e^{-v})/v` -/
lemma r9p_chi {p r : ℝ} (p0 : 0 < p) (r0 : 0 < r) : k0 p / p * (k0 r / r) ≤ k0 (p + r) / (p + r) := by
  have key : ∀ x : ℝ, 0 < x → 1 + x / 2 ≤ x / k0 x := by
    intro x x0
    have k := ad_k0_pos x0
    rw [le_div_iff₀ k]
    have h := ad_co_half x0
    have e := ad_co x0
    have hed : ed x ≤ x / 2 * k0 x := e ▸ mul_le_mul_of_nonneg_right h k.le
    have i : ed x = k0 x - x * exp (-x) := by unfold ed k0; ring
    have i2 : x * exp (-x) = x - x * k0 x := by unfold k0; ring
    linarith
  have kp := ad_k0_pos p0
  have kr := ad_k0_pos r0
  have e : k0 (p + r) = k0 p + k0 r - k0 p * k0 r := by
    unfold k0; rw [neg_add, exp_add]; ring
  obtain ⟨α, hα⟩ : ∃ α, α = p / k0 p := ⟨_, rfl⟩
  obtain ⟨β, hβ⟩ : ∃ β, β = r / k0 r := ⟨_, rfl⟩
  have h1 := key p p0
  have h2 := key r r0
  rw [← hα] at h1; rw [← hβ] at h2
  have ep : k0 p = p / α := by rw [hα]; field_simp
  have er : k0 r = r / β := by rw [hβ]; field_simp
  have α0 : 0 < α := by linarith
  have β0 : 0 < β := by linarith
  have main : p * r + p + r ≤ r * α + p * β := by
    have m1 := mul_le_mul_of_nonneg_left h1 r0.le
    have m2 := mul_le_mul_of_nonneg_left h2 p0.le
    linarith
  rw [e, ep, er]
  have lhs : p / α / p * (r / β / r) = 1 / (α * β) := by field_simp
  have rhs : (p / α + r / β - p / α * (r / β)) / (p + r) = (p * β + r * α - p * r) / (α * β * (p + r)) := by
    field_simp
  rw [lhs, rhs, div_le_div_iff₀ (mul_pos α0 β0) (mul_pos (mul_pos α0 β0) (add_pos p0 r0))]
  have := mul_le_mul_of_nonneg_left (show p + r ≤ p * β + r * α - p * r by linarith) (mul_pos α0 β0).le
  linarith

set_option maxHeartbeats 400000 in
/-- shifted chord estimate (2), for one weight `ρ ≤ j(sx) x^b` -/
lemma r9p_chord {a b s L A : ℝ} {ν : Measure ℝ} {ρ : ℝ → ℝ} (hb : 0 < b) (hab : b < a) (hs : a + b < 1)
    (P : WP a b ν) (s0 : 0 < s) (L0 : 0 < L) (hL : ∀ u, 0 < u → Tr ν b u ≤ u ^ a / L) (mρ : Measurable ρ)
    (hρ : ∀ x, 0 < x → 0 ≤ ρ x ∧ ρ x ≤ k0 (s * x) * x ^ b) (iρ : Integrable ρ ν) (hA : ∫ x, ρ x ∂ν = A)
    (A0 : 0 < A) (iρd : Integrable (fun x => ρ x * x ^ (a - b)) ν)
    (sT : s < ((2 - a) * (s / L) / A) ^ (1 / (1 - a))) :
    (1 - a) * (1 + (a - b)) / ((1 - b) * Gamma (2 - (a - b))) * A * (A * L / ((2 - a) * s)) ^ ((a - b) / (1 - a))
        * (1 - (1 - b) * (3 - a) / ((2 - b) * (2 - a)) * (s / ((2 - a) * (s / L) / A) ^ (1 / (1 - a)))) ^ (-(a - b))
      ≤ ∫ x, ρ x * x ^ (a - b) ∂ν := by
  have := P.sfin
  set d := a - b with hd
  set n := 1 - a with hn
  have d0 : 0 < d := by linarith
  have d1 : d < 1 := by linarith
  have n0 : 0 < n := by linarith
  have m1 : 1 - b = n + d := by rw [hn, hd]; ring
  have n2 : 2 - a = 1 + n := by rw [hn]; ring
  have n3 : 3 - a = 2 + n := by rw [hn]; ring
  have n4 : 2 - b = 1 + (n + d) := by rw [hn, hd]; ring
  rw [n2] at sT
  rw [m1, n2, n3, n4]
  set T : ℝ := ((1 + n) * (s / L) / A) ^ (1 / n) with hT
  have T0 : 0 < T := by rw [hT]; have := div_pos s0 L0; positivity
  have Tn : T ^ (-n) = A / ((1 + n) * (s / L)) := by
    rw [hT, ← rpow_mul (by have := div_pos s0 L0; positivity), show 1 / n * -n = -1 by field_simp,
      rpow_neg_one, inv_div]
  have Td : T ^ (-d) = (A * L / ((1 + n) * s)) ^ (d / n) := by
    rw [show -d = -n * (d / n) by field_simp, rpow_mul T0.le, Tn]
    congr 1
    field_simp
  set U : ℝ := T - s with hU
  have U0 : 0 < U := by rw [hU]; linarith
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
  have low : ∀ u, 0 < u → A - s / L * (u + s) ^ (-n) ≤ G u / u := by
    intro u u0
    have us : 0 < u + s := add_pos u0 s0
    have ik := Tr_int P.pos us (p := b) (ad_mom hb hab hs P (by linarith) (by linarith))
    have h : ∫ x, (ρ x - s / (u + s) * (k0 ((u + s) * x) * x ^ b)) ∂ν ≤ ∫ x, k1 (u * x) * w x / u ∂ν := by
      refine integral_mono_ae (iρ.sub (ik.const_mul _)) ((Gint u u0).1.div_const _) (P.pos.mono fun x hx => ?_)
      have ux := mul_pos u0 hx
      have sx := mul_pos s0 hx
      have e : k1 (u * x) * w x / u = ρ x - ρ x * (k0 (u * x) / (u * x)) := by
        simp only [hw, k1, k0]; field_simp; ring
      have : ρ x * (k0 (u * x) / (u * x)) ≤ s / (u + s) * (k0 ((u + s) * x) * x ^ b) := by
        have c := r9p_chi ux sx
        rw [← add_mul] at c
        have k : 0 ≤ k0 (u * x) / (u * x) := div_nonneg (k0_nonneg ux.le) ux.le
        have h1 := mul_le_mul_of_nonneg_right (hρ x hx).2 k
        have h2 := mul_le_mul_of_nonneg_left c (mul_nonneg sx.le (rpow_nonneg hx.le b))
        refine h1.trans (le_trans (le_of_eq ?_) (h2.trans_eq ?_))
        · field_simp
        · field_simp
      simp only
      rw [e]; linarith
    rw [integral_sub iρ (ik.const_mul _), integral_const_mul, integral_div, hA] at h
    refine le_trans ?_ h
    have h2 : s / (u + s) * Tr ν b (u + s) ≤ s / L * (u + s) ^ (-n) := by
      refine (mul_le_mul_of_nonneg_left (hL _ us) (div_pos s0 us).le).trans_eq ?_
      rw [show -n = a - 1 by rw [hn]; ring, rpow_sub us, rpow_one]
      field_simp
    change A - s / L * (u + s) ^ (-n) ≤ A - s / (u + s) * Tr ν b (u + s)
    linarith
  set c : ℝ := A * n / (1 + n) with hc
  have c0 : 0 < c := by rw [hc]; positivity
  have sLT : s / L * T ^ (-n) = A / (1 + n) := by
    rw [Tn]
    have := (div_pos s0 L0).ne'
    have := s0.ne'; have := L0.ne'
    field_simp
  have cT : c ≤ G U / U := by
    refine le_trans (le_of_eq ?_) (low U U0)
    rw [show U + s = T by rw [hU]; ring, sLT, hc]
    field_simp; ring
  have chordT : ∀ u, 0 < u → u ≤ U → c / U * u ≤ G u / u := by
    intro u u0 uT
    have h : ∫ x, u / U * (k1 (U * x) * w x / U) ∂ν ≤ ∫ x, k1 (u * x) * w x / u ∂ν := by
      refine integral_mono_ae (((Gint U U0).1.div_const _).const_mul _) ((Gint u u0).1.div_const _)
        (P.pos.mono fun x hx => ?_)
      have k := ad_k1 (mul_pos u0 hx) (mul_le_mul_of_nonneg_right uT hx.le)
      have p := mul_le_mul_of_nonneg_left k (mul_nonneg (mul_nonneg u0.le (sq_nonneg x)) (div_nonneg (hρ x hx).1 hx.le))
      have e1 : u * x ^ 2 * (ρ x / x) * (k1 (U * x) / (U * x) ^ 2) = u / U * (k1 (U * x) * w x / U) := by
        simp only [hw]; field_simp
      have e2 : u * x ^ 2 * (ρ x / x) * (k1 (u * x) / (u * x) ^ 2) = k1 (u * x) * w x / u := by
        simp only [hw]; field_simp
      rwa [e1, e2] at p
    rw [integral_const_mul, integral_div, integral_div] at h
    change u / U * (G U / U) ≤ G u / u at h
    refine le_trans (le_of_eq ?_) ((mul_le_mul_of_nonneg_left cT (div_pos u0 U0).le).trans h)
    ring
  have iF : IntegrableOn (fun u => G u * u ^ (-1 - (1 + d))) (Ioi 0) := F.1
  have e1 : ∫ u in Ioc 0 U, c / U * u ^ (-d) = c * U ^ (-d) / (1 - d) := by
    rw [integral_const_mul, ← intervalIntegral.integral_of_le U0.le, integral_rpow (Or.inl (by linarith)),
      zero_rpow (by linarith), sub_zero, show -d + 1 = 1 - d by ring, rpow_sub U0, rpow_one, rpow_neg U0.le]
    field_simp
  have p1 : c * U ^ (-d) / (1 - d) ≤ ∫ u in Ioc 0 U, G u * u ^ (-1 - (1 + d)) := by
    rw [← e1]
    refine setIntegral_mono_on ?_ (iF.mono_set Ioc_subset_Ioi_self) measurableSet_Ioc fun u hu => ?_
    · exact ((intervalIntegrable_iff_integrableOn_Ioc_of_le U0.le).1
        (intervalIntegral.intervalIntegrable_rpow' (by linarith))).const_mul _
    have u0 : 0 < u := hu.1
    have h := mul_le_mul_of_nonneg_right (chordT u u0 hu.2) (rpow_pos_of_pos u0 (-1 - d)).le
    have a1 : c / U * u * u ^ (-1 - d) = c / U * u ^ (-d) := by
      rw [show -d = 1 + (-1 - d) by ring, rpow_add u0, rpow_one]; ring
    have a2 : G u / u * u ^ (-1 - d) = G u * u ^ (-1 - (1 + d)) := by
      rw [show -1 - (1 + d) = (-1 - d) - 1 by ring, rpow_sub u0 (-1 - d), rpow_one]; ring
    rwa [a1, a2] at h
  -- the tail: integration by parts
  set m : ℝ := n + d with hm
  have m0 : 0 < m := by linarith
  set k : ℝ → ℝ := fun u => u ^ (-d) * (u + s) ^ (-n - 1) with hk
  have i2 : IntegrableOn (fun u : ℝ => A * u ^ (-1 - d)) (Ioi U) :=
    (integrableOn_Ioi_rpow_of_lt (by linarith) U0).const_mul _
  have meas3 : ∀ e f : ℝ, AEStronglyMeasurable (fun u : ℝ => u ^ e * (u + s) ^ f) (volume.restrict (Ioi U)) :=
    fun e f => (by fun_prop : Measurable fun u : ℝ => u ^ e * (u + s) ^ f).aestronglyMeasurable
  have i3 : IntegrableOn (fun u : ℝ => u ^ (-1 - d) * (u + s) ^ (-n)) (Ioi U) := by
    refine Integrable.mono' (integrableOn_Ioi_rpow_of_lt (show -1 - d + -n < -1 by linarith) U0) (meas3 _ _) ?_
    refine (ae_restrict_iff' measurableSet_Ioi).2 (.of_forall fun u (hu : U < u) => ?_)
    have u0 : 0 < u := U0.trans hu
    rw [Real.norm_of_nonneg (mul_nonneg (rpow_nonneg u0.le _) (rpow_nonneg (by linarith) _)), rpow_add u0 (-1 - d)]
    exact mul_le_mul_of_nonneg_left (rpow_le_rpow_of_nonpos u0 (by linarith) (by linarith))
      (rpow_nonneg u0.le _)
  have i4 : IntegrableOn k (Ioi U) := by
    refine Integrable.mono' (integrableOn_Ioi_rpow_of_lt (show -d + (-n - 1) < -1 by linarith) U0) (meas3 _ _) ?_
    refine (ae_restrict_iff' measurableSet_Ioi).2 (.of_forall fun u (hu : U < u) => ?_)
    have u0 : 0 < u := U0.trans hu
    rw [hk, Real.norm_of_nonneg (mul_nonneg (rpow_nonneg u0.le _) (rpow_nonneg (by linarith) _)),
      rpow_add u0 (-d)]
    exact mul_le_mul_of_nonneg_left (rpow_le_rpow_of_nonpos u0 (by linarith) (by linarith))
      (rpow_nonneg u0.le _)
  have ibp : ∫ u in Ioi U, u ^ (-1 - d) * (u + s) ^ (-n)
      = U ^ (-d) * T ^ (-n) / d - n / d * ∫ u in Ioi U, k u := by
    set H : ℝ → ℝ := fun u => -(u ^ (-d) * (u + s) ^ (-n)) / d with hH
    have der : ∀ u ∈ Ici U, HasDerivAt H (u ^ (-1 - d) * (u + s) ^ (-n) + n / d * k u) u := by
      intro u hu
      have u0 : 0 < u := U0.trans_le hu
      have us : u + s ≠ 0 := by linarith
      have h1 := hasDerivAt_rpow_const (x := u) (p := -d) (Or.inl u0.ne')
      have h2 := ((hasDerivAt_id u).add_const s).rpow_const (p := -n) (Or.inl us)
      refine (((h1.mul h2).neg).div_const d).congr_deriv ?_
      simp only [id, hk]
      rw [show -d - 1 = -1 - d by ring]
      field_simp
      ring
    have lim : Tendsto H atTop (𝓝 0) := by
      have l1 : Tendsto (fun u : ℝ => u ^ (-d)) atTop (𝓝 0) := tendsto_rpow_neg_atTop d0
      have l2 : Tendsto (fun u : ℝ => (u + s) ^ (-n)) atTop (𝓝 0) :=
        (tendsto_rpow_neg_atTop n0).comp (tendsto_atTop_add_const_right _ s tendsto_id)
      have := ((l1.mul l2).neg).div_const d
      simpa [hH] using this
    have h := integral_Ioi_of_hasDerivAt_of_tendsto' der (i3.add (i4.const_mul _)) lim
    rw [integral_add i3 (i4.const_mul _), integral_const_mul] at h
    have e : H U = -(U ^ (-d) * T ^ (-n)) / d := by
      simp only [hH]; rw [show U + s = T by rw [hU]; ring]
    rw [e] at h
    have e2 : (0:ℝ) - -(U ^ (-d) * T ^ (-n)) / d = U ^ (-d) * T ^ (-n) / d := by ring
    rw [e2] at h
    linarith
  have p2 : A * U ^ (-d) / d - s / L * (U ^ (-d) * T ^ (-n) / d - n / d * ∫ u in Ioi U, k u)
      ≤ ∫ u in Ioi U, G u * u ^ (-1 - (1 + d)) := by
    have e2 : ∫ u in Ioi U, (A * u ^ (-1 - d) - s / L * (u ^ (-1 - d) * (u + s) ^ (-n)))
        = A * U ^ (-d) / d - s / L * (U ^ (-d) * T ^ (-n) / d - n / d * ∫ u in Ioi U, k u) := by
      rw [integral_sub i2 (i3.const_mul _), integral_const_mul, integral_const_mul,
        integral_Ioi_rpow_of_lt (by linarith) U0, ibp, show -1 - d + 1 = -d by ring]
      field_simp
    rw [← e2]
    refine setIntegral_mono_on (i2.sub (i3.const_mul _)) (iF.mono_set (Ioi_subset_Ioi U0.le)) measurableSet_Ioi
      fun u hu => ?_
    have u0 : 0 < u := U0.trans hu
    have h := mul_le_mul_of_nonneg_right (low u u0) (rpow_pos_of_pos u0 (-1 - d)).le
    have a1 : (A - s / L * (u + s) ^ (-n)) * u ^ (-1 - d)
        = A * u ^ (-1 - d) - s / L * (u ^ (-1 - d) * (u + s) ^ (-n)) := by ring
    have a2 : G u / u * u ^ (-1 - d) = G u * u ^ (-1 - (1 + d)) := by
      rw [show -1 - (1 + d) = (-1 - d) - 1 by ring, rpow_sub u0 (-1 - d), rpow_one]; ring
    rwa [a1, a2] at h
  -- Jensen in the variable `y = u + s`
  set μ : ℝ := m / (1 + m) * (s / T) with hμ
  have sT1 : s / T < 1 := (div_lt_one T0).2 sT
  have sT0 : 0 < s / T := div_pos s0 T0
  have μ0 : 0 ≤ μ := by rw [hμ]; positivity
  have μ1 : μ < 1 := by
    have h1 : m / (1 + m) ≤ 1 := (div_le_one (by linarith)).2 (by linarith)
    have := mul_le_of_le_one_left sT0.le h1
    rw [hμ]; linarith
  have J : T ^ (-m) / m * (1 - μ) ^ (-d) ≤ ∫ u in Ioi U, k u := by
    have ey : ∫ u in Ioi U, k u = ∫ y in Ioi T, y ^ (-1 - m) * (1 - s / y) ^ (-d) := by
      have e : T = s + U := by rw [hU]; ring
      rw [e, ← int_shift (fun y => y ^ (-1 - m) * (1 - s / y) ^ (-d)) (s + U)]
      have e2 : ∫ u in Ioi U, k u = ∫ u in Ioi (0:ℝ), k (U + u) :=
        (int_shift k U).symm
      rw [e2]
      refine setIntegral_congr_fun measurableSet_Ioi fun u (hu : 0 < u) => ?_
      have y0 : 0 < s + U + u := by linarith
      have uu : 0 < U + u := by linarith
      have e3 : 1 - s / (s + U + u) = (U + u) / (s + U + u) := by field_simp; ring
      simp only [hk]
      rw [e3, div_rpow uu.le y0.le, show U + u + s = s + U + u by ring,
        show -n - 1 = (-1 - m) - (-d) by rw [hm]; ring, rpow_sub y0 (-1 - m)]
      ring
    have iy : IntegrableOn (fun y => y ^ (-1 - m) * (1 - s / y) ^ (-d)) (Ioi T) := by
      have b0 : 0 < 1 - s / T := by linarith
      refine Integrable.mono' ((integrableOn_Ioi_rpow_of_lt (show -1 - m < -1 by linarith) T0).mul_const
        ((1 - s / T) ^ (-d))) (by fun_prop : Measurable fun y : ℝ => y ^ (-1 - m) * (1 - s / y) ^ (-d)).aestronglyMeasurable ?_
      refine (ae_restrict_iff' measurableSet_Ioi).2 (.of_forall fun y (hy : T < y) => ?_)
      have y0 : 0 < y := T0.trans hy
      have h1 : s / y ≤ s / T := div_le_div_of_nonneg_left s0.le T0 hy.le
      rw [Real.norm_of_nonneg (mul_nonneg (rpow_nonneg y0.le _) (rpow_nonneg (by linarith) _))]
      exact mul_le_mul_of_nonneg_left (rpow_le_rpow_of_nonpos b0 (by linarith) (by linarith)) (rpow_nonneg y0.le _)
    set K : ℝ := (1 - μ) ^ (-d) with hK
    have j1 : IntegrableOn (fun y : ℝ => y ^ (-1 - m)) (Ioi T) := integrableOn_Ioi_rpow_of_lt (by linarith) T0
    have j2 : IntegrableOn (fun y : ℝ => y ^ (-1 - m - 1)) (Ioi T) := integrableOn_Ioi_rpow_of_lt (by linarith) T0
    set c1 : ℝ := K * (1 + -d * ((1:ℝ) / (1 - μ) - 1)) with hc1
    set c2 : ℝ := K * (-d) * (-s) / (1 - μ) with hc2
    have line : ∫ y in Ioi T, (c1 * y ^ (-1 - m) + c2 * y ^ (-1 - m - 1)) = T ^ (-m) / m * K := by
      rw [integral_add (j1.const_mul _) (j2.const_mul _), integral_const_mul, integral_const_mul,
        integral_Ioi_rpow_of_lt (by linarith) T0, integral_Ioi_rpow_of_lt (by linarith) T0,
        show -1 - m + 1 = -m by ring, show -1 - m - 1 + 1 = -m - 1 by ring, rpow_sub T0, rpow_one]
      have e1 : (1 - μ) ≠ 0 := by linarith
      have e2 : (1 + m) ≠ 0 := by linarith
      have em : -m - 1 ≠ 0 := by linarith
      have eμ : s = μ * T * (1 + m) / m := by rw [hμ]; field_simp
      rw [hc1, hc2]
      conv_lhs => rw [show -s = -(μ * T * (1 + m) / m) by rw [← eμ]]
      have := m0.ne'; have := T0.ne'
      have em2 : -m - 1 = -(1 + m) := by ring
      rw [em2]
      field_simp
      ring
    rw [ey, ← line]
    refine setIntegral_mono_on ((j1.const_mul _).add (j2.const_mul _)) iy measurableSet_Ioi fun y (hy : T < y) => ?_
    have y0 : 0 < y := T0.trans hy
    have y1 : 0 < 1 - s / y := by
      have := (div_lt_one y0).2 (sT.trans hy); linarith
    have t := ad_tan_ge (y := 1 - s / y) (c := 1 - μ) (r := -d) y1 (by linarith) (by linarith)
    have h := mul_le_mul_of_nonneg_left t (rpow_pos_of_pos y0 (-1 - m)).le
    refine le_trans (le_of_eq ?_) h
    rw [hc1, hc2, rpow_sub y0 (-1 - m), rpow_one, ← hK]
    have e1 : (1 - μ) ≠ 0 := by linarith
    have := y0.ne'
    field_simp
    ring
  have split : ∫ u in Ioi 0, G u * u ^ (-1 - (1 + d)) =
      (∫ u in Ioc 0 U, G u * u ^ (-1 - (1 + d))) + ∫ u in Ioi U, G u * u ^ (-1 - (1 + d)) := by
    rw [← Ioc_union_Ioi_eq_Ioi U0.le, setIntegral_union (Ioc_disjoint_Ioi le_rfl) measurableSet_Ioi
      (iF.mono_set Ioc_subset_Ioi_self) (iF.mono_set (Ioi_subset_Ioi U0.le))]
  -- assembly
  set β : ℝ := m * (2 + n) / ((1 + m) * (1 + n)) with hβ
  have β0 : 0 ≤ β := by rw [hβ]; positivity
  have β1 : β < 1 := by
    rw [hβ, div_lt_one (by positivity)]
    have : m < 1 := by linarith
    nlinarith
  have bs : β * (s / T) < 1 := by
    have := mul_le_of_le_one_left sT0.le β1.le
    linarith
  have total : c / d * T ^ (-d) * ((1 + n) / ((1 - d) * m)) * (1 - β * (s / T)) ^ (-d)
      ≤ C1 (1 + d) * ∫ x, ρ x * x ^ d ∂ν := by
    rw [← F.2]
    change _ ≤ ∫ u in Ioi 0, G u * u ^ (-1 - (1 + d))
    rw [split]
    have tail : c * U ^ (-d) / d + s / L * (n / d) * (T ^ (-m) / m * (1 - μ) ^ (-d))
        ≤ ∫ u in Ioi U, G u * u ^ (-1 - (1 + d)) := by
      refine le_trans ?_ p2
      have e : A * U ^ (-d) / d - s / L * (U ^ (-d) * T ^ (-n) / d - n / d * ∫ u in Ioi U, k u)
          = c * U ^ (-d) / d + s / L * (n / d) * ∫ u in Ioi U, k u := by
        have h : s / L * (U ^ (-d) * T ^ (-n) / d) = A / (1 + n) * U ^ (-d) / d := by
          rw [← sLT]; ring
        rw [mul_sub, h, hc]
        have : (1 + n) ≠ 0 := by linarith
        field_simp
        ring
      rw [e]
      have := mul_le_mul_of_nonneg_left J (mul_nonneg (div_pos s0 L0).le (div_pos n0 d0).le)
      linarith
    refine le_trans ?_ (add_le_add p1 tail)
    have x0 : 0 < 1 - s / T := by linarith
    have eU : U ^ (-d) = T ^ (-d) * (1 - s / T) ^ (-d) := by
      rw [← mul_rpow T0.le x0.le]; congr 1; rw [hU]; field_simp
    have eJ : s / L * (n / d) * (T ^ (-m) / m * (1 - μ) ^ (-d))
        = c / d * T ^ (-d) * ((1 - μ) ^ (-d) / m) := by
      have e : T ^ (-m) = T ^ (-n) * T ^ (-d) := by
        rw [← rpow_add T0]; congr 1; rw [hm]; ring
      have h : s / L * T ^ (-m) = A / (1 + n) * T ^ (-d) := by rw [e, ← mul_assoc, sLT]
      have : s / L * (n / d) * (T ^ (-m) / m * (1 - μ) ^ (-d))
          = (s / L * T ^ (-m)) * (n / d) * ((1 - μ) ^ (-d) / m) := by ring
      rw [this, h, hc]; ring
    -- convexity of `(1-y)^{-d}`
    have jen : (1 + n) / ((1 - d) * m) * (1 - β * (s / T)) ^ (-d)
        ≤ (1 - s / T) ^ (-d) / (1 - d) + (1 - μ) ^ (-d) / m := by
      have c1 : 0 < 1 - β * (s / T) := by linarith
      have t1 := ad_tan_ge (y := 1 - s / T) (c := 1 - β * (s / T)) (r := -d) x0 c1 (by linarith)
      have t2 := ad_tan_ge (y := 1 - μ) (c := 1 - β * (s / T)) (r := -d) (by linarith) c1 (by linarith)
      have h1 : (0:ℝ) < 1 - d := by linarith
      have s1 := div_le_div_of_nonneg_right t1 h1.le
      have s2 := div_le_div_of_nonneg_right t2 m0.le
      refine le_trans (le_of_eq ?_) (add_le_add s1 s2)
      have e1 : (1 - β * (s / T)) ≠ 0 := c1.ne'
      have e2 : (1 + m) ≠ 0 := by linarith
      have e3 : (1 + n) ≠ 0 := by linarith
      have e4 := h1.ne'
      have e5 := m0.ne'
      have em : m = n + d := hm
      have eb : β * ((1 + m) * (1 + n)) = m * (2 + n) := by rw [hβ]; field_simp
      have key : m * (1 - s / T) + (1 - d) * (1 - μ) = (1 + n) * (1 - β * (s / T)) := by
        have eμ : μ * (1 + m) = m * (s / T) := by rw [hμ]; field_simp
        have : (1 + m) * (m * (1 - s / T) + (1 - d) * (1 - μ)) = (1 + m) * ((1 + n) * (1 - β * (s / T))) := by
          linear_combination (d - 1) * eμ + (s / T) * eb - (s / T) * (m * (1 + m)) * 0 + (s / T) * 0 * em
            + (1 + m - (1 + m)) * hm
        exact mul_left_cancel₀ e2 this
      set K : ℝ := (1 - β * (s / T)) ^ (-d)
      set y1 : ℝ := 1 - s / T
      set y2 : ℝ := 1 - μ
      set c3 : ℝ := 1 - β * (s / T)
      field_simp
      linear_combination (-(K * -d)) * key
    have h := mul_le_mul_of_nonneg_left jen (mul_nonneg (div_pos c0 d0).le (rpow_pos_of_pos T0 (-d)).le)
    refine le_trans (le_of_eq (by ring)) (h.trans_eq ?_)
    rw [eJ, eU]
    have : (1 - d) ≠ 0 := by linarith
    have := d0.ne'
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
  · rw [hc]
    have := g0.ne'; have := d0.ne'; have := h1.ne'; have := h2.ne'
    have : (1 + n) ≠ 0 := by linarith
    have := m0.ne'
    try rw [show n + d = m from hm.symm]
    field_simp
    try ring
  · field_simp
    try ring

end
end Smol1
