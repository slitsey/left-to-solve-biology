import Pos.S10d5
/-! S10, EXCURSION-RISE §4: test (7), second derivative `≥ -1000` and interpolation (PAPER.md 7213-7249). -/
open Real Set
namespace Smol1
noncomputable section

def s10t_J (i1 i0 f0 f1 f2 j n q : ℝ) : ℝ :=
  1 - j*(f0 - f1*q + f2*q^2)/1.261 - (0.095 * s10t_K i1 i0 q * (f0 - f1*q + f2*q^2) / q) / n

def s10t_Pn (i1 i0 f0 f1 f2 j α n q : ℝ) : ℝ :=
  n^2 * (1.261 * q^2 * s10t_K i1 i0 q * q / (α * (f0 - f1*q + f2*q^2) * 0.429 * 0.430))
    * s10t_J i1 i0 f0 f1 f2 j n q * exp (s10t_Phi n q - s10t_gex q)

/-- the data of one row on `[lo, .418]` -/
structure s10t_Row (i1 i0 f0 f1 f2 j lo : ℝ) : Prop where
  lo3 : 0.33 ≤ lo
  F0 : ∀ q ∈ Icc lo 0.418, 0 < f0 - f1*q + f2*q^2
  F1 : ∀ q ∈ Icc lo 0.418, f0 - f1*q + f2*q^2 ≤ 0.197
  d0 : ∀ q ∈ Icc lo 0.418, -1.712 ≤ 2*f2*q - f1
  d1 : ∀ q ∈ Icc lo 0.418, 2*f2*q - f1 ≤ -1
  f20 : 0 ≤ f2
  f21 : f2 ≤ 2.068
  i10 : 0 ≤ i1
  i11 : i1 ≤ 1.12
  v0 : ∀ q ∈ Icc lo 0.418, 0.56 ≤ 1 - (i1*q - i0)
  K0 : ∀ q ∈ Icc lo 0.418, 0.22 ≤ s10t_K i1 i0 q
  K1 : ∀ q ∈ Icc lo 0.418, s10t_K i1 i0 q ≤ 0.486
  j0 : -0.47 ≤ j
  j1 : j ≤ 0.74

lemma s10t_Jpos {i1 i0 f0 f1 f2 j lo n q : ℝ} (R : s10t_Row i1 i0 f0 f1 f2 j lo) (n0 : 0.07 ≤ n) (hq : q ∈ Icc lo 0.418) :
    0.48 ≤ s10t_J i1 i0 f0 f1 f2 j n q ∧ (0.095 * s10t_K i1 i0 q * (f0 - f1*q + f2*q^2) / q) * (100/7) ≤ 0.4 ∧
    0.88 ≤ 1 - j*(f0 - f1*q + f2*q^2)/1.261 := by
  have q3 : 0.33 ≤ q := R.lo3.trans hq.1
  have q0 : 0 < q := by linarith
  have F0 := R.F0 q hq
  have F1 := R.F1 q hq
  have K0 := R.K0 q hq
  have K1 := R.K1 q hq
  set F := f0 - f1*q + f2*q^2 with hF
  set K := s10t_K i1 i0 q with hK
  have V : K * F ≤ 0.486 * 0.197 := mul_le_mul K1 F1 F0.le (by norm_num)
  have W : 0.095 * K * F / q ≤ 0.0276 := by
    rw [div_le_iff₀ q0]; linarith
  have n00 : 0 < n := by linarith
  have J1 : 0.88 ≤ 1 - j*F/1.261 := by
    have := mul_le_mul R.j1 F1 F0.le (by norm_num : (0:ℝ) ≤ 0.74)
    have e : j*F/1.261 = (j*F) * (1000/1261) := by ring
    rw [e]; linarith
  have W0 : 0 ≤ 0.095 * K * F / q := div_nonneg (mul_nonneg (mul_nonneg (by norm_num) (by linarith)) F0.le) q0.le
  refine ⟨?_, by linarith, J1⟩
  have : (0.095 * K * F / q) / n ≤ 0.395 := by
    rw [div_le_iff₀ n00]; linarith
  unfold s10t_J; rw [← hF, ← hK]; linarith

set_option maxHeartbeats 400000 in
/-- the second derivative in (7) is nonnegative, from the ranges of the row -/
lemma s10t_G2 {n c q v i1 j f2 K K' K'' F F' V V' V'' W' W'' J J' J'' : ℝ}
    (n0 : 0.07 ≤ n) (n00 : 0 < n) (c1 : 1.056 ≤ c) (q3 : 0.33 ≤ q) (q4 : q ≤ 0.418) (q0 : 0 < q) (cq : 0 < c - q)
    (v3 : 0.56 ≤ v) (vp : 0 < v) (i10 : 0 ≤ i1) (i11 : i1 ≤ 1.12) (j0 : -0.47 ≤ j) (j1 : j ≤ 0.74)
    (f20 : 0 ≤ f2) (f21 : f2 ≤ 2.068) (K0 : 0.22 ≤ K) (K1 : K ≤ 0.486) (Kp : 0 < K) (F0 : 0 < F) (F1 : F ≤ 0.197)
    (d0 : -1.712 ≤ F') (d1 : F' ≤ -1) (J0 : 0.48 ≤ J) (Jp : 0 < J)
    (eK' : K' = -i1/v^2) (eK'' : K'' = -(2*i1^2)/v^3) (eV : V = K*F) (eV' : V' = K'*F + K*F')
    (eV'' : V'' = K''*F + 2*(K'*F') + K*(2*f2)) (eW' : W' = V'/q - V/q^2)
    (eW'' : W'' = V''/q - 2*V'/q^2 + 2*V/q^3) (eJ' : J' = -(j/1.261*F') - 0.095/n*W')
    (eJ'' : J'' = -(j/1.261*(2*f2)) - 0.095/n*W'') :
    0 ≤ -(3/q^2) + (K''/K - (K'/K)^2) - ((2*f2)/F - (F'/F)^2) + (J''/J - (J'/J)^2)
      + (-(1/(n*(c - q)^2)) - 1.2) + 1000 := by
  have vs : 0.3136 ≤ v^2 := by
    have := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 0.56) v3 2; norm_num at this ⊢; linarith
  have vc : 0.1756 ≤ v^3 := by
    have := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 0.56) v3 3; norm_num at this ⊢; linarith
  have K'b : -3.58 ≤ K' ∧ K' ≤ 0 := by
    rw [eK', neg_div]
    have : i1/v^2 ≤ 3.58 := by
      rw [div_le_iff₀ (pow_pos vp 2)]; linarith [i11]
    have := div_nonneg i10 (pow_pos vp 2).le
    constructor <;> linarith
  have K''b : -14.3 ≤ K'' ∧ K'' ≤ 0 := by
    rw [eK'', neg_div]
    have h1 : i1^2 ≤ 1.2544 := by
      have := pow_le_pow_left₀ i10 i11 2; norm_num at this ⊢; linarith
    have : 2*i1^2/v^3 ≤ 14.3 := by
      rw [div_le_iff₀ (pow_pos vp 3)]; linarith
    have : 0 ≤ 2*i1^2/v^3 := div_nonneg (by positivity) (pow_pos vp 3).le
    constructor <;> linarith
  have Vb : 0 ≤ V ∧ V ≤ 0.0958 := by
    refine ⟨by rw [eV]; exact mul_nonneg Kp.le F0.le, ?_⟩
    have := mul_le_mul K1 F1 F0.le (by norm_num : (0:ℝ) ≤ 0.486)
    rw [eV]; linarith
  have V'b : -1.54 ≤ V' ∧ V' ≤ 0 := by
    have h1 := mul_le_mul (show -(K') ≤ 3.58 by linarith [K'b.1]) F1 F0.le (by norm_num : (0:ℝ) ≤ 3.58)
    have h2 := mul_le_mul K1 (show -(F') ≤ 1.712 by linarith) (by linarith) (by norm_num : (0:ℝ) ≤ 0.486)
    have h3 := mul_nonpos_of_nonpos_of_nonneg K'b.2 F0.le
    have h4 := mul_nonpos_of_nonneg_of_nonpos Kp.le (show F' ≤ 0 by linarith)
    rw [eV']; constructor <;> linarith
  have V''b : V'' ≤ 14.3 := by
    have h1 := mul_nonpos_of_nonpos_of_nonneg K''b.2 F0.le
    have h2 := mul_le_mul (show -(K') ≤ 3.58 by linarith [K'b.1]) (show -(F') ≤ 1.712 by linarith)
      (by linarith) (by norm_num : (0:ℝ) ≤ 3.58)
    have h3 := mul_le_mul K1 (show 2*f2 ≤ 4.136 by linarith [f21]) (by linarith [f20])
      (by norm_num : (0:ℝ) ≤ 0.486)
    rw [eV'']; linarith
  have q2 : 0.1089 ≤ q^2 := by
    have := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 0.33) q3 2; norm_num at this ⊢; linarith
  have q3' : 0.035937 ≤ q^3 := by
    have := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 0.33) q3 3; norm_num at this ⊢; linarith
  have W'b : -5.6 ≤ W' ∧ W' ≤ 0 := by
    have h1 : -(V')/q ≤ 4.67 := by rw [div_le_iff₀ q0]; linarith [V'b.1]
    have h2 : V/q^2 ≤ 0.9 := by rw [div_le_iff₀ (pow_pos q0 2)]; linarith [Vb.2]
    have h3 : 0 ≤ -(V')/q := div_nonneg (by linarith [V'b.2]) q0.le
    have h4 := div_nonneg Vb.1 (pow_pos q0 2).le
    have e : W' = -(-(V')/q) - V/q^2 := by rw [eW']; ring
    rw [e]; constructor <;> linarith
  have W''b : W'' ≤ 77.5 := by
    have h1 : V'' / q ≤ 43.4 := by rw [div_le_iff₀ q0]; linarith
    have h2 : -(2 * V')/q^2 ≤ 28.4 := by rw [div_le_iff₀ (pow_pos q0 2)]; linarith [V'b.1]
    have h3 : 2 * V/q^3 ≤ 5.4 := by rw [div_le_iff₀ (pow_pos q0 3)]; linarith [Vb.2]
    have e : W'' = V'' / q + -(2 * V')/q^2 + 2 * V/q^3 := by rw [eW'']; ring
    rw [e]; linarith
  have s0 : 0 ≤ 0.095/n := div_nonneg (by norm_num) n00.le
  have s1 : 0.095/n ≤ 1.358 := by rw [div_le_iff₀ n00]; linarith
  have J'b : -8.65 ≤ J' ∧ J' ≤ 8.65 := by
    have h1 := mul_le_mul s1 (show -(W') ≤ 5.6 by linarith [W'b.1]) (by linarith [W'b.2])
      (by norm_num : (0:ℝ) ≤ 1.358)
    have h2 := mul_nonneg s0 (show 0 ≤ -(W') by linarith [W'b.2])
    have h3 := mul_le_mul j1 (show -(F') ≤ 1.712 by linarith) (by linarith) (by norm_num : (0:ℝ) ≤ 0.74)
    have h4 := mul_le_mul (show -j ≤ 0.47 by linarith [j0]) (show -(F') ≤ 1.712 by linarith) (by linarith)
      (by norm_num : (0:ℝ) ≤ 0.47)
    have e : j/1.261 * F' = -((j * -(F')) * (1000/1261)) := by ring
    have e2 : -j * -(F') = -(j * -(F')) := by ring
    rw [eJ', e]; constructor <;> linarith
  have J''b : -110 ≤ J'' := by
    have h1 := mul_le_mul_of_nonneg_left W''b s0
    have h2 := mul_le_mul_of_nonneg_right s1 (by norm_num : (0:ℝ) ≤ 77.5)
    have h3 := mul_le_mul j1 (show 2*f2 ≤ 4.136 by linarith [f21]) (by linarith [f20])
      (by norm_num : (0:ℝ) ≤ 0.74)
    have e : j/1.261 * (2*f2) = (j * (2*f2)) * (1000/1261) := by ring
    rw [eJ'', e]; linarith
  have t1 : -(27.6:ℝ) ≤ -(3/q^2) := by
    rw [neg_le_neg_iff, div_le_iff₀ (pow_pos q0 2)]; linarith
  have t2 : -(335:ℝ) ≤ K'' / K - (K' / K)^2 := by
    have h1 : -(65:ℝ) ≤ K'' / K := by rw [le_div_iff₀ Kp]; linarith [K''b.1]
    have h2 : (K' / K)^2 ≤ 16.3^2 := by
      refine sq_le_sq' ?_ ?_
      · rw [le_div_iff₀ Kp]; linarith [K'b.1]
      · rw [div_le_iff₀ Kp]; linarith [K'b.2]
    linarith
  have t3 : (2*f2) / F - (F' / F)^2 ≤ 0 := by
    have e : (2*f2) / F - (F' / F)^2 = (2*f2 * F - (F')^2) / (F)^2 := by
      have := F0.ne'; field_simp <;> ring
    rw [e]
    refine div_nonpos_of_nonpos_of_nonneg ?_ (sq_nonneg _)
    have h1 := mul_le_mul (show 2*f2 ≤ 4.136 by linarith [f21]) F1 F0.le (by norm_num : (0:ℝ) ≤ 4.136)
    have h2 := mul_le_mul (show 1 ≤ -(F') by linarith) (show 1 ≤ -(F') by linarith) (by norm_num) (by linarith)
    have e2 : (F')^2 = -(F') * -(F') := by ring
    linarith
  have t4 : -(556:ℝ) ≤ J'' / J - (J' / J)^2 := by
    have h1 : -(230:ℝ) ≤ J'' / J := by rw [le_div_iff₀ Jp]; linarith
    have h2 : (J' / J)^2 ≤ 18.05^2 := by
      refine sq_le_sq' ?_ ?_
      · rw [le_div_iff₀ Jp]; linarith [J'b.1]
      · rw [div_le_iff₀ Jp]; linarith [J'b.2]
    linarith
  have t5 : -(36:ℝ) ≤ -(1/(n*(c - q)^2)) := by
    rw [neg_le_neg_iff, div_le_iff₀ (mul_pos n00 (pow_pos cq 2))]
    have h1 : 0.638 ≤ c - q := by linarith
    have h2 : 0.407 ≤ (c - q)^2 := by
      have := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 0.638) h1 2; norm_num at this ⊢; linarith
    have := mul_le_mul n0 h2 (by norm_num) n00.le
    linarith
  linarith

set_option maxHeartbeats 400000 in
lemma s10t_convex {i1 i0 f0 f1 f2 j lo n : ℝ} (R : s10t_Row i1 i0 f0 f1 f2 j lo) (n0 : 0.07 ≤ n) (n1 : n ≤ 0.10) :
    ConvexOn ℝ (Icc lo 0.418) (fun q => 3*log q + log (s10t_K i1 i0 q) - log (f0 - f1*q + f2*q^2)
      + log (s10t_J i1 i0 f0 f1 f2 j n q) + (s10t_Phi n q - s10t_gex q) + 500*q^2) := by
  have n00 : 0 < n := by linarith
  have C := s10t_C n0 n1
  set c := (2.2:ℝ)^n with hc
  have c0 : 0 < c := by linarith [C.1]
  set v : ℝ → ℝ := fun q => 1 - (i1*q - i0) with hv
  set F : ℝ → ℝ := fun q => f0 - f1*q + f2*q^2 with hF
  set F' : ℝ → ℝ := fun q => 2*f2*q - f1 with hF'
  set K : ℝ → ℝ := fun q => 2 - 1/v q with hK
  set K' : ℝ → ℝ := fun q => -i1/(v q)^2 with hK'
  set K'' : ℝ → ℝ := fun q => -(2*i1^2)/(v q)^3 with hK''
  set V : ℝ → ℝ := fun q => K q * F q with hV
  set V' : ℝ → ℝ := fun q => K' q * F q + K q * F' q with hV'
  set V'' : ℝ → ℝ := fun q => K'' q * F q + 2 * (K' q * F' q) + K q * (2*f2) with hV''
  set W : ℝ → ℝ := fun q => V q / q with hW
  set W' : ℝ → ℝ := fun q => V' q / q - V q / q^2 with hW'
  set W'' : ℝ → ℝ := fun q => V'' q / q - 2 * V' q / q^2 + 2 * V q / q^3 with hW''
  set J : ℝ → ℝ := fun q => 1 - j/1.261 * F q - 0.095/n * W q with hJ
  set J' : ℝ → ℝ := fun q => - (j/1.261 * F' q) - 0.095/n * W' q with hJ'
  set J'' : ℝ → ℝ := fun q => - (j/1.261 * (2*f2)) - 0.095/n * W'' q with hJ''
  have base : ∀ q ∈ Icc lo 0.418, 0.33 ≤ q ∧ 0.56 ≤ v q ∧ K q = s10t_K i1 i0 q ∧
      J q = s10t_J i1 i0 f0 f1 f2 j n q ∧ 0 < c - q := by
    intro q hq
    have q3 : 0.33 ≤ q := R.lo3.trans hq.1
    have v0 : 0.56 ≤ v q := R.v0 q hq
    have vp : 0 < v q := by linarith
    have eK : K q = s10t_K i1 i0 q := by
      have e : 1 - (i1*q - i0) = v q := rfl
      have e2 : 1 - 2*(i1*q - i0) = 2 * v q - 1 := by rw [← e]; ring
      simp only [hK, s10t_K, e, e2]; have := vp.ne'; field_simp <;> ring
    refine ⟨q3, v0, eK, ?_, by linarith [C.1, hq.2]⟩
    have q0 : q ≠ 0 := by intro h; linarith
    simp only [hJ, hW, hV, eK, s10t_J, hF]
    have := n00.ne'
    field_simp <;> ring
  have dv : ∀ q, HasDerivAt v (-i1) q := by
    intro q
    have h := (((hasDerivAt_id q).const_mul i1).sub_const i0).const_sub 1
    exact h.congr_deriv (by ring)
  have dF : ∀ q, HasDerivAt F (F' q) q := by
    intro q
    have h := (((hasDerivAt_id q).const_mul f1).const_sub f0).add ((hasDerivAt_pow 2 q).const_mul f2)
    refine h.congr_deriv ?_
    simp only [hF', Nat.cast_ofNat, show (2:ℕ) - 1 = 1 from rfl, pow_one]; ring
  have dF' : ∀ q, HasDerivAt F' (2*f2) q := by
    intro q
    have h := ((hasDerivAt_id q).const_mul (2*f2)).sub_const f1
    exact h.congr_deriv (by ring)
  set G : ℝ → ℝ := fun q => 3*log q + log (K q) - log (F q) + log (J q)
    + ((0.784 + 1.66*(n-0.085) + log (1 - q/c))/n - s10t_gex q) + 500*q^2 with hG
  set G' : ℝ → ℝ := fun q => 3/q + K' q / K q - F' q / F q + J' q / J q
    + (-(1/(n*(c - q))) - (0.23 + 1.2*(q - 0.18))) + 1000*q with hG'
  set G'' : ℝ → ℝ := fun q => -(3/q^2) + (K'' q / K q - (K' q / K q)^2) - ((2*f2) / F q - (F' q / F q)^2)
    + (J'' q / J q - (J' q / J q)^2) + (-(1/(n*(c - q)^2)) - 1.2) + 1000 with hG''
  have step : ∀ q ∈ Icc lo 0.418, HasDerivAt G (G' q) q ∧ HasDerivAt G' (G'' q) q ∧ 0 ≤ G'' q := by
    intro q hq
    obtain ⟨q3, v3, eK, eJ, cq⟩ := base q hq
    have q0 : 0 < q := by linarith
    have q0' := q0.ne'
    have vp : 0 < v q := by linarith
    have K0 : 0.22 ≤ K q := eK ▸ R.K0 q hq
    have K1 : K q ≤ 0.486 := eK ▸ R.K1 q hq
    have Kp : 0 < K q := by linarith
    have F0 : 0 < F q := R.F0 q hq
    have F1 : F q ≤ 0.197 := R.F1 q hq
    have d0 : -1.712 ≤ F' q := R.d0 q hq
    have d1 : F' q ≤ -1 := R.d1 q hq
    have J0 : 0.48 ≤ J q := eJ ▸ (s10t_Jpos R n0 hq).1
    have Jp : 0 < J q := by linarith
    have dK : HasDerivAt K (K' q) q := by
      have h := ((dv q).inv vp.ne').const_sub 2
      have e : K = fun x => 2 - (v x)⁻¹ := by funext x; simp only [hK, one_div]
      rw [e]
      refine h.congr_deriv ?_
      simp only [hK']; ring
    have dK' : HasDerivAt K' (K'' q) q := by
      have h := (hasDerivAt_const q (-i1)).div ((dv q).pow 2) (pow_ne_zero 2 vp.ne')
      refine h.congr_deriv ?_
      simp only [hK'', Pi.pow_apply, Nat.cast_ofNat, show (2:ℕ) - 1 = 1 from rfl, pow_one]
      have := vp.ne'
      field_simp <;> ring
    have dV : HasDerivAt V (V' q) q := dK.mul (dF q)
    have dV' : HasDerivAt V' (V'' q) q := by
      have h := (dK'.mul (dF q)).add (dK.mul (dF' q))
      refine h.congr_deriv ?_
      simp only [hV'']; ring
    have dW : HasDerivAt W (W' q) q := by
      have h := dV.div (hasDerivAt_id q) q0'
      refine h.congr_deriv ?_
      simp only [hW', id_eq]; field_simp <;> ring
    have dW' : HasDerivAt W' (W'' q) q := by
      have h := (dV'.div (hasDerivAt_id q) q0').sub (dV.div (hasDerivAt_pow 2 q) (pow_ne_zero 2 q0'))
      refine h.congr_deriv ?_
      simp only [hW'', id_eq, Nat.cast_ofNat, show (2:ℕ) - 1 = 1 from rfl, pow_one]; field_simp <;> ring
    have dJ : HasDerivAt J (J' q) q := (((dF q).const_mul (j/1.261)).const_sub 1).sub (dW.const_mul (0.095/n))
    have dJ' : HasDerivAt J' (J'' q) q := (((dF' q).const_mul (j/1.261)).neg).sub (dW'.const_mul (0.095/n))
    have dL : HasDerivAt (fun x => log (1 - x/c)) (-(1/(c - q))) q := by
      have e1 : 1 - q/c = (c - q)/c := by rw [sub_div, div_self c0.ne']
      have h := (((hasDerivAt_id q).div_const c).const_sub 1).log (show 1 - q/c ≠ 0 by
        rw [e1]; exact (div_pos cq c0).ne')
      refine h.congr_deriv ?_
      simp only [id_eq]; rw [e1]; have := c0.ne'; have := cq.ne'; field_simp <;> ring
    have dg : HasDerivAt s10t_gex (0.23 + 1.2*(q - 0.18)) q := by
      have h := (((hasDerivAt_id q).sub_const 0.18).const_mul 0.23).add
        ((((hasDerivAt_id q).sub_const 0.18).pow 2).const_mul 0.60)
      refine h.congr_deriv ?_
      simp only [id_eq, Nat.cast_ofNat, show (2:ℕ) - 1 = 1 from rfl, pow_one]; ring
    refine ⟨?_, ?_, ?_⟩
    · have h := (((((((hasDerivAt_log q0').const_mul 3).add (dK.log Kp.ne')).sub ((dF q).log F0.ne')).add
        (dJ.log Jp.ne')).add (((dL.const_add (0.784 + 1.66*(n-0.085))).div_const n).sub dg)).add
        ((hasDerivAt_pow 2 q).const_mul 500))
      refine h.congr_deriv ?_
      have e : 1/(n*(c - q)) = 1/(c - q)/n := by rw [div_div, mul_comm]
      simp only [hG', Nat.cast_ofNat, show (2:ℕ) - 1 = 1 from rfl, pow_one]; rw [e]; ring
    · have A := (hasDerivAt_inv q0').const_mul 3
      have B := dK'.div dK Kp.ne'
      have D := (dF' q).div (dF q) F0.ne'
      have E := dJ'.div dJ Jp.ne'
      have M := ((hasDerivAt_const q (1:ℝ)).div (((hasDerivAt_id q).const_sub c).const_mul n)
        (mul_ne_zero n00.ne' cq.ne')).neg
      have N := (((hasDerivAt_id q).sub_const 0.18).const_mul 1.2).const_add 0.23
      have h := ((((A.add B).sub D).add E).add (M.sub N)).add ((hasDerivAt_id q).const_mul 1000)
      have e : G' = fun x => 3 * x⁻¹ + K' x / K x - F' x / F x + J' x / J x
          + (-(1/(n*(c - x))) - (0.23 + 1.2*(x - 0.18))) + 1000*x := by
        funext x; simp only [hG', div_eq_mul_inv 3 x]
      rw [e]
      refine h.congr_deriv ?_
      simp only [hG'', id_eq]
      have h1 := n00.ne'
      have h2 := cq.ne'
      have h3 := Kp.ne'
      have h4 := F0.ne'
      have h5 := Jp.ne'
      generalize K q = a1 at *
      generalize F q = a2 at *
      generalize J q = a3 at *
      generalize c - q = d at h2 ⊢
      field_simp <;> ring
    · simp only [hG'']
      exact s10t_G2 (v := v q) (K' := K' q) (V := V q) (V' := V' q) (W' := W' q) (V'' := V'' q) (W'' := W'' q) n0 n00 C.1 q3 hq.2 q0 cq v3 vp
        R.i10 R.i11 R.j0 R.j1 R.f20 R.f21 K0 K1 Kp F0 F1 d0 d1 J0 Jp rfl rfl rfl rfl rfl rfl rfl rfl rfl
  have cv : ConvexOn ℝ (Icc lo 0.418) G :=
    convexOn_of_hasDerivWithinAt2_nonneg (f' := G') (f'' := G'') (convex_Icc _ _)
      (fun y hy => (step y hy).1.continuousAt.continuousWithinAt)
      (fun y hy => (step y (interior_subset hy)).1.hasDerivWithinAt)
      (fun y hy => (step y (interior_subset hy)).2.1.hasDerivWithinAt)
      (fun y hy => (step y (interior_subset hy)).2.2)
  refine cv.congr fun q hq => ?_
  obtain ⟨-, -, eK, eJ, -⟩ := base q hq
  simp only [hG, eK, eJ, s10t_Phi, hF, ← hc]

/-- interpolation between two nodes -/
lemma s10t_interp {i1 i0 f0 f1 f2 j lo α n x0 x1 q h β : ℝ} (R : s10t_Row i1 i0 f0 f1 f2 j lo) (α0 : 0 < α)
    (n0 : 0.07 ≤ n) (n1 : n ≤ 0.10) (h0 : lo ≤ x0) (hq : q ∈ Icc x0 x1) (h1 : x1 ≤ 0.418) (xh : x1 - x0 ≤ h)
    (β0 : 0 < β) (P0 : s10t_Pn i1 i0 f0 f1 f2 j α n x0 ≤ β) (P1 : s10t_Pn i1 i0 f0 f1 f2 j α n x1 ≤ β)
    (small : β * exp (125 * h^2) < 1) : s10t_Pn i1 i0 f0 f1 f2 j α n q < 1 := by
  have n00 : 0 < n := by linarith
  set H : ℝ → ℝ := fun q => 3*log q + log (s10t_K i1 i0 q) - log (f0 - f1*q + f2*q^2)
      + log (s10t_J i1 i0 f0 f1 f2 j n q) + (s10t_Phi n q - s10t_gex q) + 500*q^2 with hH
  have cv : ConvexOn ℝ (Icc lo 0.418) H := s10t_convex R n0 n1
  set M : ℝ := n^2 * 1.261 / (α * 0.429 * 0.430) with hM
  have M0 : 0 < M := div_pos (mul_pos (pow_pos n00 2) (by norm_num)) (mul_pos (mul_pos α0 (by norm_num)) (by norm_num))
  have eP : ∀ x ∈ Icc lo 0.418, s10t_Pn i1 i0 f0 f1 f2 j α n x = M * exp (H x - 500*x^2) := by
    intro x hx
    have x0' : 0 < x := by linarith [hx.1, R.lo3]
    have F := R.F0 x hx
    have K : 0 < s10t_K i1 i0 x := lt_of_lt_of_le (by norm_num) (R.K0 x hx)
    have J : 0 < s10t_J i1 i0 f0 f1 f2 j n x := lt_of_lt_of_le (by norm_num) (s10t_Jpos R n0 hx).1
    have e : H x - 500*x^2 = log (x^3) + log (s10t_K i1 i0 x) - log (f0 - f1*x + f2*x^2)
        + log (s10t_J i1 i0 f0 f1 f2 j n x) + (s10t_Phi n x - s10t_gex x) := by
      simp only [hH, log_pow]; push_cast; ring
    rw [e, exp_add, exp_add, exp_sub, exp_add, exp_log (pow_pos x0' 3), exp_log K, exp_log F, exp_log J]
    unfold s10t_Pn
    rw [hM]; have := α0.ne'; have := F.ne'; field_simp <;> ring
  have x01 : x0 ≤ x1 := hq.1.trans hq.2
  have m0 : x0 ∈ Icc lo 0.418 := ⟨h0, x01.trans h1⟩
  have m1 : x1 ∈ Icc lo 0.418 := ⟨h0.trans x01, h1⟩
  have mq : q ∈ Icc lo 0.418 := ⟨h0.trans hq.1, hq.2.trans h1⟩
  have h0' : 0 ≤ h := le_trans (by linarith) xh
  obtain ⟨t, s, t0, s0, ts, eq⟩ : ∃ t s : ℝ, 0 ≤ t ∧ 0 ≤ s ∧ t + s = 1 ∧ t * x0 + s * x1 = q := by
    have : q ∈ segment ℝ x0 x1 := by rw [segment_eq_Icc x01]; exact hq
    obtain ⟨t, s, t0, s0, ts, e⟩ := this
    exact ⟨t, s, t0, s0, ts, by simpa using e⟩
  have c := cv.2 m0 m1 t0 s0 ts
  simp only [smul_eq_mul] at c
  rw [eq] at c
  have quad : t * x0^2 + s * x1^2 - q^2 ≤ h^2/4 := by
    have es : s = 1 - t := by linarith
    have e : t * x0^2 + s * x1^2 - q^2 = t * (1-t) * (x1 - x0)^2 := by rw [← eq, es]; ring
    have d : (x1 - x0)^2 ≤ h^2 := pow_le_pow_left₀ (by linarith) xh 2
    have a : t * (1-t) ≤ 1/4 := by nlinarith only [sq_nonneg (t - 1/2)]
    have := mul_le_mul a d (sq_nonneg _) (by norm_num : (0:ℝ) ≤ 1/4)
    rw [e]; linarith
  have L : ∀ x ∈ Icc lo 0.418, s10t_Pn i1 i0 f0 f1 f2 j α n x ≤ β → H x - 500*x^2 ≤ log (β/M) := by
    intro x hx hP
    rw [eP x hx] at hP
    rw [le_log_iff_exp_le (div_pos β0 M0), le_div_iff₀ M0]
    linarith [mul_comm M (exp (H x - 500*x^2))]
  have a := mul_le_mul_of_nonneg_left (L x0 m0 P0) t0
  have b := mul_le_mul_of_nonneg_left (L x1 m1 P1) s0
  have e1 : t * log (β/M) + s * log (β/M) = log (β/M) := by rw [← add_mul, ts, one_mul]
  have main : H q - 500*q^2 ≤ log (β/M) + 125*h^2 := by
    linarith only [a, b, c, quad, e1]
  rw [eP q mq]
  refine lt_of_le_of_lt ?_ small
  have := mul_le_mul_of_nonneg_left (exp_le_exp.2 main) M0.le
  refine this.trans (le_of_eq ?_)
  rw [exp_add, exp_log (div_pos β0 M0)]
  have := M0.ne'; field_simp <;> ring

end
end Smol1
