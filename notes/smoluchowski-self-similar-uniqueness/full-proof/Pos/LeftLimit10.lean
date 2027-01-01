import Pos.LeftLimit11
/-! UNCOMPILED DRAFT. The scalar contradiction of CONTINUATION-SHORT 3 (from `α ≤ V` and the `T₀` identity). -/
open MeasureTheory Set Filter Topology Real
namespace Smol1
noncomputable section

lemma pw_tangent {x c : ℝ} (x0 : 0 < x) : 1 + c * log x ≤ x ^ c := by
  rw [rpow_def_of_pos x0, mul_comm c]
  have := add_one_le_exp (log x * c); linarith

/-- `(1+X)^r - 1 ≥ rX/(1+κX)` -/
lemma pw_bern {r κ X : ℝ} (r0 : 0 ≤ r) (k0 : 0 ≤ κ) (k1 : κ ≤ 1) (rk : 1 - 2 * κ ≤ r) (X0 : 0 ≤ X) :
    r * X / (1 + κ * X) ≤ (1 + X) ^ r - 1 := by
  set h : ℝ → ℝ := fun X => (1 + X) ^ r - 1 - r * X / (1 + κ * X) with hh
  have d : ∀ x, 0 ≤ x → HasDerivAt h (r * (1 + x) ^ (r - 1) - r / (1 + κ * x) ^ 2) x := by
    intro x x0
    have p : (1:ℝ) + x ≠ 0 := by positivity
    have p' : (1:ℝ) + κ * x ≠ 0 := by positivity
    have A := (((hasDerivAt_id x).const_add 1).rpow_const (p := r) (Or.inl p)).sub_const 1
    have B := ((hasDerivAt_id x).const_mul r).div (((hasDerivAt_id x).const_mul κ).const_add 1) p'
    refine (A.sub B).congr_deriv ?_
    simp only [id_eq]
    field_simp
    ring
  have mono : MonotoneOn h (Ici 0) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici 0)
      (fun x hx => (d x hx).continuousAt.continuousWithinAt)
      (fun x hx => (d x (interior_subset (s := Ici (0:ℝ)) hx)).hasDerivWithinAt) (fun x hx => ?_)
    have x0 : (0:ℝ) ≤ x := interior_subset (s := Ici (0:ℝ)) hx
    have p : (1:ℝ) ≤ 1 + x := by linarith
    have p' : (0:ℝ) < 1 + κ * x := by positivity
    have B : (1 + x) ^ κ ≤ 1 + κ * x :=
      rpow_one_add_le_one_add_mul_self (by linarith) k0 k1
    have C : ((1 + κ * x) ^ 2)⁻¹ ≤ (1 + x) ^ (r - 1) := by
      refine le_trans ?_ (rpow_le_rpow_of_exponent_le p (show -(2 * κ) ≤ r - 1 by linarith))
      rw [rpow_neg (by linarith)]
      refine inv_anti₀ (rpow_pos_of_pos (by linarith) _) ?_
      rw [mul_comm, rpow_mul (by linarith), rpow_two]
      exact pow_le_pow_left₀ (rpow_nonneg (by linarith) _) B 2
    have := mul_le_mul_of_nonneg_left C r0
    rw [div_eq_mul_inv]; linarith
  have := mono self_mem_Ici X0 X0
  have z : h 0 = 0 := by simp [hh]
  rw [z] at this
  simp only [hh] at this
  linarith

lemma pw_C {S U D s : ℝ} (S1 : 1 < S) (S3 : S < 3) (U0 : 0 ≤ U) (Ub : U ≤ 4 * (S + 2) / ((S + 1) * (S + 3)))
    (Ss : S - (1 + s) ≤ (S - 1) / 2) (D0 : (5 - S) / 18 ≤ D) : 1/3 < (1 + s - S) * U + S * (S + 1) * D := by
  have h1 : 0 < S + 1 := by linarith
  have h3 : 0 < S + 3 := by linarith
  have A : (S - (1 + s)) * U ≤ (S - 1) / 2 * (4 * (S + 2) / ((S + 1) * (S + 3))) :=
    mul_le_mul Ss Ub U0 (by linarith)
  have B := mul_le_mul_of_nonneg_left D0 (show 0 ≤ S * (S + 1) from mul_nonneg (by linarith) h1.le)
  have e : S * (S + 1) * ((5 - S) / 18) - (S - 1) / 2 * (4 * (S + 2) / ((S + 1) * (S + 3))) - 1/3
      = (16 - 16 * (S-1) + 34 * (S-1) ^ 2 + 8 * (S-1) ^ 3 - 5 * (S-1) ^ 4 - (S-1) ^ 5)
        / (18 * ((S + 1) * (S + 3))) := by
    have h1' : S + 1 ≠ 0 := h1.ne'
    have h3' : S + 3 ≠ 0 := h3.ne'
    field_simp
    ring
  have num : 0 < 16 - 16 * (S-1) + 34 * (S-1) ^ 2 + 8 * (S-1) ^ 3 - 5 * (S-1) ^ 4 - (S-1) ^ 5 := by
    have x0 : 0 ≤ S - 1 := by linarith
    have x2 : S - 1 ≤ 2 := by linarith
    generalize S - 1 = x at x0 x2 ⊢
    have y := sub_nonneg.2 x2
    have w : 0 ≤ x ^ 2 * (28 + 8 * x - 5 * x ^ 2 - x ^ 3) := by
      refine mul_nonneg (sq_nonneg _) ?_
      nlinarith only [x0, x2, mul_nonneg x0 y, mul_nonneg (mul_nonneg x0 x0) y]
    nlinarith only [w, sq_nonneg (x - 4/3), sq_nonneg x]
  have := div_pos num (show 0 < 18 * ((S + 1) * (S + 3)) by positivity)
  linarith only [e, this, A, B]

set_option maxHeartbeats 400000 in
/-- inequality (4) and the two bounds that contradict it -/
lemma pw_num {a b s Z Za Zb D : ℝ} (b0 : 0 < b) (ba : b < a) (hl : a + b < 1) (s0 : 1 - 3 * (a + b) / 4 < s) (s1 : s < 1)
    (Z0 : 0 < Z) (Zab : Zb ≤ Za) (Zb0 : 0 ≤ Zb) (D0 : (5 - (2 * s + (a + b))) / 18 ≤ D)
    (TZ : (a + b) * Z / (2 * (1 + (8 * s - 2) / (9 * s) * (s * Z))) ≤ (Za + Zb) / Z)
    (ineq : (s - 1) * Z ^ 2
      + Z * ((1 + s - (2 * s + (a + b))) * (1 / (1 + s + a) + 1 / (1 + s + b))
        + (2 * s + (a + b)) * (2 * s + (a + b) + 1) * D)
      + s * Z * (Za + Zb) + (1 + s) * (1 / (1 + s + a) * Zb + 1 / (1 + s + b) * Za)
      + (1 + s) * Za * Zb + (1 + s) * D ≤ 0) : False := by
  have s4 : 1/4 < s := by linarith
  have a1 : a < 1 := by linarith
  set l := a + b with hld
  set S := 2 * s + l with hS
  set U := 1 / (1 + s + a) + 1 / (1 + s + b) with hU
  have S1 : 1 < S := by rw [hS]; linarith
  have S3 : S < 3 := by rw [hS]; linarith
  have D00 : 0 ≤ D := le_trans (by linarith) D0
  have pa : 0 < 1 + s + a := by linarith
  have pb : 0 < 1 + s + b := by linarith
  -- U ≤ 4(S+2)/((S+1)(S+3))
  have Ub : U ≤ 4 * (S + 2) / ((S + 1) * (S + 3)) := by
    have e : U = (S + 2) / ((1 + s + a) * (1 + s + b)) := by
      rw [hU, hS, hld]; field_simp; ring
    have pr : (S + 1) * (S + 3) ≤ 4 * ((1 + s + a) * (1 + s + b)) := by
      rw [hS, hld]
      nlinarith only [mul_nonneg (show 0 ≤ 1 - (a - b) by linarith only [ba, hl, b0]) (show 0 ≤ 1 + (a - b) by linarith only [ba])]
    rw [e, div_le_div_iff₀ (by positivity) (by nlinarith)]
    have := mul_le_mul_of_nonneg_left pr (show 0 ≤ S + 2 by linarith)
    linarith
  have U0 : 0 < U := by rw [hU]; positivity
  have Cs : 1/3 < (1 + s - S) * U + S * (S + 1) * D :=
    pw_C S1 S3 U0.le Ub (show S - (1 + s) ≤ (S - 1) / 2 by rw [hS]; linarith only [hl]) D0
  set T := (Za + Zb) / Z with hT
  have TZ' : Za + Zb = T * Z := by rw [hT]; field_simp
  have T0 : 0 ≤ T := div_nonneg (by linarith) Z0.le
  -- the weighted excess
  have W : 5/7 * (Za + Zb) ≤ (1 + s) * (1 / (1 + s + a) * Zb + 1 / (1 + s + b) * Za) := by
    have o : 1 / (1 + s + a) ≤ 1 / (1 + s + b) := one_div_le_one_div_of_le pb (by linarith)
    have cheb : U / 2 * (Za + Zb) ≤ 1 / (1 + s + a) * Zb + 1 / (1 + s + b) * Za := by
      rw [hU]
      nlinarith [mul_nonneg (sub_nonneg.2 o) (sub_nonneg.2 Zab)]
    have avg : 5/7 ≤ (1 + s) * (U / 2) := by
      have c : 2 / (1 + s + l / 2) ≤ U := by
        have e : U = (S + 2) / ((1 + s + a) * (1 + s + b)) := by
          rw [hU, hS, hld]; field_simp; ring
        have m : 0 < 1 + s + l / 2 := by rw [hld]; linarith
        rw [e, div_le_div_iff₀ m (by positivity), hS, hld]
        nlinarith only [sq_nonneg (a - b)]
      have d : 5/7 ≤ (1 + s) * (1 / (1 + s + l / 2)) := by
        rw [mul_one_div, le_div_iff₀ (by rw [hld]; linarith)]
        linarith
      have e2 : 2 / (1 + s + l / 2) = 2 * (1 / (1 + s + l / 2)) := by ring
      have := mul_le_mul_of_nonneg_left (show 1 / (1 + s + l / 2) ≤ U / 2 by linarith)
        (show 0 ≤ 1 + s by linarith)
      linarith
    have h1 := mul_le_mul_of_nonneg_right avg (show 0 ≤ Za + Zb by linarith)
    have h2 := mul_le_mul_of_nonneg_left cheb (show 0 ≤ 1 + s by linarith)
    linarith
  -- (4)
  have four : (1 + s - S) * U + S * (S + 1) * D ≤ (1 - s) * Z - (s * Z + 5/7) * T := by
    have x1 : 0 ≤ (1 + s) * Za * Zb := by
      have : 0 ≤ Za := Zb0.trans Zab
      positivity
    have x2 : 0 ≤ (1 + s) * D := mul_nonneg (by linarith) D00
    have : Z * ((1 + s - S) * U + S * (S + 1) * D) ≤ Z * ((1 - s) * Z - (s * Z + 5/7) * T) := by
      have e1 : s * Z * (Za + Zb) = s * Z * (T * Z) := by rw [TZ']
      have e2 : 5/7 * (Za + Zb) = 5/7 * (T * Z) := by rw [TZ']
      nlinarith
    exact le_of_mul_le_mul_left this Z0
  set κ := (8 * s - 2) / (9 * s) with hκ
  set z := s * Z with hz
  have z0 : 0 < z := mul_pos (by linarith) Z0
  have κ0 : 0 ≤ κ := div_nonneg (by linarith) (by linarith)
  set t := (1 - s) / s with ht
  have t0 : 0 ≤ t := div_nonneg (by linarith) (by linarith)
  have tz : t * z = (1 - s) * Z := by
    have : s ≠ 0 := by linarith
    rw [ht, hz]; field_simp
  have den : 0 < 1 + κ * z := by positivity
  have bound : (1 - s) * Z - (z + 5/7) * T ≤ 1/3 := by
    have m1 := mul_le_mul_of_nonneg_left TZ (show 0 ≤ z + 5/7 by linarith)
    have lam : 4 * (1 - s) ≤ 3 * l := by linarith
    have m2 : 2/3 * ((1 - s) * Z) * (z + 5/7) ≤ l * Z / 2 * (z + 5/7) := by
      refine mul_le_mul_of_nonneg_right ?_ (by linarith)
      have := mul_le_mul_of_nonneg_right lam Z0.le
      linarith
    have e : l * Z / (2 * (1 + κ * z)) = l * Z / 2 / (1 + κ * z) := by rw [div_div]
    have m3 : 2/3 * (t * z) * (z + 5/7) / (1 + κ * z) ≤ (z + 5/7) * T := by
      refine le_trans ?_ m1
      rw [e, ← mul_div_assoc, tz]
      refine div_le_div_of_nonneg_right ?_ den.le
      linarith
    have k : (2:ℝ)/3 - κ = 2 * t / 9 := by
      have : s ≠ 0 := by linarith
      rw [hκ, ht]; field_simp; ring
    have m4 : t * z - 2/3 * (t * z) * (z + 5/7) / (1 + κ * z) ≤ 1/3 := by
      rw [sub_le_iff_le_add, ← sub_le_iff_le_add', le_div_iff₀ den]
      have kk : κ = 2/3 - 2 * t / 9 := by linarith
      rw [kk]
      have w0 : 0 ≤ t * z := mul_nonneg t0 z0.le
      nlinarith [sq_nonneg (t * z - 33/28)]
    rw [← tz]
    rw [← tz] at *
    linarith
  linarith

set_option maxHeartbeats 400000 in
lemma pw_tub {D0 L s j : ℝ} {φ : ℝ → ℝ} (D00 : 0 < D0) (L1 : 1 < L)
    (high : ∀ x ∈ Ioi (1:ℝ), 0 ≤ φ x ∧ φ x ≤ D0 * x ^ (s - 1)) (i0 : IntegrableOn φ (Ioi 1))
    (mass : ∫ x in Ioc 1 L, D0 * x ^ (s - 1) = ∫ x in Ioi 1, φ x) (j0 : 0 ≤ j)
    (ij : IntegrableOn (fun x => x ^ j * φ x) (Ioi 1)) :
    D0 * (∫ x in Ioc 1 L, x ^ j * x ^ (s - 1)) ≤ ∫ x in Ioi 1, x ^ j * φ x := by
  set ψ : ℝ → ℝ := fun x => D0 * x ^ (s - 1) with hψ
  set T0 := ∫ x in Ioi 1, φ x with hT0
  have L0 : (0:ℝ) < L := by linarith only [L1]
  have iP : ∀ c : ℝ, IntervalIntegrable (fun x : ℝ => x ^ c) volume 1 L := fun c =>
    intervalIntegral.intervalIntegrable_rpow (Or.inr (by
      rw [uIcc_of_le L1.le]; exact fun h => by linarith [h.1]))
  have Ic : ∀ c : ℝ, IntegrableOn (fun x : ℝ => x ^ c) (Ioc 1 L) := fun c =>
    (intervalIntegrable_iff_integrableOn_Ioc_of_le L1.le).1 (iP c)
  have intP : ∀ c : ℝ, c ≠ -1 → ∫ x in Ioc 1 L, x ^ c = (L ^ (c + 1) - 1) / (c + 1) := by
    intro c hc
    rw [← intervalIntegral.integral_of_le L1.le, integral_rpow (Or.inr ⟨hc, by
      rw [uIcc_of_le L1.le]; exact fun h => by linarith [h.1]⟩), one_rpow]
  have iPj : ∀ j : ℝ, IntegrableOn (fun x : ℝ => x ^ j * x ^ (s - 1)) (Ioc 1 L) := fun j =>
    (Ic (j + (s - 1))).congr_fun (fun x hx => rpow_add (lt_trans one_pos hx.1) _ _) measurableSet_Ioc
  have iψ : IntegrableOn (fun x => (Ioc 1 L).indicator ψ x) (Ioi 1) :=
    (IntegrableOn.integrable_indicator (f := fun x : ℝ => D0 * x ^ (s - 1))
      ((Ic (s - 1)).const_mul D0) measurableSet_Ioc).integrableOn
  have iψj : IntegrableOn (fun x => (Ioc 1 L).indicator (fun x => D0 * (x ^ j * x ^ (s - 1))) x) (Ioi 1) :=
    (IntegrableOn.integrable_indicator (f := fun x : ℝ => D0 * (x ^ j * x ^ (s - 1)))
      ((iPj j).const_mul D0) measurableSet_Ioc).integrableOn

  have sub : Ioi (1:ℝ) ∩ Ioc 1 L = Ioc 1 L := inter_eq_right.2 Ioc_subset_Ioi_self
  have e1 : ∫ x in Ioi 1, (Ioc 1 L).indicator ψ x = T0 := by
    rw [setIntegral_indicator measurableSet_Ioc, sub]; exact mass
  have e2 : ∫ x in Ioi 1, (Ioc 1 L).indicator (fun x => D0 * (x ^ j * x ^ (s - 1))) x
      = D0 * ∫ x in Ioc 1 L, x ^ j * x ^ (s - 1) := by
    rw [setIntegral_indicator measurableSet_Ioc, sub, integral_const_mul]
  have i1 : IntegrableOn (fun x => x ^ j * φ x - (Ioc 1 L).indicator (fun x => D0 * (x ^ j * x ^ (s - 1))) x)
      (Ioi 1) := ij.sub iψj
  have i2 : IntegrableOn (fun x => L ^ j * (φ x - (Ioc 1 L).indicator ψ x)) (Ioi 1) :=
    (i0.sub iψ).const_mul _
  have key : ∫ x in Ioi 1, L ^ j * (φ x - (Ioc 1 L).indicator ψ x) ≤
      ∫ x in Ioi 1, (x ^ j * φ x - (Ioc 1 L).indicator (fun x => D0 * (x ^ j * x ^ (s - 1))) x) := by
    refine setIntegral_mono_on i2 i1 measurableSet_Ioi fun x hx => ?_
    have x0 : (0:ℝ) < x := lt_trans one_pos hx
    by_cases c : x ∈ Ioc 1 L
    · rw [indicator_of_mem c, indicator_of_mem c]
      have m := rpow_le_rpow x0.le c.2 j0
      have := mul_nonneg (sub_nonneg.2 m) (sub_nonneg.2 (high x hx).2)
      simp only [hψ]
      nlinarith
    · rw [indicator_of_notMem c, indicator_of_notMem c, sub_zero, sub_zero]
      have : L ≤ x := by
        by_contra d
        exact c ⟨hx, (not_le.1 d).le⟩
      exact mul_le_mul_of_nonneg_right (rpow_le_rpow L0.le this j0) (high x hx).1
  rw [integral_const_mul, integral_sub i0 iψ, integral_sub ij iψj, e1, e2, ← hT0, sub_self, mul_zero] at key
  linarith
set_option maxHeartbeats 400000 in
lemma pw_T {a b s Z L Za Zb κ : ℝ} (b0 : 0 < b) (ba : b < a) (s0 : 1 - 3 * (a + b) / 4 < s) (s1 : s < 1) (Z0 : 0 < Z)
    (L1 : 1 < L) (Ls : L ^ s = 1 + s * Z) (Zs : ∫ x in Ioc 1 L, x ^ (s - 1) = Z)
    (Ea : (∫ x in Ioc 1 L, x ^ a * x ^ (s - 1)) = Z + Za) (Eb : (∫ x in Ioc 1 L, x ^ b * x ^ (s - 1)) = Z + Zb)
    (κ0 : 0 ≤ κ) (hκ : κ = (8 * s - 2) / (9 * s)) (hl : a + b < 1) :
    (a + b) * Z / (2 * (1 + κ * (s * Z))) ≤ (Za + Zb) / Z := by
  have s4 : 1/4 < s := by linarith only [s0, hl]
  have s00 : 0 < s := by linarith only [s4]
  have L0 : (0:ℝ) < L := by linarith only [L1]
  have iP : ∀ c : ℝ, IntervalIntegrable (fun x : ℝ => x ^ c) volume 1 L := fun c =>
    intervalIntegral.intervalIntegrable_rpow (Or.inr (by
      rw [uIcc_of_le L1.le]; exact fun h => by linarith [h.1]))
  have Ic : ∀ c : ℝ, IntegrableOn (fun x : ℝ => x ^ c) (Ioc 1 L) := fun c =>
    (intervalIntegrable_iff_integrableOn_Ioc_of_le L1.le).1 (iP c)
  have intP : ∀ c : ℝ, c ≠ -1 → ∫ x in Ioc 1 L, x ^ c = (L ^ (c + 1) - 1) / (c + 1) := by
    intro c hc
    rw [← intervalIntegral.integral_of_le L1.le, integral_rpow (Or.inr ⟨hc, by
      rw [uIcc_of_le L1.le]; exact fun h => by linarith [h.1]⟩), one_rpow]
  have iPj : ∀ j : ℝ, IntegrableOn (fun x : ℝ => x ^ j * x ^ (s - 1)) (Ioc 1 L) := fun j =>
    (Ic (j + (s - 1))).congr_fun (fun x hx => rpow_add (lt_trans one_pos hx.1) _ _) measurableSet_Ioc
  have den : 0 < 1 + κ * (s * Z) := by positivity
  have κ1 : κ ≤ 1 := by rw [hκ, div_le_one (by linarith)]; linarith
  set r := (a + b) / (2 * s) with hr
  have r0 : 0 ≤ r := div_nonneg (by linarith) (by linarith)
  have rk : 1 - 2 * κ ≤ r := by
    have e : 1 - 2 * κ = (4 - 7 * s) / (9 * s) := by
      have : s ≠ 0 := s00.ne'
      rw [hκ]; field_simp; ring
    rw [e, hr, div_le_div_iff₀ (by linarith) (by linarith)]
    nlinarith
  set cst := (a + b) / (1 + κ * (s * Z)) with hcst
  have pt : ∀ x ∈ Ioc 1 L, cst * ((x ^ s * x ^ (s - 1) - x ^ (s - 1)) / s)
      ≤ x ^ a * x ^ (s - 1) + x ^ b * x ^ (s - 1) - 2 * x ^ (s - 1) := by
    intro x hx
    have x0 : (0:ℝ) < x := lt_trans one_pos hx.1
    set X := x ^ s - 1 with hX
    have X0 : 0 ≤ X := by have := one_le_rpow hx.1.le s00.le; linarith
    have XZ : X ≤ s * Z := by
      have := rpow_le_rpow x0.le hx.2 s00.le
      rw [Ls] at this; linarith
    have amgm : 2 * x ^ ((a + b) / 2) ≤ x ^ a + x ^ b := by
      have h1 : x ^ ((a + b) / 2) = x ^ (a / 2) * x ^ (b / 2) := by rw [← rpow_add x0]; ring_nf
      have h2 : ∀ c : ℝ, x ^ c = x ^ (c / 2) * x ^ (c / 2) := fun c => by rw [← rpow_add x0]; ring_nf
      rw [h1, h2 a, h2 b]
      nlinarith only [sq_nonneg (x ^ (a / 2) - x ^ (b / 2))]
    have B := pw_bern r0 κ0 κ1 rk X0
    have e : (1 + X) ^ r = x ^ ((a + b) / 2) := by
      rw [hX, add_sub_cancel, ← rpow_mul x0.le, hr]; congr 1; field_simp
    rw [e] at B
    have C : r * X / (1 + κ * (s * Z)) ≤ r * X / (1 + κ * X) :=
      div_le_div_of_nonneg_left (mul_nonneg r0 X0) (by positivity)
        (by have := mul_le_mul_of_nonneg_left XZ κ0; linarith)
    have D : cst * (X / s) = 2 * (r * X / (1 + κ * (s * Z))) := by
      have : s ≠ 0 := s00.ne'
      have := den.ne'
      rw [hcst, hr]; field_simp
    have E : (x ^ s * x ^ (s - 1) - x ^ (s - 1)) / s = X / s * x ^ (s - 1) := by
      rw [hX]; ring
    have F : cst * (X / s) ≤ x ^ a + x ^ b - 2 := by rw [D]; linarith
    have := mul_le_mul_of_nonneg_right F (rpow_nonneg x0.le (s - 1))
    rw [E]; nlinarith
  have iS : IntegrableOn (fun x : ℝ => x ^ s * x ^ (s - 1)) (Ioc 1 L) := iPj s
  have iL : IntegrableOn (fun x : ℝ => cst * ((x ^ s * x ^ (s - 1) - x ^ (s - 1)) / s)) (Ioc 1 L) :=
    ((iS.sub (Ic (s - 1))).div_const s).const_mul cst
  have iab : IntegrableOn (fun x : ℝ => x ^ a * x ^ (s - 1) + x ^ b * x ^ (s - 1)) (Ioc 1 L) :=
    (iPj a).add (iPj b)
  have i2 : IntegrableOn (fun x : ℝ => 2 * x ^ (s - 1)) (Ioc 1 L) := (Ic (s - 1)).const_mul 2
  have iR : IntegrableOn (fun x : ℝ => x ^ a * x ^ (s - 1) + x ^ b * x ^ (s - 1) - 2 * x ^ (s - 1)) (Ioc 1 L) :=
    iab.sub i2
  have M := setIntegral_mono_on iL iR measurableSet_Ioc pt
  have v2 : ∫ x in Ioc 1 L, x ^ s * x ^ (s - 1) = ((1 + s * Z) ^ 2 - 1) / (2 * s) := by
    have : ∫ x in Ioc 1 L, x ^ s * x ^ (s - 1) = ∫ x in Ioc 1 L, x ^ (2 * s - 1) :=
      setIntegral_congr_fun measurableSet_Ioc fun x hx => by
        rw [← rpow_add (lt_trans one_pos hx.1)]; ring_nf
    rw [this, intP _ (by intro c; linarith), show 2 * s - 1 + 1 = s * 2 by ring, rpow_mul L0.le, Ls, rpow_two,
      mul_comm s 2]
  have lhs : ∫ x in Ioc 1 L, cst * ((x ^ s * x ^ (s - 1) - x ^ (s - 1)) / s) = cst * (Z ^ 2 / 2) := by
    rw [integral_const_mul, integral_div, integral_sub iS (Ic (s - 1)), v2, Zs]
    have : s ≠ 0 := s00.ne'
    field_simp
    ring
  rw [lhs, integral_sub iab i2, integral_add (iPj a) (iPj b), integral_const_mul, Zs, Ea, Eb] at M
  rw [le_div_iff₀ Z0]
  have e : (a + b) * Z / (2 * (1 + κ * (s * Z))) * Z = cst * (Z ^ 2 / 2) := by
    have := den.ne'
    rw [hcst]; field_simp
  linarith
set_option maxHeartbeats 400000 in
lemma pw_contra {a b s D0 : ℝ} {φ : ℝ → ℝ} (b0 : 0 < b) (ba : b < a) (hl : a + b < 1) (s0 : 1 - 3 * (a + b) / 4 < s)
    (D00 : 0 < D0) (mφ : Measurable φ)
    (low : ∀ x ∈ Ioo (0:ℝ) 1, D0 * x ^ (s - 1) ≤ φ x) (high : ∀ x ∈ Ioi (1:ℝ), 0 ≤ φ x ∧ φ x ≤ D0 * x ^ (s - 1))
    (i0 : IntegrableOn φ (Ioi 1)) (ia : IntegrableOn (fun x => x ^ a * φ x) (Ioi 1))
    (ib : IntegrableOn (fun x => x ^ b * φ x) (Ioi 1))
    (ja : IntegrableOn (fun x => x ^ (1 + a) * φ x) (Ioo 0 1)) (jb : IntegrableOn (fun x => x ^ (1 + b) * φ x) (Ioo 0 1))
    (V : 1 + s ≤ (∫ x in Ioi 1, x ^ a * φ x) + (∫ x in Ioi 1, x ^ b * φ x)
      + (∫ x in Ioo 0 1, x ^ b * φ x * (1 - (1 - x) ^ (s + a)))
      + (∫ x in Ioo 0 1, x ^ a * φ x * (1 - (1 - x) ^ (s + b))))
    (T : ∫ x in Ioi 1, φ x = (∫ x in Ioi 1, x ^ a * φ x) * (∫ x in Ioi 1, x ^ b * φ x)
      + (∫ x in Ioo 0 1, x ^ (1 + a) * φ x) * (∫ x in Ioi 1, x ^ b * φ x)
      + (∫ x in Ioo 0 1, x ^ (1 + b) * φ x) * (∫ x in Ioi 1, x ^ a * φ x)
      + ∫ p in Ioo (0:ℝ) 1 ×ˢ Ioo (0:ℝ) 1, p.1 ^ a * p.2 ^ b * (φ p.1 * φ p.2) * max (p.1 + p.2 - 1) 0) : False := by
  have a0 : 0 < a := b0.trans ba
  have a1 : a < 1 := by linarith
  have b1 : b < 1 := by linarith
  have s4 : 1/4 < s := by linarith
  set Ta := ∫ x in Ioi 1, x ^ a * φ x with hTa
  set Tb := ∫ x in Ioi 1, x ^ b * φ x with hTb
  set T0 := ∫ x in Ioi 1, φ x with hT0
  set Ua := ∫ x in Ioo 0 1, x ^ (1 + a) * φ x with hUa
  set Ub := ∫ x in Ioo 0 1, x ^ (1 + b) * φ x with hUb
  set D2 := ∫ p in Ioo (0:ℝ) 1 ×ˢ Ioo (0:ℝ) 1, p.1 ^ a * p.2 ^ b * (φ p.1 * φ p.2) * max (p.1 + p.2 - 1) 0 with hD2
  have nn : ∀ x ∈ Ioo (0:ℝ) 1, 0 ≤ φ x := fun x hx =>
    le_trans (mul_nonneg D00.le (rpow_nonneg hx.1.le _)) (low x hx)
  have pos : ∀ x ∈ Ioo (0:ℝ) 1, 0 < φ x := fun x hx =>
    lt_of_lt_of_le (mul_pos D00 (rpow_pos_of_pos hx.1 _)) (low x hx)
  -- moments below one
  have iUa := ja
  have iUb := jb
  have xym : ∀ p ∈ Ioo (0:ℝ) 1 ×ˢ Ioo (0:ℝ) 1,
      ‖p.1 ^ a * p.2 ^ b * (φ p.1 * φ p.2) * max (p.1 + p.2 - 1) 0‖
        ≤ (p.1 ^ (1 + a) * φ p.1) * (p.2 ^ (1 + b) * φ p.2) := by
    intro p hp
    have := nn _ hp.1
    have := nn _ hp.2
    have := rpow_nonneg hp.1.1.le a
    have := rpow_nonneg hp.2.1.le b
    rw [Real.norm_of_nonneg (by positivity), rpow_add hp.1.1, rpow_add hp.2.1, rpow_one, rpow_one]
    have m : max (p.1 + p.2 - 1) 0 ≤ p.1 * p.2 :=
      max_le (by nlinarith only [mul_nonneg (sub_nonneg.2 hp.1.2.le) (sub_nonneg.2 hp.2.2.le)])
        (mul_nonneg hp.1.1.le hp.2.1.le)
    exact (mul_le_mul_of_nonneg_left m (by positivity)).trans_eq (by ring)
  have iPr : IntegrableOn (fun p : ℝ × ℝ => (p.1 ^ (1 + a) * φ p.1) * (p.2 ^ (1 + b) * φ p.2))
      (Ioo (0:ℝ) 1 ×ˢ Ioo (0:ℝ) 1) := by
    rw [IntegrableOn, Measure.volume_eq_prod, ← Measure.prod_restrict]
    exact ja.mul_prod jb
  have Upos : ∀ j : ℝ, IntegrableOn (fun x => x ^ (1 + j) * φ x) (Ioo 0 1) →
      0 < ∫ x in Ioo 0 1, x ^ (1 + j) * φ x := by
    intro j i
    rw [setIntegral_pos_iff_support_of_nonneg_ae ((ae_restrict_iff' measurableSet_Ioo).2
      (ae_of_all _ fun x hx => mul_nonneg (rpow_nonneg hx.1.le _) (nn x hx))) i]
    have sub : Ioo (0:ℝ) 1 ⊆ Function.support (fun x => x ^ (1 + j) * φ x) ∩ Ioo 0 1 := fun x hx =>
      ⟨(mul_pos (rpow_pos_of_pos hx.1 _) (pos x hx)).ne', hx⟩
    exact lt_of_lt_of_le (by simp) (measure_mono sub)
  have Ua0 : 0 < Ua := Upos a iUa
  have Ub0 : 0 < Ub := Upos b iUb
  have D20 : 0 ≤ D2 := by
    refine setIntegral_nonneg (measurableSet_Ioo.prod measurableSet_Ioo) fun p hp => ?_
    have := nn _ hp.1
    have := nn _ hp.2
    have := rpow_nonneg hp.1.1.le a
    have := rpow_nonneg hp.2.1.le b
    positivity
  have T00 : 0 ≤ T0 := setIntegral_nonneg measurableSet_Ioi fun x hx => (high x hx).1
  have mono1 : ∀ j : ℝ, 0 ≤ j → IntegrableOn (fun x => x ^ j * φ x) (Ioi 1) →
      T0 ≤ ∫ x in Ioi 1, x ^ j * φ x := by
    intro j j0 i
    refine setIntegral_mono_on i0 i measurableSet_Ioi fun x hx => ?_
    exact le_mul_of_one_le_left (high x hx).1 (one_le_rpow (le_of_lt hx) j0)
  have TaT : T0 ≤ Ta := mono1 a a0.le ia
  have TbT : T0 ≤ Tb := mono1 b b0.le ib
  have TbTa : Tb ≤ Ta := setIntegral_mono_on ib ia measurableSet_Ioi fun x hx =>
    mul_le_mul_of_nonneg_right (rpow_le_rpow_of_exponent_le (le_of_lt hx) ba.le) (high x hx).1
  -- `T₀ > 0`
  have T0p : 0 < T0 := by
    refine lt_of_le_of_ne T00 fun z => ?_
    have z0 : ∀ᵐ x ∂volume.restrict (Ioi (1:ℝ)), φ x = 0 :=
      (setIntegral_eq_zero_iff_of_nonneg_ae ((ae_restrict_iff' measurableSet_Ioi).2
        (ae_of_all _ fun x hx => (high x hx).1)) i0).1 z.symm
    have zj : ∀ j : ℝ, ∫ x in Ioi 1, x ^ j * φ x = 0 := fun j =>
      integral_eq_zero_of_ae (by filter_upwards [z0] with x hx; simp [hx])
    have ea : Ta = 0 := zj a
    have eb : Tb = 0 := zj b
    have k : ∀ (i j : ℝ), 0 < i → i < 1 → IntegrableOn (fun x => x ^ j * φ x) (Ioo 0 1) →
        IntegrableOn (fun x => x ^ (1 + j) * φ x) (Ioo 0 1) → True := fun _ _ _ _ _ _ => trivial
    have D0z : D2 = 0 := by
      rw [ea, eb, ← z] at T
      linarith
    have : 0 < D2 := by
      have iD : IntegrableOn (fun p : ℝ × ℝ => p.1 ^ a * p.2 ^ b * (φ p.1 * φ p.2) * max (p.1 + p.2 - 1) 0)
          (Ioo (0:ℝ) 1 ×ˢ Ioo (0:ℝ) 1) := by
        exact iPr.mono' (Measurable.aestronglyMeasurable (by fun_prop))
          ((ae_restrict_iff' (measurableSet_Ioo.prod measurableSet_Ioo)).2 (ae_of_all _ xym))
      rw [hD2, setIntegral_pos_iff_support_of_nonneg_ae ((ae_restrict_iff'
        (measurableSet_Ioo.prod measurableSet_Ioo)).2 (ae_of_all _ fun p hp => by
          have := nn _ hp.1
          have := nn _ hp.2
          have := rpow_nonneg hp.1.1.le a
          have := rpow_nonneg hp.2.1.le b
          simp only [Pi.zero_apply]
          positivity)) iD]
      have sub : Ioo (1/2:ℝ) 1 ×ˢ Ioo (1/2:ℝ) 1 ⊆ Function.support (fun p : ℝ × ℝ =>
          p.1 ^ a * p.2 ^ b * (φ p.1 * φ p.2) * max (p.1 + p.2 - 1) 0) ∩ Ioo (0:ℝ) 1 ×ˢ Ioo (0:ℝ) 1 := by
        rintro p ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩
        have m1 : p.1 ∈ Ioo (0:ℝ) 1 := ⟨by linarith, h2⟩
        have m2 : p.2 ∈ Ioo (0:ℝ) 1 := ⟨by linarith, h4⟩
        have := pos _ m1
        have := pos _ m2
        have := rpow_pos_of_pos m1.1 a
        have := rpow_pos_of_pos m2.1 b
        have : 0 < max (p.1 + p.2 - 1) 0 := lt_max_of_lt_left (by linarith)
        refine ⟨?_, m1, m2⟩
        simp only [Function.mem_support]
        positivity
      refine lt_of_lt_of_le ?_ (measure_mono sub)
      rw [Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Ioo]
      norm_num
    linarith
  have Tap : 0 < Ta := lt_of_lt_of_le T0p TaT
  have Tbp : 0 < Tb := lt_of_lt_of_le T0p TbT
  -- the two parts of `V`
  have kb : ∀ i : ℝ, 0 < i → ∀ j : ℝ, IntegrableOn (fun x => x ^ (1 + j) * φ x) (Ioo 0 1) →
      IntegrableOn (fun x => x ^ j * φ x * (1 - (1 - x) ^ (s + i))) (Ioo 0 1) := by
    intro i i0' j ij
    refine (ij.const_mul (max 1 (s + i))).mono' (Measurable.aestronglyMeasurable (by fun_prop))
      ((ae_restrict_iff' measurableSet_Ioo).2 (ae_of_all _ fun x hx => ?_))
    have r0 : 0 ≤ 1 - x := by linarith only [hx.2]
    have r1 : 1 - x ≤ 1 := by linarith only [hx.1]
    have p1 := rpow_le_one r0 r1 (show 0 ≤ s + i by linarith only [s4, i0'])
    have v0 := mul_nonneg (rpow_nonneg hx.1.le j) (nn x hx)
    have B : 1 - (1 - x) ^ (s + i) ≤ max 1 (s + i) * x := by
      rcases le_total 1 (s + i) with c | c
      · have := one_add_mul_self_le_rpow_one_add (show -1 ≤ -x by linarith only [hx.2]) c
        rw [← sub_eq_add_neg] at this
        rw [max_eq_right c]; linarith only [this]
      · have := rpow_le_rpow_of_exponent_ge (show 0 < 1 - x by linarith only [hx.2]) r1 c
        rw [rpow_one] at this
        rw [max_eq_left c]; linarith only [this]
    rw [Real.norm_of_nonneg (mul_nonneg v0 (by linarith only [p1])), rpow_add hx.1, rpow_one]
    exact (mul_le_mul_of_nonneg_left B v0).trans_eq (by ring)
  rcases le_or_gt 1 s with s1 | s1
  · have bern : ∀ i : ℝ, 0 < i → ∀ j : ℝ,
        IntegrableOn (fun x => x ^ (1 + j) * φ x) (Ioo 0 1) →
        ∫ x in Ioo 0 1, x ^ j * φ x * (1 - (1 - x) ^ (s + i)) ≤ (s + i) * ∫ x in Ioo 0 1, x ^ (1 + j) * φ x := by
      intro i i0' j ij'
      rw [← integral_const_mul]
      refine setIntegral_mono_on (kb i i0' j ij') (ij'.const_mul _) measurableSet_Ioo fun x hx => ?_
      have B : 1 - (s + i) * x ≤ (1 - x) ^ (s + i) := by
        have := one_add_mul_self_le_rpow_one_add (show -1 ≤ -x by linarith [hx.2]) (show 1 ≤ s + i by linarith)
        rw [← sub_eq_add_neg] at this
        linarith
      have v0 := mul_nonneg (rpow_nonneg hx.1.le j) (nn x hx)
      have := mul_le_mul_of_nonneg_left (show 1 - (1 - x) ^ (s + i) ≤ (s + i) * x by linarith) v0
      rw [rpow_add hx.1, rpow_one]
      linarith
    have B1 := bern a a0 b iUb
    have B2 := bern b b0 a iUa
    have A : Ta + Ua + Ub ≤ 1 := by
      have : (Ta + Ua + Ub) * Tb ≤ 1 * Tb := by
        nlinarith [mul_le_mul_of_nonneg_left TbTa Ub0.le]
      exact le_of_mul_le_mul_right this Tbp
    have B : Tb + Ua + Ub ≤ 1 := by linarith
    have m := mul_le_mul_of_nonneg_left (show Ua + Ub ≤ 1 by linarith) (show 0 ≤ s - 1 by linarith)
    have x1 := mul_pos (show 0 < 1 - a by linarith) Ub0
    have x2 := mul_pos (show 0 < 1 - b by linarith) Ua0
    linarith
  -- `s < 1`: compare with the extremal profile
  set ψ : ℝ → ℝ := fun x => D0 * x ^ (s - 1) with hψ
  have s00 : 0 < s := by linarith
  have mψ : Measurable ψ := by fun_prop
  -- the choice of `L`
  set L := (1 + s * (T0 / D0)) ^ (1 / s) with hL
  have base : 1 < 1 + s * (T0 / D0) := by
    have := mul_pos s00 (div_pos T0p D00); linarith
  have L1 : 1 < L := one_lt_rpow base (by positivity)
  have Ls : L ^ s = 1 + s * (T0 / D0) := by
    rw [hL, ← rpow_mul (by linarith), one_div_mul_cancel s00.ne', rpow_one]
  set Z := T0 / D0 with hZ
  have Z0 : 0 < Z := div_pos T0p D00
  have L0 : (0:ℝ) < L := by linarith
  have iP : ∀ c : ℝ, IntervalIntegrable (fun x : ℝ => x ^ c) volume 1 L := fun c =>
    intervalIntegral.intervalIntegrable_rpow (Or.inr (by
      rw [uIcc_of_le L1.le]; exact fun h => by linarith [h.1]))
  have Ic : ∀ c : ℝ, IntegrableOn (fun x : ℝ => x ^ c) (Ioc 1 L) := fun c =>
    (intervalIntegrable_iff_integrableOn_Ioc_of_le L1.le).1 (iP c)
  have intP : ∀ c : ℝ, c ≠ -1 → ∫ x in Ioc 1 L, x ^ c = (L ^ (c + 1) - 1) / (c + 1) := by
    intro c hc
    rw [← intervalIntegral.integral_of_le L1.le, integral_rpow (Or.inr ⟨hc, by
      rw [uIcc_of_le L1.le]; exact fun h => by linarith [h.1]⟩), one_rpow]
  have Zs : ∫ x in Ioc 1 L, x ^ (s - 1) = Z := by
    rw [intP _ (by intro c; linarith), sub_add_cancel, Ls]; field_simp; ring
  set Za := (∫ x in Ioc 1 L, x ^ a * x ^ (s - 1)) - Z with hZa
  set Zb := (∫ x in Ioc 1 L, x ^ b * x ^ (s - 1)) - Z with hZb
  have iPj : ∀ j : ℝ, IntegrableOn (fun x : ℝ => x ^ j * x ^ (s - 1)) (Ioc 1 L) := fun j =>
    (Ic (j + (s - 1))).congr_fun (fun x hx => rpow_add (lt_trans one_pos hx.1) _ _) measurableSet_Ioc
  have tub : ∀ j : ℝ, 0 ≤ j → IntegrableOn (fun x => x ^ j * φ x) (Ioi 1) →
      D0 * (∫ x in Ioc 1 L, x ^ j * x ^ (s - 1)) ≤ ∫ x in Ioi 1, x ^ j * φ x := fun j j0 ij =>
    pw_tub (D0 := D0) (L := L) (s := s) (φ := φ) D00 L1 high i0 (show ∫ x in Ioc 1 L, D0 * x ^ (s - 1) = ∫ x in Ioi 1, φ x by
      rw [integral_const_mul, Zs, ← hT0, hZ]; field_simp) j0 ij
  have Ha := tub a a0.le ia
  have Hb := tub b b0.le ib
  have T0Z : T0 = D0 * Z := by rw [hZ]; field_simp
  have Ea : (∫ x in Ioc 1 L, x ^ a * x ^ (s - 1)) = Z + Za := by rw [hZa]; ring
  have Eb : (∫ x in Ioc 1 L, x ^ b * x ^ (s - 1)) = Z + Zb := by rw [hZb]; ring
  rw [Ea] at Ha
  rw [Eb] at Hb
  -- excesses
  have ord : ∀ j k : ℝ, j ≤ k → ∫ x in Ioc 1 L, x ^ j * x ^ (s - 1) ≤ ∫ x in Ioc 1 L, x ^ k * x ^ (s - 1) := by
    intro j k jk
    refine setIntegral_mono_on (iPj j) (iPj k) measurableSet_Ioc fun x hx => ?_
    exact mul_le_mul_of_nonneg_right (rpow_le_rpow_of_exponent_le hx.1.le jk)
      (rpow_nonneg (lt_trans one_pos hx.1).le _)
  have Zab : Zb ≤ Za := by rw [hZa, hZb]; linarith [ord b a ba.le]
  have Zb0 : 0 ≤ Zb := by
    have := ord 0 b b0.le
    simp only [rpow_zero, one_mul] at this
    rw [Zs] at this
    rw [hZb]; linarith
  -- lower bound of `T`
  set κ := (8 * s - 2) / (9 * s) with hκ
  have κ0 : 0 ≤ κ := div_nonneg (by linarith) (by linarith)
  have TZ : (a + b) * Z / (2 * (1 + κ * (s * Z))) ≤ (Za + Zb) / Z :=
    pw_T b0 ba s0 s1 Z0 L1 Ls Zs Ea Eb κ0 hκ hl
  -- the extremal values
  have I01 : ∀ c : ℝ, -1 < c → IntegrableOn (fun x : ℝ => x ^ c) (Ioo 0 1) := fun c hc =>
    (intervalIntegral.integrableOn_Ioo_rpow_iff one_pos).2 hc
  have V01 : ∀ c : ℝ, -1 < c → ∫ x in Ioo (0:ℝ) 1, x ^ c = 1 / (c + 1) := by
    intro c hc
    rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le zero_le_one,
      integral_rpow (Or.inl hc), one_rpow, zero_rpow (by linarith), sub_zero]
  have eU : ∀ j : ℝ, 0 < j → ∀ x ∈ Ioo (0:ℝ) 1, x ^ (1 + j) * ψ x = D0 * x ^ (s + j) := by
    intro j j0 x hx
    have : x ^ (s + j) = x ^ (1 + j) * x ^ (s - 1) := by rw [← rpow_add hx.1]; ring_nf
    simp only [hψ, this]; ring
  have Ulow : ∀ j : ℝ, 0 < j → IntegrableOn (fun x => x ^ (1 + j) * φ x) (Ioo 0 1) →
      D0 * (1 / (1 + s + j)) ≤ ∫ x in Ioo 0 1, x ^ (1 + j) * φ x := by
    intro j j0 i
    have e : ∫ x in Ioo (0:ℝ) 1, D0 * x ^ (s + j) = D0 * (1 / (1 + s + j)) := by
      rw [integral_const_mul, V01 _ (by linarith)]; ring_nf
    rw [← e]
    refine setIntegral_mono_on ((I01 _ (by linarith)).const_mul _) i measurableSet_Ioo fun x hx => ?_
    rw [← eU j j0 x hx]
    exact mul_le_mul_of_nonneg_left (low x hx) (rpow_nonneg hx.1.le _)
  have UaL := Ulow a a0 iUa
  have UbL := Ulow b b0 iUb
  -- `Dst`
  set Dst := ∫ p in Ioo (0:ℝ) 1 ×ˢ Ioo (0:ℝ) 1, p.1 ^ (s + a - 1) * p.2 ^ (s + b - 1) * max (p.1 + p.2 - 1) 0 with hDst
  have pst : ∀ c : ℝ, -1 < c → ∀ d : ℝ, -1 < d → IntegrableOn
      (fun p : ℝ × ℝ => p.1 ^ c * p.2 ^ d * max (p.1 + p.2 - 1) 0) (Ioo (0:ℝ) 1 ×ˢ Ioo (0:ℝ) 1) := by
    intro c hc d hd
    have i2 : IntegrableOn (fun p : ℝ × ℝ => p.1 ^ c * p.2 ^ d) (Ioo (0:ℝ) 1 ×ˢ Ioo (0:ℝ) 1) := by
      rw [IntegrableOn, Measure.volume_eq_prod, ← Measure.prod_restrict]
      exact (I01 c hc).mul_prod (I01 d hd)
    refine i2.mono' (Measurable.aestronglyMeasurable (by fun_prop))
      ((ae_restrict_iff' (measurableSet_Ioo.prod measurableSet_Ioo)).2 (ae_of_all _ fun p hp => ?_))
    have := rpow_nonneg hp.1.1.le c
    have := rpow_nonneg hp.2.1.le d
    rw [Real.norm_of_nonneg (by positivity)]
    exact mul_le_of_le_one_right (by positivity) (max_le (by linarith [hp.1.2, hp.2.2]) zero_le_one)
  have iDst := pst (s + a - 1) (by linarith) (s + b - 1) (by linarith)
  have D2L : D0 ^ 2 * Dst ≤ D2 := by
    rw [hDst, ← integral_const_mul, hD2]
    refine integral_mono_of_nonneg ((ae_restrict_iff' (measurableSet_Ioo.prod measurableSet_Ioo)).2
      (ae_of_all _ fun p hp => ?_)) ?_ ((ae_restrict_iff' (measurableSet_Ioo.prod measurableSet_Ioo)).2
      (ae_of_all _ fun p hp => ?_))
    · have := rpow_nonneg hp.1.1.le (s + a - 1)
      have := rpow_nonneg hp.2.1.le (s + b - 1)
      simp only [Pi.zero_apply]
      positivity
    · exact iPr.mono' (Measurable.aestronglyMeasurable (by fun_prop))
        ((ae_restrict_iff' (measurableSet_Ioo.prod measurableSet_Ioo)).2 (ae_of_all _ xym))
    · have e : ∀ c x : ℝ, 0 < x → x ^ (s + c - 1) = x ^ c * x ^ (s - 1) := fun c x x0 => by
        rw [← rpow_add x0]; ring_nf
      have h1 := mul_le_mul (low _ hp.1) (low _ hp.2) (mul_nonneg D00.le (rpow_nonneg hp.2.1.le _)) (nn _ hp.1)
      have := rpow_nonneg hp.1.1.le a
      have := rpow_nonneg hp.2.1.le b
      have h2 := mul_le_mul_of_nonneg_left h1 (show 0 ≤ p.1 ^ a * p.2 ^ b * max (p.1 + p.2 - 1) 0 by positivity)
      simp only
      rw [e a _ hp.1.1, e b _ hp.2.1]
      linear_combination h2
  -- the integral identity for the constant of `V`
  set S := 2 * s + (a + b) with hS
  have Vid : (∫ x in Ioo (0:ℝ) 1, x ^ (s + b - 1) * (1 - (1 - x) ^ (s + a)))
      + (∫ x in Ioo (0:ℝ) 1, x ^ (s + a - 1) * (1 - (1 - x) ^ (s + b)))
      = S * (1 / (1 + s + a) + 1 / (1 + s + b) - (S + 1) * Dst) := by
    have h := pw_beta (p := s + a) (q := s + b) (by linarith only [s00, a0]) (by linarith only [s00, b0])
    rw [show S = (s + a) + (s + b) by rw [hS]; ring]
    simpa only [add_assoc, hDst] using h
  have Dlow : (5 - S) / 18 ≤ Dst := by
    have h := pw_dlow (p := s + a) (q := s + b) (by linarith only [s00, a0]) (by linarith only [s00, b0])
      (by linarith only [s1, a1]) (by linarith only [s1, b1])
    rw [show S = (s + a) + (s + b) by rw [hS]; ring, hDst]
    exact h
  -- `V` below one against the extremal
  have kU : ∀ i : ℝ, 0 < i → i < 1 → ∀ j : ℝ, 0 < j →
      IntegrableOn (fun x => x ^ (1 + j) * φ x) (Ioo 0 1) → ∀ Ti : ℝ, T0 ≤ Ti →
      (1 + s) * (D0 * (1 / (1 + s + j))) * Ti - T0 * (D0 * ∫ x in Ioo (0:ℝ) 1, x ^ (s + j - 1) * (1 - (1 - x) ^ (s + i)))
      ≤ (1 + s) * (∫ x in Ioo 0 1, x ^ (1 + j) * φ x) * Ti - T0 * ∫ x in Ioo 0 1, x ^ j * φ x * (1 - (1 - x) ^ (s + i)) := by
    intro i i0' i1 j j0 ij' Ti hTi
    have i2 : IntegrableOn (fun x : ℝ => x ^ (s + j - 1) * (1 - (1 - x) ^ (s + i))) (Ioo 0 1) := by
      refine (I01 (s + j - 1) (by linarith)).mono' (Measurable.aestronglyMeasurable (by fun_prop))
        ((ae_restrict_iff' measurableSet_Ioo).2 (ae_of_all _ fun x hx => ?_))
      have r0 : 0 ≤ 1 - x := by linarith [hx.2]
      have p1 := rpow_le_one r0 (by linarith [hx.1] : 1 - x ≤ 1) (show 0 ≤ s + i by linarith)
      have p0 := rpow_nonneg r0 (s + i)
      have v0 := rpow_nonneg hx.1.le (s + j - 1)
      rw [Real.norm_of_nonneg (mul_nonneg v0 (by linarith))]
      exact mul_le_of_le_one_right v0 (by linarith)
    have iψU : IntegrableOn (fun x : ℝ => D0 * x ^ (s + j)) (Ioo 0 1) := (I01 _ (by linarith)).const_mul _
    have m : ∫ x in Ioo (0:ℝ) 1, ((1 + s) * Ti * (D0 * x ^ (s + j))
          - T0 * (D0 * (x ^ (s + j - 1) * (1 - (1 - x) ^ (s + i)))))
        ≤ ∫ x in Ioo (0:ℝ) 1, ((1 + s) * Ti * (x ^ (1 + j) * φ x)
          - T0 * (x ^ j * φ x * (1 - (1 - x) ^ (s + i)))) := by
      refine setIntegral_mono_on ((iψU.const_mul _).sub ((i2.const_mul _).const_mul _))
        ((ij'.const_mul _).sub ((kb i i0' j ij').const_mul _)) measurableSet_Ioo fun x hx => ?_
      have r0 : 0 ≤ 1 - x := by linarith [hx.2]
      have B : 1 - (1 - x) ^ (s + i) ≤ (1 + s) * x := by
        have h1 : (1 - x) ^ (1 + s) ≤ (1 - x) ^ (s + i) :=
          rpow_le_rpow_of_exponent_ge (by linarith [hx.2]) (by linarith [hx.1]) (by linarith)
        have := one_add_mul_self_le_rpow_one_add (show -1 ≤ -x by linarith [hx.2]) (show 1 ≤ 1 + s by linarith)
        rw [← sub_eq_add_neg] at this
        linarith
      have coef : 0 ≤ (1 + s) * Ti * x - T0 * (1 - (1 - x) ^ (s + i)) := by
        have h1 := mul_le_mul_of_nonneg_left B T00
        have h2 := mul_le_mul_of_nonneg_left hTi (show 0 ≤ (1 + s) * x by have := hx.1; positivity)
        linarith
      have d := sub_nonneg.2 (low x hx)
      have := mul_nonneg (mul_nonneg (rpow_nonneg hx.1.le j) d) coef
      have e1 : x ^ (s + j) = x ^ j * x ^ (s - 1) * x := by
        conv_rhs => arg 2; rw [← rpow_one x]
        rw [← rpow_add hx.1, ← rpow_add hx.1]; ring_nf
      have e2 : x ^ (s + j - 1) = x ^ j * x ^ (s - 1) := by rw [← rpow_add hx.1]; ring_nf
      have e3 : x ^ (1 + j) = x ^ j * x := by rw [add_comm, rpow_add hx.1, rpow_one]
      rw [e1, e2, e3]
      linear_combination this
    rw [integral_sub (iψU.const_mul _) ((i2.const_mul _).const_mul _),
      integral_sub (ij'.const_mul _) ((kb i i0' j ij').const_mul _)] at m
    simp only [integral_const_mul] at m
    rw [V01 (s + j) (by linarith), show s + j + 1 = 1 + s + j by ring] at m
    linear_combination m
  have K1 := kU a a0 a1 b b0 iUb Ta TaT
  have K2 := kU b b0 b1 a a0 iUa Tb TbT
  set Va := ∫ x in Ioo (0:ℝ) 1, x ^ (s + b - 1) * (1 - (1 - x) ^ (s + a)) with hVa
  set Vb := ∫ x in Ioo (0:ℝ) 1, x ^ (s + a - 1) * (1 - (1 - x) ^ (s + b)) with hVb
  have E0 : (1 + s) * (Ta * Tb + D0 * (1 / (1 + s + a)) * Tb + D0 * (1 / (1 + s + b)) * Ta + D0 ^ 2 * Dst)
      - T0 * (Ta + Tb + D0 * (Va + Vb)) ≤ 0 := by
    have h1 := mul_le_mul_of_nonneg_left V T00
    have h2 := mul_le_mul_of_nonneg_left D2L (show 0 ≤ 1 + s by linarith)
    have h3 : (1 + s) * T0 = (1 + s) * (Ta * Tb + Ua * Tb + Ub * Ta + D2) := by rw [T]
    linear_combination h1 + h2 - h3 + K1 + K2
  -- monotonicity in `Ta`, `Tb`
  set Ta' := D0 * (Z + Za) with hTa'
  set Tb' := D0 * (Z + Zb) with hTb'
  have Ta'0 : T0 ≤ Ta' := by
    rw [T0Z, hTa']; exact mul_le_mul_of_nonneg_left (by linarith) D00.le
  have Tb'0 : T0 ≤ Tb' := by
    rw [T0Z, hTb']; exact mul_le_mul_of_nonneg_left (by linarith) D00.le
  set ua := D0 * (1 / (1 + s + a)) with hua
  set ub := D0 * (1 / (1 + s + b)) with hub
  have ua0 : 0 ≤ ua := by have : 0 < 1 + s + a := by linarith
                          positivity
  have ub0 : 0 ≤ ub := by have : 0 < 1 + s + b := by linarith
                          positivity
  have coefA : ∀ t u : ℝ, T0 ≤ t → 0 ≤ u → 0 ≤ (1 + s) * (t + u) - T0 := fun t u ht hu => by
    have := mul_le_mul_of_nonneg_left (show T0 ≤ t + u by linarith) (show 0 ≤ 1 + s by linarith)
    have := mul_nonneg s00.le T00
    linarith
  have E1 : (1 + s) * (Ta' * Tb' + ua * Tb' + ub * Ta' + D0 ^ 2 * Dst)
      - T0 * (Ta' + Tb' + D0 * (Va + Vb)) ≤ 0 := by
    have m1 := mul_nonneg (sub_nonneg.2 Ha) (coefA Tb ub TbT ub0)
    have m2 := mul_nonneg (sub_nonneg.2 Hb) (coefA Ta' ua Ta'0 ua0)
    linear_combination E0 + m1 + m2
  refine pw_num b0 ba hl s0 s1 Z0 Zab Zb0 Dlow TZ ?_
  have D2pos : 0 < D0 ^ 2 := by positivity
  refine nonpos_of_mul_nonpos_right (a := D0 ^ 2) ?_ D2pos
  rw [Vid, hTa', hTb', hua, hub, T0Z] at E1
  linear_combination E1

end
end Smol1
