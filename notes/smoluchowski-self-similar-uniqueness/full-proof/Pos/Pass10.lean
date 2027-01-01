import Pos.Pass4

namespace Smol1
open Real MeasureTheory Set

/-- `∫ ed(sx) dν = A B`. -/
lemma ps_Ej0 {a b s : ℝ} {ν : Measure ℝ} (hb : 0 < b) (hab : b < a) (hs : a + b < 1) (P : WP a b ν) (s0 : 0 < s) :
    Ej ν 0 s = Tr ν a s * Tr ν b s := by
  have a0 : 0 < a := hb.trans hab
  have m : ∀ q, 1 ≤ q → q ≤ 3 → HasMom ν q := fun q => ad_mom hb hab hs P
  have i1 : HasMom ν (1 + 0) := m _ (by norm_num) (by norm_num)
  have ia := m (1 + a) (by linarith) (by linarith)
  have ib := m (1 + b) (by linarith) (by linarith)
  set D := fun x => Tr ν 0 x - x * Tm ν 1 x - Tr ν a x * Tr ν b x with hD
  have dD : ∀ x, 0 < x → HasDerivAt D 0 x := by
    intro x x0
    have d0 := tr_deriv P.pos x0 i1
    have d1 := Tm_deriv P.pos x0 (m 1 le_rfl (by norm_num)) (m (1 + 1) (by norm_num) (by norm_num))
    have da := tr_deriv P.pos x0 ia
    have db := tr_deriv P.pos x0 ib
    have h := ad_prod hb hab hs P x0
    refine ((d0.sub ((hasDerivAt_id x).mul d1)).sub (da.mul db)).congr_deriv ?_
    have e0 : Td ν 0 x = Tm ν 1 x := by simp only [Td, Tm, add_zero]
    have ea : Td ν a x = Tm ν (1 + a) x := rfl
    have eb : Td ν b x = Tm ν (1 + b) x := rfl
    have e2 : (1:ℝ) + 1 = 2 := by norm_num
    rw [e0, ea, eb, e2, id_eq]; linear_combination h
  have const : ∀ x y, 0 < x → 0 < y → D x = D y := fun x y x0 y0 =>
    (convex_Ioi (0:ℝ)).is_const_of_fderivWithin_eq_zero (𝕜 := ℝ)
      (fun z hz => (dD z hz).differentiableAt.differentiableWithinAt)
      (fun z hz => by
        rw [fderivWithin_of_isOpen isOpen_Ioi hz, (dD z hz).hasFDerivAt.fderiv]; ext; simp) x0 y0
  have eD : ∀ x, 0 < x → D x = Ej ν 0 x - Tr ν a x * Tr ν b x := fun x x0 => by
    rw [hD]; simp only
    rw [(Ej_int P.pos x0 i1).2, add_zero]
  have key : ∀ p, 0 ≤ p → HasMom ν (1 + p) → ∀ x, 0 < x →
      0 ≤ Tr ν p x ∧ Tr ν p x ≤ x * ∫ y, y ^ (1 + p) ∂ν := by
    intro p _ i x x0
    refine ⟨(ra_tr_pos P x0 i).le, ?_⟩
    rw [Tr, ← integral_const_mul]
    refine integral_mono_ae (ra_tr_int P.pos x0.le i) (Integrable.const_mul i x) (P.pos.mono fun y hy => ?_)
    have h1 : 1 - exp (-(x * y)) ≤ x * y := by have := add_one_le_exp (-(x * y)); linarith
    refine (mul_le_mul_of_nonneg_right h1 (rpow_nonneg hy.le _)).trans_eq ?_
    show x * y * y ^ p = x * y ^ (1 + p)
    rw [rpow_add hy, rpow_one]; ring
  have E0 : ∀ x, 0 < x → 0 ≤ Ej ν 0 x ∧ Ej ν 0 x ≤ x * ∫ y, y ^ (1:ℝ) ∂ν := by
    intro x x0
    refine ⟨(Ej_pos P x0 i1).le, ?_⟩
    rw [Ej, ← integral_const_mul]
    refine integral_mono_ae (Ej_int P.pos x0 i1).1 (Integrable.const_mul (m 1 le_rfl (by norm_num)) x)
      (P.pos.mono fun y hy => ?_)
    simp only [rpow_zero, mul_one, rpow_one]
    have := ps_ed_le (k := 1) (mul_pos x0 hy) zero_le_one one_le_two
    rwa [rpow_one] at this
  have Ds : D s = 0 := by
    set M := ∫ y, y ^ (1:ℝ) ∂ν
    set Ma := ∫ y, y ^ (1 + a) ∂ν
    set Mb := ∫ y, y ^ (1 + b) ∂ν
    have t : Filter.Tendsto (fun x => x * M + (x * Ma) * (x * Mb)) (nhdsWithin 0 (Ioi 0)) (nhds 0) := by
      have : Continuous (fun x => x * M + (x * Ma) * (x * Mb)) := by fun_prop
      simpa using (this.tendsto 0).mono_left nhdsWithin_le_nhds
    have : |D s| ≤ 0 := by
      refine ge_of_tendsto t (eventually_nhdsWithin_of_forall fun x (x0 : 0 < x) => ?_)
      rw [const s x s0 x0, eD x x0]
      have h1 := E0 x x0
      have h2 := key a a0.le ia x x0
      have h3 := key b hb.le ib x x0
      have h4 := mul_le_mul h2.2 h3.2 h3.1 (h2.1.trans h2.2)
      have h5 := mul_nonneg h2.1 h3.1
      rw [abs_le]; exact ⟨by linarith [h1.1, h1.2], by linarith [h1.2]⟩
    exact abs_nonpos_iff.1 this
  rw [eD s s0] at Ds; linarith

/-- nonnegativity from `f 0 = 0` and `f' ≥ 0`. -/
lemma ps_nn {f f' : ℝ → ℝ} {c v : ℝ} (d : ∀ x, HasDerivAt f (f' x) x) (f0 : f 0 = 0)
    (h : ∀ x, 0 ≤ x → x ≤ c → 0 ≤ f' x) (v0 : 0 ≤ v) (vc : v ≤ c) : 0 ≤ f v := by
  have m : MonotoneOn f (Icc 0 c) :=
    monotoneOn_of_hasDerivWithinAt_nonneg (f' := f') (convex_Icc 0 c)
      (fun x _ => (d x).continuousAt.continuousWithinAt) (fun x _ => (d x).hasDerivWithinAt)
      (fun x hx => by rw [interior_Icc] at hx; exact h x hx.1.le hx.2.le)
  have := m (left_mem_Icc.2 (v0.trans vc)) ⟨v0, vc⟩ v0
  rwa [f0] at this

lemma ps_series {v : ℝ} (v0 : 0 ≤ v) (v3 : v ≤ 3) : (2 + v / 3 + v ^ 2 / 18) * ed v ≤ v * k0 v := by
  have d4 : ∀ x, HasDerivAt (fun x => exp x * (-1/3 + x/3 - x^2/18) + 1/3) (exp x * (x * (4 - x) / 18)) x := by
    intro x
    refine (((Real.hasDerivAt_exp x).mul ((((hasDerivAt_id x).div_const 3).const_add (-1/3)).sub
      (((hasDerivAt_id x).pow 2).div_const 18))).add_const (1/3)).congr_deriv ?_
    simp; ring
  have n3 : ∀ x, 0 ≤ x → x ≤ 3 → 0 ≤ exp x * (-1/3 + x/3 - x^2/18) + 1/3 := fun x x0 x3 =>
    (ps_nn d4 (by simp; norm_num) (fun y y0 y3 => mul_nonneg (exp_pos y).le
      (div_nonneg (mul_nonneg y0 (by linarith : (0:ℝ) ≤ 4 - y)) (by norm_num))) x0 x3 :)
  have d3 : ∀ x, HasDerivAt (fun x => exp x * (-7/9 + 4*x/9 - x^2/18) + 7/9 + x/3)
      (exp x * (-1/3 + x/3 - x^2/18) + 1/3) x := by
    intro x
    refine ((((Real.hasDerivAt_exp x).mul (((((hasDerivAt_id x).const_mul 4).div_const 9).const_add (-7/9)).sub
      (((hasDerivAt_id x).pow 2).div_const 18))).add_const (7/9)).add ((hasDerivAt_id x).div_const 3)).congr_deriv ?_
    simp; ring
  have n2 : ∀ x, 0 ≤ x → x ≤ 3 → 0 ≤ exp x * (-7/9 + 4*x/9 - x^2/18) + 7/9 + x/3 := fun x x0 x3 =>
    (ps_nn d3 (by simp; norm_num) n3 x0 x3 :)
  have d2 : ∀ x, HasDerivAt (fun x => exp x * (-4/3 + 5*x/9 - x^2/18) + 4/3 + 7*x/9 + x^2/6)
      (exp x * (-7/9 + 4*x/9 - x^2/18) + 7/9 + x/3) x := by
    intro x
    refine (((((Real.hasDerivAt_exp x).mul (((((hasDerivAt_id x).const_mul 5).div_const 9).const_add (-4/3)).sub
      (((hasDerivAt_id x).pow 2).div_const 18))).add_const (4/3)).add (((hasDerivAt_id x).const_mul 7).div_const 9)).add
      (((hasDerivAt_id x).pow 2).div_const 6)).congr_deriv ?_
    simp; ring
  have n1 : ∀ x, 0 ≤ x → x ≤ 3 → 0 ≤ exp x * (-4/3 + 5*x/9 - x^2/18) + 4/3 + 7*x/9 + x^2/6 := fun x x0 x3 =>
    (ps_nn d2 (by simp; norm_num) n2 x0 x3 :)
  have d1 : ∀ x, HasDerivAt (fun x => exp x * (-2 + 2*x/3 - x^2/18) + 2 + 4*x/3 + 7*x^2/18 + x^3/18)
      (exp x * (-4/3 + 5*x/9 - x^2/18) + 4/3 + 7*x/9 + x^2/6) x := by
    intro x
    refine ((((((Real.hasDerivAt_exp x).mul (((((hasDerivAt_id x).const_mul 2).div_const 3).const_add (-2)).sub
      (((hasDerivAt_id x).pow 2).div_const 18))).add_const 2).add (((hasDerivAt_id x).const_mul 4).div_const 3)).add
      ((((hasDerivAt_id x).pow 2).const_mul 7).div_const 18)).add (((hasDerivAt_id x).pow 3).div_const 18)).congr_deriv ?_
    simp; ring
  have n0 := (ps_nn d1 (by simp) n1 v0 v3 :)
  have e : exp v * exp (-v) = 1 := by rw [← exp_add, add_neg_cancel, exp_zero]
  have k : exp v * (v * k0 v - (2 + v / 3 + v ^ 2 / 18) * ed v)
      = exp v * (-2 + 2*v/3 - v^2/18) + 2 + 4*v/3 + 7*v^2/18 + v^3/18 := by
    simp only [k0, ed]; linear_combination (-v + (2 + v / 3 + v ^ 2 / 18) * (1 + v)) * e
  rw [← k] at n0
  have := nonneg_of_mul_nonneg_right n0 (exp_pos v)
  linarith

lemma ps_k0low {v c : ℝ} (v0 : 0 ≤ v) (hc : (c = 0.6 ∧ v ≤ 1) ∨ (c = 0.8 ∧ v ≤ 3)) : v ≤ (1 + c * v) * k0 v := by
  have e : exp v * exp (-v) = 1 := by rw [← exp_add, add_neg_cancel, exp_zero]
  have h3 := sum_le_exp_of_nonneg v0 4
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial] at h3
  norm_num at h3
  have key : 1 + c * v ≤ (1 - (1 - c) * v) * exp v := by
    have v2 := mul_nonneg v0 v0
    rcases hc with ⟨rfl, c1⟩ | ⟨rfl, c1⟩
    · refine le_trans ?_ (mul_le_mul_of_nonneg_left h3 (by norm_num; linarith))
      norm_num
      nlinarith only [mul_nonneg v2 (mul_nonneg (by linarith : 0 ≤ 1 - v) (by linarith : 0 ≤ 3 + 2 * v))]
    · refine le_trans ?_ (mul_le_mul_of_nonneg_left h3 (by norm_num; linarith))
      norm_num
      nlinarith only [mul_nonneg v2 (mul_nonneg (by linarith : 0 ≤ 3 - v) (by linarith : 0 ≤ 3 + v)), mul_nonneg v2 v0]
  have := mul_le_mul_of_nonneg_right key (exp_pos (-v)).le
  rw [mul_assoc, e] at this
  unfold k0; nlinarith only [this]

lemma ps_ed_mono {x y : ℝ} (x0 : 0 ≤ x) (xy : x ≤ y) : ed x ≤ ed y := by
  have d : ∀ z, HasDerivAt ed (z * exp (-z)) z := by
    intro z
    refine ((((hasDerivAt_id z).const_add 1).mul (hasDerivAt_neg z).exp).const_sub 1).congr_deriv ?_
    simp; ring
  have m : MonotoneOn ed (Ici 0) :=
    monotoneOn_of_hasDerivWithinAt_nonneg (f' := fun z => z * exp (-z)) (convex_Ici 0)
      (fun z _ => (d z).continuousAt.continuousWithinAt) (fun z _ => (d z).hasDerivWithinAt)
      (fun z hz => by rw [interior_Ici] at hz; exact mul_nonneg (le_of_lt hz) (exp_pos _).le)
  exact m x0 (x0.trans xy) xy

lemma ps_expq (p q : ℕ) (q0 : q ≠ 0) {c : ℝ} (c0 : 0 ≤ c) (h : (2.7182818286:ℝ) ^ p ≤ c ^ q) : exp (p / q) ≤ c := by
  refine (pow_le_pow_iff_left₀ (exp_pos _).le c0 q0).1 ?_
  rw [← exp_nat_mul, show (q:ℝ) * (p / q) = (p:ℝ) * 1 by field_simp, exp_nat_mul]
  exact (pow_le_pow_left₀ (exp_pos 1).le (exp_one_lt_d9.le.trans (by norm_num)) p).trans h

/-- one table interval of the EARLIER-SCALE scalar inequality. -/
lemma ps_tab {v v1 v2 m k1 kk KK L : ℝ} (p q : ℕ) (q0 : q ≠ 0) (h1 : v1 ≤ v) (h2 : v ≤ v2) (w0 : 0 < v1)
    (hm : 0 ≤ m) (mm : m ^ 20 ≤ v1 ^ 17) (ek : exp (-v1) ≤ 1 - k1)
    (e2 : v2 / 8 = p / q) (c0 : 0 ≤ (1 + v2 / 8) / (1 - kk)) (kk1 : kk < 1)
    (hc : (2.7182818286:ℝ) ^ p ≤ ((1 + v2 / 8) / (1 - kk)) ^ q)
    (KK0 : ed v ≤ KK) (hL : 0 ≤ L) (fin : L * KK ≤ m * (k1 - 0.9 * kk)) (pos : 0 ≤ k1 - 0.9 * kk) :
    L * ed v ≤ v ^ (0.85:ℝ) * (k0 v - 0.9 * ed (v / 8)) := by
  have v0 : 0 < v := w0.trans_le h1
  have A : m ≤ v ^ (0.85:ℝ) := by
    refine (pow_le_pow_iff_left₀ hm (rpow_nonneg v0.le _) (by norm_num : (20:ℕ) ≠ 0)).1 (mm.trans ?_)
    rw [← rpow_natCast (v ^ (0.85:ℝ)), ← rpow_mul v0.le, show (0.85:ℝ) * (20:ℕ) = (17:ℕ) by norm_num, rpow_natCast]
    exact pow_le_pow_left₀ w0.le h1 17
  have B : k1 ≤ k0 v := by
    have := exp_le_exp.2 (neg_le_neg h1); unfold k0; linarith
  have C : ed (v / 8) ≤ kk := by
    refine (ps_ed_mono (by positivity) (by linarith : v / 8 ≤ v2 / 8)).trans ?_
    have h := ps_expq p q q0 c0 hc
    rw [← e2, le_div_iff₀ (by linarith)] at h
    have e : exp (v2 / 8) * exp (-(v2 / 8)) = 1 := by rw [← exp_add, add_neg_cancel, exp_zero]
    have := mul_le_mul_of_nonneg_right h (exp_pos (-(v2 / 8))).le
    rw [mul_right_comm, e, one_mul] at this
    unfold ed; linarith
  calc L * ed v ≤ L * KK := mul_le_mul_of_nonneg_left KK0 hL
    _ ≤ m * (k1 - 0.9 * kk) := fin
    _ ≤ _ := mul_le_mul A (by linarith) pos (rpow_nonneg v0.le _)

lemma ps_large {v L : ℝ} (v3 : 3 ≤ v) (hL : 0 ≤ L) (L2 : L ≤ 2.343) :
    L * ed v ≤ v ^ (0.85:ℝ) * (k0 v - 0.9 * ed (v / 8)) := by
  have v0 : 0 < v := by linarith
  suffices h : 2.343 * ed v ≤ v ^ (0.85:ℝ) * (k0 v - 0.9 * ed (v / 8)) from
    le_trans (mul_le_mul_of_nonneg_right L2 (ed_pos v0).le) h
  have l1 : ed v ≤ 1 := by
    have : 0 ≤ (1 + v) * exp (-v) := mul_nonneg (by linarith) (exp_pos _).le
    unfold ed; linarith
  have E3 : exp (-(3:ℝ)) ≤ 1 - 0.95 := by
    have h : (20:ℝ) ≤ exp 3 := by
      have := pow_le_pow_left₀ (by norm_num) exp_one_gt_d9.le 3
      rw [← exp_nat_mul] at this; norm_num at this; linarith
    rw [exp_neg]
    exact (inv_anti₀ (by norm_num) h).trans (by norm_num)
  have E12 : ∀ x : ℝ, 12 ≤ x → exp (-x) ≤ 1 - 0.99999 := by
    intro x hx
    have h : (100000:ℝ) ≤ exp 12 := by
      have := pow_le_pow_left₀ (by norm_num) exp_one_gt_d9.le 12
      rw [← exp_nat_mul] at this; norm_num at this; linarith
    refine (exp_le_exp.2 (neg_le_neg hx)).trans ?_
    rw [exp_neg]
    exact (inv_anti₀ (by norm_num) h).trans (by norm_num)
  have E : ∀ x : ℝ, 3 ≤ x → exp (-x) ≤ 1 - 0.95 := fun x hx => (exp_le_exp.2 (neg_le_neg hx)).trans E3
  rcases le_total v 4 with c4 | c4
  · have K4 : ed v ≤ 0.9085 := by
      refine (ps_ed_mono v0.le c4).trans ?_
      have h : exp 4 ≤ 54.6 := by
        have := ps_expq 4 1 one_ne_zero (c := 54.6) (by norm_num) (by norm_num)
        norm_num at this ⊢; exact this
      have := inv_anti₀ (exp_pos 4) h
      rw [← exp_neg] at this
      unfold ed; norm_num at this ⊢; linarith
    exact ps_tab (v1 := 3) (v2 := 4) (m := 2.54) (k1 := 0.95) (kk := 0.0903) 1 2 two_ne_zero v3 c4 (by norm_num)
      (by norm_num) (by norm_num) (E _ le_rfl) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      K4 (by norm_num) (by norm_num) (by norm_num)
  rcases le_total v 6 with c6 | c6
  · exact ps_tab (v1 := 4) (v2 := 6) (m := 3.2) (k1 := 0.95) (kk := 0.174) 3 4 four_ne_zero c4 c6 (by norm_num)
      (by norm_num) (by norm_num) (E _ (by norm_num)) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      l1 (by norm_num) (by norm_num) (by norm_num)
  rcases le_total v 9 with c9 | c9
  · exact ps_tab (v1 := 6) (v2 := 9) (m := 4.5) (k1 := 0.95) (kk := 0.311) 9 8 (by norm_num) c6 c9 (by norm_num)
      (by norm_num) (by norm_num) (E _ (by norm_num)) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      l1 (by norm_num) (by norm_num) (by norm_num)
  rcases le_total v 12 with c12 | c12
  · exact ps_tab (v1 := 9) (v2 := 12) (m := 6.4) (k1 := 0.95) (kk := 0.443) 3 2 two_ne_zero c9 c12 (by norm_num)
      (by norm_num) (by norm_num) (E _ (by norm_num)) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      l1 (by norm_num) (by norm_num) (by norm_num)
  rcases le_total v 18 with c18 | c18
  · exact ps_tab (v1 := 12) (v2 := 18) (m := 8) (k1 := 0.99999) (kk := 0.66) 9 4 four_ne_zero c12 c18 (by norm_num)
      (by norm_num) (by norm_num) (E12 _ le_rfl) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      l1 (by norm_num) (by norm_num) (by norm_num)
  rcases le_total v 28 with c28 | c28
  · exact ps_tab (v1 := 18) (v2 := 28) (m := 11) (k1 := 0.99999) (kk := 0.865) 7 2 two_ne_zero c18 c28 (by norm_num)
      (by norm_num) (by norm_num) (E12 _ (by norm_num)) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      l1 (by norm_num) (by norm_num) (by norm_num)
  rcases le_total v 36 with c36 | c36
  · exact ps_tab (v1 := 28) (v2 := 36) (m := 16) (k1 := 0.99999) (kk := 0.94) 9 2 two_ne_zero c28 c36 (by norm_num)
      (by norm_num) (by norm_num) (E12 _ (by norm_num)) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      l1 (by norm_num) (by norm_num) (by norm_num)
  rcases le_total v 44 with c44 | c44
  · exact ps_tab (v1 := 36) (v2 := 44) (m := 20) (k1 := 0.99999) (kk := 0.974) 11 2 two_ne_zero c36 c44 (by norm_num)
      (by norm_num) (by norm_num) (E12 _ (by norm_num)) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      l1 (by norm_num) (by norm_num) (by norm_num)
  have A : (24:ℝ) ≤ v ^ (0.85:ℝ) := by
    refine le_trans ?_ (rpow_le_rpow (by norm_num) c44 (by norm_num))
    refine (pow_le_pow_iff_left₀ (by norm_num) (by positivity) (by norm_num : (20:ℕ) ≠ 0)).1 ?_
    rw [← rpow_natCast ((44:ℝ) ^ (0.85:ℝ)), ← rpow_mul (by norm_num), show (0.85:ℝ) * (20:ℕ) = (17:ℕ) by norm_num, rpow_natCast]
    norm_num
  have B : 0.99999 ≤ k0 v := by have := E12 v (by linarith); unfold k0; linarith
  have C : ed (v / 8) ≤ 1 := by
    have : 0 ≤ (1 + v / 8) * exp (-(v / 8)) := mul_nonneg (by positivity) (exp_pos _).le
    unfold ed; linarith
  calc 2.343 * ed v ≤ 2.343 * 1 := mul_le_mul_of_nonneg_left l1 (by norm_num)
    _ ≤ 24 * (0.99999 - 0.9) := by norm_num
    _ ≤ _ := mul_le_mul A (by linarith) (by norm_num) (rpow_nonneg v0.le _)

/-- the admissible constants `L(n)` of EARLIER-SCALE. -/
def ps_Lc (n L : ℝ) : Prop :=
  (0.07 ≤ n ∧ n ≤ 0.15 ∧ 0 ≤ L ∧ L ≤ 2.27) ∨ (0.1 ≤ n ∧ n ≤ 0.15 ∧ 0 ≤ L ∧ L ≤ 2.32) ∨
    (0.125 ≤ n ∧ n ≤ 0.15 ∧ 0 ≤ L ∧ L ≤ 2.343)

lemma ps_small {v n n0 L x c : ℝ} (v0 : 0 < v) (v1 : v ≤ 1) (h0 : n0 ≤ n) (n00 : 0 ≤ n0) (n01 : n0 ≤ 1)
    (L0 : 0 ≤ L) (x0 : 0 < x) (c0 : 0 ≤ c) (hx : x ^ n0 ≤ c) (hA : L * c * (1 - n0) ≤ 1.9858) (hB : L * c * n0 / x ≤ 0.3677) :
    L * v ^ n ≤ 1.9858 + 0.3677 * v := by
  have h1 : v ^ n ≤ v ^ n0 := rpow_le_rpow_of_exponent_ge v0 v1 h0
  have h2 : (v / x) ^ n0 ≤ 1 + n0 * (v / x - 1) := by
    have := rpow_one_add_le_one_add_mul_self (s := v / x - 1) (by have := div_pos v0 x0; linarith) n00 n01
    rwa [show 1 + (v / x - 1) = v / x by ring] at this
  have h3 : v ^ n0 ≤ c * (1 + n0 * (v / x - 1)) := by
    have e : v ^ n0 = x ^ n0 * (v / x) ^ n0 := by
      rw [← mul_rpow x0.le (div_pos v0 x0).le]; congr 1; field_simp
    rw [e]; exact mul_le_mul hx h2 (rpow_nonneg (div_pos v0 x0).le _) c0
  refine (mul_le_mul_of_nonneg_left (h1.trans h3) L0).trans ?_
  have e : L * (c * (1 + n0 * (v / x - 1))) = L * c * (1 - n0) + L * c * n0 / x * v := by ring
  rw [e]; exact add_le_add hA (mul_le_mul_of_nonneg_right hB v0.le)

lemma ps_powle {x c : ℝ} (p q : ℕ) (q0 : q ≠ 0) (x0 : 0 ≤ x) (c0 : 0 ≤ c) (h : x ^ p ≤ c ^ q) : x ^ ((p:ℝ) / q) ≤ c := by
  refine (pow_le_pow_iff_left₀ (rpow_nonneg x0 _) c0 q0).1 ?_
  rw [← rpow_natCast (x ^ ((p:ℝ) / q)), ← rpow_mul x0, show (p:ℝ) / q * q = p by field_simp, rpow_natCast]
  exact h

/-- EARLIER-SCALE, the scalar inequality. -/
lemma ps_escal {v n L : ℝ} (v0 : 0 < v) (hL : ps_Lc n L) :
    L * ed v ≤ v ^ (1 - n) * (k0 v - 0.9 * ed (v / 8)) := by
  have n1 : 0.07 ≤ n ∧ n ≤ 0.15 ∧ 0 ≤ L ∧ L ≤ 2.343 := by
    rcases hL with ⟨a, b, c, d⟩ | ⟨a, b, c, d⟩ | ⟨a, b, c, d⟩ <;>
      exact ⟨by linarith, b, c, by linarith⟩
  obtain ⟨n7, n15, L0, L2⟩ := n1
  have K0 := ed_pos v0
  rcases le_total v 3 with v3 | v3
  swap
  · have v1 : 1 ≤ v := by linarith
    have h := ps_large v3 L0 L2
    have h' : 0 ≤ v ^ (0.85:ℝ) * (k0 v - 0.9 * ed (v / 8)) := le_trans (mul_nonneg L0 K0.le) h
    have P : 0 < v ^ (0.85:ℝ) := rpow_pos_of_pos v0 _
    exact h.trans (mul_le_mul_of_nonneg_right (rpow_le_rpow_of_exponent_le v1 (by linarith)) (nonneg_of_mul_nonneg_right h' P))
  have S := ps_series v0.le v3
  have e8 : ed (v / 8) ≤ v ^ 2 / 128 := by
    have h := (Jf_le (show 0 ≤ v / 8 by linarith)).2
    have d : ∀ z, 0 ≤ z → ed z ≤ z ^ 2 / 2 := by
      intro z z0
      have := ps_nn (f := fun z => z ^ 2 / 2 - ed z) (f' := fun z => z - z * exp (-z)) (c := z) (v := z)
        (fun y => by
          refine ((((hasDerivAt_id y).pow 2).div_const 2).sub
            (((((hasDerivAt_id y).const_add 1).mul (hasDerivAt_neg y).exp).const_sub 1))).congr_deriv ?_
          simp; ring)
        (by simp [ed]) (fun y y0 _ => by
          have : exp (-y) ≤ 1 := exp_le_one_iff.2 (by linarith)
          nlinarith only [this, y0]) z0 le_rfl
      linarith
    refine (d _ (by linarith)).trans_eq (by ring)
  have k00 : 0 < k0 v := k0_pos v0
  have main : ∀ c Q : ℝ, ((c = 0.6 ∧ v ≤ 1) ∨ (c = 0.8 ∧ v ≤ 3)) →
      Q ≤ (2 + v / 3 + v ^ 2 / 18) * (1 - 0.9 * v * (1 + c * v) / 128) → L * v ^ n ≤ Q →
      L * ed v ≤ v ^ (1 - n) * (k0 v - 0.9 * ed (v / 8)) := by
    intro c Q hc hQ hLQ
    have c0 : 0 ≤ c ∧ c ≤ 0.8 := by rcases hc with ⟨h, _⟩ | ⟨h, _⟩ <;> rw [h] <;> norm_num
    have low := ps_k0low v0.le hc
    have br : 0 ≤ 1 - 0.9 * v * (1 + c * v) / 128 := by
      have h1 : v * (1 + c * v) ≤ 3 * (1 + 0.8 * 3) :=
        mul_le_mul v3 (by nlinarith only [c0.1, c0.2, v3, v0]) (by nlinarith only [c0.1, v0]) (by norm_num)
      nlinarith only [h1]
    have h1 : k0 v * (1 - 0.9 * v * (1 + c * v) / 128) ≤ k0 v - 0.9 * ed (v / 8) := by
      have h2 := mul_le_mul_of_nonneg_left low v0.le
      nlinarith only [e8, h2]
    have h3 : Q * ed v ≤ v * (k0 v - 0.9 * ed (v / 8)) := by
      refine (mul_le_mul_of_nonneg_right hQ K0.le).trans ?_
      have h4 := mul_le_mul_of_nonneg_right S br
      have h5 := mul_le_mul_of_nonneg_left h1 v0.le
      nlinarith only [h4, h5]
    have P : 0 < v ^ n := rpow_pos_of_pos v0 _
    have e : v ^ (1 - n) * v ^ n = v := by rw [← rpow_add v0, sub_add_cancel, rpow_one]
    refine le_of_mul_le_mul_right ?_ P
    rw [mul_right_comm (v ^ (1 - n)), e, mul_right_comm]
    exact (mul_le_mul_of_nonneg_right hLQ K0.le).trans h3
  have v2 := mul_nonneg v0.le v0.le
  rcases le_total v 1 with v1 | v1
  · refine main 0.6 (1.9858 + 0.3677 * v) (Or.inl ⟨rfl, v1⟩) ?_ ?_
    · refine le_trans (b := 2 + 0.319 * v + 0.042 * v ^ 2) (by nlinarith only [sq_nonneg (v - 0.58)]) ?_
      nlinarith only [v2, mul_nonneg v2 (sub_nonneg.2 v1), mul_nonneg (mul_nonneg v2 v0.le) (sub_nonneg.2 v1), v0]
    rcases hL with ⟨a, _, c, d⟩ | ⟨a, _, c, d⟩ | ⟨a, _, c, d⟩
    · refine ps_small (x := 0.4065) (c := 0.93894) v0 v1 a (by norm_num) (by norm_num) c (by norm_num) (by norm_num) ?_
        (by nlinarith only [d]) (by rw [div_le_iff₀ (by norm_num)]; nlinarith only [d])
      have := ps_powle (x := 0.4065) (c := 0.93894) 7 100 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      norm_num at this ⊢; exact this
    · refine ps_small (x := 0.6) (c := 0.95022) v0 v1 a (by norm_num) (by norm_num) c (by norm_num) (by norm_num) ?_
        (by nlinarith only [d]) (by rw [div_le_iff₀ (by norm_num)]; nlinarith only [d])
      have := ps_powle (x := 0.6) (c := 0.95022) 1 10 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      norm_num at this ⊢; exact this
    · refine ps_small (x := 0.7715) (c := 0.968095) v0 v1 a (by norm_num) (by norm_num) c (by norm_num) (by norm_num) ?_
        (by nlinarith only [d]) (by rw [div_le_iff₀ (by norm_num)]; nlinarith only [d])
      have := ps_powle (x := 0.7715) (c := 0.968095) 1 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      norm_num at this ⊢; exact this
  · refine main 0.8 (2 + 0.319 * v + 0.030 * v ^ 2) (Or.inr ⟨rfl, v3⟩) ?_ ?_
    · have h1 := mul_nonneg (sub_nonneg.2 v1) (sub_nonneg.2 v3)
      nlinarith only [h1, v1, v3, mul_nonneg h1 v0.le, mul_nonneg h1 v2, v2]
    have h1 : v ^ n ≤ v ^ (0.15:ℝ) := rpow_le_rpow_of_exponent_le v1 n15
    have h2 : v ^ (0.15:ℝ) ≤ 1 + 0.15 * (v - 1) := by
      have := rpow_one_add_le_one_add_mul_self (s := v - 1) (p := 0.15) (by linarith) (by norm_num) (by norm_num)
      rwa [show 1 + (v - 1) = v by ring] at this
    refine (mul_le_mul L2 (h1.trans h2) (rpow_nonneg v0.le _) (by norm_num)).trans ?_
    nlinarith only [sq_nonneg (v - 0.54), v1]

/-- EARLIER-SCALE: `P(s)(1 - L q(s)) ≥ .90 8^{-b} P(s/8) u(s/8)`. -/
theorem ps_earlier {a b L : ℝ} {φ : ℝ → ℝ} (hb : 0 < b) (hab : b < a) (hs : a + b < 1) (p : Pr a b φ)
    (hL : ps_Lc (1 - a) L) (t : ℝ) :
    0.9 * exp (-(b * log 8)) * (Pp a b (dens φ) (t - log 8) * sl a (dens φ) (t - log 8))
      ≤ Pp a b (dens φ) t * (1 - L * Qp a b (dens φ) t) := by
  have P := p.wp
  have m : ∀ q, 1 ≤ q → q ≤ 3 → HasMom (dens φ) q := fun q => ad_mom hb hab hs P
  have a0 : 0 < a := hb.trans hab
  have s0 := exp_pos t
  have s8 : exp (t - log 8) = exp t / 8 := by rw [exp_sub, exp_log (by norm_num)]
  have s80 : 0 < exp t / 8 := by positivity
  have ia := m (1 + a) (by linarith) (by linarith)
  have i0 : HasMom (dens φ) (1 + 0) := m _ (by norm_num) (by norm_num)
  set s := exp t with hs'
  set ν := dens φ with hν
  have E8 := Ej_int P.pos s80 ia
  have E0 := Ej_int P.pos s0 i0
  have T := Tr_int P.pos s0 ia
  have hu : Pp a b ν (t - log 8) * sl a ν (t - log 8) = exp (-(b * (t - log 8))) * Ej ν a (s / 8) := by
    have A0 := ra_tr_pos P s80 ia
    have h : sl a ν (t - log 8) * Tr ν a (s / 8) = Ej ν a (s / 8) := by
      rw [E8.2, sl, s8, sub_mul, one_mul, div_mul_cancel₀ _ A0.ne']
      rfl
    rw [Pp, s8, ← h]; ring
  have key : L * Ej ν 0 s ≤ s ^ a * (Tr ν a s - 0.9 * Ej ν a (s / 8)) := by
    have i1 : Integrable (fun x => k0 (s * x) * x ^ a - 0.9 * (ed (s / 8 * x) * x ^ a)) ν := T.sub (E8.1.const_mul _)
    have h : ∫ x, L * (ed (s * x) * x ^ (0:ℝ)) ∂ν
        ≤ ∫ x, s ^ a * (k0 (s * x) * x ^ a - 0.9 * (ed (s / 8 * x) * x ^ a)) ∂ν := by
      refine integral_mono_ae (E0.1.const_mul _) (i1.const_mul _) (P.pos.mono fun x hx => ?_)
      have h := ps_escal (mul_pos s0 hx) hL
      rw [sub_sub_cancel, mul_rpow s0.le hx.le, show s * x / 8 = s / 8 * x by ring] at h
      simp only [rpow_zero, mul_one]
      exact h.trans_eq (by ring)
    have e : ∫ x, (k0 (s * x) * x ^ a - 0.9 * (ed (s / 8 * x) * x ^ a)) ∂ν = Tr ν a s - 0.9 * Ej ν a (s / 8) := by
      rw [integral_sub T (E8.1.const_mul _), integral_const_mul]
      rfl
    rwa [integral_const_mul, integral_const_mul, e] at h
  rw [ps_Ej0 hb hab hs P s0] at key
  have es : ∀ c : ℝ, exp (-(c * t)) * s ^ c = 1 := fun c => by
    rw [hs', ← exp_mul, ← exp_add, mul_comm c, neg_add_cancel, exp_zero]
  have e8 : exp (-(b * (t - log 8))) = exp (-(b * t)) * exp (b * log 8) := by rw [← exp_add]; ring_nf
  have e88 : exp (-(b * log 8)) * exp (b * log 8) = 1 := by rw [← exp_add, neg_add_cancel, exp_zero]
  have sa : 0 < exp (-(a * t)) := exp_pos _
  have h := mul_le_mul_of_nonneg_left key (mul_nonneg (exp_pos (-(b * t))).le sa.le)
  rw [hu, e8, Pp, Qp, ← hs']
  have l : 0.9 * exp (-(b * log 8)) * (exp (-(b * t)) * exp (b * log 8) * Ej ν a (s / 8))
      = 0.9 * exp (-(b * t)) * Ej ν a (s / 8) := by
    linear_combination (0.9 * exp (-(b * t)) * Ej ν a (s / 8)) * e88
  have r : exp (-(b * t)) * exp (-(a * t)) * (s ^ a * (Tr ν a s - 0.9 * Ej ν a (s / 8)))
      = exp (-(b * t)) * (Tr ν a s - 0.9 * Ej ν a (s / 8)) := by
    linear_combination (exp (-(b * t)) * (Tr ν a s - 0.9 * Ej ν a (s / 8))) * es a
  rw [r] at h
  rw [l]; linarith

end Smol1
