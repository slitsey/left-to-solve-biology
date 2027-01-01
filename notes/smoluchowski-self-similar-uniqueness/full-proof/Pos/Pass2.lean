import Pos.Adm
import Pos.Input1
/-! Passage lemmas, part 2: identities and inequalities at one point of a profile. -/
open MeasureTheory Set Filter Topology Real Bio.smoluchowski_self_similar_uniqueness
namespace Smol1
noncomputable section

/-- weighted moments of order `p ≥ 1` exist at every `s > 0` -/
lemma ps_T_int {ν : Measure ℝ} (pos : ∀ᵐ x ∂ν, 0 < x) (i1 : HasMom ν (1:ℝ)) {p s : ℝ} (p1 : 1 ≤ p) (s0 : 0 < s) :
    Integrable (fun x => x ^ p * exp (-(s * x))) ν := by
  have key : ∀ x, 0 < x → x ^ p * exp (-(s * x)) ≤ (((p - 1) / s) ^ (p - 1) + 1) * x ^ (1:ℝ) := by
    intro x x0
    have e : x ^ p = x ^ (p - 1) * x ^ (1:ℝ) := by rw [← rpow_add x0]; ring_nf
    have : x ^ (p - 1) * exp (-(s * x)) ≤ ((p - 1) / s) ^ (p - 1) + 1 := by
      rcases eq_or_lt_of_le p1 with h | h
      · rw [← h, sub_self, rpow_zero, one_mul, rpow_zero]
        exact (exp_le_one_iff.2 (neg_nonpos.2 (mul_pos s0 x0).le)).trans (by norm_num)
      have c0 : 0 < (p - 1) / s := div_pos (sub_pos.2 h) s0
      have l := log_le_sub_one_of_pos (div_pos x0 c0)
      have l' : (p - 1) * log (x / ((p - 1) / s)) ≤ s * x := by
        refine (mul_le_mul_of_nonneg_left l (sub_pos.2 h).le).trans ?_
        have : (p - 1) * (x / ((p - 1) / s)) = s * x := by field_simp [(sub_pos.2 h).ne']
        linear_combination this.le + (sub_pos.2 h).le
      have : x ^ (p - 1) ≤ ((p - 1) / s) ^ (p - 1) * exp (s * x) := by
        have e2 : x ^ (p - 1) = ((p - 1) / s) ^ (p - 1) * (x / ((p - 1) / s)) ^ (p - 1) := by
          rw [← mul_rpow c0.le (div_pos x0 c0).le, mul_div_cancel₀ _ c0.ne']
        rw [e2, rpow_def_of_pos (div_pos x0 c0), mul_comm (log _)]
        exact mul_le_mul_of_nonneg_left (exp_le_exp.2 l') (rpow_nonneg c0.le _)
      refine (mul_le_mul_of_nonneg_right this (exp_pos _).le).trans ?_
      rw [mul_assoc, ← exp_add]; simp
    rw [e, mul_right_comm]
    exact mul_le_mul_of_nonneg_right this (rpow_nonneg x0.le _)
  refine (i1.const_mul (((p - 1) / s) ^ (p - 1) + 1)).mono' (by fun_prop) (pos.mono fun x hx => ?_)
  rw [Real.norm_of_nonneg (by positivity)]
  exact key x hx

lemma ps_T_deriv {ν : Measure ℝ} (pos : ∀ᵐ x ∂ν, 0 < x) (i1 : HasMom ν (1:ℝ)) {p s : ℝ} (p1 : 1 ≤ p) (s0 : 0 < s) :
    HasDerivAt (Tm ν p) (-Tm ν (p + 1) s) s := by
  have h := (hasDerivAt_integral_of_dominated_loc_of_deriv_le (bound := fun x => x ^ (p + 1) * exp (-(s / 2 * x)))
    (F := fun t x => x ^ p * exp (-(t * x))) (F' := fun t x => -(x ^ (p + 1) * exp (-(t * x))))
    (Ioi_mem_nhds (half_lt_self s0)) (.of_forall fun t => (by fun_prop)) (ps_T_int pos i1 p1 s0)
    (by fun_prop) (pos.mono fun x hx t (ht : s / 2 < t) => by
      rw [norm_neg, Real.norm_of_nonneg (by positivity)]
      exact mul_le_mul_of_nonneg_left (exp_le_exp.2 (neg_le_neg (mul_le_mul_of_nonneg_right ht.le hx.le))) (by positivity))
    (ps_T_int pos i1 (by linarith) (half_pos s0))
    (pos.mono fun x hx t _ => by
      refine (((hasDerivAt_id t).mul_const x).neg.exp.const_mul (x ^ p)).congr_deriv ?_
      simp only [id, Pi.neg_apply]
      rw [rpow_add hx, rpow_one]; ring)).2
  exact h.congr_deriv (integral_neg _)

/-- third derivative of the product law -/
lemma ps_prod3 {a b s : ℝ} {ν : Measure ℝ} (hb : 0 < b) (hab : b < a) (hs : a + b < 1) (P : WP a b ν) (s0 : 0 < s) :
    s * Tm ν 4 s = 2 * Tm ν 3 s + Tm ν (3 + a) s * Tr ν b s + Tm ν (3 + b) s * Tr ν a s
      - 3 * (Tm ν (2 + a) s * Tm ν (1 + b) s + Tm ν (2 + b) s * Tm ν (1 + a) s) := by
  have i1 : HasMom ν (1:ℝ) := ad_mom hb hab hs P le_rfl (by norm_num)
  have d : ∀ p, 1 ≤ p → HasDerivAt (Tm ν p) (-Tm ν (p + 1) s) s := fun p h => ps_T_deriv P.pos i1 h s0
  have m : ∀ p, 1 ≤ p → p ≤ 3 → HasMom ν p := fun p => ad_mom hb hab hs P
  have a0 : 0 < a := hb.trans hab
  have dA := tr_deriv P.pos s0 (m (1 + a) (by linarith) (by linarith))
  have dB := tr_deriv P.pos s0 (m (1 + b) (by linarith) (by linarith))
  have L := (hasDerivAt_id s).mul (d 3 (by norm_num))
  have R := (((d 2 (by norm_num)).add ((d (2 + a) (by linarith)).mul dB)).add ((d (2 + b) (by linarith)).mul dA)).sub
    (((d (1 + a) (by linarith)).mul (d (1 + b) (by linarith))).const_mul 2)
  have R' := R.congr_of_eventuallyEq (show (fun s => id s * Tm ν 3 s) =ᶠ[𝓝 s] _ from
    Filter.eventuallyEq_of_mem (Ioi_mem_nhds s0) fun r (hr : 0 < r) => ad_prod' hb hab hs P hr)
  have e := L.unique R'
  change _ = -Tm ν (2 + 1) s + (-Tm ν (2 + a + 1) s * Tr ν b s + Tm ν (2 + a) s * Tm ν (1 + b) s) +
    (-Tm ν (2 + b + 1) s * Tr ν a s + Tm ν (2 + b) s * Tm ν (1 + a) s) -
    2 * (-Tm ν (1 + a + 1) s * Tm ν (1 + b) s + Tm ν (1 + a) s * -Tm ν (1 + b + 1) s) at e
  rw [show 2 + a + 1 = 3 + a by ring, show 2 + b + 1 = 3 + b by ring, show 1 + a + 1 = 2 + a by ring,
    show 1 + b + 1 = 2 + b by ring, show (2:ℝ) + 1 = 3 by norm_num, show (3:ℝ) + 1 = 4 by norm_num] at e
  simp only [id] at e
  linear_combination -e

/-- Chebyshev for two oppositely monotone functions, the weight `ρ = k·σ` with `k = σ'/σ` given by `g` -/
lemma ps_thresh {ν : Measure ℝ} {ρ σ f g : ℝ → ℝ} {c g0 : ℝ} (pos : ∀ᵐ x ∂ν, 0 < x)
    (iρ : Integrable ρ ν) (iρf : Integrable (fun x => ρ x * f x) ν) (iσ : Integrable σ ν)
    (iσf : Integrable (fun x => σ x * f x) ν) (h : ∀ x, 0 < x → σ x = g x * ρ x)
    (sign : ∀ x, 0 < x → ρ x * ((f x - c) * (g x - g0)) ≤ 0) (mean : ∫ x, σ x * f x ∂ν = c * ∫ x, σ x ∂ν)
    (g00 : 0 < g0) : c * ∫ x, ρ x ∂ν ≤ ∫ x, ρ x * f x ∂ν := by
  have : ∫ x, (σ x * f x - c * σ x) - g0 * (ρ x * f x - c * ρ x) ∂ν ≤ 0 := by
    refine integral_nonpos_of_ae (pos.mono fun x hx => ?_)
    show σ x * f x - c * σ x - g0 * (ρ x * f x - c * ρ x) ≤ 0
    have e : σ x * f x - c * σ x - g0 * (ρ x * f x - c * ρ x) = ρ x * ((f x - c) * (g x - g0)) := by rw [h x hx]; ring
    exact e.trans_le (sign x hx)
  have i1 : Integrable (fun x => σ x * f x - c * σ x) ν := iσf.sub (iσ.const_mul c)
  have i2 : Integrable (fun x => ρ x * f x - c * ρ x) ν := iρf.sub (iρ.const_mul c)
  rw [integral_sub i1 (i2.const_mul g0), integral_const_mul, integral_sub iσf (iσ.const_mul c),
    integral_sub iρf (iρ.const_mul c), integral_const_mul, integral_const_mul, mean, sub_self, zero_sub, neg_nonpos] at this
  nlinarith [nonneg_of_mul_nonneg_right this g00]

lemma ps_exp2 {v w : ℝ} (v0 : 0 < v) (h : v ≤ w) : (exp v - 1 - v) / v ^ 2 ≤ (exp w - 1 - w) / w ^ 2 := by
  have mono : ∀ (g g' : ℝ → ℝ), (∀ x, HasDerivAt g (g' x) x) → g 0 = 0 → (∀ x, 0 ≤ x → 0 ≤ g' x) → ∀ x, 0 ≤ x → 0 ≤ g x := by
    intro g g' d g0 p x x0
    have : MonotoneOn g (Ici 0) := monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici 0)
      (fun x _ => (d x).continuousAt.continuousWithinAt) (fun x _ => (d x).hasDerivWithinAt)
      (fun x hx => p x (interior_subset hx))
    exact g0 ▸ this self_mem_Ici x0 x0
  have h1 : ∀ x : ℝ, 0 ≤ x → 0 ≤ (x - 1) * exp x + 1 := by
    refine mono _ (fun x => x * exp x) (fun x => ?_) (by simp) (fun x hx => mul_nonneg hx (exp_pos _).le)
    exact ((((hasDerivAt_id x).sub_const 1).mul (hasDerivAt_exp x)).add_const 1).congr_deriv (by simp; ring)
  have h2 : ∀ x : ℝ, 0 ≤ x → 0 ≤ (x - 2) * exp x + x + 2 := by
    refine mono _ (fun x => (x - 1) * exp x + 1) (fun x => ?_) (by simp) h1
    exact (((((hasDerivAt_id x).sub_const 2).mul (hasDerivAt_exp x)).add (hasDerivAt_id x)).add_const 2).congr_deriv (by simp; ring)
  have : MonotoneOn (fun x => (exp x - 1 - x) / x ^ 2) (Ioi 0) := by
    have d : ∀ x : ℝ, 0 < x → HasDerivAt (fun x => (exp x - 1 - x) / x ^ 2)
        (((x - 2) * exp x + x + 2) / x ^ 3) x := fun x x0 => by
      refine ((((hasDerivAt_exp x).sub_const 1).sub (hasDerivAt_id x)).div (hasDerivAt_pow 2 x) (pow_ne_zero 2 x0.ne')).congr_deriv ?_
      simp only [Pi.sub_apply, id]; push_cast; field_simp; ring
    refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ioi 0) (fun x hx => (d x hx).continuousAt.continuousWithinAt)
      (fun x hx => (d x (interior_subset hx)).hasDerivWithinAt) (fun x hx => ?_)
    have x0 : 0 < x := interior_subset hx
    exact div_nonneg (h2 x x0.le) (pow_nonneg x0.le 3)
  exact this v0 (v0.trans_le h) h

lemma ps_ed_le {v k : ℝ} (v0 : 0 < v) (k0 : 0 ≤ k) (k2 : k ≤ 2) : ed v ≤ v ^ k := by
  have h := Jf_le v0.le
  have e : ed v = Jf v := rfl
  rcases le_total v 1 with c | c
  · rw [e]; refine h.2.trans ?_
    rw [← rpow_two]; exact rpow_le_rpow_of_exponent_ge v0 c k2
  · rw [e]; exact h.1.trans (one_le_rpow c k0)

/-- integrals of `ed(sx) x^p` for `p ∈ [b-1, b]` -/
lemma ps_ed_int {a b s p : ℝ} {ν : Measure ℝ} (hb : 0 < b) (hab : b < a) (hs : a + b < 1) (P : WP a b ν) (s0 : 0 < s)
    (p1 : b - 1 ≤ p) (p2 : p ≤ b) : Integrable (fun x => ed (s * x) * x ^ p) ν := by
  have i1 : HasMom ν (1:ℝ) := ad_mom hb hab hs P le_rfl (by norm_num)
  refine (i1.const_mul (s ^ (1 - p))).mono' (by unfold ed; fun_prop) (P.pos.mono fun x hx => ?_)
  have v0 := mul_pos s0 hx
  rw [Real.norm_of_nonneg (mul_nonneg (ed_pos v0).le (rpow_nonneg hx.le _))]
  refine (mul_le_mul_of_nonneg_right (ps_ed_le (k := 1 - p) v0 (by linarith) (by linarith)) (rpow_nonneg hx.le _)).trans_eq ?_
  rw [mul_rpow s0.le hx.le, mul_assoc, ← rpow_add hx]; ring_nf

/-- the basic data at `s = e^t` -/
lemma ps_base {a b : ℝ} {φ : ℝ → ℝ} (hb : 0 < b) (hab : b < a) (hs : a + b < 1) (p : Pr a b φ) (t : ℝ) :
    let s := exp t; let A := Tr (dens φ) a s; let B := Tr (dens φ) b s; let u := sl a (dens φ) t; let w := sl b (dens φ) t
    0 < A ∧ 0 < B ∧ 0 < Tm (dens φ) 2 s ∧ Pp a b (dens φ) t = A / s ^ b ∧ Qp a b (dens φ) t = B / s ^ a ∧
    s * Tm (dens φ) (1 + a) s = (1 - u) * A ∧ s * Tm (dens φ) (1 + b) s = (1 - w) * B ∧
    s ^ 2 * Tm (dens φ) 2 s = (2 - u - w) * (A * B) := by
  intro s A B u w
  have P := p.wp
  have m : ∀ q, 1 ≤ q → q ≤ 3 → HasMom (dens φ) q := fun q => ad_mom hb hab hs P
  have a0 : 0 < a := hb.trans hab
  have s0 : 0 < s := exp_pos t
  have ia := m (1 + a) (by linarith) (by linarith)
  have ib := m (1 + b) (by linarith) (by linarith)
  have A0 : 0 < A := ra_tr_pos P s0 ia
  have B0 : 0 < B := ra_tr_pos P s0 ib
  have eu : s * Tm (dens φ) (1 + a) s = (1 - u) * A := by
    have : u = 1 - s * Tm (dens φ) (1 + a) s / A := ad_sl a (dens φ) t
    rw [this]; field_simp; ring
  have ew : s * Tm (dens φ) (1 + b) s = (1 - w) * B := by
    have : w = 1 - s * Tm (dens φ) (1 + b) s / B := ad_sl b (dens φ) t
    rw [this]; field_simp; ring
  refine ⟨A0, B0, Tm_pos P s0.le (m 2 (by norm_num) (by norm_num)), ad_Pp a b (dens φ) t, ad_Qp a b (dens φ) t, eu, ew, ?_⟩
  have h := ad_prod hb hab hs P s0
  change s * Tm (dens φ) 2 s = Tm (dens φ) (1 + a) s * B + Tm (dens φ) (1 + b) s * A at h
  linear_combination s * h + B * eu + A * ew

/-- tilted moments as ratios -/
lemma ps_Mj {a b j : ℝ} {φ : ℝ → ℝ} (hb : 0 < b) (hab : b < a) (hs : a + b < 1) (p : Pr a b φ) (t : ℝ)
    (j1 : -1 ≤ j) (j2 : j ≤ 1) :
    Mt (dens φ) j t = exp t ^ j * Tm (dens φ) (2 + j) (exp t) / Tm (dens φ) 2 (exp t) :=
  ad_Mt p.wp.pos j t (ad_mom hb hab hs p.wp (by linarith) (by linarith))

lemma ps_Mj_pos {a b j : ℝ} {φ : ℝ → ℝ} (hb : 0 < b) (hab : b < a) (hs : a + b < 1) (p : Pr a b φ) (t : ℝ)
    (j1 : -1 ≤ j) (j2 : j ≤ 1) : 0 < Mt (dens φ) j t := by
  rw [ps_Mj hb hab hs p t j1 j2]
  have m : ∀ q, 1 ≤ q → q ≤ 3 → HasMom (dens φ) q := fun q => ad_mom hb hab hs p.wp
  exact div_pos (mul_pos (rpow_pos_of_pos (exp_pos t) _) (Tm_pos p.wp (exp_pos t).le (m _ (by linarith) (by linarith))))
    (Tm_pos p.wp (exp_pos t).le (m 2 (by norm_num) (by norm_num)))

/-- the first tilted mean, and `g = q h M_{-n}` -/
theorem ps_M1 {a b : ℝ} {φ : ℝ → ℝ} (hb : 0 < b) (hab : b < a) (hs : a + b < 1) (p : Pr a b φ) (t : ℝ) :
    let u := sl a (dens φ) t; let w := sl b (dens φ) t; let P := Pp a b (dens φ) t; let q := Qp a b (dens φ) t
    Mt (dens φ) 1 t = 1 - 2 * (1 - u) * (1 - w) / (2 - u - w) + P * Mt (dens φ) b t + q * Mt (dens φ) a t ∧
    q * (2 - u - w) * Mt (dens φ) (-(1 - a)) t = 1 - u ∧ 0 < 2 - u - w := by
  intro u w P q
  obtain ⟨A0, B0, T0, eP, eq, eu, ew, eh⟩ := ps_base hb hab hs p t
  have a0 : 0 < a := hb.trans hab
  have s0 := exp_pos t
  have H := adm hb hab hs p t
  have h0 : 0 < 2 - u - w := by have h1 := H.u1; have h2 := H.wu; show 0 < 2 - sl a _ t - sl b _ t; linarith
  have Sa := rpow_pos_of_pos s0 a
  have Sb := rpow_pos_of_pos s0 b
  refine ⟨?_, ?_, h0⟩
  · have e3 := ad_prod' hb hab hs p.wp s0
    rw [ps_Mj hb hab hs p t (j := 1) (by norm_num) le_rfl, ps_Mj hb hab hs p t (j := b) (by linarith) (by linarith),
      ps_Mj hb hab hs p t (j := a) (by linarith) (by linarith), rpow_one,
      show (2:ℝ) + 1 = 3 by norm_num, show P = _ from eP, show q = _ from eq]
    change exp t ^ 2 * _ = (2 - u - w) * _ at eh
    change exp t * _ = (1 - u) * _ at eu
    change exp t * _ = (1 - w) * _ at ew
    set s := exp t
    set T2 := Tm (dens φ) 2 s
    set T3 := Tm (dens φ) 3 s
    set Ta := Tm (dens φ) (2 + a) s
    set Tb := Tm (dens φ) (2 + b) s
    set A := Tr (dens φ) a s
    set B := Tr (dens φ) b s
    have key : s ^ 3 * T3 = s ^ 2 * T2 + s ^ 2 * Ta * B + s ^ 2 * Tb * A - 2 * ((1 - u) * A) * ((1 - w) * B) := by
      rw [← eu, ← ew]; linear_combination s ^ 2 * e3
    have e1 : s * T3 / T2 = s ^ 3 * T3 / ((2 - u - w) * (A * B)) := by rw [← eh]; field_simp
    have e2 : B / s ^ a * (s ^ a * Ta / T2) = s ^ 2 * Ta * B / ((2 - u - w) * (A * B)) := by rw [← eh]; field_simp
    have e4 : A / s ^ b * (s ^ b * Tb / T2) = s ^ 2 * Tb * A / ((2 - u - w) * (A * B)) := by rw [← eh]; field_simp
    have e5 : 2 * (1 - u) * (1 - w) / (2 - u - w) = 2 * ((1 - u) * A) * ((1 - w) * B) / ((2 - u - w) * (A * B)) := by field_simp
    rw [e1, e2, e4, e5, key, eh]
    have D0 : (2 - u - w) * (A * B) ≠ 0 := (mul_pos h0 (mul_pos A0 B0)).ne'
    generalize hD : (2 - u - w) * (A * B) = D at D0 ⊢
    field_simp
    ring
  · have eT : Tm (dens φ) (2 + -(1 - a)) (exp t) = Tm (dens φ) (1 + a) (exp t) := by ring_nf
    rw [ps_Mj hb hab hs p t (j := -(1 - a)) (by linarith) (by linarith), eT, show q = _ from eq]
    change exp t ^ 2 * _ = (2 - u - w) * _ at eh
    change exp t * _ = (1 - u) * _ at eu
    have es : exp t ^ (-(1 - a)) = exp t ^ a / exp t := by
      rw [show -(1 - a) = a - 1 by ring, rpow_sub s0, rpow_one]
    rw [es]
    set s := exp t
    set T2 := Tm (dens φ) 2 s
    set T1 := Tm (dens φ) (1 + a) s
    set A := Tr (dens φ) a s
    set B := Tr (dens φ) b s
    have e : B / s ^ a * (2 - u - w) * (s ^ a / s * T1 / T2) = (2 - u - w) * B * (s * T1) / (s ^ 2 * T2) := by field_simp
    rw [e, eu, eh]; field_simp

/-- `M_b ≤ w / P` -/
theorem ps_Mb_le {a b : ℝ} {φ : ℝ → ℝ} (hb : 0 < b) (hab : b < a) (hs : a + b < 1) (p : Pr a b φ) (t : ℝ) :
    Pp a b (dens φ) t * Mt (dens φ) b t ≤ sl b (dens φ) t := by
  obtain ⟨A0, B0, T0, eP, eq, eu, ew, eh⟩ := ps_base hb hab hs p t
  have a0 : 0 < a := hb.trans hab
  have s0 := exp_pos t
  have P := p.wp
  have m : ∀ q, 1 ≤ q → q ≤ 3 → HasMom (dens φ) q := fun q => ad_mom hb hab hs P
  have ib := m (1 + b) (by linarith) (by linarith)
  set s := exp t with hsdef
  set c := Mt (dens φ) b t with hc
  have c0 : 0 < c := ps_Mj_pos hb hab hs p t (by linarith) (by linarith)
  set v0 := c ^ b⁻¹ with hv0
  have v00 : 0 < v0 := rpow_pos_of_pos c0 _
  have ev0 : v0 ^ b = c := by rw [hv0, ← rpow_mul c0.le, inv_mul_cancel₀ hb.ne', rpow_one]
  have i0 := ps_ed_int hb hab hs P s0 (p := 0) (by linarith) hb.le
  have ib' := ps_ed_int hb hab hs P s0 (p := b) (by linarith) le_rfl
  simp only [rpow_zero, mul_one] at i0
  obtain ⟨j0, e0⟩ := ad_mt P.pos (j := 0) s0 (by simpa using m 2 (by norm_num) (by norm_num))
  obtain ⟨jb, e1⟩ := ad_mt P.pos (j := b) s0 (m (2 + b) (by linarith) (by linarith))
  simp only [rpow_zero, mul_one, one_mul, add_zero] at j0 e0
  have ρf : (fun x => ed (s * x) * (s * x) ^ b) =ᵐ[dens φ] fun x => s ^ b * (ed (s * x) * x ^ b) :=
    P.pos.mono fun x hx => by simp only [mul_rpow s0.le hx.le]; ring
  have key := ps_thresh (ν := dens φ) (ρ := fun x => ed (s * x)) (σ := fun x => x ^ 2 * exp (-(s * x)))
    (f := fun x => (s * x) ^ b) (g := fun x => x ^ 2 * exp (-(s * x)) / ed (s * x))
    (c := c) (g0 := (v0 / s) ^ 2 * exp (-v0) / ed v0) P.pos i0 ((ib'.const_mul (s ^ b)).congr ρf.symm) j0 jb
    (fun x hx => (div_mul_cancel₀ _ (ed_pos (mul_pos s0 hx)).ne').symm)
    (fun x hx => by
      have v1 := mul_pos s0 hx
      refine mul_nonpos_of_nonneg_of_nonpos (ed_pos v1).le ?_
      have G : ∀ y, 0 < y → (y / s) ^ 2 * exp (-y) / ed y = (s ^ 2)⁻¹ * (1 / ((exp y - 1 - y) / y ^ 2)) := by
        intro y y0
        have e : ed y = exp (-y) * (exp y - 1 - y) := by
          have : exp (-y) * exp y = 1 := by rw [← exp_add]; simp
          unfold ed; linear_combination -this
        have : 0 < exp y - 1 - y := by linarith [add_one_lt_exp y0.ne']
        rw [e]; field_simp
      have Gx : x ^ 2 * exp (-(s * x)) / ed (s * x) = (s ^ 2)⁻¹ * (1 / ((exp (s * x) - 1 - s * x) / (s * x) ^ 2)) := by
        rw [← G _ v1, mul_div_cancel_left₀ _ s0.ne']
      have pos : ∀ y : ℝ, 0 < y → 0 < (exp y - 1 - y) / y ^ 2 := fun y y0 =>
        div_pos (by linarith [add_one_lt_exp y0.ne']) (pow_pos y0 2)
      rw [Gx, G _ v00, ← ev0]
      have s2 : (0:ℝ) ≤ (s ^ 2)⁻¹ := by positivity
      rcases le_total (s * x) v0 with h | h
      · exact mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.2 (rpow_le_rpow v1.le h hb.le))
          (sub_nonneg.2 (mul_le_mul_of_nonneg_left (one_div_le_one_div_of_le (pos _ v1) (ps_exp2 v1 h)) s2))
      · exact mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.2 (rpow_le_rpow v00.le h hb.le))
          (sub_nonpos.2 (mul_le_mul_of_nonneg_left (one_div_le_one_div_of_le (pos _ v00) (ps_exp2 v00 h)) s2)))
    (by
      have ec : c = s ^ b * Tm (dens φ) (2 + b) s / Tm (dens φ) 2 s := ps_Mj hb hab hs p t (by linarith) (by linarith)
      rw [e1, ad_mt0, ec]
      field_simp)
    (div_pos (mul_pos (pow_pos (div_pos v00 s0) 2) (exp_pos _)) (ed_pos v00))
  rw [integral_congr_ae ρf, integral_const_mul] at key
  have e0' : ∫ x, ed (s * x) ∂(dens φ) = Tr (dens φ) a s * Tr (dens φ) b s :=
    transform_eq P (m (1 + a) (by linarith) (by linarith)) ib s0
  have le : ∫ x, ed (s * x) * x ^ b ∂(dens φ) = sl b (dens φ) t * Tr (dens φ) b s := by
    have h := (Ej_int P.pos s0 (p := b) ib).2
    change ∫ x, ed (s * x) * x ^ b ∂(dens φ) = Tr (dens φ) b s - s * Tm (dens φ) (1 + b) s at h
    rw [h, ew]; ring
  rw [e0', le] at key
  have Sb := rpow_pos_of_pos s0 b
  rw [eP]
  have : c * (Tr (dens φ) a s / s ^ b) * (s ^ b * Tr (dens φ) b s) ≤ sl b (dens φ) t * (s ^ b * Tr (dens φ) b s) := by
    refine (show _ = c * (Tr (dens φ) a s * Tr (dens φ) b s) by field_simp).trans_le (key.trans_eq (by ring))
  have := le_of_mul_le_mul_right this (mul_pos Sb B0)
  linarith
end
end Smol1
