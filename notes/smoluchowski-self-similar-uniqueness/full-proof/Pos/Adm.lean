import Pos.Adm2
/-! Contract theorems `PQ_deriv`, `adm`, `chord`, `start`. -/
open MeasureTheory Set Filter Topology Real Bio.smoluchowski_self_similar_uniqueness
namespace Smol1
noncomputable section

lemma ad_exp (a t : ℝ) : exp (-(a * t)) = (exp t ^ a)⁻¹ := by
  rw [← exp_mul, ← exp_neg]; ring_nf

lemma ad_Pp (a b : ℝ) (ν : Measure ℝ) (t : ℝ) : Pp a b ν t = Tr ν a (exp t) / exp t ^ b := by
  rw [Pp, ad_exp, inv_mul_eq_div]
lemma ad_Qp (a b : ℝ) (ν : Measure ℝ) (t : ℝ) : Qp a b ν t = Tr ν b (exp t) / exp t ^ a := by
  rw [Qp, ad_exp, inv_mul_eq_div]
lemma ad_sl (j : ℝ) (ν : Measure ℝ) (t : ℝ) : sl j ν t = 1 - exp t * Tm ν (1 + j) (exp t) / Tr ν j (exp t) := rfl

lemma ad_mt {ν : Measure ℝ} (pos : ∀ᵐ x ∂ν, 0 < x) {j s : ℝ} (s0 : 0 < s) (i : HasMom ν (2 + j)) :
    Integrable (fun x => x ^ 2 * exp (-(s * x)) * (s * x) ^ j) ν ∧
      ∫ x, x ^ 2 * exp (-(s * x)) * (s * x) ^ j ∂ν = s ^ j * Tm ν (2 + j) s := by
  have e : (fun x => s ^ j * (x ^ (2 + j) * exp (-(s * x)))) =ᵐ[ν] fun x => x ^ 2 * exp (-(s * x)) * (s * x) ^ j :=
    pos.mono fun x hx => by
      simp only [mul_rpow s0.le hx.le, rpow_add hx, rpow_two]; ring
  refine ⟨((exp_int pos s0.le i).const_mul _).congr e, ?_⟩
  rw [← integral_congr_ae e, integral_const_mul]; rfl

lemma ad_mt0 {ν : Measure ℝ} {s : ℝ} : ∫ x, x ^ 2 * exp (-(s * x)) ∂ν = Tm ν 2 s := by
  simp only [Tm, rpow_two]

lemma ad_mt0i {ν : Measure ℝ} (pos : ∀ᵐ x ∂ν, 0 < x) {s : ℝ} (s0 : 0 ≤ s) (i : HasMom ν (2:ℝ)) :
    Integrable (fun x => x ^ 2 * exp (-(s * x))) ν :=
  (exp_int pos s0 i).congr (.of_forall fun x => by simp only [rpow_two])

lemma ad_Mt {ν : Measure ℝ} (pos : ∀ᵐ x ∂ν, 0 < x) (j t : ℝ) (i : HasMom ν (2 + j)) :
    Mt ν j t = exp t ^ j * Tm ν (2 + j) (exp t) / Tm ν 2 (exp t) := by
  rw [Mt, ← (ad_mt pos (exp_pos t) i).2, ← ad_mt0]
  simp only [mul_comm]

lemma ad_Mt1 {ν : Measure ℝ} (pos : ∀ᵐ x ∂ν, 0 < x) (t : ℝ) (i : HasMom ν (3:ℝ)) :
    Mt ν 1 t = exp t * Tm ν 3 (exp t) / Tm ν 2 (exp t) := by
  rw [ad_Mt pos 1 t (by norm_num; exact i), rpow_one]; norm_num

theorem PQ_deriv {a b : ℝ} {φ : ℝ → ℝ} (hb : 0 < b) (hab : b < a) (hs : a + b < 1) (p : Pr a b φ) (t : ℝ) :
    HasDerivAt (Pp a b (dens φ)) (Pp a b (dens φ) t * (1 - sl a (dens φ) t - b)) t ∧
    HasDerivAt (Qp a b (dens φ)) (Qp a b (dens φ) t * (1 - a - sl b (dens φ) t)) t ∧
    HasDerivAt (sl b (dens φ)) ((1 - sl b (dens φ) t) * (Pp a b (dens φ) t * Mt (dens φ) b t *
      (1 + (1 - sl a (dens φ) t) / (1 - sl b (dens φ) t)) - sl b (dens φ) t)) t := by
  have P := p.wp
  have m : ∀ q, 1 ≤ q → q ≤ 3 → HasMom (dens φ) q := fun q => ad_mom hb hab hs P
  have ia := m (1 + a) (by linarith) (by linarith)
  have ib := m (1 + b) (by linarith) (by linarith)
  have s0 := exp_pos t
  have A0 := ra_tr_pos P s0 ia
  have B0 := ra_tr_pos P s0 ib
  have T2 := Tm_pos P s0.le (m 2 (by norm_num) (by norm_num))
  have T1a := Tm_pos P s0.le ia
  have T1b := Tm_pos P s0.le ib
  have dA := (tr_deriv P.pos s0 ia).comp t (hasDerivAt_exp t)
  have dB := (tr_deriv P.pos s0 ib).comp t (hasDerivAt_exp t)
  refine ⟨?_, ?_, ?_⟩
  · have h := (((hasDerivAt_id t).const_mul b).neg.exp).mul dA
    refine h.congr_deriv ?_
    simp only [id, Pi.neg_apply, Function.comp]
    rw [ad_Pp, ad_sl, ad_exp, show Td (dens φ) a (exp t) = Tm (dens φ) (1 + a) (exp t) from rfl]
    field_simp
    ring
  · have h := (((hasDerivAt_id t).const_mul a).neg.exp).mul dB
    refine h.congr_deriv ?_
    simp only [id, Pi.neg_apply, Function.comp]
    rw [ad_Qp, ad_sl, ad_exp, show Td (dens φ) b (exp t) = Tm (dens φ) (1 + b) (exp t) from rfl]
    field_simp
    ring
  · have dT := (Tm_deriv P.pos s0 ib (m _ (by linarith) (by linarith))).comp t (hasDerivAt_exp t)
    have h := (((hasDerivAt_exp t).mul dT).div dB B0.ne').const_sub 1
    refine h.congr_deriv ?_
    have e := ad_prod hb hab hs P s0
    rw [ad_Pp, ad_sl, ad_sl, ad_Mt P.pos b t (m _ (by linarith) (by linarith)),
      show 1 + b + 1 = 2 + b by ring]
    simp only [Function.comp, Pi.mul_apply]
    rw [show Td (dens φ) b (exp t) = Tm (dens φ) (1 + b) (exp t) from rfl]
    have β0 := rpow_pos_of_pos s0 b
    generalize Tm (dens φ) (2 + b) (exp t) = U at *
    generalize Tm (dens φ) (1 + a) (exp t) = V at *
    generalize Tm (dens φ) (1 + b) (exp t) = W at *
    generalize Tm (dens φ) 2 (exp t) = Z at *
    generalize Tr (dens φ) a (exp t) = A at *
    generalize Tr (dens φ) b (exp t) = B at *
    generalize exp t ^ b = β at *
    generalize exp t = s at *
    have eZ : Z = (V * B + W * A) / s := by rw [← e]; field_simp
    have n : V * B + W * A ≠ 0 := by positivity
    rw [eZ]
    field_simp
    ring

set_option maxHeartbeats 400000 in
lemma ad_L1 {a b : ℝ} {φ : ℝ → ℝ} (hb : 0 < b) (hab : b < a) (hs : a + b < 1) (p : Pr a b φ) (t : ℝ) :
    Qp a b (dens φ) t ≤ (6 * (1 - a)) ^ (1 - a) * a ^ a / 2 ∧ Qp a b (dens φ) t ≤ 1 / min (4 ^ a) 2 ∧
    Qp a b (dens φ) t ≤ 1 / 2 ^ a ∧ Pp a b (dens φ) t ≤ 1 / 2 ^ b := by
  have P := p.wp
  have := P.sfin
  have m : ∀ q, 1 ≤ q → q ≤ 3 → HasMom (dens φ) q := fun q => ad_mom hb hab hs P
  have a0 : 0 < a := hb.trans hab
  have a1 : a < 1 := by linarith
  have b2 : b < 1 / 2 := by linarith
  have ia := m (1 + a) (by linarith) (by linarith)
  have ib := m (1 + b) (by linarith) (by linarith)
  have i2 := m 2 (by norm_num) (by norm_num)
  have i3 := m 3 (by norm_num) le_rfl
  have s0 := exp_pos t
  have A0 := ra_tr_pos P s0 ia
  have B0 := ra_tr_pos P s0 ib
  have T2 := Tm_pos P s0.le i2
  have T3 := Tm_pos P s0.le i3
  have T1a := Tm_pos P s0.le ia
  have T1b := Tm_pos P s0.le ib
  have T2a := Tm_pos P s0.le (m (2 + a) (by linarith) (by linarith))
  have T2b := Tm_pos P s0.le (m (2 + b) (by linarith) (by linarith))
  have prod := ad_prod hb hab hs P s0
  have prod' := ad_prod' hb hab hs P s0
  obtain ⟨jEa, eEa⟩ := Ej_int P.pos s0 ia
  obtain ⟨jEb, eEb⟩ := Ej_int P.pos s0 ib
  have Ea0 := Ej_pos P s0 ia
  have Eb0 := Ej_pos P s0 ib
  have slope := ad_slope P s0 hb.le hab.le ib ia
  have Edef : ∫ x, ed (exp t * x) ∂(dens φ) = Tr (dens φ) a (exp t) * Tr (dens φ) b (exp t) :=
    transform_eq P ia ib s0
  have jE : Integrable (fun x => ed (exp t * x)) (dens φ) :=
    (Ej_int P.pos s0 (p := 0) (by simpa using P.i1)).1.congr (.of_forall fun x => by simp)
  have ceilA : ∀ K, (∀ v, 0 < v → ed v ≤ K * v ^ a * k0 v) → Tr (dens φ) b (exp t) ≤ K * exp t ^ a := by
    intro K h
    have c := ad_ceil hb hab hs P s0 a0.le a1.le h
    refine le_of_mul_le_mul_left ?_ A0
    linarith
  have ceilB : ∀ K, (∀ v, 0 < v → ed v ≤ K * v ^ b * k0 v) → Tr (dens φ) a (exp t) ≤ K * exp t ^ b := by
    intro K h
    have c := ad_ceil hb hab hs P s0 hb.le (by linarith) h
    exact le_of_mul_le_mul_right c B0
  have hu : sl a (dens φ) t = 1 - exp t * Tm (dens φ) (1 + a) (exp t) / Tr (dens φ) a (exp t) := rfl
  have hw : sl b (dens φ) t = 1 - exp t * Tm (dens φ) (1 + b) (exp t) / Tr (dens φ) b (exp t) := rfl
  have uE : sl a (dens φ) t = Ej (dens φ) a (exp t) / Tr (dens φ) a (exp t) := by
    rw [hu, eEa]; field_simp
  have wE : sl b (dens φ) t = Ej (dens φ) b (exp t) / Tr (dens φ) b (exp t) := by
    rw [hw, eEb]; field_simp
  have w0 : 0 < sl b (dens φ) t := wE ▸ div_pos Eb0 B0
  have wu : sl b (dens φ) t ≤ sl a (dens φ) t := by
    rw [uE, wE, div_le_div_iff₀ B0 A0]; exact slope
  have g0 : 0 < 1 - sl a (dens φ) t := by rw [hu, sub_sub_cancel]; positivity
  have l0 : 0 < 1 - sl b (dens φ) t := by rw [hw, sub_sub_cancel]; positivity
  have h0 : 0 < 2 - sl a (dens φ) t - sl b (dens φ) t := by linarith
  have hM : Mt (dens φ) 1 t = exp t * Tm (dens φ) 3 (exp t) / Tm (dens φ) 2 (exp t) := ad_Mt1 P.pos t i3
  have M0 : 0 < Mt (dens φ) 1 t := by rw [hM]; positivity
  have hQ := ad_Qp a b (dens φ) t
  have hP := ad_Pp a b (dens φ) t
  have P0 : 0 < Pp a b (dens φ) t := by rw [hP]; exact div_pos A0 (rpow_pos_of_pos s0 b)
  have Q0 : 0 < Qp a b (dens φ) t := by rw [hQ]; exact div_pos B0 (rpow_pos_of_pos s0 a)
  have hh : 2 - sl a (dens φ) t - sl b (dens φ) t = exp t ^ 2 * Tm (dens φ) 2 (exp t) /
      (Tr (dens φ) a (exp t) * Tr (dens φ) b (exp t)) := by
    rw [hu, hw, eq_div_iff (by positivity)]
    field_simp
    linear_combination (-(exp t)) * prod
  -- ceilings
  have Q1 : Qp a b (dens φ) t ≤ (6 * (1 - a)) ^ (1 - a) * a ^ a / 2 := by
    rw [hQ, div_le_iff₀ (rpow_pos_of_pos s0 a)]
    exact ceilA _ fun v v0 => ad_ceil_K v0 a0 a1
  have Qs : a ≤ 1 / 2 → Qp a b (dens φ) t ≤ 1 / 4 ^ a := fun h => by
    rw [hQ, div_le_iff₀ (rpow_pos_of_pos s0 a)]
    exact ceilA _ fun v v0 => ad_ceil_small v0 a0 h
  have Qb : 1 / 2 ≤ a → Qp a b (dens φ) t ≤ 1 / 2 := fun h => by
    rw [hQ, div_le_iff₀ (rpow_pos_of_pos s0 a)]
    exact ceilA _ fun v v0 => ad_ceil_big v0 h a1
  have Q2 : Qp a b (dens φ) t ≤ 1 / min (4 ^ a) 2 := by
    rcases le_total a (1 / 2) with h | h
    · refine (Qs h).trans (one_div_le_one_div_of_le ?_ (min_le_left _ _))
      exact lt_min (by positivity) two_pos
    · refine (Qb h).trans (one_div_le_one_div_of_le ?_ (min_le_right _ _))
      exact lt_min (by positivity) two_pos
  have Q3 : Qp a b (dens φ) t ≤ 1 / 2 ^ a := by
    rcases le_total a (1 / 2) with h | h
    · exact (Qs h).trans (one_div_le_one_div_of_le (by positivity)
        (rpow_le_rpow (by norm_num) (by norm_num) a0.le))
    · refine (Qb h).trans (one_div_le_one_div_of_le (by positivity) ?_)
      conv_rhs => rw [← rpow_one (2:ℝ)]
      exact rpow_le_rpow_of_exponent_le (by norm_num) a1.le
  have P3 : Pp a b (dens φ) t ≤ 1 / 2 ^ b := by
    have h : Pp a b (dens φ) t ≤ 1 / 4 ^ b := by
      rw [hP, div_le_iff₀ (rpow_pos_of_pos s0 b)]
      exact ceilB _ fun v v0 => ad_ceil_small v0 hb b2.le
    exact h.trans (one_div_le_one_div_of_le (by positivity) (rpow_le_rpow (by norm_num) (by norm_num) hb.le))
  exact ⟨Q1, Q2, Q3, P3⟩

set_option maxHeartbeats 400000 in
lemma ad_L2 {a b : ℝ} {φ : ℝ → ℝ} (hb : 0 < b) (hab : b < a) (hs : a + b < 1) (p : Pr a b φ) (t : ℝ) :
    sl b (dens φ) t ≤ Pp a b (dens φ) t * (sl a (dens φ) t / Qp a b (dens φ) t) ^ (b / a) ∧
    Pp a b (dens φ) t * (2 * Pp a b (dens φ) t) ^ (b / (1 - b)) ≤ sl b (dens φ) t := by
  have P := p.wp
  have := P.sfin
  have m : ∀ q, 1 ≤ q → q ≤ 3 → HasMom (dens φ) q := fun q => ad_mom hb hab hs P
  have a0 : 0 < a := hb.trans hab
  have a1 : a < 1 := by linarith
  have b2 : b < 1 / 2 := by linarith
  have ia := m (1 + a) (by linarith) (by linarith)
  have ib := m (1 + b) (by linarith) (by linarith)
  have i2 := m 2 (by norm_num) (by norm_num)
  have i3 := m 3 (by norm_num) le_rfl
  have s0 := exp_pos t
  have A0 := ra_tr_pos P s0 ia
  have B0 := ra_tr_pos P s0 ib
  have T2 := Tm_pos P s0.le i2
  have T3 := Tm_pos P s0.le i3
  have T1a := Tm_pos P s0.le ia
  have T1b := Tm_pos P s0.le ib
  have T2a := Tm_pos P s0.le (m (2 + a) (by linarith) (by linarith))
  have T2b := Tm_pos P s0.le (m (2 + b) (by linarith) (by linarith))
  have prod := ad_prod hb hab hs P s0
  have prod' := ad_prod' hb hab hs P s0
  obtain ⟨jEa, eEa⟩ := Ej_int P.pos s0 ia
  obtain ⟨jEb, eEb⟩ := Ej_int P.pos s0 ib
  have Ea0 := Ej_pos P s0 ia
  have Eb0 := Ej_pos P s0 ib
  have slope := ad_slope P s0 hb.le hab.le ib ia
  have Edef : ∫ x, ed (exp t * x) ∂(dens φ) = Tr (dens φ) a (exp t) * Tr (dens φ) b (exp t) :=
    transform_eq P ia ib s0
  have jE : Integrable (fun x => ed (exp t * x)) (dens φ) :=
    (Ej_int P.pos s0 (p := 0) (by simpa using P.i1)).1.congr (.of_forall fun x => by simp)
  have ceilA : ∀ K, (∀ v, 0 < v → ed v ≤ K * v ^ a * k0 v) → Tr (dens φ) b (exp t) ≤ K * exp t ^ a := by
    intro K h
    have c := ad_ceil hb hab hs P s0 a0.le a1.le h
    refine le_of_mul_le_mul_left ?_ A0
    linarith
  have ceilB : ∀ K, (∀ v, 0 < v → ed v ≤ K * v ^ b * k0 v) → Tr (dens φ) a (exp t) ≤ K * exp t ^ b := by
    intro K h
    have c := ad_ceil hb hab hs P s0 hb.le (by linarith) h
    exact le_of_mul_le_mul_right c B0
  have hu : sl a (dens φ) t = 1 - exp t * Tm (dens φ) (1 + a) (exp t) / Tr (dens φ) a (exp t) := rfl
  have hw : sl b (dens φ) t = 1 - exp t * Tm (dens φ) (1 + b) (exp t) / Tr (dens φ) b (exp t) := rfl
  have uE : sl a (dens φ) t = Ej (dens φ) a (exp t) / Tr (dens φ) a (exp t) := by
    rw [hu, eEa]; field_simp
  have wE : sl b (dens φ) t = Ej (dens φ) b (exp t) / Tr (dens φ) b (exp t) := by
    rw [hw, eEb]; field_simp
  have w0 : 0 < sl b (dens φ) t := wE ▸ div_pos Eb0 B0
  have wu : sl b (dens φ) t ≤ sl a (dens φ) t := by
    rw [uE, wE, div_le_div_iff₀ B0 A0]; exact slope
  have g0 : 0 < 1 - sl a (dens φ) t := by rw [hu, sub_sub_cancel]; positivity
  have l0 : 0 < 1 - sl b (dens φ) t := by rw [hw, sub_sub_cancel]; positivity
  have h0 : 0 < 2 - sl a (dens φ) t - sl b (dens φ) t := by linarith
  have hM : Mt (dens φ) 1 t = exp t * Tm (dens φ) 3 (exp t) / Tm (dens φ) 2 (exp t) := ad_Mt1 P.pos t i3
  have M0 : 0 < Mt (dens φ) 1 t := by rw [hM]; positivity
  have hQ := ad_Qp a b (dens φ) t
  have hP := ad_Pp a b (dens φ) t
  have P0 : 0 < Pp a b (dens φ) t := by rw [hP]; exact div_pos A0 (rpow_pos_of_pos s0 b)
  have Q0 : 0 < Qp a b (dens φ) t := by rw [hQ]; exact div_pos B0 (rpow_pos_of_pos s0 a)
  have hh : 2 - sl a (dens φ) t - sl b (dens φ) t = exp t ^ 2 * Tm (dens φ) 2 (exp t) /
      (Tr (dens φ) a (exp t) * Tr (dens φ) b (exp t)) := by
    rw [hu, hw, eq_div_iff (by positivity)]
    field_simp
    linear_combination (-(exp t)) * prod
  -- slopes against ceilings
  have nn : ∀ x : ℝ, 0 < x → 0 ≤ ed (exp t * x) := fun x hx => (ed_pos (mul_pos s0 hx)).le
  have mom : ∀ j, 0 ≤ j → HasMom (dens φ) (1 + j) →
      Integrable (fun x => ed (exp t * x) * (exp t * x) ^ j) (dens φ) → 
      ∫ x, ed (exp t * x) * (exp t * x) ^ j ∂(dens φ) = exp t ^ j * Ej (dens φ) j (exp t) := by
    intro j _ _ _
    rw [Ej, ← integral_const_mul]
    refine integral_congr_ae (P.pos.mono fun x hx => ?_)
    simp only [mul_rpow s0.le hx.le]; ring
  have momi : ∀ j, HasMom (dens φ) (1 + j) →
      Integrable (fun x => ed (exp t * x) * (exp t * x) ^ j) (dens φ) := by
    intro j i
    refine ((Ej_int P.pos s0 i).1.const_mul (exp t ^ j)).congr (P.pos.mono fun x hx => ?_)
    simp only [mul_rpow s0.le hx.le]; ring
  have va := (mom a a0.le ia (momi a ia))
  have vb := (mom b hb.le ib (momi b ib))
  have wP : sl b (dens φ) t ≤ Pp a b (dens φ) t * (sl a (dens φ) t / Qp a b (dens φ) t) ^ (b / a) := by
    set c := sl a (dens φ) t / Qp a b (dens φ) t with hc
    have c0 : 0 < c := div_pos (w0.trans_le wu) Q0
    have e : ∀ x : ℝ, 0 < x → ((exp t * x) ^ a) ^ (b / a) = (exp t * x) ^ b := fun x hx => by
      rw [← rpow_mul (mul_pos s0 hx).le, mul_div_cancel₀ _ a0.ne']
    have e' : (fun x => ed (exp t * x) * (exp t * x) ^ b) =ᵐ[dens φ]
        fun x => ed (exp t * x) * ((exp t * x) ^ a) ^ (b / a) := P.pos.mono fun x hx => by
      simp only [e x hx]
    have h := ad_jen_le (ν := dens φ) P.pos (ρ := fun x => ed (exp t * x)) (f := fun x => (exp t * x) ^ a)
      (r := b / a) (c := c) jE (momi a ia) ((momi b ib).congr e')
      (fun x hx => ⟨nn x hx, rpow_pos_of_pos (mul_pos s0 hx) _⟩) c0
      (by
        rw [va, Edef, hc, uE, hQ]
        have := rpow_pos_of_pos s0 a
        field_simp)
      (by positivity) ((div_le_one a0).2 hab.le)
    rw [← integral_congr_ae e', vb, Edef] at h
    have β0 := rpow_pos_of_pos s0 b
    rw [wE, hP, div_le_iff₀ B0, div_mul_eq_mul_div, div_mul_eq_mul_div, le_div_iff₀ β0]
    linarith
  have Pw : Pp a b (dens φ) t * (2 * Pp a b (dens φ) t) ^ (b / (1 - b)) ≤ sl b (dens φ) t := by
    set c := sl b (dens φ) t / Pp a b (dens φ) t with hc
    have c0 : 0 < c := div_pos w0 P0
    have m0 : 0 < 1 - b := by linarith
    set r := -((1 - b) / b) with hr
    have e : ∀ x : ℝ, 0 < x → ((exp t * x) ^ b) ^ r = (exp t * x) ^ (b - 1) := fun x hx => by
      rw [← rpow_mul (mul_pos s0 hx).le, hr]
      congr 1; field_simp; ring
    have low : ∀ x : ℝ, 0 < x → 2 * (ed (exp t * x) * ((exp t * x) ^ b) ^ r) ≤ exp t ^ b * (k0 (exp t * x) * x ^ b) := by
      intro x hx
      have v0 := mul_pos s0 hx
      have h := ad_third v0
      have h2 : 2 * ed (exp t * x) ≤ exp t * x * k0 (exp t * x) := by
        have := mul_le_mul_of_nonneg_right (show (2:ℝ) ≤ 2 + exp t * x / 3 by linarith) (nn x hx)
        linarith
      rw [e x hx]
      refine (show _ = 2 * ed (exp t * x) * (exp t * x) ^ (b - 1) by ring).trans_le
        ((mul_le_mul_of_nonneg_right h2 (rpow_nonneg v0.le _)).trans_eq ?_)
      rw [rpow_sub v0, rpow_one, mul_rpow s0.le hx.le]
      field_simp
    have iB := (Tr_int P.pos s0 ib).const_mul (exp t ^ b)
    have ir : Integrable (fun x => ed (exp t * x) * ((exp t * x) ^ b) ^ r) (dens φ) := by
      refine int_le P.pos (by unfold ed; fun_prop) iB fun x hx => ?_
      have h := mul_nonneg (nn x hx) (rpow_nonneg (rpow_nonneg (mul_pos s0 hx).le b) r)
      exact ⟨h, by linarith [low x hx]⟩
    have h := ad_jen_ge (ν := dens φ) P.pos (ρ := fun x => ed (exp t * x)) (f := fun x => (exp t * x) ^ b)
      (r := r) (c := c) jE (momi b ib) ir
      (fun x hx => ⟨nn x hx, rpow_pos_of_pos (mul_pos s0 hx) _⟩) c0
      (by
        rw [vb, Edef, hc, wE, hP]
        have := rpow_pos_of_pos s0 b
        field_simp)
      (by rw [hr, neg_nonpos]; positivity)
    have h2 : 2 * ∫ x, ed (exp t * x) * ((exp t * x) ^ b) ^ r ∂(dens φ) ≤ exp t ^ b * Tr (dens φ) b (exp t) := by
      change _ ≤ exp t ^ b * ∫ x, k0 (exp t * x) * x ^ b ∂(dens φ)
      rw [← integral_const_mul, ← integral_const_mul]
      exact integral_mono_ae (ir.const_mul 2) iB (P.pos.mono low)
    rw [Edef] at h
    have β0 := rpow_pos_of_pos s0 b
    have h3 : 2 * Pp a b (dens φ) t ≤ c ^ ((1 - b) / b) := by
      have h4 : c ^ r * (2 * Tr (dens φ) a (exp t)) ≤ exp t ^ b :=
        le_of_mul_le_mul_right (by linarith) B0
      rw [hr, rpow_neg c0.le, inv_mul_le_iff₀ (rpow_pos_of_pos c0 _)] at h4
      rw [hP, mul_div_assoc', div_le_iff₀ β0]
      exact h4
    have h5 := rpow_le_rpow (by positivity) h3 (show 0 ≤ b / (1 - b) by positivity)
    rw [← rpow_mul c0.le, show (1 - b) / b * (b / (1 - b)) = 1 by field_simp, rpow_one, hc,
      le_div_iff₀ P0] at h5
    linarith
  exact ⟨wP, Pw⟩

set_option maxHeartbeats 400000 in
lemma ad_L3 {a b : ℝ} {φ : ℝ → ℝ} (hb : 0 < b) (hab : b < a) (hs : a + b < 1) (p : Pr a b φ) (t : ℝ) :
    Qp a b (dens φ) t * (2 - sl a (dens φ) t - sl b (dens φ) t) ≤ Mt (dens φ) 1 t ^ (1 - a) * (1 - sl a (dens φ) t) ∧
    (1 - sl a (dens φ) t) / (2 - sl a (dens φ) t - sl b (dens φ) t) ≤ Qp a b (dens φ) t * ((1 - sl b (dens φ) t) / (2 - sl a (dens φ) t - sl b (dens φ) t) / Pp a b (dens φ) t) ^ ((1 - a) / (1 - b)) ∧
    Mt (dens φ) a t ≤ Mt (dens φ) 1 t ^ a ∧ Mt (dens φ) b t ≤ Mt (dens φ) 1 t ^ b := by
  have P := p.wp
  have := P.sfin
  have m : ∀ q, 1 ≤ q → q ≤ 3 → HasMom (dens φ) q := fun q => ad_mom hb hab hs P
  have a0 : 0 < a := hb.trans hab
  have a1 : a < 1 := by linarith
  have b2 : b < 1 / 2 := by linarith
  have ia := m (1 + a) (by linarith) (by linarith)
  have ib := m (1 + b) (by linarith) (by linarith)
  have i2 := m 2 (by norm_num) (by norm_num)
  have i3 := m 3 (by norm_num) le_rfl
  have s0 := exp_pos t
  have A0 := ra_tr_pos P s0 ia
  have B0 := ra_tr_pos P s0 ib
  have T2 := Tm_pos P s0.le i2
  have T3 := Tm_pos P s0.le i3
  have T1a := Tm_pos P s0.le ia
  have T1b := Tm_pos P s0.le ib
  have T2a := Tm_pos P s0.le (m (2 + a) (by linarith) (by linarith))
  have T2b := Tm_pos P s0.le (m (2 + b) (by linarith) (by linarith))
  have prod := ad_prod hb hab hs P s0
  have prod' := ad_prod' hb hab hs P s0
  obtain ⟨jEa, eEa⟩ := Ej_int P.pos s0 ia
  obtain ⟨jEb, eEb⟩ := Ej_int P.pos s0 ib
  have Ea0 := Ej_pos P s0 ia
  have Eb0 := Ej_pos P s0 ib
  have slope := ad_slope P s0 hb.le hab.le ib ia
  have Edef : ∫ x, ed (exp t * x) ∂(dens φ) = Tr (dens φ) a (exp t) * Tr (dens φ) b (exp t) :=
    transform_eq P ia ib s0
  have jE : Integrable (fun x => ed (exp t * x)) (dens φ) :=
    (Ej_int P.pos s0 (p := 0) (by simpa using P.i1)).1.congr (.of_forall fun x => by simp)
  have ceilA : ∀ K, (∀ v, 0 < v → ed v ≤ K * v ^ a * k0 v) → Tr (dens φ) b (exp t) ≤ K * exp t ^ a := by
    intro K h
    have c := ad_ceil hb hab hs P s0 a0.le a1.le h
    refine le_of_mul_le_mul_left ?_ A0
    linarith
  have ceilB : ∀ K, (∀ v, 0 < v → ed v ≤ K * v ^ b * k0 v) → Tr (dens φ) a (exp t) ≤ K * exp t ^ b := by
    intro K h
    have c := ad_ceil hb hab hs P s0 hb.le (by linarith) h
    exact le_of_mul_le_mul_right c B0
  have hu : sl a (dens φ) t = 1 - exp t * Tm (dens φ) (1 + a) (exp t) / Tr (dens φ) a (exp t) := rfl
  have hw : sl b (dens φ) t = 1 - exp t * Tm (dens φ) (1 + b) (exp t) / Tr (dens φ) b (exp t) := rfl
  have uE : sl a (dens φ) t = Ej (dens φ) a (exp t) / Tr (dens φ) a (exp t) := by
    rw [hu, eEa]; field_simp
  have wE : sl b (dens φ) t = Ej (dens φ) b (exp t) / Tr (dens φ) b (exp t) := by
    rw [hw, eEb]; field_simp
  have w0 : 0 < sl b (dens φ) t := wE ▸ div_pos Eb0 B0
  have wu : sl b (dens φ) t ≤ sl a (dens φ) t := by
    rw [uE, wE, div_le_div_iff₀ B0 A0]; exact slope
  have g0 : 0 < 1 - sl a (dens φ) t := by rw [hu, sub_sub_cancel]; positivity
  have l0 : 0 < 1 - sl b (dens φ) t := by rw [hw, sub_sub_cancel]; positivity
  have h0 : 0 < 2 - sl a (dens φ) t - sl b (dens φ) t := by linarith
  have hM : Mt (dens φ) 1 t = exp t * Tm (dens φ) 3 (exp t) / Tm (dens φ) 2 (exp t) := ad_Mt1 P.pos t i3
  have M0 : 0 < Mt (dens φ) 1 t := by rw [hM]; positivity
  have hQ := ad_Qp a b (dens φ) t
  have hP := ad_Pp a b (dens φ) t
  have P0 : 0 < Pp a b (dens φ) t := by rw [hP]; exact div_pos A0 (rpow_pos_of_pos s0 b)
  have Q0 : 0 < Qp a b (dens φ) t := by rw [hQ]; exact div_pos B0 (rpow_pos_of_pos s0 a)
  have hh : 2 - sl a (dens φ) t - sl b (dens φ) t = exp t ^ 2 * Tm (dens φ) 2 (exp t) /
      (Tr (dens φ) a (exp t) * Tr (dens φ) b (exp t)) := by
    rw [hu, hw, eq_div_iff (by positivity)]
    field_simp
    linear_combination (-(exp t)) * prod
  -- the weight `x² e^{-sx}`
  have w2 := ad_mt0i P.pos s0.le i2
  have m1 := ad_mt P.pos s0 (j := 1) (by norm_num; exact i3)
  have J : ∀ j, HasMom (dens φ) (2 + j) → Mt (dens φ) j t =
      (∫ x, x ^ 2 * exp (-(exp t * x)) * (exp t * x) ^ j ∂(dens φ)) / Tm (dens φ) 2 (exp t) := fun j i => by
    rw [ad_Mt P.pos j t i, (ad_mt P.pos s0 i).2]
  have mean : ∫ x, x ^ 2 * exp (-(exp t * x)) * (exp t * x) ∂(dens φ)
      = Mt (dens φ) 1 t * ∫ x, x ^ 2 * exp (-(exp t * x)) ∂(dens φ) := by
    have h := J 1 (by norm_num; exact i3)
    simp only [rpow_one] at h
    rw [ad_mt0, h]; exact (div_mul_cancel₀ _ T2.ne').symm
  have i1' : Integrable (fun x => x ^ 2 * exp (-(exp t * x)) * (exp t * x)) (dens φ) := by
    simpa only [rpow_one] using m1.1
  have pw : ∀ x : ℝ, 0 < x → 0 ≤ x ^ 2 * exp (-(exp t * x)) ∧ 0 < exp t * x := fun x hx =>
    ⟨by positivity, mul_pos s0 hx⟩
  have Jup : ∀ j, 0 ≤ j → j ≤ 1 → HasMom (dens φ) (2 + j) → Mt (dens φ) j t ≤ Mt (dens φ) 1 t ^ j := by
    intro j j0 j1 i
    rw [J j i, div_le_iff₀ T2, ← ad_mt0]
    exact ad_jen_le P.pos w2 i1' (ad_mt P.pos s0 i).1 pw M0 mean j0 j1
  have Jlo : ∀ j, j ≤ 0 → HasMom (dens φ) (2 + j) → Mt (dens φ) 1 t ^ j ≤ Mt (dens φ) j t := by
    intro j j0 i
    rw [J j i, le_div_iff₀ T2, ← ad_mt0]
    exact ad_jen_ge P.pos w2 i1' (ad_mt P.pos s0 i).1 pw M0 mean j0
  have ma := m (2 + (a - 1)) (by linarith) (by linarith)
  have mb := m (2 + (b - 1)) (by linarith) (by linarith)
  have gh : (1 - sl a (dens φ) t) / (2 - sl a (dens φ) t - sl b (dens φ) t)
      = Qp a b (dens φ) t * Mt (dens φ) (a - 1) t := by
    rw [hh, hu, sub_sub_cancel, ad_Mt P.pos _ t ma, hQ, show 2 + (a - 1) = 1 + a by ring,
      rpow_sub s0, rpow_one]
    have := rpow_pos_of_pos s0 a
    field_simp
  have lh : (1 - sl b (dens φ) t) / (2 - sl a (dens φ) t - sl b (dens φ) t)
      = Pp a b (dens φ) t * Mt (dens φ) (b - 1) t := by
    rw [hh, hw, sub_sub_cancel, ad_Mt P.pos _ t mb, hP, show 2 + (b - 1) = 1 + b by ring,
      rpow_sub s0, rpow_one]
    have := rpow_pos_of_pos s0 b
    field_simp
  have I1 : Qp a b (dens φ) t * (2 - sl a (dens φ) t - sl b (dens φ) t)
      ≤ Mt (dens φ) 1 t ^ (1 - a) * (1 - sl a (dens φ) t) := by
    have h := mul_le_mul_of_nonneg_left (Jlo (a - 1) (by linarith) ma) Q0.le
    rw [← gh, le_div_iff₀ h0, show a - 1 = -(1 - a) by ring, rpow_neg M0.le] at h
    have k := rpow_pos_of_pos M0 (1 - a)
    have := mul_le_mul_of_nonneg_left h k.le
    refine (le_of_eq ?_).trans this
    field_simp
  have I2 : (1 - sl a (dens φ) t) / (2 - sl a (dens φ) t - sl b (dens φ) t) ≤ Qp a b (dens φ) t *
      ((1 - sl b (dens φ) t) / (2 - sl a (dens φ) t - sl b (dens φ) t) / Pp a b (dens φ) t)
        ^ ((1 - a) / (1 - b)) := by
    rw [gh, lh, mul_div_cancel_left₀ _ P0.ne']
    refine mul_le_mul_of_nonneg_left ?_ Q0.le
    have n0 : 0 < 1 - a := by linarith
    have n1 : 0 < 1 - b := by linarith
    have e : ∀ x : ℝ, 0 < x → ((exp t * x) ^ (b - 1)) ^ ((1 - a) / (1 - b)) = (exp t * x) ^ (a - 1) :=
      fun x hx => by
        rw [← rpow_mul (mul_pos s0 hx).le]
        congr 1; field_simp; ring
    have e' : (fun x => x ^ 2 * exp (-(exp t * x)) * (exp t * x) ^ (a - 1)) =ᵐ[dens φ]
        fun x => x ^ 2 * exp (-(exp t * x)) * ((exp t * x) ^ (b - 1)) ^ ((1 - a) / (1 - b)) :=
      P.pos.mono fun x hx => by simp only [e x hx]
    have c0 : 0 < Mt (dens φ) (b - 1) t := by
      rw [ad_Mt P.pos _ t mb]
      have := Tm_pos P s0.le mb
      positivity
    have h := ad_jen_le (ν := dens φ) P.pos (ρ := fun x => x ^ 2 * exp (-(exp t * x)))
      (f := fun x => (exp t * x) ^ (b - 1)) (r := (1 - a) / (1 - b)) (c := Mt (dens φ) (b - 1) t)
      w2 (ad_mt P.pos s0 mb).1 ((ad_mt P.pos s0 ma).1.congr e')
      (fun x hx => ⟨(pw x hx).1, rpow_pos_of_pos (mul_pos s0 hx) _⟩) c0
      (by rw [ad_mt0, J _ mb]; exact (div_mul_cancel₀ _ T2.ne').symm) (by positivity) ((div_le_one n1).2 (by linarith))
    rw [← integral_congr_ae e', ad_mt0] at h
    rw [J (a - 1) ma, div_le_iff₀ T2]
    exact h
  exact ⟨I1, I2, Jup a a0.le a1.le (m _ (by linarith) (by linarith)),
    Jup b hb.le (by linarith) (m _ (by linarith) (by linarith))⟩

set_option maxHeartbeats 400000 in
lemma ad_L4 {a b : ℝ} {φ : ℝ → ℝ} (hb : 0 < b) (hab : b < a) (hs : a + b < 1) (p : Pr a b φ) (t : ℝ) :
    Mt (dens φ) 1 t * (2 - sl a (dens φ) t - sl b (dens φ) t) ≤ 2 := by
  have P := p.wp
  have := P.sfin
  have m : ∀ q, 1 ≤ q → q ≤ 3 → HasMom (dens φ) q := fun q => ad_mom hb hab hs P
  have a0 : 0 < a := hb.trans hab
  have a1 : a < 1 := by linarith
  have b2 : b < 1 / 2 := by linarith
  have ia := m (1 + a) (by linarith) (by linarith)
  have ib := m (1 + b) (by linarith) (by linarith)
  have i2 := m 2 (by norm_num) (by norm_num)
  have i3 := m 3 (by norm_num) le_rfl
  have s0 := exp_pos t
  have A0 := ra_tr_pos P s0 ia
  have B0 := ra_tr_pos P s0 ib
  have T2 := Tm_pos P s0.le i2
  have T3 := Tm_pos P s0.le i3
  have T1a := Tm_pos P s0.le ia
  have T1b := Tm_pos P s0.le ib
  have T2a := Tm_pos P s0.le (m (2 + a) (by linarith) (by linarith))
  have T2b := Tm_pos P s0.le (m (2 + b) (by linarith) (by linarith))
  have prod := ad_prod hb hab hs P s0
  have prod' := ad_prod' hb hab hs P s0
  obtain ⟨jEa, eEa⟩ := Ej_int P.pos s0 ia
  obtain ⟨jEb, eEb⟩ := Ej_int P.pos s0 ib
  have Ea0 := Ej_pos P s0 ia
  have Eb0 := Ej_pos P s0 ib
  have slope := ad_slope P s0 hb.le hab.le ib ia
  have Edef : ∫ x, ed (exp t * x) ∂(dens φ) = Tr (dens φ) a (exp t) * Tr (dens φ) b (exp t) :=
    transform_eq P ia ib s0
  have jE : Integrable (fun x => ed (exp t * x)) (dens φ) :=
    (Ej_int P.pos s0 (p := 0) (by simpa using P.i1)).1.congr (.of_forall fun x => by simp)
  have ceilA : ∀ K, (∀ v, 0 < v → ed v ≤ K * v ^ a * k0 v) → Tr (dens φ) b (exp t) ≤ K * exp t ^ a := by
    intro K h
    have c := ad_ceil hb hab hs P s0 a0.le a1.le h
    refine le_of_mul_le_mul_left ?_ A0
    linarith
  have ceilB : ∀ K, (∀ v, 0 < v → ed v ≤ K * v ^ b * k0 v) → Tr (dens φ) a (exp t) ≤ K * exp t ^ b := by
    intro K h
    have c := ad_ceil hb hab hs P s0 hb.le (by linarith) h
    exact le_of_mul_le_mul_right c B0
  have hu : sl a (dens φ) t = 1 - exp t * Tm (dens φ) (1 + a) (exp t) / Tr (dens φ) a (exp t) := rfl
  have hw : sl b (dens φ) t = 1 - exp t * Tm (dens φ) (1 + b) (exp t) / Tr (dens φ) b (exp t) := rfl
  have uE : sl a (dens φ) t = Ej (dens φ) a (exp t) / Tr (dens φ) a (exp t) := by
    rw [hu, eEa]; field_simp
  have wE : sl b (dens φ) t = Ej (dens φ) b (exp t) / Tr (dens φ) b (exp t) := by
    rw [hw, eEb]; field_simp
  have w0 : 0 < sl b (dens φ) t := wE ▸ div_pos Eb0 B0
  have wu : sl b (dens φ) t ≤ sl a (dens φ) t := by
    rw [uE, wE, div_le_div_iff₀ B0 A0]; exact slope
  have g0 : 0 < 1 - sl a (dens φ) t := by rw [hu, sub_sub_cancel]; positivity
  have l0 : 0 < 1 - sl b (dens φ) t := by rw [hw, sub_sub_cancel]; positivity
  have h0 : 0 < 2 - sl a (dens φ) t - sl b (dens φ) t := by linarith
  have hM : Mt (dens φ) 1 t = exp t * Tm (dens φ) 3 (exp t) / Tm (dens φ) 2 (exp t) := ad_Mt1 P.pos t i3
  have M0 : 0 < Mt (dens φ) 1 t := by rw [hM]; positivity
  have hQ := ad_Qp a b (dens φ) t
  have hP := ad_Pp a b (dens φ) t
  have P0 : 0 < Pp a b (dens φ) t := by rw [hP]; exact div_pos A0 (rpow_pos_of_pos s0 b)
  have Q0 : 0 < Qp a b (dens φ) t := by rw [hQ]; exact div_pos B0 (rpow_pos_of_pos s0 a)
  have hh : 2 - sl a (dens φ) t - sl b (dens φ) t = exp t ^ 2 * Tm (dens φ) 2 (exp t) /
      (Tr (dens φ) a (exp t) * Tr (dens φ) b (exp t)) := by
    rw [hu, hw, eq_div_iff (by positivity)]
    field_simp
    linear_combination (-(exp t)) * prod
  have M1 : Mt (dens φ) 1 t * (2 - sl a (dens φ) t - sl b (dens φ) t) ≤ 2 := by
    have key : exp t ^ 3 * Tm (dens φ) 3 (exp t) ≤ 2 * (Tr (dens φ) a (exp t) * Tr (dens φ) b (exp t)) := by
      rw [← Edef, Tm, ← integral_const_mul, ← integral_const_mul]
      refine integral_mono_ae ((exp_int P.pos s0.le i3).const_mul _) (jE.const_mul 2) (P.pos.mono fun x hx => ?_)
      have v0 := mul_pos s0 hx
      have key : ∀ v : ℝ, 0 < v → v ^ 3 * exp (-v) ≤ 2 * ed v := by
        intro v v0
        have s := sum_le_exp_of_nonneg v0.le 7
        simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial] at s
        norm_num at s
        have poly : 0 ≤ 1 - 2 * v / 3 + v ^ 2 / 12 + v ^ 3 / 60 + v ^ 4 / 360 := by
          nlinarith [sq_nonneg (v - 2), sq_nonneg (v - 3), sq_nonneg (v ^ 2 - 4), mul_nonneg v0.le (sq_nonneg (v - 2)),
            mul_nonneg v0.le (sq_nonneg (v - 3)), sq_nonneg (v ^ 2 + 3 * v - 15)]
        have h : v ^ 3 ≤ 2 * (exp v - 1 - v) := by
          have := mul_nonneg (sq_nonneg v) poly
          linarith
        have i : exp (-v) * exp v = 1 := by rw [← exp_add, neg_add_cancel, exp_zero]
        have q := mul_le_mul_of_nonneg_right h (exp_pos (-v)).le
        refine q.trans_eq ?_
        unfold ed; linear_combination 2 * i
      refine (le_of_eq ?_).trans (key _ v0)
      have h3 : x ^ (3:ℝ) = x ^ 3 := by exact_mod_cast rpow_natCast x 3
      simp only [h3, mul_pow]; ring
    rw [hM, hh]
    rw [div_mul_div_comm, div_le_iff₀ (by positivity)]
    have := mul_le_mul_of_nonneg_right key T2.le
    linarith
  exact M1

set_option maxHeartbeats 400000 in
theorem adm {a b : ℝ} {φ : ℝ → ℝ} (hb : 0 < b) (hab : b < a) (hs : a + b < 1) (p : Pr a b φ) (t : ℝ) :
    Adm a b (Pp a b (dens φ) t) (Qp a b (dens φ) t) (sl a (dens φ) t) (sl b (dens φ) t) (Mt (dens φ) 1 t) := by
  have P := p.wp
  have := P.sfin
  have m : ∀ q, 1 ≤ q → q ≤ 3 → HasMom (dens φ) q := fun q => ad_mom hb hab hs P
  have a0 : 0 < a := hb.trans hab
  have a1 : a < 1 := by linarith
  have b2 : b < 1 / 2 := by linarith
  have ia := m (1 + a) (by linarith) (by linarith)
  have ib := m (1 + b) (by linarith) (by linarith)
  have i2 := m 2 (by norm_num) (by norm_num)
  have i3 := m 3 (by norm_num) le_rfl
  have s0 := exp_pos t
  have A0 := ra_tr_pos P s0 ia
  have B0 := ra_tr_pos P s0 ib
  have T2 := Tm_pos P s0.le i2
  have T3 := Tm_pos P s0.le i3
  have T1a := Tm_pos P s0.le ia
  have T1b := Tm_pos P s0.le ib
  have T2a := Tm_pos P s0.le (m (2 + a) (by linarith) (by linarith))
  have T2b := Tm_pos P s0.le (m (2 + b) (by linarith) (by linarith))
  have prod := ad_prod hb hab hs P s0
  have prod' := ad_prod' hb hab hs P s0
  obtain ⟨jEa, eEa⟩ := Ej_int P.pos s0 ia
  obtain ⟨jEb, eEb⟩ := Ej_int P.pos s0 ib
  have Ea0 := Ej_pos P s0 ia
  have Eb0 := Ej_pos P s0 ib
  have slope := ad_slope P s0 hb.le hab.le ib ia
  have Edef : ∫ x, ed (exp t * x) ∂(dens φ) = Tr (dens φ) a (exp t) * Tr (dens φ) b (exp t) :=
    transform_eq P ia ib s0
  have jE : Integrable (fun x => ed (exp t * x)) (dens φ) :=
    (Ej_int P.pos s0 (p := 0) (by simpa using P.i1)).1.congr (.of_forall fun x => by simp)
  have ceilA : ∀ K, (∀ v, 0 < v → ed v ≤ K * v ^ a * k0 v) → Tr (dens φ) b (exp t) ≤ K * exp t ^ a := by
    intro K h
    have c := ad_ceil hb hab hs P s0 a0.le a1.le h
    refine le_of_mul_le_mul_left ?_ A0
    linarith
  have ceilB : ∀ K, (∀ v, 0 < v → ed v ≤ K * v ^ b * k0 v) → Tr (dens φ) a (exp t) ≤ K * exp t ^ b := by
    intro K h
    have c := ad_ceil hb hab hs P s0 hb.le (by linarith) h
    exact le_of_mul_le_mul_right c B0
  have hu : sl a (dens φ) t = 1 - exp t * Tm (dens φ) (1 + a) (exp t) / Tr (dens φ) a (exp t) := rfl
  have hw : sl b (dens φ) t = 1 - exp t * Tm (dens φ) (1 + b) (exp t) / Tr (dens φ) b (exp t) := rfl
  have uE : sl a (dens φ) t = Ej (dens φ) a (exp t) / Tr (dens φ) a (exp t) := by
    rw [hu, eEa]; field_simp
  have wE : sl b (dens φ) t = Ej (dens φ) b (exp t) / Tr (dens φ) b (exp t) := by
    rw [hw, eEb]; field_simp
  have w0 : 0 < sl b (dens φ) t := wE ▸ div_pos Eb0 B0
  have wu : sl b (dens φ) t ≤ sl a (dens φ) t := by
    rw [uE, wE, div_le_div_iff₀ B0 A0]; exact slope
  have g0 : 0 < 1 - sl a (dens φ) t := by rw [hu, sub_sub_cancel]; positivity
  have l0 : 0 < 1 - sl b (dens φ) t := by rw [hw, sub_sub_cancel]; positivity
  have h0 : 0 < 2 - sl a (dens φ) t - sl b (dens φ) t := by linarith
  have hM : Mt (dens φ) 1 t = exp t * Tm (dens φ) 3 (exp t) / Tm (dens φ) 2 (exp t) := ad_Mt1 P.pos t i3
  have M0 : 0 < Mt (dens φ) 1 t := by rw [hM]; positivity
  have hQ := ad_Qp a b (dens φ) t
  have hP := ad_Pp a b (dens φ) t
  have P0 : 0 < Pp a b (dens φ) t := by rw [hP]; exact div_pos A0 (rpow_pos_of_pos s0 b)
  have Q0 : 0 < Qp a b (dens φ) t := by rw [hQ]; exact div_pos B0 (rpow_pos_of_pos s0 a)
  have hh : 2 - sl a (dens φ) t - sl b (dens φ) t = exp t ^ 2 * Tm (dens φ) 2 (exp t) /
      (Tr (dens φ) a (exp t) * Tr (dens φ) b (exp t)) := by
    rw [hu, hw, eq_div_iff (by positivity)]
    field_simp
    linear_combination (-(exp t)) * prod
  obtain ⟨Q1, Q2, Q3, P3⟩ := ad_L1 hb hab hs p t
  obtain ⟨wP, Pw⟩ := ad_L2 hb hab hs p t
  obtain ⟨I1, I2, Ma0, Mb0⟩ := ad_L3 hb hab hs p t
  have M1 := ad_L4 hb hab hs p t
  -- the second moment identity
  have mM : 1 ≤ max 1 (Mt (dens φ) 1 t) := le_max_left _ _
  have Mb1 : Mt (dens φ) b t ≤ max 1 (Mt (dens φ) 1 t) ^ b :=
    Mb0.trans (rpow_le_rpow M0.le (le_max_right _ _) hb.le)
  have Ma1 : Mt (dens φ) a t ≤ max 1 (Mt (dens φ) 1 t) ^ a :=
    Ma0.trans (rpow_le_rpow M0.le (le_max_right _ _) a0.le)
  have hMa := ad_Mt P.pos a t (m _ (by linarith) (by linarith))
  have hMb := ad_Mt P.pos b t (m _ (by linarith) (by linarith))
  have ident : Mt (dens φ) 1 t = 1 - 2 * (1 - sl a (dens φ) t) * (1 - sl b (dens φ) t) /
      (2 - sl a (dens φ) t - sl b (dens φ) t) + Pp a b (dens φ) t * Mt (dens φ) b t
        + Qp a b (dens φ) t * Mt (dens φ) a t := by
    rw [hh, hM, hMa, hMb, hu, hw, hP, hQ, sub_sub_cancel, sub_sub_cancel]
    have := rpow_pos_of_pos s0 a
    have := rpow_pos_of_pos s0 b
    field_simp
    linear_combination prod'
  have Qa : Qp a b (dens φ) t * Mt (dens φ) a t * (2 - sl a (dens φ) t - sl b (dens φ) t)
      ≤ (1 - sl a (dens φ) t) * Mt (dens φ) 1 t := by
    have c := ad_cheb P (p := 1 + a) (q := 2) (d := 1) s0.le (by linarith) zero_le_one
      (by rw [show 1 + a + 1 = 2 + a by ring]; exact m _ (by linarith) (by linarith)) i2 ia
      (by norm_num; exact i3)
    rw [show 1 + a + 1 = 2 + a by ring, show (2:ℝ) + 1 = 3 by norm_num] at c
    rw [hh, hM, hMa, hQ, hu, sub_sub_cancel]
    have := rpow_pos_of_pos s0 a
    have k := mul_le_mul_of_nonneg_left c (show 0 ≤ exp t ^ 2 / (Tr (dens φ) a (exp t) * Tm (dens φ) 2 (exp t)) by
      positivity)
    refine (le_of_eq ?_).trans (k.trans_eq ?_)
    · field_simp
    · field_simp
  have PMb : Pp a b (dens φ) t * Mt (dens φ) b t ≤ Pp a b (dens φ) t * max 1 (Mt (dens φ) 1 t) ^ b :=
    mul_le_mul_of_nonneg_left Mb1 P0.le
  have QMa : Qp a b (dens φ) t * Mt (dens φ) a t ≤ Qp a b (dens φ) t * max 1 (Mt (dens φ) 1 t) ^ a :=
    mul_le_mul_of_nonneg_left Ma1 Q0.le
  have M2 : Mt (dens φ) 1 t ≤ 1 - 2 * (1 - sl a (dens φ) t) * (1 - sl b (dens φ) t) /
      (2 - sl a (dens φ) t - sl b (dens φ) t) + Pp a b (dens φ) t * max 1 (Mt (dens φ) 1 t) ^ b
        + Qp a b (dens φ) t * max 1 (Mt (dens φ) 1 t) ^ a := by linarith
  have M4 : Mt (dens φ) 1 t ≤ 4 := by
    by_contra c
    rw [not_le] at c
    have e : max 1 (Mt (dens φ) 1 t) = Mt (dens φ) 1 t := max_eq_right (by linarith)
    rw [e] at M2
    set M := Mt (dens φ) 1 t
    have y : ∀ j X : ℝ, 0 ≤ j → j ≤ 1 → 0 ≤ X → X ≤ 1 / 2 ^ j → X * M ^ j ≤ 1 + j * (M / 2 - 1) := by
      intro j X j0 j1 X0 h
      have h1 := mul_le_mul_of_nonneg_right h (rpow_nonneg M0.le j)
      have h2 := rpow_one_add_le_one_add_mul_self (s := M / 2 - 1) (by linarith) j0 j1
      rw [add_sub_cancel, div_rpow M0.le zero_le_two] at h2
      rw [one_div_mul_eq_div] at h1
      exact h1.trans h2
    have y1 := y b _ hb.le (by linarith) P0.le P3
    have y2 := y a _ a0.le a1.le Q0.le Q3
    have y3 : (a + b) * (M / 2 - 1) ≤ 1 * (M / 2 - 1) := mul_le_mul_of_nonneg_right hs.le (by linarith)
    have y4 : 0 ≤ 2 * (1 - sl a (dens φ) t) * (1 - sl b (dens φ) t) /
      (2 - sl a (dens φ) t - sl b (dens φ) t) := div_nonneg (by positivity) h0.le
    linarith
  have M3 : Mt (dens φ) 1 t ≤ 1 + Pp a b (dens φ) t * max 1 (Mt (dens φ) 1 t) ^ b
      + (1 + Pp a b (dens φ) t * max 1 (Mt (dens φ) 1 t) ^ b - 2 * (1 - sl b (dens φ) t))
        * ((1 - sl a (dens φ) t) / (1 - sl b (dens φ) t)) := by
    set M := Mt (dens φ) 1 t
    set u := sl a (dens φ) t with huu
    set w := sl b (dens φ) t with hww
    set B := Pp a b (dens φ) t * max 1 M ^ b
    set g := 1 - u with hg
    set l := 1 - w with hl
    have eh : 2 - u - w = g + l := by rw [hg, hl]; ring
    rw [eh] at ident Qa h0
    have k : M * l ≤ (1 + B) * (g + l) - 2 * g * l := by
      have h1 : M * (g + l) ≤ (1 + B) * (g + l) - 2 * g * l + g * M := by
        have e : M * (g + l) = (g + l) - 2 * g * l + Pp a b (dens φ) t * Mt (dens φ) b t * (g + l)
            + Qp a b (dens φ) t * Mt (dens φ) a t * (g + l) := by
          conv_lhs => rw [ident]
          field_simp
        have := mul_le_mul_of_nonneg_right PMb h0.le
        linarith
      linarith
    have e : 1 + B + (1 + B - 2 * l) * (g / l) = ((1 + B) * (g + l) - 2 * g * l) / l := by
      field_simp; ring
    rw [e, le_div_iff₀ l0]; exact k
  exact ⟨P0, Q0, w0, wu, by linarith, M0, M4, Pw, wP, Q1, Q2, I1, I2, M1, M2, M3⟩

theorem chord {a b L : ℝ} {φ : ℝ → ℝ} (hb : 0 < b) (hab : b < a) (hs : a + b < 1) (p : Pr a b φ) (L0 : 0 < L)
    (hL : ∀ t, Qp a b (dens φ) t ≤ 1 / L) (t : ℝ) :
    let T₀ := (1 - a) / ((1 - b) * Real.Gamma (2 - (a - b))) * (1 + (a - b)) * (2 - a) ^ (-((a - b) / (1 - a))) *
      (L * Qp a b (dens φ) t) ^ ((a - b) / (1 - a))
    T₀ ≤ Pp a b (dens φ) t / Qp a b (dens φ) t ∧
    T₀ * (1 - sl b (dens φ) t) ^ ((1 - b) / (1 - a)) ≤ (1 - sl a (dens φ) t) * (Pp a b (dens φ) t / Qp a b (dens φ) t) := by
  intro T₀
  have P := p.wp
  have m : ∀ q, 1 ≤ q → q ≤ 3 → HasMom (dens φ) q := fun q => ad_mom hb hab hs P
  have a0 : 0 < a := hb.trans hab
  have ia := m (1 + a) (by linarith) (by linarith)
  have ib := m (1 + b) (by linarith) (by linarith)
  have s0 := exp_pos t
  have A0 := ra_tr_pos P s0 ia
  have B0 := ra_tr_pos P s0 ib
  have T1a := Tm_pos P s0.le ia
  have T1b := Tm_pos P s0.le ib
  have hQ := ad_Qp a b (dens φ) t
  have Q0 : 0 < Qp a b (dens φ) t := by rw [hQ]; exact div_pos B0 (rpow_pos_of_pos s0 a)
  have hL' : ∀ u, 0 < u → Tr (dens φ) b u ≤ u ^ a / L := by
    intro u u0
    have h := hL (log u)
    rw [ad_Qp, exp_log u0, div_le_iff₀ (rpow_pos_of_pos u0 a), one_div_mul_eq_div] at h
    exact h
  have n0 : 0 < 1 - a := by linarith
  have m0 : 0 < 1 - b := by linarith
  set d := a - b with hd
  set r := d / (1 - a) with hr
  have e1 : (1 - b) / (1 - a) = 1 + r := by rw [hr, hd]; field_simp; ring
  set k := (1 - a) * (1 + d) / ((1 - b) * Gamma (2 - d)) with hk
  have αd : exp t ^ (-d) = exp t ^ b / exp t ^ a := by
    rw [hd, neg_sub, rpow_sub s0]
  have T0e : T₀ = k * (L * Qp a b (dens φ) t / (2 - a)) ^ r := by
    have n2 : 0 < 2 - a := by linarith
    simp only [T₀]
    rw [div_rpow (mul_pos L0 Q0).le n2.le, rpow_neg n2.le]
    rw [hk]; ring
  have pw : ∀ Y, 0 < Y → (Tr (dens φ) b (exp t) * Y * L / ((2 - a) * exp t)) ^ r
      = (L * Qp a b (dens φ) t / (2 - a)) ^ r * (exp t ^ b / exp t ^ a) * Y ^ r := by
    intro Y Y0
    have n2 : 0 < 2 - a := by linarith
    have e : Tr (dens φ) b (exp t) * Y * L / ((2 - a) * exp t)
        = (L * Qp a b (dens φ) t / (2 - a)) * exp t ^ (a - 1) * Y := by
      rw [hQ, rpow_sub s0, rpow_one]
      have := rpow_pos_of_pos s0 a
      field_simp
    have q : 0 < L * Qp a b (dens φ) t / (2 - a) := div_pos (mul_pos L0 Q0) n2
    rw [e, mul_rpow (mul_pos q (rpow_pos_of_pos s0 _)).le Y0.le, mul_rpow q.le (rpow_pos_of_pos s0 _).le,
      ← rpow_mul s0.le, ← αd, show (a - 1) * r = -d by rw [hr]; field_simp; ring]
  have C : ∀ (ρ : ℝ → ℝ) (Y V : ℝ), Measurable ρ → (∀ x, 0 < x → 0 ≤ ρ x ∧ ρ x ≤ k0 (exp t * x) * x ^ b) →
      0 < Y → (∫ x, ρ x ∂(dens φ)) = Tr (dens φ) b (exp t) * Y →
      Integrable (fun x => ρ x * x ^ d) (dens φ) → (∫ x, ρ x * x ^ d ∂(dens φ)) = V →
      T₀ * Y ^ (1 + r) ≤ V * (exp t ^ a / exp t ^ b) / Tr (dens φ) b (exp t) := by
    intro ρ Y V mρ hρ Y0 hY iρd hV
    have iρ : Integrable ρ (dens φ) := int_le P.pos mρ (Tr_int P.pos s0 ib) hρ
    have h := ad_chord hb hab hs P s0 L0 hL' mρ hρ iρ hY (mul_pos B0 Y0) iρd
    rw [← hd, ← hr, ← hk, pw Y Y0, hV] at h
    have α0 := rpow_pos_of_pos s0 a
    have β0 := rpow_pos_of_pos s0 b
    rw [le_div_iff₀ B0, T0e, rpow_add Y0, rpow_one]
    have h' := mul_le_mul_of_nonneg_right h (div_pos α0 β0).le
    refine (le_of_eq ?_).trans h'
    field_simp
  have ex : ∀ x : ℝ, 0 < x → x ^ b * x ^ d = x ^ a := fun x hx => by
    rw [← rpow_add hx, hd]; ring_nf
  have PQ : Pp a b (dens φ) t / Qp a b (dens φ) t
      = Tr (dens φ) a (exp t) * (exp t ^ a / exp t ^ b) / Tr (dens φ) b (exp t) := by
    rw [ad_Pp, hQ]
    have := rpow_pos_of_pos s0 a
    have := rpow_pos_of_pos s0 b
    field_simp
  constructor
  · have e : (fun x => k0 (exp t * x) * x ^ a) =ᵐ[dens φ] fun x => k0 (exp t * x) * x ^ b * x ^ d :=
      P.pos.mono fun x hx => by simp only [mul_assoc, ex x hx]
    have h := C (fun x => k0 (exp t * x) * x ^ b) 1 (Tr (dens φ) a (exp t)) (by unfold k0; fun_prop)
      (fun x hx => ⟨mul_nonneg (k0_nonneg (mul_pos s0 hx).le) (rpow_nonneg hx.le _), le_rfl⟩) one_pos
      (by rw [mul_one]; rfl) ((Tr_int P.pos s0 ia).congr e) (integral_congr_ae e).symm
    rw [one_rpow, mul_one] at h
    rwa [PQ]
  · have l0 : 0 < 1 - sl b (dens φ) t := by rw [ad_sl, sub_sub_cancel]; positivity
    have e : (fun x => exp t * (x ^ (1 + a) * exp (-(exp t * x)))) =ᵐ[dens φ]
        fun x => exp t * (x ^ (1 + b) * exp (-(exp t * x))) * x ^ d := P.pos.mono fun x hx => by
      simp only [rpow_add hx, rpow_one, ← ex x hx]; ring
    have h := C (fun x => exp t * (x ^ (1 + b) * exp (-(exp t * x)))) (1 - sl b (dens φ) t)
      (exp t * Tm (dens φ) (1 + a) (exp t)) (by fun_prop)
      (fun x hx => by
        have v0 := mul_pos s0 hx
        refine ⟨by positivity, ?_⟩
        have h : exp t * x * exp (-(exp t * x)) ≤ k0 (exp t * x) := by
          have := (ed_pos v0).le
          unfold ed at this; unfold k0; linarith
        refine (le_of_eq ?_).trans (mul_le_mul_of_nonneg_right h (rpow_nonneg hx.le b))
        rw [rpow_add hx, rpow_one]; ring) l0
      (by
        rw [integral_const_mul, ad_sl, sub_sub_cancel]
        change exp t * Tm (dens φ) (1 + b) (exp t) = _
        field_simp)
      (((exp_int P.pos s0.le ia).const_mul _).congr e)
      (by rw [← integral_congr_ae e, integral_const_mul]; rfl)
    rw [e1]
    refine h.trans_eq ?_
    rw [PQ, ad_sl a, sub_sub_cancel]
    field_simp

theorem start {a b : ℝ} {φ : ℝ → ℝ} (hb : 0 < b) (hab : b < a) (hs : a + b < 1) (mφ : Measurable φ) (p : WP a b (dens φ))
    (nrm : Mom (dens φ) (1 + a) = 1) (t : ℝ) :
    1 - exp (-(exp t * 6 ^ (1 / (1 - b)))) ≤ Pp a b (dens φ) t * exp (b * t) * 6 ^ (1 / (1 - b)) ∧
    sl a (dens φ) t - sl b (dens φ) t ≤ 2 * (1 - sl b (dens φ) t) * (6 ^ (b / (1 - b)) * exp (b * t) * Pp a b (dens φ) t) := by
  have := p.sfin
  have m : ∀ q, 1 ≤ q → q ≤ 3 → HasMom (dens φ) q := fun q => ad_mom hb hab hs p
  have a0 : 0 < a := hb.trans hab
  have a1 : a < 1 := by linarith
  have ia := m (1 + a) (by linarith) (by linarith)
  have ib := m (1 + b) (by linarith) (by linarith)
  have i2 := m 2 (by norm_num) (by norm_num)
  have i3 := m 3 (by norm_num) le_rfl
  have i2a := m (2 + a) (by linarith) (by linarith)
  have i2b := m (2 + b) (by linarith) (by linarith)
  have T0e : ∀ q, Tm (dens φ) q 0 = Mom (dens φ) q := fun q => by simp [Tm, Mom]
  set μ := Mom (dens φ) (2 + a) with hμ
  set c1 := Mom (dens φ) (1 + b) with hc1
  set c2 := Mom (dens φ) 2 with hc2
  set c3 := Mom (dens φ) 3 with hc3
  set c2b := Mom (dens φ) (2 + b) with hc2b
  have c10 : 0 < c1 := mom_pos p ib
  have c20 : 0 < c2 := mom_pos p i2
  have e2 : c2 = 2 * c1 := by
    rw [hc2, mom_two p i2 ia ib, nrm, ← hc1]; ring
  have e3 : c3 = 3 / 2 * (μ * c1 + c2b) := by
    rw [hc3, mom_three p i3 i2a i2b ia ib, nrm, ← hμ, ← hc1, ← hc2b, mul_one]
  set EX := c3 / c2 with hEX
  have EX0 : 0 < EX := div_pos (mom_pos p i3) c20
  have μEX : μ ≤ EX := by
    have c := ad_cheb p (p := 1 + a) (q := 2) (d := 1) (s := 0) le_rfl (by linarith) zero_le_one
      (by rw [show 1 + a + 1 = 2 + a by ring]; exact i2a) i2 ia (by norm_num; exact i3)
    rw [show 1 + a + 1 = 2 + a by ring, show (2:ℝ) + 1 = 3 by norm_num] at c
    simp only [T0e, nrm, one_mul, ← hμ, ← hc2, ← hc3] at c
    rw [hEX, le_div_iff₀ c20]; exact c
  -- `E[X^b]`
  have w2 : Integrable (fun x : ℝ => x ^ 2) (dens φ) := by simpa only [HasMom, rpow_two] using i2
  have e2i : ∀ j : ℝ, (fun x : ℝ => x ^ (2 + j)) =ᵐ[dens φ] fun x => x ^ 2 * x ^ j := fun j =>
    p.pos.mono fun x hx => by simp only [rpow_add hx, rpow_two]
  have hc2' : (∫ x, x ^ 2 ∂(dens φ)) = c2 := by simp only [hc2, Mom, rpow_two]
  have e31 : (fun x : ℝ => x ^ (3:ℝ)) =ᵐ[dens φ] fun x => x ^ 2 * x := by
    have h := e2i 1
    norm_num only [rpow_one] at h
    exact h
  have jen : c2b ≤ EX ^ b * c2 := by
    have h := ad_jen_le (ν := dens φ) p.pos (ρ := fun x => x ^ 2) (f := fun x => x) (r := b) (c := EX) w2
      (i3.congr e31) (i2b.congr (e2i b)) (fun x hx => ⟨sq_nonneg x, hx⟩) EX0
      (by rw [← integral_congr_ae e31, hc2', hEX]; change c3 = _; field_simp) hb.le (by linarith)
    rwa [← integral_congr_ae (e2i b), hc2'] at h
  set κ : ℝ := 6 ^ (b / (1 - b)) with hκ
  set Λ : ℝ := 6 ^ (1 / (1 - b)) with hΛ
  have m0 : 0 < 1 - b := by linarith
  have EXΛ : EX ≤ Λ := by
    have h1 : EX ≤ 6 * EX ^ b := by
      have h : c3 ≤ 3 / 2 * (EX * c1 + EX ^ b * c2) := by
        rw [e3]
        have := mul_le_mul_of_nonneg_right μEX c10.le
        linarith
      have e : c3 = EX * c2 := by rw [hEX]; field_simp
      rw [e, e2] at h
      have : EX * c1 ≤ 6 * EX ^ b * c1 := by linarith
      exact le_of_mul_le_mul_right this c10
    have h2 : EX ^ (1 - b) ≤ 6 := by
      rw [rpow_sub EX0, rpow_one, div_le_iff₀ (rpow_pos_of_pos EX0 b)]; exact h1
    have h3 := rpow_le_rpow (rpow_nonneg EX0.le _) h2 (show 0 ≤ 1 / (1 - b) by positivity)
    rwa [← rpow_mul EX0.le, show (1 - b) * (1 / (1 - b)) = 1 by field_simp, rpow_one] at h3
  have EXκ : EX ^ b ≤ κ := by
    have h := rpow_le_rpow EX0.le EXΛ hb.le
    rwa [hΛ, ← rpow_mul (by norm_num), show 1 / (1 - b) * b = b / (1 - b) by ring, ← hκ] at h
  have c2bκ : c2b ≤ κ * c2 := jen.trans (mul_le_mul_of_nonneg_right EXκ c20.le)
  have μΛ : μ ≤ Λ := μEX.trans EXΛ
  have Λ0 : 0 < Λ := by rw [hΛ]; positivity
  -- the transforms
  have s0 := exp_pos t
  have A0 := ra_tr_pos p s0 ia
  have B0 := ra_tr_pos p s0 ib
  have T1a := Tm_pos p s0.le ia
  have T1b := Tm_pos p s0.le ib
  have hP : Pp a b (dens φ) t * exp (b * t) = Tr (dens φ) a (exp t) := by
    rw [Pp, mul_right_comm, ← exp_add, neg_add_cancel, exp_zero, one_mul]
  constructor
  · rw [hP]
    have T1low : ∀ s, 0 < s → exp (-(s * Λ)) ≤ Tm (dens φ) (1 + a) s := by
      intro s hs0
      have h : ∫ x, exp (-(s * μ)) * ((1 + s * μ) * x ^ (1 + a) - s * x ^ (2 + a)) ∂(dens φ)
          ≤ Tm (dens φ) (1 + a) s := by
        refine integral_mono_ae (((ia.const_mul _).sub (i2a.const_mul _)).const_mul _) (exp_int p.pos hs0.le ia)
          (p.pos.mono fun x hx => ?_)
        have h := add_one_le_exp (s * μ - s * x)
        have q := mul_le_mul_of_nonneg_left h (exp_pos (-(s * μ))).le
        rw [← exp_add, show -(s * μ) + (s * μ - s * x) = -(s * x) by ring] at q
        have := mul_le_mul_of_nonneg_left q (rpow_nonneg hx.le (1 + a))
        refine (le_of_eq ?_).trans this
        simp only [show 2 + a = (1 + a) + 1 by ring, rpow_add hx (1 + a), rpow_one]; ring
      rw [integral_const_mul, integral_sub (ia.const_mul _) (i2a.const_mul _), integral_const_mul,
        integral_const_mul] at h
      change exp (-(s * μ)) * ((1 + s * μ) * Mom (dens φ) (1 + a) - s * Mom (dens φ) (2 + a)) ≤ _ at h
      rw [nrm, ← hμ, mul_one, add_sub_cancel_right, mul_one] at h
      exact (exp_le_exp.2 (neg_le_neg (mul_le_mul_of_nonneg_left μΛ hs0.le))).trans h
    set f : ℝ → ℝ := fun s => Tr (dens φ) a s * Λ - (1 - exp (-(s * Λ))) with hf
    have mono : MonotoneOn f (Ioi 0) := by
      refine mono_of (f' := fun s => Tm (dens φ) (1 + a) s * Λ - exp (-(s * Λ)) * Λ) (fun s hs0 => ?_)
        fun s hs0 => ?_
      · have h := ((tr_deriv p.pos hs0 ia).mul_const Λ).sub ((((hasDerivAt_id s).mul_const Λ).neg.exp).const_sub 1)
        refine h.congr_deriv ?_
        rw [show Td (dens φ) a s = Tm (dens φ) (1 + a) s from rfl]
        simp
      · rw [sub_nonneg]; exact mul_le_mul_of_nonneg_right (T1low s hs0) Λ0.le
    have lim : Tendsto f (𝓝[>] 0) (𝓝 0) := by
      have h1 : Tendsto (fun s => Tr (dens φ) a s) (𝓝[>] 0) (𝓝 0) := by
        have h := (tr_lim p.pos ia).mul (tendsto_id.mono_left (nhdsWithin_le_nhds (a := (0:ℝ)) (s := Ioi 0)))
        rw [mul_zero] at h
        refine h.congr' ?_
        filter_upwards [self_mem_nhdsWithin] with s (hs0 : 0 < s)
        simp only [id]; field_simp
      have h2 : Tendsto (fun s => 1 - exp (-(s * Λ))) (𝓝[>] 0) (𝓝 0) :=
        ((by fun_prop : Continuous fun s : ℝ => 1 - exp (-(s * Λ))).tendsto' 0 0 (by simp)).mono_left
          nhdsWithin_le_nhds
      have h := (h1.mul_const Λ).sub h2
      rwa [zero_mul, sub_zero] at h
    have : 0 ≤ f (exp t) := by
      refine le_of_tendsto lim ?_
      filter_upwards [Ioc_mem_nhdsGT s0] with r hr
      exact mono hr.1 s0 hr.2
    simp only [hf] at this
    linarith
  · have i1 : HasMom (dens φ) (1 + 0) := by simpa using p.i1
    have i11 : HasMom (dens φ) (1 + 1) := by rw [show (1:ℝ) + 1 = 2 by norm_num]; exact i2
    set s := exp t with hs'
    set A := Tr (dens φ) a s with hA
    set B := Tr (dens φ) b s with hB
    set g := 1 - sl a (dens φ) t with hg
    set l := 1 - sl b (dens φ) t with hl
    have eg : g = s * Tm (dens φ) (1 + a) s / A := by rw [hg, ad_sl, sub_sub_cancel]
    have el : l = s * Tm (dens φ) (1 + b) s / B := by rw [hl, ad_sl, sub_sub_cancel]
    have g0 : 0 < g := by rw [eg]; positivity
    have l0 : 0 < l := by rw [el]; positivity
    obtain ⟨jI, eI⟩ := k1_int p.pos s0 i1
    obtain ⟨jb, eb⟩ := k1_int p.pos s0 ib
    set I := ∫ x, k1 (s * x) * x ^ (0:ℝ) ∂(dens φ) with hI
    set Ib := ∫ x, k1 (s * x) * x ^ b ∂(dens φ) with hIb
    have I0 : 0 < I := ra_int_pos p jI fun x hx => by
      rw [rpow_zero, mul_one]; exact k1_pos (mul_pos s0 hx)
    have j1 := Tr_int p.pos s0 i11
    obtain ⟨jE1, eE1⟩ := Ej_int p.pos s0 i11
    set C1v := Tr (dens φ) 1 s with hC1
    have C10 : 0 < C1v := ra_tr_pos p s0 i11
    have jE : Integrable (fun x => ed (s * x)) (dens φ) :=
      (Ej_int p.pos s0 i1).1.congr (.of_forall fun x => by simp)
    have Edef : ∫ x, ed (s * x) ∂(dens φ) = A * B := transform_eq p ia ib s0
    have sum : I + A * B = s * C1v := by
      rw [← Edef, hI, ← integral_add jI jE]
      change _ = s * ∫ x, k0 (s * x) * x ^ (1:ℝ) ∂(dens φ)
      rw [← integral_const_mul]
      refine integral_congr_ae (.of_forall fun x => ?_)
      simp only [rpow_zero, rpow_one, k1, ed, k0]; ring
    have sl1 : A * B * l ≤ g * I := by
      have h := ad_slope p s0 a0.le a1.le ia i11
      rw [(Ej_int p.pos s0 ia).2, eE1, ← hA, ← hC1, show (1:ℝ) + 1 = 2 by norm_num] at h
      have prod := ad_prod hb hab hs p s0
      rw [← hA, ← hB] at prod
      have e1 : A - s * Tm (dens φ) (1 + a) s = A * (1 - g) := by rw [eg]; field_simp
      have e2' : s * Tm (dens φ) 2 s = A * B * (g + l) / s := by
        rw [prod, eg, el]; field_simp
      rw [e1, e2'] at h
      have h' : A * B * (g + l) / s ≤ g * C1v := by
        refine le_of_mul_le_mul_left ?_ A0
        linarith
      rw [div_le_iff₀ s0] at h'
      have : g * C1v * s = g * (I + A * B) := by rw [sum]; ring
      linarith
    have cheb2 : C1v ≤ A * c2 := by
      have h := cheb (ν := dens φ) p.pos (f := fun x => k0 (s * x) * x ^ (1:ℝ)) (w := fun x => x ^ (1 + a))
        (a := fun x => x ^ (2:ℝ)) (b := fun x => k0 (s * x) * x ^ a) (u := fun x => x ^ (1 - a))
        (v := fun x => k0 (s * x) / x) j1 ia i2 (Tr_int p.pos s0 ia)
        (fun x hx => by
          have e1 : x ^ (2:ℝ) = x ^ (1 + a) * x ^ (1 - a) := by rw [← rpow_add hx]; ring_nf
          have e2 : x ^ (1 + a) = x ^ a * x := by rw [add_comm, rpow_add hx, rpow_one]
          have e3 : x ^ (1 - a) = x / x ^ a := by rw [rpow_sub hx, rpow_one]
          have := rpow_pos_of_pos hx a
          refine ⟨by positivity, e1, by rw [e2]; field_simp, ?_⟩
          rw [rpow_one, e2, e3]; field_simp)
        (fun x y hx hxy => by
          have y0 := hx.trans_le hxy
          refine ⟨rpow_le_rpow hx.le hxy (by linarith), ?_⟩
          have h := ad_chi (mul_pos s0 hx) (mul_le_mul_of_nonneg_left hxy s0.le)
          have e : ∀ z : ℝ, 0 < z → k0 (s * z) / z = s * (k0 (s * z) / (s * z)) := fun z z0 => by
            field_simp
          rw [e x hx, e y y0]
          exact mul_le_mul_of_nonneg_left h s0.le)
      change C1v * Mom (dens φ) (1 + a) ≤ c2 * A at h
      rw [nrm, mul_one] at h
      linarith
    have cheb3 : Ib ≤ κ * I := by
      have h := cheb (ν := dens φ) p.pos (f := fun x => k1 (s * x) * x ^ b) (w := fun x => x ^ (2:ℝ))
        (a := fun x => x ^ (2 + b)) (b := fun x => k1 (s * x) * x ^ (0:ℝ)) (u := fun x => x ^ b)
        (v := fun x => k1 (s * x) / x ^ 2) jb i2 i2b jI
        (fun x hx => by
          refine ⟨by positivity, rpow_add hx _ _, ?_, ?_⟩
          · rw [rpow_zero, mul_one, rpow_two]; field_simp
          · rw [rpow_two]; field_simp)
        (fun x y hx hxy => by
          have y0 := hx.trans_le hxy
          refine ⟨rpow_le_rpow hx.le hxy hb.le, ?_⟩
          have h := ad_k1 (mul_pos s0 hx) (mul_le_mul_of_nonneg_left hxy s0.le)
          have e : ∀ z : ℝ, 0 < z → k1 (s * z) / z ^ 2 = s ^ 2 * (k1 (s * z) / (s * z) ^ 2) := fun z z0 => by
            field_simp
          rw [e x hx, e y y0]
          exact mul_le_mul_of_nonneg_left h (sq_nonneg s))
      change Ib * c2 ≤ c2b * I at h
      have := mul_le_mul_of_nonneg_right c2bκ I0.le
      exact le_of_mul_le_mul_right (by linarith) c20
    have κ0 : 0 < κ := by rw [hκ]; positivity
    set S := s * c1 with hS
    have eB : B = S - Ib := by
      rw [hS]; linarith only [eb]
    have Iup : I ≤ A * (S + Ib) := by
      have h := mul_le_mul_of_nonneg_left cheb2 s0.le
      have e : s * (A * c2) = A * (S + Ib) + A * B := by
        rw [e2, eB, hS]; ring
      linarith
    have main : I - A * B ≤ 2 * κ * A * I := by
      rw [eB]
      rcases le_total 1 (2 * κ * A) with h | h
      · have h1 : 1 * I ≤ 2 * κ * A * I := mul_le_mul_of_nonneg_right h I0.le
        have h2 : 0 ≤ A * (S - Ib) := mul_nonneg A0.le (eB ▸ B0.le)
        linarith
      · have h1 := mul_le_mul_of_nonneg_left Iup (show 0 ≤ 1 - 2 * κ * A by linarith)
        have h2 : Ib ≤ κ * (A * (S + Ib)) := cheb3.trans (mul_le_mul_of_nonneg_left Iup κ0.le)
        have h3 := mul_le_mul_of_nonneg_left h2 (show 0 ≤ 2 * A by positivity)
        linarith
    have fin : l - g ≤ 2 * κ * A * l := by
      refine le_of_mul_le_mul_right ?_ I0
      have h := mul_le_mul_of_nonneg_left main l0.le
      linarith
    have e : κ * exp (b * t) * Pp a b (dens φ) t = κ * A := by
      rw [mul_assoc, mul_comm (exp (b * t)), hP]
    rw [e, show sl a (dens φ) t - sl b (dens φ) t = l - g by rw [hg, hl]; ring]
    linarith

end
end Smol1
