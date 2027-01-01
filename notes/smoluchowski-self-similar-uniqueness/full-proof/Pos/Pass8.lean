import Pos.Pass4
import Pos.Pass1
/-! Passage lemmas, part 8: visits below a level, COMPENSATED-SLOPE, NEXT-GROWTH. -/
open MeasureTheory Set Filter Topology Real Bio.smoluchowski_self_similar_uniqueness
namespace Smol1
noncomputable section

/-- every observation below `L` after a time at or above `L` lies on a visit that began by a downward arrival -/
theorem ps_visit {a b L t s : ℝ} {φ : ℝ → ℝ} (hb : 0 < b) (hab : b < a) (hs : a + b < 1) (p : Pr a b φ)
    (st : s ≤ t) (hsL : L ≤ Pp a b (dens φ) s) (htL : Pp a b (dens φ) t < L) :
    ∃ t₁, s ≤ t₁ ∧ Visit a b φ L t₁ t := by
  obtain ⟨cP, _⟩ := ps_left hb hab hs p
  set P := Pp a b (dens φ) with hP
  set T := Icc s t ∩ P ⁻¹' Ici L with hT
  have Tc : IsClosed T := isClosed_Icc.inter (isClosed_Ici.preimage cP)
  have Tne : T.Nonempty := ⟨s, ⟨le_rfl, st⟩, hsL⟩
  have Tb : BddAbove T := ⟨t, fun x hx => hx.1.2⟩
  have hm := Tc.csSup_mem Tne Tb
  set m := sSup T with hmd
  have mt : m < t := lt_of_le_of_ne hm.1.2 fun e => by
    have : L ≤ P m := hm.2
    rw [e] at this; linarith
  have below : ∀ x ∈ Ioc m t, P x < L := fun x hx => by
    by_contra h
    have : x ≤ m := le_csSup Tb ⟨⟨hm.1.1.trans hx.1.le, hx.2⟩, not_lt.1 h⟩
    linarith [hx.1]
  have ne : (𝓝[Ioo m t] m).NeBot := by
    rw [← mem_closure_iff_nhdsWithin_neBot, closure_Ioo mt.ne]; exact left_mem_Icc.2 mt.le
  have Pm : P m = L := le_antisymm (le_of_tendsto (cP.continuousWithinAt (s := Ioo m t) (x := m))
    (eventually_nhdsWithin_of_forall fun x hx => (below x ⟨hx.1, hx.2.le⟩).le)) hm.2
  refine ⟨m, hm.1.1, mt.le, Pm, ?_, fun r hr => ?_⟩
  · by_contra h
    push Not at h
    have dP := (PQ_deriv hb hab hs p m).1
    have pos : 0 < P m * (1 - sl a (dens φ) m - b) := mul_pos (adm hb hab hs p m).P0 (by linarith)
    have h1 := (hasDerivAt_iff_tendsto_slope.1 dP).mono_left (nhdsWithin_mono m
      (show Ioo m t ⊆ {m}ᶜ from fun x hx => ne_of_gt hx.1))
    obtain ⟨x, h2, hx⟩ := ((h1.eventually (lt_mem_nhds pos)).and self_mem_nhdsWithin).exists
    change 0 < slope P m x at h2
    rw [slope_def_field] at h2
    have := (div_pos_iff_of_pos_right (sub_pos.2 hx.1)).1 h2
    linarith [below x ⟨hx.1, hx.2.le⟩]
  · rcases eq_or_lt_of_le hr.1 with e | e
    · rw [← e]; exact Pm.le
    · exact (below r ⟨e, hr.2⟩).le

/-- `T = q/(C-q)`, `C = 2.2^n` -/
def ps_Tq (a q : ℝ) : ℝ := q / ((2.2:ℝ) ^ (1 - a) - q)
/-- the compensated product `Z = P (u - D w)`, `D = (1.35 + .60 T) T` -/
def ps_Z (a b : ℝ) (ν : Measure ℝ) (t : ℝ) : ℝ :=
  Pp a b ν t * (sl a ν t - (1.35 + 0.60 * ps_Tq a (Qp a b ν t)) * ps_Tq a (Qp a b ν t) * sl b ν t)

lemma ps_C {a : ℝ} (n0 : 0 ≤ 1 - a) (n1 : 1 - a ≤ 0.15) : 1 ≤ (2.2:ℝ) ^ (1 - a) ∧ (2.2:ℝ) ^ (1 - a) ≤ 1.126 := by
  refine ⟨one_le_rpow (by norm_num) n0, (rpow_le_rpow_of_exponent_le (by norm_num) n1).trans ?_⟩
  have h : ((2.2:ℝ) ^ (0.15:ℝ)) ^ (20:ℕ) ≤ 1.126 ^ (20:ℕ) := by
    rw [← rpow_natCast, ← rpow_mul (by norm_num), show (0.15:ℝ) * ((20:ℕ):ℝ) = ((3:ℕ):ℝ) by norm_num, rpow_natCast]
    norm_num
  exact le_of_pow_le_pow_left₀ (by norm_num) (by norm_num) h

/-- `V = M₂/M₁ ≤ 2.2` on `P ≤ .12`, hence `M₁ ≤ 2.2^n M_a`; the refined bounds on `V` -/
theorem ps_V22 {a b : ℝ} {φ : ℝ → ℝ} (hb : 0 < b) (hab : b < a) (hs : a + b < 1) (p : Pr a b φ) (t : ℝ)
    (n0 : 0.06 ≤ 1 - a) (n1 : 1 - a ≤ 0.15) (hP : Pp a b (dens φ) t ≤ 0.12) :
    let u := sl a (dens φ) t; let w := sl b (dens φ) t; let P := Pp a b (dens φ) t; let q := Qp a b (dens φ) t
    ∃ V, 0 < V ∧ V < 2.2 ∧ Mt (dens φ) 1 t ≤ V ^ (1 - a) * Mt (dens φ) a t ∧
      V ≤ 2 + q * (V - 3 * (1 - w)) * V ^ (-(1 - a)) + P * (V - 3 * (1 - u)) * V ^ (-(1 - b)) := by
  intro u w P q
  obtain ⟨V, V0, _, h1, ha, hbb⟩ := ps_V hb hab hs p t
  have H := adm hb hab hs p t
  have a0 : 0 < a := hb.trans hab
  have q0 : 0 < q := H.Q0
  have P0 : 0 < P := H.P0
  have P1 : P ≤ 0.12 := hP
  have w0 : 0 < w := H.w0
  have w1 : w < 1 := lt_of_le_of_lt H.wu H.u1
  have g0 : 0 ≤ 1 - u := by have := H.u1; show 0 ≤ 1 - sl a _ t; linarith
  have M0 := ps_Mj_pos hb hab hs p t (j := 1) (by norm_num) le_rfl
  have key : V ≤ 2 + q * (V - 3 * (1 - w)) * V ^ (-(1 - a)) + P * (V - 3 * (1 - u)) * V ^ (-(1 - b)) := by
    have ea : V ^ a = V * V ^ (-(1 - a)) := by
      conv_rhs => lhs; rw [← rpow_one V]
      rw [← rpow_add V0]; ring_nf
    have eb : V ^ b = V * V ^ (-(1 - b)) := by
      conv_rhs => lhs; rw [← rpow_one V]
      rw [← rpow_add V0]; ring_nf
    have m1 := mul_le_mul_of_nonneg_left ha (mul_nonneg q0.le (mul_nonneg (by norm_num : (0:ℝ) ≤ 3) (sub_pos.2 w1).le))
    have m2 := mul_le_mul_of_nonneg_left hbb (mul_nonneg P0.le (mul_nonneg (by norm_num : (0:ℝ) ≤ 3) g0))
    refine h1.trans ?_
    change 2 + q * (V ^ a - 3 * (1 - w) * (Mt (dens φ) a t / Mt (dens φ) 1 t)) +
      P * (V ^ b - 3 * (1 - u) * (Mt (dens φ) b t / Mt (dens φ) 1 t)) ≤ _
    rw [ea, eb]
    linear_combination m1 + m2
  have lt : V < 2.2 := by
    by_contra hV
    push Not at hV
    have V1 : 1 ≤ V := by linarith
    have v15 : V ^ (0.15:ℝ) ≤ 1.126 / 2.2 * V := by
      have h2 := ad_tan_le (y := V) (c := 2.2) (r := 0.15) V0 (by norm_num) (by norm_num) (by norm_num)
      have c15 : (2.2:ℝ) ^ (0.15:ℝ) ≤ 1.126 := by
        have := (ps_C (a := 0.85) (by norm_num) (by norm_num)).2
        rwa [show (1:ℝ) - 0.85 = 0.15 by norm_num] at this
      have : (1:ℝ) + 0.15 * (V / 2.2 - 1) ≤ V / 2.2 := by
        have : 1 ≤ V / 2.2 := (one_le_div (by norm_num)).2 hV
        linarith
      refine (h2.trans (mul_le_mul c15 this ?_ (by norm_num))).trans_eq (by ring)
      have : 1 ≤ V / 2.2 := (one_le_div (by norm_num)).2 hV
      linarith
    have vb : V ^ b ≤ V ^ (0.15:ℝ) := rpow_le_rpow_of_exponent_le V1 (by linarith)
    have va : V ^ a ≤ V := (rpow_le_rpow_of_exponent_le V1 (by linarith)).trans_eq (rpow_one V)
    have Pb : P * (V - 3 * (1 - u)) * V ^ (-(1 - b)) ≤ 0.12 * (1.126 / 2.2 * V) := by
      have e : V * V ^ (-(1 - b)) = V ^ b := by
        conv_lhs => lhs; rw [← rpow_one V]
        rw [← rpow_add V0]; ring_nf
      have h2 : P * (V - 3 * (1 - u)) * V ^ (-(1 - b)) ≤ P * V ^ b := by
        rw [← e, ← mul_assoc]
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (by linarith) P0.le) (rpow_nonneg V0.le _)
      exact h2.trans (mul_le_mul P1 (vb.trans v15) (rpow_nonneg V0.le _) (by norm_num))
    have r1 : V ^ (-(1 - a)) ≤ 1 := rpow_le_one_of_one_le_of_nonpos V1 (by linarith)
    have r0 : 0 ≤ V ^ (-(1 - a)) := rpow_nonneg V0.le _
    by_cases hq : q ≤ 0.02
    · have h2 : q * (V - 3 * (1 - w)) * V ^ (-(1 - a)) ≤ 0.02 * V := by
        have h3 : q * (V - 3 * (1 - w)) ≤ q * V := mul_le_mul_of_nonneg_left (by linarith) q0.le
        refine (mul_le_mul_of_nonneg_right h3 r0).trans ?_
        exact (mul_le_of_le_one_right (mul_nonneg q0.le V0.le) r1).trans (mul_le_mul_of_nonneg_right hq V0.le)
      linarith
    push Not at hq
    have w24 : w < 0.3 := by
      have h2 : w ≤ P * (u / q) ^ (b / a) := H.wP
      have ba : b / a ≤ 0.18 := (div_le_iff₀ a0).2 (by linarith)
      have h3 : (u / q) ^ (b / a) ≤ (50:ℝ) ^ (0.18:ℝ) := by
        have u0 : 0 ≤ u := w0.le.trans H.wu
        have h4 : u / q ≤ 50 := (div_le_iff₀ q0).2 (by have : u < 1 := H.u1; linarith)
        exact (rpow_le_rpow (div_nonneg u0 q0.le) h4 (div_nonneg hb.le a0.le)).trans
          (rpow_le_rpow_of_exponent_le (by norm_num) ba)
      have h5 : (50:ℝ) ^ (0.18:ℝ) ≤ 2.1 := by
        have h : ((50:ℝ) ^ (0.18:ℝ)) ^ (50:ℕ) ≤ 2.1 ^ (50:ℕ) := by
          rw [← rpow_natCast, ← rpow_mul (by norm_num), show (0.18:ℝ) * ((50:ℕ):ℝ) = ((9:ℕ):ℝ) by norm_num, rpow_natCast]
          norm_num
        exact le_of_pow_le_pow_left₀ (by norm_num) (by norm_num) h
      have := mul_le_mul P1 (h3.trans h5) (rpow_nonneg (div_nonneg (w0.le.trans H.wu) q0.le) _) (by norm_num : (0:ℝ) ≤ 0.12)
      linarith
    have qh : q ≤ 1 / 2 := by
      have h2 : q ≤ 1 / min (4 ^ a) 2 := H.Q2
      have h4 : (2:ℝ) ≤ 4 ^ a := by
        have h5 : (4:ℝ) ^ (0.5:ℝ) ≤ 4 ^ a := rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
        have h6 : (4:ℝ) ^ (0.5:ℝ) = 2 := by
          rw [show (4:ℝ) = 2 ^ (2:ℝ) by norm_num, ← rpow_mul (by norm_num)]; norm_num
        linarith
      rwa [min_eq_right h4] at h2
    have h2 : q * (V - 3 * (1 - w)) * V ^ (-(1 - a)) ≤ 0.5 * (V - 2.1) := by
      have h3 : q * (V - 3 * (1 - w)) ≤ 0.5 * (V - 2.1) :=
        (mul_le_mul_of_nonneg_left (show V - 3 * (1 - w) ≤ V - 2.1 by linarith) q0.le).trans
          (mul_le_mul_of_nonneg_right (by linarith) (by linarith))
      exact (mul_le_mul_of_nonneg_right h3 r0).trans (mul_le_of_le_one_right (by linarith) r1)
    linarith
  refine ⟨V, V0, lt, ?_, key⟩
  have h2 := (le_div_iff₀ M0).1 ha
  have h3 := mul_le_mul_of_nonneg_left h2 (rpow_nonneg V0.le (1 - a))
  have e : V ^ (1 - a) * V ^ (-(1 - a)) = 1 := by rw [← rpow_add V0, add_neg_cancel, rpow_zero]
  rwa [← mul_assoc, e, one_mul] at h3

lemma ps_alg {P g l u w J b a T α m X T' N : ℝ} (hu : u = 1 - g) (hw : w = 1 - l) (hJ : J = m * w) (hN : N = g * w + l * u + J) :
    P * (g - b) * (u - α * T * w) +
      P * (X - g * u - ((0.60 * (T * (1 + T) * (1 - a - w)) * T + α * (T * (1 + T) * (1 - a - w))) * w
        + α * T * (J - l * w)))
      - (-b + T * l) * (P * (u - α * T * w))
      = P * (X - T' * N) + P * N * (T' - T)
        + T * P * w * ((1 - (1 - a)) * α * (1 + T) + (1 - α) * (g + m) - 0.60 * T * (1 + T) * (1 - a - w)) := by
  subst hN hJ hu hw
  ring

/-- the derivative of `Z`, and what the size bias gives for `q h M_a` -/
lemma ps_dZ {a b : ℝ} {φ : ℝ → ℝ} (hb : 0 < b) (hab : b < a) (hs : a + b < 1) (p : Pr a b φ) (t : ℝ)
    (n0 : 0.06 ≤ 1 - a) (n1 : 1 - a ≤ 0.15) (bn : b < 1 - a) (hP : Pp a b (dens φ) t ≤ 0.12) {K : ℝ}
    (qK : Qp a b (dens φ) t < K) (KC : K ≤ (2.2:ℝ) ^ (1 - a)) (hM : Mt (dens φ) 1 t ≤ K * Mt (dens φ) a t) :
    let u := sl a (dens φ) t; let w := sl b (dens φ) t; let P := Pp a b (dens φ) t; let q := Qp a b (dens φ) t
    let T := ps_Tq a q
    ∃ d, HasDerivAt (ps_Z a b (dens φ)) d t ∧
      (-b + T * (1 - w)) * ps_Z a b (dens φ) t + 0.06 * T * P * w + ps_Z a b (dens φ) t * (1 - w) * (q / (K - q) - T) ≤ d := by
  intro u w P q T
  have H := adm hb hab hs p t
  have a0 : 0 < a := hb.trans hab
  have q0 : 0 < q := H.Q0
  have P0 : 0 < P := H.P0
  have w0 : 0 < w := H.w0
  have w1 : w < 1 := lt_of_le_of_lt H.wu H.u1
  have u1 : u < 1 := H.u1
  have wu : w ≤ u := H.wu
  obtain ⟨C1, C2⟩ := ps_C (a := a) (by linarith) n1
  set C := (2.2:ℝ) ^ (1 - a) with hC
  have q5 : q ≤ 1 / 2 := by
    have h2 : q ≤ 1 / min (4 ^ a) 2 := H.Q2
    have h4 : (2:ℝ) ≤ 4 ^ a := by
      have h5 : (4:ℝ) ^ (0.5:ℝ) ≤ 4 ^ a := rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
      have h6 : (4:ℝ) ^ (0.5:ℝ) = 2 := by
        rw [show (4:ℝ) = 2 ^ (2:ℝ) by norm_num, ← rpow_mul (by norm_num)]; norm_num
      linarith
    rwa [min_eq_right h4] at h2
  have Cq : 0 < C - q := by linarith
  have Kq : 0 < K - q := sub_pos.2 qK
  have T0 : 0 < T := div_pos q0 Cq
  have TK : T ≤ q / (K - q) := div_le_div_of_nonneg_left q0.le Kq (by linarith)
  obtain ⟨dP, dq, dw⟩ := PQ_deriv hb hab hs p t
  have du := (ps_du hb hab hs p t).1
  have dw' := (ps_du hb hab hs p t).2
  have dT : HasDerivAt (fun y => ps_Tq a (Qp a b (dens φ) y)) (T * (1 + T) * (1 - a - w)) t := by
    refine (dq.div (dq.const_sub C) Cq.ne').congr_deriv ?_
    have := Cq.ne'
    change _ = q / (C - q) * (1 + q / (C - q)) * (1 - a - w)
    change (q * (1 - a - w) * (C - q) - q * -(q * (1 - a - w))) / (C - q) ^ 2 = _
    field_simp
    ring
  have dD := (((dT.const_mul 0.60).const_add 1.35).mul dT)
  have dZ := dP.mul (du.sub (dD.mul dw'))
  refine ⟨_, dZ, ?_⟩
  simp only [Pi.sub_apply, Pi.mul_apply, ps_Z]
  set Ma := Mt (dens φ) a t with hMa
  set Mb := Mt (dens φ) b t with hMb
  have Mb0 : 0 ≤ Mb := (ps_Mj_pos hb hab hs p t (by linarith) (by linarith)).le
  have Ma0 : 0 ≤ Ma := (ps_Mj_pos hb hab hs p t (by linarith) (by linarith)).le
  have e1 := (ps_M1 hb hab hs p t).1
  have h0 := (ps_M1 hb hab hs p t).2.2
  change 0 < 2 - u - w at h0
  change Mt (dens φ) 1 t = 1 - 2 * (1 - u) * (1 - w) / (2 - u - w) + P * Mb + q * Ma at e1
  have le : P * Mb ≤ w := ps_Mb_le hb hab hs p t
  set h := 2 - u - w with hh
  set g := 1 - u with hg
  set l := 1 - w with hl
  set T' := q / (K - q) with hT'
  set N := g * w + l * u + P * Mb * h with hN
  set α := 1.35 + 0.60 * T with hα
  have g0 : 0 ≤ g := by simp only [g]; linarith
  have l0 : 0 ≤ l := by simp only [l]; linarith
  have u0 : 0 ≤ u := by linarith
  have slack : T' * N ≤ q * h * Ma := by
    have h2 : (2 - u - w) * Mt (dens φ) 1 t = g * w + l * u + h * (P * Mb) + h * (q * Ma) := by
      rw [e1, ← hh]; simp only [g, l]; field_simp; simp only [h]; ring
    have h3 := mul_le_mul_of_nonneg_left hM h0.le
    rw [h2] at h3
    have h4 : N ≤ (K - q) * (h * Ma) := by simp only [N]; linear_combination h3
    have h5 := mul_le_mul_of_nonneg_left h4 (div_nonneg q0.le Kq.le)
    have e2 : q / (K - q) * ((K - q) * (h * Ma)) = q * h * Ma := by field_simp
    exact h5.trans_eq e2
  have hm : P * Mb * h / w ≤ h := by
    rw [div_le_iff₀ w0, mul_comm h w]; exact mul_le_mul_of_nonneg_right le h0.le
  set m := P * Mb * h / w with hmd
  have m0 : 0 ≤ m := div_nonneg (mul_nonneg (mul_nonneg P0.le Mb0) h0.le) w0.le
  have emw : P * Mb * h = m * w := by simp only [m]; field_simp
  have bracket : 0.06 ≤ (1 - (1 - a)) * α * (1 + T) + (1 - α) * (g + m) - 0.60 * T * (1 + T) * (1 - a - w) := by
    have α1 : 1 ≤ α := by simp only [α]; linarith
    have gm : g + m ≤ 3 := by
      have : g ≤ 1 := by simp only [g]; linarith
      have : h ≤ 2 := by simp only [h]; linarith
      linarith
    have h1 : (1 - α) * 3 ≤ (1 - α) * (g + m) := mul_le_mul_of_nonpos_left gm (by linarith)
    have h2 : 0.85 * α * (1 + T) ≤ (1 - (1 - a)) * α * (1 + T) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith) (by linarith)) (by linarith)
    have h3 : 0.6 * T * (1 + T) * (1 - a - w) ≤ 0.6 * T * (1 + T) * 0.15 :=
      mul_le_mul_of_nonneg_left (by linarith) (mul_nonneg (by linarith) (by linarith))
    have h4 : 0.06 ≤ 0.85 * α * (1 + T) + (1 - α) * 3 - 0.6 * T * (1 + T) * 0.15 := by
      simp only [α]; nlinarith [sq_nonneg (T - 0.277)]
    linarith
  have PN : P * u * l * (T' - T) ≤ P * N * (T' - T) := by
    refine mul_le_mul_of_nonneg_right ?_ (sub_nonneg.2 TK)
    rw [mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ P0.le
    have h1 : 0 ≤ g * w := mul_nonneg g0 w0.le
    have h2 : 0 ≤ P * Mb * h := mul_nonneg (mul_nonneg P0.le Mb0) h0.le
    simp only [N]; linear_combination h1 + h2
  have D0 : 0 ≤ α * T * w := mul_nonneg (mul_nonneg (by simp only [α]; linarith) T0.le) w0.le
  have ZY : P * (u - α * T * w) * l * (T' - T) ≤ P * u * l * (T' - T) := by
    refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ l0) (sub_nonneg.2 TK)
    exact mul_le_mul_of_nonneg_left (by linarith) P0.le
  have m1 := mul_le_mul_of_nonneg_left bracket (mul_nonneg (mul_nonneg T0.le P0.le) w0.le)
  have m2 := mul_le_mul_of_nonneg_left slack P0.le
  clear_value m h T' g l
  have eu : u = 1 - g := by rw [hg]; ring
  have ew : w = 1 - l := by rw [hl]; ring
  have key := ps_alg (P := P) (b := b) (a := a) (T := T) (α := α) (X := q * h * Ma) (T' := T') eu ew emw hN
  have fin : (-b + T * l) * (P * (u - α * T * w)) + 0.06 * T * P * w + P * (u - α * T * w) * l * (T' - T)
      ≤ P * (g - b) * (u - α * T * w) +
        P * (q * h * Ma - g * u - ((0.60 * (T * (1 + T) * (1 - a - w)) * T + α * (T * (1 + T) * (1 - a - w))) * w
          + α * T * (P * Mb * h - l * w))) := by
    linear_combination m1 + m2 + PN + ZY - key
  have eq1 : q * Ma * h = q * h * Ma := by ring
  rw [← eq1] at fin
  exact fin

/-- COMPENSATED-SLOPE (1) -/
theorem ps_comp {a b : ℝ} {φ : ℝ → ℝ} (hb : 0 < b) (hab : b < a) (hs : a + b < 1) (p : Pr a b φ) (t : ℝ)
    (n0 : 0.06 ≤ 1 - a) (n1 : 1 - a ≤ 0.15) (bn : b < 1 - a) (hP : Pp a b (dens φ) t ≤ 0.12) :
    let w := sl b (dens φ) t; let P := Pp a b (dens φ) t; let T := ps_Tq a (Qp a b (dens φ) t)
    ∃ d, HasDerivAt (ps_Z a b (dens φ)) d t ∧ (-b + T * (1 - w)) * ps_Z a b (dens φ) t + 0.06 * T * P * w ≤ d := by
  intro w P T
  obtain ⟨V, V0, V2, hM, _⟩ := ps_V22 hb hab hs p t n0 n1 hP
  have H := adm hb hab hs p t
  have a0 : 0 < a := hb.trans hab
  have q5 : Qp a b (dens φ) t < (2.2:ℝ) ^ (1 - a) := by
    have h2 : Qp a b (dens φ) t ≤ 1 / min (4 ^ a) 2 := H.Q2
    have h4 : (2:ℝ) ≤ 4 ^ a := by
      have h5 : (4:ℝ) ^ (0.5:ℝ) ≤ 4 ^ a := rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
      have h6 : (4:ℝ) ^ (0.5:ℝ) = 2 := by
        rw [show (4:ℝ) = 2 ^ (2:ℝ) by norm_num, ← rpow_mul (by norm_num)]; norm_num
      linarith
    rw [min_eq_right h4] at h2
    have := (ps_C (a := a) (by linarith) n1).1
    linarith
  have Ma0 := ps_Mj_pos hb hab hs p t (j := a) (by linarith) (by linarith)
  have hM' : Mt (dens φ) 1 t ≤ (2.2:ℝ) ^ (1 - a) * Mt (dens φ) a t :=
    hM.trans (mul_le_mul_of_nonneg_right (rpow_le_rpow V0.le V2.le (by linarith)) Ma0.le)
  obtain ⟨d, hd, le⟩ := ps_dZ hb hab hs p t n0 n1 bn hP q5 le_rfl hM'
  refine ⟨d, hd, le_trans (le_of_eq ?_) le⟩
  change _ = _ + _ + ps_Z a b (dens φ) t * (1 - w) * (ps_Tq a (Qp a b (dens φ) t) - ps_Tq a (Qp a b (dens φ) t))
  rw [sub_self, mul_zero, add_zero]

/-- the monotone product `Z^n q^b (1 - q/C)`: the derivative of its logarithm is nonnegative above `q₀ = bC/(a+b)` -/
theorem ps_comp_mono {a b : ℝ} {φ : ℝ → ℝ} (hb : 0 < b) (hab : b < a) (hs : a + b < 1) (p : Pr a b φ) (t : ℝ)
    (n0 : 0.06 ≤ 1 - a) (n1 : 1 - a ≤ 0.15) (bn : b < 1 - a) (hP : Pp a b (dens φ) t ≤ 0.12)
    (Z0 : 0 < ps_Z a b (dens φ) t) (q0 : b * (2.2:ℝ) ^ (1 - a) / (a + b) ≤ Qp a b (dens φ) t) :
    ∃ d, HasDerivAt (fun y => (1 - a) * log (ps_Z a b (dens φ) y) + b * log (Qp a b (dens φ) y)
      + log (1 - Qp a b (dens φ) y / (2.2:ℝ) ^ (1 - a))) d t ∧ 0 ≤ d := by
  obtain ⟨d, hd, le⟩ := ps_comp hb hab hs p t n0 n1 bn hP
  have H := adm hb hab hs p t
  have a0 : 0 < a := hb.trans hab
  set C := (2.2:ℝ) ^ (1 - a) with hC
  set q := Qp a b (dens φ) t with hq
  set w := sl b (dens φ) t with hw
  have qp : 0 < q := H.Q0
  have w0 : 0 < w := H.w0
  have C1 : 1 ≤ C := (ps_C (a := a) (by linarith) n1).1
  have qC : q < C := by
    have h2 : q ≤ 1 / min (4 ^ a) 2 := H.Q2
    have h4 : (2:ℝ) ≤ 4 ^ a := by
      have h5 : (4:ℝ) ^ (0.5:ℝ) ≤ 4 ^ a := rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
      have h6 : (4:ℝ) ^ (0.5:ℝ) = 2 := by
        rw [show (4:ℝ) = 2 ^ (2:ℝ) by norm_num, ← rpow_mul (by norm_num)]; norm_num
      linarith
    rw [min_eq_right h4] at h2; linarith
  have Cq : 0 < C - q := sub_pos.2 qC
  have C0 : 0 < C := by linarith
  have dq : HasDerivAt (Qp a b (dens φ)) (q * (1 - a - w)) t := (PQ_deriv hb hab hs p t).2.1
  have e : 0 < 1 - q / C := sub_pos.2 ((div_lt_one C0).2 qC)
  have h := (((hd.log Z0.ne').const_mul (1 - a)).add ((dq.log qp.ne').const_mul b)).add (((dq.div_const C).const_sub 1).log e.ne')
  refine ⟨_, h, ?_⟩
  set T := ps_Tq a q with hT
  set Z := ps_Z a b (dens φ) t with hZ
  set P := Pp a b (dens φ) t with hP'
  have T0 : 0 < T := div_pos qp Cq
  have P0 : 0 < P := H.P0
  have aT : b ≤ a * T := by
    have h1 := (div_le_iff₀ (by linarith : 0 < a + b)).1 q0
    change b ≤ a * (q / (C - q))
    rw [← mul_div_assoc, le_div_iff₀ Cq]; linear_combination h1
  have d1 : -b + T * (1 - w) ≤ d / Z := by
    rw [le_div_iff₀ Z0]
    have : 0 ≤ 0.06 * T * P * w := by positivity
    linarith
  have e2 : -(q * (1 - a - w) / C) / (1 - q / C) = -(T * (1 - a - w)) := by
    have := Cq.ne'
    change _ = -(q / (C - q) * (1 - a - w))
    field_simp
  have e3 : q * (1 - a - w) / q = 1 - a - w := by field_simp
  have m1 := mul_le_mul_of_nonneg_left d1 (show 0 ≤ 1 - a by linarith)
  have m2 := mul_le_mul_of_nonneg_left aT w0.le
  change 0 ≤ (1 - a) * (d / Z) + b * (q * (1 - a - w) / q) + -(q * (1 - a - w) / C) / (1 - q / C)
  rw [e2, e3]
  linear_combination m1 + m2

end
end Smol1
