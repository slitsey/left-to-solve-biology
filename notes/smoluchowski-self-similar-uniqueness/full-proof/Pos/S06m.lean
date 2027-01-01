import Pos.S06l
/-! S06, part m: (4) on `P ≥ p_*` after contact. -/
open MeasureTheory Set Filter Topology Real Bio.smoluchowski_self_similar_uniqueness
namespace Smol1
noncomputable section

/-- the look back of ONE-STRIP §3 stays below `.432` -/
lemma s06_look {a b t₀ t : ℝ} {φ : ℝ → ℝ} (hb : 0 < b) (hab : b < a) (hs : a + b < 1) (p : Pr a b φ)
    (ha : 0.94 ≤ a) (ha' : a ≤ 0.95) (P0 : Pp a b (dens φ) t₀ = 0.80 * (1 - a)) (g0 : 1 - sl a (dens φ) t₀ ≤ b)
    (tt : t₀ ≤ t) (q35 : 0.35 ≤ Qp a b (dens φ) t) (wn : 1 - a < sl b (dens φ) t) :
    Qp a b (dens φ) (t - log (sl b (dens φ) t / (1 - a))) ≤ 0.432 := by
  have n0 : 0.05 ≤ 1 - a := by linarith
  have n1 : 1 - a ≤ 0.06 := by linarith
  have nn : 0 < 1 - a := by linarith
  have H := adm hb hab hs p t
  have q432' : ∀ r, t₀ ≤ r → Qp a b (dens φ) r ≤ 0.432 := fun r hr =>
    (s06_return hb hab hs p ha ha' P0 g0 hr).le
  refine q432' _ ?_
  have dq : ∀ r, HasDerivAt (fun r => log (Qp a b (dens φ) r) - 0.06 * r) (1 - a - sl b (dens φ) r - 0.06) r := by
    intro r
    have Q0 := (adm hb hab hs p r).Q0
    have h := (((PQ_deriv hb hab hs p r).2.1).log Q0.ne').sub ((hasDerivAt_id r).const_mul 0.06)
    refine h.congr_deriv ?_
    rw [mul_div_cancel_left₀ _ Q0.ne', mul_one]
  have an : Antitone (fun r => log (Qp a b (dens φ) r) - 0.06 * r) := by
    refine antitone_of_deriv_nonpos (fun r => (dq r).differentiableAt) (fun r => ?_)
    rw [(dq r).deriv]
    have := (adm hb hab hs p r).w0
    linarith
  have h := an tt
  simp only at h
  have arr := (s06_arrive hb hab hs p ha ha' t₀ P0 g0).1
  have Q00 := (adm hb hab hs p t₀).Q0
  have l1 : 1 ≤ log (Qp a b (dens φ) t) - log (Qp a b (dens φ) t₀) := by
    have h1 : exp 1 ≤ Qp a b (dens φ) t / Qp a b (dens φ) t₀ := by
      have e := Real.exp_one_lt_d9
      rw [le_div_iff₀ Q00]
      have := mul_le_mul e.le arr.le Q00.le (by norm_num)
      linarith
    have h2 := log_le_log (exp_pos 1) h1
    rwa [log_exp, log_div H.Q0.ne' Q00.ne'] at h2
  have w1 : sl b (dens φ) t < 1 := lt_of_le_of_lt H.wu H.u1
  have L3 : log (sl b (dens φ) t / (1 - a)) ≤ 3 := by
    have h1 : sl b (dens φ) t / (1 - a) ≤ exp 3 := by
      have h2 : sl b (dens φ) t / (1 - a) ≤ 20 := by rw [div_le_iff₀ nn]; linarith
      have e1 := Real.exp_one_gt_d9
      have e3 : exp 3 = exp 1 ^ (3:ℕ) := by rw [← exp_nat_mul]; norm_num
      have h3 : (2.7182818283:ℝ) ^ (3:ℕ) ≤ exp 1 ^ (3:ℕ) := pow_le_pow_left₀ (by norm_num) e1.le _
      have h4 : (20:ℝ) ≤ 2.7182818283 ^ (3:ℕ) := by norm_num
      rw [e3]; exact h2.trans (h4.trans h3)
    have h2 := log_le_log (div_pos H.w0 nn) h1
    rwa [log_exp] at h2
  linarith

set_option maxHeartbeats 400000 in
/-- (4) above `q = .40` with `P < .18`: the moment bounds -/
lemma s06_mom {a b t ρ c : ℝ} {φ : ℝ → ℝ} (hb : 0 < b) (hab : b < a) (hs : a + b < 1) (p : Pr a b φ)
    (ha : 0.94 ≤ a) (ha' : a ≤ 0.95) (q40 : 0.40 < Qp a b (dens φ) t) (q432 : Qp a b (dens φ) t < 0.432)
    (P18 : Pp a b (dens φ) t < 0.18) (hp : 0.048 ≤ ρ ^ 2 * Pp a b (dens φ) t) (R1 : 1 ≤ ρ ^ 2) (c0 : 0 ≤ c)
    (c1 : c ≤ 0.0147 * 0.432 ^ 2) :
    Qp a b (dens φ) t * Kj a (sl a (dens φ) t - sl b (dens φ) t) + Pp a b (dens φ) t * Kj b (-(a - b))
      + c / (ρ ^ 2 * Pp a b (dens φ) t) < 1 := by
  have n0 : 0.05 ≤ 1 - a := by linarith
  have n1 : 1 - a ≤ 0.06 := by linarith
  have nn : 0 < 1 - a := by linarith
  have b1 : b ≤ 0.06 := by linarith
  have H := adm hb hab hs p t
  have past := s06_past hb hab hs p ha ha' t
  have slope := s06_slope (t := t) hb hab hs p
  set q := Qp a b (dens φ) t with hq
  set P := Pp a b (dens φ) t with hP
  set u := sl a (dens φ) t with hu
  set w := sl b (dens φ) t with hw
  have q0 : 0 < q := H.Q0
  have P00 : 0 < P := H.P0
  have w0 : 0 < w := H.w0
  have wu : w ≤ u := H.wu
  have u1 : u < 1 := H.u1
  have past' : w ≤ 1.25 * P := past
  have cP : c / (ρ ^ 2 * P) ≤ c / P :=
    div_le_div_of_nonneg_left c0 P00 (le_mul_of_one_le_left P00.le R1)
  have th := (s06_Th9 hb hab hs p ha ha' (t := t) (by linarith)).2
  rw [← hq, ← hP, ← hu, ← hw] at th
  set g : ℝ := 1 - u with hg
  set l : ℝ := 1 - w with hl
  have g00 : 0 < g := by linarith
  have gl : g ≤ l := by linarith
  have w225 : w ≤ 0.225 := by linarith
  have l775 : 0.775 ≤ l := by linarith
  have l0 : 0 < l := by linarith
  have M0 : 0 < Mt (dens φ) 1 t := H.M0
  have M3 : Mt (dens φ) 1 t ≤ 1 + P * max 1 (Mt (dens φ) 1 t) ^ b
      + (1 + P * max 1 (Mt (dens φ) 1 t) ^ b - 2 * (1 - w)) * ((1 - u) / (1 - w)) := H.M3
  rw [← hg, ← hl] at M3
  have M2h : Mt (dens φ) 1 t * (g + l) ≤ 2 := slope.2
  have slope1 : q * (g + l) ≤ Mt (dens φ) 1 t ^ (1 - a) * g := slope.1
  set M := Mt (dens φ) 1 t with hM
  have M259 : M ≤ 2.59 := by
    have := mul_le_mul_of_nonneg_left (show 0.775 ≤ g + l by linarith) M0.le
    linarith
  have p59 : ∀ x e : ℝ, 0 < x → x ≤ 2.59 → 1 ≤ x → 0 ≤ e → e ≤ 0.06 → x ^ e ≤ 1.06 := by
    intro x e x0 x1 x2 e0 e1
    have h1 : x ^ e ≤ x ^ (0.06:ℝ) := rpow_le_rpow_of_exponent_le x2 e1
    have h2 : x ^ (0.06:ℝ) ≤ (2.59:ℝ) ^ (0.06:ℝ) := rpow_le_rpow x0.le x1 (by norm_num)
    have ea : (2.59:ℝ) ^ (0.06:ℝ) = ((2.59:ℝ) ^ (3:ℕ)) ^ ((1:ℝ)/50) := by
      rw [← rpow_natCast, ← rpow_mul (by norm_num)]; norm_num
    have eb : (1.06:ℝ) = ((1.06:ℝ) ^ (50:ℕ)) ^ ((1:ℝ)/50) := by
      rw [← rpow_natCast, ← rpow_mul (by norm_num)]; norm_num
    have h3 : (2.59:ℝ) ^ (0.06:ℝ) ≤ 1.06 := by
      rw [ea, eb]; exact rpow_le_rpow (by norm_num) (by norm_num) (by norm_num)
    exact h1.trans (h2.trans h3)
  have R : ∀ N : ℝ, M ^ (1 - a) ≤ N → q < N → q / (N - q) ≤ g / l := by
    intro N hN qN
    have h := slope1.trans (mul_le_mul_of_nonneg_right hN g00.le)
    rw [div_le_div_iff₀ (by linarith) l0]; linarith
  have Mn106 : M ^ (1 - a) ≤ 1.06 := by
    rcases le_total M 1 with h | h
    · exact (rpow_le_one M0.le h nn.le).trans (by norm_num)
    · exact p59 M (1 - a) M0 M259 h nn.le n1
  have R60 : 0.60 ≤ g / l := le_trans (by rw [le_div_iff₀ (by linarith)]; linarith) (R 1.06 Mn106 (by linarith))
  have Rn : 0 ≤ g / l := div_nonneg g00.le l0.le
  have mb : max 1 M ^ b ≤ 1.06 := p59 _ b (lt_of_lt_of_le one_pos (le_max_left _ _))
    (max_le (by norm_num) M259) (le_max_left _ _) hb.le b1
  have M1 : M ≤ 1 := by
    have h1 : P * max 1 M ^ b ≤ P * 1.06 := mul_le_mul_of_nonneg_left mb P00.le
    have h2 : 1 + P * max 1 M ^ b - 2 * l ≤ -0.359 := by linarith
    have h3 := mul_le_mul_of_nonneg_right h2 Rn
    linarith
  have M3' : M ≤ 1 + P + (1 + P - 2 * l) * (g / l) := by
    rwa [max_eq_left M1, one_rpow, mul_one] at M3
  rcases le_or_gt 0.07 P with P07 | P07
  · have Mn : M ^ (1 - a) ≤ 1 := rpow_le_one M0.le M1 nn.le
    have h1 := th 1 Mn (by norm_num) (by norm_num)
    have h2 := s06_Phi_mono (N := 1) (y := q) (z := 0.432) (by norm_num) q432.le le_rfl q0.le
    have h3 : s06_Phi 1 0.432 ≤ 0.944 := by unfold s06_Phi; norm_num
    have t := s06_quad (x := P) (x0 := 0.07) (x1 := 0.18) (c := c) (B := 0.055) (by norm_num) P07 P18.le
      (by rw [← le_sub_iff_add_le', div_le_iff₀ (by norm_num : (0:ℝ) < 0.07)]; linarith only [c1])
      (by rw [← le_sub_iff_add_le', div_le_iff₀ (by norm_num : (0:ℝ) < 0.18)]; linarith only [c1])
    linarith
  have pow05 : ∀ c d : ℝ, M ≤ c → c ≤ d ^ 20 → 0 ≤ d → M ^ (1 - a) ≤ d := by
    intro c d h cd d0
    have h1 : M ^ (1 - a) ≤ M ^ (0.05:ℝ) := rpow_le_rpow_of_exponent_ge M0 M1 n0
    have h2 : M ^ (0.05:ℝ) ≤ (d ^ 20) ^ (0.05:ℝ) := rpow_le_rpow M0.le (h.trans cd) (by norm_num)
    have e : (d ^ 20) ^ (0.05:ℝ) = d := by
      rw [← rpow_natCast, ← rpow_mul d0]; norm_num
    linarith
  have M617 : M ≤ 0.617 := by
    have h2 : 1 + P - 2 * l ≤ -0.755 := by linarith
    have h3 := mul_le_mul_of_nonneg_right h2 Rn
    linarith
  have Mn977 : M ^ (1 - a) ≤ 0.977 := pow05 _ _ M617 (by norm_num) (by norm_num)
  have R69 : 0.693 ≤ g / l :=
    le_trans (by rw [le_div_iff₀ (by linarith)]; linarith) (R 0.977 Mn977 (by linarith))
  have l91 : 0.9125 ≤ l := by linarith
  have uq : u ≤ q := by
    have e : g / l * l = g := by field_simp
    have := mul_le_mul R69 l91 (by norm_num) Rn
    linarith
  have wP : w ≤ P := by
    have h := H.wP
    change w ≤ P * (u / q) ^ (b / a) at h
    have a0 : 0 < a := by linarith
    have : (u / q) ^ (b / a) ≤ 1 :=
      rpow_le_one (div_nonneg (by linarith) q0.le) ((div_le_one q0).2 uq) (div_nonneg hb.le a0.le)
    exact h.trans (mul_le_of_le_one_right P00.le this)
  have M79 : M ≤ 1.07 - 0.79 * (g / l) := by
    have h2 : 1 + P - 2 * l ≤ -0.79 := by linarith
    have h3 := mul_le_mul_of_nonneg_right h2 Rn
    linarith
  have M523 : M ≤ 0.5226 := by linarith
  have Mn969 : M ^ (1 - a) ≤ 0.969 := pow05 _ _ M523 (by norm_num) (by norm_num)
  have R70 : 0.7029 ≤ g / l :=
    le_trans (by rw [le_div_iff₀ (by linarith)]; linarith) (R 0.969 Mn969 (by linarith))
  have M515 : M ≤ 0.5148 := by linarith
  have Mn968 : M ^ (1 - a) ≤ 0.968 := pow05 _ _ M515 (by norm_num) (by norm_num)
  have h1 := th 0.968 Mn968 (by norm_num) (by norm_num)
  have h2 := s06_Phi_mono (N := 0.968) (y := q) (z := 0.432) (by norm_num) q432.le le_rfl q0.le
  have h3 : s06_Phi 0.968 0.432 ≤ 0.9325 := by unfold s06_Phi; norm_num
  have t := s06_tail (x1 := 0.07) (B := 0.06725) hp R1 P00 P07.le c0
    (by rw [← le_sub_iff_add_le', div_le_iff₀ (by norm_num : (0:ℝ) < 0.048)]; linarith only [c1])
    (by rw [← le_sub_iff_add_le', div_le_iff₀ (by norm_num : (0:ℝ) < 0.07)]; linarith only [c1])
  linarith

set_option maxHeartbeats 400000 in
/-- (4) on `P ≥ p_*` after contact -/
lemma s06_high {a b t₀ t : ℝ} {φ : ℝ → ℝ} (hb : 0 < b) (hab : b < a) (hs : a + b < 1) (p : Pr a b φ)
    (ha : 0.94 ≤ a) (ha' : a ≤ 0.95) (P0 : Pp a b (dens φ) t₀ = 0.80 * (1 - a)) (g0 : 1 - sl a (dens φ) t₀ ≤ b)
    (tt : t₀ ≤ t) (Pge : 0.80 * (1 - a) ≤ Pp a b (dens φ) t) :
    Qp a b (dens φ) t * Kj a (sl a (dens φ) t - sl b (dens φ) t) + Pp a b (dens φ) t * Kj b (-(a - b))
      + 0.0147 * Qp a b (dens φ) t ^ 2 / ((0.06 / (1 - a)) ^ 2 * Pp a b (dens φ) t) < 1 := by
  have n0 : 0.05 ≤ 1 - a := by linarith
  have n1 : 1 - a ≤ 0.06 := by linarith
  have nn : 0 < 1 - a := by linarith
  have bn : b < 1 - a := by linarith
  have b1 : b ≤ 0.06 := by linarith
  have H := adm hb hab hs p t
  have q432 := s06_return hb hab hs p ha ha' P0 g0 tt
  have peak := s06_peak hb hab hs p ha ha' t
  have past := s06_past hb hab hs p ha ha' t
  have look : 0.35 ≤ Qp a b (dens φ) t → 1 - a < sl b (dens φ) t →
      Qp a b (dens φ) (t - log (sl b (dens φ) t / (1 - a))) ≤ 0.432 :=
    fun q35 wn => s06_look hb hab hs p ha ha' P0 g0 tt q35 wn
  have ceil : 0.35 ≤ Qp a b (dens φ) t →
      Qp a b (dens φ) t * Kj a (sl a (dens φ) t - sl b (dens φ) t) + Pp a b (dens φ) t * Kj b (-(a - b))
        ≤ s06_Phi 1.043 0.432 + 0.017 := fun q35 =>
    s06_ceil hb hab hs p ha ha' q35 q432.le le_rfl (by norm_num) (look q35)
  have th35 := fun h => s06_Th35 (t := t) hb hab hs p ha ha' h
  have th9 := fun h => s06_Th9 (t := t) hb hab hs p ha ha' h
  have slope := s06_slope (t := t) hb hab hs p
  set q := Qp a b (dens φ) t with hq
  set P := Pp a b (dens φ) t with hP
  set u := sl a (dens φ) t with hu
  set w := sl b (dens φ) t with hw
  have q0 : 0 < q := H.Q0
  have P00 : 0 < P := H.P0
  have w0 : 0 < w := H.w0
  have wu : w ≤ u := H.wu
  have u1 : u < 1 := H.u1
  have P614 : P ≤ 0.614 := by linarith
  have past' : w ≤ 1.25 * P := past
  set Θ := q * Kj a (u - w) + P * Kj b (-(a - b)) with hΘ
  set ρ : ℝ := 0.06 / (1 - a) with hρ
  have ρ1 : 1 ≤ ρ := by rw [hρ, le_div_iff₀ nn]; linarith
  have R1 : 1 ≤ ρ ^ 2 := one_le_pow₀ ρ1
  have hp : 0.048 ≤ ρ ^ 2 * P := by
    have h1 : ρ * (0.80 * (1 - a)) = 0.048 := by rw [hρ]; field_simp; ring
    have h2 : ρ * (0.80 * (1 - a)) ≤ ρ * P := mul_le_mul_of_nonneg_left Pge (by linarith)
    have h3 := mul_le_mul_of_nonneg_left ρ1 (show 0 ≤ ρ * P from mul_nonneg (by linarith) P00.le)
    linarith
  set c : ℝ := 0.0147 * q ^ 2 with hc
  have c0 : 0 ≤ c := mul_nonneg (by norm_num) (sq_nonneg _)
  have cq : ∀ z : ℝ, q ≤ z → c ≤ 0.0147 * z ^ 2 := fun z hz =>
    mul_le_mul_of_nonneg_left (pow_le_pow_left₀ q0.le hz 2) (by norm_num)
  have cP : c / (ρ ^ 2 * P) ≤ c / P :=
    div_le_div_of_nonneg_left c0 P00 (le_mul_of_one_le_left P00.le R1)
  change Θ + c / (ρ ^ 2 * P) < 1
  rcases le_or_gt q 0.35 with q35 | q35
  · have h1 := th35 q35
    have c1 := cq 0.35 q35
    have t := s06_tail (x1 := 0.614) (B := 0.167) hp R1 P00 P614 c0
      (by rw [← le_sub_iff_add_le', div_le_iff₀ (by norm_num : (0:ℝ) < 0.048)]; linarith only [c1])
      (by rw [← le_sub_iff_add_le', div_le_iff₀ (by norm_num : (0:ℝ) < 0.614)]; linarith only [c1])
    linarith
  rcases le_or_gt 0.18 P with P18 | P18
  · have h1 := ceil q35.le
    have c1 := cq 0.432 q432.le
    have h2 : c / P ≤ 0.0153 := by
      rw [div_le_iff₀ P00]; linarith only [c1, P18]
    have h3 : s06_Phi 1.043 0.432 ≤ 0.960 := by unfold s06_Phi; norm_num
    linarith
  rcases le_or_gt q 0.40 with q40 | q40
  · have h1 := (th9 q35.le).1
    have h2 := s06_Phi_slope q40 (by norm_num)
    have h3 : s06_Phi 1.043 0.40 ≤ 0.912 := by unfold s06_Phi; norm_num
    have c1 := cq 0.40 q40
    have t := s06_tail (x1 := 0.18) (B := 0.08) hp R1 P00 P18.le c0
      (by rw [← le_sub_iff_add_le', div_le_iff₀ (by norm_num : (0:ℝ) < 0.048)]; linarith only [c1])
      (by rw [← le_sub_iff_add_le', div_le_iff₀ (by norm_num : (0:ℝ) < 0.18)]; linarith only [c1])
    linarith
  -- above `.40`: the moment bounds
  exact s06_mom hb hab hs p ha ha' q40 q432 P18 hp R1 c0 (cq 0.432 q432.le)
end
end Smol1
