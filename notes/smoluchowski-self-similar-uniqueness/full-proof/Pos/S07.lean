import Pos.S07k
import Pos.S07l
import Pos.Pair
import Pos.Second

/-! S07: injectivity for `.93 <= a <= .94` (PAPER.md 7351-7570). -/
namespace Smol1
open Real Set MeasureTheory Filter Topology

noncomputable section

/-- normalise `∫ x^(1+a) = 1` by a dilation: `P, Q, u, w` are shifted in log time -/
lemma s07_norm {a b : ℝ} {φ : ℝ → ℝ} (hb : 0 < b) (hab : b < a) (hs : a + b < 1) (p : Pr a b φ) :
    ∃ (ψ : ℝ → ℝ) (c : ℝ), Measurable ψ ∧ WP a b (dens ψ) ∧ Mom (dens ψ) (1 + a) = 1 ∧
      ∀ t, Pp a b (dens φ) t = Pp a b (dens ψ) (t + c) ∧ sl a (dens φ) t = sl a (dens ψ) (t + c) ∧
        sl b (dens φ) t = sl b (dens ψ) (t + c) := by
  have P := p.wp
  have i := ad_mom hb hab hs P (p := 1 + a) (by linarith) (by linarith)
  have M0 : 0 < Mom (dens φ) (1 + a) := by
    unfold Mom
    rw [integral_pos_iff_support_of_nonneg_ae (P.pos.mono fun x hx => (rpow_pos_of_pos hx _).le) i]
    refine pos_iff_ne_zero.2 fun h => P.ne (Measure.measure_univ_eq_zero.1 ?_)
    refine measure_mono_null (fun x _ => ?_) (measure_union_null h (ae_iff.1 P.pos))
    by_cases hx : 0 < x
    · exact Or.inl (rpow_pos_of_pos hx _).ne'
    · exact Or.inr hx
  set κ := Mom (dens φ) (1 + a) ^ (1 - b)⁻¹ with hκ
  have κ0 : 0 < κ := rpow_pos_of_pos M0 _
  set c := log κ with hc
  set ψ : ℝ → ℝ := fun x => κ ^ (a + b + 1) * φ (κ * x) with hψ
  have e : dil a b κ (dens φ) = dens ψ := pair_dil_dens κ0 p.meas
  have nrm : Mom (dens ψ) (1 + a) = 1 := by
    rw [← e, dil_mom κ0 P, show a + b - (1 + a) = -(1 - b) by ring, rpow_neg κ0.le, hκ,
      rpow_inv_rpow M0.le (by linarith), inv_mul_cancel₀ M0.ne']
  have m : Measurable ψ := by
    show Measurable fun x => κ ^ (a + b + 1) * φ (κ * x)
    exact (p.meas.comp (measurable_const_mul κ)).const_mul _
  have wψ : WP a b (dens ψ) := by rw [← e]; exact dil_wp κ0 P
  refine ⟨ψ, c, m, wψ, nrm, fun t => ?_⟩
  have ex : exp (t + c) / κ = exp t := by rw [exp_add, hc, exp_log κ0, mul_div_cancel_right₀ _ κ0.ne']
  have k : ∀ i j : ℝ, i + j = a + b → exp (-(i * (t + c))) * κ ^ (a + b - j) = exp (-(i * t)) := fun i j h => by
    rw [rpow_def_of_pos κ0, ← hc, ← exp_add, ← h]; congr 1; ring
  have P1 : Pp a b (dens φ) t = Pp a b (dens ψ) (t + c) := by
    unfold Pp; rw [← e, pair_Tr_dil κ0 P.pos, ex, ← mul_assoc, k b a (by ring)]
  have S : ∀ j, sl j (dens φ) t = sl j (dens ψ) (t + c) := fun j => by
    unfold sl
    rw [← e, pair_Tr_dil κ0 P.pos, pair_Td_dil κ0 P.pos, ex]
    have h : exp (t + c) = exp t * κ := by rw [exp_add, hc, exp_log κ0]
    have kj := (rpow_pos_of_pos κ0 (a + b - j)).ne'
    rw [h, show exp t * κ * (κ ^ (a + b - j) / κ * Td (dens φ) j (exp t))
        = κ ^ (a + b - j) * (exp t * Td (dens φ) j (exp t)) by have := κ0.ne'; field_simp <;> ring,
      mul_div_mul_left _ _ kj]
  exact ⟨P1, S a, S b⟩

/-- the switch: `P(.44) > .13` and `k <= 2.17 P` up to then -/
lemma s07_switch {a b : ℝ} {φ : ℝ → ℝ} (hb : 0 < b) (hab : b < a) (hs : a + b < 1) (h : 0.93 ≤ a) (h' : a ≤ 0.94)
    (p : Pr a b φ) : ∃ t₁, 0.13 < Pp a b (dens φ) t₁ ∧
      ∀ t ≤ t₁, sl a (dens φ) t - sl b (dens φ) t ≤ 2.17 * Pp a b (dens φ) t := by
  have b7 : b < 0.07 := by linarith
  have m : 0 < 1 - b := by linarith
  obtain ⟨ψ, c, mψ, W, nrm, sh⟩ := s07_norm hb hab hs p
  have e7 : b / (1 - b) ≤ 7 / 93 := by rw [div_le_iff₀ m]; linarith
  have lo6 : (6:ℝ) ≤ 6 ^ (1 / (1 - b)) := by
    have : 1 ≤ 1 / (1 - b) := by rw [le_div_iff₀ m]; linarith
    have := rpow_le_rpow_of_exponent_le (show (1:ℝ) ≤ 6 by norm_num) this
    rwa [rpow_one] at this
  have l6 : log 6 ≤ 1.7918 := by
    have e : (6:ℝ) = (1 - 0.25) * 2 ^ 3 := by norm_num
    rw [e, log_mul (by norm_num) (by norm_num), log_pow]
    have u := (s07_log (x := 0.25) (by rw [abs_of_nonneg (by norm_num)]; norm_num) 10).2
    rw [abs_of_nonneg (show (0:ℝ) ≤ 0.25 by norm_num)] at u
    have := log_two_lt_d9
    norm_num [Finset.sum_range_succ] at u ⊢; linarith
  have hi6 : (6:ℝ) ^ (1 / (1 - b)) ≤ 6.88 := by
    have e : 1 / (1 - b) ≤ 100 / 93 := by rw [div_le_iff₀ m]; linarith
    refine (rpow_le_rpow_of_exponent_le (by norm_num) e).trans ?_
    have e2 : (100:ℝ) / 93 = 1 + 7 / 93 := by norm_num
    rw [e2, rpow_add (by norm_num), rpow_one]
    have : (6:ℝ) ^ ((7:ℝ) / 93) ≤ 6.88 / 6 := by
      rw [rpow_def_of_pos (by norm_num)]
      have l : log 6 * (7 / 93) ≤ log (6.88 / 6) := by
        have a1 : 0.135 ≤ log (6.88 / 6) := by
          have e : (6.88:ℝ) / 6 = (600 / 688)⁻¹ := by norm_num
          have e2 : (600:ℝ) / 688 = 1 - 88 / 688 := by norm_num
          rw [e, log_inv, e2]
          have u := (s07_log (x := 88 / 688) (by rw [abs_of_nonneg (by norm_num)]; norm_num) 6).2
          rw [abs_of_nonneg (show (0:ℝ) ≤ 88 / 688 by norm_num)] at u
          norm_num [Finset.sum_range_succ] at u ⊢; linarith
        linarith
      exact (exp_le_exp.2 l).trans_eq (exp_log (by norm_num))
    have := mul_le_mul_of_nonneg_left this (show (0:ℝ) ≤ 6 by norm_num)
    linarith
  set s := log 0.44 with hs'
  have es : exp s = 0.44 := exp_log (by norm_num)
  have s0 : s ≤ 0 := log_nonpos (by norm_num) (by norm_num)
  set K := (6:ℝ) ^ (1 / (1 - b)) with hK
  have K0 : 0 < K := by linarith
  refine ⟨s - c, ?_, fun t ht => ?_⟩
  · have st := (start hb hab hs mψ W nrm s).1
    rw [es, ← hK] at st
    rw [(sh (s - c)).1, show s - c + c = s by ring]
    have x : 2.64 ≤ 0.44 * K := by linarith
    have ex : exp (-(0.44 * K)) ≤ 1 / 13 := by
      have e1 : exp (-(0.44 * K)) ≤ exp (-2.64) := exp_le_exp.2 (by linarith)
      have e2 : (13:ℝ) ≤ exp 2.64 := by
        have e : (2.64:ℝ) = 1 + 1 + 0.64 := by norm_num
        rw [e, exp_add, exp_add]
        have a1 := exp_one_gt_d9
        have a2 := quadratic_le_exp_of_nonneg (show (0:ℝ) ≤ 0.64 by norm_num)
        have := mul_le_mul (mul_le_mul a1.le a1.le (by norm_num) (exp_pos 1).le) a2 (by norm_num) (by positivity)
        norm_num at this ⊢; linarith
      refine e1.trans ?_
      rw [exp_neg, one_div]
      exact inv_anti₀ (by norm_num) e2
    have eb : exp (b * s) ≤ 1 := by
      rw [← exp_zero]; exact exp_le_exp.2 (mul_nonpos_of_nonneg_of_nonpos hb.le s0)
    have P0 : 0 ≤ Pp a b (dens ψ) s := by
      by_contra c0
      push Not at c0
      have := mul_neg_of_neg_of_pos c0 (mul_pos (exp_pos (b * s)) K0)
      rw [← mul_assoc] at this
      linarith
    have a1 : Pp a b (dens ψ) s * exp (b * s) * K ≤ Pp a b (dens ψ) s * 6.88 := by
      have := mul_le_mul eb hi6 K0.le zero_le_one
      have := mul_le_mul_of_nonneg_left this P0
      linarith
    linarith
  · have st := (start hb hab hs mψ W nrm (t + c)).2
    rw [(sh t).1, (sh t).2.1, (sh t).2.2]
    have tc : t + c ≤ s := by linarith
    have P0 : 0 < Pp a b (dens φ) t := (adm hb hab hs p t).P0
    have w0 := (adm hb hab hs p t).w0
    have w1 : sl b (dens φ) t < 1 := lt_of_le_of_lt (adm hb hab hs p t).wu (adm hb hab hs p t).u1
    rw [(sh t).1] at P0
    rw [(sh t).2.2] at w0 w1
    have f : (6:ℝ) ^ (b / (1 - b)) * exp (b * (t + c)) ≤ 1.085 := by
      have a1 : exp (b * (t + c)) ≤ exp (b * s) := exp_le_exp.2 (mul_le_mul_of_nonneg_left tc hb.le)
      have a2 := mul_le_mul_of_nonneg_left a1 (rpow_nonneg (show (0:ℝ) ≤ 6 by norm_num) (b / (1 - b)))
      refine a2.trans ?_
      have e : (6:ℝ) ^ (b / (1 - b)) * exp (b * s) = (0.44 * K) ^ b := by
        rw [mul_rpow (by norm_num) K0.le, hK, ← rpow_mul (by norm_num), one_div_mul_eq_div,
          rpow_def_of_pos (show (0:ℝ) < 0.44 by norm_num), ← hs', mul_comm s b]
        exact mul_comm _ _
      rw [e]
      have x : 0.44 * K ≤ 3.0272 := by linarith
      refine (rpow_le_rpow (by positivity) x hb.le).trans ?_
      refine (rpow_le_rpow_of_exponent_le (by norm_num) b7.le).trans ?_
      rw [rpow_def_of_pos (by norm_num)]
      have l : log 3.0272 ≤ 1.11 := by
        have e : (3.0272:ℝ) = (1 - (-0.5136)) * 2 := by norm_num
        rw [e, log_mul (by norm_num) two_ne_zero]
        have u := (s07_log (x := -0.5136) (by rw [abs_neg, abs_of_nonneg (by norm_num)]; norm_num) 14).2
        rw [abs_neg, abs_of_nonneg (show (0:ℝ) ≤ 0.5136 by norm_num)] at u
        have := log_two_lt_d9
        norm_num [Finset.sum_range_succ] at u ⊢; linarith
      refine (exp_le_exp.2 (show log 3.0272 * 0.07 ≤ 0.0777 by linarith)).trans ?_
      have := (abs_le.1 (abs_exp_sub_one_sub_id_le (x := 0.0777) (by rw [abs_of_nonneg (by norm_num)]; norm_num))).2
      norm_num at this ⊢; linarith
    refine st.trans ?_
    have a1 : 6 ^ (b / (1 - b)) * exp (b * (t + c)) * Pp a b (dens ψ) (t + c) ≤ 1.085 * Pp a b (dens ψ) (t + c) :=
      mul_le_mul_of_nonneg_right f P0.le
    have a2 : 0 ≤ 6 ^ (b / (1 - b)) * exp (b * (t + c)) * Pp a b (dens ψ) (t + c) :=
      mul_nonneg (mul_nonneg (rpow_nonneg (by norm_num) _) (exp_pos _).le) P0.le
    have := mul_le_mul (show 2 * (1 - sl b (dens ψ) (t + c)) ≤ 2 by linarith) a1 a2 (by norm_num)
    linarith

theorem S07 {a b : ℝ} (hb : 0 < b) (hab : b < a) (hs : a + b < 1) (h : 0.93 ≤ a) (h' : a ≤ 0.94) : InjAt a b := by
  intro φ ξ p env lin z
  set n := 1 - a with hn
  have n0 : 0.06 ≤ n := by rw [hn]; linarith
  have n1 : n ≤ 0.07 := by rw [hn]; linarith
  have bn : b < n := by rw [hn]; linarith
  have n' : 0 < n := by linarith
  have ea : a = 1 - n := by rw [hn]; ring
  have p57 : n / 1.23 ≤ 0.057 := by rw [div_le_iff₀ (by norm_num)]; linarith
  have p0 : 0 < n / 1.23 := div_pos n' (by norm_num)
  have cP : Continuous (Pp a b (dens φ)) := (ps_left hb hab hs p).1
  obtain ⟨T0, PT, early⟩ := s07_switch hb hab hs h h' p
  -- the basic bounds at every point
  have AB : ∀ t, 0 < (1 - a ^ 2) * Qp a b (dens φ) t / Gamma (2 - a) ∧
      (1 - a ^ 2) * Qp a b (dens φ) t / Gamma (2 - a) ≤ 2.01 * n * Qp a b (dens φ) t ∧
      0.87204 * Pp a b (dens φ) t ≤ (a - b) * ((1 - b ^ 2) * Pp a b (dens φ) t / Gamma (2 - b)) := by
    intro t
    have q0 := (adm hb hab hs p t).Q0
    have P0 := (adm hb hab hs p t).P0
    have Ab := ps_AB (n := n) (b := b) (q := Qp a b (dens φ) t) (P := Pp a b (dens φ) t) n0 (by linarith) hb bn q0.le P0.le
    simp only at Ab
    rw [← ea] at Ab
    obtain ⟨Al, Au, _, _, Bl, _⟩ := Ab
    refine ⟨lt_of_lt_of_le (mul_pos (mul_pos (by norm_num) n') q0) Al, Au, ?_⟩
    have a2 : 0.87204 ≤ (a - b) * (1 + 0.2 * b) := by
      have m1 := mul_nonneg (show 0 ≤ 0.07 - n by linarith) (show 0 ≤ 1.828 + 0.4 * n by linarith)
      have m2 := mul_nonneg (show 0 ≤ n - b by linarith) (show 0 ≤ 0.8 + 0.6 * n - 0.2 * (n - b) by linarith)
      rw [show a - b = 1 - n - b by rw [ea]]
      linarith
    have := mul_le_mul_of_nonneg_left Bl (show 0 ≤ a - b by linarith)
    have := mul_le_mul_of_nonneg_right a2 P0.le
    linarith
  have D0 : ∀ t, 0 < 1 - Qp a b (dens φ) t * Kj a (sl a (dens φ) t - sl b (dens φ) t) - Pp a b (dens φ) t * Kj b (-(a - b)) := by
    intro t
    have := s07_turn hb hab hs h h' p t 0 le_rfl (Or.inl rfl)
    linarith
  -- the initial test
  have test : ∀ t, (t ≤ T0 ∨ n / 1.23 ≤ Pp a b (dens φ) t) →
      (1 - a ^ 2) * Qp a b (dens φ) t / Gamma (2 - a) * (sl a (dens φ) t - sl b (dens φ) t) <
        (a - b) * ((1 - b ^ 2) * Pp a b (dens φ) t / Gamma (2 - b)) := by
    intro t ht
    obtain ⟨A0, Au, dB⟩ := AB t
    have Ad := adm hb hab hs p t
    have q0 := Ad.Q0
    have P0 := Ad.P0
    have q444 : Qp a b (dens φ) t ≤ 0.444 := (s07_qK hb hab hs h h' p t).trans (by rw [← hn]; linarith)
    have k0 : 0 ≤ sl a (dens φ) t - sl b (dens φ) t := sub_nonneg.2 Ad.wu
    have nq : 0 < n * Qp a b (dens φ) t := mul_pos n' q0
    rcases le_or_gt t T0 with c | c
    · have e := early t c
      have a1 := mul_le_mul Au e k0 (by positivity)
      have nq1 : n * Qp a b (dens φ) t ≤ 0.03108 := (mul_le_mul n1 q444 q0.le (by norm_num)).trans (by norm_num)
      have := mul_le_mul_of_nonneg_right nq1 P0.le
      linarith
    have Pp' : n / 1.23 ≤ Pp a b (dens φ) t := ht.resolve_left (not_le.2 c)
    -- `z <= 1 - 1.8 q`, hence `k <= 1 - .9 q`
    have k9 : sl a (dens φ) t - sl b (dens φ) t ≤ 1 - 0.9 * Qp a b (dens φ) t := by
      have m4 : Mt (dens φ) 1 t ≤ 4 := Ad.M4
      have M0 : 0 < Mt (dens φ) 1 t := Ad.M0
      have M4n : Mt (dens φ) 1 t ^ (1 - a) ≤ 10 / 9 := by
        rw [← hn]
        refine (rpow_le_rpow M0.le m4 n'.le).trans ((rpow_le_rpow_of_exponent_le (by norm_num) n1).trans ?_)
        rw [rpow_def_of_pos (by norm_num)]
        have l : log 4 * 0.07 ≤ 0.09705 := by
          have e : (4:ℝ) = 2 ^ 2 := by norm_num
          rw [e, log_pow]
          have := log_two_lt_d9
          push_cast; linarith
        refine (exp_le_exp.2 l).trans ?_
        have := (abs_le.1 (abs_exp_sub_one_sub_id_le (x := 0.09705) (by rw [abs_of_nonneg (by norm_num)]; norm_num))).2
        norm_num at this ⊢; linarith
      set u := sl a (dens φ) t with hu
      set w := sl b (dens φ) t with hw
      set q := Qp a b (dens φ) t with hq
      have w0 : 0 < w := Ad.w0
      have u1 : u < 1 := Ad.u1
      have wu : w ≤ u := Ad.wu
      have g0 : 0 < 1 - u := by linarith
      have I1 : q * (2 - u - w) ≤ Mt (dens φ) 1 t ^ (1 - a) * (1 - u) := Ad.I1
      have a1 := I1.trans (mul_le_mul_of_nonneg_right M4n g0.le)
      set g := 1 - u with hg
      set l := 1 - w with hl
      have gl : g ≤ l := by linarith
      have a2 : q * (g + l) ≤ 10 / 9 * g := by
        have e : g + l = 2 - u - w := by rw [hg, hl]; ring
        rw [e]; exact a1
      have ek : u - w = l - g := by rw [hg, hl]; ring
      have l1 : l ≤ 1 := by linarith
      rw [ek]
      -- `g >= l q / (10/9 - q)`
      have d : 0 < 10 / 9 - q := by linarith
      have a3 : (l - g) * (10 / 9 - q) ≤ l * (10 / 9 - 2 * q) := by linarith
      have a4 : l * (10 / 9 - 2 * q) ≤ 10 / 9 - 2 * q := by
        have := mul_le_mul_of_nonneg_right l1 (show 0 ≤ 10 / 9 - 2 * q by linarith)
        linarith
      have a5 : 10 / 9 - 2 * q ≤ (1 - 0.9 * q) * (10 / 9 - q) := by
        have := sq_nonneg q
        linarith
      exact le_of_mul_le_mul_right (a3.trans (a4.trans a5)) d
    have a1 := mul_le_mul Au k9 k0 (by positivity)
    have a2 : Qp a b (dens φ) t * (1 - 0.9 * Qp a b (dens φ) t) ≤ 0.27 := by
      have := mul_nonneg (show 0 ≤ 0.444 - Qp a b (dens φ) t by linarith)
        (show 0 ≤ 1 - 0.9 * (Qp a b (dens φ) t + 0.444) by linarith)
      linarith
    have a3 := mul_le_mul_of_nonneg_left a2 (show 0 ≤ 2.01 * n by linarith)
    have : n / 1.23 = n * (100 / 123) := by ring
    linarith
  have cut : ∀ (t₀ h₁ : ℝ), 0 ≤ h₁ →
      (∀ t, t < t₀ → (1 - a ^ 2) * Qp a b (dens φ) t / Gamma (2 - a) * (sl a (dens φ) t - sl b (dens φ) t) <
          (a - b) * ((1 - b ^ 2) * Pp a b (dens φ) t / Gamma (2 - b))) →
      (∀ t, t₀ ≤ t →
        h₁ ^ 2 * ((1 - a ^ 2) * Qp a b (dens φ) t / Gamma (2 - a)) ^ 2 <
          2 * (1 - Qp a b (dens φ) t * Kj a (sl a (dens φ) t - sl b (dens φ) t) - Pp a b (dens φ) t * Kj b (-(a - b))) *
            ((a - b) * ((1 - b ^ 2) * Pp a b (dens φ) t / Gamma (2 - b)) +
              (h₁ - 1) * (sl a (dens φ) t - sl b (dens φ) t) * ((1 - a ^ 2) * Qp a b (dens φ) t / Gamma (2 - a)))) →
      ξ =ᵐ[volume.restrict (Ioi 0)] 0 := by
    intro t₀ h₁ h10 hbef haft
    refine second_moment hb hab hs (by linarith) p (h := fun t => if t < t₀ then 0 else h₁) (v := fun _ => 0)
      (t₀ := t₀) (h₁ := h₁) False h10 rfl measurable_const (fun _ => by norm_num) ⟨0, fun _ _ => rfl⟩
      (Eventually.of_forall fun t => ?_) (Eventually.of_forall fun t => ?_) (fun _ _ f => f.elim) ξ env lin z
    · simp only [add_zero, zero_sub]
      exact D0 t
    · simp only [add_zero, zero_sub, sub_zero, false_and, if_false, mul_zero, zero_mul, zero_pow two_ne_zero, zero_div]
      by_cases c : t < t₀
      · rw [if_pos c]
        have := hbef t c
        rw [zero_pow two_ne_zero, zero_mul, zero_div]
        linarith
      · rw [if_neg c, div_lt_iff₀ (D0 t)]
        have := haft t (not_lt.1 c)
        linarith
  by_cases sw : ∃ r, T0 ≤ r ∧ Pp a b (dens φ) r ≤ n / 1.23
  · obtain ⟨r, Tr, hr⟩ := sw
    have cN : Continuous fun t => -Pp a b (dens φ) t := cP.neg
    obtain ⟨τ, hτ, eτ, le⟩ := ps_first cN (M := -(n / 1.23)) Tr
      (by show -Pp a b (dens φ) T0 ≤ -(n / 1.23); linarith) (by show -(n / 1.23) ≤ -Pp a b (dens φ) r; linarith)
    have eP : Pp a b (dens φ) τ = n / 1.23 := neg_inj.1 eτ
    have Tτ : T0 < τ := lt_of_le_of_ne hτ.1 fun e => by rw [← e] at eP; linarith
    have gb : 1 - sl a (dens φ) τ ≤ b := by
      by_contra c
      push Not at c
      have d := (PQ_deriv hb hab hs p τ).1
      have dp : 0 < Pp a b (dens φ) τ * (1 - sl a (dens φ) τ - b) :=
        mul_pos (by rw [eP]; exact p0) (sub_pos.2 c)
      have sl' := hasDerivAt_iff_tendsto_slope_left_right.1 d
      have ev : ∀ᶠ x in 𝓝[<] τ, 0 < slope (Pp a b (dens φ)) τ x := sl'.1.eventually (lt_mem_nhds dp)
      obtain ⟨x, hx, hx'⟩ := (ev.and (Ioo_mem_nhdsLT Tτ)).exists
      have := le x ⟨hx'.1.le, hx'.2.le⟩
      rw [slope_def_field] at hx
      have : Pp a b (dens φ) x - Pp a b (dens φ) τ < 0 := by
        have h' : x - τ < 0 := sub_neg.2 hx'.2
        rcases lt_or_ge (Pp a b (dens φ) x - Pp a b (dens φ) τ) 0 with k | k
        · exact k
        · have := div_nonpos_of_nonneg_of_nonpos k h'.le
          linarith
      linarith
    refine cut τ 1.24 (by norm_num) (fun t tt => test t ?_) (fun t tt => ?_)
    · rcases le_or_gt t T0 with c | c
      · exact Or.inl c
      refine Or.inr ?_
      by_contra d
      push Not at d
      have := le t ⟨c.le, tt.le⟩
      linarith
    obtain ⟨A0, Au, dB⟩ := AB t
    have Ad := adm hb hab hs p t
    have q0 := Ad.Q0
    have P0 := Ad.P0
    have k0 : 0 ≤ sl a (dens φ) t - sl b (dens φ) t := sub_nonneg.2 Ad.wu
    rcases le_or_gt (n / 1.23) (Pp a b (dens φ) t) with c | c
    · have q43 := s07_q43 hb hab hs h h' p τ t tt eP gb
      set q := Qp a b (dens φ) t with hq
      set P := Pp a b (dens φ) t with hP
      set e := 3.57 * (n * q) ^ 2 / P with he
      have e0 : 0 ≤ e := div_nonneg (by positivity) P0.le
      have np : n ≤ 1.23 * P := by rw [div_le_iff₀ (by norm_num)] at c; linarith
      have e1 : e ≤ 3.57 * q ^ 2 * (1.5129 * P) := by
        rw [he, div_le_iff₀ P0]
        have := pow_le_pow_left₀ n'.le np 2
        have := mul_le_mul_of_nonneg_right this (show 0 ≤ 3.57 * q ^ 2 by positivity)
        linarith
      have e2 : e ≤ 3.57 * q ^ 2 * (0.0049 / P) := by
        rw [he, ← mul_div_assoc]
        refine div_le_div_of_nonneg_right ?_ P0.le
        have := pow_le_pow_left₀ n'.le n1 2
        have := mul_le_mul_of_nonneg_right this (show 0 ≤ 3.57 * q ^ 2 by positivity)
        linarith
      have T := s07_turn hb hab hs h h' p t e e0 (Or.inr ⟨q43, e1, e2⟩)
      rw [← hq, ← hP] at T
      set A := (1 - a ^ 2) * q / Gamma (2 - a) with hA
      set dBv := (a - b) * ((1 - b ^ 2) * P / Gamma (2 - b)) with hdB
      set D := 1 - q * Kj a (sl a (dens φ) t - sl b (dens φ) t) - P * Kj b (-(a - b)) with hD
      have eD : e < D := by rw [hD]; linarith
      clear_value e q P A dBv D
      have nq : 0 < n * q := mul_pos n' q0
      have a1 : A ^ 2 ≤ (2.01 * n * q) ^ 2 := pow_le_pow_left₀ A0.le Au 2
      have a2 : 3.57 * (n * q) ^ 2 = e * P := by rw [he, div_mul_cancel₀ _ P0.ne']
      have a3 : e * P < D * P := mul_lt_mul_of_pos_right eD P0
      have a4 : 0.87204 * P * D ≤ dBv * D := mul_le_mul_of_nonneg_right dB (e0.trans eD.le)
      have kA : 0 ≤ 0.24 * (sl a (dens φ) t - sl b (dens φ) t) * A :=
        mul_nonneg (mul_nonneg (by norm_num) k0) A0.le
      have a5 : 0 ≤ D * (0.24 * (sl a (dens φ) t - sl b (dens φ) t) * A) := mul_nonneg (e0.trans eD.le) kA
      have := pow_pos nq 2
      have e124 : (1.24:ℝ) - 1 = 0.24 := by norm_num
      rw [e124]
      linarith
    · obtain ⟨t2, _, V⟩ := ps_visit hb hab hs p tt (L := n / 1.23) (le_of_eq eP.symm) c
      have S := s07_small hb hab hs h h' p t2 t V
      simp only at S
      obtain ⟨S1, S2⟩ := S
      rw [div_lt_iff₀ S1] at S2
      linarith
  · refine cut (if T0 < 0 then 0 else T0 + 1) 0 le_rfl (fun t _ => test t ?_) (fun t tt => ?_)
    · rcases le_or_gt t T0 with c | c
      · exact Or.inl c
      exact Or.inr (le_of_lt (not_le.1 fun d => sw ⟨t, c.le, d⟩))
    have c : T0 < t := by
      split_ifs at tt with d
      · linarith
      · linarith
    have Pt : n / 1.23 < Pp a b (dens φ) t := not_le.1 fun d => sw ⟨t, c.le, d⟩
    have T := test t (Or.inr Pt.le)
    obtain ⟨A0, _, _⟩ := AB t
    rw [zero_pow two_ne_zero, zero_mul]
    refine mul_pos (mul_pos two_pos (D0 t)) ?_
    linarith

end
end Smol1
