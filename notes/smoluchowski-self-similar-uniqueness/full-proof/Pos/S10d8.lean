import Pos.S06b
import Pos.S10a
import Pos.Pass13
import Pos.S10d1
/-! S10, EXCURSION-TURN §4 heights: COMMON-TURN (3) (PAPER.md 4996-5040, 7011-7022, 7052-7060). -/
open MeasureTheory Set Filter Topology Real Bio.smoluchowski_self_similar_uniqueness
namespace Smol1
noncomputable section

/-- COMMON-TURN (3): the height bound from the last crossing `W₀(P) = n` -/
lemma s10t_ceil3 {a b K t₁ t : ℝ} {φ : ℝ → ℝ} (hb : 0 < b) (hab : b < a) (hs : a + b < 1) (p : Pr a b φ)
    (n0 : 0 < 1 - a) (n1 : 1 - a < 1) (ht : t₁ ≤ t) (low : ps_Wf b (Pp a b (dens φ) t₁) ≤ 1 - a)
    (high : 1 - a < ps_Wf b (Pp a b (dens φ) t)) (hK : ∀ x ∈ Icc t₁ t, Qp a b (dens φ) x ≤ K) :
    Qp a b (dens φ) t ≤ K * exp (- s06_Psi (1-a) (ps_Wf b (Pp a b (dens φ) t))) := by
  set P := Pp a b (dens φ) with hPd
  set q := Qp a b (dens φ) with hqd
  set n := 1 - a with hn
  have b1 : b < 1 := by linarith
  have A := fun x => adm hb hab hs p x
  have P0 : ∀ x, 0 < P x := fun x => (A x).P0
  have q0 : ∀ x, 0 < q x := fun x => (A x).Q0
  have W0 : ∀ x, 0 < ps_Wf b (P x) := fun x => ps_Wf_pos (P0 x)
  have Ww : ∀ x, ps_Wf b (P x) ≤ sl b (dens φ) x := fun x => (A x).Pw
  have W1 : ∀ x, ps_Wf b (P x) < 1 := fun x => lt_of_le_of_lt (Ww x) (lt_of_le_of_lt (A x).wu (A x).u1)
  have Wd : ∀ x, HasDerivAt (fun x => ps_Wf b (P x)) (ps_Wf b (P x) * ((1 - sl a (dens φ) x - b) / (1 - b))) x := by
    intro x
    have h := (ps_Wf_deriv b1 (P0 x)).comp x (PQ_deriv hb hab hs p x).1
    refine h.congr_deriv ?_
    rw [← hPd]
    have := (P0 x).ne'
    have : 1 - b ≠ 0 := by linarith
    field_simp
  have cW : Continuous fun x => ps_Wf b (P x) := continuous_iff_continuousAt.2 fun x => (Wd x).continuousAt
  obtain ⟨t0, h01, e0, ab⟩ := ps_last cW (t := t) (c := n) high.le ⟨t₁, ht, low⟩
  obtain ⟨x0, x1, xt, xW, xab⟩ : ∃ x0, t₁ ≤ x0 ∧ x0 ≤ t ∧ ps_Wf b (P x0) = n ∧ ∀ r ∈ Icc x0 t, n ≤ ps_Wf b (P r) := by
    rcases le_or_gt t₁ t0 with h | h
    · exact ⟨t0, h, h01, e0, ab⟩
    · refine ⟨t₁, le_rfl, ht, le_antisymm low (ab t₁ ⟨h.le, ht⟩), fun r hr => ab r ⟨h.le.trans hr.1, hr.2⟩⟩
  set F := fun x => log (q x) + s06_Psi n (ps_Wf b (P x)) with hF
  have Fd : ∀ x, HasDerivAt F ((n - sl b (dens φ) x) + (ps_Wf b (P x) - n) / (ps_Wf b (P x) * (1 - ps_Wf b (P x)))
      * (ps_Wf b (P x) * ((1 - sl a (dens φ) x - b) / (1 - b)))) x := by
    intro x
    have h1 := (ps_dlogq hb hab hs p x).add ((hasDerivAt_id x).const_mul n)
    have e : (fun y => log (q y) - (1 - a) * y) + (fun y => n * id y) = fun y => log (q y) := by
      funext y; simp only [Pi.add_apply, id_eq, hn]; ring
    rw [← hqd, e] at h1
    have h2 := (s06_Psi_dW n0 n1 (W0 x) (W1 x)).comp x (Wd x)
    refine (h1.add h2).congr_deriv ?_
    ring
  have anti : AntitoneOn F (Icc x0 t) := by
    refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc _ _) (fun x _ => (Fd x).continuousAt.continuousWithinAt)
      (fun x _ => (Fd x).hasDerivWithinAt) (fun x hx => ?_)
    have h := xab x (interior_subset hx)
    have w1 := W1 x
    have w0 := W0 x
    have g : 1 - sl a (dens φ) x ≤ 1 - ps_Wf b (P x) := by linarith [(A x).wu, Ww x]
    have e : (ps_Wf b (P x) - n) / (ps_Wf b (P x) * (1 - ps_Wf b (P x))) * (ps_Wf b (P x) * ((1 - sl a (dens φ) x - b) / (1 - b)))
        = (ps_Wf b (P x) - n) * ((1 - sl a (dens φ) x - b) / ((1 - b) * (1 - ps_Wf b (P x)))) := by
      have := w0.ne'
      have : 1 - ps_Wf b (P x) ≠ 0 := by linarith
      have : 1 - b ≠ 0 := by linarith
      field_simp
    have r : (1 - sl a (dens φ) x - b) / ((1 - b) * (1 - ps_Wf b (P x))) ≤ 1 := by
      rw [div_le_one (mul_pos (by linarith) (by linarith))]
      have := mul_nonneg hb.le w0.le
      have e2 : (1 - b) * (1 - ps_Wf b (P x)) = 1 - ps_Wf b (P x) - b + b * ps_Wf b (P x) := by ring
      linarith
    have m := mul_le_mul_of_nonneg_left r (sub_nonneg.2 h)
    rw [e]
    linarith [Ww x]
  have m := anti ⟨le_rfl, xt⟩ ⟨xt, le_rfl⟩ xt
  have z : s06_Psi n n = 0 := by
    unfold s06_Psi
    rw [div_self n0.ne', div_self (by linarith : (1 - n) ≠ 0), log_one, mul_zero, mul_zero, add_zero]
  simp only [hF] at m
  rw [xW, z, add_zero] at m
  have K0 : 0 < K := lt_of_lt_of_le (q0 x0) (hK x0 ⟨x1, xt⟩)
  have l := m.trans' (le_refl _)
  have m2 : log (q t) ≤ log K - s06_Psi n (ps_Wf b (P t)) := by
    have := log_le_log (q0 x0) (hK x0 ⟨x1, xt⟩)
    linarith
  have := exp_le_exp.2 m2
  rwa [exp_log (q0 t), sub_eq_add_neg, exp_add, exp_log K0] at this

/-- `f(W₁(P)) = exp (-Ψ_.10 (P (2P)^{1/9}))` -/
def s10t_fW (P : ℝ) : ℝ := exp (- s06_Psi 0.10 (ps_Wf 0.10 P))

lemma s10t_W1 {P : ℝ} (P0 : 0.13 ≤ P) (P1 : P ≤ 0.40) : 0.10 < ps_Wf 0.10 P ∧ ps_Wf 0.10 P ≤ 0.40 := by
  have e : (0.10:ℝ)/(1-0.10) = 1/9 := by norm_num
  unfold ps_Wf
  rw [e]
  have h1 : (2*P) ^ ((1:ℝ)/9) ≤ 1 := rpow_le_one (by linarith) (by linarith) (by norm_num)
  have h2 : (0.80:ℝ) ≤ (2*P) ^ ((1:ℝ)/9) := by
    have k : (0.80:ℝ)^9 ≤ 2*P := le_trans (by norm_num) (show 0.26 ≤ 2*P by linarith)
    have m := rpow_le_rpow (by positivity) k (by norm_num : (0:ℝ) ≤ 1/9)
    rwa [show (1:ℝ)/9 = ((9:ℕ):ℝ)⁻¹ by norm_num, pow_rpow_inv_natCast (by norm_num) (by norm_num),
      show ((9:ℕ):ℝ)⁻¹ = (1:ℝ)/9 by norm_num] at m
  constructor
  · have := mul_le_mul P0 h2 (by norm_num) (show 0 ≤ P by linarith)
    linarith
  · have := mul_le_mul_of_nonneg_left h1 (show 0 ≤ P by linarith)
    linarith

lemma s10t_fW_deriv {P : ℝ} (P0 : 0.13 ≤ P) (P1 : P ≤ 0.40) :
    HasDerivAt s10t_fW (s10t_fW P * (-(10/9) * ((ps_Wf 0.10 P - 0.10) / ((1 - ps_Wf 0.10 P) * P)))) P := by
  have W := s10t_W1 P0 P1
  have pp : 0 < P := by linarith
  have h := (s06_Psi_dW (n := 0.10) (by norm_num) (by norm_num) (by linarith) (by linarith : ps_Wf 0.10 P < 1)).comp P
    (ps_Wf_deriv (b := 0.10) (by norm_num) pp)
  refine (h.neg.exp).congr_deriv ?_
  have e : exp ((-(s06_Psi 0.10 ∘ ps_Wf 0.10)) P) = s10t_fW P := rfl
  rw [e]
  congr 1
  have : ps_Wf 0.10 P ≠ 0 := by intro h; linarith
  have : 1 - ps_Wf 0.10 P ≠ 0 := by intro h; linarith
  have := pp.ne'
  rw [show (1:ℝ) - 0.10 = 9/10 by norm_num]
  field_simp

lemma s10t_fW_concave : ConcaveOn ℝ (Icc (0.13:ℝ) 0.40) s10t_fW := by
  set W := ps_Wf 0.10 with hW
  set h1 : ℝ → ℝ := fun P => -(10/9) * ((W P - 0.10) / ((1 - W P) * P)) with hh1
  set h2 : ℝ → ℝ := fun P => -(10/9) * ((W P ^ 2 - 0.10 * W P + 0.10) / ((1 - W P)^2 * P^2)) with hh2
  have d : ∀ P ∈ Icc (0.13:ℝ) 0.40, HasDerivAt s10t_fW (s10t_fW P * h1 P) P ∧
      HasDerivAt (fun P => s10t_fW P * h1 P) (s10t_fW P * (h1 P ^ 2 + h2 P)) P := by
    intro P hP
    have d1 := s10t_fW_deriv hP.1 hP.2
    refine ⟨d1, ?_⟩
    have Wb := s10t_W1 hP.1 hP.2
    rw [← hW] at Wb
    have pp : 0 < P := by linarith [hP.1]
    have dW : HasDerivAt W (W P / (P * (1 - 0.10))) P := ps_Wf_deriv (by norm_num) pp
    have w1 : 1 - W P ≠ 0 := by intro h; linarith [Wb.2]
    have den : (1 - W P) * P ≠ 0 := mul_ne_zero w1 pp.ne'
    have dh : HasDerivAt h1 (h2 P) P := by
      have h := ((dW.sub_const 0.10).div ((dW.const_sub 1).mul (hasDerivAt_id P)) den).const_mul (-(10/9))
      refine h.congr_deriv ?_
      simp only [hh2, id_eq, Pi.mul_apply]
      have := pp.ne'
      rw [show (1:ℝ) - 0.10 = 9/10 by norm_num]
      field_simp
      ring
    refine (d1.mul dh).congr_deriv ?_
    have e : -(10/9) * ((ps_Wf 0.10 P - 0.10) / ((1 - ps_Wf 0.10 P) * P)) = h1 P := rfl
    rw [e]; ring
  refine concaveOn_of_hasDerivWithinAt2_nonpos (f' := fun P => s10t_fW P * h1 P)
    (f'' := fun P => s10t_fW P * (h1 P ^ 2 + h2 P)) (convex_Icc _ _)
    (fun P hP => (d P hP).1.continuousAt.continuousWithinAt)
    (fun P hP => (d P (interior_subset hP)).1.hasDerivWithinAt)
    (fun P hP => (d P (interior_subset hP)).2.hasDerivWithinAt) (fun P hP => ?_)
  have h := interior_subset hP
  have Wb := s10t_W1 h.1 h.2
  rw [← hW] at Wb
  have pp : 0 < P := by linarith [h.1]
  have w1 : 0 < 1 - W P := by linarith [Wb.2]
  refine mul_nonpos_of_nonneg_of_nonpos (exp_pos _).le ?_
  have e : h1 P ^ 2 + h2 P = (10/9) * ((10/9) * (W P - 0.10)^2 - (W P ^ 2 - 0.10 * W P + 0.10)) / ((1 - W P)^2 * P^2) := by
    simp only [hh1, hh2]
    have := w1.ne'
    have := pp.ne'
    field_simp
    ring
  rw [e]
  refine div_nonpos_of_nonpos_of_nonneg ?_ (mul_nonneg (sq_nonneg _) (sq_nonneg _))
  have : (10/9) * (W P - 0.10)^2 - (W P ^ 2 - 0.10 * W P + 0.10) ≤ 0 := by
    nlinarith only [mul_nonneg (show 0 ≤ W P by linarith [Wb.1]) (show 0 ≤ 0.40 - W P by linarith [Wb.2]), Wb.2]
  linarith

/-- value and slope of the factor at `.20` -/
lemma s10t_fW20 : (0.974 ≤ s10t_fW 0.20 ∧ s10t_fW 0.20 ≤ 0.975313) ∧
    0.546 ≤ (10/9) * ((ps_Wf 0.10 0.20 - 0.10) / ((1 - ps_Wf 0.10 0.20) * 0.20)) ∧
    (10/9) * ((ps_Wf 0.10 0.20 - 0.10) / ((1 - ps_Wf 0.10 0.20) * 0.20)) ≤ 0.548 := by
  have eW : ps_Wf 0.10 0.20 = 0.20 * (0.40:ℝ) ^ ((1:ℝ)/9) := by
    unfold ps_Wf; norm_num
  have r : (0.9031:ℝ) ≤ (0.40:ℝ) ^ ((1:ℝ)/9) ∧ (0.40:ℝ) ^ ((1:ℝ)/9) ≤ 0.90324 := by
    have back : ∀ x : ℝ, 0 ≤ x → (x^9) ^ ((1:ℝ)/9) = x := fun x x0 => by
      rw [show (1:ℝ)/9 = ((9:ℕ):ℝ)⁻¹ by norm_num, pow_rpow_inv_natCast x0 (by norm_num)]
    constructor
    · have m := rpow_le_rpow (by positivity) (show (0.9031:ℝ)^9 ≤ 0.40 by norm_num) (by norm_num : (0:ℝ) ≤ 1/9)
      rwa [back _ (by norm_num)] at m
    · have m := rpow_le_rpow (by norm_num) (show (0.40:ℝ) ≤ 0.90324^9 by norm_num) (by norm_num : (0:ℝ) ≤ 1/9)
      rwa [back _ (by norm_num)] at m
  have Wl : 0.18062 ≤ ps_Wf 0.10 0.20 := by rw [eW]; linarith [r.1]
  have Wu : ps_Wf 0.10 0.20 ≤ 0.180648 := by rw [eW]; linarith [r.2]
  have W1 : 0 < 1 - ps_Wf 0.10 0.20 := by linarith
  refine ⟨?_, ?_, ?_⟩
  · have lo : s06_Psi 0.10 0.18062 ≤ s06_Psi 0.10 (ps_Wf 0.10 0.20) :=
      s06_Psi_mono (by norm_num) (by norm_num) (by norm_num) Wl (by linarith)
    have hi : s06_Psi 0.10 (ps_Wf 0.10 0.20) ≤ s06_Psi 0.10 0.180648 :=
      s06_Psi_mono (by norm_num) (by norm_num) (by linarith) Wu (by norm_num)
    have v1 : (0.02502:ℝ) ≤ s06_Psi 0.10 0.18062 := by
      unfold s06_Psi
      have a1 : (-0.59137:ℝ) ≤ log (0.10/0.18062) := s10t_le_log (by rw [abs_neg, abs_of_nonneg (by norm_num)]; norm_num)
        (by rw [abs_neg, abs_of_nonneg (by norm_num : (0:ℝ) ≤ 0.59137)]; norm_num)
      have a2 : (0.09383:ℝ) ≤ log ((1-0.10)/(1-0.18062)) := s10t_le_log (by rw [abs_of_nonneg (by norm_num)]; norm_num)
        (by rw [abs_of_nonneg (by norm_num : (0:ℝ) ≤ 0.09383)]; norm_num)
      linarith
    have v2 : s06_Psi 0.10 0.180648 ≤ (0.0255:ℝ) := by
      unfold s06_Psi
      have a1 : log (0.10/0.180648) ≤ (-0.5913:ℝ) := s10t_log_le (by rw [abs_neg, abs_of_nonneg (by norm_num)]; norm_num)
        (by norm_num) (by rw [abs_neg, abs_of_nonneg (by norm_num : (0:ℝ) ≤ 0.5913)]; norm_num)
      have a2 : log ((1-0.10)/(1-0.180648)) ≤ (0.0940:ℝ) := s10t_log_le (by rw [abs_of_nonneg (by norm_num)]; norm_num)
        (by norm_num) (by rw [abs_of_nonneg (by norm_num : (0:ℝ) ≤ 0.0940)]; norm_num)
      linarith
    unfold s10t_fW
    constructor
    · refine le_trans ?_ (exp_le_exp.2 (neg_le_neg (hi.trans v2)))
      have := add_one_le_exp (-0.0255:ℝ)
      linarith
    · refine (exp_le_exp.2 (neg_le_neg (v1.trans' le_rfl |>.trans lo))).trans ?_
      have h := (abs_le.1 (s10t_exp_sum (a := -0.02502) (by rw [abs_neg, abs_of_nonneg (by norm_num)]; norm_num))).2
      rw [abs_neg, abs_of_nonneg (by norm_num : (0:ℝ) ≤ 0.02502)] at h
      norm_num at h ⊢
      linarith
  · rw [mul_div_assoc', le_div_iff₀ (mul_pos W1 (by norm_num))]; linarith
  · rw [mul_div_assoc', div_le_iff₀ (mul_pos W1 (by norm_num))]; linarith

/-- the tangent at `.20` -/
lemma s10t_fW_tan {P : ℝ} (P0 : 0.13 ≤ P) (P1 : P ≤ 0.40) :
    s10t_fW P ≤ s10t_fW 0.20 * (1 - (10/9) * ((ps_Wf 0.10 0.20 - 0.10) / ((1 - ps_Wf 0.10 0.20) * 0.20)) * (P - 0.20)) := by
  have d := s10t_fW_deriv (P := 0.20) (by norm_num) (by norm_num)
  have c := s10t_fW_concave
  have mem : (0.20:ℝ) ∈ Icc (0.13:ℝ) 0.40 := by constructor <;> norm_num
  set m := s10t_fW 0.20 * (-(10/9) * ((ps_Wf 0.10 0.20 - 0.10) / ((1 - ps_Wf 0.10 0.20) * 0.20))) with hm
  have key : s10t_fW P ≤ s10t_fW 0.20 + m * (P - 0.20) := by
    rcases lt_trichotomy P 0.20 with h | h | h
    · have s := c.le_slope_of_hasDerivAt (x := P) (y := 0.20) ⟨P0, P1⟩ mem h d
      rw [slope_def_field, le_div_iff₀ (by linarith)] at s
      linarith
    · rw [h]; linarith
    · have s := c.slope_le_of_hasDerivAt (x := 0.20) (y := P) mem ⟨P0, P1⟩ h d
      rw [slope_def_field, div_le_iff₀ (by linarith)] at s
      linarith
  refine key.trans (le_of_eq ?_)
  rw [hm]; ring

/-- the two affine ceilings of §4 -/
lemma s10t_ceilQ {n b K P q : ℝ} (P0 : 0.13 ≤ P) (P1 : P ≤ 0.40) (n0 : 0.07 ≤ n) (n1 : n ≤ 0.10) (b0 : 0 < b) (bn : b < n)
    (hq : ps_Wf b P ≤ 1 - b → n < ps_Wf b P → q ≤ K * exp (- s06_Psi n (ps_Wf b P)))
    (K0 : 0 ≤ K) :
    n < ps_Wf b P ∧ q ≤ K * s10t_fW P := by
  have W1 := s10t_W1 P0 P1
  have e : (0.10:ℝ)/(1-0.10) = 1/9 := by norm_num
  have ge : ps_Wf 0.10 P ≤ ps_Wf b P := by
    unfold ps_Wf
    rw [e]
    refine mul_le_mul_of_nonneg_left (rpow_le_rpow_of_exponent_ge (by linarith) (by linarith) ?_) (by linarith)
    rw [div_le_iff₀ (by linarith)]; linarith
  have le : ps_Wf b P ≤ P := by
    unfold ps_Wf
    have := rpow_le_one (x := 2*P) (z := b/(1-b)) (by linarith) (by linarith) (div_nonneg b0.le (by linarith))
    have := mul_le_mul_of_nonneg_left this (show 0 ≤ P by linarith)
    linarith
  have gn : n < ps_Wf b P := by linarith [W1.1]
  refine ⟨gn, (hq (by linarith) gn).trans (mul_le_mul_of_nonneg_left ?_ K0)⟩
  unfold s10t_fW
  refine exp_le_exp.2 (neg_le_neg ?_)
  refine (s06_Psi_mono (by norm_num) (by norm_num) W1.1.le ge (by linarith)).trans ?_
  have d : ∀ y ∈ Icc n 0.10, HasDerivAt (fun y => s06_Psi y (ps_Wf b P))
      (log (y * (1 - ps_Wf b P) / (ps_Wf b P * (1 - y)))) y := fun y hy =>
    s06_Psi_dn (by linarith [hy.1]) (by linarith [hy.2]) (by linarith) (by linarith)
  have an : AntitoneOn (fun y => s06_Psi y (ps_Wf b P)) (Icc n 0.10) := by
    refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc _ _)
      (fun y hy => (d y hy).continuousAt.continuousWithinAt) (fun y hy => (d y (interior_subset hy)).hasDerivWithinAt)
      (fun y hy => ?_)
    have h := interior_subset hy
    have W0 : 0 < ps_Wf b P := by linarith
    have y1 : y < 1 := by linarith [h.2]
    refine log_nonpos (div_nonneg (mul_nonneg (by linarith [h.1]) (by linarith)) (mul_nonneg W0.le (by linarith))) ?_
    rw [div_le_one (mul_pos W0 (by linarith))]
    have : y ≤ ps_Wf b P := by linarith [h.2, W1.1]
    have e1 : y * (1 - ps_Wf b P) = y - y * ps_Wf b P := by ring
    have e2 : ps_Wf b P * (1 - y) = ps_Wf b P - y * ps_Wf b P := by ring
    linarith
  exact an ⟨le_rfl, n1⟩ ⟨n1, le_rfl⟩ n1

/-- `q ≤ .442 f ≤ Q_before`, `q ≤ .418 f ≤ Q_after` -/
lemma s10t_Qlin {P : ℝ} (P0 : 0.13 ≤ P) (P1 : P ≤ 0.40) :
    0.442 * s10t_fW P ≤ 0.432 - 0.23 * (P - 0.20) ∧ 0.418 * s10t_fW P ≤ 0.408 - 0.222 * (P - 0.20) := by
  have t := s10t_fW_tan P0 P1
  obtain ⟨⟨g0, g1⟩, s0, s1⟩ := s10t_fW20
  set g := s10t_fW 0.20
  set s := (10/9) * ((ps_Wf 0.10 0.20 - 0.10) / ((1 - ps_Wf 0.10 0.20) * 0.20))
  have key : ∀ x : ℝ, 0.13 ≤ x → x ≤ 0.40 → g * (1 - s * (x - 0.20)) ≤
      (if x ≤ 0.20 then 0.975313 * (1 - 0.548 * (x - 0.20)) else 0.975313 * (1 - 0.546 * (x - 0.20))) := by
    intro x x0 x1
    split_ifs with h
    · have h1 := mul_le_mul_of_nonneg_right s1 (show 0 ≤ 0.20 - x by linarith)
      have h2 : 0 ≤ 1 - s * (x - 0.20) := by
        have := mul_nonneg (show 0 ≤ s by linarith) (show 0 ≤ 0.20 - x by linarith)
        linarith
      exact mul_le_mul g1 (by linarith) h2 (by norm_num)
    · have h1 := mul_le_mul_of_nonneg_right s0 (show 0 ≤ x - 0.20 by linarith)
      have h2 : 0 ≤ 1 - s * (x - 0.20) := by
        have := mul_le_mul s1 (show x - 0.20 ≤ 0.20 by linarith) (by linarith) (by norm_num : (0:ℝ) ≤ 0.548)
        linarith
      exact mul_le_mul g1 (by linarith) h2 (by norm_num)
  have h := t.trans (key P P0 P1)
  split_ifs at h with c
  · constructor <;> linarith
  · constructor <;> linarith

end
end Smol1

