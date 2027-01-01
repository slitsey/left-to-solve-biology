import Pos.S06m
import Pos.S06j
/-! S06: `InjAt a b` for `.94 ≤ a ≤ .95`, by the second-moment lemma. -/
open MeasureTheory Set Filter Topology Real Bio.smoluchowski_self_similar_uniqueness
namespace Smol1
noncomputable section

/-- the initial interval, through `s = .07` -/
lemma s06_init {a b τ t : ℝ} {φ : ℝ → ℝ} (hb : 0 < b) (hab : b < a) (hs : a + b < 1) (p : Pr a b φ)
    (ha : 0.94 ≤ a)
    (h1 : 1 - exp (-(exp (t - τ) * 6 ^ (1 / (1 - b))))
        ≤ Pp a b (dens φ) t * exp (b * (t - τ)) * 6 ^ (1 / (1 - b)))
    (h2 : sl a (dens φ) t - sl b (dens φ) t
        ≤ 2 * (1 - sl b (dens φ) t) * (6 ^ (b / (1 - b)) * exp (b * (t - τ)) * Pp a b (dens φ) t))
    (ts : t ≤ τ + log 0.07) :
    sl a (dens φ) t - sl b (dens φ) t ≤ 2 * Pp a b (dens φ) t ∧ (t = τ + log 0.07 → 0.048 ≤ Pp a b (dens φ) t) := by
  have H := adm hb hab hs p t
  have b1 : b ≤ 0.06 := by linarith
  have m0 : 0 < 1 - b := by linarith
  set x := t - τ with hx
  have x7 : x ≤ log 0.07 := by linarith
  have e7 : exp x ≤ 0.07 := by
    have := exp_le_exp.2 x7
    rwa [exp_log (by norm_num)] at this
  have x0 : x ≤ 0 := x7.trans (log_nonpos (by norm_num) (by norm_num))
  set M : ℝ := 6 ^ (1 / (1 - b)) with hM
  have M0 : 0 < M := rpow_pos_of_pos (by norm_num) _
  have M7 : M ≤ 7 := by
    have h1 : M ≤ (6:ℝ) ^ ((50:ℝ)/47) := by
      refine rpow_le_rpow_of_exponent_le (by norm_num) ?_
      rw [div_le_div_iff₀ m0 (by norm_num)]; linarith
    have ea : (6:ℝ) ^ ((50:ℝ)/47) = ((6:ℝ) ^ (50:ℕ)) ^ ((1:ℝ)/47) := by
      rw [← rpow_natCast, ← rpow_mul (by norm_num)]; norm_num
    have eb : (7:ℝ) = ((7:ℝ) ^ (47:ℕ)) ^ ((1:ℝ)/47) := by
      rw [← rpow_natCast, ← rpow_mul (by norm_num)]; norm_num
    refine h1.trans ?_
    rw [ea, eb]
    exact rpow_le_rpow (by positivity) (by norm_num) (by norm_num)
  have eM : exp x * M ≤ 0.49 := by
    have := mul_le_mul e7 M7 M0.le (by norm_num)
    linarith
  set P := Pp a b (dens φ) t with hP
  set w := sl b (dens φ) t with hw
  have P0 : 0 < P := H.P0
  have w0 : 0 < w := H.w0
  have w1 : w < 1 := lt_of_le_of_lt H.wu H.u1
  constructor
  · refine h2.trans ?_
    have e : (6:ℝ) ^ (b / (1 - b)) * exp (b * x) = (exp x * M) ^ b := by
      rw [mul_rpow (exp_pos _).le M0.le, hM, ← rpow_mul (by norm_num), ← exp_mul, mul_comm (x) b,
        mul_comm]
      congr 2; ring
    have h3 : (exp x * M) ^ b ≤ 1 :=
      rpow_le_one (mul_nonneg (exp_pos _).le M0.le) (by linarith) hb.le
    rw [e]
    have h4 : (exp x * M) ^ b * P ≤ P := mul_le_of_le_one_left P0.le h3
    have h5 := mul_le_mul_of_nonneg_left h4 (show 0 ≤ 2 * (1 - w) by linarith)
    have h6 := mul_nonneg w0.le P0.le
    linarith
  · intro te
    have ex : exp x = 0.07 := by
      have : x = log 0.07 := by rw [hx, te]; ring
      rw [this, exp_log (by norm_num)]
    set y := exp x * M with hy
    have y0 : 0 < y := mul_pos (exp_pos _) M0
    have ey : exp (-y) ≤ 1 - y + y ^ 2 / 2 := by
      have h := Real.quadratic_le_exp_of_nonneg y0.le
      have p1 : 0 ≤ 1 - y + y ^ 2 / 2 := by nlinarith only [sq_nonneg (y - 1)]
      have h3 : 1 ≤ (1 - y + y ^ 2 / 2) * (1 + y + y ^ 2 / 2) := by
        have e : (1 - y + y ^ 2 / 2) * (1 + y + y ^ 2 / 2) = 1 + (y ^ 2) ^ 2 / 4 := by ring
        have := sq_nonneg (y ^ 2)
        linarith
      have h4 := mul_le_mul_of_nonneg_right (h3.trans (mul_le_mul_of_nonneg_left h p1)) (exp_pos (-y)).le
      rw [one_mul, mul_assoc, ← exp_add, add_neg_cancel, exp_zero, mul_one] at h4
      exact h4
    have eb : exp (b * x) ≤ 1 := exp_le_one_iff.2 (mul_nonpos_of_nonneg_of_nonpos hb.le x0)
    have h3 : P * exp (b * x) * M ≤ P * M :=
      mul_le_mul_of_nonneg_right (mul_le_of_le_one_right P0.le eb) M0.le
    have h4 : 0.755 * y ≤ y - y ^ 2 / 2 := by
      have := mul_le_mul_of_nonneg_left eM y0.le
      linarith
    have h5 : 0.755 * 0.07 * M ≤ P * M := by
      have : 0.755 * 0.07 * M = 0.755 * y := by rw [hy, ex]; ring
      linarith
    have := le_of_mul_le_mul_right h5 M0
    linarith

set_option maxHeartbeats 400000 in
/-- the test with `h = 0`, on the initial interval and while `P ≥ p_*` -/
lemma s06_pre {a b s : ℝ} {φ : ℝ → ℝ} (hb : 0 < b) (hab : b < a) (hs : a + b < 1) (p : Pr a b φ)
    (h : 0.94 ≤ a) (h' : a ≤ 0.95)
    (init : ∀ r, r ≤ s → sl a (dens φ) r - sl b (dens φ) r ≤ 2 * Pp a b (dens φ) r)
    (t : ℝ) (hP : s ≤ t → 0.80 * (1 - a) ≤ Pp a b (dens φ) t) :
    Qp a b (dens φ) t * Kj a (sl a (dens φ) t - sl b (dens φ) t) + Pp a b (dens φ) t * Kj b (-(a - b)) < 1 ∧
      (sl a (dens φ) t - sl b (dens φ) t) * ((1 - a ^ 2) * Qp a b (dens φ) t / Gamma (2 - a))
        < (a - b) * ((1 - b ^ 2) * Pp a b (dens φ) t / Gamma (2 - b)) := by
  have n0 : 0.05 ≤ 1 - a := by linarith
  have n1 : 1 - a ≤ 0.06 := by linarith
  have nn : 0 < 1 - a := by linarith
  have b1 : b ≤ 0.06 := by linarith
  have H := adm hb hab hs p t
  have peak := s06_peak hb hab hs p h h' t
  have q4 : Qp a b (dens φ) t ≤ 0.4485 := by
    have := (s06_Kc hb hab hs p h h' t).1
    linarith
  constructor
  · rcases le_or_gt (Qp a b (dens φ) t) 0.35 with q35 | q35
    · have := s06_Th35 hb hab hs p h h' q35
      linarith
    · have c := s06_ceil (Z := 0.4485) hb hab hs p h h' q35.le q4 (by norm_num) le_rfl (fun _ => by
        have := (s06_Kc hb hab hs p h h' (t - log (sl b (dens φ) t / (1 - a)))).1
        linarith)
      have e : s06_Phi 1.043 0.4485 ≤ 0.982 := by unfold s06_Phi; norm_num
      linarith
  · have x := s06_x (t := t) hb hab hs p h h'
    dsimp only at x
    set q := Qp a b (dens φ) t with hq
    set P := Pp a b (dens φ) t with hPP
    set u := sl a (dens φ) t with hu
    set w := sl b (dens φ) t with hw
    have q0 : 0 < q := H.Q0
    have P0 : 0 < P := H.P0
    have w0 : 0 < w := H.w0
    have wu : w ≤ u := H.wu
    have u1 : u < 1 := H.u1
    obtain ⟨A0, ρA, BP⟩ := s06_AB h h' hb b1 q0 P0.le
    set A := (1 - a ^ 2) * q / Gamma (2 - a) with hA
    set B := (1 - b ^ 2) * P / Gamma (2 - b) with hB
    have Aq : A ≤ 0.12025 * q := by
      have ρ1 : 1 ≤ 0.06 / (1 - a) := by rw [le_div_iff₀ nn]; linarith
      exact (le_mul_of_one_le_left A0.le ρ1).trans ρA
    have dB : 0.88 * P ≤ (a - b) * B := mul_le_mul (by linarith) BP P0.le (by linarith)
    have k0 : 0 ≤ u - w := by linarith
    rcases le_total t s with ts | ts
    · have k2 : u - w ≤ 2 * P := init t ts
      have A1 : A ≤ 0.054 := by linarith
      have := mul_le_mul k2 A1 A0.le (by linarith)
      linarith
    · have Pg := hP ts
      have co : 0 ≤ 1 - 2 * (1 + (1 - a)) * q / 1.043 := by
        refine sub_nonneg.2 ?_
        have h1 : 2 * (1 + (1 - a)) * q ≤ 2 * 1.06 * 0.4485 :=
          mul_le_mul (by linarith) q4 q0.le (by norm_num)
        rw [div_le_one (by norm_num)]; linarith
      have m := mul_nonneg co w0.le
      set y := q / 1.043 with hy
      have ey : 2 * q / 1.043 = 2 * y := by rw [hy]; ring
      have x1 : (u - w) / (2 - (u - w)) ≤ 1 - 2 * y := by
        rw [← ey]; exact x.trans (sub_le_self _ m)
      have y0 : 0 ≤ y := div_nonneg q0.le (by norm_num)
      have y1 : y ≤ 0.431 := by rw [hy, div_le_iff₀ (by norm_num)]; linarith
      have ky : u - w ≤ 1 - y := by
        rw [div_le_iff₀ (by linarith)] at x1
        have h1 : (u - w) * (1 - y) ≤ (1 - y) * (1 - y) := by nlinarith only [x1, sq_nonneg y]
        exact le_of_mul_le_mul_right h1 (by linarith)
      have Ay : A ≤ 0.12025 * 1.043 * y := by
        have : 0.12025 * q = 0.12025 * 1.043 * y := by rw [hy]; ring
        linarith
      have h1 := mul_le_mul ky Ay A0.le (by linarith)
      have h2 : (1 - y) * y ≤ 1 / 4 := by nlinarith only [sq_nonneg (y - 1 / 2)]
      linarith

set_option maxHeartbeats 400000 in
/-- the test with `h = 4/3` after contact, on `P ≥ p_*` -/
lemma s06_after {a b t₀ t : ℝ} {φ : ℝ → ℝ} (hb : 0 < b) (hab : b < a) (hs : a + b < 1) (p : Pr a b φ)
    (h : 0.94 ≤ a) (h' : a ≤ 0.95) (P0 : Pp a b (dens φ) t₀ = 0.80 * (1 - a)) (g0 : 1 - sl a (dens φ) t₀ ≤ b)
    (tt : t₀ ≤ t) (high : 0.80 * (1 - a) ≤ Pp a b (dens φ) t) :
    Qp a b (dens φ) t * Kj a (sl a (dens φ) t - sl b (dens φ) t) + Pp a b (dens φ) t * Kj b (-(a - b)) < 1 ∧
    (4/3 : ℝ) ^ 2 * ((1 - a ^ 2) * Qp a b (dens φ) t / Gamma (2 - a)) ^ 2
        / (1 - Qp a b (dens φ) t * Kj a (sl a (dens φ) t - sl b (dens φ) t) - Pp a b (dens φ) t * Kj b (-(a - b)))
      < 2 * ((a - b) * ((1 - b ^ 2) * Pp a b (dens φ) t / Gamma (2 - b))
        + ((4/3 : ℝ) - 1) * (sl a (dens φ) t - sl b (dens φ) t)
          * ((1 - a ^ 2) * Qp a b (dens φ) t / Gamma (2 - a))) := by
  have nn : 0 < 1 - a := by linarith
  have b1 : b ≤ 0.06 := by linarith
  have H := adm hb hab hs p t
  have hh := s06_high hb hab hs p h h' P0 g0 tt high
  set q := Qp a b (dens φ) t with hq
  set P := Pp a b (dens φ) t with hPP
  set u := sl a (dens φ) t with hu
  set w := sl b (dens φ) t with hw
  have q0 : 0 < q := H.Q0
  have P00 : 0 < P := H.P0
  have wu : w ≤ u := H.wu
  obtain ⟨A0, ρA, BP⟩ := s06_AB h h' hb b1 q0 P00.le
  set A := (1 - a ^ 2) * q / Gamma (2 - a) with hA
  set B := (1 - b ^ 2) * P / Gamma (2 - b) with hB
  set Θ := q * Kj a (u - w) + P * Kj b (-(a - b)) with hΘ
  set ρ : ℝ := 0.06 / (1 - a) with hρ
  have ρ0 : 0 < ρ := div_pos (by norm_num) nn
  have R0 : 0 < ρ ^ 2 * P := mul_pos (pow_pos ρ0 2) P00
  have T0 : 0 ≤ 0.0147 * q ^ 2 / (ρ ^ 2 * P) := div_nonneg (mul_nonneg (by norm_num) (sq_nonneg _)) R0.le
  have T1 : Θ < 1 := by linarith
  refine ⟨T1, ?_⟩
  have e : 1 - q * Kj a (u - w) - P * Kj b (-(a - b)) = 1 - Θ := by rw [hΘ]; ring
  rw [e, div_lt_iff₀ (by linarith)]
  have dB : 0.88 * P ≤ (a - b) * B := mul_le_mul (by linarith) BP P00.le (by linarith)
  have h1 : (ρ * A) ^ 2 ≤ (0.12025 * q) ^ 2 := pow_le_pow_left₀ (mul_nonneg ρ0.le A0.le) ρA 2
  have h2 : 0.0147 * q ^ 2 < (1 - Θ) * (ρ ^ 2 * P) := by
    have : 0.0147 * q ^ 2 / (ρ ^ 2 * P) < 1 - Θ := by linarith
    exact (div_lt_iff₀ R0).1 this
  have h3 : (4/3) ^ 2 * A ^ 2 < 2 * ((a - b) * B) * (1 - Θ) := by
    have h4 : ρ ^ 2 * ((4/3) ^ 2 * A ^ 2) < ρ ^ 2 * (1.76 * P * (1 - Θ)) := by
      have q2 : 0 < q ^ 2 := pow_pos q0 2
      linarith
    have h5 := lt_of_mul_lt_mul_left h4 (sq_nonneg ρ)
    have h6 := mul_le_mul_of_nonneg_right dB (show 0 ≤ 2 * (1 - Θ) by linarith)
    linarith
  have h7 : 0 ≤ (u - w) * A := mul_nonneg (by linarith) A0.le
  have h8 := mul_nonneg h7 (show 0 ≤ 1 - Θ by linarith)
  linarith

set_option maxHeartbeats 400000 in
/-- region S06: `.94 ≤ a ≤ .95` -/
theorem S06 {a b : ℝ} (hb : 0 < b) (hab : b < a) (hs : a + b < 1) (h : 0.94 ≤ a) (h' : a ≤ 0.95) :
    InjAt a b := by
  intro φ ξ p env lin z
  have n0 : 0.05 ≤ 1 - a := by linarith
  have n1 : 1 - a ≤ 0.06 := by linarith
  have nn : 0 < 1 - a := by linarith
  have b1 : b ≤ 0.06 := by linarith
  obtain ⟨τ, st⟩ := s06_start hb hab hs p
  set s : ℝ := τ + log 0.07 with hsdef
  have init := fun t (ts : t ≤ s) => s06_init hb hab hs p h (st t).1 (st t).2 ts
  set C : Set ℝ := {t | s ≤ t ∧ Pp a b (dens φ) t = 0.80 * (1 - a) ∧ 1 - sl a (dens φ) t ≤ b} with hC
  -- before any contact
  have noC : ∀ t, s ≤ t → Pp a b (dens φ) t < 0.80 * (1 - a) → ∃ t₁ ∈ C, t₁ ≤ t := by
    intro t st' lt
    have Ps : 0.80 * (1 - a) ≤ Pp a b (dens φ) s := by
      have := (init s le_rfl).2 rfl
      linarith
    obtain ⟨t₁, h1, V⟩ := ps_visit hb hab hs p st' Ps lt
    exact ⟨t₁, ⟨h1, V.2.1, V.2.2.1⟩, V.1⟩
  have pre : ∀ t, (s ≤ t → 0.80 * (1 - a) ≤ Pp a b (dens φ) t) →
      Qp a b (dens φ) t * Kj a (sl a (dens φ) t - sl b (dens φ) t) + Pp a b (dens φ) t * Kj b (-(a - b)) < 1 ∧
      (sl a (dens φ) t - sl b (dens φ) t) * ((1 - a ^ 2) * Qp a b (dens φ) t / Gamma (2 - a))
        < (a - b) * ((1 - b ^ 2) * Pp a b (dens φ) t / Gamma (2 - b)) := by
    exact fun t hP => s06_pre hb hab hs p h h' (s := s) (fun r hr => (init r hr).1) t hP
  -- the switch
  have main : ∃ t₀ h₁ : ℝ, 0 ≤ h₁ ∧ ∀ t,
      Qp a b (dens φ) t * Kj a (sl a (dens φ) t - sl b (dens φ) t) + Pp a b (dens φ) t * Kj b (-(a - b)) < 1 ∧
      (if t < t₀ then 0 else h₁) ^ 2 * ((1 - a ^ 2) * Qp a b (dens φ) t / Gamma (2 - a)) ^ 2
          / (1 - Qp a b (dens φ) t * Kj a (sl a (dens φ) t - sl b (dens φ) t) - Pp a b (dens φ) t * Kj b (-(a - b)))
        < 2 * ((a - b) * ((1 - b ^ 2) * Pp a b (dens φ) t / Gamma (2 - b))
          + ((if t < t₀ then 0 else h₁) - 1) * (sl a (dens φ) t - sl b (dens φ) t)
            * ((1 - a ^ 2) * Qp a b (dens φ) t / Gamma (2 - a))) := by
    have zero : ∀ t, (s ≤ t → 0.80 * (1 - a) ≤ Pp a b (dens φ) t) →
        Qp a b (dens φ) t * Kj a (sl a (dens φ) t - sl b (dens φ) t) + Pp a b (dens φ) t * Kj b (-(a - b)) < 1 ∧
        (0:ℝ) ^ 2 * ((1 - a ^ 2) * Qp a b (dens φ) t / Gamma (2 - a)) ^ 2
            / (1 - Qp a b (dens φ) t * Kj a (sl a (dens φ) t - sl b (dens φ) t) - Pp a b (dens φ) t * Kj b (-(a - b)))
          < 2 * ((a - b) * ((1 - b ^ 2) * Pp a b (dens φ) t / Gamma (2 - b))
            + ((0:ℝ) - 1) * (sl a (dens φ) t - sl b (dens φ) t)
              * ((1 - a ^ 2) * Qp a b (dens φ) t / Gamma (2 - a))) := by
      intro t hP
      obtain ⟨T, k⟩ := pre t hP
      refine ⟨T, ?_⟩
      rw [zero_pow two_ne_zero, zero_mul, zero_div]
      linarith
    rcases C.eq_empty_or_nonempty with e | ne
    · refine ⟨0, 0, le_rfl, fun t => ?_⟩
      rw [ite_self]
      refine zero t (fun st' => ?_)
      by_contra c
      obtain ⟨t₁, m, _⟩ := noC t st' (not_le.1 c)
      rw [e] at m
      exact m
    have dP : ∀ r, HasDerivAt (Pp a b (dens φ)) (Pp a b (dens φ) r * (1 - sl a (dens φ) r - b)) r :=
      fun r => (PQ_deriv hb hab hs p r).1
    have cP : Continuous (Pp a b (dens φ)) := continuous_iff_continuousAt.2 fun r => (dP r).continuousAt
    have cu : Continuous (sl a (dens φ)) := by
      refine continuous_iff_continuousAt.2 fun r => ?_
      exact (ps_du hb hab hs p r).1.continuousAt
    have cl : IsClosed C :=
      (isClosed_le continuous_const continuous_id).inter
        ((isClosed_eq cP continuous_const).inter (isClosed_le (continuous_const.sub cu) continuous_const))
    have bd : BddBelow C := ⟨s, fun x hx => hx.1⟩
    have mem := cl.csInf_mem ne bd
    set t₀ := sInf C with ht₀
    obtain ⟨_, P0, g0⟩ := mem
    refine ⟨t₀, 4/3, by norm_num, fun t => ?_⟩
    by_cases lt : t < t₀
    · rw [if_pos lt]
      refine zero t (fun st' => ?_)
      by_contra c
      obtain ⟨t₁, m, le⟩ := noC t st' (not_le.1 c)
      exact absurd (lt_of_le_of_lt ((csInf_le bd m).trans le) lt) (lt_irrefl _)
    rw [if_neg lt]
    have tt : t₀ ≤ t := not_lt.1 lt
    rcases lt_or_ge (Pp a b (dens φ) t) (0.80 * (1 - a)) with low | high
    · obtain ⟨t₁, _, V⟩ := ps_visit hb hab hs p tt (le_of_eq P0.symm) low
      have h := s06_low hb hab hs p h h' V
      refine ⟨h.2.1, ?_⟩
      rw [sub_sub]
      exact h.2.2
    exact s06_after hb hab hs p h h' P0 g0 tt high
  obtain ⟨t₀, h₁, h10, main⟩ := main
  refine second_moment hb hab hs (by linarith) p (h := fun t => if t < t₀ then 0 else h₁) (v := fun _ => 0)
    False h10 rfl measurable_const (fun _ => by norm_num) ⟨0, fun _ _ => rfl⟩ (Eventually.of_forall fun t => ?_)
    (Eventually.of_forall fun t => ?_) (fun t _ c => c.elim) ξ env lin z
  · simp only [add_zero, zero_sub]
    have := (main t).1
    linarith
  · intro A B u k E D
    have hm := (main t).2
    simp only [add_zero, zero_sub, zero_mul, zero_pow two_ne_zero, zero_div, sub_zero, false_and, if_false, D, k, u, A, B]
    exact hm
end
end Smol1
