import Pos.S10d1
/-! S10, EXCURSION-TURN §2-§4 (PAPER.md 7010-7100): the signs at one point. -/
open MeasureTheory Real Set
namespace Smol1
noncomputable section

/-- the facts about one point -/
structure s10t_Tp (a b q P u w M Mb : ℝ) : Prop where
  ha : 0.90 ≤ a
  ha' : a ≤ 0.93
  b0 : 0 < b
  bn : b < 1 - a
  q0 : 0 < q
  q44 : q ≤ 0.442
  P0 : 0 < P
  P68 : P ≤ 0.668
  w0 : 0 < w
  wu : w ≤ u
  u1 : u < 1
  wP : w ≤ P * q ^ (-(1/9) : ℝ)
  wl : P - 0.021 ≤ w
  M0 : 0 < M
  M4 : M ≤ 4
  Mb0 : 0 ≤ Mb
  Mbl : Mb ≤ M ^ b
  I1 : q * (2 - u - w) ≤ M ^ (1 - a) * (1 - u)
  L4 : M * (2 - u - w) ≤ 2
  Ml : M ≤ 1 + P * Mb + (P * Mb + 2 * w - 1) * ((1 - u) / (1 - w))
  q34 : 0.40 ≤ P → q ≤ 0.334
  q31 : 0.50 ≤ P → q ≤ 0.307
  Qb : 0.13 ≤ P → P ≤ 0.40 → q ≤ 0.432 - 0.23 * (P - 0.20)

lemma s10t_n {a b q P u w M Mb : ℝ} (H : s10t_Tp a b q P u w M Mb) : 0.07 ≤ 1 - a ∧ 1 - a ≤ 0.10 ∧ b ≤ 0.10 := by
  have := H.ha
  have := H.ha'
  have := H.bn
  exact ⟨by linarith, by linarith, by linarith⟩

/-- `M₁ⁿ ≤ 1.15` -/
lemma s10t_M115 {a b q P u w M Mb : ℝ} (H : s10t_Tp a b q P u w M Mb) : M ^ (1 - a) ≤ 1.15 ∧ M ^ b ≤ 1.15 := by
  obtain ⟨n0, n1, b1⟩ := s10t_n H
  have h : (4:ℝ) ^ (0.10:ℝ) ≤ 1.15 := by
    refine s10t_pow_le (by norm_num) (by norm_num) ?_
    have e : log 4 = 2 * log 2 := by rw [show (4:ℝ) = 2^2 by norm_num, log_pow]; norm_num
    have h2 := log_two_lt_d9
    have l : (0.1390:ℝ) ≤ log 1.15 := s10t_le_log (by rw [abs_of_nonneg (by norm_num)]; norm_num)
      (by rw [abs_of_nonneg (by norm_num : (0:ℝ) ≤ 0.1390)]; norm_num)
    rw [e]; linarith
  have go : ∀ x : ℝ, 0 ≤ x → x ≤ 0.10 → M ^ x ≤ 1.15 := fun x x0 x1 =>
    (rpow_le_rpow H.M0.le H.M4 x0).trans ((rpow_le_rpow_of_exponent_le (by norm_num) x1).trans h)
  exact ⟨go _ (by linarith) n1, go _ H.b0.le b1⟩

/-- the two tilted bounds `z ≤ 1 - 1.8 q`, `k ≤ 1 - q/1.072` -/
lemma s10t_z18 {a b q P u w M Mb : ℝ} (H : s10t_Tp a b q P u w M Mb) :
    (u - w)/(2 - (u - w)) ≤ 1 - 1.8 * q ∧ u - w ≤ 1 - q/1.072 := by
  obtain ⟨n0, n1, -⟩ := s10t_n H
  set n := 1 - a with hn
  have u1 := H.u1
  have wu := H.wu
  have w0 := H.w0
  have q0 := H.q0
  have q4 := H.q44
  have M0 := H.M0
  set h := 2 - u - w with hh
  have h0 : 0 < h := by linarith
  set c := (2:ℝ) ^ n with hc
  have c0 : 0 < c := rpow_pos_of_pos (by norm_num) _
  have c1 : 1 ≤ c := one_le_rpow (by norm_num) (by linarith)
  have c2 : c ≤ 1.072 := by
    refine (rpow_le_rpow_of_exponent_le (by norm_num) n1).trans ?_
    refine s10t_pow_le (by norm_num) (by norm_num) ?_
    have h2 := log_two_lt_d9
    have l : (0.06932:ℝ) ≤ log 1.072 := s10t_le_log (by rw [abs_of_nonneg (by norm_num)]; norm_num)
      (by rw [abs_of_nonneg (by norm_num : (0:ℝ) ≤ 0.06932)]; norm_num)
    linarith
  set t := q / c with ht
  have t0 : 0 ≤ t := div_nonneg q0.le c0.le
  have tq : q / 1.072 ≤ t := div_le_div_of_nonneg_left q0.le c0 c2
  have t1 : t ≤ q := div_le_self q0.le c1
  have t9 : 0.9 * q ≤ t := by
    have e : q/1.072 = q * (125/134) := by ring
    rw [e] at tq; linarith
  have mm : M ^ n ≤ c / h ^ n := by
    rw [hc, ← div_rpow (by norm_num) h0.le]
    exact rpow_le_rpow M0.le (by rw [le_div_iff₀ h0]; exact H.L4) (by linarith)
  have hn0 : 0 < h ^ n := rpow_pos_of_pos h0 _
  have key : t * h ^ n * h ≤ 1 - u := by
    have h1 := H.I1
    rw [← hh] at h1
    have h2 := mul_le_mul_of_nonneg_right mm (show 0 ≤ 1 - u by linarith)
    have h3 := h1.trans h2
    rw [div_mul_eq_mul_div, le_div_iff₀ hn0] at h3
    have e : t * h ^ n * h = (q * h * h ^ n) / c := by rw [ht]; ring
    rw [e, div_le_iff₀ c0]; linarith
  have ek : u - w = h - 2 * (1 - u) := by rw [hh]; ring
  have main : u - w ≤ 1 - 2 * t ∨ (u - w) * (1 - t) ≤ 1 - 2 * t := by
    rcases le_or_gt h 1 with c3 | c3
    · left
      have bern : 1 + (1 + n) * (h - 1) ≤ h ^ (1 + n) := by
        have := one_add_mul_self_le_rpow_one_add (s := h - 1) (by linarith) (p := 1 + n) (by linarith)
        rwa [show 1 + (h - 1) = h by ring] at this
      rw [rpow_add h0, rpow_one] at bern
      have tn : 2 * t * (1 + n) ≤ 1 := by
        have := mul_le_mul (show t ≤ 0.442 by linarith) (show 1 + n ≤ 1.1 by linarith) (by linarith) (by norm_num : (0:ℝ) ≤ 0.442)
        linarith
      have m := mul_le_mul_of_nonneg_right tn (show 0 ≤ 1 - h by linarith)
      have m2 := mul_le_mul_of_nonneg_left bern (show 0 ≤ 2 * t by linarith)
      have e : t * h ^ n * h = t * (h * h ^ n) := by ring
      rw [e] at key
      linarith
    · right
      have h1n : 1 ≤ h ^ n := one_le_rpow c3.le (by linarith)
      have it : t * h ≤ 1 - u := by
        refine le_trans ?_ key
        have := mul_le_mul_of_nonneg_left h1n (mul_nonneg t0 h0.le)
        linarith
      have l1 : 1 - w ≤ 1 := by linarith
      have eh : h = (1 - u) + (1 - w) := by rw [hh]; ring
      have h3 : (1 - w) * t ≤ (1 - u) * (1 - t) := by
        rw [eh] at it
        linarith
      have h4 := mul_le_mul_of_nonneg_right l1 (show 0 ≤ 1 - 2 * t by linarith)
      linarith
  have k0 : 0 ≤ u - w := by linarith
  have kb : u - w ≤ 1 - t := by
    rcases main with m | m
    · linarith
    · have : u - w ≤ 1 - t := by
        have h1 : (u - w) * (1 - t) ≤ (1 - t) * (1 - t) := by
          refine m.trans ?_
          have e : (1 - t) * (1 - t) = 1 - 2 * t + t^2 := by ring
          linarith [sq_nonneg t]
        exact le_of_mul_le_mul_right h1 (by linarith)
      exact this
  refine ⟨?_, kb.trans (by linarith)⟩
  have den : 0 < 2 - (u - w) := by linarith
  rw [div_le_iff₀ den]
  have z : (u - w) * (1 - t) ≤ 1 - 2 * t := by
    rcases main with m | m
    · have := mul_le_mul_of_nonneg_left (show 1 - t ≤ 1 by linarith) k0
      linarith
    · exact m
  have z2 : u - w ≤ (1 - 2*t) * (2 - (u - w)) := by
    have e : (1 - 2*t) * (2 - (u - w)) - (u - w) = 2 * ((1 - 2*t) - (u - w) * (1 - t)) := by ring
    linarith
  exact z2.trans (mul_le_mul_of_nonneg_right (by linarith) den.le)

/-- `k ≤ ℓ (1-2i)/(1-i)` for `i = q/N`, `N ≥ M₁ⁿ`, in the form `k (1-i) ≤ ℓ (1-2i)` -/
lemma s10t_kN {a b q P u w M Mb N : ℝ} (H : s10t_Tp a b q P u w M Mb) (N0 : 0 < N) (MN : M ^ (1 - a) ≤ N) :
    (u - w) * (1 - q/N) ≤ (1 - w) * (1 - 2 * (q/N)) := by
  set i := q/N with hi
  have u1 := H.u1
  have wu := H.wu
  have I : i * (2 - u - w) ≤ 1 - u := by
    have h1 := mul_le_mul_of_nonneg_right MN (show 0 ≤ 1 - u by linarith)
    have h2 := H.I1.trans h1
    have : N * (i * (2 - u - w)) ≤ N * (1 - u) := by
      have e : N * (i * (2 - u - w)) = q * (2 - u - w) := by rw [hi]; have := N0.ne'; field_simp <;> ring
      rw [e]; exact h2
    exact le_of_mul_le_mul_left this N0
  nlinarith only [I]

/-- `M₁` from FE at `q ≥ .35` -/
lemma s10t_MR {a b q P u w M Mb : ℝ} (H : s10t_Tp a b q P u w M Mb) (c : 0.35 ≤ q) :
    w ≤ 1.125 * P ∧ (P ≤ 0.16 → M ≤ 1) ∧ (P ≤ 0.30 → M ≤ 1.365) ∧ (P ≤ 0.40 → M ≤ 1.82) := by
  have u1 := H.u1
  have wu := H.wu
  have l0 : 0 < 1 - w := by linarith
  have P0 := H.P0
  have wl : w ≤ 1.125 * P := by
    have r := s10t_rp H.q0 (by norm_num : (0:ℝ) < 1.125) (le_trans (by norm_num : (1:ℝ) ≤ 0.35 * 1.125^9)
      (mul_le_mul_of_nonneg_right c (by norm_num)))
    have := mul_le_mul_of_nonneg_left r P0.le
    linarith [H.wP]
  set R := (1 - u)/(1 - w) with hR
  have R0 : 0 ≤ R := div_nonneg (by linarith) l0.le
  have R1 : R ≤ 1 := by rw [hR, div_le_one l0]; linarith
  have Mbu : Mb ≤ 1.15 := H.Mbl.trans (s10t_M115 H).2
  have Rl : 0.4375 ≤ R := by
    have k := s10t_kN H (N := 1.15) (by norm_num) (s10t_M115 H).1
    rw [hR, le_div_iff₀ l0]
    have e : q/1.15 = q * (20/23) := by ring
    rw [e] at k
    have eu : u - w = (1 - w) - (1 - u) := by ring
    rw [eu] at k
    have h1 := mul_le_mul_of_nonneg_left c l0.le
    have h2 : 0 ≤ 1 - u := by linarith
    nlinarith only [k, h1, h2, c, l0, mul_nonneg h2 (show 0 ≤ q - 0.35 by linarith)]
  have PMb : P * Mb ≤ 1.15 * P := by
    have := mul_le_mul_of_nonneg_left Mbu P0.le; linarith
  have Mm : M ≤ 1 + 1.15 * P + (3.40 * P - 1) * R := by
    have h := mul_le_mul_of_nonneg_right (show P * Mb + 2 * w - 1 ≤ 3.40 * P - 1 by linarith) R0
    have := H.Ml
    rw [← hR] at this
    linarith
  refine ⟨wl, fun h => ?_, fun h => ?_, fun h => ?_⟩
  · have := mul_le_mul_of_nonpos_left Rl (show 3.40 * P - 1 ≤ 0 by linarith)
    linarith
  · have h1 : (3.40 * P - 1) * R ≤ 0.02 := by
      rcases le_total 0 (3.40*P - 1) with s | s
      · have := mul_le_mul_of_nonneg_left R1 s; linarith
      · have := mul_nonpos_of_nonpos_of_nonneg s R0; linarith
    linarith
  · have h1 : (3.40 * P - 1) * R ≤ 0.36 := by
      rcases le_total 0 (3.40*P - 1) with s | s
      · have := mul_le_mul_of_nonneg_left R1 s; linarith
      · have := mul_nonpos_of_nonpos_of_nonneg s R0; linarith
    linarith

lemma s10t_M2 {a b q P u w M Mb : ℝ} (H : s10t_Tp a b q P u w M Mb) (c : 0.35 ≤ q) :
    (P ≤ 0.16 → M ^ (1 - a) ≤ 1) ∧ (P ≤ 0.30 → M ^ (1 - a) ≤ 1.033) ∧ (P ≤ 0.40 → M ^ (1 - a) ≤ 1.079) := by
  obtain ⟨n0, n1, -⟩ := s10t_n H
  have h := s10t_MR H c
  have pw : ∀ x N : ℝ, M ≤ x → 0 < x → 0 < N → 0.10 * log x ≤ log N → 0 ≤ log x → M ^ (1 - a) ≤ N := by
    intro x N Mx x0 N0 h1 h2
    refine (rpow_le_rpow H.M0.le Mx (by linarith)).trans (s10t_pow_le x0 N0 ?_)
    exact (mul_le_mul_of_nonneg_right n1 h2).trans h1
  refine ⟨fun c1 => ?_, fun c1 => ?_, fun c1 => ?_⟩
  · exact rpow_le_one H.M0.le (h.2.1 c1) (by linarith)
  · refine pw 1.365 _ (h.2.2.1 c1) (by norm_num) (by norm_num) ?_ (log_nonneg (by norm_num))
    have l1 : log 1.365 ≤ (0.3112:ℝ) := s10t_log_le (by rw [abs_of_nonneg (by norm_num)]; norm_num) (by norm_num)
      (by rw [abs_of_nonneg (by norm_num : (0:ℝ) ≤ 0.3112)]; norm_num)
    have l2 : (0.0324:ℝ) ≤ log 1.033 := s10t_le_log (by rw [abs_of_nonneg (by norm_num)]; norm_num)
      (by rw [abs_of_nonneg (by norm_num : (0:ℝ) ≤ 0.0324)]; norm_num)
    linarith
  · refine pw 1.82 _ (h.2.2.2 c1) (by norm_num) (by norm_num) ?_ (log_nonneg (by norm_num))
    have l1 : log 1.82 ≤ (0.5989:ℝ) := s10t_log_le (by rw [abs_of_nonneg (by norm_num)]; norm_num) (by norm_num)
      (by rw [abs_of_nonneg (by norm_num : (0:ℝ) ≤ 0.5989)]; norm_num)
    have l2 : (0.076:ℝ) ≤ log 1.079 := s10t_le_log (by rw [abs_of_nonneg (by norm_num)]; norm_num)
      (by rw [abs_of_nonneg (by norm_num : (0:ℝ) ≤ 0.076)]; norm_num)
    linarith

/-! ### before the arrival -/

/-- (2) from `z` bounds: `D > 0` -/
lemma s10t_DB {a b q P u w M Mb v z Λ : ℝ} (H : s10t_Tp a b q P u w M Mb) (j0 : -0.12 ≤ u - w + v) (j1 : u - w + v ≤ 1)
    (hz : max ((u - w + v)/(2 - (u - w + v))) 0 ≤ z) (kb : Kj b (v - (a - b)) ≤ Λ)
    (h : q * (2.066 + 0.941 * z) + Λ * P < 1) :
    0 < 1 - q * Kj a (u - w + v) - P * Kj b (v - (a - b)) := by
  obtain ⟨n0, n1, -⟩ := s10t_n H
  have k := s10t_Ka1 (n := 1 - a) (j := u - w + v) n0 n1 j0 j1
  rw [show (1:ℝ) - (1-a) = a by ring] at k
  have z0 : 0 ≤ z := le_trans (le_max_right _ _) hz
  have m := mul_le_mul (show 1 - 0.85 * (1-a) ≤ 0.941 by linarith) hz (le_max_right _ _) (by norm_num : (0:ℝ) ≤ 0.941)
  have h1 := mul_le_mul_of_nonneg_left (k.trans (add_le_add le_rfl m)) H.q0.le
  have h2 := mul_le_mul_of_nonneg_left kb H.P0.le
  linarith

/-- `q (c₀ + d (1 - e q)) ` increases -/
lemma s10t_mono {q Q c e : ℝ} (qQ : q ≤ Q) (q0 : 0 ≤ q) (c0 : 0 ≤ c) (c1 : c ≤ 1) (e0 : 0 ≤ e) (eQ : e * Q ≤ 1) :
    q * (2.066 + 0.941 * (c * (1 - e * q))) ≤ Q * (2.066 + 0.941 * (c * (1 - e * Q))) := by
  have h1 : e * (q + Q) ≤ 2 := by
    have := mul_le_mul_of_nonneg_left qQ e0
    linarith
  have h2 : 0 ≤ 2.066 + 0.941 * c * (1 - e * (q + Q)) := by
    have h3 := mul_le_mul_of_nonneg_left (show -1 ≤ 1 - e * (q + Q) by linarith) (show 0 ≤ 0.941 * c by linarith)
    linarith
  have m := mul_nonneg (sub_nonneg.2 qQ) h2
  have id : Q * (2.066 + 0.941 * (c * (1 - e * Q))) - q * (2.066 + 0.941 * (c * (1 - e * q)))
      = (Q - q) * (2.066 + 0.941 * c * (1 - e * (q + Q))) := by ring
  linarith

/-- the second sign before the arrival -/
lemma s10t_before_core {a b q P u w M Mb : ℝ} (H : s10t_Tp a b q P u w M Mb)
    (D : 0 < 1 - q * Kj a (u - w + (if 0.13 ≤ P then -0.12 else 0)) - P * Kj b ((if 0.13 ≤ P then -0.12 else 0) - (a - b)))
    (kA : (u - w) * ((1 - a^2) * q / Real.Gamma (2 - a)) ≤ 0.2 * P ∨
      ((u - w) * ((1 - a^2) * q / Real.Gamma (2 - a)) ≤ 0.54 * (1 - a) ∧ (1-a)/1.30 < P)) :
    (let A := (1 - a ^ 2) * q / Real.Gamma (2 - a)
     let B := (1 - b ^ 2) * P / Real.Gamma (2 - b)
     let v : ℝ := if 0.13 ≤ P then -0.12 else 0
     0 < 1 - q * Kj a (u - w + v) - P * Kj b (v - (a - b)) ∧
      (0:ℝ) < (a - b) * B + (0 - 1) * (u - w) * A + v * (A + B) - v ^ 2 / 2) := by
  intro A B v
  refine ⟨D, ?_⟩
  obtain ⟨n0, n1, -⟩ := s10t_n H
  have AB := s10t_AB (q := q) (P := P) H.ha H.ha' H.b0 H.bn H.q0.le H.P0.le
  dsimp only at AB
  obtain ⟨-, A2, -, B2, dB⟩ := AB
  change A ≤ _ at A2
  change B ≤ _ at B2
  change _ ≤ (a - b) * B at dB
  change (u - w) * A ≤ _ ∨ ((u - w) * A ≤ _ ∧ _) at kA
  have A9 : A ≤ 0.0889 := by
    refine A2.trans ?_
    have := mul_le_mul n1 H.q44 H.q0.le (by norm_num : (0:ℝ) ≤ 0.10)
    linarith
  have P0 := H.P0
  simp only [v]
  split_ifs with c
  · have h : (u - w) * A ≤ max 0.054 (0.2 * P) := by
      rcases kA with h | ⟨h, -⟩
      · exact h.trans (le_max_right _ _)
      · exact le_trans (by linarith) (le_max_left _ _)
    have h2 : max 0.054 (0.2 * P) ≤ 0.822 * P - 0.12 * (0.0889 + 1.042 * P) - 0.0072 - 0.001 :=
      max_le (by linarith) (by linarith)
    linarith
  · rcases kA with h | ⟨h, h'⟩
    · linarith
    · have h'' : 1 - a < P * 1.30 := (div_lt_iff₀ (by norm_num)).1 h'
      linarith

set_option maxHeartbeats 400000 in
/-- before the arrival, `P ≥ .13`: the shifted term -/
lemma s10t_shift {a b q P u w M Mb v : ℝ} (H : s10t_Tp a b q P u w M Mb) (v12 : v = -0.12) (lw : 1 - w ≤ 1.021 - P)
    (k0 : 0 ≤ u - w) (k1 : u - w < 1) (P4 : P ≤ 0.40) (Λ7 : Kj b (v - (a - b)) ≤ 0.347) :
    ∀ N Q Zb : ℝ, 1 ≤ N → N ≤ 1.08 → M ^ (1 - a) ≤ N → q ≤ Q → 2 * (Q/N) ≤ 1 → 0 ≤ Zb →
      (0.961 - P) * (1 - 2 * (Q/N)) - 0.06 ≤ 1.06 * Zb → Q * (2.066 + 0.941 * Zb) + 0.347 * P < 1 →
      0 < 1 - q * Kj a (u - w + v) - P * Kj b (v - (a - b)) := by
  intro N Q Zb N1 N8 MN qQ Q2 Z0 hZ h
  have q0 := H.q0
  have P0 := H.P0
  have j0 : -0.12 ≤ u - w + v := by linarith
  have j1 : u - w + v ≤ 1 := by linarith
  have fin : ∀ z Λ, max ((u - w + v)/(2 - (u - w + v))) 0 ≤ z → Kj b (v - (a - b)) ≤ Λ →
      q * (2.066 + 0.941 * z) + Λ * P < 1 → 0 < 1 - q * Kj a (u - w + v) - P * Kj b (v - (a - b)) :=
    fun z Λ hz kb h => s10t_DB H j0 j1 hz kb h
  have N0 : 0 < N := by linarith
  set c := 0.961 - P with hc
  have c0 : 0 ≤ c := by linarith
  have qN : q/N ≤ Q/N := div_le_div_of_nonneg_right qQ N0.le
  have qN0 : 0 ≤ q/N := div_nonneg q0.le N0.le
  have k := s10t_kN H N0 MN
  set i := q/N with hi
  set j := 1 - 2 * i with hj
  have j0' : 0 ≤ j := by linarith
  set t := max (c * j - 0.06) 0 with ht
  have t0 : 0 ≤ t := le_max_right _ _
  have kk : (u - w) * (1 + j) ≤ 2 * ((c + 0.06) * j) := by
    have h1 := mul_le_mul_of_nonneg_right (show 1 - w ≤ c + 0.06 by linarith) j0'
    have e : (u - w) * (1 + j) = 2 * ((u - w) * (1 - i)) := by rw [hj]; ring
    linarith
  have zb : max ((u - w + v)/(2 - (u - w + v))) 0 ≤ t / 1.06 := by
    refine max_le ?_ (div_nonneg t0 (by norm_num))
    rw [v12, div_le_div_iff₀ (by linarith) (by norm_num)]
    rcases le_or_gt (u - w) 0.12 with h12 | h12
    · have h1 := mul_nonneg t0 (show 0 ≤ 2 - (u - w + -0.12) by linarith)
      linarith
    have h1 : (u - w - 0.12) * (1 + j) ≤ 2 * t := by
      have h2 : c * j - 0.06 ≤ t := le_max_left _ _
      linarith
    have h3 : 2.12 ≤ (2.12 - (u - w)) * (1 + j) := by
      have h4 := mul_le_mul_of_nonneg_right (show c + 0.06 ≤ 1.06 by linarith) j0'
      linarith
    have h5 : (u - w - 0.12) * 1.06 * (1 + j) ≤ t * (2.12 - (u - w)) * (1 + j) := by
      have h6 := mul_le_mul_of_nonneg_left h3 t0
      linarith
    have h7 := le_of_mul_le_mul_right h5 (show 0 < 1 + j by linarith)
    linarith
  refine fin _ 0.347 zb Λ7 ?_
  -- increase `q` to `Q`
  have Q0 : 0 ≤ Q := q0.le.trans qQ
  have mono : q * (2.066 + 0.941 * (t / 1.06)) ≤ Q * (2.066 + 0.941 * Zb) := by
    have e2 : 2 * (q/N) = (2/N) * q := by ring
    have e3 : 2 * (Q/N) = (2/N) * Q := by ring
    rcases le_total (c * j - 0.06) 0 with s' | s'
    · rw [ht, max_eq_right s', zero_div, mul_zero, add_zero]
      have h1 := mul_le_mul_of_nonneg_right qQ (show (0:ℝ) ≤ 2.066 by norm_num)
      have h2 := mul_nonneg Q0 (show 0 ≤ 0.941 * Zb by linarith)
      linarith
    · rw [ht, max_eq_left s']
      set β := 0.941 / 1.06 * c with hβ
      set α := (2.066:ℝ) - 0.941 / 1.06 * 0.06 with hα
      have β0 : 0 ≤ β := by rw [hβ]; exact mul_nonneg (by norm_num) c0
      have βα : β ≤ α := by rw [hβ, hα]; norm_num; linarith
      have eq1 : (2/N) * Q ≤ 1 := by linarith
      have e0 : (0:ℝ) ≤ 2/N := div_nonneg (by norm_num) N0.le
      have h1 : (2/N) * (q + Q) ≤ 2 := by
        have := mul_le_mul_of_nonneg_left qQ e0
        linarith
      have m := mul_nonneg (sub_nonneg.2 qQ) (show 0 ≤ α + β - β * ((2/N) * (q + Q)) by
        have := mul_le_mul_of_nonneg_left h1 β0
        linarith)
      have id : Q * (α + β * (1 - (2/N) * Q)) - q * (α + β * (1 - (2/N) * q))
          = (Q - q) * (α + β - β * ((2/N) * (q + Q))) := by ring
      have l : q * (2.066 + 0.941 * ((c * j - 0.06) / 1.06)) = q * (α + β * (1 - (2/N) * q)) := by
        rw [hj, hi, e2, hα, hβ]; ring
      have r : Q * (α + β * (1 - (2/N) * Q)) ≤ Q * (2.066 + 0.941 * Zb) := by
        refine mul_le_mul_of_nonneg_left ?_ Q0
        have e4 : α + β * (1 - (2/N) * Q) = 2.066 + 0.941 * ((c * (1 - 2 * (Q/N)) - 0.06) / 1.06) := by
          rw [e3, hα, hβ]; ring
        rw [e4]
        have : (c * (1 - 2 * (Q/N)) - 0.06) / 1.06 ≤ Zb := by
          rw [div_le_iff₀ (by norm_num)]; linarith
        linarith
      linarith
  linarith

set_option maxHeartbeats 400000 in
/-- (2) on the whole domain -/
lemma s10t_before_D {a b q P u w M Mb : ℝ} (H : s10t_Tp a b q P u w M Mb) :
    0 < 1 - q * Kj a (u - w + (if 0.13 ≤ P then -0.12 else 0)) - P * Kj b ((if 0.13 ≤ P then -0.12 else 0) - (a - b)) := by
  obtain ⟨n0, n1, b1⟩ := s10t_n H
  set v : ℝ := if 0.13 ≤ P then -0.12 else 0 with hv
  have v0 : -0.12 ≤ v ∧ v ≤ 0 := by rw [hv]; split_ifs <;> constructor <;> norm_num
  have u1 := H.u1
  have wu := H.wu
  have w0 := H.w0
  have q0 := H.q0
  have P0 := H.P0
  have k0 : 0 ≤ u - w := by linarith
  have k1 : u - w < 1 := by linarith
  have j0 : -0.12 ≤ u - w + v := by linarith [v0.1]
  have j1 : u - w + v ≤ 1 := by linarith [v0.2]
  set z0 := (u - w)/(2 - (u - w)) with hz0
  have z00 : 0 ≤ z0 := div_nonneg k0 (by linarith)
  have zv : max ((u - w + v)/(2 - (u - w + v))) 0 ≤ z0 := by
    refine max_le ?_ z00
    rw [hz0, div_le_div_iff₀ (by linarith [v0.2]) (by linarith)]
    have e : (u - w + v) * (2 - (u - w)) - (u - w) * (2 - (u - w + v)) = 2 * v := by ring
    linarith [v0.2]
  have Kbv := s10t_Kb (n := 1 - a) (v := v) H.b0 H.bn n1 (by linarith [v0.2])
  have eab : (1:ℝ) - (1 - a) - b = a - b := by ring
  rw [eab] at Kbv
  have Λ7 : Kj b (v - (a - b)) ≤ 0.347 := Kbv.2 v0.1
  -- the bound `z ≤ ℓ j` with `N`
  have zN : ∀ N : ℝ, 1 ≤ N → M ^ (1 - a) ≤ N → 2 * (q/N) ≤ 1 → z0 ≤ (1 - w) * (1 - 2 * (q/N)) := by
    intro N N1 MN h2
    have k := s10t_kN H (by linarith) MN
    set i := q/N
    have i0 : 0 ≤ i := div_nonneg q0.le (by linarith)
    have j : 0 ≤ 1 - 2 * i := by linarith
    have l0 : 0 ≤ 1 - w := by linarith
    have l1 : 1 - w ≤ 1 := by linarith
    have m : (1 - w) * (1 - 2 * i) ≤ 1 - 2 * i := mul_le_of_le_one_left j l1
    have m0 : 0 ≤ (1 - w) * (1 - 2 * i) := mul_nonneg l0 j
    rw [hz0, div_le_iff₀ (by linarith)]
    set y := (1 - w) * (1 - 2 * i) with hy
    have key : (u - w) * (1 + y) ≤ 2 * y := by
      have h1 : (u - w) * (1 + y) ≤ (u - w) * (2 - 2 * i) := mul_le_mul_of_nonneg_left (by linarith) k0
      have e : (u - w) * (2 - 2 * i) = 2 * ((u - w) * (1 - i)) := by ring
      linarith
    linarith
  have lw : 1 - w ≤ 1.021 - P := by linarith [H.wl]
  have M115 := (s10t_M115 H).1
  have fin : ∀ z Λ, max ((u - w + v)/(2 - (u - w + v))) 0 ≤ z → Kj b (v - (a - b)) ≤ Λ →
      q * (2.066 + 0.941 * z) + Λ * P < 1 → 0 < 1 - q * Kj a (u - w + v) - P * Kj b (v - (a - b)) :=
    fun z Λ hz kb h => s10t_DB H j0 j1 hz kb h
  rcases le_or_gt 0.40 P with c40 | c40
  · -- `P ≥ .40`
    have q34 := H.q34 c40
    have z := zN 1.15 (by norm_num) M115 (by
      have e : q/1.15 = q * (20/23) := by ring
      rw [e]; linarith)
    set e : ℝ := 2/1.15 with he
    have ee : 2 * (q/1.15) = e * q := by rw [he]; ring
    rw [ee] at z
    have go : ∀ Q c : ℝ, q ≤ Q → e * Q ≤ 1 → 0 ≤ c → c ≤ 1 → 1.021 - P ≤ c →
        Q * (2.066 + 0.941 * (c * (1 - e * Q))) + 0.347 * P < 1 → 0 < 1 - q * Kj a (u - w + v) - P * Kj b (v - (a - b)) := by
      intro Q c qQ eQ c0 c1 lc h
      have e0 : 0 ≤ e := by rw [he]; norm_num
      have eq1 : e * q ≤ 1 := (mul_le_mul_of_nonneg_left qQ e0).trans eQ
      have z' : z0 ≤ c * (1 - e * q) := z.trans (mul_le_mul_of_nonneg_right (lw.trans lc) (by linarith))
      refine fin _ 0.347 (zv.trans z') Λ7 ?_
      have := s10t_mono qQ q0.le c0 c1 e0 eQ
      linarith
    rcases le_or_gt 0.50 P with c50 | c50
    · refine go 0.307 0.521 (H.q31 c50) (by rw [he]; norm_num) (by norm_num) (by norm_num) (by linarith) ?_
      rw [he]; have := H.P68; norm_num; linarith
    · refine go 0.334 0.621 q34 (by rw [he]; norm_num) (by norm_num) (by norm_num) (by linarith) ?_
      rw [he]; norm_num; linarith
  rcases le_or_gt q 0.35 with c35 | c35
  · have z := (s10t_z18 H).1
    have z' : z0 ≤ 1 * (1 - 1.8 * q) := by rw [one_mul]; exact z
    refine fin _ 0.347 (zv.trans z') Λ7 ?_
    have := s10t_mono (Q := 0.35) (c := 1) (e := 1.8) c35 q0.le (by norm_num) le_rfl (by norm_num) (by norm_num)
    norm_num at this ⊢
    linarith
  have M2h := s10t_M2 H c35.le
  have q44 := H.q44
  rcases lt_or_ge P 0.13 with c13 | c13
  · have v00 : v = 0 := by rw [hv, if_neg (not_le.2 c13)]
    have z := zN 1 le_rfl (M2h.1 (by linarith)) (by rw [div_one]; linarith)
    rw [div_one] at z
    have Λ9 : Kj b (v - (a - b)) ≤ 0.329 := Kbv.1 (by rw [v00])
    have z' : z0 ≤ (1.021 - P) * (1 - 2 * q) := z.trans (mul_le_mul_of_nonneg_right lw (by linarith))
    set c := min (1.021 - P) 1 with hc
    have l1 : 1 - w ≤ 1 := by linarith
    have z'' : z0 ≤ c * (1 - 2 * q) :=
      z.trans (mul_le_mul_of_nonneg_right (le_min lw l1) (by linarith))
    have c0 : 0 ≤ c := le_min (by linarith) (by norm_num)
    refine fin _ 0.329 (zv.trans z'') Λ9 ?_
    have m := s10t_mono (Q := 0.442) (c := c) (e := 2) q44 q0.le c0 (min_le_right _ _) (by norm_num) (by norm_num)
    have h1 : c * (1 - 2 * 0.442) ≤ (1.021 - P) * (1 - 2 * 0.442) :=
      mul_le_mul_of_nonneg_right (min_le_left _ _) (by norm_num)
    have h2 : c * (1 - 2 * 0.442) ≤ 1 * (1 - 2 * 0.442) :=
      mul_le_mul_of_nonneg_right (min_le_right _ _) (by norm_num)
    rcases le_total P 0.021 with h | h <;> linarith
  have c13' : 0.13 ≤ P := c13
  have Qb := H.Qb c13' c40.le
  have v12 : v = -0.12 := by rw [hv, if_pos c13']
  have go := s10t_shift H v12 lw k0 k1 c40.le Λ7
  have Q0 : 0 ≤ 0.432 - 0.23 * (P - 0.20) := by linarith
  rcases le_or_gt P 0.30 with c30 | c30
  · refine go 1.033 (0.432 - 0.23 * (P - 0.20)) (0.048 + 0.23 * (P - 0.13)) (by norm_num) (by norm_num)
      (M2h.2.1 c30) Qb ?_ (by linarith) ?_ ?_
    · have e : (0.432 - 0.23 * (P - 0.20))/1.033 = (0.432 - 0.23 * (P - 0.20)) * (1000/1033) := by ring
      rw [e]; linarith
    · have e : (0.432 - 0.23 * (P - 0.20))/1.033 = (0.432 - 0.23 * (P - 0.20)) * (1000/1033) := by ring
      rw [e]
      nlinarith only [c13', c30, sq_nonneg (P - 0.13), mul_nonneg (sub_nonneg.2 c13') (sub_nonneg.2 c30)]
    · nlinarith only [c13', c30, sq_nonneg (P - 0.13), mul_nonneg (sub_nonneg.2 c13') (sub_nonneg.2 c30)]
  · refine go 1.079 (0.432 - 0.23 * (P - 0.20)) (0.097 + 0.050 * (P - 0.30)) (by norm_num) (by norm_num)
      (M2h.2.2 c40.le) Qb ?_ (by linarith) ?_ ?_
    · have e : (0.432 - 0.23 * (P - 0.20))/1.079 = (0.432 - 0.23 * (P - 0.20)) * (1000/1079) := by ring
      rw [e]; linarith
    · have e : (0.432 - 0.23 * (P - 0.20))/1.079 = (0.432 - 0.23 * (P - 0.20)) * (1000/1079) := by ring
      rw [e]
      nlinarith only [c30, c40, sq_nonneg (P - 0.30), mul_nonneg (sub_nonneg.2 c30.le) (sub_nonneg.2 c40.le)]
    · nlinarith only [c30, c40, sq_nonneg (P - 0.30), mul_nonneg (sub_nonneg.2 c30.le) (sub_nonneg.2 c40.le)]

end
end Smol1
