import Pos.R6n
import Pos.R6l
/-! `R6`: uniqueness for `0.60 ≤ a < 2/3`, `b ≥ 2a - 1`. -/
open Real MeasureTheory
set_option linter.all false
namespace Smol1

lemma r6m_w {b q w P : ℝ} (b0 : 0 ≤ b) (b1 : b ≤ 0.4) (q0 : 0.34 ≤ q) (q1 : q ≤ 0.46)
    (hP : 1.14 * q ^ 2 ≤ P) (hw : P * (2 * P) ^ (b / (1 - b)) ≤ w) : q ^ 3 ≤ w := by
  have q00 : 0 < q := by linarith
  have P0 : 0 < P := lt_of_lt_of_le (by positivity) hP
  obtain ⟨m, hm⟩ : ∃ m, m = 2.28 * q ^ 2 := ⟨_, rfl⟩
  have m0 : 0 < m := by rw [hm]; positivity
  have m1 : m ≤ 1 := by rw [hm]; nlinarith only [q1, q00]
  have e0 : 0 ≤ b / (1 - b) := div_nonneg b0 (by linarith)
  have e1 : b / (1 - b) ≤ 2 / 3 := by rw [div_le_iff₀ (by linarith)]; linarith
  have h1 : m ^ (2 / 3 : ℝ) ≤ (2 * P) ^ (b / (1 - b)) :=
    (rpow_le_rpow_of_exponent_ge m0 m1 e1).trans (rpow_le_rpow m0.le (by rw [hm]; linarith) e0)
  have h2 : q / 1.14 ≤ m ^ (2 / 3 : ℝ) := by
    refine le_of_pow_le_pow_left₀ three_ne_zero (rpow_nonneg m0.le _) ?_
    have e : (m ^ (2 / 3 : ℝ)) ^ 3 = m ^ 2 := by
      rw [← rpow_natCast, ← rpow_mul m0.le, show (2 / 3 : ℝ) * (3 : ℕ) = (2 : ℕ) by norm_num, rpow_natCast]
    rw [e, hm]
    have k : (q / 1.14) ^ 3 = q ^ 3 * (1 / 1.14 ^ 3) := by ring
    have k2 : (2.28 * q ^ 2) ^ 2 = q ^ 3 * (2.28 ^ 2 * q) := by ring
    rw [k, k2]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    norm_num
    linarith only [q0]
  have h3 := mul_le_mul hP (h2.trans h1) (by positivity) P0.le
  have e : 1.14 * q ^ 2 * (q / 1.14) = q ^ 3 := by ring
  linarith only [h3, hw, e]

lemma r6m_up {a q w Ga : ℝ} (a0 : 0.6 ≤ a) (a1 : a ≤ 2 / 3) (q0 : 0 ≤ q) (q1 : q ≤ 0.46) (w0 : 0 ≤ w)
    (G : 0.878 ≤ Ga) (h : 0.34 ≤ q → q ^ 3 ≤ w) :
    1 - a - w + q * (((1 - a) * (1 - a / 2) + 1.5 * a * w) / Ga) ≤ 0.51 := by
  have G0 : 0 < Ga := by linarith
  have key : q * ((1 - a) * (1 - a / 2) + 1.5 * a * w) ≤ Ga * (0.11 + w) := by
    have n1 : (1 - a) * (1 - a / 2) ≤ 0.28 := by nlinarith only [a0, a1]
    have h1 : q * ((1 - a) * (1 - a / 2) + 1.5 * a * w) ≤ q * (0.28 + w) := by
      refine mul_le_mul_of_nonneg_left (add_le_add n1 ?_) q0
      have := mul_le_mul_of_nonneg_right (show 1.5 * a ≤ 1 by linarith) w0
      linarith only [this]
    have h2 : 0.878 * (0.11 + w) ≤ Ga * (0.11 + w) := mul_le_mul_of_nonneg_right G (by linarith)
    have h3 : q * (0.28 + w) ≤ 0.878 * (0.11 + w) := by
      rcases le_total q 0.34 with c | c
      · have := mul_le_mul_of_nonneg_right (show q ≤ 0.878 by linarith) w0
        linarith only [this, c]
      · have s := mul_le_mul_of_nonneg_right (h c) (show 0 ≤ 0.878 - q by linarith)
        have p : 0 ≤ 0.878 * 0.11 - 0.28 * q + q ^ 3 * (0.878 - q) := by
          have u := mul_nonneg (sub_nonneg.2 q1) (sub_nonneg.2 c)
          nlinarith only [c, q1, u, mul_nonneg u q0, mul_nonneg (mul_nonneg u q0) q0, sq_nonneg (q - 0.46)]
        linarith only [s, p]
    linarith only [h1, h2, h3]
  have : q * (((1 - a) * (1 - a / 2) + 1.5 * a * w) / Ga) ≤ 0.11 + w := by
    rw [mul_div_assoc', div_le_iff₀ G0, mul_comm (0.11 + w)]; exact key
  linarith only [this, a0]

lemma r6m_low {a d ρ S w g M : ℝ} (a0 : 0.6 ≤ a) (a1 : a ≤ 2 / 3) (ad : a ≤ (1 + d) / 2) (d0 : 0.2 ≤ d)
    (d1 : d ≤ 0.4) (dn : d ≤ 1 - a) (r0 : 0.7 ≤ ρ) (r1 : ρ ≤ 0.9) (rn : ρ * (1 - a) ≤ 0.3) (S0 : 0 ≤ S)
    (S1 : S ≤ 0.34) (w0 : 0 ≤ w) (w1 : w ≤ 1) (g0 : 0 ≤ g)
    (hM : M = d + S - (d * exp (ρ * (S - d)) + S / exp (ρ * (S - d)))) :
    -0.5 ≤ 2 * d + (S - d - M - 2 * (ρ * S * (1 - a - w)) + (1 - a - w)) ∧
      -0.8 ≤ S - d - M - 2 * (ρ * S * (1 - a - w)) + (1 - a - w) - (1 - a - w) + (g - (a - d)) := by
  obtain ⟨E, hE⟩ : ∃ E, E = exp (ρ * (S - d)) := ⟨_, rfl⟩
  rw [← hE] at hM
  have E0 : 0 < E := by rw [hE]; exact exp_pos _
  have r00 : 0 ≤ ρ := by linarith
  have J1 : d * (1 - ρ * d) ≤ d * E := by
    refine mul_le_mul_of_nonneg_left ?_ (by linarith)
    have h := add_one_le_exp (ρ * (S - d))
    rw [← hE] at h
    have := mul_nonneg r00 S0
    linarith only [h, this]
  have J2 : 0.85 * S ≤ S / E := by
    rw [le_div_iff₀ E0]
    have h := add_one_le_exp (-(ρ * (S - d)))
    have h' := mul_le_mul_of_nonneg_right h E0.le
    rw [hE, ← exp_add, neg_add_cancel, exp_zero, ← hE] at h'
    have k : ρ * (S - d) ≤ 0.15 := by
      have := mul_le_mul r1 (show S - d ≤ 0.14 by linarith) 
      rcases le_total (S - d) 0 with c | c
      · have := mul_nonpos_of_nonneg_of_nonpos r00 c; linarith only [this]
      · have := mul_le_mul r1 (show S - d ≤ 0.14 by linarith) c (by norm_num); linarith only [this]
    have h2 := mul_le_mul_of_nonneg_right (show 0.85 ≤ -(ρ * (S - d)) + 1 by linarith) E0.le
    have h3 := mul_le_mul_of_nonneg_left (h2.trans h') S0
    linarith only [h3]
  have rS : 2 * (ρ * S) ≤ 0.62 := by
    have := mul_le_mul r1 S1 S0 (by norm_num); linarith only [this]
  have rS0 : 0 ≤ ρ * S := mul_nonneg r00 S0
  constructor
  · have h1 := mul_le_mul_of_nonneg_right (show -a ≤ 1 - a - w by linarith) (show 0 ≤ 1 - 2 * (ρ * S) by linarith)
    have h2 := mul_le_mul_of_nonneg_right a0 rS0
    have h3 := mul_le_mul_of_nonneg_right r0 S0
    have h4 := mul_le_mul_of_nonneg_right r1 (sq_nonneg d)
    have h5 : 0 ≤ d / 2 - 0.9 * d ^ 2 := by
      have := mul_nonneg (show 0 ≤ d by linarith) (show 0 ≤ 0.5 - 0.9 * d by linarith)
      linarith only [this]
    linarith only [hM, J1, J2, h1, h2, h3, h4, h5, ad, S0]
  · have h1 := mul_le_mul_of_nonneg_left (show 1 - a - w ≤ 1 - a by linarith) rS0
    have h2 := mul_le_mul_of_nonneg_right rn S0
    have h3 : ρ * d ^ 2 ≤ 0.12 := by
      have k1 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right dn (show 0 ≤ d by linarith)) r00
      have k2 := mul_le_mul rn d1 (show 0 ≤ d by linarith) (by norm_num)
      linarith only [k1, k2]
    linarith only [hM, J1, J2, h1, h2, h3, a1, g0, S0]

theorem R6 {a b : ℝ} (hb : 0 < b) (hab : b < a) (hs : a + b < 1) (h : 0.60 ≤ a) (h' : a < 2 / 3)
    (h2 : 2 * a - 1 ≤ b) : InjAt a b := by
  have ha : (0.6:ℝ) ≤ a := by norm_num at h ⊢; exact h
  have ha2 : a ≤ 2 / 3 := h'.le
  refine r6_of_pointwise ha h' h2 hb hab hs fun φ p t q w g P S M hh k eq ew eg eP eS eM eh ek => ?_
  have a0 : (0:ℝ) < a := by linarith
  have PP := r6_point (d := a - b) (n := 1 - a) (z := (a - b) / a) (x := max (0.5 - (a - b) / a) 0)
    (y := max ((a - b) / a - 0.5) 0) (q := q) (w := w) (g := g) (τ := P / q) (S := S) (Ga := Gamma (2 - a))
    (r := Gamma (2 - a) / Gamma (2 - b)) (M := M) ha ha2 h2 hb hab hs p t rfl rfl rfl rfl rfl eq ew eg
    (by rw [eP]) eS rfl rfl eM
  have A := adm hb hab hs p t
  obtain ⟨bl, bu, dl, du, dn, _, _, _⟩ := r6_geo ha ha2 h2 hab hs
  have q0 := PP.q0
  have q1 := PP.q1
  have G := (r6_Ga ha ha2).1
  have hw : 0.34 ≤ q → q ^ 3 ≤ w := by
    intro c
    have t1 := PP.tτ 1 (Or.inl rfl)
    have x0 : 0 ≤ max (0.5 - (a - b) / a) 0 := le_max_right _ _
    have hP : 1.14 * q ^ 2 ≤ P := by
      rw [le_div_iff₀ q0] at t1
      have := mul_nonneg x0 (sq_nonneg q)
      linarith only [t1, this]
    refine r6m_w hb.le bu c q1 hP ?_
    rw [eP, ew]; exact A.Pw
  obtain ⟨ρ, hρ⟩ : ∃ ρ, ρ = 0.75 * a / (1 - a ^ 2) := ⟨_, rfl⟩
  have s0 : 0 < 1 - a ^ 2 := by nlinarith only [ha, ha2]
  have r0 : 0.7 ≤ ρ := by rw [hρ, le_div_iff₀ s0]; nlinarith only [ha]
  have r1 : ρ ≤ 0.9 := by rw [hρ, div_le_iff₀ s0]; nlinarith only [ha, ha2]
  have rn : ρ * (1 - a) ≤ 0.3 := by
    have e : ρ * (1 - a) = 0.75 * a / (1 + a) := by
      have : 1 + a ≠ 0 := by linarith
      rw [hρ]; field_simp; ring
    rw [e, div_le_iff₀ (by linarith)]; linarith
  rw [← hρ] at eM eh
  have SS := PP.S73
  have low := r6m_low (d := a - b) (ρ := ρ) (S := S) (w := w) (g := g) (M := M) ha ha2 (by linarith) dl du dn r0 r1 rn
    PP.S0 (by linarith) PP.w0 PP.w1 PP.g0 eM
  rw [show a - (a - b) = b by ring] at low
  rw [← eh, ← ek] at low
  have up := r6m_up ha ha2 q0.le q1 PP.w0 G hw
  have eSq : S - 2 * (ρ * S * (1 - a - w)) = q * (((1 - a) * (1 - a / 2) + 1.5 * a * w) / Gamma (2 - a)) := by
    have G0 : Gamma (2 - a) ≠ 0 := by linarith
    have s1 : 1 - a ^ 2 ≠ 0 := s0.ne'
    rw [eS, hρ]; field_simp; ring
  have eH : hh = 1 - a - (a - b) - w + q * (((1 - a) * (1 - a / 2) + 1.5 * a * w) / Gamma (2 - a)) - M := by
    rw [eh]; linear_combination eSq
  have eK : k = -a + g + q * (((1 - a) * (1 - a / 2) + 1.5 * a * w) / Gamma (2 - a)) - M := by
    rw [ek, eH]; ring
  have M0 := PP.M0
  have g1 : g ≤ 1 - w := by
    rw [eg, ew]; linarith only [A.wu]
  refine ⟨⟨by linarith only [low.1], by linarith only [up, eH, M0]⟩,
    ⟨by linarith only [low.2], by linarith only [up, eK, M0, g1]⟩, ?_⟩
  obtain ⟨ξ, l, η, eA, eB, row⟩ := r6m_all PP hh k
  have eLA : r6LA (a - b) hh = 0.505 + 0.6 * max 0 (a - b - 1 / 3) - ξ * hh := by
    unfold r6LA; rw [eA]; ring
  rw [eLA, eB]
  refine lt_of_lt_of_le row (le_of_eq ?_)
  have a1 : a ≠ 0 := a0.ne'
  obtain ⟨L, hL⟩ : ∃ L, L = ((1 - a) * (1 - a / 2) + 1.5 * a * w) / Gamma (2 - a) := ⟨_, rfl⟩
  rw [← hL] at eH eK ⊢
  rw [eH, eK]
  field_simp
  ring

end Smol1
