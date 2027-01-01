import Pos.R9g
/-! R9: the sign on a profile follows from an explicit inequality in `(a, b, q, w)`. -/
open Set Real
namespace Smol1
noncomputable section

/-- the chord lower bound for `P/q` -/
def r9T (a b q : ℝ) : ℝ := (1 - a) / ((1 - b) * Gamma (2 - (a - b))) * (1 + (a - b)) * (2 - a) ^ (-((a - b) / (1 - a))) *
  (q / r6Z a) ^ ((a - b) / (1 - a))
/-- the least value of `P/q` at a given `w` -/
def r9tau (a b q w : ℝ) : ℝ := max (r9T a b q)
  (w / q ^ ((a - b) / a) + b / a * (r9T a b q * (1 - w) ^ ((1 - b) / (1 - a))))
/-- the largest value of `u` at a given `w` -/
def r9u (a q w : ℝ) : ℝ := 1 - q * (1 - w) / ((4:ℝ) ^ (1 - a) - q)

/-- the explicit inequality of R9 -/
def R9Core : Prop := ∀ a b q w : ℝ, 0.6 ≤ a → a ≤ 2/3 → 0 < b → b ≤ 2 * a - 1 → 0 < q → q ≤ r6Z a → 0 < w → w < 1 →
  0 < r9Ka a (a - b) (r9W a b q w + (1 - a - w)) * q / Gamma (2 - a)
    + r9Kb b (r9W a b q w + (1 - b - r9u a q w)) * (q * r9tau a b q w) / Gamma (2 - b)
    + (a - b) - r9Js a b q + r9X a q * (1 - a - w) / 2 - r9D a b q ^ 2 / (2 * (r9Js a b q + r9D a b q))

theorem r9_sign_of_core (HC : R9Core) : R9Sign := by
  intro a b q P u w ha ha' b0 hb q0 qZ P0 w0 wu u1 c1 c2 wP I1
  have q1 : q ≤ 0.46 := qZ.trans (r6_Z46 ha ha')
  have a0 : 0 < a := by linarith
  have n0 : 0 < 1 - a := by linarith
  have w1 : w < 1 := wu.trans_lt u1
  have core := HC a b q w ha ha' b0 hb q0 qZ w0 w1
  obtain ⟨X0, X1, eS, r0, r1, Js0, J1, M0, DM, Ma, D0, D1⟩ := r9_facts ha ha' b0 hb q0 q1
  have p4 : (1:ℝ) ≤ (4:ℝ) ^ (1 - a) := one_le_rpow (by norm_num) n0.le
  have den : 0 < (4:ℝ) ^ (1 - a) - q := by linarith
  have T0 : 0 ≤ r9T a b q := by
    unfold r9T
    have G : 0 < Gamma (2 - (a - b)) := Gamma_pos_of_pos (by linarith)
    have : 0 ≤ (2 - a) ^ (-((a - b) / (1 - a))) := rpow_nonneg (by linarith) _
    have Z0 : 0 ≤ q / r6Z a := div_nonneg q0.le (q0.le.trans qZ)
    have : 0 ≤ (q / r6Z a) ^ ((a - b) / (1 - a)) := rpow_nonneg Z0 _
    have : 0 ≤ (1 - a) / ((1 - b) * Gamma (2 - (a - b))) := div_nonneg n0.le (mul_nonneg (by linarith) G.le)
    have : 0 ≤ 1 + (a - b) := by linarith
    positivity
  -- `g ≥ q h / (4^n - q)`
  have uu : u ≤ r9u a q w := by
    unfold r9u
    have : q * (1 - w) / ((4:ℝ) ^ (1 - a) - q) ≤ 1 - u := by
      rw [div_le_iff₀ den]; linarith
    linarith
  -- `P/q ≥ tau`
  have tau : r9tau a b q w ≤ P / q := by
    unfold r9tau
    refine max_le c1 ?_
    have u0 : 0 < u := w0.trans_le wu
    have ba0 : 0 ≤ b / a := div_nonneg b0.le a0.le
    have ba1 : b / a ≤ 1 := by rw [div_le_one a0]; linarith
    have bern : u ^ (b / a) ≤ 1 - b / a * (1 - u) := by
      have h := rpow_one_add_le_one_add_mul_self (s := -(1 - u)) (by linarith) ba0 ba1
      rw [show 1 + -(1 - u) = u by ring] at h
      linarith
    have qz : 0 < q ^ ((a - b) / a) := rpow_pos_of_pos q0 _
    have qb : q ^ (b / a) * q ^ ((a - b) / a) = q := by
      rw [← rpow_add q0, show b / a + (a - b) / a = 1 by field_simp; ring, rpow_one]
    have qb0 : 0 < q ^ (b / a) := rpow_pos_of_pos q0 _
    have h1 : w / q ^ ((a - b) / a) ≤ P / q * (1 - b / a * (1 - u)) := by
      rw [div_le_iff₀ qz]
      rw [div_rpow u0.le q0.le] at wP
      have e : P * (u ^ (b / a) / q ^ (b / a)) = P / q * u ^ (b / a) * q ^ ((a - b) / a) := by
        generalize u ^ (b / a) = U
        have qz' := qz.ne'
        have qb' := qb0.ne'
        generalize q ^ (b / a) = A at qb qb' ⊢
        generalize q ^ ((a - b) / a) = B at qb qz' ⊢
        rw [← qb]
        field_simp
      have m := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left bern (div_nonneg P0.le q0.le)) qz.le
      linarith
    have h2 := mul_le_mul_of_nonneg_left c2 ba0
    change b / a * (r9T a b q * (1 - w) ^ ((1 - b) / (1 - a))) ≤ b / a * ((1 - u) * (P / q)) at h2
    linarith
  -- the second channel coefficient decreases in `u` and is nonnegative
  set h := r9W a b q w + (1 - b - u) with hh
  set h' := r9W a b q w + (1 - b - r9u a q w) with hh'
  have le : h' ≤ h := by linarith
  have low : -1.06 ≤ h := by
    have e : h = -a + (1 - u) - (a - b + r9S a q - r9Js a b q) + r9D a b q + r9X a q * w := by
      rw [hh]; unfold r9W; rw [eS]; ring
    have := mul_nonneg X0 w0.le
    linarith
  have low' : -1.06 ≤ h' := by
    have e : h' = -a + (1 - r9u a q w) - (a - b + r9S a q - r9Js a b q) + r9D a b q + r9X a q * w := by
      rw [hh']; unfold r9W; rw [eS]; ring
    have := mul_nonneg X0 w0.le
    have : r9u a q w ≤ 1 := by
      unfold r9u
      have := div_nonneg (mul_nonneg q0.le (sub_nonneg.2 w1.le)) den.le
      linarith
    linarith
  have Kmono : r9Kb b h' ≤ r9Kb b h := by
    unfold r9Kb r9Lb
    have m1 : max (-(2 * (h / 2))) 0 ≤ max (-(2 * (h' / 2))) 0 := max_le_max (by linarith) le_rfl
    have m2 : max (-(2 * (h / 2)) - 0.54) 0 ≤ max (-(2 * (h' / 2)) - 0.54) 0 := max_le_max (by linarith) le_rfl
    have := mul_le_mul_of_nonneg_left (show 0.38 + 0.95 * max (-(2 * (h / 2))) 0 + 1.60 * max (-(2 * (h / 2)) - 0.54) 0
      ≤ 0.38 + 0.95 * max (-(2 * (h' / 2))) 0 + 1.60 * max (-(2 * (h' / 2)) - 0.54) 0 by linarith) b0.le
    linarith
  have K0 : 0 ≤ r9Kb b h' := by
    unfold r9Kb r9Lb
    have m1 : max (-(2 * (h' / 2))) 0 ≤ 1.06 := max_le (by linarith) (by norm_num)
    have m2 : max (-(2 * (h' / 2)) - 0.54) 0 ≤ 0.52 := max_le (by linarith) (by norm_num)
    have b3 : b ≤ 1/3 := by linarith
    have := mul_le_mul_of_nonneg_left (show 0.38 + 0.95 * max (-(2 * (h' / 2))) 0 + 1.60 * max (-(2 * (h' / 2)) - 0.54) 0
      ≤ 2.22 by linarith) b0.le
    have := pow_le_pow_left₀ b0.le b3 2
    linarith
  have Gb : 0 < Gamma (2 - b) := Gamma_pos_of_pos (by linarith)
  have P1 : q * r9tau a b q w ≤ P := by
    have := mul_le_mul_of_nonneg_left tau q0.le
    rwa [mul_div_cancel₀ _ q0.ne'] at this
  have tau0 : 0 ≤ q * r9tau a b q w := mul_nonneg q0.le (T0.trans (le_max_left _ _))
  have key : r9Kb b h' * (q * r9tau a b q w) / Gamma (2 - b) ≤ r9Kb b h * P / Gamma (2 - b) :=
    div_le_div_of_nonneg_right (mul_le_mul Kmono P1 tau0 (K0.trans Kmono)) Gb.le
  linarith
end
end Smol1
