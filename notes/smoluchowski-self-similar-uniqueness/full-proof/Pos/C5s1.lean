import Pos.C5a
/-! C5, small `b`: the correction and the inequality (7). -/
open MeasureTheory Set Filter Topology Real Bio.smoluchowski_self_similar_uniqueness
namespace Smol1
noncomputable section

def c5_const (k : ℝ) : Corr where
  B := fun _ => k
  β := fun _ => 0
  K := ∅
  Bb := |k|
  cK := countable_empty
  bB := fun _ => le_rfl
  lip := fun x y => by
    rw [sub_self, abs_zero]; exact mul_nonneg (abs_nonneg _) (abs_nonneg _)
  mβ := measurable_const
  bβ := fun _ => by rw [abs_zero]; exact abs_nonneg _
  dB := fun y _ => hasDerivAt_const y k

def c5_corr (τ : ℝ) : Corr :=
  Corr.add (Corr.ramp (0.16 * τ) (log 0.08 - 1) (log 0.08 + 1) (by linarith only)) (c5_const (-(0.16 * τ * log 0.08)))

lemma c5_B (τ y : ℝ) : (c5_corr τ).B y = τ * (0.16 * max (-1) (min 1 (y - log 0.08))) := by
  have e : max (-1) (min 1 (y - log 0.08)) = max (log 0.08 - 1) (min (log 0.08 + 1) y) - log 0.08 := by
    rw [← max_sub_sub_right, ← min_sub_sub_right]; congr 1
    · ring
    · congr 1; ring
  rw [e]
  show 0.16 * τ * max (log 0.08 - 1) (min (log 0.08 + 1) y) + -(0.16 * τ * log 0.08) = _
  ring

lemma c5_beta (τ y : ℝ) : (c5_corr τ).β y
    = if log 0.08 - 1 < y ∧ y < log 0.08 + 1 then 0.16 * τ else 0 := by
  show (if _ then _ else _) + (0:ℝ) = _
  rw [add_zero]

lemma c5_cosh {x : ℝ} (h : |x| ≤ 0.16) : exp x + exp (-x) - 2 ≤ 1.003 * x ^ 2 ∧ 0 ≤ exp x + exp (-x) - 2 := by
  have h1 : |x| ≤ 1 := h.trans (by norm_num)
  have a := (abs_le.1 (exp_bound h1 (n := 4) (by norm_num))).2
  have b := (abs_le.1 (exp_bound (x := -x) (by rwa [abs_neg]) (n := 4) (by norm_num))).2
  rw [abs_neg] at b
  norm_num [Finset.sum_range_succ, Nat.factorial] at a b
  have x2 : x ^ 2 ≤ 0.0256 := by
    have := pow_le_pow_left₀ (abs_nonneg x) h 2
    rw [sq_abs] at this
    exact this.trans (by norm_num)
  have x4 : |x| ^ 4 = x ^ 2 * x ^ 2 := by
    rw [show (4:ℕ) = 2 * 2 by norm_num, pow_mul, sq_abs, sq (x ^ 2)]
  have k := mul_le_mul_of_nonneg_left x2 (sq_nonneg x)
  constructor
  · have n : (-x) ^ 2 = x ^ 2 := by ring
    have m : (-x) ^ 3 = -x ^ 3 := by ring
    linarith only [a, b, x4, k, sq_nonneg x, n, m]
  · have p := add_one_le_exp (x / 2)
    have e : exp x + exp (-x) - 2 = (exp (x / 2) - exp (-(x / 2))) ^ 2 := by
      have s : ∀ z : ℝ, exp z ^ 2 = exp (2 * z) := fun z => by rw [sq, ← exp_add, two_mul]
      have c : exp (x / 2) * exp (-(x / 2)) = 1 := by rw [← exp_add, add_neg_cancel, exp_zero]
      rw [sub_sq, s, s, mul_assoc, c, show 2 * (x / 2) = x by ring, show 2 * -(x / 2) = -x by ring]; ring
    rw [e]; exact sq_nonneg _

lemma c5_Plt {P w b X c : ℝ} (hP : P * (2 * P) ^ (b / (1 - b)) ≤ w) (b0 : 0 < b) (b2 : b ≤ 0.08) (X0 : 0 < X)
    (X1 : 2 * X ≤ 1) (c0 : 0 ≤ c) (hc : c ^ 23 ≤ (2 * X) ^ 2) (hw : w < X * c) : P < X := by
  by_contra h
  have h' := not_lt.1 h
  have e0 : 0 ≤ b / (1 - b) := div_nonneg b0.le (by linarith only [b2])
  have e1 : b / (1 - b) ≤ 2 / 23 := by
    rw [div_le_iff₀ (by linarith only [b2])]; linarith only [b2]
  have c1 : c ≤ (2 * X) ^ (2 / 23 : ℝ) :=
    c80_rpow_lb 2 23 (by linarith only [X0]) (by norm_num) (by norm_num) hc
  have c2 := rpow_le_rpow_of_exponent_ge (show 0 < 2 * X by linarith only [X0]) X1 e1
  have c3 : (2 * X) ^ (b / (1 - b)) ≤ (2 * P) ^ (b / (1 - b)) :=
    rpow_le_rpow (by linarith only [X0]) (by linarith only [h']) e0
  have m := mul_le_mul h' (c1.trans (c2.trans c3)) c0 (X0.le.trans h')
  linarith only [m, hP, hw]

lemma c5_clip {P s : ℝ} (P0 : 0 < P) (s0 : 0 ≤ s) (h1 : 0.08 ≤ P * exp s) (h2 : P ≤ 0.08 * exp s) :
    (0.16 * max (-1) (min 1 (log P - log 0.08))) ^ 2 ≤ (0.16 * s) ^ 2 := by
  have u : log P - log 0.08 ≤ s := by
    have := log_le_log P0 h2
    rw [log_mul (by norm_num) (exp_pos _).ne', log_exp] at this
    linarith only [this]
  have l : -s ≤ log P - log 0.08 := by
    have := log_le_log (by norm_num) h1
    rw [log_mul P0.ne' (exp_pos _).ne', log_exp] at this
    linarith only [this]
  have a : max (-1) (min 1 (log P - log 0.08)) ≤ s :=
    max_le (by linarith only [s0]) ((min_le_right _ _).trans u)
  have b : -s ≤ max (-1) (min 1 (log P - log 0.08)) := by
    rcases le_total 1 s with c | c
    · exact le_trans (by linarith only [c]) (le_max_left _ _)
    · exact le_trans (le_min (by linarith only [c, s0]) l) (le_max_right _ _)
  exact sq_le_sq' (by linarith only [b]) (by linarith only [a])

/-- the endpoint `b = 0` of (7), for the data at `b` -/
lemma c5_E0 {a b P q u w M F0 I : ℝ} (A : Adm a b P q u w M) (al : 0.80 ≤ a) (au : a ≤ 0.82) (b0 : 0 < b)
    (b2 : b ≤ 0.08) (ql : 0.35 ≤ q) (qu : q ≤ 0.424) (q1 : q ≤ 0.41 * (0.91 + w))
    (q2 : q ≤ 0.394 * (0.88 + 2 * w)) (q3 : q ≤ 0.358 * (0.85 + 5 * w)) (hP : 0.899 * w ≤ P)
    (hF : F0 = 0.16 * max (-1) (min 1 (log P - log 0.08)))
    (hI : log 0.08 - 1 < log P → log P < log 0.08 + 1 → I = 1) (I0 : 0 ≤ I) :
    1.08 * q * F0 ^ 2 < 0.46125 + 0.5625 * w - 1.281 * q + 0.044 * I * (1 - u) := by
  have w0 := A.w0
  have u1 := A.u1
  have P0 := A.P0
  have q0 := A.Q0
  have F2 : F0 ^ 2 ≤ 0.0256 := by
    have c1 : -1 ≤ max (-1) (min 1 (log P - log 0.08)) := le_max_left _ _
    have c2 : max (-1) (min 1 (log P - log 0.08)) ≤ 1 := max_le (by norm_num) (min_le_left _ _)
    have := sq_le_sq' c1 c2
    rw [hF, mul_pow]; linarith only [this]
  have cost : ∀ K : ℝ, F0 ^ 2 ≤ K → 1.08 * q * F0 ^ 2 ≤ 1.08 * 0.424 * K := by
    intro K hK
    exact mul_le_mul (mul_le_mul_of_nonneg_left qu (by norm_num)) hK (sq_nonneg _) (by norm_num)
  have g0 : 0 ≤ 0.044 * I * (1 - u) := mul_nonneg (mul_nonneg (by norm_num) I0) (by linarith only [u1])
  rcases le_or_gt w 0.033 with c1 | c1
  · have := cost _ F2
    linarith only [this, g0, q3, c1]
  rcases le_or_gt 0.168 w with c2 | c2
  · have := cost _ F2
    linarith only [this, g0, qu, c2]
  have P19 : P < 0.19 := c5_Plt (c := 0.919) A.Pw b0 b2 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by linarith only [c2])
  have e1 := Real.exp_one_gt_d9
  have I1 : I = 1 := by
    have Pl : 0.029667 ≤ P := by linarith only [hP, c1]
    refine hI ?_ ?_
    · have h : 0.08 < P * exp 1 := by
        have := mul_le_mul Pl e1.le (by norm_num) P0.le
        linarith only [this]
      have := log_lt_log (by norm_num) h
      rw [log_mul P0.ne' (exp_pos _).ne', log_exp] at this
      linarith only [this]
    · have h : P < 0.08 * exp 1 := by linarith only [P19, e1]
      have := log_lt_log P0 h
      rw [log_mul (by norm_num) (exp_pos _).ne', log_exp] at this
      linarith only [this]
  have Mb : max 1 M ^ b ≤ 1.11 := by
    have M3 := (M_34 A b0 (by linarith only [au, b2]) al (by linarith only [au]) qu).1
    refine (rpow_le_rpow (le_trans zero_le_one (le_max_left _ _)) (max_le (by norm_num) M3) b0.le).trans ?_
    refine (rpow_le_rpow_of_exponent_le (by norm_num) b2).trans ?_
    exact c80_rpow_ub 2 25 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have Mn := (M_34 A b0 (by linarith only [au, b2]) al (by linarith only [au]) qu).2.1
  have R0 : 0.376 * (1 - w) ≤ 1 - u := c4_R A ql Mn (by norm_num) (by norm_num)
  have PM : P * max 1 M ^ b ≤ 0.211 := by
    have := mul_le_mul P19.le Mb (rpow_nonneg (le_trans zero_le_one (le_max_left _ _)) _) (by norm_num)
    linarith only [this]
  have M1 := c4_M A R0 PM c2.le (by norm_num) (by norm_num)
  norm_num at M1
  have M2 : M ≤ 1.045 := by linarith only [M1]
  have Mn2 : M ^ (1 - a) ≤ 1.017 := by
    refine (rpow_le_rpow A.M0.le M2 (by linarith only [au])).trans ?_
    refine (rpow_le_rpow_of_exponent_le (by norm_num) (show 1 - a ≤ 0.2 by linarith only [al])).trans ?_
    exact c80_rpow_ub 1 5 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have R : 0.524 * (1 - w) ≤ 1 - u := c4_R A ql Mn2 (by norm_num) (by norm_num)
  have g : 0.435 ≤ 1 - u := by linarith only [R, c2]
  rw [I1, mul_one]
  have low : ∀ s : ℝ, 0 ≤ s → ∀ x : ℝ, 0 < x → 0.08 ≤ x * exp s → x ≤ P → 0.08 ≤ P * exp s :=
    fun s _ x _ h h' => h.trans (mul_le_mul_of_nonneg_right h' (exp_pos _).le)
  rcases le_or_gt w 0.05 with c3 | c3
  · have := cost _ F2
    linarith only [this, g, q2, c3]
  rcases le_or_gt w 0.10 with c4 | c4
  · have E : (1.78:ℝ) ≤ exp 0.58 := c80_exp_le (by norm_num) (by norm_num [Finset.sum_range_succ, Nat.factorial])
    have P1 : P < 0.14 := c5_Plt (c := 0.895) A.Pw b0 b2 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by linarith only [c4])
    have F := c5_clip (s := 0.58) P0 (by norm_num) (low 0.58 (by norm_num) 0.04495 (by norm_num)
      (by linarith only [E]) (by linarith only [hP, c3])) (by linarith only [P1, E])
    rw [← hF] at F
    have := cost _ F
    linarith only [this, g, q1, c3]
  rcases le_or_gt w 0.14 with c5 | c5
  · have E : (1.954:ℝ) ≤ exp 0.67 := c80_exp_le (by norm_num) (by norm_num [Finset.sum_range_succ, Nat.factorial])
    have P1 : P < 0.156 := c5_Plt (c := 0.9036) A.Pw b0 b2 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by linarith only [c5])
    have F := c5_clip (s := 0.67) P0 (by norm_num) (low 0.67 (by norm_num) 0.0899 (by norm_num)
      (by linarith only [E]) (by linarith only [hP, c4])) (by linarith only [P1, E])
    rw [← hF] at F
    have := cost _ F
    linarith only [this, g, q1, c4]
  · have := cost _ F2
    linarith only [this, g, qu, c5]

end
end Smol1
