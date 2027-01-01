import Pos.R4
/-! R5 scalar lemmas: `0.45 ≤ a ≤ 0.55`, `b ≥ 0.15`, `a - b ≥ 0.20` (PAPER.md 1396-1548). -/
open MeasureTheory Set Filter Topology Real Bio.smoluchowski_self_similar_uniqueness
namespace Smol1
noncomputable section

/-- `c - D w / v + S (1.03 + .55 v) w² / v > 0` -/
lemma r5_disc {c D Dm v S w : ℝ} (v0 : 0 < v) (S0 : 0 < S) (w0 : 0 ≤ w) (h : D ≤ Dm)
    (k : Dm ^ 2 < 4 * S * (1.03 + 0.55 * v) * v * c) : 0 < c - D * w / v + S * (1.03 + 0.55 * v) * w ^ 2 / v := by
  have e : c - D * w / v + S * (1.03 + 0.55 * v) * w ^ 2 / v
      = (c * v - D * w + S * (1.03 + 0.55 * v) * w ^ 2) / v := by field_simp
  rw [e]; refine div_pos ?_ v0
  have p : 0 < S * (1.03 + 0.55 * v) := mul_pos S0 (by linarith)
  have m := mul_le_mul_of_nonneg_right h w0
  have q := sq_nonneg (2 * (S * (1.03 + 0.55 * v)) * w - Dm)
  have key : 0 < 4 * (S * (1.03 + 0.55 * v)) * (c * v - Dm * w + S * (1.03 + 0.55 * v) * w ^ 2) := by
    have i : 4 * (S * (1.03 + 0.55 * v)) * (c * v - Dm * w + S * (1.03 + 0.55 * v) * w ^ 2)
        = (2 * (S * (1.03 + 0.55 * v)) * w - Dm) ^ 2 + (4 * S * (1.03 + 0.55 * v) * v * c - Dm ^ 2) := by ring
    linarith only [i, q, k]
  have := pos_of_mul_pos_right key (by linarith only [p])
  linarith only [this, m]

/-- the case `Dm = H S` with `v ≥ vl` -/
lemma r5_H {c D H v vl S w : ℝ} (v0 : 0 < vl) (hv : vl ≤ v) (S0 : 0 < S) (w0 : 0 ≤ w) (h : D ≤ H * S)
    (k : H ^ 2 * S < 4 * (1.03 + 0.55 * vl) * vl * c) : 0 < c - D * w / v + S * (1.03 + 0.55 * v) * w ^ 2 / v := by
  refine r5_disc (v0.trans_le hv) S0 w0 h ?_
  have c0 : 0 < c := by
    by_contra hc
    have := mul_nonpos_of_nonneg_of_nonpos (show 0 ≤ 4 * (1.03 + 0.55 * vl) * vl from
      mul_nonneg (by linarith) v0.le) (not_lt.1 hc)
    linarith only [this, k, mul_nonneg (sq_nonneg H) S0.le]
  have m : (1.03 + 0.55 * vl) * vl ≤ (1.03 + 0.55 * v) * v :=
    mul_le_mul (by linarith) hv v0.le (by linarith)
  have m2 := mul_le_mul_of_nonneg_right m c0.le
  have := mul_lt_mul_of_pos_left (show H ^ 2 * S < 4 * ((1.03 + 0.55 * v) * v * c) by linarith only [k, m2]) S0
  nlinarith only [this]

/-- the second expression after dividing: `ν = 1` and `ν = 1.671 - 1.342 S` -/
lemma r5_second {S w e v Rl : ℝ} {i : Bool} (S0 : 0 < S) (S1 : S < 0.49) (w0 : 0 ≤ w) (w1 : w ≤ 1) (e0 : 0 ≤ e) (e1 : e ≤ 0.2)
    (ev : v = min (0.42 + S) 0.78)
    (R0 : 0 ≤ Rl) (R1 : S ≤ 0.3 → 0.25 * (0.2 + e) - 0.3 * S ≤ Rl) (R2 : S ≤ 0.22 → 0.3 * (0.2 + e) - 0.36 * S ≤ Rl)
    (R3 : S ≤ 0.1 → 0.45 * (2 * (0.2 + e) - 3 * S) ≤ Rl) :
    let ν : ℝ := if i then 1.671 - 1.342 * S else 1
    let T : ℝ := if i then -0.11875 + 0.956 * e - 0.0671 * S else 0.049 + 0.285 * e
    0 < 0.55 * S + Rl - T - ((ν + 1.1 * S) * v - 0.65075 - 0.8 * e - 0.0515 * S) * w / v
      + S * (1.03 + 0.55 * v) * w ^ 2 / v := by
  intro ν T
  have v42 : 0.42 ≤ v := by rw [ev]; exact le_min (by linarith) (by norm_num)
  have v0 : 0 < v := by linarith only [v42]
  obtain ⟨s, hs⟩ : ∃ s, s = e / 0.2 := ⟨_, rfl⟩
  have s0 : 0 ≤ s := by rw [hs]; exact div_nonneg e0 (by norm_num)
  have s1 : s ≤ 1 := by rw [hs, div_le_one (by norm_num)]; exact e1
  have es : e = 0.2 * s := by rw [hs]; ring
  -- affine in `e`
  have comb : ∀ c0 c1 D0 q : ℝ, 0 < c0 - D0 * w / v + q → 0 < c1 - (D0 - 0.16) * w / v + q →
      0 < (1 - s) * c0 + s * c1 - (D0 - 0.8 * e) * w / v + q := by
    intro c0 c1 D0 q p0 p1
    have i' : (1 - s) * c0 + s * c1 - (D0 - 0.8 * e) * w / v + q
        = (1 - s) * (c0 - D0 * w / v + q) + s * (c1 - (D0 - 0.16) * w / v + q) := by rw [es]; ring
    rw [i']
    rcases eq_or_lt_of_le s1 with h | h
    · rw [h]; simpa using p1
    · exact add_pos_of_pos_of_nonneg (mul_pos (by linarith) p0) (mul_nonneg s0 p1.le)
  have lo : S ≤ 0.36 → v = 0.42 + S := fun h => by rw [ev]; exact min_eq_left (by linarith)
  have hi : 0.36 ≤ S → v = 0.78 := fun h => by rw [ev]; exact min_eq_right (by linarith)
  have vge : ∀ y : ℝ, y ≤ S → y ≤ 0.36 → 0.42 + y ≤ v := fun y h h' => by
    rw [ev]; exact le_min (by linarith) (by linarith)
  cases i
  · simp only [ν, T, Bool.false_eq_true, if_false]
    obtain ⟨D0, hD⟩ : ∃ x, x = (1 + 1.1 * S) * v - 0.65075 - 0.0515 * S := ⟨_, rfl⟩
    have eD : (1 + 1.1 * S) * v - 0.65075 - 0.8 * e - 0.0515 * S = D0 - 0.8 * e := by rw [hD]; ring
    rw [eD]
    have low : ∀ H : ℝ, S ≤ 0.36 → -0.23075 + 1.4105 * S + 1.1 * S ^ 2 ≤ H * S → D0 ≤ H * S := fun H h k => by
      rw [hD, lo h]; refine le_trans (le_of_eq (by ring)) k
    have high : ∀ H : ℝ, 0.36 ≤ S → 0.12925 + 0.8065 * S ≤ H * S → D0 ≤ H * S := fun H h k => by
      rw [hD, hi h]; refine le_trans (le_of_eq (by ring)) k
    rcases le_or_gt S 0.22 with h | h
    · have R := R2 h
      have D : D0 ≤ 0.605 * S := low _ (by linarith) (by
        nlinarith only [mul_le_mul_of_nonneg_left h S0.le, h])
      have k := comb (0.55 * S + (0.06 - 0.36 * S) - 0.049) (0.55 * S + (0.12 - 0.36 * S) - 0.106) D0
        (S * (1.03 + 0.55 * v) * w ^ 2 / v)
        (r5_H (vl := 0.42) (by norm_num) v42 S0 w0 D (by linarith only [S0, h]))
        (r5_H (H := 0.605) (vl := 0.42) (by norm_num) v42 S0 w0 (by linarith only [D]) (by linarith only [S0, h]))
      have i' : (1 - s) * (0.55 * S + (0.06 - 0.36 * S) - 0.049) + s * (0.55 * S + (0.12 - 0.36 * S) - 0.106)
          ≤ 0.55 * S + Rl - (0.049 + 0.285 * e) := by
        have e' : (1 - s) * (0.55 * S + (0.06 - 0.36 * S) - 0.049) + s * (0.55 * S + (0.12 - 0.36 * S) - 0.106)
            = 0.55 * S + (0.3 * (0.2 + e) - 0.36 * S) - (0.049 + 0.285 * e) := by rw [es]; ring
        linarith only [e', R]
      linarith only [k, i']
    have fin : 0 < (1 - s) * (0.55 * S - 0.049) + s * (0.55 * S - 0.106) - (D0 - 0.8 * e) * w / v
        + S * (1.03 + 0.55 * v) * w ^ 2 / v → 0 < 0.55 * S + Rl - (0.049 + 0.285 * e) - (D0 - 0.8 * e) * w / v
        + S * (1.03 + 0.55 * v) * w ^ 2 / v := fun k => by
      have e' : (1 - s) * (0.55 * S - 0.049) + s * (0.55 * S - 0.106) = 0.55 * S - (0.049 + 0.285 * e) := by
        rw [es]; ring
      linarith only [k, e', R0]
    refine fin (comb _ _ _ _ ?_ ?_)
    all_goals rcases le_or_gt S 0.3 with h' | h'
    · have V := vge 0.22 h.le (by norm_num)
      refine r5_H (H := 0.972) (vl := 0.64) (by norm_num) (by linarith only [V]) S0 w0 (low _ (by linarith) ?_)
        (by linarith only [h, h'])
      nlinarith only [mul_le_mul_of_nonneg_left h' S0.le, h']
    · have V := vge 0.3 h'.le (by norm_num)
      rcases le_total S 0.36 with h2 | h2
      · refine r5_H (H := 1.167) (vl := 0.72) (by norm_num) (by linarith only [V]) S0 w0 (low _ h2 ?_)
          (by linarith only [h', S1])
        nlinarith only [mul_le_mul_of_nonneg_left h2 S0.le, h']
      · exact r5_H (H := 1.167) (vl := 0.72) (by norm_num) (by linarith only [V]) S0 w0 (high _ h2
          (by linarith only [h2])) (by linarith only [h', S1])
    · have V := vge 0.22 h.le (by norm_num)
      have D : D0 - 0.16 ≤ 0.44 * S := by
        have := low (0.44 + 0.16 / S) (by linarith) (by
          rw [add_mul, div_mul_cancel₀ _ S0.ne']
          nlinarith only [mul_le_mul_of_nonneg_left h' S0.le, h'])
        rw [add_mul, div_mul_cancel₀ _ S0.ne'] at this
        linarith only [this]
      exact r5_H (vl := 0.64) (by norm_num) (by linarith only [V]) S0 w0 D (by linarith only [h, h'])
    · have V := vge 0.3 h'.le (by norm_num)
      have D : D0 - 0.16 ≤ 0.841 * S := by
        rcases le_total S 0.36 with h2 | h2
        · rw [hD, lo h2]
          nlinarith only [mul_le_mul_of_nonneg_left h2 S0.le, h', h2]
        · rw [hD, hi h2]; linarith only [h2]
      exact r5_H (vl := 0.72) (by norm_num) (by linarith only [V]) S0 w0 D (by linarith only [h', S1])
  · simp only [ν, T, if_true]
    obtain ⟨D0, hD⟩ : ∃ x, x = (1.671 - 1.342 * S + 1.1 * S) * v - 0.65075 - 0.0515 * S := ⟨_, rfl⟩
    have eD : (1.671 - 1.342 * S + 1.1 * S) * v - 0.65075 - 0.8 * e - 0.0515 * S = D0 - 0.8 * e := by rw [hD]; ring
    rw [eD]
    have low : S ≤ 0.36 → D0 = 0.05107 + 1.51786 * S - 0.242 * S ^ 2 := fun h => by rw [hD, lo h]; ring
    have high : 0.36 ≤ S → D0 = 0.65263 - 0.24026 * S := fun h => by rw [hD, hi h]; ring
    have fin : ∀ c0 c1 : ℝ, (1 - s) * c0 + s * c1 ≤ 0.55 * S + Rl - (-0.11875 + 0.956 * e - 0.0671 * S) →
        0 < c0 - D0 * w / v + S * (1.03 + 0.55 * v) * w ^ 2 / v →
        0 < c1 - (D0 - 0.16) * w / v + S * (1.03 + 0.55 * v) * w ^ 2 / v →
        0 < 0.55 * S + Rl - (-0.11875 + 0.956 * e - 0.0671 * S) - (D0 - 0.8 * e) * w / v
          + S * (1.03 + 0.55 * v) * w ^ 2 / v := fun c0 c1 le p0 p1 => by
      have k := comb c0 c1 D0 (S * (1.03 + 0.55 * v) * w ^ 2 / v) p0 p1
      linarith only [k, le]
    rcases le_or_gt S 0.1 with h | h
    · have R := R3 h
      have ev' : v = 0.42 + S := lo (by linarith)
      refine fin (0.55 * S + (0.18 - 1.35 * S) + 0.11875 + 0.0671 * S)
        (0.55 * S + (0.36 - 1.35 * S) - 0.07245 + 0.0671 * S) (le_of_eq_of_le (by rw [es]; ring :
          _ = 0.55 * S + 0.45 * (2 * (0.2 + e) - 3 * S) - (-0.11875 + 0.956 * e - 0.0671 * S))
          (by linarith only [R])) ?_ ?_
      · have D : D0 ≤ 0.05107 + 1.518 * S := by
          rw [low (by linarith)]; linarith only [S0, sq_nonneg S]
        have k := r5_H (c := 0.55 * S + (0.18 - 1.35 * S) + 0.11875 + 0.0671 * S - 0.05107 / v) (H := 1.518)
          (D := D0 - 0.05107) (vl := 0.42) (S := S) (w := w) (v := v) (by norm_num) v42 S0 w0 (by linarith only [D]) (by
            have q2 : 0.05107 / v ≤ 0.1216 - 0.23 * S := by
              rw [div_le_iff₀ v0, ev']
              nlinarith only [mul_le_mul_of_nonneg_left h S0.le, S0]
            linarith only [q2, h, S0])
        have q3 : 0.05107 * w / v ≤ 0.05107 / v :=
          div_le_div_of_nonneg_right (by linarith only [w1]) v0.le
        have i' : (D0 - 0.05107) * w / v = D0 * w / v - 0.05107 * w / v := by ring
        linarith only [k, q3, i']
      · have D : D0 - 0.16 ≤ 0.926 * S := by
          rw [low (by linarith)]; nlinarith only [sq_nonneg S, S0, h]
        exact r5_H (vl := 0.42) (by norm_num) v42 S0 w0 D (by linarith only [h, S0])
    rcases le_or_gt S 0.3 with h' | h'
    · have R := R1 h'
      have ev' : v = 0.42 + S := lo (by linarith)
      have D : D0 ≤ 0.0511 + 1.518 * S := by
        rw [low (by linarith)]; linarith only [S0, sq_nonneg S]
      refine fin (0.55 * S + (0.05 - 0.3 * S) + 0.11875 + 0.0671 * S)
        (0.55 * S + (0.1 - 0.3 * S) - 0.07245 + 0.0671 * S) (le_of_eq_of_le (by rw [es]; ring :
          _ = 0.55 * S + (0.25 * (0.2 + e) - 0.3 * S) - (-0.11875 + 0.956 * e - 0.0671 * S))
          (by linarith only [R])) ?_ ?_
      · refine r5_disc v0 S0 w0 D ?_
        rw [ev']
        have p := mul_nonneg (sub_nonneg.2 h.le) (sub_nonneg.2 h')
        nlinarith only [p, h, h', mul_nonneg p S0.le, mul_nonneg (mul_nonneg S0.le S0.le) S0.le]
      · rcases le_or_gt S 0.2 with h2 | h2
        · have D : D0 - 0.16 ≤ 0.926 * S := by
            rw [low (by linarith)]
            nlinarith only [mul_nonneg (sub_nonneg.2 h2) (show 0 ≤ 0.54346 - 0.242 * S by linarith only [h2])]
          exact r5_H (vl := 0.42) (by norm_num) v42 S0 w0 D (by linarith only [h2, S0, h])
        · have D : D0 - 0.16 ≤ 1.13 * S := by
            rw [low (by linarith)]; nlinarith only [h', mul_le_mul_of_nonneg_left h2.le S0.le]
          have V := vge 0.2 h2.le (by norm_num)
          exact r5_H (vl := 0.62) (by norm_num) (by linarith only [V]) S0 w0 D (by linarith only [h2, h'])
    · have V := vge 0.3 h'.le (by norm_num)
      refine fin (0.55 * S + 0.11875 + 0.0671 * S) (0.55 * S - 0.07245 + 0.0671 * S)
        (le_of_eq_of_le (by rw [es]; ring : _ = 0.55 * S + 0 - (-0.11875 + 0.956 * e - 0.0671 * S))
          (by linarith only [R0])) ?_ ?_
      all_goals rcases le_total S 0.36 with h2 | h2
      · refine r5_disc (Dm := 0.0511 + 1.518 * S) v0 S0 w0 (by rw [low h2]; linarith only [S0, sq_nonneg S]) ?_
        rw [lo h2]
        have p := mul_nonneg (sub_nonneg.2 h'.le) (sub_nonneg.2 h2)
        nlinarith only [p, h', h2, mul_nonneg p S0.le, mul_nonneg (mul_nonneg S0.le S0.le) S0.le]
      · refine r5_disc (Dm := 0.65263 - 0.24026 * S) v0 S0 w0 (high h2).le ?_
        rw [hi h2]
        nlinarith only [h2, S1]
      · have D : D0 - 0.16 ≤ 1.13 * S := by
          rw [low h2]; nlinarith only [mul_le_mul_of_nonneg_left h2 S0.le, h2, h', sq_nonneg S]
        exact r5_H (vl := 0.72) (by norm_num) (by linarith only [V]) S0 w0 D (by linarith only [h', S1])
      · have D : D0 - 0.16 ≤ 1.13 * S := by rw [high h2]; linarith only [h2]
        exact r5_H (vl := 0.72) (by norm_num) (by linarith only [V]) S0 w0 D (by linarith only [h', S1])

/-- both expressions of (7) -/
lemma r5_first {S e v Rl : ℝ} {i : Bool} (S0 : 0 < S) (S1 : S < 0.49) (e0 : 0 ≤ e) (e1 : e ≤ 0.2)
    (ev : v = min (0.42 + S) 0.78)
    (R0 : 0 ≤ Rl) (R1 : S ≤ 0.3 → 0.25 * (0.2 + e) - 0.3 * S ≤ Rl) (R2 : S ≤ 0.22 → 0.3 * (0.2 + e) - 0.36 * S ≤ Rl) :
    let ν : ℝ := if i then 1.671 - 1.342 * S else 1
    let T : ℝ := if i then -0.11875 + 0.956 * e - 0.0671 * S else 0.049 + 0.285 * e
    0 ≤ 0.934 + 0.8 * e - ν * v ∧ T < 1.08 * S * (0.934 + 0.8 * e - ν * v) + Rl := by
  intro ν T
  have v1 : v ≤ 0.42 + S := by rw [ev]; exact min_le_left _ _
  have v2 : v ≤ 0.78 := by rw [ev]; exact min_le_right _ _
  have v0 : 0 < v := by rw [ev]; exact lt_min (by linarith) (by norm_num)
  cases i
  · simp only [ν, T, Bool.false_eq_true, if_false, one_mul]
    refine ⟨by linarith only [v2, e0], ?_⟩
    have m1 := mul_le_mul_of_nonneg_left v1 S0.le
    have m2 := mul_le_mul_of_nonneg_left v2 S0.le
    have eS := mul_nonneg S0.le e0
    rcases le_or_gt S 0.22 with h | h
    · have R := R2 h
      have := mul_le_mul_of_nonneg_left h S0.le
      nlinarith only [R, m1, eS, this, h, e0, S0]
    rcases le_total S 0.36 with h' | h'
    · have := mul_nonneg (sub_nonneg.2 h.le) (sub_nonneg.2 h')
      have f0 : 0 < 1.08 * S * (0.514 - S) - 0.049 := by nlinarith only [this]
      have f1 : 0 < 1.08 * S * (0.674 - S) - 0.106 := by nlinarith only [this]
      have m3 := mul_nonneg f0.le (show 0 ≤ 0.2 - e by linarith only [e1])
      have m4 := mul_nonneg f1.le e0
      have k : 0 < 1.08 * S * (0.514 + 0.8 * e - S) - 0.049 - 0.285 * e := by
        have i' : 0.2 * (1.08 * S * (0.514 + 0.8 * e - S) - 0.049 - 0.285 * e)
            = (1.08 * S * (0.514 - S) - 0.049) * (0.2 - e) + (1.08 * S * (0.674 - S) - 0.106) * e := by ring
        rcases eq_or_lt_of_le e0 with z | z
        · rw [← z]; linarith only [f0]
        · linarith only [i', m3, mul_pos f1 z]
      linarith only [R0, m1, k]
    · have := mul_le_mul_of_nonneg_right h' e0
      nlinarith only [R0, m2, this, h', e0]
  · simp only [ν, T, if_true]
    have key : (1.671 - 1.342 * S) * v ≤ 0.927 := by
      have c : 0 ≤ 1.671 - 1.342 * S := by linarith only [S1]
      rcases le_total S 0.36 with h | h
      · refine (mul_le_mul_of_nonneg_left v1 c).trans ?_
        nlinarith only [mul_nonneg (sub_nonneg.2 h) (show 0 ≤ 0.465 - S by linarith only [h])]
      · refine (mul_le_mul_of_nonneg_left v2 c).trans ?_
        linarith only [h]
    have pos : 0 ≤ 0.934 + 0.8 * e - (1.671 - 1.342 * S) * v := by linarith only [key, e0]
    refine ⟨pos, ?_⟩
    have m := mul_le_mul_of_nonneg_left (show 0.007 + 0.8 * e ≤ 0.934 + 0.8 * e - (1.671 - 1.342 * S) * v by
      linarith only [key]) (show 0 ≤ 1.08 * S by linarith only [S0])
    rcases le_or_gt S 0.3 with h | h
    · have R := R1 h
      have := mul_le_mul_of_nonneg_right h e0
      have i' : 1.08 * S * (0.007 + 0.8 * e) - (-0.11875 + 0.956 * e - 0.0671 * S) + (0.25 * (0.2 + e) - 0.3 * S)
          = 0.16875 - 0.22534 * S - e * (0.706 - 0.864 * S) := by ring
      have k := mul_le_mul_of_nonneg_right e1 (show 0 ≤ 0.706 - 0.864 * S by linarith only [h])
      linarith only [m, R, i', k, h, S0]
    · have := mul_le_mul_of_nonneg_right (show 0.3 ≤ S from h.le) e0
      have i' : 1.08 * S * (0.007 + 0.8 * e) - (-0.11875 + 0.956 * e - 0.0671 * S)
          = 0.11875 + 0.07466 * S - e * (0.956 - 0.864 * S) := by ring
      have k := mul_le_mul_of_nonneg_right e1 (show 0 ≤ 0.956 - 0.864 * S by linarith only [S1])
      linarith only [m, i', k, h, S1, R0]

/-- the sign, from `R`, the profile bounds `X ≤ τ`, `g τ`, and both channels -/
lemma r5_sign {S e w v Rl M Rc τ g z X F : ℝ} (S0 : 0 < S) (S1 : S < 0.49) (w0 : 0 ≤ w) (w1 : w < 1)
    (e0 : 0 ≤ e) (e1 : e ≤ 0.2) (ev : v = min (0.42 + S) 0.78) (hRl : Rl = M * (1 / S - 0.671 - 0.515 * X))
    (R0 : 0 ≤ Rl) (R1 : S ≤ 0.3 → 0.25 * (0.2 + e) - 0.3 * S ≤ Rl) (R2 : S ≤ 0.22 → 0.3 * (0.2 + e) - 0.36 * S ≤ Rl)
    (R3 : S ≤ 0.1 → 0.45 * (2 * (0.2 + e) - 3 * S) ≤ Rl) (M0 : 0 ≤ M) (M1 : M ≤ 0.16)
    (ez : z = 0.55 - (0.1 + 2 * w) * S) (tau0 : 0 ≤ τ) (X0 : w / v ≤ X) (X1 : 1.08 * S ≤ X) (Xt : X ≤ τ)
    (gt : 1.08 * S * (1 - w) ^ 2 ≤ g * τ) (Rc1 : 0.934 + 0.8 * e - 0.515 * max (z + M - g) 0 ≤ Rc)
    (hF : M / S - 0.671 * M - w - (0.049 + 0.285 * e) + Rc * τ ≤ F ∨
      M / S - 0.671 * M - (1.671 - 1.342 * S) * w - (-0.11875 + 0.956 * e - 0.0671 * S) + Rc * τ ≤ F) : 0 < F := by
  have v0 : 0 < v := by rw [ev]; exact lt_min (by linarith) (by norm_num)
  have key : ∀ i : Bool, 0 < M / S - 0.671 * M - (if i then 1.671 - 1.342 * S else 1) * w
      - (if i then -0.11875 + 0.956 * e - 0.0671 * S else 0.049 + 0.285 * e) + Rc * τ := by
    intro i
    obtain ⟨ν, hν⟩ : ∃ x : ℝ, x = if i then 1.671 - 1.342 * S else 1 := ⟨_, rfl⟩
    obtain ⟨T, hT⟩ : ∃ x : ℝ, x = if i then -0.11875 + 0.956 * e - 0.0671 * S else 0.049 + 0.285 * e := ⟨_, rfl⟩
    rw [← hν, ← hT]
    have eR : M / S - 0.671 * M = Rl + 0.515 * M * X := by rw [hRl]; ring
    have X00 : 0 ≤ X := le_trans (by linarith only [S0]) X1
    rcases le_total (z + M - g) 0 with h | h
    · rw [max_eq_right h, mul_zero, sub_zero] at Rc1
      have f := r5_first (i := i) S0 S1 e0 e1 ev R0 R1 R2
      simp only at f
      rw [← hν, ← hT] at f
      have m1 := mul_le_mul_of_nonneg_right Rc1 tau0
      have m2 := mul_le_mul_of_nonneg_left Xt (show 0 ≤ 0.934 + 0.8 * e by linarith only [e0])
      have m3 := mul_le_mul_of_nonneg_left X1 f.1
      have m4 : ν * w ≤ ν * v * X := by
        have ν0 : 0 ≤ ν := by
          rw [hν]; cases i <;> simp only [Bool.false_eq_true, if_false, if_true] <;> linarith only [S1]
        rw [mul_assoc]
        refine mul_le_mul_of_nonneg_left ?_ ν0
        have := (div_le_iff₀ v0).1 X0
        linarith only [this]
      have m5 := mul_nonneg (mul_nonneg M0 X00) (show (0:ℝ) ≤ 0.515 by norm_num)
      linarith only [eR, m1, m2, m3, m4, m5, f.2]
    · rw [max_eq_left h] at Rc1
      have s := r5_second (i := i) S0 S1 w0 w1.le e0 e1 ev R0 R1 R2 R3
      simp only at s
      rw [← hν, ← hT] at s
      have m1 := mul_le_mul_of_nonneg_right Rc1 tau0
      have c0 : 0 ≤ 0.934 + 0.8 * e - 0.515 * z := by
        have : z ≤ 0.55 := by
          have := mul_nonneg (show 0 ≤ 0.1 + 2 * w by linarith only [w0]) S0.le
          linarith only [this, ez]
        linarith only [this, e0]
      have cM : 0 ≤ 0.934 + 0.8 * e - 0.515 * (z + M) := by
        have : z ≤ 0.55 := by
          have := mul_nonneg (show 0 ≤ 0.1 + 2 * w by linarith only [w0]) S0.le
          linarith only [this, ez]
        linarith only [this, e0, M1]
      have m2 := mul_le_mul_of_nonneg_left Xt cM
      have m3 := mul_le_mul_of_nonneg_left X0 c0
      have m4 := mul_le_mul_of_nonneg_left gt (show (0:ℝ) ≤ 0.515 by norm_num)
      have m5 := mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ 0.0062) S0.le) (sq_nonneg (1 - w))
      have i' : (0.934 + 0.8 * e - 0.515 * z) * (w / v) + 0.55 * S * (1 - w) ^ 2 - ν * w - T + Rl
          = 0.55 * S + Rl - T - ((ν + 1.1 * S) * v - 0.65075 - 0.8 * e - 0.0515 * S) * w / v
            + S * (1.03 + 0.55 * v) * w ^ 2 / v := by
        have := v0.ne'
        rw [ez]; field_simp; ring
      linarith only [eR, m1, m2, m3, m4, m5, i', s]
  rcases hF with h | h
  · have k := key false
    simp only [Bool.false_eq_true, if_false, one_mul] at k
    linarith only [k, h]
  · have k := key true
    simp only [if_true] at k
    linarith only [k, h]
end
end Smol1
