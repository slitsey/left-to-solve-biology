import Pos.C7b
/-! C7: substitution of an upper bound on the height (6)(7), and the lower end `w ≤ .06` (PAPER.md 4228-4262). -/
open MeasureTheory Set Filter Topology Real Bio.smoluchowski_self_similar_uniqueness
namespace Smol1
noncomputable section

def c7_N (v : ℝ) : ℝ := if v ≤ 1 then v ^ (0.15 : ℝ) else 1 + 0.20 * (v - 1)
def c7_V (p0 W x : ℝ) : ℝ := 1 + p0 - (1 - 2 * W - p0) * x
def c7_U (p0 W x : ℝ) : ℝ := x * c7_N (c7_V p0 W x) / (1 + x)

/-- the inequality (5) -/
def c7_Five (P q u w : ℝ) : Prop :=
  0.81 * q * c7_L P ^ 2 < 0.4658 + 0.548 * w - 1.333 * q + 0.275 * c7_r P * (1 - u - 0.09)

/-- (6) -/
lemma c7_qU {a b P q u w M p0 W : ℝ} (pt : Pt a b P q u w M) (al : 0.82 ≤ a) (au : a ≤ 0.85) (b0 : 0 < b)
    (b2 : b ≤ 0.09) (hP : P ≤ p0) (hW : w ≤ W) (p30 : p0 ≤ 0.30) :
    q ≤ c7_U p0 W ((1 - u) / (1 - w)) := by
  have A := pt.adm
  have q0 := A.Q0
  have w1 : 0 < 1 - w := by linarith only [A.wu, A.u1]
  obtain ⟨R, hR⟩ : ∃ x, x = (1 - u) / (1 - w) := ⟨_, rfl⟩
  obtain ⟨T1, T2, T3, T4⟩ := c67_T pt al au b0 (by linarith only [b2])
  rw [← hR] at T1 T2 T4 ⊢
  have R0 : 0 < R := by rw [hR]; exact div_pos (by linarith only [A.u1]) w1
  have n0 : 0 ≤ 1 - a := by linarith only [au]
  have n1 : 1 - a ≤ 1 := by linarith only [al]
  have key : M ^ (1 - a) ≤ c7_N (c7_V p0 W R) := by
    obtain ⟨X, hX⟩ : ∃ x, x = max 1 M ^ b := ⟨_, rfl⟩
    rw [← hX] at T1
    have X0 : 0 ≤ X := by rw [hX]; exact rpow_nonneg (le_trans zero_le_one (le_max_left _ _)) _
    have p00 : 0 ≤ p0 := A.P0.le.trans hP
    have hM : M ≤ c7_V p0 W R + p0 * (1 + R) * (X - 1) := by
      have h1 := mul_le_mul_of_nonneg_right hP X0
      have h2 := mul_le_mul_of_nonneg_left (show 1 + P * X - 2 * (1 - w) ≤ p0 * X - 1 + 2 * W by
        linarith only [h1, hW]) R0.le
      unfold c7_V; linarith only [T1, h1, h2]
    rcases le_or_gt M 1 with M1 | M1
    · have X1 : X = 1 := by rw [hX, max_eq_left M1, one_rpow]
      have MV : M ≤ c7_V p0 W R := by rw [X1] at hM; linarith only [hM]
      unfold c7_N
      split_ifs with h
      · exact (rpow_le_rpow_of_exponent_ge A.M0 M1 (show (0.15:ℝ) ≤ 1 - a by linarith only [au])).trans
          (rpow_le_rpow A.M0.le MV (by norm_num))
      · have := rpow_le_one A.M0.le M1 n0
        linarith only [this, not_le.1 h]
    · have bern : ∀ p : ℝ, 0 ≤ p → p ≤ 1 → M ^ p ≤ 1 + p * (M - 1) := by
        intro p h1 h2
        have := rpow_one_add_le_one_add_mul_self (s := M - 1) (by linarith only [M1]) h1 h2
        rwa [show 1 + (M - 1) = M by ring] at this
      have X1 : X ≤ 1 + b * (M - 1) := by
        rw [hX, max_eq_right M1.le]; exact bern b b0.le (by linarith only [b2])
      have pR : p0 * (1 + R) ≤ 0.60 :=
        (mul_le_mul p30 (show 1 + R ≤ 2 by linarith only [T2]) (by linarith only [R0]) (by norm_num)).trans
          (by norm_num)
      have pR0 : 0 ≤ p0 * (1 + R) := mul_nonneg p00 (by linarith only [R0])
      have M10 : 0 ≤ M - 1 := by linarith only [M1]
      have s1 : p0 * (1 + R) * (X - 1) ≤ 0.054 * (M - 1) := by
        have h1 := mul_le_mul_of_nonneg_left (show X - 1 ≤ b * (M - 1) by linarith only [X1]) pR0
        have h2 := mul_le_mul pR b2 b0.le (by norm_num : (0:ℝ) ≤ 0.60)
        have h3 := mul_le_mul_of_nonneg_right h2 M10
        linarith only [h1, h3]
      have MV : 0.946 * (M - 1) ≤ c7_V p0 W R - 1 := by linarith only [hM, s1]
      have V1 : 1 < c7_V p0 W R := by linarith only [MV, M1]
      unfold c7_N
      rw [if_neg (not_le.2 V1)]
      have h := bern (1 - a) n0 n1
      have h' := mul_le_mul_of_nonneg_right (show 1 - a ≤ 0.18 by linarith only [al]) M10
      linarith only [h, h', MV, V1]
  rw [div_le_iff₀ T3] at T4
  unfold c7_U
  rw [le_div_iff₀ (by linarith only [R0])]
  have := mul_le_mul_of_nonneg_left key R0.le
  linarith only [T4, this]

/-- `U' > .05` on both smooth pieces -/
lemma c7_Upiece {p0 W x y : ℝ} (C0 : 0 ≤ 1 - 2 * W - p0) (C1 : 1 - 2 * W - p0 ≤ 1) (x0 : 0 ≤ x) (xy : x ≤ y)
    (y1 : y ≤ 0.84) (V36 : 0.36 ≤ c7_V p0 W y)
    (side : c7_V p0 W x ≤ 1 ∨ 1 ≤ c7_V p0 W y) :
    0.05 * (y - x) ≤ c7_U p0 W y - c7_U p0 W x := by
  obtain ⟨C, hC⟩ : ∃ c, c = 1 - 2 * W - p0 := ⟨_, rfl⟩
  rw [← hC] at C0 C1
  obtain ⟨vx, hvx⟩ : ∃ c, c = c7_V p0 W x := ⟨_, rfl⟩
  obtain ⟨vy, hvy⟩ : ∃ c, c = c7_V p0 W y := ⟨_, rfl⟩
  have dv : vx - vy = C * (y - x) := by rw [hvx, hvy, hC]; unfold c7_V; ring
  rw [← hvy] at V36
  rw [← hvx, ← hvy] at side
  have y0 : 0 ≤ y := x0.trans xy
  have yx : 0 ≤ y - x := by linarith only [xy]
  have vv : vy ≤ vx := by
    have := mul_nonneg C0 yx
    linarith only [this, dv]
  -- the two facts about `N`
  have N85 : 0.85 ≤ c7_N vy := by
    unfold c7_N
    split_ifs with h
    · refine le_trans ?_ (rpow_le_rpow (by norm_num) V36 (by norm_num))
      exact c80_rpow_lb 3 20 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    · linarith only [not_le.1 h]
  have slope : c7_N vx - c7_N vy ≤ 0.36 * (C * (y - x)) := by
    rw [← dv]
    have d0 : 0 ≤ vx - vy := by linarith only [vv]
    rcases side with h | h
    · have hy1 : vy ≤ 1 := vv.trans h
      have vy0 : 0 < vy := by linarith only [V36]
      have vx0 : 0 < vx := vy0.trans_le vv
      unfold c7_N
      rw [if_pos h, if_pos hy1]
      have bern : (vx / vy) ^ (0.15:ℝ) ≤ 1 + 0.15 * (vx / vy - 1) := by
        have := rpow_one_add_le_one_add_mul_self (s := vx / vy - 1) (p := 0.15)
          (by have := div_pos vx0 vy0; linarith only [this]) (by norm_num) (by norm_num)
        rwa [show 1 + (vx / vy - 1) = vx / vy by ring] at this
      have e : vx ^ (0.15:ℝ) = vy ^ (0.15:ℝ) * (vx / vy) ^ (0.15:ℝ) := by
        rw [div_rpow vx0.le vy0.le]
        have := (rpow_pos_of_pos vy0 0.15).ne'
        field_simp
      have m := mul_le_mul_of_nonneg_left bern (rpow_pos_of_pos vy0 0.15).le
      have k : vy ^ (0.15:ℝ) / vy ≤ 2.4 := by
        rw [div_le_iff₀ vy0]
        have e2 : vy = vy ^ (0.15:ℝ) * vy ^ (0.85:ℝ) := by
          rw [← rpow_add vy0, show (0.15:ℝ) + 0.85 = 1 by norm_num, rpow_one]
        have l : (1/2.4 : ℝ) ≤ vy ^ (0.85:ℝ) := by
          refine le_trans ?_ (rpow_le_rpow (by norm_num) V36 (by norm_num))
          exact c80_rpow_lb 17 20 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        have := mul_le_mul_of_nonneg_left l (rpow_pos_of_pos vy0 0.15).le
        linarith only [this, e2]
      have k2 := mul_le_mul_of_nonneg_right k d0
      have e3 : vy ^ (0.15:ℝ) * (1 + 0.15 * (vx / vy - 1))
          = vy ^ (0.15:ℝ) + 0.15 * (vy ^ (0.15:ℝ) / vy * (vx - vy)) := by
        have := vy0.ne'
        field_simp
      rw [e]
      linarith only [m, k2, e3, d0]
    · have hx1 : 1 ≤ vx := h.trans vv
      have key : ∀ v : ℝ, 1 ≤ v → c7_N v = 1 + 0.20 * (v - 1) := by
        intro v hv
        unfold c7_N
        split_ifs with c
        · rw [le_antisymm c hv, one_rpow]; ring
        · rfl
      rw [key vx hx1, key vy h]
      linarith only [d0]
  have Cd : C * (y - x) ≤ y - x := mul_le_of_le_one_left yx C1
  have slope' : c7_N vx - c7_N vy ≤ 0.36 * (y - x) := by linarith only [slope, Cd]
  have xk : x / (1 + x) ≤ 0.457 := by
    rw [div_le_iff₀ (by linarith only [x0])]; linarith only [xy, y1]
  have xk0 : 0 ≤ x / (1 + x) := div_nonneg x0 (by linarith only [x0])
  have den : (1 + x) * (1 + y) ≤ 1.84 * 1.84 :=
    mul_le_mul (by linarith only [xy, y1]) (by linarith only [y1]) (by linarith only [y0]) (by norm_num)
  have dif : y / (1 + y) - x / (1 + x) = (y - x) / ((1 + x) * (1 + y)) := by
    have : (1 + x) ≠ 0 := by linarith only [x0]
    have : (1 + y) ≠ 0 := by linarith only [y0]
    field_simp; ring
  have d2 : (y - x) / (1.84 * 1.84) ≤ y / (1 + y) - x / (1 + x) := by
    rw [dif]
    exact div_le_div_of_nonneg_left yx (mul_pos (by linarith only [x0]) (by linarith only [y0])) den
  have e : c7_U p0 W y - c7_U p0 W x
      = c7_N vy * (y / (1 + y) - x / (1 + x)) - x / (1 + x) * (c7_N vx - c7_N vy) := by
    unfold c7_U; rw [← hvx, ← hvy]; ring
  have t1 := mul_le_mul N85 d2 (div_nonneg yx (by norm_num)) (by linarith only [N85])
  have t2 := mul_le_mul_of_nonneg_left slope' xk0
  have t3 := mul_le_mul_of_nonneg_right xk (mul_nonneg (by norm_num : (0:ℝ) ≤ 0.36) yx)
  rw [e]
  have t4 : c7_N vy * (y / (1 + y) - x / (1 + x)) - x / (1 + x) * (c7_N vx - c7_N vy)
      ≥ 0.85 * ((y - x) / (1.84 * 1.84)) - 0.457 * (0.36 * (y - x)) :=
    sub_le_sub t1 (t2.trans t3)
  refine le_trans ?_ t4
  have n : (0.05:ℝ) ≤ 0.85 / (1.84 * 1.84) - 0.457 * 0.36 := by norm_num
  refine (mul_le_mul_of_nonneg_right n yx).trans (le_of_eq ?_)
  ring

lemma c7_Umono {p0 W x y : ℝ} (C0 : 0 ≤ 1 - 2 * W - p0) (C1 : 1 - 2 * W - p0 ≤ 1) (x0 : 0 ≤ x) (xy : x ≤ y)
    (y1 : y ≤ 0.84) (V36 : 0.36 ≤ c7_V p0 W y) : 0.05 * (y - x) ≤ c7_U p0 W y - c7_U p0 W x := by
  rcases le_or_gt (c7_V p0 W x) 1 with h | h
  · exact c7_Upiece C0 C1 x0 xy y1 V36 (Or.inl h)
  rcases le_or_gt 1 (c7_V p0 W y) with h' | h'
  · exact c7_Upiece C0 C1 x0 xy y1 V36 (Or.inr h')
  have C00 : 0 < 1 - 2 * W - p0 := by
    rcases eq_or_lt_of_le C0 with e | e
    · unfold c7_V at h h'; rw [← e] at h h'; linarith only [h, h']
    · exact e
  obtain ⟨z, hz⟩ : ∃ z, z = p0 / (1 - 2 * W - p0) := ⟨_, rfl⟩
  have Vz : c7_V p0 W z = 1 := by
    unfold c7_V; rw [hz, mul_div_cancel₀ _ C00.ne']; ring
  have xz : x ≤ z := by
    rw [hz, le_div_iff₀ C00]; unfold c7_V at h; linarith only [h]
  have zy : z ≤ y := by
    rw [hz, div_le_iff₀ C00]; unfold c7_V at h'; linarith only [h']
  have a := c7_Upiece C0 C1 x0 xz (zy.trans y1) (by rw [Vz]; norm_num) (Or.inr Vz.ge)
  have b := c7_Upiece C0 C1 (x0.trans xz) zy y1 V36 (Or.inl Vz.le)
  linarith only [a, b]

/-- (7): the substitution `q = Z`, `g = (1-W) R₀` -/
lemma c7_subst {a b P q u w M p0 W R0 Z K rm : ℝ} (pt : Pt a b P q u w M) (al : 0.82 ≤ a) (au : a ≤ 0.85)
    (b0 : 0 < b) (b2 : b ≤ 0.09) (hP : P ≤ p0) (hW : w ≤ W) (p30 : p0 ≤ 0.30) (C0 : 0 ≤ 1 - 2 * W - p0)
    (R00 : 0 ≤ R0) (R01 : R0 ≤ 0.84) (V36 : 0.36 ≤ c7_V p0 W R0) (qZ : q ≤ Z) (UZ : c7_U p0 W R0 ≤ Z)
    (hL : c7_L P ^ 2 ≤ K) (rm0 : 0 ≤ rm) (hr : rm ≤ c7_r P) (gp : 0.09 ≤ (1 - W) * R0)
    (main : 0 < 0.4658 + 0.548 * w - Z * (1.333 + 0.81 * K) + 0.275 * rm * ((1 - W) * R0 - 0.09)) :
    c7_Five P q u w := by
  have A := pt.adm
  have q0 := A.Q0
  have w1 : 0 < 1 - w := by linarith only [A.wu, A.u1]
  have w0 := A.w0
  have p00 : 0 ≤ p0 := A.P0.le.trans hP
  have W0 : 0 ≤ W := w0.le.trans hW
  have W1 : W ≤ 1 := by linarith only [C0, p00]
  have qU := c7_qU pt al au b0 b2 hP hW p30
  obtain ⟨R, hR⟩ : ∃ x, x = (1 - u) / (1 - w) := ⟨_, rfl⟩
  rw [← hR] at qU
  have R0' : 0 ≤ R := by rw [hR]; exact div_nonneg (by linarith only [A.u1]) w1.le
  have eg : 1 - u = R * (1 - w) := by rw [hR]; field_simp
  obtain ⟨e, e0, qe, Re⟩ : ∃ e : ℝ, 0 ≤ e ∧ q ≤ Z - 0.05 * e ∧ R0 - e ≤ R := by
    rcases le_or_gt R0 R with h | h
    · exact ⟨0, le_rfl, by linarith only [qZ], by linarith only [h]⟩
    · refine ⟨R0 - R, by linarith only [h], ?_, by linarith only []⟩
      have := c7_Umono C0 (by linarith only [W0, p00]) R0' h.le R01 V36
      linarith only [this, qU, UZ]
  obtain ⟨r0, r1⟩ := c7_r_bd P
  have g1 : (R0 - e) * (1 - W) ≤ 1 - u := by
    rw [eg]
    exact (mul_le_mul_of_nonneg_right Re (by linarith only [W1])).trans
      (mul_le_mul_of_nonneg_left (by linarith only [hW]) R0')
  have g2 : (1 - W) * R0 - 0.09 - e ≤ 1 - u - 0.09 := by
    have := mul_nonneg e0 W0
    linarith only [g1, this]
  have g3 := mul_le_mul_of_nonneg_left g2 r0
  have g4 := mul_le_mul_of_nonneg_right r1 e0
  have g5 := mul_le_mul_of_nonneg_right hr (sub_nonneg.2 gp)
  have s1 : q * (1.333 + 0.81 * c7_L P ^ 2) ≤ (Z - 0.05 * e) * (1.333 + 0.81 * c7_L P ^ 2) :=
    mul_le_mul_of_nonneg_right qe (by linarith only [sq_nonneg (c7_L P)])
  have Ze : 0 ≤ Z - 0.05 * e := q0.le.trans qe
  have s2 := mul_le_mul_of_nonneg_left (show 1.333 + 0.81 * c7_L P ^ 2 ≤ 1.333 + 0.81 * K by linarith only [hL]) Ze
  have s3 := mul_nonneg e0 (sq_nonneg (c7_L P))
  have s4 : 0 ≤ K := (sq_nonneg _).trans hL
  have s5 := mul_nonneg e0 s4
  unfold c7_Five
  linarith only [s1, s2, g3, g4, g5, main, s5, e0]

/-! ## facts on the data -/
/-- `P ≥ .87 w` -/
lemma c7_P87 {a b P q u w M : ℝ} (pt : Pt a b P q u w M) (al : 0.82 ≤ a) (au : a ≤ 0.85) (b0 : 0 < b)
    (b2 : b ≤ 0.09) (ql : 0.29 ≤ q) : 0.87 * w ≤ P := by
  have A := pt.adm
  have a0 : 0 < a := by linarith only [al]
  have q0 := A.Q0
  refine le_trans ?_ (P_ge A b0 a0)
  rw [mul_comm]
  refine mul_le_mul_of_nonneg_left ?_ A.w0.le
  have ba : b / a ≤ 0.11 := by rw [div_le_iff₀ a0]; linarith only [al, b2]
  have r1 : (0.87:ℝ) ≤ 0.29 ^ (0.11 : ℝ) :=
    c80_rpow_lb 11 100 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have r2 : (0.29:ℝ) ^ (0.11 : ℝ) ≤ 0.29 ^ (b / a) := rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num) ba
  have r3 : (0.29:ℝ) ^ (b / a) ≤ q ^ (b / a) := rpow_le_rpow (by norm_num) ql (div_pos b0 a0).le
  exact r1.trans (r2.trans r3)

/-- `P ≤ W (2W)^{-.09}` for `w ≤ W < .50` -/
lemma c7_Pup {a b P q u w M W p0 : ℝ} (pt : Pt a b P q u w M) (al : 0.82 ≤ a) (au : a ≤ 0.85) (b0 : 0 < b)
    (b2 : b ≤ 0.09) (hW : w ≤ W) (W5 : W < 0.50) (hp : W * (2 * W) ^ (-(0.09 : ℝ)) ≤ p0) : P ≤ p0 := by
  have A := pt.adm
  have w0 := A.w0
  have W0 : 0 < W := w0.trans_le hW
  have h1 := (c67_Pw pt al au b0 (by linarith only [b2])).2
  rw [div_le_iff₀ w0] at h1
  have h2 : (2 * w) ^ (-b) ≤ (2 * w) ^ (-(0.09 : ℝ)) :=
    rpow_le_rpow_of_exponent_ge (by linarith only [w0]) (by linarith only [hW, W5]) (neg_le_neg b2)
  have e : ∀ x : ℝ, 0 < x → (2 * x) ^ (-(0.09:ℝ)) * x = 2 ^ (-(0.09:ℝ)) * x ^ (0.91 : ℝ) := by
    intro x x0
    rw [mul_rpow (by norm_num) x0.le, mul_assoc]
    congr 1
    nth_rewrite 2 [← rpow_one x]
    rw [← rpow_add x0]; norm_num
  have h3 : (2 * w) ^ (-(0.09:ℝ)) * w ≤ (2 * W) ^ (-(0.09:ℝ)) * W := by
    rw [e w w0, e W W0]
    exact mul_le_mul_of_nonneg_left (rpow_le_rpow w0.le hW (by norm_num)) (rpow_nonneg (by norm_num) _)
  refine h1.trans ((mul_le_mul_of_nonneg_right h2 w0.le).trans (h3.trans ?_))
  rwa [mul_comm]

/-- a numerical upper bound for `W (2W)^{-.09}` -/
lemma c7_pnum {W p0 c : ℝ} (W0 : 0 < W) (c0 : 0 ≤ c) (h : 1 ≤ c ^ 100 * (2 * W) ^ 9) (hc : W * c ≤ p0) :
    W * (2 * W) ^ (-(0.09 : ℝ)) ≤ p0 := by
  refine le_trans (mul_le_mul_of_nonneg_left ?_ W0.le) hc
  have t0 : 0 < 2 * W := by linarith only [W0]
  rw [rpow_neg t0.le]
  have k : c⁻¹ ≤ (2 * W) ^ (0.09 : ℝ) := by
    have c00 : 0 < c := by
      rcases eq_or_lt_of_le c0 with e | e
      · rw [← e, zero_pow (by norm_num), zero_mul] at h; linarith only [h]
      · exact e
    refine c80_rpow_lb 9 100 t0.le (by norm_num) (by norm_num) ?_
    rw [inv_pow, inv_le_iff_one_le_mul₀ (pow_pos c00 _), mul_comm]
    exact h
  have c00 : 0 < c := by
    rcases eq_or_lt_of_le c0 with e | e
    · rw [← e, zero_pow (by norm_num), zero_mul] at h; linarith only [h]
    · exact e
  exact inv_le_of_inv_le₀ c00 k

/-- the derivative term is nonnegative: on the support of `r`, `g > .09` -/
lemma c7_g {a b P q u w M : ℝ} (pt : Pt a b P q u w M) (al : 0.82 ≤ a) (au : a ≤ 0.85) (b0 : 0 < b)
    (b2 : b ≤ 0.09) (ql : 0.29 ≤ q) (h : c7_r P ≠ 0) : 0.09 < 1 - u := by
  have A := pt.adm
  have hP := (c7_r_supp A.P0 h).2
  have h87 := c7_P87 pt al au b0 b2 ql
  have w33 : w ≤ 0.33 := by linarith only [hP, h87]
  have Mn := (c67_M pt al au b0 (by linarith only [b2])).2.1
  have R : 0.29 * (1 - w) ≤ 1 - u := c4_R A ql Mn (by norm_num) (by norm_num)
  linarith only [R, w33]

lemma c7_gain_nn {a b P q u w M : ℝ} (pt : Pt a b P q u w M) (al : 0.82 ≤ a) (au : a ≤ 0.85) (b0 : 0 < b)
    (b2 : b ≤ 0.09) (ql : 0.29 ≤ q) : 0 ≤ 0.275 * c7_r P * (1 - u - 0.09) := by
  rcases eq_or_ne (c7_r P) 0 with h | h
  · rw [h]; simp
  · have g := c7_g pt al au b0 b2 ql h
    exact mul_nonneg (mul_nonneg (by norm_num) (c7_r_bd P).1) (by linarith only [g])

/-! ## The lower end -/
/-- `Z(w) = .4204 (w/.15)^{.15} e^{.15-w}` -/
def c7_Z (w : ℝ) : ℝ := 0.4204 * (w / 0.15) ^ (0.15 : ℝ) * exp (0.15 - w)

lemma c7_Z_pos {w : ℝ} (w0 : 0 < w) : 0 < c7_Z w :=
  mul_pos (mul_pos (by norm_num) (rpow_pos_of_pos (div_pos w0 (by norm_num)) _)) (exp_pos _)

lemma c7_Z_tang {w0 w : ℝ} (w00 : 0 < w0) (w01 : w0 ≤ 0.15) (hw : 0 < w) :
    c7_Z w ≤ c7_Z w0 * (1 + (0.15 / w0 - 1) * (w - w0)) := by
  have T := c4_tang (α := 0.15) w00 w01 (by norm_num) hw
  have e : c7_Z w = c7_Z w0 * ((w / w0) ^ (0.15:ℝ) * exp (w0 - w)) := by
    unfold c7_Z
    have e1 : (w / 0.15) ^ (0.15:ℝ) = (w0 / 0.15) ^ (0.15:ℝ) * (w / w0) ^ (0.15:ℝ) := by
      rw [← mul_rpow (div_nonneg w00.le (by norm_num)) (div_nonneg hw.le w00.le)]
      congr 1
      have := w00.ne'
      field_simp
    have e2 : exp (0.15 - w) = exp (0.15 - w0) * exp (w0 - w) := by rw [← exp_add]; congr 1; ring
    rw [e1, e2]; ring
  rw [e]
  exact mul_le_mul_of_nonneg_left T (c7_Z_pos w00).le

lemma c7_Z_mono {v w : ℝ} (v0 : 0 < v) (vw : v ≤ w) (w1 : w ≤ 0.15) : c7_Z v ≤ c7_Z w := by
  have w0 : 0 < w := v0.trans_le vw
  refine (c7_Z_tang w0 w1 v0).trans (mul_le_of_le_one_right (c7_Z_pos w0).le ?_)
  have h : 0 ≤ 0.15 / w - 1 := by
    rw [le_sub_iff_add_le, zero_add, le_div_iff₀ w0, one_mul]; exact w1
  have := mul_nonpos_of_nonneg_of_nonpos h (show v - w ≤ 0 by linarith only [vw])
  linarith only [this]

lemma c7_Z_ub {w c ex V : ℝ} (w0 : 0 < w) (hc : (w / 0.15) ^ 3 ≤ c ^ 20) (c0 : 0 ≤ c) (hex : exp (0.15 - w) ≤ ex)
    (hV : 0.4204 * c * ex ≤ V) : c7_Z w ≤ V := by
  have h := c80_rpow_ub (x := w / 0.15) (e := 0.15) (c := c) 3 20 (div_nonneg w0.le (by norm_num)) c0 (by norm_num)
    (by norm_num) hc
  refine le_trans ?_ hV
  unfold c7_Z
  exact mul_le_mul (mul_le_mul_of_nonneg_left h (by norm_num)) hex (exp_pos _).le (mul_nonneg (by norm_num) c0)

lemma c7_Z_lb {w c ex V : ℝ} (w0 : 0 < w) (hc : c ^ 20 ≤ (w / 0.15) ^ 3) (c0 : 0 ≤ c) (x0 : 0 ≤ 0.15 - w)
    (hex : ex ≤ ∑ i ∈ Finset.range 9, (0.15 - w) ^ i / i.factorial) (ex0 : 0 ≤ ex)
    (hV : V ≤ 0.4204 * c * ex) : V ≤ c7_Z w := by
  have h := c80_rpow_lb (x := w / 0.15) (e := 0.15) (c := c) 3 20 (div_nonneg w0.le (by norm_num)) (by norm_num)
    (by norm_num) hc
  refine le_trans hV ?_
  unfold c7_Z
  exact mul_le_mul (mul_le_mul_of_nonneg_left h (by norm_num)) (c80_exp_le x0 hex) ex0
    (mul_nonneg (by norm_num) (rpow_nonneg (div_nonneg w0.le (by norm_num)) _))

/-- `w ≤ .007` -/
lemma c7_bot {a b P q u w M : ℝ} (pt : Pt a b P q u w M) (al : 0.82 ≤ a) (au : a ≤ 0.85) (b0 : 0 < b)
    (b2 : b ≤ 0.09) (ql : 0.29 ≤ q) (w7 : w ≤ 0.007) : c7_Five P q u w := by
  have A := pt.adm
  have w0 := A.w0
  have q0 := A.Q0
  have hq : q ≤ c7_Z w := c67_q15 pt al au (by linarith only [w7])
  have t := c7_Z_tang (w0 := 0.007) (by norm_num) (by norm_num) w0
  obtain ⟨V, hV⟩ : ∃ x, x = c7_Z 0.007 := ⟨_, rfl⟩
  rw [← hV] at t
  have V0 : 0 < V := hV ▸ c7_Z_pos (by norm_num)
  have V7 : V ≤ 0.307 := by
    rw [hV]
    refine c7_Z_ub (c := 0.6316) (ex := 1.1538) (by norm_num) (by norm_num) (by norm_num) ?_ (by norm_num)
    exact c4_exp (by norm_num) (by norm_num) (by norm_num [Finset.sum_range_succ, Nat.factorial])
  have k : 0.15 / 0.007 - 1 = (143/7 : ℝ) := by norm_num
  rw [k] at t
  have qt := hq.trans t
  have f0 : 0 ≤ 1 + (143/7) * (w - 0.007) := by
    by_contra h
    have := mul_neg_of_pos_of_neg V0 (not_le.1 h)
    linarith only [this, qt, q0]
  have q1 : q ≤ 0.307 * (1 + (143/7) * (w - 0.007)) := qt.trans (mul_le_mul_of_nonneg_right V7 f0)
  have L := c7_L_abs P
  have L2 : c7_L P ^ 2 ≤ 0.48 ^ 2 := by
    have := pow_le_pow_left₀ (abs_nonneg _) L 2
    rwa [sq_abs] at this
  have g := c7_gain_nn pt al au b0 b2 ql
  have m := mul_le_mul_of_nonneg_left L2 (mul_nonneg (by norm_num : (0:ℝ) ≤ 0.81) q0.le)
  unfold c7_Five
  linarith only [q1, m, g, w7]

/-- `.007 ≤ w ≤ .06`: `r ≥ .125` -/
lemma c7_lowP {a b P q u w M : ℝ} (pt : Pt a b P q u w M) (al : 0.82 ≤ a) (au : a ≤ 0.85) (b0 : 0 < b)
    (b2 : b ≤ 0.09) (ql : 0.29 ≤ q) (w7 : 0.007 ≤ w) (w6 : w ≤ 0.06) : 0.006 ≤ P ∧ P ≤ 0.073 := by
  have h := c7_P87 pt al au b0 b2 ql
  refine ⟨by linarith only [h, w7], c7_Pup pt al au b0 b2 w6 (by norm_num) ?_⟩
  exact c7_pnum (c := 1.2104) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

/-- `.011 ≤ w ≤ .06`, `q < .32` -/
lemma c7_lowq {a b P q u w M : ℝ} (pt : Pt a b P q u w M) (al : 0.82 ≤ a) (au : a ≤ 0.85) (b0 : 0 < b)
    (b2 : b ≤ 0.09) (ql : 0.29 ≤ q) (qu : q < 0.32) (w1 : 0.011 ≤ w) (w6 : w ≤ 0.06) : c7_Five P q u w := by
  have A := pt.adm
  have w0 := A.w0
  have q0 := A.Q0
  have h87 := c7_P87 pt al au b0 b2 ql
  obtain ⟨Pl, Pu⟩ := c7_lowP pt al au b0 b2 ql (by linarith only [w1]) w6
  have r := c7_r125 Pl (by linarith only [Pu])
  have Mn := (c67_M pt al au b0 (by linarith only [b2])).2.1
  have R : 0.29 * (1 - w) ≤ 1 - u := c4_R A ql Mn (by norm_num) (by norm_num)
  have g : 0.27 ≤ 1 - u := by linarith only [R, w6]
  have P957 : 0.00957 ≤ P := by linarith only [h87, w1]
  have L1 : -0.417 ≤ c7_L P := by
    refine le_trans ?_ (c7_L_mono (by norm_num) P957)
    rw [c7_L_low (by norm_num) (by norm_num)]
    have h1 := c7_log_ge (x := 0.031 / 0.072) (c := 0.8432) (S := 2.3226) (by norm_num) (by norm_num)
      (by norm_num [Finset.sum_range_succ, Nat.factorial]) (by norm_num)
    have h2 := c7_log_ge (x := 0.013 / 0.031) (c := 0.8691) (S := 2.3847) (by norm_num) (by norm_num)
      (by norm_num [Finset.sum_range_succ, Nat.factorial]) (by norm_num)
    have h3 := c7_log_ge (x := 0.00957 / 0.013) (c := 0.3064) (S := 1.3585) (by norm_num) (by norm_num)
      (by norm_num [Finset.sum_range_succ, Nat.factorial]) (by norm_num)
    linarith only [h1, h2, h3]
  have L2 : c7_L P ≤ 0.417 := by
    refine (c7_L_mono A.P0 Pu).trans ?_
    rw [c7_L_top (by norm_num) (by norm_num)]
    have := log_le_sub_one_of_pos (show (0:ℝ) < 0.073 / 0.072 by norm_num)
    linarith only [this]
  have Ls : c7_L P ^ 2 ≤ 0.417 ^ 2 := sq_le_sq' (by linarith only [L1]) L2
  have m := mul_le_mul qu.le Ls (sq_nonneg _) (by norm_num)
  have gr := mul_le_mul r (show 0.18 ≤ 1 - u - 0.09 by linarith only [g]) (by norm_num)
    (c7_r_bd P).1
  unfold c7_Five
  linarith only [m, gr, w1, qu]

/-- `.011 ≤ w ≤ .06`, `q ≥ .32`: `P ≥ .945 w` -/
lemma c7_P945 {a b P q u w M : ℝ} (pt : Pt a b P q u w M) (al : 0.82 ≤ a) (au : a ≤ 0.85) (b0 : 0 < b)
    (b2 : b ≤ 0.09) (ql : 0.32 ≤ q) (w1 : 0.011 ≤ w) (w6 : w ≤ 0.06) : 0.945 * w ≤ P := by
  have A := pt.adm
  have a0 : 0 < a := by linarith only [al]
  have w0 := A.w0
  have q0 := A.Q0
  have u0 : 0 < u := lt_of_lt_of_le A.w0 A.wu
  have Pu := (c7_lowP pt al au b0 b2 (by linarith only [ql]) (by linarith only [w1]) w6).2
  obtain ⟨M3, Mn, Mb, Mb'⟩ := c67_M pt al au b0 (by linarith only [b2])
  have m0 : 0 ≤ max 1 M ^ b := rpow_nonneg (le_trans zero_le_one (le_max_left _ _)) _
  have R1 : 0.33 * (1 - w) ≤ 1 - u := c4_R A ql Mn (by norm_num) (by norm_num)
  have c1 : P * max 1 M ^ b ≤ 0.097 :=
    (mul_le_mul Pu Mb'.le m0 (by norm_num)).trans (by norm_num)
  have h1 := c4_M A R1 c1 w6 (by norm_num) (by norm_num)
  have M1 : M ≤ 1 := by norm_num at h1; linarith only [h1]
  have R2 : 0.47 * (1 - w) ≤ 1 - u :=
    c4_R A ql (rpow_le_one A.M0.le M1 (by linarith only [au])) (by norm_num) (by norm_num)
  have c2 : P * max 1 M ^ b ≤ 0.073 := by rw [max_eq_left M1, one_rpow, mul_one]; exact Pu
  have h2 := c4_M A R2 c2 w6 (by norm_num) (by norm_num)
  have M2 : M ≤ 0.694 := by norm_num at h2; linarith only [h2]
  have Mn2 : M ^ (1 - a) ≤ 0.947 := by
    refine (rpow_le_rpow_of_exponent_ge A.M0 M1 (show (0.15:ℝ) ≤ 1 - a by linarith only [au])).trans ?_
    refine (rpow_le_rpow A.M0.le M2 (by norm_num)).trans ?_
    exact c80_rpow_ub 3 20 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have R3 : 0.51 * (1 - w) ≤ 1 - u := c4_R A ql Mn2 (by norm_num) (by norm_num)
  have uu : u ≤ 0.521 := by linarith only [R3, w6]
  have h := (c67_Pw pt al au b0 (by linarith only [b2])).1
  rw [le_div_iff₀ w0] at h
  refine le_trans ?_ h
  refine mul_le_mul_of_nonneg_right ?_ w0.le
  have ba : b / a ≤ 0.11 := by rw [div_le_iff₀ a0]; linarith only [al, b2]
  have s1 : (0.32 / 0.521 : ℝ) ≤ q / u := div_le_div₀ q0.le ql u0 uu
  have r1 : (0.945:ℝ) ≤ (0.32 / 0.521) ^ (0.11 : ℝ) :=
    c80_rpow_lb 11 100 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have r2 : (0.32 / 0.521 : ℝ) ^ (0.11 : ℝ) ≤ (0.32 / 0.521) ^ (b / a) :=
    rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num) ba
  have r3 : (0.32 / 0.521 : ℝ) ^ (b / a) ≤ (q / u) ^ (b / a) := rpow_le_rpow (by norm_num) s1 (div_pos b0 a0).le
  exact r1.trans (r2.trans r3)

end
end Smol1
