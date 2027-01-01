import Pos.C67
/-! C6, the gain from the slopes: (6) (PAPER.md 4044-4072). -/
open MeasureTheory Set Filter Topology Real Bio.smoluchowski_self_similar_uniqueness
namespace Smol1
noncomputable section

/-- a lower bound `R ≥ R0` from `M^n ≤ Mn` -/
lemma c6_Rn {a b P q u w M q0 Mn R0 M1 : ℝ} (A : Adm a b P q u w M) (au : a ≤ 0.85) (al : 0.82 ≤ a)
    (hq : q0 ≤ q) (hM : M ≤ M1) (m1 : 1 ≤ M1) (hm : M1 ^ (0.18 : ℝ) ≤ Mn)
    (h : R0 * (Mn - q0) ≤ q0) (R00 : 0 ≤ R0) : R0 * (1 - w) ≤ 1 - u := by
  refine c4_R A hq ?_ h R00
  refine (rpow_le_rpow A.M0.le hM (by linarith only [au])).trans ?_
  exact (rpow_le_rpow_of_exponent_le m1 (by linarith only [al])).trans hm

/-- the same when `M ≤ M1 ≤ 1` -/
lemma c6_Rs {a b P q u w M q0 Mn R0 M1 : ℝ} (A : Adm a b P q u w M) (au : a ≤ 0.85)
    (hq : q0 ≤ q) (hM : M ≤ M1) (m1 : M1 ≤ 1) (hm : M1 ^ (0.15 : ℝ) ≤ Mn)
    (h : R0 * (Mn - q0) ≤ q0) (R00 : 0 ≤ R0) : R0 * (1 - w) ≤ 1 - u := by
  have M10 : 0 < M1 := A.M0.trans_le hM
  refine c4_R A hq ?_ h R00
  refine (rpow_le_rpow A.M0.le hM (by linarith only [au])).trans ?_
  exact (rpow_le_rpow_of_exponent_ge M10 m1 (by linarith only [au])).trans hm

/-- `M ≤ 1 + c - R0 * g` from (1) -/
lemma c6_M {a b P q u w M R0 W c : ℝ} (A : Adm a b P q u w M) (hR : R0 * (1 - w) ≤ 1 - u)
    (hc : P * max 1 M ^ b ≤ c) (hW : w ≤ W) (h : c + 2 * W ≤ 1) (R00 : 0 ≤ R0) :
    M ≤ 1 + c - R0 * (1 - 2 * W - c) :=
  c4_M A hR hc hW h R00

/-- `P/w ≥ ρ`: the case `u ≤ u1` with `q0/u1 ≤ 1` -/
lemma c6_Pl {a b P q u w M q0 u1 ρ : ℝ} (A : Adm a b P q u w M) (al : 0.82 ≤ a) (bl : 0 < b) (bu : b ≤ 0.13)
    (q00 : 0 < q0) (hq : q0 ≤ q) (hu : u ≤ u1) (h1 : q0 ≤ u1) (ρ0 : 0 ≤ ρ) (h : ρ ^ 82 ≤ (q0 / u1) ^ 13) :
    ρ * w ≤ P := by
  have a0 : 0 < a := by linarith only [al]
  have u0 : 0 < u := A.w0.trans_le A.wu
  have u10 : 0 < u1 := u0.trans_le hu
  have x0 : 0 < q0 / u1 := div_pos q00 u10
  have x1 : q0 / u1 ≤ 1 := (div_le_one u10).2 h1
  have e : b / a ≤ 13 / 82 := by rw [div_le_iff₀ a0]; linarith only [al, bu]
  have e0 : 0 ≤ b / a := (div_pos bl a0).le
  have r1 : ρ ≤ (q0 / u1) ^ (13 / 82 : ℝ) := c80_rpow_lb 13 82 x0.le (by norm_num) (by norm_num) h
  have r2 := rpow_le_rpow_of_exponent_ge x0 x1 e
  have r3 : (q0 / u1) ^ (b / a) ≤ (q / u) ^ (b / a) := by
    refine rpow_le_rpow x0.le ?_ e0
    rw [div_le_div_iff₀ u10 u0]
    exact mul_le_mul hq hu u0.le (q00.le.trans hq)
  have x : (u / q) ^ (b / a) * (q / u) ^ (b / a) = 1 := by
    have q0' := A.Q0
    rw [← mul_rpow (div_nonneg u0.le q0'.le) (div_nonneg q0'.le u0.le),
      show u / q * (q / u) = 1 by field_simp, one_rpow]
  have k : w * (q / u) ^ (b / a) ≤ P := by
    have := mul_le_mul_of_nonneg_right A.wP (rpow_nonneg (div_nonneg A.Q0.le u0.le) (b / a))
    refine this.trans_eq ?_
    rw [mul_assoc, x, mul_one]
  have := mul_le_mul_of_nonneg_left (r1.trans (r2.trans r3)) A.w0.le
  linarith only [this, k]

/-- `P/w ≥ ρ`: the case `q0/u1 ≥ 1`, where `b ≥ .09` is used -/
lemma c6_Pu {a b P q u w M q0 u1 ρ : ℝ} (A : Adm a b P q u w M) (al : 0.82 ≤ a) (au : a ≤ 0.85) (bl : 0.09 ≤ b)
    (q00 : 0 < q0) (hq : q0 ≤ q) (hu : u ≤ u1) (h1 : u1 ≤ q0) (ρ0 : 0 ≤ ρ) (h : ρ ^ 85 ≤ (q0 / u1) ^ 9) :
    ρ * w ≤ P := by
  have a0 : 0 < a := by linarith only [al]
  have u0 : 0 < u := A.w0.trans_le A.wu
  have u10 : 0 < u1 := u0.trans_le hu
  have x0 : 0 < q0 / u1 := div_pos q00 u10
  have x1 : 1 ≤ q0 / u1 := (one_le_div u10).2 h1
  have e : 9 / 85 ≤ b / a := by rw [le_div_iff₀ a0]; linarith only [au, bl]
  have e0 : 0 ≤ b / a := le_trans (by norm_num) e
  have r1 : ρ ≤ (q0 / u1) ^ (9 / 85 : ℝ) := c80_rpow_lb 9 85 x0.le (by norm_num) (by norm_num) h
  have r2 := rpow_le_rpow_of_exponent_le x1 e
  have r3 : (q0 / u1) ^ (b / a) ≤ (q / u) ^ (b / a) := by
    refine rpow_le_rpow x0.le ?_ e0
    rw [div_le_div_iff₀ u10 u0]
    exact mul_le_mul hq hu u0.le (q00.le.trans hq)
  have x : (u / q) ^ (b / a) * (q / u) ^ (b / a) = 1 := by
    have q0' := A.Q0
    rw [← mul_rpow (div_nonneg u0.le q0'.le) (div_nonneg q0'.le u0.le),
      show u / q * (q / u) = 1 by field_simp, one_rpow]
  have k : w * (q / u) ^ (b / a) ≤ P := by
    have := mul_le_mul_of_nonneg_right A.wP (rpow_nonneg (div_nonneg A.Q0.le u0.le) (b / a))
    refine this.trans_eq ?_
    rw [mul_assoc, x, mul_one]
  have := mul_le_mul_of_nonneg_left (r1.trans (r2.trans r3)) A.w0.le
  linarith only [this, k]

/-- one row of the table: from `R ≥ r0` (step) to the next `R` -/
lemma c6_step {a b P q u w M q0 W r R0 Ms Mn : ℝ} (A : Adm a b P q u w M) (au : a ≤ 0.85) (hq : q0 ≤ q)
    (hW : w ≤ W) (M1 : M ≤ 1) (hP : P ≤ 1.10 * w) (W1 : W ≤ 0.13) (hR : r * (1 - w) ≤ 1 - u) (r00 : 0 ≤ r)
    (hs : 1 + 1.10 * W - r * (1 - 3.10 * W) ≤ Ms) (Ms1 : Ms ≤ 1) (hm : Ms ^ (0.15 : ℝ) ≤ Mn)
    (h : R0 * (Mn - q0) ≤ q0) (R00 : 0 ≤ R0) : R0 * (1 - w) ≤ 1 - u := by
  have mx : max 1 M ^ b = 1 := by rw [max_eq_left M1, one_rpow]
  have c : P * max 1 M ^ b ≤ 1.10 * W := by rw [mx, mul_one]; linarith only [hP, hW]
  have m := c6_M A hR c hW (by linarith only [W1]) r00
  have M2 : M ≤ Ms := by linarith only [m, hs]
  exact c6_Rs A au hq M2 Ms1 hm h R00

/-- `S ≥ (η ρ - 1/2) w` once `R ≥ R0`, `Λ ≤ .82` and `P ≥ ρ w` -/
lemma c6_S {P u w b y Λ R0 Hm η0 ρ s : ℝ} (w0 : 0 < w) (wu : w ≤ u) (hR : R0 * (1 - w) ≤ 1 - u)
    (R1 : R0 ≤ 1) (hy : -2 * y = Λ - (1 - u) - w) (Λu : Λ ≤ 0.82) (b0 : 0 < b) (bu : b ≤ 0.13) (yl : -0.43 ≤ y)
    (yu : y ≤ 0.40) (hH : 0.82 - R0 ≤ Hm) (H0 : 0 ≤ Hm) (H5 : Hm ≤ 0.54)
    (val : η0 ≤ (1 + 0.29 * 0.13) * (1 - 0.13 ^ 2 - 0.13 * (0.40 + 0.97 * Hm))) (η00 : 0 < η0)
    (hP : ρ * w ≤ P) (ρ0 : 0 ≤ ρ) (hs : s ≤ η0 * ρ - 1 / 2) : s * w ≤ etaB b y * P - w / 2 := by
  have G : R0 ≤ 1 - u + w := by
    have := mul_le_mul_of_nonneg_right R1 w0.le
    linarith only [this, hR]
  have H : -2 * y ≤ Hm := by linarith only [hy, Λu, G, hH]
  have eta : η0 ≤ etaB b y := c4_eta (bm := 0.13) b0 bu (by norm_num) yl yu H H0 H5 val η00
  have S := c4_S (w := w) eta hP (mul_nonneg ρ0 w0.le) η00.le
  have := mul_le_mul_of_nonneg_right hs w0.le
  linarith only [S, this]

/-- (6) -/
theorem c6_gain {a b P q u w M y Λ : ℝ} (pt : Pt a b P q u w M) (al : 0.82 ≤ a) (au : a ≤ 0.85) (bl : 0.09 ≤ b)
    (bu : b ≤ 0.13) (ql : 0.37 ≤ q) (hy : -2 * y = Λ - (1 - u) - w) (Λu : Λ ≤ 0.82) (yl : -0.43 ≤ y)
    (yu : y ≤ 0.40) : 0.90 * q - 0.333 ≤ etaB b y * P - w / 2 := by
  have A := pt.adm
  have b0 : 0 < b := by linarith only [bl]
  have w0 := A.w0
  have wu := A.wu
  have u1 := A.u1
  have qu := (c67_q pt al au).1
  obtain ⟨_, Mn, _, mx⟩ := c67_M pt al au b0 bu
  obtain ⟨t1, t2, t3⟩ := c67_three pt al au
  have ceil : 0.90 * q - 0.333 ≤ 0.04536 := by linarith only [qu]
  -- `R > .406`, `H ≤ .82 - .406`, `η > .91`
  have R1 : 0.406 * (1 - w) ≤ 1 - u := c4_R A ql Mn (by norm_num) (by norm_num)
  rcases le_or_gt (1.10 * w) P with hP | hP
  · have S := c6_S (b := b) (ρ := 1.10) (s := 0.50) w0 wu R1 (by norm_num) hy Λu b0 bu yl yu
      (Hm := 0.414) (η0 := 0.91) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hP
      (by norm_num) (by norm_num)
    linarith only [S, t2, w0]
  have hP' : P ≤ 1.10 * w := hP.le
  rcases le_or_gt 0.18 w with c18 | c18
  · have P1 : 0.85 * w ≤ P := c6_Pl (q0 := 0.37) (u1 := 1) A al b0 bu (by norm_num) ql u1.le (by norm_num)
      (by norm_num) (by norm_num)
    have S := c6_S (b := b) (ρ := 0.85) (s := 0.27) w0 wu R1 (by norm_num) hy Λu b0 bu yl yu
      (Hm := 0.414) (η0 := 0.91) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) P1
      (by norm_num) (by norm_num)
    linarith only [S, ceil, c18]
  -- through `w = .18`
  have Pm : ∀ m c : ℝ, max 1 M ^ b ≤ m → 1.10 * w * m ≤ c → P * max 1 M ^ b ≤ c := fun m c h1 h2 =>
    (mul_le_mul hP' h1 (rpow_nonneg (le_trans zero_le_one (le_max_left _ _)) _)
      (by linarith only [w0])).trans h2
  have M1 := c6_M A R1 (Pm 1.32 0.262 mx.le (by linarith only [c18])) c18.le (by norm_num) (by norm_num)
  have M2 : M ≤ 1.109 := by linarith only [M1]
  have R2 : 0.57 * (1 - w) ≤ 1 - u := c6_Rn (Mn := 1.019) A au al ql M2 (by norm_num)
    (c80_rpow_ub 9 50 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)) (by norm_num)
    (by norm_num)
  have u2 : u ≤ 0.533 := by linarith only [R2, c18]
  rcases le_or_gt 0.13 w with c13 | c13
  · have P1 : 0.94 * w ≤ P := c6_Pl (q0 := 0.37) (u1 := 0.533) A al b0 bu (by norm_num) ql u2 (by norm_num)
      (by norm_num) (by norm_num)
    have S := c6_S (b := b) (ρ := 0.94) (s := 0.37) w0 wu R2 (by norm_num) hy Λu b0 bu yl yu
      (Hm := 0.25) (η0 := 0.93) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) P1
      (by norm_num) (by norm_num)
    linarith only [S, ceil, c13]
  -- through `w = .13`
  have M3 := c6_M A R1 (Pm 1.32 0.189 mx.le (by linarith only [c13])) c13.le (by norm_num) (by norm_num)
  have M4 : M ≤ 1 := by linarith only [M3]
  have R3 : 0.587 * (1 - w) ≤ 1 - u := c6_Rs (Mn := 1) (M1 := 1) A au ql M4 le_rfl (by rw [one_rpow])
    (by norm_num) (by norm_num)
  have mx1 : max 1 M ^ b = 1 := by rw [max_eq_left M4, one_rpow]
  have M5 := c6_M A R3 (Pm 1 0.143 mx1.le (by linarith only [c13])) c13.le (by norm_num) (by norm_num)
  have M6 : M ≤ 0.793 := by linarith only [M5]
  have R4 : 0.62 * (1 - w) ≤ 1 - u := c6_Rs (Mn := 0.966) A au ql M6 (by norm_num)
    (c80_rpow_ub 3 20 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)) (by norm_num)
    (by norm_num)
  have u3 : u ≤ 0.461 := by linarith only [R4, c13]
  have P1 : 0.965 * w ≤ P := c6_Pl (q0 := 0.37) (u1 := 0.461) A al b0 bu (by norm_num) ql u3 (by norm_num)
    (by norm_num) (by norm_num)
  have S40 : 0.40 * w ≤ etaB b y * P - w / 2 := c6_S (b := b) (ρ := 0.965) (s := 0.40) w0 wu R4 (by norm_num) hy
    Λu b0 bu yl yu (Hm := 0.20) (η0 := 0.939) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) P1 (by norm_num) (by norm_num)
  rcases le_or_gt q 0.39 with c39 | c39
  · rcases le_or_gt 0.045 w with c | c
    · linarith only [S40, c, c39]
    · linarith only [S40, c, t1]
  have q39 : 0.39 ≤ q := c39.le
  -- the table
  rcases le_or_gt w 0.08 with c08 | c08
  · have r0 : 0.639 * (1 - w) ≤ 1 - u := c6_Rs (Mn := 1) (M1 := 1) A au q39 M4 le_rfl (by rw [one_rpow])
      (by norm_num) (by norm_num)
    have r1 : 0.723 * (1 - w) ≤ 1 - u := c6_step (Ms := 0.608) (Mn := 0.929) A au q39 c08 M4 hP' (by norm_num) r0
      (by norm_num) (by norm_num) (by norm_num)
      (c80_rpow_ub 3 20 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num))
      (by norm_num) (by norm_num)
    have r2 : 0.744 * (1 - w) ≤ 1 - u := c6_step (Ms := 0.545) (Mn := 0.9132) A au q39 c08 M4 hP' (by norm_num) r1
      (by norm_num) (by norm_num) (by norm_num)
      (c80_rpow_ub 3 20 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num))
      (by norm_num) (by norm_num)
    have uu : u ≤ 0.316 := by linarith only [r2, c08]
    have P2 : 1.022 * w ≤ P := c6_Pu (q0 := 0.39) (u1 := 0.316) A al au bl (by norm_num) q39 uu (by norm_num)
      (by norm_num) (by norm_num)
    have S : 0.477 * w ≤ etaB b y * P - w / 2 := c6_S (b := b) (ρ := 1.022) (s := 0.477) w0 wu r2 (by norm_num) hy
      Λu b0 bu yl yu (Hm := 0.076) (η0 := 0.956) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) P2 (by norm_num) (by norm_num)
    linarith only [S, t2, w0]
  rcases le_or_gt w 0.095 with c95 | c95
  · have r0 : 0.639 * (1 - w) ≤ 1 - u := c6_Rs (Mn := 1) (M1 := 1) A au q39 M4 le_rfl (by rw [one_rpow])
      (by norm_num) (by norm_num)
    have r1 : 0.709 * (1 - w) ≤ 1 - u := c6_step (Ms := 0.655) (Mn := 0.9386) A au q39 c95 M4 hP' (by norm_num) r0
      (by norm_num) (by norm_num) (by norm_num)
      (c80_rpow_ub 3 20 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num))
      (by norm_num) (by norm_num)
    have r2 : 0.723 * (1 - w) ≤ 1 - u := c6_step (Ms := 0.605) (Mn := 0.9275) A au q39 c95 M4 hP' (by norm_num) r1
      (by norm_num) (by norm_num) (by norm_num)
      (c80_rpow_ub 3 20 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num))
      (by norm_num) (by norm_num)
    have uu : u ≤ 0.346 := by linarith only [r2, c95]
    have P2 : 1.012 * w ≤ P := c6_Pu (q0 := 0.39) (u1 := 0.346) A al au bl (by norm_num) q39 uu (by norm_num)
      (by norm_num) (by norm_num)
    have S : 0.464 * w ≤ etaB b y * P - w / 2 := c6_S (b := b) (ρ := 1.012) (s := 0.464) w0 wu r2 (by norm_num) hy
      Λu b0 bu yl yu (Hm := 0.097) (η0 := 0.953) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) P2 (by norm_num) (by norm_num)
    linarith only [S, t3, c08]
  rcases le_or_gt w 0.11 with c11 | c11
  · rcases le_or_gt q 0.41 with c41 | c41
    · linarith only [S40, c95, c41]
    have q41 : 0.41 ≤ q := c41.le
    have r0 : 0.694 * (1 - w) ≤ 1 - u := c6_Rs (Mn := 1) (M1 := 1) A au q41 M4 le_rfl (by rw [one_rpow])
      (by norm_num) (by norm_num)
    have r2 : 0.772 * (1 - w) ≤ 1 - u := c6_step (Ms := 0.664) (Mn := 0.9405) A au q41 c11 M4 hP' (by norm_num) r0
      (by norm_num) (by norm_num) (by norm_num)
      (c80_rpow_ub 3 20 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num))
      (by norm_num) (by norm_num)
    have uu : u ≤ 0.314 := by linarith only [r2, c11]
    have P2 : 1.028 * w ≤ P := c6_Pu (q0 := 0.41) (u1 := 0.314) A al au bl (by norm_num) q41 uu (by norm_num)
      (by norm_num) (by norm_num)
    have S : 0.485 * w ≤ etaB b y * P - w / 2 := c6_S (b := b) (ρ := 1.028) (s := 0.485) w0 wu r2 (by norm_num) hy
      Λu b0 bu yl yu (Hm := 0.048) (η0 := 0.959) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) P2 (by norm_num) (by norm_num)
    linarith only [S, t3, c95]
  · have r0 : 0.639 * (1 - w) ≤ 1 - u := c6_Rs (Mn := 1) (M1 := 1) A au q39 M4 le_rfl (by rw [one_rpow])
      (by norm_num) (by norm_num)
    have r2 : 0.680 * (1 - w) ≤ 1 - u := c6_step (Ms := 0.762) (Mn := 0.9601) A au q39 c13.le M4 hP' (by norm_num) r0
      (by norm_num) (by norm_num) (by norm_num)
      (c80_rpow_ub 3 20 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num))
      (by norm_num) (by norm_num)
    have uu : u ≤ 0.409 := by linarith only [r2, c13]
    have P2 : 0.990 * w ≤ P := c6_Pl (q0 := 0.39) (u1 := 0.409) A al b0 bu (by norm_num) q39 uu (by norm_num)
      (by norm_num) (by norm_num)
    have S : 0.437 * w ≤ etaB b y * P - w / 2 := c6_S (b := b) (ρ := 0.990) (s := 0.437) w0 wu r2 (by norm_num) hy
      Λu b0 bu yl yu (Hm := 0.14) (η0 := 0.947) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) P2 (by norm_num) (by norm_num)
    linarith only [S, ceil, c11]

end
end Smol1
