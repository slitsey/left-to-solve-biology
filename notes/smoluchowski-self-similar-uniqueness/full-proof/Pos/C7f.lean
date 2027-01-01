import Pos.C7e
/-! C7: finishing the rise and all later times (PAPER.md 4295-4345); (5) on the whole line. -/
open MeasureTheory Set Filter Topology Real Bio.smoluchowski_self_similar_uniqueness
namespace Smol1
noncomputable section

/-- `log² ` of the form `(α log x + c)²` is convex where `α log x + c ≤ α` -/
lemma c7_convex {α c v W : ℝ} (α0 : 0 < α) (v0 : 0 < v) (h : α * log W + c ≤ α) :
    ConvexOn ℝ (Icc v W) (fun x => (α * log x + c) ^ 2) := by
  have pos : ∀ x ∈ Icc v W, 0 < x := fun x hx => v0.trans_le hx.1
  have d1 : ∀ x : ℝ, 0 < x → HasDerivAt (fun y => (α * log y + c) ^ 2) (2 * (α * log x + c) * α / x) x := by
    intro x x0
    have := (((hasDerivAt_log x0.ne').const_mul α).add_const c).pow 2
    refine this.congr_deriv ?_
    have := x0.ne'
    field_simp
    ring
  have d2 : ∀ x : ℝ, 0 < x → HasDerivAt (fun y => 2 * (α * log y + c) * α / y)
      (2 * α * (α - (α * log x + c)) / x ^ 2) x := by
    intro x x0
    have := ((((hasDerivAt_log x0.ne').const_mul α).add_const c).const_mul 2 |>.mul_const α).div (hasDerivAt_id x) x0.ne'
    refine this.congr_deriv ?_
    have := x0.ne'
    simp only [id_eq]
    field_simp

  refine convexOn_of_hasDerivWithinAt2_nonneg (f' := fun x => 2 * (α * log x + c) * α / x)
    (f'' := fun x => 2 * α * (α - (α * log x + c)) / x ^ 2) (convex_Icc v W)
    (fun x hx => (d1 x (pos x hx)).continuousAt.continuousWithinAt) ?_ ?_ ?_
  · intro x hx
    exact (d1 x (pos x (interior_subset hx))).hasDerivWithinAt
  · intro x hx
    exact (d2 x (pos x (interior_subset hx))).hasDerivWithinAt
  · intro x hx
    have hx' := interior_subset hx
    have x0 := pos x hx'
    have l := mul_le_mul_of_nonneg_left (log_le_log x0 hx'.2) α0.le
    exact div_nonneg (mul_nonneg (by linarith only [α0]) (by linarith only [l, h])) (sq_nonneg _)

/-- the endpoint form of convexity -/
lemma c7_chord {α c v W w s Lv LW L : ℝ} (α0 : 0 < α) (v0 : 0 < v) (vW : v ≤ W) (h : α * log W + c ≤ α)
    (s0 : 0 ≤ s) (s1 : s ≤ 1) (ew : w = (1 - s) * v + s * W)
    (hv : |0.24 * (α * log v + c)| ≤ Lv) (hW : |0.24 * (α * log W + c)| ≤ LW)
    (hL : L = 0.24 * (α * log w + c)) : L ^ 2 ≤ (1 - s) * Lv ^ 2 + s * LW ^ 2 := by
  have k := (c7_convex α0 v0 h).2 (left_mem_Icc.2 vW) (right_mem_Icc.2 vW) (show 0 ≤ 1 - s by linarith only [s1]) s0
    (by ring)
  simp only [smul_eq_mul] at k
  rw [← ew] at k
  have a := pow_le_pow_left₀ (abs_nonneg _) hv 2
  have b := pow_le_pow_left₀ (abs_nonneg _) hW 2
  rw [sq_abs, mul_pow] at a b
  have a' := mul_le_mul_of_nonneg_left a (show 0 ≤ 1 - s by linarith only [s1])
  have b' := mul_le_mul_of_nonneg_left b s0
  rw [hL, mul_pow]
  linarith only [k, a', b']

/-- `log(x (2x)^{-.09} / .072) = .91 log x - .09 log 2 - log .072` -/
lemma c7_g2 {x : ℝ} (x0 : 0 < x) :
    log (x * (2 * x) ^ (-(0.09:ℝ)) / 0.072) = 0.91 * log x + (-(0.09 * log 2) - log 0.072) := by
  have t : 0 < 2 * x := by linarith only [x0]
  rw [log_div (mul_pos x0 (rpow_pos_of_pos t _)).ne' (by norm_num), log_mul x0.ne' (rpow_pos_of_pos t _).ne',
    log_rpow t, log_mul (by norm_num) x0.ne']
  ring

/-- `P ≤ w (2w)^{-.09}` -/
lemma c7_Pw9 {a b P q u w M : ℝ} (pt : Pt a b P q u w M) (al : 0.82 ≤ a) (au : a ≤ 0.85) (b0 : 0 < b)
    (b2 : b ≤ 0.09) (w5 : w < 0.50) : P ≤ w * (2 * w) ^ (-(0.09:ℝ)) :=
  c7_Pup pt al au b0 b2 le_rfl w5 le_rfl

/-- one row `w ∈ [v, W] ⊂ [.04, .14]`, with `T(w) = t₀ + t₁ w` -/
lemma c7_mid14 {a b P q u w M c0 v W t0 t1 p0 R0 Up n Lv LW : ℝ} (pt : Pt a b P q u w M) (al : 0.82 ≤ a)
    (au : a ≤ 0.85) (b0 : 0 < b) (b2 : b ≤ 0.09) (ql : 0.29 ≤ q) (hP : c0 * w ≤ P)
    (v4 : 0.04 ≤ v) (vw : v ≤ w) (wW : w ≤ W) (vW : v < W) (W14 : W ≤ 0.14) (c0l : 0.87 ≤ c0) (c0u : c0 ≤ 0.945)
    (hp : W * (2 * W) ^ (-(0.09 : ℝ)) ≤ p0) (p158 : p0 ≤ 0.158)
    (R00 : 0 ≤ R0) (R01 : R0 ≤ 0.84) (V36 : 0.36 ≤ c7_V p0 W R0) (V1 : c7_V p0 W R0 ≤ 1)
    (n0 : 0 ≤ n) (hn : (c7_V p0 W R0) ^ 3 ≤ n ^ 20) (hU : R0 * n ≤ Up * (1 + R0))
    (t10 : 0 ≤ t1) (UT : Up ≤ t0 + t1 * v) (qT : q ≤ t0 + t1 * w) (T42 : 0.81 * (t0 + t1 * w) ≤ 0.341)
    (lv : -(Lv / 0.24) ≤ log (c0 * v / 0.072)) (uv : log (v * (2 * v) ^ (-(0.09:ℝ)) / 0.072) ≤ Lv / 0.24)
    (lW : -(LW / 0.24) ≤ log (c0 * W / 0.072)) (uW : log (W * (2 * W) ^ (-(0.09:ℝ)) / 0.072) ≤ LW / 0.24)
    (gp : 0.09 ≤ (1 - W) * R0)
    (fv : 0 < 0.4658 + 0.548 * v + 0.066 * ((1 - W) * R0 - 0.09) - 1.333 * (t0 + t1 * v) - 0.341 * Lv ^ 2)
    (fW : 0 < 0.4658 + 0.548 * W + 0.066 * ((1 - W) * R0 - 0.09) - 1.333 * (t0 + t1 * W) - 0.341 * LW ^ 2) :
    c7_Five P q u w := by
  have A := pt.adm
  have w0 := A.w0
  have v0 : 0 < v := lt_of_lt_of_le (by norm_num) v4
  have c00 : 0 < c0 := lt_of_lt_of_le (by norm_num) c0l
  have hPu : P ≤ p0 := c7_Pup pt al au b0 b2 wW (by linarith only [W14]) hp
  have hP9 := c7_Pw9 pt al au b0 b2 (by linarith only [wW, W14])
  have P31 : 0.031 ≤ P := by
    have := mul_le_mul c0l (v4.trans vw) (by norm_num) c00.le
    linarith only [this, hP]
  have p2 : P ≤ 0.285 := by linarith only [hPu, p158]
  have r := c7_r24 P31 p2
  have LP := c7_L_top P31 p2
  obtain ⟨s, hs⟩ : ∃ x, x = (w - v) / (W - v) := ⟨_, rfl⟩
  have dv : 0 < W - v := by linarith only [vW]
  have s0 : 0 ≤ s := by rw [hs]; exact div_nonneg (by linarith only [vw]) dv.le
  have s1 : s ≤ 1 := by rw [hs, div_le_one dv]; linarith only [wW]
  have ew : w = (1 - s) * v + s * W := by
    have : s * (W - v) = w - v := by rw [hs]; exact div_mul_cancel₀ _ dv.ne'
    linear_combination -this
  have e1 : ∀ x : ℝ, 0 < x → log (c0 * x / 0.072) = 1 * log x + (log c0 - log 0.072) := by
    intro x x0
    rw [log_div (mul_pos c00 x0).ne' (by norm_num), log_mul c00.ne' x0.ne']; ring
  have W0 : 0 < W := v0.trans vW
  have le12 : ∀ x : ℝ, 0.04 ≤ x → x ≤ 0.14 → log (c0 * x / 0.072) ≤ log (x * (2 * x) ^ (-(0.09:ℝ)) / 0.072) := by
    intro x x1 x2
    have x0 : 0 < x := lt_of_lt_of_le (by norm_num) x1
    refine log_le_log (div_pos (mul_pos c00 x0) (by norm_num)) (div_le_div_of_nonneg_right ?_ (by norm_num))
    have h : 1 ≤ (2 * x) ^ (-(0.09:ℝ)) :=
      one_le_rpow_of_pos_of_le_one_of_nonpos (by linarith only [x0]) (by linarith only [x2]) (by norm_num)
    rw [mul_comm c0]
    exact mul_le_mul_of_nonneg_left (by linarith only [h, c0u]) x0.le
  have both : ∀ x Lx : ℝ, 0.04 ≤ x → x ≤ 0.14 → -(Lx / 0.24) ≤ log (c0 * x / 0.072) →
      log (x * (2 * x) ^ (-(0.09:ℝ)) / 0.072) ≤ Lx / 0.24 →
      |0.24 * (1 * log x + (log c0 - log 0.072))| ≤ Lx ∧
      |0.24 * (0.91 * log x + (-(0.09 * log 2) - log 0.072))| ≤ Lx := by
    intro x Lx x1 x2 h1 h2
    have x0 : 0 < x := lt_of_lt_of_le (by norm_num) x1
    have m := le12 x x1 x2
    rw [← e1 x x0, ← c7_g2 x0, abs_le, abs_le]
    have k : (0:ℝ) < 0.24 := by norm_num
    rw [← neg_div] at h1
    rw [div_le_iff₀ k] at h1
    rw [le_div_iff₀ k] at h2
    refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> linarith only [m, h1, h2]
  have Bv := both v Lv v4 (by linarith only [vW, W14]) lv uv
  have BW := both W LW (by linarith only [v4, vW]) W14 lW uW
  -- the convexity conditions
  have C1 : 1 * log W + (log c0 - log 0.072) ≤ 1 := by
    rw [← e1 W W0]
    have m : c0 * W / 0.072 ≤ 1.8375 := by
      have := mul_le_mul c0u W14 W0.le (by norm_num)
      rw [div_le_iff₀ (by norm_num)]; linarith only [this]
    refine (log_le_log (div_pos (mul_pos c00 W0) (by norm_num)) m).trans ?_
    exact c7_log_le (by norm_num) (by norm_num) (by norm_num [Finset.sum_range_succ, Nat.factorial])
  have C2 : 0.91 * log W + (-(0.09 * log 2) - log 0.072) ≤ 0.91 := by
    rw [← c7_g2 W0]
    have m : W * (2 * W) ^ (-(0.09:ℝ)) ≤ 0.158 := hp.trans p158
    have t : 0 < 2 * W := by linarith only [W0]
    refine (log_le_log (div_pos (mul_pos W0 (rpow_pos_of_pos t _)) (by norm_num))
      (div_le_div_of_nonneg_right m (by norm_num))).trans ?_
    exact c7_log_le (by norm_num) (by norm_num) (by norm_num [Finset.sum_range_succ, Nat.factorial])
  have K1 := c7_chord (L := 0.24 * (1 * log w + (log c0 - log 0.072))) (by norm_num) v0 vW.le C1 s0 s1 ew
    Bv.1 BW.1 rfl
  have K2 := c7_chord (L := 0.24 * (0.91 * log w + (-(0.09 * log 2) - log 0.072))) (by norm_num) v0 vW.le C2 s0 s1 ew
    Bv.2 BW.2 rfl
  have LK : c7_L P ^ 2 ≤ (1 - s) * Lv ^ 2 + s * LW ^ 2 := by
    have l1 : 0.24 * (1 * log w + (log c0 - log 0.072)) ≤ c7_L P := by
      rw [LP, ← e1 w w0]
      refine mul_le_mul_of_nonneg_left (log_le_log (div_pos (mul_pos c00 w0) (by norm_num))
        (div_le_div_of_nonneg_right hP (by norm_num))) (by norm_num)
    have l2 : c7_L P ≤ 0.24 * (0.91 * log w + (-(0.09 * log 2) - log 0.072)) := by
      rw [LP, ← c7_g2 w0]
      refine mul_le_mul_of_nonneg_left (log_le_log (div_pos A.P0 (by norm_num))
        (div_le_div_of_nonneg_right hP9 (by norm_num))) (by norm_num)
    rcases le_total 0 (c7_L P) with h | h
    · exact (pow_le_pow_left₀ h l2 2).trans K2
    · have := pow_le_pow_left₀ (neg_nonneg.2 h) (neg_le_neg l1) 2
      rw [neg_sq, neg_sq] at this
      exact this.trans K1
  have UZ : c7_U p0 W R0 ≤ t0 + t1 * w := by
    have hN : c7_N (c7_V p0 W R0) ≤ n := by
      unfold c7_N
      rw [if_pos V1]
      exact c80_rpow_ub 3 20 (by linarith only [V36]) n0 (by norm_num) (by norm_num) hn
    have h : c7_U p0 W R0 ≤ Up := by
      unfold c7_U
      rw [div_le_iff₀ (by linarith only [R00])]
      exact (mul_le_mul_of_nonneg_left hN R00).trans hU
    have := mul_le_mul_of_nonneg_left vw t10
    linarith only [h, UT, this]
  have C0 : 0 ≤ 1 - 2 * W - p0 := by linarith only [W14, p158]
  refine c7_subst (p0 := p0) (W := W) (R0 := R0) (Z := t0 + t1 * w) (K := (1 - s) * Lv ^ 2 + s * LW ^ 2)
    (rm := 0.24) pt al au b0 b2 hPu wW (by linarith only [p158]) C0 R00 R01 V36 qT UZ LK (by norm_num) r gp ?_
  have K0 : 0 ≤ (1 - s) * Lv ^ 2 + s * LW ^ 2 := (sq_nonneg _).trans LK
  have c := mul_le_mul_of_nonneg_right T42 K0
  have m1 := mul_nonneg (show 0 ≤ 1 - s by linarith only [s1]) fv.le
  have m2 := mul_nonneg s0 fW.le
  have pos : 0 < (1 - s) * (0.4658 + 0.548 * v + 0.066 * ((1 - W) * R0 - 0.09) - 1.333 * (t0 + t1 * v) - 0.341 * Lv ^ 2)
      + s * (0.4658 + 0.548 * W + 0.066 * ((1 - W) * R0 - 0.09) - 1.333 * (t0 + t1 * W) - 0.341 * LW ^ 2) := by
    rcases eq_or_lt_of_le s0 with h | h
    · rw [← h]; linarith only [fv]
    · have := mul_pos h fW
      linarith only [m1, this]
  have e : (1 - s) * (0.4658 + 0.548 * v + 0.066 * ((1 - W) * R0 - 0.09) - 1.333 * (t0 + t1 * v) - 0.341 * Lv ^ 2)
      + s * (0.4658 + 0.548 * W + 0.066 * ((1 - W) * R0 - 0.09) - 1.333 * (t0 + t1 * W) - 0.341 * LW ^ 2)
      = 0.4658 + 0.548 * w + 0.066 * ((1 - W) * R0 - 0.09) - 1.333 * (t0 + t1 * w)
        - 0.341 * ((1 - s) * Lv ^ 2 + s * LW ^ 2) := by
    rw [ew]; ring
  linarith only [pos, e, c]

/-- the tangents of `Z`, rounded up -/
lemma c7_T {a b P q u w M w0 V c ex : ℝ} (pt : Pt a b P q u w M) (al : 0.82 ≤ a) (au : a ≤ 0.85) (w14 : w ≤ 0.15)
    (w00 : 0.05 ≤ w0) (w01 : w0 ≤ 0.15) (hw : 0.04 ≤ w) (hc : (w0 / 0.15) ^ 3 ≤ c ^ 20) (c0 : 0 ≤ c)
    (hex : exp (0.15 - w0) ≤ ex) (hV : 0.4204 * c * ex ≤ V) (br : 0 ≤ 1 + (0.15 / w0 - 1) * (0.04 - w0)) :
    q ≤ V * (1 + (0.15 / w0 - 1) * (w - w0)) := by
  have w00' : 0 < w0 := lt_of_lt_of_le (by norm_num) w00
  have w0' : 0 < w := lt_of_lt_of_le (by norm_num) hw
  have hq := c67_q15 pt al au w14
  have t := c7_Z_tang w00' w01 w0'
  have Z := c7_Z_ub w00' hc c0 hex hV
  have k : 0 ≤ 0.15 / w0 - 1 := by
    rw [le_sub_iff_add_le, zero_add, le_div_iff₀ w00', one_mul]; exact w01
  have br' : 0 ≤ 1 + (0.15 / w0 - 1) * (w - w0) := by
    have := mul_le_mul_of_nonneg_left (show 0.04 - w0 ≤ w - w0 by linarith only [hw]) k
    linarith only [br, this]
  exact hq.trans (t.trans (mul_le_mul_of_nonneg_right Z br'))

/-- `w ∈ [.04, .14]` -/
lemma c7_mid04 {a b P q u w M : ℝ} (pt : Pt a b P q u w M) (al : 0.82 ≤ a) (au : a ≤ 0.85) (b0 : 0 < b)
    (b2 : b ≤ 0.09) (ql : 0.29 ≤ q) (w4 : 0.04 ≤ w) (w14 : w ≤ 0.14) (q32 : w ≤ 0.06 → 0.32 ≤ q) :
    c7_Five P q u w := by
  have P87 := c7_P87 pt al au b0 b2 ql
  have qu : q ≤ 0.4204 := (c67_q pt al au).1
  have w15 : w ≤ 0.15 := by linarith only [w14]
  have pn : ∀ W c p : ℝ, 0 < W → 0 ≤ c → 1 ≤ c ^ 100 * (2 * W) ^ 9 → W * c ≤ p →
      W * (2 * W) ^ (-(0.09 : ℝ)) ≤ p := fun W c p h1 h2 h3 h4 => c7_pnum h1 h2 h3 h4
  have up : ∀ x c p L : ℝ, 0 < x → 0 ≤ c → 1 ≤ c ^ 100 * (2 * x) ^ 9 → x * c ≤ p → 0 ≤ L / 0.24 →
      p / 0.072 ≤ ∑ i ∈ Finset.range 9, (L / 0.24) ^ i / i.factorial →
      log (x * (2 * x) ^ (-(0.09:ℝ)) / 0.072) ≤ L / 0.24 := by
    intro x c p L x0 c0 h1 h2 h3 h4
    have t : 0 < 2 * x := by linarith only [x0]
    have pos : 0 < x * (2 * x) ^ (-(0.09:ℝ)) := mul_pos x0 (rpow_pos_of_pos t _)
    exact c7_log_le (div_pos pos (by norm_num)) h3
      ((div_le_div_of_nonneg_right (c7_pnum x0 c0 h1 h2) (by norm_num)).trans h4)
  have lo : ∀ x S L : ℝ, 0 < x → 0 ≤ L / 0.24 → S ≤ ∑ i ∈ Finset.range 9, (L / 0.24) ^ i / i.factorial →
      1 ≤ x * S → -(L / 0.24) ≤ log x := fun x S L h1 h2 h3 h4 => c7_log_ge h1 h2 h3 h4
  have lo0 : ∀ x L : ℝ, 1 ≤ x → 0 ≤ L → -(L / 0.24) ≤ log x := by
    intro x L h1 h2
    have := log_nonneg h1
    have := div_nonneg h2 (show (0:ℝ) ≤ 0.24 by norm_num)
    linarith
  rcases le_or_gt w 0.06 with h1 | h1
  · have P9 := c7_P945 pt al au b0 b2 (q32 h1) (by linarith only [w4]) h1
    have T := c7_T (w0 := 0.055) (V := 0.398) (c := 0.8603) (ex := 1.09966) pt al au w15 (by norm_num) (by norm_num) w4
      (by norm_num) (by norm_num)
      (c4_exp (by norm_num) (by norm_num) (by norm_num [Finset.sum_range_succ, Nat.factorial])) (by norm_num)
      (by norm_num)
    have e : ∀ x : ℝ, 0.398 * (1 + (0.15 / 0.055 - 1) * (x - 0.055)) = 0.398 * 0.905 + 0.398 * (19/11) * x := by
      intro x; ring
    rw [e] at T
    exact c7_mid14 (c0 := 0.945) (v := 0.04) (W := 0.06) (t0 := 0.398 * 0.905) (t1 := 0.398 * (19/11)) (p0 := 0.073)
      (R0 := 0.74) (Up := 0.382) (n := 0.895) (Lv := 0.156) (LW := 0.078) pt al au b0 b2 ql P9 le_rfl w4 h1
      (by norm_num) (by norm_num) (by norm_num) le_rfl (pn _ 1.211 _ (by norm_num) (by norm_num) (by norm_num) (by norm_num))
      (by norm_num) (by norm_num) (by norm_num) (by norm_num [c7_V]) (by norm_num [c7_V]) (by norm_num)
      (by norm_num [c7_V]) (by norm_num) (by norm_num) (by norm_num) T (by linarith only [h1])
      (lo _ 1.905 _ (by norm_num) (by norm_num) (by norm_num [Finset.sum_range_succ, Nat.factorial]) (by norm_num))
      (up _ 1.256 0.0503 _ (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [Finset.sum_range_succ, Nat.factorial]))
      (lo _ 1.27 _ (by norm_num) (by norm_num) (by norm_num [Finset.sum_range_succ, Nat.factorial]) (by norm_num))
      (up _ 1.211 0.07266 _ (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [Finset.sum_range_succ, Nat.factorial]))
      (by norm_num) (by norm_num) (by norm_num)
  rcases le_or_gt w 0.08 with h2 | h2
  · have T := c7_T (w0 := 0.07) (V := 0.4064) (c := 0.892) (ex := 1.0833) pt al au w15 (by norm_num) (by norm_num) w4
      (by norm_num) (by norm_num)
      (c4_exp (by norm_num) (by norm_num) (by norm_num [Finset.sum_range_succ, Nat.factorial])) (by norm_num)
      (by norm_num)
    have e : ∀ x : ℝ, 0.4064 * (1 + (0.15 / 0.07 - 1) * (x - 0.07)) = 0.4064 * 0.92 + 0.4064 * (8/7) * x := by
      intro x; ring
    rw [e] at T
    exact c7_mid14 (c0 := 0.87) (v := 0.06) (W := 0.08) (t0 := 0.4064 * 0.92) (t1 := 0.4064 * (8/7)) (p0 := 0.095)
      (R0 := 0.79) (Up := 0.400) (n := 0.9031) (Lv := 0.078) (LW := 0.067) pt al au b0 b2 ql P87 (by norm_num) h1.le h2
      (by norm_num) (by norm_num) le_rfl (by norm_num) (pn _ 1.18 _ (by norm_num) (by norm_num) (by norm_num) (by norm_num))
      (by norm_num) (by norm_num) (by norm_num) (by norm_num [c7_V]) (by norm_num [c7_V]) (by norm_num)
      (by norm_num [c7_V]) (by norm_num) (by norm_num) (by norm_num) T (by linarith only [h2])
      (lo _ 1.3794 _ (by norm_num) (by norm_num) (by norm_num [Finset.sum_range_succ, Nat.factorial]) (by norm_num))
      (up _ 1.211 0.07266 _ (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [Finset.sum_range_succ, Nat.factorial]))
      (lo _ 1.035 _ (by norm_num) (by norm_num) (by norm_num [Finset.sum_range_succ, Nat.factorial]) (by norm_num))
      (up _ 1.18 0.0944 _ (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [Finset.sum_range_succ, Nat.factorial]))
      (by norm_num) (by norm_num) (by norm_num)
  rcases le_or_gt w 0.10 with h3 | h3
  · have T := c7_T (w0 := 0.09) (V := 0.4136) (c := 0.9263) (ex := 1.06184) pt al au w15 (by norm_num) (by norm_num) w4
      (by norm_num) (by norm_num)
      (c4_exp (by norm_num) (by norm_num) (by norm_num [Finset.sum_range_succ, Nat.factorial])) (by norm_num)
      (by norm_num)
    have e : ∀ x : ℝ, 0.4136 * (1 + (0.15 / 0.09 - 1) * (x - 0.09)) = 0.4136 * 0.94 + 0.4136 * (2/3) * x := by
      intro x; ring
    rw [e] at T
    exact c7_mid14 (c0 := 0.87) (v := 0.08) (W := 0.10) (t0 := 0.4136 * 0.94) (t1 := 0.4136 * (2/3)) (p0 := 0.116)
      (R0 := 0.80) (Up := 0.410) (n := 0.919) (Lv := 0.067) (LW := 0.115) pt al au b0 b2 ql P87 (by norm_num) h2.le h3
      (by norm_num) (by norm_num) le_rfl (by norm_num) (pn _ 1.156 _ (by norm_num) (by norm_num) (by norm_num) (by norm_num))
      (by norm_num) (by norm_num) (by norm_num) (by norm_num [c7_V]) (by norm_num [c7_V]) (by norm_num)
      (by norm_num [c7_V]) (by norm_num) (by norm_num) (by norm_num) T (by linarith only [h3])
      (lo _ 1.035 _ (by norm_num) (by norm_num) (by norm_num [Finset.sum_range_succ, Nat.factorial]) (by norm_num))
      (up _ 1.18 0.0944 _ (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [Finset.sum_range_succ, Nat.factorial]))
      (lo0 _ _ (by norm_num) (by norm_num))
      (up _ 1.156 0.1156 _ (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [Finset.sum_range_succ, Nat.factorial]))
      (by norm_num) (by norm_num) (by norm_num)
  rcases le_or_gt w 0.12 with h4 | h4
  · have T := c7_T (w0 := 0.11) (V := 0.4178) (c := 0.95455) (ex := 1.04082) pt al au w15 (by norm_num) (by norm_num) w4
      (by norm_num) (by norm_num)
      (c4_exp (by norm_num) (by norm_num) (by norm_num [Finset.sum_range_succ, Nat.factorial])) (by norm_num)
      (by norm_num)
    have e : ∀ x : ℝ, 0.4178 * (1 + (0.15 / 0.11 - 1) * (x - 0.11)) = 0.4178 * 0.96 + 0.4178 * (4/11) * x := by
      intro x; ring
    rw [e] at T
    exact c7_mid14 (c0 := 0.87) (v := 0.10) (W := 0.12) (t0 := 0.4178 * 0.96) (t1 := 0.4178 * (4/11)) (p0 := 0.137)
      (R0 := 0.79) (Up := 0.415) (n := 0.9364) (Lv := 0.115) (LW := 0.155) pt al au b0 b2 ql P87 (by norm_num) h3.le h4
      (by norm_num) (by norm_num) le_rfl (by norm_num) (pn _ 1.1372 _ (by norm_num) (by norm_num) (by norm_num) (by norm_num))
      (by norm_num) (by norm_num) (by norm_num) (by norm_num [c7_V]) (by norm_num [c7_V]) (by norm_num)
      (by norm_num [c7_V]) (by norm_num) (by norm_num) (by norm_num) T (by linarith only [h4])
      (lo0 _ _ (by norm_num) (by norm_num))
      (up _ 1.156 0.1156 _ (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [Finset.sum_range_succ, Nat.factorial]))
      (lo0 _ _ (by norm_num) (by norm_num))
      (up _ 1.1372 0.13647 _ (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [Finset.sum_range_succ, Nat.factorial]))
      (by norm_num) (by norm_num) (by norm_num)
  · have T : q ≤ 0.4204 + 0 * w := by linarith only [qu]
    exact c7_mid14 (c0 := 0.87) (v := 0.12) (W := 0.14) (t0 := 0.4204) (t1 := 0) (p0 := 0.158)
      (R0 := 0.78) (Up := 0.419) (n := 0.952) (Lv := 0.155) (LW := 0.190) pt al au b0 b2 ql P87 (by norm_num) h4.le w14
      (by norm_num) le_rfl le_rfl (by norm_num) (pn _ 1.122 _ (by norm_num) (by norm_num) (by norm_num) (by norm_num))
      (by norm_num) (by norm_num) (by norm_num) (by norm_num [c7_V]) (by norm_num [c7_V]) (by norm_num)
      (by norm_num [c7_V]) (by norm_num) le_rfl (by norm_num) T (by norm_num)
      (lo0 _ _ (by norm_num) (by norm_num))
      (up _ 1.1372 0.13647 _ (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [Finset.sum_range_succ, Nat.factorial]))
      (lo0 _ _ (by norm_num) (by norm_num))
      (up _ 1.122 0.1571 _ (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [Finset.sum_range_succ, Nat.factorial]))
      (by norm_num) (by norm_num) (by norm_num)

/-- the difference after the substitution increases on a row `w ∈ [.14, .26]` -/
lemma c7_inc {v w : ℝ} (v1 : 0.14 ≤ v) (vw : v ≤ w) :
    0.548 * v - 0.341 * (0.24 * (0.91 * log v + (-(0.09 * log 2) - log 0.072))) ^ 2
      ≤ 0.548 * w - 0.341 * (0.24 * (0.91 * log w + (-(0.09 * log 2) - log 0.072))) ^ 2
      ∨ 0.26 < w := by
  rcases le_or_gt w 0.26 with w26 | w26
  swap
  · exact Or.inr w26
  left
  obtain ⟨c, hc⟩ : ∃ x, x = -(0.09 * log 2) - log 0.072 := ⟨_, rfl⟩
  rw [← hc]
  have v0 : 0 < v := lt_of_lt_of_le (by norm_num) v1
  have d : ∀ x : ℝ, 0 < x → HasDerivAt (fun y => 0.548 * y - 0.341 * (0.24 * (0.91 * log y + c)) ^ 2)
      (0.548 - 0.341 * (2 * 0.24 * 0.24 * 0.91 * (0.91 * log x + c)) / x) x := by
    intro x x0
    have := ((hasDerivAt_id x).const_mul 0.548).sub
      (((((hasDerivAt_log x0.ne').const_mul 0.91).add_const c).const_mul 0.24).pow 2 |>.const_mul 0.341)
    refine this.congr_deriv ?_
    have := x0.ne'
    norm_num
    field_simp
    ring
  have m : MonotoneOn (fun y => 0.548 * y - 0.341 * (0.24 * (0.91 * log y + c)) ^ 2) (Icc v w) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc v w)
      (fun x hx => (d x (v0.trans_le hx.1)).continuousAt.continuousWithinAt)
      (fun x hx => (d x (v0.trans_le (interior_subset (s := Icc v w) hx).1)).differentiableAt.differentiableWithinAt) ?_
    intro x hx
    have hx' := interior_subset (s := Icc v w) hx
    have x0 : 0 < x := v0.trans_le hx'.1
    rw [(d x x0).deriv, sub_nonneg, div_le_iff₀ x0]
    have t : 0 < 2 * x := by linarith only [x0]
    have eL : 0.91 * log x + c = log (x * (2 * x) ^ (-(0.09:ℝ)) / 0.072) := by rw [hc, c7_g2 x0]
    have p9 : (2 * x) ^ (-(0.09:ℝ)) ≤ 1.13 := by
      have h1 : (2 * x) ^ (-(0.09:ℝ)) ≤ (0.28:ℝ) ^ (-(0.09:ℝ)) :=
        rpow_le_rpow_of_nonpos (by norm_num) (by linarith only [v1, hx'.1]) (by norm_num)
      have h2 : (0.28:ℝ) * (0.28:ℝ) ^ (-(0.09:ℝ)) ≤ 0.28 * 1.13 := by
        have := c7_pnum (W := 0.14) (p0 := 0.14 * 1.13) (c := 1.13) (by norm_num) (by norm_num) (by norm_num) le_rfl
        rw [show (2:ℝ) * 0.14 = 0.28 by norm_num] at this
        linarith only [this]
      exact h1.trans (le_of_mul_le_mul_left h2 (by norm_num))
    have pos : 0 < x * (2 * x) ^ (-(0.09:ℝ)) / 0.072 :=
      div_pos (mul_pos x0 (rpow_pos_of_pos t _)) (by norm_num)
    have le : log (x * (2 * x) ^ (-(0.09:ℝ)) / 0.072) ≤ x * (2 * x) ^ (-(0.09:ℝ)) / 0.072 / exp 1 := by
      have := log_le_sub_one_of_pos (div_pos pos (exp_pos 1))
      rw [log_div pos.ne' (exp_pos 1).ne', log_exp] at this
      linarith only [this]
    have le2 : x * (2 * x) ^ (-(0.09:ℝ)) / 0.072 / exp 1 ≤ x * 1.13 / 0.072 / 2.7 := by
      refine div_le_div₀ (div_nonneg (mul_nonneg x0.le (by norm_num)) (by norm_num))
        (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left p9 x0.le) (by norm_num)) (by norm_num) ?_
      have := Real.exp_one_gt_d9
      linarith only [this]
    have le3 : x * 1.13 / 0.072 / 2.7 ≤ 6 * x := by
      rw [div_le_iff₀ (by norm_num), div_le_iff₀ (by norm_num)]; linarith only [x0]
    have := (le.trans le2).trans le3
    rw [eL]
    linarith only [this, x0]
  exact m (left_mem_Icc.2 vw) (right_mem_Icc.2 vw) vw

/-- `w ≥ .14` -/
lemma c7_top {a b P q u w M : ℝ} (pt : Pt a b P q u w M) (al : 0.82 ≤ a) (au : a ≤ 0.85) (b0 : 0 < b)
    (b2 : b ≤ 0.09) (ql : 0.29 ≤ q) (w14 : 0.14 ≤ w) : c7_Five P q u w := by
  have A := pt.adm
  have w0 := A.w0
  have P87 := c7_P87 pt al au b0 b2 ql
  have qu : q ≤ 0.4204 := (c67_q pt al au).1
  have P72 : 0.072 < P := by linarith only [P87, w14]
  have L72 : c7_L 0.072 = 0 := by
    rw [c7_L_top (by norm_num) (by norm_num), div_self (by norm_num), log_one, mul_zero]
  have L0 : 0 ≤ c7_L P := L72 ▸ c7_L_mono (by norm_num) P72.le
  rcases le_or_gt w 0.26 with w26 | w26
  swap
  · have L1 := (c7_L_range P).2
    have Ls := pow_le_pow_left₀ L0 L1 2
    have m := mul_le_mul qu Ls (sq_nonneg _) (by norm_num)
    have g := c7_gain_nn pt al au b0 b2 ql
    unfold c7_Five
    linarith only [m, g, w26, qu]
  have hP9 := c7_Pw9 pt al au b0 b2 (by linarith only [w26])
  have row : ∀ v W p0 R0 Up Lv : ℝ, 0.14 ≤ v → v ≤ w → w ≤ W → W ≤ 0.26 → W * (2 * W) ^ (-(0.09 : ℝ)) ≤ p0 →
      p0 ≤ 0.277 → 0 ≤ R0 → R0 ≤ 0.84 → 0.36 ≤ c7_V p0 W R0 → c7_U p0 W R0 ≤ Up → Up ≤ 0.4204 →
      log (v * (2 * v) ^ (-(0.09:ℝ)) / 0.072) ≤ Lv / 0.24 → 0.09 ≤ (1 - W) * R0 →
      0.4204 * 1.333 + 0.341 * Lv ^ 2 < 0.4658 + 0.548 * v + 0.066 * ((1 - W) * R0 - 0.09) → c7_Five P q u w := by
    intro v W p0 R0 Up Lv v1 vw wW W26 hp p277 R00 R01 V36 hU U4 lv gp fin
    have hPu : P ≤ p0 := c7_Pup pt al au b0 b2 wW (by linarith only [W26]) hp
    have P285 : P ≤ 0.285 := by linarith only [hPu, p277]
    have P31 : 0.031 ≤ P := by linarith only [P72]
    have r := c7_r24 P31 P285
    have v0 : 0 < v := lt_of_lt_of_le (by norm_num) v1
    have t : 0 < 2 * w := by linarith only [w0]
    have Lle : c7_L P ≤ 0.24 * (0.91 * log w + (-(0.09 * log 2) - log 0.072)) := by
      rw [c7_L_top P31 P285, ← c7_g2 w0]
      exact mul_le_mul_of_nonneg_left (log_le_log (div_pos A.P0 (by norm_num))
        (div_le_div_of_nonneg_right hP9 (by norm_num))) (by norm_num)
    have LK := pow_le_pow_left₀ L0 Lle 2
    have C0 : 0 ≤ 1 - 2 * W - p0 := by linarith only [W26, p277]
    refine c7_subst (p0 := p0) (W := W) (R0 := R0) (Z := 0.4204) (rm := 0.24) pt al au b0 b2 hPu wW
      (by linarith only [p277]) C0 R00 R01 V36 qu (hU.trans U4) LK (by norm_num) r gp ?_
    have inc := (c7_inc v1 vw).resolve_right (not_lt.2 w26)
    have Lv0 : 0 ≤ 0.24 * (0.91 * log v + (-(0.09 * log 2) - log 0.072)) := by
      rw [← c7_g2 v0]
      refine mul_nonneg (by norm_num) (log_nonneg ?_)
      rw [le_div_iff₀ (by norm_num)]
      have h : 1 ≤ (2 * v) ^ (-(0.09:ℝ)) :=
        one_le_rpow_of_pos_of_le_one_of_nonpos (by linarith only [v0]) (by linarith only [vw, w26]) (by norm_num)
      have := mul_le_mul_of_nonneg_left h v0.le
      linarith only [this, v1]
    have Lv1 : 0.24 * (0.91 * log v + (-(0.09 * log 2) - log 0.072)) ≤ Lv := by
      rw [← c7_g2 v0]
      have := (le_div_iff₀ (show (0:ℝ) < 0.24 by norm_num)).1 lv
      linarith only [this]
    have a := pow_le_pow_left₀ Lv0 Lv1 2
    have K0 := sq_nonneg (0.24 * (0.91 * log w + (-(0.09 * log 2) - log 0.072)))
    linarith only [inc, a, fin, K0]
  have up : ∀ x c p L : ℝ, 0 < x → 0 ≤ c → 1 ≤ c ^ 100 * (2 * x) ^ 9 → x * c ≤ p → 0 ≤ L / 0.24 →
      p / 0.072 ≤ ∑ i ∈ Finset.range 9, (L / 0.24) ^ i / i.factorial →
      log (x * (2 * x) ^ (-(0.09:ℝ)) / 0.072) ≤ L / 0.24 := by
    intro x c p L x0 c0 h1 h2 h3 h4
    have t : 0 < 2 * x := by linarith only [x0]
    have pos : 0 < x * (2 * x) ^ (-(0.09:ℝ)) := mul_pos x0 (rpow_pos_of_pos t _)
    exact c7_log_le (div_pos pos (by norm_num)) h3
      ((div_le_div_of_nonneg_right (c7_pnum x0 c0 h1 h2) (by norm_num)).trans h4)
  rcases le_or_gt w 0.18 with w18 | w18
  · refine row 0.14 0.18 0.20 0.725 0.414 0.190 le_rfl w14 w18 (by norm_num)
      (c7_pnum (c := 1.097) (by norm_num) (by norm_num) (by norm_num) (by norm_num)) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num [c7_V]) ?_ (by norm_num)
      (up _ 1.122 0.1571 _ (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [Finset.sum_range_succ, Nat.factorial])) (by norm_num) (by norm_num)
    have hN : c7_N (c7_V 0.20 0.18 0.725) ≤ 0.9812 := by
      unfold c7_N
      rw [if_pos (by norm_num [c7_V])]
      exact c80_rpow_ub 3 20 (by norm_num [c7_V]) (by norm_num) (by norm_num) (by norm_num) (by norm_num [c7_V])
    unfold c7_U
    rw [div_le_iff₀ (by norm_num)]
    exact (mul_le_mul_of_nonneg_left hN (by norm_num)).trans (by norm_num)
  · refine row 0.18 0.26 0.277 0.65 0.408 0.246 (by norm_num) w18.le w26 le_rfl
      (c7_pnum (c := 1.061) (by norm_num) (by norm_num) (by norm_num) (by norm_num)) le_rfl (by norm_num)
      (by norm_num) (by norm_num [c7_V]) ?_ (by norm_num)
      (up _ 1.097 0.1975 _ (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [Finset.sum_range_succ, Nat.factorial])) (by norm_num) (by norm_num)
    have hN : c7_N (c7_V 0.277 0.26 0.65) ≤ 1.0291 := by
      unfold c7_N
      rw [if_neg (by norm_num [c7_V])]
      norm_num [c7_V]
    unfold c7_U
    rw [div_le_iff₀ (by norm_num)]
    exact (mul_le_mul_of_nonneg_left hN (by norm_num)).trans (by norm_num)

/-- (5) on the whole line -/
lemma c7_five {a b P q u w M : ℝ} (pt : Pt a b P q u w M) (al : 0.82 ≤ a) (au : a ≤ 0.85) (b0 : 0 < b)
    (b2 : b ≤ 0.09) (ql : 0.29 ≤ q) : c7_Five P q u w := by
  rcases le_or_gt w 0.007 with h1 | h1
  · exact c7_bot pt al au b0 b2 ql h1
  rcases le_or_gt w 0.04 with h2 | h2
  · rcases lt_or_ge q 0.32 with c | c
    · rcases lt_or_ge w 0.011 with d | d
      · exact c7_rows04 pt al au b0 b2 ql h1.le h2 (fun h => absurd h (not_le.2 d))
      · exact c7_lowq pt al au b0 b2 ql c d (by linarith only [h2])
    · exact c7_rows04 pt al au b0 b2 ql h1.le h2 (fun _ => c)
  rcases le_or_gt w 0.14 with h3 | h3
  · rcases lt_or_ge q 0.32 with c | c
    · rcases le_or_gt w 0.06 with d | d
      · exact c7_lowq pt al au b0 b2 ql c (by linarith only [h2]) d
      · exact c7_mid04 pt al au b0 b2 ql h2.le h3 (fun h => absurd h (not_le.2 d))
    · exact c7_mid04 pt al au b0 b2 ql h2.le h3 (fun _ => c)
  exact c7_top pt al au b0 b2 ql h3.le

end
end Smol1
