import Pos.C7d
/-! C7: from `.007` to `.04`, the six-row table (PAPER.md 4264-4293). -/
open MeasureTheory Set Filter Topology Real Bio.smoluchowski_self_similar_uniqueness
namespace Smol1
noncomputable section

/-- a function with a nonnegative derivative off a countable set -/
lemma c7_mono {f f' g h : ℝ → ℝ} {S : Set ℝ} {v W C : ℝ} (vW : v ≤ W) (cS : S.Countable) (cf : ContinuousOn f (Icc v W))
    (df : ∀ x ∈ Ioo v W, x ∉ S → HasDerivAt f (f' x) x) (e : ∀ x, f' x = g x + h x * c7_rf (log (C * x)))
    (cg : ContinuousOn g (Icc v W)) (ch : ContinuousOn h (Icc v W)) (p : ∀ x ∈ Icc v W, 0 ≤ f' x) : f v ≤ f W := by
  have u : uIcc v W = Icc v W := uIcc_of_le vW
  have i1 : IntervalIntegrable g volume v W := (u ▸ cg).intervalIntegrable
  have mr : Measurable (fun x => c7_rf (log (C * x))) :=
    c7_rf_meas.comp (measurable_log.comp (measurable_const.mul measurable_id))
  have i2 : IntervalIntegrable (fun x => h x * c7_rf (log (C * x))) volume v W := by
    refine (intervalIntegrable_iff' (f := fun x => h x * c7_rf (log (C * x))) enorm_ne_top).2 ?_
    have ih : IntegrableOn h (uIcc v W) volume := (u ▸ ch).integrableOn_compact isCompact_uIcc
    refine (ih.bdd_mul (c := 0.24) mr.aestronglyMeasurable (.of_forall fun x => ?_)).congr
      (.of_forall fun x => mul_comm _ _)
    rw [Real.norm_eq_abs, abs_of_nonneg (c7_rf_bd _).1]; exact (c7_rf_bd _).2
  have i : IntervalIntegrable f' volume v W := by
    have ee : f' = fun x => g x + h x * c7_rf (log (C * x)) := funext e
    rw [ee]; exact i1.add i2
  have k := MeasureTheory.integral_eq_of_hasDerivAt_off_countable_of_le f f' vW cS cf (fun x hx => df x hx.1 hx.2) i
  have := intervalIntegral.integral_nonneg (μ := volume) vW (fun x hx => p x hx)
  linarith only [k, this]

lemma c7_Z_deriv {x : ℝ} (x0 : 0 < x) : HasDerivAt c7_Z (c7_Z x * (0.15 / x - 1)) x := by
  have h1 : HasDerivAt (fun y : ℝ => (y / 0.15) ^ (0.15:ℝ)) ((1 / 0.15) * 0.15 * (x / 0.15) ^ (0.15 - 1 : ℝ)) x :=
    ((hasDerivAt_id x).div_const 0.15).rpow_const (Or.inl (div_pos x0 (by norm_num)).ne')
  have h2 : HasDerivAt (fun y : ℝ => exp (0.15 - y)) (exp (0.15 - x) * (-1)) x := by
    have := ((hasDerivAt_id x).const_sub 0.15).exp
    simpa using this
  have h := (h1.const_mul 0.4204).mul h2
  have e : c7_Z = fun y => 0.4204 * (y / 0.15) ^ (0.15:ℝ) * exp (0.15 - y) := rfl
  rw [e]
  refine h.congr_deriv ?_
  have t0 : 0 < x / 0.15 := div_pos x0 (by norm_num)
  have ep : (x / 0.15) ^ (0.15 - 1 : ℝ) = (x / 0.15) ^ (0.15:ℝ) / (x / 0.15) := by
    rw [rpow_sub t0, rpow_one]
  rw [ep]
  have := x0.ne'
  field_simp
  ring

/-- `Z(w)(1.333 + .81 L(c₀ w)²) - .548 w` increases -/
lemma c7_Phi {c0 v W Zm m : ℝ} (c00 : 0 < c0) (v0 : 0 < v) (vW : v ≤ W) (W1 : W ≤ 0.15) (hZ : Zm ≤ c7_Z v)
    (Zm0 : 0 ≤ Zm) (top : c0 * W ≤ 0.072)
    (hm : ∀ P, c0 * v ≤ P → P ≤ c0 * W → -(c7_L P) * c7_r P ≤ m)
    (hd : 0.548 * W ≤ Zm * (1.333 * (0.15 - W) - 1.62 * m)) (hd0 : 0 ≤ 1.333 * (0.15 - W) - 1.62 * m)
    {w : ℝ} (vw : v ≤ w) (wW : w ≤ W) :
    c7_Z w * (1.333 + 0.81 * c7_L (c0 * w) ^ 2) - 0.548 * w
      ≤ c7_Z W * (1.333 + 0.81 * c7_L (c0 * W) ^ 2) - 0.548 * W := by
  have w0 : 0 < w := v0.trans_le vw
  have pos : ∀ x ∈ Icc w W, 0 < x := fun x hx => w0.trans_le hx.1
  have cl : Continuous c7_Lf := by unfold c7_Lf; fun_prop
  have cL : ContinuousOn (fun x => c7_Lf (log (c0 * x))) (Icc w W) := by
    refine cl.comp_continuousOn ((continuous_const.mul continuous_id).continuousOn.log fun x hx => ?_)
    exact (mul_pos c00 (pos x hx)).ne'
  have cZ : ContinuousOn c7_Z (Icc w W) := fun x hx => (c7_Z_deriv (pos x hx)).continuousAt.continuousWithinAt
  have cx : ContinuousOn (fun x : ℝ => 0.15 / x - 1) (Icc w W) :=
    (continuousOn_const.div continuousOn_id fun x hx => (pos x hx).ne').sub continuousOn_const
  have K : (c7_corr 1).K.Countable := (c7_corr 1).cK
  refine c7_mono (f := fun x => c7_Z x * (1.333 + 0.81 * c7_Lf (log (c0 * x)) ^ 2) - 0.548 * x)
    (f' := fun x => c7_Z x * (0.15 / x - 1) * (1.333 + 0.81 * c7_Lf (log (c0 * x)) ^ 2)
      + c7_Z x * (0.81 * (2 * c7_Lf (log (c0 * x)) * (c7_rf (log (c0 * x)) / x))) - 0.548)
    (g := fun x => c7_Z x * (0.15 / x - 1) * (1.333 + 0.81 * c7_Lf (log (c0 * x)) ^ 2) - 0.548)
    (h := fun x => c7_Z x * (0.81 * (2 * c7_Lf (log (c0 * x)) / x))) (C := c0)
    (S := (fun y => exp y / c0) '' (c7_corr 1).K) wW (K.image _) ?_ ?_ ?_ ?_ ?_ ?_
  · exact (cZ.mul (continuousOn_const.add (continuousOn_const.mul (cL.pow 2)))).sub
      (continuousOn_const.mul continuousOn_id)
  · intro x hx hS
    have x0 : 0 < x := w0.trans hx.1
    have cx0 : 0 < c0 * x := mul_pos c00 x0
    have nK : log (c0 * x) ∉ (c7_corr 1).K := by
      intro h
      refine hS ⟨_, h, ?_⟩
      have := c00.ne'
      simp only [exp_log cx0]
      field_simp
    have dl : HasDerivAt (fun y => log (c0 * y)) (1 / x) x := by
      have := ((hasDerivAt_id x).const_mul c0).log cx0.ne'
      refine this.congr_deriv ?_
      have := c00.ne'
      have := x0.ne'
      simp only [id_eq]
      field_simp
    have dL0 : HasDerivAt c7_Lf (c7_rf (log (c0 * x))) (log (c0 * x)) := by
      have := (c7_corr 1).dB _ nK
      simpa [c7_corr] using this
    have dL := dL0.comp x dl
    have h := ((c7_Z_deriv x0).mul (((dL.pow 2).const_mul 0.81).const_add 1.333)).sub ((hasDerivAt_id x).const_mul 0.548)
    refine h.congr_deriv ?_
    simp only [Function.comp_def, id_eq, Pi.pow_apply, Nat.cast_ofNat, Nat.add_one_sub_one, pow_one]
    ring
  · intro x; ring
  · exact ((cZ.mul cx).mul (continuousOn_const.add (continuousOn_const.mul (cL.pow 2)))).sub continuousOn_const
  · exact cZ.mul (continuousOn_const.mul ((continuousOn_const.mul cL).div continuousOn_id fun x hx => (pos x hx).ne'))
  · intro x hx
    have x0 := pos x hx
    have Zx : Zm ≤ c7_Z x := hZ.trans (c7_Z_mono v0 (vw.trans hx.1) (hx.2.trans W1))
    have cx0 : 0 < c0 * x := mul_pos c00 x0
    have lo : c0 * v ≤ c0 * x := mul_le_mul_of_nonneg_left (vw.trans hx.1) c00.le
    have hi : c0 * x ≤ c0 * W := mul_le_mul_of_nonneg_left hx.2 c00.le
    have k := hm _ lo hi
    unfold c7_L c7_r at k
    have e : c7_Z x * (0.15 / x - 1) * (1.333 + 0.81 * c7_Lf (log (c0 * x)) ^ 2)
          + c7_Z x * (0.81 * (2 * c7_Lf (log (c0 * x)) * (c7_rf (log (c0 * x)) / x))) - 0.548
        = (c7_Z x * ((0.15 - x) * (1.333 + 0.81 * c7_Lf (log (c0 * x)) ^ 2)
            - 1.62 * (-c7_Lf (log (c0 * x)) * c7_rf (log (c0 * x)))) - 0.548 * x) / x := by
      have := x0.ne'
      field_simp
      ring
    rw [e]
    refine div_nonneg ?_ x0.le
    have p1 : (1.333 * (0.15 - W) - 1.62 * m) ≤ (0.15 - x) * (1.333 + 0.81 * c7_Lf (log (c0 * x)) ^ 2)
            - 1.62 * (-c7_Lf (log (c0 * x)) * c7_rf (log (c0 * x))) := by
      have s := mul_nonneg (show 0 ≤ 0.15 - x by linarith only [hx.2, W1])
        (mul_nonneg (show (0:ℝ) ≤ 0.81 by norm_num) (sq_nonneg (c7_Lf (log (c0 * x)))))
      linarith only [s, k, hx.2]
    have p2 := mul_le_mul Zx p1 hd0 (Zm0.trans Zx)
    linarith only [p2, hd, hx.2]

/-- one row of the table -/
lemma c7_row04 {a b P q u w M c0 v W Zm Zp p0 R0 Up n rm Lp m : ℝ} (pt : Pt a b P q u w M) (al : 0.82 ≤ a)
    (au : a ≤ 0.85) (b0 : 0 < b) (b2 : b ≤ 0.09) (ql : 0.29 ≤ q) (c00 : 0 < c0) (hP : c0 * w ≤ P)
    (v0 : 0 < v) (vw : v ≤ w) (wW : w ≤ W) (W1 : W ≤ 0.04)
    (hp : W * (2 * W) ^ (-(0.09 : ℝ)) ≤ p0) (p51 : p0 ≤ 0.051)
    (R00 : 0 ≤ R0) (R01 : R0 ≤ 0.84) (V36 : 0.36 ≤ c7_V p0 W R0) (V1 : c7_V p0 W R0 ≤ 1)
    (n0 : 0 ≤ n) (hn : (c7_V p0 W R0) ^ 3 ≤ n ^ 20) (hU : R0 * n ≤ Up * (1 + R0))
    (UZ : Up ≤ Zm) (Zm0 : 0 ≤ Zm) (hZm : Zm ≤ c7_Z v) (hZp : c7_Z W ≤ Zp) (top : c0 * W ≤ 0.072)
    (low : c0 * W ≤ P → True) (Llow : -Lp ≤ c7_L (c0 * W))
    (rm0 : 0 ≤ rm) (hr : ∀ Q, c0 * v ≤ Q → Q ≤ 0.285 → rm ≤ c7_r Q)
    (hm : ∀ Q, c0 * v ≤ Q → Q ≤ c0 * W → -(c7_L Q) * c7_r Q ≤ m)
    (hd : 0.548 * W ≤ Zm * (1.333 * (0.15 - W) - 1.62 * m)) (hd0 : 0 ≤ 1.333 * (0.15 - W) - 1.62 * m)
    (gp : 0.09 ≤ (1 - W) * R0)
    (fin : Zp * (1.333 + 0.81 * Lp ^ 2) < 0.4658 + 0.548 * W + 0.275 * rm * ((1 - W) * R0 - 0.09)) :
    c7_Five P q u w := by
  have A := pt.adm
  have w0 := A.w0
  have W0 : 0 < W := w0.trans_le wW
  have hPu : P ≤ p0 := c7_Pup pt al au b0 b2 wW (by linarith only [W1]) hp
  have p00 : 0 ≤ p0 := A.P0.le.trans hPu
  have hq : q ≤ c7_Z w := c67_q15 pt al au (by linarith only [wW, W1])
  have cv : c0 * v ≤ c0 * w := mul_le_mul_of_nonneg_left vw c00.le
  have cw : c0 * w ≤ c0 * W := mul_le_mul_of_nonneg_left wW c00.le
  have Zvw : c7_Z v ≤ c7_Z w := c7_Z_mono v0 vw (by linarith only [wW, W1])
  have UR : c7_U p0 W R0 ≤ c7_Z w := by
    have hN : c7_N (c7_V p0 W R0) ≤ n := by
      unfold c7_N
      rw [if_pos V1]
      exact c80_rpow_ub 3 20 (by linarith only [V36]) n0 (by norm_num) (by norm_num) hn
    have : c7_U p0 W R0 ≤ Up := by
      unfold c7_U
      rw [div_le_iff₀ (by linarith only [R00])]
      exact (mul_le_mul_of_nonneg_left hN R00).trans hU
    exact this.trans (UZ.trans (hZm.trans Zvw))
  have C0 : 0 ≤ 1 - 2 * W - p0 := by linarith only [W1, p51]
  -- `L(c₀ w) ≤ L(P) ≤ 0`
  have L72 : c7_L 0.072 = 0 := by
    rw [c7_L_top (by norm_num) (by norm_num), div_self (by norm_num), log_one, mul_zero]
  have L1 : c7_L (c0 * w) ≤ c7_L P := c7_L_mono (mul_pos c00 w0) hP
  have L0 : c7_L P ≤ 0 := L72 ▸ c7_L_mono A.P0 (by linarith only [hPu, p51])
  have LK : c7_L P ^ 2 ≤ c7_L (c0 * w) ^ 2 := by
    have := pow_le_pow_left₀ (neg_nonneg.2 L0) (neg_le_neg L1) 2
    rwa [neg_sq, neg_sq] at this
  have r := hr P (cv.trans hP) (by linarith only [hPu, p51])
  have Phi := c7_Phi c00 v0 (vw.trans wW) (by linarith only [W1]) hZm Zm0 top hm hd hd0 vw wW
  have LW : c7_L (c0 * W) ^ 2 ≤ Lp ^ 2 := by
    have h0 : c7_L (c0 * W) ≤ 0 := L72 ▸ c7_L_mono (mul_pos c00 W0) top
    have := pow_le_pow_left₀ (neg_nonneg.2 h0) (show -c7_L (c0 * W) ≤ Lp by linarith only [Llow]) 2
    rwa [neg_sq] at this
  refine c7_subst (p0 := p0) (W := W) (R0 := R0) (Z := c7_Z w) (K := c7_L (c0 * w) ^ 2) (rm := rm) pt al au b0 b2
    hPu wW (by linarith only [p51]) C0 R00 R01 V36 hq UR LK rm0 r gp ?_
  have p1 := mul_le_mul hZp (show 1.333 + 0.81 * c7_L (c0 * W) ^ 2 ≤ 1.333 + 0.81 * Lp ^ 2 by linarith only [LW])
    (by linarith only [sq_nonneg (c7_L (c0 * W))]) ((c7_Z_pos W0).le.trans hZp)
  linarith only [p1, Phi, fin]

/-! ## the data of the rows -/
lemma c7_r_le {P : ℝ} (P0 : 0 < P) : (P < 0.013 → c7_r P ≤ 0.125) ∧ (P < 0.031 → c7_r P ≤ 0.20) := by
  have a := c7_l12
  have b := c7_l23
  refine ⟨fun h => ?_, fun h => ?_⟩
  · have l := log_lt_log P0 h
    unfold c7_r c7_rf
    split_ifs <;> norm_num
  · have l := log_lt_log P0 h
    unfold c7_r c7_rf
    split_ifs <;> norm_num

/-- `|L| r ≤ .0754` for `.006 ≤ P ≤ .0199` -/
lemma c7_m1 {P : ℝ} (h1 : 0.006 ≤ P) (h2 : P ≤ 0.02) : -(c7_L P) * c7_r P ≤ 0.0754 := by
  have P0 : 0 < P := lt_of_lt_of_le (by norm_num) h1
  have r0 := (c7_r_bd P).1
  have L := (c7_L_range P).1
  rcases lt_or_ge P 0.013 with h | h
  · have := mul_le_mul (show -c7_L P ≤ 0.48 by linarith only [L]) ((c7_r_le P0).1 h) r0 (by norm_num)
    linarith only [this]
  · have l := c7_L013.trans (c7_L_mono (by norm_num) h)
    have := mul_le_mul (show -c7_L P ≤ 0.377 by linarith only [l])
      ((c7_r_le P0).2 (by linarith only [h2])) r0 (by norm_num)
    linarith only [this]

lemma c7_L0198 : -0.293 ≤ c7_L 0.019845 := by
  rw [c7_L_mid (by norm_num) (by norm_num)]
  have h1 := c7_log_ge (x := 0.031 / 0.072) (c := 0.8432) (S := 2.3226) (by norm_num) (by norm_num)
    (by norm_num [Finset.sum_range_succ, Nat.factorial]) (by norm_num)
  have h2 := c7_log_ge (x := 0.019845 / 0.031) (c := 0.4461) (S := 1.56211) (by norm_num) (by norm_num)
    (by norm_num [Finset.sum_range_succ, Nat.factorial]) (by norm_num)
  linarith only [h1, h2]

/-- `.007 ≤ w ≤ .04` -/
lemma c7_rows04 {a b P q u w M : ℝ} (pt : Pt a b P q u w M) (al : 0.82 ≤ a) (au : a ≤ 0.85) (b0 : 0 < b)
    (b2 : b ≤ 0.09) (ql : 0.29 ≤ q) (w7 : 0.007 ≤ w) (w4 : w ≤ 0.04) (q32 : 0.011 ≤ w → 0.32 ≤ q) :
    c7_Five P q u w := by
  have P87 := c7_P87 pt al au b0 b2 ql
  have P945 : 0.011 ≤ w → 0.945 * w ≤ P := fun h =>
    c7_P945 pt al au b0 b2 (q32 h) h (by linarith only [w4])
  have r125 : ∀ c v Q : ℝ, 0.006 ≤ c * v → c * v ≤ Q → Q ≤ 0.285 → 0.125 ≤ c7_r Q :=
    fun c v Q h h1 h2 => c7_r125 (h.trans h1) h2
  have r20 : ∀ c v Q : ℝ, 0.013 ≤ c * v → c * v ≤ Q → Q ≤ 0.285 → 0.20 ≤ c7_r Q :=
    fun c v Q h h1 h2 => c7_r20 (h.trans h1) h2
  have m1 : ∀ c v W Q : ℝ, 0.006 ≤ c * v → c * W ≤ 0.02 → c * v ≤ Q → Q ≤ c * W → -(c7_L Q) * c7_r Q ≤ 0.0754 :=
    fun c v W Q h h' h1 h2 => c7_m1 (h.trans h1) (h2.trans h')
  have m2 : ∀ Q : ℝ, 0.019845 ≤ Q → -(c7_L Q) * c7_r Q ≤ 0.0586 := by
    intro Q h
    have Q0 : 0 < Q := lt_of_lt_of_le (by norm_num) h
    have r0 := (c7_r_bd Q).1
    rcases lt_or_ge Q 0.031 with c | c
    · have l := c7_L0198.trans (c7_L_mono (by norm_num) h)
      have := mul_le_mul (show -c7_L Q ≤ 0.293 by linarith only [l]) ((c7_r_le Q0).2 c) r0 (by norm_num)
      linarith only [this]
    · have l := c7_L031.trans (c7_L_mono (by norm_num) c)
      have := mul_le_mul (show -c7_L Q ≤ 0.203 by linarith only [l]) (c7_r_bd Q).2 r0 (by norm_num)
      linarith only [this]
  rcases le_or_gt w 0.011 with h1 | h1
  · -- row 1
    refine c7_row04 (c0 := 0.87) (v := 0.007) (W := 0.011) (Zm := 0.306) (Zp := 0.327) (p0 := 0.016) (R0 := 0.48)
      (Up := 0.298) (n := 0.9153) (rm := 0.125) (Lp := 0.416) (m := 0.0754) pt al au b0 b2 ql (by norm_num) P87
      (by norm_num) w7 h1 (by norm_num)
      (c7_pnum (c := 1.41) (by norm_num) (by norm_num) (by norm_num) (by norm_num)) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num [c7_V]) (by norm_num [c7_V]) (by norm_num) (by norm_num [c7_V])
      (by norm_num) (by norm_num) (by norm_num) ?_ ?_ (by norm_num) (fun _ => trivial) ?_ (by norm_num)
      (fun Q => r125 0.87 0.007 Q (by norm_num)) (fun Q => m1 0.87 0.007 0.011 Q (by norm_num) (by norm_num))
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    · refine c7_Z_lb (c := 0.6314) (ex := 1.1537) (by norm_num) (by norm_num) (by norm_num) (by norm_num) ?_
        (by norm_num) (by norm_num)
      norm_num [Finset.sum_range_succ, Nat.factorial]
    · refine c7_Z_ub (c := 0.6758) (ex := 1.1492) (by norm_num) (by norm_num) (by norm_num) ?_ (by norm_num)
      exact c4_exp (by norm_num) (by norm_num) (by norm_num [Finset.sum_range_succ, Nat.factorial])
    · rw [c7_L_low (by norm_num) (by norm_num)]
      have h1 := c7_log_ge (x := 0.031 / 0.072) (c := 0.8432) (S := 2.3226) (by norm_num) (by norm_num)
        (by norm_num [Finset.sum_range_succ, Nat.factorial]) (by norm_num)
      have h2 := c7_log_ge (x := 0.013 / 0.031) (c := 0.8691) (S := 2.3847) (by norm_num) (by norm_num)
        (by norm_num [Finset.sum_range_succ, Nat.factorial]) (by norm_num)
      have h3 := c7_log_ge (x := 0.87 * 0.011 / 0.013) (c := 0.3064) (S := 1.3585) (by norm_num) (by norm_num)
        (by norm_num [Finset.sum_range_succ, Nat.factorial]) (by norm_num)
      linarith only [h1, h2, h3]
  have P9 := P945 h1.le
  rcases le_or_gt w 0.0138 with h2 | h2
  · -- row 2
    refine c7_row04 (c0 := 0.945) (v := 0.011) (W := 0.0138) (Zm := 0.326) (Zp := 0.337) (p0 := 0.020) (R0 := 0.55)
      (Up := 0.321) (n := 0.901) (rm := 0.125) (Lp := 0.377) (m := 0.0754) pt al au b0 b2 ql (by norm_num) P9
      (by norm_num) h1.le h2 (by norm_num)
      (c7_pnum (c := 1.382) (by norm_num) (by norm_num) (by norm_num) (by norm_num)) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num [c7_V]) (by norm_num [c7_V]) (by norm_num) (by norm_num [c7_V])
      (by norm_num) (by norm_num) (by norm_num) ?_ ?_ (by norm_num) (fun _ => trivial) ?_ (by norm_num)
      (fun Q => r125 0.945 0.011 Q (by norm_num)) (fun Q => m1 0.945 0.011 0.0138 Q (by norm_num) (by norm_num))
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    · refine c7_Z_lb (c := 0.6757) (ex := 1.1491) (by norm_num) (by norm_num) (by norm_num) (by norm_num) ?_
        (by norm_num) (by norm_num)
      norm_num [Finset.sum_range_succ, Nat.factorial]
    · refine c7_Z_ub (c := 0.6992) (ex := 1.146) (by norm_num) (by norm_num) (by norm_num) ?_ (by norm_num)
      exact c4_exp (by norm_num) (by norm_num) (by norm_num [Finset.sum_range_succ, Nat.factorial])
    · rw [c7_L_mid (by norm_num) (by norm_num)]
      have h1 := c7_log_ge (x := 0.031 / 0.072) (c := 0.8432) (S := 2.3226) (by norm_num) (by norm_num)
        (by norm_num [Finset.sum_range_succ, Nat.factorial]) (by norm_num)
      have h2 := c7_log_ge (x := 0.945 * 0.0138 / 0.031) (c := 0.866) (S := 2.3772) (by norm_num) (by norm_num)
        (by norm_num [Finset.sum_range_succ, Nat.factorial]) (by norm_num)
      linarith only [h1, h2]
  rcases le_or_gt w 0.021 with h3 | h3
  · -- row 3
    refine c7_row04 (c0 := 0.945) (v := 0.0138) (W := 0.021) (Zm := 0.336) (Zp := 0.357) (p0 := 0.029) (R0 := 0.59)
      (Up := 0.334) (n := 0.897) (rm := 0.20) (Lp := 0.293) (m := 0.0754) pt al au b0 b2 ql (by norm_num) P9
      (by norm_num) h2.le h3 (by norm_num)
      (c7_pnum (c := 1.331) (by norm_num) (by norm_num) (by norm_num) (by norm_num)) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num [c7_V]) (by norm_num [c7_V]) (by norm_num) (by norm_num [c7_V])
      (by norm_num) (by norm_num) (by norm_num) ?_ ?_ (by norm_num) (fun _ => trivial) ?_ (by norm_num)
      (fun Q => r20 0.945 0.0138 Q (by norm_num)) (fun Q => m1 0.945 0.0138 0.021 Q (by norm_num) (by norm_num))
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    · refine c7_Z_lb (c := 0.699) (ex := 1.1458) (by norm_num) (by norm_num) (by norm_num) (by norm_num) ?_
        (by norm_num) (by norm_num)
      norm_num [Finset.sum_range_succ, Nat.factorial]
    · refine c7_Z_ub (c := 0.7447) (ex := 1.1377) (by norm_num) (by norm_num) (by norm_num) ?_ (by norm_num)
      exact c4_exp (by norm_num) (by norm_num) (by norm_num [Finset.sum_range_succ, Nat.factorial])
    · rw [show (0.945:ℝ) * 0.021 = 0.019845 by norm_num]; exact c7_L0198
  rcases le_or_gt w 0.027 with h4 | h4
  · -- row 4
    refine c7_row04 (c0 := 0.945) (v := 0.021) (W := 0.027) (Zm := 0.355) (Zp := 0.368) (p0 := 0.036) (R0 := 0.67)
      (Up := 0.354) (n := 0.881) (rm := 0.20) (Lp := 0.243) (m := 0.0586) pt al au b0 b2 ql (by norm_num) P9
      (by norm_num) h3.le h4 (by norm_num)
      (c7_pnum (c := 1.301) (by norm_num) (by norm_num) (by norm_num) (by norm_num)) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num [c7_V]) (by norm_num [c7_V]) (by norm_num) (by norm_num [c7_V])
      (by norm_num) (by norm_num) (by norm_num) ?_ ?_ (by norm_num) (fun _ => trivial) ?_ (by norm_num)
      (fun Q => r20 0.945 0.021 Q (by norm_num)) (fun Q h _ => m2 Q (le_trans (by norm_num) h))
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    · refine c7_Z_lb (c := 0.7445) (ex := 1.1376) (by norm_num) (by norm_num) (by norm_num) (by norm_num) ?_
        (by norm_num) (by norm_num)
      norm_num [Finset.sum_range_succ, Nat.factorial]
    · refine c7_Z_ub (c := 0.7733) (ex := 1.131) (by norm_num) (by norm_num) (by norm_num) ?_ (by norm_num)
      exact c4_exp (by norm_num) (by norm_num) (by norm_num [Finset.sum_range_succ, Nat.factorial])
    · rw [c7_L_mid (by norm_num) (by norm_num)]
      have h1 := c7_log_ge (x := 0.031 / 0.072) (c := 0.8432) (S := 2.3226) (by norm_num) (by norm_num)
        (by norm_num [Finset.sum_range_succ, Nat.factorial]) (by norm_num)
      have h2 := c7_log_ge (x := 0.945 * 0.027 / 0.031) (c := 0.1948) (S := 1.21499) (by norm_num) (by norm_num)
        (by norm_num [Finset.sum_range_succ, Nat.factorial]) (by norm_num)
      linarith only [h1, h2]
  rcases le_or_gt w 0.033 with h5 | h5
  · -- row 5
    refine c7_row04 (c0 := 0.945) (v := 0.027) (W := 0.033) (Zm := 0.367) (Zp := 0.377) (p0 := 0.043) (R0 := 0.72)
      (Up := 0.366) (n := 0.873) (rm := 0.20) (Lp := 0.203) (m := 0.0586) pt al au b0 b2 ql (by norm_num) P9
      (by norm_num) h4.le h5 (by norm_num)
      (c7_pnum (c := 1.278) (by norm_num) (by norm_num) (by norm_num) (by norm_num)) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num [c7_V]) (by norm_num [c7_V]) (by norm_num) (by norm_num [c7_V])
      (by norm_num) (by norm_num) (by norm_num) ?_ ?_ (by norm_num) (fun _ => trivial) ?_ (by norm_num)
      (fun Q => r20 0.945 0.027 Q (by norm_num)) (fun Q h _ => m2 Q (le_trans (by norm_num) h))
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    · refine c7_Z_lb (c := 0.7731) (ex := 1.1308) (by norm_num) (by norm_num) (by norm_num) (by norm_num) ?_
        (by norm_num) (by norm_num)
      norm_num [Finset.sum_range_succ, Nat.factorial]
    · refine c7_Z_ub (c := 0.7969) (ex := 1.1242) (by norm_num) (by norm_num) (by norm_num) ?_ (by norm_num)
      exact c4_exp (by norm_num) (by norm_num) (by norm_num [Finset.sum_range_succ, Nat.factorial])
    · rw [c7_L_top (by norm_num) (by norm_num)]
      have h1 := c7_log_ge (x := 0.945 * 0.033 / 0.072) (c := 0.8368) (S := 2.30881) (by norm_num) (by norm_num)
        (by norm_num [Finset.sum_range_succ, Nat.factorial]) (by norm_num)
      linarith only [h1]
  · -- row 6
    refine c7_row04 (c0 := 0.945) (v := 0.033) (W := 0.04) (Zm := 0.376) (Zp := 0.386) (p0 := 0.051) (R0 := 0.74)
      (Up := 0.373) (n := 0.875) (rm := 0.24) (Lp := 0.156) (m := 0.04872) pt al au b0 b2 ql (by norm_num) P9
      (by norm_num) h5.le w4 (by norm_num)
      (c7_pnum (c := 1.256) (by norm_num) (by norm_num) (by norm_num) (by norm_num)) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num [c7_V]) (by norm_num [c7_V]) (by norm_num) (by norm_num [c7_V])
      (by norm_num) (by norm_num) (by norm_num) ?_ ?_ (by norm_num) (fun _ => trivial) ?_ (by norm_num)
      (fun Q h h' => c7_r24 (le_trans (by norm_num) h) h') ?_
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    · refine c7_Z_lb (c := 0.7967) (ex := 1.1241) (by norm_num) (by norm_num) (by norm_num) (by norm_num) ?_
        (by norm_num) (by norm_num)
      norm_num [Finset.sum_range_succ, Nat.factorial]
    · refine c7_Z_ub (c := 0.8203) (ex := 1.1164) (by norm_num) (by norm_num) (by norm_num) ?_ (by norm_num)
      exact c4_exp (by norm_num) (by norm_num) (by norm_num [Finset.sum_range_succ, Nat.factorial])
    · rw [c7_L_top (by norm_num) (by norm_num)]
      have h1 := c7_log_ge (x := 0.945 * 0.04 / 0.072) (c := 0.6444) (S := 1.90477) (by norm_num) (by norm_num)
        (by norm_num [Finset.sum_range_succ, Nat.factorial]) (by norm_num)
      linarith only [h1]
    · intro Q h _
      have h' : 0.031 ≤ Q := le_trans (by norm_num) h
      have l := c7_L031.trans (c7_L_mono (by norm_num) h')
      have := mul_le_mul (show -c7_L Q ≤ 0.203 by linarith only [l]) (c7_r_bd Q).2 (c7_r_bd Q).1 (by norm_num)
      linarith only [this]

end
end Smol1
