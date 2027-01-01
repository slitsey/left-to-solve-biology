import Pos.C7b
/-! C7: interpolation in `b` at the same profile data, and the reduction to (5) (PAPER.md 4149-4214). -/
open MeasureTheory Set Filter Topology Real Bio.smoluchowski_self_similar_uniqueness
namespace Smol1
noncomputable section

/-- one step of the iteration of the slope bound, with `M ≤ 1` and `P ≤ 1.10 w` -/
lemma c7_step {a b P q u w M r W q0 m r' : ℝ} (A : Adm a b P q u w M) (al : 0.82 ≤ a) (au : a ≤ 0.85) (b0 : 0 < b)
    (hR : r * (1 - w) ≤ 1 - u) (hP : P ≤ 1.10 * w) (M1 : M ≤ 1) (hW : w ≤ W) (hq : q0 ≤ q) (r0 : 0 ≤ r)
    (W1 : 3.10 * W ≤ 1) (m0 : 0 ≤ m)
    (hm : (1 + 1.10 * W - r * (1 - 3.10 * W)) ^ 3 ≤ m ^ 20)
    (hr : r' * (m - q0) ≤ q0) (r0' : 0 ≤ r') : r' * (1 - w) ≤ 1 - u := by
  have w0 := A.w0
  have hc : P * max 1 M ^ b ≤ 1.10 * W := by
    rw [max_eq_left M1, one_rpow, mul_one]; linarith only [hP, hW]
  have h := c4_M A hR hc hW (by linarith only [W1]) r0
  have e : 1 + 1.10 * W - r * (1 - 2 * W - 1.10 * W) = 1 + 1.10 * W - r * (1 - 3.10 * W) := by ring
  rw [e] at h
  have Ms0 : 0 ≤ 1 + 1.10 * W - r * (1 - 3.10 * W) := A.M0.le.trans h
  refine c4_R A hq ?_ hr r0'
  refine (rpow_le_rpow_of_exponent_ge A.M0 M1 (show (0.15:ℝ) ≤ 1 - a by linarith only [au])).trans ?_
  refine (rpow_le_rpow A.M0.le h (by norm_num)).trans ?_
  exact c80_rpow_ub 3 20 Ms0 m0 (by norm_num) (by norm_num) hm

/-- the bounds on `R` of the final slope comparison of C6: `q ≥ .37`, `w ≤ .18`, `P ≤ 1.10 w` -/
lemma c7_R {a b P q u w M : ℝ} (pt : Pt a b P q u w M) (al : 0.82 ≤ a) (au : a ≤ 0.85) (b0 : 0 < b)
    (bu : b ≤ 0.13) (ql : 0.37 ≤ q) (w18 : w ≤ 0.18) (hP : P ≤ 1.10 * w) :
    0.57 * (1 - w) ≤ 1 - u ∧ (w ≤ 0.13 → M ≤ 1 ∧ 0.62 * (1 - w) ≤ 1 - u) := by
  have A := pt.adm
  have w0 := A.w0
  obtain ⟨M3, Mn, Mb, Mb'⟩ := c67_M pt al au b0 bu
  have R0 : 0.406 * (1 - w) ≤ 1 - u := c4_R A ql Mn (by norm_num) (by norm_num)
  have m0 : 0 ≤ max 1 M ^ b := rpow_nonneg (le_trans zero_le_one (le_max_left _ _)) _
  have PX : ∀ W : ℝ, w ≤ W → P * max 1 M ^ b ≤ 1.10 * W * 1.32 := by
    intro W hW
    exact mul_le_mul (by linarith only [hP, hW]) Mb'.le m0 (by linarith only [hW, w0])
  constructor
  · have h := c4_M (c := 0.262) A R0 ((PX 0.18 w18).trans (by norm_num)) w18 (by norm_num) (by norm_num)
    have h1 : M ≤ 1.109 := by norm_num at h; linarith only [h]
    have h2 : M ^ (1 - a) ≤ 1.019 := by
      refine (rpow_le_rpow A.M0.le h1 (by linarith only [au])).trans ?_
      refine (rpow_le_rpow_of_exponent_le (by norm_num) (show 1 - a ≤ 0.18 by linarith only [al])).trans ?_
      exact c80_rpow_ub 9 50 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    exact c4_R A ql h2 (by norm_num) (by norm_num)
  · intro w13
    have h := c4_M (c := 0.1888) A R0 ((PX 0.13 w13).trans (by norm_num)) w13 (by norm_num) (by norm_num)
    have M1 : M ≤ 1 := by norm_num at h; linarith only [h]
    refine ⟨M1, ?_⟩
    have R1 : 0.587 * (1 - w) ≤ 1 - u :=
      c4_R A ql (rpow_le_one A.M0.le M1 (by linarith only [au])) (by norm_num) (by norm_num)
    have hc : P * max 1 M ^ b ≤ 0.143 := by
      rw [max_eq_left M1, one_rpow, mul_one]; linarith only [hP, w13]
    have h' := c4_M A R1 hc w13 (by norm_num) (by norm_num)
    have M2 : M ≤ 0.793 := by norm_num at h'; linarith only [h']
    have h2 : M ^ (1 - a) ≤ 0.966 := by
      refine (rpow_le_rpow_of_exponent_ge A.M0 M1 (show (0.15:ℝ) ≤ 1 - a by linarith only [au])).trans ?_
      refine (rpow_le_rpow A.M0.le M2 (by norm_num)).trans ?_
      exact c80_rpow_ub 3 20 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    exact c4_R A ql h2 (by norm_num) (by norm_num)

lemma c7_exp_neg {t : ℝ} (t0 : 0 ≤ t) : exp (-t) ≤ 1 - t + t ^ 2 / 2 := by
  have h := quadratic_le_exp_of_nonneg t0
  have p : 0 < 1 + t + t ^ 2 / 2 := by positivity
  rw [exp_neg]
  refine (inv_anti₀ p h).trans ?_
  rw [inv_le_iff_one_le_mul₀ p]
  have := pow_nonneg t0 4
  nlinarith only [this]

/-- one row of the table: `ℓ ≥ log (U/q₀)`, `ν ≥ ℓ/a`, `col ≤ .50 - .09 μ` -/
lemma c7_row {a b P q u w M y G q0 W R0 U ℓ ν col : ℝ} (pt : Pt a b P q u w M) (al : 0.82 ≤ a) (au : a ≤ 0.85)
    (b0 : 0 < b) (b2 : b ≤ 0.09) (yl : -0.43 ≤ y) (yu : y ≤ 0.40) (H : -2 * y ≤ 0.85 - b - 0.76 * (1 - u) - w)
    (hq : q0 ≤ q) (q00 : 0 < q0) (hW : w ≤ W) (hR : R0 * (1 - w) ≤ 1 - u) (R00 : 0 ≤ R0) (R01 : R0 ≤ 1)
    (H0l : 0.09 ≤ 0.85 - 0.76 * R0) (H0u : 0.85 - 0.76 * R0 ≤ 0.54) (hU : 1 - R0 * (1 - W) ≤ U)
    (U0 : 0 < U) (hlog : U ≤ q0 * exp ℓ) (hν : ℓ ≤ ν * a)
    (hcol : 0.09 * (0.165 + 0.97 * (0.85 - 0.76 * R0) + ν) ≤ 0.50 - col) (hG : G ≤ col * w) :
    (1 - b / 0.09) * (w / 2) + b / 0.09 * G ≤ etaB b y * P - w / 2 := by
  have A := pt.adm
  have a0 : 0 < a := by linarith only [al]
  have w0 := A.w0
  have u0 : 0 < u := lt_of_lt_of_le A.w0 A.wu
  have q0' := A.Q0
  obtain ⟨H0, hH0⟩ : ∃ x, x = 0.85 - 0.76 * R0 := ⟨_, rfl⟩
  rw [← hH0] at H0l H0u hcol
  obtain ⟨β, hβ⟩ : ∃ x, x = 0.165 + 0.97 * H0 := ⟨_, rfl⟩
  rw [← hβ] at hcol
  have Hb : -2 * y ≤ H0 - b := by
    have p := mul_nonneg w0.le (show 0 ≤ 1 - 0.76 * R0 by linarith only [R01])
    linarith only [H, hR, hH0, p]
  -- η ≥ exp(-β b)
  have eta : exp (-(β * b)) ≤ etaB b y := by
    have pb := mul_nonneg b0.le (sub_nonneg.2 b2)
    have bb := pow_le_pow_left₀ b0.le b2 2
    have hb : b ^ 3 ≤ 0.09 * b ^ 2 := by
      rw [pow_succ]; exact (mul_le_mul_of_nonneg_left b2 (sq_nonneg b)).trans_eq (mul_comm _ _)
    have L1 : 0.40 + 0.97 * (H0 - b) ≤ 0.9238 := by linarith only [H0u, b0]
    have pos : 0 ≤ 1 - b ^ 2 - b * (0.40 + 0.97 * (H0 - b)) := by
      have := mul_le_mul_of_nonneg_left L1 b0.le
      linarith only [this, bb, b2]
    have m := c80_eta (b := b) (y := y) (Hm := H0 - b) (L := 0.40 + 0.97 * (H0 - b)) b0 (by linarith only [b2]) yl yu
      Hb (by linarith only [H0l, b2]) (by rw [max_eq_right (by linarith only [H0u, b0])]; linarith only []) pos
    refine le_trans (c7_exp_neg (mul_nonneg (by linarith only [hβ, H0l]) b0.le)) (le_trans ?_ m)
    have β0 : 0 ≤ β := by linarith only [hβ, H0l]
    have β1 : β ≤ 0.689 := by linarith only [hβ, H0u]
    have e : (1 + 0.29 * b) * (1 - b ^ 2 - b * (0.40 + 0.97 * (H0 - b))) - (1 - β * b + (β * b) ^ 2 / 2)
        = 0.055 * b - (0.29 * β + 0.09815 + β ^ 2 / 2) * b ^ 2 - 0.0087 * b ^ 3 := by
      have h0 : H0 = (β - 0.165) / 0.97 := by rw [hβ]; ring
      rw [h0]; ring
    have c1 : 0.29 * β + 0.09815 + β ^ 2 / 2 ≤ 0.54 := by
      have := pow_le_pow_left₀ β0 β1 2
      linarith only [this, β1]
    have c2 := mul_le_mul_of_nonneg_right c1 (sq_nonneg b)
    have c3 := mul_le_mul_of_nonneg_left b2 b0.le
    linarith only [e, c2, c3, hb, b0]
  -- P/w ≥ exp(-ν b)
  have uU : u ≤ U := by
    have p := mul_le_mul_of_nonneg_left (show 1 - W ≤ 1 - w by linarith only [hW]) R00
    linarith only [hR, hU, p]
  have Pw : w * exp (-(ν * b)) ≤ P := by
    have h1 := (c67_Pw pt al au b0 (by linarith only [b2])).1
    rw [le_div_iff₀ w0] at h1
    refine le_trans ?_ h1
    rw [mul_comm]
    refine mul_le_mul_of_nonneg_right ?_ w0.le
    rw [rpow_def_of_pos (div_pos q0' u0)]
    refine exp_le_exp.2 ?_
    have l1 : -ℓ ≤ log (q / u) := by
      have h2 : exp (-ℓ) ≤ q / u := by
        rw [le_div_iff₀ u0, exp_neg, inv_mul_le_iff₀ (exp_pos _)]
        exact uU.trans (hlog.trans (by rw [mul_comm]; exact mul_le_mul_of_nonneg_left hq (exp_pos _).le))
      have := log_le_log (exp_pos _) h2
      rwa [log_exp] at this
    have ba0 : 0 ≤ b / a := (div_pos b0 a0).le
    have l2 := mul_le_mul_of_nonneg_left l1 ba0
    have l3 : b / a * ℓ ≤ ν * b := by
      rw [div_mul_eq_mul_div, div_le_iff₀ a0]
      have := mul_le_mul_of_nonneg_left hν b0.le
      linarith only [this]
    linarith only [l2, l3]
  have prod : w * exp (-(b * (β + ν))) ≤ etaB b y * P := by
    have e : w * exp (-(b * (β + ν))) = exp (-(β * b)) * (w * exp (-(ν * b))) := by
      rw [show -(b * (β + ν)) = -(β * b) + -(ν * b) by ring, exp_add]; ring
    rw [e]
    exact mul_le_mul eta Pw (mul_nonneg w0.le (exp_pos _).le) ((exp_pos _).le.trans eta)
  have lin : w * (1 - b * (β + ν)) ≤ etaB b y * P := by
    refine le_trans (mul_le_mul_of_nonneg_left ?_ w0.le) prod
    have := add_one_le_exp (-(b * (β + ν)))
    linarith only [this]
  have b9 : 0 ≤ b / 0.09 := div_nonneg b0.le (by norm_num)
  have k1 : b * (β + ν) ≤ b / 0.09 * (0.50 - col) := by
    have := mul_le_mul_of_nonneg_left hcol b9
    refine le_trans (le_of_eq ?_) this
    ring
  have k2 := mul_le_mul_of_nonneg_left k1 w0.le
  have k3 := mul_le_mul_of_nonneg_left hG b9
  linarith only [lin, k2, k3]

/-- (4) -/
lemma c7_four {a b P q u w M y : ℝ} (pt : Pt a b P q u w M) (al : 0.82 ≤ a) (au : a ≤ 0.85)
    (b0 : 0 < b) (b2 : b ≤ 0.09) (yl : -0.43 ≤ y) (yu : y ≤ 0.40) (H85 : -2 * y ≤ 0.85)
    (H : -2 * y ≤ 0.85 - b - 0.76 * (1 - u) - w) (ql : 0.29 ≤ q) :
    (1 - b / 0.09) * (w / 2) + b / 0.09 * max (0.90 * q - 0.333) 0 ≤ etaB b y * P - w / 2 := by
  have A := pt.adm
  have a0 : 0 < a := by linarith only [al]
  have w0 := A.w0
  have q0 := A.Q0
  have u1 := A.u1
  have P0 := A.P0
  have b13 : b ≤ 0.13 := by linarith only [b2]
  have b9 : 0 ≤ b / 0.09 := div_nonneg b0.le (by norm_num)
  have b91 : b / 0.09 ≤ 1 := by rw [div_le_one (by norm_num)]; exact b2
  have eb : b / 0.09 * 0.09 = b := by field_simp
  have qu : q ≤ 0.4204 := (c67_q pt al au).1
  have qb : 0 < q ^ (b / a) := rpow_pos_of_pos q0 _
  have Pq := P_ge A b0 a0
  -- `P/w ≥ 1 - c b` from `q ≥ q₀`
  have low : ∀ q1 c : ℝ, 0 < q1 → q1 ≤ q → -(c * 0.82) ≤ log q1 → 0 ≤ c → w * (1 - c * b) ≤ P := by
    intro q1 c q10 h1 h2 c0
    refine le_trans (mul_le_mul_of_nonneg_left ?_ w0.le) Pq
    rw [rpow_def_of_pos q0]
    refine le_trans ?_ (add_one_le_exp _)
    have l1 : -(c * 0.82) ≤ log q := h2.trans (log_le_log q10 h1)
    have l2 : -(c * b) ≤ log q * (b / a) := by
      rw [mul_div_assoc', le_div_iff₀ a0]
      have m1 := mul_le_mul_of_nonneg_right l1 b0.le
      have m2 := mul_le_mul_of_nonneg_left al (mul_nonneg c0 b0.le)
      linarith only [m1, m2]
    linarith only [l2]
  -- a lower bound for `S` from one for `η`
  have Sge : ∀ η0 r : ℝ, 0 ≤ η0 → η0 ≤ etaB b y → 0 ≤ r → w * r ≤ P → w * (η0 * r) ≤ etaB b y * P := by
    intro η0 r η00 h1 r0 h2
    have := mul_le_mul h1 h2 (mul_nonneg w0.le r0) (η00.trans h1)
    linarith only [this]
  have half : ∀ G : ℝ, w / 2 ≤ etaB b y * P - w / 2 → G ≤ w / 2 →
      (1 - b / 0.09) * (w / 2) + b / 0.09 * G ≤ etaB b y * P - w / 2 := by
    intro G h1 h2
    have := mul_le_mul_of_nonneg_left h2 b9
    linarith only [h1, this]
  have E152 := (c7_eta b0 b2 yl yu H85).2
  have b152 : 0 ≤ 1 - 1.52 * b := by linarith only [b2]
  rcases le_or_gt q 0.37 with q37 | q37
  · have e : max (0.90 * q - 0.333) 0 = 0 := max_eq_right (by linarith only [q37])
    rw [e, mul_zero, add_zero]
    have lg : -(1.52 * 0.82) ≤ log (0.29:ℝ) := by
      have := c7_log_ge (x := 0.29) (c := 1.2464) (S := 3.45) (by norm_num) (by norm_num)
        (by norm_num [Finset.sum_range_succ, Nat.factorial]) (by norm_num)
      linarith only [this]
    have h := Sge _ _ b152 E152 b152 (low 0.29 1.52 (by norm_num) ql lg (by norm_num))
    have c : 1 - b / 0.09 * (1 / 2) ≤ (1 - 1.52 * b) * (1 - 1.52 * b) - 1 / 2 + 1 / 2 * (1 - b / 0.09) * 0 + 1 / 2 := by
      have := sq_nonneg b
      linarith only [this, eb, b0]
    have c' := mul_le_mul_of_nonneg_left c w0.le
    linarith only [h, c']
  · have G0 : max (0.90 * q - 0.333) 0 = 0.90 * q - 0.333 := max_eq_left (by linarith only [q37])
    rw [G0]
    have q37' : 0.37 ≤ q := q37.le
    have Gc : 0.90 * q - 0.333 ≤ 0.04536 := by linarith only [qu]
    obtain ⟨M3, Mn, Mb, Mb'⟩ := c67_M pt al au b0 b13
    have R0 : 0.406 * (1 - w) ≤ 1 - u := c4_R A q37' Mn (by norm_num) (by norm_num)
    have H542 : -2 * y ≤ 0.542 := by
      have p := mul_nonneg w0.le (show (0:ℝ) ≤ 1 - 0.76 * 0.406 by norm_num)
      linarith only [H, R0, p, b0]
    have E76 : 1 - 0.76 * b ≤ etaB b y := by
      have pb := mul_nonneg b0.le (sub_nonneg.2 b2)
      have bb := pow_le_pow_left₀ b0.le b2 2
      have hb : b ^ 3 ≤ 0.09 * b ^ 2 := by
        rw [pow_succ]; exact (mul_le_mul_of_nonneg_left b2 (sq_nonneg b)).trans_eq (mul_comm _ _)
      have m := c80_eta (b := b) (y := y) (Hm := 0.542) (L := 0.93) b0 (by linarith only [b2]) yl yu H542 (by norm_num)
        (by norm_num [max_def]) (by linarith only [bb, b2])
      refine le_trans ?_ m
      linarith only [hb, bb, b2, b0, pb]
    have b76 : 0 ≤ 1 - 0.76 * b := by linarith only [b2]
    rcases le_or_gt (1.10 * w) P with hP | hP
    · refine half _ ?_ ?_
      · have h := Sge _ 1.10 b76 E76 (by norm_num) (by linarith only [hP])
        have p := mul_le_mul_of_nonneg_left (show 1 ≤ (1 - 0.76 * b) * 1.10 by linarith only [b2]) w0.le
        linarith only [h, p]
      · have t := (c67_three pt al au).2.1
        linarith only [t, w0]
    · rcases le_or_gt 0.18 w with w18 | w18
      · have lg : -(1.22 * 0.82) ≤ log (0.37:ℝ) := by
          have := c7_log_ge (x := 0.37) (c := 1.0004) (S := 2.71) (by norm_num) (by norm_num)
            (by norm_num [Finset.sum_range_succ, Nat.factorial]) (by norm_num)
          linarith only [this]
        have b122 : 0 ≤ 1 - 1.22 * b := by linarith only [b2]
        have h := Sge _ _ b76 E76 b122 (low 0.37 1.22 (by norm_num) q37' lg (by norm_num))
        have c : 1 - 1.98 * b ≤ (1 - 0.76 * b) * (1 - 1.22 * b) := by
          have := sq_nonneg b
          linarith only [this]
        have c' := mul_le_mul_of_nonneg_left c w0.le
        have g1 : 0.90 * q - 0.333 ≤ 0.3218 * w := by linarith only [Gc, w18]
        have g2 := mul_le_mul_of_nonneg_left (show 0.1782 * w ≤ w / 2 - (0.90 * q - 0.333) by linarith only [g1]) b9
        have e : b / 0.09 * (0.1782 * w) = 1.98 * b * w := by
          linear_combination (1.98 * w) * eb
        linarith only [h, c', g2, e]
      · obtain ⟨R57, R62⟩ := c7_R pt al au b0 b13 q37' w18.le hP.le
        have tan := c67_three pt al au
        rcases le_or_gt 0.13 w with w13 | w13
        · -- first row
          exact c7_row (q0 := 0.37) (W := 0.18) (R0 := 0.57) (U := 0.533) (ℓ := 0.366) (ν := 0.4464) (col := 0.400)
            pt al au b0 b2 yl yu H q37' (by norm_num) w18.le R57 (by norm_num) (by norm_num) (by norm_num)
            (by norm_num) (by norm_num) (by norm_num)
            (le_trans (show (0.533:ℝ) ≤ 0.37 * 1.4418 by norm_num) (mul_le_mul_of_nonneg_left
              (c80_exp_le (by norm_num) (by norm_num [Finset.sum_range_succ, Nat.factorial])) (by norm_num)))
            (by linarith only [al]) (by norm_num) (by linarith only [Gc, w13])
        · obtain ⟨M1, R2⟩ := R62 w13.le
          have row2 : 0.90 * q - 0.333 ≤ 0.420 * w →
              (1 - b / 0.09) * (w / 2) + b / 0.09 * (0.90 * q - 0.333) ≤ etaB b y * P - w / 2 := by
            intro hG
            exact c7_row (q0 := 0.37) (W := 0.13) (R0 := 0.62) (U := 0.461) (ℓ := 0.22) (ν := 0.2683) (col := 0.420)
              pt al au b0 b2 yl yu H q37' (by norm_num) w13.le R2 (by norm_num) (by norm_num) (by norm_num)
              (by norm_num) (by norm_num) (by norm_num)
              (le_trans (show (0.461:ℝ) ≤ 0.37 * 1.246 by norm_num) (mul_le_mul_of_nonneg_left
                (c80_exp_le (by norm_num) (by norm_num [Finset.sum_range_succ, Nat.factorial])) (by norm_num)))
              (by linarith only [al]) (by norm_num) hG
          rcases le_or_gt q 0.39 with q39 | q39
          · refine row2 ?_
            rcases le_or_gt 0.045 w with c | c
            · linarith only [q39, c]
            · have t := tan.1
              linarith only [t, c, w0]
          · have q39' : 0.39 ≤ q := q39.le
            have R639 : 0.639 * (1 - w) ≤ 1 - u :=
              c4_R A q39' (rpow_le_one A.M0.le M1 (by linarith only [au])) (by norm_num) (by norm_num)
            have row5 : w ≤ 0.13 → 0.90 * q - 0.333 ≤ 0.445 * w →
                (1 - b / 0.09) * (w / 2) + b / 0.09 * (0.90 * q - 0.333) ≤ etaB b y * P - w / 2 := by
              intro c hG
              have R := c7_step (r := 0.639) (W := 0.13) (q0 := 0.39) (m := 0.9600) (r' := 0.680) A al au b0 R639 hP.le
                M1 c q39' (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
              exact c7_row (q0 := 0.39) (W := 0.13) (R0 := 0.680) (U := 0.409) (ℓ := 0.048) (ν := 0.0586) (col := 0.445)
                pt al au b0 b2 yl yu H q39' (by norm_num) c R (by norm_num) (by norm_num) (by norm_num)
                (by norm_num) (by norm_num) (by norm_num)
                (le_trans (show (0.409:ℝ) ≤ 0.39 * 1.049 by norm_num) (mul_le_mul_of_nonneg_left
                  (c80_exp_le (by norm_num) (by norm_num [Finset.sum_range_succ, Nat.factorial])) (by norm_num)))
                (by linarith only [al]) (by norm_num) hG
            rcases le_or_gt w 0.08 with c8 | c8
            · have R1 := c7_step (r := 0.639) (W := 0.08) (q0 := 0.39) (m := 0.9282) (r' := 0.723) A al au b0 R639 hP.le
                M1 c8 q39' (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
              have R := c7_step (r := 0.723) (W := 0.08) (q0 := 0.39) (m := 0.9129) (r' := 0.744) A al au b0 R1 hP.le
                M1 c8 q39' (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
              have t := tan.2.1
              exact c7_row (q0 := 0.39) (W := 0.08) (R0 := 0.744) (U := 0.316) (ℓ := -0.21) (ν := -0.2470) (col := 0.480)
                pt al au b0 b2 yl yu H q39' (by norm_num) c8 R (by norm_num) (by norm_num) (by norm_num)
                (by norm_num) (by norm_num) (by norm_num)
                (by
                  rw [exp_neg, ← div_eq_mul_inv, le_div_iff₀ (exp_pos _)]
                  exact le_trans (mul_le_mul_of_nonneg_left (c4_exp (y := 1.2338) (by norm_num) (by norm_num)
                    (by norm_num [Finset.sum_range_succ, Nat.factorial])) (by norm_num)) (by norm_num))
                (by linarith only [au]) (by norm_num) (by linarith only [t, w0])
            rcases le_or_gt w 0.095 with c95 | c95
            · have R1 := c7_step (r := 0.639) (W := 0.095) (q0 := 0.39) (m := 0.9384) (r' := 0.709) A al au b0 R639 hP.le
                M1 c95 q39' (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
              have R := c7_step (r := 0.709) (W := 0.095) (q0 := 0.39) (m := 0.9273) (r' := 0.723) A al au b0 R1 hP.le
                M1 c95 q39' (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
              have t := tan.2.2
              exact c7_row (q0 := 0.39) (W := 0.095) (R0 := 0.723) (U := 0.346) (ℓ := -0.1197) (ν := -0.1408) (col := 0.470)
                pt al au b0 b2 yl yu H q39' (by norm_num) c95 R (by norm_num) (by norm_num) (by norm_num)
                (by norm_num) (by norm_num) (by norm_num)
                (by
                  rw [exp_neg, ← div_eq_mul_inv, le_div_iff₀ (exp_pos _)]
                  exact le_trans (mul_le_mul_of_nonneg_left (c4_exp (y := 1.127161) (by norm_num) (by norm_num)
                    (by norm_num [Finset.sum_range_succ, Nat.factorial])) (by norm_num)) (by norm_num))
                (by linarith only [au]) (by norm_num) (by linarith only [t, c8])
            rcases le_or_gt w 0.11 with c11 | c11
            · rcases le_or_gt q 0.41 with q41 | q41
              · exact row2 (by linarith only [q41, c95])
              · have q41' : 0.41 ≤ q := q41.le
                have R0' : 0.694 * (1 - w) ≤ 1 - u :=
                  c4_R A q41' (rpow_le_one A.M0.le M1 (by linarith only [au])) (by norm_num) (by norm_num)
                have R := c7_step (r := 0.694) (W := 0.11) (q0 := 0.41) (m := 0.9404) (r' := 0.772) A al au b0 R0' hP.le
                  M1 c11 q41' (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
                exact c7_row (q0 := 0.41) (W := 0.11) (R0 := 0.772) (U := 0.314) (ℓ := -0.2667) (ν := -0.3137) (col := 0.485)
                  pt al au b0 b2 yl yu H q41' (by norm_num) c11 R (by norm_num) (by norm_num) (by norm_num)
                  (by norm_num) (by norm_num) (by norm_num)
                  (by
                    rw [exp_neg, ← div_eq_mul_inv, le_div_iff₀ (exp_pos _)]
                    exact le_trans (mul_le_mul_of_nonneg_left (c4_exp (y := 1.3057) (by norm_num) (by norm_num)
                      (by norm_num [Finset.sum_range_succ, Nat.factorial])) (by norm_num)) (by norm_num))
                  (by linarith only [au]) (by norm_num) (by linarith only [Gc, c95])
            · exact row5 w13.le (by linarith only [Gc, c11])

/-- sufficiency of (5) for `q ≥ .29` -/
lemma c7_suff {b E q w g d t δ HH J L r l A S : ℝ} (ql : 0.29 ≤ q) (qu : q ≤ 0.4204) (b0 : 0 < b) (b2 : b ≤ 0.09)
    (E0 : 0 ≤ E) (E3 : E ≤ 0.03) (hl : l = 1 - b / 0.09) (A1 : 1.096 + 0.80 * E ≤ A) (w0 : 0 ≤ w)
    (four : l * (w / 2) + b / 0.09 * max (0.90 * q - 0.333) 0 ≤ S)
    (hX : d - 0.5 + (0.15 + E) / 2 = 0.425 - b - E / 2) (r0 : 0 ≤ r) (r1 : r ≤ 0.24) (g1 : g ≤ 1)
    (hr : r ≠ 0 → 0.09 < g) (hδ : δ = l / (1 + 5 * E) * r * (g - b) / 2)
    (H : HH ≤ (d - 0.5) * (1.154 + 1.50 * E) + (1.29 + 1.50 * E) * max δ 0)
    (two : t + (1.154 + 1.50 * E) * (d - 0.5) + 2 * J ≤ 1.333 - 3.806 * b - 1.609 * E)
    (five : 0.81 * q * L ^ 2 < 0.4658 + 0.548 * w - 1.333 * q + 0.275 * r * (g - 0.09)) :
    2 * q * J + 0.81 * q * l * L ^ 2 < A * (d - 0.5 + (0.15 + E) / 2 + S + δ) - q * (t + HH) := by
  have q0 : 0 < q := by linarith only [ql]
  have b9 : 0 ≤ b / 0.09 := div_nonneg b0.le (by norm_num)
  have eb : b = 0.09 * (1 - l) := by rw [hl]; ring
  have l0 : 0 ≤ l := by
    have : b / 0.09 ≤ 1 := by rw [div_le_one (by norm_num)]; exact b2
    linarith only [hl, this]
  have l1 : l ≤ 1 := by linarith only [hl, b9]
  have e9 : b / 0.09 = 1 - l := by rw [hl]; ring
  rw [e9] at four
  obtain ⟨G, hG⟩ : ∃ x, x = max (0.90 * q - 0.333) 0 := ⟨_, rfl⟩
  rw [← hG] at four
  have G0 : 0 ≤ G := by rw [hG]; exact le_max_right _ _
  have G1 : 0.90 * q - 0.333 ≤ G := by rw [hG]; exact le_max_left _ _
  have S0 : 0 ≤ S := by
    have p1 := mul_nonneg l0 (show 0 ≤ w / 2 by linarith only [w0])
    have p2 := mul_nonneg (sub_nonneg.2 l1) G0
    linarith only [four, p1, p2]
  have d5 : 0 < 1 + 5 * E := by linarith only [E0]
  -- the derivative gain
  have gain : 0 ≤ δ ∧ 0.275 * l * r * (g - 0.09) - (if 0.35 < q then 0.33 * l * E else 0)
      ≤ A * δ - q * (1.29 + 1.50 * E) * δ := by
    have loss0 : 0 ≤ (if 0.35 < q then 0.33 * l * E else 0) := by
      split_ifs
      · exact mul_nonneg (mul_nonneg (by norm_num) l0) E0
      · exact le_rfl
    rcases eq_or_ne r 0 with h | h
    · have d0 : δ = 0 := by rw [hδ, h]; ring
      rw [d0, h]
      exact ⟨le_rfl, by linarith only [loss0]⟩
    have g9 := hr h
    have gb : 0 ≤ g - b := by linarith only [g9, b2]
    obtain ⟨X, hX'⟩ : ∃ x, x = l * r * (g - b) := ⟨_, rfl⟩
    have X0 : 0 ≤ X := by rw [hX']; exact mul_nonneg (mul_nonneg l0 r0) gb
    have eδ : δ = X / (2 * (1 + 5 * E)) := by rw [hδ, hX']; field_simp
    have δ0 : 0 ≤ δ := by rw [eδ]; exact div_nonneg X0 (by linarith only [d5])
    refine ⟨δ0, ?_⟩
    have sub : 0.275 * l * r * (g - 0.09) ≤ 0.275 * X := by
      have := mul_le_mul_of_nonneg_left (show g - 0.09 ≤ g - b by linarith only [b2]) (mul_nonneg l0 r0)
      rw [hX']; linarith only [this]
    have Xe : X = 2 * (1 + 5 * E) * δ := by rw [eδ]; field_simp
    have key : ∀ Φ : ℝ, Φ ≤ A - q * (1.29 + 1.50 * E) → Φ * δ ≤ A * δ - q * (1.29 + 1.50 * E) * δ := by
      intro Φ h
      have := mul_le_mul_of_nonneg_right h δ0
      linarith only [this]
    split_ifs with c
    · have Φ : 0.55 ≤ A - q * (1.29 + 1.50 * E) := by
        have := mul_le_mul_of_nonneg_right qu (show 0 ≤ 1.29 + 1.50 * E by linarith only [E0])
        linarith only [this, A1, E0]
      have k := key _ Φ
      have X1 : X ≤ 0.24 * l := by
        have p1 := mul_le_mul_of_nonneg_left (show g - b ≤ 1 by linarith only [g1, b0]) (mul_nonneg l0 r0)
        have p2 := mul_le_mul_of_nonneg_left r1 l0
        rw [hX']; linarith only [p1, p2]
      have c1 := mul_le_mul_of_nonneg_right X1 E0
      have c2 : 0.55 * δ = 0.275 * X - 0.275 * (10 * E * δ) := by rw [Xe]; ring
      have c3 : 10 * E * δ ≤ 5 * E * X := by
        have p := mul_nonneg (mul_nonneg E0 E0) δ0
        rw [Xe]; linarith only [p]
      have lE := mul_nonneg l0 E0
      linarith only [sub, k, c1, c2, c3, lE]
    · have q35 : q ≤ 0.35 := not_lt.1 c
      have Φ : 0.55 * (1 + 5 * E) ≤ A - q * (1.29 + 1.50 * E) := by
        have := mul_le_mul_of_nonneg_right q35 (show 0 ≤ 1.29 + 1.50 * E by linarith only [E0])
        linarith only [this, A1, E3]
      have k := key _ Φ
      have c2 : 0.55 * (1 + 5 * E) * δ = 0.275 * X := by rw [Xe]; ring
      linarith only [sub, k, c2]
  obtain ⟨δ0, gain⟩ := gain
  rw [max_eq_left δ0] at H
  have loss : (if 0.35 < q then 0.33 * l * E else 0) ≤ E * (1.609 * q - 0.22 - 0.80 * b) := by
    split_ifs with c
    · rw [show 0.33 * l * E = E * (0.33 * l) by ring]
      refine mul_le_mul_of_nonneg_left ?_ E0
      have e : l = 1 - b / 0.09 := hl
      linarith only [c, b0, e, e9, eb]
    · exact mul_nonneg E0 (by linarith only [ql, b2])
  have main : 1.096 * (0.425 - b + S) + E * (-0.22 - 0.80 * b)
      ≤ A * (d - 0.5 + (0.15 + E) / 2 + S) := by
    rw [hX]
    have X0 : 0 ≤ 0.425 - b - E / 2 + S := by linarith only [b2, E3, S0]
    refine le_trans ?_ (mul_le_mul_of_nonneg_right A1 X0)
    have p1 := mul_le_mul_of_nonneg_left E3 E0
    have p2 := mul_nonneg E0 S0
    linarith only [p1, p2, E0]
  have br : 0 < 1.096 * (0.335 + G) - 0.99046 * q := by
    rcases le_or_gt 0.37 q with c | c
    · linarith only [G1, qu]
    · linarith only [G0, c]
  have aff : l * (0.4658 + 0.548 * w - 1.333 * q) + (1 - l) * (1.096 * (0.335 + G) - 0.99046 * q)
      ≤ 1.096 * (0.425 - b + S) - q * (1.333 - 3.806 * b) := by
    have := mul_le_mul_of_nonneg_left four (show (0:ℝ) ≤ 1.096 by norm_num)
    have p := mul_nonneg (sub_nonneg.2 l1) q0.le
    rw [eb]; linarith only [this, p]
  have pos : 0 < l * (0.4658 + 0.548 * w - 1.333 * q + 0.275 * r * (g - 0.09) - 0.81 * q * L ^ 2)
      + (1 - l) * (1.096 * (0.335 + G) - 0.99046 * q) := by
    rcases eq_or_lt_of_le l0 with h | h
    · rw [← h]; linarith only [br]
    · have p1 := mul_pos h (show 0 < 0.4658 + 0.548 * w - 1.333 * q + 0.275 * r * (g - 0.09) - 0.81 * q * L ^ 2 by
        linarith only [five])
      have p2 := mul_nonneg (sub_nonneg.2 l1) br.le
      linarith only [p1, p2]
  have m2 := mul_le_mul_of_nonneg_left two q0.le
  have m3 := mul_le_mul_of_nonneg_left H q0.le
  linarith only [gain, loss, main, aff, pos, m2, m3]

end
end Smol1
