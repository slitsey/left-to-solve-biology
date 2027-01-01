import Pos.C80e
/-! C4 (PAPER.md 3600-3738): the gain at high `q`. -/
open MeasureTheory Set Filter Topology Real Bio.smoluchowski_self_similar_uniqueness
namespace Smol1
noncomputable section

/-- `(w/w0)^α e^{w0-w}` lies below its tangent at `w0` -/
lemma c4_tang {α w0 w : ℝ} (w00 : 0 < w0) (w01 : w0 ≤ α) (α1 : α ≤ 1) (hw : 0 < w) :
    (w / w0) ^ α * exp (w0 - w) ≤ 1 + (α / w0 - 1) * (w - w0) := by
  obtain ⟨τ, hτ⟩ : ∃ x, x = w / w0 - 1 := ⟨_, rfl⟩
  have τ1 : -1 ≤ τ := by
    have : 0 ≤ w / w0 := (div_pos hw w00).le
    linarith only [this, hτ]
  have e1 : w / w0 = 1 + τ := by linarith only [hτ]
  have e2 : w0 - w = -(w0 * τ) := by rw [hτ]; field_simp; ring
  have e3 : (α / w0 - 1) * (w - w0) = (α - w0) * τ := by rw [hτ]; field_simp
  rw [e1, e2, e3, exp_neg, ← div_eq_mul_inv, div_le_iff₀ (exp_pos _)]
  have B := rpow_one_add_le_one_add_mul_self τ1 (p := α) (by linarith only [w00, w01]) α1
  have n : 0 ≤ 1 + (α - w0) * τ := by
    have m := mul_le_mul_of_nonneg_left τ1 (show 0 ≤ α - w0 by linarith only [w01])
    linarith only [m, w00, α1]
  have E := mul_le_mul_of_nonneg_left (add_one_le_exp (w0 * τ)) n
  have sq := mul_nonneg (mul_nonneg (sub_nonneg.2 w01) w00.le) (sq_nonneg τ)
  refine B.trans (le_trans ?_ E)
  linear_combination sq

/-- a line above the height bound `q ≤ .424 (w/.15)^.15 e^{.15-w}` -/
lemma c4_line {q w w0 c ex V : ℝ} (w00 : 0 < w0) (w01 : w0 ≤ 0.15) (hw : 0 < w) (hq : q ≤ 0.424)
    (hW : w ≤ 0.15 → q ≤ 0.424 * (w / 0.15) ^ (0.15 : ℝ) * exp (0.15 - w))
    (hc : (w0 / 0.15) ^ (0.15 : ℝ) ≤ c) (hex : exp (0.15 - w0) ≤ ex) (hV : 0.424 * c * ex ≤ V) (V0 : 0 ≤ V)
    (top : 0.424 ≤ V * (1 + (0.15 / w0 - 1) * (0.15 - w0))) : q ≤ V * (1 + (0.15 / w0 - 1) * (w - w0)) := by
  rcases le_or_gt w 0.15 with h | h
  · have T := c4_tang (α := 0.15) w00 w01 (by norm_num) hw
    refine (hW h).trans ?_
    have a0 : 0 ≤ (w0 / 0.15) ^ (0.15 : ℝ) := rpow_nonneg (div_nonneg w00.le (by norm_num)) _
    have a1 : 0 ≤ (w / w0) ^ (0.15 : ℝ) := rpow_nonneg (div_pos hw w00).le _
    have e : 0.424 * (w / 0.15) ^ (0.15 : ℝ) * exp (0.15 - w)
        = (0.424 * (w0 / 0.15) ^ (0.15 : ℝ) * exp (0.15 - w0)) * ((w / w0) ^ (0.15 : ℝ) * exp (w0 - w)) := by
      have m : (w / 0.15) ^ (0.15 : ℝ) = (w0 / 0.15) ^ (0.15 : ℝ) * (w / w0) ^ (0.15 : ℝ) := by
        rw [← mul_rpow (div_nonneg w00.le (by norm_num)) (div_pos hw w00).le]
        congr 1; field_simp
      have n : exp (0.15 - w) = exp (0.15 - w0) * exp (w0 - w) := by rw [← exp_add]; congr 1; ring
      rw [m, n]; ring
    rw [e]
    have k : 0.424 * (w0 / 0.15) ^ (0.15 : ℝ) * exp (0.15 - w0) ≤ V := by
      refine le_trans ?_ hV
      exact mul_le_mul (mul_le_mul_of_nonneg_left hc (by norm_num)) hex (exp_pos _).le
        (mul_nonneg (by norm_num) (a0.trans hc))
    exact mul_le_mul k T (mul_nonneg a1 (exp_pos _).le) V0
  · refine hq.trans (top.trans (mul_le_mul_of_nonneg_left ?_ V0))
    have s : 0 ≤ 0.15 / w0 - 1 := by
      rw [sub_nonneg, le_div_iff₀ w00]; linarith only [w01]
    have := mul_le_mul_of_nonneg_left (show 0.15 - w0 ≤ w - w0 by linarith only [h]) s
    linarith only [this]

lemma c4_exp {x y : ℝ} (x0 : 0 ≤ x) (x1 : x ≤ 1) (h : (∑ i ∈ Finset.range 4, x ^ i / i.factorial) + x ^ 4 * 5 / 96 ≤ y) :
    exp x ≤ y := by
  refine (exp_bound' x0 x1 (n := 4) (by norm_num)).trans (le_trans (le_of_eq ?_) h)
  norm_num [Nat.factorial]

lemma c4_R {a b P q u w M q0 Mn R0 : ℝ} (A : Adm a b P q u w M) (hq : q0 ≤ q) (hM : M ^ (1 - a) ≤ Mn)
    (h : R0 * (Mn - q0) ≤ q0) (R00 : 0 ≤ R0) : R0 * (1 - w) ≤ 1 - u := by
  have g := R_ge A
  have w1 : 0 < 1 - w := by linarith only [A.wu, A.u1]
  have g0 : 0 < 1 - u := by linarith only [A.u1]
  have g' : q * (1 - w) ≤ (Mn - q) * (1 - u) :=
    g.trans (mul_le_mul_of_nonneg_right (by linarith only [hM]) g0.le)
  have pos : 0 < Mn - q := pos_of_mul_pos_left (lt_of_lt_of_le (mul_pos A.Q0 w1) g') g0.le
  have k : R0 * (Mn - q) ≤ q := by
    have := mul_le_mul_of_nonneg_left (show Mn - q ≤ Mn - q0 by linarith only [hq]) R00
    linarith only [this, h, hq]
  have m := mul_le_mul_of_nonneg_right k w1.le
  refine le_of_mul_le_mul_left ?_ pos
  linear_combination m + g'

lemma c4_M {a b P q u w M R0 W c : ℝ} (A : Adm a b P q u w M) (hR : R0 * (1 - w) ≤ 1 - u)
    (hc : P * max 1 M ^ b ≤ c) (hW : w ≤ W) (h : c + 2 * W ≤ 1) (R00 : 0 ≤ R0) :
    M ≤ 1 + c - R0 * (1 - 2 * W - c) := by
  have m := A.M3
  have w1 : 0 < 1 - w := by linarith only [A.wu, A.u1]
  have r : R0 ≤ (1 - u) / (1 - w) := by rw [le_div_iff₀ w1]; exact hR
  have n : 1 + P * max 1 M ^ b - 2 * (1 - w) ≤ -(1 - 2 * W - c) := by linarith only [hc, hW]
  have p := mul_le_mul_of_nonneg_right n (R00.trans r)
  have q := mul_le_mul_of_nonneg_left r (show 0 ≤ 1 - 2 * W - c by linarith only [h])
  linarith only [m, p, q, hc]

lemma c4_eta {b y Hm bm η0 : ℝ} (b0 : 0 < b) (bb : b ≤ bm) (bm2 : bm ≤ 0.2) (yl : -0.43 ≤ y) (yu : y ≤ 0.40)
    (H : -2 * y ≤ Hm) (H0 : 0 ≤ Hm) (H5 : Hm ≤ 0.54) (val : η0 ≤ (1 + 0.29 * bm) * (1 - bm ^ 2 - bm * (0.40 + 0.97 * Hm)))
    (η00 : 0 < η0) : η0 ≤ etaB b y := by
  obtain ⟨L, hL⟩ : ∃ x, x = 0.40 + 0.97 * Hm := ⟨_, rfl⟩
  rw [← hL] at val
  have bm0 : 0 < bm := b0.trans_le bb
  have L1 : 0 ≤ L - 0.29 := by linarith only [hL, H0]
  have L2 : 0 ≤ 1 + 0.29 * L := by linarith only [hL, H0]
  have mono : (1 + 0.29 * bm) * (1 - bm ^ 2 - bm * L) ≤ (1 + 0.29 * b) * (1 - b ^ 2 - b * L) := by
    have e' : (1 + 0.29 * b) * (1 - b ^ 2 - b * L) - (1 + 0.29 * bm) * (1 - bm ^ 2 - bm * L)
        = (bm - b) * ((L - 0.29) + (bm + b) * (1 + 0.29 * L) + 0.29 * (bm ^ 2 + bm * b + b ^ 2)) := by ring
    have n : 0 ≤ (bm - b) * ((L - 0.29) + (bm + b) * (1 + 0.29 * L) + 0.29 * (bm ^ 2 + bm * b + b ^ 2)) :=
      mul_nonneg (by linarith only [bb]) (by positivity)
    linarith only [e', n]
  have pos := val.trans mono
  have pos' : 0 ≤ 1 - b ^ 2 - b * L :=
    (pos_of_mul_pos_right (lt_of_lt_of_le η00 pos) (by linarith only [b0])).le
  refine pos.trans (c80_eta b0 (by linarith only [bb, bm2]) yl yu H H0 ?_ pos')
  rw [max_eq_right (by linarith only [H5]), hL]
  linarith only

lemma c4_P {P w X r : ℝ} (P0 : 0 < P) (h : w ≤ P * X) (hX : X ≤ r⁻¹) (r0 : 0 < r) : r * w ≤ P := by
  have := mul_le_mul_of_nonneg_left (h.trans (mul_le_mul_of_nonneg_left hX P0.le)) r0.le
  refine this.trans (le_of_eq ?_)
  have := r0.ne'
  field_simp

lemma c4_P4 {a b P q u w M q0 U r : ℝ} (A : Adm a b P q u w M) (b0 : 0 < b) (a0 : 0 < a) (ba : b / a ≤ 0.25)
    (hu : u ≤ U) (hq : q0 ≤ q) (q00 : 0 < q0) (qU : q0 ≤ U) (r0 : 0 < r) (h : r ^ 4 * U ≤ q0) : r * w ≤ P := by
  have u0 : 0 < u := lt_of_lt_of_le A.w0 A.wu
  have U0 : 0 < U := u0.trans_le hu
  have β0 : 0 ≤ b / a := (div_pos b0 a0).le
  refine c4_P A.P0 A.wP ?_ r0
  have s1 : u / q ≤ U / q0 := div_le_div₀ U0.le hu q00 hq
  refine (rpow_le_rpow (div_pos u0 A.Q0).le s1 β0).trans ?_
  have x1 : 1 ≤ U / q0 := by rw [one_le_div q00]; exact qU
  refine (rpow_le_rpow_of_exponent_le x1 ba).trans ?_
  refine c80_rpow_ub 1 4 (div_pos U0 q00).le (inv_nonneg.2 r0.le) (by norm_num) (by norm_num) ?_
  rw [pow_one, inv_pow, inv_eq_one_div, div_le_div_iff₀ q00 (pow_pos r0 4)]
  linarith only [h]

lemma c4_P15 {a b P q u w M q0 U r : ℝ} (A : Adm a b P q u w M) (b0 : 0 < b) (a0 : 0 < a) (ba : 0.15 ≤ b / a)
    (hu : u ≤ U) (hq : q0 ≤ q) (q00 : 0 < q0) (qU : U ≤ q0) (r0 : 0 < r) (h : r ^ 20 * U ^ 3 ≤ q0 ^ 3) :
    r * w ≤ P := by
  have u0 : 0 < u := lt_of_lt_of_le A.w0 A.wu
  have U0 : 0 < U := u0.trans_le hu
  have β0 : 0 ≤ b / a := (div_pos b0 a0).le
  refine c4_P A.P0 A.wP ?_ r0
  have s1 : u / q ≤ U / q0 := div_le_div₀ U0.le hu q00 hq
  refine (rpow_le_rpow (div_pos u0 A.Q0).le s1 β0).trans ?_
  have x1 : U / q0 ≤ 1 := by rw [div_le_one q00]; exact qU
  refine (rpow_le_rpow_of_exponent_ge (div_pos U0 q00) x1 ba).trans ?_
  refine c80_rpow_ub 3 20 (div_pos U0 q00).le (inv_nonneg.2 r0.le) (by norm_num) (by norm_num) ?_
  rw [div_pow, inv_pow, inv_eq_one_div, div_le_div_iff₀ (pow_pos q00 3) (pow_pos r0 20)]
  linarith only [h]

lemma c4_S {η η0 P r w : ℝ} (h : η0 ≤ η) (hP : r * w ≤ P) (rw0 : 0 ≤ r * w) (η00 : 0 ≤ η0) :
    (η0 * r - 1 / 2) * w ≤ η * P - w / 2 := by
  have := mul_le_mul h hP rw0 (η00.trans h)
  linarith only [this]

set_option maxHeartbeats 400000 in
/-- (6): the past gain where `f = 1` -/
lemma c4_gain {a b P q u w M L y : ℝ} (A : Adm a b P q u w M) (al : 0.80 ≤ a) (au : a ≤ 0.85) (bl : 0.13 ≤ b)
    (bu : a + b < 1) (hL : L ≤ 0.84) (hy : -2 * y = L - (1 - u) - w) (yl : -0.43 ≤ y) (yu : y ≤ 0.40)
    (ql : 0.375 ≤ q) (qu : q ≤ 0.424) (hW : w ≤ 0.15 → q ≤ 0.424 * (w / 0.15) ^ (0.15 : ℝ) * exp (0.15 - w)) :
    0.90 * q - 0.338 ≤ etaB b y * P - w / 2 + 0.18 * (0.85 - a) := by
  have a0 : 0 < a := by linarith only [al]
  have b0 : 0 < b := by linarith only [bl]
  have b2 : b ≤ 0.2 := by linarith only [bu, al]
  have w0 := A.w0
  have u1 := A.u1
  have w1 : w < 1 := lt_of_le_of_lt A.wu u1
  obtain ⟨e, he⟩ : ∃ x, x = 0.85 - a := ⟨_, rfl⟩
  rw [← he]
  have e0 : 0 ≤ e := by linarith only [he, au]
  have e5 : e ≤ 0.05 := by linarith only [he, al]
  obtain ⟨M3, Mn, Mb⟩ := M_34 A b0 bu al au qu
  have ba4 : b / a ≤ 0.25 := by rw [div_le_iff₀ a0]; linarith only [b2, al]
  have ba15 : 0.15 ≤ b / a := by rw [le_div_iff₀ a0]; linarith only [bl, au]
  have R0 : 0.414 * (1 - w) ≤ 1 - u := c4_R A ql Mn (by norm_num) (by norm_num)
  have Hm : -2 * y ≤ 0.426 := by linarith only [hy, hL, R0, w0]
  obtain ⟨η, hη⟩ : ∃ x, x = etaB b y := ⟨_, rfl⟩
  rw [← hη]
  have η843 : 0.843 ≤ η := hη ▸ c4_eta b0 b2 le_rfl yl yu Hm (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have P0 := A.P0
  rcases le_or_gt (1.13 * w) P with hP | hP
  · have S := c4_S (w := w) η843 hP (by positivity) (by norm_num)
    have ln := c4_line (w0 := 0.068) (c := 0.88813) (ex := 1.08547) (V := 0.409) (by norm_num) (by norm_num) w0 qu hW
      (c80_rpow_ub 3 20 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num))
      (c4_exp (by norm_num) (by norm_num) (by norm_num [Finset.sum_range_succ, Nat.factorial]))
      (by norm_num) (by norm_num) (by norm_num)
    norm_num at ln S
    linarith only [S, ln, w0, e0]
  have cP : ∀ W c : ℝ, w ≤ W → 1.13 * W * 1.32 ≤ c → P * max 1 M ^ b ≤ c := by
    intro W c hw hc
    have m1 : max 1 M ^ b ≤ 1.32 := by
      rcases le_total M 1 with h | h
      · rw [max_eq_left h, one_rpow]; norm_num
      · rwa [max_eq_right h]
    have m2 : P ≤ 1.13 * W := by linarith only [hP, hw]
    exact (mul_le_mul m2 m1 (rpow_nonneg (le_trans zero_le_one (le_max_left _ _)) _)
      (by linarith only [hw, w0])).trans hc
  have Mpow : ∀ M1 N : ℝ, M ≤ M1 → 1 ≤ M1 → M1 ≤ N ^ 5 → 0 ≤ N → M ^ (1 - a) ≤ N := by
    intro M1 N h h1 hN N0
    refine (rpow_le_rpow A.M0.le h (by linarith only [au])).trans ?_
    refine (rpow_le_rpow_of_exponent_le h1 (show 1 - a ≤ 0.2 by linarith only [al])).trans ?_
    exact c80_rpow_ub 1 5 (by linarith only [h1]) N0 (by norm_num) (by norm_num) (by rwa [pow_one])
  have Mpow' : ∀ M1 N : ℝ, M ≤ M1 → 0 < M1 → M1 ≤ 1 → M1 ^ 3 ≤ N ^ 20 → 0 ≤ N → M ^ (1 - a) ≤ N := by
    intro M1 N h h0 h1 hN N0
    refine (rpow_le_rpow A.M0.le h (by linarith only [au])).trans ?_
    refine (rpow_le_rpow_of_exponent_ge h0 h1 (show 0.15 ≤ 1 - a by linarith only [au])).trans ?_
    exact c80_rpow_ub 3 20 h0.le N0 (by norm_num) (by norm_num) hN
  have big : ∀ r η0 lo : ℝ, r * w ≤ P → η0 ≤ η → 0 < r → 0 ≤ η0 → lo ≤ w → 0 ≤ η0 * r - 1 / 2 →
      0.0436 ≤ (η0 * r - 1 / 2) * lo → 0.90 * q - 0.338 ≤ η * P - w / 2 + 0.18 * e := by
    intro r η0 lo hr h r0 η00 hlo pos val
    have S := c4_S (w := w) h hr (mul_nonneg r0.le w0.le) η00
    have m := mul_le_mul_of_nonneg_left hlo pos
    linarith only [S, m, val, qu, e0]
  rcases le_or_gt w 0.14 with c14 | c14
  swap
  · rcases le_or_gt w 0.17 with c17 | c17
    · have M1 := c4_M A R0 (cP 0.17 0.254 c17 (by norm_num)) c17 (by norm_num) (by norm_num)
      norm_num at M1
      have R := c4_R (R0 := 0.584) A ql (Mpow 1.087 1.017 (by norm_num; linarith only [M1]) (by norm_num)
        (by norm_num) (by norm_num)) (by norm_num) (by norm_num)
      have G := mul_le_mul_of_nonneg_left c14.le (show (0:ℝ) ≤ 0.416 by norm_num)
      have r : 0.922 * w ≤ P := c4_P4 (U := 0.516) A b0 a0 ba4 (by linarith only [R, c17]) ql (by norm_num)
        (by norm_num) (by norm_num) (by norm_num)
      have h : 0.889 ≤ η := hη ▸ c4_eta (Hm := 0.199) b0 b2 le_rfl yl yu (by linarith only [hy, hL, R, G])
        (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      exact big 0.922 0.889 0.14 r h (by norm_num) (by norm_num) c14.le (by norm_num) (by norm_num)
    rcases le_or_gt w 0.30 with c30 | c30
    · have c := cP 0.30 0.448 c30 (by norm_num)
      have M1 : M ≤ 1.496 := by
        have m := A.M3
        have w1' : 0 < 1 - w := by linarith only [w1]
        have r1 : (1 - u) / (1 - w) ≤ 1 := by rw [div_le_one w1']; linarith only [A.wu]
        have r0 : 0 ≤ (1 - u) / (1 - w) := div_nonneg (by linarith only [u1]) w1'.le
        have n : 1 + P * max 1 M ^ b - 2 * (1 - w) ≤ 0.048 := by linarith only [c, c30]
        have p := mul_le_mul_of_nonneg_right n r0
        linarith only [m, p, r1, c]
      have R := c4_R (R0 := 0.528) A ql (Mpow 1.496 1.085 M1 (by norm_num) (by norm_num) (by norm_num)) (by norm_num)
        (by norm_num)
      have G := mul_le_mul_of_nonneg_left c17.le (show (0:ℝ) ≤ 0.472 by norm_num)
      have r : 0.877 * w ≤ P := c4_P4 (U := 0.631) A b0 a0 ba4 (by linarith only [R, c30]) ql (by norm_num)
        (by norm_num) (by norm_num) (by norm_num)
      have h : 0.883 ≤ η := hη ▸ c4_eta (Hm := 0.233) b0 b2 le_rfl yl yu (by linarith only [hy, hL, R, G])
        (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      exact big 0.877 0.883 0.17 r h (by norm_num) (by norm_num) c17.le (by norm_num) (by norm_num)
    · have G := mul_le_mul_of_nonneg_left c30.le (show (0:ℝ) ≤ 0.586 by norm_num)
      have r : 0.782 * w ≤ P := c4_P4 (U := 1) A b0 a0 ba4 u1.le ql (by norm_num) (by norm_num) (by norm_num)
        (by norm_num)
      have h : 0.878 ≤ η := hη ▸ c4_eta (Hm := 0.252) b0 b2 le_rfl yl yu (by linarith only [hy, hL, R0, G])
        (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      exact big 0.782 0.878 0.30 r h (by norm_num) (by norm_num) c30.le (by norm_num) (by norm_num)
  have M1 : M ≤ 1 := by
    have := c4_M A R0 (cP 0.14 0.209 c14 (by norm_num)) c14 (by norm_num) (by norm_num)
    norm_num at this
    linarith only [this]
  have Pm : P * max 1 M ^ b ≤ 1.13 * w := by rw [max_eq_left M1, one_rpow, mul_one]; exact hP.le
  rcases le_or_gt q 0.39 with q9 | q9
  · have R := c4_R (R0 := 0.60) A ql (Mpow 1 1 M1 le_rfl (by norm_num) zero_le_one) (by norm_num) (by norm_num)
    have r : 0.937 * w ≤ P := c4_P4 (U := 0.484) A b0 a0 ba4 (by linarith only [R, c14]) ql (by norm_num)
      (by norm_num) (by norm_num) (by norm_num)
    have h : 0.881 ≤ η := hη ▸ c4_eta (Hm := 0.24) b0 b2 le_rfl yl yu (by linarith only [hy, hL, R, w0])
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have S := c4_S (w := w) h r (by positivity) (by norm_num)
    have ln := c4_line (w0 := 0.045) (c := 0.83478) (ex := 1.11072) (V := 0.394) (by norm_num) (by norm_num) w0 qu hW
      (c80_rpow_ub 3 20 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num))
      (c4_exp (by norm_num) (by norm_num) (by norm_num [Finset.sum_range_succ, Nat.factorial]))
      (by norm_num) (by norm_num) (by norm_num)
    norm_num at ln S
    linarith only [S, ln, q9, e0]
  have R1 : ∀ R0 Mn : ℝ, M ^ (1 - a) ≤ Mn → R0 * (Mn - 0.39) ≤ 0.39 → 0 ≤ R0 → R0 * (1 - w) ≤ 1 - u :=
    fun R0 Mn h h' r => c4_R A q9.le h h' r
  have R639 := R1 0.639 1 (Mpow 1 1 M1 le_rfl (by norm_num) zero_le_one) (by norm_num) (by norm_num)
  have bb : b ≤ 0.15 + e := by linarith only [bu, he]
  have bm2 : 0.15 + e ≤ 0.2 := by linarith only [e5]
  have p2 := mul_nonneg e0 (sub_nonneg.2 e5)
  have p3 := mul_nonneg p2 e0
  rcases le_or_gt w 0.10 with c10 | c10
  · have m1 := c4_M A R639 (c := 0.113) (by linarith only [Pm, c10]) c10 (by norm_num) (by norm_num)
    norm_num at m1
    have R705 := R1 0.705 0.943 (Mpow' 0.675 0.943 (by norm_num; linarith only [m1]) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num)) (by norm_num) (by norm_num)
    have m2 := c4_M A R705 (c := 0.113) (by linarith only [Pm, c10]) c10 (by norm_num) (by norm_num)
    norm_num at m2
    have R718 := R1 0.718 0.933 (Mpow' 0.629 0.933 (by norm_num; linarith only [m2]) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num)) (by norm_num) (by norm_num)
    have r : 1.014 * w ≤ P := c4_P15 (U := 0.354) A b0 a0 ba15 (by linarith only [R718, c10]) q9.le (by norm_num)
      (by norm_num) (by norm_num) (by norm_num)
    have h : 0.936 - e ≤ η := hη ▸ c4_eta (Hm := 0.122) b0 bb bm2 yl yu (by linarith only [hy, hL, R718, w0])
      (by norm_num) (by norm_num) (by nlinarith only [e0, e5, p2, p3]) (by linarith only [e5])
    have S := c4_S (w := w) h r (by positivity) (by linarith only [e5])
    have ln := c4_line (w0 := 0.068) (c := 0.88813) (ex := 1.08547) (V := 0.409) (by norm_num) (by norm_num) w0 qu hW
      (c80_rpow_ub 3 20 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num))
      (c4_exp (by norm_num) (by norm_num) (by norm_num [Finset.sum_range_succ, Nat.factorial]))
      (by norm_num) (by norm_num) (by norm_num)
    norm_num at ln
    have ew := mul_le_mul_of_nonneg_left c10 e0
    have w9 := mul_nonneg e0 w0.le
    linarith only [S, ln, w0, ew, w9, e0]
  rcases le_or_gt w 0.11 with c11 | c11
  · have m1 := c4_M A R639 (c := 0.1243) (by linarith only [Pm, c11]) c11 (by norm_num) (by norm_num)
    norm_num at m1
    have R := R1 0.696 0.95 (Mpow' 0.707 0.95 (by norm_num; linarith only [m1]) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num)) (by norm_num) (by norm_num)
    have r : 1.003 * w ≤ P := c4_P15 (U := 0.381) A b0 a0 ba15 (by linarith only [R, c11]) q9.le (by norm_num)
      (by norm_num) (by norm_num) (by norm_num)
    have h : 0.935 - e ≤ η := hη ▸ c4_eta (Hm := 0.144) b0 bb bm2 yl yu (by linarith only [hy, hL, R, w0])
      (by norm_num) (by norm_num) (by nlinarith only [e0, e5, p2, p3]) (by linarith only [e5])
    have S := c4_S (w := w) h r (by positivity) (by linarith only [e5])
    have ew := mul_le_mul_of_nonneg_left c11 e0
    have w9 := mul_nonneg e0 w0.le
    linarith only [S, c10, ew, w9, e0, qu]
  · have m1 := c4_M A R639 (c := 0.1582) (by linarith only [Pm, c14]) c14 (by norm_num) (by norm_num)
    norm_num at m1
    have R := R1 0.674 0.968 (Mpow' 0.801 0.968 (by norm_num; linarith only [m1]) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num)) (by norm_num) (by norm_num)
    have r : 0.98 * w ≤ P := c4_P4 (U := 0.421) A b0 a0 ba4 (by linarith only [R, c14]) q9.le (by norm_num)
      (by norm_num) (by norm_num) (by norm_num)
    have h : 0.930 - e ≤ η := hη ▸ c4_eta (Hm := 0.167) b0 bb bm2 yl yu (by linarith only [hy, hL, R, w0])
      (by norm_num) (by norm_num) (by nlinarith only [e0, e5, p2, p3]) (by linarith only [e5])
    have S := c4_S (w := w) h r (by positivity) (by linarith only [e5])
    have ew := mul_le_mul_of_nonneg_left c14 e0
    have w9 := mul_nonneg e0 w0.le
    linarith only [S, c11, ew, w9, e0, qu]

end
end Smol1
