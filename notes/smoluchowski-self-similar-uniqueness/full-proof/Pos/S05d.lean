import Pos.S05a
/-! S05: ONE-LOG and the upper endpoint of END-COMMON (PAPER.md 8107-8131, 8182-8228). -/
open Set Real
namespace Smol1
noncomputable section

lemma s05_mvt {f f' : ℝ → ℝ} {x y : ℝ} (xy : x < y) (d : ∀ z ∈ Icc x y, HasDerivAt f (f' z) z) :
    ∃ c ∈ Ioo x y, f y - f x = f' c * (y - x) := by
  obtain ⟨c, hc, e⟩ := exists_hasDerivAt_eq_slope f f' xy
    (fun z hz => (d z hz).continuousAt.continuousWithinAt) (fun z hz => d z (Ioo_subset_Icc_self hz))
  exact ⟨c, hc, by rw [e, div_mul_cancel₀ _ (sub_pos.2 xy).ne']⟩

/-- a function with nondecreasing derivative lies above its tangents -/
lemma s05_tangent {f f' : ℝ → ℝ} {l u q0 q : ℝ} (d : ∀ x ∈ Icc l u, HasDerivAt f (f' x) x)
    (m : MonotoneOn f' (Icc l u)) (h0 : q0 ∈ Icc l u) (h : q ∈ Icc l u) : f q0 + f' q0 * (q - q0) ≤ f q := by
  rcases lt_trichotomy q q0 with c | c | c
  · obtain ⟨z, hz, e⟩ := s05_mvt c (fun z hz => d z ⟨h.1.trans hz.1, hz.2.trans h0.2⟩)
    have := m ⟨h.1.trans hz.1.le, hz.2.le.trans h0.2⟩ h0 hz.2.le
    have := mul_le_mul_of_nonneg_right this (sub_pos.2 c).le
    linarith
  · subst c; simp
  · obtain ⟨z, hz, e⟩ := s05_mvt c (fun z hz => d z ⟨h0.1.trans hz.1, hz.2.trans h.2⟩)
    have := m h0 ⟨h0.1.trans hz.1.le, hz.2.le.trans h.2⟩ hz.1.le
    have := mul_le_mul_of_nonneg_right this (sub_pos.2 c).le
    linarith

lemma s05_mono_of {f' f'' : ℝ → ℝ} {l u : ℝ} (d : ∀ x ∈ Icc l u, HasDerivAt f' (f'' x) x) (p : ∀ x ∈ Icc l u, 0 ≤ f'' x) :
    MonotoneOn f' (Icc l u) :=
  monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc _ _) (fun x hx => (d x hx).continuousAt.continuousWithinAt)
    (fun x hx => (d x (interior_subset hx)).hasDerivWithinAt) (fun x hx => p x (interior_subset hx))

/-! ## the functions of ONE-LOG, `J = j q (1-q)` -/
def s05_J (j q : ℝ) : ℝ := j * (q * (1 - q))
def s05_C (j q : ℝ) : ℝ := 0.8 - 0.4 / (1 - s05_J j q)
def s05_C1 (j q : ℝ) : ℝ := -(0.4 * (j * (1 - 2 * q))) / (1 - s05_J j q) ^ 2
def s05_C2 (j q : ℝ) : ℝ := 0.8 * (j * (1 - s05_J j q) - (j * (1 - 2 * q)) ^ 2) / (1 - s05_J j q) ^ 3
def s05_F (j q : ℝ) : ℝ := 0.992 - 3.016 * q + 1.94 * (q * s05_J j q)
def s05_F1 (j q : ℝ) : ℝ := -3.016 + 1.94 * j * (q * (2 - 3 * q))
def s05_F2 (j q : ℝ) : ℝ := 1.94 * j * (2 - 6 * q)
def s05_T (j y q : ℝ) : ℝ := y * (s05_F j q * s05_C j q)
def s05_T1 (j y q : ℝ) : ℝ := y * (s05_F1 j q * s05_C j q + s05_F j q * s05_C1 j q)
def s05_T2 (j y q : ℝ) : ℝ := y * (s05_F2 j q * s05_C j q + 2 * (s05_F1 j q * s05_C1 j q) + s05_F j q * s05_C2 j q)

lemma s05_dJ (j q : ℝ) : HasDerivAt (s05_J j) (j * (1 - 2 * q)) q := by
  have h := ((hasDerivAt_id q).mul ((hasDerivAt_id q).const_sub 1)).const_mul j
  refine h.congr_deriv ?_
  simp only [id]; ring

lemma s05_dC {j q : ℝ} (h : s05_J j q < 1) : HasDerivAt (s05_C j) (s05_C1 j q) q := by
  have n : 1 - s05_J j q ≠ 0 := by linarith
  have h1 := ((hasDerivAt_const q (0.4:ℝ)).div ((s05_dJ j q).const_sub 1) n).const_sub 0.8
  refine h1.congr_deriv ?_
  unfold s05_C1; ring

lemma s05_dC1 {j q : ℝ} (h : s05_J j q < 1) : HasDerivAt (s05_C1 j) (s05_C2 j q) q := by
  have n : 1 - s05_J j q ≠ 0 := by linarith
  have a := ((((hasDerivAt_id q).const_mul 2).const_sub 1).const_mul j).const_mul 0.4
  have b := ((s05_dJ j q).const_sub 1).pow 2
  have h1 := a.neg.div b (pow_ne_zero 2 n)
  refine h1.congr_deriv ?_
  unfold s05_C2
  simp only [Pi.neg_apply, Pi.pow_apply, id]
  field_simp
  ring

lemma s05_dF (j q : ℝ) : HasDerivAt (s05_F j) (s05_F1 j q) q := by
  have h := (((hasDerivAt_id q).const_mul 3.016).const_sub 0.992).add
    (((hasDerivAt_id q).mul (s05_dJ j q)).const_mul 1.94)
  refine h.congr_deriv ?_
  unfold s05_F1 s05_J; simp only [id]; ring

lemma s05_dF1 (j q : ℝ) : HasDerivAt (s05_F1 j) (s05_F2 j q) q := by
  have h := (((hasDerivAt_id q).mul (((hasDerivAt_id q).const_mul 3).const_sub 2)).const_mul (1.94 * j)).const_add (-3.016)
  refine h.congr_deriv ?_
  unfold s05_F2; simp only [id]; ring

/-- the ranges used throughout -/
lemma s05_J5 {j q : ℝ} (j1 : 1.8975 ≤ j) (j2 : j ≤ 2.007) (q0 : 0.3 ≤ q) (q1 : q ≤ 0.442) :
    0.39 ≤ s05_J j q ∧ s05_J j q < 0.5 := by
  have a : 0.21 ≤ q * (1 - q) := by nlinarith
  have b : q * (1 - q) ≤ 0.2467 := by nlinarith
  unfold s05_J
  constructor
  · have := mul_le_mul j1 a (by norm_num) (by linarith)
    linarith
  · have := mul_le_mul j2 b (by linarith) (by norm_num)
    linarith

lemma s05_Fpos {j q : ℝ} (j1 : 1.8975 ≤ j) (j2 : j ≤ 2.007) (q0 : 0.3 ≤ q) (q1 : q ≤ 0.442) :
    0.06 ≤ s05_F j q := by
  have a : 0 ≤ q * (q * (1 - q)) := mul_nonneg (by linarith) (mul_nonneg (by linarith) (by linarith))
  have b := mul_le_mul_of_nonneg_right j1 a
  have c : 0.06 ≤ 0.992 - 3.016 * q + 1.94 * (1.8975 * (q * (q * (1 - q)))) := by
    have t := sub_nonneg.2 q1
    nlinarith [pow_nonneg t 2, pow_nonneg t 3]
  have e : q * s05_J j q = j * (q * (q * (1 - q))) := by unfold s05_J; ring
  unfold s05_F; rw [e]; linarith

lemma s05_Cr {j q : ℝ} (j1 : 1.8975 ≤ j) (j2 : j ≤ 2.007) (q0 : 0.3 ≤ q) (q1 : q ≤ 0.442) :
    0 < s05_C j q ∧ s05_C j q < 0.14 := by
  have h := s05_J5 j1 j2 q0 q1
  have a : 0 < 1 - s05_J j q := by linarith
  have b : s05_J j q < 0.5 := h.2
  have c : 0.4 / (1 - s05_J j q) < 0.8 := by rw [div_lt_iff₀ a]; linarith
  have J0 : 0.398 ≤ s05_J j q := by
    have x : 0.21 ≤ q * (1 - q) := by nlinarith
    have := mul_le_mul j1 x (by norm_num) (by linarith : (0:ℝ) ≤ j)
    unfold s05_J; linarith
  have d : 0.66 < 0.4 / (1 - s05_J j q) := by rw [lt_div_iff₀ a]; linarith
  unfold s05_C; constructor <;> linarith

lemma s05_F1b {j q : ℝ} (j1 : 1.8975 ≤ j) (j2 : j ≤ 2.007) (q0 : 0.3 ≤ q) (q1 : q ≤ 0.442) :
    s05_F1 j q ≤ -1.71 ∧ -2.55 ≤ s05_F2 j q := by
  have a : q * (2 - 3 * q) ≤ 1 / 3 := by nlinarith [sq_nonneg (q - 1 / 3)]
  have a0 : 0 ≤ q * (2 - 3 * q) := mul_nonneg (by linarith) (by linarith)
  have b := mul_le_mul j2 a a0 (by norm_num)
  constructor
  · unfold s05_F1; nlinarith
  · unfold s05_F2
    have : j * (6 * q - 2) ≤ 2.007 * 0.652 := by
      refine le_trans (mul_le_mul_of_nonneg_left (show 6 * q - 2 ≤ 0.652 by linarith) (by linarith)) ?_
      exact mul_le_mul_of_nonneg_right j2 (by norm_num)
    linarith

lemma s05_C1b {j q : ℝ} (j1 : 1.8975 ≤ j) (j2 : j ≤ 2.007) (q0 : 0.3 ≤ q) (q1 : q ≤ 0.442) :
    s05_C1 j q ≤ -0.24 ∧ 0 ≤ s05_C2 j q := by
  have h := s05_J5 j1 j2 q0 q1
  have a : 0 < 1 - s05_J j q := by linarith
  have w0 : 0 ≤ 1 - 2 * q := by linarith
  have J' : 0.22 ≤ j * (1 - 2 * q) := by
    have := mul_le_mul j1 (show 0.116 ≤ 1 - 2 * q by linarith) (by norm_num) (by linarith)
    linarith
  have J'' : j * (1 - 2 * q) ≤ 0.81 := by
    have := mul_le_mul j2 (show 1 - 2 * q ≤ 0.4 by linarith) w0 (by norm_num)
    linarith
  constructor
  · unfold s05_C1
    rw [div_le_iff₀ (pow_pos a 2)]
    -- `(1-J)^2` is small where `J'` is small
    have key : 0.6 * (1 - s05_J j q) ^ 2 ≤ j * (1 - 2 * q) := by
      have x : 1 - s05_J j q ≤ 0.6016 := by
        have y : 0.21 ≤ q * (1 - q) := by nlinarith
        have := mul_le_mul j1 y (by norm_num) (by linarith : (0:ℝ) ≤ j)
        unfold s05_J; linarith
      have := pow_le_pow_left₀ a.le x 2
      linarith
    have := mul_le_mul_of_nonneg_left key (show (0:ℝ) ≤ 0.4 by norm_num)
    linarith
  · unfold s05_C2
    refine div_nonneg (mul_nonneg (by norm_num) (sub_nonneg.2 ?_)) (pow_pos a 3).le
    have x : 0.5 ≤ 1 - s05_J j q := by linarith
    have := mul_le_mul j1 x (by norm_num) (by linarith)
    have := pow_le_pow_left₀ (mul_nonneg (by linarith) w0) J'' 2
    linarith

lemma s05_dT {j y q : ℝ} (j1 : 1.8975 ≤ j) (j2 : j ≤ 2.007) (q0 : 0.3 ≤ q) (q1 : q ≤ 0.442) :
    HasDerivAt (s05_T j y) (s05_T1 j y q) q ∧ HasDerivAt (s05_T1 j y) (s05_T2 j y q) q := by
  have h : s05_J j q < 1 := by linarith [(s05_J5 j1 j2 q0 q1).2]
  constructor
  · exact ((s05_dF j q).mul (s05_dC h)).const_mul y
  · have := (((s05_dF1 j q).mul (s05_dC h)).add ((s05_dF j q).mul (s05_dC1 h))).const_mul y
    refine this.congr_deriv ?_
    unfold s05_T2; ring

lemma s05_T2pos {j y q : ℝ} (j1 : 1.8975 ≤ j) (j2 : j ≤ 2.007) (y0 : 0 ≤ y) (q0 : 0.3 ≤ q) (q1 : q ≤ 0.442) :
    0 ≤ s05_T2 j y q := by
  have C := s05_Cr j1 j2 q0 q1
  have F := s05_Fpos j1 j2 q0 q1
  have F1 := s05_F1b j1 j2 q0 q1
  have C1 := s05_C1b j1 j2 q0 q1
  refine mul_nonneg y0 ?_
  have a : -2.55 * 0.14 ≤ s05_F2 j q * s05_C j q := by
    have h1 := mul_le_mul_of_nonneg_right F1.2 C.1.le
    linarith [C.2]
  have b : 1.71 * 0.24 ≤ s05_F1 j q * s05_C1 j q := by
    have := mul_le_mul (show (1.71:ℝ) ≤ -s05_F1 j q by linarith [F1.1]) (show (0.24:ℝ) ≤ -s05_C1 j q by linarith [C1.1])
      (by norm_num) (by linarith [F1.1])
    linarith
  have c := mul_nonneg (show 0 ≤ s05_F j q by linarith) C1.2
  linarith

/-! ## `B = T + .017 (1 + log (H / .017)) - .0982 q` -/
def s05_B (j y q : ℝ) : ℝ := s05_T j y q + 0.017 * (1 + (log (0.22 / 0.017) + 2 * log y + log (s05_F j q)
    - y * (20 * (0.581 + log (1 - q))) - 2 * log q)) - 0.0982 * q
def s05_B1 (j y q : ℝ) : ℝ := s05_T1 j y q + 0.017 * (s05_F1 j q / s05_F j q + 20 * y / (1 - q) - 2 / q) - 0.0982
def s05_B2 (j y q : ℝ) : ℝ := s05_T2 j y q + 0.017 * ((s05_F2 j q * s05_F j q - s05_F1 j q * s05_F1 j q) / s05_F j q ^ 2
    + 20 * y / (1 - q) ^ 2 + 2 / q ^ 2)

lemma s05_dB {j y q : ℝ} (j1 : 1.8975 ≤ j) (j2 : j ≤ 2.007) (q0 : 0.3 ≤ q) (q1 : q ≤ 0.442) :
    HasDerivAt (s05_B j y) (s05_B1 j y q) q ∧ HasDerivAt (s05_B1 j y) (s05_B2 j y q) q := by
  have F := s05_Fpos j1 j2 q0 q1
  have F0 : s05_F j q ≠ 0 := by linarith
  have r : 1 - q ≠ 0 := by linarith
  have q00 : q ≠ 0 := by linarith
  have T := s05_dT (y := y) j1 j2 q0 q1
  have L := ((hasDerivAt_id q).const_sub 1).log r
  constructor
  · have h := (T.1.add (((((((s05_dF j q).log F0).const_add (log (0.22 / 0.017) + 2 * log y)).sub
      (((L.const_add 0.581).const_mul 20).const_mul y)).sub ((hasDerivAt_log q00).const_mul 2)).const_add 1).const_mul
      0.017)).sub ((hasDerivAt_id q).const_mul 0.0982)
    refine h.congr_deriv ?_
    unfold s05_B1; simp only [id]; ring
  · have a := (s05_dF1 j q).div (s05_dF j q) F0
    have b := (hasDerivAt_const q (20 * y)).div ((hasDerivAt_id q).const_sub 1) r
    have c := (hasDerivAt_const q (2:ℝ)).div (hasDerivAt_id q) q00
    have h := (T.2.add (((a.add b).sub c).const_mul 0.017)).sub_const 0.0982
    refine h.congr_deriv ?_
    unfold s05_B2; simp only [id]; ring

/-- through `.39` the function `B` is convex -/
lemma s05_B2pos {j y q : ℝ} (j1 : 1.8975 ≤ j) (j2 : j ≤ 2.007) (y1 : 1 ≤ y) (q0 : 0.3 ≤ q) (q1 : q ≤ 0.39) :
    0 ≤ s05_B2 j y q := by
  have q1' : q ≤ 0.442 := by linarith
  have C := s05_Cr j1 j2 q0 q1'
  have F1 := s05_F1b j1 j2 q0 q1'
  have C1 := s05_C1b j1 j2 q0 q1'
  have r : 0 < 1 - q := by linarith
  have q00 : 0 < q := by linarith
  have F : 0.156 ≤ s05_F j q := by
    have a : 0 ≤ q * (q * (1 - q)) := mul_nonneg q00.le (mul_nonneg q00.le r.le)
    have b := mul_le_mul_of_nonneg_right j1 a
    have c : 0.156 ≤ 0.992 - 3.016 * q + 1.94 * (1.8975 * (q * (q * (1 - q)))) := by
      have t := sub_nonneg.2 q1
      nlinarith [pow_nonneg t 2, pow_nonneg t 3]
    have e : q * s05_J j q = j * (q * (q * (1 - q))) := by unfold s05_J; ring
    unfold s05_F; rw [e]; linarith
  have F1l : -1.83 ≤ s05_F1 j q := by
    have a : 0.3237 ≤ q * (2 - 3 * q) := by nlinarith [mul_nonneg (sub_nonneg.2 q0) (sub_nonneg.2 q1)]
    have b := mul_le_mul j1 a (by norm_num) (by linarith)
    unfold s05_F1; nlinarith
  have F2l : -1.33 ≤ s05_F2 j q := by
    unfold s05_F2
    have : j * (6 * q - 2) ≤ 2.007 * 0.34 :=
      (mul_le_mul_of_nonneg_left (show 6 * q - 2 ≤ 0.34 by linarith) (by linarith)).trans
        (mul_le_mul_of_nonneg_right j2 (by norm_num))
    linarith
  have C1l : s05_C1 j q ≤ -0.55 := by
    have a : 0 < 1 - s05_J j q := by linarith [(s05_J5 j1 j2 q0 q1').2]
    unfold s05_C1
    rw [div_le_iff₀ (pow_pos a 2)]
    have J0 : 1.8975 * (q * (1 - q)) ≤ s05_J j q := mul_le_mul_of_nonneg_right j1 (mul_nonneg q00.le r.le)
    have x : 1 - s05_J j q ≤ 1 - 1.8975 * (q * (1 - q)) := by linarith
    have x2 := pow_le_pow_left₀ a.le x 2
    have key : 0.55 * (1 - 1.8975 * (q * (1 - q))) ^ 2 ≤ 0.4 * (1.8975 * (1 - 2 * q)) := by
      have t := sub_nonneg.2 q1
      have u := sub_nonneg.2 q0
      nlinarith [mul_nonneg t u, pow_nonneg t 2, mul_nonneg (mul_nonneg t u) u, mul_nonneg (mul_nonneg t u) t]
    have := mul_le_mul_of_nonneg_right j1 (show 0 ≤ 1 - 2 * q by linarith)
    linarith
  have T : 1.69 ≤ s05_T2 j y q := by
    have a : -1.33 * 0.14 ≤ s05_F2 j q * s05_C j q := by
      have h1 := mul_le_mul_of_nonneg_right F2l C.1.le
      linarith [C.2]
    have b : 1.71 * 0.55 ≤ s05_F1 j q * s05_C1 j q := by
      have := mul_le_mul (show (1.71:ℝ) ≤ -s05_F1 j q by linarith [F1.1]) (show (0.55:ℝ) ≤ -s05_C1 j q by linarith)
        (by norm_num) (by linarith [F1.1])
      linarith
    have c := mul_nonneg (show 0 ≤ s05_F j q by linarith) C1.2
    have d : 1.69 ≤ s05_F2 j q * s05_C j q + 2 * (s05_F1 j q * s05_C1 j q) + s05_F j q * s05_C2 j q := by linarith
    have := mul_le_mul y1 d (by norm_num) (by linarith : 0 ≤ y)
    unfold s05_T2; linarith
  have L : -94 ≤ (s05_F2 j q * s05_F j q - s05_F1 j q * s05_F1 j q) / s05_F j q ^ 2
      + 20 * y / (1 - q) ^ 2 + 2 / q ^ 2 := by
    have F0 : 0 < s05_F j q := by linarith
    have a : -146.6 ≤ (s05_F2 j q * s05_F j q - s05_F1 j q * s05_F1 j q) / s05_F j q ^ 2 := by
      rw [le_div_iff₀ (pow_pos F0 2)]
      have h1 := mul_le_mul_of_nonneg_right F2l F0.le
      have h2 : s05_F1 j q * s05_F1 j q ≤ 1.83 * 1.83 := by
        have := mul_le_mul (show -s05_F1 j q ≤ 1.83 by linarith) (show -s05_F1 j q ≤ 1.83 by linarith)
          (by linarith [F1.1]) (by norm_num)
        linarith
      have h3 : 1.33 * s05_F j q + 1.83 * 1.83 ≤ 146.6 * s05_F j q ^ 2 := by
        have := mul_le_mul_of_nonneg_right F F0.le
        nlinarith
      linarith
    have b : 40 ≤ 20 * y / (1 - q) ^ 2 := by
      rw [le_div_iff₀ (pow_pos r 2)]
      have := pow_le_pow_left₀ r.le (show 1 - q ≤ 0.7 by linarith) 2
      linarith
    have c : 13 ≤ 2 / q ^ 2 := by
      rw [le_div_iff₀ (pow_pos q00 2)]
      have := pow_le_pow_left₀ q00.le q1 2
      linarith
    linarith
  unfold s05_B2; linarith

lemma s05_Btan {j y q q0 : ℝ} (j1 : 1.8975 ≤ j) (j2 : j ≤ 2.007) (y1 : 1 ≤ y) (h0 : q0 ∈ Icc (0.3:ℝ) 0.39)
    (h : q ∈ Icc (0.3:ℝ) 0.39) : s05_B j y q0 + s05_B1 j y q0 * (q - q0) ≤ s05_B j y q := by
  refine s05_tangent (f := s05_B j y) (f' := s05_B1 j y) (l := 0.3) (u := 0.39)
    (fun x hx => (s05_dB j1 j2 hx.1 (by linarith [hx.2])).1) ?_ h0 h
  exact s05_mono_of (fun x hx => (s05_dB j1 j2 hx.1 (by linarith [hx.2])).2)
    (fun x hx => s05_B2pos j1 j2 y1 hx.1 hx.2)

/-- `s05_lg` for a rational `a = 2^k (1-x)` -/
lemma s05_lk {a x : ℝ} (k : ℕ) (e : a = 2 ^ k * (1 - x)) (x0 : 0 ≤ x) (x1 : x < 1) (n : ℕ) :
    k * 0.6931471 - (∑ i ∈ Finset.range n, x ^ (i + 1) / (i + 1)) - x ^ (n + 1) / (1 - x) ≤ log a ∧
    log a ≤ k * 0.6931472 - (∑ i ∈ Finset.range n, x ^ (i + 1) / (i + 1)) + x ^ (n + 1) / (1 - x) := by
  have h : log a = k * log 2 + log (1 - x) := by
    rw [e, log_mul (pow_ne_zero _ two_ne_zero) (by linarith), log_pow]
  have l := s05_lg x0 x1 n
  have k0 : (0:ℝ) ≤ k := Nat.cast_nonneg _
  have a1 := mul_le_mul_of_nonneg_left s05_l2.1.le k0
  have a2 := mul_le_mul_of_nonneg_left s05_l2.2.le k0
  constructor <;> linarith [l.1, l.2]

lemma s05_lam37 : log (1 - 0.37) ≤ -0.4620 := by
  have h := (s05_lk (a := 1 - 0.37) (x := 0.37) 0 (by norm_num) (by norm_num) (by norm_num) 12).2
  norm_num [Finset.sum_range_succ] at h ⊢; linarith

lemma s05_lam34 : log (1 - 0.34) ≤ -0.41551 := by
  have h := (s05_lk (a := 1 - 0.34) (x := 0.34) 0 (by norm_num) (by norm_num) (by norm_num) 12).2
  norm_num [Finset.sum_range_succ] at h ⊢; linarith

lemma s05_lam40 : -0.51083 ≤ log 0.6 ∧ log 0.6 ≤ -0.51082 := by
  have h := s05_lk (a := 0.6) (x := 0.4) 0 (by norm_num) (by norm_num) (by norm_num) 16
  norm_num [Finset.sum_range_succ] at h ⊢; constructor <;> linarith [h.1, h.2]

/-- through `.39`, `y = 1` -/
lemma s05_low1 {q : ℝ} (q0 : 0.3 ≤ q) (q1 : q ≤ 0.39) : 0 < s05_B 2.007 1 q := by
  have t := s05_Btan (j := 2.007) (y := 1) (q := q) (q0 := 0.37) (by norm_num) le_rfl le_rfl
    ⟨by norm_num, by norm_num⟩ ⟨q0, q1⟩
  have d : -0.032 ≤ s05_B1 2.007 1 0.37 ∧ s05_B1 2.007 1 0.37 ≤ 0 := by
    norm_num [s05_B1, s05_T1, s05_F1, s05_C, s05_C1, s05_F, s05_J]
  have v : 0.0013 ≤ s05_B 2.007 1 0.37 := by
    have e : s05_B 2.007 1 0.37 = s05_F 2.007 0.37 * s05_C 2.007 0.37 + 0.017 * (1 +
        (log (0.22 / 0.017 * s05_F 2.007 0.37 / 0.37 ^ 2) - 20 * (0.581 + log (1 - 0.37)))) - 0.0982 * 0.37 := by
      have F0 : s05_F 2.007 0.37 ≠ 0 := by norm_num [s05_F, s05_J]
      have l : log (0.22 / 0.017 * s05_F 2.007 0.37 / 0.37 ^ 2)
          = log (0.22 / 0.017) + log (s05_F 2.007 0.37) - 2 * log 0.37 := by
        rw [log_div (mul_ne_zero (by norm_num) F0) (by norm_num), log_mul (by norm_num) F0, log_pow]
        push_cast; ring
      rw [l]; unfold s05_B s05_T; rw [log_one]; ring
    have w : log 20 ≤ log (0.22 / 0.017 * s05_F 2.007 0.37 / 0.37 ^ 2) := by
      refine log_le_log (by norm_num) ?_
      norm_num [s05_F, s05_J]
    have l20 : 2.995 ≤ log 20 := by
      have h := (s05_lk (a := 20) (x := 0.375) 5 (by norm_num) (by norm_num) (by norm_num) 10).1
      norm_num [Finset.sum_range_succ] at h ⊢; linarith
    have FC : 0.0102 ≤ s05_F 2.007 0.37 * s05_C 2.007 0.37 := by norm_num [s05_F, s05_C, s05_J]
    have := s05_lam37
    rw [e]; linarith
  have m : s05_B1 2.007 1 0.37 * 0.02 ≤ s05_B1 2.007 1 0.37 * (q - 0.37) :=
    mul_le_mul_of_nonpos_left (by linarith) d.2
  linarith [d.1]

/-- through `.39`, `y = 2` -/
lemma s05_low2 {q : ℝ} (q0 : 0.3 ≤ q) (q1 : q ≤ 0.39) : 0 < s05_B 1.8975 2 q := by
  have t := s05_Btan (j := 1.8975) (y := 2) (q := q) (q0 := 0.34) le_rfl (by norm_num) (by norm_num)
    ⟨by norm_num, by norm_num⟩ ⟨q0, q1⟩
  have d : -0.032 ≤ s05_B1 1.8975 2 0.34 ∧ s05_B1 1.8975 2 0.34 ≤ 0 := by
    norm_num [s05_B1, s05_T1, s05_F1, s05_C, s05_C1, s05_F, s05_J]
  have v : 0.0017 ≤ s05_B 1.8975 2 0.34 := by
    have e : s05_B 1.8975 2 0.34 = 2 * (s05_F 1.8975 0.34 * s05_C 1.8975 0.34) + 0.017 * (1 +
        (log (0.22 * 4 / 0.017 * s05_F 1.8975 0.34 / 0.34 ^ 2) - 40 * (0.581 + log (1 - 0.34)))) - 0.0982 * 0.34 := by
      have F0 : s05_F 1.8975 0.34 ≠ 0 := by norm_num [s05_F, s05_J]
      have l : log (0.22 * 4 / 0.017 * s05_F 1.8975 0.34 / 0.34 ^ 2)
          = log (0.22 / 0.017) + 2 * log 2 + log (s05_F 1.8975 0.34) - 2 * log 0.34 := by
        have e4 : (0.22:ℝ) * 4 / 0.017 = 0.22 / 0.017 * 2 ^ 2 := by norm_num
        rw [e4, log_div (mul_ne_zero (by norm_num) F0) (by norm_num), log_mul (by norm_num) F0,
          log_mul (by norm_num) (by norm_num), log_pow, log_pow]
        push_cast; ring
      rw [l]; unfold s05_B s05_T; ring
    have w : log 110.5 ≤ log (0.22 * 4 / 0.017 * s05_F 1.8975 0.34 / 0.34 ^ 2) := by
      refine log_le_log (by norm_num) ?_
      norm_num [s05_F, s05_J]
    have l110 : 4.70 ≤ log 110.5 := by
      have h := (s05_lk (a := 110.5) (x := 35 / 256) 7 (by norm_num) (by norm_num) (by norm_num) 6).1
      norm_num [Finset.sum_range_succ] at h ⊢; linarith
    have FC : 0.02555 ≤ s05_F 1.8975 0.34 * s05_C 1.8975 0.34 := by norm_num [s05_F, s05_C, s05_J]
    have := s05_lam34
    rw [e]; linarith
  have m : s05_B1 1.8975 2 0.34 * 0.05 ≤ s05_B1 1.8975 2 0.34 * (q - 0.34) :=
    mul_le_mul_of_nonpos_left (by linarith) d.2
  linarith [d.1]

/-- from `.39` to `.442`: tangents at `.40`, then concavity and the two ends -/
def s05_L (j y a b q : ℝ) : ℝ := s05_T j y 0.4 + (q - 0.4) * s05_T1 j y 0.4 - 0.0982 * q
  + 0.017 * (1 + (a + log (s05_F j q) + b * (q - 0.4)))

lemma s05_high {j y a b q : ℝ} (j1 : 1.8975 ≤ j) (j2 : j ≤ 2.007) (y0 : 0 ≤ y) (q0 : 0.39 ≤ q) (q1 : q ≤ 0.442)
    (el : 0 < s05_L j y a b 0.39) (er : 0 < s05_L j y a b 0.442) : 0 < s05_L j y a b q := by
  have F : ∀ x ∈ Icc (0.39:ℝ) 0.442, 0.06 ≤ s05_F j x := fun x hx => s05_Fpos j1 j2 (by linarith [hx.1]) hx.2
  have dL : ∀ x ∈ Icc (0.39:ℝ) 0.442, HasDerivAt (s05_L j y a b)
      (s05_T1 j y 0.4 - 0.0982 + 0.017 * (s05_F1 j x / s05_F j x + b)) x := by
    intro x hx
    have F0 : s05_F j x ≠ 0 := by linarith [F x hx]
    have h := (((((hasDerivAt_id x).sub_const 0.4).mul_const (s05_T1 j y 0.4)).const_add (s05_T j y 0.4)).sub
      ((hasDerivAt_id x).const_mul 0.0982)).add
      (((((s05_dF j x).log F0).const_add a).add (((hasDerivAt_id x).sub_const 0.4).const_mul b)).const_add 1
        |>.const_mul 0.017)
    refine h.congr_deriv ?_
    ring
  have anti : MonotoneOn (fun x => -(s05_T1 j y 0.4 - 0.0982 + 0.017 * (s05_F1 j x / s05_F j x + b)))
      (Icc (0.39:ℝ) 0.442) := by
    refine s05_mono_of (f'' := fun x => -(0.017 * ((s05_F2 j x * s05_F j x - s05_F1 j x * s05_F1 j x) / s05_F j x ^ 2)))
      (fun x hx => ?_) (fun x hx => ?_)
    · have F0 : s05_F j x ≠ 0 := by linarith [F x hx]
      exact (((((s05_dF1 j x).div (s05_dF j x) F0).add_const b).const_mul 0.017).const_add _).neg
    · have F2 : s05_F2 j x ≤ 0 := by
        unfold s05_F2
        exact mul_nonpos_of_nonneg_of_nonpos (by linarith) (by linarith [hx.1])
      have n : s05_F2 j x * s05_F j x - s05_F1 j x * s05_F1 j x ≤ 0 := by
        have := mul_nonpos_of_nonpos_of_nonneg F2 (show 0 ≤ s05_F j x by linarith [F x hx])
        linarith [mul_self_nonneg (s05_F1 j x)]
      have := div_nonpos_of_nonpos_of_nonneg n (sq_nonneg (s05_F j x))
      linarith
  have m : q ∈ Icc (0.39:ℝ) 0.442 := ⟨q0, q1⟩
  -- `-L` lies above its tangent at `q`
  have t1 := s05_tangent (f := fun x => -s05_L j y a b x) (q0 := q) (q := 0.39) (fun x hx => (dL x hx).neg) anti m
    ⟨le_rfl, by norm_num⟩
  have t2 := s05_tangent (f := fun x => -s05_L j y a b x) (q0 := q) (q := 0.442) (fun x hx => (dL x hx).neg) anti m
    ⟨by norm_num, le_rfl⟩
  rcases le_total 0 (s05_T1 j y 0.4 - 0.0982 + 0.017 * (s05_F1 j q / s05_F j q + b)) with c | c
  · have := mul_nonneg c (sub_nonneg.2 q0)
    linarith
  · have := mul_nonpos_of_nonpos_of_nonneg c (sub_nonneg.2 q1)
    linarith

/-- the tangents at `.40` are lower bounds -/
lemma s05_BL {j y a q : ℝ} (j1 : 1.8975 ≤ j) (j2 : j ≤ 2.007) (y0 : 0 ≤ y) (q0 : 0.39 ≤ q) (q1 : q ≤ 0.442)
    (ha : a ≤ log (0.22 / 0.017) + 2 * log y - y * (20 * (0.581 + log (1 - 0.4))) - 2 * log 0.4) :
    s05_L j y a (100 * y / 3 - 5) q ≤ s05_B j y q := by
  have m : q ∈ Icc (0.3:ℝ) 0.442 := ⟨by linarith, q1⟩
  have m4 : (0.4:ℝ) ∈ Icc (0.3:ℝ) 0.442 := ⟨by norm_num, by norm_num⟩
  have T := s05_tangent (f := s05_T j y) (f' := s05_T1 j y) (l := 0.3) (u := 0.442)
    (fun x hx => (s05_dT j1 j2 hx.1 hx.2).1)
    (s05_mono_of (fun x hx => (s05_dT j1 j2 hx.1 hx.2).2) (fun x hx => s05_T2pos j1 j2 y0 hx.1 hx.2)) m4 m
  have dl : ∀ x ∈ Icc (0.3:ℝ) 0.442, HasDerivAt (fun x => -(y * (20 * (0.581 + log (1 - x)))) - 2 * log x)
      (20 * y / (1 - x) - 2 / x) x := by
    intro x hx
    have r : 1 - x ≠ 0 := by linarith [hx.2]
    have x0 : x ≠ 0 := by linarith [hx.1]
    have L := ((hasDerivAt_id x).const_sub 1).log r
    have h := ((((L.const_add 0.581).const_mul 20).const_mul y).neg).sub ((hasDerivAt_log x0).const_mul 2)
    refine h.congr_deriv ?_
    simp only [id]; ring
  have mono : MonotoneOn (fun x => 20 * y / (1 - x) - 2 / x) (Icc (0.3:ℝ) 0.442) := by
    refine s05_mono_of (f'' := fun x => 20 * y / (1 - x) ^ 2 + 2 / x ^ 2) (fun x hx => ?_) (fun x hx => ?_)
    · have r : 1 - x ≠ 0 := by linarith [hx.2]
      have x0 : x ≠ 0 := by linarith [hx.1]
      have b := (hasDerivAt_const x (20 * y)).div ((hasDerivAt_id x).const_sub 1) r
      have c := (hasDerivAt_const x (2:ℝ)).div (hasDerivAt_id x) x0
      refine (b.sub c).congr_deriv ?_
      simp only [id]; ring
    · exact add_nonneg (div_nonneg (by linarith) (sq_nonneg _)) (div_nonneg (by norm_num) (sq_nonneg _))
  have l := s05_tangent dl mono m4 m
  have e : 20 * y / (1 - 0.4) - 2 / 0.4 = 100 * y / 3 - 5 := by ring
  rw [e] at l
  unfold s05_L s05_B
  linarith

lemma s05_B_pos {j y q : ℝ} (c : j = 2.007 ∧ y = 1 ∨ j = 1.8975 ∧ y = 2) (q0 : 0.3 ≤ q) (q1 : q ≤ 0.442) :
    0 < s05_B j y q := by
  rcases le_total q 0.39 with h | h
  · rcases c with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact s05_low1 q0 h
    · exact s05_low2 q0 h
  have l06 := s05_lam40
  have e04 : log (1 - 0.4) = log 0.6 := by norm_num
  have l4 : log (0.22 / 0.017) - 2 * log 0.4 = log (0.22 / 0.017 / 0.16) := by
    rw [log_div (y := 0.16) (by norm_num) (by norm_num), show (0.16:ℝ) = 0.4 ^ 2 by norm_num, log_pow]
    push_cast; ring
  have A : 4.39 ≤ log (0.22 / 0.017 / 0.16) ∧ log (0.22 / 0.017 / 0.16) ≤ 4.40 := by
    have h := s05_lk (a := 0.22 / 0.017 / 0.16) (x := 1 - 0.22 / 0.017 / 0.16 / 2 ^ 7) 7 (by ring) (by norm_num) (by norm_num) 8
    norm_num [Finset.sum_range_succ] at h ⊢
    constructor <;> linarith [h.1, h.2]
  have lf : ∀ (a x l : ℝ) (k n : ℕ), 2 ^ k * a = 1 - x → 0 ≤ x → x < 1 →
      l ≤ -(k * 0.6931472) - (∑ i ∈ Finset.range n, x ^ (i + 1) / (i + 1)) - x ^ (n + 1) / (1 - x) → l ≤ log a := by
    intro a x l k n e x0 x1 h
    have a0 : a ≠ 0 := by
      intro c; rw [c, mul_zero] at e; linarith
    have e2 : k * log 2 + log a = log (1 - x) := by
      rw [← e, log_mul (pow_ne_zero _ two_ne_zero) a0, log_pow]
    have := mul_le_mul_of_nonneg_left s05_l2.2.le (Nat.cast_nonneg (α := ℝ) k)
    linarith [(s05_lg x0 x1 n).1]
  rcases c with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · refine lt_of_lt_of_le ?_ (s05_BL (a := 4.39 - 1.404) (by norm_num) le_rfl (by norm_num) h q1
      (by rw [log_one, e04]; linarith [A.1]))
    refine s05_high (by norm_num) le_rfl (by norm_num) h q1 ?_ ?_
    · have F : -1.74 ≤ log (s05_F 2.007 0.39) := by
        refine lf _ (1 - 4 * s05_F 2.007 0.39) _ 2 10 (by ring) ?_ ?_ ?_ <;>
          norm_num [s05_F, s05_J, Finset.sum_range_succ]
      have v : 0 < s05_L 2.007 1 (4.39 - 1.404) (100 * 1 / 3 - 5) 0.39 - 0.017 * (log (s05_F 2.007 0.39) - -1.74) := by
        unfold s05_L
        norm_num [s05_T, s05_T1, s05_F1, s05_C, s05_C1, s05_F, s05_J]
        ring_nf
        norm_num
      linarith
    · have F : -2.49 ≤ log (s05_F 2.007 0.442) := by
        refine lf _ (1 - 8 * s05_F 2.007 0.442) _ 3 10 (by ring) ?_ ?_ ?_ <;>
          norm_num [s05_F, s05_J, Finset.sum_range_succ]
      have v : 0 < s05_L 2.007 1 (4.39 - 1.404) (100 * 1 / 3 - 5) 0.442 - 0.017 * (log (s05_F 2.007 0.442) - -2.49) := by
        unfold s05_L
        norm_num [s05_T, s05_T1, s05_F1, s05_C, s05_C1, s05_F, s05_J]
        ring_nf
        norm_num
      linarith
  · refine lt_of_lt_of_le ?_ (s05_BL (a := 4.39 + 2 * 0.693147 - 2.808) le_rfl (by norm_num) (by norm_num) h q1
      (by rw [e04]; linarith [A.1, s05_l2.1]))
    refine s05_high le_rfl (by norm_num) (by norm_num) h q1 ?_ ?_
    · have F : -1.86 ≤ log (s05_F 1.8975 0.39) := by
        refine lf _ (1 - 4 * s05_F 1.8975 0.39) _ 2 12 (by ring) ?_ ?_ ?_ <;>
          norm_num [s05_F, s05_J, Finset.sum_range_succ]
      have v : 0 < s05_L 1.8975 2 (4.39 + 2 * 0.693147 - 2.808) (100 * 2 / 3 - 5) 0.39
          - 0.017 * (log (s05_F 1.8975 0.39) - -1.86) := by
        unfold s05_L
        norm_num [s05_T, s05_T1, s05_F1, s05_C, s05_C1, s05_F, s05_J]
        ring_nf
        norm_num
      linarith
    · have F : -2.82 ≤ log (s05_F 1.8975 0.442) := by
        refine lf _ (1 - 16 * s05_F 1.8975 0.442) _ 4 8 (by ring) ?_ ?_ ?_ <;>
          norm_num [s05_F, s05_J, Finset.sum_range_succ]
      have v : 0 < s05_L 1.8975 2 (4.39 + 2 * 0.693147 - 2.808) (100 * 2 / 3 - 5) 0.442
          - 0.017 * (log (s05_F 1.8975 0.442) - -2.82) := by
        unfold s05_L
        norm_num [s05_T, s05_T1, s05_F1, s05_C, s05_C1, s05_F, s05_J]
        ring_nf
        norm_num
      linarith

/-! ## ONE-LOG, `1 ≤ y ≤ 2` -/
lemma s05_onelog {y q : ℝ} (y1 : 1 ≤ y) (y2 : y ≤ 2) (q0 : 0.3 ≤ q) (q1 : q ≤ 0.442) :
    0 < s05_B (1.788 + 0.219 / y) y q := by
  have y0 : 0 < y := by linarith
  have q00 : 0 < q := by linarith
  have r : 0 < 1 - q := by linarith
  obtain ⟨w, hw⟩ : ∃ w, w = q * (1 - q) := ⟨_, rfl⟩
  have w0 : 0 < w := hw ▸ mul_pos q00 r
  have w1 : w ≤ 0.2467 := by rw [hw]; nlinarith
  obtain ⟨f, hf⟩ : ∃ f, f = 0.992 - 3.016 * q + 1.94 * 1.788 * (q * w) := ⟨_, rfl⟩
  obtain ⟨δ, hδ⟩ : ∃ δ, δ = 1.94 * 0.219 * (q * w) := ⟨_, rfl⟩
  obtain ⟨u, hu⟩ : ∃ u, u = 1 - 1.788 * w := ⟨_, rfl⟩
  obtain ⟨v, hv⟩ : ∃ v, v = 0.219 * w := ⟨_, rfl⟩
  have u0 : 0 < u := by linarith
  have v0 : 0 < v := by linarith
  have uv : 0 < u - v := by linarith
  have f0 : 0 < f := by
    have t := sub_nonneg.2 q1
    rw [hf, hw]; nlinarith [pow_nonneg t 2, pow_nonneg t 3]
  have δ0 : 0 < δ := by rw [hδ]; positivity
  -- `B` as a function of `y`
  have e : ∀ z, 1 ≤ z → z ≤ 2 → s05_B (1.788 + 0.219 / z) z q =
      (0.8 * (f * z + δ) - 0.4 * (f / u * z + (δ + f * v / u) / u + v * (δ + f * v / u) / u * (u * z - v)⁻¹))
      + 0.017 * (1 + (log (0.22 / 0.017) + log z + log (f * z + δ) - z * (20 * (0.581 + log (1 - q))) - 2 * log q))
      - 0.0982 * q := by
    intro z z1 _
    have z0 : 0 < z := by linarith
    have uz : 0 < u * z - v := by
      have := mul_le_mul_of_nonneg_left z1 u0.le
      linarith
    have eJ : s05_J (1.788 + 0.219 / z) q = (1.788 * w + v / z) := by
      unfold s05_J; rw [← hw, hv]; ring
    have eF : s05_F (1.788 + 0.219 / z) q = (f * z + δ) / z := by
      unfold s05_F; rw [eJ, hf, hδ, hv]; field_simp; ring
    have e1 : 1 - (1.788 * w + v / z) = (u * z - v) / z := by rw [hu]; field_simp; ring
    have eT : s05_T (1.788 + 0.219 / z) z q = 0.8 * (f * z + δ)
        - 0.4 * (f / u * z + (δ + f * v / u) / u + v * (δ + f * v / u) / u * (u * z - v)⁻¹) := by
      have E1 : (u * z - v)⁻¹ * (u * z - v) = 1 := inv_mul_cancel₀ uz.ne'
      have E2 : u⁻¹ * u = 1 := inv_mul_cancel₀ u0.ne'
      unfold s05_T s05_C
      rw [eF, eJ, e1, ← mul_assoc, mul_div_cancel₀ _ z0.ne', div_div_eq_mul_div, div_eq_mul_inv (0.4 * z)]
      simp only [div_eq_mul_inv _ u]
      obtain ⟨Y, hY⟩ : ∃ Y, Y = (u * z - v)⁻¹ := ⟨_, rfl⟩
      obtain ⟨U, hU⟩ : ∃ U, U = u⁻¹ := ⟨_, rfl⟩
      rw [← hY] at E1 ⊢
      rw [← hU] at E2 ⊢
      linear_combination (-0.4 * (f * U * z + (δ + f * v * U) * U)) * E1
        + (0.4 * Y * (f * z ^ 2 + z * (δ + f * U * v))) * E2
    have P : 0 < f * z + δ := add_pos (mul_pos f0 z0) δ0
    unfold s05_B
    rw [eT, eF, log_div P.ne' z0.ne']; ring
  have B1 := s05_B_pos (j := 2.007) (y := 1) (Or.inl ⟨rfl, rfl⟩) q0 q1
  have B2 := s05_B_pos (j := 1.8975) (y := 2) (Or.inr ⟨rfl, rfl⟩) q0 q1
  rw [show (2.007:ℝ) = 1.788 + 0.219 / 1 by norm_num] at B1
  rw [show (1.8975:ℝ) = 1.788 + 0.219 / 2 by norm_num] at B2
  rw [e 1 le_rfl (by norm_num)] at B1
  rw [e 2 (by norm_num) le_rfl] at B2
  rw [e y y1 y2]
  -- concavity in `y`
  obtain ⟨α, hα⟩ : ∃ α, α = 2 - y := ⟨_, rfl⟩
  obtain ⟨β, hβ⟩ : ∃ β, β = y - 1 := ⟨_, rfl⟩
  have α0 : 0 ≤ α := by linarith
  have β0 : 0 ≤ β := by linarith
  have αβ : α + β = 1 := by linarith
  have ey : y = α * 1 + β * 2 := by rw [hα, hβ]; ring
  have inv : (u * y - v)⁻¹ ≤ α * (u * 1 - v)⁻¹ + β * (u * 2 - v)⁻¹ := by
    have h := (convexOn_zpow (𝕜 := ℝ) (-1)).2 (x := u * 1 - v) (y := u * 2 - v)
      (show 0 < u * 1 - v by linarith) (show 0 < u * 2 - v by linarith) α0 β0 αβ
    simp only [zpow_neg_one, smul_eq_mul] at h
    have e : α * (u * 1 - v) + β * (u * 2 - v) = u * y - v := by
      rw [ey]; linear_combination (-v) * αβ
    rwa [e] at h
  have lc : ∀ x z : ℝ, 0 < x → 0 < z → α * log x + β * log z ≤ log (α * x + β * z) := fun x z x0 z0 => by
    have h := strictConcaveOn_log_Ioi.concaveOn.2 (x := x) (y := z) x0 z0 α0 β0 αβ
    simpa only [smul_eq_mul] using h
  have l1 := lc 1 2 one_pos two_pos
  rw [← ey] at l1
  have l2 := lc (f * 1 + δ) (f * 2 + δ) (by linarith) (by linarith)
  have e2 : α * (f * 1 + δ) + β * (f * 2 + δ) = f * y + δ := by rw [ey]; linear_combination δ * αβ
  rw [e2] at l2
  have k0 : 0 ≤ 0.4 * (v * (δ + f * v / u) / u) := by positivity
  have inv' := mul_le_mul_of_nonneg_left inv k0
  obtain ⟨Z1, hZ1⟩ : ∃ z, z = (u * 1 - v)⁻¹ := ⟨_, rfl⟩
  obtain ⟨Z2, hZ2⟩ : ∃ z, z = (u * 2 - v)⁻¹ := ⟨_, rfl⟩
  obtain ⟨Zy, hZy⟩ : ∃ z, z = (u * y - v)⁻¹ := ⟨_, rfl⟩
  rw [← hZ1] at B1 inv'
  rw [← hZ2] at B2 inv'
  rw [← hZy] at inv' ⊢
  have c1 := mul_nonneg α0 B1.le
  have c2 := mul_nonneg β0 B2.le
  rw [log_one] at B1 l1
  have strict : 0 < α * (0.8 * (f * 1 + δ) - 0.4 * (f / u * 1 + (δ + f * v / u) / u + v * (δ + f * v / u) / u * Z1)
        + 0.017 * (1 + (log (0.22 / 0.017) + 0 + log (f * 1 + δ) - 1 * (20 * (0.581 + log (1 - q))) - 2 * log q))
        - 0.0982 * q)
      + β * (0.8 * (f * 2 + δ) - 0.4 * (f / u * 2 + (δ + f * v / u) / u + v * (δ + f * v / u) / u * Z2)
        + 0.017 * (1 + (log (0.22 / 0.017) + log 2 + log (f * 2 + δ) - 2 * (20 * (0.581 + log (1 - q))) - 2 * log q))
        - 0.0982 * q) := by
    rcases eq_or_lt_of_le α0 with c | c
    · have : β = 1 := by linarith
      rw [← c, this, zero_mul, zero_add, one_mul]; exact B2
    · exact add_pos_of_pos_of_nonneg (mul_pos c B1) c2
  linear_combination strict + 0.017 * l1 + 0.017 * l2 + inv'
    + (-(0.4 * ((δ + f * v / u) / u)) + 0.017 * (1 + log (0.22 / 0.017) - 2 * log q) - 0.0982 * q + 0.8 * δ) * αβ
    - (0.8 * f - 0.4 * (f / u) - 0.017 * (20 * (0.581 + log (1 - q)))) * ey

/-- ONE-LOG in the form (1) of END-COMMON -/
lemma s05_one {y q J : ℝ} (y1 : 1 ≤ y) (y2 : y ≤ 2) (q0 : 0.3 ≤ q) (q1 : q ≤ 0.442) (hJ : J = (1.788 + 0.219 / y) * q * (1 - q)) :
    0.0982 * q / (0.992 - q * (2.046 + 0.97 * (1 - 2 * J))) < y * (0.4 * (1 - 2 * J) / (1 - J)) +
      0.22 * y ^ 2 / q ^ 2 * exp (-(y * (20 * (0.581 + log (1 - q))))) := by
  have y0 : 0 < y := by linarith
  have q00 : 0 < q := by linarith
  obtain ⟨j, hj⟩ : ∃ j, j = 1.788 + 0.219 / y := ⟨_, rfl⟩
  have j1 : 1.8975 ≤ j := by
    have : 0.219 / 2 ≤ 0.219 / y := div_le_div_of_nonneg_left (by norm_num) y0 y2
    norm_num at this; linarith
  have j2 : j ≤ 2.007 := by
    have : 0.219 / y ≤ 0.219 := div_le_self (by norm_num) y1
    linarith
  have eJ : J = s05_J j q := by rw [hJ, s05_J, hj]; ring
  have eD : 0.992 - q * (2.046 + 0.97 * (1 - 2 * J)) = s05_F j q := by rw [eJ, s05_F]; ring
  have J5 := (s05_J5 j1 j2 q0 q1).2
  have eC : 0.4 * (1 - 2 * J) / (1 - J) = s05_C j q := by
    have : 1 - s05_J j q ≠ 0 := by linarith
    rw [eJ, s05_C]; field_simp; ring
  have F := s05_Fpos j1 j2 q0 q1
  have F0 : 0 < s05_F j q := by linarith
  have B := s05_onelog y1 y2 q0 q1
  rw [← hj] at B
  rw [eD, eC, div_lt_iff₀ F0]
  obtain ⟨H, hH⟩ : ∃ H, H = 0.22 * y ^ 2 / q ^ 2 * exp (-(y * (20 * (0.581 + log (1 - q))))) * s05_F j q := ⟨_, rfl⟩
  have H0 : 0 < H := by rw [hH]; positivity
  have l : log (H / 0.017) = log (0.22 / 0.017) + 2 * log y + log (s05_F j q)
      - y * (20 * (0.581 + log (1 - q))) - 2 * log q := by
    have e : H / 0.017 = 0.22 / 0.017 * y ^ 2 * s05_F j q * exp (-(y * (20 * (0.581 + log (1 - q))))) / q ^ 2 := by
      rw [hH]; ring
    rw [e, log_div (mul_pos (by positivity) (exp_pos _)).ne' (pow_ne_zero 2 q00.ne'),
      log_mul (mul_pos (by positivity) F0).ne' (exp_pos _).ne', log_mul (by positivity) F0.ne',
      log_mul (by norm_num) (pow_ne_zero 2 y0.ne'), log_exp, log_pow, log_pow]
    push_cast; ring
  have tl := log_le_sub_one_of_pos (show 0 < H / 0.017 by positivity)
  unfold s05_B s05_T at B
  rw [← l] at B
  have e : (y * s05_C j q + 0.22 * y ^ 2 / q ^ 2 * exp (-(y * (20 * (0.581 + log (1 - q)))))) * s05_F j q
      = y * (s05_F j q * s05_C j q) + H := by rw [hH]; ring
  rw [e]
  have : 0.017 * (H / 0.017) = H := by ring
  linarith

/-! ## END-COMMON §2, `y ≥ 2`, `J = 1.8975 q (1-q)` -/
def s05_G (q : ℝ) : ℝ := s05_F 1.8975 q * s05_C 1.8975 q - 0.0982 / 6.2 * (q * (20 * (0.581 + log (1 - q))))
def s05_G1 (q : ℝ) : ℝ := s05_F1 1.8975 q * s05_C 1.8975 q + s05_F 1.8975 q * s05_C1 1.8975 q
  - 0.0982 / 6.2 * (20 * (0.581 + log (1 - q)) - 20 * q / (1 - q))
def s05_G2 (q : ℝ) : ℝ := s05_F2 1.8975 q * s05_C 1.8975 q + 2 * (s05_F1 1.8975 q * s05_C1 1.8975 q)
  + s05_F 1.8975 q * s05_C2 1.8975 q + 0.0982 / 6.2 * (20 * (2 - q) / (1 - q) ^ 2)

lemma s05_G_pos {q : ℝ} (q0 : 0.36 ≤ q) (q1 : q ≤ 0.442) : 0 < s05_G q := by
  have j1 : (1.8975:ℝ) ≤ 1.8975 := le_rfl
  have j2 : (1.8975:ℝ) ≤ 2.007 := by norm_num
  have dG : ∀ x ∈ Icc (0.36:ℝ) 0.442, HasDerivAt (fun x => s05_G x - (x - 0.4) ^ 2 / 2) (s05_G1 x - (x - 0.4)) x ∧
      HasDerivAt (fun x => s05_G1 x - (x - 0.4)) (s05_G2 x - 1) x := by
    intro x hx
    have x3 : (0.3:ℝ) ≤ x := by linarith [hx.1]
    have J : s05_J 1.8975 x < 1 := by linarith [(s05_J5 j1 j2 x3 hx.2).2]
    have r : 1 - x ≠ 0 := by linarith [hx.2]
    have L := ((hasDerivAt_id x).const_sub 1).log r
    have Q := (L.const_add 0.581).const_mul 20
    constructor
    · have h := (((s05_dF 1.8975 x).mul (s05_dC J)).sub (((hasDerivAt_id x).mul Q).const_mul (0.0982 / 6.2))).sub
        ((((hasDerivAt_id x).sub_const 0.4).pow 2).div_const 2)
      refine h.congr_deriv ?_
      unfold s05_G1; simp only [id]; push_cast; ring
    · have h := ((((s05_dF1 1.8975 x).mul (s05_dC J)).add ((s05_dF 1.8975 x).mul (s05_dC1 J))).sub
        ((Q.sub (((hasDerivAt_id x).const_mul 20).div ((hasDerivAt_id x).const_sub 1) r)).const_mul (0.0982 / 6.2))).sub
        ((hasDerivAt_id x).sub_const 0.4)
      refine h.congr_deriv ?_
      unfold s05_G2; simp only [id]; field_simp; ring
  have G2 : ∀ x ∈ Icc (0.36:ℝ) 0.442, 0 ≤ s05_G2 x - 1 := by
    intro x hx
    have x3 : (0.3:ℝ) ≤ x := by linarith [hx.1]
    have C := s05_Cr j1 j2 x3 hx.2
    have F := s05_Fpos j1 j2 x3 hx.2
    have F1 := s05_F1b j1 j2 x3 hx.2
    have C1 := s05_C1b j1 j2 x3 hx.2
    have a : -2.55 * 0.14 ≤ s05_F2 1.8975 x * s05_C 1.8975 x := by
      have h1 := mul_le_mul_of_nonneg_right F1.2 C.1.le
      linarith [C.2]
    have b : 1.71 * 0.24 ≤ s05_F1 1.8975 x * s05_C1 1.8975 x := by
      have := mul_le_mul (show (1.71:ℝ) ≤ -s05_F1 1.8975 x by linarith [F1.1])
        (show (0.24:ℝ) ≤ -s05_C1 1.8975 x by linarith [C1.1]) (by norm_num) (by linarith [F1.1])
      linarith
    have c := mul_nonneg (show 0 ≤ s05_F 1.8975 x by linarith) C1.2
    have r : 0 < 1 - x := by linarith [hx.2]
    have d : 80 ≤ 20 * (2 - x) / (1 - x) ^ 2 := by
      rw [le_div_iff₀ (pow_pos r 2)]
      nlinarith [mul_nonneg (sub_nonneg.2 hx.1) (sub_nonneg.2 hx.2)]
    unfold s05_G2; linarith
  have t := s05_tangent (f := fun x => s05_G x - (x - 0.4) ^ 2 / 2) (f' := fun x => s05_G1 x - (x - 0.4))
    (fun x hx => (dG x hx).1) (s05_mono_of (fun x hx => (dG x hx).2) G2)
    (q0 := 0.4) (q := q) ⟨by norm_num, by norm_num⟩ ⟨q0, q1⟩
  have e06 : log (1 - 0.4) = log 0.6 := by norm_num
  have l := s05_lam40
  have v : 0.00019 ≤ s05_G 0.4 := by
    have e : s05_G 0.4 = s05_F 1.8975 0.4 * s05_C 1.8975 0.4 - 0.0982 / 6.2 * (0.4 * (20 * (0.581 + log 0.6))) := by
      unfold s05_G; rw [e06]
    have FC : 0.009106 ≤ s05_F 1.8975 0.4 * s05_C 1.8975 0.4 := by norm_num [s05_F, s05_C, s05_J]
    rw [e]; linarith [l.2]
  have d : -0.006 ≤ s05_G1 0.4 ∧ s05_G1 0.4 ≤ 0.006 := by
    have e : s05_G1 0.4 = (s05_F1 1.8975 0.4 * s05_C 1.8975 0.4 + s05_F 1.8975 0.4 * s05_C1 1.8975 0.4
        + 0.0982 / 6.2 * (20 * 0.4 / 0.6)) - 0.0982 / 6.2 * (20 * (0.581 + log 0.6)) := by
      unfold s05_G1; rw [e06]; norm_num; ring
    have A : 0.0196 ≤ s05_F1 1.8975 0.4 * s05_C 1.8975 0.4 + s05_F 1.8975 0.4 * s05_C1 1.8975 0.4
        + 0.0982 / 6.2 * (20 * 0.4 / 0.6) ∧ s05_F1 1.8975 0.4 * s05_C 1.8975 0.4 + s05_F 1.8975 0.4 * s05_C1 1.8975 0.4
        + 0.0982 / 6.2 * (20 * 0.4 / 0.6) ≤ 0.0197 := by
      norm_num [s05_F1, s05_F, s05_C, s05_C1, s05_J]
    rw [e]; constructor <;> linarith [l.1, l.2, A.1, A.2]
  have sq := sq_nonneg (q - 0.4)
  simp only [sub_self] at t
  have key : 0 < s05_G 0.4 + s05_G1 0.4 * (q - 0.4) + (q - 0.4) ^ 2 / 2 := by
    rcases le_total 0 (q - 0.4) with c | c
    · have := mul_le_mul_of_nonneg_right d.1 c
      nlinarith [sq_nonneg (q - 0.4 - 0.006)]
    · have := mul_le_mul_of_nonpos_right d.2 c
      nlinarith [sq_nonneg (q - 0.4 + 0.006)]
  linarith

/-- the scalar comparison `(1/x - 1) e^{6.2x} < 36.6` -/
lemma s05_xe {x : ℝ} (x0 : 1 / 8 ≤ x) (x1 : x < 1) : (1 - x) * exp (6.2 * x) < 36.6 * x := by
  have xp : 0 < x := by linarith
  have ev : ∀ z t : ℝ, 0 ≤ t → t ≤ 1 → 6.2 * z = (5:ℕ) * (1:ℝ) + t → exp (6.2 * z) ≤ 148.414 * (1 + t + t ^ 2 / 2 + t ^ 3 / 6 + t ^ 4 * 5 / 96) := by
    intro z t t0 t1 e
    rw [e, exp_add]
    have h1 : exp (((5:ℕ):ℝ) * 1) ≤ 148.414 := by
      rw [exp_nat_mul]
      refine (pow_le_pow_left₀ (exp_pos 1).le exp_one_lt_d9.le 5).trans (by norm_num)
    have h2 := exp_bound' t0 t1 (n := 4) (by norm_num)
    norm_num [Finset.sum_range_succ, Nat.factorial] at h2
    exact mul_le_mul h1 (by linarith) (exp_pos _).le (by norm_num)
  -- the derivative of `(1-x) e^{6.2x} / x`
  have d : ∀ z : ℝ, 0 < z → HasDerivAt (fun z => (1 - z) * exp (6.2 * z) / z) (exp (6.2 * z) * (6.2 * z * (1 - z) - 1) / z ^ 2) z := by
    intro z z0
    have h := (((hasDerivAt_id z).const_sub 1).mul (((hasDerivAt_id z).const_mul 6.2).exp)).div (hasDerivAt_id z) z0.ne'
    refine h.congr_deriv ?_
    simp only [id, Pi.mul_apply]; field_simp; ring
  suffices h : (1 - x) * exp (6.2 * x) / x < 36.6 by
    rwa [div_lt_iff₀ xp] at h
  have v798 : ∀ z : ℝ, 0.797 ≤ z → z ≤ 0.798 → (1 - z) * exp (6.2 * z) / z < 36.6 := by
    intro z z7 z8
    have h1 : exp (6.2 * z) ≤ exp (6.2 * 0.798) := exp_le_exp.2 (by linarith)
    have h3 : exp (6.2 * 0.798) ≤ 141 := by
      have e : (6.2:ℝ) * 0.798 = (4:ℕ) * (1:ℝ) + 0.9476 := by norm_num
      rw [e, exp_add]
      have a : exp (((4:ℕ):ℝ) * 1) ≤ 54.5982 := by
        rw [exp_nat_mul]
        refine (pow_le_pow_left₀ (exp_pos 1).le exp_one_lt_d9.le 4).trans (by norm_num)
      have b := exp_bound' (x := 0.9476) (by norm_num) (by norm_num) (n := 8) (by norm_num)
      norm_num [Finset.sum_range_succ, Nat.factorial] at b
      rw [show (0.9476:ℝ) = 2369 / 2500 by norm_num]
      refine (mul_le_mul a b (exp_pos _).le (by norm_num)).trans ?_
      norm_num
    rw [div_lt_iff₀ (by linarith)]
    have := mul_le_mul (show 1 - z ≤ 0.203 by linarith) (h1.trans h3) (exp_pos _).le (by norm_num)
    linarith
  rcases le_total x 0.25 with c | c
  · have h1 : exp (6.2 * x) ≤ 4.72 := by
      refine (exp_le_exp.2 (show 6.2 * x ≤ (1:ℝ) + 0.55 by linarith)).trans ?_
      rw [exp_add]
      have b := exp_bound' (x := 0.55) (by norm_num) (by norm_num) (n := 5) (by norm_num)
      norm_num [Finset.sum_range_succ, Nat.factorial] at b
      rw [show (0.55:ℝ) = 11 / 20 by norm_num]
      refine (mul_le_mul exp_one_lt_d9.le b (exp_pos _).le (by norm_num)).trans ?_
      norm_num
    rw [div_lt_iff₀ xp]
    have := mul_le_mul (show 1 - x ≤ 0.875 by linarith) h1 (exp_pos _).le (by norm_num)
    linarith
  rcases le_total x 0.797 with c2 | c2
  · have m : MonotoneOn (fun z => (1 - z) * exp (6.2 * z) / z) (Icc 0.25 0.797) := by
      refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc _ _)
        (fun z hz => (d z (by linarith [hz.1])).continuousAt.continuousWithinAt)
        (fun z hz => (d z (by linarith [(interior_subset hz).1])).hasDerivWithinAt) fun z hz => ?_
      have hz' := interior_subset hz
      refine div_nonneg (mul_nonneg (exp_pos _).le ?_) (sq_nonneg z)
      have := mul_nonneg (sub_nonneg.2 hz'.1) (sub_nonneg.2 hz'.2)
      nlinarith [hz'.1, hz'.2]
    exact (m ⟨c, c2⟩ ⟨by norm_num, le_rfl⟩ c2).trans_lt (v798 _ le_rfl (by norm_num))
  rcases le_total x 0.798 with c3 | c3
  · exact v798 x c2 c3
  have m : AntitoneOn (fun z => (1 - z) * exp (6.2 * z) / z) (Icc 0.798 1) := by
    refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc _ _)
      (fun z hz => (d z (by linarith [hz.1])).continuousAt.continuousWithinAt)
      (fun z hz => (d z (by linarith [(interior_subset hz).1])).hasDerivWithinAt) fun z hz => ?_
    have hz' := interior_subset hz
    refine div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos (exp_pos _).le ?_) (sq_nonneg z)
    have := mul_nonneg (sub_nonneg.2 hz'.1) (sub_nonneg.2 hz'.2)
    nlinarith [hz'.1, hz'.2]
  exact (m ⟨le_rfl, by norm_num⟩ ⟨c3, x1.le⟩ c3).trans_lt (v798 _ (by norm_num) le_rfl)

/-- END-COMMON (1) at the upper endpoint, `y ≥ 2` -/
lemma s05_two {y q J : ℝ} (y2 : 2 ≤ y) (q0 : 0.3 ≤ q) (q1 : q ≤ 0.442) (hJ : J = 1.8975 * q * (1 - q)) :
    0.0982 * q / (0.992 - q * (2.046 + 0.97 * (1 - 2 * J))) < y * (0.4 * (1 - 2 * J) / (1 - J)) +
      0.22 * y ^ 2 / q ^ 2 * exp (-(y * (20 * (0.581 + log (1 - q))))) := by
  have j1 : (1.8975:ℝ) ≤ 1.8975 := le_rfl
  have j2 : (1.8975:ℝ) ≤ 2.007 := by norm_num
  have y0 : 0 < y := by linarith
  have q00 : 0 < q := by linarith
  have eJ : J = s05_J 1.8975 q := by rw [hJ, s05_J]; ring
  have eD : 0.992 - q * (2.046 + 0.97 * (1 - 2 * J)) = s05_F 1.8975 q := by rw [eJ, s05_F]; ring
  have J5 := (s05_J5 j1 j2 q0 q1).2
  have eC : 0.4 * (1 - 2 * J) / (1 - J) = s05_C 1.8975 q := by
    have : 1 - s05_J 1.8975 q ≠ 0 := by linarith
    rw [eJ, s05_C]; field_simp; ring
  have F6 := s05_Fpos j1 j2 q0 q1
  have C0 := (s05_Cr j1 j2 q0 q1).1
  rw [eD, eC]
  obtain ⟨F, hF⟩ : ∃ z, z = s05_F 1.8975 q := ⟨_, rfl⟩
  obtain ⟨C, hC⟩ : ∃ z, z = s05_C 1.8975 q := ⟨_, rfl⟩
  obtain ⟨lm, hl⟩ : ∃ z, z = 20 * (0.581 + log (1 - q)) := ⟨_, rfl⟩
  rw [← hF] at F6 ⊢
  rw [← hC] at C0 ⊢
  rw [← hl]
  have F0 : 0 < F := by linarith
  obtain ⟨D, hD⟩ : ∃ z, z = 0.0982 * q / F := ⟨_, rfl⟩
  rw [← hD]
  have D0 : 0 < D := hD ▸ div_pos (by linarith) F0
  have E0 : 0 < 0.22 * y ^ 2 / q ^ 2 * exp (-(y * lm)) := by positivity
  have DF : D * F = 0.0982 * q := by rw [hD, div_mul_cancel₀ _ F0.ne']
  -- `D < 2C` finishes, since `y ≥ 2`
  have small : 0.0982 * q < 2 * C * F → D < y * C + 0.22 * y ^ 2 / q ^ 2 * exp (-(y * lm)) := by
    intro h
    rw [← DF] at h
    have := lt_of_mul_lt_mul_right h F0.le
    have := mul_le_mul_of_nonneg_right y2 C0.le
    linarith
  -- monotonicity in `q`
  have mon : ∀ q', 0.3 ≤ q → q ≤ q' → q' ≤ 0.442 → s05_C 1.8975 q' ≤ C ∧ s05_F 1.8975 q' ≤ F := by
    intro q' _ h1 h2
    have c : AntitoneOn (s05_C 1.8975) (Icc 0.3 0.442) := by
      refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc _ _)
        (fun x hx => (s05_dC (by linarith [(s05_J5 j1 j2 hx.1 hx.2).2])).continuousAt.continuousWithinAt)
        (fun x hx => (s05_dC (by linarith [(s05_J5 j1 j2 (interior_subset hx).1 (interior_subset hx).2).2])).hasDerivWithinAt)
        fun x hx => ?_
      exact (s05_C1b j1 j2 (interior_subset hx).1 (interior_subset hx).2).1.trans (by norm_num)
    have f : AntitoneOn (s05_F 1.8975) (Icc 0.3 0.442) := by
      refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc _ _)
        (fun x _ => (s05_dF 1.8975 x).continuousAt.continuousWithinAt) (fun x _ => (s05_dF 1.8975 x).hasDerivWithinAt)
        fun x hx => ?_
      exact (s05_F1b j1 j2 (interior_subset hx).1 (interior_subset hx).2).1.trans (by norm_num)
    rw [hC, hF]
    exact ⟨c ⟨q0, q1⟩ ⟨q0.trans h1, h2⟩ h1, f ⟨q0, q1⟩ ⟨q0.trans h1, h2⟩ h1⟩
  rcases le_total q 0.36 with c36 | c36
  · refine small ?_
    have m := mon 0.36 q0 c36 (by norm_num)
    have v : 0.0982 * 0.36 < 2 * s05_C 1.8975 0.36 * s05_F 1.8975 0.36 := by norm_num [s05_C, s05_F, s05_J]
    have C6 : 0 ≤ s05_C 1.8975 0.36 := by norm_num [s05_C, s05_J]
    have F6' : 0 ≤ s05_F 1.8975 0.36 := by norm_num [s05_F, s05_J]
    have := mul_le_mul (mul_le_mul_of_nonneg_left m.1 (show (0:ℝ) ≤ 2 by norm_num)) m.2 F6'
      (show 0 ≤ 2 * C by linarith)
    linarith
  have G := s05_G_pos c36 q1
  have G' : 0.0982 * q * lm < 6.2 * (F * C) := by
    unfold s05_G at G
    rw [← hF, ← hC, ← hl] at G
    linarith
  have lD : lm < 6.2 * (C / D) := by
    rw [← DF] at G'
    have h : (lm * D) * F < (6.2 * C) * F := by linarith
    have := lt_of_mul_lt_mul_right h F0.le
    rw [← mul_div_assoc, lt_div_iff₀ D0]; exact this
  -- `D/C < 16`
  have C05 : 0.048 ≤ C := by
    have m := (mon q q0 le_rfl q1).1
    have c : AntitoneOn (s05_C 1.8975) (Icc 0.3 0.442) := by
      refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc _ _)
        (fun x hx => (s05_dC (by linarith [(s05_J5 j1 j2 hx.1 hx.2).2])).continuousAt.continuousWithinAt)
        (fun x hx => (s05_dC (by linarith [(s05_J5 j1 j2 (interior_subset hx).1 (interior_subset hx).2).2])).hasDerivWithinAt)
        fun x hx => ?_
      exact (s05_C1b j1 j2 (interior_subset hx).1 (interior_subset hx).2).1.trans (by norm_num)
    have h := c ⟨q0, q1⟩ ⟨by norm_num, le_rfl⟩ q1
    have v : 0.048 ≤ s05_C 1.8975 0.442 := by norm_num [s05_C, s05_J]
    rw [hC]; linarith
  have D16 : D < 16 * C := by
    have h : D * F < (16 * C) * F := by
      rw [DF]
      have := mul_le_mul C05 F6 (by norm_num) C0.le
      linarith
    exact lt_of_mul_lt_mul_right h F0.le
  obtain ⟨x, hx⟩ : ∃ z, z = y * C / D := ⟨_, rfl⟩
  have xD : x * D = y * C := by rw [hx, div_mul_cancel₀ _ D0.ne']
  rcases le_or_gt 1 x with x1 | x1
  · have := mul_le_mul_of_nonneg_right x1 D0.le
    linarith
  have x8 : 1 / 8 ≤ x := by
    have h : (1 / 8) * D ≤ x * D := by
      rw [xD]
      have := mul_le_mul_of_nonneg_right y2 C0.le
      linarith
    exact le_of_mul_le_mul_right h D0
  have x0 : 0 < x := by linarith
  have yl : y * lm ≤ 6.2 * x := by
    have := (mul_lt_mul_of_pos_left lD y0).le
    have e : y * (6.2 * (C / D)) = 6.2 * x := by rw [hx]; ring
    linarith
  -- `C ≤ .091 - .48 (q - .36)` by convexity
  have Cch : C ≤ 0.091 - 0.48 * (q - 0.36) := by
    have cv : ConvexOn ℝ (Icc (0.36:ℝ) 0.442) (s05_C 1.8975) := by
      have J : ∀ z ∈ Icc (0.36:ℝ) 0.442, s05_J 1.8975 z < 1 := fun z hz => by
        linarith [(s05_J5 j1 j2 (show 0.3 ≤ z by linarith [hz.1]) hz.2).2]
      have mo := s05_mono_of (f' := s05_C1 1.8975) (f'' := s05_C2 1.8975) (l := 0.36) (u := 0.442)
        (fun z hz => s05_dC1 (J z hz)) (fun z hz => (s05_C1b j1 j2 (show 0.3 ≤ z by linarith [hz.1]) hz.2).2)
      refine MonotoneOn.convexOn_of_deriv (convex_Icc _ _)
        (fun z hz => (s05_dC (J z hz)).continuousAt.continuousWithinAt)
        (fun z hz => (s05_dC (J z (interior_subset hz))).differentiableAt.differentiableWithinAt) ?_
      refine (mo.mono interior_subset).congr fun z hz => ?_
      exact (s05_dC (J z (interior_subset hz))).deriv.symm
    have α0 : 0 ≤ (0.442 - q) / 0.082 := div_nonneg (by linarith) (by norm_num)
    have β0 : 0 ≤ (q - 0.36) / 0.082 := div_nonneg (by linarith) (by norm_num)
    have αβ : (0.442 - q) / 0.082 + (q - 0.36) / 0.082 = 1 := by ring
    have h := cv.2 (x := 0.36) (y := 0.442) ⟨le_rfl, by norm_num⟩ ⟨by norm_num, le_rfl⟩ α0 β0 αβ
    simp only [smul_eq_mul] at h
    have e : (0.442 - q) / 0.082 * 0.36 + (q - 0.36) / 0.082 * 0.442 = q := by ring
    rw [e, ← hC] at h
    have a : s05_C 1.8975 0.36 ≤ 0.091 := by norm_num [s05_C, s05_J]
    have b : s05_C 1.8975 0.442 ≤ 0.05164 := by norm_num [s05_C, s05_J]
    have := mul_le_mul_of_nonneg_left a α0
    have := mul_le_mul_of_nonneg_left b β0
    linarith
  have q2C : q ^ 2 * C ≤ 0.012 := by
    refine (mul_le_mul_of_nonneg_left Cch (sq_nonneg q)).trans ?_
    have t := sub_nonneg.2 c36
    have u := sub_nonneg.2 q1
    nlinarith [mul_nonneg t u, sq_nonneg (q - 0.44), mul_nonneg (mul_nonneg t u) t, mul_nonneg (mul_nonneg t u) u]
  have xe := s05_xe x8 x1
  have E : exp (-(6.2 * x)) ≤ exp (-(y * lm)) := exp_le_exp.2 (by linarith)
  have yD : y = x * D / C := by rw [xD]; field_simp
  have ysq : 2 * (x * D / C) ≤ y ^ 2 := by
    rw [← yD, sq]; exact mul_le_mul_of_nonneg_right y2 y0.le
  have main : D * (1 - x) < 0.22 * y ^ 2 / q ^ 2 * exp (-(y * lm)) := by
    have h1 : 0.22 * (2 * (x * D / C)) / q ^ 2 * exp (-(6.2 * x)) ≤ 0.22 * y ^ 2 / q ^ 2 * exp (-(y * lm)) := by
      refine mul_le_mul (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left ysq (by norm_num)) (sq_nonneg q)) E
        (exp_pos _).le (by positivity)
    refine lt_of_lt_of_le ?_ h1
    have e : 0.22 * (2 * (x * D / C)) / q ^ 2 * exp (-(6.2 * x)) = D * (0.44 * x / (q ^ 2 * C * exp (6.2 * x))) := by
      rw [exp_neg]
      have := (exp_pos (6.2 * x)).ne'
      have := q00.ne'
      have := C0.ne'
      field_simp; ring
    rw [e]
    refine mul_lt_mul_of_pos_left ?_ D0
    rw [lt_div_iff₀ (mul_pos (mul_pos (pow_pos q00 2) C0) (exp_pos _))]
    have h2 := mul_le_mul_of_nonneg_right q2C (mul_nonneg (show 0 ≤ 1 - x by linarith) (exp_pos (6.2 * x)).le)
    linarith
  linarith

/-- contract `upper` -/
theorem s05_upper {y q J : ℝ} (y1 : 1 ≤ y) (q0 : 0.3 ≤ q) (q1 : q ≤ 0.442) (hJ : J = (1.788 + 0.219 / min y 2) * q * (1 - q)) :
    0.0982 * q / (0.992 - q * (2.046 + 0.97 * (1 - 2 * J))) < y * (0.4 * (1 - 2 * J) / (1 - J)) +
      0.22 * y ^ 2 / q ^ 2 * exp (-(y * (20 * (0.581 + log (1 - q))))) := by
  rcases le_total y 2 with c | c
  · rw [min_eq_left c] at hJ
    exact s05_one y1 c q0 q1 hJ
  · rw [min_eq_right c] at hJ
    have e : (1.788:ℝ) + 0.219 / 2 = 1.8975 := by norm_num
    rw [e] at hJ
    exact s05_two c q0 q1 hJ

end
end Smol1
