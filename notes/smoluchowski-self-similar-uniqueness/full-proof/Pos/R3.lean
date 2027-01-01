import Pos.Region
import Pos.Gam
/-! R3: `0.45 ≤ a ≤ 0.55`, `0 < a - b ≤ 0.10` (PAPER.md 1078-1208). -/
open MeasureTheory Set Filter Topology Real Bio.smoluchowski_self_similar_uniqueness
namespace Smol1
noncomputable section

/-! ### numbers -/
lemma r3_log186 : (0.62:ℝ) ≤ log 1.86 := by
  rw [le_log_iff_exp_le (by norm_num)]
  refine (exp_bound' (x := 0.62) (by norm_num) (by norm_num) (n := 5) (by norm_num)).trans ?_
  norm_num [Finset.sum_range_succ, Nat.factorial]
lemma r3_logle {y c : ℝ} (y0 : 0 < y) (c0 : 0 ≤ c) (h : y ≤ ∑ i ∈ Finset.range 6, c ^ i / i.factorial) : log y ≤ c := by
  rw [log_le_iff_le_exp y0]; exact h.trans (sum_le_exp_of_nonneg c0 6)

lemma r3_T2a {j : ℝ} (h1 : 0.45 ≤ j) (h2 : j ≤ 0.55) : 0.83 * j ≤ S2 j ∧ S2 j ≤ j := by
  have j0 : 0 < j := by linarith
  have j1 : j < 1 := by linarith
  have h := S2_bounds j0 j1
  have p : 0 ≤ (j - 0.45) * (0.55 - j) := mul_nonneg (by linarith) (by linarith)
  constructor
  · refine le_trans ?_ h.1
    have : (1 + j) * (1 - j) ^ 2 / (1 - j / 2) ≤ 1 + j - j ^ 2 - (1 - j) * (1 + j / 2) * j - 0.83 * j := by
      rw [div_le_iff₀ (by linarith)]
      nlinarith [mul_nonneg p j0.le]
    linarith
  · refine h.2.trans ?_
    have : 1 + j - j ^ 2 - (1 - j) * (1 + j / 2) * j - j ≤ (1 + j) * (1 - j) ^ 2 / (1 - j / 3) := by
      rw [le_div_iff₀ (by linarith)]
      nlinarith [mul_nonneg p j0.le]
    linarith
lemma r3_T2b {j : ℝ} (h1 : 0.35 ≤ j) (h2 : j ≤ 0.5) : 0.76 * j ≤ S2 j ∧ S2 j ≤ 0.98 * j := by
  have j0 : 0 < j := by linarith
  have j1 : j < 1 := by linarith
  have h := S2_bounds j0 j1
  have p : 0 ≤ (j - 0.35) * (0.5 - j) := mul_nonneg (by linarith) (by linarith)
  constructor
  · refine le_trans ?_ h.1
    have : (1 + j) * (1 - j) ^ 2 / (1 - j / 2) ≤ 1 + j - j ^ 2 - (1 - j) * (1 + j / 2) * j - 0.76 * j := by
      rw [div_le_iff₀ (by linarith)]
      nlinarith [mul_nonneg p j0.le]
    linarith
  · refine h.2.trans ?_
    have : 1 + j - j ^ 2 - (1 - j) * (1 + j / 2) * j - 0.98 * j ≤ (1 + j) * (1 - j) ^ 2 / (1 - j / 3) := by
      rw [le_div_iff₀ (by linarith)]
      nlinarith [mul_nonneg p j0.le]
    linarith

/-! ### the paired losses -/
lemma r3_segd {ξ η θ g g' U U' V V' L L' d : ℝ} (d0 : 0 ≤ d) (d1 : d ≤ 0.1) (h0 : PSD ξ η θ g U V L)
    (h1 : PSD ξ η θ (g + g' * 0.1) (U + U' * 0.1) (V + V' * 0.1) (L + L' * 0.1)) :
    PSD ξ η θ (g + g' * d) (U + U' * d) (V + V' * d) (L + L' * d) :=
  PSD_seg (t := 10 * d) (by linarith) (by linarith) h0 h1 (by ring) (by ring) (by ring) (by ring)
lemma r3_segv {ξ η θ γ U V L γ0 U0 V0 L0 γ1 U1 V1 L1 s s0 s1 : ℝ} (h0 : s0 ≤ s) (h1 : s ≤ s1) (h01 : s0 < s1)
    (p0 : PSD ξ η θ γ0 U0 V0 L0) (p1 : PSD ξ η θ γ1 U1 V1 L1)
    (e1 : γ * (s1 - s0) = (s1 - s) * γ0 + (s - s0) * γ1) (e2 : U * (s1 - s0) = (s1 - s) * U0 + (s - s0) * U1)
    (e3 : V * (s1 - s0) = (s1 - s) * V0 + (s - s0) * V1) (e4 : L * (s1 - s0) = (s1 - s) * L0 + (s - s0) * L1) :
    PSD ξ η θ γ U V L := by
  have d : 0 < s1 - s0 := by linarith
  have key : ∀ z z0 z1 : ℝ, z * (s1 - s0) = (s1 - s) * z0 + (s - s0) * z1 →
      z = (1 - (s - s0) / (s1 - s0)) * z0 + (s - s0) / (s1 - s0) * z1 := fun z z0 z1 e => by
    field_simp; linear_combination e
  exact PSD_seg (div_nonneg (by linarith) d.le) ((div_le_one d).2 (by linarith)) p0 p1
    (key _ _ _ e1) (key _ _ _ e2) (key _ _ _ e3) (key _ _ _ e4)

lemma r3_lossA {d J γ : ℝ} (d0 : 0 ≤ d) (d1 : d ≤ 0.1) (J0 : 0.625 - 0.52 * d ≤ J) (J1 : J ≤ 0.674)
    (g0 : -0.25 + 0.23 * d ≤ γ) (g1 : γ ≤ 0.36 + 0.5 * d) :
    PSD 0.38 0.27 0.69 γ (-0.035 - 0.5 * d) ((0.42 - J * (1 + d)) / 2) (J - 0.526 + 1.02 * d) := by
  -- the three corners in `(J, U)`, at both ends of `γ`
  have c : ∀ g g' V V' L L' : ℝ, PSD 0.38 0.27 0.69 g (-0.035) V L →
      PSD 0.38 0.27 0.69 (g + g' * 0.1) (-0.035 + -0.5 * 0.1) (V + V' * 0.1) (L + L' * 0.1) →
      PSD 0.38 0.27 0.69 (g + g' * d) (-0.035 + -0.5 * d) (V + V' * d) (L + L' * d) :=
    fun g g' V V' L L' h0 h1 => r3_segd d0 d1 h0 h1
  have at' : ∀ g g' : ℝ, (g = -0.25 ∧ g' = 0.23) ∨ (g = 0.36 ∧ g' = 0.5) →
      PSD 0.38 0.27 0.69 (g + g' * d) (-0.035 - 0.5 * d) ((0.42 - J * (1 + d)) / 2) (J - 0.526 + 1.02 * d) := by
    intro g g' hg
    have q1 : PSD 0.38 0.27 0.69 (g + g' * d) (-0.035 + -0.5 * d) (-0.1025 + -0.0265 * d) (0.099 + 0.5 * d) := by
      refine c _ _ _ _ _ _ (PSD_of_num ?_ ?_ ?_) (PSD_of_num ?_ ?_ ?_) <;>
        rcases hg with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> norm_num
    have q2 : PSD 0.38 0.27 0.69 (g + g' * d) (-0.035 + -0.5 * d) (-0.1025 + -0.0525 * d) (0.099 + 0.5 * d) := by
      refine c _ _ _ _ _ _ (PSD_of_num ?_ ?_ ?_) (PSD_of_num ?_ ?_ ?_) <;>
        rcases hg with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> norm_num
    have q3 : PSD 0.38 0.27 0.69 (g + g' * d) (-0.035 + -0.5 * d) (-0.127 + -0.337 * d) (0.148 + 1.02 * d) := by
      refine c _ _ _ _ _ _ (PSD_of_num ?_ ?_ ?_) (PSD_of_num ?_ ?_ ?_) <;>
        rcases hg with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> norm_num
    -- at the lower end of `J`
    set Jl := 0.625 - 0.52 * d with hJl
    have low : PSD 0.38 0.27 0.69 (g + g' * d) (-0.035 - 0.5 * d) ((0.42 - Jl * (1 + d)) / 2) (Jl - 0.526 + 1.02 * d) := by
      rcases d0.eq_or_lt with h | h
      · have e : d = 0 := h.symm
        convert q1 using 1 <;> (try rw [hJl]) <;> (try rw [e]) <;> ring
      have dd : d * d ≤ 0.1 * d := mul_le_mul_of_nonneg_right d1 d0
      refine r3_segv (s := Jl * (1 + d) - 0.42) (s0 := 0.205 + 0.053 * d) (s1 := 0.205 + 0.105 * d)
        (by rw [hJl]; nlinarith) (by rw [hJl]; nlinarith) (by linarith) q1 q2 ?_ ?_ ?_ ?_ <;> (rw [hJl]; ring)
    have lt : Jl < 0.674 := by rw [hJl]; linarith
    refine r3_segv (s := J) (s0 := Jl) (s1 := 0.674) J0 J1 lt low q3 ?_ ?_ ?_ ?_ <;> (try rw [hJl]) <;> ring
  have lo := at' _ _ (Or.inl ⟨rfl, rfl⟩)
  have hi := at' _ _ (Or.inr ⟨rfl, rfl⟩)
  refine r3_segv (s := γ) (s0 := -0.25 + 0.23 * d) (s1 := 0.36 + 0.5 * d) g0 g1 (by linarith) lo hi ?_ ?_ ?_ ?_ <;> ring

lemma r3_lossB {d J γ : ℝ} (d0 : 0 ≤ d) (d1 : d ≤ 0.1) (J0 : 0.625 ≤ J) (J1 : J ≤ 0.674 + 0.95 * d)
    (g0 : -0.25 - 0.27 * d ≤ γ) (g1 : γ ≤ 0.36) :
    PSD 0.36 0.25 0.70 γ (-0.03) ((0.45 - J) / 2) (J - 0.535 + 0.7 * d) := by
  have c : ∀ g g' V V' L L' : ℝ, PSD 0.36 0.25 0.70 g (-0.03) V L →
      PSD 0.36 0.25 0.70 (g + g' * 0.1) (-0.03 + 0 * 0.1) (V + V' * 0.1) (L + L' * 0.1) →
      PSD 0.36 0.25 0.70 (g + g' * d) (-0.03 + 0 * d) (V + V' * d) (L + L' * d) :=
    fun g g' V V' L L' h0 h1 => r3_segd d0 d1 h0 h1
  have at' : ∀ g g' : ℝ, (g = -0.25 ∧ g' = -0.27) ∨ (g = 0.36 ∧ g' = 0) →
      PSD 0.36 0.25 0.70 (g + g' * d) (-0.03) ((0.45 - J) / 2) (J - 0.535 + 0.7 * d) := by
    intro g g' hg
    have q1 : PSD 0.36 0.25 0.70 (g + g' * d) (-0.03 + 0 * d) (-0.0875 + 0 * d) (0.09 + 0.7 * d) := by
      refine c _ _ _ _ _ _ (PSD_of_num ?_ ?_ ?_) (PSD_of_num ?_ ?_ ?_) <;>
        rcases hg with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> norm_num
    have q2 : PSD 0.36 0.25 0.70 (g + g' * d) (-0.03 + 0 * d) (-0.112 + -0.475 * d) (0.139 + 1.65 * d) := by
      refine c _ _ _ _ _ _ (PSD_of_num ?_ ?_ ?_) (PSD_of_num ?_ ?_ ?_) <;>
        rcases hg with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> norm_num
    refine r3_segv (s := J) (s0 := 0.625) (s1 := 0.674 + 0.95 * d) J0 J1 (by linarith) q1 q2 ?_ ?_ ?_ ?_ <;> ring
  have lo := at' _ _ (Or.inl ⟨rfl, rfl⟩)
  have hi := at' _ _ (Or.inr ⟨rfl, rfl⟩)
  refine r3_segv (s := γ) (s0 := -0.25 + -0.27 * d) (s1 := 0.36 + 0 * d) (by linarith) (by linarith) (by linarith) lo hi ?_ ?_ ?_ ?_ <;> ring

/-! ### the two channels -/
lemma r3_chanA {a d h : ℝ} (ha : 0.45 ≤ a) (ha' : a ≤ 0.55) (d0 : 0 ≤ d) (d1 : d ≤ 0.1) (had : a ≤ (1 + d) / 2)
    (g0 : -0.25 + 0.23 * d ≤ d + h / 2) (g1 : d + h / 2 ≤ 0.36 + 0.5 * d) :
    ∃ ξ : ℝ, (ξ = 0.34 ∨ ξ = 0.554) ∧ 1 - a ^ 2 - Kpar a d 0.38 0.27 0.69 h ≤ a * (0.474 + 1.02 * d - ξ * h) := by
  have a0 : 0 < a := by linarith
  have a1 : a < 1 := by linarith
  set J := 1 - (a + a ^ 2) / 2 with hJ
  have eJ : hc a 1 / a = J := hc_one a0.ne'
  have J0 : 0.625 - 0.52 * d ≤ J := by
    have h1 : a ^ 2 ≤ ((1 + d) / 2) ^ 2 := pow_le_pow_left₀ a0.le had 2
    have h2 : d * d ≤ 0.1 * d := mul_le_mul_of_nonneg_right d1 d0
    rw [hJ]; nlinarith
  have J1 : J ≤ 0.674 := by
    have h1 : (0.45:ℝ) ^ 2 ≤ a ^ 2 := pow_le_pow_left₀ (by norm_num) ha 2
    rw [hJ]; nlinarith
  have P := r3_lossA d0 d1 J0 J1 g0 g1
  have det : 0 < 0.38 * (1 - (d + h / 2)) * (0.27 * (1 + (d + h / 2))) - (0.69 * (d + h / 2)) ^ 2 := by
    have l : -0.25 ≤ d + h / 2 := by linarith
    have u : d + h / 2 ≤ 0.41 := by linarith
    nlinarith [mul_nonneg (sub_nonneg.2 l) (sub_nonneg.2 u)]
  have L : loss a d (d + h / 2) 0.38 0.27 0.69 ≤ J - 0.526 + 1.02 * d := by
    refine loss_le det ?_
    rw [eJ]
    convert P using 1 <;> ring
  have T := r3_T2a ha ha'
  have key : ∀ ξ : ℝ, a * (ξ * h) ≤ ∑' i : ℕ, hc a (i + 2) * (h / 2) / (i + 2 + d + h / 2) →
      1 - a ^ 2 - Kpar a d 0.38 0.27 0.69 h ≤ a * (0.474 + 1.02 * d - ξ * h) := fun ξ k => by
    have e : 1 - a ^ 2 - Kpar a d 0.38 0.27 0.69 h = a * (1 - J + loss a d (d + h / 2) 0.38 0.27 0.69)
        - ∑' i : ℕ, hc a (i + 2) * (h / 2) / (i + 2 + d + h / 2) := by rw [Kpar, eJ]; ring
    rw [e]
    nlinarith [mul_le_mul_of_nonneg_left L a0.le]
  have es : ∑' i : ℕ, hc a (i + 2) * (h / 2) / (i + 2 + d + h / 2)
      = ∑' i : ℕ, hc a (i + 2) * (h / 2) / (i + 2 + (d + h / 2)) := tsum_congr fun i => by rw [add_assoc ((i:ℝ) + 2)]
  rcases le_or_gt 0 h with hh | hh
  · refine ⟨0.34, Or.inl rfl, key _ ?_⟩
    have t := T2_pos (j := a) (x := h / 2) (γ := d + h / 2) (g := 0.41) a0 a1 (by linarith) (by norm_num)
      (by linarith) (by linarith)
    rw [es]; refine le_trans ?_ t
    rw [le_div_iff₀ (by norm_num)]
    nlinarith [mul_le_mul_of_nonneg_right T.1 (show 0 ≤ h / 2 by linarith), mul_nonneg a0.le hh]
  · refine ⟨0.554, Or.inr rfl, key _ ?_⟩
    have t := T2_neg (j := a) (x := h / 2) (γ := d + h / 2) (g := 0.25) a0 a1 (by linarith) (by norm_num)
      (by norm_num) (by linarith)
    rw [es]; refine le_trans ?_ t
    have c : hc a 2 / 2 / (1 - 0.25 / 2) + (S2 a - hc a 2 / 2) / (1 - 0.25 / 3) ≤ a * 1.108 := by
      have R : (1 - a) * (1 + a / 3) * (a * (1 + a) / 2) / 2 = a * ((1 - a ^ 2) * (1 + a / 3) / 4) := by ring
      rw [hc_two, R]
      set r := (1 - a ^ 2) * (1 + a / 3) / 4 with hr
      have : r ≤ 0.23 := by
        rw [hr]; nlinarith [mul_nonneg (sub_nonneg.2 ha) (sub_nonneg.2 ha'), mul_nonneg a0.le (sub_nonneg.2 ha)]
      have S : S2 a ≤ a * 0.996 := by
        refine (S2_bounds a0 a1).2.trans ?_
        have : 1 + a - a ^ 2 - (1 - a) * (1 + a / 2) * a - a * 0.996 ≤ (1 + a) * (1 - a) ^ 2 / (1 - a / 3) := by
          rw [le_div_iff₀ (by linarith)]
          nlinarith [mul_nonneg (mul_nonneg (sub_nonneg.2 ha) (sub_nonneg.2 ha')) a0.le]
        linarith
      have r0 : 0.2 ≤ r := by
        rw [hr]; nlinarith [mul_nonneg (sub_nonneg.2 ha) (sub_nonneg.2 ha'), mul_nonneg a0.le (sub_nonneg.2 ha')]
      norm_num
      nlinarith [mul_le_mul_of_nonneg_left this a0.le]
    exact le_trans (le_of_eq (by ring)) (mul_le_mul_of_nonpos_right c (show h / 2 ≤ 0 by linarith))

lemma r3_chanB {b d h : ℝ} (hb : 0.35 ≤ b) (hb' : b ≤ 0.5) (d0 : 0 ≤ d) (d1 : d ≤ 0.1) (hbd : 0.45 - d ≤ b)
    (g0 : -0.25 - 0.27 * d ≤ h / 2) (g1 : h / 2 ≤ 0.36) :
    ∃ η : ℝ, ((0 ≤ h ∧ η = 0.30) ∨ (h < 0 ∧ η = 0.55)) ∧
      1 - b ^ 2 - Kpar b 0 0.36 0.25 0.70 h ≤ b * (0.465 + 0.70 * d - η * h) := by
  have b0 : 0 < b := by linarith
  have b1 : b < 1 := by linarith
  set J := 1 - (b + b ^ 2) / 2 with hJ
  have eJ : hc b 1 / b = J := hc_one b0.ne'
  have J0 : 0.625 ≤ J := by
    have h1 : b ^ 2 ≤ (0.5:ℝ) ^ 2 := pow_le_pow_left₀ b0.le hb' 2
    rw [hJ]; nlinarith
  have J1 : J ≤ 0.674 + 0.95 * d := by
    have h1 : (0.45 - d) ^ 2 ≤ b ^ 2 := pow_le_pow_left₀ (by linarith) hbd 2
    rw [hJ]; nlinarith [sq_nonneg d]
  have P := r3_lossB d0 d1 J0 J1 g0 g1
  have det : 0 < 0.36 * (1 - (0 + h / 2)) * (0.25 * (1 + (0 + h / 2))) - (0.70 * (0 + h / 2)) ^ 2 := by
    have l : -0.277 ≤ h / 2 := by linarith
    nlinarith [mul_nonneg (sub_nonneg.2 l) (sub_nonneg.2 g1)]
  have L : loss b 0 (0 + h / 2) 0.36 0.25 0.70 ≤ J - 0.535 + 0.7 * d := by
    refine loss_le det ?_
    rw [eJ]
    convert P using 1 <;> ring
  have T := r3_T2b hb hb'
  have key : ∀ η : ℝ, b * (η * h) ≤ ∑' i : ℕ, hc b (i + 2) * (h / 2) / (i + 2 + 0 + h / 2) →
      1 - b ^ 2 - Kpar b 0 0.36 0.25 0.70 h ≤ b * (0.465 + 0.70 * d - η * h) := fun η k => by
    have e : 1 - b ^ 2 - Kpar b 0 0.36 0.25 0.70 h = b * (1 - J + loss b 0 (0 + h / 2) 0.36 0.25 0.70)
        - ∑' i : ℕ, hc b (i + 2) * (h / 2) / (i + 2 + 0 + h / 2) := by rw [Kpar, eJ]; ring
    rw [e]
    nlinarith [mul_le_mul_of_nonneg_left L b0.le]
  have es : ∑' i : ℕ, hc b (i + 2) * (h / 2) / (i + 2 + 0 + h / 2)
      = ∑' i : ℕ, hc b (i + 2) * (h / 2) / (i + 2 + h / 2) := tsum_congr fun i => by rw [add_zero]
  rcases le_or_gt 0 h with hh | hh
  · refine ⟨0.30, Or.inl ⟨hh, rfl⟩, key _ ?_⟩
    have t := T2_pos (j := b) (x := h / 2) (γ := h / 2) (g := 0.36) b0 b1 (by linarith) (by norm_num) g1 (by linarith)
    rw [es]; refine le_trans ?_ t
    rw [le_div_iff₀ (by norm_num)]
    nlinarith [mul_le_mul_of_nonneg_right T.1 (show 0 ≤ h / 2 by linarith), mul_nonneg b0.le hh]
  · refine ⟨0.55, Or.inr ⟨hh, rfl⟩, key _ ?_⟩
    have t := T2_neg (j := b) (x := h / 2) (γ := h / 2) (g := 0.277) b0 b1 (by linarith) (by norm_num)
      (by norm_num) (by linarith)
    rw [es]; refine le_trans ?_ t
    have c : hc b 2 / 2 / (1 - 0.277 / 2) + (S2 b - hc b 2 / 2) / (1 - 0.277 / 3) ≤ b * 1.10 := by
      have R : (1 - b) * (1 + b / 3) * (b * (1 + b) / 2) / 2 = b * ((1 - b ^ 2) * (1 + b / 3) / 4) := by ring
      rw [hc_two, R]
      set r := (1 - b ^ 2) * (1 + b / 3) / 4 with hr
      have : r ≤ 0.246 := by
        rw [hr]; nlinarith [mul_nonneg (sub_nonneg.2 hb) (sub_nonneg.2 hb'), mul_nonneg b0.le (sub_nonneg.2 hb)]
      norm_num
      nlinarith [mul_le_mul_of_nonneg_left this b0.le, T.2]
    exact le_trans (le_of_eq (by ring)) (mul_le_mul_of_nonpos_right c (show h / 2 ≤ 0 by linarith))

/-! ### the scalar comparison -/
lemma r3_B {a b d l η s B : ℝ} (ha : 0.45 ≤ a) (ha' : a ≤ (1 + d) / 2) (d0 : 0 ≤ d) (d1 : d ≤ 0.1) (e : b = a - d)
    (hη : (η = 0.30 ∧ B = 0.59 + 0.77 * d) ∨ (η = 0.55 ∧ B = 0.505 + 0.73 * d))
    (hl : l = 0.465 + 0.70 * d + η * (0.50 + 0.53 * d - s)) (ll : 0.249 + 0.70 * d ≤ l) (s0 : 0 ≤ s) :
    0 ≤ 1 - b ^ 2 - b * l ∧ B + 0.625 * η * s ≤ (1 - 0.20 * d) * ((1 - b ^ 2 - b * l) / (1 - a ^ 2)) := by
  set A := (1 + d) / 2 with hA
  set Bs := (1 - d) / 2 with hBs
  have cA : 0 < 1 - A ^ 2 := by rw [hA]; nlinarith
  have ca : 0 < 1 - a ^ 2 := by nlinarith
  have q : (1 - (A - d) ^ 2 - Bs * l) * (1 - a ^ 2) ≤ (1 - b ^ 2 - b * l) * (1 - A ^ 2) := by
    have f : (1 - b ^ 2 - b * l) * (1 - A ^ 2) - (1 - (A - d) ^ 2 - Bs * l) * (1 - a ^ 2)
        = (a - A) * ((d - Bs * l) * (a + A) + (1 - A ^ 2) * (2 * d - l)) := by rw [e, hA, hBs]; ring
    have n1 : d - Bs * l ≤ 0 := by
      have : 0.45 * (0.249 + 0.70 * d) ≤ Bs * l := mul_le_mul (by rw [hBs]; linarith) ll (by linarith) (by rw [hBs]; linarith)
      linarith
    have n2 : 2 * d - l ≤ 0 := by linarith
    have : (d - Bs * l) * (a + A) + (1 - A ^ 2) * (2 * d - l) ≤ 0 :=
      add_nonpos (mul_nonpos_of_nonpos_of_nonneg n1 (by rw [hA]; linarith)) (mul_nonpos_of_nonneg_of_nonpos cA.le n2)
    have := mul_nonneg_of_nonpos_of_nonpos (show a - A ≤ 0 by linarith) this
    linarith
  have eA : A - d = Bs := by rw [hA, hBs]; ring
  rw [eA] at q
  have B0 : 0 ≤ B + 0.625 * η * s := by
    rcases hη with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> nlinarith
  have main : (1 - A ^ 2) * (B + 0.625 * η * s) ≤ (1 - 0.20 * d) * (1 - Bs ^ 2 - Bs * l) := by
    have co : 0 ≤ (1 - 0.2 * d) * Bs - 0.625 * (1 - A ^ 2) := by
      rw [hA, hBs]; nlinarith [mul_nonneg d0 (sub_nonneg.2 d1)]
    have d2 : 0 ≤ d * d := mul_nonneg d0 d0
    have d3 : 0 ≤ d * d * d := mul_nonneg d2 d0
    have c0 : 0 ≤ (1 - 0.2 * d) * (1 - Bs ^ 2 - Bs * (0.465 + 0.70 * d + η * (0.50 + 0.53 * d))) - (1 - A ^ 2) * B := by
      rcases hη with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rw [hA, hBs] <;> nlinarith
    have η0 : 0 ≤ η := by rcases hη with ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> norm_num
    have := mul_nonneg (mul_nonneg η0 s0) co
    rw [hl]; nlinarith
  have d2' : 0 < 1 - 0.20 * d := by linarith
  have Z0 : 0 ≤ 1 - Bs ^ 2 - Bs * l := by
    have := le_trans (mul_nonneg cA.le B0) main
    exact nonneg_of_mul_nonneg_right this d2'
  have N0 : 0 ≤ 1 - b ^ 2 - b * l := by
    have := le_trans (mul_nonneg Z0 ca.le) q
    exact nonneg_of_mul_nonneg_left this cA
  refine ⟨N0, ?_⟩
  have z : (1 - Bs ^ 2 - Bs * l) / (1 - A ^ 2) ≤ (1 - b ^ 2 - b * l) / (1 - a ^ 2) := by
    rw [div_le_div_iff₀ cA ca]; exact q
  refine le_trans ?_ (mul_le_mul_of_nonneg_left z d2'.le)
  rw [mul_div_assoc', le_div_iff₀ cA, mul_comm]; exact main

lemma r3_am {d S : ℝ} (d0 : 0 < d) (d1 : d ≤ 0.1) (S0 : 0 < S) :
    0.40 ≤ 0.70 * ((2 * S) ^ (20 * d / 9) / (1 + 20 * d / 9)) + 0.30 * d ^ 2 / S := by
  set l := 20 * d / 9 with hl
  set p := 1 + l with hp
  have l0 : 0 < l := by rw [hl]; linarith
  have p0 : 0 < p := by rw [hp]; linarith
  set m := l / p with hm
  have m0 : 0 < m := div_pos l0 p0
  have m1 : m ≤ 2/11 := by
    rw [hm, div_le_iff₀ p0, hp, hl]; linarith
  have P1 : 0 < 0.70 * (2 * S) ^ l := mul_pos (by norm_num) (rpow_pos_of_pos (by linarith) _)
  have P2 : 0 < 0.135 * d * p / S := div_pos (mul_pos (mul_pos (by norm_num) d0) p0) S0
  have am := geom_mean_le_arith_mean2_weighted (w₁ := 1 / p) (w₂ := m) (p₁ := 0.70 * (2 * S) ^ l)
    (p₂ := 0.135 * d * p / S) (by positivity) m0.le P1.le P2.le (by rw [hm, hp]; field_simp)
  have rhs : 1 / p * (0.70 * (2 * S) ^ l) + m * (0.135 * d * p / S) = 0.70 * ((2 * S) ^ l / p) + 0.30 * d ^ 2 / S := by
    have e : m * (0.135 * d * p / S) = 0.30 * d ^ 2 / S := by
      rw [hm, hl]; field_simp; ring
    rw [e]; ring
  rw [rhs] at am
  refine le_trans ?_ am
  have S2' : (0:ℝ) < 2 * S := by linarith
  set c : ℝ := 243/1400 with hc
  have key : 0.135 * d * p / S = 0.70 * (c * m / (1 - m) ^ 2) / (2 * S) := by
    have e1 : 1 - m = 1 / p := by rw [hm, hp]; field_simp; ring
    have e2 : d = 9 * l / 20 := by rw [hl]; ring
    rw [e1, hm, hc, e2]; field_simp; ring
  have e1m : 0 < 1 - m := by linarith
  have X0 : 0 < c * m / (1 - m) ^ 2 := div_pos (mul_pos (by rw [hc]; norm_num) m0) (pow_pos e1m 2)
  have lhs : (0.70 * (2 * S) ^ l) ^ (1 / p) * (0.135 * d * p / S) ^ m = 0.70 * (c * m / (1 - m) ^ 2) ^ m := by
    rw [key, div_rpow (mul_pos (by norm_num) X0).le S2'.le, mul_rpow (by norm_num) (rpow_nonneg S2'.le _),
      mul_rpow (by norm_num) X0.le, ← rpow_mul S2'.le, mul_one_div, ← hm]
    have h70 : (0.70:ℝ) ^ (1 / p) * 0.70 ^ m = 0.70 := by
      rw [← rpow_add (by norm_num), show 1 / p + m = 1 by rw [hm, hp]; field_simp, rpow_one]
    have := (rpow_pos_of_pos S2' m).ne'
    calc _ = (0.70:ℝ) ^ (1 / p) * 0.70 ^ m * (c * m / (1 - m) ^ 2) ^ m := by
            rw [mul_div_assoc', div_eq_iff this]; ring
      _ = _ := by rw [h70]
  rw [lhs]
  have low : (4/7 : ℝ) ≤ (c * m / (1 - m) ^ 2) ^ m := by
    rw [← log_le_log_iff (by norm_num) (rpow_pos_of_pos X0 _), log_rpow X0]
    have l47 : log (4/7) ≤ -0.559 := by
      rw [log_le_iff_le_exp (by norm_num), show (-0.559:ℝ) = -(0.559) by norm_num, exp_neg,
        le_inv_comm₀ (by norm_num) (exp_pos _)]
      refine (exp_bound' (x := 0.559) (by norm_num) (by norm_num) (n := 6) (by norm_num)).trans ?_
      norm_num [Finset.sum_range_succ, Nat.factorial]
    set a0 : ℝ := 2/11 with ha0
    have c0 : 0 < c := by rw [hc]; norm_num
    have a00 : 0 < a0 := by rw [ha0]; norm_num
    have lc : -3.47 ≤ log (c * a0) := by
      have h32 : (0:ℝ) < 32 * (c * a0) := by positivity
      have h := one_sub_inv_le_log_of_pos h32
      rw [log_mul (by norm_num) (mul_pos c0 a00).ne', show (32:ℝ) = 2 ^ 5 by norm_num, log_pow] at h
      have : (0.0097:ℝ) ≤ 1 - (2 ^ 5 * (c * a0))⁻¹ := by rw [hc, ha0]; norm_num
      have := log_two_lt_d9
      push_cast at h; linarith
    have lm : log a0 + 1 - a0 / m ≤ log m := by
      have h := one_sub_inv_le_log_of_pos (div_pos m0 a00)
      rw [log_div m0.ne' a00.ne', inv_div] at h
      linarith
    have l1 : m + m ^ 2 / 2 ≤ -log (1 - m) := by
      have h := hasSum_pow_div_log_of_abs_lt_one (x := m) (by rw [abs_of_pos m0]; linarith)
      have := sum_le_hasSum (Finset.range 2) (fun i _ => by positivity) h
      norm_num [Finset.sum_range_succ] at this
      linarith
    have e : log (c * m / (1 - m) ^ 2) = log c + log m - 2 * log (1 - m) := by
      rw [log_div (mul_pos c0 m0).ne' (pow_pos e1m 2).ne', log_mul c0.ne' m0.ne', log_pow]; push_cast; ring
    rw [e]
    rw [log_mul c0.ne' a00.ne'] at lc
    have h1 : -2.47 + 2 * m + m ^ 2 - a0 / m ≤ log c + log m - 2 * log (1 - m) := by linarith
    refine l47.trans (le_trans ?_ (mul_le_mul_of_nonneg_left h1 m0.le))
    have e2 : m * (-2.47 + 2 * m + m ^ 2 - a0 / m) = m * (-2.47 + 2 * m + m ^ 2) - a0 := by field_simp
    rw [e2, ha0]
    have mm : m * m ≤ 2/11 * m := mul_le_mul_of_nonneg_right m1 m0.le
    nlinarith [mul_nonneg (sub_nonneg.2 m1) m0.le, mul_nonneg (sub_nonneg.2 m1) (sq_nonneg m),
      mul_nonneg (sub_nonneg.2 m1) (show (0:ℝ) ≤ 2.47 - 2 * (m + 2/11) - (m ^ 2 + m * (2/11) + (2/11) ^ 2) by nlinarith)]
  linarith

/-- (5), the test at `w = 1/p` -/
lemma r3_five {d S ξ : ℝ} (d0 : 0 < d) (d1 : d ≤ 0.1) (S0 : 0 < S) (S1 : S < 0.49) (hx : ξ = 0.34 ∨ ξ = 0.554) :
    (1 + 20 * d / 9) * (0.31 * d + (0.667 + 1.22 * d) * (0.474 + 1.02 * d)
        - (0.667 + 1.22 * d) * ξ * (0.50 - 1.53 * d)) + (0.667 + 1.22 * d) * ξ
      < 0.505 + 0.73 * d + 0.91 * d * log (0.775 / S) + (0.343 + (1 + 20 * d / 9) * ((0.667 + 1.22 * d) * ξ)) * S
        + 0.30 * d ^ 2 / S := by
  set p := 1 + 20 * d / 9 with hp
  set A := 0.667 + 1.22 * d with hA
  have p1 : 1 ≤ p := by rw [hp]; linarith
  have p2 : p ≤ 1.2223 := by rw [hp]; linarith
  have A0 : 0.667 ≤ A := by rw [hA]; linarith
  have ξ0 : 0.34 ≤ ξ := by rcases hx with rfl | rfl <;> norm_num
  have ξ1 : ξ ≤ 0.554 := by rcases hx with rfl | rfl <;> norm_num
  have base : ∀ T : ℝ, 0 < T → T ≤ 0.4 → p * (0.31 * d + A * (0.474 + 1.02 * d) - A * ξ * (0.50 - 1.53 * d)) + A * ξ
      < 0.505 + 0.73 * d + 0.91 * d * log (0.775 / T) + (0.343 + p * (A * ξ)) * T + 0.30 * d ^ 2 / T := by
    intro T T0 T1
    have coef : 0 ≤ 1 - p * (0.50 - 1.53 * d + T) := by
      have : p * (0.50 - 1.53 * d + T) ≤ p * (0.9 - 1.53 * d) := mul_le_mul_of_nonneg_left (by linarith) (by linarith)
      have : p * (0.9 - 1.53 * d) ≤ 1 := by rw [hp]; nlinarith [mul_nonneg d0.le (sub_nonneg.2 d1)]
      linarith
    have mono : A * ξ * (1 - p * (0.50 - 1.53 * d + T)) ≤ A * 0.554 * (1 - p * (0.50 - 1.53 * d + T)) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ξ1 (by linarith)) coef
    have c71 : 0.71 * T ≤ (0.343 + p * (A * 0.554)) * T := by
      refine mul_le_mul_of_nonneg_right ?_ T0.le
      have : 0.667 * 0.554 ≤ p * (A * 0.554) := by
        have := mul_le_mul p1 (mul_le_mul_of_nonneg_right A0 (show (0:ℝ) ≤ 0.554 by norm_num)) (by norm_num) (by linarith)
        linarith
      linarith
    have lg : 0.91 * d * (1 + 1.53) ≤ 0.91 * d * log (0.775 / T) + 0.55 * T := by
      have h := log_le_sub_one_of_pos (show 0 < 0.55 * T / (0.91 * d) by positivity)
      have h153 : (1.53:ℝ) ≤ log (0.775 * 0.55 / (0.91 * d)) := by
        have m : log (0.775 * 0.55 / 0.091) ≤ log (0.775 * 0.55 / (0.91 * d)) := by
          refine log_le_log (by norm_num) (div_le_div_of_nonneg_left (by norm_num) (by positivity) (by linarith))
        refine le_trans ?_ m
        rw [le_log_iff_exp_le (by norm_num), show (1.53:ℝ) = 1 + 0.53 by norm_num, exp_add]
        have b : exp 0.53 ≤ 1.7 := by
          refine (exp_bound' (x := 0.53) (by norm_num) (by norm_num) (n := 4) (by norm_num)).trans ?_
          norm_num [Finset.sum_range_succ, Nat.factorial]
        exact (mul_le_mul exp_one_lt_d9.le b (exp_pos _).le (by norm_num)).trans (by norm_num)
      have e : log (0.55 * T / (0.91 * d)) = log (0.775 * 0.55 / (0.91 * d)) - log (0.775 / T) := by
        rw [← log_div (by positivity) (by positivity)]; congr 1; field_simp
      rw [e] at h
      have k := mul_le_mul_of_nonneg_left (show 1 + 1.53 - 0.55 * T / (0.91 * d) ≤ log (0.775 / T) by linarith)
        (show 0 ≤ 0.91 * d by positivity)
      have c : 0.91 * d * (0.55 * T / (0.91 * d)) = 0.55 * T := mul_div_cancel₀ _ (by positivity)
      rw [mul_sub, c] at k
      linarith
    have sq : 0.438 * d ≤ 0.16 * T + 0.30 * d ^ 2 / T := by
      rw [← sub_nonneg]
      have e : 0.16 * T + 0.30 * d ^ 2 / T - 0.438 * d = (0.16 * T ^ 2 - 0.438 * d * T + 0.30 * d ^ 2) / T := by
        field_simp; ring
      rw [e]; refine div_nonneg ?_ T0.le
      nlinarith [sq_nonneg (0.4 * T - 0.5475 * d), sq_nonneg d]
    have poly : p * (0.31 * d + A * (0.474 + 1.02 * d)) + A * 0.554 * (1 - p * (0.50 - 1.53 * d)) < 0.505 + 3.47 * d := by
      rw [hp, hA]
      nlinarith [mul_nonneg d0.le (sub_nonneg.2 d1), mul_nonneg (mul_nonneg d0.le d0.le) (sub_nonneg.2 d1)]
    nlinarith
  rcases le_total S 0.4 with h | h
  · exact base S S0 h
  refine (base 0.4 (by norm_num) le_rfl).trans_le ?_
  have lg : -(0.91 * d * (S - 0.4) / 0.4) ≤ 0.91 * d * log (0.775 / S) - 0.91 * d * log (0.775 / 0.4) := by
    have h1 := log_le_sub_one_of_pos (show 0 < S / 0.4 by positivity)
    have e : log (0.775 / S) - log (0.775 / 0.4) = -log (S / 0.4) := by
      rw [log_div (by norm_num) S0.ne', log_div (by norm_num) (by norm_num), log_div S0.ne' (by norm_num)]; ring
    rw [← mul_sub, e]
    have := mul_le_mul_of_nonneg_left h1 (show 0 ≤ 0.91 * d by positivity)
    have e2 : 0.91 * d * (S / 0.4 - 1) = 0.91 * d * (S - 0.4) / 0.4 := by ring
    linarith
  have inv : -(0.01875 * (S - 0.4)) ≤ 0.30 * d ^ 2 / S - 0.30 * d ^ 2 / 0.4 := by
    have e : 0.30 * d ^ 2 / S - 0.30 * d ^ 2 / 0.4 = -(0.30 * d ^ 2 / (0.4 * S) * (S - 0.4)) := by
      field_simp; ring
    rw [e, neg_le_neg_iff]
    refine mul_le_mul_of_nonneg_right ?_ (by linarith)
    rw [div_le_iff₀ (by positivity)]
    have : d ^ 2 ≤ 0.1 ^ 2 := pow_le_pow_left₀ d0.le d1 2
    nlinarith
  have pD : 0.22 ≤ p * (A * ξ) := by
    have := mul_le_mul p1 (mul_le_mul A0 ξ0 (by norm_num) (by linarith)) (by norm_num) (by linarith)
    linarith
  have c : 0.3 * (S - 0.4) ≤ (0.343 + p * (A * ξ)) * (S - 0.4) := mul_le_mul_of_nonneg_right (by linarith) (by linarith)
  have dd : 0.91 * d * (S - 0.4) / 0.4 ≤ 0.2275 * (S - 0.4) := by
    have := mul_le_mul_of_nonneg_right d1 (sub_nonneg.2 h)
    rw [div_le_iff₀ (by norm_num)]; nlinarith
  linarith

/-- the two tests in `w` -/
lemma r3_two {H T w p R c : ℝ} (p1 : 1 ≤ p) (H0 : 0 < H) (T0 : 0 ≤ T) (w0 : 0 ≤ w) (w1 : w ≤ 1) (c0 : 0 ≤ c)
    (z : 0 < c * T + R) (o : 0 < H / p + R) : 0 < H * w + c * (T * (1 - w) ^ p) + R := by
  have p0 : 0 < p := by linarith
  have b : 1 - p * w ≤ (1 - w) ^ p := by
    have := one_add_mul_self_le_rpow_one_add (s := -w) (by linarith) p1
    rw [← sub_eq_add_neg] at this; linarith
  have n : 0 ≤ (1 - w) ^ p := rpow_nonneg (by linarith) _
  rcases le_total (p * w) 1 with h | h
  · have k := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left b T0) c0
    have e : H * w = p * w * (H / p) := by field_simp
    have : 0 < (1 - p * w) * (c * T + R) + p * w * (H / p + R) := by
      rcases h.lt_or_eq with h' | h'
      · exact add_pos_of_pos_of_nonneg (mul_pos (by linarith) z) (mul_nonneg (by positivity) o.le)
      · rw [h']; simpa using o
    nlinarith
  · have : H / p ≤ H * w := by
      rw [div_le_iff₀ p0]; nlinarith [mul_le_mul_of_nonneg_left h H0.le]
    have := mul_nonneg c0 (mul_nonneg T0 n)
    linarith

/-! ### one point of one profile -/
lemma r3_T0 {b d n x L Q : ℝ} (d0 : 0 < d) (d1 : d ≤ 0.1) (n0 : 0.45 ≤ n) (m0 : 0 < 1 - b) (hx : x = 1 + n)
    (LQ0 : 0 < L * Q) :
    n / (1 - b) * (L * Q) ^ (d / n) ≤ n / ((1 - b) * Gamma (2 - d)) * (1 + d) * x ^ (-(d / n)) * (L * Q) ^ (d / n) := by
  have n00 : 0 < n := by linarith
  have G0 : 0 < Gamma (2 - d) := Gamma_pos_of_pos (by linarith)
  have G1 : Gamma (2 - d) ≤ 1 := Gamma_le_one (by linarith) (by linarith)
  have x0 : 0 < x := by linarith
  have bern : x ^ (d / n) ≤ 1 + d := by
    have h := rpow_one_add_le_one_add_mul_self (s := n) (by linarith) (p := d / n) (div_nonneg d0.le n00.le)
      ((div_le_one n00).2 (by linarith))
    rwa [div_mul_cancel₀ _ n00.ne', ← hx] at h
  have k : 1 ≤ (1 + d) * x ^ (-(d / n)) := by
    rw [rpow_neg x0.le, ← div_eq_mul_inv, one_le_div (rpow_pos_of_pos x0 _)]; exact bern
  have k2 : n / (1 - b) ≤ n / ((1 - b) * Gamma (2 - d)) :=
    div_le_div_of_nonneg_left n00.le (mul_pos m0 G0) (mul_le_of_le_one_right m0.le G1)
  have k3 := mul_le_mul k2 k zero_le_one (div_nonneg n00.le (mul_pos m0 G0).le)
  rw [mul_one, ← mul_assoc] at k3
  exact mul_le_mul_of_nonneg_right k3 (rpow_nonneg LQ0.le _)

lemma r3_wlow {b d n L Q P w T0 c : ℝ} (hb : 0 < b) (d0 : 0 < d) (n00 : 0 < n) (m0 : 0 < 1 - b) (mn : 1 - b = n + d)
    (L0 : 0 < L) (Q0 : 0 < Q) (P0 : 0 < P) (w0 : 0 < w) (Pw : P * (2 * P) ^ (b / (1 - b)) ≤ w)
    (T0low : n / (1 - b) * (L * Q) ^ (d / n) ≤ T0) (ch1 : T0 ≤ P / Q) (c0 : 0 < c)
    (hc : (1 - b) * log c ≤ b * log 2 + d / n * (log L - 1)) : c * Q ^ (1 / n) ≤ w := by
  have LQ0 : 0 < L * Q := mul_pos L0 Q0
  have nm0 : 0 < n / (1 - b) := div_pos n00 m0
  have r0 : 0 < (L * Q) ^ (d / n) := rpow_pos_of_pos LQ0 _
  have Pl : log (n / (1 - b)) + d / n * log (L * Q) + log Q ≤ log P := by
    have h := T0low.trans ch1
    rw [le_div_iff₀ Q0] at h
    have := log_le_log (mul_pos (mul_pos nm0 r0) Q0) h
    rwa [log_mul (mul_pos nm0 r0).ne' Q0.ne', log_mul nm0.ne' r0.ne', log_rpow LQ0] at this
  have nm : -(d / n) ≤ log (n / (1 - b)) := by
    have h := one_sub_inv_le_log_of_pos nm0
    have e : 1 - (n / (1 - b))⁻¹ = -(d / n) := by
      rw [inv_div, mn]; field_simp; ring
    rwa [e] at h
  have Pw' : log P + b / (1 - b) * log (2 * P) ≤ log w := by
    have r1 : 0 < (2 * P) ^ (b / (1 - b)) := rpow_pos_of_pos (by linarith) _
    have := log_le_log (mul_pos P0 r1) Pw
    rwa [log_mul P0.ne' r1.ne', log_rpow (by linarith)] at this
  have e : log P + b / (1 - b) * log (2 * P) = (log P + b * log 2) / (1 - b) := by
    have m' : 1 - b ≠ 0 := m0.ne'
    rw [log_mul two_ne_zero P0.ne']; field_simp; ring
  rw [e, div_le_iff₀ m0] at Pw'
  rw [log_mul L0.ne' Q0.ne'] at Pl
  have e2 : (1 - b) * (1 / n * log Q) = d / n * log Q + log Q := by
    rw [mn]; field_simp; ring
  have key : (1 - b) * (log c + 1 / n * log Q) ≤ (1 - b) * log w := by
    rw [mul_add, e2]; linarith only [Pw', Pl, nm, hc]
  have := le_of_mul_le_mul_left key m0
  have p : 0 < Q ^ (1 / n) := rpow_pos_of_pos Q0 _
  rw [← log_le_log_iff (mul_pos c0 p) w0, log_mul c0.ne' p.ne', log_rpow Q0]
  exact this

lemma r3_X {a b d n L Q S w r : ℝ} (b35 : 0.35 ≤ b) (b5 : b ≤ 0.5) (ha1 : 0.45 ≤ a) (ha2 : a ≤ 0.55)
    (hn : n = 1 - a) (d0 : 0 < d) (d1 : d ≤ 0.1) (Q0 : 0 < Q) (Q1 : Q ≤ 1) (S0 : 0 < S) (S903 : S ≤ 0.903 * Q)
    (S875 : 0.5 ≤ a → S ≤ 0.875 * 0.97 * Q) (L186 : 1.86 ≤ L) (r0 : 0.97 ≤ r)
    (wlow : ∀ c : ℝ, 0 < c → (1 - b) * log c ≤ b * log 2 + d / n * (log L - 1) → c * Q ^ (1 / n) ≤ w) :
    S / r - w ≤ (if a ≤ 0.5 then 0.17 else 0.21) := by
  have n0 : 0.45 ≤ n := by linarith
  have n00 : 0 < n := by linarith
  have m0 : 0 < 1 - b := by linarith
  have dn0 : 0 ≤ d / n := div_nonneg d0.le n00.le
  have l186 : 0.62 ≤ log L := r3_log186.trans (log_le_log (by norm_num) L186)
  have Sr : S / r ≤ S / 0.97 := div_le_div_of_nonneg_left S0.le (by norm_num) r0
  have l2 := log_two_gt_d9
  have hcst : ∀ c q k : ℝ, 0 < c → log c ≤ q → 0 ≤ q → d / n ≤ k → 0.65 * q ≤ 0.35 * 0.6931471803 - k * 0.38 →
      c * Q ^ (1 / n) ≤ w := by
    intro c q k c0 lc q0 dk hh
    refine wlow c c0 ?_
    have h1 : (1 - b) * log c ≤ 0.65 * q :=
      (mul_le_mul_of_nonneg_left lc m0.le).trans (mul_le_mul_of_nonneg_right (by linarith only [b35]) q0)
    have h2' : 0.35 * 0.6931471803 ≤ b * log 2 := mul_le_mul b35 l2.le (by norm_num) (by linarith only [b35])
    have h3' : -(k * 0.38) ≤ d / n * (log L - 1) := by
      have := mul_le_mul_of_nonneg_left (show -0.38 ≤ log L - 1 by linarith only [l186]) dn0
      have := mul_le_mul_of_nonneg_right dk (show (0:ℝ) ≤ 0.38 by norm_num)
      linarith
    linarith only [h1, h2', h3', hh]
  split_ifs with ha
  · have n5 : 0.5 ≤ n := by linarith
    have k : d / n ≤ 0.2 := by rw [div_le_iff₀ n00]; linarith only [d1, n5]
    have l129 : log 1.29 ≤ 0.2547 :=
      r3_logle (by norm_num) (by norm_num) (by norm_num [Finset.sum_range_succ, Nat.factorial])
    have h := hcst 1.29 0.2547 0.2 (by norm_num) l129 (by norm_num) k (by norm_num)
    have e : Q ^ (2:ℝ) ≤ Q ^ (1 / n) :=
      rpow_le_rpow_of_exponent_ge Q0 Q1 (by rw [div_le_iff₀ n00]; linarith only [n5])
    rw [rpow_two] at e
    have : S / 0.97 ≤ 0.931 * Q := by rw [div_le_iff₀ (by norm_num)]; linarith only [S903, Q0]
    nlinarith only [Sr, this, e, h, sq_nonneg (Q - 0.361)]
  · have ha5 : 0.5 ≤ a := (not_le.1 ha).le
    have k : d / n ≤ 0.2223 := by rw [div_le_iff₀ n00]; linarith only [d1, n0]
    have l127 : log 1.27 ≤ 0.2391 :=
      r3_logle (by norm_num) (by norm_num) (by norm_num [Finset.sum_range_succ, Nat.factorial])
    have h := hcst 1.27 0.2391 0.2223 (by norm_num) l127 (by norm_num) k (by norm_num)
    have e : Q ^ (20/9 : ℝ) ≤ Q ^ (1 / n) :=
      rpow_le_rpow_of_exponent_ge Q0 Q1 (by rw [div_le_iff₀ n00]; linarith only [n0])
    have tan : 0.13 * (1 + 20/9 * (Q / 0.4 - 1)) ≤ Q ^ (20/9 : ℝ) := by
      have q04 : 0 ≤ Q / 0.4 := div_nonneg Q0.le (by norm_num)
      have b1 := one_add_mul_self_le_rpow_one_add (s := Q / 0.4 - 1) (by linarith only [q04]) (p := 20/9) (by norm_num)
      rw [add_sub_cancel] at b1
      have v : (0.13:ℝ) ≤ 0.4 ^ (20/9 : ℝ) := by
        rw [← log_le_log_iff (by norm_num) (by positivity), log_rpow (by norm_num)]
        have e : log ((0.13:ℝ) ^ 9) ≤ log (0.4 ^ 20) := log_le_log (by norm_num) (by norm_num)
        rw [log_pow, log_pow] at e
        push_cast at e; linarith only [e]
      have eq : Q ^ (20/9 : ℝ) = 0.4 ^ (20/9 : ℝ) * (Q / 0.4) ^ (20/9 : ℝ) := by
        rw [← mul_rpow (by norm_num) q04, mul_div_cancel₀ _ (by norm_num : (0.4:ℝ) ≠ 0)]
      rw [eq]
      have v0 : (0:ℝ) ≤ 0.4 ^ (20/9 : ℝ) := le_trans (by norm_num) v
      rcases le_total 0 (1 + 20/9 * (Q / 0.4 - 1)) with hp | hn'
      · exact mul_le_mul v b1 hp v0
      · exact (mul_nonpos_of_nonneg_of_nonpos (by norm_num) hn').trans (mul_nonneg v0 (rpow_nonneg q04 _))
    have S8 : S / 0.97 ≤ 0.875 * Q := by rw [div_le_iff₀ (by norm_num)]; linarith only [S875 ha5]
    have k3 := (mul_le_mul_of_nonneg_left (tan.trans e) (by norm_num : (0:ℝ) ≤ 1.27)).trans h
    have k4 : 0.9172 * Q - 0.2019 ≤ w := le_trans (by ring_nf; norm_num; linarith only [Q0]) k3
    linarith only [Sr, S8, k4, Q0]

lemma r3_tilt {a b d n lam P Q u w L S T0 : ℝ} (hb : 0 < b) (hab : b < a) (h1 : 0.45 ≤ a) (ha1 : a ≤ 0.55)
    (ed : d = a - b) (hn : n = 1 - a) (hlam : lam = 20 * d / 9) (P0 : 0 < P) (Q0 : 0 < Q) (w0 : 0 < w)
    (wu : w ≤ u) (u1 : u < 1) (wP : w ≤ P * (u / Q) ^ (b / a)) (S0 : 0 < S) (L0 : 0 < L) (SLQ : 2 * S ≤ L * Q)
    (LQ : L * Q ≤ 1) (T0low : n / (1 - b) * (L * Q) ^ (d / n) ≤ T0) (T0pos : 0 < T0)
    (ch2 : T0 * (1 - w) ^ ((1 - b) / n) ≤ (1 - u) * (P / Q)) :
    (2 * S) ^ lam / (1 + lam) * (1 - w) ^ (1 + lam) ≤ (1 - u) * (P / Q) ∧
    w / Q ^ (d / a) + (1 - lam) * ((2 * S) ^ lam / (1 + lam) * (1 - w) ^ (1 + lam)) ≤ P / Q := by
  have d0 : 0 < d := by linarith
  have a0 : 0 < a := by linarith
  have n0 : 0.45 ≤ n := by linarith
  have n00 : 0 < n := by linarith
  have m0 : 0 < 1 - b := by linarith
  have mn : (1 - b) / n = 1 + d / n := by
    rw [eq_comm, ← sub_eq_zero]; field_simp; rw [hn, ed]; ring
  have dnl : d / n ≤ lam := by
    rw [hlam, div_le_iff₀ n00]; nlinarith only [mul_le_mul_of_nonneg_left n0 d0.le]
  have lam0 : 0 < lam := by rw [hlam]; linarith
  have p0 : 0 < 1 + lam := by linarith
  have LQ0 : 0 < L * Q := mul_pos L0 Q0
  set T := (2 * S) ^ lam / (1 + lam) with hT
  have T_0 : 0 ≤ T := div_nonneg (rpow_nonneg (by linarith) _) p0.le
  have w1 : 0 < 1 - w := by linarith
  set V := T * (1 - w) ^ (1 + lam) with hV
  have V0 : 0 ≤ V := mul_nonneg T_0 (rpow_nonneg w1.le _)
  have gtau : V ≤ (1 - u) * (P / Q) := by
    refine le_trans ?_ ch2
    have TT : T ≤ T0 := by
      refine le_trans ?_ T0low
      have k1 : 1 / (1 + lam) ≤ n / (1 - b) := by
        rw [div_le_div_iff₀ p0 m0, one_mul]
        have e : 1 - b = n + d := by rw [hn, ed]; ring
        have := (div_le_iff₀ n00).1 dnl
        linarith
      have k2 : (2 * S) ^ lam ≤ (L * Q) ^ (d / n) :=
        (rpow_le_rpow (by linarith) SLQ lam0.le).trans (rpow_le_rpow_of_exponent_ge LQ0 LQ dnl)
      have := mul_le_mul k1 k2 (rpow_nonneg (by linarith) _) (div_nonneg n00.le m0.le)
      rw [hT]; exact le_trans (le_of_eq (by ring)) this
    have pw : (1 - w) ^ (1 + lam) ≤ (1 - w) ^ ((1 - b) / n) :=
      rpow_le_rpow_of_exponent_ge w1 (by linarith) (by rw [mn]; linarith)
    exact mul_le_mul TT pw (rpow_nonneg w1.le _) T0pos.le
  refine ⟨gtau, ?_⟩
  clear_value V
  set y := Q ^ (d / a) with hy
  have y0 : 0 < y := by rw [hy]; exact rpow_pos_of_pos Q0 _
  have ba0 : 0 ≤ b / a := div_nonneg hb.le a0.le
  have ba1 : b / a ≤ 1 := (div_le_one a0).2 hab.le
  have bal : 1 - lam ≤ b / a := by
    have e : b = a - d := by rw [ed]; ring
    rw [le_div_iff₀ a0, hlam, e]; nlinarith only [mul_le_mul_of_nonneg_left h1 d0.le]
  have u0 : 0 < u := lt_of_lt_of_le w0 wu
  have bern : u ^ (b / a) ≤ 1 - b / a * (1 - u) := by
    have h := rpow_one_add_le_one_add_mul_self (s := -(1 - u)) (by linarith) ba0 ba1
    rw [show 1 + -(1 - u) = u by ring] at h
    linarith
  have Qb : Q ^ (b / a) = Q / y := by
    have e : b / a = 1 - d / a := by
      have := a0.ne'
      rw [ed]; field_simp; ring
    rw [e, rpow_sub Q0, rpow_one]
  have h := wP
  rw [div_rpow u0.le Q0.le, Qb, ← mul_div_assoc, le_div_iff₀ (div_pos Q0 y0)] at h
  have h' := h.trans (mul_le_mul_of_nonneg_left bern P0.le)
  have k : w / y ≤ P / Q * (1 - b / a * (1 - u)) := by
    rw [div_mul_eq_mul_div, le_div_iff₀ Q0]
    refine le_trans (le_of_eq ?_) h'
    ring
  have k2 : (1 - lam) * V ≤ b / a * ((1 - u) * (P / Q)) :=
    (mul_le_mul_of_nonneg_right bal V0).trans (mul_le_mul_of_nonneg_left gtau ba0)
  nlinarith only [k, k2]

lemma r3_ratio {a b d : ℝ} (h1 : 0.45 ≤ a) (h2 : a ≤ 0.55) (ed : d = a - b) (d0 : 0 < d) (d1 : d ≤ 0.1) :
    1 - 0.20 * d ≤ Gamma (2 - a) / Gamma (2 - b) := by
  have h := lG_diff_le (x := 2 - a) (d := d) (by linarith) d0.le 20
  rw [show 2 - a + d = 2 - b by rw [ed]; ring] at h
  have lg : log (2 - a + ((20:ℕ):ℝ) + d) ≤ 3.076 := by
    refine log_le_of (by push_cast; linarith) 3 0.076 (by norm_num) (by norm_num) rfl ?_
    have : 2 - a + ((20:ℕ):ℝ) + d ≤ 21.65 := by push_cast; linarith
    exact this.trans (by norm_num)
  have su : d * 2.876 ≤ ∑ i ∈ Finset.range 20, 2 * d / (2 * (2 - a + (i:ℝ)) + d) := by
    have e : d * ∑ i ∈ Finset.range 20, 1 / (1.6 + (i:ℝ))
        ≤ ∑ i ∈ Finset.range 20, 2 * d / (2 * (2 - a + (i:ℝ)) + d) := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun i _ => ?_
      have i0 := i.cast_nonneg (α := ℝ)
      have den : 0 < 2 * (2 - a + (i:ℝ)) + d := by linarith
      have le : 2 * (2 - a + (i:ℝ)) + d ≤ 2 * (1.6 + i) := by linarith
      rw [mul_one_div, div_le_div_iff₀ (by linarith) den]
      nlinarith only [mul_le_mul_of_nonneg_left le d0.le]
    refine le_trans (mul_le_mul_of_nonneg_left ?_ d0.le) e
    norm_num [Finset.sum_range_succ]
  have Gap : 0 < Gamma (2 - a) := Gamma_pos_of_pos (by linarith)
  have Gbp : 0 < Gamma (2 - b) := Gamma_pos_of_pos (by rw [ed] at d0 d1; linarith)
  have diff : -(0.20 * d) ≤ log (Gamma (2 - a)) - log (Gamma (2 - b)) := by
    have := mul_le_mul_of_nonneg_left lg d0.le
    change lG (2 - b) - lG (2 - a) ≤ _ at h
    change -(0.20 * d) ≤ lG (2 - a) - lG (2 - b)
    linarith only [h, this, su]
  have e : Gamma (2 - a) / Gamma (2 - b) = exp (log (Gamma (2 - a)) - log (Gamma (2 - b))) := by
    rw [exp_sub, exp_log Gap, exp_log Gbp]
  rw [e]; refine le_trans ?_ (add_one_le_exp _); linarith only [diff]

lemma r3_zero {d S ξ : ℝ} (d0 : 0 < d) (d1 : d ≤ 0.1) (S0 : 0 < S) (hx : ξ = 0.34 ∨ ξ = 0.554) :
    0 < 0.70 * ((2 * S) ^ (20 * d / 9) / (1 + 20 * d / 9)) + (0.30 * d ^ 2 / S + (0.667 + 1.22 * d) * ξ * S
      - (0.31 * d + (0.667 + 1.22 * d) * (0.474 + 1.02 * d) - (0.667 + 1.22 * d) * ξ * (0.50 - 1.53 * d))) := by
  have am := r3_am d0 d1 S0
  have Af0 : 0 < 0.667 + 1.22 * d := by linarith
  have ξ34 : 0.34 ≤ ξ := by rcases hx with h | h <;> rw [h] <;> norm_num
  have m : (0.667 + 1.22 * d) * 0.34 * (0.50 - 1.53 * d) ≤ (0.667 + 1.22 * d) * ξ * (0.50 - 1.53 * d) :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ξ34 Af0.le) (by linarith)
  have Y : 0.31 * d + (0.667 + 1.22 * d) * (0.474 + 1.02 * d) - (0.667 + 1.22 * d) * 0.34 * (0.50 - 1.53 * d) ≤ 0.394 := by
    nlinarith only [mul_nonneg d0.le (sub_nonneg.2 d1), d0, d1]
  have : 0 ≤ (0.667 + 1.22 * d) * ξ * S := mul_nonneg (mul_nonneg Af0.le (by linarith only [ξ34])) S0.le
  linarith only [am, m, Y, this]

lemma r3_one {d S ξ y : ℝ} (d0 : 0 < d) (d1 : d ≤ 0.1) (S0 : 0 < S) (S1 : S < 0.49) (hx : ξ = 0.34 ∨ ξ = 0.554)
    (y1 : 1 + d / 0.55 * log (0.775 / S) ≤ 1 / y) (y2 : 1 ≤ 1 / y) (l0 : 0 ≤ log (0.775 / S)) :
    let M0 := 0.505 + 0.73 * d + 0.343 * S
    let D := (0.667 + 1.22 * d) * ξ
    let R := 0.30 * d ^ 2 / S + D * S - (0.31 * d + (0.667 + 1.22 * d) * (0.474 + 1.02 * d) - D * (0.50 - 1.53 * d))
    0 < M0 / y - D ∧ 0 < (M0 / y - D) / (1 + 20 * d / 9) + R := by
  intro M0 D R
  have eM : M0 = 0.505 + 0.73 * d + 0.343 * S := rfl
  have eD : D = (0.667 + 1.22 * d) * ξ := rfl
  have eR : R = 0.30 * d ^ 2 / S + D * S - (0.31 * d + (0.667 + 1.22 * d) * (0.474 + 1.02 * d) - D * (0.50 - 1.53 * d)) := rfl
  have five := r3_five (ξ := ξ) d0 d1 S0 S1 hx
  have M05 : 0.505 ≤ M0 := by rw [eM]; linarith
  have M00 : 0 < M0 := by linarith
  have D45 : D ≤ 0.44 := by
    have a1 : 0.667 + 1.22 * d ≤ 0.789 := by linarith
    have a2 : ξ ≤ 0.554 := by rcases hx with h | h <;> rw [h] <;> norm_num
    have a3 : 0 ≤ ξ := by rcases hx with h | h <;> rw [h] <;> norm_num
    have := mul_le_mul a1 a2 a3 (by norm_num)
    rw [eD]; linarith only [this]
  have H0 : 0 < M0 / y - D := by
    have : M0 ≤ M0 / y := by rw [div_eq_mul_one_div]; exact le_mul_of_one_le_right M00.le y2
    linarith only [this, M05, D45]
  refine ⟨H0, ?_⟩
  have My : M0 + 0.91 * d * log (0.775 / S) ≤ M0 / y := by
    have k := mul_le_mul_of_nonneg_left y1 M00.le
    rw [← div_eq_mul_one_div] at k
    refine le_trans ?_ k
    have c : 0.91 * d ≤ M0 * (d / 0.55) := by
      have := mul_le_mul_of_nonneg_right M05 (div_nonneg d0.le (by norm_num : (0:ℝ) ≤ 0.55))
      refine le_trans ?_ this
      rw [mul_div_assoc', le_div_iff₀ (by norm_num)]; linarith
    have := mul_le_mul_of_nonneg_right c l0
    nlinarith only [this]
  set p := 1 + 20 * d / 9 with hp
  have p1 : 1 ≤ p := by rw [hp]; linarith
  have p0 : 0 < p := by linarith
  have q : 0.30 * d ^ 2 / S ≤ p * (0.30 * d ^ 2 / S) :=
    le_mul_of_one_le_left (div_nonneg (by positivity) S0.le) p1
  have eY : p * R = p * (0.30 * d ^ 2 / S) + p * D * S
      - p * (0.31 * d + (0.667 + 1.22 * d) * (0.474 + 1.02 * d) - D * (0.50 - 1.53 * d)) := by rw [eR]; ring
  rw [← eD] at five
  have : 0 < (M0 / y - D + p * R) / p := by
    refine div_pos ?_ p0
    rw [eY]
    linarith only [five, My, q, eM]
  rwa [add_div, mul_div_cancel_left₀ _ p0.ne'] at this

/-- the final combination, all quantities abstract -/
lemma r3_asm {tau g w y V lam η Bη S D Y M0 M1 K LA ri e c : ℝ} (tau0 : 0 < tau) (w0 : 0 ≤ w) (y0 : 0 < y) (V0 : 0 ≤ V)
    (η0 : 0 ≤ η) (M00 : 0 ≤ M0) (hM1 : M1 = Bη + 0.625 * η * S) (MM : M0 ≤ M1) (M70 : 0.70 ≤ M1 * (1 - lam) + 0.625 * η)
    (low : Bη + 0.625 * η * (S + g) ≤ K) (tlow : w / y + (1 - lam) * V ≤ tau) (gtau : V ≤ g * tau)
    (lossA : LA ≤ Y - c + D * w - D * S) (rinv : ri ≤ c)
    (two : 0 < (M0 / y - D) * w + 0.70 * V + (e + D * S - Y)) :
    0 < K * tau - LA - ri + e := by
  have l2 := mul_le_mul_of_nonneg_right low tau0.le
  have M10 : 0 ≤ M1 := le_trans M00 MM
  have t1 := mul_le_mul_of_nonneg_left tlow M10
  have t2 := mul_le_mul_of_nonneg_left gtau (mul_nonneg (by norm_num : (0:ℝ) ≤ 0.625) η0)
  have t3 := mul_le_mul_of_nonneg_right M70 V0
  have t4 : M0 * (w / y) ≤ M1 * (w / y) := mul_le_mul_of_nonneg_right MM (div_nonneg w0 y0.le)
  have e1 : (Bη + 0.625 * η * (S + g)) * tau = M1 * tau + 0.625 * η * (g * tau) := by rw [hM1]; ring
  have e2 : (M0 / y - D) * w = M0 * (w / y) - D * w := by ring
  nlinarith only [two, l2, t1, t2, t3, t4, e1, e2, lossA, rinv]

lemma r3_lossbd {a d w S ξ h Ka : ℝ} (a0 : 0 < a) (had : a ≤ (1 + d) / 2) (d0 : 0 < d) (d1 : d ≤ 0.1)
    (cap : 0 < 1 - a ^ 2) (hx : ξ = 0.34 ∨ ξ = 0.554) (CA : 1 - a ^ 2 - Ka ≤ a * (0.474 + 1.02 * d - ξ * h))
    (h72 : h ≤ 0.72) (hl : 0.50 - 1.53 * d + S - w ≤ h) :
    (1 - a ^ 2 - Ka) / (1 - a ^ 2) ≤ (0.31 * 0 + (0.667 + 1.22 * d) * (0.474 + 1.02 * d)
      - (0.667 + 1.22 * d) * ξ * (0.50 - 1.53 * d)) + (0.667 + 1.22 * d) * ξ * w - (0.667 + 1.22 * d) * ξ * S := by
  have ξ0 : 0 < ξ := by rcases hx with h | h <;> rw [h] <;> norm_num
  have Af0 : 0 < 0.667 + 1.22 * d := by linarith
  have aA : a ≤ (0.667 + 1.22 * d) * (1 - a ^ 2) := by
    have h1' : (1 + d) / 2 ≤ (0.667 + 1.22 * d) * (1 - ((1 + d) / 2) ^ 2) := by
      have dd0 : 0 ≤ d * d := mul_nonneg d0.le d0.le
      nlinarith only [mul_nonneg d0.le (sub_nonneg.2 d1), mul_nonneg dd0 (sub_nonneg.2 d1), d0, d1]
    refine had.trans (h1'.trans (mul_le_mul_of_nonneg_left ?_ Af0.le))
    have := pow_le_pow_left₀ a0.le had 2
    linarith only [this]
  set B1 := 0.474 + 1.02 * d - ξ * (0.50 - 1.53 * d + S - w) with hB1
  have mono : 0.474 + 1.02 * d - ξ * h ≤ B1 := by
    rw [hB1]; linarith only [mul_le_mul_of_nonneg_left hl ξ0.le]
  have B10 : 0 ≤ B1 := by
    have : ξ * h ≤ 0.554 * 0.72 := by
      rcases hx with e | e <;> rw [e] <;> linarith only [h72]
    linarith only [this, mono, d0]
  have e : (0.31 * 0 + (0.667 + 1.22 * d) * (0.474 + 1.02 * d) - (0.667 + 1.22 * d) * ξ * (0.50 - 1.53 * d))
      + (0.667 + 1.22 * d) * ξ * w - (0.667 + 1.22 * d) * ξ * S = (0.667 + 1.22 * d) * B1 := by rw [hB1]; ring
  rw [e, div_le_iff₀ cap]
  refine CA.trans ((mul_le_mul_of_nonneg_left mono a0.le).trans ?_)
  exact (mul_le_mul_of_nonneg_right aA B10).trans (le_of_eq (by ring))

lemma r3_fin {a Q P S Ga Gb Ka Kb d r : ℝ} (cap : 0 < 1 - a ^ 2) (Gap : 0 < Ga) (Gbp : 0 < Gb) (Q0 : 0 < Q) (S0 : 0 < S)
    (rp : 0 < r) (hr : r = 1 - 0.30 * d) (eQ : S * Ga = (1 - a ^ 2) * Q) :
    Ka * Q / Ga + Kb * P / Gb + d - (d * r + S / r)
      = S * (Ga * Kb / (Gb * (1 - a ^ 2)) * (P / Q) - (1 - a ^ 2 - Ka) / (1 - a ^ 2) - (1 / r - 1) + 0.30 * d ^ 2 / S) := by
  have eS : S = (1 - a ^ 2) * Q / Ga := by rw [eq_div_iff Gap.ne']; exact eQ
  have := cap.ne'; have := Gap.ne'; have := Gbp.ne'; have := Q0.ne'; have := rp.ne'
  have e : 0.30 * d = 1 - r := by rw [hr]; ring
  have e2 : 0.30 * d ^ 2 = (1 - r) * d := by rw [← e]; ring
  rw [e2, eS]; field_simp; ring

set_option maxHeartbeats 400000 in
lemma r3_point {a b P Q u w M : ℝ} (hb : 0 < b) (hab : b < a) (hs : a + b < 1) (h1 : 0.45 ≤ a) (h2 : a ≤ 0.55)
    (h3 : a - b ≤ 0.10) (A : Adm a b P Q u w M)
    (ch : let T0 := (1 - a) / ((1 - b) * Gamma (2 - (a - b))) * (1 + (a - b)) * (2 - a) ^ (-((a - b) / (1 - a))) *
        (min (4 ^ a) 2 * Q) ^ ((a - b) / (1 - a))
      T0 ≤ P / Q ∧ T0 * (1 - w) ^ ((1 - b) / (1 - a)) ≤ (1 - u) * (P / Q)) :
    let d := a - b
    let S := (1 - a ^ 2) * Q / Gamma (2 - a)
    let W := S / (1 - 0.30 * d) - (2 - (1 - 0.30 * d)) * d
    (W ≤ 0.6 ∧ -0.2 ≤ W ∧ 0 < d * (1 - 0.30 * d) + S / (1 - 0.30 * d)) ∧
    |d + (W + (1 - a - w)) / 2| ≤ 1 - 0.005 ∧ |(W + (1 - b - u)) / 2| ≤ 1 - 0.005 ∧
    0.005 ≤ 0.38 * (1 - (d + (W + (1 - a - w)) / 2)) * (0.27 * (1 + (d + (W + (1 - a - w)) / 2)))
      - (0.69 * (d + (W + (1 - a - w)) / 2)) ^ 2 ∧
    0.005 ≤ 0.36 * (1 - (0 + (W + (1 - b - u)) / 2)) * (0.25 * (1 + (0 + (W + (1 - b - u)) / 2)))
      - (0.70 * (0 + (W + (1 - b - u)) / 2)) ^ 2 ∧
    0 < Kpar a d 0.38 0.27 0.69 (W + (1 - a - w)) * Q / Gamma (2 - a)
      + Kpar b 0 0.36 0.25 0.70 (W + (1 - b - u)) * P / Gamma (2 - b) + d - (d * (1 - 0.30 * d) + S / (1 - 0.30 * d)) := by
  intro d S W
  have ed : d = a - b := rfl
  have hS : S = (1 - a ^ 2) * Q / Gamma (2 - a) := rfl
  have eW : W = S / (1 - 0.30 * d) - (2 - (1 - 0.30 * d)) * d := rfl
  clear_value d S W
  have d0 : 0 < d := by rw [ed]; exact sub_pos.2 hab
  have d1 : d ≤ 0.1 := by linarith only [ed, h3]
  have a0 : 0 < a := by linarith only [h1]
  have b35 : 0.35 ≤ b := by linarith only [ed, d1, h1]
  have b5 : b ≤ 0.5 := by linarith only [hab, hs]
  have eb : b = a - d := by linarith only [ed]
  have had : a ≤ (1 + d) / 2 := by linarith only [ed, hs]
  obtain ⟨n, hn⟩ : ∃ n, n = 1 - a := ⟨_, rfl⟩
  have n0 : 0.45 ≤ n := by linarith only [hn, h2]
  have nd : 0.5 - 0.5 * d ≤ n := by linarith only [hn, had]
  have m0 : 0 < 1 - b := by linarith only [b5]
  have P0 := A.P0
  have Q0 := A.Q0
  have w0 := A.w0
  have wu := A.wu
  have u1 := A.u1
  have Ga0 : 0.884 ≤ Gamma (2 - a) := Gamma_ge (by linarith only [h2]) (by linarith only [h1])
  have Ga1 : Gamma (2 - a) ≤ 0.9 := Gamma_le90 (by linarith only [h2]) (by linarith only [h1])
  have Gb0 : 0.884 ≤ Gamma (2 - b) := Gamma_ge (by linarith only [b5]) (by linarith only [b35])
  have Gap : 0 < Gamma (2 - a) := by linarith only [Ga0]
  have Gbp : 0 < Gamma (2 - b) := by linarith only [Gb0]
  have eQ : S * Gamma (2 - a) = (1 - a ^ 2) * Q := by rw [hS]; exact div_mul_cancel₀ _ Gap.ne'
  have ca : 0.6975 ≤ 1 - a ^ 2 ∧ 1 - a ^ 2 ≤ 0.7975 := by
    have := pow_le_pow_left₀ a0.le h2 2
    have := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 0.45) h1 2
    constructor <;> linarith
  have cap : 0 < 1 - a ^ 2 := by linarith only [ca.1]
  have S775 : 0.775 * Q ≤ S := by
    rw [hS, le_div_iff₀ Gap]
    nlinarith only [mul_le_mul_of_nonneg_left Ga1 Q0.le, mul_le_mul_of_nonneg_right ca.1 Q0.le]
  have S903 : S ≤ 0.903 * Q := by
    rw [hS, div_le_iff₀ Gap]
    nlinarith only [mul_le_mul_of_nonneg_left Ga0 Q0.le, mul_le_mul_of_nonneg_right ca.2 Q0.le, Q0]
  have S875 : 0.5 ≤ a → S ≤ 0.875 * 0.97 * Q := fun ha5 => by
    have c75 : 1 - a ^ 2 ≤ 0.75 := by
      have := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 0.5) ha5 2
      linarith only [this]
    rw [hS, div_le_iff₀ Gap]
    nlinarith only [mul_le_mul_of_nonneg_left Ga0 Q0.le, mul_le_mul_of_nonneg_right c75 Q0.le, Q0]
  have S0 : 0 < S := lt_of_lt_of_le (by linarith only [Q0]) S775
  obtain ⟨L, hL⟩ : ∃ L, L = min ((4:ℝ) ^ a) 2 := ⟨_, rfl⟩
  have L186 : 1.86 ≤ L := by
    rw [hL]
    refine le_min ?_ (by norm_num)
    refine le_trans ?_ (rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 4) h1)
    rw [← log_le_log_iff (by norm_num) (by positivity), log_rpow (by norm_num),
      show (4:ℝ) = 2 ^ 2 by norm_num, log_pow]
    have e : log ((1.86:ℝ) ^ 10) ≤ log (2 ^ 9) := log_le_log (by norm_num) (by norm_num)
    rw [log_pow, log_pow] at e
    push_cast at e ⊢; linarith only [e]
  have L0 : 0 < L := by linarith only [L186]
  have QL : Q ≤ 1 / L := by rw [hL]; exact A.Q2
  have LQ : L * Q ≤ 1 := by rw [mul_comm]; exact (le_div_iff₀ L0).1 QL
  have LQ0 : 0 < L * Q := mul_pos L0 Q0
  have Q54 : Q ≤ 0.5377 := by
    refine QL.trans ?_
    rw [div_le_iff₀ L0]; linarith only [L186]
  have S49 : S < 0.49 := by linarith only [S903, Q54]
  have SLQ : 2 * S ≤ L * Q := by linarith only [S903, mul_le_mul_of_nonneg_right L186 Q0.le, Q0]
  -- the chord
  obtain ⟨T0, hT0⟩ : ∃ T0, T0 = (1 - a) / ((1 - b) * Gamma (2 - (a - b))) * (1 + (a - b)) *
      (2 - a) ^ (-((a - b) / (1 - a))) * (L * Q) ^ ((a - b) / (1 - a)) := ⟨_, rfl⟩
  have ch1 : T0 ≤ P / Q := by rw [hT0, hL]; exact ch.1
  have ch2 : T0 * (1 - w) ^ ((1 - b) / n) ≤ (1 - u) * (P / Q) := by rw [hT0, hL, hn]; exact ch.2
  have T0low : n / (1 - b) * (L * Q) ^ (d / n) ≤ T0 := by
    rw [hT0, ← hn, ← ed]
    exact r3_T0 d0 d1 n0 m0 (by linarith only [hn]) LQ0
  have T0pos : 0 < T0 := lt_of_lt_of_le
    (mul_pos (div_pos (by linarith only [n0]) m0) (rpow_pos_of_pos LQ0 _)) T0low
  obtain ⟨r, hr⟩ : ∃ r, r = 1 - 0.30 * d := ⟨_, rfl⟩
  rw [← hr] at eW
  have r0 : 0.97 ≤ r := by linarith only [hr, d1]
  have r1 : r ≤ 1 := by linarith only [hr, d0]
  have rp : 0 < r := by linarith only [r0]
  have hX : S / r - w ≤ (if a ≤ 0.5 then 0.17 else 0.21) :=
    r3_X b35 b5 h1 h2 hn d0 d1 Q0 (by linarith only [Q54]) S0 S903 S875 L186 r0 fun c c0 hc =>
      r3_wlow hb d0 (by linarith only [n0]) m0 (by linarith only [ed, hn]) L0 Q0 P0 w0 A.Pw T0low ch1 c0 hc
  obtain ⟨g1, hg1⟩ : ∃ x, x = d + (W + (1 - a - w)) / 2 := ⟨_, rfl⟩
  obtain ⟨g2, hg2⟩ : ∃ x, x = (W + (1 - b - u)) / 2 := ⟨_, rfl⟩
  have ega : g1 = (n + r * d + S / r - w) / 2 := by rw [hg1, eW, hn]; ring
  have egb : g2 = (n - (1 - r) * d + S / r - u) / 2 := by rw [hg2, eW, hn, eb]; ring
  have Sr0 : S ≤ S / r := by rw [le_div_iff₀ rp]; exact mul_le_of_le_one_right S0.le r1
  have Sr1 : S / r ≤ 0.506 := by rw [div_le_iff₀ rp]; linarith only [S49, r0]
  have dd : d * d ≤ 0.1 * d := mul_le_mul_of_nonneg_right d1 d0.le
  have dd0 : 0 ≤ d * d := mul_nonneg d0.le d0.le
  have rd : r * d = d - 0.30 * (d * d) := by rw [hr]; ring
  have rdd : (1 - r) * d = 0.30 * (d * d) := by rw [hr]; ring
  have w1 : w < 1 := lt_of_le_of_lt wu u1
  have ga0 : -0.25 + 0.23 * d ≤ g1 := by linarith only [ega, rd, nd, dd, Sr0, S0, w1, d0]
  have gb0 : -0.25 - 0.27 * d ≤ g2 := by linarith only [egb, rdd, nd, dd, Sr0, S0, u1, d0]
  have ga1 : g1 ≤ 0.36 + 0.5 * d := by
    by_cases ha : a ≤ 0.5
    · rw [if_pos ha] at hX
      have : n ≤ 0.55 := by linarith only [hn, h1]
      linarith only [ega, rd, hX, this, dd0, d0]
    · rw [if_neg ha] at hX
      have : n ≤ 0.5 := by linarith only [hn, not_le.1 ha]
      linarith only [ega, rd, hX, this, dd0, d0]
  have gb1 : g2 ≤ 0.36 := by
    by_cases ha : a ≤ 0.5
    · rw [if_pos ha] at hX
      have : n ≤ 0.55 := by linarith only [hn, h1]
      linarith only [egb, rdd, hX, this, dd0, wu]
    · rw [if_neg ha] at hX
      have : n ≤ 0.5 := by linarith only [hn, not_le.1 ha]
      linarith only [egb, rdd, hX, this, dd0, wu]
  have gaA : g1 ≤ 0.41 := by linarith only [ga1, d1]
  have gaL : -0.25 ≤ g1 := by linarith only [ga0, d0]
  have gbL : -0.277 ≤ g2 := by linarith only [gb0, d1]
  rw [← hr, ← hg1, ← hg2]
  refine ⟨⟨?_, ?_, ?_⟩, ?_, ?_, ?_, ?_, ?_⟩
  · have : 0 ≤ (2 - r) * d := mul_nonneg (by linarith only [r1]) d0.le
    linarith only [eW, this, Sr1]
  · have : (2 - r) * d ≤ 1.03 * 0.1 := mul_le_mul (by linarith only [r0]) d1 d0.le (by norm_num)
    linarith only [eW, this, Sr0, S0]
  · exact add_pos (mul_pos d0 rp) (div_pos S0 rp)
  · rw [abs_le]; constructor <;> linarith only [gaL, gaA]
  · rw [abs_le]; constructor <;> linarith only [gbL, gb1]
  · nlinarith only [mul_nonneg (sub_nonneg.2 gaL) (sub_nonneg.2 gaA)]
  · rw [zero_add]; nlinarith only [mul_nonneg (sub_nonneg.2 gbL) (sub_nonneg.2 gb1)]
  -- the sign
  obtain ⟨k1, hk1⟩ : ∃ x, x = W + (1 - a - w) := ⟨_, rfl⟩
  obtain ⟨k2, hk2⟩ : ∃ x, x = W + (1 - b - u) := ⟨_, rfl⟩
  rw [← hk1, ← hk2]
  have eha : d + k1 / 2 = g1 := by rw [hk1, hg1]
  have ehb : k2 / 2 = g2 := by rw [hk2, hg2]
  obtain ⟨ξ, hξ, CA⟩ := r3_chanA (d := d) (h := k1) h1 h2 d0.le d1 had (by rw [eha]; exact ga0)
    (by rw [eha]; exact ga1)
  obtain ⟨η, hη, CB⟩ := r3_chanB (d := d) (h := k2) b35 b5 d0.le d1 (by linarith only [ed, h1])
    (by rw [ehb]; exact gb0) (by rw [ehb]; exact gb1)
  obtain ⟨Ka, hKa⟩ : ∃ x, x = Kpar a d 0.38 0.27 0.69 k1 := ⟨_, rfl⟩
  obtain ⟨Kb, hKb⟩ : ∃ x, x = Kpar b 0 0.36 0.25 0.70 k2 := ⟨_, rfl⟩
  rw [← hKa] at CA ⊢
  rw [← hKb] at CB ⊢
  have ha72 : k1 ≤ 0.72 := by linarith only [eha, ga1, d1, d0]
  have ha_low : 0.50 - 1.53 * d + S - w ≤ k1 := by linarith only [eha, ega, rd, nd, dd, Sr0]
  have hb_low : 0.50 - 0.53 * d + S - u ≤ k2 := by linarith only [ehb, egb, rdd, nd, dd, Sr0, eb, hn, ed]
  have η0 : 0 < η := by rcases hη with ⟨-, e⟩ | ⟨-, e⟩ <;> rw [e] <;> norm_num
  obtain ⟨l, hl⟩ : ∃ x, x = 0.465 + 0.70 * d + η * (0.50 + 0.53 * d - (S + (1 - u))) := ⟨_, rfl⟩
  have lk : 0.465 + 0.70 * d - η * k2 ≤ l := by
    have : -k2 ≤ 0.50 + 0.53 * d - (S + (1 - u)) := by linarith only [hb_low]
    have := mul_le_mul_of_nonneg_left this η0.le
    linarith only [this, hl]
  have Kbl : 1 - b ^ 2 - b * l ≤ Kb := by
    linarith only [CB.trans (mul_le_mul_of_nonneg_left lk hb.le)]
  have ll : 0.249 + 0.70 * d ≤ l := by
    refine le_trans ?_ lk
    have hb72 : k2 ≤ 0.72 := by linarith only [ehb, gb1]
    rcases hη with ⟨p0, e⟩ | ⟨p0, e⟩
    · rw [e]; linarith only [hb72]
    · rw [e]; linarith only [p0]
  obtain ⟨Bη, hB⟩ : ∃ B, (η = 0.30 ∧ B = 0.59 + 0.77 * d) ∨ (η = 0.55 ∧ B = 0.505 + 0.73 * d) := by
    rcases hη with ⟨-, e⟩ | ⟨-, e⟩
    exacts [⟨_, Or.inl ⟨e, rfl⟩⟩, ⟨_, Or.inr ⟨e, rfl⟩⟩]
  have sg : 0 ≤ S + (1 - u) := by linarith only [S0, u1]
  have RB := r3_B (b := b) h1 had d0.le d1 eb hB hl ll sg
  have Gr := r3_ratio h1 h2 ed d0 d1
  have low2 : Bη + 0.625 * η * (S + (1 - u)) ≤ Gamma (2 - a) * Kb / (Gamma (2 - b) * (1 - a ^ 2)) := by
    have z : 0 ≤ (1 - b ^ 2 - b * l) / (1 - a ^ 2) := div_nonneg RB.1 cap.le
    refine RB.2.trans ((mul_le_mul_of_nonneg_right Gr z).trans ?_)
    rw [div_mul_div_comm]
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left Kbl Gap.le) (mul_pos Gbp cap).le
  have tau0 : 0 < P / Q := div_pos P0 Q0
  obtain ⟨lam, hlam⟩ : ∃ x, x = 20 * d / 9 := ⟨_, rfl⟩
  have lam0 : 0 < lam := by linarith only [hlam, d0]
  have lam1 : lam ≤ 2/9 := by linarith only [hlam, d1]
  have TL := r3_tilt hb hab h1 h2 ed hn hlam P0 Q0 w0 wu u1 A.wP S0 L0 SLQ LQ T0low T0pos ch2
  have y0 : 0 < Q ^ (d / a) := rpow_pos_of_pos Q0 _
  have y1 : 1 + d / 0.55 * log (0.775 / S) ≤ 1 / Q ^ (d / a) ∧ 1 ≤ 1 / Q ^ (d / a) ∧ 0 ≤ log (0.775 / S) := by
    have lq : log (0.775 / S) ≤ -log Q := by
      rw [← log_inv]
      refine log_le_log (div_pos (by norm_num) S0) ?_
      rw [div_le_iff₀ S0, inv_mul_eq_div, le_div_iff₀ Q0]; exact S775
    have l0 : 0 ≤ log (0.775 / S) := by
      refine log_nonneg ?_
      rw [le_div_iff₀ S0]; linarith only [S49]
    have e : 1 / Q ^ (d / a) = exp (d / a * -log Q) := by
      rw [rpow_def_of_pos Q0, one_div, ← exp_neg]; congr 1; ring
    have da : d / 0.55 ≤ d / a := div_le_div_of_nonneg_left d0.le a0 h2
    have prod := mul_le_mul da lq l0 (div_nonneg d0.le a0.le)
    have ex := add_one_le_exp (d / a * -log Q)
    have nn : 0 ≤ d / 0.55 * log (0.775 / S) := mul_nonneg (div_nonneg d0.le (by norm_num)) l0
    rw [e]
    exact ⟨by linarith only [prod, ex], by linarith only [prod, ex, nn], l0⟩
  have one := r3_one d0 d1 S0 S49 hξ y1.1 y1.2.1 y1.2.2
  have zero := r3_zero d0 d1 S0 hξ
  rw [← hlam] at one zero
  have p1 : 1 ≤ 1 + lam := by linarith only [lam0]
  have T_0 : 0 ≤ (2 * S) ^ lam / (1 + lam) := div_nonneg (rpow_nonneg (by linarith only [S0]) _) (by linarith only [lam0])
  have two := r3_two (w := w) (c := 0.70) p1 one.1 T_0 w0.le w1.le (by norm_num) zero one.2
  have V0 : 0 ≤ (2 * S) ^ lam / (1 + lam) * (1 - w) ^ (1 + lam) := mul_nonneg T_0 (rpow_nonneg (by linarith only [w1]) _)
  have MM : 0.505 + 0.73 * d + 0.343 * S ≤ Bη + 0.625 * η * S ∧ 0.70 ≤ (Bη + 0.625 * η * S) * (1 - lam) + 0.625 * η := by
    have dS : 0 ≤ d * S := mul_nonneg d0.le S0.le
    rcases hB with ⟨e1, e2⟩ | ⟨e1, e2⟩
    · rw [e1, e2]
      refine ⟨by linarith only [d0, S49], ?_⟩
      have k := mul_le_mul_of_nonneg_right (show 0.59 + 0.77 * d ≤ 0.59 + 0.77 * d + 0.625 * 0.30 * S by linarith only [S0])
        (show 0 ≤ 1 - lam by linarith only [lam1])
      rw [hlam] at k ⊢; nlinarith only [k, dd, d0, d1]
    · rw [e1, e2]
      refine ⟨by linarith only [d0, S0], ?_⟩
      have k := mul_le_mul_of_nonneg_right (show 0.505 + 0.73 * d ≤ 0.505 + 0.73 * d + 0.625 * 0.55 * S by linarith only [S0])
        (show 0 ≤ 1 - lam by linarith only [lam1])
      rw [hlam] at k ⊢; nlinarith only [k, dd, d0, d1]
  have lossA := r3_lossbd (w := w) (S := S) a0 had d0 d1 cap hξ CA ha72 ha_low
  have rinv : 1 / r - 1 ≤ 0.31 * d := by
    rw [sub_le_iff_le_add, div_le_iff₀ rp, hr]; nlinarith only [mul_nonneg d0.le (sub_nonneg.2 d1), d0]
  have pos := r3_asm (g := 1 - u) (η := η) (Bη := Bη) (lam := lam) (S := S) (K := Gamma (2 - a) * Kb / (Gamma (2 - b) * (1 - a ^ 2)))
    (LA := (1 - a ^ 2 - Ka) / (1 - a ^ 2)) (ri := 1 / r - 1) (e := 0.30 * d ^ 2 / S)
    (Y := 0.31 * d + (0.667 + 1.22 * d) * (0.474 + 1.02 * d) - (0.667 + 1.22 * d) * ξ * (0.50 - 1.53 * d))
    (D := (0.667 + 1.22 * d) * ξ) (M0 := 0.505 + 0.73 * d + 0.343 * S) (M1 := Bη + 0.625 * η * S)
    tau0 w0.le y0 V0 η0.le (by linarith only [d0, S0]) rfl MM.1 MM.2 low2 TL.2 TL.1
    (lossA.trans (le_of_eq (by ring))) rinv two
  rw [r3_fin cap Gap Gbp Q0 S0 rp hr eQ]; exact mul_pos S0 pos

theorem R3 {a b : ℝ} (hb : 0 < b) (hab : b < a) (hs : a + b < 1) (h : 0.45 ≤ a) (h' : a ≤ 0.55) (h2 : a - b ≤ 0.10) :
    InjAt a b := by
  refine inj_future hb hab hs fun φ p => ⟨?_⟩
  have A := fun t => Smol1.adm hb hab hs p t
  have a0 : 0 < a := by linarith
  have L0 : (0:ℝ) < min (4 ^ a) 2 := lt_min (by positivity) two_pos
  have pt := fun t => r3_point hb hab hs h h' h2 (A t) (Smol1.chord hb hab hs p L0 (fun s => (A s).Q2) t)
  have cQ : Continuous (Qp a b (dens φ)) :=
    continuous_iff_continuousAt.2 fun t => (Smol1.PQ_deriv hb hab hs p t).2.1.continuousAt
  have d0 : 0 < a - b := sub_pos.2 hab
  set d := a - b with hd
  set r := 1 - 0.30 * d with hr
  set W : ℝ → ℝ := fun t => (1 - a ^ 2) * Qp a b (dens φ) t / Gamma (2 - a) / r - (2 - r) * d with hW
  have r0 : 0.97 ≤ r := by rw [hr]; linarith
  have r1 : r ≤ 1 := by rw [hr]; linarith
  have eJ : ∀ t, 2 * d + W t + 2 * 0 = d * r + (1 - a ^ 2) * Qp a b (dens φ) t / Gamma (2 - a) / r := fun t => by
    simp only [hW]; ring
  refine
    { r := fun _ => r, r' := fun _ => 0, W' := W,
      Ka := fun t => Kpar a d 0.38 0.27 0.69 (W t + (1 - a - sl b (dens φ) t)),
      Kb := fun t => Kpar b 0 0.36 0.25 0.70 (W t + (1 - b - sl a (dens φ) t)),
      C := 1, ε := 0.1, δ := 0.005, ε0 := by norm_num, δ0 := by norm_num,
      cW := by rw [hW]; fun_prop,
      r0 := fun _ => ⟨by linarith, r1⟩,
      dr := fun t => by simpa using hasDerivAt_const t r,
      br := fun _ => by simp,
      Wlo := fun t => ?_, Whi := fun t => ?_, J0 := fun t => ?_,
      ga := fun t => (pt t).2.1,
      gb := fun t => (pt t).2.2.1,
      Ha := Or.inr ⟨0.38, 0.27, 0.69, 0.005, by norm_num, by norm_num, by norm_num, fun t => (pt t).2.2.2.1, fun _ => rfl⟩,
      Hb := Or.inr ⟨0.36, 0.25, 0.70, 0.005, by norm_num, by norm_num, by norm_num, fun t => (pt t).2.2.2.2.1, fun _ => rfl⟩,
      sign := fun t => ?_ }
  · have l : -0.2 ≤ W t := (pt t).1.2.1
    linarith
  · have u : W t ≤ 0.6 := (pt t).1.1
    linarith
  · rw [eJ t]; exact (pt t).1.2.2
  · have s := (pt t).2.2.2.2.2
    intro S Js
    rw [eJ t]
    have e : d * r + (1 - a ^ 2) * Qp a b (dens φ) t / Gamma (2 - a) / r - Js = 0 := by
      simp only [Js, S]; ring
    rw [e, zero_pow two_ne_zero, zero_div, sub_zero, add_zero]
    exact s
end
end Smol1
