import Pos.R7P1
import Pos.R9e
/-! R7, paper section 1: interpolation, claim (1), and the two short bounds. -/
open MeasureTheory Set Filter Topology Real Bio.smoluchowski_self_similar_uniqueness
namespace Smol1
noncomputable section

def r7La (ξ t h : ℝ) : ℝ := max (0.43 + 0.36 * t - 0.2 * h) (0.43 + 0.36 * t - ξ * h)
def r7Lb (η h : ℝ) : ℝ := 0.39 + η * max (-h) 0

lemma r7_para {x x0 x1 : ℝ} (h0 : x0 ≤ x) (h1 : x ≤ x1) (h : x0 < x1) :
    ∃ s : ℝ, 0 ≤ s ∧ s ≤ 1 ∧ x = (1 - s) * x0 + s * x1 := by
  have d : 0 < x1 - x0 := by linarith
  refine ⟨(x - x0) / (x1 - x0), div_nonneg (by linarith) d.le, (div_le_one d).2 (by linarith), ?_⟩
  field_simp
  ring

/-- one row of the `a` table: six vertices give claim (1) on `t ∈ [t0, t1]` -/
lemma r7_rowA {a ξ t0 t1 u t γ : ℝ} (ha : 0.55 ≤ a) (ha' : a ≤ 0.6) (ξ0 : 0.2 ≤ ξ)
    (A0 : r9Q 5 r7fa r7ea r7ta 0.39 t0 (-0.25) ((0.43 + 0.36 * t0 + (2 * ξ - 1.91) * (t0 + 0.25)) - ((-0.25) - t0) * r7Sa (-0.25)))
    (A1 : r9Q 5 r7fa r7ea r7ta 0.39 t0 t0 ((0.43 + 0.36 * t0) - (t0 - t0) * r7Sa t0))
    (A2 : r9Q 5 r7fa r7ea r7ta 0.39 t0 u ((0.43 + 0.36 * t0 + 0.66 * (u - t0)) - (u - t0) * r7Sa u))
    (B0 : r9Q 5 r7fa r7ea r7ta 0.39 t1 (-0.25) ((0.43 + 0.36 * t1 + (2 * ξ - 1.91) * (t1 + 0.25)) - ((-0.25) - t1) * r7Sa (-0.25)))
    (B1 : r9Q 5 r7fa r7ea r7ta 0.39 t1 t1 ((0.43 + 0.36 * t1) - (t1 - t1) * r7Sa t1))
    (B2 : r9Q 5 r7fa r7ea r7ta 0.39 t1 u ((0.43 + 0.36 * t1 + 0.66 * (u - t1)) - (u - t1) * r7Sa u))
    (h01 : t0 < t1) (l : t0 ≤ t) (r : t ≤ t1) (t00 : 0 ≤ t0) (tu : t1 < u) (u1 : u ≤ 0.51)
    (gl : -0.25 ≤ γ) (gr : γ ≤ u) :
    r9Q 5 r7fa r7ea r7ta 0.39 t γ (r7La ξ t (2 * (γ - t)) + (γ - t) * (r9H a γ - r7Sa γ)) := by
  have a0 : 0 < a := by linarith
  have a1 : a < 1 := by linarith
  have t0' : 0 ≤ t := by linarith
  obtain ⟨s, s0, s1, e⟩ := r7_para l r h01
  have C0 : r9Q 5 r7fa r7ea r7ta 0.39 t (-0.25)
      ((0.43 + 0.36 * t + (2 * ξ - 1.91) * (t + 0.25)) - ((-0.25) - t) * r7Sa (-0.25)) :=
    r9Q_conv1 s0 s1 A0 B0 e (by ring) (le_of_eq (by rw [e]; ring))
  have C1 : r9Q 5 r7fa r7ea r7ta 0.39 t t (0.43 + 0.36 * t) :=
    r9Q_conv1 s0 s1 A1 B1 e e (le_of_eq (by rw [e]; ring))
  have C2 : r9Q 5 r7fa r7ea r7ta 0.39 t u ((0.43 + 0.36 * t + 0.66 * (u - t)) - (u - t) * r7Sa u) :=
    r9Q_conv1 s0 s1 A2 B2 e (by ring) (le_of_eq (by rw [e]; ring))
  have tu' : t < u := lt_of_le_of_lt r tu
  have Lb : ∀ y : ℝ, 0.43 + 0.36 * t - ξ * (2 * (y - t)) ≤ r7La ξ t (2 * (y - t)) := fun y => le_max_right _ _
  have Lb' : ∀ y : ℝ, 0.43 + 0.36 * t - 0.2 * (2 * (y - t)) ≤ r7La ξ t (2 * (y - t)) := fun y => le_max_left _ _
  rcases le_total γ t with c | c
  · have g0 : (-0.25:ℝ) < t := by linarith
    obtain ⟨σ, σ0, σ1, eg⟩ := r7_para gl c g0
    refine r9Q_conv1 σ0 σ1 C0 C1 (by ring) eg ?_
    have W := r9W_conv a0 a1 (τ := t) (γ0 := -0.25) (γ1 := t) t0' (by norm_num) (by linarith) σ0 σ1 5 r7fa (r7_ca ha ha')
    rw [← eg] at W
    change (t - γ) * (r9H a γ - r7Sa γ) ≤ (1 - σ) * ((t - -0.25) * (r9H a (-0.25) - r7Sa (-0.25)))
      + σ * ((t - t) * (r9H a t - r7Sa t)) at W
    have H := r7_Ha_hi ha ha'
    have k := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left H (show 0 ≤ t + 0.25 by linarith))
      (show 0 ≤ 1 - σ by linarith)
    have L := Lb γ
    have eL : 0.43 + 0.36 * t - ξ * (2 * (γ - t))
        = (1 - σ) * (0.43 + 0.36 * t + 2 * ξ * (t + 0.25)) + σ * (0.43 + 0.36 * t) := by
      rw [eg]; ring
    rw [eL] at L
    linear_combination W + k + L
  · obtain ⟨σ, σ0, σ1, eg⟩ := r7_para c gr tu'
    refine r9Q_conv1 σ0 σ1 C1 C2 (by ring) eg ?_
    have W := r9W_conv a0 a1 (τ := t) (γ0 := t) (γ1 := u) t0' (by linarith) (by linarith) σ0 σ1 5 r7fa (r7_ca ha ha')
    rw [← eg] at W
    change (t - γ) * (r9H a γ - r7Sa γ) ≤ (1 - σ) * ((t - t) * (r9H a t - r7Sa t))
      + σ * ((t - u) * (r9H a u - r7Sa u)) at W
    have H := r7_Ha_lo (γ := u) ha ha' u1 (by linarith)
    have k := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left H (show 0 ≤ u - t by linarith)) σ0
    have L := Lb' γ
    have eL : 0.43 + 0.36 * t - 0.2 * (2 * (γ - t))
        = (1 - σ) * (0.43 + 0.36 * t) + σ * (0.43 + 0.36 * t - 0.4 * (u - t)) := by
      rw [eg]; ring
    rw [eL] at L
    linear_combination W + k + L

/-- claim (1), `a` channel, `k = .20, .35` -/
lemma r7_claimA1 {a t γ : ℝ} (ha : 0.55 ≤ a) (ha' : a ≤ 0.6) (d0 : 0.1 ≤ t) (d1 : t ≤ 0.24)
    (gl : -0.25 ≤ γ) (gr : γ ≤ 0.46) :
    r9Q 5 r7fa r7ea r7ta 0.39 t γ (r7La 0.89 t (2 * (γ - t)) + (γ - t) * (r9H a γ - r7Sa γ)) := by
  refine r7_rowA ha ha' (t0 := 0.1) (t1 := 0.24) (u := 0.46) (by norm_num) ?_ ?_ ?_ ?_ ?_ ?_ (by norm_num) d0 d1
    (by norm_num) (by norm_num) (by norm_num) gl gr
  · refine r9Q_mono r7vap0 (le_of_eq (by ring))
  · refine r9Q_mono r7vap1 (le_of_eq (by ring))
  · refine r9Q_mono r7vap2 (le_of_eq (by ring))
  · refine r9Q_mono r7vaq0 (le_of_eq (by ring))
  · refine r9Q_mono r7vaq1 (le_of_eq (by ring))
  · refine r9Q_mono r7vaq2 (le_of_eq (by ring))

/-- claim (1), `a` channel, `k = .70` -/
lemma r7_claimA2 {a t γ : ℝ} (ha : 0.55 ≤ a) (ha' : a ≤ 0.6) (d0 : 0.22 ≤ t) (d1 : t ≤ 0.45)
    (gl : -0.25 ≤ γ) (gr : γ ≤ 0.51) :
    r9Q 5 r7fa r7ea r7ta 0.39 t γ (r7La 0.99 t (2 * (γ - t)) + (γ - t) * (r9H a γ - r7Sa γ)) := by
  refine r7_rowA ha ha' (t0 := 0.22) (t1 := 0.45) (u := 0.51) (by norm_num) ?_ ?_ ?_ ?_ ?_ ?_ (by norm_num) d0 d1
    (by norm_num) (by norm_num) (by norm_num) gl gr
  · refine r9Q_mono r7var0 (le_of_eq (by ring))
  · refine r9Q_mono r7var1 (le_of_eq (by ring))
  · refine r9Q_mono r7var2 (le_of_eq (by ring))
  · refine r9Q_mono r7vas0 (le_of_eq (by ring))
  · refine r9Q_mono r7vas1 (le_of_eq (by ring))
  · refine r9Q_mono r7vas2 (le_of_eq (by ring))

/-- negative side of the `b` table -/
lemma r7_rowBn {b η g0 F0 U γ : ℝ} (hb : 0.1 ≤ b) (hb' : b ≤ 0.45) (g00 : -0.38 ≤ g0) (g01 : g0 < 0)
    (A : r9Q 3 r7fb r7eb r7tb 0.42 0 g0 (F0 - g0 * r7Sb g0)) (B : r9Q 3 r7fb r7eb r7tb 0.42 0 0 (0.39 - 0 * r7Sb 0))
    (H : r9H b g0 ≤ U) (num : F0 + (-g0) * U ≤ 0.39 + η * (-(2 * g0))) (gl : g0 ≤ γ) (gr : γ ≤ 0) :
    r9Q 3 r7fb r7eb r7tb 0.42 0 γ (r7Lb η (2 * γ) + γ * (r9H b γ - r7Sb γ)) := by
  have b0 : 0 < b := by linarith
  have b1 : b < 1 := by linarith
  obtain ⟨s, s0, s1, e⟩ := r7_para gl gr g01
  refine r9Q_conv1 s0 s1 A B (by ring) e ?_
  have W := r9W_conv b0 b1 (τ := 0) (γ0 := g0) (γ1 := 0) le_rfl (by linarith) (by norm_num) s0 s1 3 r7fb (r7_cb hb hb')
  rw [← e] at W
  change (0 - γ) * (r9H b γ - r7Sb γ) ≤ (1 - s) * ((0 - g0) * (r9H b g0 - r7Sb g0))
    + s * ((0 - 0) * (r9H b 0 - r7Sb 0)) at W
  have k := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left H (show 0 ≤ -g0 by linarith)) (show 0 ≤ 1 - s by linarith)
  have eL : r7Lb η (2 * γ) = (1 - s) * (0.39 + η * (-(2 * g0))) + s * 0.39 := by
    unfold r7Lb
    rw [max_eq_left (by linarith), e]; ring
  have n := mul_le_mul_of_nonneg_left num (show 0 ≤ 1 - s by linarith)
  rw [eL]
  linear_combination W + k + n

lemma r7_rowBp {b η g1 F1 γ : ℝ} (hb : 0.1 ≤ b) (hb' : b ≤ 0.45) (g10 : 0 < g1) (g11 : g1 ≤ 0.34)
    (B : r9Q 3 r7fb r7eb r7tb 0.42 0 0 (0.39 - 0 * r7Sb 0)) (A : r9Q 3 r7fb r7eb r7tb 0.42 0 g1 (F1 - g1 * r7Sb g1))
    (num : F1 - g1 * 0.99 ≤ 0.39) (gl : 0 ≤ γ) (gr : γ ≤ g1) :
    r9Q 3 r7fb r7eb r7tb 0.42 0 γ (r7Lb η (2 * γ) + γ * (r9H b γ - r7Sb γ)) := by
  have b0 : 0 < b := by linarith
  have b1 : b < 1 := by linarith
  obtain ⟨s, s0, s1, e⟩ := r7_para gl gr g10
  refine r9Q_conv1 s0 s1 B A (by ring) e ?_
  have W := r9W_conv b0 b1 (τ := 0) (γ0 := 0) (γ1 := g1) le_rfl (by norm_num) (by linarith) s0 s1 3 r7fb (r7_cb hb hb')
  rw [← e] at W
  change (0 - γ) * (r9H b γ - r7Sb γ) ≤ (1 - s) * ((0 - 0) * (r9H b 0 - r7Sb 0))
    + s * ((0 - g1) * (r9H b g1 - r7Sb g1)) at W
  have H := r7_Hb34 (γ := g1) hb hb' g11 (by linarith)
  have k := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left H g10.le) s0
  have eL : r7Lb η (2 * γ) = 0.39 := by
    unfold r7Lb
    rw [max_eq_right (by linarith)]; ring
  have n := mul_le_mul_of_nonneg_left num s0
  rw [eL]
  linear_combination W + k + n

/-- claim (1), `b` channel, `k = .70` -/
lemma r7_claimB2 {b γ : ℝ} (hb : 0.1 ≤ b) (hb' : b ≤ 0.45) (gl : -0.38 ≤ γ) (gr : γ ≤ 0.31) :
    r9Q 3 r7fb r7eb r7tb 0.42 0 γ (r7Lb 1.19 (2 * γ) + γ * (r9H b γ - r7Sb γ)) := by
  rcases le_total γ 0 with c | c
  · exact r7_rowBn hb hb' (g0 := -0.38) (F0 := 0.33) (by norm_num) (by norm_num) r7vb0 r7vb2 (r7_Hb38 hb hb')
      (by norm_num) gl c
  · exact r7_rowBp hb hb' (g1 := 0.31) (F1 := 0.61) (by norm_num) (by norm_num) r7vb2 r7vb3 (by norm_num) c gr

/-- claim (1), `b` channel, `k = .20, .35` -/
lemma r7_claimB1 {b γ : ℝ} (hb : 0.33 ≤ b) (hb' : b ≤ 0.45) (gl : -0.32 ≤ γ) (gr : γ ≤ 0.34) :
    r9Q 3 r7fb r7eb r7tb 0.42 0 γ (r7Lb 1 (2 * γ) + γ * (r9H b γ - r7Sb γ)) := by
  have hb0 : (0.1:ℝ) ≤ b := by linarith
  rcases le_total γ 0 with c | c
  · exact r7_rowBn hb0 hb' (g0 := -0.32) (F0 := 0.31) (by norm_num) (by norm_num) r7vb1 r7vb2 (r7_Hb32' hb hb')
      (by norm_num) gl c
  · exact r7_rowBp hb0 hb' (g1 := 0.34) (F1 := 0.67) (by norm_num) (by norm_num) r7vb2 r7vb4 (by norm_num) c gr

/-! ## the short bounds -/
lemma r7_SLa {a d ξ u : ℝ} (ha : 0.55 ≤ a) (ha' : a ≤ 0.6) (d0 : 0.1 ≤ d) (d1 : d ≤ 0.45) (ξ0 : 0.2 ≤ ξ) (ξ1 : ξ ≤ 1)
    (u1 : u ≤ 0.51)
    (claim : ∀ γ, -0.25 ≤ γ → γ ≤ u → r9Q 5 r7fa r7ea r7ta 0.39 d γ (r7La ξ d (2 * (γ - d)) + (γ - d) * (r9H a γ - r7Sa γ)))
    {h : ℝ → ℝ} (mh : Measurable h) (gl : ∀ t, -0.25 ≤ d + h t / 2) (gr : ∀ t, d + h t / 2 ≤ u) :
    SL9 a d h (fun t => 1 - a ^ 2 - a * r7La ξ d (h t)) := by
  intro M Y Y' M0 dM dY i1 i2
  have a0 : 0 < a := by linarith
  have mK : Measurable fun t => 1 - a ^ 2 - a * r7La ξ d (h t) := by unfold r7La; fun_prop
  have bK : ∀ t, |1 - a ^ 2 - a * r7La ξ d (h t)| ≤ 10 := fun t => by
    have l := gl t
    have r := gr t
    have h0 : -1.4 ≤ h t := by linarith
    have h1 : h t ≤ 1.22 := by linarith
    have p0 := mul_le_mul_of_nonneg_left h1 (show 0 ≤ ξ by linarith)
    have p1 := mul_le_mul_of_nonneg_left h0 (show 0 ≤ ξ by linarith)
    have L0 : -2 ≤ r7La ξ d (h t) := le_trans (by linarith) (le_max_left _ _)
    have L1 : r7La ξ d (h t) ≤ 3 := max_le (by linarith) (by linarith)
    have q0 := mul_le_mul_of_nonneg_left L1 a0.le
    have q1 := mul_le_mul_of_nonneg_left L0 a0.le
    have s := pow_le_one₀ (n := 2) a0.le (show a ≤ 1 by linarith)
    have s0 := sq_nonneg a
    exact abs_le.2 ⟨by linarith, by linarith⟩
  refine r9_short (δ := 0.1) a0 (by linarith) (by linarith) (by linarith) (by norm_num) M0 dM dY
    (fun t => by have := gr t; linarith) (fun t => by have := gl t; linarith) i1 i2 mK bK 5 r7fa r7ea r7ta 0.39
    (r7_ca ha ha') fun t => ?_
  have p := claim (d + h t / 2) (gl t) (gr t)
  rw [show 2 * (d + h t / 2 - d) = h t by ring, show d + h t / 2 - d = h t / 2 by ring] at p
  have e : (1 - a ^ 2 - (1 - a ^ 2 - a * r7La ξ d (h t))) / a + h t / 2 *
      ((∑' i : ℕ, hc a (i + 1) / a / (i + 1 + (d + h t / 2))) - ∑ i ∈ Finset.range 5, r7fa i / (i + 1 + (d + h t / 2)))
      = r7La ξ d (h t) + h t / 2 * (r9H a (d + h t / 2) - r7Sa (d + h t / 2)) := by
    have : (1 - a ^ 2 - (1 - a ^ 2 - a * r7La ξ d (h t))) / a = r7La ξ d (h t) := by
      field_simp; ring
    rw [this]
    rfl
  rw [e]; exact p

lemma r7_SLb {b η l u : ℝ} (hb : 0.1 ≤ b) (hb' : b ≤ 0.45) (η0 : 0 ≤ η) (η1 : η ≤ 2) (l0 : -0.38 ≤ l) (u1 : u ≤ 0.34)
    (claim : ∀ γ, l ≤ γ → γ ≤ u → r9Q 3 r7fb r7eb r7tb 0.42 0 γ (r7Lb η (2 * γ) + γ * (r9H b γ - r7Sb γ)))
    {h : ℝ → ℝ} (mh : Measurable h) (gl : ∀ t, l ≤ h t / 2) (gr : ∀ t, h t / 2 ≤ u) :
    SL9 b 0 h (fun t => 1 - b ^ 2 - b * r7Lb η (h t)) := by
  intro M Y Y' M0 dM dY i1 i2
  have b0 : 0 < b := by linarith
  have mK : Measurable fun t => 1 - b ^ 2 - b * r7Lb η (h t) := by unfold r7Lb; fun_prop
  have bK : ∀ t, |1 - b ^ 2 - b * r7Lb η (h t)| ≤ 10 := fun t => by
    have gl' := gl t
    have m0 : (0:ℝ) ≤ max (-(h t)) 0 := le_max_right _ _
    have m1 : max (-(h t)) 0 ≤ 0.76 := max_le (by linarith) (by norm_num)
    have p0 := mul_nonneg η0 m0
    have p1 := mul_le_mul η1 m1 m0 (by norm_num : (0:ℝ) ≤ 2)
    have L0 : 0 ≤ r7Lb η (h t) := by unfold r7Lb; linarith
    have L1 : r7Lb η (h t) ≤ 3 := by unfold r7Lb; linarith
    have q0 := mul_le_mul_of_nonneg_left L1 b0.le
    have q1 := mul_nonneg b0.le L0
    have s := pow_le_one₀ (n := 2) b0.le (show b ≤ 1 by linarith)
    have s0 := sq_nonneg b
    exact abs_le.2 ⟨by linarith, by linarith⟩
  refine r9_short (δ := 0.1) b0 (by linarith) le_rfl zero_lt_one (by norm_num) M0 dM dY
    (fun t => by have := gr t; linarith) (fun t => by have := gl t; linarith) i1 i2 mK bK 3 r7fb r7eb r7tb 0.42
    (r7_cb hb hb') fun t => ?_
  have p := claim (h t / 2) (gl t) (gr t)
  rw [show 2 * (h t / 2) = h t by ring] at p
  have e : (1 - b ^ 2 - (1 - b ^ 2 - b * r7Lb η (h t))) / b + h t / 2 *
      ((∑' i : ℕ, hc b (i + 1) / b / (i + 1 + (0 + h t / 2))) - ∑ i ∈ Finset.range 3, r7fb i / (i + 1 + (0 + h t / 2)))
      = r7Lb η (h t) + h t / 2 * (r9H b (h t / 2) - r7Sb (h t / 2)) := by
    have : (1 - b ^ 2 - (1 - b ^ 2 - b * r7Lb η (h t))) / b = r7Lb η (h t) := by
      field_simp; ring
    rw [this, zero_add]
    rfl
  rw [e, zero_add]; exact p

end
end Smol1
