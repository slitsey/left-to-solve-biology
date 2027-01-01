import Pos.R9e
import Pos.R9c
/-! R9, the short coefficients of the two channels: (A) of the paper. -/
open MeasureTheory Set Filter Topology Real Bio.smoluchowski_self_similar_uniqueness
namespace Smol1
noncomputable section

lemma r9l_conc {τ0 τ1 s : ℝ} (s0 : 0 ≤ s) (s1 : s ≤ 1) : (1 - s) * r9l τ0 + s * r9l τ1 ≤ r9l ((1 - s) * τ0 + s * τ1) := by
  unfold r9l
  have s2 := sub_nonneg.2 s1
  refine le_min ?_ ?_
  · have h := add_le_add (mul_le_mul_of_nonneg_left (min_le_left (0.505 + 0.25 * (3 * τ0 - 1)) (0.54 + 0.14 * (3 * τ0 - 1))) s2)
      (mul_le_mul_of_nonneg_left (min_le_left (0.505 + 0.25 * (3 * τ1 - 1)) (0.54 + 0.14 * (3 * τ1 - 1))) s0)
    linarith
  · have h := add_le_add (mul_le_mul_of_nonneg_left (min_le_right (0.505 + 0.25 * (3 * τ0 - 1)) (0.54 + 0.14 * (3 * τ0 - 1))) s2)
      (mul_le_mul_of_nonneg_left (min_le_right (0.505 + 0.25 * (3 * τ1 - 1)) (0.54 + 0.14 * (3 * τ1 - 1))) s0)
    linarith

/-- a point of a segment as a convex combination -/
lemma r9_para {x x0 x1 : ℝ} (h0 : x0 ≤ x) (h1 : x ≤ x1) (h : x0 < x1) :
    ∃ s : ℝ, 0 ≤ s ∧ s ≤ 1 ∧ x = (1 - s) * x0 + s * x1 := by
  have d : 0 < x1 - x0 := by linarith
  refine ⟨(x - x0) / (x1 - x0), div_nonneg (by linarith) d.le, (div_le_one d).2 (by linarith), ?_⟩
  field_simp
  ring

lemma r9_segA {a τ γ0 γ1 γ v : ℝ} {η θ : ℕ → ℝ} (h1 : 0.6 ≤ a) (h2 : a ≤ 2/3) (τ0 : 0 ≤ τ) (g0 : -1 < γ0)
    (p0 : r9Q 5 r9fa η θ v τ γ0 (r9Da a τ γ0)) (p1 : r9Q 5 r9fa η θ v τ γ1 (r9Da a τ γ1))
    (l : γ0 ≤ γ) (r : γ ≤ γ1) (h : γ0 < γ1) (side : γ1 ≤ 0.06 ∨ 0.06 ≤ γ0) : r9Q 5 r9fa η θ v τ γ (r9Da a τ γ) := by
  have a0 : 0 < a := by linarith
  have a1 : a < 1 := by linarith
  obtain ⟨s, s0, s1, e⟩ := r9_para l r h
  refine r9Q_conv1 s0 s1 p0 p1 (by ring) e ?_
  have c := r9W_conv a0 a1 (τ := τ) (γ0 := γ0) (γ1 := γ1) τ0 g0 (by linarith) s0 s1 5 r9fa (r9fa_le h1 h2)
  rw [← e] at c
  have m : max (0.06 - γ) 0 = (1 - s) * max (0.06 - γ0) 0 + s * max (0.06 - γ1) 0 := by
    rcases side with k | k
    · rw [max_eq_left (by linarith), max_eq_left (by linarith), max_eq_left (by linarith), e]; ring
    · rw [max_eq_right (by linarith), max_eq_right (by linarith), max_eq_right (by linarith)]; ring
  have la : r9La τ γ = (1 - s) * r9La τ γ0 + s * r9La τ γ1 := by
    unfold r9La
    rw [m, e]; ring
  unfold r9Da r9Sa
  rw [la]
  linarith

lemma r9_tauA {a τ0 τ1 τ γ v0 v1 s : ℝ} {η0 θ0 η1 θ1 : ℕ → ℝ} (s0 : 0 ≤ s) (s1 : s ≤ 1)
    (p0 : r9Q 5 r9fa η0 θ0 v0 τ0 γ (r9Da a τ0 γ)) (p1 : r9Q 5 r9fa η1 θ1 v1 τ1 γ (r9Da a τ1 γ))
    (e : τ = (1 - s) * τ0 + s * τ1) :
    r9Q 5 r9fa (fun i => (1 - s) * η0 i + s * η1 i) (fun i => (1 - s) * θ0 i + s * θ1 i) ((1 - s) * v0 + s * v1) τ γ (r9Da a τ γ) := by
  refine r9Q_conv2 s0 s1 p0 p1 e ?_
  have c := r9l_conc (τ0 := τ0) (τ1 := τ1) s0 s1
  rw [← e] at c
  have k : r9Da a τ γ - ((1 - s) * r9Da a τ0 γ + s * r9Da a τ1 γ) = r9l τ - ((1 - s) * r9l τ0 + s * r9l τ1) := by
    unfold r9Da r9La
    rw [e]; ring
  linarith

lemma r9_tauA' {a τ0 τ1 τ γ v : ℝ} {η θ : ℕ → ℝ} (p0 : r9Q 5 r9fa η θ v τ0 γ (r9Da a τ0 γ)) (p1 : r9Q 5 r9fa η θ v τ1 γ (r9Da a τ1 γ))
    (l : τ0 ≤ τ) (r : τ ≤ τ1) (h : τ0 < τ1) : r9Q 5 r9fa η θ v τ γ (r9Da a τ γ) := by
  obtain ⟨s, s0, s1, e⟩ := r9_para l r h
  have q := r9_tauA s0 s1 p0 p1 e
  have f : ∀ g : ℕ → ℝ, (fun i => (1 - s) * g i + s * g i) = g := fun g => by funext i; ring
  rw [f, f, show (1 - s) * v + s * v = v by ring] at q
  exact q

lemma r9_diag {a τ0 τ1 τ v : ℝ} {η θ : ℕ → ℝ} (p0 : r9Q 5 r9fa η θ v τ0 τ0 (r9Da a τ0 τ0)) (p1 : r9Q 5 r9fa η θ v τ1 τ1 (r9Da a τ1 τ1))
    (k : 0.06 ≤ τ0) (l : τ0 ≤ τ) (r : τ ≤ τ1) (h : τ0 < τ1) : r9Q 5 r9fa η θ v τ τ (r9Da a τ τ) := by
  obtain ⟨s, s0, s1, e⟩ := r9_para l r h
  refine r9Q_conv1 s0 s1 p0 p1 e e ?_
  have c := r9l_conc (τ0 := τ0) (τ1 := τ1) s0 s1
  rw [← e] at c
  have d : ∀ x : ℝ, 0.06 ≤ x → r9Da a x x = r9l x := fun x hx => by
    have m : max (0.06 - x) 0 = (0:ℝ) := max_eq_right (by linarith)
    unfold r9Da r9La
    rw [m]; ring
  rw [d τ0 k, d τ1 (by linarith), d τ (by linarith)]
  exact c

/-- one row of constants on `τ ∈ [τ0, τ1]` -/
lemma r9_row {a τ0 τ1 τ γ v : ℝ} {η θ : ℕ → ℝ} (h1 : 0.6 ≤ a) (h2 : a ≤ 2/3) (k : 0.06 < τ0)
    (A0 : r9Q 5 r9fa η θ v τ0 (-0.24) (r9Da a τ0 (-0.24))) (A1 : r9Q 5 r9fa η θ v τ0 0.06 (r9Da a τ0 0.06))
    (A2 : r9Q 5 r9fa η θ v τ0 τ0 (r9Da a τ0 τ0))
    (B0 : r9Q 5 r9fa η θ v τ1 (-0.24) (r9Da a τ1 (-0.24))) (B1 : r9Q 5 r9fa η θ v τ1 0.06 (r9Da a τ1 0.06))
    (B2 : r9Q 5 r9fa η θ v τ1 τ1 (r9Da a τ1 τ1))
    (l : τ0 ≤ τ) (r : τ ≤ τ1) (h : τ0 < τ1) (gl : -0.24 ≤ γ) (gr : γ ≤ τ) : r9Q 5 r9fa η θ v τ γ (r9Da a τ γ) := by
  have t0 : 0 ≤ τ := by linarith
  have C0 := r9_tauA' A0 B0 l r h
  have C1 := r9_tauA' A1 B1 l r h
  have C2 := r9_diag A2 B2 k.le l r h
  rcases le_total γ 0.06 with c | c
  · exact r9_segA h1 h2 t0 (by norm_num) C0 C1 gl c (by norm_num) (Or.inl le_rfl)
  · exact r9_segA h1 h2 t0 (by norm_num) C1 C2 c gr (by linarith) (Or.inr le_rfl)

lemma r9_chA {a τ : ℝ} (h1 : 0.6 ≤ a) (h2 : a ≤ 2/3) (t1 : 1/3 ≤ τ) (t2 : τ ≤ 2/3) :
    ∃ (η θ : ℕ → ℝ) (v : ℝ), ∀ γ, -0.24 ≤ γ → γ ≤ τ → γ ≤ 0.55 → r9Q 5 r9fa η θ v τ γ (r9Da a τ γ) := by
  rcases le_total τ 0.44 with c1 | c1
  · exact ⟨_, _, _, fun γ gl gr _ => r9_row h1 h2 (by norm_num) (r9c100 h1 h2) (r9c101 h1 h2) (r9c102 h1 h2)
      (r9c110 h1 h2) (r9c111 h1 h2) (r9c112 h1 h2) t1 c1 (by norm_num) gl gr⟩
  rcases le_total τ 0.52 with c2 | c2
  · exact ⟨_, _, _, fun γ gl gr _ => r9_row h1 h2 (by norm_num) (r9c200 h1 h2) (r9c201 h1 h2) (r9c202 h1 h2)
      (r9c210 h1 h2) (r9c211 h1 h2) (r9c212 h1 h2) c1 c2 (by norm_num) gl gr⟩
  rcases le_total τ 0.55 with c3 | c3
  · exact ⟨_, _, _, fun γ gl gr _ => r9_row h1 h2 (by norm_num) (r9c500 h1 h2) (r9c501 h1 h2) (r9c502 h1 h2)
      (r9c510 h1 h2) (r9c511 h1 h2) (r9c512 h1 h2) c2 c3 (by norm_num) gl gr⟩
  obtain ⟨s, s0, s1, e⟩ := r9_para c3 t2 (by norm_num)
  refine ⟨fun i => (1 - s) * r9et5 i + s * r9et3 i, fun i => (1 - s) * r9th5 i + s * r9th3 i, (1 - s) * 0.292 + s * 0.192,
    fun γ gl _ g55 => ?_⟩
  have R2 : r9Q 5 r9fa r9et5 r9th5 0.292 0.55 γ (r9Da a 0.55 γ) :=
    r9_row h1 h2 (by norm_num) (r9c500 h1 h2) (r9c501 h1 h2) (r9c502 h1 h2)
      (r9c510 h1 h2) (r9c511 h1 h2) (r9c512 h1 h2) (by norm_num) le_rfl (by norm_num) gl g55
  have R3 : r9Q 5 r9fa r9et3 r9th3 0.192 (2/3) γ (r9Da a (2/3) γ) := by
    rcases le_total γ 0.06 with c | c
    · exact r9_segA h1 h2 (by norm_num) (by norm_num) (r9c300 h1 h2) (r9c301 h1 h2) gl c (by norm_num) (Or.inl le_rfl)
    · exact r9_segA h1 h2 (by norm_num) (by norm_num) (r9c301 h1 h2) (r9c302 h1 h2) c g55 (by norm_num) (Or.inr le_rfl)
  exact r9_tauA s0 s1 R2 R3 e

lemma r9_segB {b γ0 γ1 γ : ℝ} (h1 : 0 < b) (h2 : b ≤ 1/3) (g0 : -1 < γ0)
    (p0 : r9Q 3 r9fb r9et4 r9th4 0.4 0 γ0 (r9Db b γ0)) (p1 : r9Q 3 r9fb r9et4 r9th4 0.4 0 γ1 (r9Db b γ1))
    (l : γ0 ≤ γ) (r : γ ≤ γ1) (h : γ0 < γ1) (side : γ1 ≤ -0.27 ∨ (-0.27 ≤ γ0 ∧ γ1 ≤ 0) ∨ 0 ≤ γ0) :
    r9Q 3 r9fb r9et4 r9th4 0.4 0 γ (r9Db b γ) := by
  have b1 : b < 1 := by linarith
  obtain ⟨s, s0, s1, e⟩ := r9_para l r h
  refine r9Q_conv1 s0 s1 p0 p1 (by ring) e ?_
  have c := r9W_conv h1 b1 (τ := 0) (γ0 := γ0) (γ1 := γ1) le_rfl g0 (by linarith) s0 s1 3 r9fb (r9fb_le h1 h2)
  rw [← e] at c
  have la : r9Lb γ = (1 - s) * r9Lb γ0 + s * r9Lb γ1 := by
    unfold r9Lb
    rcases side with k | ⟨k, k'⟩ | k
    · rw [max_eq_left (show 0 ≤ -(2 * γ) by linarith), max_eq_left (show 0 ≤ -(2 * γ0) by linarith),
        max_eq_left (show 0 ≤ -(2 * γ1) by linarith), max_eq_left (show 0 ≤ -(2 * γ) - 0.54 by linarith),
        max_eq_left (show 0 ≤ -(2 * γ0) - 0.54 by linarith), max_eq_left (show 0 ≤ -(2 * γ1) - 0.54 by linarith), e]; ring
    · rw [max_eq_left (show 0 ≤ -(2 * γ) by linarith), max_eq_left (show 0 ≤ -(2 * γ0) by linarith),
        max_eq_left (show 0 ≤ -(2 * γ1) by linarith), max_eq_right (show -(2 * γ) - 0.54 ≤ 0 by linarith),
        max_eq_right (show -(2 * γ0) - 0.54 ≤ 0 by linarith), max_eq_right (show -(2 * γ1) - 0.54 ≤ 0 by linarith), e]; ring
    · rw [max_eq_right (show -(2 * γ) ≤ 0 by linarith), max_eq_right (show -(2 * γ0) ≤ 0 by linarith),
        max_eq_right (show -(2 * γ1) ≤ 0 by linarith), max_eq_right (show -(2 * γ) - 0.54 ≤ 0 by linarith),
        max_eq_right (show -(2 * γ0) - 0.54 ≤ 0 by linarith), max_eq_right (show -(2 * γ1) - 0.54 ≤ 0 by linarith)]; ring
  unfold r9Db r9Sb
  rw [la]
  linarith

lemma r9_chB {b γ : ℝ} (h1 : 0 < b) (h2 : b ≤ 1/3) (gl : -0.53 ≤ γ) (gr : γ ≤ 0.25) :
    r9Q 3 r9fb r9et4 r9th4 0.4 0 γ (r9Db b γ) := by
  rcases le_total γ (-0.27) with c | c
  · exact r9_segB h1 h2 (by norm_num) (r9c40 h1 h2) (r9c41 h1 h2) gl c (by norm_num) (Or.inl le_rfl)
  rcases le_total γ 0 with d | d
  · exact r9_segB h1 h2 (by norm_num) (r9c41 h1 h2) (r9c42 h1 h2) c d (by norm_num) (Or.inr (Or.inl ⟨le_rfl, le_rfl⟩))
  · exact r9_segB h1 h2 (by norm_num) (r9c42 h1 h2) (r9c43 h1 h2) d gr (by norm_num) (Or.inr (Or.inr le_rfl))

def r9Ka (a d h : ℝ) : ℝ := 1 - a ^ 2 - a * r9La d (d + h / 2)
def r9Kb (b h : ℝ) : ℝ := 1 - b ^ 2 - b * r9Lb (h / 2)

lemma r9_SLa {a d : ℝ} (h1 : 0.6 ≤ a) (h2 : a ≤ 2/3) (t1 : 1/3 ≤ d) (t2 : d ≤ 2/3) {h : ℝ → ℝ} (mh : Measurable h)
    (gl : ∀ t, -0.24 ≤ d + h t / 2) (gr : ∀ t, d + h t / 2 ≤ d) (g52 : ∀ t, d + h t / 2 ≤ 0.55) :
    SL9 a d h (fun t => r9Ka a d (h t)) := by
  intro M Y Y' M0 dM dY i1 i2
  obtain ⟨η, θ, v, psd⟩ := r9_chA h1 h2 t1 t2
  have a0 : 0 < a := by linarith
  have mK : Measurable fun t => r9Ka a d (h t) := by unfold r9Ka r9La r9l; fun_prop
  have bK : ∀ t, |r9Ka a d (h t)| ≤ 10 := fun t => by
    have m0 : (0:ℝ) ≤ max (0.06 - (d + h t / 2)) 0 := le_max_right _ _
    have m1 : max (0.06 - (d + h t / 2)) 0 ≤ 0.3 := max_le (by linarith [gl t]) (by norm_num)
    have l0 : 0 ≤ r9l d := le_min (by linarith) (by linarith)
    have l1 : r9l d ≤ 1 := (min_le_left _ _).trans (by linarith)
    have L0 : 0 ≤ r9La d (d + h t / 2) := by unfold r9La; linarith [gr t]
    have L1 : r9La d (d + h t / 2) ≤ 3 := by unfold r9La; linarith [gl t]
    have p := mul_le_mul_of_nonneg_left L1 a0.le
    have q := mul_nonneg a0.le L0
    have s := pow_le_one₀ (n := 2) a0.le (show a ≤ 1 by linarith)
    have s0 := sq_nonneg a
    unfold r9Ka
    exact abs_le.2 ⟨by linarith, by linarith⟩
  refine r9_short (δ := 0.1) a0 (by linarith) (by linarith) (by linarith) (by norm_num) M0 dM dY
    (fun t => by linarith [g52 t]) (fun t => by linarith [gl t]) i1 i2 mK bK 5 r9fa η θ v (r9fa_le h1 h2) fun t => ?_
  have p := psd (d + h t / 2) (gl t) (gr t) (g52 t)
  have e : (1 - a ^ 2 - r9Ka a d (h t)) / a + h t / 2 *
      ((∑' i : ℕ, hc a (i + 1) / a / (i + 1 + (d + h t / 2))) - ∑ i ∈ Finset.range 5, r9fa i / (i + 1 + (d + h t / 2)))
      = r9Da a d (d + h t / 2) := by
    have : (1 - a ^ 2 - r9Ka a d (h t)) / a = r9La d (d + h t / 2) := by
      unfold r9Ka; field_simp; ring
    rw [this]
    unfold r9Da r9H r9Sa
    ring
  rw [e]; exact p

lemma r9_SLb {b : ℝ} (h1 : 0 < b) (h2 : b ≤ 1/3) {h : ℝ → ℝ} (mh : Measurable h)
    (gl : ∀ t, -0.53 ≤ h t / 2) (gr : ∀ t, h t / 2 ≤ 0.25) : SL9 b 0 h (fun t => r9Kb b (h t)) := by
  intro M Y Y' M0 dM dY i1 i2
  have mK : Measurable fun t => r9Kb b (h t) := by unfold r9Kb r9Lb; fun_prop
  have bK : ∀ t, |r9Kb b (h t)| ≤ 10 := fun t => by
    have m0 : (0:ℝ) ≤ max (-(2 * (h t / 2))) 0 := le_max_right _ _
    have m1 : max (-(2 * (h t / 2))) 0 ≤ 1.06 := max_le (by linarith [gl t]) (by norm_num)
    have n0 : (0:ℝ) ≤ max (-(2 * (h t / 2)) - 0.54) 0 := le_max_right _ _
    have n1 : max (-(2 * (h t / 2)) - 0.54) 0 ≤ 0.55 := max_le (by linarith [gl t]) (by norm_num)
    have L0 : 0 ≤ r9Lb (h t / 2) := by unfold r9Lb; linarith
    have L1 : r9Lb (h t / 2) ≤ 3 := by unfold r9Lb; linarith
    have p := mul_le_mul_of_nonneg_left L1 h1.le
    have q := mul_nonneg h1.le L0
    have s := pow_le_one₀ (n := 2) h1.le (show b ≤ 1 by linarith)
    have s0 := sq_nonneg b
    unfold r9Kb
    exact abs_le.2 ⟨by linarith, by linarith⟩
  refine r9_short (δ := 0.1) h1 (by linarith) le_rfl one_pos (by norm_num) M0 dM dY
    (fun t => by linarith [gr t]) (fun t => by linarith [gl t]) i1 i2 mK bK 3 r9fb r9et4 r9th4 0.4 (r9fb_le h1 h2) fun t => ?_
  have p := r9_chB h1 h2 (gl t) (gr t)
  have e : (1 - b ^ 2 - r9Kb b (h t)) / b + h t / 2 *
      ((∑' i : ℕ, hc b (i + 1) / b / (i + 1 + (0 + h t / 2))) - ∑ i ∈ Finset.range 3, r9fb i / (i + 1 + (0 + h t / 2)))
      = r9Db b (h t / 2) := by
    have : (1 - b ^ 2 - r9Kb b (h t)) / b = r9Lb (h t / 2) := by
      have := h1.ne'
      unfold r9Kb; field_simp; ring
    rw [this, zero_add]
    rfl
  rw [e, zero_add]; exact p
end
end Smol1
