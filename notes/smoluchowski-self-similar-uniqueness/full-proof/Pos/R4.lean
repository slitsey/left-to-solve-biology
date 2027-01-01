import Pos.R4a
/-! R4: assembly. -/
open MeasureTheory Set Filter Topology Real Bio.smoluchowski_self_similar_uniqueness
namespace Smol1
noncomputable section

lemma r4_lossA {J d γ B : ℝ} (J0 : 0.573 ≤ J) (J1 : J ≤ 0.674) (d0 : 0.1 ≤ d) (d1 : d ≤ 0.2) (g0 : -0.275 + 0.46 * d ≤ γ)
    (g1 : γ ≤ 0.5) (hB : γ ≤ d ∧ B = 0.49 + 0.32 * d + 0.4 * (d - γ) ∨ d ≤ γ ∧ B = 0.49 + 0.32 * d) :
    PSD 0.44 0.37 0.65 γ ((1 - d - 0.44 - 0.65) / 2) ((-(J * (1 + d)) - 0.37 + 0.65) / 2) (B - 1 + J) := by
  have corner : ∀ γ' U V L : ℝ, 0 < 0.44 * (1 - γ') →
      0 < 0.44 * (1 - γ') * (0.37 * (1 + γ')) - (0.65 * γ') ^ 2 →
      0.37 * (1 + γ') * U ^ 2 + 0.44 * (1 - γ') * V ^ 2 - 2 * (0.65 * γ') * U * V
        ≤ L * (0.44 * (1 - γ') * (0.37 * (1 + γ')) - (0.65 * γ') ^ 2) → PSD 0.44 0.37 0.65 γ' U V L :=
    fun _ _ _ _ a b c => PSD_of_num a b c
  obtain ⟨s, hs⟩ : ∃ s, s = (J - 0.573) / 0.101 := ⟨_, rfl⟩
  have s0 : 0 ≤ s := by rw [hs]; exact div_nonneg (by linarith only [J0]) (by norm_num)
  have s1 : s ≤ 1 := by rw [hs, div_le_one (by norm_num)]; linarith only [J1]
  have eJ : J = 0.573 + 0.101 * s := by rw [hs]; ring
  have inJ : ∀ γ' d' B' : ℝ,
      PSD 0.44 0.37 0.65 γ' ((1 - d' - 0.44 - 0.65) / 2) ((-(0.573 * (1 + d')) - 0.37 + 0.65) / 2) (B' - 1 + 0.573) →
      PSD 0.44 0.37 0.65 γ' ((1 - d' - 0.44 - 0.65) / 2) ((-(0.674 * (1 + d')) - 0.37 + 0.65) / 2) (B' - 1 + 0.674) →
      PSD 0.44 0.37 0.65 γ' ((1 - d' - 0.44 - 0.65) / 2) ((-(J * (1 + d')) - 0.37 + 0.65) / 2) (B' - 1 + J) :=
    fun _ _ _ p q => PSD_seg s0 s1 p q (by ring) (by ring) (by rw [eJ]; ring) (by rw [eJ]; ring)
  obtain ⟨e, he⟩ : ∃ e, e = (d - 0.1) / 0.1 := ⟨_, rfl⟩
  have e0 : 0 ≤ e := by rw [he]; exact div_nonneg (by linarith only [d0]) (by norm_num)
  have e1 : e ≤ 1 := by rw [he, div_le_one (by norm_num)]; linarith only [d1]
  have ed : d = 0.1 + 0.1 * e := by rw [he]; ring
  have lo : PSD 0.44 0.37 0.65 (-0.275 + 0.46 * d) ((1 - d - 0.44 - 0.65) / 2) ((-(J * (1 + d)) - 0.37 + 0.65) / 2)
      (0.6 + 0.536 * d - 1 + J) := by
    have p := inJ (-0.229) 0.1 0.6536 (corner _ _ _ _ (by norm_num) (by norm_num) (by norm_num))
      (corner _ _ _ _ (by norm_num) (by norm_num) (by norm_num))
    have q := inJ (-0.183) 0.2 0.7072 (corner _ _ _ _ (by norm_num) (by norm_num) (by norm_num))
      (corner _ _ _ _ (by norm_num) (by norm_num) (by norm_num))
    exact PSD_seg e0 e1 p q (by rw [ed]; ring) (by rw [ed]; ring) (by rw [ed]; ring) (by rw [ed]; ring)
  have mid : PSD 0.44 0.37 0.65 d ((1 - d - 0.44 - 0.65) / 2) ((-(J * (1 + d)) - 0.37 + 0.65) / 2)
      (0.49 + 0.32 * d - 1 + J) := by
    have p := inJ 0.1 0.1 0.522 (corner _ _ _ _ (by norm_num) (by norm_num) (by norm_num))
      (corner _ _ _ _ (by norm_num) (by norm_num) (by norm_num))
    have q := inJ 0.2 0.2 0.554 (corner _ _ _ _ (by norm_num) (by norm_num) (by norm_num))
      (corner _ _ _ _ (by norm_num) (by norm_num) (by norm_num))
    exact PSD_seg e0 e1 p q (by rw [ed]; ring) (by rw [ed]; ring) (by rw [ed]; ring) (by rw [ed]; ring)
  have hi : PSD 0.44 0.37 0.65 0.5 ((1 - d - 0.44 - 0.65) / 2) ((-(J * (1 + d)) - 0.37 + 0.65) / 2)
      (0.49 + 0.32 * d - 1 + J) := by
    have p := inJ 0.5 0.1 0.522 (corner _ _ _ _ (by norm_num) (by norm_num) (by norm_num))
      (corner _ _ _ _ (by norm_num) (by norm_num) (by norm_num))
    have q := inJ 0.5 0.2 0.554 (corner _ _ _ _ (by norm_num) (by norm_num) (by norm_num))
      (corner _ _ _ _ (by norm_num) (by norm_num) (by norm_num))
    exact PSD_seg e0 e1 p q (by ring) (by rw [ed]; ring) (by rw [ed]; ring) (by rw [ed]; ring)
  rcases hB with ⟨h, eB⟩ | ⟨h, eB⟩
  · have len : 0 < d - (-0.275 + 0.46 * d) := by linarith only [d0]
    obtain ⟨v, hv⟩ : ∃ v, v = (γ - (-0.275 + 0.46 * d)) / (d - (-0.275 + 0.46 * d)) := ⟨_, rfl⟩
    have v0 : 0 ≤ v := by rw [hv]; exact div_nonneg (by linarith only [g0]) len.le
    have v1 : v ≤ 1 := by rw [hv, div_le_one len]; linarith only [h]
    have eg : γ = -0.275 + 0.46 * d + v * (d - (-0.275 + 0.46 * d)) := by
      rw [hv, div_mul_cancel₀ _ len.ne']; ring
    exact PSD_seg v0 v1 lo mid (by rw [eg]; ring) (by ring) (by ring) (by rw [eB, eg]; ring)
  · have len : 0 < 0.5 - d := by linarith only [d1]
    obtain ⟨v, hv⟩ : ∃ v, v = (γ - d) / (0.5 - d) := ⟨_, rfl⟩
    have v0 : 0 ≤ v := by rw [hv]; exact div_nonneg (by linarith only [h]) len.le
    have v1 : v ≤ 1 := by rw [hv, div_le_one len]; linarith only [g1]
    have eg : γ = d + v * (0.5 - d) := by rw [hv, div_mul_cancel₀ _ len.ne']; ring
    exact PSD_seg v0 v1 mid hi (by rw [eg]; ring) (by ring) (by ring) (by rw [eB]; ring)

lemma r4_lossB {J d γ B : ℝ} (J0 : 0.673 ≤ J) (J1 : J ≤ 0.679 + 0.85 * d) (d0 : 0.1 ≤ d) (d1 : d ≤ 0.2) (g0 : -0.284 ≤ γ)
    (g1 : γ ≤ 0.4) (hB : γ ≤ 0 ∧ B = 0.4 + 0.6 * d - 0.32 * γ ∨ 0 ≤ γ ∧ B = 0.4 + 0.6 * d) :
    PSD 0.40 0.32 0.68 γ ((1 - 0 - 0.40 - 0.68) / 2) ((-(J * (1 + 0)) - 0.32 + 0.68) / 2) (B - 1 + J) := by
  have corner : ∀ γ' U V L : ℝ, 0 < 0.40 * (1 - γ') →
      0 < 0.40 * (1 - γ') * (0.32 * (1 + γ')) - (0.68 * γ') ^ 2 →
      0.32 * (1 + γ') * U ^ 2 + 0.40 * (1 - γ') * V ^ 2 - 2 * (0.68 * γ') * U * V
        ≤ L * (0.40 * (1 - γ') * (0.32 * (1 + γ')) - (0.68 * γ') ^ 2) → PSD 0.40 0.32 0.68 γ' U V L :=
    fun _ _ _ _ a b c => PSD_of_num a b c
  have len : 0 < 0.679 + 0.85 * d - 0.673 := by linarith only [d0]
  obtain ⟨s, hs⟩ : ∃ s, s = (J - 0.673) / (0.679 + 0.85 * d - 0.673) := ⟨_, rfl⟩
  have s0 : 0 ≤ s := by rw [hs]; exact div_nonneg (by linarith only [J0]) len.le
  have s1 : s ≤ 1 := by rw [hs, div_le_one len]; linarith only [J1]
  have eJ : J = 0.673 + s * (0.679 + 0.85 * d - 0.673) := by rw [hs, div_mul_cancel₀ _ len.ne']; ring
  obtain ⟨e, he⟩ : ∃ e, e = (d - 0.1) / 0.1 := ⟨_, rfl⟩
  have e0 : 0 ≤ e := by rw [he]; exact div_nonneg (by linarith only [d0]) (by norm_num)
  have e1 : e ≤ 1 := by rw [he, div_le_one (by norm_num)]; linarith only [d1]
  have ed : d = 0.1 + 0.1 * e := by rw [he]; ring
  have at_ : ∀ γ' c : ℝ,
      PSD 0.40 0.32 0.68 γ' ((1 - 0 - 0.40 - 0.68) / 2) ((-(0.673 * (1 + 0)) - 0.32 + 0.68) / 2) (c + 0.06 - 1 + 0.673) →
      PSD 0.40 0.32 0.68 γ' ((1 - 0 - 0.40 - 0.68) / 2) ((-(0.673 * (1 + 0)) - 0.32 + 0.68) / 2) (c + 0.12 - 1 + 0.673) →
      PSD 0.40 0.32 0.68 γ' ((1 - 0 - 0.40 - 0.68) / 2) ((-(0.764 * (1 + 0)) - 0.32 + 0.68) / 2) (c + 0.06 - 1 + 0.764) →
      PSD 0.40 0.32 0.68 γ' ((1 - 0 - 0.40 - 0.68) / 2) ((-(0.849 * (1 + 0)) - 0.32 + 0.68) / 2) (c + 0.12 - 1 + 0.849) →
      PSD 0.40 0.32 0.68 γ' ((1 - 0 - 0.40 - 0.68) / 2) ((-(J * (1 + 0)) - 0.32 + 0.68) / 2) (c + 0.6 * d - 1 + J) := by
    intro γ' c p1 p2 p3 p4
    have lo : PSD 0.40 0.32 0.68 γ' ((1 - 0 - 0.40 - 0.68) / 2) ((-(0.673 * (1 + 0)) - 0.32 + 0.68) / 2)
        (c + 0.6 * d - 1 + 0.673) :=
      PSD_seg e0 e1 p1 p2 (by ring) (by ring) (by ring) (by rw [ed]; ring)
    have hi : PSD 0.40 0.32 0.68 γ' ((1 - 0 - 0.40 - 0.68) / 2) ((-((0.679 + 0.85 * d) * (1 + 0)) - 0.32 + 0.68) / 2)
        (c + 0.6 * d - 1 + (0.679 + 0.85 * d)) :=
      PSD_seg e0 e1 p3 p4 (by ring) (by ring) (by rw [ed]; ring) (by rw [ed]; ring)
    exact PSD_seg s0 s1 lo hi (by ring) (by ring) (by rw [eJ]; ring) (by rw [eJ]; ring)
  have q0 := at_ (-0.284) (0.4 + 0.32 * 0.284) (corner _ _ _ _ (by norm_num) (by norm_num) (by norm_num))
    (corner _ _ _ _ (by norm_num) (by norm_num) (by norm_num)) (corner _ _ _ _ (by norm_num) (by norm_num) (by norm_num))
    (corner _ _ _ _ (by norm_num) (by norm_num) (by norm_num))
  have q1 := at_ 0 0.4 (corner _ _ _ _ (by norm_num) (by norm_num) (by norm_num))
    (corner _ _ _ _ (by norm_num) (by norm_num) (by norm_num)) (corner _ _ _ _ (by norm_num) (by norm_num) (by norm_num))
    (corner _ _ _ _ (by norm_num) (by norm_num) (by norm_num))
  have q2 := at_ 0.4 0.4 (corner _ _ _ _ (by norm_num) (by norm_num) (by norm_num))
    (corner _ _ _ _ (by norm_num) (by norm_num) (by norm_num)) (corner _ _ _ _ (by norm_num) (by norm_num) (by norm_num))
    (corner _ _ _ _ (by norm_num) (by norm_num) (by norm_num))
  rcases hB with ⟨h, eB⟩ | ⟨h, eB⟩
  · obtain ⟨v, hv⟩ : ∃ v, v = (γ + 0.284) / 0.284 := ⟨_, rfl⟩
    have v0 : 0 ≤ v := by rw [hv]; exact div_nonneg (by linarith only [g0]) (by norm_num)
    have v1 : v ≤ 1 := by rw [hv, div_le_one (by norm_num)]; linarith only [h]
    have eg : γ = -0.284 + 0.284 * v := by rw [hv]; ring
    exact PSD_seg v0 v1 q0 q1 (by rw [eg]; ring) (by ring) (by ring) (by rw [eB, eg]; ring)
  · obtain ⟨v, hv⟩ : ∃ v, v = γ / 0.4 := ⟨_, rfl⟩
    have v0 : 0 ≤ v := by rw [hv]; exact div_nonneg h (by norm_num)
    have v1 : v ≤ 1 := by rw [hv, div_le_one (by norm_num)]; exact g1
    have eg : γ = 0.4 * v := by rw [hv]; ring
    exact PSD_seg v0 v1 q1 q2 (by rw [eg]; ring) (by ring) (by ring) (by rw [eB]; ring)

lemma r4_T2neg {j x γ g : ℝ} (j0 : 0 < j) (j1 : j < 1) (x0 : x ≤ 0) (g0 : 0 ≤ g) (g1 : g < 1) (hg : -g ≤ γ) :
    S2 j / (1 - g / 2) * x ≤ ∑' i : ℕ, hc j (i + 2) * x / (i + 2 + γ) := by
  refine le_trans (mul_le_mul_of_nonpos_right ?_ x0) (T2_neg j0 j1 x0 g0 g1 hg)
  have h2 : 0 < 1 - g / 2 := by linarith
  have h3 : 0 < 1 - g / 3 := by linarith
  have first : hc j 2 / 2 ≤ S2 j := by
    have := (S2_summable j0 j1).le_tsum 0 (fun i _ => by
      have := hc_nonneg j0 j1.le (i+2); positivity)
    simpa [S2] using this
  have := div_le_div_of_nonneg_left (sub_nonneg.2 first) h2 (show 1 - g / 2 ≤ 1 - g / 3 by linarith)
  have e : S2 j / (1 - g / 2) = hc j 2 / 2 / (1 - g / 2) + (S2 j - hc j 2 / 2) / (1 - g / 2) := by ring
  linarith only [this, e]

lemma r4_S2b {j : ℝ} (h1 : 0.25 ≤ j) (h2 : j ≤ 0.45) : 0.68 * j ≤ S2 j ∧ S2 j ≤ 0.98 * j := by
  have j0 : 0 < j := by linarith
  have j1 : j < 1 := by linarith
  have h := S2_bounds j0 j1
  have p : 0 ≤ (j - 0.25) * (0.45 - j) := mul_nonneg (by linarith) (by linarith)
  constructor
  · refine le_trans ?_ h.1
    have : (1 + j) * (1 - j) ^ 2 / (1 - j / 2) ≤ 1 + j - j ^ 2 - (1 - j) * (1 + j / 2) * j - 0.68 * j := by
      rw [div_le_iff₀ (by linarith)]
      nlinarith [mul_nonneg p j0.le, p]
    linarith
  · refine h.2.trans ?_
    have : 1 + j - j ^ 2 - (1 - j) * (1 + j / 2) * j - 0.98 * j ≤ (1 + j) * (1 - j) ^ 2 / (1 - j / 3) := by
      rw [le_div_iff₀ (by linarith)]
      nlinarith [mul_nonneg p j0.le, p]
    linarith

lemma r4_chanA {a d t h : ℝ} (h1 : 0.45 ≤ a) (h2 : a ≤ 0.55) (d0 : 0.1 ≤ d) (d1 : d ≤ 0.2) (et : t = 10 * d - 1)
    (g0 : -0.275 + 0.46 * d ≤ d + h / 2) (g1 : d + h / 2 ≤ 0.5) :
    ∃ ξ : ℝ, (ξ = 0.33 ∧ 0 ≤ h ∨ ξ = 0.77 ∧ h ≤ 0) ∧
      1 - a ^ 2 - Kpar a d 0.44 0.37 0.65 h ≤ a * (0.522 + 0.032 * t - ξ * h) := by
  have a0 : 0 < a := by linarith only [h1]
  have a1 : a < 1 := by linarith only [h2]
  obtain ⟨γ, hγ⟩ : ∃ γ, γ = d + h / 2 := ⟨_, rfl⟩
  obtain ⟨x, hx⟩ : ∃ x, x = h / 2 := ⟨_, rfl⟩
  have eh : h = 2 * x := by rw [hx]; ring
  have eγ : d + x = γ := by rw [hγ, hx]
  rw [← hγ] at g0 g1
  have e1 := hc_one a0.ne'
  have J0 : 0.573 ≤ hc a 1 / a := by rw [e1]; nlinarith only [pow_le_pow_left₀ a0.le h2 2, h2]
  have J1 : hc a 1 / a ≤ 0.674 := by
    rw [e1]; nlinarith only [pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 0.45) h1 2, h1]
  have D : 0 < 0.44 * (1 - γ) * (0.37 * (1 + γ)) - (0.65 * γ) ^ 2 := by
    have l : -0.229 ≤ γ := by linarith only [g0, d0]
    nlinarith only [mul_nonneg (sub_nonneg.2 l) (sub_nonneg.2 g1), l, g1]
  obtain ⟨B, hB, eB⟩ : ∃ B, (γ ≤ d ∧ B = 0.49 + 0.32 * d + 0.4 * (d - γ) ∨ d ≤ γ ∧ B = 0.49 + 0.32 * d) ∧
      (x ≤ 0 ∧ B = 0.522 + 0.032 * t - 0.4 * x ∨ 0 ≤ x ∧ B = 0.522 + 0.032 * t) := by
    rcases le_total x 0 with h | h
    · refine ⟨_, Or.inl ⟨by linarith only [h, eγ], rfl⟩, Or.inl ⟨h, ?_⟩⟩
      rw [← eγ, et]; ring
    · refine ⟨_, Or.inr ⟨by linarith only [h, eγ], rfl⟩, Or.inr ⟨h, ?_⟩⟩
      rw [et]; ring
  have hl : loss a d γ 0.44 0.37 0.65 ≤ B - 1 + hc a 1 / a := loss_le D (r4_lossA J0 J1 d0 d1 g0 g1 hB)
  have m := mul_le_mul_of_nonneg_left hl a0.le
  have e : 1 - a ^ 2 - Kpar a d 0.44 0.37 0.65 h = a * (1 - hc a 1 / a + loss a d γ 0.44 0.37 0.65)
      - ∑' i : ℕ, hc a (i + 2) * x / (i + 2 + γ) := by
    have es : (∑' i : ℕ, hc a (i + 2) * (h / 2) / (i + 2 + d + h / 2)) = ∑' i : ℕ, hc a (i + 2) * x / (i + 2 + γ) :=
      tsum_congr fun i => by rw [← hx, ← eγ, add_assoc ((i:ℝ) + 2)]
    unfold Kpar
    rw [es, ← hγ]; ring
  rw [e]
  have T := r3_T2a h1 h2
  rcases eB with ⟨x0, eB⟩ | ⟨x0, eB⟩
  · refine ⟨0.77, Or.inr ⟨rfl, by linarith only [eh, x0]⟩, ?_⟩
    have t' := r4_T2neg (j := a) (x := x) (γ := γ) (g := 0.229) a0 a1 x0 (by norm_num) (by norm_num)
      (by linarith only [g0, d0])
    have c : S2 a / (1 - 0.229 / 2) ≤ a * 1.13 := by
      rw [div_le_iff₀ (by norm_num)]; linarith only [T.2, a0]
    have c' := mul_le_mul_of_nonpos_right c x0
    rw [eh]
    rw [eB] at m
    have := mul_nonpos_of_nonneg_of_nonpos a0.le x0
    linarith only [m, t', c', this]
  · refine ⟨0.33, Or.inl ⟨rfl, by linarith only [eh, x0]⟩, ?_⟩
    have t' := T2_pos (j := a) (x := x) (γ := γ) (g := 0.5) a0 a1 x0 (by norm_num) g1 (by linarith only [g0, d0])
    have c : a * 0.66 ≤ S2 a / (1 + 0.5 / 2) := by
      rw [le_div_iff₀ (by norm_num)]; linarith only [T.1, a0]
    have c' := mul_le_mul_of_nonneg_right c x0
    have e2 : S2 a * x / (1 + 0.5 / 2) = S2 a / (1 + 0.5 / 2) * x := by ring
    rw [eh]
    rw [eB] at m
    linarith only [m, t', c', e2]

lemma r4_chanB {b d t h : ℝ} (hb : 0.25 ≤ b) (hb' : b ≤ 0.45) (d0 : 0.1 ≤ d) (d1 : d ≤ 0.2) (et : t = 10 * d - 1)
    (hbd : 0.45 - d ≤ b) (g0 : -0.284 ≤ h / 2) (g1 : h / 2 ≤ 0.4) :
    ∃ η : ℝ, (η = 0.28 ∨ η = 0.75) ∧ 1 - b ^ 2 - Kpar b 0 0.40 0.32 0.68 h ≤ b * (0.46 + 0.06 * t - η * h) := by
  have a0 : 0 < b := by linarith only [hb]
  have a1 : b < 1 := by linarith only [hb']
  obtain ⟨x, hx⟩ : ∃ x, x = h / 2 := ⟨_, rfl⟩
  have eh : h = 2 * x := by rw [hx]; ring
  rw [← hx] at g0 g1
  have e1 := hc_one a0.ne'
  have J0 : 0.673 ≤ hc b 1 / b := by rw [e1]; nlinarith only [pow_le_pow_left₀ a0.le hb' 2, hb']
  have J1 : hc b 1 / b ≤ 0.679 + 0.85 * d := by
    have l0 : 0 ≤ 0.45 - d := by linarith only [d1]
    rw [e1]
    have p := pow_le_pow_left₀ l0 hbd 2
    have q := sq_nonneg (d - 0.1)
    have e : (0.45 - d) ^ 2 = 0.2025 - 0.9 * d + d ^ 2 := by ring
    have e' : (d - 0.1) ^ 2 = d ^ 2 - 0.2 * d + 0.01 := by ring
    linarith only [p, q, e, e', hbd]
  have D : 0 < 0.40 * (1 - x) * (0.32 * (1 + x)) - (0.68 * x) ^ 2 := by
    nlinarith only [mul_nonneg (sub_nonneg.2 g0) (sub_nonneg.2 g1), g0, g1]
  obtain ⟨B, hB, eB⟩ : ∃ B, (x ≤ 0 ∧ B = 0.4 + 0.6 * d - 0.32 * x ∨ 0 ≤ x ∧ B = 0.4 + 0.6 * d) ∧
      (x ≤ 0 ∧ B = 0.46 + 0.06 * t - 0.32 * x ∨ 0 ≤ x ∧ B = 0.46 + 0.06 * t) := by
    rcases le_total x 0 with h | h
    · exact ⟨_, Or.inl ⟨h, rfl⟩, Or.inl ⟨h, by rw [et]; ring⟩⟩
    · exact ⟨_, Or.inr ⟨h, rfl⟩, Or.inr ⟨h, by rw [et]; ring⟩⟩
  have hl : loss b 0 x 0.40 0.32 0.68 ≤ B - 1 + hc b 1 / b := loss_le D (r4_lossB J0 J1 d0 d1 g0 g1 hB)
  have m := mul_le_mul_of_nonneg_left hl a0.le
  have e : 1 - b ^ 2 - Kpar b 0 0.40 0.32 0.68 h = b * (1 - hc b 1 / b + loss b 0 x 0.40 0.32 0.68)
      - ∑' i : ℕ, hc b (i + 2) * x / (i + 2 + x) := by
    have es : (∑' i : ℕ, hc b (i + 2) * (h / 2) / (i + 2 + 0 + h / 2)) = ∑' i : ℕ, hc b (i + 2) * x / (i + 2 + x) :=
      tsum_congr fun i => by rw [← hx, add_zero]
    unfold Kpar
    rw [es, zero_add, ← hx]; ring
  rw [e]
  have T := r4_S2b hb hb'
  rcases eB with ⟨x0, eB⟩ | ⟨x0, eB⟩
  · refine ⟨0.75, Or.inr rfl, ?_⟩
    have t' := r4_T2neg (j := b) (x := x) (γ := x) (g := 0.284) a0 a1 x0 (by norm_num) (by norm_num) g0
    have c : S2 b / (1 - 0.284 / 2) ≤ b * 1.15 := by
      rw [div_le_iff₀ (by norm_num)]; linarith only [T.2, a0]
    have c' := mul_le_mul_of_nonpos_right c x0
    rw [eh]
    rw [eB] at m
    have := mul_nonpos_of_nonneg_of_nonpos a0.le x0
    linarith only [m, t', c', this]
  · refine ⟨0.28, Or.inl rfl, ?_⟩
    have t' := T2_pos (j := b) (x := x) (γ := x) (g := 0.4) a0 a1 x0 (by norm_num) g1 (by linarith only [x0])
    have c : b * 0.56 ≤ S2 b / (1 + 0.4 / 2) := by
      rw [le_div_iff₀ (by norm_num)]; linarith only [T.1, a0]
    have c' := mul_le_mul_of_nonneg_right c x0
    have e2 : S2 b * x / (1 + 0.4 / 2) = S2 b / (1 + 0.4 / 2) * x := by ring
    rw [eh]
    rw [eB] at m
    linarith only [m, t', c', e2]

/-- `Γ(2-b) ≤ Γ(2-a) e^{.28 d}` -/
lemma r4_Gr {a b d : ℝ} (h1 : 0.45 ≤ a) (h2 : a ≤ 0.55) (ed : d = a - b) (d0 : 0 ≤ d) (d1 : d ≤ 0.2) :
    (1 - 0.28 * d) * Gamma (2 - b) ≤ Gamma (2 - a) := by
  have x0 : (0:ℝ) < 2 - a := by linarith only [h2]
  have eb : 2 - b = 2 - a + d := by rw [ed]; ring
  have h := lG_diff_le x0 d0 7
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add] at h
  push_cast at h
  have L : log (2 - a + 7 + d) ≤ 2.17 := by
    have e : log (8.75:ℝ) ≤ 2.17 := by
      refine log_le_of (by norm_num) 2 0.17 (by norm_num) (by norm_num) rfl (by norm_num)
    exact (log_le_log (by linarith only [h2, d0]) (by linarith only [h1, ed, d0, d1, h2])).trans e
  have T : ∀ i c : ℝ, 0 ≤ i → c = 3.4 + 2 * i → 2 * d / c ≤ 2 * d / (2 * (2 - a + i) + d) := fun i c i0 ec =>
    div_le_div_of_nonneg_left (by linarith only [d0]) (by linarith only [i0, d0, h2]) (by linarith only [ec, h1, ed, d0, d1, h2])
  have t0 := T 0 3.4 le_rfl (by norm_num)
  have t1 := T 1 5.4 (by norm_num) (by norm_num)
  have t2 := T 2 7.4 (by norm_num) (by norm_num)
  have t3 := T 3 9.4 (by norm_num) (by norm_num)
  have t4 := T 4 11.4 (by norm_num) (by norm_num)
  have t5 := T 5 13.4 (by norm_num) (by norm_num)
  have t6 := T 6 15.4 (by norm_num) (by norm_num)
  have dl := mul_le_mul_of_nonneg_left L d0
  have key : lG (2 - a + d) - lG (2 - a) ≤ 0.28 * d := by
    have n : 1.89 * d ≤ 2 * d / 3.4 + 2 * d / 5.4 + 2 * d / 7.4 + 2 * d / 9.4 + 2 * d / 11.4 + 2 * d / 13.4 + 2 * d / 15.4 := by
      ring_nf; linarith only [d0]
    linarith only [h, dl, n, t0, t1, t2, t3, t4, t5, t6]
  have G0 : 0 < Gamma (2 - a) := Gamma_pos_of_pos x0
  have G1 : 0 < Gamma (2 - b) := Gamma_pos_of_pos (by rw [eb]; linarith only [x0, d0])
  have k : Gamma (2 - b) ≤ Gamma (2 - a) * exp (0.28 * d) := by
    rw [← log_le_log_iff G1 (mul_pos G0 (exp_pos _)), log_mul G0.ne' (exp_pos _).ne', log_exp, eb]
    unfold lG at key; linarith only [key]
  have e1 : (1 - 0.28 * d) * exp (0.28 * d) ≤ 1 := by
    have := mul_le_mul_of_nonneg_right (show 1 - 0.28 * d ≤ exp (-(0.28 * d)) by
      linarith only [add_one_le_exp (-(0.28 * d))]) (exp_pos (0.28 * d)).le
    rwa [← exp_add, neg_add_cancel, exp_zero] at this
  refine (mul_le_mul_of_nonneg_left k (by linarith only [d1])).trans ?_
  have := mul_le_mul_of_nonneg_left e1 G0.le
  linarith only [this]

lemma r4_row {a b d t l η B C k Ga Gb : ℝ} (h1 : 0.45 ≤ a) (h2 : a ≤ 0.55) (ed : d = a - b) (d0 : 0.1 ≤ d) (d1 : d ≤ 0.2)
    (et : t = 10 * d - 1) (hη : η = 0.28 ∧ B = 0.72 + 0.134 * t ∧ C = 0.115 - 0.033 * t ∨
      η = 0.75 ∧ B = 0.56 + 0.175 * t ∧ C = 0.31 - 0.09 * t)
    (el : l = 0.46 + 0.06 * t + 0.55 * η) (ek : k = Ga * (η * b) / (Gb * (1 - a ^ 2)))
    (Ga0 : 0.884 ≤ Ga) (Ga1 : Ga ≤ 0.9) (Gb0 : 0.884 ≤ Gb) (Gr : (1 - 0.28 * d) * Gb ≤ Ga) :
    B ≤ Ga * (1 - b ^ 2 - b * l) / (Gb * (1 - a ^ 2)) ∧ C ≤ k ∧ k ≤ 0.5 := by
  have t0 : 0 ≤ t := by linarith only [et, d0]
  have t1 : t ≤ 1 := by linarith only [et, d1]
  have a0 : 0 < a := by linarith only [h1]
  have c1 : 0.6975 ≤ 1 - a ^ 2 := by linarith only [pow_le_pow_left₀ a0.le h2 2]
  have c2 : 1 - a ^ 2 ≤ 0.7975 := by
    linarith only [pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 0.45) h1 2]
  have cap : 0 < 1 - a ^ 2 := by linarith only [c1]
  have Gbp : 0 < Gb := by linarith only [Gb0]
  have eb : b = a - d := by rw [ed]; ring
  have η0 : 0 < η := by rcases hη with ⟨e, -⟩ | ⟨e, -⟩ <;> rw [e] <;> norm_num
  have η1 : η ≤ 0.75 := by rcases hη with ⟨e, -⟩ | ⟨e, -⟩ <;> rw [e] <;> norm_num
  have l1 : 0.6 ≤ l := by rcases hη with ⟨e, -⟩ | ⟨e, -⟩ <;> rw [el, e] <;> linarith only [t0]
  have rr : 1 - 0.28 * d ≤ Ga / Gb := by rw [le_div_iff₀ Gbp]; exact Gr
  have rr2 : Ga / Gb ≤ 1.019 := by rw [div_le_iff₀ Gbp]; linarith only [Gb0, Ga1]
  have r0 : 0 ≤ Ga / Gb := le_trans (by linarith only [d1]) rr
  refine ⟨?_, ?_, ?_⟩
  · obtain ⟨N, hN⟩ : ∃ N, N = d * (1.1 - d) - (0.55 - d) * l := ⟨_, rfl⟩
    have N0 : N ≤ 0 := by
      have := mul_le_mul_of_nonneg_left l1 (show 0 ≤ 0.55 - d by linarith only [d1])
      nlinarith only [this, hN, d0, d1]
    have num : 1 + N / 0.6975 ≤ (1 - b ^ 2 - b * l) / (1 - a ^ 2) := by
      rw [le_div_iff₀ cap]
      have s := mul_nonneg (sub_nonneg.2 h2) (show 0 ≤ l - 2 * d by
        rcases hη with ⟨e, -⟩ | ⟨e, -⟩ <;> rw [el, e] <;> linarith only [t0, d1])
      have q : N / 0.6975 * (1 - a ^ 2) ≤ N := by
        rw [div_mul_eq_mul_div, div_le_iff₀ (by norm_num)]
        exact mul_le_mul_of_nonpos_left c1 N0
      have i : 1 - b ^ 2 - b * l = (1 - a ^ 2) + (d * (2 * a - d) - (a - d) * l) := by rw [eb]; ring
      nlinarith only [s, q, i, hN]
    have n1 : B ≤ (1 - 0.28 * d) * (1 + N / 0.6975) ∧ 0 ≤ 1 + N / 0.6975 := by
      have ed' : d = 0.1 + 0.1 * t := by linarith only [et]
      have t2 : t ^ 2 ≤ t := by nlinarith only [t0, t1]
      have t3 : t ^ 3 ≤ t := (pow_le_pow_of_le_one t0 t1 (by norm_num : 1 ≤ 3)).trans_eq (pow_one t)
      have q1 := sq_nonneg (t - 1)
      have q0 := sq_nonneg t
      have p3 := pow_nonneg t0 3
      rcases hη with ⟨e, eB, -⟩ | ⟨e, eB, -⟩ <;> rw [hN, el, e, ed'] <;> constructor
      all_goals (try rw [eB]); ring_nf; norm_num; linarith only [t0, t1, t2, t3, q0, q1, p3]
    refine n1.1.trans ((mul_le_mul rr num n1.2 r0).trans (le_of_eq ?_))
    rw [div_mul_div_comm]
  · have bl : 0.35 - 0.1 * t ≤ b := by linarith only [eb, et, h1]
    have e : k = Ga / Gb * (η * b / (1 - a ^ 2)) := by rw [ek, div_mul_div_comm]
    have low : η * (0.35 - 0.1 * t) / 0.7975 ≤ η * b / (1 - a ^ 2) :=
      div_le_div₀ (mul_nonneg η0.le (le_trans (by linarith only [t1]) bl))
        (mul_le_mul_of_nonneg_left bl η0.le) cap c2
    have l0 : 0 ≤ η * (0.35 - 0.1 * t) / 0.7975 :=
      div_nonneg (mul_nonneg η0.le (by linarith only [t1])) (by norm_num)
    have rr' : 0.944 ≤ Ga / Gb := le_trans (by linarith only [d1]) rr
    refine le_trans ?_ (e ▸ mul_le_mul rr' low l0 r0)
    have t2 : t ^ 2 ≤ t := by nlinarith only [t0, t1]
    rcases hη with ⟨e, -, eC⟩ | ⟨e, -, eC⟩ <;> rw [e, eC] <;> ring_nf <;> norm_num <;> linarith only [t0, t1, t2, sq_nonneg t]
  · have e : k = Ga / Gb * (η * b / (1 - a ^ 2)) := by rw [ek, div_mul_div_comm]
    have b0 : 0 ≤ b := by linarith only [eb, h1, d1]
    have up : η * b / (1 - a ^ 2) ≤ 0.75 * 0.45 / 0.6975 :=
      div_le_div₀ (by norm_num) (mul_le_mul η1 (by linarith only [eb, h2, d0]) b0 (by norm_num)) (by norm_num) c1
    rw [e]
    exact (mul_le_mul rr2 up (div_nonneg (mul_nonneg η0.le b0) cap.le) (by norm_num)).trans (by norm_num)

/-- the lower bound for the second channel times `τ` -/
lemma r4_Z {R Bη C M g τ w χ κ U Bc cc t dS X : ℝ} (hR : Bη + C * (g + dS) - 0.5 * M ≤ R) (C0 : 0 ≤ C) (dS0 : 0 ≤ dS)
    (BM : 0 ≤ Bη - 0.5 * M) (tau0 : 0 ≤ τ) (M0 : 0 ≤ M) (w0 : 0 ≤ w) (χ0 : 0 ≤ χ) (κ0 : 0 ≤ κ) (U0 : 0 ≤ U)
    (gt : U ≤ g * τ) (tl : w * χ + κ * U ≤ τ) (up : w * χ + κ * U ≤ χ) (B1 : Bc + cc ≤ Bη + C * dS)
    (X1 : X ≤ C + Bη * κ) : (Bc + cc) * χ * w + X * U - 0.5 * M * χ ≤ R * τ := by
  have h1 := mul_le_mul_of_nonneg_right hR tau0
  have h2 := mul_le_mul_of_nonneg_left gt C0
  have h3 := mul_le_mul_of_nonneg_left tl (show 0 ≤ Bη + C * dS - 0.5 * M by linarith only [BM, mul_nonneg C0 dS0])
  have h4 := mul_le_mul_of_nonneg_right B1 (mul_nonneg w0 χ0)
  have h5 := mul_le_mul_of_nonneg_right X1 U0
  have h6 := mul_le_mul_of_nonneg_left up (show 0 ≤ 0.5 * M by linarith only [M0])
  have h7 := mul_nonneg (mul_nonneg (mul_nonneg C0 dS0) κ0) U0
  linarith only [h1, h2, h3, h4, h5, h6, h7]

lemma r4_M {x d S ρ M : ℝ} (ex : x = ρ * (S - d)) (eM : M = d + S - (d * exp x + S / exp x))
    (d0 : 0 ≤ d) (S0 : 0 ≤ S) (ρ0 : 0 ≤ ρ) (k : ρ * (S + d) ≤ 2) :
    M ≤ ρ * (S - d) ^ 2 ∧ ρ * (1 - ρ * (S + d) / 2) * (S - d) ^ 2 ≤ M := by
  have E0 := exp_pos x
  have eS : S / exp x = S * exp (-x) := by rw [exp_neg]; rfl
  rw [eS] at eM
  constructor
  · have a := mul_le_mul_of_nonneg_left (add_one_le_exp x) d0
    have b := mul_le_mul_of_nonneg_left (add_one_le_exp (-x)) S0
    have e : x * (S - d) = ρ * (S - d) ^ 2 := by rw [ex]; ring
    linarith only [eM, a, b, e]
  · obtain ⟨h, hh⟩ : ∃ h, h = x / 2 := ⟨_, rfl⟩
    have e1 : M = (S - d) * sinh x - (S + d) * (cosh x - 1) := by
      rw [eM, sinh_eq, cosh_eq]; ring
    have x2 : x = 2 * h := by rw [hh]; ring
    have e2 : M = 2 * sinh h * ((S - d) * cosh h - (S + d) * sinh h) := by
      rw [e1, x2, sinh_two_mul, cosh_two_mul, cosh_sq]; ring
    -- `tanh y ≤ y` and `y ≤ sinh y`
    have th : ∀ y : ℝ, 0 ≤ y → sinh y ≤ y * cosh y := by
      intro y y0
      rcases lt_or_ge y 1 with y1 | y1
      swap
      · have : sinh y ≤ cosh y := (sinh_lt_cosh y).le
        exact this.trans (le_mul_of_one_le_left (cosh_pos y).le y1)
      have m : 0 < 1 - y := by linarith
      have l := le_log_one_add_of_nonneg (show 0 ≤ 2 * y / (1 - y) from div_nonneg (by linarith) m.le)
      have a1 : 2 * (2 * y / (1 - y)) / (2 * y / (1 - y) + 2) = 2 * y := by
        have := m.ne'
        have e : 2 * y / (1 - y) + 2 = 2 / (1 - y) := by field_simp; ring
        rw [e]; field_simp
      have a2 : 1 + 2 * y / (1 - y) = (1 + y) / (1 - y) := by field_simp; ring
      rw [a1, a2, le_log_iff_exp_le (div_pos (by linarith) m), le_div_iff₀ m, two_mul, exp_add] at l
      have p := exp_pos y
      have i : exp (-y) = (exp y)⁻¹ := exp_neg y
      have k2 : exp y * (1 - y) ≤ exp (-y) * (1 + y) := by
        rw [i, inv_mul_eq_div, le_div_iff₀ p]; linarith only [l]
      rw [sinh_eq, cosh_eq]; linarith only [k2]
    have key : ∀ y : ℝ, 0 ≤ y → ∀ z : ℝ, (S + d) * y ≤ z → 0 ≤ z →
        2 * y * (z - (S + d) * y) ≤ 2 * sinh y * (z * cosh y - (S + d) * sinh y) := by
      intro y y0 z zk z0
      have s1 : y ≤ sinh y := self_le_sinh_iff.2 y0
      have s2 := mul_le_mul_of_nonneg_left (th y y0) (add_nonneg S0 d0)
      have c1 : 1 ≤ cosh y := one_le_cosh y
      have inner : z - (S + d) * y ≤ z * cosh y - (S + d) * sinh y := by
        have := mul_le_mul_of_nonneg_left c1 (sub_nonneg.2 zk)
        linarith only [this, s2]
      exact mul_le_mul (by linarith only [s1]) inner (sub_nonneg.2 zk) (by linarith only [s1, y0])
    have zk : ∀ z : ℝ, 0 ≤ z → (S + d) * (ρ * z / 2) ≤ z := fun z z0 => by
      have := mul_le_mul_of_nonneg_right k z0
      linarith only [this]
    have fin : ∀ z : ℝ, 2 * (ρ * z / 2) * (z - (S + d) * (ρ * z / 2)) = ρ * (1 - ρ * (S + d) / 2) * z ^ 2 := fun z => by ring
    have eh : h = ρ * (S - d) / 2 := by rw [hh, ex]
    rw [e2]
    rcases le_total d S with c | c
    · have z0 : 0 ≤ S - d := sub_nonneg.2 c
      have y0 : 0 ≤ ρ * (S - d) / 2 := div_nonneg (mul_nonneg ρ0 z0) two_pos.le
      have := key _ y0 (S - d) (zk _ z0) z0
      rw [fin, ← eh] at this
      exact this
    · have z0 : 0 ≤ d - S := sub_nonneg.2 c
      have y0 : 0 ≤ ρ * (d - S) / 2 := div_nonneg (mul_nonneg ρ0 z0) two_pos.le
      have := key _ y0 (d - S) (zk _ z0) z0
      rw [fin, show ρ * (d - S) / 2 = -h by rw [eh]; ring, sinh_neg, cosh_neg] at this
      have e : ρ * (1 - ρ * (S + d) / 2) * (d - S) ^ 2 = ρ * (1 - ρ * (S + d) / 2) * (S - d) ^ 2 := by ring
      rw [e] at this
      refine this.trans (le_of_eq ?_)
      ring

lemma r4_Gb {b : ℝ} (b25 : 0.25 ≤ b) (b45 : b ≤ 0.45) : 0.884 ≤ Gamma (2 - b) := by
  obtain ⟨d, hd⟩ : ∃ d, d = 0.5 - b := ⟨_, rfl⟩
  have d0 : 0 ≤ d := by linarith only [hd, b45]
  have d1 : d ≤ 0.25 := by linarith only [hd, b25]
  have h := le_lG_diff (x := 3/2) (by norm_num) d0 12 (by norm_num)
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add] at h
  push_cast at h
  have L : (2.524:ℝ) ≤ log (3/2 + 12 - 1) := by
    have e : log (3/2 + 12 - 1 : ℝ) = 2 * log 2 + log 3 + log (1 + 1/24) := by
      rw [show (3/2 + 12 - 1 : ℝ) = 2 ^ 2 * 3 * (1 + 1/24) by norm_num, log_mul (by norm_num) (by norm_num),
        log_mul (by norm_num) (by norm_num), log_pow]; norm_num
    have l3 : log (3:ℝ) = log 2 + log (1 + 0.5) := by
      rw [← log_mul two_ne_zero (by norm_num)]; norm_num
    have a1 := le_log_one_add_of_nonneg (show (0:ℝ) ≤ 1/24 by norm_num)
    have a2 : log (1.5:ℝ) = 2 * log (sqrt 1.5) := by rw [log_sqrt (by norm_num)]; ring
    have s : (1.2247:ℝ) ≤ sqrt 1.5 := by rw [le_sqrt (by norm_num) (by norm_num)]; norm_num
    have a3 := log_le_log (by norm_num) s
    have a4 := le_log_one_add_of_nonneg (show (0:ℝ) ≤ 0.2247 by norm_num)
    rw [show (1:ℝ) + 0.2247 = 1.2247 by norm_num] at a4
    have n4 : (0.202:ℝ) ≤ 2 * 0.2247 / (0.2247 + 2) := by norm_num
    have n1 : (0.0408:ℝ) ≤ 2 * (1/24) / (1/24 + 2) := by norm_num
    rw [show (1:ℝ) + 0.5 = 1.5 by norm_num] at l3
    have := Real.log_two_gt_d9
    linarith only [e, l3, a1, a2, a3, a4, n4, n1, this]
  have dl := mul_le_mul_of_nonneg_left L d0
  have key : -(0.0013) ≤ lG (3/2 + d) - lG (3/2) := by
    have n : d / (3/2) + d / (3/2 + 1) + d / (3/2 + 2) + d / (3/2 + 3) + d / (3/2 + 4) + d / (3/2 + 5) + d / (3/2 + 6)
        + d / (3/2 + 7) + d / (3/2 + 8) + d / (3/2 + 9) + d / (3/2 + 10) + d / (3/2 + 11) ≤ 2.5289 * d := by
      ring_nf; linarith only [d0]
    ring_nf at h dl n ⊢; linarith only [h, dl, n, d1]
  have G := Gamma32
  have e : (3/2 : ℝ) + d = 2 - b := by rw [hd]; ring
  rw [e] at key
  have g0 : 0 < Gamma (2 - b) := Gamma_pos_of_pos (by linarith only [b45])
  have g1 : 0 < Gamma (3/2) := by linarith only [G.1]
  have k : Gamma (3/2) * exp (-(0.0013)) ≤ Gamma (2 - b) := by
    rw [← log_le_log_iff (mul_pos g1 (exp_pos _)) g0, log_mul g1.ne' (exp_pos _).ne', log_exp]
    unfold lG at key; linarith only [key]
  have E := add_one_le_exp (-(0.0013:ℝ))
  have := mul_le_mul G.1 (show (0.9987:ℝ) ≤ exp (-(0.0013)) by linarith only [E]) (by norm_num) g1.le
  linarith only [this, k]

set_option maxHeartbeats 400000 in
lemma r4_point {a b P Q u w M0 : ℝ} (hb : 0 < b) (hab : b < a) (hs : a + b < 1) (h1 : 0.45 ≤ a) (h2 : a ≤ 0.55)
    (h3 : 0.10 ≤ a - b) (h4 : a - b ≤ 0.20) (A : Adm a b P Q u w M0)
    (ch : let T0 := (1 - a) / ((1 - b) * Gamma (2 - (a - b))) * (1 + (a - b)) * (2 - a) ^ (-((a - b) / (1 - a))) *
        (min (4 ^ a) 2 * Q) ^ ((a - b) / (1 - a))
      T0 ≤ P / Q ∧ T0 * (1 - w) ^ ((1 - b) / (1 - a)) ≤ (1 - u) * (P / Q)) :
    let d := a - b
    let S := (1 - a ^ 2) * Q / Gamma (2 - a)
    let ρ := 0.1 + 0.3 * (10 * d - 1)
    let J := d * exp (ρ * (S - d)) + S / exp (ρ * (S - d))
    let γ := (J + (1 - 2 * ρ * S) * (1 - a - w)) / 2
    (0 < J ∧ J ≤ 0.69 ∧ J ≤ d + S ∧ S ≤ 0.49 ∧ -0.275 ≤ γ ∧ γ ≤ 0.5 ∧ -0.284 ≤ γ - (d + (u - w)) / 2 ∧
      γ - (d + (u - w)) / 2 ≤ 0.4) ∧
    0 < Kpar a d 0.44 0.37 0.65 (2 * γ - 2 * d) * Q / Gamma (2 - a)
      + Kpar b 0 0.40 0.32 0.68 (2 * γ - d - (u - w)) * P / Gamma (2 - b) + d - J + ρ * S * (1 - a - w) := by
  intro d S ρ J γ
  have ed : d = a - b := rfl
  have hS : S = (1 - a ^ 2) * Q / Gamma (2 - a) := rfl
  have eρ : ρ = 0.1 + 0.3 * (10 * d - 1) := rfl
  have eJ : J = d * exp (ρ * (S - d)) + S / exp (ρ * (S - d)) := rfl
  have eγ : γ = (J + (1 - 2 * ρ * S) * (1 - a - w)) / 2 := rfl
  clear_value d S ρ J γ
  have d0 : 0.1 ≤ d := by linarith only [ed, h3]
  have d1 : d ≤ 0.2 := by linarith only [ed, h4]
  obtain ⟨t, et⟩ : ∃ t, t = 10 * d - 1 := ⟨_, rfl⟩
  rw [← et] at eρ
  have t0 : 0 ≤ t := by linarith only [et, d0]
  have t1 : t ≤ 1 := by linarith only [et, d1]
  have ed' : d = 0.1 * (1 + t) := by linarith only [et]
  have r0 : 0.1 ≤ ρ := by linarith only [eρ, t0]
  have r1 : ρ ≤ 0.4 := by linarith only [eρ, t1]
  have a0 : 0 < a := by linarith only [h1]
  obtain ⟨n, hn⟩ : ∃ n, n = 1 - a := ⟨_, rfl⟩
  have n0 : 0.45 ≤ n := by linarith only [hn, h2]
  have n1 : n ≤ 0.55 := by linarith only [hn, h1]
  have np : 0 < n := by linarith only [n0]
  have eb : b = a - d := by linarith only [ed]
  have b25 : 0.25 ≤ b := by linarith only [eb, h1, d1]
  have b45 : b ≤ 0.45 := by linarith only [eb, h2, d0]
  have m0 : 0 < 1 - b := by linarith only [b45]
  have P0 := A.P0
  have Q0 := A.Q0
  have w0 := A.w0
  have wu := A.wu
  have u1 := A.u1
  have w1 : w < 1 := lt_of_le_of_lt wu u1
  have u0 : 0 < u := lt_of_lt_of_le w0 wu
  have Ga0 : 0.884 ≤ Gamma (2 - a) := Gamma_ge (by linarith only [h2]) (by linarith only [h1])
  have Ga1 : Gamma (2 - a) ≤ 0.9 := Gamma_le90 (by linarith only [h2]) (by linarith only [h1])
  have Gap : 0 < Gamma (2 - a) := by linarith only [Ga0]
  have Gb0 : 0.884 ≤ Gamma (2 - b) := r4_Gb b25 b45
  have Gbp : 0 < Gamma (2 - b) := by linarith only [Gb0]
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
  -- the slow exponential
  obtain ⟨x, hx⟩ : ∃ x, x = ρ * (S - d) := ⟨_, rfl⟩
  rw [← hx] at eJ
  obtain ⟨M, eM⟩ : ∃ M, M = d + S - J := ⟨_, rfl⟩
  have rSd : ρ * (S + d) ≤ 2 := by
    have := mul_le_mul r1 (show S + d ≤ 0.69 by linarith only [S49, d1]) (by linarith only [S0, d0]) (by norm_num)
    linarith only [this]
  have MB := r4_M (M := M) hx (by rw [eM, eJ]) (by linarith only [d0]) S0.le (by linarith only [r0]) rSd
  have M0 : 0 ≤ M := le_trans (mul_nonneg (mul_nonneg (by linarith only [r0]) (by linarith only [rSd]))
    (sq_nonneg _)) MB.2
  have Sd2 : (S - d) ^ 2 ≤ 0.16 := by
    have := pow_le_pow_left₀ (abs_nonneg (S - d)) (show |S - d| ≤ 0.39 by
      rw [abs_le]; constructor <;> linarith only [S49, d0, d1, S0]) 2
    rw [sq_abs] at this; linarith only [this]
  have M1 : M ≤ 0.1 := by
    have := mul_le_mul r1 Sd2 (sq_nonneg _) (by norm_num)
    linarith only [MB.1, this]
  have Jp : 0 < J := by
    rw [eJ]; exact add_pos (mul_pos (by linarith only [d0]) (exp_pos _)) (div_pos S0 (exp_pos _))
  have Jlow : 0.92 * d + 0.85 * S ≤ J := by
    have key : ρ * (S - d) ^ 2 ≤ 0.08 * d + 0.15 * S := by
      have rd : ρ * d ≤ 0.08 := (mul_le_mul r1 d1 (by linarith only [d0]) (by norm_num)).trans (by norm_num)
      rcases le_total d S with c | c
      · have z : ρ * (S - d) ≤ 0.156 :=
          (mul_le_mul r1 (show S - d ≤ 0.39 by linarith only [S49, d0]) (sub_nonneg.2 c) (by norm_num)).trans (by norm_num)
        have := mul_le_mul_of_nonneg_right z (sub_nonneg.2 c)
        linarith only [this, d0, S49]
      · have z : (S - d) ^ 2 ≤ d * (d - S) := by
          have := mul_nonneg S0.le (sub_nonneg.2 c); nlinarith only [this]
        have := mul_le_mul_of_nonneg_left z (show 0 ≤ ρ by linarith only [r0])
        have := mul_le_mul_of_nonneg_right rd (sub_nonneg.2 c)
        linarith only [this, ‹ρ * (S - d) ^ 2 ≤ ρ * (d * (d - S))›, S0]
    linarith only [MB.1, key, eM]
  have JS : J ≤ d + S := by linarith only [eM, M0]
  have rS : ρ * S ≤ 0.196 := (mul_le_mul r1 S49.le S0.le (by norm_num)).trans (by norm_num)
  have rS0 : 0 ≤ ρ * S := mul_nonneg (by linarith only [r0]) S0.le
  have k1 : 0 ≤ 1 - 2 * ρ * S := by linarith only [rS]
  have k2 : 1 - 2 * ρ * S ≤ 1 := by linarith only [rS0]
  have nw : -0.55 ≤ n - w := by linarith only [w1, n0]
  have pw : -(0.55 * (1 - 2 * ρ * S)) ≤ (1 - 2 * ρ * S) * (n - w) := by
    have := mul_le_mul_of_nonneg_left nw k1; linarith only [this]
  rw [← hn] at eγ ⊢
  have glow : -0.275 + 0.46 * d ≤ γ := by linarith only [eγ, pw, Jlow, rS0, S0]
  -- lower bound for `w`
  have wlow : n < w ∨ (1 - 2 * ρ * S) * (n - w) + S ≤ n + 0.22 := by
    rcases lt_or_ge n w with c | c
    · exact Or.inl c
    refine Or.inr ?_
    have T0low : n / (1 - b) * (L * Q) ^ (d / n) ≤ (1 - a) / ((1 - b) * Gamma (2 - d)) * (1 + d) * (2 - a) ^ (-(d / n)) *
        (L * Q) ^ (d / n) := by
      refine mul_le_mul_of_nonneg_right ?_ (rpow_nonneg LQ0.le _)
      rw [← hn, show 2 - a = 1 + n by rw [hn]; ring]
      have G1 : Gamma (2 - d) ≤ 1 := Gamma_le_one (by linarith only [d1]) (by linarith only [d0])
      have G0 : 0 < Gamma (2 - d) := Gamma_pos_of_pos (by linarith only [d1])
      have p : 0 < (1 + n) ^ (d / n) := rpow_pos_of_pos (by linarith only [np]) _
      have b1 := rpow_one_add_le_one_add_mul_self (s := n) (by linarith only [np])
        (div_nonneg (by linarith only [d0]) np.le) ((div_le_one np).2 (by linarith only [d1, n0]))
      rw [div_mul_cancel₀ _ np.ne'] at b1
      have B : 1 ≤ (1 + d) * (1 + n) ^ (-(d / n)) := by
        rw [rpow_neg (by linarith only [np]), ← div_eq_mul_inv, le_div_iff₀ p, one_mul]; exact b1
      have A' : n / (1 - b) ≤ n / ((1 - b) * Gamma (2 - d)) :=
        div_le_div_of_nonneg_left np.le (mul_pos m0 G0) (mul_le_of_le_one_right m0.le G1)
      have := mul_le_mul A' B zero_le_one (div_nonneg np.le (mul_nonneg m0.le G0.le))
      linarith only [this]
    have ch1 := ch.1
    rw [← ed, ← hL, ← hn] at ch1
    rw [← hn] at T0low
    have W := r3_wlow (b := b) (d := d) (n := n) (L := L) (Q := Q) (P := P) (w := w) (c := 1) hb
      (by linarith only [d0]) np m0 (by linarith only [ed, hn]) L0 Q0 P0 w0 A.Pw T0low ch1 one_pos (by
        have l2 := Real.log_two_gt_d9
        have lL : 0.62 ≤ log L := r3_log186.trans (log_le_log (by norm_num) L186)
        have dn : d / n ≤ 4/9 := by rw [div_le_iff₀ np]; linarith only [d1, n0]
        have dn0 : 0 ≤ d / n := div_nonneg (by linarith only [d0]) np.le
        have q := mul_le_mul_of_nonneg_left (show -0.38 ≤ log L - 1 by linarith only [lL]) dn0
        have b2 := mul_le_mul_of_nonneg_right b25 (show 0 ≤ log 2 by linarith only [l2])
        rw [log_one, mul_zero]; linarith only [q, b2, l2, dn])
    rw [one_mul] at W
    have Q1 : Q ≤ 1 := by linarith only [Q54]
    have W2 : Q ^ ((20:ℝ)/9) ≤ w := le_trans (rpow_le_rpow_of_exponent_ge Q0 Q1
      (by rw [div_le_iff₀ np]; linarith only [n0])) W
    have tn : 0.82173 * Q - 0.902 * Q ^ ((20:ℝ)/9) ≤ 0.218 := by
      have z0 : 0 ≤ Q ^ ((20:ℝ)/9) := rpow_nonneg Q0.le _
      have c9 : (0.1975:ℝ) ≤ 0.482 ^ ((20:ℝ)/9) := by
        refine le_of_pow_le_pow_left₀ (n := 9) (by norm_num) (rpow_nonneg (by norm_num) _) ?_
        rw [← rpow_natCast (_ ^ _) 9, ← rpow_mul (by norm_num),
          show (20:ℝ)/9 * ((9:ℕ):ℝ) = ((20:ℕ):ℝ) by norm_num, rpow_natCast]
        norm_num
      have b1 := one_add_mul_self_le_rpow_one_add (s := Q / 0.482 - 1) (by
        have : 0 ≤ Q / 0.482 := div_nonneg Q0.le (by norm_num)
        linarith only [this]) (p := 20/9) (by norm_num)
      rw [add_sub_cancel, div_rpow Q0.le (by norm_num),
        le_div_iff₀ (rpow_pos_of_pos (by norm_num) _)] at b1
      rcases le_or_gt Q 0.2652 with q | q
      · linarith only [q, z0]
      have e : 1 + 20 / 9 * (Q / 0.482 - 1) = 20 / 9 / 0.482 * Q - 11 / 9 := by ring
      have pos : 0 ≤ 20 / 9 / 0.482 * Q - 11 / 9 := by ring_nf; linarith only [q]
      rw [e] at b1
      have := (mul_le_mul_of_nonneg_left c9 pos).trans b1
      ring_nf at this ⊢; linarith only [this, Q0, Q54]
    have p1 := mul_le_mul_of_nonneg_right (show 1 - 2 * ρ * S ≤ 1 - 0.2 * S by
      have := mul_le_mul_of_nonneg_right r0 S0.le; linarith only [this]) (sub_nonneg.2 c)
    have p2 := mul_le_mul_of_nonneg_left (show 0.09 ≤ 0.2 * n by linarith only [n0]) S0.le
    have p3 := mul_le_mul_of_nonneg_right (show 0.902 ≤ 1 - 0.2 * S by linarith only [S49]) w0.le
    linarith only [p1, p2, p3, S903, tn, W2]
  have gup : γ ≤ 0.5 ∧ γ - (d + (u - w)) / 2 ≤ 0.4 := by
    have uw : 0 ≤ u - w := by linarith only [wu]
    rcases wlow with c | c
    · have := mul_nonpos_of_nonneg_of_nonpos k1 (show n - w ≤ 0 by linarith only [c])
      constructor <;> linarith only [eγ, this, JS, S49, d1, d0, uw]
    · constructor <;> linarith only [eγ, c, JS, S49, d1, d0, uw, n1]
  have gblow : -0.284 ≤ γ - (d + (u - w)) / 2 := by
    have e : (1 - 2 * ρ * S) * (n - w) = n - w - 2 * (ρ * S) * n + 2 * (ρ * S) * w := by ring
    have p1 := mul_nonneg rS0 w0.le
    have p2 := mul_le_mul_of_nonneg_left (show 2 * ρ * n ≤ 0.44 by
      have := mul_le_mul r1 n1 np.le (by norm_num); linarith only [this]) S0.le
    linarith only [eγ, e, p1, p2, Jlow, S0, u1, d1, n0]
  have J69 : J ≤ 0.69 := by linarith only [JS, S49, d1]
  refine ⟨⟨Jp, J69, JS, S49.le, by linarith only [glow, d0], gup.1, gblow, gup.2⟩, ?_⟩
  obtain ⟨g, hg⟩ : ∃ g, g = 1 - u := ⟨_, rfl⟩
  have g0 : 0 < g := by linarith only [hg, u1]
  obtain ⟨E, hE⟩ : ∃ E, E = g + (1 - 1.1 * ρ) * S := ⟨_, rfl⟩
  have r11 : 0 ≤ 1 - 1.1 * ρ := by linarith only [r1]
  have E0 : 0 ≤ E := by rw [hE]; exact add_nonneg g0.le (mul_nonneg r11 S0.le)
  obtain ⟨ha', hha⟩ : ∃ x, x = 2 * γ - 2 * d := ⟨_, rfl⟩
  obtain ⟨hb', hhb⟩ : ∃ x, x = 2 * γ - d - (u - w) := ⟨_, rfl⟩
  rw [← hha, ← hhb]
  have eha : d + ha' / 2 = γ := by rw [hha]; ring
  have ehb : hb' / 2 = γ - (d + (u - w)) / 2 := by rw [hhb]; ring
  obtain ⟨ξ, hξ, CA⟩ := r4_chanA (d := d) (t := t) (h := ha') h1 h2 d0 d1 et (by rw [eha]; exact glow)
    (by rw [eha]; exact gup.1)
  obtain ⟨η, hη, CB⟩ := r4_chanB (b := b) (d := d) (t := t) (h := hb') b25 b45 d0 d1 et (by linarith only [eb, h1])
    (by rw [ehb]; exact gblow) (by rw [ehb]; exact gup.2)
  obtain ⟨Ka, hKa⟩ : ∃ x, x = Kpar a d 0.44 0.37 0.65 ha' := ⟨_, rfl⟩
  obtain ⟨Kb, hKb⟩ : ∃ x, x = Kpar b 0 0.40 0.32 0.68 hb' := ⟨_, rfl⟩
  rw [← hKa] at CA ⊢
  rw [← hKb] at CB ⊢
  have ξv : ξ = 0.33 ∨ ξ = 0.77 := by rcases hξ with h | h; exacts [Or.inl h.1, Or.inr h.1]
  obtain ⟨D, hD⟩ : ∃ x, x = 0.789 * ξ := ⟨_, rfl⟩
  have D0 : 0.26037 ≤ D := by rcases ξv with e | e <;> rw [hD, e] <;> norm_num
  have D1 : D ≤ 0.60753 := by rcases ξv with e | e <;> rw [hD, e] <;> norm_num
  have Dv : D = 0.26037 ∨ D = 0.60753 := by
    rcases ξv with e | e
    · exact Or.inl (by rw [hD, e]; norm_num)
    · exact Or.inr (by rw [hD, e]; norm_num)
  obtain ⟨Y, hY⟩ : ∃ x, x = 0.789 * (0.522 + 0.032 * t) - 0.45 * ρ - D * (0.45 - d) := ⟨_, rfl⟩
  have Yb : Y ≤ 0.276 - 0.083 * t := by
    have := mul_le_mul_of_nonneg_right D0 (show 0 ≤ 0.45 - d by linarith only [d1])
    linarith only [this, hY, eρ, ed', t0]
  -- first channel
  have eh : ha' = S * (1 - 2 * ρ * n) - d + n - M - (1 - 2 * ρ * S) * w := by
    rw [hha, eγ, eM]; ring
  obtain ⟨hlo, hhlo⟩ : ∃ x, x = 0.45 - d + (1 - 1.1 * ρ) * S - (1 - 2 * ρ * S) * w - M := ⟨_, rfl⟩
  have le_h : hlo ≤ ha' := by
    have := mul_le_mul_of_nonneg_left (show 1 - 1.1 * ρ ≤ 1 - 2 * ρ * n by
      have := mul_le_mul_of_nonneg_left n1 (show 0 ≤ 2 * ρ by linarith only [r0])
      linarith only [this]) S0.le
    linarith only [this, eh, hhlo, n0]
  have X0 : 0 ≤ 0.522 + 0.032 * t - ξ * hlo := by
    rcases hξ with ⟨e, -⟩ | ⟨e, c⟩
    · have : hlo ≤ 0.84 := by
        have s := mul_le_mul_of_nonneg_right (show 1 - 1.1 * ρ ≤ 1 by linarith only [r0]) S0.le
        have := mul_nonneg k1 w0.le
        linarith only [hhlo, s, this, S49, d0, M0]
      rw [e]; linarith only [this, t0]
    · rw [e]; linarith only [le_h, c, t0]
  have LA : (1 - a ^ 2 - Ka) / (1 - a ^ 2) ≤ Y + 0.45 * ρ - D * (1 - 1.1 * ρ) * S + D * (1 - 2 * ρ * S) * w + D * M := by
    have ξ0 : 0 ≤ ξ := by rcases ξv with e | e <;> rw [e] <;> norm_num
    have m := mul_le_mul_of_nonneg_left le_h ξ0
    have c1 : 1 - a ^ 2 - Ka ≤ a * (0.522 + 0.032 * t - ξ * hlo) :=
      CA.trans (mul_le_mul_of_nonneg_left (by linarith only [m]) a0.le)
    have aA : a ≤ 0.789 * (1 - a ^ 2) := by
      nlinarith only [mul_le_mul_of_nonneg_left h2 a0.le, h2]
    have c2 := mul_le_mul_of_nonneg_right aA X0
    rw [div_le_iff₀ cap]
    refine le_trans (c1.trans c2) (le_of_eq ?_)
    rw [hY, hD, hhlo]; ring
  -- second channel
  obtain ⟨Bη, C, hrow⟩ : ∃ B C : ℝ, η = 0.28 ∧ B = 0.72 + 0.134 * t ∧ C = 0.115 - 0.033 * t ∨
      η = 0.75 ∧ B = 0.56 + 0.175 * t ∧ C = 0.31 - 0.09 * t := by
    rcases hη with e | e
    · exact ⟨_, _, Or.inl ⟨e, rfl, rfl⟩⟩
    · exact ⟨_, _, Or.inr ⟨e, rfl, rfl⟩⟩
  obtain ⟨l, hl⟩ : ∃ x, x = 0.46 + 0.06 * t + 0.55 * η := ⟨_, rfl⟩
  obtain ⟨k, hk⟩ : ∃ x, x = Gamma (2 - a) * (η * b) / (Gamma (2 - b) * (1 - a ^ 2)) := ⟨_, rfl⟩
  have Gr := r4_Gr h1 h2 ed (by linarith only [d0]) d1
  have row := r4_row h1 h2 ed d0 d1 et hrow hl hk Ga0 Ga1 Gb0 Gr
  have η0 : 0 ≤ η := by rcases hη with e | e <;> rw [e] <;> norm_num
  have hbl : -0.55 + E - M ≤ hb' := by
    have e : hb' = S * (1 - 2 * ρ * n) - M + n - u + 2 * (ρ * S) * w := by
      rw [hhb, eγ, eM]; ring
    have := mul_le_mul_of_nonneg_left (show 1 - 1.1 * ρ ≤ 1 - 2 * ρ * n by
      have := mul_le_mul_of_nonneg_left n1 (show 0 ≤ 2 * ρ by linarith only [r0])
      linarith only [this]) S0.le
    have := mul_nonneg rS0 w0.le
    linarith only [e, hE, hg, this, ‹S * (1 - 1.1 * ρ) ≤ S * (1 - 2 * ρ * n)›, n0]
  obtain ⟨R, hR⟩ : ∃ x, x = Gamma (2 - a) * Kb / (Gamma (2 - b) * (1 - a ^ 2)) := ⟨_, rfl⟩
  have Rlow : Bη + C * E - 0.5 * M ≤ R := by
    have m := mul_le_mul_of_nonneg_left hbl (mul_nonneg η0 hb.le)
    have Kbl : (1 - b ^ 2 - b * l) + η * b * (E - M) ≤ Kb := by
      have e : (1 - b ^ 2 - b * l) + η * b * (E - M)
          = 1 - b ^ 2 - b * (0.46 + 0.06 * t) + η * b * (-0.55 + E - M) := by rw [hl]; ring
      linarith only [CB, m, e]
    have GG : 0 ≤ Gamma (2 - a) / (Gamma (2 - b) * (1 - a ^ 2)) := div_nonneg Gap.le (mul_nonneg Gbp.le cap.le)
    have m2 := mul_le_mul_of_nonneg_left Kbl GG
    have e1 : Gamma (2 - a) / (Gamma (2 - b) * (1 - a ^ 2)) * Kb = R := by rw [hR]; ring
    have e2 : Gamma (2 - a) / (Gamma (2 - b) * (1 - a ^ 2)) * ((1 - b ^ 2 - b * l) + η * b * (E - M))
        = Gamma (2 - a) * (1 - b ^ 2 - b * l) / (Gamma (2 - b) * (1 - a ^ 2)) + k * (E - M) := by rw [hk]; ring
    have s1 := mul_le_mul_of_nonneg_right row.2.1 E0
    have s2 := mul_le_mul_of_nonneg_right row.2.2 M0
    linarith only [m2, e1, e2, row.1, s1, s2]
  -- the two tilted bounds
  obtain ⟨lam, hlam⟩ : ∃ x, x = d / 0.45 := ⟨_, rfl⟩
  have lam0 : 0 < lam := by rw [hlam]; exact div_pos (by linarith only [d0]) (by norm_num)
  have lam1 : lam ≤ 4/9 := by rw [hlam, div_le_iff₀ (by norm_num)]; linarith only [d1]
  have p0 : 0 < 1 + lam := by linarith only [lam0]
  have dn : d / n ≤ lam := by
    rw [hlam]; exact div_le_div_of_nonneg_left (by linarith only [d0]) (by norm_num) n0
  have mn : (1 - b) / n = 1 + d / n := by
    have e : 1 - b = n + d := by linarith only [eb, hn]
    rw [e, add_div, div_self np.ne']
  obtain ⟨T, hT⟩ : ∃ x, x = exp (0.24 * d) * ((2 * S) ^ lam / (1 + lam)) := ⟨_, rfl⟩
  have T_0 : 0 ≤ T := by
    rw [hT]; exact mul_nonneg (exp_pos _).le (div_nonneg (rpow_nonneg (by linarith only [S0]) _) p0.le)
  have mw : 0 < 1 - w := by linarith only [w1]
  obtain ⟨V, hV⟩ : ∃ x, x = (1 - w) ^ (1 + lam) := ⟨_, rfl⟩
  have V0 : 0 ≤ V := by rw [hV]; exact rpow_nonneg mw.le _
  have V1 : V ≤ 1 - w := by
    rw [hV]
    have := rpow_le_rpow_of_exponent_ge mw (show 1 - w ≤ 1 by linarith only [w0]) (show (1:ℝ) ≤ 1 + lam by linarith only [lam0])
    rwa [rpow_one] at this
  have gtau : T * V ≤ g * (P / Q) := by
    have ch2 := ch.2
    rw [← ed, ← hL, ← hn] at ch2
    have G1 : Gamma (2 - d) ≤ exp (-(0.24 * d)) := by
      have h := lG_conv.2 (show (3/2:ℝ) ∈ Ioi 0 by norm_num) (show (2:ℝ) ∈ Ioi 0 by norm_num)
        (show (0:ℝ) ≤ 2 * d by linarith only [d0]) (show (0:ℝ) ≤ 1 - 2 * d by linarith only [d1]) (by ring)
      simp only [smul_eq_mul] at h
      have l2 : lG 2 = 0 := by rw [lG, Gamma_two, log_one]
      have l32 : lG (3/2) ≤ -0.12 := by
        have G := Gamma32
        unfold lG
        rw [log_le_iff_le_exp (by linarith only [G.1])]
        refine G.2.trans ?_
        have h1 := pow_le_pow_left₀ (show (0:ℝ) ≤ 0.99 by norm_num)
          (show (0.99:ℝ) ≤ exp (-0.01) by linarith only [add_one_le_exp (-(0.01:ℝ))]) 12
        rw [← exp_nat_mul] at h1
        refine le_trans (by norm_num) (h1.trans (le_of_eq ?_))
        norm_num
      rw [show 2 * d * (3/2) + (1 - 2 * d) * 2 = 2 - d by ring, l2, mul_zero, add_zero] at h
      have m := mul_le_mul_of_nonneg_left l32 (show 0 ≤ 2 * d by linarith only [d0])
      have G0 : 0 < Gamma (2 - d) := Gamma_pos_of_pos (by linarith only [d1])
      rw [← log_le_log_iff G0 (exp_pos _), log_exp]
      unfold lG at h m; linarith only [h, m]
    have G0 : 0 < Gamma (2 - d) := Gamma_pos_of_pos (by linarith only [d1])
    have np1 : 0 < (1 + n) ^ (d / n) := rpow_pos_of_pos (by linarith only [np]) _
    have b1 := rpow_one_add_le_one_add_mul_self (s := n) (by linarith only [np])
      (div_nonneg (by linarith only [d0]) np.le) ((div_le_one np).2 (by linarith only [d1, n0]))
    rw [div_mul_cancel₀ _ np.ne'] at b1
    have B : 1 ≤ (1 + d) * (1 + n) ^ (-(d / n)) := by
      rw [rpow_neg (by linarith only [np]), ← div_eq_mul_inv, le_div_iff₀ np1, one_mul]; exact b1
    have A1 : exp (0.24 * d) / (1 + lam) ≤ n / ((1 - b) * Gamma (2 - d)) := by
      rw [div_le_div_iff₀ p0 (mul_pos m0 G0)]
      have e1 : exp (0.24 * d) * Gamma (2 - d) ≤ 1 := by
        have := mul_le_mul_of_nonneg_left G1 (exp_pos (0.24 * d)).le
        rwa [← exp_add, add_neg_cancel, exp_zero] at this
      have e2 : 1 - b ≤ n * (1 + lam) := by
        have := (div_le_iff₀ np).1 dn
        linarith only [this, eb, hn]
      have := mul_le_mul e2 e1 (mul_nonneg (exp_pos _).le G0.le) (mul_nonneg np.le p0.le)
      linarith only [this]
    have k2 : (2 * S) ^ lam ≤ (L * Q) ^ (d / n) :=
      (rpow_le_rpow (by linarith only [S0]) SLQ lam0.le).trans (rpow_le_rpow_of_exponent_ge LQ0 LQ dn)
    have TT : T ≤ n / ((1 - b) * Gamma (2 - d)) * (1 + d) * (2 - a) ^ (-(d / n)) * (L * Q) ^ (d / n) := by
      rw [show 2 - a = 1 + n by rw [hn]; ring]
      have A2 := mul_le_mul A1 B zero_le_one (div_nonneg np.le (mul_nonneg m0.le G0.le))
      have := mul_le_mul A2 k2 (rpow_nonneg (by linarith only [S0]) _)
        (le_trans (mul_nonneg (div_nonneg (exp_pos _).le p0.le) zero_le_one) A2)
      rw [hT]; exact le_trans (le_of_eq (by ring)) (this.trans (le_of_eq (by ring)))
    have pw : V ≤ (1 - w) ^ ((1 - b) / n) := by
      rw [hV]; exact rpow_le_rpow_of_exponent_ge mw (by linarith only [w0]) (by rw [mn]; linarith only [dn])
    rw [hg]
    refine le_trans (mul_le_mul TT pw V0 (le_trans T_0 TT)) ch2
  have tau0 : 0 < P / Q := div_pos P0 Q0
  obtain ⟨χ, hχ⟩ : ∃ x, x = (0.775 / S) ^ (d / 0.55) := ⟨_, rfl⟩
  have q1 : 1 ≤ 0.775 / S := by rw [le_div_iff₀ S0]; linarith only [S49]
  have χ1 : 1 ≤ χ := by rw [hχ]; exact one_le_rpow q1 (div_nonneg (by linarith only [d0]) (by norm_num))
  have κ0 : 0 ≤ 1 - lam := by linarith only [lam1]
  have tl : w * χ + (1 - lam) * (T * V) ≤ P / Q := by
    have y0 : 0 < Q ^ (d / a) := rpow_pos_of_pos Q0 _
    have ba0 : 0 ≤ b / a := div_nonneg hb.le a0.le
    have ba1 : b / a ≤ 1 := (div_le_one a0).2 hab.le
    have bal : 1 - lam ≤ b / a := by
      have e : b / a = 1 - d / a := by
        have := a0.ne'
        rw [ed]; field_simp; ring
      rw [e, hlam]
      have := div_le_div_of_nonneg_left (show 0 ≤ d by linarith only [d0]) (by norm_num : (0:ℝ) < 0.45) h1
      linarith only [this]
    have bern : u ^ (b / a) ≤ 1 - b / a * g := by
      have h := rpow_one_add_le_one_add_mul_self (s := -g) (by linarith only [hg, u0]) ba0 ba1
      rw [show 1 + -g = u by rw [hg]; ring] at h
      linarith only [h]
    have Qb : Q ^ (b / a) = Q / Q ^ (d / a) := by
      have e : b / a = 1 - d / a := by
        have := a0.ne'
        rw [ed]; field_simp; ring
      rw [e, rpow_sub Q0, rpow_one]
    have h := A.wP
    rw [div_rpow u0.le Q0.le, Qb, ← mul_div_assoc, le_div_iff₀ (div_pos Q0 y0)] at h
    have h' := h.trans (mul_le_mul_of_nonneg_left bern P0.le)
    have k3 : w / Q ^ (d / a) ≤ P / Q * (1 - b / a * g) := by
      rw [div_mul_eq_mul_div, le_div_iff₀ Q0]
      exact le_trans (le_of_eq (by ring)) h'
    have χy : χ ≤ 1 / Q ^ (d / a) := by
      have e : 1 / Q ^ (d / a) = (1 / Q) ^ (d / a) := by rw [one_div, one_div, inv_rpow Q0.le]
      rw [e, hχ]
      have q2 : 0.775 / S ≤ 1 / Q := by
        rw [div_le_div_iff₀ S0 Q0]; linarith only [S775]
      refine (rpow_le_rpow (le_trans zero_le_one q1) q2 (div_nonneg (by linarith only [d0]) (by norm_num))).trans ?_
      exact rpow_le_rpow_of_exponent_le (q1.trans q2) (div_le_div_of_nonneg_left (by linarith only [d0]) a0 h2)
    have k4 := mul_le_mul_of_nonneg_left χy w0.le
    rw [mul_one_div] at k4
    have k5 := (mul_le_mul_of_nonneg_right bal (mul_nonneg T_0 V0)).trans (mul_le_mul_of_nonneg_left gtau ba0)
    have e : P / Q * (1 - b / a * g) = P / Q - b / a * (g * (P / Q)) := by ring
    linarith only [k3, k4, k5, e]
  have T1 : T ≤ 1 := by
    have s1 : (2 * S) ^ lam ≤ 1 := rpow_le_one (by linarith only [S0]) (by linarith only [S49]) lam0.le
    have s2 : exp (0.24 * d) ≤ 1.06 := by
      refine le_trans (exp_le_exp.2 (show 0.24 * d ≤ 0.048 by linarith only [d1])) ?_
      have h := add_one_le_exp (-(0.048:ℝ))
      rw [exp_neg] at h
      have p := exp_pos (0.048:ℝ)
      have := mul_le_mul_of_nonneg_right h p.le
      rw [inv_mul_cancel₀ p.ne'] at this
      nlinarith only [this]
    rw [hT, mul_div_assoc', div_le_one p0]
    have := mul_le_mul s2 s1 (rpow_nonneg (by linarith only [S0]) _) (by norm_num)
    have l2 : 0.2 ≤ lam := by rw [hlam, le_div_iff₀ (by norm_num)]; linarith only [d0]
    linarith only [this, l2]
  have up : w * χ + (1 - lam) * (T * V) ≤ χ := by
    have s1 : (1 - lam) * (T * V) ≤ 1 - w := by
      have := mul_le_mul T1 V1 V0 zero_le_one
      have := mul_le_mul (show 1 - lam ≤ 1 by linarith only [lam0]) this (mul_nonneg T_0 V0) zero_le_one
      linarith only [this]
    have s2 := mul_le_mul_of_nonneg_left χ1 mw.le
    linarith only [s1, s2]
  obtain ⟨Bc, hBc⟩ : ∃ x, x = 0.56 + 0.175 * t := ⟨_, rfl⟩
  obtain ⟨c, hc'⟩ : ∃ x, x = (0.31 - 0.09 * t) * (1 - 1.1 * ρ) := ⟨_, rfl⟩
  have C0 : 0 ≤ C := by
    rcases hrow with ⟨-, -, e⟩ | ⟨-, -, e⟩ <;> rw [e] <;> linarith only [t1]
  have B1 : Bc + c * S ≤ Bη + C * ((1 - 1.1 * ρ) * S) := by
    rcases hrow with ⟨-, eB, eC⟩ | ⟨-, eB, eC⟩
    · have s := mul_le_mul (show (1 - 1.1 * ρ) * S ≤ 0.89 * 0.49 from
        mul_le_mul (by linarith only [r0]) S49.le S0.le (by norm_num)) (show 0.195 - 0.057 * t ≤ 0.195 by linarith only [t0])
        (by linarith only [t1]) (by norm_num)
      have e : Bη + C * ((1 - 1.1 * ρ) * S) - (Bc + c * S)
          = (0.16 - 0.041 * t) - (1 - 1.1 * ρ) * S * (0.195 - 0.057 * t) := by rw [eB, eC, hBc, hc']; ring
      linarith only [s, e, t1]
    · exact le_of_eq (by rw [eB, eC, hBc, hc']; ring)
  have X1 : 0.67 - 0.116 * t ≤ C + Bη * (1 - lam) := by
    have el : lam = (1 + t) / 4.5 := by rw [hlam, ed']; ring
    have t2 : t ^ 2 ≤ t := by nlinarith only [t0, t1]
    rcases hrow with ⟨-, eB, eC⟩ | ⟨-, eB, eC⟩ <;> rw [eB, eC, el] <;> ring_nf <;> norm_num <;>
      linarith only [t0, t1, t2, sq_nonneg t]
  have BM : 0 ≤ Bη - 0.5 * M := by
    rcases hrow with ⟨-, eB, -⟩ | ⟨-, eB, -⟩ <;> rw [eB] <;> linarith only [t0, M1]
  have RlowE : Bη + C * (g + (1 - 1.1 * ρ) * S) - 0.5 * M ≤ R := by rw [← hE]; exact Rlow
  have Z := r4_Z (Bc := Bc) (cc := c * S) (t := t) (X := 0.67 - 0.116 * t) (U := T * V) RlowE C0 (mul_nonneg r11 S0.le) BM tau0.le
    M0 w0.le (le_trans zero_le_one χ1) κ0 (mul_nonneg T_0 V0) gtau tl up B1 X1
  have LT : (0.686 - 0.106 * t) * ((2 * S) ^ lam / (1 + lam)) * V ≤ (0.67 - 0.116 * t) * (T * V) := by
    have e1 : 0.686 - 0.106 * t ≤ (0.67 - 0.116 * t) * exp (0.24 * d) := by
      have h := mul_le_mul_of_nonneg_left (add_one_le_exp (0.24 * d)) (show 0 ≤ 0.67 - 0.116 * t by linarith only [t1])
      refine le_trans ?_ h
      rw [ed']
      nlinarith only [t0, t1, mul_nonneg t0 (sub_nonneg.2 t1)]
    have W0 : 0 ≤ (2 * S) ^ lam / (1 + lam) := div_nonneg (rpow_nonneg (by linarith only [S0]) _) p0.le
    have := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right e1 W0) V0
    refine this.trans (le_of_eq ?_)
    rw [hT]; ring
  -- remainder
  obtain ⟨R0, hR0⟩ : ∃ x, x = M / S * (1 - 0.608 * S - 0.5 * (S * χ)) := ⟨_, rfl⟩
  have Sχ : S * χ ≤ 0.59 ∧ (S ≤ 0.16 → S * χ ≤ 0.29) := by
    have z0 : 0 ≤ d / 0.55 := div_nonneg (by linarith only [d0]) (by norm_num)
    have z1 : d / 0.55 ≤ 4/11 := by rw [div_le_iff₀ (by norm_num)]; linarith only [d1]
    have mono : ∀ s : ℝ, S ≤ s → s ≤ 0.775 → S * χ ≤ s * (0.775 / s) ^ ((4:ℝ)/11) := by
      intro s Ss s1
      have s0 : 0 < s := lt_of_lt_of_le S0 Ss
      have q2 : 1 ≤ 0.775 / s := by rw [le_div_iff₀ s0]; linarith only [s1]
      have e : ∀ y : ℝ, 0 < y → y * (0.775 / y) ^ (d / 0.55) = 0.775 ^ (d / 0.55) * y ^ (1 - d / 0.55) := fun y y0 => by
        rw [div_rpow (by norm_num) y0.le, rpow_sub y0, rpow_one]; ring
      have a1 : S * χ ≤ s * (0.775 / s) ^ (d / 0.55) := by
        rw [hχ, e S S0, e s s0]
        exact mul_le_mul_of_nonneg_left (rpow_le_rpow S0.le Ss (by linarith only [z1])) (rpow_nonneg (by norm_num) _)
      exact a1.trans (mul_le_mul_of_nonneg_left (rpow_le_rpow_of_exponent_le q2 z1) s0.le)
    have num : ∀ s c : ℝ, 0 < s → 0 ≤ c → s ^ 11 * (0.775 / s) ^ 4 ≤ c ^ 11 → s * (0.775 / s) ^ ((4:ℝ)/11) ≤ c := by
      intro s c s0 c0 h
      have q0 : 0 ≤ 0.775 / s := div_nonneg (by norm_num) s0.le
      refine le_of_pow_le_pow_left₀ (n := 11) (by norm_num) c0 (le_trans (le_of_eq ?_) h)
      rw [mul_pow, ← rpow_natCast (_ ^ _) 11, ← rpow_mul q0,
        show (4:ℝ)/11 * ((11:ℕ):ℝ) = ((4:ℕ):ℝ) by norm_num, rpow_natCast]
    exact ⟨(mono 0.49 S49.le (by norm_num)).trans (num _ _ (by norm_num) (by norm_num) (by norm_num)),
      fun h => (mono 0.16 h (by norm_num)).trans (num _ _ (by norm_num) (by norm_num) (by norm_num))⟩
  have MS : 0 ≤ M / S := div_nonneg M0 S0.le
  have R00 : 0 ≤ R0 := by
    rw [hR0]; exact mul_nonneg MS (by linarith only [S49, Sχ.1])
  have R01 : S ≤ 0.16 → 0.65 * ρ * (d - S) ^ 2 / S ≤ R0 := fun h => by
    have k3 : 0.757 ≤ 1 - 0.608 * S - 0.5 * (S * χ) := by linarith only [h, Sχ.2 h]
    have rr : ρ * (S + d) ≤ 0.144 := by
      have := mul_le_mul r1 (show S + d ≤ 0.36 by linarith only [h, d1]) (by linarith only [S0, d0]) (by norm_num)
      linarith only [this]
    have k4 : 0.928 * (ρ * (S - d) ^ 2) ≤ M := by
      have := mul_le_mul_of_nonneg_right (show 0.928 ≤ 1 - ρ * (S + d) / 2 by linarith only [rr])
        (mul_nonneg (show 0 ≤ ρ by linarith only [r0]) (sq_nonneg (S - d)))
      linarith only [this, MB.2]
    have z : 0 ≤ ρ * (S - d) ^ 2 := mul_nonneg (by linarith only [r0]) (sq_nonneg _)
    have k5 := mul_le_mul (div_le_div_of_nonneg_right k4 S0.le) k3 (by norm_num) MS
    rw [← hR0] at k5
    refine le_trans ?_ k5
    have e1 : 0.65 * ρ * (d - S) ^ 2 / S = 0.65 * (ρ * (S - d) ^ 2 / S) := by ring
    have e2 : 0.928 * (ρ * (S - d) ^ 2) / S * 0.757 = 0.928 * 0.757 * (ρ * (S - d) ^ 2 / S) := by ring
    rw [e1, e2]
    exact mul_le_mul_of_nonneg_right (by norm_num) (div_nonneg z S0.le)
  have l1 := r4_line1 t0 t1 ed' eρ S0 S49 D0 Yb R00 R01
  rw [← hlam] at l1
  have l2 := r4_line2 (C := 0) (c := c) (p := 1 + lam) (B := Bc) t0 t1 ed' eρ S0 S49 hBc hc' (by rw [hlam]) Dv hY
  rw [← hχ] at l2
  obtain ⟨H, hH⟩ : ∃ x, x = (Bc + c * S) * χ - ρ - D * (1 - 2 * ρ * S) := ⟨_, rfl⟩
  obtain ⟨E1, hE1⟩ : ∃ x, x = (0.686 - 0.106 * t) * ((2 * S) ^ lam / (1 + lam)) := ⟨_, rfl⟩
  have E10 : 0 ≤ E1 := by
    rw [hE1]; exact mul_nonneg (by linarith only [t1]) (div_nonneg (rpow_nonneg (by linarith only [S0]) _) p0.le)
  obtain ⟨K, hK⟩ : ∃ x, x = R0 + D * (1 - 1.1 * ρ) * S - Y := ⟨_, rfl⟩
  have o : 0 < H / (1 + lam) + K := by
    have h1' : 0 < H + (1 + lam) * (D * (1 - 1.1 * ρ) * S - Y) := by linarith only [hH, l2.1]
    have h2' := mul_nonneg p0.le R00
    have e : H / (1 + lam) + K = (H + (1 + lam) * (D * (1 - 1.1 * ρ) * S - Y) + (1 + lam) * R0) / (1 + lam) := by
      have := p0.ne'
      rw [hK]; field_simp; ring
    rw [e]; exact div_pos (by linarith only [h1', h2']) p0
  have two := r3_two (H := H) (T := E1) (w := w) (p := 1 + lam) (R := K) (c := 1) (by linarith only [lam0])
    (hH ▸ l2.2) E10 w0.le w1.le zero_le_one (by rw [one_mul]; linarith only [hE1, hK, l1]) o
  rw [one_mul, ← hV] at two
  -- assemble
  have pos : 0 < M / S + ρ * (n - w) - (1 - a ^ 2 - Ka) / (1 - a ^ 2) + R * (P / Q) := by
    have s1 := mul_le_mul_of_nonneg_left n0 (show 0 ≤ ρ by linarith only [r0])
    have s2 := mul_le_mul_of_nonneg_left χ1 (le_refl 0)
    have s3 := mul_le_mul_of_nonneg_right D1 M0
    have eR0 : R0 = M / S - 0.608 * M - 0.5 * M * χ := by
      have := S0.ne'
      rw [hR0]; field_simp
    have eH : H * w = (Bc + c * S) * χ * w - ρ * w - D * (1 - 2 * ρ * S) * w := by rw [hH]; ring
    have eE : E1 * V = (0.686 - 0.106 * t) * ((2 * S) ^ lam / (1 + lam)) * V := by rw [hE1]
    linarith only [two, eH, eE, hK, eR0, s1, s3, LA, LT, Z, M0]
  have fin : Ka * Q / Gamma (2 - a) + Kb * P / Gamma (2 - b) + d - J + ρ * S * (n - w)
      = S * (M / S + ρ * (n - w) - (1 - a ^ 2 - Ka) / (1 - a ^ 2) + R * (P / Q)) := by
    have eS : S = (1 - a ^ 2) * Q / Gamma (2 - a) := hS
    have eJ' : J = d + S - M := by linarith only [eM]
    have s0 := S0.ne'
    have c0 := cap.ne'
    have g0' := Gap.ne'
    have q0 := Q0.ne'
    have e1 : S * (M / S) = M := by field_simp
    have e2 : S * ((1 - a ^ 2 - Ka) / (1 - a ^ 2)) = S - Ka * Q / Gamma (2 - a) := by
      rw [eS]; field_simp
    have e3 : S * (R * (P / Q)) = Kb * P / Gamma (2 - b) := by
      have := Gbp.ne'
      rw [eS, hR]; field_simp
    rw [eJ']
    linear_combination -e1 + e2 - e3
  rw [fin]; exact mul_pos S0 pos

theorem R4 {a b : ℝ} (hb : 0 < b) (hab : b < a) (hs : a + b < 1) (h : 0.45 ≤ a) (h' : a ≤ 0.55)
    (h2 : 0.10 ≤ a - b) (h3 : a - b ≤ 0.20) : InjAt a b := by
  refine inj_future hb hab hs fun φ p => ?_
  have A := fun t => adm hb hab hs p t
  have a0 : 0 < a := by linarith
  have L0 : (0:ℝ) < min (4 ^ a) 2 := lt_min (by positivity) two_pos
  have pt := fun t => r4_point hb hab hs h h' h2 h3 (A t) (chord hb hab hs p L0 (fun s => (A s).Q2) t)
  have cQ : Continuous (Qp a b (dens φ)) :=
    continuous_iff_continuousAt.2 fun t => (PQ_deriv hb hab hs p t).2.1.continuousAt
  have cw : Continuous (sl b (dens φ)) :=
    continuous_iff_continuousAt.2 fun t => (PQ_deriv hb hab hs p t).2.2.continuousAt
  have ca : 0 < 1 - a ^ 2 := by nlinarith
  have Gap : 0 < Gamma (2 - a) := Gamma_pos_of_pos (by linarith)
  obtain ⟨S, hS⟩ : ∃ S : ℝ → ℝ, S = fun t => (1 - a ^ 2) * Qp a b (dens φ) t / Gamma (2 - a) := ⟨_, rfl⟩
  have S0 : ∀ t, 0 < S t := fun t => by rw [hS]; exact div_pos (mul_pos ca (A t).Q0) Gap
  have dS : ∀ t, HasDerivAt S (S t * (1 - a - sl b (dens φ) t)) t := fun t => by
    have := ((PQ_deriv hb hab hs p t).2.1.const_mul (1 - a ^ 2)).div_const (Gamma (2 - a))
    rw [hS]; exact this.congr_deriv (by ring)
  have cS : Continuous S := continuous_iff_continuousAt.2 fun t => (dS t).continuousAt
  obtain ⟨d, hd⟩ : ∃ d, d = a - b := ⟨_, rfl⟩
  have d0 : 0.1 ≤ d := by linarith
  have d1 : d ≤ 0.2 := by linarith
  obtain ⟨ρ, hρ⟩ : ∃ x, x = 0.1 + 0.3 * (10 * d - 1) := ⟨_, rfl⟩
  have r0 : 0.1 ≤ ρ := by linarith
  have r1 : ρ ≤ 0.4 := by linarith
  obtain ⟨J, hJ⟩ : ∃ J : ℝ → ℝ, J = fun t => d * exp (ρ * (S t - d)) + S t / exp (ρ * (S t - d)) := ⟨_, rfl⟩
  have cJ : Continuous J := by
    rw [hJ]
    exact (continuous_const.mul (by fun_prop)).add (cS.div (by fun_prop) fun t => (exp_pos _).ne')
  obtain ⟨γ, hγ⟩ : ∃ γ : ℝ → ℝ, γ = fun t => (J t + (1 - 2 * ρ * S t) * (1 - a - sl b (dens φ) t)) / 2 := ⟨_, rfl⟩
  have pt' : ∀ t, (0 < J t ∧ J t ≤ 0.69 ∧ J t ≤ d + S t ∧ S t ≤ 0.49 ∧ -0.275 ≤ γ t ∧ γ t ≤ 0.5 ∧
      -0.284 ≤ γ t - (d + (sl a (dens φ) t - sl b (dens φ) t)) / 2 ∧
      γ t - (d + (sl a (dens φ) t - sl b (dens φ) t)) / 2 ≤ 0.4) ∧
      0 < Kpar a d 0.44 0.37 0.65 (2 * γ t - 2 * d) * Qp a b (dens φ) t / Gamma (2 - a)
        + Kpar b 0 0.40 0.32 0.68 (2 * γ t - d - (sl a (dens φ) t - sl b (dens φ) t)) * Pp a b (dens φ) t / Gamma (2 - b)
        + d - J t + ρ * S t * (1 - a - sl b (dens φ) t) := fun t => by
    simp only [hγ, hJ, hS, hρ, hd]; exact pt t
  obtain ⟨W, hW⟩ : ∃ W : ℝ → ℝ, W = fun t => J t - 2 * d - 2 * (ρ * S t * (1 - a - sl b (dens φ) t)) := ⟨_, rfl⟩
  have w01 : ∀ t, 0 < sl b (dens φ) t ∧ sl b (dens φ) t < 1 := fun t => ⟨(A t).w0, lt_of_le_of_lt (A t).wu (A t).u1⟩
  have ea : ∀ t, W t + (1 - a - sl b (dens φ) t) = 2 * γ t - 2 * d := fun t => by simp only [hW, hγ]; ring
  have eb : ∀ t, W t + (1 - b - sl a (dens φ) t) = 2 * γ t - d - (sl a (dens φ) t - sl b (dens φ) t) := fun t => by
    simp only [hW, hγ, hd]; ring
  have eJ : ∀ t, 2 * (a - b) + W t + 2 * (ρ * S t * (1 - a - sl b (dens φ) t)) = J t := fun t => by
    simp only [hW, hd]; ring
  have rsn : ∀ t, |ρ * S t * (1 - a - sl b (dens φ) t)| ≤ 0.2 := fun t => by
    have s := (pt' t).1.2.2.2.1
    have m := mul_le_mul r1 s (S0 t).le (by norm_num)
    have m0 := mul_nonneg (show 0 ≤ ρ by linarith) (S0 t).le
    have k : |1 - a - sl b (dens φ) t| ≤ 1 := by
      rw [abs_le]; have := w01 t; constructor <;> linarith
    rw [abs_mul, abs_of_nonneg m0]
    have := mul_le_mul m k (abs_nonneg _) (by norm_num)
    linarith
  refine ⟨
    { r := fun t => exp (ρ * (S t - d)), r' := fun t => ρ * S t * (1 - a - sl b (dens φ) t), W' := W,
      Ka := fun t => Kpar a d 0.44 0.37 0.65 (W t + (1 - a - sl b (dens φ) t)),
      Kb := fun t => Kpar b 0 0.40 0.32 0.68 (W t + (1 - b - sl a (dens φ) t)),
      C := 2, ε := 0.05, δ := 0.01, ε0 := by norm_num, δ0 := by norm_num,
      cW := by rw [hW]; fun_prop,
      r0 := fun t => ?_, dr := fun t => ?_, br := fun t => le_trans (rsn t) (by norm_num),
      Wlo := fun t => ?_, Whi := fun t => ?_, J0 := fun t => ?_,
      ga := fun t => ?_, gb := fun t => ?_,
      Ha := ?_, Hb := ?_, sign := fun t => ?_ }⟩
  · refine ⟨exp_pos _, ?_⟩
    have s := (pt' t).1.2.2.2.1
    have k : ρ * (S t - d) ≤ 0.2 := by
      have m := mul_le_mul_of_nonneg_left (show S t - d ≤ 0.39 by linarith) (show 0 ≤ ρ by linarith)
      linarith
    refine (exp_le_exp.2 (k.trans (show (0.2:ℝ) ≤ log 2 by linarith [Real.log_two_gt_d9]))).trans ?_
    rw [exp_log two_pos]
  · have h := (((dS t).sub_const d).const_mul ρ).exp
    exact h.congr_deriv (by ring)
  · have j := (pt' t).1.1
    have := abs_le.1 (rsn t)
    simp only [hW]; linarith
  · have j := (pt' t).1.2.2.1
    have j2 := (pt' t).1.2.2.2.1
    have := abs_le.1 (rsn t)
    simp only [hW]; linarith
  · rw [eJ t]; exact (pt' t).1.1
  · have g := (pt' t).1
    have e : (a - b) + (W t + (1 - a - sl b (dens φ) t)) / 2 = γ t := by rw [ea t, hd]; ring
    rw [e, abs_le]; constructor <;> linarith [g.2.2.2.2.1, g.2.2.2.2.2.1]
  · have g := (pt' t).1
    have e : (W t + (1 - b - sl a (dens φ) t)) / 2 = γ t - (d + (sl a (dens φ) t - sl b (dens φ) t)) / 2 := by
      rw [eb t]; ring
    rw [e, abs_le]; constructor <;> linarith [g.2.2.2.2.2.2.1, g.2.2.2.2.2.2.2]
  · rw [← hd]
    refine Or.inr ⟨0.44, 0.37, 0.65, 0.01, by norm_num, by norm_num, by norm_num, fun t => ?_, fun _ => rfl⟩
    have g := (pt' t).1
    have e : d + (W t + (1 - a - sl b (dens φ) t)) / 2 = γ t := by rw [ea t]; ring
    have l := g.2.2.2.2.1
    have u := g.2.2.2.2.2.1
    rw [e]
    nlinarith only [mul_nonneg (sub_nonneg.2 l) (sub_nonneg.2 u), l, u]
  · refine Or.inr ⟨0.40, 0.32, 0.68, 0.01, by norm_num, by norm_num, by norm_num, fun t => ?_, fun _ => rfl⟩
    have g := (pt' t).1
    have e : 0 + (W t + (1 - b - sl a (dens φ) t)) / 2 = γ t - (d + (sl a (dens φ) t - sl b (dens φ) t)) / 2 := by
      rw [eb t]; ring
    have l := g.2.2.2.2.2.2.1
    have u := g.2.2.2.2.2.2.2
    rw [e]
    nlinarith only [mul_nonneg (sub_nonneg.2 l) (sub_nonneg.2 u), l, u]
  · intro S' Js
    have eS : S' = S t := by rw [hS]
    have eJs : Js = J t := by
      simp only [Js]; rw [eS, hJ, ← hd]
    rw [eJ t, eJs, sub_self, zero_pow two_ne_zero, zero_div, sub_zero]
    have k := (pt' t).2
    rw [← ea t, ← eb t, ← hd] at *
    linarith only [k]
end
end Smol1
