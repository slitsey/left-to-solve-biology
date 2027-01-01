import Pos.R4
/-! R5: the two channels and the gamma ratio. -/
open MeasureTheory Set Filter Topology Real Bio.smoluchowski_self_similar_uniqueness
namespace Smol1
noncomputable section

lemma r5_lossA {J d γ B : ℝ} (J0 : 0.573 ≤ J) (J1 : J ≤ 0.674) (d0 : 0.2 ≤ d) (d1 : d ≤ 0.4) (g0 : -0.2 ≤ γ)
    (g1 : γ ≤ 0.45) (hB : γ ≤ d ∧ B = 0.56 + 0.36 * d + 0.58 * (d - γ) ∨ d ≤ γ ∧ B = 0.56 + 0.36 * d) :
    PSD 0.50 0.62 0.56 γ ((1 - d - 0.50 - 0.56) / 2) ((-(J * (1 + d)) - 0.62 + 0.56) / 2) (B - 1 + J) := by
  have corner : ∀ γ' U V L : ℝ, 0 < 0.50 * (1 - γ') →
      0 < 0.50 * (1 - γ') * (0.62 * (1 + γ')) - (0.56 * γ') ^ 2 →
      0.62 * (1 + γ') * U ^ 2 + 0.50 * (1 - γ') * V ^ 2 - 2 * (0.56 * γ') * U * V
        ≤ L * (0.50 * (1 - γ') * (0.62 * (1 + γ')) - (0.56 * γ') ^ 2) → PSD 0.50 0.62 0.56 γ' U V L :=
    fun _ _ _ _ a b c => PSD_of_num a b c
  obtain ⟨s, hs⟩ : ∃ s, s = (J - 0.573) / 0.101 := ⟨_, rfl⟩
  have s0 : 0 ≤ s := by rw [hs]; exact div_nonneg (by linarith only [J0]) (by norm_num)
  have s1 : s ≤ 1 := by rw [hs, div_le_one (by norm_num)]; linarith only [J1]
  have eJ : J = 0.573 + 0.101 * s := by rw [hs]; ring
  have inJ : ∀ γ' d' B' : ℝ,
      PSD 0.50 0.62 0.56 γ' ((1 - d' - 0.50 - 0.56) / 2) ((-(0.573 * (1 + d')) - 0.62 + 0.56) / 2) (B' - 1 + 0.573) →
      PSD 0.50 0.62 0.56 γ' ((1 - d' - 0.50 - 0.56) / 2) ((-(0.674 * (1 + d')) - 0.62 + 0.56) / 2) (B' - 1 + 0.674) →
      PSD 0.50 0.62 0.56 γ' ((1 - d' - 0.50 - 0.56) / 2) ((-(J * (1 + d')) - 0.62 + 0.56) / 2) (B' - 1 + J) :=
    fun _ _ _ p q => PSD_seg s0 s1 p q (by ring) (by ring) (by rw [eJ]; ring) (by rw [eJ]; ring)
  obtain ⟨e, he⟩ : ∃ e, e = (d - 0.2) / 0.2 := ⟨_, rfl⟩
  have e0 : 0 ≤ e := by rw [he]; exact div_nonneg (by linarith only [d0]) (by norm_num)
  have e1 : e ≤ 1 := by rw [he, div_le_one (by norm_num)]; linarith only [d1]
  have ed : d = 0.2 + 0.2 * e := by rw [he]; ring
  have lo : PSD 0.50 0.62 0.56 (-0.2) ((1 - d - 0.50 - 0.56) / 2) ((-(J * (1 + d)) - 0.62 + 0.56) / 2)
      (0.676 + 0.94 * d - 1 + J) := by
    have p := inJ (-0.2) 0.2 0.864 (corner _ _ _ _ (by norm_num) (by norm_num) (by norm_num))
      (corner _ _ _ _ (by norm_num) (by norm_num) (by norm_num))
    have q := inJ (-0.2) 0.4 1.052 (corner _ _ _ _ (by norm_num) (by norm_num) (by norm_num))
      (corner _ _ _ _ (by norm_num) (by norm_num) (by norm_num))
    exact PSD_seg e0 e1 p q (by ring) (by rw [ed]; ring) (by rw [ed]; ring) (by rw [ed]; ring)
  have mid : PSD 0.50 0.62 0.56 d ((1 - d - 0.50 - 0.56) / 2) ((-(J * (1 + d)) - 0.62 + 0.56) / 2)
      (0.56 + 0.36 * d - 1 + J) := by
    have p := inJ 0.2 0.2 0.632 (corner _ _ _ _ (by norm_num) (by norm_num) (by norm_num))
      (corner _ _ _ _ (by norm_num) (by norm_num) (by norm_num))
    have q := inJ 0.4 0.4 0.704 (corner _ _ _ _ (by norm_num) (by norm_num) (by norm_num))
      (corner _ _ _ _ (by norm_num) (by norm_num) (by norm_num))
    exact PSD_seg e0 e1 p q (by rw [ed]; ring) (by rw [ed]; ring) (by rw [ed]; ring) (by rw [ed]; ring)
  have hi : PSD 0.50 0.62 0.56 0.45 ((1 - d - 0.50 - 0.56) / 2) ((-(J * (1 + d)) - 0.62 + 0.56) / 2)
      (0.56 + 0.36 * d - 1 + J) := by
    have p := inJ 0.45 0.2 0.632 (corner _ _ _ _ (by norm_num) (by norm_num) (by norm_num))
      (corner _ _ _ _ (by norm_num) (by norm_num) (by norm_num))
    have q := inJ 0.45 0.4 0.704 (corner _ _ _ _ (by norm_num) (by norm_num) (by norm_num))
      (corner _ _ _ _ (by norm_num) (by norm_num) (by norm_num))
    exact PSD_seg e0 e1 p q (by ring) (by rw [ed]; ring) (by rw [ed]; ring) (by rw [ed]; ring)
  rcases hB with ⟨h, eB⟩ | ⟨h, eB⟩
  · have len : 0 < d - (-0.2) := by linarith only [d0]
    obtain ⟨v, hv⟩ : ∃ v, v = (γ - (-0.2)) / (d - (-0.2)) := ⟨_, rfl⟩
    have v0 : 0 ≤ v := by rw [hv]; exact div_nonneg (by linarith only [g0]) len.le
    have v1 : v ≤ 1 := by rw [hv, div_le_one len]; linarith only [h]
    have eg : γ = -0.2 + v * (d - (-0.2)) := by rw [hv, div_mul_cancel₀ _ len.ne']; ring
    exact PSD_seg v0 v1 lo mid (by rw [eg]; ring) (by ring) (by ring) (by rw [eB, eg]; ring)
  · have len : 0 ≤ 0.45 - d := by linarith only [d1]
    have len' : 0 < 0.45 - d := by linarith only [d1]
    obtain ⟨v, hv⟩ : ∃ v, v = (γ - d) / (0.45 - d) := ⟨_, rfl⟩
    have v0 : 0 ≤ v := by rw [hv]; exact div_nonneg (by linarith only [h]) len
    have v1 : v ≤ 1 := by rw [hv, div_le_one len']; linarith only [g1]
    have eg : γ = d + v * (0.45 - d) := by rw [hv, div_mul_cancel₀ _ len'.ne']; ring
    exact PSD_seg v0 v1 mid hi (by rw [eg]; ring) (by ring) (by ring) (by rw [eB]; ring)

lemma r5_lossB {J γ B : ℝ} (J0 : 0.763 ≤ J) (J1 : J ≤ 0.914) (g0 : -0.35 ≤ γ) (g1 : γ ≤ 0.275)
    (hB : γ ≤ 0 ∧ B = 0.52 - 0.82 * γ ∨ 0 ≤ γ ∧ B = 0.52) :
    PSD 0.50 0.62 0.56 γ ((1 - 0 - 0.50 - 0.56) / 2) ((-(J * (1 + 0)) - 0.62 + 0.56) / 2) (B - 1 + J) := by
  have corner : ∀ γ' U V L : ℝ, 0 < 0.50 * (1 - γ') →
      0 < 0.50 * (1 - γ') * (0.62 * (1 + γ')) - (0.56 * γ') ^ 2 →
      0.62 * (1 + γ') * U ^ 2 + 0.50 * (1 - γ') * V ^ 2 - 2 * (0.56 * γ') * U * V
        ≤ L * (0.50 * (1 - γ') * (0.62 * (1 + γ')) - (0.56 * γ') ^ 2) → PSD 0.50 0.62 0.56 γ' U V L :=
    fun _ _ _ _ a b c => PSD_of_num a b c
  obtain ⟨s, hs⟩ : ∃ s, s = (J - 0.763) / 0.151 := ⟨_, rfl⟩
  have s0 : 0 ≤ s := by rw [hs]; exact div_nonneg (by linarith only [J0]) (by norm_num)
  have s1 : s ≤ 1 := by rw [hs, div_le_one (by norm_num)]; linarith only [J1]
  have eJ : J = 0.763 + 0.151 * s := by rw [hs]; ring
  have inJ : ∀ γ' B' : ℝ,
      PSD 0.50 0.62 0.56 γ' ((1 - 0 - 0.50 - 0.56) / 2) ((-(0.763 * (1 + 0)) - 0.62 + 0.56) / 2) (B' - 1 + 0.763) →
      PSD 0.50 0.62 0.56 γ' ((1 - 0 - 0.50 - 0.56) / 2) ((-(0.914 * (1 + 0)) - 0.62 + 0.56) / 2) (B' - 1 + 0.914) →
      PSD 0.50 0.62 0.56 γ' ((1 - 0 - 0.50 - 0.56) / 2) ((-(J * (1 + 0)) - 0.62 + 0.56) / 2) (B' - 1 + J) :=
    fun _ _ p q => PSD_seg s0 s1 p q (by ring) (by ring) (by rw [eJ]; ring) (by rw [eJ]; ring)
  have q0 := inJ (-0.35) 0.807 (corner _ _ _ _ (by norm_num) (by norm_num) (by norm_num))
    (corner _ _ _ _ (by norm_num) (by norm_num) (by norm_num))
  have q1 := inJ 0 0.52 (corner _ _ _ _ (by norm_num) (by norm_num) (by norm_num))
    (corner _ _ _ _ (by norm_num) (by norm_num) (by norm_num))
  have q2 := inJ 0.275 0.52 (corner _ _ _ _ (by norm_num) (by norm_num) (by norm_num))
    (corner _ _ _ _ (by norm_num) (by norm_num) (by norm_num))
  rcases hB with ⟨h, eB⟩ | ⟨h, eB⟩
  · obtain ⟨v, hv⟩ : ∃ v, v = (γ + 0.35) / 0.35 := ⟨_, rfl⟩
    have v0 : 0 ≤ v := by rw [hv]; exact div_nonneg (by linarith only [g0]) (by norm_num)
    have v1 : v ≤ 1 := by rw [hv, div_le_one (by norm_num)]; linarith only [h]
    have eg : γ = -0.35 + 0.35 * v := by rw [hv]; ring
    exact PSD_seg v0 v1 q0 q1 (by rw [eg]; ring) (by ring) (by ring) (by rw [eB, eg]; ring)
  · obtain ⟨v, hv⟩ : ∃ v, v = γ / 0.275 := ⟨_, rfl⟩
    have v0 : 0 ≤ v := by rw [hv]; exact div_nonneg h (by norm_num)
    have v1 : v ≤ 1 := by rw [hv, div_le_one (by norm_num)]; exact g1
    have eg : γ = 0.275 * v := by rw [hv]; ring
    exact PSD_seg v0 v1 q1 q2 (by rw [eg]; ring) (by ring) (by ring) (by rw [eB]; ring)

lemma r5_S2 {j : ℝ} (h1 : 0.15 ≤ j) (h2 : j ≤ 0.35) : S2 j ≤ j := by
  have j0 : 0 < j := by linarith
  have j1 : j < 1 := by linarith
  have p : 0 ≤ (j - 0.15) * (0.35 - j) := mul_nonneg (by linarith) (by linarith)
  refine (S2_bounds j0 j1).2.trans ?_
  have : 1 + j - j ^ 2 - (1 - j) * (1 + j / 2) * j - j ≤ (1 + j) * (1 - j) ^ 2 / (1 - j / 3) := by
    rw [le_div_iff₀ (by linarith)]
    nlinarith [mul_nonneg p j0.le, p]
  linarith

lemma r5_tail {j x γ g c : ℝ} (j0 : 0 < j) (j1 : j < 1) (g0 : 0 ≤ g) (g1 : g < 1) (hg : -g ≤ γ) (hS : S2 j ≤ j)
    (hcc : 1 ≤ c * (1 - g / 2)) : -(j * c * max (-x) 0) ≤ ∑' i : ℕ, hc j (i + 2) * x / (i + 2 + γ) := by
  have h2 : 0 < 1 - g / 2 := by linarith
  have c0 : 0 ≤ c := by
    by_contra h
    have := mul_nonpos_of_nonpos_of_nonneg (not_le.1 h).le h2.le
    linarith only [this, hcc]
  rcases le_total 0 x with h | h
  · rw [max_eq_right (by linarith only [h] : -x ≤ 0), mul_zero, neg_zero]
    refine tsum_nonneg fun i => ?_
    have := hc_nonneg j0 j1.le (i+2)
    have : (0:ℝ) < i + 2 + γ := by linarith [i.cast_nonneg (α := ℝ)]
    positivity
  · rw [max_eq_left (by linarith only [h] : 0 ≤ -x)]
    refine le_trans ?_ (r4_T2neg j0 j1 h g0 g1 hg)
    have k : S2 j / (1 - g / 2) ≤ j * c := by
      rw [div_le_iff₀ h2]
      have := mul_le_mul_of_nonneg_left hcc j0.le
      linarith only [this, hS]
    have := mul_le_mul_of_nonpos_right k h
    linarith only [this]

lemma r5_chanA {a d h : ℝ} (h1 : 0.45 ≤ a) (h2 : a ≤ 0.55) (d0 : 0.2 ≤ d) (d1 : d ≤ 0.4)
    (g0 : -0.2 ≤ d + h / 2) (g1 : d + h / 2 ≤ 0.45) :
    1 - a ^ 2 - Kpar a d 0.50 0.62 0.56 h ≤ a * (0.56 + 0.36 * d + 0.85 * max (-h) 0) := by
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
  have D : 0 < 0.50 * (1 - γ) * (0.62 * (1 + γ)) - (0.56 * γ) ^ 2 := by
    nlinarith only [mul_nonneg (sub_nonneg.2 g0) (sub_nonneg.2 g1), g0, g1]
  have mx : max (-h) 0 = 2 * max (-x) 0 := by
    rw [eh, mul_max_of_nonneg _ _ two_pos.le, mul_zero, mul_neg]
  have m0 : 0 ≤ max (-x) 0 := le_max_right _ _
  obtain ⟨B, hB, eB⟩ : ∃ B, (γ ≤ d ∧ B = 0.56 + 0.36 * d + 0.58 * (d - γ) ∨ d ≤ γ ∧ B = 0.56 + 0.36 * d) ∧
      B = 0.56 + 0.36 * d + 0.58 * max (-x) 0 := by
    rcases le_total x 0 with h | h
    · refine ⟨_, Or.inl ⟨by linarith only [h, eγ], rfl⟩, ?_⟩
      rw [max_eq_left (by linarith only [h] : 0 ≤ -x), ← eγ]; ring
    · refine ⟨_, Or.inr ⟨by linarith only [h, eγ], rfl⟩, ?_⟩
      rw [max_eq_right (by linarith only [h] : -x ≤ 0)]; ring
  have hl : loss a d γ 0.50 0.62 0.56 ≤ B - 1 + hc a 1 / a := loss_le D (r5_lossA J0 J1 d0 d1 g0 g1 hB)
  have m := mul_le_mul_of_nonneg_left hl a0.le
  have e : 1 - a ^ 2 - Kpar a d 0.50 0.62 0.56 h = a * (1 - hc a 1 / a + loss a d γ 0.50 0.62 0.56)
      - ∑' i : ℕ, hc a (i + 2) * x / (i + 2 + γ) := by
    have es : (∑' i : ℕ, hc a (i + 2) * (h / 2) / (i + 2 + d + h / 2)) = ∑' i : ℕ, hc a (i + 2) * x / (i + 2 + γ) :=
      tsum_congr fun i => by rw [← hx, ← eγ, add_assoc ((i:ℝ) + 2)]
    unfold Kpar
    rw [es, ← hγ]; ring
  have t := r5_tail (j := a) (x := x) (γ := γ) (g := 0.2) (c := 1.12) a0 a1 (by norm_num) (by norm_num) g0
    (r3_T2a h1 h2).2 (by norm_num)
  rw [e, mx]
  rw [eB] at m
  have := mul_nonneg a0.le m0
  linarith only [m, t, this]

lemma r5_chanB {b h : ℝ} (hb : 0.15 ≤ b) (hb' : b ≤ 0.35) (g0 : -0.35 ≤ h / 2) (g1 : h / 2 ≤ 0.275) :
    1 - b ^ 2 - Kpar b 0 0.50 0.62 0.56 h ≤ b * (0.52 + 1.02 * max (-h) 0) := by
  have a0 : 0 < b := by linarith only [hb]
  have a1 : b < 1 := by linarith only [hb']
  obtain ⟨x, hx⟩ : ∃ x, x = h / 2 := ⟨_, rfl⟩
  have eh : h = 2 * x := by rw [hx]; ring
  rw [← hx] at g0 g1
  have e1 := hc_one a0.ne'
  have J0 : 0.763 ≤ hc b 1 / b := by rw [e1]; nlinarith only [pow_le_pow_left₀ a0.le hb' 2, hb']
  have J1 : hc b 1 / b ≤ 0.914 := by
    rw [e1]; nlinarith only [pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 0.15) hb 2, hb]
  have D : 0 < 0.50 * (1 - x) * (0.62 * (1 + x)) - (0.56 * x) ^ 2 := by
    nlinarith only [mul_nonneg (sub_nonneg.2 g0) (sub_nonneg.2 g1), g0, g1]
  have mx : max (-h) 0 = 2 * max (-x) 0 := by
    rw [eh, mul_max_of_nonneg _ _ two_pos.le, mul_zero, mul_neg]
  have m0 : 0 ≤ max (-x) 0 := le_max_right _ _
  obtain ⟨B, hB, eB⟩ : ∃ B, (x ≤ 0 ∧ B = 0.52 - 0.82 * x ∨ 0 ≤ x ∧ B = 0.52) ∧ B = 0.52 + 0.82 * max (-x) 0 := by
    rcases le_total x 0 with h | h
    · refine ⟨_, Or.inl ⟨h, rfl⟩, ?_⟩
      rw [max_eq_left (by linarith only [h] : 0 ≤ -x)]; ring
    · refine ⟨_, Or.inr ⟨h, rfl⟩, ?_⟩
      rw [max_eq_right (by linarith only [h] : -x ≤ 0)]; ring
  have hl : loss b 0 x 0.50 0.62 0.56 ≤ B - 1 + hc b 1 / b := loss_le D (r5_lossB J0 J1 g0 g1 hB)
  have m := mul_le_mul_of_nonneg_left hl a0.le
  have e : 1 - b ^ 2 - Kpar b 0 0.50 0.62 0.56 h = b * (1 - hc b 1 / b + loss b 0 x 0.50 0.62 0.56)
      - ∑' i : ℕ, hc b (i + 2) * x / (i + 2 + x) := by
    have es : (∑' i : ℕ, hc b (i + 2) * (h / 2) / (i + 2 + 0 + h / 2)) = ∑' i : ℕ, hc b (i + 2) * x / (i + 2 + x) :=
      tsum_congr fun i => by rw [← hx, add_zero]
    unfold Kpar
    rw [es, zero_add, ← hx]; ring
  have t := r5_tail (j := b) (x := x) (γ := x) (g := 0.35) (c := 1.22) a0 a1 (by norm_num) (by norm_num) g0
    (r5_S2 hb hb') (by norm_num)
  rw [e, mx]
  rw [eB] at m
  have := mul_nonneg a0.le m0
  linarith only [m, t, this]

/-- increments of `log Γ` over a window of twelve shifts, from below -/
lemma r5_inc {x0 x d : ℝ} (x1 : 1 ≤ x0) (hx : x0 ≤ x) (d0 : 0 ≤ d) :
    d * (log (x0 + 11) - ∑ i ∈ Finset.range 12, 1 / (x0 + i)) ≤ lG (x + d) - lG x := by
  have h := le_lG_diff (x := x) (by linarith) d0 12 (by push_cast; linarith)
  refine le_trans ?_ h
  have s : ∑ i ∈ Finset.range 12, d / (x + i) ≤ d * ∑ i ∈ Finset.range 12, 1 / (x0 + i) := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [mul_one_div]
    exact div_le_div_of_nonneg_left d0 (add_pos_of_pos_of_nonneg (by linarith) i.cast_nonneg) (by linarith)
  have l : log (x0 + 11) ≤ log (x + (12:ℕ) - 1) :=
    log_le_log (by linarith) (by push_cast; linarith)
  have := mul_le_mul_of_nonneg_left l d0
  rw [mul_sub]; exact sub_le_sub this s

/-- and from above, over a window of seven shifts -/
lemma r5_win {x d m q : ℝ} (x0 : 1 ≤ x) (d0 : 0 ≤ d) (hm : x + d / 2 ≤ m) (hq : x + d ≤ q) :
    lG (x + d) - lG x ≤ d * (log (q + 7) - ∑ i ∈ Finset.range 7, 1 / (m + i)) := by
  have h := lG_diff_le (x := x) (by linarith) d0 7
  have s : d * ∑ i ∈ Finset.range 7, 1 / (m + i) ≤ ∑ i ∈ Finset.range 7, 2 * d / (2 * (x + i) + d) := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    have i0 := i.cast_nonneg (α := ℝ)
    have p : (0:ℝ) < m + i := by linarith
    have p' : (0:ℝ) < 2 * (x + i) + d := by linarith
    rw [mul_one_div, div_le_div_iff₀ p p']
    have := mul_le_mul_of_nonneg_left (show 2 * (x + i) + d ≤ 2 * (m + i) by linarith) d0
    linarith only [this]
  have l : log (x + (7:ℕ) + d) ≤ log (q + 7) :=
    log_le_log (by push_cast; linarith) (by push_cast; linarith)
  have := mul_le_mul_of_nonneg_left l d0
  refine h.trans ?_
  rw [mul_sub]; exact sub_le_sub this s

lemma r5_logs : (2.5216:ℝ) ≤ log 12.45 ∧ (2.5296:ℝ) ≤ log 12.55 ∧ (2.5374:ℝ) ≤ log 12.65 ∧ log (8.85:ℝ) ≤ 2.1805 ∧
    log (8.55:ℝ) ≤ 2.147 := by
  have l2 := Real.log_two_gt_d9
  have up : ∀ y c : ℝ, 0 < y → 0 ≤ c → y ≤ ∑ i ∈ Finset.range 6, c ^ i / i.factorial → log y ≤ c :=
    fun y c a b h => r3_logle a b h
  have key : ∀ y z c : ℝ, 0 < z → y = 16 / z → 0 < y → 0 ≤ c → y ≤ ∑ i ∈ Finset.range 6, c ^ i / i.factorial →
      4 * log 2 - c ≤ log z := fun y z c z0 e y0 c0 h => by
    have k := up y c y0 c0 h
    rw [e, log_div (by norm_num) z0.ne', show (16:ℝ) = 2 ^ 4 by norm_num, log_pow] at k
    push_cast at k; linarith only [k]
  have a := key (16 / 12.45) 12.45 0.2509 (by norm_num) rfl (by norm_num) (by norm_num)
    (by norm_num [Finset.sum_range_succ, Nat.factorial])
  have b := key (16 / 12.55) 12.55 0.2429 (by norm_num) rfl (by norm_num) (by norm_num)
    (by norm_num [Finset.sum_range_succ, Nat.factorial])
  have c := key (16 / 12.65) 12.65 0.235 (by norm_num) rfl (by norm_num) (by norm_num)
    (by norm_num [Finset.sum_range_succ, Nat.factorial])
  refine ⟨by linarith only [a, l2], by linarith only [b, l2], by linarith only [c, l2],
    log_le_of (by norm_num) 2 0.1805 (by norm_num) (by norm_num) rfl (by norm_num),
    log_le_of (by norm_num) 2 0.147 (by norm_num) (by norm_num) rfl (by norm_num)⟩

/-- `Γ(2-a) ≤ 1.006 Γ(2-b)` and the lower bound for the ratio -/
lemma r5_G {a b d : ℝ} (h1 : 0.45 ≤ a) (h2 : a ≤ 0.55) (ed : d = a - b) (d0 : 0.2 ≤ d) (d1 : d ≤ 0.4)
    (b0 : 0.15 ≤ b) : Gamma (2 - a) ≤ 1.006 * Gamma (2 - b) ∧
    (0.934 + 0.8 * (d - 0.2)) * Gamma (2 - b) ≤ Gamma (2 - a) * (0.997 + 1.1 * (d - 0.2)) := by
  obtain ⟨x, hx⟩ : ∃ x, x = 2 - a := ⟨_, rfl⟩
  have eb : 2 - b = x + d := by rw [hx, ed]; ring
  have xl : 1.45 ≤ x := by linarith only [hx, h2]
  have xu : x ≤ 1.55 := by linarith only [hx, h1]
  have xd : x + d ≤ 1.85 := by linarith only [eb, b0]
  obtain ⟨l1, l2, l3, u1, u2⟩ := r5_logs
  have lb : -(0.001) ≤ lG (x + d) - lG x := by
    have p1 := r5_inc (x0 := 1.45) (x := x) (d := 0.1) (by norm_num) xl (by norm_num)
    have p2 := r5_inc (x0 := 1.55) (x := x + 0.1) (d := 0.1) (by norm_num) (by linarith only [xl]) (by norm_num)
    have p3 := r5_inc (x0 := 1.65) (x := x + 0.2) (d := d - 0.2) (by norm_num) (by linarith only [xl])
      (by linarith only [d0])
    rw [show x + 0.1 + 0.1 = x + 0.2 by ring] at p2
    rw [show x + 0.2 + (d - 0.2) = x + d by ring] at p3
    have n1 : -(0.0052) ≤ 0.1 * (log (1.45 + 11) - ∑ i ∈ Finset.range 12, 1 / (1.45 + (i:ℝ))) := by
      rw [show (1.45:ℝ) + 11 = 12.45 by norm_num]
      have s : ∑ i ∈ Finset.range 12, 1 / (1.45 + (i:ℝ)) ≤ 2.5728 := by norm_num [Finset.sum_range_succ]
      linarith only [s, l1]
    have n2 : 0.0042 ≤ 0.1 * (log (1.55 + 11) - ∑ i ∈ Finset.range 12, 1 / (1.55 + (i:ℝ))) := by
      rw [show (1.55:ℝ) + 11 = 12.55 by norm_num]
      have s : ∑ i ∈ Finset.range 12, 1 / (1.55 + (i:ℝ)) ≤ 2.487 := by norm_num [Finset.sum_range_succ]
      linarith only [s, l2]
    have n3 : 0 ≤ (d - 0.2) * (log (1.65 + 11) - ∑ i ∈ Finset.range 12, 1 / (1.65 + (i:ℝ))) := by
      rw [show (1.65:ℝ) + 11 = 12.65 by norm_num]
      have s : ∑ i ∈ Finset.range 12, 1 / (1.65 + (i:ℝ)) ≤ 2.41 := by norm_num [Finset.sum_range_succ]
      exact mul_nonneg (by linarith only [d0]) (by linarith only [s, l3])
    linarith only [p1, p2, p3, n1, n2, n3]
  have s7 : (1.896:ℝ) ≤ ∑ i ∈ Finset.range 7, 1 / (1.7 + (i:ℝ)) := by norm_num [Finset.sum_range_succ]
  have s7' : (2.003:ℝ) ≤ ∑ i ∈ Finset.range 7, 1 / (1.55 + (i:ℝ)) := by norm_num [Finset.sum_range_succ]
  have W : ∀ y e : ℝ, 1 ≤ y → 0 ≤ e → y + e / 2 ≤ 1.7 → y + e ≤ 1.85 → lG (y + e) - lG y ≤ 0.2845 * e := by
    intro y e y1 e0 hm hq
    have h := r5_win y1 e0 hm hq
    rw [show (1.85:ℝ) + 7 = 8.85 by norm_num] at h
    refine h.trans (le_trans (mul_le_mul_of_nonneg_left (show log 8.85 - ∑ i ∈ Finset.range 7, 1 / (1.7 + (i:ℝ))
      ≤ 0.2845 by linarith only [u1, s7]) e0) (le_of_eq (by ring)))
  have ub : (d ≤ 0.3 ∧ lG (x + d) - lG x ≤ 0.2845 * d) ∨
      (0.3 ≤ d ∧ lG (x + d) - lG x ≤ 0.0854 + 0.144 * (d - 0.3)) := by
    rcases le_total d 0.3 with h | h
    · exact Or.inl ⟨h, W x d (by linarith only [xl]) (by linarith only [d0]) (by linarith only [xu, h]) xd⟩
    · refine Or.inr ⟨h, ?_⟩
      have p := W (x + d - 0.3) 0.3 (by linarith only [xl, h]) (by norm_num) (by linarith only [xd]) (by linarith only [xd])
      rw [show x + d - 0.3 + 0.3 = x + d by ring] at p
      have q := r5_win (x := x) (d := d - 0.3) (m := 1.55) (q := 1.55) (by linarith only [xl]) (by linarith only [h])
        (by linarith only [xd, h]) (by linarith only [xd])
      rw [show x + (d - 0.3) = x + d - 0.3 by ring, show (1.55:ℝ) + 7 = 8.55 by norm_num] at q
      have q2 := mul_le_mul_of_nonneg_left (show log 8.55 - ∑ i ∈ Finset.range 7, 1 / (1.55 + (i:ℝ)) ≤ 0.144 by
        linarith only [u2, s7']) (show 0 ≤ d - 0.3 by linarith only [h])
      linarith only [p, q, q2]
  have G0 : 0 < Gamma (2 - a) := by rw [← hx]; exact Gamma_pos_of_pos (by linarith only [xl])
  have G1 : 0 < Gamma (2 - b) := by rw [eb]; exact Gamma_pos_of_pos (by linarith only [xl, d0])
  have eF : lG (x + d) - lG x = log (Gamma (2 - b)) - log (Gamma (2 - a)) := by rw [lG, lG, eb, hx]
  obtain ⟨F, hF⟩ : ∃ F, F = log (Gamma (2 - b)) - log (Gamma (2 - a)) := ⟨_, rfl⟩
  rw [eF, ← hF] at lb ub
  have eG : Gamma (2 - a) = Gamma (2 - b) * exp (-F) := by
    rw [hF, neg_sub, exp_sub, exp_log G0, exp_log G1]; field_simp
  constructor
  · have k : exp (-F) ≤ 1.006 := by
      refine le_trans (exp_le_exp.2 (show -F ≤ 0.001 by linarith only [lb])) ?_
      have h := add_one_le_exp (-(0.001:ℝ))
      rw [exp_neg] at h
      have p := exp_pos (0.001:ℝ)
      have := mul_le_mul_of_nonneg_right h p.le
      rw [inv_mul_cancel₀ p.ne'] at this
      linarith only [this]
    rw [eG, mul_comm (1.006:ℝ)]
    exact mul_le_mul_of_nonneg_left k G1.le
  · have key : ∀ t : ℝ, F ≤ t → 0 ≤ t → t ≤ 1 →
        0.934 + 0.8 * (d - 0.2) ≤ (1 - t / 2) ^ 2 * (0.997 + 1.1 * (d - 0.2)) →
        (0.934 + 0.8 * (d - 0.2)) ≤ exp (-F) * (0.997 + 1.1 * (d - 0.2)) := by
      intro t Ft t0 t1 h
      refine h.trans (mul_le_mul_of_nonneg_right ?_ (by linarith only [d0]))
      have k := pow_le_pow_left₀ (show 0 ≤ 1 - t / 2 by linarith only [t1])
        (show 1 - t / 2 ≤ exp (-(t / 2)) by linarith only [add_one_le_exp (-(t / 2))]) 2
      rw [← exp_nat_mul] at k
      refine k.trans (exp_le_exp.2 ?_)
      push_cast; linarith only [Ft]
    have m : (0.934 + 0.8 * (d - 0.2)) ≤ exp (-F) * (0.997 + 1.1 * (d - 0.2)) := by
      rcases ub with ⟨h, u⟩ | ⟨h, u⟩
      · refine key _ u (by linarith only [d0]) (by linarith only [h]) ?_
        have p := mul_nonneg (sub_nonneg.2 d0) (sub_nonneg.2 h)
        nlinarith only [p, d0, h, mul_nonneg p (show 0 ≤ d by linarith only [d0])]
      · refine key _ u (by linarith only [h]) (by linarith only [d1]) ?_
        have p := mul_nonneg (sub_nonneg.2 h) (sub_nonneg.2 d1)
        nlinarith only [p, d1, h, mul_nonneg p (show 0 ≤ d by linarith only [d0])]
    rw [eG]
    have := mul_le_mul_of_nonneg_left m G1.le
    linarith only [this]
end
end Smol1
