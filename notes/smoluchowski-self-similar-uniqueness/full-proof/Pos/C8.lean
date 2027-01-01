import Pos.C8b
import Pos.Both
import Pos.C8c
import Pos.BothScalar
/-! C8: `.85 ≤ a ≤ .87`, `b ≥ .118` (PAPER.md 4346-4672). -/
open MeasureTheory Set Filter Topology Real Bio.smoluchowski_self_similar_uniqueness
namespace Smol1
noncomputable section

/-- `q_c < .150` -/
lemma c8_qc {a b : ℝ} (ha : 0.85 ≤ a) (hb : 0 < b) (b1 : b ≤ 0.15) :
    (1.40:ℝ) ^ (-(a / b)) ≤ 0.150 ∧ 17 / 3 ≤ a / b := by
  have p : 17 / 3 ≤ a / b := by rw [le_div_iff₀ hb]; linarith
  refine ⟨?_, p⟩
  refine (rpow_le_rpow_of_exponent_le (by norm_num) (neg_le_neg p)).trans ?_
  refine le_of_pow_le_pow_left₀ (by norm_num : (3:ℕ) ≠ 0) (by norm_num) ?_
  rw [← rpow_natCast ((1.40:ℝ) ^ (-(17 / 3 : ℝ))) 3, ← rpow_mul (by norm_num),
    show -(17 / 3 : ℝ) * (3:ℕ) = -((17:ℕ) : ℝ) by norm_num, rpow_neg (by norm_num), rpow_natCast]
  norm_num

/-- the facts about `Q_*` on the two sides of the cutoff -/
lemma c8_Qf {a b q : ℝ} (hb : 0 < b) (b1 : b ≤ 0.15) (ha : 0.85 ≤ a) (q0 : 0 < q) :
    (q < 1.40 ^ (-(a / b)) ∧ Qst a b 1.40 q - q ≤ 0.150 / 17 ∧ q ≤ Qst a b 1.40 q ∧
        q ≤ 0.150 * fQ a b 1.40 q ^ 5 ∧ q ≤ 0.150) ∨
    (1.40 ^ (-(a / b)) ≤ q ∧ Qst a b 1.40 q = q ∧ fQ a b 1.40 q = 1) := by
  have a0 : 0 < a := by linarith
  obtain ⟨qc, p⟩ := c8_qc ha hb b1
  have p0 : 0 < a / b := by linarith
  have qc0 : (0:ℝ) < 1.40 ^ (-(a / b)) := rpow_pos_of_pos (by norm_num) _
  have K := K_cost (a := a) (b := b) (F := 1.40) (q := q) hb (by linarith) (by norm_num) q0
  have e1 : b / a = (a / b)⁻¹ := by rw [inv_div]
  have root : (1.40 ^ (-(a / b)) : ℝ) ^ (b / a) = 1.40⁻¹ := by
    rw [e1, ← rpow_mul (by norm_num), neg_mul, mul_inv_cancel₀ p0.ne', rpow_neg_one]
  rcases lt_or_ge q (1.40 ^ (-(a / b))) with c | c
  · left
    have f1 : 1.40 * q ^ (b / a) < 1 := by
      have := rpow_lt_rpow q0.le c (div_pos hb a0)
      rw [root] at this
      have := mul_lt_mul_of_pos_left this (show (0:ℝ) < 1.40 by norm_num)
      rwa [mul_inv_cancel₀ (by norm_num)] at this
    have fe : fQ a b 1.40 q = 1.40 * q ^ (b / a) := min_eq_right f1.le
    have f0 : 0 ≤ 1.40 * q ^ (b / a) := mul_nonneg (by norm_num) (rpow_nonneg q0.le _)
    refine ⟨c, ?_, by linarith [K.1], ?_, c.le.trans qc⟩
    · refine K.2.1.trans ?_
      rw [div_le_iff₀ (by linarith)]
      linarith
    · have fp : (1.40 * q ^ (b / a)) ^ (a / b) = 1.40 ^ (a / b) * q := by
        rw [mul_rpow (by norm_num) (rpow_nonneg q0.le _), e1, rpow_inv_rpow q0.le p0.ne']
      have qq : q = 1.40 ^ (-(a / b)) * (1.40 * q ^ (b / a)) ^ (a / b) := by
        rw [fp, ← mul_assoc, ← rpow_add (by norm_num), neg_add_cancel, rpow_zero, one_mul]
      have pw : (1.40 * q ^ (b / a)) ^ (a / b) ≤ (1.40 * q ^ (b / a)) ^ 5 := by
        rcases f0.eq_or_lt with z | z
        · rw [← z, zero_rpow p0.ne']; norm_num
        rw [← rpow_natCast _ 5]
        exact rpow_le_rpow_of_exponent_ge z f1.le (by push_cast; linarith)
      rw [fe]
      refine qq.le.trans (mul_le_mul qc pw (rpow_nonneg f0 _) (by norm_num))
  · right
    have e : Qst a b 1.40 q = q := by unfold Qst; rw [if_neg (not_lt.2 c)]
    refine ⟨c, e, min_eq_left ?_⟩
    have := rpow_le_rpow qc0.le c (div_pos hb a0).le
    rw [root] at this
    have := mul_le_mul_of_nonneg_left this (show (0:ℝ) ≤ 1.40 by norm_num)
    rwa [mul_inv_cancel₀ (by norm_num)] at this

/-- below the cutoff: the right side of (1) is at least `.078` (PAPER.md 4415-4430) -/
lemma c8_below {a b q f γ n σ δ S w : ℝ} (ha : 0.85 ≤ a) (ha' : a ≤ 0.87) (hA : 1.080 ≤ Aa a)
    (t : 1 - (1 / a - a) ≤ 0.721) (f0 : 0 ≤ f) (f1 : f ≤ 1) (n0 : 0.13 ≤ n) (wn : w - n ≤ 0.87)
    (eγ : γ = σ + (1 - f) * (n - w) / 2 - δ) (γ0 : -0.086 ≤ γ) (γ1 : γ ≤ 0.60) (D0 : 0.2588 ≤ a - b - σ)
    (D1 : a - b - σ ≤ 0.31) (S0 : 0 ≤ S) (d0 : -0.0135 ≤ δ) (d1 : δ ≤ 0.07) (q0 : 0 ≤ q) (q5 : q ≤ 0.150 * f ^ 5) :
    0.078 ≤ Aa a * ((a - b - σ) + n * f / 2 + S + δ)
      - q * ((1 - (1 / a - a)) + (a - b - γ) * (Hs a γ / a)) := by
  have a0 : 0 < a := by linarith
  have Hg := c8_Hneg ha ha' γ0
  have Hg0 := c8_Hs0 (a := a) (y := γ) a0 (by linarith) (by linarith)
  have dγ : a - b - γ ≤ 0.825 - 0.425 * f := by
    have m : (1 - f) * (w - n) ≤ (1 - f) * 0.87 := mul_le_mul_of_nonneg_left wn (by linarith)
    have e : a - b - γ = (a - b - σ) + δ + (1 - f) * (w - n) / 2 := by rw [eγ]; ring
    linarith
  have nf : 0.13 * f / 2 ≤ n * f / 2 :=
    div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right n0 f0) (by norm_num)
  have lhs : 1.080 * (0.2453 + 0.065 * f) ≤ Aa a * ((a - b - σ) + n * f / 2 + S + δ) :=
    mul_le_mul hA (by linarith) (by linarith) (by linarith)
  have m1 : (a - b - γ) * (Hs a γ / a) ≤ (0.825 - 0.425 * f) * 1.38 := mul_le_mul dγ Hg Hg0 (by linarith)
  have m2 : (1 - (1 / a - a)) + (a - b - γ) * (Hs a γ / a) ≤ 0.721 + 1.38 * (0.825 - 0.425 * f) := by
    linarith
  have pos : 0 ≤ 0.721 + 1.38 * (0.825 - 0.425 * f) := by linarith
  have rhs := (mul_le_mul_of_nonneg_left m2 q0).trans (mul_le_mul_of_nonneg_right q5 pos)
  have num := c8_low_num f0 f1
  linarith

/-- (3) above the cutoff, from `q_c` through `.34` directly and from (4) beyond -/
lemma c8_three {a b P q u w M Λ δ x l r : ℝ} (h : Adm a b P q u w M) (ha : 0.85 ≤ a) (ha' : a ≤ 0.87)
    (h2 : 0.118 ≤ b) (b1 : b ≤ 0.15) (x0 : 0 ≤ x) (x1 : x ≤ 0.02) (hl : l = 1 - 20 * x) (hr : r = c8_r (log P))
    (eδ : δ = l * (r * (1 - u - b) / 2)) (La : 0.70 ≤ Λ) (Lb : Λ ≤ 0.856) (d0 : -0.0135 ≤ δ)
    (qZ : q ≤ 0.423) (hQ : w ≤ 0.13 → q ≤ c8_Q w) (L201 : |c8_L (log P)| ≤ 0.201)
    (S0 : 0 ≤ c8_S b P u w Λ δ) :
    0.9783 * q - 0.358 - (4.10 * q - 1.21) * x + 0.575 * l * c8_L (log P) ^ 2
      < c8_S b P u w Λ δ + min δ (0.49 * δ) := by
  have l0 : 0.6 ≤ l := by rw [hl]; linarith
  have l1 : l ≤ 1 := by rw [hl]; linarith
  have l00 : 0 ≤ l := by linarith
  have u1 := h.u1.le
  have rbd := c8_r_bd (log P)
  rw [← hr] at rbd
  have gb : 0.30 ≤ q → 0 ≤ δ := fun c => by
    rcases c8_gb h ha ha' h2 b1 c with z0 | g23
    · rw [eδ, hr, z0]; simp
    · rw [eδ]
      exact mul_nonneg l00 (div_nonneg (mul_nonneg rbd.1 (by linarith)) (by norm_num))
  rcases le_or_gt q 0.34 with c | c
  · exact c8_mid x0 x1 l00 l1 L201 c S0 d0 gb
  obtain ⟨δ1, hδ1⟩ : ∃ δ1, δ1 = r * (1 - u - b) / 2 := ⟨_, rfl⟩
  rw [← hδ1] at eδ
  have rg : r = 0 ∨ 0.23 ≤ 1 - u := by
    rw [hr]; exact c8_gb h ha ha' h2 b1 (by linarith)
  have δ10 : 0 ≤ δ1 := by
    rcases rg with z0 | g23
    · rw [hδ1, z0]; simp
    · rw [hδ1]; exact div_nonneg (mul_nonneg rbd.1 (by linarith)) (by norm_num)
  have dn : 0 ≤ δ := by rw [eδ]; exact mul_nonneg l00 δ10
  have d2 : 2 * δ ≤ r * (1 - u) := by
    have m1 := mul_le_mul_of_nonneg_right l1 δ10
    have m2 := mul_le_mul_of_nonneg_left (show 1 - u - b ≤ 1 - u by linarith) rbd.1
    have e : δ1 * 2 = r * (1 - u - b) := by rw [hδ1]; ring
    linarith
  have four : 0.7733 * q - 0.2975 < c8_S b P u w Λ δ ∧
      0.9783 * q - 0.358 + 0.575 * c8_L (log P) ^ 2 < c8_S b P u w Λ δ + 0.49 * δ1 := by
    rcases lt_or_ge P 0.20 with p | p
    · have F := c8_small h ha ha' h2 b1 c.le qZ hQ La Lb dn (by rw [← hr]; exact d2) p
      rw [← hr] at F
      refine ⟨F.1, F.2.trans_eq ?_⟩
      rw [hδ1]; ring
    · have rz : r = 0 := by rw [hr]; exact (c8_r_of h.P0).2.2.2.2 p
      have F := c8_big h ha ha' h2 b1 c.le qZ p La Lb dn (by rw [← rz]; exact d2)
      have z1 : δ1 = 0 := by rw [hδ1, rz]; ring
      rw [z1, mul_zero, add_zero]
      exact F
  have := c8_high (q := q) (x := x) (l := l) (L := c8_L (log P)) (S := c8_S b P u w Λ δ) (δ1 := δ1) hl l00 l1
    δ10 four.1 four.2
  rw [← eδ] at this
  exact this

/-- above the cutoff: (3) gives the sign (PAPER.md 4432-4474) -/
lemma c8_abv {a b P q u w M σ Λ δ S x l r C2 : ℝ} (h : Adm a b P q u w M) (ha : 0.85 ≤ a) (ha' : a ≤ 0.87)
    (h2 : 0.118 ≤ b) (b1 : b ≤ 0.15) (x0 : 0 ≤ x) (x1 : x ≤ 0.02) (hx : x = 0.87 - a) (hl : l = 1 - 20 * x)
    (hr : r = c8_r (log P)) (eδ : δ = l * (r * (1 - u - b) / 2)) (La : 0.70 ≤ Λ) (Lb : Λ ≤ 0.856)
    (s0 : 0.43 ≤ σ) (Da : 0.293 - 1.71 * x ≤ a - b - σ) (Db : a - b - σ ≤ 0.31)
    (Sv : S = c8_S b P u w Λ δ) (S0 : 0 ≤ S) (d0 : -0.0135 ≤ δ) (dub : δ ≤ 0.08) (qZ : q ≤ 0.423)
    (hQ : w ≤ 0.13 → q ≤ c8_Q w) (L201 : |c8_L (log P)| ≤ 0.201) (C0 : 0 ≤ C2) (lC : l * C2 ≤ 1.45) :
    C2 * q * (exp (l * c8_L (log P)) + exp (-(l * c8_L (log P))) - 2)
      < Aa a * ((a - b - σ) + (1 - a) / 2 + S + δ)
        - q * ((1 - (1 / a - a)) + (a - b - σ + δ) * (Hs a (σ - δ) / a)) := by
  have a0 : 0 < a := by linarith
  have l0 : 0.6 ≤ l := by rw [hl]; linarith
  have l1 : l ≤ 1 := by rw [hl]; linarith
  have hA := c8_A ha ha'
  rw [← hx] at hA
  have t := (c8_t ha ha').2
  rw [← hx] at t
  have nx : 1 - a = 0.13 + x := by rw [hx]; ring
  have Hg0 := c8_Hs0 (a := a) (y := σ - δ) a0 (by linarith) (by linarith)
  have Hσ0 := c8_Hs0 (a := a) (y := σ) a0 (by linarith) (by linarith)
  have Hσ := c8_Hsig (a := a) (y := σ) ha ha' s0
  rw [← hx] at Hσ
  have Hpos : 0 ≤ δ → Hs a (σ - δ) / a ≤ Hs a σ / a + 0.24 * δ := fun c => by
    have := c8_Hdiff (a := a) (y1 := σ - δ) (y2 := σ) ha ha' (by linarith) (by linarith)
    rw [show σ - (σ - δ) = δ by ring] at this
    exact this
  have Hneg : δ < 0 → Hs a (σ - δ) / a ≤ Hs a σ / a := fun c =>
    div_le_div_of_nonneg_right (Hs_anti a0 (by linarith) (y := σ) (y' := σ - δ) (by linarith) (by linarith)) a0.le
  have three := c8_three h ha ha' h2 b1 x0 x1 hl hr eδ La Lb d0 qZ hQ L201 (Sv ▸ S0)
  rw [← Sv] at three
  exact c8_above (A := Aa a) (D := a - b - σ) (n := 1 - a) (S := S) (δ := δ) (q := q) (t := 1 - (1 / a - a))
    (Hg := Hs a (σ - δ) / a) (Hs0 := Hs a σ / a) (C2 := C2) (l := l) (L := c8_L (log P)) x0 x1 hA nx Da Db S0 d0
    dub h.Q0.le qZ t Hg0 Hσ0 Hσ Hpos Hneg l0 l1 L201 C0 lC three

/-- the scalar obligation at one point -/
lemma c8_pt {a b P q u w M : ℝ} (hb : 0 < b) (hab : b < a) (hs : a + b < 1) (ha : 0.85 ≤ a) (ha' : a ≤ 0.87)
    (h2 : 0.118 ≤ b) (pt : Pt a b P q u w M)
    (hlog : w ≤ 1 - a → q ≤ 0.423 * (w / (1 - a)) ^ (1 - a) * ((1 - w) / a) ^ a) :
    let k := 1 - (a - b)
    let z := (a - b) * (1 - a ^ 2) / a
    Good a b 1.40 (z / (k + z)) (c8_corr (1 - 20 * (0.87 - a))) (fun ρ => (k + z) ^ 2 / (4 * (k - z)) * (1 - ρ) ^ 2)
      P q u w := by
  intro k z
  have h := pt.adm
  have a0 : 0 < a := by linarith
  have b1 : b ≤ 0.15 := by linarith
  have bn : b ≤ 1 - a := by linarith
  have b0 : 0 ≤ b := hb.le
  have qZ : q ≤ 0.423 := ((q_table pt).2.2.2.1 (by linarith) ha').1
  obtain ⟨kz, s0, s1⟩ := c8_sig ha ha' h2 bn
  obtain ⟨La, Lb⟩ := c8_Lam ha ha' h2 bn
  obtain ⟨Da, Db⟩ := c8_D ha ha' h2 bn
  have H := c8_h ha ha' h2
  have LC := c8_lamC ha ha' h2 bn
  change 0 < k + z at kz
  change 0.43 ≤ z / (k + z) at s0
  change z / (k + z) < 0.50 at s1
  change 0.70 ≤ 1 + (a - b) - 2 * (z / (k + z)) at La
  change 1 + (a - b) - 2 * (z / (k + z)) ≤ 0.856 at Lb
  change 0.293 - 1.71 * (0.87 - a) ≤ a - b - z / (k + z) at Da
  change a - b - z / (k + z) ≤ 0.31 at Db
  change 0.0378 - 0.45 * (0.87 - a) ≤ k - z at H
  change (1 - 20 * (0.87 - a)) * (k + z) ^ 2 ≤ 5.8 * (k - z) at LC
  obtain ⟨σ, hσ⟩ : ∃ σ, σ = z / (k + z) := ⟨_, rfl⟩
  rw [← hσ] at s0 s1 La Lb Da Db ⊢
  obtain ⟨x, hx⟩ : ∃ x, x = 0.87 - a := ⟨_, rfl⟩
  rw [← hx] at H LC Da ⊢
  have x0 : 0 ≤ x := by linarith
  have x1 : x ≤ 0.02 := by linarith
  obtain ⟨l, hl⟩ : ∃ l, l = 1 - 20 * x := ⟨_, rfl⟩
  rw [← hl] at LC ⊢
  have l0 : 0.6 ≤ l := by rw [hl]; linarith
  have l1 : l ≤ 1 := by rw [hl]; linarith
  have l00 : 0 ≤ l := by linarith
  obtain ⟨n, hn⟩ : ∃ n, n = 1 - a := ⟨_, rfl⟩
  have nx : n = 0.13 + x := by rw [hn, hx]; ring
  have n0 : 0.13 ≤ n := by linarith
  have n1 : n ≤ 0.15 := by linarith
  obtain ⟨f, hf⟩ : ∃ f, f = fQ a b 1.40 q := ⟨_, rfl⟩
  have fbd := fQ_bd (a := a) (b := b) (F := 1.40) (q := q) (by norm_num) h.Q0
  rw [← hf] at fbd
  obtain ⟨f0, f1⟩ := fbd
  have w0 := h.w0.le
  have wu := h.wu
  have u1 := h.u1.le
  have g0 : 0 ≤ 1 - u := by linarith
  obtain ⟨r, hr⟩ : ∃ r, r = c8_r (log P) := ⟨_, rfl⟩
  have rbd := c8_r_bd (log P)
  rw [← hr] at rbd
  obtain ⟨δ, hδ⟩ : ∃ δ, δ = dlt b (c8_corr l) P u := ⟨_, rfl⟩
  have eδ : δ = l * (r * (1 - u - b) / 2) := by
    rw [hδ, dlt, c8_corr_beta, ← hr]; ring
  have rl : l * r ≤ 0.14 := by
    have := mul_le_mul l1 rbd.2 rbd.1 zero_le_one
    linarith
  have rl0 : 0 ≤ l * r := mul_nonneg l00 rbd.1
  have d0 : -0.0135 ≤ δ := by
    have m1 := mul_le_mul_of_nonneg_left (show -0.15 ≤ 1 - u - b by linarith) rl0
    have e : δ = (l * r) * (1 - u - b) / 2 := by rw [eδ]; ring
    linarith
  have d1 : δ ≤ 0.07 * (1 - u) := by
    have m1 := mul_le_mul_of_nonneg_left (show 1 - u - b ≤ 1 - u by linarith) rl0
    have m2 := mul_le_mul_of_nonneg_right rl g0
    have e : δ = (l * r) * (1 - u - b) / 2 := by rw [eδ]; ring
    linarith
  obtain ⟨Λ, hΛ⟩ : ∃ Λ, Λ = 1 + (a - b) - 2 * σ := ⟨_, rfl⟩
  rw [← hΛ] at La Lb
  obtain ⟨γ, hγ⟩ : ∃ γ, γ = gmA a b 1.40 σ (c8_corr l) P q u w := ⟨_, rfl⟩
  obtain ⟨y, hy⟩ : ∃ y, y = gmB a b 1.40 σ (c8_corr l) P q u w := ⟨_, rfl⟩
  have eγ : γ = σ + (1 - f) * (n - w) / 2 - δ := by
    rw [hγ, hn, hf, hδ]; rfl
  have eγb : y = -(Λ - (1 - u) - f * w - (1 - f) * n + 2 * δ) / 2 := by
    rw [hy, hΛ, hn, hf, hδ]; rfl
  have G := c8_gam (σ := σ) (f := f) (n := n) (w := w) (u := u) (δ := δ) (Λ := Λ) s0 s1 f0 f1 n0 n1 w0 wu u1
    d0 d1 La Lb
  rw [← eγ, ← eγb] at G
  obtain ⟨⟨γ0, γ1⟩, ⟨y0, y1⟩⟩ := G
  unfold Good
  rw [← hγ, ← hy]
  refine ⟨⟨by linarith, by linarith⟩, ⟨y0, by linarith⟩, ?_⟩
  -- eta and `S ≥ 0`
  have η74 : 0.74 ≤ etaB b y := by
    have hH : max (-2 * y) 0 ≤ 0.856 := by
      refine max_le ?_ (by norm_num)
      have : 0 ≤ f * w := mul_nonneg f0 w0
      have : 0 ≤ (1 - f) * n := mul_nonneg (by linarith) (by linarith)
      rw [eγb]
      have := d1
      linarith
    have E := c8_eta_ge (H := 0.856) h2 b1 y0 (by linarith) hH (by norm_num)
    exact E.2.trans E.1
  have S0 : 0 ≤ etaB b y * P - f * w / 2 :=
    c8_S0 (q := q) (e := b / a) η74 h.P0.le f0 w0 (by rw [hf]; exact min_le_right _ _) (P_ge h hb a0)
  obtain ⟨S, hS⟩ : ∃ S, S = etaB b y * P - f * w / 2 := ⟨_, rfl⟩
  rw [← hS] at S0
  have hA := c8_A ha ha'
  rw [← hx] at hA
  have t := (c8_t ha ha').2
  rw [← hx] at t
  have A0 : 0 ≤ Aa a := by linarith
  have eN : Ncost a b 1.40 σ (c8_corr l) P q u w
      = Aa a * ((a - b - σ) + n * f / 2 + S + δ)
        - q * ((1 - (1 / a - a)) + (a - b - γ) * (Hs a γ / a)) := by
    unfold Ncost
    rw [← hγ, ← hy, ← hf, ← hδ, ← hn, ← hS]
    rfl
  have L201 : |c8_L (log P)| ≤ 0.201 := by
    have := c8_L_bd (log P)
    exact abs_le.2 ⟨this.1, this.2.trans (by norm_num)⟩
  have kmz : 0 < k - z := by linarith
  obtain ⟨C2, hC2⟩ : ∃ C2, C2 = (k + z) ^ 2 / (4 * (k - z)) := ⟨_, rfl⟩
  rw [← hC2]
  have C0 : 0 ≤ C2 := by rw [hC2]; exact div_nonneg (sq_nonneg _) (by linarith)
  have lC : l * C2 ≤ 1.45 := by
    rw [hC2, mul_div_assoc', div_le_iff₀ (by linarith)]
    linarith
  have eQ : Qtl a b 1.40 (c8_corr l) P q = Qst a b 1.40 q * exp (l * c8_L (log P)) := by
    rw [Qtl, c8_corr_B]
  rw [eQ, eN]
  rcases c8_Qf (q := q) hb b1 ha h.Q0 with ⟨_, dQ, qQ, q5, q15⟩ | ⟨_, eQs, ef⟩
  · -- below the cutoff
    have Q0 : 0 < Qst a b 1.40 q := h.Q0.trans_le qQ
    have cost := c8_cost_low (C2 := C2) Q0 h.Q0.le qQ q15 dQ l0 l1 L201 C0 lC
    refine cost.trans_le ?_
    exact c8_below ha ha' (by linarith) (by linarith) f0 f1 n0 (by linarith) eγ γ0 γ1 (by linarith) Db S0 d0
      (by linarith) h.Q0.le (hf ▸ q5)
  · -- above the cutoff
    have eγ1 : γ = σ - δ := by rw [eγ, hf, ef]; ring
    have yv : y = -(Λ - (1 - u) - w + 2 * δ) / 2 := by rw [eγb, hf, ef]; ring
    have Sv : S = c8_S b P u w Λ δ := by unfold c8_S; rw [hS, yv, hf, ef]; ring
    have dub : δ ≤ 0.08 := by linarith
    have hQ : w ≤ 0.13 → q ≤ c8_Q w := fun c13 =>
      c8_logistic_Q ha ha' h.w0 c13 h.Q0 (by
        have := hlog (by linarith)
        exact this)
    have key := c8_abv h ha ha' h2 b1 x0 x1 hx hl hr eδ La Lb s0 Da Db Sv S0 d0 dub qZ hQ L201 C0 lC
    rw [← hn, ← eγ1] at key
    have eC : q * exp (l * c8_L (log P)) * (C2 * (1 - q / (q * exp (l * c8_L (log P)))) ^ 2)
        = C2 * q * (exp (l * c8_L (log P)) + exp (-(l * c8_L (log P))) - 2) := by
      rw [exp_neg]
      have := h.Q0.ne'
      have := (exp_pos (l * c8_L (log P))).ne'
      field_simp; ring
    rw [eQs, eC, hf, ef, mul_one]
    have e : a - b - γ = (a - b - σ) + δ := by rw [eγ1]; ring
    rw [e]
    exact key

theorem C8 {a b : ℝ} (hb : 0 < b) (hab : b < a) (hs : a + b < 1) (h : 0.85 ≤ a) (h' : a ≤ 0.87) (h2 : 0.118 ≤ b) :
    InjAt a b := by
  have a0 : 0 < a := by linarith
  have b13 : b ≤ 1 / 3 := by linarith
  have bn : b ≤ 1 - a := by linarith
  have H := c8_h h h' h2
  have kz : (a - b) * (1 - a ^ 2) / a < 1 - (a - b) := by linarith
  have t1 : 1 / a - a < 1 := by
    have := (c8_t h h').1
    linarith
  refine inj_rank_gen (F := 1.40) hb hab hs b13 (by norm_num) (c8_corr (1 - 20 * (0.87 - a))) kz t1 fun φ p t => ?_
  have pt : ∀ s, ∃ M, Pt a b (Pp a b (dens φ) s) (Qp a b (dens φ) s) (sl a (dens φ) s) (sl b (dens φ) s) M :=
    fun s => ⟨_, adm hb hab hs p s, fun c0 c1 c00 c10 tan => ⟨ceil_tan hb hab hs p c00 c10 tan s,
      slope_W hb hab hs p (fun r => ceil_tan hb hab hs p c00 c10 tan r) s⟩⟩
  have qZ : ∀ s, Qp a b (dens φ) s ≤ 0.423 := fun s => by
    obtain ⟨M, m⟩ := pt s
    exact ((q_table m).2.2.2.1 (by linarith) h').1
  obtain ⟨M, m⟩ := pt t
  exact (c8_pt hb hab hs h h' h2 m (fun wn => c8_slope_log hb hab hs p qZ t wn)).w

end
end Smol1
