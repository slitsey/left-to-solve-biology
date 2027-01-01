import Pos.Region
/-! C1, the past paired with the first three futures (the second short channel). -/
open MeasureTheory Set Filter Topology Real Bio.smoluchowski_self_similar_uniqueness
namespace Smol1
noncomputable section

def Dtri (y : ℝ) : ℝ := 0.33 / (1 + y) + 0.42 / (2 + y) + 0.28 / (3 + y)
def Xtri (y : ℝ) : ℝ := (1 / 2 - (1 - y) * Dtri y) / 2
def Etri (y : ℝ) : ℝ := (1 - y) / 2 - 0.33 ^ 2 * y ^ 2 / (0.44 * (1 + y))
  - 0.42 ^ 2 * (1 / 2 + y) ^ 2 / (0.56 * (2 + y)) - 0.28 ^ 2 * (1 + y) ^ 2 / (0.72 * (3 + y))
/-- the loss `L_b(y)` of C1 -/
def Ltri (b y : ℝ) : ℝ := 1 - Dtri y + Xtri y ^ 2 / Etri y - y * Hs b y / b
/-- `K_b = G_b η` -/
def Ktri (b y : ℝ) : ℝ := 1 - b ^ 2 - b * Ltri b y

/-- chords of the three convex quotients in `Etri` -/
lemma Etri_pos {y : ℝ} (h1 : -0.55 ≤ y) (h2 : y ≤ 0.40) : 0 < Etri y := by
  have a : (0:ℝ) < 1 + y := by linarith
  have b : (0:ℝ) < 2 + y := by linarith
  have c : (0:ℝ) < 3 + y := by linarith
  have p : 0 ≤ (y + 0.55) * (0.40 - y) := mul_nonneg (by linarith) (by linarith)
  have q0 : y ^ 2 / (1 + y) ≤ (22 - 37 * y) / 63 := by rw [div_le_div_iff₀ a (by norm_num)]; linarith
  have q1 : (1 / 2 + y) ^ 2 / (2 + y) ≤ (91 + 164 * y) / 464 := by rw [div_le_div_iff₀ b (by norm_num)]; linarith
  have q2 : (1 + y) ^ 2 / (3 + y) ≤ (307 + 433 * y) / 833 := by rw [div_le_div_iff₀ c (by norm_num)]; linarith
  have e : Etri y = (1 - y) / 2 - 0.2475 * (y ^ 2 / (1 + y)) - 0.315 * ((1 / 2 + y) ^ 2 / (2 + y))
      - 0.98 / 9 * ((1 + y) ^ 2 / (3 + y)) := by
    unfold Etri; field_simp; ring
  rw [e]; linarith

/-- the completed square -/
lemma tri_pt {y Y A B0 B1 B2 : ℝ} (h1 : -0.6 ≤ y) (E : 0 < Etri y) :
    0 ≤ (1 - y) / 2 * A ^ 2 + 0.44 * (1 + y) * B0 ^ 2 + 0.56 * (2 + y) * B1 ^ 2 + 0.72 * (3 + y) * B2 ^ 2
      + 2 * 0.33 * y * A * B0 + 2 * 0.42 * (1 / 2 + y) * A * B1 + 2 * 0.28 * (1 + y) * A * B2
      - 2 * Y * (0.44 * B0 + 0.56 * B1 + 0.72 * B2) + (0.5 - 1.03) * Y * A
      + Y ^ 2 * (0.77 + 0.49 + 1 / 3 - 0.77 * (y / (1 + y)) - 0.49 * (y / (2 + y)) - (1 / 3) * (y / (3 + y))
          - Dtri y + Xtri y ^ 2 / Etri y) := by
  have a : (0:ℝ) < 1 + y := by linarith
  have b : (0:ℝ) < 2 + y := by linarith
  have c : (0:ℝ) < 3 + y := by linarith
  refine le_of_le_of_eq (b := 0.44 * (1 + y) * (B0 + (0.33 * y * A - 0.44 * Y) / (0.44 * (1 + y))) ^ 2
    + 0.56 * (2 + y) * (B1 + (0.42 * (1 / 2 + y) * A - 0.56 * Y) / (0.56 * (2 + y))) ^ 2
    + 0.72 * (3 + y) * (B2 + (0.28 * (1 + y) * A - 0.72 * Y) / (0.72 * (3 + y))) ^ 2
    + Etri y * (A + Xtri y * Y / Etri y) ^ 2) (by positivity) ?_
  have e1 : Etri y * (A + Xtri y * Y / Etri y) ^ 2
      = Etri y * A ^ 2 + 2 * Xtri y * Y * A + Xtri y ^ 2 / Etri y * Y ^ 2 := by
    have := E.ne'
    field_simp; ring
  rw [e1]
  generalize Xtri y ^ 2 / Etri y = w
  unfold Etri Xtri Dtri
  field_simp
  ring

lemma hc_tri {b : ℝ} (b0 : 0 ≤ b) (b1 : b ≤ 1 / 3) :
    0.77 * b ≤ hc b 1 ∧ 0.49 * b ≤ hc b 2 ∧ (1 / 3) * b ≤ hc b 3 := by
  have e1 : hc b 1 = b * ((1 - b) * (1 + b / 2)) := by
    rw [hc_eq, pf_succ, pf_zero]; push_cast; ring
  have e2 : hc b 2 = b * ((1 - b) * (1 + b / 3) * ((1 + b) / 2)) := by rw [hc_two]; ring
  have e3 : hc b 3 = b * ((1 - b) * (1 + b / 4) * ((1 + b) / 2) * ((2 + b) / 3)) := by
    rw [hc_eq, pf_succ, pf_succ, pf_succ, pf_zero]; push_cast; ring
  have p : 0 ≤ b * (1 / 3 - b) := mul_nonneg b0 (by linarith)
  have q : 0 ≤ b * b * (1 / 3 - b) := mul_nonneg (mul_nonneg b0 b0) (by linarith)
  have r : 0 ≤ b * b * b * (1 / 3 - b) := mul_nonneg (mul_nonneg (mul_nonneg b0 b0) b0) (by linarith)
  refine ⟨?_, ?_, ?_⟩
  · rw [e1, mul_comm]; refine mul_le_mul_of_nonneg_left ?_ b0; nlinarith
  · rw [e2, mul_comm]; refine mul_le_mul_of_nonneg_left ?_ b0; nlinarith
  · rw [e3, mul_comm]; refine mul_le_mul_of_nonneg_left ?_ b0; nlinarith

/-- (F), analytic half: `K_b` is a lower coefficient of the second channel -/
theorem short_tri {b : ℝ} (b0 : 0 < b) (b1 : b ≤ 1 / 3) {M M' Y Y' : ℝ → ℝ} (w : Wgt M M')
    (dY : ∀ t, HasDerivAt Y (Y' t) t) (g : ∀ t, -0.6 ≤ M' t / 2 ∧ M' t / 2 ≤ 0.40 ∧ 0 < Etri (M' t / 2))
    (i1 : Integrable fun t => M t * Y t ^ 2) (i2 : Integrable fun t => M t * Y' t ^ 2)
    (iK : Integrable fun t => M t * Ktri b (M' t / 2) * Y t ^ 2) :
    (Integrable fun t => M t * Y t * ((1 - b ^ 2 - b) * Y t + b * (1 - 0) * Lf (1 - 0) Y t
      + ∑' i : ℕ, hc b (i + 1) * (Y t - (i + 1 + 0) * Rf (i + 1 + 0) Y t))) ∧
    ShortLB b 0 M (fun t => Ktri b (M' t / 2)) Y := by
  have G := short_gen (δ := 0.4) (b * (1 - 0)) b0 (by linarith) le_rfl (by norm_num) w dY one_pos
    (fun t => abs_le.2 ⟨by linarith [(g t).1], by linarith [(g t).2.1]⟩) i1 i2
  obtain ⟨t0, t1, t2⟩ := hc_tri b0.le b1
  refine ⟨G.1, G.2.2 _ 3 (fun i => if i = 0 then b * 0.44 + (hc b 1 - 0.77 * b) else if i = 1 then b * 0.56 + (hc b 2 - 0.49 * b) * 2
    else b * 0.72 + (hc b 3 - 1 / 3 * b) * 3) (fun i => if i = 0 then b * 0.33 else if i = 1 then b * 0.42 else b * 0.28) (b / 2) iK fun t a y B => ?_⟩
  have q := mul_nonneg b0.le (tri_pt (Y := y) (A := a) (B0 := B 0) (B1 := B 1) (B2 := B 2) (g t).1 (g t).2.2)
  have eT : ∑' i : ℕ, hc b (i + 1) * (M' t / 2) / (i + 1 + 0 + M' t / 2) = (M' t / 2) * Hs b (M' t / 2) := by
    rw [Hs, ← tsum_mul_left]; exact tsum_congr fun i => by rw [add_zero]; ring
  have eK : Ktri b (M' t / 2) = (1 - b ^ 2 - b) + b * (Dtri (M' t / 2) - Xtri (M' t / 2) ^ 2 / Etri (M' t / 2))
      + (M' t / 2) * Hs b (M' t / 2) := by
    simp only [Ktri, Ltri]; field_simp; ring
  rw [eT, eK]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, one_ne_zero, ↓reduceIte, Nat.reduceAdd,
    OfNat.ofNat_ne_zero, OfNat.ofNat_ne_one, Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat]
  generalize hx : M' t / 2 = x at q ⊢
  have gx := g t
  rw [hx] at gx
  have hh : M' t = 2 * x := by rw [← hx]; ring
  have p0 : 0 < 1 + x := by linarith [gx.1]
  have p1 : 0 < 2 + x := by linarith [gx.1]
  have p2 : 0 < 3 + x := by linarith [gx.1]
  have r0 := mul_nonneg (sub_nonneg.2 t0) (div_nonneg (sq_nonneg ((1 + x) * B 0 - y)) p0.le)
  have r1 := mul_nonneg (sub_nonneg.2 t1) (div_nonneg (sq_nonneg ((2 + x) * B 1 - y)) p1.le)
  have r2 := mul_nonneg (sub_nonneg.2 t2) (div_nonneg (sq_nonneg ((3 + x) * B 2 - y)) p2.le)
  have f0 : ((1 + x) * B 0 - y) ^ 2 / (1 + x) = (1 + x) * B 0 ^ 2 - 2 * y * B 0 + y ^ 2 * (1 - x / (1 + x)) := by
    field_simp; ring
  have f1 : ((2 + x) * B 1 - y) ^ 2 / (2 + x) = (2 + x) * B 1 ^ 2 - 2 * y * B 1 + y ^ 2 / 2 * (1 - x / (2 + x)) := by
    field_simp; ring
  have f2 : ((3 + x) * B 2 - y) ^ 2 / (3 + x) = (3 + x) * B 2 ^ 2 - 2 * y * B 2 + y ^ 2 / 3 * (1 - x / (3 + x)) := by
    field_simp; ring
  rw [f0] at r0
  rw [f1] at r1
  rw [f2] at r2
  rw [hh]
  norm_num [show (1:ℝ) + 1 = 2 by norm_num, show (2:ℝ) + 1 = 3 by norm_num]
  linarith
end
end Smol1
