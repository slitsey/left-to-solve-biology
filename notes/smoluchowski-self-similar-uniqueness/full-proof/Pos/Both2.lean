import Pos.Both1
import Pos.Region
/-! C1, the past paired with the first three futures (the second short channel). -/
open MeasureTheory Set Filter Topology Real Bio.smoluchowski_self_similar_uniqueness
namespace Smol1
noncomputable section

/-- `j H_j(y)` -/
def Hs (j y : ℝ) : ℝ := ∑' i : ℕ, hc j (i + 1) / (i + 1 + y)
def Dtri (y : ℝ) : ℝ := 0.33 / (1 + y) + 0.42 / (2 + y) + 0.28 / (3 + y)
def Xtri (y : ℝ) : ℝ := (1 / 2 - (1 - y) * Dtri y) / 2
def Etri (y : ℝ) : ℝ := (1 - y) / 2 - 0.33 ^ 2 * y ^ 2 / (0.44 * (1 + y))
  - 0.42 ^ 2 * (1 / 2 + y) ^ 2 / (0.56 * (2 + y)) - 0.28 ^ 2 * (1 + y) ^ 2 / (0.72 * (3 + y))
/-- the loss `L_b(y)` of C1 -/
def Ltri (b y : ℝ) : ℝ := 1 - Dtri y + Xtri y ^ 2 / Etri y - y * Hs b y / b
/-- `K_b = G_b η` -/
def Ktri (b y : ℝ) : ℝ := 1 - b ^ 2 - b * Ltri b y

lemma Etri_pos {y : ℝ} (h1 : -0.43 ≤ y) (h2 : y ≤ 0.40) : 0 < Etri y := by
  have a : (0:ℝ) < 1 + y := by linarith
  have b : (0:ℝ) < 2 + y := by linarith
  have c : (0:ℝ) < 3 + y := by linarith
  have e : Etri y = ((1 - y) / 2 * ((0.44 * (1 + y)) * (0.56 * (2 + y)) * (0.72 * (3 + y)))
      - 0.33 ^ 2 * y ^ 2 * ((0.56 * (2 + y)) * (0.72 * (3 + y)))
      - 0.42 ^ 2 * (1 / 2 + y) ^ 2 * ((0.44 * (1 + y)) * (0.72 * (3 + y)))
      - 0.28 ^ 2 * (1 + y) ^ 2 * ((0.44 * (1 + y)) * (0.56 * (2 + y))))
      / ((0.44 * (1 + y)) * (0.56 * (2 + y)) * (0.72 * (3 + y))) := by
    unfold Etri; field_simp
  rw [e]
  refine div_pos ?_ (by positivity)
  have p : 0 ≤ (y + 0.43) * (0.40 - y) := mul_nonneg (by linarith) (by linarith)
  nlinarith [mul_nonneg p (sq_nonneg y), mul_nonneg p (by linarith : (0:ℝ) ≤ y + 0.43), p, sq_nonneg (y - 0.3),
    sq_nonneg (y ^ 2), mul_nonneg p (by linarith : (0:ℝ) ≤ 0.40 - y)]

/-- the completed square -/
lemma tri_pt {y Y A B0 B1 B2 : ℝ} (h1 : -0.43 ≤ y) (h2 : y ≤ 0.40) :
    0 ≤ (1 - y) / 2 * A ^ 2 + 0.44 * (1 + y) * B0 ^ 2 + 0.56 * (2 + y) * B1 ^ 2 + 0.72 * (3 + y) * B2 ^ 2
      + 2 * 0.33 * y * A * B0 + 2 * 0.42 * (1 / 2 + y) * A * B1 + 2 * 0.28 * (1 + y) * A * B2
      - 2 * Y * (0.44 * B0 + 0.56 * B1 + 0.72 * B2) + (0.5 - 1.03) * Y * A
      + Y ^ 2 * (0.77 + 0.49 + 1 / 3 - 0.77 * (y / (1 + y)) - 0.49 * (y / (2 + y)) - (1 / 3) * (y / (3 + y))
          - Dtri y + Xtri y ^ 2 / Etri y) := by
  have a : (0:ℝ) < 1 + y := by linarith
  have b : (0:ℝ) < 2 + y := by linarith
  have c : (0:ℝ) < 3 + y := by linarith
  have E := Etri_pos h1 h2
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

lemma hc_pos {j : ℝ} (j0 : 0 < j) (j1 : j < 1) (n : ℕ) : 0 < hc j n := by
  have := pf_pos j0 n
  have : (0:ℝ) < 1 - j := by linarith
  rw [hc_eq]; positivity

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
theorem short_tri {b : ℝ} (b0 : 0 < b) (b1 : b ≤ 1 / 3) {M M' Y Y' : ℝ → ℝ} {S : Set ℝ} (cS : S.Countable)
    (cM : Continuous M) (mM' : Measurable M') (M0 : ∀ t, 0 < M t) (dM : ∀ t, t ∉ S → HasDerivAt M (M t * M' t) t)
    (dY : ∀ t, HasDerivAt Y (Y' t) t) (g : ∀ t, -0.43 ≤ M' t / 2 ∧ M' t / 2 ≤ 0.40)
    (i1 : Integrable fun t => M t * Y t ^ 2) (i2 : Integrable fun t => M t * Y' t ^ 2)
    (iK : Integrable fun t => M t * Ktri b (M' t / 2) * Y t ^ 2) :
    ShortLB b 0 M (fun t => Ktri b (M' t / 2)) Y ∧
      Integrable fun t => M t * Y t * ∑' i : ℕ, hc b (i + 1) * (Y t - (i + 1) * Rf (i + 1) Y t) := by
  have b1' : b < 1 := by linarith
  obtain ⟨_, ⟨iA, iYA, dA, eqA⟩, _, iS, iT, _, _, _, fu, le, sH, sG⟩ :=
    pr_shortO (δ := 0.5) (τ := 0) b0 b1' le_rfl one_pos (by norm_num) M0 cS cM mM' dM dY
      (fun t => by linarith [(g t).2]) (fun t => by linarith [(g t).1]) i1 i2
  simp only [add_zero, sub_zero] at iA iYA dA eqA iS iT fu le sH sG
  refine ⟨?_, iS⟩
  have cY : Continuous Y := continuous_iff_continuousAt.2 fun t => (dY t).continuousAt
  set A := Lf 1 Y with hA
  have cA : Continuous A := continuous_iff_continuousAt.2 fun t => (dA t).continuousAt
  -- the three futures
  obtain ⟨c0, j0, d0, e0⟩ := fu 0
  obtain ⟨c1, j1, d1, e1⟩ := fu 1
  obtain ⟨c2, j2, d2, e2⟩ := fu 2
  simp only [Nat.cast_zero, zero_add] at c0 j0 d0
  simp only [Nat.cast_one, Nat.cast_ofNat] at c1 j1 d1 c2 j2 d2
  rw [show (1:ℝ) + 1 = 2 by norm_num] at c1 j1 d1
  rw [show (2:ℝ) + 1 = 3 by norm_num] at c2 j2 d2
  set B0 := Rf 1 Y with hB0
  set B1 := Rf 2 Y with hB1
  set B2 := Rf 3 Y with hB2
  have cB0 : Continuous B0 := continuous_iff_continuousAt.2 fun t => (d0 t).continuousAt
  have cB1 : Continuous B1 := continuous_iff_continuousAt.2 fun t => (d1 t).continuousAt
  have cB2 : Continuous B2 := continuous_iff_continuousAt.2 fun t => (d2 t).continuousAt
  have mM := cM.measurable
  have pair : ∀ u v : ℝ → ℝ, Continuous u → Continuous v → (Integrable fun t => M t * u t ^ 2) →
      (Integrable fun t => M t * v t ^ 2) → Integrable fun t => M t * u t * v t := fun u v cu cv iu iv =>
    (pr_pair one_pos mM M0 cu.measurable cv.measurable iu iv).1
  have iAB0 := pair A B0 cA cB0 iA c0
  have iAB1 := pair A B1 cA cB1 iA c1
  have iAB2 := pair A B2 cA cB2 iA c2
  set f : ℝ → ℝ := fun t => M t * (-A t ^ 2 / 4 + 0.44 * B0 t ^ 2 / 2 + 0.56 * B1 t ^ 2 / 2 + 0.72 * B2 t ^ 2 / 2
      + 0.33 * A t * B0 t + 0.42 * A t * B1 t + 0.28 * A t * B2 t) with hf
  set f' : ℝ → ℝ := fun t => M t * (2 * (M' t / 2) * (-A t ^ 2 / 4 + 0.44 * B0 t ^ 2 / 2 + 0.56 * B1 t ^ 2 / 2
        + 0.72 * B2 t ^ 2 / 2 + 0.33 * A t * B0 t + 0.42 * A t * B1 t + 0.28 * A t * B2 t)
      - A t * (Y t - A t) / 2 + 0.44 * B0 t * (B0 t - Y t) + 0.56 * B1 t * (2 * B1 t - Y t)
      + 0.72 * B2 t * (3 * B2 t - Y t)
      + 0.33 * ((Y t - A t) * B0 t + A t * (B0 t - Y t)) + 0.42 * ((Y t - A t) * B1 t + A t * (2 * B1 t - Y t))
      + 0.28 * ((Y t - A t) * B2 t + A t * (3 * B2 t - Y t))) with hf'
  have df : ∀ t, t ∉ S → HasDerivAt f (f' t) t := fun t ht => by
    have q := ((((((dA t).pow 2).neg.div_const 4).add ((((d0 t).pow 2).const_mul 0.44).div_const 2)).add
      ((((d1 t).pow 2).const_mul 0.56).div_const 2)).add ((((d2 t).pow 2).const_mul 0.72).div_const 2))
    have h := (dM t ht).mul (((q.add (((dA t).const_mul 0.33).mul (d0 t))).add (((dA t).const_mul 0.42).mul (d1 t))).add
      (((dA t).const_mul 0.28).mul (d2 t)))
    refine h.congr_deriv ?_
    simp only [hf', Pi.add_apply, Pi.pow_apply, Pi.mul_apply, Pi.neg_apply]; ring
  have cf : Continuous f := by rw [hf]; fun_prop
  have iff : Integrable f := by
    have k1 := (iA.const_mul (-1/4)).add (c0.const_mul (0.44/2))
    have k2 := k1.add (c1.const_mul (0.56/2))
    have k3 := k2.add (c2.const_mul (0.72/2))
    have k4 := k3.add (iAB0.const_mul 0.33)
    have k5 := k4.add (iAB1.const_mul 0.42)
    have k6 := k5.add (iAB2.const_mul 0.28)
    refine k6.congr (.of_forall fun t => ?_)
    simp only [hf, Pi.add_apply]; ring
  have bm : ∀ (u : ℝ → ℝ), Integrable u → Integrable fun t => (M' t / 2) * u t := fun u iu =>
    iu.bdd_mul (c := 0.43) (mM'.div_const 2).aestronglyMeasurable
      (.of_forall fun t => abs_le.2 ⟨(g t).1, by linarith [(g t).2]⟩)
  have if' : Integrable f' := by
    have h1 := bm _ (iff.const_mul 2)
    have k1 := (iYA.const_mul (-(1/2) - 1.03)).add (iA.const_mul (1/2))
    have k2 := k1.add (c0.const_mul 0.44)
    have k3 := k2.add (c1.const_mul (0.56 * 2))
    have k4 := k3.add (c2.const_mul (0.72 * 3))
    have k5 := k4.add (j0.const_mul (-0.44 + 0.33))
    have k6 := k5.add (j1.const_mul (-0.56 + 0.42))
    have k7 := k6.add (j2.const_mul (-0.72 + 0.28))
    have k8 := k7.add (iAB0.const_mul (-0.33 + 0.33))
    have k9 := k8.add (iAB1.const_mul (-0.42 + 0.42 * 2))
    have h2 := k9.add (iAB2.const_mul (-0.28 + 0.28 * 3))
    refine (h1.add h2).congr (.of_forall fun t => ?_)
    simp only [hf, hf', Pi.add_apply]; ring
  have z := line_zero cS cf df if' iff
  -- unused fractions
  have Zi : ∀ i : ℕ, Integrable fun t => M t * Y t ^ 2 * ((M' t / 2) / (i + 1 + M' t / 2)) := fun i => by
    refine (i1.bdd_mul (c := 1) (f := fun t => (M' t / 2) / (i + 1 + M' t / 2))
      ((mM'.div_const 2).div ((mM'.div_const 2).const_add _)).aestronglyMeasurable
      (.of_forall fun t => ?_)).congr (.of_forall fun t => by ring)
    have hp : (0:ℝ) < i + 1 + M' t / 2 := by linarith [(g t).1, i.cast_nonneg (α := ℝ)]
    rw [norm_div, Real.norm_of_nonneg hp.le, div_le_one hp, Real.norm_eq_abs, abs_le]
    constructor <;> linarith [(g t).1, (g t).2, i.cast_nonneg (α := ℝ)]
  set Z : ℕ → ℝ := fun i => ∫ t, M t * Y t ^ 2 * ((M' t / 2) / (i + 1 + M' t / 2)) with hZ
  set X : ℕ → ℝ := fun i => ∫ t, M t * Y t * (Y t - (i + 1) * Rf (i + 1) Y t) with hX
  have eH : ∀ i : ℕ, ∫ t, M t * Y t ^ 2 * (hc b (i + 1) * (M' t / 2) / (i + 1 + M' t / 2)) = hc b (i + 1) * Z i := fun i => by
    rw [hZ, ← integral_const_mul]; congr 1; funext t; ring
  have eG : ∀ i : ℕ, ∫ t, hc b (i + 1) * (M t * Y t * (Y t - (i + 1) * Rf (i + 1) Y t)) = hc b (i + 1) * X i := fun i =>
    integral_const_mul _ _
  have ZX : ∀ i, Z i ≤ X i := fun i => by
    have h := le i
    rw [eH, eG] at h
    exact le_of_mul_le_mul_left h (hc_pos b0 b1' _)
  simp only [eH] at sH
  simp only [eG] at sG
  have sD := sG.sub sH
  have dom := sum_le_hasSum (Finset.range 3) (fun i _ => by
    have := mul_le_mul_of_nonneg_left (ZX i) (hc_pos b0 b1' (i+1)).le
    linarith) sD
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add] at dom
  obtain ⟨t1, t2, t3⟩ := hc_tri b0.le b1
  have low : b * (0.77 * (X 0 - Z 0) + 0.49 * (X 1 - Z 1) + (1/3) * (X 2 - Z 2))
      ≤ hc b (0+1) * X 0 - hc b (0+1) * Z 0 + (hc b (1+1) * X 1 - hc b (1+1) * Z 1)
        + (hc b (2+1) * X 2 - hc b (2+1) * Z 2) := by
    have a0 := mul_le_mul_of_nonneg_right t1 (sub_nonneg.2 (ZX 0))
    have a1 := mul_le_mul_of_nonneg_right t2 (sub_nonneg.2 (ZX 1))
    have a2 := mul_le_mul_of_nonneg_right t3 (sub_nonneg.2 (ZX 2))
    rw [show (0:ℕ)+1 = 1 from rfl, show 1+1 = 2 from rfl, show 2+1 = 3 from rfl]
    linarith
  -- values of the three terms
  set I := ∫ t, M t * Y t ^ 2 with hI
  have X0 : X 0 = I - ∫ t, M t * Y t * B0 t := by
    rw [hI, ← integral_sub i1 j0, hX]; simp only [Nat.cast_zero, zero_add, ← hB0]; congr 1; funext t; ring
  have X1 : X 1 = I - 2 * ∫ t, M t * Y t * B1 t := by
    rw [hI, ← integral_const_mul, ← integral_sub i1 (j1.const_mul 2), hX]
    simp only [Nat.cast_one, show (1:ℝ) + 1 = 2 by norm_num, ← hB1]; congr 1; funext t; ring
  have X2 : X 2 = I - 3 * ∫ t, M t * Y t * B2 t := by
    rw [hI, ← integral_const_mul, ← integral_sub i1 (j2.const_mul 3), hX]
    simp only [Nat.cast_ofNat, show (2:ℝ) + 1 = 3 by norm_num, ← hB2]; congr 1; funext t; ring
  -- the quadratic form
  set W : ℝ → ℝ := fun t => Dtri (M' t / 2) - Xtri (M' t / 2) ^ 2 / Etri (M' t / 2) with hW
  have eK : ∀ t, Ktri b (M' t / 2) = (1 - b ^ 2 - b) + b * W t + (M' t / 2) * Hs b (M' t / 2) := fun t => by
    simp only [Ktri, Ltri, hW]; field_simp; ring
  have eT : ∀ t, ∑' i : ℕ, hc b (i + 1) * (M' t / 2) / (i + 1 + M' t / 2) = (M' t / 2) * Hs b (M' t / 2) := fun t => by
    rw [Hs, ← tsum_mul_left]; exact tsum_congr fun i => by ring
  simp only [eT] at iT sH
  have iW : Integrable fun t => M t * Y t ^ 2 * W t := by
    refine (((iK.sub (i1.const_mul (1 - b^2 - b))).sub iT).const_mul b⁻¹).congr (.of_forall fun t => ?_)
    have := b0.ne'
    simp only [Pi.sub_apply, eK]; field_simp; ring
  have Z0 := Zi 0
  have Z1 := Zi 1
  have Z2 := Zi 2
  simp only [Nat.cast_zero, zero_add, Nat.cast_one, Nat.cast_ofNat,
    show (1:ℝ) + 1 = 2 by norm_num, show (2:ℝ) + 1 = 3 by norm_num] at Z0 Z1 Z2
  have eZ0 : Z 0 = ∫ t, M t * Y t ^ 2 * ((M' t / 2) / (1 + M' t / 2)) := by
    simp only [hZ, Nat.cast_zero, zero_add]
  have eZ1 : Z 1 = ∫ t, M t * Y t ^ 2 * ((M' t / 2) / (2 + M' t / 2)) := by
    simp only [hZ, Nat.cast_one, show (1:ℝ) + 1 = 2 by norm_num]
  have eZ2 : Z 2 = ∫ t, M t * Y t ^ 2 * ((M' t / 2) / (3 + M' t / 2)) := by
    simp only [hZ, Nat.cast_ofNat, show (2:ℝ) + 1 = 3 by norm_num]
  have pos : 0 ≤ (∫ t, M t * Y t * A t) + (0.77 * (X 0 - Z 0) + 0.49 * (X 1 - Z 1) + (1/3) * (X 2 - Z 2))
      - ∫ t, M t * Y t ^ 2 * W t := by
    have s0 := ((i1.sub j0).sub Z0).const_mul 0.77
    have s1 := ((i1.sub (j1.const_mul 2)).sub Z1).const_mul 0.49
    have s2 := ((i1.sub (j2.const_mul 3)).sub Z2).const_mul (1/3)
    have t1 := iYA.add s0
    have t2 := t1.add s1
    have t3 := t2.add s2
    have t4 := t3.sub iW
    have t5 := t4.add if'
    have h : 0 ≤ ∫ t, (M t * Y t * A t + 0.77 * (M t * Y t ^ 2 - M t * Y t * B0 t - M t * Y t ^ 2 * ((M' t / 2) / (1 + M' t / 2)))
        + 0.49 * (M t * Y t ^ 2 - 2 * (M t * Y t * B1 t) - M t * Y t ^ 2 * ((M' t / 2) / (2 + M' t / 2)))
        + (1/3) * (M t * Y t ^ 2 - 3 * (M t * Y t * B2 t) - M t * Y t ^ 2 * ((M' t / 2) / (3 + M' t / 2)))
        - M t * Y t ^ 2 * W t + f' t) := by
      refine integral_nonneg fun t => ?_
      have q := tri_pt (Y := Y t) (A := A t) (B0 := B0 t) (B1 := B1 t) (B2 := B2 t) (g t).1 (g t).2
      refine (mul_nonneg (M0 t).le q).trans_eq ?_
      simp only [hf', hW]; ring
    erw [integral_add t4 if', integral_sub t3 iW, integral_add t2 s2, integral_add t1 s1, integral_add iYA s0] at h
    rw [z, add_zero] at h
    simp only [integral_const_mul] at h
    erw [integral_sub (i1.sub j0) Z0, integral_sub i1 j0, integral_sub (i1.sub (j1.const_mul 2)) Z1,
      integral_sub i1 (j1.const_mul 2), integral_sub (i1.sub (j2.const_mul 3)) Z2,
      integral_sub i1 (j2.const_mul 3)] at h
    simp only [integral_const_mul] at h
    rw [X0, X1, X2, eZ0, eZ1, eZ2]
    linarith
  -- assemble
  unfold ShortLB
  have lhs : ∫ t, M t * Ktri b (M' t / 2) * Y t ^ 2 = (1 - b ^ 2 - b) * I + b * (∫ t, M t * Y t ^ 2 * W t)
      + ∫ t, M t * Y t ^ 2 * ((M' t / 2) * Hs b (M' t / 2)) := by
    have a := i1.const_mul (1 - b ^ 2 - b)
    have c := iW.const_mul b
    have ac := a.add c
    rw [hI, ← integral_const_mul, ← integral_const_mul]
    erw [← integral_add a c, ← integral_add ac iT]
    congr 1; funext t; rw [eK]; simp only [Pi.add_apply]; ring
  have rhs : ∫ t, M t * Y t * ((1 - b ^ 2 - b) * Y t + b * (1 - 0) * Lf (1 - 0) Y t
        + ∑' i : ℕ, hc b (i + 1) * (Y t - (i + 1 + 0) * Rf (i + 1 + 0) Y t))
      = (1 - b ^ 2 - b) * I + b * (∫ t, M t * Y t * A t)
        + ∫ t, M t * Y t * ∑' i : ℕ, hc b (i + 1) * (Y t - (i + 1) * Rf (i + 1) Y t) := by
    have a := i1.const_mul (1 - b ^ 2 - b)
    have c := iYA.const_mul b
    have ac := a.add c
    rw [hI, ← integral_const_mul, ← integral_const_mul]
    erw [← integral_add a c, ← integral_add ac iS]
    congr 1; funext t; simp only [Pi.add_apply, sub_zero, add_zero, mul_one, ← hA]; ring
  rw [lhs, rhs]
  have dom' := low.trans dom
  simp only [eT] at dom'
  have := mul_nonneg b0.le pos
  linarith
end
end Smol1
