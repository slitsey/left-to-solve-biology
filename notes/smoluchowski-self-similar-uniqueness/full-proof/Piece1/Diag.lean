import Piece1.JForm
import Piece1.Energy

/-! The positive diagonal `0 < α = β < 1/2`. -/
open MeasureTheory Set Filter Topology Real Bio.smoluchowski_self_similar_uniqueness
open scoped ENNReal
namespace Smol1
noncomputable section

/-- `p = A(e^x)/e^x` for one profile, with its derivative. -/
lemma dg_side {α : ℝ} {ρ : Measure ℝ} (h0 : 0 < α) (h1 : α < 1 / 2) (R : WP α α ρ) : ∃ p p' : ℝ → ℝ,
  (∀ x, p x = Tr ρ α (exp x) / exp x ∧ HasDerivAt p (p' x) x ∧ 0 ≤ p x ∧ p x ≤ Mom ρ (1 + α) ∧ p' x ≤ 0 ∧ -p x ≤ p' x ∧
   Um α ρ x = exp ((1 - α) * x) * p x ^ 2) ∧ Bd (1 - α) α (Um α ρ) ∧ HasMom ρ (1 + α) := by
 have M := fun q => moments_pos (p := q) h0 le_rfl (by linarith) R
 have := R.sfin
 have pos := R.pos
 have ia := M (1 + α) (by linarith) (by linarith)
 have i1 := M (1 + 0) (by norm_num) (by norm_num)
 have i2 := M (1 + 1) (by norm_num) (by norm_num)
 refine ⟨fun x => Tr ρ α (exp x) / exp x, fun x => Td ρ α (exp x) - Tr ρ α (exp x) / exp x, fun x => ?_, ?_, ia⟩
 · have s0 := exp_pos x
   have t0 : 0 ≤ Td ρ α (exp x) := integral_nonneg_of_ae (pos.mono fun x hx => by positivity)
   have e := (integral_nonneg_of_ae (pos.mono fun y hy => mul_nonneg (ed_pos (mul_pos s0 hy)).le
    (rpow_nonneg hy.le α))).trans_eq (ed_int pos s0 ia).2
   have k := (integral_nonneg_of_ae (pos.mono fun y hy => mul_nonneg (k1_pos (mul_pos s0 hy)).le
    (rpow_nonneg hy.le α))).trans_eq (k1_int pos s0 ia).2
   refine ⟨rfl, (((tr_deriv pos s0 ia).comp x (hasDerivAt_exp x)).div (hasDerivAt_exp x) s0.ne').congr_deriv (by
    simp only [Function.comp]; field_simp), div_nonneg (ra_tr_pos R s0 ia).le s0.le, (div_le_iff₀ s0).2 (by linarith),
    sub_nonpos.2 ((le_div_iff₀ s0).2 (by linarith)), by linarith, ?_⟩
   rw [Um_eq R ia ia i2, sq]
 · have := Um_bd (l := α) pos zero_le_one le_rfl i1 i2 (M 1 le_rfl (by norm_num))
   rwa [add_sub_cancel_left] at this

theorem D_matched {α : ℝ} (h0 : 0 < α) (h1 : α < 1 / 2) {μ ν : Measure ℝ} (P : WP α α μ) (Q : WP α α ν)
  (h : Mom μ (1 + α) = Mom ν (1 + α)) : μ = ν := by
 obtain ⟨p, p', hp, Bp, iμ⟩ := dg_side h0 h1 P
 obtain ⟨q, q', hq, Bq, iν⟩ := dg_side h0 h1 Q
 have := P.sfin
 have := Q.sfin
 have pμ := P.pos
 have pν := Q.pos
 have α0 : -1 < α := by linarith
 have α1 : α < 1 := by linarith
 have n0 : 0 < 1 - α := by linarith
 have BU := Bp.sub Bq
 have U0 : ∫ x, (Um α μ x - Um α ν x) = 0 := by
  rw [integral_sub (Bp.int n0 h0) (Bq.int n0 h0), Um_total pμ α0 α1 iμ, Um_total pν α0 α1 iν, h, sub_self]
 set U := fun x => Um α μ x - Um α ν x
 have id6 : ∀ x, Tr μ α (exp x) / exp x - Tr ν α (exp x) / exp x = (∫ w in Ioi 0, Kk α w * U (x + w)) + cpst α * Kc 1 U x
   + cst α * ∫ y in Ioi x, U y := en_factor pμ pν α0 α1 iμ iν n0 h0 α1 Bp Bq
 suffices z : ∀ x, U x = 0 from Um_inj pμ pν α0 α1 iμ iν fun x => sub_eq_zero.1 (z x)
 have eU : ∀ x, U x = exp ((1 - α) * x) * (p x ^ 2 - q x ^ 2) := fun x => by
  simp only [U]; rw [(hp x).2.2.2.2.2.2, (hq x).2.2.2.2.2.2]; ring
 set U' := fun x => (1 - α) * U x + exp ((1 - α) * x) * (2 * p x * p' x - 2 * q x * q' x) with hU'
 have dU : ∀ x, HasDerivAt U (U' x) x := fun x => by
  rw [show U = fun x => exp ((1 - α) * x) * (p x ^ 2 - q x ^ 2) from funext eU]
  refine ((((hasDerivAt_id x).const_mul (1 - α)).exp).mul (((hp x).2.1.pow 2).sub ((hq x).2.1.pow 2))).congr_deriv ?_
  simp only [hU', eU, id, Pi.sub_apply, Pi.pow_apply]; push_cast; ring
 have iU' : Integrable U' := by
  refine (((Bp.int n0 h0).add (Bq.int n0 h0)).const_mul 2).mono' (by
   rw [show U' = deriv U from funext fun x => (dU x).deriv.symm]; exact (measurable_deriv U).aestronglyMeasurable)
   (.of_forall fun x => ?_)
  obtain ⟨_, _, a0, _, a1, a2, a3⟩ := hp x
  obtain ⟨_, _, b0, _, b1, b2, b3⟩ := hq x
  have E := (exp_pos ((1 - α) * x)).le
  simp only [Pi.add_apply, hU', eU]
  rw [a3, b3, norm_eq_abs, abs_le]
  have a4 := mul_nonneg E (mul_nonneg a0 (neg_nonneg.2 a1))
  have a5 := mul_nonneg E (mul_nonneg a0 (neg_le_iff_add_nonneg.1 a2))
  have b4 := mul_nonneg E (mul_nonneg b0 (neg_nonneg.2 b1))
  have b5 := mul_nonneg E (mul_nonneg b0 (neg_le_iff_add_nonneg.1 b2))
  have a6 := mul_nonneg E (sq_nonneg (p x))
  have b6 := mul_nonneg E (sq_nonneg (q x))
  constructor
  · linear_combination 2 * a5 + 2 * b4 + (1 - α) * a6 + (1 + α) * b6
  · linear_combination 2 * a4 + 2 * b5 + (1 + α) * a6 + (1 - α) * b6
 obtain ⟨M, hM⟩ := BU.bdd n0.le h0.le
 have ibp : ∀ F G : ℝ → ℝ, Bd (1 - α) α F → Bd (1 - α) α G → (∀ x, HasDerivAt F (G x) x) →
   Integrable (fun x => U' x * F x) ∧ ∫ x, U' x * F x = -∫ x, U x * G x := fun F G f g d => by
  obtain ⟨M, hM⟩ := f.bdd n0.le h0.le
  have i := iU'.mul_bdd f.1.aestronglyMeasurable (.of_forall hM)
  have j := BU.intMul g n0 h0 n0.le h0.le
  have z := integral_eq_zero_of_hasDerivAt_of_integrable (fun x => (dU x).mul (d x)) (i.add j)
   (BU.intMul f n0 h0 n0.le h0.le)
  exact ⟨i, eq_neg_of_add_eq_zero_left ((integral_add i j).symm.trans z)⟩
 obtain ⟨dT, _, BT⟩ := BU.tail n0 h0
 have BT := BT U0
 obtain ⟨BY, dY⟩ := Kc_bd BU (by linarith) α1
 have iX := BU.intMul BU n0 h0 n0.le h0.le
 have iZ := BU.intMul BY n0 h0 n0.le h0.le
 have iT := BU.intMul BT n0 h0 n0.le h0.le
 -- the past and the constant kernel
 obtain ⟨_, V, V0⟩ := BU.quad BY n0 h0 fun x => (dY x).congr_deriv (by ring : _ = -1 * Kc 1 U x + 1 * U x)
 have T0 := (BU.quad BT n0 h0 fun x => (dT x).congr_deriv (by ring : _ = 0 * _ + -1 * U x)).2.1
 obtain ⟨jY, eY⟩ := ibp _ _ BY (BU.sub (BY.cmul 1)) dY
 obtain ⟨jT, eT⟩ := ibp _ _ BT (BU.cmul (-1)) fun x => (dT x).congr_deriv (by ring)
 have eY := eY.trans (congrArg Neg.neg (lin3 1 (-1) 0 iX iZ iZ fun x => by ring).2)
 have eT := eT.trans (congrArg Neg.neg (lin3 (-1) 0 0 iX iX iX fun x => by ring).2)
 -- the future
 obtain ⟨Ki, Km⟩ := kernel_mass α0 α1
 have hs := fun j => (hc_sign α0 α1 j).1 h0.le
 have G0 : 0 < Gamma (2 - α) := Gamma_pos_of_pos (by linarith)
 have pos : ∀ t, 1 ≤ t → 0 ≤ ∫ x, U' x * Ac t U x := fun t ht => by
  obtain ⟨B, d⟩ := Ac_bd BU (by linarith) (show 1 - α < t by linarith)
  obtain ⟨i, a, _⟩ := BU.quad B n0 h0 fun x => (d x).congr_deriv (by ring : _ = t * Ac t U x + -1 * U x)
  have b := (integral_nonneg fun x => mul_self_nonneg (U x - t * Ac t U x)).trans_eq
   (lin3 1 (-(2 * t)) (t ^ 2) iX i (B.intMul B n0 h0 n0.le h0.le) fun x => by ring).2
  rw [(ibp _ _ B ((B.cmul t).sub BU) d).2, (lin3 t (-1) 0 i iX iX fun x => by ring).2]
  linear_combination b + t * a
 have H' := (mul_nonneg (by simpa using hs 0) (pos 1 le_rfl)).trans
  (en_ker (s := 1) α0 α1 (fun j => by rw [one_mul]; exact hs j) iU' BU.1 hM pos)
 rw [one_mul] at H'
 have H' := nonneg_of_mul_nonneg_right H' G0
 have H := en_mass (W := fun _ => 1) (l := fun _ => 0) (C := 1) (m := 0) ⟨fun _ => one_pos, fun x => by
  simpa using hasDerivAt_const x (1:ℝ), fun _ => le_rfl, fun _ => by norm_num, fun x => by simp⟩ BU n0 le_rfl h0 Ki
   fun w hw => nonneg_of_mul_nonneg_right ((kernel_series α1 hw).nonneg fun j => mul_nonneg (hs j) (exp_pos _).le) G0
 simp only [one_mul] at H
 rw [← (pair_swap (BU.int n0 h0) BU.1 hM Ki).2] at H
 -- the test
 obtain ⟨i1, e1⟩ := lin3 (h := fun x => U' x * (p x - q x)) 1 (cpst α) (cst α) (pair_swap iU' BU.1 hM Ki).1 jY jT
  fun x => by rw [(hp x).1, (hq x).1, id6]; ring
 obtain ⟨i2, e2⟩ := lin3 (h := fun x => U x * (p x - q x)) 1 (cpst α) (cst α)
  (pair_swap (BU.int n0 h0) BU.1 hM Ki).1 iZ iT fun x => by rw [(hp x).1, (hq x).1, id6]; ring
 have de := fun x => (hp x).2.1.sub (hq x).2.1
 have i3 : Integrable fun x => U x * (p' x - q' x) := (BU.int n0 h0).mul_bdd (c := Mom μ (1 + α) + Mom ν (1 + α)) (by
  rw [show (fun x => p' x - q' x) = deriv (p - q) from funext fun x => (de x).deriv.symm]
  exact (measurable_deriv _).aestronglyMeasurable) (.of_forall fun x => by
   obtain ⟨_, _, _, a1, a2, a3, _⟩ := hp x
   obtain ⟨_, _, _, b1, b2, b3, _⟩ := hq x
   rw [norm_eq_abs, abs_le]; constructor <;> linarith)
 have z := (integral_add i1 i3).symm.trans
  (integral_eq_zero_of_hasDerivAt_of_integrable (fun x => (dU x).mul (de x)) (i1.add i3) i2)
 obtain ⟨j, e⟩ := lin3 (1 - α) 1 0 i2 i3 i3 fun x => rfl
 have m := (integral_mono i1 j fun x => ?_).trans_eq e
 swap
 · have := mul_nonneg (exp_pos ((1 - α) * x)).le (mul_nonneg (by linarith [(hp x).2.2.2.2.1, (hq x).2.2.2.2.1] :
    0 ≤ -p' x - q' x) (sq_nonneg (p x - q x)))
   simp only [hU', eU]
   linear_combination this
 obtain ⟨c1, c2⟩ := cst_mul α1
 have X0 : 0 ≤ ∫ x, U x * U x := integral_nonneg fun x => mul_self_nonneg _
 have b : 0 < 2 * (1 - α ^ 2) - 2 * α - (1 - α) * (K1 α - α) := by
  have d : 0 < 3 - α := by linarith
  rw [show 2 * (1 - α ^ 2) - 2 * α - (1 - α) * (K1 α - α)
   = ((1 - 2 * α) * (6 - α) + α ^ 3 * (3 - 2 * α)) / (3 - α) by unfold K1; field_simp; ring]
  exact div_pos (add_pos_of_pos_of_nonneg (mul_pos (by linarith) (by linarith))
   (mul_nonneg (by positivity) (by linarith))) d
 have hm : 2 * ∫ x, U' x * (p x - q x) ≤ (1 - α) * ∫ x, U x * (p x - q x) := by linarith
 rw [e1, e2, eY, eT, neg_eq_zero.1 (by linarith : -∫ x, U x * ∫ y in Ioi x, U y = 0)] at hm
 exact zero_of_int BU.1 (fun x => mul_self_nonneg _) iX (nonpos_of_mul_nonpos_right (b := ∫ x, U x * U x) (by
  linear_combination Gamma (2 - α) * hm + 2 * Gamma (2 - α) * H' + (1 - α) * Gamma (2 - α) * H
   + (1 - α) * mul_le_mul_of_nonneg_right (Km h0.le) X0 + (1 + α) * α * (V0 - V)
   + (2 * (∫ x, U x * U x) - (1 + α) * ∫ x, U x * Kc 1 U x) * c1 - 2 * (∫ x, U x * U x) * c2) b) fun x => mul_self_eq_zero.1

end
end Smol1
