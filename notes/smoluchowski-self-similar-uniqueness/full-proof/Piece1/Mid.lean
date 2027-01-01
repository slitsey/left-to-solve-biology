import Piece1.MidRep
import Piece1.Energy

/-! Uniqueness for `0 ≤ α - β ≤ 1/2`, `β ≤ 0`: the power test (paper proof: `notes/MID.md`). -/
open MeasureTheory Set Filter Topology Real Bio.smoluchowski_self_similar_uniqueness
open scoped ENNReal
namespace Smol1
noncomputable section

/-- The power test is `≤ 0`: every term of the factor identity has a sign. -/
lemma md_left {β r κ : ℝ} {U : ℝ → ℝ} (hb : -1 < β) (h0 : β ≤ 0) (r0 : 0 ≤ r) (r1 : 2 * r < 1 - β) (κ0 : 0 < κ) (κ1 : κ < 1)
  (BU : Bd (1 - β) κ U) (U0 : ∫ x, U x = 0) : ∫ x, exp (-(2 * r) * x) * U x *
   ((∫ w in Ioi 0, Kk β w * U (x + w)) + cpst β * Kc 1 U x + cst β * ∫ y in Ioi x, U y) ≤ 0 := by
 have a0 : 0 < 1 - β := by linarith
 have a1 : 0 < (1 - r) / 2 := by linarith
 have b1 : 0 < κ - -r := by linarith
 have BF := BU.expMul (-(2 * r))
 have f0 : 0 < 1 - β + -(2 * r) := by linarith
 have g0 : 0 < κ - -(2 * r) := by linarith
 set f := fun x => exp (-(2 * r) * x) * U x
 have BY := (BU.expMul (-r)).mono (show (1 - r) / 2 ≤ 1 - β + -r by linarith) le_rfl
 set Y := fun x => exp (-r * x) * U x with hY
 have fY : ∀ x z, f x * z = Y x * (exp (-r * x) * z) := fun x z => by
  have : exp (-(2 * r) * x) = exp (-r * x) * exp (-r * x) := by rw [← exp_add]; congr 1; ring
  simp only [f, hY, this]; ring
 have G0 : 0 < Gamma (2 - β) := Gamma_pos_of_pos (by linarith)
 obtain ⟨M, hM⟩ := BU.bdd a0.le κ0.le
 have hs := fun j => (hc_sign hb (by linarith : β < 1) j).2 h0
 -- the future
 have pos : ∀ t, 1 ≤ t → 0 ≤ ∫ x, f x * Ac t U x := fun t ht => by
  obtain ⟨B, d⟩ := Ac_bd BY (by linarith) (show (1 - r) / 2 < t - r by linarith)
  obtain ⟨_, q, n⟩ := (BY.quad B a1 b1 fun x => (d x).congr_deriv (by ring : _ = (t - r) * Ac (t - r) Y x + -1 * Y x))
  have e : ∀ x, f x * Ac t U x = Y x * Ac (t - r) Y x := fun x => by
   rw [fY, (res_exp (-r) (t - r) U x).2, show t - r - -r = t by ring]
  simp only [e]
  linarith [mul_nonneg (by linarith : 0 ≤ t - r) n]
 have H := en_ker (s := -1) hb (by linarith) (fun j => by linarith [hs j]) (BF.int f0 g0) BU.1 hM pos
 have H1 := nonpos_of_mul_nonpos_right (by linarith [mul_nonpos_of_nonpos_of_nonneg (hs 0) (pos 1 le_rfl)] :
  Gamma (2 - β) * ∫ x, f x * ∫ w in Ioi 0, Kk β w * U (x + w) ≤ 0) G0
 -- the past
 obtain ⟨B, d⟩ := Kc_bd (ρ := 1 + r) BY (by linarith) (by linarith)
 obtain ⟨_, q, n⟩ := (BY.quad B a1 b1 fun x => (d x).congr_deriv (by ring : _ = -(1 + r) * Kc (1 + r) Y x + 1 * Y x))
 have e : ∀ x, f x * Kc 1 U x = Y x * Kc (1 + r) Y x := fun x => by
  rw [fY, (res_exp (-r) (1 + r) U x).1, show 1 + r + -r = 1 by ring]
 simp only [← e] at q
 have H2 : 0 ≤ ∫ x, f x * Kc 1 U x := by
  linarith [mul_nonneg (by linarith : 0 ≤ 1 + r) n]
 -- the constant kernel
 obtain ⟨dT, _, BT⟩ := BU.tail a0 κ0
 have BT := BT U0
 obtain ⟨_, q, n⟩ := (BY.quad ((BT.expMul (-r)).mono (show (1 - r) / 2 ≤ 1 - β + -r by linarith) le_rfl) a1 b1 fun x =>
  ((((hasDerivAt_id x).const_mul (-r)).exp).mul (dT x)).congr_deriv (by simp only [id, hY]; ring :
   _ = -r * (exp (-r * x) * ∫ y in Ioi x, U y) + -1 * Y x))
 simp only [← fY] at q
 have H3 : ∫ x, f x * ∫ y in Ioi x, U y ≤ 0 := by
  linarith [mul_nonneg r0 n]
 have BK := (Kc_bd (ρ := 1) BU (by linarith) κ1).1
 rw [(lin3 1 (cpst β) (cst β) (pair_swap (BF.int f0 g0) BU.1 hM (kernel_mass hb (by linarith)).1).1
  (BF.intMul BK f0 g0 a0.le κ0.le) (BF.intMul BT f0 g0 a0.le κ0.le) fun x => by ring).2]
 have c1 : cpst β ≤ 0 := div_nonpos_of_nonpos_of_nonneg h0 G0.le
 have c2 : 0 ≤ cst β := div_nonneg (by linarith) (Gamma_pos_of_pos a0).le
 linarith [mul_nonpos_of_nonpos_of_nonneg c1 H2, mul_nonpos_of_nonneg_of_nonpos c2 H3]

/-- The pointwise comparison of the two kernels, `s = v(x-w) - v(x)`, `t = v(x) - v(x+w)`. -/
lemma md_low {d w v s t : ℝ} (d0 : 0 < d) (d2 : d ≤ 1 / 2) (w0 : 0 < w) (v0 : 0 ≤ v) (s0 : 0 ≤ s) (st : exp (-w) * s ≤ t) :
  exp ((1 - 2 * d) * w) * mdP d w ≤ mdQ d w ∧
  0 ≤ mdP d w * (exp ((1 - 2 * d) * w) * (v - t) - v) - mdQ d w * (exp (-((1 - 2 * d) * w)) * (v + s) - v)
   + 19 / 10 * (mdP d w * s + mdQ d w * t) := by
 have hu := one_sub_exp_pos w0
 have wd := mul_nonneg (by linarith : 0 ≤ 1 - 2 * d) w0.le
 -- everything in units of `x = e^{d w}`
 have ue : ∀ x y : ℝ, exp x * exp y = exp (x + y) := fun x y => (exp_add x y).symm
 have e1 : mdP d w = exp (-w) * exp (d * w) := by rw [ue, mdP]; congr 1; ring
 have e2 : exp ((1 - 2 * d) * w) * mdP d w = exp (-(2 * d * w)) * exp (d * w) := by rw [mdP, ue, ue]; congr 1; ring
 have e3 : mdQ d w * exp (-((1 - 2 * d) * w)) = ((1 - exp (-w)) ^ (-1 - d) - 1) * exp (d * w) := by
  rw [mdQ, mul_right_comm, ue, mul_comm]; congr 2; ring
 have e4 : exp (-w) * mdQ d w = exp (-(2 * d * w)) * exp (d * w) * ((1 - exp (-w)) ^ (-1 - d) - 1) := by
  rw [mdQ, ← mul_assoc, ue, ue]; congr 2; ring
 have qu : exp (-w) ≤ exp (-(2 * d * w)) := exp_le_exp.2 (by linarith)
 have P0 : 0 < mdP d w := exp_pos _
 have u0 := exp_pos (-w)
 have q0 := exp_pos (-(2 * d * w))
 have x0 := exp_pos (d * w)
 have r1 : (1 - exp (-w)) ^ 2 * (1 - exp (-w)) ^ (-1 - d) ≤ 1 - exp (-w) / 2 := by
  have a := rpow_le_rpow_of_exponent_ge hu (by linarith) (show (-3 / 2 : ℝ) ≤ -1 - d by linarith)
  have c : (1 - exp (-w)) ^ 2 * (1 - exp (-w)) ^ (-3 / 2 : ℝ) = √(1 - exp (-w)) := by
   rw [sqrt_eq_rpow, ← rpow_natCast, ← rpow_add hu]; norm_num
  exact (mul_le_mul_of_nonneg_left a (sq_nonneg _)).trans (c.trans_le (sqrt_le_iff.2 ⟨by linarith, by linarith [sq_nonneg (exp (-w))]⟩))
 have Ru : exp (-w) ≤ (1 - exp (-w)) ^ (-1 - d) - 1 := by
  have := rpow_le_rpow_of_exponent_ge hu (by linarith) (by linarith : -1 - d ≤ -1)
  rw [rpow_neg_one] at this
  have := one_sub_inv_le_log_of_pos hu
  have := log_le_sub_one_of_pos hu
  linarith
 have a1 := mul_nonneg (mul_nonneg v0 P0.le) (sub_nonneg.2 (one_le_exp wd))
 generalize exp (-w) = u at *
 generalize exp (-(2 * d * w)) = q at *
 generalize exp (d * w) = x at *
 generalize (1 - u) ^ (-1 - d) = K at *
 obtain ⟨R, rfl⟩ : ∃ R, K = R + 1 := ⟨K - 1, by ring⟩
 rw [add_sub_cancel_right] at *
 have R0 : 0 ≤ R := u0.le.trans Ru
 have PQ : exp ((1 - 2 * d) * w) * mdP d w ≤ mdQ d w := le_of_mul_le_mul_left (by
  rw [e2, e4]; linear_combination mul_le_mul_of_nonneg_left Ru (mul_pos q0 x0).le) u0
 have Q0 := (mul_pos (exp_pos ((1 - 2 * d) * w)) P0).le.trans PQ
 refine ⟨PQ, ?_⟩
 have scalar : 0 ≤ u * (19 / 10 - q) - R * (1 - 19 / 10 * q) := by
  have q1 : u * (19 / 10 - u) - R * (1 - 19 / 10 * u) ≤ u * (19 / 10 - q) - R * (1 - 19 / 10 * q) := by
   linear_combination mul_nonneg (sub_nonneg.2 qu) (by linarith : 0 ≤ 19 / 10 * R - u)
  refine q1.trans' (nonneg_of_mul_nonneg_right (a := (1 - u) ^ 2) ?_ (by positivity))
  rcases le_total 1 (19 / 10 * u) with h | h
  · linarith [mul_nonneg (sq_nonneg (1 - u)) (add_nonneg (mul_nonneg u0.le (by linarith : 0 ≤ 19 / 10 - u)) (mul_nonneg R0 (sub_nonneg.2 h)))]
  · linear_combination mul_le_mul_of_nonneg_right r1 (sub_nonneg.2 h)
     + mul_nonneg u0.le (by nlinarith [sq_nonneg (u - 19 / 40), mul_nonneg (sq_nonneg u) hu.le] : 0 ≤ 4 / 10 - 19 / 20 * u + 2 * u ^ 2 - u ^ 3)
 have a2 := mul_nonneg (mul_nonneg v0 Q0) (sub_nonneg.2 (exp_le_one_iff.2 (neg_nonpos.2 wd)))
 linear_combination a1 + a2 + mul_le_mul_of_nonneg_left st (by linarith : 0 ≤ 19 / 10 * mdQ d w - exp ((1 - 2 * d) * w) * mdP d w)
  + mul_nonneg (mul_nonneg s0 x0.le) scalar - 19 / 10 * s * e4 + u * s * e2 - 19 / 10 * s * e1 + s * e3

/-- Symmetrisation: `2 ∫ N V T V + (19/10) ∫ e^{(1-2d)x} V² T v ≥ 0` for `N = e^{(1-2d)x} v`. -/
lemma md_test {d C M : ℝ} {v V : ℝ → ℝ} (d0 : 0 < d) (d2 : d ≤ 1 / 2) (cv : Continuous v) (cV : Continuous V) (iV : Integrable V)
  (hv : ∀ x, 0 ≤ v x ∧ v x ≤ C ∧ exp ((1 - 2 * d) * x) * v x ≤ M ∧ |V x| ≤ v x)
  (hw : ∀ x w, 0 < w → exp (-w) * v x ≤ v (x + w) ∧ exp (-w) * (v (x - w) - v x) ≤ v x - v (x + w) ∧
   |V (x + w) - V x| ≤ v x - v (x + w)) :
  Integrable (fun x => 2 * (exp ((1 - 2 * d) * x) * v x * V x) * (∫ w in Ioi 0, mdI d V x w)
    + 19 / 10 * (exp ((1 - 2 * d) * x) * V x ^ 2) * ∫ w in Ioi 0, mdI d v x w) ∧
   0 ≤ ∫ x, (2 * (exp ((1 - 2 * d) * x) * v x * V x) * (∫ w in Ioi 0, mdI d V x w)
    + 19 / 10 * (exp ((1 - 2 * d) * x) * V x ^ 2) * ∫ w in Ioi 0, mdI d v x w) := by
 have mP : Measurable (mdP d) := by unfold mdP; fun_prop
 have mQ : Measurable (mdQ d) := by unfold mdQ; fun_prop
 set N : ℝ → ℝ := fun x => exp ((1 - 2 * d) * x) * v x with hN
 have cN : Continuous N := by fun_prop
 have N0 : ∀ x, 0 ≤ N x := fun x => mul_nonneg (exp_pos _).le (hv x).1
 have bN : ∀ x, ‖N x‖ ≤ M := fun x => (norm_of_nonneg (N0 x)).trans_le (hv x).2.2.1
 have bV : ∀ x, ‖V x‖ ≤ C := fun x => (hv x).2.2.2.trans (hv x).2.1
 have anti : ∀ x w, 0 < w → v (x + w) ≤ v x := fun x w h => sub_nonneg.1 ((abs_nonneg _).trans (hw x w h).2.2)
 have C0 : 0 ≤ C := (hv 0).1.trans (hv 0).2.1
 -- domination
 set W : ℝ → ℝ := fun w => (mdP d w + mdQ d w) * (1 - exp (-w)) with hW
 obtain ⟨iP, iS, _⟩ := md_PS d0 (by linarith)
 have iW : IntegrableOn W (Ioi 0) := IntegrableOn.congr_fun ((iP.mul_bdd (g := fun w => 1 - exp (-w)) (c := 1) (by fun_prop)
  (ae_Ioi fun w hw => by
   rw [norm_of_nonneg (one_sub_exp_pos hw).le]; linarith [exp_pos (-w)])).add (iS.add (exp_int_Ioi d0).1))
   (fun w hw => by simp only [Pi.add_apply, hW, ← mdQ_mul hw]; ring) measurableSet_Ioi
 have PQ := fun w (h : 0 < w) => (md_low d0 d2 h le_rfl le_rfl (mul_zero _).le).1
 have P0 : ∀ w, 0 < mdP d w := fun w => exp_pos _
 have bI : ∀ f : ℝ → ℝ, (∀ x w, 0 < w → |f (x + w) - f x| ≤ v x - v (x + w)) → ∀ x w, 0 < w → |mdI d f x w| ≤ C * W w := by
  intro f h x w w0
  have g : ∀ x, |f (x + w) - f x| ≤ C * (1 - exp (-w)) := fun x => (h x w w0).trans (by
   linarith [(hw x w w0).1, mul_le_mul_of_nonneg_right (hv x).2.1 (one_sub_exp_pos w0).le])
  have a := g (x - w)
  rw [sub_add_cancel, abs_sub_comm] at a
  have q := (mul_pos (exp_pos _) (P0 w)).le.trans (PQ w w0)
  refine (abs_sub _ _).trans ?_
  rw [abs_mul, abs_mul, abs_of_pos (P0 w), abs_of_nonneg q, hW]
  linear_combination mul_le_mul_of_nonneg_left a (P0 w).le + mul_le_mul_of_nonneg_left (g x) q
 have bIV := bI V fun x w h => (hw x w h).2.2
 have bIv := bI v fun x w h => by rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.2 (anti x w h))]
 have iI : ∀ f : ℝ → ℝ, Continuous f → (∀ x w, 0 < w → |mdI d f x w| ≤ C * W w) → ∀ x, IntegrableOn (mdI d f x) (Ioi 0) :=
  fun f c h x => (iW.const_mul C).mono' (by unfold mdI; fun_prop) ((ae_restrict_iff' measurableSet_Ioi).2 (.of_forall (h x)))
 have i1 : Integrable fun x => N x * V x := iV.bdd_mul cN.aestronglyMeasurable (.of_forall bN)
 have i2 : Integrable fun x => exp ((1 - 2 * d) * x) * V x ^ 2 := i1.norm.mono' (by fun_prop) (.of_forall fun x => by
  have := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (hv x).2.2.2 (abs_nonneg (V x))) (exp_pos ((1 - 2 * d) * x)).le
  rw [norm_mul, norm_mul, norm_of_nonneg (N0 x), norm_of_nonneg (exp_pos _).le, norm_eq_abs, norm_eq_abs, abs_pow]; linarith)
 set H : ℝ → ℝ → ℝ := fun x w => 2 * (N x * V x) * mdI d V x w + 19 / 10 * (exp ((1 - 2 * d) * x) * V x ^ 2) * mdI d v x w with hH
 have iH : Integrable (Function.uncurry H) (volume.prod (volume.restrict (Ioi 0))) := by
  refine (((i1.const_mul 2).norm.add (i2.const_mul (19 / 10)).norm).mul_prod (iW.const_mul C)).mono'
   (by unfold Function.uncurry; simp only [hH, mdI]; exact Measurable.aestronglyMeasurable (by fun_prop)) ?_
  filter_upwards [Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem measurableSet_Ioi)] with z hz
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul, norm_mul (19 / 10 * _)]
  simp only [Pi.add_apply, add_mul]
  exact add_le_add (mul_le_mul_of_nonneg_left (bIV _ _ hz) (norm_nonneg _)) (mul_le_mul_of_nonneg_left (bIv _ _ hz) (norm_nonneg _))
 have eH : ∀ x, ∫ w in Ioi 0, H x w = 2 * (N x * V x) * (∫ w in Ioi 0, mdI d V x w)
   + 19 / 10 * (exp ((1 - 2 * d) * x) * V x ^ 2) * ∫ w in Ioi 0, mdI d v x w := fun x =>
  (lin3 (h := H x) (2 * (N x * V x)) (19 / 10 * (exp ((1 - 2 * d) * x) * V x ^ 2)) 0 (iI V cV bIV x) (iI v cv bIv x) (iI v cv bIv x)
   fun w => by simp only [hH]; ring).2.trans (by ring)
 refine ⟨iH.integral_prod_left.congr (.of_forall eH), ?_⟩
 rw [← integral_congr_ae (.of_forall eH), integral_integral_swap iH]
 refine integral_nonneg_of_ae ?_
 filter_upwards [iH.prod_left_ae, ae_restrict_mem measurableSet_Ioi] with w hHw (w0 : 0 < w)
 -- translations at a fixed `w`
 have tr : ∀ {g : ℝ → ℝ}, Integrable g → ∀ a : ℝ, Integrable (fun x => g (x + a) - g x) ∧ ∫ x, (g (x + a) - g x) = 0 :=
  fun {g} i a => ⟨(i.comp_add_right a).sub i, by
   rw [integral_sub (i.comp_add_right a) i, integral_add_right_eq_self g a, sub_self]⟩
 have bi : ∀ {f : ℝ → ℝ}, Integrable f → ∀ a : ℝ, Integrable fun x => N (x + a) * f x := fun i a =>
  i.bdd_mul (by fun_prop) (.of_forall fun x => bN _)
 have i3 : Integrable fun x => V x * V x := iV.mul_bdd cV.aestronglyMeasurable (.of_forall bV)
 have i4 : Integrable fun x => (V (x + w) - V x) * (V (x + w) - V x) := ((iV.comp_add_right w).sub iV).mul_bdd (c := C + C)
  (by fun_prop) (.of_forall fun x => (norm_sub_le _ _).trans (add_le_add (bV _) (bV _)))
 obtain ⟨a1, b1⟩ := tr (bi i3 w) (-w)
 obtain ⟨a2, b2⟩ := tr (bi i3 (-w)) w
 obtain ⟨a3, b3⟩ := tr (bi i4 w) (-w)
 obtain ⟨j, e⟩ := lin3 (mdP d w) (-mdQ d w) (-mdP d w) a1 a2 a3 fun x => rfl
 rw [b1, b2, b3] at e
 have k := (integral_nonneg fun x => ?_).trans_eq (lin3 1 (-1) 0 hHw j j fun x => rfl).2
 · rw [e] at k; simpa using k
 obtain ⟨p, q⟩ := md_low d0 d2 w0 (hv x).1 (sub_nonneg.2 (by simpa using anti (x - w) w w0)) (hw x w w0).2.1
 have E1 : exp ((1 - 2 * d) * (x + w)) = exp ((1 - 2 * d) * x) * exp ((1 - 2 * d) * w) := by rw [mul_add, exp_add]
 have E2 : exp ((1 - 2 * d) * (x - w)) = exp ((1 - 2 * d) * x) * exp (-((1 - 2 * d) * w)) := by rw [mul_sub, sub_eq_add_neg, exp_add]
 have r := mul_nonneg (mul_nonneg (exp_pos ((1 - 2 * d) * x)).le (mul_self_nonneg (V x))) q
 have s := mul_nonneg (sub_nonneg.2 ((mul_le_mul_of_nonneg_right p (hv (x + w)).1).trans
  (mul_le_mul_of_nonneg_left (anti x w w0) ((mul_pos (exp_pos _) (P0 w)).le.trans (PQ w w0)))))
  (mul_nonneg (exp_pos ((1 - 2 * d) * x)).le (mul_self_nonneg (V (x + w) - V x)))
 simp only [Pi.zero_apply, Function.uncurry_apply_pair, hH, hN, mdI, ← sub_eq_add_neg, sub_add_cancel, add_sub_cancel_right, E1, E2]
 linear_combination r + s

theorem P_matched {α β : ℝ} (hb : -1 < β) (h0 : β ≤ 0) (hab : β ≤ α) (h1 : α - β ≤ 1 / 2) {μ ν : Measure ℝ}
  (P : WP α β μ) (Q : WP α β ν) (h : Mom μ (1 + β) = Mom ν (1 + β)) : μ = ν := by
 have ha : α < 1 := by rcases h0.lt_or_eq with c | c <;> linarith
 obtain ⟨d, hd⟩ : ∃ d, d = α - β := ⟨_, rfl⟩
 obtain rfl : α = β + d := by linarith
 have d0 : 0 ≤ d := by linarith
 have d2 : d ≤ 1 / 2 := by linarith
 -- the growth exponent
 obtain ⟨m, m0, m1, m2, mβ, mi⟩ : ∃ m : ℝ, 0 ≤ m ∧ m ≤ 1 / 2 ∧ m ≤ 2 * d ∧ m < 1 + β ∧ ∀ ρ, WP (β + d) β ρ →
   HasMom ρ (β + m) ∧ HasMom ρ m := by
  rcases h0.lt_or_eq with e | rfl
  · exact ⟨0, le_rfl, by norm_num, by linarith, by linarith, fun ρ R => ⟨moments_np hb h0 hab ha R (.inl e) (by linarith),
     moments_np hb h0 hab ha R (.inl e) (by norm_num)⟩⟩
  · refine ⟨d, d0, d2, by linarith, by linarith, fun ρ R => ⟨?_, ?_⟩⟩ <;>
     exact moments_np hb h0 hab ha R (.inr (by linarith)) (by linarith)
 have mom : ∀ ρ, WP (β + d) β ρ → ∀ p, β + d ≤ p → p ≤ 3 → HasMom ρ p :=
  fun ρ R p a c => moments_np hb h0 hab ha R (.inr a) c
 have q : ∀ ρ (R : WP (β + d) β ρ), _ := fun ρ R => qv_facts R.pos (mom ρ R (1 + β) (by linarith) (by linarith))
  (mom ρ R (2 + β) (by linarith) (by linarith)) m0 (by linarith) (mi ρ R).1
 obtain ⟨c1, q1⟩ := q μ P
 obtain ⟨c2, q2⟩ := q ν Q
 rw [← h] at q2
 have := P.sfin
 have := Q.sfin
 have pμ := P.pos
 have pν := Q.pos
 have iμ := mom μ P (1 + β) (by linarith) (by linarith)
 have iν := mom ν Q (1 + β) (by linarith) (by linarith)
 have jμ := mom μ P (1 + (β + d)) (by linarith) (by linarith)
 have jν := mom ν Q (1 + (β + d)) (by linarith) (by linarith)
 have T0 : ∀ ρ, WP (β + d) β ρ → ∀ p, 0 ≤ Mom ρ p := fun ρ R p =>
  integral_nonneg_of_ae (R.pos.mono fun x hx => rpow_nonneg hx.le _)
 set V : ℝ → ℝ := fun x => qv μ β x - qv ν β x with hV
 set v : ℝ → ℝ := fun x => qv μ β x + qv ν β x with hv
 suffices z : ∀ x, V x = 0 by
  refine tr_injective pμ pν iμ iν fun s s0 => ?_
  have := z (log s)
  simp only [hV, qv, exp_log s0] at this
  exact (div_left_inj' s0.ne').1 (sub_eq_zero.1 this)
 have BV : Bd 1 (1 - m) V := by
  refine .of (C := Mom μ (2 + β) + Mom ν (2 + β) + (Mom μ (β + m) + Mom ν (β + m))) (c1.sub c2) (fun x => ?_) fun x => ?_
  · obtain ⟨_, a1, a2, _⟩ := q1 x
    obtain ⟨_, b1, b2, _⟩ := q2 x
    have := mul_nonneg (add_nonneg (T0 μ P (β + m)) (T0 ν Q (β + m))) (exp_pos x).le
    have := mul_nonneg (T0 μ P (2 + β)) (exp_pos x).le
    have := mul_nonneg (T0 ν Q (2 + β)) (exp_pos x).le
    rw [one_mul, abs_le]; constructor <;> linarith
  · obtain ⟨a0, _, _, a2, _⟩ := q1 x
    obtain ⟨b0, _, _, b2, _⟩ := q2 x
    have := mul_nonneg (add_nonneg (T0 μ P (2 + β)) (T0 ν Q (2 + β))) (exp_pos ((m - 1) * x)).le
    rw [neg_sub, abs_le]; constructor <;> linarith
 have κ0 : 0 < (1 + β - m) / 2 := by linarith
 have B : ∀ ρ, WP (β + d) β ρ → Bd (1 - β) ((1 + β - m) / 2) (Um β ρ) := fun ρ R => by
  have := R.sfin
  exact (Um_bd R.pos m0 (by linarith) (mom ρ R _ (by linarith) (by norm_num)) (mom ρ R _ (by linarith) (by norm_num))
   (mi ρ R).2).mono le_rfl (by linarith)
 have BU := (B μ P).sub (B ν Q)
 have a0 : 0 < 1 - β := by linarith
 have U0 : ∫ x, (Um β μ x - Um β ν x) = 0 := by
  rw [integral_sub ((B μ P).int a0 κ0) ((B ν Q).int a0 κ0), Um_total pμ hb (by linarith) iμ, Um_total pν hb (by linarith) iν, h, sub_self]
 have L := md_left (r := (d - β) / 2) hb h0 (by linarith) (by linarith) κ0 (by linarith) BU U0
 have iL := (BU.expMul (-(2 * ((d - β) / 2)))).intMul BV (by linarith) (by linarith) zero_le_one (by linarith)
 -- the test in terms of the factors
 have e : ∀ x, exp (-(2 * ((d - β) / 2)) * x) * (Um β μ x - Um β ν x) * V x = exp ((1 - d) * x) *
   (Tr μ (β + d) (exp x) / exp x * qv μ β x - Tr ν (β + d) (exp x) / exp x * qv ν β x) * V x := fun x => by
  have E : exp ((1 - d) * x) = exp (-(2 * ((d - β) / 2)) * x) * exp ((1 - β) * x) := by rw [← exp_add]; congr 1; ring
  rw [Um_eq P jμ iμ (mom μ P _ (by linarith) (by norm_num)), Um_eq Q jν iν (mom ν Q _ (by linarith) (by norm_num)), E]
  unfold qv; ring
 have eV : ∀ x, _ = V x := fun x => (en_factor pμ pν hb (by linarith) iμ iν a0 κ0 (by linarith) (B μ P) (B ν Q) x).symm
 simp only [eV] at L
 simp only [e] at L iL
 have p0 : ∀ x, 0 < Tr μ (β + d) (exp x) / exp x + Tr ν (β + d) (exp x) / exp x := fun x =>
  add_pos (div_pos (ra_tr_pos P (exp_pos x) jμ) (exp_pos x)) (div_pos (ra_tr_pos Q (exp_pos x) jν) (exp_pos x))
 have G0 : ∀ x, 0 ≤ exp ((1 - d) * x) * (Tr μ (β + d) (exp x) / exp x + Tr ν (β + d) (exp x) / exp x) * V x ^ 2 := fun x =>
  mul_nonneg (mul_pos (exp_pos _) (p0 x)).le (sq_nonneg _)
 suffices k : Integrable (fun x => exp ((1 - d) * x) * (Tr μ (β + d) (exp x) / exp x + Tr ν (β + d) (exp x) / exp x) * V x ^ 2) ∧
   ∫ x, exp ((1 - d) * x) * (Tr μ (β + d) (exp x) / exp x + Tr ν (β + d) (exp x) / exp x) * V x ^ 2 ≤ 0 from
  zero_of_int BV.1 G0 k.1 k.2 fun x hx => pow_eq_zero_iff two_ne_zero |>.1 ((mul_eq_zero.1 hx).resolve_left (mul_pos (exp_pos _) (p0 x)).ne')
 rcases d0.eq_or_lt with rfl | dp
 · have g : ∀ x, exp ((1 - 0) * x) * (Tr μ (β + 0) (exp x) / exp x + Tr ν (β + 0) (exp x) / exp x) * V x ^ 2 = exp ((1 - 0) * x) *
    (Tr μ (β + 0) (exp x) / exp x * qv μ β x - Tr ν (β + 0) (exp x) / exp x * qv ν β x) * V x := fun x => by
    rw [add_zero]; simp only [hV, qv]; ring
   rw [funext g]; exact ⟨iL, L⟩
 have d1 : d < 1 := by linarith
 have k0 := C0_pos dp d1
 obtain ⟨iS, S⟩ := md_test (v := v) (V := V) (C := Mom μ (1 + β) + Mom μ (1 + β)) (M := Mom μ (1 + β) + Mom μ (1 + β) + (Mom μ (β + m) + Mom ν (β + m)))
  dp d2 (c1.add c2) BV.1 (BV.int one_pos (by linarith)) (fun x => by
   obtain ⟨a0, a1, _, a2, _⟩ := q1 x
   obtain ⟨b0, b1, _, b2, _⟩ := q2 x
   refine ⟨add_nonneg a0 b0, add_le_add a1 b1, ?_, by rw [abs_le]; constructor <;> linarith⟩
   have M1 := T0 μ P (1 + β)
   have M2 := add_nonneg (T0 μ P (β + m)) (T0 ν Q (β + m))
   rcases le_total x 0 with n | n
   · have := mul_le_of_le_one_left (add_nonneg a0 b0) (exp_le_one_iff.2 (mul_nonpos_of_nonneg_of_nonpos (by linarith : 0 ≤ 1 - 2 * d) n))
     linarith
   · have E : exp ((1 - 2 * d) * x) * exp ((m - 1) * x) ≤ 1 := by
      rw [← exp_add]; exact exp_le_one_iff.2 (by linarith [mul_nonneg (sub_nonneg.2 m2) n])
     linarith [mul_le_mul_of_nonneg_left (add_le_add a2 b2) (exp_pos ((1 - 2 * d) * x)).le, mul_le_mul_of_nonneg_right E M2])
  fun x w hw => by
   obtain ⟨a1, a2, a3⟩ := (q1 x).2.2.2.2 w hw
   obtain ⟨b1, b2, b3⟩ := (q2 x).2.2.2.2 w hw
   refine ⟨by linarith, by linarith, ?_⟩
   rw [abs_le]; constructor <;> linarith
 -- the representation
 have g : ∀ x, exp ((1 - d) * x) * (Tr μ (β + d) (exp x) / exp x + Tr ν (β + d) (exp x) / exp x) * V x ^ 2 = 40 *
   (exp ((1 - d) * x) * (Tr μ (β + d) (exp x) / exp x * qv μ β x - Tr ν (β + d) (exp x) / exp x * qv ν β x) * V x) + -(10 / C0 d) *
   (2 * (exp ((1 - 2 * d) * x) * v x * V x) * (∫ w in Ioi 0, mdI d V x w)
    + 19 / 10 * (exp ((1 - 2 * d) * x) * V x ^ 2) * ∫ w in Ioi 0, mdI d v x w) + 0 *
   (2 * (exp ((1 - 2 * d) * x) * v x * V x) * (∫ w in Ioi 0, mdI d V x w)
    + 19 / 10 * (exp ((1 - 2 * d) * x) * V x ^ 2) * ∫ w in Ioi 0, mdI d v x w) := fun x => by
  obtain ⟨i, a⟩ := md_rep pμ dp d1 iμ (mom μ P _ le_rfl (by linarith)) x
  obtain ⟨j, b⟩ := md_rep pν dp d1 iν (mom ν Q _ le_rfl (by linarith)) x
  have E : ∀ I A, C0 d * A = exp ((1 - d) * x) * I → exp ((1 - 2 * d) * x) * I / C0 d = exp ((1 - d) * x) * (A / exp x) := fun I A e => by
   rw [show (1 - 2 * d) * x = (1 - d) * x + ((1 - d) * x - x) by ring, exp_add, exp_sub, mul_assoc, div_mul_eq_mul_div, ← e]
   field_simp
  rw [(lin3 (h := mdI d V x) 1 (-1) 0 i j j fun w => by simp only [mdI, hV]; ring).2, (lin3 (h := mdI d v x) 1 1 0 i j j fun w => by simp only [mdI, hv]; ring).2]
  have E1 := E _ _ a
  have E2 := E _ _ b
  simp only [hv, hV]
  linear_combination (10 * (2 * (qv μ β x + qv ν β x) * (qv μ β x - qv ν β x) + 19 / 10 * (qv μ β x - qv ν β x) ^ 2)) * E1
   + 10 * (-2 * (qv μ β x + qv ν β x) * (qv μ β x - qv ν β x) + 19 / 10 * (qv μ β x - qv ν β x) ^ 2) * E2
 obtain ⟨i, k⟩ := lin3 _ _ _ iL iS iS g
 refine ⟨i, k.trans_le ?_⟩
 have := mul_nonneg (by positivity : 0 ≤ 10 / C0 d) S
 linarith

end
end Smol1
