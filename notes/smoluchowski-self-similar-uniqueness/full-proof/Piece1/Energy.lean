import Piece1.FactorId

/-! The energy estimate of Section 5, in the variable `x = log s`. No profiles. -/
open MeasureTheory Set Filter Topology Real Bio.smoluchowski_self_similar_uniqueness
open scoped ENNReal
namespace Smol1
noncomputable section

/-- A positive weight `W` with `0 ≤ W'/W = l ≤ 1/2` and `W ≤ C (1 + e^{mx})`. -/
structure Wt (W l : ℝ → ℝ) (m C : ℝ) : Prop where
 pos : ∀ x, 0 < W x
 d : ∀ x, HasDerivAt W (W x * l x) x
 l0 : ∀ x, 0 ≤ l x
 l1 : ∀ x, l x ≤ 1 / 2
 b : ∀ x, W x ≤ C * (1 + exp (m * x))

lemma Wt.cont {W l : ℝ → ℝ} {m C : ℝ} (w : Wt W l m C) : Continuous W :=
 continuous_iff_continuousAt.2 fun x => (w.d x).continuousAt

lemma Wt.mul {W l h : ℝ → ℝ} {a κ m C : ℝ} (w : Wt W l m C) (H : Bd a κ h) (m0 : 0 ≤ m) :
  Bd a (κ - m) (fun x => W x * h x) := by
 obtain ⟨c, D, hD⟩ := H
 have C0 : 0 ≤ C := by have := (w.pos 0).le.trans (w.b 0); rw [mul_zero, exp_zero] at this; linarith
 refine ⟨w.cont.mul c, C * (2 * D), fun c h1 h2 x => ?_⟩
 have a := hD c (by linarith) h2 x
 have b := mul_le_mul_of_nonneg_left (hD (c - m) (by linarith) (by linarith) x) (exp_pos (m * x)).le
 rw [mul_left_comm, ← exp_add, show m * x + (c - m) * x = c * x by ring] at b
 rw [abs_mul, abs_of_pos (w.pos x)]
 refine (mul_le_mul_of_nonneg_right (w.b x) (abs_nonneg _)).trans ?_
 linear_combination C * a + C * b

/-- `z' = r z - f` and `y' = t y - f` give `min (t²) (r²) ‖z‖² ≤ t ∫ f y`. -/
lemma en_pair {a b r t : ℝ} {f z y : ℝ → ℝ} (F : Bd a b f) (Z : Bd a b z) (Y : Bd a b y) (a0 : 0 < a) (b0 : 0 < b)
  (dz : ∀ x, HasDerivAt z (r * z x - f x) x) (dy : ∀ x, HasDerivAt y (t * y x - f x) x) :
  min (t ^ 2) (r ^ 2) * ∫ x, z x ^ 2 ≤ t * ∫ x, f x * y x := by
 have iZ := Z.intMul Z a0 b0 a0.le b0.le
 have iY := Y.intMul Y a0 b0 a0.le b0.le
 have iC := Z.intMul Y a0 b0 a0.le b0.le
 obtain ⟨_, e1, B0⟩ := F.quad Y a0 b0 fun x => (dy x).congr_deriv (by ring : _ = t * y x + -1 * f x)
 simp only [← sq] at iZ iY e1 B0
 have e2 := (lin3 r (-(r + t)) t iZ iC iY fun x => by ring).2.symm.trans
  (int_self_deriv (Z.sub Y) ((Z.cmul r).sub (Y.cmul t)) a0 b0 a0.le b0.le
   fun x => ((dz x).sub (dy x)).congr_deriv (by ring))
 set A := ∫ x, z x ^ 2
 set B := ∫ x, y x ^ 2
 set C := ∫ x, z x * y x
 have cs := (integral_nonneg fun x => sq_nonneg (A * y x - C * z x)).trans_eq
  (lin3 (A ^ 2) (-(2 * A * C)) (C ^ 2) iY iC iZ fun x => by ring).2
 have A0 : 0 ≤ A := integral_nonneg fun x => sq_nonneg _

 rw [show ∫ x, f x * y x = t * B by linarith]
 rcases A0.eq_or_lt with h | A1
 · rw [← h, mul_zero, ← mul_assoc]; exact mul_nonneg (mul_self_nonneg t) B0
 have k := mul_le_mul_of_nonneg_left (le_of_mul_le_mul_left (by linear_combination cs) A1 : C ^ 2 ≤ A * B)
  (sq_nonneg (r + t))
 rcases le_or_gt A B with h | h
 · refine (mul_le_mul_of_nonneg_right (min_le_left _ _) A0).trans ?_
   linear_combination t ^ 2 * h
 · refine (mul_le_mul_of_nonneg_right (min_le_right _ _) A0).trans ?_
   have := nonpos_of_mul_nonpos_left (a := r ^ 2 * A - t ^ 2 * B)
    (by linear_combination k + (r * A + t * B + (r + t) * C) * e2) (sub_pos.2 h)
   linarith

/-- A one-signed exponential series against a correlation: keep the first term. -/
lemma en_ker {l s C : ℝ} {f g : ℝ → ℝ} (l0 : -1 < l) (l1 : l < 1) (hs : ∀ j, 0 ≤ s * hc l (j + 1)) (fi : Integrable f)
  (gc : Continuous g) (gb : ∀ x, ‖g x‖ ≤ C) (pos : ∀ t, 1 ≤ t → 0 ≤ ∫ x, f x * Ac t g x) :
  s * hc l 1 * ∫ x, f x * Ac 1 g x ≤ s * (Gamma (2 - l) * ∫ x, f x * ∫ w in Ioi 0, Kk l w * g (x + w)) := by
 obtain ⟨Rc, Rb⟩ := en_corr fi gc gb
 have t1 : ∀ j : ℕ, (1:ℝ) ≤ (j:ℝ) + 1 := fun j => le_add_of_nonneg_left j.cast_nonneg
 have A : ∀ j : ℕ, ∫ x, f x * Ac ((j:ℝ) + 1) g x = ∫ w in Ioi 0, exp (-(((j:ℝ) + 1) * w)) * ∫ x, f x * g (x + w) :=
  fun j => (pair_swap fi gc gb (exp_int_Ioi (one_pos.trans_le (t1 j))).1).2
 have S := fun w (hw : 0 < w) => (kernel_series l1 hw).mul_left s
 have Ki := (kernel_mass l0 l1).1
 have H := hasSum_integral_of_dominated_convergence (μ := volume.restrict (Ioi 0))
  (F := fun j w => s * hc l (j + 1) * (exp (-(((j:ℝ) + 1) * w)) * ∫ x, f x * g (x + w)))
  (f := fun w => s * Gamma (2 - l) * (Kk l w * ∫ x, f x * g (x + w)))
  (fun j w => s * (hc l (j + 1) * exp (-(((j:ℝ) + 1) * w))) * ∫ x, ‖f x‖ * C)
  (fun j => Continuous.aestronglyMeasurable (by fun_prop)) (fun j => .of_forall fun w => by
   rw [norm_mul (s * _), norm_of_nonneg (hs j), norm_mul, norm_of_nonneg (exp_pos _).le, ← mul_assoc, ← mul_assoc s]
   exact mul_le_mul_of_nonneg_left (Rb w) (mul_nonneg (hs j) (exp_pos _).le))
  (ae_Ioi fun w hw => (S w hw).summable.mul_right _)
  (((Ki.const_mul (s * Gamma (2 - l))).mul_const (∫ x, ‖f x‖ * C)).congr
   (ae_Ioi fun w hw => by
    simp only; rw [tsum_mul_right, (S w hw).tsum_eq, mul_assoc s]))
  (ae_Ioi fun w hw => by
   rw [show ∀ a, s * Gamma (2 - l) * (Kk l w * a) = s * (Gamma (2 - l) * Kk l w) * a from fun a => by ring]
   exact ((S w hw).mul_right _).congr_fun fun j => by ring)
 simp only [integral_const_mul, ← A] at H
 have h := le_hasSum H 0 fun j _ => mul_nonneg (hs j) (pos _ (t1 j))
 rw [← (pair_swap fi gc gb Ki).2] at h
 simp only [Nat.cast_zero, zero_add] at h
 linear_combination h

/-- For an increasing weight the correlation `∫ W(y) U(y) U(y+x) dy`, `x > 0`, is at most its value at `0`. -/
lemma en_mass {a κ m C : ℝ} {W l U k : ℝ → ℝ} (w : Wt W l m C) (BU : Bd a κ U) (a0 : 0 < a) (m0 : 0 ≤ m) (mκ : m < κ)
  (ki : IntegrableOn k (Ioi 0)) (k0 : ∀ x, 0 < x → 0 ≤ k x) :
  ∫ x in Ioi 0, k x * ∫ y, W y * U y * U (y + x) ≤ (∫ x in Ioi 0, k x) * ∫ x, W x * U x * U x := by
 have κ0 : 0 < κ := m0.trans_lt mκ
 have BH := w.mul BU m0
 have Hi := BH.int a0 (sub_pos.2 mκ)
 have iN := BH.intMul BU a0 (sub_pos.2 mκ) a0.le κ0.le
 obtain ⟨M, hM⟩ := BU.bdd a0.le κ0.le
 obtain ⟨Rc, Rb⟩ := en_corr Hi BU.1 hM
 rw [← integral_mul_const]
 refine setIntegral_mono_on (ki.mul_bdd Rc.aestronglyMeasurable (.of_forall Rb)) (ki.mul_const _) measurableSet_Ioi
  fun x (hx : 0 < x) => mul_le_mul_of_nonneg_left ?_ (k0 x hx)
 have i2 := iN.comp_add_right x
 obtain ⟨j, e⟩ := lin3 (1 / 2) (1 / 2) 0 iN i2 i2 fun y => rfl
 rw [integral_add_right_eq_self (fun y => W y * U y * U y) x] at e
 refine (integral_mono (Hi.mul_bdd (g := fun y => U (y + x)) (c := M) (by have := BU.1; fun_prop)
  (.of_forall fun y => hM _)) j fun y => ?_).trans (by linarith)
 have a := mul_le_mul_of_nonneg_right (monotone_of_hasDerivAt_nonneg w.d (fun x => mul_nonneg (w.pos x).le (w.l0 x))
  (by linarith : y ≤ y + x)) (sq_nonneg (U (y + x)))
 have b := mul_nonneg (w.pos y).le (sq_nonneg (U y - U (y + x)))
 linear_combination (a + b) / 2

/-- The lower factor: keep the constant kernel, the past and the first future term. -/
lemma en_low {α β a ρ : ℝ} {U V F : ℝ → ℝ} (hb : -1 < β) (h0 : β ≤ 0) (h1 : α < 1) (h3 : 1 / 2 < α - β)
  (D0 : 0 ≤ Dst α β) (a0 : 0 < a) (a1 : a < 1 - (α - β) / 2) (σ0 : α - β < ρ) (BU : Bd a ρ U)
  (U0 : ∫ x, U x = 0) (eV : ∀ x, V x = exp ((α - β) * x) * U x)
  (eF : ∀ x, F x = (∫ w in Ioi 0, Kk β w * V (x + w)) + cpst β * Kc 1 V x + cst β * ∫ y in Ioi x, V y) :
  Integrable (fun x => U x * F x) ∧
   ∫ x, U x * F x ≤ -(Dst α β * ∫ x, (exp ((α - β) / 2 * x) * ∫ y in Ioi x, U y) ^ 2) := by
 have eD : (1 - β) * Dst α β = (1 - β ^ 2) * ((α - β) / 2) - β * (((α - β) / 2) ^ 2 / (1 + (α - β) / 2))
   - (1 - β) * (1 + β / 2) * β * min (1 - (α - β) / 2) (((α - β) / 2) ^ 2 / (1 - (α - β) / 2)) := by
  unfold Dst
  have : 1 + (α - β) / 2 ≠ 0 := by linarith
  have : 1 - β ≠ 0 := by linarith
  field_simp
  ring
 obtain ⟨r, hr⟩ : ∃ r, r = (α - β) / 2 := ⟨_, rfl⟩
 have dr : α - β = 2 * r := by linarith
 rw [← hr] at eD a1 ⊢
 simp only [dr] at eV σ0
 have r0 : 0 < r := by linarith
 have r1 : r < 1 := by linarith
 have β1 : β < 1 := by linarith
 have ρ0 : 0 < ρ := by linarith
 obtain ⟨τ, τ0, τ1, τρ⟩ : ∃ τ, 0 < τ ∧ τ < 1 ∧ τ ≤ ρ - 2 * r := ⟨min (ρ - 2 * r) (1 / 2),
  lt_min (by linarith) (by norm_num), (min_le_right _ _).trans_lt (by norm_num), min_le_left _ _⟩
 obtain ⟨dT, _, BT⟩ := BU.tail a0 ρ0
 have BT := BT U0
 set T := fun x => ∫ y in Ioi x, U y
 set Tr := fun x => exp (r * x) * T x with hTr
 set Vr := fun x => exp (r * x) * U x with hVr
 have vr : ∀ x, Vr x = exp (r * x) * U x := fun _ => rfl
 have BTr : Bd a τ Tr := (BT.expMul r).mono (by linarith) (by linarith)
 have BVr : Bd a τ Vr := (BU.expMul r).mono (by linarith) (by linarith)
 have dTr : ∀ x, HasDerivAt Tr (r * Tr x - Vr x) x := fun x =>
  (((hasDerivAt_id x).const_mul r).exp.mul (dT x)).congr_deriv (by simp only [hTr, hVr, id]; ring)
 have eV' : V = fun y => exp (r * y) * Vr y := funext fun x => by
  rw [eV, hVr, ← mul_assoc, ← exp_add]; congr 2; ring
 have BV : Bd a τ V := by rw [funext eV]; exact (BU.expMul (2 * r)).mono (by linarith) τρ
 obtain ⟨dS, Sb, _⟩ := BV.tail a0 τ0
 have Ui := BU.int a0 ρ0
 have iUS := Ui.mul_bdd (continuous_iff_continuousAt.2 fun x => (dS x).continuousAt).aestronglyMeasurable (.of_forall Sb)
 have iTV := BT.intMul BV a0 ρ0 a0.le τ0.le
 have iX := BTr.intMul BTr a0 τ0 a0.le τ0.le
 have iK := BU.intMul (Kc_bd BV (by linarith) τ1).1 a0 ρ0 a0.le τ0.le
 obtain ⟨M, hM⟩ := BV.bdd a0.le τ0.le
 have iA := (pair_swap Ui BV.1 hM (kernel_mass hb β1).1).1
 simp only [← sq] at iX
 -- the constant kernel
 have c : ∫ x, U x * ∫ y in Ioi x, V y = -(r * ∫ x, Tr x ^ 2) := by
  have h := integral_mul_deriv_eq_deriv_mul_of_integrable (fun x _ => dT x) (fun x _ => dS x)
   (iTV.neg.congr (.of_forall fun x => (mul_neg _ _).symm)) (iUS.neg.congr (.of_forall fun x => (neg_mul _ _).symm))
   ((BT.int a0 ρ0).mul_bdd (continuous_iff_continuousAt.2 fun x => (dS x).continuousAt).aestronglyMeasurable (.of_forall Sb))
  have z := (lin3 r (-1) 0 iX iTV iTV fun x => by simp only [eV', hVr, hTr]; ring).2.symm.trans
   (int_self_deriv BTr ((BTr.cmul r).sub BVr) a0 τ0 a0.le τ0.le dTr)
  simp only [mul_neg, neg_mul, integral_neg, neg_neg] at h
  linarith
 -- the past
 obtain ⟨BK, dK⟩ := Kc_bd BVr (by linarith) (show τ < 1 + r by linarith)
 have p := en_pair (t := -(1 + r)) BVr BTr (BK.cmul (-1)) a0 τ0 dTr
  fun x => ((dK x).const_mul (-1)).congr_deriv (by ring)
 rw [min_eq_right (by nlinarith), (lin3 (h := fun x => Vr x * (-1 * Kc (1 + r) Vr x)) (-1) 0 0 (BU.intMul (Kc_bd BV (by linarith) τ1).1 a0 ρ0 a0.le τ0.le) iX iX fun x => by
  rw [eV', (res_exp r 1 Vr x).1, vr]; ring).2] at p
 -- the future
 have eA : ∀ t, ∫ x, U x * Ac t V x = ∫ x, Vr x * Ac (t - r) Vr x := fun t =>
  integral_congr_ae (.of_forall fun x => by simp only; rw [eV', (res_exp r t Vr x).2, vr]; ring)
 have q : ∀ t, 1 ≤ t → min ((t - r) ^ 2) (r ^ 2) * ∫ x, Tr x ^ 2 ≤ (t - r) * ∫ x, U x * Ac t V x := fun t ht => by
  obtain ⟨B, d⟩ := Ac_bd BVr (by linarith) (show a < t - r by linarith)
  rw [eA]; exact en_pair BVr BTr B a0 τ0 dTr d
 have X0 : 0 ≤ ∫ x, Tr x ^ 2 := integral_nonneg fun x => sq_nonneg _
 have fut := en_ker (s := -1) hb β1 (fun j => by linarith [(hc_sign hb β1 j).2 h0]) Ui BV.1 hM fun t ht =>
  nonneg_of_mul_nonneg_right ((mul_nonneg (by positivity) X0).trans (q t ht)) (show 0 < t - r by linarith)
 have q := q 1 le_rfl
 obtain ⟨iF, e⟩ := lin3 (h := fun x => U x * F x) 1 (cpst β) (cst β) iA iK iUS fun x => by rw [eF]; ring
 refine ⟨iF, ?_⟩
 rw [e, c]
 have n0 : 0 < 1 - β := by linarith
 have G0 := Gamma_pos_of_pos n0
 have G2 : Gamma (2 - β) = (1 - β) * Gamma (1 - β) := Gamma_two_sub β1
 have G1 : Gamma (1 - β) ≤ 1 := by
  have h := convexOn_Gamma.2 (mem_Ioi.2 one_pos) (mem_Ioi.2 two_pos)
   (show (0:ℝ) ≤ 1 + β by linarith) (show (0:ℝ) ≤ -β by linarith) (by ring)
  simp only [smul_eq_mul, Gamma_one, Gamma_two, mul_one] at h
  rw [show 1 + β + -β * 2 = 1 - β by ring] at h
  linarith
 have g0 : 0 < Gamma (2 - β) := by rw [G2]; positivity
 obtain ⟨c1, c2⟩ := cst_mul β1
 have h1' : hc β 1 = (1 - β) * (1 + β / 2) * β := by unfold hc; norm_num [Finset.prod_range_succ]
 have s0 : 0 < 1 - r := by linarith
 have p' : r ^ 2 / (1 + r) * ∫ x, Tr x ^ 2 ≤ ∫ x, U x * Kc 1 V x := by
  rw [div_mul_eq_mul_div, div_le_iff₀ (by linarith)]; linear_combination p
 have q' : min (1 - r) (r ^ 2 / (1 - r)) * ∫ x, Tr x ^ 2 ≤ ∫ x, U x * Ac 1 V x := by
  refine le_of_mul_le_mul_left (le_trans (le_of_eq ?_) q) s0
  rw [← mul_assoc, mul_min_of_nonneg _ _ s0.le, mul_div_cancel₀ _ s0.ne', ← sq]
 rw [h1'] at fut
 have k : (1 - β) * (1 + β / 2) * β ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (mul_nonneg n0.le (by linarith)) h0
 refine le_of_mul_le_mul_left ?_ g0
 linear_combination fut + mul_le_mul_of_nonpos_left p' h0 + mul_le_mul_of_nonpos_left q' k
  + (∫ x, U x * Kc 1 V x) * c1 - r * (∫ x, Tr x ^ 2) * c2 + (∫ x, Tr x ^ 2) * eD
  + (1 - β) * mul_le_mul_of_nonneg_right G1 (mul_nonneg D0 X0) + Dst α β * (∫ x, Tr x ^ 2) * G2

/-- Weighted integration by parts: if `U = t Y + k Y'` then `∫ W U Y ≤ ∫ W U² / (t - k l/2)`. -/
lemma en_weight {a κ m C t k : ℝ} {U Y W l : ℝ → ℝ} (w : Wt W l m C) (BU : Bd a κ U) (BY : Bd a κ Y) (a0 : 0 < a)
  (m0 : 0 ≤ m) (mκ : m < κ) (k1 : k = 1 ∨ k = -1) (t1 : 1 ≤ t) (dY : ∀ x, HasDerivAt Y (k * (U x - t * Y x)) x) :
  Integrable (fun x => W x * U x ^ 2 / (t - k * l x / 2)) ∧
   0 ≤ ∫ x, W x * U x * Y x ∧ ∫ x, W x * U x * Y x ≤ ∫ x, W x * U x ^ 2 / (t - k * l x / 2) := by
 have κ0 : 0 < κ := m0.trans_lt mκ
 have σ0 : 0 < κ - m := sub_pos.2 mκ
 have mm : ∀ x, 3 / 4 ≤ t - k * l x / 2 := fun x => by
  have := w.l0 x
  have := w.l1 x
  rcases k1 with rfl | rfl <;> linarith
 have kk : k * k = 1 := by rcases k1 with rfl | rfl <;> norm_num
 have lm : Measurable l := by
  rw [show l = fun x => deriv W x / W x from funext fun x => by
   rw [(w.d x).deriv, mul_div_cancel_left₀ _ (w.pos x).ne']]
  exact (measurable_deriv W).div w.cont.measurable
 have iUU := (w.mul BU m0).intMul BU a0 σ0 a0.le κ0.le
 have iYY := (w.mul BY m0).intMul BY a0 σ0 a0.le κ0.le
 have iUY := (w.mul BU m0).intMul BY a0 σ0 a0.le κ0.le
 have um := BU.1.measurable
 have wm := w.cont.measurable
 have iq : Integrable (fun x => W x * U x ^ 2 / (t - k * l x / 2)) := by
  refine (iUU.const_mul (4 / 3)).mono' (Measurable.aestronglyMeasurable (by fun_prop)) (.of_forall fun x => ?_)
  have u : 0 ≤ W x * U x ^ 2 := mul_nonneg (w.pos x).le (sq_nonneg _)
  rw [norm_of_nonneg (div_nonneg u (by linarith [mm x])), div_le_iff₀ (by linarith [mm x])]
  linear_combination 4 / 3 * mul_le_mul_of_nonneg_left (mm x) u
 have il : Integrable (fun x => l x * (W x * Y x * Y x)) :=
  iYY.bdd_mul (c := 1 / 2) lm.aestronglyMeasurable (.of_forall fun x => by rw [norm_of_nonneg (w.l0 x)]; exact w.l1 x)
 obtain ⟨iD, eD⟩ := lin3 (h := fun x => W x * l x * Y x ^ 2 + W x * (2 * Y x * (k * (U x - t * Y x))))
  1 (2 * k) (-(2 * k * t)) il iUY iYY fun x => by ring
 rw [integral_eq_zero_of_hasDerivAt_of_integrable (f := fun x => W x * Y x ^ 2) (fun x =>
  ((w.d x).mul ((dY x).pow 2)).congr_deriv (by simp only [Pi.pow_apply]; push_cast; ring)) iD
  (iYY.congr (.of_forall fun x => by ring))] at eD
 obtain ⟨iM, eM⟩ := lin3 (h := fun x => (t - k * l x / 2) * (W x * Y x ^ 2)) t (-(k / 2)) 0 iYY il il fun x => by ring
 have e : ∫ x, W x * U x * Y x = ∫ x, (t - k * l x / 2) * (W x * Y x ^ 2) := by
  rw [eM]
  linear_combination (-(k / 2)) * eD - ((∫ x, W x * U x * Y x) - t * ∫ x, W x * Y x * Y x) * kk
 have M0 : ∀ x, 0 < t - k * l x / 2 := fun x => by linarith [mm x]
 refine ⟨iq, e ▸ integral_nonneg fun x => mul_nonneg (M0 x).le (mul_nonneg (w.pos x).le (sq_nonneg _)), ?_⟩
 obtain ⟨i, v⟩ := lin3 (1 / 2) (1 / 2) 0 iq iM iM fun x => rfl
 have h := (integral_mono iUY i fun x => ?_).trans_eq v
 · linarith
 have m0 := M0 x
 simp only
 generalize t - k * l x / 2 = M at m0 ⊢
 have d : W x * U x ^ 2 / M + M * (W x * Y x ^ 2) - 2 * (W x * U x * Y x) = W x * (U x - M * Y x) ^ 2 / M := by
  field_simp; ring
 have := div_nonneg (mul_nonneg (w.pos x).le (sq_nonneg (U x - M * Y x))) m0.le
 linarith

/-- Section 5: the two factor identities with `S (W E + F) = W U` force `U = 0`. -/
theorem en_core {α β a κ ρ m C w0 : ℝ} {U V W l S E F ψ : ℝ → ℝ} (hb : -1 < β) (h0 : β ≤ 0) (h1 : α < 1)
  (h3 : 1 / 2 < α - β) (D0 : 0 < Dst α β) (a0 : 0 < a) (a1 : a < 1 - (α - β) / 2) (σ0 : α - β < ρ)
  (m0 : 0 ≤ m) (mκ : m < κ) (κ1 : κ < 1) (κρ : κ ≤ ρ) (BU : Bd a ρ U) (U0 : ∫ x, U x = 0)
  (w : Wt W l m C) (S0 : ∀ x, 0 < S x) (eV : ∀ x, V x = exp ((α - β) * x) * U x)
  (eE : ∀ x, E x = (∫ w in Ioi 0, Kk α w * U (x + w)) + cpst α * Kc 1 U x + cst α * ∫ y in Ioi x, U y)
  (eF : ∀ x, F x = (∫ w in Ioi 0, Kk β w * V (x + w)) + cpst β * Kc 1 V x + cst β * ∫ y in Ioi x, V y)
  (pt : ∀ x, S x * (W x * E x + F x) = W x * U x)
  (Wr : ∀ x, (W x - w0) ^ 2 ≤ ψ x * (W x * exp ((α - β) * x)))
  (cases : (0 ≤ α ∧ ∃ R, (∀ x, ψ x = R) ∧ ∀ x, K1 α + (1 - α ^ 2) ^ 2 * R / (4 * Gamma (2 - α) * Dst α β)
      + Fa α * (l x / (2 - l x)) < Gamma (2 - α) / S x) ∨
    (α < 0 ∧ ∃ θ, (∀ x, ψ x = θ / S x) ∧ θ * (1 - α ^ 2) ^ 2 < 4 * Gamma (2 - α) * Dst α β)) : ∀ x, U x = 0 := by
 have κ0 : 0 < κ := m0.trans_lt mκ
 have ρ0 : 0 < ρ := κ0.trans_le κρ
 have α0 : -1 < α := by linarith
 have n0 : 0 < 1 - α := by linarith
 have G0 : 0 < Gamma (2 - α) := Gamma_pos_of_pos (by linarith)
 have BK : Bd a κ U := BU.mono le_rfl κρ
 have σ1 : 0 < κ - m := sub_pos.2 mκ
 obtain ⟨iUF, low⟩ := en_low hb h0 h1 h3 D0.le a0 a1 σ0 BU U0 eV eF
 obtain ⟨dT, _, BT⟩ := BU.tail a0 ρ0
 have BT := BT U0
 set T := fun x => ∫ y in Ioi x, U y
 have BH := w.mul BK m0
 have Hi := BH.int a0 σ1
 obtain ⟨M, hM⟩ := BK.bdd a0.le κ0.le
 obtain ⟨Ki, Km⟩ := kernel_mass α0 h1
 obtain ⟨BY, dY⟩ := Kc_bd BK (by linarith) κ1
 have iA := (pair_swap Hi BU.1 hM Ki).1
 have iHT := BH.intMul BT a0 σ1 a0.le ρ0.le
 have iN := BH.intMul BK a0 σ1 a0.le κ0.le
 obtain ⟨iHE, eHE⟩ := lin3 (h := fun x => W x * U x * E x) 1 (cpst α) (cst α) iA (BH.intMul BY a0 σ1 a0.le κ0.le) iHT
  fun x => by rw [eE]; ring
 -- identity (12)
 obtain ⟨iS, eS⟩ := lin3 (h := fun x => W x * U x * U x / S x) 1 1 0 iHE iUF iUF fun x => by
  rw [div_eq_iff (S0 x).ne']
  linear_combination (-U x) * pt x
 -- the cross term
 have iψ : Integrable (fun x => ψ x * (W x * U x * U x)) := by
  rcases cases with ⟨_, R, e, _⟩ | ⟨_, θ, e, _⟩
  · simp only [e]; exact iN.const_mul R
  · exact (iS.const_mul θ).congr (.of_forall fun x => by simp only [e]; ring)
 have L0 := mul_pos G0 D0
 have cross : (1 - α ^ 2) * ∫ x, W x * U x * T x ≤ Gamma (2 - α) * Dst α β * (∫ x, (exp ((α - β) / 2 * x) * T x) ^ 2)
   + (1 - α ^ 2) ^ 2 / (4 * (Gamma (2 - α) * Dst α β)) * ∫ x, ψ x * (W x * U x * U x) := by
  have iUT := BU.intMul BT a0 ρ0 a0.le ρ0.le
  have z := (BU.quad BT a0 ρ0 fun x => (dT x).congr_deriv (by ring : _ = 0 * _ + -1 * U x)).2.1
  have B : Bd a (ρ - (α - β) / 2) _ := (BT.expMul ((α - β) / 2)).mono (by linarith) le_rfl
  have iX := B.intMul B a0 (by linarith) a0.le (by linarith)
  obtain ⟨i, e⟩ := lin3 (h := fun x => (1 - α ^ 2) * ((W x - w0) * U x * T x)) (1 - α ^ 2) (-((1 - α ^ 2) * w0)) 0
   iHT iUT iUT fun x => by ring
  obtain ⟨j, f⟩ := lin3 (Gamma (2 - α) * Dst α β) ((1 - α ^ 2) ^ 2 / (4 * (Gamma (2 - α) * Dst α β))) 0 iX iψ iψ
   fun x => rfl
  have := (e.symm.trans_le (integral_mono i j fun x => ?_)).trans_eq f
  · simp only [← sq] at this
    linear_combination this - (1 - α ^ 2) * w0 * z
  have ex : exp ((α - β) / 2 * x) * exp ((α - β) / 2 * x) = exp ((α - β) * x) := by rw [← exp_add]; congr 1; ring
  have h := mul_le_mul_of_nonneg_right (Wr x) (sq_nonneg (U x))
  have E0 := exp_pos ((α - β) * x)
  simp only
  rw [show ∀ t, exp ((α - β) / 2 * x) * t * (exp ((α - β) / 2 * x) * t) = exp ((α - β) * x) * t ^ 2 from
   fun t => by rw [← ex]; ring]
  generalize Gamma (2 - α) * Dst α β = L at L0 ⊢
  refine le_of_mul_le_mul_left ?_ (show 0 < 4 * L * exp ((α - β) * x) by positivity)
  have e : 4 * L * exp ((α - β) * x) * ((1 - α ^ 2) ^ 2 / (4 * L) * (ψ x * (W x * U x * U x)))
    = (1 - α ^ 2) ^ 2 * (ψ x * (W x * exp ((α - β) * x)) * U x ^ 2) := by field_simp
  linear_combination sq_nonneg (2 * L * exp ((α - β) * x) * T x - (1 - α ^ 2) * ((W x - w0) * U x))
   + (1 - α ^ 2) ^ 2 * h - e
 obtain ⟨c1, c2⟩ := cst_mul h1
 have main : Gamma (2 - α) * (∫ x, W x * U x * U x / S x)
   ≤ Gamma (2 - α) * (∫ x, W x * U x * ∫ w in Ioi 0, Kk α w * U (x + w)) + α * (∫ x, W x * U x * Kc 1 U x)
    + (1 - α ^ 2) ^ 2 / (4 * (Gamma (2 - α) * Dst α β)) * ∫ x, ψ x * (W x * U x * U x) := by
  rw [eS, eHE]
  linear_combination Gamma (2 - α) * low + cross + (∫ x, W x * U x * Kc 1 U x) * c1 + (∫ x, W x * U x * T x) * c2
 have past := en_weight (t := 1) (k := 1) w BK BY a0 m0 mκ (.inl rfl) le_rfl fun x => (dY x).congr_deriv (by ring)
 have wt := fun (t : ℝ) (t1 : 1 ≤ t) => by
  obtain ⟨B, dB⟩ := Ac_bd BK (by linarith) (show a < t by linarith)
  exact en_weight (k := -1) w BK B a0 m0 mκ (.inr rfl) t1 fun x => (dB x).congr_deriv (by ring)
 -- the conclusion, from a positive weight
 have finish : ∀ q Φ : ℝ → ℝ, (∀ x, 0 < q x) → (∀ x, Φ x = q x * (W x * U x * U x)) → Integrable Φ → ∫ x, Φ x ≤ 0 →
   ∀ x, U x = 0 := fun q Φ q0 e i le => zero_of_int BU.1 (fun x => by
    rw [e, mul_assoc]; exact mul_nonneg (q0 x).le (mul_nonneg (w.pos x).le (mul_self_nonneg _))) i le fun x hx => by
  simpa [e, (q0 x).ne', (w.pos x).ne'] using hx
 rcases cases with ⟨α0', R, eψ, br⟩ | ⟨α0', θ, eψ, hθ⟩
 · have p1 := (hc_sign α0 h1 0).1 α0'
   obtain ⟨Rc, Rb⟩ := en_corr Hi BU.1 hM

   have A : Gamma (2 - α) * (∫ x, W x * U x * ∫ w in Ioi 0, Kk α w * U (x + w))
     ≤ (K1 α - α - hc α 1) * (∫ x, W x * U x * U x) + hc α 1 * ∫ x, W x * U x * Ac 1 U x := by
    obtain ⟨e1, v1⟩ := exp_int_Ioi one_pos

    have r : ∀ {g : ℝ → ℝ}, IntegrableOn g (Ioi 0) → IntegrableOn (fun x => g x * ∫ y, W y * U y * U (y + x)) (Ioi 0) :=
     fun i => i.mul_bdd Rc.aestronglyMeasurable (.of_forall Rb)
    have s := en_mass (k := fun x => Gamma (2 - α) * Kk α x - hc α 1 * exp (-(1 * x))) w BK a0 m0 mκ
     ((Ki.const_mul _).sub (e1.const_mul _)) fun x hx => sub_nonneg.2 (by
      simpa using le_hasSum (kernel_series h1 hx) 0 fun j _ => mul_nonneg ((hc_sign α0 h1 j).1 α0') (exp_pos _).le)
    rw [(lin3 (h := fun x => (Gamma (2 - α) * Kk α x - hc α 1 * exp (-(1 * x))) * ∫ y, W y * U y * U (y + x))
      (Gamma (2 - α)) (-hc α 1) 0 (r Ki) (r e1) (r e1) fun x => by ring).2,
     (lin3 (h := fun x => Gamma (2 - α) * Kk α x - hc α 1 * exp (-(1 * x))) (Gamma (2 - α)) (-hc α 1) 0 Ki e1 e1
      fun x => by ring).2, v1, ← (pair_swap Hi BU.1 hM Ki).2,
     ← (pair_swap Hi BU.1 hM e1).2] at s
    have := mul_le_mul_of_nonneg_right (Km α0') (integral_nonneg fun x => by
     have := mul_nonneg (w.pos x).le (mul_self_nonneg (U x)); rwa [← mul_assoc] at this : 0 ≤ ∫ x, W x * U x * U x)
    unfold Ac
    linear_combination s + this
   have wt := wt 1 le_rfl
   obtain ⟨j, e⟩ := lin3 (K1 α - α - hc α 1 + (1 - α ^ 2) ^ 2 * R / (4 * Gamma (2 - α) * Dst α β)) (hc α 1) α
    iN wt.1 past.1 fun x => rfl
   obtain ⟨i, f⟩ := lin3 (Gamma (2 - α)) (-1) 0 iS j j fun x => rfl
   refine finish (fun x => Gamma (2 - α) / S x - (K1 α - α - hc α 1 + (1 - α ^ 2) ^ 2 * R / (4 * Gamma (2 - α) * Dst α β)
    + hc α 1 / (1 - -1 * l x / 2) + α / (1 - 1 * l x / 2))) _ (fun x => ?_) (fun x => ?_) i ?_
   · have a := w.l0 x
     have b := w.l1 x
     have q : hc α 1 = (1 - α) * (1 + α / 2) * α := by unfold hc; norm_num [Finset.prod_range_succ]
     have e : K1 α + Fa α * (l x / (2 - l x)) - (K1 α - α - hc α 1 + hc α 1 / (1 - -1 * l x / 2) + α / (1 - 1 * l x / 2))
       = 4 / 5 * hc α 1 * l x * (1 - 2 * l x) / ((2 - l x) * (2 + l x)) := by
      have : 2 - l x ≠ 0 := by linarith
      have : 2 + l x ≠ 0 := by linarith
      rw [q, Fa, show 1 - -1 * l x / 2 = (2 + l x) / 2 by ring, show 1 - 1 * l x / 2 = (2 - l x) / 2 by ring]
      field_simp
      ring
     have := div_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ 4 / 5) p1) a)
      (show 0 ≤ 1 - 2 * l x by linarith)) (show 0 ≤ (2 - l x) * (2 + l x) from mul_nonneg (by linarith) (by linarith))
     linarith [br x]
   · ring
   · rw [f, e]
     simp only [eψ, integral_const_mul] at main
     linear_combination main + A + hc α 1 * wt.2.2 + α * past.2.2
 · have G1 : 1 ≤ Gamma (2 - α) := by
    have h := Gamma_strictMonoOn_Ici.monotoneOn (mem_Ici.2 le_rfl) (mem_Ici.2 (show (2:ℝ) ≤ 2 - α by linarith)) (by linarith)
    rwa [Gamma_two] at h
   have θ1 : (1 - α ^ 2) ^ 2 / (4 * (Gamma (2 - α) * Dst α β)) * θ < 1 := by
    rw [div_mul_eq_mul_div, div_lt_one (by positivity)]; linear_combination hθ
   have fut := en_ker (s := -1) α0 h1 (fun j => by linarith [(hc_sign α0 h1 j).2 α0'.le]) Hi BU.1 hM fun t ht => (wt t ht).2.1
   have h := mul_nonpos_of_nonpos_of_nonneg ((hc_sign α0 h1 0).2 α0'.le) (wt 1 le_rfl).2.1
   have ψe : ∫ x, ψ x * (W x * U x * U x) = θ * ∫ x, W x * U x * U x / S x := by
    rw [← integral_const_mul]
    congr 1; funext x; rw [eψ]; ring
   rw [ψe] at main
   refine finish (fun x => 1 / S x) _ (fun x => one_div_pos.2 (S0 x)) (fun x => by ring) iS
    (nonpos_of_mul_nonpos_right (a := Gamma (2 - α) - (1 - α ^ 2) ^ 2 / (4 * (Gamma (2 - α) * Dst α β)) * θ) ?_ (by linarith))
   linear_combination main + fut + h + mul_nonpos_of_nonpos_of_nonneg α0'.le past.2.1

end
end Smol1
