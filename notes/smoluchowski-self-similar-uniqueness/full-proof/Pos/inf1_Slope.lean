import Pos.LeftLimit15
import Pos.inf1_Cpt
/-! The slope bound `f' ≤ (1 + (a+b)/4) f` (CONTINUATION-SHORT 3). At an extremal slope the differentiated flux
equation gives `V`, the flux equation tested with `min 1 x` gives `T`, and the two contradict each other. -/
open MeasureTheory Set Filter Topology Real Bio.smoluchowski_self_similar_uniqueness
namespace Smol1
noncomputable section

/-! ### translates and their limits -/
lemma LSol.shift {q : ℝ × ℝ} {f : ℝ → ℝ} {δ : ℝ} {C : NNReal} (s : LSol q f δ C) (w : ℝ) :
    LSol q (fun x => f (w + x)) δ C :=
  ⟨s.h, lip_add s.lf w, s.d0, fun _ => s.b _, fun v => by rw [LB_shift]; exact s.eq _⟩

lemma LSol.limit {q : ℝ × ℝ} {f : ℝ → ℝ} {δ : ℝ} {C : NNReal} (s : LSol q f δ C) (w : ℕ → ℝ) :
    ∃ (σ : ℕ → ℕ) (F : ℝ → ℝ), StrictMono σ ∧ LSol q F δ C ∧ ∀ x, Tendsto (fun n => f (w (σ n) + x)) atTop (𝓝 (F x)) := by
  have hq : ∀ p ∈ ({q} : Set (ℝ × ℝ)), 0 < p.2 ∧ p.2 ≤ p.1 ∧ p.1 + p.2 < 1 := fun p hp => by
    rw [mem_singleton_iff.1 hp]; exact s.h
  obtain ⟨Q, hQ, σ, F, σm, -, lF, tF, eF⟩ := sol_limit (k := Lc) isCompact_singleton
    (fun p hp => ⟨(hq p hp).1, (hq p hp).2.1, (hq p hp).2.2⟩) (Lc_lim isCompact_singleton hq) (q := fun _ => q)
    (fun _ => mem_singleton _) (g := fun n x => f (w n + x)) (fun n => lip_add s.lf _)
    (fun n x => ⟨(s.pos _).le, (s.b _).2⟩) fun n x => (s.shift (w n)).eq x
  rw [mem_singleton_iff.1 hQ] at eF
  exact ⟨σ, F, σm, ⟨s.h, lF, s.d0, fun x => ⟨ge_of_tendsto' (tF x) fun n => (s.b _).1,
    le_of_tendsto' (tF x) fun n => (s.b _).2⟩, eF⟩, tF⟩

/-- from the derivative bound to the integrated form -/
lemma growth {f D : ℝ → ℝ} {s : ℝ} (d : ∀ v, HasDerivAt f (D v) v) (h : ∀ v, D v ≤ s * f v) (v t : ℝ) (t0 : 0 ≤ t) :
    f (v + t) ≤ f v * exp (s * t) := by
  have A : Antitone fun x => f x * exp (-(s * x)) := antitone_of_hasDerivAt_nonpos
    (f' := fun x => (D x - s * f x) * exp (-(s * x)))
    (fun x => ((d x).mul ((hasDerivAt_id' x).const_mul s).neg.exp).congr_deriv (by simp only [Pi.neg_apply]; ring))
    fun x => mul_nonpos_of_nonpos_of_nonneg (by linarith only [h x]) (exp_pos _).le
  have := mul_le_mul_of_nonneg_right (A (le_add_of_nonneg_right t0 : v ≤ v + t)) (exp_pos (s * (v + t))).le
  simp only [mul_assoc, ← exp_add, neg_add_cancel, exp_zero, mul_one] at this
  refine this.trans_eq ?_
  ring_nf

/-! ### the flux equation tested with `min 1 x` -/
lemma max_mul {x : ℝ} : x * (max 1 x)⁻¹ = min 1 x := by
  rcases le_total 1 x with h | h
  · rw [max_eq_right h, min_eq_left h, mul_inv_cancel₀ (by linarith)]
  · rw [max_eq_left h, min_eq_right h, inv_one, mul_one]

lemma flux_mass {a b : ℝ} {φ : ℝ → ℝ} (mφ : Measurable φ) (nn : ∀ x, 0 ≤ φ x) (l : Lin a b (fun x => φ x / 2) φ)
    (ia : IntegrableOn (fun x => x ^ a * φ x) (Ioi 1)) (ib : IntegrableOn (fun x => x ^ b * φ x) (Ioi 1))
    (ja : IntegrableOn (fun x => x ^ (1 + a) * φ x) (Ioo 0 1)) (jb : IntegrableOn (fun x => x ^ (1 + b) * φ x) (Ioo 0 1)) :
    (∫ x in Ioi 1, x ^ a * φ x) * (∫ x in Ioi 1, x ^ b * φ x)
      + (∫ x in Ioo 0 1, x ^ (1 + a) * φ x) * (∫ x in Ioi 1, x ^ b * φ x)
      + (∫ x in Ioi 1, x ^ a * φ x) * (∫ x in Ioo 0 1, x ^ (1 + b) * φ x) ≤ ∫ x in Ioi 1, φ x := by
  set w : ℝ → ℝ := (Ioi 1).indicator fun x => (x ^ 2)⁻¹ with hw
  set D : ℝ → ℝ → ℝ := fun p q => (max 1 p)⁻¹ - (max 1 (p + q))⁻¹ with hD'
  have hD : ∀ p q, 0 < p → 0 < q → IntegrableOn w (Ioo p (p + q)) ∧ ∫ x in Ioo p (p + q), w x = D p q := by
    intro p q p0 q0
    have mw : Measurable w := (by fun_prop : Measurable fun x : ℝ => (x ^ 2)⁻¹).indicator measurableSet_Ioi
    refine ⟨IntegrableOn.of_bound measure_Ioo_lt_top mw.aestronglyMeasurable 1 (ae_of_all _ fun x => ?_), ?_⟩
    · rw [hw, norm_indicator_eq_indicator_norm]
      refine indicator_le' (fun x (hx : 1 < x) => ?_) (fun _ _ => zero_le_one) x
      rw [Real.norm_of_nonneg (by positivity)]; exact inv_le_one_of_one_le₀ (one_le_pow₀ hx.le)
    rw [hw, setIntegral_indicator measurableSet_Ioi, Ioo_inter_Ioi, hD']
    beta_reduce
    rcases le_total (p + q) (max p 1) with h | h
    · rw [Ioo_eq_empty_of_le h, setIntegral_empty]
      have : p + q ≤ 1 := by rcases le_max_iff.1 h with h | h <;> linarith
      rw [max_eq_left this, max_eq_left (by linarith), sub_self]
    · have m0 : 0 < max p 1 := lt_max_of_lt_left p0
      have n : ∀ x ∈ uIcc (max p 1) (p + q), x ≠ 0 := fun x hx => by
        rw [uIcc_of_le h] at hx; exact (m0.trans_le hx.1).ne'
      rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le h,
        intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun x => -x⁻¹) (fun x hx =>
          (hasDerivAt_inv (n x hx)).neg.congr_deriv (neg_neg _)) (ContinuousOn.intervalIntegrable
          (ContinuousOn.inv₀ (by fun_prop) fun x hx => pow_ne_zero 2 (n x hx))),
        max_eq_right ((le_max_right p 1).trans h), max_comm p]
      ring
  have hS : ∀ p q : ℝ, p * D p q + q * D q p = min 1 p + min 1 q - min 1 (p + q) := fun p q => by
    rw [← max_mul, ← max_mul, ← max_mul]; simp only [hD', add_comm q p]; ring
  have G : ∀ {j : ℝ}, IntegrableOn (fun x => x ^ (1 + j) * φ x) (Ioo 0 1) → IntegrableOn (fun x => x ^ j * φ x) (Ioi 1) →
      IntegrableOn (fun x => min 1 x * x ^ j * φ x) (Ioi 0) := fun {j} u t => by
    rw [← Ioc_union_Ioi_eq_Ioi zero_le_one]
    refine (((integrableOn_Ioc_iff_integrableOn_Ioo (by simp)).2 u).congr_fun (fun x hx => ?_) measurableSet_Ioc).union
      (t.congr_fun (fun x (hx : 1 < x) => ?_) measurableSet_Ioi)
    · simp only [min_eq_right hx.2, rpow_add hx.1, rpow_one]
    · simp only [min_eq_left hx.le, one_mul]
  have half : ∀ {j : ℝ}, IntegrableOn (fun x => min 1 x * x ^ j * φ x) (Ioi 0) →
      IntegrableOn (fun x => min 1 x * x ^ j * (φ x / 2)) (Ioi 0) := fun h =>
    (h.div_const 2).congr (ae_of_all _ fun _ => mul_div_assoc _ _ _)
  have mw : Measurable w := (by fun_prop : Measurable fun x : ℝ => (x ^ 2)⁻¹).indicator measurableSet_Ioi
  obtain ⟨i, T⟩ := flux_test mw (g := fun x => min 1 x) (D := D) (by fun_prop) (by simp only [hD']; fun_prop)
    (fun x _ => indicator_nonneg (fun _ _ => inv_nonneg.2 (sq_nonneg _)) _) (fun x hx => le_min zero_le_one hx.le) hD
    (fun p q p0 q0 => by
      rw [hS]
      rcases le_total 1 p with h | h <;> rcases le_total 1 q with h' | h' <;> rcases le_total 1 (p + q) with k | k <;>
        simp only [min_eq_left, min_eq_right, h, h', k] <;>
        nlinarith only [h, h', k, p0, q0, mul_nonneg p0.le q0.le, mul_nonneg (sub_nonneg.2 h) (sub_nonneg.2 h')])
    (mφ.div_const 2) (fun x => div_nonneg (nn x) zero_le_two) mφ l (half (G ja ia)) (half (G jb ib)) (G ja ia) (G jb ib)
  have L : ∫ x in Ioi 0, w x * (x ^ 2 * φ x) = ∫ x in Ioi 1, φ x := by
    have e : ∀ x ∈ Ioi (0:ℝ), w x * (x ^ 2 * φ x) = (Ioi 1).indicator φ x := fun x (x0 : 0 < x) => by
      by_cases h : x ∈ Ioi (1:ℝ)
      · rw [hw, indicator_of_mem h, indicator_of_mem h, inv_mul_cancel_left₀ (pow_ne_zero 2 x0.ne')]
      · rw [hw, indicator_of_notMem h, indicator_of_notMem h, zero_mul]
    rw [setIntegral_congr_fun measurableSet_Ioi e, setIntegral_indicator measurableSet_Ioi,
      inter_eq_right.2 (Ioi_subset_Ioi zero_le_one)]
  rw [← L, T]
  set I : ℝ → ℝ → ℝ := fun e => (Ioi 1).indicator fun y => y ^ e * φ y with hI
  set J : ℝ → ℝ → ℝ := fun e => (Ioo 0 1).indicator fun y => y ^ e * φ y with hJ
  have iI : ∀ {e}, IntegrableOn (fun x => x ^ e * φ x) (Ioi 1) → IntegrableOn (I e) (Ioi 0) ∧
      ∫ x in Ioi 0, I e x = ∫ x in Ioi 1, x ^ e * φ x := fun h => ⟨(h.integrable_indicator measurableSet_Ioi).integrableOn, by
    rw [hI, setIntegral_indicator measurableSet_Ioi, inter_eq_right.2 (Ioi_subset_Ioi zero_le_one)]⟩
  have iJ : ∀ {e}, IntegrableOn (fun x => x ^ e * φ x) (Ioo 0 1) → IntegrableOn (J e) (Ioi 0) ∧
      ∫ x in Ioi 0, J e x = ∫ x in Ioo 0 1, x ^ e * φ x := fun h => ⟨(h.integrable_indicator measurableSet_Ioo).integrableOn, by
    rw [hJ, setIntegral_indicator measurableSet_Ioo, inter_eq_right.2 Ioo_subset_Ioi_self]⟩
  have pt : ∀ z ∈ Ioi (0:ℝ) ×ˢ Ioi (0:ℝ), I a z.1 * I b z.2 + J (1 + a) z.1 * I b z.2 + I a z.1 * J (1 + b) z.2
      ≤ (z.1 * D z.1 z.2 + z.2 * D z.2 z.1) * (z.1 ^ a * z.2 ^ b * (φ z.1 * (φ z.2 / 2) + φ z.1 / 2 * φ z.2)) := by
    rintro ⟨x, y⟩ ⟨(x0 : 0 < x), (y0 : 0 < y)⟩
    have k : 0 ≤ x ^ a * φ x * (y ^ b * φ y) := mul_nonneg (mul_nonneg (rpow_nonneg x0.le _) (nn _))
      (mul_nonneg (rpow_nonneg y0.le _) (nn _))
    have c : (if 1 < x then 1 else 0) * (if 1 < y then 1 else 0) + (if x < 1 then x else 0) * (if 1 < y then 1 else 0)
        + (if 1 < x then 1 else 0) * (if y < 1 then y else 0) ≤ min 1 x + min 1 y - min 1 (x + y) := by
      have m1 := min_le_left (1:ℝ) (x + y)
      have m2 := min_le_right (1:ℝ) (x + y)
      rcases le_total 1 x with h | h <;> rcases le_total 1 y with h' | h' <;> simp only [min_eq_left, min_eq_right, h, h'] <;>
        split_ifs <;> linarith
    rw [hS]
    refine le_trans (le_of_eq ?_) ((mul_le_mul_of_nonneg_right c k).trans_eq (by ring))
    simp only [hI, hJ, indicator_apply, mem_Ioi, mem_Ioo, x0, y0, true_and, rpow_add x0, rpow_add y0, rpow_one]
    split_ifs <;> ring
  have pr : ∀ {u v : ℝ → ℝ}, IntegrableOn u (Ioi 0) → IntegrableOn v (Ioi 0) → IntegrableOn (fun z : ℝ × ℝ => u z.1 * v z.2)
      (Ioi 0 ×ˢ Ioi 0) ∧ ∫ z in Ioi (0:ℝ) ×ˢ Ioi (0:ℝ), u z.1 * v z.2 = (∫ x in Ioi 0, u x) * ∫ x in Ioi 0, v x := fun {u v} hu hv => by
    rw [IntegrableOn, Measure.volume_eq_prod, ← Measure.prod_restrict]; exact ⟨hu.mul_prod hv, integral_prod_mul u v⟩
  have p1 := pr (iI ia).1 (iI ib).1
  have p2 := pr (iJ ja).1 (iI ib).1
  have p3 := pr (iI ia).1 (iJ jb).1
  have M := setIntegral_mono_on ((p1.1.add p2.1).add p3.1) i (measurableSet_Ioi.prod measurableSet_Ioi) pt
  rwa [integral_add' (p1.1.add p2.1) p3.1, integral_add' p1.1 p2.1, p1.2, p2.2, p3.2, (iI ia).2, (iI ib).2, (iJ ja).2,
    (iJ jb).2] at M

/-! ### scalar lemmas -/
/-- `(1+X)^r - 1 ≥ rX/(1+κX)` -/
lemma pw_bern {r κ X : ℝ} (r0 : 0 ≤ r) (k0 : 0 ≤ κ) (k1 : κ ≤ 1) (rk : 1 - 2 * κ ≤ r) (X0 : 0 ≤ X) :
    r * X / (1 + κ * X) ≤ (1 + X) ^ r - 1 := by
  set h : ℝ → ℝ := fun X => (1 + X) ^ r - 1 - r * X / (1 + κ * X) with hh
  have d : ∀ x, 0 ≤ x → HasDerivAt h (r * (1 + x) ^ (r - 1) - r * ((1 + κ * x) ^ 2)⁻¹) x := fun x x0 => by
    have p : (1:ℝ) + x ≠ 0 := by positivity
    have p' : (1:ℝ) + κ * x ≠ 0 := by positivity
    refine (((((hasDerivAt_id' x).const_add 1).rpow_const (p := r) (Or.inl p)).sub_const 1).sub
      (((hasDerivAt_id' x).const_mul r).div (((hasDerivAt_id' x).const_mul κ).const_add 1) p')).congr_deriv ?_
    field_simp; ring
  have mono : MonotoneOn h (Ici 0) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici 0) (fun x hx => (d x hx).continuousAt.continuousWithinAt)
      (fun x hx => (d x (interior_subset (s := Ici (0:ℝ)) hx)).hasDerivWithinAt) (fun x hx => ?_)
    have x0 : (0:ℝ) ≤ x := interior_subset (s := Ici (0:ℝ)) hx
    have p : (1:ℝ) ≤ 1 + x := by linarith only [x0]
    have p' : (0:ℝ) ≤ 1 + x := by linarith only [x0]
    rw [← mul_sub]
    refine mul_nonneg r0 (sub_nonneg.2 (le_trans ?_ (rpow_le_rpow_of_exponent_le p (show -(2 * κ) ≤ r - 1 by linarith only [rk]))))
    rw [rpow_neg p', mul_comm 2 κ, rpow_mul p', rpow_two]
    exact inv_anti₀ (pow_pos (rpow_pos_of_pos (by linarith only [x0]) _) 2)
      (pow_le_pow_left₀ (rpow_nonneg p' _) (rpow_one_add_le_one_add_mul_self (by linarith only [x0]) k0 k1) 2)
  have := mono self_mem_Ici X0 X0
  simp only [hh, add_zero, one_rpow, mul_zero, zero_div, sub_self] at this
  linarith only [this]

/-- the moments above one against the flattest admissible density, pointwise -/
lemma steep_pt {a b s Z x : ℝ} (b0 : 0 < b) (ba : b ≤ a) (hl : a + b < 1) (s0 : 1 - 3 * (a + b) / 4 < s) (Z0 : 0 < Z) (x1 : 1 < x) :
    (a + b) / (1 + (8 * s - 2) / (9 * s) * (s * Z)) * min ((x ^ s - 1) / s) Z ≤ x ^ a + x ^ b - 2 := by
  have s4 : 1/4 < s := by linarith only [s0, hl]
  have s00 : 0 < s := by linarith only [s4]
  have x0 : 0 < x := by linarith only [x1]
  set κ := (8 * s - 2) / (9 * s) with hκ
  have κ0 : 0 ≤ κ := div_nonneg (by linarith only [s4]) (by linarith only [s4])
  have κ1 : κ ≤ 1 := by rw [hκ, div_le_one (by linarith only [s4])]; linarith only [s4]
  set r := (a + b) / (2 * s) with hr
  have r0 : 0 ≤ r := div_nonneg (by linarith only [b0, ba]) (by linarith only [s4])
  have rk : 1 - 2 * κ ≤ r := by
    have e : 1 - 2 * κ = (4 - 7 * s) / (9 * s) := by rw [hκ]; field_simp; ring
    rw [e, hr, div_le_div_iff₀ (by linarith only [s4]) (by linarith only [s4])]
    nlinarith only [mul_pos s00 (show 0 < 9 * (a + b) - 2 * (4 - 7 * s) by linarith only [s0, hl])]
  set m := min ((x ^ s - 1) / s) Z with hm
  have m0 : 0 ≤ m := le_min (div_nonneg (by linarith only [one_le_rpow x1.le s00.le]) s00.le) Z0.le
  have mx : s * m ≤ x ^ s - 1 := by
    have := mul_le_mul_of_nonneg_left (min_le_left ((x ^ s - 1) / s) Z) s00.le
    rwa [mul_div_cancel₀ _ s00.ne'] at this
  have B := pw_bern r0 κ0 κ1 rk (mul_nonneg s00.le m0)
  have P : (1 + s * m) ^ r ≤ x ^ ((a + b) / 2) := by
    refine (rpow_le_rpow (by positivity) (show 1 + s * m ≤ x ^ s by linarith only [mx]) r0).trans_eq ?_
    rw [← rpow_mul x0.le, hr]; congr 1; field_simp
  have amgm : 2 * x ^ ((a + b) / 2) ≤ x ^ a + x ^ b := by
    have h1 : x ^ ((a + b) / 2) = x ^ (a / 2) * x ^ (b / 2) := by rw [← rpow_add x0]; ring_nf
    have h2 : ∀ c : ℝ, x ^ c = x ^ (c / 2) * x ^ (c / 2) := fun c => by rw [← rpow_add x0]; ring_nf
    rw [h1, h2 a, h2 b]; nlinarith only [sq_nonneg (x ^ (a / 2) - x ^ (b / 2))]
  have C : r * (s * m) / (1 + κ * (s * Z)) ≤ r * (s * m) / (1 + κ * (s * m)) :=
    div_le_div_of_nonneg_left (by positivity) (by positivity) (add_le_add_right (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (min_le_right _ _) s00.le) κ0) 1)
  have e : (a + b) / (1 + κ * (s * Z)) * m = 2 * (r * (s * m) / (1 + κ * (s * Z))) := by rw [hr]; field_simp
  rw [e]; linarith only [B, P, amgm, C]

/-- the truncated power below height `Z` -/
lemma steep_tub {s Z : ℝ} (s0 : 0 < s) (Z0 : 0 < Z) :
    IntegrableOn (fun x => max (Z - (x ^ s - 1) / s) 0 * x ^ (s - 1)) (Ioi 1) ∧
    ∫ x in Ioi 1, max (Z - (x ^ s - 1) / s) 0 * x ^ (s - 1) = Z ^ 2 / 2 := by
  set L := (1 + s * Z) ^ (1 / s) with hL
  have b1 : 1 < 1 + s * Z := by linarith only [mul_pos s0 Z0]
  have L1 : 1 ≤ L := one_le_rpow b1.le (by positivity)
  have Ls : L ^ s = 1 + s * Z := by rw [hL, ← rpow_mul (by linarith only [b1]), one_div_mul_cancel s0.ne', rpow_one]
  have n : ∀ x ∈ uIcc 1 L, x ≠ 0 := fun x hx => by rw [uIcc_of_le L1] at hx; linarith only [hx.1]
  have c : ContinuousOn (fun x => max (Z - (x ^ s - 1) / s) 0 * x ^ (s - 1)) (uIcc 1 L) :=
    ContinuousOn.mul (ContinuousOn.sup (continuousOn_const.sub (((continuousOn_id.rpow_const fun x hx => Or.inl (n x hx)).sub
      continuousOn_const).div_const s)) continuousOn_const) (continuousOn_id.rpow_const fun x hx => Or.inl (n x hx))
  have out : ∀ x ∈ Ioi 1 \ Ioc 1 L, max (Z - (x ^ s - 1) / s) 0 * x ^ (s - 1) = 0 := fun x hx => by
    have h : L ≤ x := (not_le.1 fun h => hx.2 ⟨hx.1, h⟩).le
    have := rpow_le_rpow (by linarith only [L1]) h s0.le
    rw [Ls] at this
    rw [max_eq_right, zero_mul]
    rw [sub_nonpos, le_div_iff₀ s0]; linarith only [this]
  have i := (intervalIntegrable_iff_integrableOn_Ioc_of_le L1).1 (c.intervalIntegrable (μ := volume))
  refine ⟨i.of_forall_sdiff_eq_zero measurableSet_Ioi out, ?_⟩
  rw [setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioi Ioc_subset_Ioi_self out,
    ← intervalIntegral.integral_of_le L1, intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun x => Z * ((x ^ s - 1) / s) - ((x ^ s - 1) / s) ^ 2 / 2) (fun x hx => ?_) c.intervalIntegrable]
  · simp only [Ls, one_rpow]
    field_simp; ring
  · have x0 := n x hx
    rw [uIcc_of_le L1] at hx
    have := rpow_le_rpow (by linarith only [hx.1]) hx.2 s0.le
    rw [Ls] at this
    rw [max_eq_left (by rw [sub_nonneg, div_le_iff₀ s0]; linarith only [this])]
    have d := ((hasDerivAt_rpow_const (p := s) (Or.inl x0)).sub_const 1).div_const s
    refine ((d.const_mul Z).sub ((d.pow 2).div_const 2)).congr_deriv ?_
    rw [mul_div_cancel_left₀ _ s0.ne']; ring

/-- `T_a + T_b - 2 T_0` from below -/
lemma steep {a b s Z D0 : ℝ} {φ : ℝ → ℝ} (b0 : 0 < b) (ba : b ≤ a) (hl : a + b < 1) (s0 : 1 - 3 * (a + b) / 4 < s)
    (Z0 : 0 < Z) (φ0 : ∀ x, 0 ≤ φ x) (high : ∀ x, 1 < x → φ x ≤ D0 * x ^ (s - 1)) (i0 : IntegrableOn φ (Ioi 1))
    (ia : IntegrableOn (fun x => x ^ a * φ x) (Ioi 1)) (ib : IntegrableOn (fun x => x ^ b * φ x) (Ioi 1))
    (mφ : Measurable φ) (T0 : ∫ x in Ioi 1, φ x = D0 * Z) :
    (a + b) / (1 + (8 * s - 2) / (9 * s) * (s * Z)) * (D0 * Z ^ 2 / 2)
      ≤ (∫ x in Ioi 1, x ^ a * φ x) + (∫ x in Ioi 1, x ^ b * φ x) - 2 * (D0 * Z) := by
  have s00 : 0 < s := by linarith only [s0, hl]
  obtain ⟨j, e⟩ := steep_tub s00 Z0
  set c := (a + b) / (1 + (8 * s - 2) / (9 * s) * (s * Z)) with hc
  have c0 : 0 ≤ c := div_nonneg (by linarith only [b0, ba]) (add_nonneg zero_le_one (mul_nonneg
    (div_nonneg (by linarith only [s0, hl]) (by linarith only [s00])) (mul_nonneg s00.le Z0.le)))
  have k : IntegrableOn (fun x => max (Z - (x ^ s - 1) / s) 0 * φ x) (Ioi 1) := by
    refine (i0.const_mul Z).mono' (Measurable.aestronglyMeasurable (by fun_prop))
      (ae_restrict_of_forall_mem measurableSet_Ioi fun x (x1 : 1 < x) => ?_)
    rw [Real.norm_of_nonneg (mul_nonneg (le_max_right _ _) (φ0 x))]
    exact mul_le_mul_of_nonneg_right (max_le (sub_le_self _ (div_nonneg
      (by linarith only [one_le_rpow x1.le s00.le]) s00.le)) Z0.le) (φ0 x)
  have A : ∫ x in Ioi 1, max (Z - (x ^ s - 1) / s) 0 * φ x ≤ D0 * (Z ^ 2 / 2) := by
    rw [← e, ← integral_const_mul]
    refine setIntegral_mono_on k (j.const_mul _) measurableSet_Ioi fun x x1 => ?_
    exact (mul_le_mul_of_nonneg_left (high x x1) (le_max_right _ _)).trans_eq (by ring)
  have iab : IntegrableOn (fun x => x ^ a * φ x + x ^ b * φ x) (Ioi 1) := ia.add ib
  have B : ∫ x in Ioi 1, c * (Z * φ x - max (Z - (x ^ s - 1) / s) 0 * φ x)
      ≤ ∫ x in Ioi 1, (x ^ a * φ x + x ^ b * φ x - 2 * φ x) := by
    refine setIntegral_mono_on (((i0.const_mul Z).sub k).const_mul c) (iab.sub (i0.const_mul 2)) measurableSet_Ioi
      fun x x1 => ?_
    have m : min ((x ^ s - 1) / s) Z = Z - max (Z - (x ^ s - 1) / s) 0 := by
      rcases le_total ((x ^ s - 1) / s) Z with h | h
      · rw [min_eq_left h, max_eq_left (sub_nonneg.2 h), sub_sub_cancel]
      · rw [min_eq_right h, max_eq_right (sub_nonpos.2 h), sub_zero]
    have := mul_le_mul_of_nonneg_right (steep_pt b0 ba hl s0 Z0 x1) (φ0 x)
    rw [m] at this
    linear_combination this
  rw [integral_const_mul, integral_sub (i0.const_mul Z) k, integral_const_mul, integral_sub iab (i0.const_mul 2),
    integral_add ia ib, integral_const_mul, T0] at B
  refine le_trans (mul_le_mul_of_nonneg_left ?_ c0) B
  linarith only [A]

/-! ### the moments below one -/
lemma one_sub_pow {p m x : ℝ} (hx : x ∈ Ioo (0:ℝ) 1) (p0 : 0 < p) (pm : p ≤ m) (m1 : 1 ≤ m) :
    0 ≤ 1 - (1 - x) ^ p ∧ 1 - (1 - x) ^ p ≤ m * x := by
  have r : 0 < 1 - x := by linarith only [hx.2]
  refine ⟨sub_nonneg.2 (rpow_le_one r.le (by linarith only [hx.1]) p0.le), ?_⟩
  have M := mul_le_mul_of_nonneg_right pm hx.1.le
  have M1 := mul_le_mul_of_nonneg_right m1 hx.1.le
  rcases le_total 1 p with c | c
  · have := one_add_mul_self_le_rpow_one_add (show -1 ≤ -x by linarith only [hx.2]) c
    rw [← sub_eq_add_neg] at this
    linarith only [this, M]
  · have := rpow_le_rpow_of_exponent_ge r (by linarith only [hx.1]) c
    rw [rpow_one] at this
    linarith only [this, M1]

/-- comparison of a moment with its value for the power `D0 x^(s-1)` -/
lemma low_cmp {φ : ℝ → ℝ} {D0 s j p : ℝ} (mφ : Measurable φ) (φ0 : ∀ x, 0 ≤ φ x) (s0 : 0 < s) (p0 : 0 < p) (ps : p ≤ 1 + s)
    (sj : 0 < s + j) (low : ∀ x ∈ Ioo (0:ℝ) 1, D0 * x ^ (s - 1) ≤ φ x) (i : IntegrableOn (fun x => x ^ (1 + j) * φ x) (Ioo 0 1)) :
    IntegrableOn (fun x => x ^ j * φ x * (1 - (1 - x) ^ p)) (Ioo 0 1) ∧
    D0 * (1 / (1 + (s + j))) ≤ ∫ x in Ioo 0 1, x ^ (1 + j) * φ x ∧
    ∫ x in Ioo 0 1, x ^ j * φ x * (1 - (1 - x) ^ p) ≤ (1 + s) * (∫ x in Ioo 0 1, x ^ (1 + j) * φ x)
      + D0 * ((∫ x in Ioo 0 1, x ^ (s + j - 1) * (1 - (1 - x) ^ p)) - (1 + s) * (1 / (1 + (s + j)))) := by
  have B := fun x hx => one_sub_pow (x := x) hx p0 ps (by linarith only [s0])
  have e : ∀ x ∈ Ioo (0:ℝ) 1, x ^ (1 + j) = x * x ^ j ∧ x ^ (s + j - 1) = x ^ j * x ^ (s - 1) ∧
      x ^ (s + j) = x * (x ^ j * x ^ (s - 1)) := fun x hx => by
    have a : x ^ (s + j - 1) = x ^ j * x ^ (s - 1) := by rw [← rpow_add hx.1]; ring_nf
    exact ⟨by rw [rpow_add hx.1, rpow_one], a, by rw [← a, mul_comm, ← rpow_add_one hx.1.ne', sub_add_cancel]⟩
  have k : IntegrableOn (fun x => x ^ j * φ x * (1 - (1 - x) ^ p)) (Ioo 0 1) := by
    refine (i.const_mul (1 + s)).mono' (Measurable.aestronglyMeasurable (by fun_prop))
      (ae_restrict_of_forall_mem measurableSet_Ioo fun x hx => ?_)
    have v := mul_nonneg (rpow_nonneg hx.1.le j) (φ0 x)
    rw [Real.norm_of_nonneg (mul_nonneg v (B x hx).1), (e x hx).1]
    exact (mul_le_mul_of_nonneg_left (B x hx).2 v).trans_eq (by ring)
  have pi : ∀ {r : ℝ}, 0 < r → IntegrableOn (fun x : ℝ => x ^ (r - 1)) (Ioo 0 1) := fun r0 =>
    (intervalIntegral.integrableOn_Ioo_rpow_iff one_pos).2 (by linarith only [r0])
  have g1 : IntegrableOn (fun x : ℝ => x ^ (s + j)) (Ioo 0 1) := by
    simpa only [add_sub_cancel_right] using pi (show 0 < s + j + 1 by linarith only [sj])
  have g2 : IntegrableOn (fun x : ℝ => x ^ (s + j - 1) * (1 - (1 - x) ^ p)) (Ioo 0 1) :=
    (pi sj).mul_bdd (c := 1) (Measurable.aestronglyMeasurable (by fun_prop)) (ae_restrict_of_forall_mem measurableSet_Ioo
      fun x hx => by
        rw [Real.norm_of_nonneg (B x hx).1]
        linarith only [rpow_nonneg (show 0 ≤ 1 - x by linarith only [hx.2]) p])
  have v : ∫ x in Ioo 0 1, x ^ (s + j) = 1 / (1 + (s + j)) := by
    rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le zero_le_one,
      integral_rpow (Or.inl (by linarith only [sj])), one_rpow, zero_rpow (by linarith only [sj]), sub_zero, add_comm]
  refine ⟨k, ?_, ?_⟩
  · rw [← v, ← integral_const_mul]
    refine setIntegral_mono_on (g1.const_mul _) i measurableSet_Ioo fun x hx => ?_
    rw [(e x hx).1, (e x hx).2.2]
    exact (le_of_eq (by ring)).trans ((mul_le_mul_of_nonneg_left (low x hx)
      (mul_nonneg hx.1.le (rpow_nonneg hx.1.le j))))
  · have M := setIntegral_mono_on (k.sub (i.const_mul (1 + s))) ((g2.sub (g1.const_mul (1 + s))).const_mul D0) measurableSet_Ioo
      fun x hx => by
        have := mul_le_mul_of_nonneg_left (low x hx) (mul_nonneg (rpow_nonneg hx.1.le j) (sub_nonneg.2 (B x hx).2))
        simp only [Pi.sub_apply, (e x hx).1, (e x hx).2.1, (e x hx).2.2]
        linear_combination this
    simp only [Pi.sub_apply] at M
    rw [integral_sub k (i.const_mul _), integral_const_mul, integral_const_mul, integral_sub g2 (g1.const_mul _),
      integral_const_mul, v] at M
    linarith only [M]

/-- the two Beta-type integrals together: after a reflection the integrand is `1 - (1 - x^(q-1)) (1 - (1-x)^(p-1))` -/
lemma beta_pair {p q : ℝ} (p0 : 0 < p) (q0 : 0 < q) {G : ℝ → ℝ} (iG : IntervalIntegrable G volume 0 1)
    (h : ∀ x ∈ Ioo (0:ℝ) 1, 1 - (1 - x ^ (q - 1)) * (1 - (1 - x) ^ (p - 1)) ≤ G x) :
    (∫ x in Ioo 0 1, x ^ (q - 1) * (1 - (1 - x) ^ p)) + (∫ x in Ioo 0 1, x ^ (p - 1) * (1 - (1 - x) ^ q))
      ≤ ∫ x in (0:ℝ)..1, G x := by
  have i : ∀ {r t : ℝ}, 0 < r → 0 < t → IntervalIntegrable (fun x : ℝ => x ^ (r - 1) * (1 - (1 - x) ^ t)) volume 0 1 :=
    fun r0 t0 => (intervalIntegral.intervalIntegrable_rpow' (by linarith only [r0])).mul_continuousOn
      (continuousOn_const.sub ((continuousOn_const.sub continuousOn_id).rpow_const fun _ _ => Or.inr t0.le))
  have R := (i p0 q0).comp_sub_left 1
  rw [sub_zero, sub_self] at R
  have r := intervalIntegral.integral_comp_sub_left (fun x : ℝ => x ^ (p - 1) * (1 - (1 - x) ^ q)) (a := 0) (b := 1) 1
  rw [sub_self, sub_zero] at r
  rw [← integral_Ioc_eq_integral_Ioo, ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le zero_le_one,
    ← intervalIntegral.integral_of_le zero_le_one, ← r, ← intervalIntegral.integral_add (i q0 p0) R.symm]
  refine intervalIntegral.integral_mono_on_of_le_Ioo zero_le_one ((i q0 p0).add R.symm) iG fun x hx =>
    (le_of_eq ?_).trans (h x hx)
  have x1 : 0 < 1 - x := by linarith only [hx.2]
  have e1 : x ^ q = x ^ (q - 1) * x := by rw [← rpow_add_one hx.1.ne', sub_add_cancel]
  have e2 : (1 - x) ^ p = (1 - x) ^ (p - 1) * (1 - x) := by rw [← rpow_add_one x1.ne', sub_add_cancel]
  rw [sub_sub_cancel, e1, e2]; ring

lemma beta_low {p q s : ℝ} (q0 : 0 < q) (qp : q ≤ p) (pq : p ≤ 1 + q) (hs : p + q - 1 < 2 * s) (h : -(1/2) ≤ p + q - 2) :
    (∫ x in Ioo 0 1, x ^ (q - 1) * (1 - (1 - x) ^ p)) + (∫ x in Ioo 0 1, x ^ (p - 1) * (1 - (1 - x) ^ q)) + 1/3
      < (1 + s) * (1 / (1 + p) + 1 / (1 + q)) := by
  have p0 : 0 < p := q0.trans_le qp
  have E : (1 + s) * (1 / (1 + p) + 1 / (1 + q)) = (1 + s) * (2 + p + q) / ((1 + p) * (1 + q)) := by field_simp; ring
  have S := mul_lt_mul_of_pos_right (show (1 + p + q) / 2 < 1 + s by linarith only [hs]) (show 0 < 2 + p + q by
    linarith only [p0, q0])
  have one : ∀ {x r : ℝ}, 0 < x → x ≤ 1 → (0 ≤ r → 0 ≤ 1 - x ^ r) ∧ (r ≤ 0 → 1 - x ^ r ≤ 0) := fun x0 x1 =>
    ⟨fun r => sub_nonneg.2 (rpow_le_one x0.le x1 r), fun r => sub_nonpos.2 (one_le_rpow_of_pos_of_le_one_of_nonpos x0 x1 r)⟩
  by_cases c : 1 ≤ q ∨ p ≤ 1
  · have B := beta_pair p0 q0 (G := fun _ => 1) intervalIntegrable_const fun x hx => by
      obtain ⟨u, v⟩ := one (r := q - 1) hx.1 hx.2.le
      obtain ⟨u', v'⟩ := one (r := p - 1) (show 0 < 1 - x by linarith only [hx.2]) (by linarith only [hx.1])
      refine sub_le_self _ ?_
      rcases c with c | c
      · exact mul_nonneg (u (by linarith only [c])) (u' (by linarith only [c, qp]))
      · exact mul_nonneg_of_nonpos_of_nonpos (v (by linarith only [c, qp])) (v' (by linarith only [c]))
    rw [intervalIntegral.integral_const, sub_zero, one_smul] at B
    have : 4/3 < (1 + s) * (1 / (1 + p) + 1 / (1 + q)) := by
      rw [E, lt_div_iff₀ (by positivity)]
      nlinarith only [S, sq_nonneg (p - q), mul_nonneg (show 0 ≤ p + q - 2 + 1/2 by linarith only [h]) p0.le,
        mul_nonneg (show 0 ≤ p + q - 2 + 1/2 by linarith only [h]) q0.le, h]
    linarith only [B, this]
  push Not at c
  obtain ⟨q1, p1⟩ := c
  have jj : ∀ {r : ℝ}, -1 < r → IntervalIntegrable (fun x : ℝ => x ^ r) volume 0 1 ∧ ∫ x in (0:ℝ)..1, x ^ r = 1 / (r + 1) :=
    fun hr => ⟨intervalIntegral.intervalIntegrable_rpow' hr, by
      rw [integral_rpow (Or.inl hr), one_rpow, zero_rpow (by linarith only [hr]), sub_zero]⟩
  obtain ⟨j1, v1⟩ := jj (show -1 < q by linarith only [q0])
  obtain ⟨j2, v2⟩ := jj (show -1 < q + 1 by linarith only [q0])
  obtain ⟨j3, v3⟩ := jj (show (-1:ℝ) < 1 by norm_num)
  obtain ⟨j4, v4⟩ := jj (show (-1:ℝ) < 2 by norm_num)
  have g1 := (j1.sub j3).const_mul (p - 1)
  have g2 := (j2.sub j4).const_mul (2 - p)
  have B := beta_pair p0 q0 (G := fun x => 1 + ((p - 1) * (x ^ q - x ^ (1:ℝ)) + (2 - p) * (x ^ (q + 1) - x ^ (2:ℝ))))
    (intervalIntegrable_const.add (g1.add g2)) fun x hx => by
      have x1 : 0 < 1 - x := by linarith only [hx.2]
      have e1 : x ^ q = x ^ (q - 1) * x := by rw [← rpow_add_one hx.1.ne', sub_add_cancel]
      have e2 : x ^ (q + 1) = x ^ (q - 1) * x * x := by rw [rpow_add_one hx.1.ne', e1]
      have X : 0 ≤ x ^ (q - 1) - 1 := by linarith only [(one (r := q - 1) hx.1 hx.2.le).2 (by linarith only [q1])]
      have Y : 1 + (2 - p) * x ≤ (1 - x) ^ (p - 2) := by
        have := mul_le_mul_of_nonneg_left (log_le_sub_one_of_pos x1) (show 0 ≤ 2 - p by linarith only [pq, q1])
        rw [rpow_def_of_pos x1]
        linarith only [this, add_one_le_exp (log (1 - x) * (p - 2))]
      have W := mul_le_mul_of_nonneg_left Y x1.le
      rw [show (1 - x) * (1 - x) ^ (p - 2) = (1 - x) ^ (p - 1) by
        rw [mul_comm, ← rpow_add_one x1.ne']; ring_nf] at W
      rw [e1, e2, rpow_one, rpow_two]
      linear_combination mul_le_mul_of_nonneg_left W X
  rw [intervalIntegral.integral_add intervalIntegrable_const (g1.add g2), intervalIntegral.integral_add g1 g2,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, intervalIntegral.integral_sub j1 j3,
    intervalIntegral.integral_sub j2 j4, v1, v2, v3, v4, intervalIntegral.integral_const, sub_zero, one_smul] at B
  have e1 : 1 / (q + 1) - 1 / (1 + 1) = (1 - q) / (2 * (q + 1)) := by field_simp; ring
  have e2 : 1 / (q + 1 + 1) - 1 / (2 + 1) = (1 - q) / (3 * (q + 2)) := by field_simp; ring
  have b1 : (1 - q) / (2 * (q + 1)) ≤ (1 - q) / 2 :=
    div_le_div_of_nonneg_left (by linarith only [q1]) two_pos (by linarith only [q0])
  have b2 : (1 - q) / (3 * (q + 2)) ≤ (1 - q) / 6 :=
    div_le_div_of_nonneg_left (by linarith only [q1]) (by norm_num) (by linarith only [q0])
  rw [e1, e2] at B
  have m1 := mul_le_mul_of_nonneg_left b1 (show 0 ≤ p - 1 by linarith only [p1])
  have m2 := mul_le_mul_of_nonneg_left b2 (show 0 ≤ 2 - p by linarith only [pq, q1])
  have R : (8 + (1 - q) + 2 * (p - 1) * (1 - q)) / 6 < (1 + s) * (1 / (1 + p) + 1 / (1 + q)) := by
    rw [E, div_lt_div_iff₀ (by norm_num) (by positivity)]
    have P : (8 + (1 - q) + 2 * (p - 1) * (1 - q)) * ((1 + p) * (1 + q)) < 3 * (1 + p + q) * (2 + p + q) := by
      obtain ⟨c, rfl⟩ : ∃ c, p = 1 + c := ⟨p - 1, by ring⟩
      obtain ⟨d, rfl⟩ : ∃ d, q = 1 - d := ⟨1 - q, by ring⟩
      have c0 : 0 < c := by linarith only [p1]
      have d0 : 0 < d := by linarith only [q1]
      have w : 0 ≤ c - d + 1/2 := by linarith only [h]
      have z : 0 ≤ 1 - d - c := by linarith only [pq]
      nlinarith only [mul_pos c0 d0, mul_nonneg w d0.le, mul_nonneg w c0.le, sq_nonneg (c - d + 1/2), sq_nonneg (d - 7/10),
        mul_nonneg (mul_nonneg w d0.le) z, mul_nonneg d0.le z, mul_nonneg c0.le z, sq_nonneg (c * d)]
    linarith only [S, P]
  linarith only [B, R, m1, m2]

/-! ### the contradiction at an extremal slope -/
/-- the differentiated flux at a function lying above the power `F 0 x^σ` below one -/
lemma flux_low {q : ℝ × ℝ} (h : 0 < q.2 ∧ q.2 ≤ q.1 ∧ q.1 + q.2 < 1) {C : NNReal} {F : ℝ → ℝ} (lF : LipschitzWith C F)
    (F0 : ∀ v, 0 ≤ F v) (bF : ∀ v, |F v| ≤ C) {σ : ℝ} (σ0 : q.1 < σ) (low : ∀ x ∈ Ioo (0:ℝ) 1, F 0 * x ^ σ ≤ F (log x))
    {V : ℝ → ℝ} (hV : ∀ u, 0 < u → V u = F 0 * F (log u) * (u ^ (-1 - q.1) * (1 - (max (1 - u) 0) ^ (σ - q.2))
      + u ^ (-1 - q.2) * (1 - (max (1 - u) 0) ^ (σ - q.1)))) (iV : IntegrableOn V (Ioi 0)) :
    RT q F ≤ ∫ u in Ioi 0, V u := by
  obtain ⟨b0, ba, hl⟩ := h
  have h : 0 < q.2 ∧ q.2 ≤ q.1 ∧ q.1 + q.2 < 1 := ⟨b0, ba, hl⟩
  have C0 : (0:ℝ) ≤ C := C.2
  have mF := lF.continuous.measurable
  set P : ℝ → ℝ := fun u => u * (Lk q u * (F (log (1 - u)) * F (log u))) with hP
  set g : ℝ → ℝ := (Ioo 0 (1/2)).indicator P with hg
  have ig : Integrable g := by
    refine IntegrableOn.integrable_indicator (f := P) ((((intervalIntegral.integrableOn_Ioo_rpow_iff (by norm_num)).2
      (show -1 < -q.1 by linarith only [hl, b0])).const_mul (8 * (C * C))).mono' (Measurable.aestronglyMeasurable (by
        simp only [hP, Lk]; fun_prop)) (ae_restrict_of_forall_mem measurableSet_Ioo fun u hu => ?_)) measurableSet_Ioo
    obtain ⟨k0, -, -, k8, -⟩ := Lk_facts h hu.1 hu.2
    have m := mul_le_mul (bF (log (1 - u))) (bF (log u)) (abs_nonneg _) C0
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul, abs_of_pos hu.1, abs_of_pos k0]
    have e : u ^ (-q.1) = u ^ (-1 - q.1) * u := by rw [← rpow_add_one hu.1.ne']; ring_nf
    have := mul_le_mul_of_nonneg_left (mul_le_mul k8 m (by positivity) (by have := rpow_nonneg hu.1.le (-1 - q.1); positivity)) hu.1.le
    rw [e]; linarith only [this]
  have z : ∫ u in Ioi 0, (g u - g (1 - u)) = 0 := by
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero, integral_sub ig (ig.comp_sub_left 1),
      integral_sub_left_eq_self g volume 1, sub_self]
    intro u hu
    have u0 : u ≤ 0 := not_lt.1 hu
    rw [hg, indicator_of_notMem fun h => absurd h.1 (not_lt.2 u0), indicator_of_notMem fun h => by
      linarith only [h.2, u0], sub_self]
  have iT := RTk_int h lF bF
  have iD : IntegrableOn (fun u => g u - g (1 - u)) (Ioi 0) := (ig.sub (ig.comp_sub_left 1)).integrableOn
  have iTD : IntegrableOn (fun u => RTk q F u + (g u - g (1 - u))) (Ioi 0) := iT.add iD
  have e : ∫ u in Ioi 0, (RTk q F u + (g u - g (1 - u))) = RT q F := (integral_add iT iD).trans (by rw [z, add_zero, RT])
  rw [← e]
  refine integral_mono_ae iTD iV ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi, ae_restrict_of_ae (Measure.ae_ne volume (1/2:ℝ))] with u hu ne
  have u0 : (0:ℝ) < u := hu
  show RTk q F u + (g u - g (1 - u)) ≤ V u
  rw [hV u u0]
  rcases le_or_gt 1 u with u1 | u1
  · rw [max_eq_right (by linarith only [u1]), zero_rpow (by linarith only [σ0, ba]), zero_rpow (by linarith only [σ0]), RTk, hg,
      indicator_of_notMem fun h => by linarith only [h.2, u1], indicator_of_notMem fun h => by linarith only [h.2, u1],
      indicator_of_notMem fun h => by linarith only [h.1, u1]]
    exact le_of_eq (by unfold Lka; ring)
  have r0 : 0 < 1 - u := by linarith only [u1]
  rw [max_eq_left r0.le]
  -- the weight `1 - u` on the incoming part
  have key : F 0 * F (log u) * (u ^ (-1 - q.1) * (1 - u) ^ (σ - q.2) + u ^ (-1 - q.2) * (1 - u) ^ (σ - q.1))
      ≤ (1 - u) * (Lk q u * (F (log (1 - u)) * F (log u))) := by
    have e : ∀ c, (1 - u) ^ (σ - c) = (1 - u) ^ (-1 - c) * (1 - u) * (1 - u) ^ σ := fun c => by
      rw [← rpow_add_one r0.ne', ← rpow_add r0]; ring_nf
    have k : 0 ≤ (1 - u) * Lk q u * F (log u) := by
      have := F0 (log u)
      unfold Lk; positivity
    rw [e, e]
    refine le_trans (le_of_eq ?_) ((mul_le_mul_of_nonneg_left (low (1 - u) ⟨r0, by linarith only [u0]⟩) k).trans_eq (by ring))
    unfold Lk; ring
  rcases lt_or_gt_of_ne ne with c | c
  · have m : u ∈ Ioo (0:ℝ) (1/2) := ⟨u0, c⟩
    rw [RTk, hg, indicator_of_mem m, indicator_of_mem m, indicator_of_notMem fun h => by linarith only [h.2, c]]
    simp only [hP, Lka]
    linarith only [key]
  · have n : u ∉ Ioo (0:ℝ) (1/2) := fun h => lt_asymm c h.2
    rw [RTk, hg, indicator_of_notMem n, indicator_of_notMem n, indicator_of_mem (show 1 - u ∈ Ioo (0:ℝ) (1/2) from
      ⟨r0, by linarith only [c]⟩)]
    have s : Lk q (1 - u) = Lk q u := by unfold Lk; rw [sub_sub_cancel]; ring
    simp only [hP, Lka, s, sub_sub_cancel]
    linarith only [key]

/-- the scalar contradiction; `Z`, `Z + Za`, `Z + Zb` are the three moments above one, `B` comes from below one -/
lemma slope_num {a b s Z Za Zb B : ℝ} (b0 : 0 < b) (ba : b ≤ a) (hl : a + b < 1) (s0 : 1 - 3 * (a + b) / 4 < s)
    (Z0 : 0 < Z) (Zab : Zb ≤ Za) (Zb0 : 0 ≤ Zb) (B0 : 1/3 < B)
    (st : (a + b) / (1 + (8 * s - 2) / (9 * s) * (s * Z)) * (Z ^ 2 / 2) ≤ Za + Zb)
    (ineq : Z * B + (1 + s) * ((Z + Za) * (Z + Zb)) + (1 + s) * (Zb * (1 / (1 + (s + a))) + Za * (1 / (1 + (s + b))))
      ≤ Z * (2 * Z + Za + Zb)) : False := by
  have s00 : 0 < s := by linarith only [s0, hl]
  have W : 5/7 * (Za + Zb) ≤ (1 + s) * (Zb * (1 / (1 + (s + a))) + Za * (1 / (1 + (s + b)))) := by
    have o : 1 / (1 + (s + a)) ≤ 1 / (1 + (s + b)) := one_div_le_one_div_of_le (by linarith only [s00, b0]) (by linarith only [ba])
    have c := mul_nonneg (sub_nonneg.2 o) (sub_nonneg.2 Zab)
    have avg : 10/7 ≤ (1 + s) * (1 / (1 + (s + a)) + 1 / (1 + (s + b))) := by
      have pa : 0 < 1 + (s + a) := by linarith only [s00, b0, ba]
      have pb : 0 < 1 + (s + b) := by linarith only [s00, b0]
      rw [show (1 + s) * (1 / (1 + (s + a)) + 1 / (1 + (s + b))) = (1 + s) * (2 + 2 * s + (a + b)) / ((1 + (s + a)) * (1 + (s + b))) by
        field_simp; ring, le_div_iff₀ (by positivity)]
      nlinarith only [sq_nonneg (a - b), mul_pos pa pb, mul_nonneg (show 0 ≤ 4 * (1 + s) - 5 * (a + b) by linarith only [s0, hl])
        (show 0 ≤ 2 + 2 * s + (a + b) by linarith only [s00, b0, ba])]
    have := mul_le_mul_of_nonneg_right avg (show 0 ≤ Za + Zb by linarith only [Zab, Zb0])
    nlinarith only [this, mul_nonneg (show 0 ≤ 1 + s by linarith only [s00]) c]
  have x : 0 ≤ (1 + s) * (Za * Zb) := mul_nonneg (by linarith only [s00]) (mul_nonneg (Zb0.trans Zab) Zb0)
  have ZB := mul_lt_mul_of_pos_left B0 Z0
  have up : Z * (1/3) + (s * Z + 5/7) * (Za + Zb) < (1 - s) * Z ^ 2 := by linarith only [ineq, W, x, ZB]
  have q0 : 0 < s * Z + 5/7 := by positivity
  rcases le_or_gt 1 s with s1 | s1
  · linarith only [up, mul_nonneg (sub_nonneg.2 s1) (sq_nonneg Z), mul_nonneg q0.le (show 0 ≤ Za + Zb by linarith only [Zab, Zb0]), Z0]
  set κ := (8 * s - 2) / (9 * s) with hκ
  have ks : κ * s = (8 * s - 2) / 9 := by rw [hκ]; field_simp
  have den : 0 < 1 + κ * (s * Z) := by
    rw [← mul_assoc, ks]; nlinarith only [mul_nonneg (show 0 ≤ 8 * s - 2 by linarith only [s0, hl]) Z0.le]
  rw [div_mul_eq_mul_div, div_le_iff₀ den] at st
  have st' := mul_le_mul_of_nonneg_left st q0.le
  have u2 := mul_lt_mul_of_pos_right up den
  have lam : 4 * (1 - s) / 3 * (Z ^ 2 / 2) ≤ (a + b) * (Z ^ 2 / 2) :=
    mul_le_mul_of_nonneg_right (by linarith only [s0]) (by positivity)
  have l2 := mul_le_mul_of_nonneg_left lam q0.le
  have fin : Z * (1/3) * (1 + κ * (s * Z)) + (s * Z + 5/7) * (4 * (1 - s) / 3 * (Z ^ 2 / 2)) < (1 - s) * Z ^ 2 * (1 + κ * (s * Z)) := by
    linarith only [st', u2, l2]
  rw [← mul_assoc κ, ks] at fin
  have f2 : 1/3 * (1 + (8 * s - 2) / 9 * Z) + (s * Z + 5/7) * (4 * (1 - s) / 3 * (Z / 2)) < (1 - s) * Z * (1 + (8 * s - 2) / 9 * Z) := by
    refine lt_of_mul_lt_mul_left (a := Z) ?_ Z0.le
    linarith only [fin]
  nlinarith only [f2, sq_nonneg ((1 - s) * Z - 33/28), mul_nonneg (show 0 ≤ s - 1/4 by linarith only [s0, hl]) Z0.le]

lemma LSol.extremal {q : ℝ × ℝ} {F : ℝ → ℝ} {δ : ℝ} {C : NNReal} (S : LSol q F δ C) {σ : ℝ} (big : 1 + (q.1 + q.2) / 4 < σ)
    (cmp : ∀ v t : ℝ, 0 ≤ t → F (v + t) ≤ F v * exp (σ * t)) (dF : (σ + 1 - (q.1 + q.2)) * F 0 ≤ Lc q * RT q F) : False := by
  obtain ⟨b0, ba, hl⟩ := S.h
  have L0 := Lc_pos S.h
  have mF := S.cont.measurable
  set φ : ℝ → ℝ := Lph q F with hφ
  have mφ : Measurable φ := by simp only [hφ]; unfold Lph; fun_prop
  have φ0 : ∀ x, 0 ≤ φ x := fun x => mul_nonneg (mul_nonneg L0.le (S.pos _).le) (rpow_nonneg (abs_nonneg x) _)
  set a := q.1 with ha
  set b := q.2 with hb
  obtain ⟨s, rfl⟩ : ∃ s, σ = s + (a + b) := ⟨σ - (a + b), by ring⟩
  have s0 : 1 - 3 * (a + b) / 4 < s := by linarith only [big]
  have s00 : 0 < s := by linarith only [s0, hl]
  have e : ∀ {x : ℝ}, 0 < x → φ x = Lc q * F (log x) * x ^ (-1 - (a + b)) := fun x0 => by rw [hφ, Lph, abs_of_pos x0]
  set D0 := Lc q * F 0 with hD0
  have D00 : 0 < D0 := mul_pos L0 (S.pos 0)
  have pw : ∀ {x : ℝ}, 0 < x → D0 * x ^ (s - 1) = Lc q * (F 0 * x ^ (s + (a + b))) * x ^ (-1 - (a + b)) := fun {x} x0 => by
    rw [show s - 1 = s + (a + b) + (-1 - (a + b)) by ring, rpow_add x0, hD0]; ring
  have lowF : ∀ x ∈ Ioo (0:ℝ) 1, F 0 * x ^ (s + (a + b)) ≤ F (log x) := fun x hx => by
    have := cmp (log x) (-log x) (neg_nonneg.2 (log_nonpos hx.1.le hx.2.le))
    rw [add_neg_cancel, mul_neg, exp_neg, ← div_eq_mul_inv, le_div_iff₀ (exp_pos _)] at this
    rwa [rpow_def_of_pos hx.1, mul_comm (log x)]
  have low : ∀ x ∈ Ioo (0:ℝ) 1, D0 * x ^ (s - 1) ≤ φ x := fun x hx => by
    rw [e hx.1, pw hx.1]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (lowF x hx) L0.le) (rpow_nonneg hx.1.le _)
  have high : ∀ x : ℝ, 1 < x → φ x ≤ D0 * x ^ (s - 1) := fun x x1 => by
    have x0 : 0 < x := by linarith only [x1]
    have := cmp 0 (log x) (log_nonneg x1.le)
    rw [zero_add, mul_comm _ (log x), ← rpow_def_of_pos x0] at this
    rw [e x0, pw x0]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left this L0.le) (rpow_nonneg x0.le _)
  have mom : ∀ {A : Set ℝ} {r : ℝ}, MeasurableSet A → A ⊆ Ioi 0 → IntegrableOn (fun x : ℝ => x ^ (r - 1 - (a + b))) A →
      IntegrableOn (fun x => x ^ r * φ x) A := fun {A r} mA sA i => by
    refine IntegrableOn.congr_fun (i.mul_bdd (c := Lc q * C) (g := fun x => Lc q * F (log x)) (Measurable.aestronglyMeasurable (by fun_prop))
      (ae_of_all _ fun x => ?_)) (fun x hx => ?_) mA
    · rw [Real.norm_eq_abs, abs_mul, abs_of_pos L0]; exact mul_le_mul_of_nonneg_left (S.abs _) L0.le
    · have x0 : 0 < x := sA hx
      rw [e x0, show r - 1 - (a + b) = r + (-1 - (a + b)) by ring, rpow_add x0]; ring
  have I1 : ∀ {r : ℝ}, r < a + b → IntegrableOn (fun x => x ^ r * φ x) (Ioi 1) := fun hr =>
    mom measurableSet_Ioi (Ioi_subset_Ioi zero_le_one) (integrableOn_Ioi_rpow_of_lt (by linarith only [hr]) one_pos)
  have I0 : ∀ {r : ℝ}, a + b < r → IntegrableOn (fun x => x ^ r * φ x) (Ioo 0 1) := fun hr =>
    mom measurableSet_Ioo Ioo_subset_Ioi_self ((intervalIntegral.integrableOn_Ioo_rpow_iff one_pos).2 (by linarith only [hr]))
  have i0 : IntegrableOn φ (Ioi 1) := by simpa only [rpow_zero, one_mul] using I1 (r := 0) (by linarith only [b0, ba])
  have ia := I1 (r := a) (by linarith only [b0])
  have ib := I1 (r := b) (by linarith only [b0, ba])
  have ja := I0 (r := 1 + a) (by linarith only [hl, b0, ba])
  have jb := I0 (r := 1 + b) (by linarith only [hl, b0, ba])
  obtain ⟨k1, l1, u1⟩ := low_cmp (p := s + b) mφ φ0 s00 (by linarith only [s00, b0]) (by linarith only [hl, b0, ba])
    (by linarith only [s00, b0, ba]) low ja
  obtain ⟨k2, l2, u2⟩ := low_cmp (p := s + a) mφ φ0 s00 (by linarith only [s00, b0, ba]) (by linarith only [hl, b0])
    (by linarith only [s00, b0]) low jb
  -- the differentiated equation
  have V : 1 + s ≤ (∫ x in Ioi 1, x ^ a * φ x) + (∫ x in Ioi 1, x ^ b * φ x)
      + ((∫ x in Ioo 0 1, x ^ a * φ x * (1 - (1 - x) ^ (s + b))) + ∫ x in Ioo 0 1, x ^ b * φ x * (1 - (1 - x) ^ (s + a))) := by
    set ψ : ℝ → ℝ := fun x => x ^ a * φ x * (1 - (max (1 - x) 0) ^ (s + b)) + x ^ b * φ x * (1 - (max (1 - x) 0) ^ (s + a)) with hψ
    have e1 : ∀ x ∈ Ioi (1:ℝ), x ^ a * φ x + x ^ b * φ x = ψ x := fun x (x1 : 1 < x) => by
      simp only [hψ]
      rw [max_eq_right (by linarith only [x1]), zero_rpow (by linarith only [s00, b0]), zero_rpow (by linarith only [s00, b0, ba])]
      ring
    have e0 : ∀ x ∈ Ioo (0:ℝ) 1, x ^ a * φ x * (1 - (1 - x) ^ (s + b)) + x ^ b * φ x * (1 - (1 - x) ^ (s + a)) = ψ x := fun x hx => by
      simp only [hψ]; rw [max_eq_left (by linarith only [hx.2])]
    have p1 : IntegrableOn ψ (Ioi 1) := (ia.add ib).congr_fun e1 measurableSet_Ioi
    have p0 : IntegrableOn ψ (Ioc 0 1) := (integrableOn_Ioc_iff_integrableOn_Ioo (by simp)).2 ((k1.add k2).congr_fun e0 measurableSet_Ioo)
    have p : IntegrableOn ψ (Ioi 0) := by rw [← Ioc_union_Ioi_eq_Ioi zero_le_one]; exact p0.union p1
    have M := flux_low S.h S.lf (fun v => (S.pos v).le) S.abs (by linarith only [s00, b0]) lowF (V := fun x => F 0 / Lc q * ψ x)
      (fun u u0 => by
        have t : ∀ {i j : ℝ}, i + j = a + b → u ^ (-1 - j) = u ^ i * u ^ (-1 - (a + b)) := fun h => by
          rw [← rpow_add u0, ← h]; ring_nf
        simp only [hψ]
        rw [e u0, ← ha, ← hb, t (add_comm b a), t (Eq.refl (a + b)), show s + (a + b) - b = s + a by ring,
          show s + (a + b) - a = s + b by ring]
        field_simp; ring) (p.const_mul _)
    rw [integral_const_mul, ← Ioc_union_Ioi_eq_Ioi (zero_le_one' ℝ), setIntegral_union (Ioc_disjoint_Ioi le_rfl)
      measurableSet_Ioi p0 p1, integral_Ioc_eq_integral_Ioo, ← setIntegral_congr_fun measurableSet_Ioo e0,
      ← setIntegral_congr_fun measurableSet_Ioi e1, integral_add ia ib, integral_add k1 k2] at M
    have := dF.trans (mul_le_mul_of_nonneg_left M L0.le)
    rw [← mul_assoc, mul_div_cancel₀ _ L0.ne', mul_comm _ (F 0)] at this
    linarith only [le_of_mul_le_mul_left this (S.pos 0)]
  have T := flux_mass mφ φ0 S.lin ia ib ja jb
  have B := beta_low (p := s + a) (q := s + b) (s := s) (by linarith only [s00, b0]) (by linarith only [ba]) (by linarith only [hl, b0])
    (by linarith only [hl]) (by linarith only [s0, hl])
  have T00 : 0 < ∫ x in Ioi 1, φ x := by
    rw [setIntegral_pos_iff_support_of_nonneg_ae (ae_of_all _ φ0) i0]
    refine lt_of_lt_of_le ?_ (measure_mono (show Ioi (1:ℝ) ⊆ Function.support φ ∩ Ioi 1 from fun x (hx : 1 < x) => ⟨?_, hx⟩))
    · rw [Real.volume_Ioi]; exact ENNReal.coe_lt_top
    · have x0 : 0 < x := by linarith only [hx]
      rw [Function.mem_support, e x0]
      exact (mul_pos (mul_pos L0 (S.pos _)) (rpow_pos_of_pos x0 _)).ne'
  have mono : ∀ {r t : ℝ}, r ≤ t → IntegrableOn (fun x => x ^ r * φ x) (Ioi 1) → IntegrableOn (fun x => x ^ t * φ x) (Ioi 1) →
      ∫ x in Ioi 1, x ^ r * φ x ≤ ∫ x in Ioi 1, x ^ t * φ x := fun rt i j =>
    setIntegral_mono_on i j measurableSet_Ioi fun x (hx : 1 < x) =>
      mul_le_mul_of_nonneg_right (rpow_le_rpow_of_exponent_le hx.le rt) (φ0 x)
  have tb := mono b0.le (I1 (by linarith only [b0, ba])) ib
  simp only [rpow_zero, one_mul] at tb
  have tab := mono ba ib ia
  have st := steep (D0 := D0) (Z := (∫ x in Ioi 1, φ x) / D0) b0 ba hl s0 (div_pos T00 D00) φ0 high i0 ia ib mφ (by field_simp)
  clear_value φ D0
  generalize (∫ x in Ioi 1, x ^ a * φ x) = Ta at *
  generalize (∫ x in Ioi 1, x ^ b * φ x) = Tb at *
  generalize (∫ x in Ioi 1, φ x) = T0 at *
  generalize (∫ x in Ioo 0 1, x ^ (1 + a) * φ x) = Ua at *
  generalize (∫ x in Ioo 0 1, x ^ (1 + b) * φ x) = Ub at *
  generalize (∫ x in Ioo (0:ℝ) 1, x ^ (s + a - 1) * (1 - (1 - x) ^ (s + b))) = Va at *
  generalize (∫ x in Ioo (0:ℝ) 1, x ^ (s + b - 1) * (1 - (1 - x) ^ (s + a))) = Vb at *
  obtain ⟨Z, rfl⟩ : ∃ Z, T0 = D0 * Z := ⟨T0 / D0, by field_simp⟩
  obtain ⟨Za, rfl⟩ : ∃ Z', Ta = D0 * (Z + Z') := ⟨Ta / D0 - Z, by field_simp; ring⟩
  obtain ⟨Zb, rfl⟩ : ∃ Z', Tb = D0 * (Z + Z') := ⟨Tb / D0 - Z, by field_simp; ring⟩
  rw [mul_div_cancel_left₀ _ D00.ne'] at st
  have Z0 : 0 < Z := pos_of_mul_pos_right T00 D00.le
  have zb : 0 ≤ Zb := by linarith only [le_of_mul_le_mul_left tb D00]
  have zab : Zb ≤ Za := by linarith only [le_of_mul_le_mul_left tab D00]
  refine slope_num (B := (1 + s) * (1 / (1 + (s + a)) + 1 / (1 + (s + b))) - (Vb + Va)) b0 ba hl s0 Z0 zab zb (by linarith only [B]) ?_ ?_
  · refine le_of_mul_le_mul_left ?_ D00
    linarith only [st]
  generalize 1 / (1 + (s + a)) = r1 at *
  generalize 1 / (1 + (s + b)) = r2 at *
  have m1 := mul_le_mul_of_nonneg_right l1 zb
  have m2 := mul_le_mul_of_nonneg_right l2 (zb.trans zab)
  have t : D0 * ((Z + Za) * (Z + Zb)) + Z * (Ua + Ub) + D0 * (r1 * Zb + r2 * Za) ≤ Z := by
    refine le_of_mul_le_mul_left ?_ D00
    linarith only [T, mul_le_mul_of_nonneg_left m1 D00.le, mul_le_mul_of_nonneg_left m2 D00.le]
  have t' := mul_le_mul_of_nonneg_left t (show 0 ≤ 1 + s by linarith only [s00])
  have v' := mul_le_mul_of_nonneg_left (V.trans (add_le_add_right (add_le_add u1 u2) _)) Z0.le
  refine le_of_mul_le_mul_left ?_ D00
  linarith only [t', v']

/-- the slope bound, in integrated form -/
lemma LSol.slope {q : ℝ × ℝ} {f : ℝ → ℝ} {δ : ℝ} {C : NNReal} (S : LSol q f δ C) (v t : ℝ) (t0 : 0 ≤ t) :
    f (v + t) ≤ f v * exp ((1 + (q.1 + q.2) / 4) * t) := by
  have d := S.deriv.2
  set D : ℝ → ℝ := fun v => Lc q * RT q (fun x => f (v + x)) - (1 - (q.1 + q.2)) * f v with hD
  set R := range (fun x => D x / f x) with hR
  have bR : BddAbove R := ⟨C / δ, by
    rintro _ ⟨x, rfl⟩
    exact div_le_div₀ C.2 ((le_abs_self _).trans ((d x).le_of_lipschitz S.lf)) S.d0 (S.b x).1⟩
  set σ := sSup R with hσ
  have les : ∀ x, D x ≤ σ * f x := fun x => by
    rw [← div_le_iff₀ (S.pos x)]; exact le_csSup bR ⟨x, rfl⟩
  refine growth d (fun v => (les v).trans (mul_le_mul_of_nonneg_right ?_ (S.pos v).le)) v t t0
  by_contra big
  push Not at big
  have H : ∀ n : ℕ, ∃ x, σ - 1 / ((n:ℝ) + 1) < D x / f x := fun n => by
    obtain ⟨_, ⟨x, rfl⟩, hx⟩ := exists_lt_of_lt_csSup (range_nonempty _) (show σ - 1 / ((n:ℝ) + 1) < sSup R from
      sub_lt_self _ (by positivity))
    exact ⟨x, hx⟩
  choose w hw using H
  obtain ⟨τ, F, τm, SF, tF⟩ := S.limit w
  refine SF.extremal big (fun x y y0 => le_of_tendsto_of_tendsto' (tF (x + y)) ((tF x).mul_const _) fun n => ?_) ?_
  · rw [← add_assoc]; exact growth d les (w (τ n) + x) y y0
  have t0' : Tendsto (fun n => f (w (τ n))) atTop (𝓝 (F 0)) := by simpa only [add_zero] using tF 0
  have r : Tendsto (fun n : ℕ => σ - 1 / ((n:ℝ) + 1)) atTop (𝓝 (σ - 0)) :=
    tendsto_const_nhds.sub tendsto_one_div_add_atTop_nhds_zero_nat
  have := le_of_tendsto_of_tendsto' ((r.comp τm.tendsto_atTop).mul t0')
    (((RT_lim S.h (fun n => lip_add S.lf (w (τ n))) (fun n x => S.abs _) tF).const_mul (Lc q)).sub (t0'.const_mul (1 - (q.1 + q.2))))
    fun n => ((lt_div_iff₀ (S.pos _)).1 (hw (τ n))).le
  linarith only [this]

end
end Smol1
