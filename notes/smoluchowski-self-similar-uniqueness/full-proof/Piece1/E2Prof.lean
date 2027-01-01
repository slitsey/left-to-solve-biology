import Piece1.Common
import Piece1.Transform

/-! One normalised profile in the range `α - β > 1/2`: slopes and moments. -/
open MeasureTheory Set Filter Topology Real Bio.smoluchowski_self_similar_uniqueness
open scoped ENNReal
namespace Smol1
noncomputable section

lemma k0_ratio {s t x y : ℝ} (hs : 0 < s) (hst : s ≤ t) (hx : 0 < x) (hxy : x ≤ y) :
  k0 (t * y) / k0 (s * y) ≤ k0 (t * x) / k0 (s * x) := by
 have l : ∀ z, 0 < z → exp (-(s * z)) ≠ 1 := fun z hz =>
  (exp_lt_one_iff.2 (neg_lt_zero.2 (mul_pos hs hz))).ne
 have h := (convexOn_rpow ((one_le_div hs).2 hst)).secant_mono (mem_Ici.2 zero_le_one)
  (mem_Ici.2 (exp_pos (-(s * y))).le) (mem_Ici.2 (exp_pos (-(s * x))).le) (l y (hx.trans_le hxy)) (l x hx)
  (exp_le_exp.2 (neg_le_neg (mul_le_mul_of_nonneg_left hxy hs.le)))
 have e : ∀ z, -(s * z) * (t / s) = -(t * z) := fun z => by field_simp
 simp only [one_rpow, ← exp_mul, e] at h
 unfold k0
 rwa [← neg_div_neg_eq, neg_sub, neg_sub, ← neg_div_neg_eq (1 - exp (-(t * x))), neg_sub, neg_sub]

theorem ratio_mono {α β s t : ℝ} {μ : Measure ℝ} (P : WP α β μ) (hab : β ≤ α) (hs : 0 < s) (hst : s ≤ t)
    (ia : HasMom μ (1 + α)) (ib : HasMom μ (1 + β)) :
    Tr μ β s / Tr μ α s ≤ Tr μ β t / Tr μ α t := by
 have := P.sfin
 have pos := P.pos
 have t0 := hs.trans_le hst
 rw [div_le_div_iff₀ (ra_tr_pos P hs ia) (ra_tr_pos P t0 ia), mul_comm, mul_comm (Tr μ β t)]
 refine cheb pos (u := fun x => x ^ (α - β)) (v := fun x => k0 (t * x) / k0 (s * x)) (ra_tr_int pos t0.le ia)
  (ra_tr_int pos hs.le ib) (ra_tr_int pos hs.le ia) (ra_tr_int pos t0.le ib) (fun x hx => ?_)
  fun x y hx hxy => ⟨rpow_le_rpow hx.le hxy (sub_nonneg.2 hab), k0_ratio hs hst hx hxy⟩
 have k := k0_pos (mul_pos hs hx)
 have e : x ^ α = x ^ β * x ^ (α - β) := by rw [← rpow_add hx, add_sub_cancel]
 refine ⟨by positivity, by rw [e]; ring, ?_, ?_⟩
 · change k0 (t * x) * _ = k0 (s * x) * _ * _
   rw [mul_right_comm, mul_div_cancel₀ _ k.ne']
 · change k0 (t * x) * _ = k0 (s * x) * _ * _
   generalize k0 (s * x) = K at k ⊢
   rw [e]; field_simp

/-- A profile with `M_{1+α} = 1`, in the range `α - β > 1/2`. -/
structure NP (α β : ℝ) (μ : Measure ℝ) : Prop where
 b : -1 < β
 b0 : β ≤ 0
 a1 : α < 1
 gap : 1 / 2 < α - β
 P : WP α β μ
 n : Mom μ (1 + α) = 1

lemma NP.pos {α β : ℝ} {μ : Measure ℝ} (N : NP α β μ) : ∀ᵐ x ∂μ, 0 < x := N.P.pos
lemma NP.int {α β p : ℝ} {μ : Measure ℝ} (N : NP α β μ) (h : β < 0 ∨ α ≤ p) (h3 : p ≤ 3) :
  HasMom μ p := moments_np N.b N.b0 (by linarith [N.gap]) N.a1 N.P h h3
lemma NP.iA {α β : ℝ} {μ : Measure ℝ} (N : NP α β μ) : HasMom μ (1 + α) :=
 N.int (.inr (by linarith)) (by linarith [N.a1])
lemma NP.iH {α β : ℝ} {μ : Measure ℝ} (N : NP α β μ) : HasMom μ (1 + β) :=
 N.int (N.b0.lt_or_eq.imp_right fun e => by linarith [N.a1]) (by linarith [N.b0])
lemma NP.iK {α β : ℝ} {μ : Measure ℝ} (N : NP α β μ) : HasMom μ (2 + β) :=
 N.int (.inr (by linarith [N.a1, N.b])) (by linarith [N.b0])
lemma NP.H0 {α β : ℝ} {μ : Measure ℝ} (N : NP α β μ) : 0 < Mom μ (1 + β) := mom_pos N.P N.iH
lemma NP.K0 {α β : ℝ} {μ : Measure ℝ} (N : NP α β μ) : 0 < Mom μ (2 + β) := mom_pos N.P N.iK
lemma NP.A0 {α β s : ℝ} {μ : Measure ℝ} (N : NP α β μ) (hs : 0 < s) : 0 < Tr μ α s := ra_tr_pos N.P hs N.iA
lemma NP.B0 {α β s : ℝ} {μ : Measure ℝ} (N : NP α β μ) (hs : 0 < s) : 0 < Tr μ β s := ra_tr_pos N.P hs N.iH
lemma NP.M2 {α β : ℝ} {μ : Measure ℝ} (N : NP α β μ) : Mom μ (1 + 1) = 2 * Mom μ (1 + β) := by
 rw [one_add_one_eq_two, mom_two N.P (N.int (.inr (by linarith [N.a1])) (by norm_num)) N.iA N.iH, N.n, mul_one]

/-- The moments are log-convex. -/
lemma mom_log {α β p r q : ℝ} {μ : Measure ℝ} (P : WP α β μ) (h1 : p ≤ r) (h2 : r ≤ q)
  (ip : HasMom μ p) (iq : HasMom μ q) :
  (q - p) * log (Mom μ r) ≤ (q - r) * log (Mom μ p) + (r - p) * log (Mom μ q) := by
 rcases (h1.trans h2).eq_or_lt with e | pq
 · rw [show r = p by linarith, e]; linarith
 have A := mom_pos P ip
 have B := mom_pos P iq
 have d0 := sub_pos.2 pq
 set c := ((q - r) * log (Mom μ p) + (r - p) * log (Mom μ q)) / (q - p) with hc
 have i := (ip.div_const (Mom μ p)).const_mul (exp c * ((q - r) / (q - p)))
 have j := (iq.div_const (Mom μ q)).const_mul (exp c * ((r - p) / (q - p)))
 have k : Mom μ r ≤ exp c := by
  refine (integral_mono_ae (mom_between P ip iq h1 h2) (i.add j)
   (P.pos.mono fun x hx => ?_)).trans_eq ?_
  · have h := convexOn_exp.2 (mem_univ (log x * p - log (Mom μ p))) (mem_univ (log x * q - log (Mom μ q)))
     (div_nonneg (sub_nonneg.2 h2) d0.le) (div_nonneg (sub_nonneg.2 h1) d0.le) (by field_simp; ring)
    simp only [smul_eq_mul, exp_sub, exp_log A, exp_log B, ← rpow_def_of_pos hx] at h
    rw [show _ + _ = log x * r - c by rw [hc]; field_simp; ring, exp_sub, ← rpow_def_of_pos hx, div_le_iff₀ (exp_pos c)] at h
    exact h.trans_eq (by simp only [Pi.add_apply]; ring)
  · simp only [Pi.add_apply]
    rw [integral_add i j, integral_const_mul, integral_const_mul, integral_div, integral_div]
    change _ * (Mom μ p / Mom μ p) + _ * (Mom μ q / Mom μ q) = _
    rw [div_self A.ne', div_self B.ne']; field_simp; ring
 have := (log_le_log (mom_pos P (mom_between P ip iq h1 h2)) k).trans_eq (log_exp c)
 rwa [hc, le_div_iff₀ d0, mul_comm] at this

/-- Relations between `H = M_{1+β}` and `K = M_{2+β}`. -/
lemma NP.logs {α β : ℝ} {μ : Measure ℝ} (N : NP α β μ) :
  (1 - β) * (log (Mom μ (2 + β)) - log (Mom μ (1 + β))) ≤ log 2 ∧
   log 2 - (1 - β) * (log 3 / 2) ≤ (1 - β) * (log (Mom μ (2 + β)) - log (Mom μ (1 + β))) ∧
   log 2 + log (Mom μ (1 + β)) ≤ (1 - α) * (log 3 + log (Mom μ (2 + β)) - log (Mom μ (1 + β))) ∧
   0 ≤ (α - β) * log 2 + (1 - β) * log (Mom μ (1 + β)) := by
 have a1 := N.a1
 have b := N.b
 have b0 := N.b0
 have gap := N.gap
 have H0 := N.H0
 have K0 := N.K0
 have i2 := N.int (p := 2) (.inr (by linarith)) (by norm_num)
 have i3 := N.int (p := 3) (.inr (by linarith)) le_rfl
 have iN := N.int (p := 2 + α) (.inr (by linarith)) (by linarith)
 have M3 := mom_three N.P i3 iN N.iK N.iA N.iH
 have N0 := mom_pos N.P iN
 have l2 : log (Mom μ 2) = log 2 + log (Mom μ (1 + β)) := by
  rw [← log_mul two_ne_zero H0.ne', ← N.M2, one_add_one_eq_two]
 have l1 : log (Mom μ (1 + α)) = 0 := by rw [N.n, log_one]
 have a := mom_log N.P (r := 2 + β) (by linarith) (by linarith) N.iH i2
 have c := mom_log N.P (r := 2) (by linarith) (by norm_num) N.iA i3
 have d := mom_log N.P (r := 2 + α) (by linarith) (by linarith) N.iA i3
 have e := mom_log N.P (r := 2) (by linarith) (by norm_num) N.iK i3
 have f := mom_log N.P (r := 1 + α) (by linarith) (by linarith) N.iH i2
 rw [l1, l2] at c f
 rw [l2] at a e
 rw [l1] at d
 have g : log (2 * Mom μ (1 + β) * Mom μ (2 + α)) ≤ log (Mom μ 3) := by
  rw [log_mul (by positivity) N0.ne', log_mul two_ne_zero H0.ne']
  refine le_of_mul_le_mul_left ?_ (show 0 < 2 - α by linarith)
  linear_combination c + d
 rw [log_le_log_iff (by positivity) (mom_pos N.P i3), M3, N.n] at g
 have k := log_le_log (mom_pos N.P i3) (show Mom μ 3 ≤ 2 * 3 * Mom μ (2 + β) by
  rw [M3, N.n]; linear_combination 3 * g)
 rw [log_mul (by norm_num) K0.ne', log_mul two_ne_zero three_ne_zero] at k
 have l3 := log_nonneg (show (1:ℝ) ≤ 3 by norm_num)
 refine ⟨by linear_combination a, ?_, ?_, by linear_combination f⟩
 · have := mul_nonneg (show 0 ≤ 1 + β by linarith) l3
   linear_combination e + mul_le_mul_of_nonneg_left k (show 0 ≤ -β by linarith) + this / 2
 · linear_combination c + mul_le_mul_of_nonneg_left k (show 0 ≤ 1 - α by linarith)

/-- `k1/ed` increases: the numerator of its derivative is `e^{-v}(2 cosh v - 2 - v²)`. -/
lemma k1_ed : MonotoneOn (fun v => k1 v / ed v) (Ioi 0) := by
 have e : ∀ v : ℝ, HasDerivAt (fun v => exp (-v)) (-exp (-v)) v := fun v =>
  (hasDerivAt_neg v).exp.congr_deriv (by ring)
 refine mono_of (fun v hv => (HasDerivAt.congr_deriv (f := k1) (((e v).sub_const 1).add (hasDerivAt_id v)) rfl).div
  (HasDerivAt.congr_deriv (f := ed) (((hasDerivAt_id v).const_add 1).mul (e v) |>.const_sub 1) rfl) (ed_pos hv).ne') fun v hv =>
   div_nonneg ?_ (sq_nonneg _)
 have h : 2 + v ^ 2 ≤ exp v + exp (-v) := by
  have a := pow_le_pow_left₀ (half_pos hv).le (self_le_sinh_iff.2 (half_pos hv).le) 2
  have b := cosh_two_mul (v / 2)
  rw [cosh_sq, mul_div_cancel₀ v two_ne_zero, cosh_eq] at b
  linarith
 have m : exp v * exp (-v) = 1 := by rw [← exp_add, add_neg_cancel, exp_zero]
 have := mul_nonneg (exp_pos (-v)).le (sub_nonneg.2 h)
 simp only [id, k1, ed]
 linear_combination this + m

lemma NP.i0 {α β : ℝ} {μ : Measure ℝ} (N : NP α β μ) : HasMom μ (1 + (0:ℝ)) := by
 rw [add_zero]; exact N.P.i1
lemma NP.i1 {α β : ℝ} {μ : Measure ℝ} (N : NP α β μ) : HasMom μ (1 + (1:ℝ)) :=
 N.int (.inr (by linarith [N.a1])) (by norm_num)

/-- The transform equation `C - sC' = AB`. -/
lemma NP.eq {α β s : ℝ} {μ : Measure ℝ} (N : NP α β μ) (hs : 0 < s) :
  Tr μ 0 s - s * Td μ 0 s = Tr μ α s * Tr μ β s := by
 rw [← transform_eq N.P N.iA N.iH hs, ← (ed_int N.pos hs N.i0).2]
 simp only [rpow_zero, mul_one]; rfl

lemma NP.Td0 {α β s : ℝ} {μ : Measure ℝ} (N : NP α β μ) (hs : 0 < s) :
  Td μ 0 s = Mom μ (1 + 0) - Tr μ 1 s := by
 have j := ra_tr_int N.pos hs.le N.i1
 refine .trans (integral_congr_ae (.of_forall fun x => ?_)) (integral_sub N.i0 j)
 simp only [add_zero]; ring

lemma k0_div {s x y : ℝ} (hs : 0 < s) (hx : 0 < x) (hxy : x ≤ y) : k0 (s * y) / y ≤ k0 (s * x) / x := by
 have y0 := hx.trans_le hxy
 have h := convexOn_exp.secant_mono (a := 0) (x := -(s * y)) (y := -(s * x)) trivial trivial trivial
  (by have := mul_pos hs y0; linarith) (by have := mul_pos hs hx; linarith)
  (neg_le_neg (mul_le_mul_of_nonneg_left hxy hs.le))
 have e : ∀ z, 0 < z → (exp (-(s * z)) - exp 0) / (-(s * z) - 0) = k0 (s * z) / z / s := fun z hz => by
  unfold k0; rw [exp_zero]; field_simp; ring
 rw [e y y0, e x hx] at h
 exact (div_le_div_iff_of_pos_right hs).1 h

lemma pow_split {α x : ℝ} (hx : 0 < x) : x ^ (1 + (1:ℝ)) = x ^ (1 + α) * x ^ (1 - α) := by
 rw [← rpow_add hx]; congr 1; ring

/-- The basic inequality for the lower transform `B`. -/
lemma NP.D {α β s : ℝ} {μ : Measure ℝ} (N : NP α β μ) (hs : 0 < s) :
  (s * Mom μ (1 + β) - Tr μ β s) * Tr μ β s
   ≤ (Tr μ β s - s * Td μ β s) * (2 * s * Mom μ (1 + β) - Tr μ β s) := by
 have := N.P.sfin
 have pos := N.pos
 have A0 := N.A0 hs
 have t : Tr μ 1 s ≤ 2 * Mom μ (1 + β) * Tr μ α s := by
  have c := cheb pos (u := fun x => x ^ (1 - α)) (v := fun x => k0 (s * x) / x) (ra_tr_int pos hs.le N.i1) N.iA
   N.i1 (ra_tr_int pos hs.le N.iA) (fun x hx => ⟨by positivity, pow_split hx, by
     rw [rpow_add hx, rpow_one]; field_simp, by
     rw [← mul_assoc, ← pow_split hx, rpow_add hx, rpow_one]; field_simp⟩) fun x y hx hxy =>
    ⟨rpow_le_rpow hx.le hxy (by linarith [N.a1]), k0_div hs hx hxy⟩
  exact ((mul_one _).symm.trans (congrArg _ N.n.symm)).trans_le (c.trans_eq (congrArg (· * _) N.M2))
 obtain ⟨ib, eb⟩ := k1_int pos hs N.iH
 obtain ⟨i0, e0⟩ := k1_int pos hs N.i0
 obtain ⟨jb, fb⟩ := ed_int pos hs N.iH
 obtain ⟨j0, f0⟩ := ed_int pos hs N.i0
 have c := cheb pos (u := fun x => k1 (s * x) / ed (s * x)) (v := fun x => x ^ β) ib j0 i0 jb
  (fun x hx => by
   have := ed_pos (mul_pos hs hx)
   simp only [rpow_zero, mul_one]
   exact ⟨this.le, by field_simp, trivial, by field_simp⟩)
  fun x y hx hxy => ⟨k1_ed (mul_pos hs hx) (mul_pos hs (hx.trans_le hxy)) (mul_le_mul_of_nonneg_left hxy hs.le),
   rpow_le_rpow_of_nonpos hx hxy N.b0⟩
 have E := N.eq hs
 rw [eb, f0, fb, e0, E] at c
 have d := (integral_nonneg_of_ae (pos.mono fun x hx =>
  mul_nonneg (ed_pos (mul_pos hs hx)).le (rpow_nonneg hx.le β))).trans_eq fb
 have q : s * Mom μ (1 + 0) - Tr μ 0 s ≤ Tr μ α s * (2 * s * Mom μ (1 + β) - Tr μ β s) := by
  rw [N.Td0 hs] at E
  linear_combination mul_le_mul_of_nonneg_left t hs.le - E
 refine le_of_mul_le_mul_left ?_ A0
 linear_combination c + mul_le_mul_of_nonneg_left q d

/-- `(sH-B)/B²` increases. -/
lemma NP.mono {α β : ℝ} {μ : Measure ℝ} (N : NP α β μ) :
  MonotoneOn (fun t => (t * Mom μ (1 + β) - Tr μ β t) / Tr μ β t ^ 2) (Ioi 0) := by
 have d := fun t (ht : 0 < t) => tr_deriv N.pos ht N.iH
 refine mono_of (fun t ht => (((hasDerivAt_id t).mul_const _).sub (d t ht)).div ((d t ht).pow 2)
  (pow_pos (N.B0 ht) 2).ne') fun t ht => div_nonneg ?_ (sq_nonneg _)
 have B := N.B0 ht
 have := mul_nonneg B.le (nonneg_of_mul_nonneg_right (b := (Mom μ (1 + β) - Td μ β t) * Tr μ β t
  - 2 * (t * Mom μ (1 + β) - Tr μ β t) * Td μ β t) (by linear_combination N.D ht) ht)
 simp only [id, Pi.sub_apply, Nat.cast_ofNat, Nat.add_one_sub_one, pow_one]
 linear_combination this

lemma NP.h {α β s : ℝ} {μ : Measure ℝ} (N : NP α β μ) (hs : 0 < s) :
  0 < hd β μ s ∧ hd β μ s < 1 ∧ Tr μ β s = s * Mom μ (1 + β) * (1 - hd β μ s) ∧
   2 * hd β μ s ≤ s * (Mom μ (2 + β) / Mom μ (1 + β)) := by
 have sH := mul_pos hs N.H0
 have e : s * Mom μ (1 + β) * hd β μ s = s * Mom μ (1 + β) - Tr μ β s := by
  rw [hd, mul_sub, mul_one, mul_div_cancel₀ _ sH.ne']
 obtain ⟨i, v⟩ := k1_int N.pos hs N.iH
 have p := ra_int_pos N.P i fun x hx => mul_pos (k1_pos (mul_pos hs hx)) (rpow_pos_of_pos hx _)
 have u := integral_mono_ae i (N.iK.const_mul (s ^ 2 / 2)) (N.pos.mono fun x hx => by
  have := mul_le_mul_of_nonneg_right (k1_le (mul_pos hs hx).le) (rpow_nonneg hx.le β)
  simp only [rpow_add hx, rpow_two]
  linear_combination this)
 rw [integral_const_mul, v, ← e] at u
 rw [v, ← e] at p
 refine ⟨pos_of_mul_pos_right p sH.le, sub_lt_self _ (div_pos (N.B0 hs) sH), by linear_combination e, ?_⟩
 rw [mul_div_assoc', le_div_iff₀ N.H0]
 refine le_of_mul_le_mul_left ?_ hs
 unfold Mom at u ⊢
 linear_combination 2 * u

lemma NP.slope {α β s : ℝ} {μ : Measure ℝ} (N : NP α β μ) (hs : 0 < s) :
  HasDerivAt (fun t => Tr μ β t / Tr μ α t) (Tr μ β s / Tr μ α s * (Dl μ α s - Dl μ β s) / s) s := by
 have A0 := (N.A0 hs).ne'
 have B0 := (N.B0 hs).ne'
 refine ((tr_deriv N.pos hs N.iH).div (tr_deriv N.pos hs N.iA) A0).congr_deriv ?_
 unfold Dl
 field_simp
 ring

lemma NP.ratio {α β s t : ℝ} {μ : Measure ℝ} (N : NP α β μ) (hs : 0 < s) (st : s ≤ t) :
  Tr μ β s / Tr μ α s ≤ Tr μ β t / Tr μ α t := ratio_mono N.P (by linarith [N.gap]) hs st N.iA N.iH

lemma NP.slope_bound {α β s : ℝ} {μ : Measure ℝ} (N : NP α β μ) (hs : 0 < s) :
  0 ≤ Dl μ α s - Dl μ β s ∧ Dl μ α s - Dl μ β s ≤ 2 * hd β μ s / (1 + hd β μ s) ^ 2 := by
 have := N.P.sfin
 have pos := N.pos
 obtain ⟨hp, hl, eB, _⟩ := N.h hs
 have A0 := N.A0 hs
 have B0 := N.B0 hs
 constructor
 · have n := (show MonotoneOn (fun t => Tr μ β t / Tr μ α t) (Ioi 0) from fun a ha b _ => N.ratio ha).derivWithin_nonneg
    (x := s)
   rw [derivWithin_of_isOpen isOpen_Ioi (mem_Ioi.2 hs), (N.slope hs).deriv, mul_div_assoc] at n
   exact nonneg_of_mul_nonneg_left (nonneg_of_mul_nonneg_right n (div_pos B0 A0)) (inv_pos.2 hs)
 have iden : s * Td μ 1 s = Td μ α s * Tr μ β s + Tr μ α s * Td μ β s := by
  rw [Td, ← integral_const_mul, mul_comm (Tr μ α s), ← weak_exp N.P N.iA N.iH hs]
  refine integral_congr_ae (pos.mono fun x hx => ?_)
  simp only [one_add_one_eq_two, rpow_two]; ring
 have c : Td μ 1 s ≤ 2 * Mom μ (1 + β) * Td μ α s := by
  have c := cheb pos (u := fun x => x ^ (1 - α)) (v := fun x => exp (-(s * x))) (exp_int pos hs.le N.i1) N.iA
   N.i1 (exp_int pos hs.le N.iA) (fun x hx => ⟨by positivity, pow_split hx, rfl, by rw [pow_split (α := α) hx, mul_assoc]⟩)
   fun x y hx hxy => ⟨rpow_le_rpow hx.le hxy (by linarith [N.a1]),
    exp_le_exp.2 (neg_le_neg (mul_le_mul_of_nonneg_left hxy hs.le))⟩
  exact ((mul_one _).symm.trans (congrArg _ N.n.symm)).trans_le (c.trans_eq (congrArg (· * _) N.M2))
 have D := N.D hs
 set h := hd β μ s
 set H := Mom μ (1 + β)
 have H0 : 0 < H := N.H0
 have b1 : s * Td μ β s / Tr μ β s * (1 + h) ≤ 1 := by
  rw [div_mul_eq_mul_div, div_le_one B0]
  refine le_of_mul_le_mul_left ?_ (mul_pos hs H0)
  linear_combination D + s * Td μ β s * eB
 have b2 : s * Td μ β s / Tr μ β s * (1 - h) ≤ s * Td μ α s / Tr μ α s * (1 + h) := by
  rw [div_mul_eq_mul_div, div_mul_eq_mul_div, div_le_div_iff₀ B0 A0]
  have := mul_le_mul_of_nonneg_left c (mul_pos (pow_pos hs 2) (sub_pos.2 hl)).le
  linear_combination this - s * (1 - h) * iden - 2 * s * Td μ α s * eB
 unfold Dl
 rw [le_div_iff₀ (by positivity)]
 linear_combination (1 + h) * b2 + 2 * h * b1

/-- `sK/H ≤ 2h/(1-h)²`: compare `(tH-B)/B²` at `s` with its limit at `0`. -/
lemma NP.t {α β s : ℝ} {μ : Measure ℝ} (N : NP α β μ) (hs : 0 < s) :
  s * (Mom μ (2 + β) / Mom μ (1 + β)) ≤ 2 * hd β μ s / (1 - hd β μ s) ^ 2 := by
 obtain ⟨hp, hl, eB, _⟩ := N.h hs
 have H0 := N.H0
 have i3 := N.int (p := 3 + β) (.inr (by linarith [N.a1, N.b])) (by linarith [N.b0])
 -- `v²/2 - v³ ≤ k1 v`
 have low : ∀ v, 0 < v → v ^ 2 / 2 - v ^ 3 ≤ k1 v := fun v v0 => by
  rcases le_total v 1 with c | c
  · have b := abs_le.1 (Real.exp_bound (x := -v) (n := 3) (by rwa [abs_neg, abs_of_pos v0]) (by norm_num))
    rw [abs_neg, abs_of_pos v0] at b
    norm_num [Finset.sum_range_succ, Nat.factorial] at b
    unfold k1
    linear_combination b.1 + (7 / 9 : ℝ) * (pow_pos v0 3).le
  · linear_combination k1_nonneg v + v ^ 2 * c + sq_nonneg v / 2
 have k : 1 / 2 * Mom μ (2 + β) ≤ (s * Mom μ (1 + β) - Tr μ β s) / Tr μ β s ^ 2 * Mom μ (1 + β) ^ 2 := by
  have L := (by fun_prop : Continuous fun t => 1 / 2 * Mom μ (2 + β) - t * Mom μ (3 + β)).tendsto 0
  rw [zero_mul, sub_zero] at L
  refine le_of_tendsto (L.mono_left nhdsWithin_le_nhds : Tendsto _ (𝓝[>] (0:ℝ)) _) ?_
  filter_upwards [Ioo_mem_nhdsGT hs] with t ht
  have t0 : 0 < t := ht.1
  have B := N.B0 t0
  obtain ⟨p, _, e, _⟩ := N.h t0
  have m := N.mono t0 hs ht.2.le
  simp only at m
  rw [div_le_iff₀ (pow_pos B 2)] at m
  have i := k1_int N.pos t0 N.iH
  have a := integral_mono_ae (((N.iK.const_mul (t ^ 2 / 2)).sub (i3.const_mul (t ^ 3)))) i.1 (N.pos.mono fun x hx => by
   have := mul_le_mul_of_nonneg_right (low _ (mul_pos t0 hx)) (rpow_nonneg hx.le β)
   simp only [Pi.sub_apply]
   rw [rpow_add hx, rpow_add hx, rpow_two, show x ^ (3:ℝ) = x ^ 3 from rpow_natCast x 3]
   linear_combination this)
  simp only [Pi.sub_apply] at a
  rw [integral_sub (N.iK.const_mul _) (i3.const_mul _), integral_const_mul, integral_const_mul, i.2] at a
  have u : Tr μ β t ≤ t * Mom μ (1 + β) := by
   rw [e]; exact mul_le_of_le_one_right (mul_pos t0 H0).le (by linarith)
  have v : 0 ≤ (s * Mom μ (1 + β) - Tr μ β s) / Tr μ β s ^ 2 :=
   div_nonneg (by rw [eB]; linarith [mul_pos (mul_pos hs H0) hp]) (sq_nonneg _)
  refine le_of_mul_le_mul_left ?_ (pow_pos t0 2)
  unfold Mom at *
  linear_combination a + m + mul_le_mul_of_nonneg_left (pow_le_pow_left₀ B.le u 2) v
 have : 1 - hd β μ s ≠ 0 := (sub_pos.2 hl).ne'
 have e : (s * Mom μ (1 + β) - Tr μ β s) / Tr μ β s ^ 2 * Mom μ (1 + β) ^ 2
   = Mom μ (1 + β) * (hd β μ s / (1 - hd β μ s) ^ 2) / s := by
  rw [eB]; field_simp; ring
 rw [e, le_div_iff₀ hs] at k
 rw [mul_div_assoc', div_le_iff₀ H0]
 linear_combination 2 * k

lemma NP.lower {α β s : ℝ} {μ : Measure ℝ} (N : NP α β μ) (hs : 0 < s) :
  s ^ (-α) * Tr μ β s ≤ (6 * hd β μ s) ^ (1 - α) * (1 - hd β μ s) ^ (1 - 2 * (1 - α)) / 2 := by
 obtain ⟨hp, hl, eB, _⟩ := N.h hs
 have H0 := N.H0
 have K0 := N.K0
 have c := N.logs.2.2.1
 have t := log_le_log (mul_pos hs (div_pos K0 H0)) (N.t hs)
 set h := hd β μ s
 have h1 : 0 < 1 - h := sub_pos.2 hl
 rw [log_mul hs.ne' (div_pos K0 H0).ne', log_div K0.ne' H0.ne', log_div (by positivity) (by positivity),
  log_mul two_ne_zero hp.ne', log_pow] at t
 push_cast at t
 rw [eB, ← log_le_log_iff (by positivity) (by positivity), log_mul (by positivity) (by positivity),
  log_mul (by positivity) h1.ne', log_mul hs.ne' H0.ne', log_div (by positivity) two_ne_zero,
  log_mul (by positivity) (by positivity), log_rpow hs, log_rpow (by positivity), log_rpow h1,
  show (6:ℝ) = 2 * 3 by norm_num, log_mul (by norm_num) hp.ne', log_mul two_ne_zero three_ne_zero]
 linear_combination c + mul_le_mul_of_nonneg_left t (show 0 ≤ 1 - α by linarith [N.a1])

theorem two_profile_h {α β s : ℝ} {μ ν : Measure ℝ} (N : NP α β μ) (N' : NP α β ν) (hs : 0 < s) :
    hd β ν s ≤ 7 * hd β μ s / (4 * (1 - hd β μ s) ^ 2) := by
 have m0 := div_pos N.K0 N.H0
 have m1 := div_pos N'.K0 N'.H0
 have r : Mom ν (2 + β) / Mom ν (1 + β) ≤ 7 / 4 * (Mom μ (2 + β) / Mom μ (1 + β)) := by
  have c := log_le_log (by norm_num) (show (3:ℝ) ≤ (7 / 4) ^ 2 by norm_num)
  rw [log_pow] at c
  push_cast at c
  have b : 0 < 1 - β := by linarith [N.b0]
  rw [← log_le_log_iff m1 (by positivity), log_mul (by norm_num) m0.ne', log_div N'.K0.ne' N'.H0.ne',
   log_div N.K0.ne' N.H0.ne']
  refine le_of_mul_le_mul_left ?_ b
  linear_combination N'.logs.1 + N.logs.2.1 + (1 - β) / 2 * c
 rw [show 7 * hd β μ s / (4 * (1 - hd β μ s) ^ 2) = 7 / 8 * (2 * hd β μ s / (1 - hd β μ s) ^ 2) by rw [← div_div]; ring]
 linear_combination (N'.h hs).2.2.2 / 2 + s / 2 * r + 7 / 8 * N.t hs

lemma NP.low {α β : ℝ} {μ : Measure ℝ} (N : NP α β μ) :
  Tendsto (fun t => Tr μ β t / Tr μ α t) (𝓝[>] 0) (𝓝 (Mom μ (1 + β))) ∧
   ∀ s, 0 < s → Mom μ (1 + β) ≤ Tr μ β s / Tr μ α s := by
 have L : Tendsto (fun t => Tr μ β t / Tr μ α t) (𝓝[>] 0) (𝓝 (Mom μ (1 + β))) := by
  have l := (tr_lim N.pos N.iH).div (tr_lim N.pos N.iA) (by rw [N.n]; exact one_ne_zero)
  rw [N.n, div_one] at l
  refine l.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
  exact div_div_div_cancel_right₀ ht.ne' _ _
 refine ⟨L, fun s hs => le_of_tendsto L ?_⟩
 filter_upwards [Ioo_mem_nhdsGT hs] with t ht using N.ratio ht.1 ht.2.le

end
end Smol1
