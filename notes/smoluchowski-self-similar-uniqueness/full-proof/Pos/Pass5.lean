import Pos.Pass1
import Pos.Pass4
/-! Passage lemmas, part 5: ASCENT (first passage) and ASCENT-PEAK (second passage). -/
open MeasureTheory Set Filter Topology Real Bio.smoluchowski_self_similar_uniqueness
namespace Smol1
noncomputable section

/-- `W(p) = p (2p)^{b/(1-b)}` -/
def ps_Wf (b p : ℝ) : ℝ := p * (2 * p) ^ (b / (1 - b))
/-- `D(p) = (m + 4bn/3) Ψ_n(W(p))` -/
def ps_D (n b p : ℝ) : ℝ := (1 - b + 4 * b * n / 3) * (n * log (n / ps_Wf b p) + (1 - n) * log ((1 - n) / (1 - ps_Wf b p)))

lemma ps_Wf_pos {b p : ℝ} (p0 : 0 < p) : 0 < ps_Wf b p := mul_pos p0 (rpow_pos_of_pos (by linarith) _)

lemma ps_Wf_deriv {b p : ℝ} (b1 : b < 1) (p0 : 0 < p) : HasDerivAt (ps_Wf b) (ps_Wf b p / (p * (1 - b))) p := by
  have m0 : (1 - b) ≠ 0 := (sub_pos.2 b1).ne'
  have p2 : (2 * p) ≠ 0 := by positivity
  have h := (hasDerivAt_id p).mul (((hasDerivAt_id p).const_mul 2).rpow_const (p := b / (1 - b)) (Or.inl p2))
  refine h.congr_deriv ?_
  simp only [id, ps_Wf]
  rw [rpow_sub_one p2]
  field_simp
  ring

lemma ps_Wf_mono {b p r : ℝ} (b0 : 0 ≤ b) (b1 : b < 1) (p0 : 0 < p) (h : p ≤ r) : ps_Wf b p ≤ ps_Wf b r :=
  mul_le_mul h (rpow_le_rpow (by positivity) (by linarith) (div_nonneg b0 (by linarith))) (rpow_nonneg (by positivity) _)
    (p0.le.trans h)

/-- the value `z = n (2n)^{-b}` where `W = n` -/
lemma ps_Wf_z {n b : ℝ} (n0 : 0 < n) (b1 : b < 1) : ps_Wf b (n * (2 * n) ^ (-b)) = n := by
  have m0 : (1 - b) ≠ 0 := (sub_pos.2 b1).ne'
  have n2 : 0 < 2 * n := by linarith
  have e : 2 * (n * (2 * n) ^ (-b)) = (2 * n) ^ (1 - b) := by
    rw [rpow_sub n2, rpow_one, rpow_neg n2.le]; ring
  unfold ps_Wf
  rw [e, ← rpow_mul n2.le, show (1 - b) * (b / (1 - b)) = b by field_simp, rpow_neg n2.le]
  have := rpow_pos_of_pos n2 b
  field_simp

lemma ps_D_deriv {n b p : ℝ} (n0 : 0 < n) (n1 : n < 1) (b1 : b < 1) (p0 : 0 < p) (W1 : ps_Wf b p < 1) :
    HasDerivAt (ps_D n b) ((1 - b + 4 * b * n / 3) / (1 - b) * ((ps_Wf b p - n) / (1 - ps_Wf b p)) / p) p := by
  have m0 : (1 - b) ≠ 0 := (sub_pos.2 b1).ne'
  have W0 := ps_Wf_pos (b := b) p0
  have dW := ps_Wf_deriv b1 p0
  have l : 0 < 1 - ps_Wf b p := sub_pos.2 W1
  have na : (1 - n) ≠ 0 := (sub_pos.2 n1).ne'
  have h1 := (((hasDerivAt_const p n).div dW W0.ne').log (div_ne_zero n0.ne' W0.ne')).const_mul n
  have h2 := (((hasDerivAt_const p (1 - n)).div (dW.const_sub 1) l.ne').log (div_ne_zero na l.ne')).const_mul (1 - n)
  refine ((h1.add h2).const_mul (1 - b + 4 * b * n / 3)).congr_deriv ?_
  simp only [Pi.div_apply]
  field_simp
  ring

/-- `D / log(p/z)²` increases -/
lemma ps_ratio {n b v : ℝ} (hb : 0 ≤ b) (n0 : 0 < n) (n1 : n < 1) (b1 : b < 1) (_h : n ≤ 1) :
    let z := n * (2 * n) ^ (-b)
    z < v → ps_Wf b v < 1 → ∀ x ∈ Icc z v, ps_D n b x * (log v - log z) ^ 2 ≤ ps_D n b v * (log x - log z) ^ 2 := by
  intro z zv Wv
  have m0 : 0 < 1 - b := by linarith
  have z0 : 0 < z := mul_pos n0 (rpow_pos_of_pos (by linarith) _)
  have Wz : ps_Wf b z = n := ps_Wf_z n0 b1
  have Wge : ∀ x ∈ Icc z v, n ≤ ps_Wf b x := fun x hx => Wz ▸ ps_Wf_mono hb b1 z0 hx.1
  have Wlt : ∀ x ∈ Icc z v, ps_Wf b x < 1 := fun x hx => (ps_Wf_mono hb b1 (z0.trans_le hx.1) hx.2).trans_lt Wv
  set κ := (1 - b + 4 * b * n / 3) / (1 - b) with hκ
  have κ0 : 0 < κ := div_pos (by have := mul_nonneg hb n0.le; linarith) m0
  set dD : ℝ → ℝ := fun x => κ * ((ps_Wf b x - n) / (1 - ps_Wf b x)) / x with hdD
  have hD : ∀ x ∈ Icc z v, HasDerivAt (ps_D n b) (dD x) x := fun x hx =>
    ps_D_deriv n0 n1 b1 (z0.trans_le hx.1) (Wlt x hx)
  have zv' : z ∈ Icc z v := left_mem_Icc.2 zv.le
  have Dz : ps_D n b z = 0 := by
    have : (1 - n) / (1 - n) = 1 := div_self (sub_pos.2 n1).ne'
    simp only [ps_D, Wz, div_self n0.ne', this, log_one, mul_zero, add_zero]
  -- `D / log(p/z)²` increases
  have Γ : ∀ x ∈ Icc z v, x * dD x ≤ (κ * (1 - n) / (1 - b) * (ps_Wf b x / (1 - ps_Wf b x) ^ 2)) * (log x - log z) := by
    intro x hx
    set G := κ * (1 - n) / (1 - b) * (ps_Wf b x / (1 - ps_Wf b x) ^ 2) with hG
    set g : ℝ → ℝ := fun y => G * log y - κ * ((ps_Wf b y - n) / (1 - ps_Wf b y)) with hg
    have sub : Icc z x ⊆ Icc z v := Icc_subset_Icc_right hx.2
    have dg : ∀ y ∈ Icc z x, HasDerivAt g (G * y⁻¹ - κ * (1 - n) / (1 - b) * (ps_Wf b y / (1 - ps_Wf b y) ^ 2) * y⁻¹) y := by
      intro y hy
      have y0 := z0.trans_le hy.1
      have l : (1 - ps_Wf b y) ≠ 0 := (sub_pos.2 (Wlt y (sub hy))).ne'
      have dW := ps_Wf_deriv b1 y0
      refine (((hasDerivAt_log y0.ne').const_mul G).sub (((dW.sub_const n).div (dW.const_sub 1) l).const_mul κ)).congr_deriv ?_
      field_simp
      ring
    have mono : MonotoneOn g (Icc z x) := by
      refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc _ _) (fun y hy => (dg y hy).continuousAt.continuousWithinAt)
        (fun y hy => (dg y (interior_subset hy)).hasDerivWithinAt) (fun y hy => ?_)
      have hy' := interior_subset hy
      have y0 := z0.trans_le hy'.1
      rw [← sub_mul]
      refine mul_nonneg (sub_nonneg.2 ?_) (inv_nonneg.2 y0.le)
      have Wm := ps_Wf_mono hb b1 y0 hy'.2
      have Wy := ps_Wf_pos (b := b) y0
      have l := sub_pos.2 (Wlt x hx)
      refine mul_le_mul_of_nonneg_left ?_ (div_nonneg (mul_nonneg κ0.le (sub_nonneg.2 n1.le)) m0.le)
      exact div_le_div₀ (Wy.le.trans Wm) Wm (pow_pos l 2) (pow_le_pow_left₀ l.le (by linarith) 2)
    have := mono (left_mem_Icc.2 hx.1) (right_mem_Icc.2 hx.1) hx.1
    simp only [hg, Wz, sub_self, zero_div, mul_zero, sub_zero] at this
    have e : x * dD x = κ * ((ps_Wf b x - n) / (1 - ps_Wf b x)) := by
      have := (z0.trans_le hx.1).ne'
      simp only [hdD]; field_simp
    rw [e]; linear_combination this
  change ∀ x ∈ Icc z v, ps_D n b x * (log v - log z) ^ 2 ≤ ps_D n b v * (log x - log z) ^ 2
  set g : ℝ → ℝ := fun y => (log y - log z) * (y * dD y) - 2 * ps_D n b y with hg
  have dG : ∀ y ∈ Icc z v, HasDerivAt (fun y => y * dD y)
      (κ * (1 - n) / (1 - b) * (ps_Wf b y / (1 - ps_Wf b y) ^ 2) * y⁻¹) y := by
    intro y hy
    have y0 := z0.trans_le hy.1
    have l : (1 - ps_Wf b y) ≠ 0 := (sub_pos.2 (Wlt y hy)).ne'
    have dW := ps_Wf_deriv b1 y0
    have h := ((dW.sub_const n).div (dW.const_sub 1) l).const_mul κ
    have h' := h.congr_of_eventuallyEq (show (fun y => y * dD y) =ᶠ[𝓝 y] _ from
      Filter.eventuallyEq_of_mem (Ioi_mem_nhds y0) fun w (hw : 0 < w) => by
        have := hw.ne'
        simp only [hdD, Pi.div_apply]; field_simp)
    refine h'.congr_deriv ?_
    field_simp
    ring
  have dg : ∀ y ∈ Icc z v, HasDerivAt g
      (((log y - log z) * (κ * (1 - n) / (1 - b) * (ps_Wf b y / (1 - ps_Wf b y) ^ 2)) - y * dD y) * y⁻¹) y := by
    intro y hy
    have y0 := z0.trans_le hy.1
    refine ((((hasDerivAt_log y0.ne').sub_const (log z)).mul (dG y hy)).sub ((hD y hy).const_mul 2)).congr_deriv ?_
    field_simp
    ring
  have gnn : ∀ y ∈ Icc z v, 0 ≤ g y := by
    have mono : MonotoneOn g (Icc z v) := by
      refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc _ _) (fun y hy => (dg y hy).continuousAt.continuousWithinAt)
        (fun y hy => (dg y (interior_subset hy)).hasDerivWithinAt) (fun y hy => ?_)
      have hy' := interior_subset hy
      refine mul_nonneg (sub_nonneg.2 ?_) (inv_nonneg.2 (z0.trans_le hy'.1).le)
      linear_combination Γ y hy'
    intro y hy
    have e : g z = 0 := by simp [hg, Dz]
    exact e ▸ mono zv' hy hy.1
  intro x hx
  rcases eq_or_lt_of_le hx.1 with e | zx
  · rw [← e, Dz]; simp
  have Lx : ∀ y, z < y → 0 < log y - log z := fun y hy => sub_pos.2 (log_lt_log z0 hy)
  set g2 : ℝ → ℝ := fun y => ps_D n b y / (log y - log z) ^ 2 with hg2
  have sub : Icc x v ⊆ Icc z v := Icc_subset_Icc_left hx.1
  have d2 : ∀ y ∈ Icc x v, HasDerivAt g2 (g y / (y * (log y - log z) ^ 3)) y := by
    intro y hy
    have y0 := z0.trans_le (sub hy).1
    have L0 := Lx y (zx.trans_le hy.1)
    refine ((hD y (sub hy)).div (((hasDerivAt_log y0.ne').sub_const (log z)).pow 2) (pow_ne_zero 2 L0.ne')).congr_deriv ?_
    simp only [hg, Pi.pow_apply]
    field_simp
    ring
  have mono : MonotoneOn g2 (Icc x v) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc _ _) (fun y hy => (d2 y hy).continuousAt.continuousWithinAt)
      (fun y hy => (d2 y (interior_subset hy)).hasDerivWithinAt) (fun y hy => ?_)
    have hy' := interior_subset hy
    exact div_nonneg (gnn y (sub hy')) (mul_nonneg (z0.trans_le (sub hy').1).le (pow_nonneg (Lx y (zx.trans_le hy'.1)).le 3))
  have := mono (left_mem_Icc.2 hx.2) (right_mem_Icc.2 hx.2) hx.2
  simp only [hg2] at this
  rwa [div_le_div_iff₀ (pow_pos (Lx x zx) 2) (pow_pos (Lx v zv) 2)] at this

/-- `√(D(p)/D(v)) log(v/z) ≤ log(p/z)` -/
lemma ps_sq {a b n v d x : ℝ} (hb : 0 < b) (_hab : b < a) (_hs : a + b < 1) (n0 : 0 < n) (b1 : b < 1) :
    let z := n * (2 * n) ^ (-b)
    z < v → ps_Wf b v < 1 → 0 < ps_D n b v → x ∈ Icc z v → d = ps_D n b v → n < 1 →
    √(ps_D n b x / ps_D n b v) * (log v - log z) ≤ log x - log z := by
  intro z zv Wv d0 hx _ n1
  have z0 : 0 < z := mul_pos n0 (rpow_pos_of_pos (by linarith) _)
  have L0 : 0 < log v - log z := sub_pos.2 (log_lt_log z0 zv)
  have Lx : 0 ≤ log x - log z := sub_nonneg.2 (log_le_log z0 hx.1)
  have h1 : ps_D n b x / ps_D n b v ≤ ((log x - log z) / (log v - log z)) ^ 2 := by
    rw [div_pow, div_le_div_iff₀ d0 (pow_pos L0 2)]
    exact (ps_ratio hb.le n0 n1 b1 n1.le zv Wv x hx).trans_eq (mul_comm _ _)
  have h2 := sqrt_le_sqrt h1
  rw [sqrt_sq (div_nonneg Lx L0.le)] at h2
  exact (le_div_iff₀ L0).1 h2

set_option maxHeartbeats 400000 in
/-- ASCENT, general form: the passage from `z` to `v` with an error term of favourable sign -/
theorem ps_ascent {a b : ℝ} {φ : ℝ → ℝ} (hb : 0 < b) (hab : b < a) (hs : a + b < 1) (p : Pr a b φ)
    {v Q K C k Ip μ : ℝ} {f H : ℝ → ℝ} :
    let n := 1 - a; let r := n / (1 - b); let z := n * (2 * n) ^ (-b); let d := ps_D n b v
    let c := (1 - 1.5 * b) ^ 2; let h := C * d / c
    n ≤ v → z < v → v < 1 / 2 → ps_Wf b v < 1 → 0 < Q → Q ≤ K → 0 < C → b < 2 / 3 → 0 ≤ k →
    (∀ t, Qp a b (dens φ) t ≤ K) → (1 - r + 2.25 * b) * K < z ^ r →
    (∀ x ∈ Icc z v, 1 - r + 2.25 * b * (1 - ps_Wf b x) ≤ C + k * f x ∧ C + k * f x ≤ 1 - r + 2.25 * b) →
    H z = 0 → (∀ x ∈ Icc z v, HasDerivAt H (f x * exp (-(C / c * ps_D n b x)) *
      ((1 - b + 4 * b * n / 3) / (1 - b) * ((ps_Wf b x - n) / (1 - ps_Wf b x)) / x)) x) →
    (∀ x ∈ Icc z v, H x ≤ Ip) →
    (∀ q0 q1, Q ≤ q1 → q1 ≤ q0 → q0 ≤ K → k * (H v * q1 + Ip * (q0 - q1)) ≤ 0) →
    0 ≤ ∫ s in (0:ℝ)..1, (√s - μ) * exp (-(h * s)) →
    (K - Q) * (c + C ^ 2 * d ^ 2 / (12 * c)) < d * (exp (r * (μ * log v + (1 - μ) * log z)) - C * (K + Q) / 2) →
    ∀ t, v ≤ Pp a b (dens φ) t → Qp a b (dens φ) t ≤ Q := by
  intro n r z d c h nv zv v2 Wv Q0 QK C0 b23 k0 hK pos hf Hz hH HI herr hμ num t1 ht1
  by_contra hq
  push Not at hq
  have a0 : 0 < a := hb.trans hab
  have n0 : 0 < n := by simp only [n]; linarith
  have n1 : n < 1 := by simp only [n]; linarith
  have b1 : b < 1 := by linarith
  have m0 : 0 < 1 - b := by linarith
  have z0 : 0 < z := mul_pos n0 (rpow_pos_of_pos (by linarith) _)
  have c0 : 0 < c := by
    have : (1 - 1.5 * b) ≠ 0 := by intro e; linarith
    exact lt_of_le_of_ne (sq_nonneg _) (pow_ne_zero 2 this).symm
  have r0 : 0 < r := div_pos n0 m0
  have r1 : r ≤ 1 := (div_le_one m0).2 (by simp only [n]; linarith)
  have Wz : ps_Wf b z = n := ps_Wf_z n0 b1
  have Wge : ∀ x ∈ Icc z v, n ≤ ps_Wf b x := fun x hx => Wz ▸ ps_Wf_mono hb.le b1 z0 hx.1
  have Wlt : ∀ x ∈ Icc z v, ps_Wf b x < 1 := fun x hx => (ps_Wf_mono hb.le b1 (z0.trans_le hx.1) hx.2).trans_lt Wv
  set κ := (1 - b + 4 * b * n / 3) / (1 - b) with hκ
  have κ0 : 0 < κ := div_pos (by have := mul_pos hb n0; linarith) m0
  set dD : ℝ → ℝ := fun x => κ * ((ps_Wf b x - n) / (1 - ps_Wf b x)) / x with hdD
  have hD : ∀ x ∈ Icc z v, HasDerivAt (ps_D n b) (dD x) x := fun x hx =>
    ps_D_deriv n0 n1 b1 (z0.trans_le hx.1) (Wlt x hx)
  have dD0 : ∀ x ∈ Icc z v, 0 ≤ dD x := fun x hx =>
    div_nonneg (mul_nonneg κ0.le (div_nonneg (sub_nonneg.2 (Wge x hx)) (sub_nonneg.2 (Wlt x hx).le))) (z0.trans_le hx.1).le
  have zv' : z ∈ Icc z v := left_mem_Icc.2 zv.le
  have vv : v ∈ Icc z v := right_mem_Icc.2 zv.le
  have Dz : ps_D n b z = 0 := by
    have : (1 - n) / (1 - n) = 1 := div_self (sub_pos.2 n1).ne'
    simp only [ps_D, Wz, div_self n0.ne', this, log_one, mul_zero, add_zero]
  have Dcont : ContinuousOn (ps_D n b) (Icc z v) := fun x hx => (hD x hx).continuousAt.continuousWithinAt
  have Wcont : ContinuousOn (ps_Wf b) (Icc z v) := fun x hx =>
    (ps_Wf_deriv b1 (z0.trans_le hx.1)).continuousAt.continuousWithinAt
  have dcont : ContinuousOn dD (Icc z v) :=
    (continuousOn_const.mul ((Wcont.sub continuousOn_const).div (continuousOn_const.sub Wcont)
      fun x hx => (sub_pos.2 (Wlt x hx)).ne')).div continuousOn_id fun x hx => (z0.trans_le hx.1).ne'
  have Dmono : MonotoneOn (ps_D n b) (Icc z v) := monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc _ _) Dcont
    (fun x hx => (hD x (interior_subset hx)).hasDerivWithinAt) (fun x hx => dD0 x (interior_subset hx))
  have Dnn : ∀ x ∈ Icc z v, 0 ≤ ps_D n b x := fun x hx => Dz ▸ Dmono zv' hx hx.1
  have ratio : ∀ x ∈ Icc z v, ps_D n b x * (log v - log z) ^ 2 ≤ d * (log x - log z) ^ 2 :=
    ps_ratio hb.le n0 n1 b1 (by simp only [n]; linarith [hb]) zv Wv
  -- the integral `J`
  set A := exp (r * (μ * log v + (1 - μ) * log z)) with hA
  set E : ℝ → ℝ := fun y => exp (-(C / c * y)) with hE
  set F : ℝ → ℝ := fun x => E (ps_D n b x) * x ^ r * dD x with hF
  have Econt : Continuous E := by simp only [hE]; fun_prop
  have Fcont : ContinuousOn F (Icc z v) := ((Econt.comp_continuousOn Dcont).mul
    (continuousOn_id.rpow_const fun x hx => Or.inl (z0.trans_le hx.1).ne')).mul dcont
  set J : ℝ → ℝ := fun x => ∫ y in z..x, F y with hJ
  obtain ⟨z', z'0, z'z, v', vv', Wv', cont⟩ : ∃ z', 0 < z' ∧ z' < z ∧ ∃ v', v < v' ∧ ps_Wf b v' < 1 ∧
      ContinuousOn F (Ioo z' v') := by
    have ev : ∀ᶠ x in 𝓝 v, ps_Wf b x < 1 := (ps_Wf_deriv b1 (z0.trans zv)).continuousAt.eventually (gt_mem_nhds Wv)
    obtain ⟨v', h1, h2⟩ := ((ev.filter_mono nhdsWithin_le_nhds).and (self_mem_nhdsWithin : Ioi v ∈ 𝓝[>] v)).exists
    refine ⟨z / 2, half_pos z0, half_lt_self z0, v', h2, h1, fun x hx => ?_⟩
    have x0 : 0 < x := (half_pos z0).trans hx.1
    have W1 : ps_Wf b x < 1 := (ps_Wf_mono hb.le b1 x0 hx.2.le).trans_lt h1
    have c1 := (ps_Wf_deriv b1 x0).continuousAt
    have c2 := (ps_D_deriv n0 n1 b1 x0 W1).continuousAt
    have c3 : ContinuousAt dD x := (continuousAt_const.mul ((c1.sub continuousAt_const).div (continuousAt_const.sub c1)
      (sub_pos.2 W1).ne')).div continuousAt_id x0.ne'
    exact (((Econt.continuousAt.comp c2).mul (continuousAt_id.rpow_const (Or.inl x0.ne'))).mul c3).continuousWithinAt
  have dJ : ∀ x ∈ Icc z v, HasDerivAt J (F x) x := by
    intro x hx
    have m : x ∈ Ioo z' v' := ⟨z'z.trans_le hx.1, hx.2.trans_lt vv'⟩
    exact intervalIntegral.integral_hasDerivAt_right
      ((Fcont.mono (by rw [uIcc_of_le hx.1]; exact Icc_subset_Icc_right hx.2)).intervalIntegrable)
      (cont.stronglyMeasurableAtFilter isOpen_Ioo x m) (cont.continuousAt (isOpen_Ioo.mem_nhds m))
  have d0 : 0 < d := by
    have h1 : 0 ≤ d := Dnn v vv
    rcases eq_or_lt_of_le h1 with e | e
    swap
    · exact e
    rw [← e, zero_mul] at num
    have : 0 ≤ (K - Q) * (c + C ^ 2 * 0 ^ 2 / (12 * c)) := mul_nonneg (sub_nonneg.2 QK) (by simp [c0.le])
    linarith
  have h0 : 0 < h := div_pos (mul_pos C0 d0) c0
  have Jv : A * (c / C * (1 - exp (-h))) ≤ J v := by
    set L := log v - log z with hL
    have L0 : 0 < L := sub_pos.2 (log_lt_log z0 zv)
    set ψ : ℝ → ℝ := fun y => E y * (1 + r * L * (√(y / d) - μ)) with hψ
    have ψc : Continuous ψ := by simp only [hψ]; fun_prop
    have sub : ∫ x in z..v, (ψ ∘ ps_D n b) x * dD x = ∫ y in (0:ℝ)..d, ψ y := by
      have := intervalIntegral.integral_comp_mul_deriv' (a := z) (b := v) (f := ps_D n b) (f' := dD) (g := ψ)
        (fun x hx => hD x (by rwa [uIcc_of_le zv.le] at hx)) (by rwa [uIcc_of_le zv.le]) ψc.continuousOn
      rwa [Dz] at this
    have le : A * (∫ y in (0:ℝ)..d, ψ y) ≤ J v := by
      rw [← sub, ← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_mono_on zv.le ?_ (Fcont.intervalIntegrable_of_Icc zv.le) fun x hx => ?_
      · exact (continuousOn_const.mul ((ψc.comp_continuousOn Dcont).mul dcont)).intervalIntegrable_of_Icc zv.le
      have x0 := z0.trans_le hx.1
      have Lx : 0 ≤ log x - log z := sub_nonneg.2 (log_le_log z0 hx.1)
      have sq : √(ps_D n b x / d) * L ≤ log x - log z := by
        have h1 : ps_D n b x / d ≤ ((log x - log z) / L) ^ 2 := by
          rw [div_pow, div_le_div_iff₀ d0 (pow_pos L0 2)]
          linear_combination ratio x hx
        have h2 := sqrt_le_sqrt h1
        rw [sqrt_sq (div_nonneg Lx L0.le)] at h2
        exact (le_div_iff₀ L0).1 h2
      have key : A * (1 + r * L * (√(ps_D n b x / d) - μ)) ≤ x ^ r := by
        have e1 : A * exp (r * L * (√(ps_D n b x / d) - μ)) = exp (r * log z + r * (√(ps_D n b x / d) * L)) := by
          rw [hA, ← exp_add, hL]; ring_nf
        have e2 : r * L * (√(ps_D n b x / d) - μ) + 1 ≤ exp (r * L * (√(ps_D n b x / d) - μ)) := add_one_le_exp _
        rw [add_comm] at e2
        refine (mul_le_mul_of_nonneg_left e2 (exp_pos _).le).trans (e1.trans_le ?_)
        rw [rpow_def_of_pos x0]
        refine exp_le_exp.2 ?_
        have := mul_le_mul_of_nonneg_left sq r0.le
        linear_combination this
      have := mul_le_mul_of_nonneg_left key (mul_nonneg (exp_pos (-(C / c * ps_D n b x))).le (dD0 x hx))
      simp only [Function.comp_apply, hψ, hE, hF]
      linear_combination this
    refine le_trans (mul_le_mul_of_nonneg_left ?_ (exp_pos _).le) le
    have i1 : IntervalIntegrable E volume 0 d := Econt.intervalIntegrable _ _
    have i2 : IntervalIntegrable (fun y => r * L * (E y * (√(y / d) - μ))) volume 0 d :=
      (by simp only [hE]; fun_prop : Continuous fun y => r * L * (E y * (√(y / d) - μ))).intervalIntegrable _ _
    have split : ∫ y in (0:ℝ)..d, ψ y = (∫ y in (0:ℝ)..d, E y) + r * L * ∫ y in (0:ℝ)..d, E y * (√(y / d) - μ) := by
      rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_add i1 i2]
      exact intervalIntegral.integral_congr fun y _ => by simp only [hψ]; ring
    have v1 : ∫ y in (0:ℝ)..d, E y = c / C * (1 - exp (-h)) := by
      have dE : ∀ y, HasDerivAt (fun y => -(c / C) * E y) (E y) y := fun y => by
        refine ((((hasDerivAt_id y).const_mul (C / c)).neg.exp).const_mul (-(c / C))).congr_deriv ?_
        simp only [hE, id, Pi.neg_apply]; field_simp
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun y _ => dE y) i1]
      have : C / c * d = h := by simp only [h]; ring
      simp only [hE, this, mul_zero, neg_zero, exp_zero]; ring
    have v2 : 0 ≤ ∫ y in (0:ℝ)..d, E y * (√(y / d) - μ) := by
      have := intervalIntegral.integral_comp_mul_left (a := 0) (b := 1) (fun y => E y * (√(y / d) - μ)) d0.ne'
      rw [mul_zero, mul_one, smul_eq_mul] at this
      have e : ∫ s in (0:ℝ)..1, E (d * s) * (√(d * s / d) - μ) = ∫ s in (0:ℝ)..1, (√s - μ) * exp (-(h * s)) := by
        refine intervalIntegral.integral_congr fun s _ => ?_
        have : C / c * (d * s) = h * s := by simp only [h]; ring
        simp only [hE, this, mul_div_cancel_left₀ s d0.ne']; ring
      rw [e] at this
      have h2 := this ▸ hμ
      exact nonneg_of_mul_nonneg_right h2 (inv_pos.2 d0)
    rw [split, v1]
    linarith [mul_nonneg (mul_pos r0 L0).le v2]
  -- the passage
  obtain ⟨cP, lim⟩ := ps_left hb hab hs p
  obtain ⟨s0, s0t, Ps0⟩ := lim z z0 t1
  obtain ⟨t0, t01, Pt0, above⟩ := ps_last cP (t := t1) (c := z) (zv.le.trans ht1) ⟨s0, s0t, Ps0⟩
  obtain ⟨τ, mτ, Pτ, below⟩ := ps_first cP (M := v) t01 (Pt0.le.trans zv.le) ht1
  have inI : ∀ t ∈ Icc t0 τ, Pp a b (dens φ) t ∈ Icc z v := fun t ht =>
    ⟨above t ⟨ht.1, ht.2.trans mτ.2⟩, below t ht⟩
  set q := Qp a b (dens φ) with hqd
  set q' : ℝ → ℝ := fun t => q t * (n - sl b (dens φ) t) with hq'
  have dq : ∀ t, HasDerivAt q (q' t) t := fun t => (PQ_deriv hb hab hs p t).2.1
  have wge : ∀ t, z ≤ Pp a b (dens φ) t → Pp a b (dens φ) t ≤ v → ps_Wf b (Pp a b (dens φ) t) ≤ sl b (dens φ) t ∧
      n ≤ sl b (dens φ) t := fun t h1 h2 =>
    ⟨(adm hb hab hs p t).Pw, (Wge _ ⟨h1, h2⟩).trans (adm hb hab hs p t).Pw⟩
  have q0 : ∀ t, 0 < q t := fun t => (adm hb hab hs p t).Q0
  have qanti : AntitoneOn q (Icc t0 t1) := by
    have key : ∀ t ∈ Icc t0 t1, q' t ≤ 0 := by
      intro t ht
      have h1 := above t ht
      have : n ≤ sl b (dens φ) t := by
        have h2 : n ≤ ps_Wf b (Pp a b (dens φ) t) := Wz ▸ ps_Wf_mono hb.le b1 z0 h1
        exact h2.trans (adm hb hab hs p t).Pw
      exact mul_nonpos_of_nonneg_of_nonpos (q0 t).le (sub_nonpos.2 this)
    exact antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc _ _) (fun t _ => (dq t).continuousAt.continuousWithinAt)
      (fun t _ => (dq t).hasDerivWithinAt) (fun t ht => key t (interior_subset ht))
  have qτ : Q < q τ := hq.trans_le (qanti mτ (right_mem_Icc.2 t01) mτ.2)
  have qmono : q τ ≤ q t0 := qanti (left_mem_Icc.2 t01) mτ mτ.1
  have R := ps_rev (P := Pp a b (dens φ)) (q := q) (P' := fun t => Pp a b (dens φ) t * (1 - sl a (dens φ) t - b)) (q' := q')
    (D := ps_D n b) (dD := dD) (A := fun x => x ^ r) (f := f) (J := J) (H := H) (t0 := t0) (t1 := τ) (z := z) (v := v)
    (c := c) (C := C) (k := k) (Ip := Ip) mτ.1 c0 k0
    (fun t ht => ⟨(PQ_deriv hb hab hs p t).1, inI t ht⟩)
    (fun t ht => ⟨dq t, mul_nonpos_of_nonneg_of_nonpos (q0 t).le
      (sub_nonpos.2 (wge t (inI t ht).1 (inI t ht).2).2)⟩)
    hD dJ hH HI (by
      intro t ht
      have Px := inI t ht
      set x := Pp a b (dens φ) t with hx
      have x0 : 0 < x := z0.trans_le Px.1
      have Ad := adm hb hab hs p t
      obtain ⟨Ww, nw⟩ := wge t Px.1 Px.2
      set u := sl a (dens φ) t with hu
      set w := sl b (dens φ) t with hw
      have w1 : w < 1 := lt_of_le_of_lt Ad.wu Ad.u1
      have hfx := hf x Px
      set W := ps_Wf b x with hW
      have nW : n ≤ W := Wge x Px
      have W1 : W < 1 := Wlt x Px
      have qK : q t ≤ K := hK t
      have qp := q0 t
      have zr : z ^ r ≤ x ^ r := rpow_le_rpow z0.le Px.1 r0.le
      set α := 1 - r with hα
      have α0 : 0 ≤ α := by simp only [α]; linarith
      have B0 : 0 < 1 - W := sub_pos.2 W1
      have δB : (α + 2.25 * b) * q t < x ^ r :=
        lt_of_le_of_lt (mul_le_mul_of_nonneg_left qK (by linarith)) (pos.trans_le zr)
      have rhs : c * (-q' t) = c * (q t * (w - n)) := by simp only [hq']; rw [← hw]; ring
      have lhs : dD x * (x * (1 - u - b)) = κ * ((W - n) / (1 - W)) * (1 - u - b) := by
        simp only [hdD]; rw [← hW]; field_simp
      rw [rhs, lhs]
      have main0 : 0 ≤ c * (q t * (w - n)) := mul_nonneg c0.le (mul_nonneg qp.le (sub_nonneg.2 nw))
      have coef : x ^ r - C * q t - k * f x * q t = x ^ r - (C + k * f x) * q t := by ring
      rw [coef]
      have X0 : 0 ≤ (W - n) / (1 - W) := div_nonneg (sub_nonneg.2 nW) B0.le
      by_cases hg : 1 - u - b ≤ 0
      · refine le_trans (mul_nonpos_of_nonneg_of_nonpos ?_ (mul_nonpos_of_nonneg_of_nonpos (mul_nonneg κ0.le X0) hg)) main0
        have := mul_le_mul_of_nonneg_right hfx.2 qp.le
        linear_combination this + δB.le
      push Not at hg
      set g := 1 - u with hgd
      set l := 1 - w with hld
      have l0 : 0 < l := sub_pos.2 w1
      set R := g / l with hR
      obtain ⟨R0, R1, hR2⟩ := ps_R hb hab hs p t
      change 0 ≤ R at R0
      change R * x ^ r ≤ q t * (1 + α * R) at hR2
      set δ := x ^ r - α * q t with hδ
      have δ0 : 0 < δ := by
        have := mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ 2.25) hb.le) qp.le
        simp only [δ]; linear_combination δB + this
      have Rle : R ≤ q t / δ := (le_div_iff₀ δ0).2 (by simp only [δ]; linear_combination hR2)
      -- WEIGHTED-CROSSING
      have cross : W + b * W ^ 2 / (3 * (1 - b)) ≤ w := by
        have h1 := ps_cross hb hab hs p t
        change x * (2 * x / (1 - w / 3)) ^ (b / (1 - b)) ≤ w at h1
        have l3 : 0 < 1 - w / 3 := by linarith
        have e : x * (2 * x / (1 - w / 3)) ^ (b / (1 - b)) = W * (1 - w / 3) ^ (-(b / (1 - b))) := by
          rw [div_rpow (by positivity) l3.le, rpow_neg l3.le, hW, ps_Wf]; ring
        have bm : 0 ≤ b / (1 - b) := div_nonneg hb.le m0.le
        have t1 : 1 + b / (1 - b) * (w / 3) ≤ (1 - w / 3) ^ (-(b / (1 - b))) := by
          rw [rpow_def_of_pos l3]
          refine le_trans ?_ (add_one_le_exp _)
          have := mul_le_mul_of_nonneg_left (log_le_sub_one_of_pos l3) bm
          linear_combination this
        have W0 : 0 < W := n0.trans_le nW
        have h2 := (mul_le_mul_of_nonneg_left t1 W0.le).trans (e ▸ h1)
        have h3 := mul_le_mul_of_nonneg_left Ww (mul_nonneg (mul_nonneg bm W0.le) (by norm_num : (0:ℝ) ≤ 1/3))
        have e2 : b * W ^ 2 / (3 * (1 - b)) = b / (1 - b) * W * (1 / 3) * W := by field_simp
        rw [e2]; linear_combination h2 + h3
      have κX : κ * ((W - n) / (1 - W)) ≤ (w - n) / (1 - w) := by
        have tang : (W - n) / (1 - W) + (1 - n) / (1 - W) ^ 2 * (w - W) ≤ (w - n) / (1 - w) := by
          have e : (w - n) / (1 - w) - ((W - n) / (1 - W) + (1 - n) / (1 - W) ^ 2 * (w - W))
              = (1 - n) * (w - W) ^ 2 / ((1 - W) ^ 2 * (1 - w)) := by
            have : (1 - w) ≠ 0 := l0.ne'
            field_simp
            ring
          have : 0 ≤ (1 - n) * (w - W) ^ 2 / ((1 - W) ^ 2 * (1 - w)) :=
            div_nonneg (mul_nonneg (sub_nonneg.2 n1.le) (sq_nonneg _)) (mul_nonneg (sq_nonneg _) l0.le)
          linarith
        refine le_trans ?_ tang
        have sq : 4 * n * ((W - n) * (1 - W)) ≤ (1 - n) * W ^ 2 := by
          have h1 : 4 * n * ((W - n) * (1 - W)) ≤ (1 - n) ^ 2 * W ^ 2 := by
            have := sq_nonneg ((1 + n) * W - 2 * n)
            linear_combination this
          have h2 : (1 - n) ^ 2 ≤ 1 - n := pow_le_of_le_one (sub_nonneg.2 n1.le) (by linarith) two_ne_zero
          exact h1.trans (mul_le_mul_of_nonneg_right h2 (sq_nonneg _))
        have step : 4 * b * n / (3 * (1 - b)) * ((W - n) / (1 - W)) ≤ (1 - n) / (1 - W) ^ 2 * (w - W) := by
          have h1 : (1 - n) / (1 - W) ^ 2 * (b * W ^ 2 / (3 * (1 - b))) ≤ (1 - n) / (1 - W) ^ 2 * (w - W) :=
            mul_le_mul_of_nonneg_left (by linarith) (div_nonneg (sub_nonneg.2 n1.le) (sq_nonneg _))
          refine le_trans ?_ h1
          have e1 : 4 * b * n / (3 * (1 - b)) * ((W - n) / (1 - W))
              = (4 * n * ((W - n) * (1 - W))) * (b / (3 * (1 - b) * (1 - W) ^ 2)) := by
            have := B0.ne'; field_simp
          have e2 : (1 - n) / (1 - W) ^ 2 * (b * W ^ 2 / (3 * (1 - b)))
              = ((1 - n) * W ^ 2) * (b / (3 * (1 - b) * (1 - W) ^ 2)) := by
            have := B0.ne'; field_simp
          rw [e1, e2]
          exact mul_le_mul_of_nonneg_right sq (div_nonneg hb.le (by positivity))
        have eκ : κ * ((W - n) / (1 - W)) = (W - n) / (1 - W) + 4 * b * n / (3 * (1 - b)) * ((W - n) / (1 - W)) := by
          have := m0.ne'
          simp only [κ]; field_simp; try ring
        rw [eκ]; linarith
      have egb : 1 - u - b = l * R - b := by simp only [R]; rw [← hgd]; field_simp
      have lW : l ≤ 1 - W := by simp only [l]; linarith
      have s1 : κ * ((W - n) / (1 - W)) * (1 - u - b) ≤ (w - n) * (q t / δ - b / (1 - W)) := by
        have h1 := mul_le_mul_of_nonneg_right κX hg.le
        have e : (w - n) / (1 - w) * (1 - u - b) = (w - n) * (R - b / l) := by
          rw [egb, ← hld]; field_simp
        rw [e] at h1
        exact h1.trans (mul_le_mul_of_nonneg_left (sub_le_sub Rle (div_le_div_of_nonneg_left hb.le l0 lW))
          (sub_nonneg.2 nw))
      have P0' : 0 ≤ κ * ((W - n) / (1 - W)) * (1 - u - b) := mul_nonneg (mul_nonneg κ0.le X0) hg.le
      set δ' := δ - 2.25 * b * (1 - W) * q t with hδ'
      have coefle : x ^ r - (C + k * f x) * q t ≤ δ' := by
        have := mul_le_mul_of_nonneg_right hfx.1 qp.le
        simp only [δ', δ]; linear_combination this
      have δ'0 : 0 ≤ δ' := by
        have h1 : 2.25 * b * (1 - W) * q t ≤ 2.25 * b * q t := by
          have W0 : 0 ≤ W := n0.le.trans nW
          exact mul_le_mul_of_nonneg_right (mul_le_of_le_one_right (by positivity) (by linarith)) qp.le
        simp only [δ', δ]; linear_combination h1 + δB.le
      have square : δ' * (q t / δ - b / (1 - W)) ≤ c * q t := by
        have e : c * q t - δ' * (q t / δ - b / (1 - W)) = b * (δ - 1.5 * (1 - W) * q t) ^ 2 / ((1 - W) * δ) := by
          have := δ0.ne'; have := B0.ne'
          simp only [δ', c]; field_simp; ring
        have : 0 ≤ b * (δ - 1.5 * (1 - W) * q t) ^ 2 / ((1 - W) * δ) :=
          div_nonneg (mul_nonneg hb.le (sq_nonneg _)) (mul_nonneg B0.le δ0.le)
        linarith
      calc (x ^ r - (C + k * f x) * q t) * (κ * ((W - n) / (1 - W)) * (1 - u - b))
          ≤ δ' * ((w - n) * (q t / δ - b / (1 - W))) := mul_le_mul coefle s1 P0' δ'0
        _ = (w - n) * (δ' * (q t / δ - b / (1 - W))) := by ring
        _ ≤ (w - n) * (c * q t) := mul_le_mul_of_nonneg_left square (sub_nonneg.2 nw)
        _ = c * (q t * (w - n)) := by ring)
  have J0 : J z = 0 := intervalIntegral.integral_same
  rw [Pt0, Pτ, Dz, Hz, J0] at R
  have eD : exp (-(C / c * ps_D n b v)) = exp (-h) := by
    congr 1; simp only [h, d]; ring
  rw [eD, mul_zero, neg_zero, exp_zero] at R
  have err := herr (q t0) (q τ) qτ.le qmono (hK t0)
  have Jle : J v ≤ c * (K - Q * exp (-h)) := by
    have h1 := mul_le_mul_of_nonneg_left (hK t0) c0.le
    have h2 := mul_le_mul_of_nonneg_left qτ.le (mul_nonneg c0.le (exp_pos (-h)).le)
    linear_combination R + err + h1 + h2
  have final : A * (1 - exp (-h)) ≤ C * (K - Q * exp (-h)) := by
    have := mul_le_mul_of_nonneg_left (Jv.trans Jle) (div_nonneg C0.le c0.le)
    have e1 : C / c * (A * (c / C * (1 - exp (-h)))) = A * (1 - exp (-h)) := by field_simp
    have e2 : C / c * (c * (K - Q * exp (-h))) = C * (K - Q * exp (-h)) := by field_simp
    rwa [e1, e2] at this
  have := ps_four d0 C0 c0 rfl QK final
  linarith
end
end Smol1
