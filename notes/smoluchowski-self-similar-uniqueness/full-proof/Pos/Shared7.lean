import Pos.Pass7
import Pos.S15Ia
/-! Two facts of Part II used by every row of Parts V to VII, in the paper's sharp form:
the ceiling `Q ≤ .429 + .42 (.10 - n)` for `.07 ≤ n ≤ .10` (PAPER.md 464), WEIGHTED-CROSSING `w ≥ W (1 + bW/(3m))`
(PAPER.md 455-462), and ASCENT-PEAK with the lower bound on `w` as a hypothesis, so that `μ = 1.65 b` is available. -/
open MeasureTheory Set Filter Topology Real Bio.smoluchowski_self_similar_uniqueness
namespace Smol1
noncomputable section

/-- PAPER.md 464, 6463: `Q ≤ .471 - .42 n` -/
theorem ps_K90 {a b : ℝ} {φ : ℝ → ℝ} (hb : 0 < b) (hab : b < a) (hs : a + b < 1) (p : Pr a b φ)
    (n0 : 0.07 ≤ 1 - a) (n1 : 1 - a ≤ 0.10) (t : ℝ) :
    Qp a b (dens φ) t ≤ 0.429 + 0.42 * (0.10 - (1 - a)) := by
  refine (ceil_tan hb hab hs p (c0 := 442/225) (c1 := 19/45) (by norm_num) (by norm_num) (fun v v0 => tan45 v0) t).trans ?_
  have e1 : Kt (442/225) (19/45) 0.9 ≤ 0.429 := by
    refine Kt_check 9 1 10 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num)
  have e2 : Kt (442/225) (19/45) 0.93 ≤ 0.4416 := by
    refine Kt_check 93 7 100 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num)
  have h := si_chord (si_Kt_conv (c0 := 442/225) (c1 := 19/45) (by norm_num) (by norm_num)) (x := a)
    (x1 := 0.9) (x2 := 0.93) ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩
    (by linarith) (by linarith) (by norm_num) e1 e2
  refine h.trans_eq ?_
  ring

/-- WEIGHTED-CROSSING -/
theorem ps_crossW {a b : ℝ} {φ : ℝ → ℝ} (hb : 0 < b) (hab : b < a) (hs : a + b < 1) (p : Pr a b φ) (t : ℝ) :
    ps_Wf b (Pp a b (dens φ) t) * (1 + b / (1 - b) * ps_Wf b (Pp a b (dens φ) t) / 3) ≤ sl b (dens φ) t := by
  have c := ps_cross hb hab hs p t
  have A := adm hb hab hs p t
  generalize Pp a b (dens φ) t = P at *
  generalize sl b (dens φ) t = w at *
  simp only at c
  have P0 := A.P0
  have w0 := A.w0
  have w1 : w < 1 := lt_of_le_of_lt A.wu A.u1
  have m0 : 0 < 1 - b := by linarith
  have be : 0 ≤ b / (1 - b) := div_nonneg hb.le m0.le
  have y0 : 0 < 1 - w / 3 := by linarith
  have W0 := ps_Wf_pos (b := b) P0
  have Pw : ps_Wf b P ≤ w := A.Pw
  have key : 1 + b / (1 - b) * ps_Wf b P / 3 ≤ ((1 - w / 3) ^ (b / (1 - b)))⁻¹ := by
    rw [← rpow_neg y0.le, rpow_def_of_pos y0]
    have h1 := add_one_le_exp (log (1 - w / 3) * -(b / (1 - b)))
    have h2 := mul_le_mul_of_nonneg_left (log_le_sub_one_of_pos y0) be
    have h3 := mul_le_mul_of_nonneg_left Pw be
    linarith only [h1, h2, h3]
  refine (mul_le_mul_of_nonneg_left key W0.le).trans (le_trans (le_of_eq ?_) c)
  rw [div_rpow (by linarith) y0.le, ps_Wf]
  ring

/-- the same from a level `v`: `w ≥ W(v) (1 + b W(v)/(3m))` on `P ≥ v` -/
theorem ps_crossW_ge {a b v : ℝ} {φ : ℝ → ℝ} (hb : 0 < b) (hab : b < a) (hs : a + b < 1) (p : Pr a b φ) (v0 : 0 < v)
    (t : ℝ) (h : v ≤ Pp a b (dens φ) t) :
    ps_Wf b v * (1 + b / (1 - b) * ps_Wf b v / 3) ≤ sl b (dens φ) t := by
  have m := ps_Wf_mono hb.le (by linarith : b < 1) v0 h
  have W0 := (ps_Wf_pos (b := b) v0).le
  have be : 0 ≤ b / (1 - b) := div_nonneg hb.le (by linarith)
  have i := mul_le_mul_of_nonneg_left m be
  refine (mul_le_mul m (by linarith only [i]) ?_ (W0.trans m)).trans (ps_crossW hb hab hs p t)
  have := mul_nonneg be W0
  linarith

theorem ps_peak_w {a b : ℝ} {φ : ℝ → ℝ} (hb : 0 < b) (hab : b < a) (hs : a + b < 1) (p : Pr a b φ)
    {v M P1 P2 ρ μ T α Q w1 e1 loss : ℝ} :
    let n := 1 - a; let r := n / (1 - b)
    0 < v → v ≤ P1 → P1 < P2 → P2 < 1 → v ≤ M → M < 1 → 0 < Q → 0 ≤ ρ → n ≤ v - ρ →
    w1 < 1 → (∀ t, v ≤ Pp a b (dens φ) t → w1 ≤ sl b (dens φ) t) → 1 - w1 / 3 ≤ 2 * P1 → b / (1 - b) ≤ e1 → P1 * (1 - (2 * v / (1 - w1 / 3)) ^ e1) ≤ ρ →
    0 < μ → μ ≤ b / (1 - w1) → 0 < T → 0 < α → 0 < T - α * Q → μ * T / (1 + α * μ) ≤ Q →
    (∀ x ∈ Icc 0 Q, T - α * x ≤ v ^ r - (1 - r) * x) →
    ρ * (P2 - v) / (v * (1 - P2) ^ 2) ≤ loss →
    (∀ t, v ≤ Pp a b (dens φ) t → Qp a b (dens φ) t ≤ Q) →
    1 / α * log (T / ((1 + α * μ) * (T - α * Q))) - μ * log (Q * (1 + α * μ) / (μ * T))
      < (1 - n) * log ((1 - v) / (1 - M)) - n * log (M / v) - loss →
    ∀ t, Pp a b (dens φ) t < M := by
  intro n r v0 vP1 P12 P21 vM M1 Q0 ρ0 nvρ w11 w1W hP1 he1 hρ μ0 hμ T0 α0 TαQ qsQ hT hloss hQ num t1
  by_contra hcon
  push Not at hcon
  have a0 : 0 < a := hb.trans hab
  have n0 : 0 < n := by simp only [n]; linarith
  have n1 : n < 1 := by simp only [n]; linarith
  have m0 : 0 < 1 - b := by linarith
  -- the potential in `P`
  set σ : ℝ → ℝ := fun x => ρ * max 0 (min 1 ((P2 - x) / (P2 - P1))) with hσ
  have σ0 : ∀ x, 0 ≤ σ x := fun x => mul_nonneg ρ0 (le_max_left _ _)
  have σρ : ∀ x, σ x ≤ ρ := fun x => mul_le_of_le_one_right ρ0 (max_le zero_le_one (min_le_left _ _))
  have σc : Continuous σ := by simp only [hσ]; fun_prop
  set lam : ℝ → ℝ := fun x => (x - σ x - n) / ((1 - (x - σ x)) * x) with hlam
  have den : ∀ x ∈ Ioo (0:ℝ) 1, (1 - (x - σ x)) * x ≠ 0 := fun x hx =>
    (mul_pos (by linarith [σ0 x, hx.2]) hx.1).ne'
  have lamc : ContinuousOn lam (Ioo 0 1) :=
    ((continuousOn_id.sub σc.continuousOn).sub continuousOn_const).div
      ((continuousOn_const.sub (continuousOn_id.sub σc.continuousOn)).mul continuousOn_id) den
  have sub1 : ∀ x y : ℝ, 0 < x → x ≤ y → y < 1 → uIcc x y ⊆ Ioo 0 1 := fun x y x0 xy y1 => by
    rw [uIcc_of_le xy]; exact fun z hz => ⟨x0.trans_le hz.1, hz.2.trans_lt y1⟩
  set Λ : ℝ → ℝ := fun x => ∫ y in v..x, lam y with hΛ
  have dΛ : ∀ x ∈ Icc v M, HasDerivAt Λ (lam x) x := by
    intro x hx
    have m : x ∈ Ioo (0:ℝ) 1 := ⟨v0.trans_le hx.1, hx.2.trans_lt M1⟩
    exact intervalIntegral.integral_hasDerivAt_right
      ((lamc.mono (sub1 v x v0 hx.1 m.2)).intervalIntegrable)
      (lamc.stronglyMeasurableAtFilter isOpen_Ioo x m) (lamc.continuousAt (isOpen_Ioo.mem_nhds m))
  -- the potential in `q`
  set qs := μ * T / (1 + α * μ) with hqs
  have d1 : 0 < 1 + α * μ := by have := mul_pos α0 μ0; linarith
  have qs0 : 0 < qs := div_pos (mul_pos μ0 T0) d1
  set k : ℝ → ℝ := fun y => max (1 / (T - α * y) - μ / y) 0 with hk
  set R := T / α with hR
  have inR : ∀ y, y < R → 0 < T - α * y := fun y hy => by
    have := (lt_div_iff₀ α0).1 hy; linarith
  have QR : Q < R := (lt_div_iff₀ α0).2 (by linarith)
  have kc : ContinuousOn k (Ioo 0 R) := by
    exact continuous_max.comp_continuousOn ((ContinuousOn.sub (continuousOn_const.div (by fun_prop) fun y hy => (inR y hy.2).ne')
      (continuousOn_const.div continuousOn_id fun y hy => hy.1.ne')).prodMk continuousOn_const)
  have subR : ∀ x y : ℝ, x ∈ Ioo 0 R → y ∈ Ioo 0 R → uIcc x y ⊆ Ioo 0 R := fun x y hx hy =>
    (ordConnected_Ioo.uIcc_subset hx hy)
  have qsR : qs ∈ Ioo 0 R := ⟨qs0, qsQ.trans_lt QR⟩
  set Φ : ℝ → ℝ := fun x => ∫ y in qs..x, k y with hΦ
  have ki : ∀ x y, x ∈ Ioo 0 R → y ∈ Ioo 0 R → IntervalIntegrable k volume x y := fun x y hx hy =>
    (kc.mono (subR x y hx hy)).intervalIntegrable
  have dΦ : ∀ x ∈ Ioo 0 R, HasDerivAt Φ (k x) x := fun x hx =>
    intervalIntegral.integral_hasDerivAt_right (ki qs x qsR hx) (kc.stronglyMeasurableAtFilter isOpen_Ioo x hx)
      (kc.continuousAt (isOpen_Ioo.mem_nhds hx))
  have kbelow : ∀ y, 0 < y → y ≤ qs → k y = 0 := by
    intro y y0 hy
    refine max_eq_right (sub_nonpos.2 ?_)
    have h1 := (le_div_iff₀ d1).1 hy
    have h2 : 0 < T - α * y := inR y (hy.trans_lt qsR.2)
    rw [div_le_div_iff₀ h2 y0]; linear_combination h1
  have Φ0 : ∀ x ∈ Ioo 0 R, 0 ≤ Φ x := by
    intro x hx
    rcases le_total qs x with h | h
    · exact intervalIntegral.integral_nonneg h fun y _ => le_max_right _ _
    · have : Φ x = 0 := by
        simp only [hΦ]
        rw [intervalIntegral.integral_congr (g := fun _ => (0:ℝ)) (fun y hy => ?_), intervalIntegral.integral_zero]
        rw [uIcc_of_ge h] at hy
        exact kbelow y (hx.1.trans_le hy.1) hy.2
      exact this.ge
  have QmR : Q ∈ Ioo 0 R := ⟨Q0, QR⟩
  -- the passage
  obtain ⟨cP, lim⟩ := ps_left hb hab hs p
  obtain ⟨s0, s0t, Ps0⟩ := lim v v0 t1
  obtain ⟨t0, t01, Pt0, above⟩ := ps_last cP (t := t1) (c := v) (vM.trans hcon) ⟨s0, s0t, Ps0⟩
  obtain ⟨τ, mτ, Pτ, below⟩ := ps_first cP (M := M) t01 (Pt0.le.trans vM) hcon
  have inI : ∀ t ∈ Icc t0 τ, Pp a b (dens φ) t ∈ Icc v M := fun t ht =>
    ⟨above t ⟨ht.1, ht.2.trans mτ.2⟩, below t ht⟩
  set q := Qp a b (dens φ) with hqd
  have q0 : ∀ t, 0 < q t := fun t => (adm hb hab hs p t).Q0
  have qQ : ∀ t ∈ Icc t0 τ, q t ≤ Q := fun t ht => hQ t (inI t ht).1
  have qI : ∀ t ∈ Icc t0 τ, q t ∈ Ioo 0 R := fun t ht => ⟨q0 t, (qQ t ht).trans_lt QR⟩
  set Ψ : ℝ → ℝ := fun t => Λ (Pp a b (dens φ) t) + Φ (q t) with hΨ
  have dΨ : ∀ t ∈ Icc t0 τ, ∃ d ≤ 0, HasDerivAt Ψ d t := by
    intro t ht
    have Px := inI t ht
    have dP := (PQ_deriv hb hab hs p t).1
    have dq : HasDerivAt q (q t * (1 - a - sl b (dens φ) t)) t := (PQ_deriv hb hab hs p t).2.1
    refine ⟨_, ?_, ((dΛ _ Px).comp t dP).add ((dΦ _ (qI t ht)).comp t dq)⟩
    set x := Pp a b (dens φ) t with hx
    have x0 : 0 < x := v0.trans_le Px.1
    have x1 : x < 1 := Px.2.trans_lt M1
    have Ad := adm hb hab hs p t
    have Wx : w1 ≤ sl b (dens φ) t := w1W t Px.1
    have cr := ps_cross hb hab hs p t
    change x * (2 * x / (1 - sl b (dens φ) t / 3)) ^ (b / (1 - b)) ≤ sl b (dens φ) t at cr
    have wu : sl b (dens φ) t < 1 := lt_of_le_of_lt Ad.wu Ad.u1
    have qp := q0 t
    have qle := qQ t ht
    set u := sl a (dens φ) t with hu
    set w := sl b (dens φ) t with hw
    have l3 : 0 < 1 - w / 3 := by linarith
    have l31 : 0 < 1 - w1 / 3 := by linarith
    have bm : 0 ≤ b / (1 - b) := div_nonneg hb.le m0.le
    have den3 : 1 - w / 3 ≤ 1 - w1 / 3 := by linarith
    have gain : x - σ x ≤ w := by
      rcases le_total P1 x with h | h
      · have base : 1 ≤ 2 * x / (1 - w / 3) := (one_le_div l3).2 (by linarith)
        have := mul_le_mul_of_nonneg_left (one_le_rpow base bm) x0.le
        linarith [σ0 x, this.trans cr]
      · have σx : σ x = ρ := by
          have : 1 ≤ (P2 - x) / (P2 - P1) := (one_le_div (sub_pos.2 P12)).2 (by linarith)
          simp only [hσ, min_eq_left this, max_eq_right zero_le_one, mul_one]
        set β := 2 * v / (1 - w1 / 3) with hβ
        have β0 : 0 < β := div_pos (by linarith) l31
        have βle : β ≤ 2 * x / (1 - w / 3) := div_le_div₀ (by linarith) (by linarith [Px.1]) l3 den3
        have h1 := (mul_le_mul_of_nonneg_left (rpow_le_rpow β0.le βle bm) x0.le).trans cr
        rcases le_total 1 β with c | c
        · have := mul_le_mul_of_nonneg_left (one_le_rpow c bm) x0.le
          linarith [σ0 x, this.trans h1]
        · have h2 := mul_le_mul_of_nonneg_left (rpow_le_rpow_of_exponent_ge β0 c he1) x0.le
          have h3 : x * (1 - β ^ e1) ≤ P1 * (1 - β ^ e1) :=
            mul_le_mul_of_nonneg_right h (sub_nonneg.2 (rpow_le_one β0.le c (bm.trans he1)))
          rw [σx]; linear_combination h3 + hρ + h2 + h1
    have nW : n ≤ x - σ x := by linarith [σρ x, Px.1]
    have W1 : x - σ x < 1 := by linarith [σ0 x]
    have nw : n ≤ w := nW.trans gain
    have eq1 : lam x * (x * (1 - u - b)) = (x - σ x - n) / (1 - (x - σ x)) * (1 - u - b) := by
      have := (sub_pos.2 W1).ne'
      simp only [hlam]; field_simp
    have eq2 : k (q t) * (q t * (1 - a - w)) = -((w - n) * max (q t / (T - α * q t) - μ) 0) := by
      have h2 : 0 < T - α * q t := inR _ (qI t ht).2
      have e : max (q t / (T - α * q t) - μ) 0 = q t * k (q t) := by
        simp only [hk]; rw [mul_max_of_nonneg _ _ qp.le, mul_zero]
        congr 1; field_simp
      rw [e]; simp only [n]; ring
    rw [eq1, eq2, ← sub_eq_add_neg, sub_nonpos]
    have Y0 : 0 ≤ (x - σ x - n) / (1 - (x - σ x)) := div_nonneg (sub_nonneg.2 nW) (sub_pos.2 W1).le
    have wn0 : 0 ≤ w - n := sub_nonneg.2 nw
    by_cases hg : 1 - u - b ≤ 0
    · exact (mul_nonpos_of_nonneg_of_nonpos Y0 hg).trans (mul_nonneg wn0 (le_max_right _ _))
    push Not at hg
    set l := 1 - w with hld
    have l0 : 0 < l := sub_pos.2 wu
    obtain ⟨R0, R1, hR2⟩ := ps_R hb hab hs p t
    set g := 1 - u with hgd
    set Rr := g / l with hRr
    change 0 ≤ Rr at R0
    change Rr * x ^ r ≤ q t * (1 + (1 - r) * Rr) at hR2
    have h2 : 0 < T - α * q t := inR _ (qI t ht).2
    have Rle : Rr ≤ q t / (T - α * q t) := by
      refine (le_div_iff₀ h2).2 ?_
      have h3 := hT (q t) ⟨qp.le, qle⟩
      have h4 : v ^ r ≤ x ^ r := rpow_le_rpow v0.le Px.1 (div_nonneg n0.le m0.le)
      have h5 := mul_le_mul_of_nonneg_left (show T - α * q t ≤ x ^ r - (1 - r) * q t by linarith) R0
      linear_combination h5 + hR2
    have tang : (x - σ x - n) / (1 - (x - σ x)) ≤ (w - n) / l := by
      have e : ∀ y : ℝ, y < 1 → (y - n) / (1 - y) = (1 - n) / (1 - y) - 1 := fun y hy => by
        have := (sub_pos.2 hy).ne'
        field_simp; ring
      rw [e _ W1, show l = 1 - w from rfl, e w wu]
      exact sub_le_sub_right (div_le_div_of_nonneg_left (sub_nonneg.2 n1.le) (sub_pos.2 wu) (by linarith)) _
    have h1 := mul_le_mul_of_nonneg_right tang hg.le
    have e : (w - n) / l * (g - b) = (w - n) * (Rr - b / l) := by
      have := l0.ne'
      simp only [hRr]; field_simp
    have egb : 1 - u - b = g - b := rfl
    rw [egb] at h1 ⊢
    rw [e] at h1
    refine h1.trans (mul_le_mul_of_nonneg_left (le_trans (sub_le_sub Rle ?_) (le_max_left _ _)) wn0)
    exact hμ.trans (div_le_div_of_nonneg_left hb.le l0 (by simp only [l]; linarith))
  have anti : AntitoneOn Ψ (Icc t0 τ) := by
    choose! d' h0 h1 using dΨ
    refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc _ _) (f' := d')
      (fun t ht => (h1 t ht).continuousAt.continuousWithinAt) (fun t ht => ?_) (fun t ht => ?_)
    · exact (h1 t (interior_subset ht)).hasDerivWithinAt
    · exact h0 t (interior_subset ht)
  have key := anti (left_mem_Icc.2 mτ.1) (right_mem_Icc.2 mτ.1) mτ.1
  simp only [hΨ] at key
  rw [Pt0, Pτ] at key
  have Λv : Λ v = 0 := intervalIntegral.integral_same
  have t0m : t0 ∈ Icc t0 τ := left_mem_Icc.2 mτ.1
  have Φt0 : Φ (q t0) ≤ Φ Q := by
    have h := intervalIntegral.integral_interval_sub_left (ki qs Q qsR QmR) (ki qs (q t0) qsR (qI t0 t0m))
    have : 0 ≤ ∫ y in q t0..Q, k y := intervalIntegral.integral_nonneg (qQ t0 t0m) fun y _ => le_max_right _ _
    simp only [hΦ]; linarith
  have ΦQ : Φ Q = 1 / α * log (T / ((1 + α * μ) * (T - α * Q))) - μ * log (Q * (1 + α * μ) / (μ * T)) := by
    set G : ℝ → ℝ := fun y => -(1 / α) * log (T - α * y) - μ * log y with hG
    have pos : ∀ y ∈ uIcc qs Q, 0 < y ∧ 0 < T - α * y := fun y hy => by
      rw [uIcc_of_le qsQ] at hy
      exact ⟨qs0.trans_le hy.1, inR y (hy.2.trans_lt QR)⟩
    have dG : ∀ y ∈ uIcc qs Q, HasDerivAt G (k y) y := by
      intro y hy
      obtain ⟨y0, y1⟩ := pos y hy
      have h := ((((hasDerivAt_id y).const_mul α).const_sub T).log y1.ne').const_mul (-(1 / α))
      refine (h.sub ((hasDerivAt_log y0.ne').const_mul μ)).congr_deriv ?_
      have ek : k y = 1 / (T - α * y) - μ / y := by
        refine max_eq_left (sub_nonneg.2 ?_)
        rw [uIcc_of_le qsQ] at hy
        have := (div_le_iff₀ d1).1 hy.1
        rw [div_le_div_iff₀ y0 y1]; linear_combination this
      rw [ek]; simp only [id]; field_simp
    have e := intervalIntegral.integral_eq_sub_of_hasDerivAt dG (ki qs Q qsR QmR)
    have e1 : T - α * qs = T / (1 + α * μ) := by
      simp only [hqs]; field_simp; ring
    have e2 : T / ((1 + α * μ) * (T - α * Q)) = (T - α * qs) / (T - α * Q) := by rw [e1, div_div]
    have e3 : Q * (1 + α * μ) / (μ * T) = Q / qs := by simp only [hqs]; field_simp
    have h1 : 0 < T - α * qs := by rw [e1]; exact div_pos T0 d1
    simp only [hΦ]
    rw [e, e2, e3, log_div h1.ne' TαQ.ne', log_div Q0.ne' qs0.ne']
    simp only [hG]; ring
  -- lower bound for `Λ M`
  have low : (1 - n) * log ((1 - v) / (1 - M)) - n * log (M / v) - loss ≤ Λ M := by
    have M0 : 0 < M := v0.trans_le vM
    set F : ℝ → ℝ := fun y => (1 - n) / (1 - y) - n / y with hF
    have Fc : ContinuousOn F (Ioo 0 1) := (continuousOn_const.div (by fun_prop) fun y hy => (sub_pos.2 hy.2).ne').sub
      (continuousOn_const.div continuousOn_id fun y hy => hy.1.ne')
    have s := sub1 v M v0 vM M1
    have iF : IntervalIntegrable F volume v M := (Fc.mono s).intervalIntegrable
    have il : IntervalIntegrable lam volume v M := (lamc.mono s).intervalIntegrable
    have eF : ∫ y in v..M, F y = (1 - n) * log ((1 - v) / (1 - M)) - n * log (M / v) := by
      have dG : ∀ y ∈ uIcc v M, HasDerivAt (fun y => -(1 - n) * log (1 - y) - n * log y) (F y) y := by
        intro y hy
        have m := s hy
        have h := (((hasDerivAt_id y).const_sub 1).log (sub_pos.2 m.2).ne').const_mul (-(1 - n))
        refine (h.sub ((hasDerivAt_log m.1.ne').const_mul n)).congr_deriv ?_
        have := (sub_pos.2 m.2).ne'
        have := m.1.ne'
        simp only [hF, id]; field_simp
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt dG iF, log_div (sub_pos.2 (vM.trans_lt M1)).ne' (sub_pos.2 M1).ne',
        log_div M0.ne' v0.ne']
      ring
    set τ' : ℝ → ℝ := fun y => σ y / (v * (1 - P2) ^ 2) with hτ
    have τc : Continuous τ' := σc.div_const _
    have den0 : 0 < v * (1 - P2) ^ 2 := mul_pos v0 (pow_pos (sub_pos.2 P21) 2)
    have pw : ∀ y ∈ Icc v M, F y - τ' y ≤ lam y := by
      intro y hy
      have m : y ∈ Ioo (0:ℝ) 1 := ⟨v0.trans_le hy.1, hy.2.trans_lt M1⟩
      have l1 := sub_pos.2 m.2
      have l2 : 0 < 1 - (y - σ y) := by linarith [σ0 y]
      have e : F y - lam y = (1 - n) * σ y / ((1 - y) * (1 - (y - σ y)) * y) := by
        have := l1.ne'; have := l2.ne'; have := m.1.ne'
        simp only [hF, hlam]; field_simp; ring
      have : F y - lam y ≤ τ' y := by
        rcases le_total P2 y with h | h
        · have : σ y = 0 := by
            have : (P2 - y) / (P2 - P1) ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)
            simp only [hσ, max_eq_left ((min_le_right _ _).trans this), mul_zero]
          rw [e, this]; simp [hτ, this]
        · rw [e]
          refine div_le_div₀ (σ0 y) (mul_le_of_le_one_left (σ0 y) (by linarith)) den0 ?_
          have a1 : 1 - P2 ≤ 1 - y := by linarith
          have a2 : 1 - P2 ≤ 1 - (y - σ y) := by linarith [σ0 y]
          have a3 := mul_le_mul a1 a2 (sub_pos.2 P21).le l1.le
          rw [← sq] at a3
          rw [mul_comm v]
          exact mul_le_mul a3 hy.1 v0.le (mul_pos l1 l2).le
      linarith
    have h1 := intervalIntegral.integral_mono_on vM (iF.sub (τc.intervalIntegrable _ _)) il pw
    rw [intervalIntegral.integral_sub iF (τc.intervalIntegrable _ _), eF] at h1
    have h2 : ∫ y in v..M, τ' y ≤ loss := by
      refine le_trans ?_ hloss
      simp only [hτ]
      rw [intervalIntegral.integral_div]
      refine div_le_div_of_nonneg_right ?_ den0.le
      have si : ∀ x y : ℝ, IntervalIntegrable σ volume x y := fun x y => σc.intervalIntegrable _ _
      have vP2 : v ≤ P2 := vP1.trans P12.le
      have part : ∀ x, v ≤ x → x ≤ P2 → ∫ y in v..x, σ y ≤ ρ * (P2 - v) := by
        intro x h1 h2
        have h3 := intervalIntegral.integral_mono_on h1 (si _ _) intervalIntegrable_const fun y _ => σρ y
        rw [intervalIntegral.integral_const, smul_eq_mul, mul_comm] at h3
        exact h3.trans (mul_le_mul_of_nonneg_left (by linarith) ρ0)
      rcases le_total M P2 with h | h
      · exact part M vM h
      · rw [← intervalIntegral.integral_add_adjacent_intervals (si v P2) (si P2 M)]
        have : ∫ y in P2..M, σ y = 0 := by
          rw [intervalIntegral.integral_congr (g := fun _ => (0:ℝ)) (fun y hy => ?_), intervalIntegral.integral_zero]
          rw [uIcc_of_le h] at hy
          have : (P2 - y) / (P2 - P1) ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith [hy.1]) (by linarith)
          simp only [hσ, max_eq_left ((min_le_right _ _).trans this), mul_zero]
        rw [this, add_zero]; exact part P2 vP2 le_rfl
    linarith
  have := Φ0 _ (qI τ (right_mem_Icc.2 mτ.1))
  linarith

end
end Smol1
