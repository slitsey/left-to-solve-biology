import Pos.Pass1
import Pos.Pass4
import Pos.Pass5
/-! Passage lemmas, part 7: ASCENT-PEAK, the FE transfer, the return inequality. -/
open MeasureTheory Set Filter Topology Real Bio.smoluchowski_self_similar_uniqueness
namespace Smol1
noncomputable section

/-- ASCENT-PEAK: the second passage, from `v` directly to the proposed peak `M` -/
theorem ps_peak {a b : ℝ} {φ : ℝ → ℝ} (hb : 0 < b) (hab : b < a) (hs : a + b < 1) (p : Pr a b φ)
    {v M P1 P2 ρ μ T α Q w1 e1 loss : ℝ} :
    let n := 1 - a; let r := n / (1 - b)
    0 < v → v ≤ P1 → P1 < P2 → P2 < 1 → v ≤ M → M < 1 → 0 < Q → 0 ≤ ρ → n ≤ v - ρ →
    w1 < 1 → w1 ≤ ps_Wf b v → 1 - w1 / 3 ≤ 2 * P1 → b / (1 - b) ≤ e1 → P1 * (1 - (2 * v / (1 - w1 / 3)) ^ e1) ≤ ρ →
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
    have Wx : w1 ≤ sl b (dens φ) t :=
      w1W.trans ((ps_Wf_mono hb.le (by linarith) v0 Px.1).trans Ad.Pw)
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

/-- FALL-TO-ENTRY (3)–(4): the barrier up to a downward arrival at `p`; `Z = Z_+`, `S'(x) = (Z x - n)/x` from the left -/
theorem ps_transfer {a b : ℝ} {φ : ℝ → ℝ} (hb : 0 < b) (hab : b < a) (hs : a + b < 1) (p : Pr a b φ)
    {S Z : ℝ → ℝ} {p0 M L t1 : ℝ} (p00 : 0 < p0) (L0 : 0 < L) (cS : ContinuousOn S (Icc p0 M))
    (dS : ∀ x ∈ Ioc p0 M, HasDerivWithinAt S ((Z x - (1 - a)) / x) (Iic x) x)
    (nZ : ∀ x ∈ Icc p0 M, 1 - a ≤ Z x) (top : ∀ t, Pp a b (dens φ) t ≤ M)
    (hP : Pp a b (dens φ) t1 = p0)
    (small : ∀ t, p0 ≤ Pp a b (dens φ) t → Qp a b (dens φ) t * (1 - sl b (dens φ) t) < b / L → 1 - sl a (dens φ) t < b)
    (sign : ∀ t, let w := sl b (dens φ) t; let g := 1 - sl a (dens φ) t; let P := Pp a b (dens φ) t
      let F := Qp a b (dens φ) t * (1 - w); let J := P * Mt (dens φ) b t * (1 + g / (1 - w))
      p0 ≤ P → F < b / L → S M + b * (1 + log (L / b)) < S P - b * log F + L * F →
      (Z P - (1 - a)) * (g - L * F) + (b - L * F) * (J - Z P) ≤ 0)
    (hF : Qp a b (dens φ) t1 * (1 - sl b (dens φ) t1) < b / L) :
    S p0 - b * log (Qp a b (dens φ) t1 * (1 - sl b (dens φ) t1)) + L * (Qp a b (dens φ) t1 * (1 - sl b (dens φ) t1))
      ≤ S M + b * (1 + log (L / b)) := by
  set F : ℝ → ℝ := fun t => Qp a b (dens φ) t * (1 - sl b (dens φ) t) with hFd
  set P := Pp a b (dens φ) with hPd
  have F0 : ∀ t, 0 < F t := fun t => by
    have H := adm hb hab hs p t
    exact mul_pos H.Q0 (sub_pos.2 (lt_of_le_of_lt H.wu H.u1))
  have dF : ∀ t, HasDerivAt F (F t * (1 - a - P t * Mt (dens φ) b t * (1 + (1 - sl a (dens φ) t) / (1 - sl b (dens φ) t)))) t := by
    intro t
    have H := adm hb hab hs p t
    have l0 : (1 - sl b (dens φ) t) ≠ 0 := (sub_pos.2 (lt_of_le_of_lt H.wu H.u1)).ne'
    obtain ⟨_, dq, dw⟩ := PQ_deriv hb hab hs p t
    refine (dq.mul (dw.const_sub 1)).congr_deriv ?_
    simp only [hFd]; ring
  have dP : ∀ t, HasDerivAt P (P t * (1 - sl a (dens φ) t - b)) t := fun t => (PQ_deriv hb hab hs p t).1
  have cF : Continuous F := continuous_iff_continuousAt.2 fun t => (dF t).continuousAt
  obtain ⟨cP, lim⟩ := ps_left hb hab hs p
  change Continuous P at cP
  have P0 : ∀ t, 0 < P t := fun t => (adm hb hab hs p t).P0
  have decr : ∀ x y, x ≤ y → (∀ t ∈ Ioo x y, 1 - sl a (dens φ) t < b) → AntitoneOn P (Icc x y) := by
    intro x y _ h
    refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc _ _) cP.continuousOn
      (fun t _ => (dP t).hasDerivWithinAt) fun t ht => ?_
    rw [interior_Icc] at ht
    exact mul_nonpos_of_nonneg_of_nonpos (P0 t).le (by linarith [h t ht])
  have strict : ∀ x y, (∀ t ∈ Ioo x y, 1 - sl a (dens φ) t < b) → StrictAntiOn P (Icc x y) := by
    intro x y h
    refine strictAntiOn_of_hasDerivWithinAt_neg (convex_Icc _ _) cP.continuousOn
      (fun t _ => (dP t).hasDerivWithinAt) fun t ht => ?_
    rw [interior_Icc] at ht
    exact mul_neg_of_pos_of_neg (P0 t) (by linarith [h t ht])
  -- while `F < b/L` going back from `t1`, `P` stays above `p0`
  have key : ∀ s ≤ t1, (∀ x ∈ Ioo s t1, F x < b / L) → p0 ≤ P s := by
    intro s st h
    by_contra hc
    push Not at hc
    have st' : s < t1 := lt_of_le_of_ne st fun e => by rw [e, hP] at hc; exact lt_irrefl _ hc
    have g1 : 1 - sl a (dens φ) t1 < b := small t1 hP.ge hF
    have neg : P t1 * (1 - sl a (dens φ) t1 - b) < 0 := mul_neg_of_pos_of_neg (P0 t1) (by linarith)
    have ev : ∀ᶠ x in 𝓝[<] t1, p0 < P x := by
      have h1 := (hasDerivAt_iff_tendsto_slope.1 (dP t1)).mono_left (nhdsLT_le_nhdsNE t1)
      filter_upwards [h1.eventually (gt_mem_nhds neg), self_mem_nhdsWithin] with x hx (hx' : x < t1)
      rw [slope_def_field, div_neg_iff] at hx
      rcases hx with ⟨h2, _⟩ | ⟨_, h3⟩
      · rw [← hP]; linarith
      · linarith
    obtain ⟨l, lt1, hl⟩ := (mem_nhdsLT_iff_exists_Ioo_subset' st').1 ev
    have sl' : s ≤ l := by
      by_contra h'
      exact absurd (hl ⟨not_le.1 h', st'⟩) (not_lt.2 hc.le)
    set l' := (max l s + t1) / 2 with hl'
    have m1 : max l s < t1 := max_lt lt1 st'
    have ll' : l < l' := by have := le_max_left l s; simp only [l']; linarith
    have l't : l' < t1 := by simp only [l']; linarith
    have sl'' : s ≤ l' := by have := le_max_right l s; simp only [l']; linarith
    set T := Icc s l' ∩ P ⁻¹' Iic p0 with hT
    have Tc : IsClosed T := isClosed_Icc.inter (isClosed_Iic.preimage cP)
    have Tne : T.Nonempty := ⟨s, ⟨le_rfl, sl''⟩, hc.le⟩
    have Tb : BddAbove T := ⟨l', fun x hx => hx.1.2⟩
    have hm := Tc.csSup_mem Tne Tb
    set m := sSup T with hmd
    have above : ∀ x ∈ Ioo m t1, p0 < P x := by
      intro x hx
      by_cases hx' : x ≤ l'
      · by_contra h'
        have : x ≤ m := le_csSup Tb ⟨⟨hm.1.1.trans hx.1.le, hx'⟩, not_lt.1 h'⟩
        linarith [hx.1]
      · exact hl ⟨ll'.trans (not_le.1 hx'), hx.2⟩
    have mt : m < t1 := lt_of_le_of_lt hm.1.2 l't
    have := strict m t1 (fun x hx => small x (above x hx).le (h x ⟨lt_of_le_of_lt hm.1.1 hx.1, hx.2⟩))
      (left_mem_Icc.2 mt.le) (right_mem_Icc.2 mt.le) mt
    rw [hP] at this
    exact absurd hm.2 (not_le.2 this)
  -- the last time `F = b/L`
  have ex : ∃ s ≤ t1, b / L ≤ F s := by
    by_contra h
    push Not at h
    obtain ⟨s, hs1, hs2⟩ := lim (p0 / 2) (half_pos p00) t1
    linarith [key s hs1 fun x hx => h x hx.2.le]
  obtain ⟨s, st, Fs⟩ := ex
  set T := Icc s t1 ∩ F ⁻¹' Ici (b / L) with hT
  have Tc : IsClosed T := isClosed_Icc.inter (isClosed_Ici.preimage cF)
  have Tne : T.Nonempty := ⟨s, ⟨le_rfl, st⟩, Fs⟩
  have Tb : BddAbove T := ⟨t1, fun x hx => hx.1.2⟩
  have hm := Tc.csSup_mem Tne Tb
  set t0 := sSup T with ht0
  have t01 : t0 < t1 := lt_of_le_of_ne hm.1.2 fun e => by
    have : b / L ≤ F t0 := hm.2
    rw [e] at this; exact absurd hF (not_lt.2 this)
  have below : ∀ x ∈ Ioc t0 t1, F x < b / L := fun x hx => by
    by_contra h
    have : x ≤ t0 := le_csSup Tb ⟨⟨hm.1.1.trans hx.1.le, hx.2⟩, not_lt.1 h⟩
    linarith [hx.1]
  have Ft0 : F t0 = b / L := by
    refine le_antisymm ?_ hm.2
    have : (𝓝[Ioo t0 t1] t0).NeBot := by
      rw [← mem_closure_iff_nhdsWithin_neBot, closure_Ioo t01.ne]; exact left_mem_Icc.2 t01.le
    exact le_of_tendsto (cF.continuousWithinAt (s := Ioo t0 t1) (x := t0))
      (eventually_nhdsWithin_of_forall fun x hx => (below x ⟨hx.1, hx.2.le⟩).le)
  have glt : ∀ x ∈ Ioo t0 t1, 1 - sl a (dens φ) x < b := fun x hx =>
    small x (key x hx.2.le fun y hy => below y ⟨hx.1.trans hy.1, hy.2.le⟩) (below x ⟨hx.1, hx.2.le⟩)
  have anti := strict t0 t1 glt
  have range : ∀ x ∈ Icc t0 t1, P x ∈ Icc p0 M := fun x hx => by
    refine ⟨?_, top x⟩
    rw [← hP]; exact anti.antitoneOn hx (right_mem_Icc.2 t01.le) hx.2
  -- `S` increases
  have Smono : ∀ x ∈ Icc p0 M, S x ≤ S M := by
    intro x hx
    have neg : Set.MapsTo Neg.neg (Icc (-M) (-x)) (Icc p0 M) := fun y hy =>
      ⟨le_trans hx.1 (by linarith [hy.2]), by linarith [hy.1]⟩
    have d : ∀ y ∈ Ico (-M) (-x), HasDerivWithinAt (fun y => S (-y)) (-((Z (-y) - (1 - a)) / (-y))) (Ici y) y := by
      intro y hy
      have m : -y ∈ Ioc p0 M := ⟨lt_of_le_of_lt hx.1 (by linarith [hy.2]), by linarith [hy.1]⟩
      have := (dS _ m).comp y (hasDerivAt_neg y).hasDerivWithinAt (s := Ici y) fun z (hz : y ≤ z) => neg_le_neg hz
      exact this.congr_deriv (by ring)
    have := image_le_of_deriv_right_le_deriv_boundary (a := -M) (b := -x) (f := fun y => S (-y)) (B := fun _ => S M)
      (B' := fun _ => 0) (cS.comp continuousOn_neg neg) d (by simp) continuousOn_const
      (fun _ _ => hasDerivWithinAt_const _ _ _) (fun y hy => by
        have m1 : -y ∈ Icc p0 M := neg ⟨hy.1, hy.2.le⟩
        exact neg_nonpos.2 (div_nonneg (sub_nonneg.2 (nZ _ m1)) (p00.le.trans m1.1)))
      (right_mem_Icc.2 (neg_le_neg hx.2))
    simpa using this
  set Φ : ℝ → ℝ := fun t => S (P t) - b * log (F t) + L * F t with hΦ
  have cΦ : ContinuousOn Φ (Icc t0 t1) :=
    ((cS.comp cP.continuousOn range).sub (continuousOn_const.mul (cF.continuousOn.log fun x _ => (F0 x).ne'))).add
      (continuousOn_const.mul cF.continuousOn)
  have Φt0 : Φ t0 ≤ S M + b * (1 + log (L / b)) := by
    have h1 := Smono _ (range t0 (left_mem_Icc.2 t01.le))
    have e : log (b / L) = -log (L / b) := by rw [← log_inv, inv_div]
    have e2 : L * (b / L) = b := by field_simp
    simp only [hΦ, Ft0, e, e2]; linarith
  have := ps_barrier cΦ Φt0 (fun t ht hC => by
    have t0t : t0 < t := lt_of_le_of_ne ht.1 fun e => by rw [← e] at hC; linarith
    have tm : t ∈ Icc t0 t1 := ⟨ht.1, ht.2.le⟩
    have Fb := below t ⟨t0t, ht.2.le⟩
    have Pp0 : p0 < P t := by
      rw [← hP]; exact anti tm (right_mem_Icc.2 t01.le) ht.2
    have dSP : HasDerivWithinAt (fun t => S (P t)) ((Z (P t) - (1 - a)) / P t * (P t * (1 - sl a (dens φ) t - b))) (Ici t) t := by
      have h1 := (dS _ ⟨Pp0, top t⟩).comp t (dP t).hasDerivWithinAt (s := Ico t t1) fun x hx =>
        anti.antitoneOn tm ⟨ht.1.trans hx.1, hx.2.le⟩ hx.1
      exact h1.mono_of_mem_nhdsWithin (Ico_mem_nhdsGE ht.2)
    have dt := (dSP.sub ((((dF t).log (F0 t).ne').const_mul b).hasDerivWithinAt)).add ((dF t).const_mul L).hasDerivWithinAt
    refine ⟨_, ?_, dt⟩
    have hsign := sign t Pp0.le Fb hC
    refine le_trans (le_of_eq ?_) hsign
    have h1 := (P0 t).ne'
    have h2 := (F0 t).ne'
    change _ = (Z (P t) - (1 - a)) * (1 - sl a (dens φ) t - L * F t) + (b - L * F t) *
      (P t * Mt (dens φ) b t * (1 + (1 - sl a (dens φ) t) / (1 - sl b (dens φ) t)) - Z (P t))
    field_simp
    ring) t1 (right_mem_Icc.2 t01.le)
  simp only [hΦ, hP] at this
  exact this

/-- the return inequality (2), in the form asked by the second-moment test with `h = θ = 1` -/
theorem ps_return {A B d k n g v D : ℝ} (hD : 0 < n + g + v)
    (H : A ^ 2 / D < 2 * d * B + (A + 2 * B) ^ 2 - 2 * v * B - (A + 2 * (1 - d) * B - v) ^ 2 / (n + g + v)) :
    let E := (2 - 1) * A + 2 * B - v
    (1:ℝ) ^ 2 * A ^ 2 / D < 2 * (d * B + (1 - 1) * k * A + v * (A + B) - v ^ 2 / 2)
      + (E ^ 2 - (E - 2 * d * B) ^ 2 / (n + g + v)) := by
  intro E
  have e : E - 2 * d * B = A + 2 * (1 - d) * B - v := by simp only [E]; ring
  rw [e]
  refine (by rw [one_pow, one_mul] : (1:ℝ) ^ 2 * A ^ 2 / D = A ^ 2 / D).trans_lt (H.trans_eq ?_)
  simp only [E]; ring
end
end Smol1
