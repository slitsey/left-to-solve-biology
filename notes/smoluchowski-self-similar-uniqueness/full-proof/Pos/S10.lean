import Pos.S10d12
import Pos.S10d
import Pos.Second
import Pos.S10l
/-! S10: the controls of PAPER.md 6308-6339 (first row) and `second_moment`.
The paper's time `s = .44` is `τ + log .44`, `τ` the shift of SECOND-MOMENT-START. -/
open MeasureTheory Set Filter Topology Real Bio.smoluchowski_self_similar_uniqueness
namespace Smol1
noncomputable section

lemma s10t_sT {a b q P u w h v : ℝ} (th : Prop) [Decidable th] (c : th) (x : s10_sign a b q P u w h v True) :
    s10_sign a b q P u w h v th := by
  unfold s10_sign at x ⊢
  simpa only [if_pos c, if_true] using x

lemma s10t_sF {a b q P u w h v : ℝ} (th : Prop) [Decidable th] (c : ¬ th) (x : s10_sign a b q P u w h v False) :
    s10_sign a b q P u w h v th := by
  unfold s10_sign at x ⊢
  simpa only [if_neg c, if_false] using x

/-- region S10 -/
theorem S10 {a b : ℝ} (hb : 0 < b) (hab : b < a) (hs : a + b < 1) (h : 0.90 ≤ a) (h' : a ≤ 0.93) : InjAt a b := by
  classical
  intro φ ξ p env lin z
  set P := Pp a b (dens φ) with hPd
  set q := Qp a b (dens φ) with hqd
  set A : ℝ → ℝ := fun t => (1 - a ^ 2) * q t / Real.Gamma (2 - a) with hA
  obtain ⟨τ, hτ, start⟩ := s10t_start44 hb hab hs p h h'
  set arr : Set ℝ := {t | τ + log 0.44 ≤ t ∧ P t ≤ (1-a)/1.30} with harr
  have cP : Continuous P := continuous_iff_continuousAt.2 fun t => (PQ_deriv hb hab hs p t).1.continuousAt
  have cq : Continuous q := continuous_iff_continuousAt.2 fun t => (PQ_deriv hb hab hs p t).2.1.continuousAt
  have bdd : BddBelow arr := ⟨τ + log 0.44, fun t ht => ht.1⟩
  have cl : IsClosed arr := (isClosed_le continuous_const continuous_id).inter (isClosed_le cP continuous_const)
  set t₀ : ℝ := sInf arr with ht0
  set h₁ : ℝ := if arr.Nonempty then 1.12 else 0 with hh1
  set th : Prop := arr.Nonempty with hth
  set v : ℝ → ℝ := fun t =>
    if th ∧ t₀ ≤ t then
      (if P t < (1-a)/1.30 then (if q t ≤ 0.30 ∨ P t ≤ 0.040 then 0.60 * A t else 0) else 0)
    else (if 0.13 ≤ P t then -0.12 else 0) with hv
  have mem : th → t₀ ∈ arr := fun ne => cl.csInf_mem ne bdd
  have q0 : ∀ t, 0 < q t := fun t => (adm hb hab hs p t).Q0
  have q1 : ∀ t, q t ≤ 0.5 := fun t => by
    have c2 := (adm hb hab hs p t).Q2
    have e : min ((4:ℝ)^a) 2 = 2 := by
      refine min_eq_right ?_
      have h1 : (4:ℝ)^((1:ℝ)/2) ≤ (4:ℝ)^a := rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
      have h2 : (4:ℝ)^((1:ℝ)/2) = 2 := by
        rw [show (4:ℝ) = 2^(2:ℕ) by norm_num, one_div]; exact pow_rpow_inv_natCast (by norm_num) (by norm_num)
      linarith
    rw [e] at c2
    exact c2.trans (by norm_num)
  have AB : ∀ t, 0 ≤ A t ∧ A t ≤ 0.11 := fun t => by
    have k := ps_AB (n := 1-a) (b := b) (q := q t) (P := 0) (by linarith) (by linarith) hb (by linarith)
      (q0 t).le le_rfl
    simp only [show (1:ℝ)-(1-a) = a by ring] at k
    have e : A t = (1 - a ^ 2) * q t / Real.Gamma (2 - a) := rfl
    rw [e]
    have m := mul_le_mul (show 1-a ≤ 0.1 by linarith) (q1 t) (q0 t).le (by norm_num : (0:ℝ) ≤ 0.1)
    have m0 := mul_nonneg (show 0 ≤ 1-a by linarith) (q0 t).le
    constructor
    · refine le_trans ?_ k.1
      nlinarith only [m0]
    · refine k.2.1.trans ?_
      nlinarith only [m]
  have mv : Measurable v := by
    have cA : Continuous A := by rw [hA]; exact (continuous_const.mul cq).div_const _
    have m1 : MeasurableSet {t : ℝ | th ∧ t₀ ≤ t} :=
      (MeasurableSet.const th).inter (measurableSet_le measurable_const measurable_id)
    have m2 : MeasurableSet {t : ℝ | P t < (1-a)/1.30} := measurableSet_lt cP.measurable measurable_const
    have m3 : MeasurableSet {t : ℝ | q t ≤ 0.30 ∨ P t ≤ 0.040} :=
      (measurableSet_le cq.measurable measurable_const).union (measurableSet_le cP.measurable measurable_const)
    have m4 : MeasurableSet {t : ℝ | 0.13 ≤ P t} := measurableSet_le measurable_const cP.measurable
    exact Measurable.ite m1 (Measurable.ite m2 (Measurable.ite m3 (cA.measurable.const_mul _) measurable_const)
      measurable_const) (Measurable.ite m4 measurable_const measurable_const)
  have bv : ∀ t, -0.12 ≤ v t ∧ v t ≤ 0.15 := fun t => by
    have k := AB t
    simp only [hv]
    split_ifs <;> constructor <;> linarith [k.1, k.2]
  have lv : ∃ t₁, ∀ t ≤ t₁, v t = 0 := by
    obtain ⟨t₁, ht₁⟩ := s10_left hb hab hs p
    refine ⟨min t₁ (τ + log 0.44 - 1), fun t ht => ?_⟩
    have c1 : ¬ (th ∧ t₀ ≤ t) := fun c => by
      have := (mem c.1).1
      linarith [c.2, ht.trans (min_le_right _ _)]
    have c2 : ¬ 0.13 ≤ P t := not_le.2 (ht₁ t (ht.trans (min_le_left _ _)))
    simp only [hv, if_neg c1, if_neg c2]
  -- the sign at every point
  have key : ∀ t, s10_sign a b (q t) (P t) (sl a (dens φ) t) (sl b (dens φ) t) (if t < t₀ then 0 else h₁) (v t)
      (th ∧ t₀ ≤ t) := by
    intro t
    by_cases c : th ∧ t₀ ≤ t
    · obtain ⟨m0, mP⟩ := mem c.1
      have eh : (if t < t₀ then (0:ℝ) else h₁) = 1.12 := by
        rw [if_neg (not_lt.2 c.2), hh1, if_pos c.1]
      have ev : v t = (if P t < (1-a)/1.30 then (if q t ≤ 0.30 ∨ P t ≤ 0.040 then 0.60 * A t else 0) else 0) :=
        if_pos c
      rw [eh, ev]
      refine s10t_sT _ c ?_
      by_cases d : P t < (1-a)/1.30
      · rw [if_pos d]
        exact s10_low hb hab hs p h h' hτ m0 mP c.2 d
      · rw [if_neg d]
        exact s10_high hb hab hs p h h' hτ m0 mP c.2 (not_lt.1 d)
    · have eh : (if t < t₀ then (0:ℝ) else h₁) = 0 := by
        by_cases d : th
        · rw [if_pos (not_le.1 fun e => c ⟨d, e⟩)]
        · rw [hh1, if_neg d]; simp
      have ev : v t = (if 0.13 ≤ P t then -0.12 else 0) := if_neg c
      rw [eh, ev]
      refine s10t_sF _ c ?_
      refine s10_before hb hab hs p h h' start t fun r r0 rt => ?_
      by_contra e
      have rmem : r ∈ arr := ⟨r0, not_lt.1 e⟩
      exact c ⟨⟨r, rmem⟩, (csInf_le bdd rmem).trans rt⟩
  refine second_moment (h := fun t => if t < t₀ then 0 else h₁) (v := v) (t₀ := t₀) (h₁ := h₁) hb hab hs
    (by linarith) p th (by rw [hh1]; split_ifs <;> norm_num) rfl mv bv lv ?_ ?_ ?_ ξ env lin z
  · exact Eventually.of_forall fun t => (key t).1
  · exact Eventually.of_forall fun t => (key t).2
  · intro t ht ne
    have e : v t = (if P t < (1-a)/1.30 then (if q t ≤ 0.30 ∨ P t ≤ 0.040 then 0.60 * A t else 0) else 0) :=
      if_pos ⟨ne, ht⟩
    have v0 : 0 ≤ v t := by
      rw [e]
      have k := (AB t).1
      split_ifs <;> linarith
    have u1 := (adm hb hab hs p t).u1
    linarith

end
end Smol1
