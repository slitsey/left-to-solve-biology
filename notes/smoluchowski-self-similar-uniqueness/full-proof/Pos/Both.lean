import Pos.Both2
import Pos.BothProf
import Pos.Input
/-! The past-and-future primitive test turned into injectivity (C0): sections C2-C8 only do scalar work.
Use `inj_rank` (choice (R)) or `inj_half` (choice (H)); the obligation is `∀ point, Pt .. → Good ..`. -/
open MeasureTheory Set Filter Topology Real Bio.smoluchowski_self_similar_uniqueness
namespace Smol1
noncomputable section

/-! ## The data of C0 -/
/-- `f = min(1, F q^{1/p})`, `p = a/b` -/
def fQ (a b F q : ℝ) : ℝ := min 1 (F * q ^ (b / a))
/-- `Q_*`, with `q_c = F^{-p}` -/
def Qst (a b F q : ℝ) : ℝ :=
  if q < F ^ (-(a / b)) then F ^ (-(a / b)) * exp (-(a / b * (1 - F * q ^ (b / a)))) else q
/-- the correction `B`, a function of `y = log P`, with slope `β` off the corners `K` -/
structure Corr where
  (B β : ℝ → ℝ)
  (K : Set ℝ)
  (Bb : ℝ)
  cK : K.Countable
  bB : ∀ y, |B y| ≤ Bb
  lip : ∀ x y, |B x - B y| ≤ Bb * |x - y|
  mβ : Measurable β
  bβ : ∀ y, |β y| ≤ Bb
  dB : ∀ y, y ∉ K → HasDerivAt B (β y) y
def Corr.zero : Corr where
  B := fun _ => 0
  β := fun _ => 0
  K := ∅
  Bb := 0
  cK := countable_empty
  bB := fun _ => by simp
  lip := fun _ _ => by simp
  mβ := measurable_const
  bβ := fun _ => by simp
  dB := fun y _ => hasDerivAt_const y 0
/-- `Q̃ = Q_* e^{B(P)}` -/
def Qtl (a b F : ℝ) (c : Corr) (P q : ℝ) : ℝ := Qst a b F q * exp (c.B (log P))
/-- `δ = (B(P))'/2` -/
def dlt (b : ℝ) (c : Corr) (P u : ℝ) : ℝ := c.β (log P) * (1 - u - b) / 2
/-- the two short shifts -/
def gmA (a b F σ : ℝ) (c : Corr) (P q u w : ℝ) : ℝ := σ + (1 - fQ a b F q) * (1 - a - w) / 2 - dlt b c P u
def gmB (a b F σ : ℝ) (c : Corr) (P q u w : ℝ) : ℝ :=
  -((1 + (a - b) - 2 * σ) - (1 - u) - fQ a b F q * w - (1 - fQ a b F q) * (1 - a) + 2 * dlt b c P u) / 2
/-- `η = K_b/G_b` -/
def etaB (b y : ℝ) : ℝ := Ktri b y / Real.Gamma (2 - b)
/-- the left side `N` of (C), with `A = G_a/a`, `t = 1 - (1/a - a)`, `H_a(γ) = Hs a γ / a` -/
def Ncost (a b F σ : ℝ) (c : Corr) (P q u w : ℝ) : ℝ :=
  Real.Gamma (2 - a) / a * ((a - b - σ) + (1 - a) * fQ a b F q / 2
      + (etaB b (gmB a b F σ c P q u w) * P - fQ a b F q * w / 2) + dlt b c P u)
    - q * ((1 - (1 / a - a)) + (a - b - gmA a b F σ c P q u w) * (Hs a (gmA a b F σ c P q u w) / a))

/-- everything a section may use about one point of one profile -/
structure Pt (a b P q u w M : ℝ) : Prop where
  adm : Adm a b P q u w M
  ceil : ∀ c0 c1 : ℝ, 0 < c0 → 0 < c1 → (∀ v : ℝ, 0 < v → (c0 + c1 * v) * ed v ≤ v * k0 v) →
    q ≤ (a / c0) ^ a * ((1 - a) / c1) ^ (1 - a) ∧
    q ≤ (a / c0) ^ a * ((1 - a) / c1) ^ (1 - a) * (w / (1 - a)) ^ (1 - a) * exp (1 - a - w)
/-- the scalar obligation at one point -/
def Good (a b F σ : ℝ) (c : Corr) (C : ℝ → ℝ) (P q u w : ℝ) : Prop :=
  (-0.99 ≤ gmA a b F σ c P q u w ∧ gmA a b F σ c P q u w ≤ 0.99) ∧
  (-0.43 ≤ gmB a b F σ c P q u w ∧ gmB a b F σ c P q u w ≤ 0.40) ∧
  Qtl a b F c P q * C (q / Qtl a b F c P q) < Ncost a b F σ c P q u w

/-- the same with the full range of the second shift -/
def GoodW (a b F σ : ℝ) (c : Corr) (C : ℝ → ℝ) (P q u w : ℝ) : Prop :=
  (-0.99 ≤ gmA a b F σ c P q u w ∧ gmA a b F σ c P q u w ≤ 0.99) ∧
  (-0.55 ≤ gmB a b F σ c P q u w ∧ gmB a b F σ c P q u w ≤ 0.40) ∧
  Qtl a b F c P q * C (q / Qtl a b F c P q) < Ncost a b F σ c P q u w
lemma Good.w {a b F σ : ℝ} {c : Corr} {C : ℝ → ℝ} {P q u w : ℝ} (h : Good a b F σ c C P q u w) : GoodW a b F σ c C P q u w :=
  ⟨h.1, ⟨by linarith [h.2.1.1], h.2.1.2⟩, h.2.2⟩

/-! ## `Q_*` and the corners -/
lemma fQ_bd {a b F q : ℝ} (F0 : 0 < F) (q0 : 0 < q) : 0 ≤ fQ a b F q ∧ fQ a b F q ≤ 1 :=
  ⟨le_min zero_le_one (mul_nonneg F0.le (rpow_nonneg q0.le _)), min_le_left _ _⟩

/-- `log Q_*` as a function of `log q` -/
def Psi (p F y : ℝ) : ℝ := if y < -(p * log F) then -(p * log F) - p * (1 - F * exp (y / p)) else y

lemma Psi_deriv {p F : ℝ} (p0 : 0 < p) (F0 : 0 < F) (y : ℝ) : HasDerivAt (Psi p F) (min 1 (F * exp (y / p))) y := by
  set c := -(p * log F) with hc
  have at_c : F * exp (c / p) = 1 := by
    rw [hc, show -(p * log F) / p = -log F by field_simp, exp_neg, exp_log F0, mul_inv_cancel₀ F0.ne']
  have mono : ∀ x z : ℝ, x ≤ z → F * exp (x / p) ≤ F * exp (z / p) := fun x z h =>
    mul_le_mul_of_nonneg_left (exp_le_exp.2 (div_le_div_of_nonneg_right h p0.le)) F0.le
  have L : ∀ x, HasDerivAt (fun x => c - p * (1 - F * exp (x / p))) (F * exp (x / p)) x := fun x => by
    have d := (((((hasDerivAt_id x).div_const p).exp.const_mul F).const_sub 1).const_mul p).const_sub c
    refine d.congr_deriv ?_
    simp only [id]; field_simp
  have eL : ∀ x ≤ c, Psi p F x = c - p * (1 - F * exp (x / p)) := fun x hx => by
    unfold Psi; rw [← hc]; split_ifs with h
    · rfl
    · rw [le_antisymm hx (not_lt.1 h), at_c]; ring
  have eR : ∀ x, c ≤ x → Psi p F x = x := fun x hx => by
    unfold Psi; rw [← hc, if_neg (not_lt.2 hx)]
  rcases lt_trichotomy y c with h | h | h
  · have m : F * exp (y / p) ≤ 1 := (mono _ _ h.le).trans_eq at_c
    rw [min_eq_right m]
    refine (L y).congr_of_eventuallyEq ?_
    filter_upwards [Iio_mem_nhds h] with x hx using eL x (le_of_lt hx)
  · rw [h, at_c, min_self, ← hasDerivWithinAt_univ, ← Iic_union_Ici (a := c)]
    refine HasDerivWithinAt.union ?_ ?_
    · have d := (L c).hasDerivWithinAt (s := Iic c)
      rw [at_c] at d
      exact d.congr (fun x hx => eL x hx) (eL c le_rfl)
    · exact (hasDerivWithinAt_id c (Ici c)).congr (fun x hx => eR x hx) (eR c le_rfl)
  · have m : 1 ≤ F * exp (y / p) := at_c.symm.le.trans (mono _ _ h.le)
    rw [min_eq_left m]
    refine (hasDerivAt_id y).congr_of_eventuallyEq ?_
    filter_upwards [Ioi_mem_nhds h] with x hx using eR x (le_of_lt hx)

lemma Qst_eq {a b F q : ℝ} (hb : 0 < b) (a0 : 0 < a) (F0 : 0 < F) (q0 : 0 < q) :
    Qst a b F q = exp (Psi (a / b) F (log q)) ∧ fQ a b F q = min 1 (F * exp (log q / (a / b))) := by
  have e1 : q ^ (b / a) = exp (log q / (a / b)) := by
    rw [rpow_def_of_pos q0]; congr 1; field_simp
  have e2 : F ^ (-(a / b)) = exp (-(a / b * log F)) := by
    rw [rpow_def_of_pos F0]; ring_nf
  have c : q < F ^ (-(a / b)) ↔ log q < -(a / b * log F) := by
    rw [e2, log_lt_iff_lt_exp q0]
  refine ⟨?_, by unfold fQ; rw [e1]⟩
  unfold Qst Psi
  by_cases h : q < F ^ (-(a / b))
  · rw [if_pos h, if_pos (c.1 h), e1, e2, ← exp_add]; ring_nf
  · rw [if_neg h, if_neg (mt c.2 h), exp_log q0]

lemma Qst_bd {a b F q : ℝ} (hb : 0 < b) (a0 : 0 < a) (F0 : 0 < F) (q0 : 0 < q) :
    F ^ (-(a / b)) * exp (-(a / b)) ≤ Qst a b F q ∧ Qst a b F q ≤ max (F ^ (-(a / b))) q := by
  have p0 : 0 < a / b := div_pos a0 hb
  have qc : 0 < F ^ (-(a / b)) := rpow_pos_of_pos F0 _
  have f0 : 0 ≤ F * q ^ (b / a) := mul_nonneg F0.le (rpow_nonneg q0.le _)
  unfold Qst
  split_ifs with h
  · have f1 : F * q ^ (b / a) ≤ 1 := by
      have m := rpow_le_rpow q0.le h.le (show 0 ≤ b / a by positivity)
      rw [← rpow_mul F0.le, show -(a / b) * (b / a) = -1 by field_simp, rpow_neg_one] at m
      exact (mul_le_mul_of_nonneg_left m F0.le).trans_eq (mul_inv_cancel₀ F0.ne')
    refine ⟨mul_le_mul_of_nonneg_left (exp_le_exp.2 ?_) qc.le, le_trans (mul_le_of_le_one_right qc.le ?_) (le_max_left _ _)⟩
    · have := mul_le_mul_of_nonneg_left (show 1 - F * q ^ (b / a) ≤ 1 by linarith) p0.le
      linarith
    · rw [exp_le_one_iff, neg_nonpos]; exact mul_nonneg p0.le (by linarith)
  · exact ⟨(mul_le_of_le_one_right qc.le (exp_le_one_iff.2 (by linarith))).trans (not_lt.1 h), le_max_right _ _⟩

lemma corners {h h' : ℝ → ℝ} (d : ∀ t, HasDerivAt h (h' t) t) {K : Set ℝ} (cK : K.Countable) :
    {t | h t ∈ K ∧ h' t ≠ 0}.Countable := by
  have one : ∀ k, {t | h t = k ∧ h' t ≠ 0}.Countable := fun k => by
    have : DiscreteTopology {t | h t = k ∧ h' t ≠ 0} := by
      rw [discreteTopology_subtype_iff]
      intro x hx
      refine (inf_principal_eq_bot).2 ?_
      exact ((d x).eventually_ne (c := k) hx.2).mono fun z hz hm => hz hm.1
    exact countable_coe_iff.1 (TopologicalSpace.separableSpace_iff_countable.1 inferInstance)
  refine (cK.biUnion fun k _ => one k).mono fun t ht => ?_
  exact mem_biUnion ht.1 ⟨rfl, ht.2⟩

lemma corr_deriv (c : Corr) {h h' : ℝ → ℝ} (d : ∀ t, HasDerivAt h (h' t) t) {t : ℝ} (ht : ¬(h t ∈ c.K ∧ h' t ≠ 0)) :
    HasDerivAt (fun t => c.B (h t)) (c.β (h t) * h' t) t := by
  by_cases k : h t ∈ c.K
  · have z : h' t = 0 := not_not.1 fun z => ht ⟨k, z⟩
    rw [z, mul_zero, hasDerivAt_iff_isLittleO]
    have o := hasDerivAt_iff_isLittleO.1 (d t)
    simp only [z, smul_zero, sub_zero] at o ⊢
    refine (Asymptotics.IsBigO.of_bound c.Bb (.of_forall fun x => ?_)).trans_isLittleO o
    simpa only [Real.norm_eq_abs] using c.lip (h x) (h t)
  · exact (c.dB _ k).comp t (d t)

/-! ## The theorem -/
theorem inj_gen {a b F σ v s₀ l : ℝ} (hb : 0 < b) (hab : b < a) (hs : a + b < 1) (b13 : b ≤ 1 / 3) (F0 : 0 < F)
    (σ0 : 0 < σ) (σ1 : σ < a - b) (c : Corr) (C : ℝ → ℝ) (cC : Continuous C)
    (quad : ∀ ρ y U Z : ℝ, let k := 1 - (a - b); let z := (a - b) * (1 - a ^ 2) / a
      0 ≤ C ρ * y ^ 2 + v * (1 - σ) * U ^ 2 + s₀ * (2 * σ - 1) * U * Z + l * σ * Z ^ 2
        + y * ((ρ * k - v - s₀) * U + (s₀ - l - ρ * z) * Z))
    (H : ∀ φ, Pr a b φ → ∀ t, GoodW a b F σ c C (Pp a b (dens φ) t) (Qp a b (dens φ) t) (sl a (dens φ) t) (sl b (dens φ) t)) :
    InjAt a b := by
  intro φ ξ p e lin z
  obtain ⟨Y, CY, bY, bY', dY, inj⟩ := prim_input hb hab.le hs p e lin z
  apply inj
  have A := fun t => adm hb hab hs p t
  have PQ := fun t => PQ_deriv hb hab hs p t
  have G := H φ p
  set P := Pp a b (dens φ) with hP
  set Q := Qp a b (dens φ) with hQ
  set u := sl a (dens φ)
  set w := sl b (dens φ)
  have d0 : 0 < a - b := by linarith
  have a0 : 0 < a := by linarith
  have a1 : a < 1 := by linarith
  have b1 : b < 1 := by linarith
  have L := fun t => (A t).le_one hb b1 a0
  have Ppos := fun t => (A t).P0
  have Qpos := fun t => (A t).Q0
  have cP : Continuous P := continuous_iff_continuousAt.2 fun t => (PQ t).1.continuousAt
  have cQ : Continuous Q := continuous_iff_continuousAt.2 fun t => (PQ t).2.1.continuousAt
  have cw : Continuous w := continuous_iff_continuousAt.2 fun t => (PQ t).2.2.continuousAt
  have cY : Continuous Y := continuous_iff_continuousAt.2 fun t => (dY t).continuousAt
  have mu : Measurable u := by
    have e : u = fun t => 1 - b - deriv P t / P t := funext fun t => by
      rw [(PQ t).1.deriv, mul_div_cancel_left₀ _ (Ppos t).ne']; ring
    rw [e]; exact ((measurable_deriv P).div cP.measurable).const_sub _
  have w0 : ∀ t, 0 < w t := fun t => (A t).w0
  have w1 : ∀ t, w t < 1 := fun t => (A t).wu.trans_lt (A t).u1
  have u0 : ∀ t, 0 < u t := fun t => (w0 t).trans_le (A t).wu
  have Bb0 : 0 ≤ c.Bb := (abs_nonneg _).trans (c.bB 0)
  -- the denominator
  set q : ℝ → ℝ := fun t => Qtl a b F c (P t) (Q t) with hq
  set f : ℝ → ℝ := fun t => fQ a b F (Q t) with hf
  set q' : ℝ → ℝ := fun t => f t * (1 - a - w t) + c.β (log (P t)) * (1 - u t - b) with hq'
  set p0 := a / b with hp0
  have pp : 0 < p0 := div_pos a0 hb
  have eq1 : ∀ t, q t = exp (Psi p0 F (log (Q t))) * exp (c.B (log (P t))) := fun t => by
    simp only [hq, Qtl, (Qst_eq hb a0 F0 (Qpos t)).1, ← hp0]
  have ef : ∀ t, f t = min 1 (F * exp (log (Q t) / p0)) := fun t => by
    simp only [hf, (Qst_eq hb a0 F0 (Qpos t)).2, ← hp0]
  have qpos : ∀ t, 0 < q t := fun t => by rw [eq1]; positivity
  set lo := F ^ (-p0) * exp (-p0) * exp (-c.Bb) with hlo
  have lo0 : 0 < lo := by have := rpow_pos_of_pos F0 (-p0); positivity
  have bq : ∀ t, lo ≤ q t := fun t =>
    mul_le_mul (Qst_bd hb a0 F0 (Qpos t)).1 (exp_le_exp.2 (abs_le.1 (c.bB (log (P t)))).1) (exp_pos _).le
      (by rw [(Qst_eq hb a0 F0 (Qpos t)).1]; positivity)
  have dlogP : ∀ t, HasDerivAt (fun t => log (P t)) (1 - u t - b) t := fun t =>
    ((PQ t).1.log (Ppos t).ne').congr_deriv (by have := (Ppos t).ne'; field_simp)
  set S : Set ℝ := {t | log (P t) ∈ c.K ∧ 1 - u t - b ≠ 0} with hS
  have cS : S.Countable := corners dlogP c.cK
  have cq : Continuous q := by
    rw [show q = _ from funext eq1]
    have cPsi : Continuous (Psi p0 F) := continuous_iff_continuousAt.2 fun y => (Psi_deriv pp F0 y).continuousAt
    have cB : Continuous c.B := by
      refine (LipschitzWith.of_dist_le_mul (K := c.Bb.toNNReal) fun x y => ?_).continuous
      rw [Real.coe_toNNReal _ Bb0, Real.dist_eq, Real.dist_eq]; exact c.lip x y
    exact (Real.continuous_exp.comp (cPsi.comp (cQ.log fun t => (Qpos t).ne'))).mul
      (Real.continuous_exp.comp (cB.comp (cP.log fun t => (Ppos t).ne')))
  have dq : ∀ t, t ∉ S → HasDerivAt q (q t * q' t) t := fun t ht => by
    have dlogQ : HasDerivAt (fun t => log (Q t)) (1 - a - w t) t :=
      ((PQ t).2.1.log (Qpos t).ne').congr_deriv (by
        have := (Qpos t).ne'; field_simp)
    have h := (((Psi_deriv pp F0 (log (Q t))).comp t dlogQ).exp).mul (corr_deriv c dlogP ht).exp
    rw [show q = _ from funext eq1]
    refine h.congr_deriv ?_
    simp only [hq', ef, Function.comp]; ring
  have mf : Measurable f := by
    rw [show f = _ from funext ef]; have := cQ.measurable; fun_prop
  have mβ : Measurable fun t => c.β (log (P t)) := c.mβ.comp (cP.measurable.log)
  have mq' : Measurable q' :=
    (mf.mul (cw.measurable.const_sub _)).add (mβ.mul ((mu.const_sub _).sub_const _))
  have fb : ∀ t, 0 ≤ f t ∧ f t ≤ 1 := fun t => fQ_bd F0 (Qpos t)
  have bq' : ∀ t, |q' t| ≤ 2 + c.Bb * 2 := fun t => by
    refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [abs_mul, abs_of_nonneg (fb t).1]
      refine (mul_le_of_le_one_left (abs_nonneg _) (fb t).2).trans (abs_le.2 ⟨?_, ?_⟩) <;> linarith [w0 t, w1 t]
    · rw [abs_mul]
      refine mul_le_mul (c.bβ _) (abs_le.2 ⟨?_, ?_⟩) (abs_nonneg _) Bb0 <;> linarith [u0 t, (A t).u1]
  -- the two short shifts
  set γa : ℝ → ℝ := fun t => gmA a b F σ c (P t) (Q t) (u t) (w t) with hγa
  set γb : ℝ → ℝ := fun t => gmB a b F σ c (P t) (Q t) (u t) (w t) with hγb
  have ga : ∀ t, -0.99 ≤ γa t ∧ γa t ≤ 0.99 := fun t => (G t).1
  have gb : ∀ t, -0.55 ≤ γb t ∧ γb t ≤ 0.40 := fun t => (G t).2.1
  have mγa : Measurable γa := by
    have := cP.measurable; have := cw.measurable; have := c.mβ
    have e : γa = fun t => σ + (1 - f t) * (1 - a - w t) / 2 - c.β (log (P t)) * (1 - u t - b) / 2 := rfl
    rw [e]; fun_prop
  have mγb : Measurable γb := by
    have := cP.measurable; have := cw.measurable; have := c.mβ
    have e : γb = fun t => -((1 + (a - b) - 2 * σ) - (1 - u t) - f t * w t - (1 - f t) * (1 - a)
        + 2 * (c.β (log (P t)) * (1 - u t - b) / 2)) / 2 := rfl
    rw [e]; fun_prop
  -- the weight
  set D := a - b - σ with hD
  have D0 : 0 < D := by linarith
  set W : ℝ → ℝ := fun t => exp (-(2 * D * t)) / q t with hW
  have W0 : ∀ t, 0 < W t := fun t => div_pos (exp_pos _) (qpos t)
  have cW : Continuous W := Continuous.div (by fun_prop) cq fun t => (qpos t).ne'
  have dW : ∀ t, t ∉ S → HasDerivAt W (W t * (-(2 * D) - q' t)) t := fun t ht => by
    have d1 : HasDerivAt (fun x => exp (-(2 * D * x))) (exp (-(2 * D * t)) * -(2 * D)) t := by
      simpa using (((hasDerivAt_id t).const_mul (2 * D)).neg).exp
    refine (d1.div (dq t ht) (qpos t).ne').congr_deriv ?_
    have := (qpos t).ne'
    simp only [hW]; field_simp
  have mW' : Measurable fun t => -(2 * D) - q' t := mq'.const_sub _
  have bW' : ∀ t, |-(2 * D) - q' t| ≤ 2 * D + (2 + c.Bb * 2) := fun t => by
    refine (abs_sub _ _).trans (add_le_add ?_ (bq' t))
    rw [abs_neg, abs_of_nonneg (by linarith)]
  have wW := Wgt.off cS cW mW' bW' W0 dW
  have eB : PrB (fun t => exp (-(2 * D * t))) 1 (-(2 * D)) (2 * D) :=
    pr_of (fun t => by rw [abs_of_pos (exp_pos _), one_mul, neg_mul]) (fun t => by rw [abs_of_pos (exp_pos _), one_mul])
  -- `L Y`, `R Y`
  obtain ⟨yB, ⟨KU, uB⟩, ⟨KZ, zB⟩, dU, dZ⟩ := pr_Y hb hab.le hs cY bY
  set U := Lf (1 - (a - b)) Y with hU
  set Z := Rf (a - b) Y with hZ
  have cU : Continuous U := continuous_iff_continuousAt.2 fun t => (dU t).continuousAt
  have cZ : Continuous Z := continuous_iff_continuousAt.2 fun t => (dZ t).continuousAt
  have E : ∀ (f g : ℝ → ℝ) (K1 K2 α β : ℝ), Measurable f → Measurable g → a - b ≤ α → a - b ≤ β → PrB f K1 α (1 - a) →
      PrB g K2 β (1 - a) → Integrable (fun t => exp (-(2 * D * t)) * f t * g t) ∧
        Tendsto (fun t => exp (-(2 * D * t)) * f t * g t) atTop (𝓝 0) ∧
        Tendsto (fun t => exp (-(2 * D * t)) * f t * g t) atBot (𝓝 0) := fun f g K1 K2 α β mf mg hα hβ hf hg => by
    have h := pr_prod (pr_prod eB hf le_rfl le_rfl) hg le_rfl le_rfl
    exact ⟨pr_exp (by linarith) (by linarith) (by fun_prop) h, pr_top (by linarith) h, pr_bot (by linarith) h⟩
  have mY' : Measurable (PrimRHS a b P Q Y) := by
    rw [show PrimRHS a b P Q Y = deriv Y from funext fun t => ((dY t).deriv).symm]; exact measurable_deriv Y
  have sq : ∀ f : ℝ → ℝ, Measurable f → (∀ t, |f t| ≤ CY * min (exp ((1 - b) * t)) (exp (-((1 - a) * t)))) →
      Integrable fun t => W t * f t ^ 2 := fun f mf bf => by
    have B := (pr_min bf).2
    refine ((E f f _ _ _ _ mf mf (by linarith) (by linarith) B B).1.bdd_mul (c := 1 / lo) (f := fun t => 1 / q t)
      (cq.measurable.const_div 1).aestronglyMeasurable (.of_forall fun t => ?_)).congr
      (.of_forall fun t => by simp only [hW]; ring)
    rw [norm_of_nonneg (div_nonneg zero_le_one (qpos t).le)]
    exact one_div_le_one_div_of_le lo0 (bq t)
  have i1 := sq Y cY.measurable bY
  have i2 := sq _ mY' bY'
  have wt : ∀ R f : ℝ → ℝ, Continuous R → (∀ t, |R t| ≤ 1) → (Integrable fun t => W t * f t ^ 2) →
      Integrable fun t => W t * R t * f t ^ 2 := fun R f cR bR i =>
    (i.bdd_mul cR.aestronglyMeasurable (.of_forall bR)).congr (.of_forall fun t => by ring)
  have bP : ∀ t, |P t| ≤ 1 := fun t => by rw [abs_of_pos (Ppos t)]; exact (L t).1
  have bQ : ∀ t, |Q t| ≤ 1 := fun t => by rw [abs_of_pos (Qpos t)]; exact (L t).2
  -- the two short channels
  have eha : ∀ t, (-(2 * D) - q' t + (1 - a - w t)) / 2 = γa t - (a - b) := fun t => by
    simp only [hq', hγa, gmA, dlt, hf, hD]; ring
  have ehb : ∀ t, (-(2 * D) - q' t + (1 - u t - b)) / 2 = γb t := fun t => by
    simp only [hq', hγb, gmB, dlt, hf, hD]; ring
  have mha : Measurable fun t => -(2 * D) - q' t + (1 - a - w t) := mW'.add (cw.measurable.const_sub _)
  have mhb : Measurable fun t => -(2 * D) - q' t + (1 - u t - b) := mW'.add ((mu.const_sub _).sub_const _)
  have gap_a : ∀ t, |(a - b) + (-(2 * D) - q' t + (1 - a - w t)) / 2| ≤ 1 - 0.01 := fun t => by
    rw [eha, abs_le]; constructor <;> linarith [ga t]
  have gap_b : ∀ t, |0 + (-(2 * D) - q' t + (1 - u t - b)) / 2| ≤ 1 - 0.01 := fun t => by
    rw [ehb, abs_le]; constructor <;> linarith [gb t]
  set Ka : ℝ → ℝ := fun t => Kbas a (a - b) (-(2 * D) - q' t + (1 - a - w t)) with hKa
  set Kb : ℝ → ℝ := fun t => Ktri b ((-(2 * D) - q' t + (1 - u t - b)) / 2) with hKb
  have kca : KC a (a - b) _ Ka := Or.inl fun _ => rfl
  have kcb : KC b 0 (fun t => -(2 * D) - q' t + (1 - u t - b)) _ := Or.inl fun _ => rfl
  obtain ⟨Ca, hCa⟩ := KC_bd a0 a1 d0.le (by linarith) (by norm_num : (0:ℝ) < 0.01) gap_a kca
  have mKa : Measurable Ka := KC_meas a0 a1 d0.le (by linarith) (by norm_num : (0:ℝ) < 0.01) mha gap_a kca
  obtain ⟨C1, hC1⟩ := KC_bd hb b1 le_rfl one_pos (by norm_num : (0:ℝ) < 0.01) gap_b kcb
  have eKb : ∀ t, Kb t = Kbas b 0 (-(2 * D) - q' t + (1 - u t - b))
      + b * (Dtri (γb t) - Xtri (γb t) ^ 2 / Etri (γb t)) := fun t => by
    simp only [hKb, Kbas, ehb, add_zero, Ktri, Ltri, Hs]
    have e : ∑' i : ℕ, hc b (i + 1) * γb t / (i + 1 + γb t) = γb t * ∑' i : ℕ, hc b (i + 1) / (i + 1 + γb t) := by
      rw [← tsum_mul_left]; exact tsum_congr fun i => by ring
    rw [e]
    have := hb.ne'
    field_simp; ring
  have mKb : Measurable Kb := by
    rw [show Kb = _ from funext eKb]
    refine (KC_meas hb b1 le_rfl one_pos (by norm_num : (0:ℝ) < 0.01) mhb gap_b kcb).add ?_
    unfold Dtri Xtri Etri Dtri
    fun_prop
  have cE : ContinuousOn (fun y => b * (Dtri y - Xtri y ^ 2 / Etri y)) (Icc (-0.55) 0.40) := by
    have cD : ContinuousOn Dtri (Icc (-0.55) 0.40) := by
      unfold Dtri; fun_prop (disch := (intro y hy; exact (by linarith [hy.1] : (0:ℝ) < _).ne'))
    have cX : ContinuousOn Xtri (Icc (-0.55) 0.40) := by unfold Xtri; fun_prop
    have cEt : ContinuousOn Etri (Icc (-0.55) 0.40) := by
      have d : ∀ k c : ℝ, 1 ≤ k → 0 < c → ∀ f : ℝ → ℝ, Continuous f →
          ContinuousOn (fun y => f y / (c * (k + y))) (Icc (-0.55) 0.40) := fun k c hk hc f cf =>
        cf.continuousOn.div (by fun_prop) fun y hy => (mul_pos hc (by linarith [hy.1])).ne'
      have e : ContinuousOn (fun y : ℝ => (1 - y) / 2) (Icc (-0.55) 0.40) := by fun_prop
      exact ((e.sub (d 1 0.44 le_rfl (by norm_num) (fun y => 0.33 ^ 2 * y ^ 2) (by fun_prop))).sub
        (d 2 0.56 (by norm_num) (by norm_num) (fun y => 0.42 ^ 2 * (1 / 2 + y) ^ 2) (by fun_prop))).sub
        (d 3 0.72 (by norm_num) (by norm_num) (fun y => 0.28 ^ 2 * (1 + y) ^ 2) (by fun_prop))
    exact continuousOn_const.mul (cD.sub ((cX.pow 2).div cEt fun y hy => (Etri_pos hy.1 hy.2).ne'))
  obtain ⟨C2, hC2⟩ := isCompact_Icc.exists_bound_of_continuousOn cE
  have hCb : ∀ t, |Kb t| ≤ C1 + C2 := fun t => by
    rw [eKb]; exact (abs_add_le _ _).trans (add_le_add (hC1 t) (hC2 _ ⟨(gb t).1, (gb t).2⟩))
  have iK : ∀ K : ℝ → ℝ, ∀ C, Measurable K → (∀ t, |K t| ≤ C) → ∀ R : ℝ → ℝ, Continuous R → (∀ t, |R t| ≤ 1) →
      Integrable fun t => W t * R t * K t * Y t ^ 2 := fun K C mK bK R cR bR =>
    ((wt R Y cR bR i1).bdd_mul mK.aestronglyMeasurable (.of_forall bK)).congr (.of_forall fun t => by ring)
  have ca := short_gen 0 a0 a1 d0.le (by norm_num : (0:ℝ) < 0.01) (wW.mul (.of (C := 1)
    (fun t => abs_le.2 ⟨by linarith [w1 t], by linarith [w0 t]⟩) Qpos fun t => (PQ t).2.1)) dY (by linarith) gap_a
    (wt Q Y cQ bQ i1) (wt Q _ cQ bQ i2)
  have cb := short_tri hb b13 (wW.mul (.of (C := 1)
    (fun t => abs_le.2 ⟨by linarith [(A t).u1], by linarith [u0 t]⟩) Ppos fun t => (PQ t).1)) dY (fun t => by
      rw [ehb]; exact ⟨by linarith [(gb t).1], (gb t).2, Etri_pos (gb t).1 (gb t).2⟩)
    (wt P Y cP bP i1) (wt P _ cP bP i2) (iK Kb _ mKb hCb P cP bP)
  -- the boundary term
  have Ga := Gamma_pos_of_pos (show (0:ℝ) < 2 - a by linarith)
  set m : ℝ → ℝ := fun t => exp (-(2 * D * t)) * (a / Gamma (2 - a)) with hm
  have m0 : ∀ t, 0 < m t := fun t => mul_pos (exp_pos _) (div_pos a0 Ga)
  have uu := (E U U _ _ _ _ cU.measurable cU.measurable (by linarith) (by linarith) uB uB).2
  have uz := (E U Z _ _ _ _ cU.measurable cZ.measurable (by linarith) le_rfl uB zB).2
  have zz := (E Z Z _ _ _ _ cZ.measurable cZ.measurable le_rfl le_rfl zB zB).2
  have lim : ∀ l' : Filter ℝ, Tendsto (fun t => exp (-(2 * D * t)) * U t * U t) l' (𝓝 0) →
      Tendsto (fun t => exp (-(2 * D * t)) * U t * Z t) l' (𝓝 0) → Tendsto (fun t => exp (-(2 * D * t)) * Z t * Z t) l' (𝓝 0) →
      Tendsto (fun t => m t * (-v * U t ^ 2 / 2 + s₀ * U t * Z t + l * Z t ^ 2 / 2)) l' (𝓝 0) := fun l' h1 h2 h3 => by
    have h := (((h1.const_mul (-v / 2)).add (h2.const_mul s₀)).add (h3.const_mul (l / 2))).mul_const (a / Gamma (2 - a))
    simp only [mul_zero, add_zero, zero_mul] at h
    exact h.congr fun t => by simp only [hm]; ring
  refine prim_test (W := W) (W' := fun t => -(2 * D) - q' t) (Ka := Ka) (Kb := Kb) (p := 0)
    (C := max (max Ca (C1 + C2)) (max (2 * D + (2 + c.Bb * 2)) CY))
    (F := fun t => m t * (-v * U t ^ 2 / 2 + s₀ * U t * Z t + l * Z t ^ 2 / 2))
    (F' := fun t => m t * (-(2 * D) * (-v * U t ^ 2 / 2 + s₀ * U t * Z t + l * Z t ^ 2 / 2)
      - v * U t * (Y t - (1 - (a - b)) * U t) + s₀ * ((Y t - (1 - (a - b)) * U t) * Z t + U t * ((a - b) * Z t - Y t))
      + l * Z t * ((a - b) * Z t - Y t)))
    (c := fun t => m t * (Gamma (2 - a) / a * (Ka t * Q t / Gamma (2 - a) + Kb t * P t / Gamma (2 - b)
      + (2 * D + q' t) / 2) / q t - C (Q t / q t)))
    (by linarith) (by linarith) cP cQ bP bQ wW
    (fun t => (bW' t).trans ((le_max_left _ _).trans (le_max_right _ _))) (fun t => ?_) mKa mKb
    (fun t => (hCa t).trans ((le_max_left _ _).trans (le_max_left _ _)))
    (fun t => (hCb t).trans ((le_max_right _ _).trans (le_max_left _ _))) dY i1 i2 ca.1
    (ca.2.2 Ka 0 0 0 0 (iK Ka _ mKa hCa Q cQ bQ) fun t a' y B => ?_) cb.1 cb.2 (fun t => ?_)
    (lim _ uu.1 uz.1 zz.1) (by simpa only [min_self] using (lim _ uu.2 uz.2 zz.2).min (tendsto_const_nhds (x := (0:ℝ))))
    (fun t => ?_) (fun t => ?_)
  · exact (pr_bdd (by linarith) (by linarith) bY' t).trans ((le_max_right _ _).trans (le_max_right _ _))
  · refine le_of_eq ?_
    simp only [hKa, Kbas, Finset.sum_range_zero]; ring
  · have d1 : HasDerivAt m (m t * -(2 * D)) t := by
      have h : HasDerivAt (fun x => exp (-(2 * D * x))) (exp (-(2 * D * t)) * -(2 * D)) t := by
        simpa using (((hasDerivAt_id t).const_mul (2 * D)).neg).exp
      exact (h.mul_const (a / Gamma (2 - a))).congr_deriv (by simp only [hm]; ring)
    refine (d1.fun_mul (((((dU t).fun_pow 2).const_mul (-v)).div_const 2).fun_add (((dU t).const_mul s₀).fun_mul (dZ t))
      |>.fun_add ((((dZ t).fun_pow 2).const_mul l).div_const 2))).congr_deriv ?_
    push_cast; ring
  · -- the scalar obligation
    refine mul_pos (m0 t) (sub_pos.2 ?_)
    rw [lt_div_iff₀ (qpos t), mul_comm]
    refine lt_of_lt_of_eq (G t).2.2 ?_
    have eA : Ka t = 1 - a ^ 2 - a + (γa t - (a - b)) * Hs a (γa t) := by
      simp only [hKa, Kbas, eha]
      rw [Hs, ← tsum_mul_left]
      refine congrArg _ (tsum_congr fun i => ?_)
      rw [show (i:ℝ) + 1 + (a - b) + (γa t - (a - b)) = i + 1 + γa t by ring]; ring
    have Gb := (Gamma_pos_of_pos (show (0:ℝ) < 2 - b by linarith)).ne'
    have Ga' := Ga.ne'
    have a00 := a0.ne'
    have eB' : Kb t = Ktri b (γb t) := by simp only [hKb, ehb]
    rw [eA, eB']
    simp only [Ncost, etaB, hγa, hγb, hq', hf, dlt, hD]
    field_simp
    ring
  have key := mul_nonneg (m0 t).le (quad (Q t / q t) (Y t) (U t) (Z t))
  have q0 := (qpos t).ne'
  have a00 := a0.ne'
  have Ga' := Ga.ne'
  have eW : W t = m t * (Gamma (2 - a) / a) / q t := by simp only [hW, hm]; field_simp
  rw [eW]
  refine (le_add_of_nonneg_right key).trans_eq ?_
  field_simp
  ring

/-- the same, for an obligation that uses only the values at the point -/
theorem inj_both {a b F σ v s₀ l : ℝ} (hb : 0 < b) (hab : b < a) (hs : a + b < 1) (b13 : b ≤ 1 / 3) (F0 : 0 < F)
    (σ0 : 0 < σ) (σ1 : σ < a - b) (c : Corr) (C : ℝ → ℝ) (cC : Continuous C)
    (quad : ∀ ρ y U Z : ℝ, let k := 1 - (a - b); let z := (a - b) * (1 - a ^ 2) / a
      0 ≤ C ρ * y ^ 2 + v * (1 - σ) * U ^ 2 + s₀ * (2 * σ - 1) * U * Z + l * σ * Z ^ 2
        + y * ((ρ * k - v - s₀) * U + (s₀ - l - ρ * z) * Z))
    (H : ∀ P q u w M : ℝ, Pt a b P q u w M → GoodW a b F σ c C P q u w) : InjAt a b :=
  inj_gen hb hab hs b13 F0 σ0 σ1 c C cC quad fun _ p t => H _ _ _ _ _ ⟨adm hb hab hs p t, fun c0 c1 c00 c10 tan =>
    ⟨ceil_tan hb hab hs p c00 c10 tan t, slope_W hb hab hs p (fun s => ceil_tan hb hab hs p c00 c10 tan s) t⟩⟩

/-! ## The two choices of the quadratic form -/
/-- (R): the rank-one choice, facts given per profile -/
theorem inj_rank_gen {a b F : ℝ} (hb : 0 < b) (hab : b < a) (hs : a + b < 1) (b13 : b ≤ 1 / 3) (F0 : 0 < F) (c : Corr)
    (kz : (a - b) * (1 - a ^ 2) / a < 1 - (a - b)) (t1 : 1 / a - a < 1)
    (H : ∀ φ, Pr a b φ → ∀ t, let k := 1 - (a - b); let z := (a - b) * (1 - a ^ 2) / a
      GoodW a b F (z / (k + z)) c (fun ρ => (k + z) ^ 2 / (4 * (k - z)) * (1 - ρ) ^ 2)
        (Pp a b (dens φ) t) (Qp a b (dens φ) t) (sl a (dens φ) t) (sl b (dens φ) t)) : InjAt a b := by
  set k := 1 - (a - b) with hk
  set z := (a - b) * (1 - a ^ 2) / a with hz
  have a0 : 0 < a := by linarith
  have d0 : 0 < a - b := by linarith
  have z0 : 0 < z := by
    have : 0 < 1 - a ^ 2 := by nlinarith
    positivity
  have k0 : 0 < k := by linarith
  have kz0 : 0 < k + z := by linarith
  have kmz : 0 < k - z := by linarith
  have σd : z / (k + z) < a - b := by
    rw [div_lt_iff₀ kz0]
    have e : (a - b) * (k + z) - z = (a - b) * k * (1 - (1 / a - a)) := by
      rw [hz, hk]; field_simp; ring
    have : 0 < (a - b) * k * (1 - (1 / a - a)) := mul_pos (mul_pos d0 k0) (by linarith)
    linarith
  refine inj_gen (v := k - 2 * k * z / (k + z)) (s₀ := 2 * k * z / (k + z)) (l := 2 * k * z / (k + z) - z)
    hb hab hs b13 F0 (div_pos z0 kz0) σd c (fun ρ => (k + z) ^ 2 / (4 * (k - z)) * (1 - ρ) ^ 2) (by fun_prop)
    (fun ρ y U Z => ?_) fun φ p t => H φ p t
  simp only [← hk, ← hz]
  have m := kz0.ne'
  have n := kmz.ne'
  have e : (k + z) ^ 2 / (4 * (k - z)) * (1 - ρ) ^ 2 * y ^ 2 + (k - 2 * k * z / (k + z)) * (1 - z / (k + z)) * U ^ 2
        + 2 * k * z / (k + z) * (2 * (z / (k + z)) - 1) * U * Z + (2 * k * z / (k + z) - z) * (z / (k + z)) * Z ^ 2
        + y * ((ρ * k - (k - 2 * k * z / (k + z)) - 2 * k * z / (k + z)) * U
            + (2 * k * z / (k + z) - (2 * k * z / (k + z) - z) - ρ * z) * Z)
      = (k - z) / (k + z) ^ 2 * (k * U - z * Z - (k + z) ^ 2 / (2 * (k - z)) * (1 - ρ) * y) ^ 2 := by
    field_simp; ring
  rw [e]
  exact mul_nonneg (div_nonneg kmz.le (sq_nonneg _)) (sq_nonneg _)

/-- (R): the rank-one choice -/
theorem inj_rank {a b F : ℝ} (hb : 0 < b) (hab : b < a) (hs : a + b < 1) (b13 : b ≤ 1 / 3) (F0 : 0 < F) (c : Corr)
    (kz : (a - b) * (1 - a ^ 2) / a < 1 - (a - b)) (t1 : 1 / a - a < 1)
    (H : ∀ P q u w M : ℝ, Pt a b P q u w M →
      let k := 1 - (a - b); let z := (a - b) * (1 - a ^ 2) / a
      Good a b F (z / (k + z)) c (fun ρ => (k + z) ^ 2 / (4 * (k - z)) * (1 - ρ) ^ 2) P q u w) : InjAt a b :=
  inj_rank_gen hb hab hs b13 F0 c kz t1 fun _ p t => (H _ _ _ _ _ ⟨adm hb hab hs p t, fun c0 c1 c00 c10 tan =>
    ⟨ceil_tan hb hab hs p c00 c10 tan t, slope_W hb hab hs p (fun s => ceil_tan hb hab hs p c00 c10 tan s) t⟩⟩).w

/-- (H): the half shift -/
theorem inj_half {a b F v s₀ l : ℝ} (hb : 0 < b) (hab : b < a) (hs : a + b < 1) (b13 : b ≤ 1 / 3) (F0 : 0 < F)
    (c : Corr) (d : 1 / 2 < a - b) (v0 : 0 < v) (l0 : 0 < l)
    (H : ∀ P q u w M : ℝ, Pt a b P q u w M →
      let k := 1 - (a - b); let z := (a - b) * (1 - a ^ 2) / a
      Good a b F (1 / 2) c (fun ρ => (ρ * k - v - s₀) ^ 2 / (2 * v) + (s₀ - l - ρ * z) ^ 2 / (2 * l)) P q u w) :
    InjAt a b := by
  refine inj_both (v := v) (s₀ := s₀) (l := l) hb hab hs b13 F0 (by norm_num : (0:ℝ) < 1/2) d c _ (by fun_prop)
    (fun ρ y U Z => ?_) fun _ _ _ _ _ h => (H _ _ _ _ _ h).w
  intro k z
  have m := v0.ne'
  have n := l0.ne'
  have e : ((ρ * k - v - s₀) ^ 2 / (2 * v) + (s₀ - l - ρ * z) ^ 2 / (2 * l)) * y ^ 2 + v * (1 - 1 / 2) * U ^ 2
        + s₀ * (2 * (1 / 2) - 1) * U * Z + l * (1 / 2) * Z ^ 2 + y * ((ρ * k - v - s₀) * U + (s₀ - l - ρ * z) * Z)
      = v / 2 * (U + (ρ * k - v - s₀) * y / v) ^ 2 + l / 2 * (Z + (s₀ - l - ρ * z) * y / l) ^ 2 := by
    field_simp; ring
  rw [e]
  positivity
end
end Smol1
