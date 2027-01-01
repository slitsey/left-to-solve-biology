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
theorem inj_both {a b F σ v s₀ l : ℝ} (hb : 0 < b) (hab : b < a) (hs : a + b < 1) (b13 : b ≤ 1 / 3) (F0 : 0 < F)
    (σ0 : 0 < σ) (σ1 : σ < a - b) (c : Corr) (C : ℝ → ℝ) (cC : Continuous C)
    (quad : ∀ ρ y U Z : ℝ, let k := 1 - (a - b); let z := (a - b) * (1 - a ^ 2) / a
      0 ≤ C ρ * y ^ 2 + v * (1 - σ) * U ^ 2 + s₀ * (2 * σ - 1) * U * Z + l * σ * Z ^ 2
        + y * ((ρ * k - v - s₀) * U + (s₀ - l - ρ * z) * Z))
    (H : ∀ P q u w M : ℝ, Pt a b P q u w M → Good a b F σ c C P q u w) : InjAt a b := by
  intro φ ξ p e lin z
  obtain ⟨Y, CY, bY, bY', dY, inj⟩ := prim_input hb hab hs p e lin z
  apply inj
  have A := fun t => adm hb hab hs p t
  have PQ := fun t => PQ_deriv hb hab hs p t
  have G : ∀ t, Good a b F σ c C (Pp a b (dens φ) t) (Qp a b (dens φ) t) (sl a (dens φ) t) (sl b (dens φ) t) := fun t =>
    H _ _ _ _ _ ⟨A t, fun c0 c1 c00 c10 tan => ⟨ceil_tan hb hab hs p c00 c10 tan t,
      slope_W hb hab hs p (fun s => ceil_tan hb hab hs p c00 c10 tan s) t⟩⟩
  set P := Pp a b (dens φ) with hP
  set Q := Qp a b (dens φ) with hQ
  set u := sl a (dens φ)
  set w := sl b (dens φ)
  have d0 : 0 < a - b := by linarith
  have a0 : 0 < a := by linarith
  have a1 : a < 1 := by linarith
  have b1 : b < 1 := by linarith
  have m0 : 0 < 1 - b := by linarith
  have n0 : 0 < 1 - a := by linarith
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
  have P1 : ∀ t, P t ≤ 1 := fun t => by
    by_contra h
    have h' := not_le.1 h
    have : (1:ℝ) ≤ (2 * P t) ^ (b / (1 - b)) := Real.one_le_rpow (by linarith) (div_nonneg hb.le m0.le)
    have := (le_mul_of_one_le_right (A t).P0.le this).trans (A t).Pw
    linarith [(A t).wu, (A t).u1]
  have Q1 : ∀ t, Q t ≤ 1 := fun t => by
    refine (A t).Q2.trans ?_
    rw [div_le_one (lt_min (by positivity) two_pos)]
    exact le_min (Real.one_le_rpow (by norm_num) a0.le) one_le_two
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
  set hi := max (F ^ (-p0)) 1 * exp c.Bb with hhi
  have bq : ∀ t, lo ≤ q t ∧ q t ≤ hi := fun t => by
    have h := Qst_bd hb a0 F0 (Qpos t)
    have B := abs_le.1 (c.bB (log (P t)))
    rw [← hp0] at h
    have s0 : 0 ≤ Qst a b F (Q t) := le_trans (by have := rpow_pos_of_pos F0 (-p0); positivity) h.1
    exact ⟨mul_le_mul h.1 (exp_le_exp.2 B.1) (exp_pos _).le s0,
      mul_le_mul (h.2.trans (max_le_max le_rfl (Q1 t))) (exp_le_exp.2 B.2) (exp_pos _).le
        (zero_le_one.trans (le_max_right _ _))⟩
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
  have gb : ∀ t, -0.43 ≤ γb t ∧ γb t ≤ 0.40 := fun t => (G t).2.1
  have mγa : Measurable γa := by
    have := cP.measurable; have := cw.measurable; have := c.mβ
    have e : γa = fun t => σ + (1 - f t) * (1 - a - w t) / 2 - c.β (log (P t)) * (1 - u t - b) / 2 := rfl
    rw [e]; fun_prop
  have mγb : Measurable γb := by
    have := cP.measurable; have := cw.measurable; have := c.mβ
    have e : γb = fun t => -((1 + (a - b) - 2 * σ) - (1 - u t) - f t * w t - (1 - f t) * (1 - a)
        + 2 * (c.β (log (P t)) * (1 - u t - b) / 2)) / 2 := rfl
    rw [e]; fun_prop
  set Ka : ℝ → ℝ := fun t => Kbas a (a - b) (2 * (γa t - (a - b))) with hKa
  set Kb : ℝ → ℝ := fun t => Ktri b (γb t) with hKb
  have ha2 : ∀ t, (a - b) + 2 * (γa t - (a - b)) / 2 = γa t := fun t => by ring
  have hb2 : ∀ t, (0:ℝ) + 2 * γb t / 2 = γb t := fun t => by ring
  have gap_a : ∀ t, |(a - b) + 2 * (γa t - (a - b)) / 2| ≤ 1 - 0.01 := fun t => by
    rw [ha2, abs_le]; constructor <;> linarith [ga t]
  have gap_b : ∀ t, |(0:ℝ) + 2 * γb t / 2| ≤ 1 - 0.01 := fun t => by
    rw [hb2, abs_le]; constructor <;> linarith [gb t]
  have kca : KC a (a - b) (fun t => 2 * (γa t - (a - b))) Ka := Or.inl fun _ => rfl
  have kcb : KC b 0 (fun t => 2 * γb t) (fun t => Kbas b 0 (2 * γb t)) := Or.inl fun _ => rfl
  obtain ⟨Ca, hCa⟩ := KC_bd a0 a1 d0.le (by linarith) (by norm_num : (0:ℝ) < 0.01) gap_a kca
  have mKa : Measurable Ka := KC_meas a0 a1 d0.le (by linarith) (by norm_num : (0:ℝ) < 0.01)
    (h := fun t => 2 * (γa t - (a - b))) ((mγa.sub_const _).const_mul _) gap_a kca
  obtain ⟨C1, hC1⟩ := KC_bd hb b1 le_rfl one_pos (by norm_num : (0:ℝ) < 0.01) gap_b kcb
  have eKb : ∀ t, Kb t = Kbas b 0 (2 * γb t) + b * (Dtri (γb t) - Xtri (γb t) ^ 2 / Etri (γb t)) := fun t => by
    have e : ∑' i : ℕ, hc b (i + 1) * (2 * γb t / 2) / (i + 1 + 0 + 2 * γb t / 2) = γb t * Hs b (γb t) := by
      rw [Hs, ← tsum_mul_left]; refine tsum_congr fun i => ?_
      rw [add_zero, show 2 * γb t / 2 = γb t by ring]; ring
    simp only [hKb, Ktri, Ltri, Kbas, e]
    have := hb.ne'
    field_simp; ring
  have mKb : Measurable Kb := by
    rw [show Kb = _ from funext eKb]
    refine (KC_meas hb b1 le_rfl one_pos (by norm_num : (0:ℝ) < 0.01) (h := fun t => 2 * γb t)
      (mγb.const_mul _) gap_b kcb).add ?_
    unfold Dtri Xtri Etri Dtri
    fun_prop
  have cE : ContinuousOn (fun y => b * (Dtri y - Xtri y ^ 2 / Etri y)) (Icc (-0.43) 0.40) := by
    have n1 : ∀ y ∈ Icc (-0.43 : ℝ) 0.40, 1 + y ≠ 0 ∧ 2 + y ≠ 0 ∧ 3 + y ≠ 0 := fun y hy =>
      ⟨by linarith [hy.1], by linarith [hy.1], by linarith [hy.1]⟩
    have cD : ContinuousOn Dtri (Icc (-0.43) 0.40) := by
      unfold Dtri
      refine ((ContinuousOn.div (by fun_prop) (by fun_prop) fun y hy => (n1 y hy).1).add
        (ContinuousOn.div (by fun_prop) (by fun_prop) fun y hy => (n1 y hy).2.1)).add
        (ContinuousOn.div (by fun_prop) (by fun_prop) fun y hy => (n1 y hy).2.2)
    have cX : ContinuousOn Xtri (Icc (-0.43) 0.40) := by unfold Xtri; fun_prop
    have cEt : ContinuousOn Etri (Icc (-0.43) 0.40) := by
      unfold Etri
      refine (((ContinuousOn.sub (by fun_prop) (ContinuousOn.div (by fun_prop) (by fun_prop) fun y hy => ?_)).sub
        (ContinuousOn.div (by fun_prop) (by fun_prop) fun y hy => ?_)).sub
        (ContinuousOn.div (by fun_prop) (by fun_prop) fun y hy => ?_))
      · exact mul_ne_zero (by norm_num) (n1 y hy).1
      · exact mul_ne_zero (by norm_num) (n1 y hy).2.1
      · exact mul_ne_zero (by norm_num) (n1 y hy).2.2
    exact (cD.sub ((cX.pow 2).div cEt fun y hy => (Etri_pos hy.1 hy.2).ne')).const_smul b
  obtain ⟨C2, hC2⟩ := isCompact_Icc.exists_bound_of_continuousOn cE
  have hCb : ∀ t, |Kb t| ≤ C1 + C2 := fun t => by
    rw [eKb]
    exact (abs_add_le _ _).trans (add_le_add (hC1 t) (by simpa only [Real.norm_eq_abs] using hC2 _ ⟨(gb t).1, (gb t).2⟩))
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
  have CY0 : 0 ≤ CY := by
    have := (abs_nonneg _).trans (bY 0); simpa using this
  have sq : ∀ (R V : ℝ → ℝ), Continuous R → (∀ t, 0 < R t) → (∀ t, R t ≤ 1) → AEStronglyMeasurable V volume →
      (∀ t, |V t| ≤ CY * min (exp ((1 - b) * t)) (exp (-((1 - a) * t)))) → Integrable fun t => W t * R t * V t ^ 2 := by
    intro R V cR R0 R1 mV bV
    set ε := min (1 - b - D) (1 - a) with hε
    have ε0 : 0 < ε := lt_min (by linarith) n0
    refine int_exp2 (((cW.mul cR).aestronglyMeasurable).mul (mV.pow 2)) (K := CY^2 / lo) ε0 ?_ ?_
    all_goals
      intro t ht
      rw [abs_of_nonneg (mul_nonneg (mul_nonneg (W0 t).le (R0 t).le) (sq_nonneg _))]
    all_goals
      have h2 : W t * R t ≤ exp (-(2 * D * t)) / lo :=
        (mul_le_of_le_one_right (W0 t).le (R1 t)).trans
          (div_le_div_of_nonneg_left (exp_pos _).le lo0 (bq t).1)
    · have h1 : V t ^ 2 ≤ (CY * exp ((1 - b) * t)) ^ 2 := by
        rw [← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) ((bV t).trans (mul_le_mul_of_nonneg_left (min_le_left _ _) CY0)) 2
      refine (mul_le_mul h2 h1 (sq_nonneg _) (div_nonneg (exp_pos _).le lo0.le)).trans ?_
      have e : exp (-(2 * D * t)) / lo * (CY * exp ((1 - b) * t)) ^ 2 = CY^2 / lo * exp (2 * (1 - b - D) * t) := by
        rw [show 2 * (1 - b - D) * t = -(2 * D * t) + ((2:ℕ):ℝ) * ((1 - b) * t) by push_cast; ring, exp_add, exp_nat_mul]
        ring
      rw [e]
      refine mul_le_mul_of_nonneg_left (exp_le_exp.2 ?_) (div_nonneg (sq_nonneg _) lo0.le)
      have : ε ≤ 2 * (1 - b - D) := (min_le_left _ _).trans (by linarith)
      exact mul_le_mul_of_nonpos_right this ht
    · have h1 : V t ^ 2 ≤ (CY * exp (-((1 - a) * t))) ^ 2 := by
        rw [← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) ((bV t).trans (mul_le_mul_of_nonneg_left (min_le_right _ _) CY0)) 2
      refine (mul_le_mul h2 h1 (sq_nonneg _) (div_nonneg (exp_pos _).le lo0.le)).trans ?_
      have e : exp (-(2 * D * t)) / lo * (CY * exp (-((1 - a) * t))) ^ 2 = CY^2 / lo * exp (-(2 * (1 - a + D) * t)) := by
        rw [show -(2 * (1 - a + D) * t) = -(2 * D * t) + ((2:ℕ):ℝ) * (-((1 - a) * t)) by push_cast; ring,
          exp_add, exp_nat_mul]
        ring
      rw [e]
      refine mul_le_mul_of_nonneg_left (exp_le_exp.2 (neg_le_neg ?_)) (div_nonneg (sq_nonneg _) lo0.le)
      have : ε ≤ 2 * (1 - a + D) := (min_le_right _ _).trans (by linarith)
      exact mul_le_mul_of_nonneg_right this ht
  have mY' : AEStronglyMeasurable (PrimRHS a b P Q Y) volume := by
    rw [show PrimRHS a b P Q Y = deriv Y from funext fun t => ((dY t).deriv).symm]
    exact (measurable_deriv Y).aestronglyMeasurable
  have i1a := sq Q Y cQ Qpos Q1 cY.aestronglyMeasurable bY
  have i2a := sq Q _ cQ Qpos Q1 mY' bY'
  have i1b := sq P Y cP Ppos P1 cY.aestronglyMeasurable bY
  have i2b := sq P _ cP Ppos P1 mY' bY'
  -- channel a
  set Ma : ℝ → ℝ := fun t => W t * Q t with hMa
  set ha : ℝ → ℝ := fun t => -(2 * D) - q' t + (1 - a - w t) with hha
  have dMa : ∀ t, t ∉ S → HasDerivAt Ma (Ma t * ha t) t := fun t ht =>
    ((dW t ht).mul (PQ t).2.1).congr_deriv (by
      change _ = W t * Q t * ha t
      simp only [hha]; change _ * Q t + W t * (Q t * (1 - a - w t)) = _; ring)
  have eha : ∀ t, ha t / 2 = γa t - (a - b) := fun t => by
    simp only [hha, hq', hγa, gmA, dlt, hf, hD]; ring
  have mha : Measurable ha := (mq'.const_sub _).add (cw.measurable.const_sub _)
  obtain ⟨_, _, _, ia, iT, _, _, le, _⟩ := pr_shortO (j := a) (τ := a - b) (δ := 0.01) a0 a1 d0.le (by linarith)
    (by norm_num) (M := Ma) (M' := ha) (fun t => mul_pos (W0 t) (Qpos t)) cS (cW.mul cQ) mha dMa dY
    (fun t => by rw [eha]; linarith [ga t]) (fun t => by rw [eha]; linarith [ga t]) i1a i2a
  have sa : ∫ t, W t * Q t * Ka t * Y t ^ 2 ≤ ∫ t, W t * Q t * Y t * ((1 - a ^ 2 - a) * Y t
      + ∑' i : ℕ, hc a (i + 1) * (Y t - (i + 1 + (a - b)) * Rf (i + 1 + (a - b)) Y t)) := by
    have x := i1a.const_mul (1 - a ^ 2 - a)
    have el : ∫ t, W t * Q t * Ka t * Y t ^ 2 = (1 - a ^ 2 - a) * (∫ t, Ma t * Y t ^ 2)
        + ∫ t, Ma t * Y t ^ 2 * ∑' i : ℕ, hc a (i + 1) * (ha t / 2) / (i + 1 + (a - b) + ha t / 2) := by
      rw [← integral_const_mul]
      erw [← integral_add x iT]
      congr 1; funext t
      have e : 2 * (γa t - (a - b)) / 2 = ha t / 2 := by rw [eha]; ring
      simp only [hKa, Kbas, e, hMa]; ring
    have er : ∫ t, W t * Q t * Y t * ((1 - a ^ 2 - a) * Y t
          + ∑' i : ℕ, hc a (i + 1) * (Y t - (i + 1 + (a - b)) * Rf (i + 1 + (a - b)) Y t))
        = (1 - a ^ 2 - a) * (∫ t, Ma t * Y t ^ 2)
          + ∫ t, Ma t * Y t * ∑' i : ℕ, hc a (i + 1) * (Y t - (i + 1 + (a - b)) * Rf (i + 1 + (a - b)) Y t) := by
      rw [← integral_const_mul]
      erw [← integral_add x ia]
      congr 1; funext t; simp only [hMa]; ring
    rw [el, er]
    exact add_le_add le_rfl le
  -- channel b
  set Mb : ℝ → ℝ := fun t => W t * P t with hMb
  set hbb : ℝ → ℝ := fun t => -(2 * D) - q' t + (1 - u t - b) with hhb
  have dMb : ∀ t, t ∉ S → HasDerivAt Mb (Mb t * hbb t) t := fun t ht =>
    ((dW t ht).mul (PQ t).1).congr_deriv (by
      change _ = W t * P t * hbb t
      simp only [hhb]; change _ * P t + W t * (P t * (1 - u t - b)) = _; ring)
  have ehb : ∀ t, hbb t / 2 = γb t := fun t => by
    simp only [hhb, hq', hγb, gmB, dlt, hf, hD]; ring
  have mhb : Measurable hbb := (mq'.const_sub _).add ((mu.const_sub _).sub_const _)
  have iK : Integrable fun t => Mb t * Ktri b (hbb t / 2) * Y t ^ 2 := by
    refine (i1b.bdd_mul (c := C1 + C2) (f := Kb) mKb.aestronglyMeasurable
      (.of_forall fun t => (Real.norm_eq_abs _).le.trans (hCb t))).congr (.of_forall fun t => ?_)
    simp only [ehb, hKb, hMb]; ring
  have cb := short_tri (b := b) hb b13 cS (cW.mul cP) mhb (fun t => mul_pos (W0 t) (Ppos t)) dMb dY
    (fun t => by rw [ehb]; exact gb t) i1b i2b iK
  have eK : (fun t => Ktri b (hbb t / 2)) = Kb := funext fun t => by rw [ehb]
  rw [eK] at cb
  set CC := max (max (2 + c.Bb * 2) hi) (max (max Ca (C1 + C2)) (max CY 1)) with hCC
  have k1 : 2 + c.Bb * 2 ≤ CC := le_trans (le_max_left _ _) (le_max_left _ _)
  have k2 : hi ≤ CC := le_trans (le_max_right _ _) (le_max_left _ _)
  have k3 : Ca ≤ CC := le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_max_right _ _))
  have k4 : C1 + C2 ≤ CC := le_trans (le_max_right _ _) (le_trans (le_max_left _ _) (le_max_right _ _))
  have k5 : CY ≤ CC := le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _))
  have k6 : 1 ≤ CC := le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _))
  refine prim_bothO hb hab hs (P := P) (Q := Q) (q := q) (q' := q') (Ka := Ka) (Kb := Kb) (Cst := fun t => C (Q t / q t))
    (σ := σ) (v := v) (s₀ := s₀) (l := l) (C := CC) (δ := lo) σ0 σ1
    (fun t => ⟨Ppos t, (P1 t).trans k6, Qpos t, (Q1 t).trans k6⟩) cP cQ dY
    (fun t => (bY t).trans (mul_le_mul_of_nonneg_right k5 (le_min (exp_pos _).le (exp_pos _).le)))
    lo0 (fun t => ⟨(bq t).1, (bq t).2.trans k2⟩) cS cq mq' dq (fun t => (bq' t).trans k1) ia cb.2
    (fun t => ⟨(hCa t).trans k3, (hCb t).trans k4⟩) mKa mKb sa cb.1 (fun t y U Z => quad _ y U Z) (fun t => ?_)
  have h := (G t).2.2
  refine lt_of_lt_of_eq h ?_
  have eA : Ka t = 1 - a ^ 2 - a + (γa t - (a - b)) * Hs a (γa t) := by
    simp only [hKa, Kbas]
    rw [Hs, ← tsum_mul_left]
    refine congrArg _ (tsum_congr fun i => ?_)
    rw [show 2 * (γa t - (a - b)) / 2 = γa t - (a - b) by ring,
      show (i:ℝ) + 1 + (a - b) + (γa t - (a - b)) = i + 1 + γa t by ring]
    ring
  have eqq : Qtl a b F c (P t) (Q t) = q t := rfl
  have Ga := (Gamma_pos_of_pos (show (0:ℝ) < 2 - a by linarith)).ne'
  have Gb := (Gamma_pos_of_pos (show (0:ℝ) < 2 - b by linarith)).ne'
  have a00 := a0.ne'
  rw [eA]
  simp only [Ncost, etaB, hKb, hγa, hγb, hq', hf, dlt]
  field_simp
  ring

/-! ## The two choices of the quadratic form -/
/-- (R): the rank-one choice -/
theorem inj_rank {a b F : ℝ} (hb : 0 < b) (hab : b < a) (hs : a + b < 1) (b13 : b ≤ 1 / 3) (F0 : 0 < F) (c : Corr)
    (kz : (a - b) * (1 - a ^ 2) / a < 1 - (a - b)) (t1 : 1 / a - a < 1)
    (H : ∀ P q u w M : ℝ, Pt a b P q u w M →
      let k := 1 - (a - b); let z := (a - b) * (1 - a ^ 2) / a
      Good a b F (z / (k + z)) c (fun ρ => (k + z) ^ 2 / (4 * (k - z)) * (1 - ρ) ^ 2) P q u w) : InjAt a b := by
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
  refine inj_both (v := k - 2 * k * z / (k + z)) (s₀ := 2 * k * z / (k + z)) (l := 2 * k * z / (k + z) - z)
    hb hab hs b13 F0 (div_pos z0 kz0) σd c (fun ρ => (k + z) ^ 2 / (4 * (k - z)) * (1 - ρ) ^ 2) (by fun_prop)
    (fun ρ y U Z => ?_) H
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

/-- (H): the half shift -/
theorem inj_half {a b F v s₀ l : ℝ} (hb : 0 < b) (hab : b < a) (hs : a + b < 1) (b13 : b ≤ 1 / 3) (F0 : 0 < F)
    (c : Corr) (d : 1 / 2 < a - b) (v0 : 0 < v) (l0 : 0 < l)
    (H : ∀ P q u w M : ℝ, Pt a b P q u w M →
      let k := 1 - (a - b); let z := (a - b) * (1 - a ^ 2) / a
      Good a b F (1 / 2) c (fun ρ => (ρ * k - v - s₀) ^ 2 / (2 * v) + (s₀ - l - ρ * z) ^ 2 / (2 * l)) P q u w) :
    InjAt a b := by
  refine inj_both (v := v) (s₀ := s₀) (l := l) hb hab hs b13 F0 (by norm_num : (0:ℝ) < 1/2) d c _ (by fun_prop)
    (fun ρ y U Z => ?_) H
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
