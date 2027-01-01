import Pos.S15b
import Pos.S15d
import Pos.Second
import Pos.Pair

namespace Smol1
open Real MeasureTheory Set Filter Topology Bio.smoluchowski_self_similar_uniqueness

lemma s15_dil_emb {κ : ℝ} (hκ : 0 < κ) : MeasurableEmbedding (fun x : ℝ => x / κ) := by
  simp only [div_eq_mul_inv]
  exact (Homeomorph.mulRight₀ κ⁻¹ (inv_ne_zero hκ.ne')).measurableEmbedding

lemma s15_Tr_dil {a b κ j s : ℝ} (κ0 : 0 < κ) {ν : Measure ℝ} (P : WP a b ν) :
    Tr (dil a b κ ν) j s = κ ^ (a + b - j) * Tr ν j (s / κ) := by
  unfold Tr dil
  rw [integral_smul_measure, (s15_dil_emb κ0).integral_map,
    ENNReal.toReal_ofReal (rpow_pos_of_pos κ0 _).le, smul_eq_mul]
  have h : ∫ x, (1 - exp (-(s * (x / κ)))) * (x / κ) ^ j ∂ν = ∫ x, ((1 - exp (-(s / κ * x))) * x ^ j) / κ ^ j ∂ν := by
    refine integral_congr_ae (P.pos.mono fun x hx => ?_)
    simp only
    rw [div_rpow hx.le κ0.le, show s * (x / κ) = s / κ * x by ring, mul_div_assoc]
  rw [h, integral_div, rpow_sub κ0]
  ring

lemma s15_Td_dil {a b κ j s : ℝ} (κ0 : 0 < κ) {ν : Measure ℝ} (P : WP a b ν) :
    Td (dil a b κ ν) j s = κ ^ (a + b - 1 - j) * Td ν j (s / κ) := by
  unfold Td dil
  rw [integral_smul_measure, (s15_dil_emb κ0).integral_map,
    ENNReal.toReal_ofReal (rpow_pos_of_pos κ0 _).le, smul_eq_mul]
  have h : ∫ x, (x / κ) ^ (1 + j) * exp (-(s * (x / κ))) ∂ν
      = ∫ x, (x ^ (1 + j) * exp (-(s / κ * x))) / κ ^ (1 + j) ∂ν := by
    refine integral_congr_ae (P.pos.mono fun x hx => ?_)
    simp only
    rw [div_rpow hx.le κ0.le, show s * (x / κ) = s / κ * x by ring, div_mul_eq_mul_div]
  rw [h, integral_div, show a + b - 1 - j = a + b - (1 + j) by ring, rpow_sub κ0 (a + b) (1 + j)]
  ring

/-- SECOND-MOMENT-START in an unnormalized frame: `τ` is the time at which `s = 1` -/
lemma s15_start {a b : ℝ} {φ : ℝ → ℝ} (hb : 0 < b) (hab : b < a) (hs : a + b < 1) (p : Pr a b φ) :
    ∃ τ : ℝ, ∀ t, 1 - exp (-(exp (t - τ) * 6 ^ (1 / (1 - b))))
        ≤ Pp a b (dens φ) t * exp (b * (t - τ)) * 6 ^ (1 / (1 - b)) ∧
      sl a (dens φ) t - sl b (dens φ) t
        ≤ 2 * (1 - sl b (dens φ) t) * (6 ^ (b / (1 - b)) * exp (b * (t - τ)) * Pp a b (dens φ) t) := by
  set N := Mom (dens φ) (1 + a) with hN
  have a1 : a < 1 := by linarith
  have N0 : 0 < N := by
    have := mom_pos p.wp (ad_mom hb hab hs p.wp (p := 1 + a) (by linarith) (by linarith))
    exact this
  have b9 : 0 < 1 - b := by linarith
  set κ := N ^ (1 / (1 - b)) with hκ
  have κ0 : 0 < κ := rpow_pos_of_pos N0 _
  set ψ : ℝ → ℝ := fun x => κ ^ (a + b + 1) * φ (κ * x) with hψ
  have e : dil a b κ (dens φ) = dens ψ := pair_dil_dens κ0 p.meas
  have mψ : Measurable ψ := (p.meas.comp (measurable_const_mul κ)).const_mul _
  have Wψ : WP a b (dens ψ) := e ▸ dil_wp κ0 p.wp
  have nrm : Mom (dens ψ) (1 + a) = 1 := by
    rw [← e, dil_mom κ0 p.wp, show a + b - (1 + a) = -(1 - b) by ring, rpow_neg κ0.le, hκ,
      ← rpow_mul N0.le, one_div_mul_cancel b9.ne', rpow_one, ← hN, inv_mul_cancel₀ N0.ne']
  refine ⟨-log κ, fun t => ?_⟩
  have key : ∀ r, Pp a b (dens ψ) r = Pp a b (dens φ) (r - log κ) ∧
      (∀ j, sl j (dens ψ) r = sl j (dens φ) (r - log κ)) := by
    intro r
    have er : exp (r - log κ) = exp r / κ := by rw [exp_sub, exp_log κ0]
    have eb : κ ^ b = exp (b * log κ) := by rw [rpow_def_of_pos κ0, mul_comm]
    constructor
    · unfold Pp
      rw [← e, s15_Tr_dil κ0 p.wp, er, show a + b - a = b by ring, eb, ← mul_assoc, ← exp_add]
      congr 2; ring
    · intro j
      unfold sl
      have k1 : κ ^ (a + b - 1 - j) = κ ^ (a + b - j) / κ := by
        rw [show a + b - 1 - j = a + b - j - 1 by ring, rpow_sub κ0, rpow_one]
      rw [← e, s15_Tr_dil κ0 p.wp, s15_Td_dil κ0 p.wp, er, k1]
      have k0 : κ ^ (a + b - j) ≠ 0 := (rpow_pos_of_pos κ0 _).ne'
      rw [show exp r * (κ ^ (a + b - j) / κ * Td (dens φ) j (exp r / κ))
          = κ ^ (a + b - j) * (exp r / κ * Td (dens φ) j (exp r / κ)) by ring,
        mul_div_mul_left _ _ k0]
  have h := start hb hab hs mψ Wψ nrm (t + log κ)
  have k := key (t + log κ)
  rw [show t + log κ - log κ = t by ring] at k
  rw [k.1, k.2 a, k.2 b] at h
  rwa [show t - -log κ = t + log κ by ring]

set_option maxHeartbeats 400000 in
theorem S15 {a b : ℝ} (hb : 0 < b) (hab : b < a) (hs : a + b < 1) (h : 0.85 ≤ a) (h' : a ≤ 0.90) (h2 : b ≤ 0.13)
    (h3 : a < 0.87 → b ≤ 0.118) : InjAt a b := by
  intro φ ξ p env lin z
  have n0 : 0.10 ≤ 1 - a := by linarith
  have n1 : 1 - a ≤ 0.15 := by linarith
  have bn : b < 1 - a := by linarith
  have b2 : 0.13 < 1 - a → b ≤ 0.118 := fun c => h3 (by linarith)
  set P := Pp a b (dens φ) with hP
  set q := Qp a b (dens φ) with hq
  set u := sl a (dens φ) with hu
  set w := sl b (dens φ) with hw
  have Pd : ∀ t, HasDerivAt P (P t * (1 - u t - b)) t := fun t => (PQ_deriv hb hab hs p t).1
  have Pc : Continuous P := (ps_left hb hab hs p).1
  have qc : Continuous q := continuous_iff_continuousAt.2 fun t => (PQ_deriv hb hab hs p t).2.1.continuousAt
  obtain ⟨τ, st⟩ := s15_start hb hab hs p
  set s4 := τ + log (1 / 4) with hs4
  have e4 : exp (s4 - τ) = 1 / 4 := by rw [hs4, add_sub_cancel_left, exp_log (by norm_num)]
  have b9 : 0 < 1 - b := by linarith
  set Λ : ℝ := 6 ^ (1 / (1 - b)) with hΛ
  have Λ0 : 0 < Λ := rpow_pos_of_pos (by norm_num) _
  have Λ8 : Λ ≤ 8 := by
    have e : 1 / (1 - b) ≤ ((15:ℕ):ℝ) / ((13:ℕ):ℝ) := by
      rw [div_le_div_iff₀ b9 (by norm_num)]; push_cast; linarith
    exact (rpow_le_rpow_of_exponent_le (by norm_num) e).trans
      (s15_rp_le (by norm_num) (by norm_num) (by norm_num) (by norm_num))
  have ebs : ∀ t, t ≤ s4 → exp (b * (t - τ)) ≤ exp (b * (s4 - τ)) := fun t ht =>
    exp_le_exp.2 (mul_le_mul_of_nonneg_left (by linarith) hb.le)
  have eb4 : exp (b * (s4 - τ)) = (1 / 4) ^ b := by
    rw [hs4, add_sub_cancel_left, rpow_def_of_pos (by norm_num), mul_comm]
  -- `P > .108` at `s = .25`
  have P4 : 0.108 < P s4 := by
    have h1 := (st s4).1
    rw [e4] at h1
    have e2 : exp (-2) ≤ 0.13534 := by
      have h := exp_one_gt_d9
      have : exp (-2) * (exp 1 * exp 1) = 1 := by
        rw [← exp_add, ← exp_add]; norm_num
      have m : (2.7182818:ℝ) * 2.7182818 ≤ exp 1 * exp 1 :=
        mul_le_mul (by linarith) (by linarith) (by norm_num) (exp_pos _).le
      nlinarith only [this, m, exp_pos (-2)]
    -- `x ↦ (1 - e^{-x/4})/x` decreases: chord of the concave numerator
    have conc : Λ / 8 * (1 - exp (-2)) ≤ 1 - exp (-(1 / 4 * Λ)) := by
      have c := convexOn_exp.2 (mem_univ (0:ℝ)) (mem_univ (-2:ℝ)) (show (0:ℝ) ≤ 1 - Λ / 8 by linarith)
        (show (0:ℝ) ≤ Λ / 8 by linarith) (show 1 - Λ / 8 + Λ / 8 = 1 by ring)
      simp only [smul_eq_mul, mul_zero, zero_add, exp_zero, mul_one] at c
      rw [show Λ / 8 * -2 = -(1 / 4 * Λ) by ring] at c
      linarith
    have eb1 : exp (b * (s4 - τ)) ≤ 1 := by
      rw [eb4]; exact rpow_le_one (by norm_num) (by norm_num) hb.le
    have P0 : 0 ≤ P s4 := (adm hb hab hs p s4).P0.le
    have h2' : P s4 * exp (b * (s4 - τ)) * Λ ≤ P s4 * Λ :=
      mul_le_mul_of_nonneg_right (mul_le_of_le_one_right P0 eb1) Λ0.le
    have h3' : (1 - exp (-2)) / 8 * Λ ≤ P s4 * Λ := by
      calc (1 - exp (-2)) / 8 * Λ = Λ / 8 * (1 - exp (-2)) := by ring
        _ ≤ _ := conc.trans (h1.trans h2')
    have := le_of_mul_le_mul_right h3' Λ0
    linarith
  -- before `s = .25`: `k ≤ 2.19 P`
  have early : ∀ t, t ≤ s4 → u t - w t ≤ 2.19 * P t := by
    intro t ht
    have h1 := (st t).2
    have H := adm hb hab hs p t
    have H6 : (6:ℝ) ^ (b / (1 - b)) * (1 / 4) ^ b ≤ 1.095 := by
      have e6 : (6:ℝ) ^ (b / (1 - b)) ≤ 6 ^ (b / 0.87) := by
        refine rpow_le_rpow_of_exponent_le (by norm_num) ?_
        exact div_le_div_of_nonneg_left hb.le (by norm_num) (by linarith)
      have e7 : (6:ℝ) ^ (b / 0.87) * (1 / 4) ^ b = (6 ^ (100 / 87 : ℝ) / 4) ^ b := by
        rw [div_rpow (rpow_nonneg (by norm_num) _) (by norm_num), ← rpow_mul (by norm_num),
          one_div, inv_rpow (by norm_num), div_eq_mul_inv]
        congr 2; ring
      have c : (6:ℝ) ^ (100 / 87 : ℝ) / 4 ≤ 1.965 := by
        have := s15_rp_le (x := 6) (c := 7.86) (p := 100) (q := 87) (by norm_num) (by norm_num) (by norm_num)
          (by norm_num)
        rw [show ((100:ℕ):ℝ) / ((87:ℕ):ℝ) = 100 / 87 by norm_num] at this
        linarith
      have c1 : (1:ℝ) ≤ 6 ^ (100 / 87 : ℝ) / 4 := by
        have : (6:ℝ) ^ (1:ℝ) ≤ 6 ^ (100 / 87 : ℝ) := rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
        rw [rpow_one] at this
        linarith
      refine (mul_le_mul_of_nonneg_right e6 (rpow_nonneg (by norm_num) _)).trans (e7.le.trans ?_)
      refine (rpow_le_rpow (le_trans zero_le_one c1) c hb.le).trans ?_
      refine (rpow_le_rpow_of_exponent_le (by norm_num) (show b ≤ ((13:ℕ):ℝ) / ((100:ℕ):ℝ) by push_cast; linarith)).trans ?_
      exact s15_rp_le (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have e8 : 6 ^ (b / (1 - b)) * exp (b * (t - τ)) ≤ 1.095 := by
      refine le_trans (mul_le_mul_of_nonneg_left ((ebs t ht).trans eb4.le) (rpow_nonneg (by norm_num) _)) H6
    have w1 : 0 ≤ 1 - w t := by
      have := H.wu; have := H.u1; simp only [← hu, ← hw] at *; linarith
    have P0 : 0 ≤ P t := H.P0.le
    have w0 : 0 < w t := H.w0
    have m := mul_le_mul_of_nonneg_right e8 P0
    have m2 := mul_le_mul_of_nonneg_left m (show 0 ≤ 2 * (1 - w t) by linarith)
    have m3 := mul_le_mul_of_nonneg_right (show 2 * (1 - w t) ≤ 2 by linarith) (show 0 ≤ 1.095 * P t by linarith)
    linarith
  -- the contact set
  set C := {r : ℝ | s4 ≤ r ∧ P r = 0.72 * (1 - a)} with hC
  have Cc : IsClosed C := (isClosed_le continuous_const continuous_id).inter (isClosed_eq Pc continuous_const)
  have Cb : BddBelow C := ⟨s4, fun r hr => hr.1⟩
  have above : ∀ t, s4 ≤ t → (∀ r ∈ C, t < r) → 0.72 * (1 - a) ≤ P t := by
    intro t ht hC'
    by_contra c
    push Not at c
    have iv := intermediate_value_Icc' ht Pc.continuousOn
    obtain ⟨r, hr, er⟩ := iv (show 0.72 * (1 - a) ∈ Icc (P t) (P s4) from ⟨c.le, by linarith⟩)
    exact absurd (hC' r ⟨hr.1, er⟩) (not_lt.2 hr.2)
  -- `P < .14` on a left half-line
  have left : ∃ t₁, ∀ t ≤ t₁, P t < 0.14 := by
    set M := Mom (dens φ) (1 + a) with hM
    have M0 : 0 < M := mom_pos p.wp (ad_mom hb hab hs p.wp (p := 1 + a) (by linarith) (by linarith))
    have bd : ∀ t, P t ≤ exp ((1 - b) * t) * M := by
      intro t
      have := p.wp.sfin
      have ia := ad_mom hb hab hs p.wp (p := 1 + a) (by linarith) (by linarith)
      have h1 : Tr (dens φ) a (exp t) ≤ exp t * M := by
        rw [hM]
        unfold Tr Mom
        rw [← integral_const_mul]
        refine integral_mono_of_nonneg (p.wp.pos.mono fun x hx => ?_) (ia.const_mul _)
          (p.wp.pos.mono fun x hx => ?_)
        · have : exp (-(exp t * x)) ≤ 1 := exp_le_one_iff.2 (by nlinarith [mul_pos (exp_pos t) hx])
          exact mul_nonneg (by linarith) (rpow_pos_of_pos hx _).le
        · have e1 : 1 - exp (-(exp t * x)) ≤ exp t * x := by
            have := add_one_le_exp (-(exp t * x)); linarith
          have := mul_le_mul_of_nonneg_right e1 (rpow_pos_of_pos hx a).le
          simp only
          rw [rpow_add hx, rpow_one]
          linarith
      have e2 : exp ((1 - b) * t) = exp (-(b * t)) * exp t := by rw [← exp_add]; congr 1; ring
      rw [e2, mul_assoc]
      exact mul_le_mul_of_nonneg_left h1 (exp_pos _).le
    refine ⟨log (0.13 / M) / (1 - b), fun t ht => ?_⟩
    have h1 : (1 - b) * t ≤ log (0.13 / M) := by
      rw [le_div_iff₀ b9] at ht; linarith
    have h2' := exp_le_exp.2 h1
    rw [exp_log (div_pos (by norm_num) M0), le_div_iff₀ M0] at h2'
    linarith [bd t]
  set vpre : ℝ → ℝ := fun t => if P t < 0.14 then 0 else -0.12 with hvpre
  set vpost : ℝ → ℝ := fun t => s15_v (1 - a) (P t) (q t) with hvpost
  have mpre : Measurable vpre := Measurable.ite (measurableSet_lt Pc.measurable measurable_const)
    measurable_const measurable_const
  have mpost : Measurable vpost := by
    have mA : Measurable fun t => (1 - (1 - (1 - a)) ^ 2) * q t / Gamma (2 - (1 - (1 - a))) :=
      (measurable_const.mul qc.measurable).div_const _
    have L : ∀ c : ℝ, MeasurableSet {t | P t ≤ c} := fun c => measurableSet_le Pc.measurable measurable_const
    have G : ∀ c : ℝ, MeasurableSet {t | c ≤ P t} := fun c => measurableSet_le measurable_const Pc.measurable
    have Lq : ∀ c : ℝ, MeasurableSet {t | q t ≤ c} := fun c => measurableSet_le qc.measurable measurable_const
    unfold vpost s15_v
    refine Measurable.ite ((G _).inter ((L _).inter (measurableSet_le measurable_const qc.measurable)))
      measurable_const ?_
    refine Measurable.ite (measurableSet_lt measurable_const Pc.measurable) mA ?_
    refine Measurable.ite (G _) (Measurable.ite (Lq _) mA measurable_const) ?_
    exact Measurable.ite (Lq _) mA (Measurable.ite (Lq _) (mA.const_mul _)
      (Measurable.ite (Lq _) (mA.const_mul _) measurable_const))
  have bpre : ∀ t, -0.12 ≤ vpre t ∧ vpre t ≤ 0.15 := fun t => by
    simp only [hvpre]; split_ifs <;> norm_num
  have bpost : ∀ t, -0.12 ≤ vpost t ∧ vpost t ≤ 0.15 := fun t => by
    have H := adm hb hab hs p t
    have Q1 := H.Q1
    rw [← hq] at Q1
    have q0 : 0 < q t := H.Q0
    have qK := (s15_qK (q := q t) n0 n1 (by rw [show 1 - (1 - a) = a by ring]; exact Q1)).1
    have A1 := (ps_AB (n := 1 - a) (b := b) (q := q t) (P := 0) (by linarith) n1 hb bn q0.le le_rfl).2.1
    have A0 : 0 ≤ (1 - (1 - (1 - a)) ^ 2) * q t / Gamma (2 - (1 - (1 - a))) := by
      have : 0 ≤ 1 - (1 - (1 - a)) ^ 2 := by nlinarith only [n0, n1]
      exact div_nonneg (mul_nonneg this q0.le) (Gamma_pos_of_pos (by linarith)).le
    have nq : (1 - a) * q t ≤ 0.15 * 0.4322 := mul_le_mul n1 qK q0.le (by norm_num)
    have A15 : (1 - (1 - (1 - a)) ^ 2) * q t / Gamma (2 - (1 - (1 - a))) ≤ 0.15 := by
      refine A1.trans ?_
      linarith
    simp only [hvpost, s15_v]
    split_ifs <;> constructor <;> linarith
  -- the sign before contact
  have pre : ∀ t, (P t < 0.14 → 0.72 * (1 - a) ≤ P t ∨ u t - w t ≤ 2.19 * P t) →
      let A := (1 - a ^ 2) * q t / Gamma (2 - a); let B := (1 - b ^ 2) * P t / Gamma (2 - b)
      0 < 1 - q t * Kj a (u t - w t + vpre t) - P t * Kj b (vpre t - (a - b)) ∧
      0 < (a - b) * B - (u t - w t) * A + vpre t * (A + B) - vpre t ^ 2 / 2 := by
    intro t first A B
    have H := adm hb hab hs p t
    rw [← hP, ← hq, ← hu, ← hw] at H
    have H' : Adm (1 - (1 - a)) b (P t) (q t) (u t) (w t) (Mt (dens φ) 1 t) := by
      rwa [show 1 - (1 - a) = a by ring]
    have ea : 1 - (1 - a) = a := by ring
    have ed : 1 - (1 - a) - b = a - b := by ring
    have s1 := s15_pre_first (by linarith) n1 hb bn h2 b2 H' (v := vpre t) rfl first
    simp only [ea] at s1
    have hh : 1 - a ≤ w t → q t ≤ (6 * w t) ^ (1 - a) * (1 - w t) ^ (1 - (1 - a)) / 2 := fun c =>
      s15_height hb hab hs p h t c
    have hM : Mt (dens φ) 1 t ≤ 1 + w t + (3 * w t - 1) * ((1 - u t) / (1 - w t)) := by
      have h1 := ps_M1_le hb hab hs p t
      have h2' := ps_Mb_le hb hab hs p t
      simp only [← hP, ← hu, ← hw] at h1 h2'
      have R0 : 0 ≤ (1 - u t) / (1 - w t) :=
        div_nonneg (by linarith [H.u1]) (by linarith [H.u1, H.wu])
      have m := mul_le_mul_of_nonneg_right (show P t * Mt (dens φ) b t + 2 * w t - 1 ≤ 3 * w t - 1 by linarith) R0
      linarith
    have w28 : P t - 0.028 ≤ w t := by
      have h1 := ps_wlow hb hab hs p t
      rw [← hP, ← hw] at h1
      have e1 : b / (2 * exp 1 * (1 - b)) ≤ 0.028 := by
        have e := exp_one_gt_d9
        have m : (2 * 2.7182818 * 0.87 : ℝ) ≤ 2 * exp 1 * (1 - b) :=
          mul_le_mul (by linarith) (by linarith) (by norm_num) (by positivity)
        rw [div_le_iff₀ (by positivity)]
        linarith
      linarith
    have s2 := s15_pre_short (by linarith) n1 hb bn h2 b2 H' hh hM w28 (v := vpre t) rfl
    rw [ea] at s2
    exact ⟨by linarith, s1⟩
  -- sign after contact
  have post : ∀ t₀ t, P t₀ = 0.72 * (1 - a) → 1 - u t₀ ≤ b → t₀ ≤ t →
      let A := (1 - a ^ 2) * q t / Gamma (2 - a); let B := (1 - b ^ 2) * P t / Gamma (2 - b)
      let D := 1 - q t * Kj a (u t - w t + vpost t) - P t * Kj b (vpost t - (a - b))
      0 < D ∧ 0 < 1 - a + (1 - u t) + vpost t ∧
      A ^ 2 / D < 2 * (a - b) * B + (A + 2 * B) ^ 2 - 2 * vpost t * B
        - (A + 2 * (1 - (a - b)) * B - vpost t) ^ 2 / (1 - a + (1 - u t) + vpost t) := by
    intro t₀ t e1 e2' tt
    have h1 := s15_post hb hab hs p n0 n1 bn h2 b2 e1 e2' tt
    have ea : 1 - (1 - a) = a := by ring
    have ed : 1 - (1 - a) - b = a - b := by ring
    unfold s15_R at h1
    simp only [ea] at h1
    exact h1
  have finish : ∀ (t₀ h₁ : ℝ) (th : Prop) [Decidable th] (v : ℝ → ℝ), 0 ≤ h₁ → Measurable v →
      (∀ t, -0.12 ≤ v t ∧ v t ≤ 0.15) → (∃ t₁, ∀ t ≤ t₁, v t = 0) →
      (∀ t, 0 < 1 - q t * Kj a (u t - w t + v t) - P t * Kj b (v t - (a - b))) →
      (∀ t, let h := if t < t₀ then (0:ℝ) else h₁
        let A := (1 - a ^ 2) * q t / Gamma (2 - a); let B := (1 - b ^ 2) * P t / Gamma (2 - b)
        let k := u t - w t; let E := (2 - h) * A + 2 * B - v t
        let D := 1 - q t * Kj a (k + v t) - P t * Kj b (v t - (a - b))
        h ^ 2 * A ^ 2 / D < 2 * ((a - b) * B + (h - 1) * k * A + v t * (A + B) - v t ^ 2 / 2)
          + (if th ∧ t₀ ≤ t then E ^ 2 - (E - 2 * (a - b) * B) ^ 2 / (1 - a + (1 - u t) + v t) else 0)) →
      (∀ t, t₀ ≤ t → th → 0 < 1 - a + (1 - u t) + v t) → ξ =ᵐ[volume.restrict (Ioi 0)] 0 := by
    intro t₀ h₁ th _ v c0 mv bv lv D0 sign J0
    exact second_moment hb hab hs h p (h := fun t => if t < t₀ then 0 else h₁) th c0 rfl mv bv lv
      (.of_forall D0) (.of_forall sign) J0 ξ env lin z
  obtain ⟨tl, htl⟩ := left
  rcases C.eq_empty_or_nonempty with Ce | Cne
  · -- no contact: the initial controls forever
    have first : ∀ t, P t < 0.14 → 0.72 * (1 - a) ≤ P t ∨ u t - w t ≤ 2.19 * P t := by
      intro t _
      rcases le_total t s4 with c | c
      · exact Or.inr (early t c)
      · exact Or.inl (above t c (by rw [Ce]; simp))
    refine finish 0 0 False vpre le_rfl mpre bpre ⟨tl, fun t ht => if_pos (htl t ht)⟩
      (fun t => (pre t (first t)).1) (fun t => ?_) (fun _ _ c => c.elim)
    have h1 := (pre t (first t)).2
    have e0 : (if t < 0 then (0:ℝ) else 0) = 0 := by split_ifs <;> rfl
    simp only [e0, false_and, if_false]
    rw [zero_pow two_ne_zero, zero_mul, zero_div]
    linarith
  · set t₀ := sInf C with ht0
    have m : t₀ ∈ C := Cc.csInf_mem Cne Cb
    have below : ∀ t, t < t₀ → ∀ r ∈ C, t < r := fun t ht r hr => ht.trans_le (csInf_le Cb hr)
    have first : ∀ t, t < t₀ → P t < 0.14 → 0.72 * (1 - a) ≤ P t ∨ u t - w t ≤ 2.19 * P t := by
      intro t ht _
      rcases le_total t s4 with c | c
      · exact Or.inr (early t c)
      · exact Or.inl (above t c (below t ht))
    have s4t : s4 < t₀ := lt_of_le_of_ne m.1 fun e => by
      have := m.2; rw [← e] at this; linarith
    have g0 : 1 - u t₀ ≤ b := by
      by_contra c
      push Not at c
      have dP : 0 < P t₀ * (1 - u t₀ - b) := by
        rw [m.2]; exact mul_pos (by linarith) (by linarith)
      have sl := (hasDerivAt_iff_tendsto_slope.1 (Pd t₀)).mono_left
        (nhdsWithin_mono t₀ (show Iio t₀ ⊆ {t₀}ᶜ from fun x (hx : x < t₀) => hx.ne))
      have ev := sl.eventually (eventually_gt_nhds dP)
      have ev2 : ∀ᶠ x in 𝓝[<] t₀, s4 < x := mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds s4t)
      have ev3 : ∀ᶠ x in 𝓝[<] t₀, x < t₀ := self_mem_nhdsWithin
      obtain ⟨x, h1, h2', h3'⟩ := (ev.and (ev2.and ev3)).exists
      have := above x h2'.le (below x h3')
      rw [← m.2] at this
      have le : slope P t₀ x ≤ 0 := by
        rw [slope_def_field]
        exact div_nonpos_of_nonneg_of_nonpos (by linarith) (by linarith)
      linarith
    set v : ℝ → ℝ := fun t => if t < t₀ then vpre t else vpost t with hv
    have v1 : ∀ t, t < t₀ → v t = vpre t := fun t ht => if_pos ht
    have v2 : ∀ t, ¬ t < t₀ → v t = vpost t := fun t ht => if_neg ht
    refine finish t₀ 1 True v zero_le_one (Measurable.ite measurableSet_Iio mpre mpost) (fun t => ?_)
      ⟨min tl (t₀ - 1), fun t ht => ?_⟩ (fun t => ?_) (fun t => ?_) (fun t ht _ => ?_)
    · by_cases c : t < t₀
      · rw [v1 t c]; exact bpre t
      · rw [v2 t c]; exact bpost t
    · have c : t < t₀ := by linarith [ht.trans (min_le_right tl (t₀ - 1))]
      rw [v1 t c]; exact if_pos (htl t (ht.trans (min_le_left _ _)))
    · by_cases c : t < t₀
      · rw [v1 t c]; exact (pre t (first t c)).1
      · rw [v2 t c]; exact (post t₀ t m.2 g0 (not_lt.1 c)).1
    · by_cases c : t < t₀
      · have h1 := (pre t (first t c)).2
        have n' : ¬ t₀ ≤ t := not_le.2 c
        simp only [if_pos c, n', and_false, if_false]
        rw [v1 t c, zero_pow two_ne_zero, zero_mul, zero_div]
        linarith
      · have c' := not_lt.1 c
        have h1 := (post t₀ t m.2 g0 c').2.2
        simp only [if_neg c, c', and_true, if_true]
        rw [v2 t c]
        have := ps_return (k := u t - w t) (post t₀ t m.2 g0 c').2.1 h1
        exact this
    · rw [v2 t (not_lt.2 ht)]; exact (post t₀ t m.2 g0 ht).2.1

end Smol1
