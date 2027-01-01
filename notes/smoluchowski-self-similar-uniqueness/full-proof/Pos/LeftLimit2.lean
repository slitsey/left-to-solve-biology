import Pos.LeftLimit1
import Pos.EnvBound

/-! CONTINUATION-SHORT 1: the continuous representative and its uniform bounds. -/
open MeasureTheory Set Filter Topology Real Bio.smoluchowski_self_similar_uniqueness
open scoped ENNReal
namespace Smol1
noncomputable section

/-! ### iterated form of the integrals over the support -/
theorem ll_iter {F : ℝ × ℝ → ℝ≥0∞} (mF : Measurable F) {I : Set ℝ} (mI : MeasurableSet I) :
    ∫⁻ p in {p : ℝ × ℝ | p.1 ∈ Ioo (0:ℝ) 1 ∧ p.2 - (1 - p.1) ∈ I}, F p
      = ∫⁻ s in Ioo (0:ℝ) 1, ∫⁻ r in {r | r - (1 - s) ∈ I}, F (s, r) := by
  set T : Set (ℝ × ℝ) := {p | p.1 ∈ Ioo (0:ℝ) 1 ∧ p.2 - (1 - p.1) ∈ I} with hT
  have mT : MeasurableSet T := (measurableSet_Ioo.preimage measurable_fst).inter
    (mI.preimage (measurable_snd.sub (measurable_const.sub measurable_fst)))
  have mS : ∀ s : ℝ, MeasurableSet {r : ℝ | r - (1 - s) ∈ I} := fun s => mI.preimage (measurable_id.sub_const _)
  rw [← lintegral_indicator mT, Measure.volume_eq_prod, lintegral_prod _ (mF.indicator mT).aemeasurable,
    ← lintegral_indicator measurableSet_Ioo]
  refine lintegral_congr fun s => ?_
  by_cases hs : s ∈ Ioo (0:ℝ) 1
  · rw [indicator_of_mem hs, ← lintegral_indicator (mS s)]
    refine lintegral_congr fun r => ?_
    by_cases hr : r - (1 - s) ∈ I
    · rw [indicator_of_mem (show (s, r) ∈ T from ⟨hs, hr⟩),
        indicator_of_mem (show r ∈ {r : ℝ | r - (1 - s) ∈ I} from hr)]
    · rw [indicator_of_notMem (show (s, r) ∉ T from fun h => hr h.2),
        indicator_of_notMem (show r ∉ {r : ℝ | r - (1 - s) ∈ I} from hr)]
  · rw [indicator_of_notMem hs]
    have : ∀ r, T.indicator F (s, r) = 0 := fun r => indicator_of_notMem (show (s, r) ∉ T from fun h => hs h.1) _
    simp [this]

theorem ll_Bq {a b t : ℝ} {g h : ℝ → ℝ≥0∞} (mg : Measurable g) (mh : Measurable h) :
    Bq a b g h t = ∫⁻ p in LS, ENNReal.ofReal (Kq a b p.1 p.2) * g (t * p.1) * h (t * p.2) := by
  have mF : Measurable fun p : ℝ × ℝ => ENNReal.ofReal (Kq a b p.1 p.2) * g (t * p.1) * h (t * p.2) :=
    ((env_Kq_meas a b).ennreal_ofReal.mul (mg.comp (measurable_fst.const_mul t))).mul
      (mh.comp (measurable_snd.const_mul t))
  have e : LS = {p : ℝ × ℝ | p.1 ∈ Ioo (0:ℝ) 1 ∧ p.2 - (1 - p.1) ∈ Ioi (0:ℝ)} := by
    ext p
    simp only [LS, mem_ofPred_eq, mem_Ioo, mem_Ioi, sub_pos, and_assoc]
  rw [e, ll_iter mF measurableSet_Ioi, Bq]
  refine lintegral_congr fun s => ?_
  have e2 : {r : ℝ | r - (1 - s) ∈ Ioi (0:ℝ)} = Ioi (1 - s) := by
    ext r
    simp only [mem_ofPred_eq, mem_Ioi, sub_pos]
  rw [e2]

theorem ll_Bq_meas {a b : ℝ} {g h : ℝ → ℝ≥0∞} (mg : Measurable g) (mh : Measurable h) :
    Measurable (Bq a b g h) := by
  have e : Bq a b g h = fun t => ∫⁻ p in LS, ENNReal.ofReal (Kq a b p.1 p.2) * g (t * p.1) * h (t * p.2) :=
    funext fun t => ll_Bq mg mh
  rw [e]
  have mF : Measurable fun w : ℝ × ℝ × ℝ => ENNReal.ofReal (Kq a b w.2.1 w.2.2) * g (w.1 * w.2.1) * h (w.1 * w.2.2) :=
    (((env_Kq_meas a b).comp measurable_snd).ennreal_ofReal.mul (mg.comp (measurable_fst.mul measurable_snd.fst))).mul
      (mh.comp (measurable_fst.mul measurable_snd.snd))
  exact Measurable.lintegral_prod_right' (ν := (volume : Measure (ℝ × ℝ)).restrict LS) mF

/-- `B` in log size is `Bq` in the multiplicative variable -/
theorem ll_LB {q : ℝ × ℝ} {k : ℝ → ℝ} (mk : Measurable k) (k0 : ∀ v, 0 ≤ k v) (v : ℝ) :
    LB q k v = (Bq q.1 q.2 (fun t => ENNReal.ofReal (k (log t))) (fun t => ENNReal.ofReal (k (log t))) (exp v)).toReal := by
  have mK : Measurable fun t => ENNReal.ofReal (k (log t)) := (mk.comp measurable_log).ennreal_ofReal
  have mW : Measurable (Lwt q) := by unfold Lwt; fun_prop
  have pos : ∀ p ∈ LS, 0 < p.1 ∧ 0 < p.2 := fun p hp => ⟨hp.1, by linarith [hp.2.1, hp.2.2]⟩
  rw [ll_Bq mK mK, LB, integral_eq_lintegral_of_nonneg_ae]
  · congr 1
    refine setLIntegral_congr_fun LS_meas fun p hp => ?_
    have h := pos p hp
    have W : 0 ≤ Lwt q p := Lwt_nn hp
    simp only [log_mul (exp_pos v).ne' h.1.ne', log_mul (exp_pos v).ne' h.2.ne', log_exp]
    rw [ENNReal.ofReal_mul W, ENNReal.ofReal_mul (k0 _), ← mul_assoc]
    rfl
  · filter_upwards [ae_restrict_mem LS_meas] with p hp
    exact mul_nonneg (Lwt_nn hp) (mul_nonneg (k0 _) (k0 _))
  · exact (mW.mul ((mk.comp ((measurable_log.comp measurable_fst).const_add v)).mul
      (mk.comp ((measurable_log.comp measurable_snd).const_add v)))).aestronglyMeasurable

/-! ### integrals of the kernel -/
theorem ll_beta {c δ : ℝ} (c0 : 0 ≤ c) (δ0 : 0 < δ) (δc : δ ≤ 1 - c) :
    ∫⁻ s in Ioo (0:ℝ) 1, ENNReal.ofReal (s ^ (-c) * (1 - s) ^ (-c)) ≤ ENNReal.ofReal (4 / δ) := by
  have two : ∀ s : ℝ, 1 / 2 ≤ s → s ^ (-c) ≤ 2 := fun s hs => by
    refine (rpow_le_rpow_of_nonpos (by norm_num) hs (by linarith)).trans ?_
    rw [one_div, inv_rpow zero_le_two, ← rpow_neg zero_le_two, neg_neg]
    exact (rpow_le_rpow_of_exponent_le one_le_two (show c ≤ 1 by linarith)).trans_eq (rpow_one _)
  have half : (1 / 2 : ℝ) ^ (1 - c) / (1 - c) ≤ 1 / δ :=
    div_le_div₀ zero_le_one (rpow_le_one (by norm_num) (by norm_num) (by linarith)) δ0 δc
  have e1 : ∫⁻ s in Ioo (1 - 1 / 2 : ℝ) 1, ENNReal.ofReal ((1 - s) ^ (-c)) ≤ ENNReal.ofReal (1 / δ) := by
    rw [env_int_end (by linarith) (by norm_num)]
    exact ENNReal.ofReal_le_ofReal half
  have e0 : ∫⁻ s in Ioc (0:ℝ) (1 / 2), ENNReal.ofReal (s ^ (-c)) ≤ ENNReal.ofReal (1 / δ) := by
    rw [env_int_head (by linarith) (by norm_num)]
    exact ENNReal.ofReal_le_ofReal half
  have U : Ioo (0:ℝ) 1 ⊆ Ioc 0 (1 / 2) ∪ Ioo (1 - 1 / 2) 1 := fun s hs => by
    rcases le_or_gt s (1 / 2) with d | d
    exacts [Or.inl ⟨hs.1, d⟩, Or.inr ⟨by linarith, hs.2⟩]
  have P0 : ∫⁻ s in Ioc (0:ℝ) (1 / 2), ENNReal.ofReal (s ^ (-c) * (1 - s) ^ (-c)) ≤ ENNReal.ofReal (2 / δ) := by
    have le : ∀ s ∈ Ioc (0:ℝ) (1 / 2), ENNReal.ofReal (s ^ (-c) * (1 - s) ^ (-c))
        ≤ ENNReal.ofReal 2 * ENNReal.ofReal (s ^ (-c)) := fun s hs => by
      rw [← ENNReal.ofReal_mul zero_le_two, mul_comm 2]
      exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left
        (two _ (by linarith [hs.2])) (rpow_nonneg hs.1.le _))
    refine (setLIntegral_mono' measurableSet_Ioc le).trans ?_
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine (mul_le_mul' le_rfl e0).trans_eq ?_
    rw [← ENNReal.ofReal_mul zero_le_two]; congr 1; ring
  have P1 : ∫⁻ s in Ioo (1 - 1 / 2 : ℝ) 1, ENNReal.ofReal (s ^ (-c) * (1 - s) ^ (-c)) ≤ ENNReal.ofReal (2 / δ) := by
    have le : ∀ s ∈ Ioo (1 - 1 / 2 : ℝ) 1, ENNReal.ofReal (s ^ (-c) * (1 - s) ^ (-c))
        ≤ ENNReal.ofReal 2 * ENNReal.ofReal ((1 - s) ^ (-c)) := fun s hs => by
      rw [← ENNReal.ofReal_mul zero_le_two]
      exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right
        (two _ (by linarith [hs.1])) (rpow_nonneg (by linarith [hs.2]) _))
    refine (setLIntegral_mono' measurableSet_Ioo le).trans ?_
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine (mul_le_mul' le_rfl e1).trans_eq ?_
    rw [← ENNReal.ofReal_mul zero_le_two]; congr 1; ring
  refine (lintegral_mono_set U).trans ((lintegral_union_le _ _ _).trans ((add_le_add P0 P1).trans_eq ?_))
  rw [← ENNReal.ofReal_add (by positivity) (by positivity)]; congr 1; ring

/-- `∫_{LS} W ≤ 8/δ²` -/
theorem ll_total {δ a b : ℝ} (δ0 : 0 < δ) (h1 : δ ≤ b) (h2 : b ≤ a) (h3 : a + b ≤ 1 - δ) :
    ∫⁻ p in LS, ENNReal.ofReal (Kq a b p.1 p.2) ≤ ENNReal.ofReal (8 / δ ^ 2) := by
  have a0 : 0 ≤ a := by linarith
  have e : ∫⁻ p in LS, ENNReal.ofReal (Kq a b p.1 p.2) = Bq a b (fun _ => 1) (fun _ => 1) 1 := by
    rw [ll_Bq measurable_const measurable_const]
    simp only [mul_one]
  rw [e, Bq]
  have inner : ∀ s ∈ Ioo (0:ℝ) 1, (∫⁻ r in Ioi (1 - s), ENNReal.ofReal (Kq a b s r) * 1 * 1)
      ≤ ENNReal.ofReal (2 / δ) * ENNReal.ofReal (s ^ (-a) * (1 - s) ^ (-a)) := fun s hs => by
    have d0 : 0 < 1 - s := by linarith [hs.2]
    rw [env_inner (g := fun _ => 1) (h := fun _ => 1) (t := 1) measurable_const hs.1 d0.le, one_mul]
    simp only [mul_one]
    have T : ∀ j, δ ≤ j → j ≤ a → ∫⁻ r in Ioi (1 - s), ENNReal.ofReal (r ^ (-1 - j))
        ≤ ENNReal.ofReal ((1 - s) ^ (-a) / δ) := fun j j1 j2 => by
      rw [env_int_tail (by linarith) d0]
      exact ENNReal.ofReal_le_ofReal (div_le_div₀ (rpow_nonneg d0.le _)
        (rpow_le_rpow_of_exponent_ge d0 (by linarith [hs.1]) (neg_le_neg j2)) δ0 j1)
    have sb : ENNReal.ofReal (s ^ (-b)) ≤ ENNReal.ofReal (s ^ (-a)) :=
      ENNReal.ofReal_le_ofReal (rpow_le_rpow_of_exponent_ge hs.1 hs.2.le (neg_le_neg h2))
    refine (add_le_add (mul_le_mul' le_rfl (T b h1 h2)) (mul_le_mul' sb (T a (h1.trans h2) le_rfl))).trans_eq ?_
    have s1 := rpow_nonneg hs.1.le (-a)
    have s2 := rpow_nonneg d0.le (-a)
    rw [← two_mul, ← ENNReal.ofReal_mul s1, ← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_mul zero_le_two,
      ← ENNReal.ofReal_mul (by positivity)]
    congr 1; ring
  refine (setLIntegral_mono' measurableSet_Ioo inner).trans ?_
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine (mul_le_mul' le_rfl (ll_beta a0 δ0 (by linarith))).trans_eq ?_
  rw [← ENNReal.ofReal_mul (by positivity)]
  congr 1; ring

/-- the thin strip that a translation of the support uncovers -/
theorem ll_strip {δ a b σ : ℝ} (δ0 : 0 < δ) (h1 : δ ≤ b) (h2 : b ≤ a) (h3 : a + b ≤ 1 - δ) (σ0 : 0 < σ) :
    ∫⁻ p in {p : ℝ × ℝ | p.1 ∈ Ioo (0:ℝ) 1 ∧ p.2 - (1 - p.1) ∈ Ioc 0 σ}, ENNReal.ofReal (Kq a b p.1 p.2)
      ≤ ENNReal.ofReal (16 / δ ^ 2 * σ ^ (δ / 2)) := by
  have a0 : 0 ≤ a := by linarith
  have d1 : δ ≤ 1 := by linarith
  set γ := δ / 2 with hγ
  have γ0 : 0 < γ := by positivity
  set c := a + γ with hc
  have σγ : 0 ≤ σ ^ γ := rpow_nonneg σ0.le _
  rw [ll_iter (env_Kq_meas a b).ennreal_ofReal measurableSet_Ioc]
  have inner : ∀ s ∈ Ioo (0:ℝ) 1, (∫⁻ r in {r | r - (1 - s) ∈ Ioc 0 σ}, ENNReal.ofReal (Kq a b s r))
      ≤ ENNReal.ofReal (2 * σ ^ γ / δ) * ENNReal.ofReal (s ^ (-c) * (1 - s) ^ (-c)) := fun s hs => by
    set d := 1 - s with hd
    have d0 : 0 < d := by linarith [hs.2]
    have e : {r : ℝ | r - d ∈ Ioc 0 σ} = Ioc d (d + σ) := by
      ext r
      simp only [mem_ofPred_eq, mem_Ioc, sub_pos, sub_le_iff_le_add']
    rw [e]
    have T : ∀ j, δ ≤ j → j ≤ a → ∫⁻ r in Ioc d (d + σ), ENNReal.ofReal (r ^ (-1 - j))
        ≤ ENNReal.ofReal (σ ^ γ * d ^ (-c) / δ) := by
      intro j j1 j2
      have j0 : 0 < j := by linarith
      have dc : d ^ (-(j + γ)) ≤ d ^ (-c) :=
        rpow_le_rpow_of_exponent_ge d0 (by linarith [hs.1]) (by linarith)
      have split : d ^ (-(j + γ)) = d ^ (-j) * d ^ (-γ) := by rw [← rpow_add d0]; ring_nf
      have dj := rpow_nonneg d0.le (-j)
      have dγ := rpow_nonneg d0.le (-γ)
      have goal : ∀ x, x ≤ σ ^ γ * d ^ (-(j + γ)) / δ → x ≤ σ ^ γ * d ^ (-c) / δ := fun x hx =>
        hx.trans (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left dc σγ) δ0.le)
      have ratio : σ ^ γ * d ^ (-γ) = (σ / d) ^ γ := by
        rw [div_rpow σ0.le d0.le, rpow_neg d0.le, div_eq_mul_inv]
      rcases le_total σ d with q | q
      · have le : ∀ r ∈ Ioc d (d + σ), ENNReal.ofReal (r ^ (-1 - j)) ≤ ENNReal.ofReal (d ^ (-1 - j)) :=
          fun r hr => ENNReal.ofReal_le_ofReal (rpow_le_rpow_of_nonpos d0 hr.1.le (by linarith))
        refine (setLIntegral_mono' measurableSet_Ioc le).trans ?_
        rw [setLIntegral_const, Real.volume_Ioc, add_sub_cancel_left, ← ENNReal.ofReal_mul (rpow_nonneg d0.le _)]
        refine ENNReal.ofReal_le_ofReal (goal _ ?_)
        rw [le_div_iff₀ δ0]
        have r1 : σ / d ≤ (σ / d) ^ γ := by
          simpa using rpow_le_rpow_of_exponent_ge (div_pos σ0 d0) ((div_le_one d0).2 q) (show γ ≤ 1 by linarith)
        have e1 : d ^ (-1 - j) * σ = d ^ (-j) * (σ / d) := by
          rw [show -1 - j = -j - 1 by ring, rpow_sub_one d0.ne']; ring
        have e2 : σ ^ γ * d ^ (-(j + γ)) = d ^ (-j) * (σ / d) ^ γ := by rw [split, ← ratio]; ring
        rw [e1, e2]
        refine (mul_le_of_le_one_right (mul_nonneg dj (div_pos σ0 d0).le) d1).trans ?_
        exact mul_le_mul_of_nonneg_left r1 dj
      · refine (lintegral_mono_set (show Ioc d (d + σ) ⊆ Ioi d from Ioc_subset_Ioi_self)).trans ?_
        rw [env_int_tail j0 d0]
        refine ENNReal.ofReal_le_ofReal (goal _ ?_)
        have r1 : 1 ≤ (σ / d) ^ γ := one_le_rpow ((one_le_div d0).2 q) γ0.le
        have e2 : σ ^ γ * d ^ (-(j + γ)) = d ^ (-j) * (σ / d) ^ γ := by rw [split, ← ratio]; ring
        rw [e2]
        exact div_le_div₀ (mul_nonneg dj (by linarith)) (le_mul_of_one_le_right dj r1) δ0 j1
    have mr : ∀ j : ℝ, Measurable fun r : ℝ => ENNReal.ofReal (r ^ (-1 - j)) := fun j => by fun_prop
    have eK : ∫⁻ r in Ioc d (d + σ), ENNReal.ofReal (Kq a b s r)
        = ENNReal.ofReal (s ^ (-a)) * (∫⁻ r in Ioc d (d + σ), ENNReal.ofReal (r ^ (-1 - b)))
          + ENNReal.ofReal (s ^ (-b)) * ∫⁻ r in Ioc d (d + σ), ENNReal.ofReal (r ^ (-1 - a)) := by
      rw [← lintegral_const_mul _ (mr b), ← lintegral_const_mul _ (mr a), ← lintegral_add_left ((mr b).const_mul _)]
      refine setLIntegral_congr_fun measurableSet_Ioc fun r hr => ?_
      have r0 : 0 < r := d0.trans hr.1
      have s0 := hs.1
      simp only [Kq]
      rw [ENNReal.ofReal_add (by positivity) (by positivity), ENNReal.ofReal_mul (rpow_nonneg s0.le _),
        ENNReal.ofReal_mul (rpow_nonneg s0.le _)]
    have sb : ENNReal.ofReal (s ^ (-b)) ≤ ENNReal.ofReal (s ^ (-c)) :=
      ENNReal.ofReal_le_ofReal (rpow_le_rpow_of_exponent_ge hs.1 hs.2.le (by linarith))
    have sa : ENNReal.ofReal (s ^ (-a)) ≤ ENNReal.ofReal (s ^ (-c)) :=
      ENNReal.ofReal_le_ofReal (rpow_le_rpow_of_exponent_ge hs.1 hs.2.le (by linarith))
    rw [eK]
    refine (add_le_add (mul_le_mul' sa (T b h1 h2)) (mul_le_mul' sb (T a (h1.trans h2) le_rfl))).trans_eq ?_
    have s1 := rpow_nonneg hs.1.le (-c)
    have s2 := rpow_nonneg d0.le (-c)
    rw [← two_mul, ← ENNReal.ofReal_mul s1, ← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_mul zero_le_two,
      ← ENNReal.ofReal_mul (by positivity)]
    congr 1; ring
  refine (setLIntegral_mono' measurableSet_Ioo inner).trans ?_
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine (mul_le_mul' le_rfl (ll_beta (c := c) (δ := γ) (by positivity) γ0 (by linarith))).trans_eq ?_
  rw [← ENNReal.ofReal_mul (by positivity)]
  congr 1
  rw [hγ]; field_simp; ring

/-! ### translation estimate -/
/-- the bilinear form of `B` -/
def LB2 (q : ℝ × ℝ) (f k : ℝ → ℝ) (v : ℝ) : ℝ :=
  ∫ p in LS, Lwt q p * (f (v + log p.1) * k (v + log p.2))

theorem ll_int {δ : ℝ} {q : ℝ × ℝ} (δ0 : 0 < δ) (h1 : δ ≤ q.2) (h2 : q.2 ≤ q.1) (h3 : q.1 + q.2 ≤ 1 - δ) :
    IntegrableOn (Lwt q) LS := by
  refine Integrable.mono' (Lmaj_int (l := δ) (u := 1 - δ) δ0 (by linarith) (by linarith))
    (by unfold Lwt; fun_prop : Measurable (Lwt q)).aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem LS_meas] with p hp
  rw [Real.norm_of_nonneg (Lwt_nn hp)]
  exact Lwt_le (by linarith) (by linarith) h1 (by linarith) hp

theorem ll_int2 {q : ℝ × ℝ} (W : IntegrableOn (Lwt q) LS) {f k : ℝ → ℝ} (mf : Measurable f) (mk : Measurable k)
    {A B : ℝ} (bf : ∀ x, |f x| ≤ A) (bk : ∀ x, |k x| ≤ B) (v : ℝ) :
    IntegrableOn (fun p => Lwt q p * (f (v + log p.1) * k (v + log p.2))) LS := by
  have A0 : 0 ≤ A := (abs_nonneg _).trans (bf 0)
  have m : Measurable fun p : ℝ × ℝ => f (v + log p.1) * k (v + log p.2) :=
    (mf.comp ((measurable_log.comp measurable_fst).const_add v)).mul
      (mk.comp ((measurable_log.comp measurable_snd).const_add v))
  refine Integrable.mul_bdd (c := A * B) W m.aestronglyMeasurable (ae_of_all _ fun p => ?_)
  rw [Real.norm_eq_abs, abs_mul]
  exact mul_le_mul (bf _) (bk _) (abs_nonneg _) A0

/-- the translated support -/
def LD (μ : ℝ) : Set (ℝ × ℝ) := {p | 0 < p.1 ∧ p.1 < μ ∧ μ - p.1 < p.2}

theorem ll_LD_meas (μ : ℝ) : MeasurableSet (LD μ) :=
  (measurableSet_lt measurable_const measurable_fst).inter
    ((measurableSet_lt measurable_fst measurable_const).inter
      (measurableSet_lt (measurable_const.sub measurable_fst) measurable_snd))

theorem ll_mem {μ : ℝ} (μ0 : 0 < μ) (p : ℝ × ℝ) : μ • p ∈ LD μ ↔ p ∈ LS := by
  have e : μ - μ * p.1 = μ * (1 - p.1) := by ring
  simp only [LD, LS, mem_ofPred_eq, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
  rw [mul_pos_iff_of_pos_left μ0, mul_lt_iff_lt_one_right μ0, e, mul_lt_mul_iff_right₀ μ0]

theorem ll_hom {q p : ℝ × ℝ} {μ : ℝ} (μ0 : 0 < μ) (p1 : 0 < p.1) (p2 : 0 < p.2) :
    Lwt q (μ • p) = μ ^ (-1 - q.1 - q.2) * Lwt q p := by
  simp only [Lwt, Prod.smul_fst, Prod.smul_snd, smul_eq_mul, mul_rpow μ0.le p1.le, mul_rpow μ0.le p2.le]
  have e1 : μ ^ (-q.1) * μ ^ (-1 - q.2) = μ ^ (-1 - q.1 - q.2) := by rw [← rpow_add μ0]; ring_nf
  have e2 : μ ^ (-q.2) * μ ^ (-1 - q.1) = μ ^ (-1 - q.1 - q.2) := by rw [← rpow_add μ0]; ring_nf
  linear_combination (p.1 ^ (-q.1) * p.2 ^ (-1 - q.2)) * e1 + (p.1 ^ (-q.2) * p.2 ^ (-1 - q.1)) * e2

theorem ll_scale (q : ℝ × ℝ) {μ : ℝ} (μ0 : 0 < μ) (F : ℝ × ℝ → ℝ) :
    ∫ p in LS, Lwt q p * F (μ • p) = μ ^ (q.1 + q.2 - 1) * ∫ p in LD μ, Lwt q p * F p := by
  set Φ : ℝ × ℝ → ℝ := (LD μ).indicator fun p => μ ^ (1 + q.1 + q.2) * (Lwt q p * F p) with hΦ
  have e : (fun p => Φ (μ • p)) = LS.indicator fun p => Lwt q p * F (μ • p) := by
    funext p
    by_cases hp : p ∈ LS
    · have p1 : 0 < p.1 := hp.1
      have p2 : 0 < p.2 := by linarith [hp.2.1, hp.2.2]
      rw [indicator_of_mem hp, hΦ, indicator_of_mem ((ll_mem μ0 p).2 hp), ll_hom μ0 p1 p2]
      have : μ ^ (1 + q.1 + q.2) * μ ^ (-1 - q.1 - q.2) = 1 := by
        rw [← rpow_add μ0, show 1 + q.1 + q.2 + (-1 - q.1 - q.2) = 0 by ring, rpow_zero]
      linear_combination (Lwt q p * F (μ • p)) * this
    · rw [indicator_of_notMem hp, hΦ, indicator_of_notMem (mt (ll_mem μ0 p).1 hp)]
  have h := Measure.integral_comp_smul (volume : Measure (ℝ × ℝ)) Φ μ
  rw [e, integral_indicator LS_meas] at h
  have fr : Module.finrank ℝ (ℝ × ℝ) = 2 := by simp
  rw [h, fr, hΦ, integral_indicator (ll_LD_meas μ), integral_const_mul, smul_eq_mul,
    abs_of_pos (inv_pos.2 (pow_pos μ0 2)), ← mul_assoc]
  congr 1
  rw [← rpow_natCast μ 2, ← rpow_neg μ0.le, ← rpow_add μ0]
  push_cast; ring_nf

theorem ll_intD {q : ℝ × ℝ} (W : IntegrableOn (Lwt q) LS) {μ : ℝ} (μ0 : 0 < μ) : IntegrableOn (Lwt q) (LD μ) := by
  have h := Integrable.comp_smul (W.integrable_indicator LS_meas) (inv_ne_zero μ0.ne')
  have e : (fun p => LS.indicator (Lwt q) (μ⁻¹ • p)) = (LD μ).indicator fun p => μ ^ (1 + q.1 + q.2) * Lwt q p := by
    funext p
    have back : μ • (μ⁻¹ • p) = p := by rw [smul_smul, mul_inv_cancel₀ μ0.ne', one_smul]
    have iff : μ⁻¹ • p ∈ LS ↔ p ∈ LD μ := by rw [← ll_mem μ0, back]
    by_cases hp : p ∈ LD μ
    · have p1 : 0 < p.1 := hp.1
      have p2 : 0 < p.2 := by linarith [hp.2.1, hp.2.2]
      rw [indicator_of_mem (iff.2 hp), indicator_of_mem hp,
        ll_hom (q := q) (p := p) (inv_pos.2 μ0) p1 p2, inv_rpow μ0.le, ← rpow_neg μ0.le]
      ring_nf
    · rw [indicator_of_notMem (mt iff.1 hp), indicator_of_notMem hp]
  rw [e, integrable_indicator_iff (ll_LD_meas μ)] at h
  have c : μ ^ (1 + q.1 + q.2) ≠ 0 := (rpow_pos_of_pos μ0 _).ne'
  refine (h.const_mul (μ ^ (1 + q.1 + q.2))⁻¹).congr (ae_of_all _ fun p => ?_)
  dsimp only
  rw [← mul_assoc, inv_mul_cancel₀ c, one_mul]

/-- the integral of `W` over a set, from a bound for the lower integral -/
theorem ll_setle {q : ℝ × ℝ} {S : Set (ℝ × ℝ)} (mS : MeasurableSet S) (nn : ∀ p ∈ S, 0 ≤ Lwt q p)
    {c : ℝ} (c0 : 0 ≤ c) (h : ∫⁻ p in S, ENNReal.ofReal (Lwt q p) ≤ ENNReal.ofReal c) :
    ∫ p in S, Lwt q p ≤ c := by
  rw [integral_eq_lintegral_of_nonneg_ae ((ae_restrict_mem mS).mono nn)
    (by unfold Lwt; fun_prop : Measurable (Lwt q)).aestronglyMeasurable]
  exact ENNReal.toReal_le_of_le_ofReal c0 h

theorem ll_shift {δ : ℝ} {q : ℝ × ℝ} (δ0 : 0 < δ) (h1 : δ ≤ q.2) (h2 : q.2 ≤ q.1) (h3 : q.1 + q.2 ≤ 1 - δ)
    {f k : ℝ → ℝ} (mf : Measurable f) (mk : Measurable k) {A B : ℝ} (bf : ∀ x, |f x| ≤ A) (bk : ∀ x, |k x| ≤ B)
    (v : ℝ) {u : ℝ} (u0 : 0 ≤ u) (u1 : exp u - 1 ≤ 1) :
    |LB2 q f k (v + u) - LB2 q f k v| ≤ A * B * (48 / δ ^ 2) * (exp u - 1) ^ (δ / 2) := by
  have A0 : 0 ≤ A := (abs_nonneg _).trans (bf 0)
  have B0 : 0 ≤ B := (abs_nonneg _).trans (bk 0)
  rcases u0.eq_or_lt with rfl | upos
  · simp [zero_rpow (show δ / 2 ≠ 0 by positivity)]
  set μ := exp u with hμ
  have μ0 : 0 < μ := exp_pos u
  have μ1 : 1 < μ := one_lt_exp_iff.2 upos
  set σ := μ - 1 with hσ
  have σ0 : 0 < σ := by linarith
  have W := ll_int δ0 h1 h2 h3
  have WD := ll_intD W μ0
  set l := 1 - q.1 - q.2 with hl
  have l0 : 0 ≤ l := by linarith
  have l1 : l ≤ 1 := by linarith
  have nnLS : ∀ p ∈ LS, 0 ≤ Lwt q p := fun p hp => Lwt_nn hp
  have nnD : ∀ p ∈ LD μ, 0 ≤ Lwt q p := fun p hp => by
    have p1 : 0 < p.1 := hp.1
    have p2 : 0 < p.2 := by linarith [hp.2.1, hp.2.2]
    unfold Lwt; positivity
  set F : ℝ × ℝ → ℝ := fun p => f (v + log p.1) * k (v + log p.2) with hF
  have mF : Measurable F := (mf.comp ((measurable_log.comp measurable_fst).const_add v)).mul
    (mk.comp ((measurable_log.comp measurable_snd).const_add v))
  have bF : ∀ p, |F p| ≤ A * B := fun p => by
    rw [hF]; dsimp only; rw [abs_mul]
    exact mul_le_mul (bf _) (bk _) (abs_nonneg _) A0
  have e0 : LB2 q f k v = ∫ p in LS, Lwt q p * F p := rfl
  have e1 : LB2 q f k (v + u) = μ ^ (-l) * ∫ p in LD μ, Lwt q p * F p := by
    have h := ll_scale q μ0 F
    rw [show q.1 + q.2 - 1 = -l by rw [hl]; ring] at h
    rw [← h, LB2]
    refine setIntegral_congr_fun LS_meas fun p hp => ?_
    have p1 : 0 < p.1 := hp.1
    have p2 : 0 < p.2 := by linarith [hp.2.1, hp.2.2]
    have s : ∀ x : ℝ, 0 < x → v + u + log x = v + log (μ * x) := fun x x0 => by
      rw [log_mul μ0.ne' x0.ne', hμ, log_exp]; ring
    simp only [hF, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
    rw [s _ p1, s _ p2]
  -- the three masses
  set T := ∫ p in LS, Lwt q p with hT
  have T0 : 0 ≤ T := setIntegral_nonneg LS_meas nnLS
  have Tle : T ≤ 8 / δ ^ 2 := ll_setle LS_meas nnLS (by positivity) (ll_total δ0 h1 h2 h3)
  have TD : ∫ p in LD μ, Lwt q p = μ ^ l * T := by
    have h := ll_scale q μ0 (fun _ => 1)
    simp only [mul_one] at h
    rw [show q.1 + q.2 - 1 = -l by rw [hl]; ring, ← hT] at h
    rw [h, ← mul_assoc, ← rpow_add μ0, add_neg_cancel, rpow_zero, one_mul]
  set E := ∫ p in LS \ LD μ, Lwt q p with hE
  have mSD : MeasurableSet (LS \ LD μ) := LS_meas.diff (ll_LD_meas μ)
  have E0 : 0 ≤ E := setIntegral_nonneg mSD fun p hp => nnLS p hp.1
  have Ele : E ≤ 16 / δ ^ 2 * σ ^ (δ / 2) := by
    have sub : LS \ LD μ ⊆ {p : ℝ × ℝ | p.1 ∈ Ioo (0:ℝ) 1 ∧ p.2 - (1 - p.1) ∈ Ioc 0 σ} := fun p hp => by
      obtain ⟨⟨a1, a2, a3⟩, n⟩ := hp
      refine ⟨⟨a1, a2⟩, by linarith, ?_⟩
      by_contra c
      exact n ⟨a1, a2.trans μ1, by linarith [not_le.1 c]⟩
    exact ll_setle mSD (fun p hp => nnLS p hp.1) (mul_nonneg (by positivity) (rpow_nonneg σ0.le _))
      ((lintegral_mono_set sub).trans (ll_strip δ0 h1 h2 h3 σ0))
  -- split both domains along the intersection
  have iL : IntegrableOn (fun p => Lwt q p * F p) LS :=
    Integrable.mul_bdd (c := A * B) W mF.aestronglyMeasurable (ae_of_all _ fun p => bF p)
  have iD : IntegrableOn (fun p => Lwt q p * F p) (LD μ) :=
    Integrable.mul_bdd (c := A * B) WD mF.aestronglyMeasurable (ae_of_all _ fun p => bF p)
  have bound : ∀ S : Set (ℝ × ℝ), MeasurableSet S → (∀ p ∈ S, 0 ≤ Lwt q p) → IntegrableOn (Lwt q) S →
      |∫ p in S, Lwt q p * F p| ≤ A * B * ∫ p in S, Lwt q p := by
    intro S mS nn i
    rw [← integral_const_mul]
    refine norm_integral_le_of_norm_le (f := fun p => Lwt q p * F p) (i.const_mul (A * B)) ?_
    filter_upwards [ae_restrict_mem mS] with p hp
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (nn p hp), mul_comm (A * B)]
    exact mul_le_mul_of_nonneg_left (bF p) (nn p hp)
  have mDS : MeasurableSet (LD μ \ LS) := (ll_LD_meas μ).diff LS_meas
  have s1 := integral_inter_add_sdiff (s := LS) (t := LD μ) (ll_LD_meas μ) iL
  have s2 := integral_inter_add_sdiff (s := LD μ) (t := LS) LS_meas iD
  have w1 := integral_inter_add_sdiff (s := LS) (t := LD μ) (ll_LD_meas μ) W
  have w2 := integral_inter_add_sdiff (s := LD μ) (t := LS) LS_meas WD
  rw [inter_comm (LD μ) LS] at s2 w2
  have Ed : ∫ p in LD μ \ LS, Lwt q p = μ ^ l * T - T + E := by linarith
  have X := bound (LS \ LD μ) mSD (fun p hp => nnLS p hp.1) (W.mono_set diff_subset)
  have Y := bound (LD μ \ LS) mDS (fun p hp => nnD p hp.1) (WD.mono_set diff_subset)
  have Z := bound (LD μ) (ll_LD_meas μ) nnD WD
  rw [← hE] at X
  rw [Ed] at Y
  rw [TD] at Z
  have μl1 : 1 ≤ μ ^ l := one_le_rpow μ1.le l0
  have μlμ : μ ^ l ≤ μ := (rpow_le_rpow_of_exponent_le μ1.le l1).trans_eq (rpow_one _)
  have inv : μ ^ (-l) * μ ^ l = 1 := by rw [← rpow_add μ0, neg_add_cancel, rpow_zero]
  have inv1 : μ ^ (-l) ≤ 1 := rpow_le_one_of_one_le_of_nonpos μ1.le (by linarith)
  have inv0 : 0 ≤ μ ^ (-l) := rpow_nonneg μ0.le _
  set J := ∫ p in LD μ, Lwt q p * F p with hJ
  have first : |(μ ^ (-l) - 1) * J| ≤ A * B * ((μ ^ l - 1) * T) := by
    rw [abs_mul, abs_of_nonpos (by linarith)]
    refine (mul_le_mul_of_nonneg_left Z (by linarith)).trans_eq ?_
    linear_combination (-(A * B * T)) * inv
  have second : |J - ∫ p in LS, Lwt q p * F p| ≤ A * B * (μ ^ l * T - T + E) + A * B * E := by
    have : J - ∫ p in LS, Lwt q p * F p
        = (∫ p in LD μ \ LS, Lwt q p * F p) - ∫ p in LS \ LD μ, Lwt q p * F p := by linarith
    rw [this]
    exact (abs_sub _ _).trans (add_le_add Y X)
  have total : |LB2 q f k (v + u) - LB2 q f k v| ≤ A * B * (2 * ((μ ^ l - 1) * T) + 2 * E) := by
    rw [e0, e1, show μ ^ (-l) * J - ∫ p in LS, Lwt q p * F p
        = (μ ^ (-l) - 1) * J + (J - ∫ p in LS, Lwt q p * F p) by ring]
    refine (abs_add_le _ _).trans ((add_le_add first second).trans_eq ?_)
    ring
  have AB : 0 ≤ A * B := mul_nonneg A0 B0
  refine total.trans ?_
  rw [mul_assoc (A * B)]
  refine mul_le_mul_of_nonneg_left ?_ AB
  have σγ : σ ≤ σ ^ (δ / 2) := by
    simpa using rpow_le_rpow_of_exponent_ge σ0 u1 (show δ / 2 ≤ 1 by linarith)
  have P : (μ ^ l - 1) * T ≤ σ ^ (δ / 2) * (8 / δ ^ 2) :=
    mul_le_mul (by linarith) Tle T0 (rpow_nonneg σ0.le _)
  have e : 48 / δ ^ 2 * σ ^ (δ / 2) = 2 * (σ ^ (δ / 2) * (8 / δ ^ 2)) + 2 * (16 / δ ^ 2 * σ ^ (δ / 2)) := by ring
  rw [e]
  linarith

/-! ### Lipschitz bound -/
theorem ll_lip {δ C : ℝ} (δ0 : 0 < δ) (C0 : 0 < C) : ∃ L, 0 ≤ L ∧ ∀ q : ℝ × ℝ, δ ≤ q.2 → q.2 ≤ q.1 →
    q.1 + q.2 ≤ 1 - δ → ∀ h : ℝ → ℝ, Measurable h → (∀ v, |h v| ≤ C) → (∀ v, h v = LB q h v) →
    ∀ v τ, 0 ≤ τ → |h (v + τ) - h v| ≤ L * τ := by
  set H := 48 / δ ^ 2 with hH
  have H0 : 0 < H := by positivity
  set γ := δ / 2 with hγ
  have γ0 : 0 < γ := by positivity
  set σ0 := min 1 ((1 / (4 * C * H)) ^ γ⁻¹) with hσ
  have σpos : 0 < σ0 := lt_min one_pos (by positivity)
  have σγ : σ0 ^ γ ≤ 1 / (4 * C * H) := by
    refine (rpow_le_rpow σpos.le (min_le_right _ _) γ0.le).trans_eq ?_
    rw [rpow_inv_rpow (by positivity) γ0.ne']
  set u0 := log (1 + σ0) with hu
  have u00 : 0 < u0 := log_pos (by linarith)
  refine ⟨4 * C / u0, by positivity, fun q h1 h2 h3 h mh bh eq v τ τ0 => ?_⟩
  set D : ℝ → ℝ := fun x => h (x + τ) - h x with hD
  have mD : Measurable D := (mh.comp (measurable_add_const τ)).sub mh
  have bD : ∀ x, |D x| ≤ 2 * C := fun x => (abs_sub _ _).trans (by linarith [bh (x + τ), bh x])
  set M := ⨆ x, |D x| with hM
  have bdd : BddAbove (range fun x => |D x|) := ⟨2 * C, fun _ ⟨x, e⟩ => e ▸ bD x⟩
  have le : ∀ x, |D x| ≤ M := fun x => le_ciSup bdd x
  have M0 : 0 ≤ M := (abs_nonneg _).trans (le 0)
  have W := ll_int δ0 h1 h2 h3
  have mh' : Measurable fun x => h (x + τ) := mh.comp (measurable_add_const τ)
  have dec : ∀ x, D x = LB2 q D (fun y => h (y + τ)) x + LB2 q h D x := fun x => by
    have i1 := ll_int2 W mD mh' le (fun y => bh (y + τ)) x
    have i2 := ll_int2 W mh mD bh le x
    have a : h (x + τ) = ∫ p in LS, Lwt q p * (h (x + log p.1 + τ) * h (x + log p.2 + τ)) := by
      rw [eq (x + τ), LB]
      simp only [add_right_comm x τ]
    have b : h x = ∫ p in LS, Lwt q p * (h (x + log p.1) * h (x + log p.2)) := eq x
    unfold LB2
    rw [← integral_add i1 i2]
    show h (x + τ) - h x = _
    rw [a, b, ← integral_sub]
    · refine integral_congr_ae (ae_of_all _ fun p => ?_)
      simp only [hD]; ring
    · exact ll_int2 W mh' mh' (fun y => bh (y + τ)) (fun y => bh (y + τ)) x
    · exact ll_int2 W mh mh bh bh x
  have modu : ∀ x u, 0 ≤ u → u ≤ u0 → |D (x + u) - D x| ≤ M / 2 := by
    intro x u u_0 uu
    have eu : exp u - 1 ≤ σ0 := by
      have := exp_le_exp.2 uu
      rw [hu, exp_log (by linarith)] at this
      linarith
    have eu0 : 0 ≤ exp u - 1 := by linarith [one_le_exp u_0]
    have e1 : exp u - 1 ≤ 1 := eu.trans (min_le_left _ _)
    have A := ll_shift δ0 h1 h2 h3 mD mh' le (fun y => bh (y + τ)) x u_0 e1
    have B := ll_shift δ0 h1 h2 h3 mh mD bh le x u_0 e1
    rw [← hH, ← hγ] at A B
    have P : (exp u - 1) ^ γ ≤ 1 / (4 * C * H) := (rpow_le_rpow eu0 eu γ0.le).trans σγ
    rw [dec (x + u), dec x]
    have t : ∀ a b c d : ℝ, |a + b - (c + d)| ≤ |a - c| + |b - d| := fun a b c d => by
      rw [show a + b - (c + d) = (a - c) + (b - d) by ring]; exact abs_add_le _ _
    refine (t _ _ _ _).trans ((add_le_add A B).trans ?_)
    have k : M * C * H * (exp u - 1) ^ γ ≤ M / 4 := by
      refine (mul_le_mul_of_nonneg_left P (by positivity)).trans_eq ?_
      field_simp
    have e : C * M * H * (exp u - 1) ^ γ = M * C * H * (exp u - 1) ^ γ := by ring
    rw [e]; linarith
  have iD : ∀ a b : ℝ, IntervalIntegrable h volume a b := fun a b =>
    (intervalIntegrable_const (c := C)).mono_fun' mh.aestronglyMeasurable (ae_of_all _ fun x => bh x)
  have iτ : ∀ a b : ℝ, IntervalIntegrable (fun x => h (x + τ)) volume a b := fun a b =>
    (intervalIntegrable_const (c := C)).mono_fun' mh'.aestronglyMeasurable (ae_of_all _ fun x => bh (x + τ))
  have half : ∀ x, |D x| ≤ M / 2 + 2 * C * τ / u0 := by
    intro x
    have iDx : IntervalIntegrable (fun u => D (x + u)) volume 0 u0 :=
      (intervalIntegrable_const (c := 2 * C)).mono_fun' (mD.comp (measurable_const_add x)).aestronglyMeasurable
        (ae_of_all _ fun u => bD (x + u))
    set I := ∫ u in (0:ℝ)..u0, D (x + u) with hI
    have Ib : |I| ≤ 2 * C * τ := by
      have e : I = (∫ y in (x + u0)..(x + u0 + τ), h y) - ∫ y in x..(x + τ), h y := by
        rw [hI, intervalIntegral.integral_comp_add_left D x, add_zero]
        simp only [hD]
        rw [intervalIntegral.integral_sub (iτ _ _) (iD _ _), intervalIntegral.integral_comp_add_right h τ]
        have s1 := intervalIntegral.integral_add_adjacent_intervals (iD x (x + τ)) (iD (x + τ) (x + u0 + τ))
        have s2 := intervalIntegral.integral_add_adjacent_intervals (iD x (x + u0)) (iD (x + u0) (x + u0 + τ))
        linarith
      have B : ∀ a : ℝ, |∫ y in a..(a + τ), h y| ≤ C * τ := fun a => by
        have := intervalIntegral.norm_integral_le_of_norm_le_const (a := a) (b := a + τ) (C := C) (f := h)
          (fun y _ => bh y)
        rwa [add_sub_cancel_left, abs_of_nonneg τ0] at this
      rw [e]
      exact (abs_sub _ _).trans (by linarith [B (x + u0), B x])
    have diff : |D x * u0 - I| ≤ M / 2 * u0 := by
      have e : D x * u0 - I = ∫ u in (0:ℝ)..u0, (D x - D (x + u)) := by
        rw [intervalIntegral.integral_sub intervalIntegrable_const iDx, intervalIntegral.integral_const,
          sub_zero, smul_eq_mul, mul_comm, hI]
      rw [e]
      have := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := u0) (C := M / 2)
        (f := fun u => D x - D (x + u)) (fun u hu => by
          rw [uIoc_of_le u00.le] at hu
          rw [Real.norm_eq_abs, abs_sub_comm]
          exact modu x u hu.1.le hu.2)
      rwa [sub_zero, abs_of_pos u00] at this
    have key : |D x| * u0 ≤ M / 2 * u0 + 2 * C * τ := by
      calc |D x| * u0 = |D x * u0| := by rw [abs_mul, abs_of_pos u00]
        _ = |(D x * u0 - I) + I| := by rw [sub_add_cancel]
        _ ≤ |D x * u0 - I| + |I| := abs_add_le _ _
        _ ≤ M / 2 * u0 + 2 * C * τ := add_le_add diff Ib
    rw [show M / 2 + 2 * C * τ / u0 = (M / 2 * u0 + 2 * C * τ) / u0 by field_simp, le_div_iff₀ u00]
    exact key
  have Mle : M ≤ M / 2 + 2 * C * τ / u0 := ciSup_le half
  have e : 4 * C / u0 * τ = 2 * (2 * C * τ / u0) := by ring
  exact (le v).trans (by rw [e]; linarith)

/-! ### limits of translates -/
theorem ll_limit {δ C L : ℝ} (δ0 : 0 < δ) (L0 : 0 ≤ L) {K : Set (ℝ × ℝ)} (hK : IsCompact K)
    (hδ : ∀ q ∈ K, δ ≤ q.2 ∧ q.2 ≤ q.1 ∧ q.1 + q.2 ≤ 1 - δ) (q : ℕ → ℝ × ℝ) (hq : ∀ n, q n ∈ K)
    (h : ℕ → ℝ → ℝ) (bd : ∀ n v, h n v ∈ Icc 0 C) (lip : ∀ n x y, |h n x - h n y| ≤ L * |x - y|)
    (eq : ∀ n v, h n v = LB (q n) (h n) v) (w : ℕ → ℝ) :
    ∃ Q ∈ K, ∃ F : ℝ → ℝ, ∃ σ : ℕ → ℕ, StrictMono σ ∧ (∀ x, Tendsto (fun n => h (σ n) (x + w (σ n))) atTop (𝓝 (F x))) ∧
      (∀ x y, |F x - F y| ≤ L * |x - y|) ∧ (∀ v, F v ∈ Icc 0 C) ∧ (∀ v, F v = LB Q F v) := by
  have cpt : IsCompact (K ×ˢ (univ.pi fun _ : ℚ => Icc (0:ℝ) C)) :=
    hK.prod (isCompact_univ_pi fun _ => isCompact_Icc)
  obtain ⟨⟨Q, F0⟩, mem, σ, sm, t⟩ := cpt.tendsto_subseq
    (x := fun n => (q n, fun r : ℚ => h n ((r:ℝ) + w n))) fun n => ⟨hq n, fun r _ => bd n _⟩
  have tq : Tendsto (fun n => q (σ n)) atTop (𝓝 Q) := (continuous_fst.tendsto _).comp t
  have tr : ∀ r : ℚ, Tendsto (fun n => h (σ n) ((r:ℝ) + w (σ n))) atTop (𝓝 (F0 r)) := fun r =>
    (((continuous_apply r).comp continuous_snd).tendsto _).comp t
  have cauchy : ∀ x, CauchySeq (fun n => h (σ n) (x + w (σ n))) := fun x => by
    refine Metric.cauchySeq_iff.2 fun e e0 => ?_
    have pos : 0 < e / 3 / (L + 1) := div_pos (by positivity) (by linarith)
    obtain ⟨r, r1, r2⟩ := exists_rat_btwn (show x < x + e / 3 / (L + 1) by linarith)
    have near : L * |x - r| ≤ e / 3 := by
      have a : |x - r| ≤ e / 3 / (L + 1) := by
        rw [abs_sub_comm, abs_of_nonneg (by linarith)]; linarith
      refine (mul_le_mul (by linarith : L ≤ L + 1) a (abs_nonneg _) (by linarith)).trans_eq ?_
      field_simp
    obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.1 (tr r).cauchySeq (e / 3) (by positivity)
    refine ⟨N, fun m hm n hn => ?_⟩
    have a := lip (σ m) (x + w (σ m)) (r + w (σ m))
    have b := lip (σ n) (r + w (σ n)) (x + w (σ n))
    rw [add_sub_add_right_eq_sub] at a b
    rw [abs_sub_comm (r:ℝ)] at b
    have c := hN m hm n hn
    rw [Real.dist_eq] at c ⊢
    have t1 := abs_sub_le (h (σ m) (x + w (σ m))) (h (σ m) (r + w (σ m))) (h (σ n) (x + w (σ n)))
    have t2 := abs_sub_le (h (σ m) (r + w (σ m))) (h (σ n) (r + w (σ n))) (h (σ n) (x + w (σ n)))
    linarith
  choose F hF using fun x => cauchySeq_tendsto_of_complete (cauchy x)
  have Fbd : ∀ v, F v ∈ Icc 0 C := fun v => isClosed_Icc.mem_of_tendsto (hF v) (Eventually.of_forall fun n => bd _ _)
  have Flip : ∀ x y, |F x - F y| ≤ L * |x - y| := fun x y => by
    refine le_of_tendsto' ((hF x).sub (hF y)).abs fun n => ?_
    have := lip (σ n) (x + w (σ n)) (y + w (σ n))
    rwa [add_sub_add_right_eq_sub] at this
  refine ⟨Q, mem.1, F, σ, sm, hF, Flip, Fbd, fun v => ?_⟩
  have shift : ∀ n, LB (q (σ n)) (fun y => h (σ n) (y + w (σ n))) v = h (σ n) (v + w (σ n)) := fun n => by
    rw [eq (σ n) (v + w (σ n)), LB, LB]
    simp only [add_right_comm v _ (w (σ n))]
  have cont : ∀ n, Continuous fun y => h (σ n) (y + w (σ n)) := fun n => by
    have : LipschitzWith L.toNNReal (h (σ n)) := LipschitzWith.of_dist_le_mul fun x y => by
      rw [Real.dist_eq, Real.dist_eq, Real.coe_toNNReal _ L0]
      exact lip _ _ _
    exact this.continuous.comp (continuous_add_const _)
  have T := LB_tendsto (l := δ) (u := 1 - δ) (C := C) δ0
    (by have := hδ Q mem.1; linarith [this.1, this.2.1, this.2.2]) (by linarith)
    (q := fun n => q (σ n)) (Q := Q) (fun n => by
      obtain ⟨h1, h2, h3⟩ := hδ _ (hq (σ n))
      exact ⟨by linarith, by linarith, h1, by linarith⟩) tq
    (f := fun n y => h (σ n) (y + w (σ n))) (F := F) cont (fun n x => by
      have b := bd (σ n) (x + w (σ n))
      rw [abs_of_nonneg b.1]; exact b.2) hF v
  simp only [shift] at T
  exact tendsto_nhds_unique (hF v) T

/-! ### positivity of the limits -/
theorem ll_one {q : ℝ × ℝ} : LB q (fun _ => 1) 0 = ∫ p in LS, Lwt q p := by
  unfold LB
  simp only [mul_one]

/-- a bounded solution in log size gives a solution of `g = Bq g g` -/
theorem ll_sol {δ C : ℝ} {q : ℝ × ℝ} (δ0 : 0 < δ) (h1 : δ ≤ q.2) (h2 : q.2 ≤ q.1) (h3 : q.1 + q.2 ≤ 1 - δ)
    {F : ℝ → ℝ} (mF : Measurable F) (bd : ∀ v, F v ∈ Icc 0 C) (eq : ∀ v, F v = LB q F v) :
    Sol q.1 q.2 C (fun t => ENNReal.ofReal (F (log t))) ∧
      ∀ v, F v = (Bq q.1 q.2 (fun t => ENNReal.ofReal (F (log t))) (fun t => ENNReal.ofReal (F (log t))) (exp v)).toReal := by
  set G : ℝ → ℝ≥0∞ := fun t => ENNReal.ofReal (F (log t)) with hG
  have mG : Measurable G := (mF.comp measurable_log).ennreal_ofReal
  have C0 : 0 ≤ C := (bd 0).1.trans (bd 0).2
  have rep : ∀ v, F v = (Bq q.1 q.2 G G (exp v)).toReal := fun v => by
    rw [eq v]; exact ll_LB mF (fun v => (bd v).1) v
  have fin : ∀ t, Bq q.1 q.2 G G t ≠ ⊤ := fun t => by
    have le : Bq q.1 q.2 G G t ≤ (∫⁻ p in LS, ENNReal.ofReal (Kq q.1 q.2 p.1 p.2)) * (ENNReal.ofReal C * ENNReal.ofReal C) := by
      rw [ll_Bq mG mG, ← lintegral_mul_const' _ _ (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top)]
      refine lintegral_mono fun p => ?_
      rw [mul_assoc]
      exact mul_le_mul' le_rfl (mul_le_mul' (ENNReal.ofReal_le_ofReal (bd _).2) (ENNReal.ofReal_le_ofReal (bd _).2))
    exact ne_top_of_le_ne_top (ENNReal.mul_ne_top (ne_top_of_le_ne_top ENNReal.ofReal_ne_top (ll_total δ0 h1 h2 h3))
      (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top)) le
  refine ⟨⟨mG, ae_of_all _ fun t => ENNReal.ofReal_le_ofReal (bd _).2, ?_⟩, rep⟩
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t (t0 : 0 < t)
  have r := rep (log t)
  rw [exp_log t0] at r
  show ENNReal.ofReal (F (log t)) = _
  rw [r, ENNReal.ofReal_toReal (fin t)]

/-- if the solution vanishes a.e. then `F = 0` -/
theorem ll_vanish {q : ℝ × ℝ} {F : ℝ → ℝ} (mF : Measurable F)
    (rep : ∀ v, F v = (Bq q.1 q.2 (fun t => ENNReal.ofReal (F (log t))) (fun t => ENNReal.ofReal (F (log t))) (exp v)).toReal)
    (z : ∀ᵐ t ∂volume.restrict (Ioi (0:ℝ)), ENNReal.ofReal (F (log t)) = 0) (v : ℝ) : F v = 0 := by
  have mG : Measurable fun t => ENNReal.ofReal (F (log t)) := (mF.comp measurable_log).ennreal_ofReal
  have z' := env_ae_mul (exp_pos v) z
  have q1 : Measure.QuasiMeasurePreserving (Prod.fst : ℝ × ℝ → ℝ) volume volume := by
    rw [Measure.volume_eq_prod]; exact Measure.quasiMeasurePreserving_fst
  have : Bq q.1 q.2 (fun t => ENNReal.ofReal (F (log t))) (fun t => ENNReal.ofReal (F (log t))) (exp v) = 0 := by
    rw [ll_Bq mG mG, ← lintegral_zero (μ := (volume : Measure (ℝ × ℝ)).restrict LS)]
    refine lintegral_congr_ae ?_
    filter_upwards [ae_restrict_of_ae (q1.ae z'), ae_restrict_mem LS_meas] with p hp m
    rw [hp m.1, mul_zero, zero_mul]
  rw [rep v, this, ENNReal.toReal_zero]

theorem ll_zero_at {q : ℝ × ℝ} {C : ℝ} {F : ℝ → ℝ} (mF : Measurable F) (b0 : 0 < q.2) (h2 : q.2 ≤ q.1)
    (hs : q.1 + q.2 < 1) (S : Sol q.1 q.2 C (fun t => ENNReal.ofReal (F (log t))))
    (rep : ∀ v, F v = (Bq q.1 q.2 (fun t => ENNReal.ofReal (F (log t))) (fun t => ENNReal.ofReal (F (log t))) (exp v)).toReal)
    (fin : F 0 = 0) (fint : Bq q.1 q.2 (fun t => ENNReal.ofReal (F (log t))) (fun t => ENNReal.ofReal (F (log t))) 1 ≠ ⊤)
    (LSpos : (volume : Measure (ℝ × ℝ)) LS ≠ 0) (v : ℝ) : F v = 0 := by
  refine ll_vanish mF rep ?_ v
  by_contra ne
  have pos := env_sol_pos S b0 h2 hs ne
  set G : ℝ → ℝ≥0∞ := fun t => ENNReal.ofReal (F (log t)) with hG
  have mG : Measurable G := S.meas
  have zero : Bq q.1 q.2 G G 1 = 0 := by
    have r := rep 0
    rw [fin, exp_zero] at r
    exact (ENNReal.toReal_eq_zero_iff _).1 r.symm |>.resolve_right fint
  have mI : Measurable fun p : ℝ × ℝ => ENNReal.ofReal (Kq q.1 q.2 p.1 p.2) * G (1 * p.1) * G (1 * p.2) :=
    ((env_Kq_meas q.1 q.2).ennreal_ofReal.mul (mG.comp (measurable_fst.const_mul 1))).mul
      (mG.comp (measurable_snd.const_mul 1))
  rw [ll_Bq mG mG, lintegral_eq_zero_iff mI] at zero
  have q1 : Measure.QuasiMeasurePreserving (Prod.fst : ℝ × ℝ → ℝ) volume volume := by
    rw [Measure.volume_eq_prod]; exact Measure.quasiMeasurePreserving_fst
  have q2 : Measure.QuasiMeasurePreserving (Prod.snd : ℝ × ℝ → ℝ) volume volume := by
    rw [Measure.volume_eq_prod]; exact Measure.quasiMeasurePreserving_snd
  have p' := (ae_restrict_iff' measurableSet_Ioi).1 pos
  have F1 : ∀ᵐ p ∂(volume : Measure (ℝ × ℝ)).restrict LS, False := by
    filter_upwards [zero, ae_restrict_of_ae (q1.ae p'), ae_restrict_of_ae (q2.ae p'), ae_restrict_mem LS_meas]
      with p z a c m
    have p1 : 0 < p.1 := m.1
    have p2 : 0 < p.2 := by linarith [m.2.1, m.2.2]
    have K : 0 < Kq q.1 q.2 p.1 p.2 := by unfold Kq; positivity
    simp only [one_mul, Pi.zero_apply] at z
    exact mul_ne_zero (mul_ne_zero (ENNReal.ofReal_pos.2 K).ne' (a p1)) (c p2) z
  rw [Filter.eventually_false_iff_eq_bot, ae_eq_bot, Measure.restrict_eq_zero] at F1
  exact LSpos F1

/-! ### the representative -/
/-- uniform regular representative `f = x^(1+a+b) φ / c` in log size, bounded below on the left -/
lemma left_rep {K : Set (ℝ × ℝ)} (hK : IsCompact K) (h : ∀ q ∈ K, 0 < q.2 ∧ q.2 < q.1 ∧ q.1 + q.2 < 1) :
    ∃ C : NNReal, ∃ δ > (0:ℝ), ∃ V : ℝ, ∀ q ∈ K, ∀ φ, Pr q.1 q.2 φ → ∃ f : ℝ → ℝ,
      LipschitzWith C f ∧ (∀ v, 0 ≤ f v ∧ f v ≤ C) ∧ (∀ v ≤ V, δ ≤ f v) ∧
      (∀ v, f v = Lc q * LB q f v) ∧
      (∀ᵐ x ∂volume.restrict (Ioi 0), φ x = Lc q * f (log x) * x ^ (-1 - q.1 - q.2)) := by
  obtain ⟨δ, δ0, hδ⟩ := env_delta hK h
  obtain ⟨Cg, Cg0, hC⟩ := env_sol δ0
  set C := Cg ^ 2 * (8 / δ ^ 2) with hCdef
  have C0 : 0 < C := by positivity
  obtain ⟨L, L0, hL⟩ := ll_lip δ0 C0
  -- the representative `r` of `x^(1+a+b) φ` in log size
  have rep : ∀ q ∈ K, ∀ φ, Pr q.1 q.2 φ → ∃ r : ℝ → ℝ, (∀ v, r v ∈ Icc 0 C) ∧ (∀ x y, |r x - r y| ≤ L * |x - y|) ∧
      (∀ v, r v = LB q r v) ∧ ∀ᵐ x ∂volume.restrict (Ioi 0), r (log x) = x ^ (1 + q.1 + q.2) * φ x := by
    intro q hq φ p
    obtain ⟨h1, h2, h3⟩ := hδ q hq
    obtain ⟨S, _⟩ := hC q.1 q.2 h1 h2 h3 φ p
    set g := gq q.1 q.2 φ with hg
    have mg : Measurable g := S.meas
    set gb : ℝ → ℝ≥0∞ := fun t => min (g t) (ENNReal.ofReal Cg) with hgb
    have mgb : Measurable gb := mg.min measurable_const
    have gbg : ∀ᵐ t ∂volume.restrict (Ioi 0), gb t = g t := S.bd.mono fun t ht => min_eq_left ht
    have Bbg : ∀ t, 0 < t → Bq q.1 q.2 gb gb t = Bq q.1 q.2 g g t := fun t t0 => by
      have s := env_ae_mul t0 gbg
      have q1 : Measure.QuasiMeasurePreserving (Prod.fst : ℝ × ℝ → ℝ) volume volume := by
        rw [Measure.volume_eq_prod]; exact Measure.quasiMeasurePreserving_fst
      have q2 : Measure.QuasiMeasurePreserving (Prod.snd : ℝ × ℝ → ℝ) volume volume := by
        rw [Measure.volume_eq_prod]; exact Measure.quasiMeasurePreserving_snd
      rw [ll_Bq mgb mgb, ll_Bq mg mg]
      refine lintegral_congr_ae ?_
      filter_upwards [ae_restrict_of_ae (q1.ae s), ae_restrict_of_ae (q2.ae s), ae_restrict_mem LS_meas] with w a b m
      have w2 : 0 < w.2 := by linarith [m.2.1, m.2.2]
      rw [a m.1, b w2]
    have Ble : ∀ t, 0 < t → Bq q.1 q.2 g g t ≤ ENNReal.ofReal C := fun t t0 => by
      rw [← Bbg t t0]
      have le : Bq q.1 q.2 gb gb t ≤ (∫⁻ w in LS, ENNReal.ofReal (Kq q.1 q.2 w.1 w.2)) *
          (ENNReal.ofReal Cg * ENNReal.ofReal Cg) := by
        rw [ll_Bq mgb mgb, ← lintegral_mul_const' _ _ (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top)]
        refine lintegral_mono fun w => ?_
        rw [mul_assoc]
        exact mul_le_mul' le_rfl (mul_le_mul' (min_le_right _ _) (min_le_right _ _))
      refine le.trans ((mul_le_mul' (ll_total δ0 h1 h2 h3) le_rfl).trans_eq ?_)
      rw [← ENNReal.ofReal_mul Cg0.le, ← ENNReal.ofReal_mul (by positivity)]
      congr 1; rw [hCdef]; ring
    set r : ℝ → ℝ := fun v => (Bq q.1 q.2 g g (exp v)).toReal with hr
    have mr : Measurable r := ((ll_Bq_meas mg mg).comp measurable_exp).ennreal_toReal
    have rbd : ∀ v, r v ∈ Icc 0 C := fun v =>
      ⟨ENNReal.toReal_nonneg, ENNReal.toReal_le_of_le_ofReal C0.le (Ble _ (exp_pos v))⟩
    have rg : ∀ᵐ t ∂volume.restrict (Ioi 0), ENNReal.ofReal (r (log t)) = g t := by
      filter_upwards [S.eq, ae_restrict_mem measurableSet_Ioi] with t ht (t0 : 0 < t)
      rw [hr]; dsimp only
      rw [exp_log t0, ENNReal.ofReal_toReal (ne_top_of_le_ne_top ENNReal.ofReal_ne_top (Ble t t0)), ← ht]
    have req : ∀ v, r v = LB q r v := fun v => by
      rw [ll_LB mr (fun v => (rbd v).1) v]
      set H : ℝ → ℝ≥0∞ := fun t => ENNReal.ofReal (r (log t)) with hH
      have mH : Measurable H := (mr.comp measurable_log).ennreal_ofReal
      have s := env_ae_mul (exp_pos v) rg
      have q1 : Measure.QuasiMeasurePreserving (Prod.fst : ℝ × ℝ → ℝ) volume volume := by
        rw [Measure.volume_eq_prod]; exact Measure.quasiMeasurePreserving_fst
      have q2 : Measure.QuasiMeasurePreserving (Prod.snd : ℝ × ℝ → ℝ) volume volume := by
        rw [Measure.volume_eq_prod]; exact Measure.quasiMeasurePreserving_snd
      have : Bq q.1 q.2 H H (exp v) = Bq q.1 q.2 g g (exp v) := by
        rw [ll_Bq mH mH, ll_Bq mg mg]
        refine lintegral_congr_ae ?_
        filter_upwards [ae_restrict_of_ae (q1.ae s), ae_restrict_of_ae (q2.ae s), ae_restrict_mem LS_meas] with w a b m
        have w2 : 0 < w.2 := by linarith [m.2.1, m.2.2]
        rw [show H (exp v * w.1) = g (exp v * w.1) from a m.1, show H (exp v * w.2) = g (exp v * w.2) from b w2]
      rw [this]
    have rabs : ∀ v, |r v| ≤ C := fun v => by rw [abs_of_nonneg (rbd v).1]; exact (rbd v).2
    have rlip := hL q h1 h2 h3 r mr rabs req
    refine ⟨r, rbd, fun x y => ?_, req, ?_⟩
    · rcases le_total y x with c | c
      · have := rlip y (x - y) (by linarith)
        rwa [add_sub_cancel, ← abs_of_nonneg (show 0 ≤ x - y by linarith)] at this
      · have := rlip x (y - x) (by linarith)
        rwa [add_sub_cancel, ← abs_of_nonneg (show 0 ≤ y - x by linarith), abs_sub_comm, abs_sub_comm y] at this
    · filter_upwards [rg, ae_restrict_mem measurableSet_Ioi] with t ht (t0 : 0 < t)
      have n : 0 ≤ t ^ (1 + q.1 + q.2) * φ t := mul_nonneg (rpow_nonneg t0.le _) (p.nn t)
      exact (ENNReal.ofReal_eq_ofReal_iff (rbd _).1 n).1 ht
  -- the uniform lower bound on the left
  obtain ⟨εs, εs0, hsmall⟩ := env_sol_small (C := C) δ0
  obtain ⟨εr, εr0, x0, x00, x1, x01, hreach⟩ := env_reach hK h
  set ε := min εs εr with hε
  have ε0 : 0 < ε := lt_min εs0 εr0
  have low : ∃ η > 0, ∃ V : ℝ, ∀ q ∈ K, ∀ φ, Pr q.1 q.2 φ → ∀ r : ℝ → ℝ, (∀ v, r v ∈ Icc 0 C) →
      (∀ x y, |r x - r y| ≤ L * |x - y|) → (∀ v, r v = LB q r v) →
      (∀ᵐ x ∂volume.restrict (Ioi 0), r (log x) = x ^ (1 + q.1 + q.2) * φ x) → ∀ v ≤ V, η ≤ r v := by
    by_contra bad
    have seq : ∀ n : ℕ, ∃ q ∈ K, ∃ r : ℝ → ℝ, ∃ v : ℝ, (∀ v, r v ∈ Icc 0 C) ∧ (∀ x y, |r x - r y| ≤ L * |x - y|) ∧
        (∀ v, r v = LB q r v) ∧ (∃ u ∈ Icc (log x0) (log x1), ε ≤ r u) ∧ v ≤ -(n:ℝ) ∧ r v < 1 / (n + 1) := by
      intro n
      by_contra none
      refine bad ⟨1 / (n + 1), by positivity, -(n:ℝ), fun q hq φ p r rbd rlip req rg v hv => ?_⟩
      by_contra c
      refine none ⟨q, hq, r, v, rbd, rlip, req, ?_, hv, not_le.1 c⟩
      by_contra nou
      refine hreach q hq φ p ?_
      have sub : Ioo x0 x1 ⊆ Ioi 0 := fun x hx => x00.trans hx.1
      filter_upwards [ae_restrict_of_ae_restrict_of_subset sub rg, ae_restrict_mem measurableSet_Ioo] with x hx m
      rw [← hx]
      have x0' : 0 < x := x00.trans m.1
      have : r (log x) < ε := by
        by_contra c'
        exact nou ⟨log x, ⟨log_le_log x00 m.1.le, log_le_log x0' m.2.le⟩, not_lt.1 c'⟩
      exact (this.trans_le (min_le_right _ _)).le
    choose q hq r v rbd rlip req reach vn rv using seq
    have rc : ∀ n, Continuous (r n) := fun n => by
      have : LipschitzWith L.toNNReal (r n) := LipschitzWith.of_dist_le_mul fun x y => by
        rw [Real.dist_eq, Real.dist_eq, Real.coe_toNNReal _ L0]
        exact rlip _ _ _
      exact this.continuous
    have LSpos : (volume : Measure (ℝ × ℝ)) LS ≠ 0 := fun z => by
      have h := LB_one_pos (h _ (hq 0))
      rw [ll_one, setIntegral_measure_zero _ z] at h
      exact lt_irrefl _ h
    -- limits of translates
    have lim : ∀ σ : ℕ → ℕ, StrictMono σ → ∀ w : ℕ → ℝ, ∃ Q ∈ K, ∃ F : ℝ → ℝ, ∃ τ : ℕ → ℕ, StrictMono τ ∧
        (∀ x, Tendsto (fun n => r (σ (τ n)) (x + w (σ (τ n)))) atTop (𝓝 (F x))) ∧
        (F 0 = 0 → ∀ x, F x = 0) ∧ ((∀ x ≤ 0, F x ≤ ε) → ∀ x, F x = 0) := by
      intro σ _ w
      obtain ⟨Q, QK, F, τ, τm, tF, Flip, Fbd, Feq⟩ := ll_limit δ0 L0 hK hδ (fun n => q (σ n)) (fun n => hq _)
        (fun n => r (σ n)) (fun n => rbd _) (fun n => rlip _) (fun n => req _) (fun n => w (σ n))
      obtain ⟨h1, h2, h3⟩ := hδ Q QK
      have mF : Measurable F := by
        have : LipschitzWith L.toNNReal F := LipschitzWith.of_dist_le_mul fun x y => by
          rw [Real.dist_eq, Real.dist_eq, Real.coe_toNNReal _ L0]
          exact Flip _ _
        exact this.continuous.measurable
      obtain ⟨S, Frep⟩ := ll_sol δ0 h1 h2 h3 mF Fbd Feq
      refine ⟨Q, QK, F, τ, τm, tF, fun z => ?_, fun small => ?_⟩
      · have fint : Bq Q.1 Q.2 (fun t => ENNReal.ofReal (F (log t))) (fun t => ENNReal.ofReal (F (log t))) 1 ≠ ⊤ := by
          have mG := S.meas
          have le : Bq Q.1 Q.2 (fun t => ENNReal.ofReal (F (log t))) (fun t => ENNReal.ofReal (F (log t))) 1
              ≤ (∫⁻ w in LS, ENNReal.ofReal (Kq Q.1 Q.2 w.1 w.2)) * (ENNReal.ofReal C * ENNReal.ofReal C) := by
            rw [ll_Bq mG mG, ← lintegral_mul_const' _ _ (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top)]
            refine lintegral_mono fun w => ?_
            rw [mul_assoc]
            exact mul_le_mul' le_rfl (mul_le_mul' (ENNReal.ofReal_le_ofReal (Fbd _).2)
              (ENNReal.ofReal_le_ofReal (Fbd _).2))
          exact ne_top_of_le_ne_top (ENNReal.mul_ne_top (ne_top_of_le_ne_top ENNReal.ofReal_ne_top
            (ll_total δ0 h1 h2 h3)) (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top)) le
        have Qh := h Q QK
        exact ll_zero_at mF Qh.1 h2 Qh.2.2 S Frep z fint LSpos
      · refine ll_vanish mF Frep (hsmall Q.1 Q.2 h1 h2 h3 _ S 1 one_pos ?_)
        filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
        exact ENNReal.ofReal_le_ofReal ((small _ (log_nonpos ht.1.le ht.2.le)).trans (min_le_left _ _))
    -- first: translates at the small values vanish in the limit
    obtain ⟨_, _, F, σ, σm, tF, Fz, _⟩ := lim id strictMono_id v
    simp only [id] at tF
    have one : Tendsto (fun n : ℕ => 1 / ((σ n : ℝ) + 1)) atTop (𝓝 0) :=
      tendsto_one_div_add_atTop_nhds_zero_nat.comp σm.tendsto_atTop
    have F0 : F 0 = 0 := by
      have t0 : Tendsto (fun n => r (σ n) (0 + v (σ n))) atTop (𝓝 0) := by
        refine squeeze_zero (fun n => (rbd _ _).1) (fun n => ?_) one
        rw [zero_add]; exact (rv _).le
      exact tendsto_nhds_unique (tF 0) t0
    have Fall := Fz F0
    -- the first later time at which the level `ε` is reached
    obtain ⟨N, hN⟩ := exists_nat_gt (max (-(log x0)) (1 / ε))
    have big : ∀ n, N ≤ n → v n < log x0 ∧ r n (v n) < ε := fun n hn => by
      have nN : (N:ℝ) ≤ n := by exact_mod_cast hn
      refine ⟨by linarith [vn n, le_max_left (-(log x0)) (1 / ε)], (rv n).trans ?_⟩
      have : 1 / ε < n + 1 := by linarith [le_max_right (-(log x0)) (1 / ε)]
      rw [div_lt_iff₀ (by positivity)]
      rw [div_lt_iff₀ ε0] at this
      linarith
    set t : ℕ → ℝ := fun n => sInf {x | v n ≤ x ∧ ε ≤ r n x} with ht
    have tp : ∀ n, N ≤ n → v n < t n ∧ r n (t n) = ε ∧ ∀ x, v n ≤ x → x < t n → r n x < ε := by
      intro n hn
      set S := {x | v n ≤ x ∧ ε ≤ r n x} with hS
      obtain ⟨u, hu, ru⟩ := reach n
      have ne : S.Nonempty := ⟨u, (big n hn).1.le.trans hu.1, ru⟩
      have bddS : BddBelow S := ⟨v n, fun x hx => hx.1⟩
      have cl : IsClosed S := isClosed_Ici.inter (isClosed_le continuous_const (rc n))
      have mem : t n ∈ S := cl.csInf_mem ne bddS
      have before : ∀ x, v n ≤ x → x < t n → r n x < ε := fun x hx hxt => by
        by_contra c
        exact (csInf_le bddS (show x ∈ S from ⟨hx, not_lt.1 c⟩)).not_gt hxt
      have vt : v n < t n := by
        refine lt_of_le_of_ne mem.1 fun e => ?_
        have := mem.2
        rw [← e] at this
        exact absurd (big n hn).2 (not_lt.2 this)
      refine ⟨vt, le_antisymm ?_ mem.2, before⟩
      have : t n ∈ closure (Ico (v n) (t n)) := by
        rw [closure_Ico vt.ne]; exact ⟨vt.le, le_rfl⟩
      exact le_on_closure (fun x hx => (before x hx.1 hx.2).le) (rc n).continuousOn continuousOn_const this
    have far : Tendsto (fun n => t (σ n) - v (σ n)) atTop atTop := by
      refine tendsto_atTop.2 fun R => ?_
      by_contra c
      have fr : ∃ᶠ n in atTop, t (σ n) - v (σ n) ∈ Icc 0 R := by
        refine ((not_eventually.1 c).and_eventually (eventually_ge_atTop N)).mono fun n hn => ?_
        have := (tp _ (hn.2.trans (σm.id_le n))).1
        exact ⟨by linarith, (not_le.1 hn.1).le⟩
      obtain ⟨d, _, κ, κm, td⟩ := (isCompact_Icc (a := (0:ℝ)) (b := R)).tendsto_subseq' fr
      have a : Tendsto (fun n => r (σ (κ n)) (d + v (σ (κ n)))) atTop (𝓝 0) := by
        have := (tF d).comp κm.tendsto_atTop
        rwa [Fall d] at this
      have b : Tendsto (fun n => r (σ (κ n)) (d + v (σ (κ n))) + L * |t (σ (κ n)) - v (σ (κ n)) - d|) atTop (𝓝 0) := by
        have := ((tendsto_sub_nhds_zero_iff.2 td).abs).const_mul L
        rw [abs_zero, mul_zero] at this
        simpa using a.add this
      have : ε ≤ 0 := by
        refine ge_of_tendsto b ((eventually_ge_atTop N).mono fun n hn => ?_)
        have big' : N ≤ σ (κ n) := hn.trans ((κm.id_le n).trans (σm.id_le _))
        have e := (tp _ big').2.1
        have l := rlip (σ (κ n)) (t (σ (κ n))) (d + v (σ (κ n)))
        rw [e, show t (σ (κ n)) - (d + v (σ (κ n))) = t (σ (κ n)) - v (σ (κ n)) - d by ring] at l
        linarith [le_abs_self (ε - r (σ (κ n)) (d + v (σ (κ n))))]
      linarith
    -- second: the limit at these times stays below `ε` on the left
    obtain ⟨_, _, G, τ, τm, tG, _, Gs⟩ := lim σ σm t
    have G0 : G 0 = ε := by
      refine tendsto_nhds_unique (tG 0) (tendsto_const_nhds.congr' ?_)
      filter_upwards [eventually_ge_atTop N] with n hn
      rw [zero_add, (tp _ (hn.trans ((τm.id_le n).trans (σm.id_le _)))).2.1]
    have Gle : ∀ x ≤ 0, G x ≤ ε := by
      intro x hx
      refine le_of_tendsto (tG x) ?_
      filter_upwards [eventually_ge_atTop N, (far.comp τm.tendsto_atTop).eventually_ge_atTop (-x)] with n hn hf
      have big' : N ≤ σ (τ n) := hn.trans ((τm.id_le n).trans (σm.id_le _))
      have hf' : -x ≤ t (σ (τ n)) - v (σ (τ n)) := hf
      rcases hx.lt_or_eq with c | c
      · exact ((tp _ big').2.2 _ (by linarith) (by linarith)).le
      · rw [c, zero_add, (tp _ big').2.1]
    have := Gs Gle 0
    rw [G0] at this
    linarith
  obtain ⟨η, η0, V, hlow⟩ := low
  -- assemble
  set M := max (8 / δ ^ 2 * C) (8 / δ ^ 2 * L) with hM
  have M0 : 0 ≤ M := le_trans (by positivity) (le_max_left _ _)
  refine ⟨M.toNNReal, η / 2, by positivity, V, fun q hq φ p => ?_⟩
  obtain ⟨h1, h2, h3⟩ := hδ q hq
  obtain ⟨r, rbd, rlip, req, rg⟩ := rep q hq φ p
  set T := LB q (fun _ => 1) 0 with hT
  have Tpos : 0 < T := LB_one_pos (h q hq)
  have Tle : T ≤ 8 / δ ^ 2 := by
    rw [hT, ll_one]
    exact ll_setle LS_meas (fun w hw => Lwt_nn hw) (by positivity) (ll_total δ0 h1 h2 h3)
  have Tge : 1 / 2 ≤ T := by
    have W := ll_int δ0 h1 h2 h3
    set Sq : Set (ℝ × ℝ) := Ioo (0:ℝ) 1 ×ˢ Ioo (1:ℝ) 2 with hSq
    have sub : Sq ⊆ LS := fun w hw => ⟨hw.1.1, hw.1.2, by linarith [hw.1.1, hw.2.1]⟩
    have vol : (volume : Measure (ℝ × ℝ)).real Sq = 1 := by
      rw [hSq, Measure.volume_eq_prod, measureReal_prod_prod, Real.volume_real_Ioo_of_le zero_le_one,
        Real.volume_real_Ioo_of_le one_le_two]
      norm_num
    have le : ∀ w ∈ Sq, (1 / 2 : ℝ) ≤ Lwt q w := fun w hw => by
      have w1 := hw.1.1
      have w2 : 0 < w.2 := by linarith [hw.2.1]
      have A : ∀ i : ℝ, 0 ≤ i → 1 ≤ w.1 ^ (-i) := fun i i0 =>
        one_le_rpow_of_pos_of_le_one_of_nonpos w1 hw.1.2.le (by linarith)
      have B : ∀ j : ℝ, 0 ≤ j → j ≤ 1 → (1 / 4 : ℝ) ≤ w.2 ^ (-1 - j) := fun j j0 j1 => by
        have a : (2:ℝ) ^ (-2 : ℝ) ≤ w.2 ^ (-1 - j) :=
          (rpow_le_rpow_of_exponent_le one_le_two (by linarith)).trans
            (rpow_le_rpow_of_nonpos w2 hw.2.2.le (by linarith))
        have b : (2:ℝ) ^ (-2 : ℝ) = 1 / 4 := by
          rw [rpow_neg zero_le_two, rpow_two]; norm_num
        rwa [b] at a
      have q1 : 0 ≤ q.1 := by linarith
      have q2 : 0 ≤ q.2 := by linarith
      have m1 := mul_le_mul (A _ q1) (B q.2 q2 (by linarith)) (by norm_num) (rpow_nonneg w1.le _)
      have m2 := mul_le_mul (A _ q2) (B q.1 q1 (by linarith)) (by norm_num) (rpow_nonneg w1.le _)
      unfold Lwt
      linarith
    have mSq : MeasurableSet Sq := measurableSet_Ioo.prod measurableSet_Ioo
    have finSq : (volume : Measure (ℝ × ℝ)) Sq ≠ ⊤ := fun c => by
      rw [measureReal_def, c] at vol
      simp at vol
    have a : 1 / 2 ≤ ∫ w in Sq, Lwt q w := by
      have := setIntegral_ge_of_const_le_real mSq finSq le (W.mono_set sub)
      rwa [vol, mul_one] at this
    rw [hT, ll_one]
    refine a.trans (setIntegral_mono_set W ?_ sub.eventuallyLE)
    filter_upwards [ae_restrict_mem LS_meas] with w hw
    exact Lwt_nn hw
  set f : ℝ → ℝ := fun v => T * r v with hf
  have fbd : ∀ v, 0 ≤ f v ∧ f v ≤ M := fun v =>
    ⟨mul_nonneg Tpos.le (rbd v).1, (mul_le_mul Tle (rbd v).2 (rbd v).1 (by positivity)).trans (le_max_left _ _)⟩
  have Lc' : Lc q = T⁻¹ := rfl
  refine ⟨f, ?_, fun v => ?_, fun v hv => ?_, fun v => ?_, ?_⟩
  · refine LipschitzWith.of_dist_le_mul fun x y => ?_
    rw [Real.dist_eq, Real.dist_eq, Real.coe_toNNReal _ M0, hf]
    dsimp only
    rw [← mul_sub, abs_mul, abs_of_pos Tpos]
    refine (mul_le_mul Tle (rlip x y) (abs_nonneg _) (by positivity)).trans ?_
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (le_max_right _ _) (abs_nonneg _)
  · rw [Real.coe_toNNReal _ M0]; exact fbd v
  · have := hlow q hq φ p r rbd rlip req rg v hv
    calc η / 2 = 1 / 2 * η := by ring
      _ ≤ T * r v := mul_le_mul Tge this η0.le Tpos.le
  · have e : LB q f v = T ^ 2 * LB q r v := by
      unfold LB
      rw [← integral_const_mul]
      refine integral_congr_ae (ae_of_all _ fun w => ?_)
      simp only [hf]; ring
    rw [Lc', e, ← req v]
    show T * r v = _
    field_simp
  · filter_upwards [rg, ae_restrict_mem measurableSet_Ioi] with x hx (x0' : 0 < x)
    rw [Lc', hf]
    dsimp only
    rw [inv_mul_cancel_left₀ Tpos.ne', hx, mul_comm (x ^ (1 + q.1 + q.2)), mul_assoc, ← rpow_add x0',
      show 1 + q.1 + q.2 + (-1 - q.1 - q.2) = 0 by ring, rpow_zero, mul_one]

end
end Smol1
