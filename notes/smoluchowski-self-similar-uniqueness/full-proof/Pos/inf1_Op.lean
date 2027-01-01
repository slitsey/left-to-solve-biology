import Pos.inf1_Abs
import Pos.inf1_Cpt
import Pos.LeftLimit2
import Pos.Input2
/-! The flux operator and the mass functional on bounded continuous functions of the log size. A profile is
`φ x = G (log x) / (1 + x)^3 * x^(-1-a-b)`. -/
open MeasureTheory Set Filter Topology Real Bio.smoluchowski_self_similar_uniqueness
open scoped BoundedContinuousFunction
namespace Smol1
noncomputable section

def Adq (q : ℝ × ℝ) : Prop := 0 < q.2 ∧ q.2 ≤ q.1 ∧ q.1 + q.2 < 1
def cw (v : ℝ) : ℝ := (1 + exp v) ^ 3
def cW (v : ℝ) (p : ℝ × ℝ) : ℝ := cw v / (cw (v + log p.1) * cw (v + log p.2))
/-- the bilinear integral with kernel `k` and weight `cW` -/
def cJ (k : ℝ × ℝ → ℝ) (F L : ℝ → ℝ) (v : ℝ) : ℝ := ∫ p in LS, k p * (cW v p * (F (v + log p.1) * L (v + log p.2)))

lemma cw_pos (v : ℝ) : 0 < cw v := by unfold cw; positivity
lemma cw_ge (v : ℝ) : 1 ≤ cw v := one_le_pow₀ (by linarith [exp_pos v])
lemma cw_cont : Continuous cw := by unfold cw; fun_prop
lemma cw_log {x : ℝ} (x0 : 0 < x) : cw (log x) = (1 + x) ^ 3 := by rw [cw, exp_log x0]
lemma cW_pos (v : ℝ) (p : ℝ × ℝ) : 0 < cW v p := div_pos (cw_pos _) (mul_pos (cw_pos _) (cw_pos _))
lemma cW_cont (p : ℝ × ℝ) : Continuous fun v => cW v p :=
  cw_cont.div ((cw_cont.comp (by fun_prop)).mul (cw_cont.comp (by fun_prop))) fun _ => (mul_pos (cw_pos _) (cw_pos _)).ne'
lemma cW_meas (v : ℝ) : Measurable (cW v) := by unfold cW cw; fun_prop
lemma cW_le (v : ℝ) {p : ℝ × ℝ} (hp : p ∈ LS) : cW v p ≤ 1 := by
  obtain ⟨p1, p2⟩ := LS_pos hp
  unfold cW
  rw [div_le_one (mul_pos (cw_pos _) (cw_pos _))]
  unfold cw
  rw [← mul_pow, exp_add, exp_add, exp_log p1, exp_log p2]
  refine pow_le_pow_left₀ (by positivity) ?_ 3
  nlinarith [mul_pos (mul_pos (exp_pos v) p1) (mul_pos (exp_pos v) p2),
    mul_lt_mul_of_pos_left (show 1 < p.1 + p.2 by linarith [hp.2.2]) (exp_pos v)]

lemma cJ_bd (k : ℝ × ℝ → ℝ) (F L : ℝ →ᵇ ℝ) (v : ℝ) (p : ℝ × ℝ) :
    ‖k p * (cW v p * (F (v + log p.1) * L (v + log p.2)))‖ ≤ |k p| * cW v p * (‖F‖ * ‖L‖) := by
  rw [norm_mul, norm_mul, norm_mul, Real.norm_eq_abs, Real.norm_of_nonneg (cW_pos v p).le, ← mul_assoc]
  exact mul_le_mul_of_nonneg_left (mul_le_mul (F.norm_coe_le_norm _) (L.norm_coe_le_norm _) (norm_nonneg _) (norm_nonneg _))
    (mul_nonneg (abs_nonneg _) (cW_pos v p).le)

lemma cW_int {k : ℝ × ℝ → ℝ} (hk : IntegrableOn k LS) (v : ℝ) : IntegrableOn (fun p => |k p| * cW v p) LS :=
  hk.abs.mono' (hk.abs.aestronglyMeasurable.mul (cW_meas v).aestronglyMeasurable) (ae_restrict_of_forall_mem LS_meas fun p hp => by
    rw [Real.norm_of_nonneg (mul_nonneg (abs_nonneg _) (cW_pos v p).le)]
    exact mul_le_of_le_one_right (abs_nonneg _) (cW_le v hp))

lemma cJ_meas {k : ℝ × ℝ → ℝ} (hk : IntegrableOn k LS) (F L : ℝ →ᵇ ℝ) (v : ℝ) :
    AEStronglyMeasurable (fun p : ℝ × ℝ => k p * (cW v p * (F (v + log p.1) * L (v + log p.2)))) (volume.restrict LS) := by
  have := F.continuous.measurable
  have := L.continuous.measurable
  have := cW_meas v
  exact hk.aestronglyMeasurable.mul (by fun_prop : Measurable fun p : ℝ × ℝ => cW v p * (F (v + log p.1) * L (v + log p.2))).aestronglyMeasurable

lemma cJ_int {k : ℝ × ℝ → ℝ} (hk : IntegrableOn k LS) (F L : ℝ →ᵇ ℝ) (v : ℝ) :
    IntegrableOn (fun p => k p * (cW v p * (F (v + log p.1) * L (v + log p.2)))) LS :=
  ((cW_int hk v).mul_const _).mono' (cJ_meas hk F L v) (ae_of_all _ (cJ_bd k F L v))

lemma cJ_le {k m : ℝ × ℝ → ℝ} (hk : IntegrableOn k LS) (hm : IntegrableOn m LS) (le : ∀ p ∈ LS, |k p| ≤ m p) (F L : ℝ →ᵇ ℝ) (v : ℝ) :
    |cJ k F L v| ≤ (∫ p in LS, |m p| * cW v p) * (‖F‖ * ‖L‖) := by
  refine ((norm_integral_le_of_norm_le ((cW_int hk v).mul_const _) (ae_of_all _ (cJ_bd k F L v))).trans_eq
    (integral_mul_const _ _)).trans (mul_le_mul_of_nonneg_right ?_ (by positivity))
  exact setIntegral_mono_on (cW_int hk v) (cW_int hm v) LS_meas fun p hp =>
    mul_le_mul_of_nonneg_right ((le p hp).trans (le_abs_self _)) (cW_pos v p).le

lemma cJ_le' {k : ℝ × ℝ → ℝ} (hk : IntegrableOn k LS) (F L : ℝ →ᵇ ℝ) (v : ℝ) :
    |cJ k F L v| ≤ (∫ p in LS, |k p|) * ‖F‖ * ‖L‖ := by
  rw [mul_assoc]
  refine (cJ_le hk hk.abs (fun _ _ => le_rfl) F L v).trans (mul_le_mul_of_nonneg_right ?_ (by positivity))
  simp only [abs_abs]
  exact setIntegral_mono_on (cW_int hk v) hk.abs LS_meas fun p hp => mul_le_of_le_one_right (abs_nonneg _) (cW_le v hp)

lemma cJ_cont {k : ℝ × ℝ → ℝ} (hk : IntegrableOn k LS) (F L : ℝ →ᵇ ℝ) : Continuous (cJ k F L) := by
  refine continuous_of_dominated (bound := fun p => |k p| * (‖F‖ * ‖L‖)) (cJ_meas hk F L) (fun v => ?_)
    (hk.abs.mul_const _) (ae_of_all _ fun p => ?_)
  · exact ae_restrict_of_forall_mem LS_meas fun p hp => (cJ_bd k F L v p).trans
      (mul_le_mul_of_nonneg_right (mul_le_of_le_one_right (abs_nonneg _) (cW_le v hp)) (by positivity))
  · exact continuous_const.mul ((cW_cont p).mul ((F.continuous.comp (by fun_prop)).mul (L.continuous.comp (by fun_prop))))

/-- the bilinear operator on bounded continuous functions -/
def cO (k : ℝ × ℝ → ℝ) (hk : IntegrableOn k LS) : (ℝ →ᵇ ℝ) →L[ℝ] (ℝ →ᵇ ℝ) →L[ℝ] (ℝ →ᵇ ℝ) :=
  LinearMap.mkContinuous₂
    (LinearMap.mk₂ ℝ (fun F L => .ofNormedAddCommGroup (cJ k F L) (cJ_cont hk F L) _ (cJ_le' hk F L))
      (fun F F' L => by
        ext v
        refine Eq.trans ?_ (integral_add (cJ_int hk F L v) (cJ_int hk F' L v))
        exact integral_congr_ae (ae_of_all _ fun p => by simp only [BoundedContinuousFunction.coe_add, Pi.add_apply]; ring))
      (fun c F L => by
        ext v
        refine Eq.trans ?_ (integral_const_mul c _)
        exact integral_congr_ae (ae_of_all _ fun p => by simp only [BoundedContinuousFunction.coe_smul, smul_eq_mul]; ring))
      (fun F L L' => by
        ext v
        refine Eq.trans ?_ (integral_add (cJ_int hk F L v) (cJ_int hk F L' v))
        exact integral_congr_ae (ae_of_all _ fun p => by simp only [BoundedContinuousFunction.coe_add, Pi.add_apply]; ring))
      (fun c F L => by
        ext v
        refine Eq.trans ?_ (integral_const_mul c _)
        exact integral_congr_ae (ae_of_all _ fun p => by simp only [BoundedContinuousFunction.coe_smul, smul_eq_mul]; ring)))
    (∫ p in LS, |k p|) fun F L => (BoundedContinuousFunction.norm_le (by positivity)).2 (cJ_le' hk F L)

lemma cO_dist {k k' : ℝ × ℝ → ℝ} (hk : IntegrableOn k LS) (hk' : IntegrableOn k' LS) (F L : ℝ →ᵇ ℝ) :
    ‖cO k hk F L - cO k' hk' F L‖ ≤ (∫ p in LS, |k p - k' p|) * ‖F‖ * ‖L‖ := by
  have n : 0 ≤ ∫ p in LS, |k p - k' p| := integral_nonneg fun _ => abs_nonneg _
  refine (BoundedContinuousFunction.norm_le (by positivity)).2 fun v => ?_
  refine le_trans (le_of_eq (congrArg norm ?_)) (cJ_le' (hk.sub hk') F L v)
  refine (integral_sub (cJ_int hk F L v) (cJ_int hk' F L v)).symm.trans (integral_congr_ae (ae_of_all _ fun p => ?_))
  simp only [Pi.sub_apply]; ring

lemma L1_lim {α : Type*} [MeasurableSpace α] {μ : Measure α} {g : ℕ → α → ℝ} {f M : α → ℝ} (ig : ∀ n, Integrable (g n) μ)
    (hf : Integrable f μ) (iM : Integrable M μ) (b : ∀ n, ∀ᵐ x ∂μ, |g n x| ≤ M x)
    (t : ∀ᵐ x ∂μ, Tendsto (fun n => g n x) atTop (𝓝 (f x))) : Tendsto (fun n => ∫ x, |g n x - f x| ∂μ) atTop (𝓝 0) := by
  have := tendsto_integral_of_dominated_convergence (F := fun n x => |g n x - f x|) (f := fun _ => 0) (fun x => M x + |f x|)
    (fun n => ((ig n).sub hf).abs.aestronglyMeasurable) (iM.add hf.abs) (fun n => (b n).mono fun x hx => by
      rw [Real.norm_eq_abs, abs_abs]; exact (abs_sub _ _).trans (by linarith)) (t.mono fun x hx => by
      simpa using (hx.sub_const (f x)).abs)
  simpa using this

def cBl (q : ℝ × ℝ) (h : Adq q) : (ℝ →ᵇ ℝ) →L[ℝ] (ℝ →ᵇ ℝ) →L[ℝ] (ℝ →ᵇ ℝ) := cO (Lwt q) (Lwt_int h)

lemma cB_lim {K : Set (ℝ × ℝ)} (hK : IsCompact K) (h : ∀ q ∈ K, Adq q) {q : ℕ → ℝ × ℝ} {Q : ℝ × ℝ} (hq : ∀ n, q n ∈ K)
    (hQ : Q ∈ K) (tq : Tendsto q atTop (𝓝 Q)) : ∃ d : ℕ → ℝ, (∀ n, 0 ≤ d n) ∧ Tendsto d atTop (𝓝 0) ∧
      ∀ n F L, ‖cBl (q n) (h _ (hq n)) F L - cBl Q (h _ hQ) F L‖ ≤ d n * ‖F‖ * ‖L‖ := by
  obtain ⟨l, u, l0, lu, u1, b⟩ := exp_box hK ⟨Q, hQ⟩ fun q hq => ⟨(h q hq).1, (h q hq).2.1, (h q hq).2.2⟩
  refine ⟨fun n => ∫ p in LS, |Lwt (q n) p - Lwt Q p|, fun n => integral_nonneg fun _ => abs_nonneg _, ?_, fun n => cO_dist _ _⟩
  refine L1_lim (fun n => Lwt_int (h _ (hq n))) (Lwt_int (h _ hQ)) (Lmaj_int l0 lu u1) (fun n => ?_) ?_
  · refine ae_restrict_of_forall_mem LS_meas fun p hp => ?_
    rw [abs_of_nonneg (Lwt_nn hp)]
    obtain ⟨b1, b2, b3, b4⟩ := b _ (hq n)
    exact Lwt_le b1 b2 b3 b4 hp
  · refine ae_restrict_of_forall_mem LS_meas fun p hp => ?_
    obtain ⟨p1, p2⟩ := LS_pos hp
    have c : Continuous fun q : ℝ × ℝ => Lwt q p := by
      unfold Lwt
      exact ((continuous_const.rpow (by fun_prop) fun _ => .inl p1.ne').mul (continuous_const.rpow (by fun_prop) fun _ => .inl p2.ne')).add
        ((continuous_const.rpow (by fun_prop) fun _ => .inl p1.ne').mul (continuous_const.rpow (by fun_prop) fun _ => .inl p2.ne'))
    exact (c.tendsto Q).comp tq

/-- the operator is small at large sizes, uniformly in the exponents -/
lemma cJ_far {K : Set (ℝ × ℝ)} (hK : IsCompact K) (h : ∀ q ∈ K, Adq q) {ε : ℝ} (ε0 : 0 < ε) :
    ∃ R : ℝ, ∀ q ∈ K, ∀ v ≥ R, ∀ F L : ℝ →ᵇ ℝ, |cJ (Lwt q) F L v| ≤ ε * (‖F‖ * ‖L‖) := by
  rcases K.eq_empty_or_nonempty with rfl | ne
  · exact ⟨0, fun q hq => hq.elim⟩
  obtain ⟨l, u, l0, lu, u1, b⟩ := exp_box hK ne fun q hq => ⟨(h q hq).1, (h q hq).2.1, (h q hq).2.2⟩
  have iM := Lmaj_int l0 lu u1
  have T := tendsto_integral_filter_of_dominated_convergence (μ := volume.restrict LS) (l := atTop)
    (F := fun v p => |Lmaj l u p| * cW v p) (f := fun _ => 0) (fun p => |Lmaj l u p|)
    (Eventually.of_forall fun v => (cW_int iM v).aestronglyMeasurable)
    (Eventually.of_forall fun v => ae_restrict_of_forall_mem LS_meas fun p hp => by
      rw [Real.norm_of_nonneg (mul_nonneg (abs_nonneg _) (cW_pos v p).le)]
      exact mul_le_of_le_one_right (abs_nonneg _) (cW_le v hp)) iM.abs (ae_restrict_of_forall_mem LS_meas fun p hp => by
      obtain ⟨p1, p2⟩ := LS_pos hp
      have i : Tendsto (fun v => (exp v)⁻¹) atTop (𝓝 0) := tendsto_exp_atTop.inv_tendsto_atTop
      have z : Tendsto (fun v => cW v p) atTop (𝓝 0) := by
        refine squeeze_zero (fun v => (cW_pos v p).le) (g := fun v => (((exp v)⁻¹ * (exp v)⁻¹ + (exp v)⁻¹) / (p.1 * p.2)) ^ 3) (fun v => ?_)
          (by simpa using (((i.mul i).add i).div_const (p.1 * p.2)).pow 3)
        have x0 := exp_pos v
        unfold cW cw
        rw [exp_add, exp_add, exp_log p1, exp_log p2, ← mul_pow, ← div_pow,
          show ((exp v)⁻¹ * (exp v)⁻¹ + (exp v)⁻¹) / (p.1 * p.2) = (1 + exp v) / (exp v * p.1 * (exp v * p.2)) by field_simp]
        gcongr <;> linarith
      simpa using z.const_mul |Lmaj l u p|)
  rw [integral_zero] at T
  obtain ⟨R, hR⟩ := eventually_atTop.1 (T.eventually (Iic_mem_nhds ε0))
  refine ⟨R, fun q hq v hv F L => (cJ_le (Lwt_int (h q hq)) iM (fun p hp => ?_) F L v).trans
    (mul_le_mul_of_nonneg_right (hR v hv) (by positivity))⟩
  rw [abs_of_nonneg (Lwt_nn hp)]
  obtain ⟨b1, b2, b3, b4⟩ := b _ hq
  exact Lwt_le b1 b2 b3 b4 hp

/-! ### the mass functional -/
def cphi (q : ℝ × ℝ) (G : ℝ → ℝ) (x : ℝ) : ℝ := G (log x) / cw (log x) * |x| ^ (-1 - q.1 - q.2)
def cm (l x : ℝ) : ℝ := x ^ (-l) / (1 + x) ^ 3

lemma cphi_mul (q : ℝ × ℝ) (H : ℝ → ℝ) {x : ℝ} (x0 : 0 < x) : x * cphi q H x = cm (q.1 + q.2) x * H (log x) := by
  rw [cphi, cm, cw_log x0, abs_of_pos x0, show -1 - q.1 - q.2 = -(q.1 + q.2) - 1 by ring, rpow_sub_one x0.ne']
  field_simp

lemma rp3 {x : ℝ} (x0 : 0 < x) : (1 + x) ^ (-3 : ℝ) = ((1 + x) ^ 3)⁻¹ := by
  rw [rpow_neg (by linarith), show (3:ℝ) = (3:ℕ) by norm_num, rpow_natCast]

lemma cm_nn {l x : ℝ} (x0 : 0 < x) : 0 ≤ cm l x := by unfold cm; positivity
lemma cm_int {l : ℝ} (l0 : 0 < l) (l1 : l < 1) : IntegrableOn (cm l) (Ioi 0) := by
  have := env_int (a := l) (b := 0) (C := 1) (p := 1) (ξ := fun x => x ^ (-1 - l) * (1 + x) ^ (-3 : ℝ)) (by fun_prop) (fun x x0 => by
    rw [abs_of_nonneg (by positivity), sub_zero, one_mul]) zero_le_one (by linarith) (by linarith) (by norm_num)
  refine this.congr_fun (fun x (x0 : 0 < x) => ?_) measurableSet_Ioi
  simp only [cm]
  rw [rpow_one, show -1 - l = -l - 1 by ring, rpow_sub_one x0.ne', rp3 x0]
  field_simp

lemma cell_int {q : ℝ × ℝ} (h : Adq q) (H : ℝ →ᵇ ℝ) : IntegrableOn (fun x => cm (q.1 + q.2) x * H (log x)) (Ioi 0) :=
  (cm_int (by linarith [h.1, h.2.1]) h.2.2).mul_bdd (H.continuous.measurable.comp measurable_log).aestronglyMeasurable
    (ae_of_all _ fun _ => H.norm_coe_le_norm _)

/-- `∫ x φ(x) dx` -/
def cell (q : ℝ × ℝ) (h : Adq q) : (ℝ →ᵇ ℝ) →L[ℝ] ℝ :=
  LinearMap.mkContinuous
    { toFun := fun H => ∫ x in Ioi 0, cm (q.1 + q.2) x * H (log x)
      map_add' := fun F G => by
        rw [← integral_add (cell_int h F) (cell_int h G)]
        congr 1; funext v; simp only [BoundedContinuousFunction.coe_add, Pi.add_apply]; ring
      map_smul' := fun c F => by
        rw [RingHom.id_apply, smul_eq_mul, ← integral_const_mul]
        congr 1; funext v; simp only [BoundedContinuousFunction.coe_smul, smul_eq_mul]; ring }
    (∫ x in Ioi 0, |cm (q.1 + q.2) x|) fun H => by
      refine (norm_integral_le_of_norm_le ((cm_int (by linarith [h.1, h.2.1]) h.2.2).abs.mul_const ‖H‖) (ae_of_all _ fun v => ?_)).trans_eq
        (integral_mul_const _ _)
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_left (H.norm_coe_le_norm _) (norm_nonneg _)

lemma cell_apply (q : ℝ × ℝ) (h : Adq q) (H : ℝ →ᵇ ℝ) : cell q h H = ∫ x in Ioi 0, x * cphi q H x :=
  setIntegral_congr_fun measurableSet_Ioi fun _ x0 => (cphi_mul q H x0).symm

lemma cell_lim {q : ℕ → ℝ × ℝ} {Q : ℝ × ℝ} (h : ∀ n, Adq (q n)) (hQ : Adq Q) (tq : Tendsto q atTop (𝓝 Q)) :
    Tendsto (fun n => cell (q n) (h n)) atTop (𝓝 (cell Q hQ)) := by
  have l0 : 0 < Q.1 + Q.2 := by linarith [hQ.1, hQ.2.1]
  have l1 := hQ.2.2
  have tl : Tendsto (fun n => (q n).1 + (q n).2) atTop (𝓝 (Q.1 + Q.2)) := ((continuous_fst.add continuous_snd).tendsto Q).comp tq
  obtain ⟨N, hN⟩ := eventually_atTop.1 (tl.eventually (Icc_mem_nhds (half_lt_self l0) (show Q.1 + Q.2 < (Q.1 + Q.2 + 1) / 2 by linarith)))
  have i := fun n => cm_int (by linarith [(h n).1, (h n).2.1] : 0 < (q n).1 + (q n).2) (h n).2.2
  have L := L1_lim (fun n => i (n + N)) (cm_int l0 l1) ((cm_int (half_pos l0) (by linarith)).add
      (cm_int (l := (Q.1 + Q.2 + 1) / 2) (by linarith) (by linarith)))
    (fun n => ae_restrict_of_forall_mem measurableSet_Ioi fun x (x0 : 0 < x) => by
      obtain ⟨h1, h2⟩ := hN (n + N) (Nat.le_add_left _ _)
      rw [abs_of_nonneg (cm_nn x0), Pi.add_apply]
      have m : ∀ l l', x ^ (-l) ≤ x ^ (-l') → cm l x ≤ cm l' x := fun l l' g =>
        div_le_div_of_nonneg_right g (by positivity)
      rcases le_total x 1 with x1 | x1
      · exact (m _ _ (rpow_le_rpow_of_exponent_ge x0 x1 (neg_le_neg h2))).trans (le_add_of_nonneg_left (cm_nn x0))
      · exact (m _ _ (rpow_le_rpow_of_exponent_le x1 (neg_le_neg h1))).trans (le_add_of_nonneg_right (cm_nn x0)))
    (ae_restrict_of_forall_mem measurableSet_Ioi fun x (x0 : 0 < x) =>
      (((continuous_const.rpow continuous_neg fun _ => .inl (ne_of_gt x0)).div_const _).tendsto _).comp
        (tl.comp (tendsto_add_atTop_nat N)))
  refine (tendsto_add_atTop_iff_nat N).1 (clm_lim (fun _ => integral_nonneg fun _ => abs_nonneg _) L fun n H => ?_)
  have e : cell (q (n + N)) (h _) H - cell Q hQ H =
      ∫ x in Ioi 0, (cm ((q (n + N)).1 + (q (n + N)).2) x - cm (Q.1 + Q.2) x) * H (log x) := by
    refine (integral_sub (cell_int (h _) H) (cell_int hQ H)).symm.trans (integral_congr_ae (ae_of_all _ fun x => ?_))
    simp only [sub_mul]
  rw [e]
  refine (norm_integral_le_of_norm_le (((i _).sub (cm_int l0 l1)).abs.mul_const ‖H‖) (ae_of_all _ fun v => ?_)).trans_eq
    (integral_mul_const _ _)
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_left (H.norm_coe_le_norm _) (norm_nonneg _)

end
end Smol1
