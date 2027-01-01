import Pos.Continuation1
import Pos.Continuation6
import Pos.EnvBound
import Pos.LeftLimit2
/-! The mass functional, the dictionary profiles ↔ bounded solutions, and the starting operator. -/
open MeasureTheory Set Filter Topology Real Bio.smoluchowski_self_similar_uniqueness
open scoped BoundedContinuousFunction ENNReal
namespace Smol1
noncomputable section

def cB (q : ℝ × ℝ) (h : Adq q) : (ℝ →ᵇ ℝ) →L[ℝ] (ℝ →ᵇ ℝ) →L[ℝ] (ℝ →ᵇ ℝ) := cOp q h cW cwt_W
def cB1 (q : ℝ × ℝ) (h : Adq q) : (ℝ →ᵇ ℝ) →L[ℝ] (ℝ →ᵇ ℝ) →L[ℝ] (ℝ →ᵇ ℝ) := cOp q h (fun _ _ => 1) cwt_one
def ch (q : ℝ × ℝ) : ℝ := 1 - (q.1 + q.2)
lemma ch_pos {q : ℝ × ℝ} (h : Adq q) : 0 < ch q := by unfold ch; linarith [h.2.2]
lemma ch_le {q : ℝ × ℝ} (h : Adq q) : ch q ≤ 1 := by unfold ch; linarith [h.1, h.2.1]

/-! ### mass -/
def cden (h v : ℝ) : ℝ := exp (h * v) / cw v
lemma cden_pos (h v : ℝ) : 0 < cden h v := div_pos (exp_pos _) (cw_pos _)
lemma cden_cont (h : ℝ) : Continuous (cden h) := by
  unfold cden
  exact Continuous.div (by fun_prop) (by unfold cw; fun_prop) fun v => (cw_pos v).ne'
def cmaj (h0 : ℝ) : ℝ → ℝ := fun v => if v ≤ 0 then exp (h0 * v) else exp (-2 * v)
lemma cmaj_int {h0 : ℝ} (p : 0 < h0) : Integrable (cmaj h0) := by
  rw [← integrableOn_univ, ← Iic_union_Ioi (a := (0:ℝ))]
  refine IntegrableOn.union ?_ ?_
  · refine (integrableOn_exp_mul_Iic p 0).congr_fun (fun v (hv : v ≤ 0) => ?_) measurableSet_Iic
    simp [cmaj, hv]
  · refine (exp_neg_integrableOn_Ioi 0 two_pos).congr_fun (fun v (hv : 0 < v) => ?_) measurableSet_Ioi
    simp [cmaj, not_le.2 hv]
lemma cden_le {h0 h v : ℝ} (p : 0 ≤ h0) (l : h0 ≤ h) (u : h ≤ 1) : cden h v ≤ cmaj h0 v := by
  unfold cden cmaj
  split_ifs with c
  · refine (div_le_self (exp_pos _).le (cw_ge v)).trans (exp_le_exp.2 ?_)
    exact mul_le_mul_of_nonpos_right l c
  · rw [div_le_iff₀ (cw_pos _)]
    have e : exp (3 * v) ≤ cw v := by
      unfold cw
      rw [show (3:ℝ) * v = ((3:ℕ):ℝ) * v by norm_num, exp_nat_mul]
      exact pow_le_pow_left₀ (exp_pos _).le (by linarith) 3
    refine le_trans ?_ (mul_le_mul_of_nonneg_left e (exp_pos _).le)
    rw [← exp_add]
    exact exp_le_exp.2 (by nlinarith [not_le.1 c])
lemma cden_int {q : ℝ × ℝ} (h : Adq q) : Integrable (cden (ch q)) :=
  (cmaj_int (ch_pos h)).mono' (cden_cont _).aestronglyMeasurable (Eventually.of_forall fun v => by
    rw [Real.norm_of_nonneg (cden_pos _ _).le]; exact cden_le (ch_pos h).le le_rfl (ch_le h))
lemma cell_int {q : ℝ × ℝ} (h : Adq q) (H : ℝ →ᵇ ℝ) : Integrable (fun v => cden (ch q) v * H v) :=
  (cden_int h).mul_bdd H.continuous.aestronglyMeasurable (Eventually.of_forall H.norm_coe_le_norm)

def cell (q : ℝ × ℝ) (h : Adq q) : (ℝ →ᵇ ℝ) →L[ℝ] ℝ :=
  LinearMap.mkContinuous
    { toFun := fun H => ∫ v, cden (ch q) v * H v
      map_add' := fun F G => by
        rw [← integral_add (cell_int h F) (cell_int h G)]
        congr 1; funext v; simp only [BoundedContinuousFunction.coe_add, Pi.add_apply]; ring
      map_smul' := fun c F => by
        rw [RingHom.id_apply, smul_eq_mul, ← integral_const_mul]
        congr 1; funext v; simp only [BoundedContinuousFunction.coe_smul, smul_eq_mul]; ring }
    (∫ v, cden (ch q) v) fun H => by
      refine (norm_integral_le_of_norm_le ((cden_int h).mul_const ‖H‖) (Eventually.of_forall fun v => ?_)).trans_eq
        (integral_mul_const _ _)
      rw [norm_mul, Real.norm_of_nonneg (cden_pos _ _).le]
      exact mul_le_mul_of_nonneg_left (H.norm_coe_le_norm v) (cden_pos _ _).le
lemma cell_apply (q : ℝ × ℝ) (h : Adq q) (H : ℝ →ᵇ ℝ) : cell q h H = ∫ v, cden (ch q) v * H v := rfl

lemma cell_tendsto {qs : ℕ → ℝ × ℝ} {q : ℝ × ℝ} (h : Adq q) (hs : ∀ n, Adq (qs n)) (lim : Tendsto qs atTop (𝓝 q)) :
    Tendsto (fun n => cell (qs n) (hs n)) atTop (𝓝 (cell q h)) := by
  have cl : Tendsto (fun n => ch (qs n)) atTop (𝓝 (ch q)) := by
    have : Continuous ch := by unfold ch; fun_prop
    exact (this.tendsto q).comp lim
  set h0 := ch q / 2 with hh0
  have p : 0 < h0 := by have := ch_pos h; positivity
  have near : ∀ᶠ n in atTop, h0 ≤ ch (qs n) := cl.eventually (Ici_mem_nhds (by have := ch_pos h; linarith))
  have T : Tendsto (fun n => ∫ v, |cden (ch (qs n)) v - cden (ch q) v|) atTop (𝓝 0) := by
    have := tendsto_integral_filter_of_dominated_convergence (μ := (volume : Measure ℝ)) (l := atTop)
      (F := fun n v => |cden (ch (qs n)) v - cden (ch q) v|) (f := fun _ => 0) (fun v => 2 * cmaj h0 v)
      (Eventually.of_forall fun n => ((cden_cont _).sub (cden_cont _)).abs.aestronglyMeasurable)
      (near.mono fun n hn => Eventually.of_forall fun v => by
        rw [Real.norm_eq_abs, abs_abs]
        have a := cden_le (v := v) p.le hn (ch_le (hs n))
        have b := cden_le (v := v) p.le (show h0 ≤ ch q by have := ch_pos h; linarith) (ch_le h)
        have c := cden_pos (ch (qs n)) v
        have d := cden_pos (ch q) v
        rw [abs_le]; constructor <;> linarith)
      ((cmaj_int p).const_mul 2) (Eventually.of_forall fun v => by
        have : Continuous (fun x => cden x v) := by unfold cden; fun_prop
        have := (((this.tendsto _).comp cl).sub_const (cden (ch q) v)).abs
        rwa [sub_self, abs_zero] at this)
    simpa using this
  refine cn_clm_tendsto _ _ _ (fun _ => integral_nonneg fun _ => abs_nonneg _) T fun n H => ?_
  rw [cell_apply, cell_apply, ← integral_sub (cell_int (hs n) H) (cell_int h H),
    ← integral_mul_const]
  refine norm_integral_le_of_norm_le (((cden_int (hs n)).sub (cden_int h)).abs.mul_const _)
    (Eventually.of_forall fun v => ?_)
  rw [← sub_mul, norm_mul, Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_left (H.norm_coe_le_norm v) (abs_nonneg _)

/-! ### dictionary -/
lemma cI_LB (q : ℝ × ℝ) (F L : ℝ → ℝ) (v : ℝ) :
    cI q cW F L v = cw v * ∫ p in LS, Lwt q p * (F (v + log p.1) / cw (v + log p.1) * (L (v + log p.2) / cw (v + log p.2))) := by
  have e : cI q cW F L v = ∫ y, ckap q y * (cw v * (F (v + y.1) / cw (v + y.1) * (L (v + y.2) / cw (v + y.2)))) := by
    unfold cI cW
    congr 1; funext y
    have := (cw_pos (v + y.1)).ne'
    have := (cw_pos (v + y.2)).ne'
    field_simp
  rw [e, cn_kap_int q (fun y => cw v * (F (v + y.1) / cw (v + y.1) * (L (v + y.2) / cw (v + y.2)))), cn_int_cmeas,
    ← integral_const_mul]
  congr 1; funext p
  simp only [smul_eq_mul]; ring

def cphi (q : ℝ × ℝ) (G : ℝ → ℝ) (x : ℝ) : ℝ := G (log x) / cw (log x) * |x| ^ (-1 - q.1 - q.2)

lemma cn_cov1 (f : ℝ → ℝ) : ∫ v, exp v * f (exp v) = ∫ x in Ioi 0, f x := by
  have := integral_image_eq_integral_abs_deriv_smul (s := univ) (f := exp) (f' := exp) MeasurableSet.univ
    (fun x _ => (hasDerivAt_exp x).hasDerivWithinAt) exp_injective.injOn f
  rw [image_univ, range_exp, setIntegral_univ] at this
  rw [this]
  congr 1; funext v
  rw [abs_of_pos (exp_pos _), smul_eq_mul]

lemma cell_mass (q : ℝ × ℝ) (h : Adq q) (G : ℝ →ᵇ ℝ) : cell q h G = ∫ x in Ioi 0, x * cphi q G x := by
  rw [cell_apply, ← cn_cov1]
  congr 1; funext v
  unfold cden cphi ch
  rw [abs_of_pos (exp_pos v), log_exp, show exp ((1 - (q.1 + q.2)) * v) = exp v * (exp v * exp v ^ (-1 - q.1 - q.2)) by
    rw [← exp_mul, ← exp_add, ← exp_add]; congr 1; ring]
  ring

/-- a bound that holds a.e. in `x = e^v` holds everywhere -/
lemma cn_ae_all {f : ℝ → ℝ} (cf : Continuous f) {C : ℝ} (h : ∀ᵐ x ∂volume.restrict (Ioo 0 (exp (1:ℝ) ^ 0 * C ^ 0)), True)
    {X : ℝ} (ae : ∀ᵐ x ∂volume.restrict (Ioo 0 X), f (log x) ≤ C) : ∀ v, exp v < X → f v ≤ C := by
  intro v hv
  by_contra c
  set U := Ioo 0 X ∩ (fun x => f (log x)) ⁻¹' Ioi C with hU
  have co : ContinuousOn (fun x => f (log x)) (Ioo 0 X) :=
    cf.comp_continuousOn (continuousOn_log.mono fun x hx => hx.1.ne')
  have oU : IsOpen U := co.isOpen_inter_preimage isOpen_Ioo isOpen_Ioi
  have zU : volume U = 0 := by
    rw [ae_restrict_iff' measurableSet_Ioo, ae_iff] at ae
    refine measure_mono_null (fun x hx => ?_) ae
    exact fun k => absurd (k hx.1) (not_le.2 hx.2)
  have : exp v ∈ U := ⟨⟨exp_pos _, hv⟩, by simpa [log_exp] using not_le.1 c⟩
  rw [(oU.measure_eq_zero_iff volume).1 zU] at this
  exact this

lemma cn_all {f : ℝ → ℝ} (cf : Continuous f) {C X : ℝ} (ae : ∀ᵐ x ∂volume.restrict (Ioo 0 X), f (log x) ≤ C) :
    ∀ v, exp v < X → f v ≤ C :=
  cn_ae_all cf (C := C) (Eventually.of_forall fun _ => trivial) ae

lemma cn_allpos {f : ℝ → ℝ} (cf : Continuous f) {C : ℝ} (ae : ∀ᵐ x ∂volume.restrict (Ioi 0), f (log x) ≤ C) :
    ∀ v, f v ≤ C := fun v =>
  cn_all cf (X := exp v + 1) (ae_restrict_of_ae_restrict_of_subset (fun x hx => hx.1) ae) v (by linarith)

/-- solution of the chart equation -/
def Csol (q : ℝ × ℝ) (h : Adq q) (G : ℝ →ᵇ ℝ) : Prop := (∀ v, 0 ≤ G v) ∧ G = cB q h G G ∧ cell q h G = 1

lemma cn_eq_LB {q : ℝ × ℝ} {h : Adq q} {G : ℝ →ᵇ ℝ} (e : G = cB q h G G) (v : ℝ) :
    G v / cw v = LB q (fun u => G u / cw u) v := by
  have : G v = cI q cW G G v := by conv_lhs => rw [e]
                                   rfl
  rw [this, cI_LB, mul_div_cancel_left₀ _ (cw_pos v).ne']
  rfl

/-- the flux identity and the profile property -/
lemma cn_profile {q : ℝ × ℝ} {h : Adq q} {G : ℝ →ᵇ ℝ} (s : Csol q h G) :
    IsProfile (kernel q.1 q.2) (q.1 + q.2) (1 - (q.1 + q.2))⁻¹ (fun x => (1 - (q.1 + q.2))⁻¹ * cphi q G x) := by
  obtain ⟨nn, eq, mass⟩ := s
  set c := (1 - (q.1 + q.2))⁻¹ with hc
  have c0 : 0 < c := inv_pos.2 (ch_pos h)
  have pnn : ∀ x, 0 < x → 0 ≤ cphi q G x := fun x x0 =>
    mul_nonneg (div_nonneg (nn _) (cw_pos _).le) (rpow_nonneg (abs_nonneg x) _)
  have m : ∫ x in Ioi 0, x * cphi q G x = 1 := by rw [← cell_mass q h]; exact mass
  have im : IntegrableOn (fun x => x * cphi q G x) (Ioi 0) := by
    refine Integrable.of_integral_ne_zero ?_
    rw [m]; exact one_ne_zero
  have e1 : (fun x => x * (c * cphi q G x)) = fun x => c * (x * cphi q G x) := by funext x; ring
  refine ⟨(ae_restrict_mem measurableSet_Ioi).mono fun x hx => mul_nonneg c0.le (pnn x hx), ?_, ?_,
    (ae_restrict_mem measurableSet_Ioi).mono fun x (x0 : 0 < x) => ?_⟩
  · rw [e1]; exact im.const_mul c
  · rw [e1, integral_const_mul, m, mul_one]
  set g : ℝ → ℝ := fun v => G v / cw v with hg
  have cg : Continuous g := G.continuous.div (by unfold cw; fun_prop) fun v => (cw_pos v).ne'
  have bg : ∀ v, ‖g v‖ ≤ ‖G‖ := fun v => by
    simp only [hg]
    rw [norm_div, Real.norm_of_nonneg (cw_pos v).le]
    exact (div_le_self (norm_nonneg _) (cw_ge v)).trans (G.norm_coe_le_norm _)
  set F : ℝ × ℝ → ℝ := fun p => g (log p.1) * g (log p.2) with hF
  have mF : Measurable F := by
    have := cg.measurable
    exact (this.comp (measurable_log.comp measurable_fst)).mul (this.comp (measurable_log.comp measurable_snd))
  have W := ll_int (q := q) (δ := min q.2 (ch q)) (lt_min h.1 (ch_pos h)) (min_le_left _ _) h.2.1.le
    (by have := min_le_right q.2 (ch q); unfold ch at this ⊢; linarith)
  have I : IntegrableOn (fun p => Lwt q p * F p) (LD x) := by
    refine (ll_intD W x0).mul_bdd (c := ‖G‖ * ‖G‖) mF.aestronglyMeasurable (Eventually.of_forall fun p => ?_)
    simp only [hF]; rw [norm_mul]
    exact mul_le_mul (bg _) (bg _) (norm_nonneg _) (norm_nonneg _)
  have S := ll_scale q x0 F
  have L : ∫ p in LS, Lwt q p * F (x • p) = g (log x) := by
    have := cn_eq_LB eq (log x)
    rw [← hg] at this
    change g (log x) = LB q g (log x) at this
    rw [this]
    unfold LB
    refine setIntegral_congr_fun LS_meas fun p hp => ?_
    have p1 : 0 < p.1 := hp.1
    have p2 : 0 < p.2 := lt_trans (by have := hp.2.1; linarith) hp.2.2
    simp only [hF, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
    rw [log_mul x0.ne' p1.ne', log_mul x0.ne' p2.ne']
  have J : EqOn (fun p : ℝ × ℝ => p.1 * kernel q.1 q.2 p.1 p.2 * (c * cphi q G p.1) * (c * cphi q G p.2))
      (fun p => (c * c) * (Lwt q p * F p)) (crossing x) := by
    intro p hp
    have p1 : 0 < p.1 := hp.1
    have p2 : 0 < p.2 := lt_trans (by have := hp.2.1; linarith) hp.2.2
    have key : ∀ i j : ℝ, i + j = q.1 + q.2 →
        p.1 * (p.1 ^ i * p.2 ^ j) * (p.1 ^ (-1 - q.1 - q.2) * p.2 ^ (-1 - q.1 - q.2))
          = p.1 ^ (-j) * p.2 ^ (-1 - i) := by
      intro i j ij
      have a : p.1 ^ (-j) = p.1 * p.1 ^ i * p.1 ^ (-1 - q.1 - q.2) := by
        rw [show -j = 1 + i + (-1 - q.1 - q.2) by linarith, rpow_add p1, rpow_add p1, rpow_one]
      have b : p.2 ^ (-1 - i) = p.2 ^ j * p.2 ^ (-1 - q.1 - q.2) := by
        rw [← rpow_add p2]; congr 1; linarith
      rw [a, b]; ring
    have k1 := key q.1 q.2 rfl
    have k2 := key q.2 q.1 (add_comm _ _)
    simp only [kernel, cphi, Lwt, hF, hg, abs_of_pos p1, abs_of_pos p2]
    linear_combination (c * c * (G (log p.1) / cw (log p.1)) * (G (log p.2) / cw (log p.2))) * (k1 + k2)
  have cr : crossing x = LD x := rfl
  refine ⟨IntegrableOn.congr_fun (I.const_mul (c * c)) (fun p hp => (J hp).symm) (ll_LD_meas x), ?_⟩
  unfold flux
  rw [cr, setIntegral_congr_fun (ll_LD_meas x) (cr ▸ J), integral_const_mul]
  rw [L] at S
  have ce : (1 - (q.1 + q.2)) * c = 1 := mul_inv_cancel₀ (ch_pos h).ne'
  have X : ∫ p in LD x, Lwt q p * F p = x ^ 2 * cphi q G x := by
    have e : x ^ 2 * x ^ (-1 - q.1 - q.2) * x ^ (q.1 + q.2 - 1) = 1 := by
      rw [← rpow_natCast x 2, ← rpow_add x0, ← rpow_add x0]
      convert rpow_zero x using 2
      push_cast; ring
    have ph : cphi q G x = g (log x) * x ^ (-1 - q.1 - q.2) := by simp only [cphi, hg, abs_of_pos x0]
    rw [ph]
    rw [S]
    linear_combination (-(∫ p in LD x, Lwt q p * F p)) * e
  rw [X]
  linear_combination (-(x ^ 2 * cphi q G x * c)) * ce

lemma cphi_meas (q : ℝ × ℝ) (G : ℝ →ᵇ ℝ) : Measurable (cphi q G) := by
  have := G.continuous.measurable
  have : Measurable cw := by unfold cw; fun_prop
  unfold cphi; fun_prop

lemma cn_dens_smul {c : ℝ} (c0 : 0 ≤ c) (f : ℝ → ℝ) (m : Measurable f) :
    ENNReal.ofReal c • dens f = dens (fun x => c * f x) := by
  unfold dens
  rw [← withDensity_smul _ m.ennreal_ofReal]
  congr 1; funext x
  rw [Pi.smul_apply, smul_eq_mul, ENNReal.ofReal_mul c0]

lemma cn_Pr {q : ℝ × ℝ} {h : Adq q} {G : ℝ →ᵇ ℝ} (s : Csol q h G) : Pr q.1 q.2 (cphi q G) := by
  have c0 := ch_pos h
  have P := cn_profile s
  have B := bridge h.2.2 (inv_pos.2 c0) P
  have e : ENNReal.ofReal (1 - (q.1 + q.2)) • dens (fun x => (1 - (q.1 + q.2))⁻¹ * cphi q G x) = dens (cphi q G) := by
    rw [cn_dens_smul (show 0 ≤ 1 - (q.1 + q.2) from c0.le) _ ((cphi_meas q G).const_mul _)]
    congr 1; funext x
    exact mul_inv_cancel_left₀ c0.ne' _
  rw [e, show (1 - (q.1 + q.2)) * (ch q)⁻¹ = 1 from mul_inv_cancel₀ c0.ne'] at B
  exact ⟨cphi_meas q G, fun x => mul_nonneg (div_nonneg (s.1 _) (cw_pos _).le) (rpow_nonneg (abs_nonneg x) _), B.1, B.2⟩

lemma cn_rep {q : ℝ × ℝ} (h : Adq q) {φ : ℝ → ℝ} (p : Pr q.1 q.2 φ) :
    ∃ G : ℝ →ᵇ ℝ, Csol q h G ∧ φ =ᵐ[volume.restrict (Ioi 0)] cphi q G := by
  have hK : ∀ r ∈ ({q} : Set (ℝ × ℝ)), 0 < r.2 ∧ r.2 < r.1 ∧ r.1 + r.2 < 1 := fun r hr => by
    rw [mem_singleton_iff.1 hr]; exact h
  obtain ⟨C, δ, δ0, V, R⟩ := left_rep isCompact_singleton hK
  obtain ⟨f, lf, bf, _, ef, ae⟩ := R q rfl φ p
  obtain ⟨E, hE⟩ := env_bound isCompact_singleton hK
  set g : ℝ → ℝ := fun v => Lc q * f v with hg
  have cg : Continuous g := continuous_const.mul lf.continuous
  have cG : Continuous (fun v => cw v * g v) := (show Continuous cw by unfold cw; fun_prop).mul cg
  have Lc0 : 0 ≤ Lc q := by
    refine inv_nonneg.2 (setIntegral_nonneg LS_meas fun p hp => ?_)
    rw [one_mul]; exact mul_nonneg (Lwt_nn hp) zero_le_one
  have G0 : ∀ v, 0 ≤ cw v * g v := fun v => mul_nonneg (cw_pos _).le (mul_nonneg Lc0 (bf v).1)
  have bd : ∀ v, cw v * g v ≤ E := by
    refine cn_allpos cG ?_
    filter_upwards [hE q rfl φ p, ae, ae_restrict_mem measurableSet_Ioi] with x h1 h2 (x0 : 0 < x)
    have w : cw (log x) = (1 + x) ^ 3 := by unfold cw; rw [exp_log x0]
    have px : (0:ℝ) < x ^ (-1 - q.1 - q.2) := rpow_pos_of_pos x0 _
    have e3 : (1 + x) ^ (-3:ℝ) = ((1 + x) ^ 3)⁻¹ := by
      rw [rpow_neg (by linarith)]; congr 1; exact_mod_cast rpow_natCast (1 + x) 3
    simp only [h2, cphi, abs_of_pos x0] at h1
    rw [e3, show E * x ^ (-1 - q.1 - q.2) * ((1 + x) ^ 3)⁻¹ = (E / (1 + x) ^ 3) * x ^ (-1 - q.1 - q.2) by ring] at h1
    have := le_of_mul_le_mul_right h1 px
    rw [le_div_iff₀ (by positivity)] at this
    rw [w]; simp only [hg]; linarith
  set G : ℝ →ᵇ ℝ := BoundedContinuousFunction.ofNormedAddCommGroup (fun v => cw v * g v) cG E
    (fun v => by rw [Real.norm_of_nonneg (G0 v)]; exact bd v) with hG
  have Gg : ∀ v, G v / cw v = g v := fun v => mul_div_cancel_left₀ _ (cw_pos v).ne'
  have phi : φ =ᵐ[volume.restrict (Ioi 0)] cphi q G := by
    filter_upwards [ae, ae_restrict_mem measurableSet_Ioi] with x hx (x0 : 0 < x)
    rw [hx]; unfold cphi; rw [Gg, abs_of_pos x0]
  have geq : ∀ v, g v = LB q g v := fun v => by
    have e : LB q g v = Lc q ^ 2 * LB q f v := by
      unfold LB
      rw [← integral_const_mul]
      congr 1; funext r; simp only [hg]; ring
    simp only [hg] at e ⊢
    rw [e]; conv_lhs => rw [ef v]
    ring
  refine ⟨G, ⟨G0, ?_, ?_⟩, phi⟩
  · ext v
    change cw v * g v = cI q cW G G v
    rw [cI_LB]
    congr 1
    simp only [Gg]
    exact geq v
  · have m := p.mass
    unfold Mom at m
    rw [cell_mass]
    have d : ∫ x, x ^ (1:ℝ) ∂dens φ = ∫ x in Ioi 0, x * φ x := by
      unfold dens
      rw [integral_withDensity_eq_integral_toReal_smul p.meas.ennreal_ofReal
        (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
      congr 1; funext x
      rw [ENNReal.toReal_ofReal (p.nn x), rpow_one, smul_eq_mul, mul_comm]
    rw [← m, d]
    refine integral_congr_ae (phi.mono fun x hx => ?_)
    simp only [hx]

/-! ### positivity -/
lemma cn_pos {q : ℝ × ℝ} {h : Adq q} {G : ℝ →ᵇ ℝ} (s : Csol q h G) (v : ℝ) : 0 < G v := by
  have P := cn_Pr s
  have ae := env_positive h.1 h.2.1 h.2.2 P
  have gpos : ∀ᵐ u : ℝ, 0 < G u := by
    have : ∀ᵐ u : ℝ, 0 < cphi q G (exp u) := by
      have := env_ae_scale (t := 1) one_pos ((ae_restrict_iff' measurableSet_Ioi).1 ae)
      simp only [one_mul] at this
      have qm : Measure.QuasiMeasurePreserving (exp : ℝ → ℝ) volume volume := by
        refine ⟨measurable_exp, Measure.AbsolutelyContinuous.mk fun S mS hS => ?_⟩
        rw [Measure.map_apply measurable_exp mS]
        have e : exp ⁻¹' S = log '' (S ∩ Ioi 0) := by
          ext u; constructor
          · intro hu; exact ⟨exp u, ⟨hu, exp_pos _⟩, log_exp u⟩
          · rintro ⟨x, ⟨xS, x0⟩, rfl⟩; rw [mem_preimage, exp_log x0]; exact xS
        rw [e]
        exact addHaar_image_eq_zero_of_differentiableOn_of_addHaar_eq_zero volume
          (fun x hx => (differentiableAt_log (ne_of_gt hx.2)).differentiableWithinAt)
          (measure_mono_null inter_subset_left hS)
      exact (qm.ae this).mono fun u hu => hu (exp_pos _)
    refine this.mono fun u hu => ?_
    unfold cphi at hu
    rw [abs_of_pos (exp_pos u), log_exp] at hu
    have := pos_of_mul_pos_left hu (rpow_nonneg (exp_pos _).le _)
    exact (div_pos_iff_of_pos_right (cw_pos _)).1 this
  have e : G v = cI q cW G G v := by
    conv_lhs => rw [s.2.1]
    rfl
  rw [e]
  unfold cI
  have i := cI_int h cwt_W G G v
  have nn : ∀ y, 0 ≤ ckap q y * cW v y * (G (v + y.1) * G (v + y.2)) := fun y =>
    mul_nonneg (mul_nonneg (ckap_nn _ _) (cW_pos _ _).le) (mul_nonneg (s.1 _) (s.1 _))
  refine lt_of_le_of_ne (integral_nonneg nn) fun z => ?_
  have z0 := (integral_eq_zero_iff_of_nonneg nn i).1 z.symm
  have m1 : Measure.QuasiMeasurePreserving (fun y : ℝ × ℝ => v + y.1) volume volume := by
    rw [Measure.volume_eq_prod]
    exact (measurePreserving_add_left volume v).quasiMeasurePreserving.comp Measure.quasiMeasurePreserving_fst
  have m2 : Measure.QuasiMeasurePreserving (fun y : ℝ × ℝ => v + y.2) volume volume := by
    rw [Measure.volume_eq_prod]
    exact (measurePreserving_add_left volume v).quasiMeasurePreserving.comp Measure.quasiMeasurePreserving_snd
  have k0 : ckap q =ᵐ[volume] 0 := by
    filter_upwards [z0, m1.ae gpos, m2.ae gpos] with y a b c
    have := mul_pos b c
    have W := cW_pos v y
    rcases mul_eq_zero.1 a with d | d
    · exact (mul_eq_zero.1 d).resolve_right W.ne'
    · exact absurd d this.ne'
  have : ∫ y, ckap q y = 0 := by rw [integral_congr_ae k0]; simp
  rw [cn_kap_total] at this
  exact (cn_c0 h.1 h.2.1 h.2.2).2.ne' this

/-! ### the exponential filter and the starting operator -/
def cY (h : ℝ) (H : ℝ → ℝ) (v : ℝ) : ℝ := ∫ r in Ioi (0:ℝ), exp (-(h * r)) * H (v - r)

lemma cY_int {h : ℝ} (h0 : 0 < h) (H : ℝ →ᵇ ℝ) (v : ℝ) : IntegrableOn (fun r => exp (-(h * r)) * H (v - r)) (Ioi 0) := by
  have := exp_neg_integrableOn_Ioi 0 h0
  refine Integrable.mul_bdd (c := ‖H‖) ?_ ((H.continuous.comp (by fun_prop)).aestronglyMeasurable)
    (Eventually.of_forall fun r => H.norm_coe_le_norm _)
  unfold IntegrableOn at this
  simpa only [neg_mul] using this

lemma cY_bound {h : ℝ} (h0 : 0 < h) (H : ℝ →ᵇ ℝ) (v : ℝ) : |cY h H v| ≤ ‖H‖ / h := by
  have i : IntegrableOn (fun r => exp (-h * r)) (Ioi 0) := exp_neg_integrableOn_Ioi 0 h0
  have e : ∫ r in Ioi (0:ℝ), exp (-h * r) = 1 / h := by
    rw [integral_exp_mul_Ioi (by linarith), mul_zero, exp_zero, neg_div_neg_eq]
  rw [← Real.norm_eq_abs]
  refine (norm_integral_le_of_norm_le (i.mul_const ‖H‖) (Eventually.of_forall fun r => ?_)).trans_eq ?_
  · rw [norm_mul, Real.norm_of_nonneg (exp_pos _).le, neg_mul]
    exact mul_le_mul_of_nonneg_left (H.norm_coe_le_norm _) (exp_pos _).le
  · rw [integral_mul_const, e]; ring

lemma cY_deriv {h : ℝ} (h0 : 0 < h) (H : ℝ →ᵇ ℝ) (v : ℝ) : HasDerivAt (cY h H) (H v - h * cY h H v) v := by
  set f : ℝ → ℝ := fun u => exp (h * u) * H u with hf
  have cf : Continuous f := (show Continuous fun u => exp (h * u) by fun_prop).mul H.continuous
  have fi : ∀ a : ℝ, IntegrableOn f (Iic a) := fun a =>
    (integrableOn_exp_mul_Iic h0 a).mul_bdd (c := ‖H‖) H.continuous.aestronglyMeasurable
      (Eventually.of_forall fun r => H.norm_coe_le_norm _)
  have rep : ∀ x, cY h H x = exp (-(h * x)) * ((∫ u in Iic 0, f u) + ∫ u in (0:ℝ)..x, f u) := by
    intro x
    have a : (∫ u in Iic 0, f u) + ∫ u in (0:ℝ)..x, f u = ∫ u in Iic x, f u := by
      rw [← intervalIntegral.integral_Iic_sub_Iic (fi 0) (fi x)]; ring
    have b : ∫ u in Iic x, f u = ∫ r in Ioi (0:ℝ), f (x - r) := by
      have := (Measure.measurePreserving_sub_left volume x).setIntegral_preimage_emb
        (Homeomorph.subLeft x).measurableEmbedding f (Iic x)
      have e : (fun r => x - r) ⁻¹' Iic x = Ici 0 := by ext r; simp
      rw [e, integral_Ici_eq_integral_Ioi] at this
      exact this.symm
    rw [a, b, ← integral_const_mul]
    unfold cY
    congr 1; funext r
    simp only [hf]
    rw [← mul_assoc, ← exp_add]
    congr 2; ring
  have d1 : HasDerivAt (fun x => ∫ u in (0:ℝ)..x, f u) (f v) v :=
    intervalIntegral.integral_hasDerivAt_right (cf.intervalIntegrable _ _)
      (cf.stronglyMeasurableAtFilter _ _) cf.continuousAt
  have d2 : HasDerivAt (fun x => exp (-(h * x))) (exp (-(h * v)) * -h) v := by
    have := ((hasDerivAt_id v).const_mul h).neg.exp
    simpa using this
  have D := d2.mul (d1.const_add (∫ u in Iic 0, f u))
  rw [show cY h H = fun x => exp (-(h * x)) * ((∫ u in Iic 0, f u) + ∫ u in (0:ℝ)..x, f u) from funext rep]
  refine D.congr_deriv ?_
  have e : exp (-(h * v)) * f v = H v := by
    simp only [hf]; rw [← mul_assoc, ← exp_add, neg_add_cancel, exp_zero, one_mul]
  linear_combination e

lemma cY_lip {h : ℝ} (h0 : 0 < h) (H : ℝ →ᵇ ℝ) (v t : ℝ) : |cY h H (v + t) - cY h H v| ≤ 2 * ‖H‖ * |t| := by
  have := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (s := univ) (C := 2 * ‖H‖)
    (fun x _ => (cY_deriv h0 H x).hasDerivWithinAt) (fun x _ => ?_) convex_univ (mem_univ v) (mem_univ (v + t))
  · simpa [Real.norm_eq_abs] using this
  have a := H.norm_coe_le_norm x
  have b := cY_bound h0 H x
  rw [le_div_iff₀ h0] at b
  refine (norm_sub_le _ _).trans ?_
  rw [norm_mul, Real.norm_of_nonneg h0.le, Real.norm_eq_abs (cY h H x)]
  linarith

def cchi (v : ℝ) : ℝ := max 0 (min 1 (-v))
lemma cchi_cont : Continuous cchi := by unfold cchi; fun_prop
lemma cchi_nn (v : ℝ) : 0 ≤ cchi v := le_max_left _ _
lemma cchi_le (v : ℝ) : cchi v ≤ 1 := max_le zero_le_one (min_le_left _ _)
lemma cchi_left {v : ℝ} (h : v ≤ -1) : cchi v = 1 := by
  unfold cchi; rw [min_eq_left (by linarith), max_eq_right zero_le_one]
lemma cchi_right {v : ℝ} (h : 0 ≤ v) : cchi v = 0 := by
  unfold cchi; exact max_eq_left ((min_le_right _ _).trans (by linarith))
lemma cchi_lip (v t : ℝ) : |cchi (v + t) - cchi v| ≤ |t| := by
  unfold cchi
  rw [max_comm 0 (min 1 (-(v + t))), max_comm 0 (min 1 (-v))]
  refine (abs_max_sub_max_le_abs _ _ _).trans ?_
  refine (abs_min_sub_min_le_max _ _ _ _).trans ?_
  rw [sub_self, abs_zero, show -(v + t) - -v = -t by ring, abs_neg, max_eq_right (abs_nonneg _)]

/-- `H ↦ χ D H`, with `D H = 2h ∫ e^{-hr} H(v-r)` -/
def cD (h : ℝ) (h0 : 0 < h) : (ℝ →ᵇ ℝ) →L[ℝ] (ℝ →ᵇ ℝ) :=
  LinearMap.mkContinuous
    { toFun := fun H => BoundedContinuousFunction.ofNormedAddCommGroup (fun v => cchi v * (2 * h * cY h H v))
        (cchi_cont.mul (continuous_const.mul (continuous_iff_continuousAt.2 fun v => (cY_deriv h0 H v).continuousAt)))
        (2 * ‖H‖) (fun v => by
          rw [norm_mul, Real.norm_of_nonneg (cchi_nn v)]
          refine (mul_le_of_le_one_left (norm_nonneg _) (cchi_le v)).trans ?_
          rw [Real.norm_eq_abs, abs_mul, abs_of_pos (by positivity : 0 < 2 * h)]
          refine (mul_le_mul_of_nonneg_left (cY_bound h0 H v) (by positivity)).trans_eq ?_
          field_simp)
      map_add' := fun F G => by
        ext v
        change cchi v * (2 * h * cY h ⇑(F + G) v) = cchi v * (2 * h * cY h F v) + cchi v * (2 * h * cY h G v)
        have : cY h ⇑(F + G) v = cY h F v + cY h G v := by
          unfold cY
          rw [← integral_add (cY_int h0 F v) (cY_int h0 G v)]
          congr 1; funext r; simp only [BoundedContinuousFunction.coe_add, Pi.add_apply]; ring
        rw [this]; ring
      map_smul' := fun c F => by
        ext v
        change cchi v * (2 * h * cY h ⇑(c • F) v) = c * (cchi v * (2 * h * cY h F v))
        have : cY h ⇑(c • F) v = c * cY h F v := by
          unfold cY
          rw [← integral_const_mul]
          congr 1; funext r; simp only [BoundedContinuousFunction.coe_smul, smul_eq_mul]; ring
        rw [this]; ring }
    2 fun H => (BoundedContinuousFunction.norm_le (by positivity)).2 fun v => by
      change ‖cchi v * (2 * h * cY h H v)‖ ≤ 2 * ‖H‖
      rw [norm_mul, Real.norm_of_nonneg (cchi_nn v)]
      refine (mul_le_of_le_one_left (norm_nonneg _) (cchi_le v)).trans ?_
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos (by positivity : 0 < 2 * h)]
      refine (mul_le_mul_of_nonneg_left (cY_bound h0 H v) (by positivity)).trans_eq ?_
      field_simp
lemma cD_apply (h : ℝ) (h0 : 0 < h) (H : ℝ →ᵇ ℝ) (v : ℝ) : cD h h0 H v = cchi v * (2 * h * cY h H v) := rfl

/-- every bounded `L` gives a bounded solution of `Y' = L + h (2χ-1) Y` -/
lemma cn_ode {h : ℝ} (h0 : 0 < h) (L : ℝ →ᵇ ℝ) (y0 : ℝ) : ∃ Y : ℝ → ℝ, Y 0 = y0 ∧ (∃ M, ∀ v, |Y v| ≤ M) ∧
    ∀ v, HasDerivAt Y (L v + h * (2 * cchi v - 1) * Y v) v := by
  set a : ℝ → ℝ := fun v => h * (2 * cchi v - 1) with ha
  have ca : Continuous a := continuous_const.mul ((continuous_const.mul cchi_cont).sub continuous_const)
  set A : ℝ → ℝ := fun v => ∫ u in (0:ℝ)..v, a u with hA
  have dA : ∀ v, HasDerivAt A (a v) v := fun v =>
    intervalIntegral.integral_hasDerivAt_right (ca.intervalIntegrable _ _) (ca.stronglyMeasurableAtFilter _ _) ca.continuousAt
  have cA : Continuous A := continuous_iff_continuousAt.2 fun v => (dA v).continuousAt
  set g : ℝ → ℝ := fun v => L v * exp (-(A v)) with hg
  have cg : Continuous g := L.continuous.mul (continuous_exp.comp cA.neg)
  set J : ℝ → ℝ := fun v => ∫ u in (0:ℝ)..v, g u with hJ
  have dJ : ∀ v, HasDerivAt J (g v) v := fun v =>
    intervalIntegral.integral_hasDerivAt_right (cg.intervalIntegrable _ _) (cg.stronglyMeasurableAtFilter _ _) cg.continuousAt
  set Y : ℝ → ℝ := fun v => exp (A v) * (y0 + J v) with hY
  have dY : ∀ v, HasDerivAt Y (L v + a v * Y v) v := fun v => by
    refine ((dA v).exp.mul ((dJ v).const_add y0)).congr_deriv ?_
    have e : exp (A v) * g v = L v := by
      simp only [hg]; rw [mul_left_comm, ← exp_add, add_neg_cancel, exp_zero, mul_one]
    simp only [hY]; linear_combination e
  have cY' : Continuous Y := continuous_iff_continuousAt.2 fun v => (dY v).continuousAt
  refine ⟨Y, by simp [hY, hA, hJ], ?_, dY⟩
  obtain ⟨M0, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn (s := Icc (-1:ℝ) 0) cY'.continuousOn
  set B := ‖L‖ / h with hB
  have Lb : ∀ v, -‖L‖ ≤ L v ∧ L v ≤ ‖L‖ := fun v => abs_le.1 (L.norm_coe_le_norm v)
  have hBL : h * B = ‖L‖ := by rw [hB]; field_simp
  -- comparison on the two tails
  have tail : ∀ (s : ℝ) (σ : ℝ), (σ = 1 ∨ σ = -1) → ∀ v, 0 ≤ (v - s) * σ →
      (∀ u, 0 ≤ (u - s) * σ → a u = -(h * σ)) → |Y v| ≤ |Y s| + B := by
    intro s σ hσ v hv au
    have σ2 : σ * σ = 1 := by rcases hσ with e | e <;> simp [e]
    have key : ∀ ε : ℝ, (ε = 1 ∨ ε = -1) → ε * Y v ≤ |Y s| + B := by
      intro ε hε
      set f : ℝ → ℝ := fun t => exp (h * t) * (ε * Y (s + σ * t) - B) with hf
      have df : ∀ t, HasDerivAt f (exp (h * t) * h * (ε * Y (s + σ * t) - B)
          + exp (h * t) * (ε * ((L (s + σ * t) + a (s + σ * t) * Y (s + σ * t)) * σ))) t := by
        intro t
        have d1 : HasDerivAt (fun t => exp (h * t)) (exp (h * t) * h) t := by
          have := ((hasDerivAt_id t).const_mul h).exp
          simpa using this
        have d2 : HasDerivAt (fun t => s + σ * t) σ t := by
          simpa using ((hasDerivAt_id t).const_mul σ).const_add s
        exact d1.mul ((((dY _).comp t d2).const_mul ε).sub_const B)
      have an : AntitoneOn f (Ici 0) := by
        refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ici 0)
          (continuous_iff_continuousAt.2 fun t => (df t).continuousAt).continuousOn
          (fun t _ => (df t).hasDerivWithinAt) fun t ht => ?_
        rw [interior_Ici] at ht
        have t0 : (0:ℝ) < t := ht
        have av := au (s + σ * t) (by
          rw [show (s + σ * t - s) * σ = t * (σ * σ) by ring, σ2, mul_one]; exact t0.le)
        rw [av]
        have b : ε * σ * L (s + σ * t) ≤ ‖L‖ := by
          have a1 : |ε| = 1 := by rcases hε with e | e <;> simp [e]
          have a2 : |σ| = 1 := by rcases hσ with e | e <;> simp [e]
          refine (le_abs_self _).trans ?_
          rw [abs_mul, abs_mul, a1, a2, one_mul, one_mul]
          exact L.norm_coe_le_norm _
        have e : exp (h * t) * h * (ε * Y (s + σ * t) - B)
            + exp (h * t) * (ε * ((L (s + σ * t) + -(h * σ) * Y (s + σ * t)) * σ))
            = exp (h * t) * (ε * σ * L (s + σ * t) - ‖L‖) := by
          rw [← hBL]
          linear_combination (-(exp (h * t) * ε * h * Y (s + σ * t))) * σ2
        rw [e]
        exact mul_nonpos_of_nonneg_of_nonpos (exp_pos _).le (by linarith)
      have m := an (self_mem_Ici) (show (v - s) * σ ∈ Ici (0:ℝ) from hv) hv
      have back : s + σ * ((v - s) * σ) = v := by linear_combination (v - s) * σ2
      simp only [hf, back, mul_zero, add_zero, exp_zero, one_mul] at m
      have B0 : 0 ≤ B := by positivity
      have e1 : 1 ≤ exp (h * ((v - s) * σ)) := one_le_exp (mul_nonneg h0.le hv)
      have ys : ε * Y s ≤ |Y s| := by
        rcases hε with e | e <;> rw [e]
        · rw [one_mul]; exact le_abs_self _
        · rw [neg_one_mul]; exact neg_le_abs _
      by_contra c
      have p : 0 < ε * Y v - B := by have := abs_nonneg (Y s); linarith
      have := le_mul_of_one_le_left p.le e1
      linarith
    rw [abs_le]
    have k1 := key 1 (.inl rfl)
    have k2 := key (-1) (.inr rfl)
    constructor <;> linarith
  refine ⟨|M0| + B + |Y 0| + |Y (-1)|, fun v => ?_⟩
  have B0 : 0 ≤ B := by positivity
  have n0 := abs_nonneg (Y 0)
  have n1 := abs_nonneg (Y (-1))
  have nM := abs_nonneg M0
  rcases le_total 0 v with c | c
  · have := tail 0 1 (.inl rfl) v (by linarith) (fun u hu => by
      simp only [ha]; rw [cchi_right (by linarith)]; ring)
    linarith
  rcases le_total v (-1) with d | d
  · have := tail (-1) (-1) (.inr rfl) v (by linarith) (fun u hu => by
      simp only [ha]; rw [cchi_left (by linarith)]; ring)
    linarith
  · have := hM v ⟨d, c⟩
    rw [Real.norm_eq_abs] at this
    linarith [le_abs_self M0]

/-- the starting operator is an isomorphism -/
lemma cn_T0 {q : ℝ × ℝ} (h : Adq q) :
    Function.Bijective ((ContinuousLinearMap.id ℝ (ℝ →ᵇ ℝ) - cD (ch q) (ch_pos h)).prod (cell q h)) := by
  set h' := ch q with hh
  have h0 : 0 < h' := ch_pos h
  set T := (ContinuousLinearMap.id ℝ (ℝ →ᵇ ℝ) - cD h' h0).prod (cell q h) with hT
  -- a bounded solution from a bounded `Y`
  have build : ∀ (L : ℝ →ᵇ ℝ) (y0 : ℝ), ∃ H : ℝ →ᵇ ℝ, H - cD h' h0 H = L ∧
      ∃ Y : ℝ → ℝ, Y 0 = y0 ∧ (∀ v, H v = L v + cchi v * (2 * h' * Y v)) ∧
      (∀ v, HasDerivAt Y (L v + h' * (2 * cchi v - 1) * Y v) v) := by
    intro L y0
    obtain ⟨Y, Y0, ⟨M, hM⟩, dY⟩ := cn_ode h0 L y0
    have cYY : Continuous Y := continuous_iff_continuousAt.2 fun v => (dY v).continuousAt
    have M0 : 0 ≤ M := (abs_nonneg _).trans (hM 0)
    set H : ℝ →ᵇ ℝ := BoundedContinuousFunction.ofNormedAddCommGroup (fun v => L v + cchi v * (2 * h' * Y v))
      (L.continuous.add (cchi_cont.mul (continuous_const.mul cYY))) (‖L‖ + 2 * h' * M) (fun v => by
        refine (norm_add_le _ _).trans (add_le_add (L.norm_coe_le_norm v) ?_)
        rw [norm_mul, Real.norm_of_nonneg (cchi_nn v)]
        refine (mul_le_of_le_one_left (norm_nonneg _) (cchi_le v)).trans ?_
        rw [Real.norm_eq_abs, abs_mul, abs_of_pos (by positivity : 0 < 2 * h')]
        exact mul_le_mul_of_nonneg_left (hM v) (by positivity)) with hH
    have Hv : ∀ v, H v = L v + cchi v * (2 * h' * Y v) := fun _ => rfl
    have dZ : ∀ v, HasDerivAt (fun v => exp (h' * v) * (Y v - cY h' H v)) 0 v := fun v => by
      have d1 : HasDerivAt (fun t => exp (h' * t)) (exp (h' * v) * h') v := by
        have := ((hasDerivAt_id v).const_mul h').exp
        simpa using this
      refine (d1.mul ((dY v).sub (cY_deriv h0 H v))).congr_deriv ?_
      rw [Pi.sub_apply, Hv]; ring
    have const : ∀ v, exp (h' * v) * (Y v - cY h' H v) = Y 0 - cY h' H 0 := fun v => by
      have := is_const_of_deriv_eq_zero (fun x => (dZ x).differentiableAt) (fun x => (dZ x).deriv) v 0
      simpa using this
    have zero : Y 0 - cY h' H 0 = 0 := by
      have t : Tendsto (fun v => exp (h' * v) * (Y v - cY h' H v)) atBot (𝓝 0) := by
        have e : Tendsto (fun v : ℝ => exp (h' * v)) atBot (𝓝 0) :=
          tendsto_exp_atBot.comp (tendsto_id.const_mul_atBot h0)
        refine squeeze_zero_norm (a := fun v => exp (h' * v) * (M + ‖H‖ / h')) (fun v => ?_) ?_
        · rw [norm_mul, Real.norm_of_nonneg (exp_pos _).le]
          refine mul_le_mul_of_nonneg_left ((norm_sub_le _ _).trans ?_) (exp_pos _).le
          exact add_le_add (hM v) (cY_bound h0 H v)
        · have := e.mul_const (M + ‖H‖ / h')
          rwa [zero_mul] at this
      simp only [const] at t
      exact tendsto_nhds_unique tendsto_const_nhds t
    have YY : ∀ v, Y v = cY h' H v := fun v => by
      have := const v
      rw [zero] at this
      exact sub_eq_zero.1 ((mul_eq_zero.1 this).resolve_left (exp_pos _).ne')
    refine ⟨H, ?_, Y, Y0, Hv, dY⟩
    ext v
    rw [BoundedContinuousFunction.sub_apply, cD_apply, ← YY, Hv]; ring
  obtain ⟨E, hE, P, P0, Ev, dP⟩ := build 0 1
  have Pdiff : ∀ v, HasDerivAt P (h' * (2 * cchi v - 1) * P v) v := fun v => by
    have := dP v
    simpa using this
  set A : ℝ → ℝ := fun v => ∫ u in (0:ℝ)..v, h' * (2 * cchi u - 1) with hA
  have ca : Continuous (fun u => h' * (2 * cchi u - 1)) :=
    continuous_const.mul ((continuous_const.mul cchi_cont).sub continuous_const)
  have dA : ∀ v, HasDerivAt A (h' * (2 * cchi v - 1)) v := fun v =>
    intervalIntegral.integral_hasDerivAt_right (ca.intervalIntegrable _ _) (ca.stronglyMeasurableAtFilter _ _) ca.continuousAt
  -- every solution of the homogeneous ODE is a multiple of `exp A`
  have hom : ∀ Y : ℝ → ℝ, (∀ v, HasDerivAt Y (h' * (2 * cchi v - 1) * Y v) v) → ∀ v, Y v = Y 0 * exp (A v) := by
    intro Y dY v
    have d : ∀ x, HasDerivAt (fun x => Y x * exp (-(A x))) 0 x := fun x => by
      refine ((dY x).mul (dA x).neg.exp).congr_deriv ?_
      simp only [Pi.neg_apply]; ring
    have := is_const_of_deriv_eq_zero (fun x => (d x).differentiableAt) (fun x => (d x).deriv) v 0
    simp only [hA, intervalIntegral.integral_same, neg_zero, exp_zero, mul_one] at this
    rw [← this, mul_assoc, ← exp_add]
    simp [hA]
  have PA : ∀ v, P v = exp (A v) := fun v => by rw [hom P Pdiff v, P0, one_mul]
  have Ev' : ∀ v, E v = cchi v * (2 * h' * exp (A v)) := fun v => by
    rw [Ev, PA, BoundedContinuousFunction.coe_zero, Pi.zero_apply, zero_add]
  have lE : 0 < cell q h E := by
    have nn : ∀ v, 0 ≤ cden (ch q) v * E v := fun v => by
      rw [Ev']
      exact mul_nonneg (cden_pos _ _).le (mul_nonneg (cchi_nn v) (by positivity))
    rw [cell_apply, integral_pos_iff_support_of_nonneg nn (cell_int h E)]
    refine lt_of_lt_of_le (b := volume (Iic (-1:ℝ))) (by simp) (measure_mono fun v (hv : v ≤ -1) => ?_)
    rw [Function.mem_support, Ev', cchi_left hv, one_mul]
    exact (mul_pos (cden_pos _ _) (by positivity)).ne'
  have Tv : ∀ H, T H = (H - cD h' h0 H, cell q h H) := fun H => rfl
  constructor
  · refine (injective_iff_map_eq_zero T).2 fun H z => ?_
    rw [Tv, Prod.mk_eq_zero] at z
    obtain ⟨z1, z2⟩ := z
    have Hv : ∀ v, H v = cchi v * (2 * h' * cY h' H v) := fun v => by
      rw [← cD_apply h' h0]; exact DFunLike.congr_fun (sub_eq_zero.1 z1) v
    have dY : ∀ v, HasDerivAt (cY h' H) (h' * (2 * cchi v - 1) * cY h' H v) v := fun v => by
      refine (cY_deriv h0 H v).congr_deriv ?_
      rw [Hv]; ring
    have e : H = cY h' H 0 • E := by
      ext v
      change H v = cY h' H 0 * E v
      rw [Hv, hom _ dY v, Ev']; ring
    rw [e, map_smul, smul_eq_mul] at z2
    rw [e, (mul_eq_zero.1 z2).resolve_right lE.ne', zero_smul]
  · rintro ⟨L, m⟩
    obtain ⟨H, hH, _⟩ := build L 0
    refine ⟨H + ((m - cell q h H) / cell q h E) • E, ?_⟩
    rw [Tv, map_add, map_smul, map_add, map_smul, smul_eq_mul, div_mul_cancel₀ _ lE.ne']
    refine Prod.ext ?_ (by simp)
    change (H + _ • E) - (cD h' h0 H + _ • cD h' h0 E) = L
    rw [← sub_eq_zero.1 hE, add_sub_add_comm, sub_self, add_zero]
    exact hH

end
end Smol1
