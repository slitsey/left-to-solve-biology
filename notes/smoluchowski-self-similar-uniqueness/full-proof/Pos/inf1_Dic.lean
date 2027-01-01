import Pos.inf1_Abs
import Pos.inf1_Op
import Pos.EnvBound
/-! Profiles are the nonnegative solutions `G = B(G,G)`, `ℓ G = 1`. -/
open MeasureTheory Set Filter Topology Real Bio.smoluchowski_self_similar_uniqueness
open scoped BoundedContinuousFunction ENNReal
namespace Smol1
noncomputable section

/-- an identity for almost every size holds everywhere -/
lemma log_ae {F G : ℝ → ℝ} (cF : Continuous F) (cG : Continuous G)
    (h : ∀ᵐ x ∂volume.restrict (Ioi 0), F (log x) = G (log x)) (v : ℝ) : F v = G v := by
  have cl : ContinuousOn log (Ioi 0) := continuousOn_log.mono fun x hx => ne_of_gt hx
  have := Measure.eqOn_open_of_ae_eq h isOpen_Ioi (cF.comp_continuousOn cl) (cG.comp_continuousOn cl) (exp_pos v)
  simpa only [Function.comp, log_exp] using this

lemma cphi_meas (q : ℝ × ℝ) (G : ℝ →ᵇ ℝ) : Measurable (cphi q G) := by
  have := G.continuous.measurable
  have := cw_cont.measurable
  unfold cphi; fun_prop

lemma cphi_inj {q : ℝ × ℝ} {F G : ℝ →ᵇ ℝ} (h : cphi q F =ᵐ[volume.restrict (Ioi 0)] cphi q G) : F = G := by
  refine BoundedContinuousFunction.ext (log_ae F.continuous G.continuous ?_)
  filter_upwards [h, ae_restrict_mem measurableSet_Ioi] with x hx (x0 : 0 < x)
  exact (div_left_inj' (cw_pos _).ne').1 (mul_right_cancel₀ (rpow_pos_of_pos (abs_pos.2 x0.ne') _).ne' hx)

/-- the flux of a pair -/
lemma cn_pair {q : ℝ × ℝ} (h : Adq q) (F L : ℝ →ᵇ ℝ) {x : ℝ} (x0 : 0 < x) :
    IntegrableOn (fun p : ℝ × ℝ => p.1 * kernel q.1 q.2 p.1 p.2 * (cphi q F p.1 * cphi q L p.2)) (crossing x) ∧
    ∫ p in crossing x, p.1 * kernel q.1 q.2 p.1 p.2 * (cphi q F p.1 * cphi q L p.2) = x ^ 2 * cphi q (cJ (Lwt q) F L) x := by
  set P : ℝ × ℝ → ℝ := fun p => F (log p.1) / cw (log p.1) * (L (log p.2) / cw (log p.2)) with hP
  have mP : Measurable P := by
    have := F.continuous.measurable
    have := L.continuous.measurable
    have := cw_cont.measurable
    fun_prop
  have bf : ∀ (E : ℝ →ᵇ ℝ) v, ‖E v / cw v‖ ≤ ‖E‖ := fun E v => by
    rw [norm_div, Real.norm_of_nonneg (cw_pos v).le]
    exact (div_le_self (norm_nonneg _) (cw_ge v)).trans (E.norm_coe_le_norm _)
  have I : IntegrableOn (fun p => Lwt q p * P p) (LD x) :=
    (ll_intD (Lwt_int h) x0).mul_bdd (c := ‖F‖ * ‖L‖) mP.aestronglyMeasurable (ae_of_all _ fun p => by
      rw [norm_mul]; exact mul_le_mul (bf F _) (bf L _) (norm_nonneg _) (norm_nonneg _))
  have J : EqOn (fun p : ℝ × ℝ => p.1 * kernel q.1 q.2 p.1 p.2 * (cphi q F p.1 * cphi q L p.2))
      (fun p => Lwt q p * P p) (LD x) := by
    intro p hp
    have p1 : 0 < p.1 := hp.1
    have p2 : 0 < p.2 := by linarith [hp.2.1, hp.2.2]
    have key : ∀ i j : ℝ, i + j = q.1 + q.2 → p.1 * (p.1 ^ i * p.2 ^ j) * (p.1 ^ (-1 - q.1 - q.2) * p.2 ^ (-1 - q.1 - q.2))
        = p.1 ^ (-j) * p.2 ^ (-1 - i) := fun i j ij => by
      rw [show -j = 1 + i + (-1 - q.1 - q.2) by linarith, rpow_add p1, rpow_add p1, rpow_one,
        show -1 - i = j + (-1 - q.1 - q.2) by linarith, rpow_add p2]; ring
    simp only [kernel, cphi, Lwt, hP, abs_of_pos p1, abs_of_pos p2]
    linear_combination (F (log p.1) / cw (log p.1) * (L (log p.2) / cw (log p.2))) *
      (key q.1 q.2 rfl + key q.2 q.1 (add_comm _ _))
  have S := ll_scale q x0 P
  have LL : ∫ p in LS, Lwt q p * P (x • p) = cJ (Lwt q) F L (log x) / cw (log x) := by
    rw [cJ, ← integral_div]
    refine setIntegral_congr_fun LS_meas fun p hp => ?_
    obtain ⟨p1, p2⟩ := LS_pos hp
    simp only [hP, cW, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
    rw [log_mul x0.ne' p1.ne', log_mul x0.ne' p2.ne']
    have := (cw_pos (log x)).ne'
    field_simp
  rw [LL] at S
  have e : x ^ 2 * x ^ (-1 - q.1 - q.2) * x ^ (q.1 + q.2 - 1) = 1 := by
    rw [← rpow_natCast x 2, ← rpow_add x0, ← rpow_add x0]
    convert rpow_zero x using 2
    push_cast; ring
  refine ⟨I.congr_fun (fun p hp => (J hp).symm) (ll_LD_meas x), (setIntegral_congr_fun (ll_LD_meas x) J).trans ?_⟩
  rw [cphi, S, abs_of_pos x0]
  linear_combination (-(∫ p in LD x, Lwt q p * P p)) * e

/-- solution of the chart equation -/
def Csol (q : ℝ × ℝ) (h : Adq q) (G : ℝ →ᵇ ℝ) : Prop := (∀ v, 0 ≤ G v) ∧ qmap (cBl q h) (cell q h) G = (0, 1)

lemma Csol.eq {q : ℝ × ℝ} {h : Adq q} {G : ℝ →ᵇ ℝ} (s : Csol q h G) (v : ℝ) : G v = cJ (Lwt q) G G v :=
  DFunLike.congr_fun (sub_eq_zero.1 (Prod.ext_iff.1 s.2).1) v

lemma Csol.nn {q : ℝ × ℝ} {h : Adq q} {G : ℝ →ᵇ ℝ} (s : Csol q h G) (x : ℝ) : 0 ≤ cphi q G x :=
  mul_nonneg (div_nonneg (s.1 _) (cw_pos _).le) (rpow_nonneg (abs_nonneg x) _)

lemma Csol.profile {q : ℝ × ℝ} {h : Adq q} {G : ℝ →ᵇ ℝ} (s : Csol q h G) :
    IsProfile (kernel q.1 q.2) (q.1 + q.2) (1 - (q.1 + q.2))⁻¹ (fun x => (1 - (q.1 + q.2))⁻¹ * cphi q G x) := by
  have c0 : 0 < 1 - (q.1 + q.2) := sub_pos.2 h.2.2
  set c := (1 - (q.1 + q.2))⁻¹ with hc
  have ce : (1 - (q.1 + q.2)) * c = 1 := mul_inv_cancel₀ c0.ne'
  have m : ∫ x in Ioi 0, x * cphi q G x = 1 := (cell_apply q h G).symm.trans (Prod.ext_iff.1 s.2).2
  have e1 : (fun x => x * (c * cphi q G x)) = fun x => c * (x * cphi q G x) := by funext x; ring
  refine ⟨ae_of_all _ fun x => mul_nonneg (inv_nonneg.2 c0.le) (s.nn x), ?_, ?_,
    (ae_restrict_mem measurableSet_Ioi).mono fun x (x0 : 0 < x) => ?_⟩
  · rw [e1]; exact (Integrable.of_integral_ne_zero (by rw [m]; exact one_ne_zero)).const_mul c
  · rw [e1, integral_const_mul, m, mul_one]
  obtain ⟨i, e⟩ := cn_pair h G G x0
  have J : (fun p : ℝ × ℝ => p.1 * kernel q.1 q.2 p.1 p.2 * (c * cphi q G p.1) * (c * cphi q G p.2)) =
      fun p => (c * c) * (p.1 * kernel q.1 q.2 p.1 p.2 * (cphi q G p.1 * cphi q G p.2)) := by funext p; ring
  have g : cphi q (cJ (Lwt q) G G) x = cphi q G x := by simp only [cphi, ← s.eq]
  refine ⟨by rw [J]; exact i.const_mul _, ?_⟩
  unfold flux
  rw [J, integral_const_mul, e, g]
  linear_combination (-(x ^ 2 * cphi q G x * c)) * ce

lemma Csol.pr {q : ℝ × ℝ} {h : Adq q} {G : ℝ →ᵇ ℝ} (s : Csol q h G) : Pr q.1 q.2 (cphi q G) := by
  have c0 : 0 < 1 - (q.1 + q.2) := sub_pos.2 h.2.2
  have B := bridge h.2.2 (inv_pos.2 c0) s.profile
  have e : ENNReal.ofReal (1 - (q.1 + q.2)) • dens (fun x => (1 - (q.1 + q.2))⁻¹ * cphi q G x) = dens (cphi q G) := by
    unfold dens
    rw [← withDensity_smul _ ((cphi_meas q G).const_mul _).ennreal_ofReal]
    congr 1; funext x
    rw [Pi.smul_apply, smul_eq_mul, ← ENNReal.ofReal_mul c0.le, mul_inv_cancel_left₀ c0.ne']
  rw [e, mul_inv_cancel₀ c0.ne'] at B
  exact ⟨cphi_meas q G, s.nn, B.1, B.2⟩

/-- `G = cw * Lc * f` with a Lipschitz solution `f` -/
structure Rep (C : NNReal) (δ V M : ℝ) (q : ℝ × ℝ) (G : ℝ →ᵇ ℝ) (f : ℝ → ℝ) : Prop where
  le : ‖G‖ ≤ M
  lip : LipschitzWith C f
  bd : ∀ v, 0 ≤ f v ∧ f v ≤ C
  low : ∀ v ≤ V, δ ≤ f v
  eq : ∀ v, f v = Lc q * LB q f v
  rep : ∀ v, G v = cw v * (Lc q * f v)

/-- every profile comes from a solution, with uniform constants -/
lemma cn_dic {K : Set (ℝ × ℝ)} (hK : IsCompact K) (hA : ∀ q ∈ K, Adq q) :
    ∃ (C : NNReal) (δ V M : ℝ), 0 < δ ∧ ∀ q ∈ K, ∀ h : Adq q, ∀ φ, Pr q.1 q.2 φ →
      ∃ (G : ℝ →ᵇ ℝ) (f : ℝ → ℝ), Csol q h G ∧ φ =ᵐ[volume.restrict (Ioi 0)] cphi q G ∧ Rep C δ V M q G f := by
  obtain ⟨C, δ, δ0, V, R⟩ := left_rep hK hA
  obtain ⟨E, hE⟩ := env_bound hK hA
  refine ⟨C, δ, V, max E 0, δ0, fun q hq h φ p => ?_⟩
  obtain ⟨f, lf, bf, low, ef, ae⟩ := R q hq φ p
  have Lc0 := (Lc_pos h).le
  have cG : Continuous fun v => cw v * (Lc q * f v) := cw_cont.mul (continuous_const.mul lf.continuous)
  have G0 : ∀ v, 0 ≤ cw v * (Lc q * f v) := fun v => mul_nonneg (cw_pos _).le (mul_nonneg Lc0 (bf v).1)
  have bd : ∀ v, cw v * (Lc q * f v) ≤ max E 0 := fun v => by
    refine max_eq_right_iff.1 (log_ae (cG.max continuous_const) continuous_const ?_ v)
    filter_upwards [hE q hq φ p, ae, ae_restrict_mem measurableSet_Ioi] with x h1 h2 (x0 : 0 < x)
    have px : (0:ℝ) < x ^ (-1 - q.1 - q.2) := rpow_pos_of_pos x0 _
    have p3 : (0:ℝ) < (1 + x) ^ 3 := by positivity
    rw [h2, rp3 x0, ← div_eq_mul_inv, le_div_iff₀ p3] at h1
    refine max_eq_right (le_trans ?_ (le_max_left _ _))
    rw [cw_log x0]
    exact le_of_mul_le_mul_right (by linarith) px
  set G : ℝ →ᵇ ℝ := .ofNormedAddCommGroup (fun v => cw v * (Lc q * f v)) cG (max E 0)
    (fun v => by rw [Real.norm_of_nonneg (G0 v)]; exact bd v) with hG
  have Gv : ∀ v, G v = cw v * (Lc q * f v) := fun _ => rfl
  have phi : φ =ᵐ[volume.restrict (Ioi 0)] cphi q G := by
    filter_upwards [ae, ae_restrict_mem measurableSet_Ioi] with x hx (x0 : 0 < x)
    rw [hx, cphi, Gv, mul_div_cancel_left₀ _ (cw_pos _).ne', abs_of_pos x0]
  refine ⟨G, f, ⟨G0, Prod.ext (sub_eq_zero.2 ?_) ?_⟩, phi, ⟨?_, lf, bf, low, ef, Gv⟩⟩
  · ext v
    show cw v * (Lc q * f v) = cJ (Lwt q) G G v
    have e : cJ (Lwt q) G G v = cw v * (Lc q * (Lc q * LB q f v)) := by
      rw [cJ, LB, ← integral_const_mul, ← integral_const_mul, ← integral_const_mul]
      congr 1; funext p
      have := (cw_pos (v + log p.1)).ne'
      have := (cw_pos (v + log p.2)).ne'
      rw [Gv, Gv, cW]; field_simp
    rw [e, ← ef]
  · refine (cell_apply q h G).trans (Eq.trans ?_ p.mass)
    unfold Mom dens
    rw [integral_withDensity_eq_integral_toReal_smul p.meas.ennreal_ofReal (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
    refine integral_congr_ae (phi.mono fun x hx => ?_)
    simp only
    rw [ENNReal.toReal_ofReal (p.nn x), rpow_one, smul_eq_mul, mul_comm, hx]
  · exact (BoundedContinuousFunction.norm_le (le_max_right _ _)).2 fun v => by rw [Gv, Real.norm_of_nonneg (G0 v)]; exact bd v

lemma cn_reps {K : Set (ℝ × ℝ)} (hK : IsCompact K) (hA : ∀ q ∈ K, Adq q) :
    ∃ (C : NNReal) (δ V M : ℝ), 0 < δ ∧ ∀ q ∈ K, ∀ (h : Adq q) (G : ℝ →ᵇ ℝ), Csol q h G → ∃ f, Rep C δ V M q G f := by
  obtain ⟨C, δ, V, M, δ0, H⟩ := cn_dic hK hA
  refine ⟨C, δ, V, M, δ0, fun q hq h G s => ?_⟩
  obtain ⟨G', f, _, e, r⟩ := H q hq h _ s.pr
  exact ⟨f, cphi_inj e ▸ r⟩

lemma LS_open : IsOpen LS := by
  unfold LS
  exact (isOpen_lt continuous_const continuous_fst).inter ((isOpen_lt continuous_fst continuous_const).inter
    (isOpen_lt (continuous_const.sub continuous_fst) continuous_snd))

/-- a zero at `v` would give zeros at `v + n log (3/4)` -/
lemma Csol.pos {q : ℝ × ℝ} {h : Adq q} {G : ℝ →ᵇ ℝ} (s : Csol q h G) (v : ℝ) : 0 < G v := by
  obtain ⟨C, δ, V, M, δ0, H⟩ := cn_reps (isCompact_singleton (x := q)) fun r hr => mem_singleton_iff.1 hr ▸ h
  obtain ⟨f, r⟩ := H q rfl h G s
  refine (s.1 v).lt_of_ne' fun z => ?_
  have step : ∀ u, G u = 0 → G (u + log (3 / 4)) = 0 := fun u z => by
    rw [s.eq u] at z
    have nn : ∀ᵐ p ∂volume.restrict LS, 0 ≤ Lwt q p * (cW u p * (G (u + log p.1) * G (u + log p.2))) :=
      ae_restrict_of_forall_mem LS_meas fun p hp =>
        mul_nonneg (Lwt_nn hp) (mul_nonneg (cW_pos u p).le (mul_nonneg (s.1 _) (s.1 _)))
    have a := (integral_eq_zero_iff_of_nonneg_ae nn (cJ_int (Lwt_int h) G G u)).1 z
    have b : (fun p : ℝ × ℝ => G (u + log p.1) * G (u + log p.2)) =ᵐ[volume.restrict LS] fun _ => 0 := by
      filter_upwards [a, ae_restrict_mem LS_meas] with p hp hL
      obtain ⟨p1, p2⟩ := LS_pos hL
      have w : 0 < Lwt q p := by unfold Lwt; positivity
      exact ((mul_eq_zero.1 hp).resolve_left w.ne' |> mul_eq_zero.1).resolve_left (cW_pos u p).ne'
    have c : ContinuousOn (fun p : ℝ × ℝ => G (u + log p.1) * G (u + log p.2)) LS := fun p hL => by
      obtain ⟨p1, p2⟩ := LS_pos hL
      exact ((G.continuous.continuousAt.comp (continuousAt_const.add ((continuousAt_log p1.ne').comp continuousAt_fst))).mul
        (G.continuous.continuousAt.comp (continuousAt_const.add ((continuousAt_log p2.ne').comp continuousAt_snd)))).continuousWithinAt
    have := Measure.eqOn_open_of_ae_eq b LS_open c continuousOn_const
      (show ((3 / 4, 3 / 4) : ℝ × ℝ) ∈ LS from ⟨by norm_num, by norm_num, by norm_num⟩)
    exact mul_self_eq_zero.1 this
  have all : ∀ n : ℕ, G (v + n * log (3 / 4)) = 0 := fun n => by
    induction n with
    | zero => simpa using z
    | succ n ih => have := step _ ih; rwa [show v + ((n + 1 : ℕ) : ℝ) * log (3 / 4) = v + n * log (3 / 4) + log (3 / 4) by push_cast; ring]
  have l0 : log (3 / 4) < 0 := log_neg (by norm_num) (by norm_num)
  obtain ⟨n, hn⟩ := exists_nat_ge ((V - v) / log (3 / 4))
  have hV : v + n * log (3 / 4) ≤ V := by rw [div_le_iff_of_neg l0] at hn; linarith
  have := all n
  rw [r.rep] at this
  exact (mul_pos (cw_pos _) (mul_pos (Lc_pos h) (δ0.trans_le (r.low _ hV)))).ne' this

/-- injectivity of the derivative, from `InjAt` -/
lemma cn_inj {q : ℝ × ℝ} {h : Adq q} (inj : InjAt q.1 q.2) {G : ℝ →ᵇ ℝ} (s : Csol q h G) :
    Function.Injective (cT (cBl q h) (cell q h) G) := by
  refine (injective_iff_map_eq_zero _).2 fun H z => ?_
  have z1 := (Prod.ext_iff.1 z).1
  have eqH : ∀ v, H v = cJ (Lwt q) G H v + cJ (Lwt q) H G v := fun v => by
    have := DFunLike.congr_fun z1 v
    change H v - (cJ (Lwt q) G H v + cJ (Lwt q) H G v) = 0 at this
    linarith
  have E : Env q.1 q.2 (cphi q H) := ⟨cphi_meas q H, ‖H‖, fun x x0 => by
    rw [cphi, abs_mul, abs_div, abs_of_pos (cw_pos _), abs_of_pos x0, abs_of_pos (rpow_pos_of_pos x0 _), cw_log x0, rp3 x0, mul_right_comm, ← div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right (H.norm_coe_le_norm _) (by positivity)) (rpow_nonneg x0.le _)⟩
  have Ln : Lin q.1 q.2 (cphi q G) (cphi q H) := by
    refine (ae_restrict_mem measurableSet_Ioi).mono fun x (x0 : 0 < x) => ?_
    obtain ⟨i1, e1⟩ := cn_pair h H G x0
    obtain ⟨i2, e2⟩ := cn_pair h G H x0
    have e := integral_add i1 i2
    rw [e1, e2] at e
    refine Eq.trans ?_ (e.symm.trans (integral_congr_ae (ae_of_all _ fun p => by ring)))
    simp only [cphi]
    rw [eqH (log x)]; ring
  have ae := inj (cphi q G) (cphi q H) s.pr E Ln ((cell_apply q h H).symm.trans (Prod.ext_iff.1 z).2)
  exact cphi_inj (ae.trans (ae_of_all _ fun x => by simp [cphi]))

end
end Smol1
