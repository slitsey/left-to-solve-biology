import Pos.LeftLimit2
import Pos.LeftLimit3
/-! Uniform left limit (CONTINUATION-SHORT 2-3), assembled by compactness. -/
open MeasureTheory Set Filter Topology Real Bio.smoluchowski_self_similar_uniqueness
namespace Smol1
noncomputable section

theorem left_limit {K : Set (ℝ × ℝ)} (hK : IsCompact K) (h : ∀ q ∈ K, 0 < q.2 ∧ q.2 < q.1 ∧ q.1 + q.2 < 1) :
    ∃ c : ℝ × ℝ → ℝ, ∀ ε > 0, ∃ x₀ > 0, ∀ q ∈ K, 0 < c q ∧ ∀ φ, Pr q.1 q.2 φ →
      ∀ᵐ x ∂volume.restrict (Ioo 0 x₀), |x ^ (1 + q.1 + q.2) * φ x - c q| < ε := by
  refine ⟨Lc, fun ε ε0 => ?_⟩
  obtain ⟨C, δ, δ0, V, R⟩ := left_rep hK h
  -- the bound on representatives, uniform in the log size
  have key : ∃ T : ℝ, ∀ q ∈ K, ∀ f : ℝ → ℝ, LipschitzWith C f → (∀ v, 0 ≤ f v ∧ f v ≤ C) →
      (∀ v ≤ V, δ ≤ f v) → (∀ v, f v = Lc q * LB q f v) → ∀ v ≤ T, |Lc q * f v - Lc q| < ε := by
    by_contra hc
    push Not at hc
    have H : ∀ n : ℕ, ∃ q ∈ K, ∃ f : ℝ → ℝ, LipschitzWith C f ∧ (∀ v, 0 ≤ f v ∧ f v ≤ C) ∧
        (∀ v ≤ V, δ ≤ f v) ∧ (∀ v, f v = Lc q * LB q f v) ∧ ∃ v ≤ -(n:ℝ), ε ≤ |Lc q * f v - Lc q| := by
      intro n
      obtain ⟨q, hq, f, a, b, c, d, v, hv, e⟩ := hc (-(n:ℝ))
      exact ⟨q, hq, f, a, b, c, d, v, hv, e⟩
    choose q hq f lf bf low eq v hv far using H
    -- translates
    set g : ℕ → ℝ → ℝ := fun n x => f n (x + v n) with hg
    have lg : ∀ n, LipschitzWith C (g n) := fun n => LipschitzWith.of_dist_le_mul fun x y => by
      simpa [hg, dist_add_right] using (lf n).dist_le_mul (x + v n) (y + v n)
    have eg : ∀ n x, g n x = Lc (q n) * LB (q n) (g n) x := by
      intro n x
      simp only [hg]
      rw [eq n (x + v n)]
      unfold LB
      simp only [add_right_comm]
    -- subsequence converging at rationals together with the exponents
    have cpt : IsCompact (K ×ˢ (univ.pi fun _ : ℚ => Icc (0:ℝ) C)) :=
      hK.prod (isCompact_univ_pi fun _ => isCompact_Icc)
    obtain ⟨⟨Q, G⟩, hQG, σ, σm, tσ⟩ := cpt.tendsto_subseq
      (x := fun n => (q n, fun r : ℚ => g n r)) (fun n => ⟨hq n, fun r _ => bf n _⟩)
    have tq : Tendsto (fun n => q (σ n)) atTop (𝓝 Q) := (continuous_fst.tendsto _).comp tσ
    have tr : ∀ r : ℚ, Tendsto (fun n => g (σ n) r) atTop (𝓝 (G r)) := fun r =>
      (((continuous_apply r).comp continuous_snd).tendsto _).comp tσ
    have cau : ∀ x : ℝ, CauchySeq (fun n => g (σ n) x) := by
      intro x
      refine Metric.cauchySeq_iff.2 fun e e0 => ?_
      have C1 : (0:ℝ) < C + 1 := by positivity
      obtain ⟨r, r1, r2⟩ := exists_rat_btwn (show x < x + e / (4 * (C + 1)) by
        have : 0 < e / (4 * (C + 1)) := by positivity
        linarith)
      obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.1 (tr r).cauchySeq (e / 2) (by positivity)
      have near : ∀ n, dist (g n x) (g n r) ≤ e / 4 := fun n => by
        refine ((lg n).dist_le_mul _ _).trans ?_
        have d : dist x (r:ℝ) ≤ e / (4 * (C + 1)) := by
          rw [Real.dist_eq, abs_sub_comm, abs_of_nonneg (by linarith)]; linarith
        refine (mul_le_mul (show (C:ℝ) ≤ C + 1 by linarith) d dist_nonneg C1.le).trans_eq ?_
        field_simp
      refine ⟨N, fun m hm n hn => ?_⟩
      have t := dist_triangle4_right (g (σ m) x) (g (σ n) x) (g (σ m) r) (g (σ n) r)
      linarith [hN m hm n hn, near (σ m), near (σ n)]
    choose F tF using fun x => cauchySeq_tendsto_of_complete (cau x)
    have lF : LipschitzWith C F := LipschitzWith.of_dist_le_mul fun x y =>
      le_of_tendsto ((tF x).dist (tF y)) (Eventually.of_forall fun n => (lg _).dist_le_mul x y)
    have vlim : Tendsto (fun n => v (σ n)) atTop atBot := by
      refine tendsto_atBot_mono (fun n => hv (σ n)) ?_
      exact tendsto_neg_atTop_atBot.comp (tendsto_natCast_atTop_atTop.comp σm.tendsto_atTop)
    have bF : ∀ x, δ ≤ F x ∧ F x ≤ C := by
      intro x
      refine ⟨ge_of_tendsto (tF x) ?_, le_of_tendsto (tF x) (Eventually.of_forall fun n => (bf _ _).2)⟩
      filter_upwards [vlim.eventually_le_atBot (V - x)] with n hn
      exact low _ _ (by linarith)
    -- uniform exponent bounds
    have Kne : K.Nonempty := ⟨q 0, hq 0⟩
    obtain ⟨ql, qlK, hl⟩ := hK.exists_isMinOn Kne continuous_snd.continuousOn
    obtain ⟨qu, quK, hu⟩ := hK.exists_isMaxOn Kne continuous_fst.continuousOn
    have l0 := (h ql qlK).1
    have u1 : qu.1 < 1 := by linarith [(h qu quK).1, (h qu quK).2.2]
    have box : ∀ p ∈ K, ql.2 ≤ p.1 ∧ p.1 ≤ qu.1 ∧ ql.2 ≤ p.2 ∧ p.2 ≤ qu.1 := fun p hp => by
      have a : ql.2 ≤ p.2 := hl hp
      have b : p.1 ≤ qu.1 := hu hp
      have c := (h p hp).2.1
      exact ⟨by linarith, b, a, by linarith⟩
    have lu : ql.2 ≤ qu.1 := (box _ qlK).2.2.1.trans (box _ qlK).2.2.2
    have QK : Q ∈ K := hQG.1
    have tB : ∀ x, Tendsto (fun n => LB (q (σ n)) (g (σ n)) x) atTop (𝓝 (LB Q F x)) := fun x =>
      LB_tendsto (C := C) l0 lu u1 (fun n => box _ (hq _)) tq (fun n => (lg _).continuous)
        (fun n y => by
          rw [abs_of_nonneg (show 0 ≤ g (σ n) y from (bf _ _).1)]; exact (bf _ _).2) tF x
    have t1 : Tendsto (fun n => Lc (q (σ n))) atTop (𝓝 (Lc Q)) := by
      refine Tendsto.inv₀ ?_ (LB_one_pos (h Q QK)).ne'
      exact LB_tendsto (C := 1) l0 lu u1 (fun n => box _ (hq _)) tq (f := fun _ _ => (1:ℝ))
        (fun _ => continuous_const) (fun _ _ => by simp) (fun _ => tendsto_const_nhds) 0
    have eF : ∀ x, F x = Lc Q * LB Q F x := fun x =>
      tendsto_nhds_unique (tF x) ((t1.mul (tB x)).congr fun n => (eg _ x).symm)
    have F1 := left_rigid (h Q QK) δ0 lF bF eF
    have lim : Tendsto (fun n => |Lc (q (σ n)) * g (σ n) 0 - Lc (q (σ n))|) atTop (𝓝 |Lc Q * F 0 - Lc Q|) :=
      ((t1.mul (tF 0)).sub t1).abs
    have := ge_of_tendsto lim (Eventually.of_forall fun n => by simpa [hg] using far (σ n))
    rw [F1 0, mul_one, sub_self, abs_zero] at this
    linarith
  obtain ⟨T, hT⟩ := key
  refine ⟨exp T, exp_pos T, fun q hq => ⟨Lc_pos (h q hq), fun φ p => ?_⟩⟩
  obtain ⟨f, lf, bf, low, eq, rep⟩ := R q hq φ p
  have rep' := ae_restrict_of_ae_restrict_of_subset (show Ioo (0:ℝ) (exp T) ⊆ Ioi 0 from fun _ hx => hx.1) rep
  filter_upwards [rep', ae_restrict_mem measurableSet_Ioo] with x e hx
  have x0 : 0 < x := hx.1
  have lx : log x ≤ T := by
    have := log_le_log x0 hx.2.le
    rwa [log_exp] at this
  have : x ^ (1 + q.1 + q.2) * φ x = Lc q * f (log x) := by
    have z : x ^ (1 + q.1 + q.2) * x ^ (-1 - q.1 - q.2) = 1 := by
      rw [← rpow_add x0, show 1 + q.1 + q.2 + (-1 - q.1 - q.2) = 0 by ring, rpow_zero]
    rw [e]
    linear_combination (Lc q * f (log x)) * z
  rw [this]
  exact hT q hq f lf bf low eq _ lx

end
end Smol1
