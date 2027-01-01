import Pos.LeftLimit1
/-! Compactness: bounded equi-Lipschitz sequences, and limits of solutions of `f = k(q) B_q(f,f)`. -/
open MeasureTheory Set Filter Topology Real Bio.smoluchowski_self_similar_uniqueness
namespace Smol1
noncomputable section

/-- a subsequence of a bounded equi-Lipschitz sequence converges everywhere -/
lemma arz {C : NNReal} {A B : ℝ} (g : ℕ → ℝ → ℝ) (lg : ∀ n, LipschitzWith C (g n)) (bg : ∀ n x, A ≤ g n x ∧ g n x ≤ B) :
    ∃ (σ : ℕ → ℕ) (F : ℝ → ℝ), StrictMono σ ∧ LipschitzWith C F ∧ ∀ x, Tendsto (fun n => g (σ n) x) atTop (𝓝 (F x)) := by
  obtain ⟨G, _, σ, σm, tσ⟩ := (isCompact_univ_pi (X := fun _ : ℚ => ℝ) fun _ => isCompact_Icc (a := A) (b := B)).tendsto_subseq
    (x := fun n (r : ℚ) => g n r) fun n r _ => bg n r
  have cau : ∀ x : ℝ, CauchySeq (fun n => g (σ n) x) := fun x => by
    refine Metric.cauchySeq_iff.2 fun e e0 => ?_
    have C1 : (0:ℝ) < C + 1 := by positivity
    have p : 0 < e / (4 * ((C:ℝ) + 1)) := by positivity
    obtain ⟨r, r1, r2⟩ := exists_rat_btwn (show x < x + e / (4 * (C + 1)) by linarith only [p])
    obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.1 (((continuous_apply r).tendsto _).comp tσ).cauchySeq (e / 2) (by positivity)
    have near : ∀ n, dist (g n x) (g n r) ≤ e / 4 := fun n => by
      refine ((lg n).dist_le_mul _ _).trans ?_
      have d : dist x (r:ℝ) ≤ e / (4 * (C + 1)) := by
        rw [Real.dist_eq, abs_sub_comm, abs_of_nonneg (by linarith only [r1])]; linarith only [r2]
      refine (mul_le_mul (show (C:ℝ) ≤ C + 1 by linarith only) d dist_nonneg C1.le).trans_eq ?_
      field_simp
    refine ⟨N, fun m hm n hn => ?_⟩
    have H : dist (g (σ m) r) (g (σ n) r) < e / 2 := hN m hm n hn
    linarith only [dist_triangle4_right (g (σ m) x) (g (σ n) x) (g (σ m) r) (g (σ n) r), H, near (σ m), near (σ n)]
  choose F tF using fun x => cauchySeq_tendsto_of_complete (cau x)
  exact ⟨σ, F, σm, .of_dist_le_mul fun x y => le_of_tendsto' ((tF x).dist (tF y)) fun n => (lg _).dist_le_mul x y, tF⟩

lemma LB_shift (q : ℝ × ℝ) (f : ℝ → ℝ) (w v : ℝ) : LB q (fun x => f (w + x)) v = LB q f (w + v) := by
  simp only [LB, add_assoc]



lemma exp_box {K : Set (ℝ × ℝ)} (hK : IsCompact K) (ne : K.Nonempty) (h : ∀ q ∈ K, 0 < q.2 ∧ q.2 ≤ q.1 ∧ q.1 + q.2 < 1) :
    ∃ l u : ℝ, 0 < l ∧ l ≤ u ∧ u < 1 ∧ ∀ q ∈ K, l ≤ q.1 ∧ q.1 ≤ u ∧ l ≤ q.2 ∧ q.2 ≤ u := by
  obtain ⟨m, mK, hm⟩ := hK.exists_isMinOn ne continuous_snd.continuousOn
  obtain ⟨M, MK, hM⟩ := hK.exists_isMaxOn ne continuous_fst.continuousOn
  have box : ∀ p ∈ K, m.2 ≤ p.1 ∧ p.1 ≤ M.1 ∧ m.2 ≤ p.2 ∧ p.2 ≤ M.1 := fun p hp => by
    have a : m.2 ≤ p.2 := hm hp
    have b : p.1 ≤ M.1 := hM hp
    have c := (h p hp).2.1
    exact ⟨a.trans c, b, a, c.trans b⟩
  exact ⟨m.2, M.1, (h m mK).1, (box m mK).1.trans (box m mK).2.1, by linarith only [(h M MK).1, (h M MK).2.2], box⟩

lemma Lc_lim {K : Set (ℝ × ℝ)} (hK : IsCompact K) (h : ∀ q ∈ K, 0 < q.2 ∧ q.2 ≤ q.1 ∧ q.1 + q.2 < 1) (p : ℕ → ℝ × ℝ) (Q : ℝ × ℝ)
    (hp : ∀ n, p n ∈ K) (hQ : Q ∈ K) (t : Tendsto p atTop (𝓝 Q)) : Tendsto (fun n => Lc (p n)) atTop (𝓝 (Lc Q)) := by
  obtain ⟨l, u, l0, lu, u1, b⟩ := exp_box hK ⟨Q, hQ⟩ fun q hq => ⟨(h q hq).1, (h q hq).2.1, (h q hq).2.2⟩
  exact (LB_tendsto (C := 1) l0 lu u1 (fun n => b _ (hp n)) t (f := fun _ _ => (1:ℝ)) (fun _ => continuous_const)
    (fun _ _ => by simp) (fun _ => tendsto_const_nhds) 0).inv₀ (LB_one_pos (h Q hQ)).ne'

/-- solutions with exponents in a compact set have subsequential limits, which are solutions -/
lemma sol_limit {K : Set (ℝ × ℝ)} (hK : IsCompact K) (h : ∀ q ∈ K, 0 < q.2 ∧ q.2 ≤ q.1 ∧ q.1 + q.2 < 1) {k : ℝ × ℝ → ℝ}
    (ck : ∀ (p : ℕ → ℝ × ℝ) (Q : ℝ × ℝ), (∀ n, p n ∈ K) → Q ∈ K → Tendsto p atTop (𝓝 Q) →
      Tendsto (fun n => k (p n)) atTop (𝓝 (k Q)))
    {C : NNReal} {B : ℝ} {q : ℕ → ℝ × ℝ} (hq : ∀ n, q n ∈ K) {g : ℕ → ℝ → ℝ} (lg : ∀ n, LipschitzWith C (g n))
    (bg : ∀ n x, 0 ≤ g n x ∧ g n x ≤ B) (eg : ∀ n x, g n x = k (q n) * LB (q n) (g n) x) :
    ∃ Q ∈ K, ∃ (σ : ℕ → ℕ) (F : ℝ → ℝ), StrictMono σ ∧ Tendsto (fun n => q (σ n)) atTop (𝓝 Q) ∧ LipschitzWith C F ∧
      (∀ x, Tendsto (fun n => g (σ n) x) atTop (𝓝 (F x))) ∧ ∀ x, F x = k Q * LB Q F x := by
  obtain ⟨Q, QK, τ, τm, tτ⟩ := hK.tendsto_subseq hq
  obtain ⟨σ, F, σm, lF, tF⟩ := arz (fun n => g (τ n)) (fun n => lg _) fun n => bg _
  have tq : Tendsto (fun n => q (τ (σ n))) atTop (𝓝 Q) := tτ.comp σm.tendsto_atTop
  obtain ⟨l, u, l0, lu, u1, b⟩ := exp_box hK ⟨Q, QK⟩ h
  refine ⟨Q, QK, fun n => τ (σ n), F, τm.comp σm, tq, lF, tF, fun x => tendsto_nhds_unique (tF x) ?_⟩
  exact ((ck _ Q (fun n => hq _) QK tq).mul (LB_tendsto l0 lu u1 (fun n => b _ (hq _)) tq (fun n => (lg _).continuous)
    (fun n y => (abs_of_nonneg (bg _ y).1).le.trans (bg _ y).2) tF x)).congr fun n => (eg _ x).symm

end
end Smol1
