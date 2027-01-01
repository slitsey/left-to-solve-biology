import Pos.S05c2
/-! S05: injectivity for `a ≥ 0.95` (PAPER.md 7854-8232). -/
open MeasureTheory Set Filter Topology Real Bio.smoluchowski_self_similar_uniqueness
namespace Smol1
noncomputable section

theorem S05 {a b : ℝ} (hb : 0 < b) (hab : b < a) (hs : a + b < 1) (h : 0.95 ≤ a) : InjAt a b := by
  intro φ ξ p env lin z
  obtain ⟨T0, P0, st⟩ := s05_start hb hab hs h p
  have n0 : 0 < 1 - a := by linarith
  have pT : (1 - a) / 1.17 < 0.048 := by rw [div_lt_iff₀ (by norm_num)]; linarith
  have cP : Continuous (Pp a b (dens φ)) := (ps_left hb hab hs p).1
  have cut : ∀ (t₀ h₁ : ℝ), 0 ≤ h₁ →
      (∀ t, t < t₀ → 0 < 1 - Qp a b (dens φ) t * Kj a (sl a (dens φ) t - sl b (dens φ) t) - Pp a b (dens φ) t * Kj b (-(a - b)) ∧
        (1 - a ^ 2) * Qp a b (dens φ) t / Real.Gamma (2 - a) * (sl a (dens φ) t - sl b (dens φ) t) <
          (a - b) * ((1 - b ^ 2) * Pp a b (dens φ) t / Real.Gamma (2 - b))) →
      (∀ t, t₀ ≤ t → 0 < 1 - Qp a b (dens φ) t * Kj a (sl a (dens φ) t - sl b (dens φ) t) - Pp a b (dens φ) t * Kj b (-(a - b)) ∧
        h₁ ^ 2 * ((1 - a ^ 2) * Qp a b (dens φ) t / Real.Gamma (2 - a)) ^ 2 <
          2 * (1 - Qp a b (dens φ) t * Kj a (sl a (dens φ) t - sl b (dens φ) t) - Pp a b (dens φ) t * Kj b (-(a - b))) *
            ((a - b) * ((1 - b ^ 2) * Pp a b (dens φ) t / Real.Gamma (2 - b)) +
              (h₁ - 1) * (sl a (dens φ) t - sl b (dens φ) t) * ((1 - a ^ 2) * Qp a b (dens φ) t / Real.Gamma (2 - a)))) →
      ξ =ᵐ[volume.restrict (Ioi 0)] 0 := by
    intro t₀ h₁ h10 hbef haft
    refine second_moment hb hab hs (by linarith) p (h := fun t => if t < t₀ then 0 else h₁) (v := fun _ => 0)
      (t₀ := t₀) (h₁ := h₁) False h10 rfl measurable_const (fun _ => by norm_num) ⟨0, fun _ _ => rfl⟩
      (Eventually.of_forall fun t => ?_) (Eventually.of_forall fun t => ?_) (fun _ _ f => f.elim) ξ env lin z
    · simp only [add_zero, zero_sub]
      by_cases c : t < t₀
      · exact (hbef t c).1
      · exact (haft t (not_lt.1 c)).1
    · simp only [add_zero, zero_sub, sub_zero, false_and, if_false, mul_zero, zero_mul, zero_pow two_ne_zero, zero_div]
      by_cases c : t < t₀
      · rw [if_pos c]
        have := (hbef t c).2
        rw [zero_pow two_ne_zero, zero_mul, zero_div]
        linarith
      · rw [if_neg c, div_lt_iff₀ (haft t (not_lt.1 c)).1]
        have := (haft t (not_lt.1 c)).2
        linarith
  by_cases sw : ∃ r, T0 ≤ r ∧ Pp a b (dens φ) r ≤ (1 - a) / 1.17
  · obtain ⟨r, Tr, hr⟩ := sw
    have cN : Continuous fun t => -Pp a b (dens φ) t := cP.neg
    obtain ⟨τ, hτ, eτ, le⟩ := ps_first cN (M := -((1 - a) / 1.17)) Tr (by linarith) (by linarith)
    have eP : Pp a b (dens φ) τ = (1 - a) / 1.17 := neg_inj.1 eτ
    have Tτ : T0 < τ := lt_of_le_of_ne hτ.1 fun e => by rw [← e] at eP; linarith
    have gb : 1 - sl a (dens φ) τ ≤ b := by
      by_contra c
      push Not at c
      have d := (PQ_deriv hb hab hs p τ).1
      have dp : 0 < Pp a b (dens φ) τ * (1 - sl a (dens φ) τ - b) :=
        mul_pos (by rw [eP]; positivity) (sub_pos.2 c)
      have sl := hasDerivAt_iff_tendsto_slope_left_right.1 d
      have ev : ∀ᶠ x in 𝓝[<] τ, 0 < slope (Pp a b (dens φ)) τ x := sl.1.eventually (lt_mem_nhds dp)
      obtain ⟨x, hx, hx'⟩ := (ev.and (Ioo_mem_nhdsLT Tτ)).exists
      have := le x ⟨hx'.1.le, hx'.2.le⟩
      rw [slope_def_field] at hx
      have : Pp a b (dens φ) x - Pp a b (dens φ) τ < 0 := by
        have h' : x - τ < 0 := sub_neg.2 hx'.2
        rcases lt_or_ge (Pp a b (dens φ) x - Pp a b (dens φ) τ) 0 with k | k
        · exact k
        · exact absurd hx (not_lt.2 (div_nonpos_of_nonneg_of_nonpos k h'.le))
      linarith
    refine cut τ (7 / 5) (by norm_num) (fun t c => ?_) (fun t c => ?_)
    · refine s05_before hb hab hs h p (t₁ := τ) st (fun x hx => ?_) t c.le
      have := le x hx
      linarith
    · have := s05_after hb hab hs h p eP gb c
      refine ⟨this.1, ?_⟩
      have e : (7 / 5 : ℝ) = 1.4 := by norm_num
      have e' : (1.4 : ℝ) - 1 = 0.4 := by norm_num
      rw [e, e']; exact this.2
  · push Not at sw
    have bef : ∀ t, 0 < 1 - Qp a b (dens φ) t * Kj a (sl a (dens φ) t - sl b (dens φ) t) - Pp a b (dens φ) t * Kj b (-(a - b)) ∧
        (1 - a ^ 2) * Qp a b (dens φ) t / Real.Gamma (2 - a) * (sl a (dens φ) t - sl b (dens φ) t) <
          (a - b) * ((1 - b ^ 2) * Pp a b (dens φ) t / Real.Gamma (2 - b)) := fun t =>
      s05_before hb hab hs h p (t₁ := max t T0) st (fun x hx => (sw x hx.1).le) t (le_max_left _ _)
    refine cut 0 0 le_rfl (fun t _ => bef t) (fun t _ => ⟨(bef t).1, ?_⟩)
    have := (bef t).2
    have D := (bef t).1
    rw [zero_pow two_ne_zero, zero_mul]
    refine mul_pos (mul_pos two_pos D) ?_
    linarith
end
end Smol1
