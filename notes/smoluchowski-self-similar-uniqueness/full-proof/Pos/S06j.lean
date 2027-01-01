import Pos.Pair
import Pos.Second
import Piece1.Dilate
/-! S06, part j: the unnormalised initial interval (copy of `s15_start`). -/
namespace Smol1
open Real MeasureTheory Set Filter Topology Bio.smoluchowski_self_similar_uniqueness

private lemma s06_dil_emb {κ : ℝ} (hκ : 0 < κ) : MeasurableEmbedding (fun x : ℝ => x / κ) := by
  simp only [div_eq_mul_inv]
  exact (Homeomorph.mulRight₀ κ⁻¹ (inv_ne_zero hκ.ne')).measurableEmbedding

lemma s06_Tr_dil {a b κ j s : ℝ} (κ0 : 0 < κ) {ν : Measure ℝ} (P : WP a b ν) :
    Tr (dil a b κ ν) j s = κ ^ (a + b - j) * Tr ν j (s / κ) := by
  unfold Tr dil
  rw [integral_smul_measure, (s06_dil_emb κ0).integral_map,
    ENNReal.toReal_ofReal (rpow_pos_of_pos κ0 _).le, smul_eq_mul]
  have h : ∫ x, (1 - exp (-(s * (x / κ)))) * (x / κ) ^ j ∂ν = ∫ x, ((1 - exp (-(s / κ * x))) * x ^ j) / κ ^ j ∂ν := by
    refine integral_congr_ae (P.pos.mono fun x hx => ?_)
    simp only
    rw [div_rpow hx.le κ0.le, show s * (x / κ) = s / κ * x by ring, mul_div_assoc]
  rw [h, integral_div, rpow_sub κ0]
  ring

lemma s06_Td_dil {a b κ j s : ℝ} (κ0 : 0 < κ) {ν : Measure ℝ} (P : WP a b ν) :
    Td (dil a b κ ν) j s = κ ^ (a + b - 1 - j) * Td ν j (s / κ) := by
  unfold Td dil
  rw [integral_smul_measure, (s06_dil_emb κ0).integral_map,
    ENNReal.toReal_ofReal (rpow_pos_of_pos κ0 _).le, smul_eq_mul]
  have h : ∫ x, (x / κ) ^ (1 + j) * exp (-(s * (x / κ))) ∂ν
      = ∫ x, (x ^ (1 + j) * exp (-(s / κ * x))) / κ ^ (1 + j) ∂ν := by
    refine integral_congr_ae (P.pos.mono fun x hx => ?_)
    simp only
    rw [div_rpow hx.le κ0.le, show s * (x / κ) = s / κ * x by ring, div_mul_eq_mul_div]
  rw [h, integral_div, show a + b - 1 - j = a + b - (1 + j) by ring, rpow_sub κ0 (a + b) (1 + j)]
  ring

/-- SECOND-MOMENT-START in an unnormalized frame: `τ` is the time at which `s = 1` -/
lemma s06_start {a b : ℝ} {φ : ℝ → ℝ} (hb : 0 < b) (hab : b < a) (hs : a + b < 1) (p : Pr a b φ) :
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
      rw [← e, s06_Tr_dil κ0 p.wp, er, show a + b - a = b by ring, eb, ← mul_assoc, ← exp_add]
      congr 2; ring
    · intro j
      unfold sl
      have k1 : κ ^ (a + b - 1 - j) = κ ^ (a + b - j) / κ := by
        rw [show a + b - 1 - j = a + b - j - 1 by ring, rpow_sub κ0, rpow_one]
      rw [← e, s06_Tr_dil κ0 p.wp, s06_Td_dil κ0 p.wp, er, k1]
      have k0 : κ ^ (a + b - j) ≠ 0 := (rpow_pos_of_pos κ0 _).ne'
      rw [show exp r * (κ ^ (a + b - j) / κ * Td (dens φ) j (exp r / κ))
          = κ ^ (a + b - j) * (exp r / κ * Td (dens φ) j (exp r / κ)) by ring,
        mul_div_mul_left _ _ k0]
  have h := start hb hab hs mψ Wψ nrm (t + log κ)
  have k := key (t + log κ)
  rw [show t + log κ - log κ = t by ring] at k
  rw [k.1, k.2 a, k.2 b] at h
  rwa [show t - -log κ = t + log κ by ring]

end Smol1
