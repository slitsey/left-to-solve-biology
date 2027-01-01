import Pos.Pair
import Pos.Adm
import Pos.Pass4
import Pos.Pass11
import Pos.Pass12
import Pos.Pass14
/-! S10, facts common to EXCURSION-TURN and EXCURSION-RISE. -/
open MeasureTheory Set Filter Topology Real Bio.smoluchowski_self_similar_uniqueness
namespace Smol1
noncomputable section

/-! ### numerical logarithms -/

lemma s10t_exp_sum {a : ℝ} (ha : |a| ≤ 1) :
    |exp a - (1 + a + a^2/2 + a^3/6 + a^4/24 + a^5/120 + a^6/720 + a^7/5040)| ≤ |a|^8 * (9/(40320*8)) := by
  have h := Real.exp_bound ha (n := 8) (by norm_num)
  have e : ∑ m ∈ Finset.range 8, a ^ m / (m.factorial : ℝ)
      = 1 + a + a^2/2 + a^3/6 + a^4/24 + a^5/120 + a^6/720 + a^7/5040 := by
    norm_num [Finset.sum_range_succ, Nat.factorial]
  rw [e] at h
  norm_num [Nat.factorial] at h ⊢
  exact h

lemma s10t_le_log {a x : ℝ} (ha : |a| ≤ 1)
    (h : 1 + a + a^2/2 + a^3/6 + a^4/24 + a^5/120 + a^6/720 + a^7/5040 + |a|^8 * (9/(40320*8)) ≤ x) : a ≤ log x := by
  have k := (abs_le.1 (s10t_exp_sum ha)).2
  have e : exp a ≤ x := by linarith
  exact (le_log_iff_exp_le (lt_of_lt_of_le (exp_pos a) e)).2 e

lemma s10t_log_le {a x : ℝ} (ha : |a| ≤ 1) (x0 : 0 < x)
    (h : x ≤ 1 + a + a^2/2 + a^3/6 + a^4/24 + a^5/120 + a^6/720 + a^7/5040 - |a|^8 * (9/(40320*8))) : log x ≤ a := by
  have k := (abs_le.1 (s10t_exp_sum ha)).1
  have e : x ≤ exp a := by linarith
  exact (log_le_iff_le_exp x0).2 e

/-- `log x` with `x` scaled by a power of two -/
lemma s10t_log_two (x : ℝ) (k : ℕ) (x0 : 0 < x) : log x = log (x * 2 ^ k) - k * log 2 := by
  rw [log_mul x0.ne' (pow_ne_zero _ two_ne_zero), log_pow]; ring

/-! ### SECOND-MOMENT-START in an unnormalized frame -/

private lemma s10t_dil_emb {κ : ℝ} (hκ : 0 < κ) : MeasurableEmbedding (fun x : ℝ => x / κ) := by
  simp only [div_eq_mul_inv]
  exact (Homeomorph.mulRight₀ κ⁻¹ (inv_ne_zero hκ.ne')).measurableEmbedding

lemma s10t_Tr_dil {a b κ j s : ℝ} (κ0 : 0 < κ) {ν : Measure ℝ} (P : WP a b ν) :
    Tr (dil a b κ ν) j s = κ ^ (a + b - j) * Tr ν j (s / κ) := by
  unfold Tr dil
  rw [integral_smul_measure, (s10t_dil_emb κ0).integral_map,
    ENNReal.toReal_ofReal (rpow_pos_of_pos κ0 _).le, smul_eq_mul]
  have h : ∫ x, (1 - exp (-(s * (x / κ)))) * (x / κ) ^ j ∂ν = ∫ x, ((1 - exp (-(s / κ * x))) * x ^ j) / κ ^ j ∂ν := by
    refine integral_congr_ae (P.pos.mono fun x hx => ?_)
    simp only
    rw [div_rpow hx.le κ0.le, show s * (x / κ) = s / κ * x by ring, mul_div_assoc]
  rw [h, integral_div, rpow_sub κ0]
  ring

lemma s10t_Td_dil {a b κ j s : ℝ} (κ0 : 0 < κ) {ν : Measure ℝ} (P : WP a b ν) :
    Td (dil a b κ ν) j s = κ ^ (a + b - 1 - j) * Td ν j (s / κ) := by
  unfold Td dil
  rw [integral_smul_measure, (s10t_dil_emb κ0).integral_map,
    ENNReal.toReal_ofReal (rpow_pos_of_pos κ0 _).le, smul_eq_mul]
  have h : ∫ x, (x / κ) ^ (1 + j) * exp (-(s * (x / κ))) ∂ν
      = ∫ x, (x ^ (1 + j) * exp (-(s / κ * x))) / κ ^ (1 + j) ∂ν := by
    refine integral_congr_ae (P.pos.mono fun x hx => ?_)
    simp only
    rw [div_rpow hx.le κ0.le, show s * (x / κ) = s / κ * x by ring, div_mul_eq_mul_div]
  rw [h, integral_div, show a + b - 1 - j = a + b - (1 + j) by ring, rpow_sub κ0 (a + b) (1 + j)]
  ring

/-- `τ` is the time at which `s = 1` in the normalization `p_a(0) = 1` -/
lemma s10t_start {a b : ℝ} {φ : ℝ → ℝ} (hb : 0 < b) (hab : b < a) (hs : a + b < 1) (p : Pr a b φ) :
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
      rw [← e, s10t_Tr_dil κ0 p.wp, er, show a + b - a = b by ring, eb, ← mul_assoc, ← exp_add]
      congr 2; ring
    · intro j
      unfold sl
      have k1 : κ ^ (a + b - 1 - j) = κ ^ (a + b - j) / κ := by
        rw [show a + b - 1 - j = a + b - j - 1 by ring, rpow_sub κ0, rpow_one]
      rw [← e, s10t_Tr_dil κ0 p.wp, s10t_Td_dil κ0 p.wp, er, k1]
      have k0 : κ ^ (a + b - j) ≠ 0 := (rpow_pos_of_pos κ0 _).ne'
      rw [show exp r * (κ ^ (a + b - j) / κ * Td (dens φ) j (exp r / κ))
          = κ ^ (a + b - j) * (exp r / κ * Td (dens φ) j (exp r / κ)) by ring,
        mul_div_mul_left _ _ k0]
  have h := start hb hab hs mψ Wψ nrm (t + log κ)
  have k := key (t + log κ)
  rw [show t + log κ - log κ = t by ring] at k
  rw [k.1, k.2 a, k.2 b] at h
  rwa [show t - -log κ = t + log κ by ring]

/-! ### the coefficients -/

lemma s10t_AB {a b q P : ℝ} (ha : 0.90 ≤ a) (ha' : a ≤ 0.93) (b0 : 0 < b) (bn : b < 1 - a) (q0 : 0 ≤ q) (P0 : 0 ≤ P) :
    let A := (1 - a ^ 2) * q / Real.Gamma (2 - a); let B := (1 - b ^ 2) * P / Real.Gamma (2 - b)
    1.97 * (1-a) * q ≤ A ∧ A ≤ 2.01 * (1-a) * q ∧ P ≤ B ∧ B ≤ 1.042 * P ∧ 0.822 * P ≤ (a - b) * B := by
  intro A B
  have k := ps_AB (n := 1-a) (b := b) (q := q) (P := P) (by linarith) (by linarith) b0 bn q0 P0
  simp only [show (1:ℝ)-(1-a) = a by ring] at k
  obtain ⟨k1, k2, -, -, -, k6⟩ := k
  have b1 : b ≤ 0.10 := by linarith
  have k6' := k6 (by linarith)
  refine ⟨k1, k2, ?_, k6'.2, ?_⟩
  · refine le_trans ?_ k6'.1
    have := mul_nonneg b0.le P0
    linarith
  · have G0 : 0 < Gamma (2 - b) := Gamma_pos_of_pos (by linarith)
    have g := (ps_Gb b0.le (by linarith)).1
    have e1 : Gamma (2 - b) = exp (lG (2 - b)) := by
      unfold lG; rw [exp_log G0]
    have iG : 1 + 0.38 * b ≤ 1 / Gamma (2 - b) := by
      rw [e1, one_div, ← exp_neg]
      refine le_trans ?_ (add_one_le_exp _)
      have := mul_le_mul_of_nonneg_right b1 b0.le
      linarith
    have eB : B = (1 - b^2) * (1 / Gamma (2 - b)) * P := by
      simp only [B]; ring
    have b2 : 0 ≤ 1 - b^2 := by
      have := mul_le_mul b1 b1 b0.le (by norm_num : (0:ℝ) ≤ 0.10)
      have e : b^2 = b*b := sq b
      linarith
    have h1 : 0.822 ≤ (0.9 - b) * ((1 - b^2) * (1 + 0.38 * b)) := by
      have h2 := mul_nonneg b0.le (sub_nonneg.2 b1)
      have h3 := mul_nonneg h2 b0.le
      have h4 := mul_nonneg h3 b0.le
      nlinarith only [b0, b1, h2, h3, h4]
    have h5 : (0.9 - b) * ((1 - b^2) * (1 + 0.38 * b)) ≤ (a - b) * ((1 - b^2) * (1 / Gamma (2 - b))) := by
      refine mul_le_mul (by linarith) (mul_le_mul_of_nonneg_left iG b2)
        (mul_nonneg b2 (by linarith)) (by linarith)
    have h6 := mul_le_mul_of_nonneg_right (h1.trans h5) P0
    rw [eB]; linarith

lemma s10t_Kb {n b v : ℝ} (b0 : 0 < b) (bn : b < n) (n1 : n ≤ 0.10) (v1 : v ≤ 0.15) :
    (0 ≤ v → Kj b (v - (1 - n - b)) ≤ 0.329) ∧ (-0.12 ≤ v → Kj b (v - (1 - n - b)) ≤ 0.347) := by
  have b1 : b ≤ 0.10 := by linarith
  have t0 : 0.25 ≤ (1 - n - b - v) / 2 := by linarith
  have go : ∀ c r : ℝ, 0.5 ≤ c → c ≤ 0.56 → (1 - n - b - v) / 2 ≤ c - b → ps_M2 c 0.10 * (1 + 0.423 * 0.10) ≤ r →
      Kj b (v - (1 - n - b)) ≤ r := fun c r c0 c1 t1 h =>
    (ps_Kb_gen b0 (by linarith) c0 c1 t0 t1).trans ((ps_M2_mono b0.le b1 (by norm_num) c0 c1).trans h)
  constructor
  · intro v0
    refine go 0.5 _ le_rfl (by norm_num) (by linarith) ?_
    norm_num [ps_M2]
  · intro v0
    refine go 0.56 _ (by norm_num) le_rfl (by linarith) ?_
    norm_num [ps_M2]

/-- `K_a(j) ≤ 2.066 + (1 - En) z` for `0 ≤ j ≤ k₀` -/
lemma s10t_Ka {n j k0 E : ℝ} (n0 : 0.07 ≤ n) (n1 : n ≤ 0.10) (j0 : 0 ≤ j) (jk : j ≤ k0) (k2 : k0 < 2)
    (hE : E ≤ 0.4928 + (2 - k0) * ps_c k0) :
    Kj (1 - n) j ≤ 2.066 + (1 - E * n) * (j / (2 - j)) := by
  refine ps_Ka (by linarith) (by linarith) j0 (by linarith) ?_
  have := ps_Cmono j0 jk k2
  linarith

lemma s10t_Ka1 {n j : ℝ} (n0 : 0.07 ≤ n) (n1 : n ≤ 0.10) (j0 : -0.12 ≤ j) (j1 : j ≤ 1) :
    Kj (1 - n) j ≤ 2.066 + (1 - 0.85 * n) * max (j / (2 - j)) 0 := by
  have c : 0 ≤ 1 - 0.85 * n := by linarith
  rcases le_total 0 j with h | h
  · refine (s10t_Ka (k0 := 1) (E := 0.85) n0 n1 h j1 (by norm_num) (by norm_num [ps_c])).trans ?_
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (le_max_left _ _) c)
  · have k := ps_Ka_neg (n := n) (k := j) (by linarith) (by linarith) j0 h
    refine (k.1.trans k.2).trans ?_
    have := mul_nonneg c (le_max_right (j / (2 - j)) 0)
    linarith

/-! ### facts at one point -/

lemma s10t_wlow {a b : ℝ} {φ : ℝ → ℝ} (hb : 0 < b) (hab : b < a) (hs : a + b < 1) (p : Pr a b φ) (b1 : b ≤ 0.10)
    (t : ℝ) : Pp a b (dens φ) t - 0.021 ≤ sl b (dens φ) t := by
  refine le_trans ?_ (ps_wlow hb hab hs p t)
  have e := Real.exp_one_gt_d9
  have : b / (2 * exp 1 * (1 - b)) ≤ 0.021 := by
    have h1 : (2:ℝ) * 2.718 * 0.9 ≤ 2 * exp 1 * (1 - b) :=
      mul_le_mul (by linarith) (by linarith) (by norm_num) (by positivity)
    rw [div_le_iff₀ (lt_of_lt_of_le (by norm_num) h1)]
    linarith
  linarith

/-- `w ≤ P q^{-1/9}` -/
lemma s10t_wP {a b q P u w : ℝ} (ha : 0.90 ≤ a) (b0 : 0 < b) (b1 : b ≤ 0.10) (P0 : 0 < P) (q0 : 0 < q) (q1 : q ≤ 1)
    (u0 : 0 < u) (u1 : u ≤ 1) (h : w ≤ P * (u / q) ^ (b / a)) : w ≤ P * q ^ (-(1/9) : ℝ) := by
  have a0 : 0 < a := by linarith
  have e : b / a ≤ 1/9 := by rw [div_le_iff₀ a0]; linarith
  have e0 : 0 ≤ b / a := div_nonneg b0.le a0.le
  refine h.trans (mul_le_mul_of_nonneg_left ?_ P0.le)
  have k1 : (u / q) ^ (b / a) ≤ (q⁻¹) ^ (b / a) := by
    refine rpow_le_rpow (div_nonneg u0.le q0.le) ?_ e0
    rw [inv_eq_one_div]; exact div_le_div_of_nonneg_right u1 q0.le
  refine k1.trans ?_
  have i1 : 1 ≤ q⁻¹ := (one_le_inv₀ q0).2 q1
  refine (rpow_le_rpow_of_exponent_le i1 e).trans (le_of_eq ?_)
  rw [inv_rpow q0.le, rpow_neg q0.le]

/-- `q^{-1/9} ≤ c` when `c^{-9} ≤ q` -/
lemma s10t_rp {q c : ℝ} (q0 : 0 < q) (c0 : 0 < c) (h : 1 ≤ q * c ^ 9) : q ^ (-(1/9) : ℝ) ≤ c := by
  have k : 1/q ≤ c ^ 9 := by rw [div_le_iff₀ q0]; linarith
  have m := rpow_le_rpow (div_nonneg zero_le_one q0.le) k (by norm_num : (0:ℝ) ≤ 1/9)
  rw [show (1:ℝ)/9 = ((9:ℕ):ℝ)⁻¹ by norm_num, pow_rpow_inv_natCast c0.le (by norm_num)] at m
  rw [rpow_neg q0.le, ← inv_rpow q0.le, inv_eq_one_div]
  rw [show (1:ℝ)/9 = ((9:ℕ):ℝ)⁻¹ by norm_num]
  exact m

/-- `x^n ≤ N` from `log x` -/
lemma s10t_pow_le {x n N : ℝ} (x0 : 0 < x) (N0 : 0 < N) (h : n * log x ≤ log N) : x ^ n ≤ N := by
  have := exp_le_exp.2 h
  rwa [exp_log N0, mul_comm, ← rpow_def_of_pos x0] at this

end
end Smol1
