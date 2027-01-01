import Pos.Defs
import Piece1.Moments

/-! Uniform moments of every order, and the profile equation in scale-invariant form. -/
open MeasureTheory Set Filter Topology Real Bio.smoluchowski_self_similar_uniqueness
open scoped ENNReal
namespace Smol1
noncomputable section

theorem env_dens_lint {φ : ℝ → ℝ} (mφ : Measurable φ) {F : ℝ → ℝ≥0∞} (mF : Measurable F) :
    ∫⁻ x, F x ∂(dens φ) = ∫⁻ x in Ioi 0, ENNReal.ofReal (φ x) * F x := by
  rw [dens, lintegral_withDensity_eq_lintegral_mul _ (by fun_prop) mF]
  rfl

theorem env_mom_one {a b : ℝ} {φ : ℝ → ℝ} (p : Pr a b φ) :
    ∫⁻ x, ENNReal.ofReal (x ^ (1:ℝ)) ∂(dens φ) = 1 := by
  rw [← ofReal_integral_eq_lintegral_ofReal p.wp.i1 (p.wp.pos.mono fun x hx => rpow_nonneg hx.le _)]
  show ENNReal.ofReal (Mom (dens φ) 1) = 1
  rw [p.mass, ENNReal.ofReal_one]

private lemma env_tint {p N y z : ℝ} (y0 : 0 < y) (z0 : 0 < z) {δ : ℝ} (δ0 : 0 < δ) (δ1 : δ ≤ 1) (hp : 1 + δ ≤ p)
    (pN : p ≤ N) (hN : 2 ≤ N) :
    ((y + z) ^ (p - 1) - y ^ (p - 1)) / (p - 1) ≤ 2 ^ N / δ * z * max y z ^ (p - 2) := by
  have p1 : p ≠ 1 := by linarith
  have two : ∀ q : ℝ, q ≤ N → (2:ℝ) ^ q ≤ 2 ^ N := fun q h => rpow_le_rpow_of_exponent_le one_le_two h
  have T1 : (1:ℝ) ≤ 2 ^ N := one_le_rpow one_le_two (by linarith)
  have D : 2 ^ N ≤ 2 ^ N / δ := by
    rw [le_div_iff₀ δ0]; nlinarith
  rcases le_total z y with zy | zy
  · rw [max_eq_left zy]
    have h0 : (0:ℝ) ∉ uIcc y (y + z) := by
      rw [uIcc_of_le (by linarith)]; exact fun h => y0.not_ge h.1
    have v : (∫ t in y..(y + z), t ^ (p - 2)) = ((y + z) ^ (p - 1) - y ^ (p - 1)) / (p - 1) := by
      rw [integral_rpow (Or.inr ⟨fun h => p1 (by linarith), h0⟩), show p - 2 + 1 = p - 1 by ring]
    have q0 := rpow_nonneg y0.le (p - 2)
    have le : (∫ t in y..(y + z), t ^ (p - 2)) ≤ ∫ _ in y..(y + z), 2 ^ N * y ^ (p - 2) := by
      refine intervalIntegral.integral_mono_on (by linarith) (intervalIntegral.intervalIntegrable_rpow (Or.inr h0))
        intervalIntegrable_const fun t ht => ?_
      rcases le_total p 2 with q | q
      · exact (rpow_le_rpow_of_nonpos y0 ht.1 (by linarith)).trans (le_mul_of_one_le_left q0 T1)
      · refine (rpow_le_rpow (y0.le.trans ht.1) (by linarith [ht.2] : t ≤ 2 * y) (by linarith)).trans ?_
        rw [mul_rpow zero_le_two y0.le]
        exact mul_le_mul_of_nonneg_right (two _ (by linarith)) q0
    rw [v, intervalIntegral.integral_const, smul_eq_mul, add_sub_cancel_left] at le
    refine le.trans ?_
    calc z * (2 ^ N * y ^ (p - 2)) = 2 ^ N * z * y ^ (p - 2) := by ring
      _ ≤ 2 ^ N / δ * z * y ^ (p - 2) := by gcongr
  · rw [max_eq_right zy]
    have h1 : (y + z) ^ (p - 1) ≤ 2 ^ N * z ^ (p - 1) := by
      refine (rpow_le_rpow (by linarith) (by linarith : y + z ≤ 2 * z) (by linarith)).trans ?_
      rw [mul_rpow zero_le_two z0.le]
      exact mul_le_mul_of_nonneg_right (two _ (by linarith)) (rpow_nonneg z0.le _)
    have e : 2 ^ N / δ * z * z ^ (p - 2) = 2 ^ N * z ^ (p - 1) / δ := by
      rw [show p - 1 = 1 + (p - 2) by ring, rpow_add z0, rpow_one]; ring
    rw [e]
    have := rpow_nonneg y0.le (p - 1)
    exact div_le_div₀ (by positivity) (by linarith) δ0 (by linarith)

/-- one step `M_p ≤ C M_{p-1+a+b} M_1` -/
private lemma env_step {a b δ N p : ℝ} {ν : Measure ℝ} (P : WP a b ν) (δ0 : 0 < δ) (δ1 : δ ≤ 1) (b0 : 0 ≤ b) (hab : b ≤ a)
    (hp : 1 + δ ≤ p) (pN : p ≤ N) (hN : 2 ≤ N) :
    ∫⁻ x, ENNReal.ofReal (x ^ p) ∂ν ≤ ENNReal.ofReal (2 * (2 ^ N / δ)) *
      (2 * ((∫⁻ x, ENNReal.ofReal (x ^ (p - 1 + a + b)) ∂ν) * ∫⁻ x, ENNReal.ofReal (x ^ (1:ℝ)) ∂ν)) := by
  have := P.sfin
  have p1 : 1 < p := by linarith
  set h : ℝ → ℝ≥0∞ := (Ioi 0).indicator fun t => ENNReal.ofReal (t ^ (p - 2)) with hh
  have mh : Measurable h := ((measurable_id.pow_const _).ennreal_ofReal).indicator measurableSet_Ioi
  have W : ∫⁻ x, ENNReal.ofReal (x ^ p) ∂ν = ∫⁻ y, ∫⁻ z, momT a b h y z ∂ν ∂ν := by
    unfold momT
    rw [← P.weak _ mh]
    refine lintegral_congr_ae (P.pos.mono fun x hx => ?_)
    simp only [hh, indicator_of_mem (show x ∈ Ioi (0:ℝ) from hx)]
    rw [← ENNReal.ofReal_mul (sq_nonneg x), ← rpow_two, ← rpow_add hx, show 2 + (p - 2) = p by ring]
  set C := 2 * (2 ^ N / δ) with hC
  have C0 : 0 ≤ C := by positivity
  set f : ℝ → ℝ≥0∞ := fun x => ENNReal.ofReal (x ^ (p - 1 + a + b)) with hf
  set g : ℝ → ℝ≥0∞ := fun x => ENNReal.ofReal (x ^ (1:ℝ)) with hg
  have bound : ∀ y z : ℝ, 0 < y → 0 < z → momT a b h y z ≤ ENNReal.ofReal C * (f y * g z + g y * f z) := by
    intro y z y0 z0
    have K0 : 0 ≤ y * kernel a b y z := by unfold kernel; positivity
    set I := ((y + z) ^ (p - 1) - y ^ (p - 1)) / (p - 1) with hI
    have H : (∫⁻ t in Ioo y (y + z), h t) = ENNReal.ofReal I := by
      rw [hI, ← mom_ftc y0 (by linarith) p1.ne']
      exact setLIntegral_congr_fun measurableSet_Ioo fun t ht =>
        indicator_of_mem (show t ∈ Ioi (0:ℝ) from y0.trans ht.1) _
    have I0 : 0 ≤ I :=
      div_nonneg (sub_nonneg.2 (rpow_le_rpow y0.le (by linarith) (by linarith))) (by linarith)
    have Ib : I ≤ 2 ^ N / δ * z * max y z ^ (p - 2) := env_tint y0 z0 δ0 δ1 hp pN hN
    have key : ∀ M m : ℝ, 0 < m → m ≤ M → y * z = M * m → kernel a b y z = M ^ a * m ^ b + m ^ a * M ^ b →
        max y z = M → y * kernel a b y z * I ≤ C * (M ^ (p - 1 + a + b) * m ^ (1:ℝ)) := by
      intro M m m0 mM e k mx
      have M0 := m0.trans_le mM
      have order : m ^ a * M ^ b ≤ M ^ a * m ^ b := by
        rw [← sub_add_cancel a b, rpow_add m0, rpow_add M0, mul_right_comm (M ^ (a - b))]
        gcongr
      have shift : M ^ a * m ^ b ≤ M ^ (a + b) := by
        rw [rpow_add M0]; gcongr
      rw [mx] at Ib
      refine (mul_le_mul (mul_le_mul_of_nonneg_left (by linarith : kernel a b y z ≤ 2 * M ^ (a + b)) y0.le)
        Ib I0 (by positivity)).trans_eq ?_
      rw [show p - 1 + a + b = (a + b) + 1 + (p - 2) by ring, rpow_add M0 (a + b + 1), rpow_add M0 (a + b),
        rpow_one, rpow_one, hC]
      linear_combination (2 * (2 ^ N / δ) * M ^ (a + b) * M ^ (p - 2)) * e
    rw [momT, H, ← ENNReal.ofReal_mul K0]
    simp only [hf, hg]
    rw [← ENNReal.ofReal_mul (rpow_nonneg y0.le _), ← ENNReal.ofReal_mul (rpow_nonneg y0.le _),
      ← ENNReal.ofReal_add (by positivity) (by positivity), ← ENNReal.ofReal_mul C0]
    refine ENNReal.ofReal_le_ofReal ?_
    rcases le_total z y with zy | zy
    · exact (key y z z0 zy rfl (by unfold kernel; ring) (max_eq_left zy)).trans
        (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (by positivity)) C0)
    · exact (key z y y0 zy (mul_comm _ _) (by unfold kernel; ring) (max_eq_right zy)).trans
        (mul_le_mul_of_nonneg_left ((mul_comm _ _).trans_le (le_add_of_nonneg_left (by positivity))) C0)
  rw [W]
  refine (lintegral_mono_ae (P.pos.mono fun y hy =>
    lintegral_mono_ae (P.pos.mono fun z hz => bound y z hy hz))).trans_eq ?_
  simp only [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  rw [mom_prod (by fun_prop) (by fun_prop)]

/-- moments of every order, with a constant depending only on `δ` and the order -/
theorem env_mom {δ : ℝ} (δ0 : 0 < δ) (N : ℝ) : ∃ D, 0 ≤ D ∧ ∀ a b : ℝ, δ ≤ b → b ≤ a → a + b ≤ 1 - δ →
    ∀ φ, Pr a b φ → ∀ p, 1 ≤ p → p ≤ N → ∫⁻ x, ENNReal.ofReal (x ^ p) ∂(dens φ) ≤ ENNReal.ofReal D := by
  rcases lt_or_ge (1:ℝ) δ with d1 | δ1
  · exact ⟨0, le_rfl, fun a b h1 h2 h3 => absurd h3 (by linarith)⟩
  set N' := max N 2 + 1 with hN'
  have N2 : 2 ≤ N' := by have := le_max_right N 2; linarith
  set C := 2 * (2 ^ N' / δ) with hC
  have C0 : 0 ≤ C := by positivity
  have key : ∀ n : ℕ, ∃ D, 0 ≤ D ∧ ∀ a b : ℝ, δ ≤ b → b ≤ a → a + b ≤ 1 - δ → ∀ φ, Pr a b φ →
      ∀ p, 1 ≤ p → p ≤ 1 + n * δ → p ≤ max N 2 → ∫⁻ x, ENNReal.ofReal (x ^ p) ∂(dens φ) ≤ ENNReal.ofReal D := by
    intro n
    induction n with
    | zero =>
      refine ⟨1, zero_le_one, fun a b _ _ _ φ hφ p p1 pn _ => ?_⟩
      have : p = 1 := by simp at pn; linarith
      rw [this, env_mom_one hφ, ENNReal.ofReal_one]
    | succ n ih =>
      obtain ⟨D, D0, ih⟩ := ih
      set E := C * (2 * max D 1) with hE
      have E0 : 0 ≤ E := by positivity
      refine ⟨1 + E + D, by positivity, fun a b h1 h2 h3 φ hφ p p1 pn pN => ?_⟩
      have P := hφ.wp
      have mn : ∀ q : ℝ, Measurable fun x : ℝ => ENNReal.ofReal (x ^ q) := fun q => by fun_prop
      have step : ∀ q, 1 + δ ≤ q → q ≤ N' → ∀ B : ℝ, 0 ≤ B →
          ∫⁻ x, ENNReal.ofReal (x ^ (q - 1 + a + b)) ∂(dens φ) ≤ ENNReal.ofReal B →
          ∫⁻ x, ENNReal.ofReal (x ^ q) ∂(dens φ) ≤ ENNReal.ofReal (C * (2 * B)) := by
        intro q q1 q2 B B0 hB
        refine (env_step P δ0 δ1 (by linarith) h2 q1 q2 N2).trans ?_
        rw [env_mom_one hφ, mul_one, ENNReal.ofReal_mul C0]
        refine mul_le_mul' le_rfl ?_
        rw [ENNReal.ofReal_mul zero_le_two, ENNReal.ofReal_ofNat]
        exact mul_le_mul' le_rfl hB
      have hM := le_max_right N 2
      have h2δ : 0 ≤ a + b := by linarith
      have ge : 1 + E + D ≥ E := by linarith
      rcases le_total p (2 - a - b) with q | q
      · -- interpolation between `1` and `2 - a - b`
        have e1 : ∫⁻ x, ENNReal.ofReal (x ^ (2 - a - b)) ∂(dens φ) ≤ ENNReal.ofReal E := by
          refine step _ (by linarith) (by linarith) _ (le_trans zero_le_one (le_max_right D 1)) ?_
          rw [show (2:ℝ) - a - b - 1 + a + b = 1 by ring, env_mom_one hφ, ← ENNReal.ofReal_one]
          exact ENNReal.ofReal_le_ofReal (le_max_right _ _)
        have : ∫⁻ x, ENNReal.ofReal (x ^ p) ∂(dens φ) ≤ ∫⁻ x, (ENNReal.ofReal (x ^ (1:ℝ)) +
            ENNReal.ofReal (x ^ (2 - a - b))) ∂(dens φ) := by
          refine lintegral_mono_ae (P.pos.mono fun x hx => ?_)
          rcases le_total x 1 with h | h
          · exact (ENNReal.ofReal_le_ofReal (rpow_le_rpow_of_exponent_ge hx h p1)).trans le_self_add
          · exact (ENNReal.ofReal_le_ofReal (rpow_le_rpow_of_exponent_le h q)).trans le_add_self
        rw [lintegral_add_left (mn _), env_mom_one hφ] at this
        refine this.trans ((add_le_add le_rfl e1).trans ?_)
        rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_add zero_le_one E0]
        exact ENNReal.ofReal_le_ofReal (by linarith)
      · have pn' : p ≤ 1 + n * δ + δ := by push_cast at pn; linarith
        have h := step p (by linarith) (by linarith) (max D 1) (le_trans zero_le_one (le_max_right D 1))
          ((ih a b h1 h2 h3 φ hφ (p - 1 + a + b) (by linarith) (by linarith) (by linarith)).trans
            (ENNReal.ofReal_le_ofReal (le_max_left _ _)))
        exact h.trans (ENNReal.ofReal_le_ofReal (by linarith))
  obtain ⟨n, hn⟩ := exists_nat_gt (max N 2 / δ)
  rw [div_lt_iff₀ δ0] at hn
  obtain ⟨D, D0, h⟩ := key n
  exact ⟨D, D0, fun a b h1 h2 h3 φ hφ p p1 pN => h a b h1 h2 h3 φ hφ p p1
    (by linarith [le_max_left N 2]) (pN.trans (le_max_left _ _))⟩

/-! ### scaling -/
theorem env_scale {t : ℝ} (t0 : 0 < t) (S : Set ℝ) (F : ℝ → ℝ≥0∞) (mF : Measurable F) (hS : MeasurableSet S) :
    ∫⁻ x in S, F x = ENNReal.ofReal t * ∫⁻ s in (fun s => t * s) ⁻¹' S, F (t * s) := by
  rw [← setLIntegral_map hS mF (measurable_const_mul t), Real.map_volume_mul_left t0.ne',
    Measure.restrict_smul, lintegral_smul_measure, smul_eq_mul, ← mul_assoc, abs_of_pos (inv_pos.2 t0),
    ← ENNReal.ofReal_mul t0.le, mul_inv_cancel₀ t0.ne', ENNReal.ofReal_one, one_mul]

theorem env_ae_scale {t : ℝ} (t0 : 0 < t) {Q : ℝ → Prop} (h : ∀ᵐ x, Q x) : ∀ᵐ s, Q (t * s) := by
  refine (show Measure.QuasiMeasurePreserving (fun s => t * s) volume volume from
    ⟨measurable_const_mul t, ?_⟩).ae h
  rw [Real.map_volume_mul_left t0.ne']
  exact Measure.smul_absolutelyContinuous

/-! ### the equation -/
def Kq (a b s r : ℝ) : ℝ := s ^ (-a) * r ^ (-1 - b) + s ^ (-b) * r ^ (-1 - a)
/-- the bilinear operator, in the multiplicative variable -/
def Bq (a b : ℝ) (g h : ℝ → ℝ≥0∞) (t : ℝ) : ℝ≥0∞ :=
  ∫⁻ s in Ioo 0 1, ∫⁻ r in Ioi (1 - s), ENNReal.ofReal (Kq a b s r) * g (t * s) * h (t * r)
def gq (a b : ℝ) (φ : ℝ → ℝ) (t : ℝ) : ℝ≥0∞ := ENNReal.ofReal (t ^ (1 + a + b) * φ t)

theorem env_gq_meas {a b : ℝ} {φ : ℝ → ℝ} (m : Measurable φ) : Measurable (gq a b φ) := by
  unfold gq; fun_prop

theorem env_eq {a b : ℝ} {φ : ℝ → ℝ} (p : Pr a b φ) :
    ∀ᵐ t ∂volume.restrict (Ioi 0), gq a b φ t = Bq a b (gq a b φ) (gq a b φ) t := by
  set f : ℝ → ℝ≥0∞ := fun x => ENNReal.ofReal (φ x) with hf
  have mf : Measurable f := p.meas.ennreal_ofReal
  have := p.wp.sfin
  set J : ℝ → ℝ → ℝ≥0∞ := fun y z => ENNReal.ofReal (y * kernel a b y z) * f y * f z with hJ
  have mJ : Measurable (fun q : ℝ × ℝ => J q.1 q.2) := by simp only [hJ, kernel]; fun_prop
  set S : Set (ℝ × ℝ × ℝ) := {w | w.2.1 ∈ Ioo 0 w.1 ∧ w.2.2 ∈ Ioi (w.1 - w.2.1)} with hS
  have mS : MeasurableSet S :=
    ((measurableSet_lt measurable_const measurable_snd.fst).inter
      (measurableSet_lt measurable_snd.fst measurable_fst)).inter
      (measurableSet_lt (measurable_fst.sub measurable_snd.fst) measurable_snd.snd)
  set F : ℝ → ℝ≥0∞ := fun t => ∫⁻ y in Ioo 0 t, ∫⁻ z in Ioi (t - y), J y z with hF
  set V : ℝ → ℝ × ℝ → ℝ≥0∞ := fun t q => S.indicator (fun w => J w.2.1 w.2.2) (t, q) with hV
  have mV : Measurable (Function.uncurry V) := (mJ.comp measurable_snd).indicator mS
  have FV : ∀ t, F t = ∫⁻ y, ∫⁻ z, V t (y, z) := fun t => by
    rw [hF]; dsimp only
    rw [← lintegral_indicator measurableSet_Ioo]
    refine lintegral_congr fun y => ?_
    by_cases hy : y ∈ Ioo 0 t
    · rw [indicator_of_mem hy, ← lintegral_indicator measurableSet_Ioi]
      refine lintegral_congr fun z => ?_
      by_cases hz : z ∈ Ioi (t - y)
      · rw [indicator_of_mem hz, hV]; dsimp only
        rw [indicator_of_mem (show (t, y, z) ∈ S from ⟨hy, hz⟩)]
      · rw [indicator_of_notMem hz, hV]; dsimp only
        rw [indicator_of_notMem (show (t, y, z) ∉ S from fun h => hz h.2)]
    · rw [indicator_of_notMem hy]
      symm
      have : ∀ z, V t (y, z) = 0 := fun z => indicator_of_notMem (show (t, y, z) ∉ S from fun h => hy h.1) _
      simp [this]
  have mF : Measurable F := by
    rw [show F = fun t => ∫⁻ q, V t q ∂(volume.prod volume) from funext fun t => by
      rw [FV, lintegral_prod _ (show Measurable (V t) from mV.of_uncurry_left).aemeasurable]]
    exact mV.lintegral_prod_right'
  have mL : Measurable (fun t => ENNReal.ofReal (t ^ 2) * f t) := by fun_prop
  have key : ∀ h : ℝ → ℝ≥0∞, Measurable h →
      ∫⁻ t in Ioi 0, ENNReal.ofReal (t ^ 2) * f t * h t = ∫⁻ t in Ioi 0, F t * h t := by
    intro h mh
    have W := p.wp.weak h mh
    have inner : Measurable fun q : ℝ × ℝ => ENNReal.ofReal (q.1 * kernel a b q.1 q.2) * ∫⁻ t in Ioo q.1 (q.1 + q.2), h t :=
      mom_measT mh
    rw [env_dens_lint p.meas (by fun_prop)] at W
    have W1 : ∫⁻ t in Ioi 0, ENNReal.ofReal (t ^ 2) * f t * h t
        = ∫⁻ t in Ioi 0, ENNReal.ofReal (φ t) * (ENNReal.ofReal (t ^ 2) * h t) :=
      lintegral_congr fun t => by simp only [hf]; ring
    rw [W1, W]
    have W2 : (∫⁻ y, ∫⁻ z, ENNReal.ofReal (y * kernel a b y z) * ∫⁻ t in Ioo y (y + z), h t ∂volume ∂(dens φ) ∂(dens φ))
        = ∫⁻ y in Ioi 0, ∫⁻ z in Ioi 0, J y z * ∫⁻ t in Ioo y (y + z), h t := by
      refine (env_dens_lint p.meas (F := fun y => ∫⁻ z, ENNReal.ofReal (y * kernel a b y z) *
          ∫⁻ t in Ioo y (y + z), h t ∂volume ∂(dens φ)) (inner.lintegral_prod_right' (ν := dens φ))).trans ?_
      refine lintegral_congr fun y => ?_
      rw [env_dens_lint p.meas (F := fun z => ENNReal.ofReal (y * kernel a b y z) * ∫⁻ t in Ioo y (y + z), h t)
        (inner.comp measurable_prodMk_left), ← lintegral_const_mul]
      · exact lintegral_congr fun z => by simp only [hJ, hf]; ring
      · exact (mf.mul (inner.comp measurable_prodMk_left))
    rw [W2]
    -- Tonelli
    set U : ℝ → ℝ × ℝ → ℝ≥0∞ := fun t q => V t q * h t with hU
    have mU : Measurable (Function.uncurry U) := mV.mul (mh.comp measurable_fst)
    have R : ∫⁻ t in Ioi 0, F t * h t = ∫⁻ q : ℝ × ℝ, ∫⁻ t, U t q ∂volume ∂(volume.prod volume) := by
      rw [← lintegral_lintegral_swap mU.aemeasurable, ← lintegral_indicator measurableSet_Ioi]
      refine lintegral_congr fun t => ?_
      have e : ∫⁻ q, U t q ∂(volume.prod volume) = F t * h t := by
        rw [hU]; dsimp only
        rw [lintegral_mul_const _ (show Measurable (V t) from mV.of_uncurry_left),
          lintegral_prod _ (show Measurable (V t) from mV.of_uncurry_left).aemeasurable, ← FV]
      rw [e]
      by_cases ht : t ∈ Ioi (0:ℝ)
      · rw [indicator_of_mem ht]
      · have : F t = 0 := by rw [hF]; dsimp only; rw [Ioo_eq_empty ht]; simp
        rw [indicator_of_notMem ht, this, zero_mul]
    have mU' : Measurable fun q : ℝ × ℝ => ∫⁻ t, U t q := mU.lintegral_prod_left'
    rw [R, lintegral_prod _ mU'.aemeasurable, ← lintegral_indicator measurableSet_Ioi]
    refine lintegral_congr fun y => ?_
    by_cases hy : y ∈ Ioi (0:ℝ)
    swap
    · have : ∀ z t, U t (y, z) = 0 := fun z t => by
        simp only [hU, hV]
        rw [indicator_of_notMem (show (t, y, z) ∉ S from fun h => hy h.1.1), zero_mul]
      rw [indicator_of_notMem hy]; simp [this]
    rw [indicator_of_mem hy, ← lintegral_indicator measurableSet_Ioi]
    refine lintegral_congr fun z => ?_
    by_cases hz : z ∈ Ioi (0:ℝ)
    swap
    · have z0 : J y z * ∫⁻ t in Ioo y (y + z), h t = 0 := by
        rw [Ioo_eq_empty (by simp only [mem_Ioi] at hz; linarith)]; simp
      have : (∫⁻ t, U t (y, z)) = 0 := by
        have : ∀ t, U t (y, z) = 0 := fun t => by
          simp only [hU, hV]
          rw [indicator_of_notMem (show (t, y, z) ∉ S from fun h => hz (by
            have a1 : y < t := h.1.2
            have a2 : t - y < z := h.2
            show 0 < z; linarith)), zero_mul]
        simp [this]
      rw [indicator_of_notMem hz, this]
    rw [indicator_of_mem hz, ← lintegral_const_mul _ mh, ← lintegral_indicator measurableSet_Ioo]
    refine lintegral_congr fun t => ?_
    have iff : (t, y, z) ∈ S ↔ t ∈ Ioo y (y + z) := by
      constructor
      · rintro ⟨⟨_, h2⟩, h3⟩
        have a2 : t - y < z := h3
        exact ⟨h2, by linarith⟩
      · rintro ⟨h1, h2⟩
        exact ⟨⟨hy, h1⟩, show t - y < z by linarith⟩
    by_cases ht : t ∈ Ioo y (y + z)
    · simp only [hU, hV]
      rw [indicator_of_mem ht, indicator_of_mem (iff.2 ht)]
    · simp only [hU, hV]
      rw [indicator_of_notMem ht, indicator_of_notMem (mt iff.1 ht), zero_mul]
  have ae : ∀ᵐ t ∂volume.restrict (Ioi 0), ENNReal.ofReal (t ^ 2) * f t = F t := by
    refine ae_eq_of_forall_setLIntegral_eq_of_sigmaFinite mL mF fun s hs _ => ?_
    have h := key (s.indicator 1) (measurable_const.indicator hs)
    have e : ∀ G : ℝ → ℝ≥0∞, (∫⁻ t in Ioi 0, G t * s.indicator 1 t) = ∫⁻ t in s, G t ∂(volume.restrict (Ioi 0)) :=
      fun G => by
        rw [← lintegral_indicator hs]
        refine lintegral_congr fun t => ?_
        by_cases ht : t ∈ s <;> simp [ht]
    rwa [e, e] at h
  filter_upwards [ae, ae_restrict_mem measurableSet_Ioi] with t ht (t0 : 0 < t)
  have mg : Measurable (gq a b φ) := env_gq_meas p.meas
  -- scaling
  set g := gq a b φ with hg
  have mI : Measurable fun q : ℝ × ℝ => (Ioi (t - q.1)).indicator (J q.1) q.2 := by
    have e : (fun q : ℝ × ℝ => (Ioi (t - q.1)).indicator (J q.1) q.2)
        = {q : ℝ × ℝ | t - q.1 < q.2}.indicator (fun q => J q.1 q.2) := by
      funext q
      by_cases h : t - q.1 < q.2
      · rw [indicator_of_mem (show q.2 ∈ Ioi (t - q.1) from h),
          indicator_of_mem (show q ∈ {q : ℝ × ℝ | t - q.1 < q.2} from h)]
      · rw [indicator_of_notMem (show q.2 ∉ Ioi (t - q.1) from h),
          indicator_of_notMem (show q ∉ {q : ℝ × ℝ | t - q.1 < q.2} from h)]
    rw [e]
    exact mJ.indicator (measurableSet_lt (measurable_const.sub measurable_fst) measurable_snd)
  have m1 : Measurable fun y => ∫⁻ z in Ioi (t - y), J y z := by
    simp only [← lintegral_indicator measurableSet_Ioi]
    exact mI.lintegral_prod_right'
  have e1 : (fun s => t * s) ⁻¹' Ioo 0 t = Ioo 0 1 := by
    ext s; simp only [mem_preimage, mem_Ioo]; rw [mul_pos_iff_of_pos_left t0, mul_lt_iff_lt_one_right t0]
  have e2 : ∀ s, (fun r => t * r) ⁻¹' Ioi (t - t * s) = Ioi (1 - s) := fun s => by
    ext r; simp only [mem_preimage, mem_Ioi]
    rw [show t - t * s = t * (1 - s) by ring, mul_lt_mul_iff_right₀ t0]
  have pt : ∀ s ∈ Ioo (0:ℝ) 1, ∀ r ∈ Ioi (1 - s), J (t * s) (t * r)
      = ENNReal.ofReal (t ^ (-1 - a - b)) * (ENNReal.ofReal (Kq a b s r) * g (t * s) * g (t * r)) := by
    intro s hs r (hr : 1 - s < r)
    have s0 := hs.1
    have r0 : 0 < r := by linarith [hs.2]
    have ts := mul_pos t0 s0
    have tr := mul_pos t0 r0
    have Kn : 0 ≤ Kq a b s r := by unfold Kq; positivity
    have real : t * s * kernel a b (t * s) (t * r)
        = t ^ (-1 - a - b) * Kq a b s r * (t * s) ^ (1 + a + b) * (t * r) ^ (1 + a + b) := by
      unfold kernel Kq
      simp only [mul_rpow t0.le s0.le, mul_rpow t0.le r0.le, sub_eq_add_neg, rpow_add t0, rpow_add s0,
        rpow_add r0, rpow_neg t0.le, rpow_neg s0.le, rpow_neg r0.le, rpow_one]
      have := (rpow_pos_of_pos t0 a).ne'
      have := (rpow_pos_of_pos t0 b).ne'
      have := (rpow_pos_of_pos s0 a).ne'
      have := (rpow_pos_of_pos s0 b).ne'
      have := (rpow_pos_of_pos r0 a).ne'
      have := (rpow_pos_of_pos r0 b).ne'
      field_simp
      ring
    have gx : ∀ x, 0 < x → g x = ENNReal.ofReal (x ^ (1 + a + b)) * f x := fun x x0 => by
      rw [hg, gq, ENNReal.ofReal_mul (rpow_nonneg x0.le _)]
    rw [hJ]; dsimp only
    rw [gx _ ts, gx _ tr, real, ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity),
      ENNReal.ofReal_mul (by positivity)]
    ring
  have sc : F t = ENNReal.ofReal t * (ENNReal.ofReal t * (ENNReal.ofReal (t ^ (-1 - a - b)) * Bq a b g g t)) := by
    have : F t = ENNReal.ofReal t * ∫⁻ s in Ioo 0 1, ∫⁻ z in Ioi (t - t * s), J (t * s) z := by
      rw [hF]; dsimp only
      rw [env_scale t0 _ _ m1 measurableSet_Ioo, e1]
    rw [this, Bq]
    congr 1
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine setLIntegral_congr_fun measurableSet_Ioo fun s hs => ?_
    have mz : Measurable fun z => J (t * s) z := mJ.comp measurable_prodMk_left
    rw [env_scale t0 _ _ mz measurableSet_Ioi, e2]
    congr 1
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    exact setLIntegral_congr_fun measurableSet_Ioi (pt s hs)
  have gt : g t = ENNReal.ofReal (t ^ (1 + a + b)) * f t := by
    rw [hg, gq, ENNReal.ofReal_mul (rpow_nonneg t0.le _)]
  have c1 : ENNReal.ofReal (t ^ (-1 + a + b)) * ENNReal.ofReal (t ^ 2) = ENNReal.ofReal (t ^ (1 + a + b)) := by
    rw [← ENNReal.ofReal_mul (by positivity), ← rpow_two, ← rpow_add t0]
    ring_nf
  have c2 : ENNReal.ofReal (t ^ (-1 + a + b)) * (ENNReal.ofReal t * (ENNReal.ofReal t *
      ENNReal.ofReal (t ^ (-1 - a - b)))) = 1 := by
    have : t ^ (-1 + a + b) * (t * (t * t ^ (-1 - a - b))) = 1 := by
      have e : t * (t * t ^ (-1 - a - b)) = t ^ (1 - a - b) := by
        rw [show 1 - a - b = 1 + (1 + (-1 - a - b)) by ring, rpow_add t0 1, rpow_add t0 1, rpow_one]
      rw [e, ← rpow_add t0, show -1 + a + b + (1 - a - b) = 0 by ring, rpow_zero]
    rw [← ENNReal.ofReal_mul t0.le, ← ENNReal.ofReal_mul t0.le, ← ENNReal.ofReal_mul (by positivity),
      this, ENNReal.ofReal_one]
  calc g t = ENNReal.ofReal (t ^ (-1 + a + b)) * (ENNReal.ofReal (t ^ 2) * f t) := by rw [gt, ← c1, mul_assoc]
    _ = ENNReal.ofReal (t ^ (-1 + a + b)) * F t := by rw [ht]
    _ = (ENNReal.ofReal (t ^ (-1 + a + b)) * (ENNReal.ofReal t * (ENNReal.ofReal t *
          ENNReal.ofReal (t ^ (-1 - a - b))))) * Bq a b g g t := by rw [sc]; ring
    _ = Bq a b g g t := by rw [c2, one_mul]

end
end Smol1
