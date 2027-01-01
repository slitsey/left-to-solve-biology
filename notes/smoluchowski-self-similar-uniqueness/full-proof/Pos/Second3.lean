import Pos.Second1
/-! Boundary limits of the second-moment identity. -/
open MeasureTheory Set Filter Topology Real Bio.smoluchowski_self_similar_uniqueness
namespace Smol1.Sec
noncomputable section

lemma Ss_bd {j τ ρ C : ℝ} {T : ℝ → ℝ} (j0 : 0 < j) (j1 : j < 1) (cT : Continuous T)
    (bT : ∀ u, |T u| ≤ C * exp (ρ * u)) (τ0 : 0 ≤ τ) (hρ : ρ < 1) (hρ' : 0 < 1 - τ + ρ) :
    ∃ K, ∀ t, |Ss j τ T t| ≤ K * exp (ρ * t) ∧ |Lf (1 - τ) T t| ≤ K * exp (ρ * t) ∧
      |Gq j τ T t| ≤ K * exp (ρ * t) ^ 2 := by
  have C0 : 0 ≤ C := by have := (abs_nonneg _).trans (bT 0); simpa using this
  obtain ⟨δ, δ0, δ1, hδ⟩ : ∃ δ, 0 < δ ∧ δ ≤ 1 ∧ ρ ≤ 1 - δ :=
    ⟨min 1 (1 - ρ), lt_min one_pos (by linarith), min_le_left _ _, by linarith [min_le_right 1 (1 - ρ)]⟩
  set u : ℕ → ℝ := fun i => hc j (i + 1) / (i + 1) with hu
  have su : Summable u := hc_sum j0 j1
  have u0 : ∀ i, 0 ≤ u i := fun i => div_nonneg (hc_nonneg j0 j1 _) (by positivity)
  have U0 : 0 ≤ ∑' i, u i := tsum_nonneg u0
  set c := C / (1 - τ + ρ) with hcc
  have c0 : 0 ≤ c := div_nonneg C0 hρ'.le
  set m := C / δ with hm
  have m0 : 0 ≤ m := div_nonneg C0 δ0.le
  set U := ∑' i, u i with hU
  refine ⟨c + m * U + c ^ 2 + 3 * m ^ 2 * U, fun t => ?_⟩
  set e := exp (ρ * t) with he
  have e0 : 0 ≤ e := (exp_pos _).le
  have bL : |Lf (1 - τ) T t| ≤ c * e := by
    refine (L_bd cT bT hρ' t).trans (le_of_eq ?_); rw [hcc]; ring
  have bY : ∀ i : ℕ, |Rf (i + 1 + τ) T t| ≤ (m * e) / (i + 1) := fun i => by
    refine (fut_bd cT bT τ0 δ0 δ1 hδ i t).trans (le_of_eq ?_); rw [hm]; ring
  have i0 : ∀ i : ℕ, (0:ℝ) ≤ i := fun i => i.cast_nonneg
  have tl := fun i : ℕ => term_le j0 j1 i (bY i) zero_le_one (show (1:ℝ) ≤ 3 * (i + 1) by linarith [i0 i])
  have s1 : |∑' i : ℕ, hc j (i + 1) * Rf (i + 1 + τ) T t| ≤ m * e * U := by
    rw [← Real.norm_eq_abs]
    refine tsum_of_norm_bounded (su.hasSum.mul_left _) fun i => ?_
    rw [norm_mul, Real.norm_of_nonneg (hc_nonneg j0 j1 _), Real.norm_eq_abs]; exact (tl i).1
  have s2 : |∑' i : ℕ, hc j (i + 1) * Rf (i + 1 + τ) T t ^ 2| ≤ 3 * (m * e) ^ 2 * U := by
    rw [← Real.norm_eq_abs]
    refine tsum_of_norm_bounded (su.hasSum.mul_left _) fun i => ?_
    rw [Real.norm_of_nonneg (mul_nonneg (hc_nonneg j0 j1 _) (sq_nonneg _))]; simpa using (tl i).2
  have jL : |j * Lf (1 - τ) T t| ≤ c * e := by
    rw [abs_mul, abs_of_pos j0]; exact (mul_le_of_le_one_left (abs_nonneg _) j1.le).trans bL
  have jL2 : |j * Lf (1 - τ) T t ^ 2| ≤ (c * e) ^ 2 := by
    rw [abs_mul, abs_of_pos j0, abs_pow]
    exact (mul_le_of_le_one_left (by positivity) j1.le).trans (pow_le_pow_left₀ (abs_nonneg _) bL 2)
  have p1 : 0 ≤ m * U := mul_nonneg m0 U0
  have p2 : 0 ≤ 3 * m ^ 2 * U := mul_nonneg (by positivity) U0
  have p3 : 0 ≤ c ^ 2 := sq_nonneg _
  refine ⟨?_, ?_, ?_⟩
  · refine (abs_add_le _ _).trans ?_
    nlinarith [jL, s1, mul_nonneg p2 e0, mul_nonneg p3 e0]
  · refine bL.trans (mul_le_mul_of_nonneg_right ?_ e0); linarith
  · refine (abs_sub _ _).trans ?_
    nlinarith [jL2, s2, mul_nonneg c0 (sq_nonneg e), mul_nonneg p1 (sq_nonneg e)]

set_option maxHeartbeats 400000 in
/-- the boundary terms vanish on the right -/
lemma right_lim {a b c C t₁ h₁ θ₁ : ℝ} (hb : 0 < b) (hab : b < a) (hs : a + b < 1) (hn : 0.85 ≤ a)
    {P Q T X Z β Na Nb : ℝ → ℝ} (P0 : ∀ t, 0 < P t) (Q0 : ∀ t, 0 < Q t) (bP : ∀ t, P t ≤ C) (bQ : ∀ t, Q t ≤ C)
    (C0 : 0 ≤ C) (c0 : 0 < c) (lP : ∀ t, 0 ≤ t → c ≤ P t) (cT : Continuous T)
    (Tn : ∀ t, |T t| ≤ C * exp (-(1 - a) * t)) (hX : X = Rf 0 T) (hZ : Z = Rf (a - b) T) (β0 : ∀ t, 0 < β t)
    (bβ : ∀ t, t₁ ≤ t → β t ≤ exp (-(0.15 * t₁)) * exp ((0.15 - (a - b)) * t))
    (hNa : Na = fun t => Real.Gamma (2 - b) / ((1 - b ^ 2) * Real.Gamma (2 - a)) * (β t * (Q t / P t)))
    (hNb : Nb = fun t => 1 / (1 - b ^ 2) * β t) (h1 : 0 ≤ h₁) (θ0 : 0 ≤ θ₁) :
    Tendsto (fun t => h₁ * ((1 - a ^ 2) * Na t * Z t ^ 2)
      + θ₁ * (2 * (β t * ((1 - b ^ 2) * P t / Real.Gamma (2 - b)) * (X t - Z t) ^ 2))
      - (((1 - a ^ 2) * Na t - β t) * Z t ^ 2 + 2 * β t * X t * Z t)
      - (Na t * Gq a (a - b) T t + Nb t * Gq b 0 T t)) atTop (𝓝 0) := by
  have a1 : a < 1 := by linarith
  have b1 : b < 1 := by linarith
  have a0 : 0 < a := by linarith
  set d := a - b with hd
  have d0 : 0 < d := by linarith
  have d1 : d < 1 := by linarith
  have Ga : 0 < Real.Gamma (2 - a) := Real.Gamma_pos_of_pos (by linarith)
  have Gb : 0 < Real.Gamma (2 - b) := Real.Gamma_pos_of_pos (by linarith)
  set Ga' := Real.Gamma (2 - a) with hGa
  set Gb' := Real.Gamma (2 - b) with hGb
  have a2 : 0 < 1 - a ^ 2 := by nlinarith
  have b2 : 0 < 1 - b ^ 2 := by nlinarith
  set ka : ℝ := Gb' / ((1 - b ^ 2) * Ga') with hka
  set kb : ℝ := 1 / (1 - b ^ 2) with hkb
  have ka0 : 0 < ka := by positivity
  have kb0 : 0 < kb := by positivity
  set q : ℝ → ℝ := fun t => Q t / P t with hq
  set B : ℝ → ℝ := fun t => (1 - b ^ 2) * P t / Gb' with hB
  have q0' : ∀ t, 0 < q t := fun t => div_pos (Q0 t) (P0 t)
  have eNa : ∀ t, Na t = ka * (β t * q t) := fun t => congrFun hNa t
  have eNb : ∀ t, Nb t = kb * β t := fun t => congrFun hNb t
  set D1 : ℝ → ℝ := fun t => ((1 - a ^ 2) * Na t - β t) * Z t ^ 2 + 2 * β t * X t * Z t with hD1
  set D2 : ℝ → ℝ := fun t => (1 - a ^ 2) * Na t * Z t ^ 2 with hD2
  set D3 : ℝ → ℝ := fun t => 2 * (β t * B t * (X t - Z t) ^ 2) with hD3
  set GM : ℝ → ℝ := fun t => Na t * Gq a d T t + Nb t * Gq b 0 T t with hGM
  show Tendsto (fun t => h₁ * D2 t + θ₁ * D3 t - D1 t - GM t) atTop (𝓝 0)
  have ρn : -(1 - a) < 1 := by linarith
  obtain ⟨ka', hka'⟩ := Ss_bd (j := a) (τ := d) a0 a1 cT Tn d0.le ρn (by rw [hd]; linarith)
  obtain ⟨kb', hkb'⟩ := Ss_bd (j := b) (τ := 0) hb b1 cT Tn le_rfl ρn (by linarith)
  set kz := C / (d - -(1 - a)) with hkz
  set kx := C / (0 - -(1 - a)) with hkx
  set kβ := exp (-(0.15 * t₁)) with hkβ
  set kn := ka * (C / c) with hkn
  set kB := (1 - b ^ 2) * C / Gb' with hkB
  have kz0 : 0 ≤ kz := div_nonneg C0 (by linarith)
  have kx0 : 0 ≤ kx := div_nonneg C0 (by linarith)
  have kn0 : 0 ≤ kn := mul_nonneg ka0.le (div_nonneg C0 c0.le)
  have kB0 : 0 ≤ kB := div_nonneg (mul_nonneg b2.le C0) Gb.le
  set K := h₁ * ((1 - a ^ 2) * kn * kz ^ 2) + θ₁ * (2 * (kB * (kx + kz) ^ 2))
    + (((1 - a ^ 2) * kn + 1) * kz ^ 2 + 2 * kx * kz) + (kn * |ka'| + kb * |kb'|) with hK
  refine tend0 (K := K * kβ) (γ := 0.15 - d - 2 * (1 - a)) (l := atTop) ?_
    (tendsto_id.const_mul_atTop_of_neg (show 0.15 - d - 2 * (1 - a) < 0 by rw [hd]; linarith))
  filter_upwards [eventually_ge_atTop 0, eventually_ge_atTop t₁] with t t0 tt
  set e := exp (-(1 - a) * t) with he
  have e0 : 0 ≤ e := (exp_pos _).le
  have hβt : β t ≤ kβ * exp ((0.15 - d) * t) := bβ t tt
  have bZ : |Z t| ≤ kz * e := by
    rw [hZ]
    refine (R_bd cT Tn (i := d) (by linarith) t).trans (le_of_eq ?_); rw [hkz]; ring
  have bX : |X t| ≤ kx * e := by
    rw [hX]
    refine (R_bd cT Tn (i := 0) (by linarith) t).trans (le_of_eq ?_); rw [hkx]; ring
  have bNa0 : 0 ≤ Na t := by
    rw [eNa]; exact mul_nonneg ka0.le (mul_nonneg (β0 _).le (q0' _).le)
  have bNa : Na t ≤ kn * β t := by
    have h : q t ≤ C / c := div_le_div₀ C0 (bQ t) c0 (lP t t0)
    rw [eNa]
    calc ka * (β t * q t) ≤ ka * (β t * (C / c)) := by
          exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h (β0 _).le) ka0.le
      _ = kn * β t := by rw [hkn]; ring
  have bB0 : 0 ≤ B t := div_nonneg (mul_nonneg b2.le (P0 _).le) Gb.le
  have bB : B t ≤ kB := by
    rw [hkB]; exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (bP t) b2.le) Gb.le
  have hZ2 : Z t ^ 2 ≤ (kz * e) ^ 2 := by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) bZ 2
  have hXZ : (X t - Z t) ^ 2 ≤ ((kx + kz) * e) ^ 2 := by
    rw [← sq_abs, add_mul]
    exact pow_le_pow_left₀ (abs_nonneg _) ((abs_sub _ _).trans (add_le_add bX bZ)) 2
  have XZ : |X t * Z t| ≤ (kx * e) * (kz * e) := by
    rw [abs_mul]; exact mul_le_mul bX bZ (abs_nonneg _) (mul_nonneg kx0 e0)
  have bβ0 := (β0 t).le
  have t2 : |D2 t| ≤ ((1 - a ^ 2) * kn * kz ^ 2) * (β t * e ^ 2) := by
    show |(1 - a ^ 2) * Na t * Z t ^ 2| ≤ _
    rw [abs_of_nonneg (mul_nonneg (mul_nonneg a2.le bNa0) (sq_nonneg _))]
    calc (1 - a ^ 2) * Na t * Z t ^ 2 ≤ (1 - a ^ 2) * (kn * β t) * (kz * e) ^ 2 := by
          exact mul_le_mul (mul_le_mul_of_nonneg_left bNa a2.le) hZ2 (sq_nonneg _)
            (mul_nonneg a2.le (mul_nonneg kn0 bβ0))
      _ = _ := by ring
  have t3 : |D3 t| ≤ (2 * (kB * (kx + kz) ^ 2)) * (β t * e ^ 2) := by
    show |2 * (β t * B t * (X t - Z t) ^ 2)| ≤ _
    rw [abs_of_nonneg (mul_nonneg zero_le_two (mul_nonneg (mul_nonneg bβ0 bB0) (sq_nonneg _)))]
    calc 2 * (β t * B t * (X t - Z t) ^ 2) ≤ 2 * (β t * kB * ((kx + kz) * e) ^ 2) := by
          refine mul_le_mul_of_nonneg_left ?_ zero_le_two
          exact mul_le_mul (mul_le_mul_of_nonneg_left bB bβ0) hXZ (sq_nonneg _) (mul_nonneg bβ0 kB0)
      _ = _ := by ring
  have t1 : |D1 t| ≤ (((1 - a ^ 2) * kn + 1) * kz ^ 2 + 2 * kx * kz) * (β t * e ^ 2) := by
    show |((1 - a ^ 2) * Na t - β t) * Z t ^ 2 + 2 * β t * X t * Z t| ≤ _
    have h1 : |(1 - a ^ 2) * Na t - β t| ≤ ((1 - a ^ 2) * kn + 1) * β t := by
      refine (abs_sub _ _).trans ?_
      rw [abs_of_nonneg (mul_nonneg a2.le bNa0), abs_of_nonneg bβ0]
      have := mul_le_mul_of_nonneg_left bNa a2.le
      linarith
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_of_nonneg (sq_nonneg (Z t)), show 2 * β t * X t * Z t = (2 * β t) * (X t * Z t) by ring,
      abs_mul (2 * β t), abs_of_nonneg (mul_nonneg zero_le_two bβ0)]
    refine (add_le_add (mul_le_mul h1 hZ2 (sq_nonneg _) (mul_nonneg (add_nonneg (mul_nonneg a2.le kn0) zero_le_one) bβ0))
      (mul_le_mul_of_nonneg_left XZ (mul_nonneg zero_le_two bβ0))).trans (le_of_eq (by ring))
  have t4 : |GM t| ≤ (kn * |ka'| + kb * |kb'|) * (β t * e ^ 2) := by
    show |Na t * Gq a d T t + Nb t * Gq b 0 T t| ≤ _
    have ga : |Gq a d T t| ≤ |ka'| * e ^ 2 :=
      (hka' t).2.2.trans (mul_le_mul_of_nonneg_right (le_abs_self _) (sq_nonneg _))
    have gb : |Gq b 0 T t| ≤ |kb'| * e ^ 2 :=
      (hkb' t).2.2.trans (mul_le_mul_of_nonneg_right (le_abs_self _) (sq_nonneg _))
    have nb : 0 ≤ Nb t := by rw [eNb]; exact mul_nonneg kb0.le bβ0
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul, abs_of_nonneg bNa0, abs_of_nonneg nb]
    refine (add_le_add (mul_le_mul bNa ga (abs_nonneg _) (mul_nonneg kn0 bβ0))
      (mul_le_mul_of_nonneg_left gb nb)).trans (le_of_eq (by rw [eNb]; ring))
  have total : |h₁ * D2 t + θ₁ * D3 t - D1 t - GM t| ≤ K * (β t * e ^ 2) := by
    have u1' : |h₁ * D2 t| ≤ h₁ * ((1 - a ^ 2) * kn * kz ^ 2) * (β t * e ^ 2) := by
      rw [abs_mul, abs_of_nonneg h1, mul_assoc h₁]; exact mul_le_mul_of_nonneg_left t2 h1
    have u2' : |θ₁ * D3 t| ≤ θ₁ * (2 * (kB * (kx + kz) ^ 2)) * (β t * e ^ 2) := by
      rw [abs_mul, abs_of_nonneg θ0, mul_assoc θ₁]; exact mul_le_mul_of_nonneg_left t3 θ0
    refine (abs_sub _ _).trans ?_
    refine (add_le_add ((abs_sub _ _).trans (add_le_add (abs_add_le _ _) le_rfl)) le_rfl).trans ?_
    refine (add_le_add (add_le_add (add_le_add u1' u2') t1) t4).trans (le_of_eq ?_)
    rw [hK]; ring
  have K0 : 0 ≤ K := nonneg_of_mul_nonneg_left ((abs_nonneg _).trans total)
    (mul_pos (β0 t) (by positivity))
  refine total.trans ?_
  have e2 : exp ((0.15 - d - 2 * (1 - a)) * t) = exp ((0.15 - d) * t) * e ^ 2 := by
    rw [he, sq, ← exp_add, ← exp_add]; ring_nf
  rw [e2]
  calc K * (β t * e ^ 2) ≤ K * ((kβ * exp ((0.15 - d) * t)) * e ^ 2) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hβt (sq_nonneg _)) K0
    _ = _ := by ring

set_option maxHeartbeats 400000 in
/-- the boundary terms have a favourable sign on the left -/
lemma left_lim {a b C p₀ q₀ t₁ : ℝ} (hb : 0 < b) (hab : b < a) (hs : a + b < 1) (hn : 0.85 ≤ a)
    {P Q T X Z β Na Nb : ℝ → ℝ} (P0 : ∀ t, 0 < P t) (Q0 : ∀ t, 0 < Q t)
    (p00 : 0 < p₀) (q00 : 0 < q₀) (limP : Tendsto (fun t => exp (-((1 - b) * t)) * P t) atBot (𝓝 p₀))
    (limQ : Tendsto (fun t => exp (-((1 - a) * t)) * Q t) atBot (𝓝 q₀)) (C0 : 0 ≤ C) (cT : Continuous T)
    (bT1 : ∀ t, |T t| ≤ C * exp ((2 - b) * t)) (Tρ : ∀ t, |T t| ≤ C * exp ((1 + (a - b)) / 2 * t))
    (Tn : ∀ t, |T t| ≤ C * exp (-(1 - a) * t)) (hX : X = Rf 0 T) (hZ : Z = Rf (a - b) T)
    (eqn : ∀ t, T t = (1 - a ^ 2) * Q t / Real.Gamma (2 - a) * Z t
      + (1 - b ^ 2) * P t / Real.Gamma (2 - b) * X t
      + (Q t / Real.Gamma (2 - a) * Ss a (a - b) T t + P t / Real.Gamma (2 - b) * Ss b 0 T t))
    (β0 : ∀ t, 0 < β t) (βl : ∀ t ≤ t₁, β t = exp (-((a - b) * t)))
    (hNa : Na = fun t => Real.Gamma (2 - b) / ((1 - b ^ 2) * Real.Gamma (2 - a)) * (β t * (Q t / P t)))
    (hNb : Nb = fun t => 1 / (1 - b ^ 2) * β t) :
    ∃ (e : ℝ → ℝ) (e₀ : ℝ), e₀ ≤ 0 ∧ Tendsto e atBot (𝓝 e₀) ∧ ∀ᶠ t in atBot,
      (((1 - a ^ 2) * Na t - β t) * Z t ^ 2 + 2 * β t * X t * Z t)
        + (Na t * Gq a (a - b) T t + Nb t * Gq b 0 T t) ≤ e t := by
  have a1 : a < 1 := by linarith
  have b1 : b < 1 := by linarith
  have a0 : 0 < a := by linarith
  set d := a - b with hd
  have d0 : 0 < d := by linarith
  have d1 : d < 1 := by linarith
  have Ga : 0 < Real.Gamma (2 - a) := Real.Gamma_pos_of_pos (by linarith)
  have Gb : 0 < Real.Gamma (2 - b) := Real.Gamma_pos_of_pos (by linarith)
  set Ga' := Real.Gamma (2 - a) with hGa
  set Gb' := Real.Gamma (2 - b) with hGb
  have a2 : 0 < 1 - a ^ 2 := by nlinarith
  have b2 : 0 < 1 - b ^ 2 := by nlinarith
  set ka : ℝ := Gb' / ((1 - b ^ 2) * Ga') with hka
  set kb : ℝ := 1 / (1 - b ^ 2) with hkb
  have ka0 : 0 < ka := by positivity
  have kb0 : 0 < kb := by positivity
  set q : ℝ → ℝ := fun t => Q t / P t with hq
  set B : ℝ → ℝ := fun t => (1 - b ^ 2) * P t / Gb' with hB
  have q0' : ∀ t, 0 < q t := fun t => div_pos (Q0 t) (P0 t)
  have eNa : ∀ t, Na t = ka * (β t * q t) := fun t => congrFun hNa t
  have eNb : ∀ t, Nb t = kb * β t := fun t => congrFun hNb t
  set ρ := (1 + d) / 2 with hρ
  set A : ℝ → ℝ := fun t => (1 - a ^ 2) * Q t / Ga' with hA
  set S : ℝ → ℝ := fun t => Q t / Ga' * Ss a d T t + P t / Gb' * Ss b 0 T t with hS
  have Gq_le : ∀ (j τ : ℝ), 0 < j → j < 1 → ∀ t, Gq j τ T t ≤ j * Lf (1 - τ) T t ^ 2 := fun j τ j0 j1 t =>
    sub_le_self _ (tsum_nonneg fun i => mul_nonneg (hc_nonneg j0 j1 _) (sq_nonneg _))
  set D1 : ℝ → ℝ := fun t => ((1 - a ^ 2) * Na t - β t) * Z t ^ 2 + 2 * β t * X t * Z t with hD1
  set GM : ℝ → ℝ := fun t => Na t * Gq a d T t + Nb t * Gq b 0 T t with hGM
  show ∃ (e : ℝ → ℝ) (e₀ : ℝ), e₀ ≤ 0 ∧ Tendsto e atBot (𝓝 e₀) ∧ ∀ᶠ t in atBot, D1 t + GM t ≤ e t
  obtain ⟨ka', hka'⟩ := Ss_bd (j := a) (τ := d) a0 a1 cT Tρ d0.le (by rw [hρ]; linarith) (by rw [hρ]; linarith)
  obtain ⟨kb', hkb'⟩ := Ss_bd (j := b) (τ := 0) hb b1 cT Tρ le_rfl (by rw [hρ]; linarith) (by rw [hρ]; linarith)
  set x : ℝ → ℝ := fun t => (1 - a ^ 2) * Gb' / (Ga' * (1 - b ^ 2)) *
    ((exp (-((1 - a) * t)) * Q t) / (exp (-((1 - b) * t)) * P t)) with hx
  set x₀ := (1 - a ^ 2) * Gb' / (Ga' * (1 - b ^ 2)) * (q₀ / p₀) with hx₀
  have x00 : 0 < x₀ := by positivity
  have tx : Tendsto x atBot (𝓝 x₀) := (limQ.div limP p00.ne').const_mul _
  set F : ℝ → ℝ := fun t => exp (-(d * t)) * Z t with hF
  set Fm := ∫ u, exp (-(d * u)) * T u with hFm
  set Xm := ∫ u, exp (-(0 * u)) * T u with hXm
  have lim_int : ∀ i : ℝ, 0 ≤ i → i ≤ d → -(1 - a) < i →
      Tendsto (fun t => ∫ u in Ioi t, exp (-(i * u)) * T u) atBot (𝓝 (∫ u, exp (-(i * u)) * T u)) := by
    intro i i0 id' _
    have I1 : IntegrableOn (fun u => exp (-(i * u)) * T u) (Iic 0) := by
      have h := L_int (i := -i) cT bT1 (by linarith) 0
      simpa only [neg_mul] using h
    have I2 := R_int (i := i) cT Tn (by linarith) 0
    have h := (intervalIntegral_tendsto_integral_Iic 0 I1 tendsto_id).add
      (tendsto_const_nhds (x := ∫ u in Ioi 0, exp (-(i * u)) * T u) (f := atBot))
    rw [intervalIntegral.integral_Iic_add_Ioi I1 I2] at h
    refine h.congr' ((eventually_le_atBot 0).mono fun t ht => ?_)
    have I3 := R_int (i := i) cT Tn (by linarith) t
    show (∫ u in t..0, exp (-(i * u)) * T u) + _ = _
    rw [← intervalIntegral.integral_Ioi_sub_Ioi' I3 I2, sub_add_cancel]
  have tF : Tendsto F atBot (𝓝 Fm) := by
    refine (lim_int d d0.le le_rfl (by linarith)).congr fun t => ?_
    simp only [hF, hZ, Rf_rep]
    rw [← mul_assoc, ← exp_add, neg_add_cancel, exp_zero, one_mul]
  have tX : Tendsto X atBot (𝓝 Xm) := by
    refine (lim_int 0 le_rfl d0.le (by linarith)).congr fun t => ?_
    rw [hX, Rf_rep, zero_mul, exp_zero, one_mul]
  have evP : ∀ᶠ t in atBot, p₀ / 2 * exp ((1 - b) * t) ≤ P t := by
    filter_upwards [limP.eventually (eventually_ge_nhds (half_lt_self p00))] with t ht
    have h := mul_le_mul_of_nonneg_right ht (exp_pos ((1 - b) * t)).le
    rwa [mul_right_comm, ← exp_add, neg_add_cancel, exp_zero, one_mul] at h
  have evQ : ∀ᶠ t in atBot, Q t ≤ 2 * q₀ * exp ((1 - a) * t) := by
    filter_upwards [limQ.eventually (eventually_le_nhds (show q₀ < 2 * q₀ by linarith))] with t ht
    have h := mul_le_mul_of_nonneg_right ht (exp_pos ((1 - a) * t)).le
    rwa [mul_right_comm, ← exp_add, neg_add_cancel, exp_zero, one_mul] at h
  set kq := 2 * q₀ / (p₀ / 2) with hkq
  have kq0 : 0 ≤ kq := by positivity
  have evq : ∀ᶠ t in atBot, q t ≤ kq * exp (-(d * t)) := by
    filter_upwards [evP, evQ] with t hP hQ'
    show Q t / P t ≤ _
    refine (div_le_div₀ (by positivity) hQ' (by positivity) hP).trans (le_of_eq ?_)
    have e : exp (-(d * t)) = exp ((1 - a) * t) / exp ((1 - b) * t) := by rw [← exp_sub, hd]; ring_nf
    rw [e, hkq]; field_simp
  have tB : Tendsto (fun t => T t / B t) atBot (𝓝 0) := by
    refine tend0 (K := C / ((1 - b ^ 2) * (p₀ / 2) / Gb')) (γ := 1) ?_ (by simp only [one_mul]; exact tendsto_id)
    filter_upwards [evP] with t hP
    have hB0 : 0 < (1 - b ^ 2) * (p₀ / 2 * exp ((1 - b) * t)) / Gb' := by positivity
    have h2 : (1 - b ^ 2) * (p₀ / 2 * exp ((1 - b) * t)) / Gb' ≤ B t :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hP b2.le) Gb.le
    rw [abs_div, abs_of_pos (hB0.trans_le h2)]
    refine (div_le_div₀ (by positivity) (bT1 t) hB0 h2).trans (le_of_eq ?_)
    have e : exp ((2 - b) * t) = exp ((1 - b) * t) * exp (1 * t) := by rw [← exp_add]; ring_nf
    rw [e]; have := Gb.ne'; have := b2.ne'; have := p00.ne'; field_simp
  have tS : Tendsto (fun t => S t / B t) atBot (𝓝 0) := by
    have h1 : Tendsto (fun t => Gb' * q t / Ga' * Ss a d T t) atBot (𝓝 0) := by
      refine tend0 (K := Gb' * kq / Ga' * |ka'|) (γ := ρ - d) ?_
        (tendsto_id.const_mul_atBot (show 0 < ρ - d by rw [hρ]; linarith))
      filter_upwards [evq] with t hq'
      have hs : |Ss a d T t| ≤ |ka'| * exp (ρ * t) :=
        (hka' t).1.trans (mul_le_mul_of_nonneg_right (le_abs_self _) (exp_pos _).le)
      have n0 : 0 ≤ Gb' * q t / Ga' := div_nonneg (mul_nonneg Gb.le (q0' t).le) Ga.le
      rw [abs_mul, abs_of_nonneg n0]
      refine (mul_le_mul (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hq' Gb.le) Ga.le) hs
        (abs_nonneg _) (by positivity)).trans (le_of_eq ?_)
      have e : exp ((ρ - d) * t) = exp (-(d * t)) * exp (ρ * t) := by rw [← exp_add]; ring_nf
      rw [e]; ring
    have h2 : Tendsto (Ss b 0 T) atBot (𝓝 0) :=
      tend0 (K := kb') (γ := ρ) (.of_forall fun t => (hkb' t).1)
        (tendsto_id.const_mul_atBot (show 0 < ρ by rw [hρ]; linarith))
    have h := (h1.add h2).const_mul (1 / (1 - b ^ 2))
    rw [add_zero, mul_zero] at h
    refine h.congr fun t => ?_
    have := (P0 t).ne'; have := Ga.ne'; have := Gb.ne'; have := b2.ne'
    simp only [hS, hB, hq]; field_simp
  have xB : ∀ t, A t / B t = x t * exp (-(d * t)) := fun t => by
    have e : exp (-(d * t)) = exp (-((1 - b) * t)) / exp (-((1 - a) * t)) := by rw [← exp_sub, hd]; ring_nf
    have := (P0 t).ne'; have := Ga.ne'; have := Gb.ne'; have := b2.ne'
    have := (exp_pos (-((1 - a) * t))).ne'; have := (exp_pos (-((1 - b) * t))).ne'
    simp only [hA, hB, hx, e]; field_simp
  have XF : x₀ * Fm + Xm = 0 := by
    have h1 : Tendsto (fun t => T t / B t - S t / B t) atBot (𝓝 (x₀ * Fm + Xm)) := by
      refine ((tx.mul tF).add tX).congr fun t => ?_
      have B0 : B t ≠ 0 := (div_pos (mul_pos b2 (P0 t)) Gb).ne'
      have h : T t = A t * Z t + B t * X t + S t := by simp only [hA, hB, hS]; exact eqn t
      have h' : T t / B t - S t / B t = A t / B t * Z t + X t := by rw [h]; field_simp; ring
      rw [h', xB]; simp only [hF]; ring
    have h2 := tB.sub tS
    rw [sub_zero] at h2
    exact tendsto_nhds_unique h1 h2
  set La := Lf (1 - d) T with hLa
  set Lb := Lf (1 - 0) T with hLb
  set g : ℝ → ℝ := fun t => x t * F t ^ 2 - exp (d * t) * F t ^ 2 + 2 * X t * F t with hg
  set e2 : ℝ → ℝ := fun t => Na t * (a * La t ^ 2) + Nb t * (b * Lb t ^ 2) with he2
  have tg : Tendsto g atBot (𝓝 (x₀ * Fm ^ 2 - 0 * Fm ^ 2 + 2 * Xm * Fm)) := by
    have h0 : Tendsto (fun t => exp (d * t)) atBot (𝓝 0) :=
      tendsto_exp_atBot.comp (tendsto_id.const_mul_atBot d0)
    exact ((tx.mul (tF.pow 2)).sub (h0.mul (tF.pow 2))).add ((tX.const_mul 2).mul tF)
  have te2 : Tendsto e2 atBot (𝓝 0) := by
    refine tend0 (K := ka * kq * a * ka' ^ 2 + kb * b * kb' ^ 2) (γ := 2 * ρ - 2 * d) ?_
      (tendsto_id.const_mul_atBot (show 0 < 2 * ρ - 2 * d by rw [hρ]; linarith))
    filter_upwards [evq, eventually_le_atBot t₁, eventually_le_atBot 0] with t hq' ht t0
    have sqb : ∀ (L k : ℝ), |L| ≤ k * exp (ρ * t) → L ^ 2 ≤ k ^ 2 * exp (ρ * t) ^ 2 := fun L k h => by
      rw [← sq_abs, ← mul_pow]; exact pow_le_pow_left₀ (abs_nonneg _) h 2
    have la := sqb _ _ (hka' t).2.1
    have lb := sqb _ _ (hkb' t).2.1
    have na0 : 0 ≤ Na t := by
      rw [eNa]; exact mul_nonneg ka0.le (mul_nonneg (β0 _).le (q0' _).le)
    have nb0 : 0 ≤ Nb t := by rw [eNb]; exact mul_nonneg kb0.le (β0 _).le
    have na : Na t ≤ ka * (exp (-(d * t)) * (kq * exp (-(d * t)))) := by
      rw [eNa, βl t ht]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hq' (exp_pos _).le) ka0.le
    have nb : Nb t ≤ kb * (exp (-(d * t)) * exp (-(d * t))) := by
      rw [eNb, βl t ht]
      refine mul_le_mul_of_nonneg_left (le_mul_of_one_le_right (exp_pos _).le (one_le_exp ?_)) kb0.le
      have := mul_nonpos_of_nonneg_of_nonpos d0.le t0; linarith
    have h0 : 0 ≤ e2 t := add_nonneg (mul_nonneg na0 (mul_nonneg a0.le (sq_nonneg _)))
      (mul_nonneg nb0 (mul_nonneg hb.le (sq_nonneg _)))
    rw [abs_of_nonneg h0]
    refine (add_le_add (mul_le_mul na (mul_le_mul_of_nonneg_left la a0.le) (mul_nonneg a0.le (sq_nonneg _))
      (na0.trans na)) (mul_le_mul nb (mul_le_mul_of_nonneg_left lb hb.le) (mul_nonneg hb.le (sq_nonneg _))
      (nb0.trans nb))).trans (le_of_eq ?_)
    have e : exp ((2 * ρ - 2 * d) * t) = (exp (-(d * t)) * exp (-(d * t))) * exp (ρ * t) ^ 2 := by
      rw [sq, ← exp_add, ← exp_add, ← exp_add]; ring_nf
    rw [e]; ring
  refine ⟨fun t => g t + e2 t, -(x₀ * Fm ^ 2), neg_nonpos.2 (mul_nonneg x00.le (sq_nonneg _)), ?_, ?_⟩
  · have h := tg.add te2
    have e : x₀ * Fm ^ 2 - 0 * Fm ^ 2 + 2 * Xm * Fm + 0 = -(x₀ * Fm ^ 2) := by
      linear_combination (2 * Fm) * XF
    rwa [e] at h
  filter_upwards [eventually_le_atBot t₁] with t ht
  have eD : D1 t = g t := by
    have eZ : Z t = exp (d * t) * F t := by
      simp only [hF]; rw [← mul_assoc, ← exp_add, add_neg_cancel, exp_zero, one_mul]
    have eA : (1 - a ^ 2) * Na t = exp (-(d * t)) * (x t * exp (-(d * t))) := by
      rw [← xB, ← βl t ht, eNa]
      have := (P0 t).ne'; have := Ga.ne'; have := Gb.ne'; have := b2.ne'
      simp only [hka, hA, hB, hq]; field_simp
    have c : exp (-(d * t)) * exp (d * t) = 1 := by rw [← exp_add, neg_add_cancel, exp_zero]
    simp only [hD1, hg]
    rw [eA, βl t ht, eZ]
    linear_combination (x t * F t ^ 2 * (exp (-(d * t)) * exp (d * t) + 1) - exp (d * t) * F t ^ 2
      + 2 * X t * F t) * c
  have gl : GM t ≤ e2 t := by
    have na0 : 0 ≤ Na t := by
      rw [eNa]; exact mul_nonneg ka0.le (mul_nonneg (β0 _).le (q0' _).le)
    have nb0 : 0 ≤ Nb t := by rw [eNb]; exact mul_nonneg kb0.le (β0 _).le
    exact add_le_add (mul_le_mul_of_nonneg_left (Gq_le a d a0 a1 t) na0)
      (mul_le_mul_of_nonneg_left (Gq_le b 0 hb b1 t) nb0)
  rw [eD]; exact add_le_add le_rfl gl
end
end Smol1.Sec
