import Pos.S10b2
/-! S10, EXCURSION-ENTRY §2 (PAPER.md 6887-6950): the transfer along a visit, inequality (3). -/
open MeasureTheory Set Filter Topology Real Bio.smoluchowski_self_similar_uniqueness
namespace Smol1
noncomputable section

/-- once above `q₀` on a visit, `q` increases -/
lemma s10_up {a b : ℝ} {φ : ℝ → ℝ} (hb : 0 < b) (hab : b < a) (hs : a + b < 1) (p : Pr a b φ)
    (ha : 0.90 ≤ a) (ha' : a ≤ 0.93) {t₁ t r : ℝ} (hP : ∀ x ∈ Icc t₁ t, Pp a b (dens φ) x ≤ (1-a)/1.30)
    (r1 : t₁ ≤ r) (hr : b * (2.2:ℝ)^(1-a) / (a+b) ≤ Qp a b (dens φ) r) :
    MonotoneOn (Qp a b (dens φ)) (Icc r t) := by
  obtain ⟨q0, hq0⟩ : ∃ q0, q0 = b * (2.2:ℝ)^(1-a) / (a+b) := ⟨_, rfl⟩
  rw [← hq0] at hr
  have dq : ∀ x, HasDerivAt (Qp a b (dens φ)) (Qp a b (dens φ) x * (1 - a - sl b (dens φ) x)) x :=
    fun x => (PQ_deriv hb hab hs p x).2.1
  have cq : Continuous (Qp a b (dens φ)) := continuous_iff_continuousAt.2 fun x => (dq x).continuousAt
  have pos : ∀ x ∈ Icc t₁ t, q0 ≤ Qp a b (dens φ) x → 0 < Qp a b (dens φ) x * (1 - a - sl b (dens φ) x) := by
    intro x hx h
    have w := s10_wn hb hab hs p ha ha' x (hP x hx) (by rw [← hq0]; exact h)
    exact mul_pos (adm hb hab hs p x).Q0 (by linarith)
  have above : ∀ x ∈ Icc r t, q0 ≤ Qp a b (dens φ) x := by
    intro x hx
    by_contra c
    have c' := not_le.1 c
    set S : Set ℝ := Icc r x ∩ {y | q0 ≤ Qp a b (dens φ) y} with hS
    have Sne : S.Nonempty := ⟨r, left_mem_Icc.2 hx.1, hr⟩
    have Sbdd : BddAbove S := ⟨x, fun y hy => hy.1.2⟩
    have Scl : IsClosed S := isClosed_Icc.inter (isClosed_le continuous_const cq)
    have ym := Scl.csSup_mem Sne Sbdd
    obtain ⟨y, hy⟩ : ∃ y, y = sSup S := ⟨_, rfl⟩
    rw [← hy] at ym
    have yx : y < x := lt_of_le_of_ne ym.1.2 (fun e => by
      have := ym.2
      rw [e] at this
      exact c this)
    have yI : y ∈ Icc t₁ t := ⟨r1.trans ym.1.1, ym.1.2.trans hx.2⟩
    have d := pos y yI ym.2
    have sl' := (hasDerivAt_iff_tendsto_slope.1 (dq y)).mono_left (nhdsWithin_mono y (show Ioi y ⊆ {y}ᶜ from fun z (hz : y < z) => ne_of_gt hz))
    have ev := sl'.eventually (eventually_gt_nhds d)
    have ev2 : ∀ᶠ z in 𝓝[>] y, z < x := nhdsWithin_le_nhds (eventually_lt_nhds yx)
    obtain ⟨z, ⟨z1, z2⟩, z3⟩ := ((ev.and ev2).and self_mem_nhdsWithin).exists
    have z3' : y < z := z3
    rw [slope_def_field] at z1
    have := (div_pos_iff_of_pos_right (sub_pos.2 z3')).1 z1
    have zS : z ∈ S := ⟨⟨ym.1.1.trans z3'.le, z2.le⟩, by
      have h2 := ym.2
      simp only [mem_setOf_eq] at h2 ⊢
      linarith⟩
    have := le_csSup Sbdd zS
    linarith
  refine monotoneOn_of_deriv_nonneg (convex_Icc _ _) cq.continuousOn
    (fun x _ => (dq x).differentiableAt.differentiableWithinAt) fun x hx => ?_
  have hx' := interior_subset hx
  rw [(dq x).deriv]
  exact (pos x ⟨r1.trans hx'.1, hx'.2⟩ (above x hx')).le

/-- `Z > 0` on the whole visit -/
lemma s10_Zpos {a b : ℝ} {φ : ℝ → ℝ} (hb : 0 < b) (hab : b < a) (hs : a + b < 1) (p : Pr a b φ)
    (ha : 0.90 ≤ a) (ha' : a ≤ 0.93) {t₁ t : ℝ} (hP : ∀ x ∈ Icc t₁ t, Pp a b (dens φ) x ≤ (1-a)/1.30)
    (Z1 : 0 < ps_Z a b (dens φ) t₁) : ∀ x ∈ Icc t₁ t, 0 < ps_Z a b (dens φ) x := by
  intro x hx
  by_contra c
  have c' := not_lt.1 c
  have P12 : ∀ y ∈ Icc t₁ t, Pp a b (dens φ) y ≤ 0.12 := fun y hy => by
    have := hP y hy
    rw [s10_p] at this
    linarith
  have D : ∀ y ∈ Icc t₁ t, ∃ d, HasDerivAt (ps_Z a b (dens φ)) d y ∧
      (-b + ps_Tq a (Qp a b (dens φ) y) * (1 - sl b (dens φ) y)) * ps_Z a b (dens φ) y
        + 0.06 * ps_Tq a (Qp a b (dens φ) y) * Pp a b (dens φ) y * sl b (dens φ) y ≤ d := fun y hy =>
    ps_comp hb hab hs p y (by linarith) (by linarith) (by linarith) (P12 y hy)
  have dZ : ∀ y, DifferentiableAt ℝ (ps_Z a b (dens φ)) y → ContinuousAt (ps_Z a b (dens φ)) y :=
    fun y h => h.continuousAt
  have cZ : ContinuousOn (fun y => -ps_Z a b (dens φ) y) (Icc t₁ x) := by
    intro y hy
    obtain ⟨d, hd, _⟩ := D y ⟨hy.1, hy.2.trans hx.2⟩
    exact hd.continuousAt.neg.continuousWithinAt
  obtain ⟨τ, τI, τ0, τle⟩ : ∃ τ ∈ Icc t₁ x, -ps_Z a b (dens φ) τ = 0 ∧ ∀ r ∈ Icc t₁ τ, -ps_Z a b (dens φ) r ≤ 0 := by
    have cf : ContinuousOn (fun y => -ps_Z a b (dens φ) y) (Icc t₁ x) := cZ
    set S : Set ℝ := Icc t₁ x ∩ (fun y => -ps_Z a b (dens φ) y) ⁻¹' Ici 0 with hS
    have Sne : S.Nonempty := ⟨x, right_mem_Icc.2 hx.1, by simpa using c'⟩
    have Sbdd : BddBelow S := ⟨t₁, fun y hy => hy.1.1⟩
    have Scl : IsClosed S := cf.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici
    have m := Scl.csInf_mem Sne Sbdd
    obtain ⟨τ, hτ⟩ : ∃ τ, τ = sInf S := ⟨_, rfl⟩
    rw [← hτ] at m
    have below : ∀ r ∈ Icc t₁ τ, r < τ → -ps_Z a b (dens φ) r < 0 := by
      intro r hr rτ
      by_contra e
      have : r ∈ S := ⟨⟨hr.1, hr.2.trans m.1.2⟩, not_lt.1 e⟩
      have := csInf_le Sbdd this
      linarith
    have m2 : 0 ≤ -ps_Z a b (dens φ) τ := m.2
    have e0 : -ps_Z a b (dens φ) τ = 0 := by
      refine le_antisymm ?_ m2
      by_contra e
      have e' := not_le.1 e
      obtain ⟨y, hy, y0⟩ := intermediate_value_Icc m.1.1 (cf.mono (Icc_subset_Icc le_rfl m.1.2))
        (show (0:ℝ) ∈ Icc (-ps_Z a b (dens φ) t₁) (-ps_Z a b (dens φ) τ) from ⟨by linarith, e'.le⟩)
      have y0' : -ps_Z a b (dens φ) y = 0 := y0
      rcases lt_or_eq_of_le hy.2 with h | h
      · have := below y hy h; linarith
      · rw [h] at y0'; linarith
    refine ⟨τ, m.1, e0, fun r hr => ?_⟩
    rcases lt_or_eq_of_le hr.2 with h | h
    · exact (below r hr h).le
    · rw [h, e0]
  have sub : ∀ y ∈ Icc t₁ τ, y ∈ Icc t₁ t := fun y hy => ⟨hy.1, hy.2.trans (τI.2.trans hx.2)⟩
  have dg : ∀ y ∈ Icc t₁ τ, ∃ d, HasDerivAt (fun z => ps_Z a b (dens φ) z * exp (b*z)) d y ∧ 0 ≤ d := by
    intro y hy
    obtain ⟨d, hd, le⟩ := D y (sub y hy)
    have H := adm hb hab hs p y
    have e := ((hasDerivAt_id y).const_mul b).exp
    refine ⟨_, hd.mul e, ?_⟩
    simp only [id_eq, mul_one]
    have Z0 : 0 ≤ ps_Z a b (dens φ) y := by have := τle y hy; linarith
    have q5 := s10_q5 hb hab hs p ha y
    have C1 := (s10_C2 (n := 1-a) (by linarith) (by linarith)).1
    have T0 : 0 ≤ ps_Tq a (Qp a b (dens φ) y) := div_nonneg H.Q0.le (by linarith)
    have l0 : 0 ≤ 1 - sl b (dens φ) y := by have := H.u1; have := H.wu; linarith
    have h1 := mul_nonneg (mul_nonneg T0 l0) Z0
    have h2 := mul_nonneg (mul_nonneg (mul_nonneg (show (0:ℝ) ≤ 0.06 by norm_num) T0) H.P0.le) H.w0.le
    have k : 0 ≤ d + ps_Z a b (dens φ) y * b := by linarith only [le, h1, h2]
    have := mul_nonneg k (exp_pos (b*y)).le
    linear_combination this
  have mono : MonotoneOn (fun z => ps_Z a b (dens φ) z * exp (b*z)) (Icc t₁ τ) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc _ _) ?_ ?_ ?_
    · intro y hy
      obtain ⟨d, hd, _⟩ := dg y hy
      exact hd.continuousAt.continuousWithinAt
    · intro y hy
      obtain ⟨d, hd, _⟩ := dg y (interior_subset hy)
      exact hd.differentiableAt.differentiableWithinAt
    · intro y hy
      obtain ⟨d, hd, d0⟩ := dg y (interior_subset hy)
      rw [hd.deriv]; exact d0
  have := mono (left_mem_Icc.2 τI.1) (right_mem_Icc.2 τI.1) τI.1
  have Zτ : ps_Z a b (dens φ) τ = 0 := by linarith
  simp only [Zτ, zero_mul] at this
  have := mul_pos Z1 (exp_pos (b*t₁))
  linarith

/-- the right side of (3) -/
def s10_Z3 (n b : ℝ) : ℝ := s10_Y n b / 1.14 * exp (-0.012 - (s10_X n b + b * log (1.56 * (2.2:ℝ)^n)) / n)

lemma s10_f1 {n b : ℝ} (n0 : 0.07 ≤ n) (n1 : n ≤ 0.10) (b0 : 0 < b) (bn : b < n) :
    s10_Y n b / n * exp (-(s10_X n b / n)) ≤ 0.033 := by
  have n00 : 0 < n := by linarith
  obtain ⟨X5, YX, _, Y0⟩ := s10_XY n0 n1 b0 bn
  obtain ⟨x, hx⟩ : ∃ x, x = s10_X n b / n := ⟨_, rfl⟩
  rw [← hx]
  have x5 : 5.09 ≤ x := by rw [hx, le_div_iff₀ n00]; exact X5
  have y1 : s10_Y n b / n ≤ 1.04 * x := by
    rw [hx, ← mul_div_assoc]; exact div_le_div_of_nonneg_right YX n00.le
  have m : x * exp (-x) ≤ 5.09 * exp (-5.09) := by
    have e : x * exp (-x) = exp (-5.09) * (x * exp (-(x - 5.09))) := by
      rw [show -x = -5.09 + -(x - 5.09) by ring, exp_add]; ring
    rw [e, mul_comm 5.09]
    refine mul_le_mul_of_nonneg_left ?_ (exp_pos _).le
    have h := add_one_le_exp (x - 5.09)
    rw [exp_neg, ← div_eq_mul_inv, div_le_iff₀ (exp_pos _)]
    have := mul_le_mul_of_nonneg_left h (show (0:ℝ) ≤ 5.09 by norm_num)
    linarith only [this, x5]
  have := mul_le_mul_of_nonneg_right y1 (exp_pos (-x)).le
  linarith only [this, m, s10_ze]

lemma s10_Z3_le {n b : ℝ} (n0 : 0.07 ≤ n) (n1 : n ≤ 0.10) (b0 : 0 < b) (bn : b < n) :
    1.14 * s10_Z3 n b ≤ 0.033 * n := by
  have n00 : 0 < n := by linarith
  have C1 := (s10_C2 n0 n1).1
  have Y0 := (s10_XY n0 n1 b0 bn).2.2.2
  have f := s10_f1 n0 n1 b0 bn
  have l0 : 0 ≤ b * log (1.56 * (2.2:ℝ)^n) / n :=
    div_nonneg (mul_nonneg b0.le (log_nonneg (by linarith only [C1]))) n00.le
  have e : exp (-0.012 - (s10_X n b + b * log (1.56 * (2.2:ℝ)^n)) / n) ≤ exp (-(s10_X n b / n)) := by
    rw [exp_le_exp, add_div]; linarith only [l0]
  have m := mul_le_mul_of_nonneg_left e Y0.le
  have e2 : s10_Y n b * exp (-(s10_X n b / n)) = n * (s10_Y n b / n * exp (-(s10_X n b / n))) := by
    rw [← mul_assoc, mul_div_cancel₀ _ n00.ne']
  have f2 := mul_le_mul_of_nonneg_left f n00.le
  unfold s10_Z3
  have e3 : ∀ x : ℝ, 1.14 * (s10_Y n b / 1.14 * x) = s10_Y n b * x := fun x => by ring
  rw [e3]
  linarith only [m, e2, f2]

/-- the barrier function gives (3) -/
lemma s10_of_B {n b Z F : ℝ} (n0 : 0.07 ≤ n) (n1 : n ≤ 0.10) (b0 : 0 < b) (bn : b < n) (Z0 : 0 < Z) (F0 : 0 < F)
    (hF : F ≤ b * (2.2:ℝ)^n)
    (h : n * (1.14 * Z / n - 1 - log (1.14 * Z / n)) - b * log F + F / (2.2:ℝ)^n ≤ s10_B n b) :
    s10_Z3 n b ≤ Z := by
  have n00 : 0 < n := by linarith
  have C1 := (s10_C2 n0 n1).1
  have Y0 := (s10_XY n0 n1 b0 bn).2.2.2
  obtain ⟨C, hC⟩ : ∃ C, C = (2.2:ℝ)^n := ⟨_, rfl⟩
  rw [← hC] at hF h C1
  have C0 : 0 < C := by linarith
  have bC : 0 < b * C := mul_pos b0 C0
  obtain ⟨z, hz⟩ : ∃ z, z = 1.14 * Z / n := ⟨_, rfl⟩
  rw [← hz] at h
  have z0 : 0 < z := by rw [hz]; positivity
  -- `φ` decreases up to `bC`
  have phi : b - b * log (b*C) ≤ -(b * log F) + F/C := by
    have l := log_le_sub_one_of_pos (div_pos F0 bC)
    rw [log_div F0.ne' bC.ne'] at l
    have m := mul_le_mul_of_nonneg_left l b0.le
    have e : b * (F/(b*C) - 1) = F/C - b := by
      rw [mul_sub, mul_one, ← mul_div_assoc, mul_div_mul_left _ _ b0.ne']
    rw [e] at m
    linarith only [m]
  have e1 : log (1.56 * C) = log (1.56/b) + log (b*C) := by
    rw [← log_mul (div_pos (by norm_num) b0).ne' bC.ne']; congr 1; rw [← mul_assoc, div_mul_cancel₀ _ b0.ne']
  have key : log (s10_Y n b / n) - 0.012 - (s10_X n b + b * log (1.56 * C)) / n ≤ log z := by
    refine le_of_mul_le_mul_left ?_ n00
    have e3 : n * (log (s10_Y n b / n) - 0.012 - (s10_X n b + b * log (1.56 * C)) / n)
        = n * log (s10_Y n b / n) - 0.012*n - s10_X n b - b * log (1.56*C) := by
      rw [mul_sub, mul_sub, mul_div_cancel₀ _ n00.ne']; ring
    rw [e3, e1]
    unfold s10_B at h
    have := mul_nonneg n00.le z0.le
    linarith only [h, phi, this]
  have ez := exp_le_exp.2 key
  rw [exp_log z0] at ez
  have e4 : exp (log (s10_Y n b / n) - 0.012 - (s10_X n b + b * log (1.56 * C)) / n)
      = s10_Y n b / n * exp (-0.012 - (s10_X n b + b * log (1.56 * C)) / n) := by
    rw [show log (s10_Y n b / n) - 0.012 - (s10_X n b + b * log (1.56 * C)) / n
        = log (s10_Y n b / n) + (-0.012 - (s10_X n b + b * log (1.56 * C)) / n) by ring,
      exp_add, exp_log (div_pos Y0 n00)]
  rw [e4] at ez
  have eZ : Z = n * z / 1.14 := by
    rw [hz, mul_div_cancel₀ _ n00.ne']; ring
  have m := mul_le_mul_of_nonneg_left ez n00.le
  have e5 : n * (s10_Y n b / n * exp (-0.012 - (s10_X n b + b * log (1.56 * C)) / n))
      = 1.14 * s10_Z3 n b := by
    unfold s10_Z3; rw [← hC, ← mul_assoc, mul_div_cancel₀ _ n00.ne']; ring
  rw [e5] at m
  rw [eZ, le_div_iff₀ (by norm_num)]
  linarith only [m]

set_option maxHeartbeats 400000 in
/-- at the arrival: `z ≥ .772`, and the barrier starts below its level -/
lemma s10_init {a b : ℝ} {φ : ℝ → ℝ} (hb : 0 < b) (hab : b < a) (hs : a + b < 1) (p : Pr a b φ)
    (ha : 0.90 ≤ a) (ha' : a ≤ 0.93) (t : ℝ) (hP : Pp a b (dens φ) t = (1-a)/1.30)
    (hg : 1 - sl a (dens φ) t ≤ b)
    (hq : Qp a b (dens φ) t < b * (2.2:ℝ)^(1-a) / (a+b))
    (hfall : Qp a b (dens φ) t * (1 - sl b (dens φ) t) < b / 1.56 →
      -(b * log (Qp a b (dens φ) t * (1 - sl b (dens φ) t))) + 1.56 * (Qp a b (dens φ) t * (1 - sl b (dens φ) t))
        ≤ s10_X (1-a) b - (1-a) - (1-a) * log (s10_Y (1-a) b / (1-a)) + b * (1 + log (1.56/b))) :
    0.772 * (1-a) ≤ 1.14 * ps_Z a b (dens φ) t ∧
    (Qp a b (dens φ) t * (1 - sl b (dens φ) t) ≤ b * (2.2:ℝ)^(1-a) →
      (1-a) * (1.14 * ps_Z a b (dens φ) t / (1-a) - 1 - log (1.14 * ps_Z a b (dens φ) t / (1-a)))
        - b * log (Qp a b (dens φ) t * (1 - sl b (dens φ) t))
        + Qp a b (dens φ) t * (1 - sl b (dens φ) t) / (2.2:ℝ)^(1-a) ≤ s10_B (1-a) b) := by
  have H := adm hb hab hs p t
  have a0 : 0 < a := hb.trans hab
  obtain ⟨C1, C2⟩ := s10_C2 (n := 1-a) (by linarith) (by linarith)
  obtain ⟨T0, eT, T9, D1, D2, q9⟩ := s10_low1 hb hab hs p ha ha' t hq.le
  have w0 : 0 < sl b (dens φ) t := H.w0
  have wu : sl b (dens φ) t ≤ sl a (dens φ) t := H.wu
  have u1 : sl a (dens φ) t < 1 := H.u1
  have q0 : 0 < Qp a b (dens φ) t := H.Q0
  have P0 : 0 < Pp a b (dens φ) t := H.P0
  have P13 : Pp a b (dens φ) t ≤ 1/13 := by rw [hP, s10_p]; linarith
  have hw9 := s10_wle9 hb hab hs p ha t (by linarith)
  have gF := ps_gF hb hab hs p t
  have eZ : ps_Z a b (dens φ) t = Pp a b (dens φ) t * (sl a (dens φ) t
      - (1.35 + 0.60 * ps_Tq a (Qp a b (dens φ) t)) * ps_Tq a (Qp a b (dens φ) t) * sl b (dens φ) t) := rfl
  obtain ⟨n, hn⟩ : ∃ n, n = 1 - a := ⟨_, rfl⟩
  obtain ⟨u, hu⟩ : ∃ u, u = sl a (dens φ) t := ⟨_, rfl⟩
  obtain ⟨w, hw⟩ : ∃ w, w = sl b (dens φ) t := ⟨_, rfl⟩
  obtain ⟨P, hPP⟩ : ∃ P, P = Pp a b (dens φ) t := ⟨_, rfl⟩
  obtain ⟨q, hqq⟩ : ∃ q, q = Qp a b (dens φ) t := ⟨_, rfl⟩
  obtain ⟨C, hC⟩ : ∃ C, C = (2.2:ℝ)^(1-a) := ⟨_, rfl⟩
  obtain ⟨T, hT⟩ : ∃ T, T = ps_Tq a (Qp a b (dens φ) t) := ⟨_, rfl⟩
  obtain ⟨D, hD⟩ : ∃ D, D = (1.35 + 0.60 * T) * T := ⟨_, rfl⟩
  obtain ⟨Z, hZ⟩ : ∃ Z, Z = ps_Z a b (dens φ) t := ⟨_, rfl⟩
  have eZ' : Z = P * (u - D * w) := by rw [hZ, eZ, hD, hT, hu, hw, hPP]
  have n0 : 0.07 ≤ n := by linarith
  have n1 : n ≤ 0.10 := by linarith
  have bn : b < n := by linarith
  have eP : P = n * (10/13) := by rw [hPP, hP, s10_p, hn]
  have gF' : 0 < P^(n/(1-b)) - (1 - n/(1-b)) * q →
      (1 - u) / (1 - w) / q ≤ 1 / (P^(n/(1-b)) - (1 - n/(1-b)) * q) := by
    rw [hu, hw, hPP, hqq, hn]; exact gF
  have eT' : T = q / (C - q) := by rw [hT, hqq, hC]; exact eT
  rw [← hw] at w0 wu hw9 hfall
  rw [← hu] at wu u1 hg
  rw [← hPP] at P0 P13 hw9
  rw [← hqq] at q0 q9 hw9 hfall
  rw [← hC] at C1 C2
  rw [← hT] at T0 T9 D1 D2
  rw [← hD] at D1 D2
  rw [← hn] at hfall
  rw [← hZ, ← hw, ← hqq, ← hC, ← hn]
  have D0 : 0 ≤ D := by rw [hD]; exact mul_nonneg (by linarith) T0
  -- `q^{8/9}` bounds give `D w`
  have Dw : ∀ x y : ℝ, 0 ≤ y → q ≤ x → x ≤ 0.109 → x^8 ≤ y^9 → D * w ≤ 1.42 * y / (13 * (1.056 - x)) := by
    intro x y y0 qx x9 h
    have q89 := s10_q89 (y := y) q0 qx y0 h
    have h1 := mul_le_mul D1 (hw9.trans (mul_le_mul_of_nonneg_right P13 (rpow_nonneg q0.le _))) w0.le
      (mul_nonneg (by norm_num) T0)
    have h2 : T * q^(-(1/9:ℝ)) ≤ y / (1.056 - x) := by
      rw [eT', div_mul_eq_mul_div, div_le_div_iff₀ (by linarith) (by linarith)]
      have := mul_le_mul q89 (show 1.056 - x ≤ C - q by linarith) (by linarith) y0
      linarith only [this]
    have e : 1.42 * y / (13 * (1.056 - x)) = 1.42 * (1/13) * (y / (1.056 - x)) := by
      simp only [div_eq_mul_inv, mul_inv]; ring
    rw [e]
    linarith only [h1, h2]
  have Zlow : ∀ e d : ℝ, 1 - u ≤ e → D * w ≤ d → n * (10/13) * (1 - e - d) ≤ Z := by
    intro e d he hd
    rw [eZ', eP]
    exact mul_le_mul_of_nonneg_left (by linarith) (mul_nonneg (by linarith only [n0]) (by norm_num))
  have Dw0 := Dw 0.109 0.140 (by norm_num) q9 le_rfl (by norm_num)
  have D17 : D * w ≤ 0.017 := Dw0.trans (by norm_num)
  have Z883 := Zlow b 0.017 hg D17
  have z772 : 0.772 * n ≤ 1.14 * Z := by
    have := mul_le_mul_of_nonneg_left (show 0.883 ≤ 1 - b - 0.017 by linarith) (show 0 ≤ n * (10/13) from mul_nonneg (by linarith only [n0]) (by norm_num))
    linarith only [this, Z883, n0]
  refine ⟨z772, fun hF => ?_⟩
  have n00 : 0 < n := by linarith
  obtain ⟨z, hz⟩ : ∃ z, z = 1.14 * Z / n := ⟨_, rfl⟩
  rw [← hz]
  have z7 : 0.772 ≤ z := by rw [hz, le_div_iff₀ n00]; exact z772
  have z1 : z < 1 := by
    rw [hz, div_lt_one n00]
    have : Z ≤ P * 1 := by
      rw [eZ']
      have := mul_nonneg D0 w0.le
      exact mul_le_mul_of_nonneg_left (by linarith) P0.le
    rw [eP] at this
    linarith only [this, n00]
  have z0 : 0 < z := by linarith
  -- `A` decreases on `(0,1]`
  have Adec : ∀ y : ℝ, 0 < y → y ≤ z → z - 1 - log z ≤ y - 1 - log y := by
    intro y y0 yz
    have l := log_le_sub_one_of_pos (div_pos y0 z0)
    rw [log_div y0.ne' z0.ne'] at l
    have h : y/z - 1 ≤ y - z := by
      have e : y/z - 1 = (y - z)/z := by rw [sub_div, div_self z0.ne']
      rw [e, div_le_iff₀ z0]
      nlinarith only [mul_nonneg (show 0 ≤ z - y by linarith) (show 0 ≤ 1 - z by linarith)]
    linarith only [l, h]
  have A35 : z - 1 - log z ≤ 0.035 := by
    refine (Adec 0.772 (by norm_num) z7).trans ?_
    have t1 : log (1/0.772) ≤ 0.2588 := (s10_log (y := 1/0.772) (by norm_num)).2.trans (by norm_num)
    rw [one_div, log_inv] at t1
    linarith only [t1]
  obtain ⟨F, hFF⟩ : ∃ F, F = q*(1-w) := ⟨_, rfl⟩
  rw [← hFF] at hF hfall ⊢
  have l0 : 0 < 1 - w := by linarith
  have F0 : 0 < F := by rw [hFF]; exact mul_pos q0 l0
  obtain ⟨X5, YX, M0, Y0⟩ := s10_XY n0 n1 hb bn
  have C0 : 0 < C := by linarith
  have iC : F/C ≤ F/1.056 := div_le_div_of_nonneg_left F0.le (by norm_num) C1
  have Hn : 0.035 * n ≤ s10_X n b - n - n * log (s10_Y n b / n) := by
    obtain ⟨x, hx⟩ : ∃ x, x = s10_X n b / n := ⟨_, rfl⟩
    have x5 : 5.09 ≤ x := by rw [hx, le_div_iff₀ n00]; exact X5
    have y1 : s10_Y n b / n ≤ 1.04 * x := by
      rw [hx, ← mul_div_assoc]; exact div_le_div_of_nonneg_right YX n00.le
    have eX : s10_X n b = n * x := by rw [hx, mul_div_cancel₀ _ n00.ne']
    have l1 := log_le_log (div_pos Y0 n00) y1
    have l2 : log (1.04 * x) ≤ x - 1.035 := by
      have x0 : 0 < x := by linarith only [x5]
      have h := log_le_sub_one_of_pos (div_pos x0 (by norm_num : (0:ℝ) < 5.09))
      rw [log_div x0.ne' (by norm_num : (5.09:ℝ) ≠ 0), show x/5.09 = x*(100/509) by ring] at h
      rw [log_mul (by norm_num : (1.04:ℝ) ≠ 0) x0.ne']
      have h1 : log (5.09/4) ≤ 0.2411 := (s10_log (y := 5.09/4) (by norm_num)).2.trans (by norm_num)
      rw [log_div (by norm_num : (5.09:ℝ) ≠ 0) (by norm_num : (4:ℝ) ≠ 0)] at h1
      have h4 : log (4:ℝ) = 2 * log 2 := by
        rw [show (4:ℝ) = 2^(2:ℕ) by norm_num, log_pow]; norm_num
      have h2 := log_le_sub_one_of_pos (show (0:ℝ) < 1.04 by norm_num)
      linarith only [h, h1, h2, h4, log_two_lt_d9, x5]
    have := mul_le_mul_of_nonneg_left (l1.trans l2) n00.le
    rw [eX]
    linarith only [this]
  unfold s10_B
  rcases lt_or_ge F (b/1.56) with h | h
  · have f := hfall h
    have key : n * (z - 1 - log z) ≤ 0.012 * n + (1.56 - 1/1.056) * F := by
      rcases le_or_gt F 0.009 with h9 | h9
      · have q116 : q ≤ 0.0116 := by
          by_contra c
          have c' := not_le.1 c
          have q89 : q * q^(-(1/9:ℝ)) ≤ 0.01905 + 1.46 * (q - 0.0116) := by
            have e : q * q^(-(1/9:ℝ)) = q^(8/9:ℝ) := by
              conv_lhs => lhs; rw [← rpow_one q]
              rw [← rpow_add q0]; norm_num
            rw [e]
            have t := ad_tan_le (y := q) (c := 0.0116) (r := 8/9) q0 (by norm_num) (by norm_num) (by norm_num)
            have c9 : (0.0116:ℝ)^(8/9:ℝ) ≤ 0.01905 := by
              rw [show (8/9:ℝ) = ((8:ℕ):ℝ)/((9:ℕ):ℝ) by norm_num]
              exact s10_rpow_le (by norm_num) le_rfl (by norm_num) 8 9 (by norm_num) (by norm_num) (by norm_num)
            have hq1 : 0 ≤ q/0.0116 - 1 := by
              rw [sub_nonneg, le_div_iff₀ (by norm_num)]; linarith only [c']
            have m := mul_le_mul_of_nonneg_right c9 (show 0 ≤ 1 + 8/9*(q/0.0116 - 1) by linarith only [hq1])
            refine (t.trans m).trans ?_
            have e2 : 0.01905 * (1 + 8/9*(q/0.0116 - 1)) = 0.01905 + (0.01905*(8/9)/0.0116) * (q - 0.0116) := by ring
            rw [e2]
            have e3 : (0.01905*(8/9)/0.0116 : ℝ) ≤ 1.46 := by norm_num
            exact add_le_add le_rfl (mul_le_mul_of_nonneg_right e3 (show 0 ≤ q - 0.0116 by linarith))
          have qw : q * w ≤ (1/13) * (q * q^(-(1/9:ℝ))) := by
            have := mul_le_mul_of_nonneg_left (hw9.trans (mul_le_mul_of_nonneg_right P13 (rpow_nonneg q0.le _))) q0.le
            linarith only [this]
          have eF : F = q - q*w := by rw [hFF]; ring
          linarith only [eF, qw, q89, h9, c']
        have r0 : 0 < n/(1-b) := div_pos n00 (by linarith)
        have Pr : 0.751 ≤ P^(n/(1-b)) := by
          have r1 : n/(1-b) ≤ n/(1-n) := div_le_div_of_nonneg_left n00.le (by linarith) (by linarith)
          have P1 : P ≤ 1 := by linarith
          refine le_trans ?_ (rpow_le_rpow_of_exponent_ge P0 P1 r1)
          rw [rpow_def_of_pos P0]
          refine s10_le_exp (by norm_num) ?_
          -- `(n/(1-n)) log(1.3/n)` is largest at `n = .10`
          have l13 : log (13:ℝ) ≤ 2.565 := by
            have e : log 13 = 3 * log 2 + log (13/8) := by
              rw [log_div (by norm_num) (by norm_num), show (8:ℝ) = 2^(3:ℕ) by norm_num, log_pow]; push_cast; ring
            have h : log (13/8) ≤ 0.48552 := (s10_log (y := 13/8) (by norm_num)).2.trans (by norm_num)
            linarith only [e, h, log_two_lt_d9]
          have lPn : log P = log (10*n) - log 13 := by
            rw [← log_div (mul_pos (by norm_num : (0:ℝ) < 10) n00).ne' (by norm_num : (13:ℝ) ≠ 0), eP]; congr 1; ring
          have l10 := one_sub_inv_le_log_of_pos (mul_pos (by norm_num : (0:ℝ) < 10) n00)
          have l751' : log 0.751 ≤ -0.2862 := by
            have h1 : (0.2862:ℝ) ≤ log (1/0.751) :=
              le_trans (by norm_num) (s10_log (y := 1/0.751) (by norm_num)).1
            rw [one_div, log_inv] at h1
            linarith only [h1]
          have e : log P * (n/(1-n)) = (log P * n)/(1-n) := by ring
          rw [e, le_div_iff₀ (by linarith)]
          have l10' : 1 - (10*n)⁻¹ ≤ log (10*n) := l10
          have m := mul_le_mul_of_nonneg_left l10' n00.le
          have e2 : n * (1 - (10*n)⁻¹) = n - 0.1 := by
            rw [mul_sub, mul_one, mul_inv, mul_comm (10:ℝ)⁻¹, ← mul_assoc, mul_inv_cancel₀ n00.ne', one_mul]
            norm_num
          rw [e2] at m
          have m2 := mul_le_mul_of_nonneg_left l13 n00.le
          rw [lPn]
          have m3 := mul_le_mul_of_nonneg_right l751' (show 0 ≤ 1 - n by linarith)
          linarith only [m, m2, m3, n1]
        have r9 : 0 ≤ 1 - n/(1-b) ∧ 1 - n/(1-b) ≤ 1 := by
          have : n/(1-b) ≤ 1 := by rw [div_le_one (by linarith)]; linarith
          constructor <;> linarith
        have den : 0.7394 ≤ P^(n/(1-b)) - (1 - n/(1-b)) * q := by
          have := mul_le_mul r9.2 q116 q0.le (by norm_num)
          linarith only [this, Pr]
        have g := gF' (by linarith only [den])
        have g1 : 1 - u ≤ 0.0122 := by
          have h1 := g.trans (one_div_le_one_div_of_le (by norm_num) den)
          rw [div_le_iff₀ q0, div_le_iff₀ l0] at h1
          have e : 1 / 0.7394 * q * (1 - w) = F / 0.7394 := by rw [hFF]; ring
          rw [e] at h1
          exact h1.trans (by rw [div_le_iff₀ (by norm_num)]; exact h9.trans (by norm_num))
        have Dw1 := Dw 0.0116 0.020 (by norm_num) q116 (by norm_num) (by norm_num)
        have D22 : D * w ≤ 0.0022 := Dw1.trans (by norm_num)
        have Z9 := Zlow 0.0122 0.0022 g1 D22
        have z864 : 0.864 ≤ z := by
          rw [hz, le_div_iff₀ n00]; linarith only [Z9, n00]
        have A12 : z - 1 - log z ≤ 0.012 := by
          refine (Adec 0.864 (by norm_num) z864).trans ?_
          have t1 : log (1/0.864) ≤ 0.1463 := (s10_log (y := 1/0.864) (by norm_num)).2.trans (by norm_num)
          rw [one_div, log_inv] at t1
          linarith only [t1]
        have m := mul_le_mul_of_nonneg_left A12 n00.le
        have := mul_nonneg (show (0:ℝ) ≤ 1.56 - 1/1.056 by norm_num) F0.le
        linarith only [m, this]
      · have m := mul_le_mul_of_nonneg_left A35 n00.le
        have := mul_le_mul_of_nonneg_left h9.le (show (0:ℝ) ≤ 1.56 - 1/1.056 by norm_num)
        have e : (1.56 - 1/1.056) * 0.009 ≥ (0.005:ℝ) := by norm_num
        linarith only [m, this, e, n1]
    have e : (1.56 - 1/1.056) * F = 1.56*F - F/1.056 := by ring
    rw [e] at key
    linarith only [f, key, iC]
  · -- `F ≥ b/L`: monotonicity of `φ` from `b/L` to `bC`
    have b15 : 0 < b/1.56 := by positivity
    have phi : -(b * log F) + F/C ≤ -(b * log (b/1.56)) + (b/1.56)/C := by
      have l := one_sub_inv_le_log_of_pos (div_pos F0 b15)
      rw [log_div F0.ne' b15.ne', inv_div] at l
      have m := mul_le_mul_of_nonneg_left l hb.le
      have k : (F - b/1.56)/C ≤ b * (1 - b/1.56/F) := by
        have e : b * (1 - b/1.56/F) = (F - b/1.56) * (b/F) := by
          rw [mul_sub, mul_one, sub_mul, mul_div_cancel₀ b F0.ne']; ring
        rw [e, div_eq_mul_one_div (F - b/1.56) C]
        refine mul_le_mul_of_nonneg_left ?_ (by linarith)
        rw [div_le_div_iff₀ C0 F0, one_mul]; exact hF
      have e : (F - b/1.56)/C = F/C - (b/1.56)/C := by ring
      linarith only [m, k, e]
    have el : log (1.56/b) = -log (b/1.56) := by rw [← log_inv, inv_div]
    have iC2 : (b/1.56)/C ≤ b := by
      rw [div_le_iff₀ C0, div_le_iff₀ (by norm_num)]
      have m := mul_le_mul_of_nonneg_left C1 hb.le
      linarith only [m, hb]
    have m := mul_le_mul_of_nonneg_left A35 n00.le
    rw [el]
    linarith only [phi, iC2, m, Hn, n00]

set_option maxHeartbeats 400000 in
/-- EXCURSION-ENTRY (3), with the extra factor above `q₀`, given (2) at the arrival -/
lemma s10_bar {a b : ℝ} {φ : ℝ → ℝ} (hb : 0 < b) (hab : b < a) (hs : a + b < 1) (p : Pr a b φ)
    (ha : 0.90 ≤ a) (ha' : a ≤ 0.93) {t₁ t : ℝ} (V : Visit a b φ ((1-a)/1.30) t₁ t)
    (hfall : Qp a b (dens φ) t₁ * (1 - sl b (dens φ) t₁) < b / 1.56 →
      -(b * log (Qp a b (dens φ) t₁ * (1 - sl b (dens φ) t₁))) + 1.56 * (Qp a b (dens φ) t₁ * (1 - sl b (dens φ) t₁))
        ≤ s10_X (1-a) b - (1-a) - (1-a) * log (s10_Y (1-a) b / (1-a)) + b * (1 + log (1.56/b))) :
    let q0 := b * (2.2:ℝ)^(1-a) / (a+b)
    Qp a b (dens φ) t₁ < q0 ∧ (∀ x ∈ Icc t₁ t, 0 < ps_Z a b (dens φ) x) ∧
    ∀ r ∈ Icc t₁ t, s10_Z3 (1-a) b * exp (-(b * log (max q0 (Qp a b (dens φ) r) / q0)
        + log ((1 - max q0 (Qp a b (dens φ) r) / (2.2:ℝ)^(1-a)) / (1 - q0 / (2.2:ℝ)^(1-a)))) / (1-a))
      ≤ ps_Z a b (dens φ) r := by
  intro q0
  obtain ⟨t1t, P1, g1, hP⟩ := V
  have a0 : 0 < a := hb.trans hab
  have n0 : 0.07 ≤ 1-a := by linarith
  have n1 : 1-a ≤ 0.10 := by linarith
  have bn : b < 1-a := by linarith
  have n00 : 0 < 1-a := by linarith
  obtain ⟨C1, C2⟩ := s10_C2 n0 n1
  obtain ⟨bq0, q09, _⟩ := s10_q0 hb hs ha ha'
  have eq0 : q0 = b * (2.2:ℝ)^(1-a) / (a+b) := rfl
  rw [← eq0] at bq0 q09
  have q00 : 0 < q0 := by linarith
  have P12 : ∀ y ∈ Icc t₁ t, Pp a b (dens φ) y ≤ 0.12 := fun y hy => by
    have := hP y hy
    rw [s10_p] at this
    linarith
  have t1I : t₁ ∈ Icc t₁ t := left_mem_Icc.2 t1t
  have q1 : Qp a b (dens φ) t₁ < q0 := by
    by_contra c
    have := s10_gb hb hab hs p ha ha' t₁ (hP t₁ t1I) (not_lt.1 c)
    linarith
  obtain ⟨z7, init⟩ := s10_init hb hab hs p ha ha' t₁ P1 g1 q1 hfall
  have Z1 : 0 < ps_Z a b (dens φ) t₁ := by
    have := mul_pos (show (0:ℝ) < 0.772 by norm_num) n00
    linarith
  have Zp := s10_Zpos hb hab hs p ha ha' hP Z1
  refine ⟨q1, Zp, ?_⟩
  have cq : Continuous (Qp a b (dens φ)) := continuous_iff_continuousAt.2 fun x => (PQ_deriv hb hab hs p x).2.1.continuousAt
  -- the region below `q₀`
  have low : ∀ τ ∈ Icc t₁ t, (∀ x ∈ Icc t₁ τ, Qp a b (dens φ) x ≤ q0) →
      ∀ r ∈ Icc t₁ τ, s10_Z3 (1-a) b ≤ ps_Z a b (dens φ) r := by
    intro τ τI qle r rI
    have sub : ∀ x ∈ Icc t₁ τ, x ∈ Icc t₁ t := fun x hx => ⟨hx.1, hx.2.trans τI.2⟩
    have q109 : ∀ x ∈ Icc t₁ τ, Qp a b (dens φ) x ≤ 0.109 := fun x hx => (qle x hx).trans q09
    have dF := fun x => ps_dF hb hab hs p x
    have F0 : ∀ x, 0 < Qp a b (dens φ) x * (1 - sl b (dens φ) x) := fun x => by
      have H := adm hb hab hs p x
      have := H.u1; have := H.wu
      exact mul_pos H.Q0 (by linarith)
    have Fm : MonotoneOn (fun x => Qp a b (dens φ) x * (1 - sl b (dens φ) x)) (Icc t₁ τ) := by
      refine monotoneOn_of_deriv_nonneg (convex_Icc _ _) (fun x _ => (dF x).continuousAt.continuousWithinAt)
        (fun x _ => (dF x).differentiableAt.differentiableWithinAt) fun x hx => ?_
      have hx' := interior_subset hx
      rw [(dF x).deriv]
      have J := s10_Jn hb hab hs p ha ha' x (hP x (sub x hx')) (q109 x hx')
      exact mul_nonneg (F0 x).le (by linarith)
    have cZn : ∀ x ∈ Icc t₁ τ, 1.14 * ps_Z a b (dens φ) x ≤ 1 - a := by
      intro x hx
      have H := adm hb hab hs p x
      obtain ⟨T0, _⟩ := s10_low1 hb hab hs p ha ha' x (qle x hx)
      have ZP : ps_Z a b (dens φ) x ≤ Pp a b (dens φ) x * 1 := by
        refine mul_le_mul_of_nonneg_left ?_ H.P0.le
        have u1 : sl a (dens φ) x < 1 := H.u1
        have := mul_nonneg (mul_nonneg (show 0 ≤ 1.35 + 0.60 * ps_Tq a (Qp a b (dens φ) x) by linarith) T0) H.w0.le
        linarith
      have := hP x (sub x hx)
      rw [s10_p] at this
      linarith
    have FE := fun x (hx : x ∈ Icc t₁ τ) => ps_FE5 (c := 1.14) hb hab hs p x (by linarith) (by linarith) bn
      (P12 x (sub x hx)) (by norm_num) (Zp x (sub x hx)) (cZn x hx)
    have Zm : ∀ s ∈ Icc t₁ τ, b * (2.2:ℝ)^(1-a) ≤ Qp a b (dens φ) s * (1 - sl b (dens φ) s) →
        ∀ r ∈ Icc s τ, ps_Z a b (dens φ) s ≤ ps_Z a b (dens φ) r := by
      intro s sI h r rI
      have ss : ∀ x ∈ Icc s τ, x ∈ Icc t₁ τ := fun x hx => ⟨sI.1.trans hx.1, hx.2⟩
      have D : ∀ x ∈ Icc s τ, ∃ d, HasDerivAt (ps_Z a b (dens φ)) d x ∧ 0 ≤ d := fun x hx =>
        (FE x (ss x hx)).2 (h.trans (Fm sI (ss x hx) hx.1))
      have m : MonotoneOn (ps_Z a b (dens φ)) (Icc s τ) := by
        refine monotoneOn_of_deriv_nonneg (convex_Icc _ _) ?_ ?_ ?_
        · intro x hx
          obtain ⟨d, hd, _⟩ := D x hx
          exact hd.continuousAt.continuousWithinAt
        · intro x hx
          obtain ⟨d, hd, _⟩ := D x (interior_subset hx)
          exact hd.differentiableAt.differentiableWithinAt
        · intro x hx
          obtain ⟨d, hd, d0⟩ := D x (interior_subset hx)
          rw [hd.deriv]; exact d0
      exact m (left_mem_Icc.2 (rI.1.trans rI.2)) rI rI.1
    rcases lt_or_ge (b * (2.2:ℝ)^(1-a)) (Qp a b (dens φ) t₁ * (1 - sl b (dens φ) t₁)) with hbig | hsmall
    · -- `F > bC` already at the arrival
      have t1τ : t₁ ∈ Icc t₁ τ := left_mem_Icc.2 τI.1
      have h1 := Zm t₁ t1τ hbig.le r rI
      have h2 := s10_Z3_le n0 n1 hb bn
      linarith
    -- the barrier, up to any point with `F ≤ bC`
    have bar : ∀ r ∈ Icc t₁ τ, Qp a b (dens φ) r * (1 - sl b (dens φ) r) ≤ b * (2.2:ℝ)^(1-a) →
        s10_Z3 (1-a) b ≤ ps_Z a b (dens φ) r := by
      intro r rI hr
      have ss : ∀ x ∈ Icc t₁ r, x ∈ Icc t₁ τ := fun x hx => ⟨hx.1, hx.2.trans rI.2⟩
      have Fr : ∀ x ∈ Icc t₁ r, Qp a b (dens φ) x * (1 - sl b (dens φ) x) ≤ b * (2.2:ℝ)^(1-a) :=
        fun x hx => (Fm (ss x hx) rI hx.2).trans hr
      set Φ : ℝ → ℝ := fun x => (1-a) * (1.14 * ps_Z a b (dens φ) x / (1-a) - 1
        - log (1.14 * ps_Z a b (dens φ) x / (1-a))) - b * log (Qp a b (dens φ) x * (1 - sl b (dens φ) x))
        + Qp a b (dens φ) x * (1 - sl b (dens φ) x) / (2.2:ℝ)^(1-a) with hΦ
      have cΦ : ContinuousOn Φ (Icc t₁ r) := by
        intro x hx
        obtain ⟨d, hd, _⟩ := (FE x (ss x hx)).1
        exact hd.continuousAt.continuousWithinAt
      have bb := ps_barrier (f := Φ) (x := t₁) (y := r) (C := s10_B (1-a) b) cΦ (init (Fr t₁ (left_mem_Icc.2 rI.1)))
        (fun x hx big => by
          have hx' : x ∈ Icc t₁ r := Ico_subset_Icc_self hx
          obtain ⟨d, d0, hd⟩ := s10_der hb hab hs p ha ha' x (hP x (sub x (ss x hx'))) (qle x (ss x hx'))
            (Fr x hx') big.le
          exact ⟨d, d0, hd.hasDerivWithinAt⟩)
        r (right_mem_Icc.2 rI.1)
      have H := adm hb hab hs p r
      have F0r : 0 < Qp a b (dens φ) r * (1 - sl b (dens φ) r) := by
        have := H.u1; have := H.wu
        exact mul_pos H.Q0 (by linarith)
      exact s10_of_B n0 n1 hb bn (Zp r (sub r rI)) F0r hr bb
    rcases le_or_gt (Qp a b (dens φ) r * (1 - sl b (dens φ) r)) (b * (2.2:ℝ)^(1-a)) with h | h
    · exact bar r rI h
    · have cF : ContinuousOn (fun x => Qp a b (dens φ) x * (1 - sl b (dens φ) x)) (Icc t₁ r) :=
        fun x _ => (dF x).continuousAt.continuousWithinAt
      obtain ⟨s, sI, se⟩ := intermediate_value_Icc rI.1 cF ⟨hsmall, h.le⟩
      have se' : Qp a b (dens φ) s * (1 - sl b (dens φ) s) = b * (2.2:ℝ)^(1-a) := se
      have sτ : s ∈ Icc t₁ τ := ⟨sI.1, sI.2.trans rI.2⟩
      exact (bar s sτ se'.le).trans (Zm s sτ se'.ge r ⟨sI.2, rI.2⟩)
  intro r rI
  have e0 : ∀ r ∈ Icc t₁ t, Qp a b (dens φ) r ≤ q0 → s10_Z3 (1-a) b ≤ ps_Z a b (dens φ) r →
      s10_Z3 (1-a) b * exp (-(b * log (max q0 (Qp a b (dens φ) r) / q0)
        + log ((1 - max q0 (Qp a b (dens φ) r) / (2.2:ℝ)^(1-a)) / (1 - q0 / (2.2:ℝ)^(1-a)))) / (1-a))
      ≤ ps_Z a b (dens φ) r := by
    intro r _ h h2
    have h1 : 1 - q0 / (2.2:ℝ)^(1-a) ≠ 0 := by
      have : q0 / (2.2:ℝ)^(1-a) < 1 := by rw [div_lt_one (by linarith)]; linarith
      linarith
    rw [max_eq_left h, div_self q00.ne', div_self h1, log_one]
    simpa using h2
  by_cases hc : ∀ x ∈ Icc t₁ r, Qp a b (dens φ) x ≤ q0
  · exact e0 r rI (hc r (right_mem_Icc.2 rI.1)) (low r rI hc r (right_mem_Icc.2 rI.1))
  push Not at hc
  obtain ⟨y, yI, hy⟩ := hc
  obtain ⟨τ, τI, τq, τle⟩ := ps_first (f := Qp a b (dens φ)) cq yI.1 q1.le hy.le
  have τr : τ ∈ Icc t₁ t := ⟨τI.1, τI.2.trans (yI.2.trans rI.2)⟩
  have τrr : τ ≤ r := τI.2.trans yI.2
  have mono := s10_up hb hab hs p ha ha' hP τI.1 (show b * (2.2:ℝ)^(1-a) / (a+b) ≤ Qp a b (dens φ) τ from τq.ge)
  have above : ∀ x ∈ Icc τ t, q0 ≤ Qp a b (dens φ) x := fun x hx =>
    by rw [← τq]; exact mono (left_mem_Icc.2 τr.2) hx hx.1
  have rτ : r ∈ Icc τ t := ⟨τrr, rI.2⟩
  have Zτ := low τ τr τle τ (right_mem_Icc.2 τI.1)
  have sub : ∀ x ∈ Icc τ r, x ∈ Icc t₁ t := fun x hx => ⟨τI.1.trans hx.1, hx.2.trans rI.2⟩
  have qC : ∀ x, 0 < 1 - Qp a b (dens φ) x / (2.2:ℝ)^(1-a) := fun x => by
    have := s10_q5 hb hab hs p ha x
    have : Qp a b (dens φ) x / (2.2:ℝ)^(1-a) < 1 := by rw [div_lt_one (by linarith)]; linarith
    linarith
  have D : ∀ x ∈ Icc τ r, ∃ d, HasDerivAt (fun y => (1-a) * log (ps_Z a b (dens φ) y) + b * log (Qp a b (dens φ) y)
      + log (1 - Qp a b (dens φ) y / (2.2:ℝ)^(1-a))) d x ∧ 0 ≤ d := fun x hx =>
    ps_comp_mono hb hab hs p x (by linarith) (by linarith) bn (P12 x (sub x hx)) (Zp x (sub x hx))
      (above x ⟨hx.1, hx.2.trans rI.2⟩)
  have m : MonotoneOn (fun y => (1-a) * log (ps_Z a b (dens φ) y) + b * log (Qp a b (dens φ) y)
      + log (1 - Qp a b (dens φ) y / (2.2:ℝ)^(1-a))) (Icc τ r) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc _ _) ?_ ?_ ?_
    · intro x hx
      obtain ⟨d, hd, _⟩ := D x hx
      exact hd.continuousAt.continuousWithinAt
    · intro x hx
      obtain ⟨d, hd, _⟩ := D x (interior_subset hx)
      exact hd.differentiableAt.differentiableWithinAt
    · intro x hx
      obtain ⟨d, hd, d0⟩ := D x (interior_subset hx)
      rw [hd.deriv]; exact d0
  have k := m (left_mem_Icc.2 τrr) (right_mem_Icc.2 τrr) τrr
  beta_reduce at k
  rw [max_eq_right (above r rτ)]
  have qr : 0 < Qp a b (dens φ) r := (adm hb hab hs p r).Q0
  have C0 : (0:ℝ) < (2.2:ℝ)^(1-a) := by linarith
  have q0C : 0 < 1 - q0 / (2.2:ℝ)^(1-a) := by
    have := qC τ; rwa [τq] at this
  rw [τq] at k
  have Z3 : 0 < s10_Z3 (1-a) b := by
    have Y0 := (s10_XY n0 n1 hb bn).2.2.2
    exact mul_pos (div_pos Y0 (by norm_num)) (exp_pos _)
  have Zτ0 := Zp τ τr
  have Zr0 := Zp r rI
  have lτ := log_le_log Z3 Zτ
  rw [← log_le_log_iff (mul_pos Z3 (exp_pos _)) Zr0, log_mul Z3.ne' (exp_pos _).ne', log_exp,
    log_div qr.ne' q00.ne', log_div (qC r).ne' q0C.ne']
  have m1 := mul_le_mul_of_nonneg_left lτ n00.le
  refine le_of_mul_le_mul_left ?_ n00
  have e : ∀ x y : ℝ, (1-a) * (x + -y/(1-a)) = (1-a)*x - y := fun x y => by
    rw [mul_add, mul_div_cancel₀ _ n00.ne']; ring
  rw [e]
  linarith only [k, m1]

end
end Smol1
