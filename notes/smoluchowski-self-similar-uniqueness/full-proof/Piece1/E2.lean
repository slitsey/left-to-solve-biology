import Piece1.E2Ratio
import Piece1.Scalar
import Piece1.Energy
import Piece1.JForm
import Piece1.Dilate

/-! The range `α - β > 1/2`: the energy estimate applied to two profiles. -/
open MeasureTheory Set Filter Topology Real Bio.smoluchowski_self_similar_uniqueness
open scoped ENNReal
namespace Smol1
noncomputable section

/-- `B/A ≤ C (1 + s^m)`. -/
lemma NP.bound {α β m : ℝ} {μ : Measure ℝ} (N : NP α β μ) (m0 : 0 ≤ m) (m1 : m ≤ 1)
  (im : HasMom μ (β + m)) : ∃ C, 0 ≤ C ∧ ∀ s, 0 < s → Tr μ β s / Tr μ α s ≤ C * (1 + s ^ m) := by
 have A1 := N.A0 one_pos
 have M0 : 0 ≤ Mom μ (β + m) := integral_nonneg_of_ae (N.pos.mono fun x hx => by positivity)
 have w1 := (div_pos (N.B0 one_pos) A1).le
 have K0 := div_nonneg M0 A1.le
 refine ⟨Tr μ β 1 / Tr μ α 1 + Mom μ (β + m) / Tr μ α 1, add_nonneg w1 K0, fun s s0 => ?_⟩
 have sm := rpow_nonneg s0.le m
 rcases le_total s 1 with c | c
 · linear_combination N.ratio s0 c + K0 + mul_nonneg (add_nonneg w1 K0) sm
 have mono : Tr μ α 1 ≤ Tr μ α s := integral_mono_ae (ra_tr_int N.pos zero_le_one N.iA) (ra_tr_int N.pos s0.le N.iA)
  (N.pos.mono fun x hx => mul_le_mul_of_nonneg_right (sub_le_sub_left (exp_le_exp.2 (neg_le_neg
   (mul_le_mul_of_nonneg_right c hx.le))) _) (rpow_nonneg hx.le _))
 have up : Tr μ β s ≤ Mom μ (β + m) * s ^ m := by
  unfold Tr Mom
  rw [← integral_mul_const]
  refine integral_mono_ae (ra_tr_int N.pos s0.le N.iH) (im.mul_const _) (N.pos.mono fun x hx => ?_)
  change _ ≤ x ^ (β + m) * s ^ m
  refine (mul_le_mul_of_nonneg_right (k0_le_rpow (mul_pos s0 hx) m0 m1) (rpow_nonneg hx.le β)).trans_eq ?_
  rw [mul_rpow s0.le hx.le, rpow_add hx]; ring
 have h := div_le_div₀ (mul_nonneg M0 sm) up A1 mono
 rw [mul_div_right_comm] at h
 linear_combination h + mul_nonneg w1 sm + add_nonneg w1 K0

/-- One profile on the logarithmic scale: `p = A/s = a²`, `q = B/s = c²`, `s = e^x`. -/
lemma NP.side {α β : ℝ} {μ : Measure ℝ} (N : NP α β μ) : ∃ a c : ℝ → ℝ, ∀ x, 0 < a x ∧ 0 < c x ∧
  Tr μ α (exp x) / exp x = a x ^ 2 ∧ Tr μ β (exp x) / exp x = c x ^ 2 ∧
  Tr μ β (exp x) / Tr μ α (exp x) = (c x / a x) ^ 2 ∧ Um α μ x = exp ((1 - α) * x) * (a x ^ 2 * c x ^ 2) ∧
  exp ((1 - α) * x) * c x ^ 2 = exp x ^ (-α) * Tr μ β (exp x) := by
 refine ⟨fun x => √(Tr μ α (exp x) / exp x), fun x => √(Tr μ β (exp x) / exp x), fun x => ?_⟩
 have s0 := exp_pos x
 have p0 := div_pos (N.A0 s0) s0
 have q0 := div_pos (N.B0 s0) s0
 simp only [div_pow, sq_sqrt p0.le, sq_sqrt q0.le, Um_eq N.P N.iA N.iH N.i1]
 refine ⟨sqrt_pos.2 p0, sqrt_pos.2 q0, trivial, trivial, (div_div_div_cancel_right₀ s0.ne' _ _).symm, trivial, ?_⟩
 rw [show exp ((1 - α) * x) = exp x ^ (-α) * exp x by rw [← exp_mul, ← exp_add]; congr 1; ring, mul_assoc,
  mul_div_cancel₀ _ s0.ne']

/-- `B ≤ Z s^α`, from `C - sC' ≤ Z s^α A`. -/
lemma NP.B_le {α β Z s : ℝ} {μ : Measure ℝ} (N : NP α β μ) (hs : 0 < s)
  (hD : ∀ X, 0 < X → 1 - X / (exp X - 1) ≤ Z * X ^ α) : s ^ (-α) * Tr μ β s ≤ Z := by
 have h : Tr μ α s * Tr μ β s ≤ Z * s ^ α * Tr μ α s := by
  rw [← N.eq hs, ← (ed_int N.pos hs N.i0).2, Tr, ← integral_const_mul]
  refine integral_mono_ae (ed_int N.pos hs N.i0).1 ((ra_tr_int N.pos hs.le N.iA).const_mul _) (N.pos.mono fun x hx => ?_)
  have X0 := mul_pos hs hx
  have e : 0 < exp (s * x) - 1 := sub_pos.2 (one_lt_exp_iff.2 X0)
  have h := mul_le_mul_of_nonneg_left (hD _ X0) (k0_pos X0).le
  rw [mul_rpow hs.le hx.le] at h
  have : k0 (s * x) * (1 - s * x / (exp (s * x) - 1)) = ed (s * x) := by
   unfold k0 ed; rw [exp_neg]; field_simp; ring
  rw [this] at h
  simp only [rpow_zero, mul_one]
  exact h.trans_eq (by unfold k0; ring)
 rw [rpow_neg hs.le, inv_mul_le_iff₀ (rpow_pos_of_pos hs α)]
 exact le_of_mul_le_mul_left (h.trans_eq (by ring)) (N.A0 hs)

/-- The two profiles with `M_{1+α} = 1`. -/
lemma en_unit {α β : ℝ} {μ ν : Measure ℝ} (N : NP α β μ) (N' : NP α β ν) : μ = ν := by
 have hb := N.b
 have h0 := N.b0
 have h1 := N.a1
 have h3 := N.gap
 have := N.P.sfin
 have := N'.P.sfin
 have α0 : -1 < α := by linarith
 have β1 : β < 1 := by linarith
 -- the growth exponent
 obtain ⟨m, m0, m1, mb, βm, mα, mr⟩ : ∃ m : ℝ, 0 ≤ m ∧ m < 1 ∧ m < 1 + β ∧ β < m ∧ 3 * m ≤ 1 + 2 * α ∧
   (β < 0 ∨ α ≤ m ∧ α ≤ β + m) := by
  rcases h0.lt_or_eq with h | h
  · exact ⟨0, le_rfl, one_pos, by linarith, h, by linarith, .inl h⟩
  · exact ⟨α, by linarith, h1, by linarith, by linarith, by linarith, .inr ⟨le_rfl, by linarith⟩⟩
 obtain ⟨a, a0, aα, a1⟩ : ∃ a, 0 < a ∧ a ≤ 1 - α ∧ a < 1 - (α - β) / 2 :=
  ⟨min (1 - α) (1 - (α - β) / 2) / 2, half_pos (lt_min (by linarith) (by linarith)),
   by linarith [min_le_left (1 - α) (1 - (α - β) / 2), lt_min (a := 0) (b := 1 - α) (c := 1 - (α - β) / 2) (by linarith) (by linarith)],
   by linarith [min_le_right (1 - α) (1 - (α - β) / 2), lt_min (a := 0) (b := 1 - α) (c := 1 - (α - β) / 2) (by linarith) (by linarith)]⟩
 have bd : ∀ {ρ : Measure ℝ}, NP α β ρ → ∀ l, l ≤ α → Bd a (1 + l - m) (Um l ρ) := fun {ρ} R l hl => by
  have := R.P.sfin
  exact (Um_bd R.pos m0 m1.le R.i0 R.i1 (R.int (mr.imp_right And.left) (by linarith))).mono (by linarith) le_rfl
 have Cμ := bd N α le_rfl
 have Cν := bd N' α le_rfl
 have ρ0 : 0 < 1 + α - m := by linarith
 have BU := Cμ.sub Cν
 have U0 : ∫ x, (Um α μ x - Um α ν x) = 0 := by
  rw [integral_sub (Cμ.int a0 ρ0) (Cν.int a0 ρ0), Um_total N.pos α0 h1 N.iA, Um_total N'.pos α0 h1 N'.iA, N.n, N'.n, sub_self]
 have κρ : (1 + m) / 2 ≤ 1 + α - m := by linarith
 have eE := en_factor N.pos N'.pos α0 h1 N.iA N'.iA a0 (show 0 < (1 + m) / 2 by linarith) (by linarith)
  (Cμ.mono le_rfl κρ) (Cν.mono le_rfl κρ)
 have eF := en_factor N.pos N'.pos hb β1 N.iH N'.iH a0 (show 0 < 1 + β - m by linarith) (by linarith)
  (bd N β (by linarith)) (bd N' β (by linarith))
 obtain ⟨a₁, c₁, s₁⟩ := N.side
 obtain ⟨a₂, c₂, s₂⟩ := N'.side
 set W : ℝ → ℝ := fun x => Wg α β μ ν (exp x) with hW
 have eW : ∀ x, W x = c₁ x * c₂ x / (a₁ x * a₂ x) := fun x => by
  obtain ⟨p1, q1, _, _, w1, _⟩ := s₁ x
  obtain ⟨p2, q2, _, _, w2, _⟩ := s₂ x
  simp only [hW, Wg]
  rw [w1, w2, ← mul_pow, sqrt_sq (by positivity), div_mul_div_comm]
 have W0 : ∀ x, 0 < W x := fun x => by
  obtain ⟨p1, q1, _⟩ := s₁ x
  obtain ⟨p2, q2, _⟩ := s₂ x
  rw [eW]; positivity
 set l := fun x => (Dl μ α (exp x) - Dl μ β (exp x) + (Dl ν α (exp x) - Dl ν β (exp x))) / 2 with hl
 have dr : ∀ {η : Measure ℝ}, NP α β η → ∀ x, HasDerivAt (fun y => Tr η β (exp y) / Tr η α (exp y))
   (Tr η β (exp x) / Tr η α (exp x) * (Dl η α (exp x) - Dl η β (exp x))) x := fun R x =>
  ((R.slope (exp_pos x)).comp x (hasDerivAt_exp x)).congr_deriv (div_mul_cancel₀ _ (exp_pos x).ne')
 obtain ⟨C, C0, c1⟩ := N.bound m0 m1.le (N.int (mr.imp_right And.right) (by linarith))
 obtain ⟨D, D0, c2⟩ := N'.bound m0 m1.le (N'.int (mr.imp_right And.right) (by linarith))
 have sl : ∀ {η : Measure ℝ}, NP α β η → ∀ x, Dl η α (exp x) - Dl η β (exp x) ≤ 1 / 2 := fun {η} R x => by
  have h := (R.h (exp_pos x)).1
  refine (R.slope_bound (exp_pos x)).2.trans ?_
  rw [div_le_iff₀ (by positivity)]
  linear_combination sq_nonneg (1 - hd β η (exp x)) / 2
 have w : Wt W l m (C + D) := ⟨W0, fun x => by
   have p1 := div_pos (N.B0 (exp_pos x)) (N.A0 (exp_pos x))
   have p2 := div_pos (N'.B0 (exp_pos x)) (N'.A0 (exp_pos x))
   refine (((dr N x).mul (dr N' x)).sqrt (mul_pos p1 p2).ne').congr_deriv ?_
   have w2 : W x ^ 2 = _ := sq_sqrt (mul_pos p1 p2).le
   change _ / (2 * W x) = _
   rw [div_eq_iff (mul_pos two_pos (W0 x)).ne']
   simp only [hl]
   linear_combination (-(2 * l x)) * w2,
  fun x => by simp only [hl]; linarith [(N.slope_bound (exp_pos x)).1, (N'.slope_bound (exp_pos x)).1],
  fun x => by simp only [hl]; linarith [sl N x, sl N' x], fun x => by
   have q1 := c1 _ (exp_pos x)
   have q2 := c2 _ (exp_pos x)
   rw [← exp_mul, mul_comm x] at q1 q2
   have p1 := div_pos (N.B0 (exp_pos x)) (N.A0 (exp_pos x))
   have p2 := div_pos (N'.B0 (exp_pos x)) (N'.A0 (exp_pos x))
   refine (sqrt_le_iff.2 ⟨(add_pos p1 p2).le, ?_⟩).trans ((add_le_add q1 q2).trans_eq (by ring))
   linear_combination sq_nonneg (Tr μ β (exp x) / Tr μ α (exp x)) + sq_nonneg (Tr ν β (exp x) / Tr ν α (exp x)) + mul_pos p1 p2⟩
 -- the mean of the lower factors
 set S := fun x => exp ((1 - α) * x) * (c₁ x * c₂ x * (a₁ x * c₁ x + a₂ x * c₂ x) / (a₁ x * c₂ x + a₂ x * c₁ x)) with hS
 have S0 : ∀ x, 0 < S x := fun x => by
  obtain ⟨p1, q1, _⟩ := s₁ x
  obtain ⟨p2, q2, _⟩ := s₂ x
  positivity
 have Sle : ∀ x, S x ≤ exp x ^ (-α) * Tr μ β (exp x) ∨ S x ≤ exp x ^ (-α) * Tr ν β (exp x) := fun x => by
  obtain ⟨p1, q1, _, _, _, _, e1⟩ := s₁ x
  obtain ⟨p2, q2, _, _, _, _, e2⟩ := s₂ x
  rw [← e1, ← e2]
  refine (le_total (c₂ x) (c₁ x)).imp (fun h => ?_) fun h => ?_ <;>
   refine mul_le_mul_of_nonneg_left ((div_le_iff₀ (by positivity)).2 ?_) (exp_pos _).le
  · linear_combination mul_le_mul_of_nonneg_left (mul_self_le_mul_self q2.le h) (mul_pos p2 q1).le
  · linear_combination mul_le_mul_of_nonneg_left (mul_self_le_mul_self q1.le h) (mul_pos p1 q2).le
 have ed : ∀ x, exp x ^ (α - β) = exp ((α - β) * x) := fun x => by rw [← exp_mul, mul_comm]
 have G2 : 0 < Gamma (2 - α) := Gamma_pos_of_pos (by linarith)
 obtain ⟨ψ, Wr, cases⟩ : ∃ ψ : ℝ → ℝ, (∀ x, (W x - √(Mom μ (1 + β) * Mom ν (1 + β))) ^ 2 ≤ ψ x * (W x * exp ((α - β) * x))) ∧
   ((0 ≤ α ∧ ∃ R, (∀ x, ψ x = R) ∧ ∀ x, K1 α + (1 - α ^ 2) ^ 2 * R / (4 * Gamma (2 - α) * Dst α β)
     + Fa α * (l x / (2 - l x)) < Gamma (2 - α) / S x) ∨
    (α < 0 ∧ ∃ θ, (∀ x, ψ x = θ / S x) ∧ θ * (1 - α ^ 2) ^ 2 < 4 * Gamma (2 - α) * Dst α β)) := by
  rcases le_or_gt 0 α with ha0 | ha0
  · refine ⟨fun _ => Rp α β, fun x => ed x ▸ ratio_pos ha0 N N' (exp_pos x), .inl ⟨ha0, _, fun _ => rfl, fun x => ?_⟩⟩
    obtain ⟨Z, _, hD, key⟩ := scalar_pos hb h0 ha0 h1 h3
    have s0 := exp_pos x
    obtain ⟨u0, u1, _⟩ := N.h s0
    obtain ⟨v0, v1, _⟩ := N'.h s0
    obtain ⟨u3, u4⟩ := N.slope_bound s0
    obtain ⟨v3, v4⟩ := N'.slope_bound s0
    rcases Sle x with c | c
    · exact key (S x) _ _ _ _ (S0 x) (c.trans (N.B_le s0 hD)) u0 u1 v0 v1 (c.trans (N.lower s0))
       (two_profile_h N N' s0) u3 u4 v3 v4
    · have h := key (S x) _ _ _ _ (S0 x) (c.trans (N'.B_le s0 hD)) v0 v1 u0 u1 (c.trans (N'.lower s0))
       (two_profile_h N' N s0) v3 v4 u3 u4
      rwa [add_comm (Dl ν α _ - _)] at h
  · refine ⟨fun x => 137 / 250 / S x, fun x => ?_, .inr ⟨ha0, _, fun _ => rfl, scalar_neg hb ha0 h3⟩⟩
    have h := ratio_neg ha0 N N' (exp_pos x)
    rw [ed, mul_max_of_nonneg _ _ (rpow_nonneg (exp_pos x).le _)] at h
    rw [div_mul_eq_mul_div, le_div_iff₀ (S0 x)]
    exact (mul_le_mul_of_nonneg_left (le_max_iff.2 (Sle x)) (sq_nonneg _)).trans h
 have z := en_core (V := fun x => Um β μ x - Um β ν x) hb h0 h1 h3 (Dst_pos hb h0 h1 h3) a0 a1 (by linarith) m0 (by linarith) (by linarith) κρ BU U0 w S0
  (fun x => by unfold Um; rw [← mul_sub, ← mul_sub, ← mul_assoc, ← exp_add]; congr 2; ring) eE eF (fun x => ?_) Wr cases
 · exact Um_inj N.pos N'.pos α0 h1 N.iA N'.iA fun x => sub_eq_zero.1 (z x)
 obtain ⟨p1, q1, e1, e2, _, e3, _⟩ := s₁ x
 obtain ⟨p2, q2, f1, f2, _, f3, _⟩ := s₂ x
 simp only [e1, e2, e3, f1, f2, f3, eW, hS]
 have : a₁ x * c₂ x + a₂ x * c₁ x ≠ 0 := by positivity
 field_simp
 ring

theorem L_matched {α β : ℝ} (hb : -1 < β) (h0 : β ≤ 0) (h1 : α < 1) (h3 : 1 / 2 < α - β)
  {μ ν : Measure ℝ} (P : WP α β μ) (Q : WP α β ν) (h : Mom μ (1 + α) = Mom ν (1 + α)) : μ = ν := by
 have m0 := mom_pos P (moments_np hb h0 (by linarith) h1 P (p := 1 + α) (.inr (by linarith)) (by linarith))
 set m := Mom μ (1 + α)
 have β1 : (0:ℝ) < 1 - β := by linarith
 obtain ⟨c, c0, hc⟩ : ∃ c : ℝ, 0 < c ∧ c ^ (1 - β) = m := ⟨m ^ (1 - β)⁻¹, rpow_pos_of_pos m0 _, rpow_inv_rpow m0.le β1.ne'⟩
 have one : ∀ ρ : Measure ℝ, WP α β ρ → Mom ρ (1 + α) = m → NP α β (dil α β c ρ) := fun ρ R e =>
  ⟨hb, h0, h1, h3, dil_wp c0 R, by
   rw [dil_mom c0 R, e, show α + β - (1 + α) = -(1 - β) by ring, rpow_neg c0.le, hc, inv_mul_cancel₀ m0.ne']⟩
 have undo : ∀ ρ : Measure ℝ, dil α β c⁻¹ (dil α β c ρ) = ρ := fun ρ => by
  unfold dil
  rw [Measure.map_smul, Measure.map_map (by fun_prop) (by fun_prop),
   show (fun x : ℝ => x / c⁻¹) ∘ (fun x => x / c) = id from funext fun x => by simp [c0.ne'], Measure.map_id, smul_smul,
   ← ENNReal.ofReal_mul (rpow_nonneg (inv_nonneg.2 c0.le) _), ← mul_rpow (inv_nonneg.2 c0.le) c0.le,
   inv_mul_cancel₀ c0.ne', one_rpow, ENNReal.ofReal_one, one_smul]
 rw [← undo μ, en_unit (one μ P rfl) (one ν Q h.symm), undo ν]

end
end Smol1
