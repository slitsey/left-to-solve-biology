import Pos.R7P4
/-! R7, paper sections 2-3: the sign in R6 (5) for `z ≥ .40`. -/
open Real Set
namespace Smol1
noncomputable section

/-- the expression of R6 (5) with `k`, `ℓ = .43 + .36 d`, slopes `ξ`, `η` and `l = .39` -/
def r7E (k a d q S M G r w g τ ξ η : ℝ) : ℝ :=
  G * M / (a * q) + k * (1 - a) - (0.43 + 0.36 * d) + ξ * (1 - a - d)
    + ξ * (q * (((1 - a) * (1 + a - 2 * k * a) + 2 * k * a * w) / G) - M) - (k + ξ) * w
    + (r * (1 / a - a * (1 - d / a) ^ 2 - (1 - d / a) * (0.39 + η * a))
        + r * (1 - d / a) * η * (g + q * (((1 - a) * (1 + a - 2 * k * a) + 2 * k * a * w) / G) - M)) * τ

/-- the lower bound `T` for `τ` (R0, as used in R7) -/
def r7T (a d q : ℝ) : ℝ := (1 - a) / (1 - a + d) * exp (0.24 * d) * (q / 0.48) ^ (d / (1 - a))

/-- the facts about one profile point -/
structure r7F (a d q S M G r w g τ : ℝ) : Prop where
  a0 : 0.55 ≤ a
  a1 : a ≤ 0.6
  d0 : 0.1 ≤ d
  d1 : d ≤ 0.45
  dn : d ≤ 1 - a
  q0 : 0 < q
  q1 : q ≤ 0.48
  G0 : 0.884 ≤ G
  G1 : G ≤ 0.891
  r1 : r ≤ 1.008
  rlo : 1 - d * (0.275 * (d / a) - 0.01) ≤ r
  eS : S = (1 - a ^ 2) * q / G
  w0 : 0 ≤ w
  w1 : w ≤ 1
  g0 : 0 ≤ g
  Tτ : r7T a d q ≤ τ
  gτ : r7T a d q * (1 - w) ^ ((1 - a + d) / (1 - a)) ≤ g * τ
  χτ : q ^ (-(d / a)) * w + (1 - d / a) * (g * τ) ≤ τ

lemma r7F.S0 {a d q S M G r w g τ : ℝ} (h : r7F a d q S M G r w g τ) : 0 ≤ S := by
  rw [h.eS]
  have : 0 ≤ 1 - a ^ 2 := by nlinarith [h.a0, h.a1]
  exact div_nonneg (mul_nonneg this h.q0.le) (by linarith [h.G0])

lemma r7F.S1 {a d q S M G r w g τ : ℝ} (h : r7F a d q S M G r w g τ) : S ≤ 0.79 * q := by
  rw [h.eS, div_le_iff₀ (by linarith [h.G0])]
  have s : 1 - a ^ 2 ≤ 0.79 * 0.884 := by
    have := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 0.55) h.a0 2
    norm_num at this ⊢; linarith
  have := mul_le_mul_of_nonneg_right (s.trans (mul_le_mul_of_nonneg_left h.G0 (by norm_num))) h.q0.le
  linarith

lemma r7F.toG {a d q S M G r w g τ : ℝ} (h : r7F a d q S M G r w g τ) : r7G a d q S M G :=
  ⟨h.a0, h.a1, h.d0, h.d1, h.q0, h.q1, h.G0, h.G1, h.S0, h.S1⟩

lemma r7F.Lw {a d q S M G r w g τ k : ℝ} (h : r7F a d q S M G r w g τ) (k0 : 0.7 = k) :
    q * (0.336 + 0.9 * w) ≤ q * (((1 - a) * (1 + a - 2 * k * a) + 2 * k * a * w) / G) := by
  refine mul_le_mul_of_nonneg_left ?_ h.q0.le
  subst k0
  have a0 := h.a0
  have a1 := h.a1
  rw [le_div_iff₀ (by linarith [h.G0])]
  have h1 : 0.304 ≤ (1 - a) * (1 + a - 2 * 0.7 * a) := by
    nlinarith only [a0, a1, mul_nonneg (sub_nonneg.2 a0) (sub_nonneg.2 a1)]
  have h5 : 1.121 ≤ (1 - a) * (1 + a - 2 * 0.7 * a) + 2 * 0.7 * a := by
    nlinarith only [a0, a1, mul_nonneg (sub_nonneg.2 a0) (sub_nonneg.2 a1)]
  have h2 : (0.336 + 0.9 * w) * G ≤ (0.336 + 0.9 * w) * 0.891 :=
    mul_le_mul_of_nonneg_left h.G1 (by linarith [h.w0])
  have h3 := mul_le_mul_of_nonneg_left h1 (sub_nonneg.2 h.w1)
  have h4 := mul_le_mul_of_nonneg_left h5 h.w0
  have h6 := h.w0
  linarith only [h2, h3, h4, h6]

/-- from the profile facts to the three lower bounds with a smaller `t ≤ T` -/
lemma r7F.tfacts {a d q S M G r w g τ t : ℝ} (h : r7F a d q S M G r w g τ) (t0 : 0 ≤ t) (tT : t ≤ r7T a d q) :
    t * (1 - w) ^ 2 ≤ g * τ ∧ t ≤ τ ∧ q ^ (-(d / a)) * w + (1 - d / a) * (t * (1 - w) ^ 2) ≤ τ := by
  have n0 : 0 < 1 - a := by linarith [h.a1]
  have T0 : 0 ≤ r7T a d q := t0.trans tT
  have w1 := h.w1
  have w0 := h.w0
  have k : (1 - a + d) / (1 - a) ≤ 2 := by rw [div_le_iff₀ n0]; linarith [h.dn]
  have p0 : 0 < (1 - a + d) / (1 - a) := div_pos (by linarith [h.d0]) n0
  have m : (1 - w) ^ 2 ≤ (1 - w) ^ ((1 - a + d) / (1 - a)) := by
    rcases eq_or_lt_of_le w1 with e | e
    · rw [e, sub_self, zero_pow two_ne_zero, zero_rpow p0.ne']
    · have := rpow_le_rpow_of_exponent_ge (sub_pos.2 e) (by linarith : 1 - w ≤ 1) k
      rwa [rpow_two] at this
  have g1 : t * (1 - w) ^ 2 ≤ g * τ := (mul_le_mul tT m (sq_nonneg _) T0).trans h.gτ
  refine ⟨g1, tT.trans h.Tτ, le_trans ?_ h.χτ⟩
  have z1 : 0 ≤ 1 - d / a := by
    have : d / a ≤ 1 := by
      rw [div_le_one (by linarith [h.a0])]; linarith [h.dn, h.a0]
    linarith
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left g1 z1)

/-- the conclusion from one row of section 2 and one end-checked quadratic of section 3 -/
lemma r7_concl {a d q S M G r w g τ ξ η qm φ s δ Ys ds T H t A C0 D E Bh Ch N Xj k : ℝ}
    (h : r7F a d q S M G r w g τ) (ek : 0.7 = k)
    (hM : M = d + S - (d * exp (k * a / (1 - a ^ 2) * (S - d)) + S / exp (k * a / (1 - a ^ 2) * (S - d))))
    (ξ0 : 0 ≤ ξ) (ξ1 : ξ ≤ 0.99) (η0 : 0 ≤ η) (η1 : η ≤ 1.19)
    (qq : q ≤ qm) (qm1 : qm ≤ 0.48) (z4 : 0.4 ≤ d / a)
    (hN : (1 - d / a) * q ^ (1 - d / a) ≤ N) (N0 : 0 ≤ N) (N1 : N ≤ 0.39)
    (φ0 : 0 < φ) (hφ : φ ≤ 0.55 * (1 - 0.275 * (0.45 + 0.79 * qm)) * (1.473 - ξ * qm - 1.008 * η * N))
    (s0 : 0 ≤ s) (hY : 0.43 + 0.36 * d - 0.7 * (1 - a) - ξ * (1 - a - d) - s * d ≤ Ys - s * ds + δ)
    (Bh1 : 0.75 ≤ Bh) (Ch0 : 0 ≤ Ch)
    (hB : Bh ≤ r * (1 / a - a * (1 - d / a) ^ 2 - (1 - d / a) * (0.39 + η * a)))
    (hC : Ch ≤ r * (1 - d / a) * η)
    (t0 : 0 ≤ t) (t1 : t ≤ 1) (tT : t ≤ r7T a d q)
    (sec : r7S Bh Ch A C0 D E (d / a) q w (q ^ (-(d / a))) Xj t)
    (A0 : 0 ≤ A) (C00 : 0 ≤ C0) (hT : T ≤ Xj) (hH : H ≤ q * Xj)
    (hP : 0 < r7P Ys ds δ ξ s φ A C0 D E q T H t w) :
    0 < r7E k a d q S M G r w g τ ξ η := by
  have q0 := h.q0
  have a0 : 0 < a := by linarith [h.a0]
  have za : d / a ≤ 1 := by rw [div_le_one a0]; linarith [h.dn, h.a0]
  have zz : 0 ≤ 1 - d / a := by linarith
  have za6 : 1 - d / a ≤ 0.6 := by linarith
  have r0 : 0 ≤ r := by
    refine le_trans ?_ h.rlo
    have h1 : d * (0.275 * (d / a) - 0.01) ≤ 0.45 * 0.27 :=
      (mul_le_mul_of_nonneg_left (by linarith) (by linarith [h.d0])).trans
        (mul_le_mul_of_nonneg_right h.d1 (by norm_num))
    linarith
  have χ0 : 0 ≤ q ^ (-(d / a)) := rpow_nonneg q0.le _
  have χ1 : 1 ≤ q ^ (-(d / a)) :=
    one_le_rpow_of_pos_of_le_one_of_nonpos q0 (by linarith [h.q1]) (neg_nonpos.2 (div_nonneg (by linarith [h.d0]) a0.le))
  have C0' : 0 ≤ r * (1 - d / a) * η := mul_nonneg (mul_nonneg r0 zz) η0
  have ρa : 0.55 ≤ k * a / (1 - a ^ 2) ∧ k * a / (1 - a ^ 2) ≤ 0.66 := by
    have s0' : 0 < 1 - a ^ 2 := by nlinarith only [h.a0, h.a1]
    have p1 := pow_le_pow_left₀ a0.le h.a1 2
    have p2 := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 0.55) h.a0 2
    norm_num at p1 p2
    subst ek
    constructor
    · rw [le_div_iff₀ s0']; linarith [h.a0]
    · rw [div_le_iff₀ s0']; linarith [h.a1]
  have Cq : r * (1 - d / a) * η * q ^ (-(d / a)) * q ≤ 1.008 * η * N := by
    have e : q ^ (-(d / a)) * q = q ^ (1 - d / a) := by
      conv_lhs => arg 2; rw [← rpow_one q]
      rw [← rpow_add q0]; congr 1; ring
    have e2 : r * (1 - d / a) * η * q ^ (-(d / a)) * q = r * η * ((1 - d / a) * q ^ (1 - d / a)) := by
      rw [← e]; ring
    rw [e2]
    exact mul_le_mul (mul_le_mul_of_nonneg_right h.r1 η0) hN (mul_nonneg zz (rpow_nonneg q0.le _))
      (mul_nonneg (by norm_num) η0)
  have qm0 : 0 ≤ qm := q0.le.trans qq
  have p1 : 0 ≤ 1 - 0.275 * (0.45 + 0.79 * qm) := by linarith
  have p2 : 0 ≤ 1.473 - ξ * qm - 1.008 * η * N := by
    have h1 := mul_le_mul ξ1 qm1 qm0 (by norm_num : (0:ℝ) ≤ 0.99)
    have h2 := mul_le_mul η1 N1 N0 (by norm_num : (0:ℝ) ≤ 1.19)
    linarith
  obtain ⟨R, M0, M1⟩ := r7_phi (ρ := k * a / (1 - a ^ 2)) (ξ := ξ) (C := r * (1 - d / a) * η) (χ := q ^ (-(d / a)))
    (Cq := 1.008 * η * N) (N := N) (qm := qm) (φ := φ) h.toG ρa.1 ρa.2 hM ξ0 qq Cq φ0.le hφ p1 p2
  have BCM : 0 ≤ r * (1 / a - a * (1 - d / a) ^ 2 - (1 - d / a) * (0.39 + η * a)) - r * (1 - d / a) * η * M := by
    have dS : (d - S) ^ 2 ≤ 0.45 ^ 2 := by
      have := h.S1; have := h.q1; have := h.S0; have := h.d0; have := h.d1
      exact sq_le_sq' (by linarith) (by linarith)
    have m2 : M ≤ 0.14 := M1.trans (by linarith only [dS])
    have c2 : r * (1 - d / a) * η ≤ 0.8 :=
      (mul_le_mul (mul_le_mul h.r1 za6 zz (by norm_num)) η1 η0 (by norm_num)).trans (by norm_num)
    have := mul_le_mul c2 m2 M0 (by norm_num)
    linarith
  obtain ⟨t2, t3, t4⟩ := h.tfacts t0 tT
  have asm := r7_asm (a := a) (d := d) (n := 1 - a) (q := q) (S := S) (M := M) (G := G) (ξ := ξ)
    (χ := q ^ (-(d / a))) (B := r * (1 / a - a * (1 - d / a) ^ 2 - (1 - d / a) * (0.39 + η * a)))
    (C := r * (1 - d / a) * η) (Bh := Bh) (Ch := Ch) (g := g) (τ := τ) (w := w) (z := d / a) (t := t)
    (lam := 0) (V := q * (0.336 + 0.9 * w)) (qL := q * (((1 - a) * (1 + a - 2 * k * a) + 2 * k * a * w) / G))
    (s := s) (φ := φ) (Xj := Xj) (T := T) (H := H) (k := k) (A := A) (C0 := C0) (D := D) (E := E)
    q0 a0 ξ0 M0 φ0 s0 rfl (h.Lw ek) hB hC Ch0 BCM h.w0 h.w1 t0 (t1.trans χ1)
    (div_nonneg (by linarith [h.d0]) a0.le) za χ0 t2 t3 t4 sec (by linarith) R h.S1 A0 C00 hT hH
  refine lt_of_lt_of_le ?_ asm
  have e : r7P Ys ds δ ξ s φ A C0 D E q T H t w
      = (s * ds - Ys - δ - s * (0.79 * q) - s ^ 2 * q / (4 * φ)) + ξ * (q * (0.336 + 0.9 * w)) - (k + ξ) * w
        + (A * T * w + C0 * H * (0.336 + 0.9 * w) * w + D * t + E * (t * (1 - w) ^ 2)) := by
    unfold r7P; subst ek; ring
  rw [e] at hP
  subst ek
  linarith only [hP, hY]

/-! ## the four lower bounds for `B`, `C` (paper section 2) -/
lemma r7_B1 {a d r : ℝ} (a0 : 0 < a) (a1 : a ≤ 0.6) (z0 : 0.4 ≤ d / a) (z1 : d / a ≤ 0.5) (r0 : 0.96 ≤ r) :
    1.15 ≤ r * (1 / a - a * (1 - d / a) ^ 2 - (1 - d / a) * (0.39 + 0 * a)) := by
  have ia : 1.6666 ≤ 1 / a := by rw [le_div_iff₀ a0]; linarith
  have zz : 0 ≤ 1 - d / a := by linarith
  have h1 := mul_le_mul_of_nonneg_right a1 (sq_nonneg (1 - d / a))
  have h2 : 1.216 ≤ 1 / a - a * (1 - d / a) ^ 2 - (1 - d / a) * (0.39 + 0 * a) := by
    have := pow_le_pow_left₀ zz (show 1 - d / a ≤ 0.6 by linarith) 2
    linarith
  exact le_trans (by norm_num) (mul_le_mul r0 h2 (by norm_num) (by linarith))

lemma r7_B2 {a d r : ℝ} (a0 : 0 < a) (a1 : a ≤ 0.6) (z0 : 0.4 ≤ d / a) (z1 : d / a ≤ 0.5) (r0 : 0.96 ≤ r) :
    0.75 + 1.4 * (d / a - 0.4) ≤ r * (1 / a - a * (1 - d / a) ^ 2 - (1 - d / a) * (0.39 + 1.19 * a))
      ∧ 1.14 * (1 - d / a) ≤ r * (1 - d / a) * 1.19 := by
  have ia : 1.6666 ≤ 1 / a := by rw [le_div_iff₀ a0]; linarith
  obtain ⟨z, hz⟩ : ∃ z, z = d / a := ⟨_, rfl⟩
  rw [← hz] at z0 z1 ⊢
  have zz : 0 ≤ 1 - z := by linarith
  have h1 := mul_le_mul_of_nonneg_right a1 (sq_nonneg (1 - z))
  have h3 := mul_le_mul_of_nonneg_right (show 0.39 + 1.19 * a ≤ 1.104 by linarith) zz
  have h2 : 1.6666 - 0.6 * (1 - z) ^ 2 - (1 - z) * 1.104 ≤ 1 / a - a * (1 - z) ^ 2 - (1 - z) * (0.39 + 1.19 * a) := by
    linarith only [ia, h1, h3]
  have pz := mul_nonneg (sub_nonneg.2 z0) (sub_nonneg.2 z1)
  have k : 0.75 + 1.4 * (z - 0.4) ≤ 0.96 * (1.6666 - 0.6 * (1 - z) ^ 2 - (1 - z) * 1.104) := by
    nlinarith only [z0, z1, pz]
  constructor
  · refine k.trans (mul_le_mul r0 h2 ?_ (by linarith))
    nlinarith only [z0, z1, pz]
  · have := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right r0 zz) (show (0:ℝ) ≤ 1.19 by norm_num)
    linarith only [this, zz]

lemma r7_B3 {a d r y : ℝ} (a0 : 0 < a) (a1 : a ≤ 0.6) (az : a ≤ 1 / (1 + d / a)) (ey : d / a = 0.5 + y) (y0 : 0 ≤ y)
    (y1 : y ≤ 0.32) (r0 : 0.95 - 0.16 * y ≤ r) :
    1.22 + 0.65 * y ≤ r * (1 / a - a * (1 - d / a) ^ 2 - (1 - d / a) * (0.39 + 0 * a)) := by
  rw [ey] at az ⊢
  have zz : 0 ≤ 1 - (0.5 + y) := by linarith
  have rp : 0 ≤ 0.95 - 0.16 * y := by linarith
  have key : ∀ am ia : ℝ, a ≤ am → ia ≤ 1 / a →
      1.22 + 0.65 * y ≤ (0.95 - 0.16 * y) * (ia - am * (1 - (0.5 + y)) ^ 2 - (1 - (0.5 + y)) * 0.39) →
      1.22 + 0.65 * y ≤ r * (1 / a - a * (1 - (0.5 + y)) ^ 2 - (1 - (0.5 + y)) * (0.39 + 0 * a)) := by
    intro am ia ham hia k
    have h1 := mul_le_mul_of_nonneg_right ham (sq_nonneg (1 - (0.5 + y)))
    have h2 : ia - am * (1 - (0.5 + y)) ^ 2 - (1 - (0.5 + y)) * 0.39
        ≤ 1 / a - a * (1 - (0.5 + y)) ^ 2 - (1 - (0.5 + y)) * (0.39 + 0 * a) := by linarith only [h1, hia]
    have h3 : 0 ≤ ia - am * (1 - (0.5 + y)) ^ 2 - (1 - (0.5 + y)) * 0.39 := by
      refine le_of_lt (pos_of_mul_pos_right (lt_of_lt_of_le ?_ k) rp)
      linarith
    exact k.trans (mul_le_mul r0 h2 h3 (by linarith))
  rcases le_total y 0.25 with c | c
  · refine key 0.6 1.6666 a1 (by rw [le_div_iff₀ a0]; linarith) ?_
    nlinarith only [y0, c, mul_nonneg y0 (sub_nonneg.2 c), mul_nonneg (mul_nonneg y0 y0) (sub_nonneg.2 c)]
  · have a4 : a ≤ 4 / 7 := by
      refine az.trans ?_
      rw [div_le_iff₀ (by linarith)]; linarith
    refine key (4 / 7) 1.75 a4 (by rw [le_div_iff₀ a0]; linarith) ?_
    have c' := sub_nonneg.2 y1
    have c'' := sub_nonneg.2 c
    nlinarith only [y1, c, mul_nonneg c' c'', mul_nonneg (mul_nonneg c' c'') y0]

lemma r7_B4 {a d r y : ℝ} (a0 : 0 < a) (a1 : a ≤ 0.6) (ey : d / a = 0.5 + y) (y0 : 0 ≤ y) (y1 : y ≤ 0.32)
    (r0 : 0.95 - 0.16 * y ≤ r) :
    0.91 + 1.2 * y ≤ r * (1 / a - a * (1 - d / a) ^ 2 - (1 - d / a) * (0.39 + 1.19 * a))
      ∧ 0.55 - 1.15 * y ≤ r * (1 - d / a) * 1.19 := by
  have ia : 1.6666 ≤ 1 / a := by rw [le_div_iff₀ a0]; linarith
  rw [ey]
  have zz : 0 ≤ 1 - (0.5 + y) := by linarith
  have rp : 0 ≤ 0.95 - 0.16 * y := by linarith
  have h1 := mul_le_mul_of_nonneg_right a1 (sq_nonneg (1 - (0.5 + y)))
  have h3 := mul_le_mul_of_nonneg_right (show 0.39 + 1.19 * a ≤ 1.104 by linarith) zz
  have h2 : 1.6666 - 0.6 * (1 - (0.5 + y)) ^ 2 - (1 - (0.5 + y)) * 1.104
      ≤ 1 / a - a * (1 - (0.5 + y)) ^ 2 - (1 - (0.5 + y)) * (0.39 + 1.19 * a) := by linarith only [ia, h1, h3]
  have k : 0.91 + 1.2 * y
      ≤ (0.95 - 0.16 * y) * (1.6666 - 0.6 * (1 - (0.5 + y)) ^ 2 - (1 - (0.5 + y)) * 1.104) := by
    have c' := sub_nonneg.2 y1
    nlinarith only [y0, y1, mul_nonneg y0 c', mul_nonneg (mul_nonneg y0 c') y0]
  constructor
  · refine k.trans (mul_le_mul r0 h2 ?_ (by linarith))
    refine le_of_lt (pos_of_mul_pos_right (lt_of_lt_of_le ?_ k) rp)
    linarith
  · have := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right r0 zz) (show (0:ℝ) ≤ 1.19 by norm_num)
    refine le_trans ?_ this
    nlinarith only [y0, y1, sq_nonneg (y - 0.199)]

/-- `q^y ≤ 1 - .63 y` (chord at `q = .48`) -/
lemma r7_qy {q y : ℝ} (q0 : 0 < q) (q1 : q ≤ 0.48) (y0 : 0 ≤ y) (y1 : y ≤ 0.32) : q ^ y ≤ 1 - 0.63 * y := by
  refine (rpow_le_rpow q0.le q1 y0).trans ?_
  have L : log 0.48 ≤ -0.7339 := by
    rw [log_le_iff_le_exp (by norm_num), exp_neg, le_inv_comm₀ (by norm_num) (exp_pos _)]
    refine (exp_bound' (x := 0.7339) (by norm_num) (by norm_num) (n := 10) (by norm_num)).trans ?_
    norm_num [Finset.sum_range_succ, Nat.factorial]
  rw [rpow_def_of_pos (by norm_num)]
  have h1 : exp (log 0.48 * y) ≤ exp (-(0.7339 * y)) :=
    exp_le_exp.2 (by have := mul_le_mul_of_nonneg_right L y0; linarith)
  refine h1.trans ?_
  have Q := quadratic_le_exp_of_nonneg (x := 0.7339 * y) (by linarith)
  have P0 : 0 < 1 + 0.7339 * y + (0.7339 * y) ^ 2 / 2 := by positivity
  rw [exp_neg]
  refine (inv_anti₀ P0 Q).trans ?_
  rw [inv_le_iff_one_le_mul₀ P0]
  have c := sub_nonneg.2 y1
  nlinarith only [y0, y1, mul_nonneg y0 c, mul_nonneg (mul_nonneg y0 y0) c]

/-! ## facts about `T` -/
lemma r7_Tlin {a d q S M G r w g τ c e : ℝ} (h : r7F a d q S M G r w g τ) (cn : c ≤ (1 - a) / (1 - a + d))
    (ce : c * (1 + 0.24 * d) ≥ e * 0.48) (c0 : 0 ≤ c) : e * q ≤ r7T a d q := by
  have n0 : 0 < 1 - a := by linarith [h.a1]
  have q0 := h.q0
  have u : q / 0.48 ≤ (q / 0.48) ^ (d / (1 - a)) := by
    have x0 : 0 < q / 0.48 := div_pos q0 (by norm_num)
    have x1 : q / 0.48 ≤ 1 := by rw [div_le_one (by norm_num)]; exact h.q1
    have e1 : d / (1 - a) ≤ 1 := by rw [div_le_one n0]; exact h.dn
    have := rpow_le_rpow_of_exponent_ge x0 x1 e1
    rwa [rpow_one] at this
  have ex : 1 + 0.24 * d ≤ exp (0.24 * d) := by linarith [add_one_le_exp (0.24 * d)]
  have d0 := h.d0
  have h1 := mul_le_mul cn ex (by linarith) (c0.trans cn)
  have h2 := mul_le_mul h1 u (div_nonneg q0.le (by norm_num)) (mul_nonneg (c0.trans cn) (exp_pos _).le)
  refine le_trans ?_ h2
  have := mul_le_mul_of_nonneg_right ce q0.le
  rw [show c * (1 + 0.24 * d) * (q / 0.48) = c * (1 + 0.24 * d) * q / 0.48 by ring, le_div_iff₀ (by norm_num)]
  linarith only [this]

/-- the improved lower bound when `d/n ≤ .75` -/
lemma r7_T34 {a d q S M G r w g τ c : ℝ} (h : r7F a d q S M G r w g τ) (z1 : d / a ≤ 0.5) (z0 : 0.4 ≤ d / a)
    (c0 : 0 ≤ c) (hc : c ^ 4 ≤ 1.24 ^ 4 * 0.48 * q ^ 3) : c ≤ r7T a d q := by
  have n0 : 0 < 1 - a := by linarith [h.a1]
  have a0 : 0 < a := by linarith [h.a0]
  have q0 := h.q0
  have d3 : d ≤ 0.3 := by
    rw [div_le_iff₀ a0] at z1; linarith [h.a1]
  have d2 : 0.22 ≤ d := by
    rw [le_div_iff₀ a0] at z0; linarith [h.a0]
  have x0 : 0 < q / 0.48 := div_pos q0 (by norm_num)
  have x1 : q / 0.48 ≤ 1 := by rw [div_le_one (by norm_num)]; exact h.q1
  have u : (q / 0.48) ^ (0.75:ℝ) ≤ (q / 0.48) ^ (d / (1 - a)) := by
    refine rpow_le_rpow_of_exponent_ge x0 x1 ?_
    rw [div_le_iff₀ n0]; linarith [h.a1]
  have cn : 4 / 7 ≤ (1 - a) / (1 - a + d) := by
    rw [le_div_iff₀ (by linarith)]; linarith [h.a1]
  have ex : 1.052 ≤ exp (0.24 * d) := le_trans (by linarith) (add_one_le_exp _)
  have h1 := mul_le_mul cn ex (by norm_num) (le_trans (by norm_num) cn)
  have h2 := mul_le_mul h1 u (rpow_nonneg x0.le _) (mul_nonneg (le_trans (by norm_num) cn) (exp_pos _).le)
  refine le_trans ?_ h2
  have e : ((q / 0.48) ^ (0.75:ℝ)) ^ 4 = (q / 0.48) ^ 3 := by
    rw [← rpow_natCast ((q / 0.48) ^ (0.75:ℝ)), ← rpow_mul x0.le,
      show (0.75:ℝ) * ((4:ℕ):ℝ) = ((3:ℕ):ℝ) by norm_num, rpow_natCast]
  refine le_of_pow_le_pow_left₀ (n := 4) (by norm_num) (mul_nonneg (by norm_num) (rpow_nonneg x0.le _)) ?_
  refine hc.trans ?_
  rw [mul_pow, e]
  have q3 : (q / 0.48) ^ 3 = q ^ 3 * (1 / 0.48 ^ 3) := by ring
  rw [q3]
  have := pow_nonneg q0.le 3
  norm_num
  linarith only [this]

end
end Smol1
