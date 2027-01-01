import Pos.R9P7a
/-! R9.6 and R9.7: the sign for `q < .30`. -/
open Set Real
namespace Smol1
noncomputable section
set_option linter.unusedVariables false

set_option maxHeartbeats 400000 in
/-- up to `.25` -/
lemma r9p_lo25 {a b q τ w x e X M D ell k A B J γ E F N : ℝ} (q25 : q ≤ 0.25) (q30 : q ≤ 0.30) (q0 : 0 < q) (q46 : q ≤ 0.46) (x0 : 0 ≤ x) (x1 : x ≤ 1)
    (e0 : 0 ≤ e) (e1 : e ≤ 1 / 15) (τ0 : 0 < τ) (w0 : 0 < w) (w1 : w ≤ 1) (y0 : 0 ≤ 1 - x)
    (main : ((1 - x) * r9C q w + x * (1.326 - (1.99 - 1.365 * q) * q) + x * (1 - x) * (0.177 - 1.237 * N)) * τ ≤
      B * τ - (k + 0.74 * (1 - X)) * w)
    (two : 2 * γ = J + (1 - X) * ((1 - a) - w)) (J606 : sqrt ((a - b) * (1 - a)) * (0.606 + X) ≤ J)
    (X0 : 0 ≤ X) (X1 : X ≤ 0.87) (ha' : a ≤ 2 / 3) (a0 : 0 < a)
    (Xu : X ≤ 1.886 * q - 1.13 * q * e) (A0 : 1.326 ≤ A) (A1 : A ≤ 1.5)
    (d3 : 3 * (a - b) = (1 + x) * (1 - 1.5 * e)) (n3 : 3 * (1 - a) = 1 + 3 * e)
    (M3 : (sqrt (a - b) - sqrt (1 - a) * (1 + X) / 2) ^ 2 ≤ M) (z2 : 1 / 2 ≤ (a - b) / a)
    (dn0 : 0 ≤ (a - b) - (1 - a)) (dn : a - b - (1 - a) = x / 3 - (1 + (a - b) / a) * e)
    (Jp : 0 < J) (eD : D = 0.6 * q * (a - b - (1 - a)))
    (hN : N = 0.334 - 0.375 * sqrt q - 0.20 * q) (Dn : (a - b) - (1 - a) ≤ 0.7072 * sqrt ((a - b) * (1 - a)))
    (kn : 5 / 12 + 1.625 * e ≤ k * (1 - a))
    (ellv : ell ≤ min (0.505 + 0.25 * x) (0.54 + 0.14 * x) - 0.42 * ((a - b) / a) * e)
    (hE : E = B * τ - (k + 0.74 * (1 - X)) * w - 2 * max (0.06 - γ) 0)
    (hF : F = (A / q - 0.74) * M + (0.74 * D - A * D ^ 2 / (2 * q * J)) - 0.74 * (a - b - (1 - a))
      + k * (1 - a) - ell + E)
    (X177 : 1.77 * q ≤ X) (dn19 : 1 / 3 ≤ sqrt ((a - b) * (1 - a))) (τw : w ≤ sqrt q * τ) : 0 < F := by
  have gainof := r9p_gainof q0 dn0 A1 Jp eD
  have sq := r9p_sqM' q0 q46 x0 x1 e0 e1 X0 Xu A0 d3 n3 M3
  have z42 : 0 ≤ 0.42 * ((a - b) / a) * e := mul_nonneg (mul_nonneg (by norm_num) (by linarith only [z2])) e0
  have l1 : min (0.505 + 0.25 * x) (0.54 + 0.14 * x) ≤ 0.505 + 0.25 * x := min_le_left _ _
  have l2 : min (0.505 + 0.25 * x) (0.54 + 0.14 * x) ≤ 0.54 + 0.14 * x := min_le_right _ _
  have yC : ∀ c0 c1 : ℝ, c0 ≤ r9C q 0 → c1 ≤ r9C q 1 → (1 - w) * c0 + w * c1 ≤ r9C q w := by
    intro c0 c1 h0 h1
    refine le_trans ?_ (r9p_Cconc (q := q) w0.le w1)
    exact add_le_add (mul_le_mul_of_nonneg_left h0 (by linarith only [w1])) (mul_le_mul_of_nonneg_left h1 w0.le)
  obtain ⟨c0, c1⟩ := r9p_c25 q0 q25
  have Cw := yC 0 0.16 c0 c1
  rw [mul_zero, zero_add] at Cw
  have F1 : (1.99 - 1.365 * q) * q ≤ 0.4123 := by
    have h1 := mul_le_mul_of_nonneg_left q25 (show 0 ≤ 1.99 - 1.365 * (q + 0.25) by linarith)
    nlinarith only [h1, q25]
  have N334 : N ≤ 0.334 := by rw [hN]; linarith [sqrt_nonneg q]
  have x67 : 0.67 * x ≤ x * (1.326 - (1.99 - 1.365 * q) * q) + x * (1 - x) * (0.177 - 1.237 * N) := by
    have h1 := mul_le_mul_of_nonneg_left (show -0.2362 ≤ 0.177 - 1.237 * N by linarith) (mul_nonneg x0 y0)
    have h2 := mul_le_mul_of_nonneg_left F1 x0
    have h3 := mul_nonneg x0 x0
    nlinarith only [h1, h2, h3, x0]
  have gain16 : 0.16 * w * τ ≤ B * τ - (k + 0.74 * (1 - X)) * w := by
    refine le_trans (mul_le_mul_of_nonneg_right ?_ τ0.le) main
    have h1 := mul_le_mul_of_nonneg_left Cw y0
    have h2 := mul_le_mul_of_nonneg_left (show 0.16 * w ≤ 0.67 by linarith) x0
    linarith only [h1, h2, x67]
  have cost := r9p_cost25 (a := a) (b := b) q0 q25 q30 w0 w1 τ0 X0 (by linarith only [X1]) X177 ha' dn19 J606 two τw
  have E0 : 0 ≤ E := by rw [hE]; linarith
  have gain := gainof 1.17 0 (by norm_num) (by
    have h1 := mul_le_mul_of_nonneg_left (show 0.606 ≤ 0.606 + X by linarith)
      (sqrt_nonneg ((a - b) * (1 - a)))
    linarith) (by norm_num)
  rw [zero_mul, zero_mul] at gain
  have s11 := sq 1.1 (by norm_num)
  have c3 : 3 * q / (4 * (1.326 - 0.74 * q)) ≤ 0.165 := by
    rw [div_le_iff₀ (by linarith)]; linarith
  have m1 := mul_le_mul_of_nonneg_left c3 (show (0:ℝ) ≤ 1.1 ^ 2 by norm_num)
  have eb : 0 ≤ (1.625 + 0.74 * (1 + (a - b) / a) + 0.42 * ((a - b) / a) - 1.1 * 2.53) * e :=
    mul_nonneg (by linarith) e0
  have edn : 0.74 * ((a - b) - (1 - a)) = 0.74 * (x / 3) - 0.74 * (1 + (a - b) / a) * e := by
    rw [dn]; ring
  have pos : 0 < 1.1 * (0.26425 + 0.474 * x - 0.06 * x ^ 2) - 0.165 * 1.1 ^ 2 + 5/12 - 0.74 * x / 3
      - min (0.505 + 0.25 * x) (0.54 + 0.14 * x) := by
    rcases le_or_gt x 0.32 with c | c
    · have := mul_nonneg x0 (show 0 ≤ 0.32 - x by linarith)
      nlinarith only [l1, this, x0, c]
    · have := mul_nonneg (show 0 ≤ x - 0.32 by linarith) (show 0 ≤ 1 - x by linarith)
      nlinarith only [l2, this, c, x1]
  have q943 : 1.1 * 0.26425 ≤ 1.1 * (0.5 - 0.943 * q) := by linarith
  rw [hF]
  linarith only [s11, m1, pos, eb, edn, gain, kn, ellv, E0, q943]

set_option maxHeartbeats 400000 in
/-- from `.25` to `.30` -/
lemma r9p_lo30 {a b q τ w x e X M D ell k A B J γ E F N : ℝ} (q25' : 0.25 ≤ q) (q30 : q ≤ 0.30) (q0 : 0 < q) (q46 : q ≤ 0.46) (x0 : 0 ≤ x) (x1 : x ≤ 1)
    (e0 : 0 ≤ e) (e1 : e ≤ 1 / 15) (τ0 : 0 < τ) (w0 : 0 < w) (w1 : w ≤ 1) (y0 : 0 ≤ 1 - x)
    (main : ((1 - x) * r9C q w + x * (1.326 - (1.99 - 1.365 * q) * q) + x * (1 - x) * (0.177 - 1.237 * N)) * τ ≤
      B * τ - (k + 0.74 * (1 - X)) * w)
    (two : 2 * γ = J + (1 - X) * ((1 - a) - w)) (J606 : sqrt ((a - b) * (1 - a)) * (0.606 + X) ≤ J)
    (X0 : 0 ≤ X) (X1 : X ≤ 0.87) (ha' : a ≤ 2 / 3) (a0 : 0 < a)
    (Xu : X ≤ 1.886 * q - 1.13 * q * e) (A0 : 1.326 ≤ A) (A1 : A ≤ 1.5)
    (d3 : 3 * (a - b) = (1 + x) * (1 - 1.5 * e)) (n3 : 3 * (1 - a) = 1 + 3 * e)
    (M3 : (sqrt (a - b) - sqrt (1 - a) * (1 + X) / 2) ^ 2 ≤ M) (z2 : 1 / 2 ≤ (a - b) / a)
    (dn0 : 0 ≤ (a - b) - (1 - a)) (dn : a - b - (1 - a) = x / 3 - (1 + (a - b) / a) * e)
    (Jp : 0 < J) (eD : D = 0.6 * q * (a - b - (1 - a)))
    (hN : N = 0.334 - 0.375 * sqrt q - 0.20 * q) (Dn : (a - b) - (1 - a) ≤ 0.7072 * sqrt ((a - b) * (1 - a)))
    (kn : 5 / 12 + 1.625 * e ≤ k * (1 - a))
    (ellv : ell ≤ min (0.505 + 0.25 * x) (0.54 + 0.14 * x) - 0.42 * ((a - b) / a) * e)
    (hE : E = B * τ - (k + 0.74 * (1 - X)) * w - 2 * max (0.06 - γ) 0)
    (hF : F = (A / q - 0.74) * M + (0.74 * D - A * D ^ 2 / (2 * q * J)) - 0.74 * (a - b - (1 - a))
      + k * (1 - a) - ell + E)
    (Tτ : r9Tx q x ≤ τ) (hx : x = 2 * ((a - b) / a) - 1) (X44 : 0.4425 ≤ X) (τw : w ≤ sqrt q * τ)
    (s1 : sqrt q ≤ 0.5478) (Jsam : 2 * (sqrt ((a - b) * (1 - a)) * sqrt X) ≤ J) : 0 < F := by
  have gainof := r9p_gainof q0 dn0 A1 Jp eD
  have sq := r9p_sqM' q0 q46 x0 x1 e0 e1 X0 Xu A0 d3 n3 M3
  have z42 : 0 ≤ 0.42 * ((a - b) / a) * e := mul_nonneg (mul_nonneg (by norm_num) (by linarith only [z2])) e0
  have l1 : min (0.505 + 0.25 * x) (0.54 + 0.14 * x) ≤ 0.505 + 0.25 * x := min_le_left _ _
  have l2 : min (0.505 + 0.25 * x) (0.54 + 0.14 * x) ≤ 0.54 + 0.14 * x := min_le_right _ _
  have yC : ∀ c0 c1 : ℝ, c0 ≤ r9C q 0 → c1 ≤ r9C q 1 → (1 - w) * c0 + w * c1 ≤ r9C q w := by
    intro c0 c1 h0 h1
    refine le_trans ?_ (r9p_Cconc (q := q) w0.le w1)
    exact add_le_add (mul_le_mul_of_nonneg_left h0 (by linarith only [w1])) (mul_le_mul_of_nonneg_left h1 w0.le)
  skip
  obtain ⟨c0, c1⟩ := r9p_c30 q25' q30
  have Cw := yC 0.125 0.16 c0 c1
  have s5 : 0.5 ≤ sqrt q := le_sqrt_of_sq_le (by norm_num; linarith)
  have F1 : (1.99 - 1.365 * q) * q ≤ 0.476 := by
    have h1 := mul_le_mul_of_nonneg_left q30 (show 0 ≤ 1.99 - 1.365 * (q + 0.30) by linarith)
    nlinarith only [h1, q30]
  have N097 : N ≤ 0.097 := by rw [hN]; linarith
  have x85 : 0.85 * x ≤ x * (1.326 - (1.99 - 1.365 * q) * q) + x * (1 - x) * (0.177 - 1.237 * N) := by
    have h1 := mul_le_mul_of_nonneg_left (show 0 ≤ 0.177 - 1.237 * N by linarith) (mul_nonneg x0 y0)
    have h2 := mul_le_mul_of_nonneg_left F1 x0
    linarith only [h1, h2]
  have gain14 : (0.125 + 0.725 * x) * τ + 0.035 * (1 - x) * w * τ
      ≤ B * τ - (k + 0.74 * (1 - X)) * w := by
    have h0 : (0.125 + 0.725 * x) + 0.035 * (1 - x) * w
        ≤ (1 - x) * r9C q w + x * (1.326 - (1.99 - 1.365 * q) * q) + x * (1 - x) * (0.177 - 1.237 * N) := by
      have h1 := mul_le_mul_of_nonneg_left Cw y0
      linarith only [h1, x85]
    have := (mul_le_mul_of_nonneg_right h0 τ0.le).trans main
    linarith only [this]
  have X44 : 0.4425 ≤ X := by linarith
  have cost := r9p_cost30 (a := a) (b := b) s1 τw two ha' a0 w0 w1 τ0 x0 x1 X0 (by linarith only [X1]) X44 d3 n3 e0 e1 (by linarith only [Jsam])
  have Eb : (0.125 + 0.725 * x) * τ ≤ E := by rw [hE]; linarith
  have Dn2 : (a - b) - (1 - a) ≤ 0.532 * J := by
    have sX0 : 0.665 ≤ sqrt X := le_sqrt_of_sq_le (by norm_num; linarith)
    have Jd : 2 * (sqrt ((a - b) * (1 - a)) * sqrt X) ≤ J := by linarith
    have h1 := mul_le_mul_of_nonneg_left sX0 (sqrt_nonneg ((a - b) * (1 - a)))
    linarith
  have gain := gainof 0.532 0.27 (by norm_num) Dn2 (by norm_num)
  have τlow : (0.35 - 0.30 * x) * (q / 0.30) ^ 2 ≤ τ := (r9p_tlow q0 q30 x0 x1).trans Tτ
  have s06 := sq (0.60 + 0.65 * x) (by linarith)
  have c68 : 3 * q / (4 * (1.326 - 0.74 * q)) ≤ 0.68 * q := by
    rw [div_le_iff₀ (by linarith)]
    have := mul_le_mul_of_nonneg_left (show 1.104 ≤ 1.326 - 0.74 * q by linarith) q0.le
    nlinarith only [this, q0]
  have m1 := mul_le_mul_of_nonneg_left c68 (sq_nonneg (0.60 + 0.65 * x))
  have m2 := mul_le_mul_of_nonneg_left τlow (show 0 ≤ 0.125 + 0.725 * x by linarith)
  have eb : 0 ≤ (1.625 + (0.74 - 0.27 * q) * (1 + (a - b) / a) + 0.42 * ((a - b) / a)
      - (0.60 + 0.65 * x) * 2.53) * e := by
    refine mul_nonneg ?_ e0
    have h1 := mul_le_mul_of_nonneg_right (show 0.659 ≤ 0.74 - 0.27 * q by linarith)
      (show 0 ≤ 1 + (a - b) / a by linarith)
    have h2 : x = 2 * ((a - b) / a) - 1 := hx
    linarith
  have edn : 0.74 * ((a - b) - (1 - a)) - 0.27 * q * ((a - b) - (1 - a))
      = (0.74 - 0.27 * q) * (x / 3) - (0.74 - 0.27 * q) * (1 + (a - b) / a) * e := by
    rw [dn]; ring
  have final := r9p_final q25' q30 x0 x1
  have e9 : 0.27 * q * (x / 3) = 0.09 * q * x := by ring
  rw [hF]
  linarith only [s06, m1, m2, final, eb, edn, gain, kn, ellv, Eb, z42, e9]

/-! R9.6 and R9.7 -/
set_option maxHeartbeats 400000 in
lemma r9p_lo {a b q τ u w x e v X Js M D ha2 hb2 ell k A B J γ E F P M00 N : ℝ}
    (ha : 0.6 ≤ a)
    (ha' : a ≤ 2 / 3)
    (b0 : 0 < b)
    (hb : b ≤ 2 * a - 1)
    (q0 : 0 < q)
    (qZ : q ≤ r6Z a)
    (τ0 : 0 < τ)
    (w0 : 0 < w)
    (wu : w ≤ u)
    (u1 : u < 1)
    (hT1 : r9T1 a b q ≤ τ)
    (hg2 : r9T0 a b q * (1 - w) ^ (1 + 3 * (a - b)) ≤ (1 - u) * τ)
    (hw : w ≤ q ^ ((a - b) / a) * (τ - (1 - (a - b) / a) * ((1 - u) * τ)))
    (hmom : q / (3.2 ^ (1 - a) - q) * (1 - w) ≤ 1 - u)
    (q46 : q ≤ 0.46)
    (a0 : 0 < a)
    (n0 : 0 < 1 - a)
    (d0 : 0 < a - b)
    (w1 : w ≤ 1)
    (G0 : 0 < Gamma (2 - a))
    (Gl : 0.884 ≤ Gamma (2 - a))
    (Gu : Gamma (2 - a) ≤ 0.90)
    (r0 : 0 < r9r a b q)
    (r1 : r9r a b q ≤ 1)
    (D0 : 0 ≤ r9D a b q)
    (D1 : r9D a b q ≤ a - b - (1 - a))
    (hx : x = 2 * ((a - b) / a) - 1)
    (he : e = 2 / 3 - a)
    (e0 : 0 ≤ e)
    (e1 : e ≤ 1 / 15)
    (z1 : (a - b) / a ≤ 1)
    (z2 : 1 / 2 ≤ (a - b) / a)
    (za : (a - b) / a * a = a - b)
    (x0 : 0 ≤ x)
    (x1 : x ≤ 1)
    (hv : v = 3 * (a - b) - 1)
    (v0 : 0 ≤ v)
    (xv : x - v = 3 * ((a - b) / a) * e)
    (vx : v ≤ x)
    (Tτ : r9Tx q x ≤ τ)
    (T0 : 0 ≤ r9Tx q x)
    (dn : a - b - (1 - a) = x / 3 - (1 + (a - b) / a) * e)
    (ez : (a - b) / a = (1 + x) / 2)
    (d3 : 3 * (a - b) = (1 + x) * (1 - 1.5 * e))
    (n3 : 3 * (1 - a) = 1 + 3 * e)
    (X0 : 0 ≤ X)
    (X1 : X ≤ 0.87)
    (eS : r9S a q = X * (1 - a))
    (Xl : 1.85 * q - 1.12 * q * (2 / 3 - a) ≤ X)
    (eX : X = (1 + a) * q / Gamma (2 - a))
    (Xu : X ≤ 1.886 * q - 1.13 * q * (2 / 3 - a))
    (X177 : 1.77 * q ≤ X)
    (hXdef : X = r9X a q)
    (Js0 : 0 < Js)
    (J1 : 0.6 * (1 - a) * (1 + X / 2) ≤ Js)
    (Js606 : √((a - b) * (1 - a)) * (0.606 + X) ≤ Js)
    (Jsam : 2 * (√((a - b) * (1 - a)) * √X) ≤ Js)
    (hJs : Js = r9Js a b q)
    (M0 : 0 ≤ M)
    (DM : r9D a b q - M ≤ 0.1)
    (Ma : M + a ≤ 1.06)
    (M3 : (√(a - b) - √(1 - a) * (1 + X) / 2) ^ 2 ≤ M)
    (eM : a - b + X * (1 - a) - ((a - b) * (√((1 - a) / (a - b)) * rexp ((X - 1) / 2)) + X * (1 - a) / (√((1 - a) / (a - b)) * rexp ((X - 1) / 2))) = M)
    (hM : M = a - b + r9S a q - Js)
    (hD : D = r9D2 a b q)
    (eD : D = 0.6 * q * (a - b - (1 - a)))
    (hha : ha2 = r9W2 a b q w + (1 - a - w))
    (hhb : hb2 = r9W2 a b q w + (1 - b - u))
    (eW : r9W2 a b q w = -(a - b) - M + D + X * w)
    (eha : ha2 = 1 - a - (a - b) - M + D - (1 - X) * w)
    (ehb : hb2 = -a + (1 - u) - M + D + X * w)
    (hell : ell = min (0.505 + 0.25 * v) (0.54 + 0.14 * v))
    (ell' : r9l (a - b) = ell)
    (ku : k ≤ 1.25 + 1.25 * (2 / 3 - a))
    (hk : k = (1 + a) / (2 * a))
    (hA : A = Gamma (2 - a) / a)
    (A0 : 1.326 ≤ A)
    (A1 : A ≤ 1.5)
    (hB : B = Gamma (2 - a) / a * (1 - b ^ 2 - b * r9Lb (hb2 / 2)) / Gamma (2 - b))
    (hJ : J = Js + D)
    (Jp : 0 < J)
    (hγ : γ = a - b + ha2 / 2)
    (hE : E = B * τ - (k + 0.74 * (1 - X)) * w - 2 * max (6e-2 - γ) 0)
    (hF : F = (A / q - 0.74) * M + (0.74 * D - A * D ^ 2 / (2 * q * J)) - 0.74 * (a - b - (1 - a)) + k * (1 - a) - ell + E)
    (kn : 5 / 12 + 1.625 * e ≤ k * (1 - a))
    (ellv : ell ≤ min (0.505 + 0.25 * x) (0.54 + 0.14 * x) - 0.42 * ((a - b) / a) * e)
    (dn0 : 0 ≤ a - b - (1 - a))
    (qk : k + 0.74 * (1 - X) ≤ 1.99 - 1.365 * q + 1.64 * e)
    (kk0 : 0 ≤ k + 0.74 * (1 - X))
    (hP : P = max (-hb2) 0)
    (P0 : 0 ≤ P)
    (u0 : 0 < u)
    (Xw0 : 0 ≤ X * w)
    (P106 : P ≤ 1.06)
    (Lb : r9Lb (hb2 / 2) = 0.38 + 0.95 * P + 1.60 * max (P - 0.54) 0)
    (eight : (1 + 1.5 * e) * (1.108 * (1 - x) + 1.326 * x + 0.177 * x * (1 - x)) - 0.461 * (1 - x) * P - 0.776 * (1 - x) * max (P - 0.54) 0 ≤ B)
    (hM00 : M00 = (√(1 / 3) - √(0.617 * q)) ^ 2)
    (hN : N = 0.334 - 0.375 * √q - 0.20 * q)
    (seven : M - D ≤ M00 + N * x + 1.2 * q * e)
    (g1 : 0 ≤ 1 - u)
    (g2 : 1 - u ≤ 1)
    (hw' : w ≤ q ^ ((1 + x) / 2) * (τ - (1 - x) / 2 * ((1 - u) * τ)))
    (d149 : 0 < 1.49 - q)
    (hbneg : ∀ (K : ℝ), (q / (1.49 - q) - K * e) * (1 - w) ≤ 1 - u → -hb2 ≤ 2 / 3 + M00 + N * x - q / (1.49 - q) * (1 - w) - 1.85 * q * w + e * (-1 + 1.2 * q + K * (1 - w) + 1.12 * q * w))
    (q3 : q < 0.30) : 0 < F := by
  have q30 : q ≤ 0.30 := q3.le
  have hg := r9p_g0 (K := 0.34) ha ha' q0 q46 w1 hmom (by
    nlinarith only [q30, q0, sq_nonneg (q - 0.30)])
  rw [← he] at hg
  have hbn := hbneg 0.34 hg
  have e24 : e * (-1 + 1.2 * q + 0.34 * (1 - w) + 1.12 * q * w) ≤ 0 := by
    refine mul_nonpos_of_nonneg_of_nonpos e0 ?_
    have := mul_le_mul_of_nonneg_right (show 1.12 * q ≤ 0.34 by linarith) w0.le
    linarith
  have s1 : sqrt q ≤ 0.5478 := by rw [sqrt_le_left (by norm_num)]; norm_num; linarith
  have N0 : 0 ≤ N := by rw [hN]; linarith
  have M00n : 0 ≤ M00 := by rw [hM00]; exact sq_nonneg _
  have G00 : 0 ≤ q / (1.49 - q) := div_nonneg q0.le d149.le
  have G01 : q / (1.49 - q) ≤ 0.253 := by rw [div_le_iff₀ d149]; linarith
  set H := 2/3 + M00 + N * x - q / (1.49 - q) * (1 - w) - 1.85 * q * w with hH
  clear_value H
  have H0 : 0 ≤ H := by
    have h1 := mul_le_mul_of_nonneg_right (show q / (1.49 - q) ≤ 0.555 by linarith) (show 0 ≤ 1 - w by linarith)
    have h2 := mul_le_mul_of_nonneg_right (show 1.85 * q ≤ 0.555 by linarith) w0.le
    have := mul_nonneg N0 x0
    rw [hH]; linarith
  have D00 : 0 ≤ D := by rw [eD]; exact mul_nonneg (by linarith only [q0]) dn0
  have PH : P ≤ H := by rw [hP]; exact max_le (by linarith) H0
  have fif := r9p_fifteen (q := q) (x := x) (e := e) (τ := τ) (g := 1 - u) (w := w) (B := B) (P := P)
    (k := k + 0.74 * (1 - X)) q0 q30 x0 x1 e0 τ0 w0.le w1 hg g1 g2 hw' kk0 qk (H := H) PH eight
  have low := r9p_low (q := q) (x := x) (w := w) q0 q30 x0 x1 w0.le w1
  simp only at low
  rw [← hM00, ← hN, ← hH] at low
  have y0 : 0 ≤ 1 - x := by linarith
  have Φ := mul_le_mul_of_nonneg_right low τ0.le
  have main := Φ.trans fif
  have conc := mul_le_mul_of_nonneg_left (r9p_Cconc (q := q) w0.le w1) y0
  -- `τ ≥ w / √q`
  have τw : w ≤ sqrt q * τ := by
    have h1 : q ^ ((1 + x) / 2) ≤ sqrt q := by
      rw [sqrt_eq_rpow]
      exact rpow_le_rpow_of_exponent_ge q0 (by linarith) (by linarith)
    have h2 : τ - (1 - x) / 2 * ((1 - u) * τ) ≤ τ := by
      have := mul_nonneg (show 0 ≤ (1 - x) / 2 by linarith) (mul_nonneg g1 τ0.le)
      linarith
    have h3 := mul_le_mul_of_nonneg_left h2 (rpow_nonneg q0.le ((1 + x) / 2))
    exact (hw'.trans h3).trans (mul_le_mul_of_nonneg_right h1 τ0.le)
  have two : 2 * γ = J + (1 - X) * ((1 - a) - w) := by
    exact r9p_two hγ hJ eha (by rw [hM, eS])
  have dn19 : 1/3 ≤ sqrt ((a - b) * (1 - a)) := by
    refine le_sqrt_of_sq_le ?_
    have := mul_le_mul (show 1/3 ≤ a - b by linarith) (show 1/3 ≤ 1 - a by linarith) (by norm_num) d0.le
    norm_num at this ⊢; linarith
  have J606 : sqrt ((a - b) * (1 - a)) * (0.606 + X) ≤ J := by rw [hJ]; linarith only [Js606, D00]
  have JsamJ : 2 * (sqrt ((a - b) * (1 - a)) * sqrt X) ≤ J := by rw [hJ]; linarith only [Jsam, D00]
  rcases le_or_gt q 0.25 with q25 | q25
  · exact r9p_lo25 q25 q30 q0 q46 x0 x1 e0 e1 τ0 w0 w1 y0 main two J606 X0 X1 ha' a0 (by rw [he]; exact Xu) A0 A1 d3 n3 M3 z2 dn0 dn Jp eD hN (r9p_Dn d0 n0 dn0 (by linarith only [ha', b0])) kn ellv hE hF X177 dn19 τw
  · have X44 : 0.4425 ≤ X := by
      have := mul_le_mul_of_nonneg_left e1 (show 0 ≤ 1.12 * q by linarith only [q0])
      rw [← he] at Xl
      linarith only [Xl, this, q25, q30]
    exact r9p_lo30 q25.le q30 q0 q46 x0 x1 e0 e1 τ0 w0 w1 y0 main two J606 X0 X1 ha' a0 (by rw [he]; exact Xu) A0 A1 d3 n3 M3 z2 dn0 dn Jp eD hN (r9p_Dn d0 n0 dn0 (by linarith only [ha', b0])) kn ellv hE hF Tτ hx X44 τw s1 JsamJ

end
end Smol1
