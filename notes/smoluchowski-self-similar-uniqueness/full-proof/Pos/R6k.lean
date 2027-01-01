import Pos.R6j
import Pos.R6h

/-! The record `r6P` at every point of a profile. -/

open Real

namespace Smol1

/-- correction factor for small `q` -/
noncomputable def r6F (q : ℝ) : ℝ := if q ≤ 0.2 then max 1 (1.41 - 2.1 * q) else 1

lemma r6_Fle {q c : ℝ} (q0 : 0 < q) (c0 : 1 / 3 ≤ c) :
    r6F q * (max q 0.2) ^ (-c) ≤ q ^ (-c) := by
  unfold r6F
  split_ifs with h
  swap
  · rw [max_eq_left (by linarith), one_mul]
  rw [max_eq_right h]
  have m0 : (0:ℝ) < 0.2 := by norm_num
  have t1 : 1 ≤ 0.2 / q := by rw [le_div_iff₀ q0]; linarith
  have t0 : 0 ≤ 0.2 / q := zero_le_one.trans t1
  have F : max 1 (1.41 - 2.1 * q) ≤ (0.2 / q) ^ c := by
    refine le_trans ?_ (rpow_le_rpow_of_exponent_le t1 c0)
    refine max_le (one_le_rpow t1 (by norm_num)) ?_
    have p : 0 ≤ 1.41 - 2.1 * q := by linarith
    have c3 : (1.41 - 2.1 * q) ^ 3 ≤ 0.2 / q := by
      rw [le_div_iff₀ q0]
      nlinarith only [mul_nonneg (sq_nonneg (q - 0.1679)) (show 0 ≤ 0.2 - q by linarith),
        mul_nonneg (sq_nonneg (q - 0.1679)) q0.le, sq_nonneg (q - 0.1679), q0, h]
    have := rpow_le_rpow (pow_nonneg p 3) c3 (show (0:ℝ) ≤ 1 / 3 by norm_num)
    rwa [show (1 / 3 : ℝ) = ((3:ℕ):ℝ)⁻¹ by norm_num, pow_rpow_inv_natCast p (by norm_num),
      show ((3:ℕ):ℝ)⁻¹ = 1 / 3 by norm_num] at this
  have e : (0.2 / q) ^ c * (0.2:ℝ) ^ (-c) = q ^ (-c) := by
    rw [div_rpow m0.le q0.le, rpow_neg m0.le, rpow_neg q0.le]
    have := (rpow_pos_of_pos m0 c).ne'
    field_simp
  rw [← e]
  exact mul_le_mul_of_nonneg_right F (rpow_nonneg m0.le _)

/-- `q^y ≤ 1 - 0.7 y` -/
lemma r6_qy {q y : ℝ} (q0 : 0 < q) (q1 : q ≤ 0.46) (y0 : 0 ≤ y) (y1 : y ≤ 1 / 6) :
    (1 - 0.7 * y)⁻¹ ≤ q ^ (-y) := by
  have p : 0 < 1 - 0.7 * y := by linarith
  have h1 : q ≤ exp (-0.76) := by
    have E := exp_bound' (x := 0.76) (by norm_num) (by norm_num) (n := 7) (by norm_num)
    have E' : exp 0.76 ≤ (0.46:ℝ)⁻¹ := E.trans (by norm_num [Finset.sum_range_succ, Nat.factorial])
    have := inv_anti₀ (exp_pos _) E'
    rw [inv_inv, ← exp_neg] at this
    exact q1.trans this
  have h2 : q ^ y ≤ 1 - 0.7 * y := by
    refine (rpow_le_rpow q0.le h1 y0).trans ?_
    rw [← exp_mul, show -0.76 * y = -(0.76 * y) by ring, exp_neg]
    have Q := quadratic_le_exp_of_nonneg (x := 0.76 * y) (by linarith)
    have P0 : 0 < 1 + 0.76 * y + (0.76 * y) ^ 2 / 2 := by positivity
    refine (inv_anti₀ P0 Q).trans ?_
    rw [inv_le_iff_one_le_mul₀ P0]
    nlinarith only [y0, y1, mul_nonneg y0 (sub_nonneg.2 y1), mul_nonneg (mul_nonneg y0 y0) (sub_nonneg.2 y1)]
  rw [rpow_neg q0.le]
  exact inv_anti₀ (rpow_pos_of_pos q0 _) h2

theorem r6_point {a b d n z x y q w g τ S Ga r M : ℝ} {φ : ℝ → ℝ} (ha : 0.6 ≤ a) (ha' : a ≤ 2 / 3)
    (h2 : 2 * a - 1 ≤ b) (hb : 0 < b) (hab : b < a) (hs : a + b < 1) (p : Pr a b φ) (t : ℝ)
    (hd : d = a - b) (hn : n = 1 - a) (hz : z = d / a) (hx : x = max (0.5 - z) 0) (hy : y = max (z - 0.5) 0)
    (hq : q = Qp a b (dens φ) t) (hw : w = sl b (dens φ) t) (hg : g = 1 - sl a (dens φ) t)
    (hτ : τ = Pp a b (dens φ) t / q) (hS : S = (1 - a ^ 2) * q / Gamma (2 - a))
    (hGa : Ga = Gamma (2 - a)) (hr : r = Gamma (2 - a) / Gamma (2 - b))
    (hM : M = d + S - (d * exp (0.75 * a / (1 - a ^ 2) * (S - d)) + S / exp (0.75 * a / (1 - a ^ 2) * (S - d)))) :
    r6P a b d n z x y q w g τ M S Ga r (((1 - a) * (1 - a / 2) + 1.5 * a * w) / Gamma (2 - a))
      ((max q 0.2) ^ (-(1 / 2) : ℝ)) ((max q 0.2) ^ (-(1 / 3) : ℝ)) (r6F q) (q ^ (-z)) := by
  have A := adm hb hab hs p t
  obtain ⟨bl, bu, dl, du, dn, x1, y1, xε⟩ := r6_geo ha ha' h2 hab hs
  rw [← hd] at dl du dn x1 y1 xε
  rw [← hz, ← hx] at x1 xε
  rw [← hz, ← hy] at y1
  have q0 : 0 < q := by rw [hq]; exact A.Q0
  have q1 : q ≤ 0.46 := by rw [hq]; exact r6_Q46 hb hab hs p t ha ha'
  have w0 : 0 ≤ w := by rw [hw]; exact A.w0.le
  have w1 : w ≤ 1 := by rw [hw]; exact (lt_of_le_of_lt A.wu A.u1).le
  have g0 : 0 ≤ g := by rw [hg]; exact sub_nonneg.2 A.u1.le
  have g1 : g ≤ 1 := by rw [hg]; linarith [A.w0, A.wu]
  have P0 : 0 ≤ τ := by rw [hτ]; exact div_nonneg A.P0.le q0.le
  have x0 : 0 ≤ x := by rw [hx]; exact le_max_right _ _
  have y0 : 0 ≤ y := by rw [hy]; exact le_max_right _ _
  have a0 : (0:ℝ) < a := by linarith
  have z13 : 1 / 3 ≤ z := by rw [hz, le_div_iff₀ a0]; linarith
  have z1 : z ≤ 1 := by rw [hz, div_le_one a0]; linarith
  have zx : z = 1 / 2 - x + y := by
    rcases le_total z 0.5 with h | h
    · rw [hx, hy, max_eq_left (by linarith), max_eq_right (by linarith)]; ring
    · rw [hx, hy, max_eq_right (by linarith), max_eq_left (by linarith)]; ring
  have SS := r6_S ha ha' q0.le
  rw [← hS] at SS
  have Mf := r6_Mf (d := d) (q := q) (S := S) ha ha' dl du q1 SS.1 SS.2.1 rfl
  rw [← hM] at Mf
  have M0 : 0 ≤ M :=
    le_trans (mul_nonneg (mul_nonneg (by norm_num) (by linarith)) (sq_nonneg _)) Mf.2
  have m0 : (0:ℝ) < max q 0.2 := lt_of_lt_of_le q0 (le_max_left _ _)
  have m1 : max q 0.2 ≤ 1 := max_le (by linarith) (by norm_num)
  have F1 : 1 ≤ r6F q := by
    unfold r6F; split_ifs
    exacts [le_max_left _ _, le_rfl]
  have es : ∀ c : ℝ, exp (-(c * (-log (max q 0.2) / 6))) = (max q 0.2) ^ (c / 6) := by
    intro c; rw [rpow_def_of_pos m0]; congr 1; ring
  have Fa : r6F q * (max q 0.2) ^ (-(1 / 2) : ℝ) * exp (-(6 * x * (-log (max q 0.2) / 6))) ≤ q ^ (-(1 / 2 - x)) := by
    rw [es, mul_assoc, ← rpow_add m0, show (-(1 / 2) : ℝ) + 6 * x / 6 = -(1 / 2 - x) by ring]
    exact r6_Fle q0 (by linarith)
  have Fy : y ≠ 0 → r6F q * (max q 0.2) ^ (-(1 / 2) : ℝ) * (1 - 0.7 * y)⁻¹ ≤ q ^ (-z) := by
    intro h
    have x00 : x = 0 := by
      rcases le_total z 0.5 with h' | h'
      · exact absurd (by rw [hy, max_eq_right (by linarith)]) h
      · rw [hx, max_eq_right (by linarith)]
    have e : q ^ (-z) = q ^ (-(1 / 2) : ℝ) * q ^ (-y) := by
      rw [← rpow_add q0]; congr 1; rw [zx, x00]; ring
    rw [e]
    exact mul_le_mul (r6_Fle q0 (by norm_num)) (r6_qy q0 q1 y0 y1) (inv_nonneg.2 (by linarith))
      (rpow_nonneg q0.le _)
  have T : ∀ κ, κ = 1 ∨ (q ≤ 0.32 ∧ κ = 1 + 1.08 * x) → 1.14 * (1 + 2 * x) * κ * q ≤ τ ∧
      1.14 * (1 + 2 * x) * κ * q * (1 - w) ^ 2 ≤ g * τ := by
    intro κ hκ
    rw [hτ, hq, hw, hg]
    rw [hq] at hκ
    exact r6_tau ha ha' h2 hb hab hs p t (by rw [hx, hz, hd]) hκ
  have mlog : -log (max q 0.2) / 6 ≤ 0.269 := by
    have E : (5:ℝ) ≤ exp 1.614 := by
      rw [show (1.614:ℝ) = 1 + 0.614 by norm_num, exp_add]
      have h1 := exp_one_gt_d9.le
      have h2 := sum_le_exp_of_nonneg (by norm_num : (0:ℝ) ≤ 0.614) 6
      refine le_trans ?_ (mul_le_mul h1 h2 (Finset.sum_nonneg fun i _ => by positivity) (exp_pos _).le)
      norm_num [Finset.sum_range_succ, Nat.factorial]
    have : exp (-1.614) ≤ max q 0.2 := by
      refine le_trans ?_ (le_max_right _ _)
      rw [exp_neg]
      exact (inv_anti₀ (by norm_num) E).trans (by norm_num)
    have := (le_log_iff_exp_le m0).2 this
    linarith
  exact
    { a0 := ha, a1 := ha', ed := hd, en := hn, ez := hz, ex := hx, ey := hy, dn := by rw [hn]; exact dn
      ab := by rw [hd]; linarith
      dl := dl, x1 := x1, y1 := y1, xε := xε, q0 := q0, q1 := q1, w0 := w0, w1 := w1, g0 := g0
      τ0 := P0, M0 := M0, M1 := Mf.1, Sε := SS.2.2, S73 := SS.2.1, S0 := SS.1, hM := Mf.2
      Ga0 := by rw [hGa]; exact (r6_Ga ha ha').1
      r0 := by
        rw [hr]
        refine r6_ratio ha ha' bl h2 hs y0 y1 (by rw [hy, hz, hd]; exact le_max_left _ _) ?_
        rw [hy, hz, hd]
        rcases le_total ((a - b) / a - 0.5) 0 with h | h
        · exact Or.inl (max_eq_right h)
        · exact Or.inr (max_eq_left h)
      r1 := by rw [hr]; exact r6_r1 ha ha' bl bu
      L1 := r6_L ha ha' w0 w1
      α0 := rpow_nonneg m0.le _
      αβ := by
        have h := es 1
        rw [one_mul] at h
        rw [h, ← rpow_add m0]; norm_num
      F1 := F1
      Fα := by
        refine Fa.trans (rpow_le_rpow_of_exponent_ge q0 (by linarith) ?_)
        rw [zx]; linarith
      Fq := Fy
      Fq' := fun h => le_trans (mul_le_mul_of_nonneg_right
        (le_mul_of_one_le_left (rpow_nonneg m0.le _) F1) (inv_nonneg.2 (by linarith))) (Fy h)
      s0 := div_nonneg (neg_nonneg.2 (log_nonpos m0.le m1)) (by norm_num)
      s1 := mlog
      tχ := fun κ hκ => by
        have c1 : 1 ≤ q ^ (-z) := one_le_rpow_of_pos_of_le_one_of_nonpos q0 (by linarith) (by linarith)
        refine le_trans ?_ c1
        have X : 1 + 2 * x ≤ 4 / 3 := by linarith
        rcases hκ with h | ⟨q2, h⟩
        · rw [h]
          have := mul_le_mul (show 1.14 * (1 + 2 * x) ≤ 1.52 by linarith) q1 q0.le (by norm_num)
          linarith
        · rw [h]
          have m := mul_le_mul (show 1.14 * (1 + 2 * x) ≤ 1.52 by linarith)
            (show 1 + 1.08 * x ≤ 1.18 by linarith) (by linarith) (by norm_num)
          have := mul_le_mul m q2 q0.le (by norm_num)
          linarith
      tτ := fun κ hκ => (T κ hκ).1
      tg := fun κ hκ => (T κ hκ).2
      hτ := by
        have W : w ≤ Pp a b (dens φ) t * ((1 - g) / q) ^ (1 - z) := by
          have e1 : (1:ℝ) - z = b / a := by rw [hz, hd]; field_simp; ring
          have e2 : 1 - g = sl a (dens φ) t := by rw [hg]; ring
          rw [e1, e2, hw, hq]; exact A.wP
        have k := r6_wP (q := q) (P := Pp a b (dens φ) t) (u := 1 - g) (w := w) (z := z) q0 A.P0.le
          (by linarith) (by linarith) (by linarith) z1 W
        rw [hτ]
        rw [show 1 - (1 - g) = g by ring] at k
        linear_combination k }

end Smol1
