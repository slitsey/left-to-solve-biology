import Pos.R9P1
/-! R9.1 of the paper: display (1) on a profile, and the moment estimate used in R9.4. -/
open MeasureTheory Set Filter Topology Real Bio.smoluchowski_self_similar_uniqueness
namespace Smol1
noncomputable section

/-- the paper's `T` of R9.1 -/
def r9T1 (a b q : ℝ) : ℝ := r9T0 a b q * (1 - (0.25 + 0.06 * (3 * (a - b) - 1)) * (q / 0.44) ^ 3) ^ (-(a - b))

/-- `beta ≥ .70 + .17 v` -/
lemma r9p_beta {a b : ℝ} (ha : 0.6 ≤ a) (ha' : a ≤ 2/3) (b0 : 0 < b) (hb : b ≤ 2 * a - 1) :
    0.70 + 0.17 * (3 * (a - b) - 1) ≤ (1 - b) * (3 - a) / ((2 - b) * (2 - a)) := by
  obtain ⟨n, hn⟩ : ∃ n, n = 1 - a := ⟨_, rfl⟩
  obtain ⟨d, hd⟩ : ∃ d, d = a - b := ⟨_, rfl⟩
  have n0 : 1/3 ≤ n := by linarith
  have n1 : n ≤ 0.4 := by rw [hn]; norm_num; linarith
  have d0 : 1/3 ≤ d := by linarith
  have d1 : d ≤ 2/3 := by linarith
  rw [← hd, show 1 - b = n + d by rw [hn, hd]; ring, show 3 - a = 2 + n by rw [hn]; ring,
    show 2 - b = 1 + (n + d) by rw [hn, hd]; ring, show 2 - a = 1 + n by rw [hn]; ring,
    le_div_iff₀ (mul_pos (by linarith) (by linarith))]
  -- first minimise in `n`, then in `d`
  have step : 7 * (1/3 + d) * ((1 + (n + d)) * (1 + n)) ≤ (n + d) * (2 + n) * (4 * (4/3 + d)) := by
    have e : (n + d) * (2 + n) * (4 * (4/3 + d)) - 7 * (1/3 + d) * ((1 + (n + d)) * (1 + n))
        = (n - 1/3) * ((9 - 3 * d) * n + (-3 * d ^ 2 + 15 * d + 7) ) * 1 + (n - 1/3) * ((d * (2/3) + 0) * 0)
          + (n - 1/3) * ((n) * 0) + ((n + d) * (2 + n) * (4 * (4/3 + d)) - 7 * (1/3 + d) * ((1 + (n + d)) * (1 + n))
            - (n - 1/3) * ((9 - 3 * d) * n + (-3 * d ^ 2 + 15 * d + 7))) := by ring
    have t := mul_nonneg (show 0 ≤ n - 1/3 by linarith) (show 0 ≤ d * n from mul_nonneg (by linarith) (by linarith))
    have t2 := mul_nonneg (show 0 ≤ n - 1/3 by linarith) (show 0 ≤ d by linarith)
    have t3 := mul_nonneg (show 0 ≤ n - 1/3 by linarith) (show 0 ≤ n by linarith)
    have t4 := mul_nonneg (show 0 ≤ n - 1/3 by linarith) (mul_nonneg (show (0:ℝ) ≤ d by linarith) (show (0:ℝ) ≤ d by linarith))
    nlinarith only [t, t2, t3, t4, n0, n1, d0, d1]
  have conc : (0.70 + 0.17 * (3 * d - 1)) * (4 * (4/3 + d)) ≤ 7 * (1/3 + d) := by
    nlinarith only [mul_nonneg (show 0 ≤ d - 1/3 by linarith) (show 0 ≤ 2/3 - d by linarith), d0, d1]
  have D : 0 ≤ (1 + (n + d)) * (1 + n) := mul_nonneg (by linarith) (by linarith)
  have h1 := mul_le_mul_of_nonneg_right conc D
  refine le_of_mul_le_mul_right ?_ (show (0:ℝ) < 4 * (4/3 + d) by linarith)
  linarith only [h1, step]

/-- `beta / A ≥ (.25 + .06 v)(q/.44)^3` -/
lemma r9p_betaA {a b q : ℝ} (ha : 0.6 ≤ a) (ha' : a ≤ 2/3) (b0 : 0 < b) (hb : b ≤ 2 * a - 1) (q0 : 0 < q)
    (qZ : q ≤ r6Z a) :
    (0.25 + 0.06 * (3 * (a - b) - 1)) * (q / 0.44) ^ 3
      ≤ (1 - b) * (3 - a) / ((2 - b) * (2 - a)) * (q / (r6Z a * (2 - a))) ^ (1 / (1 - a)) := by
  have Z0 : 0 < r6Z a := q0.trans_le qZ
  have Z46 := r6_Z46 ha ha'
  have n0 : 0 < 1 - a := by linarith
  have na : 0 < 2 - a := by linarith
  have e3 : 1 / (1 - a) ≤ 3 := by rw [div_le_iff₀ n0]; linarith
  have A : (3 * q / (4 * 0.46)) ^ 3 ≤ (q / (r6Z a * (2 - a))) ^ (1 / (1 - a)) := by
    have qz1 : q / r6Z a ≤ 1 := (div_le_one Z0).2 qZ
    have h1 : (q / 0.46) ^ 3 ≤ (q / r6Z a) ^ (1 / (1 - a)) := by
      have m : (q / 0.46) ^ 3 ≤ (q / r6Z a) ^ 3 :=
        pow_le_pow_left₀ (div_nonneg q0.le (by norm_num)) (div_le_div_of_nonneg_left q0.le Z0 Z46) 3
      refine m.trans ?_
      rw [← rpow_natCast]
      exact rpow_le_rpow_of_exponent_ge (div_pos q0 Z0) qz1 (by exact_mod_cast e3)
    have h2 : (3/4 : ℝ) ^ 3 ≤ (2 - a)⁻¹ ^ (1 / (1 - a)) := by
      have l43 : log (1 + (1 - a)) / (1 - a) ≤ 3 * log (4/3) := by
        have c := strictConcaveOn_log_Ioi.concaveOn.2 (show (1:ℝ) ∈ Ioi (0:ℝ) by norm_num)
          (show 1 + (1 - a) ∈ Ioi (0:ℝ) by show 0 < 1 + (1 - a); linarith)
          (show 0 ≤ 1 - 1 / (3 * (1 - a)) by
            rw [sub_nonneg, div_le_one (by linarith)]; linarith)
          (show 0 ≤ 1 / (3 * (1 - a)) from div_nonneg (by norm_num) (by linarith)) (by ring)
        simp only [smul_eq_mul, log_one, mul_zero, zero_add, mul_one] at c
        rw [show 1 - 1 / (3 * (1 - a)) + 1 / (3 * (1 - a)) * (1 + (1 - a)) = 4/3 by field_simp; ring] at c
        have e : log (1 + (1 - a)) / (1 - a) = 3 * (1 / (3 * (1 - a)) * log (1 + (1 - a))) := by field_simp
        rw [e]; linarith only [c]
      rw [show 1 + (1 - a) = 2 - a by ring] at l43
      rw [rpow_def_of_pos (inv_pos.2 na), log_inv, ← exp_log (show (0:ℝ) < (3/4)^3 by norm_num), exp_le_exp,
        log_pow, show (3/4 : ℝ) = (4/3)⁻¹ by norm_num, log_inv]
      have e : -log (2 - a) * (1 / (1 - a)) = -(log (2 - a) / (1 - a)) := by ring
      rw [e]; push_cast; linarith only [l43]
    have e : q / (r6Z a * (2 - a)) = (q / r6Z a) * (2 - a)⁻¹ := by field_simp
    rw [e, mul_rpow (div_nonneg q0.le Z0.le) (inv_nonneg.2 na.le),
      show (3 * q / (4 * 0.46)) ^ 3 = (q / 0.46) ^ 3 * (3/4) ^ 3 by ring]
    exact mul_le_mul h1 h2 (by norm_num) (rpow_nonneg (div_nonneg q0.le Z0.le) _)
  have B := r9p_beta ha ha' b0 hb
  have v0 : 0 ≤ 3 * (a - b) - 1 := by linarith
  have v1 : 3 * (a - b) - 1 ≤ 1 := by linarith
  have C : (0.25 + 0.06 * (3 * (a - b) - 1)) * (q / 0.44) ^ 3
      ≤ (0.70 + 0.17 * (3 * (a - b) - 1)) * (3 * q / (4 * 0.46)) ^ 3 := by
    have e1 : (q / 0.44) ^ 3 = q ^ 3 * (1 / 0.44 ^ 3) := by ring
    have e2 : (3 * q / (4 * 0.46)) ^ 3 = q ^ 3 * (3 ^ 3 / (4 * 0.46) ^ 3) := by ring
    rw [e1, e2]
    have q3 : 0 ≤ q ^ 3 := pow_nonneg q0.le 3
    have k : (0.25 + 0.06 * (3 * (a - b) - 1)) * (1 / 0.44 ^ 3)
        ≤ (0.70 + 0.17 * (3 * (a - b) - 1)) * (3 ^ 3 / (4 * 0.46) ^ 3) := by
      norm_num; linarith only [v0, v1]
    have := mul_le_mul_of_nonneg_left k q3
    linarith only [this]
  exact C.trans (mul_le_mul B A (pow_nonneg (div_nonneg (by linarith) (by norm_num)) 3)
    (le_trans (by linarith only [v0]) B))

/-- `M_1 ≤ 3.2` and the moment estimate of R2 -/
lemma r9p_mom {a b P Q u w M : ℝ} (A : Adm a b P Q u w M) (ha : 0.6 ≤ a) (ha' : a ≤ 2/3) (b0 : 0 < b)
    (hb : b ≤ 2 * a - 1) (Q46 : Q ≤ 0.46) : Q / ((3.2:ℝ) ^ (1 - a) - Q) * (1 - w) ≤ 1 - u := by
  have n0 : 0 < 1 - a := by linarith
  have w1 : w < 1 := A.wu.trans_lt A.u1
  have b3 : b ≤ 1/3 := by linarith
  have m0 : 0 < 1 - b := by linarith
  have P2 : P ≤ (2:ℝ) ^ (-b) := by
    by_contra h
    have h' := not_le.1 h
    have h2 : (2:ℝ) ^ (1 - b) ≤ 2 * P := by
      rw [show 1 - b = 1 + -b by ring, rpow_add two_pos, rpow_one]; linarith
    have h3 : (2:ℝ) ^ b ≤ (2 * P) ^ (b / (1 - b)) := by
      have e : (2:ℝ) ^ b = ((2:ℝ) ^ (1 - b)) ^ (b / (1 - b)) := by
        rw [← rpow_mul two_pos.le]; congr 1; field_simp
      rw [e]
      exact rpow_le_rpow (rpow_nonneg two_pos.le _) h2 (div_nonneg b0.le m0.le)
    have h4 : 1 < P * (2 * P) ^ (b / (1 - b)) := by
      have e : (2:ℝ) ^ (-b) * 2 ^ b = 1 := by rw [← rpow_add two_pos]; simp
      calc (1:ℝ) = (2:ℝ) ^ (-b) * 2 ^ b := e.symm
        _ < P * 2 ^ b := mul_lt_mul_of_pos_right h' (rpow_pos_of_pos two_pos _)
        _ ≤ _ := mul_le_mul_of_nonneg_left h3 A.P0.le
    linarith [A.Pw]
  have M32 : M ≤ 3.2 := by
    by_contra h
    have h' := not_le.1 h
    have M1 : (1:ℝ) ≤ M := by linarith
    have hM := A.M2
    rw [max_eq_right M1] at hM
    have frac : 0 ≤ 2 * (1 - u) * (1 - w) / (2 - u - w) :=
      div_nonneg (mul_nonneg (by linarith [A.u1]) (by linarith)) (by linarith [A.u1])
    set y := M ^ (1/3 : ℝ) with hy
    have y0 : 0 ≤ y := rpow_nonneg (by linarith) _
    have y3 : y ^ 3 = M := by
      rw [hy, ← rpow_mul_natCast (by linarith)]; norm_num
    have yl : 1.4736 ≤ y := by
      refine le_of_pow_le_pow_left₀ (n := 3) (by norm_num) y0 ?_
      rw [y3]; norm_num; linarith
    have c13 : ((1:ℝ)/2) ^ (1/3 : ℝ) ≤ 0.7938 := by
      refine le_of_pow_le_pow_left₀ (n := 3) (by norm_num) (by norm_num) ?_
      rw [← rpow_mul_natCast (by norm_num)]; norm_num
    have h1 : P * M ^ b ≤ 0.7938 * y := by
      have e1 : (2:ℝ) ^ (-b) * M ^ b = (M / 2) ^ b := by
        rw [div_rpow (by linarith) two_pos.le, rpow_neg two_pos.le]; ring
      have e2 : (M / 2) ^ (1/3 : ℝ) = ((1:ℝ)/2) ^ (1/3 : ℝ) * y := by
        rw [hy, ← mul_rpow (by norm_num) (by linarith)]; ring_nf
      calc P * M ^ b ≤ (2:ℝ) ^ (-b) * M ^ b := mul_le_mul_of_nonneg_right P2 (rpow_nonneg (by linarith) _)
        _ = (M / 2) ^ b := e1
        _ ≤ (M / 2) ^ (1/3 : ℝ) := rpow_le_rpow_of_exponent_le (by linarith) b3
        _ = _ := e2
        _ ≤ _ := mul_le_mul_of_nonneg_right c13 y0
    have h2 : Q * M ^ a ≤ 0.46 * y ^ 2 := by
      have e : y ^ 2 = M ^ (2/3 : ℝ) := by
        rw [hy, ← rpow_mul_natCast (by linarith)]; norm_num
      rw [e]
      exact mul_le_mul Q46 (rpow_le_rpow_of_exponent_le M1 ha') (rpow_nonneg (by linarith) _) (by norm_num)
    have poly : 1 + 0.7938 * y + 0.46 * y ^ 2 < y ^ 3 := by
      have s := mul_le_mul_of_nonneg_left yl y0
      have t := mul_le_mul_of_nonneg_left s y0
      have : 0 ≤ (y - 1.4736) * (y ^ 2 + 1.0136 * y + 0.69985) :=
        mul_nonneg (by linarith) (by positivity)
      nlinarith only [this, yl]
    linarith only [hM, frac, h1, h2, poly, y3]
  have p1 : (1:ℝ) ≤ (3.2:ℝ) ^ (1 - a) := one_le_rpow (by norm_num) n0.le
  have den : 0 < (3.2:ℝ) ^ (1 - a) - Q := by linarith
  have I := A.I1.trans (mul_le_mul_of_nonneg_right (rpow_le_rpow A.M0.le M32 n0.le)
    (show 0 ≤ 1 - u by linarith [A.u1]))
  rw [div_mul_eq_mul_div, div_le_iff₀ den]
  linarith only [I]

/-- display (1) on a profile -/
theorem r9p_one {a b : ℝ} {φ : ℝ → ℝ} (hb : 0 < b) (hab : b < a) (hs : a + b < 1) (p : Pr a b φ)
    (ha : 0.6 ≤ a) (ha' : a ≤ 2/3) (hb2 : b ≤ 2 * a - 1) (t : ℝ) (qZ : ∀ t, Qp a b (dens φ) t ≤ r6Z a) :
    let q := Qp a b (dens φ) t
    let τ := Pp a b (dens φ) t / q
    let u := sl a (dens φ) t
    let w := sl b (dens φ) t
    r9T1 a b q ≤ τ ∧ r9T0 a b q * (1 - w) ^ (1 + 3 * (a - b)) ≤ (1 - u) * τ ∧
      w ≤ q ^ ((a - b) / a) * (τ - (1 - (a - b) / a) * ((1 - u) * τ)) ∧
      q / ((3.2:ℝ) ^ (1 - a) - q) * (1 - w) ≤ 1 - u := by
  intro q τ u w
  have A := Smol1.adm hb hab hs p t
  have Q0 : 0 < q := A.Q0
  have qz : q ≤ r6Z a := qZ t
  have Z0 : 0 < r6Z a := Q0.trans_le qz
  have Z46 := r6_Z46 ha ha'
  have P := p.wp
  have := P.sfin
  have a0 : 0 < a := by linarith
  have n0 : 0 < 1 - a := by linarith
  have d0 : 0 < a - b := by linarith
  have w1 : w < 1 := A.wu.trans_lt A.u1
  have T00 : 0 ≤ r9T0 a b q := by
    unfold r9T0
    exact mul_nonneg (div_nonneg (by linarith) (by linarith)) (rpow_nonneg (div_nonneg Q0.le (by norm_num)) _)
  have TT : r9T0 a b q ≤ r9T a b q := r9_T0le ha ha' hb hb2 Q0 qz
  have c := Smol1.chord hb hab hs p (L := 1 / r6Z a) (one_div_pos.2 Z0)
    (fun s => by rw [one_div_one_div]; exact qZ s) t
  have eL : 1 / r6Z a * Qp a b (dens φ) t = q / r6Z a := by show _ = Qp a b (dens φ) t / r6Z a; ring
  rw [eL] at c
  refine ⟨?_, ?_, ?_, r9p_mom A ha ha' hb hb2 (qz.trans Z46)⟩
  · have m : ∀ r, 1 ≤ r → r ≤ 3 → HasMom (dens φ) r := fun r => ad_mom hb hab hs P
    have ia := m (1 + a) (by linarith) (by linarith)
    have ib := m (1 + b) (by linarith) (by linarith)
    have s0 := exp_pos t
    obtain ⟨s, hsdef⟩ : ∃ s, s = exp t := ⟨_, rfl⟩
    rw [← hsdef] at s0
    have A0 := ra_tr_pos P s0 ia
    have B0 := ra_tr_pos P s0 ib
    have hQ : q = Tr (dens φ) b s / s ^ a := by
      show Qp a b (dens φ) t = _
      rw [ad_Qp, ← hsdef]
    have eτ : τ = Tr (dens φ) a s * (s ^ a / s ^ b) / Tr (dens φ) b s := by
      show Pp a b (dens φ) t / q = _
      rw [ad_Pp, hQ, ← hsdef]
      have := rpow_pos_of_pos s0 a
      have := rpow_pos_of_pos s0 b
      field_simp
    have hL : ∀ v, 0 < v → Tr (dens φ) b v ≤ v ^ a / (1 / r6Z a) := by
      intro v v0
      have h := qZ (log v)
      rw [ad_Qp, exp_log v0, div_le_iff₀ (rpow_pos_of_pos v0 a)] at h
      rwa [div_div_eq_mul_div, div_one, mul_comm]
    have eB : Tr (dens φ) b s = q * s ^ a := by
      rw [hQ]; have := rpow_pos_of_pos s0 a; field_simp
    have n2 : 0 < 2 - a := by linarith
    set y := (2 - a) * r6Z a / q with hy
    have y1 : 1 < y := by
      rw [hy, one_lt_div Q0]
      have := mul_lt_mul_of_pos_right (show 1 < 2 - a by linarith) Z0
      linarith
    have y0 : 0 < y := one_pos.trans y1
    have eT : ((2 - a) * (s / (1 / r6Z a)) / Tr (dens φ) b s) ^ (1 / (1 - a)) = s * y ^ (1 / (1 - a)) := by
      have e : (2 - a) * (s / (1 / r6Z a)) / Tr (dens φ) b s = s ^ (1 - a) * y := by
        rw [eB, hy, rpow_sub s0, rpow_one]
        have := rpow_pos_of_pos s0 a
        field_simp
      rw [e, mul_rpow (rpow_nonneg s0.le _) y0.le, ← rpow_mul s0.le,
        show (1 - a) * (1 / (1 - a)) = 1 by field_simp, rpow_one]
    have sT : s < ((2 - a) * (s / (1 / r6Z a)) / Tr (dens φ) b s) ^ (1 / (1 - a)) := by
      rw [eT]
      exact lt_mul_of_one_lt_right s0 (one_lt_rpow y1 (div_pos one_pos n0))
    have ex : ∀ x : ℝ, 0 < x → x ^ b * x ^ (a - b) = x ^ a := fun x hx => by
      rw [← rpow_add hx]; ring_nf
    have e : (fun x => k0 (s * x) * x ^ a) =ᵐ[dens φ] fun x => k0 (s * x) * x ^ b * x ^ (a - b) :=
      P.pos.mono fun x hx => by simp only [mul_assoc, ex x hx]
    have h := r9p_chord (ρ := fun x => k0 (s * x) * x ^ b) (A := Tr (dens φ) b s) hb hab hs P s0
      (one_div_pos.2 Z0) hL (by unfold k0; fun_prop)
      (fun x hx => ⟨mul_nonneg (k0_nonneg (mul_pos s0 hx).le) (rpow_nonneg hx.le _), le_rfl⟩)
      (Tr_int P.pos s0 ib) rfl B0 ((Tr_int P.pos s0 ia).congr e) sT
    rw [show (∫ x, k0 (s * x) * x ^ b * x ^ (a - b) ∂dens φ) = Tr (dens φ) a s from (integral_congr_ae e).symm,
      eT] at h
    have esT : s / (s * y ^ (1 / (1 - a))) = (q / (r6Z a * (2 - a))) ^ (1 / (1 - a)) := by
      rw [show q / (r6Z a * (2 - a)) = y⁻¹ by rw [hy, inv_div]; ring, inv_rpow y0.le]
      field_simp
    rw [esT] at h
    have eP : (Tr (dens φ) b s * (1 / r6Z a) / ((2 - a) * s)) ^ ((a - b) / (1 - a))
        = (q / r6Z a) ^ ((a - b) / (1 - a)) * (2 - a) ^ (-((a - b) / (1 - a))) * (s ^ a / s ^ b)⁻¹ := by
      have e : Tr (dens φ) b s * (1 / r6Z a) / ((2 - a) * s) = (q / r6Z a) * (2 - a)⁻¹ * s ^ (a - 1) := by
        rw [eB, rpow_sub s0, rpow_one]
        field_simp
      have qZ0 : 0 ≤ q / r6Z a := div_nonneg Q0.le Z0.le
      rw [e, mul_rpow (mul_nonneg qZ0 (inv_nonneg.2 n2.le)) (rpow_nonneg s0.le _),
        mul_rpow qZ0 (inv_nonneg.2 n2.le), ← rpow_mul s0.le, inv_rpow n2.le, ← rpow_neg n2.le]
      congr 1
      rw [show (a - 1) * ((a - b) / (1 - a)) = -(a - b) by field_simp; ring, rpow_neg s0.le, rpow_sub s0]
    rw [eP] at h
    have hB := r9p_betaA ha ha' hb hb2 Q0 qz
    set X := (1 - b) * (3 - a) / ((2 - b) * (2 - a)) * (q / (r6Z a * (2 - a))) ^ (1 / (1 - a)) with hX
    set Y := (0.25 + 0.06 * (3 * (a - b) - 1)) * (q / 0.44) ^ 3 with hY
    have X1 : X < 1 := by
      have g1 : (q / (r6Z a * (2 - a))) ^ (1 / (1 - a)) < 1 := by
        refine rpow_lt_one (div_nonneg Q0.le (mul_nonneg Z0.le n2.le)) ?_ (div_pos one_pos n0)
        rw [div_lt_one (mul_pos Z0 n2)]
        have := mul_lt_mul_of_pos_left (show 1 < 2 - a by linarith) Z0
        linarith
      have g2 : (1 - b) * (3 - a) / ((2 - b) * (2 - a)) ≤ 1 := by
        rw [div_le_one (mul_pos (by linarith) n2)]
        have : (2 - b) * (2 - a) - (1 - b) * (3 - a) = 1 - a + b := by ring
        linarith
      have g3 := mul_le_mul_of_nonneg_right g2 (rpow_nonneg (div_nonneg Q0.le (mul_nonneg Z0.le n2.le))
        (1 / (1 - a)))
      rw [← hX, one_mul] at g3
      exact g3.trans_lt g1
    have J : (1 - Y) ^ (-(a - b)) ≤ (1 - X) ^ (-(a - b)) :=
      rpow_le_rpow_of_nonpos (by linarith) (by linarith) (by linarith)
    have T1le : r9T1 a b q ≤ r9T a b q * (1 - X) ^ (-(a - b)) := by
      unfold r9T1
      rw [← hY]
      exact mul_le_mul TT J (rpow_nonneg (by linarith) _) (T00.trans TT)
    refine T1le.trans ?_
    rw [eτ, le_div_iff₀ B0]
    refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_right h
      (div_pos (rpow_pos_of_pos s0 a) (rpow_pos_of_pos s0 b)).le)
    unfold r9T
    have := rpow_pos_of_pos s0 a
    have := rpow_pos_of_pos s0 b
    rw [inv_div]
    field_simp
  · have c2 : r9T a b q * (1 - w) ^ ((1 - b) / (1 - a)) ≤ (1 - u) * τ := c.2
    refine le_trans (mul_le_mul TT ?_ (rpow_nonneg (by linarith) _) (T00.trans TT)) c2
    refine rpow_le_rpow_of_exponent_ge (by linarith) (by linarith [A.w0]) ?_
    rw [div_le_iff₀ n0]
    have := mul_le_mul_of_nonneg_left (show 1/3 ≤ 1 - a by linarith) (show 0 ≤ 3 * (a - b) by linarith)
    linarith only [this]
  · have u0 : 0 < u := A.w0.trans_le A.wu
    have hba : b / a ≤ 1 := (div_le_one a0).2 hab.le
    have bern : u ^ (b / a) ≤ 1 - b / a * (1 - u) := by
      have h := rpow_one_add_le_one_add_mul_self (s := u - 1) (by linarith) (div_nonneg hb.le a0.le) hba
      rw [add_sub_cancel] at h
      linarith
    have h := A.wP
    have e : Pp a b (dens φ) t * (u / q) ^ (b / a) = q ^ ((a - b) / a) * (τ * u ^ (b / a)) := by
      have e1 : Pp a b (dens φ) t = τ * q := by
        show _ = Pp a b (dens φ) t / q * q
        rw [div_mul_cancel₀ _ Q0.ne']
      have e2 : q ^ ((a - b) / a) = q / q ^ (b / a) := by
        rw [show (a - b) / a = 1 - b / a by field_simp, rpow_sub Q0, rpow_one]
      rw [e1, div_rpow u0.le Q0.le, e2]
      ring
    refine h.trans (e ▸ mul_le_mul_of_nonneg_left ?_ (rpow_nonneg Q0.le _))
    have τ0 : 0 ≤ τ := div_nonneg A.P0.le Q0.le
    refine (mul_le_mul_of_nonneg_left bern τ0).trans_eq ?_
    have : 1 - (a - b) / a = b / a := by field_simp; ring
    rw [this]; ring

end
end Smol1
