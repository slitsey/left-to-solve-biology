import Pos.C8a
import Pos.C8h
/-! C8, part b: the cost, and the reduction to (3) and (4) (PAPER.md 4388-4474). -/
open MeasureTheory Set Filter Topology Real Bio.smoluchowski_self_similar_uniqueness
namespace Smol1
noncomputable section

/-- the short shifts -/
lemma c8_gam {σ f n w u δ Λ : ℝ} (s0 : 0.43 ≤ σ) (s1 : σ < 0.50) (f0 : 0 ≤ f) (f1 : f ≤ 1) (n0 : 0.13 ≤ n)
    (n1 : n ≤ 0.15) (w0 : 0 ≤ w) (wu : w ≤ u) (u1 : u ≤ 1) (d0 : -0.0135 ≤ δ) (d1 : δ ≤ 0.07 * (1 - u))
    (L0 : 0.70 ≤ Λ) (L1 : Λ ≤ 0.856) :
    (-0.086 ≤ σ + (1 - f) * (n - w) / 2 - δ ∧ σ + (1 - f) * (n - w) / 2 - δ ≤ 0.60) ∧
    (-0.43 ≤ -(Λ - (1 - u) - f * w - (1 - f) * n + 2 * δ) / 2 ∧
      -(Λ - (1 - u) - f * w - (1 - f) * n + 2 * δ) / 2 ≤ 0.30) := by
  have h1 : 0 ≤ 1 - f := by linarith
  have g0 : 0 ≤ 1 - u := by linarith
  have m0 : 0 ≤ f * w + (1 - f) * n := by
    have := mul_nonneg f0 w0
    have := mul_nonneg h1 (show 0 ≤ n by linarith)
    linarith
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · have key : -(max (u - 0.13) 0) ≤ (1 - f) * (n - w) := by
      have e : -(max (u - 0.13) 0) ≤ n - w := by
        have := le_max_left (u - 0.13) 0
        linarith
      have m := mul_le_mul_of_nonneg_left e h1
      have := mul_le_mul_of_nonneg_right (show 1 - f ≤ 1 by linarith) (le_max_right (u - 0.13) 0)
      linarith
    have : max (u - 0.13) 0 ≤ 0.87 - (1 - u) + 0.0 ∨ max (u - 0.13) 0 = 0 := by
      rcases le_total (u - 0.13) 0 with c | c
      · exact Or.inr (max_eq_right c)
      · exact Or.inl (by rw [max_eq_left c]; linarith)
    rcases this with h | h
    · linarith
    · linarith
  · have m := mul_le_mul (show 1 - f ≤ 1 by linarith) (show n - w ≤ 0.15 by linarith)
    have : (1 - f) * (n - w) ≤ 0.15 := by
      have a := mul_le_mul_of_nonneg_left (show n - w ≤ 0.15 by linarith) h1
      linarith
    linarith
  · linarith
  · have : f * w + (1 - f) * n ≤ max w n := by
      have a := mul_le_mul_of_nonneg_left (le_max_left w n) f0
      have b := mul_le_mul_of_nonneg_left (le_max_right w n) h1
      linarith
    have : (1 - u) + max w n ≤ 1.15 := by
      rcases le_total w n with c | c
      · rw [max_eq_right c]; linarith
      · rw [max_eq_left c]; linarith
    linarith

/-- `S = ηP - fw/2 ≥ 0` -/
lemma c8_S0 {η P f w q e : ℝ} (hη : 0.74 ≤ η) (P0 : 0 ≤ P) (f0 : 0 ≤ f) (w0 : 0 ≤ w) (hf : f ≤ 1.40 * q ^ e)
    (hP : w * q ^ e ≤ P) : 0 ≤ η * P - f * w / 2 := by
  have m1 := mul_le_mul_of_nonneg_right hf w0
  have m2 := mul_le_mul_of_nonneg_right hη P0
  linarith

/-! ## below the cutoff -/
lemma c8_cosh {x : ℝ} (h : |x| ≤ 0.23) : 0 ≤ exp x + exp (-x) - 2 ∧ exp x + exp (-x) - 2 ≤ 1.005 * x ^ 2 := by
  have h1 : |x| ≤ 1 := h.trans (by norm_num)
  have a := (abs_le.1 (exp_bound h1 (n := 6) (by norm_num))).2
  have b := (abs_le.1 (exp_bound (x := -x) (by rwa [abs_neg]) (n := 6) (by norm_num))).2
  have x2 : x ^ 2 ≤ 0.0529 := by
    have := pow_le_pow_left₀ (abs_nonneg x) h 2
    rw [sq_abs] at this; norm_num at this ⊢; linarith
  have e6 : |x| ^ 6 = x ^ 6 := by rw [show (6:ℕ) = 2 * 3 by norm_num, pow_mul, sq_abs, ← pow_mul]
  rw [e6] at a
  rw [abs_neg, e6] at b
  simp only [Finset.sum_range_succ, Finset.sum_range_zero] at a b
  norm_num [Nat.factorial] at a b
  refine ⟨?_, ?_⟩
  · have p := add_one_le_exp x
    have q := add_one_le_exp (-x)
    linarith
  · have x0 := sq_nonneg x
    have p : x ^ 4 ≤ 0.0529 * x ^ 2 := by
      rw [show x ^ 4 = x ^ 2 * x ^ 2 by ring]
      exact mul_le_mul_of_nonneg_right x2 x0
    have q : x ^ 6 ≤ 0.0529 * x ^ 4 := by
      rw [show x ^ 6 = x ^ 2 * x ^ 4 by ring]
      exact mul_le_mul_of_nonneg_right x2 (by positivity)
    have := pow_nonneg x0 2
    nlinarith only [a, b, p, q, x0]

lemma c8_exp23 : exp 0.23 ≤ 1.2587 := by
  have a := (abs_le.1 (exp_bound (x := 0.23) (by rw [abs_of_nonneg] <;> norm_num) (n := 6) (by norm_num))).2
  rw [abs_of_nonneg (show (0:ℝ) ≤ 0.23 by norm_num)] at a
  simp only [Finset.sum_range_succ, Finset.sum_range_zero] at a
  norm_num [Nat.factorial] at a ⊢; linarith

/-- the cost for `q ≤ q_c`, by the splitting of C0 -/
lemma c8_cost_low {Q q C2 l L : ℝ} (Q0 : 0 < Q) (q0 : 0 ≤ q) (qQ : q ≤ Q) (q1 : q ≤ 0.150)
    (dQ : Q - q ≤ 0.150 / 17) (l0 : 0.6 ≤ l) (l1 : l ≤ 1) (hL : |L| ≤ 0.201) (C0 : 0 ≤ C2) (lC : l * C2 ≤ 1.45) :
    Q * exp (l * L) * (C2 * (1 - q / (Q * exp (l * L))) ^ 2) < 0.078 := by
  have l00 : 0 ≤ l := by linarith
  have hB : |l * L| ≤ 0.201 := by
    rw [abs_mul, abs_of_nonneg l00]
    have := mul_le_mul l1 hL (abs_nonneg _) zero_le_one
    linarith
  have S := B_split (q := q) (B := l * L) Q0
  have c := c8_cosh (hB.trans (by norm_num))
  have e2 : 2 * cosh (l * L) - 2 = exp (l * L) + exp (-(l * L)) - 2 := by rw [cosh_eq]; ring
  rw [e2] at S
  have C1 : C2 ≤ 1.45 / 0.6 := by
    have := mul_le_mul_of_nonneg_right l0 C0
    rw [le_div_iff₀ (by norm_num)]; linarith
  have eB : exp (l * L) ≤ 1.2587 :=
    (exp_le_exp.2 ((le_abs_self _).trans (hB.trans (by norm_num)))).trans c8_exp23
  have d0 : 0 ≤ Q - q := by linarith
  have first : (Q - q) ^ 2 / Q ≤ 0.150 / 17 := by
    rw [div_le_iff₀ Q0, sq]
    exact mul_le_mul dQ (by linarith) d0 (by norm_num)
  have second : q ^ 2 / Q ≤ 0.150 := by
    rw [div_le_iff₀ Q0, sq]
    exact mul_le_mul q1 qQ q0 (by norm_num)
  have L2 : L ^ 2 ≤ 0.0529 := by
    have := pow_le_pow_left₀ (abs_nonneg L) (hL.trans (show (0.201:ℝ) ≤ 0.23 by norm_num)) 2
    rw [sq_abs] at this; norm_num at this ⊢; linarith
  have CB : C2 * (exp (l * L) + exp (-(l * L)) - 2) ≤ 1.005 * (1.45 * 0.0529) := by
    have m := mul_le_mul_of_nonneg_left c.2 C0
    have k : (l * C2) * (l * L ^ 2) ≤ 1.45 * 0.0529 :=
      mul_le_mul lC (by
        have := mul_le_mul l1 L2 (sq_nonneg L) zero_le_one
        linarith) (mul_nonneg l00 (sq_nonneg L)) (by norm_num)
    have e : C2 * (1.005 * (l * L) ^ 2) = 1.005 * ((l * C2) * (l * L ^ 2)) := by ring
    linarith
  have M := mul_le_mul_of_nonneg_left S C0
  have e : Q * exp (l * L) * (C2 * (1 - q / (Q * exp (l * L))) ^ 2)
      = C2 * (Q * exp (l * L) * (1 - q / (Q * exp (l * L))) ^ 2) := by ring
  rw [e]
  refine M.trans_lt ?_
  have e' : C2 * (2 * exp (l * L) * (Q - q) ^ 2 / Q
        + 2 * (q ^ 2 / Q) * (exp (l * L) + exp (-(l * L)) - 2))
      = 2 * (exp (l * L) * C2 * ((Q - q) ^ 2 / Q))
        + 2 * ((q ^ 2 / Q) * (C2 * (exp (l * L) + exp (-(l * L)) - 2))) := by ring
  rw [e']
  have a1 : exp (l * L) * C2 * ((Q - q) ^ 2 / Q) ≤ 1.2587 * (1.45 / 0.6) * (0.150 / 17) :=
    mul_le_mul (mul_le_mul eB C1 C0 (by norm_num)) first (div_nonneg (sq_nonneg _) Q0.le) (by norm_num)
  have a2 : (q ^ 2 / Q) * (C2 * (exp (l * L) + exp (-(l * L)) - 2)) ≤ 0.150 * (1.005 * (1.45 * 0.0529)) :=
    mul_le_mul second CB (mul_nonneg C0 c.1) (by norm_num)
  have n : 2 * (1.2587 * (1.45 / 0.6) * (0.150 / 17)) + 2 * (0.150 * (1.005 * (1.45 * 0.0529))) < (0.078:ℝ) := by
    norm_num
  linarith

/-- the endpoint check of PAPER.md 4430 -/
lemma c8_low_num {f : ℝ} (f0 : 0 ≤ f) (f1 : f ≤ 1) :
    0.150 * f ^ 5 * (0.721 + 1.38 * (0.825 - 0.425 * f)) + 0.078 < 1.080 * (0.2453 + 0.065 * f) := by
  have p : f ^ 5 * (0.721 + 1.38 * (0.825 - 0.425 * f)) ≤ f * (0.721 + 1.38 * 0.4) := by
    have k : f ^ 4 * (1.8595 - 0.5865 * f) ≤ 1.273 := by
      have f4 : f ^ 4 ≤ f := by
        calc f ^ 4 ≤ f ^ 1 := pow_le_pow_of_le_one f0 f1 (by norm_num)
          _ = f := pow_one f
      have f2 : f ^ 4 ≤ 1 := f4.trans f1
      have m : f ^ 4 * (1.8595 - 0.5865 * f) ≤ 1.273 := by
        have a : 0 ≤ (1 - f) * (1.273 + 1.273 * f + 1.273 * f ^ 2 + 1.273 * f ^ 3 - 0.5865 * f ^ 4) := by
          refine mul_nonneg (by linarith) ?_
          have := pow_nonneg f0 2
          have := pow_nonneg f0 3
          linarith
        nlinarith only [a, pow_nonneg f0 4]
      exact m
    have := mul_le_mul_of_nonneg_left k f0
    have e : f ^ 5 * (0.721 + 1.38 * (0.825 - 0.425 * f)) = f * (f ^ 4 * (1.8595 - 0.5865 * f)) := by ring
    rw [e]
    refine this.trans (le_of_eq (by norm_num))
  nlinarith only [p, f0, f1]

/-! ## above the cutoff -/
/-- (3) gives the sign above the cutoff -/
lemma c8_above {A D n S δ q t Hg Hs0 C2 l L x : ℝ} (x0 : 0 ≤ x) (x1 : x ≤ 0.02)
    (hA : 1.080 + 0.80 * x ≤ A) (hn : n = 0.13 + x) (D0 : 0.293 - 1.71 * x ≤ D) (D1 : D ≤ 0.31)
    (S0 : 0 ≤ S) (d0 : -0.0135 ≤ δ) (d1 : δ ≤ 0.08) (q0 : 0 ≤ q) (qZ : q ≤ 0.423)
    (ht : t ≤ 0.72058 - 2.32 * x) (Hg0 : 0 ≤ Hg) (hσ0 : 0 ≤ Hs0) (hσ : Hs0 ≤ 1.146 + 1.60 * x)
    (Hpos : 0 ≤ δ → Hg ≤ Hs0 + 0.24 * δ) (Hneg : δ < 0 → Hg ≤ Hs0)
    (l0 : 0.6 ≤ l) (l1 : l ≤ 1) (hL : |L| ≤ 0.201) (C0 : 0 ≤ C2) (lC : l * C2 ≤ 1.45)
    (three : 0.9783 * q - 0.358 - (4.10 * q - 1.21) * x + 0.575 * l * L ^ 2 < S + min δ (0.49 * δ)) :
    C2 * q * (exp (l * L) + exp (-(l * L)) - 2) < A * (D + n / 2 + S + δ) - q * (t + (D + δ) * Hg) := by
  have l00 : 0 ≤ l := by linarith
  have A0 : 0 < A := by linarith
  set h0 := 1.146 + 1.60 * x with hh0
  have h01 : h0 ≤ 1.178 := by rw [hh0]; linarith
  set lo := 0.293 - 1.71 * x with hlo
  have lo0 : 0 ≤ lo := by rw [hlo]; linarith
  -- the price
  have price : C2 * q * (exp (l * L) + exp (-(l * L)) - 2) ≤ A * (0.575 * l * L ^ 2) := by
    have hB : |l * L| ≤ 0.23 := by
      rw [abs_mul, abs_of_nonneg l00]
      have := mul_le_mul l1 hL (abs_nonneg _) zero_le_one
      linarith
    have c := c8_cosh hB
    have m := mul_le_mul_of_nonneg_left c.2 (mul_nonneg C0 q0)
    have e : C2 * q * (1.005 * (l * L) ^ 2) = 1.005 * ((l * C2) * q) * (l * L ^ 2) := by ring
    have k : 1.005 * ((l * C2) * q) ≤ 1.005 * (1.45 * 0.423) :=
      mul_le_mul_of_nonneg_left (mul_le_mul lC qZ q0 (by norm_num)) (by norm_num)
    have k2 : 1.005 * (1.45 * 0.423) ≤ A * 0.575 := by linarith
    have := mul_le_mul_of_nonneg_right (k.trans k2) (mul_nonneg l00 (sq_nonneg L))
    linarith
  -- the short series
  have short : (D + δ) * Hg ≤ D * h0 + 1.274 * max δ 0 := by
    have DD : 0 ≤ D + δ := by rw [hlo] at D0; linarith
    have D00 : 0 ≤ D := by linarith
    rcases le_or_gt 0 δ with c | c
    · rw [max_eq_left c]
      have m1 := mul_le_mul_of_nonneg_left (Hpos c) DD
      have m2 := mul_le_mul_of_nonneg_left hσ D00
      have m3 : δ * (Hs0 + 0.24 * (D + δ)) ≤ δ * 1.274 := mul_le_mul_of_nonneg_left (by linarith) c
      have e : (D + δ) * (Hs0 + 0.24 * δ) = D * Hs0 + δ * (Hs0 + 0.24 * (D + δ)) := by ring
      linarith
    · rw [max_eq_right c.le]
      have m1 := mul_le_mul_of_nonneg_left ((Hneg c).trans hσ) DD
      have m2 := mul_le_mul_of_nonneg_right (show D + δ ≤ D by linarith) (show 0 ≤ h0 by rw [hh0]; linarith)
      linarith
  have qs := mul_le_mul_of_nonneg_left (add_le_add ht short) q0
  -- lower `D` to `l`
  have coefD : 0 ≤ A - q * h0 := by
    have := mul_le_mul qZ h01 (by rw [hh0]; linarith) (by norm_num)
    linarith
  have lowD := mul_le_mul_of_nonneg_right D0 coefD
  have poly : 0.72058 - 2.32 * x + lo * h0 ≤ (1.080 + 0.80 * x) * (0.9783 - 4.10 * x) := by
    have p := mul_nonneg x0 (show 0 ≤ 0.02 - x by linarith)
    rw [hlo, hh0]; nlinarith only [p, x0, x1]
  have kk : 0 ≤ 0.9783 - 4.10 * x := by linarith
  have polyA := mul_le_mul_of_nonneg_left (poly.trans (mul_le_mul_of_nonneg_right hA kk)) q0
  have dp : q * (1.274 * max δ 0) ≤ A * (0.51 * max δ 0) := by
    have k : q * 1.274 ≤ A * 0.51 := by
      have := mul_le_mul_of_nonneg_right qZ (show (0:ℝ) ≤ 1.274 by norm_num)
      linarith
    have := mul_le_mul_of_nonneg_right k (le_max_right δ 0)
    linarith
  have mm : min δ (0.49 * δ) ≤ δ - 0.51 * max δ 0 := by
    rcases le_total 0 δ with c | c
    · rw [max_eq_left c]
      exact (min_le_right _ _).trans (by linarith)
    · rw [max_eq_right c]
      exact (min_le_left _ _).trans (by linarith)
  have main : 0 < lo + n / 2 + S + (δ - 0.51 * max δ 0) - q * (0.9783 - 4.10 * x) - 0.575 * l * L ^ 2 := by
    have e : lo + n / 2 = 0.358 - 1.21 * x := by rw [hlo, hn]; ring
    linarith
  have Am := mul_pos A0 main
  linear_combination price + qs + lowD + polyA + dp + Am

/-! ## (3) -/
/-- `q ≥ .30`: `δ ≥ 0` because `g > b`, or the slope is zero -/
lemma c8_gb {a b P q u w M : ℝ} (h : Adm a b P q u w M) (ha : 0.85 ≤ a) (ha' : a ≤ 0.87) (hb : 0.118 ≤ b)
    (b1 : b ≤ 0.15) (hq : 0.30 ≤ q) : c8_r (log P) = 0 ∨ 0.23 ≤ 1 - u := by
  rcases le_or_gt 0.20 P with c | c
  · exact Or.inl ((c8_r_of h.P0).2.2.2.2 c)
  refine Or.inr ?_
  have wc : w ≤ 1.24 * P := c8_w (gs := 0) (ql := 0.30) h ha ha' hb b1 (by norm_num) hq (by linarith [h.u1])
    zero_le_one (by norm_num) (Or.inl ⟨by norm_num, by norm_num⟩)
  have n0 : 0 ≤ 1 - a := by linarith
  have Mn : M ^ (1 - a) ≤ 1.2315 :=
    (rpow_le_rpow h.M0.le (le_max_right 1 M) n0).trans
      (c8_pow3 n0 (by linarith) h.M4 (by norm_num) (by norm_num) (by norm_num))
  have R : 0.322 * (1 - w) ≤ 1 - u := c8_Rstep (ql := 0.30) h (by norm_num) hq Mn (by norm_num)
  linarith

/-- from `q_c` through `.34` -/
lemma c8_mid {q x l L S δ : ℝ} (x0 : 0 ≤ x) (x1 : x ≤ 0.02) (l0 : 0 ≤ l) (l1 : l ≤ 1) (hL : |L| ≤ 0.201)
    (q1 : q ≤ 0.34) (S0 : 0 ≤ S) (d0 : -0.0135 ≤ δ) (dpos : 0.30 ≤ q → 0 ≤ δ) :
    0.9783 * q - 0.358 - (4.10 * q - 1.21) * x + 0.575 * l * L ^ 2 < S + min δ (0.49 * δ) := by
  have L2 : L ^ 2 ≤ 0.040401 := by
    have := pow_le_pow_left₀ (abs_nonneg L) hL 2
    rw [sq_abs] at this; norm_num at this ⊢; linarith
  have price : 0.575 * l * L ^ 2 ≤ 0.0232306 := by
    have := mul_le_mul l1 L2 (sq_nonneg L) zero_le_one
    linarith
  have kk : 0 ≤ 0.9783 - 4.10 * x := by linarith
  rcases le_or_gt q 0.30 with c | c
  · have m := mul_le_mul_of_nonneg_right c kk
    have mn : -0.0135 ≤ min δ (0.49 * δ) := le_min d0 (by linarith)
    linarith
  · have d := dpos c.le
    have m := mul_le_mul_of_nonneg_right q1 kk
    have mn : 0 ≤ min δ (0.49 * δ) := le_min d (by linarith)
    linarith

/-- at `q ≥ .34`, (3) follows from (4) by affine interpolation in `λ` -/
lemma c8_high {q x l L S δ1 : ℝ} (hx : l = 1 - 20 * x) (l0 : 0 ≤ l) (l1 : l ≤ 1) (d0 : 0 ≤ δ1)
    (h1 : 0.7733 * q - 0.2975 < S) (h2 : 0.9783 * q - 0.358 + 0.575 * L ^ 2 < S + 0.49 * δ1) :
    0.9783 * q - 0.358 - (4.10 * q - 1.21) * x + 0.575 * l * L ^ 2 < S + min (l * δ1) (0.49 * (l * δ1)) := by
  have m : min (l * δ1) (0.49 * (l * δ1)) = 0.49 * (l * δ1) :=
    min_eq_right (by have := mul_nonneg l0 d0; linarith)
  rw [m]
  have e : x = (1 - l) / 20 := by linarith
  have k : 0 < (1 - l) * (S - (0.7733 * q - 0.2975))
      + l * (S + 0.49 * δ1 - (0.9783 * q - 0.358 + 0.575 * L ^ 2)) := by
    rcases l0.eq_or_lt with c | c
    · rw [← c]; linarith
    · exact add_pos_of_nonneg_of_pos (mul_nonneg (by linarith) (by linarith)) (mul_pos c (by linarith))
  rw [e]
  linear_combination k

end
end Smol1
