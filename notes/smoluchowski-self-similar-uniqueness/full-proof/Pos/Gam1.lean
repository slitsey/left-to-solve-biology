import Pos.Defs
/-! Gamma and series bounds used by the regions (PAPER.md 681-795). -/
open MeasureTheory Set Filter Topology Real Bio.smoluchowski_self_similar_uniqueness
namespace Smol1
noncomputable section

/-- `(l)_n / n!` -/
def pf (l : ℝ) (n : ℕ) : ℝ := ∏ i ∈ Finset.range n, ((i:ℝ) + l) / (i + 1)
lemma pf_zero (l : ℝ) : pf l 0 = 1 := by simp [pf]
lemma pf_succ (l : ℝ) (n : ℕ) : pf l (n + 1) = pf l n * ((n + l) / (n + 1)) := by
  rw [pf, Finset.prod_range_succ]; rfl
lemma pf_pos {l : ℝ} (l0 : 0 < l) (n : ℕ) : 0 < pf l n :=
  Finset.prod_pos fun i _ => by positivity
lemma hc_eq (l : ℝ) (n : ℕ) : hc l n = (1 - l) * (1 + l / (n + 1)) * pf l n := rfl
lemma hc_pos {j : ℝ} (j0 : 0 < j) (j1 : j < 1) (n : ℕ) : 0 < hc j n := by
  have := pf_pos j0 n
  have : (0:ℝ) < 1 - j := by linarith
  rw [hc_eq]; positivity
lemma hc_nonneg {l : ℝ} (l0 : 0 < l) (l1 : l ≤ 1) (n : ℕ) : 0 ≤ hc l n := by
  rw [hc_eq]
  have := (pf_pos l0 n).le
  have : (0:ℝ) ≤ 1 - l := by linarith
  positivity
def Sl (l : ℝ) : ℝ := ∑' k : ℕ, 1 / ((k + 1) * (k + 2 - l))

lemma Sl_summable {l : ℝ} (l0 : 0 ≤ l) (l1 : l < 1) : Summable fun k : ℕ => 1 / (((k:ℝ) + 1) * (k + 2 - l)) := by
  have s : Summable fun k : ℕ => 1 / ((k:ℝ) + 1) ^ 2 := by
    have := (summable_nat_add_iff 1).2 (Real.summable_one_div_nat_pow.2 one_lt_two)
    simpa using this
  refine Summable.of_nonneg_of_le (fun k => ?_) (fun k => ?_) s
  all_goals
    have : (0:ℝ) < k + 2 - l := by linarith [k.cast_nonneg (α := ℝ)]
  · positivity
  · rw [sq]; gcongr; linarith
/-- `π_n ≤ (n+1)^{l-1}` (Bernoulli), so `π_n → 0` -/
lemma pf_le {l : ℝ} (l0 : 0 < l) (l1 : l ≤ 1) (n : ℕ) : pf l n ≤ ((n:ℝ) + 1) ^ (l - 1) := by
  induction n with
  | zero => simp [pf_zero]
  | succ n ih =>
    have n0 : (0:ℝ) < n + 1 := by positivity
    have s0 : 0 < 1 / ((n:ℝ) + 1) := by positivity
    have b := rpow_one_add_le_one_add_mul_self (s := 1 / ((n:ℝ) + 1)) (by linarith) (sub_nonneg.2 l1) (by linarith)
    have e : ((n:ℝ) + 1 + 1) ^ (l - 1) = (n + 1) ^ (l - 1) * (1 + 1 / ((n:ℝ) + 1)) ^ (l - 1) := by
      rw [← mul_rpow n0.le (by positivity)]; congr 1; field_simp
    rw [pf_succ]; push_cast
    rw [e]
    refine mul_le_mul ih ?_ (by positivity) (rpow_nonneg n0.le _)
    rw [show l - 1 = -(1 - l) by ring, rpow_neg (by positivity), ← one_div, le_div_iff₀ (rpow_pos_of_pos (by positivity) _)]
    refine (mul_le_mul_of_nonneg_left b (by positivity)).trans ?_
    rw [show ((n:ℝ) + l) / (n + 1) = 1 - (1 - l) * (1 / (n + 1)) by field_simp; ring]
    linarith [sq_nonneg ((1 - l) * (1 / ((n:ℝ) + 1)))]
lemma pf_lim {l : ℝ} (l0 : 0 < l) (l1 : l < 1) : Tendsto (pf l) atTop (𝓝 0) := by
  have h := (tendsto_rpow_neg_atTop (sub_pos.2 l1)).comp
    ((tendsto_natCast_atTop_atTop (R := ℝ)).atTop_add (tendsto_const_nhds (x := (1:ℝ))))
  rw [neg_sub] at h
  exact squeeze_zero (fun n => (pf_pos l0 n).le) (pf_le l0 l1.le) h

/-- a telescoping series with nonnegative terms -/
lemma tel {u d : ℕ → ℝ} (d0 : ∀ n, 0 ≤ d n) (h : ∀ n, d n = u n - u (n + 1)) (L : Tendsto u atTop (𝓝 0)) : HasSum d (u 0) := by
  rw [hasSum_iff_tendsto_nat_of_nonneg d0]
  have e : (fun n => ∑ i ∈ Finset.range n, d i) = fun n => u 0 - u n := funext fun n => by
    rw [Finset.sum_congr rfl fun i _ => h i, Finset.sum_range_sub']
  rw [e]; simpa using L.const_sub (u 0)
lemma inv_lim (a : ℝ) : Tendsto (fun k : ℕ => 1 / ((k:ℝ) + a)) atTop (𝓝 0) := by
  simp only [one_div]
  exact (tendsto_natCast_atTop_atTop.atTop_add (tendsto_const_nhds (x := a))).inv_tendsto_atTop
/-- telescoping `Σ (1/(k+a) - 1/(k+1+a)) = 1/a` -/
lemma tel_hasSum {a : ℝ} (a0 : 0 < a) : HasSum (fun k : ℕ => 1 / ((k:ℝ) + a) - 1 / ((k:ℝ) + 1 + a)) (1 / a) := by
  have h := tel (u := fun k : ℕ => 1 / ((k:ℝ) + a)) (d := fun k : ℕ => 1 / ((k:ℝ) + a) - 1 / ((k:ℝ) + 1 + a))
    (fun k => sub_nonneg.2 (one_div_le_one_div_of_le (by positivity) (by linarith))) (fun k => by simp only [Nat.cast_add, Nat.cast_one]) (inv_lim a)
  simpa using h

/-- `n! k! / (n+k)!` -/
def bt (n k : ℕ) : ℝ := n.factorial * k.factorial / (n + k).factorial
lemma bt_pos (n k : ℕ) : 0 < bt n k := by unfold bt; positivity
lemma bt_le (n k : ℕ) : bt n k ≤ 1 := by
  unfold bt
  rw [div_le_one (by positivity)]
  exact_mod_cast Nat.le_of_dvd (Nat.factorial_pos _) (Nat.factorial_mul_factorial_dvd_factorial_add n k)
lemma bt_0 (k : ℕ) : bt 0 k = 1 := by
  unfold bt; rw [Nat.zero_add, Nat.factorial_zero, Nat.cast_one, one_mul, div_self (by positivity)]
lemma bt_z (n : ℕ) : bt n 0 = 1 := by
  unfold bt; rw [Nat.add_zero, Nat.factorial_zero, Nat.cast_one, mul_one, div_self (by positivity)]
lemma bt_k (n k : ℕ) : bt n (k + 1) = bt n k * ((k + 1) / (n + k + 1)) := by
  unfold bt
  rw [← add_assoc, Nat.factorial_succ, Nat.factorial_succ]
  push_cast; rw [div_mul_div_comm]; congr 1 <;> ring
lemma bt_n (n k : ℕ) : bt (n + 1) k = bt n k * ((n + 1) / (n + k + 1)) := by
  unfold bt
  rw [show n + 1 + k = n + k + 1 by ring, Nat.factorial_succ, Nat.factorial_succ]
  push_cast; rw [div_mul_div_comm]; congr 1 <;> ring
/-- `∫₀¹ (1-x)^{k-l} = 1/(k+1-l)`, expanded in powers of `x` -/
lemma bt_row {l : ℝ} (l0 : 0 < l) (l1 : l < 1) (k : ℕ) : HasSum (fun n => pf l n * bt n k / (n + k + 1)) (1 / (k + 1 - l)) := by
  have c0 : 0 < (k:ℝ) + 1 - l := by linarith [(Nat.cast_nonneg k : (0:ℝ) ≤ k)]
  have h := tel (u := fun n => pf l n * bt n k / (k + 1 - l)) (d := fun n => pf l n * bt n k / (n + k + 1))
    (fun n => by have := pf_pos l0 n; have := bt_pos n k; positivity) (fun n => by
      have h1 : (n:ℝ) + k + 1 ≠ 0 := by positivity
      have := c0.ne'
      have h2 : (n:ℝ) + 1 ≠ 0 := by positivity
      rw [pf_succ, bt_n]; field_simp; ring)
    (squeeze_zero (fun n => div_nonneg (mul_pos (pf_pos l0 n) (bt_pos n k)).le c0.le)
      (fun n => div_le_div_of_nonneg_right (mul_le_of_le_one_right (pf_pos l0 n).le (bt_le n k)) c0.le)
      (by simpa using (pf_lim l0 l1).div_const ((k:ℝ) + 1 - l)))
  simp only [pf_zero, bt_0, one_mul] at h
  exact h
/-- `∫₀¹ x^n = 1/(n+1)`, expanded in powers of `1-x` -/
lemma bt_col (n : ℕ) : HasSum (fun k : ℕ => bt (n + 1) k / (n + 1 + k + 1)) (1 / (n + 1)) := by
  have h := tel (u := fun k => bt (n + 1) k / (n + 1)) (d := fun k : ℕ => bt (n + 1) k / (n + 1 + k + 1))
    (fun k => by have := bt_pos (n + 1) k; positivity) (fun k => by
      have h1 : (n:ℝ) + 1 + k + 1 ≠ 0 := by positivity
      have h2 : (n:ℝ) + 1 ≠ 0 := by positivity
      rw [bt_k]; push_cast; field_simp; ring)
    (squeeze_zero (g := fun k : ℕ => 1 / ((k:ℝ) + (n + 1))) (fun k => by have := bt_pos (n + 1) k; positivity) (fun k => by
      rw [bt_n, div_le_div_iff₀ (by positivity) (by positivity)]
      have h1 : (n:ℝ) + k + 1 ≠ 0 := by positivity
      rw [mul_assoc, show ((n:ℝ) + 1) / (n + k + 1) * (k + (n + 1)) = n + 1 by field_simp; ring, one_mul]
      exact mul_le_of_le_one_left (by positivity) (bt_le n k)) (inv_lim _))
  simp only [bt_z] at h
  exact h
/-- `Σ_{n≥1} π_n/n = Σ_k (1/(k+1-l) - 1/(k+1))`: one double series summed in both orders -/
lemma pf_sum {l : ℝ} (l0 : 0 < l) (l1 : l < 1) : HasSum (fun n : ℕ => pf l (n + 1) / (n + 1)) (1 / (1 - l) - (1 - l) * Sl l) := by
  have R : ∀ k : ℕ, HasSum (fun n : ℕ => pf l (n + 1) * (bt (n + 1) k / (n + 1 + k + 1))) (1 / ((k:ℝ) + 1 - l) - 1 / (k + 1)) := fun k => by
    have h := (hasSum_nat_add_iff' 1).2 (bt_row l0 l1 k)
    simp only [Finset.sum_range_one, pf_zero, Nat.cast_zero, zero_add, one_mul, Nat.cast_add, Nat.cast_one, bt_0] at h
    exact h.congr_fun fun n => by rw [mul_div_assoc]
  have S : HasSum (fun k : ℕ => 1 / ((k:ℝ) + 1 - l) - 1 / (k + 1)) (1 / (1 - l) - (1 - l) * Sl l) := by
    have h := (tel_hasSum (sub_pos.2 l1)).sub ((Sl_summable l0.le l1).hasSum.mul_left (1 - l))
    refine h.congr_fun fun k => ?_
    have k0 : (0:ℝ) ≤ k := k.cast_nonneg
    have h1 : (k:ℝ) + 1 - l ≠ 0 := by linarith
    have h3 : (k:ℝ) + 2 - l ≠ 0 := by linarith
    have h4 : (k:ℝ) + 1 ≠ 0 := by positivity
    rw [show (k:ℝ) + (1 - l) = k + 1 - l by ring, show (k:ℝ) + 1 + (1 - l) = k + 2 - l by ring]
    field_simp; ring
  have F : Summable fun p : ℕ × ℕ => pf l (p.2 + 1) * (bt (p.2 + 1) p.1 / (p.2 + 1 + p.1 + 1)) := by
    refine (summable_prod_of_nonneg fun p => ?_).2 ⟨fun k => (R k).summable, (summable_congr fun k => (R k).tsum_eq).2 S.summable⟩
    have := pf_pos l0 (p.2 + 1); have := bt_pos (p.2 + 1) p.1
    simp only [Pi.zero_apply]; positivity
  have h := (Equiv.prodComm ℕ ℕ).hasSum_iff.2 F.hasSum
  rw [← (F.hasSum.prod_fiberwise R).unique S]
  exact (h.prod_fiberwise fun n => (bt_col n).mul_left (pf l (n + 1))).congr_fun fun n => by rw [mul_one_div]
/-- `H_l(0) = Σ h_i/i` -/
lemma hc_sum {l : ℝ} (l0 : 0 < l) (l1 : l < 1) :
    HasSum (fun n : ℕ => hc l (n + 1) / (n + 1)) (1 + l - l ^ 2 - (1 + l) * (1 - l) ^ 2 * Sl l) := by
  have c : 1 - l ≠ 0 := by linarith
  have t := (hasSum_nat_add_iff' 1).2 (bt_row l0 l1 0)
  simp only [Finset.sum_range_one, pf_zero, Nat.cast_zero, zero_add, add_zero, one_mul, bt_z, div_one] at t
  have h := ((pf_sum l0 l1).mul_left ((1 - l) * (1 + l))).sub (t.mul_left ((1 - l) * l))
  have v : (1 - l) * (1 + l) * (1 / (1 - l) - (1 - l) * Sl l) - (1 - l) * l * (1 / (1 - l) - 1)
      = 1 + l - l ^ 2 - (1 + l) * (1 - l) ^ 2 * Sl l := by field_simp; ring
  rw [v] at h
  refine h.congr_fun fun n => ?_
  have : (n:ℝ) + 1 ≠ 0 := by positivity
  have : (n:ℝ) + 1 + 1 ≠ 0 := by positivity
  rw [hc_eq]; push_cast; field_simp; ring
lemma summable_hc_div {l : ℝ} (l0 : 0 < l) (l1 : l < 1) : Summable fun n : ℕ => hc l (n + 1) / (n + 1) := (hc_sum l0 l1).summable

/-- `j H_j(y)` -/
def Hs (j y : ℝ) : ℝ := ∑' i : ℕ, hc j (i + 1) / (i + 1 + y)
lemma Hs_sum {j y : ℝ} (j0 : 0 < j) (j1 : j < 1) (y0 : -1 < y) : Summable fun i : ℕ => hc j (i + 1) / (i + 1 + y) := by
  have m : 0 < min 1 (1 + y) := lt_min one_pos (by linarith)
  refine Summable.of_nonneg_of_le (fun i => ?_) (fun i => ?_) ((summable_hc_div j0 j1).mul_left (min 1 (1 + y))⁻¹)
  all_goals
    have h := (hc_pos j0 j1 (i+1)).le
    have i0 := i.cast_nonneg (α := ℝ)
    have p : (0:ℝ) < i + 1 + y := by linarith
  · positivity
  · rw [inv_mul_eq_div, div_div]
    refine div_le_div_of_nonneg_left h (mul_pos (by positivity) m) ?_
    linarith [mul_le_mul_of_nonneg_left (min_le_left 1 (1 + y)) i0, min_le_right 1 (1 + y)]
lemma Hs_zero {a : ℝ} (a0 : 0 < a) (a1 : a < 1) : Hs a 0 = 1 + a - a ^ 2 - (1 + a) * (1 - a) ^ 2 * Sl a := by
  simpa [Hs] using (hc_sum a0 a1).tsum_eq

lemma Sl_le {l : ℝ} (l0 : 0 ≤ l) (l1 : l < 1) : Sl l ≤ 1 / (1 - l / 2) := by
  have t := (tel_hasSum (a := 1) one_pos).mul_right (1 / (1 - l / 2))
  rw [div_one, one_mul] at t
  refine hasSum_le (fun k => ?_) (Sl_summable l0 l1).hasSum t
  have k0 : (0:ℝ) ≤ k := k.cast_nonneg
  have h2 : 0 < 1 - l / 2 := by linarith
  have e : (1 / ((k:ℝ) + 1) - 1 / ((k:ℝ) + 1 + 1)) * (1 / (1 - l / 2)) = 1 / (((k:ℝ) + 1) * ((k + 2) * (1 - l / 2))) := by
    have : (k:ℝ) + 1 ≠ 0 := by positivity
    have : (k:ℝ) + 1 + 1 ≠ 0 := by positivity
    rw [show (k:ℝ) + 2 = k + 1 + 1 by ring]; field_simp; ring
  rw [e]
  refine one_div_le_one_div_of_le (by positivity) (mul_le_mul_of_nonneg_left ?_ (by positivity))
  nlinarith
/-- tangent of `1/(1-lx)` at `x = 1/3`; the mean of `1/(k+2)` exceeds `1/3` -/
lemma le_Sl {l : ℝ} (l0 : 0 ≤ l) (l1 : l < 1) : 1 / (1 - l / 3) ≤ Sl l := by
  have h3 : 0 < 1 - l / 3 := by linarith
  set c := 1 / (1 - l / 3) with hc'
  have c0 : 0 < c := one_div_pos.2 h3
  have t1 := tel_hasSum (a := 1) one_pos
  have s1 : Summable fun k : ℕ => 1 / (((k:ℝ) + 1) * (k + 2)) := by simpa using Sl_summable (l := 0) le_rfl one_pos
  have s2 : Summable fun k : ℕ => 1 / (((k:ℝ) + 1) * (k + 2) ^ 2) := by
    refine Summable.of_nonneg_of_le (fun k => by positivity) (fun k => ?_) s1
    have k0 : (0:ℝ) ≤ k := k.cast_nonneg
    exact one_div_le_one_div_of_le (by positivity) (mul_le_mul_of_nonneg_left (by nlinarith) (by positivity))
  have e1 : ∑' k : ℕ, 1 / (((k:ℝ) + 1) * (k + 2)) = 1 := by
    have : HasSum (fun k : ℕ => 1 / (((k:ℝ) + 1) * (k + 2))) 1 := by
      rw [div_one] at t1
      refine t1.congr_fun fun k => ?_
      have h1 : (k:ℝ) + 1 ≠ 0 := by positivity
      have h2 : (k:ℝ) + 1 + 1 ≠ 0 := by positivity
      rw [div_sub_div _ _ h1 h2, show (k:ℝ) + 2 = k + 1 + 1 by ring]; congr 1; ring
    exact this.tsum_eq
  have m : 1 / 3 ≤ ∑' k : ℕ, 1 / (((k:ℝ) + 1) * (k + 2) ^ 2) := by
    refine le_trans ?_ (s2.sum_le_tsum (Finset.range 6) fun k _ => by positivity)
    norm_num [Finset.sum_range_succ]
  have h := ((s1.hasSum.mul_left (c - c ^ 2 * l / 3)).add (s2.hasSum.mul_left (c ^ 2 * l)))
  have le := hasSum_le (fun k => ?_) h (Sl_summable l0 l1).hasSum
  · rw [e1] at le
    change _ ≤ Sl l at le
    nlinarith [mul_le_mul_of_nonneg_left m (show 0 ≤ c ^ 2 * l by positivity)]
  have k0 : (0:ℝ) ≤ k := k.cast_nonneg
  have k1 : (k:ℝ) + 1 ≠ 0 := by positivity
  have k2 : (k:ℝ) + 2 ≠ 0 := by positivity
  have hx : 0 < 1 - l / (k + 2) := by
    have : l / (k + 2) < 1 := by rw [div_lt_one (by positivity)]; linarith
    linarith
  have tan : c - c ^ 2 * l / 3 + c ^ 2 * l * (1 / (k + 2)) ≤ 1 / (1 - l / (k + 2)) := by
    rw [le_div_iff₀ hx]
    have h1 : c * (1 - l / 3) = 1 := by rw [hc']; exact one_div_mul_cancel h3.ne'
    have e : (c - c ^ 2 * l / 3 + c ^ 2 * l * (1 / (k + 2))) * (1 - l / (k + 2))
        = 1 - (c * (l / (k + 2) - l / 3)) ^ 2 := by
      linear_combination (1 + c * (l / (k + 2) - l / 3)) * h1
    rw [e]; linarith [sq_nonneg (c * (l / (k + 2) - l / 3))]
  have e : 1 / (((k:ℝ) + 1) * (k + 2 - l)) = 1 / (1 - l / (k + 2)) * (1 / (((k:ℝ) + 1) * (k + 2))) := by
    rw [one_div_mul_one_div]; congr 1; field_simp
  rw [e]
  refine le_of_eq_of_le ?_ (mul_le_mul_of_nonneg_right tan (by positivity))
  field_simp

/-- `H_λ(0) - J_1 = Σ_{i≥2} J_i/i`, as `S₂/λ` with `S₂ = Σ_{i≥2} h_i(λ)/i` -/
def S2 (l : ℝ) : ℝ := ∑' i : ℕ, hc l (i + 2) / (i + 2)
lemma S2_sum {l : ℝ} (l0 : 0 < l) (l1 : l < 1) : HasSum (fun i : ℕ => hc l (i + 2) / (i + 2))
    (1 + l - l ^ 2 - (1 + l) * (1 - l) ^ 2 * Sl l - (1 - l) * (1 + l / 2) * l) := by
  have h := (hasSum_nat_add_iff' 1).2 (hc_sum l0 l1)
  have c1 : hc l 1 = (1 - l) * (1 + l / 2) * l := by
    rw [hc_eq, pf_succ, pf_zero]; push_cast; ring
  simp only [Finset.sum_range_one, Nat.cast_zero, zero_add, div_one, c1] at h
  refine h.congr_fun fun i => ?_
  push_cast; ring_nf
lemma S2_summable {l : ℝ} (l0 : 0 < l) (l1 : l < 1) : Summable fun i : ℕ => hc l (i + 2) / (i + 2) := (S2_sum l0 l1).summable
lemma S2_eq {l : ℝ} (l0 : 0 < l) (l1 : l < 1) :
    S2 l = 1 + l - l ^ 2 - (1 + l) * (1 - l) ^ 2 * Sl l - (1 - l) * (1 + l / 2) * l := (S2_sum l0 l1).tsum_eq
lemma S2_bounds {l : ℝ} (l0 : 0 < l) (l1 : l < 1) :
    1 + l - l ^ 2 - (1 + l) * (1 - l) ^ 2 / (1 - l / 2) - (1 - l) * (1 + l / 2) * l ≤ S2 l ∧
    S2 l ≤ 1 + l - l ^ 2 - (1 + l) * (1 - l) ^ 2 / (1 - l / 3) - (1 - l) * (1 + l / 2) * l := by
  rw [S2_eq l0 l1]
  have p : 0 ≤ (1 + l) * (1 - l) ^ 2 := mul_nonneg (by linarith) (sq_nonneg _)
  have h1 := mul_le_mul_of_nonneg_left (Sl_le l0.le l1) p
  have h2 := mul_le_mul_of_nonneg_left (le_Sl l0.le l1) p
  rw [mul_one_div] at h1 h2
  constructor <;> linarith

/-- the short sum from `i = 2` with nonnegative `x = h/2` -/
lemma T2_pos {j x γ g : ℝ} (j0 : 0 < j) (j1 : j < 1) (x0 : 0 ≤ x) (g0 : 0 ≤ g) (hg : γ ≤ g) (hl : -1 ≤ γ) :
    S2 j * x / (1 + g / 2) ≤ ∑' i : ℕ, hc j (i + 2) * x / (i + 2 + γ) := by
  have s := ((S2_summable j0 j1).hasSum.mul_right (x / (1 + g / 2)))
  rw [mul_div_assoc]
  have bd : ∀ i : ℕ, 0 ≤ hc j (i+2) * x / (i + 2 + γ) := fun i => by
    have := hc_nonneg j0 j1.le (i+2)
    have : (0:ℝ) < i + 2 + γ := by linarith [i.cast_nonneg (α := ℝ)]
    positivity
  have s' : Summable fun i : ℕ => hc j (i + 2) * x / (i + 2 + γ) := by
    refine Summable.of_nonneg_of_le bd (fun i => ?_) ((S2_summable j0 j1).mul_left (2 * x))
    have h0 := hc_nonneg j0 j1.le (i+2)
    have i0 := i.cast_nonneg (α := ℝ)
    rw [mul_div_assoc', div_le_div_iff₀ (by linarith) (by linarith)]
    nlinarith [mul_nonneg (mul_nonneg h0 x0) (show (0:ℝ) ≤ i + 2 + 2 * γ by linarith)]
  refine hasSum_le (fun i => ?_) s s'.hasSum
  have h0 := hc_nonneg j0 j1.le (i+2)
  have i0 := i.cast_nonneg (α := ℝ)
  rw [div_mul_div_comm, div_le_div_iff₀ (mul_pos (by linarith) (by linarith)) (by linarith)]
  refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg h0 x0)
  nlinarith [mul_nonneg i0 g0]
/-- the same with `x ≤ 0`, the term `i = 2` kept apart -/
lemma T2_neg {j x γ g : ℝ} (j0 : 0 < j) (j1 : j < 1) (x0 : x ≤ 0) (g0 : 0 ≤ g) (g1 : g < 1) (hg : -g ≤ γ) :
    (hc j 2 / 2 / (1 - g / 2) + (S2 j - hc j 2 / 2) / (1 - g / 3)) * x ≤ ∑' i : ℕ, hc j (i + 2) * x / (i + 2 + γ) := by
  have h2 : 0 < 1 - g / 2 := by linarith
  have h3 : 0 < 1 - g / 3 := by linarith
  have s := S2_summable j0 j1
  have s1 := (summable_nat_add_iff 1).2 s
  have e1 : ∑' i : ℕ, hc j (i + 1 + 2) / (((i+1 : ℕ):ℝ) + 2) = S2 j - hc j 2 / 2 := by
    have := s.tsum_eq_zero_add
    simp only [Nat.cast_zero, zero_add] at this
    unfold S2; rw [this]; ring
  have den : ∀ i : ℕ, 0 < (i:ℝ) + 2 + γ := fun i => by linarith [i.cast_nonneg (α := ℝ)]
  have t : Summable fun i : ℕ => hc j (i + 2) / (i + 2 + γ) := by
    refine Summable.of_nonneg_of_le (fun i => ?_) (fun i => ?_) (s.mul_left 2)
    · have := hc_nonneg j0 j1.le (i+2); have := den i; positivity
    have h0 := hc_nonneg j0 j1.le (i+2)
    have i0 := i.cast_nonneg (α := ℝ)
    rw [mul_div_assoc', div_le_div_iff₀ (den i) (by linarith)]
    nlinarith [mul_nonneg h0 (show (0:ℝ) ≤ i + 2 + 2 * γ by linarith)]
  have le : ∑' i : ℕ, hc j (i + 2) / (i + 2 + γ) ≤ hc j 2 / 2 / (1 - g / 2) + (S2 j - hc j 2 / 2) / (1 - g / 3) := by
    rw [t.tsum_eq_zero_add]
    refine add_le_add ?_ ?_
    · have h0 := hc_nonneg j0 j1.le 2
      simp only [Nat.cast_zero, zero_add]
      rw [div_div]
      exact div_le_div_of_nonneg_left h0 (by positivity) (by linarith)
    · rw [← e1, ← tsum_div_const]
      refine Summable.tsum_le_tsum (fun i => ?_) ((summable_nat_add_iff 1).2 t) (s1.div_const _)
      have h0 := hc_nonneg j0 j1.le (i+1+2)
      have i0 := i.cast_nonneg (α := ℝ)
      rw [div_div]
      refine div_le_div_of_nonneg_left h0 (mul_pos (by positivity) h3) ?_
      push_cast; nlinarith [mul_nonneg i0 g0]
  have e : ∑' i : ℕ, hc j (i + 2) * x / (i + 2 + γ) = (∑' i : ℕ, hc j (i + 2) / (i + 2 + γ)) * x := by
    rw [← tsum_mul_right]; exact tsum_congr fun i => by ring
  rw [e]; exact mul_le_mul_of_nonpos_right le x0
end
end Smol1
