import Pos.S07g
import Pos.S07h

/-! UPPER-EDGE-93, section 1: `q < .43` after contact (PAPER.md 7392-7418). -/
namespace Smol1
open Real Set MeasureTheory Filter Topology

noncomputable section

lemma s07_pow {M N n : ℝ} (M0 : 0 ≤ M) (h : M ≤ N ^ 17) (N0 : 0 ≤ N) (N1 : N ≤ 1) (n0 : 0.06 ≤ n) : M ^ n ≤ N := by
  have M1 : M ≤ 1 := h.trans (pow_le_one₀ N0 N1)
  rcases eq_or_lt_of_le M0 with e | m
  · rw [← e, zero_rpow (by linarith : (0:ℝ) < n).ne']; exact N0
  have a : M ^ n ≤ M ^ (0.06:ℝ) := rpow_le_rpow_of_exponent_ge m M1 n0
  have b : M ^ (0.06:ℝ) ≤ (N ^ 17) ^ (0.06:ℝ) := rpow_le_rpow M0 h (by norm_num)
  have c : (N ^ 17) ^ (0.06:ℝ) = N ^ (1.02:ℝ) := by
    rw [← rpow_natCast N 17, ← rpow_mul N0]; norm_num
  have N0' : 0 < N := lt_of_le_of_ne N0 fun e => by rw [← e] at h; norm_num at h; linarith
  have d : N ^ (1.02:ℝ) ≤ N := by
    have := rpow_le_rpow_of_exponent_ge N0' N1 (show (1:ℝ) ≤ 1.02 by norm_num)
    rwa [rpow_one] at this
  linarith

lemma s07_pow1 {M X n : ℝ} (M0 : 0 ≤ M) (h : M ≤ X) (X1 : 1 ≤ X) (n0 : 0 ≤ n) (n1 : n ≤ 1) : M ^ n ≤ X := by
  have a := rpow_le_rpow M0 h n0
  have b := rpow_le_rpow_of_exponent_le X1 n1
  rw [rpow_one] at b
  linarith

/-- `Z / P <= kappa(q/N)` and the ratios, `N >= M_1^n` -/
lemma s07_Zup {a b : ℝ} {φ : ℝ → ℝ} (hb : 0 < b) (hab : b < a) (hs : a + b < 1) (h : 0.93 ≤ a) (h' : a ≤ 0.94)
    (p : Pr a b φ) (t N : ℝ) (q43 : Qp a b (dens φ) t ≤ 0.43) (N0 : 0.956 ≤ N) (N1 : N ≤ 1.02)
    (MN : Mt (dens φ) 1 t ^ (1 - a) ≤ N) :
    let q := Qp a b (dens φ) t; let w := sl b (dens φ) t; let u := sl a (dens φ) t
    let k1 := q / (N - q); let R := (1 - u) / (1 - w)
    0 < k1 ∧ k1 ≤ R ∧ ps_Z a b (dens φ) t ≤ Pp a b (dens φ) t * (1 - k1) ∧ 0 ≤ u - w ∧ u - w ≤ 1 ∧
      (u - w) / (2 - (u - w)) ≤ 1 - 2 * q / N := by
  intro q w u k1 R
  have A := adm hb hab hs p t
  have q0 : 0 < q := A.Q0
  have w0 : 0 < w := A.w0
  have wu : w ≤ u := A.wu
  have u1 : u < 1 := A.u1
  have Nq : 0 < N - q := by have : q ≤ 0.43 := q43; linarith
  have l0 : 0 < 1 - w := by linarith
  have g0 : 0 < 1 - u := by linarith
  have k10 : 0 < k1 := div_pos q0 Nq
  have I1 : q * (2 - u - w) ≤ Mt (dens φ) 1 t ^ (1 - a) * (1 - u) := A.I1
  have I1' : q * (2 - u - w) ≤ N * (1 - u) := I1.trans (mul_le_mul_of_nonneg_right MN g0.le)
  have gR : 1 - u = R * (1 - w) := by
    show _ = (1 - u) / (1 - w) * _
    rw [div_mul_cancel₀ _ l0.ne']
  have kR : k1 ≤ R := by
    show q / (N - q) ≤ (1 - u) / (1 - w)
    rw [div_le_div_iff₀ Nq l0]
    linarith
  have R1 : R ≤ 1 := by
    show (1 - u) / (1 - w) ≤ 1
    rw [div_le_one l0]; linarith
  have R0 : 0 < R := div_pos g0 l0
  -- `D >= k1`
  have n0 : 0.06 ≤ 1 - a := by linarith
  have n1 : 1 - a ≤ 0.07 := by linarith
  have C1 := (s07_C (a := a) n0 n1).1
  have C2 := (s07_C (a := a) n0 n1).2
  set C := (2.2:ℝ) ^ (1 - a) with hC
  have Cq : 0 < C - q := by have : q ≤ 0.43 := q43; linarith
  set T := ps_Tq a q with hT
  have eT : T = q / (C - q) := rfl
  have T0 : 0 < T := div_pos q0 Cq
  have DT : 1.35 * T ≤ (1.35 + 0.60 * T) * T := by
    have := mul_nonneg T0.le T0.le
    linarith
  have kD : k1 ≤ (1.35 + 0.60 * T) * T := by
    refine le_trans ?_ DT
    show q / (N - q) ≤ 1.35 * T
    rw [eT, mul_div_assoc', div_le_div_iff₀ Nq Cq]
    have : C - q ≤ 1.35 * (N - q) := by have : q ≤ 0.43 := q43; linarith
    have := mul_le_mul_of_nonneg_left this q0.le
    linarith
  have Z : ps_Z a b (dens φ) t = Pp a b (dens φ) t * (u - (1.35 + 0.60 * T) * T * w) := rfl
  have Zle : u - (1.35 + 0.60 * T) * T * w ≤ 1 - k1 := by
    have a1 := mul_le_mul_of_nonneg_right kR l0.le
    have a2 := mul_le_mul_of_nonneg_right kD w0.le
    linarith
  have P0 : 0 < Pp a b (dens φ) t := A.P0
  refine ⟨k10, kR, ?_, by linarith, by linarith, ?_⟩
  · rw [Z]; exact mul_le_mul_of_nonneg_left Zle P0.le
  have e : u - w = (1 - w) * (1 - R) := by
    have : u = 1 - R * (1 - w) := by linarith
    rw [this]; ring
  have kk : u - w ≤ 1 - R := by
    rw [e]
    exact mul_le_of_le_one_left (by linarith) (by linarith)
  have z1 : (u - w) / (2 - (u - w)) ≤ (1 - R) / (1 + R) := by
    rw [div_le_div_iff₀ (by linarith) (by linarith)]
    linarith
  refine z1.trans ?_
  have N0' : 0 < N := by linarith
  have qR : q ≤ R * (N - q) := (div_le_iff₀ Nq).1 kR
  rw [div_le_iff₀ (by linarith)]
  have e2 : (1 - 2 * q / N) * (1 + R) = (N - 2 * q) * (1 + R) / N := by field_simp <;> ring
  rw [e2, le_div_iff₀ N0']
  linarith

/-- `w <= n` where `q` first reaches a level -/
lemma s07_firstw {a b : ℝ} {φ : ℝ → ℝ} (hb : 0 < b) (hab : b < a) (hs : a + b < 1) (p : Pr a b φ) {x τ : ℝ}
    (xτ : x < τ) (le : ∀ y ∈ Icc x τ, Qp a b (dens φ) y ≤ Qp a b (dens φ) τ) : sl b (dens φ) τ ≤ 1 - a := by
  have d := (PQ_deriv hb hab hs p τ).2.1
  have sl' := (hasDerivAt_iff_tendsto_slope.1 d).mono_left
    (nhdsWithin_mono τ (show Iio τ ⊆ {τ}ᶜ from fun s hs => ne_of_lt hs))
  have nn : 0 ≤ Qp a b (dens φ) τ * (1 - a - sl b (dens φ) τ) := by
    refine ge_of_tendsto sl' ?_
    filter_upwards [Ico_mem_nhdsLT xτ] with y hy
    rw [slope_def_field]
    exact div_nonneg_of_nonpos (by have := le y ⟨hy.1, hy.2.le⟩; linarith) (by linarith [hy.2])
  have q0 : 0 < Qp a b (dens φ) τ := (adm hb hab hs p τ).Q0
  have := (mul_nonneg_iff_of_pos_left q0).1 nn
  linarith

set_option maxHeartbeats 400000 in
/-- UPPER-EDGE-93 §1: `q < .43` after a downward contact -/
theorem s07_q43 {a b : ℝ} {φ : ℝ → ℝ} (hb : 0 < b) (hab : b < a) (hs : a + b < 1) (h : 0.93 ≤ a) (h' : a ≤ 0.94)
    (p : Pr a b φ) (t1 t : ℝ) (t1t : t1 ≤ t) (Pt1 : Pp a b (dens φ) t1 = (1 - a) / 1.23)
    (gt1 : 1 - sl a (dens φ) t1 ≤ b) : Qp a b (dens φ) t < 0.43 := by
  by_contra hcon
  push Not at hcon
  set n := 1 - a with hn
  have n0 : 0.06 ≤ n := by rw [hn]; linarith
  have n1 : n ≤ 0.07 := by rw [hn]; linarith
  have bn : b < n := by rw [hn]; linarith
  have b7 : b < 0.07 := by linarith
  have n' : 0 < n := by linarith
  have cq : Continuous (Qp a b (dens φ)) := continuous_iff_continuousAt.2 fun x =>
    (PQ_deriv hb hab hs p x).2.1.continuousAt
  have cP : Continuous (Pp a b (dens φ)) := continuous_iff_continuousAt.2 fun x =>
    (PQ_deriv hb hab hs p x).1.continuousAt
  have qpos : ∀ r, 0 < Qp a b (dens φ) r := fun r => (adm hb hab hs p r).Q0
  have p12 : n / 1.23 ≤ 0.057 := by rw [div_le_iff₀ (by norm_num)]; linarith
  have C1 := (s07_C (a := a) n0 n1).1
  have C2 := (s07_C (a := a) n0 n1).2
  have q0le : s07_q0 a b ≤ 0.074 := by
    have ab : 0 < a + b := by linarith
    have q0n : s07_q0 a b ≤ n * (2.2:ℝ) ^ (1 - a) := by
      rw [s07_q0, div_le_iff₀ ab]
      have : b ≤ n * (a + b) := by
        have e : n * (a + b) - b = (1 - a - b) * a := by rw [hn]; ring
        have := mul_nonneg (show 0 ≤ 1 - a - b by linarith) (show 0 ≤ a by linarith)
        linarith
      have := mul_le_mul_of_nonneg_right this (show 0 ≤ (2.2:ℝ) ^ (1 - a) by linarith)
      linarith
    have := mul_le_mul n1 C2 (by linarith) (by norm_num)
    linarith
  have qt1 : Qp a b (dens φ) t1 < s07_q0 a b := by
    by_contra c
    push Not at c
    have := (s07_high hb hab hs h h' p t1 Pt1.le c).1
    linarith
  -- the first hit of `.43`
  obtain ⟨τ, hτ, qτ, below⟩ := ps_first cq t1t (M := 0.43) (by linarith) hcon
  have t1τ : t1 < τ := lt_of_le_of_ne hτ.1 fun e => by rw [← e] at qτ; linarith
  have wn : sl b (dens φ) τ ≤ n := s07_firstw hb hab hs p t1τ fun y hy => by rw [qτ]; exact below y hy
  -- `P <= p_c`
  set pc : ℝ := 1.149 * n with hpc
  have l2n : -log (2 * n) * n ≤ 0.13764 := by
    have L := s07_logs
    have t' := s07_tan (x := n) (c := 0.07) n' (by norm_num)
    have l14 : -1.96612 ≤ log 0.14 ∧ log 0.14 ≤ -1.96611 := by
      have e : (0.14:ℝ) = (1 - (-0.12)) * (1 / 2 ^ 3) := by norm_num
      have u := (s07_log (x := -0.12) (by norm_num [abs_of_nonpos]) 8)
      have l := log_two_lt_d9
      have l' := log_two_gt_d9
      rw [e, log_mul (by norm_num) (by norm_num), one_div, log_inv, log_pow]
      norm_num [Finset.sum_range_succ, abs_of_nonpos] at u ⊢
      constructor <;> linarith [u.1, u.2]
    have e1 : log (2 * n) = log 2 + log n := log_mul two_ne_zero n'.ne'
    have e2 : log 0.14 = log 2 + log 0.07 := by
      rw [← log_mul two_ne_zero (by norm_num)]; norm_num
    have := mul_nonneg (show 0 ≤ 0.07 - n by linarith) (show 0 ≤ -log 0.14 - 1 by linarith [l14.2])
    rw [e1]
    rw [e2] at this l14
    linarith [l14.1]
  have Pτ : Pp a b (dens φ) τ ≤ pc := by
    have A := adm hb hab hs p τ
    have P0 : 0 < Pp a b (dens φ) τ := A.P0
    have cr := ps_cross hb hab hs p τ
    simp only at cr
    set P := Pp a b (dens φ) τ with hP
    set w := sl b (dens φ) τ with hw
    have w0 : 0 < w := A.w0
    have mb : 0 < 1 - b := by linarith
    have d : 0 < 1 - w / 3 := by linarith
    have e0 : 0 ≤ b / (1 - b) := div_nonneg hb.le mb.le
    have c1 : P * (2 * P) ^ (b / (1 - b)) ≤ n := by
      refine le_trans (mul_le_mul_of_nonneg_left (rpow_le_rpow (by linarith) ?_ e0) P0.le) (cr.trans wn)
      rw [le_div_iff₀ d]
      have := mul_nonneg P0.le w0.le
      linarith
    have l1 := log_le_log (mul_pos P0 (rpow_pos_of_pos (by linarith) _)) c1
    rw [log_mul P0.ne' (rpow_pos_of_pos (by linarith) _).ne', log_rpow (by linarith),
      log_mul two_ne_zero P0.ne'] at l1
    have l2 : log P + b * log 2 ≤ (1 - b) * log n := by
      have := mul_le_mul_of_nonneg_left l1 mb.le
      have e : (1 - b) * (log P + b / (1 - b) * (log 2 + log P)) = log P + b * log 2 := by
        have := mb.ne'; field_simp <;> ring
      linarith
    have l3 : log P ≤ log n + (-log (2 * n)) * b := by
      rw [log_mul two_ne_zero n'.ne']; linarith
    have l4 : -log (2 * n) * b ≤ 0.13764 := by
      have c0 : 0 ≤ -log (2 * n) := neg_nonneg.2 (log_nonpos (by linarith) (by linarith))
      exact (mul_le_mul_of_nonneg_left bn.le c0).trans l2n
    have l5 : 0.13764 ≤ log 1.149 := by
      have e : (1.149:ℝ) = 1 - (-0.149) := by norm_num
      rw [e]
      have := (s07_log (x := -0.149) (by norm_num [abs_of_nonpos]) 6).1
      norm_num [Finset.sum_range_succ, abs_of_nonpos] at this ⊢; linarith
    have : log P ≤ log pc := by
      rw [hpc, log_mul (by norm_num) n'.ne']; linarith
    exact (log_le_log_iff P0 (mul_pos (by norm_num) n')).1 this
  have pc81 : pc ≤ 0.081 := by rw [hpc]; linarith
  -- the last hit of `.25`
  set S := {x | x ∈ Icc t1 τ ∧ Qp a b (dens φ) x ≤ 0.25} with hS
  have ne : S.Nonempty := ⟨t1, ⟨le_rfl, hτ.1⟩, by linarith⟩
  have bd : BddAbove S := ⟨τ, fun x hx => hx.1.2⟩
  have cl : IsClosed S := isClosed_Icc.inter (isClosed_le cq continuous_const)
  have mem := cl.csSup_mem ne bd
  set s := sSup S with hsd
  have sτ : s < τ := lt_of_le_of_ne mem.1.2 fun e => by
    have := mem.2; rw [e, qτ] at this; norm_num at this
  have after : ∀ x ∈ Ioc s τ, 0.25 < Qp a b (dens φ) x := by
    intro x hx
    by_contra h0
    have : x ≤ s := le_csSup bd ⟨⟨mem.1.1.trans hx.1.le, hx.2⟩, not_lt.1 h0⟩
    linarith [hx.1]
  have qs : Qp a b (dens φ) s = 0.25 := by
    refine le_antisymm mem.2 ?_
    have lim : Tendsto (Qp a b (dens φ)) (𝓝[>] s) (𝓝 (Qp a b (dens φ) s)) :=
      (cq.tendsto s).mono_left nhdsWithin_le_nhds
    refine ge_of_tendsto lim ?_
    filter_upwards [Ioc_mem_nhdsGT sτ] with x hx using (after x hx).le
  have qr : ∀ x ∈ Icc s τ, 0.25 ≤ Qp a b (dens φ) x ∧ Qp a b (dens φ) x ≤ 0.43 := by
    intro x hx
    refine ⟨?_, below x ⟨mem.1.1.trans hx.1, hx.2⟩⟩
    rcases eq_or_lt_of_le hx.1 with e | c
    · rw [← e, qs]
    · exact (after x ⟨c, hx.2⟩).le
  -- `g > .26` while `P <= p_c`
  have gbig : ∀ x ∈ Icc s τ, Pp a b (dens φ) x ≤ 0.081 → 0.26 < 1 - sl a (dens φ) x := by
    intro x hx Px
    have A := adm hb hab hs p x
    have M := ps_M1_le hb hab hs p x
    have Mb := ps_Mb_le hb hab hs p x
    have W := s07_w129 hb hab hs h h' p x
    simp only at M
    obtain ⟨q25, q43⟩ := qr x hx
    set u := sl a (dens φ) x with hu
    set w := sl b (dens φ) x with hw
    set q := Qp a b (dens φ) x with hqd
    have w0 : 0 < w := A.w0
    have u1 : u < 1 := A.u1
    have wu : w ≤ u := A.wu
    have ws : w ≤ 0.105 := by linarith
    have l0 : 0 < 1 - w := by linarith
    have g0 : 0 < 1 - u := by linarith
    have M2 : Mt (dens φ) 1 x ≤ 1 + w := by
      have R0 : 0 ≤ (1 - u) / (1 - w) := div_nonneg g0.le l0.le
      have R1 : (1 - u) / (1 - w) ≤ 1 := by rw [div_le_one l0]; linarith
      have a1 : (Pp a b (dens φ) x * Mt (dens φ) b x + 2 * w - 1) * ((1 - u) / (1 - w)) ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg (by linarith) R0
      linarith
    have Mn : Mt (dens φ) 1 x ^ (1 - a) ≤ 1.105 :=
      s07_pow1 A.M0.le (M2.trans (by linarith)) (by norm_num) (by linarith) (by linarith)
    have I1 : q * (2 - u - w) ≤ Mt (dens φ) 1 x ^ (1 - a) * (1 - u) := A.I1
    have I2 : q * (2 - u - w) ≤ 1.105 * (1 - u) := I1.trans (mul_le_mul_of_nonneg_right Mn g0.le)
    have a1 : 0.25 * (1 - w) ≤ q * (1 - w) := mul_le_mul_of_nonneg_right q25 l0.le
    have a2 : (1 - u) * (1.105 - q) ≤ (1 - u) * (1.105 - 0.25) :=
      mul_le_mul_of_nonneg_left (by linarith) g0.le
    linarith
  have dP : ∀ x, HasDerivAt (Pp a b (dens φ)) (Pp a b (dens φ) x * (1 - sl a (dens φ) x - b)) x :=
    fun x => (PQ_deriv hb hab hs p x).1
  have Pall : ∀ x ∈ Icc s τ, Pp a b (dens φ) x ≤ pc := by
    intro x hx
    by_contra c
    push Not at c
    obtain ⟨σ, hσ, e, bel⟩ := ps_first (f := fun y => -Pp a b (dens φ) y) cP.neg hx.2 (M := -pc) (by linarith)
      (by linarith)
    have e' : Pp a b (dens φ) σ = pc := by linarith
    have xσ : x < σ := lt_of_le_of_ne hσ.1 fun h0 => by rw [← h0] at e'; linarith
    have sl' := (hasDerivAt_iff_tendsto_slope.1 (dP σ)).mono_left
      (nhdsWithin_mono σ (show Iio σ ⊆ {σ}ᶜ from fun s hs => ne_of_lt hs))
    have np : Pp a b (dens φ) σ * (1 - sl a (dens φ) σ - b) ≤ 0 := by
      refine le_of_tendsto sl' ?_
      filter_upwards [Ico_mem_nhdsLT xσ] with y hy
      rw [slope_def_field]
      have := bel y ⟨hy.1, hy.2.le⟩
      exact div_nonpos_of_nonneg_of_nonpos (by linarith) (by linarith [hy.2])
    have g := gbig σ ⟨hx.1.trans hσ.1, hσ.2⟩ (by rw [e']; exact pc81)
    have P0 : 0 < Pp a b (dens φ) σ := (adm hb hab hs p σ).P0
    have := mul_pos P0 (show 0 < 1 - sl a (dens φ) σ - b by linarith)
    linarith
  -- lengths
  have mP : MonotoneOn (fun y => log (Pp a b (dens φ) y) - 0.19 * y) (Icc s τ) := by
    have d : ∀ y, HasDerivAt (fun y => log (Pp a b (dens φ) y) - 0.19 * y) (1 - sl a (dens φ) y - b - 0.19) y := by
      intro y
      have P0 : 0 < Pp a b (dens φ) y := (adm hb hab hs p y).P0
      have := ((dP y).log P0.ne').sub ((hasDerivAt_id y).const_mul 0.19)
      refine this.congr_deriv ?_
      have := P0.ne'
      field_simp <;> ring
    refine monotoneOn_of_deriv_nonneg (convex_Icc _ _) (fun y _ => (d y).continuousAt.continuousWithinAt)
      (fun y _ => (d y).differentiableAt.differentiableWithinAt) fun y hy => ?_
    rw [interior_Icc] at hy
    have ym : y ∈ Icc s τ := ⟨hy.1.le, hy.2.le⟩
    rw [(d y).deriv]
    have := gbig y ym ((Pall y ym).trans pc81)
    linarith
  have aq : AntitoneOn (fun y => log (Qp a b (dens φ) y) - n * y) (Icc s τ) := by
    have d : ∀ y, HasDerivAt (fun y => log (Qp a b (dens φ) y) - n * y) (-sl b (dens φ) y) y := by
      intro y
      have Q0 := qpos y
      have := (((PQ_deriv hb hab hs p y).2.1).log Q0.ne').sub ((hasDerivAt_id y).const_mul n)
      refine this.congr_deriv ?_
      have := Q0.ne'
      rw [← hn]; field_simp <;> ring
    refine antitoneOn_of_deriv_nonpos (convex_Icc _ _) (fun y _ => (d y).continuousAt.continuousWithinAt)
      (fun y _ => (d y).differentiableAt.differentiableWithinAt) fun y _ => ?_
    rw [(d y).deriv]
    have := (adm hb hab hs p y).w0
    linarith
  have m1 := mP ⟨le_rfl, sτ.le⟩ ⟨sτ.le, le_rfl⟩ sτ.le
  have m2 := aq ⟨le_rfl, sτ.le⟩ ⟨sτ.le, le_rfl⟩ sτ.le
  simp only at m1 m2
  rw [qτ, qs] at m2
  have Ps0 : 0 < Pp a b (dens φ) s := (adm hb hab hs p s).P0
  have Pτ0 : 0 < Pp a b (dens φ) τ := (adm hb hab hs p τ).P0
  have lr : 0.542 ≤ log 0.43 - log 0.25 := by
    rw [← log_div (by norm_num) (by norm_num)]
    have e : (0.43:ℝ) / 0.25 = (1 - 0.14) * 2 := by norm_num
    rw [e, log_mul (by norm_num) two_ne_zero]
    have := (s07_log (x := 0.14) (by norm_num [abs_of_nonneg]) 6).1
    have := log_two_gt_d9
    norm_num [Finset.sum_range_succ, abs_of_nonneg] at this ⊢; linarith
  have len : 7.74 ≤ τ - s := by
    have a1 : n * (τ - s) ≤ 0.07 * (τ - s) := mul_le_mul_of_nonneg_right n1 (by linarith)
    linarith
  have Ps : Pp a b (dens φ) s < n / 1.23 := by
    have a1 : log (Pp a b (dens φ) τ) ≤ log pc := log_le_log Pτ0 Pτ
    have e1 : log pc = log 1.149 + log n := by rw [hpc, log_mul (by norm_num) n'.ne']
    have l5 : log 1.149 ≤ 0.1389 := by
      have e : (1.149:ℝ) = 1 - (-0.149) := by norm_num
      rw [e]
      have := (s07_log (x := -0.149) (by norm_num [abs_of_nonpos]) 6).2
      norm_num [Finset.sum_range_succ, abs_of_nonpos] at this ⊢; linarith
    have l6 : log 1.23 ≤ 0.208 := by
      have e : (1.23:ℝ) = 1 - (-0.23) := by norm_num
      rw [e]
      have := (s07_log (x := -0.23) (by norm_num [abs_of_nonpos]) 6).2
      norm_num [Finset.sum_range_succ, abs_of_nonpos] at this ⊢; linarith
    have : log (Pp a b (dens φ) s) < log (n / 1.23) := by
      rw [log_div n'.ne' (by norm_num)]; linarith
    exact (log_lt_log_iff Ps0 (div_pos n' (by norm_num))).1 this
  -- the visit through `s`, carried to `τ`
  obtain ⟨t2, t12, V⟩ := ps_visit hb hab hs p mem.1.1 (L := n / 1.23) Pt1.ge Ps
  obtain ⟨Zs, Ts⟩ := s07_transfer hb hab hs h h' p t2 s V
  have Zτ := s07_carry hb hab hs h h' p s τ sτ.le (fun x hx => (Pall x hx).trans (pc81.trans (by norm_num)))
    (fun x hx => by have := (qr x hx).1; linarith) Zs Ts
  obtain ⟨Z0, Zb⟩ := Zτ
  have Pr := (s07_price_of hb hab hs h h' p τ qτ.le).trans Zb
  rw [← hn, qτ] at Pr
  -- the height
  set Z := ps_Z a b (dens φ) τ with hZ
  have lZ : log 0.416 - s07_Lg 0.43 n ≤ log Z := by
    have e : n * log 0.416 - 0.744 + (0.07 - n) - n * log (max (0.43:ℝ) 0.3 / 0.43) - log (1 - 0.43 / (2.2:ℝ) ^ n)
        = n * (log 0.416 - s07_Lg 0.43 n) := by
      rw [max_eq_left (by norm_num : (0.3:ℝ) ≤ 0.43), div_self (by norm_num : (0.43:ℝ) ≠ 0), log_one, mul_zero, sub_zero]
      unfold s07_Lg
      rw [div_self (by norm_num : (0.43:ℝ) ≠ 0), log_one, add_zero]
      have := n'.ne'
      field_simp <;> ring
    rw [e] at Pr
    exact le_of_mul_le_mul_left Pr n'
  have H : n ^ 1 * (1 - 0 / n) * exp (s07_Lg 0.43 n) ≤ 1.872 :=
    s07_hconv (j := 1) (q := 0.43) (c := 0) le_rfl (by norm_num) le_rfl le_rfl (by norm_num) (fun h => absurd rfl h)
      n0 n1
      (by rw [pow_one, zero_div, sub_zero, mul_one]
          exact (mul_le_mul_of_nonneg_left s07_e43_6 (by norm_num)).trans (by norm_num))
      (by rw [pow_one, zero_div, sub_zero, mul_one]
          exact (mul_le_mul_of_nonneg_left s07_e43_7 (by norm_num)).trans (by norm_num))
  rw [pow_one, zero_div, sub_zero, mul_one] at H
  have Zlow : 0.222 * n < Z := by
    have e1 : 0.416 * exp (-s07_Lg 0.43 n) ≤ Z := by
      have := exp_le_exp.2 lZ
      rwa [sub_eq_add_neg, exp_add, exp_log (by norm_num), exp_log Z0] at this
    rw [exp_neg, ← div_eq_mul_inv, div_le_iff₀ (exp_pos _)] at e1
    have e2 := mul_le_mul_of_nonneg_left H Z0.le
    have e3 : n * 0.416 ≤ Z * 1.872 := by
      have := mul_le_mul_of_nonneg_left e1 n'.le
      linarith
    linarith
  -- the upper bound
  have Zhi : Z ≤ 0.21 * n := by
    have A := adm hb hab hs p τ
    have M := ps_M1_le hb hab hs p τ
    have Mb := ps_Mb_le hb hab hs p τ
    simp only at M
    set u := sl a (dens φ) τ with hu
    set w := sl b (dens φ) τ with hw
    have w0 : 0 < w := A.w0
    have u1 : u < 1 := A.u1
    have wu : w ≤ u := A.wu
    have w7 : w ≤ 0.07 := wn.trans n1
    have l0 : 0 < 1 - w := by linarith
    have g0 : 0 < 1 - u := by linarith
    set R := (1 - u) / (1 - w) with hR
    have R0 : 0 ≤ R := div_nonneg g0.le l0.le
    have M2 : Mt (dens φ) 1 τ ≤ 1.07 - 0.79 * R := by
      have a1 : (Pp a b (dens φ) τ * Mt (dens φ) b τ + 2 * w - 1) * R ≤ -0.79 * R :=
        mul_le_mul_of_nonneg_right (by linarith) R0
      linarith
    have M1 : 0 < Mt (dens φ) 1 τ := A.M0
    have gR : 1 - u = R * (1 - w) := by rw [hR, div_mul_cancel₀ _ l0.ne']
    have I1 : Qp a b (dens φ) τ * (2 - u - w) ≤ Mt (dens φ) 1 τ ^ (1 - a) * (1 - u) := A.I1
    rw [qτ] at I1
    -- `R >= q/(N-q)`
    have RN : ∀ N : ℝ, Mt (dens φ) 1 τ ^ (1 - a) ≤ N → 0.43 ≤ R * (N - 0.43) := by
      intro N hN
      have a1 := I1.trans (mul_le_mul_of_nonneg_right hN g0.le)
      have a2 : 0.43 * (R + 1) * (1 - w) ≤ N * R * (1 - w) := by
        have e1 : 0.43 * (2 - u - w) = 0.43 * (R + 1) * (1 - w) := by
          rw [show 2 - u - w = (1 - u) + (1 - w) by ring, gR]; ring
        have e2 : N * (1 - u) = N * R * (1 - w) := by rw [gR]; ring
        linarith
      have := le_of_mul_le_mul_right a2 l0
      linarith
    have N1 := RN 1.07 (s07_pow1 M1.le (M2.trans (by linarith)) (by norm_num) (by linarith) (by linarith))
    have M3 : Mt (dens φ) 1 τ ≤ 0.54 := by linarith
    have N2 := RN 0.968 (s07_pow M1.le (M3.trans (by norm_num : (0.54:ℝ) ≤ 0.968 ^ 17)) (by norm_num)
      (by norm_num) (by linarith))
    have M4 : Mt (dens φ) 1 τ ≤ 0.439 := by linarith
    have N3 := RN 0.956 (s07_pow M1.le (M4.trans (by norm_num : (0.439:ℝ) ≤ 0.956 ^ 17)) (by norm_num)
      (by norm_num) (by linarith))
    have Nn : Mt (dens φ) 1 τ ^ (1 - a) ≤ 0.956 :=
      s07_pow M1.le (M4.trans (by norm_num : (0.439:ℝ) ≤ 0.956 ^ 17)) (by norm_num) (by norm_num) (by linarith)
    have U0 := s07_Zup hb hab hs h h' p τ 0.956 qτ.le le_rfl (by norm_num) Nn
    simp only at U0
    have U := U0.2.2.1
    rw [qτ, ← hZ] at U
    have P0 : 0 < Pp a b (dens φ) τ := A.P0
    have k : (1:ℝ) - 0.43 / (0.956 - 0.43) ≤ 0.1826 := by norm_num
    have U2 := U.trans (mul_le_mul_of_nonneg_left k P0.le)
    rw [hpc] at Pτ
    linarith
  linarith

end
end Smol1
