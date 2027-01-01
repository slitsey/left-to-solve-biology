import Pos.S07c

/-! UPPER-EDGE-93-ENTRY, section 1: `w <= 1.29 P`, the table of `y`, `M_b`, and FE (4) (PAPER.md 7265-7305). -/
namespace Smol1
open Real Set MeasureTheory

noncomputable section

lemma s07_Gam {b : ℝ} (b0 : 0 ≤ b) (b7 : b ≤ 0.07) : 1 - 0.423 * b ≤ Gamma (2 - b) := by
  have h := (ps_Gb b0 (by linarith)).2
  have g0 : 0 < Gamma (2 - b) := Gamma_pos_of_pos (by linarith)
  have e : lG (2 - b) = log (Gamma (2 - b)) := rfl
  rw [e] at h
  have h1 := exp_le_exp.2 (show -(0.423 * b) ≤ log (Gamma (2 - b)) by linarith)
  rw [exp_log g0] at h1
  linarith [add_one_le_exp (-(0.423 * b))]

/-- `w → 0` on the left -/
lemma s07_wsmall {a b : ℝ} {φ : ℝ → ℝ} (hb : 0 < b) (hab : b < a) (hs : a + b < 1) (p : Pr a b φ) {c : ℝ} (c0 : 0 < c)
    (t : ℝ) : ∃ x ≤ t, ∀ y ≤ x, sl b (dens φ) y < c := by
  have P := p.wp
  have := P.sfin
  have a0 : 0 < a := hb.trans hab
  have ib := ad_mom hb hab hs P (p := 1 + b) (by linarith) (by linarith)
  have i2b := ad_mom hb hab hs P (p := 2 + b) (by linarith) (by linarith)
  set ν := dens φ with hν
  set A := Tr ν b 1 with hA
  set B := Mom ν (2 + b) with hB
  have A0 : 0 < A := ra_tr_pos P one_pos ib
  have B0 : 0 ≤ B := integral_nonneg_of_ae (P.pos.mono fun x x0 => (rpow_pos_of_pos x0 _).le)
  set s1 := min 1 (c * A / (2 * (B + 1))) with hs1
  have s10 : 0 < s1 := lt_min one_pos (div_pos (mul_pos c0 A0) (by linarith))
  refine ⟨min t (log s1), min_le_left _ _, fun y hy => ?_⟩
  set s := exp y with hsdef
  have s0 : 0 < s := exp_pos y
  have ss : s ≤ s1 := by
    have := exp_le_exp.2 (hy.trans (min_le_right _ _))
    rwa [exp_log s10] at this
  have s1' : s ≤ 1 := ss.trans (min_le_left _ _)
  have T0 := ra_tr_pos P s0 ib
  have i1 : Integrable (fun x => (1 - exp (-(s * x))) * x ^ b) ν :=
    (Tr_int P.pos s0 ib).congr (.of_forall fun x => by simp only [k0])
  have i1' : Integrable (fun x => (1 - exp (-(1 * x))) * x ^ b) ν :=
    (Tr_int P.pos one_pos ib).congr (.of_forall fun x => by simp only [k0])
  have i2 : Integrable (fun x => x ^ (1 + b) * exp (-(s * x))) ν := exp_int P.pos s0.le ib
  -- `Tr b s >= s Tr b 1`
  have lo : s * A ≤ Tr ν b s := by
    rw [hA]
    unfold Tr
    rw [← integral_const_mul]
    refine integral_mono_ae (i1'.const_mul s) i1 (P.pos.mono fun x x0 => ?_)
    have h := convexOn_exp.2 (mem_univ (-x)) (mem_univ (0:ℝ)) s0.le (show 0 ≤ 1 - s by linarith) (by ring)
    simp only [smul_eq_mul, mul_zero, add_zero, exp_zero, mul_one] at h
    have h' : s * (1 - exp (-(1 * x))) ≤ 1 - exp (-(s * x)) := by
      rw [one_mul, show -(s * x) = s * -x by ring]; linarith
    have := mul_le_mul_of_nonneg_right h' (rpow_pos_of_pos x0 b).le
    simpa [mul_assoc] using this
  have up : Tr ν b s - s * Tm ν (1 + b) s ≤ s ^ 2 * B := by
    have e : (fun x => (1 - exp (-(s * x))) * x ^ b - s * (x ^ (1 + b) * exp (-(s * x)))) =ᵐ[ν]
        fun x => ed (s * x) * x ^ b := by
      filter_upwards [P.pos] with x x0
      rw [ed, rpow_add x0, rpow_one]; ring
    have eq : Tr ν b s - s * Tm ν (1 + b) s = ∫ x, ed (s * x) * x ^ b ∂ν := by
      rw [← integral_congr_ae e, integral_sub i1 (i2.const_mul s), integral_const_mul]
      rfl
    rw [eq, hB]
    unfold Mom
    rw [← integral_const_mul]
    refine integral_mono_ae ((i1.sub (i2.const_mul s)).congr e) (i2b.const_mul _) (P.pos.mono fun x x0 => ?_)
    have v0 : 0 ≤ s * x := (mul_pos s0 x0).le
    have h := add_one_le_exp (-(s * x))
    have q := mul_le_mul_of_nonneg_left h (show 0 ≤ 1 + s * x by linarith)
    have e1 : ed (s * x) ≤ (s * x) ^ 2 := by rw [ed]; nlinarith only [q]
    have := mul_le_mul_of_nonneg_right e1 (rpow_pos_of_pos x0 b).le
    refine this.trans_eq ?_
    show (s * x) ^ 2 * x ^ b = s ^ 2 * x ^ (2 + b)
    rw [rpow_add x0, rpow_two]; ring
  have w : sl b ν y = (Tr ν b s - s * Tm ν (1 + b) s) / Tr ν b s := by
    rw [ad_sl, ← hsdef]; have := T0.ne'; field_simp
  rw [w, div_lt_iff₀ T0]
  refine lt_of_le_of_lt up ?_
  refine lt_of_lt_of_le ?_ (mul_le_mul_of_nonneg_left lo c0.le)
  have h1 : s * (B + 1) ≤ c * A / 2 := by
    have := ss.trans (min_le_right _ _)
    rw [le_div_iff₀ (by linarith)] at this
    linarith
  have h2 := mul_le_mul_of_nonneg_left h1 s0.le
  have h3 : 0 < s * (c * A) := mul_pos s0 (mul_pos c0 A0)
  have e : s ^ 2 * B = s * (s * (B + 1)) - s ^ 2 := by ring
  have s2 : 0 < s ^ 2 := pow_pos s0 2
  linarith

/-- `w <= 1.29 P` -/
theorem s07_w129 {a b : ℝ} {φ : ℝ → ℝ} (hb : 0 < b) (hab : b < a) (hs : a + b < 1) (h : 0.93 ≤ a) (h' : a ≤ 0.94)
    (p : Pr a b φ) (t : ℝ) : sl b (dens φ) t ≤ 1.29 * Pp a b (dens φ) t := by
  have b7 : b < 0.07 := by linarith
  have M1 : s07_M a b ≤ 0.6242 - 1.96 * b := by rw [s07_M]; linarith
  have M0 : 0.487 ≤ s07_M a b := by rw [s07_M]; linarith
  have Pk := s07_peak hb hab hs h h' p
  set c := 1.29 * s07_M a b with hc
  have c0 : 0 < c := by rw [hc]; linarith
  have cu : c ≤ 0.805218 - 2.5284 * b := by rw [hc]; linarith
  have cb : c < 1 - b := by linarith
  have G := s07_Gam hb.le b7.le
  set k := 1 + b / (1 - c - b) with hk
  have kG : k < 1.29 * Gamma (2 - b) := by
    have d : 0 < 1 - c - b := by linarith
    have : b / (1 - c - b) ≤ 0.24 := by rw [div_le_iff₀ d]; linarith
    rw [hk]; linarith
  have k0 : 0 < k := by
    rw [hk]; have : 0 ≤ b / (1 - c - b) := div_nonneg hb.le (by linarith)
    linarith
  have G0 : 0 < Gamma (2 - b) := Gamma_pos_of_pos (by linarith)
  have glob : ∀ x, sl b (dens φ) x < c := by
    intro x
    by_contra hcon
    push Not at hcon
    have wc : Continuous (sl b (dens φ)) := continuous_iff_continuousAt.2 fun y =>
      (PQ_deriv hb hab hs p y).2.2.continuousAt
    obtain ⟨x0, x0x, sm⟩ := s07_wsmall hb hab hs p c0 x
    obtain ⟨τ, hτ, wτ, below⟩ := ps_first wc x0x (sm x0 le_rfl).le hcon
    have past : ∀ y ≤ τ, sl b (dens φ) y ≤ c := by
      intro y hy
      rcases le_total y x0 with c1 | c1
      · exact (sm y c1).le
      · exact below y ⟨c1, hy⟩
    have q := s07_past hb hab hs p τ cb past
    rw [wτ, ← hk] at q
    have Pτ := Pk τ
    have P0 := (adm hb hab hs p τ).P0
    have q2 : Pp a b (dens φ) τ * k < s07_M a b * (1.29 * Gamma (2 - b)) :=
      mul_lt_mul'' Pτ kG P0.le k0.le
    have e : Gamma (2 - b) * c = s07_M a b * (1.29 * Gamma (2 - b)) := by rw [hc]; ring
    linarith
  have q := s07_past hb hab hs p t cb (fun y _ => (glob y).le)
  rw [← hk] at q
  have P0 := (adm hb hab hs p t).P0
  have q2 := mul_le_mul_of_nonneg_left kG.le P0.le
  have q3 : Gamma (2 - b) * sl b (dens φ) t ≤ Gamma (2 - b) * (1.29 * Pp a b (dens φ) t) := by linarith
  exact le_of_mul_le_mul_left q3 G0
/-- `exp x` from below, `|x| <= 1` -/
lemma s07_exp_ge {x : ℝ} (h : |x| ≤ 1) : 1 + x + x ^ 2 / 2 + x ^ 3 / 6 - |x| ^ 4 * (5 / 96) ≤ exp x := by
  have := (abs_le.1 (exp_bound (x := x) h (n := 4) (by norm_num))).1
  norm_num [Finset.sum_range_succ, Nat.factorial] at this
  linarith

/-- `P^{n/m} >= P0^{7/93} >= A` for the rows `P >= P0` -/
lemma s07_Pr {P P0 r A l : ℝ} (P00 : 0 < P0) (h : P0 ≤ P) (P1 : P ≤ 1) (r0 : 0 ≤ r) (r1 : r ≤ 7 / 93)
    (lP : l ≤ log P0) (A0 : A ≤ exp (l * (7 / 93))) (l0 : l ≤ 0) : A ≤ P ^ r := by
  have P0' : 0 < P := P00.trans_le h
  have lp : log P0 ≤ log P := log_le_log P00 h
  have l1 : log P ≤ 0 := log_nonpos P0'.le P1
  refine A0.trans ?_
  rw [rpow_def_of_pos P0']
  refine exp_le_exp.2 ?_
  have := mul_le_mul_of_nonneg_left r1 (show 0 ≤ -log P by linarith)
  have := mul_nonneg (show 0 ≤ r by linarith) (show 0 ≤ log P - l by linarith)
  have := mul_nonneg (show 0 ≤ 7 / 93 - r by linarith) (show 0 ≤ -l by linarith)
  nlinarith only [this, mul_le_mul_of_nonneg_left (lP.trans lp) (show (0:ℝ) ≤ 7 / 93 by norm_num),
    mul_nonneg (show 0 ≤ 7 / 93 - r by linarith) (show 0 ≤ -log P by linarith)]

/-- the first row: `p^{n/m} > .805` at `p = n/1.23` -/
lemma s07_pr1 {n b P : ℝ} (n0 : 0.06 ≤ n) (n1 : n ≤ 0.07) (b0 : 0 < b) (bn : b < n) (h : n / 1.23 ≤ P) (P1 : P ≤ 1) :
    0.805 ≤ P ^ (n / (1 - b)) := by
  have m : 0 < 1 - b := by linarith
  have n' : 0 < n := by linarith
  have p0 : 0 < n / 1.23 := div_pos n' (by norm_num)
  have P0 : 0 < P := p0.trans_le h
  have L := s07_logs
  have l123 : log 1.23 ≤ 0.20702 := by
    have := (s07_log (x := -0.23) (by norm_num [abs_of_nonpos]) 9).2
    norm_num [Finset.sum_range_succ, abs_of_nonpos] at this ⊢; linarith
  have l123' : 0.2070 ≤ log 1.23 := by
    have := (s07_log (x := -0.23) (by norm_num [abs_of_nonpos]) 7).1
    norm_num [Finset.sum_range_succ, abs_of_nonpos] at this ⊢; linarith
  -- `n (log 1.23 - log n)` increases
  have key : n * (log 1.23 - log n) ≤ 0.07 * (log 1.23 - log 0.07) := by
    have t := s07_tan (x := n) (c := 0.07) n' (by norm_num)
    have := mul_nonneg (show 0 ≤ 0.07 - n by linarith) (show 0 ≤ log 1.23 - log 0.07 - 1 by linarith [L.2.1])
    linarith
  have key2 : n * (log 1.23 - log n) ≤ 0.07 * (0.20702 + 2.65927) := by
    refine key.trans (mul_le_mul_of_nonneg_left (by linarith [L.1]) (by norm_num))
  have lp : log (n / 1.23) = log n - log 1.23 := log_div n'.ne' (by norm_num)
  have lP : log (n / 1.23) ≤ log P := log_le_log p0 h
  have l1 : log P ≤ 0 := log_nonpos P0.le P1
  have rr : n / (1 - b) * -log P ≤ 0.2159 := by
    have a : -log P ≤ log 1.23 - log n := by linarith
    have r1 : n / (1 - b) ≤ n / 0.93 := div_le_div_of_nonneg_left n'.le (by norm_num) (by linarith)
    have := mul_le_mul r1 a (by linarith) (div_nonneg n'.le (by norm_num))
    refine this.trans ?_
    rw [div_mul_eq_mul_div, div_le_iff₀ (by norm_num)]
    linarith
  have e : exp (-(0.2159:ℝ)) ≤ P ^ (n / (1 - b)) := by
    rw [rpow_def_of_pos P0]; exact exp_le_exp.2 (by linarith)
  refine le_trans ?_ e
  refine le_trans ?_ (s07_exp_ge (x := -(0.2159:ℝ)) (by norm_num [abs_of_nonpos]))
  norm_num [abs_of_nonpos]

/-- `M_b <= 1 + k b` from `(1+4^b P)/(1-q) <= B <= e^l` -/
lemma s07_Mbk {a b B l k : ℝ} {φ : ℝ → ℝ} (hb : 0 < b) (hab : b < a) (hs : a + b < 1) (p : Pr a b φ) (t : ℝ)
    (b7 : b ≤ 0.07) (q1 : Qp a b (dens φ) t < 1)
    (hB : (1 + 4 ^ b * Pp a b (dens φ) t) / (1 - Qp a b (dens φ) t) ≤ B) (B0 : 0 < B)
    (l0 : 0 ≤ l) (l1 : l ≤ 1) (hl : log B ≤ l) (k0 : l + 0.07 * l ^ 2 ≤ k) : Mt (dens φ) b t ≤ 1 + k * b := by
  have A := adm hb hab hs p t
  have P0 := A.P0
  have h := ps_Mb_bd hb hab hs p t q1
  have base : 0 ≤ (1 + 4 ^ b * Pp a b (dens φ) t) / (1 - Qp a b (dens φ) t) :=
    div_nonneg (by have := rpow_pos_of_pos (show (0:ℝ) < 4 by norm_num) b; positivity) (by linarith)
  refine h.trans ((rpow_le_rpow base hB hb.le).trans ?_)
  rw [rpow_def_of_pos B0]
  have x1 : exp (log B * b) ≤ exp (l * b) := exp_le_exp.2 (mul_le_mul_of_nonneg_right hl hb.le)
  refine x1.trans ?_
  have lb : |l * b| ≤ 1 := by
    rw [abs_of_nonneg (mul_nonneg l0 hb.le)]
    have := mul_le_mul l1 b7 hb.le zero_le_one
    linarith
  have h2 := (abs_le.1 (abs_exp_sub_one_sub_id_le lb)).2
  have h3 : (l * b) ^ 2 ≤ 0.07 * l ^ 2 * b := by
    have := mul_le_mul_of_nonneg_left b7 (mul_nonneg (sq_nonneg l) hb.le)
    linarith
  have := mul_le_mul_of_nonneg_right k0 hb.le
  linarith

lemma s07_4b {b : ℝ} (b0 : 0 ≤ b) (b7 : b ≤ 0.07) : (4:ℝ) ^ b ≤ 1 + 1.3863 * b + 1.9219 * b ^ 2 ∧ (4:ℝ) ^ b ≤ 1.103 := by
  have l4 : log 4 = 2 * log 2 := by
    rw [show (4:ℝ) = 2 ^ 2 by norm_num, log_pow]; push_cast; ring
  have l2 := log_two_lt_d9
  have l2' := log_two_gt_d9
  have e : (4:ℝ) ^ b = exp (log 4 * b) := rpow_def_of_pos (by norm_num) b
  have x0 : 0 ≤ log 4 * b := mul_nonneg (by linarith) b0
  have xu : log 4 * b ≤ 1.3863 * b := mul_le_mul_of_nonneg_right (by linarith) b0
  have x1 : |log 4 * b| ≤ 1 := by rw [abs_of_nonneg x0]; linarith
  have h := (abs_le.1 (abs_exp_sub_one_sub_id_le x1)).2
  have sq : (log 4 * b) ^ 2 ≤ (1.3863 * b) ^ 2 := pow_le_pow_left₀ x0 xu 2
  have first : (4:ℝ) ^ b ≤ 1 + 1.3863 * b + 1.9219 * b ^ 2 := by
    rw [e]; have := sq_nonneg b; linarith
  refine ⟨first, ?_⟩
  have u : log 4 * b ≤ 0.09705 := xu.trans (by linarith)
  rw [e]
  refine (exp_le_exp.2 u).trans ?_
  have := exp_bound' (x := 0.09705) (by norm_num) (by norm_num) (n := 3) (by norm_num)
  norm_num [Finset.sum_range_succ, Nat.factorial] at this ⊢; linarith

/-- the table of UPPER-EDGE-93-ENTRY §1 -/
lemma s07_rows {a b : ℝ} {φ : ℝ → ℝ} (hb : 0 < b) (hab : b < a) (hs : a + b < 1) (h : 0.93 ≤ a) (h' : a ≤ 0.94)
    (p : Pr a b φ) (t : ℝ) (hP : (1 - a) / 1.23 ≤ Pp a b (dens φ) t)
    (hF : Qp a b (dens φ) t * (1 - sl b (dens φ) t) < b / 1.46) :
    let P := Pp a b (dens φ) t; let q := Qp a b (dens φ) t
    let y := (1 - sl a (dens φ) t) / (1 - sl b (dens φ) t) / q; let m := Mt (dens φ) b t
    (P ≤ 0.14 → q < 0.059 ∧ y ≤ 1.36 ∧ m ≤ 1 + 0.21 * b ∧ q ≤ b / (1.46 * 0.8194)) ∧
    (0.14 ≤ P → P ≤ 0.30 → q < 0.079 ∧ y ≤ 1.28 ∧ m ≤ 1 + 0.38 * b) ∧
    (0.30 ≤ P → P ≤ 0.40 → q < 0.100 ∧ y ≤ 1.23 ∧ m ≤ 1 + 0.49 * b) ∧
    (0.40 ≤ P → q < 0.130 ∧ y ≤ 1.25 ∧ m ≤ 1 + 0.61 * b) := by
  intro P q y m
  have n0 : 0.06 ≤ 1 - a := by linarith
  have n1 : 1 - a ≤ 0.07 := by linarith
  have bn : b < 1 - a := by linarith
  have b7 : b < 0.07 := by linarith
  have mb : 0 < 1 - b := by linarith
  have A := adm hb hab hs p t
  have P0 : 0 < P := A.P0
  have q0 : 0 < q := A.Q0
  have W := s07_w129 hb hab hs h h' p t
  have Pk := s07_peak hb hab hs h h' p t
  have M1 : s07_M a b ≤ 0.6242 - 1.96 * b := by rw [s07_M]; linarith
  have PM : P ≤ 0.6242 - 1.96 * b := (le_of_lt Pk).trans M1
  have P1 : P ≤ 1 := by linarith
  have r0 : 0 ≤ (1 - a) / (1 - b) := div_nonneg (by linarith) mb.le
  have r1 : (1 - a) / (1 - b) ≤ 7 / 93 := by rw [div_le_iff₀ mb]; linarith
  -- `q` from the height
  have qw : ∀ d : ℝ, 0 < d → d ≤ 1 - 1.29 * P → q < b / (1.46 * d) := by
    intro d d0 hd
    have h1 : q * d ≤ q * (1 - sl b (dens φ) t) := mul_le_mul_of_nonneg_left (by linarith) q0.le
    have h2 := lt_of_le_of_lt h1 hF
    rw [lt_div_iff₀ (mul_pos (by norm_num) d0)]
    rw [lt_div_iff₀ (by norm_num)] at h2
    linarith
  have qb : ∀ d qm : ℝ, 0 < d → d ≤ 1 - 1.29 * P → 0.07 ≤ qm * (1.46 * d) → q < qm := by
    intro d qm d0 hd hq
    refine (qw d d0 hd).trans_le ?_
    rw [div_le_iff₀ (mul_pos (by norm_num) d0)]; linarith
  have ysm : ∀ A0 qm Y : ℝ, A0 ≤ P ^ ((1 - a) / (1 - b)) → q ≤ qm → 0 < Y → 1 ≤ Y * (A0 - qm) → y ≤ Y := by
    intro A0 qm Y hA hq Y0 hY
    have d : A0 - qm ≤ P ^ ((1 - a) / (1 - b)) - (1 - (1 - a) / (1 - b)) * q := by
      have := mul_nonneg r0 q0.le
      linarith
    have d0 : 0 < A0 - qm := by
      by_contra c
      have := mul_nonpos_of_nonneg_of_nonpos Y0.le (not_lt.1 c)
      linarith
    have g := ps_gF hb hab hs p t
    simp only at g
    refine (g (lt_of_lt_of_le d0 d)).trans ?_
    rw [div_le_iff₀ (lt_of_lt_of_le d0 d)]
    exact hY.trans (mul_le_mul_of_nonneg_left d Y0.le)
  have b4 := (s07_4b hb.le b7.le).2
  have Mk : ∀ P2 qm B l k : ℝ, P ≤ P2 → q < qm → qm < 1 → 1 + 1.103 * P2 ≤ B * (1 - qm) → 0 < B → 0 ≤ l → l ≤ 1 →
      log B ≤ l → l + 0.07 * l ^ 2 ≤ k → m ≤ 1 + k * b := by
    intro P2 qm B l k hP2 hq hqm hB B0 l0 l1 hl k0
    have q1 : q < 1 := hq.trans hqm
    refine s07_Mbk hb hab hs p t b7.le q1 ?_ B0 l0 l1 hl k0
    rw [div_le_iff₀ (show 0 < 1 - q by linarith)]
    have a1 : (4:ℝ) ^ b * P ≤ 1.103 * P2 := mul_le_mul b4 hP2 P0.le (by norm_num)
    have a2 : B * (1 - qm) ≤ B * (1 - q) := mul_le_mul_of_nonneg_left (by linarith) B0.le
    show 1 + 4 ^ b * P ≤ B * (1 - q)
    linarith
  have lg : ∀ B l : ℝ, ∀ x : ℝ, ∀ k : ℕ, |x| < 1 → B = (1 - x) * 2 ^ k → ∀ N : ℕ,
      -(∑ i ∈ Finset.range N, x ^ (i + 1) / (i + 1)) + |x| ^ (N + 1) / (1 - |x|) + k * 0.6931471808 ≤ l → log B ≤ l := by
    intro B l x k hx e N hN
    have x1 : 0 < 1 - x := by linarith [(abs_lt.1 hx).2]
    rw [e, log_mul x1.ne' (by positivity), log_pow]
    have := (s07_log hx N).2
    have := mul_le_mul_of_nonneg_left log_two_lt_d9.le (Nat.cast_nonneg (α := ℝ) k)
    linarith
  have L := s07_logs
  refine ⟨fun c => ?_, fun c1 c2 => ?_, fun c1 c2 => ?_, fun c => ?_⟩
  · have hq : q < 0.059 := qb 0.8194 0.059 (by norm_num) (by linarith) (by norm_num)
    have hq' : q ≤ b / (1.46 * 0.8194) := (qw 0.8194 (by norm_num) (by linarith)).le
    refine ⟨hq, ysm 0.805 0.059 1.36 (s07_pr1 n0 n1 hb bn hP P1) hq.le (by norm_num) (by norm_num), ?_, hq'⟩
    refine Mk 0.14 0.059 1.2269 0.2046 0.21 c hq (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) ?_ (by norm_num)
    refine lg 1.2269 0.2046 (-0.2269) 0 (by norm_num [abs_of_nonpos]) (by norm_num) 8 ?_
    norm_num [Finset.sum_range_succ, abs_of_nonpos]
  · have hq : q < 0.079 := qb 0.613 0.079 (by norm_num) (by linarith) (by norm_num)
    have Pr : 0.862 ≤ P ^ ((1 - a) / (1 - b)) := by
      refine s07_Pr (P0 := 0.14) (l := -1.96612) (by norm_num) c1 P1 r0 r1 L.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 ?_ (by norm_num)
      refine le_trans ?_ (s07_exp_ge (x := -1.96612 * (7 / 93)) (by norm_num [abs_of_nonpos]))
      norm_num [abs_of_nonpos]
    refine ⟨hq, ysm 0.862 0.079 1.28 Pr hq.le (by norm_num) (by norm_num), ?_⟩
    refine Mk 0.30 0.079 1.4451 0.3683 0.38 c2 hq (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) ?_ (by norm_num)
    refine lg 1.4451 0.3683 0.27745 1 (by norm_num [abs_of_nonneg]) (by norm_num) 10 ?_
    norm_num [Finset.sum_range_succ, abs_of_nonneg]
  · have hq : q < 0.100 := qb 0.484 0.100 (by norm_num) (by linarith) (by norm_num)
    have l3 : -(1.20398:ℝ) ≤ log 0.30 := by
      have e : log 0.30 = log (1 - (-0.2)) - 2 * log 2 := by
        have : (1:ℝ) - (-0.2) = 0.30 * 2 ^ 2 := by norm_num
        rw [this, log_mul (by norm_num) (by norm_num), log_pow]; push_cast; ring
      have := (s07_log (x := -0.2) (by norm_num [abs_of_nonpos]) 9).1
      have := log_two_lt_d9
      norm_num [Finset.sum_range_succ, abs_of_nonpos] at this e ⊢; linarith
    have Pr : 0.91334 ≤ P ^ ((1 - a) / (1 - b)) := by
      refine s07_Pr (P0 := 0.30) (l := -1.20398) (by norm_num) c1 P1 r0 r1 l3 ?_ (by norm_num)
      refine le_trans ?_ (s07_exp_ge (x := -1.20398 * (7 / 93)) (by norm_num [abs_of_nonpos]))
      norm_num [abs_of_nonpos]
    refine ⟨hq, ysm 0.91334 0.100 1.23 Pr hq.le (by norm_num) (by norm_num), ?_⟩
    refine Mk 0.40 0.100 1.602 0.4714 0.49 c2 hq (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) ?_ (by norm_num)
    refine lg 1.602 0.4714 0.199 1 (by norm_num [abs_of_nonneg]) (by norm_num) 9 ?_
    norm_num [Finset.sum_range_succ, abs_of_nonneg]
  · -- the last row
    have d : 0.194782 + 2.5284 * b ≤ 1 - 1.29 * P := by linarith
    have d0 : (0:ℝ) < 0.194782 + 2.5284 * b := by linarith
    have hqb := qw _ d0 d
    have hq : q < 0.130 := by
      refine hqb.trans_le ?_
      rw [div_le_iff₀ (mul_pos (by norm_num) d0)]; linarith
    have Pr : 0.9333 ≤ P ^ ((1 - a) / (1 - b)) := by
      refine s07_Pr (P0 := 0.40) (l := -0.91630) (by norm_num) c P1 r0 r1 (by
        have := L.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
        norm_num at this ⊢; linarith) ?_ (by norm_num)
      refine le_trans ?_ (s07_exp_ge (x := -0.91630 * (7 / 93)) (by norm_num [abs_of_nonpos]))
      norm_num [abs_of_nonpos]
    refine ⟨hq, ysm 0.9333 0.130 1.25 Pr hq.le (by norm_num) (by norm_num), ?_⟩
    have q1 : q < 1 := by linarith
    have key : (1 + 4 ^ b * P) / (1 - q) ≤ 1.78 := by
      rw [div_le_iff₀ (show 0 < 1 - q by linarith)]
      have b4' := (s07_4b hb.le b7.le).1
      have a1 : (4:ℝ) ^ b * P ≤ (1 + 1.3863 * b + 1.9219 * b ^ 2) * (0.6242 - 1.96 * b) :=
        mul_le_mul b4' PM P0.le (by positivity)
      have a2 : (1 + 1.3863 * b + 1.9219 * b ^ 2) * (0.6242 - 1.96 * b) ≤ 0.6242 - 1.09 * b := by
        have c3 : 0 ≤ b ^ 3 := pow_nonneg hb.le 3
        have c2 : 0 ≤ b ^ 2 := sq_nonneg b
        nlinarith only [hb, c2, c3]
      have a3 : q * (1.46 * (0.194782 + 2.5284 * b)) < b := (lt_div_iff₀ (mul_pos (by norm_num) d0)).1 hqb
      have a4 : (1.6242 - 1.09 * b) * (1.46 * (0.194782 + 2.5284 * b))
          ≤ 1.78 * (1.46 * (0.194782 + 2.5284 * b) - b) := by
        nlinarith only [hb, b7, mul_nonneg hb.le (sub_nonneg.2 b7.le)]
      have a5 : 1.6242 - 1.09 * b ≤ 1.78 * (1 - q) := by
        refine le_of_mul_le_mul_right ?_ (mul_pos (show (0:ℝ) < 1.46 by norm_num) d0)
        refine a4.trans ?_
        linarith
      linarith
    refine s07_Mbk hb hab hs p t b7.le q1 key (by norm_num) (l := 0.5767) (by norm_num) (by norm_num) ?_ (by norm_num)
    refine lg 1.78 0.5767 0.11 1 (by norm_num [abs_of_nonneg]) (by norm_num) 7 ?_
    norm_num [Finset.sum_range_succ, abs_of_nonneg]

/-- the potential `S` of the upper comparison and FE (4) at a downward arrival -/
def s07_Zp (n b x : ℝ) : ℝ :=
  if x ≤ 0.14 then max n ((1 + 1.43 * b) * x) else if x ≤ 0.30 then (1 + 0.55 * b) * x else (1 + 0.72 * b) * x

def s07_Y (a b : ℝ) : ℝ := (1 + 1.43 * b) * s07_M a b
def s07_X (a b : ℝ) : ℝ := (1 + 0.72 * b) * s07_M a b + 0.0722 * b
def s07_Hn (a b : ℝ) : ℝ := s07_X a b - (1 - a) - (1 - a) * log (s07_Y a b / (1 - a))

lemma s07_amgm {b L F s2 e σ lam : ℝ} (b0 : 0 ≤ b) (L0 : 0 ≤ L) (e0 : 0 ≤ e) (F0 : 0 < F) (hs : s2 = σ ^ 2)
    (hl : L * e = lam ^ 2) (σ0 : 0 ≤ σ) (l0 : 0 ≤ lam) : (b - L * F) * (s2 * F - e * b) ≤ F * (b * (σ - lam) ^ 2) := by
  have rL := sq_sqrt L0
  have re := sq_sqrt e0
  have el : lam = √L * √e := by
    have : √(lam ^ 2) = √L * √e := by rw [← hl, sqrt_mul L0]
    rwa [sqrt_sq l0] at this
  have key : F * (b * (σ - lam) ^ 2) - (b - L * F) * (s2 * F - e * b) = (√L * σ * F - √e * b) ^ 2 := by
    rw [hs]
    have e1 : lam ^ 2 = L * e := hl.symm
    linear_combination (F * b) * e1 - (σ ^ 2 * F ^ 2) * rL - b ^ 2 * re + (2 * σ * F * b) * el.symm.le.antisymm el.le
  linarith [sq_nonneg (√L * σ * F - √e * b)]

end
end Smol1
