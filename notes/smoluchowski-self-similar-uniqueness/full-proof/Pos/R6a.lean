import Pos.R9c
/-! R6 §3: the two losses (paper's fractions), checked at points and interpolated. -/
open MeasureTheory Set Filter Topology Real Bio.smoluchowski_self_similar_uniqueness
namespace Smol1
noncomputable section

/-! ## the quadratic form -/
def r6Q (N : ℕ) (f θ : ℕ → ℝ) (v t γ D κ : ℝ) : Prop := ∀ (a y : ℝ) (b : ℕ → ℝ),
  0 ≤ v * (1 - γ) * a ^ 2
    + ∑ i ∈ Finset.range N, (((f i * (i + 1 + t) - θ i) * (i + 1 + γ) - κ * f i) * b i ^ 2
        + 2 * (θ i * (i / 2 + γ)) * a * b i + y * b i * (-2 * (f i * (i + 1 + t)) + 2 * θ i))
    + y * a * (1 - t - v - ∑ i ∈ Finset.range N, θ i) + ((∑ i ∈ Finset.range N, f i) + D - 1) * y ^ 2

lemma r6_sos {N : ℕ} {r u c : ℕ → ℝ} {A B C : ℝ} (r0 : ∀ i ∈ Finset.range N, 0 < r i)
    (E0 : 0 < A - ∑ i ∈ Finset.range N, u i ^ 2 / r i)
    (det : (B / 2 - ∑ i ∈ Finset.range N, u i * c i / (2 * r i)) ^ 2
      ≤ (A - ∑ i ∈ Finset.range N, u i ^ 2 / r i) * (C - ∑ i ∈ Finset.range N, c i ^ 2 / (4 * r i)))
    (a y : ℝ) (b : ℕ → ℝ) :
    0 ≤ A * a ^ 2 + ∑ i ∈ Finset.range N, (r i * b i ^ 2 + 2 * u i * a * b i + y * b i * c i) + y * a * B + C * y ^ 2 := by
  have key : ∑ i ∈ Finset.range N, (r i * b i ^ 2 + 2 * u i * a * b i + y * b i * c i)
      = ∑ i ∈ Finset.range N, r i * (b i + (u i * a + c i * y / 2) / r i) ^ 2
        - (∑ i ∈ Finset.range N, u i ^ 2 / r i) * a ^ 2 - 2 * (∑ i ∈ Finset.range N, u i * c i / (2 * r i)) * a * y
        - (∑ i ∈ Finset.range N, c i ^ 2 / (4 * r i)) * y ^ 2 := by
    simp only [Finset.mul_sum, Finset.sum_mul]
    rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i hi => ?_
    have := (r0 i hi).ne'
    field_simp
    ring
  have h1 : 0 ≤ ∑ i ∈ Finset.range N, r i * (b i + (u i * a + c i * y / 2) / r i) ^ 2 :=
    Finset.sum_nonneg fun i hi => mul_nonneg (r0 i hi).le (sq_nonneg _)
  rw [key]
  generalize (∑ i ∈ Finset.range N, u i ^ 2 / r i) = S1 at E0 det ⊢
  generalize (∑ i ∈ Finset.range N, u i * c i / (2 * r i)) = S2' at det ⊢
  generalize (∑ i ∈ Finset.range N, c i ^ 2 / (4 * r i)) = S3 at det ⊢
  have h2 : 0 ≤ (A - S1) * a ^ 2 + 2 * (B / 2 - S2') * a * y + (C - S3) * y ^ 2 := by
    refine nonneg_of_mul_nonneg_right ?_ E0
    have e : (A - S1) * ((A - S1) * a ^ 2 + 2 * (B / 2 - S2') * a * y + (C - S3) * y ^ 2)
        = ((A - S1) * a + (B / 2 - S2') * y) ^ 2 + ((A - S1) * (C - S3) - (B / 2 - S2') ^ 2) * y ^ 2 := by ring
    rw [e]
    exact add_nonneg (sq_nonneg _) (mul_nonneg (by linarith) (sq_nonneg _))
  nlinarith only [h1, h2]

lemma r6Q_of {N : ℕ} {f θ : ℕ → ℝ} {v t γ D κ : ℝ}
    (r0 : ∀ i ∈ Finset.range N, 0 < (f i * (i + 1 + t) - θ i) * (i + 1 + γ) - κ * f i)
    (E0 : 0 < v * (1 - γ) - ∑ i ∈ Finset.range N, (θ i * (i / 2 + γ)) ^ 2 / ((f i * (i + 1 + t) - θ i) * (i + 1 + γ) - κ * f i))
    (det : ((1 - t - v - ∑ i ∈ Finset.range N, θ i) / 2 - ∑ i ∈ Finset.range N, (θ i * (i / 2 + γ))
          * (-2 * (f i * (i + 1 + t)) + 2 * θ i) / (2 * ((f i * (i + 1 + t) - θ i) * (i + 1 + γ) - κ * f i))) ^ 2
      ≤ (v * (1 - γ) - ∑ i ∈ Finset.range N, (θ i * (i / 2 + γ)) ^ 2 / ((f i * (i + 1 + t) - θ i) * (i + 1 + γ) - κ * f i))
        * (((∑ i ∈ Finset.range N, f i) + D - 1) - ∑ i ∈ Finset.range N, (-2 * (f i * (i + 1 + t)) + 2 * θ i) ^ 2
          / (4 * ((f i * (i + 1 + t) - θ i) * (i + 1 + γ) - κ * f i)))) :
    r6Q N f θ v t γ D κ := fun a y b => r6_sos r0 E0 det a y b

lemma r6Q_mono {N : ℕ} {f θ : ℕ → ℝ} {v t γ D D' κ : ℝ} (h : r6Q N f θ v t γ D κ) (hD : D ≤ D') :
    r6Q N f θ v t γ D' κ := fun a y b => by
  refine (h a y b).trans ?_
  have := mul_le_mul_of_nonneg_right hD (sq_nonneg y)
  linarith only [this]

def r6fa : ℕ → ℝ := fun i => match i with | 0 => 0.444 | 1 => 0.339 | 2 => 0.287 | 3 => 0.256 | _ => 0.231
def r6ta : ℕ → ℝ := fun i => match i with | 0 => 0.36 | 1 => 0.27 | 2 => 0.21 | 3 => 0.16 | _ => 0.13
def r6fb : ℕ → ℝ := fun i => match i with | 0 => 0.72 | 1 => 0.476 | _ => 0.369
def r6tb : ℕ → ℝ := fun i => match i with | 0 => 0.33 | 1 => 0.42 | _ => 0.28

/-- interpolation in `γ` at fixed `t` -/
lemma r6_gam5 {t g0 g1 g D0 D1 D : ℝ} (h0 : r6Q 5 r6fa r6ta 0.38 t g0 D0 0) (h1 : r6Q 5 r6fa r6ta 0.38 t g1 D1 0)
    {s : ℝ} (s0 : 0 ≤ s) (s1 : s ≤ 1) (eg : g = (1 - s) * g0 + s * g1) (eD : D = (1 - s) * D0 + s * D1) :
    r6Q 5 r6fa r6ta 0.38 t g D 0 := fun a y b => by
  have A := mul_nonneg (sub_nonneg.2 s1) (h0 a y b)
  have B := mul_nonneg s0 (h1 a y b)
  refine (add_nonneg A B).trans (le_of_eq ?_)
  simp only [Finset.sum_range_succ, Finset.sum_range_zero]
  subst eg eD
  ring
lemma r6_gam3 {t g0 g1 g D0 D1 D : ℝ} (h0 : r6Q 3 r6fb r6tb 0.36 t g0 D0 0) (h1 : r6Q 3 r6fb r6tb 0.36 t g1 D1 0)
    {s : ℝ} (s0 : 0 ≤ s) (s1 : s ≤ 1) (eg : g = (1 - s) * g0 + s * g1) (eD : D = (1 - s) * D0 + s * D1) :
    r6Q 3 r6fb r6tb 0.36 t g D 0 := fun a y b => by
  have A := mul_nonneg (sub_nonneg.2 s1) (h0 a y b)
  have B := mul_nonneg s0 (h1 a y b)
  refine (add_nonneg A B).trans (le_of_eq ?_)
  simp only [Finset.sum_range_succ, Finset.sum_range_zero]
  subst eg eD
  ring

/-- interpolation along a line `γ = α t + β`; the form is convex in `t`, paid for by `κ` -/
lemma r6_line {α β t0 t1 t D0 D1 D κ s : ℝ} (s0 : 0 ≤ s) (s1 : s ≤ 1) (α0 : 0 ≤ α) (hk : α * (t1 - t0) ^ 2 / 4 ≤ κ)
    (h0 : r6Q 5 r6fa r6ta 0.38 t0 (α * t0 + β) D0 κ) (h1 : r6Q 5 r6fa r6ta 0.38 t1 (α * t1 + β) D1 κ)
    (et : t = (1 - s) * t0 + s * t1) (eD : D = (1 - s) * D0 + s * D1) :
    r6Q 5 r6fa r6ta 0.38 t (α * t + β) D 0 := fun a y b => by
  have A := mul_nonneg (sub_nonneg.2 s1) (h0 a y b)
  have B := mul_nonneg s0 (h1 a y b)
  have hs : s * (1 - s) ≤ 1 / 4 := by nlinarith only [sq_nonneg (s - 1 / 2)]
  have hc : 0 ≤ κ - α * (t1 - t0) ^ 2 * (s * (1 - s)) := by
    have h2 := mul_le_mul_of_nonneg_left hs (mul_nonneg α0 (sq_nonneg (t1 - t0)))
    linarith only [h2, hk]
  have hf : ∀ i, 0 ≤ r6fa i := fun i => by unfold r6fa; split <;> norm_num
  have C : 0 ≤ (κ - α * (t1 - t0) ^ 2 * (s * (1 - s))) * ∑ i ∈ Finset.range 5, r6fa i * b i ^ 2 :=
    mul_nonneg hc (Finset.sum_nonneg fun i _ => mul_nonneg (hf i) (sq_nonneg _))
  refine (add_nonneg (add_nonneg A B) C).trans (le_of_eq ?_)
  simp only [Finset.sum_range_succ, Finset.sum_range_zero]
  subst et eD
  ring

/-! ## the sum `H` and its unused tail -/
def r6H (j γ : ℝ) : ℝ := ∑' i : ℕ, hc j (i + 1) / j / (i + 1 + γ)
/-- coefficient of the unused fraction -/
def r6c (N : ℕ) (f : ℕ → ℝ) (j : ℝ) (i : ℕ) : ℝ := hc j (i + 1) / j - if i < N then f i else 0
def r6T (N : ℕ) (f : ℕ → ℝ) (j γ : ℝ) : ℝ := r6H j γ - ∑ i ∈ Finset.range N, f i / (i + 1 + γ)

lemma r6_Hs {j γ : ℝ} (j0 : 0 < j) (j1 : j < 1) (g : -(1/2) ≤ γ) :
    Summable fun i : ℕ => hc j (i + 1) / j / (i + 1 + γ) := by
  have h := ((summable_hc_div j0 j1).mul_left (2 / j))
  refine Summable.of_nonneg_of_le (fun i => ?_) (fun i => ?_) h
  · have := hc_nonneg j0 j1.le (i+1)
    have : (0:ℝ) < i + 1 + γ := by linarith [i.cast_nonneg (α := ℝ)]
    positivity
  have h0 := hc_nonneg j0 j1.le (i+1)
  have hp : (0:ℝ) < i + 1 + γ := by linarith [i.cast_nonneg (α := ℝ)]
  rw [show 2 / j * (hc j (i + 1) / ((i:ℝ) + 1)) = hc j (i + 1) / j * 2 / (i + 1) by ring,
    div_le_div_iff₀ hp (by positivity)]
  have : (i:ℝ) + 1 ≤ 2 * (i + 1 + γ) := by linarith [i.cast_nonneg (α := ℝ)]
  nlinarith only [mul_le_mul_of_nonneg_left this (div_nonneg h0 j0.le)]

lemma r6_Ts {N : ℕ} {f : ℕ → ℝ} {j γ : ℝ} (j0 : 0 < j) (j1 : j < 1) (g : -(1/2) ≤ γ) :
    HasSum (fun i : ℕ => r6c N f j i / (i + 1 + γ)) (r6T N f j γ) := by
  have h1 := (r6_Hs j0 j1 g).hasSum
  have h2 : HasSum (fun i : ℕ => if i < N then f i / (i + 1 + γ) else 0) (∑ i ∈ Finset.range N, f i / (i + 1 + γ)) := by
    have : ∑ i ∈ Finset.range N, f i / ((i:ℝ) + 1 + γ)
        = ∑ i ∈ Finset.range N, if i < N then f i / ((i:ℝ) + 1 + γ) else 0 :=
      Finset.sum_congr rfl fun i hi => by rw [if_pos (Finset.mem_range.1 hi)]
    rw [this]
    exact hasSum_sum_of_ne_finset_zero fun i hi => if_neg fun h => hi (Finset.mem_range.2 h)
  have e : (fun i : ℕ => r6c N f j i / (i + 1 + γ))
      = fun i : ℕ => hc j (i + 1) / j / (i + 1 + γ) - if i < N then f i / (i + 1 + γ) else 0 := by
    funext i; unfold r6c; split <;> ring
  rw [e]
  exact h1.sub h2

lemma r6_Tanti {N : ℕ} {f : ℕ → ℝ} {j γ γ' : ℝ} (j0 : 0 < j) (j1 : j < 1) (g : -(1/2) ≤ γ) (h : γ ≤ γ')
    (c0 : ∀ i, 0 ≤ r6c N f j i) : r6T N f j γ' ≤ r6T N f j γ := by
  refine hasSum_le (fun i => ?_) (r6_Ts j0 j1 (g.trans h)) (r6_Ts j0 j1 g)
  have hp : (0:ℝ) < i + 1 + γ := by linarith [i.cast_nonneg (α := ℝ)]
  exact div_le_div_of_nonneg_left (c0 i) hp (by linarith)

/-- `γ T(γ)` is concave -/
lemma r6_Tconc {N : ℕ} {f : ℕ → ℝ} {j g0 g1 γ s : ℝ} (j0 : 0 < j) (j1 : j < 1) (h0 : -(1/2) ≤ g0) (h1 : -(1/2) ≤ g1)
    (c0 : ∀ i, 0 ≤ r6c N f j i) (s0 : 0 ≤ s) (s1 : s ≤ 1) (e : γ = (1 - s) * g0 + s * g1) :
    (1 - s) * (g0 * r6T N f j g0) + s * (g1 * r6T N f j g1) ≤ γ * r6T N f j γ := by
  have g : -(1/2) ≤ γ := by
    rw [e]
    linarith only [mul_le_mul_of_nonneg_left h0 (sub_nonneg.2 s1), mul_le_mul_of_nonneg_left h1 s0]
  refine hasSum_le (fun i => ?_) ((((r6_Ts j0 j1 h0).mul_left g0).mul_left (1-s)).add
    (((r6_Ts j0 j1 h1).mul_left g1).mul_left s)) ((r6_Ts j0 j1 g).mul_left γ)
  have p0 : (0:ℝ) < i + 1 + g0 := by linarith [i.cast_nonneg (α := ℝ)]
  have p1 : (0:ℝ) < i + 1 + g1 := by linarith [i.cast_nonneg (α := ℝ)]
  have p : (0:ℝ) < i + 1 + γ := by linarith [i.cast_nonneg (α := ℝ)]
  have key : (1 - s) * (g0 / (i + 1 + g0)) + s * (g1 / (i + 1 + g1)) ≤ γ / (i + 1 + γ) := by
    have id : γ / (i + 1 + γ) - ((1 - s) * (g0 / (i + 1 + g0)) + s * (g1 / (i + 1 + g1)))
        = (i + 1) * (s * (1 - s) * (g1 - g0) ^ 2) / ((i + 1 + g0) * (i + 1 + g1) * (i + 1 + γ)) := by
      have p' : (0:ℝ) < i + 1 + ((1 - s) * g0 + s * g1) := e ▸ p
      rw [e]; field_simp; ring
    have : 0 ≤ (i + 1) * (s * (1 - s) * (g1 - g0) ^ 2) / ((i + 1 + g0) * (i + 1 + g1) * (i + 1 + γ) : ℝ) :=
      div_nonneg (mul_nonneg (by positivity) (mul_nonneg (mul_nonneg s0 (sub_nonneg.2 s1)) (sq_nonneg _))) (by positivity)
    linarith only [id, this]
  have := mul_le_mul_of_nonneg_left key (c0 i)
  calc _ = r6c N f j i * ((1 - s) * (g0 / (i + 1 + g0)) + s * (g1 / (i + 1 + g1))) := by ring
    _ ≤ r6c N f j i * (γ / (i + 1 + γ)) := this
    _ = _ := by ring

lemma r6_Hsplit {j γ : ℝ} (j0 : 0 < j) (j1 : j < 1) (g : -(1/2) ≤ γ) :
    r6H j γ = (1 - (j + j ^ 2) / 2) / (1 + γ) + (∑' i : ℕ, hc j (i + 2) * 1 / (i + 2 + γ)) / j := by
  rw [r6H, (r6_Hs j0 j1 g).tsum_eq_zero_add, ← tsum_div_const]
  congr 1
  · rw [hc_one j0.ne']; simp
  · refine tsum_congr fun i => ?_
    push_cast
    rw [mul_one, show (i:ℝ) + 1 + 1 + γ = i + 2 + γ by ring]
    ring

lemma r6_Hlo {j γ g L : ℝ} (j0 : 0 < j) (j1 : j < 1) (g0 : 0 ≤ g) (hg : γ ≤ g) (hl : -(1/2) ≤ γ)
    (h : L * j ≤ (1 - (j + j ^ 2) / 2) * j / (1 + g)
      + (1 + j - j ^ 2 - (1 + j) * (1 - j) ^ 2 / (1 - j / 2) - (1 - j) * (1 + j / 2) * j) / (1 + g / 2)) :
    L ≤ r6H j γ := by
  have J : 0 ≤ 1 - (j + j ^ 2) / 2 := by nlinarith only [j0, j1]
  rw [r6_Hsplit j0 j1 hl]
  have t := T2_pos (x := 1) (γ := γ) j0 j1 zero_le_one g0 hg (by linarith)
  rw [mul_one] at t
  have t' := (div_le_div_of_nonneg_right (S2_bounds j0 j1).1 (by linarith : (0:ℝ) ≤ 1 + g / 2)).trans t
  have h1 : (1 - (j + j ^ 2) / 2) / (1 + g) ≤ (1 - (j + j ^ 2) / 2) / (1 + γ) :=
    div_le_div_of_nonneg_left J (by linarith) (by linarith)
  have h2 := add_le_add h1 (div_le_div_of_nonneg_right t' j0.le)
  refine le_trans ?_ h2
  refine le_of_mul_le_mul_right (h.trans (le_of_eq ?_)) j0
  field_simp

lemma r6_Hhi {j γ g U : ℝ} (j0 : 0 < j) (j1 : j < 1) (g0 : 0 ≤ g) (g1 : g ≤ 1 / 2) (hg : -g = γ)
    (h : (1 - (j + j ^ 2) / 2) * j / (1 - g) + (hc j 2 / 2 / (1 - g / 2)
      + ((1 + j - j ^ 2 - (1 + j) * (1 - j) ^ 2 / (1 - j / 3) - (1 - j) * (1 + j / 2) * j) - hc j 2 / 2) / (1 - g / 3))
      ≤ U * j) : r6H j γ ≤ U := by
  rw [r6_Hsplit j0 j1 (by linarith)]
  have t := T2_neg (x := -1) (γ := γ) j0 j1 (by norm_num) g0 (by linarith) hg.le
  have e : ∑' i : ℕ, hc j (i + 2) * (-1) / (i + 2 + γ) = -∑' i : ℕ, hc j (i + 2) * 1 / (i + 2 + γ) := by
    rw [← tsum_neg]; exact tsum_congr fun i => by ring
  rw [e, mul_neg_one, neg_le_neg_iff] at t
  have S := (S2_bounds j0 j1).2
  have h3 : 0 ≤ 1 - g / 3 := by linarith
  have t' := t.trans (add_le_add le_rfl (div_le_div_of_nonneg_right (sub_le_sub_right S _) h3))
  have h2 := add_le_add (le_refl ((1 - (j + j ^ 2) / 2) / (1 + γ))) (div_le_div_of_nonneg_right t' j0.le)
  refine h2.trans ?_
  rw [← hg, show (1:ℝ) + -g = 1 - g by ring]
  refine le_of_mul_le_mul_right (le_trans (le_of_eq ?_) h) j0
  field_simp

/-! ## numeric `H` bounds -/
lemma r6_Ha_hi {a : ℝ} (h : 0.6 ≤ a) (h' : a ≤ 2 / 3) : r6H a (-0.25) ≤ 1.86 := by
  refine r6_Hhi (g := 0.25) (by linarith) (by linarith) (by norm_num) (by norm_num) (by norm_num) ?_
  have p : 0 < 1 - a / 3 := by linarith
  rw [hc_two]
  norm_num1
  have p : 0 < 1 - a/3 := by linarith
  generalize hy : (1 + a) * (1 - a) ^ 2 / (1 - a / 3) = y
  have hy' : y * (1 - a / 3) = (1 + a) * (1 - a) ^ 2 := by rw [← hy]; exact div_mul_cancel₀ _ p.ne'
  refine le_of_mul_le_mul_right ?_ p
  ring_nf
  ring_nf at hy'
  nlinarith only [hy', h, h', mul_nonneg (sub_nonneg.2 h) (sub_nonneg.2 h'), mul_nonneg (mul_nonneg (sub_nonneg.2 h) (sub_nonneg.2 h')) (show (0:ℝ) ≤ a by linarith)]
lemma r6_Ha_lo {a γ : ℝ} (h : 0.6 ≤ a) (h' : a ≤ 2 / 3) (g : γ ≤ 0.455) (g' : -(1/2) ≤ γ) : 1.05 ≤ r6H a γ := by
  refine r6_Hlo (g := 0.455) (by linarith) (by linarith) (by norm_num) g g' ?_
  norm_num1
  have p : 0 < 1 - a/2 := by linarith
  generalize hy : (1 + a) * (1 - a) ^ 2 / (1 - a / 2) = y
  have hy' : y * (1 - a / 2) = (1 + a) * (1 - a) ^ 2 := by rw [← hy]; exact div_mul_cancel₀ _ p.ne'
  refine le_of_mul_le_mul_right ?_ p
  ring_nf
  ring_nf at hy'
  nlinarith only [hy', h, h', mul_nonneg (sub_nonneg.2 h) (sub_nonneg.2 h'), mul_nonneg (mul_nonneg (sub_nonneg.2 h) (sub_nonneg.2 h')) (show (0:ℝ) ≤ a by linarith)]
lemma r6_Hb4 {b : ℝ} (h : 0.2 ≤ b) (h' : b ≤ 0.4) : r6H b (-0.4) ≤ 2.48 := by
  refine r6_Hhi (g := 0.4) (by linarith) (by linarith) (by norm_num) (by norm_num) (by norm_num) ?_
  rw [hc_two]
  norm_num1
  have p : 0 < 1 - b/3 := by linarith
  generalize hy : (1 + b) * (1 - b) ^ 2 / (1 - b / 3) = y
  have hy' : y * (1 - b / 3) = (1 + b) * (1 - b) ^ 2 := by rw [← hy]; exact div_mul_cancel₀ _ p.ne'
  refine le_of_mul_le_mul_right ?_ p
  ring_nf
  ring_nf at hy'
  nlinarith only [hy', h, h', mul_nonneg (sub_nonneg.2 h) (sub_nonneg.2 h'), mul_nonneg (mul_nonneg (sub_nonneg.2 h) (sub_nonneg.2 h')) (show (0:ℝ) ≤ b by linarith)]
lemma r6_Hb22 {b : ℝ} (h : 0.2 ≤ b) (h' : b ≤ 0.4) : r6H b (-0.22) ≤ 2.04 := by
  refine r6_Hhi (g := 0.22) (by linarith) (by linarith) (by norm_num) (by norm_num) (by norm_num) ?_
  rw [hc_two]
  norm_num1
  have p : 0 < 1 - b/3 := by linarith
  generalize hy : (1 + b) * (1 - b) ^ 2 / (1 - b / 3) = y
  have hy' : y * (1 - b / 3) = (1 + b) * (1 - b) ^ 2 := by rw [← hy]; exact div_mul_cancel₀ _ p.ne'
  refine le_of_mul_le_mul_right ?_ p
  ring_nf
  ring_nf at hy'
  nlinarith only [hy', h, h', mul_nonneg (sub_nonneg.2 h) (sub_nonneg.2 h'), mul_nonneg (mul_nonneg (sub_nonneg.2 h) (sub_nonneg.2 h')) (show (0:ℝ) ≤ b by linarith)]
lemma r6_Hb255 {b : ℝ} (h : 0.2 ≤ b) (h' : b ≤ 0.4) : 1.14 ≤ r6H b 0.255 := by
  refine r6_Hlo (g := 0.255) (by linarith) (by linarith) (by norm_num) le_rfl (by norm_num) ?_
  norm_num1
  have p : 0 < 1 - b/2 := by linarith
  generalize hy : (1 + b) * (1 - b) ^ 2 / (1 - b / 2) = y
  have hy' : y * (1 - b / 2) = (1 + b) * (1 - b) ^ 2 := by rw [← hy]; exact div_mul_cancel₀ _ p.ne'
  refine le_of_mul_le_mul_right ?_ p
  ring_nf
  ring_nf at hy'
  nlinarith only [hy', h, h', mul_nonneg (sub_nonneg.2 h) (sub_nonneg.2 h'), mul_nonneg (mul_nonneg (sub_nonneg.2 h) (sub_nonneg.2 h')) (show (0:ℝ) ≤ b by linarith)]

/-! ## unused fractions are nonnegative -/
lemma r6_ca {a : ℝ} (h : 0.6 ≤ a) (h' : a ≤ 2 / 3) : ∀ i ∈ Finset.range 5, r6fa i ≤ hc a (i + 1) / a := by
  have a0 : a ≠ 0 := by linarith
  intro i hi
  have : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 := by have := Finset.mem_range.1 hi; omega
  rw [le_div_iff₀ (by linarith : (0:ℝ) < a)]
  rcases this with rfl | rfl | rfl | rfl | rfl <;>
    (simp only [r6fa, hc_eq, pf_succ, pf_zero]; push_cast; ring_nf; nlinarith only [h, h', mul_nonneg (sub_nonneg.2 h) (sub_nonneg.2 h'), mul_nonneg (mul_nonneg (sub_nonneg.2 h) (sub_nonneg.2 h')) (show (0:ℝ) ≤ a by linarith), pow_le_pow_left₀ (by linarith : (0:ℝ) ≤ a) h' 2, pow_le_pow_left₀ (by linarith : (0:ℝ) ≤ a) h' 3, pow_le_pow_left₀ (by linarith : (0:ℝ) ≤ a) h' 4, pow_le_pow_left₀ (by linarith : (0:ℝ) ≤ a) h' 5, pow_le_pow_left₀ (by linarith : (0:ℝ) ≤ a) h' 6])
lemma r6_cb {b : ℝ} (h : 0.2 ≤ b) (h' : b ≤ 0.4) : ∀ i ∈ Finset.range 3, r6fb i ≤ hc b (i + 1) / b := by
  intro i hi
  have : i = 0 ∨ i = 1 ∨ i = 2 := by have := Finset.mem_range.1 hi; omega
  rw [le_div_iff₀ (by linarith : (0:ℝ) < b)]
  rcases this with rfl | rfl | rfl <;>
    (simp only [r6fb, hc_eq, pf_succ, pf_zero]; push_cast; ring_nf; nlinarith only [h, h', mul_nonneg (sub_nonneg.2 h) (sub_nonneg.2 h'), mul_nonneg (mul_nonneg (sub_nonneg.2 h) (sub_nonneg.2 h')) (show (0:ℝ) ≤ b by linarith), pow_le_pow_left₀ (by linarith : (0:ℝ) ≤ b) h' 2, pow_le_pow_left₀ (by linarith : (0:ℝ) ≤ b) h' 3, pow_le_pow_left₀ (by linarith : (0:ℝ) ≤ b) h' 4, pow_le_pow_left₀ (by linarith : (0:ℝ) ≤ b) h' 5, pow_le_pow_left₀ (by linarith : (0:ℝ) ≤ b) h' 6])
lemma r6_c0 {N : ℕ} {f : ℕ → ℝ} {j : ℝ} (j0 : 0 < j) (j1 : j < 1) (h : ∀ i ∈ Finset.range N, f i ≤ hc j (i + 1) / j) :
    ∀ i, 0 ≤ r6c N f j i := by
  intro i
  unfold r6c
  split
  · rename_i hi; exact sub_nonneg.2 (h i (Finset.mem_range.2 hi))
  · rw [sub_zero]; exact div_nonneg (hc_nonneg j0 j1.le _) j0.le

end
end Smol1
