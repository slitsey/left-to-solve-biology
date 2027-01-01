import Pos.LeftLimit
import Pos.Input
import Pos.EnvBound
import Pos.Second2
import Pos.Second4
import Pos.Contract
/-! The second-moment test (`second_moment` of the contract). -/
open MeasureTheory Set Filter Topology Real Bio.smoluchowski_self_similar_uniqueness
namespace Smol1
noncomputable section
open Sec

namespace Sec

lemma Rec_smul (j c : ℝ) (f : ℝ → ℝ) (t : ℝ) : Rec j (fun u => c * f u) t = c * Rec j f t := by
  have hL : Lf 1 (fun u => c * f u) t = c * Lf 1 f t := by
    unfold Lf; rw [← integral_const_mul]; exact integral_congr_ae (.of_forall fun y => by ring)
  have hR : ∀ i : ℝ, Rf i (fun u => c * f u) t = c * Rf i f t := fun i => by
    unfold Rf; rw [← integral_const_mul]; exact integral_congr_ae (.of_forall fun y => by ring)
  unfold Rec
  simp only [hR, hL]
  have e : (fun k : ℕ => hc j (k + 1) * (c * Rf (k + 1) f t)) = fun k : ℕ => c * (hc j (k + 1) * Rf (k + 1) f t) := by
    funext k; ring
  rw [e, tsum_mul_left]; ring

lemma Rec_shift (j d : ℝ) (f : ℝ → ℝ) (t : ℝ) : Rec j (fun u => exp (-(d * u)) * f u) t
    = exp (-(d * t)) * (j * Lf (1 - d) f t + (1 - j ^ 2) * Rf d f t + ∑' k : ℕ, hc j (k + 1) * Rf (k + 1 + d) f t) := by
  have hL : Lf 1 (fun u => exp (-(d * u)) * f u) t = exp (-(d * t)) * Lf (1 - d) f t := by
    unfold Lf; rw [← integral_const_mul]; refine integral_congr_ae (.of_forall fun y => ?_)
    show exp (-(1 * y)) * (exp (-(d * (t - y))) * f (t - y)) = exp (-(d * t)) * (exp (-((1 - d) * y)) * f (t - y))
    rw [← mul_assoc, ← mul_assoc, ← exp_add, ← exp_add]; ring_nf
  have hR : ∀ i : ℝ, Rf i (fun u => exp (-(d * u)) * f u) t = exp (-(d * t)) * Rf (i + d) f t := fun i => by
    unfold Rf; rw [← integral_const_mul]; refine integral_congr_ae (.of_forall fun y => ?_)
    show exp (-(i * y)) * (exp (-(d * (t + y))) * f (t + y)) = exp (-(d * t)) * (exp (-((i + d) * y)) * f (t + y))
    rw [← mul_assoc, ← mul_assoc, ← exp_add, ← exp_add]; ring_nf
  unfold Rec
  simp only [hR, hL, zero_add]
  have e : (fun k : ℕ => hc j (k + 1) * (exp (-(d * t)) * Rf (k + 1 + d) f t))
      = fun k : ℕ => exp (-(d * t)) * (hc j (k + 1) * Rf (k + 1 + d) f t) := by funext k; ring
  rw [e, tsum_mul_left]; ring

/-- `G(s) = O(min(s^2, s^{a+b}))` -/
def Two (a b : ℝ) (G : ℝ → ℝ) : Prop := ∃ K, 0 ≤ K ∧ ∀ s, 0 < s → |G s| ≤ K * s ^ (a + b) ∧ |G s| ≤ K * s ^ 2

lemma Two.sub_mul {a b c : ℝ} {G H : ℝ → ℝ} (g : Two a b G) (h : Two a b H) : Two a b (fun s => G s - c * H s) := by
  obtain ⟨K, K0, hK⟩ := g
  obtain ⟨L, L0, hL⟩ := h
  refine ⟨K + |c| * L, by positivity, fun s s0 => ?_⟩
  have key : ∀ e : ℝ, |G s| ≤ K * e → |H s| ≤ L * e → |G s - c * H s| ≤ (K + |c| * L) * e := fun e h1 h2 => by
    refine (abs_sub _ _).trans ?_
    rw [abs_mul, add_mul, mul_assoc]
    exact add_le_add h1 (mul_le_mul_of_nonneg_left h2 (abs_nonneg _))
  exact ⟨key _ (hK s s0).1 (hL s s0).1, key _ (hK s s0).2 (hL s s0).2⟩

lemma Two.bdd {a b j : ℝ} {G : ℝ → ℝ} (g : Two a b G) (c : Continuous fun t => G (exp t)) (j0 : 0 < j) (j1 : j < 1)
    (l0 : 0 < a + b) (l1 : a + b < 1) : Bdd (a + b - 1 - j) (fun t => exp (-((1 + j) * t)) * G (exp t)) := by
  obtain ⟨K, K0, hK⟩ := g
  have h1 : ∀ t, |exp (-((1 + j) * t)) * G (exp t)| ≤ K * exp ((a + b - 1 - j) * t) := fun t => by
    have h := (hK _ (exp_pos t)).1
    rw [← exp_mul] at h
    rw [abs_mul, abs_of_pos (exp_pos _)]
    refine (mul_le_mul_of_nonneg_left h (exp_pos _).le).trans (le_of_eq ?_)
    rw [mul_left_comm, ← exp_add]; ring_nf
  have h2 : ∀ t, |exp (-((1 + j) * t)) * G (exp t)| ≤ K * exp ((1 - j) * t) := fun t => by
    have h := (hK _ (exp_pos t)).2
    rw [← exp_nat_mul] at h
    rw [abs_mul, abs_of_pos (exp_pos _)]
    refine (mul_le_mul_of_nonneg_left h (exp_pos _).le).trans (le_of_eq ?_)
    rw [mul_left_comm, ← exp_add]; push_cast; ring_nf
  refine ⟨(show Continuous fun t : ℝ => exp (-((1 + j) * t)) by fun_prop).mul c, K, fun t => ?_, h1⟩
  rw [zero_mul, exp_zero, mul_one]
  rcases le_total t 0 with ht | ht
  · refine (h2 t).trans (mul_le_of_le_one_right K0 (exp_le_one_iff.2 ?_))
    exact mul_nonpos_of_nonneg_of_nonpos (by linarith) ht
  · refine (h1 t).trans (mul_le_of_le_one_right K0 (exp_le_one_iff.2 ?_))
    exact mul_nonpos_of_nonpos_of_nonneg (by linarith) ht

lemma Bdd.lin {σ c : ℝ} {f g : ℝ → ℝ} (hf : Bdd σ f) (hg : Bdd σ g) : Bdd σ (fun u => c * f u - g u) := by
  obtain ⟨cf, C, f0, fσ⟩ := hf
  obtain ⟨cg, C', g0, gσ⟩ := hg
  refine ⟨(continuous_const.mul cf).sub cg, |c| * C + C', fun t => ?_, fun t => ?_⟩
  · refine (abs_sub _ _).trans ?_
    rw [abs_mul, add_mul, mul_assoc]
    exact add_le_add (mul_le_mul_of_nonneg_left (f0 t) (abs_nonneg _)) (g0 t)
  · refine (abs_sub _ _).trans ?_
    rw [abs_mul, add_mul, mul_assoc]
    exact add_le_add (mul_le_mul_of_nonneg_left (fσ t) (abs_nonneg _)) (gσ t)

/-- the second-order cancellation -/
lemma cancel {a b s c : ℝ} {η k : ℝ → ℝ} (h : Small a b η) (l1 : a + b < 1) (l0 : 0 < a + b) (s0 : 0 < s)
    (i : IntegrableOn (fun x => k (s * x) * η x) (Ioi 0)) (hk : ∀ u, 0 ≤ u → |k u - c * u ^ 2| ≤ u ^ 3) :
    |(∫ x in Ioi 0, k (s * x) * η x) - c * s ^ 2 * ∫ x in Ioi 0, x ^ (2:ℝ) * η x|
      ≤ s ^ 3 * ∫ x in Ioi 0, x ^ (3:ℝ) * |η x| := by
  have i2 := small_mom h (p := 2) (by linarith) (by linarith)
  have i3 := small_mom h (p := 3) (by linarith) (by linarith)
  have i3' : IntegrableOn (fun x => x ^ (3:ℝ) * |η x|) (Ioi 0) := by
    refine i3.norm.congr ((ae_restrict_mem measurableSet_Ioi).mono fun x (x0 : 0 < x) => ?_)
    simp only [norm_mul, Real.norm_of_nonneg (rpow_pos_of_pos x0 _).le, Real.norm_eq_abs]
  have i2' := i2.const_mul (c * s ^ 2)
  rw [← integral_const_mul, ← integral_sub i i2', ← integral_const_mul, ← Real.norm_eq_abs]
  refine norm_integral_le_of_norm_le (i3'.const_mul _) ((ae_restrict_mem measurableSet_Ioi).mono
    fun x (x0 : 0 < x) => ?_)
  have e2 : x ^ (2:ℝ) = x ^ 2 := rpow_natCast x 2
  have e3 : x ^ (3:ℝ) = x ^ 3 := rpow_natCast x 3
  have e : k (s * x) * η x - c * s ^ 2 * (x ^ (2:ℝ) * η x) = (k (s * x) - c * (s * x) ^ 2) * η x := by rw [e2]; ring
  rw [e, norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, e3]
  refine (mul_le_mul_of_nonneg_right (hk _ (mul_pos s0 x0).le) (abs_nonneg _)).trans (le_of_eq (by ring))

/-- positive moments of a profile -/
lemma prof_mom_pos {a b r : ℝ} {φ : ℝ → ℝ} (h : Small a b φ) (nn : ∀ x, 0 ≤ φ x) (l1 : a + b < 1) (r1 : 1 ≤ r)
    (r2 : r ≤ 2) (l0 : 0 < a + b) (mass : ∫ x in Ioi 0, x ^ (1:ℝ) * φ x = 1) : 0 < ∫ x in Ioi 0, x ^ r * φ x := by
  have i := small_mom h (p := r) (by linarith) (by linarith)
  have n : 0 ≤ᵐ[volume.restrict (Ioi 0)] fun x => x ^ r * φ x :=
    (ae_restrict_mem measurableSet_Ioi).mono fun x (x0 : 0 < x) => mul_nonneg (rpow_pos_of_pos x0 _).le (nn x)
  refine lt_of_le_of_ne (integral_nonneg_of_ae n) fun e => ?_
  have z := (integral_eq_zero_iff_of_nonneg_ae n i).1 e.symm
  have : ∫ x in Ioi 0, x ^ (1:ℝ) * φ x = 0 := by
    refine integral_eq_zero_of_ae ?_
    filter_upwards [z, ae_restrict_mem measurableSet_Ioi] with x hx (x0 : 0 < x)
    have h0 : φ x = 0 := by
      rcases mul_eq_zero.1 hx with h | h
      · exact absurd h (rpow_pos_of_pos x0 _).ne'
      · exact h
    simp [h0]
  linarith

lemma Ed_lim {a b j : ℝ} {φ : ℝ → ℝ} (h : Small a b φ) (l1 : a + b < 1) (l0 : 0 < a + b) (j0 : 0 ≤ j) (j1 : j < 1) :
    Tendsto (Ed j φ) (𝓝[>] 0) (𝓝 (∫ x in Ioi 0, x ^ (1 + j) * φ x)) := by
  have i := small_mom h (p := 1 + j) (by linarith) (by linarith)
  refine tendsto_integral_filter_of_dominated_convergence (fun x => ‖x ^ (1 + j) * φ x‖)
    (.of_forall fun s => (((measurable_id.pow_const (1 + j)).mul
      (show Measurable fun x : ℝ => exp (-(s * x)) by fun_prop)).mul h.1).aestronglyMeasurable) ?_ i.norm ?_
  · filter_upwards [self_mem_nhdsWithin] with s (s0 : 0 < s)
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x (x0 : 0 < x)
    have e : exp (-(s * x)) ≤ 1 := exp_le_one_iff.2 (by nlinarith [mul_pos s0 x0])
    rw [norm_mul, norm_mul, norm_mul, Real.norm_of_nonneg (exp_pos _).le]
    exact mul_le_mul_of_nonneg_right (mul_le_of_le_one_right (norm_nonneg _) e) (norm_nonneg _)
  · refine .of_forall fun x => ?_
    have t : Tendsto (fun s => exp (-(s * x))) (𝓝[>] 0) (𝓝 1) := by
      have h : Continuous fun s => exp (-(s * x)) := by fun_prop
      have h' := h.tendsto 0
      rw [zero_mul, neg_zero, exp_zero] at h'
      exact tendsto_nhdsWithin_of_tendsto_nhds h'
    have h2 := (t.const_mul (x ^ (1 + j))).mul_const (φ x)
    rwa [mul_one] at h2

lemma small_cont {a b : ℝ} {φ : ℝ → ℝ} (h : Small a b φ) (l1 : a + b < 1) (l0 : 0 < a + b) :
    ContinuousOn (fun s => ∫ x in Ioi 0, x ^ 2 * exp (-(s * x)) * φ x) (Ioi 0) := by
  have i := small_mom h (p := 2) (by linarith) (by linarith)
  refine continuousOn_of_dominated (bound := fun x => ‖x ^ (2:ℝ) * φ x‖)
    (fun s _ => (((measurable_id.pow_const 2).mul
      (show Measurable fun x : ℝ => exp (-(s * x)) by fun_prop)).mul h.1).aestronglyMeasurable)
    (fun s (s0 : 0 < s) => ?_) i.norm (.of_forall fun x => (by fun_prop : Continuous fun s =>
      x ^ 2 * exp (-(s * x)) * φ x).continuousOn)
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with x (x0 : 0 < x)
  have e : exp (-(s * x)) ≤ 1 := exp_le_one_iff.2 (by nlinarith [mul_pos s0 x0])
  rw [norm_mul, norm_mul, norm_mul, Real.norm_of_nonneg (exp_pos _).le, rpow_two]
  exact mul_le_mul_of_nonneg_right (mul_le_of_le_one_right (norm_nonneg _) e) (norm_nonneg _)

/-- a density with vanishing transforms is zero -/
lemma vanish {ξ : ℝ → ℝ} {q : ℝ} (m : Measurable ξ) (i : IntegrableOn (fun x => x ^ (1 + q) * ξ x) (Ioi 0))
    (j : ∀ s, 0 < s → IntegrableOn (fun x => (1 - exp (-(s * x))) * (x ^ q * ξ x)) (Ioi 0))
    (h : ∀ s, 0 < s → Dx q ξ s = 0) : ξ =ᵐ[volume.restrict (Ioi 0)] 0 := by
  set p : ℝ → ℝ := fun x => max (ξ x) 0 with hp
  set n : ℝ → ℝ := fun x => max (-ξ x) 0 with hn
  have mp : Measurable p := m.max measurable_const
  have mn : Measurable n := m.neg.max measurable_const
  have pn : ∀ x, p x - n x = ξ x := fun x => by
    simp only [hp, hn]
    rcases le_total (ξ x) 0 with c | c
    · rw [max_eq_right c, max_eq_left (neg_nonneg.2 c)]; ring
    · rw [max_eq_left c, max_eq_right (neg_nonpos.2 c)]; ring
  have pos : ∀ g : ℝ → ℝ, ∀ᵐ x ∂dens g, 0 < x := fun g =>
    (withDensity_absolutelyContinuous _ _).ae_le (ae_restrict_mem measurableSet_Ioi)
  have sf : ∀ g : ℝ → ℝ, SigmaFinite (dens g) := fun g => by unfold dens; infer_instance
  have part : ∀ (g G : ℝ → ℝ), Measurable g → (∀ x, 0 ≤ g x) → (∀ x, g x ≤ |ξ x|) →
      IntegrableOn (fun x => G x * ξ x) (Ioi 0) → Measurable G → (∀ x, 0 < x → 0 ≤ G x) →
      IntegrableOn (fun x => g x * G x) (Ioi 0) := by
    intro g G mg g0 gle iG mG G0
    refine Integrable.mono' iG.norm (mg.mul mG).aestronglyMeasurable
      ((ae_restrict_mem measurableSet_Ioi).mono fun x (x0 : 0 < x) => ?_)
    rw [norm_mul, norm_mul, Real.norm_of_nonneg (g0 x), Real.norm_of_nonneg (G0 x x0), mul_comm]
    exact mul_le_mul_of_nonneg_left (gle x) (G0 x x0)
  have p0 : ∀ x, 0 ≤ p x := fun x => le_max_right _ _
  have n0 : ∀ x, 0 ≤ n x := fun x => le_max_right _ _
  have ple : ∀ x, p x ≤ |ξ x| := fun x => max_le (le_abs_self _) (abs_nonneg _)
  have nle : ∀ x, n x ≤ |ξ x| := fun x => max_le (neg_le_abs _) (abs_nonneg _)
  have mom : ∀ g : ℝ → ℝ, Measurable g → (∀ x, 0 ≤ g x) → (∀ x, g x ≤ |ξ x|) → HasMom (dens g) (1 + q) := by
    intro g mg g0 gle
    refine (int_wd mg (.of_forall g0) _).2.2 ?_
    exact part g _ mg g0 gle i (measurable_id.pow_const _) fun x x0 => (rpow_pos_of_pos x0 _).le
  have := sf p
  have := sf n
  have E : dens p = dens n := by
    refine tr_injective (q := q) (pos p) (pos n) (mom p mp p0 ple) (mom n mn n0 nle) fun s s0 => ?_
    have mG : Measurable fun x : ℝ => (1 - exp (-(s * x))) * x ^ q :=
      (show Measurable fun x : ℝ => 1 - exp (-(s * x)) by fun_prop).mul (measurable_id.pow_const q)
    have G0 : ∀ x : ℝ, 0 < x → 0 ≤ (1 - exp (-(s * x))) * x ^ q := fun x x0 => by
      have : exp (-(s * x)) ≤ 1 := exp_le_one_iff.2 (by nlinarith [mul_pos s0 x0])
      exact mul_nonneg (by linarith) (rpow_pos_of_pos x0 _).le
    have iG : IntegrableOn (fun x => ((1 - exp (-(s * x))) * x ^ q) * ξ x) (Ioi 0) :=
      (j s s0).congr (.of_forall fun x => by ring)
    have e : ∀ g : ℝ → ℝ, Measurable g → (∀ x, 0 ≤ g x) →
        Tr (dens g) q s = ∫ x in Ioi 0, g x * ((1 - exp (-(s * x))) * x ^ q) :=
      fun g mg g0 => (int_wd mg (.of_forall g0) _).1
    rw [e p mp p0, e n mn n0, ← sub_eq_zero,
      ← integral_sub (part p _ mp p0 ple iG mG G0) (part n _ mn n0 nle iG mG G0)]
    refine Eq.trans ?_ (h s s0)
    refine integral_congr_ae (.of_forall fun x => ?_)
    show p x * ((1 - exp (-(s * x))) * x ^ q) - n x * ((1 - exp (-(s * x))) * x ^ q)
        = (1 - exp (-(s * x))) * (x ^ q * ξ x)
    rw [← sub_mul, pn]; ring
  have E' := (withDensity_eq_iff_of_sigmaFinite (μ := volume.restrict (Ioi 0)) mp.ennreal_ofReal.aemeasurable
    mn.ennreal_ofReal.aemeasurable).1 E
  refine E'.mono fun x hx => ?_
  have h2 := (ENNReal.ofReal_eq_ofReal_iff (p0 x) (n0 x)).1 hx
  rw [Pi.zero_apply, ← pn x, h2, sub_self]
end Sec

set_option maxHeartbeats 400000 in
/-- second-moment test (order two matched), constant or jumping `h`, `c = 0` -/
theorem second_moment {a b : ℝ} (hb : 0 < b) (hab : b < a) (hs : a + b < 1) (hn : 0.85 ≤ a) {φ : ℝ → ℝ} (p : Pr a b φ)
    {h v : ℝ → ℝ} {t₀ h₁ : ℝ} (th : Prop) [Decidable th] (h1 : 0 ≤ h₁) (hh : h = fun t => if t < t₀ then 0 else h₁)
    (mv : Measurable v) (bv : ∀ t, -0.12 ≤ v t ∧ v t ≤ 0.15) (lv : ∃ t₁, ∀ t ≤ t₁, v t = 0)
    (D0 : ∀ᵐ t, 0 < 1 - Qp a b (dens φ) t * Kj a (sl a (dens φ) t - sl b (dens φ) t + v t) - Pp a b (dens φ) t * Kj b (v t - (a - b)))
    (sign : ∀ᵐ t, let A := (1 - a ^ 2) * Qp a b (dens φ) t / Real.Gamma (2 - a); let B := (1 - b ^ 2) * Pp a b (dens φ) t / Real.Gamma (2 - b)
      let u := sl a (dens φ) t; let k := u - sl b (dens φ) t; let E := (2 - h t) * A + 2 * B - v t
      let D := 1 - Qp a b (dens φ) t * Kj a (k + v t) - Pp a b (dens φ) t * Kj b (v t - (a - b))
      h t ^ 2 * A ^ 2 / D < 2 * ((a - b) * B + (h t - 1) * k * A + v t * (A + B) - v t ^ 2 / 2)
        + (if th ∧ t₀ ≤ t then E ^ 2 - (E - 2 * (a - b) * B) ^ 2 / (1 - a + (1 - u) + v t) else 0))
    (J0 : ∀ t, t₀ ≤ t → th → 0 < 1 - a + (1 - sl a (dens φ) t) + v t) :
    ∀ ξ, Env a b ξ → Lin a b φ ξ → ∫ x in Ioi 0, x * ξ x = 0 → ξ =ᵐ[volume.restrict (Ioi 0)] 0 := by
  intro ξ env lin z
  subst hh
  have a0 : 0 < a := hb.trans hab
  have b1 : b < 1 := by linarith
  have a1 : a < 1 := by linarith
  have l0 : 0 < a + b := by linarith
  set ν := dens φ with hν
  -- the two densities
  have Kc : IsCompact ({(a, b)} : Set (ℝ × ℝ)) := isCompact_singleton
  have Kh : ∀ q ∈ ({(a, b)} : Set (ℝ × ℝ)), 0 < q.2 ∧ q.2 < q.1 ∧ q.1 + q.2 < 1 := fun q hq => by
    rw [mem_singleton_iff.1 hq]; exact ⟨hb, hab, hs⟩
  have Sφ : Small a b φ := by
    obtain ⟨C, hC⟩ := Smol1.env_bound Kc Kh
    refine ⟨p.meas, max C 0, le_max_right _ _, ?_⟩
    filter_upwards [hC (a, b) rfl φ p, ae_restrict_mem measurableSet_Ioi] with x hx (x0 : 0 < x)
    rw [abs_of_nonneg (p.nn x)]
    refine hx.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left _ _)
      (rpow_pos_of_pos x0 _).le) (rpow_pos_of_pos (by linarith) _).le)
  have Sξ : Small a b ξ := by
    obtain ⟨m, C, hC⟩ := env
    refine ⟨m, max C 0, le_max_right _ _, (ae_restrict_mem measurableSet_Ioi).mono fun x (x0 : 0 < x) => ?_⟩
    exact (hC x x0).trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left _ _)
      (rpow_pos_of_pos x0 _).le) (rpow_pos_of_pos (by linarith) _).le)
  -- moments
  have mass : ∫ x in Ioi 0, x ^ (1:ℝ) * φ x = 1 := by
    have h := (int_wd (μ := volume.restrict (Ioi 0)) p.meas (.of_forall p.nn) (fun x => x ^ (1:ℝ))).1
    refine (integral_congr_ae (.of_forall fun x => mul_comm _ _)).trans (h.symm.trans p.mass)
  set m : ℝ → ℝ := fun j => ∫ x in Ioi 0, x ^ (1 + j) * φ x with hm
  have m0 : ∀ j, 0 ≤ j → j < 1 → 0 < m j := fun j j0 j1 =>
    prof_mom_pos Sφ p.nn hs (by linarith) (by linarith) l0 mass
  set M2 := ∫ x in Ioi 0, x ^ (2:ℝ) * φ x with hM2
  set N2 := ∫ x in Ioi 0, x ^ (2:ℝ) * ξ x with hN2
  have M20 : 0 < M2 := prof_mom_pos Sφ p.nn hs one_le_two le_rfl l0 mass
  set lam := N2 / ((a + b - 2) * M2) with hlam
  -- transforms
  set Hx : ℝ → ℝ := fun s => s * (s * ∫ x in Ioi 0, x ^ 2 * exp (-(s * x)) * φ x) with hHx
  set Fp : ℝ → ℝ := fun s => Fx ξ s - lam * ((a + b) * Fx φ s - Hx s) with hFp
  set Dp : ℝ → ℝ → ℝ := fun j s => Dx j ξ s - lam * ((a + b - j) * Dx j φ s - s * Ed j φ s) with hDp
  have trD : ∀ j s, Tr ν j s = Dx j φ s := fun j s => by
    refine ((int_wd (μ := volume.restrict (Ioi 0)) p.meas (.of_forall p.nn) _).1).trans ?_
    exact integral_congr_ae (.of_forall fun x => by ring)
  have mom : ∀ j, 0 < j → j < 1 → HasMom ν (1 + j) := fun j j0 j1 =>
    moments_pos (α := a) (β := b) hb hab.le hs p.wp (by linarith) (by linarith)
  have prodF : ∀ s, 0 < s → Fx φ s = Dx a φ s * Dx b φ s := fun s s0 => by
    have h := transform_eq p.wp (mom a a0 a1) (mom b hb b1) s0
    rw [trD, trD] at h
    rw [← h]
    refine Eq.symm (((int_wd (μ := volume.restrict (Ioi 0)) p.meas (.of_forall p.nn) _).1).trans ?_)
    exact integral_congr_ae (.of_forall fun x => by simp only [gk]; ring)
  have dF : ∀ s, 0 < s → HasDerivAt (Fx φ) (s * ∫ x in Ioi 0, x ^ 2 * exp (-(s * x)) * φ x) s := fun s s0 =>
    Fx_deriv Sφ l0 hs s0
  have HxE : ∀ s, 0 < s → Hx s = s * (Ed a φ s * Dx b φ s + Dx a φ s * Ed b φ s) := fun s s0 => by
    have d := (Dx_deriv Sφ hs a0.le a1 l0 s0).mul (Dx_deriv Sφ hs hb.le b1 l0 s0)
    have d' : HasDerivAt (Fx φ) (Ed a φ s * Dx b φ s + Dx a φ s * Ed b φ s) s := by
      refine d.congr_of_eventuallyEq ?_
      filter_upwards [Ioi_mem_nhds s0] with t ht
      exact prodF t ht
    simp only [hHx]; rw [(dF s s0).unique d']
  have ident : ∀ s, 0 < s → Fp s = Dx a φ s * Dp b s + Dp a s * Dx b φ s := fun s s0 => by
    simp only [hFp, hDp]
    rw [lin_id hb hab hs Sφ Sξ lin s0, prodF s s0, HxE s s0]; ring
  -- continuity and size
  have cFx : ∀ η : ℝ → ℝ, Small a b η → Continuous fun t => Fx η (exp t) := fun η hη =>
    continuous_iff_continuousAt.2 fun t =>
      (Fx_deriv hη l0 hs (exp_pos t)).continuousAt.comp continuous_exp.continuousAt
  have cHx : Continuous fun t => Hx (exp t) := by
    have c := (small_cont Sφ hs l0).comp_continuous continuous_exp fun t => exp_pos t
    exact continuous_exp.mul (continuous_exp.mul c)
  have quad : ∀ η : ℝ → ℝ, Small a b η → Two a b (Fx η) := fun η hη => by
    obtain ⟨K, K0, hK⟩ := Fx_bd hη l0 hs
    have i := small_mom hη (p := 2) (by linarith) (by linarith)
    have ia : IntegrableOn (fun x => x ^ (2:ℝ) * |η x|) (Ioi 0) := by
      refine i.norm.congr ((ae_restrict_mem measurableSet_Ioi).mono fun x (x0 : 0 < x) => ?_)
      simp only [norm_mul, Real.norm_of_nonneg (rpow_pos_of_pos x0 _).le, Real.norm_eq_abs]
    set N := ∫ x in Ioi 0, x ^ (2:ℝ) * |η x| with hN
    have N0 : 0 ≤ N := setIntegral_nonneg measurableSet_Ioi fun x (x0 : 0 < x) =>
      mul_nonneg (rpow_pos_of_pos x0 _).le (abs_nonneg _)
    refine ⟨K + N, add_nonneg K0 N0, fun s s0 => ⟨(hK s s0).2.trans (mul_le_mul_of_nonneg_right
      (le_add_of_nonneg_right N0) (rpow_pos_of_pos s0 _).le), ?_⟩⟩
    have h : |Fx η s| ≤ s ^ 2 * N := by
      unfold Fx
      rw [← Real.norm_eq_abs, hN, ← integral_const_mul]
      refine norm_integral_le_of_norm_le (ia.const_mul _) ((ae_restrict_mem measurableSet_Ioi).mono
        fun x (x0 : 0 < x) => ?_)
      have g := gk_bounds (mul_pos s0 x0).le
      rw [norm_mul, Real.norm_of_nonneg g.1, Real.norm_eq_abs, rpow_two, ← mul_assoc, ← mul_pow]
      exact mul_le_mul_of_nonneg_right (g.2.2.1.trans (by linarith [sq_nonneg (s * x)])) (abs_nonneg _)
    refine h.trans ?_
    rw [mul_comm]; exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_left K0) (sq_nonneg _)
  set ku : ℝ → ℝ := fun u => u ^ 2 * exp (-u) with hku
  have mku : Measurable ku := by rw [hku]; fun_prop
  have Hxk : ∀ s, Hx s = ∫ x in Ioi 0, ku (s * x) * φ x := fun s => by
    simp only [hHx, hku]
    rw [← mul_assoc, ← integral_const_mul]
    exact integral_congr_ae (.of_forall fun x => by ring)
  have ku_le : ∀ u : ℝ, 0 < u → |ku u| ≤ 4 ∧ |ku u| ≤ u ^ (2:ℝ) := fun u u0 => by
    have k0 : 0 ≤ ku u := mul_nonneg (sq_nonneg _) (exp_pos _).le
    have c : exp u * exp (-u) = 1 := by rw [← exp_add, add_neg_cancel, exp_zero]
    have h4 : u ^ 2 ≤ 4 * exp u := by
      have h := add_one_le_exp (u / 2)
      have h2 : exp u = exp (u / 2) ^ 2 := by rw [sq, ← exp_add]; ring_nf
      nlinarith [exp_pos (u / 2)]
    rw [abs_of_nonneg k0, rpow_two]
    refine ⟨?_, mul_le_of_le_one_right (sq_nonneg _) (exp_le_one_iff.2 (by linarith))⟩
    have h := mul_le_mul_of_nonneg_right h4 (exp_pos (-u)).le
    rwa [mul_assoc, c, mul_one] at h
  have iku : IntegrableOn (fun u => |ku u| * u ^ (0 - 1 - a - b)) (Ioi 0) :=
    ker_int (M := 4) (n := 2) mku (fun u u0 => (ku_le u u0).1) (fun u u0 => (ku_le u u0).2) (by linarith) (by linarith)
  obtain ⟨KH, KH0, hKH⟩ := scale Sφ mku iku
  have iHx : ∀ s, 0 < s → IntegrableOn (fun x => ku (s * x) * φ x) (Ioi 0) := fun s s0 => by
    simpa only [rpow_zero, one_mul] using (hKH s s0).1
  have quadH : Two a b Hx := by
    refine ⟨KH + M2, add_nonneg KH0 M20.le, fun s s0 => ⟨?_, ?_⟩⟩
    · have h := (hKH s s0).2
      simp only [rpow_zero, one_mul, sub_zero] at h
      rw [Hxk]; exact h.trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right M20.le) (rpow_pos_of_pos s0 _).le)
    · have i := small_mom Sφ (p := 2) (by linarith) (by linarith)
      have h : |Hx s| ≤ s ^ 2 * M2 := by
        rw [Hxk, ← Real.norm_eq_abs, hM2, ← integral_const_mul]
        refine norm_integral_le_of_norm_le (i.const_mul _) ((ae_restrict_mem measurableSet_Ioi).mono
          fun x (x0 : 0 < x) => ?_)
        have k := (ku_le _ (mul_pos s0 x0)).2
        rw [rpow_two] at k
        rw [norm_mul, Real.norm_eq_abs, Real.norm_of_nonneg (p.nn x), rpow_two, ← mul_assoc, ← mul_pow]
        exact mul_le_mul_of_nonneg_right k (p.nn x)
      refine h.trans ?_
      rw [mul_comm]; exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_left KH0) (sq_nonneg _)
  have quadD : Two a b (fun s => (a + b) * Fx φ s - Hx s) := by
    have h := Two.sub_mul (c := -1) (Two.sub_mul (c := -(a + b - 1)) (quad φ Sφ) (quad φ Sφ)) quadH
    obtain ⟨K, K0, hK⟩ := Two.sub_mul (c := 1) (Two.sub_mul (c := -(a + b - 1)) (quad φ Sφ) (quad φ Sφ)) quadH
    refine ⟨K, K0, fun s s0 => ?_⟩
    have e : Fx φ s - -(a + b - 1) * Fx φ s - 1 * Hx s = (a + b) * Fx φ s - Hx s := by ring
    have h := hK s s0
    simp only [e] at h
    exact h
  have quadp : Two a b Fp := Two.sub_mul (quad ξ Sξ) quadD
  -- third-order cancellation
  have cub : ∃ K, 0 ≤ K ∧ ∀ s, 0 < s → |Fp s| ≤ K * s ^ 3 := by
    set X3 := ∫ x in Ioi 0, x ^ (3:ℝ) * |ξ x| with hX3
    set P3 := ∫ x in Ioi 0, x ^ (3:ℝ) * |φ x| with hP3
    have X30 : 0 ≤ X3 := setIntegral_nonneg measurableSet_Ioi fun x (x0 : 0 < x) =>
      mul_nonneg (rpow_pos_of_pos x0 _).le (abs_nonneg _)
    have P30 : 0 ≤ P3 := setIntegral_nonneg measurableSet_Ioi fun x (x0 : 0 < x) =>
      mul_nonneg (rpow_pos_of_pos x0 _).le (abs_nonneg _)
    refine ⟨X3 + |lam| * ((a + b) * P3 + P3), by positivity, fun s s0 => ?_⟩
    have gk3 : ∀ u : ℝ, 0 ≤ u → |gk u - 1 / 2 * u ^ 2| ≤ u ^ 3 := fun u u0 => by
      have g := gk_bounds u0
      have : 0 ≤ u ^ 3 := pow_nonneg u0 3
      rw [abs_le]; constructor <;> linarith [g.2.2.1, g.2.2.2]
    have ku3 : ∀ u : ℝ, 0 ≤ u → |ku u - 1 * u ^ 2| ≤ u ^ 3 := fun u u0 => by
      have h1 : exp (-u) ≤ 1 := exp_le_one_iff.2 (by linarith)
      have h2 : 1 - u ≤ exp (-u) := by linarith [add_one_le_exp (-u)]
      have e : ku u - 1 * u ^ 2 = -(u ^ 2 * (1 - exp (-u))) := by simp only [hku]; ring
      rw [e, abs_neg, abs_of_nonneg (mul_nonneg (sq_nonneg _) (by linarith))]
      calc u ^ 2 * (1 - exp (-u)) ≤ u ^ 2 * u := mul_le_mul_of_nonneg_left (by linarith) (sq_nonneg _)
        _ = u ^ 3 := by ring
    have c1 := cancel (k := gk) (c := 1 / 2) Sξ hs l0 s0 ((Fx_bd Sξ l0 hs).choose_spec.2 s s0).1 gk3
    have c2 := cancel (k := gk) (c := 1 / 2) Sφ hs l0 s0 ((Fx_bd Sφ l0 hs).choose_spec.2 s s0).1 gk3
    have c3 := cancel (k := ku) (c := 1) Sφ hs l0 s0 (iHx s s0) ku3
    rw [← hN2, ← hX3] at c1
    rw [← hM2, ← hP3] at c2 c3
    rw [← Hxk] at c3
    change |Fx ξ s - 1 / 2 * s ^ 2 * N2| ≤ s ^ 3 * X3 at c1
    change |Fx φ s - 1 / 2 * s ^ 2 * M2| ≤ s ^ 3 * P3 at c2
    have c4 : lam * ((a + b - 2) * M2) = N2 := by
      rw [hlam]; exact div_mul_cancel₀ _ (mul_ne_zero (by linarith) M20.ne')
    have e : Fp s = (Fx ξ s - 1 / 2 * s ^ 2 * N2)
        - lam * ((a + b) * (Fx φ s - 1 / 2 * s ^ 2 * M2) - (Hx s - 1 * s ^ 2 * M2)) := by
      simp only [hFp]; linear_combination (-(s ^ 2) / 2) * c4
    rw [e]
    refine (abs_sub _ _).trans ?_
    have t : |(a + b) * (Fx φ s - 1 / 2 * s ^ 2 * M2) - (Hx s - 1 * s ^ 2 * M2)|
        ≤ (a + b) * (s ^ 3 * P3) + s ^ 3 * P3 := by
      refine (abs_sub _ _).trans (add_le_add ?_ c3)
      rw [abs_mul, abs_of_pos l0]; exact mul_le_mul_of_nonneg_left c2 l0.le
    rw [abs_mul]
    refine (add_le_add c1 (mul_le_mul_of_nonneg_left t (abs_nonneg _))).trans (le_of_eq (by ring))
  -- recovery
  set B : ℝ → ℝ → ℝ := fun j t => exp (-((1 + j) * t)) * Fx φ (exp t) with hB
  set B1 : ℝ → ℝ → ℝ := fun j t => -(1 + j) * B j t + exp (-((1 + j) * t)) * Hx (exp t) with hB1
  set BT : ℝ → ℝ → ℝ := fun j t => exp (-((1 + j) * t)) * Fp (exp t) with hBT
  have eTx : ∀ (j : ℝ) (η : ℝ → ℝ), Tx (1 - j) η = fun t => exp (-((1 + j) * t)) * Fx η (exp t) := fun j η => by
    funext t; unfold Tx Fx gk; congr 1; congr 1; ring
  have eEx : ∀ (j : ℝ) (η : ℝ → ℝ) t, Ex 0 j η t = Dx j η (exp t) / exp t := fun j η t => by
    unfold Ex Dx
    rw [zero_mul, exp_zero, one_mul, ← integral_div]
    exact integral_congr_ae (.of_forall fun x => by ring)
  have rec_of : ∀ j, 0 < j → j < 1 → ∀ η : ℝ → ℝ, Small a b η → ∀ t,
      Real.Gamma (2 - j) * (Dx j η (exp t) / exp t) = Rec j (fun u => exp (-((1 + j) * u)) * Fx η (exp u)) t := by
    intro j j0 j1 η hη t
    have h := (Smol1.recovery j0 j1 hη.1 (small_mom hη (p := 1 + j) (by linarith) (by linarith)) t).2
    rw [eEx, eTx] at h
    exact h
  have recT : ∀ j, 0 < j → j < 1 → ∀ t, Real.Gamma (2 - j) * (Dp j (exp t) / exp t) = Rec j (BT j) t := by
    intro j j0 j1 t
    set σ := a + b - 1 - j with hσ
    have σ0 : σ < 0 := by linarith
    have bB : Bdd σ (B j) := Two.bdd (quad φ Sφ) (cFx φ Sφ) j0 j1 l0 hs
    have bH : Bdd σ (fun t => exp (-((1 + j) * t)) * Hx (exp t)) := Two.bdd quadH cHx j0 j1 l0 hs
    have bX : Bdd σ (fun t => exp (-((1 + j) * t)) * Fx ξ (exp t)) := Two.bdd (quad ξ Sξ) (cFx ξ Sξ) j0 j1 l0 hs
    have bB1 : Bdd σ (B1 j) := by
      have h := Bdd.lin (c := -(1 + j)) bB (Bdd.lin (c := 0) bH bH)
      have e : B1 j = fun u => -(1 + j) * B j u - (0 * (exp (-((1 + j) * u)) * Hx (exp u))
          - exp (-((1 + j) * u)) * Hx (exp u)) := by funext u; simp only [hB1]; ring
      rw [e]; exact h
    have dB : ∀ u, HasDerivAt (B j) (B1 j u) u := fun u => by
      have d1 := (((hasDerivAt_id u).const_mul (1 + j)).neg).exp
      have d2 := (dF (exp u) (exp_pos u)).comp u (hasDerivAt_exp u)
      refine (d1.mul d2).congr_deriv ?_
      simp only [hB1, hB, hHx, id, Pi.neg_apply, Function.comp_apply]; ring
    have dR := Rec_deriv j0 j1 σ0 bB bB1 dB t
    have Rφ : ∀ u, Rec j (B j) u = Real.Gamma (2 - j) * (Dx j φ (exp u) / exp u) := fun u =>
      (rec_of j j0 j1 φ Sφ u).symm
    have dE : HasDerivAt (fun u => Real.Gamma (2 - j) * (Dx j φ (exp u) / exp u))
        (Real.Gamma (2 - j) * (Ed j φ (exp t) - Dx j φ (exp t) / exp t)) t := by
      have d := (Dx_deriv Sφ hs j0.le j1 l0 (exp_pos t)).comp t (hasDerivAt_exp t)
      refine ((d.div (hasDerivAt_exp t) (exp_pos t).ne').const_mul _).congr_deriv ?_
      have := (exp_pos t).ne'
      simp only [Function.comp_apply]; field_simp
    have R1 : Rec j (B1 j) t = Real.Gamma (2 - j) * (Ed j φ (exp t) - Dx j φ (exp t) / exp t) := by
      refine dR.unique ?_
      rw [show Rec j (B j) = fun u => Real.Gamma (2 - j) * (Dx j φ (exp u) / exp u) from funext Rφ]
      exact dE
    have bdil : Bdd σ (fun u => σ * B j u - B1 j u) := Bdd.lin bB bB1
    have e : BT j = fun u => (fun u => exp (-((1 + j) * u)) * Fx ξ (exp u)) u
        - lam * (fun u => σ * B j u - B1 j u) u := by
      funext u; simp only [hBT, hFp, hB1, hB, hσ]; ring
    have e2 : (fun u => σ * B j u - B1 j u) = fun u => (fun u => σ * B j u) u - 1 * B1 j u := by
      funext u; ring
    have bσ : Bdd σ (fun u => σ * B j u) := by
      have h := Bdd.lin (c := σ) bB (Bdd.lin (c := 0) bH bH)
      have h0 : Bdd σ (fun u => σ * B j u) := by
        obtain ⟨cf, K, f0, fσ⟩ := bB
        refine ⟨continuous_const.mul cf, |σ| * K, fun u => ?_, fun u => ?_⟩
        · rw [abs_mul, mul_assoc]; exact mul_le_mul_of_nonneg_left (f0 u) (abs_nonneg _)
        · rw [abs_mul, mul_assoc]; exact mul_le_mul_of_nonneg_left (fσ u) (abs_nonneg _)
      exact h0
    rw [e, Rec_lin j0 j1 σ0 bX bdil, e2, Rec_lin j0 j1 σ0 bσ bB1, Rec_smul, R1, Rφ t, ← rec_of j j0 j1 ξ Sξ t]
    have := (exp_pos t).ne'
    simp only [hDp, hσ]; field_simp; ring
  -- the scalar argument
  set T : ℝ → ℝ := BT b with hT
  have ePa : ∀ t, Dx a φ (exp t) = exp (b * t) * Pp a b ν t := fun t => by
    unfold Pp; rw [trD, ← mul_assoc, ← exp_add, add_neg_cancel, exp_zero, one_mul]
  have eQb : ∀ t, Dx b φ (exp t) = exp (a * t) * Qp a b ν t := fun t => by
    unfold Qp; rw [trD, ← mul_assoc, ← exp_add, add_neg_cancel, exp_zero, one_mul]
  have Ga : 0 < Real.Gamma (2 - a) := Real.Gamma_pos_of_pos (by linarith)
  have Gb : 0 < Real.Gamma (2 - b) := Real.Gamma_pos_of_pos (by linarith)
  have eBa : BT a = fun u => exp (-((a - b) * u)) * T u := by
    funext u; simp only [hT, hBT]; rw [← mul_assoc, ← exp_add]; ring_nf
  have eqn : ∀ t, T t = (1 - a ^ 2) * Qp a b ν t / Real.Gamma (2 - a) * Rf (a - b) T t
      + (1 - b ^ 2) * Pp a b ν t / Real.Gamma (2 - b) * Rf 0 T t
      + (Qp a b ν t / Real.Gamma (2 - a) * Ss a (a - b) T t + Pp a b ν t / Real.Gamma (2 - b) * Ss b 0 T t) := by
    intro t
    have Rb := recT b hb b1 t
    have Ra := recT a a0 a1 t
    rw [← hT] at Rb
    rw [eBa, Rec_shift] at Ra
    have Db : Dp b (exp t) = exp t * Rec b T t / Real.Gamma (2 - b) := by
      rw [← Rb]; have := Gb.ne'; have := (exp_pos t).ne'; field_simp
    have Da : Dp a (exp t) = exp t * (exp (-((a - b) * t)) * (a * Lf (1 - (a - b)) T t + (1 - a ^ 2) * Rf (a - b) T t
        + ∑' k : ℕ, hc a (k + 1) * Rf (k + 1 + (a - b)) T t)) / Real.Gamma (2 - a) := by
      rw [← Ra]; have := Ga.ne'; have := (exp_pos t).ne'; field_simp
    have h : T t = exp (-((1 + b) * t)) * (Dx a φ (exp t) * Dp b (exp t) + Dp a (exp t) * Dx b φ (exp t)) := by
      rw [← ident _ (exp_pos t)]
    have c1 : exp (-((1 + b) * t)) * exp (b * t) * exp t = 1 := by
      rw [← exp_add, ← exp_add]; exact (congrArg exp (by ring : _ = (0:ℝ))).trans exp_zero
    have c2 : exp (-((1 + b) * t)) * exp (a * t) * exp t * exp (-((a - b) * t)) = 1 := by
      rw [← exp_add, ← exp_add, ← exp_add]; exact (congrArg exp (by ring : _ = (0:ℝ))).trans exp_zero
    conv_lhs => rw [h]
    rw [ePa, eQb, Da, Db]
    unfold Rec Ss
    simp only [sub_zero, add_zero]
    linear_combination (Pp a b ν t / Real.Gamma (2 - b) * (b * Lf 1 T t + (1 - b ^ 2) * Rf 0 T t
        + ∑' k : ℕ, hc b (k + 1) * Rf (k + 1) T t)) * c1
      + (Qp a b ν t / Real.Gamma (2 - a) * (a * Lf (1 - (a - b)) T t + (1 - a ^ 2) * Rf (a - b) T t
        + ∑' k : ℕ, hc a (k + 1) * Rf (k + 1 + (a - b)) T t)) * c2
  have ad := fun t => Smol1.adm hb hab hs p t
  have PQd := fun t => Smol1.PQ_deriv hb hab hs p t
  obtain ⟨Ka, Ka0, hKa⟩ := Dx_bd (j := a) Sφ (by linarith) (by linarith)
  obtain ⟨Kb, Kb0, hKb⟩ := Dx_bd (j := b) Sφ (by linarith) (by linarith)
  have bP : ∀ t, Pp a b ν t ≤ Ka := fun t => by
    have h := (le_abs_self _).trans (hKa _ (exp_pos t)).2
    rw [ePa, ← exp_mul, show t * (a + b - a) = b * t by ring, mul_comm Ka] at h
    exact le_of_mul_le_mul_left h (exp_pos _)
  have bQ : ∀ t, Qp a b ν t ≤ Kb := fun t => by
    have h := (le_abs_self _).trans (hKb _ (exp_pos t)).2
    rw [eQb, ← exp_mul, show t * (a + b - b) = a * t by ring, mul_comm Kb] at h
    exact le_of_mul_le_mul_left h (exp_pos _)
  have tlim : ∀ j, 0 ≤ j → j < 1 → Tendsto (fun t => Dx j φ (exp t) / exp t) atBot (𝓝 (m j)) := fun j j0 j1 =>
    (Dx_lim Sφ hs l0 j0 j1).1.comp tendsto_exp_atBot_nhdsGT
  have limP : Tendsto (fun t => exp (-((1 - b) * t)) * Pp a b ν t) atBot (𝓝 (m a)) := by
    refine (tlim a a0.le a1).congr fun t => ?_
    rw [ePa, div_eq_inv_mul, ← exp_neg, ← mul_assoc, ← exp_add]; ring_nf
  have limQ : Tendsto (fun t => exp (-((1 - a) * t)) * Qp a b ν t) atBot (𝓝 (m b)) := by
    refine (tlim b hb.le b1).congr fun t => ?_
    rw [eQb, div_eq_inv_mul, ← exp_neg, ← mul_assoc, ← exp_add]; ring_nf
  have cP : Continuous (Pp a b ν) := continuous_iff_continuousAt.2 fun t => (PQd t).1.continuousAt
  have lP : ∃ c > 0, ∀ t, 0 ≤ t → c ≤ Pp a b ν t := by
    obtain ⟨c, hc'⟩ := Smol1.left_limit Kc Kh
    have c0 : 0 < c (a, b) := by
      obtain ⟨_, _, h⟩ := hc' 1 one_pos
      exact (h (a, b) rfl).1
    obtain ⟨x₀, x00, h⟩ := hc' (c (a, b) / 2) (half_pos c0)
    have ae := (h (a, b) rfl).2 φ p
    set t₂ := max 0 (log (4 / x₀)) with ht₂
    set c' := (1 - exp (-1)) * (c (a, b) / 2) * 2 ^ (-1 - b) with hc''
    have e1 : 0 < 1 - exp (-1) := by
      have : exp (-1) < 1 := exp_lt_one_iff.2 (by norm_num)
      linarith
    have c'0 : 0 < c' := mul_pos (mul_pos e1 (half_pos c0)) (rpow_pos_of_pos two_pos _)
    have large : ∀ t, t₂ ≤ t → c' ≤ Pp a b ν t := by
      intro t ht
      set s := exp t with hs'
      have s0 : 0 < s := exp_pos t
      have sx : 4 / x₀ ≤ s := by
        rw [← exp_log (div_pos four_pos x00)]; exact exp_le_exp.2 ((le_max_right _ _).trans ht)
      have small : 2 / s < x₀ := by
        rw [div_lt_iff₀ s0]
        have := (div_le_iff₀ x00).1 sx
        linarith
      have s1 : 1 / s ≤ 2 / s := by
        exact div_le_div_of_nonneg_right one_le_two s0.le
      have sub : Ioo (1 / s) (2 / s) ⊆ Ioi 0 := fun x hx => (one_div_pos.2 s0).trans hx.1
      have sub2 : Ioo (1 / s) (2 / s) ⊆ Ioo 0 x₀ := fun x hx =>
        ⟨(one_div_pos.2 s0).trans hx.1, hx.2.trans small⟩
      have I := (hKa s s0).1
      have nn : 0 ≤ᵐ[volume.restrict (Ioi 0)] fun x => (1 - exp (-(s * x))) * (x ^ a * φ x) :=
        (ae_restrict_mem measurableSet_Ioi).mono fun x (x0 : 0 < x) => by
          have : exp (-(s * x)) ≤ 1 := exp_le_one_iff.2 (by nlinarith [mul_pos s0 x0])
          exact mul_nonneg (by linarith) (mul_nonneg (rpow_pos_of_pos x0 _).le (p.nn x))
      set k := (1 - exp (-1)) * (c (a, b) / 2) * (2 / s) ^ (-1 - b) with hk
      have low : ∫ x in Ioo (1 / s) (2 / s), k ≤ ∫ x in Ioo (1 / s) (2 / s), (1 - exp (-(s * x))) * (x ^ a * φ x) := by
        refine integral_mono_ae (integrableOn_const (by simp)) (I.mono_set sub) ?_
        filter_upwards [ae_restrict_of_ae_restrict_of_subset sub2 ae, ae_restrict_mem measurableSet_Ioo] with x hx hx'
        have x0 : 0 < x := sub hx'
        have h1x : 1 ≤ s * x := by
          have h := (div_lt_iff₀ s0).1 hx'.1
          linarith
        have g : 1 - exp (-1) ≤ 1 - exp (-(s * x)) := by
          have := exp_le_exp.2 (neg_le_neg h1x)
          linarith
        have h2 : c (a, b) / 2 ≤ x ^ (1 + a + b) * φ x := by
          have := (abs_lt.1 hx).1
          linarith
        have h3 : (2 / s) ^ (-1 - b) ≤ x ^ (-1 - b) := rpow_le_rpow_of_nonpos x0 hx'.2.le (by linarith)
        have e : x ^ a * φ x = x ^ (-1 - b) * (x ^ (1 + a + b) * φ x) := by
          rw [← mul_assoc, ← rpow_add x0]; ring_nf
        rw [e, hk, mul_assoc]
        refine mul_le_mul g ?_ (mul_nonneg (half_pos c0).le (rpow_pos_of_pos (div_pos two_pos s0) _).le)
          (e1.le.trans g)
        rw [mul_comm]
        exact mul_le_mul h3 h2 (half_pos c0).le (rpow_pos_of_pos x0 _).le
      have up : ∫ x in Ioo (1 / s) (2 / s), (1 - exp (-(s * x))) * (x ^ a * φ x) ≤ Dx a φ s :=
        setIntegral_mono_set I nn (HasSubset.Subset.eventuallyLE sub)
      rw [setIntegral_const, Real.volume_real_Ioo_of_le s1, smul_eq_mul] at low
      have h := low.trans up
      rw [hs', ePa] at h
      rw [← hs'] at h
      have e : (2 / s - 1 / s) * k = s ^ b * c' := by
        rw [hk, hc'', div_rpow two_pos.le s0.le]
        have e2 : s ^ (-1 - b) = (s ^ b)⁻¹ * s⁻¹ := by
          rw [show -1 - b = -b + -1 by ring, rpow_add s0, rpow_neg s0.le, rpow_neg_one]
        have := (rpow_pos_of_pos s0 b).ne'
        have := s0.ne'
        rw [e2]; field_simp; ring
      have e3 : exp (b * t) = s ^ b := by rw [hs', ← exp_mul, mul_comm]
      rw [e, e3] at h
      exact le_of_mul_le_mul_left h (rpow_pos_of_pos s0 _)
    obtain ⟨t₃, ht₃, hmin⟩ := (isCompact_Icc (a := (0:ℝ)) (b := t₂)).exists_isMinOn
      (nonempty_Icc.2 (le_max_left _ _)) cP.continuousOn
    refine ⟨min c' (Pp a b ν t₃), lt_min c'0 (ad t₃).P0, fun t t0 => ?_⟩
    rcases le_total t t₂ with h | h
    · exact (min_le_right _ _).trans (hmin ⟨t0, h⟩)
    · exact (min_le_left _ _).trans (large t h)
  obtain ⟨c, c0, lP⟩ := lP
  obtain ⟨K, K0, hK⟩ := quadp
  obtain ⟨K3, K30, hK3⟩ := cub
  set Cm := max (max Ka Kb) (max K K3) with hCm
  have h1m : Ka ≤ Cm := (le_max_left _ _).trans (le_max_left _ _)
  have h2m : Kb ≤ Cm := (le_max_right _ _).trans (le_max_left _ _)
  have h3m : K ≤ Cm := (le_max_left _ _).trans (le_max_right _ _)
  have h4m : K3 ≤ Cm := (le_max_right _ _).trans (le_max_right _ _)
  have cT : Continuous T := by
    have c : Continuous fun t => Fp (exp t) :=
      (cFx ξ Sξ).sub (continuous_const.mul ((continuous_const.mul (cFx φ Sφ)).sub cHx))
    exact (show Continuous fun t : ℝ => exp (-((1 + b) * t)) by fun_prop).mul c
  have bT2 : ∀ t, |T t| ≤ Cm * exp (-(1 - a) * t) := fun t => by
    have h := (hK _ (exp_pos t)).1
    rw [← exp_mul] at h
    simp only [hT, hBT]
    rw [abs_mul, abs_of_pos (exp_pos _)]
    refine (mul_le_mul_of_nonneg_left (h.trans (mul_le_mul_of_nonneg_right h3m (exp_pos _).le))
      (exp_pos _).le).trans (le_of_eq ?_)
    rw [mul_left_comm, ← exp_add]; ring_nf
  have bT1 : ∀ t, |T t| ≤ Cm * exp ((2 - b) * t) := fun t => by
    rcases le_total t 0 with ht | ht
    · have h := hK3 _ (exp_pos t)
      rw [← exp_nat_mul] at h
      simp only [hT, hBT]
      rw [abs_mul, abs_of_pos (exp_pos _)]
      refine (mul_le_mul_of_nonneg_left (h.trans (mul_le_mul_of_nonneg_right h4m (exp_pos _).le))
        (exp_pos _).le).trans (le_of_eq ?_)
      rw [mul_left_comm, ← exp_add]; push_cast; ring_nf
    · refine (bT2 t).trans (mul_le_mul_of_nonneg_left (exp_le_exp.2 (mul_le_mul_of_nonneg_right (by linarith) ht))
        (K0.trans h3m))
  have T0 : ∀ t, T t = 0 :=
    core (a := a) (b := b) (c := c) (C := Cm) (p₀ := m a) (q₀ := m b) (P := Pp a b ν) (Q := Qp a b ν)
      (u := sl a ν) (w := sl b ν) (v := v) (T := T) (t₀ := t₀) (h₁ := h₁) hb hab hs hn th h1
      (fun t => (ad t).P0) (fun t => (ad t).Q0) (fun t => (ad t).w0) (fun t => (ad t).wu) (fun t => (ad t).u1)
      (fun t => (PQd t).1) (fun t => (PQd t).2.1) (fun t => (bP t).trans h1m) (fun t => (bQ t).trans h2m)
      c0 lP (m0 a a0.le a1) (m0 b hb.le b1) limP limQ mv bv lv cT bT1 bT2 eqn D0 sign J0
  -- conclusion
  have Fp0 : ∀ s, 0 < s → Fp s = 0 := fun s s0 => by
    have h := T0 (log s)
    simp only [hT, hBT, exp_log s0] at h
    exact (mul_eq_zero.1 h).resolve_left (exp_pos _).ne'
  have Dp0 : ∀ j, 0 < j → j < 1 → ∀ s, 0 < s → Dp j s = 0 := by
    intro j j0 j1 s s0
    have h := recT j j0 j1 (log s)
    have e : BT j = fun u => (0:ℝ) * BT j u := by
      funext u; simp only [hBT]; rw [Fp0 _ (exp_pos u)]; ring
    rw [e, Rec_smul, zero_mul, exp_log s0] at h
    have G : Real.Gamma (2 - j) ≠ 0 := (Real.Gamma_pos_of_pos (by linarith)).ne'
    rcases div_eq_zero_iff.1 ((mul_eq_zero.1 h).resolve_left G) with h' | h'
    · exact h'
    · exact absurd h' s0.ne'
  have mom_eq : ∀ j, 0 < j → j < 1 → ∫ x in Ioi 0, x ^ (1 + j) * ξ x = lam * ((a + b - j - 1) * m j) := by
    intro j j0 j1
    have t1 := (Dx_lim Sξ hs l0 j0.le j1).1
    have t2 := (Dx_lim Sφ hs l0 j0.le j1).1
    have t3 := Ed_lim Sφ hs l0 j0.le j1
    have t := t1.sub (((t2.const_mul (a + b - j)).sub t3).const_mul lam)
    have t0 : Tendsto (fun _ : ℝ => (0:ℝ)) (𝓝[>] 0) (𝓝 ((∫ x in Ioi 0, x ^ (1 + j) * ξ x)
        - lam * ((a + b - j) * m j - m j))) := by
      refine t.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with s (s0 : 0 < s)
      have h := Dp0 j j0 j1 s s0
      simp only [hDp] at h
      have e : Dx j ξ s / s - lam * ((a + b - j) * (Dx j φ s / s) - Ed j φ s)
          = (Dx j ξ s - lam * ((a + b - j) * Dx j φ s - s * Ed j φ s)) / s := by
        have := s0.ne'; field_simp
      rw [e, h, zero_div]
    have h := tendsto_nhds_unique tendsto_const_nhds t0
    linear_combination -h
  have lam0 : lam = 0 := by
    set j : ℕ → ℝ := fun n => 1 / (n + 2) with hj
    have j0 : ∀ n, 0 < j n := fun n => by simp only [hj]; positivity
    have j1 : ∀ n, j n < 1 := fun n => by
      simp only [hj]; rw [div_lt_one (by positivity)]; linarith [n.cast_nonneg (α := ℝ)]
    have tj : Tendsto j atTop (𝓝 0) := by
      have h := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp (tendsto_add_atTop_nat 1)
      refine h.congr fun n => ?_
      simp only [hj, Function.comp_apply]; push_cast; ring
    have lim : ∀ η : ℝ → ℝ, Small a b η →
        Tendsto (fun n => ∫ x in Ioi 0, x ^ (1 + j n) * η x) atTop (𝓝 (∫ x in Ioi 0, x ^ (1:ℝ) * η x)) := by
      intro η hη
      have i1 := small_mom hη (p := 1) (by linarith) (by linarith)
      have i2 := small_mom hη (p := 2) (by linarith) (by linarith)
      refine tendsto_integral_of_dominated_convergence (fun x => ‖x ^ (1:ℝ) * η x‖ + ‖x ^ (2:ℝ) * η x‖)
        (fun n => ((measurable_id.pow_const _).mul hη.1).aestronglyMeasurable) (i1.norm.add i2.norm)
        (fun n => ?_) ?_
      · filter_upwards [ae_restrict_mem measurableSet_Ioi] with x (x0 : 0 < x)
        have h : x ^ (1 + j n) ≤ x ^ (1:ℝ) + x ^ (2:ℝ) := by
          rcases le_total x 1 with c | c
          · exact (rpow_le_rpow_of_exponent_ge x0 c (by linarith [j0 n])).trans
              (le_add_of_nonneg_right (rpow_pos_of_pos x0 _).le)
          · exact (rpow_le_rpow_of_exponent_le c (by linarith [j1 n])).trans
              (le_add_of_nonneg_left (rpow_pos_of_pos x0 _).le)
        rw [norm_mul, norm_mul, norm_mul, Real.norm_of_nonneg (rpow_pos_of_pos x0 _).le,
          Real.norm_of_nonneg (rpow_pos_of_pos x0 _).le, Real.norm_of_nonneg (rpow_pos_of_pos x0 _).le, ← add_mul]
        exact mul_le_mul_of_nonneg_right h (norm_nonneg _)
      · filter_upwards [ae_restrict_mem measurableSet_Ioi] with x (x0 : 0 < x)
        have t : Tendsto (fun n => 1 + j n) atTop (𝓝 1) := by
          have h := tj.const_add 1
          rwa [add_zero] at h
        exact (((continuous_const_rpow x0.ne').tendsto 1).comp t).mul_const _
    have zz : ∫ x in Ioi 0, x ^ (1:ℝ) * ξ x = 0 := by
      simpa only [rpow_one] using z
    have L := lim ξ Sξ
    rw [zz] at L
    have R : Tendsto (fun n => lam * ((a + b - j n - 1) * m (j n))) atTop
        (𝓝 (lam * ((a + b - 0 - 1) * ∫ x in Ioi 0, x ^ (1:ℝ) * φ x))) :=
      (((tj.const_sub (a + b)).sub_const 1).mul (lim φ Sφ)).const_mul lam
    have h := tendsto_nhds_unique (L.congr fun n => mom_eq _ (j0 n) (j1 n)) R
    rw [mass] at h
    have h' : lam * (a + b - 1) = 0 := by linear_combination -h
    exact (mul_eq_zero.1 h').resolve_right (by intro c; linarith)
  refine vanish (q := 1 / 2) Sξ.1 (small_mom Sξ (by linarith) (by linarith))
    (fun s s0 => (Dx_int Sξ hs l0 (by norm_num) (by norm_num) s0).1) fun s s0 => ?_
  have h := Dp0 (1 / 2) (by norm_num) (by norm_num) s s0
  simp only [hDp, lam0, zero_mul, sub_zero] at h
  exact h
end
end Smol1
