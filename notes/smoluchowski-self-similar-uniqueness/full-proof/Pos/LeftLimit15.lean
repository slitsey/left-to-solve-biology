import Pos.LeftLimit14
import Pos.Input2
/-! The product identity (CONTINUATION-SHORT 2), from the product law of Part III. -/
open MeasureTheory Set Filter Topology Real Bio.smoluchowski_self_similar_uniqueness
namespace Smol1
noncomputable section

def G0 (y : ℝ) : ℝ := 1 - exp (-y)
/-- the transform with profile `g`, in log size -/
def kg (i : ℝ) (g : ℝ → ℝ) (u : ℝ) : ℝ := exp (-(i * u)) * g (exp u)

lemma kg_ker {g : ℝ → ℝ} {i : ℝ} (m : ℕ) (cg : Continuous g) (i0 : 0 < i) (im : i < m)
    (h : ∀ y, 0 < y → 0 ≤ g y ∧ g y ≤ 1 ∧ g y ≤ y ^ m) (g1 : g 1 ≠ 0) : Continuous (kg i g) ∧ Ker (kg i g) := by
  have c : Continuous (kg i g) := by unfold kg; fun_prop
  have p0 : 0 < min i (m - i) := lt_min i0 (sub_pos.2 im)
  have nn : ∀ u, 0 ≤ kg i g u := fun u => mul_nonneg (exp_pos _).le (h _ (exp_pos u)).1
  have le : ∀ u, kg i g u ≤ exp (-(min i (m - i) * |u|)) := fun u => by
    obtain ⟨_, h1, h2⟩ := h _ (exp_pos u)
    rcases le_total 0 u with c | c
    · refine (mul_le_of_le_one_right (exp_pos _).le h1).trans (exp_le_exp.2 ?_)
      rw [abs_of_nonneg c]; exact neg_le_neg (mul_le_mul_of_nonneg_right (min_le_left _ _) c)
    · refine (mul_le_mul_of_nonneg_left h2 (exp_pos _).le).trans ?_
      rw [← exp_nat_mul, ← exp_add, abs_of_nonpos c]
      refine exp_le_exp.2 ?_
      nlinarith only [mul_le_mul_of_nonneg_right (min_le_right i (m - i)) (neg_nonneg.2 c)]
  refine ⟨c, .of p0 c.measurable nn le (integral_pos_of_integrable_nonneg_nonzero (x := 0) c
    ((exp_abs_int p0).1.mono' c.aestronglyMeasurable (ae_of_all _ fun u => ?_)) nn ?_)⟩
  · rw [Real.norm_of_nonneg (nn u)]; exact le u
  · simpa [kg] using g1

lemma kP {i : ℝ} (i0 : 0 < i) (i1 : i < 1) : Continuous (kg i G0) ∧ Ker (kg i G0) := by
  refine kg_ker 1 (by unfold G0; fun_prop) i0 (by simpa using i1) (fun y y0 => ?_) ?_
  · unfold G0
    exact ⟨sub_nonneg.2 (exp_le_one_iff.2 (neg_nonpos.2 y0.le)), by linarith only [exp_pos (-y)],
      by linarith only [add_one_le_exp (-y), pow_one y]⟩
  · exact (sub_pos.2 (exp_lt_one_iff.2 (by norm_num))).ne'

lemma kZ {i : ℝ} (i0 : 0 < i) (i1 : i < 2) : Continuous (kg i Jf) ∧ Ker (kg i Jf) := by
  refine kg_ker 2 (by unfold Jf; fun_prop) i0 (by simpa using i1)
    (fun y y0 => ⟨Jf_nn y0.le, (Jf_le y0.le).1, (Jf_le y0.le).2⟩) ?_
  have h := exp_one_gt_d9
  have e : exp (-1) * exp 1 = 1 := by rw [← exp_add]; norm_num
  unfold Jf
  nlinarith only [h, e, exp_pos (-1)]

/-- the profile with log-density `f` -/
def Lph (q : ℝ × ℝ) (f : ℝ → ℝ) (x : ℝ) : ℝ := Lc q * f (log x) * |x| ^ (-1 - (q.1 + q.2))

/-- transforms of the profile are averages of `f` -/
lemma Lph_tr (q : ℝ × ℝ) (f g : ℝ → ℝ) (v : ℝ) {i j : ℝ} (ij : i + j = q.1 + q.2) :
    (Integrable (fun u => kg i g u * f (v + u)) → IntegrableOn (fun x => g (exp (-v) * x) * x ^ j * Lph q f x) (Ioi 0)) ∧
    ∫ x in Ioi 0, g (exp (-v) * x) * x ^ j * Lph q f x = Lc q * exp (-(i * v)) * ∫ u, kg i g u * f (v + u) := by
  have im : (fun u => exp (u + v)) '' univ = Ioi 0 := by
    ext x; simp only [image_univ, mem_range, mem_Ioi]
    exact ⟨fun ⟨u, h⟩ => h ▸ exp_pos _, fun h => ⟨log x - v, by rw [sub_add_cancel, exp_log h]⟩⟩
  have d : ∀ u ∈ univ, HasDerivWithinAt (fun u => exp (u + v)) (exp (u + v)) univ u := fun u _ =>
    (((hasDerivAt_id' u).add_const v).exp.congr_deriv (mul_one _)).hasDerivWithinAt
  have inj : InjOn (fun u => exp (u + v)) univ := fun x _ y _ h => by simpa using h
  have e : ∀ u, |exp (u + v)| • (g (exp (-v) * exp (u + v)) * exp (u + v) ^ j * Lph q f (exp (u + v)))
      = Lc q * exp (-(i * v)) * (kg i g u * f (v + u)) := fun u => by
    have e1 : exp (-v) * exp (u + v) = exp u := by rw [← exp_add]; ring_nf
    have e2 : exp (u + v) * (exp (u + v) ^ j * exp (u + v) ^ (-1 - (q.1 + q.2))) = exp (-(i * v)) * exp (-(i * u)) := by
      rw [← exp_mul, ← exp_mul, ← exp_add, ← exp_add, ← exp_add, ← ij]; ring_nf
    rw [e1, Lph, log_exp, abs_exp, smul_eq_mul, kg, add_comm v u]
    linear_combination (Lc q * g (exp u) * f (u + v)) * e2
  rw [← im]
  refine ⟨fun h => (integrableOn_image_iff_integrableOn_abs_deriv_smul .univ d inj _).2 ?_, ?_⟩
  · rw [integrableOn_univ]; exact (h.const_mul _).congr (ae_of_all _ fun u => (e u).symm)
  · rw [integral_image_eq_integral_abs_deriv_smul .univ d inj, setIntegral_univ, ← integral_const_mul]
    exact integral_congr_ae (ae_of_all _ e)

/-- the profile solves the flux equation: it is its own tangent, counted with weight `1/2` -/
lemma LSol.lin {q : ℝ × ℝ} {f : ℝ → ℝ} {δ : ℝ} {C : NNReal} (s : LSol q f δ C) :
    Lin q.1 q.2 (fun x => Lph q f x / 2) (Lph q f) := by
  refine ae_restrict_of_forall_mem measurableSet_Ioi fun x (x0 : 0 < x) => ?_
  have r : (∫ p in LD x, p.1 * kernel q.1 q.2 p.1 p.2 * (Lph q f p.1 * (Lph q f p.2 / 2) + Lph q f p.1 / 2 * Lph q f p.2))
      = Lc q ^ 2 * ∫ p in LD x, Lwt q p * (f (log p.1) * f (log p.2)) := by
    rw [← integral_const_mul]
    refine setIntegral_congr_fun (ll_LD_meas x) fun p hp => ?_
    have p1 : 0 < p.1 := hp.1
    have p2 : 0 < p.2 := by linarith only [hp.2.1, hp.2.2]
    have T : ∀ {y i j : ℝ}, 0 < y → i + j = q.1 + q.2 → y ^ (-1 - j) = y ^ i * y ^ (-1 - (q.1 + q.2)) := fun y0 e => by
      rw [← rpow_add y0, ← e]; ring_nf
    have T1 : ∀ {y i j : ℝ}, 0 < y → i + j = q.1 + q.2 → y ^ (-j) = y * (y ^ i * y ^ (-1 - (q.1 + q.2))) := fun y0 e => by
      rw [← T y0 e, mul_comm, ← rpow_add_one y0.ne']; ring_nf
    simp only [kernel, Lph, abs_of_pos p1, abs_of_pos p2, Lwt]
    rw [T p2 (add_comm q.2 q.1), T p2 (Eq.refl (q.1 + q.2)), T1 p1 (add_comm q.2 q.1), T1 p1 (Eq.refl (q.1 + q.2))]
    ring
  have e : x ^ 2 * x ^ (-1 - (q.1 + q.2)) * x ^ (q.1 + q.2 - 1) = 1 := by
    rw [← rpow_natCast, ← rpow_add x0, ← rpow_add x0, show ((2:ℕ):ℝ) + (-1 - (q.1 + q.2)) + (q.1 + q.2 - 1) = 0 by
      push_cast; ring, rpow_zero]
  refine Eq.trans ?_ r.symm
  rw [Lph, s.scale x0, abs_of_pos x0]
  linear_combination (Lc q ^ 2 * ∫ p in LD x, Lwt q p * (f (log p.1) * f (log p.2))) * e

/-- the product identity -/
lemma LSol.product {q : ℝ × ℝ} {f : ℝ → ℝ} {δ : ℝ} {C : NNReal} (s : LSol q f δ C) (v : ℝ) :
    Lc q * (∫ u, kg q.2 G0 u * f (v + u)) * (∫ u, kg q.1 G0 u * f (v + u)) = ∫ u, kg (q.1 + q.2) Jf u * f (v + u) := by
  obtain ⟨b0, ba, hl⟩ := s.h
  have c0 := Lc_pos s.h
  have m : Measurable (Lph q f) := by have := s.cont.measurable; unfold Lph; fun_prop
  have nn : ∀ x, 0 ≤ Lph q f x / 2 := fun x =>
    div_nonneg (mul_nonneg (mul_nonneg c0.le (s.pos _).le) (rpow_nonneg (abs_nonneg x) _)) zero_le_two
  have k : ∀ i j, i + j = q.1 + q.2 → 0 < i → i < 1 →
      IntegrableOn (fun x => (1 - exp (-(exp (-v) * x))) * x ^ j * Lph q f x) (Ioi 0) ∧
      ∫ x in Ioi 0, (1 - exp (-(exp (-v) * x))) * x ^ j * Lph q f x = Lc q * exp (-(i * v)) * ∫ u, kg i G0 u * f (v + u) :=
    fun i j e i0 i1 => ⟨(Lph_tr q f G0 v e).1 (Av_int (kP i0 i1).2 s.cont s.abs v), (Lph_tr q f G0 v e).2⟩
  have A := k q.2 q.1 (add_comm _ _) b0 (by linarith)
  have B := k q.1 q.2 rfl (b0.trans_le ba) (by linarith)
  have P := prodlaw (exp_pos (-v)) (m.div_const 2) nn m s.lin ((A.1.div_const 2).congr (ae_of_all _ fun _ => mul_div_assoc _ _ _))
    ((B.1.div_const 2).congr (ae_of_all _ fun _ => mul_div_assoc _ _ _)) A.1 B.1
  have Z := (Lph_tr q f Jf v (add_zero (q.1 + q.2))).2
  simp only [rpow_zero, mul_one] at Z
  simp only [← mul_div_assoc, integral_div] at P
  rw [Z, A.2, B.2, add_mul q.1 q.2 v, neg_add, exp_add] at P
  have ne : Lc q * (exp (-(q.1 * v)) * exp (-(q.2 * v))) ≠ 0 := by have := c0.ne'; positivity
  exact mul_left_cancel₀ ne (by linear_combination -P)

end
end Smol1
