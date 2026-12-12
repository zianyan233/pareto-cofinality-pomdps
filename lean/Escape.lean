import Radial
import Series

noncomputable section
open scoped Classical Topology
open Filter MeasureTheory
namespace Fibre

open scoped ENNReal

variable {Ω I J : Type*} [Fintype J]

/-- Once the finite profile fixes a face, one pure point at a time suffices.
Each prescribed infinite component may use a different sequence. -/
def Escape (F : Ω → J → ℝ) (G : I → Ω → ℝ≥0∞) (a : J → ℝ) : Prop :=
  a ∈ convexHull ℝ (Set.range F) ∧ ∀ i, ∀ M : ℝ, 0 < M →
    ∃ ω, Visible (convexHull ℝ (Set.range F)) a (F ω) ∧
      ENNReal.ofReal (M * cost a (F ω)) < G i ω

variable [MeasurableSpace Ω] {F : Ω → J → ℝ} {G : I → Ω → ℝ≥0∞} {a : J → ℝ}

/-- A bounded normalized score on the visible face would have finite integral. -/
theorem must_escape (hm : ∀ j, Measurable fun ω => F ω j)
    (hp : ∀ ω j, 0 ≤ F ω j) (ha : ∀ j, 0 ≤ a j)
    {μ : Measure Ω} (h : Realizes F G a μ) : Escape F G a := by
  obtain ⟨p, hex, htop⟩ := h
  have h1 := fun j => finite_moment (hm j) (hp · j) (ha j) (hex j)
  have hi : Integrable F μ := Integrable.of_eval fun j => (h1 j).1
  have he : (∫ ω, F ω ∂μ) = a := by
    ext j
    exact (eval_integral hi.eval j).trans (h1 j).2
  have hc := exact_hull hi (S := Set.range F) (Eventually.of_forall Set.mem_range_self)
  have hv := visible_ae hi
  rw [he] at hc hv
  refine ⟨hc, ?_⟩
  intro i M hM
  by_contra! hn
  have bound : Integrable (fun ω => M * cost a (F ω)) μ :=
    ((integrable_const (1:ℝ)).add ((integrable_const a).sub hi).norm).const_mul _
  have heq := ofReal_integral_eq_lintegral_ofReal bound
    (Eventually.of_forall fun _ => (mul_pos hM (cost_pos _ _)).le)
  have he' : (∫⁻ ω, G i ω ∂μ) ≤ ENNReal.ofReal (∫ ω, M * cost a (F ω) ∂μ) := by
    rw [heq]
    exact lintegral_mono_ae (hv.mono fun ω hω => hn ω hω)
  exact ENNReal.ofReal_ne_top (top_unique ((htop i).symm.le.trans he'))

def blend (t : ℝ) (μ ν : Measure Ω) : Measure Ω :=
  ENNReal.ofReal t • μ + ENNReal.ofReal (1-t) • ν

theorem blend_sum (t : ℝ) (μ ν : Measure Ω) (g : Ω → ℝ≥0∞) :
    (∫⁻ ω, g ω ∂blend t μ ν) =
      ENNReal.ofReal t * (∫⁻ ω, g ω ∂μ) + ENNReal.ofReal (1-t) * (∫⁻ ω, g ω ∂ν) := by
  simp only [blend, lintegral_add_measure, lintegral_smul_measure, smul_eq_mul]

omit [Fintype J] in
theorem blend_exact {x y : J → ℝ} (hx : ∀ j, 0 ≤ x j) (hy : ∀ j, 0 ≤ y j)
    {μ ν : Measure Ω} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (px : Exact F x μ) (py : Exact F y ν) {t : ℝ} (tp : 0 ≤ t) (tu : t ≤ 1) :
    IsProbabilityMeasure (blend t μ ν) ∧ Exact F (t • x + (1-t) • y) (blend t μ ν) := by
  have tr := sub_nonneg.mpr tu
  refine ⟨⟨?_⟩, fun j => ?_⟩
  · simp [blend, Measure.add_apply, Measure.smul_apply, ← ENNReal.ofReal_add tp tr]
  · rw [blend_sum, px j, py j]
    change _ = ENNReal.ofReal (t * x j + (1-t) * y j)
    rw [ENNReal.ofReal_add (mul_nonneg tp (hx j)) (mul_nonneg tr (hy j)),
      ENNReal.ofReal_mul tp, ENNReal.ofReal_mul tr]

variable [MeasurableSingletonClass Ω]

theorem large_one (hm : ∀ j, Measurable fun ω => F ω j)
    (hp : ∀ ω j, 0 ≤ F ω j) (h : Escape F G a) (i : I) (M : ℝ) (m : 0 < M) :
    ∃ μ : Measure Ω, IsProbabilityMeasure μ ∧ Exact F a μ ∧
      ENNReal.ofReal M ≤ ∫⁻ ω, G i ω ∂μ := by
  obtain ⟨c, cp, hcost⟩ := can_spend (convex_convexHull ℝ _) h.1
  obtain ⟨ω, vis, high⟩ := h.2 i (M/c) (div_pos m cp)
  obtain ⟨t, tp, tu, ct, z, hz, hz'⟩ := hcost _ vis
  obtain ⟨pz, ν, p, _, ex⟩ := atomic_hull hm hp hz
  have e : Exact F (F ω) (Measure.dirac ω) := fun _ => lintegral_dirac _ _
  obtain ⟨prob, block⟩ := blend_exact (hp ω) pz e ex tp.le tu.le
  rw [hz'] at block
  refine ⟨_, prob, block, ?_⟩
  rw [blend_sum, lintegral_dirac]
  refine le_trans ?_ (le_add_right le_rfl)
  have hx : M ≤ t * (M/c * cost a (F ω)) := by
    calc
      M = M / c * c := (div_mul_cancel₀ M cp.ne').symm
      _ ≤ M / c * (t * cost a (F ω)) := mul_le_mul_of_nonneg_left ct (div_pos m cp).le
      _ = t * (M / c * cost a (F ω)) := by ring
  refine (ENNReal.ofReal_le_ofReal hx).trans ?_
  rw [ENNReal.ofReal_mul tp.le]
  exact mul_le_mul_right high.le _

theorem single_inf (hm : ∀ j, Measurable fun ω => F ω j)
    (hp : ∀ ω j, 0 ≤ F ω j) (h : Escape F G a) (i : I) :
    ∃ μ : Measure Ω, IsProbabilityMeasure μ ∧ Exact F a μ ∧ (∫⁻ ω, G i ω ∂μ) = ∞ := by
  choose ν p ex high using fun n : ℕ => large_one hm hp h i (2 ^ (n+1)) (by positivity)
  refine ⟨Measure.sum fun n => weight n • ν n, ⟨?_⟩, fun j => ?_, ?_⟩
  · simp [Measure.smul_apply, weights_sum]
  · rw [lintegral_sum_measure]
    simp only [lintegral_smul_measure, smul_eq_mul, fun n => ex n j,
      ENNReal.tsum_mul_right, weights_sum, one_mul]
  · rw [lintegral_sum_measure]
    simp only [lintegral_smul_measure, smul_eq_mul]
    exact weighted_blowup high

theorem escape_law [Fintype I] (hm : ∀ j, Measurable fun ω => F ω j)
    (hp : ∀ ω j, 0 ≤ F ω j) (h : Escape F G a) : ∃ μ : Measure Ω, Realizes F G a μ := by
  obtain ⟨ha, base, p0, _, e0⟩ := atomic_hull hm hp h.1
  have combine : ∀ T : Finset I, ∃ μ : Measure Ω, IsProbabilityMeasure μ ∧ Exact F a μ ∧
      ∀ i ∈ T, (∫⁻ ω, G i ω ∂μ) = ∞ := by
    intro T
    induction T using Finset.induction_on with
    | empty => exact ⟨base, p0, e0, by simp⟩
    | insert i T _ ih =>
      obtain ⟨μ, p, ex, high⟩ := single_inf hm hp h i
      obtain ⟨ν, q, ey, prev⟩ := ih
      obtain ⟨prob, block⟩ := blend_exact ha ha ex ey (t := 1/2) (by norm_num) (by norm_num)
      rw [← add_smul, add_sub_cancel, one_smul] at block
      refine ⟨_, prob, block, fun j hj => ?_⟩
      rw [blend_sum]
      rcases Finset.mem_insert.mp hj with rfl|ht
      · rw [high, ENNReal.mul_top (by positivity), top_add]
      · rw [prev j ht, ENNReal.mul_top (by norm_num), add_top]
  obtain ⟨μ, p, e, high⟩ := combine Finset.univ
  exact ⟨μ, p, e, fun i => high i (Finset.mem_univ i)⟩

end Fibre
end
#print axioms Fibre.must_escape
#print axioms Fibre.single_inf
#print axioms Fibre.escape_law
