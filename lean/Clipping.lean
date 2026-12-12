import Unclosed
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import Mathlib.MeasureTheory.SpecificCodomains.Pi

noncomputable section
open scoped Classical Topology
open Filter MeasureTheory
namespace Fibre

open scoped ENNReal

variable {Ω I J : Type*} [MeasurableSpace Ω]

/-- A finite set carries the whole probability. -/
def Atomic (μ : Measure Ω) : Prop :=
  ∃ t : Set Ω, t.Finite ∧ μ tᶜ = 0

def Thin (μ : Measure Ω) : Prop :=
  ∃ t : Set Ω, t.Countable ∧ μ tᶜ = 0

/-- Means of nonnegative real observables. -/
def Exact (F : Ω → J → ℝ) (a : J → ℝ) (μ : Measure Ω) : Prop :=
  ∀ j, (∫⁻ ω, ENNReal.ofReal (F ω j) ∂μ) = ENNReal.ofReal (a j)

/-- Every point of a convex hull is precisely implemented by a finite law. -/
theorem atomic_hull [MeasurableSingletonClass Ω] {F : Ω → J → ℝ} (hm : ∀ j, Measurable fun ω => F ω j)
    (hp : ∀ ω j, 0 ≤ F ω j) {a : J → ℝ} (ha : a ∈ convexHull ℝ (Set.range F)) :
    (∀ j, 0 ≤ a j) ∧ ∃ μ : Measure Ω, IsProbabilityMeasure μ ∧ Atomic μ ∧ Exact F a μ := by
  let K := {x : J → ℝ | (∀ j, 0 ≤ x j) ∧
    ∃ μ : Measure Ω, IsProbabilityMeasure μ ∧ Atomic μ ∧ Exact F x μ}
  have hs : Set.range F ⊆ K := by
    rintro _ ⟨ω, rfl⟩
    refine ⟨hp ω, Measure.dirac ω, inferInstance, ⟨{ω}, Set.finite_singleton _, ?_⟩,
      fun j => lintegral_dirac' ω (hm j).ennreal_ofReal⟩
    simp
  have hc : Convex ℝ K := by
    rintro x ⟨hx, μ, p, ⟨U, fu, hu⟩, ex⟩ y ⟨hy, ν, q, ⟨V, fv, hv⟩, ey⟩ s t h k w
    refine ⟨fun j => add_nonneg (mul_nonneg h (hx j)) (mul_nonneg k (hy j)),
      ENNReal.ofReal s • μ + ENNReal.ofReal t • ν, ⟨?_⟩, ⟨U ∪ V, fu.union fv, ?_⟩, ?_⟩
    · simp [Measure.add_apply, Measure.smul_apply, ← ENNReal.ofReal_add h k, w]
    · have hm0 : μ (U ∪ V)ᶜ = 0 :=
        measure_mono_null (Set.compl_subset_compl.mpr Set.subset_union_left) hu
      have hn0 : ν (U ∪ V)ᶜ = 0 :=
        measure_mono_null (Set.compl_subset_compl.mpr Set.subset_union_right) hv
      rw [Measure.add_apply, Measure.smul_apply, Measure.smul_apply, hm0, hn0, smul_zero, smul_zero, add_zero]
    · intro j
      rw [lintegral_add_measure, lintegral_smul_measure, lintegral_smul_measure, ex j, ey j]
      change _ = ENNReal.ofReal (s * x j + t * y j)
      rw [ENNReal.ofReal_add (mul_nonneg h (hx j)) (mul_nonneg k (hy j)),
        ENNReal.ofReal_mul h, ENNReal.ofReal_mul k]
      rfl
  exact convexHull_min hs hc ha

/-- Clipping a possibly infinite nonnegative payoff to an integer cap. -/
def clip (g : Ω → ℝ≥0∞) (n : ℕ) (ω : Ω) : ℝ := (g ω ⊓ n).toReal

theorem clip_measure {g : Ω → ℝ≥0∞} (hg : Measurable g) (n : ℕ) :
    Measurable (clip g n) := (hg.inf measurable_const).ennreal_toReal

omit [MeasurableSpace Ω] in
theorem clip_eq (g : Ω → ℝ≥0∞) (n : ℕ) (ω : Ω) :
    ENNReal.ofReal (clip g n ω) = g ω ⊓ n :=
  ENNReal.ofReal_toReal (ne_of_lt (lt_of_le_of_lt inf_le_right (ENNReal.natCast_lt_top n)))

theorem clip_int {g : Ω → ℝ≥0∞} (hg : Measurable g) (n : ℕ) (μ : Measure Ω)
    [IsFiniteMeasure μ] : Integrable (clip g n) μ := by
  refine Integrable.of_bound (clip_measure hg n).aestronglyMeasurable n (Eventually.of_forall ?_)
  intro ω
  rw [Real.norm_of_nonneg (show 0 ≤ clip g n ω from ENNReal.toReal_nonneg)]
  simpa [clip] using ENNReal.toReal_mono (ENNReal.natCast_ne_top n)
    (show g ω ⊓ (n : ℝ≥0∞) ≤ n from inf_le_right)

/-- One large finite clipped average, without assuming finiteness of the original one. -/
theorem clip_high {g : Ω → ℝ≥0∞} (hg : Measurable g) {μ : Measure Ω}
    (ht : (∫⁻ ω, g ω ∂μ) = ∞) (M : ℝ) :
    ∃ n : ℕ, ENNReal.ofReal M < ∫⁻ ω, ENNReal.ofReal (clip g n ω) ∂μ := by
  let h := fun n : ℕ => fun ω => g ω ⊓ (n : ℝ≥0∞)
  have he : (∫⁻ ω, ⨆ n, h n ω ∂μ) = ⊤ := by
    simp only [h, ← inf_iSup_eq, ENNReal.iSup_natCast, inf_top_eq, ht]
  rw [lintegral_iSup (f := h) (fun _ => hg.inf measurable_const)
    (fun _ _ l ω => inf_le_inf_left _ (Nat.cast_le.mpr l))] at he
  have hl : ENNReal.ofReal M < ⨆ n, ∫⁻ ω, h n ω ∂μ := he.symm ▸ ENNReal.ofReal_lt_top
  obtain ⟨n, hn⟩ := lt_iSup_iff.mp hl
  exact ⟨n, by simpa only [clip_eq] using hn⟩

end Fibre
end

#print axioms Fibre.atomic_hull
#print axioms Fibre.clip_high
