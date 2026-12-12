import Series
import Mathlib.MeasureTheory.Integral.Lebesgue.Map

noncomputable section
open scoped Classical Topology
open Filter MeasureTheory
namespace Fibre

open scoped ENNReal

variable {Ω I J : Type*}

/-- Project to the pure points finite on the coordinates to be prescribed exactly. -/
def ground (U : J → Ω → ℝ≥0∞) : Set Ω := {ω | ∀ j, U j ω < ∞}

def first (U : J → Ω → ℝ≥0∞) (ω : ground U) (j : J) : ℝ := (U j ω).toReal

def last (U : J → Ω → ℝ≥0∞) (G : I → Ω → ℝ≥0∞) (i : I) (ω : ground U) := G i ω

/-- A formula entirely in the values of the pure maps. -/
def stratum (U : J → Ω → ℝ≥0∞) (G : I → Ω → ℝ≥0∞) : Set (J → ℝ) :=
  {a | (∀ j, 0 ≤ a j) ∧ FibreTest (first U) (last U G) a}

variable [MeasurableSpace Ω] {U : J → Ω → ℝ≥0∞} {G : I → Ω → ℝ≥0∞} {a : J → ℝ}

def Hits (U : J → Ω → ℝ≥0∞) (G : I → Ω → ℝ≥0∞) (a : J → ℝ)
    (μ : Measure Ω) : Prop := IsProbabilityMeasure μ ∧ (∀ j, 0 ≤ a j) ∧
  (∀ j, (∫⁻ ω, U j ω ∂μ) = ENNReal.ofReal (a j)) ∧
  ∀ i, (∫⁻ ω, G i ω ∂μ) = ∞

theorem restrict_law [Fintype J] (hu : ∀ j, Measurable (U j)) {μ : Measure Ω}
    (h : Hits U G a μ) : Realizes (first U) (last U G) a (μ.comap Subtype.val) := by
  obtain ⟨p, _, hfinite, hinf⟩ := h
  have main : ∀ᵐ ω ∂μ, ω ∈ ground U := by
    apply ae_all_iff.mpr
    intro j
    exact ae_lt_top (hu j) (by rw [hfinite j]; exact ENNReal.ofReal_ne_top)
  have measurable : MeasurableSet (ground U) := by
    unfold ground
    rw [Set.ofPred_forall]
    exact MeasurableSet.iInter fun j => measurableSet_lt (hu j) measurable_const
  have change : ∀ f : Ω → ℝ≥0∞,
      (∫⁻ ω : ground U, f ω ∂μ.comap Subtype.val) = ∫⁻ ω, f ω ∂μ := by
    intro f
    rw [lintegral_subtype_comap measurable, Measure.restrict_eq_self_of_ae_mem main]
  refine ⟨⟨?_⟩, fun j => ?_, fun i => (change (G i)).trans (hinf i)⟩
  · simpa using change (fun _ => 1)
  · have e : (fun ω : ground U => ENNReal.ofReal (first U ω j)) =
        fun ω : ground U => U j ω := funext fun ω => ENNReal.ofReal_toReal (ω.property j).ne
    rw [e, change, hfinite]

theorem lift_law (hu : ∀ j, Measurable (U j)) (hg : ∀ i, Measurable (G i))
    (ha : ∀ j, 0 ≤ a j) {μ : Measure (ground U)} (h : Realizes (first U) (last U G) a μ) :
    Hits U G a (μ.map Subtype.val) := by
  obtain ⟨p, hfinite, hinf⟩ := h
  refine ⟨Measure.isProbabilityMeasure_map measurable_subtype_coe.aemeasurable, ha,
    fun j => ?_, fun i => (lintegral_map (hg i) measurable_subtype_coe).trans (hinf i)⟩
  rw [lintegral_map (hu j) measurable_subtype_coe, ← hfinite j]
  exact lintegral_congr fun ω => (ENNReal.ofReal_toReal (ω.property j).ne).symm

theorem lift_thin {S : Set Ω} (hs : MeasurableSet S) {μ : Measure S} (h : Thin μ) :
    Thin (μ.map Subtype.val) := by
  obtain ⟨T, hc, ht⟩ := h
  refine ⟨Subtype.val '' T, hc.image _, ?_⟩
  rw [(MeasurableEmbedding.subtype_coe hs).map_apply]
  exact measure_mono_null (fun x hx hx' => hx ⟨x, hx', rfl⟩) ht

variable [MeasurableSingletonClass Ω]

theorem thin_law [Countable J] (hu : ∀ j, Measurable (U j)) (hg : ∀ i, Measurable (G i))
    (h : a ∈ stratum U G) : ∃ μ, Hits U G a μ ∧ Thin μ := by
  have measurable : MeasurableSet (ground U) := by
    unfold ground
    rw [Set.ofPred_forall]
    exact MeasurableSet.iInter fun j => measurableSet_lt (hu j) measurable_const
  obtain ⟨ν, hr, ht⟩ := sufficient (F := first U) (G := last U G)
    (fun j => ((hu j).comp measurable_subtype_coe).ennreal_toReal)
    (fun _ _ => ENNReal.toReal_nonneg) (fun i => (hg i).comp measurable_subtype_coe) h.2
  exact ⟨_, lift_law hu hg h.1 hr, lift_thin measurable ht⟩

theorem stratum_iff [Fintype I] [Fintype J] (hu : ∀ j, Measurable (U j))
    (hg : ∀ i, Measurable (G i)) : a ∈ stratum U G ↔ ∃ μ, Hits U G a μ := by
  constructor
  · intro h
    obtain ⟨μ, hr, _⟩ := thin_law hu hg h
    exact ⟨μ, hr⟩
  · rintro ⟨μ, h⟩
    exact ⟨h.2.1, necessary (F := first U) (G := last U G)
      (fun j => ((hu j).comp measurable_subtype_coe).ennreal_toReal)
      (fun _ _ => ENNReal.toReal_nonneg) (fun i => (hg i).comp measurable_subtype_coe)
      h.2.1 (restrict_law hu h)⟩


theorem stratum_convex [Fintype I] [Fintype J] (hu : ∀ j, Measurable (U j))
    (hg : ∀ i, Measurable (G i)) : Convex ℝ (stratum U G) := by
  intro a ha b hb r t hr ht he
  obtain ⟨μ, p, pa, fa, ga⟩ := (stratum_iff hu hg).mp ha
  obtain ⟨ν, q, pb, fb, gb⟩ := (stratum_iff hu hg).mp hb
  apply (stratum_iff hu hg).mpr
  refine ⟨ENNReal.ofReal r • μ + ENNReal.ofReal t • ν, ⟨?_⟩,
    fun j => add_nonneg (mul_nonneg hr (pa j)) (mul_nonneg ht (pb j)), ?_, ?_⟩
  · simp [Measure.add_apply, Measure.smul_apply, ← ENNReal.ofReal_add hr ht, he]
  · intro j
    rw [lintegral_add_measure, lintegral_smul_measure, lintegral_smul_measure, fa j, fb j]
    change _ = ENNReal.ofReal (r * a j + t * b j)
    rw [ENNReal.ofReal_add (mul_nonneg hr (pa j)) (mul_nonneg ht (pb j)),
      ENNReal.ofReal_mul hr, ENNReal.ofReal_mul ht]
    rfl
  · intro i
    rw [lintegral_add_measure, lintegral_smul_measure, lintegral_smul_measure, ga i, gb i,
      smul_eq_mul, smul_eq_mul, ← add_mul, ← ENNReal.ofReal_add hr ht, he]
    simp

end Fibre
end

#print axioms Fibre.stratum_iff
#print axioms Fibre.thin_law
#print axioms Fibre.stratum_convex
