import Clipping

noncomputable section
open scoped Classical Topology
open Filter MeasureTheory
namespace Fibre

open scoped ENNReal

variable {Ω I J : Type*}

/-- Projected finite coordinates are nonnegative real numbers after choosing sign and shift.
Outside J we orient the prescribed infinities positively and shift by a lower bound. -/
def chart (F : Ω → J → ℝ) (G : I → Ω → ℝ≥0∞) (N : I → ℕ) (ω : Ω) (j : J ⊕ I) : ℝ :=
  Sum.elim (F ω) (fun i => clip (G i) (N i) ω) j

/-- Pure-data criterion; each convex combination is finite, and no closure is taken. -/
def FibreTest (F : Ω → J → ℝ) (G : I → Ω → ℝ≥0∞) (a : J → ℝ) : Prop :=
  ∀ M : ℝ, ∃ (N : I → ℕ) (b : I → ℝ), (∀ i, M < b i) ∧
    Sum.elim a b ∈ convexHull ℝ (Set.range (chart F G N))

variable [MeasurableSpace Ω] {F : Ω → J → ℝ} {G : I → Ω → ℝ≥0∞} {a : J → ℝ}

def Realizes (F : Ω → J → ℝ) (G : I → Ω → ℝ≥0∞) (a : J → ℝ) (μ : Measure Ω) : Prop :=
  IsProbabilityMeasure μ ∧ Exact F a μ ∧ ∀ i, (∫⁻ ω, G i ω ∂μ) = ∞

theorem finite_moment {g : Ω → ℝ} (hm : Measurable g) (hp : ∀ ω, 0 ≤ g ω)
    {μ : Measure Ω} {y : ℝ} (hy : 0 ≤ y)
    (he : (∫⁻ ω, ENNReal.ofReal (g ω) ∂μ) = ENNReal.ofReal y) :
    Integrable g μ ∧ (∫ ω, g ω ∂μ) = y := by
  have hn : 0 ≤ᵐ[μ] g := Eventually.of_forall hp
  refine ⟨⟨hm.aestronglyMeasurable, (hasFiniteIntegral_iff_ofReal hn).mpr ?_⟩, ?_⟩
  · rw [he]
    exact ENNReal.ofReal_lt_top
  · rw [integral_eq_lintegral_of_nonneg_ae hn hm.aestronglyMeasurable, he,
      ENNReal.toReal_ofReal hy]

/-- Simultaneous clipping, preserving all finite means exactly rather than in a limit. -/
theorem necessary [Fintype I] [Fintype J] (hm : ∀ j, Measurable fun ω => F ω j)
    (hp : ∀ ω j, 0 ≤ F ω j) (mg : ∀ i, Measurable (G i)) (ha : ∀ j, 0 ≤ a j)
    {μ : Measure Ω} (hr : Realizes F G a μ) : FibreTest F G a := by
  obtain ⟨hμ, hex, hinf⟩ := hr
  have hj := fun j => finite_moment (hm j) (hp · j) (ha j) (hex j)
  intro M
  choose N hN using fun i => clip_high (mg i) (hinf i) M
  let B := chart F G N
  have hc : ∀ i, Integrable (clip (G i) (N i)) μ := fun i => clip_int (mg i) _ _
  have hi : ∀ j, Integrable (fun ω => B ω j) μ := by
    rintro (j|i)
    · exact (hj j).1
    · exact hc i
  let b := fun i => ∫ ω, clip (G i) (N i) ω ∂μ
  have hb : ∀ i, M < b i := by
    intro i
    have h := hN i
    rw [← ofReal_integral_eq_lintegral_ofReal (hc i)
      (Eventually.of_forall fun _ => ENNReal.toReal_nonneg)] at h
    exact lt_of_not_ge fun hn => h.not_ge (ENNReal.ofReal_le_ofReal hn)
  have he : (∫ ω, B ω ∂μ) = Sum.elim a b := by
    ext j
    rw [eval_integral hi]
    rcases j with j|i
    · exact (hj j).2
    · rfl
  refine ⟨N, b, hb, he ▸ ?_⟩
  exact exact_hull (f := B) (Integrable.of_eval hi)
    (Eventually.of_forall fun ω => Set.mem_range_self ω)

/-- The test produces a finite law at every demanded level. -/
theorem tester [MeasurableSingletonClass Ω] (hm : ∀ j, Measurable fun ω => F ω j)
    (hp : ∀ ω j, 0 ≤ F ω j) (mg : ∀ i, Measurable (G i)) (test : FibreTest F G a)
    (M : ℝ) : ∃ μ : Measure Ω, IsProbabilityMeasure μ ∧ Atomic μ ∧ Exact F a μ ∧
      ∀ i, ENNReal.ofReal M ≤ ∫⁻ ω, G i ω ∂μ := by
  obtain ⟨N, b, hb, h⟩ := test M
  have hmc : ∀ j, Measurable fun ω => chart F G N ω j := by
    rintro (j|i)
    · exact hm j
    · exact clip_measure (mg i) _
  have hpc : ∀ ω j, 0 ≤ chart F G N ω j := by
    rintro ω (j|i)
    · exact hp ω j
    · exact ENNReal.toReal_nonneg
  obtain ⟨_, μ, p, atomic, exactness⟩ := atomic_hull hmc hpc h
  refine ⟨μ, p, atomic, fun j => exactness (.inl j), fun i => ?_⟩
  refine (ENNReal.ofReal_le_ofReal (hb i).le).trans ?_
  have e : (∫⁻ ω, ENNReal.ofReal (clip (G i) (N i) ω) ∂μ) =
      ENNReal.ofReal (b i) := exactness (.inr i)
  rw [← e]
  exact lintegral_mono fun ω => (clip_eq _ _ ω).trans_le inf_le_left

end Fibre
end

#print axioms Fibre.necessary
#print axioms Fibre.tester
