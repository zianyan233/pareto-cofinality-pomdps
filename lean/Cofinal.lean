import Signed
import Axes

noncomputable section
open scoped Classical Topology
open Filter MeasureTheory
namespace Fibre

open scoped ENNReal

variable {D Ω : Type*} [Fintype D] {s : D → Prop} {H : D → Ω → ℝ≥0∞}

/-- Projection to a profile by extending common coordinates downwards.
No policy measures occur here. -/
def project (s : D → Prop) (S T : Set D) (B : Set (Left T → ℝ)) : Set (Left S → ℝ) :=
  {x | ∃ y ∈ B, attach s S x ≤ attach s T y}

/-- Flag slices minus the projections from different profiles. -/
def keep (s : D → Prop) (H : D → Ω → ℝ≥0∞) (S : Set D) : Set (Left S → ℝ) :=
  {x | Certified (sheet s H S) x ∧ ∀ T : Set D, S ≠ T → x ∉ project s S T (sheet s H T)}

/-- The test depends only on the table of pure values: no arbitrary law, Pareto
predicate, or closure appears in its definition. -/
def Covers (s : D → Prop) (H : D → Ω → ℝ≥0∞) : Prop :=
  ∀ S : Set D, sheet s H S ⊆ ⋃ T : Set D, project s S T (keep s H T)

def Achievable (Y : Set (D → EReal)) (q : D → EReal) : Prop := ∃ y ∈ Y, q ≤ y

def Best (Y : Set (D → EReal)) (x : D → EReal) : Prop :=
  x ∈ Y ∧ ∀ y ∈ Y, x ≤ y → y = x

def CompleteFront (Y : Set (D → EReal)) : Prop :=
  ∀ q, Achievable Y q → ∃ y, Best Y y ∧ q ≤ y

variable [MeasurableSpace Ω] [MeasurableSingletonClass Ω]

/-- Exact Pareto points with prescribed, possibly infinite, coordinates. -/
theorem keep_iff (mh : ∀ i, Measurable (H i)) (S : Set D) (x : Left S → ℝ) :
    x ∈ keep s H S ↔ Best (Pay s H) (attach s S x) := by
  constructor
  · rintro ⟨hx, other⟩
    refine ⟨sheet_pay mh hx.1, ?_⟩
    intro y hy le
    obtain ⟨T, z, hz, rfl⟩ := (pay_iff mh y).mp hy
    by_cases eq : S = T
    · subst T
      exact congrArg _ (hx.excludes z hz ((attach_le s S x z).mp le))
    · exact (other T eq ⟨z, hz, le⟩).elim
  · rintro ⟨hpay, top⟩
    obtain ⟨T, z, hz, eq⟩ := (pay_iff mh _).mp hpay
    have eqs := attach_profile eq
    subst T
    have he : x = z := le_antisymm ((attach_le s S x z).mp eq.le)
      ((attach_le s S z x).mp eq.ge)
    subst z
    refine ⟨(certified_iff (sheet_convex s mh S) x).mpr ⟨hz, ?_⟩, ?_⟩
    · intro y hy h
      have e := top _ (sheet_pay mh hy) ((attach_le s S x y).mpr h)
      exact le_antisymm ((attach_le s S y x).mp e.le) h
    · rintro T ne ⟨y, hy, h⟩
      exact ne (attach_profile (top _ (sheet_pay mh hy) h).symm)

/-- Every mixed-law payoff, including all infinite components, admits an
implementation concentrated on a countable set of pure strategies. -/
theorem countable_enough (mh : ∀ i, Measurable (H i)) {y : D → EReal} (hy : y ∈ Pay s H) :
    ∃ μ : Measure Ω, IsProbabilityMeasure μ ∧ Thin μ ∧ payoff s H μ = y := by
  obtain ⟨S, x, hx, rfl⟩ := (pay_iff mh _).mp hy
  exact sheet_law mh hx

/-- Every achievable threshold is below a Pareto payoff exactly when
the pure-data sheet inclusions pass. -/
theorem main (mh : ∀ i, Measurable (H i)) : CompleteFront (Pay s H) ↔ Covers s H := by
  constructor
  · intro h S x hx
    obtain ⟨y, hy, le⟩ := h _ ⟨_, sheet_pay mh hx, le_rfl⟩
    obtain ⟨T, z, _, rfl⟩ := (pay_iff mh y).mp hy.1
    exact Set.mem_iUnion.mpr ⟨T, z, (keep_iff mh T z).mpr hy, le⟩
  · rintro h q ⟨y, hy, le⟩
    obtain ⟨S, x, hx, rfl⟩ := (pay_iff mh y).mp hy
    obtain ⟨T, z, hz, up⟩ := Set.mem_iUnion.mp (h S hx)
    exact ⟨_, (keep_iff mh T z).mp hz, le.trans up⟩

end Fibre
end
#print axioms Fibre.keep_iff
#print axioms Fibre.countable_enough
#print axioms Fibre.main
