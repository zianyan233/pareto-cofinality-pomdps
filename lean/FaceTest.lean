import Escape
import Cofinal

noncomputable section
open scoped Classical Topology
open Filter MeasureTheory
namespace Fibre

open scoped ENNReal

universe u
variable {Ω I : Type*} {J : Type u} [Fintype J] [Fintype I]
    {F : Ω → J → ℝ} {G : I → Ω → ℝ≥0∞} {a : J → ℝ}

/-- Quantitative pure-data equivalence. We may use the discrete measurable space
to compare two geometric predicates; neither side refers to a distribution. -/
theorem face_test (hp : ∀ ω j, 0 ≤ F ω j) (ha : ∀ j, 0 ≤ a j) :
    FibreTest F G a ↔ Escape F G a := by
  let : MeasurableSpace Ω := ⊤
  let : DiscreteMeasurableSpace Ω := ⟨by intro s; trivial⟩
  have hm : ∀ j, Measurable fun ω => F ω j := fun _ => Measurable.of_discrete
  have mg : ∀ i, Measurable (G i) := fun _ => Measurable.of_discrete
  rw [← criterion hm hp mg ha]
  constructor
  · rintro ⟨μ, hr⟩
    exact must_escape hm hp ha hr
  · exact escape_law hm hp

/-- The real stratum appears precisely when the indicated normalized scalar
scores are unbounded on one shared face. -/
theorem stratum_escape {U : J → Ω → ℝ≥0∞} :
    a ∈ stratum U G ↔ Escape (first U) (last U G) a := by
  have hp : ∀ ω j, 0 ≤ first U ω j := fun _ _ => ENNReal.toReal_nonneg
  constructor
  · exact fun h => (face_test hp h.1).mp h.2
  · intro h
    have ha : 0 ≤ a := by
      refine convexHull_min (t := Set.Ici (0 : J → ℝ)) ?_ (convex_Ici _) h.1
      rintro _ ⟨ω, rfl⟩
      exact hp ω
    exact ⟨ha, (face_test hp ha).mpr h⟩

/-- Explicit finite-list interpretation of the Euclidean hull predicates. -/
theorem small_list {C : Set (J → ℝ)} : a ∈ convexHull ℝ C ↔
    ∃ (L : Type u) (_ : Fintype L) (x : L → J → ℝ) (w : L → ℝ),
      Fintype.card L ≤ Fintype.card J + 1 ∧ (∀ i, x i ∈ C) ∧ (∀ i, 0 < w i) ∧
      ∑ i, w i = 1 ∧ ∑ i, w i • x i = a := by
  constructor
  · intro h
    obtain ⟨L, fi, x, w, sub, ai, pos, unit, e⟩ := eq_pos_convex_span_of_mem_convexHull h
    refine ⟨L, fi, x, w, ?_, fun i => sub (Set.mem_range_self i), pos, unit, e⟩
    simpa using ai.card_le_finrank_succ.trans (Nat.succ_le_succ (Submodule.finrank_le _))
  · rintro ⟨L, fi, x, w, _, sub, pos, unit, e⟩
    exact mem_convexHull_of_exists_fintype w x (fun i => (pos i).le) unit sub e

end Fibre
end
#print axioms Fibre.face_test
#print axioms Fibre.stratum_escape
#print axioms Fibre.small_list
