import Barrier

noncomputable section
open scoped Classical Topology
open Filter MeasureTheory
namespace Fibre

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

/-- A minimal linear carrier, without making any measurability assumption on the range. -/
theorem carrier (g : Ω → E) (μ : Measure Ω) :
    ∃ V : Submodule ℝ E, (∀ᵐ ω ∂μ, g ω ∈ V) ∧
      ∀ W : Submodule ℝ E, W < V → ¬ (∀ᵐ ω ∂μ, g ω ∈ W) := by
  have h : ∃ n : ℕ, ∃ V : Submodule ℝ E,
      Module.finrank ℝ V = n ∧ (∀ᵐ ω ∂μ, g ω ∈ V) :=
    ⟨_, ⊤, rfl, Eventually.of_forall fun ω => Submodule.mem_top⟩
  obtain ⟨V, hm, hv⟩ := Nat.find_spec h
  refine ⟨V, hv, fun W hlt hw => ?_⟩
  have hn := Nat.find_min' h ⟨W, rfl, hw⟩
  exact hn.not_gt ((Submodule.finrank_lt_finrank_of_lt hlt).trans_eq hm)

/-- The barycenter is an interior point in a linear carrier after recentering. -/
theorem centre {f : Ω → E} {S : Set E}
    (hf : Integrable f μ) (hs : ∀ᵐ ω ∂μ, f ω ∈ S) :
    ∃ V : Submodule ℝ E, (∀ᵐ ω ∂μ, f ω - (∫ t, f t ∂μ) ∈ V) ∧
      (0:V) ∈ interior {v : V | (v : E) + (∫ t, f t ∂μ) ∈ convexHull ℝ S} := by
  let a := ∫ ω, f ω ∂μ
  let g := fun ω => f ω - a
  have hg : Integrable g μ := hf.sub (integrable_const _)
  have hc : (∫ ω, g ω ∂μ) = 0 := by
    change (∫ ω, f ω - a ∂μ) = 0
    rw [integral_sub hf (integrable_const _)]
    simp [a]
  obtain ⟨V, hv, minimal⟩ := carrier g μ
  let K := {v : V | (v : E) + a ∈ convexHull ℝ S}
  have mem : ∀ ω, f ω ∈ S → ∀ h : g ω ∈ V, (⟨g ω, h⟩ : V) ∈ K := by
    intro ω h h'
    change g ω + a ∈ convexHull ℝ S
    rw [show g ω = f ω - a from rfl, sub_add_cancel]
    exact subset_convexHull ℝ S h
  have nk : K.Nonempty := by
    obtain ⟨ω, hv', hs'⟩ := (hv.and hs).exists
    exact ⟨_, mem ω hs' hv'⟩
  have cv : Convex ℝ K := by
    intro x hx y hy s t hs' ht' hst
    change (↑(s • x + t • y) : E) + a ∈ convexHull ℝ S
    have hxy : s • ((x : E) + a) + t • ((y : E) + a) ∈ convexHull ℝ S :=
      (convex_convexHull ℝ S) hx hy hs' ht' hst
    rwa [smul_add, smul_add, add_add_add_comm, ← add_smul, hst, one_smul] at hxy
  refine ⟨V, hv, ?_⟩
  change (0:V) ∈ interior K
  by_contra outside
  obtain ⟨φ, hlt, hsep⟩ := barrier_in nk cv outside
  let L := (-φ).toContinuousLinearMap
  have hn : 0 ≤ᵐ[μ] fun ω => L (g ω) := by
    filter_upwards [hv, hs] with ω hv' hs'
    exact neg_nonneg.mpr (hsep _ (mem ω hs' hv'))
  have step := (integral_eq_zero_iff_of_nonneg_ae hn (L.integrable_comp hg)).mp
    ((L.integral_comp_comm hg).trans (by rw [hc, map_zero]))
  apply minimal _ hlt
  filter_upwards [hv, step] with ω hv' hw
  change -φ (g ω) = 0 at hw
  exact ⟨hv', neg_eq_zero.mp hw⟩

/-- No closure and no measurability assumption on S. -/
theorem exact_hull {f : Ω → E} {S : Set E}
    (hf : Integrable f μ) (hs : ∀ᵐ ω ∂μ, f ω ∈ S) :
    (∫ ω, f ω ∂μ) ∈ convexHull ℝ S := by
  obtain ⟨V, _, hi⟩ := centre hf hs
  have h := interior_subset hi
  simpa using h

end Fibre
end
#print axioms Fibre.carrier
#print axioms Fibre.centre
#print axioms Fibre.exact_hull
