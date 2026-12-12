import Mathlib.Analysis.Normed.Affine.AddTorsorBases
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Analysis.Convex.Caratheodory

noncomputable section
open scoped Classical Topology
open Filter MeasureTheory
namespace Fibre

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- A separator even for lower-dimensional sets. The set need not be closed. -/
theorem barrier {S : Set E} (hs : S.Nonempty) (cv : Convex ℝ S)
    (h0 : (0 : E) ∉ interior S) :
    ∃ φ : E →ₗ[ℝ] ℝ, φ ≠ 0 ∧ ∀ x ∈ S, φ x ≤ 0 := by
  by_cases h : (interior S).Nonempty
  · obtain ⟨f, hne, hu⟩ := geometric_hahn_banach_of_nonempty_interior_point cv h0 h
    refine ⟨f.toLinearMap, fun hz => hne ?_, fun x hx => ?_⟩
    · ext x; exact LinearMap.congr_fun hz x
    · simpa using hu x hx
  have hs' : (↑(affineSpan ℝ S) : Set E).Nonempty := hs.mono (subset_affineSpan ℝ S)
  have ht : (affineSpan ℝ S).direction < ⊤ :=
    lt_top_iff_ne_top.mpr fun e => h <| cv.interior_nonempty_iff_affineSpan_eq_top.mpr
      ((AffineSubspace.direction_eq_top_iff_of_nonempty hs').mp e)
  obtain ⟨f, hn, hk⟩ := Submodule.exists_le_ker_of_lt_top _ ht
  obtain ⟨a, ha⟩ := hs
  have ha' : ∀ x ∈ S, f x = f a := by
    intro x hx
    have hd := AffineSubspace.vsub_mem_direction
      (subset_affineSpan ℝ S hx) (subset_affineSpan ℝ S ha)
    have he : f (x - a) = 0 := hk hd
    exact sub_eq_zero.mp ((map_sub f x a).symm.trans he)
  rcases le_total (f a) 0 with hle|hle
  · exact ⟨f, hn, fun x hx => (ha' x hx).trans_le hle⟩
  · exact ⟨-f, neg_ne_zero.mpr hn, fun x hx => neg_nonpos.mpr (hle.trans_eq (ha' x hx).symm)⟩

/-- Extension to E which cuts the carrier V properly. -/
theorem barrier_in {V : Submodule ℝ E} {S : Set V}
    (hs : S.Nonempty) (cv : Convex ℝ S) (h0 : (0 : V) ∉ interior S) :
    ∃ φ : E →ₗ[ℝ] ℝ, V ⊓ LinearMap.ker φ < V ∧ ∀ x ∈ S, φ x ≤ 0 := by
  obtain ⟨f, hn, hf⟩ := barrier hs cv h0
  obtain ⟨g, hg⟩ := f.exists_extend
  refine ⟨g, lt_of_le_not_ge inf_le_left ?_, fun x hx => ?_⟩
  · intro h
    apply hn
    ext x
    rw [← hg]
    exact (h x.property).2
  · change g.comp V.subtype x ≤ 0
    exact hg ▸ hf x hx

end Fibre
end

#print axioms Fibre.barrier
#print axioms Fibre.barrier_in
