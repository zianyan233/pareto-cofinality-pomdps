import Flags

noncomputable section
open scoped Classical Topology
open Filter MeasureTheory
namespace Fibre

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {w : List (E →ₗ[ℝ] ℝ)} {x y : E}

theorem Pass.zero (w : List (E →ₗ[ℝ] ℝ)) : Pass w 0 := by
  induction w <;> simp_all [Pass]

theorem Pass.add (hx : Pass w x) (hy : Pass w y) : Pass w (x + y) := by
  induction w with
  | nil => trivial
  | cons f w ih =>
    rw [Pass, map_add]
    refine ⟨add_nonpos hx.1 hy.1, fun eq => ?_⟩
    have ha : f x ≤ 0 := hx.1
    have hb : f y ≤ 0 := hy.1
    exact ih (hx.2 (by linarith)) (hy.2 (by linarith))

theorem Pass.other (h : ¬ Pass w x) : Pass w (-x) := by
  induction w with
  | nil => trivial
  | cons f w ih =>
    rw [Pass, map_neg, neg_nonpos, neg_eq_zero]
    refine ⟨le_of_not_gt (fun hl => h ⟨hl.le, fun eq => (hl.ne eq).elim⟩), ?_⟩
    exact fun eq => ih (fun hx => h ⟨eq.le, fun _ => hx⟩)

variable {J : Type*} [Fintype J]

def axis (i j : J) : ℝ := if j = i then 1 else 0

theorem Pass.lower {u : List ((J → ℝ) →ₗ[ℝ] ℝ)} (rej : ∀ j, ¬ Pass u (axis j))
    {v : J → ℝ} (hv : 0 ≤ v) : Pass u (-v) := by
  let g := fun i => v i • (-axis i)
  have hsum : ∀ s : Finset J, Pass u (∑ i ∈ s, g i) := by
    intro s
    induction s using Finset.induction_on with
    | empty => simpa using Pass.zero u
    | insert i s hi ih =>
      rw [Finset.sum_insert hi]
      refine Pass.add ?_ ih
      rcases (show 0 ≤ v i from hv i).eq_or_lt with he|hlt
      · simp only [g, ← he, zero_smul]
        exact Pass.zero u
      · exact (Pass.scale hlt).mpr (Pass.other (rej i))
  have he : ∑ i, g i = -v := by
    ext j
    simp [Finset.sum_apply, g, axis]
  rw [← he]
  exact hsum _

/-- Lexicographic optimization over the set itself, with each standard basis
direction first seen positively in the flag. This is finite-depth scalarization. -/
def Certified (S : Set (J → ℝ)) (a : J → ℝ) : Prop :=
  a ∈ S ∧ ∃ w : List ((J → ℝ) →ₗ[ℝ] ℝ), w.length ≤ Fintype.card J ∧
    (∀ x ∈ S, Pass w (x - a)) ∧ (∀ j, ¬ Pass w (axis j))

theorem Certified.excludes {S : Set (J → ℝ)} {a : J → ℝ} (h : Certified S a)
    (y : J → ℝ) (hy : y ∈ S) (le : a ≤ y) : y = a := by
  obtain ⟨_, w, _, cut, rej⟩ := h
  ext i
  have hl : a i ≤ y i := le i
  by_contra ne
  have hi : 0 < y i - a i := sub_pos.mpr (lt_of_le_of_ne hl (Ne.symm ne))
  let d := (y i - a i) • axis i
  have hd : d ≤ y-a := by
    intro j
    by_cases hj : j = i
    · simp [d, axis, hj]
    · simpa [d, axis, hj] using sub_nonneg.mpr (le j)
  have ht := (cut y hy).add (Pass.lower rej (sub_nonneg.mpr hd))
  rw [neg_sub, add_sub_cancel] at ht
  exact rej i ((Pass.scale hi).mp ht)

/-- Exact finite-depth scalarization of maximality, including nonclosed and unbounded C. -/
theorem certified_iff {S : Set (J → ℝ)} (cv : Convex ℝ S) (a : J → ℝ) :
    Certified S a ↔ a ∈ S ∧ ∀ y ∈ S, a ≤ y → y = a := by
  constructor
  · exact fun h => ⟨h.1, h.excludes⟩
  rintro ⟨ha, maximal⟩
  let D := {v : J → ℝ | ∃ y ∈ S, v + a ≤ y}
  have zero : (0:J → ℝ) ∈ D := ⟨a, ha, (zero_add _).le⟩
  have cvD : Convex ℝ D := by
    rintro x ⟨u, hu, hx⟩ y ⟨v, hv, hy⟩ s t hs ht h
    refine ⟨_, cv hu hv hs ht h, ?_⟩
    have hb := add_le_add (smul_le_smul_of_nonneg_left hx hs) (smul_le_smul_of_nonneg_left hy ht)
    rwa [smul_add, smul_add, add_add_add_comm, ← add_smul, h, one_smul] at hb
  have pos : ∀ i : J, 0 ≤ axis i := by
    intro i j
    by_cases h : j = i <;> simp [axis,h]
  have minus : ∀ u ∈ Set.range (axis (J := J)), -u ∈ D := by
    rintro _ ⟨i, rfl⟩
    exact ⟨a, ha, add_le_of_nonpos_left (neg_nonpos.mpr (pos i))⟩
  have out : ∀ u ∈ Set.range (axis (J := J)), ∀ t : ℝ, 0 < t → t • u ∉ D := by
    rintro _ ⟨i, rfl⟩ t ht ⟨y, hy, he⟩
    have eq := maximal y hy ((le_add_of_nonneg_left (smul_nonneg ht.le (pos i))).trans he)
    have h := he i
    simp [eq, axis] at h
    exact ht.not_ge h
  obtain ⟨w, len, ok, rej⟩ := gate cvD zero minus out ⊤
  refine ⟨ha, w, by simpa using len, fun y hy => ?_, fun i => ?_⟩
  · exact ok (y - a) ⟨y, hy, (sub_add_cancel _ _).le⟩ Submodule.mem_top
  · exact rej _ (Set.mem_range_self _) Submodule.mem_top

end Fibre
end

#print axioms Fibre.Certified.excludes
#print axioms Fibre.certified_iff
