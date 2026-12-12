import Barrier

noncomputable section
open scoped Classical Topology
open Filter MeasureTheory
namespace Fibre

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The successive linear scores of x are lexicographically nonpositive: at the
first strict inequality the remaining scores are immaterial. -/
def Pass : List (E →ₗ[ℝ] ℝ) → E → Prop
  | [], _ => True
  | f :: rest, x => f x ≤ 0 ∧ (f x = 0 → Pass rest x)

theorem Pass.scale {w : List (E →ₗ[ℝ] ℝ)} {x : E} {r : ℝ} (hr : 0 < r) :
    Pass w (r • x) ↔ Pass w x := by
  induction w with
  | nil => simp [Pass]
  | cons f w ih =>
    simp only [Pass, map_smul, smul_eq_mul, ih, mul_eq_zero, hr.ne', false_or]
    exact and_congr_left' (by rw [← mul_zero r, mul_le_mul_iff_right₀ hr, mul_zero])

theorem ray_enters {K : Set E} (h : (0 : E) ∈ interior K) (u : E) :
    ∃ t : ℝ, 0 < t ∧ t • u ∈ K := by
  have hc : Continuous fun t : ℝ => t • u := continuous_id.smul continuous_const
  have ht : Tendsto (fun t : ℝ => t • u) (𝓝[>] 0) (𝓝 0) := by
    simpa only [zero_smul] using (hc.tendsto 0).mono_left
      (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ)))
  exact ((eventually_mem_set.mpr (self_mem_nhdsWithin (a := 0) (s := Set.Ioi (0 : ℝ)))).and
    (ht.eventually (eventually_mem_set.mpr (mem_interior_iff_mem_nhds.mp h)))).exists

variable [FiniteDimensional ℝ E]

/-- At most dim E successive linear cuts preserve S and reject every selected
direction with reflected point in S and open positive ray disjoint from S. -/
theorem gate {S U : Set E} (cv : Convex ℝ S) (hz : (0:E) ∈ S)
    (minus : ∀ u ∈ U, -u ∈ S) (out : ∀ u ∈ U, ∀ t : ℝ, 0 < t → t • u ∉ S)
    (V : Submodule ℝ E) :
    ∃ w : List (E →ₗ[ℝ] ℝ), w.length ≤ Module.finrank ℝ V ∧
      (∀ x ∈ S, x ∈ V → Pass w x) ∧ (∀ u ∈ U, u ∈ V → ¬ Pass w u) := by
  suffices aux : ∀ n : ℕ, ∀ W : Submodule ℝ E, Module.finrank ℝ W ≤ n →
      ∃ w : List (E →ₗ[ℝ] ℝ), w.length ≤ n ∧
        (∀ x ∈ S, x ∈ W → Pass w x) ∧ (∀ u ∈ U, u ∈ W → ¬ Pass w u) from
    aux _ V le_rfl
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro W hn
    by_cases occ : ∃ u ∈ U, u ∈ W
    · obtain ⟨u, hu, hw⟩ := occ
      let K : Set W := {v | (v:E) ∈ S}
      have mem : (0:W) ∈ K := hz
      have convex : Convex ℝ K := by
        intro a ha b hb s t hs ht hst
        exact cv (show (a:E) ∈ S from ha) (show (b:E) ∈ S from hb) hs ht hst
      have boundary : (0:W) ∉ interior K := by
        intro h
        obtain ⟨r, hr, hru⟩ := ray_enters h (⟨u, hw⟩ : W)
        exact out u hu r hr hru
      obtain ⟨f, dim, cut⟩ := barrier_in ⟨_, mem⟩ convex boundary
      have less := (Submodule.finrank_lt_finrank_of_lt dim).trans_le hn
      obtain ⟨w, len, ok, fail⟩ := ih _ less _ le_rfl
      refine ⟨f :: w, List.length_cons.trans_le (Nat.succ_le_of_lt (len.trans_lt less)),
        fun x hx hW => ⟨cut ⟨x,hW⟩ hx, fun hfx => ok x hx ⟨hW, hfx⟩⟩, ?_⟩
      intro y hy hyW pass
      have hm : f (-y) ≤ 0 := cut ⟨-y, W.neg_mem hyW⟩ (minus y hy)
      rw [map_neg, neg_nonpos] at hm
      have he : f y = 0 := le_antisymm pass.1 hm
      exact fail y hy ⟨hyW, he⟩ (pass.2 he)
    · exact ⟨[], Nat.zero_le _, fun _ _ _ => trivial, fun u hu hw => (occ ⟨u,hu,hw⟩).elim⟩

end Fibre
end
#print axioms Fibre.gate
