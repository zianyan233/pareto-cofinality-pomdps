import Unclosed
import Flags

noncomputable section
open scoped Classical Topology
open Filter MeasureTheory
namespace Fibre

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- y lies on a segment through a with a strictly inside (or y=a). -/
def Visible (C : Set E) (a y : E) : Prop :=
  y ∈ C ∧ ∃ r : ℝ, 0 < r ∧ r • (a - y) + a ∈ C

def cost (a y : E) : ℝ := 1 + ‖a - y‖

omit [NormedSpace ℝ E] in
theorem cost_one (a y : E) : 1 ≤ cost a y := le_add_of_nonneg_right (norm_nonneg _)

omit [NormedSpace ℝ E] in
theorem cost_pos (a y : E) : 0 < cost a y := zero_lt_one.trans_le (cost_one a y)

variable [FiniteDimensional ℝ E]

theorem visible_ae {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {f : Ω → E} (hf : Integrable f μ) :
    ∀ᵐ ω ∂μ, Visible (convexHull ℝ (Set.range f)) (∫ t, f t ∂μ) (f ω) := by
  obtain ⟨V, hv, hi⟩ := centre hf (S := Set.range f)
    (Eventually.of_forall fun ω => Set.mem_range_self ω)
  filter_upwards [hv] with ω hw
  have h : (∫ t, f t ∂μ) - f ω ∈ V := by simpa using V.neg_mem hw
  obtain ⟨r, hr, hs⟩ := ray_enters hi (⟨_,h⟩ : V)
  exact ⟨subset_convexHull _ _ (Set.mem_range_self ω), r, hr, hs⟩

/-- A single ball works for all visible directions. No closure is inserted. -/
theorem radial {C : Set E} {a : E} (cv : Convex ℝ C) (ha : a ∈ C) :
    ∃ ρ : ℝ, 0 < ρ ∧ ∀ y, Visible C a y → ∀ r : ℝ, 0 < r →
      r * ‖a-y‖ < ρ → r • (a-y) + a ∈ C := by
  let live (V : Submodule ℝ E) := ∀ y, Visible C a y → a-y ∈ V
  have h : ∃ n, ∃ V : Submodule ℝ E, Module.finrank ℝ V = n ∧ live V :=
    ⟨_, ⊤, rfl, fun _ _ => Submodule.mem_top⟩
  obtain ⟨V, dim, hv⟩ := Nat.find_spec h
  let K := {v : V | (v:E) + a ∈ C}
  have core : (0:V) ∈ interior K := by
    by_contra outside
    have nz : (0:V) ∈ K := by simpa [K] using ha
    have convex : Convex ℝ K := by
      intro x hx y hy s t hs ht he
      have hxy := cv (show (x:E) + a ∈ C from hx)
        (show (y:E) + a ∈ C from hy) hs ht he
      rwa [smul_add, smul_add, add_add_add_comm, ← add_smul, he, one_smul] at hxy
    obtain ⟨f, less, bound⟩ := barrier_in ⟨_,nz⟩ convex outside
    have cut : live (V ⊓ LinearMap.ker f) := by
      intro y hy
      have v := hv y hy
      obtain ⟨base, r, hr, step⟩ := hy
      refine ⟨v, ?_⟩
      have hp : f (-(a-y)) ≤ 0 := bound ⟨_,V.neg_mem v⟩
        (show -(a-y)+a ∈ C by simpa using base)
      have hm : f (r • (a-y)) ≤ 0 := bound ⟨_, V.smul_mem r v⟩ step
      rw [map_smul, smul_eq_mul] at hm
      rw [map_neg, neg_nonpos] at hp
      exact le_antisymm (le_of_not_gt fun hpos => hm.not_gt (mul_pos hr hpos)) hp
    have bot := Nat.find_min' h ⟨_,rfl,cut⟩
    exact bot.not_gt ((Submodule.finrank_lt_finrank_of_lt less).trans_eq dim)
  obtain ⟨ρ, hp, hρ⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp core)
  refine ⟨ρ, hp, fun y hy r hr hb => ?_⟩
  let v : V := ⟨a-y,hv y hy⟩
  have hm : r • v ∈ Metric.ball (0:V) ρ := by
    rw [Metric.mem_ball, dist_zero_right, norm_smul, Real.norm_of_nonneg hr.le]
    exact hb
  exact hρ hm

/-- Every visible point can be assigned a uniformly controlled positive weight
in some list with mean a. -/
theorem can_spend {C : Set E} {a : E} (cv : Convex ℝ C) (ha : a ∈ C) :
    ∃ c : ℝ, 0 < c ∧ ∀ y, Visible C a y →
      ∃ t : ℝ, 0 < t ∧ t < 1 ∧ c ≤ t * cost a y ∧
        ∃ z ∈ C, t • y + (1-t) • z = a := by
  obtain ⟨ρ, hp, h⟩ := radial cv ha
  let c := min ρ 1 / 4
  have cp : 0 < c := by unfold c; positivity
  have hs : 2*c < ρ := by unfold c; linarith [min_le_left ρ (1:ℝ)]
  have ct : 2*c < 1 := by unfold c; linarith [min_le_right ρ (1:ℝ)]
  refine ⟨c, cp, fun y hy => ?_⟩
  let t := c / cost a y
  have h1 := cost_pos a y
  have h2 := cost_one a y
  have tp : 0 < t := div_pos cp h1
  have tg : t * cost a y = c := div_mul_cancel₀ _ h1.ne'
  have small : t < 1/2 := (div_lt_iff₀ h1).mpr (by linarith)
  have tail : 0 < 1 - t := by linarith
  have near : t / (1-t) * ‖a-y‖ < ρ := by
    rw [div_mul_eq_mul_div, div_lt_iff₀ tail]
    unfold cost at tg
    nlinarith [mul_pos hp (sub_pos.mpr small)]
  let z := (t/(1-t)) • (a-y) + a
  refine ⟨t, tp, by linarith, tg.ge, z, h y hy _ (div_pos tp tail) near, ?_⟩
  dsimp [z]
  rw [smul_add, smul_smul, mul_div_cancel₀ _ tail.ne', smul_sub, sub_smul, one_smul]
  abel

end Fibre
end
#print axioms Fibre.visible_ae
#print axioms Fibre.radial
#print axioms Fibre.can_spend
