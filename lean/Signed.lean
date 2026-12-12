import Strata
import Mathlib.Data.EReal.Operations

noncomputable section
open scoped Classical Topology
open Filter MeasureTheory
namespace Fibre

open scoped ENNReal

variable {D Ω : Type*}

abbrev Left (S : Set D) := {i // i ∉ S}

/-- Positive sign means unbounded above; negative sign means unbounded below.
When both sides are bounded, either choice works. All translations are omitted. -/
def sign (s : D → Prop) (S : Set D) (x : Left S → ℝ) (j : Left S) : ℝ :=
  if s j then x j else -x j

theorem sign_twice (s : D → Prop) (S : Set D) (x : Left S → ℝ) :
    sign s S (sign s S x) = x := by
  ext j
  by_cases h : s j <;> simp [sign,h]

theorem sign_sum (s : D → Prop) (S : Set D) (x y : Left S → ℝ) (a b : ℝ) :
    sign s S (a • x + b • y) = a • sign s S x + b • sign s S y := by
  ext j
  by_cases h : s j <;> simp [sign,h]
  ring

/-- There are at most 2^d possible profiles, since only one infinity
sign can occur at a given coordinate at a fixed start. -/
def sheet (s : D → Prop) (H : D → Ω → ℝ≥0∞) (S : Set D) : Set (Left S → ℝ) :=
  {x | sign s S x ∈ stratum (fun j : Left S => H j) (fun i : S => H i)}

/-- Attach the prescribed infinities to a finite section. -/
def attach (s : D → Prop) (S : Set D) (x : Left S → ℝ) (i : D) : EReal :=
  if h : i ∈ S then (if s i then ⊤ else ⊥) else ↑(x ⟨i,h⟩)

theorem attach_left (s : D → Prop) (S : Set D) (x : Left S → ℝ) (i : Left S) :
    attach s S x i = ↑(x i) := dif_neg i.property

theorem attach_right (s : D → Prop) (S : Set D) (x : Left S → ℝ) (i : S) :
    attach s S x i = if s i then ⊤ else ⊥ := dif_pos i.property

theorem attach_le (s : D → Prop) (S : Set D) (x y : Left S → ℝ) :
    attach s S x ≤ attach s S y ↔ x ≤ y := by
  constructor
  · intro h i
    have hi := h i
    rw [attach_left, attach_left, EReal.coe_le_coe_iff] at hi
    exact hi
  · intro h i
    by_cases hi : i ∈ S
    · simp [attach,hi]
    · simpa [attach,hi] using h ⟨i,hi⟩

theorem attach_profile {s : D → Prop} {S T : Set D} {x : Left S → ℝ} {y : Left T → ℝ}
    (eq : attach s S x = attach s T y) : S = T := by
  have test : ∀ (R : Set D) (v : Left R → ℝ) (i : D),
      i ∈ R ↔ attach s R v i = ⊤ ∨ attach s R v i = ⊥ := by
    intro R v i
    by_cases h : i ∈ R <;> by_cases pos : s i <;> simp [attach,h,pos]
  ext i
  rw [test S x, eq, ← test T y]

variable [MeasurableSpace Ω]

def payoff (s : D → Prop) (H : D → Ω → ℝ≥0∞) (μ : Measure Ω) (i : D) : EReal :=
  if s i then ↑(∫⁻ ω, H i ω ∂μ) else -(↑(∫⁻ ω, H i ω ∂μ) : EReal)

def Pay (s : D → Prop) (H : D → Ω → ℝ≥0∞) : Set (D → EReal) :=
  {y | ∃ μ : Measure Ω, IsProbabilityMeasure μ ∧ payoff s H μ = y}

theorem from_hits {s : D → Prop} {S : Set D} {H : D → Ω → ℝ≥0∞}
    {x : Left S → ℝ} {μ : Measure Ω}
    (h : Hits (fun j : Left S => H j) (fun i : S => H i) (sign s S x) μ) :
    payoff s H μ = attach s S x := by
  funext i
  by_cases hi : i ∈ S
  · have g : (∫⁻ ω, H i ω ∂μ) = ∞ := h.2.2.2 ⟨i,hi⟩
    simp [payoff, attach, hi, g]
  · let j : Left S := ⟨i,hi⟩
    have g : (∫⁻ ω, H i ω ∂μ) = ENNReal.ofReal (sign s S x j) := h.2.2.1 j
    have ben : ((ENNReal.ofReal (sign s S x j)) : EReal) = ↑(sign s S x j) :=
      EReal.coe_ennreal_ofReal.trans (congrArg Real.toEReal (max_eq_left (h.2.1 j)))
    rw [payoff, g, ben]
    by_cases hp : s i <;> simp [attach, hi, hp, sign, j]

theorem into_hits (s : D → Prop) (H : D → Ω → ℝ≥0∞)
    (μ : Measure Ω) [IsProbabilityMeasure μ] :
    ∃ (S : Set D) (x : Left S → ℝ),
      Hits (fun j : Left S => H j) (fun i : S => H i) (sign s S x) μ := by
  let R := fun i => ∫⁻ ω, H i ω ∂μ
  let S := {i | R i = ∞}
  let u : Left S → ℝ := fun j => (R j).toReal
  refine ⟨S, sign s S u, ?_⟩
  rw [sign_twice]
  exact ⟨inferInstance, fun _ => ENNReal.toReal_nonneg,
    fun j => (ENNReal.ofReal_toReal j.property).symm, fun i => i.property⟩

variable [MeasurableSingletonClass Ω] [Fintype D] {s : D → Prop} {H : D → Ω → ℝ≥0∞}

theorem sheet_convex (s : D → Prop) (mh : ∀ i, Measurable (H i)) (S : Set D) :
    Convex ℝ (sheet s H S) := by
  intro a ha b hb r t hr ht e
  unfold sheet
  rw [Set.mem_ofPred_eq, sign_sum]
  exact stratum_convex (fun j : Left S => mh j) (fun i : S => mh i)
    (show sign s S a ∈ _ from ha) (show sign s S b ∈ _ from hb) hr ht e

theorem sheet_law (mh : ∀ i, Measurable (H i)) {S : Set D}
    {x : Left S → ℝ} (hx : x ∈ sheet s H S) :
    ∃ μ : Measure Ω, IsProbabilityMeasure μ ∧ Thin μ ∧ payoff s H μ = attach s S x := by
  obtain ⟨μ, hr, ht⟩ := thin_law (fun j : Left S => mh j) (fun i : S => mh i) hx
  exact ⟨μ, hr.1, ht, from_hits hr⟩

theorem sheet_pay (mh : ∀ i, Measurable (H i)) {S : Set D}
    {x : Left S → ℝ} (hx : x ∈ sheet s H S) : attach s S x ∈ Pay s H := by
  obtain ⟨μ, p, _, he⟩ := sheet_law mh hx
  exact ⟨μ, p, he⟩

theorem pay_iff (mh : ∀ i, Measurable (H i)) (y : D → EReal) :
    y ∈ Pay s H ↔ ∃ (S : Set D) (x : Left S → ℝ), x ∈ sheet s H S ∧ y = attach s S x := by
  constructor
  · rintro ⟨μ, p, rfl⟩
    obtain ⟨S, x, h⟩ := into_hits s H μ
    exact ⟨S, x, (stratum_iff (fun j : Left S => mh j)
      (fun i : S => mh i)).mpr ⟨μ, h⟩, from_hits h⟩
  · rintro ⟨S, x, hx, rfl⟩
    exact sheet_pay mh hx

end Fibre
end
#print axioms Fibre.attach_profile
#print axioms Fibre.from_hits
#print axioms Fibre.into_hits
#print axioms Fibre.sheet_convex
#print axioms Fibre.sheet_law
#print axioms Fibre.pay_iff
