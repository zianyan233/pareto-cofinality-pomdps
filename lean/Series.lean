import Profile

noncomputable section
open scoped Classical Topology
open Filter MeasureTheory
namespace Fibre

open scoped ENNReal

variable {Ω I J : Type*} [MeasurableSpace Ω] {F : Ω → J → ℝ}
    {G : I → Ω → ℝ≥0∞} {a : J → ℝ}

def weight (n : ℕ) : ℝ≥0∞ := (2 ^ (n+1) : ℝ≥0∞)⁻¹

theorem weights_sum : ∑' n, weight n = 1 := by
  simp only [weight, ENNReal.inv_pow]
  simp only [pow_succ, ENNReal.tsum_mul_right,
    ENNReal.tsum_geometric_two]
  exact ENNReal.mul_inv_cancel (a:=2) (by simp) (by finiteness)

theorem weighted_blowup {f : ℕ → ℝ≥0∞} (hf : ∀ n, ENNReal.ofReal (2 ^ (n+1)) ≤ f n) :
    ∑' n, weight n * f n = ⊤ := by
  apply top_unique
  rw [← ENNReal.tsum_const_eq_top_of_ne_zero (α := ℕ) (c := 1) one_ne_zero]
  apply ENNReal.tsum_le_tsum
  intro n
  have hn : (2 : ℝ≥0∞) ^ (n+1) ≤ f n := by
    simpa only [ENNReal.ofReal_pow (by norm_num : (0 : ℝ) ≤ 2),
      ENNReal.ofReal_ofNat] using hf n
  apply le_trans _ (mul_le_mul_right hn (weight n))
  exact (ENNReal.inv_mul_cancel (by positivity : (2:ℝ≥0∞) ^ (n+1) ≠ 0)
    (by finiteness)).symm.le

/-- A law on at most countably many pure points suffices, including at infinite profiles. -/
theorem sufficient [MeasurableSingletonClass Ω] (hm : ∀ j, Measurable fun ω => F ω j)
    (hp : ∀ ω j, 0 ≤ F ω j) (mg : ∀ i, Measurable (G i)) (ht : FibreTest F G a) :
    ∃ μ : Measure Ω, Realizes F G a μ ∧ Thin μ := by
  choose ν prob atom exactness high using
    fun n : ℕ => tester hm hp mg ht (2 ^ (n+1))
  let μ := Measure.sum fun n => weight n • ν n
  refine ⟨μ, ⟨⟨?_⟩, ?_, ?_⟩, ?_⟩
  · simp [μ, Measure.smul_apply, weights_sum]
  · intro j
    change (∫⁻ ω, _ ∂Measure.sum _) = _
    rw [lintegral_sum_measure]
    simp only [lintegral_smul_measure, smul_eq_mul, fun n => exactness n j,
      ENNReal.tsum_mul_right, weights_sum, one_mul]
  · intro i
    change (∫⁻ ω, _ ∂Measure.sum _) = _
    rw [lintegral_sum_measure]
    simp only [lintegral_smul_measure, smul_eq_mul]
    exact weighted_blowup (fun n => high n i)
  · unfold Atomic at atom
    choose U finite carry using atom
    refine ⟨⋃ n, U n, Set.countable_iUnion (fun n => (finite n).countable), ?_⟩
    have hc : ∀ n, ν n (⋃ k, U k)ᶜ = 0 :=
      fun n => measure_mono_null (Set.compl_subset_compl.mpr (Set.subset_iUnion U n)) (carry n)
    simp only [μ, Measure.sum_apply_of_countable, Measure.smul_apply, hc, smul_zero, tsum_zero]

/-- Exact, not up to closure. Both index types are allowed to be empty. -/
theorem criterion [MeasurableSingletonClass Ω] [Fintype J] [Fintype I]
    (hm : ∀ j, Measurable fun ω => F ω j) (hp : ∀ ω j, 0 ≤ F ω j)
    (mg : ∀ i, Measurable (G i)) (ha : ∀ j, 0 ≤ a j) :
    (∃ μ : Measure Ω, Realizes F G a μ) ↔ FibreTest F G a := by
  constructor
  · rintro ⟨μ, hr⟩
    exact necessary hm hp mg ha hr
  · intro h
    obtain ⟨μ, hr, _⟩ := sufficient hm hp mg h
    exact ⟨μ, hr⟩

end Fibre
end

#print axioms Fibre.weights_sum
#print axioms Fibre.weighted_blowup
#print axioms Fibre.sufficient
#print axioms Fibre.criterion
