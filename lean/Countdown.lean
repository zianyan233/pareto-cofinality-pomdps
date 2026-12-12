import Cofinal

noncomputable section
open scoped Classical Topology
open Filter MeasureTheory
namespace Fibre

namespace Countdown

/-- The code h can be any natural-valued total function. The paper specializes it
to the syntax of primitive recursive functions. -/
def cash (h : ℕ → ℕ) (n : ℕ) : ℝ :=
  n + 1 + 2^n * (1 - 1/((h n : ℝ)+1))

def score (k : ℕ) : ℝ := 2 - 1/((k:ℝ)+1)

theorem score_strict : StrictMono score := by
  intro i j h
  unfold score
  have he : (i:ℝ) < (j:ℝ) := by exact_mod_cast h
  exact sub_lt_sub_left (one_div_lt_one_div_of_lt (by positivity)
    (add_lt_add_left he 1)) 2

theorem score_one (n : ℕ) : 1 ≤ score n := by
  have zz : score 0 = 1 := by norm_num [score]
  exact zz.ge.trans (score_strict.monotone (Nat.zero_le n))

theorem large_cash (h : ℕ → ℕ) (n : ℕ) : (n : ℝ) + 1 ≤ cash h n := by
  have ht := score_one (h n)
  unfold score at ht
  exact le_add_of_nonneg_right (mul_nonneg (by positivity) (by linarith))

theorem prefix_gain (n : ℕ) :
    (∑ k ∈ Finset.range n, (k:ℝ)/2^(k+1)) + ((n:ℝ)+1)/2^n = 1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, Nat.cast_succ, pow_succ]
    refine Eq.trans ?_ ih
    rw [add_assoc]
    congr 1
    field_simp
    ring

theorem pure_formula (h : ℕ → ℕ) (n : ℕ) :
    (∑ k ∈ Finset.range n, (k:ℝ)/2^(k+1)) + cash h n / 2^n = score (h n) := by
  unfold cash score
  rw [add_div, mul_div_cancel_left₀ _ (by positivity : (2:ℝ)^n ≠ 0), ← add_assoc, prefix_gain]
  ring

def values (h : ℕ → ℕ) : Set ℝ := insert 1 (Set.range (score ∘ h))

/-- Attainment of a mixed maximum is exactly boundedness of the code. -/
theorem optimal (h : ℕ → ℕ) :
    (∃ y, IsGreatest (convexHull ℝ (values h)) y) ↔ (∃ K, ∀ n, h n ≤ K) := by
  constructor
  · rintro ⟨y, hy, top⟩
    have mem : ∀ n, score (h n) ∈ convexHull ℝ (values h) :=
      fun n => subset_convexHull ℝ _ (Or.inr ⟨n,rfl⟩)
    have ex : ∃ k, y ≤ score (h k) := by
      by_contra! hn
      have sub : values h ⊆ Set.Iio y := by
        rintro _ (rfl|⟨k,rfl⟩)
        · exact (score_one _).trans_lt (hn 0)
        · exact hn k
      exact lt_irrefl y (convexHull_min sub (convex_Iio _) hy)
    obtain ⟨k,upper⟩ := ex
    exact ⟨h k, fun n => score_strict.le_iff_le.mp ((top (mem n)).trans upper)⟩
  · rintro ⟨K, hk⟩
    let ok := fun m => ∃ n, h n = m
    have f : ok (h 0) := ⟨0,rfl⟩
    obtain ⟨k,e⟩ := Nat.findGreatest_spec (hk 0) f
    have sub : values h ⊆ Set.Iic (score (h k)) := by
      rintro _ (rfl|⟨n,rfl⟩)
      · exact score_one _
      · have le := Nat.le_findGreatest (P:=ok) (hk n) ⟨n,rfl⟩
        exact score_strict.monotone (le.trans_eq e.symm)
    exact ⟨_, subset_convexHull ℝ _ (Or.inr ⟨k,rfl⟩), convexHull_min sub (convex_Iic _)⟩

def survived (R : ℕ → ℕ → Prop) (n i : ℕ) : Prop :=
  n < i ∨ ∀ j ≤ n, R i j

theorem fallback (R : ℕ → ℕ → Prop) (n : ℕ) : ∃ i, survived R n i :=
  ⟨n+1, Or.inl (Nat.lt_succ_self _)⟩

def least (R : ℕ → ℕ → Prop) (n : ℕ) : ℕ := Nat.find (fallback R n)

theorem search_limit (R : ℕ → ℕ → Prop) (n : ℕ) : least R n ≤ n+1 :=
  Nat.find_min' (fallback R n) (Or.inl (Nat.lt_succ_self _))

/-- The bounded-search reduction used in the index-class corollary.
No effectiveness assumption is needed for this algebraic equivalence. -/
theorem reduction (R : ℕ → ℕ → Prop) :
    (∃ y, IsGreatest (convexHull ℝ (values (least R))) y) ↔ ∃ i, ∀ j, R i j := by
  rw [optimal]
  constructor
  · rintro ⟨K, hK⟩
    by_contra! hn
    choose bad fail using hn
    let N := K + (Finset.range (K+1)).sup bad
    have hsmall : least R N ≤ N := (hK N).trans (Nat.le_add_right _ _)
    have live : survived R N (least R N) := Nat.find_spec (fallback R N)
    have hb : bad (least R N) ≤ N := by
      exact (Finset.le_sup (f := bad) (Finset.mem_range.mpr (Nat.lt_succ_of_le (hK N)))).trans
        (Nat.le_add_left _ _)
    exact fail _ ((live.resolve_left hsmall.not_gt) _ hb)
  · rintro ⟨i, h⟩
    exact ⟨i, fun n => Nat.find_min' (fallback R n) (Or.inr (fun j _ => h j))⟩

end Countdown
end Fibre
end

#print axioms Fibre.Countdown.large_cash
#print axioms Fibre.Countdown.pure_formula
#print axioms Fibre.Countdown.optimal
#print axioms Fibre.Countdown.search_limit
#print axioms Fibre.Countdown.reduction
