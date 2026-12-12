import Axes

noncomputable section
open scoped Classical Topology
open Filter MeasureTheory
namespace Fibre

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Number of initial scores tied on x and zero. -/
def firstSeen (x : E) : List (E →ₗ[ℝ] ℝ) → ℕ
  | [] => 0
  | f :: w => if f x = 0 then firstSeen x w + 1 else 0

theorem seen {x : E} {w : List (E →ₗ[ℝ] ℝ)} (h : ¬ Pass w x) :
    firstSeen x w < w.length := by
  induction w with
  | nil => exact (h trivial).elim
  | cons f w ih =>
    by_cases e : f x = 0
    · simpa only [firstSeen, e, if_true, List.length_cons, Nat.add_lt_add_iff_right] using
        ih (fun hx => h ⟨e.le, fun _ => hx⟩)
    · simp [firstSeen,e]

def spike (x y : E) (n : ℕ) : E :=
  (((n:ℝ)+1)^2)⁻¹ • (((n:ℝ)+1) • x - y)

theorem precedence {w : List (E →ₗ[ℝ] ℝ)} {x y : E}
    (hx : ¬ Pass w x) (h : ∀ n, Pass w (spike x y n)) :
    firstSeen y w < firstSeen x w := by
  have raw : ∀ n : ℕ, Pass w (((n:ℝ)+1) • x - y) :=
    fun n => (Pass.scale (by positivity : 0 < (((n:ℝ)+1)^2)⁻¹)).mp (h n)
  clear h
  induction w with
  | nil => exact (hx trivial).elim
  | cons f w ih =>
    have le : ∀ n : ℕ, ((n:ℝ)+1) * f x ≤ f y := by
      intro n
      have h0 : f (((n:ℝ)+1) • x - y) ≤ 0 := (raw n).1
      rwa [map_sub, map_smul, smul_eq_mul, sub_nonpos] at h0
    have hz : f x = 0 := by
      refine le_antisymm (le_of_not_gt ?_) (le_of_not_gt fun hr =>
        hx ⟨hr.le, fun hh => (hr.ne hh).elim⟩)
      intro hp
      obtain ⟨n, hn⟩ := exists_nat_gt (f y / f x)
      have lt := (div_lt_iff₀ hp).mp hn
      nlinarith [le n]
    by_cases j : f y = 0
    · have lower := ih (fun hx' => hx ⟨hz.le, fun _ => hx'⟩)
        (fun n => (raw n).2 (by rw [map_sub, map_smul, hz, j, smul_zero, sub_zero]))
      simpa [firstSeen,hz,j] using lower
    · simp [firstSeen,hz,j]

variable {n : ℕ}

def spikes (n : ℕ) : Set (Fin n → ℝ) :=
  {v | v = 0 ∨ ∃ (i j : Fin n) (k : ℕ), j.val = i.val + 1 ∧ v = spike (axis i) (axis j) k}

theorem need_all {w : List ((Fin n → ℝ) →ₗ[ℝ] ℝ)}
    (hs : ∀ x ∈ spikes n, Pass w x) (hr : ∀ i : Fin n, ¬ Pass w (axis i)) :
    n ≤ w.length := by
  have aux : ∀ k : ℕ, ∀ h : k < n, firstSeen (axis (⟨k,h⟩ : Fin n)) w + k < w.length := by
    intro k
    induction k with
    | zero => exact fun h => seen (hr ⟨0,h⟩)
    | succ k ih =>
      intro h
      have hk : k < n := by omega
      let i : Fin n := ⟨k,hk⟩
      let j : Fin n := ⟨k+1,h⟩
      have lower : firstSeen (axis j) w < firstSeen (axis i) w :=
        precedence (hr i) (fun m => hs _ (Or.inr ⟨i,j,m,rfl,rfl⟩))
      have up : firstSeen (axis i) w + k < w.length := ih hk
      change firstSeen (axis j) w + (k+1) < w.length
      omega
  by_contra! hn
  have := aux w.length hn
  omega

def desc (n : ℕ) : Set (Fin n → ℝ) :=
  {v | v = 0 ∨ ∃ i, v i < 0 ∧ ∀ j, i < j → v j = 0}

theorem desc_add {v w : Fin n → ℝ} (h : v ∈ desc n) (k : w ∈ desc n) :
    v + w ∈ desc n := by
  rcases h with rfl|⟨i, hi, h⟩
  · simpa using k
  rcases k with rfl|⟨j, hj, k⟩
  · simpa using (show v ∈ desc n from Or.inr ⟨i,hi,h⟩)
  right
  rcases lt_trichotomy i j with hl|rfl|hl
  · exact ⟨j, by simpa [h j hl] using hj, fun m hm => by simp [h m (hl.trans hm), k m hm]⟩
  · exact ⟨i, add_neg hi hj, fun m hm => by simp [h m hm, k m hm]⟩
  · exact ⟨i, by simpa [k i hl] using hi, fun m hm => by simp [k m (hl.trans hm), h m hm]⟩

theorem desc_smul {t : ℝ} (ht : 0 ≤ t) {v : Fin n → ℝ} (h : v ∈ desc n) : t • v ∈ desc n := by
  rcases ht.eq_or_lt with rfl|hp
  · exact Or.inl (zero_smul _ _)
  rcases h with rfl|⟨i, hi, hv⟩
  · exact Or.inl (smul_zero _)
  exact Or.inr ⟨i, mul_neg_of_pos_of_neg hp hi, fun j hj => by simp [hv j hj]⟩

theorem spikes_maximal (n : ℕ) : Certified (convexHull ℝ (spikes n)) 0 := by
  have sub : spikes n ⊆ desc n := by
    rintro _ (rfl|⟨i,j,k,h,rfl⟩)
    · exact Or.inl rfl
    have ij : i < j := Fin.lt_def.mpr (by omega)
    unfold spike
    refine desc_smul (by positivity) (Or.inr ⟨j, ?_, ?_⟩)
    · simp [axis, ij.ne']
    · intro m hm
      simp [axis, hm.ne', (ij.trans hm).ne']
  have hc : Convex ℝ (desc n) := fun _ hx _ hy _ _ hr ht _ =>
    desc_add (desc_smul hr hx) (desc_smul ht hy)
  refine (certified_iff (convex_convexHull ℝ _) _).mpr
    ⟨subset_convexHull ℝ _ (Or.inl rfl), fun v hv h => ?_⟩
  rcases convexHull_min sub hc hv with e|⟨i,hi,_⟩
  · exact e
  · exact (hi.not_ge (h i)).elim

/-- The |J| bound is attained. The input set may even be compact and countable. -/
theorem tight (n : ℕ) :
    ∃ w : List ((Fin n → ℝ) →ₗ[ℝ] ℝ), w.length = n ∧
      (∀ x ∈ convexHull ℝ (spikes n), Pass w x) ∧ ∀ i : Fin n, ¬ Pass w (axis i) := by
  obtain ⟨_, w, len, cut, rej⟩ := spikes_maximal n
  simp only [sub_zero] at cut
  rw [Fintype.card_fin] at len
  exact ⟨w, le_antisymm len (need_all (fun x h => cut x (subset_convexHull ℝ _ h)) rej), cut, rej⟩

end Fibre
end
#print axioms Fibre.precedence
#print axioms Fibre.need_all
#print axioms Fibre.tight
