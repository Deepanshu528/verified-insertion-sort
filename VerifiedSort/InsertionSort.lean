/-!
# Insertion sort, verified

What does it mean for a sorting function to be *correct*? Two things:

1. the output is sorted, and
2. the output is a permutation of the input (nothing added, dropped or duplicated).

Either property alone is not enough: `fun _ => []` always returns a sorted list,
and `id` always returns a permutation. We prove both for insertion sort on `Nat`.

We use Lean's built-in `List.Perm` (permutations) and `List.Pairwise`.
-/

namespace VerifiedSort

/-- Insert `x` into a list, before the first element that is `≥ x`. -/
def insertSorted (x : Nat) : List Nat → List Nat
  | [] => [x]
  | y :: ys => if x ≤ y then x :: y :: ys else y :: insertSorted x ys

def isort : List Nat → List Nat
  | [] => []
  | x :: xs => insertSorted x (isort xs)

#eval isort [5, 2, 9, 1, 5, 6]  -- [1, 2, 5, 5, 6, 9]

/-- A list is sorted when every element is `≤` every element after it. -/
def Sorted (l : List Nat) : Prop := List.Pairwise (· ≤ ·) l

/-! ## Part 1: the output is a permutation of the input -/

theorem insertSorted_perm (x : Nat) (l : List Nat) :
    List.Perm (insertSorted x l) (x :: l) := by
  induction l with
  | nil => exact List.Perm.refl _
  | cons y ys ih =>
    unfold insertSorted
    split
    · exact List.Perm.refl _
    · -- y :: insertSorted x ys  ~  y :: x :: ys  ~  x :: y :: ys
      exact (ih.cons y).trans (List.Perm.swap x y ys)

theorem isort_perm (l : List Nat) : List.Perm (isort l) l := by
  induction l with
  | nil => exact List.Perm.refl _
  | cons x xs ih =>
    -- insertSorted x (isort xs)  ~  x :: isort xs  ~  x :: xs
    exact (insertSorted_perm x (isort xs)).trans (ih.cons x)

/-- A consequence that is easy to state: membership is preserved. -/
theorem mem_isort (x : Nat) (l : List Nat) : x ∈ isort l ↔ x ∈ l :=
  (isort_perm l).mem_iff

theorem length_isort (l : List Nat) : (isort l).length = l.length :=
  (isort_perm l).length_eq

/-! ## Part 2: the output is sorted -/

/-- Inserting into a sorted list keeps it sorted. -/
theorem insertSorted_sorted (x : Nat) (l : List Nat) (h : Sorted l) :
    Sorted (insertSorted x l) := by
  induction l with
  | nil => simp [Sorted, insertSorted]
  | cons y ys ih =>
    unfold Sorted at h ⊢
    rw [List.pairwise_cons] at h
    obtain ⟨hy, hys⟩ := h
    unfold insertSorted
    split
    · -- x ≤ y: the result is x :: y :: ys
      next hxy =>
      rw [List.pairwise_cons]
      refine ⟨?_, List.pairwise_cons.mpr ⟨hy, hys⟩⟩
      intro z hz
      rw [List.mem_cons] at hz
      rcases hz with rfl | hz
      · exact hxy
      · exact Nat.le_trans hxy (hy z hz)
    · -- y < x: the result is y :: insertSorted x ys
      next hxy =>
      rw [List.pairwise_cons]
      refine ⟨?_, ih hys⟩
      intro z hz
      -- Every element of `insertSorted x ys` is either `x` or in `ys`.
      have hz' := (insertSorted_perm x ys).mem_iff.mp hz
      rw [List.mem_cons] at hz'
      rcases hz' with rfl | hz'
      · omega
      · exact hy z hz'

theorem isort_sorted (l : List Nat) : Sorted (isort l) := by
  induction l with
  | nil => exact List.Pairwise.nil
  | cons x xs ih => exact insertSorted_sorted x (isort xs) ih

/-! ## The full specification in one statement -/

theorem isort_correct (l : List Nat) : Sorted (isort l) ∧ List.Perm (isort l) l :=
  ⟨isort_sorted l, isort_perm l⟩

end VerifiedSort
