import VerifiedSort.InsertionSort

/-!
# The specification pins down the answer

Is "sorted and a permutation" really the right specification? One way to check:
show that it has exactly one answer. If two lists are both sorted and are
permutations of each other, they are equal.

Consequence: *every* function meeting the specification computes the same thing
as `isort`. So a future merge sort or quicksort only needs to be proved sorted
and a permutation, and then it is automatically equal to insertion sort.
-/

namespace VerifiedSort

theorem sorted_perm_eq (l₁ l₂ : List Nat) (h₁ : Sorted l₁) (h₂ : Sorted l₂)
    (hp : List.Perm l₁ l₂) : l₁ = l₂ := by
  induction l₁ generalizing l₂ with
  | nil =>
    cases l₂ with
    | nil => rfl
    | cons b bs =>
      have := hp.length_eq
      simp at this
  | cons a as ih =>
    cases l₂ with
    | nil =>
      have := hp.length_eq
      simp at this
    | cons b bs =>
      unfold Sorted at h₁ h₂
      rw [List.pairwise_cons] at h₁ h₂
      -- Step 1: the heads agree. `a` occurs in `b :: bs`, so `a = b` or `b ≤ a`;
      -- symmetrically `b = a` or `a ≤ b`. Either way `a = b`.
      have ha : a ∈ b :: bs := hp.mem_iff.mp (List.mem_cons_self ..)
      have hb : b ∈ a :: as := hp.mem_iff.mpr (List.mem_cons_self ..)
      have hab : a = b := by
        rw [List.mem_cons] at ha hb
        rcases ha with ha | ha
        · exact ha
        · rcases hb with hb | hb
          · exact hb.symm
          · have h1 := h₂.1 a ha
            have h2 := h₁.1 b hb
            omega
      subst hab
      -- Step 2: cancel the common head and use the induction hypothesis.
      have htail : List.Perm as bs := (List.perm_cons a).mp hp
      rw [ih bs h₁.2 h₂.2 htail]

/-- Any sorting function that meets the specification agrees with `isort`. -/
theorem eq_isort_of_correct (f : List Nat → List Nat)
    (hsorted : ∀ l, Sorted (f l)) (hperm : ∀ l, List.Perm (f l) l) (l : List Nat) :
    f l = isort l :=
  sorted_perm_eq (f l) (isort l) (hsorted l) (isort_sorted l)
    ((hperm l).trans (isort_perm l).symm)

/-- Sorting an already sorted list changes nothing. -/
theorem isort_of_sorted (l : List Nat) (h : Sorted l) : isort l = l :=
  sorted_perm_eq (isort l) l (isort_sorted l) h (isort_perm l)

/-- Sorting twice is the same as sorting once. -/
theorem isort_idem (l : List Nat) : isort (isort l) = isort l :=
  isort_of_sorted (isort l) (isort_sorted l)

end VerifiedSort
