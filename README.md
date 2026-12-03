# verified-insertion-sort: a sorting algorithm with a correctness proof

Level: **intermediate** (project 2 of 3 in a Lean 4 learning series)

> **About this repository.** Created in December 2026 as study material.
> The code and explanations were written with AI assistance (Claude).
> I am working through it to learn Lean 4; it does not represent earlier
> Lean experience.

## What is proved

Insertion sort on `List Nat` is correct, meaning both:

1. **Sorted:** the output is in non-decreasing order.
2. **Permutation:** the output has exactly the same elements as the input,
   with the same multiplicities.

Either property alone is too weak: `fun _ => []` is always sorted, and `id`
always returns a permutation.

Then we show the specification has exactly one answer, so it is the *right*
specification.

| File | Theorem | Statement |
|---|---|---|
| `VerifiedSort/InsertionSort.lean` | `isort_perm` | `isort l` is a permutation of `l` |
| | `isort_sorted` | `isort l` is sorted |
| | `isort_correct` | both together |
| | `mem_isort`, `length_isort` | consequences: same members, same length |
| `VerifiedSort/Uniqueness.lean` | `sorted_perm_eq` | two sorted lists that are permutations of each other are equal |
| | `eq_isort_of_correct` | **any** function that is sorted + permutation equals `isort` |
| | `isort_of_sorted`, `isort_idem` | sorting a sorted list does nothing; sorting twice = once |

All proofs compile with no `sorry`.

## Ideas to study here

1. **Writing a specification.** `Sorted` is defined with Lean's `List.Pairwise (· ≤ ·)`,
   and permutations use Lean's `List.Perm`.
2. **Proving the permutation part first.** `insertSorted_perm` is then reused
   inside the sortedness proof to learn which elements can appear in
   `insertSorted x ys`.
3. **Case splits on `if`.** `unfold insertSorted` followed by `split` gives one
   goal per branch, and `next h =>` names the branch condition.
4. **Chaining permutations** with `List.Perm.trans`, `List.Perm.cons` and `List.Perm.swap`.
5. **Uniqueness by induction on two lists:** match up the heads using antisymmetry
   of `≤`, then cancel them (`List.perm_cons`).

## Setup

1. Install Lean with elan: <https://lean-lang.org/install/>.
   The VS Code extension "Lean 4" is recommended.
2. Clone and build:
   ```
   git clone https://github.com/Deepanshu528/verified-insertion-sort.git
   cd verified-insertion-sort
   lake build
   ```
   Lean `v4.36.0` (see `lean-toolchain`) is fetched automatically. No Mathlib needed.

**Windows note:** if the build fails with `failed to create file` or
`no such file or directory … setup.json`, the folder path is too long. Clone
into a short path such as `C:\lean\verified-insertion-sort`.

### Checking there is no `sorry`

```
lake env lean AxiomCheck.lean
```
Expected output lists only `propext`, `Quot.sound` and `Classical.choice`
(Lean's standard axioms). A proof that used `sorry` would list `sorryAx`.

## Exercises

- Generalize from `Nat` to any type with a decidable total order.
- Implement merge sort, prove it sorted and a permutation, and use
  `eq_isort_of_correct` to conclude it equals `isort`.
- Prove that `isort` is stable when sorting pairs by their first component.
