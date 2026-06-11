/-
Copyright (c) 2026 Meta Platforms, Inc. and affiliates. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Rusch
-/

module

public import Cslib.Algorithms.Lean.TimeM
public import Mathlib.Data.Nat.Cast.Order.Ring
import Mathlib.Tactic.Linarith

/-!
# Quicksort on Lists

Quicksort with the first element as pivot, counting comparisons via
`TimeM ℕ`. The cost model charges one comparison per element in the
partition step; the implementation uses two filters, but the time is
the standard comparison count. Follows the Hoare partition scheme from
Sedgewick & Flajolet §1.5, adapted to functional lists.

## Main definitions

- `quickSort`: recursive quicksort returning `TimeM ℕ (List α)`

## Main results

- `quickSort_correct`: `quickSort` permutes the list into a sorted
  one.
- `quickSort_time_le`: The number of comparisons is at most
  `n(n-1)/2`.
- `time_quickSort_cons`: The per-input time decomposes as
  `T(pivot :: rest) = rest.length + T(le) + T(gt)`.
- `time_quickSort_map_strictMono`: The time cost is invariant under
  strictly monotone relabelings.

## References

* [Sedgewick, Flajolet, *An Introduction to the Analysis
  of Algorithms*][SedgewickFlajolet2013], §1.5
-/

@[expose] public section

set_option autoImplicit false

open List

namespace Cslib.Algorithms.Lean.TimeM

variable {α : Type} [LinearOrder α]

/-- Split a list into elements `≤ pivot` and elements `> pivot`. -/
def split (pivot : α) (xs : List α) : List α × List α :=
  (xs.filter (· ≤ pivot), xs.filter (! · ≤ pivot))

theorem split_fst_length (pivot : α) (xs : List α) :
    (split pivot xs).1.length ≤ xs.length :=
  length_filter_le _ _

theorem split_snd_length (pivot : α) (xs : List α) :
    (split pivot xs).2.length ≤ xs.length :=
  length_filter_le _ _

private theorem split_perm (pivot : α) (xs : List α) :
    (split pivot xs).1 ++ (split pivot xs).2 ~ xs := by
  simp only [split]
  induction xs with
  | nil => simp
  | cons x xs ih =>
    simp only [List.filter_cons]
    cases decide (x ≤ pivot) with
    | true => simpa using Perm.cons x ih
    | false =>
      simpa using (perm_cons_append_cons x ih.symm).symm

private theorem split_fst_le (pivot : α) (xs : List α)
    {x : α} (hx : x ∈ (split pivot xs).1) :
    x ≤ pivot := by
  simp only [split, List.mem_filter, decide_eq_true_eq]
    at hx
  exact hx.2

private theorem split_snd_gt (pivot : α) (xs : List α)
    {x : α} (hx : x ∈ (split pivot xs).2) :
    pivot < x := by
  simp only [split, List.mem_filter, Bool.not_eq_true',
    decide_eq_false_iff_not, not_le] at hx
  exact hx.2

/-- Quicksort using the first element as pivot, counting
comparisons. -/
def quickSort : List α → TimeM ℕ (List α)
  | [] => return []
  | pivot :: rest =>
    let parts := split pivot rest
    let sortedLe := quickSort parts.1
    let sortedGt := quickSort parts.2
    ⟨sortedLe.ret ++ [pivot] ++ sortedGt.ret,
     rest.length + sortedLe.time + sortedGt.time⟩
termination_by xs => xs.length
decreasing_by
  all_goals simp_wf
  · exact Nat.lt_succ_of_le (split_fst_length _ _)
  · exact Nat.lt_succ_of_le (split_snd_length _ _)

@[simp]
theorem quickSort_nil :
    quickSort (α := α) [] = pure [] := by
  simp [quickSort]

@[simp]
theorem ret_quickSort_nil :
    ⟪quickSort (α := α) []⟫ = [] := by
  simp

theorem ret_quickSort_cons (pivot : α) (rest : List α) :
    ⟪quickSort (pivot :: rest)⟫ =
      ⟪quickSort (split pivot rest).1⟫ ++ [pivot] ++
      ⟪quickSort (split pivot rest).2⟫ := by
  simp [quickSort]

section Correctness

/-- The output of quicksort is a permutation of the input. -/
theorem quickSort_perm : ∀ (xs : List α),
    ⟪quickSort xs⟫ ~ xs
  | [] => by simp
  | pivot :: rest => by
    rw [ret_quickSort_cons]
    have ih_le := quickSort_perm (split pivot rest).1
    have ih_gt := quickSort_perm (split pivot rest).2
    have h1 : ⟪quickSort (split pivot rest).1⟫ ++
        [pivot] ++ ⟪quickSort (split pivot rest).2⟫ ~
        (split pivot rest).1 ++ [pivot] ++
        (split pivot rest).2 :=
      Perm.append (Perm.append ih_le (Perm.refl _)) ih_gt
    have h2 : (split pivot rest).1 ++ [pivot] ++
        (split pivot rest).2 ~ pivot :: rest := by
      rw [List.append_assoc, List.singleton_append]
      calc (split pivot rest).1 ++ pivot ::
              (split pivot rest).2
          ~ pivot :: ((split pivot rest).1 ++
              (split pivot rest).2) := perm_middle
        _ ~ pivot :: rest :=
            (split_perm pivot rest).cons pivot
    exact Perm.trans h1 h2
termination_by xs => xs.length
decreasing_by
  all_goals simp_wf
  · exact Nat.lt_succ_of_le (split_fst_length _ _)
  · exact Nat.lt_succ_of_le (split_snd_length _ _)

/-- The output of quicksort is sorted. -/
theorem quickSort_sorted : ∀ (xs : List α),
    Pairwise (· ≤ ·) ⟪quickSort xs⟫
  | [] => by simp
  | pivot :: rest => by
    rw [ret_quickSort_cons]
    have ih_le :=
      quickSort_sorted (split pivot rest).1
    have ih_gt :=
      quickSort_sorted (split pivot rest).2
    apply List.pairwise_append.mpr
    refine ⟨?_, ?_, ?_⟩
    · apply List.pairwise_append.mpr
      refine ⟨ih_le, List.pairwise_singleton _ _, ?_⟩
      intro a ha _ hb
      simp only [List.mem_singleton] at hb; subst hb
      exact split_fst_le _ rest
        ((quickSort_perm _).mem_iff.mp ha)
    · exact ih_gt
    · intro a ha b hb
      have hb' := split_snd_gt _ rest
        ((quickSort_perm _).mem_iff.mp hb)
      rcases List.mem_append.mp ha with ha' | ha'
      · exact le_trans
            (split_fst_le _ rest
              ((quickSort_perm _).mem_iff.mp ha'))
            (le_of_lt hb')
      · simp only [List.mem_singleton] at ha'
        subst ha'
        exact le_of_lt hb'
termination_by xs => xs.length
decreasing_by
  all_goals simp_wf
  · exact Nat.lt_succ_of_le (split_fst_length _ _)
  · exact Nat.lt_succ_of_le (split_snd_length _ _)

/-- Quicksort is functionally correct. -/
theorem quickSort_correct (xs : List α) :
    Pairwise (· ≤ ·) ⟪quickSort xs⟫ ∧ ⟪quickSort xs⟫ ~ xs :=
  ⟨quickSort_sorted xs, quickSort_perm xs⟩

/-- Quicksort preserves list length. -/
@[simp]
theorem quickSort_same_length (xs : List α) :
    ⟪quickSort xs⟫.length = xs.length :=
  (quickSort_perm xs).length_eq

end Correctness

section TimeComplexity

@[simp]
theorem time_quickSort_nil :
    (quickSort (α := α) []).time = 0 := by
  simp

/-- For one concrete nonempty input, the time is the partition cost
`rest.length` plus the times of the two recursive calls. -/
theorem time_quickSort_cons (pivot : α)
    (rest : List α) :
    (quickSort (pivot :: rest)).time =
      rest.length +
      (quickSort (split pivot rest).1).time +
      (quickSort (split pivot rest).2).time := by
  simp [quickSort]

omit [LinearOrder α] in
private theorem filter_length_add (p : α → Bool)
    (l : List α) :
    (l.filter p).length + (l.filter (!p ·)).length =
      l.length := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    simp only [List.filter_cons]
    cases p x <;> simp_all <;> omega

private theorem quad_bound (n a b ta tb : ℕ)
    (hab : a + b = n)
    (ha : 2 * ta ≤ a * (a - 1))
    (hb : 2 * tb ≤ b * (b - 1)) :
    2 * (n + ta + tb) ≤ (n + 1) * n := by
  subst n
  cases a with
  | zero =>
    cases b with
    | zero => omega
    | succ b =>
      simp at ha hb ⊢
      nlinarith [ha, hb]
  | succ a =>
    cases b with
    | zero =>
      simp at ha hb ⊢
      nlinarith [ha, hb]
    | succ b =>
      simp at ha hb ⊢
      nlinarith [ha, hb, Nat.zero_le (a * b)]

/-- The number of comparisons is at most `n(n-1)/2`. -/
theorem quickSort_time_le :
    ∀ (xs : List α),
    2 * (quickSort xs).time ≤
      xs.length * (xs.length - 1)
  | [] => by simp
  | pivot :: rest => by
    rw [time_quickSort_cons]
    have ih1 := quickSort_time_le (split pivot rest).1
    have ih2 := quickSort_time_le (split pivot rest).2
    simp only [List.length_cons]
    have hab : (split pivot rest).1.length +
        (split pivot rest).2.length = rest.length := by
      simp only [split]
      exact filter_length_add (· ≤ pivot) rest
    exact quad_bound rest.length _ _ _ _ hab ih1 ih2
termination_by xs => xs.length
decreasing_by
  all_goals simp_wf
  · exact Nat.lt_succ_of_le (split_fst_length _ _)
  · exact Nat.lt_succ_of_le (split_snd_length _ _)

end TimeComplexity

section MonotoneInvariance

variable {β : Type} [LinearOrder β]

/-- Split commutes with strictly monotone maps. -/
theorem split_map_strictMono {φ : α → β}
    (hφ : StrictMono φ) (pivot : α) (xs : List α) :
    split (φ pivot) (xs.map φ) =
      ((split pivot xs).1.map φ,
       (split pivot xs).2.map φ) := by
  induction xs with
  | nil => simp [split]
  | cons x xs ih =>
    simp only [split, List.map_cons, List.filter_cons]
      at ih ⊢
    have : decide (φ x ≤ φ pivot) = decide (x ≤ pivot) :=
      by simp [hφ.le_iff_le]
    rw [this]; split <;> simp_all

/-- The time cost of `quickSort` is invariant under strictly
monotone maps. This is because the comparison structure depends
only on relative order, not on the actual values. -/
theorem time_quickSort_map_strictMono {φ : α → β}
    (hφ : StrictMono φ) :
    ∀ (xs : List α),
    (quickSort (xs.map φ)).time = (quickSort xs).time
  | [] => by simp
  | pivot :: rest => by
    simp only [List.map_cons, time_quickSort_cons,
      List.length_map, split_map_strictMono hφ]
    congr 1
    · congr 1
      exact time_quickSort_map_strictMono hφ _
    · exact time_quickSort_map_strictMono hφ _
termination_by xs => xs.length
decreasing_by
  all_goals simp_wf
  · exact Nat.lt_succ_of_le (split_fst_length _ _)
  · exact Nat.lt_succ_of_le (split_snd_length _ _)

end MonotoneInvariance

example : ⟪quickSort [3, 1, 2]⟫ = [1, 2, 3] := by
  simp [quickSort, split, List.filter]

end Cslib.Algorithms.Lean.TimeM
