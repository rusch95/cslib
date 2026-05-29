/-
Copyright (c) 2026 Remy Rusch. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Remy Rusch
-/

import Cslib.Logics.Separation.Basic

namespace CslibTests

namespace Separation

open Cslib.Logic.Sep
open scoped Cslib.Logic.Sep

abbrev TestHeap := Heap.Model Nat Nat

example : Heap.singleton 0 7 0 = some 7 := by
  simp

example : Heap.singleton 0 7 1 = none := by
  exact Heap.singleton_apply_of_ne (by decide) 7

example : Heap.pair 0 1 2 3 2 = some 3 := by
  exact Heap.pair_apply_right (by decide) 1 3

example {h₁ h₂ h : TestHeap} (hc : Heap.Compose h₁ h₂ h) (hv : h₁ 0 = some 5) :
    h₂ 0 = none ∧ h 0 = some 5 :=
  Heap.compose_lookup_left_some hc hv

example (P : Assertion TestHeap) : (emp ∗ P) ⊣⊢ₛ P :=
  emp_sep P

example (P : Assertion TestHeap) : (P ∗ emp) ⊣⊢ₛ P :=
  sep_emp P

example (P Q : Assertion TestHeap) : (P ∗ Q) ⊣⊢ₛ (Q ∗ P) :=
  sep_comm P Q

example (P Q R : Assertion TestHeap) : ((P ∗ Q) ∗ R) ⊣⊢ₛ (P ∗ (Q ∗ R)) :=
  sep_assoc P Q R

example (P Q : Assertion TestHeap) : (P ∗ (P -∗ Q)) ⊢ₛ Q :=
  sep_wand_apply P Q

example : ∃ h : TestHeap, ((Heap.pointsTo 0 1) ∗ (Heap.pointsTo 1 2)) h :=
  Heap.exists_pointsTo_sep_of_ne (by decide) 1 2

example {v₁ v₂ : Nat} {h : TestHeap}
    (hp₁ : Heap.pointsTo 0 v₁ h) (hp₂ : Heap.pointsTo 0 v₂ h) : v₁ = v₂ :=
  Heap.pointsTo_value_eq hp₁ hp₂

example {h : TestHeap} (hp : ((Heap.pointsTo 0 1) ∗ (Heap.pointsTo 1 2)) h) :
    0 ≠ 1 :=
  Heap.sep_pointsTo_ne hp

example {h : TestHeap} (hp : ((Heap.pointsTo 0 1) ∗ (Heap.pointsTo 1 2)) h) :
    h = Heap.pair 0 1 1 2 :=
  Heap.sep_pointsTo_eq_pair hp

example {h : TestHeap} :
    ((Heap.pointsTo 0 1) ∗ (Heap.pointsTo 1 2)) h ↔
      0 ≠ 1 ∧ h = Heap.pair 0 1 1 2 :=
  Heap.sep_pointsTo_iff

example : ¬ ∃ h : TestHeap, ((Heap.pointsTo 0 1) ∗ (Heap.pointsTo 0 2)) h :=
  Heap.not_exists_pointsTo_sep_same 0 1 2

end Separation

end CslibTests
