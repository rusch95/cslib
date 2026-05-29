/-
Copyright (c) 2026 Remy Rusch. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Remy Rusch
-/

module

public import Cslib.Foundations.Algebra.PartialMonoid

/-!
# Separation logic

This file provides a small semantic core for separation logic.

Assertions are predicates over resources. The separating conjunction is parameterised by a
separation algebra, represented relationally as a partial composition operation.

## Main definitions

* `SepAlg`: an alias for partial commutative monoids, used as separation algebras.
* `Assertion`: semantic assertions over resources.
* `emp`, `sep`, and `wand`: the basic separation-logic connectives.
* `Heap`: an extensional heap model `Loc → Option Val`.
* `Heap.pointsTo`: singleton heap assertions.

## Main results

* `emp_sep`, `sep_emp`, `sep_comm`, and `sep_assoc`: algebraic laws for separating conjunction.
* `sep_wand_apply` and `sep_entails_iff_entails_wand`: basic magic-wand laws.
* `Heap.exists_pointsTo_sep_of_ne`: disjoint points-to assertions are satisfiable.
* `Heap.not_exists_pointsTo_sep_same`: overlapping points-to assertions are unsatisfiable.
-/

@[expose] public section

namespace Cslib.Logic.Sep

universe u

/-- A separation algebra is a partial commutative monoid. -/
abbrev SepAlg := PartialCommMonoid

/-- A semantic assertion over resources of type `σ`. -/
abbrev Assertion (σ : Type u) := σ → Prop

/-- Assertion entailment. -/
def Entails (P Q : Assertion σ) : Prop :=
  ∀ h, P h → Q h

/-- Assertion equivalence. -/
def Equiv (P Q : Assertion σ) : Prop :=
  Entails P Q ∧ Entails Q P

/-- The empty-resource assertion. -/
def emp [SepAlg σ] : Assertion σ :=
  fun h => h = PartialMonoid.unit

/-- Separating conjunction. -/
def sep [SepAlg σ] (P Q : Assertion σ) : Assertion σ :=
  fun h => ∃ h₁ h₂, PartialMonoid.compose h₁ h₂ h ∧ P h₁ ∧ Q h₂

/-- Separating implication, also called magic wand. -/
def wand [SepAlg σ] (P Q : Assertion σ) : Assertion σ :=
  fun h => ∀ h' h'', PartialMonoid.compose h h' h'' → P h' → Q h''

@[inherit_doc] scoped infix:25 " ⊢ₛ " => Entails
@[inherit_doc] scoped infix:25 " ⊣⊢ₛ " => Equiv
@[inherit_doc] scoped notation "emp" => emp
@[inherit_doc] scoped infixr:35 " ∗ " => sep
@[inherit_doc] scoped infixr:30 " -∗ " => wand

namespace Entails

theorem refl (P : Assertion σ) : P ⊢ₛ P :=
  fun _ hp => hp

theorem trans {P Q R : Assertion σ} (hPQ : P ⊢ₛ Q) (hQR : Q ⊢ₛ R) : P ⊢ₛ R :=
  fun h hp => hQR h (hPQ h hp)

end Entails

namespace Equiv

theorem refl (P : Assertion σ) : P ⊣⊢ₛ P :=
  ⟨Entails.refl P, Entails.refl P⟩

theorem symm {P Q : Assertion σ} (h : P ⊣⊢ₛ Q) : Q ⊣⊢ₛ P :=
  ⟨h.2, h.1⟩

theorem trans {P Q R : Assertion σ} (hPQ : P ⊣⊢ₛ Q) (hQR : Q ⊣⊢ₛ R) : P ⊣⊢ₛ R :=
  ⟨Entails.trans hPQ.1 hQR.1, Entails.trans hQR.2 hPQ.2⟩

end Equiv

variable [SepAlg σ]

/-- `emp` is a left unit for separating conjunction. -/
theorem emp_sep (P : Assertion σ) : (emp ∗ P) ⊣⊢ₛ P := by
  constructor
  · intro h hp
    rcases hp with ⟨h₁, h₂, hc, hemp, hP⟩
    subst h₁
    have hh : h = h₂ := PartialMonoid.compose_unit_left_eq hc
    simpa [hh] using hP
  · intro h hP
    exact ⟨PartialMonoid.unit, h, PartialMonoid.unit_left h, rfl, hP⟩

/-- `emp` is a right unit for separating conjunction. -/
theorem sep_emp (P : Assertion σ) : (P ∗ emp) ⊣⊢ₛ P := by
  constructor
  · intro h hp
    rcases hp with ⟨h₁, h₂, hc, hP, hemp⟩
    subst h₂
    have hh : h = h₁ := PartialMonoid.compose_unit_right_eq hc
    simpa [hh] using hP
  · intro h hP
    exact ⟨h, PartialMonoid.unit, PartialMonoid.unit_right h, hP, rfl⟩

/-- Separating conjunction is commutative. -/
theorem sep_comm (P Q : Assertion σ) : (P ∗ Q) ⊣⊢ₛ (Q ∗ P) := by
  constructor
  · intro h hp
    rcases hp with ⟨h₁, h₂, hc, hP, hQ⟩
    exact ⟨h₂, h₁, PartialCommMonoid.comm hc, hQ, hP⟩
  · intro h hp
    rcases hp with ⟨h₁, h₂, hc, hQ, hP⟩
    exact ⟨h₂, h₁, PartialCommMonoid.comm hc, hP, hQ⟩

/-- Separating conjunction is associative. -/
theorem sep_assoc (P Q R : Assertion σ) : ((P ∗ Q) ∗ R) ⊣⊢ₛ (P ∗ (Q ∗ R)) := by
  constructor
  · intro h hp
    rcases hp with ⟨h₁₂, h₃, hc₁₂₃, hpq, hR⟩
    rcases hpq with ⟨h₁, h₂, hc₁₂, hP, hQ⟩
    rcases PartialMonoid.assoc_left hc₁₂ hc₁₂₃ with ⟨h₂₃, hc₂₃, hc₁₂₃'⟩
    exact ⟨h₁, h₂₃, hc₁₂₃', hP, ⟨h₂, h₃, hc₂₃, hQ, hR⟩⟩
  · intro h hp
    rcases hp with ⟨h₁, h₂₃, hc₁₂₃, hP, hqr⟩
    rcases hqr with ⟨h₂, h₃, hc₂₃, hQ, hR⟩
    rcases PartialMonoid.assoc_left (PartialCommMonoid.comm hc₂₃)
      (PartialCommMonoid.comm hc₁₂₃) with
      ⟨h₁₂, hc₂₁, hc₃₁₂⟩
    exact ⟨h₁₂, h₃, PartialCommMonoid.comm hc₃₁₂,
      ⟨h₁, h₂, PartialCommMonoid.comm hc₂₁, hP, hQ⟩, hR⟩

/-- Applying a separating implication to a matching separated resource. -/
theorem sep_wand_apply (P Q : Assertion σ) : (P ∗ (P -∗ Q)) ⊢ₛ Q := by
  intro h hp
  rcases hp with ⟨h₁, h₂, hc, hP, hW⟩
  exact hW h₁ h (PartialCommMonoid.comm hc) hP

/-- Separating implication is right adjoint to separating conjunction. -/
theorem sep_entails_iff_entails_wand {P Q R : Assertion σ} :
    (P ∗ Q ⊢ₛ R) ↔ (P ⊢ₛ Q -∗ R) := by
  constructor
  · intro hPQ h hP h' h'' hc hQ
    exact hPQ h'' ⟨h, h', hc, hP, hQ⟩
  · intro hW h hpq
    rcases hpq with ⟨h₁, h₂, hc, hP, hQ⟩
    exact hW h₁ hP h₂ h hc hQ

namespace Heap

variable (Loc Val : Type u)

/-- An extensional heap maps locations to optional values. -/
abbrev Model := Loc → Option Val

variable {Loc Val}

/-- The empty heap. -/
def empty : Model Loc Val :=
  fun _ => none

/-- A singleton heap. -/
def singleton [DecidableEq Loc] (l : Loc) (v : Val) : Model Loc Val :=
  fun l' => if l' = l then some v else none

/-- A heap containing two distinct locations. -/
def pair [DecidableEq Loc] (l₁ : Loc) (v₁ : Val) (l₂ : Loc) (v₂ : Val) : Model Loc Val :=
  fun l => if l = l₁ then some v₁ else if l = l₂ then some v₂ else none

@[simp]
theorem empty_apply (l : Loc) : (empty : Model Loc Val) l = none :=
  rfl

@[simp]
theorem singleton_apply_self [DecidableEq Loc] (l : Loc) (v : Val) :
    singleton l v l = some v := by
  simp [singleton]

@[simp]
theorem singleton_apply_of_ne [DecidableEq Loc] {l l' : Loc} (hne : l' ≠ l) (v : Val) :
    singleton l v l' = none := by
  simp [singleton, hne]

@[simp]
theorem pair_apply_left [DecidableEq Loc] (l₁ : Loc) (v₁ : Val) (l₂ : Loc) (v₂ : Val) :
    pair l₁ v₁ l₂ v₂ l₁ = some v₁ := by
  simp [pair]

@[simp]
theorem pair_apply_right [DecidableEq Loc] {l₁ l₂ : Loc} (hne : l₁ ≠ l₂) (v₁ v₂ : Val) :
    pair l₁ v₁ l₂ v₂ l₂ = some v₂ := by
  have hne' : l₂ ≠ l₁ := fun h => hne h.symm
  simp [pair, hne']

@[simp]
theorem pair_apply_of_ne [DecidableEq Loc] {l l₁ l₂ : Loc} (h₁ : l ≠ l₁) (h₂ : l ≠ l₂)
    (v₁ v₂ : Val) :
    pair l₁ v₁ l₂ v₂ l = none := by
  simp [pair, h₁, h₂]

namespace Cell

/-- Pointwise heap-cell composition. At most one side may own a value. -/
inductive Compose : Option Val → Option Val → Option Val → Prop where
  | none_left (b : Option Val) : Compose none b b
  | none_right (a : Val) : Compose (some a) none (some a)

namespace Compose

variable {a b c d : Option Val}

/-- Pointwise heap-cell composition is deterministic. -/
theorem unique : Compose a b c → Compose a b d → c = d := by
  intro hc hd
  cases hc <;> cases hd <;> rfl

/-- Pointwise heap-cell composition is commutative. -/
theorem comm : Compose a b c → Compose b a c
  | none_left none => none_left none
  | none_left (some v) => none_right v
  | none_right v => none_left (some v)

/-- Pointwise heap-cell composition is associative. -/
theorem assoc :
    Compose a b ab →
    Compose ab c abc →
    ∃ bc, Compose b c bc ∧ Compose a bc abc
  | none_left _, h => ⟨_, h, none_left _⟩
  | none_right a, none_right _ => ⟨none, none_left none, none_right a⟩

/-- Two occupied cells cannot be composed. -/
theorem not_some_some (v₁ v₂ : Val) (c : Option Val) :
    ¬ Compose (some v₁) (some v₂) c := by
  intro h
  cases h

/-- If the left cell is occupied, the right cell is empty and the result is the left cell. -/
theorem some_left {v : Val} {b c : Option Val} (h : Compose (some v) b c) :
    b = none ∧ c = some v := by
  cases h
  exact ⟨rfl, rfl⟩

/-- If the right cell is occupied, the left cell is empty and the result is the right cell. -/
theorem some_right {v : Val} {a c : Option Val} (h : Compose a (some v) c) :
    a = none ∧ c = some v := by
  cases h
  exact ⟨rfl, rfl⟩

end Compose

end Cell

/-- Heap composition is pointwise cell composition. -/
def Compose (h₁ h₂ h : Model Loc Val) : Prop :=
  ∀ l, Cell.Compose (h₁ l) (h₂ l) (h l)

/-- If the left heap has a value at a location, the right heap is empty there and the result keeps
that value. -/
theorem compose_lookup_left_some {h₁ h₂ h : Model Loc Val} (hc : Compose h₁ h₂ h) {l : Loc}
    {v : Val} (hv : h₁ l = some v) :
    h₂ l = none ∧ h l = some v := by
  have hcell := hc l
  rw [hv] at hcell
  exact Cell.Compose.some_left hcell

/-- If the right heap has a value at a location, the left heap is empty there and the result keeps
that value. -/
theorem compose_lookup_right_some {h₁ h₂ h : Model Loc Val} (hc : Compose h₁ h₂ h) {l : Loc}
    {v : Val} (hv : h₂ l = some v) :
    h₁ l = none ∧ h l = some v := by
  have hcell := hc l
  rw [hv] at hcell
  exact Cell.Compose.some_right hcell

/-- If the left heap is empty at a location, the result agrees with the right heap there. -/
theorem compose_lookup_left_none {h₁ h₂ h : Model Loc Val} (hc : Compose h₁ h₂ h) {l : Loc}
    (hv : h₁ l = none) :
    h l = h₂ l := by
  have hcell := hc l
  rw [hv] at hcell
  exact Cell.Compose.unique hcell (Cell.Compose.none_left (h₂ l))

/-- If the right heap is empty at a location, the result agrees with the left heap there. -/
theorem compose_lookup_right_none {h₁ h₂ h : Model Loc Val} (hc : Compose h₁ h₂ h) {l : Loc}
    (hv : h₂ l = none) :
    h l = h₁ l := by
  have hcell := hc l
  rw [hv] at hcell
  exact Cell.Compose.unique hcell (Cell.Compose.comm (Cell.Compose.none_left (h₁ l)))

instance : SepAlg (Model Loc Val) where
  unit := empty
  compose := Compose
  compose_unique := by
    intro h₁ h₂ h h' hc hd
    funext l
    exact Cell.Compose.unique (hc l) (hd l)
  unit_left := by
    intro h l
    exact Cell.Compose.none_left (h l)
  unit_right := by
    intro h l
    exact Cell.Compose.comm (Cell.Compose.none_left (h l))
  comm := by
    intro h₁ h₂ h hc l
    exact Cell.Compose.comm (hc l)
  assoc_left := by
    intro h₁ h₂ h₃ h₁₂ h hc₁₂ hc₁₂₃
    classical
    let h₂₃ : Model Loc Val := fun l =>
      Classical.choose (Cell.Compose.assoc (hc₁₂ l) (hc₁₂₃ l))
    refine ⟨h₂₃, ?_, ?_⟩
    · intro l
      exact (Classical.choose_spec (Cell.Compose.assoc (hc₁₂ l) (hc₁₂₃ l))).1
    · intro l
      exact (Classical.choose_spec (Cell.Compose.assoc (hc₁₂ l) (hc₁₂₃ l))).2
  assoc_right := by
    intro h₁ h₂ h₃ h₂₃ h hc₂₃ hc₁₂₃
    classical
    let h₁₂ : Model Loc Val := fun l =>
      Classical.choose (Cell.Compose.assoc (Cell.Compose.comm (hc₂₃ l))
        (Cell.Compose.comm (hc₁₂₃ l)))
    refine ⟨h₁₂, ?_, ?_⟩
    · intro l
      exact Cell.Compose.comm
        (Classical.choose_spec (Cell.Compose.assoc (Cell.Compose.comm (hc₂₃ l))
          (Cell.Compose.comm (hc₁₂₃ l)))).1
    · intro l
      exact Cell.Compose.comm
        (Classical.choose_spec (Cell.Compose.assoc (Cell.Compose.comm (hc₂₃ l))
          (Cell.Compose.comm (hc₁₂₃ l)))).2

/-- Singleton heap assertion. -/
def pointsTo [DecidableEq Loc] (l : Loc) (v : Val) : Assertion (Model Loc Val) :=
  fun h => h = singleton l v

@[inherit_doc] scoped infix:55 " ↦ₕ " => pointsTo

/-- A points-to assertion gives the stored value at its location. -/
theorem pointsTo_lookup [DecidableEq Loc] {l : Loc} {v : Val} {h : Model Loc Val}
    (hp : pointsTo l v h) :
    h l = some v := by
  rw [hp]
  simp

/-- A points-to assertion is empty away from its location. -/
theorem pointsTo_lookup_of_ne [DecidableEq Loc] {l l' : Loc} (hne : l' ≠ l) {v : Val}
    {h : Model Loc Val} (hp : pointsTo l v h) :
    h l' = none := by
  rw [hp]
  exact singleton_apply_of_ne hne v

/-- A heap cannot point to two different values at the same location. -/
theorem pointsTo_value_eq [DecidableEq Loc] {l : Loc} {v₁ v₂ : Val} {h : Model Loc Val}
    (hp₁ : pointsTo l v₁ h) (hp₂ : pointsTo l v₂ h) :
    v₁ = v₂ := by
  have hlookup : some v₁ = some v₂ := by
    rw [← pointsTo_lookup hp₁, pointsTo_lookup hp₂]
  simpa using hlookup

/-- Singleton heaps at different locations compose into the corresponding two-location heap. -/
theorem compose_singleton_singleton_of_ne [DecidableEq Loc] {l₁ l₂ : Loc} (hne : l₁ ≠ l₂)
    (v₁ v₂ : Val) :
    Compose (singleton l₁ v₁) (singleton l₂ v₂) (pair l₁ v₁ l₂ v₂) := by
  intro l
  by_cases h₁ : l = l₁
  · have h₂ : l ≠ l₂ := by
      intro h₂
      exact hne (h₁.symm.trans h₂)
    simpa [singleton, pair, h₁, h₂, hne] using Cell.Compose.none_right v₁
  · by_cases h₂ : l = l₂
    · have h₂₁ : l₂ ≠ l₁ := fun h => hne h.symm
      simpa [singleton, pair, h₁, h₂, h₂₁] using Cell.Compose.none_left (some v₂)
    · simpa [singleton, pair, h₁, h₂] using Cell.Compose.none_left (none : Option Val)

/-- Disjoint points-to assertions are satisfiable. -/
theorem exists_pointsTo_sep_of_ne [DecidableEq Loc] {l₁ l₂ : Loc} (hne : l₁ ≠ l₂)
    (v₁ v₂ : Val) : ∃ h, ((l₁ ↦ₕ v₁) ∗ (l₂ ↦ₕ v₂)) h := by
  exact ⟨pair l₁ v₁ l₂ v₂, singleton l₁ v₁, singleton l₂ v₂,
    compose_singleton_singleton_of_ne hne v₁ v₂, rfl, rfl⟩

/-- Separated points-to assertions must refer to distinct locations. -/
theorem sep_pointsTo_ne [DecidableEq Loc] {l₁ l₂ : Loc} {v₁ v₂ : Val} {h : Model Loc Val}
    (hp : ((l₁ ↦ₕ v₁) ∗ (l₂ ↦ₕ v₂)) h) :
    l₁ ≠ l₂ := by
  intro hloc
  rcases hp with ⟨h₁, h₂, hc, hp₁, hp₂⟩
  subst h₁
  subst h₂
  subst l₂
  have hcell : Cell.Compose (some v₁) (some v₂) (h l₁) := by
    simpa [singleton] using hc l₁
  exact Cell.Compose.not_some_some v₁ v₂ (h l₁) hcell

/-- A separated pair of singleton heaps is exactly the corresponding two-location heap. -/
theorem sep_pointsTo_eq_pair [DecidableEq Loc] {l₁ l₂ : Loc} {v₁ v₂ : Val}
    {h : Model Loc Val} (hp : ((l₁ ↦ₕ v₁) ∗ (l₂ ↦ₕ v₂)) h) :
    h = pair l₁ v₁ l₂ v₂ := by
  have hne := sep_pointsTo_ne hp
  rcases hp with ⟨h₁, h₂, hc, hp₁, hp₂⟩
  subst h₁
  subst h₂
  funext l
  exact Cell.Compose.unique (hc l) (compose_singleton_singleton_of_ne hne v₁ v₂ l)

/-- A separated pair of points-to assertions is characterised by distinct locations and the
two-location heap. -/
theorem sep_pointsTo_iff [DecidableEq Loc] {l₁ l₂ : Loc} {v₁ v₂ : Val} {h : Model Loc Val} :
    ((l₁ ↦ₕ v₁) ∗ (l₂ ↦ₕ v₂)) h ↔ l₁ ≠ l₂ ∧ h = pair l₁ v₁ l₂ v₂ := by
  constructor
  · intro hp
    exact ⟨sep_pointsTo_ne hp, sep_pointsTo_eq_pair hp⟩
  · rintro ⟨hne, rfl⟩
    exact ⟨singleton l₁ v₁, singleton l₂ v₂,
      compose_singleton_singleton_of_ne hne v₁ v₂, rfl, rfl⟩

/-- Overlapping points-to assertions are unsatisfiable. -/
theorem not_exists_pointsTo_sep_same [DecidableEq Loc] (l : Loc) (v₁ v₂ : Val) :
    ¬ ∃ h, ((l ↦ₕ v₁) ∗ (l ↦ₕ v₂)) h := by
  rintro ⟨h, hp⟩
  exact sep_pointsTo_ne hp rfl

end Heap

end Cslib.Logic.Sep
