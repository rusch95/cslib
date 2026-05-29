/-
Copyright (c) 2026 Remy Rusch. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Remy Rusch
-/

module

public import Cslib.Init
public import Mathlib.Algebra.Group.Defs

/-!
# Partial monoids

This file defines partial monoids as monoids whose composition operation is represented by a
ternary relation.

A total Mathlib `Monoid` is a special case: `PartialMonoid.ofMonoid` takes
`compose a b c` to mean `a * b = c`.

## Main definitions

* `PartialMonoid`: a deterministic partial composition relation with a unit and associativity.
* `PartialCommMonoid`: a commutative partial monoid.
* `PartialMonoid.Compatible`: definedness of partial composition.
* `PartialMonoid.Extends`: resource extension by a frame.
* `PartialMonoid.ofMonoid`: the partial monoid induced by a total Mathlib `Monoid`.
* `PartialCommMonoid.ofCommMonoid`: the partial commutative monoid induced by a total Mathlib
  `CommMonoid`.
-/

@[expose] public section

namespace Cslib

universe u

/--
A partial monoid is a resource type with a unit and a deterministic partial composition relation.

The relation `compose a b c` says that `a` and `b` are compatible and compose to `c`.
-/
class PartialMonoid (M : Type u) where
  /-- The empty resource. -/
  unit : M
  /-- Partial composition of compatible resources. -/
  compose : M → M → M → Prop
  /-- Composition is deterministic when it is defined. -/
  compose_unique : ∀ {a b c c' : M}, compose a b c → compose a b c' → c = c'
  /-- The unit composes on the left. -/
  unit_left : ∀ a, compose unit a a
  /-- The unit composes on the right. -/
  unit_right : ∀ a, compose a unit a
  /-- Reassociate from the left. -/
  assoc_left :
    ∀ {a b c ab abc : M},
      compose a b ab →
      compose ab c abc →
      ∃ bc, compose b c bc ∧ compose a bc abc
  /-- Reassociate from the right. -/
  assoc_right :
    ∀ {a b c bc abc : M},
      compose b c bc →
      compose a bc abc →
      ∃ ab, compose a b ab ∧ compose ab c abc

namespace PartialMonoid

section Basic

variable [PartialMonoid M] {a b c ab bc x y : M}

/-- Two resources are compatible when their composition is defined. -/
def Compatible (a b : M) : Prop :=
  ∃ c, compose a b c

/-- `b` extends `a` when `b` is `a` composed with some frame/resource. -/
def Extends (a b : M) : Prop :=
  ∃ r, compose a r b

/-- Composing the unit on the left does not change the other resource. -/
theorem compose_unit_left_eq (h : compose unit a x) : x = a :=
  compose_unique h (unit_left a)

/-- Composing the unit on the right does not change the other resource. -/
theorem compose_unit_right_eq (h : compose a unit x) : x = a :=
  compose_unique h (unit_right a)

/-- The unit composes with itself. -/
theorem compose_unit_unit : compose unit unit (unit : M) :=
  unit_left unit

/-- A defined composition has a unique result. -/
theorem compose_existsUnique (h : compose a b c) : ∃! c, compose a b c :=
  ⟨c, h, fun _ h' => compose_unique h' h⟩

/-- Every resource extends itself. -/
theorem extends_refl (a : M) : Extends a a :=
  ⟨unit, unit_right a⟩

/-- A composition witnesses that the result extends the left input. -/
theorem extends_of_compose (h : compose a b c) : Extends a c :=
  ⟨b, h⟩

/-- Resource extension is transitive. -/
theorem extends_trans {a b c : M} (hab : Extends a b) (hbc : Extends b c) :
    Extends a c := by
  rcases hab with ⟨r, harb⟩
  rcases hbc with ⟨s, hbsc⟩
  rcases assoc_left harb hbsc with ⟨rs, _, harsc⟩
  exact ⟨rs, harsc⟩

/-- The two bracketings of three resources have the same result when both are defined. -/
theorem assoc_result_eq
    (hab : compose a b ab)
    (hleft : compose ab c x)
    (hbc : compose b c bc)
    (hright : compose a bc y) :
    x = y := by
  rcases assoc_left hab hleft with ⟨bc', hbc', hright'⟩
  have hbc_eq : bc' = bc := compose_unique hbc' hbc
  subst bc'
  exact compose_unique hright' hright

/-- Definedness of three-resource composition does not depend on bracketing. -/
theorem compatible_assoc_iff :
    (∃ ab abc, compose a b ab ∧ compose ab c abc) ↔
      (∃ bc abc, compose b c bc ∧ compose a bc abc) := by
  constructor
  · rintro ⟨ab, abc, hab, habc⟩
    rcases assoc_left hab habc with ⟨bc, hbc, habc'⟩
    exact ⟨bc, abc, hbc, habc'⟩
  · rintro ⟨bc, abc, hbc, habc⟩
    rcases assoc_right hbc habc with ⟨ab, hab, habc'⟩
    exact ⟨ab, abc, hab, habc'⟩

end Basic

/-- Every total Mathlib monoid induces a partial monoid. -/
@[reducible]
def ofMonoid (M : Type u) [Monoid M] : PartialMonoid M where
  unit := 1
  compose a b c := a * b = c
  compose_unique := by
    intro _ _ _ _ h h'
    exact h.symm.trans h'
  unit_left := by
    intro a
    simp
  unit_right := by
    intro a
    simp
  assoc_left := by
    intro a b c ab abc hab habc
    refine ⟨b * c, rfl, ?_⟩
    calc
      a * (b * c) = (a * b) * c := by rw [← mul_assoc]
      _ = ab * c := by rw [hab]
      _ = abc := habc
  assoc_right := by
    intro a b c bc abc hbc habc
    refine ⟨a * b, rfl, ?_⟩
    calc
      (a * b) * c = a * (b * c) := by rw [mul_assoc]
      _ = a * bc := by rw [hbc]
      _ = abc := habc

@[simp]
theorem ofMonoid_compose_iff [Monoid M] {a b c : M} :
    (ofMonoid M).compose a b c ↔ a * b = c :=
  Iff.rfl

/-- In the partial monoid induced by a total monoid, composition is total. -/
theorem ofMonoid_compose_mul [Monoid M] (a b : M) :
    (ofMonoid M).compose a b (a * b) :=
  rfl

@[simp]
theorem ofMonoid_extends_iff [Monoid M] {a b : M} :
    @Extends M (ofMonoid M) a b ↔ ∃ r, a * r = b :=
  Iff.rfl

end PartialMonoid

/-- A partial commutative monoid is a partial monoid with commutative composition. -/
class PartialCommMonoid (M : Type u) extends PartialMonoid M where
  /-- Partial composition is commutative. -/
  comm : ∀ {a b c : M}, compose a b c → compose b a c

namespace PartialCommMonoid

section Basic

variable [PartialCommMonoid M] {a b c : M}

/-- Compatibility is symmetric in a partial commutative monoid. -/
theorem compatible_comm : PartialMonoid.Compatible a b ↔ PartialMonoid.Compatible b a := by
  constructor
  · rintro ⟨c, hc⟩
    exact ⟨c, comm hc⟩
  · rintro ⟨c, hc⟩
    exact ⟨c, comm hc⟩

end Basic

/-- Every total Mathlib commutative monoid induces a partial commutative monoid. -/
@[reducible]
def ofCommMonoid (M : Type u) [CommMonoid M] : PartialCommMonoid M where
  toPartialMonoid := PartialMonoid.ofMonoid M
  comm := by
    intro a b c h
    change b * a = c
    simpa [mul_comm] using h

@[simp]
theorem ofCommMonoid_compose_iff [CommMonoid M] {a b c : M} :
    (ofCommMonoid M).compose a b c ↔ a * b = c :=
  Iff.rfl

end PartialCommMonoid

end Cslib
