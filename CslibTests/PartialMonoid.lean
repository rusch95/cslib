/-
Copyright (c) 2026 Remy Rusch. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Remy Rusch
-/

import Cslib.Foundations.Algebra.PartialMonoid
import Mathlib.Algebra.Group.Nat.Defs

/-! # Tests for partial monoids -/

namespace CslibTests

namespace PartialMonoid

open Cslib

example : Cslib.PartialMonoid Nat :=
  Cslib.PartialMonoid.ofMonoid Nat

example : Cslib.PartialCommMonoid Nat :=
  Cslib.PartialCommMonoid.ofCommMonoid Nat

example (m n k : Nat) :
    (Cslib.PartialMonoid.ofMonoid Nat).compose m n k ↔ m * n = k :=
  Iff.rfl

example (m n : Nat) :
    (Cslib.PartialMonoid.ofMonoid Nat).compose m n (m * n) :=
  rfl

example (m n : Nat) :
    @Cslib.PartialMonoid.Extends Nat (Cslib.PartialMonoid.ofMonoid Nat) m n ↔
      ∃ r, m * r = n :=
  Iff.rfl

section

local instance : Cslib.PartialCommMonoid Nat :=
  Cslib.PartialCommMonoid.ofCommMonoid Nat

example (m n : Nat) : Cslib.PartialMonoid.compose m n (m * n) :=
  rfl

example (m n : Nat) :
    Cslib.PartialMonoid.Compatible m n :=
  ⟨m * n, rfl⟩

example (m n : Nat) :
    Cslib.PartialMonoid.Compatible m n ↔ Cslib.PartialMonoid.Compatible n m :=
  Cslib.PartialCommMonoid.compatible_comm

example (m : Nat) : Cslib.PartialMonoid.Extends m m :=
  Cslib.PartialMonoid.extends_refl m

example : Cslib.PartialMonoid.Extends 2 6 :=
  ⟨3, rfl⟩

example :
    Cslib.PartialMonoid.Extends 2 6 →
      Cslib.PartialMonoid.Extends 6 30 →
        Cslib.PartialMonoid.Extends 2 30 :=
  Cslib.PartialMonoid.extends_trans

end

end PartialMonoid

end CslibTests
