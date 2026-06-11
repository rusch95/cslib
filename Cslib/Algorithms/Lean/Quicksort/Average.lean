/-
Copyright (c) 2026 Meta Platforms, Inc. and affiliates. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Rusch
-/

module

public import Cslib.Algorithms.Lean.Quicksort.Basic
public import Mathlib.GroupTheory.Perm.Fin
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Order.Field.Rat
public import Mathlib.Data.List.FinRange
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.EquivFin
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.NumberTheory.Harmonic.EulerMascheroni
public import Mathlib.Order.Hom.PowersetCard
public import Mathlib.Analysis.Asymptotics.AsymptoticEquivalent
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
meta import Mathlib.Tactic.FieldSimp

/-!
# Quicksort Average-Case Theorem

The average number of comparisons made by `quickSort` over all
`n!` permutations of `n` distinct elements equals
`qsortCompares n = 2(n+1)·H(n) − 4n ~ 2n·ln(n)`.

## Main results

- `qsortCompares_avg_recurrence`: the closed form satisfies the
  average-case recurrence
- `qsortCompares_unique`: the recurrence has a unique solution
- `qsortCompares_isEquivalent_two_mul_natCast_mul_log`: the closed
  form is asymptotic to `2 * n * log n`
- `avgQsortTime_eq`: the average equals `qsortCompares n`
- `avgQsortTime_isEquivalent_two_mul_natCast_mul_log`: the average is
  asymptotic to `2 * n * log n`
- `avgQsortTime_isTheta_natCast_mul_log`: the average running time is
  `Θ(n * log n)`
- `avgQsortTime_recurrence`: the implementation satisfies the
  average-case recurrence
- `avgQsortTime_eq_partition_average`: the same recurrence in
  expected-value form
-/

@[expose] public section

set_option autoImplicit false

open Filter Finset Equiv List Asymptotics
open scoped Topology

namespace Cslib.Algorithms.Lean

private theorem cast_succ_ne_zero (n : ℕ) :
    (↑n + 1 : ℚ) ≠ 0 :=
  ne_of_gt (by exact_mod_cast Nat.succ_pos n)

/-- The expected number of comparisons for quicksort
(first-element pivot, `n−1` partition comparisons) on `n` distinct
elements in random order. -/
def qsortCompares (n : ℕ) : ℚ :=
  2 * (↑n + 1) * harmonic n - 4 * ↑n

@[simp]
theorem qsortCompares_zero : qsortCompares 0 = 0 := by
  simp [qsortCompares]

@[simp]
theorem qsortCompares_one : qsortCompares 1 = 0 := by
  simp [qsortCompares, harmonic]; ring

/-- Sum of the closed form: `2·∑_{k<n} C(k)`. -/
private theorem sum_qsortCompares (n : ℕ) :
    2 * ∑ k ∈ range n, qsortCompares k =
      2 * ↑n * (↑n + 1) * harmonic n -
        5 * ↑n * ↑n + ↑n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, mul_add, ih]
    simp only [qsortCompares, harmonic_succ]
    have := cast_succ_ne_zero n
    field_simp
    push_cast
    ring

/-- The average-case recurrence:
`n · C(n) = n(n−1) + 2 · ∑_{k<n} C(k)`.

This expresses: the average time to sort `n` elements equals
`(n−1)` partition comparisons plus, averaging over pivot ranks
`k ∈ {0,…,n−1}`, the sum `C(k) + C(n−1−k)`. By symmetry the
double sum is `2 · ∑ C(k)`, giving this recurrence after
multiplying through by `n`. -/
theorem qsortCompares_avg_recurrence (n : ℕ) :
    ↑n * qsortCompares n =
      ↑n * (↑n - 1) +
        2 * ∑ k ∈ range n, qsortCompares k := by
  rw [qsortCompares]
  have h := sum_qsortCompares n
  linarith

/-- The simplified recurrence:
`n · C(n) = (n+1) · C(n−1) + 2(n−1)` for `n ≥ 1`. -/
private theorem qsortCompares_simplified_recurrence (n : ℕ)
    (hn : 0 < n) :
    ↑n * qsortCompares n =
      (↑n + 1) * qsortCompares (n - 1) +
        2 * (↑n - 1) := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  simp only [qsortCompares, harmonic_succ]
  have := cast_succ_ne_zero n
  field_simp
  push_cast
  ring

/-- The quicksort recurrence has a unique solution: any `f` with
`f(0) = 0` and `n·f(n) = n(n−1) + 2·∑_{k<n} f(k)` for all
`n ≥ 1` equals `qsortCompares`.

This is the uniqueness theorem used to identify an implementation's
average-time function with the closed form once that average has
been shown to satisfy the recurrence. -/
theorem qsortCompares_unique (f : ℕ → ℚ) (hf0 : f 0 = 0)
    (hf : ∀ n, 0 < n →
      ↑n * f n =
        ↑n * (↑n - 1) + 2 * ∑ k ∈ range n, f k) :
    ∀ n, f n = qsortCompares n := by
  intro n
  induction n using Nat.strongRecOn with
  | _ n ih =>
  match n with
  | 0 => simp [hf0]
  | n + 1 =>
    have hn1 := hf (n + 1) (Nat.succ_pos n)
    rw [Finset.sum_range_succ] at hn1
    have hsum : ∑ k ∈ range n, f k =
        ∑ k ∈ range n, qsortCompares k :=
      Finset.sum_congr rfl (fun k hk =>
        ih k (Finset.mem_range.mp hk |>.trans_le
          (Nat.le_succ n)))
    have hfn : f n = qsortCompares n :=
      ih n (Nat.lt_succ_of_le le_rfl)
    rw [hfn, hsum] at hn1
    have hqsc := qsortCompares_avg_recurrence (n := n + 1)
    rw [Finset.sum_range_succ] at hqsc
    have hne : (↑(n + 1) : ℚ) ≠ 0 := by
      exact_mod_cast Nat.succ_ne_zero n
    exact mul_left_cancel₀ hne (by linarith)

private theorem harmonic_isEquivalent_log :
    (fun n : ℕ => ((harmonic n : ℚ) : ℝ)) ~[atTop]
      (fun n : ℕ => Real.log (n : ℝ)) := by
  rw [Asymptotics.IsEquivalent]
  have hO :
      (fun n : ℕ => ((harmonic n : ℚ) : ℝ) -
        Real.log (n : ℝ)) =O[atTop] (fun _ : ℕ => (1 : ℝ)) := by
    exact isBigO_const_of_tendsto Real.tendsto_harmonic_sub_log one_ne_zero
  have hlog : Tendsto (fun n : ℕ => Real.log (n : ℝ)) atTop atTop := by
    exact Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have h1 : (fun _ : ℕ => (1 : ℝ)) =o[atTop]
      (fun n : ℕ => Real.log (n : ℝ)) := by
    exact isLittleO_const_left.mpr
      (Or.inr (tendsto_norm_atTop_atTop.comp hlog))
  exact hO.trans_isLittleO h1

private theorem natCast_add_one_isEquivalent_natCast :
    (fun n : ℕ => (n : ℝ) + 1) ~[atTop]
      (fun n : ℕ => (n : ℝ)) := by
  have hnat : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop
  have hnorm : Tendsto (norm ∘ fun n : ℕ => (n : ℝ)) atTop atTop := by
    exact tendsto_norm_atTop_atTop.comp hnat
  simpa [Function.comp_def, add_comm] using
    (Asymptotics.IsEquivalent.refl
      (u := fun n : ℕ => (n : ℝ))).const_add_of_norm_tendsto_atTop
        (c := 1) hnorm

private theorem natCast_isLittleO_natCast_mul_log :
    (fun n : ℕ => (n : ℝ)) =o[atTop]
      (fun n : ℕ => (n : ℝ) * Real.log (n : ℝ)) := by
  have hlog : Tendsto (fun n : ℕ => Real.log (n : ℝ)) atTop atTop := by
    exact Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hone : (fun _ : ℕ => (1 : ℝ)) =o[atTop]
      (fun n : ℕ => Real.log (n : ℝ)) := by
    exact isLittleO_const_left.mpr
      (Or.inr (tendsto_norm_atTop_atTop.comp hlog))
  have hnO : (fun n : ℕ => (n : ℝ)) =O[atTop]
      (fun n : ℕ => (n : ℝ)) :=
    isBigO_refl _ _
  simpa [mul_one] using hnO.mul_isLittleO hone

/-- The closed form is asymptotic to `2 * n * log n`. -/
theorem qsortCompares_isEquivalent_two_mul_natCast_mul_log :
    (fun n : ℕ => (qsortCompares n : ℝ)) ~[atTop]
      (fun n : ℕ => 2 * (n : ℝ) * Real.log (n : ℝ)) := by
  have hmain :
      (fun n : ℕ =>
        2 * (((n : ℝ) + 1) * ((harmonic n : ℚ) : ℝ))) ~[atTop]
      (fun n : ℕ => 2 * ((n : ℝ) * Real.log (n : ℝ))) := by
    have hn := natCast_add_one_isEquivalent_natCast
    have hh := harmonic_isEquivalent_log
    have hprod := hn.mul hh
    simpa [Pi.mul_apply, mul_assoc, mul_left_comm, mul_comm] using
      (Asymptotics.IsEquivalent.refl
        (u := fun _ : ℕ => (2 : ℝ))).mul hprod
  have hlo :
      (fun n : ℕ => 4 * (n : ℝ)) =o[atTop]
        (fun n : ℕ => 2 * ((n : ℝ) * Real.log (n : ℝ))) := by
    have hnlo := natCast_isLittleO_natCast_mul_log
    have h4 : (fun n : ℕ => 4 * (n : ℝ)) =o[atTop]
        (fun n : ℕ => (n : ℝ) * Real.log (n : ℝ)) := by
      exact hnlo.const_mul_left 4
    simpa [mul_assoc] using
      h4.const_mul_right (by norm_num : (2 : ℝ) ≠ 0)
  have hsub := hmain.sub_isLittleO hlo
  simpa [qsortCompares, sub_eq_add_neg, mul_assoc, mul_left_comm, mul_comm]
    using hsub

private theorem two_mul_natCast_mul_log_isTheta_natCast_mul_log :
    (fun n : ℕ => 2 * (n : ℝ) * Real.log (n : ℝ)) =Θ[atTop]
      (fun n : ℕ => (n : ℝ) * Real.log (n : ℝ)) := by
  have h : (fun n : ℕ => 2 * ((n : ℝ) * Real.log (n : ℝ)))
      =Θ[atTop] (fun n : ℕ => (n : ℝ) * Real.log (n : ℝ)) := by
    exact (isTheta_rfl (l := atTop)
      (f := fun n : ℕ => (n : ℝ) * Real.log (n : ℝ))).const_mul_left
        (by norm_num : (2 : ℝ) ≠ 0)
  simpa [mul_assoc] using h

/-- The closed form has simplified growth rate `Θ(n * log n)`. -/
theorem qsortCompares_isTheta_natCast_mul_log :
    (fun n : ℕ => (qsortCompares n : ℝ)) =Θ[atTop]
      (fun n : ℕ => (n : ℝ) * Real.log (n : ℝ)) := by
  exact qsortCompares_isEquivalent_two_mul_natCast_mul_log.isTheta.trans
    two_mul_natCast_mul_log_isTheta_natCast_mul_log

def applyPerm {n : ℕ} (σ : Perm (Fin n)) : List (Fin n) :=
  (finRange n).map σ

noncomputable def totalQsortTime (n : ℕ) : ℚ :=
  ∑ σ : Perm (Fin n),
    ((TimeM.quickSort (applyPerm σ)).time : ℚ)

noncomputable def avgQsortTime (n : ℕ) : ℚ :=
  totalQsortTime n / n.factorial

@[simp]
theorem totalQsortTime_zero : totalQsortTime 0 = 0 := by
  simp [totalQsortTime, applyPerm]

@[simp]
theorem avgQsortTime_zero : avgQsortTime 0 = 0 := by
  simp [avgQsortTime]

private theorem applyPerm_decomposeFin_cons (n : ℕ)
    (k : Fin (n + 1)) (τ : Perm (Fin n)) :
    applyPerm (Perm.decomposeFin.symm (k, τ)) =
      k :: (finRange n).map
        (Perm.decomposeFin.symm (k, τ) ∘ Fin.succ) := by
  simp [applyPerm, List.finRange_succ, List.map_cons,
    Perm.decomposeFin_symm_apply_zero]

-- ════════════════════════════════════════════════
-- The interleaving argument
-- ════════════════════════════════════════════════

private noncomputable def finsetUnivEquiv {n : ℕ}
    (s : Finset (Fin n)) (hs : s = Finset.univ) :
    s ≃ Fin n :=
  (Finset.equivToSet s).trans <|
    (Equiv.setCongr (by ext x; rw [hs]; simp)).trans
      (Equiv.Set.univ _)

private noncomputable def finSumEquivOfLe {n k : ℕ}
    (hk : k ≤ n) : Fin k ⊕ Fin (n - k) ≃ Fin n :=
  finSumFinEquiv.trans (finCongr (Nat.add_sub_of_le hk))

private noncomputable def posCompl {n k : ℕ} (hk : k ≤ n)
    (s : Set.powersetCard (Fin n) k) :
    Set.powersetCard (Fin n) (n - k) :=
  Set.powersetCard.compl (α := Fin n) (n := k)
    (m := n - k) (by simpa using Nat.sub_add_cancel hk) s

private noncomputable def posEquiv {n k : ℕ} (hk : k ≤ n)
    (s : Set.powersetCard (Fin n) k) :
    Fin k ⊕ Fin (n - k) ≃ Fin n := by
  let t := posCompl hk s
  have hdisj : Disjoint s.val t.val := by
    change Disjoint s.val (s.valᶜ)
    exact disjoint_compl_right
  have hunion : s.val.disjUnion t.val hdisj = Finset.univ := by
    ext x
    dsimp [t, posCompl]
    simp
  exact
    (Equiv.sumCongr (Set.powersetCard.orderIsoOfFin s).toEquiv
        (Set.powersetCard.orderIsoOfFin t).toEquiv).trans <|
      (Equiv.Finset.disjUnionEquiv s.val t.val hdisj).trans <|
        finsetUnivEquiv _ hunion

private theorem posEquiv_inl_eq_orderEmb {n k : ℕ}
    (hk : k ≤ n) (s : Set.powersetCard (Fin n) k)
    (i : Fin k) :
    posEquiv hk s (Sum.inl i) =
      s.val.orderEmbOfFin s.property i := by
  dsimp [posEquiv, posCompl, finsetUnivEquiv,
    Set.powersetCard.orderIsoOfFin]
  rfl

private theorem posEquiv_inr_eq_orderEmb {n k : ℕ}
    (hk : k ≤ n) (s : Set.powersetCard (Fin n) k)
    (i : Fin (n - k)) :
    posEquiv hk s (Sum.inr i) =
      (posCompl hk s).val.orderEmbOfFin (posCompl hk s).property i := by
  dsimp [posEquiv, posCompl, finsetUnivEquiv,
    Set.powersetCard.orderIsoOfFin]
  rfl

private theorem posEquiv_inl_mem {n k : ℕ} (hk : k ≤ n)
    (s : Set.powersetCard (Fin n) k) (i : Fin k) :
    posEquiv hk s (Sum.inl i) ∈ s.val := by
  rw [posEquiv_inl_eq_orderEmb]
  exact Finset.orderEmbOfFin_mem s.val s.property i

private theorem posEquiv_inr_notMem {n k : ℕ} (hk : k ≤ n)
    (s : Set.powersetCard (Fin n) k) (i : Fin (n - k)) :
    posEquiv hk s (Sum.inr i) ∉ s.val := by
  rw [posEquiv_inr_eq_orderEmb]
  rw [← Finset.mem_compl]
  exact Finset.orderEmbOfFin_mem (posCompl hk s).val
    (posCompl hk s).property i

private noncomputable def splitPerm {n k : ℕ} (hk : k ≤ n)
    (s : Set.powersetCard (Fin n) k)
    (σL : Perm (Fin k)) (σR : Perm (Fin (n - k))) :
    Perm (Fin n) :=
  (posEquiv hk s).symm.trans <|
    (Equiv.Perm.sumCongr σL σR).trans (finSumEquivOfLe hk)

private theorem splitPerm_inl {n k : ℕ} (hk : k ≤ n)
    (s : Set.powersetCard (Fin n) k)
    (σL : Perm (Fin k)) (σR : Perm (Fin (n - k)))
    (i : Fin k) :
    splitPerm hk s σL σR (posEquiv hk s (Sum.inl i)) =
      Fin.castLE hk (σL i) := by
  ext
  simp [splitPerm, finSumEquivOfLe]

private theorem splitPerm_inr {n k : ℕ} (hk : k ≤ n)
    (s : Set.powersetCard (Fin n) k)
    (σL : Perm (Fin k)) (σR : Perm (Fin (n - k)))
    (i : Fin (n - k)) :
    splitPerm hk s σL σR (posEquiv hk s (Sum.inr i)) =
      finSumEquivOfLe hk (Sum.inr (σR i)) := by
  simp [splitPerm]

private theorem splitPerm_mem_left_iff {n k : ℕ} (hk : k ≤ n)
    (s : Set.powersetCard (Fin n) k)
    (σL : Perm (Fin k)) (σR : Perm (Fin (n - k)))
    (x : Fin n) :
    x ∈ s.val ↔
      ((splitPerm hk s σL σR x : Fin n) : ℕ) < k := by
  rcases h : (posEquiv hk s).symm x with i | i
  · have hx : x = posEquiv hk s (Sum.inl i) := by
      simpa [h] using ((posEquiv hk s).apply_symm_apply x).symm
    subst x
    simp [posEquiv_inl_mem, splitPerm_inl]
  · have hx : x = posEquiv hk s (Sum.inr i) := by
      simpa [h] using ((posEquiv hk s).apply_symm_apply x).symm
    subst x
    have hnot := posEquiv_inr_notMem hk s i
    have hge :
        ¬ (((splitPerm hk s σL σR
          (posEquiv hk s (Sum.inr i)) : Fin n) : ℕ) < k) := by
      rw [splitPerm_inr]
      dsimp [finSumEquivOfLe]
      simp
    simp [hnot, hge]

private noncomputable def splitPermData {n k : ℕ} (hk : k ≤ n) :
    Set.powersetCard (Fin n) k × Perm (Fin k) ×
      Perm (Fin (n - k)) → Perm (Fin n) :=
  fun d => splitPerm hk d.1 d.2.1 d.2.2

private theorem splitPermData_injective {n k : ℕ} (hk : k ≤ n) :
    Function.Injective (splitPermData hk) := by
  intro a b h
  rcases a with ⟨s, σL, σR⟩
  rcases b with ⟨t, τL, τR⟩
  dsimp [splitPermData] at h ⊢
  have hst : s = t := by
    apply Subtype.ext
    ext x
    calc
      x ∈ s.val ↔
          ((splitPerm hk s σL σR x : Fin n) : ℕ) < k :=
        splitPerm_mem_left_iff hk s σL σR x
      _ ↔ ((splitPerm hk t τL τR x : Fin n) : ℕ) < k := by
        rw [h]
      _ ↔ x ∈ t.val :=
        (splitPerm_mem_left_iff hk t τL τR x).symm
  subst t
  have hL : σL = τL := by
    ext i
    apply congrArg Fin.val
    apply Fin.castLE_injective hk
    calc
      Fin.castLE hk (σL i) =
          splitPerm hk s σL σR (posEquiv hk s (Sum.inl i)) :=
        (splitPerm_inl hk s σL σR i).symm
      _ = splitPerm hk s τL τR (posEquiv hk s (Sum.inl i)) := by
        rw [h]
      _ = Fin.castLE hk (τL i) :=
        splitPerm_inl hk s τL τR i
  subst τL
  have hR : σR = τR := by
    ext i
    apply congrArg Fin.val
    have hv :
        finSumEquivOfLe hk (Sum.inr (σR i)) =
          finSumEquivOfLe hk (Sum.inr (τR i)) := by
      calc
        finSumEquivOfLe hk (Sum.inr (σR i)) =
            splitPerm hk s σL σR (posEquiv hk s (Sum.inr i)) :=
          (splitPerm_inr hk s σL σR i).symm
        _ = splitPerm hk s σL τR
            (posEquiv hk s (Sum.inr i)) := by
          rw [h]
        _ = finSumEquivOfLe hk (Sum.inr (τR i)) :=
          splitPerm_inr hk s σL τR i
    exact Sum.inr.inj ((finSumEquivOfLe hk).injective hv)
  subst τR
  rfl

private theorem splitPermData_bijective {n k : ℕ} (hk : k ≤ n) :
    Function.Bijective (splitPermData hk) := by
  rw [Fintype.bijective_iff_injective_and_card]
  refine ⟨splitPermData_injective hk, ?_⟩
  rw [Fintype.card_prod, Fintype.card_prod]
  rw [Fintype.card_perm, Fintype.card_perm]
  simp only [Fintype.card_fin]
  have hpc :
      Fintype.card (Set.powersetCard (Fin n) k) = Nat.choose n k := by
    rw [← Nat.card_eq_fintype_card]
    rw [Set.powersetCard.card]
    simp
  rw [hpc, ← Nat.mul_assoc, Nat.choose_mul_factorial_mul_factorial hk]
  rw [Fintype.card_perm, Fintype.card_fin]

/-- Rebuild a permutation of `Fin n` from:

* the positions occupied by the `k` left-of-pivot values,
* the relative order of those left values, and
* the relative order of the remaining `n-k` right values.

This is the finite interleaving decomposition used to count how many
times each recursive subproblem order appears in the average-case sum. -/
private noncomputable def splitPermEquiv {n k : ℕ} (hk : k ≤ n) :
    Set.powersetCard (Fin n) k × Perm (Fin k) ×
      Perm (Fin (n - k)) ≃ Perm (Fin n) :=
  Equiv.ofBijective (splitPermData hk) (splitPermData_bijective hk)

private theorem restValue_le_pivot {n : ℕ}
    (k : Fin (n + 1)) (y : Fin n) :
    (swap 0 k y.succ ≤ k) ↔ (y : ℕ) < k.val := by
  by_cases h0 : k = 0
  · subst k
    simp
  · by_cases hy : y.succ = k
    · have hyval : y.val + 1 = k.val := by
        simpa using congrArg Fin.val hy
      rw [hy, swap_apply_right]
      simp
      omega
    · have hy0 : y.succ ≠ 0 := by simp
      have hswap : swap 0 k y.succ = y.succ := by
        rw [swap_apply_of_ne_of_ne hy0 hy]
      rw [hswap]
      simp only [Fin.le_iff_val_le_val, Fin.val_succ]
      omega

private theorem restValue_ne_pivot {n : ℕ}
    (k : Fin (n + 1)) (y : Fin n) :
    swap 0 k y.succ ≠ k := by
  intro h
  rw [swap_apply_eq_iff] at h
  rw [swap_apply_right] at h
  exact Fin.succ_ne_zero y h

private theorem restValue_lt_pivot {n : ℕ}
    (k : Fin (n + 1)) (hk : k.val ≤ n) (i : Fin k.val) :
    ((swap 0 k (Fin.castLE hk i).succ : Fin (n + 1)) : ℕ) <
      k.val := by
  have hle : swap 0 k (Fin.castLE hk i).succ ≤ k :=
    (restValue_le_pivot k (Fin.castLE hk i)).2 i.isLt
  have hlt : swap 0 k (Fin.castLE hk i).succ < k :=
    lt_of_le_of_ne hle (restValue_ne_pivot k (Fin.castLE hk i))
  exact hlt

private def leftRelFun {n : ℕ}
    (k : Fin (n + 1)) (hk : k.val ≤ n) :
    Fin k.val → Fin k.val :=
  fun i => Fin.castLT (swap 0 k (Fin.castLE hk i).succ)
    (restValue_lt_pivot k hk i)

private theorem leftRelFun_injective {n : ℕ}
    (k : Fin (n + 1)) (hk : k.val ≤ n) :
    Function.Injective (leftRelFun k hk) := by
  intro i j h
  have hleft :
      swap 0 k (Fin.castLE hk i).succ =
        swap 0 k (Fin.castLE hk j).succ := by
    apply Fin.ext
    simpa [leftRelFun] using congrArg Fin.val h
  apply Fin.castLE_injective hk
  apply Fin.succ_injective
  exact (swap 0 k).injective hleft

private noncomputable def leftRelPerm {n : ℕ}
    (k : Fin (n + 1)) (hk : k.val ≤ n) :
    Perm (Fin k.val) :=
  Equiv.ofBijective (leftRelFun k hk) (by
    rw [Fintype.bijective_iff_injective_and_card]
    exact ⟨leftRelFun_injective k hk, rfl⟩)

private theorem leftLift_eq_cast_leftRelPerm {n : ℕ}
    (k : Fin (n + 1)) (hk : k.val ≤ n) (i : Fin k.val) :
    swap 0 k (Fin.castLE hk i).succ =
      Fin.castLE (Nat.le_of_lt k.isLt) (leftRelPerm k hk i) := by
  rfl

private theorem finRange_filter_mem_eq {n k : ℕ} (hk : k ≤ n)
    (s : Set.powersetCard (Fin n) k) :
    (List.finRange n).filter (fun x => x ∈ s.val) =
      (List.finRange k).map
        (fun i => posEquiv hk s (Sum.inl i)) := by
  rw [show (List.finRange k).map
        (fun i => posEquiv hk s (Sum.inl i)) =
      s.val.sort (fun a b => a ≤ b) by
    rw [← Finset.listMap_orderEmbOfFin_finRange s.val s.property]
    simp [posEquiv_inl_eq_orderEmb]]
  apply List.SortedLT.eq_of_mem_iff
  · rw [List.sortedLT_iff_pairwise]
    exact (List.sortedLT_finRange n).pairwise.filter _
  · exact Finset.sortedLT_sort s.val
  · intro x
    simp

private theorem finRange_filter_notMem_eq {n k : ℕ} (hk : k ≤ n)
    (s : Set.powersetCard (Fin n) k) :
    (List.finRange n).filter (fun x => x ∉ s.val) =
      (List.finRange (n - k)).map
        (fun i => posEquiv hk s (Sum.inr i)) := by
  rw [show (List.finRange (n - k)).map
        (fun i => posEquiv hk s (Sum.inr i)) =
      (posCompl hk s).val.sort (fun a b => a ≤ b) by
    rw [← Finset.listMap_orderEmbOfFin_finRange
      (posCompl hk s).val (posCompl hk s).property]
    simp [posEquiv_inr_eq_orderEmb]]
  apply List.SortedLT.eq_of_mem_iff
  · rw [List.sortedLT_iff_pairwise]
    exact (List.sortedLT_finRange n).pairwise.filter _
  · exact Finset.sortedLT_sort (posCompl hk s).val
  · intro x
    simp [posCompl]

private theorem split_left_splitPerm {n : ℕ} (k : Fin (n + 1))
    (hk : k.val ≤ n) (s : Set.powersetCard (Fin n) k.val)
    (σL : Perm (Fin k.val)) (σR : Perm (Fin (n - k.val))) :
    (TimeM.split k ((finRange n).map
      (Perm.decomposeFin.symm (k, splitPerm hk s σL σR) ∘
        Fin.succ))).1 =
      (finRange k.val).map
        (fun i => swap 0 k (Fin.castLE hk (σL i)).succ) := by
  simp only [TimeM.split]
  rw [List.filter_map]
  have hfilter :
      (finRange n).filter
        ((fun x => decide (x ≤ k)) ∘
          (Perm.decomposeFin.symm (k, splitPerm hk s σL σR)) ∘
            Fin.succ) =
        (finRange n).filter (fun x => x ∈ s.val) := by
    apply List.filter_congr
    intro x hx
    simp [Perm.decomposeFin_symm_apply_succ, restValue_le_pivot,
      (splitPerm_mem_left_iff hk s σL σR x).symm]
  rw [hfilter, finRange_filter_mem_eq hk s]
  simp [Perm.decomposeFin_symm_apply_succ, splitPerm_inl]

private theorem split_right_splitPerm {n : ℕ} (k : Fin (n + 1))
    (hk : k.val ≤ n) (s : Set.powersetCard (Fin n) k.val)
    (σL : Perm (Fin k.val)) (σR : Perm (Fin (n - k.val))) :
    (TimeM.split k ((finRange n).map
      (Perm.decomposeFin.symm (k, splitPerm hk s σL σR) ∘
        Fin.succ))).2 =
      (finRange (n - k.val)).map
        (fun i => swap 0 k
          ((finSumEquivOfLe hk (Sum.inr (σR i))).succ)) := by
  simp only [TimeM.split]
  rw [List.filter_map]
  have hfilter :
      (finRange n).filter
        ((fun x => !decide (x ≤ k)) ∘
          (Perm.decomposeFin.symm (k, splitPerm hk s σL σR)) ∘
            Fin.succ) =
        (finRange n).filter (fun x => x ∉ s.val) := by
    apply List.filter_congr
    intro x hx
    have hle :
        (Perm.decomposeFin.symm (k, splitPerm hk s σL σR)
          x.succ ≤ k) ↔ x ∈ s.val := by
      simp [Perm.decomposeFin_symm_apply_succ, restValue_le_pivot,
        (splitPerm_mem_left_iff hk s σL σR x).symm]
    by_cases hxs : x ∈ s.val
    · have hp := hle.mpr hxs
      have hp' :
          swap 0 k ((splitPerm hk s σL σR) x).succ ≤ k := by
        simpa [Perm.decomposeFin_symm_apply_succ] using hp
      simp [hxs, hp', Perm.decomposeFin_symm_apply_succ]
    · have hp : ¬ Perm.decomposeFin.symm
          (k, splitPerm hk s σL σR) x.succ ≤ k := by
        intro hle'
        exact hxs (hle.mp hle')
      have hp' :
          ¬ swap 0 k ((splitPerm hk s σL σR) x).succ ≤ k := by
        intro hle'
        exact hp (by
          simpa [Perm.decomposeFin_symm_apply_succ] using hle')
      simp [hxs, hp', Perm.decomposeFin_symm_apply_succ]
  rw [hfilter, finRange_filter_notMem_eq hk s]
  simp [Perm.decomposeFin_symm_apply_succ, splitPerm_inr]

private theorem sum_leftLift_time {n : ℕ}
    (k : Fin (n + 1)) (hk : k.val ≤ n) :
    ∑ σ : Perm (Fin k.val),
      ((TimeM.quickSort
        ((finRange k.val).map
          (fun i => swap 0 k (Fin.castLE hk (σ i)).succ))).time : ℚ) =
      totalQsortTime k.val := by
  have hpoint : ∀ σ : Perm (Fin k.val),
      ((TimeM.quickSort
        ((finRange k.val).map
          (fun i => swap 0 k (Fin.castLE hk (σ i)).succ))).time : ℚ) =
      ((TimeM.quickSort
        ((applyPerm ((leftRelPerm k hk) * σ)).map
          (Fin.castLE (Nat.le_of_lt k.isLt)))).time : ℚ) := by
    intro σ
    congr 1
    simp [applyPerm, Function.comp_def, leftLift_eq_cast_leftRelPerm]
  simp_rw [hpoint]
  simp_rw [TimeM.time_quickSort_map_strictMono
    (Fin.strictMono_castLE (Nat.le_of_lt k.isLt))]
  trans ∑ π : Perm (Fin k.val),
      ((TimeM.quickSort (applyPerm π)).time : ℚ)
  · exact Fintype.sum_equiv (Equiv.mulLeft (leftRelPerm k hk))
      _ _ (fun _ => rfl)
  · rfl

private theorem rightLift_strictMono {n : ℕ}
    (k : Fin (n + 1)) (hk : k.val ≤ n) :
    StrictMono (fun i : Fin (n - k.val) =>
      swap 0 k ((finSumEquivOfLe hk (Sum.inr i)).succ)) := by
  intro i j hij
  have hne0_i :
      (finSumEquivOfLe hk (Sum.inr i)).succ ≠ (0 : Fin (n + 1)) := by
    simp
  have hnek_i : (finSumEquivOfLe hk (Sum.inr i)).succ ≠ k := by
    intro h
    have hv := congrArg Fin.val h
    simp [finSumEquivOfLe] at hv
    omega
  have hne0_j :
      (finSumEquivOfLe hk (Sum.inr j)).succ ≠ (0 : Fin (n + 1)) := by
    simp
  have hnek_j : (finSumEquivOfLe hk (Sum.inr j)).succ ≠ k := by
    intro h
    have hv := congrArg Fin.val h
    simp [finSumEquivOfLe] at hv
    omega
  change swap 0 k ((finSumEquivOfLe hk (Sum.inr i)).succ) <
    swap 0 k ((finSumEquivOfLe hk (Sum.inr j)).succ)
  rw [swap_apply_of_ne_of_ne hne0_i hnek_i,
    swap_apply_of_ne_of_ne hne0_j hnek_j]
  simp only [Fin.lt_def, Fin.val_succ]
  simp [finSumEquivOfLe]
  omega

private theorem sum_rightLift_time {n : ℕ}
    (k : Fin (n + 1)) (hk : k.val ≤ n) :
    ∑ σ : Perm (Fin (n - k.val)),
      ((TimeM.quickSort
        ((finRange (n - k.val)).map
          (fun i => swap 0 k
            ((finSumEquivOfLe hk (Sum.inr (σ i))).succ)))).time : ℚ) =
      totalQsortTime (n - k.val) := by
  have hpoint : ∀ σ : Perm (Fin (n - k.val)),
      ((TimeM.quickSort
        ((finRange (n - k.val)).map
          (fun i => swap 0 k
            ((finSumEquivOfLe hk (Sum.inr (σ i))).succ)))).time : ℚ) =
      ((TimeM.quickSort
        ((applyPerm σ).map
          (fun i : Fin (n - k.val) =>
            swap 0 k ((finSumEquivOfLe hk (Sum.inr i)).succ)))).time : ℚ) := by
    intro σ
    congr 1
    simp [applyPerm, Function.comp_def]
  simp_rw [hpoint]
  simp_rw [TimeM.time_quickSort_map_strictMono
    (rightLift_strictMono k hk)]
  rfl

private theorem cast_choose_mul_factorial_eq
    (n k : ℕ) (hk : k ≤ n) (T : ℚ) :
    (Nat.choose n k : ℚ) * (Nat.factorial (n - k) : ℚ) * T =
      (Nat.factorial n : ℚ) * (T / Nat.factorial k) := by
  have h := congrArg (fun x : ℕ => (x : ℚ))
    (Nat.choose_mul_factorial_mul_factorial hk)
  norm_num at h
  have hkfac : (Nat.factorial k : ℚ) ≠ 0 := by
    exact_mod_cast Nat.factorial_ne_zero k
  field_simp [hkfac]
  calc
    ↑(n.choose k) * ↑(n - k).factorial * T * ↑k.factorial
        = T * (↑(n.choose k) * ↑k.factorial *
            ↑(n - k).factorial) := by ring
    _ = T * ↑n.factorial := by rw [h]

/-- For fixed k, the left subproblem time summed over all
Perm(Fin n) equals n! * avgQsortTime(k). -/
private theorem sum_left_subtime (n : ℕ)
    (k : Fin (n + 1)) :
    ∑ τ : Perm (Fin n),
      ((TimeM.quickSort
        (TimeM.split k ((finRange n).map
          (Perm.decomposeFin.symm (k, τ) ∘
            Fin.succ))).1).time : ℚ) =
      ↑n.factorial * avgQsortTime k.val := by
  have hk : k.val ≤ n := Nat.le_of_lt_succ k.isLt
  let G : Perm (Fin n) → ℚ := fun τ =>
    ((TimeM.quickSort
      (TimeM.split k ((finRange n).map
        (Perm.decomposeFin.symm (k, τ) ∘ Fin.succ))).1).time : ℚ)
  calc
    ∑ τ : Perm (Fin n), G τ =
        ∑ d : Set.powersetCard (Fin n) k.val ×
            Perm (Fin k.val) × Perm (Fin (n - k.val)),
          G (splitPermEquiv hk d) := by
      symm
      exact Fintype.sum_equiv (splitPermEquiv hk)
        (fun d => G (splitPermEquiv hk d)) G (fun _ => rfl)
    _ = ∑ s : Set.powersetCard (Fin n) k.val,
        ∑ σL : Perm (Fin k.val),
        ∑ σR : Perm (Fin (n - k.val)),
          ((TimeM.quickSort
            ((finRange k.val).map
              (fun i => swap 0 k
                (Fin.castLE hk (σL i)).succ))).time : ℚ) := by
      rw [show ∑ d : Set.powersetCard (Fin n) k.val ×
              Perm (Fin k.val) × Perm (Fin (n - k.val)),
            G (splitPermEquiv hk d) =
          ∑ s : Set.powersetCard (Fin n) k.val,
            ∑ σL : Perm (Fin k.val),
            ∑ σR : Perm (Fin (n - k.val)),
              G (splitPerm hk s σL σR) by
        rw [Fintype.sum_prod_type]
        congr
        ext s
        rw [Fintype.sum_prod_type]
        rfl]
      simp [G, split_left_splitPerm]
    _ = (Nat.choose n k.val : ℚ) *
        (Nat.factorial (n - k.val) : ℚ) *
          totalQsortTime k.val := by
      have hpc :
          (Set.powersetCard (Fin n) k.val).ncard =
            Nat.choose n k.val := by
        rw [← Nat.card_coe_set_eq, Set.powersetCard.card]
        simp
      calc
        ∑ s : Set.powersetCard (Fin n) k.val,
          ∑ σL : Perm (Fin k.val),
          ∑ σR : Perm (Fin (n - k.val)),
            ((TimeM.quickSort
              ((finRange k.val).map
                (fun i => swap 0 k
                  (Fin.castLE hk (σL i)).succ))).time : ℚ)
            =
            ∑ s : Set.powersetCard (Fin n) k.val,
              (Nat.factorial (n - k.val) : ℚ) *
                totalQsortTime k.val := by
          congr
          ext s
          rw [show ∑ σL : Perm (Fin k.val),
                ∑ σR : Perm (Fin (n - k.val)),
                  ((TimeM.quickSort
                    ((finRange k.val).map
                      (fun i => swap 0 k
                        (Fin.castLE hk (σL i)).succ))).time : ℚ) =
                (Nat.factorial (n - k.val) : ℚ) *
                  ∑ σL : Perm (Fin k.val),
                    ((TimeM.quickSort
                      ((finRange k.val).map
                        (fun i => swap 0 k
                          (Fin.castLE hk (σL i)).succ))).time : ℚ) by
            simp [Fintype.card_perm, Fintype.card_fin,
              Finset.mul_sum]]
          rw [sum_leftLift_time k hk]
        _ = (Nat.choose n k.val : ℚ) *
            (Nat.factorial (n - k.val) : ℚ) *
              totalQsortTime k.val := by
          simp [hpc, mul_assoc]
    _ = ↑n.factorial * avgQsortTime k.val := by
      unfold avgQsortTime
      exact cast_choose_mul_factorial_eq n k.val hk
        (totalQsortTime k.val)

private theorem sum_right_subtime (n : ℕ)
    (k : Fin (n + 1)) :
    ∑ τ : Perm (Fin n),
      ((TimeM.quickSort
        (TimeM.split k ((finRange n).map
          (Perm.decomposeFin.symm (k, τ) ∘
            Fin.succ))).2).time : ℚ) =
      ↑n.factorial * avgQsortTime (n - k.val) := by
  have hk : k.val ≤ n := Nat.le_of_lt_succ k.isLt
  let G : Perm (Fin n) → ℚ := fun τ =>
    ((TimeM.quickSort
      (TimeM.split k ((finRange n).map
        (Perm.decomposeFin.symm (k, τ) ∘ Fin.succ))).2).time : ℚ)
  calc
    ∑ τ : Perm (Fin n), G τ =
        ∑ d : Set.powersetCard (Fin n) k.val ×
            Perm (Fin k.val) × Perm (Fin (n - k.val)),
          G (splitPermEquiv hk d) := by
      symm
      exact Fintype.sum_equiv (splitPermEquiv hk)
        (fun d => G (splitPermEquiv hk d)) G (fun _ => rfl)
    _ = ∑ s : Set.powersetCard (Fin n) k.val,
        ∑ σL : Perm (Fin k.val),
        ∑ σR : Perm (Fin (n - k.val)),
          ((TimeM.quickSort
            ((finRange (n - k.val)).map
              (fun i => swap 0 k
                ((finSumEquivOfLe hk
                  (Sum.inr (σR i))).succ)))).time : ℚ) := by
      rw [show ∑ d : Set.powersetCard (Fin n) k.val ×
              Perm (Fin k.val) × Perm (Fin (n - k.val)),
            G (splitPermEquiv hk d) =
          ∑ s : Set.powersetCard (Fin n) k.val,
            ∑ σL : Perm (Fin k.val),
            ∑ σR : Perm (Fin (n - k.val)),
              G (splitPerm hk s σL σR) by
        rw [Fintype.sum_prod_type]
        congr
        ext s
        rw [Fintype.sum_prod_type]
        rfl]
      simp [G, split_right_splitPerm]
    _ = (Nat.choose n k.val : ℚ) *
        (Nat.factorial k.val : ℚ) *
          totalQsortTime (n - k.val) := by
      have hpc :
          (Set.powersetCard (Fin n) k.val).ncard =
            Nat.choose n k.val := by
        rw [← Nat.card_coe_set_eq, Set.powersetCard.card]
        simp
      calc
        ∑ s : Set.powersetCard (Fin n) k.val,
          ∑ σL : Perm (Fin k.val),
          ∑ σR : Perm (Fin (n - k.val)),
            ((TimeM.quickSort
              ((finRange (n - k.val)).map
                (fun i => swap 0 k
                  ((finSumEquivOfLe hk
                    (Sum.inr (σR i))).succ)))).time : ℚ)
            =
            ∑ s : Set.powersetCard (Fin n) k.val,
              (Nat.factorial k.val : ℚ) *
                totalQsortTime (n - k.val) := by
          congr
          ext s
          rw [show ∑ σL : Perm (Fin k.val),
                ∑ σR : Perm (Fin (n - k.val)),
                  ((TimeM.quickSort
                    ((finRange (n - k.val)).map
                      (fun i => swap 0 k
                        ((finSumEquivOfLe hk
                          (Sum.inr (σR i))).succ)))).time : ℚ) =
                (Nat.factorial k.val : ℚ) *
                  ∑ σR : Perm (Fin (n - k.val)),
                    ((TimeM.quickSort
                      ((finRange (n - k.val)).map
                        (fun i => swap 0 k
                          ((finSumEquivOfLe hk
                            (Sum.inr (σR i))).succ)))).time : ℚ) by
            simp [Fintype.card_perm, Fintype.card_fin,
              Finset.mul_sum]]
          rw [sum_rightLift_time k hk]
        _ = (Nat.choose n k.val : ℚ) *
            (Nat.factorial k.val : ℚ) *
              totalQsortTime (n - k.val) := by
          simp [hpc, mul_assoc]
    _ = ↑n.factorial * avgQsortTime (n - k.val) := by
      unfold avgQsortTime
      rw [show (Nat.choose n k.val : ℚ) *
          (Nat.factorial k.val : ℚ) *
          totalQsortTime (n - k.val) =
          (Nat.choose n (n - k.val) : ℚ) *
            (Nat.factorial (n - (n - k.val)) : ℚ) *
            totalQsortTime (n - k.val) by
        rw [Nat.choose_symm hk]
        have hsub : n - (n - k.val) = k.val := Nat.sub_sub_self hk
        rw [hsub]]
      exact cast_choose_mul_factorial_eq n (n - k.val)
        (Nat.sub_le n k.val) (totalQsortTime (n - k.val))

private theorem sum_avg_symm (n : ℕ) :
    ∑ k : Fin (n + 1), avgQsortTime (n - k.val) =
      ∑ k : Fin (n + 1), avgQsortTime k.val := by
  apply Fintype.sum_equiv (Fin.revPerm)
  intro k
  simp [Fin.revPerm, Fin.rev]

private theorem totalQsortTime_succ_eq (n : ℕ) :
    totalQsortTime (n + 1) =
      ↑(n + 1).factorial * ↑n +
        2 * ↑n.factorial *
          ∑ k ∈ Finset.range (n + 1),
            avgQsortTime k := by
  unfold totalQsortTime
  rw [show (univ : Finset (Perm (Fin (n + 1)))) =
    univ.map Perm.decomposeFin.symm.toEmbedding from
    Finset.univ_perm_fin_succ]
  rw [Finset.sum_map]
  rw [show ∀ f : Fin (n + 1) × Perm (Fin n) → ℚ,
    ∑ x : Fin (n + 1) × Perm (Fin n), f x =
      ∑ k : Fin (n + 1),
        ∑ τ : Perm (Fin n), f (k, τ) from
    fun f => Fintype.sum_prod_type f]
  have key : ∀ (k : Fin (n + 1)) (τ : Perm (Fin n)),
      ((TimeM.quickSort
        (applyPerm (Perm.decomposeFin.symm (k, τ)))).time
          : ℚ) =
        ↑n +
        ((TimeM.quickSort
          (TimeM.split k ((finRange n).map
            (Perm.decomposeFin.symm (k, τ) ∘
              Fin.succ))).1).time : ℚ) +
        ((TimeM.quickSort
          (TimeM.split k ((finRange n).map
            (Perm.decomposeFin.symm (k, τ) ∘
              Fin.succ))).2).time : ℚ) := by
    intro k τ
    rw [applyPerm_decomposeFin_cons]
    rw [TimeM.time_quickSort_cons]
    simp
  simp only [Equiv.coe_toEmbedding] at *
  conv_lhs =>
    arg 2; ext k; arg 2; ext τ; rw [key k τ]
  simp only [Finset.sum_add_distrib,
    sum_left_subtime, sum_right_subtime,
    Finset.sum_const, Finset.card_univ,
    Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul]
  rw [← Finset.mul_sum, ← Finset.mul_sum, sum_avg_symm,
    Fin.sum_univ_eq_sum_range
      (fun k => avgQsortTime k) (n + 1)]
  push_cast [Nat.factorial_succ]
  ring

/-- Average-case recurrence for the implementation's running time.
This is the division-free form of saying that, for `n > 0`, the
average time is `n - 1` partition comparisons plus the uniform
average of the two recursive subproblem averages. -/
theorem avgQsortTime_recurrence (n : ℕ)
    (hn : 0 < n) :
    ↑n * avgQsortTime n =
      ↑n * (↑n - 1) +
        2 * ∑ k ∈ Finset.range n, avgQsortTime k := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  have h := totalQsortTime_succ_eq n
  have havg : totalQsortTime (n + 1) =
      ↑(n + 1).factorial * avgQsortTime (n + 1) := by
    unfold avgQsortTime
    rw [mul_div_cancel₀]
    exact_mod_cast (Nat.factorial_pos (n + 1)).ne'
  rw [havg] at h
  have hn_pos : (0 : ℚ) < ↑n.factorial := by
    exact_mod_cast Nat.factorial_pos n
  have hfact : (↑(n + 1).factorial : ℚ) =
      ↑(n + 1) * ↑n.factorial := by
    push_cast [Nat.factorial_succ]; ring
  rw [hfact] at h
  have := mul_left_cancel₀ (ne_of_gt hn_pos)
    (show ↑n.factorial *
        (↑(n + 1) * avgQsortTime (n + 1)) =
      ↑n.factorial *
        (↑(n + 1) * ↑n +
          2 * ∑ k ∈ Finset.range (n + 1),
            avgQsortTime k) by linarith)
  push_cast at this ⊢
  linarith

/-- Expected-value form of `avgQsortTime_recurrence`. For `n > 0`,
the average time is the partition cost plus the average recursive
subproblem cost over the uniformly distributed pivot rank. -/
theorem avgQsortTime_eq_partition_average (n : ℕ)
    (hn : 0 < n) :
    avgQsortTime n =
      (↑n - 1) +
        (2 / ↑n) * ∑ k ∈ Finset.range n, avgQsortTime k := by
  have h := avgQsortTime_recurrence n hn
  have hnq : (↑n : ℚ) ≠ 0 := by
    exact_mod_cast hn.ne'
  calc
    avgQsortTime n =
        (↑n * avgQsortTime n) / ↑n := by
      rw [mul_div_cancel_left₀ _ hnq]
    _ = (↑n * (↑n - 1) +
          2 * ∑ k ∈ Finset.range n, avgQsortTime k) / ↑n := by
      rw [h]
    _ = (↑n - 1) +
          (2 / ↑n) * ∑ k ∈ Finset.range n, avgQsortTime k := by
      field_simp [hnq]

/-- The average comparison count over all `n!` permutations
equals the closed form `qsortCompares n = 2(n+1)·H(n) − 4n`. -/
theorem avgQsortTime_eq (n : ℕ) :
    avgQsortTime n = qsortCompares n :=
  qsortCompares_unique avgQsortTime (by simp)
    (fun n hn => avgQsortTime_recurrence n hn) n

/-- The average comparison count is asymptotic to `2 * n * log n`. -/
theorem avgQsortTime_isEquivalent_two_mul_natCast_mul_log :
    (fun n : ℕ => (avgQsortTime n : ℝ)) ~[atTop]
      (fun n : ℕ => 2 * (n : ℝ) * Real.log (n : ℝ)) := by
  have heq : (fun n : ℕ => (avgQsortTime n : ℝ)) =ᶠ[atTop]
      (fun n : ℕ => (qsortCompares n : ℝ)) :=
    Eventually.of_forall fun n => by
      change ((avgQsortTime n : ℚ) : ℝ) = ((qsortCompares n : ℚ) : ℝ)
      rw [avgQsortTime_eq]
  exact heq.trans_isEquivalent qsortCompares_isEquivalent_two_mul_natCast_mul_log

/-- The average running time has simplified growth rate `Θ(n * log n)`. -/
theorem avgQsortTime_isTheta_natCast_mul_log :
    (fun n : ℕ => (avgQsortTime n : ℝ)) =Θ[atTop]
      (fun n : ℕ => (n : ℝ) * Real.log (n : ℝ)) := by
  exact avgQsortTime_isEquivalent_two_mul_natCast_mul_log.isTheta.trans
    two_mul_natCast_mul_log_isTheta_natCast_mul_log

end Cslib.Algorithms.Lean
