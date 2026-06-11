/-
Copyright (c) 2026 Meta Platforms, Inc. and affiliates. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Rusch
-/

module

public import Cslib.Algorithms.Lean.Quicksort.Basic
public import Cslib.Algorithms.Lean.Quicksort.Average

/-!
# Quicksort

Quicksort with the first element as pivot, counting comparisons via
`TimeM ℕ`. This module is the public entry point for the quicksort
development; the implementation lives in `Basic` and the average-case
analysis lives in `Average`.

## Main definitions

- `TimeM.quickSort`: recursive quicksort returning `TimeM ℕ (List α)`
- `avgQsortTime`: average running time over all permutations of `Fin n`
- `qsortCompares`: closed form for the average comparison count

## Main results

- `TimeM.quickSort_correct`: the output is sorted and permutes the input.
- `TimeM.quickSort_time_le`: the worst-case comparison count is at most
  `n(n-1)/2`.
- `avgQsortTime_eq`: the average number of comparisons over all `n!`
  permutations is
  `avgQsortTime n = qsortCompares n = 2 * (↑n + 1) * harmonic n - 4 * ↑n`.
- `avgQsortTime_isEquivalent_two_mul_natCast_mul_log`: the sharper
  asymptotic average is `~ 2 * n * log n`.
- `avgQsortTime_isTheta_natCast_mul_log`: the simplified average-case
  running time is `Θ(n * log n)`.
- `avgQsortTime_eq_partition_average`: the same average also satisfies the
  expected-value quicksort recurrence.

## References

* [Sedgewick, Flajolet, *An Introduction to the Analysis
  of Algorithms*][SedgewickFlajolet2013], §1.5
-/
