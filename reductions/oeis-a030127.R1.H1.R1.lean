import OMAReductions.R_oeis_a030127_R1
import Mathlib.Data.Finset.Interval
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.Ring

/-!
Reduction of oeis-a030127.R1.H1: split the even-order Somos obstruction by whether
3 divides the half-order. Each case carries independent modular / closed-form work
(cf. notes on the mod-3 boundary identity when 3 | half).
-/
-- Credit: @theopavlove

namespace OMA.R_oeis_a030127_R1_H1_R1

open Finset

/-- Even-order Somos obstruction when 3 divides the half-order. -/
def H1 : Prop :=
  ∀ half : ℕ, 4 ≤ half → 3 ∣ half →
  let order := 2 * half
  ∀ block : ℕ → ℤ, (∀ i < order, block i = 1) →
    (∀ i, order ≤ i → i < 2 * order → block i =
      ∑ j ∈ Icc 1 half, block (i - j) * block (i - order + j)) →
    let first := ∑ j ∈ Icc 1 half, block (2 * order - j) * block (order + j)
    let tail := ∑ j ∈ Icc 2 half, block (2 * order + 1 - j) * block (order + 1 + j)
    ¬ ((half : ℤ) ∣ first ∧ (2 * (half : ℤ) - 1) ∣ tail - 2 * first)

/-- Even-order Somos obstruction when 3 does not divide the half-order. -/
def H2 : Prop :=
  ∀ half : ℕ, 4 ≤ half → ¬ 3 ∣ half →
  let order := 2 * half
  ∀ block : ℕ → ℤ, (∀ i < order, block i = 1) →
    (∀ i, order ≤ i → i < 2 * order → block i =
      ∑ j ∈ Icc 1 half, block (i - j) * block (i - order + j)) →
    let first := ∑ j ∈ Icc 1 half, block (2 * order - j) * block (order + j)
    let tail := ∑ j ∈ Icc 2 half, block (2 * order + 1 - j) * block (order + 1 + j)
    ¬ ((half : ℤ) ∣ first ∧ (2 * (half : ℤ) - 1) ∣ tail - 2 * first)

theorem main : H1 → H2 → OMA.R_oeis_a030127_R1.H1 := by
  intro h1 h2 half hhalf
  dsimp only
  intro block hinit hrule
  by_cases h3 : 3 ∣ half
  · exact h1 half hhalf h3 block hinit hrule
  · exact h2 half hhalf h3 block hinit hrule

end OMA.R_oeis_a030127_R1_H1_R1
