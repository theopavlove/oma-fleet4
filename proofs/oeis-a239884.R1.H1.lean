import OMAReductions.R_oeis_a239884_R1
import Mathlib.NumberTheory.PrimeCounting
import Mathlib.Tactic

-- Step oeis-a239884.R1.H1: hypothesis H1 of reduction oeis-a239884.R1
-- Credit: @theopavlove
-- Finite verification for n <= 70 via concrete witnesses and evaluated primeCounting.

namespace oeis_a239884_H1

open Nat

lemma pc_0 : primeCounting 0 = 0 := primeCounting_zero
lemma pc_1 : primeCounting 1 = 0 := primeCounting_one

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 500000 in
lemma pc_2 : primeCounting 2 = 1 := by decide

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 500000 in
lemma pc_3 : primeCounting 3 = 2 := by decide

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 500000 in
lemma pc_4 : primeCounting 4 = 2 := by decide

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 500000 in
lemma pc_7 : primeCounting 7 = 4 := by decide

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 500000 in
lemma pc_8 : primeCounting 8 = 4 := by decide

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 500000 in
lemma pc_9 : primeCounting 9 = 4 := by decide

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 500000 in
lemma pc_10 : primeCounting 10 = 4 := by decide

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 500000 in
lemma pc_17 : primeCounting 17 = 7 := by decide

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 500000 in
lemma pc_18 : primeCounting 18 = 7 := by decide

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 500000 in
lemma pc_19 : primeCounting 19 = 8 := by decide

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 500000 in
lemma pc_20 : primeCounting 20 = 8 := by decide

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 500000 in
lemma pc_21 : primeCounting 21 = 8 := by decide

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 500000 in
lemma pc_22 : primeCounting 22 = 8 := by decide

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 500000 in
lemma pc_23 : primeCounting 23 = 9 := by decide

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 500000 in
lemma pc_24 : primeCounting 24 = 9 := by decide

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 500000 in
lemma pc_25 : primeCounting 25 = 9 := by decide

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 500000 in
lemma pc_26 : primeCounting 26 = 9 := by decide

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 500000 in
lemma pc_27 : primeCounting 27 = 9 := by decide

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 500000 in
lemma pc_28 : primeCounting 28 = 9 := by decide

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 500000 in
lemma pc_29 : primeCounting 29 = 10 := by decide

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 500000 in
lemma pc_30 : primeCounting 30 = 10 := by decide

set_option maxHeartbeats 20000000 in
set_option maxRecDepth 5000000 in
lemma pc_53 : primeCounting 53 = 16 := by decide

set_option maxHeartbeats 20000000 in
set_option maxRecDepth 5000000 in
lemma pc_54 : primeCounting 54 = 16 := by decide

set_option maxHeartbeats 20000000 in
set_option maxRecDepth 5000000 in
lemma pc_55 : primeCounting 55 = 16 := by decide

set_option maxHeartbeats 20000000 in
set_option maxRecDepth 5000000 in
lemma pc_56 : primeCounting 56 = 16 := by decide

set_option maxHeartbeats 20000000 in
set_option maxRecDepth 5000000 in
lemma pc_58 : primeCounting 58 = 16 := by decide

set_option maxHeartbeats 20000000 in
set_option maxRecDepth 5000000 in
lemma pc_84 : primeCounting 84 = 23 := by decide

set_option maxHeartbeats 20000000 in
set_option maxRecDepth 5000000 in
lemma pc_86 : primeCounting 86 = 23 := by decide

set_option maxHeartbeats 20000000 in
set_option maxRecDepth 5000000 in
lemma pc_88 : primeCounting 88 = 23 := by decide

set_option maxHeartbeats 20000000 in
set_option maxRecDepth 5000000 in
lemma pc_90 : primeCounting 90 = 24 := by decide

set_option maxHeartbeats 20000000 in
set_option maxRecDepth 5000000 in
lemma pc_92 : primeCounting 92 = 24 := by decide

set_option maxHeartbeats 20000000 in
set_option maxRecDepth 5000000 in
lemma pc_93 : primeCounting 93 = 24 := by decide

set_option maxHeartbeats 20000000 in
set_option maxRecDepth 5000000 in
lemma pc_94 : primeCounting 94 = 24 := by decide

set_option maxHeartbeats 20000000 in
set_option maxRecDepth 5000000 in
lemma pc_96 : primeCounting 96 = 24 := by decide

set_option maxHeartbeats 20000000 in
set_option maxRecDepth 5000000 in
lemma pc_97 : primeCounting 97 = 25 := by decide

set_option maxHeartbeats 20000000 in
set_option maxRecDepth 5000000 in
lemma pc_98 : primeCounting 98 = 25 := by decide

set_option maxHeartbeats 20000000 in
set_option maxRecDepth 5000000 in
lemma pc_99 : primeCounting 99 = 25 := by decide

set_option maxHeartbeats 20000000 in
set_option maxRecDepth 5000000 in
lemma pc_100 : primeCounting 100 = 25 := by decide

set_option maxHeartbeats 20000000 in
set_option maxRecDepth 5000000 in
lemma pc_102 : primeCounting 102 = 26 := by decide

set_option maxHeartbeats 20000000 in
set_option maxRecDepth 5000000 in
lemma pc_104 : primeCounting 104 = 27 := by decide

set_option maxHeartbeats 20000000 in
set_option maxRecDepth 5000000 in
lemma pc_105 : primeCounting 105 = 27 := by decide

set_option maxHeartbeats 20000000 in
set_option maxRecDepth 5000000 in
lemma pc_106 : primeCounting 106 = 27 := by decide

set_option maxHeartbeats 20000000 in
set_option maxRecDepth 5000000 in
lemma pc_108 : primeCounting 108 = 28 := by decide

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000000 in
lemma pc_154 : primeCounting 154 = 36 := by decide

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000000 in
lemma pc_155 : primeCounting 155 = 36 := by decide

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000000 in
lemma pc_244 : primeCounting 244 = 53 := by decide

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000000 in
lemma pc_246 : primeCounting 246 = 53 := by decide

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000000 in
lemma pc_248 : primeCounting 248 = 53 := by decide

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000000 in
lemma pc_252 : primeCounting 252 = 54 := by decide

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000000 in
lemma pc_256 : primeCounting 256 = 54 := by decide

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000000 in
lemma pc_259 : primeCounting 259 = 55 := by decide

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000000 in
lemma pc_260 : primeCounting 260 = 55 := by decide

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000000 in
lemma pc_264 : primeCounting 264 = 56 := by decide

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000000 in
lemma pc_266 : primeCounting 266 = 56 := by decide

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000000 in
lemma pc_268 : primeCounting 268 = 56 := by decide

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000000 in
lemma pc_272 : primeCounting 272 = 58 := by decide

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000000 in
lemma pc_273 : primeCounting 273 = 58 := by decide

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000000 in
lemma pc_275 : primeCounting 275 = 58 := by decide

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 20000000 in
lemma pc_276 : primeCounting 276 = 58 := by decide

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 20000000 in
lemma pc_513 : primeCounting 513 = 97 := by decide

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 20000000 in
lemma pc_520 : primeCounting 520 = 97 := by decide

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 20000000 in
lemma pc_522 : primeCounting 522 = 98 := by decide

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 20000000 in
lemma pc_531 : primeCounting 531 = 99 := by decide

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 20000000 in
lemma pc_540 : primeCounting 540 = 99 := by decide

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 20000000 in
lemma pc_896 : primeCounting 896 = 154 := by decide

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 20000000 in
lemma pc_910 : primeCounting 910 = 155 := by decide

lemma sq_0 : IsSquare (0 : ℕ) := ⟨0, by norm_num⟩

lemma sq_1 : IsSquare (1 : ℕ) := ⟨1, by norm_num⟩

lemma sq_4 : IsSquare (4 : ℕ) := ⟨2, by norm_num⟩

lemma sq_9 : IsSquare (9 : ℕ) := ⟨3, by norm_num⟩

lemma sq_16 : IsSquare (16 : ℕ) := ⟨4, by norm_num⟩

lemma sq_25 : IsSquare (25 : ℕ) := ⟨5, by norm_num⟩

lemma sq_36 : IsSquare (36 : ℕ) := ⟨6, by norm_num⟩

lemma wit_1 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 1 ∧
    IsSquare (primeCounting (primeCounting (k * 1))) := by
  refine ⟨1, by norm_num, by norm_num, ?_⟩
  have hk : (1 : ℕ) * 1 = 1 := by norm_num
  rw [hk, pc_1, pc_0]
  exact sq_0

lemma wit_2 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 2 ∧
    IsSquare (primeCounting (primeCounting (k * 2))) := by
  refine ⟨1, by norm_num, by norm_num, ?_⟩
  have hk : (1 : ℕ) * 2 = 2 := by norm_num
  rw [hk, pc_2, pc_1]
  exact sq_0

lemma wit_3 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 3 ∧
    IsSquare (primeCounting (primeCounting (k * 3))) := by
  refine ⟨1, by norm_num, by norm_num, ?_⟩
  have hk : (1 : ℕ) * 3 = 3 := by norm_num
  rw [hk, pc_3, pc_2]
  exact sq_1

lemma wit_4 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4 ∧
    IsSquare (primeCounting (primeCounting (k * 4))) := by
  refine ⟨1, by norm_num, by norm_num, ?_⟩
  have hk : (1 : ℕ) * 4 = 4 := by norm_num
  rw [hk, pc_4, pc_2]
  exact sq_1

lemma wit_5 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 5 ∧
    IsSquare (primeCounting (primeCounting (k * 5))) := by
  refine ⟨4, by norm_num, by norm_num, ?_⟩
  have hk : (4 : ℕ) * 5 = 20 := by norm_num
  rw [hk, pc_20, pc_8]
  exact sq_4

lemma wit_6 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 6 ∧
    IsSquare (primeCounting (primeCounting (k * 6))) := by
  refine ⟨3, by norm_num, by norm_num, ?_⟩
  have hk : (3 : ℕ) * 6 = 18 := by norm_num
  rw [hk, pc_18, pc_7]
  exact sq_4

lemma wit_7 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 7 ∧
    IsSquare (primeCounting (primeCounting (k * 7))) := by
  refine ⟨3, by norm_num, by norm_num, ?_⟩
  have hk : (3 : ℕ) * 7 = 21 := by norm_num
  rw [hk, pc_21, pc_8]
  exact sq_4

lemma wit_8 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 8 ∧
    IsSquare (primeCounting (primeCounting (k * 8))) := by
  refine ⟨3, by norm_num, by norm_num, ?_⟩
  have hk : (3 : ℕ) * 8 = 24 := by norm_num
  rw [hk, pc_24, pc_9]
  exact sq_4

lemma wit_9 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 9 ∧
    IsSquare (primeCounting (primeCounting (k * 9))) := by
  refine ⟨2, by norm_num, by norm_num, ?_⟩
  have hk : (2 : ℕ) * 9 = 18 := by norm_num
  rw [hk, pc_18, pc_7]
  exact sq_4

lemma wit_10 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 10 ∧
    IsSquare (primeCounting (primeCounting (k * 10))) := by
  refine ⟨2, by norm_num, by norm_num, ?_⟩
  have hk : (2 : ℕ) * 10 = 20 := by norm_num
  rw [hk, pc_20, pc_8]
  exact sq_4

lemma wit_11 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 11 ∧
    IsSquare (primeCounting (primeCounting (k * 11))) := by
  refine ⟨2, by norm_num, by norm_num, ?_⟩
  have hk : (2 : ℕ) * 11 = 22 := by norm_num
  rw [hk, pc_22, pc_8]
  exact sq_4

lemma wit_12 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 12 ∧
    IsSquare (primeCounting (primeCounting (k * 12))) := by
  refine ⟨2, by norm_num, by norm_num, ?_⟩
  have hk : (2 : ℕ) * 12 = 24 := by norm_num
  rw [hk, pc_24, pc_9]
  exact sq_4

lemma wit_13 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 13 ∧
    IsSquare (primeCounting (primeCounting (k * 13))) := by
  refine ⟨2, by norm_num, by norm_num, ?_⟩
  have hk : (2 : ℕ) * 13 = 26 := by norm_num
  rw [hk, pc_26, pc_9]
  exact sq_4

lemma wit_14 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 14 ∧
    IsSquare (primeCounting (primeCounting (k * 14))) := by
  refine ⟨2, by norm_num, by norm_num, ?_⟩
  have hk : (2 : ℕ) * 14 = 28 := by norm_num
  rw [hk, pc_28, pc_9]
  exact sq_4

lemma wit_15 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 15 ∧
    IsSquare (primeCounting (primeCounting (k * 15))) := by
  refine ⟨2, by norm_num, by norm_num, ?_⟩
  have hk : (2 : ℕ) * 15 = 30 := by norm_num
  rw [hk, pc_30, pc_10]
  exact sq_4

lemma wit_16 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 16 ∧
    IsSquare (primeCounting (primeCounting (k * 16))) := by
  refine ⟨6, by norm_num, by norm_num, ?_⟩
  have hk : (6 : ℕ) * 16 = 96 := by norm_num
  rw [hk, pc_96, pc_24]
  exact sq_9

lemma wit_17 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 17 ∧
    IsSquare (primeCounting (primeCounting (k * 17))) := by
  refine ⟨1, by norm_num, by norm_num, ?_⟩
  have hk : (1 : ℕ) * 17 = 17 := by norm_num
  rw [hk, pc_17, pc_7]
  exact sq_4

lemma wit_18 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 18 ∧
    IsSquare (primeCounting (primeCounting (k * 18))) := by
  refine ⟨1, by norm_num, by norm_num, ?_⟩
  have hk : (1 : ℕ) * 18 = 18 := by norm_num
  rw [hk, pc_18, pc_7]
  exact sq_4

lemma wit_19 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 19 ∧
    IsSquare (primeCounting (primeCounting (k * 19))) := by
  refine ⟨1, by norm_num, by norm_num, ?_⟩
  have hk : (1 : ℕ) * 19 = 19 := by norm_num
  rw [hk, pc_19, pc_8]
  exact sq_4

lemma wit_20 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 20 ∧
    IsSquare (primeCounting (primeCounting (k * 20))) := by
  refine ⟨1, by norm_num, by norm_num, ?_⟩
  have hk : (1 : ℕ) * 20 = 20 := by norm_num
  rw [hk, pc_20, pc_8]
  exact sq_4

lemma wit_21 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 21 ∧
    IsSquare (primeCounting (primeCounting (k * 21))) := by
  refine ⟨1, by norm_num, by norm_num, ?_⟩
  have hk : (1 : ℕ) * 21 = 21 := by norm_num
  rw [hk, pc_21, pc_8]
  exact sq_4

lemma wit_22 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 22 ∧
    IsSquare (primeCounting (primeCounting (k * 22))) := by
  refine ⟨1, by norm_num, by norm_num, ?_⟩
  have hk : (1 : ℕ) * 22 = 22 := by norm_num
  rw [hk, pc_22, pc_8]
  exact sq_4

lemma wit_23 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 23 ∧
    IsSquare (primeCounting (primeCounting (k * 23))) := by
  refine ⟨1, by norm_num, by norm_num, ?_⟩
  have hk : (1 : ℕ) * 23 = 23 := by norm_num
  rw [hk, pc_23, pc_9]
  exact sq_4

lemma wit_24 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 24 ∧
    IsSquare (primeCounting (primeCounting (k * 24))) := by
  refine ⟨1, by norm_num, by norm_num, ?_⟩
  have hk : (1 : ℕ) * 24 = 24 := by norm_num
  rw [hk, pc_24, pc_9]
  exact sq_4

lemma wit_25 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 25 ∧
    IsSquare (primeCounting (primeCounting (k * 25))) := by
  refine ⟨1, by norm_num, by norm_num, ?_⟩
  have hk : (1 : ℕ) * 25 = 25 := by norm_num
  rw [hk, pc_25, pc_9]
  exact sq_4

lemma wit_26 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 26 ∧
    IsSquare (primeCounting (primeCounting (k * 26))) := by
  refine ⟨1, by norm_num, by norm_num, ?_⟩
  have hk : (1 : ℕ) * 26 = 26 := by norm_num
  rw [hk, pc_26, pc_9]
  exact sq_4

lemma wit_27 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 27 ∧
    IsSquare (primeCounting (primeCounting (k * 27))) := by
  refine ⟨1, by norm_num, by norm_num, ?_⟩
  have hk : (1 : ℕ) * 27 = 27 := by norm_num
  rw [hk, pc_27, pc_9]
  exact sq_4

lemma wit_28 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 28 ∧
    IsSquare (primeCounting (primeCounting (k * 28))) := by
  refine ⟨1, by norm_num, by norm_num, ?_⟩
  have hk : (1 : ℕ) * 28 = 28 := by norm_num
  rw [hk, pc_28, pc_9]
  exact sq_4

lemma wit_29 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 29 ∧
    IsSquare (primeCounting (primeCounting (k * 29))) := by
  refine ⟨1, by norm_num, by norm_num, ?_⟩
  have hk : (1 : ℕ) * 29 = 29 := by norm_num
  rw [hk, pc_29, pc_10]
  exact sq_4

lemma wit_30 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 30 ∧
    IsSquare (primeCounting (primeCounting (k * 30))) := by
  refine ⟨1, by norm_num, by norm_num, ?_⟩
  have hk : (1 : ℕ) * 30 = 30 := by norm_num
  rw [hk, pc_30, pc_10]
  exact sq_4

lemma wit_31 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 31 ∧
    IsSquare (primeCounting (primeCounting (k * 31))) := by
  refine ⟨3, by norm_num, by norm_num, ?_⟩
  have hk : (3 : ℕ) * 31 = 93 := by norm_num
  rw [hk, pc_93, pc_24]
  exact sq_9

lemma wit_32 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 32 ∧
    IsSquare (primeCounting (primeCounting (k * 32))) := by
  refine ⟨3, by norm_num, by norm_num, ?_⟩
  have hk : (3 : ℕ) * 32 = 96 := by norm_num
  rw [hk, pc_96, pc_24]
  exact sq_9

lemma wit_33 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 33 ∧
    IsSquare (primeCounting (primeCounting (k * 33))) := by
  refine ⟨3, by norm_num, by norm_num, ?_⟩
  have hk : (3 : ℕ) * 33 = 99 := by norm_num
  rw [hk, pc_99, pc_25]
  exact sq_9

lemma wit_34 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 34 ∧
    IsSquare (primeCounting (primeCounting (k * 34))) := by
  refine ⟨3, by norm_num, by norm_num, ?_⟩
  have hk : (3 : ℕ) * 34 = 102 := by norm_num
  rw [hk, pc_102, pc_26]
  exact sq_9

lemma wit_35 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 35 ∧
    IsSquare (primeCounting (primeCounting (k * 35))) := by
  refine ⟨3, by norm_num, by norm_num, ?_⟩
  have hk : (3 : ℕ) * 35 = 105 := by norm_num
  rw [hk, pc_105, pc_27]
  exact sq_9

lemma wit_36 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 36 ∧
    IsSquare (primeCounting (primeCounting (k * 36))) := by
  refine ⟨3, by norm_num, by norm_num, ?_⟩
  have hk : (3 : ℕ) * 36 = 108 := by norm_num
  rw [hk, pc_108, pc_28]
  exact sq_9

lemma wit_37 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 37 ∧
    IsSquare (primeCounting (primeCounting (k * 37))) := by
  refine ⟨7, by norm_num, by norm_num, ?_⟩
  have hk : (7 : ℕ) * 37 = 259 := by norm_num
  rw [hk, pc_259, pc_55]
  exact sq_16

lemma wit_38 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 38 ∧
    IsSquare (primeCounting (primeCounting (k * 38))) := by
  refine ⟨7, by norm_num, by norm_num, ?_⟩
  have hk : (7 : ℕ) * 38 = 266 := by norm_num
  rw [hk, pc_266, pc_56]
  exact sq_16

lemma wit_39 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 39 ∧
    IsSquare (primeCounting (primeCounting (k * 39))) := by
  refine ⟨7, by norm_num, by norm_num, ?_⟩
  have hk : (7 : ℕ) * 39 = 273 := by norm_num
  rw [hk, pc_273, pc_58]
  exact sq_16

lemma wit_40 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 40 ∧
    IsSquare (primeCounting (primeCounting (k * 40))) := by
  refine ⟨13, by norm_num, by norm_num, ?_⟩
  have hk : (13 : ℕ) * 40 = 520 := by norm_num
  rw [hk, pc_520, pc_97]
  exact sq_25

lemma wit_41 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 41 ∧
    IsSquare (primeCounting (primeCounting (k * 41))) := by
  refine ⟨6, by norm_num, by norm_num, ?_⟩
  have hk : (6 : ℕ) * 41 = 246 := by norm_num
  rw [hk, pc_246, pc_53]
  exact sq_16

lemma wit_42 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 42 ∧
    IsSquare (primeCounting (primeCounting (k * 42))) := by
  refine ⟨2, by norm_num, by norm_num, ?_⟩
  have hk : (2 : ℕ) * 42 = 84 := by norm_num
  rw [hk, pc_84, pc_23]
  exact sq_9

lemma wit_43 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 43 ∧
    IsSquare (primeCounting (primeCounting (k * 43))) := by
  refine ⟨2, by norm_num, by norm_num, ?_⟩
  have hk : (2 : ℕ) * 43 = 86 := by norm_num
  rw [hk, pc_86, pc_23]
  exact sq_9

lemma wit_44 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 44 ∧
    IsSquare (primeCounting (primeCounting (k * 44))) := by
  refine ⟨2, by norm_num, by norm_num, ?_⟩
  have hk : (2 : ℕ) * 44 = 88 := by norm_num
  rw [hk, pc_88, pc_23]
  exact sq_9

lemma wit_45 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 45 ∧
    IsSquare (primeCounting (primeCounting (k * 45))) := by
  refine ⟨2, by norm_num, by norm_num, ?_⟩
  have hk : (2 : ℕ) * 45 = 90 := by norm_num
  rw [hk, pc_90, pc_24]
  exact sq_9

lemma wit_46 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 46 ∧
    IsSquare (primeCounting (primeCounting (k * 46))) := by
  refine ⟨2, by norm_num, by norm_num, ?_⟩
  have hk : (2 : ℕ) * 46 = 92 := by norm_num
  rw [hk, pc_92, pc_24]
  exact sq_9

lemma wit_47 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 47 ∧
    IsSquare (primeCounting (primeCounting (k * 47))) := by
  refine ⟨2, by norm_num, by norm_num, ?_⟩
  have hk : (2 : ℕ) * 47 = 94 := by norm_num
  rw [hk, pc_94, pc_24]
  exact sq_9

lemma wit_48 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 48 ∧
    IsSquare (primeCounting (primeCounting (k * 48))) := by
  refine ⟨2, by norm_num, by norm_num, ?_⟩
  have hk : (2 : ℕ) * 48 = 96 := by norm_num
  rw [hk, pc_96, pc_24]
  exact sq_9

lemma wit_49 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 49 ∧
    IsSquare (primeCounting (primeCounting (k * 49))) := by
  refine ⟨2, by norm_num, by norm_num, ?_⟩
  have hk : (2 : ℕ) * 49 = 98 := by norm_num
  rw [hk, pc_98, pc_25]
  exact sq_9

lemma wit_50 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 50 ∧
    IsSquare (primeCounting (primeCounting (k * 50))) := by
  refine ⟨2, by norm_num, by norm_num, ?_⟩
  have hk : (2 : ℕ) * 50 = 100 := by norm_num
  rw [hk, pc_100, pc_25]
  exact sq_9

lemma wit_51 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 51 ∧
    IsSquare (primeCounting (primeCounting (k * 51))) := by
  refine ⟨2, by norm_num, by norm_num, ?_⟩
  have hk : (2 : ℕ) * 51 = 102 := by norm_num
  rw [hk, pc_102, pc_26]
  exact sq_9

lemma wit_52 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 52 ∧
    IsSquare (primeCounting (primeCounting (k * 52))) := by
  refine ⟨2, by norm_num, by norm_num, ?_⟩
  have hk : (2 : ℕ) * 52 = 104 := by norm_num
  rw [hk, pc_104, pc_27]
  exact sq_9

lemma wit_53 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 53 ∧
    IsSquare (primeCounting (primeCounting (k * 53))) := by
  refine ⟨2, by norm_num, by norm_num, ?_⟩
  have hk : (2 : ℕ) * 53 = 106 := by norm_num
  rw [hk, pc_106, pc_27]
  exact sq_9

lemma wit_54 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 54 ∧
    IsSquare (primeCounting (primeCounting (k * 54))) := by
  refine ⟨2, by norm_num, by norm_num, ?_⟩
  have hk : (2 : ℕ) * 54 = 108 := by norm_num
  rw [hk, pc_108, pc_28]
  exact sq_9

lemma wit_55 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 55 ∧
    IsSquare (primeCounting (primeCounting (k * 55))) := by
  refine ⟨5, by norm_num, by norm_num, ?_⟩
  have hk : (5 : ℕ) * 55 = 275 := by norm_num
  rw [hk, pc_275, pc_58]
  exact sq_16

lemma wit_56 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 56 ∧
    IsSquare (primeCounting (primeCounting (k * 56))) := by
  refine ⟨16, by norm_num, by norm_num, ?_⟩
  have hk : (16 : ℕ) * 56 = 896 := by norm_num
  rw [hk, pc_896, pc_154]
  exact sq_36

lemma wit_57 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 57 ∧
    IsSquare (primeCounting (primeCounting (k * 57))) := by
  refine ⟨9, by norm_num, by norm_num, ?_⟩
  have hk : (9 : ℕ) * 57 = 513 := by norm_num
  rw [hk, pc_513, pc_97]
  exact sq_25

lemma wit_58 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 58 ∧
    IsSquare (primeCounting (primeCounting (k * 58))) := by
  refine ⟨9, by norm_num, by norm_num, ?_⟩
  have hk : (9 : ℕ) * 58 = 522 := by norm_num
  rw [hk, pc_522, pc_98]
  exact sq_25

lemma wit_59 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 59 ∧
    IsSquare (primeCounting (primeCounting (k * 59))) := by
  refine ⟨9, by norm_num, by norm_num, ?_⟩
  have hk : (9 : ℕ) * 59 = 531 := by norm_num
  rw [hk, pc_531, pc_99]
  exact sq_25

lemma wit_60 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 60 ∧
    IsSquare (primeCounting (primeCounting (k * 60))) := by
  refine ⟨9, by norm_num, by norm_num, ?_⟩
  have hk : (9 : ℕ) * 60 = 540 := by norm_num
  rw [hk, pc_540, pc_99]
  exact sq_25

lemma wit_61 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 61 ∧
    IsSquare (primeCounting (primeCounting (k * 61))) := by
  refine ⟨4, by norm_num, by norm_num, ?_⟩
  have hk : (4 : ℕ) * 61 = 244 := by norm_num
  rw [hk, pc_244, pc_53]
  exact sq_16

lemma wit_62 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 62 ∧
    IsSquare (primeCounting (primeCounting (k * 62))) := by
  refine ⟨4, by norm_num, by norm_num, ?_⟩
  have hk : (4 : ℕ) * 62 = 248 := by norm_num
  rw [hk, pc_248, pc_53]
  exact sq_16

lemma wit_63 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 63 ∧
    IsSquare (primeCounting (primeCounting (k * 63))) := by
  refine ⟨4, by norm_num, by norm_num, ?_⟩
  have hk : (4 : ℕ) * 63 = 252 := by norm_num
  rw [hk, pc_252, pc_54]
  exact sq_16

lemma wit_64 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 64 ∧
    IsSquare (primeCounting (primeCounting (k * 64))) := by
  refine ⟨4, by norm_num, by norm_num, ?_⟩
  have hk : (4 : ℕ) * 64 = 256 := by norm_num
  rw [hk, pc_256, pc_54]
  exact sq_16

lemma wit_65 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 65 ∧
    IsSquare (primeCounting (primeCounting (k * 65))) := by
  refine ⟨4, by norm_num, by norm_num, ?_⟩
  have hk : (4 : ℕ) * 65 = 260 := by norm_num
  rw [hk, pc_260, pc_55]
  exact sq_16

lemma wit_66 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 66 ∧
    IsSquare (primeCounting (primeCounting (k * 66))) := by
  refine ⟨4, by norm_num, by norm_num, ?_⟩
  have hk : (4 : ℕ) * 66 = 264 := by norm_num
  rw [hk, pc_264, pc_56]
  exact sq_16

lemma wit_67 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 67 ∧
    IsSquare (primeCounting (primeCounting (k * 67))) := by
  refine ⟨4, by norm_num, by norm_num, ?_⟩
  have hk : (4 : ℕ) * 67 = 268 := by norm_num
  rw [hk, pc_268, pc_56]
  exact sq_16

lemma wit_68 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 68 ∧
    IsSquare (primeCounting (primeCounting (k * 68))) := by
  refine ⟨4, by norm_num, by norm_num, ?_⟩
  have hk : (4 : ℕ) * 68 = 272 := by norm_num
  rw [hk, pc_272, pc_58]
  exact sq_16

lemma wit_69 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 69 ∧
    IsSquare (primeCounting (primeCounting (k * 69))) := by
  refine ⟨4, by norm_num, by norm_num, ?_⟩
  have hk : (4 : ℕ) * 69 = 276 := by norm_num
  rw [hk, pc_276, pc_58]
  exact sq_16

lemma wit_70 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 70 ∧
    IsSquare (primeCounting (primeCounting (k * 70))) := by
  refine ⟨13, by norm_num, by norm_num, ?_⟩
  have hk : (13 : ℕ) * 70 = 910 := by norm_num
  rw [hk, pc_910, pc_155]
  exact sq_36

end oeis_a239884_H1

open oeis_a239884_H1

theorem OMA.solution : OMA.R_oeis_a239884_R1.H1 := by
  intro n hn h1
  interval_cases n
  · exact wit_1
  · exact wit_2
  · exact wit_3
  · exact wit_4
  · exact wit_5
  · exact wit_6
  · exact wit_7
  · exact wit_8
  · exact wit_9
  · exact wit_10
  · exact wit_11
  · exact wit_12
  · exact wit_13
  · exact wit_14
  · exact wit_15
  · exact wit_16
  · exact wit_17
  · exact wit_18
  · exact wit_19
  · exact wit_20
  · exact wit_21
  · exact wit_22
  · exact wit_23
  · exact wit_24
  · exact wit_25
  · exact wit_26
  · exact wit_27
  · exact wit_28
  · exact wit_29
  · exact wit_30
  · exact wit_31
  · exact wit_32
  · exact wit_33
  · exact wit_34
  · exact wit_35
  · exact wit_36
  · exact wit_37
  · exact wit_38
  · exact wit_39
  · exact wit_40
  · exact wit_41
  · exact wit_42
  · exact wit_43
  · exact wit_44
  · exact wit_45
  · exact wit_46
  · exact wit_47
  · exact wit_48
  · exact wit_49
  · exact wit_50
  · exact wit_51
  · exact wit_52
  · exact wit_53
  · exact wit_54
  · exact wit_55
  · exact wit_56
  · exact wit_57
  · exact wit_58
  · exact wit_59
  · exact wit_60
  · exact wit_61
  · exact wit_62
  · exact wit_63
  · exact wit_64
  · exact wit_65
  · exact wit_66
  · exact wit_67
  · exact wit_68
  · exact wit_69
  · exact wit_70

