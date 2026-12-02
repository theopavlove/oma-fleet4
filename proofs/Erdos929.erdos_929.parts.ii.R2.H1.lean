import OMAReductions.R_Erdos929_erdos_929_parts_ii_R2
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Positivity
import Mathlib.Order.Filter.AtTopBot.Basic

/-!
Step Erdos929.erdos_929.parts.ii.R2.H1: bridge from integer exponents `1 - 1/m` to real `1 - ε`.
Credit: @theopavlove
-/

open Filter Erdos929

/-- For every positive real `ε` there is a positive natural `m` with `1/m < ε`. -/
private theorem exists_nat_inv_lt {ε : ℝ} (hε : 0 < ε) :
    ∃ m : ℕ, 0 < m ∧ (1 : ℝ) / m < ε := by
  obtain ⟨N, hN⟩ := exists_nat_gt (1 / ε)
  -- N > 1/ε ≥ 0 so N ≥ 1
  have hNpos : 0 < N := by
    have : (0 : ℝ) < 1 / ε := one_div_pos.mpr hε
    have : (0 : ℝ) < N := lt_trans this hN
    exact_mod_cast this
  refine ⟨N, hNpos, ?_⟩
  have hNre : (0 : ℝ) < N := by exact_mod_cast hNpos
  rw [div_lt_iff₀ hNre]
  -- 1 < ε * N  from  N > 1/ε
  calc
    (1 : ℝ) = ε * (1 / ε) := by field_simp [ne_of_gt hε]
    _ < ε * N := mul_lt_mul_of_pos_left hN hε

theorem OMA.solution : OMA.R_Erdos929_erdos_929_parts_ii_R2.H1 := by
  intro h ε hε
  obtain ⟨m, hmpos, hmε⟩ := exists_nat_inv_lt hε
  have hEv := h m hmpos
  filter_upwards [hEv, eventually_gt_atTop 0] with k hk hk0
  have hk1 : 1 ≤ k := Nat.succ_le_iff.mpr hk0
  have hkR : (0 : ℝ) ≤ k := Nat.cast_nonneg _
  have hkRpos : (0 : ℝ) < k := by exact_mod_cast hk0
  have hmR : (0 : ℝ) < m := by exact_mod_cast hmpos
  have hpow : (k : ℝ) ^ (m - 1) ≤ (S k : ℝ) ^ m := by exact_mod_cast hk
  have hroot : (k : ℝ) ^ (((m - 1 : ℕ) : ℝ) / m) ≤ (S k : ℝ) := by
    have h1 : 0 ≤ (k : ℝ) ^ (m - 1) := by positivity
    have hle := Real.rpow_le_rpow h1 hpow (le_of_lt (one_div_pos.mpr hmR))
    have hl : ((k : ℝ) ^ (m - 1)) ^ ((1 : ℝ) / m) =
        (k : ℝ) ^ (((m - 1 : ℕ) : ℝ) / m) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hkR]
      ring_nf
    have hr : ((S k : ℝ) ^ m) ^ ((1 : ℝ) / m) = (S k : ℝ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg _),
        mul_one_div_cancel (ne_of_gt hmR), Real.rpow_one]
    calc
      (k : ℝ) ^ (((m - 1 : ℕ) : ℝ) / m)
          = ((k : ℝ) ^ (m - 1)) ^ ((1 : ℝ) / m) := hl.symm
      _ ≤ ((S k : ℝ) ^ m) ^ ((1 : ℝ) / m) := hle
      _ = (S k : ℝ) := hr
  have hexp : (1 : ℝ) - ε ≤ ((m - 1 : ℕ) : ℝ) / m := by
    have hrewrite : ((m - 1 : ℕ) : ℝ) / m = (1 : ℝ) - 1 / m := by
      cases m with
      | zero => cases hmpos
      | succ m' =>
        simp [Nat.cast_succ]
        field_simp
        ring
    rw [hrewrite]
    linarith
  have hmono : (k : ℝ) ^ (1 - ε) ≤ (k : ℝ) ^ (((m - 1 : ℕ) : ℝ) / m) :=
    Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hk1) hexp
  exact hmono.trans hroot
