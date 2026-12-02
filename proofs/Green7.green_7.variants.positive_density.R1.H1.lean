import OMAReductions.R_Green7_green_7_variants_positive_density_R1

/-!
# Density bridge for Green problem 7 (positive density of Ulam sequences)

Credit: @theopavlove
-/

open Filter Set Nat
open scoped Topology

namespace OMA.Green7DensityBridge

lemma partialDensity_eq (S : Set ℕ) {N : ℕ} (_hN : 1 ≤ N) :
    S.partialDensity Set.univ N = ((S ∩ Iio N).ncard : ℝ) / (N : ℝ) := by
  unfold partialDensity
  have h1 : S ∩ univ ∩ Iio N = S ∩ Iio N := by simp [inter_assoc]
  have h2 : univ ∩ Iio N = Iio N := by simp
  rw [h1, h2, ncard_Iio]

lemma one_div_m_le_partial (S : Set ℕ) {m N : ℕ} (hm : 1 ≤ m) (hN : 1 ≤ N)
    (hbound : N ≤ m * (S ∩ Iio N).ncard) :
    (1 : ℝ) / m ≤ S.partialDensity Set.univ N := by
  have hmpos : (0 : ℝ) < m := by exact_mod_cast hm
  have hNpos : (0 : ℝ) < N := by exact_mod_cast hN
  have hncard_pos : 0 < (S ∩ Iio N).ncard := by
    by_contra h0
    have hz : (S ∩ Iio N).ncard = 0 := Nat.eq_zero_of_not_pos h0
    have : N ≤ 0 := by simpa [hz] using hbound
    omega
  rw [partialDensity_eq S hN, le_div_iff₀ hNpos, one_div_mul_eq_div, div_le_iff₀ hmpos]
  have hR : (N : ℝ) ≤ (m : ℝ) * ((S ∩ Iio N).ncard : ℝ) := by exact_mod_cast hbound
  linarith

theorem frequent_bound_upperDensity {S : Set ℕ} {m : ℕ} (hm : 1 ≤ m)
    (h : ∀ N₀ : ℕ, ∃ N : ℕ, N₀ ≤ N ∧ 1 ≤ N ∧ N ≤ m * (S ∩ Iio N).ncard) :
    S.upperDensity > 0 := by
  have hmpos : (0 : ℝ) < m := by exact_mod_cast hm
  have hfreq : ∃ᶠ N : ℕ in atTop, (1 : ℝ) / m ≤ S.partialDensity Set.univ N := by
    rw [frequently_atTop]
    intro N₀
    obtain ⟨N, hN0, hN1, hbound⟩ := h N₀
    exact ⟨N, hN0, one_div_m_le_partial S hm hN1 hbound⟩
  have hbd : atTop.IsBoundedUnder (· ≤ ·) (fun N : ℕ => S.partialDensity Set.univ N) := by
    refine isBoundedUnder_of_eventually_le (a := (1 : ℝ)) ?_
    exact Eventually.of_forall fun N => partialDensity_le_one S univ N
  have hlim : (1 : ℝ) / m ≤ S.upperDensity := by
    simpa [upperDensity] using le_limsup_of_frequently_le hfreq hbd
  have : (0 : ℝ) < (1 : ℝ) / m := one_div_pos.mpr hmpos
  linarith

end OMA.Green7DensityBridge

theorem OMA.solution : OMA.R_Green7_green_7_variants_positive_density_R1.H1 := by
  intro hcore a ha
  obtain ⟨m, hm, hfreq⟩ := hcore a ha
  exact OMA.Green7DensityBridge.frequent_bound_upperDensity hm hfreq
