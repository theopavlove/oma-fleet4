import OMAReductions.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R4

/-!
Split the dyadic logarithmic growth assertion into a finite-order
continuation and one-sided bounds on the descent counts. The geometric
bounds may have different constants. Their logarithms divided by the level
converge to the same limit, so the identity subsequence suffices.
-/

namespace OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R4_H2_R1

open Filter
open scoped Topology

/-- Existence of a continuation of finite nonnegative central order. -/
def H1 : Prop :=
  ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic],
    ∃ (L : ℂ → ℂ) (a : ℕ), HasseWeil.HasMeromorphicContinuation E L ∧
      meromorphicOrderAt L 1 = a

/-- A lower bound for the dyadic descent counts at analytic order `a`. -/
def H2 : Prop :=
  ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic] (L : ℂ → ℂ) (a : ℕ),
    HasseWeil.HasMeromorphicContinuation E L → meromorphicOrderAt L 1 = a →
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ n : ℕ in atTop,
      c * (2 : ℝ) ^ (a * n) ≤
        ((Nat.card (E.Point ⧸ (nsmulAddMonoidHom (2 ^ n) : E.Point →+ E.Point).range) *
          Nat.card {x : E.tateShafarevich // (2 ^ n : ℕ) • x = 0} : ℕ) : ℝ)

/-- An upper bound for the dyadic descent counts at analytic order `a`. -/
def H3 : Prop :=
  ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic] (L : ℂ → ℂ) (a : ℕ),
    HasseWeil.HasMeromorphicContinuation E L → meromorphicOrderAt L 1 = a →
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ n : ℕ in atTop,
        ((Nat.card (E.Point ⧸ (nsmulAddMonoidHom (2 ^ n) : E.Point →+ E.Point).range) *
          Nat.card {x : E.tateShafarevich // (2 ^ n : ℕ) • x = 0} : ℕ) : ℝ) ≤
      c * (2 : ℝ) ^ (a * n)

lemma log_slope_of_geometric_bounds (X : ℕ → ℕ) (a : ℕ) {c C : ℝ}
    (hc : 0 < c) (hC : 0 < C)
    (hlo : ∀ᶠ n : ℕ in atTop, c * (2 : ℝ) ^ (a * n) ≤ X n)
    (hhi : ∀ᶠ n : ℕ in atTop, (X n : ℝ) ≤ C * (2 : ℝ) ^ (a * n)) :
    Tendsto (fun n : ℕ ↦ Real.log (X n) / n) atTop (𝓝 ((a : ℝ) * Real.log 2)) := by
  have lim (k : ℝ) : Tendsto (fun n : ℕ ↦ Real.log k / n + (a : ℝ) * Real.log 2)
      atTop (𝓝 ((a : ℝ) * Real.log 2)) := by
    have h := (tendsto_inv_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul (Real.log k)
    simpa only [div_eq_mul_inv, mul_zero, zero_add] using h.add_const ((a : ℝ) * Real.log 2)
  have log_scale (k : ℝ) (hk : 0 < k) (n : ℕ) (hn : 0 < n) :
      Real.log (k * (2 : ℝ) ^ (a * n)) / n = Real.log k / n + (a : ℝ) * Real.log 2 := by
    rw [Real.log_mul hk.ne' (by positivity), Real.log_pow, Nat.cast_mul]
    have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
    field_simp [hn']
  have hLower : ∀ᶠ n : ℕ in atTop,
      Real.log c / n + (a : ℝ) * Real.log 2 ≤ Real.log (X n) / n := by
    filter_upwards [hlo, eventually_gt_atTop (0 : ℕ)] with n h hn
    rw [← log_scale c hc n hn]
    exact (div_le_div_iff_of_pos_right (Nat.cast_pos.mpr hn)).mpr
      (Real.log_le_log (by positivity) h)
  have hUpper : ∀ᶠ n : ℕ in atTop,
      Real.log (X n) / n ≤ Real.log C / n + (a : ℝ) * Real.log 2 := by
    filter_upwards [hhi, hlo, eventually_gt_atTop (0 : ℕ)] with n h h' hn
    rw [← log_scale C hC n hn]
    have hx : 0 < (X n : ℝ) := (show 0 < c * (2 : ℝ) ^ (a * n) by positivity).trans_le h'
    exact (div_le_div_iff_of_pos_right (Nat.cast_pos.mpr hn)).mpr (Real.log_le_log hx h)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' (lim c) (lim C) hLower hUpper

theorem main : H1 → H2 → H3 → OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R4.H2 := by
  intro hCont hLo hHi E _
  obtain ⟨L, a, hL, hOrd⟩ := hCont E
  obtain ⟨c, hc, hlo⟩ := hLo E L a hL hOrd
  obtain ⟨C, hC, hhi⟩ := hHi E L a hL hOrd
  exact ⟨L, a, id, hL, hOrd, tendsto_id, log_slope_of_geometric_bounds _ a hc hC hlo hhi⟩

end OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R4_H2_R1
