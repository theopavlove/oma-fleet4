import OMAReductions.R_wp_is_every_finitely_presented_periodic_group_finite_R1
import Mathlib.GroupTheory.FreeGroup.Basic
import Mathlib.GroupTheory.PresentedGroup
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Tactic

-- Step wp-is-every-finitely-presented-periodic-group-finite.R1.H1
-- Credit: @theopavlove
-- Transfer finite-relator Finset presentations with n >= 2 to arbitrary finite relation sets.

open PresentedGroup

/-- Free groups on a nonempty type are never torsion monoids. -/
lemma not_isMulTorsion_freeGroup {α : Type*} [Nonempty α] :
    ¬ IsMulTorsion (FreeGroup α) := by
  intro h
  inhabit α
  set g := FreeGroup.of (default : α)
  obtain ⟨n, hn, hpow⟩ := isOfFinOrder_iff_pow_eq_one.mp (h g)
  have g1 : g = 1 :=
    IsMulTorsionFree.pow_left_injective (M := FreeGroup α) hn.ne' (by simpa using hpow)
  exact FreeGroup.of_ne_one _ g1

/-- Rank-zero free groups (and all their presentations) are finite. -/
lemma finite_presented_rank_zero (s : Set (FreeGroup (Fin 0))) :
    Finite (PresentedGroup s) := by
  have : Subsingleton (FreeGroup (Fin 0)) := Unique.instSubsingleton
  have : Subsingleton (PresentedGroup s) := Quotient.instSubsingletonQuotient _
  exact Finite.of_subsingleton

/-- Rank-one torsion presentations are finite cyclic groups. -/
lemma finite_presented_rank_one (s : Set (FreeGroup (Fin 1)))
    (htor : IsMulTorsion (PresentedGroup s)) : Finite (PresentedGroup s) := by
  let g : PresentedGroup s := of (0 : Fin 1)
  have hgen : Subgroup.zpowers g = ⊤ := by
    have hr : Set.range (of (rels := s)) = {g} := by
      ext x
      constructor
      · rintro ⟨i, rfl⟩
        fin_cases i
        rfl
      · rintro rfl
        exact ⟨0, rfl⟩
    simpa [hr, Subgroup.zpowers_eq_closure] using PresentedGroup.closure_range_of s
  have hfin : Finite (Subgroup.zpowers g) := by
    have hf : (Subgroup.zpowers g : Set (PresentedGroup s)).Finite :=
      (htor g).finite_zpowers
    exact hf.to_subtype
  rw [hgen] at hfin
  exact Finite.of_equiv _ (Subgroup.topEquiv (G := PresentedGroup s)).toEquiv

/-- The empty presentation of a free group is the free group itself. -/
def emptyPresentationEquiv (α : Type*) :
    PresentedGroup (∅ : Set (FreeGroup α)) ≃* FreeGroup α :=
  (QuotientGroup.quotientMulEquivOfEq Subgroup.normalClosure_empty).trans
    QuotientGroup.quotientBot

theorem OMA.solution :
    OMA.R_wp_is_every_finitely_presented_periodic_group_finite_R1.H1 := by
  intro hyp n s hs htor
  match n with
  | 0 => exact finite_presented_rank_zero s
  | 1 => exact finite_presented_rank_one s htor
  | n + 2 =>
    have hn : 2 ≤ n + 2 := Nat.le_add_left _ _
    by_cases he : s = ∅
    · subst he
      let e := emptyPresentationEquiv (Fin (n + 2))
      have htorF : IsMulTorsion (FreeGroup (Fin (n + 2))) := by
        intro x
        obtain ⟨k, hk, hpow⟩ := isOfFinOrder_iff_pow_eq_one.mp (htor (e.symm x))
        refine isOfFinOrder_iff_pow_eq_one.mpr ⟨k, hk, ?_⟩
        have : e (e.symm x ^ k) = e 1 := congrArg e hpow
        calc x ^ k = e (e.symm x) ^ k := by rw [e.apply_symm_apply]
          _ = e (e.symm x ^ k) := (map_pow e _ _).symm
          _ = e 1 := this
          _ = 1 := map_one e
      exact (not_isMulTorsion_freeGroup htorF).elim
    · classical
      set R : Finset (FreeGroup (Fin (n + 2))) := hs.toFinset
      have hRcoe : (R : Set (FreeGroup (Fin (n + 2)))) = s := hs.coe_toFinset
      have hRne : R.Nonempty := by
        rw [Finset.nonempty_iff_ne_empty]
        intro hempty
        apply he
        rw [← hRcoe, hempty, Finset.coe_empty]
      have htorR : IsMulTorsion (PresentedGroup (R : Set (FreeGroup (Fin (n + 2))))) := by
        rwa [hRcoe]
      have hfin := hyp (n + 2) R hn hRne htorR
      rwa [hRcoe] at hfin
