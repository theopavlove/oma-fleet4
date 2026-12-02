import OMAReductions.R_oeis_a113917_R1
import Mathlib.Data.Nat.Digits.Lemmas
import Mathlib.Order.Bounds.Basic
import Mathlib.Logic.Relation

/-!
Step oeis-a113917.R1.H1: in base `2^k` the orbit of 2 under zero-split squaring is finite.
Credit: @theopavlove
-/

open OMA.S_oeis_a113917

private theorem digits_pow2_square {k e : ℕ} (hk : 0 < k) :
    Nat.digits (2 ^ k) ((2 ^ e) ^ 2) =
      List.replicate (2 * e / k) 0 ++ [2 ^ (2 * e % k)] := by
  set b := 2 ^ k
  set r := 2 * e % k
  set q := 2 * e / k
  have hb1 : 1 < b := Nat.one_lt_pow (Nat.ne_of_gt hk) (by decide : 1 < 2)
  have hrk : r < k := Nat.mod_lt _ hk
  have hdecomp : 2 * e = k * q + r := by
    simpa [q, r, Nat.mul_comm q k] using (Nat.div_add_mod (2 * e) k).symm
  have hpow : (2 ^ e) ^ 2 = b ^ q * 2 ^ r := by
    calc
      (2 ^ e) ^ 2 = 2 ^ (2 * e) := by ring
      _ = 2 ^ (k * q + r) := by rw [hdecomp]
      _ = 2 ^ (k * q) * 2 ^ r := pow_add _ _ _
      _ = (2 ^ k) ^ q * 2 ^ r := by rw [pow_mul]
  have hdr : 0 < 2 ^ r := Nat.pow_pos (by decide)
  have hrb : 2 ^ r < b := Nat.pow_lt_pow_right (by decide : 1 < 2) hrk
  have hdm : Nat.digits b (2 ^ r) = [2 ^ r] := Nat.digits_of_lt b (2 ^ r) hdr.ne' hrb
  rw [hpow, Nat.digits_base_pow_mul hb1 hdr, hdm]

private theorem block_of_single_nonzero {q d : ℕ} {left block right : List ℕ}
    (hd : d ≠ 0) (hne : block ≠ []) (hnz : ∀ x ∈ block, x ≠ 0)
    (heq : left ++ block ++ right = List.replicate q 0 ++ [d]) :
    block = [d] := by
  let p : ℕ → Bool := fun x => decide (x ≠ 0)
  have hfilt : left.filter p ++ block.filter p ++ right.filter p = [d] := by
    have h := congrArg (List.filter p) heq
    have hrhs : (List.replicate q 0 ++ [d]).filter p = [d] := by
      simp [p, List.filter_append, hd]
    rw [List.filter_append, List.filter_append, hrhs] at h
    exact h
  have hbf : block.filter p = block := by
    apply List.filter_eq_self.mpr
    intro x hx
    exact decide_eq_true (hnz x hx)
  rw [hbf] at hfilt
  have hlen :
      (left.filter p).length + block.length + (right.filter p).length = 1 := by
    have h := congrArg List.length hfilt
    -- expand append lengths
    rw [List.length_append, List.length_append, List.length_singleton] at h
    -- h: |lf| + (|block| + |rf|) = 1
    linarith
  have hbpos : 0 < block.length := List.length_pos_iff.mpr hne
  have hbl1 : block.length = 1 := by omega
  have hl : left.filter p = [] := by
    have : (left.filter p).length = 0 := by omega
    exact List.eq_nil_of_length_eq_zero this
  have hr : right.filter p = [] := by
    have : (right.filter p).length = 0 := by omega
    exact List.eq_nil_of_length_eq_zero this
  have : block = [d] := by
    simpa [hl, hr] using hfilt
  exact this

private theorem zeroSplit_pow2 {k e y : ℕ} (hk : 0 < k)
    (h : ZeroSplit (2 ^ k) (2 ^ e) y) : y = 2 ^ (2 * e % k) := by
  set r := 2 * e % k
  set q := 2 * e / k
  have hdigits := digits_pow2_square (k := k) (e := e) hk
  obtain ⟨left, block, right, hdig, hne, hnz, _, _, rfl⟩ := h
  have heq : left ++ block ++ right = List.replicate q 0 ++ [2 ^ r] := by
    have := hdig.symm
    rwa [hdigits] at this
  have hdr : 2 ^ r ≠ 0 := (Nat.pow_pos (by decide : 0 < 2)).ne'
  have hblock := block_of_single_nonzero hdr hne hnz heq
  rw [hblock, Nat.ofDigits_singleton]


-- redo induction without sorry
private theorem reachable_pow_and_le {k : ℕ} (hk : 0 < k) :
    ∀ y, Relation.ReflTransGen (ZeroSplit (2 ^ k)) 2 y → ∃ e : ℕ, y = 2 ^ e ∧ e ≤ k := by
  intro y h
  induction h with
  | refl => exact ⟨1, rfl, hk⟩
  | tail hprev hstep ih =>
    obtain ⟨e, rfl, _⟩ := ih
    refine ⟨2 * e % k, ?_, le_of_lt (Nat.mod_lt _ hk)⟩
    exact zeroSplit_pow2 hk hstep

private theorem reachable_le {k y : ℕ} (hk : 0 < k)
    (h : Relation.ReflTransGen (ZeroSplit (2 ^ k)) 2 y) : y ≤ 2 ^ k := by
  obtain ⟨e, rfl, he⟩ := reachable_pow_and_le hk y h
  exact Nat.pow_le_pow_right (by decide : (0 : ℕ) < 2) he

theorem OMA.solution : OMA.R_oeis_a113917_R1.H1 := by
  intro k hk
  set S := {y : ℕ | Relation.ReflTransGen (ZeroSplit (2 ^ k)) 2 y}
  have h2 : (2 : ℕ) ∈ S := Relation.ReflTransGen.refl
  have hne : S.Nonempty := ⟨2, h2⟩
  have hsubset : S ⊆ Set.Iic (2 ^ k) := fun y hy => reachable_le hk hy
  have hfin : S.Finite := (Set.finite_Iic (2 ^ k)).subset hsubset
  have hbdd : BddAbove S := hfin.bddAbove
  exact ⟨sSup S, Nat.sSup_mem hne hbdd, fun y hy => le_csSup hbdd hy⟩
