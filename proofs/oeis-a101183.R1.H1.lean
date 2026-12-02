import OMAReductions.R_oeis_a101183_R1

-- Step oeis-a101183.R1.H1: hypothesis H1 of reduction oeis-a101183.R1
-- Credit: @theopavlove
-- H1 := ∀ n : ℕ, 0 < n → n < 10 → ∃ k : ℕ, 0 < k ∧ n ∣ f^[k] n

open OMA.S_oeis_a101183

lemma f_of_lt_ten {n : ℕ} (hpos : 0 < n) (hn : n < 10) : f n = 2 * n := by
  have hd : Nat.digits 10 n = [n] := Nat.digits_of_lt 10 n hpos.ne' hn
  simp [f, hd]
  ring

theorem OMA.solution : OMA.R_oeis_a101183_R1.H1 := by
  intro n hpos hn
  refine ⟨1, by norm_num, ?_⟩
  rw [Function.iterate_one, f_of_lt_ten hpos hn]
  exact dvd_mul_left n 2
