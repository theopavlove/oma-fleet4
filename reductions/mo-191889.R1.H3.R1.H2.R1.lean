import OMAReductions.R_mo_191889_R1_H3_R1
import Mathlib

-- Reduction mo-191889.R1.H3.R1.H2.R1 of step mo-191889.R1.H3.R1.H2
-- Credit: @theopavlove
--
-- The step covers every admissible cofactor k at least 337. The cofactor 337
-- itself is a fixed Gaussian chart exactly like the merged cofactors 73
-- through 289 (337 = 16^2+9^2, so the chart constants are A = -175, D = 288).
-- Every admissible cofactor between 353 and 10000 is likewise a fixed chart
-- over the box b < 3088257489493360278725196965477359217^(1/3)/k^(2/3); the
-- ranges are split so that each subproblem is a finite list of charts of the
-- already-merged kind. Above 10000 the size bound b^3*k^2 < N cuts in, and
-- b > 10000 caps k as well; that tail keeps the paper's congruent-number
-- input (the triangle hypothesis) for whoever attacks it.

namespace OMA.R_mo_191889_R1_H3_R1_H2_R1

/-- The 337 chart over its full size range: one Gaussian chart, as for 73. -/
def H1 : Prop :=
  ∀ b x y : ℕ, b ≤ 30071232849 → x.Coprime y → x^4+y^4=b^3*337^2 → False

/-- The admissible cofactors from 353 through 1000. -/
def H2 : Prop :=
  ∀ b k x y : ℕ, 10000 < b → b ≤ 29155558369 → Squarefree b →
    (∀ p ∈ b.primeFactors, p % 8 = 1) → 353 ≤ k → k ≤ 1000 →
    (∀ p ∈ k.primeFactors, p % 8 = 1) →
    (b%16=1 ∧ (b^3*k^2)%5 ∈ [1,2] ∧ (b^3*k^2)%13 ∈ [1,2,3,4,5,6,9,10,12] ∧
      (b^3*k^2)%29 ∈ [1,2,3,7,8,10,11,12,14,15,16,17,18,19,20,21,23,24,25,26,27]) →
    (∃ a d c : ℚ, 0 < a ∧ 0 < d ∧ 0 < c ∧ a^2+d^2=c^2 ∧ a*d=4*(b:ℚ)) →
    0 < x → x < y → y ≤ 1325648472 → x.Coprime y →
    x^4+y^4=b^3*k^2 → b^3*k^2 < 3088257489493360278725196965477359217 → False

/-- The admissible cofactors from 1001 through 10000. -/
def H3 : Prop :=
  ∀ b k x y : ℕ, 10000 < b → b ≤ 14552863285 → Squarefree b →
    (∀ p ∈ b.primeFactors, p % 8 = 1) → 1001 ≤ k → k ≤ 10000 →
    (∀ p ∈ k.primeFactors, p % 8 = 1) →
    (b%16=1 ∧ (b^3*k^2)%5 ∈ [1,2] ∧ (b^3*k^2)%13 ∈ [1,2,3,4,5,6,9,10,12] ∧
      (b^3*k^2)%29 ∈ [1,2,3,7,8,10,11,12,14,15,16,17,18,19,20,21,23,24,25,26,27]) →
    (∃ a d c : ℚ, 0 < a ∧ 0 < d ∧ 0 < c ∧ a^2+d^2=c^2 ∧ a*d=4*(b:ℚ)) →
    0 < x → x < y → y ≤ 1325648472 → x.Coprime y →
    x^4+y^4=b^3*k^2 → b^3*k^2 < 3088257489493360278725196965477359217 → False

/-- The tail: cofactors above 10000, where b^3*k^2 < N caps both parameters. -/
def H4 : Prop :=
  ∀ b k x y : ℕ, 10000 < b → b ≤ 3137200071 → Squarefree b →
    (∀ p ∈ b.primeFactors, p % 8 = 1) → 10001 ≤ k → k ≤ 1757080304798 →
    (∀ p ∈ k.primeFactors, p % 8 = 1) →
    (b%16=1 ∧ (b^3*k^2)%5 ∈ [1,2] ∧ (b^3*k^2)%13 ∈ [1,2,3,4,5,6,9,10,12] ∧
      (b^3*k^2)%29 ∈ [1,2,3,7,8,10,11,12,14,15,16,17,18,19,20,21,23,24,25,26,27]) →
    (∃ a d c : ℚ, 0 < a ∧ 0 < d ∧ 0 < c ∧ a^2+d^2=c^2 ∧ a*d=4*(b:ℚ)) →
    0 < x → x < y → y ≤ 1325648472 → x.Coprime y →
    x^4+y^4=b^3*k^2 → b^3*k^2 < 3088257489493360278725196965477359217 → False

theorem main : H1 → H2 → H3 → H4 → OMA.R_mo_191889_R1_H3_R1.H2 := by
  intro first second third fourth b k x y blo bhi sq primes h337 kres force filters tri hx hxy hy cop he cut
  have tiers : k = 337 ∨ 353 ≤ k := by
    by_cases lt : k < 353
    · have tab : ∀ i : Fin 353, (337 ≤ (i : ℕ)) → (∀ p ∈ (i : ℕ).primeFactors, p % 8 = 1) →
          (i : ℕ) = 337 := by decide +kernel
      exact Or.inl (tab ⟨k, lt⟩ h337 kres)
    · exact Or.inr (by omega)
  rcases tiers with rfl|big
  · exact first b x y bhi cop he
  · have cap353 : b ≤ 29155558369 := by
      by_contra! h
      exact absurd (force h) (by omega)
    by_cases mid : k ≤ 1000
    · exact second b k x y blo cap353 sq primes big mid kres filters tri hx hxy hy cop he cut
    · have cap1001 : b ≤ 14552863285 := by
        by_contra! h
        have num : 3088257489493360278725196965477359217 ≤ (14552863285+1)^3*1001^2 := by decide
        have grow := Nat.mul_le_mul (Nat.pow_le_pow_left (show 14552863285+1 ≤ b by omega) 3)
          (Nat.pow_le_pow_left (show 1001 ≤ k by omega) 2)
        omega
      by_cases high : k ≤ 10000
      · exact third b k x y blo cap1001 sq primes (by omega) high kres filters tri hx hxy hy cop he cut
      · have cap10001 : b ≤ 3137200071 := by
          by_contra! h
          have num : 3088257489493360278725196965477359217 ≤ (3137200071+1)^3*10001^2 := by decide
          have grow := Nat.mul_le_mul (Nat.pow_le_pow_left (show 3137200071+1 ≤ b by omega) 3)
            (Nat.pow_le_pow_left (show 10001 ≤ k by omega) 2)
          omega
        have kcap : k ≤ 1757080304798 := by
          by_contra! h
          have num : 3088257489493360278725196965477359217 < 10001^3*(1757080304798+1)^2 := by decide
          have grow := Nat.mul_le_mul (Nat.pow_le_pow_left (show 10001 ≤ b by omega) 3)
            (Nat.pow_le_pow_left (show 1757080304798+1 ≤ k by omega) 2)
          omega
        exact fourth b k x y blo cap10001 sq primes (by omega) kcap kres filters tri hx hxy hy cop he cut

end OMA.R_mo_191889_R1_H3_R1_H2_R1
