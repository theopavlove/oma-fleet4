import Mathlib

/-!
# White-noise robustness of rank-four three-qubit PPT states

Source: https://lefttosolve.com/physics/p/rank-four-ppt-white-noise
Credit: @theopavlove

The Hilbert space is `H = (ℂ^2)^{⊗3}`, realised as matrices indexed by `Idx = Fin 2 × Fin 2 × Fin 2`
(the three qubits, in order), so the computational product basis is `|i⟩ = |i.1⟩ ⊗ |i.2.1⟩ ⊗ |i.2.2⟩`.

A *density matrix* on `H` is Hermitian (`ρᴴ = ρ`), positive semidefinite
(`⟨x, ρ x⟩ ≥ 0` for every `x`) and has trace `1`.  Its *partial transpose on qubit `r`* is

`(ρ^{Γ,r})_{i,j} = ρ_{i[r ← j_r], j[r ← i_r]}`,

i.e. only the `r`-th coordinate is swapped between the row and the column index.  `ptranspose1`,
`ptranspose2`, `ptranspose3` below are `r = 1, 2, 3`.  A state is *PPT across all three cuts* when
`ρ` and each `ρ^{Γ,r}` are positive semidefinite.  (Only `ρ` has to be checked for Hermiticity:
the partial transpose of a Hermitian matrix on one factor is Hermitian again, since the partial
transpose commutes with `†` up to transposing the other factor.)

A matrix is *fully separable* when it is a finite convex combination of projectors
`|a ⊗ b ⊗ c⟩⟨a ⊗ b ⊗ c|` with `a, b, c ∈ ℂ^2` unit vectors: that is the convex hull of the pure
product states, finitely many terms being enough by definition of a convex combination
(`FullySeparable` below).

*White noise*: for `0 ≤ λ ≤ 1`, `noiseMixture ρ λ = (1 - λ) • ρ + λ • I₈/8`.  The white-noise
threshold of `ρ` is the least `λ` for which `noiseMixture ρ λ` is fully separable.

The question of Lilong Qian and Teng Zhang (arXiv:2611.24473, 2026, Section 6, question 1) is:

  for every PPT density matrix `ρ` on `H` of rank exactly four, is
  `noiseMixture ρ λ₀` fully separable at `λ₀ = 1 - 1/√2`?

So `lambda0` below is `1 - 1/√2` and the statement is the universal assertion, with `ρ` ranging over
every `8 × 8` matrix satisfying the hypotheses.  Its refutation would be a rank-four PPT density
matrix whose mixture at `λ₀` is outside the separable set; the paper's rank-four GHZ-diagonal state
attains the threshold `1 - 1/√2` exactly, so `λ₀` is the sharp constant for that state and the
statement says no rank-four PPT state tolerates more white noise.
-/

noncomputable section

open Matrix

namespace OMA.S_rank_four_ppt_white_noise

/-- The eight-dimensional index set of `(ℂ^2)^{⊗3}`: the first `Fin 2` is the first qubit, the
second one is `i.2.1` and the third one `i.2.2`. -/
abbrev Idx : Type := Fin 2 × Fin 2 × Fin 2

/-- Positive semidefinite: `⟨x, M x⟩ = star x ⬝ᵥ (M x)` has nonnegative real part for every `x`. -/
def PosSemi (M : Matrix Idx Idx ℂ) : Prop :=
  ∀ x : Idx → ℂ, 0 ≤ (star x ⬝ᵥ (M.mulVec x)).re

/-- Partial transpose on the first qubit: `(M^{Γ,1})_{i,j} = M_{(j₁,i₂,i₃),(i₁,j₂,j₃)}`. -/
def ptranspose1 (M : Matrix Idx Idx ℂ) : Matrix Idx Idx ℂ :=
  fun i j => M (j.1, i.2.1, i.2.2) (i.1, j.2.1, j.2.2)

/-- Partial transpose on the second qubit: `(M^{Γ,2})_{i,j} = M_{(i₁,j₂,i₃),(j₁,i₂,j₃)}`. -/
def ptranspose2 (M : Matrix Idx Idx ℂ) : Matrix Idx Idx ℂ :=
  fun i j => M (i.1, j.2.1, i.2.2) (j.1, i.2.1, j.2.2)

/-- Partial transpose on the third qubit: `(M^{Γ,3})_{i,j} = M_{(i₁,i₂,j₃),(j₁,j₂,i₃)}`. -/
def ptranspose3 (M : Matrix Idx Idx ℂ) : Matrix Idx Idx ℂ :=
  fun i j => M (i.1, i.2.1, j.2.2) (j.1, j.2.1, i.2.2)

/-- A unit vector of `ℂ^2`: `∑ i, |a_i|^2 = 1`. -/
def IsUnitVec (a : Fin 2 → ℂ) : Prop :=
  ∑ i, Complex.normSq (a i) = 1

/-- The pure product projector `|a ⊗ b ⊗ c⟩⟨a ⊗ b ⊗ c|`, with entries
`(a b c)_{i} * conj ((a b c)_{j})` where `(a b c)_i = a_{i₁} b_{i₂} c_{i₃}`. -/
def pureProduct (a b c : Fin 2 → ℂ) : Matrix Idx Idx ℂ :=
  fun i j => (a i.1 * b i.2.1 * c i.2.2) * star (a j.1 * b j.2.1 * c j.2.2)

/-- Fully separable: a convex combination of pure product states. -/
def FullySeparable (ρ : Matrix Idx Idx ℂ) : Prop :=
  ∃ (n : ℕ) (p : Fin n → ℝ) (a b c : Fin n → Fin 2 → ℂ),
    (∀ k, 0 ≤ p k) ∧
    (∑ k, p k) = 1 ∧
    (∀ k, IsUnitVec (a k)) ∧
    (∀ k, IsUnitVec (b k)) ∧
    (∀ k, IsUnitVec (c k)) ∧
    ρ = ∑ k, (p k : ℂ) • pureProduct (a k) (b k) (c k)

/-- The maximally mixed state `I₈/8` of three qubits. -/
def maximallyMixed : Matrix Idx Idx ℂ :=
  (1 / 8 : ℂ) • (1 : Matrix Idx Idx ℂ)

/-- The white-noise parameter of the question, `λ₀ = 1 - 1/√2`. -/
def lambda0 : ℝ := 1 - 1 / Real.sqrt 2

/-- White-noise mixture `(1 - λ) ρ + λ I₈/8`. -/
def noiseMixture (ρ : Matrix Idx Idx ℂ) (lam : ℝ) : Matrix Idx Idx ℂ :=
  ((1 : ℝ) - lam) • ρ + lam • maximallyMixed

/-- Does every rank-four three-qubit PPT state stay fully separable after mixing in white noise at
`λ₀ = 1 - 1/√2`? -/
theorem main :
    ∀ ρ : Matrix Idx Idx ℂ,
      ρ.IsHermitian → PosSemi ρ → ρ.trace = 1 →
      PosSemi (ptranspose1 ρ) → PosSemi (ptranspose2 ρ) → PosSemi (ptranspose3 ρ) →
      ρ.rank = 4 → FullySeparable (noiseMixture ρ lambda0) := by
  sorry

end OMA.S_rank_four_ppt_white_noise
