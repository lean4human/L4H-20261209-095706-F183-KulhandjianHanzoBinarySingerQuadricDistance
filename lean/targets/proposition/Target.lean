import Mathlib.FieldTheory.Finite.Trace
import Mathlib.LinearAlgebra.Matrix.Circulant


open scoped BigOperators
open Matrix

abbrev SingerQuadricBinary.K (d : ℕ) := GaloisField 2 (d + 1)

noncomputable def SingerQuadricBinary.length (d : ℕ) : ℕ := 2 ^ (d + 1) - 1

instance (d : ℕ) : NeZero (SingerQuadricBinary.length d) := ⟨by
  unfold SingerQuadricBinary.length
  have h : 1 < 2 ^ (d + 1) := Nat.one_lt_pow (by omega) (by omega)
  omega⟩

noncomputable def SingerQuadricBinary.trace {d : ℕ} (x : SingerQuadricBinary.K d) : ZMod 2 :=
  Algebra.trace (ZMod 2) (SingerQuadricBinary.K d) x

noncomputable def SingerQuadricBinary.tauH {d : ℕ} (α : SingerQuadricBinary.K d) :
    Fin (SingerQuadricBinary.length d) → ZMod 2 :=
  fun i => if SingerQuadricBinary.trace (α ^ (i : ℕ)) = 0 then 1 else 0

noncomputable def SingerQuadricBinary.tauQ {d : ℕ} (α : SingerQuadricBinary.K d) :
    Fin (SingerQuadricBinary.length d) → ZMod 2 :=
  fun i => if SingerQuadricBinary.trace (α ^ (3 * (i : ℕ))) = 0 then 1 else 0

noncomputable def SingerQuadricBinary.Hz {d : ℕ} (α : SingerQuadricBinary.K d) :=
  Matrix.circulant (SingerQuadricBinary.tauH α)

noncomputable def SingerQuadricBinary.Hx {d : ℕ} (α : SingerQuadricBinary.K d) :=
  Matrix.circulant (SingerQuadricBinary.tauQ α) * SingerQuadricBinary.Hz α

abbrev SingerQuadricBinary.Pauli (d : ℕ) :=
  (Fin (SingerQuadricBinary.length d) → ZMod 2) × (Fin (SingerQuadricBinary.length d) → ZMod 2)

noncomputable def SingerQuadricBinary.centralizer {d : ℕ} (α : SingerQuadricBinary.K d) :
    Set (SingerQuadricBinary.Pauli d) :=
  {v | Matrix.vecMul v.1 (Matrix.transpose (SingerQuadricBinary.Hx α)) =
       Matrix.vecMul v.2 (Matrix.transpose (SingerQuadricBinary.Hz α))}

noncomputable def SingerQuadricBinary.stabilizers {d : ℕ} (α : SingerQuadricBinary.K d) :
    Set (SingerQuadricBinary.Pauli d) :=
  {v | ∃ c, v = (Matrix.vecMul c (SingerQuadricBinary.Hz α),
                  Matrix.vecMul c (SingerQuadricBinary.Hx α))}

noncomputable def SingerQuadricBinary.weight {d : ℕ} (v : SingerQuadricBinary.Pauli d) : ℕ :=
  (Finset.univ.filter fun i => v.1 i ≠ 0 ∨ v.2 i ≠ 0).card

noncomputable def SingerQuadricBinary.zPair {d : ℕ} (i j : Fin (SingerQuadricBinary.length d)) :
    SingerQuadricBinary.Pauli d :=
  (Pi.single i 1 + Pi.single j 1, 0)

/-- Kulhandjian and Hanzo, arXiv:2610.02392v1, Conjecture 24 and Proposition 23. -/
noncomputable def wishpool_target_prop : Prop :=
  ∀ d : ℕ, 2 ≤ d → ∀ α : SingerQuadricBinary.K d, orderOf α = SingerQuadricBinary.length d →
    let tauH := SingerQuadricBinary.tauH α
    let tauQ := SingerQuadricBinary.tauQ α
    let centralizer := SingerQuadricBinary.centralizer α
    let stabilizers := SingerQuadricBinary.stabilizers α
    let witness := SingerQuadricBinary.zPair (d := d) 0 1
    (Matrix.circulant tauQ).mulVec tauH = 1 ∧
    (∀ i j : Fin (SingerQuadricBinary.length d),
      i ≠ j → SingerQuadricBinary.zPair i j ∈ centralizer) ∧
    (witness ∈ centralizer ∧ witness ∉ stabilizers ∧ SingerQuadricBinary.weight witness = 2) ∧
    ∀ v ∈ centralizer, v ∉ stabilizers → 2 ≤ SingerQuadricBinary.weight v
