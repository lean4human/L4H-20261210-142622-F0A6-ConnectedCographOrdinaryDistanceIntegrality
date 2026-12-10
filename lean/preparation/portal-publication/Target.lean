import Mathlib

open Polynomial
open scoped BigOperators

/-- A binary cotree built from leaves by disjoint union and join. -/
inductive MannaMandalTuraDistanceIntegrality.Cotree where
  | leaf
  | union (left right : MannaMandalTuraDistanceIntegrality.Cotree)
  | join (left right : MannaMandalTuraDistanceIntegrality.Cotree)

def MannaMandalTuraDistanceIntegrality.Cotree.Vertex :
    MannaMandalTuraDistanceIntegrality.Cotree → Type
  | .leaf => Unit
  | .union left right =>
    MannaMandalTuraDistanceIntegrality.Cotree.Vertex left ⊕
      MannaMandalTuraDistanceIntegrality.Cotree.Vertex right
  | .join left right =>
    MannaMandalTuraDistanceIntegrality.Cotree.Vertex left ⊕
      MannaMandalTuraDistanceIntegrality.Cotree.Vertex right

def MannaMandalTuraDistanceIntegrality.Cotree.graph :
    (T : MannaMandalTuraDistanceIntegrality.Cotree) → SimpleGraph T.Vertex
  | .leaf => ⊥
  | .union left right =>
    (MannaMandalTuraDistanceIntegrality.Cotree.graph left).sum
      (MannaMandalTuraDistanceIntegrality.Cotree.graph right)
  | .join left right =>
    (((MannaMandalTuraDistanceIntegrality.Cotree.graph left)ᶜ).sum
      ((MannaMandalTuraDistanceIntegrality.Cotree.graph right)ᶜ))ᶜ

def MannaMandalTuraDistanceIntegrality.Cotree.leafCount :
    MannaMandalTuraDistanceIntegrality.Cotree → ℕ
  | .leaf => 1
  | .union left right =>
    MannaMandalTuraDistanceIntegrality.Cotree.leafCount left +
      MannaMandalTuraDistanceIntegrality.Cotree.leafCount right
  | .join left right =>
    MannaMandalTuraDistanceIntegrality.Cotree.leafCount left +
      MannaMandalTuraDistanceIntegrality.Cotree.leafCount right

def MannaMandalTuraDistanceIntegrality.Cotree.HasConnectedRoot :
    MannaMandalTuraDistanceIntegrality.Cotree → Prop
  | .leaf => True
  | .union _ _ => False
  | .join _ _ => True

/-- Combine the polynomial pairs of two branches with cross distance `c`. -/
private noncomputable def MannaMandalTuraDistanceIntegrality.combine
    (c : ℤ) (left right : ℤ[X] × ℤ[X]) : ℤ[X] × ℤ[X] :=
  let cross := C c
  (left.1 * right.1 - cross ^ 2 * left.2 * right.2,
    left.2 * right.1 + left.1 * right.2 + 2 * cross * left.2 * right.2)

noncomputable def MannaMandalTuraDistanceIntegrality.Cotree.polynomials :
    MannaMandalTuraDistanceIntegrality.Cotree → ℤ[X] × ℤ[X]
  | .leaf => (X, 1)
  | .union left right =>
    MannaMandalTuraDistanceIntegrality.combine 2
      (MannaMandalTuraDistanceIntegrality.Cotree.polynomials left)
      (MannaMandalTuraDistanceIntegrality.Cotree.polynomials right)
  | .join left right =>
    MannaMandalTuraDistanceIntegrality.combine 1
      (MannaMandalTuraDistanceIntegrality.Cotree.polynomials left)
      (MannaMandalTuraDistanceIntegrality.Cotree.polynomials right)

noncomputable def MannaMandalTuraDistanceIntegrality.Cotree.integerRootPolynomial
    (T : MannaMandalTuraDistanceIntegrality.Cotree) : ℤ[X] :=
  let n := T.leafCount
  let B : ℕ := 2 * (n - 1)
  ∏ k ∈ Finset.Icc (-(B : ℤ)) (B : ℤ), (X - C k) ^ n

def MannaMandalTuraDistanceIntegrality.Cotree.SatisfiesCriterion
    (T : MannaMandalTuraDistanceIntegrality.Cotree) : Prop :=
  T.polynomials.1 ∣ T.integerRootPolynomial

noncomputable def MannaMandalTuraDistanceIntegrality.distanceMatrix {V : Type}
    (G : SimpleGraph V) : Matrix V V ℝ :=
  fun u v => (G.dist u v : ℝ)

def MannaMandalTuraDistanceIntegrality.DistanceIntegral {V : Type} [Fintype V]
    (G : SimpleGraph V) : Prop :=
  ∀ eigenvalue : ℝ, Module.End.HasEigenvalue
    (Matrix.mulVecLin (MannaMandalTuraDistanceIntegrality.distanceMatrix G)) eigenvalue →
    ∃ k : ℤ, eigenvalue = (k : ℝ)

/-- Open Problem 14.1 for the ordinary distance matrix of a general connected cograph. -/
def wishpool_target_prop : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V),
    G.Connected → IsEmpty (SimpleGraph.pathGraph 4 ↪g G) →
      (∃ T : MannaMandalTuraDistanceIntegrality.Cotree,
        T.HasConnectedRoot ∧ Nonempty (T.graph ≃g G)) ∧
      (∀ T : MannaMandalTuraDistanceIntegrality.Cotree,
        T.HasConnectedRoot → Nonempty (T.graph ≃g G) →
        (MannaMandalTuraDistanceIntegrality.DistanceIntegral G ↔ T.SatisfiesCriterion))
