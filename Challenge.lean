/-
Copyright 2026 Jingze Liu. Released under the Apache License, Version 2.0
(see the LICENSE file).
-/
module

public import Mathlib

/-!
# Kourovka Problem 11.8(b): two textbook statements

The definitions `Irr₁`, `SameDegrees` and the two statements are verbatim copies from
formal-conjectures `FormalConjectures/Kourovka/11_8b.lean` at commit `f7c94ead8e854bbbda427bf4d1238d3a6074a66a`
(Apache-2.0, The Formal Conjectures Authors). The research question `kourovka_11_8b` itself is
not addressed here.
-/

@[expose] public section

namespace Kourovka.«11.8b»
open CategoryTheory

/-- The irreducible complex characters of $G$, viewed as functions $G \to \mathbb{C}$. -/
def Irr₁ (G : Type) [Group G]: Set (G → ℂ)
  := {χ:  G → ℂ  | ∃ V :  FDRep ℂ G, Simple V ∧ χ = V.character }

/-- The irreducible complex characters of $G$ and $H$ have the same degrees, with multiplicities.
The bijection matches characters and preserves their values at the identity. -/
def SameDegrees (G : Type) [Group G] (H: Type) [Group H] :=
  ∃ bij: Irr₁ G ≃ Irr₁ H, ∀ χ : Irr₁ G, (bij χ).val 1 = χ.val 1

/-- In a decomposition of $\mathbb{C}[G]$ into nonzero full matrix algebras, the block indices
correspond bijectively to the irreducible complex characters of $G$.
The size of each block is the degree of its corresponding character. -/
theorem irr_equiv_blocks (G : Type) [Group G] [Finite G] (n : ℕ)
  (d : Fin n → ℕ)(hd : ∀ i, NeZero (d i)):
  Nonempty (MonoidAlgebra ℂ G ≃ₐ[ℂ] Π i, Matrix (Fin (d i)) (Fin (d i)) ℂ)
  → ∃ bij : Fin n ≃ Irr₁ G, ∀ i, (bij i).val 1 = d i := by
  sorry

/-- Two finite groups have the same multiset of irreducible complex character degrees if and only
if their complex group algebras are isomorphic as $\mathbb{C}$-algebras. -/
theorem sameDegrees_iff_algEquiv (G : Type) [Group G] [Finite G]
  (H: Type) [Group H] [Finite H] : SameDegrees G H
  ↔ Nonempty (MonoidAlgebra ℂ G≃ₐ[ℂ] MonoidAlgebra ℂ H) := by
  sorry

end Kourovka.«11.8b»
