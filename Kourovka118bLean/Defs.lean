/-
Copyright 2026 Jingze Liu. Released under the Apache License, Version 2.0
(see the LICENSE file).
-/
module

public import Mathlib

/-!
# Definitions for Kourovka Problem 11.8(b)

The same text as the definitions part of `Challenge.lean`.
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

end Kourovka.«11.8b»
