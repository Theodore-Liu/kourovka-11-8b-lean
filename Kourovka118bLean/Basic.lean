/-
Copyright 2026 Jingze Liu. Released under the Apache License, Version 2.0
(see the LICENSE file).
-/
module

public import Mathlib
public import Kourovka118bLean.Defs

/-!
# Proofs of `irr_equiv_blocks` and `sameDegrees_iff_algEquiv`

Character theory over `FDRep ℂ G`: each block of an algebra isomorphism
`ℂ[G] ≃ Π i, Matrix (d i) (d i) ℂ` is a simple representation whose character has degree
`d i`, distinct blocks are non-isomorphic, and every simple representation occurs.
-/

@[expose] public section

namespace Kourovka.«11.8b»
open CategoryTheory

namespace IrrEquivBlocks

/-- Trace of left multiplication by a group element on the group algebra. -/
lemma trace_mulLeft_of {G : Type} [Group G] [Fintype G] [DecidableEq G] (g : G) :
    LinearMap.trace ℂ (MonoidAlgebra ℂ G) (LinearMap.mulLeft ℂ (MonoidAlgebra.of ℂ G g)) =
      if g = 1 then (Fintype.card G : ℂ) else 0 := by
  rw [LinearMap.trace_eq_matrix_trace ℂ (MonoidAlgebra.basis G ℂ), Matrix.trace]
  simp only [Matrix.diag, LinearMap.toMatrix_apply, MonoidAlgebra.basis_apply,
    LinearMap.mulLeft_apply, MonoidAlgebra.of_apply, MonoidAlgebra.single_mul_single, one_mul]
  have h : ∀ x : MonoidAlgebra ℂ G, (MonoidAlgebra.basis G ℂ).repr x = x.coeff := fun _ => rfl
  simp only [h, MonoidAlgebra.coeff_single_apply, mul_eq_right]
  split_ifs with hg <;> simp

/-- Coordinates on a product of matrix algebras. -/
def bEquiv {n : ℕ} (d : Fin n → ℕ) :
    (Π i, Matrix (Fin (d i)) (Fin (d i)) ℂ) ≃ₗ[ℂ] ((Σ i, Fin (d i) × Fin (d i)) → ℂ) where
  toFun b x := b x.1 x.2.1 x.2.2
  invFun f i k l := f ⟨i, (k, l)⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv _ := rfl
  right_inv _ := rfl

@[simp] lemma bEquiv_apply {n : ℕ} (d : Fin n → ℕ) (b : Π i, Matrix (Fin (d i)) (Fin (d i)) ℂ)
    (x : Σ i, Fin (d i) × Fin (d i)) : bEquiv d b x = b x.1 x.2.1 x.2.2 := rfl

@[simp] lemma bEquiv_symm_apply {n : ℕ} (d : Fin n → ℕ) (f : (Σ i, Fin (d i) × Fin (d i)) → ℂ)
    (i : Fin n) (k l : Fin (d i)) : (bEquiv d).symm f i k l = f ⟨i, (k, l)⟩ := rfl

lemma trace_mulLeft_pi {n : ℕ} (d : Fin n → ℕ) (b : Π i, Matrix (Fin (d i)) (Fin (d i)) ℂ) :
    LinearMap.trace ℂ _ (LinearMap.mulLeft ℂ b) = ∑ i, (d i : ℂ) * (b i).trace := by
  classical
  have key : ∀ (i : Fin n) (k l : Fin (d i)),
      (b * (bEquiv d).symm (Pi.single ⟨i, (k, l)⟩ 1)) i k l = b i k k := by
    intro i k l
    simp only [Pi.mul_apply, Matrix.mul_apply, bEquiv_symm_apply]
    rw [Finset.sum_eq_single k]
    · simp
    · intro m _ hm
      simp [hm]
    · simp
  rw [LinearMap.trace_eq_matrix_trace ℂ (Module.Basis.ofEquivFun (bEquiv d)), Matrix.trace]
  simp only [Matrix.diag, LinearMap.toMatrix_apply, Module.Basis.ofEquivFun_repr_apply,
    Module.Basis.coe_ofEquivFun, LinearMap.mulLeft_apply, bEquiv_apply]
  rw [Fintype.sum_sigma]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Fintype.sum_prod_type]
  simp only [key, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    Matrix.trace, Matrix.diag, Finset.mul_sum]

lemma trace_mulLeft_algEquiv {A B : Type*} [Ring A] [Ring B] [Algebra ℂ A] [Algebra ℂ B]
    (e : A ≃ₐ[ℂ] B) (a : A) :
    LinearMap.trace ℂ B (LinearMap.mulLeft ℂ (e a)) =
      LinearMap.trace ℂ A (LinearMap.mulLeft ℂ a) := by
  rw [← LinearMap.trace_conj' (LinearMap.mulLeft ℂ a) e.toLinearEquiv]
  congr 1
  ext b
  simp [LinearEquiv.conj_apply]

variable {G : Type} [Group G] {n : ℕ} (d : Fin n → ℕ)
  (e : MonoidAlgebra ℂ G ≃ₐ[ℂ] Π i, Matrix (Fin (d i)) (Fin (d i)) ℂ)

/-- The representation of `G` on the `i`-th block. -/
noncomputable def blockRep (i : Fin n) : Representation ℂ G (Fin (d i) → ℂ) :=
  (Matrix.toLinAlgEquiv' : Matrix (Fin (d i)) (Fin (d i)) ℂ ≃ₐ[ℂ] Module.End ℂ (Fin (d i) → ℂ)
    ).toAlgHom.toMonoidHom.comp
    (((Pi.evalAlgHom ℂ (fun j => Matrix (Fin (d j)) (Fin (d j)) ℂ) i).comp e.toAlgHom
      ).toMonoidHom.comp (MonoidAlgebra.of ℂ G))

lemma blockRep_apply (i : Fin n) (g : G) :
    blockRep d e i g = Matrix.toLin' (e (MonoidAlgebra.of ℂ G g) i) := rfl

/-- The `i`-th block as an object of `FDRep ℂ G`. -/
noncomputable abbrev blockFD (i : Fin n) : FDRep ℂ G := FDRep.of (blockRep d e i)

lemma blockFD_char (i : Fin n) (g : G) :
    (blockFD d e i).character g = (e (MonoidAlgebra.of ℂ G g) i).trace := by
  simp [FDRep.character, blockRep_apply]

lemma finrank_blockFD (i : Fin n) : Module.finrank ℂ (blockFD d e i) = d i := by
  simp

lemma finrank_end_pos (V : FDRep ℂ G) (h : 0 < Module.finrank ℂ V) :
    0 < Module.finrank ℂ (V ⟶ V) := by
  rw [Module.finrank_pos_iff_exists_ne_zero]
  refine ⟨𝟙 V, fun h0 => ?_⟩
  have h1 := congrArg (fun f : V ⟶ V => f.hom.hom.hom) h0
  have hs : ∀ x : V, x = 0 := fun x => by simpa using LinearMap.congr_fun h1 x
  haveI : Subsingleton V := ⟨fun x y => by rw [hs x, hs y]⟩
  simp [Module.finrank_zero_of_subsingleton] at h

lemma finrank_pos_of_simple [Finite G] (V : FDRep ℂ G) [Simple V] :
    0 < Module.finrank ℂ V := by
  haveI : NeZero (Nat.card G : ℂ) := ⟨Nat.cast_ne_zero.mpr Nat.card_pos.ne'⟩
  have h := (FDRep.simple_iff_end_is_rank_one V).mp inferInstance
  by_contra h0
  have h0' : Module.finrank ℂ V = 0 := by omega
  haveI : Subsingleton V := Module.finrank_zero_iff.mp h0'
  haveI : Subsingleton (V ⟶ V) := ⟨fun f g => by ext x; exact Subsingleton.elim _ _⟩
  rw [Module.finrank_zero_of_subsingleton] at h
  exact zero_ne_one h

variable [Fintype G] [DecidableEq G]

lemma sum_block_char (g : G) :
    ∑ i, (d i : ℂ) * (blockFD d e i).character g =
      if g = 1 then (Fintype.card G : ℂ) else 0 := by
  simp_rw [blockFD_char]
  rw [← trace_mulLeft_pi, trace_mulLeft_algEquiv, trace_mulLeft_of]

lemma key (V : FDRep ℂ G) :
    Module.finrank ℂ V = ∑ i, d i * Module.finrank ℂ (V ⟶ blockFD d e i) := by
  have hG : (Nat.card G : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Nat.card_pos.ne'
  haveI : Invertible (Nat.card G : ℂ) := invertibleOfNonzero hG
  apply Nat.cast_injective (R := ℂ)
  push_cast
  simp_rw [← FDRep.scalar_product_char_eq_finrank_equivariant]
  have : ∑ i, (d i : ℂ) * ((Nat.card G : ℂ)⁻¹ *
        ∑ g, (blockFD d e i).character g * V.character g⁻¹)
      = (Nat.card G : ℂ)⁻¹ *
        ∑ g, (∑ i, (d i : ℂ) * (blockFD d e i).character g) * V.character g⁻¹ := by
    simp only [Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  rw [this]
  simp_rw [sum_block_char, ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true,
    inv_one, FDRep.char_one]
  rw [Nat.card_eq_fintype_card] at hG ⊢
  field_simp

lemma finrank_block_hom [∀ i, NeZero (d i)] (j : Fin n) :
    Module.finrank ℂ (blockFD d e j ⟶ blockFD d e j) = 1 ∧
    ∀ i ≠ j, Module.finrank ℂ (blockFD d e j ⟶ blockFD d e i) = 0 := by
  have hd : 0 < d j := Nat.pos_of_ne_zero (NeZero.ne _)
  have h := key d e (blockFD d e j)
  rw [finrank_blockFD, ← Finset.add_sum_erase _ _ (Finset.mem_univ j)] at h
  have hpos := finrank_end_pos (blockFD d e j) (by rw [finrank_blockFD]; exact hd)
  set m := Module.finrank ℂ (blockFD d e j ⟶ blockFD d e j) with hm
  set S := ∑ x ∈ Finset.univ.erase j, d x * Module.finrank ℂ (blockFD d e j ⟶ blockFD d e x)
    with hS
  have h1 : m = 1 := by
    have h2 : d j * m ≤ d j * 1 := by nlinarith
    have := Nat.le_of_mul_le_mul_left h2 hd
    omega
  refine ⟨h1, fun i hi => ?_⟩
  have h0 : S = 0 := by rw [h1, mul_one] at h; omega
  have := (Finset.sum_eq_zero_iff.mp h0) i (Finset.mem_erase.mpr ⟨hi, Finset.mem_univ _⟩)
  rcases Nat.mul_eq_zero.mp this with h' | h'
  · exact absurd h' (NeZero.ne _)
  · exact h'

instance blockFD_simple [∀ i, NeZero (d i)] (j : Fin n) : Simple (blockFD d e j) := by
  haveI : NeZero (Nat.card G : ℂ) := ⟨Nat.cast_ne_zero.mpr Nat.card_pos.ne'⟩
  exact (FDRep.simple_iff_end_is_rank_one _).mpr (finrank_block_hom d e j).1

end IrrEquivBlocks

open IrrEquivBlocks in
/-- In a decomposition of $\mathbb{C}[G]$ into nonzero full matrix algebras, the block indices
correspond bijectively to the irreducible complex characters of $G$.
The size of each block is the degree of its corresponding character.
The nonzero-size hypothesis excludes empty matrix blocks. -/
theorem irr_equiv_blocks (G : Type) [Group G] [Finite G] (n : ℕ)
  (d : Fin n → ℕ)(hd : ∀ i, NeZero (d i)):
  Nonempty (MonoidAlgebra ℂ G ≃ₐ[ℂ] Π i, Matrix (Fin (d i)) (Fin (d i)) ℂ)
  → ∃ bij : Fin n ≃ Irr₁ G, ∀ i, (bij i).val 1 = d i  := by
  rintro ⟨e⟩
  classical
  haveI := Fintype.ofFinite G
  have hG : (Nat.card G : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Nat.card_pos.ne'
  haveI : Invertible (Nat.card G : ℂ) := invertibleOfNonzero hG
  let f : Fin n → Irr₁ G := fun i => ⟨(blockFD d e i).character, blockFD d e i, inferInstance, rfl⟩
  have hinj : Function.Injective f := by
    intro i j hij
    by_contra hne
    have hc : (blockFD d e i).character = (blockFD d e j).character := congrArg Subtype.val hij
    have h1 := FDRep.scalar_product_char_eq_finrank_equivariant (blockFD d e j) (blockFD d e i)
    have h2 := FDRep.scalar_product_char_eq_finrank_equivariant (blockFD d e j) (blockFD d e j)
    rw [hc] at h1
    rw [h1, (finrank_block_hom d e j).2 i hne, (finrank_block_hom d e j).1] at h2
    simp at h2
  have hsurj : Function.Surjective f := by
    rintro ⟨χ, V, hV, rfl⟩
    haveI := hV
    have hk := key d e V
    have hpos := finrank_pos_of_simple V
    obtain ⟨i, -, hi⟩ : ∃ i ∈ Finset.univ, d i * Module.finrank ℂ (V ⟶ blockFD d e i) ≠ 0 := by
      by_contra hcon
      push Not at hcon
      rw [Finset.sum_eq_zero hcon] at hk
      omega
    refine ⟨i, Subtype.ext ?_⟩
    have hne : Module.finrank ℂ (V ⟶ blockFD d e i) ≠ 0 := fun h => hi (by rw [h, mul_zero])
    rw [FDRep.finrank_hom_simple_simple] at hne
    split_ifs at hne with hiso
    · exact (FDRep.char_iso hiso.some).symm
    · exact absurd rfl hne
  refine ⟨Equiv.ofBijective f ⟨hinj, hsurj⟩, fun i => ?_⟩
  show (blockFD d e i).character 1 = d i
  rw [FDRep.char_one, finrank_blockFD]

/-- Reordering matrix factors along a bijection that preserves their sizes gives an equivalence
of the product algebras over $\mathbb{C}$. -/
lemma reindex (n m :ℕ) (d : Fin n → ℕ) (d' : Fin m → ℕ) (σ : Fin n ≃ Fin m): (∀ i, d' (σ i) = d i)
  → Nonempty ( (Π i, Matrix (Fin (d i)) (Fin (d i)) ℂ)
    ≃ₐ[ℂ]  (Π j, Matrix (Fin (d' j)) (Fin (d' j)) ℂ)) := by
  intro hi
  obtain rfl : d' ∘ σ = d := by
    funext i
    exact hi i
  exact ⟨(AlgEquiv.piCongrLeft ℂ (fun j => Matrix (Fin (d' j)) (Fin (d' j)) ℂ) σ)⟩

/-- Two finite groups have the same multiset of irreducible complex character degrees if and only
if their complex group algebras are isomorphic as $\mathbb{C}$-algebras. -/
theorem sameDegrees_iff_algEquiv (G : Type) [Group G] [Finite G]
  (H: Type) [Group H] [Finite H] : SameDegrees G H
  ↔ Nonempty (MonoidAlgebra ℂ G≃ₐ[ℂ] MonoidAlgebra ℂ H) := by
      obtain ⟨n, d, hd, ⟨g⟩⟩ :=
        IsSemisimpleRing.exists_algEquiv_pi_matrix_of_isAlgClosed ℂ (MonoidAlgebra ℂ G)
      obtain ⟨eG, hG⟩ := irr_equiv_blocks G n d hd ⟨g⟩
      constructor
      · rintro ⟨bij, hbij⟩
        obtain ⟨m, d', hd', ⟨h⟩⟩ :=
          IsSemisimpleRing.exists_algEquiv_pi_matrix_of_isAlgClosed ℂ (MonoidAlgebra ℂ H)
        obtain ⟨eH, hH⟩ := irr_equiv_blocks H m d' hd' ⟨h⟩
        let σ := (eG.trans bij).trans eH.symm
        have hσ : ∀ i, d' (σ i) = d i := by
          intro i
          specialize hG i
          specialize hH (σ i)
          simp only [σ, Equiv.trans_apply, Equiv.apply_symm_apply] at hH
          rw [←hbij (eG i), hH] at hG
          norm_cast at hG
        obtain ⟨f⟩ := reindex n m d d' σ hσ
        exact ⟨(g.trans f).trans h.symm⟩
      · rintro ⟨f⟩
        obtain ⟨eH, hH⟩ := irr_equiv_blocks H n d hd ⟨f.symm.trans g⟩
        use eG.symm.trans eH
        intro χ
        specialize hG (eG.symm χ)
        specialize hH (eG.symm χ)
        rw [Equiv.apply_symm_apply] at hG
        rw [hG]
        exact hH

end Kourovka.«11.8b»
