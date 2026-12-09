/-
Copyright (c) 2026 Farzan Ahmed Hossain. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Farzan Ahmed Hossain
-/
module

public import Mathlib.Order.Prod.Lex.Basic
public import Mathlib.Order.Sigma
public import Mathlib.Order.Sum.Order

/-!
# Embeddability of linear orders

The embeddability quasi-order on linear orders: `α` embeds into `β` when there is an order
embedding `α ↪o β`. This module collects the basic API used in the proof of Laver's theorem
(Fraïssé's conjecture): composition, reversal, functoriality of ordered sums `α ⊕ₗ β` and of
indexed lexicographic sums `Σₗ i, A i`, and of lexicographic products `α ×ₗ β`.

`PaperLib.Order.Laver.Emb α β` is a proof-internal abbreviation for `Nonempty (α ↪o β)`; the
headline results of `PaperLib.Order.LinearOrder.Laver.Theorem` are stated with
`Nonempty (α ↪o β)` directly. Scatteredness uses the library carrier
`PaperLib.Order.IsScattered`.

## Main declarations

- `PaperLib.Order.Laver.Emb`: `α` order-embeds into `β`.
- `PaperLib.Order.Laver.Equi`: `α` and `β` are bi-embeddable (`α ≡ β`).
- `PaperLib.Order.Laver.emb_dual_right`, `PaperLib.Order.Laver.emb_dual_left`: moving a
  reversal across embeddability.
- `PaperLib.Order.Laver.sumLexMapEmb`, `PaperLib.Order.Laver.sigmaLexMapEmb`: functoriality
  of ordered sums and indexed lexicographic sums.
- `PaperLib.Order.Laver.emb_lex`, `PaperLib.Order.Laver.equi_sigma_const`: monotonicity of
  lexicographic products, and constant indexed sums as lexicographic products.

## References

- R. Laver, *On Fraïssé's order type conjecture*, Ann. of Math. (2) 93 (1971), 89–111,
  DOI: 10.2307/1970754.
- J. G. Rosenstein, *Linear Orderings*, Pure and Applied Mathematics 98, Academic Press,
  New York, 1982.
-/

public section

universe u v w x

namespace PaperLib.Order.Laver

open Sum OrderDual

/-! ## Embeddability -/

/-- `α` embeds (as a linear order) into `β`: an abbreviation for `Nonempty (α ↪o β)` used
throughout the proof of Laver's theorem. -/
@[expose] def Emb (α : Type u) (β : Type v) [LinearOrder α] [LinearOrder β] : Prop :=
  Nonempty (α ↪o β)

section Emb

variable {α : Type u} {β : Type v} {γ : Type w}
  [LinearOrder α] [LinearOrder β] [LinearOrder γ]

/-- An order embedding yields embeddability. -/
theorem Emb.of (f : α ↪o β) : Emb α β := ⟨f⟩

/-- Embeddability is reflexive. -/
@[refl] theorem Emb.refl (α : Type u) [LinearOrder α] : Emb α α :=
  ⟨(OrderIso.refl α).toOrderEmbedding⟩

/-- An order isomorphism yields embeddability. -/
theorem Emb.ofIso (e : α ≃o β) : Emb α β := ⟨e.toOrderEmbedding⟩

/-- Embeddability is transitive. -/
theorem Emb.trans (h₁ : Emb α β) (h₂ : Emb β γ) : Emb α γ :=
  let ⟨f⟩ := h₁; let ⟨g⟩ := h₂; ⟨f.trans g⟩

/-- A strictly monotone map yields embeddability. -/
theorem Emb.ofStrictMono (f : α → β) (hf : StrictMono f) : Emb α β :=
  ⟨OrderEmbedding.ofStrictMono f hf⟩

/-- The empty order embeds into every linear order. -/
theorem Emb.of_isEmpty [IsEmpty α] : Emb α β :=
  ⟨OrderEmbedding.ofStrictMono (fun a ↦ isEmptyElim a) (fun a ↦ isEmptyElim a)⟩

/-- A nonempty order embeds only into a nonempty order. -/
theorem Emb.nonempty (h : Emb α β) [Nonempty α] : Nonempty β :=
  let ⟨f⟩ := h; ⟨f (Classical.arbitrary α)⟩

end Emb

/-! ## Bi-embeddability -/

/-- `α` and `β` are bi-embeddable (`α ≡ β`): each order-embeds into the other. -/
@[expose] def Equi (α : Type u) (β : Type v) [LinearOrder α] [LinearOrder β] : Prop :=
  Emb α β ∧ Emb β α

section Equi

variable {α : Type u} {β : Type v} {γ : Type w}
  [LinearOrder α] [LinearOrder β] [LinearOrder γ]

/-- Bi-embeddability is reflexive. -/
@[refl] theorem Equi.refl (α : Type u) [LinearOrder α] : Equi α α :=
  ⟨Emb.refl α, Emb.refl α⟩

/-- Bi-embeddability is symmetric. -/
theorem Equi.symm (h : Equi α β) : Equi β α := ⟨h.2, h.1⟩

/-- Bi-embeddability is transitive. -/
theorem Equi.trans (h₁ : Equi α β) (h₂ : Equi β γ) : Equi α γ :=
  ⟨h₁.1.trans h₂.1, h₂.2.trans h₁.2⟩

/-- Isomorphic orders are bi-embeddable. -/
theorem Equi.ofIso (e : α ≃o β) : Equi α β := ⟨Emb.ofIso e, Emb.ofIso e.symm⟩

/-- Embeddability out of bi-embeddable orders agrees. -/
theorem Equi.emb_left (h : Equi α β) : Emb α γ ↔ Emb β γ :=
  ⟨fun h' ↦ h.2.trans h', fun h' ↦ h.1.trans h'⟩

/-- Embeddability into bi-embeddable orders agrees. -/
theorem Equi.emb_right (h : Equi β γ) : Emb α β ↔ Emb α γ :=
  ⟨fun h' ↦ h'.trans h.1, fun h' ↦ h'.trans h.2⟩

end Equi

/-! ## Reversal -/

section Dual

variable {α : Type u} {β : Type v} [LinearOrder α] [LinearOrder β]

/-- Embeddability is preserved by reversing both orders. -/
theorem Emb.dual (h : Emb α β) : Emb αᵒᵈ βᵒᵈ := let ⟨f⟩ := h; ⟨f.dual⟩

/-- Embeddability is invariant under reversing both orders. -/
theorem emb_dual_iff : Emb αᵒᵈ βᵒᵈ ↔ Emb α β :=
  ⟨fun h ↦ h.dual, fun h ↦ h.dual⟩

/-- Moving a reversal across `Emb`. -/
theorem emb_dual_right : Emb α βᵒᵈ ↔ Emb αᵒᵈ β :=
  ⟨fun ⟨f⟩ ↦ ⟨f.dual⟩, fun ⟨f⟩ ↦ ⟨f.dual⟩⟩

/-- Moving a reversal across `Emb` (left form). -/
theorem emb_dual_left : Emb αᵒᵈ β ↔ Emb α βᵒᵈ := emb_dual_right.symm

/-- Bi-embeddability is preserved by reversing both orders. -/
theorem Equi.dual (h : Equi α β) : Equi αᵒᵈ βᵒᵈ := ⟨h.1.dual, h.2.dual⟩

/-- Bi-embeddability is invariant under reversing both orders. -/
theorem equi_dual_iff : Equi αᵒᵈ βᵒᵈ ↔ Equi α β :=
  ⟨fun h ↦ h.dual, fun h ↦ h.dual⟩

end Dual

/-! ## Ordered sums -/

section Sum

variable {α : Type u} {β : Type v} {γ : Type w} {δ : Type x}
  [LinearOrder α] [LinearOrder β] [LinearOrder γ] [LinearOrder δ]

/-- Left summand inclusion `α ↪o α ⊕ₗ β`. -/
@[expose] def inlEmb (α : Type u) (β : Type v) [LinearOrder α] [LinearOrder β] : α ↪o α ⊕ₗ β :=
  OrderEmbedding.ofStrictMono (fun a ↦ toLex (inl a)) Lex.inl_strictMono

/-- Right summand inclusion `β ↪o α ⊕ₗ β`. -/
@[expose] def inrEmb (α : Type u) (β : Type v) [LinearOrder α] [LinearOrder β] : β ↪o α ⊕ₗ β :=
  OrderEmbedding.ofStrictMono (fun b ↦ toLex (inr b)) Lex.inr_strictMono

/-- Functoriality of `⊕ₗ` with respect to order embeddings. -/
@[expose] def sumLexMapEmb (f : α ↪o γ) (g : β ↪o δ) : α ⊕ₗ β ↪o γ ⊕ₗ δ :=
  OrderEmbedding.ofStrictMono (fun x ↦ toLex (Sum.map f g (ofLex x))) <| by
    rintro (a | b) (a' | b') h
    · exact Lex.inl_strictMono (f.strictMono (Lex.inl_lt_inl_iff.1 h))
    · exact Lex.inl_lt_inr _ _
    · exact absurd h Lex.not_inr_lt_inl
    · exact Lex.inr_strictMono (g.strictMono (Lex.inr_lt_inr_iff.1 h))

/-- The left summand embeds into an ordered sum. -/
theorem emb_sum_left : Emb α (α ⊕ₗ β) := ⟨inlEmb α β⟩

/-- The right summand embeds into an ordered sum. -/
theorem emb_sum_right : Emb β (α ⊕ₗ β) := ⟨inrEmb α β⟩

/-- Monotonicity of `⊕ₗ` in both summands. -/
theorem Emb.sum (h₁ : Emb α γ) (h₂ : Emb β δ) : Emb (α ⊕ₗ β) (γ ⊕ₗ δ) :=
  let ⟨f⟩ := h₁; let ⟨g⟩ := h₂; ⟨sumLexMapEmb f g⟩

/-- Bi-embeddability is compatible with `⊕ₗ`. -/
theorem Equi.sum (h₁ : Equi α γ) (h₂ : Equi β δ) : Equi (α ⊕ₗ β) (γ ⊕ₗ δ) :=
  ⟨h₁.1.sum h₂.1, h₁.2.sum h₂.2⟩

/-- Reversal of an ordered sum: `(α ⊕ₗ β)ᵒᵈ ≡ βᵒᵈ ⊕ₗ αᵒᵈ` (an order isomorphism). -/
theorem equi_sum_dual : Equi (α ⊕ₗ β)ᵒᵈ (βᵒᵈ ⊕ₗ αᵒᵈ) :=
  Equi.ofIso (OrderIso.sumLexDualAntidistrib α β)

end Sum

/-! ## Indexed lexicographic sums -/

section Sigma

variable {I : Type u} {J : Type v} [LinearOrder I] [LinearOrder J]

/-- Inclusion of the block `A i` into `Σₗ i, A i`. -/
@[expose] def blockEmb (A : I → Type w) [∀ i, LinearOrder (A i)] (i : I) : A i ↪o Σₗ i, A i :=
  OrderEmbedding.ofStrictMono (fun a ↦ toLex (⟨i, a⟩ : Σ i, A i)) fun _ _ h ↦
    Sigma.Lex.right _ _ h

/-- General map of indexed sums: an embedding of index sets together with
blockwise embeddings `A i ↪o B (f i)`. -/
@[expose] def sigmaLexMapEmb {A : I → Type w} {B : J → Type x} [∀ i, LinearOrder (A i)]
    [∀ j, LinearOrder (B j)] (f : I ↪o J) (g : ∀ i, A i ↪o B (f i)) :
    (Σₗ i, A i) ↪o Σₗ j, B j :=
  OrderEmbedding.ofStrictMono
    (fun x ↦ toLex (⟨f (ofLex x).1, g (ofLex x).1 (ofLex x).2⟩ : Σ j, B j)) <| by
    rintro ⟨i, a⟩ ⟨i', a'⟩ (⟨_, _, h⟩ | ⟨_, _, h⟩)
    · exact Sigma.Lex.left _ _ (f.strictMono h)
    · exact Sigma.Lex.right _ _ ((g i).strictMono h)

variable {A : I → Type w} [∀ i, LinearOrder (A i)]

/-- Each block embeds into the indexed sum. -/
theorem emb_block (i : I) : Emb (A i) (Σₗ i, A i) := ⟨blockEmb A i⟩

/-- An order embedding into one block embeds into the indexed sum. -/
theorem Emb.to_sigma {α : Type x} [LinearOrder α] {i : I} (h : Emb α (A i)) :
    Emb α (Σₗ i, A i) := h.trans (emb_block i)

/-- Restricting an indexed sum along an embedding of index sets. -/
theorem emb_sigma_reindex (f : J ↪o I) : Emb (Σₗ j, A (f j)) (Σₗ i, A i) :=
  ⟨sigmaLexMapEmb f fun j ↦ (OrderIso.refl (A (f j))).toOrderEmbedding⟩

/-- Blockwise monotonicity of indexed sums. -/
theorem Emb.sigma {B : I → Type x} [∀ i, LinearOrder (B i)] (h : ∀ i, Emb (A i) (B i)) :
    Emb (Σₗ i, A i) (Σₗ i, B i) :=
  ⟨sigmaLexMapEmb (OrderIso.refl I).toOrderEmbedding fun i ↦ (h i).some⟩

/-- Monotonicity of indexed sums: an embedding of index sets together with blockwise
embeddings. -/
theorem Emb.sigma_map {B : J → Type x} [∀ j, LinearOrder (B j)] (f : I ↪o J)
    (h : ∀ i, Emb (A i) (B (f i))) : Emb (Σₗ i, A i) (Σₗ j, B j) :=
  ⟨sigmaLexMapEmb f fun i ↦ (h i).some⟩

end Sigma

/-! ## Lexicographic products -/

section Lex

variable {α : Type u} {β : Type v} {γ : Type w} {δ : Type x}
  [LinearOrder α] [LinearOrder β] [LinearOrder γ] [LinearOrder δ]

/-- Monotonicity of `×ₗ` in both factors. -/
theorem emb_lex (h₁ : Emb α γ) (h₂ : Emb β δ) : Emb (α ×ₗ β) (γ ×ₗ δ) := by
  obtain ⟨f⟩ := h₁; obtain ⟨g⟩ := h₂
  refine Emb.ofStrictMono (fun p ↦ toLex (f (ofLex p).1, g (ofLex p).2)) fun p q hpq ↦ ?_
  obtain ⟨a, b⟩ := p; obtain ⟨a', b'⟩ := q
  change toLex (a, b) < toLex (a', b') at hpq
  rw [Prod.Lex.toLex_lt_toLex] at hpq
  change toLex (f a, g b) < toLex (f a', g b')
  rw [Prod.Lex.toLex_lt_toLex]
  rcases hpq with h | ⟨rfl, h⟩
  · exact Or.inl (f.lt_iff_lt.mpr h)
  · exact Or.inr ⟨rfl, g.lt_iff_lt.mpr h⟩

/-- Bi-embeddability is compatible with `×ₗ`. -/
theorem equi_lex (h₁ : Equi α γ) (h₂ : Equi β δ) : Equi (α ×ₗ β) (γ ×ₗ δ) :=
  ⟨emb_lex h₁.1 h₂.1, emb_lex h₁.2 h₂.2⟩

/-- The first factor embeds into a lexicographic product with a nonempty second factor. -/
theorem emb_lex_left [Nonempty β] : Emb α (α ×ₗ β) := by
  obtain ⟨b⟩ := ‹Nonempty β›
  refine Emb.ofStrictMono (fun a ↦ toLex (a, b)) fun a a' h ↦ ?_
  rw [Prod.Lex.toLex_lt_toLex]; exact Or.inl h

/-- The second factor embeds into a lexicographic product with a nonempty first factor. -/
theorem emb_lex_right [Nonempty α] : Emb β (α ×ₗ β) := by
  obtain ⟨a⟩ := ‹Nonempty α›
  refine Emb.ofStrictMono (fun b ↦ toLex (a, b)) fun b b' h ↦ ?_
  rw [Prod.Lex.toLex_lt_toLex]; exact Or.inr ⟨rfl, h⟩

/-- Reversal of a lexicographic product, one direction: `(α ×ₗ β)ᵒᵈ ⪯ αᵒᵈ ×ₗ βᵒᵈ`. -/
theorem emb_lex_dual : Emb (α ×ₗ β)ᵒᵈ (αᵒᵈ ×ₗ βᵒᵈ) := by
  refine Emb.ofStrictMono
    (fun p ↦ toLex (toDual (ofLex (ofDual p)).1, toDual (ofLex (ofDual p)).2))
    fun p q hpq ↦ ?_
  obtain ⟨a, b⟩ := p; obtain ⟨a', b'⟩ := q
  change toLex (a', b') < toLex (a, b) at hpq
  rw [Prod.Lex.toLex_lt_toLex] at hpq
  change toLex (toDual a, toDual b) < toLex (toDual a', toDual b')
  rw [Prod.Lex.toLex_lt_toLex]
  rcases hpq with h | ⟨rfl, h⟩
  · exact Or.inl h
  · exact Or.inr ⟨rfl, h⟩

/-- Reversal of a lexicographic product, other direction: `αᵒᵈ ×ₗ βᵒᵈ ⪯ (α ×ₗ β)ᵒᵈ`. -/
theorem emb_dual_lex : Emb (αᵒᵈ ×ₗ βᵒᵈ) (α ×ₗ β)ᵒᵈ := by
  refine Emb.ofStrictMono
    (fun p ↦ toDual (toLex (ofDual (ofLex p).1, ofDual (ofLex p).2))) fun p q hpq ↦ ?_
  obtain ⟨a, b⟩ := p; obtain ⟨a', b'⟩ := q
  change toLex (a, b) < toLex (a', b') at hpq
  rw [Prod.Lex.toLex_lt_toLex] at hpq
  change toLex (ofDual a', ofDual b') < toLex (ofDual a, ofDual b)
  rw [Prod.Lex.toLex_lt_toLex]
  rcases hpq with h | ⟨rfl, h⟩
  · exact Or.inl h
  · exact Or.inr ⟨rfl, h⟩

/-- Reversal of a lexicographic product: `(α ×ₗ β)ᵒᵈ ≡ αᵒᵈ ×ₗ βᵒᵈ`. -/
theorem equi_lex_dual : Equi (α ×ₗ β)ᵒᵈ (αᵒᵈ ×ₗ βᵒᵈ) := ⟨emb_lex_dual, emb_dual_lex⟩

end Lex

section SigmaLex

variable {I : Type u} [LinearOrder I] {A : I → Type v} [∀ i, LinearOrder (A i)]
  {B : Type w} [LinearOrder B]

/-- If every block embeds into `B`, then `Σₗ i, A i` embeds into `I ×ₗ B`. -/
theorem emb_sigma_lex (h : ∀ i, Emb (A i) B) : Emb (Σₗ i, A i) (I ×ₗ B) := by
  have g := fun i ↦ (h i).some
  refine Emb.ofStrictMono (fun p ↦ toLex ((ofLex p).1, g (ofLex p).1 (ofLex p).2)) ?_
  rintro ⟨i, a⟩ ⟨i', a'⟩ (⟨_, _, h⟩ | ⟨_, _, h⟩)
  · exact Prod.Lex.toLex_lt_toLex.mpr (Or.inl h)
  · exact Prod.Lex.toLex_lt_toLex.mpr (Or.inr ⟨rfl, (g _).lt_iff_lt.mpr h⟩)

/-- If `B` embeds into every block, then `I ×ₗ B` embeds into `Σₗ i, A i`. -/
theorem emb_lex_sigma (h : ∀ i, Emb B (A i)) : Emb (I ×ₗ B) (Σₗ i, A i) := by
  have g := fun i ↦ (h i).some
  refine Emb.ofStrictMono
    (fun p ↦ toLex (⟨(ofLex p).1, g (ofLex p).1 (ofLex p).2⟩ : Σ i, A i)) fun p q hpq ↦ ?_
  obtain ⟨i, b⟩ := p; obtain ⟨i', b'⟩ := q
  change toLex (i, b) < toLex (i', b') at hpq
  rcases Prod.Lex.toLex_lt_toLex.mp hpq with h | ⟨rfl, h⟩
  · exact Sigma.Lex.left _ _ h
  · exact Sigma.Lex.right _ _ ((g i).lt_iff_lt.mpr h)

/-- An indexed sum with constant blocks is bi-embeddable with the lexicographic product:
`Σₗ (_ : I), B ≡ I ×ₗ B`. -/
theorem equi_sigma_const : Equi (Σₗ (_ : I), B) (I ×ₗ B) :=
  ⟨emb_sigma_lex fun _ ↦ Emb.refl B, emb_lex_sigma fun _ ↦ Emb.refl B⟩

end SigmaLex

end PaperLib.Order.Laver
