/-
Few Directions Project. Apache-2.0.
-/
module

public import Odd31.Order.OrderAffine

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.Critical

open Atlas

/-- One bijection preserves the order type up to a global sign and also
preserves which pairs of chords are parallel. -/
def ParallelOrder (P Q : Finset ℂ) : Prop :=
  ∃ (f : P ≃ Q) (k : ℤ), k*k = 1 ∧
    (∀ a b c : P, signReal (turn a b c) = k * signReal (turn (f a) (f b) (f c))) ∧
    ∀ a b c d : P, det (b.val-a.val) (d.val-c.val) = 0 ↔
      det ((f b).val-(f a).val) ((f d).val-(f c).val) = 0

/-- One bijection preserves the signs of all ordered chord pairs, up to
one global sign. This includes both the order type and parallelism. -/
def ChordOrder (P Q : Finset ℂ) : Prop :=
  ∃ (f : P ≃ Q) (k : ℤ), k*k = 1 ∧
    ∀ a b c d : P, signReal (det (b.val-a.val) (d.val-c.val)) =
      k * signReal (det ((f b).val-(f a).val) ((f d).val-(f c).val))

variable {P Q : Finset ℂ}

theorem ChordOrder.parallel (h : ChordOrder P Q) : ParallelOrder P Q := by
  obtain ⟨f,k,hk,hf⟩ := h
  refine ⟨f,k,hk,fun a b c => hf a b a c,?_⟩
  intro a b c d
  have kn : k ≠ 0 := by intro e; simp [e] at hk
  rw [←signReal_zero,←signReal_zero,hf,mul_eq_zero,or_iff_right kn]

theorem ParallelOrder.order (h : ParallelOrder P Q) : SameOrder P Q := by
  obtain ⟨f,k,hk,hf,_⟩ := h
  exact ⟨f,k,hk,hf⟩

theorem chordOrder_image (P : Finset ℂ) (F : PlaneMap) : ChordOrder P (P.image F) := by
  let f : P → P.image F := fun x => ⟨F x,mem_image_of_mem F x.property⟩
  have hf : Function.Bijective f := by
    constructor
    · exact fun _ _ h => Subtype.ext (F.injective (congrArg Subtype.val h))
    rintro ⟨z,hz⟩
    obtain ⟨x,hx,he⟩ := mem_image.mp hz
    exact ⟨⟨x,hx⟩,Subtype.ext he⟩
  let G : PlaneMap := F.linear.toAffineEquiv
  have hz : G 0 = 0 := map_zero F.linear
  have hd (x y : ℂ) : F x - F y = G (x-y) := by
    change F x - F y = F.linear (x-y)
    rw [affine_linear F x,affine_linear F y,map_sub,add_sub_add_right_eq_sub]
  obtain ⟨k,hk,h⟩ := OrderTypes.sign_multiplier (Moment.multiplier_ne hz)
  refine ⟨Equiv.ofBijective f hf,k,hk,?_⟩
  intro a b c d
  change signReal (det (b.val-a.val) (d.val-c.val)) =
    k * signReal (det (F b - F a) (F d - F c))
  rw [hd,hd,Moment.affine_det hz]
  exact h _

namespace OrderTypes

/-- Counts all ordered pairs of ordered parallel chords, retaining the
degenerate pairs for convenience in the exact sums. -/
def par (a b c d : ℂ) : ℤ := if det (b-a) (d-c) = 0 then 1 else 0

def energy (P : Finset ℂ) : ℤ :=
  ∑ a : P, ∑ b : P, ∑ c : P, ∑ d : P, par a b c d

theorem energy_invariant (h : ParallelOrder P Q) : energy P = energy Q := by
  obtain ⟨f,_,_,_,hf⟩ := h
  apply Fintype.sum_equiv f
  intro a
  apply Fintype.sum_equiv f
  intro b
  apply Fintype.sum_equiv f
  intro c
  apply Fintype.sum_equiv f
  intro d
  simp only [par,hf]

theorem energy_image (P : Finset ℂ) (F : PlaneMap) : energy (P.image F) = energy P :=
  (energy_invariant (chordOrder_image P F).parallel).symm

variable {α : Type*} {L : List α} {f : α → ℂ}

def four (L : List α) (s : α → α → α → α → ℤ) : ℤ :=
  (L.map fun a => (L.map fun b => (L.map fun c => (L.map (s a b c)).sum).sum).sum).sum

theorem four_eq (h : Enumerates L f P) (s : α → α → α → α → ℤ)
    (he : ∀ a ∈ L, ∀ b ∈ L, ∀ c ∈ L, ∀ d ∈ L, s a b c d = par (f a) (f b) (f c) (f d)) :
    four L s = energy P := by
  unfold four energy
  rw [h.sum (fun a => ∑ b : P, ∑ c : P, ∑ d : P, par a b c d)]
  apply congrArg List.sum
  apply List.map_congr_left
  intro a ha
  rw [h.sum (fun b => ∑ c : P, ∑ d : P, par (f a) b c d)]
  apply congrArg List.sum
  apply List.map_congr_left
  intro b hb
  rw [h.sum (fun c => ∑ d : P, par (f a) (f b) c d)]
  apply congrArg List.sum
  apply List.map_congr_left
  intro c hc
  rw [h.sum (par (f a) (f b) (f c))]
  exact congrArg List.sum (List.map_congr_left (he a ha b hb c hc))

def parallelQ (d : ℕ) (a b c e : V) : ℤ :=
  if (b.sub a).sdet d (e.sub c) = 0 then 1 else 0

theorem exact_energy {d : ℕ} {S : List V}
    (h : Enumerates S (V.eval d) P) (hg : S.all V.good = true) :
    four S (parallelQ d) = energy P := by
  refine four_eq h _ ?_
  intro x hx y hy z hz w hw
  rw [List.all_eq_true] at hg
  simp only [parallelQ,V.sdet_eq,V.sub_eval d (hg _ hy) (hg _ hx),V.sub_eval d (hg _ hw) (hg _ hz),
    signReal_zero,par]

end OrderTypes

end Directions.Critical
