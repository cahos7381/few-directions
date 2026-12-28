module

public import Directions.NearMinimum.ShortRowsExact

/-!
# Parity of a family of reflected partners
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace CompleteViews

open Views Views.Spread Observers LinearBound CompleteViews Corners
open scoped Classical

variable {P A B X Y S E U W : Finset ℂ} {a b : Tri} {x y z p q u v : ℂ}
    {I J M : Finset ℕ} {T : ℕ → Tri} {i j n m r D H L N Q C k t s d g l : ℕ}
    {f : ℂ → Prop} {F : PlaneMap} {e e' : ℕ × ℂ}
    {R R' : Finset Color}

variable {G : Type*} [CommGroup G] {α β γ δ : G}

theorem even_paired {α : Type*} [DecidableEq α] (S : Finset α) (f : α → α)
    (hs : ∀ a ∈ S, f a ∈ S) (hi : ∀ a ∈ S, f (f a)=a) (hn : ∀ a ∈ S, f a ≠ a) :
    Even S.card := by
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    rcases S.eq_empty_or_nonempty with rfl|⟨a,ha⟩
    · simp
    have hf : f a ∈ S.erase a := mem_erase.mpr ⟨hn a ha,hs _ ha⟩
    let Y := (S.erase a).erase (f a)
    have hu : Y ⊆ S := (erase_subset ..).trans (erase_subset ..)
    have hl : Y ⊂ S :=
      ⟨hu,fun h => notMem_erase a S ((erase_subset ..) (h ha))⟩
    have he : ∀ x ∈ Y, f x ∈ Y := by
      intro x hx
      have hh := hi x (hu hx)
      have hc := hs x (hu hx)
      obtain ⟨hx,hx'⟩ := mem_erase.mp hx
      refine mem_erase.mpr ⟨fun h => (mem_erase.mp hx').1 ?_,mem_erase.mpr ⟨fun h => hx ?_,hc⟩⟩
      · rw [←hh,h,hi _ ha]
      rw [←hh,h]
    obtain ⟨t,ht⟩ := ih Y hl he (fun _ h => hi _ (hu h)) (fun _ h => hn _ (hu h))
    have h₁ := card_erase_add_one ha
    have h₂ := card_erase_add_one hf
    unfold Y at ht
    exact ⟨t+1,by omega⟩

namespace Narrow
variable (c₀ : Narrow P I T s)
include c₀

theorem rows_even (h : Hub P X I T s) (hp : p ∈ P \ X) (hr : s+2 ≤ I.card) :
    Even I.card := by
  let L := I.image fun i => sides (T i)
  have he (t) (ht : t ∈ L) : (I.filter (fun i => sides (T i)=t)).card=2 := by
    obtain ⟨i,hi,rfl⟩ := mem_image.mp ht
    exact (c₀.equal_loss h hp hr hi).1
  have hh : I.card=∑ t ∈ L, (I.filter (fun i => sides (T i)=t)).card :=
    card_eq_sum_card_fiberwise (f:=fun i => sides (T i)) (fun _ h => mem_image_of_mem _ h)
  rw [hh,sum_congr rfl he,sum_const,smul_eq_mul,mul_comm]
  exact even_two_mul _

end Narrow

end CompleteViews

end Directions
