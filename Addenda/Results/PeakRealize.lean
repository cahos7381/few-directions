module

public import Addenda.Results.PeakCover

/-!
# Every direction counted in the palette is realized by a cross pair
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace Peak

open Third LinearBound Trim Duo Radius Conductor Chord

variable {h k n m a i j : ℕ} {x y z p q d : ℂ} {A B T U V S P Q : Finset ℂ}

theorem Pick.hit (a : Pick U z h k) (hx : x ∈ shape U z k) (hy : y ∈ shape U z k)
    (h₀ : y ≠ conj z) :
    code (x+y) ∈ crossCodes (shape U z k) (rear (shape U z k) z) := by
  refine mem_cross.mpr ⟨x,hx,-y,?_,?_,(by rw [sub_neg_eq_add])⟩
  · rw [rear_mem,neg_neg]
    exact .inr ⟨h₀,hy⟩
  intro he
  exact (a.point hy).2 (he ▸ hx)

theorem Pick.beam (a : Pick U z h k) (hx : x ∈ shape U z k) (hp : p ∈ poles z k) :
    code (x+p) ∈ crossCodes (shape U z k) (rear (shape U z k) z) :=
  a.hit hx (mem_union_right _ hp) (fun e => a.pole_off hp (by rw [e,norm_conj,a.unit]))

theorem Pick.old_sub (a : Pick U z h k) (hl : h+4 < 2*(ringSet U z).card) :
    roots h ⊆ crossCodes (shape U z k) (rear (shape U z k) z) := by
  have hh : conj z ∈ ringSet U z := ring_mem.mpr (.inr (.inl rfl))
  have ht := card_erase_add_one hh
  have H := OneLayer.of_dense a.pos ((erase_subset _ _).trans a.ring_sub)
    (by omega : h+2 < 2*((ringSet U z).erase (conj z)).card)
  intro d hd
  have hn : -d ∈ codes ((ringSet U z).erase (conj z)) := by
    rw [H.dirs]
    exact mem_image.mpr ⟨d,hd,neg_one_mul _⟩
  obtain ⟨x,hx,y,hy,hne,he⟩ := mem_codes.mp hn
  rw [code_chord (roots_unit a.pos (H.sub hx)) (roots_unit a.pos (H.sub hy)) hne,neg_inj] at he
  rw [←he,←code_sum a.pos a.odd (H.sub hx) (H.sub hy)]
  exact a.hit (mem_union_left _ (mem_erase.mp hx).2) (mem_union_left _ (mem_erase.mp hy).2)
    (mem_erase.mp hy).1

theorem Pick.last (a : Pick U z h k) (hk : 1 ≤ k) :
    cell (z,k+1) ∈ crossCodes (shape U z k) (rear (shape U z k) z) := by
  have ht := a.beam (a.real hk (le_refl _)) (show 1+z ∈ poles z k from mem_insert_self ..)
  change code (z+((k+1:ℕ):ℂ)) ∈ _
  rw [show z+((k+1:ℕ):ℂ) = (k:ℂ)+(1+z) by push_cast;ring]
  exact ht

theorem Pick.realize (a : Pick U z h k) (hk : 1 ≤ k) (hl : h+4 < 2*(ringSet U z).card) :
    palette U z h k ⊆ crossCodes (shape U z k) (rear (shape U z k) z) := by
  refine union_subset (a.old_sub hl) (union_subset (image_subset_iff.mpr ?_) (image_subset_iff.mpr ?_))
  · rintro ⟨x,i⟩ hx
    rcases mem_insert.mp hx with he|he
    · rw [he]
      exact a.last hk
    obtain ⟨hx,hi⟩ := mem_product.mp he
    exact a.beam (mem_union_left _ (mem_erase.mp hx).2)
      (mem_insert_of_mem (mem_image_of_mem _ hi))
  intro x hx
  have hu : x ∈ ringSet U z := ring_mem.mpr (.inr (.inr (.inr hx)))
  rw [advance,add_assoc]
  exact a.beam (mem_union_left _ hu) (mem_insert_self ..)

theorem Pick.identity (a : Pick U z h k) (hk : 1 ≤ k) (hl : h+4 < 2*(ringSet U z).card) :
    (crossCodes (shape U z k) (rear (shape U z k) z)).card + 1 =
      h + ((ringSet U z).card-1)*k := by
  rw [Subset.antisymm (a.cover hk) (a.realize hk hl)]
  exact a.cost hk

end Peak

end Directions
