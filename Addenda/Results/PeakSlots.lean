module

public import Addenda.Results.PeakHit

/-!
# Counting the real and the translated directions without duplication
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace Peak

open Third LinearBound Trim Duo Radius Conductor Chord

variable {h k n m a i j : ℕ} {x y z p q d : ℂ} {A B T U V S P Q : Finset ℂ}

def slots (U : Finset ℂ) (z : ℂ) (k : ℕ) :=
  insert (z,k+1) (((ringSet U z).erase 1) ×ˢ Icc 2 k)

def cell (a : ℂ × ℕ) := code (a.1 + a.2)

def palette (U : Finset ℂ) (z : ℂ) (h k : ℕ) :=
  roots h ∪ ((slots U z k).image cell ∪ U.image (advance z))

theorem Pick.info (a : Pick U z h k) (hk : 1 ≤ k) (hs : (x,i) ∈ slots U z k) :
    x ∈ roots h ∧ x ≠ 1 ∧ free x ∧ 2 ≤ i := by
  rcases mem_insert.mp hs with he|hs
  · obtain ⟨rfl,rfl⟩ := Prod.mk.inj he
    exact ⟨a.mem,a.no_one,a.free,by omega⟩
  obtain ⟨hx,hi⟩ := mem_product.mp hs
  obtain ⟨hi,hi'⟩ := mem_Icc.mp hi
  exact ⟨a.ring_sub (mem_erase.mp hx).2,(mem_erase.mp hx).1,a.circle_clear hx (by omega),hi⟩

theorem Pick.cells (a : Pick U z h k) (hk : 1 ≤ k) :
    Set.InjOn cell ↑(slots U z k) := by
  rintro ⟨x,i⟩ h₁ ⟨y,j⟩ h₂ he
  obtain ⟨hx,_,hf,hi⟩ := a.info hk h₁
  obtain ⟨hy,_,_,hj⟩ := a.info hk h₂
  exact Prod.ext_iff.mpr (nat_clear a.pos hx hy hf hi hj he)

theorem Pick.boundary (a : Pick U z h k) (hk : 1 ≤ k) :
    Disjoint (roots h) ((slots U z k).image cell ∪ U.image (advance z)) := by
  refine disjoint_left.mpr ?_
  intro d hd he
  rcases mem_union.mp he with he|he
  · obtain ⟨⟨x,j⟩,hx,rfl⟩ := mem_image.mp he
    obtain ⟨hx,_,hf,hj⟩ := a.info hk hx
    have ht := old_free a.pos a.odd hx hf (nat_reg hj)
    rw [Rat.cast_natCast] at ht
    exact ht hd
  obtain ⟨x,hx,rfl⟩ := mem_image.mp he
  exact a.fresh x hx hd

theorem Pick.separation (a : Pick U z h k) (hk : 1 ≤ k) :
    Disjoint ((slots U z k).image cell) (U.image (advance z)) := by
  refine disjoint_left.mpr ?_
  intro d hd he
  obtain ⟨⟨y,j⟩,hy,rfl⟩ := mem_image.mp hd
  obtain ⟨x,hx,ht⟩ := mem_image.mp he
  obtain ⟨hy,hy',_,hj⟩ := a.info hk hy
  exact a.avoid (a.sub hx) hy (fun h => a.drop (h ▸ hx)) hy' hj ht

theorem Pick.cost (a : Pick U z h k) (hk : 1 ≤ k) :
    (palette U z h k).card + 1 = h + ((ringSet U z).card-1)*k := by
  have hn : (z,k+1) ∉ (ringSet U z).erase 1 ×ˢ Icc 2 k :=
    fun e => (Nat.not_succ_le_self k) (mem_Icc.mp (mem_product.mp e).2).2
  have h₁ : 1 ∈ ringSet U z := mem_insert_self ..
  rw [palette,card_union_of_disjoint (a.boundary hk),card_union_of_disjoint (a.separation hk),
    card_roots a.pos,card_image_of_injOn (a.cells hk),card_image_of_injOn a.inj,slots,
    card_insert_of_notMem hn,card_product,card_erase_of_mem h₁,Nat.card_Icc,a.ring_card]
  have he : k+1-2+1 = k := by omega
  have hf : U.card+3-1 = U.card+2 := by omega
  rw [hf]
  linarith only [congrArg ((U.card+2)*·) he]

end Peak

end Directions
