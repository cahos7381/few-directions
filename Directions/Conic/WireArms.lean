module

public import Directions.Conic.WireTrace

/-!
# The two paths through one crossing have the same conic
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace Wiring

open scoped Classical
open Grid Corners Views Views.Spread Observers
variable {P A B V X Y : Finset ℂ} {S : Finset ℝ} {x y z t p q a b c d : ℂ}
    {n m k r i j l u v w g b₀ s e N M K : ℕ}

namespace Regular
variable (hP : Regular P)
include hP

theorem arms (h : Good P s p) (hx : Tied P s p X) :
    along P s p 1∈X ∧ along P s p 2∈X := by
  let T := Tri.mk (along P s p 0) (along P s p 1) (along P s p 2)
  let T' := Tri.mk (along P s p 1) (along P s p 2) (along P s p 3)
  have ht : T.Proper P := h.tri (j:=0) (by decide)
  have ht' : T'.Proper P := h.tri (j:=1) le_rfl
  let M := (range 5).image fun i => across P s p (i+1)
  have hm : M⊆P := by
    intro x hx
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
    exact (h.columns _ (by have := mem_range.mp hi;omega)).mem
  have hs : OnConic (T.pts∪M) := by
    apply matches_conic hP.gen ht ht' (different_sides hP.gen ht _)
    intro x hx
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
    have hi := mem_range.mp hi
    exact ⟨across P s p i,hP.shifted h hi (j:=0) (by decide),
      hP.shifted h hi (j:=1) (by decide),hP.shifted h hi (j:=2) (by decide)⟩
  obtain ⟨Y,hy,hl⟩ := Observers.extend (union_subset (Tri.mem ht) hm) hs
  have hi : Set.InjOn (fun i => across P s p (i+1)) ↑(range 5) := by
    intro i hi j hj he
    have hi := mem_range.mp hi
    have hj := mem_range.mp hj
    exact Nat.add_right_cancel (h.different (by omega) (by omega) he)
  have hu : M ⊆ X∩Y := by
    intro x he
    refine mem_inter.mpr ⟨?_,hl (mem_union_right _ he)⟩
    obtain ⟨i,hi,rfl⟩ := mem_image.mp he
    exact hx.holds _ (mem_range.mp hi)
  have he := hx.full.same hP.gen hy (le_trans
    (by unfold M; rw [card_image_of_injOn hi,card_range]) (card_le_card hu))
  rw [he]
  constructor <;> apply hl <;> simp [T,Tri.pts]

theorem cross (h : Good P s p) (h' : Good P s (next P s p)) (hx : Tied P s p X)
    (hy : Tied P s (next P s p) Y) (hp : p∈Y) : X=Y := by
  let L := along P s p
  let Q := across P s p
  have h₁ : L 1∈X∩Y := mem_inter.mpr ⟨(hP.arms h hx).1,hy.holds 0 (by decide)⟩
  have h₂ : L 2∈X∩Y := mem_inter.mpr ⟨(hP.arms h hx).2,hy.holds 1 (by decide)⟩
  have he := hP.arms h' hy
  unfold along at he
  rw [hP.reverse] at he
  have h₃ : Q 1∈X∩Y := mem_inter.mpr ⟨hx.holds 0 (by decide),he.1⟩
  have h₄ : Q 2∈X∩Y := mem_inter.mpr ⟨hx.holds 1 (by decide),he.2⟩
  have hu : ({p,L 1,L 2,Q 1,Q 2} : Finset ℂ) ⊆ X∩Y := by
    simp only [insert_subset_iff,singleton_subset_iff]
    exact ⟨mem_inter.mpr ⟨hx.root,hp⟩,h₁,h₂,h₃,h₄⟩
  have hl : p ≠ L 1 ∧ p ≠ L 2 ∧ L 1 ≠ L 2 := by
    rw [←along_zero hP (s:=s) (p:=p)]
    refine ⟨?_,?_,?_⟩ <;> intro e <;> have := h.separate (by omega) (by omega) e <;> omega
  have hq : Q 1 ≠ Q 2 := fun he => by have := h.different (by omega) (by omega) he;omega
  have ha (i j) (hi : i<3) (hj : j<3) : L i≠Q j :=
    (hP.array h (i:=j) (j:=i) (by omega) (by omega)).ne
  have hb : p ≠ Q 1 := (h.vertical (by decide : 1<6)).ne
  have hc : p ≠ Q 2 := (h.vertical (by decide : 2<6)).ne
  apply hx.full.same hP.gen hy.full
  refine le_trans ?_ (card_le_card hu)
  rw [card_insert_of_notMem,card_insert_of_notMem,card_insert_of_notMem,
    card_insert_of_notMem,card_singleton]
  all_goals simp [hl.1,hl.2.1,hl.2.2,hq,hb,hc,ha 1 1 (by decide) (by decide),
    ha 1 2 (by decide) (by decide),ha 2 1 (by decide) (by decide),ha 2 2 (by decide) (by decide)]

end Regular

end Wiring

end Directions
