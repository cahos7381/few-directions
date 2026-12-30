module

public import Addenda.Incidence.QuartList

/-!
# Symmetry and the number of marked holes at the four-direction deficit
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace Trace

open Corners Trim LinearBound
open scoped Classical

namespace Quartic

open Generic Tangencies Spectrum
variable {P O A B X Y Z U : Finset ℂ} {n h k d m j : ℕ} {p q r u v w x y z t : ℂ}
variable {e f : ℂ → ℤ} {F T : Finset (Finset ℂ)} {D : Set (Finset ℂ)}

open Chord

theorem symmetric_polygon (a : Hidden.Pair P A p h) (he : Even P.card)
    (hm : (lines P).card+4=2*P.card) : SymmetricAtZero A := by
  intro x hx
  by_contra nx
  obtain ⟨t,ht,ht',hr,hg,hc⟩ := Filling.asym_restore a.gen a.plus a.minus a.nz a.off a.sub a.pos
    a.even a.poly ⟨x,hx,nx⟩
  rw [card_lines,a.card] at hm
  have hb := Chord.saturated hg (subset_insert ..) (mem_insert_self ..) a.off a.pos hr
    (by have := card_le_card hc;rw [card_insert_of_notMem ht];omega)
  have hf := hb.restored_full a.even a.sub ht' a.gen a.plus a.minus
  have hz := congrArg Finset.card hf
  rw [card_insert_of_notMem ht,card_roots a.pos] at hz
  have hv := a.even
  rw [Nat.even_iff] at he hv
  have := a.card
  omega

structure Gaps (P A : Finset ℂ) (p : ℂ) (h : ℕ) (U B : Finset ℂ) : Prop where
  pair : Hidden.Pair P A p h
  symm : SymmetricAtZero A
  touched : U ⊆ A
  holes : B ⊆ roots h \ A
  tangents : ∀ x ∈ U, Touch p x
  chords : ∀ x ∈ B, ∃ y ∈ A, Through p x y
  few : U.card ≤ 2
  count : U.card + B.card = (roots h \ A).card + (if code p ∈ roots h then 0 else 1)

theorem obtain_gaps (a : Hidden.Pair P A p h) (he : Even P.card)
    (hm : (lines P).card+4=2*P.card) : ∃ U B, Gaps P A p h U B := by
  have hs := symmetric_polygon a he hm
  have hv : both A = A := by
    ext x
    rw [mem_both]
    exact ⟨fun h => h.elim id (fun hx => by simpa using hs _ hx),Or.inl⟩
  have ht : Polar.shared h p A ⊆ A := fun _ hx => hv ▸ (Polar.mem_shared.mp hx).1
  have hd : ∀ x ∈ Polar.shared h p A, fan p x ∈ codes A := by
    intro x hx
    rw [a.poly.dirs,mem_layer a.pos (by norm_num : (-1:ℂ) ≠ 0),a.even.neg_pow,one_pow,←mem_roots a.pos]
    exact (Polar.mem_shared.mp hx).2
  obtain ⟨U,hU,B,hB,hu,hb,hl,hc⟩ := charged a.gen a.sub a.plus a.off a.pos a.poly ht hd
  have hi := Polar.identity a
  have hz := card_sdiff_add_card_eq_card a.poly.sub
  rw [card_roots a.pos] at hz
  rw [hv] at hi
  have := a.card
  exact ⟨U,B,a,hs,hU,hB,hu,hb,hl,by omega⟩

end Quartic

end Trace

end Directions
