module

public import Addenda.Configurations.EraseModel

/-!
# Odd samples at the next direction threshold
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace Trace

open Corners
open scoped Classical
open Trim LinearBound

namespace Triple
namespace Deletion

variable {h i j k l n m d e f : ℕ} {z x y p u v w a b c t : ℂ}
variable {O A B X Y U : Finset ℂ} {S T : Finset (Finset ℂ)}

theorem restore (q : Hidden.Pair O A u h) (ho : Odd O.card)
    (hm : (lines O).card + 4 ≤ 2*O.card) :
    Twin.Valid h u ∧ ∃ t ∈ roots h, O = puncture h u t := by
  have ha : Odd A.card := by rw [Nat.odd_iff] at ho ⊢;have := q.card;omega
  have hs := odd_asymmetric ha (fun hx => unit_ne (q.unit hx) rfl)
  obtain ⟨t,ht,ht',hr,hg,hc⟩ := Filling.asym_restore q.gen q.plus q.minus q.nz q.off q.sub q.pos
    q.even q.poly hs
  rw [card_lines,q.card] at hm
  have hb := Chord.saturated hg (subset_insert ..) (mem_insert_self ..) q.off q.pos hr
    (by have := card_le_card hc;rw [card_insert_of_notMem ht];omega)
  have hf := hb.restored_full q.even q.sub ht' q.gen q.plus q.minus
  have hi := hb.contacts
  rw [hf] at hi hg
  have hv : Solo.Valid h u := ⟨by have := q.large;omega,q.off,hg,hi⟩
  refine ⟨hv.both q.even,t,by rw [←hf];simp,?_⟩
  rw [puncture,←hf,erase_insert ht]
  exact q.eq

theorem normal (he : twoAway O) (hg : General O) (hs : A ⊆ O) (hq : OnConic A)
    (hA : O.card ≤ A.card+2) (hn : 55002 ≤ O.card) (ho : Odd O.card)
    (hm : (lines O).card+4 ≤ 2*O.card) :
    ∃ (F : PlaneMap) (u t : ℂ), Twin.Valid (O.card-1) u ∧ t ∈ roots (O.card-1) ∧
      O.image F = puncture (O.card-1) u t := by
  obtain ⟨F,B,u,h,q⟩ := Trace.normalize he hg hs hq hA hn (by omega)
  have hc := card_image_of_injective O F.injective
  obtain ⟨hv,t,ht,hF⟩ := restore q (by rwa [hc]) (by rwa [card_lines_affine,hc])
  have hl : 8 ≤ h := by have := q.large;omega
  have ha := (model hv hl ht).1
  rw [←hF,hc] at ha
  rw [show O.card-1=h by omega]
  exact ⟨F,u,t,hv,ht,hF⟩

theorem forced (he : twoAway O) (hg : General O) (hs : A ⊆ O) (hq : OnConic A)
    (hA : O.card ≤ A.card+2) (hn : 55002 ≤ O.card) (ho : Odd O.card)
    (hm : (lines O).card+4 ≤ 2*O.card) :
    (lines O).card+4 = 2*O.card ∧ ∃ e, Eligible (O.card-1) e ∧
      count O 6 = result (O.card-1) e := by
  obtain ⟨F,u,t,hv,ht,hF⟩ := normal he hg hs hq hA hn ho hm
  have hl : 8 ≤ O.card-1 := by omega
  obtain ⟨_,_,hlines,_,_,_,hf⟩ := model hv hl ht
  rw [←hF,card_lines_affine] at hlines
  rw [←hF,count_affine] at hf
  exact ⟨by omega,_,possible (grid hv hl) ht,hf⟩

end Deletion
end Triple

end Trace

end Directions
