module

public import Addenda.Counting.Critical28Reflections

/-!
# Two-element subgroups and the effect of two reflection constraints
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions
namespace Bands

open scoped Classical Pointwise
open Wiring Turn Phase Turn.Petals Turn.Shapes
variable {P Q S T X Y : Finset ℂ} {F : PlaneMap} {h m n r k : ℕ}
    {x y z a b c u v t d : ℂ}

open Turn.Rim Corona
variable {L : ℕ} {G : PlaneMap}


namespace Critical

variable {A B C U V E W : Finset ℂ} {q p j : ℕ}

variable {𝓑 : Finset (Finset ℂ)}

theorem narrow_choices (hw : 2*k=T.card+1) (hb : ‖b‖=1)
    (hc : ∀ X∈𝓑, Solution X T ∧ Alone X b) (hs : Narrow T k) :
    𝓑.card≤2^((2*k-1)/3) := by
  have hp : 0<2*k := by omega
  have hn := unit_ne hb
  have hr := pow_ne_zero 2 hn
  have hu : UnitSet (layer (2*k) b) := fun _ hx => layer_unit hp hb hx
  have hm : ¬layer (2*k) (b^2)⊆T := by
    intro h
    have hv := card_le_card h
    rw [card_layer hp hr] at hv
    omega
  obtain ⟨d,hd,hd'⟩ := not_subset.mp hm
  have hx : d≠0 := unit_ne (layer_unit hp (by rw [norm_pow,hb,one_pow]) hd)
  rcases 𝓑.eq_empty_or_nonempty with e|⟨X,hX⟩
  · rw [e,card_empty];exact Nat.zero_le _
  obtain ⟨g,f⟩ := hc X hX
  have hne : b^2≠d := fun e => hd' (by rw [←e,pow_two,←g.labels];exact mul_mem_mul f.1 f.1)
  let W := layer (2*k) b
  let C := 𝓑.image (fun Y => Y.erase b)
  have ht : ∀ Y∈C, Record W {b,-b} {b,d/b} (b^2) d Y := by
    intro Y hy
    obtain ⟨Z,hz,rfl⟩ := mem_image.mp hy
    obtain ⟨s,h⟩ := hc Z hz
    exact h.record s (by omega) (by have := s.width;omega) hs hd hd'
  have ht' : ∀ Y∈C, Y⊆W.erase b := by
    intro Y hy
    have hh := (ht Y hy).sub
    obtain ⟨Z,hz,rfl⟩ := mem_image.mp hy
    exact fun _ hv => mem_erase.mpr ⟨(mem_erase.mp hv).1,hh hv⟩
  have hf : FixedOutside C (W.erase b) := fun Y hy Z hz _ hn =>
    iff_of_false (fun hv => hn (ht' _ hy hv)) (fun hv => hn (ht' _ hz hv))
  have hi : Set.InjOn (fun Y : Finset ℂ => Y.erase b) (𝓑 : Set (Finset ℂ)) := by
    intro Y hy Z hz e
    exact (insert_erase (hc Y hy).2.1).symm.trans
      ((congrArg (insert b) e).trans (insert_erase (hc Z hz).2.1))
  have hh := record_count hu hr hx hne ht hf
  have hv : b∈W := (mem_layer hp hn).mpr rfl
  rw [card_erase_of_mem hv,show W.card=2*k from card_layer hp hn] at hh
  rw [←card_image_of_injOn hi]
  exact hh

end Critical

end Bands
end Directions
