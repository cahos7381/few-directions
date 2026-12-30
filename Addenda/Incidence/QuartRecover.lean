module

public import Addenda.Incidence.QuartCover

/-!
# Recovering a pole from a charged hole or a contact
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

theorem batch_mem {f : ℂ → ℂ → ℂ → Finset (Set (Finset ℂ))}
    (hx : x ∈ roots h) (hy : y ∈ roots h) (hz : z ∈ roots h) (he : D ∈ f x y z) :
    D ∈ batch h f :=
  mem_biUnion.mpr ⟨(x,y,z),mem_product.mpr ⟨hx,mem_product.mpr ⟨hy,hz⟩⟩,he⟩

theorem crossing (ht : Touch p t) (hc : Through p x y) (hn : t ≠ x) :
    poles t x y = p := by
  have hd := Polar.different ht hc hn.symm hn.symm
  change (t*t*(x+y)-x*y*(t+t))/(t*t-x*y)=p
  rw [div_eq_iff (sub_ne_zero.mpr hd)]
  unfold Touch at ht
  unfold Through at hc
  linear_combination x*y*ht - t*t*hc

namespace Gaps

variable (a : Gaps P A p h U B)
include a

theorem old (hne : A ≠ roots h) (hp : code p ∈ roots h) :
    affineClass P ∈ punctured h := by
  apply mem_union_left
  have b := a.pair
  rcases U.eq_empty_or_nonempty with hu|⟨x,hx⟩
  · apply mem_union_left
    have he := a.count
    rw [hu,card_empty,zero_add,ite_eq_left hp,add_zero] at he
    have hb := eq_of_subset_of_card_le a.holes he.ge
    obtain ⟨x,hx,hnx⟩ := not_subset.mp (show ¬roots h ⊆ A from
      fun ht => hne (Subset.antisymm b.poly.sub ht))
    obtain ⟨y,hy,hc⟩ := a.chords x (hb.symm ▸ mem_sdiff.mpr ⟨hx,hnx⟩)
    have hn : x+y ≠ 0 := by
      intro h
      exact hnx ((eq_neg_of_add_eq_zero_left h).symm ▸ a.symm _ hy)
    exact batch_mem hp hx (b.poly.sub hy) (by rw [solve hc b.nz hn];exact a.exact_layout hb)
  apply mem_union_right
  obtain ⟨t,ht,he⟩ := a.layout
  have hr := b.poly.sub (a.touched hx)
  have hn : x+x ≠ 0 := by
    rw [←two_mul]
    exact mul_ne_zero (by norm_num) (unit_ne (roots_unit b.pos hr))
  exact batch_mem hp hr ht (by rw [solve (a.tangents x hx) b.nz hn];exact he)

theorem fresh (hne : A ≠ roots h) (hp : code p ∉ roots h) :
    affineClass P ∈ punctured h := by
  have b := a.pair
  have hl : U.card ≤ 1 := by
    by_contra! hn
    obtain ⟨x,hx,y,hy,hne⟩ := one_lt_card.mp hn
    apply hp
    rw [(a.tangents x hx).code_eq (a.tangents y hy) hne b.nz]
    exact mul_mem_roots b.pos (b.poly.sub (a.touched hx)) (b.poly.sub (a.touched hy))
  have he := a.count
  rw [ite_eq_right hp] at he
  have hb := card_le_card a.holes
  have hs := eq_of_subset_of_card_le a.holes (by omega)
  obtain ⟨t,ht⟩ := card_pos.mp (show 0 < U.card by omega)
  obtain ⟨x,hx,hn⟩ := not_subset.mp (show ¬roots h ⊆ A from
    fun ht => hne (Subset.antisymm b.poly.sub ht))
  obtain ⟨y,hy,hc⟩ := a.chords x (hs.symm ▸ mem_sdiff.mpr ⟨hx,hn⟩)
  have hd : t ≠ x := fun e => hn (e ▸ a.touched ht)
  exact mem_union_right _ (batch_mem (b.poly.sub (a.touched ht)) hx (b.poly.sub hy)
    (by rw [crossing (a.tangents _ ht) hc hd];exact a.exact_layout hs))

end Gaps

end Quartic

end Trace

end Directions
