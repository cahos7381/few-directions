module

public import Lift30.Background.Structure.PolarScene

/-!
# Mirror parity forces a tangent
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace Polar

open Chord Solo Trim Twin

variable {P A B C : Finset ℂ} {p x y : ℂ} {h : ℕ}

theorem lateral_even (e : External h p) (ha : code p ∈ roots h) :
    Even (lateral h p).card := by
  let L := lateral h p
  let f := fun x => x-mirror p x
  have h0 : (∏ x ∈ L, f x) ≠ 0 :=
    prod_ne_zero_iff.mpr (fun x hx => sub_ne_zero.mpr (e.lateral_pair ha hx).2.symm)
  have hi : L.image (mirror p) = L := eq_of_subset_of_card_le
    (image_subset_iff.mpr fun _ hx => (e.lateral_pair ha hx).1)
    (card_image_of_injective _ (mirror_map e.nz)).ge
  have hn : ∀ x, f (mirror p x) = -1*f x := by
    intro x
    simp only [f,mirror_invol e.nz,neg_one_mul,neg_sub]
  by_contra he
  have ho : Odd L.card := Nat.not_even_iff_odd.mp he
  have hh := prod_image (s := L) (g := mirror p) (f := f) (mirror_map e.nz).injOn
  rw [hi] at hh
  simp only [hn] at hh
  rw [prod_mul_distrib,prod_const,ho.neg_one_pow,neg_one_mul] at hh
  exact h0 (neg_eq_self.mp hh.symm)

namespace Patch

theorem balance (b : Patch P A B p h) (hs : C ⊆ roots h \ B)
    (hc : ∀ x ∈ C, ∃ y ∈ B, Through p x y) (he : (roots h \ B).card ≤ C.card) :
    Balanced h p B := by
  refine ⟨b.external,b.layer.sub,?_,?_⟩
  · intro x hx y hy ht
    by_contra hn
    exact ht.forbidden b.simple (mem_insert_self ..) (mem_insert_of_mem hx)
      (mem_insert_of_mem hy) (roots_unit b.pos (b.layer.sub hx)) (roots_unit b.pos (b.layer.sub hy))
      b.off hn
  intro x hx hn
  exact hc _ ((eq_of_subset_of_card_le hs he).symm ▸ mem_sdiff.mpr ⟨hx,hn⟩)

theorem all_lateral (b : Patch P A B p h) (g : Balanced h p B) :
    lateral h p = heads h p := by
  apply Subset.antisymm (filter_subset ..)
  intro x hx
  have hu := roots_unit b.pos (mem_heads.mp hx).1
  have hc := through_partner hu b.off
  refine mem_filter.mpr ⟨hx,?_⟩
  by_cases hb : x ∈ B
  · exact b.no_axis hb hc
  obtain ⟨y,hy,ht⟩ := g.charge x (mem_heads.mp hx).1 hb
  rw [ht.partner_eq hu b.off]
  exact fun e => b.no_axis hy ht.swap (by rw [e,neg_neg])

theorem side_size (b : Patch P A B p h) (g : Balanced h p B) :
    (lateral h p).card = (roots h \ B).card := by
  have hv := b.external.keep_size (sdiff_subset (s := heads h p) (t := B))
  rw [←g.recover,←b.all_lateral g] at hv
  have hh := card_sdiff_add_card_eq_card b.layer.sub
  rw [card_roots b.pos] at hh
  omega

theorem unbalanced (b : Patch P A B p h) (ha : code p ∈ roots h) : ¬Balanced h p B := by
  intro g
  have he := lateral_even b.external ha
  rw [b.side_size g] at he
  exact Nat.not_even_iff_odd.mpr b.odd he

theorem contact (b : Patch P A B p h) : ∃ x ∈ B, Touch p x := by
  obtain ⟨U,hU,C,hC,hu,hc,_,hs⟩ := b.packet
  have h : 0 < U.card := by
    by_contra! he
    have g := b.balance hC hc (by omega)
    have ha : code p ∈ roots h := by
      by_contra hn
      rw [ite_eq_right hn] at hs
      have := card_le_card hC
      omega
    exact b.unbalanced ha g
  obtain ⟨x,hx⟩ := card_pos.mp h
  exact ⟨_,hU hx,hu _ hx⟩

theorem new_balanced (b : Patch P A B p h) (ha : code p ∉ roots h) : Balanced h p B := by
  obtain ⟨U,hU,C,hC,hu,hc,_,hs⟩ := b.packet
  rw [ite_eq_right ha] at hs
  have h : U.card ≤ 1 := by
    by_contra! he
    obtain ⟨x,hx,y,hy,hn⟩ := one_lt_card.mp he
    apply ha
    rw [(hu _ hx).code_eq (hu _ hy) hn b.nz]
    exact mul_mem_roots b.pos (b.layer.sub (hU hx)) (b.layer.sub (hU hy))
  exact b.balance hC hc (by omega)

end Patch

theorem Scene.tangent (a : Scene P A p h) : ∃ x ∈ roots h, Touch p x := by
  obtain ⟨B,b⟩ := a.patch
  obtain ⟨x,hx,hc⟩ := b.contact
  exact ⟨_,b.layer.sub hx,hc⟩

end Polar

end Directions
