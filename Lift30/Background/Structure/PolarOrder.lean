module

public import Lift30.Background.Structure.PolarThird

/-!
# Exactly two vertices are missing
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace Polar

open Chord Solo Trim

variable {P A B : Finset ℂ} {p x y z : ℂ} {h : ℕ}

namespace Scene

theorem large_hits (a : Scene P A p h) (hl : P.card < h) :
    5 < (hits h p).card := by
  have ha : code p ∉ roots h := fun e => hl.ne (a.old_order e).symm
  have := Nat.even_iff.mp a.even_n
  have := Nat.even_iff.mp a.even
  have := a.new_size ha
  omega

theorem no_opposite (a : Scene P A p h) (hl : P.card < h)
    (hx : x ∈ roots h) (hy : y ∈ roots h) (hz : z ∈ roots h)
    (hf : Through p x y) (hg : Through p (-x) z)
    (hxy : x ≠ y) (hxz : -x ≠ z) (hn : y ≠ -x) : False := by
  obtain ⟨t,ht,ht'⟩ := a.tangent
  have ha : code p ∉ roots h := fun e => hl.ne (a.old_order e).symm
  have hs : hits h p ⊆ ({x,-x} ∪ {y,z}) ∪ touches h p := by
    intro u hu
    obtain ⟨hu',hv,_⟩ := mem_hits.mp hu
    have hc := hit_chord a.pos a.off hu
    by_cases he : u = partner p u
    · exact mem_union_right _ (mem_filter.mpr ⟨hu',he.symm⟩)
    apply mem_union_left
    rcases no_third a.pos a.even a.off ht ht' hx hy hz hf hg hxy hxz hn hu' hv hc he with
      e|e|e|e
    · simp [e]
    · simp [e]
    · rw [e] at hc
      have ee := through_unique a.off (roots_unit a.pos hx) hc.swap hf
      simp [ee]
    rw [e] at hc
    have ee := through_unique a.off (by rw [norm_neg];exact roots_unit a.pos hx) hc.swap hg
    simp [ee]
  have h := (card_le_card hs).trans ((card_union_le ..).trans
    (Nat.add_le_add_right ((card_union_le ..).trans (Nat.add_le_add card_le_two card_le_two)) _))
  rw [a.new_touch ha] at h
  exact (a.large_hits hl).not_ge h

theorem one_missing (a : Scene P A p h) (hx : x ∈ roots h) (hy : y ∈ roots h)
    (hc : Through p x y) (hn : x ≠ y) (hm : -x ∈ A) : -y ∉ A := by
  intro ht
  have hf : Through (-p) (-x) (-y) := by
    unfold Through at *
    rw [map_neg]
    linear_combination -hc
  exact hf.forbidden a.gen a.minus (a.sub hm) (a.sub ht)
    (by rw [norm_neg];exact roots_unit a.pos hx)
    (by rw [norm_neg];exact roots_unit a.pos hy) (by rw [norm_neg];exact a.off)
    (neg_inj.not.mpr hn)

end Scene

namespace Patch

theorem keep_opposite (b : Patch P A B p h) (hl : P.card < h) (g : Balanced h p B)
    (hx : x ∈ roots h) (hy : y ∈ roots h)
    (hf : Through p x y) (hne : x ≠ y) (hn : y ≠ -x) : -x ∈ B := by
  by_contra hm
  obtain ⟨z,hz,hg⟩ := g.charge _ (Moving.neg_root b.pos b.even hx) hm
  exact b.no_opposite hl hx hy (b.layer.sub hz) hf hg hne
    (fun e => hm (e.symm ▸ hz)) hn

theorem only_hole (b : Patch P A B p h) (hl : P.card < h) (g : Balanced h p B)
    (hm : -z ∈ A) (hb : B = insert z A) (hx : x ∈ roots h \ B) :
    x = partner p (-z) := by
  obtain ⟨hx,hn⟩ := mem_sdiff.mp hx
  obtain ⟨y,hy,hf⟩ := g.charge _ hx hn
  have hne : x ≠ y := fun e => hn (e.symm ▸ hy)
  have hv := b.no_axis hy hf.swap
  have hy' := b.layer.sub hy
  have hu := b.keep_opposite hl g hx hy' hf hne (fun e => hv (by rw [e,neg_neg]))
  have hw := b.keep_opposite hl g hy' hx hf.swap hne.symm hv
  rw [hb,mem_insert] at hu hw
  have hx' : -x ∈ A := by
    rcases hu with e|h
    · rw [←e,neg_neg] at hm
      exact (hn (by rw [hb];exact mem_insert_of_mem hm)).elim
    exact h
  have h := hw.resolve_right (b.one_missing hx hy' hf hne hx')
  rw [←h,neg_neg,hf.swap.partner_eq (roots_unit b.pos hy') b.off]

theorem order (b : Patch P A B p h) : h = P.card := by
  by_contra he
  have hl := lt_of_le_of_ne b.lower (Ne.symm he)
  have ha : code p ∉ roots h := fun e => he (b.old_order e)
  have g := b.new_balanced ha
  obtain ⟨z,_,hm,hb⟩ := b.add_one
  have hs : roots h \ B ⊆ {partner p (-z)} := fun _ hx =>
    mem_singleton.mpr (b.only_hole hl g hm hb hx)
  have hv := card_le_card hs
  rw [card_singleton] at hv
  have := b.holes
  omega

end Patch

theorem Scene.order (a : Scene P A p h) : h = P.card := by
  obtain ⟨_,b⟩ := a.patch
  exact b.order

theorem Scene.two (a : Scene P A p h) : (roots h \ A).card = 2 := by
  have h := a.gaps
  have := a.order
  omega

end Polar

end Directions
