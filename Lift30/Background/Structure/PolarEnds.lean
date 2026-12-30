module

public import Lift30.Background.Structure.PolarParity

/-!
# Exact endpoint counts and the two possible axis types
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace Polar

open Chord Solo

variable {P A B : Finset ℂ} {p x y : ℂ} {h : ℕ}

def touches (h : ℕ) (p : ℂ) := (roots h).filter fun x => partner p x = x

theorem mem_touches (e : External h p) :
    x ∈ touches h p ↔ x ∈ roots h ∧ Touch p x := by
  rw [touches,mem_filter]
  constructor
  · rintro ⟨hx,he⟩
    have ht := through_partner (roots_unit e.pos hx) e.off
    rw [he] at ht
    exact ⟨hx,ht⟩
  rintro ⟨hx,ht⟩
  exact ⟨hx,Through.partner_eq ht (roots_unit e.pos hx) e.off⟩

theorem mem_side (e : External h p) (hx : x ∈ roots h) (hy : y ∈ roots h)
    (hc : Through p x y) (hne : x ≠ y) (hn : y ≠ -x) :
    x ∈ lateral h p ∨ y ∈ lateral h p := by
  rcases e.orient hx hy hne hc with h|h
  · exact Or.inl (mem_filter.mpr ⟨h,by rwa [hc.partner_eq (roots_unit e.pos hx) e.off]⟩)
  exact Or.inr (mem_filter.mpr ⟨h,by rw [hc.swap.partner_eq (roots_unit e.pos hy) e.off]
                                     exact fun ee => hn (by rw [ee,neg_neg])⟩)

theorem hits_eq (e : External h p) :
    hits h p = lateral h p ∪ (lateral h p).image (partner p) ∪ touches h p := by
  ext x
  rw [mem_hits,mem_union,mem_union]
  constructor
  · rintro ⟨hx,hy,hn⟩
    by_cases he : partner p x = x
    · exact Or.inr (mem_filter.mpr ⟨hx,he⟩)
    left
    have hc := through_partner (roots_unit e.pos hx) e.off
    rcases mem_side e hx hy hc (Ne.symm he) hn with h|h
    · exact Or.inl h
    exact Or.inr (mem_image.mpr ⟨_,h,hc.swap.partner_eq (roots_unit e.pos hy) e.off⟩)
  rintro ((hx|hx)|hx)
  · obtain ⟨hh,hn⟩ := mem_filter.mp hx
    exact ⟨(mem_heads.mp hh).1,(mem_heads.mp hh).2.2,hn⟩
  · obtain ⟨y,hy,rfl⟩ := mem_image.mp hx
    obtain ⟨hh,hn⟩ := mem_filter.mp hy
    rw [e.partner_back hh]
    exact ⟨(mem_heads.mp hh).2.2,(mem_heads.mp hh).1,fun he => hn (neg_eq_iff_eq_neg.mpr he).symm⟩
  obtain ⟨hx,he⟩ := mem_filter.mp hx
  rw [he]
  exact ⟨hx,hx,fun he => unit_ne (roots_unit e.pos hx) (neg_eq_self.mp he.symm)⟩

theorem hits_card (e : External h p) :
    (hits h p).card = 2*(lateral h p).card + (touches h p).card := by
  have h₁ {x} (hx : x ∈ lateral h p) : 1 < (x*conj p).re :=
    (mem_heads.mp (mem_filter.mp hx).1).2.1
  have h₂ {x} (hx : x ∈ (lateral h p).image (partner p)) : (x*conj p).re < 1 := by
    obtain ⟨_,hy,rfl⟩ := mem_image.mp hx
    exact e.side (mem_filter.mp hy).1
  have h₃ {x} (hx : x ∈ touches h p) : (x*conj p).re = 1 := by
    obtain ⟨hx,ht⟩ := (mem_touches e).mp hx
    exact (contact (roots_unit e.pos hx)).mp ht
  have hd : Disjoint (lateral h p) ((lateral h p).image (partner p)) :=
    disjoint_left.mpr fun _ hx hy => (h₁ hx).not_ge (h₂ hy).le
  have hd' : Disjoint (lateral h p ∪ (lateral h p).image (partner p)) (touches h p) := by
    apply disjoint_left.mpr
    intro x hx hy
    rcases mem_union.mp hx with h|h
    · exact (h₁ h).ne' (h₃ hy)
    exact (h₂ h).ne (h₃ hy)
  rw [hits_eq e,card_union_of_disjoint hd',card_union_of_disjoint hd,
    card_image_of_injOn (e.inj.mono (coe_subset.mpr (show lateral h p ⊆ heads h p from filter_subset ..))),two_mul]

namespace Scene

theorem new_side (a : Scene P A p h) (ha : code p ∉ roots h) :
    (lateral h p).card + P.card = h+1 := by
  obtain ⟨B,b⟩ := a.patch
  rw [b.side_size (b.new_balanced ha)]
  exact b.holes

theorem new_touch (a : Scene P A p h) (ha : code p ∉ roots h) :
    (touches h p).card = 1 := by
  obtain ⟨x,hx,ht⟩ := a.tangent
  apply card_eq_one.mpr
  refine ⟨x,?_⟩
  ext y
  rw [mem_touches a.external,mem_singleton]
  refine ⟨fun ⟨hy,hu⟩ => ?_,by rintro rfl;exact ⟨hx,ht⟩⟩
  by_contra hn
  apply ha
  rw [hu.code_eq ht hn a.nz]
  exact mul_mem_roots a.pos hy hx

theorem new_size (a : Scene P A p h) (ha : code p ∉ roots h) :
    (hits h p).card + 2*P.card = 2*h+3 := by
  rw [hits_card a.external,a.new_touch ha]
  have := a.new_side ha
  omega

theorem new_le (a : Scene P A p h) (ha : code p ∉ roots h) : h ≤ P.card + 6 := by
  have := bound a.pos a.nz a.off
  have := a.new_size ha
  omega

theorem old_contacts (a : Scene P A p h) (ha : code p ∈ roots h) :
    ∃ x ∈ roots h, ∃ y ∈ roots h, x ≠ y ∧ Touch p x ∧ Touch p y := by
  obtain ⟨x,hx,ht⟩ := a.tangent
  obtain ⟨hu,hn⟩ := second_contact a.nz a.off ht (roots_unit a.pos hx)
  refine ⟨_,hx,_,?_,hn,ht,hu⟩
  rw [div_eq_mul_inv]
  exact mul_mem_roots a.pos ha (inv_mem_roots a.pos hx)

theorem old_side (a : Scene P A p h) (ha : code p ∈ roots h) : lateral h p = ∅ := by
  obtain ⟨x,hx,y,hy,hn,ht,hu⟩ := a.old_contacts ha
  obtain ⟨r,c,w⟩ := Hidden.angle a.pos hx hy hn ht hu
  have hb := w.bound
  have hle := (card_le_card (show shared h p A ⊆ hits h p from
    fun _ h => without_axis a.toPair h))
  rw [hits_card a.external] at hle
  have ht : (touches h p).card ≤ 2 :=
    tangent_bound a.off (fun _ hx => roots_unit a.pos hx)
  have hi := (needed a.toPair a.even_n a.odd_k a.total).2
  have hk := w.inner_le a.gen a.full a.even
  have hm := a.many
  have ho := Nat.odd_iff.mp a.odd_k
  have hl := a.large
  rw [←card_eq_zero]
  split at hb
  · next hq => obtain ⟨_,_⟩ := hq;omega
  omega

end Scene

end Polar

end Directions
