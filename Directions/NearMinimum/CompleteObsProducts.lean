module

public import Directions.NearMinimum.CompleteObsOrbit

/-!
# Every product is produced once at the level of distinct records
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace RimRows

open Views.Spread LinearBound CompleteViews
open scoped Classical

variable {P A B X Y S : Finset ℂ} {a b : Tri} {x y z p q u v w : ℂ}
    {I J : Finset ℕ} {T : ℕ → Tri} {i j n m r h D H L N Q C k t s d g : ℕ}

def bundle (u v w : ℂ) : Color := (-w,-(u*w),-(v*w))

theorem bundle_inj (u v : ℂ) : Function.Injective (bundle u v) :=
  fun _ _ he => neg_inj.mp (congrArg Prod.fst he)

theorem read_product (hh : 0<h) (ha : a.Proper (poly h)) (hp : p ∈ poly h)
    (hn : p ∉ a.pts) (hu : a.b=u*a.a) (hv : a.c=v*a.a) :
    ink a p = bundle u v (a.a*p) := by
  obtain ⟨h₁,h₂,h₃⟩ := Tri.outside hn
  rw [ink,fan,fan,fan,bundle,code_chord (roots_unit hh ha.1) (roots_unit hh hp) h₁.symm,
    code_chord (roots_unit hh ha.2.1) (roots_unit hh hp) h₂.symm,
    code_chord (roots_unit hh ha.2.2.1) (roots_unit hh hp) h₃.symm,hu,hv,mul_assoc,mul_assoc]

namespace Rows
variable (rows : Rows h I T)
include rows

theorem product (hw : w ∈ poly h) (hu : u ∈ poly h) (hv : v ∈ poly h)
    (ht : ∀ i ∈ I, (T i).b=u*(T i).a ∧ (T i).c=v*(T i).a) :
    ∃ i ∈ I, ∃ p ∈ poly h, p ∉ (T i).pts ∧ (T i).a*p=w := by
  let R := CompleteViews.roots I T
  let V : Finset ℂ := {w,w/u,w/v}
  have hr : 7 ≤ R.card := by
    rw [show R.card=I.card from card_image_of_injOn rows.injective]
    exact rows.many
  have hs : 3 < (R.image symmetry).card := by have := pairs_card R;omega
  have hc : V.card ≤ 3 := components_le (w,w/u,w/v)
  obtain ⟨z,hz,hne⟩ := exists_mem_notMem_of_card_lt_card (hc.trans_lt hs)
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hz
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
  have ha := (rows.proper i hi).1
  have he : (T i).a * ((T i).a⁻¹*w) = w := mul_inv_cancel_left₀
    (unit_ne (roots_unit rows.pos ha)) w
  refine ⟨i,hi,_,mul_mem_roots rows.pos (inv_mem_roots rows.pos ha) hw,?_,he⟩
  intro hm
  apply hne
  simp only [Tri.pts,mem_insert,mem_singleton] at hm
  simp only [V,symmetry,mem_insert,mem_singleton]
  rcases hm with h|h|h
  · rw [h] at he
    exact Or.inl (by rw [sq];exact he)
  · rw [h,(ht _ hi).1] at he
    exact Or.inr (Or.inl ((eq_div_iff (unit_ne (roots_unit rows.pos hu))).mpr
      (by linear_combination he)))
  rw [h,(ht _ hi).2] at he
  exact Or.inr (Or.inr ((eq_div_iff (unit_ne (roots_unit rows.pos hv))).mpr
    (by linear_combination he)))

theorem initial : (colors (poly h) I T).card=h := by
  obtain ⟨u,v,hu,hv,ht⟩ := rows.orbit
  have he : colors (poly h) I T = (poly h).image (bundle u v) := by
    apply Subset.antisymm
    · intro w hw
      obtain ⟨e,he,rfl⟩ := mem_image.mp hw
      obtain ⟨hi,hp,hn⟩ := at_row.mp he
      exact mem_image.mpr ⟨_,mul_mem_roots rows.pos (rows.proper _ hi).1 hp,
        (read_product rows.pos (rows.proper _ hi) hp hn (ht _ hi).1 (ht _ hi).2).symm⟩
    intro w hw
    obtain ⟨w,hw₁,rfl⟩ := mem_image.mp hw
    obtain ⟨i,hi,p,hp,hn,rfl⟩ := rows.product hw₁ hu hv ht
    rw [← read_product rows.pos (rows.proper _ hi) hp hn (ht _ hi).1 (ht _ hi).2]
    exact in_colors hi hp hn
  rw [he,card_image_of_injective _ (bundle_inj ..),poly,card_roots rows.pos]

end Rows

end RimRows

end Directions
