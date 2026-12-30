module

public import Lift30.Background.Groups.WeightPerfect

/-!
# Reflected points and quotient triples
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace Pressure

open scoped Classical Pointwise
open Energy Incidence
variable {G : Type*} [CommGroup G] [DecidableEq G] {A B : Finset G} {x y z : G}
  {k a b n m N u v w h t : ℕ}
variable {c d p q b' a' : G}

def paired (A : Finset G) (c : G) := A.filter fun x => c/x∈A
def single (A : Finset G) (c : G) := A \ paired A c

theorem paired_mem : x∈paired A c ↔ x∈A ∧ c/x∈A := mem_filter

theorem mate_mem : x∈endpoints A c ↔ x∈paired A c ∧ x*x≠c := by
  simp only [endpoints,mem_filter,paired_mem,mem_translate_inv,div_eq_inv_mul]
  tauto

theorem reflect_mem (hx : x∈endpoints A c) : c/x∈endpoints A c := by
  obtain ⟨ha,hn⟩ := mate_mem.mp hx
  obtain ⟨h₁,h₂⟩ := paired_mem.mp ha
  have hs : c/x≠x := fun he => hn ((div_eq_iff_eq_mul.mp he).symm)
  have h := endpoint h₂ h₁ hs
  rwa [div_mul_cancel] at h

theorem paired_card (A : Finset G) (c : G) :
    (paired A c).card=(endpoints A c).card+diag A c := by
  rw [split,s]
  simp only [paired,mem_translate_inv,div_eq_inv_mul]

theorem single_card (A : Finset G) (c : G) :
    (single A c).card+(paired A c).card=A.card := by
  exact card_sdiff_add_card_eq_card (filter_subset ..)

theorem trace (hx : x∈A) (hy : y∈A) (he : x/y=d) : x∈A∩translate d A :=
  mem_inter.mpr ⟨hx,mem_translate_iff.mpr ⟨y,hy,by rw [←he,div_mul_cancel]⟩⟩

theorem Small.force (h : Small A) (hx : x∈A∩translate d A)
    (hy : y∈A∩translate d A) (hz : z∈A∩translate d A)
    (hd : d≠1) (hn : x≠y) (he : x≠z) : y=z := by
  obtain ⟨ha,hb⟩ := mem_inter.mp hx
  obtain ⟨u,hu,ht⟩ := mem_translate_iff.mp hb
  have hf : d∈A/A := (div_eq_iff_eq_mul.mpr ht.symm : x/u=d) ▸ div_mem_div ha hu
  have hh : (A∩translate d A).card≤2 := by
    change r A d≤2
    have := h d hf hd
    omega
  by_contra hs
  exact hh.not_gt (two_lt_card.mpr ⟨x,hx,y,hy,z,hz,hn,he,hs⟩)

end Pressure

end Directions
