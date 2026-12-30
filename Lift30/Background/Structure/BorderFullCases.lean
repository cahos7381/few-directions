module

public import Lift30.Background.Structure.BorderFullAut

/-!
# Complete list and affine counts when all polygon directions occur
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace Turn.Margin

open scoped Classical Pointwise
open Wiring Turn Phase Shapes
variable {P Q V X A S T R : Finset ℂ} {x y z w g c s t u v d : ℂ} {a b : ℝ}
    {h n m i j k l p q r e f N H J : ℕ} {F L : PlaneMap} {M W : ℕ → ℂ}
open Real (pi)


def FullPair (P : Finset ℂ) : Prop :=
  (lines P).card=2*P.card-2 ∧ FitsOrder P (2*P.card-2) ∧
    ∃ (F : PlaneMap) (i : ℕ), Set.InjOn Complex.re ↑(P.image F) ∧ vacancies (P.image F) i=2

def fullClasses (n : ℕ) : Set (Set (Finset ℂ)) :=
  {C | ∃ P, P.card=n ∧ FullPair P ∧ affineClass P=C}

theorem full_layout (hn : 5≤n) (hr : 1≤r) (ht : r+2≤n/2) :
    Short (base (2*n-2)) ((n+1)/2) (n/2) r (2*n-2) :=
  ⟨⟨by omega,by omega,by omega,by omega,by omega,base_prim (by omega)⟩,by omega,hr,ht⟩

theorem FullPair.form (h : FullPair P) (hn : 5≤P.card) :
    ∃ r, 1≤r ∧ r+2≤P.card/2 ∧ affineClass P=affineClass (twoBlocks P.card r) := by
  obtain ⟨hm,hf,F,i,hx,hv⟩ := h
  have hc := card_image_of_injective P F.injective
  have he : FitsOrder (P.image F) (2*(P.image F).card-2) := by
    rw [hc]
    obtain ⟨G,hG⟩ := hf
    exact ⟨F.symm.trans G,by simpa [image_image,Function.comp_def] using hG⟩
  have h₁ := small_gap (by omega) ⟨(he.ellipse (by omega)).general,hx⟩
    (by rw [card_lines_affine,hc,hm]) hv he
  rwa [hc,affineClass_image] at h₁

theorem full_of_shape (hn : 5≤P.card) (hr : 1≤r) (ht : r+2≤P.card/2)
    (he : affineClass P=affineClass (twoBlocks P.card r)) : FullPair P := by
  obtain ⟨F,hF⟩ := affineClass_eq_iff.mp he
  have o := full_layout hn hr ht
  have hc : products (twoBlocks P.card r)=roots (2*P.card-2) :=
    (o.cover o.full).mpr (.inl ⟨hr,ht⟩)
  obtain ⟨L,hx,hv⟩ := (o.certificate rfl).realize o.unit
  have hL : P.image (F.trans L)=(twoBlocks P.card r).image L := by rw [←hF,image_image];rfl
  exact ⟨by rw [card_lines,←card_codes_affine F P,hF,←prod_card,hc,card_roots o.positive],
    ⟨F,by rw [hF];exact o.root⟩,F.trans L,0,by rw [hL];exact hx,by rw [hL];exact hv⟩

theorem full_bij (hn : 5≤n) :
    Set.BijOn (fun r => affineClass (twoBlocks n r)) ↑(Icc 1 (n/2-2)) (fullClasses n) := by
  constructor
  · intro r hr
    have := mem_Icc.mp hr
    have o := full_layout hn (by omega : 1≤r) (by omega)
    have hc : (twoBlocks n r).card=n := o.size.trans (by omega)
    exact ⟨_,hc,full_of_shape (by omega) (by omega : 1≤r) (by omega) (by rw [hc]),rfl⟩
  constructor
  · intro r hr k hk he
    have := mem_Icc.mp hr
    have := mem_Icc.mp hk
    obtain ⟨F,hF⟩ := affineClass_eq_iff.mp he
    exact ((full_layout hn (by omega) (by omega)).rigid
      (full_layout hn (by omega) (by omega)) hF).1
  rintro C ⟨P,hp,ho,rfl⟩
  obtain ⟨r,hr,ht,he⟩ := ho.form (by omega)
  exact ⟨r,mem_Icc.mpr ⟨hr,by omega⟩,by rw [←hp];exact he.symm⟩

theorem FullPair.aut (h : FullPair P) (hn : 5≤P.card) :
    (automorphisms P).ncard=if Even P.card then 2 else 1 := by
  obtain ⟨r,hr,ht,he⟩ := h.form hn
  obtain ⟨F,hF⟩ := affineClass_eq_iff.mp he
  rw [transport_count F,hF]
  have hv : (P.card+1)/2=P.card/2 ↔ Even P.card := by rw [Nat.even_iff];omega
  simpa only [hv,twoBlocks] using (full_layout hn hr ht).aut

end Turn.Margin

end Directions
