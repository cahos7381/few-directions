module

public import Lift30.Background.Structure.BloomSparse

/-!
# All finite cases reduce to at most two regular polygons
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace Turn.Moduli

open scoped Classical Pointwise
open Wiring Turn Phase Turn.Shapes Turn.Petals Turn.Critical Cardinal
variable {P Q S V R A B : Finset ℂ} {F L : PlaneMap}
  {x y z p q g α β : ℂ} {i j k l h n m N r : ℕ}

theorem Sparse.fit (hc : Sparse P.card) (hn : 5≤P.card)
    (hm : (lines P).card+4=2*P.card) (he : OnEllipse P) :
    FitsOrder P (lines P).card ∨ FitsOrder P ((lines P).card+2) := by
  by_cases hf : FitsOrder P (lines P).card
  · exact .inl hf
  obtain ⟨F,A,H,X,hF,h₁,f|s⟩ := dichotomy he hn hm hf
  · obtain ⟨-,hk,-,hh,hv⟩ := f.counts
    exact (no_full (N:=H.card) hc.1 ⟨_,_,hk,by omega,by rw [←hh,hm],dvd_refl _⟩).elim
  have ha : P.card=A.card := by
    rw [←card_image_of_injective P F.injective,hF,card_coords]
  have hh : 2<H.card := by
    have ht := s.gap_exact
    by_contra! hl
    have h₀ := s.small_even (by omega)
    have := Nat.odd_iff.mp (hc.odd hn)
    rw [Nat.even_iff] at h₀
    omega
  have hs := hc.single s.lower (h:=H.card) (by rw [←s.factor,s.size_full,ha]) (s.odd_factor hh)
  have ht := s.factor
  rw [hs,show 2*1-1=1 by decide,one_mul] at ht
  have hb : (lines P).card+2=H.card := by have := s.size_full;omega
  refine .inr ⟨F,?_⟩
  rw [hF,hb,←s.group.coords_eq_roots]
  exact coords_mono (s.singleton h₁ hs)

def Rigid (n m : ℕ) :=
  (m+5≤2*n ∧ ¬Low n m) ∨ (m+4=2*n ∧ Sparse n) ∨ n.choose 2 < m

theorem Rigid.fit (f : Rigid n m) (hn : 5≤n) (hp : P.card=n)
    (he : OnEllipse P) (hm : (lines P).card=m) :
    FitsOrder P m ∨ FitsOrder P (m+2) := by
  subst n m
  rcases f with ⟨hl,h₀⟩|⟨hl,hs⟩|hx
  · left
    by_contra hf
    exact h₀ ((jamison_ellipse_obstruction hn hl).mp ⟨P,rfl,he,rfl,hf⟩)
  · exact hs.fit hn hl he
  exact (hx.not_ge (lines_le_choose P)).elim

theorem Rigid.empty (f : Rigid n m) (hn : 5≤n) : outside n m=∅ := by
  apply Set.eq_empty_iff_forall_notMem.mpr
  rintro _ ⟨P,hp,he,hm,hf,-⟩
  rcases f.fit hn hp he hm with ha|hb
  · have hv : 0<m := by
      obtain ⟨L,-,-,-,hi⟩ := Wiring.Local.shear_zero P
      have ht := n_lower (P:=P.image L) ⟨he.general.image_affine L,hi⟩
        (by rw [card_image_of_injective _ L.injective];omega)
      rw [card_image_of_injective _ L.injective,card_lines,card_codes_affine,←card_lines] at ht
      omega
    exact hf _ hv ha
  exact hf _ (by omega) hb

def host (n m N : ℕ) :=
  ((powersetCard n (roots N)).filter fun S => (lines S).card=m).image affineClass

theorem mem_host (hf : FitsOrder P N) (hp : P.card=n) (hm : (lines P).card=m) :
    affineClass P∈host n m N := by
  obtain ⟨F,hF⟩ := hf
  refine mem_image.mpr ⟨P.image F,mem_filter.mpr ⟨mem_powersetCard.mpr ⟨hF,?_⟩,?_⟩,
    affineClass_image ..⟩
  · rw [card_image_of_injective _ F.injective,hp]
  rw [card_lines,card_codes_affine,←card_lines,hm]

theorem from_host {C : Set (Finset ℂ)} (hN : 0<N)
    (hc : C∈host n m N) : C∈classes n m := by
  obtain ⟨Q,hQ,rfl⟩ := mem_image.mp hc
  obtain ⟨ht,hm⟩ := mem_filter.mp hQ
  obtain ⟨hq,hc⟩ := mem_powersetCard.mp ht
  exact ⟨Q,hc,(plain_fit hq).ellipse hN,hm,rfl⟩

theorem Rigid.finite (f : Rigid n m) (hn : 5≤n) : (classes n m).Finite := by
  refine (finite_toSet (host n m m ∪ host n m (m+2))).subset ?_
  rintro _ ⟨P,hp,he,hm,rfl⟩
  exact mem_union.mpr ((f.fit hn hp he hm).imp (fun h => mem_host h hp hm)
    (fun h => mem_host h hp hm))

end Turn.Moduli

end Directions
