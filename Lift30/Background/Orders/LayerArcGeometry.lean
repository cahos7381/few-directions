module

public import Lift30.Background.Orders.LayerArcExact

/-!
# An intrinsic test for layered affine exceptions at equality
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace Turn.Wheel

open scoped Classical Pointwise
open Wiring Turn Phase Shapes
variable {P Q V X A S T R : Finset ℂ} {x y z w g c s t u v d α β : ℂ} {a b : ℝ}
    {h n m i j k l p q r e f N H J : ℕ} {F L : PlaneMap} {M W : ℕ → ℂ}
open Real (pi)

open Turn.Margin Turn.Rim Turn.Petals


def LayerType (P : Finset ℂ) (h : ℕ) :=
  ∃ k g, Stack g h k ∧ (k:ℝ)*angle (g^h)<2*pi ∧
    ∃ F : PlaneMap, P.image F=layers g h k

theorem Stack.record (o : Stack g h k) (he : P.image F=layers g h k) :
    P.card=k*h ∧ (lines P).card=(2*k-1)*h ∧
      OnEllipse P ∧ ¬FitsOrder P (lines P).card := by
  have hp : P.card=k*h := by rw [←card_image_of_injective P F.injective,he,o.size]
  have hm : (lines P).card=(2*k-1)*h := by rw [←card_lines_affine F P,he,o.count]
  have hn : 5≤P.card := by
    have hq := Nat.mul_le_mul o.width o.depth
    omega
  refine ⟨hp,hm,⟨F,fun _ hx => o.model.unit _ (he.subset (mem_image_of_mem _ hx))⟩,?_⟩
  rw [hm]
  have hk := o.width
  have hh := o.pos
  have hpos : 0<(2*k-1)*h := Nat.mul_pos (by omega) hh
  intro h'
  have ht := ((layers_order hn hh hk o.unit he hpos).mp h').2
  exact o.distinct (2*k-1) (by omega) (by omega)
    (by rw [←pow_mul,mul_comm];exact ht)

theorem LayerType.gives (hP : LayerType P h) :
    OnEllipse P ∧ ¬FitsOrder P (lines P).card ∧
      (lines P).card+h=2*P.card ∧ Attained P (h+h%2) := by
  obtain ⟨k,g,o,ha,F,he⟩ := hP
  obtain ⟨hp,hm,ho,hf⟩ := o.record he
  have hv : (lines P).card+h=2*P.card := by
    have := Nat.mul_le_mul_right h o.width
    rw [hm,hp,Nat.sub_mul,one_mul,mul_assoc];omega
  have he' : affineClass (layers g h k)=affineClass P := by rw [←he,affineClass_image]
  have hc : Attained (layers g h k) (h+h%2) := (o.minimum.mpr ha).1
  exact ⟨ho,hf,hv,hc.move he'⟩

theorem layer_character (hn : 5≤P.card) (hh : 6≤h) :
    (OnEllipse P ∧ ¬FitsOrder P (lines P).card ∧
      (lines P).card+h=2*P.card ∧ Attained P h) ↔
    Even h ∧ LayerType P h := by
  constructor
  · rintro ⟨he,hf,hm,ha⟩
    obtain ⟨A,F,i,hF,hx,hv⟩ := ha
    have hc : A.card=P.card := by rw [←hF,card_image_of_injective _ F.injective]
    have hl : (lines A).card=(lines P).card := by rw [←hF,card_lines_affine]
    have hs : OnEllipse A := by
      obtain ⟨L,hL⟩ := he
      exact ⟨F.trans L,fun _ hy => hL _ (hF.subset (mem_image_of_mem _ hy))⟩
    have hu : ¬FitsOrder A (lines A).card := by
      rintro ⟨L,hL⟩
      apply hf
      refine ⟨F.symm.trans L,?_⟩
      rw [←hl,←hF]
      change (A.image F).image (L ∘ F.symm)⊆_
      rw [←image_image,image_affine_symm];exact hL
    have := n_lower (P:=A) ⟨hs.general,hx⟩ (by omega)
    have hi : i+1<(lines A).card := by
      have := (show 5≤A.card by omega)
      have h' : h<A.card := by
        by_contra! hb
        have hm' : (lines A).card=A.card := by omega
        obtain ⟨b,l,r,⟨hb,hb',ht,hr,hr'⟩,-⟩ := jamison_layer_stability (by omega) hs hx (by omega) hu
        have ht' : l*b≤(lines A).card := by rw [hr];exact Nat.mul_le_mul_right _ (by omega)
        have hlb : (l+1)*b≤(lines A).card := by rw [hr];exact Nat.mul_le_mul_right _ (by omega)
        rw [add_mul,one_mul] at hlb
        omega
      unfold vacancies at hv
      obtain ⟨a,x,y,hp,-⟩ := exists_at (P:=A) (i:=i+1) (by omega)
      rw [←slope_count (P:=A) ⟨hs.general,hx⟩]
      exact hp.bound
    have ht := Petals.equality (i:=i) (by omega) hs hx (by omega) hu hi (by omega)
    rw [hv] at ht
    obtain ⟨ho,k,hk,-,L,g,hg,hd,heq⟩ := ht
    have o : Stack g h k := ⟨hg,hd,hk,by omega⟩
    have hQ : P.image (F.symm.trans L)=layers g h k := by
      rw [←hF]
      change (A.image F).image (L ∘ F.symm)=_
      rw [←image_image,image_affine_symm,heq]
    have ha' : Attained (layers g h k) h := ⟨_,L,i,heq,hx,hv⟩
    exact ⟨ho,k,g,o,(o.short (by omega : h<2*h) ha').2,_,hQ⟩
  rintro ⟨ho,hp⟩
  simpa [Nat.even_iff.mp ho] using hp.gives

end Turn.Wheel

end Directions
