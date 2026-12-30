module

public import Addenda.Configurations.SpanClassDihedral

/-!
# Orbit size times the full affine automorphism count
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace Turn.Span

open scoped Classical Pointwise
open Wiring Turn Phase Shapes
variable {P Q V X A S T R : Finset ℂ} {x y z w g c s t u v d : ℂ} {a b : ℝ}
    {h n m i j k l p q r e f N H J : ℕ} {F L : PlaneMap} {M W : ℕ → ℂ}
open Real (pi)

open Turn.Margin Turn.Rim Turn.Threshold Turn.Petals

open Turn.Rise
open Turn.DoubleArc

theorem motion_fiber (hn : 5≤A.card) (hN : 0<N) (ha : A⊆roots N)
    (hs : S∈placements A N) :
    ((isometries N).filter fun F : PlaneMap => A.image F=S).card=(automorphisms A).ncard := by
  obtain ⟨ht,hc⟩ := (mem_placements hn hN ha).mp hs
  obtain ⟨F,rfl⟩ := affineClass_eq_iff.mp hc
  rw [←Set.ncard_coe_finset]
  symm
  apply Set.ncard_congr (fun G _ => G.trans F)
  · intro G hG
    change A.image G=A at hG
    have he : A.image (G.trans F)=A.image F := by
      change A.image (F ∘ G)=_
      rw [←image_image,hG]
    exact mem_filter.mpr ⟨isometry_of_image hn hN ha (by rw [he];exact ht),he⟩
  · intro L G _ _ he
    ext x
    exact F.injective (congrArg (fun T : PlaneMap => T x) he)
  intro L hL
  obtain ⟨_,hl⟩ := mem_filter.mp hL
  refine ⟨L.trans F.symm,?_,by ext x;simp⟩
  change A.image (F.symm ∘ L)=A
  rw [←image_image,hl,image_affine_symm]

theorem placement_count (hn : 5≤A.card) (hN : 0<N) (ha : A⊆roots N) :
    (placements A N).card * (automorphisms A).ncard=2*N := by
  have hh := card_eq_sum_card_image (fun F : PlaneMap => A.image F) (isometries N)
  rw [isometry_count hN] at hh
  exact (sum_const_nat (s:=placements A N) (fun S hS => motion_fiber hn hN ha hS)).symm.trans hh.symm

theorem host_count (hn : 5≤A.card) (hN : 0<N) (ha : FitsOrder A N) :
    {S : Finset ℂ | S⊆roots N ∧ affineClass A=affineClass S}.ncard *
      (automorphisms A).ncard=2*N := by
  obtain ⟨F,hF⟩ := ha
  have hh : 5≤(A.image F).card := by rwa [card_image_of_injective _ F.injective]
  have hs : {S : Finset ℂ | S⊆roots N ∧ affineClass A=affineClass S} =
      ↑(placements (A.image F) N) := by
    ext S
    rw [mem_coe,mem_placements hh hN hF,←(affineClass_eq_iff.mpr
      (show ∃ L : PlaneMap, A.image L=A.image F from ⟨F,rfl⟩))]
    rfl
  rw [hs,Set.ncard_coe_finset,transport_count F]
  exact placement_count hh hN hF

theorem class_total {U : Set (Set (Finset ℂ))} (hN : 0<N)
    (hu : ∀ C∈U,∃ A, affineClass A=C ∧ 5≤A.card ∧ FitsOrder A N ∧ (automorphisms A).ncard=k) :
    {S : Finset ℂ | S⊆roots N ∧ affineClass S∈U}.ncard*k=U.ncard*(2*N) := by
  let B := (roots N).powerset.filter fun S => affineClass S∈U
  have hb (S : Finset ℂ) : S∈B ↔ S⊆roots N ∧ affineClass S∈U := by
    unfold B;rw [mem_filter,mem_powerset]
  have he : {S : Finset ℂ | S⊆roots N ∧ affineClass S∈U}=↑B := by
    ext S
    exact (hb S).symm
  have hs : ↑(B.image affineClass)=U := by
    ext C
    rw [mem_coe,mem_image]
    constructor
    · rintro ⟨A,hA,rfl⟩
      exact ((hb _).mp hA).2
    intro hC
    obtain ⟨A,rfl,-,⟨F,hF⟩,-⟩ := hu _ hC
    have ht : affineClass (A.image F)=affineClass A := (affineClass_eq_iff.mpr ⟨_,rfl⟩).symm
    exact ⟨_,(hb _).mpr ⟨hF,by rw [ht];exact hC⟩,ht⟩
  have hh (C) (hC : C∈B.image affineClass) :
      (B.filter fun S => affineClass S=C).card*k=2*N := by
    have h' : C∈U := by rw [←hs];exact hC
    obtain ⟨A,rfl,hn,ha,hk⟩ := hu _ h'
    have eq : ↑(B.filter fun S => affineClass S=affineClass A)=
        {S : Finset ℂ | S⊆roots N ∧ affineClass A=affineClass S} := by
      ext S
      simp only [mem_coe,mem_filter,hb,Set.mem_ofPred_eq]
      exact ⟨fun h => ⟨h.1.1,h.2.symm⟩,fun h => ⟨⟨h.1,by rw [←h.2];exact h'⟩,h.2.symm⟩⟩
    rw [←Set.ncard_coe_finset,eq,←hk,host_count hn hN ha]
  rw [he,Set.ncard_coe_finset,card_eq_sum_card_image affineClass B,Finset.sum_mul,
    sum_const_nat hh,←Set.ncard_coe_finset,hs]

theorem all_subsets (hq : 3≤q) (ht : 2*e+4<2*q) (hN : 4*q+2*e<N) :
    {S : Finset ℂ | S⊆roots N ∧ trimCase S q e N}.ncard=
      (holeKeys (q+e) N).card*(2*N) := by
  have hv : ∀ C∈family q e N,∃ A, affineClass A=C ∧ 5≤A.card ∧ FitsOrder A N ∧
      (automorphisms A).ncard=1 := by
    rintro C ⟨A,hA,rfl⟩
    exact ⟨A,rfl,by rw [hA.1];omega,hA.2.2.1.fits,family_symmetry hq ht hN hA⟩
  have hs : {S : Finset ℂ | S⊆roots N ∧ affineClass S∈family q e N}=
      {S : Finset ℂ | S⊆roots N ∧ trimCase S q e N} := by
    ext S
    constructor
    · rintro ⟨hS,A,hA,he⟩
      obtain ⟨F,rfl⟩ := affineClass_eq_iff.mp he
      obtain ⟨L,w,hL,hw⟩ := (trim_shape hq ht hN).mp hA
      refine ⟨hS,(trim_shape hq ht hN).mpr ⟨F.symm.trans L,w,?_,hw⟩⟩
      change (A.image F).image (L ∘ F.symm)=_
      rw [←image_image,image_affine_symm,hL]
    rintro ⟨hS,h⟩
    exact ⟨hS,S,h,rfl⟩
  have := class_total (by omega : 0<N) hv
  rwa [hs,mul_one,family_size hq ht hN] at this

end Turn.Span

end Directions
