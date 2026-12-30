module

public import Lift30.Background.Groups.ChainMaps

/-!
# Burnside reduction for ordinary fixed-weight bracelets
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace Turn.Brace

open scoped Classical Pointwise
open Wiring Turn Phase Turn.Shapes Turn.Petals Turn.Critical Turn.Run Turn.Rim Turn.Neck
variable {P Q S V R A B C U W T : Finset ℂ} {F L : PlaneMap}
  {x y z v w u a b c g p q α β δ : ℂ} {i j k l h n m N r t d : ℕ}
open Symmetry
theorem reflect_inj (hp : 0<N) : Set.InjOn reflection (↑(roots N)) := by
  intro x hx y hy he
  have h := congrArg (fun L : PlaneMap => L 1) he
  simpa [reflection_apply (unit_ne (roots_unit hp hx)),reflection_apply
    (unit_ne (roots_unit hp hy))] using h

theorem separated (hp : 0<N) :
    Disjoint ((roots N).image rotation) ((roots N).image reflection) := by
  refine disjoint_left.mpr ?_
  intro F hr hf
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hr
  obtain ⟨y,hy,he⟩ := mem_image.mp hf
  have h₁ := unit_ne (roots_unit hp hx)
  have h₂ := unit_ne (roots_unit hp hy)
  have h : y=x := by
    simpa [reflection_apply h₂,rotation_apply h₁] using congrArg (fun L : PlaneMap => L 1) he
  subst y
  have hv : x*(-I)=x*I := by
    simpa [reflection_apply h₁,rotation_apply h₁] using congrArg (fun L : PlaneMap => L I) he
  exact I_ne_zero (neg_eq_self.mp (mul_left_cancel₀ h₁ hv))

theorem size_group (hp : 0<N) : (group N).card=2*N := by
  rw [group,card_union_of_disjoint (separated hp),card_image_of_injOn (rotation_inj hp),
    card_image_of_injOn (reflect_inj hp),card_roots hp,two_mul]

theorem transports (hn : 5≤N) (hf : F∈group N) (S : Finset ℂ) :
    ((group N).filter (fun L : PlaneMap => (S.image F).image L=S.image F)).card=
    ((group N).filter (fun L : PlaneMap => S.image L=S.image F)).card := by
  refine card_bij' (fun G _ => F.trans G) (fun G _ => F.symm.trans G) ?_ ?_ ?_ ?_
  · intro G hg
    obtain ⟨hg,he⟩ := mem_filter.mp hg
    refine mem_filter.mpr ⟨trans hn hf hg,?_⟩
    rw [image_image] at he
    exact he
  · intro G hg
    obtain ⟨hg,he⟩ := mem_filter.mp hg
    refine mem_filter.mpr ⟨trans hn (symm hn hf) hg,?_⟩
    change (S.image F).image (G ∘ F.symm)=_
    rw [←image_image,image_affine_symm,he]
  · intro G _
    ext x
    simp
  intro G _
  ext x
  simp

def bracelets (N n : ℕ) := (powersetCard n (roots N)).image affineClass

theorem count_by_actions (hn : 5≤n) (hN : 5≤N) :
    (bracelets N n).card*(2*N)=∑ F∈group N, (Phase.fixedSets (roots N) n F).card := by
  have hp : 0<N := by omega
  rw [←size_group hp]
  refine orbits (powersetCard n (roots N)) (group N)
    (fun F : PlaneMap => fun D => D.image F) affineClass ?_ ?_
    (fun S _ _ hf => transports hN hf S)
  · intro F hf S hs
    obtain ⟨hs,hc⟩ := mem_powersetCard.mp hs
    exact mem_powersetCard.mpr ⟨(image_mono _ hs).trans (maps hp hf).subset,
      by rw [card_image_of_injective _ F.injective,hc]⟩
  intro S hs T ht
  obtain ⟨hs,hc⟩ := mem_powersetCard.mp hs
  rw [affineClass_eq_iff]
  constructor
  · rintro ⟨F,rfl⟩
    exact ⟨F,member hp hs (by omega) (mem_powersetCard.mp ht).1,rfl⟩
  rintro ⟨F,-,he⟩
  exact ⟨F,he⟩

end Turn.Brace

end Directions
