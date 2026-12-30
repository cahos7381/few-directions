module

public import Lift30.Background.Rigidity.ShellIsotropicCheck

/-!
# Every difference between finite centers is isotropic
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace Shell.Flow

open scoped Classical Pointwise
variable {G : Type*} [AddCommGroup G] {A B W : Finset G} {x y z a b c : G}
  {n k l p i j N r : ℕ}
variable {C : Set (Grid r)} {D : Set (Space r p)}
theorem probe_two : witnesses (piece 2 5) targets2 norm5 recover := by
  rw [stencil_two]
  unfold witnesses
  decide +kernel

theorem probe_four : witnesses (piece 4 5) targets4 norm5 recover := by
  rw [stencil_four,offsets_eq,probes_eq]
  intro w hw t ht
  obtain ⟨i,-,rfl⟩ := mem_image.mp hw
  obtain ⟨j,-,rfl⟩ := mem_image.mp ht
  rcases check_indices i j with h|⟨hn,he⟩
  · exact Or.inl h
  exact Or.inr ⟨hn,_,mem_image_of_mem offsets (mem_univ _),
    _,mem_image_of_mem offsets (mem_univ _),he⟩

theorem zero_on_diff {D : Set (Space r 5)} (hr : r=2 ∨ r=4)
    (hc : covers D) {u v} (hu : u∈D) (hv : v∈D) :
    norm5 (u-v)=0 := by
  let X := (Set.toFinite D).toFinset
  have he : (↑X : Set _)=D := (Set.toFinite D).coe_toFinset
  have ht := hc.finite he
  have hh := hc.card he (by omega)
  rw [←he,mem_coe] at hu hv
  rcases hr with rfl|rfl
  · exact forced_form ht (show targets2.card=X.card by rw [target_size2];norm_num at hh;omega)
      probe_two hu hv
  exact forced_form ht (show targets4.card=X.card by rw [target_size4];norm_num at hh;omega)
    probe_four hu hv

theorem nonzero_offset (hr : r=2 ∨ r=4) {v} (hv : v∈piece r 5) (hn : norm5 v=0) : v=0 := by
  rcases hr with rfl|rfl
  · rw [stencil_two] at hv
    exact (show ∀ x∈stencil2, norm5 x=0 → x=0 by decide +kernel) v hv hn
  rw [stencil_four] at hv
  exact (show ∀ x∈stencil4, norm5 x=0 → x=0 by decide +kernel) v hv hn

end Shell.Flow

end Directions
