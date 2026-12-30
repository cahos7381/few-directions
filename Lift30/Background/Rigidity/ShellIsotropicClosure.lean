module

public import Lift30.Background.Rigidity.ShellIsotropicZero

/-!
# Ternary closure from the parallelogram identity and exact coverage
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
def closedThree (B : Set G) := ∀ x∈B, ∀ y∈B, ∀ z∈B, x-y+z∈B

theorem quadratic_identity (x y z w : Space r 5) :
    norm5 (x-y+z-w)=norm5 (x-y)+norm5 (x-w)+norm5 (z-y)+norm5 (z-w)-
      norm5 (x-z)-norm5 (y-w) := by
  simp only [norm5,←sum_add_distrib,←sum_sub_distrib]
  apply sum_congr rfl
  intro i _
  simp only [Pi.sub_apply,Pi.add_apply]
  ring

theorem isotropic_closed {D : Set (Space r 5)} (hr : r=2 ∨ r=4) (hc : covers D) :
    closedThree D := by
  intro x hx y hy z hz
  obtain ⟨t,⟨ht,hw⟩,-⟩ := hc (x-y+z)
  have he := quadratic_identity x y z (x-y+z-reduce r 5 t)
  rw [sub_sub_cancel,zero_on_diff hr hc hx hy,zero_on_diff hr hc hx hw,
    zero_on_diff hr hc hz hy,zero_on_diff hr hc hz hw,zero_on_diff hr hc hx hz,
    zero_on_diff hr hc hy hw] at he
  have hu := nonzero_offset hr (mem_image_of_mem (reduce r 5) ht) (by simpa using he)
  rwa [hu,sub_zero] at hw

theorem pull_closed (hd : closedThree D) : closedThree (pull D) := by
  rintro x ⟨hx,hx'⟩ y ⟨hy,hy'⟩ z ⟨hz,hz'⟩
  exact ⟨(evenGrid r).add_mem ((evenGrid r).sub_mem hx hy) hz,
    by rw [map_add,map_sub];exact hd _ hx' _ hy' _ hz'⟩

theorem fills_closed (hr : 2≤r) (hc : fills C) (hd : closedThree (push (modulus r) C)) :
    closedThree C := by
  rw [←pull_push hr hc]
  exact pull_closed hd

theorem projection (hr : 2≤r) (hc : fills C) : covers (push (modulus r) C) := by
  have : NeZero (modulus r) := ⟨(modulus_prime r).ne_zero⟩
  rw [←pull_iff (by omega : 0<r) (modulus_odd r),pull_push hr hc]
  exact hc

theorem closed_shifted (hc : fills C) (hd : closedThree C) : C∈affineTilers r := by
  obtain ⟨a,⟨ha,-⟩,-⟩ := hc.2 _ ((evenGrid r).zero_mem)
  let L : AddSubgroup (Grid r) :=
    { carrier := {v | v+a∈C}
      zero_mem' := by simpa
      add_mem' := by
        intro v w hv hw
        have hh := hd _ hv a ha _ hw
        rw [add_sub_cancel_right,←add_assoc] at hh
        exact hh
      neg_mem' := by
        intro v hv
        have hh := hd a ha _ hv a ha
        change -v+a∈C
        convert hh using 1
        abel }
  refine ⟨hc,L,a,?_⟩
  ext v
  change v∈C ↔ v-a+a∈C
  rw [sub_add_cancel]

theorem five_affine (hr : r=2 ∨ r=4) (hc : fills C) : C∈affineTilers r := by
  apply closed_shifted hc
  apply fills_closed (by omega) hc
  have ht := projection (by omega) hc
  rw [modulus,ite_eq_right (by omega : r≠3)] at ht ⊢
  exact isotropic_closed hr ht

theorem five_models (hr : r=2 ∨ r=4) : solutions r=affineTilers r := by
  ext C
  exact ⟨five_affine hr,fun h => h.1⟩

end Shell.Flow

end Directions
