module

public import Lift30.Background.Rigidity.ShellProjectionFew

/-!
# Parallel slices give an affine plane of centers
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace Shell.Flow

open scoped Classical Pointwise
open Multiplicative
variable {G : Type*} [AddCommGroup G] {A B : Finset G} {x y z a b c : G}
  {n k l p i j N r : ℕ} {C : Set (Grid r)} {D : Set (Space r p)}
local instance prime13 : Fact (Nat.Prime 13) := ⟨by decide⟩

theorem narrow.line {g : F13 → F13} (h : narrow g) :
    ∃ d∈slopes, ∀ x, g x+d*x=g 0 := by
  apply limited.line (show limited g slopes from h)
  rw [slopes_size,ZMod.card]
  decide

theorem narrow.injective {g : F13 → F13} (h : narrow g) : Function.Injective g := by
  intro x y he
  by_contra hn
  have hh := h x y 0 hn (by simp [he])
  exact absurd hh (by decide)

theorem parallel_rows {f : F13 → F13 → F13}
    (hr : ∀ b, narrow (fun a => f a b)) (hc : ∀ a, narrow (f a)) :
    ∃ s∈slopes, ∃ t∈slopes, ∀ a b, f a b+s*a+t*b=f 0 0 := by
  obtain ⟨s,hs,he⟩ := (hr 0).line
  obtain ⟨t,ht,hh⟩ := (hc 0).line
  refine ⟨s,hs,t,ht,fun a b => ?_⟩
  obtain ⟨d,-,hd⟩ := (hc a).line
  have hv : d=t := by
    by_contra hn
    let v := (f a 0-f 0 0)/(d-t)
    have hw : v*(d-t)=f a 0-f 0 0 := div_mul_cancel₀ _ (sub_ne_zero.mpr hn)
    have hm : f a v=f 0 v := by linear_combination hd v-hh v-hw
    have ha : a=0 := (hr v).injective hm
    subst a
    have h' : d=t := by simpa using congrArg (·-f 0 1) ((hd 1).trans (hh 1).symm)
    contradiction
  rw [←hv,add_right_comm,hd,he]

theorem center_plane {D : Set Cube} (hc : covers D) :
    ∃ s∈slopes, ∃ t∈slopes, ∃ w, D={x | lin3 s t x=w} := by
  let B := (Set.toFinite D).toFinset
  have he : (↑B : Set _)=D := (Set.toFinite D).coe_toFinset
  have ht := hc.finite he
  have hv := hc.card he (by decide)
  have hb : B.card=13^2 := by norm_num at hv;omega
  obtain ⟨f,hf⟩ := graph_form ht hb
  obtain ⟨s,hs,t,hu,hg⟩ := parallel_rows (graph_row ht hb hf) (graph_col ht hb hf)
  refine ⟨s,hs,t,hu,f 0 0,?_⟩
  ext x
  rw [←he,mem_coe,hf,Set.mem_ofPred_eq,lin3_at,←hg (x 1) (x 2)]
  simp

theorem plane_list {D : Set Cube} (hc : covers D) :
    ∃ a∈rows3, ∃ u, D={x | lin3 a.1 a.2 x=u} := by
  obtain ⟨s,_,t,_,u,he⟩ := center_plane hc
  obtain ⟨w,hw⟩ := all_lin3 s t u
  let B := (Set.toFinite D).toFinset
  have hB : (↑B : Set _)=D := (Set.toFinite D).coe_toFinset
  have hv := hc.finite hB
  have hg (x : Cube) : x∈B ↔ lin3 s t x=u := by
    rw [←mem_coe,hB,he,Set.mem_ofPred_eq]
  have hi : Set.InjOn (lin3 s t) (↑base3) := by
    intro a ha b hb hh
    apply (hv.unique (u:=w) (v:=a+w-b) ha hb ((hg w).mpr hw) ?_ (by abel)).1
    rw [hg,map_sub,map_add,hh,hw]
    abel
  exact ⟨(s,t),surviving s t ((card_image_of_injOn hi).trans base3_size),u,he⟩

theorem plane_closed {D : Set Cube} (hc : covers D) : closedThree D := by
  obtain ⟨s,_,t,_,u,rfl⟩ := center_plane hc
  intro x hx y hy z hz
  change lin3 s t (x-y+z)=u
  rw [map_add,map_sub,(show lin3 s t x=u from hx),(show lin3 s t y=u from hy),
    (show lin3 s t z=u from hz),sub_self,zero_add]

end Shell.Flow

end Directions
