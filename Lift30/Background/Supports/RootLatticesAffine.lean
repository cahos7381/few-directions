module

public import Lift30.Background.Supports.RootLatticesCount

/-!
# Allow an arbitrary origin for the translation sublattice
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace Shell

open scoped Classical Pointwise
open Pressure Pressure.Cover Multiplicative
variable {r p : ℕ} {L : AddSubgroup (Grid r)} {K : Type*} [AddCommGroup K]
  {W : Type*} [AddCommGroup W] {v : Grid r} {i j : Fin r}
def shifted (L : AddSubgroup (Grid r)) (b : Grid r) :=
  {x : Grid r | x-b∈L}

def fills (C : Set (Grid r)) :=
  C⊆(evenGrid r : Set (Grid r)) ∧ ∀ v∈evenGrid r, ∃! a, a∈C ∧ v-a∈tile r

def affineTilers (r : ℕ) := {C : Set (Grid r) | fills C ∧
  ∃ (L : AddSubgroup (Grid r)) (p : Grid r), C=shifted L p}

theorem shifted_eq {a b : Grid r} (h : a-b∈L) : shifted L a=shifted L b := by
  ext x
  change x-a∈L ↔ x-b∈L
  constructor
  · intro ha
    simpa using L.add_mem ha h
  intro hb
  simpa using L.sub_mem hb h

theorem shift_fills {b : Grid r} :
    fills (shifted L b) ↔ Tiling L ∧ b∈evenGrid r := by
  rw [tiling_iff]
  constructor
  · rintro ⟨hs,hv⟩
    have hb : b∈evenGrid r := hs (show b∈shifted L b from by
      change b-b∈L
      simp)
    refine ⟨⟨?_,?_⟩,hb⟩
    · intro a ha
      have h : a+b∈evenGrid r := hs (show a+b∈shifted L b from by
        change a+b-b∈L
        simpa)
      simpa using (evenGrid r).sub_mem h hb
    intro x hx
    obtain ⟨a,⟨ha,ht⟩,hu⟩ := hv _ ((evenGrid r).add_mem hx hb)
    refine ⟨a-b,⟨ha,by rw [sub_sub_eq_add_sub];exact ht⟩,?_⟩
    rintro c ⟨hc,hd⟩
    have he := hu (c+b) ⟨by change c+b-b∈L;simpa,by simpa⟩
    rw [←he,add_sub_cancel_right]
  rintro ⟨⟨hl,hv⟩,hb⟩
  constructor
  · intro a ha
    change a-b∈L at ha
    change a∈evenGrid r
    simpa using (evenGrid r).add_mem (hl ha) hb
  intro x hx
  obtain ⟨a,⟨ha,ht⟩,hu⟩ := hv _ ((evenGrid r).sub_mem hx hb)
  refine ⟨a+b,⟨by change a+b-b∈L;simpa,by rw [add_comm a,←sub_sub];exact ht⟩,?_⟩
  rintro c ⟨hc,hd⟩
  have he := hu (c-b) ⟨hc,by simpa⟩
  rw [←he,sub_add_cancel]

theorem shifted_le {M : AddSubgroup (Grid r)} {a b : Grid r}
    (h : shifted L a=shifted M b) : L≤M := by
  intro x hx
  have ha : a-b∈M := show a∈shifted M b from h ▸ (show a∈shifted L a by
    change a-a∈L
    simp)
  have hb : x+a-b∈M := show x+a∈shifted M b from h ▸ (show x+a∈shifted L a by
    change x+a-a∈L
    simpa)
  simpa using M.sub_mem hb ha

theorem shifted_inj : Set.InjOn (fun p : AddSubgroup (Grid r) × Grid r => shifted p.1 p.2)
    (subtiles r ×ˢ (↑(tile r) : Set (Grid r))) := by
  rintro ⟨L,a⟩ ⟨hl,ha⟩ ⟨M,b⟩ ⟨hm,hb⟩ h
  change shifted L a=shifted M b at h
  have he := le_antisymm (shifted_le h) (shifted_le h.symm)
  subst M
  have hv : a-b∈L := show a∈shifted L b from h ▸ (show a∈shifted L a by
    change a-a∈L
    simp)
  have ht : Tiling L := hl
  have hh : a∈evenGrid r := by
    cases r with
    | zero => exact (even_iff).mpr (by simp)
    | succ r => exact tile_sub (by omega) ha
  have hu := (ht.rep a hh).unique (y₁:=a) (y₂:=b) ⟨ha,by simp⟩ ⟨hb,hv⟩
  exact Prod.ext rfl hu

theorem shifted_all (hr : 0<r) : affineTilers r=
    (fun p : AddSubgroup (Grid r) × Grid r => shifted p.1 p.2) ''
      (subtiles r ×ˢ (↑(tile r) : Set (Grid r))) := by
  ext C
  constructor
  · rintro ⟨hf,L,p,rfl⟩
    obtain ⟨ht,hp⟩ := shift_fills.mp hf
    obtain ⟨b,⟨hb,hl⟩,-⟩ := ht.rep p hp
    exact ⟨(L,b),⟨ht,hb⟩,(shifted_eq hl).symm⟩
  rintro ⟨⟨L,a⟩,⟨hl,ha⟩,rfl⟩
  exact ⟨shift_fills.mpr ⟨hl,tile_sub hr ha⟩,L,a,rfl⟩

theorem affine_count (hr : 0<r) : (affineTilers r).Finite ∧
    (affineTilers r).ncard=total r*(1+2*r*(r-1)) := by
  rw [shifted_all hr]
  refine ⟨((census hr).1.prod (finite_toSet _)).image _,?_⟩
  rw [shifted_inj.ncard_image,Set.ncard_prod,(census hr).2,Set.ncard_coe_finset,
    tile_size hr]

end Shell

end Directions
