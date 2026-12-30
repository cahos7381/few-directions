module

public import Addenda.Counting.Critical28Forward

/-!
# Normalized witnesses with two prescribed adjacent holes
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions
namespace Bands

open scoped Classical Pointwise
open Wiring Turn Phase Turn.Petals Turn.Shapes
variable {P Q S T X Y : Finset ℂ} {F : PlaneMap} {h m n r k : ℕ}
    {x y z a b c u v t d : ℂ}

open Turn.Rim Corona
variable {L : ℕ} {G : PlaneMap}


namespace Critical

variable {A B C U V E W : Finset ℂ} {q p j : ℕ}

variable {D : Finset ℂ} {g : ℕ}

variable {e i l : ℕ} {o : Bool}

/-- At positive ambient order the constructed support lies in the
standard orbit and omits 1. An open entry also omits a generator. -/
structure Built (T : Finset ℂ) (n : ℕ) (o : Bool) (k p : ℕ) : Prop extends Entry T n o k p where
  absent : (1:ℂ)∉T
  normed : ∀ x∈T, x^n=1

theorem built (ht : UnitSet T) (hr : RigidChoice T) (hw : 2*k=T.card+1)
    (hc : (catalogue T).card=p) (hp : 0<p) (hf : (1:ℂ)∉T)
    (hn : ∀ x∈T, x^n=1)
    (hj : o=true → 2≤n ∧ ∃ v:ℂ, IsPrimitiveRoot v n ∧ v∉T) : Built T n o k p := by
  refine ⟨⟨ht,hr,hw,⟨fun _ hx _ hy => (hn _ hx).trans (hn _ hy).symm,?_⟩,hc,hp⟩,hf,hn⟩
  intro f
  obtain ⟨hh,v,hv,hv'⟩ := hj f
  refine ⟨hh,?_⟩
  intro z hz j hj' ho
  obtain ⟨x,hx,rfl⟩ := in_proj.mp hz
  rw [hn _ hx] at ho
  have hm (y : ℂ) (he : y^n=1) (hy : y∉T) : y∈missingOrbit T n 1 :=
    mem_sdiff.mpr ⟨(mem_lift (by omega : 0<n)).mpr (mem_singleton.mpr he),hy⟩
  have he := ho _ (hm v hv.pow_eq_one hv') _ (hm 1 (one_pow n) hf)
  rw [one_pow] at he
  exact le_of_not_gt (fun h => hv.pow_ne_one_of_pos_of_lt (by omega) h he)

theorem first_blank (hn : n≠1) (hc : o=true → 2<n) :
    ∃ T, Built T n o 1 2 := by
  let q := if n=0 then 2 else n
  have hq : 2≤q := by unfold q;split <;> omega
  let v := Apex.edge q
  have hv : IsPrimitiveRoot v q := Apex.edge_root (by omega)
  have hu : ‖v‖=1 := hv.norm'_eq_one (by omega)
  have ht : UnitSet {v} := fun _ hx => (mem_singleton.mp hx).symm ▸ hu
  have hr : RigidChoice {v} := fun a ha =>
    mul_right_cancel₀ (unit_ne hu) ((mem_singleton.mp (ha _ (mem_singleton_self _))).trans
      (one_mul _).symm)
  have hw : 2*1=({v} : Finset ℂ).card+1 := by simp
  refine ⟨{v},built ht hr hw ?_ (by decide) ?_ ?_ ?_⟩
  · have hs : Punctured {v} 1 := by
      apply (narrow_test ht hw).mp
      by_contra hf
      have := wide_rank ht hw hf
      omega
    rw [hs.card (by decide),word_one]
  · intro hm
    apply hv.pow_ne_one_of_pos_of_lt (l:=1) one_ne_zero (by omega)
    rw [pow_one,←mem_singleton.mp hm]
  · intro x hx
    rw [mem_singleton.mp hx]
    by_cases hh : n=0
    · rw [hh,pow_zero]
    simpa [q,hh] using hv.pow_eq_one
  intro f
  have hh := hc f
  have he : q=n := by simp [q,show n≠0 by omega]
  refine ⟨by omega,v⁻¹,he ▸ hv.inv,?_⟩
  intro hm
  apply hv.pow_ne_one_of_pos_of_lt (l:=2) (by decide) (by omega)
  rw [pow_two]
  calc
    v*v = v⁻¹*v := congrArg (·*v) (mem_singleton.mp hm).symm
    _ = 1 := inv_mul_cancel₀ (unit_ne hu)


end Critical

end Bands
end Directions
