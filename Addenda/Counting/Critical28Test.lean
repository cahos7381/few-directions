module

public import Addenda.Counting.Critical28Arc

/-!
# A finite, rooted progression test for the non-full quotient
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

def half (S : Finset ℂ) := (S.card+1)/2

/-- Try square roots of the first label and of the distinguished
label. Only ratios already present in S can be steps. -/
def ArcTest (S : Finset ℂ) (z : ℂ) : Prop :=
  ∃ a∈Phase.lift 2 S, ∃ v∈S/S, ∃ c∈Phase.lift 2 {z},
    Distinct v (2*half S) ∧ S=shift (a^2) (arc v (2*half S-1)) ∧
    Alone (shift a (arc v (half S))) c

theorem ArcTest.of_run (s : Solution A S) (f : Alone A b) (hk : 2≤A.card)
    (r : RunForm A A.card) : ArcTest S (b*b) := by
  obtain ⟨a,v,ha,hv,hd,he⟩ := r
  have ht := s.labels.symm
  conv at ht => rhs;rw [he,shift_product,arc_products (by omega)]
  obtain ⟨ha',hv'⟩ := first_terms hk (pow_ne_zero _ (unit_ne ha)) ht
  have hc : half S=A.card := by unfold half;have := s.width;omega
  refine ⟨a,(mem_lift (by decide : 0<2)).mpr ha',_,hv',b,
    (mem_lift (by decide : 0<2)).mpr (mem_singleton.mpr (pow_two _)),?_⟩
  rw [hc]
  exact ⟨hd,ht,by rwa [←he]⟩

theorem layer_not_rigid (hp : 2≤S.card) (hz : z≠0) (he : S=layer S.card z)
    (hr : RigidChoice S) : False := by
  have hh : 0<S.card := by omega
  have hs : roots S.card⊆{1} := by
    intro c hc
    apply mem_singleton.mpr
    apply hr
    intro x hx
    apply he.symm.subset
    rw [mem_layer hh hz,mul_pow,(mem_roots hh).mp hc,one_mul]
    exact (mem_layer hh hz).mp (he.subset hx)
  have := card_le_card hs
  rw [card_roots hh,card_singleton] at this
  omega

theorem ArcTest.rigid (s : ArcTest S z) (hu : UnitSet S) (ho : Odd S.card) :
    RigidChoice S := by
  obtain ⟨a,ha,v,hv,-,-,hd,he,-⟩ := s
  have ha' := unit_ne (hu.lifted (by decide : 0<2) a ha)
  have hv' := unit_ne (ratio_unit hu _ hv)
  have hv'' : 0<half S := by unfold half;obtain ⟨r,hr⟩ := ho;omega
  apply he.symm ▸ rigid_shift (pow_ne_zero 2 ha') (arc_aperiodic
    (by omega : 0<2*half S-1) hv' (fun i hi hj => hd i hi (by omega)))

theorem ArcTest.pins (s : ArcTest S (b*b)) (hu : UnitSet S) (ho : Odd S.card)
    (hp : 3≤S.card) : (pinned S b).card=1 := by
  have hr := s.rigid hu ho
  obtain ⟨a,ha,v,hv,c,hc,hd,he,hl⟩ := s
  have ha' := hu.lifted (by decide : 0<2) a ha
  have hv' := ratio_unit hu _ hv
  have hk : 0<half S := by unfold half;omega
  have f := solution_arc ha' hv' hd hk he
  have hh : S≠layer S.card (c^2) := fun h => layer_not_rigid (by omega)
    (pow_ne_zero _ (unit_ne (f.unit _ hl.1))) h hr
  have hv'' := pinned_single f hl
    ((reduced_arc (unit_ne hv') hd).shifted (unit_ne ha')) hh
  have ht := mem_singleton.mp ((mem_lift (by decide : 0<2)).mp hc)
  rw [←pow_two] at ht
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp ht with rfl|rfl
  · exact hv''
  rwa [pinned_neg hu ho] at hv''

end Critical

end Bands
end Directions
