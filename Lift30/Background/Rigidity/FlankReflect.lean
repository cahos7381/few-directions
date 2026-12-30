module

public import Lift30.Background.Rigidity.FlankAnchor

/-!
# Reflection about the midpoint of the consecutive run
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace Turn.Flank

open scoped Classical Pointwise
open Wiring Turn Phase Turn.Shapes Turn.Petals Turn.Critical Turn.Run Turn.Rim Turn.Neck
variable {P Q S V R : Finset ℂ} {F L : PlaneMap} {A B C D : Finset ℕ}
  {g α β x y : ℂ} {a b c d e i j k l h n m N r t p q u v w : ℕ}
variable {M : ℕ}
def rev (N t b : ℕ) := N+t-1-b

theorem Layout.other (f : Layout N t b c) (ht : 3≤t) :
    Layout N t (Flank.rev N t c) (Flank.rev N t b) := by
  unfold Layout at f
  unfold Layout Flank.rev
  omega

theorem Layout.swap_sum (f : Layout N t b c) (ht : 3≤t) :
    rev N t c+rev N t b≤N ↔ N+2*t-2≤b+c := by
  unfold Layout at f
  unfold rev
  omega

theorem rev_point (ht : 3≤t) (hb : t≤b) (hn : b<N) (hg : IsPrimitiveRoot g N) :
    g^(t-1)*(g^b)⁻¹=g^(rev N t b) := by
  rw [rev,show N+t-1-b=N+(t-1)-b by omega,
    pow_sub₀ _ (hg.ne_zero (by omega)) (by omega : b≤N+(t-1)),pow_add,hg.pow_eq_one,one_mul]

theorem rev_arc (ht : 3≤t) (hp : 0<N) (hg : IsPrimitiveRoot g N) :
    shift (g^(t-1)) (arc g t)⁻¹=arc g t := by
  refine eq_of_subset_of_card_le ?_ (by
    rw [shift_size (pow_ne_zero _ (hg.ne_zero hp.ne')),card_inv])
  intro z hz
  obtain ⟨y,hy,rfl⟩ := mem_shift.mp hz
  obtain ⟨x,hx,rfl⟩ := mem_inv.mp hy
  obtain ⟨i,hi,rfl⟩ := mem_arc.mp hx
  exact mem_arc.mpr ⟨t-1-i,by omega,by rw [pow_sub₀ _ (hg.ne_zero hp.ne') (by omega)]⟩

theorem as_insert (g t b c) :
    vertices g t b c=insert (g^c) (insert (g^b) (arc g t)) := by
  rw [vertices,shape,image_insert,image_insert];rfl

theorem Layout.reflect (f : Layout N t b c) (ht : 3≤t) (hg : IsPrimitiveRoot g N) :
    shift (g^(t-1)) (vertices g t b c)⁻¹=vertices g t (rev N t c) (rev N t b) := by
  obtain ⟨hb,hc,hN⟩ := f.limits ht
  have ha := rev_arc ht (by omega) hg
  rw [shift,Finset.inv_def] at ha
  rw [as_insert,shift,Finset.inv_def,image_insert,image_insert,image_insert,image_insert,ha,
    rev_point ht (by omega) (by omega) hg,rev_point ht (by omega) (by omega) hg,
    as_insert,insert_comm]

theorem Layout.reflected_class (f : Layout N t b c) (ht : 3≤t) (hg : IsPrimitiveRoot g N) :
    affineClass (vertices g t (rev N t c) (rev N t b))=affineClass (vertices g t b c) := by
  have hp : 0<N := by have := f.lower ht;omega
  have hu : UnitSet (vertices g t b c) :=
    fun _ hx => roots_unit hp ((layout_valid ht f hg).1 hx)
  rw [←f.reflect ht hg,shift_reflect hu (pow_ne_zero _ (hg.ne_zero hp.ne')),affineClass_image]

end Turn.Flank

end Directions
