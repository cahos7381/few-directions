module

public import Addenda.Configurations.ResidueTestRoot

/-!
# Integer sum labels and the precise endpoint sets of their chords
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace Turn.Residue

open Wiring Turn Phase Shapes Turn.Copy
variable {A B C : Finset ℕ} {P S T : Finset ℂ} {x y z : ℂ}
    {u n m i j k l N J s t b : ℕ} {F : PlaneMap}


open scoped Classical

theorem unit_image (N : ℕ) (A : Finset ℕ) : UnitSet (A.image (vertex N)) := by
  intro z hz
  obtain ⟨i,_,rfl⟩ := mem_image.mp hz
  exact point_unit _

theorem labels_range (hN : 0<N) (A : Finset ℕ) : labels N A⊆range N :=
  fun _ hs => mem_range.mpr (label_lt hN hs)

theorem products_eq (hN : 0<N) (ha : A⊆range N) :
    products (A.image (vertex N))=(labels N A).image (vertex N) := by
  ext z
  rw [mem_products (unit_image N A),mem_image]
  constructor
  · rintro ⟨x,hx,y,hy,hne,rfl⟩
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hy
    exact ⟨_,mem_labels.mpr ⟨i,hi,j,hj,ne_of_apply_ne _ hne,rfl⟩,vertex_add hN _ _⟩
  rintro ⟨s,hs,rfl⟩
  obtain ⟨i,hi,j,hj,hn,rfl⟩ := mem_labels.mp hs
  exact ⟨_,mem_image_of_mem _ hi,_,mem_image_of_mem _ hj,
    fun h => hn (inject ha hi hj h),(vertex_add hN i j).symm⟩

theorem label_count (hN : 0<N) (ha : A⊆range N) :
    (products (A.image (vertex N))).card=(labels N A).card := by
  rw [products_eq hN ha,card_image_of_injOn (inject (labels_range hN A))]

theorem endpoint_iff (ha : A⊆range N) (hs : s<N) (hi : i∈A) :
    pairedAt (A.image (vertex N)) (vertex N s) (vertex N i) ↔
    ∃ j∈A,i≠j ∧ (i+j)%N=s := by
  have hN := Nat.zero_lt_of_lt hs
  constructor
  · rintro ⟨z,hz,hne,he⟩
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hz
    rw [←vertex_add hN] at he
    exact ⟨j,hj,ne_of_apply_ne _ hne,(vertex_inj (Nat.mod_lt _ hN) hs).mp he⟩
  rintro ⟨j,hj,hn,rfl⟩
  exact ⟨_,mem_image_of_mem _ hj,fun he => hn (inject ha hi hj he),(vertex_add hN _ _).symm⟩

theorem endpoints (ha : A⊆range N) (hs : s<N) :
    (A.image (vertex N)).filter (pairedAt (A.image (vertex N)) (vertex N s))=
      (hits N A s).image (vertex N) := by
  rw [filter_image,hits]
  congr 1
  exact filter_congr (fun _ hi => endpoint_iff ha hs hi)

theorem tally_count (ha : A⊆range N) (hs : s<N) :
    tally (A.image (vertex N)) (vertex N s)=(hits N A s).card := by
  rw [tally,endpoints ha hs,card_image_of_injOn (inject (A:=hits N A s) ((filter_subset _ A).trans ha))]

end Turn.Residue

end Directions
