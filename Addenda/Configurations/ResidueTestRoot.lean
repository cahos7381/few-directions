module

public import Addenda.Configurations.ResidueTestFinite

/-!
# Reading the regular polygon by integer residues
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

def vertex (N x : ℕ) := Copy.point ((x:ℝ)/N)

theorem angle_mem (hi : i<N) : (i:ℝ)/N ∈ Set.Ico (0:ℝ) 1 := by
  have hn : 0<(N:ℝ) := by exact_mod_cast Nat.zero_lt_of_lt hi
  exact ⟨by positivity,(div_lt_one hn).mpr (by exact_mod_cast hi)⟩

theorem reduce (hN : 0<N) (i : ℕ) :
    Int.fract ((i:ℝ)/N)=((i%N:ℕ):ℝ)/N := by
  have hn : (N:ℝ)≠0 := by exact_mod_cast hN.ne'
  have h : ((i%N:ℕ):ℝ)+(N:ℝ)*((i/N:ℕ):ℝ)=i := by exact_mod_cast Nat.mod_add_div i N
  have he : (i:ℝ)/N=((i%N:ℕ):ℝ)/N + ((i/N:ℕ):ℝ) := by
    field_simp
    linarith
  rw [he,Int.fract_add_natCast,Int.fract_eq_self.mpr (angle_mem (Nat.mod_lt i hN))]

theorem vertex_inj (hi : i<N) (hj : j<N) : vertex N i=vertex N j ↔ i=j := by
  have hn : (N:ℝ)≠0 := by exact_mod_cast (Nat.zero_lt_of_lt hi).ne'
  rw [vertex,vertex,point_iff (angle_mem hi) (angle_mem hj),div_left_inj₀ hn,Nat.cast_inj]

theorem inject (ha : A⊆range N) : Set.InjOn (vertex N) ↑A :=
  fun _ hi _ hj he => (vertex_inj (mem_range.mp (ha hi)) (mem_range.mp (ha hj))).mp he

theorem vertex_zero (N : ℕ) : vertex N 0=1 := by simp [vertex,point_zero]

theorem vertex_mod (hN : 0<N) (i : ℕ) : vertex N (i%N)=vertex N i := by
  rw [vertex,vertex,←reduce hN,point_fract]

theorem vertex_add (hN : 0<N) (i j : ℕ) :
    vertex N ((i+j)%N)=vertex N i*vertex N j := by
  rw [vertex_mod hN,vertex,vertex,vertex,Nat.cast_add,add_div,point_add]

theorem vertex_pow (hN : 0<N) (i j : ℕ) : vertex N i ^ j=1 ↔ (j*i)%N=0 := by
  rw [←vertex_inj (Nat.mod_lt (j*i) hN) hN,vertex_zero,vertex_mod hN,vertex,vertex,point_pow,
    Nat.cast_mul,mul_div_assoc]

theorem contained (hN : 0<N) (A : Finset ℕ) : A.image (vertex N)⊆roots N := by
  intro x hx
  obtain ⟨i,_,rfl⟩ := mem_image.mp hx
  rw [mem_roots hN,vertex_pow hN,Nat.mul_mod_right]

theorem all_roots (hN : 0<N) : (range N).image (vertex N)=roots N := by
  apply eq_of_subset_of_card_le (contained hN _)
  rw [card_image_of_injOn (inject (Subset.refl _)),card_roots hN,card_range]

theorem enumerate_roots (hN : 0<N) (hs : S⊆roots N) :
    ∃ A⊆range N,A.image (vertex N)=S := by
  refine ⟨(range N).filter fun i => vertex N i∈S,filter_subset ..,?_⟩
  ext z
  constructor
  · intro hz
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hz
    exact (mem_filter.mp hi).2
  intro hz
  have hr := hs hz
  rw [←all_roots hN] at hr
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hr
  exact mem_image_of_mem _ (mem_filter.mpr ⟨hi,hz⟩)

end Turn.Residue

end Directions
