/-
Few Directions Project. Apache-2.0.
-/
module

public import Toric31.Volume.TSBase

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.Critical

namespace ComplexGap

namespace Toric.Spike

open Label
open scoped Pointwise Topology

variable {d n m N : ℕ} {B : Finset (Grid d)} {i : Fin d}

def write (i : Fin d) (N : ℕ) (p : ℕ × Grid d) :=
  p.1 • unit i + stretch i N p.2

def pieces (i : Fin d) (N n : ℕ) :=
  ((range N) ×ˢ (n • standard d)).image (write i N)

theorem pieces_mem {x : Grid d} :
    x ∈ pieces i N n ↔ ∃ r<N, ∃ y∈n • standard d, r • unit i + stretch i N y = x := by
  simp [pieces,write,Prod.exists,←exists_and_left,and_assoc]

theorem remainder (i : Fin d) {r : ℕ} (hr : r<N) (y : Grid d) :
    (r • unit i + stretch i N y) i % (N:ℤ) = (r:ℤ) := by
  rw [Pi.add_apply,stretch_at,Int.add_mul_emod_self_left]
  simp only [Pi.smul_apply,unit,Pi.single_eq_same,nsmul_eq_mul,mul_one]
  exact Int.emod_eq_of_lt (by positivity) (by exact_mod_cast hr)

theorem pieces_card (i : Fin d) (hN : 0<N) (n : ℕ) :
    (pieces i N n).card = N * (n+d).choose d := by
  unfold pieces
  rw [card_image_of_injOn,card_product,card_range,count]
  rintro ⟨r,x⟩ h ⟨s,y⟩ h' he
  have hr := mem_range.mp (mem_product.mp h).1
  have hs := mem_range.mp (mem_product.mp h').1
  change r • unit i + stretch i N x = s • unit i + stretch i N y at he
  have hr' : (r:ℤ)=(s:ℤ) := by
    rw [←remainder i hr x,he,remainder i hs y]
  obtain rfl := Nat.cast_injective (R:=ℤ) hr'
  exact Prod.ext rfl (stretch_inj hN (add_left_cancel he))

theorem pieces_sub (hs : spike i N ⊆ B) (n : ℕ) :
    pieces i N n ⊆ (n+N) • B := by
  have hu : standard d ⊆ B := fun _ hx => hs (mem_insert_of_mem hx)
  have h0 := hu zero
  have hmap : (standard d).image (stretch i N) ⊆ B := by
    intro x hx
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hx
    rcases mem_insert.mp hy with rfl|hy
    · rwa [map_zero]
    obtain ⟨j,_,rfl⟩ := mem_image.mp hy
    by_cases he : j=i
    · subst j
      rw [same]
      exact hs (mem_insert_self ..)
    rw [other he]
    exact hu (step _)
  intro x hx
  obtain ⟨r,hr,y,hy,rfl⟩ := pieces_mem.mp hx
  rw [add_nsmul,add_comm]
  apply Finset.add_mem_add
  · exact nsmul_subset_nsmul hu h0 hr.le (nsmul_mem_nsmul (step i))
  have ht := mem_image_of_mem (stretch i N) hy
  rw [image_nsmul] at ht
  exact nsmul_subset_nsmul_left hmap ht

end Toric.Spike

end ComplexGap


end Directions.Critical
