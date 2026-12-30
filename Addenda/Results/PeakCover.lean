module

public import Addenda.Results.PeakSlots

/-!
# Every cross direction appears in the prescribed palette
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace Peak

open Third LinearBound Trim Duo Radius Conductor Chord

variable {h k n m a i j : ℕ} {x y z p q d : ℂ} {A B T U V S P Q : Finset ℂ}

theorem Pick.axis_real (a : Pick U z h k) (i : ℕ) (hi : 0 < i) :
    code (i:ℂ) ∈ palette U z h k := by
  rw [code,map_natCast,div_self (by exact_mod_cast hi.ne')]
  exact mem_union_left _ ((mem_roots a.pos).mpr (one_pow _))

theorem Pick.terminal (a : Pick U z h k) (hi : 2 ≤ i) (hl : i ≤ k+1) :
    code (z+i) ∈ palette U z h k := by
  apply mem_union_right
  apply mem_union_left
  refine mem_image.mpr ⟨(z,i),?_,rfl⟩
  rcases hl.eq_or_lt with rfl|hu
  · exact mem_insert_self ..
  have hz : z ∈ ringSet U z := ring_mem.mpr (.inr (.inr (.inr a.keep)))
  exact mem_insert_of_mem (mem_product.mpr ⟨mem_erase.mpr ⟨a.no_one,hz⟩,
    mem_Icc.mpr ⟨hi,by omega⟩⟩)

theorem Pick.special (a : Pick U z h k) (hk : 1 ≤ k) (hx : x ∈ ringSet U z) :
    code (x+(1+z)) ∈ palette U z h k := by
  rw [←add_assoc]
  rcases ring_mem.mp hx with rfl|rfl|rfl|hx
  · rw [first_code,Rat.cast_ofNat]
    exact_mod_cast a.terminal (le_refl 2) (by omega)
  · exact mem_union_left _ a.axis
  · exact mem_union_left _ a.rotated
  exact mem_union_right _ (mem_union_right _ (mem_image_of_mem _ hx))

theorem Pick.mixed (a : Pick U z h k) (hk : 1 ≤ k) (hx : x ∈ ringSet U z)
    (hp : p ∈ poles z k) : code (x+p) ∈ palette U z h k := by
  rcases pole_mem.mp hp with rfl|⟨i,h₁,h₂,rfl⟩
  · exact a.special hk hx
  by_cases he : x = 1
  · rw [he,add_comm,←Nat.cast_add_one]
    exact a.axis_real _ (by omega)
  exact mem_union_right _ (mem_union_left _ (mem_image.mpr ⟨(x,i),mem_insert_of_mem
    (mem_product.mpr ⟨mem_erase.mpr ⟨he,hx⟩,mem_Icc.mpr ⟨h₁,h₂⟩⟩),rfl⟩))

theorem Base.old (b : Base z h) : code (1+z) ∈ roots h := by
  have h₁ : 1 ∈ roots h := (mem_roots b.pos).mpr (one_pow _)
  rw [code_sum b.pos b.odd h₁ b.mem,one_mul]
  exact b.mem

theorem Pick.singular (a : Pick U z h k) (hx : x ∈ shape U z k) :
    code x ∈ palette U z h k := by
  rcases mem_union.mp hx with hx|hx
  · have hv := a.ring_sub hx
    rw [code_unit (roots_unit a.pos hv),pow_two]
    exact mem_union_left _ (mul_mem_roots a.pos hv hv)
  rcases pole_mem.mp hx with rfl|⟨i,hi,_,rfl⟩
  · exact mem_union_left _ a.old
  exact a.axis_real i (by omega)

theorem Pick.add_poles (a : Pick U z h k) (hp : p ∈ poles z k) (hq : q ∈ poles z k) :
    code (p+q) ∈ palette U z h k := by
  rcases pole_mem.mp hp with rfl|⟨i,hi,hi',rfl⟩ <;>
    rcases pole_mem.mp hq with rfl|⟨j,hj,hj',rfl⟩
  · have he : code (1+z+(1+z)) = code (1+z) := by
      rw [←two_mul,code,code,map_mul,map_ofNat,mul_div_mul_left _ _ two_ne_zero]
    rw [he]
    exact mem_union_left _ a.old
  · have ht := a.terminal (i := j+1) (by omega) (by omega)
    rw [show 1+z+j = z+((j+1:ℕ):ℂ) by push_cast;ring]
    exact ht
  · rw [show (i:ℂ)+(1+z) = z+((i+1:ℕ):ℂ) by push_cast;ring]
    exact a.terminal (by omega) (by omega)
  rw [← Nat.cast_add]
  exact a.axis_real _ (by omega)

theorem Pick.cover (a : Pick U z h k) (hk : 1 ≤ k) :
    crossCodes (shape U z k) (rear (shape U z k) z) ⊆ palette U z h k := by
  intro d hd
  obtain ⟨x,hx,y,hy,_,rfl⟩ := mem_cross.mp hd
  rw [sub_eq_add_neg]
  rcases rear_mem.mp hy with hy|hy
  · rw [hy,add_zero]
    exact a.singular hx
  rcases mem_union.mp hx with hx|hx <;> rcases mem_union.mp hy.2 with he|he
  · rw [code_sum a.pos a.odd (a.ring_sub hx) (a.ring_sub he)]
    exact mem_union_left _ (mul_mem_roots a.pos (a.ring_sub hx) (a.ring_sub he))
  · exact a.mixed hk hx he
  · rw [add_comm];exact a.mixed hk he hx
  exact a.add_poles hx he

end Peak

end Directions
