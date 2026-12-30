module

public import Addenda.Counting.Critical28Recursion

/-!
# The terminal primitive word length leaves an arithmetic trace in the support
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

theorem punctured_order (hp : Punctured T k) (hk : 2≤k)
    (hh : 0<h) (ho : InOrbit T h) : 2*k∣h := by
  have hm : 0<2*k := by omega
  have h₁ : 0<k := by omega
  obtain ⟨a,ha,rfl⟩ := hp
  let V := standard k
  have hs : V⊆roots (2*k) := erase_subset ..
  have hv : V.card+1=2*k := (standard_info h₁).2.2.symm
  apply (down_roots hm hh).mp
  intro z hz
  have hn := unit_ne (roots_unit hm hz)
  have hz' : shift z V⊆roots (2*k) := image_subset_iff.mpr fun _ hx => mul_mem_roots hm hz (hs hx)
  have he := intersection_lb hs hz'
  rw [card_roots hm,shift_size hn] at he
  obtain ⟨y,hy⟩ := card_pos.mp (show 0<(V∩shift z V).card by omega)
  obtain ⟨hy,hy'⟩ := mem_inter.mp hy
  obtain ⟨x,hx,rfl⟩ := mem_shift.mp hy'
  have hl := ho _ (mem_shift.mpr ⟨_,hy,rfl⟩) _ (mem_shift.mpr ⟨_,hx,rfl⟩)
  rw [mul_left_comm a,mul_pow] at hl
  exact (mem_roots hh).mpr (mul_right_cancel₀
    (pow_ne_zero _ (mul_ne_zero (unit_ne ha) (unit_ne (roots_unit hm (hs hx)))))
    (hl.trans (one_mul _).symm))

theorem full_spacing (s : Split A T h b) (f : Solution A T)
    (hn : ¬Punctured T A.card)
    (he : proj h T=layer (proj h T).card (b^2)) :
    2*(slice h A b).card<h := by
  by_contra! hv
  have ht : UnitSet T := by rw [←f.labels];exact f.unit.prod f.unit
  have hb := pow_ne_zero 2 (unit_ne (s.label f.unit))
  have hp : 0<(proj h T).card := by have := s.low.many;have := s.outer.width;omega
  have hm : 2*A.card=h*(proj h T).card := by
    have hx := s.small
    have hg : (proj h T).card=2*((proj h A).card-1)+1 := by
      have := s.outer.width
      have := s.low.many
      omega
    rw [s.size,hg]
    nlinarith
  have hh : 0<2*A.card := by rw [hm];exact Nat.mul_pos s.low.pos hp
  have hi (z : ℂ) (hz : z∈T) : z^(2*A.card)=(b^2)^(proj h T).card := by
    have hl : z^h∈proj h T := in_proj.mpr ⟨_,hz,rfl⟩
    rw [hm,pow_mul]
    exact (mem_layer hp hb).mp (he.subset hl)
  apply hn
  apply to_hole (by omega) f.width.symm ht
  intro w hw
  obtain ⟨u,hu,v,hv,rfl⟩ := mem_div.mp hw
  rw [mem_roots hh,div_pow,hi _ hu,hi _ hv,div_self (pow_ne_zero _ hb)]

/-- The exponent of two is accumulated at full quotients. If the last
primitive word has length at least two, each increase costs at least
four times that length in the rank of the original problem. -/
structure RangeData (T : Finset ℂ) (k e j : ℕ) : Prop where
  positive : 0<e
  count : (catalogue T).card=(primitiveWords e).card*2^j
  cost : if e=1 then 3*j+1≤k else (4*j+1)*e≤k
  factor : 2≤e → ∃ v:ℕ, k=(2*v+1)*e
  support : 2≤e → ∀ h, 0<h → InOrbit T h → 2*e∣h

variable {e : ℕ}

theorem binary_data (hk : 0<k) (hn : (catalogue T).card=2) : RangeData T k 1 0 :=
  ⟨by decide,by rw [hn,word_one,pow_zero,mul_one],by simp;omega,by omega,by omega⟩

theorem primitive_data (hk : 2≤k) (hs : Punctured T k) : RangeData T k k 0 :=
  ⟨by omega,by rw [pow_zero,mul_one,hs.card (by omega)],by rw [ite_eq_right (by omega : k≠1)];simp,
    fun _ => ⟨0,by simp⟩,fun _ _ hh ho => punctured_order hs hk hh ho⟩

end Critical

end Bands
end Directions
