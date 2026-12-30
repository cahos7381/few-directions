module

public import Addenda.Counting.Critical28Finite

/-!
# Classification of the reduced quotient and of the two-point subgroup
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

def Narrow (T : Finset ℂ) (k : ℕ) : Prop := T/T⊆roots (2*k)

theorem Reduced.types (f : Reduced A) (ha : Solution A T) (hk : 2≤A.card) :
    LongRun A ∨ ∃ q, 0<q ∧ q≤2*A.card ∧ T/T⊆roots q := by
  by_cases hcl : 2≤Corona.classes A
  · exact .inl (irr_run ha f hcl)
  obtain ⟨u,hu⟩ := card_pos.mp (show 0<A.card by omega)
  have hn := unit_ne (ha.unit _ hu)
  have hi : ‖u⁻¹‖=1 := by rw [norm_inv,ha.unit _ hu,inv_one]
  rcases finite_run (ha.scale hi) (f.shifted (inv_ne_zero hn))
    (by rwa [shift_size (inv_ne_zero hn)])
    (mem_shift.mpr ⟨u,hu,inv_mul_cancel₀ hn⟩) (common_order ha.unit (by omega) hu)
    with h|⟨q,hq,hm,hs⟩
  · have hv := h.shifted (ha.unit _ hu)
    rw [shift_comp,mul_inv_cancel₀ hn,shift_one] at hv
    exact .inl hv
  rw [shift_size (inv_ne_zero hn)] at hm
  refine .inr ⟨q,hq,hm,?_⟩
  intro z hz
  obtain ⟨x,hx,y,hy,rfl⟩ := mem_div.mp hz
  exact hs (mem_div.mpr ⟨_,mem_shift.mpr ⟨_,hx,rfl⟩,_,mem_shift.mpr ⟨_,hy,rfl⟩,
    mul_div_mul_left _ _ (pow_ne_zero 2 (inv_ne_zero hn))⟩)

theorem spread (ht : UnitSet T) (hr : RigidChoice T) (hk : 2≤k)
    (hw : 2*k=T.card+1) (hn : ¬Punctured T k) (hh : 0<h)
    (hq : 0<q) (hs : proj h T / proj h T ⊆ roots q) :
    2*k<h*q := by
  have hq' := Nat.mul_pos hh hq
  have he : T/T⊆roots (h*q) := by
    intro z hz
    obtain ⟨x,hx,y,hy,rfl⟩ := mem_div.mp hz
    rw [mem_roots hq',pow_mul,div_pow]
    exact (mem_roots hq).mp (hs (div_mem_div
      (in_proj.mpr ⟨x,hx,rfl⟩) (in_proj.mpr ⟨y,hy,rfl⟩)))
  exact lt_of_le_of_ne (no_fill hk hw.symm ht hr he hq') (fun h =>
    hn (to_hole (by omega) hw.symm ht (by rwa [h])))

theorem Split.binary (s : Split A T 2 b) (ha : Solution A T) (hr : RigidChoice T)
    (hk : 2≤A.card) (hn : ¬Punctured T A.card) (f : Reduced (proj 2 A)) :
    LongRun (proj 2 A) ∨ Narrow (proj 2 T) (proj 2 A).card := by
  rcases f.types s.outer s.low.many with h|⟨q,hq,hm,hs⟩
  · exact .inl h
  have hh := spread (by rw [←ha.labels];exact ha.unit.prod ha.unit) hr hk ha.width hn
    (by decide : 0<2) hq hs
  have hn' := card_pos.mpr (in_fibre s.alone.1)
  have hc := s.size
  have hz := s.small
  right
  unfold Narrow
  rwa [show 2*(proj 2 A).card=q by omega]

theorem decomposition (ha : Solution A T) (hr : RigidChoice T)
    (hk : 2≤A.card) (hn : ¬Punctured T A.card) :
    LongRun A ∨ ∃ h, 2≤h ∧ ∃ b, Split A T h b ∧
      (h=2 → LongRun (proj h A) ∨ Narrow (proj h T) (proj h A).card) := by
  rcases first_split ha hr hk with f|⟨h,hh,f,b,s⟩
  · left
    rcases f.types ha hk with h|⟨q,hq,hm,hs⟩
    · exact h
    apply False.elim
    have ht : UnitSet T := by rw [←ha.labels]; exact ha.unit.prod ha.unit
    have := spread ht hr hk ha.width hn (by decide : 0<1) hq
      (by rw [one_proj];exact hs)
    omega
  exact .inr ⟨h,hh,b,s,fun he => by subst h;exact s.binary ha hr hk hn f⟩

end Critical

end Bands
end Directions
