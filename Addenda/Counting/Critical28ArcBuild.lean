module

public import Addenda.Counting.Critical28FullBuild

/-!
# An arc with a prescribed first label and a free last slot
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

variable {e i l : ℕ} {o f : Bool}

theorem arc_site (hr : 0<r) (hv : ‖v‖=1) (hd : Distinct v (2*r+2)) :
    ArcTest (arc v (2*r+1)) 1 := by
  let S := arc v (2*r+1)
  have hh : half S=r+1 := by
    unfold half S
    rw [hd.card (unit_ne hv) (by omega)]
    omega
  have h₁ (n : ℕ) (hp : 0<n) : (1:ℂ)∈arc v n := mem_arc.mpr ⟨0,hp,pow_zero _⟩
  have hp := h₁ (2*r+1) (by omega)
  have he : v∈S/S := mem_div.mpr ⟨v,mem_arc.mpr ⟨1,by omega,pow_one _⟩,_,hp,div_one _⟩
  refine ⟨1,(mem_lift (by decide : 0<2)).mpr (by rw [one_pow];exact hp),v,he,1,
    (mem_lift (by decide : 0<2)).mpr (mem_singleton.mpr (one_pow _)),?_⟩
  change Distinct v (2*half S) ∧ S=shift (1^2) (arc v (2*half S-1)) ∧
    Alone (shift 1 (arc v (half S))) 1
  rw [hh,show 2*(r+1)=2*r+2 by omega,show 2*r+2-1=2*r+1 by omega,
    one_pow,shift_one,shift_one]
  refine ⟨hd,rfl,h₁ _ (by omega),?_⟩
  intro x hx y hy hq
  obtain ⟨i,hi,rfl⟩ := mem_arc.mp hx
  obtain ⟨j,hj,rfl⟩ := mem_arc.mp hy
  rw [←pow_add,mul_one] at hq
  by_cases hi' : i=0
  · rw [hi',pow_zero]
  exact (hd _ (by omega) (by omega) hq).elim

theorem leading_gap (hd : Distinct v (k+1)) (hv : v≠0) :
    v⁻¹∉arc v k := by
  intro hq
  obtain ⟨i,hi,he⟩ := mem_arc.mp hq
  apply hd (i+1) (by omega) (by omega)
  rw [pow_succ,he,inv_mul_cancel₀ hv]

theorem choose_step (hh : 0<h) (hr : 0<r) (hd : h∣n) (hs : n=0 ∨ (2*r+1)*h<n) :
    ∃ v:ℂ, ‖v‖=1 ∧ Distinct v (2*r+2) ∧ v^(n/h)=1 ∧
       (0<n → ∃ g:ℂ, IsPrimitiveRoot g n ∧ g^h=v⁻¹) := by
  by_cases hn : n=0
  · have ht := Apex.edge_root (show 0<2*r+2 by omega)
    exact ⟨_,ht.norm'_eq_one (by omega),fun _ hi hj =>
      ht.pow_ne_one_of_pos_of_lt (by omega) hj,by rw [hn,Nat.zero_div,pow_zero],by omega⟩
  have ht := Apex.edge_root (show 0<n by omega)
  have he := ht.pow_of_dvd (by omega : h≠0) hd
  have hl : 2*r+1<n/h := by
    have := hs.resolve_left hn
    rw [mul_comm _ h] at this
    exact Nat.lt_of_mul_lt_mul_left (by rwa [Nat.mul_div_cancel' hd] : h*(2*r+1)<h*(n/h))
  exact ⟨_,he.norm'_eq_one (by omega),fun _ hi hj =>
    he.pow_ne_one_of_pos_of_lt (by omega) (by omega),he.pow_eq_one,
    fun _ => ⟨_,ht.inv,inv_pow ..⟩⟩


end Critical

end Bands
end Directions
