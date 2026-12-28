module

public import Directions.NearMinimum.GapRowsJoin

/-!
# Six starts on the punctured polygon
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace CompleteViews

open Views Views.Spread Observers LinearBound CompleteViews Corners
open scoped Classical

variable {P A B X Y S E U W : Finset ℂ} {a b : Tri} {x y z p q u v : ℂ}
    {I J M : Finset ℕ} {T : ℕ → Tri} {i j n m r D H L N Q C k t s d g l : ℕ}
    {f : ℂ → Prop} {F : PlaneMap} {e e' : ℕ × ℂ}
    {R R' : Finset Color}

variable {G : Type*} [CommGroup G] {α β γ δ : G}

namespace Library
open RimRows ManyRim
variable {L₀ L₁ : Finset Tri} {h : ℕ}

variable {w : ℂ}

theorem after_erase (ha : a.Proper P) (h₁ : a.a≠z) (h₂ : a.b≠z) (h₃ : a.c≠z) :
    a.Proper (P.erase z) :=
  ⟨mem_erase.mpr ⟨h₁,ha.1⟩,mem_erase.mpr ⟨h₂,ha.2.1⟩,mem_erase.mpr ⟨h₃,ha.2.2.1⟩,ha.2.2.2⟩

theorem trimmed (hh : 3≤h) (hu : u ∈ poly h) (hw : w ∈ poly h) (z : ℂ)
    (ha : ∀ x ∈ poly h, (shapeRow u w x).Proper (poly h)) :
    ∃ X ⊆ poly h, X.card=h-3 ∧ ∀ x ∈ X, (shapeRow u w x).Proper ((poly h).erase z) := by
  have hp : 0<h := by omega
  let S : Finset ℂ := {z,z/u,z/w}
  have h₁ := card_sdiff_add_card_inter (poly h) S
  have h₂ : (poly h ∩ S).card ≤ 3 := (card_le_card inter_subset_right).trans card_le_three
  rw [card_roots hp] at h₁
  obtain ⟨X,hx,hc⟩ := exists_subset_card_eq (show h-3≤(poly h \ S).card by omega)
  refine ⟨X,hx.trans sdiff_subset,hc,?_⟩
  intro x hx'
  obtain ⟨h₃,h₄⟩ := mem_sdiff.mp (hx hx')
  simp only [S,mem_insert,mem_singleton,not_or] at h₄
  apply after_erase (ha x h₃) h₄.1
  · exact fun e => h₄.2.1 ((eq_div_iff (unit_ne (roots_unit hp hu))).mpr
      ((mul_comm x u).trans e))
  exact fun e => h₄.2.2 ((eq_div_iff (unit_ne (roots_unit hp hw))).mpr
      ((mul_comm x w).trans e))

theorem six (hh : 7≤h) (hd : 6∣h) :
    ∃ P I T, Config P I T ∧ P.card+1=h ∧ I.card=h+3 ∧ (data P I T).card+3 ≤ 2*h := by
  have hp : 0<h := by omega
  have h₀ : 0<6 := by decide
  have h₃ : 0<3 := by decide
  obtain ⟨z,hz,hz'⟩ := exists_mem_notMem_of_card_lt_card
    (show (poly 6).card<(poly h).card by rw [card_roots h₀,card_roots hp];omega)
  let P := (poly h).erase z
  have hs : P ⊆ poly h := erase_subset ..
  have hv₆ := divides h₀ hp hd
  have hv₃ := divides h₃ h₀ (by decide)
  obtain ⟨u,v,hu,hv,h₁,h₂,he,ht⟩ := equilateral
  have ha (x) (hx : x ∈ poly 6) :=
    legal hp (hv₆ (hv₃ hu)) (hv₆ (hv₃ hv)) (hv₆ hx) h₁ h₂ he
  have ha' (x) (hx : x ∈ poly 6) : (shapeRow u v x).Proper P := by
    apply after_erase (ha x hx)
    · exact ne_of_mem_of_not_mem hx hz'
    · exact ne_of_mem_of_not_mem (mul_mem_roots h₀ (hv₃ hu) hx) hz'
    exact ne_of_mem_of_not_mem (mul_mem_roots h₀ (hv₃ hv) hx) hz'
  have hc := count hp ha hs (hv₃.trans hv₆) (fun _ hx => excluded_thirds ht hx)
  rw [card_roots h₃] at hc
  obtain ⟨w,U,hU,hne,hw,hsub,hb⟩ := pick_large (by omega : 3≤h) (by omega : 1+2≤h) v
  obtain ⟨t,rfl⟩ := card_eq_one.mp hU
  obtain ⟨X,hX,hl,hX'⟩ := trimmed (by omega : 3≤h) (hsub (mem_singleton_self t))
    hw z (hb t (mem_singleton_self t))
  have hx (y) (hy : y ∈ ({t} : Finset ℂ)) :
      ∀ x ∈ X, (shapeRow y w x).Proper P := by rw [mem_singleton.mp hy];exact hX'
  obtain ⟨I,T,cfg,hi,hq⟩ := join hp hs hX hx hne ha'
  rw [card_singleton,one_mul,hl,card_roots h₀] at hi
  rw [card_singleton,one_mul] at hq
  exact ⟨P,I,T,cfg,(card_erase_add_one hz).trans (card_roots hp),by omega,by omega⟩

end Library

end CompleteViews

end Directions
