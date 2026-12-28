module

public import Directions.Conic.WireSafe

/-!
# Enough starts remain after removing large conics
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace Wiring

open scoped Classical
open Grid Corners Views Views.Spread Observers
variable {P A B V X Y : Finset ℂ} {S : Finset ℝ} {x y z t p q a b c d : ℂ}
    {n m k r i j l u v w g b₀ s e N M K : ℕ}

open Sweep
variable {T : ℕ} {U : Finset (Path P r)} {a₀ a₁ : Path P r}


def firstPair (P : Finset ℂ) (a : ℕ × ℂ) := (a.2,next P (a.1+1) a.2)
def pool (P : Finset ℂ) (r T : ℕ) :=
  (intactPairs P (34*r)).filter fun a => firstPair P a ∉ covered P T

theorem starts_inj (hr : 16≤r) :
    Set.InjOn (firstPair P) ↑(intactPairs P (34*r)) := by
  rintro ⟨s,p⟩ hs ⟨u,q⟩ hu he
  obtain ⟨e₁,e₂⟩ := Prod.mk.inj (show (p,next P (s+1) p)=(q,next P (u+1) q) from he)
  subst q
  have hp : Intact P s (34*r) p := (mem_filter.mp hs).2
  have hq : Intact P u (34*r) p := (mem_filter.mp hu).2
  have h₁ : Edge P (s+1) p (next P (s+1) p) := (hp 0 (by omega)).1.vertical (by decide : 1<6)
  have h₂ : Edge P (u+1) p (next P (u+1) p) := (hq 0 (by omega)).1.vertical (by decide : 1<6)
  rw [e₂] at h₁
  exact Prod.ext (Nat.add_right_cancel (h₁.index h₂)) rfl

theorem pool_large (hP : Regular P) (hm : (slopeSet P).card≤P.card+k)
    (hr : 16≤r) (hl : 10^6*r*(k+10)≤P.card) (ht : 36*P.card≤T^2) (hx : modest P) :
    P.card^2 ≤ 8*(pool P r T).card := by
  have hn : 18+34*r≤P.card := by nlinarith
  have h₀ := intact_card hP hm (by omega : 1≤34*r) hn
  have h₁ := large_squares hP.gen ht hx
  have h₂ := cover_square P T
  let f := fun a => firstPair P a∈covered P T
  have h₃ : ((intactPairs P (34*r)).filter f).card ≤ (covered P T).card :=
    card_le_card_of_injOn (firstPair P) (fun _ h => (mem_filter.mp h).2)
      (fun _ h _ g => starts_inj hr (mem_filter.mp h).1 (mem_filter.mp g).1)
  have h₄ : ((intactPairs P (34*r)).filter f).card+(pool P r T).card=
      (intactPairs P (34*r)).card := card_filter_add_card_filter_not f
  have h₅ := Nat.mul_le_mul_right P.card hl
  linarith only [h₀,h₁,h₂,h₃,h₄,h₅,Nat.zero_le (r*P.card*(k+10))]

theorem from_pool (hP : Regular P) (hr : 16≤r) {u : ℕ × ℂ} (hu : u∈pool P r T) :
    ∃ a : Path P r, a.p=u.2 ∧ a.X.card≤T ∧ u.1≤a.s ∧ a.s+r≤u.1+34*r := by
  obtain ⟨hu,hs⟩ := mem_filter.mp hu
  have hi : Intact P u.1 (34*r) u.2 := (mem_filter.mp hu).2
  obtain ⟨X,hx⟩ := hP.local_conic (hi 0 (by omega)).1
  have hn : X.card≤T := by
    by_contra! he
    exact hs (mem_biUnion.mpr ⟨X,in_family.mpr ⟨hx.full,he.le⟩,
      mem_product.mpr ⟨hx.root,hx.holds 0 (by decide)⟩⟩)
  obtain ⟨a,hp,hX,hl,hr'⟩ := hP.select_path hi hx hr
  exact ⟨a,hp,hX ▸ hn,hl,hr'⟩

theorem residue (U : Finset (ℕ × ℂ)) (h : 0<m) :
    ∃ V ⊆ U, U.card≤m*V.card ∧ ∀ u∈V, ∀ v∈V, u.1 ≡ v.1 [MOD m] := by
  let f (u : ℕ × ℂ) := u.1%m
  let V (i : ℕ) := U.filter fun u => f u=i
  have hh : Set.MapsTo f ↑U ↑(range m) := fun _ _ => mem_range.mpr (Nat.mod_lt _ h)
  obtain ⟨i,_,hi⟩ := (range m).exists_max_image (fun i => (V i).card) (nonempty_range_iff.mpr h.ne')
  refine ⟨V i,filter_subset ..,?_,fun _ hu _ hv =>
    (mem_filter.mp hu).2.trans (mem_filter.mp hv).2.symm⟩
  rw [card_eq_sum_card_fiberwise hh]
  simpa only [sum_const,card_range,smul_eq_mul] using sum_le_sum (s:=range m) hi

end Wiring

end Directions
