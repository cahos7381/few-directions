module

public import Directions.NearMinimum.SharpRowsCross

/-!
# A single puncture and the period of the small class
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
namespace Board
variable {e₀ : G × G} {w₀ : Color}
open scoped Pointwise
variable {A' B' Y' X' W' S' : Finset G} {a' b' x' y' z' : G}

variable {U' V' H' M' Q' R' : Finset G} {u' v' m' q' : G}

namespace OneHole
variable (o : OneHole A' V' Q' m')
include o

theorem scarce (hl : 4≤A'.card) :
    (A'.filter (fun a => a*m' ∈ Q')).card ≤ 2 := by
  by_contra! h
  obtain ⟨x,hx,y,hy,z,hz,hxy,hxz,hyz⟩ := two_lt_card.mp h
  obtain ⟨p,hp,hp'⟩ := exists_mem_notMem_of_card_lt_card
    (show ({x,y,z} : Finset G).card<A'.card from card_le_three.trans_lt hl)
  simp only [mem_insert,mem_singleton,not_or] at hp'
  obtain ⟨hx,h₁⟩ := mem_filter.mp hx
  obtain ⟨hy,h₂⟩ := mem_filter.mp hy
  obtain ⟨hz,h₃⟩ := mem_filter.mp hz
  exact o.obstruct hx hy hz hp h₁ h₂ h₃ hxy hxz hyz (Ne.symm hp'.1) (Ne.symm hp'.2.1) (Ne.symm hp'.2.2)

theorem exactly_three (hl : 4≤A'.card) (hq : 3≤Q'.card) : Q'.card=3 := by
  have hc := o.scarce hl
  by_contra h
  have ht := fitted_card o.three (mem_singleton_self m')
    (show ({m'} : Finset G).card+3 ≤ Q'.card by rw [card_singleton];omega) o.missed
  have hh (a) (ha : a∈A') : a*m'∈Q' := by rw [mul_comm];exact ht (mem_translate ha)
  rw [filter_true_of_mem hh] at hc
  omega

theorem group_of_three (hg : IsFiniteSubgroup H') (hsq : SquareBound G) (hs : V' ⊆ H')
    (hl : 5≤A'.card) (hq : 3≤Q'.card) :
    3∣H'.card ∧ ∀ a ∈ A', Q'=translate (a*a) V' := by
  have hm := o.exactly_three (by omega) hq
  let B := A'.filter (fun a => a*m' ∉ Q')
  have hb : 3≤B.card := by
    have ht := o.scarce (by omega)
    have hh := card_filter_add_card_filter_not (s:=A') (fun a => a*m' ∈ Q')
    change _ + B.card = _ at hh
    omega
  have good (a) (h : a ∈ B) : Q'=translate (a*a) V' := by
    obtain ⟨h₁,h₂⟩ := mem_filter.mp h
    apply eq_of_subset_of_card_le
    · exact fun _ h => shifted.mpr (o.hit h₁ h (fun e => h₂ (e ▸ h)))
    rw [card_translate,o.three,hm]
  obtain ⟨x,hx⟩ := card_pos.mp (show 0<B.card by omega)
  obtain ⟨y,hy,he⟩ : ∃ y ∈ B, x*x≠y*y := by
    by_contra! hn
    have := hsq B (x*x) (fun _ h => (hn _ h).symm)
    omega
  obtain ⟨hd,hper⟩ := prime_cycle hg hs (by rw [o.three];exact Nat.prime_three) he
    ((good x hx).symm.trans (good y hy))
  refine ⟨o.three ▸ hd,?_⟩
  intro a h
  obtain ⟨q,hq',hne⟩ := exists_mem_ne (show 1<Q'.card by omega) (a*m')
  exact (good x hx).trans (touch_equal hper
    (show q ∈ translate (x*x) V' by rwa [←good x hx]) (shifted.mpr (o.hit h hq' hne)))

theorem must_six (hg : IsFiniteSubgroup H') (hsq : SquareBound G)
    (ha : A' ⊆ H') (hs : V' ⊆ H')
    (hl : 5≤A'.card) (hq : 3≤Q'.card) :
    6∣H'.card := by
  obtain ⟨hd,he⟩ := o.group_of_three hg hsq hs hl hq
  have ht := unpunctured hg hsq ha o.three hs (k:=3) (by decide) le_rfl hq
    (fun _ h => (he _ h).subset)
  simp only [ordinary,ways,slots,hd,↓reduceIte] at ht
  split at ht
  next h => rw [Nat.even_iff] at h;omega
  omega

end OneHole

end Board

end CompleteViews

end Directions
