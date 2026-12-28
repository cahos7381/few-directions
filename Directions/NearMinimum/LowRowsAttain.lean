module

public import Directions.NearMinimum.LowRowsHalves

/-!
# Six and two starts at minimum cost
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

theorem matched (hm : 4≤m) (hb : B⊆poly 3) (hb' : B⊆poly m)
    (hf : ∀ b∈B, spin b (poly 3)=poly 3)
    (hn : 6≤n) (hl : n≤m+6) (hk : m+3≤k) : 2*B.card∈feasibleRows n k := by
  have hp : 0<m := by omega
  have hh : 0<3*m := by omega
  have h₀ : 0<3 := by decide
  have hc := card_roots h₀
  obtain ⟨z,hz,hz'⟩ := exists_mem_notMem_of_card_lt_card
    (show (poly 3).card<(poly m).card by rw [hc,card_roots hp];omega)
  have hdis : Disjoint (poly 3) (spin z (poly 3)) := by
    apply disjoint_left.mpr
    intro y hy hz₁
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hz₁
    have hq := mul_mem_roots h₀ hy (inv_mem_roots h₀ ha)
    exact hz' (by rwa [mul_inv_cancel_right₀ (unit_ne (roots_unit h₀ ha))] at hq)
  obtain ⟨u,v,_,_,_,_,_,hv⟩ := equilateral
  exact paired hh (divides hp hh (dvd_mul_left m 3) hz)
    (divides h₀ hh (dvd_mul_right 3 m)) hv.symm hc hdis hb hf
    hp (dvd_mul_left m 3) hz hb' hn hl hk

theorem attain_six (hn : 10≤n) (ht : n≤t) (hd : 3∣t) (hk : t≤k+3) :
    6∈feasibleRows n k := by
  have h₀ : 0<3 := by decide
  have hs := divides h₀ (show 0<t-6 by omega) (by omega)
  have he (a) (ha : a∈poly 3) : spin a (poly 3)=poly 3 :=
    eq_of_subset_of_card_le (spin_ok h₀ ha (Subset.refl _))
      (spin_count (unit_ne (roots_unit h₀ ha)) _).symm.le
  have hq := matched (show 4≤t-6 by omega) (Subset.refl _) hs he
    (show 6≤n by omega) (by omega) (show t-6+3≤k by omega)
  rwa [card_roots h₀] at hq

theorem attain_two (hn : 10≤n) (hk : n≤k+3) : 2∈feasibleRows n k := by
  have hb (i) (hi : 0 < i) : ({1} : Finset ℂ) ⊆ poly i :=
    singleton_subset_iff.mpr (one_mem_roots hi)
  have he (b) (hm : b∈({1} : Finset ℂ)) : spin b (poly 3)=poly 3 := by
    simp [spin,mem_singleton.mp hm]
  have hq := matched (show 4≤n-6 by omega) (hb 3 (by decide)) (hb _ (by omega)) he
    (show 6≤n by omega) (by omega) (show n-6+3≤k by omega)
  simpa using hq

theorem from_squares (hh : 6≤h) (hz : IsPrimitiveRoot z h) :
    tile (z^2) (z^4)⊆poly h ∧ (tile (z^2) (z^4)).card=3 ∧
    Disjoint (tile (z^2) (z^4)) (spin z (tile (z^2) (z^4))) := by
  have hp : 0<h := by omega
  have hm (k : ℕ) : z^k∈poly h := by
    rw [mem_roots hp,←pow_mul,mul_comm,pow_mul,hz.pow_eq_one,one_pow]
  have ht : tile (z^2) (z^4)=({z^0,z^2,z^4} : Finset ℂ) := by simp [tile]
  have he : spin z (tile (z^2) (z^4))=({z^1,z^3,z^5} : Finset ℂ) := by
    rw [ht]
    simp [spin,pow_succ',pow_zero]
  rw [he,ht]
  refine ⟨insert_subset (hm _) (insert_subset (hm _) (singleton_subset_iff.mpr (hm _))),
    card_eq_three.mpr ⟨_,_,_,?_,?_,?_,rfl⟩,?_⟩
  · exact fun he => absurd (hz.pow_inj (by omega) (by omega) he) (by decide)
  · exact fun he => absurd (hz.pow_inj (by omega) (by omega) he) (by decide)
  · exact fun he => absurd (hz.pow_inj (by omega) (by omega) he) (by decide)
  apply disjoint_left.mpr
  intro x hx hy
  simp only [mem_insert,mem_singleton] at hx hy
  rcases hx with rfl|rfl|rfl <;> rcases hy with e|e|e <;>
    exact absurd (hz.pow_inj (by omega) (by omega) e) (by decide)

end Library

end CompleteViews

end Directions
