module

public import Addenda.Counting.Critical28Sum

/-!
# Anchored two-element solutions and the exceptional case of order three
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

theorem two_anchor (hb : b∈A) (ht : A.card=2) : ∃ u, u≠b ∧ A={b,u} := by
  obtain ⟨u,v,hne,rfl⟩ := card_eq_two.mp ht
  rcases mem_insert.mp hb with he|he
  · subst b;exact ⟨v,hne.symm,rfl⟩
  rw [mem_singleton] at he
  subst b
  exact ⟨u,hne,by rw [pair_comm]⟩

theorem two_partner (hs : Solution A S) (hg : Solution B S)
    (he : A={b,u}) (he' : B={b,v}) (hu : u≠b) (hd : u≠v) :
    b*u=v*v := by
  have hn := unit_ne (hs.unit b (by rw [he];simp))
  have hp : b*u ∈ B*B := by
    rw [hg.labels,←hs.labels,he]
    exact mul_mem_mul (by simp) (by simp)
  rw [he',mem_mul] at hp
  obtain ⟨x,hx,y,hy,h⟩ := hp
  simp only [mem_insert,mem_singleton] at hx hy
  rcases hx with rfl|rfl <;> rcases hy with rfl|rfl
  · exact (hu (mul_left_cancel₀ hn h.symm)).elim
  · exact (hd (mul_left_cancel₀ hn h.symm)).elim
  · rw [mul_comm] at h
    exact (hd (mul_left_cancel₀ hn h.symm)).elim
  exact h.symm

theorem two_unique (hs : Solution A S) (hg : Solution B S) (ha : b∈A) (hb : b∈B)
    (hn : ¬S/S⊆roots 3) (ht : A.card=2) : A=B := by
  obtain ⟨u,hu,he⟩ := two_anchor ha ht
  obtain ⟨v,hv,he'⟩ := two_anchor hb (by have := hs.width;have := hg.width;omega)
  by_cases hh : u=v
  · rw [he,he',hh]
  have h₁ := two_partner hs hg he he' hu hh
  have h₂ := two_partner hg hs he' he hv (Ne.symm hh)
  have hn' := unit_ne (hs.unit _ ha)
  have hp := unit_ne (hs.unit u (by rw [he];simp))
  have hc : u^3=b^3 := by
    apply mul_left_cancel₀ hp
    linear_combination - b^2*h₁ - (b*v+u*u)*h₂
  have hq (z : ℂ) (hz : z∈S) : z^3=b^3*b^3 := by
    have aux : ∀ x∈A, x^3=b^3 := by
      rw [he];simp [hc]
    obtain ⟨x,hx,y,hy,rfl⟩ := mem_mul.mp (hs.labels.symm.subset hz)
    rw [mul_pow,aux _ hx,aux _ hy]
  apply False.elim
  apply hn
  intro z hz
  obtain ⟨x,hx,y,hy,rfl⟩ := mem_div.mp hz
  rw [mem_roots (by decide : 0<3),div_pow,hq _ hx,hq _ hy,
    div_self (mul_ne_zero (pow_ne_zero _ hn') (pow_ne_zero _ hn'))]

theorem two_proj (ht : UnitSet T) (hr : RigidChoice T) (hn : ¬Punctured T k)
    (hw : 2*k=T.card+1) (hk : 2≤k)
    (s : Split A T h b) (f : Solution A T) (hh : h=2) (hk' : k=3) :
    ((pack T h b).image (proj h)).card≤1 := by
  have hp : ¬proj h T / proj h T⊆roots 3 := fun hd => by
    have := spread ht hr hk hw hn s.low.pos (by decide : 0<3) hd
    omega
  have he := s.size
  have hm := s.small
  have hc := card_pos.mpr (in_fibre s.alone.1)
  have hf := f.width
  have ht' := s.low.many
  subst h
  have hv : (proj 2 A).card=2 := by omega
  refine card_le_one.mpr ?_
  intro X hx Y hy
  obtain ⟨a,p⟩ := projected ht f.odd _ hx
  obtain ⟨g,q⟩ := projected ht f.odd _ hy
  exact two_unique a g p.1 q.1 hp (by have := a.width;have := s.outer.width;omega)

end Critical

end Bands
end Directions
