module

public import Directions.Occupancy.TenthSupport

/-!
# Shared zeros in the reducible and irreducible cases
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace Views

open Corners Grid
open scoped Classical

variable {I : Finset ℕ} {R : ℕ → Finset Key} {q n h k j i L H T U : ℕ}
    {E F : Finset (ℕ × ℂ)} {e f : ℕ × ℂ} {l : ℂ}

variable {D : Finset ℝ} {P S O X : Finset ℂ} {z u : Coeff}
    {B : ℕ → Finset ℂ} {Q : ℕ × ℂ → Coeff} {A : ℕ × ℂ → Finset ℂ}

namespace Scene

variable {a : Scene S P D} {b : Table I R n q}

namespace Pull

open Table
variable (p : Pull a b E O Q A H)

def copies (a : Scene S P D) (I : Finset ℕ) (Q : ℕ × ℂ → Coeff) (e : ℕ × ℂ) :=
  (a.support I (Q e)).card + 12

def neighbours (F : Finset (ℕ × ℂ)) (Q : ℕ × ℂ → Coeff) (A : ℕ × ℂ → Finset ℂ) (e : ℕ × ℂ) :=
  F.filter fun f => 5 ≤ ((A e).filter fun x => eval x (Q f) = 0).card

include p

theorem neighbor (he : e ∈ E) (hs : F ⊆ E) (hf : f ∈ neighbours F Q A e) :
    (∀ x, eval x (Q f) = 0 ↔ eval x (Q e) = 0) ∨
    (¬General (locus P (Q e)) ∧ f.1 ∈ a.touch I (Q e)) := by
  obtain ⟨hf,hc⟩ := mem_filter.mp hf
  let X := (A e).filter fun x => eval x (Q f) = 0
  have ht : X ⊆ P := (filter_subset ..).trans ((p.sub _ he).trans p.set)
  have hu (x) (hx : x ∈ X) := p.zero e he x (mem_filter.mp hx).1
  have hv (x) (hx : x ∈ X) : eval x (Q f) = 0 := (mem_filter.mp hx).2
  by_cases hg : General X
  · exact Or.inl fun x => ⟨extends_zero (p.nz _ (hs hf)) hg hc hu hv,
      extends_zero (p.nz _ he) hg hc hv hu⟩
  right
  have hi := p.index (hs hf)
  refine ⟨fun h => hg (h.mono (show X ⊆ locus P (Q e) from
    fun _ hx => mem_filter.mpr ⟨ht hx,hu _ hx⟩)),mem_filter.mpr ⟨hi,?_⟩⟩
  by_contra! hn
  have h := Loose.bounded (a.sep.mono (coe_subset.mpr ht)) hu (p.nz _ (hs hf)) hv
    (a.g.gen.mono (a.tri_sub (p.rows _ hi))) (a.tri_card (p.rows _ hi)).ge (p.vertex _ (hs hf)) hn
  change 5 ≤ X.card at hc
  omega

theorem ordinary (he : e ∈ E) (hs : F ⊆ E) (hg : General (locus P (Q e))) :
    (neighbours F Q A e).card ≤ (a.support I (Q e)).card := by
  have hz (f) (hf : f ∈ neighbours F Q A e) :
      ∀ x, eval x (Q f) = 0 ↔ eval x (Q e) = 0 :=
    (p.neighbor he hs hf).resolve_right (fun h => h.1 hg)
  apply card_le_card_of_injOn Prod.fst
  · intro f hf
    have ht := hs (mem_filter.mp hf).1
    exact mem_filter.mpr ⟨p.index ht,fun _ hx => (hz _ hf _).mp (p.vertex _ ht _ hx)⟩
  intro f hf g hg' hij
  have hf' := hs (mem_filter.mp hf).1
  exact p.identify _ hf' _ (hs (mem_filter.mp hg').1) hij _ (Subset.refl _) (p.many _ hf')
    (fun x hx => (hz _ hg' _).mpr ((hz _ hf _).mp (p.zero _ hf' _ hx)))

theorem special (he : e ∈ E) (hs : F ⊆ E)
    (hf : f ∈ neighbours F Q A e) : f.1 ∈ a.touch I (Q e) := by
  rcases p.neighbor he hs hf with h|h
  · have hf' := hs (mem_filter.mp hf).1
    exact mem_filter.mpr ⟨p.index hf',_,mem_insert_self ..,
      (h _).mp (p.vertex _ hf' _ (mem_insert_self ..))⟩
  exact h.2

theorem five (hs : F ⊆ E) (he : e ∈ F) (hx : X ⊆ A e) (hc : X.card = 5) :
    (F.filter fun f => X ⊆ A f).card ≤ copies a I Q e := by
  have ht : (F.filter fun f => X ⊆ A f) ⊆ neighbours F Q A e := by
    intro f hf
    obtain ⟨hf,hf'⟩ := mem_filter.mp hf
    refine mem_filter.mpr ⟨hf,hc.ge.trans (card_le_card ?_)⟩
    exact fun x h => mem_filter.mpr ⟨hx h,p.zero _ (hs hf) _ (hf' h)⟩
  unfold copies
  by_cases hg : General (locus P (Q e))
  · exact (card_le_card ht).trans ((p.ordinary (hs he) hs hg).trans (Nat.le_add_right ..))
  apply le_trans _ ((a.touching p.rows (p.nz _ (hs he)) hg).trans (Nat.le_add_left ..))
  apply card_le_card_of_injOn Prod.fst (fun _ hf => p.special (hs he) hs (ht hf))
  intro f hf g hgd hij
  obtain ⟨hf,hf'⟩ := mem_filter.mp hf
  obtain ⟨hg',hg''⟩ := mem_filter.mp hgd
  exact p.identify _ (hs hf) _ (hs hg') hij _ hf' (by omega) (fun x h => p.zero _ (hs hg') _ (hg'' h))

end Pull

end Scene

end Views

end Directions
