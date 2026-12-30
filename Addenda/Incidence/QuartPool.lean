module

public import Addenda.Incidence.QuartComplete

/-!
# The finite fibres, taken together, have a nearly sharp upper bound
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace Trace

open Corners Trim LinearBound
open scoped Classical

namespace Quartic

open Generic Tangencies Spectrum
variable {P O A B X Y Z U : Finset ℂ} {n h k d m j : ℕ} {p q r u v w x y z t : ℂ}
variable {e f : ℂ → ℤ} {F T : Finset (Finset ℂ)} {D : Set (Finset ℂ)}

def pool (n : ℕ) : Set (Set (Finset ℂ)) :=
  {D | ∃ f, D ∈ Spectrum.classes n 4 f ∧ (Spectrum.classes n 4 f).Finite}

def standard (n : ℕ) := Spectrum.classes n 4 (target (n-2))

theorem in_menu (ht : h ∈ Icc (n-2) (n+18)) (hd : D ∈ punctured h) :
    D ∈ menu n := by
  unfold menu
  rw [mem_biUnion]
  exact ⟨h,ht,hd⟩

theorem classified (a : Hidden.Pair P A p h) (he : Even P.card)
    (hm : (lines P).card+4=2*P.card) (hn : count P 6 ∉ highLow (P.card-2)) :
    affineClass P ∈ panel (P.card-2) ∪ menu P.card := by
  rw [mem_union]
  have hc := a.card
  by_cases ha : A=roots h
  · subst A
    rw [card_roots a.pos] at hc
    left
    have hi : P.card-2=h := by omega
    rw [hi] at hn ⊢
    exact into_panel a hm hn
  have hb := budget a (by omega)
  have ht : h ∈ Icc (P.card-2) (P.card+18) := mem_Icc.mpr ⟨by omega,by omega⟩
  obtain ⟨U,B,hg⟩ := obtain_gaps a he hm
  have hl : affineClass P ∈ punctured h := by
    by_cases hp : code p ∈ roots h
    · exact hg.old ha hp
    exact hg.fresh ha hp
  exact Or.inr (in_menu (n:=P.card) ht hl)

theorem covered (hn : 55002 ≤ n) (hv : Even n) :
    pool n ⊆ ↑(panel (n-2) ∪ menu n) := by
  rintro D ⟨m,hD,hf⟩
  have hh := (direction_six_infinite hn (by decide : 3 ≤ 4)).2.mp hf
  have hu : m ∉ highLow (n-2) := fun h => hh ⟨hv,by simpa [allowed] using h⟩
  obtain ⟨P,A,rfl,hg,hm,hs,hq,hc,he,rfl,rfl⟩ := hD
  obtain ⟨F,B,p,h,a⟩ := Trace.normalize he hg hs hq hc.le hn (by omega)
  have hr := card_image_of_injective P F.injective
  have ht := classified a (by rwa [hr]) (by rwa [hr,card_lines_affine]) (by rwa [hr,count_affine])
  rwa [hr,affineClass_image] at ht

theorem upper (hn : 55002 ≤ n) (hv : Even n) :
    (pool n).Finite ∧ 4*(pool n).ncard ≤ (n-2).choose 4 + 252*((n+18)^3*2^19) := by
  have hs := covered hn hv
  have hl := Set.ncard_le_ncard hs (finite_toSet _)
  rw [Set.ncard_coe_finset] at hl
  have he : Even (n-2) := by rw [Nat.even_iff] at hv ⊢;omega
  have := hl.trans (card_union_le ..)
  have := bounded (by omega : 40 < n-2) he
  have := menu_size (by omega : 3 ≤ n)
  exact ⟨(finite_toSet _).subset hs,by omega⟩

theorem standard_mem (hn : 55002 ≤ n) :
    (standard n).Finite ∧ standard n ⊆ pool n := by
  have hl := below (by omega : 12 ≤ n-2)
  have hf : (standard n).Finite := by
    apply Spectrum.finite hn (by decide)
    simp only [allowed,ite_true,highLow,mem_insert,mem_singleton]
    exact fun h => h.2.elim (by simp [target]) hl.ne
  exact ⟨hf,fun _ ht => ⟨_,ht,hf⟩⟩

end Quartic

end Trace

end Directions
