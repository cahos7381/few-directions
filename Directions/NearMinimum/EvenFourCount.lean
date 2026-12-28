module

public import Directions.NearMinimum.RimDivisors
public import Directions.NearMinimum.EvenFourModel

/-!
# Counting all affine classes at the even boundary

A finite partition by the geometry of the interior point adds two
noncentred classes to a divisor sum with one exceptional term removed.
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

open EvenRim

variable {n : ℕ}

def centredClasses (n : ℕ) : Set (Set (Finset ℂ)) :=
  {C | ∃ (P : Finset ℂ) (z : ℂ), P.card = n ∧ General P ∧ SingleInterior P z ∧
    CentredEllipse P z ∧ (lines P).card+4 = 2*n ∧ affineClass P = C}

theorem classes_disjoint (n : ℕ) : Disjoint (centredClasses n) (offClasses n) := by
  refine Set.disjoint_left.mpr ?_
  rintro _ ⟨P,p,_,_,hi,hc,_,rfl⟩ ⟨Q,q,_,_,hi',hn,_,he⟩
  obtain ⟨F,hF⟩ := affineClass_eq_iff.mp he
  have hv := hi'.image_affine F
  rw [hF] at hv
  have h0 : F q = p := by
    by_contra h
    exact hv.not_vertex (hi.vertex hv.1 h)
  rw [← h0,← hF] at hc
  exact hn (by simpa using hc.image F.symm)

theorem classes_union (hn : 2 ≤ n) :
    shapes n (2*n-4) = centredClasses n ∪ offClasses n := by
  ext C
  constructor
  · rintro ⟨P,p,hc,hg,hi,hm,rfl⟩
    by_cases he : CentredEllipse P p
    · exact Or.inl ⟨P,p,hc,hg,hi,he,by omega,rfl⟩
    exact Or.inr ⟨P,p,hc,hg,hi,he,by omega,rfl⟩
  rintro (⟨P,p,hc,hg,hi,_,hm,rfl⟩|⟨P,p,hc,hg,hi,_,hm,rfl⟩) <;>
    exact ⟨P,p,hc,hg,hi,by omega,rfl⟩

theorem centred_even_shapes (hn : 148 ≤ n) (he : Even n) :
    centredClasses n = families (n-1) (admissible (n-1)) := by
  have ho : Odd (n-1) := by rw [Nat.even_iff] at he;rw [Nat.odd_iff];omega
  ext C
  constructor
  · rintro ⟨P,p,rfl,hg,hi,hc,hm,rfl⟩
    obtain ⟨F,d,f,_,hd,hne,hf,hs⟩ := centred_four_even hn he hg hi hc hm
    exact ⟨d,mem_erase.mpr ⟨hne,hd⟩,f,hf.normal (step ho hd),by rw [← hs,affineClass_image]⟩
  rintro ⟨d,hd,f,hf,rfl⟩
  obtain ⟨hs,hg,hi,hc,hm⟩ := hf.valid ho (by omega) (mem_erase.mp hd).1
  exact ⟨_,0,hs.trans (by omega),hg,hi,hc,by omega,rfl⟩

theorem centred_even_count (hn : 148 ≤ n) (he : Even n) :
    (centredClasses n).Finite ∧ (centredClasses n).ncard + 1 = divisorSum (n-1) := by
  have ho : Odd (n-1) := by rw [Nat.even_iff] at he;rw [Nat.odd_iff];omega
  rw [centred_even_shapes hn he]
  exact model_count ho (by omega)

/-- The total number is one plus the uncorrected divisor sum.
Natural number subtraction makes the term at quotient one equal to one. -/
theorem even_four_count (hn : 60000 ≤ n) (he : Even n) :
    (shapes n (2*n-4)).Finite ∧
    (shapes n (2*n-4)).ncard = 1 +
      ∑ k ∈ (n-1).divisors.erase 1, (k.totient / 2) * 2^(((n-1)/k-3)/2) := by
  obtain ⟨h1,h2⟩ := centred_even_count (by omega) he
  obtain ⟨h3,h4⟩ := off_four_count hn
  rw [ite_eq_left he] at h4
  rw [classes_union (by omega),Set.ncard_union_eq (classes_disjoint _) h1 h3,h4]
  refine ⟨h1.union h3,?_⟩
  change (centredClasses n).ncard + 2 = 1 + divisorSum (n-1)
  omega

theorem even_prime_count (hn : 60000 ≤ n) (he : Even n) (hp : (n-1).Prime) :
    (shapes n (2*n-4)).ncard = n/2 := by
  have hp' := hp.ne_one
  rw [(even_four_count hn he).2,hp.divisors]
  simp
  rw [erase_eq_of_notMem (show (1 : ℕ) ∉ ({n-1} : Finset ℕ) by simpa using hp'.symm),
    sum_singleton,Nat.totient_prime hp,Nat.div_self hp.pos]
  norm_num
  omega

end Directions
