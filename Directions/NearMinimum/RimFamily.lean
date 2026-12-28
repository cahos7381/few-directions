module

public import Directions.NearMinimum.RimParameters

/-!
# Counting the family for a fixed oriented ratio

Reflection identifies a sign choice with its simultaneous complement
on every external coset. When the quotient has order one, the set of
parameters is the singleton consisting of the empty set.
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace EvenRim

open Pentagon

variable {a k : ℕ} {d b : ℂ}

def family (a : ℕ) (d : ℂ) : Set (Set (Finset ℂ)) :=
  {C | ∃ f, Normal a d f ∧ affineClass (shape a f) = C}

def parameters (t : ℕ) (b : ℂ) := ((upper t).erase b).powerset
def member (a k : ℕ) (d : ℂ) (D : Finset ℂ) := affineClass (shape a (assign d k D))

theorem member_inj (h : Step a d k) (ha : 5 ≤ a) (hne : d ≠ exceptional a)
    (hb : (upper (a/k)).Nonempty → b ∈ upper (a/k)) :
    Set.InjOn (member a k d) ↑(parameters (a/k) b) := by
  intro D hD E hE he
  have hs := mem_powerset.mp hD
  have hr := mem_powerset.mp hE
  ext x
  by_cases ht : x ∈ upper (a/k)
  · have hx := hb ⟨_,ht⟩
    have hf := h.assigned D
    have hg := h.assigned E
    rcases (rigid h.odd ha hf hg hne he).2 with hv|hv
    · have hu := hv _ (h.lift_mem ht).1
      rw [← not_iff_not,← h.assign_lift ht D,← h.assign_lift ht E,hu]
    have hn := hf.mirror_outside h (h.lift_mem hx).1 (h.lift_mem hx).2
    have hu := (h.assign_lift hx D).mpr (fun hh => (mem_erase.mp (hs hh)).1 rfl)
    have hw := (h.assign_lift hx E).mpr (fun hh => (mem_erase.mp (hr hh)).1 rfl)
    exact (hn ((hv _ (h.lift_mem hx).1).trans (hw.trans hu.symm))).elim
  exact iff_of_false (fun hv => ht (mem_erase.mp (hs hv)).2)
    (fun hv => ht (mem_erase.mp (hr hv)).2)

theorem family_eq (h : Step a d k) (hb : (upper (a/k)).Nonempty → b ∈ upper (a/k)) :
    family a d = member a k d '' (↑(parameters (a/k) b) : Set (Finset ℂ)) := by
  ext C
  constructor
  · rintro ⟨f,hf,rfl⟩
    obtain ⟨D,hs,he⟩ := parameterize h hf hb
    exact ⟨D,mem_powerset.mpr hs,he⟩
  rintro ⟨D,_,rfl⟩
  exact ⟨_,h.assigned D,rfl⟩

def weight (t : ℕ) := 2^((t-3)/2)

theorem count_family (h : Step a d k) (ha : 5 ≤ a) (hne : d ≠ exceptional a) :
    (family a d).Finite ∧ (family a d).ncard = weight (a/k) := by
  obtain ⟨b,hb⟩ : ∃ b, (upper (a/k)).Nonempty → b ∈ upper (a/k) := by
    by_cases ht : (upper (a/k)).Nonempty
    · exact ⟨ht.choose,fun _ => ht.choose_spec⟩
    exact ⟨0,fun hv => (ht hv).elim⟩
  rw [family_eq h hb]
  refine ⟨(finite_toSet _).image _,?_⟩
  rw [(Set.ncard_image_iff (finite_toSet _)).mpr (member_inj h ha hne hb),
    Set.ncard_coe_finset,parameters,card_powerset,weight]
  congr 1
  have hs := size_upper h.odd_quotient
  by_cases ht : (upper (a/k)).Nonempty
  · rw [card_erase_of_mem (hb ht)]
    omega
  rw [not_nonempty_iff_eq_empty.mp ht,card_empty] at hs
  rw [not_nonempty_iff_eq_empty.mp ht,erase_empty,card_empty]
  omega

def admissible (a : ℕ) := (upper a).erase (exceptional a)

def families (a : ℕ) (s : Finset ℂ) : Set (Set (Finset ℂ)) :=
  {C | ∃ d ∈ s, C ∈ family a d}

def contribution (a : ℕ) (d : ℂ) := weight (a / orderOf d)

theorem family_sum (ho : Odd a) (ha : 5 ≤ a) (s : Finset ℂ) (hs : s ⊆ admissible a) :
    (families a s).Finite ∧ (families a s).ncard = ∑ d ∈ s, contribution a d := by
  induction s using Finset.induction_on with
  | empty => simp [families]
  | @insert d s hds ih =>
    obtain ⟨hde,hd⟩ := mem_erase.mp (hs (mem_insert_self ..))
    have hd' := step ho hd
    have he : families a (insert d s) = family a d ∪ families a s := by
      ext C
      simp [families,or_and_right,exists_or]
    have hj : Disjoint (family a d) (families a s) := by
      refine Set.disjoint_left.mpr ?_
      rintro _ ⟨f,hf,rfl⟩ ⟨e,he,g,hg,hC⟩
      exact hds ((rigid ho ha hf hg hde hC.symm).1.symm ▸ he)
    obtain ⟨h1,h2⟩ := count_family hd' ha hde
    obtain ⟨h3,h4⟩ := ih ((subset_insert ..).trans hs)
    rw [he,Set.ncard_union_eq hj h1 h3,h2,h4,sum_insert hds]
    exact ⟨h1.union h3,rfl⟩

theorem family_count (ho : Odd a) (ha : 5 ≤ a) :
    (families a (admissible a)).Finite ∧
    (families a (admissible a)).ncard + 1 = ∑ d ∈ upper a, contribution a d := by
  obtain ⟨hf,he⟩ := family_sum ho ha (admissible a) (Subset.refl _)
  refine ⟨hf,?_⟩
  have hs : contribution a (exceptional a) = 1 := by
    rw [contribution,special_order ho (by omega),Nat.div_self ho.pos]
    rfl
  rw [he,admissible,← sum_erase_add _ (contribution a) (special_mem ho (by omega)),hs]

end EvenRim

end Directions
