/-
Few Directions Project. Apache-2.0.
-/
module

public import Lehmer31.Fixed.CGInactive

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.Critical

/-! Maximal integer-independent subfamilies in arbitrary abelian groups. -/

namespace ComplexGap

namespace Rank

variable {G : Type*} [AddCommGroup G] {D E : Finset G} {x : G}

def value (E : Finset G) (a : E → ℤ) : G := ∑ i : E, a i • (i:G)

theorem value_zero (E : Finset G) : value E 0 = 0 := by simp [value]

theorem value_add (E : Finset G) (a b : E → ℤ) :
    value E (a+b) = value E a + value E b := by
  simp only [value,Pi.add_apply,add_smul,sum_add_distrib]

theorem value_neg (E : Finset G) (a : E → ℤ) : value E (-a) = -value E a := by
  simp only [value,Pi.neg_apply,neg_smul,sum_neg_distrib]

theorem value_restrict (E : Finset G) (a : G → ℤ) :
    value E (fun t => a t) = ∑ i∈E, a i • i := by
  exact sum_coe_sort E (fun t => a t • t)

def Independent (E : Finset G) : Prop :=
  ∀ c : G → ℤ, (∑ i∈E, c i • i) = 0 → ∀ i∈E, c i = 0

theorem Independent.injective (h : Independent E) : Function.Injective (value E) := by
  intro a b he
  let c : G → ℤ := fun t => if ht : t∈E then a ⟨t,ht⟩ - b ⟨t,ht⟩ else 0
  have hv : (∑ t∈E, c t • t) = 0 := by
    rw [←value_restrict]
    have hu : (fun t:E => c t) = a + -b := by
      funext t
      simp [c,sub_eq_add_neg]
    rw [hu,value_add,value_neg,he,add_neg_cancel]
  funext t
  have ht := h c hv t t.property
  simpa [c,sub_eq_zero] using ht

/-- Every generator has a nonzero integer multiple in the free lattice. -/
structure Frame (D E : Finset G) : Prop where
  subset : E ⊆ D
  free : Independent E
  multiple : ∀ x∈D, ∃ m : ℕ, 0 < m ∧ ∃ a : E → ℤ, m • x = value E a

theorem multiple_mem (hx : x∈E) :
    ∃ m : ℕ, 0 < m ∧ ∃ a : E → ℤ, m • x = value E a := by
  refine ⟨1,by decide,(fun t:E => if (t:G)=x then 1 else 0),?_⟩
  rw [one_smul,value_restrict E (fun t => if t=x then 1 else 0)]
  simp [ite_smul,hx]

theorem multiple_of_dependent (h : Independent E) (hx : x∉E)
    (hn : ¬Independent (insert x E)) :
    ∃ m : ℕ, 0 < m ∧ ∃ a : E → ℤ, m • x = value E a := by
  unfold Independent at hn
  push Not at hn
  obtain ⟨a,ha,y,hy,hny⟩ := hn
  rw [sum_insert hx] at ha
  have hax : a x≠0 := by
    intro he
    rw [he,zero_smul,zero_add] at ha
    rcases mem_insert.mp hy with rfl|hy
    · exact hny he
    exact hny (h a ha y hy)
  let b : E → ℤ := fun t => a t
  rw [←value_restrict E a] at ha
  change a x • x + value E b = 0 at ha
  refine ⟨(a x).natAbs,Int.natAbs_pos.mpr hax,?_⟩
  rcases Int.natAbs_eq_iff.mp (show (a x).natAbs=(a x).natAbs from rfl) with he|he
  · have hu : ((a x).natAbs:ℤ) • x + value E b = 0 := by rw [←he];exact ha
    refine ⟨-b,?_⟩
    rw [value_neg]
    simpa only [natCast_zsmul] using eq_neg_of_add_eq_zero_left hu
  have hu : (-((a x).natAbs:ℤ)) • x + value E b = 0 := by rw [←he];exact ha
  rw [neg_smul,neg_add_eq_zero] at hu
  exact ⟨b,by simpa only [natCast_zsmul] using hu⟩

theorem frame_exists (D : Finset G) : ∃ E : Finset G, Frame D E := by
  let F := D.powerset.filter Independent
  have hf : F.Nonempty :=
    ⟨∅,mem_filter.mpr ⟨mem_powerset.mpr (empty_subset _),by simp [Independent]⟩⟩
  obtain ⟨E,hE,hmax⟩ := exists_max_image F card hf
  obtain ⟨hs,hi⟩ := mem_filter.mp hE
  rw [mem_powerset] at hs
  refine ⟨E,hs,hi,?_⟩
  intro x hx
  by_cases ht : x∈E
  · exact multiple_mem ht
  apply multiple_of_dependent hi ht
  intro hu
  have hc := hmax (insert x E) (mem_filter.mpr
    ⟨mem_powerset.mpr (insert_subset hx hs),hu⟩)
  rw [card_insert_of_notMem ht] at hc
  omega

theorem Frame.pos (h : Frame D E) (hx : x∈D)
    (hu : ∀ m : ℕ, 0 < m → m • x ≠ 0) : 0 < E.card := by
  by_contra! hv
  have he := card_eq_zero.mp (show E.card=0 by omega)
  subst E
  obtain ⟨m,hm,a,ha⟩ := h.multiple x hx
  exact hu m hm (by simpa [value] using ha)

end Rank

end ComplexGap

end Directions.Critical
