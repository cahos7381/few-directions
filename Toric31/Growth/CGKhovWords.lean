/-
Few Directions Project. Apache-2.0.
-/
module

public import Facets31.Taper.CGTaperDWords
public import Mathlib.Order.WellFoundedSet

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.Critical

/-! Least homogeneous representatives and the finite list of forbidden divisors. -/

namespace ComplexGap

namespace Khovanskii

open TaperD
open scoped Topology Pointwise

variable {G : Type*} [CommMonoid G] {d n : ℕ} {x : G} {p : Fin (d+1) → G}

def weight (a : Word d) := ∑ i,a i

def mon (p : Fin (d+1) → G) (a : Word d) := ∏ i,(p i)^(a i)

def good (p : Fin (d+1) → G) (a : Word d) :=
  ∀ b : Word d, weight b=weight a → mon p b=mon p a → toLex a≤toLex b

theorem weight_add (a b : Word d) : weight (a+b)=weight a+weight b := by
  simp [weight,sum_add_distrib]

theorem mon_add (p : Fin (d+1) → G) (a b : Word d) :
    mon p (a+b)=mon p a*mon p b := by
  simp [mon,pow_add,prod_mul_distrib]

theorem mon_unit (p : Fin (d+1) → G) (i : Fin (d+1)) :
    mon p (TaperD.unit i)=p i := by
  simp [mon,TaperD.unit,Pi.single_apply,apply_ite]

theorem good_down {a b : Word d} (ha : good p a) (hb : b≤a) : good p b := by
  let c := a-b
  have he : b+c=a := by
    funext i
    exact Nat.add_sub_of_le (hb i)
  intro u hu hw
  apply (add_le_add_iff_right (toLex c)).mp
  rw [←toLex_add,←toLex_add,he]
  apply ha
  · rw [weight_add,hu,←weight_add,he]
  rw [mon_add,hw,←mon_add,he]

theorem generators (p : Fin (d+1) → G) :
    ∃ E : Finset (Word d), ∀ a,good p a ↔ ∀ b∈E,¬b≤a := by
  let B := {a : Word d | ¬good p a}
  let C := {a : Word d | Minimal (·∈B) a}
  have hp : B.IsPWO := Set.isPWO_of_wellQuasiOrderedLE _
  have hc : C.Finite := by
    apply IsAntichain.finite_of_partiallyWellOrderedOn (r:=(·≤·)) _
      (Set.isPWO_of_wellQuasiOrderedLE C)
    intro a ha b hb hne hab
    exact hne (le_antisymm hab (hb.2 ha.1 hab))
  refine ⟨hc.toFinset,?_⟩
  intro a
  constructor
  · intro ha b hb hba
    exact (show b∈C from hc.mem_toFinset.mp hb).1 (good_down ha hba)
  intro ha
  by_contra h
  obtain ⟨b,hb,hc'⟩ := hp.exists_le_minimal h
  exact ha b (hc.mem_toFinset.mpr hc') hb

theorem reduced [DecidableEq G] (p : Fin (d+1) → G) (n : ℕ) :
    (words d n).image (mon p) = ((words d n).filter (good p)).image (mon p) := by
  apply Subset.antisymm _ (image_subset_image (filter_subset ..))
  intro x hx
  obtain ⟨a,ha,rfl⟩ := mem_image.mp hx
  let U := ((words d n).filter (fun b => mon p b=mon p a)).image toLex
  have hm (b : Word d) : toLex b∈U ↔ b∈words d n ∧ mon p b=mon p a := by
    simp [U]
  have hu : U.Nonempty := ⟨_,(hm a).mpr ⟨ha,rfl⟩⟩
  let b := ofLex (U.min' hu)
  obtain ⟨hb,he⟩ := (hm b).mp (by simpa [b] using U.min'_mem hu)
  refine mem_image.mpr ⟨b,mem_filter.mpr ⟨hb,?_⟩,he⟩
  intro c hc hw
  apply min'_le U
  rw [hm]
  exact ⟨mem_words.mpr (hc.trans (mem_words.mp hb)),hw.trans he⟩

theorem reduced_inj (p : Fin (d+1) → G) (n : ℕ) :
    Set.InjOn (mon p) ↑((words d n).filter (good p)) := by
  intro a ha b hb he
  obtain ⟨ha,ha'⟩ := mem_filter.mp ha
  obtain ⟨hb,hb'⟩ := mem_filter.mp hb
  have hw : weight a=weight b := (mem_words.mp ha).trans (mem_words.mp hb).symm
  exact toLex.injective (le_antisymm (ha' b hw.symm he.symm) (hb' a hw he))

end Khovanskii

end ComplexGap

end Directions.Critical
