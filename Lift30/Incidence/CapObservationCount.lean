/-
Few Directions Project. Apache-2.0.
-/
module

public import Lift30.Incidence.CapObservationBase

/-!
# A single dilation energy controls all parallel-base collisions
-/

@[expose] public section
noncomputable section
open Finset Complex
open scoped Classical
namespace Directions.BandGap.Lift

open Corners Grid Views Views.Spread Dilations Observers

namespace CapSample

variable {P O : Finset ℂ} {I : Finset ℕ} {T : ℕ → Tri} {V : ℕ → Finset ℂ}
    {B C r c i j : ℕ} {x y : ℂ}

abbrev MatchesList (I : Finset ℕ) (T : ℕ → Tri) (V : ℕ → Finset ℂ) :=
  equal (entries I V) (record T)

def across (T : ℕ → Tri) (e : (ℕ × ℂ) × ℕ × ℂ) := skew T e.1.1 e.2.1

theorem skew_count (h : CapSample P O I T V B)
    (hs : ∀ i ∈ I, ∀ j ∈ I, skew T i j → (shared T V i j).card ≤ c) :
    ((MatchesList I T V).filter (across T)).card ≤ c*I.card^2 := by
  let f : (ℕ × ℂ) × ℕ × ℂ → ℕ × ℕ := fun e => (e.1.1,e.2.1)
  rw [sq,← card_product]
  apply card_le_mul_card_image_of_maps_to (f:=f)
  · intro e he
    obtain ⟨hi,hj,_⟩ := eq_mem.mp (mem_filter.mp he).1
    exact mem_product.mpr ⟨(entry.mp hi).1,(entry.mp hj).1⟩
  rintro ⟨i,j⟩ hij
  obtain ⟨hi,hj⟩ := mem_product.mp hij
  by_cases hd : skew T i j
  · apply le_trans _ (hs i hi j hj hd)
    apply card_le_card_of_injOn (fun e => e.1.2)
    · rintro ⟨⟨u,x⟩,⟨v,y⟩⟩ he
      obtain ⟨he',heq⟩ := mem_filter.mp he
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj heq
      obtain ⟨hx,hy,hr⟩ := eq_mem.mp (mem_filter.mp he').1
      exact mem_filter.mpr ⟨(entry.mp hx).2,y,(entry.mp hy).2,hr⟩
    rintro ⟨⟨u,x⟩,⟨v,y⟩⟩ he ⟨⟨u',x'⟩,⟨v',y'⟩⟩ he' heq
    obtain ⟨ha,h₁⟩ := mem_filter.mp he
    obtain ⟨hb,h₂⟩ := mem_filter.mp he'
    simp only [f,Prod.mk.injEq] at h₁ h₂
    change x=x' at heq
    obtain ⟨rfl,rfl⟩ := h₁
    obtain ⟨rfl,rfl⟩ := h₂
    subst x'
    obtain ⟨_,hy,hr⟩ := eq_mem.mp (mem_filter.mp ha).1
    obtain ⟨_,hy',hr'⟩ := eq_mem.mp (mem_filter.mp hb).1
    exact Prod.ext rfl (Prod.ext rfl (h.observer_eq hj (entry.mp hy).2
      (entry.mp hy').2 (hr.symm.trans hr')))
  have he : ((MatchesList I T V).filter (across T)).filter (fun e => f e = (i,j)) = ∅ := by
    apply eq_empty_of_forall_notMem
    rintro ⟨⟨u,x⟩,⟨v,y⟩⟩ he
    obtain ⟨ha,h₁⟩ := mem_filter.mp he
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj h₁
    exact hd (mem_filter.mp ha).2
  rw [he,card_empty]
  exact Nat.zero_le _

theorem parallel_count (h : CapSample P O I T V B) :
    ((MatchesList I T V).filter fun e => ¬across T e).card ≤
      work P P (Sift.signed (edge I T)) := by
  let g : ℕ × ℂ → ℂ × ℂ := fun e => ((T e.1).a,e.2)
  have hmem (e) (he : e ∈ entries I V) : g e ∈ P ×ˢ P := by
    obtain ⟨hi,hx⟩ := entry.mp he
    exact mem_product.mpr ⟨(h.triangles _ hi).1,h.sub _ hi hx⟩
  have hi : Set.InjOn g (↑(entries I V) : Set (ℕ × ℂ)) := by
    intro e he d hd heq
    exact Prod.ext (h.start (entry.mp he).1 (entry.mp hd).1 (congrArg Prod.fst heq))
      (Prod.mk.inj heq).2
  apply card_le_card_of_injOn (fun e => (g e.1,g e.2))
  · intro e he
    obtain ⟨he',hd⟩ := mem_filter.mp he
    obtain ⟨hx,hy,hr⟩ := eq_mem.mp he'
    exact eq_mem.mpr ⟨hmem _ hx,hmem _ hy,h.parallel_view (entry.mp hx).1 (entry.mp hy).1
      (entry.mp hx).2 (entry.mp hy).2 hd hr⟩
  intro e he d hd heq
  obtain ⟨ha,hb,_⟩ := eq_mem.mp (mem_filter.mp he).1
  obtain ⟨hc,hd',_⟩ := eq_mem.mp (mem_filter.mp hd).1
  exact Prod.ext (hi ha hc (congrArg Prod.fst heq)) (hi hb hd' (congrArg Prod.snd heq))

theorem total (h : CapSample P O I T V B)
    (hs : ∀ i ∈ I, ∀ j ∈ I, skew T i j → (shared T V i j).card ≤ c) :
    (Spread.mass I V)^2 ≤ (observations I T V).card*
      (c*I.card^2 + work P P (Sift.signed (edge I T))) := by
  apply (total_sq I T V).trans
  apply Nat.mul_le_mul_left
  change (MatchesList I T V).card ≤ _
  rw [← card_filter_add_card_filter_not (across T)]
  exact Nat.add_le_add (h.skew_count hs) h.parallel_count

end CapSample

end Directions.BandGap.Lift

