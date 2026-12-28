module

public import Directions.NearMinimum.CompleteObsTransport

/-!
# Each vertex occurs only a bounded number of times
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace CompleteViews

open Views Views.Spread Observers LinearBound Third
open scoped Classical

variable {P A B X Y S E U W : Finset ℂ} {a b : Tri} {x y z p q u v : ℂ}
    {I J : Finset ℕ} {T : ℕ → Tri} {i j n m r D H L N Q C k t s d g : ℕ}
    {f : ℂ → Prop} {F : PlaneMap} {e e' : ℕ × ℂ}

def touching (I : Finset ℕ) (T : ℕ → Tri) (x : ℂ) :=
  I.filter fun i => x ∈ (T i).pts

def components (w : Color) : Finset ℂ := {w.1,w.2.1,w.2.2}

theorem components_le (w : Color) : (components w).card ≤ 3 := by
  unfold components
  apply (card_insert_le ..).trans
  apply Nat.add_le_add_right
  exact (card_insert_le ..).trans (by simp)

theorem component (hx : x ∈ a.pts) : fan x p ∈ components (ink a p) := by
  rw [show fan x p=fan p x from code_sub_swap ..]
  simp only [Tri.pts,mem_insert,mem_singleton] at hx
  rcases hx with rfl | rfl | rfl <;> simp [components,ink]

namespace Config
variable (cfg : Config P I T)
include cfg

theorem vertex_pairs (x : ℂ) :
    (sheet P (touching I T x) T).card ≤ 3*(colors P I T).card := by
  let E := sheet P (touching I T x) T
  have h (e) (he : e ∈ E) : e.1 ∈ I ∧ x ∈ (T e.1).pts ∧
      e.2 ∈ P ∧ e.2 ∉ (T e.1).pts := by
    obtain ⟨hi,hp⟩ := at_row.mp he
    exact ⟨(mem_filter.mp hi).1,(mem_filter.mp hi).2,hp⟩
  have hm (e) (he : e ∈ E) : label T e ∈ colors P I T :=
    in_colors (h _ he).1 (h _ he).2.2.1 (h _ he).2.2.2
  have hs (w) (_ : w ∈ colors P I T) : Dilations.freq E (label T) w ≤ 3 := by
    rw [show Dilations.freq E (label T) w = (E.filter fun e => label T e = w).card by
      unfold Dilations.freq; congr 1; ext; simp]
    apply le_trans _ (components_le w)
    apply card_le_card_of_injOn (fun e => fan x e.2)
    · intro e he
      obtain ⟨he₁,rfl⟩ := mem_filter.mp he
      exact component (h e he₁).2.1
    intro e he e' he' ha
    obtain ⟨hi,hx,hp,hn⟩ := h _ (mem_filter.mp he).1
    obtain ⟨hj,hx',hq,hn'⟩ := h _ (mem_filter.mp he').1
    have hh := cfg.gen.fan_injective (Tri.mem (cfg.proper _ hi) hx)
      (erase_subset x P) (notMem_erase _ _)
    have heq : e.2=e'.2 := hh (x₁:=e.2) (x₂:=e'.2) (mem_erase.mpr ⟨fun h => hn (h.symm ▸ hx),hp⟩)
      (mem_erase.mpr ⟨fun h => hn' (h.symm ▸ hx'),hq⟩) ha
    have ht : ink (T e.1) e.2=ink (T e'.1) e'.2 :=
      (mem_filter.mp he).2.trans (mem_filter.mp he').2.symm
    rw [heq] at ht hn
    exact Prod.ext (cfg.fixed_observer hi hj hq hn hn' ht) heq
  rw [←Dilations.freq_sum hm,mul_comm]
  exact sum_le_card_nsmul _ _ _ hs

theorem vertex (hn : 6 ≤ P.card) (hk : (colors P I T).card ≤ D*P.card) (x : ℂ) :
    (touching I T x).card ≤ 6*D := by
  have h := cfg.vertex_pairs x
  rw [sheet,entries_card] at h
  obtain ⟨_,ht⟩ := all_observers cfg.gen (cfg.restrict
    (show touching I T x ⊆ I from filter_subset ..)).proper
    (cfg.restrict (filter_subset ..)).unique hn
  apply Nat.le_of_mul_le_mul_right _ (show 0<P.card by omega)
  linarith only [ht,h,hk]

end Config

end CompleteViews

end Directions
