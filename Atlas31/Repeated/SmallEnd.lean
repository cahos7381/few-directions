/-
Few Directions Project. Apache-2.0.
-/
module

public import Atlas31.Repeated.SmallWindows
public import Atlas31.Repeated.SmallImage

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.Critical

namespace IndexedSpokes

theorem TwelveForms.in_twelve {C : IndexedSpokes} {q : ℝ} (h : C.TwelveForms q) (hg : 1 < q) :
    ∃ i : ℤ, C.listed q i ∈ twelve := by
  rcases h with ⟨rfl,h|h⟩|⟨he,h⟩|⟨he,h⟩
  · obtain ⟨i,hi⟩ := h.listed_eq 2
    exact ⟨i,by rw [hi];exact twelve.get_mem ⟨0,by decide⟩⟩
  · obtain ⟨i,hi⟩ := h.listed_eq 2 (by norm_num)
    exact ⟨i,by rw [hi];exact twelve.get_mem ⟨1,by decide⟩⟩
  · have hq := fanSilver_unique hg he
    rcases h with h|h
    · obtain ⟨i,hi⟩ := h.listed_eq q
      exact ⟨i,by rw [hi,hq];exact twelve.get_mem ⟨2,by decide⟩⟩
    obtain ⟨i,hi⟩ := h.listed_eq q (by linarith)
    exact ⟨i,by rw [hi,hq];exact twelve.get_mem ⟨3,by decide⟩⟩
  have hq := fanGold_unique hg he
  rcases h with (h|h|h|h|h|h|h)|h
  · obtain ⟨i,hi⟩ := h.listed_eq q
    exact ⟨i,by rw [hi,hq];exact twelve.get_mem ⟨4,by decide⟩⟩
  · obtain ⟨i,hi⟩ := h.listed_eq q
    exact ⟨i,by rw [hi,hq];exact twelve.get_mem ⟨5,by decide⟩⟩
  · obtain ⟨i,hi⟩ := h.listed_eq q
    exact ⟨i,by rw [hi,hq];exact twelve.get_mem ⟨6,by decide⟩⟩
  · obtain ⟨i,hi⟩ := h.listed_eq q
    exact ⟨i,by rw [hi,hq];exact twelve.get_mem ⟨7,by decide⟩⟩
  · obtain ⟨i,hi⟩ := h.listed_eq q
    exact ⟨i,by rw [hi,hq];exact twelve.get_mem ⟨8,by decide⟩⟩
  · obtain ⟨i,hi⟩ := h.listed_eq q
    exact ⟨i,by rw [hi,hq];exact twelve.get_mem ⟨9,by decide⟩⟩
  · obtain ⟨i,hi⟩ := h.listed_eq q
    exact ⟨i,by rw [hi,hq];exact twelve.get_mem ⟨10,by decide⟩⟩
  obtain ⟨i,hi⟩ := h.listed_eq he
  exact ⟨i,by rw [hi,hq];exact twelve.get_mem ⟨11,by decide⟩⟩

end IndexedSpokes

namespace ScaledFan

/-- An explicit classification of centrally symmetric fans when at least
three central lines are occupied and every occupied open ray is multiple. -/
theorem twelve_models {P : Finset ℂ} (C : ScaledFan P) (hs : 3 ≤ C.s) (ht : C.T=1)
    (hd : ∀ i : ℤ, 1 < C.indexed.d i) :
    ∃ (F : PlaneMap) (W : List (List ℂ)), W ∈ twelve ∧ P.image F = doubled W.flatten.toFinset := by
  obtain ⟨q,hg,hq,hf⟩ := C.indexed.twelve_forms hs ht hd
  obtain ⟨i,hi⟩ := hf.in_twelve hg
  exact ⟨_,_,hi,C.listed_image ht hq i⟩

end ScaledFan

end Directions.Critical
