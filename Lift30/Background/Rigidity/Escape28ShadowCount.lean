module

public import Lift30.Background.Rigidity.Escape28Shadow

/-!
# Uniform sparsity of pencils followed by a prescribed companion
-/

@[expose] public section
noncomputable section

open Finset Directions.Grid Directions.Wiring Directions.Wiring.Sectors
open scoped Classical

namespace Directions.BandGap.Escape28.Clock

variable {P : Finset ℂ} {E : Finset (ℂ × ℂ)} {D q L K : ℕ} {f : ℂ → ℂ}

def Follows (P : Finset ℂ) (L K : ℕ) (f : ℂ → ℂ) (e : ℂ × ℂ) :=
  Shadow P L K f e.1 e.2 ∨ Shadow P L K f e.2 e.1

def captured (P : Finset ℂ) (r : ℕ) (f : ℂ → ℂ) :=
  let F := Sift.frames P (records P r) f
  F ∪ F.image Prod.swap

theorem after_capture (hp : Wiring.Regular P)
    (hf : ∀ e ∈ E, Follows P L K f e) :
    OneEnclosed P (E \ captured P (K+L) f) L 4 := by
  intro b
  let i := b*L
  let j := i+L
  let F : Finset (Finset ℂ × Finset ℂ) := {(teamR P i j,P),(P,teamL P i j)}
  have hr : teamR P i j ⊆ P := filter_subset ..
  have hl : teamL P i j ⊆ P := filter_subset ..
  rw [Nat.add_mul,one_mul]
  refine ⟨F,?_,?_,?_⟩
  · have hn : F.card ≤ 2 := by simpa [F] using card_insert_le (teamR P i j,P) ({(P,teamL P i j)} : Finset _)
    unfold guardCost
    apply (sum_le_card_nsmul _ _ (2*P.card) _).trans
    · rw [smul_eq_mul]
      linarith only [Nat.mul_le_mul_right (2*P.card) hn]
    intro p h
    simp only [F,mem_insert,mem_singleton] at h
    rcases h with rfl|rfl <;> dsimp <;> linarith only [card_le_card hr,card_le_card hl]
  · intro p h
    simp only [F,mem_insert,mem_singleton] at h
    rcases h with rfl|rfl
    · exact ⟨hr,Subset.rfl,Or.inl (teamR_still hp i j)⟩
    exact ⟨Subset.rfl,hl,Or.inr (teamL_still hp i j)⟩
  intro e he
  obtain ⟨h₁,h₂⟩ := mem_inter.mp he
  obtain ⟨h₁,hc⟩ := mem_sdiff.mp h₁
  obtain ⟨hx,hy,hm⟩ := mem_active.mp h₂
  rcases hf e h₁ with h|h
  · refine ⟨(P,teamL P i j),by simp [F],hx,h.right hp hx hy ?_ ?_⟩
    · have h' : meeting P i ((b+1)*L) e.1 e.2 := hm
      rwa [Nat.add_mul,one_mul] at h'
    exact fun hh => hc (mem_union_left _ hh)
  refine ⟨(teamR P i j,P),by simp [F],h.left hp hx hy ?_ ?_,hy⟩
  · have h' : meeting P i ((b+1)*L) e.1 e.2 := hm
    rwa [Nat.add_mul,one_mul] at h'
  exact fun hh => hc (mem_union_right _ (mem_image.mpr ⟨_,hh,Prod.mk.eta⟩))

theorem shadow_sparse (hd : 2 ≤ D) (hq : 0 < q) :
    ∃ L : ℕ, 0 < L ∧ ∀ K : ℕ, ∃ N : ℕ, ∀ P : Finset ℂ,
      Wiring.Regular P → N ≤ P.card → (lines P).card ≤ D*P.card → ¬ Chief P D →
      ∀ f : ℂ → ℂ, ∀ E ⊆ Sectors.pairs P,
        (∀ e ∈ E, Follows P L K f e) → q*E.card < P.card^2 := by
  obtain ⟨L,N,hL,h⟩ := one_sparse hd (show 0 < 3*q by positivity) 4
  refine ⟨L,hL,fun K => ?_⟩
  let D' := D*(2*(K+L)+1)^5
  refine ⟨max N (Sift.viewLimit (3*q) D'),fun P hp hn hm hc f E he hf => ?_⟩
  obtain ⟨hn,hn'⟩ := max_le_iff.mp hn
  have h₁ := h P hp hn hm hc _ ((sdiff_subset (s:=E)).trans he) (after_capture hp hf)
  have h₂ := Sift.frames_few hp.gen hn' (record_count hm (K+L)) f
  let F := Sift.frames P (records P (K+L)) f
  have hu : E ⊆ (E \ captured P (K+L) f) ∪ (F ∪ F.image Prod.swap) := by
    intro e ht
    by_cases hm' : e ∈ captured P (K+L) f
    · exact mem_union_right _ hm'
    exact mem_union_left _ (mem_sdiff.mpr ⟨ht,hm'⟩)
  have hv : E.card ≤ (E \ captured P (K+L) f).card+(F.card+F.card) :=
    ((card_le_card hu).trans (card_union_le ..)).trans (Nat.add_le_add_left
      ((card_union_le ..).trans (Nat.add_le_add_left card_image_le _)) _)
  change 3*q*F.card < P.card^2 at h₂
  linarith only [h₁,h₂,Nat.mul_le_mul_left (3*q) hv]

end Directions.BandGap.Escape28.Clock
