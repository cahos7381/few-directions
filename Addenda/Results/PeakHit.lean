module

public import Addenda.Results.PeakShape

/-!
# A second midpoint with k+1 representations
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace Peak

open Third LinearBound Trim Duo Radius Conductor Chord

variable {h k n m a i j : ℕ} {x y z p q d : ℂ} {A B T U V S P Q : Finset ℂ}

theorem Pick.defect (a : Pick U z h k) (hk : 1 ≤ k) (hl : k+4 ≤ (ringSet U z).card) :
    let P := shape U z k
    let Q := rear P z
    ∃ S ⊆ P ∪ Q, OnConic S ∧ S.card+(2*k+1) = (P ∪ Q).card ∧
      ∀ U ⊆ P ∪ Q, OnConic U → U.card ≤ S.card := by
  let S := Duo.rim (ringSet U z) ((ringSet U z).erase (conj z))
  have he := a.rim
  have hs : S ⊆ shape U z k ∪ rear (shape U z k) z :=
    fun x hx => ((he x).mp hx).1
  have hz : S.card+1 = 2*(ringSet U z).card := by
    have h₀ : conj z ∈ ringSet U z := ring_mem.mpr (.inr (.inl rfl))
    unfold S
    rw [rim_size a.pos a.odd a.ring_sub ((erase_subset ..).trans a.ring_sub),add_assoc,
      card_erase_add_one h₀,two_mul]
  have hu : (shape U z k ∪ rear (shape U z k) z).card = 2*((ringSet U z).card+k) := by
    obtain ⟨hx,hy,hd,_⟩ := a.sizes hk
    rw [card_union_of_disjoint hd,hy,hx,two_mul]
  have hc := unique_circle he (by change _ ≤ 2*S.card;omega)
  refine ⟨S,hs,?_,by omega,?_⟩
  · exact OnEllipse.onConic ⟨AffineEquiv.refl ℝ ℂ,fun x hx => ((he x).mp hx).2⟩
  intro U hU hq
  by_contra! ht
  exact ht.ne (congrArg Finset.card (hc U hU ht.le hq)).symm


theorem Pick.real (_a : Pick U z h k) (hi : 1 ≤ i) (hi' : i ≤ k) :
    (i:ℂ) ∈ shape U z k := by
  by_cases h₁ : i = 1
  · subst i
    rw [Nat.cast_one]
    exact mem_union_left _ (mem_insert_self ..)
  exact mem_union_right _ (pole_mem.mpr (.inr ⟨i,by omega,hi',rfl⟩))

theorem Pick.offset (a : Pick U z h k) : -z ∈ rear (shape U z k) z := by
  rw [rear_mem,neg_neg]
  exact .inr ⟨a.complex.symm,mem_union_left _ (ring_mem.mpr (.inr (.inr (.inr a.keep))))⟩

theorem Pick.step (a : Pick U z h k) (hi : i ≤ k) : -(i:ℂ) ∈ rear (shape U z k) z := by
  rw [rear_mem,neg_neg]
  by_cases hz : i = 0
  · exact .inl (by rw [hz,Nat.cast_zero])
  refine .inr ⟨?_,a.real (by omega) hi⟩
  intro he
  have ht := congrArg (conj) he
  rw [map_natCast,starRingEnd_self_apply] at ht
  exact a.complex (he.symm.trans ht)

theorem Pick.peak (a : Pick U z h k) (hk : 1 ≤ k) :
    let P := shape U z k
    let Q := rear P z
    (P ∩ Q.image (fun y => 1-y)).card = k+1 ∧
      ∀ c : ℂ, c ≠ 0 → (P ∩ Q.image (fun y => c+c-y)).card ≤ k+1 := by
  let P := shape U z k
  let Q := rear P z
  have hu : P ∪ negs Q ⊆ insert 0 (roots h) ∪ poles z k := by
    have hs : P ⊆ insert 0 (roots h) ∪ poles z k :=
      union_subset_union (a.ring_sub.trans (subset_insert ..)) (Subset.refl _)
    refine union_subset hs ?_
    intro x hx
    rw [mem_negs,rear_mem,neg_neg] at hx
    rcases hx with rfl|hx
    · exact mem_union_left _ (mem_insert_self ..)
    exact hs hx.2
  have hf (c : ℂ) (hc : c ≠ 0) := step_bound a.odd hc hu
  simp only [a.pole_card hk] at hf
  have hs : insert 1 (poles z k) ⊆ P ∩ Q.image (fun y => 1-y) := by
    intro x hx
    rcases mem_insert.mp hx with rfl|hx
    · exact mem_inter.mpr ⟨mem_union_left _ (mem_insert_self ..),
        mem_image.mpr ⟨0,rear_mem.mpr (.inl neg_zero),sub_zero _⟩⟩
    refine mem_inter.mpr ⟨mem_union_right _ hx,?_⟩
    rcases pole_mem.mp hx with rfl|⟨i,hi,hk,rfl⟩
    · exact mem_image.mpr ⟨-z,a.offset,sub_neg_eq_add ..⟩
    refine mem_image.mpr ⟨-((i-1:ℕ):ℂ),a.step (by omega),?_⟩
    rw [Nat.cast_sub (by omega),Nat.cast_one]
    ring
  have hm := card_le_card hs
  rw [card_insert_of_notMem (show (1:ℂ) ∉ poles z k from fun ht => a.pole_off ht norm_one),
    a.pole_card hk] at hm
  have ht := hf (1/2) (by norm_num)
  rw [show (1:ℂ)/2+1/2 = 1 by norm_num] at ht
  exact ⟨le_antisymm ht hm,hf⟩

end Peak

end Directions
