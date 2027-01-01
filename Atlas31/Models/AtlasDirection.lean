/-
Few Directions Project. Apache-2.0.
-/
module

public import Atlas31.Models.AtlasObstructions

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.Critical

/-! A small list of tested vectors controls all chords and the exact board size. -/

namespace Atlas

open Complex

variable {P Q : Finset ℂ} {F : PlaneMap} {x y z w : ℂ} {D : Finset ℂ}
  {A B : Finset ℝ} {d : ℕ} {p q u v : V} {W : List (List V)} {R S : List V}

def bundle : List V → List V
  | [] => []
  | p :: S => p :: (S.map p.sub ++ S.map p.add ++ bundle S)

theorem seed (hp : p ∈ S) : p ∈ bundle S := by
  induction S with
  | nil => simp at hp
  | cons q S ih =>
    rw [bundle]
    rcases List.mem_cons.mp hp with he|h
    · exact List.mem_cons.mpr (Or.inl he)
    exact List.mem_cons.mpr (Or.inr (List.mem_append.mpr (Or.inr (ih h))))

theorem doubled_insert (x : ℂ) (P : Finset ℂ) :
    doubled (insert x P) = insert x (insert (-x) (doubled P)) := by
  ext y
  simp only [doubled,image_insert,mem_insert,mem_union]
  tauto

theorem extra_card (hx : x ≠ 0) (hn : x ∉ doubled P) :
    (doubled (insert x P)).card = (doubled P).card + 2 := by
  have hn' : -x ∉ doubled P := fun h => hn (by simpa using neg_doubled h)
  have hm : x ∉ insert (-x) (doubled P) := by
    rw [mem_insert]
    exact fun h => h.elim (fun he => hx (neg_eq_self.mp he.symm)) hn
  rw [doubled_insert,card_insert_of_notMem hm,card_insert_of_notMem hn']

theorem extra_codes (hs : codes P ⊆ D)
    (ha : ∀ y ∈ P, code (x-y) ∈ D) :
    codes (insert x P) ⊆ D := by
  intro w hw
  obtain ⟨y,hy,z,hz,hn,rfl⟩ := mem_codes.mp hw
  rcases mem_insert.mp hy with rfl|h <;> rcases mem_insert.mp hz with rfl|k
  · exact (hn rfl).elim
  · exact ha _ k
  · rw [code_sub_swap]
    exact ha _ h
  exact hs (mem_codes.mpr ⟨_,h,_,k,hn,rfl⟩)

theorem extra_doubled_codes (hs : codes (doubled P) ⊆ D)
    (ha : ∀ y ∈ doubled P, code (x-y) ∈ D) :
    codes (doubled (insert x P)) ⊆ D := by
  rw [doubled_insert]
  apply extra_codes
  · apply extra_codes hs
    intro y hy
    have hh := ha _ (neg_doubled hy)
    rw [sub_neg_eq_add] at hh
    rwa [neg_sub_left,code_neg,add_comm]
  intro y hy
  rcases mem_insert.mp hy with rfl|h
  · have hh := ha 0 (mem_insert_self ..)
    rw [sub_zero] at hh
    rwa [sub_neg_eq_add,←two_smul ℝ,code_smul _ (by norm_num : (2:ℝ) ≠ 0)]
  exact ha _ h

/-- Validating the initial vector and both signs of every unordered pair
ensures the absence of coincident and antipodal entries on the stored side. -/
def Covers (d : ℕ) (D : Finset ℂ) (S : List V) : Prop :=
  ∀ p ∈ bundle S, p.good = true ∧ p.eval d ≠ 0 ∧ code (p.eval d) ∈ D

theorem Covers.head (h : Covers d D (p :: S)) :
    p.eval d ≠ 0 ∧ code (p.eval d) ∈ D :=
  (h _ (by simp [bundle])).2

theorem Covers.tail (h : Covers d D (p :: S)) : Covers d D S :=
  fun q hq => h q (by simp [bundle,hq])

theorem Covers.step (h : Covers d D (p :: S)) (x : ℂ) (hx : x ∈ doubled (positive d S)) :
    p.eval d - x ≠ 0 ∧ code (p.eval d-x) ∈ D := by
  have hp := (h p (by simp [bundle])).1
  rcases mem_insert.mp hx with rfl|hh
  · simpa using h.head
  rcases mem_union.mp hh with hh|hh
  · obtain ⟨q,hq,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hh)
    rw [←V.sub_eval d hp (h.tail _ (seed hq)).1]
    exact (h _ (by
      rw [bundle]
      exact List.mem_cons.mpr (Or.inr (List.mem_append.mpr (Or.inl
        (List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨_,hq,rfl⟩)))))))).2
  obtain ⟨x,hx₁,rfl⟩ := mem_image.mp hh
  obtain ⟨q,hq,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hx₁)
  rw [sub_neg_eq_add,←V.add_eval d hp (h.tail _ (seed hq)).1]
  exact (h _ (by
    rw [bundle]
    exact List.mem_cons.mpr (Or.inr (List.mem_append.mpr (Or.inl
      (List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨_,hq,rfl⟩)))))))).2

theorem Covers.size (h : Covers d D S) :
    (doubled (positive d S)).card = 2*S.length+1 := by
  induction S with
  | nil => simp [positive,doubled]
  | cons p S ih =>
    have hn : p.eval d ∉ doubled (positive d S) := fun hp => (h.step _ hp).1 (sub_self _)
    rw [show positive d (p::S) = insert (p.eval d) (positive d S) by simp [positive],
      extra_card h.head.1 hn,ih h.tail,List.length_cons]
    omega

theorem Covers.subset (h : Covers d D S) : codes (doubled (positive d S)) ⊆ D := by
  induction S with
  | nil =>
    intro w hw
    obtain ⟨x,hx,y,hy,hn,_⟩ := mem_codes.mp hw
    simp [positive,doubled] at hx hy
    exact (hn (hx.trans hy.symm)).elim
  | cons p S ih =>
    rw [show positive d (p::S) = insert (p.eval d) (positive d S) by simp [positive]]
    exact extra_doubled_codes (ih h.tail) fun y hy => (h.step _ hy).2

theorem Covers.critical (h : Covers d D S) (hn : D.card ≤ 2*S.length)
    (he : obstruction d S = true) :
    Critical (doubled (positive d S)) := by
  obtain ⟨x,y,hF⟩ := obstruction_sound he
  refine ⟨model_noncol hF.fst hF.snd (mem_insert_self ..) hF.base,⟨_,h.size⟩,?_⟩
  rw [card_lines,h.size,Nat.add_sub_cancel]
  exact (card_le_card h.subset).trans hn

end Atlas


end Directions.Critical
