/-
Few Directions Project. Apache-2.0.
-/
module

public import Odd31.Even.EvenMirror

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.Critical

open Complex

variable {P Q R : Finset ℂ} {o o' a b x y z : ℂ} {F G : PlaneMap}

namespace SymmetricAt

theorem filter_of (h : SymmetricAt P o) (p : ℂ → Prop) [DecidablePred p]
    (hp : ∀ z, p z → p (o+o-z)) : SymmetricAt (P.filter p) o := by
  intro z hz
  obtain ⟨hz,hp'⟩ := mem_filter.mp hz
  exact mem_filter.mpr ⟨h _ hz,hp _ hp'⟩

theorem insert_sum (h : SymmetricAt (Insert.insert a P) o) (ha : a ∉ P) :
    a + ∑ z ∈ P, z = (P.card+1) • o := by
  simpa only [sum_insert ha,card_insert_of_notMem ha] using h.sum

end SymmetricAt

namespace CompletionLine

def On (o o' z : ℂ) : Prop := ∃ t : ℝ, z=t • (o'-o)+o

theorem first : On o o' o := ⟨0,by simp⟩
theorem last : On o o' o' := ⟨1,by simp⟩

theorem left (h : On o o' z) : On o o' (o+o-z) := by
  obtain ⟨t,rfl⟩ := h
  exact ⟨-t,by rw [neg_smul];abel⟩

theorem right (h : On o o' z) : On o o' (o'+o'-z) := by
  obtain ⟨t,rfl⟩ := h
  exact ⟨2-t,by rw [sub_smul,two_smul];abel⟩

theorem left_out (h : ¬On o o' z) : ¬On o o' (o+o-z) :=
  fun h' => h (by simpa using left h')

theorem right_out (h : ¬On o o' z) : ¬On o o' (o'+o'-z) :=
  fun h' => h (by simpa using right h')

theorem outside (hp : ¬Collinear ℝ (P : Set ℂ)) (o o' : ℂ) :
    (P.filter fun z => ¬On o o' z).Nonempty := by
  by_contra hn
  apply hp
  apply (collinear_iff_exists_forall_eq_smul_vadd _).mpr
  refine ⟨o,o'-o,?_⟩
  intro z hz
  have hz' : On o o' z := Classical.byContradiction fun hh =>
    hn ⟨z,mem_filter.mpr ⟨hz,hh⟩⟩
  exact hz'

theorem parity {p : ℂ → Prop} [DecidablePred p] (ha : a ∉ P) (ho : ¬p o)
    (h : SymmetricAt (insert a P) o) (hf : ∀ z, p z → p (o+o-z)) :
    p a ↔ Odd (P.filter p).card := by
  have he := (h.filter_of p hf).even_of_notMem (fun hm => ho (mem_filter.mp hm).2)
  rw [filter_insert] at he
  split at he
  · rename_i hh
    rw [card_insert_of_notMem (fun hm => ha (mem_filter.mp hm).1)] at he
    obtain ⟨k,hk⟩ := he
    exact iff_of_true hh ⟨k-1,by omega⟩
  rename_i hh
  exact iff_of_false hh (fun hn => Nat.not_even_iff_odd.mpr hn he)

theorem restrict_insert {p : ℂ → Prop} [DecidablePred p] (h : SymmetricAt (insert a P) o)
    (hf : ∀ z, p z → p (o+o-z)) (ha : ¬p a) : SymmetricAt (P.filter p) o := by
  simpa only [filter_insert,ite_eq_right ha] using h.filter_of p hf

end CompletionLine

open CompletionLine in
/-- Two centrally symmetric odd one-point extensions of a noncollinear
finite set have the same added point. No direction count is assumed. -/
theorem symmetric_completion_unique (hp : ¬Collinear ℝ (P : Set ℂ))
    (ha : a ∉ P) (hb : b ∉ P) (hna : Odd (insert a P).card)
    (h : SymmetricAt (insert a P) o) (g : SymmetricAt (insert b P) o') : a=b := by
  have he : o=o' := by
    let p := fun z => ¬ On o o' z
    have hh : p a ↔ p b :=
      (parity (p:=p) ha (not_not.mpr first) h (fun _ => left_out)).trans
        (parity (p:=p) hb (not_not.mpr last) g (fun _ => right_out)).symm
    by_cases hn : p a
    · have h₁ := restrict_insert (p:=On o o') h (fun _ => left) hn
      have h₂ := restrict_insert (p:=On o o') g (fun _ => right) (hh.mp hn)
      have hx : o ∈ P := (mem_insert.mp (h.mem_of_odd hna)).resolve_left
        (fun he => hn (he ▸ first))
      exact h₁.unique h₂ ⟨o,mem_filter.mpr ⟨hx,first⟩⟩
    have h₁ := restrict_insert (p:=p) h (fun _ => left_out) hn
    have h₂ := restrict_insert (p:=p) g (fun _ => right_out) (mt hh.mpr hn)
    exact h₁.unique h₂ (outside hp o o')
  have hu := h.insert_sum ha
  rw [he,←g.insert_sum hb] at hu
  exact add_right_cancel hu

end Directions.Critical
