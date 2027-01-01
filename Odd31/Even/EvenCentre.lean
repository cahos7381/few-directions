/-
Few Directions Project. Apache-2.0.
-/
module

public import Odd31.Even.EvenDelete

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.Critical

open Complex

variable {P Q R : Finset ℂ} {o o' a b x y z : ℂ} {F G : PlaneMap}

namespace SymmetricAt

theorem code_central (h : SymmetricAt P o) (hx : x ∈ P) (hn : x ≠ o) :
    code (x-o) ∈ codes P := by
  have he : x ≠ o+o-x := fun hh => hn (mirror_fixed.mp hh.symm).symm
  have hh : x-(o+o-x) = (2:ℝ) • (x-o) := by rw [two_smul];abel
  have hu := code_sub_mem hx (h _ hx) he
  rwa [hh,code_smul _ (by norm_num)] at hu

theorem insert_codes (h : SymmetricAt P o) :
    codes (Insert.insert o P) = codes P := by
  apply Subset.antisymm _ (codes_mono (subset_insert o P))
  intro d hd
  obtain ⟨x,hx,y,hy,he,rfl⟩ := mem_codes.mp hd
  rcases mem_insert.mp hx with rfl|hx' <;> rcases mem_insert.mp hy with rfl|hy'
  · exact (he rfl).elim
  · rw [code_sub_swap]
    exact h.code_central hy' he.symm
  · exact h.code_central hx' he
  exact code_sub_mem hx' hy' he

theorem completion (h : SymmetricAt P o) (hp : EvenCritical P) : Completion P o := by
  have hn := h.notMem_of_even hp.even
  refine ⟨hn,?_,?_,?_⟩
  · exact fun hc => hp.noncol (hc.subset (show (P : Set ℂ) ⊆ (↑(Insert.insert o P) : Set ℂ)
      from fun _ hx => mem_insert_of_mem hx))
  · obtain ⟨k,hk⟩ := hp.even
    rw [card_insert_of_notMem hn]
    exact ⟨k,by omega⟩
  rw [card_lines,h.insert_codes,←card_lines,card_insert_of_notMem hn,Nat.add_sub_cancel]
  exact hp.count

end SymmetricAt

/-- The marked centre is uniquely determined by the point set on both sides. -/
def EvenCentred := {t : Finset ℂ × ℂ // EvenCritical t.1 ∧ SymmetricAt t.1 t.2}

def OddCentred := {t : Finset ℂ × ℂ // Critical t.1 ∧ SymmetricAt t.1 t.2}

/-- Deleting the centre and inserting the missing centre are inverse operations. -/
def centredEquiv : EvenCentred ≃ OddCentred where
  toFun x := ⟨(insert x.val.2 x.val.1,x.val.2), (x.property.2.completion x.property.1).2,
    x.property.2.insert⟩
  invFun y := ⟨(y.val.1.erase y.val.2,y.val.2),
    y.property.1.erase_even (y.property.2.mem_of_odd y.property.1.odd),y.property.2.erase⟩
  left_inv x := Subtype.ext (Prod.ext (erase_insert (x.property.2.notMem_of_even x.property.1.even)) rfl)
  right_inv y := Subtype.ext (Prod.ext (insert_erase (y.property.2.mem_of_odd y.property.1.odd)) rfl)

theorem symmetric_erase_image (hp : Critical P) (hq : Critical Q)
    (h : SymmetricAt P o) (g : SymmetricAt Q o') (F : PlaneMap) :
    (P.erase o).image F = Q.erase o' ↔ P.image F = Q := by
  have ho := h.mem_of_odd hp.odd
  have hu := g.mem_of_odd hq.odd
  constructor
  · intro he
    have hf : F o = o' := (he ▸ h.erase.image F : SymmetricAt (Q.erase o') (F o)).unique
      g.erase (hq.erase_even hu).nonempty
    calc
      _ = (insert o (P.erase o)).image F := by rw [insert_erase ho]
      _ = _ := by rw [image_insert,he,hf,insert_erase hu]
  intro he
  have hf : F o = o' := (he ▸ h.image F : SymmetricAt Q (F o)).unique g ⟨o',hu⟩
  rw [image_erase F.injective,he,hf]

theorem symmetric_insert_image (hp : EvenCritical P) (hq : EvenCritical Q)
    (h : SymmetricAt P o) (g : SymmetricAt Q o') (F : PlaneMap) :
    (insert o P).image F = insert o' Q ↔ P.image F = Q := by
  have he := symmetric_erase_image (h.completion hp).2 (g.completion hq).2 h.insert g.insert F
  rwa [erase_insert (h.notMem_of_even hp.even),erase_insert (g.notMem_of_even hq.even),iff_comm] at he

end Directions.Critical
