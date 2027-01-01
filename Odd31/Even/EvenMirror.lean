/-
Few Directions Project. Apache-2.0.
-/
module

public import Critical31.Spokes.CentrexSymmetry

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.Critical

open Complex

variable {P Q R : Finset ℂ} {o o' a b x y z : ℂ} {F G : PlaneMap}

/-- Symmetry about a prescribed point, with no membership hypothesis. -/
def SymmetricAt (P : Finset ℂ) (o : ℂ) : Prop := ∀ z ∈ P, o+o-z ∈ P

theorem mirror_fixed : o+o-z=z ↔ o=z := by
  constructor
  · intro h
    have hh : (2:ℕ) • (o-z) = 0 := by rw [two_nsmul]; linear_combination h
    exact sub_eq_zero.mp ((smul_eq_zero.mp hh).resolve_left (by decide))
  rintro rfl
  abel

namespace SymmetricAt

theorem image (h : SymmetricAt P o) (F : PlaneMap) : SymmetricAt (P.image F) (F o) := by
  intro z hz
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hz
  have he : F (o+o-x) = F o+F o-F x := by
    rw [affine_linear F (o+o-x),map_sub,map_add,affine_linear F o,affine_linear F x]
    abel
  exact mem_image.mpr ⟨_,h x hx,he⟩

theorem insert (h : SymmetricAt P o) : SymmetricAt (insert o P) o := by
  intro z hz
  rcases mem_insert.mp hz with rfl|hz
  · rw [add_sub_cancel_right]
    exact mem_insert_self _ _
  exact mem_insert_of_mem (h _ hz)

theorem erase (h : SymmetricAt P o) : SymmetricAt (P.erase o) o := by
  intro z hz
  obtain ⟨hn,hz⟩ := mem_erase.mp hz
  exact mem_erase.mpr ⟨fun he => hn (by linear_combination -he),h _ hz⟩

theorem sum (h : SymmetricAt P o) : ∑ z ∈ P, z = P.card • o := by
  let f : ℂ → ℂ := fun z => o+o-z
  have hi : Function.Injective f := fun _ _ he => sub_right_inj.mp he
  have he : P.image f = P := by
    apply eq_of_subset_of_card_le
    · intro z hz
      obtain ⟨x,hx,rfl⟩ := mem_image.mp hz
      exact h x hx
    rw [card_image_of_injective _ hi]
  have hs : ∑ z ∈ P, (o+o-z) = ∑ z ∈ P, z := by
    have hh := congrArg (fun Q : Finset ℂ => ∑ z ∈ Q, z) he
    simpa only [sum_image hi.injOn] using hh
  rw [sum_sub_distrib,sum_const,smul_add] at hs
  have hh : (2:ℕ) • (∑ z ∈ P, z - P.card • o) = 0 := by
    rw [two_nsmul]
    linear_combination -hs
  exact sub_eq_zero.mp ((smul_eq_zero.mp hh).resolve_left (by decide))

theorem unique (h : SymmetricAt P o) (g : SymmetricAt P o') (hp : P.Nonempty) : o=o' := by
  have he : P.card • (o-o') = 0 := by rw [smul_sub,←h.sum,←g.sum,sub_self]
  exact sub_eq_zero.mp ((smul_eq_zero.mp he).resolve_left (card_pos.mpr hp).ne')

theorem even_of_notMem (h : SymmetricAt P o) (hn : o ∉ P) : Even P.card := by
  induction P using Finset.strongInductionOn with
  | _ P ih =>
    rcases P.eq_empty_or_nonempty with he|⟨x,hx⟩
    · simp [he]
    let y := o+o-x
    have hy : y ∈ P := h x hx
    have he : y ≠ x := fun hh => hn ((mirror_fixed.mp hh).symm ▸ hx)
    let S := (P.erase x).erase y
    have hs : S ⊂ P := Finset.ssubset_of_subset_of_ssubset (erase_subset _ _) (erase_ssubset hx)
    have hg : SymmetricAt S o := by
      intro z hz
      obtain ⟨hzy,hz⟩ := mem_erase.mp hz
      obtain ⟨hzx,hz⟩ := mem_erase.mp hz
      refine mem_erase.mpr ⟨fun he => hzx (sub_right_inj.mp he),mem_erase.mpr ⟨?_,h _ hz⟩⟩
      intro he
      apply hzy
      unfold y
      linear_combination -he
    have hc := card_erase_add_one hx
    have hc' : S.card+1 = (P.erase x).card := card_erase_add_one (mem_erase.mpr ⟨he,hy⟩)
    obtain ⟨k,hk⟩ := ih S hs hg (fun hm => hn (hs.1 hm))
    exact ⟨k+1,by omega⟩

theorem mem_of_odd (h : SymmetricAt P o) (hp : Odd P.card) : o ∈ P := by
  by_contra hn
  exact (Nat.not_even_iff_odd.mpr hp) (h.even_of_notMem hn)

theorem notMem_of_even (h : SymmetricAt P o) (hp : Even P.card) : o ∉ P := by
  intro ho
  obtain ⟨k,hk⟩ := h.erase.even_of_notMem (notMem_erase _ _)
  obtain ⟨m,hm⟩ := hp
  have := card_erase_add_one ho
  omega

end SymmetricAt

end Directions.Critical
