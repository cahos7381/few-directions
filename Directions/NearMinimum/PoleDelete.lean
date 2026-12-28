module

public import Directions.NearMinimum.Solo

/-!
# Removing a single vertex from a tangent construction

With one pole, removing an interior vertex loses exactly its spoke.
With opposite poles that spoke is repeated on the other side.
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

open Chord

variable {h r n k : ℕ} {x t p : ℂ}

theorem old_after_erase (hh : 4 < h) (hx : x ∈ roots h) :
    codes ((roots h).erase x) = codes (roots h) := by
  have h0 : 0 < h := by omega
  have hv : OneLayer ((roots h).erase x) h := OneLayer.of_dense h0 (erase_subset ..)
    (by rw [card_erase_of_mem hx, card_roots h0];omega)
  exact hv.dirs.trans (OneLayer.of_dense h0 (Subset.refl (roots h))
    (by rw [card_roots h0];omega)).dirs.symm

theorem Solo.Valid.lose_spoke (v : Solo.Valid h p) (hh : 4 < h)
    (hx : x ∈ innerPoints (Solo.config h p)) :
    codes ((Solo.config h p).erase x) = (codes (Solo.config h p)).erase (fan p x) := by
  rw [v.inner_eq,Twin.mem_arc] at hx
  have hx' := hx.1
  have hn : p ≠ x := fun e => v.not_mem (e.symm ▸ hx')
  have hpx : p ∉ (roots h).erase x := fun h => v.not_mem (mem_erase.mp h).2
  have hf : fan p x ∉ codes (roots h) := by
    intro he
    exact hx.2.ne ((contact (roots_unit v.pos hx')).mp ((v.old_iff hx').mp he)).symm
  rw [Solo.config,erase_insert_of_ne hn,codes_insert hpx,old_after_erase hh hx',
    codes_insert v.not_mem,erase_union_distrib,erase_eq_of_notMem hf]
  congr 1
  ext y
  constructor
  · intro hy
    obtain ⟨z,hz,rfl⟩ := mem_image.mp hy
    obtain ⟨hne,hz⟩ := mem_erase.mp hz
    exact mem_erase.mpr ⟨fun e => hne (v.injective hz hx' e),mem_image_of_mem _ hz⟩
  intro hy
  obtain ⟨hne,hy⟩ := mem_erase.mp hy
  obtain ⟨z,hz,rfl⟩ := mem_image.mp hy
  exact mem_image_of_mem _ (mem_erase.mpr ⟨ne_of_apply_ne _ hne,hz⟩)

theorem Solo.Valid.after_delete (v : Solo.Valid h p) (hh : 4 < h)
    (hx : x ∈ innerPoints (Solo.config h p)) :
    (lines ((Solo.config h p).erase x)).card + 3 = 2*h := by
  have hpx : fan p x ∈ codes (Solo.config h p) := by
    rw [Solo.config,codes_insert v.not_mem]
    rw [v.inner_eq] at hx
    exact mem_union_right _ (mem_image_of_mem _ (Twin.mem_arc.mp hx).1)
  rw [card_lines,v.lose_spoke hh hx,card_erase_of_mem hpx,←card_lines]
  have hc := v.direction_count
  rw [v.card] at hc
  omega

theorem Twin.Valid.keep_spoke (v : Twin.Valid h p) (hh : 4 < h) (hx : x ∈ roots h) :
    codes ((Twin.config h p).erase x) = codes (Twin.config h p) := by
  apply Subset.antisymm (codes_mono (erase_subset ..))
  have hmem : -x ∈ (roots h).erase x := mem_erase.mpr
    ⟨fun e => unit_ne (roots_unit v.pos hx) (neg_eq_self.mp e),v.neg hx⟩
  have he : codes (insert x ((roots h).erase x)) = codes ((roots h).erase x) := by
    rw [insert_erase hx,old_after_erase hh hx]
  have hp : p ∈ (Twin.config h p).erase x := mem_erase.mpr
    ⟨fun e => v.not_mem (e.symm ▸ hx),Twin.pos_mem⟩
  have hn : -p ∈ (Twin.config h p).erase x := mem_erase.mpr
    ⟨fun e => v.off (by rw [← norm_neg,e,roots_unit v.pos hx]),Twin.neg_mem⟩
  have hs : (roots h).erase x ⊆ (Twin.config h p).erase x := erase_subset_erase _ Twin.sub
  have h := Filling.no_new_codes hs hmem he hp hn
  rwa [insert_erase hx,codes_insert v.not_mem,v.dirs,←v.codes_eq] at h

theorem Twin.Valid.after_delete (v : Twin.Valid h p) (hh : 4 < h) (hx : x ∈ roots h) :
    (lines ((Twin.config h p).erase x)).card+4 = 2*((Twin.config h p).erase x).card := by
  rw [card_lines,v.keep_spoke hh hx,←card_lines,card_erase_of_mem (Twin.sub hx)]
  have := v.direction_count
  omega

end Directions
