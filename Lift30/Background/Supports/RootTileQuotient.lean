module

public import Lift30.Background.Supports.RootTileSupport

/-!
# Residues of a tiling by translates in the even coordinate sum lattice
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace Shell

open scoped Classical Pointwise
open Pressure Pressure.Cover
open Multiplicative
variable {r : ℕ}
variable {v b : Grid r} {L : AddSubgroup (Grid r)}
structure Tiling (L : AddSubgroup (Grid r)) : Prop where
  sub : L≤evenGrid r
  rep : ∀ v∈evenGrid r, ∃! b, b∈tile r ∧ v-b∈L

theorem tiling_iff :
    Tiling L ↔ L≤evenGrid r ∧ ∀ v∈evenGrid r, ∃! a, a∈L ∧ v-a∈tile r := by
  constructor
  · intro h
    refine ⟨h.sub,?_⟩
    intro v hv
    obtain ⟨b,⟨hb,hl⟩,hu⟩ := h.rep v hv
    refine ⟨v-b,⟨hl,by rwa [sub_sub_cancel]⟩,?_⟩
    rintro a ⟨ha,hh⟩
    have he := hu (v-a) ⟨hh,by rwa [sub_sub_cancel]⟩
    rw [←he,sub_sub_cancel]
  rintro ⟨hs,h⟩
  refine ⟨hs,?_⟩
  intro v hv
  obtain ⟨a,⟨ha,hl⟩,hu⟩ := h v hv
  refine ⟨v-a,⟨hl,by rwa [sub_sub_cancel]⟩,?_⟩
  rintro b ⟨hb,hh⟩
  have he := hu (v-b) ⟨hh,by rwa [sub_sub_cancel]⟩
  rw [←he,sub_sub_cancel]

def residue (L : AddSubgroup (Grid r)) : Multiplicative (Grid r) →* Multiplicative (Grid r ⧸ L) :=
  AddMonoidHom.toMultiplicative (QuotientAddGroup.mk' L)

theorem residue_eq {x y : Multiplicative (Grid r)} :
    residue L x=residue L y ↔ toAdd x-toAdd y∈L := by
  change ofAdd (QuotientAddGroup.mk' L (toAdd x))=
    ofAdd (QuotientAddGroup.mk' L (toAdd y)) ↔ _
  rw [ofAdd.injective.eq_iff]
  exact QuotientAddGroup.eq_iff_sub_mem

theorem Tiling.unique (f : Tiling L) (hn : 0<r) :
    Set.InjOn (residue L) (↑(restricted (tips r))) := by
  intro x hx y hy he
  have ha : toAdd x∈tile r := mem_image_of_mem _ hx
  have hb : toAdd y∈tile r := mem_image_of_mem _ hy
  apply toAdd.injective
  exact (f.rep _ (tile_sub hn ha)).unique ⟨ha,by simp⟩ ⟨hb,residue_eq.mp he⟩

def residues (L : AddSubgroup (Grid r)) :=
  (restricted (tips r)).image (residue L)

theorem Tiling.maps (f : Tiling L) (hv : v∈evenGrid r) :
    residue L (ofAdd v)∈residues L := by
  obtain ⟨b,⟨hb,hl⟩,-⟩ := f.rep v hv
  obtain ⟨y,hy,rfl⟩ := mem_image.mp hb
  exact mem_image.mpr ⟨y,hy,(residue_eq.mpr hl).symm⟩

theorem Tiling.subgroup (f : Tiling L) (hn : 0<r) : IsFiniteSubgroup (residues L) := by
  refine ⟨mem_image.mpr ⟨1,product_one hn,map_one _⟩,?_,?_⟩
  · intro x y hx hy
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hx
    obtain ⟨b,hb,rfl⟩ := mem_image.mp hy
    rw [←map_mul]
    exact f.maps ((evenGrid r).add_mem (tile_sub hn (mem_image_of_mem _ ha))
      (tile_sub hn (mem_image_of_mem _ hb)))
  intro x hx
  obtain ⟨a,ha,rfl⟩ := mem_image.mp hx
  rw [←map_inv]
  exact f.maps ((evenGrid r).neg_mem (tile_sub hn (mem_image_of_mem _ ha)))

theorem Tiling.bound (f : Tiling L) (hr : 4≤r) :
    r=4 ∧ (residues L).card=25 ∧ ∀ v∈evenGrid r, (5:ℕ) • v∈L := by
  have hn : 0<r := by omega
  have hi := f.unique hn
  obtain ⟨hv,hh,ht⟩ := collapse (residue L) (by rw [tip_card];omega : 8≤(tips r).card)
    (tips_budget hn) hi (f.subgroup hn)
  rw [tip_card] at hv
  refine ⟨by omega,by rw [residues,card_image_of_injOn hi,hh],?_⟩
  intro v ha
  obtain ⟨x,hx,he⟩ := mem_image.mp (f.maps ha)
  have hu := ht x hx
  rw [he,←map_pow,←map_one (residue L),residue_eq] at hu
  change (5:ℕ) • v-0∈L at hu
  rwa [sub_zero] at hu

end Shell

end Directions
