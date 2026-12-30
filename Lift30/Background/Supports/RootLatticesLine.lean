module

public import Lift30.Background.Supports.RootLatticesTransfer

/-!
# Coordinates on a cyclic subgroup of prime order
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace Shell

open scoped Classical Pointwise
open Pressure Pressure.Cover Multiplicative
variable {r p : ℕ} {L : AddSubgroup (Grid r)} {K : Type*} [AddCommGroup K]
  {W : Type*} [AddCommGroup W] {v : Grid r} {i j : Fin r}
def lineMap (x : K) (h : p • x=0) : ZMod p →+ K :=
  ZMod.lift p ⟨zmultiplesHom K x,by rw [zmultiplesHom_apply,natCast_zsmul];exact h⟩

theorem lineMap_one (x : K) (h : p • x=0) : lineMap x h 1=x := by
  unfold lineMap
  rw [←Int.cast_one (R:=ZMod p),ZMod.lift_coe]
  simp

theorem lineMap_nat (x : K) (h : p • x=0) (k : ℕ) :
    lineMap x h k=k • x := by
  rw [show (k:ZMod p)=k • (1:ZMod p) by simp,map_nsmul,lineMap_one]

theorem prime_generator (H : Finset (Multiplicative K)) (hg : IsFiniteSubgroup H)
    (hp : p.Prime) (hs : H.card=p) (x : K) (hx : ofAdd x∈H) (hn : x≠0) :
    ∃ g : ZMod p →+ K, g 1=x ∧ ∀ y, ofAdd y∈H → ∃ a, g a=y := by
  let _ : Fact (p.Prime) := ⟨hp⟩
  have hh : ofAdd x∈hg.subgroup := hx
  have hm := pow_card_eq_one' (x:=(⟨ofAdd x,hh⟩ : hg.subgroup))
  rw [subgroup_card,hs] at hm
  have ht : (ofAdd x)^p=1 := congrArg Subtype.val hm
  have ho := orderOf_eq_prime ht (show ofAdd x≠1 from fun h => hn (ofAdd.injective h))
  have hi : Set.InjOn (fun i : ℕ => (ofAdd x)^i) (↑(range p)) :=
    pow_injOn_Iio_orderOf.mono (fun _ hi => by rw [Set.mem_Iio,ho];exact mem_range.mp hi)
  have he : (range p).image (fun i => (ofAdd x)^i)=H := by
    apply eq_of_subset_of_card_le (image_subset_iff.mpr (fun i _ => hg.subgroup.pow_mem hh i))
    rw [card_image_of_injOn hi,card_range,hs]
  have h₀ : p • x=0 := congrArg toAdd ht
  refine ⟨lineMap x h₀,lineMap_one x h₀,?_⟩
  intro y hy
  obtain ⟨i,-,hi⟩ := mem_image.mp (he.symm.subset hy)
  exact ⟨i,(lineMap_nat x h₀ i).trans (ofAdd.injective hi)⟩

theorem Tiling.prime_weights (f : Tiling L) (hn : 2≤r) (hp : p.Prime)
    (he : 1+2*r*(r-1)=p) (i : Fin r) :
    ∃ w : Fin r → ZMod p, w i=1 ∧ L=Shell.lattice w ∧ (restricted (values w)).card=p := by
  let _ : NeZero p := ⟨hp.ne_zero⟩
  have hs : (residues L).card=p := (f.size (by omega)).trans he
  obtain ⟨g,hg,ht⟩ := prime_generator _ (f.subgroup (by omega)) hp hs _
    (f.mark_mem i) (mark_ne f hn i)
  have h (j : Fin r) : ∃ a, marks L j=g a ∧ (j=i → a=1) := by
    by_cases hu : j=i
    · subst j;exact ⟨1,hg.symm,fun _ => rfl⟩
    obtain ⟨a,ha⟩ := ht _ (f.mark_mem j)
    exact ⟨a,ha.symm,fun hn => (hu hn).elim⟩
  choose w hw hh using h
  have h₁ := f.express hn w (by rw [ZMod.card,he]) g hw
  rw [ZMod.card] at h₁
  exact ⟨w,hh i rfl,h₁⟩

end Shell

end Directions
