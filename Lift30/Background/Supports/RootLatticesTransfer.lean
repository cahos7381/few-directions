module

public import Lift30.Background.Supports.RootLatticesImages

/-!
# Realizing prescribed weights of the correct finite order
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
theorem values_mem [DecidableEq W] (w : Fin r → W) (i : Fin r) :
    ofAdd (w i)∈values w := mem_image.mpr ⟨(i,true),mem_univ _,rfl⟩

theorem Tiling.mark_mem (f : Tiling L) (i : Fin r) : ofAdd (marks L i)∈residues L :=
  f.marks_sub (values_mem ..)

theorem mark_ne (f : Tiling L) (hn : 2≤r) (i : Fin r) : marks L i≠0 := by
  intro h
  have hv := f.tip_inj hn
  have hu : AddMonoidHom.toMultiplicative (doubleQ L) (tip (i,true))=1 := congrArg ofAdd h
  have ht := hv (tip_mem (i,true)) (tip_mem (i,false))
    (by rw [show tip (i,false)=(tip (i,true))⁻¹ from tip_neg i true,map_inv,hu,inv_one])
  have := Shell.tip_inj ht
  simp at this

theorem mapped_values [DecidableEq K] [DecidableEq W] (w : Fin r → W)
    (g : W →+ K) :
    values (fun i => g (w i))=(values w).image (AddMonoidHom.toMultiplicative g) := by
  rw [values,values,image_image]
  apply image_congr
  rintro ⟨i,b⟩ _
  cases b
  · exact congrArg ofAdd (map_neg g (w i)).symm
  rfl

theorem Tiling.express [Fintype W] [DecidableEq W] (f : Tiling L) (hn : 2≤r)
    (w : Fin r → W) (hw : Fintype.card W=1+2*r*(r-1))
    (g : W →+ (Grid r ⧸ L)) (he : ∀ i, marks L i=g (w i)) :
    L=Shell.lattice w ∧ (restricted (values w)).card=Fintype.card W := by
  have hh := mapped_subset (values w) (AddMonoidHom.toMultiplicative g)
  have ht : values (marks L)=(values w).image (AddMonoidHom.toMultiplicative g) :=
    (congrArg values (funext he)).trans (mapped_values ..)
  rw [←ht,f.marks_full hn] at hh
  have h₁ := card_le_card hh
  rw [f.size (by omega),←hw] at h₁
  have h₂ := card_le_univ (restricted (values w))
  rw [Fintype.card_multiplicative] at h₂
  have hs := card_image_le (s:=restricted (values w)) (f:=AddMonoidHom.toMultiplicative g)
  have hv := card_image_iff.mp (hs.antisymm (h₂.trans h₁))
  have hu : restricted (values w)=univ :=
    eq_univ_of_card _ (by rw [Fintype.card_multiplicative];omega)
  have hg : Function.Injective g := by
    intro x y hx
    rw [hu,coe_univ,Set.injOn_univ] at hv
    exact ofAdd.injective (hv (a₁:=ofAdd x) (a₂:=ofAdd y) (congrArg ofAdd hx))
  have hm (v : Grid r) : weight (marks L) v=g (weight w v) := by
    change (∑ i, v i • marks L i)=g (∑ i, v i • w i)
    rw [map_sum]
    exact sum_congr rfl fun i _ => by rw [he,map_zsmul]
  refine ⟨?_,by omega⟩
  rw [f.lattice (by omega)]
  ext v
  change (_ ∧ weight (marks L) v=0) ↔ (_ ∧ weight w v=0)
  rw [hm,map_eq_zero_iff g hg]

end Shell

end Directions
