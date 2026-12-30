module

public import Lift30.Background.Rigidity.SharpCoverStable

/-!
# A weighted pair count for arbitrary functions on a full subgroup
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace Pressure.Cover

open scoped Classical Pointwise
open Energy Incidence CompleteViews.Rates
variable {G : Type*} [CommGroup G] [DecidableEq G] {A B : Finset G} {x y z : G}
  {k a b n m N u v w h t : ℕ}
variable {c d p q : G} {l i j : ℕ}
variable {H X Y U V : Finset G}
theorem ordered_pairs (A : Finset G) (z : G) :
    ((A ×ˢ A).filter fun p => p.1*p.2=z).card=s A z := by
  unfold s
  refine card_bij' (fun p _ => p.1) (fun x _ => (x,x⁻¹*z)) ?_ ?_ ?_ ?_
  · rintro ⟨x,y⟩ h
    obtain ⟨hp,hz⟩ := mem_filter.mp h
    obtain ⟨hx,hy⟩ := mem_product.mp hp
    exact mem_filter.mpr ⟨hx,mem_translate_iff.mpr ⟨y,hy,hz⟩⟩
  · intro x hx
    obtain ⟨hx,hh⟩ := mem_filter.mp hx
    exact mem_filter.mpr ⟨mem_product.mpr ⟨hx,mem_translate_inv.mp hh⟩,mul_inv_cancel_left ..⟩
  · rintro ⟨x,y⟩ h
    have hh : x*y=z := (mem_filter.mp h).2
    simp [←hh]
  intro x _
  rfl

theorem Hollow.pair_row (f : Hollow A) (g : G → ℕ) :
    (∑ x∈A, ∑ y∈A, g (x*y))=2*(∑ z∈restricted A, g z)+
      (∑ x∈A, g (x*x))+2*lost A*g 1 := by
  have hv (p : G × G) (hp : p∈A ×ˢ A) : p.1*p.2∈restricted A := by
    obtain ⟨h₁,h₂⟩ := mem_product.mp hp
    exact f.group.mul_mem (f.sub h₁) (f.sub h₂)
  have ht (x) (hx : x∈A) : x*x∈restricted A := f.group.mul_mem (f.sub hx) (f.sub hx)
  have hh := sum_fiberwise_of_maps_to' (g:=fun p : G×G => p.1*p.2) hv g
  have hs := sum_fiberwise_of_maps_to' (g:=fun x => x*x) ht g
  simp only [sum_const,smul_eq_mul,ordered_pairs,sum_product] at hh
  simp only [sum_const,smul_eq_mul] at hs
  change (∑ x∈restricted A, diag A x*g x)=_ at hs
  have he (z) (hz : z∈restricted A) : s A z*g z=
      2*g z+diag A z*g z+(if z=1 then 2*lost A*g 1 else 0) := by
    by_cases hn : z=1
    · rw [hn,density,ite_eq_left f.group.one_mem,f.axis₁.central,ite_eq_left rfl];ring
    rw [f.off hz hn,ite_eq_right hn];ring
  rw [←hh,sum_congr rfl he,sum_add_distrib,sum_add_distrib,hs,←mul_sum,sum_ite_eq',
    ite_eq_left f.group.one_mem]

omit [DecidableEq G] in
theorem transport_sum (hh : IsFiniteSubgroup H) (hz : z∈H) (g : G → ℕ) :
    (∑ x∈H, g (z/x))=∑ y∈H, g y := by
  refine sum_nbij' (fun x => z/x) (fun y => z/y)
    (fun _ hx => hh.div_mem hz hx) (fun _ hy => hh.div_mem hz hy)
    (fun _ _ => div_div_cancel ..) (fun _ _ => div_div_cancel ..) (fun _ _ => rfl)

theorem Hollow.sweep (f : Hollow A) (hz : z∈restricted A) :
    (∑ x∈restricted A, (triples A (z/x)).card)=A.card^3 := by
  rw [transport_sum f.group hz (fun x => (triples A x).card)]
  have hh (x) (hx : x∈restricted A) : (triples A x).card=
      2*A.card+mixed A x+(if x∈A then 2*lost A else 0) := f.eqn hx
  rw [sum_congr rfl hh,sum_add_distrib,sum_add_distrib,f.total,sum_ite_mem,
    inter_eq_right.mpr f.sub,sum_const,sum_const,smul_eq_mul,smul_eq_mul]
  nlinarith [congrArg (·*A.card) (budget A)]

theorem Hollow.sq_sweep (f : Hollow A) (hi : SqInj A) (hz : z∈restricted A) :
    (∑ x∈restricted A, if z/(x*x)∈A then 1 else 0)=A.card := by
  let g : G → ℕ := fun x => if x∈A then 1 else 0
  have he : (restricted A).image (fun x => x*x)=restricted A :=
    eq_of_subset_of_card_le (image_subset_iff.mpr fun _ hx => f.group.mul_mem hx hx)
      (card_image_of_injOn hi).ge
  have ht := sum_image (f:=fun x => g (z/x)) (g:=fun x => x*x) (s:=restricted A) hi
  rw [he,transport_sum f.group hz g] at ht
  rw [←ht]
  simp [g,inter_eq_right.mpr f.sub]

end Pressure.Cover

end Directions
