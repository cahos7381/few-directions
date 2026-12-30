module

public import Lift30.Background.Rigidity.SharpCoverQuints

/-!
# The exact expansion of the fivefold representation count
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
theorem quint_rows (A : Finset G) (z : G) :
    (quints A z).card=∑ a∈A, ∑ b∈A, (triples A (z/(a*b))).card := by
  rw [card_eq_sum_card_fiberwise (s:=quints A z) (t:=A ×ˢ A)
    (f:=fun p => (p.1,p.2.1)) (by
      rintro ⟨a,b,c,d,e⟩ hp
      obtain ⟨ha,hb,-⟩ := quint_mem.mp hp
      exact mem_product.mpr ⟨ha,hb⟩),sum_product]
  refine sum_congr rfl fun a ha => sum_congr rfl fun b hb => ?_
  refine card_bij' (fun p _ => p.2.2) (fun p _ => (a,b,p)) ?_ ?_ ?_ ?_
  · rintro ⟨x,y,c,d,e⟩ hp
    obtain ⟨hp₁,he⟩ := mem_filter.mp hp
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj (show (x,y)=(a,b) from he)
    obtain ⟨-,-,hc,hd,he,hh⟩ := quint_mem.mp hp₁
    exact triple_mem.mpr ⟨hc,hd,he,by
      rw [eq_comm,div_eq_iff_eq_mul,mul_comm,mul_assoc];exact hh.symm⟩
  · rintro ⟨c,d,e⟩ hp
    obtain ⟨hc,hd,he,hh⟩ := triple_mem.mp hp
    exact mem_filter.mpr ⟨quint_mem.mpr ⟨ha,hb,hc,hd,he,by
      rw [hh,←mul_assoc,mul_div_cancel]⟩,rfl⟩
  · rintro ⟨x,y,c,d,e⟩ hp
    have ht : (x,y)=(a,b) := (mem_filter.mp hp).2
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj ht
    rfl
  intro p _
  rfl

def constant5 (n q : ℕ) := 2*n^3+2*n^2+2*n+2*n*q

theorem Hollow.five_row (f : Hollow A) (hi : SqInj A) (hz : z∈restricted A) :
    (quints A z).card=constant5 A.card (2*lost A)+
      2*(2*lost A)*mixed A z+fourth A z+(if z∈A then 2*lost A*(2*lost A+1) else 0) := by
  let g := fun t => (triples A (z/t)).card
  have ht (x) (hx : x∈A) : g (x*x)=
      2*A.card+mixed A (z/(x*x))+(if z/(x*x)∈A then 2*lost A else 0) :=
    f.eqn (f.group.div_mem hz (f.group.mul_mem (f.sub hx) (f.sub hx)))
  have hu : (∑ x∈A, if z/(x*x)∈A then 2*lost A else 0)=mixed A z*(2*lost A) := by
    rw [←sum_filter,sum_const,smul_eq_mul];rfl
  have hv : g 1=2*A.card+mixed A z+(if z∈A then 2*lost A else 0) := by
    unfold g
    rw [div_one,f.eqn hz]
  rw [quint_rows,f.pair_row g,show (∑ t∈restricted A, g t)=A.card^3 from f.sweep hz,
    sum_congr rfl ht,sum_add_distrib,sum_add_distrib,sum_const,smul_eq_mul,hu,
    f.mixed_row hi hz,hv]
  unfold constant5
  split <;> ring

end Pressure.Cover

end Directions
