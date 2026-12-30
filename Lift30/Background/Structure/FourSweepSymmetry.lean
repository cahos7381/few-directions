module

public import Lift30.Background.Structure.FourSweepAlternatives

/-!
# The geometric dichotomy, without any finiteness assumption on the ambient order
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace Turn.Critical

open scoped Classical Pointwise
open Wiring Turn Phase Signed Turn.Petals Turn.Shapes
variable {P Q S V R : Finset ℂ} {F L : PlaneMap}
    {A B C X Y H U W T : Finset ℂˣ} {x y z p q a b c d w v t u s : ℂˣ}
    {g α β : ℂ} {i j k l h n m N r : ℕ}


def Central (P : Finset ℂ) := ∃ z : ℂ, ∀ x∈P, 2*z-x∈P

theorem central_image (he : P.image F=S) (hc : ∀ x∈S, -x∈S) : Central P := by
  let z := F.symm 0
  have hz : F z=0 := F.apply_symm_apply _
  refine ⟨z,fun x hx => ?_⟩
  have hh := hc _ (he.subset (mem_image_of_mem _ hx))
  have hl := affine_sub F (2*z-x) z
  rw [show 2*z-x-z=-(x-z) by ring,map_neg,←affine_sub,hz,sub_zero,sub_zero] at hl
  have ht : F (2*z-x)∈P.image F := he.symm.subset (by rwa [hl])
  obtain ⟨y,hy,hy'⟩ := mem_image.mp ht
  exact F.injective hy' ▸ hy

theorem central_fill (o : Completion A H X) (hh : Even H.card) (hf : A=X)
    (he : P.image F=coords A) : Even P.card ∧ Central P := by
  have hn : P.card=A.card := by rw [←card_image_of_injective P F.injective,he,card_coords]
  constructor
  · rw [hn,hf,o.size]
    exact hh.mul_left _
  apply central_image he
  have hu : (-1:ℂˣ)∈H := by
    rw [←mem_coords,o.group.coords_eq_roots,mem_roots o.positive]
    simpa using (hh.neg_one_pow (α:=ℂ))
  intro z hz
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hz
  have ht := mul_mem_mul hx hu
  rw [←o.fill,←hf,mul_neg_one] at ht
  exact mem_coords.mpr ht

theorem low_valid (hp : Regular P) (hl : vacancies P i<P.card) : i+1<(lines P).card := by
  unfold vacancies at hl
  obtain ⟨a,ha⟩ := exists_at (P:=P) (i:=i+1) (by omega)
  obtain ⟨x,y,hx,-⟩ := ha
  rw [←slope_count hp]
  exact hx.bound

theorem central_or_close (hn : 5≤P.card) (he : OnEllipse P) (hx : Set.InjOn Complex.re ↑P)
    (hm : (lines P).card+4=2*P.card) (hv : vacancies P i≤4)
    (hf : ¬FitsOrder P (lines P).card) :
    (Even P.card ∧ Central P) ∨ ExactOrder P (2*P.card-2) := by
  have hp : Regular P := ⟨he.general,hx⟩
  have hi := low_valid hp (i:=i) (by omega)
  obtain ⟨F,A,H,X,hF,h₁,f|o⟩ := dichotomy he hn hm hf
  · obtain ⟨hh,ha⟩ := four_frame f hp hm hi hv
    exact .inl (central_fill f.toCompletion (by rw [hh];decide) ha hF)
  rcases o.two_or_close h₁ hF hn hp hi hv with ⟨-,ha⟩|ht
  · exact .inl (central_fill o.toCompletion o.even ha hF)
  exact .inr ht

end Turn.Critical

end Directions
