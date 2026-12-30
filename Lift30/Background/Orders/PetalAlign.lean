module

public import Lift30.Background.Orders.PetalEndpoints

/-!
# Moving a prescribed pair of labels to the first two slopes
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace Turn.Petals

open scoped Classical Pointwise
open Wiring Turn Phase Shapes
variable {P Q R S V W : Finset ℂ} {F L : PlaneMap} {A B C X Y H : Finset ℂˣ}
    {s t d x y z v w : ℂˣ} {a b : ℝ} {g p q u : ℂ}
    {i j k l n h m r N : ℕ}


theorem loose_label (hP : Regular P) (hu : UnitSet (P.image F)) (ha : At P i a) :
    (loose (P.image F) (label F a)).card=(Wiring.holes P i).card := by
  have hh := tally_label hP hu ha
  have ht : tally (P.image F) (label F a)+(loose (P.image F) (label F a)).card=P.card := by
    rw [tally,loose]
    unfold pairedAt
    rw [card_filter_add_card_filter_not,card_image_of_injective _ F.injective]
  omega

variable {w₀ : ℂ} {c : ℝ}
theorem assigned (f : Align N Q F a b j w₀ L) (he : P.image L⊆roots N)
    (hp : w₀^2*(label F c : ℂ)∈products (P.image L)) : c∈slopeSet P := by
  have hu : UnitSet (P.image L) := fun _ hx => roots_unit f.pos (he hx)
  obtain ⟨x,hx,y,hy,hn,hm⟩ := (mem_products hu).mp hp
  obtain ⟨u,hu,rfl⟩ := mem_image.mp hx
  obtain ⟨v,hv,rfl⟩ := mem_image.mp hy
  have hne := ne_of_apply_ne L hn
  have hh := (f.label_eq he hu hv hne).trans hm
  have h₁ := label_inj F (Units.ext (mul_left_cancel₀ (unit_ne (roots_unit f.pos f.power)) hh))
  rw [←h₁]
  exact Edge.mem (show Edge P (tick P u v) u v from ⟨hu,hv,hne,rfl⟩)

theorem align_pair (f : Align N Q F a b j w₀ L) (he : P.image L=S)
    (hs : S⊆roots N) (hp : jump F a b^j∈products S) (ht : jump F a b^(j+1)∈products S) :
    vacancies P 0=missed S (jump F a b^j) (jump F a b^(j+1)) := by
  have hq := he.subset.trans hs
  have hr := f.regular hq
  have hu : UnitSet (P.image L) := fun _ hx => roots_unit f.pos (hq hx)
  have ha := assigned (c:=a) f hq (by rw [he,f.first];exact hp)
  have ha' : At P 0 a := at_iff.mpr ⟨ha,first_rank f.fst (f.slopes hq)⟩
  have hb := assigned (c:=b) f hq (by rw [he,f.second];exact ht)
  have hb' : At P (0+1) b := at_iff.mpr ⟨hb,second_rank f.fst f.snd (f.slopes hq) ha⟩
  have ha₀ : (label L a : ℂ)=jump F a b^j := by
    obtain ⟨x,y,hx,rfl⟩ := ha'
    rw [product_label hr hx.fst hx.snd hx.ne (hu _ (mem_image_of_mem _ hx.fst))
      (hu _ (mem_image_of_mem _ hx.snd)),←f.label_eq hq hx.fst hx.snd hx.ne,f.first]
  have hb₀ : (label L b : ℂ)=jump F a b^(j+1) := by
    obtain ⟨x,y,hx,rfl⟩ := hb'
    rw [product_label hr hx.fst hx.snd hx.ne (hu _ (mem_image_of_mem _ hx.fst))
      (hu _ (mem_image_of_mem _ hx.snd)),←f.label_eq hq hx.fst hx.snd hx.ne,f.second]
  rw [vacancies,←loose_label hr hu ha',←loose_label hr hu hb',he,ha₀,hb₀,missed]

end Turn.Petals

end Directions
