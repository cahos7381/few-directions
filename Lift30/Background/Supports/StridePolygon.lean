module

public import Lift30.Background.Supports.StrideSpan

/-!
# Transfer to the requested polygon without modular collisions
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace Turn.Run

open scoped Classical Pointwise
open Wiring Turn Phase Turn.Shapes Turn.Petals Turn.Critical
variable {P Q S V R : Finset ℂ} {F L : PlaneMap} {A B C D : Finset ℕ}
  {g α β x y : ℂ} {a b c d e f i j k l h n m N r t p q u v w : ℕ}
variable {M : ℕ}

/-- Any first t powers of the primitive root are required in the sample. -/
def Has (g : ℂ) (N n m t : ℕ) :=
  ∃ S : Finset ℂ, S⊆roots N ∧ arc g t⊆S ∧ S.card=n ∧ (lines S).card=m

theorem exact (ht : 2≤t) (hn : 5≤S.card) (hp : 0<N) (hg : IsPrimitiveRoot g N)
    (hs : S⊆roots N) (ha : arc g t⊆S) : ExactOrder S N := by
  refine ⟨hp,fun j hj => ⟨?_,(plain_fit hs).more hp hj⟩⟩
  rintro ⟨L,hL⟩
  exact need_factor hj hn (fun _ hx => roots_unit hp (hs hx)) hg
    (ha (mem_arc.mpr ⟨0,by omega,pow_zero _⟩)) (ha (mem_arc.mpr ⟨1,ht,pow_one _⟩)) hL

theorem lift (hp : 0<N) (hg : IsPrimitiveRoot g N)
    (ha : ∀ i∈A, i<N) :
    products (A.image (g^·))=(sums A).image (g^·) := by
  have hu : UnitSet (A.image (g^·)) := by
    intro z hz
    obtain ⟨i,-,rfl⟩ := mem_image.mp hz
    exact roots_unit hp (power_root hp hg.pow_eq_one i)
  ext z
  rw [mem_products hu,mem_image]
  constructor
  · rintro ⟨x,hx,y,hy,hn,rfl⟩
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hy
    exact ⟨i+j,sum_mem hi hj (ne_of_apply_ne (g^·) hn),pow_add ..⟩
  rintro ⟨i,hi,rfl⟩
  obtain ⟨a,ha',b,hb,hn,rfl⟩ := mem_sums.mp hi
  exact ⟨_,mem_image_of_mem _ ha',_,mem_image_of_mem _ hb,
    fun he => hn (hg.pow_inj (ha _ ha') (ha _ hb) he),(pow_add ..).symm⟩

theorem IntegerModel.polygon (f : IntegerModel A n m t N) (hp : 0<N)
    (hg : IsPrimitiveRoot g N) : Has g N n m t := by
  have hl : ∀ i∈A, i<N := fun i hi => by have := f.narrow _ hi;omega
  have hh (i) (hi : i∈sums A) : i<N := by
    obtain ⟨a,ha,b,hb,-,rfl⟩ := mem_sums.mp hi
    have := f.narrow _ ha
    have := f.narrow _ hb
    omega
  refine ⟨A.image (g^·),image_subset_iff.mpr (fun i _ => power_root hp hg.pow_eq_one i),
    image_mono _ f.start,?_,?_⟩
  · exact (card_image_of_injOn (fun _ hi _ hj => hg.pow_inj (hl _ hi) (hl _ hj))).trans f.size
  rw [card_lines,←prod_card,lift hp hg hl]
  exact (card_image_of_injOn (fun _ hi _ hj => hg.pow_inj (hh _ hi) (hh _ hj))).trans f.target

theorem realize (ht : 2≤t) (hn : t≤n) (hl : 2*n≤m+3)
    (hu : m+(t-2).choose 2≤n.choose 2) (hN : limit n t≤N)
    (hg : IsPrimitiveRoot g N) : Has g N n m t := by
  obtain ⟨_,f⟩ := integer_model ht hn hl hu hN
  exact f.polygon (by have := limit_lower n t;omega) hg

end Turn.Run

end Directions
