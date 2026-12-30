module

public import Addenda.Counting.Corona28RunnerQuartic

/-!
# The three-layer extremizer allows finite and infinite steps
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate Pointwise Classical

namespace Directions.Corona

open Phase Turn Turn.Petals Turn.Shapes Turn.Rim Bands Bands.Critical

variable {U V X Y C D T S A B : Finset ℂ} {h q k r : ℕ} {a b c d g z x y : ℂ}


variable {e : ℕ} {v : ℂ}

/-- One punctured polygon and two complete translates in geometric
progression. The step v is measured after taking 2e-th powers. -/
def triple (e : ℕ) (v : ℂ) :=
  Critical.assemble (2*e) (arc v 3) 1 (hole e (Phase.target e))

def TripleForm (T : Finset ℂ) (e : ℕ) :=
  ∃ a v : ℂ, ‖a‖=1 ∧ ‖v‖=1 ∧ Distinct v 4 ∧ T=shift a (triple e v)

theorem triple_layers (hd : Distinct v 4) (e : ℕ) :
    triple e v=Phase.lift (2*e) {v,v^2}∪hole e (Phase.target e) := by
  have h₁ : v≠1 := by simpa using hd 1 (by decide) (by decide)
  have h₂ := hd 2 (by decide) (by decide)
  have hn : (1:ℂ)∉({v,v^2} : Finset ℂ) := by simp [Ne.symm h₁,Ne.symm h₂]
  rw [triple,Critical.assemble,three_arc,erase_insert hn]

theorem target_inside (he : 0<e) : 1∈hole e (Phase.target e) := by
  apply mem_erase.mpr
  refine ⟨fun h => ?_,one_mem_roots (by omega)⟩
  have := Phase.target_pow he
  rw [←h,one_pow] at this
  norm_num at this

theorem scaled_patch (hh : 0<h) (ha : a≠0) (S U : Finset ℂ) :
    shift a (Critical.assemble h S 1 U)=
      Critical.assemble h (shift (a^h) S) (a^h) (shift a U) := by
  have he : shift (a^h) (S.erase 1)=(shift (a^h) S).erase (a^h) := by
    ext x
    rw [mem_shift,mem_erase,mem_shift]
    constructor
    · rintro ⟨y,hy,rfl⟩
      obtain ⟨hy',hy⟩ := mem_erase.mp hy
      exact ⟨fun h => hy' (mul_left_cancel₀ (pow_ne_zero _ ha) (h.trans (mul_one _).symm)),
        y,hy,rfl⟩
    rintro ⟨hn,y,hy,rfl⟩
    exact ⟨y,mem_erase.mpr ⟨fun h => hn (by rw [h,mul_one]),hy⟩,rfl⟩
  have hu (X Y : Finset ℂ) : shift a (X∪Y)=shift a X∪shift a Y := by rw [shift,shift,shift,image_union]
  rw [Critical.assemble,Critical.assemble,hu,lift_scale hh ha,he]

theorem two_projection (s : Split A T h b) (f : Solution A T) (hp : (proj h A).card=2)
    (hn : proj h T≠layer (proj h T).card (b^2)) :
    ∃ v:ℂ, ‖v‖=1 ∧ Distinct v 4 ∧ proj h T=shift (b^2) (arc v 3) := by
  obtain ⟨c,hc,hY⟩ := two_anchor s.alone.1 hp
  have hb := s.label f.unit
  have hb' := unit_ne hb
  have hc' := s.outer.unit c (by rw [hY];simp)
  let v := c/b
  have hv : ‖v‖=1 := by unfold v;rw [norm_div,hc',hb,div_one]
  have hs : proj h A=shift b (arc v 2) := by
    rw [hY,pair_arc]
    simp [shift,v,mul_div_cancel₀ _ hb']
  have ht : proj h T=shift (b^2) (arc v 3) := by
    rw [←s.outer.labels,hs,shift_product,arc_products (by decide)]
  have hm : (proj h T).card=3 := by have := s.outer.width;omega
  have hj : (arc v 3).card=3 := by
    rw [ht,shift_size (pow_ne_zero 2 hb')] at hm
    exact hm
  refine ⟨v,hv,?_,ht⟩
  intro j hj' hl he
  by_cases hh : j<3
  · have := full_arc hj hh (by decide : 0<3) (he.trans (pow_zero _).symm)
    omega
  apply hn
  apply eq_of_subset_of_card_le _ (by rw [card_layer (by omega) (pow_ne_zero _ hb')])
  rw [hm,ht]
  intro x hx
  obtain ⟨y,hy,rfl⟩ := mem_shift.mp hx
  obtain ⟨i,-,rfl⟩ := mem_arc.mp hy
  rw [mem_layer (by decide) (pow_ne_zero _ hb'),mul_pow,←pow_mul v,mul_comm i,pow_mul v,
    show v^3=1 by rwa [show j=3 by omega] at he,one_pow,mul_one]

theorem ThirdForm.triple_form (w : ThirdForm A T) (f : Solution A T) (hk : A.card=3*e) :
    TripleForm T e := by
  obtain ⟨j,b,hj,hk',s,hp,-,hn,hv,-⟩ := w
  have hje : j=e := by omega
  subst j
  obtain ⟨v,hv',hd,ht⟩ := two_projection s f hp hn
  obtain ⟨a,ha,he⟩ := hv
  have hh : 0<2*e := by omega
  have hu : a∈slice (2*e) T (b*b) := by
    rw [he]
    exact mem_shift.mpr ⟨1,target_inside (by omega),mul_one _⟩
  have hu' := (in_slice.mp hu).2
  refine ⟨a,v,ha,hv',hd,?_⟩
  rw [triple,scaled_patch hh (unit_ne ha),←he,hu',←pow_two,←ht,pow_two]
  exact (s.assembled_target f).symm

end Directions.Corona
