module

public import Addenda.Counting.Corona28RunnerSmall

/-!
# The two explicitly parametrized support types at k=3
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate Pointwise Classical

namespace Directions.Corona

open Phase Turn Turn.Petals Turn.Shapes Turn.Rim Bands Bands.Critical

variable {U V X Y C D T S A B : Finset ℂ} {h q k r : ℕ} {a b c d g z x y : ℂ}


/-- Five products in a progression, or two opposite pairs plus one
further product. Steps of order dividing six are excluded. -/
def FiveForm (T : Finset ℂ) :=
  ∃ a v : ℂ, ‖a‖=1 ∧ ‖v‖=1 ∧
    ((Distinct v 7 ∧ T=shift a (arc v 5)) ∨ (v^4≠1 ∧ v^6≠1 ∧ T=shift a (Bands.five v)))

theorem orbit_ratio (hs : InOrbit T h) (ht : UnitSet T) (hh : 0<h) :
    T/T⊆roots h := by
  intro z hz
  obtain ⟨x,hx,y,hy,rfl⟩ := mem_div.mp hz
  rw [mem_roots hh,div_pow,div_eq_one_iff_eq (pow_ne_zero _ (unit_ne (ht _ hy)))]
  exact hs _ hx _ hy

theorem five_form (f : Solution X T) (hr : RigidChoice T) (hn : ¬Punctured T 3)
    (hc : X.card=3) : FiveForm T := by
  have ht : UnitSet T := by rw [←f.labels];exact f.unit.prod f.unit
  have hw : T.card+1=2*3 := by rw [←f.width,hc]
  have hole : ¬SamePower X 6 := by
    intro hs
    apply hn
    apply to_hole (by decide) hw ht
    have hq : InOrbit X 6 := hs
    exact orbit_ratio (by rw [←f.labels];exact hq.mul hq) ht (by decide)
  have ho : Obstruction X := by
    refine ⟨f.unit,by omega,by rw [f.labels];omega,?_⟩
    rw [hc]
    intro h
    have hq : InOrbit X 5 := h
    have hs : InOrbit T 5 := by rw [←f.labels];exact hq.mul hq
    have := no_fill (by decide : 2≤3) hw ht hr (orbit_ratio hs ht (by decide)) (by decide)
    omega
  rcases Bands.three ho hc with ⟨a,v,ha,hv,hd,hx⟩|⟨a,v,ha,hv,hd,hx⟩
  · rw [hx,power_shift (unit_ne ha),power_arc (by decide)] at hole
    refine ⟨a^2,v,by rw [norm_pow,ha,one_pow],hv,.inl ⟨?_,?_⟩⟩
    · intro i hi hj
      by_cases hs : i=6
      · rwa [hs]
      exact hd i hi (by omega)
    rw [←f.labels,hx,shift_product,arc_products (by decide)]
  rw [hx,power_shift (unit_ne ha)] at hole
  have hh : v^6≠1 := by
    intro hh
    apply hole
    intro x hx y hy
    have hf : ∀ z∈({1,-1,v} : Finset ℂ),z^6=1 := by
      intro z hz
      simp only [mem_insert,mem_singleton] at hz
      rcases hz with rfl|rfl|rfl <;> first | exact hh | norm_num
    rw [hf _ hx,hf _ hy]
  exact ⟨a^2,v,by rw [norm_pow,ha,one_pow],hv,.inr ⟨hd,hh,by
    rw [←f.labels,hx,shift_product,split_product]⟩⟩

theorem FiveForm.realize (w : FiveForm T) (hw : 2*3=T.card+1) :
    ∃ X:Finset ℂ, Solution X T := by
  obtain ⟨a,v,ha,hv,h⟩ := w
  obtain ⟨z,hz,rfl⟩ := square_root ha
  rcases h with ⟨hd,hT⟩|⟨hd,-,hT⟩
  · refine ⟨shift z (arc v 3),unit_shift hz (arc_norm hv _),?_,?_⟩
    · rw [shift_product,arc_products (by decide),hT]
    rw [shift_size (unit_ne hz),hd.card (unit_ne hv) (by decide),hw]
  have hc := split_info (show SplitForm (shift z {1,-1,v}) from ⟨z,v,hz,hv,hd,rfl⟩)
  exact ⟨_,hc.2.unit,by rw [shift_product,split_product,hT],by rw [hc.1,hw]⟩

theorem three_best (ht : UnitSet T) (hr : RigidChoice T) (hw : 2*3=T.card+1)
    (hn : ¬Punctured T 3) :
    (catalogue T).card≤2 ∧ ((catalogue T).card=2 ↔ FiveForm T) := by
  have hl := three_exact ht hr (by omega) hn
  have ho : Odd T.card := ⟨2,by omega⟩
  refine ⟨hl,?_,?_⟩
  · intro h
    obtain ⟨X,hX⟩ := card_pos.mp (show 0<(catalogue T).card by omega)
    have f := (in_catalogue ht ho).mp hX
    exact five_form f hr hn (by have := f.width;omega)
  intro w
  obtain ⟨X,f⟩ := w.realize hw
  have hs : {-X,X}⊆catalogue T := insert_subset ((in_catalogue ht ho).mpr f.neg)
    (singleton_subset_iff.mpr ((in_catalogue ht ho).mpr f))
  have hh := card_le_card hs
  rw [card_pair (solution_rigid hr f).not_neg] at hh
  omega

end Directions.Corona
