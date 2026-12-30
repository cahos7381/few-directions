module

public import Addenda.Counting.Corona28RunnerBest

/-!
# The exceptional multiples six and nine
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate Pointwise Classical

namespace Directions.Corona

open Phase Turn Turn.Petals Turn.Shapes Turn.Rim Bands Bands.Critical

variable {U V X Y C D T S A B : Finset ℂ} {h q k r : ℕ} {a b c d g z x y : ℂ}


theorem six_large (f : Solution A T) (hr : RigidChoice T)
    (hn : ¬Punctured T A.card) (hk : A.card=6)
    (hw : 4≤(catalogue T).card) : FringeForm T 6 5 := by
  rcases Critical.canonical f hr (by omega) hn with hl|⟨h,hh,b,s,ha,hs⟩
  · have := hl.pair f hr (by omega);omega
  have he := card_pos.mpr (in_fibre s.alone.1)
  have hv := s.low.many
  have hi := Nat.mul_le_mul_right h (show 1≤(proj h A).card-1 by omega)
  rw [one_mul] at hi
  have hq := s.size
  have hg := s.small
  by_cases hf : proj h T=layer (proj h T).card (b^2)
  · have hj := full_gap s f hr hn hf
    have hm : (slice h A b).card=1 := by omega
    have hr : (proj h A).card-1=1 := by
      by_contra! ht
      have := Nat.mul_le_mul_right h (show 2≤(proj h A).card-1 by omega)
      omega
    rw [hr,one_mul] at hq
    have ht := fringe_form s f hf hm
    rwa [hk,show h=5 by omega] at ht
  have hc := catalogue_nonfull s f hr hh ha (hs.resolve_left hf) hf
  by_cases hd : (slice h A b).card=1
  · rw [Critical.single s.inner s.rigid hd] at hc
    omega
  have hm : (slice h A b).card=2 := by omega
  have hp : h=4 := by omega
  have ht : UnitSet T := by rw [←f.labels];exact f.unit.prod f.unit
  have hu := slice_unit ht h (b*b)
  have hx : Punctured (slice h T (b*b)) 2 := by
    apply to_hole (by decide) (by have := s.inner.width;omega) hu
    intro z hz
    obtain ⟨x,hx,y,hy,rfl⟩ := mem_div.mp hz
    rw [mem_roots (by decide),div_pow,div_eq_one_iff_eq (pow_ne_zero _ (unit_ne (hu _ hy)))]
    rw [show 2*2=h by omega];exact slice_orbit h T (b*b) _ hx _ hy
  rw [hx.card (by decide)] at hc
  have := words_strict (by decide : 2≤2)
  omega

theorem six_best (ht : UnitSet T) (hr : RigidChoice T) (hw : 2*6=T.card+1)
    (hn : ¬Punctured T 6) :
    (catalogue T).card≤4 ∧ ((catalogue T).card=4 ↔
      ∃ a:ℂ, ‖a‖=1 ∧ T=shift a (fringe 5 1)) := by
  have hf : 4≤(catalogue T).card → FringeForm T 6 5 := by
    intro h
    obtain ⟨A,hA⟩ := card_pos.mp (show 0<(catalogue T).card by omega)
    have f := (in_catalogue ht (by exact ⟨5,by omega⟩)).mp hA
    have hk : A.card=6 := by have := f.width;omega
    exact six_large f hr (by rwa [hk]) hk h
  refine ⟨?_,?_,?_⟩
  · by_cases h : 4≤(catalogue T).card
    · rw [(hf h).value (by decide)];decide
    omega
  · intro h
    obtain ⟨r,-,hr,hf⟩ := hf h.ge
    rwa [show r=1 by omega] at hf
  rintro ⟨a,ha,rfl⟩
  rw [catalogue_rotation (fringe_unit (by decide) _) (fringe_odd (by decide) _) ha,
    fringe_count (by decide)]
  decide

theorem nine_large (f : Solution A T) (hr : RigidChoice T)
    (hn : ¬Punctured T A.card) (hk : A.card=9)
    (hw : 8≤(catalogue T).card) : FringeForm T 9 4 := by
  rcases four_cases f hr hn with ⟨e,b,he,h,-,-,-,-,-,hc⟩|⟨r,-,h,-⟩|w|h
  · rw [show e=3 by omega] at hc
    have := words_strict (by decide : 2≤3)
    omega
  · omega
  · rwa [hk] at w
  rw [hk] at h
  omega

theorem nine_best (ht : UnitSet T) (hr : RigidChoice T) (hw : 2*9=T.card+1)
    (hn : ¬Punctured T 9) :
    (catalogue T).card≤8 ∧ ((catalogue T).card=8 ↔
      ∃ a:ℂ, ‖a‖=1 ∧ T=shift a (fringe 4 2)) := by
  have hf : 8≤(catalogue T).card → FringeForm T 9 4 := by
    intro h
    obtain ⟨A,hA⟩ := card_pos.mp (show 0<(catalogue T).card by omega)
    have f := (in_catalogue ht (by exact ⟨8,by omega⟩)).mp hA
    have hk : A.card=9 := by have := f.width;omega
    exact nine_large f hr (by rwa [hk]) hk h
  refine ⟨?_,?_,?_⟩
  · by_cases h : 8≤(catalogue T).card
    · rw [(hf h).value (by decide)];decide
    omega
  · intro h
    obtain ⟨r,-,hr,hf⟩ := hf h.ge
    rwa [show r=2 by omega] at hf
  rintro ⟨a,ha,rfl⟩
  rw [catalogue_rotation (fringe_unit (by decide) _) (fringe_odd (by decide) _) ha,
    fringe_count (by decide)]
  decide

end Directions.Corona
