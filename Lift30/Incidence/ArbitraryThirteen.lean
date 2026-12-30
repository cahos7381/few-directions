/-
Few Directions Project. Apache-2.0.
-/
module

public import Lift30.Incidence.ArbitraryClassify

/-!
# Thirteen endpoints are impossible and the next high-cap count has a gap
-/

@[expose] public section
noncomputable section
open Finset Complex
open scoped Classical
namespace Directions.BandGap.Lift

namespace Wheel

open LinearBound Chord
open scoped ComplexConjugate

variable {h : ℕ} {p : ℂ} {P A : Finset ℂ}

theorem over_twelve (hh : 0 < h) (hp : p ≠ 0) (ho : ‖p‖ ≠ 1)
    (hi : 12 < (ends h p).card) : (ends h p).card = 14 ∧ code p ∈ roots h := by
  have hd : ∃ x ∈ ends h p, partner p x = -x := by
    by_contra! hno
    exact hi.not_ge (nondiameter hh hp ho hno)
  obtain ⟨x,hx,he⟩ := hd
  have hx' := (mem_filter.mp hx).1
  have ha : code p ∈ roots h := by
    rw [code,←(Fu.diameter_iff (roots_unit hh hx') hp ho).mp he,sq]
    exact mul_mem_roots hh hx' hx'
  have hw : Fu.weight p (ends h p) ≤ 14 := Fu.weighted_all hh hp ho
  have hw' : Even (Fu.weight p (ends h p)) := by
    apply Fu.weight_even
    intro y hy
    obtain ⟨hy,hz⟩ := mem_filter.mp hy
    have ht : Through p (partner p y) y := by
      rw [Through,mul_comm (partner p y) y,add_comm (partner p y)]
      exact through_partner (roots_unit hh hy) ho
    have hv := ht.partner_eq (roots_unit hh hz) ho
    exact ⟨mem_filter.mpr ⟨hz,hv.symm ▸ hy⟩,hv⟩
  refine ⟨?_,ha⟩
  by_contra hno
  rw [Nat.even_iff] at hw'
  unfold Fu.weight at hw hw'
  have ht : ((ends h p).filter fun y => partner p y = y).card = 1 := by omega
  obtain ⟨y,hy⟩ := card_pos.mp (show 0 < ((ends h p).filter fun y => partner p y = y).card by omega)
  obtain ⟨hz,hp'⟩ := mem_filter.mp hy
  have hy' := (mem_filter.mp hz).1
  have hu := roots_unit hh hy'
  have hn := unit_ne hu
  have hs : code p / y ∈ roots h := by
    rw [div_eq_mul_inv]
    exact mul_mem_roots hh ha (inv_mem_roots hh hy')
  have hq := through_partner hu ho
  rw [hp'] at hq
  have hf : partner p (code p / y) = code p / y :=
    (Fu.reflected hp hn hn hq).partner_eq (roots_unit hh hs) ho
  have hv : code p / y = y := card_le_one.mp ht.le _
    (mem_filter.mpr ⟨mem_filter.mpr ⟨hs,by rwa [hf]⟩,hf⟩) _ hy
  have hh' : y^2 = code p := by rw [sq,←(div_eq_iff hn).mp hv]
  have hneg := (Fu.diameter_iff hu hp ho).mpr hh'
  exact hn (neg_eq_self.mp (hneg.symm.trans hp'))

/-- High-cap exceptions cannot have exactly one direction more than
the least allowed count. -/
theorem Shape.no_successor (v : Shape P A h p) (_hn : 11 ≤ P.card)
    (hm : (codes P).card + 19 + 2*(P.card%2) ≤ 2*P.card+2) :
    (codes P).card + 19 + 2*(P.card%2) ≤ 2*P.card+1 := by
  have hs := v.regular.size v.pos
  have ha := v.base
  have hu : (ends h p).card ≤ 14 := Fu.all_bound v.pos v.nz v.off
  have he := v.even (by omega)
  have ht := v.target_sub he
  have hc := card_le_card (Shape.cover P A p)
  have hd := card_le_card ht
  rw [card_roots v.pos] at hd
  have hh := base_count v.pos v.regular v.main.sub v.off ht v.target_seen
  have hf := v.main.bound
  have hv := v.target_even
  simp only [Nat.even_iff] at hv
  have he' := Nat.even_iff.mp he
  have hsize : P.card = h+2+P.card%2 := by omega
  obtain ⟨hg,hp⟩ := over_twelve v.pos v.nz v.off (by omega)
  have g : Valid h p := ⟨by omega,he,v.nz,v.off,hp⟩
  have ht : P ⊆ points h p := by
    intro x hx
    rw [Wheel.mem]
    by_cases h : x = 0
    · exact Or.inl h
    by_cases ha : x ∈ A
    · exact Or.inr (Or.inr (Or.inr (v.regular.sub ha)))
    have hq := v.main.count
    have he' : symmetry x = symmetry p := card_le_one.mp (show
        (((P \ A).erase 0).image symmetry).card ≤ 1 by omega)
      _ (mem_image_of_mem _ (mem_erase.mpr ⟨h,mem_sdiff.mpr ⟨hx,ha⟩⟩))
      _ (mem_image_of_mem _ v.pole)
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp he' with e|e
    · exact Or.inr (Or.inr (Or.inl e))
    exact Or.inr (Or.inl e)
  have hm' := card_le_card (codes_mono ht)
  have hh' := g.count
  rw [card_lines] at hh'
  omega


end Wheel

end Directions.BandGap.Lift

