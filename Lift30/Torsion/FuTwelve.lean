/-
Few Directions Project. Apache-2.0.
-/
module

public import Lift30.Torsion.FuWeights

/-!
# Twelve weighted endpoints away from the diameter at twice an odd order
-/

@[expose] public section
noncomputable section
open Finset
open scoped Classical
namespace Directions.BandGap.Lift.Fu

open Complex _root_.Directions.Torsion Chord Polar
open scoped ComplexConjugate
variable {p a b x y s t : ℂ} {m : ℕ} {U : Finset ℂ}

theorem diagonal_spare (d : Plane m p a b) (hs : Sign s)
    (hc : diagonal m p s = 4) :
    Spare (ray p (conj p)) (ray a b) m (-s) s := by
  obtain ⟨hn,z,hz,hv⟩ := (diagonal_product d hs).2 hc
  have he : head (ray p (conj p)) (ray a b) (-s) s =
      -head (ray p (conj p)) (ray a b) s s := by simp [head]
  exact ⟨by rw [he];exact neg_ne_zero.mpr hn,-z,by rw [d.odd.neg_pow,hz],
    by rw [hv,he,neg_mul,mul_neg,neg_neg]⟩

theorem weighted_seven (d : Plane m p a b) (hs : Sign s) :
    diagonal m p s + (sector m p (-s) s).card ≤ 7 := by
  have hn : Sign (-s) := by rcases hs with rfl|rfl <;> simp [Sign]
  have h₁ := (diagonal_product d hs).1
  have h₂ : (sector m p (-s) s).card ≤ 4 := d.four hn hs
  by_contra! hc
  obtain ⟨hu,u,hu',he⟩ := diagonal_spare d hs (by omega)
  obtain ⟨_,v,hv',he'⟩ := d.saturated hn hs (show (sector m p (-s) s).card = 4 by omega)
  have he'' := mul_left_cancel₀ hu (he.symm.trans he')
  rw [he'',hv'] at hu'
  norm_num at hu'

theorem wide_off_three (d : Plane m p a b) (ho : ‖p‖ ≠ 1)
    (hc : 12 < weight p (hits (2*m) p)) :
    diagonal m p 1 = 4 ∧ diagonal m p (-1) = 4 ∧
      (sector m p 1 (-1)).card = 3 ∧ (sector m p (-1) 1).card = 3 := by
  have hm : 0 < m := by obtain ⟨k,hk⟩ := d.odd;omega
  have h₁ := weighted_seven d (Or.inl rfl : Sign 1)
  have h₂ := weighted_seven d (Or.inr rfl : Sign (-1))
  rw [neg_neg] at h₂
  have h₃ := (diagonal_product d (Or.inl rfl : Sign 1)).1
  have h₄ := (diagonal_product d (Or.inr rfl : Sign (-1))).1
  have h₅ := swap_sector d ho 1 (-1)
  have h₆ := swap_sector d ho (-1) 1
  have h₇ : (sector m p 1 (-1)).card ≤ 4 := d.four (Or.inl rfl) (Or.inr rfl)
  have h₈ := diagonal_even hm ho 1
  have h₉ := diagonal_even hm ho (-1)
  rw [Nat.even_iff] at h₈ h₉
  rw [weighted_cut d] at hc
  omega

/-- The spare product forbids a fourth distinct root of the specified
signs, including any diametral endpoint missing from the sample. -/
theorem no_fourth (d : Plane m p a b) (ho : ‖p‖ ≠ 1)
    (hs : Sign s) (ht : Sign t)
    (hc : (sector m p s t).card = 3)
    (hsp : Spare (ray p (conj p)) (ray a b) m s t)
    (hx : x ∈ roots (2*m)) (hn : x ∉ sector m p s t) (he : x^m = s)
    (hg : ((ray a b).scale s t).Holds (x^2) ((partner p x)^2)) : False := by
  let U := sector m p s t
  have hh : 0 < 2*m := by obtain ⟨k,hk⟩ := d.odd;omega
  have hf (i) (hi : i ∈ insert x U) : (ray p (conj p)).Holds i (partner p i) := by
    rcases mem_insert.mp hi with rfl|h
    · exact ray_holds (roots_unit hh hx) ho
    exact d.holds i (mem_cell.mp h).1
  have hq (i) (hi : i ∈ insert x U) :
      ((ray a b).scale s t).Holds (i^2) ((partner p i)^2) := by
    rcases mem_insert.mp hi with rfl|h
    · exact hg
    exact d.transformed h
  have hk : (insert x U).card = 4 := by rw [card_insert_of_notMem hn];exact congrArg (·+1) hc
  have hp := (factors (x := id) Function.injective_id.injOn hk d.moved d.proper d.mixed
    hs ht hf hq).2
  change foot _ _ _ = _ * ∏ i ∈ insert x U, i at hp
  rw [prod_insert hn] at hp
  have hu (i) (hi : i ∈ U) : id i^m = s := (mem_cell.mp hi).2.1
  exact sign_distinct hs ((hsp.forced hs hu hc hp).symm.trans he)

theorem weighted_twice (hm : Odd m) (hp : p ≠ 0) (ho : ‖p‖ ≠ 1) :
    weight p (hits (2*m) p) ≤ 12 := by
  have hh : 0 < 2*m := by obtain ⟨k,hk⟩ := hm;omega
  have ht := tangent_bound ho (T:=hits (2*m) p)
    (fun _ hx => roots_unit hh (mem_hits.mp hx).1)
  by_contra! hc
  obtain ⟨a,b,d,hr⟩ := hit_chart hm hp ho (by unfold weight at hc;omega)
  obtain ⟨h₁,h₂,h₃,h₄⟩ := wide_off_three d ho hc
  have hp' : Sign 1 := Or.inl rfl
  have hn' : Sign (-1) := Or.inr rfl
  have h₅ := diagonal_spare d hp' h₁
  have h₆ := diagonal_spare d hn' h₂
  rw [neg_neg] at h₆
  obtain ⟨z,hz,hw,hs',ht',hv⟩ := last_pair d ho hp' hn' h₃ h₆ h₅
  have ha := hr _ hz _ hw (through_partner (roots_unit hh hz) ho)
  have hd : partner p z = -z := by
    apply opposite hm hz hw ha
    simp only [pow_add,hs',ht',neg_mul,neg_neg]
    simpa only [neg_mul] using hv
  apply no_fourth d ho hn' hp' h₄ h₅ hz _ hs'
  · rw [Form.scale_iff]
    simpa only [pow_add,hs',ht',neg_neg] using ha
  intro hu
  exact (mem_hits.mp (mem_cell.mp hu).1).2.2 hd

end Directions.BandGap.Lift.Fu
