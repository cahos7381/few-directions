/-
Few Directions Project. Apache-2.0.
-/
module

public import Lift30.Pencils.HalfDyadData

/-!
# The two residue pairs in a dyadic extremizer
-/

@[expose] public section
noncomputable section
open Finset Complex
open scoped Classical
namespace Directions.BandGap.Lift

namespace HalfFan
namespace Residue
open _root_.Directions.Torsion Fu
namespace Dyad

variable {Γ : Type*} [LinearOrderedCommGroupWithZero Γ] {v : Valuation ℂ Γ}
  {k h : ℕ} {F : Form} {ι : Type*} {T : Finset ι} {X Y : ι → ℂ}
  {a b c : ι}

theorem two_pairs (hv : v 2<1) (hh : 0<h) (g : Sample T X Y h F)
    (e : Expands v T X Y) (ht : T.card=4) :
    ∃ a b c d, T={a,b,c,d} ∧ a≠b ∧ c≠d ∧
      v (Y a-Y b)<1 ∧ v (Y c-Y d)<1 ∧ v (Y a-Y c)=1 := by
  have hu (i) (hi : i∈T) := valroot v hh (g.hy i hi)
  have hl {i j} (hi : i∈T) (hj : j∈T) : v (Y i-Y j)≤1 := v.map_sub_le (hu i hi).le (hu j hj).le
  have no {i j k} (ha : i∈T) (hb : j∈T) (hc : k∈T)
      (hab : i≠j) (hac : i≠k) (hbc : j≠k) :
      ¬ (v (X i-X j)=v (X j-X k) ∧ v (X i-X k)=v (X j-X k)) := fun h =>
    no_equilateral hv hh (g.hx _ ha) (g.hx _ hb) (g.hx _ hc)
      (fun h => hab (g.hi ha hb h)) (fun h => hbc (g.hi hb hc h)) (fun h => hac (g.hi ha hc h))
      h.1 h.2 (e.close hu hb hc)
  have join {i j k} (ha : i∈T) (hb : j∈T) (hc : k∈T)
      (hab : i≠j) (hac : i≠k) (hbc : j≠k)
      (h₁ : v (Y i-Y j)=1) (h₂ : v (Y i-Y k)=1) : v (Y j-Y k)<1 := by
    by_contra! hn
    have h₃ := (hl hb hc).antisymm hn
    obtain ⟨_,_,_,ea⟩ := e _ ha
    obtain ⟨_,_,_,eb⟩ := e _ hb
    have h₄ : v (X i-X j)=v (X j-X k) := by
      rw [v.map_sub_swap (X i),eb _ ha,eb _ hc,v.map_sub_swap (Y j),h₁,h₃]
    apply no ha hb hc hab hac hbc
    exact ⟨h₄,by rw [←h₄,ea _ hb,ea _ hc,h₁,h₂]⟩
  have split {i j k} (ha : i∈T) (hb : j∈T) (hc : k∈T)
      (hab : i≠j) (hac : i≠k) (hbc : j≠k) (h₁ : v (Y i-Y j)<1) :
      v (Y i-Y k)=1 := by
    refine (hl ha hc).eq_or_lt.resolve_right ?_
    intro h₂
    have h₃ : v (Y j-Y k)<1 := by
      rw [show Y j-Y k=(Y i-Y k)-(Y i-Y j) by ring]
      exact v.map_sub_lt h₂ h₁
    have h₄ := (e.near_level hv hh g.hx g.hy g.hi g.hj hb hc ha hbc hab.symm
      ((v.map_sub_swap _ _).trans_lt h₁)).antisymm
      (e.near_level hv hh g.hx g.hy g.hi g.hj hb ha hc hab.symm hbc h₃)
    have h₅ := (e.near_level hv hh g.hx g.hy g.hi g.hj ha hb hc hab hac h₂).antisymm
      (e.near_level hv hh g.hx g.hy g.hi g.hj ha hc hb hac hab h₁)
    rw [v.map_sub_swap (X j) (X i)] at h₄
    exact no ha hb hc hab hac hbc ⟨h₄,h₅.trans h₄⟩
  obtain ⟨a,ha,b,hb,hab,h₁⟩ : ∃ i∈T,∃ j∈T,i≠j ∧ v (Y i-Y j)<1 := by
    obtain ⟨i,hi,j,hj,k,hk,hij,hik,hjk⟩ := two_lt_card.mp (show 2<T.card by omega)
    rcases (hl hi hj).lt_or_eq with h|h
    · exact ⟨i,hi,j,hj,hij,h⟩
    rcases (hl hi hk).lt_or_eq with h'|h'
    · exact ⟨i,hi,k,hk,hik,h'⟩
    exact ⟨j,hj,k,hk,hjk,join hi hj hk hij hik hjk h h'⟩
  have hr : ({a,b} : Finset ι)⊆T := insert_subset ha (singleton_subset_iff.mpr hb)
  have hcard : (T \ {a,b}).card=2 := by rw [card_sdiff_of_subset hr,ht];simp [hab]
  obtain ⟨c,d,hcd,h₀⟩ := card_eq_two.mp hcard
  have hc := mem_sdiff.mp (show c∈T \ {a,b} by rw [h₀];simp)
  have hd := mem_sdiff.mp (show d∈T \ {a,b} by rw [h₀];simp)
  simp only [mem_insert,mem_singleton,not_or] at hc hd
  have h₂ := split ha hb hc.1 hab (Ne.symm hc.2.1) (Ne.symm hc.2.2) h₁
  have h₃ := split ha hb hd.1 hab (Ne.symm hd.2.1) (Ne.symm hd.2.2) h₁
  refine ⟨a,b,c,d,?_,hab,hcd,h₁,join ha hc.1 hd.1 (Ne.symm hc.2.1) (Ne.symm hd.2.1) hcd h₂ h₃,h₂⟩
  rw [←union_sdiff_of_subset hr,h₀]
  ext i;simp only [mem_union,mem_insert,mem_singleton];tauto


end Dyad
end Residue
end HalfFan

end Directions.BandGap.Lift
