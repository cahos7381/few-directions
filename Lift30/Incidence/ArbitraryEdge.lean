/-
Few Directions Project. Apache-2.0.
-/
module

public import Lift30.Incidence.ArbitraryExact
public import Lift30.Torsion.FuWeighted

/-!
# At equality, all but at most one vertex of the polygon must occur
-/

@[expose] public section
noncomputable section
open Finset Complex
open scoped Classical
namespace Directions.BandGap.Lift

namespace Wheel

open LinearBound Chord
open scoped ComplexConjugate

variable {P A : Finset ℂ} {h B : ℕ} {p : ℂ}

def Edge (P : Finset ℂ) (B : ℕ) : Prop :=
  (codes P).card + threshold B P.card = 2*P.card + 1

theorem nondiameter (hh : 0 < h) (hp : p ≠ 0) (ho : ‖p‖ ≠ 1)
    (hno : ∀ x ∈ ends h p, partner p x ≠ -x) : (ends h p).card ≤ 12 := by
  have hu : ends h p ⊆ Polar.hits h p := by
    intro x hx
    exact Polar.mem_hits.mpr ⟨(mem_filter.mp hx).1,(mem_filter.mp hx).2,hno x hx⟩
  exact (card_le_card hu).trans (Fu.twelve hh hp ho)

namespace Shape
variable (v : Shape P A h p)
include v

theorem base : h + A.card ≤ (codes P).card + (ends h p).card :=
  base_count v.pos v.regular v.main.sub v.off v.regular.sub
    ((image_mono _ (cover P A p)).trans v.target_seen)

theorem two (he : Edge P B) : A.card + 2 ≤ P.card := by
  have hs := v.regular.size v.pos
  have hc := v.base
  have hb : (ends h p).card ≤ 14 := Fu.all_bound v.pos v.nz v.off
  unfold Edge threshold at he
  by_contra! hn
  have ho : Odd h := by
    rw [Nat.odd_iff]
    split_ifs at he <;> omega
  have ht : (ends h p).card ≤ 12 := by
    apply nondiameter v.pos v.nz v.off
    intro x hx h
    obtain ⟨hx,hy⟩ := mem_filter.mp hx
    rw [h,mem_roots v.pos,ho.neg_pow,(mem_roots v.pos).mp hx] at hy
    norm_num at hy
  split_ifs at he <;> omega

/-- The charge from a diameter can be made inside the actual set of
vertices. Empty positions on the axis cannot consume the endpoint budget. -/
theorem cap_price (hb : LineBound P B) : h + P.card ≤ (codes P).card + 12 + B := by
  let D := A.filter fun x => partner p x = -x
  have hd : ((P \ A) ∪ D).card ≤ B := by
    refine hb.by_code (p:=0) (d:=code p) (union_subset sdiff_subset
      ((filter_subset ..).trans v.main.sub)) ?_
    intro x hx hn
    rw [sub_zero]
    rcases mem_union.mp hx with hx|hx
    · exact v.on_axis hx hn
    obtain ⟨hx,hx'⟩ := mem_filter.mp hx
    rw [code_unit (v.main.onCurve _ hx)]
    exact (Fu.diameter_iff (v.main.onCurve _ hx) v.nz v.off).mp hx'
  rw [card_union_of_disjoint (disjoint_left.mpr fun _ hx hx' =>
    (mem_sdiff.mp hx).2 (mem_filter.mp hx').1)] at hd
  change (P \ A).card + D.card ≤ B at hd
  let T := A \ D
  let S := T \ Polar.hits h p
  have hx (x) (hx : x ∈ S) : x ∈ A := (mem_sdiff.mp (mem_sdiff.mp hx).1).1
  have hn (x) (hx' : x ∈ S) : fan p x ∉ codes A := by
    intro h
    rw [v.regular.dirs] at h
    obtain ⟨ht,hh⟩ := mem_sdiff.mp hx'
    obtain ⟨ha,hu⟩ := mem_sdiff.mp ht
    have hr := v.regular.sub ha
    exact hh (Polar.mem_hits.mpr ⟨hr,partner_mem v.pos hr h,
      fun he => hu (mem_filter.mpr ⟨ha,he⟩)⟩)
  have hi : Set.InjOn (fan p) ↑S := by
    intro x hx' y hy' h
    by_contra! hne
    apply hn _ hx'
    have h₁ := hx _ hx'
    have h₂ := hx _ hy'
    rw [fan_chord (p:=p) (x:=x) (y:=y)
      (fun h => (mem_sdiff.mp v.exc).2 (h.symm ▸ h₁))
      (fun h => (mem_sdiff.mp v.exc).2 (h.symm ▸ h₂)) hne h]
    exact code_sub_mem h₂ h₁ hne.symm
  have hu : Disjoint (codes A) (S.image (fan p)) := by
    apply disjoint_left.mpr
    intro d hz ht
    obtain ⟨x,hx',rfl⟩ := mem_image.mp ht
    exact hn _ hx' hz
  have hs : S ⊆ A := fun _ h => hx _ h
  have hf := card_le_card (union_subset (codes_mono v.main.sub)
    ((image_mono _ (hs.trans (cover P A p))).trans v.target_seen))
  rw [card_union_of_disjoint hu,card_image_of_injOn hi,v.regular.card v.pos] at hf
  have hc := card_sdiff_add_card_eq_card v.main.sub
  have ht := card_sdiff_add_card_eq_card (show D ⊆ A from filter_subset ..)
  have hi' := card_sdiff_add_card_inter T (Polar.hits h p)
  have hh : (T ∩ Polar.hits h p).card ≤ 12 :=
    (card_le_card inter_subset_right).trans (Fu.twelve v.pos v.nz v.off)
  change T.card + D.card = A.card at ht
  change S.card + _ = T.card at hi'
  omega

theorem full_size (hb : LineBound P B) (he : Edge P B) :
    P.card = h+2+P.card%2 ∧ targets P A p = roots h := by
  have hn := v.two he
  have he' := v.even hn
  have ht := v.target_sub he'
  have hh := base_count v.pos v.regular v.main.sub v.off ht v.target_seen
  have hk : (ends h p).card ≤ 14 := Fu.all_bound v.pos v.nz v.off
  have hp := v.cap_price hb
  have hs := v.regular.size v.pos
  have hf := v.main.bound
  have hc := card_le_card (cover P A p)
  have hd := card_le_card ht
  have hv := v.target_even
  rw [card_roots v.pos] at hd
  simp only [Nat.even_iff] at he' hv
  unfold Edge threshold at he
  refine ⟨?_,eq_of_subset_of_card_le ht ?_⟩
  · split_ifs at he <;> omega
  rw [card_roots v.pos]
  split_ifs at he <;> omega

end Shape


end Wheel

end Directions.BandGap.Lift

