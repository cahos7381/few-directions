module

public import Addenda.Counting.Census

/-!
# With at most 2n−3 directions, missing vertices determine the pole up to a finite list
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace Trace

open Corners Trim LinearBound
open scoped Classical
open Cardinal

namespace Spectrum

variable {O P A B X : Finset ℂ} {D : Set (Finset ℂ)} {h n m k j d r : ℕ}
variable {p q u v x y z t w : ℂ}

open Chord Polar

theorem repeated (a : Hidden.Pair P A p h) (hx : x ∈ both A) (hy : y ∈ both A)
    (hne : x ≠ y) (hc : Through p x y) : A.card+2 ≤ (both A).card := by
  have hu := roots_unit a.pos (double a.pos a.even a.poly.sub hx)
  have hv := roots_unit a.pos (double a.pos a.even a.poly.sub hy)
  have hg : General (Trim.figure A p) := by unfold Trim.figure;rw [←a.eq];exact a.gen
  have hn : x ≠ -y := by
    intro he
    apply axis_out hg (fun _ hx => a.unit hx) a.nz a.off hx
    rw [hc.fan_eq hu a.off,code,eq_div_iff (by simpa using a.nz)]
    unfold Through at hc
    linear_combination -hc - he
  have h₁ : x ∉ A ∨ y ∉ A := by
    by_contra! h
    exact hc.forbidden a.gen a.plus (a.sub h.1) (a.sub h.2) hu hv a.off hne
  have h₂ : -x ∉ A ∨ -y ∉ A := by
    by_contra! h
    have hd : Through (-p) (-x) (-y) := by
      unfold Through at hc ⊢
      rw [map_neg]
      linear_combination -hc
    exact hd.forbidden a.gen a.minus (a.sub h.1) (a.sub h.2) (by rwa [norm_neg])
      (by rwa [norm_neg]) (by rw [norm_neg];exact a.off) (neg_inj.not.mpr hne)
  have hs := card_sdiff_add_card_eq_card (show A ⊆ both A from subset_union_left)
  by_contra hl
  have hk : (both A \ A).card ≤ 1 := by omega
  rcases h₁ with h|h <;> rcases h₂ with t|t
  · exact t ((mem_both.mp hx).resolve_left h)
  · exact hn (card_le_one.mp hk _ (mem_sdiff.mpr ⟨hx,h⟩)
      _ (mem_sdiff.mpr ⟨(symmetric ..).mpr hy,t⟩))
  · have e := card_le_one.mp hk _ (mem_sdiff.mpr ⟨hy,h⟩)
      _ (mem_sdiff.mpr ⟨(symmetric ..).mpr hx,t⟩)
    exact hn (by rw [e,neg_neg])
  exact t ((mem_both.mp hy).resolve_left h)


theorem determined (a : Hidden.Pair P A p h) (hm : (lines P).card+3 ≤ 2*P.card)
    (ha : A ≠ roots h) : p ∈ Polar.poles h := by
  have hc := a.card
  have hb := Polar.identity a
  have hl := card_le_card (show A ⊆ both A from subset_union_left)
  have ht := Nat.even_iff.mp a.even
  have hv := Nat.even_iff.mp (Polar.sym_even a)
  have hu := card_le_card (double a.pos a.even a.poly.sub)
  have hs : A.card < h := by
    rw [←card_roots a.pos]
    exact card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨a.poly.sub,ha⟩)
  rw [card_roots a.pos] at hu
  have hi : 2*A.card + 2 ≤ h + (both A).card := by omega
  obtain ⟨x,hx⟩ := card_pos.mp (show 0 < (shared h p A).card by omega)
  obtain ⟨hr,hf⟩ := mem_shared.mp hx
  have hxr := double a.pos a.even a.poly.sub hr
  obtain ⟨y,hy,he⟩ := (root_fan a.pos a.even a.off hxr).mp hf
  by_cases hax : code p ∈ roots h
  · have heq : (-code p,0) ∈ equations h := mem_union_right _
      (mem_image.mpr ⟨_,hax,rfl⟩)
    have hg : General (Trim.figure A p) := by unfold Trim.figure;rw [←a.eq];exact a.gen
    apply recovered (Polar.chord_mem hxr hy) heq he
    · rw [neg_mul,(reflect_mul a.nz one_ne_zero).2,add_neg_cancel]
    intro e
    apply axis_out hg (fun _ hx => a.unit hx) a.nz a.off hr
    rw [he.fan_eq (roots_unit a.pos hxr) a.off,e,neg_neg]
  rw [ite_eq_right hax] at hb
  have hsub : ¬shared h p A ⊆ {x,y} := by
    intro e
    have hle := (card_le_card e).trans card_le_two
    obtain ⟨z,hz,hz'⟩ := exists_mem_ne (show 1 < (shared h p A).card by omega) x
    have heq : z = y := mem_singleton.mp ((mem_insert.mp (e hz)).resolve_left hz')
    subst z
    have := repeated a hr (mem_shared.mp hz).1 hz'.symm he
    omega
  obtain ⟨z,hz,hz'⟩ := not_subset.mp hsub
  rw [mem_insert,mem_singleton,not_or] at hz'
  obtain ⟨ht',hu'⟩ := mem_shared.mp hz
  have hzr := double a.pos a.even a.poly.sub ht'
  obtain ⟨w,hw,hw'⟩ := (root_fan a.pos a.even a.off hzr).mp hu'
  exact recovered (Polar.chord_mem hxr hy) (Polar.chord_mem hzr hw) he hw' (different he hw' hz'.1 hz'.2)

end Spectrum

end Trace

end Directions
