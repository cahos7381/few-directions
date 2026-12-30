module

public import Lift30.Background.Structure.DenseThreshold
public import Directions.Occupancy.RootIncidence

/-!
# Recovering both coordinates of an exceptional point from old directions
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace Polar

open Chord Trim

variable {A P : Finset ℂ} {h : ℕ} {p x y z w : ℂ}

def shared (h : ℕ) (p : ℂ) (A : Finset ℂ) := (both A).filter fun x => fan p x ∈ roots h

theorem mem_shared : x ∈ shared h p A ↔ x ∈ both A ∧ fan p x ∈ roots h := mem_filter

theorem without_axis (a : Hidden.Pair P A p h) (hx : x ∈ shared h p A) : x ∈ hits h p := by
  obtain ⟨hB,hf⟩ := mem_shared.mp hx
  have hr := double a.pos a.even a.poly.sub hB
  have hu := roots_unit a.pos hr
  obtain ⟨y,hy,hs⟩ := (root_fan a.pos a.even a.off hr).mp hf
  rw [mem_hits,hs.partner_eq hu a.off]
  refine ⟨hr,hy,?_⟩
  rintro rfl
  have hg : General (Trim.figure A p) := by unfold Trim.figure; rw [←a.eq];exact a.gen
  apply axis_out hg (fun _ hx => a.unit hx) a.nz a.off hB
  rw [hs.fan_eq hu a.off,code,eq_div_iff (by simpa using a.nz)]
  unfold Through at hs
  linear_combination -hs

theorem sym_even (a : Hidden.Pair P A p h) : Even (both A).card := by
  by_contra he
  have hz : 0 ∉ both A := fun hx =>
    unit_ne (roots_unit a.pos (double a.pos a.even a.poly.sub hx)) rfl
  obtain ⟨x,hx,hn⟩ := odd_asymmetric (Nat.not_even_iff_odd.mp he) hz
  exact hn ((symmetric ..).mpr hx)

theorem extra (a : Hidden.Pair P A p h) (hn : Even P.card)
    (hk : Odd (innerPoints P).card) : P.card ≤ (both A).card := by
  obtain ⟨x,hx,hne⟩ := a.nonsymmetric (Or.inr hk)
  have h : A ⊂ both A := ⟨subset_union_left,fun h => hne (h ((symmetric ..).mpr
    (mem_both.mpr (Or.inl hx))))⟩
  have hb := Nat.even_iff.mp (sym_even a)
  rw [Nat.even_iff] at hn
  have := a.card
  have := card_lt_card h
  omega

theorem identity (a : Hidden.Pair P A p h) :
    (lines P).card + (shared h p A).card =
      h + (both A).card + (if code p ∈ roots h then 0 else 1) := by
  have he : P = Trim.figure A p := a.eq
  rw [he]
  exact Trim.exact_count a.pos a.even a.poly a.nz a.off (by rw [←he];exact a.gen)
    (filter_subset ..) (fun x hx => by rw [mem_shared,and_iff_right hx])

theorem needed (a : Hidden.Pair P A p h) (hn : Even P.card) (hk : Odd (innerPoints P).card)
    (hm : (lines P).card+2 = 2*P.card) :
    P.card ≤ h ∧
    h+2+(if code p ∈ roots h then 0 else 1) ≤ P.card + (shared h p A).card := by
  have hs := card_le_card (double a.pos a.even a.poly.sub)
  rw [card_roots a.pos] at hs
  have := extra a hn hk
  have := identity a
  omega

/-- An equation takes the form p+u*conj(p)=v. The extra equations
with v=0 allow recovery from the direction of the axis. -/
def equations (h : ℕ) : Finset (ℂ × ℂ) :=
  ((roots h ×ˢ roots h).image fun t => (t.1*t.2,t.1+t.2)) ∪
    ((roots h).image fun t => (-t,0))

def meet (e f : ℂ × ℂ) : ℂ := (e.1*f.2-f.1*e.2)/(e.1-f.1)

def poles (h : ℕ) := ((equations h) ×ˢ (equations h)).image fun t => meet t.1 t.2

theorem recovered {u v s t : ℂ} (he : (u,v) ∈ equations h) (hf : (s,t) ∈ equations h)
    (h₁ : p+u*conj p = v) (h₂ : p+s*conj p = t) (hn : u ≠ s) : p ∈ poles h := by
  refine mem_image.mpr ⟨((u,v),(s,t)),mem_product.mpr ⟨he,hf⟩,?_⟩
  change (u*t-s*v)/(u-s) = p
  rw [div_eq_iff (sub_ne_zero.mpr hn)]
  linear_combination s*h₁ - u*h₂

theorem chord_mem (hx : x ∈ roots h) (hy : y ∈ roots h) : (x*y,x+y) ∈ equations h :=
  mem_union_left _ (mem_image.mpr ⟨(x,y),mem_product.mpr ⟨hx,hy⟩,rfl⟩)

theorem lock (a : Hidden.Pair P A p h) (hn : Even P.card) (hk : Odd (innerPoints P).card)
    (hm : (lines P).card+2 = 2*P.card) : p ∈ poles h := by
  obtain ⟨hh,hd⟩ := needed a hn hk hm
  have hp : 0 < (shared h p A).card := by omega
  obtain ⟨x,hx⟩ := card_pos.mp hp
  obtain ⟨hr,hs⟩ := mem_shared.mp hx
  have hxr := double a.pos a.even a.poly.sub hr
  obtain ⟨y,hy,hc⟩ := (root_fan a.pos a.even a.off hxr).mp hs
  by_cases ha : code p ∈ roots h
  · have he : (-code p,0) ∈ equations h := mem_union_right _
      (mem_image.mpr ⟨_,ha,rfl⟩)
    have hg : General (Trim.figure A p) := by unfold Trim.figure;rw [←a.eq];exact a.gen
    apply recovered (chord_mem hxr hy) he hc
    · rw [neg_mul,(reflect_mul a.nz one_ne_zero).2,add_neg_cancel]
    intro e
    apply axis_out hg (fun _ hx => a.unit hx) a.nz a.off hr
    rw [hc.fan_eq (roots_unit a.pos hxr) a.off,e,neg_neg]
  rw [ite_eq_right ha] at hd
  have hsub : ¬shared h p A ⊆ {x,y} := by
    intro e
    have hle := (card_le_card e).trans card_le_two
    omega
  obtain ⟨z,hz,hz'⟩ := not_subset.mp hsub
  rw [mem_insert,mem_singleton,not_or] at hz'
  obtain ⟨ht,hu⟩ := mem_shared.mp hz
  have hzr := double a.pos a.even a.poly.sub ht
  obtain ⟨w,hw,hw'⟩ := (root_fan a.pos a.even a.off hzr).mp hu
  exact recovered (chord_mem hxr hy) (chord_mem hzr hw) hc hw' (different hc hw' hz'.1 hz'.2)

theorem poles_size (hh : 0 < h) : (poles h).card ≤ (h^2+h)^2 := by
  have hm : (equations h).card ≤ h^2+h := by
    refine (card_union_le _ _).trans ((Nat.add_le_add card_image_le card_image_le).trans ?_)
    rw [card_product,card_roots hh,sq]
  refine card_image_le.trans ?_
  rw [card_product,sq (h^2+h)]
  exact Nat.mul_le_mul hm hm

end Polar

end Directions
