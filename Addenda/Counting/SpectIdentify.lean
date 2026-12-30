module

public import Addenda.Counting.SpectPolygon

/-!
# When a fixed axis and a single chord or tangent determine both poles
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

open Chord

def meet (q x y : ℂ) := q*(x+y)/(q+x*y)

def seats (h : ℕ) (q : ℂ) := (roots h ×ˢ roots h).image fun e => meet q e.1 e.2

def special (h : ℕ) := (newCodes h ×ˢ roots h).image fun e => meet e.1 e.2 e.2

theorem solve (hc : Through p x y) (hn : p ≠ 0)
    (hxy : x+y ≠ 0) : meet (code p) x y = p := by
  have he := (reflect_mul hn one_ne_zero).2
  have hd : (code p + x*y)*conj p = x+y := by
    rw [add_mul,he]
    exact hc
  have ht : code p + x*y ≠ 0 := fun hh => hxy (by rw [←hd,hh,zero_mul])
  rw [meet,div_eq_iff ht,←hd,mul_left_comm,he,mul_comm]

theorem shared_full (a : Hidden.Pair P (roots h) p h) (hx : x ∈ Polar.shared h p (roots h)) :
    x ∈ roots h ∧ Touch p x := by
  obtain ⟨hr,hf⟩ := Polar.mem_shared.mp hx
  rw [both_full a.pos a.even] at hr
  obtain ⟨y,hy,hc⟩ := (root_fan a.pos a.even a.off hr).mp hf
  have he : x = y := by
    by_contra hn
    exact hc.forbidden a.gen a.plus (a.sub hr) (a.sub hy) (a.unit hr) (a.unit hy) a.off hn
  exact ⟨hr,he ▸ hc⟩

theorem value_old (a : Hidden.Pair P (roots h) p h) (hp : code p ∈ roots h) :
    count P 6 = Triple.value h := by
  have hh := a.large
  have g : Triple.Grid P (roots h) p h := ⟨as_pair a,by rw [card_roots a.pos];omega,
    a.pos,a.even,Subset.refl _,hp⟩
  exact g.result (out_pair a)

theorem shares (a : Hidden.Pair P (roots h) p h) (hm : (lines P).card+d = 2*P.card) :
    (Polar.shared h p (roots h)).card + 4 =
      d + (if code p ∈ roots h then 0 else 1) := by
  have hc := a.card
  have ht := Polar.identity a
  rw [both_full a.pos a.even,card_roots a.pos] at ht
  rw [card_roots a.pos] at hc
  omega


theorem fixed_axis (a : Hidden.Pair P (roots h) p h) (hx : x ∈ Polar.shared h p (roots h)) :
    meet (code p) x x = p := by
  obtain ⟨hr,hc⟩ := shared_full a hx
  apply solve hc a.nz
  rw [←two_mul]
  exact mul_ne_zero (by norm_num) (unit_ne (a.unit hr))

theorem forced_old (a : Hidden.Pair P (roots h) p h) (hp : code p ∈ roots h)
    (hx : x ∈ Polar.shared h p (roots h)) : p ∈ Polar.poles h := by
  obtain ⟨hr,hc⟩ := shared_full a hx
  have he : (-code p,0) ∈ Polar.equations h := mem_union_right _
    (mem_image.mpr ⟨_,hp,rfl⟩)
  apply Polar.recovered (Polar.chord_mem hr hr) he hc
  · rw [neg_mul,(reflect_mul a.nz one_ne_zero).2,add_neg_cancel]
  intro he
  exact axis_distinct a.gen a.plus a.minus a.nz (a.sub hr) (a.unit hr) a.off
    (by rw [Through.fan_eq hc (a.unit hr) a.off,he,neg_neg])

theorem forced_new (a : Hidden.Pair P (roots h) p h) (hp : code p ∉ roots h)
    (hx : x ∈ Polar.shared h p (roots h)) :
    count P 6 = floorCount h ∨ p ∈ special h := by
  by_cases he : extra (roots h) (code p) = 0
  · left
    rw [full a,he,add_zero]
  exact Or.inr (mem_image.mpr ⟨(code p,x),
    mem_product.mpr ⟨mem_sdiff.mpr ⟨extra_iff.mp he,hp⟩,(shared_full a hx).1⟩,fixed_axis a hx⟩)

theorem forced_twice (a : Hidden.Pair P (roots h) p h)
    (hs : 1 < (Polar.shared h p (roots h)).card) : p ∈ Polar.poles h := by
  obtain ⟨x,hx,y,hy,hn⟩ := one_lt_card.mp hs
  obtain ⟨hr,hc⟩ := shared_full a hx
  obtain ⟨ht,hd⟩ := shared_full a hy
  exact Polar.recovered (Polar.chord_mem hr hr) (Polar.chord_mem ht ht) hc hd
    (Polar.different hc hd hn.symm hn.symm)

end Spectrum

end Trace

end Directions
