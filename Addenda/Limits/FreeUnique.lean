module

public import Addenda.Limits.FreeNew

/-!
# A second set on the same axis is the reference set or its negative
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace Trace

open Corners Trim LinearBound
open scoped Classical

namespace Generic

open Atoms Frequency Tangencies
variable {O P A B X Y : Finset ℂ} {h n m k j d K : ℕ} {S T : Finset Mark}
variable {p q u v r x y z t w : ℂ} {a c : Mark} {W : ℂ → ℕ}
variable {e f : ℂ → ℤ} {L : Mark → ℂ → ℤ} {τ : ℂ → ℂ} {d' : ℤ}
variable {D : ℂ → ℤ} {s : ℂ → ℂ}

open Triple

theorem rigid (g : Ref h conductor p Y (productOf Y)) (Q : Independent Y) (hp : p ≠ 0)
    (hx : X ⊆ roots h) (b : Regular X p) : X=Y ∨ X=rotate (-1) Y := by
  obtain ⟨L,ha⟩ := start_chart g Q (plain g.pos hx b)
  obtain ⟨D,s,hM⟩ := ha.matching
  obtain ⟨q,hq,hm⟩ := proportional ha hM
  have he : X = rotate q Y := by
    ext x
    constructor
    · intro hx
      exact mem_image.mpr ⟨s x,hM.bij.mapsTo hx,(hm x hx).symm⟩
    intro hx
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hx
    obtain ⟨z,hz,rfl⟩ := hM.bij.surjOn hy
    rwa [←hm z hz]
  have hf := b.full
  rw [Atoms.total,he] at hf
  have hv := rot_moment hq Q.size p
  rw [g.eq,mul_zero] at hv
  have hn : ∑ y ∈ rotate q Y, y ≠ 0 := by
    rw [rotate,sum_image (show Set.InjOn (q*·) ↑Y from
      fun _ _ _ _ h => mul_left_cancel₀ hq h),←mul_sum]
    exact mul_ne_zero hq g.ne
  have hz : q^2=1 := by
    apply mul_right_cancel₀ hp
    apply mul_right_cancel₀ hn
    unfold moment at hv hf
    linear_combination hv - hf
  rcases sq_eq_one_iff.mp hz with rfl|rfl
  · left;simpa [rotate] using he
  exact Or.inr he

theorem at_most (a : Hidden.Pair P (roots h) u h) (g : Ref h conductor (code u) Y (productOf Y))
    (Q : Independent Y) : extra (roots h) (code u) ≤ 2 := by
  have hp := outside g Q a.even
  have ha : 5 ≤ (roots h).card := by rw [card_roots g.pos];have := a.large;omega
  rw [(Spectrum.excess a hp).1,←Triple.test_eq (as_pair a) ha (Subset.refl _)]
  refine le_trans (card_le_card ?_) (card_le_two (a:=Y) (b:=rotate (-1) Y))
  intro X hx
  rw [mem_insert,mem_singleton]
  exact rigid g Q (unit_ne (code_norm a.nz)) (mem_rem.mp hx).1
    (regular (as_pair a) ha hx a.pos a.even (Subset.refl _) hp)

theorem exact_two (hh : 40 < h) (hv : Even h) (hy : Y ⊆ roots h) (Q : Independent Y) :
    extra (roots h) (code (axis Y)) = 2 := by
  obtain ⟨hn,g⟩ := marked Q (by omega) hy
  have hp := outside g Q hv
  obtain ⟨t,ht,_⟩ := convex hh hv hn hp
  have a := general hh hv hn hp ht
  have hc := (tangent g.pos hv hn hp (mem_sdiff.mp ht).1).1
  have hl := at_most a (by rw [hc];exact g) Q
  have he := (Spectrum.excess a (by rwa [hc])).1
  rw [hc] at hl he
  have ht' := Spectrum.paired_tests g.pos hv (code (axis Y))
  rw [←he,Nat.even_iff] at ht'
  have hz : extra (roots h) (code (axis Y)) ≠ 0 :=
    Spectrum.extra_iff.mpr (mem_image_of_mem _ (mem_erase.mpr
      ⟨hn,mem_image_of_mem _ (mem_powersetCard.mpr ⟨hy,Q.size⟩)⟩))
  omega

end Generic

end Trace

end Directions
