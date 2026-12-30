module

public import Addenda.Counting.SpectCriterion

/-!
# New-axis excess is even, with an absolute bound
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

theorem paired_tests (hh : 0 < h) (hv : Even h) (q : ℂ) :
    Even (Triple.tests (roots h) q).card := by
  have hn : (-1:ℂ) ≠ 0 := by norm_num
  have he : Triple.rotate (-1) (roots h) = roots h := by
    apply eq_of_subset_of_card_le _ (Triple.rot_n hn _).ge
    intro x hx
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hx
    rw [neg_one_mul]
    exact Moving.neg_root hh hv hy
  have hs : ∑ _ ∈ Triple.tests (roots h) q, (1:ZMod 2) = 0 := by
    apply sum_involution (fun X _ => Triple.rotate (-1) X)
    · intro _ _
      decide
    · intro X hx _ hX
      apply (Triple.mem_tests.mp hx).2.2.2
      left
      intro x h
      have hm := mem_image_of_mem ((-1:ℂ)*·) h
      rw [neg_one_mul] at hm
      exact hX ▸ (show -x ∈ Triple.rotate (-1) X from hm)
    · intro X hx
      have := Triple.rot_test hn hx
      simpa only [he,neg_sq,one_pow,one_mul] using this
    intro X _
    simpa only [inv_neg,inv_one] using Triple.rot_inv hn X
  rw [Finset.sum_const,nsmul_eq_mul,mul_one,ZMod.natCast_eq_zero_iff] at hs
  exact even_iff_two_dvd.mpr hs

theorem excess (a : Hidden.Pair P (roots h) p h) (hc : code p ∉ roots h) :
    extra (roots h) (code p) = (Triple.tests (roots h) (code p)).card ∧
    extra (roots h) (code p) ≤ 10^63 := by
  have ht := a.large
  have ha : 7 ≤ (roots h).card := by rw [card_roots a.pos];omega
  have hg := (as_pair a).new_axis ha (out_pair a) a.pos a.even (Subset.refl _) hc
  rw [full a,diameters_full a.pos a.even,floorCount] at hg
  have he := Nat.add_left_cancel hg
  rw [he,←Triple.test_eq (as_pair a) (by omega) (Subset.refl _)]
  exact ⟨rfl,(Atoms.absolute (as_pair a) ha a.pos a.even (Subset.refl _) hc).2⟩


theorem witness (hh : 40 < h) (hv : Even h) (hm : m ∈ variants h) :
    ∃ p, Hidden.Pair (Twin.config h p) (roots h) p h ∧ code p ∉ roots h ∧
      count (Twin.config h p) 6 = m := by
  rcases mem_insert.mp hm with rfl|hm
  · obtain ⟨S,hS,f,_,hf⟩ := along_tangent hh hv
    have ht : S.Infinite := Set.infinite_coe_iff.mp
      (aleph0_le_mk_iff.mp (hS.symm ▸ aleph0_lt_continuum.le))
    obtain ⟨r,hr⟩ := ht.nonempty
    obtain ⟨a,_,hc,he⟩ := hf r hr
    exact ⟨f r,a,hc,by rw [full a,he,add_zero]⟩
  obtain ⟨q,hq,rfl⟩ := mem_image.mp hm
  obtain ⟨ha,hn⟩ := mem_sdiff.mp hq
  obtain ⟨u,hu,rfl⟩ := mem_image.mp ha
  obtain ⟨S,hS,f,_,hf⟩ := along_radius hh hv (mem_erase.mp hu).1 (no_vertex (by omega) hn)
  have ht : S.Infinite := Set.infinite_coe_iff.mp
    (aleph0_le_mk_iff.mp (hS.symm ▸ aleph0_lt_continuum.le))
  obtain ⟨r,hr⟩ := ht.nonempty
  obtain ⟨a,_,he⟩ := hf r hr
  exact ⟨f r,a,by rwa [he],by rw [full a,he]⟩

theorem restricted (hh : 40 < h) (hv : Even h) (hm : m ∈ variants h) :
    ∃ r, Even r ∧ r ≤ 10^63 ∧ m = floorCount h + r := by
  obtain ⟨p,a,hc,rfl⟩ := witness hh hv hm
  obtain ⟨he,hl⟩ := excess a hc
  exact ⟨_,by rw [he];exact paired_tests a.pos hv _,hl,full a⟩


theorem strict (hh : 8 ≤ h) : floorCount h < Triple.value h := by
  have he := Triple.value_add h
  have hx := Numeric.choose (2*(h/4))
  have hs : 4*(2*(h/4)) ≤ (2*(h/4))^2 := by
    rw [pow_two]
    exact Nat.mul_le_mul_right _ (by omega)
  unfold floorCount
  omega

theorem apart (hh : 10^33 ≤ h) (hv : Even h) : Triple.value h ∉ variants h := by
  intro hm
  obtain ⟨r,_,he,hr⟩ := restricted (by omega) hv hm
  have ht := Triple.value_add h
  have hx := Numeric.choose (2*(h/4))
  have hs : 10^32*(2*(h/4)) ≤ (2*(h/4))^2 := by
    rw [pow_two]
    exact Nat.mul_le_mul_right _ (by omega)
  unfold floorCount at hr
  omega

theorem dual (hh : 8 ≤ h) : (highLow h).card = 2 :=
  card_pair (strict hh).ne

end Spectrum

end Trace

end Directions
