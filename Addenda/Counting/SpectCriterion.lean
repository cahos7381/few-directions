module

public import Addenda.Counting.SpectSlide
public import Addenda.Counting.SpectRadial

/-!
# Exact criterion for continuum many affine classes in a prescribed fibre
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

theorem variant_classes (hh : 40 < h) (hv : Even h) (hm : m ∈ variants h) :
    Cardinal.mk (classes (h+2) 3 m) = 𝔠 := by
  rcases mem_insert.mp hm with rfl|hm
  · obtain ⟨S,hS,f,_,hf⟩ := along_tangent hh hv
    obtain ⟨r,hr⟩ : S.Nonempty := by
      have ht : S.Infinite := Set.infinite_coe_iff.mp
        (aleph0_le_mk_iff.mp (hS.symm ▸ aleph0_lt_continuum.le))
      exact ht.nonempty
    obtain ⟨a,_,hc,he⟩ := hf r hr
    simpa only [he,add_zero] using new_three hh hv a.nz hc
  obtain ⟨q,hq,rfl⟩ := mem_image.mp hm
  obtain ⟨ha,hn⟩ := mem_sdiff.mp hq
  obtain ⟨u,hu,rfl⟩ := mem_image.mp ha
  exact new_three hh hv (mem_erase.mp hu).1 hn

theorem attained (hh : 40 < h) (hv : Even h) (hm : m ∈ allowed h d) :
    Cardinal.mk (classes (h+2) d m) = 𝔠 := by
  unfold allowed at hm
  split at hm
  next hd =>
    subst d
    rw [highLow,mem_insert,mem_singleton] at hm
    rcases hm with rfl|rfl
    · exact low_four hh hv
    exact high_four hh hv
  split at hm
  next hd =>
    subst d
    exact variant_classes hh hv hm
  exact (notMem_empty _ hm).elim

theorem large (hn : 55002 ≤ n) (hv : Even n) (hm : m ∈ allowed (n-2) d) :
    Cardinal.mk (classes n d m) = 𝔠 := by
  have he : Even (n-2) := by rw [Nat.even_iff] at hv ⊢;omega
  simpa only [Nat.sub_add_cancel (show 2 ≤ n by omega)] using attained (by omega) he hm

theorem criterion (hn : 55002 ≤ n) (hd : 3 ≤ d) :
    (Cardinal.mk (classes n d m) = 𝔠 ↔ Even n ∧ m ∈ allowed (n-2) d) ∧
    ((classes n d m).Finite ↔ ¬(Even n ∧ m ∈ allowed (n-2) d)) := by
  have he : (classes n d m).Finite → Cardinal.mk (classes n d m) ≠ 𝔠 := by
    intro hf
    have := hf.fintype
    exact (lt_trans (mk_lt_aleph0 _) aleph0_lt_continuum).ne
  exact ⟨⟨fun h => by_contra fun hs => he (finite hn hd hs) h,
    fun ⟨hv,hm⟩ => large hn hv hm⟩,
    ⟨fun h ⟨hv,hm⟩ => he h (large hn hv hm),finite hn hd⟩⟩

end Spectrum

end Trace

end Directions
