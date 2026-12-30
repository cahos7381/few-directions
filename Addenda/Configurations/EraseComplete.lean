module

public import Addenda.Configurations.ErasePeriod

/-!
# The spectrum at odd sample sizes is attained by a single family
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace Trace

open Corners
open scoped Classical
open Trim LinearBound

namespace Triple
namespace Deletion

variable {h i j k l n m d e f : ℕ} {z x y p u v w a b c t : ℂ}
variable {O A B X Y U : Finset ℂ} {S T : Finset (Finset ℂ)}

def attainable (n r : ℕ) := ∃ P A : Finset ℂ,
  P.card = n ∧ General P ∧ (lines P).card+4 ≤ 2*n ∧ A ⊆ P ∧ OnConic A ∧ P.card = A.card+2 ∧
    twoAway P ∧ count P 6 = r

theorem all_models (hh : 180 < h) (hv : Twin.Valid h u) :
    (roots h).image (fun t => count (puncture h u t) 6) = spectrum h := by
  have h₀ : 8 ≤ h := by omega
  have g := grid hv h₀
  ext m
  rw [mem_image,mem_spectrum hh hv.even]
  constructor
  · rintro ⟨t,ht,rfl⟩
    exact ⟨_,possible g ht,(model hv h₀ ht).2.2.2.2.2.2.symm⟩
  rintro ⟨e,he,rfl⟩
  obtain ⟨t,ht,hk⟩ := realize hv.pos hv.even hv.axis (fun _ hz => g.pair.axis_ne hz) he
  exact ⟨t,ht,by rw [(model hv h₀ ht).2.2.2.2.2.2,hk]⟩

theorem exists_model (hh : 180 < h) (hv : Even h) : Twin.Valid h (Twin.pole h 1) :=
  Twin.Admissible.valid ⟨⟨by decide,by omega⟩,hv,by decide,by omega⟩

theorem every (hh : 180 < h) (hv : Even h) (hm : m ∈ spectrum h) : attainable (h+1) m := by
  have ht := exists_model hh hv
  rw [←all_models hh ht] at hm
  obtain ⟨t,hx,rfl⟩ := mem_image.mp hm
  obtain ⟨hc,hg,hl,ha,hq,_⟩ := model ht (by omega) hx
  refine ⟨_,_,hc,hg,hl.le,Trim.sub ..,hq,?_,ha,rfl⟩
  rw [hc,card_erase_of_mem hx,card_roots ht.pos]
  omega

theorem complete (hn : 55002 ≤ n) (ho : Odd n) :
    attainable n m ↔ m ∈ spectrum (n-1) := by
  have hv : Even (n-1) := by rw [Nat.odd_iff] at ho;rw [Nat.even_iff];omega
  constructor
  · rintro ⟨P,A,rfl,hg,hm,hs,hq,hc,he,rfl⟩
    obtain ⟨_,e,hk,ht⟩ := forced he hg hs hq hc.le hn ho hm
    exact (mem_spectrum (by omega) hv).mpr ⟨e,hk,ht.symm⟩
  intro hm
  simpa only [Nat.sub_add_cancel (show 1 ≤ n by omega)] using every (by omega) hv hm

end Deletion
end Triple

end Trace

end Directions
