module

public import Addenda.Incidence.QuartReflection

/-!
# Each normalized class uses at least four four-sets
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace Trace

open Corners Trim LinearBound
open scoped Classical

namespace Quartic

open Generic Tangencies Spectrum
variable {P O A B X Y Z U : Finset ℂ} {n h k d m j : ℕ} {p q r u v w x y z t : ℂ}
variable {e f : ℂ → ℤ} {F T : Finset (Finset ℂ)} {D : Set (Finset ℂ)}

def panel (h : ℕ) := (newCodes h).image (seat h)

theorem double {α β : Type} [DecidableEq β] (X : Finset α) (Y : Finset β) (f : α → β)
    (h : ∀ y ∈ Y, 2 ≤ (X.filter fun x => f x = y).card) : 2*Y.card ≤ X.card := by
  have hm := sum_le_sum h
  rw [sum_const,smul_eq_mul,mul_comm,sum_card_fiberwise_eq_card_filter X Y f] at hm
  exact hm.trans (card_filter_le ..)

theorem paired (hh : 40 < h) (hv : Even h) : 2*(panel h).card ≤ (newCodes h).card := by
  apply double _ _ (seat h)
  intro D hd
  obtain ⟨q,hq,rfl⟩ := mem_image.mp hd
  obtain ⟨hn,hne⟩ := conjugate hh hv hq
  exact one_lt_card.mpr ⟨q,mem_filter.mpr ⟨hq,rfl⟩,conj q,
    mem_filter.mpr ⟨hn,conj_seat (by omega) q⟩,hne⟩

theorem two_each (hh : 40 < h) (hv : Even h) (hp : p ∈ newCodes h) :
    2 ≤ extra (roots h) p := by
  obtain ⟨u,a,rfl⟩ := realize_code hh hv hp
  obtain ⟨he,hn⟩ := mem_sdiff.mp hp
  have ht := extra_iff.mpr he
  have hz := Spectrum.paired_tests a.pos hv (code u)
  rw [←(Spectrum.excess a hn).1,Nat.even_iff] at hz
  omega

theorem bounded (hh : 40 < h) (hv : Even h) : 4*(panel h).card ≤ h.choose 4 := by
  have ht : 2*(newCodes h).card ≤ (powersetCard 4 (roots h)).card := by
    apply double _ _ (fun X => code (axis X))
    intro q hq
    refine (two_each hh hv hq).trans (card_le_card ?_)
    intro X hx
    obtain ⟨hx,_,he⟩ := mem_filter.mp hx
    exact mem_filter.mpr ⟨hx,he⟩
  rw [card_powersetCard,card_roots (by omega : 0<h)] at ht
  have := paired hh hv
  omega

end Quartic

end Trace

end Directions
