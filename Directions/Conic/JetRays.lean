module

public import Directions.Conic.SpinOrder

/-!
# The missing directions at a point
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace Jet

open scoped Classical
open Wiring Corners Polynomial
variable {P A B V U : Finset ℂ} {x y z p q a b c : ℂ} {t u d h : ℝ}
  {m n k i j l r s : ℕ} {D E : Finset ℝ} {F G H : ℝ[X]}

def seen (P : Finset ℂ) (x : ℂ) := (P.erase x).image (slope x)
def holes (P : Finset ℂ) (x : ℂ) := slopeSet P \ seen P x
def deficit (P : Finset ℂ) := (slopeSet P).card - (P.card-1)

theorem ray_mem (hy : y∈P) (hne : x≠y) : slope x y∈seen P x :=
  mem_image_of_mem _ (mem_erase.mpr ⟨hne.symm,hy⟩)

theorem seen_sub (hx : x∈P) : seen P x ⊆ slopeSet P := by
  intro u hu
  obtain ⟨y,hy,rfl⟩ := mem_image.mp hu
  obtain ⟨hne,hy⟩ := mem_erase.mp hy
  exact mem_image_of_mem chart (code_sub_mem hy hx hne)

theorem slope_injective (hp : Regular P) (hx : x∈P) :
    Set.InjOn (slope x) ↑(P.erase x) := by
  intro y hy z hz he
  obtain ⟨hxy,hy⟩ := mem_erase.mp hy
  obtain ⟨hxz,hz⟩ := mem_erase.mp hz
  exact hp.unique (i:=tick P x y) ⟨hx,hy,hxy.symm,rfl⟩
    ⟨hx,hz,hxz.symm,by rw [tick,tick,he]⟩

theorem seen_card (hp : Regular P) (hx : x∈P) : (seen P x).card=P.card-1 := by
  rw [seen,card_image_of_injOn (slope_injective hp hx),card_erase_of_mem hx]

theorem holes_card (hp : Regular P) (hx : x∈P) : (holes P x).card=deficit P := by
  rw [holes,card_sdiff_of_subset (seen_sub hx),seen_card hp hx,deficit]

theorem count (hp : Regular P) (hn : 0<P.card) :
    (slopeSet P).card+1=P.card+deficit P := by
  obtain ⟨x,hx⟩ := card_pos.mp hn
  have h := card_le_card (seen_sub hx)
  rw [seen_card hp hx] at h
  unfold deficit
  omega

end Jet

end Directions
