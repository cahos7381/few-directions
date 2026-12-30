module

public import Addenda.Incidence.QuartDigit

/-!
# Only cubically many four-sets can fail short independence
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

def cost (h : ℕ) := 33^3 * (16*h.gcd conductor)

def extend (h : ℕ) (A : Finset ℂ) (f : A → Fin 33) :=
  if 0 < index A f ∧ index A f ≤ 16 then
    ((roots h).filter (fun x =>
      x^(index A f*conductor) = ((∏ i ∈ A, i ^ digit A f i)^conductor)⁻¹)).image (fun x => insert x A)
  else ∅

theorem gcd_small (hh : 0 < h) (hj : 0 < j) (hn : j ≤ 16) :
    h.gcd (j*conductor) ≤ 16*h.gcd conductor := by
  have hd : h.gcd (j*conductor) ∣ (j*h).gcd (j*conductor) :=
    Nat.dvd_gcd (dvd_mul_of_dvd_right (Nat.gcd_dvd_left ..) _) (Nat.gcd_dvd_right ..)
  rw [Nat.gcd_mul_left] at hd
  exact (Nat.le_of_dvd (Nat.mul_pos hj (Nat.gcd_pos_of_pos_left _ hh)) hd).trans
    (Nat.mul_le_mul_right _ hn)

theorem extend_bound (hh : 0 < h) (f : A → Fin 33) :
    (extend h A f).card ≤ 16*h.gcd conductor := by
  unfold extend
  split
  next hj =>
    have hk : 0 < index A f := by omega
    apply card_image_le.trans
    have ht := fibre_gcd hh (Subset.refl (roots h)) one_ne_zero (index A f*conductor)
      (((∏ i ∈ A, i ^ digit A f i)^conductor)⁻¹)
    simp only [div_one] at ht
    exact ht.trans (gcd_small hh hk hj.2)
  simp

def excluded (h : ℕ) := (powersetCard 3 (roots h)).biUnion fun A =>
  (univ : Finset (A → Fin 33)).biUnion (extend h A)

def genericSets (h : ℕ) := (powersetCard 4 (roots h)).filter Independent

theorem excluded_size (hh : 0 < h) : (excluded h).card ≤ h.choose 3 * cost h := by
  have hc : h.choose 3 = (powersetCard 3 (roots h)).card := by rw [card_powersetCard,card_roots hh]
  rw [hc]
  unfold excluded
  apply card_biUnion_le_card_mul
  intro A ha
  have ht := card_biUnion_le_card_mul univ (extend h A) _ (fun f _ => extend_bound hh f)
  rwa [card_univ,Fintype.card_fun,Fintype.card_fin,Fintype.card_coe,(mem_powersetCard.mp ha).2] at ht


theorem lower (hh : 0 < h) : h.choose 4 ≤ (genericSets h).card + h.choose 3*cost h := by
  have hs : powersetCard 4 (roots h) ⊆ genericSets h ∪ excluded h := by
    intro Y hy
    by_cases he : Independent Y
    · exact mem_union_left _ (mem_filter.mpr ⟨hy,he⟩)
    obtain ⟨hs,hc⟩ := mem_powersetCard.mp hy
    obtain ⟨e,hb,hm,hp,x,hx,hn⟩ := positive hc he
    obtain ⟨f,hl,ht,hf⟩ := identify hb hm hp hx hn
    have ha : Y.erase x ∈ powersetCard 3 (roots h) := mem_powersetCard.mpr
      ⟨(erase_subset x Y).trans hs,by rw [card_erase_of_mem hx,hc]⟩
    refine mem_union_right _ (mem_biUnion.mpr ⟨_,ha,mem_biUnion.mpr ⟨f,mem_univ _,?_⟩⟩)
    rw [extend,ite_eq_left (And.intro hl ht)]
    exact mem_image.mpr ⟨x,mem_filter.mpr ⟨hs hx,hf⟩,insert_erase hx⟩
  have ht := (card_le_card hs).trans (card_union_le ..)
  rw [card_powersetCard,card_roots hh] at ht
  exact ht.trans (Nat.add_le_add_left (excluded_size hh) _)

end Quartic

end Trace

end Directions
