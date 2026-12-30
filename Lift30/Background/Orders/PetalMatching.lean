module

public import Lift30.Background.Orders.PetalColumns

/-!
# Two central chord labels on a selected family of columns
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace Turn.Petals

open scoped Classical Pointwise
open Wiring Turn Phase Shapes
variable {P Q R S V W : Finset ℂ} {F L : PlaneMap} {A B C X Y H : Finset ℂˣ}
    {s t d x y z v w : ℂˣ} {a b : ℝ} {g p q u : ℂ}
    {i j k l n h m r N : ℕ}


def midpoints (g p : ℂ) (S : Finset ℂ) (j : ℕ) :=
  if Even j then (fixed S p).image (g^(j/2)*·) else ∅

theorem matched (hh : 0<h) (hg : g≠0) (hd : Distinct (g^h) (2*k))
    (hs : S⊆roots h) (hc : Closed S p)
    (hi : i≤j) (hj : j<k) (hu : u∈S) (hl : g^i*u∈loose (strip g k S) (g^j*p)) :
    g^i*u∈midpoints g p S j := by
  have hv := hc u hu
  have hn := unit_ne (roots_unit hh (hs hu))
  have hw : g^i*u=g^(j-i)*(p/u) := by
    by_contra he
    apply (mem_filter.mp hl).2
    exact ⟨_,mem_strip.mpr ⟨j-i,by omega,_,hv,rfl⟩,he,by
      rw [mul_mul_mul_comm,←pow_add,Nat.add_sub_of_le hi,mul_div_cancel₀ _ hn]⟩
  obtain ⟨he,hq⟩ := coord_inj hg hd hh (by omega) (by omega) (hs hu) (hs hv) hw
  have h₂ : u^2=p := by rw [pow_two,←eq_div_iff hn];exact hq
  rw [midpoints,ite_eq_left (show Even j from ⟨i,by omega⟩),show j/2=i by omega]
  exact mem_image_of_mem _ (mem_filter.mpr ⟨hu,h₂⟩)

theorem pair_price (hh : 0<h) (hg : g≠0) (hd : Distinct (g^h) (2*k))
    (hs : S⊆roots h) (hc : Closed S p) (hk : 2≤k) :
    (loose (strip g k S) (g^(k-2)*p)).card+
      (loose (strip g k S) (g^(k-1)*p)).card≤S.card+(fixed S p).card := by
  have h₁ : loose (strip g k S) (g^(k-2)*p) ⊆
      S.image (g^(k-1)*·) ∪ midpoints g p S (k-2) := by
    intro x hx
    obtain ⟨i,hi,u,hu,rfl⟩ := mem_strip.mp (mem_filter.mp hx).1
    rcases eq_or_ne i (k-1) with rfl|he
    · exact mem_union_left _ (mem_image_of_mem _ hu)
    exact mem_union_right _ (matched hh hg hd hs hc (by omega) (by omega) hu hx)
  have h₂ : loose (strip g k S) (g^(k-1)*p) ⊆ midpoints g p S (k-1) := by
    intro x hx
    obtain ⟨i,hi,u,hu,rfl⟩ := mem_strip.mp (mem_filter.mp hx).1
    exact matched hh hg hd hs hc (by omega) (by omega) hu hx
  have hm : (midpoints g p S (k-2)).card+(midpoints g p S (k-1)).card≤(fixed S p).card := by
    unfold midpoints
    simp only [Nat.even_iff]
    split <;> split <;> first | omega | (simp only [card_empty,zero_add,add_zero]; exact card_image_le)
  have hv := (card_le_card h₁).trans ((card_union_le ..).trans (Nat.add_le_add_right card_image_le _))
  have := card_le_card h₂
  omega

end Turn.Petals

end Directions
