/-
Few Directions Project. Apache-2.0.
-/
module

public import Odd31.TwoLines.TwoQuotas

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.Critical

open Complex

variable {P Q R : Finset ℂ} {o o' a b x y z : ℂ} {F G : PlaneMap}

namespace TwoLine

variable {X Y Z L M : Finset ℂ} {p q u v w : ℂ} {A B D E H R' : Finset ℝ} {r s i j k m n : ℕ} {t a' b' c d e : ℝ}

def magnitudes (A : Finset ℝ) : Finset ℝ := A.image abs

theorem mag (ht : t∈A) : |t|∈magnitudes A := mem_image_of_mem _ ht

theorem NZ.positive (h : NZ A) : Pos (magnitudes A) := by
  intro t ht
  obtain ⟨x,hx,rfl⟩ := mem_image.mp ht
  exact abs_pos.mpr (h.ne hx)

theorem mag_nonempty (h : A.Nonempty) : (magnitudes A).Nonempty := h.image _

theorem mag_single (h : ¬paired A) : (magnitudes A).card=A.card := by
  apply card_image_iff.mpr
  intro x hx y hy he
  rcases abs_eq_abs.mp he with he|rfl
  · exact he
  exact (h ⟨_,hy,hx⟩).elim

theorem mag_pos_card (h : Pos A) : (reflect A).card=2*A.card := by
  have hn : ¬paired A := by
    rintro ⟨x,hx,hy⟩
    linarith [h _ hx,h _ hy]
  rw [reflect_card,gap_full hn,two_mul]

theorem reflect_mag (A : Finset ℝ) : reflect (magnitudes A)=reflect A := by
  ext t
  simp only [mem_reflect,magnitudes,mem_image]
  constructor
  · rintro (⟨x,hx,rfl⟩|⟨x,hx,he⟩)
    · rcases le_total 0 x with h|h
      · exact Or.inl (by rwa [abs_of_nonneg h])
      exact Or.inr (by rwa [abs_of_nonpos h,neg_neg])
    rcases (abs_eq (show 0≤ -t by rw [← he];exact abs_nonneg _)).mp he with h|h
    · exact Or.inr (h ▸ hx)
    exact Or.inl (by simpa [h] using hx)
  rintro (ht|ht)
  · rcases le_total 0 t with h|h
    · exact Or.inl ⟨t,ht,abs_of_nonneg h⟩
    exact Or.inr ⟨t,ht,abs_of_nonpos h⟩
  rcases le_total 0 t with h|h
  · exact Or.inl ⟨-t,ht,by rw [abs_neg,abs_of_nonneg h]⟩
  exact Or.inr ⟨-t,ht,by rw [abs_neg,abs_of_nonpos h]⟩

theorem NZ.mag_count (h : NZ A) : 2*(magnitudes A).card = A.card+gap A := by
  rw [←mag_pos_card h.positive,reflect_mag,reflect_card]

namespace Signed

theorem abs_ratios (h : Signed A B D) :
    Ratios (magnitudes A) (magnitudes B) (magnitudes D) := by
  refine ⟨mag_nonempty h.num,mag_nonempty h.den,h.nz.positive,h.nz'.positive,?_⟩
  intro a ha b hb
  obtain ⟨x,hx,rfl⟩ := mem_image.mp ha
  obtain ⟨y,hy,rfl⟩ := mem_image.mp hb
  rw [←abs_div]
  exact mag (h.hit _ hx _ hy)

theorem alternatives (h : Signed A B D) (ha : 2≤A.card) (hb : 2≤B.card)
    (hk : k≤1) (he : Even (A.card+B.card+k)) (hd : D.card+2 ≤ A.card+B.card+k) :
    (k=1 ∧ ¬paired A ∧ ¬paired B) ∨ (paired A ∧ paired B ∧ gap A+gap B=k) := by
  have h₁ (hf : paired A) : gap B≤k := by
    have := h.paired_num hf
    rw [reflect_card] at this
    omega
  have h₂ (hf : paired B) : gap A≤k := by
    have := h.paired_den hf
    rw [reflect_card] at this
    omega
  by_cases hA : paired A
  · have hB : paired B := by
      by_contra hB
      have := h₁ hA
      rw [gap_full hB] at this
      omega
    refine Or.inr ⟨hA,hB,?_⟩
    have := h₁ hA
    have := h₂ hB
    have := h.nz.mag_count
    have := h.nz'.mag_count
    obtain ⟨_,hv⟩ := he
    omega
  have hB : ¬paired B := by
    intro hB
    have := h₂ hB
    rw [gap_full hA] at this
    omega
  have hh := h.abs_ratios.card
  rw [mag_single hA,mag_single hB] at hh
  have hc : (magnitudes D).card ≤ D.card := card_image_le
  exact Or.inl ⟨by omega,hA,hB⟩

end Signed

end TwoLine


end Directions.Critical
