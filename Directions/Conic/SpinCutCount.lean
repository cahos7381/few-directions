module

public import Directions.Conic.SpinExtension

/-!
# The number of runs cannot exceed one plus the number of deletions
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace Turn

open scoped Classical Pointwise
open Wiring Wiring.Local Grid
variable {P Q V X S : Finset ℂ} {A : Finset ℂˣ} {s t v u : ℂˣ}
variable {x y z g p q w : ℂ} {a b c : ℝ} {i j k n m h r l : ℕ} {F G L : PlaneMap}
variable {R B : Finset ℕ} {b₀ a₀ : ℂ × ℂ} {H J : ℕ}
variable {σ : ℂ → ℕ}

theorem ends_upper (hr : R⊆range h) : (ends R).card+R.card≤h+1 := by
  have hs : (ends R).image Nat.succ⊆insert h (range h \ R) := by
    intro j hj
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hj
    obtain ⟨hi,hn⟩ := mem_filter.mp hi
    have hc := mem_range.mp (hr hi)
    rcases eq_or_ne (i+1) h with he|he
    · exact mem_insert.mpr (.inl he)
    exact mem_insert_of_mem (mem_sdiff.mpr ⟨mem_range.mpr (by omega),hn⟩)
  have ht := (card_le_card hs).trans (card_insert_le ..)
  rw [card_image_of_injective _ Nat.succ_injective] at ht
  have hu := card_sdiff_add_card_eq_card hr
  rw [card_range] at hu
  omega

theorem valid_pair (hP : Regular P) (hn : 3≤P.card)
    (hm : (lines P).card+vacancies P i<2*P.card) : i+1<(lines P).card := by
  have hh := n_lower hP hn
  unfold vacancies at hm
  obtain ⟨a,ha⟩ := exists_at (P:=P) (i:=i+1) (by omega)
  obtain ⟨x,y,hx,-⟩ := ha
  rw [←slope_count hP]
  exact hx.bound

theorem vacancies_upper (hP : Regular P) (hn : 5≤P.card)
    (hf : FitsOrder P (lines P).card)
    (hm : (lines P).card+vacancies P i<2*P.card) :
    vacancies P i+2*P.card≤2*(lines P).card+2 := by
  obtain ⟨Q,hQ,hs,hc,he,ht⟩ := full_extension hP hn rfl hf
  have hv := exact_pair hQ he (i:=i) (by rw [hc];exact valid_pair hP (by omega) hm)
  rw [retained hP hQ hs ht hv]
  have hl := ends_upper ((image_mono (slot Q i) hs).trans_eq (slot_range hQ i))
  rw [card_image_of_injOn ((slot_inj hQ i).mono (coe_subset.mpr hs))] at hl
  omega

end Turn

end Directions
