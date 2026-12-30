/-
Few Directions Project. Apache-2.0.
-/
module

public import Lift30.Torsion.FuReduce

/-!
# Five normalized configurations on the sixtieth roots
-/

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.BandGap.Lift.Fu

open Complex _root_.Directions.Torsion Chord
open scoped ComplexConjugate

variable {A B C : Finset ℂ} {w u v p q : ℂ} {F : Form} {h : ℕ} {i j : Fin 5}

/-- Fix one primitive sixtieth root. The first configuration is on
a 30-gon. The other four use the four distinct choices of phase up to
sign and inversion in the 60-gon construction. -/
def labels (i : Fin 5) : Finset ℕ :=
  if i = 0 then {0,2,4,6,12,16,22,30,38,44,48,54,56,58} else
  if i = 1 then {0,1,3,5,7,11,21,30,39,49,53,55,57,59} else
  if i = 2 then {0,7,11,17,21,25,27,30,33,35,39,43,49,53} else
  if i = 3 then {0,1,5,9,11,17,27,30,33,43,49,51,55,59} else
  {0,5,13,21,23,27,29,30,31,33,37,39,47,55}

def phase (i : Fin 5) : ℕ :=
  if i ≤ 1 then 1 else if i = 2 then 7 else if i = 3 then 11 else 13

def model (w : ℂ) (i : Fin 5) := (labels i).image (fun k => w^k)

theorem labels_length (i : Fin 5) : (labels i).card = 14 := by
  fin_cases i <;> decide

theorem labels_range (i : Fin 5) : ∀ k ∈ labels i, k < 60 := by
  fin_cases i <;> decide

theorem labels_zero (i : Fin 5) : 0 ∈ labels i := by fin_cases i <;> decide

theorem labels_half (i : Fin 5) : 30 ∈ labels i := by fin_cases i <;> decide

theorem labels_neg (i : Fin 5) : ∀ k ∈ labels i, (60-k)%60 ∈ labels i := by
  fin_cases i <;> decide

theorem labels_axis (i : Fin 5) :
    ∀ k ∈ labels i, (30+k)%60 ∈ labels i → k = 0 ∨ k = 30 := by
  fin_cases i <;> decide

theorem phase_coprime (i : Fin 5) : (phase i).Coprime 60 := by fin_cases i <;> decide

theorem phase_labels (hi : i ≠ 0) :
    labels i = (labels 1).image (fun n => phase i * n % 60) := by
  fin_cases i
  · exact (hi rfl).elim
  all_goals decide

theorem labels_distinct (hij : i ≠ j) :
    (∃ k ∈ labels i, k ∉ labels j) ∧ (∃ k ∈ labels i, (30+k)%60 ∉ labels j) := by
  revert hij
  fin_cases i <;> fin_cases j <;> decide

theorem phase_power (hw : IsPrimitiveRoot w 60) (n : ℕ) : w^(n%60) = w^n := by
  conv => rhs; rw [← Nat.mod_add_div n 60, pow_add, pow_mul, hw.pow_eq_one, one_pow, mul_one]

theorem phase_half (hw : IsPrimitiveRoot w 60) : w^30 = -1 := by
  have he : (w^30)^2 = 1 := by rw [← pow_mul]; exact hw.pow_eq_one
  exact (sq_eq_one_iff.mp he).resolve_left (hw.pow_ne_one_of_pos_of_lt (by decide) (by decide))

theorem phase_model (hw : IsPrimitiveRoot w 60) (hi : i ≠ 0) :
    model w i = model (w^phase i) 1 := by
  rw [model, model, phase_labels hi, image_image]
  exact image_congr (fun n _ => by rw [Function.comp_apply, phase_power hw, pow_mul])

theorem model_card (hw : IsPrimitiveRoot w 60) (i : Fin 5) : (model w i).card = 14 := by
  have hi : Set.InjOn (fun n => w^n) ↑(labels i) :=
    fun _ h _ h' => hw.pow_inj (labels_range i _ h) (labels_range i _ h')
  rw [model,card_image_of_injOn hi,labels_length]

theorem model_mem (hw : IsPrimitiveRoot w 60) {k : ℕ} (hk : k < 60) :
    w^k ∈ model w i ↔ k ∈ labels i := by
  constructor
  · intro he
    obtain ⟨n,hn,e⟩ := mem_image.mp he
    rwa [← hw.pow_inj (labels_range i n hn) hk e]
  exact fun h => mem_image_of_mem _ h

theorem model_roots (hw : IsPrimitiveRoot w 60) (i : Fin 5) : model w i ⊆ roots 60 := by
  apply image_subset_iff.mpr
  intro n _
  rw [mem_roots (by decide), ← pow_mul, mul_comm, pow_mul, hw.pow_eq_one, one_pow]

theorem model_one (w : ℂ) (i : Fin 5) : 1 ∈ model w i :=
  mem_image.mpr ⟨0,labels_zero i,pow_zero _⟩

theorem model_neg_one (hw : IsPrimitiveRoot w 60) (i : Fin 5) : -1 ∈ model w i :=
  mem_image.mpr ⟨30,labels_half i,phase_half hw⟩

theorem model_inv (hw : IsPrimitiveRoot w 60) (hu : u ∈ model w i) : u⁻¹ ∈ model w i := by
  obtain ⟨k,hk,rfl⟩ := mem_image.mp hu
  have hn := pow_ne_zero k (hw.ne_zero (by decide))
  refine mem_image.mpr ⟨_,labels_neg i k hk,?_⟩
  rw [phase_power hw]
  apply mul_right_cancel₀ hn
  rw [← pow_add,Nat.sub_add_cancel (labels_range i k hk).le,hw.pow_eq_one,inv_mul_cancel₀ hn]

theorem model_axis (hw : IsPrimitiveRoot w 60) (hu : u ∈ model w i) (hv : -u ∈ model w i) :
    u = 1 ∨ u = -1 := by
  obtain ⟨k,hk,rfl⟩ := mem_image.mp hu
  have h : w^((30+k)%60) ∈ model w i := by
    rw [phase_power hw,pow_add,phase_half hw,neg_one_mul]
    exact hv
  rcases labels_axis i _ hk ((model_mem hw (Nat.mod_lt _ (by decide))).mp h) with rfl|rfl
  · exact Or.inl (pow_zero _)
  exact Or.inr (phase_half hw)

end Directions.BandGap.Lift.Fu
