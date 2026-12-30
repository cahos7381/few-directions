/-
Few Directions Project. Apache-2.0.
-/
module

public import Lift30.Thresholds.DropFive
public import Lift30.Background.Supports.StrideSpan

/-!
# The entire upper spectrum occurs on integer ellipses
-/

@[expose] public section
noncomputable section
open Finset
open scoped Classical

namespace Directions.BandGap.Lift.Drop

open Arithmetic Phase Corona Literal Turn.Shapes Turn.Petals Turn.Run

variable {n m k : ℕ} {K : IntermediateField ℚ ℝ}

theorem step_injective : Function.Injective (fun i : ℕ => Hex.step^i) := by
  intro i j he
  have hd : Distinct Hex.step (i+j+1) := fun l hl _ => Hex.step_order hl
  exact hd.inj (unit_ne Hex.step_unit) (by omega) (by omega) he

theorem lift_sums (A : Finset ℕ) :
    products (A.image (Hex.step^·)) = (sums A).image (Hex.step^·) := by
  have hu : UnitSet (A.image (Hex.step^·)) := by
    intro z hz
    obtain ⟨i,-,rfl⟩ := mem_image.mp hz
    rw [norm_pow,Hex.step_unit,one_pow]
  ext z
  rw [mem_products hu,mem_image]
  constructor
  · rintro ⟨x,hx,y,hy,hn,rfl⟩
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hy
    exact ⟨i+j,sum_mem hi hj (ne_of_apply_ne (Hex.step^·) hn),pow_add ..⟩
  rintro ⟨i,hi,rfl⟩
  obtain ⟨a,ha,b,hb,hn,rfl⟩ := mem_sums.mp hi
  exact ⟨_,mem_image_of_mem _ ha,_,mem_image_of_mem _ hb,
    step_injective.ne hn,(pow_add ..).symm⟩

theorem integer_high (hn : 2 ≤ n) (hl : 2*n ≤ m+3) (hu : m ≤ n.choose 2) :
    ∃ P, SampleSet P n ∧ (lines P).card = m := by
  obtain ⟨A,hA⟩ := integer_model (by decide : 2 ≤ 2) hn hl (by simpa using hu)
    (le_refl (limit n 2))
  have hs : A.image (Hex.step^·) ⊆ layers Hex.step 1 (limit n 2) := by
    intro x hx
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
    exact mem_layers.mpr ⟨i,by have := hA.narrow i hi;omega,1,one_mem_roots (by decide),mul_one _⟩
  have h := Hex.make (by decide : 0 < 1) (by decide) hs
  rw [card_image_of_injective _ step_injective,hA.size] at h
  exact ⟨_,h,by rw [card_lines_affine,card_lines,←prod_card,lift_sums,
    card_image_of_injective _ step_injective,hA.target]⟩

theorem sample_field (K : IntermediateField ℚ ℝ)
    (hs : ∃ P, SampleSet P n ∧ (lines P).card = m) : FieldCount K n m := by
  obtain ⟨P,hp,hm⟩ := hs
  have h := hp.field K
  exact ⟨P,h.2.2.2.2,no_three_iff.mpr h.2.1,h.1,by rw [card_slopes,hm]⟩

theorem even_products (hk : 2 ≤ k) :
    layers Hex.step 2 (2*k-1) ⊆ insert (Hex.step^0)
      (insert (Hex.step^(2*k-2)) (products (layers Hex.step 2 k))) := by
  intro z hz
  obtain ⟨j,hj,u,hu,rfl⟩ := mem_layers.mp hz
  have hh : 0<2 := by decide
  have hc (a b : ℕ) (ha : a<k) (hb : b<k) (he : a+b=j) (hx : a≠b ∨ u≠1) :
      Hex.step^j * u ∈ products (layers Hex.step 2 k) := by
    rw [mem_products (layers_unit hh Hex.step_unit)]
    refine ⟨_,mem_layers.mpr ⟨a,ha,1,one_mem_roots hh,rfl⟩,
      _,mem_layers.mpr ⟨b,hb,u,hu,rfl⟩,?_,?_⟩
    · intro h
      have ⟨hi,hv⟩ := coord_inj (unit_ne Hex.step_unit) (Hex.distinct hh k) hh
        ha hb (one_mem_roots hh) hu h
      exact hx.elim (fun e => e hi) (fun e => e hv.symm)
    rw [mul_mul_mul_comm,one_mul,←pow_add,he]
  rw [mem_insert,mem_insert]
  by_cases he : j=0
  · by_cases hx : u=1
    · exact .inl (by rw [he,hx,mul_one])
    exact .inr (.inr (hc 0 0 (by omega) (by omega) (by omega) (.inr hx)))
  by_cases he' : j=2*k-2
  · by_cases hx : u=1
    · exact .inr (.inl (by rw [he',hx,mul_one]))
    exact .inr (.inr (hc (k-1) (k-1) (by omega) (by omega) (by omega) (.inr hx)))
  have hj' : j ∈ sums (range k) := by rw [interval hk,mem_Icc];omega
  obtain ⟨a,ha,b,hb,hne,hs⟩ := mem_sums.mp hj'
  exact .inr (.inr (hc a b (mem_range.mp ha) (mem_range.mp hb) hs (.inl hne)))

theorem integer_even (hn : 4 ≤ n) (he : Even n) (hm : m+4=2*n) :
    ∃ P, SampleSet P n ∧ (lines P).card = m := by
  obtain ⟨k,hk⟩ := he
  have h₀ : 2≤k := by omega
  have hs := Hex.make (k:=k) (by decide : 0<2) (by decide)
    (Subset.refl (layers Hex.step 2 k))
  rw [Hex.size k (by decide),show k*2=n by omega] at hs
  have hu := Hex.short_count (by decide : 0<2) (by decide) h₀
  have hl := (card_le_card (even_products h₀)).trans
    ((card_insert_le ..).trans (Nat.succ_le_succ (card_insert_le ..)))
  rw [Hex.size _ (by decide),prod_card,←card_lines] at hl
  exact ⟨_,hs,by rw [card_lines_affine];omega⟩

end Directions.BandGap.Lift.Drop
