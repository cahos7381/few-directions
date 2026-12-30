module

public import Addenda.Configurations.SmallOrderSigns

/-!
# Canonical increasing codes for grids with distinct marked coordinates
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace Turn.SmallOrders

open scoped Classical Pointwise
open Wiring Turn Phase Shapes AngleGrid AngleRay AngleSieve Turn.Copy Turn.Ranging Turn.Frequency
variable {n m i j k l h N J M d b r : ℕ} {A B C : Finset ℕ} {P Q : Finset ℂ}
  {F : PlaneMap} {U V : ℂ → ℂ} {D : ℝ → ℝ}
  {ι κ : Type} {a : ι} {c : κ} {f g : ι → ℝ} {y : κ → ℝ}
  {z w : ι → ℤ} {v : κ → ℤ} {e : ι ≃ κ}
variable {p q : Fin n} {x : Fin n → ℝ} {u : Fin n → ℤ}

def natural (z : ι → ℤ) (i : ι) : ℕ := (z i).toNat

theorem valid (hf : AngleGrid.normalized a f) (hz : onGrid a f N z) (i : ι) :
    (natural z i:ℤ)=z i ∧ natural z i<N := by
  have hn : 0<(N:ℝ) := by exact_mod_cast hz.1
  obtain ⟨h₁,h₂⟩ := (hz.normal hf).2 i
  rw [fractions,div_lt_one hn] at h₂
  rw [fractions,le_div_iff₀ hn,zero_mul] at h₁
  have hp : 0≤z i := by exact_mod_cast h₁
  have hl : z i<N := by exact_mod_cast h₂
  unfold natural
  exact ⟨Int.toNat_of_nonneg hp,by omega⟩

theorem read_nat (hf : AngleGrid.normalized a f) (hz : onGrid a f N z) (i : ι) :
    fractions N z i=(natural z i:ℝ)/N := by
  rw [fractions,←Int.cast_natCast (natural z i),(valid hf hz i).1]

theorem natural_inj (hf : AngleGrid.normalized a f) (hi : Function.Injective f) (hz : onGrid a f N z) :
    Function.Injective (natural z) := by
  intro i j he
  apply hz.2.2.inj hi
  rw [read_nat hf hz,read_nat hf hz,he]

theorem numbered [Fintype ι] (hf : AngleGrid.normalized a f) (hi : Function.Injective f)
    (hz : onGrid a f N z) (hn : Fintype.card ι=n) :
    univ.image (natural z)∈indices n N := by
  refine mem_indices.mpr ⟨?_,?_,?_⟩
  · intro t ht
    obtain ⟨i,_,rfl⟩ := mem_image.mp ht
    exact mem_range.mpr (valid hf hz i).2
  · rw [card_image_of_injective _ (natural_inj hf hi hz),card_univ,hn]
  exact mem_image.mpr ⟨a,mem_univ _,by simp [natural,hz.2.1]⟩

variable [NeZero n]

theorem increasing (ha : A∈indices n N) (hu : onGrid 0 (frac n N A) M u) :
    StrictMono (natural u) := by
  intro i j hij
  have hh := mt (hu.2.2.order j i).mpr (frac_strict ha hij).not_ge
  rw [read_nat (frac_normal ha) hu,read_nat (frac_normal ha) hu,
    div_le_div_iff_of_pos_right (by exact_mod_cast hu.1),Nat.cast_le] at hh
  exact lt_of_not_ge hh

theorem canonical (ha : A∈indices n N) (hu : onGrid 0 (frac n N A) M u) :
    ∃ B∈indices n M,frac n M B=fractions M u := by
  let B := univ.image (natural u)
  have hb : B∈indices n M := numbered (frac_normal ha) (frac_strict ha).injective hu
    (Fintype.card_fin n)
  have he : natural u=pos n B := by
    rw [pos_eq hb]
    exact orderEmbOfFin_unique _ (fun i => mem_image_of_mem _ (mem_univ i)) (increasing ha hu)
  refine ⟨B,hb,?_⟩
  ext i
  rw [frac,read_nat (frac_normal ha) hu,he]

end Turn.SmallOrders

end Directions
