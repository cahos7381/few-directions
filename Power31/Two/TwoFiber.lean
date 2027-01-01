/-
Few Directions Project. Apache-2.0.
-/
module

public import Power31.Localization.ShadeRows
public import Frontier.Windows.PacketNeighbors

/-!
# A bounded ratio list on the marked targets of an energy fiber
-/

@[expose] public section
noncomputable section
open Finset
open scoped Classical

namespace Directions.BandGap.Lift.Shelves

open Wiring Wiring.Sectors Rank.Projection Angles Observers CapMarks
open _root_.Directions.BandGap.Lift.Duo
variable {Q T X Y A A₁ A₂ : Finset ℂ} {r : ℤ} {J F m l w : ℕ}
variable {P U V : Finset ℂ} {C H R L M B S K D q n i j t t₁ t₂ a b k : ℕ}
  {x y z u v : ℂ} {up : Bool} {e : ℂ × ℂ} {E : Finset (ℂ × ℂ)}


variable {d p : ℂ}

def ratioList (M : ℕ) :=
  let I := Icc (-(M:ℤ)) M
  ((I ×ˢ I).image fun z => (z.2:ℝ)/(z.1:ℝ)).filter fun a => a ≠ 0 ∧ a ≠ 1

def SixRatio (X : Finset ℂ) (M : ℕ) : Prop :=
  ∃ U ⊆ X, 6 ≤ U.card ∧ Collinear ℝ (U : Set ℂ) ∧
    ∃ x ∈ U, ∃ u ∈ U, x ≠ u ∧ ∃ α ∈ ratioList M, x+α • (u-x) ∈ X

theorem six_line (hu : U ⊆ X) (hn : 6 ≤ U.card) (hx : x ∈ U)
    (hh : ∀ y ∈ U, ∃ i : ℤ, i.natAbs ≤ M ∧ y = x+i • d) : SixRatio X M := by
  have hl : Collinear ℝ (U : Set ℂ) := by
    apply (collinear_iff_exists_forall_eq_smul_vadd _).mpr
    refine ⟨x,d,?_⟩
    intro y hy
    obtain ⟨i,_,he⟩ := hh y hy
    exact ⟨i,by rw [Int.cast_smul_eq_zsmul,vadd_eq_add,add_comm];exact he⟩
  have he : 1 < (U.erase x).card := by have := card_erase_add_one hx;omega
  obtain ⟨u,h₁,v,h₂,hne⟩ := one_lt_card.mp he
  obtain ⟨h₁,hu'⟩ := mem_erase.mp h₁
  obtain ⟨h₂,hv⟩ := mem_erase.mp h₂
  obtain ⟨i,hi,hi'⟩ := hh u hu'
  obtain ⟨j,hj,hj'⟩ := hh v hv
  have hi₀ : (i:ℝ) ≠ 0 := by
    have : i ≠ 0 := by rintro rfl;simp only [zero_smul,add_zero] at hi';contradiction
    exact_mod_cast this
  have h₀ : x+((j:ℝ)/i) • (u-x) = v := by
    rw [hi',add_sub_cancel_left,←Int.cast_smul_eq_zsmul ℝ,smul_smul,div_mul_cancel₀ _ hi₀,
      Int.cast_smul_eq_zsmul]
    exact hj'.symm
  have hh₀ : (j:ℝ)/i ≠ 0 := fun ht => h₂ (by rw [ht,zero_smul,add_zero] at h₀;exact h₀.symm)
  have hh₁ : (j:ℝ)/i ≠ 1 := fun ht => hne (by rw [ht,one_smul,add_sub_cancel] at h₀;exact h₀)
  refine ⟨U,hu,hn,hl,x,hx,u,hu',h₁.symm,(j:ℝ)/i,?_,h₀.symm ▸ hu hv⟩
  exact mem_filter.mpr ⟨mem_image.mpr ⟨(i,j),mem_product.mpr
    ⟨mem_Icc.mpr ⟨by omega,by omega⟩,mem_Icc.mpr ⟨by omega,by omega⟩⟩,rfl⟩,hh₀,hh₁⟩

theorem transferred_packet (hs : E ⊆ Y ×ˢ X)
    (hA : A ⊆ Rich.parallel E p) (hd : d ≠ 0)
    (h : Rich.Packet A H 5 d x) : SixRatio X (H*6) := by
  obtain ⟨V,hv,hx,_,hn,hh⟩ := h.line hd
  let f := fun u : ℂ => u+p
  have hu : V.image f ⊆ X := by
    intro z hz
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hz
    exact (mem_product.mp (hs (Rich.mem_parallel.mp (hA (hv hy))))).2
  apply six_line (d:=d) hu _ (mem_image_of_mem _ hx)
  · intro z hz
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hz
    obtain ⟨i,hi,rfl⟩ := hh _ hy
    exact ⟨i,hi,by unfold f;abel⟩
  rw [card_image_of_injective _ (add_left_injective _)]
  exact hn

theorem fiber_ratio (hs : E ⊆ Y ×ˢ X) (hA : A ⊆ Rich.parallel E d)
    (hn : Rich.minimumSize C 5 < A.card) (he : A.card^3 ≤ C*Dilations.additive A) :
    SixRatio X (Rich.width C*6) := by
  obtain ⟨p,hp,h⟩ := Rich.energy_packets hn he
  have hu : 0 < (Rich.centersOf A (Rich.width C) 5 p).card := by
    by_contra! h'
    rw [Nat.eq_zero_of_le_zero h',mul_zero] at h
    omega
  obtain ⟨x,hx⟩ := card_pos.mp hu
  exact transferred_packet hs hA hp (mem_filter.mp hx).2

end Directions.BandGap.Lift.Shelves
