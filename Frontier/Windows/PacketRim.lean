/-
Few Directions Project. Apache-2.0.
-/
module

public import Frontier.Windows.PacketRows

/-!
# Bounding the border of a row-convex family
-/

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.BandGap.Lift.Rank.Wild

open MeasureTheory Topology Function Average

namespace Flow
variable {Ω : Type*}

namespace Bands

variable {α β : Type*}
theorem charge [DecidableEq β] {E : Finset α} (f : α → β) {C : Finset β} {m : ℕ}
    (hf : ∀ x ∈ E, f x ∈ C) (hh : ∀ b ∈ C, (E.filter fun x => f x=b).card ≤ m) :
    E.card ≤ m*C.card := by
  have h : E.image f ⊆ C := image_subset_iff.mpr hf
  exact (card_le_mul_card_image E m (fun _ hb => hh _ (h hb))).trans
    (Nat.mul_le_mul_left _ (card_le_card h))

def piece (U : Finset (ℤ × ℤ)) (y : ℤ) :=
  (U.filter fun p => p.2=y).image Prod.fst

def rim (v : ℤ → ℝ) (U : Finset (ℤ × ℤ)) (R : ℕ) :=
  U.filter fun p => ∃ x, v x = v p.1 ∧ (x-p.1).natAbs ≤ R ∧ (x,p.2) ∉ U

def Convex (v : ℤ → ℝ) (U : Finset (ℤ × ℤ)) :=
  ∀ ⦃x u z y : ℤ⦄, (x,y) ∈ U → (z,y) ∈ U → v u = v x → x ≤ u → u ≤ z → (u,y) ∈ U

variable {U : Finset (ℤ × ℤ)} {v : ℤ → ℝ} {R N : ℕ} {x y : ℤ}

theorem mem_piece : x ∈ piece U y ↔ (x,y) ∈ U := by
  constructor
  · intro h
    obtain ⟨⟨a,b⟩,h₀,rfl⟩ := mem_image.mp h
    obtain ⟨hh,h⟩ := mem_filter.mp h₀
    change b=y at h
    subst y
    exact hh
  exact fun h => mem_image.mpr ⟨_,mem_filter.mpr ⟨h,rfl⟩,rfl⟩

theorem rim_slice (h : Convex v U) (hv : ∀ x z y, (x,y) ∈ U → (z,y) ∈ U → v x=v z)
    (R : ℕ) (y : ℤ) :
    ((rim v U R).filter fun p => p.2=y).card ≤ 2*(2*R+1) := by
  let A := piece U y
  rcases A.eq_empty_or_nonempty with he|he
  · have hh : ((rim v U R).filter fun p => p.2=y) = ∅ := by
      apply eq_empty_of_forall_notMem
      rintro ⟨x,z⟩ hm
      obtain ⟨hm,hz⟩ := mem_filter.mp hm
      change z=y at hz
      subst z
      have hh : x ∈ A := mem_piece.mpr (mem_filter.mp hm).1
      rw [he] at hh
      exact notMem_empty _ hh
    simp [hh]
  let l := A.min' he
  let r := A.max' he
  let block (a : ℤ) := (Tail.axis R).image (fun k => (a+k,y))
  have hs : ((rim v U R).filter fun p => p.2=y) ⊆ block l ∪ block r := by
    rintro ⟨x,z⟩ hm
    obtain ⟨hm,hz⟩ := mem_filter.mp hm
    change z=y at hz
    subst z
    obtain ⟨hx,u,hu,hr,hn⟩ := mem_filter.mp hm
    change (u-x).natAbs ≤ R at hr
    have hx' : x ∈ A := mem_piece.mpr hx
    have hl : l ≤ x := min'_le A _ hx'
    have hh : x ≤ r := le_max' A _ hx'
    have h₁ : (l,y) ∈ U := mem_piece.mp (min'_mem A he)
    have h₂ : (r,y) ∈ U := mem_piece.mp (max'_mem A he)
    have hf : ¬(l ≤ u ∧ u ≤ r) :=
      fun h' => hn (h h₁ h₂ (hu.trans (hv x l y hx h₁)) h'.1 h'.2)
    by_cases hu' : u < l
    · exact mem_union_left _ (mem_image.mpr ⟨x-l,mem_Icc.mpr (by omega),by simp⟩)
    exact mem_union_right _ (mem_image.mpr ⟨x-r,mem_Icc.mpr (by omega),by simp⟩)
  have hk (a) : (block a).card ≤ 2*R+1 := card_image_le.trans (Tail.size_axis _).le
  rw [two_mul]
  exact ((card_le_card hs).trans (card_union_le ..)).trans (Nat.add_le_add (hk _) (hk _))

theorem rim_size (h : Convex v U) (hv : ∀ x z y, (x,y) ∈ U → (z,y) ∈ U → v x=v z)
    (hs : U ⊆ Tail.axis N ×ˢ Tail.axis N) (R : ℕ) :
    (rim v U R).card ≤ 2*(2*R+1)*(2*N+1) := by
  rw [←Tail.size_axis N]
  exact charge (E:=rim v U R) (m:=2*(2*R+1)) Prod.snd (fun _ h' => (mem_product.mp (hs (mem_filter.mp h').1)).2)
    (fun y _ => rim_slice h hv R y)

def leaks (v : ℤ → ℝ) (U : Finset (ℤ × ℤ)) (R : ℕ) :=
  U.filter fun p => ∃ x y, v x=v p.1 ∧ v y=v p.2 ∧
    (x-p.1).natAbs ≤ R ∧ (y-p.2).natAbs ≤ R ∧ (x,y) ∉ U

theorem leaks_size (h₁ : (rim v U R).card ≤ 2*(2*R+1)*(2*N+1))
    (h₂ : (rim v (U.image Prod.swap) R).card ≤ 2*(2*R+1)*(2*N+1)) :
    (leaks v U R).card ≤ (2*R+2)*(2*(2*R+1))*(2*N+1) := by
  let V := rim v (U.image Prod.swap) R
  let shift (w : (ℤ × ℤ) × ℤ) := (w.1.2+w.2,w.1.1)
  have hs : leaks v U R ⊆ rim v U R ∪ (V ×ˢ Tail.axis R).image shift := by
    rintro ⟨x,y⟩ h
    obtain ⟨h,a,b,ha,hb,hx,hy,hn⟩ := mem_filter.mp h
    by_cases hh : (a,y) ∈ U
    · apply mem_union_right
      refine mem_image.mpr ⟨((y,a),x-a),mem_product.mpr ⟨?_,mem_Icc.mpr ?_⟩,?_⟩
      · refine mem_filter.mpr ⟨mem_image_of_mem Prod.swap hh,b,hb,hy,?_⟩
        rintro h'
        obtain ⟨w,hw,he⟩ := mem_image.mp h'
        exact hn ((show w=(a,b) from Prod.swap_injective he) ▸ hw)
      · change (a-x).natAbs ≤ R at hx
        omega
      simp [shift]
    exact mem_union_left _ (mem_filter.mpr ⟨h,a,ha,hx,hh⟩)
  apply ((card_le_card hs).trans (card_union_le ..)).trans
  apply (Nat.add_le_add h₁ card_image_le).trans
  rw [card_product,Tail.size_axis]
  apply (Nat.add_le_add_left (Nat.mul_le_mul_right (2*R+1) h₂) _).trans
  exact le_of_eq (by ring)

end Bands

end Flow

end Directions.BandGap.Lift.Rank.Wild
