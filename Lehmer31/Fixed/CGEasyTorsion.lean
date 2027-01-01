/-
Few Directions Project. Apache-2.0.
-/
module

public import Lehmer31.Fixed.CGEasyBudget

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.Critical

/-! A finite union of rotated translation boxes. -/

namespace ComplexGap

namespace Easy

open Polynomial

variable {S : Finset (ℂ × ℂ)} {U B : Finset ℂ} {z : ℂ × ℂ}

theorem rotations (h : ∀ z∈S, ∃ m : ℕ, 0<m ∧ z.1^m = 1) :
    ∃ U : Finset ℂ, 1∈U ∧ (∀ u∈U, u≠0) ∧ ∀ z∈S, ∀ u∈U, z.1*u∈U := by
  have hu : ∀ z : ℂ × ℂ, ∃ m : ℕ, 0<m ∧ (z∈S → z.1^m=1) := by
    intro z
    by_cases hz : z∈S
    · obtain ⟨m,hm,he⟩ := h z hz
      exact ⟨m,hm,fun _ => he⟩
    exact ⟨1,by decide,fun h => (hz h).elim⟩
  choose m hm he using hu
  let M := ∏ z∈S, m z
  have hp : 0<M := prod_pos fun z _ => hm z
  refine ⟨nthRootsFinset M (1:ℂ),(mem_nthRootsFinset hp _).mpr (one_pow M),?_,?_⟩
  · intro u hu he
    have hx := (mem_nthRootsFinset hp _).mp hu
    rw [he,zero_pow hp.ne'] at hx
    exact zero_ne_one hx
  intro z hz u hu
  have ha : z.1^M = 1 := by
    obtain ⟨t,ht⟩ := dvd_prod_of_mem m hz
    unfold M
    rw [ht,pow_mul,he z hz,one_pow]
  exact (mem_nthRootsFinset hp _).mpr (by
    rw [mul_pow,ha,(mem_nthRootsFinset hp _).mp hu,one_mul])

def translated (p : (ℂ × ℂ) × ℂ) (x : ℂ) := x + p.1.2 / (p.1.1 * p.2)

theorem translated_commute (p q : (ℂ × ℂ) × ℂ) :
    Function.Commute (translated p) (translated q) := by
  intro x
  unfold translated
  rw [add_right_comm]

def rotate (U B : Finset ℂ) := U.biUnion fun u => B.image (u * ·)

theorem rotate_subset (h : 1∈U) (B : Finset ℂ) : B ⊆ rotate U B := by
  intro x hx
  exact mem_biUnion.mpr ⟨1,h,mem_image.mpr ⟨x,hx,one_mul x⟩⟩

theorem rotate_card (U B : Finset ℂ) : (rotate U B).card ≤ U.card*B.card :=
  card_biUnion_le_card_mul _ _ _ (fun _ _ => card_image_le)

theorem rotate_boundary {n : ℕ} (hu : 1∈U) (hn : ∀ u∈U, u≠0)
    (hz : ∀ u∈U, z.1*u∈U)
    (hb : ∀ u∈U, n*(B.image (translated (z,u)) \ B).card ≤ B.card) :
    n*((rotate U B).image (act z) \ rotate U B).card ≤ U.card * (rotate U B).card := by
  let D (u : ℂ) := (B.image (translated (z,u)) \ B).image ((z.1*u) * ·)
  have hs : (rotate U B).image (act z) \ rotate U B ⊆ U.biUnion D := by
    intro x hx
    obtain ⟨hx,hm⟩ := mem_sdiff.mp hx
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hx
    obtain ⟨u,hu,hy⟩ := mem_biUnion.mp hy
    obtain ⟨b,hb,rfl⟩ := mem_image.mp hy
    have hv := hz u hu
    have he : (z.1*u) * translated (z,u) b = act z (u*b) := by
      simp only [translated,act,mul_add,mul_div_cancel₀ _ (hn _ hv),mul_assoc]
    have hmiss : translated (z,u) b ∉ B := fun h =>
      hm (mem_biUnion.mpr ⟨z.1*u,hv,mem_image.mpr ⟨_,h,he⟩⟩)
    exact mem_biUnion.mpr ⟨u,hu,mem_image.mpr
      ⟨_,mem_sdiff.mpr ⟨mem_image_of_mem _ hb,hmiss⟩,he⟩⟩
  calc
    _ ≤ n * ∑ u∈U,(D u).card :=
      Nat.mul_le_mul_left _ ((card_le_card hs).trans card_biUnion_le)
    _ = ∑ u∈U,n*(D u).card := by rw [mul_sum]
    _ ≤ ∑ _u∈U,B.card := sum_le_sum fun u h =>
      (Nat.mul_le_mul_left _ card_image_le).trans (hb u h)
    _ = U.card * B.card := by rw [sum_const,smul_eq_mul]
    _ ≤ _ := Nat.mul_le_mul_left _ (card_le_card (rotate_subset hu _))

theorem torsion (h : ∀ z∈S, ∃ m : ℕ, 0<m ∧ z.1^m=1) : Witness S := by
  obtain ⟨U,hu,hn,hz⟩ := rotations h
  let T := S ×ˢ U
  apply finish (d:=U.card) (p:=T.card+1)
  intro n hn'
  obtain ⟨B,h₀,h₁,hl,hc,hb⟩ :=
    box translated T hn' (fun p _ q _ => translated_commute p q)
  have hs := rotate_subset hu B
  exact ⟨rotate U B,hs h₀,hs h₁,hl.trans (card_le_card hs),
    (rotate_card U B).trans (Nat.mul_le_mul_left _ hc),
    fun z h => rotate_boundary hu hn (hz z h) (fun u g => hb (z,u) (mem_product.mpr ⟨h,g⟩))⟩

end Easy

end ComplexGap

end Directions.Critical
