module

public import Directions.NearMinimum.ObservationChart

/-!
# Many rows using few directions give a small set of records
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace Observers

open Corners Grid Views Views.Spread Dilations
open scoped Classical

variable {P S O X Y : Finset ℂ} {a b d : Tri} {p q x y u v z w : ℂ}
    {I J : Finset ℕ} {V U : ℕ → Finset ℂ} {T : ℕ → Tri}
    {i j n m N r c K L H h g B M : ℕ} {k : Key} {F : PlaneMap}
    {e f : ℕ × ℂ}
    {D : Finset ℝ} {Z : Finset Direction} {A b₀ H₀ : ℕ}
namespace Sample
variable (cfg : Sample P I T V)
include cfg

theorem blocks (hs : Stabbing I T P h) (hz : Uses I T V Z) (hl : 0<L) :
    ∃ U, Sample P I T U ∧ (∀ i, U i ⊆ V i) ∧
      mass I V ≤ mass I U + (1+Z.card/L)*(h*P.card) ∧
      (observations I T U).card ≤ Z.card*L^2 := by
  obtain ⟨F,hf⟩ := shear_separates P
  let D := Z.image (asSlope F)
  let T' := fun i => (T i).move F
  let U := fun i => (V i).filter fun p => (T' i).slopes (F p) ∈ closeSet D L
  have hu (i) : U i ⊆ V i := filter_subset _ _
  have ht : Sample P I T U := ⟨cfg.gen,cfg.triangles,cfg.unique,
    fun i hi => (hu i).trans (cfg.sub i hi),fun i hi _ hp => cfg.legal i hi _ (hu i hp)⟩
  have hd : D.card ≤ Z.card := card_image_le
  refine ⟨U,ht,hu,?_,?_⟩
  · have hc (i) (hi : i ∈ I) (p) (hp : p ∈ moved F V i) (x) (hx : x ∈ (T' i).pts) :
        slope p x ∈ D := by
      obtain ⟨y,hy,rfl⟩ := mem_image.mp hp
      rw [show T' i = (T i).move F from rfl,Tri.move_pts] at hx
      obtain ⟨x,hx',rfl⟩ := mem_image.mp hx
      exact mem_image.mpr ⟨_,hz i hi _ hy _ hx',
        asSlope_ray F (fun he => cfg.legal _ hi _ hy (he ▸ hx'))⟩
    have he : nearby D (moved F V) T' L = moved F U := by
      funext i
      ext y
      simp only [nearby,U,mem_filter,moved,mem_image]
      grind
    have hb := (cfg.move F).enough hf hl hc (hs.move F)
    rw [moved_mass,he,moved_mass,card_image_of_injective _ F.injective] at hb
    exact hb.trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ (Nat.add_le_add_left
      (Nat.div_le_div_right hd) _)) _)
  rw [ht.chart hf]
  have hmod : ∀ t ∈ D, rank D t % L ∈ range L :=
    fun _ _ => mem_range.mpr (Nat.mod_lt _ hl)
  have hc := Blocks.triples_upper (f := groupIndex D L) hmod
    (fun _ hx _ hy hb he => rank_recover hx hy hb he)
  rw [card_range] at hc
  apply le_trans _ (hc.trans (Nat.mul_le_mul_right _ hd))
  apply card_le_card
  intro k hk
  obtain ⟨e,he,rfl⟩ := mem_image.mp hk
  exact (mem_filter.mp (entry.mp he).2).2

end Sample

end Observers

end Directions
