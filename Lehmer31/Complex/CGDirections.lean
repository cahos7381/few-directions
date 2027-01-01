/-
Few Directions Project. Apache-2.0.
-/
module

public import Lehmer31.Complex.CGPlane

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.Critical

namespace ComplexGap

/-! A family of transversal slopes induces approximate symmetries on the baseline. -/

variable {T : Finset Point} {A : Finset ℂ} {p z : Point}

theorem horizontal_mem (T : Finset Point) (ha : 2≤A.card) :
    none ∈ directions (scene A T) := by
  obtain ⟨x,hx,y,hy,hn⟩ := one_lt_card.mp ha
  refine mem_image.mpr ⟨((x,0),(y,0)),mem_offDiag.mpr ⟨mem_union_left _
    (mem_image_of_mem _ hx),mem_union_left _ (mem_image_of_mem _ hy),?_⟩,?_⟩
  · exact fun he => hn (Prod.mk.inj he).1
  simp [slope]

def label (p : Point) (x : ℂ) := some ((x-p.1)/p.2)

theorem label_injective (hp : p.2 ≠ 0) : Function.Injective (label p) :=
  fun _ _ h => sub_left_inj.mp ((div_left_inj₀ hp).mp (Option.some.inj h))

theorem transversal_mem (hp : p.2≠0) (hz : z∈T) (hn : z.2≠0) {x : ℂ} (hx : x∈A) :
    label p (act (chart p z) x) ∈ (directions (scene A T)).erase none := by
  refine mem_erase.mpr ⟨by simp [label],mem_image.mpr
    ⟨(z,(x,0)),mem_offDiag.mpr ⟨mem_union_right _ hz,mem_union_left _
    (mem_image_of_mem _ hx),fun he => hn (congrArg Prod.snd he)⟩,?_⟩⟩
  simp only [slope,hn,ite_false,sub_zero,label,act,chart,Option.some.injEq]
  field_simp
  ring

theorem transversal_near (ha : 2≤A.card) (h : ∀ z∈T,z.2≠0) (hp : p∈T) (hz : z∈T) :
    Near A (excess A T) (act (chart p z)) := by
  have hn := h p hp
  have hm := h z hz
  let D := (directions (scene A T)).erase none
  have hs : A.image (label p) ⊆ D := by
    intro t ht
    obtain ⟨x,hx,rfl⟩ := mem_image.mp ht
    have hu := transversal_mem hn hp hn hx
    simpa only [act,chart,div_self hn,one_mul,mul_one,sub_self,add_zero] using hu
  have hi := label_injective hn
  let f := act (chart p z)
  have hu : (A.image f \ A).image (label p) ⊆ D \ A.image (label p) := by
    intro t ht
    obtain ⟨x,hx,rfl⟩ := mem_image.mp ht
    obtain ⟨hx,hx'⟩ := mem_sdiff.mp hx
    refine mem_sdiff.mpr ⟨?_,fun hh => ?_⟩
    · obtain ⟨y,hy,rfl⟩ := mem_image.mp hx
      exact transversal_mem hn hz hm hy
    obtain ⟨y,hy,he⟩ := mem_image.mp hh
    exact hx' (hi he ▸ hy)
  refine ⟨fun _ _ he => mul_left_cancel₀ (div_ne_zero hn hm) (add_right_cancel he),?_⟩
  have hv := card_le_card hu
  rw [card_image_of_injective _ hi,card_sdiff_of_subset hs,card_image_of_injective _ hi] at hv
  unfold D at hv
  rw [card_erase_of_mem (horizontal_mem T ha),Nat.sub_sub,add_comm 1,Nat.sub_add_eq] at hv
  exact hv

end ComplexGap

end Directions.Critical
