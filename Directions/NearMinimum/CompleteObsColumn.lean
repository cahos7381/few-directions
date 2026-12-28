module

public import Directions.NearMinimum.CompleteObsIntersections

/-!
# Records as seen from one exceptional point
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace CompleteViews

open Views Views.Spread Observers LinearBound Third
open scoped Classical

variable {P A B X Y S E U W : Finset ℂ} {a b : Tri} {x y z p q u v : ℂ}
    {I J : Finset ℕ} {T : ℕ → Tri} {i j n m r D H L N Q C k t s d g : ℕ}
    {f : ℂ → Prop} {F : PlaneMap} {e e' : ℕ × ℂ}

def column (J : Finset ℕ) (T : ℕ → Tri) (p : ℂ) := J.image fun i => ink (T i) p
def base (X : Finset ℂ) (a : Tri) := (X \ a.pts).image (ink a)

theorem column_fst (X : Finset ℂ) (I : Finset ℕ) (T : ℕ → Tri) (p : ℂ) :
    (column (contained I T X) T p).image Prod.fst ⊆ X.image (fan p) := by
  intro w hw
  obtain ⟨w,hw₁,rfl⟩ := mem_image.mp hw
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hw₁
  exact mem_image_of_mem _ (show (T i).a ∈ X from (mem_filter.mp hi).2 (by simp [Tri.pts]))

theorem base_fst (ha : a.pts ⊆ X) : (base X a).image Prod.fst ⊆ codes X := by
  intro w hw
  obtain ⟨w,hw₁,rfl⟩ := mem_image.mp hw
  obtain ⟨p,hp,rfl⟩ := mem_image.mp hw₁
  obtain ⟨hp,hn⟩ := mem_sdiff.mp hp
  exact code_sub_mem (ha (show a.a ∈ a.pts by simp [Tri.pts])) hp (Tri.outside hn).1.symm

namespace Stage
variable (a₀ : Stage P X I T D Q)
include a₀

omit a₀ in
theorem away (hi : i ∈ contained I T X) (hp : p ∈ P \ X) : p ∉ (T i).pts :=
  fun he => (mem_sdiff.mp hp).2 ((mem_filter.mp hi).2 he)

theorem column_size (hp : p ∈ P \ X) :
    (column (contained I T X) T p).card = (contained I T X).card := by
  apply card_image_of_injOn
  intro i hi j hj
  exact a₀.cfg.fixed_observer (mem_filter.mp hi).1 (mem_filter.mp hj).1 (mem_sdiff.mp hp).1
    (away hi hp) (away hj hp)

omit a₀ in
theorem column_sub (hp : p ∈ P \ X) :
    column (contained I T X) T p ⊆ colors P I T := by
  intro w hw
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hw
  exact in_colors (mem_filter.mp hi).1 (mem_sdiff.mp hp).1 (away hi hp)

theorem base_sub (hi : i ∈ I) : base X (T i) ⊆ colors P I T := by
  intro w hw
  obtain ⟨p,hp,rfl⟩ := mem_image.mp hw
  obtain ⟨hp,hn⟩ := mem_sdiff.mp hp
  exact in_colors hi (a₀.sub hp) hn

theorem base_size (hi : i ∈ contained I T X) : X.card = (base X (T i)).card+3 := by
  obtain ⟨hi,ht⟩ := mem_filter.mp hi
  have he : Set.InjOn (ink (T i)) ↑(X \ (T i).pts) := by
    intro x hx y hy h
    obtain ⟨hx,h₁⟩ := mem_sdiff.mp hx
    obtain ⟨hy,h₂⟩ := mem_sdiff.mp hy
    exact rays_inj a₀.cfg.gen (a₀.cfg.proper i hi) (a₀.sub hx) (a₀.sub hy) h₁ h₂
      ((ink_eq h₁ h₂).mpr h)
  have hh := card_sdiff_add_card_eq_card ht
  rw [Tri.card (a₀.cfg.proper i hi)] at hh
  rw [base,card_image_of_injOn he,hh]

end Stage

end CompleteViews

end Directions
