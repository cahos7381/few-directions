module

public import Directions.Conic.SpinEnds

/-!
# Which difference classes can pass the two successive reflections
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace Turn

open scoped Classical Pointwise
open Wiring
variable {G : Type*} [CommGroup G] [DecidableEq G] {A E : Finset G} {s t v x y : G}

structure Track (A : Finset G) (s t : G) : Prop where
  step : ∀ {v}, v∈A/A → v/(t/s)∈A/A
  side : ∀ {v}, s≠t → v∈A/A → s*v∈restricted A ∨ t/v∈restricted A

theorem Track.sweep (h : Track A s t) (hf : Drift A s t) {R : G → Prop}
    (h₁ : R 1) (hd : ∀ v, R v → R (t/s*v)) : ∀ v∈A/A, R v := by
  obtain ⟨f,hf⟩ := hf
  intro y hy
  by_contra hn
  let C := (A/A).filter fun v => ¬R v
  obtain ⟨v,hv,hm⟩ := C.exists_max_image f ⟨y,mem_filter.mpr ⟨hy,hn⟩⟩
  obtain ⟨hv,he⟩ := mem_filter.mp hv
  have hi : v/(t/s)∈C := by
    refine mem_filter.mpr ⟨h.step hv,fun hh => he ?_⟩
    simpa using hd _ hh
  have h₂ : v≠1 := by intro e;apply he;rwa [e]
  have h₃ : v≠t/s := by intro e;apply (mem_filter.mp hi).2;rwa [e,div_self']
  exact (hf v hv h₂ h₃).not_ge (hm _ hi)

theorem Track.forward (h : Track A s t) (hv : v∈A/A) : t/s*v∈A/A := by
  have hi {z : G} (hz : z∈A/A) : z⁻¹∈A/A := by
    obtain ⟨x,hx,y,hy,rfl⟩ := mem_div.mp hz
    rw [inv_div]
    exact div_mem_div hy hx
  have hh := hi (h.step (hi hv))
  rwa [div_eq_mul_inv v⁻¹,mul_inv_rev,inv_inv,inv_inv] at hh

theorem Track.group (h : Track A s t) (ha : 1∈A) (hf : Drift A s t) :
    IsFiniteSubgroup (A/A) := by
  refine ⟨by simpa using (div_mem_div ha ha),?_,?_⟩
  · intro x y hx hy
    apply h.sweep hf (R:=fun v => v*y∈A/A) (by simpa) _ x hx
    intro w hw
    rw [mul_assoc]
    exact h.forward hw
  intro v hv
  obtain ⟨x,hx,y,hy,rfl⟩ := mem_div.mp hv
  rw [inv_div]
  exact div_mem_div hy hx

theorem Track.turn (h : Track A s t) (ha : 1∈A) (hf : Drift A s t) (hn : 3≤A.card) :
    t/s*(t/s)≠1 := by
  intro he
  have hh := he
  have hx := h.sweep hf (R:=fun v => v∈({1,t/s} : Finset G)) (by simp) (by
    intro v hv
    simp only [mem_insert,mem_singleton] at hv
    rcases hv with rfl|rfl <;> simp [hh])
  have hu : A ⊆ ({1,t/s} : Finset G) :=
    fun v hv => hx _ (by simpa using div_mem_div hv ha)
  have := (card_le_card hu).trans (card_insert_le ..)
  rw [card_singleton] at this
  omega

end Turn

end Directions
