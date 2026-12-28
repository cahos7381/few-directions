module

public import Directions.Conic.SpinClose

/-!
# With at most one hole in each direction all diagonals occur
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace Turn

open scoped Classical Pointwise
open Wiring
variable {P Q V X : Finset ℂ} {A E : Finset ℂˣ} {s t v u : ℂˣ}
variable {x y z p q : ℂ} {a b c : ℝ} {i j k n m D W : ℕ} {F : PlaneMap}

open Phase
variable {r w d z₁ z₂ : ℂˣ}

theorem SmallHoles.complete (h : SmallHoles A s t) (ha : 1∈A) (hf : Drift A s t) :
    A*A=restricted A := by
  refine Subset.antisymm ?_ (restricted_subset _)
  intro z hz
  by_contra hn
  have hm : (missing A).Nonempty := ⟨z,mem_sdiff.mpr ⟨hz,hn⟩⟩
  have hc := h.four hm
  have he := card_le_card (owners_sub (X:=A))
  have hr := h.rims (h.track.turn ha hf (by omega)) hm
  have hu := card_le_card (h.close ha hf hr)
  have ht : owners A⊆ A ∩ A.image (-·) :=
    fun x hx => mem_inter.mpr ⟨owners_sub hx,mem_image.mpr ⟨_,owners_sub (h.twin hx),neg_neg x⟩⟩
  have hv := card_le_card ht
  have h₀ := card_union_add_card_inter A (A.image (-·))
  have hh := card_image_le (s:=A) (f:=(-·))
  have hg := h.track.group ha hf
  have hsub : A⊆A/A := fun v hv => by simpa using div_mem_div hv ha
  have h₁ : A*A⊆A/A := by
    intro w hw
    obtain ⟨a,ha,b,hb,rfl⟩ := mem_mul.mp hw
    exact hg.mul_mem (hsub ha) (hsub hb)
  have := (CompleteViews.Rates.circle_missing h.unit hm).2
  have := card_le_card h₁
  omega

theorem SmallHoles.order (h : SmallHoles A s t) (ha : 1∈A) (hf : Drift A s t) :
    (A/A).card+2<2*A.card := by
  have he := h.complete ha hf
  have hw : Wide A s t := by
    unfold Wide
    rw [he]
    have := h.fst
    have := h.snd
    have := h.size
    omega
  have hh := hw.order
  rw [he] at hh
  have := h.size
  omega

end Turn

end Directions
