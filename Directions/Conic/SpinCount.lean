module

public import Directions.Conic.SpinThird

/-!
# The order of the orbit in the presence of two reflections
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

theorem DensePair.count (h : DensePair A s t) (hc : SquareBound G)
    (hk : (restricted A).card+5≤2*A.card) (hn : 4≤A.card) :
    (A/A).card≤(restricted A).card := by
  by_cases hs : (defect A s).card≤1
  · exact card_le_card_of_injOn (fun v => s*v) (fun _ hv => third hc hs hk hn hv)
      (mul_right_injective s).injOn
  have ht : (restricted A).card+(defect A t).card+4<2*A.card := by
    unfold DensePair at h;omega
  exact card_le_card_of_injOn (fun v => t*v) (fun _ hv => full ht hc hv)
    (mul_right_injective t).injOn

theorem DensePair.cover (h : DensePair A s t) (ha : 1∈A) (hd : Drift A s t)
    (hs : (defect A s).card=0) (ht : (defect A t).card=0) :
    A/A⊆A := by
  obtain ⟨f,hf⟩ := hd
  intro y hy
  by_contra hn
  let C := (A/A) \ A
  obtain ⟨v,hv,hm⟩ := C.exists_max_image f ⟨y,mem_sdiff.mpr ⟨hy,hn⟩⟩
  obtain ⟨hv,he⟩ := mem_sdiff.mp hv
  have hi : v/(t/s)∈C := by
    apply mem_sdiff.mpr
    refine ⟨h.step hv,fun hh => he ?_⟩
    have hz := outside hh (show v/(t/s)∉defect A s by rw [card_eq_zero.mp hs];simp)
    have hr := outside hz (show s/(v/(t/s))∉defect A t by rw [card_eq_zero.mp ht];simp)
    rw [show t/(s/(v/(t/s)))=v by
      rw [div_div_eq_mul_div,div_div_eq_mul_div,mul_div_cancel,mul_div_cancel_right]] at hr
    exact hr
  have h₁ : v≠1 := by intro e;apply he;rwa [e]
  have h₂ : v≠t/s := by
    intro e
    apply (mem_sdiff.mp hi).2
    rwa [e,div_self']
  exact (hf v hv h₁ h₂).not_ge (hm _ hi)

end Turn

end Directions
