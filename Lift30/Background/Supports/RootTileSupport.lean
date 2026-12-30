module

public import Lift30.Background.Supports.RootTileShell

/-!
# Nonzero roots have unique unordered pairs of endpoints
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace Shell

open scoped Classical Pointwise
open Pressure Pressure.Cover
open Multiplicative
variable {r : ℕ}
variable {v : Grid r} {z x y : Multiplicative (Grid r)} {t u : Label r}
theorem sign_inj : Function.Injective sign := by
  intro b c h
  cases b <;> cases c <;> first | rfl | contradiction

theorem tip_identify {a b : Label r} (htu : t.1≠u.1) (hab : a.1≠b.1)
    (he : tip t*tip u=tip a*tip b) : t=a ∨ t=b := by
  have hv : unitVec t.1 t.2+unitVec u.1 u.2=unitVec a.1 a.2+unitVec b.1 b.2 :=
    congrArg toAdd he
  have hh := congrFun hv t.1
  simp only [Pi.add_apply,unitVec,Pi.single_eq_same,Pi.single_eq_of_ne htu,add_zero] at hh
  by_cases ht : t.1=a.1
  · have hb : t.1≠b.1 := ht.symm ▸ hab
    rw [Pi.single_eq_of_ne hb,add_zero,Pi.single_apply,ite_eq_left ht] at hh
    exact Or.inl (Prod.ext ht (sign_inj hh))
  rw [Pi.single_eq_of_ne ht,zero_add] at hh
  by_cases h : t.1=b.1
  · rw [Pi.single_apply,ite_eq_left h] at hh
    exact Or.inr (Prod.ext h (sign_inj hh))
  rw [Pi.single_eq_of_ne h] at hh
  exact (sign_ne _ hh).elim

theorem endpoint_choice (hx : x∈endpoints (tips r) z) (hn : z≠1)
    (hu : t.1≠u.1) (hz : tip t*tip u=z) : x=tip t ∨ x=tip u := by
  obtain ⟨ha,he⟩ := mate_mem.mp hx
  obtain ⟨hx,hy⟩ := paired_mem.mp ha
  have hv : x≠z/x := by
    intro h
    exact he ((congrArg (x*·) h).trans (mul_div_cancel ..))
  obtain ⟨a,-,h₁⟩ := mem_image.mp hx
  obtain ⟨b,-,h₂⟩ := mem_image.mp hy
  have hm : tip a*tip b=z := by rw [h₁,h₂,mul_div_cancel]
  have h₃ := index_ne (show tip a≠tip b by rwa [h₁,h₂]) (show tip a*tip b≠1 by rwa [hm])
  rw [←h₁]
  rcases tip_identify h₃ hu (hm.trans hz.symm) with rfl|rfl <;> simp

theorem unique_root (hn : z≠1) : excess (tips r) z=0 := by
  by_cases hz : z∈restricted (tips r)
  · obtain ⟨a,ha,b,hb,hh,he⟩ := mem_restricted.mp hz
    obtain ⟨u,-,rfl⟩ := mem_image.mp ha
    obtain ⟨v,-,rfl⟩ := mem_image.mp hb
    have hi := index_ne hh (show tip u*tip v≠1 by rwa [he])
    have hs : endpoints (tips r) z⊆{tip u,tip v} := by
      intro y hy
      rw [mem_insert,mem_singleton]
      exact endpoint_choice hy hn hi he
    exact Nat.sub_eq_zero_of_le ((card_le_card hs).trans card_le_two)
  rw [excess,Pressure.empty hz,card_empty]

theorem all_endpoints (r : ℕ) : endpoints (tips r) 1=tips r := by
  apply Subset.antisymm (filter_subset ..)
  intro x hx
  obtain ⟨⟨i,b⟩,-,rfl⟩ := mem_image.mp hx
  have hi : (tip (i,b))⁻¹∈tips r := by rw [←tip_neg];exact tip_mem _
  have h := endpoint (tip_mem _) hi (tip_ninv _)
  rwa [mul_inv_cancel] at h

theorem tips_budget (hn : 0<r) :
    2*(restricted (tips r)).card+2*(tips r).card=(tips r).card^2+2 := by
  have hv := excess_sum (tips r)
  rw [sum_eq_single_of_mem _ (restricted_subset _ (product_one hn)) (fun _ _ hh =>
    unique_root hh),excess,all_endpoints,tip_card] at hv
  have h := Pressure.Cover.budget (tips r)
  rw [tip_card] at h ⊢
  omega

theorem tile_size (hn : 0<r) : (tile r).card=1+2*r*(r-1) := by
  rw [tile,card_image_of_injective _ toAdd.injective]
  have hv := tips_budget hn
  rw [tip_card] at hv
  nlinarith [congrArg (·*r) (Nat.sub_add_cancel hn)]

end Shell

end Directions
