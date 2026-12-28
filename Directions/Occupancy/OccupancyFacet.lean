module

public import Directions.Occupancy.OccupancyAngular

/-!
# Exact contributions on the two exposed faces
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped Classical
namespace Directions
namespace Occupancy

variable {P V S : Finset ℂ} {a b c x y z u d : ℂ}

theorem le_cost (hx : x ∈ P) (hd : code (x-a) = d) (V : Finset ℂ) :
    weight V x a ≤ cost P V d a := by
  have h := single_le_sum (s:=P)
    (f:=fun z => if code (z-a) = d then weight V z a else 0)
    (fun _ _ => Nat.zero_le _) hx
  exact (ite_eq_left hd).symm.le.trans h

theorem collide (hu : u ≠ 0) (hx : x ≠ a) (he : det u x = det u a) :
    code (x-a)=code u := by
  apply Eq.symm
  rw [code_eq_iff_det hu (sub_ne_zero.mpr hx)]
  simp only [det,sub_im,sub_re] at he ⊢
  linarith

theorem face_card (hg : General P) (hs : V ⊆ P) (hv : V.Nonempty) (hu : u ≠ 0) :
    (topFace V u).card ≤ 2 := by
  obtain ⟨a,ha,h⟩ := exists_max_image V (det u) hv
  have hne : -u.im ≠ 0 ∨ u.re ≠ 0 := by
    by_contra! h
    exact hu (Complex.ext h.2 (neg_eq_zero.mp h.1))
  refine (hg.mono ((show topFace V u ⊆ V from filter_subset ..).trans hs)).line_card
    (c:=-det u a) hne ?_
  intro x hx
  obtain ⟨hx',hf⟩ := mem_top.mp hx
  have he := le_antisymm (h x hx') (hf a ha)
  unfold det at he ⊢
  linarith

theorem tied (hs : V ⊆ P) (hu : u ≠ 0) (ha : a ∈ topFace V u)
    (hn : 1 < (topFace V u).card) :
    loss P V (code u) a ≤ 1 := by
  obtain ⟨x,hx,hne⟩ : ∃ x∈topFace V u, x ≠ a := by
    by_contra! h
    exact hn.not_ge (card_le_one.mpr (fun x hx y hy => (h x hx).trans (h y hy).symm))
  obtain ⟨ha',hf⟩ := mem_top.mp ha
  obtain ⟨hx',hg⟩ := mem_top.mp hx
  have hd := collide hu hne (le_antisymm (hf x hx') (hg a ha'))
  have h := le_cost (hs hx') hd V
  rw [weight,ite_eq_right hne,ite_eq_left (top_line ha' hne hu hd hf),ite_eq_left hx'] at h
  unfold loss
  omega

theorem face_loss_eq (hg : General P) (hs : V ⊆ P) (hv : V.Nonempty) (hu : u ≠ 0) :
    ∑ a ∈ topFace V u, loss P V (code u) a = 2 := by
  refine le_antisymm ?_ (top_loss hg hs hv hu)
  by_cases hn : 1 < (topFace V u).card
  · have h := sum_le_card_nsmul (topFace V u) (loss P V (code u)) 1
      (fun _ ha => tied hs hu ha hn)
    rw [smul_eq_mul,mul_one] at h
    exact h.trans (face_card hg hs hv hu)
  have h := sum_le_card_nsmul (topFace V u) (loss P V (code u)) 2
    (fun _ _ => Nat.sub_le ..)
  rw [smul_eq_mul] at h
  exact h.trans (by omega)

end Occupancy
end Directions
