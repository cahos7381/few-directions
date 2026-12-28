module

public import Directions.NearMinimum.LowRowsOutput

/-!
# One profile on a conic in unit coordinates
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace CompleteViews.Floor

open scoped Classical Pointwise ComplexConjugate
open Views Views.Spread Observers LinearBound Corners Board
variable {P : Finset ℂ} {J : Finset ℕ} {T : ℕ → Tri} {n m k t d j l r s : ℕ}
    {X Y A V W R U B Q : Finset ℂˣ} {x y z a b c u v w : ℂˣ}

structure Charted (X A V W : Finset ℂˣ) : Prop where
  un : ∀ x∈X, ‖(x:ℂ)‖=1
  starts : A⊆X
  some : A.Nonempty
  three : V.card=3
  valid : ∀ a∈A, ∀ v∈V, v*a∈X
  read : ∀ z, z∈W ↔ ∃ a∈A, ∃ x∈X, x/a∉V ∧ a*x=z

theorem extract (cfg : Config P J T) (hh : OnConic P) (hn : 6<P.card)
    (hr : J.Nonempty) (hc : (data P J T).card ≤ P.card) :
    ∃ X A V W, Charted X A V W ∧ X.card=P.card ∧ A.card=J.card ∧
      W.card=(data P J T).card := by
  obtain ⟨i,hi⟩ := hr
  obtain ⟨F,f,hf,hx⟩ := standard_form cfg.gen (by omega) hh
  have hp := card_image_of_injective P F.injective
  have ht : (colors (P.image F) J (transform F T)).card ≤ (P.image F).card := by
    rwa [color_move,hp,←size]
  have hn' : 6 < (P.image F).card := by rwa [hp]
  obtain ⟨C,hu⟩ := unit_frame (P:=P.image F) hf (by
    intro x hs
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hs
    exact hx _ hy)
  obtain ⟨A,V,W,ha,hm,hv,hw,hl,he⟩ := single_read (cfg.move F) C hi hn' ht
  rw [color_move,←size] at hw
  refine ⟨points C,A,V,W,⟨?_,ha,?_,hv,hl,he⟩,(points_size C).trans hp,hm,hw⟩
  · intro x h
    obtain ⟨y,hy,rfl⟩ := (point_mem C _).mp h
    exact hu _ hy
  rw [←card_pos,hm]
  exact card_pos.mpr ⟨i,hi⟩

namespace Charted
variable (h : Charted X A V W)
include h

theorem unit_start (ha : a∈A) : ‖(a:ℂ)‖=1 := h.un a (h.starts ha)

theorem unit_vertex (hv : v∈V) : ‖(v:ℂ)‖=1 := by
  obtain ⟨a,ha⟩ := h.some
  simpa [norm_mul,h.unit_start ha] using h.un _ (h.valid a ha v hv)

theorem unit_result (hw : w∈W) : ‖(w:ℂ)‖=1 := by
  obtain ⟨a,ha,x,hx,_,rfl⟩ := (h.read w).mp hw
  simp [h.unit_start ha,h.un x hx]

end Charted

end CompleteViews.Floor

end Directions
