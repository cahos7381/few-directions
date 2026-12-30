module

public import Addenda.Counting.SpectFamily

/-!
# A continuum of tangent axes avoids the finitely many extra conic directions
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace Trace

open Corners Trim LinearBound
open scoped Classical
open Cardinal

namespace Spectrum

variable {O P A B X : Finset ℂ} {D : Set (Finset ℂ)} {h n m k j d r : ℕ}
variable {p q u v x y z t w : ℂ}

open Moving Chord Filter

theorem along_tangent (hh : 40 < h) (hv : Even h) :
    ∃ s : Set ℝ, Cardinal.mk s = 𝔠 ∧ ∃ f : ℝ → ℂ, Set.InjOn f s ∧ ∀ r ∈ s,
      Hidden.Pair (Twin.config h (f r)) (roots h) (f r) h ∧
      (lines (Twin.config h (f r))).card = 2*h ∧ code (f r) ∉ roots h ∧
      extra (roots h) (code (f r)) = 0 := by
  let p := Twin.pole h 1
  have a : Focus (roots h) p 0 := regular_focus (by omega)
  obtain ⟨t,ht,_,_,_,ht',_⟩ := a.contacts
  obtain ⟨S,hS,hi,hb⟩ := a.motion ht ht' (R := fun _ => True) (Eventually.of_forall fun _ => trivial)
  have hn (r) (hr : r ∈ S) : closer p t r ≠ 0 := norm_pos_iff.mp
    (zero_lt_one.trans (hb _ hr).1.stays.1)
  have hx : Set.InjOn (fun r => code (closer p t r)) S := by
    intro r hr u hu he
    exact hi hr hu (axis_inj (a.unit _ ht) (hb _ hr).1.touch (hb _ hu).1.touch (hn _ hr) (hn _ hu) he)
  obtain ⟨U,hU,hc,he⟩ := excise hS hx ((axes (roots h)).image code)
  refine ⟨U,hc,closer p t,hi.mono hU,?_⟩
  intro r hr
  have b := (hb _ (hU hr)).1
  obtain ⟨hg,_,hd⟩ := twin_count (by omega) hv ht b
  have hq := good hh hv hg (hn _ (hU hr)) b.stays.1.ne'
  have hz := b.axis
  rw [old hq.pos hv hq.poly] at hz
  exact ⟨hq,hd,hz,by_contra fun hm => he _ hr (extra_iff.mp hm)⟩

theorem low_four (hh : 40 < h) (hv : Even h) :
    Cardinal.mk (classes (h+2) 4 (floorCount h)) = 𝔠 := by
  obtain ⟨S,hS,f,hi,hm⟩ := along_tangent hh hv
  refine many (h := h) (by omega) hS hi ?_
  intro r hr
  obtain ⟨a,hd,_,he⟩ := hm r hr
  exact valid a (by omega) (by rw [full a,he,add_zero])

end Spectrum

end Trace

end Directions
