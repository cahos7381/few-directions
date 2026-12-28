module

public import Directions.NearMinimum.CentralRowsTwice

/-!
# An extra central point cannot fit at the limiting integer budget
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace CompleteViews

open Views Views.Spread Observers LinearBound CompleteViews Corners
open scoped Classical

variable {P A B X Y S E U W : Finset ℂ} {a b : Tri} {x y z p q u v : ℂ}
    {I J M : Finset ℕ} {T : ℕ → Tri} {i j n m r D H L N Q C k t s d g l : ℕ}
    {f : ℂ → Prop} {F : PlaneMap} {e e' : ℕ × ℂ}
    {R R' : Finset Color}

variable {G : Type*} [CommGroup G] {α β γ δ : G}

def ceilingLoss (D : ℕ) := 8*D+4+6*D+(2*(8*D+4+3))*(6*D)

namespace Focus
variable (F₀ : Focus P X I T D Q)
include F₀

theorem obstruction (hD : 0<D) (hn : 8+6*D ≤ P.card) (hr : (D-1)*P.card ≤ I.card)
    (c : Chart X G) :
    (contained I T X).card ≤ ceilingLoss D := by
  obtain ⟨b,_,hb⟩ := F₀.common hD hn hr c
  have hv := F₀.cfg.vertex (show 6≤P.card by omega) F₀.colors_le
  by_contra! hh
  unfold ceilingLoss at hh
  obtain ⟨J,hj,hs,hf⟩ := F₀.visible c b 0 F₀.center
  obtain ⟨i,hi⟩ := card_pos.mp (show 0<J.card by have := hv 0;omega)
  have hz : (T i).a ∈ X := (mem_filter.mp (hj hi)).2 (by simp [Tri.pts])
  obtain ⟨y,hy,he⟩ := (hf i hi).2
  have he' := (c.radial hz).symm.trans he
  obtain ⟨M,hm,hl,hw⟩ := F₀.visible c b y (F₀.sub hy)
  have hx (j) (h : j ∈ M) : (T j).a ∈ X := (mem_filter.mp (hm h)).2 (by simp [Tri.pts])
  have ht : (CompleteViews.roots M T).card ≤ 2*(lost c b (T i).a).card := by
    apply c.twice hz he'
    · exact image_subset_iff.mpr hx
    intro u hu
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hu
    obtain ⟨hp,hp'⟩ := hw j hj
    obtain ⟨w,hw,he⟩ := hp'
    exact ⟨w,hw,(c.chord (hx j hj) hy (Tri.outside hp).1).symm.trans he⟩
  have hu := F₀.cfg.root_bound (by omega) F₀.colors_le (hm.trans (filter_subset ..))
  have hg := F₀.loss c b (hj hi)
  have hq := Nat.mul_le_mul_right (6*D) (show (CompleteViews.roots M T).card ≤
    2*(8*D+4+3) by omega)
  have := hv y
  omega

theorem center_excluded (hD : 0<D) (hn : 8+6*D+Q*ceilingLoss D < P.card)
    (hr : (D-1)*P.card ≤ I.card) : False := by
  have ht : ¬ (contained I T X).card ≤ ceilingLoss D := by
    intro h
    have := F₀.many.trans (Nat.mul_le_mul_left _ h)
    omega
  rcases F₀.chart with h|h <;> exact ht (F₀.obstruction hD (by omega) hr h.some)

end Focus

end CompleteViews

end Directions
