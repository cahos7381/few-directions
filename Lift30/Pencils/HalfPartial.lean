/-
Few Directions Project. Apache-2.0.
-/
module

public import Lift30.Pencils.HalfMissingCubic

/-!
# The residual sixth-power identity for five samples
-/

@[expose] public section
noncomputable section
open Finset Complex
open scoped Classical
namespace Directions.BandGap.Lift

namespace HalfFan
namespace Residue
open _root_.Directions.Torsion Fu

variable {Γ : Type*} [LinearOrderedCommGroupWithZero Γ] {v : Valuation ℂ Γ}
    {m : ℕ} {ι : Type*} {T : Finset ι} {X Y : ι → ℂ} {i j k l r : ι}

namespace Frame
variable (h : Frame v T X Y m)
include h

theorem partial_signed (a : Block T Y m 1 i j k) (hl : l∈T) (hr : r∈T)
    (el : Y l^m= -1) (er : Y r^m= -1) :
    PartialSigned (red v (Y i)) (red v (Y j)) (red v (Y k)) (red v (Y l)) (red v (Y r)) := by
  have hp {u} (hu : u∈T) (he : Y u^m= -1) :
      Ratio (red v (Y i)) (red v (Y j)) (red v (Y k)) (red v (Y u))
        (red v (Y i)^2) (red v (Y j)^2) (red v (Y k)^2) (-red v (Y u)^2) := by
    rw [←h.positive a.hi a.ei,←h.positive a.hj a.ej,←h.positive a.hk a.ek,←h.negative hu he]
    exact h.ratio a.hi a.hj a.hk hu (by rintro rfl;rw [a.ei] at he;norm_num at he) a.hjk
  exact ⟨hp hl el,hp hr er⟩

theorem partial_sixth (hp : (halfClass T Y m 1).card=3) (hn : (halfClass T Y m (-1)).card=2) :
    ∃ i∈T, ∀ j∈T,red v (Y j)^6=red v (Y i)^6 := by
  obtain ⟨a,b,c,p,h₁⟩ := block_of_card hp
  obtain ⟨d,e,hde,h₂⟩ := card_eq_two.mp hn
  obtain ⟨hd,ed⟩ := mem_filter.mp
    (show d∈halfClass T Y m (-1) by rw [h₂];simp)
  obtain ⟨he,ee⟩ := mem_filter.mp
    (show e∈halfClass T Y m (-1) by rw [h₂];simp)
  have h₃ : red v (Y d)≠red v (Y e) := fun g => hde (h.hj hd he g)
  have h₄ : -red v (Y d)^2≠ -red v (Y e)^2 := by
    rw [←h.negative hd ed,←h.negative he ee]
    exact fun g => hde (h.moved.hj hd he g)
  have p' := h.moved.trio (h.block p)
  have h' := h.moved.partial_signed (h.block p) hd he
    ((h.signed_class hd).trans ed) ((h.signed_class he).trans ee)
  simp only [h.positive p.hi p.ei,h.positive p.hj p.ej,h.positive p.hk p.ek,
    h.negative hd ed,h.negative he ee] at p' h'
  obtain ⟨hb,hc,hd',he'⟩ := partial_hexagon (odd_char h.two) (h.trio p) h₃ p' h₄
    (red_unit (h.uy hd)) (red_unit (h.uy he)) (h.partial_signed p hd he ed ee) h'
  refine ⟨a,p.hi,fun j hj => ?_⟩
  rw [show (6:ℕ)=3*2 by decide,pow_mul,pow_mul]
  rcases Polar.half_sign h.odd.pos (h.hy _ hj) with hs|hs
  · have hj' : j∈halfClass T Y m 1 := mem_filter.mpr ⟨hj,hs⟩
    simp only [h₁,mem_insert,mem_singleton] at hj'
    rcases hj' with rfl|rfl|rfl <;> simp only [hb,hc]
  have hj' : j∈halfClass T Y m (-1) := mem_filter.mpr ⟨hj,hs⟩
  simp only [h₂,mem_insert,mem_singleton] at hj'
  rcases hj' with rfl|rfl <;> simp only [hd',he',neg_sq]

theorem flip : Frame v T X (fun i => -Y i) m := by
  refine ⟨h.odd,h.two,h.hi,?_,h.hx,?_,h.close,h.common,?_⟩
  · intro i hi j hj he
    change red v (-Y i)=red v (-Y j) at he
    rw [red_neg (h.uy hi).le,red_neg (h.uy hj).le] at he
    exact h.hj hi hj (neg_injective he)
  · intro i hi
    rw [mem_roots h.pos,pow_mul,neg_sq,←pow_mul,(mem_roots h.pos).mp (h.hy _ hi)]
  obtain ⟨F,hf,he⟩ := h.graph
  exact ⟨F.scale 1 (-1),scale_proper hf one_ne_zero (by norm_num),fun i hi => by
    rw [Form.scale_iff,one_mul,neg_one_mul,neg_neg];exact he _ hi⟩

theorem five_sixth (hp : (halfClass T Y m 1).card≤3) (hn : (halfClass T Y m (-1)).card≤3)
    (hc : T.card=5) : ∃ i∈T, ∀ j∈T,red v (Y j)^6=red v (Y i)^6 := by
  have := cut h.odd.pos h.hy
  by_cases he : (halfClass T Y m 1).card=3
  · exact h.partial_sixth he (by omega)
  have h₁ : halfClass T (fun i => -Y i) m 1=halfClass T Y m (-1) := by
    ext i;simp [halfClass,h.odd.neg_pow,neg_eq_iff_eq_neg]
  have h₂ : halfClass T (fun i => -Y i) m (-1)=halfClass T Y m 1 := by
    ext i;simp [halfClass,h.odd.neg_pow]
  obtain ⟨i,hi,hd⟩ := h.flip.partial_sixth (by rw [h₁];omega) (by rw [h₂];omega)
  refine ⟨i,hi,fun j hj => ?_⟩
  have hg := hd _ hj
  simpa only [red_neg (h.uy hj).le,red_neg (h.uy hi).le,show (6:ℕ)=2*3 by decide,
    pow_mul,neg_sq] using hg

end Frame
end Residue
end HalfFan

end Directions.BandGap.Lift

