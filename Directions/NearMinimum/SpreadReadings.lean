module

public import Directions.NearMinimum.SpreadChart

/-!
# Rows of actual observations, with exact preservation of multiplicities
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace Views

open Corners Grid
open scoped Classical

namespace Spread

variable {I : Finset ℕ} {R : ℕ → Finset Key} {P S O X Y : Finset ℂ}
    {D : Finset ℝ} {i j n r k b q c m N H J K L T W s α β : ℕ}
    {A B : Shape} {z u : Coeff} {p l x y : ℂ} {w μ t : ℝ}
    {E F : Finset (ℕ × ℂ)} {e f : ℕ × ℂ} {Q : ℕ × ℂ → Coeff}

    {U V : ℕ → Finset ℂ} {d : Tri} {G : ℕ × ℂ → Finset ℂ}

namespace Diagram

variable (a : Diagram P I)
def Clean (U : ℕ → Finset ℂ) := ∀ i ∈ I, ∀ p ∈ U i, p ∈ P ∧ p ∉ (a.d i).pts

def Thin (U : ℕ → Finset ℂ) (q : ℕ) := ∀ i ∈ I, ∀ z : Coeff, z ≠ 0 →
    (∀ p ∈ (a.d i).pts, eval p z = 0) → (locus (U i) z).card ≤ q

def spectrum (U : ℕ → Finset ℂ) : Finset Pattern := I.biUnion fun i => (U i).image (a.d i).slopes

end Diagram
namespace Chart

variable (a : Chart P I)

theorem equivalent (hu : a.Clean U) (hi : i ∈ I) {t : Key} (ht : t ∈ a.row U i) :
    Agrees (a.d i).shape (unrank (slopeSet P) t.1) (unrank (slopeSet P) t.2.1)
      (unrank (slopeSet P) t.2.2) ∧ regular a.μ (sight (slopeSet P) t) := by
  obtain ⟨p,hp,rfl⟩ := mem_image.mp ht
  obtain ⟨hm,hn⟩ := hu i hi p hp
  refine ⟨?_,by rw [a.seen_eq hi hm hn];exact a.reg _ hi _ hm⟩
  have h (x : ℂ) (hx : x ∈ P) (hne : p ≠ x) :
      unrank (slopeSet P) (rank (slopeSet P) (slope p x)) = slope p x :=
    (rank_inj (slopeSet P)).leftInvOn_invFunOn
      (mem_image_of_mem chart (code_sub_mem hx hm hne.symm))
  obtain ⟨ha,hb,hc,_⟩ := a.valid i hi
  obtain ⟨h₁,h₂,h₃⟩ := Tri.outside hn
  simp only [Tri.reads,h _ ha h₁,h _ hb h₂,h _ hc h₃]
  exact a.good hi hm hn

theorem row_size (hu : a.Clean U) (hi : i ∈ I) : (a.row U i).card = (U i).card := by
  apply card_image_of_injOn
  intro x hx y hy he
  obtain ⟨hm,hn⟩ := hu i hi x hx
  obtain ⟨hm',hn'⟩ := hu i hi y hy
  apply a.unique hi hm hm' hn hn'
  rw [←a.seen_eq hi hm hn,←a.seen_eq hi hm' hn',he]

theorem view_inj (hu : a.Clean U) (hi : i ∈ I) : Set.InjOn a.view ↑(a.row U i) := by
  intro x hx y hy he
  obtain ⟨p,hp,rfl⟩ := mem_image.mp hx
  obtain ⟨q,hq,rfl⟩ := mem_image.mp hy
  obtain ⟨hm,hn⟩ := hu i hi p hp
  obtain ⟨hm',hn'⟩ := hu i hi q hq
  rw [a.read_eq hi hm hn,a.read_eq hi hm' hn'] at he
  rw [a.inj_point hi hm hm' hn hn' he]

theorem line_size (hu : a.Clean U) (hi : i ∈ I) (l : ℂ) :
    ((a.row U i).filter (fun t => ST.Hit l (a.view t))).card ≤
      ((U i).filter (fun p => ST.Hit l (a.point i p))).card := by
  apply le_trans _ (card_image_le (f := (a.d i).reads (slopeSet P)))
  apply card_le_card
  intro t ht
  obtain ⟨ht,he⟩ := mem_filter.mp ht
  obtain ⟨p,hp,rfl⟩ := mem_image.mp ht
  obtain ⟨hm,hn⟩ := hu i hi p hp
  rw [a.read_eq hi hm hn] at he
  exact mem_image.mpr ⟨p,mem_filter.mpr ⟨hp,he⟩,rfl⟩

theorem regular_line (hu : a.Clean U) (hi : i ∈ I)
    (h : 2 ≤ ((U i).filter fun p => ST.Hit l (a.point i p)).card) :
    scale a.w a.μ l ≠ 0 := by
  intro hz
  obtain ⟨x,hx,y,hy,hd⟩ := one_lt_card.mp h
  obtain ⟨hx,h₁⟩ := mem_filter.mp hx
  obtain ⟨hy,h₂⟩ := mem_filter.mp hy
  obtain ⟨hm,hn⟩ := hu i hi x hx
  obtain ⟨hm',hn'⟩ := hu i hi y hy
  exact hd (a.unique hi hm hm' hn hn' (vertical (a.reg i hi x hm) (a.reg i hi y hm') h₁ h₂ hz))

theorem cap (hu : a.Clean U) (hq : 1 ≤ q) (ht : a.Thin U q) (hi : i ∈ I) (l : ℂ) :
    ((a.row U i).filter (fun t => ST.Hit l (a.view t))).card ≤ q := by
  apply (a.line_size hu hi l).trans
  by_contra! h
  obtain ⟨z,hz,he,hp⟩ := a.line_trace hi (a.regular_line hu hi (by omega :
    2 ≤ ((U i).filter fun p => ST.Hit l (a.point i p)).card))
  apply h.not_ge
  apply le_trans _ (ht i hi z hz he)
  apply card_le_card
  intro p h
  obtain ⟨h,hh⟩ := mem_filter.mp h
  obtain ⟨hm,hn⟩ := hu i hi p h
  exact mem_filter.mpr ⟨h,(hp p hm hn).mp hh⟩

end Chart

end Spread

end Views

end Directions
