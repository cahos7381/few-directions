module

public import Addenda.Incidence.TrineSeat

/-!
# The four rows of a solution for a free reference triple
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace Trace

open Corners Trim LinearBound
open scoped Classical

namespace Trine
namespace Four

open Atoms Frequency Tangencies Generic Triple
variable {O P A B X Y : Finset ℂ} {h n m k j d K : ℕ} {S T : Finset Mark}
variable {p q u v r x y z t w : ℂ} {a c : Mark} {W : ℂ → ℕ}
variable {e f : ℂ → ℤ} {L : Mark → ℂ → ℤ} {τ : ℂ → ℂ} {d' : ℤ}
variable {D : ℂ → ℤ} {s : ℂ → ℂ}
variable {i j' k' : Mark} {a' b c' l : ℂ} {J : ℤ} {E : ℂ → ℂ → ℤ} {Z : Finset ℂ} {C : ℂ → ℂ} {ρ : ℂ}

def peaks (X : Finset ℂ) (E : ℂ → ℂ → ℤ) (t : ℂ) := X.filter fun x => 0 < E x t
def support (Y : Finset ℂ) (E : ℂ → ℂ → ℤ) (x : ℂ) := Y.filter fun t => 0 < E x t

structure Layout (X Y : Finset ℂ) (E : ℂ → ℂ → ℤ) (J : ℤ) (C : ℂ → ℂ) (ρ : ℂ) : Prop where
  four : X.card=4
  three : Y.card=3
  live : 0 < J
  nn : ∀ x ∈ X, ∀ t ∈ Y, 0 ≤ E x t
  rows : ∀ x ∈ X, (∑ t ∈ Y, E x t) = J
  cut : ∀ t ∈ Y, (peaks X E t).card ≤ 2
  varied : ∀ t ∈ Y, ∀ d : ℂ → ℤ, (∀ x ∈ X, E x t=0 → ∀ i ∈ Y, E x i=d i) → False
  phase : ∀ x ∈ X, ‖C x‖=1
  eq : ∀ t ∈ Y, (∑ x ∈ X, C x * (-2:ℂ)^(E x t))=0
  scale : ρ ≠ 0
  formula : ∀ x ∈ X, x = ρ*C x*dot Y id (E x)

theorem obtain_layout (Q : TripleSet h Y) (hs : X ⊆ roots h) (ha : Regular X (key Y)) :
    ∃ E J C ρ, Layout X Y E J C ρ := by
  obtain ⟨L,g⟩ := Q.start (plain Q.pos hs ha)
  choose D hD using g.first
  have hl : lowest L X Y D := fun t _ => hD t
  let E (x : ℂ) := pos L x-D
  have hn (x) (hx : x ∈ X) (t) (ht : t ∈ Y) : 0 ≤ E x t :=
    sub_nonneg.mpr ((hl _ ht).1 (x,true) (mem_marks.mpr hx))
  have hr (x) (hx : x ∈ X) : (∑ t ∈ Y, E x t)=jump Y D := by
    simp only [E,Pi.sub_apply,sum_sub_distrib,Study.sum_zero g hx,jump,degree,zero_sub]
  have hd := sound_id Q.pos Q.sub
  refine ⟨E,jump Y D,color Y L,dot Y id D,ha.size,Q.clean.size,?_,hn,hr,?_,?_,fun _ h => g.unit h,?_,dot_ne hd D,?_⟩
  · obtain ⟨x,hx⟩ := g.tile.pos
    obtain ⟨t,ht,he⟩ := Study.rise g hl hx
    rw [←hr x hx]
    exact sum_pos' (hn _ hx) ⟨t,ht,sub_pos.mpr he⟩
  · intro t ht
    have hh : peaks X E t ⊆ X \ Generic.layer X L t (D t) true := by
      intro x hx
      obtain ⟨hx,he⟩ := mem_filter.mp hx
      exact mem_sdiff.mpr ⟨hx,fun h => (sub_pos.mp he).ne' (mem_filter.mp h).2⟩
    apply le_trans (card_le_card hh)
    rw [card_sdiff_of_subset (show Generic.layer X L t (D t) true ⊆ X from filter_subset ..),ha.size]
    have := Study.layer_size g ht (hD _)
    omega
  · intro t ht e he
    apply Study.not_flat g (e:=e+D) ht (hD _)
    intro x hx y hy
    obtain ⟨hx,hx'⟩ := mem_filter.mp hx
    exact sub_eq_iff_eq_add.mp (he x hx (sub_eq_zero.mpr hx') y hy)
  · intro t ht
    simpa only [tone,E,Pi.sub_apply,Nat.cast_one,one_mul] using Study.shifted g ht D
  intro x hx
  rw [color,show E x=pos L x-D from rfl,dot_sub hd]
  have h₁ := dot_ne hd (pos L x)
  have h₂ := dot_ne hd D
  field_simp

end Four

end Trine

end Trace

end Directions
