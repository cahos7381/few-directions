module

public import Addenda.Incidence.TrineGlobal

/-!
# Each three-vertex solution has one spike per coordinate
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

open Atoms Frequency Tangencies Generic
variable {O P A B X Y : Finset ℂ} {h n m k j d K : ℕ} {S T : Finset Mark}
variable {p q u v r x y z t w : ℂ} {a c : Mark} {W : ℂ → ℕ}
variable {e f : ℂ → ℤ} {L : Mark → ℂ → ℤ} {τ : ℂ → ℂ} {d' : ℤ}
variable {D : ℂ → ℤ} {s : ℂ → ℂ}
variable {i j' k' : Mark} {a' b c' : ℂ}
namespace Study

variable (g : Study h Y X r W L)
variable (hc : X.card = 3) (M : Match X Y L D s)
include g hc

theorem lonely (ht : t ∈ Y) (hm : Generic.low L X t d') (hx : x ∈ X)
    (he : d' < pos L x t) : Generic.layer X L t d' true = X.erase x := by
  have hs : Generic.layer X L t d' true ⊆ X.erase x := by
    intro i hi
    obtain ⟨hi,ha⟩ := mem_filter.mp hi
    exact mem_erase.mpr ⟨by rintro rfl;exact he.ne' ha,hi⟩
  exact eq_of_subset_of_card_le hs (by rw [card_erase_of_mem hx,hc];exact layer_size g ht hm)

theorem matching : ∃ D s, Match X Y L D s := by
  choose D hD using g.first
  have hl : lowest L X Y D := fun t _ => hD t
  choose! s hs he using fun x (hx : x ∈ X) => rise g hl hx
  have hm : Set.MapsTo s ↑X ↑Y := fun _ hx => hs _ hx
  have hi : Set.InjOn s ↑X := by
    intro x hx y hy hxy
    by_contra hn
    have hh : y ∈ Generic.layer X L (s x) (D (s x)) true := by
      rw [lonely g hc (hs _ hx) (hD _) hx (he _ hx)]
      exact mem_erase.mpr ⟨Ne.symm hn,hy⟩
    rw [hxy] at hh
    exact (he _ hy).ne' (mem_filter.mp hh).2
  exact ⟨D,s,hl,⟨hm,hi,surjOn_of_injOn_of_card_le _ hm hi (by rw [g.ind.size,hc])⟩,he⟩

include M

theorem flat (hx : x ∈ X) (hy : y ∈ X) (hn : x ≠ y) : pos L x (s y) = D (s y) := by
  have ht : s y ∈ Y := M.bij.mapsTo hy
  have ha : x ∈ Generic.layer X L (s y) (D (s y)) true := by
    rw [(lonely g hc ht (M.bottom _ ht) hy (M.peak _ hy))]
    exact mem_erase.mpr ⟨hn,hx⟩
  exact (mem_filter.mp ha).2

theorem spike (hx : x ∈ X) : pos L x (s x) - D (s x) = jump Y D := by
  rw [jump,degree]
  have he (y) (hy : y ∈ Y.erase (s x)) : pos L x y - D y = 0 := by
    obtain ⟨hn,hy⟩ := mem_erase.mp hy
    obtain ⟨z,hz,rfl⟩ := M.bij.surjOn hy
    exact sub_eq_zero.mpr (flat g hc M hx hz (fun e => hn (congrArg s e.symm)))
  have h₁ : ∑ y ∈ Y, (pos L x y - D y) = -(∑ y ∈ Y, D y) := by
    rw [sum_sub_distrib,sum_zero g hx,zero_sub]
  rw [←add_sum_erase _ _ (M.bij.mapsTo hx),sum_eq_zero he,add_zero] at h₁
  exact h₁

theorem jump_pos : 0 < jump Y D := by
  obtain ⟨x,hx⟩ := g.tile.pos
  rw [←spike g hc M hx]
  exact sub_pos.mpr (M.peak _ hx)

theorem column (hx : x ∈ X) :
    (∑ y ∈ X, tone Y L W y) + tone Y L W x * ((-2:ℂ)^(jump Y D)-1) = 0 := by
  have he := shifted g (M.bij.mapsTo hx) D
  have ha (y) (hy : y ∈ X.erase x) :
      tone Y L W y * (-2:ℂ)^(pos L y (s x)-D (s x)) = tone Y L W y := by
    obtain ⟨hn,hy⟩ := mem_erase.mp hy
    rw [flat g hc M hy hx hn,sub_self,zpow_zero,mul_one]
  rw [←add_sum_erase _ _ hx,sum_congr rfl ha,spike g hc M hx] at he
  rw [←add_sum_erase _ _ hx]
  linear_combination he

end Study

end Trine

end Trace

end Directions
