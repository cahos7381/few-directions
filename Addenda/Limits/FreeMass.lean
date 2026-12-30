module

public import Addenda.Limits.FreeColor

/-!
# At least three units of weight attain each row minimum
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace Trace

open Corners Trim LinearBound
open scoped Classical

namespace Generic

open Atoms Frequency Tangencies
variable {O P A B X Y : Finset ℂ} {h n m k j d K : ℕ} {S T : Finset Mark}
variable {p q u v r x y z t w : ℂ} {a c : Mark} {W : ℂ → ℕ}
variable {e f : ℂ → ℤ} {L : Mark → ℂ → ℤ} {τ : ℂ → ℂ} {d' : ℤ}

theorem mass_bound (b : Tile h p X r W) (hs : A ⊆ X) : A.card ≤ ∑ x ∈ A, W x := by
  have ht : ∑ _ ∈ A, 1 ≤ ∑ x ∈ A, W x := sum_le_sum fun x hx => b.nz _ (hs hx)
  simpa using ht

theorem Setup.two (g : Setup h p Y X r W L) (ht : t ∈ Y) (hm : low L X t d')
    (he : layer X L t d' true = {x,y}) (hne : x ≠ y) (hw : W x=1) (hv : W y=1) : False := by
  have hx : x ∈ X := (mem_filter.mp (show x ∈ layer X L t d' true by rw [he];simp)).1
  have hy : y ∈ X := (mem_filter.mp (show y ∈ layer X L t d' true by rw [he];simp)).1
  have eq (z) (hz : z ∈ Y) : pos L x z = pos L y z := by
    by_cases hd : z = t
    · subst z
      exact (mem_filter.mp (show x ∈ layer X L t d' true by rw [he];simp)).2.trans
        (mem_filter.mp (show y ∈ layer X L t d' true by rw [he];simp)).2.symm
    have h₁ := g.test_sum ht hm (mem_erase.mpr ⟨hd,hz⟩)
    rw [he,sum_insert (by simpa using hne),sum_singleton,hw,hv,Nat.cast_one,one_mul,one_mul] at h₁
    have h₂ := congrArg (fun q : ℂ => ‖q‖) (eq_neg_of_add_eq_zero_left h₁)
    simp only [norm_mul,norm_neg,norm_zpow,g.unit hx,g.unit hy,one_mul] at h₂
    norm_num at h₂
    exact h₂
  apply g.nonconstant (e := pos L y) ht hm
  rw [he]
  intro j hj
  rcases mem_insert.mp hj with rfl | hy'
  · exact eq
  rw [mem_singleton.mp hy']
  exact fun _ _ => rfl

theorem Setup.mass (g : Setup h p Y X r W L) (ht : t ∈ Y) (hm : low L X t d') :
    3 ≤ ∑ x ∈ layer X L t d' true, W x := by
  by_contra! hn
  have hs : layer X L t d' true ⊆ X := filter_subset ..
  have hh := mass_bound g.tile hs
  have hz := card_pos.mpr (g.begins ht hm)
  rcases (show (layer X L t d' true).card = 1 ∨ (layer X L t d' true).card = 2 by omega)
    with h₁|h₂
  · obtain ⟨x,hx⟩ := card_eq_one.mp h₁
    apply g.nonconstant (e:=pos L x) ht hm
    rw [hx]
    simp
  obtain ⟨x,y,hxy,he⟩ := card_eq_two.mp h₂
  rw [he,sum_insert (by simpa using hxy),sum_singleton] at hn
  have hx := g.tile.nz x (hs (by rw [he];simp))
  have hy := g.tile.nz y (hs (by rw [he];simp))
  exact g.two ht hm he hxy (by omega) (by omega)

end Generic

end Trace

end Directions
