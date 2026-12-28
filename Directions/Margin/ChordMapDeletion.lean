module

public import Directions.Margin.ChordMapPolygon

/-!
# When the minimum leaves room for at most a single deleted vertex
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace Chord

open scoped Classical Pointwise
variable {P S : Finset ℂ} {s : Finset (ℂ × ℂ)} {h m : ℕ}
variable {x y z w a b g u v : ℂ} {r ρ : ℝ} {F : PlaneMap}

theorem erase_once (hs : P ⊆ S) (hc : S.card = P.card+1) : ∃ x ∈ S, P = S.erase x := by
  have he : (S \ P).card = 1 := by rw [card_sdiff_of_subset hs]; omega
  obtain ⟨x,hx⟩ := card_eq_one.mp he
  obtain ⟨hx,hp⟩ := mem_sdiff.mp (show x ∈ S \ P by rw [hx];simp)
  refine ⟨x,hx,eq_of_subset_of_card_le ?_ ?_⟩
  · exact fun y hy => mem_erase.mpr ⟨fun he => hp (he ▸ hy),hs hy⟩
  have := card_erase_add_one hx
  omega

theorem extremal_of_polygon (ha : a ≠ 0) (hs : P ⊆ polygon a b m)
    (hc : m/2 ≤ P.card/2) : Extremal P := by
  have ht := card_le_card hs
  rw [polygon_card ha] at ht
  rcases (show m=P.card ∨ m=P.card+1 by omega) with hm|hm
  · left
    rw [hm] at hs
    exact ⟨_,_,ha,eq_of_subset_of_card_le hs (polygon_card ha _ _).le⟩
  rw [hm] at hs
  exact Or.inr ⟨Nat.even_iff.mpr (by omega),a,b,ha,erase_once hs (polygon_card ha _ _)⟩

theorem Extremal.upper (h : Extremal P) (hn : 2000 ≤ P.card) :
    (lengths P).card ≤ P.card/2 := by
  rcases h with ⟨a,b,_,he⟩|⟨hp,a,b,_,x,_,he⟩
  · exact lengths_polygon_le hn he.subset
  have hs : P ⊆ polygon a b (P.card+1) := he.subset.trans (erase_subset ..)
  have := lengths_polygon_le (by omega) hs
  rw [Nat.even_iff] at hp
  omega

theorem euclidean_lower (hf : Form (P.image F) m) (hn : 2 ≤ P.card)
    (hk : edgeBound < P.card) :
    m/2 ≤ (lengths P).card ∨ P.card ≤ (lengths P).card := by
  rcases alternatives_of_form hf with ⟨_,h⟩|⟨_,h⟩|⟨_,_,h⟩
  · exact Or.inl h.ge
  · left; omega
  exact Or.inr (count_large hk hn h)

theorem similarity_of_few_lengths (hf : Form (P.image F) m) (hn : 2 ≤ P.card)
    (hk : edgeBound < P.card) (hd : (lengths P).card < P.card) : round F.symm := by
  by_contra hr
  obtain ⟨G,h,hh,hu,hg,hs⟩ := hf.layers
  have hb := bounded_layers hr hh hu hg hs
  rw [image_affine_symm] at hb
  exact hd.not_ge (count_large hk hn (quadratic_count hb))

end Chord

end Directions
