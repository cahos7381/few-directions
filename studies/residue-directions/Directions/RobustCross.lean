/-
Few Directions Project. Apache-2.0.
-/
module

public import Directions.AlmostPair
public import Directions.JetMasked

/-!
# Robust cross directions, uniformly in the number of residue classes

Each uncovered unordered pair only has to be listed in one orientation.
A common auxiliary polynomial makes all the class indicators compatible
at once. The only size hypothesis is on the complement of each class.
-/

@[expose] public section
noncomputable section
open Finset Polynomial
open scoped Classical

namespace Directions.MarkedSlope
open LocalHasse

variable {F ι δ : Type*} [Field F] {S : Finset ι} {x y z : ι → F}
  {V : Gauge F} {d : ι → ι → δ} {D : Finset δ} {t p e n : ℕ} {W : Finset (ι × ι)}

def CoversExcept (S : Finset ι) (d : ι → ι → δ) (z : ι → F) (D : Finset δ)
    (W : Finset (ι × ι)) : Prop :=
  ∀ i ∈ S, ∀ j ∈ S, z i ≠ z j → d i j ∈ D ∨ (i,j) ∈ W ∨ (j,i) ∈ W

theorem Drawing.mask_indicators (h : Drawing S x y d) (hx : Set.InjOn x ↑S)
    (hc : CoversExcept S d z D W) (ht : 2 * W.card < (t+1)*(t+2)) :
    ∃ J : F[X], J.natDegree ≤ t ∧ J ≠ 0 ∧ ∀ a ∈ S.image z, ∃ H : F[X],
      H.natDegree ≤ D.card+t ∧ ∀ i ∈ S, H.eval (x i) = if a = z i then J.eval (x i) else 0 := by
  obtain ⟨g,hg⟩ := h.decode hx
  let R := W.image (hit x y)
  have hr := h.regular hx
  have hh : AlmostCovers S x y z (D.image g) R := by
    intro i hi j hj he
    have hn := ne_of_apply_ne z he
    rcases hc _ hi _ hj he with hu|hu|hu
    · exact Or.inl (mem_image.mpr ⟨_,hu,(hg i hi j hj hn).symm⟩)
    · exact Or.inr (mem_image.mpr ⟨(i,j),hu,rfl⟩)
    have hs : slope x y j i = slope x y i j := by
      rw [hg j hj i hi hn.symm,h.symm j i,hg i hi j hj hn]
    exact Or.inr (mem_image.mpr
      ⟨(j,i),hu,by simp only [hit,hs,hr.agree hi hj hn]⟩)
  have hR : 2 * R.card < (t+1)*(t+2) :=
    (Nat.mul_le_mul_left 2 card_image_le).trans_lt ht
  obtain ⟨J,hJ,hJ',hw⟩ := interpolate_indicators hr hh hR
  refine ⟨J,hJ,hJ',?_⟩
  intro a ha
  obtain ⟨H,hH,hh⟩ := hw _ ha
  exact ⟨H,hH.trans (Nat.add_le_add_right card_image_le _),hh⟩

theorem Drawing.robust_cross [CharZero F] (h : Drawing S x y d) (hp : Place V p e)
    (hy : ∀ i ∈ S, V.ge 0 (y i)) (hr : Residues V S x z)
    (hc : CoversExcept S d z D W) (ht : 2*W.card < (t+1)*(t+2))
    (hm : 1 < (S.image z).card)
    (hs : ∀ a ∈ S.image z, (S.filter fun i => z i = a).card + t < S.card) (hn : S.card ≤ n) :
    S.card ≤ D.card + 2*t + loss p e n := by
  obtain ⟨u,hu,hx⟩ := h.separating hp.small
  have hg : Residues V S (tilt x y u) z := by
    refine ⟨?_,hr.separate⟩
    intro i hi
    rw [tilt,add_sub_right_comm]
    exact V.ge_add (hr.close _ hi) (V.ge_mul hu (hy i hi))
  exact jet_masked hp hx hg hn hm hs ((h.tilted u).mask_indicators hx hc ht)

end Directions.MarkedSlope
