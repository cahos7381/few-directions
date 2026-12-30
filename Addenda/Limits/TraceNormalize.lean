module

public import Addenda.Limits.TraceFormula
public import Lift30.Background.Structure.PolarLocks
public import Directions.NearMinimum.ViewTwo
public import Directions.Occupancy.HullFull
public import Lift30.Background.Structure.StableCount

/-!
# Few slopes with exactly two exceptions to a conic
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace Trace

open Corners
open scoped Classical

variable {O A B U X Y : Finset ℂ} {E : Finset (Finset ℂ)} {k m n : ℕ} {z : ℂ}

variable {u v w x y a b c d : ℂ} {l : ℝ} {s t : ℂ × ℂ} {h : ℕ}

open Trim LinearBound

/-- No conic accounts for all but one point. -/
def twoAway (O : Finset ℂ) : Prop :=
  ∀ X ⊆ O, OnConic X → X.card + 2 ≤ O.card

theorem twoAway.image (he : twoAway O) (F : PlaneMap) : twoAway (O.image F) := by
  intro X hx ht
  have hs := image_mono F.symm hx
  rw [image_affine_symm] at hs
  have h := he _ hs (ht.image_affine F.symm)
  rw [card_image_of_injective _ F.symm.injective] at h
  rwa [card_image_of_injective _ F.injective]

theorem forced (he : twoAway O) (ha : Alternatives O) : ∃ u h, Outlying O u h := by
  rcases ha with h|h|h|h
  · have hs : O ⊆ insert 0 (onCircle O) := by
      intro x hx
      exact mem_insert.mpr ((h x hx).imp_right fun hu => mem_filter.mpr ⟨hx,hu⟩)
    have := (card_le_card hs).trans (card_insert_le ..)
    have := he (onCircle O) (filter_subset ..) (Views.circle O)
    omega
  · have hc : OnConic O := by
      refine ⟨1,0,0,0,-1,0,Or.inl one_ne_zero,?_⟩
      intro x hx
      have he : x.im = x.re^2 := h x hx
      linear_combination -he
    have := he _ (Subset.refl _) hc
    omega
  · have hc : OnConic (O.erase 0) := by
      refine ⟨0,1,0,0,0,-1,Or.inr (Or.inl one_ne_zero),?_⟩
      intro x hx
      obtain ⟨hne,hx⟩ := mem_erase.mp hx
      have he : x.re*x.im = 1 := (h x hx).resolve_left hne
      linear_combination he
    have := he _ (erase_subset ..) hc
    rw [card_erase_eq_ite] at this
    split at this <;> omega
  exact h

theorem model (he : twoAway O) (hg : General O) (ha : Alternatives O)
    (hn : 58 ≤ O.card) (hm : 10*(lines O).card+63 ≤ 21*O.card) :
    ∃ A u h, Hidden.Pair O A u h := by
  obtain ⟨u,h,ho⟩ := forced he ha
  let A := onCircle O
  have hs : A ⊆ O := filter_subset ..
  have hsize : O.card ≤ A.card+3 := ho.size_zero
  have hmin := he A hs (Views.circle O)
  have hlarge : 55 ≤ A.card := by omega
  have hN : 40 < h := by have : A.card ≤ h := ho.regular.size ho.pos;omega
  rw [card_lines] at hm
  have hz : 0 ∉ O := by
    intro h
    have := Filling.centre_many hg ho.mem h ho.nz ho.off hs ho.pos ho.regular ho.size hlarge
    omega
  have hall : O ⊆ insert (-u) (insert u A) := by
    intro x hx
    by_cases he : x ∈ A
    · exact mem_insert_of_mem (mem_insert_of_mem he)
    have hy := ho.other (mem_sdiff.mpr ⟨hx,he⟩)
    simp only [mem_insert,mem_singleton] at hy ⊢
    rcases hy with e|e|e
    · exact (hz (e ▸ hx)).elim
    · exact Or.inr (Or.inl e)
    exact Or.inl e
  have hop : -u ∈ O := by
    by_contra hn
    have h' : O ⊆ insert u A := fun x hx =>
      (mem_insert.mp (hall hx)).resolve_left (fun e => hn (e ▸ hx))
    have := (card_le_card h').trans (card_insert_le ..)
    omega
  have hev : Even h := by
    by_contra hh
    have := Filling.odd_many hg ho.mem hop ho.nz ho.off hs
      (Nat.not_even_iff_odd.mp hh) ho.regular ho.size hlarge
    omega
  exact ⟨A,u,h,hN,hev,ho.regular,hg,Subset.antisymm hall
    (insert_subset hop (insert_subset ho.mem hs)),ho.nz,ho.off⟩

theorem normalize (he : twoAway O) (hg : General O) (hs : A ⊆ O) (hq : OnConic A)
    (hA : O.card ≤ A.card+2) (hn : 55002 ≤ O.card)
    (hm : 10*(lines O).card+63 ≤ 21*O.card) :
    ∃ (F : PlaneMap) (B : Finset ℂ) (u : ℂ) (h : ℕ), Hidden.Pair (O.image F) B u h := by
  obtain ⟨F,hF⟩ := Corners.alternatives_of_large_conic hg hs hq (by omega) (by omega)
  refine ⟨F,model (he.image F) (hg.image_affine F) hF ?_ ?_⟩
  · rw [card_image_of_injective _ F.injective];omega
  rw [card_lines_affine,card_image_of_injective _ F.injective];exact hm


theorem pairing (p : Hidden.Pair O A u h) :
    4*A.card ≤ 4*(diameters A).card + (lines O).card + 16 ∧
    2*(diameters A).card ≤ A.card := by
  have hs : Polar.shared h u A ⊆ Polar.hits h u := fun _ hx => Polar.without_axis p hx
  have hb := (card_le_card hs).trans (Polar.bound p.pos p.nz p.off)
  have hi := Polar.identity p
  have he := card_le_card (Trim.double p.pos p.even p.poly.sub)
  rw [card_roots p.pos] at he
  have hc := diam_count (show 0 ∉ A from fun hm => unit_ne (p.unit hm) rfl)
  rw [←imbalance_card,imbalance] at hc
  have hu : A.card ≤ (both A).card := card_le_card (show A ⊆ both A from subset_union_left)
  omega

theorem estimate (p : Hidden.Pair O A u h) (hc : 7 ≤ A.card) :
    count O 5 + 6*count O 6 + A.card.choose 5 = O.card.choose 5 ∧
    count O 6 = (diameters A).card.choose 2 + extra A (code u) ∧
    6*count O 6 ≤ 5*A.card^2 ∧
    4*A.card ≤ 4*(diameters A).card + (lines O).card + 16 ∧
    2*(diameters A).card ≤ A.card := by
  have hp : Pair O A u (-u) :=
    ⟨p.gen,p.sub,fun _ hx => p.unit hx,p.plus,p.minus,fun h => p.nz (neg_eq_self.mp h.symm),
      p.off,by rw [norm_neg];exact p.off⟩
  have he : O \ A = {u,-u} := by rw [p.eq];exact figure_out (fun _ hx => p.unit hx) p.off
  have hf := hp.full (by omega) he
  refine ⟨hf.identity p.gen hc (by rw [he];exact card_le_two),hp.formula hc he,?_,pairing p⟩
  rw [hf.six_eq p.gen hc he hp.diff]
  exact hp.quads p.pos p.poly.sub

theorem interval (he : twoAway O) (hg : General O) (hs : A ⊆ O) (hq : OnConic A)
    (hA : O.card ≤ A.card+2) (hn : 55002 ≤ O.card)
    (hm : 10*(lines O).card+63 ≤ 21*O.card) :
    count O 5 + 6*count O 6 + (O.card-2).choose 5 = O.card.choose 5 ∧
    6*count O 6 ≤ 5*(O.card-2)^2 ∧
    ∃ s, 4*O.card ≤ 4*s + (lines O).card + 24 ∧ 2*s+2 ≤ O.card ∧ s.choose 2 ≤ count O 6 := by
  obtain ⟨F,B,u,h,p⟩ := normalize he hg hs hq hA hn hm
  have hB := p.card
  rw [card_image_of_injective _ F.injective] at hB
  obtain ⟨h₁,h₂,h₃,h₄,h₅⟩ := estimate p (by omega)
  rw [count_affine,count_affine,card_image_of_injective _ F.injective] at h₁
  rw [count_affine] at h₂ h₃
  rw [card_lines_affine] at h₄
  rw [show O.card-2=B.card by omega]
  exact ⟨h₁,h₃,(diameters B).card,by omega,by omega,by omega⟩

end Trace

end Directions
