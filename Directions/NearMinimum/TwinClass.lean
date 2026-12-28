module

public import Directions.NearMinimum.TwinTest

/-!
# Complete classification through 2n-5 with multiple interior points

A positive fraction of the points in convex position suffices.
At fixed n and k ≥ 2 interior points there is at most one affine
class. Its direction count is exactly 2n-6.
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

open Twin

variable {P V : Finset ℂ} {C h n k r : ℕ} {p : ℂ}

namespace Twin

/-- A regular (n-2)-gon with opposite poles separated from their
contacts by half the angular width of k/2+1 steps. -/
def exampleSet (n k : ℕ) := config (n-2) (pole (n-2) (k/2+1))

def Allowed (n k : ℕ) : Prop :=
  Even n ∧ 4 ∣ k ∧ k+4 < n ∧ (n = 2*k+6 → ¬3 ∣ (n-2))

theorem Admissible.allowed (a : Admissible h r) :
    Allowed (h+2) (2*(r-1)) := by
  obtain ⟨i,hi⟩ := a.odd
  have := a.stop
  refine ⟨a.even.add (by decide),⟨i,by omega⟩,by omega,fun he => ?_⟩
  rw [Nat.add_sub_cancel]
  exact a.avoid (by omega)

theorem Allowed.admissible (a : Allowed n k) : Admissible (n-2) (k/2+1) := by
  obtain ⟨he,⟨i,hi⟩,hl,hq⟩ := a
  rw [Nat.even_iff] at he
  exact ⟨⟨by omega,by omega⟩,Nat.even_iff.mpr (by omega),⟨i,by omega⟩,
    fun h => hq (by omega)⟩

theorem Allowed.realize (a : Allowed n k) :
    General (exampleSet n k) ∧ (exampleSet n k).card = n ∧
    (innerPoints (exampleSet n k)).card = k ∧ (lines (exampleSet n k)).card+6 = 2*n := by
  have b := a.admissible
  have v := b.valid
  have h := a.2.2.1
  obtain ⟨i,hi⟩ := a.2.1
  unfold exampleSet
  refine ⟨v.general,by rw [v.card];omega,by rw [b.inner v];omega,?_⟩
  rw [v.direction_count,v.card]
  omega

theorem Valid.unique (v : Valid h p) (hc : (config h p).card = n)
    (hk : (innerPoints (config h p)).card = k) :
    Allowed n k ∧ affineClass (config h p) = affineClass (exampleSet n k) := by
  obtain ⟨r,a,F,he⟩ := v.canonical
  rw [v.card] at hc
  rw [←card_inner_image F,he,a.inner a.valid] at hk
  refine ⟨by rw [←hc,←hk];exact a.allowed,?_⟩
  unfold exampleSet
  rw [show n-2 = h by omega,show k/2+1 = r by have := a.start;omega,←he,affineClass_image]

end Twin

theorem multiple_necessary (hc : 0 < C) (hn : sevenThreshold C ≤ P.card) (hg : General P)
    (hk : 2 ≤ (innerPoints P).card) (hm : (lines P).card+5 ≤ 2*P.card)
    (hs : V ⊆ P) (hv : ∀ x ∈ V, Vertex V x) (ha : P.card ≤ C * V.card) :
    (lines P).card+6 = 2*P.card ∧ Allowed P.card (innerPoints P).card ∧
    affineClass P = affineClass (exampleSet P.card (innerPoints P).card) := by
  obtain ⟨F,h,p,he,v⟩ := multiple_twin hc hn hg hm hk hs hv ha
  have h₁ := v.direction_count
  rw [←he,card_lines_affine,card_image_of_injective _ F.injective] at h₁
  have h₂ := v.unique (show (config h p).card = P.card by
    rw [←he,card_image_of_injective _ F.injective]) (show (innerPoints (config h p)).card =
      (innerPoints P).card by rw [←he,card_inner_image])
  rw [←he,affineClass_image] at h₂
  exact ⟨h₁,h₂⟩

def multiClasses (n k m : ℕ) := {A : Set (Finset ℂ) | ∃ P : Finset ℂ, General P ∧
  P.card = n ∧ (innerPoints P).card = k ∧ (lines P).card = m ∧ A = affineClass P}

open scoped Classical in
theorem multiple_classes {m : ℕ} (hc : 0 < C) (hn : sevenThreshold C ≤ n)
    (hk : 2 ≤ k) (ha : n ≤ C*(n-k)) (hm : m+5 ≤ 2*n) :
    multiClasses n k m =
      if m+6 = 2*n ∧ Allowed n k then {affineClass (exampleSet n k)} else ∅ := by
  classical
  have hl := (sevenThreshold_large hc).trans hn
  have hnec (A) (hA : A ∈ multiClasses n k m) :
      (m+6 = 2*n ∧ Allowed n k) ∧ A = affineClass (exampleSet n k) := by
    obtain ⟨P,hg,hc',hk',hm',rfl⟩ := hA
    obtain ⟨V,hs,hv,hsize⟩ := hg.convex_part (by omega)
    have hav : P.card ≤ C * V.card := by
      rw [hc',show V.card = n-k by omega]
      exact ha
    have h := multiple_necessary hc (hc'.symm ▸ hn) hg (by omega) (by omega) hs hv hav
    rw [hc',hk',hm'] at h
    exact ⟨⟨h.1,h.2.1⟩,h.2.2⟩
  split
  next h =>
    ext A
    refine ⟨fun hA => (hnec A hA).2,?_⟩
    intro hA
    obtain ⟨hg,hn',hk',hm'⟩ := h.2.realize
    exact ⟨_,hg,hn',hk',by omega,hA⟩
  next h =>
    exact Set.eq_empty_iff_forall_notMem.mpr fun A hA => h (hnec A hA).1

end Directions
