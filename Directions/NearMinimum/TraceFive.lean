module

public import Directions.NearMinimum.TraceFamily
public import Directions.Occupancy.LooseFactor

/-!
# Each general five-set specifies one full trace
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace Trace

open Corners
open scoped Classical

variable {O A B U X Y : Finset ℂ} {E : Finset (Finset ℂ)} {k m n : ℕ} {p z : ℂ}

theorem five (hc : X.card ≤ 5) : OnConic X := by
  let T : Coeff →ₗ[ℝ] (↥X → ℝ) := LinearMap.pi (fun x : ↥X => eval x)
  have h : ¬Function.Injective T := by
    intro h
    have hs := LinearMap.finrank_le_finrank_of_injective h
    rw [Module.finrank_pi,Module.finrank_pi,Fintype.card_fin,Fintype.card_coe] at hs
    omega
  unfold Function.Injective at h
  push Not at h
  obtain ⟨p,q,he,hne⟩ := h
  refine on_conic.mpr ⟨p-q,sub_ne_zero.mpr hne,fun z hz => ?_⟩
  rw [map_sub,sub_eq_zero]
  exact congrFun he ⟨z,hz⟩

theorem general_of_five (he : OnConic A) (hX : X ⊆ A) (hg : General X) (hx : 5 ≤ X.card) :
    General A := by
  obtain ⟨F,hF⟩ := shear_separates A
  suffices h : General (A.image F) by
    simpa only [image_affine_symm] using h.image_affine F.symm
  obtain ⟨q,hq,ht⟩ := on_conic.mp (he.image_affine F)
  by_contra hn
  have hu := Loose.four hF ht hq hn (hg.image_affine F) (fun _ hm => ht _ (image_mono F hX hm))
  rw [card_image_of_injective _ F.injective] at hu
  omega

theorem restrict (h : OnConic A) (hs : B ⊆ A) : OnConic B := by
  obtain ⟨q,hq,h⟩ := on_conic.mp h
  exact on_conic.mpr ⟨q,hq,fun _ hx => h _ (hs hx)⟩

theorem exists_trace (hs : X ⊆ O) (hg : General X) (hx : 5 ≤ X.card) (he : OnConic X) :
    ∃ A, Complete O A ∧ X ⊆ A := by
  obtain ⟨q,hq,ht⟩ := on_conic.mp he
  let A := locus O q
  have ha : X ⊆ A := fun _ h => mem_filter.mpr ⟨hs h,ht _ h⟩
  have hb : 5 ≤ A.card := hx.trans (card_le_card ha)
  have hc : OnConic A := conic_locus hq
  have hd := general_of_five hc ha hg hx
  refine ⟨A,⟨locus_subset ..,hb,hd,hc,?_⟩,ha⟩
  intro z hz hz'
  refine mem_filter.mpr ⟨hz,?_⟩
  by_contra hn
  have hu := limit hd (q := q) (fun _ h => (mem_filter.mp h).2) (Subset.refl _) hz' hn
  omega

theorem of_five (hs : X ⊆ O) (hg : General X) (hx : X.card = 5) :
    ∃ A, Complete O A ∧ X ⊆ A := exists_trace hs hg hx.ge (five hx.le)

theorem of_five_unique (hg : General O) (hx : X ∈ powersetCard 5 O) :
    ∃! A, Complete O A ∧ X ⊆ A := by
  obtain ⟨hs,hx⟩ := mem_powersetCard.mp hx
  obtain ⟨A,hA,ha⟩ := of_five hs (hg.mono hs) hx
  exact ⟨A,⟨hA,ha⟩,fun B hb => hb.1.unique hA hx.ge hb.2 ha⟩


/-- Count full conic traces by their exact number of sample points. -/
def count (O : Finset ℂ) (k : ℕ) :=
  ((rich O 5).filter (fun A => A.card = k)).card

theorem mem_all : X ∈ rich O 5 ↔ Complete O X :=
  ⟨fun h => (mem_rich.mp h).2,fun h => mem_rich.mpr ⟨h.many,h⟩⟩

theorem full_sum (hg : General O) :
    (∑ A ∈ rich O 5, A.card.choose 5) = O.card.choose 5 := by
  let f := fun A : Finset ℂ => powersetCard 5 A
  have ht : (rich O 5).biUnion f = powersetCard 5 O := by
    ext X
    rw [mem_biUnion]
    constructor
    · rintro ⟨A,ha,hx⟩
      obtain ⟨hs,hc⟩ := mem_powersetCard.mp hx
      exact mem_powersetCard.mpr ⟨hs.trans (mem_all.mp ha).sub,hc⟩
    intro hx
    obtain ⟨A,ha,hs⟩ := (of_five_unique hg hx).exists
    exact ⟨A,mem_all.mpr ha,mem_powersetCard.mpr ⟨hs,(mem_powersetCard.mp hx).2⟩⟩
  have hd : (↑(rich O 5) : Set (Finset ℂ)).PairwiseDisjoint f := by
    intro A ha B hb hn
    apply disjoint_left.mpr
    intro X hx hy
    obtain ⟨hs,hc⟩ := mem_powersetCard.mp hx
    exact hn ((mem_all.mp ha).unique (mem_all.mp hb) hc.ge hs (mem_powersetCard.mp hy).1)
  have h := congrArg card ht
  rw [card_biUnion hd,card_powersetCard] at h
  simpa only [f,card_powersetCard] using h

theorem Complete.small (a : Complete O A) (b : Complete O B) (hn : A ≠ B) :
    B.card ≤ 4+(O \ A).card := by
  have h : B \ A ⊆ O \ A := sdiff_subset_sdiff b.sub (Subset.refl _)
  have hx := card_le_card h
  have hi := b.pair a (Ne.symm hn)
  have hu := card_inter_add_card_sdiff B A
  omega

theorem Complete.identity (a : Complete O A) (hg : General O) (ha : 7 ≤ A.card) (he : (O \ A).card ≤ 2) :
    count O 5 + 6*count O 6 + A.card.choose 5 = O.card.choose 5 := by
  let f := fun B : Finset ℂ => (if B.card = 5 then 1 else 0 : ℕ) +
    (if B.card = 6 then 6 else 0) + (if B = A then A.card.choose 5 else 0)
  have hB (B) (hB : B ∈ rich O 5) : B.card.choose 5 = f B := by
    unfold f
    by_cases hn : B = A
    · subst B
      simp [show A.card ≠ 5 by omega,show A.card ≠ 6 by omega]
    have hb := mem_all.mp hB
    have hs := a.small hb (Ne.symm hn)
    have ht := hb.many
    rcases (show B.card = 5 ∨ B.card = 6 by omega) with h|h <;> rw [h,ite_eq_right hn] <;> decide
  rw [←full_sum hg,sum_congr rfl hB]
  simp only [f,sum_add_distrib,←sum_filter,sum_const,smul_eq_mul,mul_one,
    filter_eq' _ A,ite_eq_left (mem_all.mpr a),card_singleton,one_mul,count]
  ring

end Trace

end Directions
