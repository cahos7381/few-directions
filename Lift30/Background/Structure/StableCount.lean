module

public import Lift30.Background.Structure.StableCuts
public import Directions.Conic.LinearCentre

/-!
# Arithmetic consequences of the stability estimate
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace LinearBound

open Trim

variable {P A V : Finset ℂ} {D h : ℕ}

theorem imbalance_card (A : Finset ℂ) :
    imbalance A = (A.filter (fun x => -x ∉ A)).card := by
  have he : both A = A ∪ (A.filter (fun x => -x ∉ A)).image (-·) := by
    ext x
    rw [mem_both,mem_union]
    change _ ↔ _ ∨ x ∈ negs _
    rw [mem_negs,mem_filter,neg_neg]
    tauto
  have hd : Disjoint A ((A.filter (fun x => -x ∉ A)).image (-·)) := by
    apply disjoint_left.mpr
    intro x hx hx'
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hx'
    exact (mem_filter.mp hy).2 hx
  rw [imbalance,he,card_union_of_disjoint hd,card_image_of_injective _ neg_injective,
    Nat.add_sub_cancel_left]

theorem OneLayer_minimal (hh : 0 < h) (b : OneLayer A h)
    {r : ℕ} (hr : 0 < r) (G : PlaneMap) (hs : A.image G ⊆ roots r) : h ≤ r := by
  have hsub : codes (A.image G) ⊆ layer r (-1) := by
    intro d hd
    obtain ⟨x,hx,y,hy,hne,rfl⟩ := mem_codes.mp hd
    rw [code_chord (roots_unit hr (hs hx)) (roots_unit hr (hs hy)) hne]
    exact mem_image.mpr ⟨_,mul_mem_roots hr (hs hx) (hs hy),neg_one_mul _⟩
  have hv := card_le_card hsub
  rwa [card_codes_affine,b.card hh,card_layer hr (by norm_num : (-1 : ℂ) ≠ 0)] at hv

theorem Layered.data (b : Layered P A D h) :
    D-1 ≤ twincount P A D + 1 ∧ twincount P A D ≤ D-1 ∧
    ((P \ A).card = 2*D-1 → 0 ∈ P \ A ∧ SymmetricAtZero (P \ A) ∧
      twincount P A D = D-1) ∧
    (General P → 0 ∉ P ∧ (P \ A).card = 2*(D-1) ∧ SymmetricAtZero (P \ A) ∧
      twincount P A D = D-1) := by
  obtain ⟨I,i⟩ := b.poles
  have h₁ := i.sizes b
  have h₂ : (twins P I).card ≤ I.card := card_le_card (filter_subset ..)
  have h₃ := card_sdiff_add_card_eq_card b.main.sub
  have h₄ : (if 0 ∈ P then 1 else 0) ≤ (1 : ℕ) := by split <;> decide
  have h₅ := b.near
  have h₆ := i.count
  have h₇ := b.two
  rw [i.twincount_eq b]
  refine ⟨by omega,by omega,?_,?_⟩
  · intro h
    obtain ⟨hz,hf,_⟩ := b.main.full (by omega)
    exact ⟨hz,hf,by omega⟩
  intro hg
  have hz := b.no_centre hg
  rw [ite_eq_right hz] at h₁
  refine ⟨hz,by omega,?_,by omega⟩
  have hI : twins P I = I := eq_of_subset_of_card_le (filter_subset ..) (by omega)
  intro x hx
  have hn : x ≠ 0 := fun e => hz (e ▸ (mem_sdiff.mp hx).1)
  rcases i.cover x (mem_erase.mpr ⟨hn,hx⟩) with hi|hi
  · have he := (i.partition b).1
    rw [hI] at he
    exact (mem_erase.mp (he.symm ▸ (show -x ∈ I ∪ negs I from
      mem_union_right _ (mem_image_of_mem _ hi)) : -x ∈ (P \ A).erase 0)).2
  exact (mem_erase.mp (i.sub hi)).2

theorem Layered.budget (b : Layered P A D h) :
    (roots h \ A).card + twincount P A D * imbalance A + 7*(D-1) +
      D*P.card ≤ (lines P).card + 30*(D-1)^2 + 1 := by
  have he : D-1+1 = D := by have := b.two;omega
  have hs := b.sandwich.1
  unfold estimate at hs
  have hA := b.layer.size b.pos
  have ht := card_sdiff_add_card_eq_card b.layer.sub
  rw [card_roots b.pos] at ht
  rw [card_lines]
  have hp := Nat.mul_le_mul_left D b.main.bound
  have hm := congrArg (· * (A.card+2*(D-1)+1)) he
  linarith only [hs,hp,hm,ht]

theorem Layered.asymmetry (b : Layered P A D h) :
    imbalance A ≤ 30*(D-1)-6 := by
  have he := b.budget
  rw [card_lines] at he
  have h₁ : imbalance A ≤ (roots h \ A).card := by
    have hc := card_le_card (Trim.double b.pos b.even b.layer.sub)
    rw [imbalance,card_sdiff_of_subset b.layer.sub];omega
  have h₂ := Nat.mul_le_mul_right (imbalance A) b.data.1
  have h₃ := b.limit
  have h₄ : 1 ≤ D-1 := by have := b.two;omega
  have h : (imbalance A+6)*(D-1) ≤ 30*(D-1)*(D-1) := by
    linarith only [he,h₁,h₂,h₃,h₄]
  have := Nat.le_of_mul_le_mul_right h h₄
  omega

theorem principal_regular (hd : 2 ≤ D) (hn : 9000000*D^7 ≤ P.card)
    (hm : (lines P).card ≤ D*P.card)
    (hc : ∃ A ⊆ P, General A ∧ OnConic A ∧ 2*P.card ≤ 3*A.card)
    (he : ∀ A ⊆ P, OnConic A → A.card+2*(D-1) ≤ P.card) :
    ∃ (F : PlaneMap) (A : Finset ℂ) (h : ℕ), Layered (P.image F) A D h := by
  obtain ⟨B,hb,hg,hq,ht⟩ := hc
  obtain ⟨F,f,A,_,g⟩ := principal_of_two_thirds hg hb hq hd ht hn hm
  have hs := image_mono F.symm g.sub
  rw [image_affine_symm] at hs
  have hl := he _ hs (g.conic.image_affine F.symm)
  rw [card_image_of_injective _ F.symm.injective] at hl
  obtain ⟨G,h,b⟩ := g.layered hd (by rwa [card_image_of_injective _ F.injective])
    (by rwa [card_codes_affine,←card_lines,card_image_of_injective _ F.injective])
    (by rwa [card_image_of_injective _ F.injective])
  rw [image_image] at b
  exact ⟨F.trans G,A.image G,h,b⟩

theorem regular (hd : 2 ≤ D) (hs : V ⊆ P) (hv : ∀ x ∈ V, Vertex V x)
    (hn : 9000000*D^7 ≤ P.card) (hm : (lines P).card ≤ D*P.card)
    (ht : 7*10^29*((D+1)/2)^9*P.card^5 ≤ V.card^7)
    (he : ∀ A ⊆ P, OnConic A → A.card+2*(D-1) ≤ P.card) :
    ∃ (F : PlaneMap) (A : Finset ℂ) (h : ℕ), Layered (P.image F) A D h := by
  apply principal_regular hd hn hm _ he
  obtain ⟨A,ha,hg,hq,hl,_⟩ := arbitrary hd hs hv hn hm ht
  have hD : D ≤ D^7 := Nat.le_self_pow (by decide) _
  exact ⟨A,ha,hg,hq,by omega⟩

end LinearBound

end Directions
