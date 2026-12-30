/-
Few Directions Project. Apache-2.0.
-/
module

public import Lift30.Incidence.CapOrderedBlocks
public import Directions.Margin.Sift27Views

/-!
# Coding the three observed directions by one label and two short offsets
-/

@[expose] public section
noncomputable section
open Finset Complex
open scoped Classical
namespace Directions.BandGap.Lift

open Views.Spread Observers

namespace OrderedCross

variable {A Y : Finset ℂ} {B D r i j : ℕ} {t : ℂ → ℂ → ℕ}
    {f : ℕ → ℂ} {x y : ℂ} {k : ℕ → ℕ}

theorem first_live (hi : i < count B r) : len B*i+1 < r := by
  have hh := room hi
  rw [mul_add,mul_one] at hh
  have : 2 < len B := by unfold len;omega
  omega

theorem first_mem (h : OrderedCross A Y B D r t f) (hi : i ∈ range (count B r)) :
    (triangle B f k i).a ∈ Y :=
  h.mem _ (Nat.lt_of_succ_lt (first_live (mem_range.mp hi)))

theorem sample (h : OrderedCross A Y B D r t f) (g : Blocks B r f k) :
    CapSample (A ∪ Y) A (range (count B r)) (triangle B f k) (watch A B D t f k) B := by
  refine ⟨h.bound,?_,fun i hi => g.turn i (mem_range.mp hi),?_,?_,?_,?_,?_⟩
  · intro i hi
    have hu := mem_range.mp hi
    have hs := first_live hu
    have hl := g.lower _ hu
    have he := g.live hu
    exact ⟨mem_union_right _ (h.first_mem (k:=k) hi),mem_union_right _ (h.mem _ hs),
      mem_union_right _ (h.mem _ he),h.ordered (Nat.lt_succ_self _) hs,
      h.ordered (show len B*i < k i by omega) he,h.ordered hl he⟩
  · intro i hi j hj he
    have h₁ := Nat.lt_of_succ_lt (first_live (mem_range.mp hi))
    have h₂ := Nat.lt_of_succ_lt (first_live (mem_range.mp hj))
    exact Nat.eq_of_mul_eq_mul_left (len_pos B)
      (h.inj (mem_range.mpr h₁) (mem_range.mpr h₂) he)
  · exact fun _ _ _ hx => mem_union_left _ (mem_filter.mp hx).1
  · exact fun _ _ => filter_subset ..
  · exact fun _ hi _ hx => h.sees (mem_filter.mp hx).1 (Nat.lt_succ_self _)
      (first_live (mem_range.mp hi))
  intro i hi x hx
  have hx' := (mem_filter.mp hx).1
  simp only [Tri.pts,triangle,mem_insert,mem_singleton,not_or]
  exact ⟨h.ne hx' (h.first_mem (k:=k) hi),h.ne hx' (h.mem _ (first_live (mem_range.mp hi))),
    h.ne hx' (h.mem _ (g.live (mem_range.mp hi)))⟩

theorem records (h : OrderedCross A Y B D r t f) (g : Blocks B r f k) :
    (observations (range (count B r)) (triangle B f k) (watch A B D t f k)).card ≤
      budget B D * r := by
  let I := range (count B r)
  let V := watch A B D t f k
  let E := entries I V
  let T := triangle B f k
  let first (e : ℕ × ℂ) := t e.2 (T e.1).a
  let middle (e : ℕ × ℂ) := t e.2 (T e.1).b
  let last (e : ℕ × ℂ) := t e.2 (T e.1).c
  let tag (e : ℕ × ℂ) := (first e,middle e-first e,last e-first e)
  let S := range (D*r) ×ˢ range (width B D) ×ˢ range (width B D)
  have info (e : ℕ × ℂ) (he : e ∈ E) :
      e.2 ∈ A ∧ (T e.1).a ∈ Y ∧ (T e.1).b ∈ Y ∧ (T e.1).c ∈ Y ∧
      first e < middle e ∧ middle e < last e ∧ last e-first e < width B D := by
    obtain ⟨hi,hx⟩ := entry.mp he
    obtain ⟨hx',ht⟩ := mem_filter.mp hx
    have hl := mem_range.mp hi
    have h₁ := first_live hl
    have h₂ := g.live hl
    exact ⟨hx',h.first_mem (k:=k) hi,h.mem _ h₁,h.mem _ h₂,
      h.increasing _ hx' _ _ (Nat.lt_succ_self _) h₁,h.increasing _ hx' _ _ (g.lower _ hl) h₂,ht⟩
  have hm (e) (he : e ∈ E) : tag e ∈ S := by
    obtain ⟨hx,ha,_,_,hl,hu,ht⟩ := info e he
    exact mem_product.mpr ⟨mem_range.mpr (h.small _ hx _ ha),mem_product.mpr
      ⟨mem_range.mpr ((Nat.sub_le_sub_right hu.le _).trans_lt ht),mem_range.mpr ht⟩⟩
  have hr (a) (ha : a ∈ A) (b) (hb : b ∈ Y) (c) (hc : c ∈ A) (d) (hd : d ∈ Y)
      (he : t a b = t c d) : ray (b-a) = ray (d-c) :=
    (ray_eq_iff (sub_ne_zero.mpr (h.ne ha hb).symm) (sub_ne_zero.mpr (h.ne hc hd).symm)).mpr
      (h.reads a ha b hb c hc d hd he)
  change (observations I T V).card ≤ _
  rw [← entries_image]
  let E' := @Finset.image (ℕ × ℂ) (Direction × Direction × Direction)
    (fun a b => Classical.propDecidable (a=b)) (record T) E
  have hE : (entries I V).image (record T) = E' := by
    unfold E' E
    congr 1
    exact Subsingleton.elim _ _
  rw [hE]
  refine le_trans (b:=S.card) (Sift.codebook (f:=record T) (X:=E) (fun e z => tag e = z)
    (fun e he => ⟨_,hm e he,rfl⟩) ?_) ?_
  · intro e he v hv z _ h₁ h₂
    obtain ⟨hx,ha,hb,hc,h₃,h₄,_⟩ := info e he
    obtain ⟨hy,hd,hu,hw,h₅,h₆,_⟩ := info v hv
    have heq := h₁.trans h₂.symm
    simp only [tag,Prod.mk.injEq] at heq
    have hm : middle e = middle v := by omega
    have hl : last e = last v := by omega
    exact Prod.ext (hr _ hx _ ha _ hy _ hd heq.1)
      (Prod.ext (hr _ hx _ hb _ hy _ hu hm) (hr _ hx _ hc _ hy _ hw hl))
  simp only [S,card_product,card_range]
  rw [show D*r*(width B D*width B D) = D*width B D^2*r by ring]
  exact Nat.mul_le_mul_right _ (by unfold budget;omega)

end OrderedCross

end Directions.BandGap.Lift

