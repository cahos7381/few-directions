module

public import Directions.Occupancy.STWedge
public import Directions.Occupancy.STSample

/-!
# Crossing pairs of consecutive incidences
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace ST

variable {P L : Finset ℂ} {E : Finset Seg} {e f g t : Seg} {k : ℕ}

def ends (e : Seg) : Finset ℂ := {e.a,e.b}

theorem Proper.ends_pair (he : Proper P e) : ends e ⊆ P ∧ (ends e).card = 2 := by
  have hn : e.a ≠ e.b := fun a => he.lt.ne (congrArg Complex.re a)
  simp [ends,insert_subset_iff,he.left,he.right,hn]

theorem Across.support (h : Across e f) (he : Proper P e) (hf : Proper P f) :
    ends e ∪ ends f ⊆ P ∧ (ends e ∪ ends f).card = 4 := by
  obtain ⟨h₁,h₂,h₃,h₄⟩ := h.four he hf
  have hd : Disjoint (ends e) (ends f) := by
    simp [ends,h₁.symm,h₂.symm,h₃.symm,h₄.symm]
  exact ⟨union_subset he.ends_pair.1 hf.ends_pair.1,
    by rw [card_union_of_disjoint hd,he.ends_pair.2,hf.ends_pair.2]⟩

theorem Across.inject (h : Across e f) (h' : Across g t) (he : Proper P e)
    (hf : Proper P f) (hg : Proper P g) (ht : Proper P t)
    (h₁ : e.l = g.l) (h₂ : f.l = t.l) : e = g ∧ f = t := by
  obtain ⟨hn,x,hx,a,b,c,d⟩ := h
  obtain ⟨_,y,hy,A,B,C,D⟩ := h'
  rw [←h₁,←h₂] at hy
  have hxy : x = y := by
    apply mul_left_cancel₀ (sub_ne_zero.mpr hn)
    unfold val at hx hy
    linarith
  subst y
  exact ⟨he.same hg h₁ a b A B,hf.same ht h₂ c d C D⟩

open scoped Classical in
def pairs (E : Finset Seg) := (E ×ˢ E).filter fun w => Across w.1 w.2

theorem mem_pairs : (e,f) ∈ pairs E ↔ e ∈ E ∧ f ∈ E ∧ Across e f := by
  simp [pairs,and_assoc]

theorem pairs_bound (hp : ∀ e ∈ E, Proper P e) (hl : ∀ e ∈ E, e.l ∈ L) :
    (pairs E).card ≤ L.card^2 := by
  let s := fun w : Seg × Seg => (w.1.l,w.2.l)
  have hi : Set.InjOn s ↑(pairs E) := by
    rintro ⟨e,f⟩ ha ⟨g,t⟩ hb hw
    obtain ⟨he,hf,h⟩ := mem_pairs.mp ha
    obtain ⟨hg,ht,h'⟩ := mem_pairs.mp hb
    exact Prod.ext_iff.mpr (h.inject h' (hp _ he) (hp _ hf) (hp _ hg) (hp _ ht)
      (congrArg Prod.fst hw) (congrArg Prod.snd hw))
  have hs : (pairs E).image s ⊆ L ×ˢ L := by
    intro u hu
    obtain ⟨⟨e,f⟩,he,rfl⟩ := mem_image.mp hu
    obtain ⟨he,hf,_⟩ := mem_pairs.mp he
    exact mem_product.mpr ⟨hl _ he,hl _ hf⟩
  rw [←card_image_of_injOn hi,pow_two,←card_product]
  exact card_le_card hs

theorem basic (hp : ∀ e ∈ E, Proper P e) : E.card ≤ 3*P.card + (pairs E).card := by
  let B := (pairs E).image Prod.fst
  have hc : Clear (E \ B) := by
    intro e he f hf hh
    obtain ⟨he,hn⟩ := mem_sdiff.mp he
    exact hn (mem_image.mpr ⟨(e,f),mem_pairs.mpr ⟨he,(mem_sdiff.mp hf).1,hh⟩,rfl⟩)
  have h := linear (fun _ he => hp _ (mem_sdiff.mp he).1) hc
  have hp' : B.card ≤ (pairs E).card := card_image_le
  have hs : E ⊆ E \ B ∪ B := fun e he => mem_union.mpr
    ((em (e ∈ B)).symm.imp_left (fun h => mem_sdiff.mpr ⟨he,h⟩))
  have := (card_le_card hs).trans (card_union_le ..)
  omega


theorem induced (hp : ∀ e ∈ E, Proper P e) (X : Finset ℂ) :
    (keep E ends X).card ≤ 3*(keep P (fun x => {x}) X).card +
      (keep (pairs E) (fun t => ends t.1 ∪ ends t.2) X).card := by
  have h : ∀ e ∈ keep E ends X, Proper (keep P (fun x => {x}) X) e := by
    intro e he
    obtain ⟨he,hn⟩ := mem_filter.mp he
    have hs := hp _ he
    have hl : Disjoint X {e.a} := hn.mono_right (by simp [ends])
    have hr : Disjoint X {e.b} := hn.mono_right (by simp [ends])
    exact ⟨mem_filter.mpr ⟨hs.left,hl⟩,mem_filter.mpr ⟨hs.right,hr⟩,hs.start,hs.stop,hs.lt,
      fun p hp => hs.none p (mem_filter.mp hp).1⟩
  apply (basic h).trans
  refine Nat.add_le_add_left (card_le_card ?_) _
  rintro ⟨e,f⟩ ht
  obtain ⟨he,hf,ha⟩ := mem_pairs.mp ht
  obtain ⟨he,hm⟩ := mem_filter.mp he
  obtain ⟨hf,hn⟩ := mem_filter.mp hf
  exact mem_filter.mpr ⟨mem_pairs.mpr ⟨he,hf,ha⟩,disjoint_union_right.mpr ⟨hm,hn⟩⟩

theorem crossing (hk : 0 < k) (hp : ∀ e ∈ E, Proper P e) (hl : ∀ e ∈ E, e.l ∈ L) :
    k^2*E.card ≤ 3*k^3*P.card + L.card^2 := by
  apply le_trans _ (Nat.add_le_add_left (pairs_bound hp hl) _)
  apply crossing_mean hk E P (pairs E) (P := P) ends (fun x => {x})
    (fun t => ends t.1 ∪ ends t.2) (fun e he => (hp _ he).ends_pair)
    (fun x hx => ⟨singleton_subset_iff.mpr hx,card_singleton _⟩) _ (fun X _ => induced hp X)
  rintro ⟨e,f⟩ ht
  obtain ⟨he,hf,h⟩ := mem_pairs.mp ht
  exact h.support (hp _ he) (hp _ hf)

end ST

end Directions
