module

public import Directions.Conic.LoomDensity

/-!
Extracting an interval protected by any complete rectangle. No restriction
on the rest of the wiring is required. Choose simultaneous exchanges,
put aside a left set and a right set, and inspect the middle.
-/

@[expose] public section
noncomputable section
open Finset
open scoped Classical

namespace Directions.Wiring.Sectors

open Observers
variable {P A B X V U T W : Finset ℂ} {i j t k u r s C : ℕ} {x y z : ℂ}
    {G L M R : Finset (ℂ × ℂ)} {e f g : ℂ × ℂ}

def inside (P U V : Finset ℂ) (t : ℕ) := P.filter fun z =>
  (∀ x ∈ U, place P t x < place P t z) ∧ (∀ y ∈ V, place P t z < place P t y)

theorem inside_span (hp : Regular P) (t : ℕ) (U V : Finset ℂ) :
    ∃ α, Set.InjOn (level α) ↑P ∧ Span P (inside P U V t) α := by
  obtain ⟨α,h⟩ := hp.ordered t
  have he (x) (hx : x ∈ P) (y) (hy : y ∈ P) (hl : level α x ≤ level α y) :
      place P t x ≤ place P t y :=
    le_of_not_gt fun hh => hl.not_gt ((h y hy x hx).mp ((rank_lt_iff hp hy hx).mp hh))
  refine ⟨α,?_,filter_subset ..,?_⟩
  · intro x hx y hy hh
    exact hp.place_inj t hx hy ((he _ hx _ hy hh.le).antisymm (he _ hy _ hx hh.ge))
  intro x hx y hy z hz h₁ h₂
  obtain ⟨hx,hx₁,_⟩ := mem_filter.mp hx
  obtain ⟨hy,_,hy₂⟩ := mem_filter.mp hy
  exact mem_filter.mpr ⟨hz,fun _ ha => (hx₁ _ ha).trans_le (he _ hx _ hz h₁),
    fun _ hb => (he _ hz _ hy h₂).trans_lt (hy₂ _ hb)⟩

theorem inside_hull (hp : Regular P) (ha : U ⊆ P) (hb : V ⊆ P)
    (hc : ∀ x ∈ U, ∀ y ∈ V, meeting P i j x y) (hit : i ≤ t) (htj : t ≤ j) :
    inside P U V t ⊆ hull P U V i j := by
  intro z hz
  obtain ⟨hz,hl,hr⟩ := mem_filter.mp hz
  by_cases hh : ∀ x ∈ U, place P j z < place P j x
  · apply mem_union_right _
    refine mem_filter.mpr ⟨hz,?_⟩
    intro x hx
    obtain ⟨hs,h₁,h₂⟩ := (meeting_iff hp (ha hx) hz htj).mpr ⟨hl _ hx,hh _ hx⟩
    exact ⟨hs,hit.trans h₁,h₂⟩
  push Not at hh
  obtain ⟨x,hx,hx'⟩ := hh
  apply mem_union_left _
  refine mem_filter.mpr ⟨hz,?_⟩
  intro y hy
  have he := ((meeting_iff hp (ha hx) (hb hy) (hit.trans htj)).mp (hc _ hx _ hy)).2
  obtain ⟨hs,h₁,h₂⟩ := (meeting_iff hp hz (hb hy) htj).mpr ⟨hr _ hy,he.trans_le hx'⟩
  exact ⟨hs,hit.trans h₁,h₂⟩

theorem thirds {α : Type*} [Inhabited α] [DecidableEq α] {G : Finset α} {f : α → ℤ}
    (hi : Set.InjOn f ↑G) (hk : 3*k ≤ G.card) :
    ∃ L ⊆ G, ∃ M ⊆ G, ∃ R ⊆ G, L.card=k ∧ M.card=k ∧ R.card=k ∧
      (∀ x ∈ L, ∀ y ∈ M, f x < f y) ∧ (∀ y ∈ M, ∀ z ∈ R, f y < f z) := by
  let Y := G.image f
  have hc : Y.card = G.card := card_image_of_injOn hi
  have hh : ∀ i, ∀ he : i < G.card, ∃ x ∈ G, f x = Y.orderEmbOfFin hc ⟨i,he⟩ :=
    fun i he => mem_image.mp (Y.orderEmbOfFin_mem hc ⟨i,he⟩)
  choose! v hv he using hh
  have hlt (l m : ℕ) (hl : l < m) (hm : m < G.card) : f (v l) < f (v m) := by
    rw [he _ (hl.trans hm),he _ hm]
    exact (Y.orderEmbOfFin hc).strictMono hl
  let E (a : ℕ) := (Ico a (a+k)).image v
  have hs (a) (ha : a+k ≤ G.card) : E a ⊆ G ∧ (E a).card = k := by
    refine ⟨image_subset_iff.mpr (fun i h => hv _ ((mem_Ico.mp h).2.trans_le ha)),?_⟩
    have hj : Set.InjOn v ↑(Ico a (a+k)) := by
      intro l hl m hm e
      rcases lt_trichotomy l m with hh|hh|hh
      · exact ((hlt _ _ hh ((mem_Ico.mp hm).2.trans_le ha)).ne (congrArg f e)).elim
      · exact hh
      exact ((hlt _ _ hh ((mem_Ico.mp hl).2.trans_le ha)).ne (congrArg f e.symm)).elim
    unfold E
    rw [card_image_of_injOn hj,Nat.card_Ico]
    omega
  have he (a) (ha : a+k+k ≤ G.card) : ∀ x ∈ E a, ∀ y ∈ E (a+k), f x < f y := by
    intro x hx y hy
    obtain ⟨l,hl,rfl⟩ := mem_image.mp hx
    obtain ⟨m,hm,rfl⟩ := mem_image.mp hy
    exact hlt _ _ ((mem_Ico.mp hl).2.trans_le (mem_Ico.mp hm).1)
      ((mem_Ico.mp hm).2.trans_le ha)
  obtain ⟨h₀,h₁⟩ := hs 0 (by omega)
  obtain ⟨h₂,h₃⟩ := hs (0+k) (by omega)
  obtain ⟨h₄,h₅⟩ := hs (0+k+k) (by omega)
  exact ⟨_,h₀,_,h₂,_,h₄,h₁,h₃,h₅,he _ (by omega),he _ (by omega)⟩

structure Packet (P A B : Finset ℂ) (i j : ℕ) : Prop where
  left : A ⊆ P
  right : B ⊆ P
  meet : ∀ x ∈ A, ∀ y ∈ B, meeting P i j x y

namespace Packet
variable (h : Packet P A B i j) (hp : Regular P)
include h hp

theorem info (he : e ∈ sameTime P A B t) :
    e.1 ∈ A ∧ e.2 ∈ B ∧ Edge P t e.1 e.2 ∧ place P t e.2=place P t e.1 + 1 := by
  obtain ⟨he,hh⟩ := mem_filter.mp he
  obtain ⟨hx,hy⟩ := mem_product.mp he
  have hl := (h.meet _ hx _ hy).1
  have hw : Edge P t e.1 e.2 :=
    ⟨h.left hx,h.right hy,ne_of_apply_ne _ hl.ne,hh⟩
  exact ⟨hx,hy,hw,(hp.right_step hw hl).2.2⟩

theorem fi (t : ℕ) : Set.InjOn (Prod.fst : ℂ × ℂ → ℂ) ↑(sameTime P A B t) := by
  intro e he f hf h₀
  have hh := (h.info hp he).2.2.1
  rw [h₀] at hh
  exact Prod.ext h₀ (hp.unique hh (h.info hp hf).2.2.1)

theorem si (t : ℕ) : Set.InjOn (Prod.snd : ℂ × ℂ → ℂ) ↑(sameTime P A B t) := by
  intro e he f hf h₀
  have hh := (h.info hp he).2.2.1.flip
  rw [h₀] at hh
  exact Prod.ext (hp.unique hh (h.info hp hf).2.2.1.flip) h₀

theorem section_rows (hg : G ⊆ sameTime P A B t) :
    G.image Prod.fst ⊆ A ∧ G.image Prod.snd ⊆ B ∧
    (G.image Prod.fst).card = G.card ∧ (G.image Prod.snd).card = G.card :=
  ⟨image_subset_iff.mpr (fun _ he => (h.info hp (hg he)).1),
    image_subset_iff.mpr (fun _ he => (h.info hp (hg he)).2.1),
    card_image_of_injOn ((h.fi hp t).mono (coe_subset.mpr hg)),
    card_image_of_injOn ((h.si hp t).mono (coe_subset.mpr hg))⟩

theorem center (_hl : L ⊆ sameTime P A B t) (hm : M ⊆ sameTime P A B t)
    (hr : R ⊆ sameTime P A B t)
    (h₀ : ∀ e ∈ L, ∀ f ∈ M, place P t e.1 < place P t f.1)
    (h₁ : ∀ f ∈ M, ∀ g ∈ R, place P t f.1 < place P t g.1) :
    let W := inside P (L.image Prod.fst) (R.image Prod.snd) t
    M.image Prod.fst ⊆ W ∧ M.image Prod.snd ⊆ W := by
  have hv (f : ℂ × ℂ) (hf : f ∈ M) :
      let W := inside P (L.image Prod.fst) (R.image Prod.snd) t
      f.1 ∈ W ∧ f.2 ∈ W := by
    obtain ⟨_,_,hf₀,hf₁⟩ := h.info hp (hm hf)
    have left (x) (hx : x ∈ L.image Prod.fst) : place P t x < place P t f.1 := by
      obtain ⟨e,he,rfl⟩ := mem_image.mp hx
      exact h₀ _ he _ hf
    have right (y) (hy : y ∈ R.image Prod.snd) : place P t f.2 < place P t y := by
      obtain ⟨g,hg,rfl⟩ := mem_image.mp hy
      rw [hf₁,(h.info hp (hr hg)).2.2.2]
      exact add_lt_add_left (h₁ _ hf _ hg) _
    have he : place P t f.1 < place P t f.2 := by omega
    exact ⟨mem_filter.mpr ⟨hf₀.fst,left,fun _ hy => he.trans (right _ hy)⟩,
      mem_filter.mpr ⟨hf₀.snd,fun _ hx => (left _ hx).trans he,right⟩⟩
  exact ⟨image_subset_iff.mpr (fun _ hf => (hv _ hf).1),
    image_subset_iff.mpr (fun _ hf => (hv _ hf).2)⟩

theorem extraction (ht : i ≤ t) (ht' : t ≤ j)
    (hk : 3*k ≤ (sameTime P A B t).card) :
    ∃ U ⊆ A, ∃ V ⊆ B, U.card = k ∧ V.card = k ∧
      ∃ W α, Set.InjOn (level α) ↑P ∧ Span P W α ∧ W ⊆ hull P U V i j ∧
        k ≤ (W ∩ A).card ∧ k ≤ (W ∩ B).card := by
  let f := fun e : ℂ × ℂ => place P t e.1
  have hi : Set.InjOn f ↑(sameTime P A B t) := by
    intro e he g hg hl
    exact h.fi hp _ he hg (hp.place_inj _ (h.info hp he).2.2.1.fst (h.info hp hg).2.2.1.fst hl)
  obtain ⟨L,hL,M,hM,R,hR,hl,hm,hr,h₁,h₂⟩ := thirds hi hk
  obtain ⟨hu,_,hu',_⟩ := h.section_rows hp hL
  obtain ⟨_,hv,_,hv'⟩ := h.section_rows hp hR
  obtain ⟨ha,hb,ha',hb'⟩ := h.section_rows hp hM
  obtain ⟨h₃,h₄⟩ := h.center hp hL hM hR h₁ h₂
  obtain ⟨α,hα,hs⟩ := inside_span hp t (L.image Prod.fst) (R.image Prod.snd)
  refine ⟨_,hu,_,hv,hu'.trans hl,hv'.trans hr,_,α,hα,hs,
    inside_hull hp (hu.trans h.left) (hv.trans h.right)
      (fun _ hx _ hy => h.meet _ (hu hx) _ (hv hy)) ht ht',?_,?_⟩
  · exact (ha'.trans hm).ge.trans (card_le_card (subset_inter h₃ ha))
  exact (hb'.trans hm).ge.trans (card_le_card (subset_inter h₄ hb))
end Packet
end Directions.Wiring.Sectors
