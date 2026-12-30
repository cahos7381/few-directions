module

public import Addenda.Asymptotics.Power28Panel

/-!
# Charging missed directions separately in each short-pair row
-/

@[expose] public section
noncomputable section

open Finset Complex
open scoped Classical

namespace Directions.BandGap.Escape28.Power28

open Wiring.Sectors

variable {P D A T W : Finset ℂ} {B q t u r s : ℝ} {a b K U : ℕ} {x y : ℂ}

def omitted (P D A : Finset ℂ) :=
  A.biUnion fun x => ((P.erase x).filter fun y => fan x y ∈ D).image (Prod.mk x)

def nearbyRows (P A : Finset ℂ) (q : ℝ) :=
  A.biUnion fun x => (node P q x).image (Prod.mk x)

theorem omitted_size (hg : General P) (ha : A ⊆ P) (D : Finset ℂ) :
    (omitted P D A).card ≤ A.card*D.card := by
  apply card_biUnion_le.trans
  rw [← smul_eq_mul]
  apply sum_le_card_nsmul
  intro x hx
  apply card_image_le.trans
  apply card_le_card_of_injOn (fan x) (fun y hy => (mem_filter.mp hy).2)
  exact (hg.fan_injective (ha hx) (erase_subset x P) (notMem_erase x P)).mono
    (show ↑((P.erase x).filter fun y => fan x y ∈ D) ⊆ (↑(P.erase x) : Set ℂ)
      from coe_subset.mpr (filter_subset _ _))

theorem omission (hx : x ∈ A) (hy : y ∈ P) (hne : x ≠ y)
    (hd : fan x y ∈ D) : (x,y) ∈ omitted P D A :=
  mem_biUnion.mpr ⟨x,hx,mem_image.mpr ⟨y,mem_filter.mpr
    ⟨mem_erase.mpr ⟨hne.symm,hy⟩,hd⟩,rfl⟩⟩

theorem nearby_size (hu : Sparse P q U) (ha : A ⊆ P) :
    (nearbyRows P A q).card ≤ A.card*U := by
  apply card_biUnion_le.trans
  rw [← smul_eq_mul]
  exact sum_le_card_nsmul _ _ _ fun _ hx => card_image_le.trans (hu.ball (ha hx))

theorem partner_cover (h : Size q t) (hg : General P) (hw : W ⊆ P)
    (T : Finset ℂ) (K : ℕ) :
    let A := P \ weak P t K
    W ×ˢ A ⊆ front P (heavy P T q t K) W q t ∪
      (omitted P (missing P T t) A).image Prod.swap ∪
      (nearbyRows P A q).image Prod.swap := by
  intro A
  rintro ⟨x,y⟩ he
  obtain ⟨hx,hy⟩ := mem_product.mp he
  obtain ⟨hyp,hyn⟩ := mem_sdiff.mp hy
  rcases le_or_gt (dist y x) q with hd|hd
  · exact mem_union_right _ (mem_image.mpr ⟨(y,x),
      mem_biUnion.mpr ⟨y,hy,mem_image.mpr ⟨x,mem_node.mpr ⟨hw hx,hd⟩,rfl⟩⟩,rfl⟩)
  apply mem_union_left
  have hne : y ≠ x := dist_pos.mp (h.pos.trans hd)
  by_cases hm : code (x-y) ∈ caps (codes P) T t
  · obtain ⟨d,hd',hc⟩ := mem_biUnion.mp hm
    have hp : (x,y) ∈ packet P q t d := by
      rw [dist_comm,dist_eq_norm] at hd
      exact mem_edges.mpr ⟨mem_long.mpr ⟨⟨hw hx,hyp,hne.symm⟩,hd⟩,hc⟩
    have hk : d ∈ heavy P T q t K :=
      mem_filter.mpr ⟨hd',lt_of_not_ge fun hv => hyn (h.both hg hp hv).2⟩
    exact mem_union_left _ (mem_inter.mpr ⟨mem_product.mpr ⟨hx,hyp⟩,
      mem_biUnion.mpr ⟨d,hk,hp⟩⟩)
  exact mem_union_right _ (mem_image.mpr ⟨(y,x),omission hy (hw hx) hne
    (mem_sdiff.mpr ⟨code_sub_mem (hw hx) hyp hne.symm,hm⟩),rfl⟩)

theorem strong (h : Size q t) (hs : Slack P B a q) (hw : W ⊆ P)
    (hW : P.card ≤ 2*a*W.card) (hu : Sparse P q U) (hu' : 8*a*U ≤ P.card)
    (hm : 8*a*(missing P T t).card ≤ P.card)
    (hf : b*(front P (heavy P T q t K) W q t).card ≤ 4*P.card^2) :
    b*(P \ weak P t K).card ≤ 16*a*P.card := by
  let A := P \ weak P t K
  have ha : A ⊆ P := sdiff_subset
  have hc := (card_le_card (partner_cover h hs.general hw T K)).trans (card_union_le ..)
  have he := hc.trans (Nat.add_le_add (card_union_le ..) card_image_le)
  have he' := he.trans (Nat.add_le_add (Nat.add_le_add_left
    (card_image_le.trans (omitted_size hs.general ha _)) _) (nearby_size hu ha))
  rw [card_product] at he'
  change b*A.card ≤ _
  apply Nat.le_of_mul_le_mul_left _ hs.size
  linarith only [Nat.mul_le_mul_left (8*a*b) he',Nat.mul_le_mul_right (b*A.card) hW,
    Nat.mul_le_mul_left (b*A.card) hu',Nat.mul_le_mul_left (b*A.card) hm,
    Nat.mul_le_mul_left a hf]

theorem sound (h : Size q t) (ha : A ⊆ W) (hw : W ⊆ P) (hx : x ∈ A)
    (hy : y ∈ P \ node P q x)
    (he : (x,y) ∉ front P (heavy P T q t K) W q t ∪ omitted P (missing P T t) A) :
    fan x y ∈ caps (codes P) (light P T q t K) t := by
  obtain ⟨hy,hnot⟩ := mem_sdiff.mp hy
  have hd : q < dist x y := lt_of_not_ge fun hd => hnot (mem_node.mpr ⟨hy,hd⟩)
  have hn := dist_pos.mp (h.pos.trans hd)
  have hm : fan x y ∈ caps (codes P) T t := by
    by_contra hn'
    exact he (mem_union_right _ (omission hx hy hn
      (mem_sdiff.mpr ⟨code_sub_mem hy (hw (ha hx)) hn.symm,hn'⟩)))
  obtain ⟨d,hd',hc⟩ := mem_biUnion.mp hm
  refine mem_biUnion.mpr ⟨d,mem_filter.mpr ⟨hd',?_⟩,hc⟩
  by_contra! hq
  have hp : (x,y) ∈ packet P q t d := by
    rw [dist_eq_norm] at hd
    rw [fan,code_sub_swap] at hc
    exact mem_edges.mpr ⟨mem_long.mpr ⟨⟨hw (ha hx),hy,hn⟩,hd⟩,hc⟩
  exact he (mem_union_left _ (mem_inter.mpr ⟨mem_product.mpr ⟨ha hx,hy⟩,
    mem_biUnion.mpr ⟨d,mem_filter.mpr ⟨hd',hq⟩,hp⟩⟩))

theorem near (h : Size q t) (hs : Slack P B a q) (hw : W ⊆ P)
    (hc : ¬Chief P 2) (ht : T ⊆ codes P)
    (hu : Sparse P q U) (hu' : 8*a*U ≤ P.card)
    (hm : 8*a*(missing P T t).card ≤ P.card)
    (hf : b*(front P (heavy P T q t K) W q t).card ≤ 4*P.card^2)
    (hr : r ≤ t^2) (hn : recordLimit b K ≤ P.card) :
    b*(closeSet P r ∩ W).card ≤ 5*a*P.card := by
  let A := closeSet P r ∩ W
  have ha : A ⊆ W := inter_subset_right
  have hh : ∀ x ∈ A, ∃ y ∈ P, x ≠ y ∧ ‖y-x‖ ≤ t^2 := by
    intro x hx
    obtain ⟨y,hy,he,hxy⟩ := (mem_filter.mp (mem_inter.mp hx).1).2
    exact ⟨y,hy,he,hxy.trans hr⟩
  choose! s h₃ using hh
  have h₄ := all_rows hs.general h (ha.trans hw) (fun _ hx => hu.ball hx) h₃
    (fun _ hx _ hz he => sound (T := T) (K := K) h ha hw hx hz he)
  have h₅ := records_size hs.general hs.size hs.lines hc (library_size ht hs.lines q t K) hn s
  have h₆ : a*((codes P).card+2*U+(missing P T t).card)+P.card ≤ a*(2*P.card) := by
    linarith only [hs.margin,hm,hu',Nat.zero_le P.card]
  have he := (card_union_le (front P (heavy P T q t K) W q t)
    (omitted P (missing P T t) A)).trans (Nat.add_le_add_left
      (omitted_size hs.general (ha.trans hw) _) _)
  change b*A.card ≤ _
  apply Nat.le_of_mul_le_mul_left _ hs.size
  linarith only [Nat.mul_le_mul_left (a*b) h₄,Nat.mul_le_mul_left a h₅,
    Nat.mul_le_mul_left (b*A.card) h₆,Nat.mul_le_mul_left a hf,Nat.mul_le_mul_left (a*b) he]

end Directions.BandGap.Escape28.Power28

