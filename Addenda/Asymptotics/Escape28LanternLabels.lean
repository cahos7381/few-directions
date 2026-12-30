module

public import Lift30.Background.Rigidity.Escape28ClockDensity

/-!
# If microscopic companions persist, at least n direction labels are crowded
-/

@[expose] public section
noncomputable section

open Finset Directions.Grid Directions.Wiring Directions.Wiring.Sectors
open scoped Classical

namespace Directions.BandGap.Escape28.Clock

variable {P : Finset ℂ} {S : Finset ℝ} {x : ℂ} {η : ℝ} {D B g h K C : ℕ}

def broad (P : Finset ℂ) (B : ℕ) (x : ℂ) :=
  P.filter fun y => 1/(B:ℝ) ≤ |y.re-x.re|

def thick (P : Finset ℂ) (K : ℕ) (η : ℝ) :=
  (slopeSet P).filter fun d => K < (region (slopeSet P) P.card η d).card

def light (P : Finset ℂ) (B K : ℕ) (η : ℝ) (x : ℂ) :=
  (broad P B x).filter fun y => slope x y ∉ thick P K η

theorem light_card (hp : Wiring.Regular P) (hx : x ∈ P) (hb : 0 < B) (K : ℕ) (η : ℝ) :
    (broad P B x).card ≤ (light P B K η x).card+(thick P K η).card := by
  let U := broad P B x \ light P B K η x
  have hu (y) (hy : y ∈ U) : Wiring.Edge P (tick P x y) x y := by
    obtain ⟨hz,hs⟩ := mem_filter.mp (mem_sdiff.mp hy).1
    exact ⟨hx,hz,ne_of_apply_ne _ (real_span hb hs).symm,rfl⟩
  have hv : U.card ≤ (thick P K η).card := by
    apply card_le_card_of_injOn (slope x)
    · intro y hy
      obtain ⟨hm,hh⟩ := mem_sdiff.mp hy
      exact of_not_not (fun h => hh (mem_filter.mpr ⟨hm,h⟩))
    intro y hy z hz he
    have he' := hu y hy
    unfold tick at he'
    rw [he] at he'
    exact hp.unique he' (hu z hz)
  have hs : light P B K η x ⊆ broad P B x := filter_subset ..
  have ht : U.card+(light P B K η x).card=(broad P B x).card := card_sdiff_add_card_eq_card hs
  omega

def marked_edges (P : Finset ℂ) (B C K : ℕ) (η : ℝ) :=
  (Sectors.pairs P).filter (Tagged P B C K η)

theorem ordered_left (hp : Wiring.Regular P) (hb : 0 < B)
    (C K : ℕ) (η : ℝ) :
    (∑ x ∈ P.filter (short P C), (light P B K η x).card) ≤
      2*(marked_edges P B C K η).card := by
  let A := P.filter (short P C)
  let E := marked_edges P B C K η
  let F := E ∪ E.image Prod.swap
  let U := A.biUnion fun x => (light P B K η x).image fun y => (x,y)
  have hs : U ⊆ F := by
    intro e he
    obtain ⟨x,hx,hz⟩ := mem_biUnion.mp he
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hz
    obtain ⟨hx,hm⟩ := mem_filter.mp hx
    obtain ⟨hy,hn⟩ := mem_filter.mp hy
    obtain ⟨hy,hl⟩ := mem_filter.mp hy
    have he : Wiring.Edge P (tick P x y) x y :=
      ⟨hx,hy,ne_of_apply_ne _ (real_span hb hl).symm,rfl⟩
    have hg : (region (slopeSet P) P.card η (slope x y)).card ≤ K := by
      by_contra! h
      exact hn (mem_filter.mpr ⟨he.mem,h⟩)
    rcases lt_or_gt_of_ne (hp.re_ne hx hy he.ne) with ht|ht
    · rw [abs_of_pos (sub_pos.mpr ht)] at hl
      exact mem_union_left _ (mem_filter.mpr
        ⟨mem_filter.mpr ⟨mem_product.mpr ⟨hx,hy⟩,ht⟩,hl,Or.inl hm,hg⟩)
    rw [abs_sub_comm,abs_of_pos (sub_pos.mpr ht)] at hl
    rw [slope_symm] at hg
    exact mem_union_right _ (mem_image.mpr ⟨(y,x),mem_filter.mpr
      ⟨mem_filter.mpr ⟨mem_product.mpr ⟨hy,hx⟩,ht⟩,hl,Or.inr hm,hg⟩,rfl⟩)
  have hu : U.card = ∑ x ∈ A, (light P B K η x).card := by
    unfold U
    rw [card_biUnion]
    · exact sum_congr rfl fun x _ => card_image_of_injective _ (fun y z h => congrArg Prod.snd h)
    intro x _ y _ hne
    apply disjoint_left.mpr
    intro e hx hy
    obtain ⟨u,_,he⟩ := mem_image.mp hx
    obtain ⟨v,_,he'⟩ := mem_image.mp hy
    exact hne (congrArg Prod.fst (he.trans he'.symm))
  rw [← hu]
  exact ((card_le_card hs).trans (card_union_le ..)).trans
    ((Nat.add_le_add_left (show (E.image Prod.swap).card ≤ E.card from card_image_le) E.card).trans_eq
      (by unfold E; ring))

theorem crowded_labels (hd : 2 ≤ D) (hb : 0 < B) (hg : 0 < g) (hh : 0 < h)
    (C K : ℕ) (hη : 0 < η) :
    ∃ N : ℕ, ∀ P : Finset ℂ, Wiring.Regular P → Bounded P B → N ≤ P.card →
      (lines P).card ≤ D*P.card → ¬ Chief P D →
      P.card ≤ h*(P.filter (short P C)).card →
      (∀ x ∈ P, 2*g*P.card ≤ 2*g*(broad P B x).card+P.card) →
      g*P.card ≤ g*(thick P K η).card+P.card := by
  obtain ⟨N,hN⟩ := short_sparse hd hb (show 0 < 4*g*h by positivity) C K hη
  refine ⟨N+1,fun P hp hP hn hm hc hs hx => ?_⟩
  let A := P.filter (short P C)
  let E := marked_edges P B C K η
  have h₁ := hN P hp hP (by omega) hm hc E (filter_subset ..) (fun _ ht => (mem_filter.mp ht).2)
  by_contra! hj
  have ht (x) (h : x ∈ A) : P.card ≤ 2*g*(light P B K η x).card := by
    have hx' := (mem_filter.mp h).1
    linarith only [hj,hx x hx',Nat.mul_le_mul_left (2*g) (light_card hp hx' hb K η)]
  have hv : A.card*P.card ≤ 2*g*(2*E.card) := by
    apply le_trans _ (Nat.mul_le_mul_left _ (ordered_left hp hb C K η))
    rw [mul_sum,← smul_eq_mul,← sum_const]
    exact sum_le_sum ht
  change 4*g*h*E.card < P.card^2 at h₁
  change P.card ≤ h*A.card at hs
  linarith only [Nat.mul_le_mul_right P.card hs,Nat.mul_le_mul_left h hv,h₁]

end Directions.BandGap.Escape28.Clock
