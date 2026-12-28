module

public import Directions.Conic.LoomGates

/-!
Most labels in a filled interval are endpoints of interior marks.
A single representative in each fixed group and a single branch per
conic already suffice for the crossing argument.
-/

@[expose] public section
noncomputable section
open Finset Complex
open scoped Classical

namespace Directions.Wiring.Sectors

open Observers Sweep Sweep.Equation
variable {P X Y A B V U T : Finset ℂ} {x y z : ℂ} {a b c r t : ℝ} {k i j : ℕ} {d : Bool}
    {f : Branch} {G : Finset ℝ} {e e' : ℂ × ℂ}

def stroke (P X : Finset ℂ) (d : Bool) (k : ℕ) :=
  let T := track P X d
  (T ×ˢ T).filter fun e => Wrap P X e.1 e.2 ∧ sector T k e.1 = sector T k e.2

theorem in_stroke :
    e ∈ stroke P X d k ↔ e.1 ∈ track P X d ∧ e.2 ∈ track P X d ∧
      Wrap P X e.1 e.2 ∧ sector (track P X d) k e.1 = sector (track P X d) k e.2 := by
  simp [stroke,and_assoc]

def marks (P X : Finset ℂ) (k : ℕ) :=
  (stroke P X false k).image Prod.fst ∪ (stroke P X true k).image Prod.fst

theorem in_marks : x ∈ marks P X k ↔ ∃ d y, (x,y) ∈ stroke P X d k := by
  constructor
  · intro hx
    rcases mem_union.mp hx with h|h
    · obtain ⟨e,he,rfl⟩ := mem_image.mp h
      exact ⟨false,e.2,he⟩
    obtain ⟨e,he,rfl⟩ := mem_image.mp h
    exact ⟨true,e.2,he⟩
  rintro ⟨d,y,he⟩
  cases d
  · exact mem_union_left _ (mem_image_of_mem Prod.fst he)
  exact mem_union_right _ (mem_image_of_mem Prod.fst he)

theorem marks_sub (P X : Finset ℂ) (k : ℕ) : marks P X k ⊆ X := by
  intro x hx
  obtain ⟨_,_,h⟩ := in_marks.mp hx
  exact (on_track.mp (in_stroke.mp h).1).1

theorem unmarked_sector (hp : Regular P) (hf : Full P X) (ht : T ⊆ track P X d)
    (hc : T ⊆ clip P t a b) (hl : clip P t a b ⊆ X) (hr : Set.InjOn (level t) ↑P)
    (hd : Disjoint T (marks P X k))
    (hs : ∀ x ∈ T, sector (track P X d) k x = i) : T.card ≤ 16 := by
  by_contra! hn
  obtain ⟨x,hx,y,hy,hw⟩ :=
    wrap_exists hp hf (show T ⊆ X from fun _ h => hl (hc h)) hr hn (by
      intro x hx y hy z hz h₀ h₁
      exact hl (in_clip.mpr ⟨hz,(in_clip.mp (hc hx)).2.1.trans h₀,
        h₁.trans (in_clip.mp (hc hy)).2.2⟩))
  exact disjoint_left.mp hd hx (in_marks.mpr ⟨d,y,
    in_stroke.mpr ⟨ht hx,ht hy,hw,(hs x hx).trans (hs y hy).symm⟩⟩)

theorem unmarked_clip (hp : Regular P) (hf : Full P X) (hk : 0 < k)
    (hl : clip P t a b ⊆ X) (hr : Set.InjOn (level t) ↑P) :
    (clip P t a b \ marks P X k).card ≤ 5024*((clip P t a b).card / k + 2) + 2 := by
  let W := clip P t a b \ marks P X k
  have hw : W ⊆ clip P t a b := sdiff_subset
  obtain ⟨d,hd⟩ := pick_track hp hf (hw.trans hl)
  let T := W ∩ track P X d
  have ht : T ⊆ track P X d := inter_subset_right
  have hc : T ⊆ clip P t a b := inter_subset_left.trans hw
  let g := sector (track P X d) k
  have hh (i) (_ : i ∈ T.image g) : (T.filter fun x => g x = i).card ≤ 16 := by
    have hs : T.filter (fun x => g x = i) ⊆ T := filter_subset .. 
    apply unmarked_sector hp hf (hs.trans ht) (hs.trans hc) hl hr _ (i:=i)
      (fun _ h => (mem_filter.mp h).2)
    exact disjoint_left.mpr fun _ h => (mem_sdiff.mp (mem_inter.mp (hs h)).1).2
  have h₀ := fiber_count (g:=g) (W:=T) (fun x h => mem_image_of_mem _ h) hh
  have h₁ := rail_count hf hk ht hc
  change W.card ≤ 2*T.card+2 at hd
  change (T.image g).card ≤ _ at h₁
  change W.card ≤ _
  omega

def sitesOn (P X : Finset ℂ) (d : Bool) (k : ℕ) :=
  (stroke P X d k).image fun e => sector (track P X d) k e.1

def representative (P X : Finset ℂ) (d : Bool) (k i : ℕ) : ℂ × ℂ :=
  if h : i ∈ sitesOn P X d k then (mem_image.mp h).choose else (0,0)

theorem repr_spec (hi : i ∈ sitesOn P X d k) :
    representative P X d k i ∈ stroke P X d k ∧
    sector (track P X d) k (representative P X d k i).1 = i := by
  rw [representative,dite_eq_left hi]
  exact (mem_image.mp hi).choose_spec

def delegates (P X : Finset ℂ) (d : Bool) (k : ℕ) :=
  (sitesOn P X d k).image (representative P X d k)

theorem delegate_size (P X : Finset ℂ) (d : Bool) (k : ℕ) :
    (delegates P X d k).card = (sitesOn P X d k).card := by
  apply card_image_of_injOn
  intro i hi j hj h
  exact (repr_spec hi).2.symm.trans ((congrArg (fun e : ℂ × ℂ =>
    sector (track P X d) k e.1) h).trans (repr_spec hj).2)

theorem delegates_sub (P X : Finset ℂ) (d : Bool) (k : ℕ) :
    delegates P X d k ⊆ stroke P X d k := by
  intro e he
  obtain ⟨i,hi,rfl⟩ := mem_image.mp he
  exact (repr_spec hi).1

theorem one_delegate (he : e ∈ delegates P X d k) (hf : e' ∈ delegates P X d k)
    (h : sector (track P X d) k e.1 = sector (track P X d) k e'.1) : e=e' := by
  obtain ⟨i,hi,rfl⟩ := mem_image.mp he
  obtain ⟨j,hj,rfl⟩ := mem_image.mp hf
  exact congrArg _ ((repr_spec hi).2.symm.trans (h.trans (repr_spec hj).2))

def election (P X : Finset ℂ) (k : ℕ) :=
  decide ((delegates P X false k).card ≤ (delegates P X true k).card)

def picked (P X : Finset ℂ) (k : ℕ) := delegates P X (election P X k) k
def railOf (P X : Finset ℂ) (k : ℕ) := rail (formula P X) (election P X k)

theorem election_max (P X : Finset ℂ) (k : ℕ) (d : Bool) :
    (delegates P X d k).card ≤ (picked P X k).card := by
  unfold picked election
  by_cases h : (delegates P X false k).card ≤ (delegates P X true k).card
  · cases d <;> simp [h]
  cases d <;> simp [h];omega

theorem marks_le (P X : Finset ℂ) (hk : 0 < k) :
    (marks P X k).card ≤ 2 * k * (picked P X k).card := by
  have hs (d : Bool) :
      ((stroke P X d k).image Prod.fst).card ≤ (picked P X k).card*k := by
    let T := (stroke P X d k).image Prod.fst
    let g := sector (track P X d) k
    have h (x) (hx : x ∈ T) : x ∈ track P X d ∧ g x ∈ sitesOn P X d k := by
      obtain ⟨e,he,rfl⟩ := mem_image.mp hx
      exact ⟨(in_stroke.mp he).1,mem_image_of_mem (fun e : ℂ × ℂ => g e.1) he⟩
    have hh (i) (_ : i ∈ sitesOn P X d k) : (T.filter fun x => g x = i).card ≤ k :=
      sector_size hk (i:=i) (fun x hx => (h x (mem_filter.mp hx).1).1)
        (fun _ hx => (mem_filter.mp hx).2)
    apply le_trans (fiber_count (g:=g) (W:=T) (D:=sitesOn P X d k) (fun x hx => (h x hx).2) hh)
    rw [← delegate_size]
    exact Nat.mul_le_mul_right k (election_max P X k d)
  exact le_trans ((card_union_le ..).trans (Nat.add_le_add (hs false) (hs true))) (by
    rw [two_mul,add_mul,mul_comm k])

theorem from_picked (he : e ∈ picked P X k) :
    e.1 ∈ X ∧ e.2 ∈ X ∧ e.1.re < e.2.re ∧
      IsHit (railOf P X k) e.1 ∧ IsHit (railOf P X k) e.2 := by
  obtain ⟨hx,hy,⟨_,_,hw⟩,_⟩ := in_stroke.mp (delegates_sub _ _ _ _ he)
  exact ⟨(on_track.mp hx).1,(on_track.mp hy).1,hw.span,(on_track.mp hx).2,(on_track.mp hy).2⟩

theorem picked_repeats (hp : Regular P) (Z : Finset (Finset ℂ)) (e : ℂ × ℂ) (k : ℕ) :
    (Z.filter fun X => e ∈ picked P X k).card ≤ 12 := by
  apply le_trans _ ((wrap_bound hp Z e.1 e.2).trans (show 2 ≤ 12 by decide))
  apply card_le_card
  intro X hx
  obtain ⟨hx,he⟩ := mem_filter.mp hx
  exact mem_filter.mpr ⟨hx,(in_stroke.mp (delegates_sub _ _ _ _ he)).2.2.1⟩

theorem picked_origin (he : e ∈ picked P X k) (hf : e' ∈ picked P X k)
    (h : e.1=e'.1) : e=e' :=
  one_delegate he hf (by rw [h])

theorem picked_follow (he : e ∈ picked P X k) (hf : e' ∈ picked P X k)
    (h : e.1.re < e'.1.re) : e.2.re ≤ e'.1.re := by
  let T := track P X (election P X k)
  by_contra! hn
  have hh := (sector_mono T k h.le).antisymm
    ((sector_mono T k hn.le).trans_eq (in_stroke.mp (delegates_sub _ _ _ _ he)).2.2.2.symm)
  exact h.ne (congrArg (fun e : ℂ × ℂ => e.1.re) (one_delegate he hf hh))
end Directions.Wiring.Sectors
