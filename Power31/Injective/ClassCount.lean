/-
Few Directions Project. Apache-2.0.
-/
module

public import Power31.Injective.BandClasses

@[expose] public section
noncomputable section
open Finset Filter
open scoped Classical

namespace Directions.BandGap.Lift.Rank.Wild

open MeasureTheory Topology Function Average

namespace Drawing
variable {B : ℝ} {x : State B} {μ : Measure (State B)}

variable {z u : ℤ → ℝ} {i k j : ℤ}


open Rich.Witness

namespace Bands
variable {L : ℝ} {d m n K : ℕ} {J : Finset ℤ}
  {a b : labels x L} {p q r : people x L} {P : Finset (people x L)}

variable {C D : Class x L}

def InRanks (P : Finset (people x L)) (J : Finset ℤ) (m : ℕ) : Prop :=
  ∀ t ∈ J, ∀ p ∈ P, (system B).rank x t p ∈ Tail.axis m

theorem rank_mark (hx : Drawn x) (hr : InRanks P J m)
    (hC : C ∈ classes P J) (hp : p ∈ C.2) :
    (system B).rank x C.1 p ∈ Column.parts L (Column.row x C.1) m := by
  obtain ⟨q,_,he⟩ := partner hx hC hp
  refine mem_filter.mpr ⟨hr _ (shape hC).1 _ (inside hC hp),(system B).rank x C.1 q,?_⟩
  exact (Column.link_row x C.1 p q).mpr ⟨p.property,q.property,he⟩

theorem class_weight (hx : Drawn x) (hr : InRanks P J m) :
    Rich.Witness.weight (classes P J) Prod.snd ≤ ∑ t ∈ J, Column.load L x m t := by
  unfold Rich.Witness.weight Column.load
  rw [←card_sigma (σ:=fun _ : Class x L => people x L),
    ←card_sigma (σ:=fun _ : ℤ => ℤ)]
  apply card_le_card_of_injOn (fun z => ⟨z.1.1,(system B).rank x z.1.1 z.2⟩)
  · rintro ⟨C,p⟩ hp
    obtain ⟨hc,hp⟩ := mem_sigma.mp hp
    exact mem_sigma.mpr ⟨(shape hc).1,rank_mark hx hr hc hp⟩
  rintro ⟨C,p⟩ hp ⟨D,q⟩ hq he
  obtain ⟨hc,hp⟩ := mem_sigma.mp hp
  obtain ⟨hd,hq⟩ := mem_sigma.mp hq
  have h₁ : C.1.val = D.1.val := congrArg Sigma.fst he
  have h₂ : (system B).rank x C.1 p = (system B).rank x D.1 q :=
    congrArg (fun z : Σ _ : ℤ, ℤ => z.snd) he
  rw [h₁] at h₂
  have he' : p = q := Subtype.ext (((system B).bij x _).1 h₂)
  subst q
  have ht : C = D := same hx hc hd hp hq (Subtype.ext h₁)
  subst D
  rfl

theorem weight_bound (hx : Drawn x) (hP : ∀ p ∈ P, p.val ∈ Tail.axis m) :
    Rich.Witness.weight (classes P J) Prod.snd ≤ J.card * (2*m+1) := by
  have ht : P.card ≤ 2*m+1 := by
    rw [←Tail.size_axis]
    exact card_le_card_of_injOn Subtype.val (fun p hp => hP p hp) (Subtype.val_injective.injOn)
  apply le_trans _ (Nat.mul_le_mul_left J.card ht)
  exact tag_count J (fun C => C.1.val) (fun _ hC => (shape hC).1)
    (fun _ hC => inside hC) fun _ hC _ hD _ hp hp' he =>
      same hx hC hD hp hp' (Subtype.ext he)

def picture (Q : ℤ → ℂ) (C : Class x L) := C.2.image (fun p : people x L => Q p)

theorem picture_inj {Q : ℤ → ℂ} (hQ : Set.InjOn Q (Tail.axis m))
    (hP : ∀ p ∈ P, p.val ∈ Tail.axis m) :
    Set.InjOn (fun p : people x L => Q p) (P:Set (people x L)) :=
  fun _ hp _ hq he => Subtype.ext (hQ (hP _ hp) (hP _ hq) he)

theorem picture_size {Q : ℤ → ℂ} (hQ : Set.InjOn Q (Tail.axis m))
    (hP : ∀ p ∈ P, p.val ∈ Tail.axis m) (hC : C ∈ classes P J) :
    (picture Q C).card = C.2.card :=
  card_image_of_injOn ((picture_inj hQ hP).mono (show (C.2:Set (people x L)) ⊆ P from
    fun _ hp => inside hC hp))

theorem picture_separated (hx : Drawn x) {Q : ℤ → ℂ} (hQ : Set.InjOn Q (Tail.axis m))
    (hP : ∀ p ∈ P, p.val ∈ Tail.axis m) (J : Finset ℤ) :
    Separated (classes P J) (picture Q) := by
  apply separated_of
  intro C hC D hD u hu v hv huv hu' hv'
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hu
  obtain ⟨j,hj,rfl⟩ := mem_image.mp hv
  obtain ⟨k,hk,he⟩ := mem_image.mp hu'
  obtain ⟨l,hl,hf⟩ := mem_image.mp hv'
  have h₁ := picture_inj hQ hP (inside hD hk) (inside hC hi) he
  have h₂ := picture_inj hQ hP (inside hD hl) (inside hC hj) hf
  subst k l
  have hne : i ≠ j := fun he => huv (congrArg (fun p : people x L => Q p) he)
  exact same hx hC hD hi hk (hx.unique (pair hx hC hi hj hne) (pair hx hD hk hl hne))

end Bands
end Drawing
end Directions.BandGap.Lift.Rank.Wild
