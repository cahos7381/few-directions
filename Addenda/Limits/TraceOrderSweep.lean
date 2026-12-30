module

public import Addenda.Limits.TraceOrderDichotomy

/-!
# Exact-order sets for one sweep, a prescribed vacancy count and plain direction counts
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace Turn.Frequency

open scoped Classical Pointwise
open Wiring Turn Phase Shapes AngleGrid AngleRay AngleSieve Turn.Copy Turn.Ranging
variable {P Q A S T : Finset ℂ} {x y z w g c s t u v : ℂ}
  {n m i j k l h N J M : ℕ} {F L : PlaneMap} {U V : ℂ → ℂ} {D : ℝ → ℝ}
  {R : Finset ℂ → Prop} {ι : Type} {a : ι} {f : ι → ℝ}
variable {B : Set ℕ} {d e b r : ℕ}
open Cardinal

def sweep (P : Finset ℂ) (Q : Finset ℂ) := ∃ U D,Copy.Trace P U D ∧ P.image U=Q

def sweeping (P : Finset ℂ) := {N | ∃ U D,Copy.Trace P U D ∧
  OnEllipse (P.image U) ∧ ExactOrder (P.image U) N}

def gapData (m i k : ℕ) (P : Finset ℂ) := (lines P).card=m ∧ vacancies P i=k

def directionData (m : ℕ) (P : Finset ℂ) := (lines P).card=m

def plain (n m : ℕ) := {N | ∃ P,P.card=n ∧ OnEllipse P ∧ (lines P).card=m ∧ ExactOrder P N}

theorem sweep_stable (P : Finset ℂ) : stable (sweep P) := by
  rintro Q V E ⟨U,D,o,rfl⟩ p _
  exact ⟨_,_,Ranging.chain o p,(image_image ..).symm⟩

theorem gap_stable (m i k : ℕ) : stable (gapData m i k) := by
  rintro P U D ⟨hm,hk⟩ o _
  exact ⟨o.count.trans hm,(o.gaps i).trans hk⟩

theorem directions_stable (m : ℕ) : stable (directionData m) := by
  intro P U D hm o _
  exact o.count.trans hm

theorem sweep_orders (P : Finset ℂ) : orders P.card (sweep P)=sweeping P := by
  ext N
  constructor
  · rintro ⟨_,_,he,_,⟨U,D,o,rfl⟩,ht⟩
    exact ⟨_,_,o,he,ht⟩
  rintro ⟨U,D,o,he,ht⟩
  exact ⟨_,card_image_of_injOn o.inj,he,o.new.sep,⟨_,_,o,rfl⟩,ht⟩

theorem sweep_catalog (P : Finset ℂ) : catalog P.card (sweep P)=realizations P := by
  ext C
  constructor
  · rintro ⟨_,⟨_,he,_,⟨U,D,o,rfl⟩⟩,ht⟩
    exact ⟨_,_,o,he,ht⟩
  rintro ⟨U,D,o,he,ht⟩
  exact ⟨_,⟨card_image_of_injOn o.inj,he,o.new.sep,⟨_,_,o,rfl⟩⟩,ht⟩

theorem data_orders (n m k : ℕ) : orders n (gapData m 0 k)={N | Realized n m k N} := by
  ext N
  simp only [orders,gapData,Set.mem_ofPred_eq,Realized,and_assoc]

theorem plain_orders (n m : ℕ) : orders n (directionData m)=plain n m := by
  ext N
  constructor
  · rintro ⟨P,hp,he,_,hm,ht⟩
    exact ⟨P,hp,he,hm,ht⟩
  rintro ⟨P,hp,he,hm,ht⟩
  obtain ⟨F,_,_,_,hx⟩ := Wiring.Local.shear_zero P
  exact ⟨_,(card_image_of_injective P F.injective).trans hp,
    ellipse_back (affineClass_image F P) he,hx,(card_lines_affine F P).trans hm,
    Margin.exact_image ht F⟩

end Turn.Frequency

end Directions
