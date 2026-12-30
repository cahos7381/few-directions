module

public import Lift30.Background.Supports.TripodHit

/-!
# A formula for the number of directions in terms of the integer indices
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace Turn.Three

open scoped Classical Pointwise
open Wiring Turn Phase Turn.Shapes Turn.Petals Turn.Critical Turn.Run Turn.Rim Turn.Neck Turn.Flank
variable {P Q S V R : Finset ℂ} {F L : PlaneMap} {A B C D : Finset ℕ}
  {g α β x y : ℂ} {a b c d e i j k l h n m N r t p q u v w : ℕ}
variable {M : ℕ}
def penalty (P : Prop) := if P then 0 else 1

def defect (N t a b c : ℕ) := overlap N t a b c+
  penalty (First N t a b c)+penalty (Second N t a c)+penalty (Third N t a b c)

theorem extra {P : Prop} (h : x∉S ↔ P) : (insert x S).card+penalty P=S.card+1 := by
  unfold penalty
  split
  · rename_i hp
    rw [card_insert_of_notMem (h.mpr hp)]
  rename_i hp
  rw [insert_eq_of_mem (by exact not_not.mp (mt h.mp hp))]

theorem Frame.score (f : Frame N t a b c) (hg : IsPrimitiveRoot g N) :
    (lines (sample g t a b c)).card+defect N t a b c=5*t := by
  have h : g^(a+b)≠g^(a+c) ∧ g^(a+b)≠g^(b+c) ∧ g^(a+c)≠g^(b+c) := by
    have ⟨ht,hN,ha,hb,hc,hn⟩ := f
    have hv := hg.ne_zero f.hp.ne'
    rw [pow_add,pow_add,pow_add]
    exact ⟨fun he => hc.ne (hg.pow_inj (by omega) (by omega)
      (mul_left_cancel₀ (pow_ne_zero _ hv) he)),fun he => (hb.trans hc).ne (hg.pow_inj
      (by omega) (by omega) (mul_right_cancel₀ (pow_ne_zero _ hv) (by rwa [mul_comm (g^c)]))),
      fun he => hb.ne (hg.pow_inj (by omega) (by omega) (mul_right_cancel₀ (pow_ne_zero _ hv) he))⟩
  let T := (packed t a b c).image (g^·)
  have h₁ := extra (S:=insert (g^(a+c)) (insert (g^(b+c)) T)) (x:=g^(a+b))
    (P:=First N t a b c) (by simpa only [mem_insert,h.1,h.2.1,false_or] using f.hit₁ hg)
  have h₂ := extra (S:=insert (g^(b+c)) T) (x:=g^(a+c))
    (P:=Second N t a c) (by simpa only [mem_insert,h.2.2,false_or] using f.hit₂ hg)
  have h₃ := extra (f.hit₃ hg)
  have ht := f.arc_size hg
  have hu := f.length
  obtain ⟨-,-,he⟩ := bounded f.hp hg f.inside
  rw [sample,he,f.labels,image_insert,image_insert,image_insert,defect]
  unfold T at h₁ h₂
  omega

end Turn.Three

end Directions
