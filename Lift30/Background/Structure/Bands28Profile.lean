module

public import Lift30.Background.Structure.Bands28Lift

/-!
# Characterizing circular failures by the phase set alone
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions
namespace Bands

open scoped Classical Pointwise
open Wiring Turn Phase Turn.Petals Turn.Shapes
variable {P Q S T X Y : Finset ℂ} {F : PlaneMap} {h m n r k : ℕ}
    {x y z a b c u v t d : ℂ}

/-- A finite obstruction in the quotient by the rotations of a regular h-gon. -/
structure Obstruction (X : Finset ℂ) : Prop where
  unit : UnitSet X
  depth : 2≤X.card
  width : (X*X).card = 2*X.card-1
  different : ¬ SamePower X (2*X.card-1)

def Model (P : Finset ℂ) (h : ℕ) (X : Finset ℂ) : Prop :=
  Obstruction X ∧ ∃ F : PlaneMap, Packed (P.image F) X h

theorem from_frame (he : OnEllipse P) (hn : 5≤P.card)
    (hm : (lines P).card+5≤2*P.card) (hf : ¬FitsOrder P (lines P).card) :
    ∃ h X, Model P h X ∧ (lines P).card=(2*X.card-1)*h := by
  obtain ⟨F,A,H,B,f⟩ := Petals.frame he hm hf
  let X := phases H.card A
  have hu : UnitSet X := by
    intro z hz
    obtain ⟨u,hu,rfl⟩ := mem_image.mp hz
    change ‖(u:ℂ)^H.card‖=1
    rw [norm_pow,f.unit _ (mem_coords.mpr hu),one_pow]
  have hc : Counts P.card (lines P).card H.card X.card (B.card-A.card) := f.counts
  have hth := hc.thick hm
  obtain ⟨hh,hk,hr,heq,hb⟩ := hc
  have sp : Packed (P.image F) X H.card := by
    refine ⟨hu,?_,?_⟩
    · rw [f.eq]
      intro z hz
      obtain ⟨u,hu',rfl⟩ := mem_image.mp hz
      exact (mem_lift hh).mpr (mem_image_of_mem _ hu')
    rw [card_image_of_injective _ F.injective,card_lift hh hu]
    omega
  have hl : (lines P).card=(X*X).card*H.card := by
    rw [←sp.count,card_codes_affine,card_lines]
  have hn' : 0<(lines P).card := by rw [heq];exact Nat.mul_pos (by omega) hh
  refine ⟨H.card,X,⟨⟨hu,hk,Nat.mul_right_cancel hh (hl.symm.trans heq),?_⟩,F,sp⟩,heq⟩
  intro hs
  exact hf ((sp.order (F:=F) rfl hn hn').mpr ⟨_,heq.trans (Nat.mul_comm ..),hs⟩)

namespace Model
variable (s : Model P h X)
include s

theorem pos : 0<h := by obtain ⟨-,_,f⟩ := s;exact f.pos

theorem ellipse : OnEllipse P := by
  obtain ⟨-,F,f⟩ := s
  exact ⟨F,fun x hx => f.norm _ (mem_image_of_mem _ hx)⟩

theorem size : P.card ≤ X.card*h := by
  obtain ⟨-,F,f⟩ := s
  simpa only [card_image_of_injective _ F.injective] using f.size

theorem count : (lines P).card=(2*X.card-1)*h := by
  obtain ⟨a,F,f⟩ := s
  rw [←a.width,←f.count,card_codes_affine,card_lines]

theorem order (hn : 5≤P.card) (hm : 0<m) :
    FitsOrder P m ↔ ∃ q, m=h*q ∧ SamePower X q := by
  obtain ⟨-,F,f⟩ := s
  exact f.order (F:=F) rfl hn hm

theorem fails (hn : 5≤P.card) : ¬FitsOrder P (lines P).card := by
  have hd := s.1.depth
  have hp : 0<(lines P).card := by rw [s.count]; exact Nat.mul_pos (by omega) s.pos
  intro hf
  obtain ⟨q,hq,hu⟩ := (s.order hn hp).mp hf
  have he : q=2*X.card-1 := Nat.mul_left_cancel s.pos
    (hq.symm.trans (s.count.trans (Nat.mul_comm ..)))
  exact s.1.different (he ▸ hu)

theorem control (hk : 0<k) (hm : k*(lines P).card<(2*k-1)*P.card) : X.card<k := by
  have hv := s.1.depth
  have hh := s.pos
  have hl := hm.trans_le (Nat.mul_le_mul_left _ s.size)
  rw [s.count,←mul_assoc,←mul_assoc] at hl
  have ht := Nat.lt_of_mul_lt_mul_right hl
  rw [Nat.mul_sub,Nat.sub_mul,one_mul,mul_one] at ht
  have he : k*(2*X.card)=2*k*X.card := by ring
  have hx := Nat.mul_le_mul_left k (show 1≤2*X.card by omega)
  have hy := Nat.mul_le_mul_right X.card (show 1≤2*k by omega)
  omega

end Model

/-- No loss of parameters. Neither regular wedge spacing nor finite order of the
rotations is imposed. -/
theorem criterion (hn : 5≤P.card) (hm : (lines P).card+5≤2*P.card) :
    OnEllipse P ∧ ¬FitsOrder P (lines P).card ↔ ∃ h X, Model P h X := by
  constructor
  · rintro ⟨he,hf⟩
    obtain ⟨h,X,f,-⟩ := from_frame he hn hm hf
    exact ⟨h,X,f⟩
  rintro ⟨h,X,f⟩
  exact ⟨f.ellipse,f.fails hn⟩

end Bands
end Directions
