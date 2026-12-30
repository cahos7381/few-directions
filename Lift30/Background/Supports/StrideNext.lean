module

public import Lift30.Background.Supports.StrideDigits

/-!
# Every added index creates all possible new labels
-/

@[expose] public section

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace Directions

namespace Turn.Run

open scoped Classical Pointwise
open Wiring Turn Phase Turn.Shapes Turn.Petals Turn.Critical
variable {P Q S V R : Finset ℂ} {F L : PlaneMap} {A B C D : Finset ℕ}
  {g α β x y : ℂ} {a b c d e f i j k l h n m N r t p q u v w : ℕ}
variable {M : ℕ}

def rows (A : Finset ℕ) (M r p i : ℕ) := A ∪ (range i).image (mark M r p)

namespace Setup
variable (s : Setup M r p)
include s

theorem digits (ha : ∀ a∈A, 2*a<M) (hi : 0<r) (hx : b∈rows A M r p i) :
    ∃ u v, 2*v<M ∧ b=M*u+v ∧ u<r+i ∧
      (u=0 ∨ ∃ j < i, u=r+j ∧ b=mark M r p j) := by
  rcases mem_union.mp hx with h|h
  · exact ⟨0,b,ha _ h,by simp,by omega,.inl rfl⟩
  obtain ⟨j,hj,rfl⟩ := mem_image.mp h
  rw [mem_range] at hj
  exact ⟨r+j,j^2%p,s.low j,rfl,by omega,.inr ⟨_,hj,rfl,rfl⟩⟩

theorem new_mark (ha : ∀ a∈A, 2*a<M) (hi : i<r) : mark M r p i∉rows A M r p i := by
  intro h
  obtain ⟨u,v,hv,he,hu,-⟩ := s.digits ha (by omega) h
  unfold mark at he
  have := (split_digits (show i^2%p<M by have := s.low i;omega) (by omega : v<M) he).1
  omega

theorem fresh (ha : ∀ a∈A, 2*a<M) (hi : i<r)
    (hx : a∈rows A M r p i) (hy : b∈rows A M r p i) (hz : c∈rows A M r p i) :
    mark M r p i+a≠b+c := by
  intro he
  obtain ⟨ua,va,ha₁,ha₂,ha₃,ha₄⟩ := s.digits ha (by omega) hx
  obtain ⟨ub,vb,hb₁,hb₂,hb₃,hb₄⟩ := s.digits ha (by omega) hy
  obtain ⟨uc,vc,hc₁,hc₂,hc₃,hc₄⟩ := s.digits ha (by omega) hz
  have hh := he
  rw [mark,ha₂,hb₂,hc₂,add_add_add_comm (M*(r+i)),add_add_add_comm (M*ub),
    ←mul_add,←mul_add] at hh
  have hd := (split_digits (show i^2%p+va<M by have := s.low i;omega)
    (by omega : vb+vc<M) hh).1
  obtain ⟨j,hj,hjb,rfl⟩ := hb₄.resolve_left (by omega)
  obtain ⟨k,hk,hkc,rfl⟩ := hc₄.resolve_left (by omega)
  obtain ⟨l,hl,-,rfl⟩ := ha₄.resolve_left (by omega)
  have := s.separate hi (hj.trans hi) (hk.trans hi) he
  omega

end Setup

theorem Setup.build (s : Setup M r p) (ha : ∀ a∈A, 2*a<M) (hi : i≤r) :
    (rows A M r p i).card=A.card+i ∧
      (sums (rows A M r p i)).card+A.card.choose 2=(sums A).card+(A.card+i).choose 2 := by
  induction i with
  | zero => simp [rows]
  | succ i ih =>
    obtain ⟨hc,hm⟩ := ih (by omega)
    have hr : rows A M r p (i+1) = insert (mark M r p i) (rows A M r p i) := by
      rw [rows,rows,range_add_one,image_insert,union_insert]
    have hn := s.new_mark ha hi
    rw [hr,card_insert_of_notMem hn,sums_step hn
      (fun _ hx _ hy _ hz => s.fresh ha hi hx hy hz),hc,←add_assoc A.card,
      Nat.choose_succ_succ,Nat.choose_one_right,show Nat.succ 1=2 from rfl]
    omega

theorem Setup.bound (s : Setup M r p) (ha : ∀ a∈A, 2*a<M) (hb : b∈rows A M r p r) :
    2*b<M*(4*r+1) := by
  by_cases hr : r=0
  · subst r
    simp [rows] at hb
    simpa using ha _ hb
  obtain ⟨u,v,hv,he,hu,-⟩ := s.digits ha (by omega) hb
  have hh := Nat.mul_le_mul_left M (show 2*u+1≤4*r+1 by omega)
  rw [he]
  nlinarith only [hh,hv]

end Turn.Run

end Directions
