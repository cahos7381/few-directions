module

public import Lift30.Background.Supports.StridePack

/-!
# A separated version of the Erdős–Turán Sidon construction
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

/-- Equal first and second power sums in a field of odd characteristic
determine an unordered pair. -/
theorem field_pair {K : Type*} [Field K] {a b c d : K} (ht : (2:K)≠0)
    (he : a+b=c+d) (hs : a^2+b^2=c^2+d^2) : a=c ∨ a=d := by
  have hz : (a-c)*(a-d)=0 := by
    apply mul_left_cancel₀ ht
    linear_combination (a-b-c-d)*he+hs
  exact (mul_eq_zero.mp hz).imp sub_eq_zero.mp sub_eq_zero.mp

theorem modular_pair (hp : Nat.Prime p) (hp' : 2<p)
    (ha : a<p) (hc : c<p) (hd : d<p) (he : a+b=c+d)
    (hs : a^2%p+b^2%p=c^2%p+d^2%p) : a=c ∨ a=d := by
  let : Fact (Nat.Prime p) := ⟨hp⟩
  have hx : (2:ZMod p)≠0 := by
    intro h
    have h' : ((2:ℕ) : ZMod p)=((0:ℕ) : ZMod p) := by simpa using h
    have := ((ZMod.natCast_eq_natCast_iff _ _ _).mp h').eq_of_lt_of_lt hp' hp.pos
    omega
  have hh : (a:ZMod p)+b=c+d := by exact_mod_cast congrArg (Nat.cast (R:=ZMod p)) he
  have hv : (a:ZMod p)^2+(b:ZMod p)^2=(c:ZMod p)^2+(d:ZMod p)^2 := by
    have hw := congrArg (fun t : ℕ => (t:ZMod p)) hs
    simpa only [Nat.cast_add,ZMod.natCast_mod,Nat.cast_pow] using hw
  exact (field_pair hx hh hv).imp
    (fun h => ((ZMod.natCast_eq_natCast_iff _ _ _).mp h).eq_of_lt_of_lt ha hc)
    (fun h => ((ZMod.natCast_eq_natCast_iff _ _ _).mp h).eq_of_lt_of_lt ha hd)

theorem split_digits (ha : a<M) (hb : b<M) (he : M*i+a=M*j+b) :
    i=j ∧ a=b := by
  have hh := congrArg (fun t => t/M) he
  have ht : 0<M := by omega
  simp only [Nat.mul_add_div ht,Nat.div_eq_of_lt ha,Nat.div_eq_of_lt hb,add_zero] at hh
  exact ⟨hh,by rw [hh] at he;omega⟩

def mark (M r p i : ℕ) := M*(r+i)+i^2%p

/-- Every mark has a low part below M/2. -/
structure Setup (M r p : ℕ) : Prop where
  prime : Nat.Prime p
  big : 2<p
  count : r≤p
  space : 2*p≤M

namespace Setup
variable (s : Setup M r p)
include s

theorem low (i : ℕ) : 2*(i^2%p)<M := by
  have := Nat.mod_lt (i^2) s.prime.pos
  have := s.space
  omega

theorem separate (hi : i<r) (hj : j<r) (hk : k<r)
    (he : mark M r p i+mark M r p l=mark M r p j+mark M r p k) :
    i=j ∨ i=k := by
  have hs (a b : ℕ) : mark M r p a + mark M r p b =
      M*((r+a)+(r+b)) + (a^2%p+b^2%p) := by
    rw [mark,mark,add_add_add_comm,←mul_add]
  rw [hs,hs] at he
  obtain ⟨hw,hv⟩ := split_digits
    (show i^2%p+l^2%p<M by have := s.low i;have := s.low l;omega)
    (show j^2%p+k^2%p<M by have := s.low j;have := s.low k;omega) he
  exact modular_pair s.prime s.big (hi.trans_le s.count) (hj.trans_le s.count)
    (hk.trans_le s.count) (b:=l) (by omega) hv

end Setup

end Turn.Run

end Directions
