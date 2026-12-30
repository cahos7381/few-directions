module

public import Lift30.Background.Supports.StrideNext
public import Mathlib.NumberTheory.Bertrand

/-!
# A quadratic diameter bound for the prescribed interval construction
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

/-- The vertex bound falls linearly with the number of extra vertices. -/
def limit (n t : ℕ) := 4*n*max 1 (4*(n-t)-3)

theorem limit_lower (n t : ℕ) : 4*n≤limit n t :=
  Nat.le_mul_of_pos_right _ (by omega)

theorem limit_upper (hn : 1≤n) (t : ℕ) : limit n t ≤ 16*n^2 := by
  calc
    _ ≤ 4*n*(4*n) := Nat.mul_le_mul_left _ (by omega)
    _ = _ := by ring

structure IntegerModel (A : Finset ℕ) (n m t N : ℕ) : Prop where
  size : A.card=n
  start : range t⊆A
  narrow : ∀ i∈A, 2*i<N
  target : (sums A).card=m

theorem initial (ha' : a<n) (hc : b≤2*a-2) :
    ∀ c∈insert b (range a), 2*c<4*n := by
  intro c h
  rw [mem_insert,mem_range] at h
  omega

theorem integer_model (ht : 2≤t) (hn : t≤n) (hl : 2*n≤m+3)
    (hu : m+(t-2).choose 2≤n.choose 2) (hN : limit n t≤N) :
    ∃ A, IntegerModel A n m t N := by
  have hv := limit_lower n t
  rcases bridge ht hn hl hu with he|⟨a,b,hat,ha,hb,hc,hm⟩
  · refine ⟨range n,card_range _,range_mono hn,?_,?_⟩
    · intro i hi
      rw [mem_range] at hi
      omega
    rw [interval (by omega),Nat.card_Icc]
    omega
  let r := n-(a+1)
  have hr : a+1+r=n := by unfold r;omega
  obtain ⟨p,hp,hpn,hp'⟩ := Nat.exists_prime_lt_and_le_two_mul n (by omega)
  have hs : Setup (4*n) r p := ⟨hp,by omega,by omega,by omega⟩
  let B := insert b (range a)
  have hB : B.card=a+1 := by rw [show B=insert b (range a) from rfl,
    card_insert_of_notMem (by simp [hb]),card_range]
  have hx : ∀ c∈B,2*c<4*n := initial ha hc
  obtain ⟨hy,hz⟩ := hs.build hx le_rfl
  rw [hB,hr] at hy hz
  refine ⟨rows B (4*n) r p r,hy,?_,?_,?_⟩
  · exact (range_mono hat).trans ((subset_insert ..).trans subset_union_left)
  · intro c hc'
    apply (hs.bound hx hc').trans_le
    apply le_trans _ hN
    unfold limit
    exact Nat.mul_le_mul_left _ (by omega)
  have hw : (sums B).card=b+a-1 := first_row (by omega) hb hc
  omega

end Turn.Run

end Directions
